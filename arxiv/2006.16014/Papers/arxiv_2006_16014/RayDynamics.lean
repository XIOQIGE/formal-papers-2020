module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liam H. Harris, Stephanie Perkins, Paul A.
   Roach, "Bishop Independence on the Surface of a Square Prism", arXiv:2006.16014,
   https://arxiv.org/abs/2006.16014v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liam H. Harris, Stephanie Perkins, and Paul A.
Roach, "Bishop Independence on the Surface of a Square Prism", arXiv:2006.16014 (v1),
https://arxiv.org/abs/2006.16014v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2006_16014.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Local Ray Dynamics and Cycle Characterization on the Square Prism

This module develops local continuation dynamics of diagonal bishop rays on an $n \times n \times m$
square prism ($1 \le m$), characterizes all edges and vertex degrees of `localDiagGraph n m`, and
proves the 2-regularity criterion for closed maximal diagonals.

Indexing the $4 n \times m$ lateral cylinder cyclically via `rectByPerim`, each tagged square
`p : PrismSquare n m × Bool` and direction `dir : Bool` determine a 3D corner `activeCorner p dir`
of matching `vertexParity`. Across any grid vertex outside `IsCuboidCorner n m`, a unique square
shares only that corner (`stepAcross`), while cuboid corners block continuation.

## Main declarations

* `Papers.arxiv_2006_16014.rectByPerim`, `Papers.arxiv_2006_16014.vertexParity_perimPoint`,
  `Papers.arxiv_2006_16014.IsCuboidCorner`, `Papers.arxiv_2006_16014.activeCorner`.
* `Papers.arxiv_2006_16014.adj_localDiagGraph_leftSq_pos` through
  `Papers.arxiv_2006_16014.adj_localDiagGraph_rightSq_rect_side3_neg`.
* `Papers.arxiv_2006_16014.not_adj_across_isCuboidCorner`,
  `Papers.arxiv_2006_16014.stepAcross`, `Papers.arxiv_2006_16014.stepAcross_eq_none_iff`,
  `Papers.arxiv_2006_16014.localDiagGraph_adj_iff_stepAcross`.
* `Papers.arxiv_2006_16014.degree_localDiagGraph_le_two`,
  `Papers.arxiv_2006_16014.degree_localDiagGraph_eq_two_iff`,
  `Papers.arxiv_2006_16014.MaximalDiagonal.isClosed_iff_forall_degree_eq_two`,
  `Papers.arxiv_2006_16014.MaximalDiagonal.isOpen_iff_exists_isCuboidCorner`.

## Source correspondence

Sections 1--2 of `arXiv:2006.16014v1` (`Ind_SqPrism_Pre_Sub.tex`, lines 50--75, 112--115;
).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2006_16014

/-! ### Perimeter Lateral Indexing, Cuboid Corners, and Active Corners -/

private lemma fin4_cases (c : Fin 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨_ | _ | _ | _ | k, hk⟩ <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
    exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)); omega]
private lemma face_offset_lt_four_mul {n : ℕ} (f : Fin 4) (u : Fin n) : f.1 * n + u.1 < 4 * n := by
  rcases fin4_cases f with rfl | rfl | rfl | rfl <;> have := u.2 <;> dsimp <;> omega

/-- Cyclic parameterization of the `4 * n * m` lateral unit squares on the `n × n × m` prism
(`1 ≤ n`) by perimeter index `t : ℕ` (modulo `4 * n`) and axial index `z : Fin m`. -/
def rectByPerim {n m : ℕ} (hn : 1 ≤ n) (t : ℕ) (z : Fin m) : PrismSquare n m :=
  PrismSquare.rect
    ⟨(t % (4 * n)) / n, (Nat.div_lt_iff_lt_mul hn).2 (Nat.mod_lt t (Nat.mul_pos (by decide) hn))⟩
    ⟨(t % (4 * n)) % n, Nat.mod_lt _ hn⟩ z

/-- Unfolding characterization of `rectByPerim`. -/
theorem rectByPerim_def {n m : ℕ} (hn : 1 ≤ n) (t : ℕ) (z : Fin m) :
    rectByPerim hn t z = PrismSquare.rect
      ⟨(t % (4 * n)) / n, (Nat.div_lt_iff_lt_mul hn).2 (Nat.mod_lt t (Nat.mul_pos (by decide) hn))⟩
      ⟨(t % (4 * n)) % n, Nat.mod_lt _ hn⟩ z := rfl

@[simp, grind =] lemma rectByPerim_mod {n m : ℕ} (hn : 1 ≤ n) (t : ℕ) (z : Fin m) :
    rectByPerim hn (t % (4 * n)) z = rectByPerim hn t z := by simp [rectByPerim]

@[simp, grind =] lemma rectByPerim_add_four_mul {n m : ℕ} (hn : 1 ≤ n) (t : ℕ) (z : Fin m) :
    rectByPerim hn (t + 4 * n) z = rectByPerim hn t z := by simp [rectByPerim]

/-- Two `rectByPerim` squares are equal iff `t₁ % (4 * n) = t₂ % (4 * n)` and `z₁ = z₂`. -/
theorem rectByPerim_eq_iff {n m : ℕ} (hn : 1 ≤ n) {t₁ t₂ : ℕ} {z₁ z₂ : Fin m} :
    rectByPerim hn t₁ z₁ = rectByPerim hn t₂ z₂ ↔ t₁ % (4 * n) = t₂ % (4 * n) ∧ z₁ = z₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ht, hz⟩ ↦ by
    rw [← rectByPerim_mod hn t₁, ← rectByPerim_mod hn t₂, ht, hz]⟩
  simp only [rectByPerim, PrismSquare.rect.injEq, Fin.ext_iff] at h; rcases h with ⟨hdiv, hmod, hz⟩
  exact ⟨(hdiv ▸ hmod ▸ Nat.div_add_mod (t₁ % (4 * n)) n).symm.trans
    (Nat.div_add_mod (t₂ % (4 * n)) n), Fin.ext hz⟩

@[simp, grind =] lemma rectByPerim_face_offset {n m : ℕ} (hn : 1 ≤ n) (f : Fin 4) (u : Fin n)
    (z : Fin m) : rectByPerim hn (f.1 * n + u.1) z = PrismSquare.rect f u z := by
  simp only [rectByPerim, Nat.mod_eq_of_lt (face_offset_lt_four_mul f u), PrismSquare.rect.injEq,
    Fin.ext_iff, and_true]
  exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt u.2, zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2]⟩

private lemma perimPoint_mod_four_mul_succ {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    perimPoint n (t % (4 * n) / n * n + t % (4 * n) % n) = perimPoint n t ∧
      perimPoint n (t % (4 * n) / n * n + t % (4 * n) % n + 1) = perimPoint n (t + 1) := by
  rw [Nat.mul_comm _ n, Nat.div_add_mod, perimPoint_mod]
  exact ⟨rfl, (perimPoint_eq_iff hn).2 (by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])⟩

@[simp, grind =] lemma squareCornerAt_rectByPerim_zero {n m : ℕ} (hn : 1 ≤ n) (t : ℕ)
    (z : Fin m) : squareCornerAt (rectByPerim hn t z) 0 =
      ((perimPoint n t).1, (perimPoint n t).2, (z.1 : ℤ)) := by
  rw [rectByPerim, squareCornerAt_rect_zero, (perimPoint_mod_four_mul_succ hn t).1]
@[simp, grind =] lemma squareCornerAt_rectByPerim_one {n m : ℕ} (hn : 1 ≤ n) (t : ℕ) (z : Fin m) :
    squareCornerAt (rectByPerim hn t z) 1 =
      ((perimPoint n (t + 1)).1, (perimPoint n (t + 1)).2, (z.1 : ℤ)) := by
  rw [rectByPerim, squareCornerAt_rect_one, (perimPoint_mod_four_mul_succ hn t).2]
@[simp, grind =] lemma squareCornerAt_rectByPerim_two {n m : ℕ} (hn : 1 ≤ n) (t : ℕ) (z : Fin m) :
    squareCornerAt (rectByPerim hn t z) 2 =
      ((perimPoint n (t + 1)).1, (perimPoint n (t + 1)).2, (z.1 : ℤ) + 1) := by
  rw [rectByPerim, squareCornerAt_rect_two, (perimPoint_mod_four_mul_succ hn t).2]
@[simp, grind =] lemma squareCornerAt_rectByPerim_three {n m : ℕ} (hn : 1 ≤ n) (t : ℕ)
    (z : Fin m) : squareCornerAt (rectByPerim hn t z) 3 =
      ((perimPoint n t).1, (perimPoint n t).2, (z.1 : ℤ) + 1) := by
  rw [rectByPerim, squareCornerAt_rect_three, (perimPoint_mod_four_mul_succ hn t).1]

/-- Evaluation of all four corners of `rectByPerim hn t z` via `perimPoint n t` and `t + 1`. -/
theorem squareCornerAt_rectByPerim {n m : ℕ} (hn : 1 ≤ n) (t : ℕ) (z : Fin m) (i : Fin 4) :
    squareCornerAt (rectByPerim hn t z) i = match i with
      | ⟨0, _⟩ => ((perimPoint n t).1, (perimPoint n t).2, (z.1 : ℤ))
      | ⟨1, _⟩ => ((perimPoint n (t + 1)).1, (perimPoint n (t + 1)).2, (z.1 : ℤ))
      | ⟨2, _⟩ => ((perimPoint n (t + 1)).1, (perimPoint n (t + 1)).2, (z.1 : ℤ) + 1)
      | ⟨3, _⟩ => ((perimPoint n t).1, (perimPoint n t).2, (z.1 : ℤ) + 1) := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp

/-- The vertex parity of `(perimPoint n t, z)` (`1 ≤ n`) equals `decide (Odd (n + t + z))`. -/
lemma vertexParity_perimPoint {n : ℕ} (hn : 1 ≤ n) (t z : ℕ) :
    vertexParity ((perimPoint n t).1, (perimPoint n t).2, (z : ℤ)) = decide (Odd (n + t + z)) := by
  rw [← perimPoint_mod n t]; have hrq : t % (4 * n) + 4 * (n * (t / (4 * n))) = t := by
    rw [← Nat.mul_assoc]; exact Nat.mod_add_div t (4 * n)
  set r := t % (4 * n); have hr : r < 4 * n := Nat.mod_lt t (by omega)
  suffices hmod : ((perimPoint n r).1 + (perimPoint n r).2 + (z : ℤ)) % 2 =
      ((n + t + z : ℕ) : ℤ) % 2 by
    rw [vertexParity_mk]; simp only [← Int.odd_natCast, Int.odd_iff, hmod]
  by_cases h1 : r < n
  · rw [perimPoint_side_zero hn (by omega)]; push_cast; omega
  · by_cases h2 : r < 2 * n
    · rw [show r = n + (r - n) by omega, perimPoint_side_one hn (by omega)]; push_cast; omega
    · by_cases h3 : r < 3 * n
      · rw [show r = 2 * n + (r - 2 * n) by omega, perimPoint_side_two hn (by omega)]
        push_cast; omega
      · rw [show r = 3 * n + (r - 3 * n) by omega, perimPoint_side_three hn (by omega)]
        push_cast; omega

/-- Predicate identifying the eight 3D corner vertices `{0, n} × {0, n} × {0, m}` of the cuboid. -/
def IsCuboidCorner (n m : ℕ) (v : ℤ × ℤ × ℤ) : Prop :=
  (v.1 = 0 ∨ v.1 = n) ∧ (v.2.1 = 0 ∨ v.2.1 = n) ∧ (v.2.2 = 0 ∨ v.2.2 = m)

/-- Unfolding characterization of `IsCuboidCorner`. -/
theorem isCuboidCorner_def (n m : ℕ) (v : ℤ × ℤ × ℤ) : IsCuboidCorner n m v ↔
    (v.1 = 0 ∨ v.1 = n) ∧ (v.2.1 = 0 ∨ v.2.1 = n) ∧ (v.2.2 = 0 ∨ v.2.2 = m) := Iff.rfl

@[simp, grind =] lemma isCuboidCorner_mk (n m : ℕ) (x y z : ℤ) :
    IsCuboidCorner n m (x, y, z) ↔ (x = 0 ∨ x = n) ∧ (y = 0 ∨ y = n) ∧ (z = 0 ∨ z = m) := Iff.rfl

/-- `IsCuboidCorner n m` is decidable on `ℤ × ℤ × ℤ`. -/
instance instDecidablePredIsCuboidCorner (n m : ℕ) : DecidablePred (IsCuboidCorner n m) :=
  fun v ↦ inferInstanceAs
    (Decidable ((v.1 = 0 ∨ v.1 = n) ∧ (v.2.1 = 0 ∨ v.2.1 = n) ∧ (v.2.2 = 0 ∨ v.2.2 = m)))
private lemma perimPoint_bounds_and_boundary {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    (0 ≤ (perimPoint n t).1 ∧ (perimPoint n t).1 ≤ n ∧
      0 ≤ (perimPoint n t).2 ∧ (perimPoint n t).2 ≤ n) ∧
    (((perimPoint n t).1 = 0 ∨ (perimPoint n t).1 = n) ∨
      ((perimPoint n t).2 = 0 ∨ (perimPoint n t).2 = n)) := by
  rw [← perimPoint_mod n t]; set r := t % (4 * n); have hr : r < 4 * n := Nat.mod_lt t (by omega)
  by_cases h1 : r < n
  · rw [perimPoint_side_zero hn (by omega)]; dsimp; omega
  · by_cases h2 : r < 2 * n
    · rw [show r = n + (r - n) by omega, perimPoint_side_one hn (by omega)]; dsimp; omega
    · by_cases h3 : r < 3 * n
      · rw [show r = 2 * n + (r - 2 * n) by omega, perimPoint_side_two hn (by omega)]; dsimp; omega
      · rw [show r = 3 * n + (r - 3 * n) by omega, perimPoint_side_three hn (by omega)]
        dsimp; omega

/-- Every point on `perimPoint n` (`1 ≤ n`) lies on the boundary of `[0, n] × [0, n]`. -/
theorem perimPoint_on_boundary {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    ((perimPoint n t).1 = 0 ∨ (perimPoint n t).1 = n) ∨
      ((perimPoint n t).2 = 0 ∨ (perimPoint n t).2 = n) := (perimPoint_bounds_and_boundary hn t).2

/-- `perimPoint n t` (`1 ≤ n`) is a corner of `[0, n] × [0, n]` iff `t % n = 0`. -/
theorem perimPoint_corner_iff {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    ((perimPoint n t).1 = 0 ∨ (perimPoint n t).1 = n) ∧
        ((perimPoint n t).2 = 0 ∨ (perimPoint n t).2 = n) ↔ t % n = 0 := by
  have hmod : (t % (4 * n)) % n = t % n := Nat.mod_mod_of_dvd t ⟨4, Nat.mul_comm 4 n⟩
  rw [← perimPoint_mod n t, ← hmod]; set r := t % (4 * n)
  have hr : r < 4 * n := Nat.mod_lt t (by omega); by_cases h1 : r < n
  · rw [perimPoint_side_zero hn (by omega), Nat.mod_eq_of_lt h1]; dsimp; omega
  · by_cases h2 : r < 2 * n
    · rw [show r = n + (r - n) by omega, perimPoint_side_one hn (by omega), Nat.add_comm,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; dsimp; omega
    · by_cases h3 : r < 3 * n
      · rw [show r = 2 * n + (r - 2 * n) by omega, perimPoint_side_two hn (by omega), Nat.add_comm,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; dsimp; omega
      · rw [show r = 3 * n + (r - 3 * n) by omega, perimPoint_side_three hn (by omega),
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; dsimp; omega

/-- `(perimPoint n t, z)` (`1 ≤ n`) is a cuboid corner iff `t % n = 0` and `z = 0 ∨ z = m`. -/
theorem isCuboidCorner_perimPoint_iff {n m : ℕ} (hn : 1 ≤ n) (t : ℕ) (z : ℤ) :
    IsCuboidCorner n m ((perimPoint n t).1, (perimPoint n t).2, z) ↔
      t % n = 0 ∧ (z = 0 ∨ z = m) := by
  rw [isCuboidCorner_mk, ← and_assoc, perimPoint_corner_iff hn]

/-- The two lattice corners (`dir : Bool`) of `p.1` whose `vertexParity` equals `p.2`. -/
def activeCorner {n m : ℕ} (p : PrismSquare n m × Bool) (dir : Bool) : ℤ × ℤ × ℤ :=
  if vertexParity (squareCornerAt p.1 0) = p.2 then squareCornerAt p.1 (if dir then 2 else 0)
  else squareCornerAt p.1 (if dir then 3 else 1)

/-- Unfolding characterization of `activeCorner`. -/
theorem activeCorner_def {n m : ℕ} (p : PrismSquare n m × Bool) (dir : Bool) : activeCorner p dir =
    if vertexParity (squareCornerAt p.1 0) = p.2 then squareCornerAt p.1 (if dir then 2 else 0)
    else squareCornerAt p.1 (if dir then 3 else 1) := rfl

/-- Both active corners of `p` belong to `squareCorners p.1`. -/
theorem activeCorner_mem_squareCorners {n m : ℕ} (p : PrismSquare n m × Bool) (dir : Bool) :
    activeCorner p dir ∈ squareCorners p.1 := by
  unfold activeCorner; split_ifs <;> exact mem_squareCorners_iff.mpr ⟨_, rfl⟩

/-- Every active corner of `p` has `vertexParity` equal to `p.2`. -/
@[simp, grind =]
theorem vertexParity_activeCorner {n m : ℕ} (p : PrismSquare n m × Bool) (dir : Bool) :
    vertexParity (activeCorner p dir) = p.2 := by
  unfold activeCorner; split_ifs with h
  · exact h ▸ vertexParity_squareCornerAt_two p.1
  · exact h
  · rw [vertexParity_squareCornerAt_three, vertexParity_squareCornerAt_one]
    cases h0 : vertexParity (squareCornerAt p.1 0) <;> cases hb : p.2 <;> simp_all
  · rw [vertexParity_squareCornerAt_one]
    cases h0 : vertexParity (squareCornerAt p.1 0) <;> cases hb : p.2 <;> simp_all

/-- The two active corners `dir = false` and `dir = true` of any tagged square `p` are distinct. -/
theorem activeCorner_false_ne_true {n m : ℕ} (p : PrismSquare n m × Bool) :
    activeCorner p false ≠ activeCorner p true := by
  simp only [activeCorner, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> intro heq <;> have hinj := squareCornerAt_injective p.1 heq <;> revert hinj <;>
    decide

/-- A lattice point `v` is a corner of `p.1` with `vertexParity v = p.2` iff `v` is one of
`activeCorner p false` or `activeCorner p true`. -/
theorem mem_squareCorners_and_vertexParity_iff {n m : ℕ} (p : PrismSquare n m × Bool)
    (v : ℤ × ℤ × ℤ) : v ∈ squareCorners p.1 ∧ vertexParity v = p.2 ↔
      v = activeCorner p false ∨ v = activeCorner p true := by
  refine ⟨?_, fun h ↦ by rcases h with rfl | rfl <;>
    exact ⟨activeCorner_mem_squareCorners p _, vertexParity_activeCorner p _⟩⟩
  rintro ⟨hv, hpar⟩; rw [squareCorners_eq_insert] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  simp only [activeCorner, Bool.false_eq_true, ↓reduceIte]; split_ifs with h0
  · rcases hv with rfl | rfl | rfl | rfl <;> [exact Or.inl rfl; skip; exact Or.inr rfl; skip]
    · rw [vertexParity_squareCornerAt_one, h0] at hpar; cases hb : p.2 <;> simp_all
    · rw [vertexParity_squareCornerAt_three, vertexParity_squareCornerAt_one, h0] at hpar
      cases hb : p.2 <;> simp_all
  · rcases hv with rfl | rfl | rfl | rfl <;> [exact False.elim (h0 hpar); exact Or.inl rfl;
      (rw [vertexParity_squareCornerAt_two] at hpar; exact False.elim (h0 hpar)); exact Or.inr rfl]

/-! ### Prism Symmetries and the Eight Elementary Adjacency Families -/

private lemma mem_squareCorners_leftSq_iff {n m : ℕ} {x y : Fin n} {v : ℤ × ℤ × ℤ} :
    v ∈ squareCorners (PrismSquare.leftSq (m := m) x y) ↔
      (v.1 = x.1 ∨ v.1 = (x.1 : ℤ) + 1) ∧ (v.2.1 = y.1 ∨ v.2.1 = (y.1 : ℤ) + 1) ∧ v.2.2 = 0 := by
  rw [squareCorners_eq_insert]; rcases v with ⟨vx, vy, vz⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, squareCornerAt_leftSq_zero,
    squareCornerAt_leftSq_one, squareCornerAt_leftSq_two, squareCornerAt_leftSq_three,
    Prod.mk.injEq]; omega
private lemma mem_squareCorners_rightSq_iff {n m : ℕ} {x y : Fin n} {v : ℤ × ℤ × ℤ} :
    v ∈ squareCorners (PrismSquare.rightSq (m := m) x y) ↔
      (v.1 = x.1 ∨ v.1 = (x.1 : ℤ) + 1) ∧ (v.2.1 = y.1 ∨ v.2.1 = (y.1 : ℤ) + 1) ∧ v.2.2 = m := by
  rw [squareCorners_eq_insert]; rcases v with ⟨vx, vy, vz⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, squareCornerAt_rightSq_zero,
    squareCornerAt_rightSq_one, squareCornerAt_rightSq_two, squareCornerAt_rightSq_three,
    Prod.mk.injEq]; omega
private lemma mem_squareCorners_rectByPerim_iff {n m : ℕ} (hn : 1 ≤ n) {t : ℕ} {z : Fin m}
    {v : ℤ × ℤ × ℤ} :
    v ∈ squareCorners (rectByPerim hn t z) ↔
      ((v.1, v.2.1) = perimPoint n t ∨ (v.1, v.2.1) = perimPoint n (t + 1)) ∧
        (v.2.2 = z.1 ∨ v.2.2 = (z.1 : ℤ) + 1) := by
  rw [squareCorners_eq_insert]; rcases v with ⟨vx, vy, vz⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, squareCornerAt_rectByPerim_zero,
    squareCornerAt_rectByPerim_one, squareCornerAt_rectByPerim_two,
    squareCornerAt_rectByPerim_three, Prod.ext_iff]; tauto

private def revFin {k : ℕ} (x : Fin k) : Fin k :=
  ⟨k - 1 - x.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt x.pos zero_lt_one)⟩
@[simp] private lemma val_revFin {k : ℕ} (x : Fin k) : (revFin x).1 = k - 1 - x.1 := rfl
@[simp] private lemma revFin_revFin {k : ℕ} (x : Fin k) : revFin (revFin x) = x := by
  apply Fin.ext; have := x.2; dsimp [revFin]; omega

private def flipZPoint (m : ℕ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (v.1, v.2.1, (m : ℤ) - v.2.2)
private lemma flipZPoint_involutive (m : ℕ) : Function.Involutive (flipZPoint m) :=
  fun ⟨_, _, _⟩ ↦ by simp only [flipZPoint, Prod.mk.injEq, true_and]; omega
private lemma isCuboidCorner_flipZPoint {n m : ℕ} {v : ℤ × ℤ × ℤ} :
    IsCuboidCorner n m (flipZPoint m v) ↔ IsCuboidCorner n m v := by
  rcases v with ⟨x, y, z⟩; simp only [flipZPoint, isCuboidCorner_mk]; omega

private def flipZSquare {n m : ℕ} : PrismSquare n m → PrismSquare n m
  | .leftSq x y => .rightSq x y
  | .rightSq x y => .leftSq x y
  | .rect f u z => .rect f u (revFin z)
private lemma flipZSquare_involutive {n m : ℕ} :
    Function.Involutive (flipZSquare (n := n) (m := m)) := fun s ↦ by cases s <;> simp [flipZSquare]
private lemma flipZSquare_rectByPerim {n m : ℕ} (hn : 1 ≤ n) (t : ℕ) (z : Fin m) :
    flipZSquare (rectByPerim hn t z) = rectByPerim hn t (revFin z) := rfl
private lemma squareCornerAt_flipZSquare_leftSq {n m : ℕ} (x y : Fin n) (c : Fin 4) :
    squareCornerAt (flipZSquare (PrismSquare.leftSq (m := m) x y)) c =
      flipZPoint m (squareCornerAt (PrismSquare.leftSq (m := m) x y) c) := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp [flipZSquare, flipZPoint]
private lemma squareCornerAt_flipZSquare_rightSq {n m : ℕ} (x y : Fin n) (c : Fin 4) :
    squareCornerAt (flipZSquare (PrismSquare.rightSq (m := m) x y)) c =
      flipZPoint m (squareCornerAt (PrismSquare.rightSq (m := m) x y) c) := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp [flipZSquare, flipZPoint]
private lemma squareCornerAt_flipZSquare_rect {n m : ℕ} (f : Fin 4) (u : Fin n) (z : Fin m)
    (c : Fin 4) : squareCornerAt (flipZSquare (.rect f u z)) (revFin c) =
      flipZPoint m (squareCornerAt (.rect f u z) c) := by
  have := z.2; rcases fin4_cases c with rfl | rfl | rfl | rfl
  · change squareCornerAt _ 3 = _; simp [flipZSquare, flipZPoint]; omega
  · change squareCornerAt _ 2 = _; simp [flipZSquare, flipZPoint]; omega
  · change squareCornerAt _ 1 = _; simp [flipZSquare, flipZPoint]; omega
  · change squareCornerAt _ 0 = _; simp [flipZSquare, flipZPoint]; omega
private lemma squareCorners_flipZSquare {n m : ℕ} (s : PrismSquare n m) :
    squareCorners (flipZSquare s) = (squareCorners s).image (flipZPoint m) := by
  ext v; simp only [mem_squareCorners_iff, Finset.mem_image]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · cases s with
    | leftSq x y => exact ⟨_, ⟨i, rfl⟩, (squareCornerAt_flipZSquare_leftSq x y i).symm.trans hi⟩
    | rightSq x y => exact ⟨_, ⟨i, rfl⟩, (squareCornerAt_flipZSquare_rightSq x y i).symm.trans hi⟩
    | rect f u z => exact ⟨_, ⟨revFin i, rfl⟩,
        (squareCornerAt_flipZSquare_rect f u z (revFin i)).symm.trans (by simpa using hi)⟩
  · rcases h with ⟨w, ⟨i, hi⟩, hw⟩; subst hi; cases s with
    | leftSq x y => exact ⟨i, (squareCornerAt_flipZSquare_leftSq x y i).trans hw⟩
    | rightSq x y => exact ⟨i, (squareCornerAt_flipZSquare_rightSq x y i).trans hw⟩
    | rect f u z => exact ⟨revFin i, (squareCornerAt_flipZSquare_rect f u z i).trans hw⟩
private lemma squareCorners_inter_flipZSquare {n m : ℕ} {s₁ s₂ : PrismSquare n m} {v : ℤ × ℤ × ℤ}
    (h : squareCorners s₁ ∩ squareCorners s₂ = {v}) :
    squareCorners (flipZSquare s₁) ∩ squareCorners (flipZSquare s₂) = {flipZPoint m v} := by
  rw [squareCorners_flipZSquare, squareCorners_flipZSquare,
    ← Finset.image_inter _ _ (flipZPoint_involutive m).injective, h, Finset.image_singleton]

private def rot90Point (n : ℕ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := ((n : ℤ) - v.2.1, v.1, v.2.2)
private lemma rot90Point_injective (n : ℕ) : Function.Injective (rot90Point n) := by
  rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h; simp only [rot90Point, Prod.mk.injEq] at h ⊢; omega
private lemma isCuboidCorner_rot90Point {n m : ℕ} {v : ℤ × ℤ × ℤ} :
    IsCuboidCorner n m (rot90Point n v) ↔ IsCuboidCorner n m v := by
  rcases v with ⟨x, y, z⟩; simp only [rot90Point, isCuboidCorner_mk]; omega
private def rot90Square {n m : ℕ} : PrismSquare n m → PrismSquare n m
  | .leftSq x y => .leftSq (revFin y) x
  | .rightSq x y => .rightSq (revFin y) x
  | .rect f u z => .rect (f + 1) u z
private lemma rot90Square_four {n m : ℕ} (s : PrismSquare n m) : (rot90Square^[4]) s = s := by
  cases s with
  | leftSq x y | rightSq x y => simp [Function.iterate_succ_apply', rot90Square]
  | rect f u z => simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, rot90Square,
      PrismSquare.rect.injEq, and_true]; omega
private lemma rot90Square_injective {n m : ℕ} :
    Function.Injective (rot90Square (n := n) (m := m)) := fun s₁ s₂ h ↦ by
  have := congrArg (rot90Square^[3]) h
  simpa only [← Function.iterate_succ_apply (f := rot90Square) 3, rot90Square_four] using this

private lemma perimPoint_add_n {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    perimPoint n (t + n) = ((n : ℤ) - (perimPoint n t).2, (perimPoint n t).1) := by
  have hmod : perimPoint n (t + n) = perimPoint n (t % (4 * n) + n) := by
    rw [perimPoint_eq_iff hn, Nat.mod_add_mod]
  rw [hmod, ← perimPoint_mod n t]; set r := t % (4 * n)
  have hr : r < 4 * n := Nat.mod_lt t (by omega); by_cases h1 : r < n
  · rw [Nat.add_comm r n, perimPoint_side_one hn (by omega : r ≤ n),
      perimPoint_side_zero hn (by omega : r ≤ n)]
  · by_cases h2 : r < 2 * n
    · rw [show r + n = 2 * n + (r - n) by omega, show r = n + (r - n) by omega,
        perimPoint_side_one hn (by omega), perimPoint_side_two hn (by omega)]
      ext <;> dsimp <;> omega
    · by_cases h3 : r < 3 * n
      · rw [show r + n = 3 * n + (r - 2 * n) by omega, show r = 2 * n + (r - 2 * n) by omega,
          perimPoint_side_two hn (by omega), perimPoint_side_three hn (by omega)]
        exact Prod.ext (by dsimp; omega) rfl
      · rw [show r + n = (r - 3 * n) + 4 * n by omega, perimPoint_add_four_mul,
          show r = 3 * n + (r - 3 * n) by omega, perimPoint_side_three hn (by omega),
          perimPoint_side_zero hn (by omega)]; ext <;> dsimp <;> omega
private lemma rot90Square_rect_eq {n m : ℕ} (hn : 1 ≤ n) (f : Fin 4) (u : Fin n) (z : Fin m) :
    rot90Square (.rect f u z) = rectByPerim hn (f.1 * n + u.1 + n) z := by
  dsimp only [rot90Square]; rw [← rectByPerim_face_offset hn (f + 1) u z, rectByPerim_eq_iff hn]
  refine ⟨?_, rfl⟩; have := u.2; rcases fin4_cases f with rfl | rfl | rfl | rfl
  · change (1 * n + u.1) % (4 * n) = (0 * n + u.1 + n) % (4 * n); congr 1; omega
  · change (2 * n + u.1) % (4 * n) = (1 * n + u.1 + n) % (4 * n); congr 1; omega
  · change (3 * n + u.1) % (4 * n) = (2 * n + u.1 + n) % (4 * n); congr 1; omega
  · change (0 * n + u.1) % (4 * n) = (3 * n + u.1 + n) % (4 * n)
    rw [zero_mul, zero_add, show 3 * n + u.1 + n = u.1 + 4 * n by omega, Nat.add_mod_right]
private lemma squareCornerAt_rot90Square_leftSq {n m : ℕ} (x y : Fin n) (c : Fin 4) :
    squareCornerAt (rot90Square (PrismSquare.leftSq (m := m) x y)) (c + 1) =
      rot90Point n (squareCornerAt (PrismSquare.leftSq (m := m) x y) c) := by have := y.2; (
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp [rot90Square, rot90Point] <;> omega)
private lemma squareCornerAt_rot90Square_rightSq {n m : ℕ} (x y : Fin n) (c : Fin 4) :
    squareCornerAt (rot90Square (PrismSquare.rightSq (m := m) x y)) (c + 1) =
      rot90Point n (squareCornerAt (PrismSquare.rightSq (m := m) x y) c) := by have := y.2; (
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp [rot90Square, rot90Point] <;> omega)
private lemma squareCornerAt_rot90Square_rect {n m : ℕ} (f : Fin 4) (u : Fin n) (z : Fin m)
    (c : Fin 4) : squareCornerAt (rot90Square (.rect f u z)) c =
      rot90Point n (squareCornerAt (.rect f u z) c) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt u.pos; rw [rot90Square_rect_eq hn]
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp [rot90Point, perimPoint_add_n hn,
    show f.1 * n + u.1 + n + 1 = (f.1 * n + u.1 + 1) + n by omega]
private lemma squareCorners_rot90Square {n m : ℕ} (s : PrismSquare n m) :
    squareCorners (rot90Square s) = (squareCorners s).image (rot90Point n) := by
  ext v; simp only [mem_squareCorners_iff, Finset.mem_image]; refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · cases s with
    | leftSq x y => exact ⟨_, ⟨i - 1, rfl⟩,
        (squareCornerAt_rot90Square_leftSq x y (i - 1)).symm.trans (by simpa using hi)⟩
    | rightSq x y => exact ⟨_, ⟨i - 1, rfl⟩,
        (squareCornerAt_rot90Square_rightSq x y (i - 1)).symm.trans (by simpa using hi)⟩
    | rect f u z => exact ⟨_, ⟨i, rfl⟩, (squareCornerAt_rot90Square_rect f u z i).symm.trans hi⟩
  · rcases h with ⟨w, ⟨i, hi⟩, hw⟩; subst hi; cases s with
    | leftSq x y => exact ⟨i + 1, (squareCornerAt_rot90Square_leftSq x y i).trans hw⟩
    | rightSq x y => exact ⟨i + 1, (squareCornerAt_rot90Square_rightSq x y i).trans hw⟩
    | rect f u z => exact ⟨i, (squareCornerAt_rot90Square_rect f u z i).trans hw⟩
private lemma squareCorners_inter_iterate_rot90 {n m : ℕ} (d : ℕ) {s₁ s₂ : PrismSquare n m}
    {v : ℤ × ℤ × ℤ} : squareCorners (rot90Square^[d] s₁) ∩ squareCorners (rot90Square^[d] s₂) =
      {(rot90Point n)^[d] v} ↔ squareCorners s₁ ∩ squareCorners s₂ = {v} := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', squareCorners_rot90Square, squareCorners_rot90Square,
      ← Finset.image_inter _ _ (rot90Point_injective n), ← Finset.image_singleton,
      (Finset.image_injective (rot90Point_injective n)).eq_iff, ih]
private lemma isCuboidCorner_iterate_rot90 {n m : ℕ} (d : ℕ) {v : ℤ × ℤ × ℤ} :
    IsCuboidCorner n m ((rot90Point n)^[d] v) ↔ IsCuboidCorner n m v := by induction d with
  | zero => exact Iff.rfl
  | succ d ih => rw [Function.iterate_succ_apply', isCuboidCorner_rot90Point, ih]

private lemma adj_of_inter_mod {n m : ℕ} {s₁ s₂ : PrismSquare n m} {vx vy vz : ℤ} (c : ℕ)
    {b : Bool} (hinter : squareCorners s₁ ∩ squareCorners s₂ = {(vx, vy, vz)})
    (hb : b = decide (Odd c)) (hmod : (vx + vy + vz) % 2 = (c : ℤ) % 2) :
    (localDiagGraph n m).Adj (s₁, b) (s₂, b) := by
  subst hb; rw [localDiagGraph_adj_def]; refine ⟨rfl, (vx, vy, vz), hinter, ?_⟩
  dsimp only; rw [vertexParity_mk]; simp only [← Int.odd_natCast, Int.odd_iff, hmod]
private lemma inter_leftSq_pos (n m x y : ℕ) (hx : x + 1 < n) (hy : y + 1 < n) :
    squareCorners (PrismSquare.leftSq (m := m) ⟨x, Nat.lt_of_succ_lt hx⟩ ⟨y, Nat.lt_of_succ_lt hy⟩)
        ∩ squareCorners (PrismSquare.leftSq (m := m) ⟨x + 1, hx⟩ ⟨y + 1, hy⟩) =
      {((x : ℤ) + 1, (y : ℤ) + 1, 0)} := by
  ext ⟨vx, vy, vz⟩; simp only [Finset.mem_inter, Finset.mem_singleton, mem_squareCorners_leftSq_iff,
    Prod.mk.injEq]; push_cast; omega
private lemma inter_leftSq_neg (n m x y : ℕ) (hx : x + 1 < n) (hy : y + 1 < n) :
    squareCorners (PrismSquare.leftSq (m := m) ⟨x, Nat.lt_of_succ_lt hx⟩ ⟨y + 1, hy⟩) ∩
        squareCorners (PrismSquare.leftSq (m := m) ⟨x + 1, hx⟩ ⟨y, Nat.lt_of_succ_lt hy⟩) =
      {((x : ℤ) + 1, (y : ℤ) + 1, 0)} := by
  ext ⟨vx, vy, vz⟩; simp only [Finset.mem_inter, Finset.mem_singleton, mem_squareCorners_leftSq_iff,
    Prod.mk.injEq]; push_cast; omega

/-- Positive-slope intra-face diagonal adjacency on the left `n × n` square face. -/
theorem adj_localDiagGraph_leftSq_pos {n m x y : ℕ} (hx : x + 1 < n) (hy : y + 1 < n)
    {b : Bool} (hb : b = decide (Odd (x + y))) :
    (localDiagGraph n m).Adj (.leftSq ⟨x, Nat.lt_of_succ_lt hx⟩ ⟨y, Nat.lt_of_succ_lt hy⟩, b)
      (.leftSq ⟨x + 1, hx⟩ ⟨y + 1, hy⟩, b) :=
  adj_of_inter_mod (x + y) (inter_leftSq_pos n m x y hx hy) hb (by push_cast; omega)

/-- Negative-slope intra-face diagonal adjacency on the left `n × n` square face. -/
theorem adj_localDiagGraph_leftSq_neg {n m x y : ℕ} (hx : x + 1 < n) (hy : y + 1 < n)
    {b : Bool} (hb : b = decide (Odd (x + y))) :
    (localDiagGraph n m).Adj (.leftSq ⟨x, Nat.lt_of_succ_lt hx⟩ ⟨y + 1, hy⟩, b)
      (.leftSq ⟨x + 1, hx⟩ ⟨y, Nat.lt_of_succ_lt hy⟩, b) :=
  adj_of_inter_mod (x + y) (inter_leftSq_neg n m x y hx hy) hb (by push_cast; omega)

/-- Positive-slope intra-face diagonal adjacency on the right `n × n` square face. -/
theorem adj_localDiagGraph_rightSq_pos {n m x y : ℕ} (hx : x + 1 < n) (hy : y + 1 < n)
    {b : Bool} (hb : b = decide (Odd (x + y + m))) :
    (localDiagGraph n m).Adj (.rightSq ⟨x, Nat.lt_of_succ_lt hx⟩ ⟨y, Nat.lt_of_succ_lt hy⟩, b)
      (.rightSq ⟨x + 1, hx⟩ ⟨y + 1, hy⟩, b) :=
  adj_of_inter_mod (x + y + m) (by simpa [flipZSquare, flipZPoint] using
    squareCorners_inter_flipZSquare (inter_leftSq_pos n m x y hx hy)) hb (by push_cast; omega)

/-- Negative-slope intra-face diagonal adjacency on the right `n × n` square face. -/
theorem adj_localDiagGraph_rightSq_neg {n m x y : ℕ} (hx : x + 1 < n) (hy : y + 1 < n)
    {b : Bool} (hb : b = decide (Odd (x + y + m))) :
    (localDiagGraph n m).Adj (.rightSq ⟨x, Nat.lt_of_succ_lt hx⟩ ⟨y + 1, hy⟩, b)
      (.rightSq ⟨x + 1, hx⟩ ⟨y, Nat.lt_of_succ_lt hy⟩, b) :=
  adj_of_inter_mod (x + y + m) (by simpa [flipZSquare, flipZPoint] using
    squareCorners_inter_flipZSquare (inter_leftSq_neg n m x y hx hy)) hb (by push_cast; omega)

private lemma perimPoint_ne_add_two {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    perimPoint n t ≠ perimPoint n (t + 2) := by
  rw [ne_eq, perimPoint_eq_iff hn]
  have h1 : t % (4 * n) + 4 * (n * (t / (4 * n))) = t := by
    rw [← Nat.mul_assoc]; exact Nat.mod_add_div t (4 * n)
  have h2 : (t + 2) % (4 * n) + 4 * (n * ((t + 2) / (4 * n))) = t + 2 := by
    rw [← Nat.mul_assoc]; exact Nat.mod_add_div (t + 2) (4 * n)
  intro heq; rw [heq] at h1; omega
private lemma inter_rectByPerim_pos {n m : ℕ} (hn : 1 ≤ n) (t z : ℕ) (hz : z + 1 < m) :
    squareCorners (rectByPerim hn t ⟨z, Nat.lt_of_succ_lt hz⟩) ∩
      squareCorners (rectByPerim hn (t + 1) ⟨z + 1, hz⟩) =
        {((perimPoint n (t + 1)).1, (perimPoint n (t + 1)).2, (z : ℤ) + 1)} := by
  have hne := perimPoint_ne_add_two hn t; ext ⟨vx, vy, vz⟩
  simp only [Finset.mem_inter, Finset.mem_singleton, mem_squareCorners_rectByPerim_iff hn]; dsimp
  refine ⟨fun ⟨⟨hp1, hz1⟩, ⟨hp2, hz2⟩⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hvz : vz = (z : ℤ) + 1 := by omega
    rcases hp1 with hp1 | hp1 <;> rcases hp2 with hp2 | hp2 <;> [
      (simp only [Prod.ext_iff] at hp2 ⊢; exact ⟨hp2.1, hp2.2, hvz⟩);
      exact False.elim (hne (hp1.symm.trans hp2));
      (simp only [Prod.ext_iff] at hp1 ⊢; exact ⟨hp1.1, hp1.2, hvz⟩);
      (simp only [Prod.ext_iff] at hp1 ⊢; exact ⟨hp1.1, hp1.2, hvz⟩)]
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨⟨Or.inr rfl, Or.inr rfl⟩, ⟨Or.inl rfl, Or.inl rfl⟩⟩
private lemma inter_rectByPerim_neg {n m : ℕ} (hn : 1 ≤ n) (t z : ℕ) (hz : z + 1 < m) :
    squareCorners (rectByPerim hn (t + 1) ⟨z, Nat.lt_of_succ_lt hz⟩) ∩
      squareCorners (rectByPerim hn t ⟨z + 1, hz⟩) =
        {((perimPoint n (t + 1)).1, (perimPoint n (t + 1)).2, (z : ℤ) + 1)} := by
  have hne := perimPoint_ne_add_two hn t; ext ⟨vx, vy, vz⟩
  simp only [Finset.mem_inter, Finset.mem_singleton, mem_squareCorners_rectByPerim_iff hn]; dsimp
  refine ⟨fun ⟨⟨hp1, hz1⟩, ⟨hp2, hz2⟩⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hvz : vz = (z : ℤ) + 1 := by omega
    rcases hp1 with hp1 | hp1 <;> rcases hp2 with hp2 | hp2 <;> [
      (simp only [Prod.ext_iff] at hp1 ⊢; exact ⟨hp1.1, hp1.2, hvz⟩);
      (simp only [Prod.ext_iff] at hp1 ⊢; exact ⟨hp1.1, hp1.2, hvz⟩);
      exact False.elim (hne (hp2.symm.trans hp1));
      (simp only [Prod.ext_iff] at hp2 ⊢; exact ⟨hp2.1, hp2.2, hvz⟩)]
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, ⟨Or.inr rfl, Or.inl rfl⟩⟩

private lemma parity_rect_succ {n : ℕ} (hn : 1 ≤ n) (t z : ℕ) :
    vertexParity ((perimPoint n (t + 1)).1, (perimPoint n (t + 1)).2, (z : ℤ) + 1) =
      decide (Odd (n + t + z)) := by
  have hv := vertexParity_perimPoint hn (t + 1) (z + 1); push_cast at hv; rw [hv]
  have hm2 : ((n + (t + 1) + (z + 1) : ℕ) : ℤ) % 2 = ((n + t + z : ℕ) : ℤ) % 2 := by
    push_cast; omega
  simp only [← Int.odd_natCast, Int.odd_iff, hm2]

/-- Positive-slope diagonal adjacency along the `4 * n × m` lateral cylinder. -/
theorem adj_localDiagGraph_rect_pos {n m : ℕ} (hn : 1 ≤ n) (t : ℕ) {z : ℕ} (hz : z + 1 < m)
    {b : Bool} (hb : b = decide (Odd (n + t + z))) : (localDiagGraph n m).Adj
      (rectByPerim hn t ⟨z, Nat.lt_of_succ_lt hz⟩, b) (rectByPerim hn (t + 1) ⟨z + 1, hz⟩, b) :=
  (localDiagGraph_adj_def _ _).2 ⟨rfl, _, inter_rectByPerim_pos hn t z hz,
    hb ▸ parity_rect_succ hn t z⟩

/-- Negative-slope diagonal adjacency along the `4 * n × m` lateral cylinder. -/
theorem adj_localDiagGraph_rect_neg {n m : ℕ} (hn : 1 ≤ n) (t : ℕ) {z : ℕ} (hz : z + 1 < m)
    {b : Bool} (hb : b = decide (Odd (n + t + z))) : (localDiagGraph n m).Adj
      (rectByPerim hn (t + 1) ⟨z, Nat.lt_of_succ_lt hz⟩, b) (rectByPerim hn t ⟨z + 1, hz⟩, b) :=
  (localDiagGraph_adj_def _ _).2 ⟨rfl, _, inter_rectByPerim_neg hn t z hz,
    hb ▸ parity_rect_succ hn t z⟩

private abbrev subOneLt {k : ℕ} (hk : 1 ≤ k) : k - 1 < k := Nat.sub_lt hk zero_lt_one
private abbrev subLtOfLt {j n : ℕ} (hjn : j < n) : j - 1 < n :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjn
private abbrev subSubLt {j n : ℕ} (hn : 1 ≤ n) (hj1 : 1 ≤ j) : n - j - 1 < n :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hn hj1)
private lemma inter_leftSq_rect_side0_pos {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hj1 : 1 ≤ j)
    (hjn : j < n) : squareCorners (PrismSquare.leftSq (m := m) ⟨n - 1, subOneLt hn⟩
      ⟨j - 1, subLtOfLt hjn⟩) ∩ squareCorners (rectByPerim hn j ⟨0, hm⟩) =
        {((n : ℤ), (j : ℤ), 0)} := by
  ext ⟨vx, vy, vz⟩; simp only [Finset.mem_inter, Finset.mem_singleton, mem_squareCorners_leftSq_iff,
    mem_squareCorners_rectByPerim_iff hn, perimPoint_side_zero hn (by omega : j ≤ n),
    perimPoint_side_zero hn (by omega : j + 1 ≤ n), Prod.mk.injEq]; dsimp; omega
private lemma inter_leftSq_rect_side0_neg {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hj1 : 1 ≤ j)
    (hjn : j < n) : squareCorners (PrismSquare.leftSq (m := m) ⟨n - 1, subOneLt hn⟩ ⟨j, hjn⟩) ∩
      squareCorners (rectByPerim hn (j - 1) ⟨0, hm⟩) = {((n : ℤ), (j : ℤ), 0)} := by
  ext ⟨vx, vy, vz⟩; simp only [Finset.mem_inter, Finset.mem_singleton, mem_squareCorners_leftSq_iff,
    mem_squareCorners_rectByPerim_iff hn, show j - 1 + 1 = j by omega,
    perimPoint_side_zero hn (by omega : j - 1 ≤ n), perimPoint_side_zero hn (by omega : j ≤ n),
    Prod.mk.injEq]; dsimp; omega
private lemma inter_leftSq_rect_side1_pos {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hj1 : 1 ≤ j)
    (hjn : j < n) : squareCorners (PrismSquare.leftSq (m := m) ⟨n - j, Nat.sub_lt hn hj1⟩
      ⟨n - 1, subOneLt hn⟩) ∩ squareCorners (rectByPerim hn (n + j) ⟨0, hm⟩) =
        {((n : ℤ) - j, (n : ℤ), 0)} := by
  ext ⟨vx, vy, vz⟩; simp only [Finset.mem_inter, Finset.mem_singleton, mem_squareCorners_leftSq_iff,
    mem_squareCorners_rectByPerim_iff hn, show n + j + 1 = n + (j + 1) by omega,
    perimPoint_side_one hn (by omega : j ≤ n), perimPoint_side_one hn (by omega : j + 1 ≤ n),
    Prod.mk.injEq]; dsimp; omega
private lemma inter_leftSq_rect_side1_neg {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hj1 : 1 ≤ j)
    (hjn : j < n) : squareCorners (PrismSquare.leftSq (m := m) ⟨n - j - 1, subSubLt hn hj1⟩
      ⟨n - 1, subOneLt hn⟩) ∩ squareCorners (rectByPerim hn (n + j - 1) ⟨0, hm⟩) =
        {((n : ℤ) - j, (n : ℤ), 0)} := by
  ext ⟨vx, vy, vz⟩; simp only [Finset.mem_inter, Finset.mem_singleton, mem_squareCorners_leftSq_iff,
    mem_squareCorners_rectByPerim_iff hn, show n + j - 1 = n + (j - 1) by omega,
    show n + (j - 1) + 1 = n + j by omega, perimPoint_side_one hn (by omega : j - 1 ≤ n),
    perimPoint_side_one hn (by omega : j ≤ n), Prod.mk.injEq]; dsimp; omega
private lemma inter_leftSq_rect_side2_pos {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hj1 : 1 ≤ j)
    (hjn : j < n) : squareCorners (PrismSquare.leftSq (m := m) ⟨0, hn⟩ ⟨n - j, Nat.sub_lt hn hj1⟩) ∩
      squareCorners (rectByPerim hn (2 * n + j) ⟨0, hm⟩) = {(0, (n : ℤ) - j, 0)} := by
  ext ⟨vx, vy, vz⟩; simp only [Finset.mem_inter, Finset.mem_singleton, mem_squareCorners_leftSq_iff,
    mem_squareCorners_rectByPerim_iff hn, show 2 * n + j + 1 = 2 * n + (j + 1) by omega,
    perimPoint_side_two hn (by omega : j ≤ n), perimPoint_side_two hn (by omega : j + 1 ≤ n),
    Prod.mk.injEq]; dsimp; omega
private lemma inter_leftSq_rect_side2_neg {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hj1 : 1 ≤ j)
    (hjn : j < n) : squareCorners (PrismSquare.leftSq (m := m) ⟨0, hn⟩ ⟨n - j - 1, subSubLt hn hj1⟩)
      ∩ squareCorners (rectByPerim hn (2 * n + j - 1) ⟨0, hm⟩) = {(0, (n : ℤ) - j, 0)} := by
  ext ⟨vx, vy, vz⟩; simp only [Finset.mem_inter, Finset.mem_singleton, mem_squareCorners_leftSq_iff,
    mem_squareCorners_rectByPerim_iff hn, show 2 * n + j - 1 = 2 * n + (j - 1) by omega,
    show 2 * n + (j - 1) + 1 = 2 * n + j by omega, perimPoint_side_two hn (by omega : j - 1 ≤ n),
    perimPoint_side_two hn (by omega : j ≤ n), Prod.mk.injEq]; dsimp; omega
private lemma inter_leftSq_rect_side3_pos {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hj1 : 1 ≤ j)
    (hjn : j < n) : squareCorners (PrismSquare.leftSq (m := m) ⟨j - 1, subLtOfLt hjn⟩ ⟨0, hn⟩) ∩
      squareCorners (rectByPerim hn (3 * n + j) ⟨0, hm⟩) = {((j : ℤ), 0, 0)} := by
  ext ⟨vx, vy, vz⟩; simp only [Finset.mem_inter, Finset.mem_singleton, mem_squareCorners_leftSq_iff,
    mem_squareCorners_rectByPerim_iff hn, show 3 * n + j + 1 = 3 * n + (j + 1) by omega,
    perimPoint_side_three hn (by omega : j ≤ n), perimPoint_side_three hn (by omega : j + 1 ≤ n),
    Prod.mk.injEq]; dsimp; omega
private lemma inter_leftSq_rect_side3_neg {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hj1 : 1 ≤ j)
    (hjn : j < n) : squareCorners (PrismSquare.leftSq (m := m) ⟨j, hjn⟩ ⟨0, hn⟩) ∩
      squareCorners (rectByPerim hn (3 * n + j - 1) ⟨0, hm⟩) = {((j : ℤ), 0, 0)} := by
  ext ⟨vx, vy, vz⟩; simp only [Finset.mem_inter, Finset.mem_singleton, mem_squareCorners_leftSq_iff,
    mem_squareCorners_rectByPerim_iff hn, show 3 * n + j - 1 = 3 * n + (j - 1) by omega,
    show 3 * n + (j - 1) + 1 = 3 * n + j by omega, perimPoint_side_three hn (by omega : j - 1 ≤ n),
    perimPoint_side_three hn (by omega : j ≤ n), Prod.mk.injEq]; dsimp; omega

/-- Cross-edge adjacency between `leftSq` and `rect` (`z = 0`) across side `0` (`+`). -/
theorem adj_localDiagGraph_leftSq_rect_side0_pos {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjn : j < n) {b : Bool} (hb : b = decide (Odd (n + j))) :
    (localDiagGraph n m).Adj (.leftSq ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjn⟩, b) (rectByPerim hn j ⟨0, hm⟩, b) :=
  adj_of_inter_mod (n + j) (inter_leftSq_rect_side0_pos hn hm hj1 hjn) hb (by push_cast; omega)
/-- Cross-edge adjacency between `leftSq` and `rect` (`z = 0`) across side `0` (`-`). -/
theorem adj_localDiagGraph_leftSq_rect_side0_neg {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjn : j < n) {b : Bool} (hb : b = decide (Odd (n + j))) :
    (localDiagGraph n m).Adj (.leftSq ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ⟨j, hjn⟩, b)
      (rectByPerim hn (j - 1) ⟨0, hm⟩, b) :=
  adj_of_inter_mod (n + j) (inter_leftSq_rect_side0_neg hn hm hj1 hjn) hb (by push_cast; omega)
/-- Cross-edge adjacency between `leftSq` and `rect` (`z = 0`) across side `1` (`+`). -/
theorem adj_localDiagGraph_leftSq_rect_side1_pos {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjn : j < n) {b : Bool} (hb : b = decide (Odd (2 * n + j))) :
    (localDiagGraph n m).Adj (.leftSq ⟨n - j, Nat.sub_lt hn hj1⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩,
      b) (rectByPerim hn (n + j) ⟨0, hm⟩, b) :=
  adj_of_inter_mod (2 * n + j) (inter_leftSq_rect_side1_pos hn hm hj1 hjn) hb (by push_cast; omega)
/-- Cross-edge adjacency between `leftSq` and `rect` (`z = 0`) across side `1` (`-`). -/
theorem adj_localDiagGraph_leftSq_rect_side1_neg {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjn : j < n) {b : Bool} (hb : b = decide (Odd (2 * n + j))) :
    (localDiagGraph n m).Adj (.leftSq
      ⟨n - j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hn hj1)⟩
      ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, b) (rectByPerim hn (n + j - 1) ⟨0, hm⟩, b) :=
  adj_of_inter_mod (2 * n + j) (inter_leftSq_rect_side1_neg hn hm hj1 hjn) hb (by push_cast; omega)
/-- Cross-edge adjacency between `leftSq` and `rect` (`z = 0`) across side `2` (`+`). -/
theorem adj_localDiagGraph_leftSq_rect_side2_pos {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjn : j < n) {b : Bool} (hb : b = decide (Odd (3 * n + j))) :
    (localDiagGraph n m).Adj (.leftSq ⟨0, hn⟩ ⟨n - j, Nat.sub_lt hn hj1⟩, b)
      (rectByPerim hn (2 * n + j) ⟨0, hm⟩, b) :=
  adj_of_inter_mod (3 * n + j) (inter_leftSq_rect_side2_pos hn hm hj1 hjn) hb (by push_cast; omega)
/-- Cross-edge adjacency between `leftSq` and `rect` (`z = 0`) across side `2` (`-`). -/
theorem adj_localDiagGraph_leftSq_rect_side2_neg {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjn : j < n) {b : Bool} (hb : b = decide (Odd (3 * n + j))) :
    (localDiagGraph n m).Adj (.leftSq ⟨0, hn⟩
      ⟨n - j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hn hj1)⟩, b)
      (rectByPerim hn (2 * n + j - 1) ⟨0, hm⟩, b) :=
  adj_of_inter_mod (3 * n + j) (inter_leftSq_rect_side2_neg hn hm hj1 hjn) hb (by push_cast; omega)
/-- Cross-edge adjacency between `leftSq` and `rect` (`z = 0`) across side `3` (`+`). -/
theorem adj_localDiagGraph_leftSq_rect_side3_pos {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjn : j < n) {b : Bool} (hb : b = decide (Odd (4 * n + j))) :
    (localDiagGraph n m).Adj (.leftSq ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjn⟩ ⟨0, hn⟩, b)
      (rectByPerim hn (3 * n + j) ⟨0, hm⟩, b) :=
  adj_of_inter_mod (4 * n + j) (inter_leftSq_rect_side3_pos hn hm hj1 hjn) hb (by push_cast; omega)
/-- Cross-edge adjacency between `leftSq` and `rect` (`z = 0`) across side `3` (`-`). -/
theorem adj_localDiagGraph_leftSq_rect_side3_neg {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjn : j < n) {b : Bool} (hb : b = decide (Odd (4 * n + j))) :
    (localDiagGraph n m).Adj (.leftSq ⟨j, hjn⟩ ⟨0, hn⟩, b)
      (rectByPerim hn (3 * n + j - 1) ⟨0, hm⟩, b) :=
  adj_of_inter_mod (4 * n + j) (inter_leftSq_rect_side3_neg hn hm hj1 hjn) hb (by push_cast; omega)
private lemma inter_rightSq_of_leftSq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {x y : Fin n} {t : ℕ}
    {vx vy : ℤ} (h : squareCorners (PrismSquare.leftSq (m := m) x y) ∩
      squareCorners (rectByPerim hn t ⟨0, hm⟩) = {(vx, vy, 0)}) :
    squareCorners (PrismSquare.rightSq (m := m) x y) ∩
      squareCorners (rectByPerim hn t ⟨m - 1, subOneLt hm⟩) = {(vx, vy, (m : ℤ))} := by
  have hf := squareCorners_inter_flipZSquare h
  have hrev : revFin (⟨0, hm⟩ : Fin m) = ⟨m - 1, subOneLt hm⟩ := Fin.ext rfl
  rwa [flipZSquare, flipZSquare_rectByPerim, hrev,
    show flipZPoint m (vx, vy, 0) = (vx, vy, (m : ℤ)) by simp [flipZPoint]] at hf
/-- Cross-edge adjacency between `rightSq` and `rect` (`z = m - 1`) across side `0` (`+`). -/
theorem adj_localDiagGraph_rightSq_rect_side0_pos {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjn : j < n) {b : Bool} (hb : b = decide (Odd (n + j + m))) :
    (localDiagGraph n m).Adj (.rightSq ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjn⟩, b)
      (rectByPerim hn j ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, b) :=
  adj_of_inter_mod (n + j + m) (inter_rightSq_of_leftSq hn hm
    (inter_leftSq_rect_side0_pos hn hm hj1 hjn)) hb (by push_cast; omega)
/-- Cross-edge adjacency between `rightSq` and `rect` (`z = m - 1`) across side `0` (`-`). -/
theorem adj_localDiagGraph_rightSq_rect_side0_neg {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjn : j < n) {b : Bool} (hb : b = decide (Odd (n + j + m))) :
    (localDiagGraph n m).Adj (.rightSq ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ⟨j, hjn⟩, b)
      (rectByPerim hn (j - 1) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, b) :=
  adj_of_inter_mod (n + j + m) (inter_rightSq_of_leftSq hn hm
    (inter_leftSq_rect_side0_neg hn hm hj1 hjn)) hb (by push_cast; omega)
/-- Cross-edge adjacency between `rightSq` and `rect` (`z = m - 1`) across side `1` (`+`). -/
theorem adj_localDiagGraph_rightSq_rect_side1_pos {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjn : j < n) {b : Bool} (hb : b = decide (Odd (2 * n + j + m))) :
    (localDiagGraph n m).Adj (.rightSq ⟨n - j, Nat.sub_lt hn hj1⟩
      ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, b)
      (rectByPerim hn (n + j) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, b) :=
  adj_of_inter_mod (2 * n + j + m) (inter_rightSq_of_leftSq hn hm
    (inter_leftSq_rect_side1_pos hn hm hj1 hjn)) hb (by push_cast; omega)
/-- Cross-edge adjacency between `rightSq` and `rect` (`z = m - 1`) across side `1` (`-`). -/
theorem adj_localDiagGraph_rightSq_rect_side1_neg {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjn : j < n) {b : Bool} (hb : b = decide (Odd (2 * n + j + m))) :
    (localDiagGraph n m).Adj (.rightSq
      ⟨n - j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hn hj1)⟩
      ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, b)
      (rectByPerim hn (n + j - 1) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, b) :=
  adj_of_inter_mod (2 * n + j + m) (inter_rightSq_of_leftSq hn hm
    (inter_leftSq_rect_side1_neg hn hm hj1 hjn)) hb (by push_cast; omega)
/-- Cross-edge adjacency between `rightSq` and `rect` (`z = m - 1`) across side `2` (`+`). -/
theorem adj_localDiagGraph_rightSq_rect_side2_pos {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjn : j < n) {b : Bool} (hb : b = decide (Odd (3 * n + j + m))) :
    (localDiagGraph n m).Adj (.rightSq ⟨0, hn⟩ ⟨n - j, Nat.sub_lt hn hj1⟩, b)
      (rectByPerim hn (2 * n + j) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, b) :=
  adj_of_inter_mod (3 * n + j + m) (inter_rightSq_of_leftSq hn hm
    (inter_leftSq_rect_side2_pos hn hm hj1 hjn)) hb (by push_cast; omega)
/-- Cross-edge adjacency between `rightSq` and `rect` (`z = m - 1`) across side `2` (`-`). -/
theorem adj_localDiagGraph_rightSq_rect_side2_neg {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjn : j < n) {b : Bool} (hb : b = decide (Odd (3 * n + j + m))) :
    (localDiagGraph n m).Adj (.rightSq ⟨0, hn⟩
      ⟨n - j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hn hj1)⟩, b)
      (rectByPerim hn (2 * n + j - 1) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, b) :=
  adj_of_inter_mod (3 * n + j + m) (inter_rightSq_of_leftSq hn hm
    (inter_leftSq_rect_side2_neg hn hm hj1 hjn)) hb (by push_cast; omega)
/-- Cross-edge adjacency between `rightSq` and `rect` (`z = m - 1`) across side `3` (`+`). -/
theorem adj_localDiagGraph_rightSq_rect_side3_pos {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjn : j < n) {b : Bool} (hb : b = decide (Odd (4 * n + j + m))) :
    (localDiagGraph n m).Adj (.rightSq ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjn⟩ ⟨0, hn⟩, b)
      (rectByPerim hn (3 * n + j) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, b) :=
  adj_of_inter_mod (4 * n + j + m) (inter_rightSq_of_leftSq hn hm
    (inter_leftSq_rect_side3_pos hn hm hj1 hjn)) hb (by push_cast; omega)
/-- Cross-edge adjacency between `rightSq` and `rect` (`z = m - 1`) across side `3` (`-`). -/
theorem adj_localDiagGraph_rightSq_rect_side3_neg {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjn : j < n) {b : Bool} (hb : b = decide (Odd (4 * n + j + m))) :
    (localDiagGraph n m).Adj (.rightSq ⟨j, hjn⟩ ⟨0, hn⟩, b)
      (rectByPerim hn (3 * n + j - 1) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, b) :=
  adj_of_inter_mod (4 * n + j + m) (inter_rightSq_of_leftSq hn hm
    (inter_leftSq_rect_side3_neg hn hm hj1 hjn)) hb (by push_cast; omega)

/-! ### Explicit Partial Continuation `stepAcross` and Adjacency Characterization -/

private lemma corner_nn0_neighbors {n m : ℕ} (s : PrismSquare n m)
    (hv : ((n : ℤ), (n : ℤ), 0) ∈ squareCorners s) :
    let nx : ℤ × ℤ × ℤ := ((n : ℤ) - 1, (n : ℤ), 0)
    let ny : ℤ × ℤ × ℤ := ((n : ℤ), (n : ℤ) - 1, 0); let nz : ℤ × ℤ × ℤ := ((n : ℤ), (n : ℤ), 1)
    (nx ∈ squareCorners s ∧ ny ∈ squareCorners s) ∨ (nx ∈ squareCorners s ∧ nz ∈ squareCorners s) ∨
      (ny ∈ squareCorners s ∧ nz ∈ squareCorners s) := by
  have hn : 1 ≤ n := one_le_of_prismSquare s; dsimp only; cases s with
  | leftSq x y => rw [mem_squareCorners_leftSq_iff] at hv; refine Or.inl ⟨?_, ?_⟩
                  · rw [mem_squareCorners_leftSq_iff]; have := x.2; dsimp at hv ⊢; omega
                  · rw [mem_squareCorners_leftSq_iff]; have := y.2; dsimp at hv ⊢; omega
  | rightSq x y => rw [mem_squareCorners_rightSq_iff] at hv; refine Or.inl ⟨?_, ?_⟩
                   · rw [mem_squareCorners_rightSq_iff]; have := x.2; dsimp at hv ⊢; omega
                   · rw [mem_squareCorners_rightSq_iff]; have := y.2; dsimp at hv ⊢; omega
  | rect f u z =>
    rw [← rectByPerim_face_offset hn f u z] at hv ⊢; have hlt := face_offset_lt_four_mul f u
    set t := f.1 * n + u.1; rw [mem_squareCorners_rectByPerim_iff hn] at hv
    rcases hv with ⟨hxy, hz⟩; have hz1 : (1 : ℤ) = z.1 ∨ (1 : ℤ) = (z.1 : ℤ) + 1 := by
      dsimp at hz; omega
    dsimp at hxy; rw [(perimPoint_side_zero hn le_rfl).symm, perimPoint_eq_iff hn,
      perimPoint_eq_iff hn, Nat.mod_eq_of_lt (by omega : n < 4 * n), Nat.mod_eq_of_lt hlt] at hxy
    rcases hxy with ht | ht
    · rw [← ht]; refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rw [mem_squareCorners_rectByPerim_iff hn, perimPoint_side_one hn hn]; exact ⟨Or.inr rfl, hz⟩
      · rw [mem_squareCorners_rectByPerim_iff hn, perimPoint_side_zero hn le_rfl]
        exact ⟨Or.inl rfl, hz1⟩
    · have ht' : t = n - 1 := by rcases eq_or_lt_of_le (by omega : t + 1 ≤ 4 * n) with heq | hlt'
                                 · rw [heq, Nat.mod_self] at ht; omega
                                 · rw [Nat.mod_eq_of_lt hlt'] at ht; omega
      rw [ht']; refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rw [mem_squareCorners_rectByPerim_iff hn, perimPoint_side_zero hn (by omega : n - 1 ≤ n)]
        exact ⟨Or.inl (Prod.ext rfl (by dsimp; omega)), hz⟩
      · rw [mem_squareCorners_rectByPerim_iff hn, show n - 1 + 1 = n by omega,
          perimPoint_side_zero hn le_rfl]; exact ⟨Or.inr rfl, hz1⟩

/-- No two unit squares on the prism surface intersect solely at a cuboid corner `v`. -/
theorem not_adj_across_isCuboidCorner {n m : ℕ} {s₁ s₂ : PrismSquare n m} {v : ℤ × ℤ × ℤ}
    (hc : IsCuboidCorner n m v) : squareCorners s₁ ∩ squareCorners s₂ ≠ {v} := by
  have hn : 1 ≤ n := one_le_of_prismSquare s₁; have hbase : ∀ a b : PrismSquare n m,
      squareCorners a ∩ squareCorners b ≠ {((n : ℤ), (n : ℤ), 0)} := by
    intro a b hab; have hmem := Finset.mem_inter.mp (hab ▸ Finset.mem_singleton_self _)
    have h1 := corner_nn0_neighbors a hmem.1; have h2 := corner_nn0_neighbors b hmem.2
    have hnx : (((n : ℤ) - 1, (n : ℤ), (0 : ℤ))) ≠ ((n : ℤ), (n : ℤ), 0) := by simp
    have hny : (((n : ℤ), (n : ℤ) - 1, (0 : ℤ))) ≠ ((n : ℤ), (n : ℤ), 0) := by simp
    have hnz : (((n : ℤ), (n : ℤ), (1 : ℤ))) ≠ ((n : ℤ), (n : ℤ), 0) := by simp
    have heq : ∀ {w}, w ∈ squareCorners a → w ∈ squareCorners b → w = ((n : ℤ), (n : ℤ), 0) :=
      fun hw1 hw2 ↦ Finset.mem_singleton.mp (hab ▸ Finset.mem_inter.mpr ⟨hw1, hw2⟩)
    rcases h1 with ⟨hx1, hy1⟩ | ⟨hx1, hz1⟩ | ⟨hy1, hz1⟩ <;>
      rcases h2 with ⟨hx2, hy2⟩ | ⟨hx2, hz2⟩ | ⟨hy2, hz2⟩ <;>
      first | exact hnx (heq hx1 hx2) | exact hny (heq hy1 hy2) | exact hnz (heq hz1 hz2)
  intro hinter; rcases v with ⟨vx, vy, vz⟩; rw [isCuboidCorner_mk] at hc
  rcases hc with ⟨hcx, hcy, hcz⟩
  suffices hrot : ∀ (a b : PrismSquare n m) {x y : ℤ}, (x = 0 ∨ x = n) → (y = 0 ∨ y = n) →
      squareCorners a ∩ squareCorners b ≠ {(x, y, 0)} by
    rcases hcz with rfl | rfl
    · exact hrot s₁ s₂ hcx hcy hinter
    · have hf := squareCorners_inter_flipZSquare hinter; simp only [flipZPoint, sub_self] at hf
      exact hrot (flipZSquare s₁) (flipZSquare s₂) hcx hcy hf
  intro a b x y hx hy hab
  let d : ℕ := if x = n then if y = n then 0 else 1 else if y = 0 then 2 else 3
  have hpt : (rot90Point n)^[d] (x, y, 0) = ((n : ℤ), (n : ℤ), 0) := by
    dsimp [d]; split_ifs <;> simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      rot90Point, Prod.mk.injEq, and_true] <;> omega
  exact hbase (rot90Square^[d] a) (rot90Square^[d] b)
    (hpt ▸ (squareCorners_inter_iterate_rot90 d).mpr hab)
private def stepLeftTwo {n m : ℕ} (hm : 1 ≤ m) (x y : Fin n) : Option (PrismSquare n m) :=
  let hn : 1 ≤ n := Nat.succ_le_of_lt x.pos
  if hxy : x.1 + 1 < n ∧ y.1 + 1 < n then some (.leftSq ⟨x.1 + 1, hxy.1⟩ ⟨y.1 + 1, hxy.2⟩)
  else if x.1 + 1 = n ∧ y.1 + 1 < n then some (rectByPerim hn (y.1 + 1) ⟨0, hm⟩)
  else if x.1 + 1 < n ∧ y.1 + 1 = n then some (rectByPerim hn (2 * n - x.1 - 2) ⟨0, hm⟩)
  else none
private def stepRectZeroBottom {n m : ℕ} (u : Fin n) (z : Fin m) (isOne : Bool) :
    Option (PrismSquare n m) := let hn : 1 ≤ n := Nat.succ_le_of_lt u.pos
  if !isOne then if hz : 0 < z.1 then some (rectByPerim hn (u.1 + 4 * n - 1) ⟨z.1 - 1, by omega⟩)
    else if hu : 0 < u.1 then some (.leftSq ⟨n - 1, by omega⟩ ⟨u.1 - 1, by omega⟩) else none
  else if hz : 0 < z.1 then some (rectByPerim hn (u.1 + 1) ⟨z.1 - 1, by omega⟩)
    else if hu : u.1 + 1 < n then some (.leftSq ⟨n - 1, by omega⟩ ⟨u.1 + 1, hu⟩) else none
private def stepLeftCorner {n m : ℕ} (hm : 1 ≤ m) (x y : Fin n) (c : Fin 4) :
    Option (PrismSquare n m) := let k : Fin 4 := 2 - c
  match rot90Square^[k.1] (PrismSquare.leftSq (m := m) x y) with
  | .leftSq x' y' => (stepLeftTwo hm x' y').map (rot90Square^[(-k : Fin 4).1]) | _ => none
private def stepAcrossCorner {n m : ℕ} (hm : 1 ≤ m) (s : PrismSquare n m) (c : Fin 4) :
    Option (PrismSquare n m) := match s with
  | .leftSq x y => stepLeftCorner hm x y c
  | .rightSq x y => (stepLeftCorner hm x y c).map flipZSquare
  | .rect f u z => if c.1 < 2 then (stepRectZeroBottom u z (c.1 == 1)).map (rot90Square^[f.1])
    else ((stepRectZeroBottom u (revFin z) ((revFin c).1 == 1)).map
      (rot90Square^[f.1])).map flipZSquare

/-- Explicit partial diagonal continuation across `activeCorner p dir` (`1 ≤ m`): returns `none`
when `activeCorner p dir` is a cuboid corner, and otherwise `some (s', p.2)` for the unique prism
square `s'` satisfying `squareCorners p.1 ∩ squareCorners s' = {activeCorner p dir}`. -/
def stepAcross {n m : ℕ} (hm : 1 ≤ m) (p : PrismSquare n m × Bool) (dir : Bool) :
    Option (PrismSquare n m × Bool) :=
  let rev {k : ℕ} (x : Fin k) : Fin k :=
    ⟨k - 1 - x.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt x.pos zero_lt_one)⟩
  let flipSq : PrismSquare n m → PrismSquare n m
    | .leftSq x y => .rightSq x y | .rightSq x y => .leftSq x y | .rect f u z => .rect f u (rev z)
  let rotSq : PrismSquare n m → PrismSquare n m
    | .leftSq x y => .leftSq (rev y) x | .rightSq x y => .rightSq (rev y) x
    | .rect f u z => .rect (f + 1) u z
  let stepL2 (x y : Fin n) : Option (PrismSquare n m) :=
    let hn : 1 ≤ n := Nat.succ_le_of_lt x.pos
    if hxy : x.1 + 1 < n ∧ y.1 + 1 < n then some (.leftSq ⟨x.1 + 1, hxy.1⟩ ⟨y.1 + 1, hxy.2⟩)
    else if x.1 + 1 = n ∧ y.1 + 1 < n then some (rectByPerim hn (y.1 + 1) ⟨0, hm⟩)
    else if x.1 + 1 < n ∧ y.1 + 1 = n then some (rectByPerim hn (2 * n - x.1 - 2) ⟨0, hm⟩)
    else none
  let stepR0 (u : Fin n) (z : Fin m) (isOne : Bool) : Option (PrismSquare n m) :=
    let hn : 1 ≤ n := Nat.succ_le_of_lt u.pos
    if !isOne then
      if hz : 0 < z.1 then some (rectByPerim hn (u.1 + 4 * n - 1) ⟨z.1 - 1, by omega⟩)
      else if hu : 0 < u.1 then some (.leftSq ⟨n - 1, by omega⟩ ⟨u.1 - 1, by omega⟩) else none
    else if hz : 0 < z.1 then some (rectByPerim hn (u.1 + 1) ⟨z.1 - 1, by omega⟩)
      else if hu : u.1 + 1 < n then some (.leftSq ⟨n - 1, by omega⟩ ⟨u.1 + 1, hu⟩) else none
  let stepLC (x y : Fin n) (c : Fin 4) : Option (PrismSquare n m) := let k : Fin 4 := 2 - c
    match rotSq^[k.1] (PrismSquare.leftSq (m := m) x y) with
    | .leftSq x' y' => (stepL2 x' y').map (rotSq^[(-k : Fin 4).1]) | _ => none
  let c : Fin 4 := if vertexParity (squareCornerAt p.1 0) = p.2 then if dir then 2 else 0
    else if dir then 3 else 1
  let nextSq : Option (PrismSquare n m) := match p.1 with
    | .leftSq x y => stepLC x y c | .rightSq x y => (stepLC x y c).map flipSq
    | .rect f u z => if c.1 < 2 then (stepR0 u z (c.1 == 1)).map (rotSq^[f.1])
      else ((stepR0 u (rev z) ((rev c).1 == 1)).map (rotSq^[f.1])).map flipSq
  nextSq.map (·, p.2)
private lemma stepAcross_eq_stepAcrossCorner {n m : ℕ} (hm : 1 ≤ m)
    (p : PrismSquare n m × Bool) (dir : Bool) : stepAcross hm p dir = (stepAcrossCorner hm p.1
      (if vertexParity (squareCornerAt p.1 0) = p.2 then if dir then 2 else 0
       else if dir then 3 else 1)).map (·, p.2) := rfl
private lemma stepLeftTwo_fwd {n m : ℕ} (hm : 1 ≤ m) (x y : Fin n) : (stepLeftTwo hm x y = none ↔
      IsCuboidCorner n m (squareCornerAt (PrismSquare.leftSq (m := m) x y) 2)) ∧
    ∀ s', stepLeftTwo hm x y = some s' → squareCorners (PrismSquare.leftSq (m := m) x y) ∩
      squareCorners s' = {squareCornerAt (PrismSquare.leftSq (m := m) x y) 2} := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt x.pos; have hx := x.2; have hy := y.2
  rw [squareCornerAt_leftSq_two]; refine ⟨?_, fun s' hs ↦ ?_⟩
  · dsimp only [stepLeftTwo]; rw [isCuboidCorner_mk]
    split_ifs <;> [ (simp; omega); (simp; omega); (simp; omega); (simp; omega) ]
  · dsimp only [stepLeftTwo] at hs; split_ifs at hs with hxy hy0 hx0
    · injection hs with hs'; subst hs'; exact inter_leftSq_pos n m x.1 y.1 hxy.1 hxy.2
    · injection hs with hs'; subst hs'; have heq : PrismSquare.leftSq (m := m) x y =
          .leftSq ⟨n - 1, subOneLt hn⟩ ⟨(y.1 + 1) - 1, subLtOfLt hy0.2⟩ := by
        congr 1; apply Fin.ext; dsimp; omega
      rw [heq, inter_leftSq_rect_side0_pos hn hm (by omega) hy0.2]
      congr 1; exact Prod.ext (by dsimp; omega) rfl
    · injection hs with hs'; subst hs'
      have hj1 : 1 ≤ n - (x.1 + 1) := by omega
      have hjn : n - (x.1 + 1) < n := by omega
      have heq : PrismSquare.leftSq (m := m) x y =
          .leftSq ⟨n - (n - (x.1 + 1)) - 1, subSubLt hn hj1⟩ ⟨n - 1, subOneLt hn⟩ := by
        congr 1 <;> (apply Fin.ext; dsimp; omega)
      rw [heq, show 2 * n - x.1 - 2 = n + (n - (x.1 + 1)) - 1 by omega,
        inter_leftSq_rect_side1_neg hn hm hj1 hjn]
      congr 1; exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) rfl)
private lemma stepRectZeroBottom_fwd {n m : ℕ} (u : Fin n) (z : Fin m) (isOne : Bool) :
    let c : Fin 4 := if isOne then 1 else 0
    (stepRectZeroBottom u z isOne = none ↔ IsCuboidCorner n m (squareCornerAt (.rect 0 u z) c)) ∧
      ∀ s', stepRectZeroBottom u z isOne = some s' →
        squareCorners (.rect 0 u z) ∩ squareCorners s' = {squareCornerAt (.rect 0 u z) c} := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt u.pos; have hm : 1 ≤ m := Nat.succ_le_of_lt z.pos
  have hu2 := u.2; have hz2 := z.2
  have hmod1 : (u.1 + 1) % n = 0 ↔ u.1 + 1 = n := by
    rcases eq_or_lt_of_le (by omega : u.1 + 1 ≤ n) with heq | hlt
    · rw [heq, Nat.mod_self]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · rw [Nat.mod_eq_of_lt hlt]; omega
  cases isOne
  · change (stepRectZeroBottom u z false = none ↔ IsCuboidCorner n m
      (squareCornerAt (.rect 0 u z) 0)) ∧ ∀ s', stepRectZeroBottom u z false = some s' →
        squareCorners (.rect 0 u z) ∩ squareCorners s' = {squareCornerAt (.rect 0 u z) 0}
    dsimp only [stepRectZeroBottom]; simp only [Bool.not_false, ↓reduceIte,
      squareCornerAt_rect_zero, Fin.val_zero, zero_mul, zero_add]; refine ⟨?_, fun s' hs ↦ ?_⟩
    · rw [isCuboidCorner_perimPoint_iff hn, Nat.mod_eq_of_lt hu2]
      split_ifs <;> [ (simp; omega); (simp; omega); (simp; omega) ]
    · split_ifs at hs with hz hu <;> injection hs with hs' <;> subst hs'
      · rw [Finset.inter_comm, ← rectByPerim_face_offset hn 0 u z, Fin.val_zero, zero_mul, zero_add]
        have ht1 : u.1 + 4 * n - 1 + 1 = u.1 + 4 * n := by omega
        have heq : rectByPerim hn u.1 z =
            rectByPerim hn (u.1 + 4 * n - 1 + 1) ⟨z.1 - 1 + 1, by omega⟩ := by
          rw [ht1, rectByPerim_add_four_mul]; congr 1; apply Fin.ext; dsimp; omega
        rw [heq, inter_rectByPerim_pos hn (u.1 + 4 * n - 1) (z.1 - 1) (by omega), ht1,
          perimPoint_add_four_mul]; congr 1; exact Prod.ext rfl (Prod.ext rfl (by dsimp; omega))
      · have hz0 : z = ⟨0, hm⟩ := by apply Fin.ext; dsimp; omega
        subst hz0; rw [Finset.inter_comm, ← rectByPerim_face_offset hn 0 u ⟨0, hm⟩, Fin.val_zero,
          zero_mul, zero_add, perimPoint_side_zero hn (by omega)]
        exact inter_leftSq_rect_side0_pos hn hm hu hu2
  · change (stepRectZeroBottom u z true = none ↔ IsCuboidCorner n m
      (squareCornerAt (.rect 0 u z) 1)) ∧ ∀ s', stepRectZeroBottom u z true = some s' →
        squareCorners (.rect 0 u z) ∩ squareCorners s' = {squareCornerAt (.rect 0 u z) 1}
    dsimp only [stepRectZeroBottom]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      squareCornerAt_rect_one, Fin.val_zero, zero_mul, zero_add]; refine ⟨?_, fun s' hs ↦ ?_⟩
    · rw [isCuboidCorner_perimPoint_iff hn, hmod1]
      split_ifs <;> [ (simp; omega); (simp; omega); (simp; omega) ]
    · split_ifs at hs with hz hu <;> injection hs with hs' <;> subst hs'
      · rw [Finset.inter_comm, ← rectByPerim_face_offset hn 0 u z, Fin.val_zero, zero_mul, zero_add]
        have heq : rectByPerim hn u.1 z = rectByPerim hn u.1 ⟨z.1 - 1 + 1, by omega⟩ := by
          congr 1; apply Fin.ext; dsimp; omega
        rw [heq, inter_rectByPerim_neg hn u.1 (z.1 - 1) (by omega)]
        congr 1; exact Prod.ext rfl (Prod.ext rfl (by dsimp; omega))
      · have hz0 : z = ⟨0, hm⟩ := by apply Fin.ext; dsimp; omega
        subst hz0; rw [Finset.inter_comm, ← rectByPerim_face_offset hn 0 u ⟨0, hm⟩, Fin.val_zero,
          zero_mul, zero_add, perimPoint_side_zero hn (by omega)]
        simpa using inter_leftSq_rect_side0_neg hn hm (j := u.1 + 1) (by omega) hu
private lemma squareCornerAt_iterate_rot90_leftSq {n m : ℕ} (d : ℕ) (x y : Fin n) (c : Fin 4) :
    squareCornerAt (rot90Square^[d] (PrismSquare.leftSq (m := m) x y)) (c + Fin.ofNat 4 d) =
      (rot90Point n)^[d] (squareCornerAt (PrismSquare.leftSq (m := m) x y) c) := by
  induction d with
  | zero => simp [Fin.ofNat]
  | succ d ih =>
    have hex : ∃ x' y', rot90Square^[d] (PrismSquare.leftSq (m := m) x y) = .leftSq x' y' := by
      clear ih; induction d with
      | zero => exact ⟨x, y, rfl⟩
      | succ d ihd => rcases ihd with ⟨xa, ya, he⟩
                      exact ⟨revFin ya, xa, by rw [Function.iterate_succ_apply', he]; rfl⟩
    rcases hex with ⟨x', y', he⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', he, ← ih, he]
    have hfin : c + Fin.ofNat 4 (d + 1) = (c + Fin.ofNat 4 d) + 1 := by
      apply Fin.ext; simp [Fin.ofNat, Fin.add_def]; omega
    rw [hfin, squareCornerAt_rot90Square_leftSq]
private lemma squareCornerAt_iterate_rot90_rect {n m : ℕ} (d : ℕ) (f : Fin 4) (u : Fin n)
    (z : Fin m) (c : Fin 4) : squareCornerAt (rot90Square^[d] (.rect f u z)) c =
      (rot90Point n)^[d] (squareCornerAt (.rect f u z) c) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hex : ∃ f', rot90Square^[d] (PrismSquare.rect f u z) = .rect f' u z := by
      clear ih; induction d with
      | zero => exact ⟨f, rfl⟩
      | succ d ihd => rcases ihd with ⟨fa, he⟩
                      exact ⟨fa + 1, by rw [Function.iterate_succ_apply', he]; rfl⟩
    rcases hex with ⟨f', he⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', he, ← ih, he,
      squareCornerAt_rot90Square_rect]
private lemma stepLeftCorner_fwd {n m : ℕ} (hm : 1 ≤ m) (x y : Fin n) (c : Fin 4) :
    (stepLeftCorner hm x y c = none ↔
        IsCuboidCorner n m (squareCornerAt (PrismSquare.leftSq (m := m) x y) c)) ∧
      ∀ s', stepLeftCorner hm x y c = some s' →
        squareCorners (PrismSquare.leftSq (m := m) x y) ∩ squareCorners s' =
          {squareCornerAt (PrismSquare.leftSq (m := m) x y) c} := by
  let k : Fin 4 := 2 - c
  obtain ⟨x', y', hrot⟩ : ∃ x' y',
      rot90Square^[k.1] (PrismSquare.leftSq (m := m) x y) = .leftSq x' y' := by
    rcases fin4_cases k with hk | hk | hk | hk <;> rw [hk] <;> exact ⟨_, _, rfl⟩
  have hck : c + Fin.ofNat 4 k.1 = 2 := by
    dsimp [k]; rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
  have hcorner : squareCornerAt (PrismSquare.leftSq (m := m) x' y') 2 =
      (rot90Point n)^[k.1] (squareCornerAt (PrismSquare.leftSq (m := m) x y) c) := by
    rw [← hrot, ← hck, squareCornerAt_iterate_rot90_leftSq]
  have hinv : ∀ t : PrismSquare n m, rot90Square^[k.1] (rot90Square^[(-k : Fin 4).1] t) = t :=
    fun t ↦ by rcases fin4_cases k with hk | hk | hk | hk <;> rw [hk]
               · rfl
               · change rot90Square (rot90Square^[3] t) = t
                 simpa only [← Function.iterate_succ_apply' (f := rot90Square) 3]
                   using rot90Square_four t
               · change rot90Square^[2] (rot90Square^[2] t) = t
                 simpa only [← Function.iterate_add_apply] using rot90Square_four t
               · change rot90Square^[3] (rot90Square t) = t
                 simpa only [← Function.iterate_succ_apply (f := rot90Square) 3]
                   using rot90Square_four t
  have hspec := stepLeftTwo_fwd (m := m) hm x' y'; unfold stepLeftCorner; dsimp only; rw [hrot]
  refine ⟨by rw [Option.map_eq_none_iff, hspec.1, hcorner, isCuboidCorner_iterate_rot90],
    fun s' hs ↦ ?_⟩
  rw [Option.map_eq_some_iff] at hs; rcases hs with ⟨t, ht, rfl⟩
  apply (squareCorners_inter_iterate_rot90 k.1).mp; rw [hrot, hinv t, ← hcorner]; exact hspec.2 t ht
private lemma stepAcrossCorner_fwd {n m : ℕ} (hm : 1 ≤ m) (s : PrismSquare n m) (c : Fin 4) :
    (stepAcrossCorner hm s c = none ↔ IsCuboidCorner n m (squareCornerAt s c)) ∧
      ∀ s', stepAcrossCorner hm s c = some s' →
        squareCorners s ∩ squareCorners s' = {squareCornerAt s c} := by
  cases s with
  | leftSq x y => exact stepLeftCorner_fwd hm x y c
  | rightSq x y =>
    have hspec := stepLeftCorner_fwd (m := m) hm x y c
    have hcorner := squareCornerAt_flipZSquare_leftSq (m := m) x y c
    dsimp [flipZSquare] at hcorner; dsimp [stepAcrossCorner]; refine ⟨?_, fun s' hs ↦ ?_⟩
    · rw [Option.map_eq_none_iff, hspec.1, ← isCuboidCorner_flipZPoint (m := m), ← hcorner]
    · rw [Option.map_eq_some_iff] at hs; rcases hs with ⟨t, ht, rfl⟩
      simpa [flipZSquare, ← hcorner] using squareCorners_inter_flipZSquare (hspec.2 t ht)
  | rect f u z =>
    have hrot0 : ∀ z₀ : Fin m, rot90Square^[f.1] (.rect 0 u z₀) = .rect f u z₀ := fun z₀ ↦ by
      rcases fin4_cases f with rfl | rfl | rfl | rfl <;> rfl
    dsimp only [stepAcrossCorner]; split_ifs with hc2
    · have hspec := stepRectZeroBottom_fwd u z (c.1 == 1)
      have hc_eq : (if (c.1 == 1) = true then (1 : Fin 4) else 0) = c := by
        rcases fin4_cases c with rfl | rfl | rfl | rfl <;> [rfl; rfl; simp at hc2; simp at hc2]
      dsimp only at hspec; rw [hc_eq] at hspec
      have hcorner : squareCornerAt (.rect f u z) c =
          (rot90Point n)^[f.1] (squareCornerAt (.rect 0 u z) c) := by
        rw [← hrot0 z, squareCornerAt_iterate_rot90_rect]
      refine ⟨by rw [Option.map_eq_none_iff, hspec.1, hcorner, isCuboidCorner_iterate_rot90],
        fun s' hs ↦ ?_⟩
      rw [Option.map_eq_some_iff] at hs; rcases hs with ⟨t, ht, rfl⟩
      have hr := (squareCorners_inter_iterate_rot90 f.1).mpr (hspec.2 t ht)
      rwa [hrot0 z, ← hcorner] at hr
    · have hspec := stepRectZeroBottom_fwd u (revFin z) ((revFin c).1 == 1)
      have hc_eq : (if ((revFin c).1 == 1) = true then (1 : Fin 4) else 0) = revFin c := by
        rcases fin4_cases c with rfl | rfl | rfl | rfl <;> [simp at hc2; simp at hc2; rfl; rfl]
      dsimp only at hspec; rw [hc_eq] at hspec
      have hcorner_rot : squareCornerAt (.rect f u (revFin z)) (revFin c) =
          (rot90Point n)^[f.1] (squareCornerAt (.rect 0 u (revFin z)) (revFin c)) := by
        rw [← hrot0 (revFin z), squareCornerAt_iterate_rot90_rect]
      have hcorner_flip := squareCornerAt_flipZSquare_rect f u z c
      dsimp only [flipZSquare] at hcorner_flip; refine ⟨?_, fun s' hs ↦ ?_⟩
      · rw [Option.map_eq_none_iff, Option.map_eq_none_iff, hspec.1,
          ← isCuboidCorner_iterate_rot90 f.1, ← hcorner_rot, hcorner_flip,
          isCuboidCorner_flipZPoint]
      · rw [Option.map_eq_some_iff] at hs; rcases hs with ⟨t₁, ht₁, rfl⟩
        rw [Option.map_eq_some_iff] at ht₁; rcases ht₁ with ⟨t₀, ht₀, rfl⟩
        have hr := (squareCorners_inter_iterate_rot90 f.1).mpr (hspec.2 t₀ ht₀)
        rw [hrot0 (revFin z), ← hcorner_rot, hcorner_flip] at hr
        have hf := squareCorners_inter_flipZSquare hr
        rwa [show flipZSquare (.rect f u (revFin z)) = .rect f u z from
          flipZSquare_involutive (.rect f u z), flipZPoint_involutive] at hf

/-- `stepAcross hm p dir` returns `none` iff `activeCorner p dir` is a cuboid corner. -/
theorem stepAcross_eq_none_iff {n m : ℕ} (hm : 1 ≤ m) (p : PrismSquare n m × Bool) (dir : Bool) :
    stepAcross hm p dir = none ↔ IsCuboidCorner n m (activeCorner p dir) := by
  rw [stepAcross_eq_stepAcrossCorner, Option.map_eq_none_iff, (stepAcrossCorner_fwd hm p.1 _).1]
  unfold activeCorner; split_ifs <;> rfl
private lemma snd_and_inter_of_stepAcross {n m : ℕ} (hm : 1 ≤ m) {p q : PrismSquare n m × Bool}
    {dir : Bool} (h : stepAcross hm p dir = some q) :
    q.2 = p.2 ∧ squareCorners p.1 ∩ squareCorners q.1 = {activeCorner p dir} := by
  rw [stepAcross_eq_stepAcrossCorner, Option.map_eq_some_iff] at h; rcases h with ⟨s', hs', rfl⟩
  refine ⟨rfl, ?_⟩; have hf := (stepAcrossCorner_fwd hm p.1 _).2 s' hs'
  dsimp only; unfold activeCorner; split_ifs at hf ⊢ <;> exact hf
private lemma adj_of_stepAcross_eq_some {n m : ℕ} (hm : 1 ≤ m) {p q : PrismSquare n m × Bool}
    {dir : Bool} (h : stepAcross hm p dir = some q) : (localDiagGraph n m).Adj p q := by
  obtain ⟨hsnd, hinter⟩ := snd_and_inter_of_stepAcross hm h; rw [localDiagGraph_adj_def]
  exact ⟨hsnd.symm, activeCorner p dir, hinter, vertexParity_activeCorner p dir⟩

/-- Stepping across an active corner never returns the starting tagged square itself. -/
theorem stepAcross_ne_self {n m : ℕ} (hm : 1 ≤ m) (p : PrismSquare n m × Bool) (dir : Bool) :
    stepAcross hm p dir ≠ some p := fun h ↦
  (localDiagGraph n m).loopless.irrefl p (adj_of_stepAcross_eq_some hm h)

/-- When both `stepAcross hm p false` and `stepAcross hm p true` succeed, they yield distinct
neighbors in `localDiagGraph n m`. -/
theorem stepAcross_false_ne_stepAcross_true {n m : ℕ} (hm : 1 ≤ m)
    {p q₁ q₂ : PrismSquare n m × Bool} (hf : stepAcross hm p false = some q₁)
    (ht : stepAcross hm p true = some q₂) : q₁ ≠ q₂ := by
  rintro rfl; exact activeCorner_false_ne_true p (Finset.singleton_inj.mp
    ((snd_and_inter_of_stepAcross hm hf).2.symm.trans (snd_and_inter_of_stepAcross hm ht).2))

private lemma add_one_mod_of_lt {a M : ℕ} (ha : a < M) :
    (a + 1) % M = if a + 1 = M then 0 else a + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)
private lemma mem_side0_cases {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hjn : j < n)
    {s : PrismSquare n m} (hv : ((n : ℤ), (j : ℤ), 0) ∈ squareCorners s) :
    s = .leftSq ⟨n - 1, subOneLt hn⟩ ⟨j - 1, subLtOfLt hjn⟩ ∨
      s = .leftSq ⟨n - 1, subOneLt hn⟩ ⟨j, hjn⟩ ∨
      s = rectByPerim hn (j - 1) ⟨0, hm⟩ ∨ s = rectByPerim hn j ⟨0, hm⟩ := by
  cases s with
  | rightSq _ _ => rw [mem_squareCorners_rightSq_iff] at hv; dsimp at hv; omega
  | leftSq x y =>
    rw [mem_squareCorners_leftSq_iff] at hv; dsimp at hv
    have hx : x = ⟨n - 1, subOneLt hn⟩ := by apply Fin.ext; have := x.2; dsimp; omega
    subst hx; rcases hv.2.1 with hy | hy
    · exact Or.inr (Or.inl (by congr 1; apply Fin.ext; dsimp; omega))
    · exact Or.inl (by congr 1; apply Fin.ext; dsimp; omega)
  | rect f u z =>
    rw [← rectByPerim_face_offset hn f u z] at hv ⊢
    rw [mem_squareCorners_rectByPerim_iff hn] at hv; dsimp at hv
    have hz : z = ⟨0, hm⟩ := by apply Fin.ext; dsimp; omega
    subst hz; have hlt := face_offset_lt_four_mul f u
    rw [(perimPoint_side_zero hn (by omega : j ≤ n)).symm, perimPoint_eq_iff hn,
      perimPoint_eq_iff hn, Nat.mod_eq_of_lt (by omega : j < 4 * n), Nat.mod_eq_of_lt hlt,
      add_one_mod_of_lt hlt] at hv
    rcases hv.1 with ht | ht
    · exact Or.inr (Or.inr (Or.inr (by rw [ht])))
    · exact Or.inr (Or.inr (Or.inl (by congr 1; split_ifs at ht <;> omega)))
private lemma eq_of_inter_side0 {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hjn : j < n)
    {s₁ s₂ s₃ : PrismSquare n m}
    (h₁₂ : squareCorners s₁ ∩ squareCorners s₂ = {((n : ℤ), (j : ℤ), 0)})
    (h₁₃ : squareCorners s₁ ∩ squareCorners s₃ = {((n : ℤ), (j : ℤ), 0)}) : s₂ = s₃ := by
  let L₀ : PrismSquare n m := .leftSq ⟨n - 1, subOneLt hn⟩ ⟨j - 1, subLtOfLt hjn⟩
  let L₁ : PrismSquare n m := .leftSq ⟨n - 1, subOneLt hn⟩ ⟨j, hjn⟩
  let R₀ : PrismSquare n m := rectByPerim hn (j - 1) ⟨0, hm⟩
  let R₁ : PrismSquare n m := rectByPerim hn j ⟨0, hm⟩
  have hn_self : ∀ a : PrismSquare n m,
      squareCorners a ∩ squareCorners a ≠ {((n : ℤ), (j : ℤ), 0)} := fun a h ↦ by
    have hc := congrArg Finset.card h; simp at hc
  have hn_LL : squareCorners L₀ ∩ squareCorners L₁ ≠ {((n : ℤ), (j : ℤ), 0)} := fun h ↦ by
    have hw : ((n : ℤ) - 1, (j : ℤ), 0) ∈ squareCorners L₀ ∩ squareCorners L₁ := by
      rw [Finset.mem_inter, mem_squareCorners_leftSq_iff, mem_squareCorners_leftSq_iff]
      dsimp [L₀, L₁]; omega
    rw [h, Finset.mem_singleton] at hw; simp only [Prod.mk.injEq] at hw; omega
  have hn_RR : squareCorners R₀ ∩ squareCorners R₁ ≠ {((n : ℤ), (j : ℤ), 0)} := fun h ↦ by
    have hw : ((n : ℤ), (j : ℤ), 1) ∈ squareCorners R₀ ∩ squareCorners R₁ := by
      rw [Finset.mem_inter, mem_squareCorners_rectByPerim_iff hn,
        mem_squareCorners_rectByPerim_iff hn, show j - 1 + 1 = j by omega,
        perimPoint_side_zero hn (by omega : j ≤ n)]
      exact ⟨⟨Or.inr rfl, Or.inr rfl⟩, ⟨Or.inl rfl, Or.inr rfl⟩⟩
    rw [h, Finset.mem_singleton] at hw; simp only [Prod.mk.injEq] at hw; omega
  have hn_00 : squareCorners L₀ ∩ squareCorners R₀ ≠ {((n : ℤ), (j : ℤ), 0)} := fun h ↦ by
    have hw : ((n : ℤ), (j : ℤ) - 1, 0) ∈ squareCorners L₀ ∩ squareCorners R₀ := by
      rw [Finset.mem_inter, mem_squareCorners_leftSq_iff, mem_squareCorners_rectByPerim_iff hn,
        perimPoint_side_zero hn (by omega : j - 1 ≤ n)]
      exact ⟨by dsimp [L₀]; omega, ⟨Or.inl (Prod.ext rfl (by dsimp; omega)), Or.inl rfl⟩⟩
    rw [h, Finset.mem_singleton] at hw; simp only [Prod.mk.injEq] at hw; omega
  have hn_11 : squareCorners L₁ ∩ squareCorners R₁ ≠ {((n : ℤ), (j : ℤ), 0)} := fun h ↦ by
    have hw : ((n : ℤ), (j : ℤ) + 1, 0) ∈ squareCorners L₁ ∩ squareCorners R₁ := by
      rw [Finset.mem_inter, mem_squareCorners_leftSq_iff, mem_squareCorners_rectByPerim_iff hn,
        perimPoint_side_zero hn (by omega : j + 1 ≤ n)]
      exact ⟨by dsimp [L₁]; omega, ⟨Or.inr rfl, Or.inl rfl⟩⟩
    rw [h, Finset.mem_singleton] at hw; simp only [Prod.mk.injEq] at hw; omega
  have hv1 := mem_side0_cases hn hm hj1 hjn
    (Finset.mem_inter.mp (h₁₂ ▸ Finset.mem_singleton_self _)).1
  have hv2 := mem_side0_cases hn hm hj1 hjn
    (Finset.mem_inter.mp (h₁₂ ▸ Finset.mem_singleton_self _)).2
  have hv3 := mem_side0_cases hn hm hj1 hjn
    (Finset.mem_inter.mp (h₁₃ ▸ Finset.mem_singleton_self _)).2
  change s₁ = L₀ ∨ s₁ = L₁ ∨ s₁ = R₀ ∨ s₁ = R₁ at hv1
  change s₂ = L₀ ∨ s₂ = L₁ ∨ s₂ = R₀ ∨ s₂ = R₁ at hv2
  change s₃ = L₀ ∨ s₃ = L₁ ∨ s₃ = R₀ ∨ s₃ = R₁ at hv3; rcases hv1 with rfl | rfl | rfl | rfl
  · have h : ∀ {s}, s = L₀ ∨ s = L₁ ∨ s = R₀ ∨ s = R₁ →
        squareCorners L₀ ∩ squareCorners s = {((n : ℤ), (j : ℤ), 0)} → s = R₁ := by
      rintro s (rfl | rfl | rfl | rfl) hs <;> [exact False.elim (hn_self _ hs);
        exact False.elim (hn_LL hs); exact False.elim (hn_00 hs); rfl]
    exact (h hv2 h₁₂).trans (h hv3 h₁₃).symm
  · have h : ∀ {s}, s = L₀ ∨ s = L₁ ∨ s = R₀ ∨ s = R₁ →
        squareCorners L₁ ∩ squareCorners s = {((n : ℤ), (j : ℤ), 0)} → s = R₀ := by
      rintro s (rfl | rfl | rfl | rfl) hs <;> [(rw [Finset.inter_comm] at hs
                                                exact False.elim (hn_LL hs));
        exact False.elim (hn_self _ hs); rfl; exact False.elim (hn_11 hs)]
    exact (h hv2 h₁₂).trans (h hv3 h₁₃).symm
  · have h : ∀ {s}, s = L₀ ∨ s = L₁ ∨ s = R₀ ∨ s = R₁ →
        squareCorners R₀ ∩ squareCorners s = {((n : ℤ), (j : ℤ), 0)} → s = L₁ := by
      rintro s (rfl | rfl | rfl | rfl) hs <;> [(rw [Finset.inter_comm] at hs
                                                exact False.elim (hn_00 hs));
        rfl; exact False.elim (hn_self _ hs); exact False.elim (hn_RR hs)]
    exact (h hv2 h₁₂).trans (h hv3 h₁₃).symm
  · have h : ∀ {s}, s = L₀ ∨ s = L₁ ∨ s = R₀ ∨ s = R₁ →
        squareCorners R₁ ∩ squareCorners s = {((n : ℤ), (j : ℤ), 0)} → s = L₀ := by
      rintro s (rfl | rfl | rfl | rfl) hs <;> [rfl;
        (rw [Finset.inter_comm] at hs; exact False.elim (hn_11 hs));
        (rw [Finset.inter_comm] at hs; exact False.elim (hn_RR hs));
        exact False.elim (hn_self _ hs)]
    exact (h hv2 h₁₂).trans (h hv3 h₁₃).symm
private lemma eq_of_inter_z_zero {n m : ℕ} (hm : 1 ≤ m) {s₁ s₂ s₃ : PrismSquare n m} {vx vy : ℤ}
    (h₁₂ : squareCorners s₁ ∩ squareCorners s₂ = {(vx, vy, 0)})
    (h₁₃ : squareCorners s₁ ∩ squareCorners s₃ = {(vx, vy, 0)}) : s₂ = s₃ := by
  have hn : 1 ≤ n := one_le_of_prismSquare s₁
  have hnc : ¬ IsCuboidCorner n m (vx, vy, 0) := fun hc ↦ not_adj_across_isCuboidCorner hc h₁₂
  have hv1 : (vx, vy, 0) ∈ squareCorners s₁ :=
    (Finset.mem_inter.mp (h₁₂ ▸ Finset.mem_singleton_self _)).1
  have hbounds : 0 ≤ vx ∧ vx ≤ n ∧ 0 ≤ vy ∧ vy ≤ n := by cases s₁ with
    | leftSq x y =>
      rw [mem_squareCorners_leftSq_iff] at hv1; have := x.2; have := y.2; dsimp at hv1; omega
    | rightSq _ _ => rw [mem_squareCorners_rightSq_iff] at hv1; dsimp at hv1; omega
    | rect f u z =>
      rw [← rectByPerim_face_offset hn f u z, mem_squareCorners_rectByPerim_iff hn] at hv1
      rcases hv1.1 with hp | hp
      · have hb := (perimPoint_bounds_and_boundary hn (f.1 * n + u.1)).1
        rwa [← congrArg Prod.fst hp, ← congrArg Prod.snd hp] at hb
      · have hb := (perimPoint_bounds_and_boundary hn (f.1 * n + u.1 + 1)).1
        rwa [← congrArg Prod.fst hp, ← congrArg Prod.snd hp] at hb
  by_cases hbd : (vx = 0 ∨ vx = n) ∨ (vy = 0 ∨ vy = n)
  · rw [isCuboidCorner_mk] at hnc
    let d : ℕ := if vx = n then 0 else if vy = 0 then 1 else if vx = 0 then 2 else 3
    let j : ℕ := if vx = n then vy.toNat else if vy = 0 then vx.toNat
      else if vx = 0 then (n - vy).toNat else (n - vx).toNat
    have hj : 1 ≤ j ∧ j < n ∧ (rot90Point n)^[d] (vx, vy, 0) = ((n : ℤ), (j : ℤ), 0) := by
      rcases hbd with (rfl | rfl) | (rfl | rfl) <;> dsimp [d, j] <;> split_ifs <;>
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, rot90Point,
          Prod.mk.injEq, true_and, and_true] <;> omega
    exact rot90Square_injective.iterate d (eq_of_inter_side0 hn hm hj.1 hj.2.1
      (hj.2.2 ▸ (squareCorners_inter_iterate_rot90 d).mpr h₁₂)
      (hj.2.2 ▸ (squareCorners_inter_iterate_rot90 d).mpr h₁₃))
  · have hleft : ∀ s : PrismSquare n m, (vx, vy, 0) ∈ squareCorners s →
        ∃ x y : Fin n, s = .leftSq x y := fun s hs ↦ by
      cases s with
      | leftSq x y => exact ⟨x, y, rfl⟩
      | rightSq _ _ => rw [mem_squareCorners_rightSq_iff] at hs; dsimp at hs; omega
      | rect f u z =>
        rw [← rectByPerim_face_offset hn f u z, mem_squareCorners_rectByPerim_iff hn] at hs
        rcases hs.1 with hp | hp
        · have hb := perimPoint_on_boundary hn (f.1 * n + u.1)
          rw [← congrArg Prod.fst hp, ← congrArg Prod.snd hp] at hb; exact False.elim (hbd hb)
        · have hb := perimPoint_on_boundary hn (f.1 * n + u.1 + 1)
          rw [← congrArg Prod.fst hp, ← congrArg Prod.snd hp] at hb; exact False.elim (hbd hb)
    obtain ⟨x₁, y₁, rfl⟩ := hleft s₁ hv1
    obtain ⟨x₂, y₂, rfl⟩ := hleft s₂ (Finset.mem_inter.mp (h₁₂ ▸ Finset.mem_singleton_self _)).2
    obtain ⟨x₃, y₃, rfl⟩ := hleft s₃ (Finset.mem_inter.mp (h₁₃ ▸ Finset.mem_singleton_self _)).2
    have hdiff : ∀ {xa ya : Fin n}, squareCorners (PrismSquare.leftSq (m := m) x₁ y₁) ∩
        squareCorners (PrismSquare.leftSq (m := m) xa ya) = {(vx, vy, 0)} →
          x₁.1 ≠ xa.1 ∧ y₁.1 ≠ ya.1 := by
      intro xa ya hab; have ha := hv1
      have hb := (Finset.mem_inter.mp (hab ▸ Finset.mem_singleton_self _)).2
      rw [mem_squareCorners_leftSq_iff] at ha hb; dsimp at ha hb; refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
      · have hxe : x₁ = xa := Fin.ext hx; subst hxe
        have hw : (if vx = x₁.1 then (x₁.1 : ℤ) + 1 else x₁.1, vy, 0) ∈
            squareCorners (PrismSquare.leftSq (m := m) x₁ y₁) ∩
              squareCorners (PrismSquare.leftSq (m := m) x₁ ya) := by
          rw [Finset.mem_inter, mem_squareCorners_leftSq_iff, mem_squareCorners_leftSq_iff]
          dsimp; split_ifs <;> omega
        rw [hab, Finset.mem_singleton, Prod.mk.injEq] at hw; split_ifs at hw <;> omega
      · have hye : y₁ = ya := Fin.ext hy; subst hye
        have hw : (vx, if vy = y₁.1 then (y₁.1 : ℤ) + 1 else y₁.1, 0) ∈
            squareCorners (PrismSquare.leftSq (m := m) x₁ y₁) ∩
              squareCorners (PrismSquare.leftSq (m := m) xa y₁) := by
          rw [Finset.mem_inter, mem_squareCorners_leftSq_iff, mem_squareCorners_leftSq_iff]
          dsimp; split_ifs <;> omega
        rw [hab, Finset.mem_singleton] at hw; simp only [Prod.mk.injEq] at hw
        split_ifs at hw <;> omega
    have hd2 := hdiff h₁₂; have hd3 := hdiff h₁₃
    have hv2 := (Finset.mem_inter.mp (h₁₂ ▸ Finset.mem_singleton_self _)).2
    have hv3 := (Finset.mem_inter.mp (h₁₃ ▸ Finset.mem_singleton_self _)).2
    rw [mem_squareCorners_leftSq_iff] at hv1 hv2 hv3; dsimp at hv1 hv2 hv3
    congr 1 <;> (apply Fin.ext; omega)
private theorem eq_of_squareCorners_inter_eq_singleton {n m : ℕ} (hm : 1 ≤ m)
    {s₁ s₂ s₃ : PrismSquare n m} {v : ℤ × ℤ × ℤ} (h₁₂ : squareCorners s₁ ∩ squareCorners s₂ = {v})
    (h₁₃ : squareCorners s₁ ∩ squareCorners s₃ = {v}) : s₂ = s₃ := by
  have hn : 1 ≤ n := one_le_of_prismSquare s₁; rcases v with ⟨vx, vy, vz⟩
  by_cases hz0 : vz = 0
  · subst hz0; exact eq_of_inter_z_zero hm h₁₂ h₁₃
  · by_cases hzm : vz = m
    · subst hzm; have hf12 := squareCorners_inter_flipZSquare h₁₂
      have hf13 := squareCorners_inter_flipZSquare h₁₃
      simp only [flipZPoint, sub_self] at hf12 hf13
      exact flipZSquare_involutive.injective (eq_of_inter_z_zero hm hf12 hf13)
    · have hrect : ∀ s : PrismSquare n m, (vx, vy, vz) ∈ squareCorners s →
          ∃ t : ℕ, ∃ z : Fin m, t < 4 * n ∧ s = rectByPerim hn t z := fun s hs ↦ by
        cases s with
        | leftSq _ _ => rw [mem_squareCorners_leftSq_iff] at hs; exact False.elim (hz0 hs.2.2)
        | rightSq _ _ => rw [mem_squareCorners_rightSq_iff] at hs; exact False.elim (hzm hs.2.2)
        | rect f u z => exact ⟨f.1 * n + u.1, z, face_offset_lt_four_mul f u,
            (rectByPerim_face_offset hn f u z).symm⟩
      obtain ⟨t₁, z₁, ht₁, rfl⟩ := hrect s₁
        (Finset.mem_inter.mp (h₁₂ ▸ Finset.mem_singleton_self _)).1
      obtain ⟨t₂, z₂, ht₂, rfl⟩ := hrect s₂
        (Finset.mem_inter.mp (h₁₂ ▸ Finset.mem_singleton_self _)).2
      obtain ⟨t₃, z₃, ht₃, rfl⟩ := hrect s₃
        (Finset.mem_inter.mp (h₁₃ ▸ Finset.mem_singleton_self _)).2
      have hne_pair : ∀ {ta : ℕ} {za : Fin m}, ta < 4 * n →
          squareCorners (rectByPerim hn t₁ z₁) ∩ squareCorners (rectByPerim hn ta za) =
            {(vx, vy, vz)} → z₁.1 ≠ za.1 ∧ t₁ ≠ ta := by
        intro ta za hta hab
        have ha := (Finset.mem_inter.mp (hab ▸ Finset.mem_singleton_self _)).1
        have hb := (Finset.mem_inter.mp (hab ▸ Finset.mem_singleton_self _)).2
        rw [mem_squareCorners_rectByPerim_iff hn] at ha hb; dsimp at ha hb
        refine ⟨fun hze ↦ ?_, fun hte ↦ ?_⟩
        · have hze' : z₁ = za := Fin.ext hze; subst hze'
          have hw : (vx, vy, if vz = z₁.1 then (z₁.1 : ℤ) + 1 else z₁.1) ∈
              squareCorners (rectByPerim hn t₁ z₁) ∩ squareCorners (rectByPerim hn ta z₁) := by
            rw [Finset.mem_inter, mem_squareCorners_rectByPerim_iff hn,
              mem_squareCorners_rectByPerim_iff hn]
            exact ⟨⟨ha.1, by dsimp; split_ifs <;> omega⟩, ⟨hb.1, by dsimp; split_ifs <;> omega⟩⟩
          rw [hab, Finset.mem_singleton] at hw; simp only [Prod.mk.injEq] at hw
          rcases hw with ⟨_, _, hwz⟩; split_ifs at hwz <;> omega
        · subst hte
          let wp := if (vx, vy) = perimPoint n t₁ then perimPoint n (t₁ + 1) else perimPoint n t₁
          have hw : (wp.1, wp.2, vz) ∈ squareCorners (rectByPerim hn t₁ z₁) ∩
              squareCorners (rectByPerim hn t₁ za) := by
            rw [Finset.mem_inter, mem_squareCorners_rectByPerim_iff hn,
              mem_squareCorners_rectByPerim_iff hn]
            exact ⟨⟨by dsimp [wp]; split_ifs <;> simp, ha.2⟩,
              ⟨by dsimp [wp]; split_ifs <;> simp, hb.2⟩⟩
          rw [hab, Finset.mem_singleton] at hw; have hne := perimPoint_ne_succ hn t₁
          dsimp [wp] at hw; split_ifs at hw with hp
          · apply hne; rw [← hp]; ext <;> simp only [Prod.mk.injEq] at hw <;> omega
          · rcases ha.1 with h | h
            · exact hp h
            · apply hne; rw [← h]; ext <;> simp only [Prod.mk.injEq] at hw <;> omega
      have hd2 := hne_pair ht₂ h₁₂; have hd3 := hne_pair ht₃ h₁₃
      have hv1 := (Finset.mem_inter.mp (h₁₂ ▸ Finset.mem_singleton_self _)).1
      have hv2 := (Finset.mem_inter.mp (h₁₂ ▸ Finset.mem_singleton_self _)).2
      have hv3 := (Finset.mem_inter.mp (h₁₃ ▸ Finset.mem_singleton_self _)).2
      rw [mem_squareCorners_rectByPerim_iff hn] at hv1 hv2 hv3; dsimp at hv1 hv2 hv3
      rw [rectByPerim_eq_iff hn, Nat.mod_eq_of_lt ht₂, Nat.mod_eq_of_lt ht₃]
      refine ⟨?_, by apply Fin.ext; omega⟩
      have hsucc_inj : ∀ {a b : ℕ}, a < 4 * n → b < 4 * n →
          perimPoint n (a + 1) = perimPoint n (b + 1) → a = b := fun ha hb h ↦ by
        rw [perimPoint_eq_iff hn, add_one_mod_of_lt ha, add_one_mod_of_lt hb] at h
        split_ifs at h <;> omega
      have heq_inj : ∀ {a b : ℕ}, a < 4 * n → b < 4 * n → perimPoint n a = perimPoint n b → a = b :=
        fun ha hb h ↦ by
          have hp := (perimPoint_eq_iff hn).mp h
          rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hp
      rcases hv1.1 with hp1 | hp1 <;> rcases hv2.1 with hp2 | hp2 <;> rcases hv3.1 with hp3 | hp3
      · exact False.elim (hd2.2 (heq_inj ht₁ ht₂ (hp1.symm.trans hp2)))
      · exact False.elim (hd2.2 (heq_inj ht₁ ht₂ (hp1.symm.trans hp2)))
      · exact False.elim (hd3.2 (heq_inj ht₁ ht₃ (hp1.symm.trans hp3)))
      · exact hsucc_inj ht₂ ht₃ (hp2.symm.trans hp3)
      · exact heq_inj ht₂ ht₃ (hp2.symm.trans hp3)
      · exact False.elim (hd3.2 (hsucc_inj ht₁ ht₃ (hp1.symm.trans hp3)))
      · exact False.elim (hd2.2 (hsucc_inj ht₁ ht₂ (hp1.symm.trans hp2)))
      · exact False.elim (hd2.2 (hsucc_inj ht₁ ht₂ (hp1.symm.trans hp2)))

/-- Complete characterization of adjacency in `localDiagGraph n m` (`1 ≤ m`) via the two directional
partial steps `stepAcross hm p false` and `stepAcross hm p true`. -/
theorem localDiagGraph_adj_iff_stepAcross {n m : ℕ} (hm : 1 ≤ m) {p q : PrismSquare n m × Bool} :
    (localDiagGraph n m).Adj p q ↔
      stepAcross hm p false = some q ∨ stepAcross hm p true = some q := by
  refine ⟨fun hadj ↦ ?_,
    fun h ↦ h.elim (adj_of_stepAcross_eq_some hm) (adj_of_stepAcross_eq_some hm)⟩
  rw [localDiagGraph_adj_def] at hadj; rcases hadj with ⟨hsnd, v, hv, hpar⟩
  have hv_p : v ∈ squareCorners p.1 := (Finset.mem_inter.mp (hv ▸ Finset.mem_singleton_self v)).1
  have hnc : ¬ IsCuboidCorner n m v := fun hc ↦ not_adj_across_isCuboidCorner hc hv
  have hstep_eq : ∀ dir : Bool, v = activeCorner p dir → stepAcross hm p dir = some q := by
    intro dir hdir; subst hdir
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp ((stepAcross_eq_none_iff hm p dir).not.mpr hnc)
    obtain ⟨hrsnd, hr_inter⟩ := snd_and_inter_of_stepAcross hm hr
    exact Prod.ext (eq_of_squareCorners_inter_eq_singleton hm hr_inter hv) (hrsnd.trans hsnd) ▸ hr
  exact ((mem_squareCorners_and_vertexParity_iff p v).mp ⟨hv_p, hpar⟩).imp
    (hstep_eq false) (hstep_eq true)

/-! ### Degree Bounds and Closed-Cycle Characterization -/

private lemma neighborFinset_localDiagGraph_cases {n m : ℕ} (hm : 1 ≤ m)
    (p : PrismSquare n m × Bool) : (stepAcross hm p false = none ∧ stepAcross hm p true = none ∧
      (localDiagGraph n m).degree p = 0) ∨
    ((stepAcross hm p false = none ∧ stepAcross hm p true ≠ none ∨
      stepAcross hm p false ≠ none ∧ stepAcross hm p true = none) ∧
      (localDiagGraph n m).degree p = 1) ∨
    (stepAcross hm p false ≠ none ∧ stepAcross hm p true ≠ none ∧
      (localDiagGraph n m).degree p = 2) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases hf : stepAcross hm p false <;> cases ht : stepAcross hm p true
  · have he : (localDiagGraph n m).neighborFinset p = ∅ := by
      ext q; simp [SimpleGraph.mem_neighborFinset, localDiagGraph_adj_iff_stepAcross hm, hf, ht]
    exact Or.inl ⟨rfl, rfl, by rw [he]; rfl⟩
  · rename_i q₂; have hs : (localDiagGraph n m).neighborFinset p = {q₂} := by
      ext q; simp [SimpleGraph.mem_neighborFinset, localDiagGraph_adj_iff_stepAcross hm, hf, ht,
        eq_comm]
    exact Or.inr (Or.inl ⟨Or.inl ⟨rfl, by simp⟩, by rw [hs]; rfl⟩)
  · rename_i q₁; have hs : (localDiagGraph n m).neighborFinset p = {q₁} := by
      ext q; simp [SimpleGraph.mem_neighborFinset, localDiagGraph_adj_iff_stepAcross hm, hf, ht,
        eq_comm]
    exact Or.inr (Or.inl ⟨Or.inr ⟨by simp, rfl⟩, by rw [hs]; rfl⟩)
  · rename_i q₁ q₂; have hp : (localDiagGraph n m).neighborFinset p = {q₁, q₂} := by
      ext q; simp [SimpleGraph.mem_neighborFinset, localDiagGraph_adj_iff_stepAcross hm, hf, ht,
        eq_comm]
    exact Or.inr (Or.inr ⟨by simp, by simp,
      by rw [hp, Finset.card_pair (stepAcross_false_ne_stepAcross_true hm hf ht)]⟩)

/-- Every vertex in `localDiagGraph n m` (`1 ≤ m`) has degree at most `2`. -/
theorem degree_localDiagGraph_le_two {n m : ℕ} (hm : 1 ≤ m) (p : PrismSquare n m × Bool) :
    (localDiagGraph n m).degree p ≤ 2 := by
  rcases neighborFinset_localDiagGraph_cases hm p with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega

/-- A vertex `p` in `localDiagGraph n m` (`1 ≤ m`) has degree `2` iff neither of its two active
corners is a cuboid corner. -/
theorem degree_localDiagGraph_eq_two_iff {n m : ℕ} (hm : 1 ≤ m) (p : PrismSquare n m × Bool) :
    (localDiagGraph n m).degree p = 2 ↔
      ¬ IsCuboidCorner n m (activeCorner p false) ∧ ¬ IsCuboidCorner n m (activeCorner p true) := by
  rw [← stepAcross_eq_none_iff hm p false, ← stepAcross_eq_none_iff hm p true]
  rcases neighborFinset_localDiagGraph_cases hm p with
    ⟨h1, h2, hd⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hd⟩ | ⟨h1, h2, hd⟩ <;> simp [h1, h2, hd]
private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v a b : V}
    {w : G.Walk u v} (h : s(a, b) ∈ w.edges) : b ∈ w.support := by induction w with
  | nil => simp at h
  | @cons x y z _ w' ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk, SimpleGraph.Walk.support_cons] at h ⊢
    rcases h with (⟨_, rfl⟩ | ⟨_, rfl⟩) | h' <;>
      [exact Or.inr w'.start_mem_support; exact Or.inl rfl; exact Or.inr (ih h')]

/-- A maximal diagonal `C` on an `n × n × m` square prism (`1 ≤ m`) is closed iff every vertex in
the connected component `C` of `localDiagGraph n m` has degree `2`. -/
theorem MaximalDiagonal.isClosed_iff_forall_degree_eq_two {n m : ℕ} (hm : 1 ≤ m)
    (C : MaximalDiagonal n m) : C.IsClosed ↔ ∀ q : PrismSquare n m × Bool,
      (localDiagGraph n m).connectedComponentMk q = C → (localDiagGraph n m).degree q = 2 := by
  have hncard_deg : ∀ v : PrismSquare n m × Bool,
      ((localDiagGraph n m).neighborSet v).ncard = (localDiagGraph n m).degree v := fun v ↦ by
    rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1
  rw [MaximalDiagonal.isClosed_def]; refine ⟨?_, ?_⟩
  · rintro ⟨p, w, hwc, hsupp⟩ q hq
    have h2 := hwc.ncard_neighborSet_toSubgraph_eq_two ((hsupp q).mp hq)
    have hsub := Set.ncard_le_ncard (w.toSubgraph.neighborSet_subset q) (Set.toFinite _)
    rw [hncard_deg q] at hsub; have hle := degree_localDiagGraph_le_two hm q; omega
  · intro hdeg; induction C using SimpleGraph.ConnectedComponent.ind with
    | h p₀ =>
      let S : Set ℕ := {k | ∃ (u : PrismSquare n m × Bool) (P : (localDiagGraph n m).Walk u p₀),
        P.IsPath ∧ P.length = k}; have hne : S.Nonempty := ⟨0, p₀, .nil, .nil, rfl⟩
      have hbdd : BddAbove S := ⟨Fintype.card (PrismSquare n m × Bool), by
        rintro k ⟨u, P, hP, rfl⟩; have hlen := hP.support_nodup.length_le_card
        rw [SimpleGraph.Walk.length_support] at hlen; omega⟩
      obtain ⟨u, P, hP, hmax_eq⟩ := Nat.sSup_mem hne hbdd
      have hmax : ∀ (v : PrismSquare n m × Bool) (Q : (localDiagGraph n m).Walk v p₀), Q.IsPath →
          Q.length ≤ P.length := fun v Q hQ ↦ hmax_eq ▸ le_csSup hbdd ⟨v, Q, hQ, rfl⟩
      cases P with
      | nil =>
        have hdu : ((localDiagGraph n m).neighborFinset p₀).card = 2 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg p₀ rfl]
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hdu]; decide)
        rw [SimpleGraph.mem_neighborFinset] at hx
        have hlt := hmax x (.cons hx.symm .nil) (SimpleGraph.Walk.IsPath.nil.cons (by
          simp [((localDiagGraph n m).ne_of_adj hx).symm]))
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlt; omega
      | @cons u v₁ _ h₀ P' =>
        have huC : (localDiagGraph n m).connectedComponentMk u =
            (localDiagGraph n m).connectedComponentMk p₀ :=
          SimpleGraph.ConnectedComponent.eq.mpr ⟨.cons h₀ P'⟩
        have hdu : ((localDiagGraph n m).neighborFinset u).card = 2 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg u huC]
        have hmemP : ∀ x, (localDiagGraph n m).Adj u x →
            x ∈ (SimpleGraph.Walk.cons h₀ P').support := by intro x hadj; by_contra hx; (
          have hlt := hmax x (.cons hadj.symm (.cons h₀ P')) (hP.cons hx)
          simp only [SimpleGraph.Walk.length_cons] at hlt; omega)
        obtain ⟨x, hx_nb, hx_ne_v₁⟩ : ∃ x ∈ (localDiagGraph n m).neighborFinset u, x ≠ v₁ := by
          by_contra! hall
          have hc := Finset.card_le_card (s := (localDiagGraph n m).neighborFinset u) (t := {v₁})
            fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
          simp only [Finset.card_singleton] at hc; omega
        rw [SimpleGraph.mem_neighborFinset] at hx_nb
        have hx_ne_u : x ≠ u := ((localDiagGraph n m).ne_of_adj hx_nb).symm
        have hx_supp := hmemP x hx_nb; have hx_supp' : x ∈ P'.support := by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx_supp
          exact hx_supp.resolve_left hx_ne_u
        let Q : (localDiagGraph n m).Walk u x := .cons h₀ (P'.takeUntil x hx_supp')
        have hQ_eq : (SimpleGraph.Walk.cons h₀ P').takeUntil x hx_supp = Q :=
          SimpleGraph.Walk.takeUntil_cons hx_supp' hx_ne_u.symm h₀
        have hu_not_P' : u ∉ P'.support := (SimpleGraph.Walk.cons_isPath_iff h₀ P').mp hP |>.2
        have hnot_edge : s(x, u) ∉ Q.edges := by
          simp only [Q, SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq, Sym2.rel_iff',
            Prod.mk.injEq, Prod.swap_prod_mk]; rintro ((⟨rfl, _⟩ | ⟨rfl, _⟩) | hedge) <;> [
            exact hx_ne_u rfl; exact hx_ne_v₁ rfl; exact hu_not_P'
              (SimpleGraph.Walk.support_takeUntil_subset_support P' hx_supp'
                (mem_support_of_mem_edges hedge))]
        let w : (localDiagGraph n m).Walk x x := .cons hx_nb.symm Q; have hwc : w.IsCycle :=
          (SimpleGraph.Walk.cons_isCycle_iff Q hx_nb.symm).mpr ⟨hQ_eq ▸ hP.takeUntil hx_supp,
            hnot_edge⟩; have hxC := (SimpleGraph.ConnectedComponent.eq.mpr ⟨Q.reverse⟩).trans huC
        have hclosed : ∀ a ∈ w.support, ∀ b, (localDiagGraph n m).Adj a b → b ∈ w.support := by
          intro a ha b hab; have haC := (SimpleGraph.ConnectedComponent.eq.mpr
            (w.reachable_of_mem_support ha w.start_mem_support)).trans hxC
          have hsub_eq : w.toSubgraph.neighborSet a = (localDiagGraph n m).neighborSet a :=
            Set.eq_of_subset_of_ncard_le (w.toSubgraph.neighborSet_subset a)
              (by rw [hncard_deg a, hdeg a haC, hwc.ncard_neighborSet_toSubgraph_eq_two ha])
              (Set.toFinite _)
          have hb_sub : b ∈ w.toSubgraph.neighborSet a := by rw [hsub_eq]; exact hab
          exact w.mem_verts_toSubgraph.mp (w.toSubgraph.edge_vert hb_sub.symm)
        have hwalk : ∀ {a q}, (localDiagGraph n m).Walk a q → a ∈ w.support → q ∈ w.support := by
          intro a q R ha; induction R with
          | nil => exact ha | cons hadj _ ih => exact ih (hclosed _ ha _ hadj)
        refine ⟨x, w, hwc, fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩⟩
        · obtain ⟨R⟩ := SimpleGraph.ConnectedComponent.eq.mp (hxC.trans hq.symm)
          exact hwalk R w.start_mem_support
        · exact (SimpleGraph.ConnectedComponent.eq.mpr
            (w.reachable_of_mem_support hq w.start_mem_support)).trans hxC

/-- A maximal diagonal `C` (`1 ≤ m`) is open iff some vertex in `C` has degree `< 2`. -/
theorem MaximalDiagonal.isOpen_iff_exists_degree_lt_two {n m : ℕ} (hm : 1 ≤ m)
    (C : MaximalDiagonal n m) : C.IsOpen ↔ ∃ q : PrismSquare n m × Bool,
      (localDiagGraph n m).connectedComponentMk q = C ∧ (localDiagGraph n m).degree q < 2 := by
  rw [MaximalDiagonal.isOpen_def, MaximalDiagonal.isClosed_iff_forall_degree_eq_two hm]; push Not
  refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
  have hle := degree_localDiagGraph_le_two hm q; omega

/-- A maximal diagonal `C` (`1 ≤ m`) is open iff some tagged square in `C` has a cuboid corner as
one of its active corners. -/
theorem MaximalDiagonal.isOpen_iff_exists_isCuboidCorner {n m : ℕ} (hm : 1 ≤ m)
    (C : MaximalDiagonal n m) : C.IsOpen ↔ ∃ (q : PrismSquare n m × Bool) (dir : Bool),
      (localDiagGraph n m).connectedComponentMk q = C ∧
        IsCuboidCorner n m (activeCorner q dir) := by
  rw [MaximalDiagonal.isOpen_def, MaximalDiagonal.isClosed_iff_forall_degree_eq_two hm]; push Not
  simp only [ne_eq, degree_localDiagGraph_eq_two_iff hm, Bool.exists_bool]
  exact exists_congr fun _ ↦ by tauto

end Papers.arxiv_2006_16014
