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

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Bishop Movement and Diagonal Geometry on the Surface of a Square Prism

This module formalizes the chessboard geometry, local and maximal diagonal structures, and bishop
graph $B^3_{n, n, m}$ on the surface of an $n \times n \times m$ square prism.

We model the surface of the axis-aligned polyhedron $[0, n] \times [0, n] \times [0, m] \subset
\mathbb{R}^3$ directly via its unit squares (`PrismSquare n m`) and their four corners in the
integer lattice $\mathbb{Z}^3$ (`squareCornerAt`, `squareCorners`). Because every lattice vertex
$v = (x, y, z) \in \mathbb{Z}^3$ carries a global parity `vertexParity v` given by the parity of
$x + y + z$, and the four corners of every unit square alternate in parity around the square,
diagonal bishop steps across shared single corners preserve vertex parity everywhere on the prism
surface, including across all twelve polyhedral edges.

Consequently, the local diagonal continuation graph `localDiagGraph n m` on parity-tagged squares
`PrismSquare n m × Bool` decomposes cleanly by parity, no maximal diagonal (`MaximalDiagonal n m`)
crosses itself in opposite directions on the same square, and every bishop in an independent set of
`squarePrismBishopGraph n m` covers two distinct maximal diagonals (one of each parity).

## Main declarations

* `Papers.arxiv_2006_16014.PrismFace`, `Papers.arxiv_2006_16014.card_prismFace`: the six faces
  of an $n \times n \times m$ square prism.
* `Papers.arxiv_2006_16014.PrismSquare`, `Papers.arxiv_2006_16014.prismSquareEquiv`,
  `Papers.arxiv_2006_16014.card_prismSquare`: the $2 n^2 + 4 n m$ unit squares on the surface.
* `Papers.arxiv_2006_16014.faceOf`, `Papers.arxiv_2006_16014.IsFaceCorner`,
  `Papers.arxiv_2006_16014.card_faceCorners`: face projection and the $24$ face-corner squares
  for $2 \le n$ and $2 \le m$.
* `Papers.arxiv_2006_16014.perimPoint`, `Papers.arxiv_2006_16014.squareCornerAt`,
  `Papers.arxiv_2006_16014.squareCorners`, `Papers.arxiv_2006_16014.vertexParity`: intrinsic
  3D lattice-corner geometry on $\partial([0, n] \times [0, n] \times [0, m])$ and vertex parity.
* `Papers.arxiv_2006_16014.localDiagGraph`, `Papers.arxiv_2006_16014.sameFaceLocalDiagGraph`:
  local diagonal continuation graphs with and without face-edge identifications.
* `Papers.arxiv_2006_16014.IsDiagonal`: sets of consecutive diagonally adjacent squares.
* `Papers.arxiv_2006_16014.MaximalDiagonal`, `Papers.arxiv_2006_16014.diagOf`,
  `Papers.arxiv_2006_16014.MaximalDiagonal.parity`,
  `Papers.arxiv_2006_16014.MaximalDiagonal.squares`,
  `Papers.arxiv_2006_16014.IsMaximalDiagonal`: maximal diagonals and zero self-crossing.
* `Papers.arxiv_2006_16014.BoundedDiagonal`, `Papers.arxiv_2006_16014.boundedDiagOf`,
  `Papers.arxiv_2006_16014.BoundedDiagonal.squares`,
  `Papers.arxiv_2006_16014.IsBoundedDiagonal`: bounded diagonals within single faces.
* `Papers.arxiv_2006_16014.MaximalDiagonal.IsClosed`,
  `Papers.arxiv_2006_16014.MaximalDiagonal.IsOpen`: closed (cyclic) and open maximal diagonals.
* `Papers.arxiv_2006_16014.squarePrismBishopGraph`,
  `Papers.arxiv_2006_16014.isClique_maximalDiagonal_squares`,
  `Papers.arxiv_2006_16014.isIndepSet_iff_diagOf_injOn`,
  `Papers.arxiv_2006_16014.two_mul_card_le_card_maximalDiagonal_of_isIndepSet`,
  `Papers.arxiv_2006_16014.indepNum_le_half_card_maximalDiagonal`,
  `Papers.arxiv_2006_16014.indepNum_le_card_maximalDiagonal_parity`: the bishop graph
  $B^3_{n, n, m}$ and diagonal-counting upper bounds on its independence number
  $\beta_0(B^3_{n, n, m})$.

## Source correspondence

Formalizes Section 1 of `arXiv:2006.16014v1` (`Ind_SqPrism_Pre_Sub.tex`, lines 47--75) and the
self-crossing-free diagonal-counting bound mechanism invoked in Section 2 (line 120):
* Board surface, $24$ face-corner squares, and bishop graph $B^3_{n, n, m}$ (lines 47--51, 68--69):
  `PrismFace`, `PrismSquare`, `IsFaceCorner`, `card_faceCorners`, `squarePrismBishopGraph`.
*  (lines 52--54): `IsDiagonal`.
*  (lines 58--60): `MaximalDiagonal`, `IsMaximalDiagonal`.
*  (lines 64--66): `BoundedDiagonal`, `IsBoundedDiagonal`.
*  (lines 70--72): `MaximalDiagonal.IsClosed`, `MaximalDiagonal.IsOpen`.
* Diagonal non-self-crossing and bishop independence upper bound (lines 62, 120):
  `eq_of_diagOf_eq`, `diagOf_false_ne_diagOf_true`,
  `two_mul_card_le_card_maximalDiagonal_of_isIndepSet`, `indepNum_le_half_card_maximalDiagonal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2006_16014

/-! ### Faces and Unit Squares of an `n × n × m` Square Prism -/

/-- The six faces of an `n × n × m` square prism: the left and right `n × n` square end faces and
the four `n × m` rectangular lateral faces indexed cyclically around the perimeter. -/
inductive PrismFace : Type
  /-- The left `n × n` square face (`z = 0`). -/
  | leftSq : PrismFace
  /-- The right `n × n` square face (`z = m`). -/
  | rightSq : PrismFace
  /-- The `f`-th `n × m` rectangular lateral face (`f : Fin 4`). -/
  | rect (f : Fin 4) : PrismFace
  deriving DecidableEq, Repr

/-- Canonical equivalence decomposing `PrismFace` into two square faces and four rectangular
faces. -/
def prismFaceEquiv : PrismFace ≃ Unit ⊕ Unit ⊕ Fin 4 where
  toFun | .leftSq => .inl () | .rightSq => .inr (.inl ()) | .rect f => .inr (.inr f)
  invFun | .inl () => .leftSq | .inr (.inl ()) => .rightSq | .inr (.inr f) => .rect f
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | f <;> rfl

@[simp, grind =] lemma prismFaceEquiv_leftSq : prismFaceEquiv .leftSq = .inl () := rfl
@[simp, grind =] lemma prismFaceEquiv_rightSq : prismFaceEquiv .rightSq = .inr (.inl ()) := rfl
@[simp, grind =] lemma prismFaceEquiv_rect (f : Fin 4) :
    prismFaceEquiv (.rect f) = .inr (.inr f) := rfl
@[simp, grind =] lemma prismFaceEquiv_symm_inl (u : Unit) :
    prismFaceEquiv.symm (.inl u) = .leftSq := rfl
@[simp, grind =] lemma prismFaceEquiv_symm_inr_inl (u : Unit) :
    prismFaceEquiv.symm (.inr (.inl u)) = .rightSq := rfl
@[simp, grind =] lemma prismFaceEquiv_symm_inr_inr (f : Fin 4) :
    prismFaceEquiv.symm (.inr (.inr f)) = .rect f := rfl

/-- Finite enumeration of the six faces of a square prism. -/
instance instFintypePrismFace : Fintype PrismFace :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Fin 4) prismFaceEquiv.symm

/-- An `n × n × m` square prism has `6` faces. -/
@[simp] theorem card_prismFace : Fintype.card PrismFace = 6 := by
  rw [Fintype.card_congr prismFaceEquiv]; simp

/-- A unit chessboard square on the surface of an `n × n × m` square prism, partitioned into the
left `n × n` square face, the right `n × n` square face, and the four `n × m` rectangular lateral
faces. -/
inductive PrismSquare (n m : ℕ) : Type
  /-- Unit square at grid position `(x, y)` on the left `n × n` square face (`z = 0`). -/
  | leftSq (x y : Fin n) : PrismSquare n m
  /-- Unit square at grid position `(x, y)` on the right `n × n` square face (`z = m`). -/
  | rightSq (x y : Fin n) : PrismSquare n m
  /-- Unit square at perimeter offset `u` and axial coordinate `z` on rectangular face `f`. -/
  | rect (f : Fin 4) (u : Fin n) (z : Fin m) : PrismSquare n m
  deriving DecidableEq, Repr

/-- Canonical equivalence decomposing `PrismSquare n m` into the disjoint union of its face
coordinate grids. -/
def prismSquareEquiv (n m : ℕ) :
    PrismSquare n m ≃ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin 4 × Fin n × Fin m) where
  toFun | .leftSq x y => .inl (x, y) | .rightSq x y => .inr (.inl (x, y))
        | .rect f u z => .inr (.inr (f, u, z))
  invFun | .inl (x, y) => .leftSq x y | .inr (.inl (x, y)) => .rightSq x y
         | .inr (.inr (f, u, z)) => .rect f u z
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨x, y⟩ | ⟨x, y⟩ | ⟨f, u, z⟩ <;> rfl

@[simp, grind =] lemma prismSquareEquiv_leftSq {n m : ℕ} (x y : Fin n) :
    prismSquareEquiv n m (.leftSq x y) = .inl (x, y) := rfl
@[simp, grind =] lemma prismSquareEquiv_rightSq {n m : ℕ} (x y : Fin n) :
    prismSquareEquiv n m (.rightSq x y) = .inr (.inl (x, y)) := rfl
@[simp, grind =] lemma prismSquareEquiv_rect {n m : ℕ} (f : Fin 4) (u : Fin n) (z : Fin m) :
    prismSquareEquiv n m (.rect f u z) = .inr (.inr (f, u, z)) := rfl
@[simp, grind =] lemma prismSquareEquiv_symm_inl {n m : ℕ} (p : Fin n × Fin n) :
    (prismSquareEquiv n m).symm (.inl p) = .leftSq p.1 p.2 := rfl
@[simp, grind =] lemma prismSquareEquiv_symm_inr_inl {n m : ℕ} (p : Fin n × Fin n) :
    (prismSquareEquiv n m).symm (.inr (.inl p)) = .rightSq p.1 p.2 := rfl
@[simp, grind =] lemma prismSquareEquiv_symm_inr_inr {n m : ℕ} (p : Fin 4 × Fin n × Fin m) :
    (prismSquareEquiv n m).symm (.inr (.inr p)) = .rect p.1 p.2.1 p.2.2 := rfl

/-- Finite enumeration of the unit squares on the surface of an `n × n × m` square prism. -/
instance instFintypePrismSquare (n m : ℕ) : Fintype (PrismSquare n m) :=
  Fintype.ofEquiv _ (prismSquareEquiv n m).symm

/-- The surface of an `n × n × m` square prism consists of `2 * n ^ 2 + 4 * n * m` unit squares. -/
@[simp] theorem card_prismSquare (n m : ℕ) :
    Fintype.card (PrismSquare n m) = 2 * n ^ 2 + 4 * n * m := by
  rw [Fintype.card_congr (prismSquareEquiv n m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, sq, Nat.mul_assoc]; omega

/-- Any unit square on an `n × n × m` square prism witnesses `1 ≤ n`. -/
theorem one_le_of_prismSquare {n m : ℕ} (s : PrismSquare n m) : 1 ≤ n := by
  cases s with
  | leftSq x _ => exact Nat.succ_le_of_lt x.pos
  | rightSq x _ => exact Nat.succ_le_of_lt x.pos
  | rect _ u _ => exact Nat.succ_le_of_lt u.pos

/-- The face of the square prism on which a unit square lies. -/
def faceOf {n m : ℕ} : PrismSquare n m → PrismFace
  | .leftSq _ _ => .leftSq
  | .rightSq _ _ => .rightSq
  | .rect f _ _ => .rect f

/-- Unfolding characterization of `faceOf` by cases on `PrismSquare`. -/
theorem faceOf_def {n m : ℕ} (s : PrismSquare n m) :
    faceOf s = match s with
      | .leftSq _ _ => .leftSq | .rightSq _ _ => .rightSq | .rect f _ _ => .rect f := by
  cases s <;> rfl

@[simp, grind =] lemma faceOf_leftSq {n m : ℕ} (x y : Fin n) :
    faceOf (PrismSquare.leftSq (m := m) x y) = .leftSq := rfl
@[simp, grind =] lemma faceOf_rightSq {n m : ℕ} (x y : Fin n) :
    faceOf (PrismSquare.rightSq (m := m) x y) = .rightSq := rfl
@[simp, grind =] lemma faceOf_rect {n m : ℕ} (f : Fin 4) (u : Fin n) (z : Fin m) :
    faceOf (PrismSquare.rect f u z) = .rect f := rfl

/-- Predicate identifying the corner unit squares of each of the six faces of the prism. -/
def IsFaceCorner {n m : ℕ} : PrismSquare n m → Prop
  | .leftSq x y => (x.1 = 0 ∨ x.1 + 1 = n) ∧ (y.1 = 0 ∨ y.1 + 1 = n)
  | .rightSq x y => (x.1 = 0 ∨ x.1 + 1 = n) ∧ (y.1 = 0 ∨ y.1 + 1 = n)
  | .rect _ u z => (u.1 = 0 ∨ u.1 + 1 = n) ∧ (z.1 = 0 ∨ z.1 + 1 = m)

/-- Unfolding characterization of `IsFaceCorner` by cases on `PrismSquare`. -/
theorem isFaceCorner_def {n m : ℕ} (s : PrismSquare n m) :
    IsFaceCorner s ↔
      match s with
      | .leftSq x y => (x.1 = 0 ∨ x.1 + 1 = n) ∧ (y.1 = 0 ∨ y.1 + 1 = n)
      | .rightSq x y => (x.1 = 0 ∨ x.1 + 1 = n) ∧ (y.1 = 0 ∨ y.1 + 1 = n)
      | .rect _ u z => (u.1 = 0 ∨ u.1 + 1 = n) ∧ (z.1 = 0 ∨ z.1 + 1 = m) := by
  cases s <;> rfl

@[simp, grind =] lemma isFaceCorner_leftSq {n m : ℕ} (x y : Fin n) :
    IsFaceCorner (PrismSquare.leftSq (m := m) x y) ↔
      (x.1 = 0 ∨ x.1 + 1 = n) ∧ (y.1 = 0 ∨ y.1 + 1 = n) := Iff.rfl
@[simp, grind =] lemma isFaceCorner_rightSq {n m : ℕ} (x y : Fin n) :
    IsFaceCorner (PrismSquare.rightSq (m := m) x y) ↔
      (x.1 = 0 ∨ x.1 + 1 = n) ∧ (y.1 = 0 ∨ y.1 + 1 = n) := Iff.rfl
@[simp, grind =] lemma isFaceCorner_rect {n m : ℕ} (f : Fin 4) (u : Fin n) (z : Fin m) :
    IsFaceCorner (PrismSquare.rect f u z) ↔
      (u.1 = 0 ∨ u.1 + 1 = n) ∧ (z.1 = 0 ∨ z.1 + 1 = m) := Iff.rfl

/-- `IsFaceCorner` is decidable on every `PrismSquare n m`. -/
instance instDecidablePredIsFaceCorner (n m : ℕ) :
    DecidablePred (IsFaceCorner (n := n) (m := m)) := fun s ↦ by
  cases s <;> unfold IsFaceCorner <;> exact inferInstance

private abbrev EndCoord (k : ℕ) : Type := {i : Fin k // i.1 = 0 ∨ i.1 + 1 = k}

private lemma card_endCoord {k : ℕ} (hk : 2 ≤ k) : Fintype.card (EndCoord k) = 2 := by
  rw [Fintype.card_subtype]
  have hfilter :
      Finset.univ.filter (fun i : Fin k ↦ i.1 = 0 ∨ i.1 + 1 = k) =
        {⟨0, by omega⟩, ⟨k - 1, by omega⟩} := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hfilter, Finset.card_pair]
  simp only [ne_eq, Fin.ext_iff]
  omega

private def faceCornerEquiv (n m : ℕ) :
    {s : PrismSquare n m // IsFaceCorner s} ≃
      (EndCoord n × EndCoord n) ⊕ (EndCoord n × EndCoord n) ⊕
        (Fin 4 × EndCoord n × EndCoord m) where
  toFun
    | ⟨.leftSq x y, h⟩ => .inl (⟨x, h.1⟩, ⟨y, h.2⟩)
    | ⟨.rightSq x y, h⟩ => .inr (.inl (⟨x, h.1⟩, ⟨y, h.2⟩))
    | ⟨.rect f u z, h⟩ => .inr (.inr (f, ⟨u, h.1⟩, ⟨z, h.2⟩))
  invFun
    | .inl (x, y) => ⟨.leftSq x.1 y.1, ⟨x.2, y.2⟩⟩
    | .inr (.inl (x, y)) => ⟨.rightSq x.1 y.1, ⟨x.2, y.2⟩⟩
    | .inr (.inr (f, u, z)) => ⟨.rect f u.1 z.1, ⟨u.2, z.2⟩⟩
  left_inv := fun ⟨s, _⟩ ↦ by cases s <;> rfl
  right_inv x := by rcases x with ⟨x, y⟩ | ⟨x, y⟩ | ⟨f, u, z⟩ <;> rfl

/-- When `2 ≤ n` and `2 ≤ m`, each of the `6` faces has `4` distinct corner squares, giving `24`
face-corner squares in total. -/
theorem card_faceCorners {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (Finset.univ.filter (IsFaceCorner (n := n) (m := m))).card = 24 := by
  rw [← Fintype.card_subtype, Fintype.card_congr (faceCornerEquiv n m)]
  simp [card_endCoord hn, card_endCoord hm]

/-! ### Intrinsic 3D Polyhedral Grid Geometry on `∂([0, n] × [0, n] × [0, m])` -/

/-- Parameterization of the `4 * n` integer lattice points around the boundary of `[0, n] × [0, n]`
starting at `(n, 0)` and traversing `(n, 0) → (n, n) → (0, n) → (0, 0) → (n, 0)`. -/
def perimPoint (n t : ℕ) : ℤ × ℤ :=
  let t' := t % (4 * n)
  if t' < n then ((n : ℤ), (t' : ℤ))
  else if t' < 2 * n then ((2 * n - t' : ℤ), (n : ℤ))
  else if t' < 3 * n then (0, (3 * n - t' : ℤ))
  else ((t' - 3 * n : ℤ), 0)

/-- Unfolding characterization of `perimPoint`. -/
theorem perimPoint_def (n t : ℕ) :
    perimPoint n t =
      let t' := t % (4 * n)
      if t' < n then ((n : ℤ), (t' : ℤ))
      else if t' < 2 * n then ((2 * n - t' : ℤ), (n : ℤ))
      else if t' < 3 * n then (0, (3 * n - t' : ℤ))
      else ((t' - 3 * n : ℤ), 0) :=
  rfl

@[simp] lemma perimPoint_mod (n t : ℕ) : perimPoint n (t % (4 * n)) = perimPoint n t := by
  simp [perimPoint]

@[simp] lemma perimPoint_add_four_mul (n t : ℕ) : perimPoint n (t + 4 * n) = perimPoint n t := by
  simp [perimPoint]

private lemma perimPoint_of_lt_four_mul {n t : ℕ} (ht : t < 4 * n) :
    perimPoint n t =
      if t < n then ((n : ℤ), (t : ℤ))
      else if t < 2 * n then ((2 * n - t : ℤ), (n : ℤ))
      else if t < 3 * n then (0, (3 * n - t : ℤ))
      else ((t - 3 * n : ℤ), 0) := by rw [perimPoint, Nat.mod_eq_of_lt ht]

/-- Side `0` (`x = n`, `0 ≤ y ≤ n`) evaluation of `perimPoint`. -/
theorem perimPoint_side_zero {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    perimPoint n k = ((n : ℤ), (k : ℤ)) := by
  rw [perimPoint_of_lt_four_mul (by omega)]; split_ifs <;> ext <;> dsimp <;> omega

/-- Side `1` (`0 ≤ x ≤ n`, `y = n`) evaluation of `perimPoint`. -/
theorem perimPoint_side_one {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    perimPoint n (n + k) = ((n - k : ℤ), (n : ℤ)) := by
  rw [perimPoint_of_lt_four_mul (by omega)]; split_ifs <;> ext <;> dsimp <;> omega

/-- Side `2` (`x = 0`, `0 ≤ y ≤ n`) evaluation of `perimPoint`. -/
theorem perimPoint_side_two {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    perimPoint n (2 * n + k) = (0, (n - k : ℤ)) := by
  rw [perimPoint_of_lt_four_mul (by omega)]; split_ifs <;> ext <;> dsimp <;> omega

/-- Side `3` (`0 ≤ x ≤ n`, `y = 0`) evaluation of `perimPoint`. -/
theorem perimPoint_side_three {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    perimPoint n (3 * n + k) = ((k : ℤ), 0) := by
  rcases eq_or_lt_of_le hk with hkn | hlt
  · subst k
    have h4 : (3 * n + n) % (4 * n) = 0 := by
      have heq : 3 * n + n = 4 * n := by omega
      rw [heq, Nat.mod_self]
    rw [perimPoint, h4]; split_ifs <;> ext <;> dsimp <;> omega
  · rw [perimPoint_of_lt_four_mul (by omega)]; split_ifs <;> ext <;> dsimp <;> omega

/-- Two perimeter indices yield the same boundary lattice point of `[0, n] × [0, n]` (`1 ≤ n`) if
and only if they are congruent modulo `4 * n`. -/
theorem perimPoint_eq_iff {n : ℕ} (hn : 1 ≤ n) {a b : ℕ} :
    perimPoint n a = perimPoint n b ↔ a % (4 * n) = b % (4 * n) := by
  refine ⟨fun hab ↦ ?_, fun hmod ↦ by rw [← perimPoint_mod n a, ← perimPoint_mod n b, hmod]⟩
  rw [← perimPoint_mod n a, ← perimPoint_mod n b] at hab
  set a' := a % (4 * n); set b' := b % (4 * n)
  have ha' : a' < 4 * n := Nat.mod_lt a (by omega)
  have hb' : b' < 4 * n := Nat.mod_lt b (by omega)
  rw [perimPoint_of_lt_four_mul ha', perimPoint_of_lt_four_mul hb'] at hab
  split_ifs at hab <;> simp only [Prod.mk.injEq] at hab <;> omega

/-- Adjacent perimeter indices modulo `4 * n` always give distinct lattice points when `1 ≤ n`. -/
theorem perimPoint_ne_succ {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    perimPoint n t ≠ perimPoint n (t + 1) := by
  rw [ne_eq, perimPoint_eq_iff hn]
  have hdiv1 : t % (4 * n) + 4 * (n * (t / (4 * n))) = t := by
    rw [← Nat.mul_assoc]; exact Nat.mod_add_div t (4 * n)
  have hdiv2 : (t + 1) % (4 * n) + 4 * (n * ((t + 1) / (4 * n))) = t + 1 := by
    rw [← Nat.mul_assoc]; exact Nat.mod_add_div (t + 1) (4 * n)
  omega

private lemma perimPoint_coord_sum_mod_two (n t : ℕ) :
    ((perimPoint n t).1 + (perimPoint n t).2) % 2 = ((n : ℤ) + (t : ℤ)) % 2 := by
  have hrq : t % (4 * n) + 4 * (n * (t / (4 * n))) = t := by
    rw [← Nat.mul_assoc]; exact Nat.mod_add_div t (4 * n)
  set r := t % (4 * n); set q := n * (t / (4 * n))
  have hcast : (r : ℤ) + 4 * (q : ℤ) = (t : ℤ) := by exact_mod_cast hrq
  have hp : perimPoint n t =
      if r < n then ((n : ℤ), (r : ℤ))
      else if r < 2 * n then ((2 * n - r : ℤ), (n : ℤ))
      else if r < 3 * n then (0, (3 * n - r : ℤ))
      else ((r - 3 * n : ℤ), 0) := rfl
  rw [hp]; split_ifs <;> dsimp <;> omega

private lemma decide_odd_int_eq_of_mod_two_eq {a b : ℤ} (h : a % 2 = b % 2) :
    decide (Odd a) = decide (Odd b) := by simp only [Int.odd_iff, h]

private lemma decide_odd_int_eq_not_of_mod_two_ne {a b : ℤ} (h : a % 2 ≠ b % 2) :
    decide (Odd a) = !decide (Odd b) := by
  simp only [Int.odd_iff]
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb <;> simp_all

/-- Stepping from `t` to `t + 1` along `perimPoint n` flips the parity of the coordinate sum
`x + y`. -/
theorem perimPoint_odd_add_succ (n t : ℕ) :
    decide (Odd ((perimPoint n (t + 1)).1 + (perimPoint n (t + 1)).2)) =
      !decide (Odd ((perimPoint n t).1 + (perimPoint n t).2)) := by
  apply decide_odd_int_eq_not_of_mod_two_ne
  rw [perimPoint_coord_sum_mod_two, perimPoint_coord_sum_mod_two]
  push_cast
  omega

/-- The four 3D integer lattice corners (`i : Fin 4`) of a unit square `s` on the boundary of
`[0, n] × [0, n] × [0, m]`, ordered cyclically around `s` so opposite corners are `0, 2` and
`1, 3`. -/
def squareCornerAt {n m : ℕ} : PrismSquare n m → Fin 4 → ℤ × ℤ × ℤ
  | .leftSq x y, ⟨0, _⟩ => ((x.1 : ℤ), (y.1 : ℤ), 0)
  | .leftSq x y, ⟨1, _⟩ => ((x.1 : ℤ) + 1, (y.1 : ℤ), 0)
  | .leftSq x y, ⟨2, _⟩ => ((x.1 : ℤ) + 1, (y.1 : ℤ) + 1, 0)
  | .leftSq x y, ⟨3, _⟩ => ((x.1 : ℤ), (y.1 : ℤ) + 1, 0)
  | .rightSq x y, ⟨0, _⟩ => ((x.1 : ℤ), (y.1 : ℤ), (m : ℤ))
  | .rightSq x y, ⟨1, _⟩ => ((x.1 : ℤ) + 1, (y.1 : ℤ), (m : ℤ))
  | .rightSq x y, ⟨2, _⟩ => ((x.1 : ℤ) + 1, (y.1 : ℤ) + 1, (m : ℤ))
  | .rightSq x y, ⟨3, _⟩ => ((x.1 : ℤ), (y.1 : ℤ) + 1, (m : ℤ))
  | .rect f u z, ⟨0, _⟩ =>
    ((perimPoint n (f.1 * n + u.1)).1, (perimPoint n (f.1 * n + u.1)).2, (z.1 : ℤ))
  | .rect f u z, ⟨1, _⟩ =>
    ((perimPoint n (f.1 * n + u.1 + 1)).1, (perimPoint n (f.1 * n + u.1 + 1)).2, (z.1 : ℤ))
  | .rect f u z, ⟨2, _⟩ =>
    ((perimPoint n (f.1 * n + u.1 + 1)).1, (perimPoint n (f.1 * n + u.1 + 1)).2, (z.1 : ℤ) + 1)
  | .rect f u z, ⟨3, _⟩ =>
    ((perimPoint n (f.1 * n + u.1)).1, (perimPoint n (f.1 * n + u.1)).2, (z.1 : ℤ) + 1)

@[simp, grind =] lemma squareCornerAt_leftSq_zero {n m : ℕ} (x y : Fin n) :
    squareCornerAt (PrismSquare.leftSq (m := m) x y) 0 = ((x.1 : ℤ), (y.1 : ℤ), 0) := rfl
@[simp, grind =] lemma squareCornerAt_leftSq_one {n m : ℕ} (x y : Fin n) :
    squareCornerAt (PrismSquare.leftSq (m := m) x y) 1 = ((x.1 : ℤ) + 1, (y.1 : ℤ), 0) := rfl
@[simp, grind =] lemma squareCornerAt_leftSq_two {n m : ℕ} (x y : Fin n) :
    squareCornerAt (PrismSquare.leftSq (m := m) x y) 2 = ((x.1 : ℤ) + 1, (y.1 : ℤ) + 1, 0) := rfl
@[simp, grind =] lemma squareCornerAt_leftSq_three {n m : ℕ} (x y : Fin n) :
    squareCornerAt (PrismSquare.leftSq (m := m) x y) 3 = ((x.1 : ℤ), (y.1 : ℤ) + 1, 0) := rfl
@[simp, grind =] lemma squareCornerAt_rightSq_zero {n m : ℕ} (x y : Fin n) :
    squareCornerAt (PrismSquare.rightSq (m := m) x y) 0 = ((x.1 : ℤ), (y.1 : ℤ), (m : ℤ)) := rfl
@[simp, grind =] lemma squareCornerAt_rightSq_one {n m : ℕ} (x y : Fin n) :
    squareCornerAt (PrismSquare.rightSq (m := m) x y) 1 = ((x.1 : ℤ) + 1, (y.1 : ℤ), (m : ℤ)) := rfl
@[simp, grind =] lemma squareCornerAt_rightSq_two {n m : ℕ} (x y : Fin n) :
    squareCornerAt (PrismSquare.rightSq (m := m) x y) 2 =
      ((x.1 : ℤ) + 1, (y.1 : ℤ) + 1, (m : ℤ)) := rfl
@[simp, grind =] lemma squareCornerAt_rightSq_three {n m : ℕ} (x y : Fin n) :
    squareCornerAt (PrismSquare.rightSq (m := m) x y) 3 = ((x.1 : ℤ), (y.1 : ℤ) + 1, (m : ℤ)) := rfl
@[simp, grind =] lemma squareCornerAt_rect_zero {n m : ℕ} (f : Fin 4) (u : Fin n) (z : Fin m) :
    squareCornerAt (.rect f u z) 0 =
      ((perimPoint n (f.1 * n + u.1)).1, (perimPoint n (f.1 * n + u.1)).2, (z.1 : ℤ)) := rfl
@[simp, grind =] lemma squareCornerAt_rect_one {n m : ℕ} (f : Fin 4) (u : Fin n) (z : Fin m) :
    squareCornerAt (.rect f u z) 1 =
      ((perimPoint n (f.1 * n + u.1 + 1)).1, (perimPoint n (f.1 * n + u.1 + 1)).2, (z.1 : ℤ)) := rfl
@[simp, grind =] lemma squareCornerAt_rect_two {n m : ℕ} (f : Fin 4) (u : Fin n) (z : Fin m) :
    squareCornerAt (.rect f u z) 2 =
      ((perimPoint n (f.1 * n + u.1 + 1)).1, (perimPoint n (f.1 * n + u.1 + 1)).2,
        (z.1 : ℤ) + 1) := rfl
@[simp, grind =] lemma squareCornerAt_rect_three {n m : ℕ} (f : Fin 4) (u : Fin n) (z : Fin m) :
    squareCornerAt (.rect f u z) 3 =
      ((perimPoint n (f.1 * n + u.1)).1, (perimPoint n (f.1 * n + u.1)).2, (z.1 : ℤ) + 1) := rfl

/-- The finite set of four 3D integer lattice corners of a unit square `s`. -/
def squareCorners {n m : ℕ} (s : PrismSquare n m) : Finset (ℤ × ℤ × ℤ) :=
  Finset.univ.image (squareCornerAt s)

/-- Unfolding characterization of `squareCorners`. -/
theorem squareCorners_def {n m : ℕ} (s : PrismSquare n m) :
    squareCorners s = Finset.univ.image (squareCornerAt s) := rfl

@[simp, grind =] lemma mem_squareCorners_iff {n m : ℕ} {s : PrismSquare n m} {v : ℤ × ℤ × ℤ} :
    v ∈ squareCorners s ↔ ∃ i : Fin 4, squareCornerAt s i = v := by
  simp [squareCorners]

/-- Explicit four-element presentation of `squareCorners s`. -/
theorem squareCorners_eq_insert {n m : ℕ} (s : PrismSquare n m) :
    squareCorners s =
      {squareCornerAt s 0, squareCornerAt s 1, squareCornerAt s 2, squareCornerAt s 3} := by
  ext v
  simp only [mem_squareCorners_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨_ | _ | _ | _ | i, hi⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- The four indexed corners of any unit square `s` on the prism surface are pairwise distinct. -/
theorem squareCornerAt_injective {n m : ℕ} (s : PrismSquare n m) :
    Function.Injective (squareCornerAt s) := by
  intro i j hij
  have hn : 1 ≤ n := one_le_of_prismSquare s
  cases s with
  | leftSq x y =>
    rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;>
      simp only [squareCornerAt, Prod.mk.injEq, Fin.ext_iff] at hij ⊢ <;> omega
  | rightSq x y =>
    rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;>
      simp only [squareCornerAt, Prod.mk.injEq, Fin.ext_iff] at hij ⊢ <;> omega
  | rect f u z =>
    have hne := perimPoint_ne_succ hn (f.1 * n + u.1)
    rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;>
      try (simp only [Fin.ext_iff]; omega)
    all_goals
      simp only [squareCornerAt, Prod.mk.injEq] at hij
      first | omega | (exfalso; apply hne; ext <;> omega)

/-- Every unit square on the surface of the prism has exactly `4` lattice corners. -/
@[simp]
theorem card_squareCorners {n m : ℕ} (s : PrismSquare n m) :
    (squareCorners s).card = 4 := by
  rw [squareCorners, Finset.card_image_of_injective _ (squareCornerAt_injective s)]
  simp

/-- Global 2-coloring of 3D integer lattice vertices by the parity of `x + y + z`. -/
def vertexParity (v : ℤ × ℤ × ℤ) : Bool :=
  decide (Odd (v.1 + v.2.1 + v.2.2))

/-- Unfolding characterization of `vertexParity`. -/
theorem vertexParity_def (v : ℤ × ℤ × ℤ) :
    vertexParity v = decide (Odd (v.1 + v.2.1 + v.2.2)) := rfl

@[simp, grind =] lemma vertexParity_mk (x y z : ℤ) :
    vertexParity (x, y, z) = decide (Odd (x + y + z)) := rfl

private lemma vertexParity_rect_mod {n m : ℕ} (f : Fin 4) (u : Fin n) (z : Fin m) :
    ((perimPoint n (f.1 * n + u.1 + 1)).1 + (perimPoint n (f.1 * n + u.1 + 1)).2 +
        ((z.1 : ℤ) + 1)) % 2 =
      ((perimPoint n (f.1 * n + u.1)).1 + (perimPoint n (f.1 * n + u.1)).2 + (z.1 : ℤ)) % 2 := by
  have h0 := perimPoint_coord_sum_mod_two n (f.1 * n + u.1)
  have h1 := perimPoint_coord_sum_mod_two n (f.1 * n + u.1 + 1)
  push_cast at h1
  omega

/-- Opposite corners `2` and `0` of any unit square `s` have the same vertex parity. -/
@[simp, grind =]
theorem vertexParity_squareCornerAt_two {n m : ℕ} (s : PrismSquare n m) :
    vertexParity (squareCornerAt s 2) = vertexParity (squareCornerAt s 0) := by
  cases s with
  | leftSq x y => apply decide_odd_int_eq_of_mod_two_eq; dsimp [squareCornerAt]; omega
  | rightSq x y => apply decide_odd_int_eq_of_mod_two_eq; dsimp [squareCornerAt]; omega
  | rect f u z => exact decide_odd_int_eq_of_mod_two_eq (vertexParity_rect_mod f u z)

/-- Opposite corners `3` and `1` of any unit square `s` have the same vertex parity. -/
@[simp, grind =]
theorem vertexParity_squareCornerAt_three {n m : ℕ} (s : PrismSquare n m) :
    vertexParity (squareCornerAt s 3) = vertexParity (squareCornerAt s 1) := by
  cases s with
  | leftSq x y => apply decide_odd_int_eq_of_mod_two_eq; dsimp [squareCornerAt]; omega
  | rightSq x y => apply decide_odd_int_eq_of_mod_two_eq; dsimp [squareCornerAt]; omega
  | rect f u z =>
    apply decide_odd_int_eq_of_mod_two_eq
    have h := vertexParity_rect_mod f u z
    dsimp [squareCornerAt]
    omega

/-- Adjacent corners `1` and `0` of any unit square `s` have opposite vertex parities. -/
@[simp, grind =]
theorem vertexParity_squareCornerAt_one {n m : ℕ} (s : PrismSquare n m) :
    vertexParity (squareCornerAt s 1) = !vertexParity (squareCornerAt s 0) := by
  cases s with
  | leftSq x y => apply decide_odd_int_eq_not_of_mod_two_ne; dsimp [squareCornerAt]; omega
  | rightSq x y => apply decide_odd_int_eq_not_of_mod_two_ne; dsimp [squareCornerAt]; omega
  | rect f u z =>
    apply decide_odd_int_eq_not_of_mod_two_ne
    have h := vertexParity_rect_mod f u z
    dsimp [squareCornerAt]
    omega

/-! ### Local Diagonal Continuation Graphs and Diagonal Classes -/

/-- Local diagonal continuation graph on parity-tagged squares `PrismSquare n m × Bool`. Two tagged
squares `(s₁, b₁)` and `(s₂, b₂)` are adjacent if and only if `b₁ = b₂` and `s₁, s₂` share a
unique 3D lattice corner `v` whose vertex parity equals `b₁`. -/
def localDiagGraph (n m : ℕ) : SimpleGraph (PrismSquare n m × Bool) where
  Adj p q :=
    p.2 = q.2 ∧ ∃ v : ℤ × ℤ × ℤ,
      squareCorners p.1 ∩ squareCorners q.1 = {v} ∧ vertexParity v = p.2
  symm := ⟨fun _ _ ⟨hb, v, hv, hpar⟩ ↦
    ⟨hb.symm, v, by rw [Finset.inter_comm, hv], hb ▸ hpar⟩⟩
  loopless := ⟨fun p ⟨_, v, hv, _⟩ ↦ by
    have hcard := congrArg Finset.card hv
    simp only [Finset.inter_self, card_squareCorners, Finset.card_singleton] at hcard
    omega⟩

/-- Unfolding characterization of adjacency in `localDiagGraph n m`. -/
theorem localDiagGraph_adj_def {n m : ℕ} (p q : PrismSquare n m × Bool) :
    (localDiagGraph n m).Adj p q ↔
      p.2 = q.2 ∧ ∃ v : ℤ × ℤ × ℤ,
        squareCorners p.1 ∩ squareCorners q.1 = {v} ∧ vertexParity v = p.2 := Iff.rfl

/-- Bounded-quantifier characterization of `(localDiagGraph n m).Adj` over the finite corner
intersection. -/
theorem localDiagGraph_adj_iff_mem {n m : ℕ} {p q : PrismSquare n m × Bool} :
    (localDiagGraph n m).Adj p q ↔
      p.2 = q.2 ∧ ∃ v ∈ squareCorners p.1 ∩ squareCorners q.1,
        squareCorners p.1 ∩ squareCorners q.1 = {v} ∧ vertexParity v = p.2 := by
  rw [localDiagGraph_adj_def]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨v, hv, hp⟩ ↦ ⟨v, ?_, hv, hp⟩, fun ⟨v, _, hv, hp⟩ ↦ ⟨v, hv, hp⟩⟩
  rw [hv]
  exact Finset.mem_singleton_self v

/-- Adjacency in `localDiagGraph n m` is decidable. -/
instance instDecidableRelLocalDiagGraphAdj (n m : ℕ) :
    DecidableRel (localDiagGraph n m).Adj := fun _ _ ↦
  decidable_of_iff' _ localDiagGraph_adj_iff_mem

/-- Reachability in `localDiagGraph n m` preserves the diagonal parity tag `Prod.snd`. -/
lemma localDiagGraph_reachable_snd {n m : ℕ} {p q : PrismSquare n m × Bool}
    (h : (localDiagGraph n m).Reachable p q) : p.2 = q.2 := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact hadj.1.trans ih

/-- Subgraph of `localDiagGraph n m` restricting diagonal steps to pairs of squares lying on the
same face of the prism (without crossing face-edge identifications). -/
def sameFaceLocalDiagGraph (n m : ℕ) : SimpleGraph (PrismSquare n m × Bool) where
  Adj p q := faceOf p.1 = faceOf q.1 ∧ (localDiagGraph n m).Adj p q
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun p h ↦ (localDiagGraph n m).loopless.irrefl p h.2⟩

@[simp, grind =]
lemma sameFaceLocalDiagGraph_adj_iff {n m : ℕ} {p q : PrismSquare n m × Bool} :
    (sameFaceLocalDiagGraph n m).Adj p q ↔
      faceOf p.1 = faceOf q.1 ∧ (localDiagGraph n m).Adj p q := Iff.rfl

/-- Adjacency in `sameFaceLocalDiagGraph n m` is decidable. -/
instance instDecidableRelSameFaceLocalDiagGraphAdj (n m : ℕ) :
    DecidableRel (sameFaceLocalDiagGraph n m).Adj := fun p q ↦
  inferInstanceAs (Decidable (faceOf p.1 = faceOf q.1 ∧ (localDiagGraph n m).Adj p q))

/-- `sameFaceLocalDiagGraph n m` is a spanning subgraph of `localDiagGraph n m`. -/
theorem sameFaceLocalDiagGraph_le_localDiagGraph (n m : ℕ) :
    sameFaceLocalDiagGraph n m ≤ localDiagGraph n m :=
  fun _ _ h ↦ h.2

/-- Reachability in `sameFaceLocalDiagGraph n m` preserves `Prod.snd`. -/
lemma sameFaceLocalDiagGraph_reachable_snd {n m : ℕ} {p q : PrismSquare n m × Bool}
    (h : (sameFaceLocalDiagGraph n m).Reachable p q) : p.2 = q.2 :=
  localDiagGraph_reachable_snd (h.mono (sameFaceLocalDiagGraph_le_localDiagGraph n m))

/-- Reachability in `sameFaceLocalDiagGraph n m` preserves the containing face `faceOf`. -/
lemma sameFaceLocalDiagGraph_reachable_faceOf {n m : ℕ} {p q : PrismSquare n m × Bool}
    (h : (sameFaceLocalDiagGraph n m).Reachable p q) : faceOf p.1 = faceOf q.1 := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact hadj.1.trans ih

/-- A diagonal on the surface of an `n × n × m` square prism is the set of squares visited along a
simple path in `localDiagGraph n m` of fixed diagonal parity. -/
def IsDiagonal {n m : ℕ} (D : Set (PrismSquare n m)) : Prop :=
  ∃ (b : Bool) (u v : PrismSquare n m) (w : (localDiagGraph n m).Walk (u, b) (v, b)),
    w.IsPath ∧ D = {s | (s, b) ∈ w.support}

/-- Unfolding characterization of `IsDiagonal`. -/
theorem isDiagonal_def {n m : ℕ} (D : Set (PrismSquare n m)) :
    IsDiagonal D ↔
      ∃ (b : Bool) (u v : PrismSquare n m) (w : (localDiagGraph n m).Walk (u, b) (v, b)),
        w.IsPath ∧ D = {s | (s, b) ∈ w.support} := Iff.rfl

/-- A maximal diagonal on the `n × n × m` square prism is a connected component of the local
diagonal continuation graph `localDiagGraph n m`. -/
abbrev MaximalDiagonal (n m : ℕ) : Type := (localDiagGraph n m).ConnectedComponent

/-- Connected components of `localDiagGraph n m` have decidable equality. -/
instance instDecidableEqMaximalDiagonal (n m : ℕ) : DecidableEq (MaximalDiagonal n m) :=
  fun C₁ C₂ ↦ Quot.recOnSubsingleton₂ C₁ C₂ fun p q ↦
    decidable_of_iff ((localDiagGraph n m).Reachable p q) SimpleGraph.ConnectedComponent.eq.symm

/-- The maximal diagonal passing through square `s` with vertex parity `b`. -/
def diagOf {n m : ℕ} (s : PrismSquare n m) (b : Bool) : MaximalDiagonal n m :=
  (localDiagGraph n m).connectedComponentMk (s, b)

/-- Unfolding characterization of `diagOf`. -/
theorem diagOf_def {n m : ℕ} (s : PrismSquare n m) (b : Bool) :
    diagOf s b = (localDiagGraph n m).connectedComponentMk (s, b) := rfl

/-- Equality of `diagOf` in terms of reachability in `localDiagGraph n m`. -/
theorem diagOf_eq_iff_reachable {n m : ℕ} {s₁ s₂ : PrismSquare n m} {b₁ b₂ : Bool} :
    diagOf s₁ b₁ = diagOf s₂ b₂ ↔ (localDiagGraph n m).Reachable (s₁, b₁) (s₂, b₂) :=
  SimpleGraph.ConnectedComponent.eq

/-- The invariant vertex parity (`Bool`) shared by all tagged squares in a maximal diagonal `C`. -/
def MaximalDiagonal.parity {n m : ℕ} (C : MaximalDiagonal n m) : Bool :=
  C.lift Prod.snd fun _ _ w _ ↦ localDiagGraph_reachable_snd ⟨w⟩

@[simp, grind =] lemma parity_diagOf {n m : ℕ} (s : PrismSquare n m) (b : Bool) :
    (diagOf s b).parity = b := rfl
@[simp, grind =] lemma parity_connectedComponentMk_localDiagGraph {n m : ℕ}
    (p : PrismSquare n m × Bool) :
    MaximalDiagonal.parity ((localDiagGraph n m).connectedComponentMk p) = p.2 := rfl

/-- No maximal diagonal crosses itself in perpendicular directions on the same square: if
`diagOf s b₁ = diagOf s b₂`, then `b₁ = b₂`. -/
theorem eq_of_diagOf_eq {n m : ℕ} {s : PrismSquare n m} {b₁ b₂ : Bool}
    (h : diagOf s b₁ = diagOf s b₂) : b₁ = b₂ := by
  simpa using congrArg MaximalDiagonal.parity h

@[simp] lemma diagOf_inj_right {n m : ℕ} {s : PrismSquare n m} {b₁ b₂ : Bool} :
    diagOf s b₁ = diagOf s b₂ ↔ b₁ = b₂ := ⟨eq_of_diagOf_eq, fun h ↦ h ▸ rfl⟩

/-- The two maximal diagonals passing through any unit square `s` are distinct. -/
lemma diagOf_false_ne_diagOf_true {n m : ℕ} (s : PrismSquare n m) :
    diagOf s false ≠ diagOf s true := by simp

/-- The finite set of unit squares belonging to a maximal diagonal `C`. -/
def MaximalDiagonal.squares {n m : ℕ} (C : MaximalDiagonal n m) : Finset (PrismSquare n m) :=
  Finset.univ.filter (fun s ↦ ∃ b : Bool, diagOf s b = C)

@[simp, grind =] lemma mem_squares_maximalDiagonal_iff {n m : ℕ} {C : MaximalDiagonal n m}
    {s : PrismSquare n m} : s ∈ C.squares ↔ diagOf s C.parity = C := by
  simp only [MaximalDiagonal.squares, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun h ↦ ⟨C.parity, h⟩⟩
  have hpar : b = C.parity := by rw [← hb, parity_diagOf]
  exact hpar ▸ hb

@[grind ←] lemma mem_squares_diagOf_self {n m : ℕ} (s : PrismSquare n m) (b : Bool) :
    s ∈ (diagOf s b).squares := by simp

/-- Because no maximal diagonal crosses itself on a square, the number of squares in a maximal
diagonal `C` equals the number of parity-tagged vertices in the component `C`. -/
theorem card_squares_maximalDiagonal_eq_card_component {n m : ℕ} (C : MaximalDiagonal n m) :
    C.squares.card =
      (Finset.univ.filter
        (fun p : PrismSquare n m × Bool ↦
          (localDiagGraph n m).connectedComponentMk p = C)).card := by
  refine Finset.card_bij (fun s _ ↦ (s, C.parity)) ?_ (fun _ _ _ _ h ↦ congrArg Prod.fst h) ?_
  · intro s hs; simp only [mem_squares_maximalDiagonal_iff, diagOf_def] at hs; simp [hs]
  · rintro ⟨s, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hb : b = C.parity := by rw [← hp, parity_connectedComponentMk_localDiagGraph]
    exact ⟨s, by rw [mem_squares_maximalDiagonal_iff, ← hb, diagOf_def]; exact hp, by simp [hb]⟩

/-- Every maximal diagonal contains at least one unit square. -/
theorem nonempty_squares_maximalDiagonal {n m : ℕ} (C : MaximalDiagonal n m) :
    C.squares.Nonempty := C.ind fun ⟨s, b⟩ ↦ ⟨s, mem_squares_diagOf_self s b⟩

/-- A set of squares on the `n × n × m` square prism is a maximal diagonal if it is the square set
of a connected component of `localDiagGraph n m`. -/
def IsMaximalDiagonal {n m : ℕ} (D : Set (PrismSquare n m)) : Prop :=
  ∃ C : MaximalDiagonal n m, D = (C.squares : Set (PrismSquare n m))

/-- Unfolding characterization of `IsMaximalDiagonal`. -/
theorem isMaximalDiagonal_def {n m : ℕ} (D : Set (PrismSquare n m)) :
    IsMaximalDiagonal D ↔
      ∃ C : MaximalDiagonal n m, D = (C.squares : Set (PrismSquare n m)) := Iff.rfl

/-- A bounded diagonal is a connected component of `sameFaceLocalDiagGraph n m`, i.e., a maximal
set of consecutive diagonally adjacent squares on a single face without crossing face-edge
identifications. -/
abbrev BoundedDiagonal (n m : ℕ) : Type := (sameFaceLocalDiagGraph n m).ConnectedComponent

/-- Connected components of `sameFaceLocalDiagGraph n m` have decidable equality. -/
instance instDecidableEqBoundedDiagonal (n m : ℕ) : DecidableEq (BoundedDiagonal n m) :=
  fun B₁ B₂ ↦ Quot.recOnSubsingleton₂ B₁ B₂ fun p q ↦
    decidable_of_iff ((sameFaceLocalDiagGraph n m).Reachable p q)
      SimpleGraph.ConnectedComponent.eq.symm

/-- The bounded diagonal passing through square `s` with vertex parity `b`. -/
def boundedDiagOf {n m : ℕ} (s : PrismSquare n m) (b : Bool) : BoundedDiagonal n m :=
  (sameFaceLocalDiagGraph n m).connectedComponentMk (s, b)

/-- Unfolding characterization of `boundedDiagOf`. -/
theorem boundedDiagOf_def {n m : ℕ} (s : PrismSquare n m) (b : Bool) :
    boundedDiagOf s b = (sameFaceLocalDiagGraph n m).connectedComponentMk (s, b) := rfl

/-- Invariant vertex parity along a bounded diagonal. -/
def BoundedDiagonal.parity {n m : ℕ} (B : BoundedDiagonal n m) : Bool :=
  B.lift Prod.snd fun _ _ w _ ↦ sameFaceLocalDiagGraph_reachable_snd ⟨w⟩

@[simp, grind =] lemma parity_boundedDiagOf {n m : ℕ} (s : PrismSquare n m) (b : Bool) :
    (boundedDiagOf s b).parity = b := rfl

/-- Invariant prism face containing a bounded diagonal. -/
def BoundedDiagonal.face {n m : ℕ} (B : BoundedDiagonal n m) : PrismFace :=
  B.lift (fun p ↦ faceOf p.1) fun _ _ w _ ↦ sameFaceLocalDiagGraph_reachable_faceOf ⟨w⟩

@[simp, grind =] lemma face_boundedDiagOf {n m : ℕ} (s : PrismSquare n m) (b : Bool) :
    (boundedDiagOf s b).face = faceOf s := rfl

/-- The finite set of unit squares belonging to a bounded diagonal `B`. -/
def BoundedDiagonal.squares {n m : ℕ} (B : BoundedDiagonal n m) : Finset (PrismSquare n m) :=
  Finset.univ.filter (fun s ↦ ∃ b : Bool, boundedDiagOf s b = B)

@[simp, grind =] lemma mem_squares_boundedDiagonal_iff {n m : ℕ} {B : BoundedDiagonal n m}
    {s : PrismSquare n m} : s ∈ B.squares ↔ boundedDiagOf s B.parity = B := by
  simp only [BoundedDiagonal.squares, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun h ↦ ⟨B.parity, h⟩⟩
  have hpar : b = B.parity := by rw [← hb, parity_boundedDiagOf]
  exact hpar ▸ hb

@[grind ←] lemma mem_squares_boundedDiagOf_self {n m : ℕ} (s : PrismSquare n m)
    (b : Bool) : s ∈ (boundedDiagOf s b).squares := by simp

/-- A set of squares on the `n × n × m` square prism is a bounded diagonal if it is the square set
of a connected component of `sameFaceLocalDiagGraph n m`. -/
def IsBoundedDiagonal {n m : ℕ} (D : Set (PrismSquare n m)) : Prop :=
  ∃ B : BoundedDiagonal n m, D = (B.squares : Set (PrismSquare n m))

/-- Unfolding characterization of `IsBoundedDiagonal`. -/
theorem isBoundedDiagonal_def {n m : ℕ} (D : Set (PrismSquare n m)) :
    IsBoundedDiagonal D ↔
      ∃ B : BoundedDiagonal n m, D = (B.squares : Set (PrismSquare n m)) := Iff.rfl

/-- A maximal diagonal `C` is closed if its tagged squares can be ordered into a simple cycle in
`localDiagGraph n m` spanning the entire connected component `C`. -/
def MaximalDiagonal.IsClosed {n m : ℕ} (C : MaximalDiagonal n m) : Prop :=
  ∃ (p : PrismSquare n m × Bool) (w : (localDiagGraph n m).Walk p p),
    w.IsCycle ∧ ∀ q, (localDiagGraph n m).connectedComponentMk q = C ↔ q ∈ w.support

/-- Unfolding characterization of `MaximalDiagonal.IsClosed`. -/
theorem MaximalDiagonal.isClosed_def {n m : ℕ} (C : MaximalDiagonal n m) :
    C.IsClosed ↔
      ∃ (p : PrismSquare n m × Bool) (w : (localDiagGraph n m).Walk p p),
        w.IsCycle ∧ ∀ q, (localDiagGraph n m).connectedComponentMk q = C ↔ q ∈ w.support :=
  Iff.rfl

/-- A maximal diagonal `C` is open if it is not closed. -/
def MaximalDiagonal.IsOpen {n m : ℕ} (C : MaximalDiagonal n m) : Prop := ¬ C.IsClosed

/-- Unfolding characterization of `MaximalDiagonal.IsOpen`. -/
theorem MaximalDiagonal.isOpen_def {n m : ℕ} (C : MaximalDiagonal n m) :
    C.IsOpen ↔ ¬ C.IsClosed := Iff.rfl

@[simp] lemma MaximalDiagonal.isOpen_iff_not_isClosed {n m : ℕ} {C : MaximalDiagonal n m} :
    C.IsOpen ↔ ¬ C.IsClosed := Iff.rfl

/-! ### The Square-Prism Bishop Graph `B^3_{n, n, m}` and Independence Upper Bounds -/

/-- The bishop graph `B^3_{n, n, m}` representing permissible single-move bishop attacks on the
surface of an `n × n × m` square prism: two distinct squares `u` and `v` are adjacent if and only
if they lie on a common maximal diagonal of parity `false` or `true`. -/
def squarePrismBishopGraph (n m : ℕ) : SimpleGraph (PrismSquare n m) where
  Adj u v := u ≠ v ∧ ∃ b : Bool, (localDiagGraph n m).Reachable (u, b) (v, b)
  symm := ⟨fun _ _ ⟨hne, b, hr⟩ ↦ ⟨hne.symm, b, hr.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding characterization of adjacency in `squarePrismBishopGraph n m`. -/
theorem squarePrismBishopGraph_adj_def {n m : ℕ} (u v : PrismSquare n m) :
    (squarePrismBishopGraph n m).Adj u v ↔
      u ≠ v ∧ ∃ b : Bool, (localDiagGraph n m).Reachable (u, b) (v, b) := Iff.rfl

/-- Adjacency in `squarePrismBishopGraph n m` is decidable. -/
instance instDecidableRelSquarePrismBishopGraphAdj (n m : ℕ) :
    DecidableRel (squarePrismBishopGraph n m).Adj := fun u v ↦
  inferInstanceAs
    (Decidable (u ≠ v ∧ ∃ b : Bool, (localDiagGraph n m).Reachable (u, b) (v, b)))

@[simp, grind =] lemma squarePrismBishopGraph_adj_iff_diagOf {n m : ℕ} {u v : PrismSquare n m} :
    (squarePrismBishopGraph n m).Adj u v ↔
      u ≠ v ∧ (diagOf u false = diagOf v false ∨ diagOf u true = diagOf v true) := by
  simp only [squarePrismBishopGraph_adj_def, Bool.exists_bool, diagOf_def,
    SimpleGraph.ConnectedComponent.eq]

/-- The squares of any maximal diagonal form a clique in `squarePrismBishopGraph n m`. -/
theorem isClique_maximalDiagonal_squares {n m : ℕ} (C : MaximalDiagonal n m) :
    (squarePrismBishopGraph n m).IsClique (C.squares : Set (PrismSquare n m)) := by
  intro u hu v hv huv
  simp only [Finset.mem_coe, mem_squares_maximalDiagonal_iff] at hu hv
  rw [squarePrismBishopGraph_adj_iff_diagOf]
  cases hpar : C.parity <;> rw [hpar] at hu hv
  · exact ⟨huv, Or.inl (hu.trans hv.symm)⟩
  · exact ⟨huv, Or.inr (hu.trans hv.symm)⟩

/-- A set of squares `S` is independent in `squarePrismBishopGraph n m` if and only if the two
maximal-diagonal projections `s ↦ diagOf s false` and `s ↦ diagOf s true` are both injective on
`S`. -/
theorem isIndepSet_iff_diagOf_injOn {n m : ℕ} {S : Set (PrismSquare n m)} :
    (squarePrismBishopGraph n m).IsIndepSet S ↔
      Set.InjOn (fun s ↦ diagOf s false) S ∧ Set.InjOn (fun s ↦ diagOf s true) S := by
  simp only [SimpleGraph.isIndepSet_iff, Set.Pairwise, squarePrismBishopGraph_adj_iff_diagOf,
    Set.InjOn]
  refine ⟨fun h ↦ ⟨fun u hu v hv heq ↦ ?_, fun u hu v hv heq ↦ ?_⟩,
    fun ⟨hf, ht⟩ u hu v hv huv ⟨_, hor⟩ ↦ hor.elim (fun e ↦ huv (hf hu hv e))
      (fun e ↦ huv (ht hu hv e))⟩
  · by_contra huv; exact h hu hv huv ⟨huv, Or.inl heq⟩
  · by_contra huv; exact h hu hv huv ⟨huv, Or.inr heq⟩

/-- Every bishop in an independent set `S` covers two distinct maximal diagonals (one of parity
`false` and one of parity `true`) disjoint from those covered by every other bishop in `S`; hence
`2 * S.card ≤ Fintype.card (MaximalDiagonal n m)`. -/
theorem two_mul_card_le_card_maximalDiagonal_of_isIndepSet {n m : ℕ}
    {S : Finset (PrismSquare n m)}
    (hS : (squarePrismBishopGraph n m).IsIndepSet (S : Set (PrismSquare n m))) :
    2 * S.card ≤ Fintype.card (MaximalDiagonal n m) := by
  obtain ⟨hf, ht⟩ := isIndepSet_iff_diagOf_injOn.mp hS
  let P : Finset (PrismSquare n m × Bool) := S ×ˢ (Finset.univ : Finset Bool)
  let φ : PrismSquare n m × Bool → MaximalDiagonal n m := fun p ↦ diagOf p.1 p.2
  have hinj : Set.InjOn φ (P : Set (PrismSquare n m × Bool)) := by
    rintro ⟨u, b₁⟩ hu ⟨v, b₂⟩ hv heq
    simp only [P, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hu hv
    have hb : b₁ = b₂ := by simpa [φ] using congrArg MaximalDiagonal.parity heq
    subst hb
    cases b₁ <;> [exact Prod.ext (hf hu hv heq) rfl; exact Prod.ext (ht hu hv heq) rfl]
  have hcard : (P.image φ).card ≤ Fintype.card (MaximalDiagonal n m) := Finset.card_le_univ _
  rw [Finset.card_image_of_injOn hinj] at hcard
  simpa [P, Nat.mul_comm] using hcard

/-- The bishop independence number of an `n × n × m` square prism is at most half the total number
of maximal diagonals. -/
theorem indepNum_le_half_card_maximalDiagonal (n m : ℕ) :
    (squarePrismBishopGraph n m).indepNum ≤ Fintype.card (MaximalDiagonal n m) / 2 := by
  obtain ⟨S, hS⟩ := (squarePrismBishopGraph n m).exists_isNIndepSet_indepNum
  have h2 := two_mul_card_le_card_maximalDiagonal_of_isIndepSet hS.isIndepSet
  rw [hS.card_eq] at h2; omega

/-- Any independent set of bishops has cardinality at most the number of maximal diagonals of a
fixed parity `b`. -/
theorem card_le_card_maximalDiagonal_parity_of_isIndepSet {n m : ℕ}
    {S : Finset (PrismSquare n m)}
    (hS : (squarePrismBishopGraph n m).IsIndepSet (S : Set (PrismSquare n m))) (b : Bool) :
    S.card ≤ (Finset.univ.filter (fun C : MaximalDiagonal n m ↦ C.parity = b)).card := by
  obtain ⟨hf, ht⟩ := isIndepSet_iff_diagOf_injOn.mp hS
  have hinj : Set.InjOn (fun s ↦ diagOf s b) (S : Set (PrismSquare n m)) := by
    cases b <;> [exact hf; exact ht]
  have hsub :
      S.image (fun s ↦ diagOf s b) ⊆
        Finset.univ.filter (fun C : MaximalDiagonal n m ↦ C.parity = b) := by
    intro C hC; rcases Finset.mem_image.mp hC with ⟨s, _, rfl⟩; simp
  exact (Finset.card_image_of_injOn hinj).symm ▸ Finset.card_le_card hsub

/-- The bishop independence number of an `n × n × m` square prism is bounded above by the number of
maximal diagonals of each parity `b`. -/
theorem indepNum_le_card_maximalDiagonal_parity (n m : ℕ) (b : Bool) :
    (squarePrismBishopGraph n m).indepNum ≤
      (Finset.univ.filter (fun C : MaximalDiagonal n m ↦ C.parity = b)).card := by
  obtain ⟨S, hS⟩ := (squarePrismBishopGraph n m).exists_isNIndepSet_indepNum
  exact hS.card_eq ▸ card_le_card_maximalDiagonal_parity_of_isIndepSet hS.isIndepSet b

/-! ### Concrete Benchmark Checks (`1 × 1 × 1` and `2 × 2 × 2` Cubes) -/

/-- On the `1 × 1 × 1` cube, adjacent faces share full edges (`2` corners) and opposite faces share
`0` corners, so `localDiagGraph 1 1` has no edges. -/
theorem localDiagGraph_one_one_eq_bot : localDiagGraph 1 1 = ⊥ := by
  ext p q; simp only [SimpleGraph.bot_adj, iff_false]; revert p q; decide

/-- On the `1 × 1 × 1` cube, no bishop move exists between distinct faces:
`squarePrismBishopGraph 1 1 = ⊥`. -/
@[simp] theorem squarePrismBishopGraph_one_one_eq_bot : squarePrismBishopGraph 1 1 = ⊥ := by
  ext u v
  simp only [squarePrismBishopGraph_adj_def, localDiagGraph_one_one_eq_bot,
    SimpleGraph.reachable_bot, Prod.mk.injEq, and_true, exists_const, SimpleGraph.bot_adj,
    iff_false, not_and]
  exact fun huv heq ↦ huv heq

/-- On the `1 × 1 × 1` cube, all `6` faces can simultaneously hold mutually non-attacking bishops:
`(squarePrismBishopGraph 1 1).indepNum = 6`. -/
theorem indepNum_squarePrismBishopGraph_one_one :
    (squarePrismBishopGraph 1 1).indepNum = 6 := by
  rw [squarePrismBishopGraph_one_one_eq_bot, ← SimpleGraph.cliqueNum_compl, compl_bot,
    SimpleGraph.cliqueNum_top, Nat.card_eq_fintype_card, card_prismSquare]
  rfl

/-- Concrete intra-face bishop adjacency on the `2 × 2 × 2` cube: `(0, 0)` and `(1, 1)` on the left
square face are diagonally adjacent via corner `(1, 1, 0)`. -/
theorem adj_squarePrismBishopGraph_two_two_leftSq :
    (squarePrismBishopGraph 2 2).Adj (.leftSq 0 0) (.leftSq 1 1) :=
  ⟨by decide, false, SimpleGraph.Adj.reachable (by decide)⟩

/-- Concrete cross-face bishop adjacency on the `2 × 2 × 2` cube: `(1, 0)` on the left square face
is diagonally adjacent across the polyhedral edge `x = 2, z = 0` to `(1, 0)` on rectangular face
`0` via the shared corner `(2, 1, 0)`. -/
theorem adj_squarePrismBishopGraph_two_two_crossFace :
    (squarePrismBishopGraph 2 2).Adj (.leftSq 1 0) (.rect 0 1 0) :=
  ⟨by decide, true, SimpleGraph.Adj.reachable (by decide)⟩

private def twoTwoFalseOrbit : Finset (PrismSquare 2 2) := {.leftSq 0 0, .leftSq 1 1}

private def twoTwoTrueOrbit : Finset (PrismSquare 2 2) :=
  {.leftSq 0 0, .rect 3 1 0, .rect 0 0 1, .rightSq 1 1, .rect 1 1 1, .rect 2 0 0}

private lemma twoTwoFalseOrbit_closed :
    ∀ u ∈ twoTwoFalseOrbit, ∀ v : PrismSquare 2 2,
      (localDiagGraph 2 2).Adj (u, false) (v, false) → v ∈ twoTwoFalseOrbit := by decide

private lemma twoTwoTrueOrbit_closed :
    ∀ u ∈ twoTwoTrueOrbit, ∀ v : PrismSquare 2 2,
      (localDiagGraph 2 2).Adj (u, true) (v, true) → v ∈ twoTwoTrueOrbit := by decide

private lemma mem_orbit_of_reachable {n m : ℕ} {S : Finset (PrismSquare n m)} {b : Bool}
    (hclosed : ∀ u ∈ S, ∀ v : PrismSquare n m,
      (localDiagGraph n m).Adj (u, b) (v, b) → v ∈ S)
    {p q : PrismSquare n m × Bool} (hp : p.1 ∈ S) (hpb : p.2 = b)
    (hr : (localDiagGraph n m).Reachable p q) : q.1 ∈ S := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact hp
  | @cons x y z hadj w ih =>
    have hyb : y.2 = b := hadj.1.symm.trans hpb
    rcases x with ⟨sx, bx⟩; rcases y with ⟨sy, by'⟩
    subst hpb hyb
    exact ih (hclosed sx hp sy hadj) rfl

/-- Concrete non-adjacency check on the `2 × 2 × 2` cube: `(0, 0)` and `(1, 0)` on the left square
face cannot attack one another even via wrap-around bishop paths across other faces. -/
theorem not_adj_squarePrismBishopGraph_two_two_leftSq_adj :
    ¬ (squarePrismBishopGraph 2 2).Adj (.leftSq 0 0) (.leftSq 1 0) := by
  rintro ⟨_, b, hr⟩
  cases b
  · have hmem : PrismSquare.leftSq (n := 2) (m := 2) 1 0 ∈ twoTwoFalseOrbit :=
      mem_orbit_of_reachable twoTwoFalseOrbit_closed (by decide) rfl hr
    revert hmem; decide
  · have hmem : PrismSquare.leftSq (n := 2) (m := 2) 1 0 ∈ twoTwoTrueOrbit :=
      mem_orbit_of_reachable twoTwoTrueOrbit_closed (by decide) rfl hr
    revert hmem; decide

end Papers.arxiv_2006_16014
