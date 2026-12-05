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
public import Papers.arxiv_2006_16014.RayDynamics
public import Papers.arxiv_2006_16014.DiagLabels

/-!
# Maximal-Diagonal Classification and Bishop Independence Upper Bounds

This module establishes the bijection between maximal diagonals (`MaximalDiagonal n m`, connected
components of `localDiagGraph n m`) and canonical diagonal labels (`DiagLabel n m`) on the surface
of an $n \times n \times m$ square prism ($1 \le n$, $1 \le m$), classifies open and closed maximal
diagonals, proves that every closed maximal diagonal visits both $n \times n$ square faces, and
derives both the general diagonal-counting upper bound and the even-case $\mathfrak{P}$-parity
upper bound on the bishop independence number $\beta_0(B^3_{n, n, m})$.

## Main declarations

* `Papers.arxiv_2006_16014.diagId_eq_of_adj`, `Papers.arxiv_2006_16014.diagId_eq_of_reachable`,
  `Papers.arxiv_2006_16014.maximalDiagonalToLabel`: step-invariance and connected-component
  descent of `diagId`.
* `Papers.arxiv_2006_16014.isIndepSet_of_diagId_injOn`,
  `Papers.arxiv_2006_16014.isIndepSet_iff_diagId_injOn`: characterization of independent bishop
  placements via `diagId` injectivity on both parities.
* `Papers.arxiv_2006_16014.reachable_of_diagId_eq`,
  `Papers.arxiv_2006_16014.maximalDiagonalEquivDiagLabel`: fibre connectivity of `diagId` and the
  bijection `MaximalDiagonal n m ≃ DiagLabel n m`.
* `Papers.arxiv_2006_16014.isClosed_iff_isClosedLabel`,
  `Papers.arxiv_2006_16014.card_open_maximalDiagonal`,
  `Papers.arxiv_2006_16014.card_maximalDiagonal`: closed/open classification, the count of `12`
  open maximal diagonals, and the exact total count of maximal diagonals.
* `Papers.arxiv_2006_16014.closed_maximalDiagonal_passes_both_square_faces`: every closed maximal
  diagonal visits both `leftSq` and `rightSq`.
* `Papers.arxiv_2006_16014.indepNum_squarePrismBishopGraph_le`,
  `Papers.arxiv_2006_16014.indepNum_squarePrismBishopGraph_mul_add_le`,
  `Papers.arxiv_2006_16014.indepNum_squarePrismBishopGraph_le_even_even`: general and even-even
  upper bounds on `(squarePrismBishopGraph n m).indepNum` under standard Lean axioms.

## Source correspondence

Formalizes Sections 1, 2, and 4 of `arXiv:2006.16014v1` (`Ind_SqPrism_Pre_Sub.tex`, lines 87--123
and 241--243):
*  (lines 87--93):
  `closed_maximalDiagonal_passes_both_square_faces`.
*  (lines 98--122):
  `maximalDiagonalEquivDiagLabel`, `isClosed_iff_isClosedLabel`, `card_open_maximalDiagonal`,
  `card_maximalDiagonal`, `indepNum_squarePrismBishopGraph_le`,
  `indepNum_squarePrismBishopGraph_mul_add_le`.
*  ($\mathfrak{P}$ vs $\mathfrak{Q}$ even-even upper bound,
  line 241): `indepNum_squarePrismBishopGraph_le_even_even`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2006_16014

/-! ### Step-Invariance and Component Descent of `diagId` -/

private lemma fin4_cases' (c : Fin 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨_ | _ | _ | _ | k, hk⟩ <;>
    [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl));
      exact Or.inr (Or.inr (Or.inr rfl)); omega]

private lemma face_offset_lt {n : ℕ} (f : Fin 4) (u : Fin n) : f.1 * n + u.1 < 4 * n := by
  rcases fin4_cases' f with rfl | rfl | rfl | rfl <;> have := u.2 <;> dsimp <;> omega

private lemma mem_corners_leftSq {n m : ℕ} {x y : Fin n} {v : ℤ × ℤ × ℤ} :
    v ∈ squareCorners (PrismSquare.leftSq (m := m) x y) ↔
      (v.1 = x.1 ∨ v.1 = (x.1 : ℤ) + 1) ∧ (v.2.1 = y.1 ∨ v.2.1 = (y.1 : ℤ) + 1) ∧ v.2.2 = 0 := by
  rw [squareCorners_eq_insert]; rcases v with ⟨vx, vy, vz⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, squareCornerAt_leftSq_zero,
    squareCornerAt_leftSq_one, squareCornerAt_leftSq_two, squareCornerAt_leftSq_three,
    Prod.mk.injEq]; omega

private lemma mem_corners_rightSq {n m : ℕ} {x y : Fin n} {v : ℤ × ℤ × ℤ} :
    v ∈ squareCorners (PrismSquare.rightSq (m := m) x y) ↔
      (v.1 = x.1 ∨ v.1 = (x.1 : ℤ) + 1) ∧ (v.2.1 = y.1 ∨ v.2.1 = (y.1 : ℤ) + 1) ∧
        v.2.2 = (m : ℤ) := by
  rw [squareCorners_eq_insert]; rcases v with ⟨vx, vy, vz⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, squareCornerAt_rightSq_zero,
    squareCornerAt_rightSq_one, squareCornerAt_rightSq_two, squareCornerAt_rightSq_three,
    Prod.mk.injEq]; omega

private lemma mem_corners_rect {n m : ℕ} {f : Fin 4} {u : Fin n} {z : Fin m} {v : ℤ × ℤ × ℤ} :
    v ∈ squareCorners (PrismSquare.rect f u z) ↔
      ((v.1, v.2.1) = perimPoint n (f.1 * n + u.1) ∨
        (v.1, v.2.1) = perimPoint n (f.1 * n + u.1 + 1)) ∧
        (v.2.2 = z.1 ∨ v.2.2 = (z.1 : ℤ) + 1) := by
  rw [squareCorners_eq_insert]; rcases v with ⟨vx, vy, vz⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, squareCornerAt_rect_zero,
    squareCornerAt_rect_one, squareCornerAt_rect_two, squareCornerAt_rect_three, Prod.ext_iff]
  tauto

private lemma decide_odd_int_nat {a : ℤ} {b : ℕ} (h : a % 2 = (b : ℤ) % 2) :
    decide (Odd a) = decide (Odd b) := by simp only [← Int.odd_natCast, Int.odd_iff, h]

private lemma decide_odd_nat_congr {a b : ℕ} (h : a % 2 = b % 2) :
    decide (Odd a) = decide (Odd b) := by simp only [Nat.odd_iff, h]

private lemma false_of_two_shared {n m : ℕ} {s₁ s₂ : PrismSquare n m} {v w₀ w₁ : ℤ × ℤ × ℤ}
    (hv : squareCorners s₁ ∩ squareCorners s₂ = {v}) (hne : w₀ ≠ w₁)
    (h₀ : w₀ ∈ squareCorners s₁ ∧ w₀ ∈ squareCorners s₂)
    (h₁ : w₁ ∈ squareCorners s₁ ∧ w₁ ∈ squareCorners s₂) : False :=
  hne ((Finset.mem_singleton.mp (hv ▸ Finset.mem_inter.mpr h₀)).trans
    (Finset.mem_singleton.mp (hv ▸ Finset.mem_inter.mpr h₁)).symm)

private lemma diagId_eq_of_inter_leftSq {n m : ℕ} {x₁ y₁ x₂ y₂ : Fin n} {v : ℤ × ℤ × ℤ}
    (hv : squareCorners (PrismSquare.leftSq (m := m) x₁ y₁) ∩
      squareCorners (PrismSquare.leftSq (m := m) x₂ y₂) = {v}) :
    diagId (.leftSq (m := m) x₁ y₁, vertexParity v) =
      diagId (.leftSq (m := m) x₂ y₂, vertexParity v) := by
  have hmem := Finset.mem_inter.mp (hv ▸ Finset.mem_singleton_self v)
  rcases v with ⟨vx, vy, vz⟩
  have h₁ := mem_corners_leftSq.mp hmem.1; have h₂ := mem_corners_leftSq.mp hmem.2
  dsimp only at h₁ h₂
  have hx_ne : x₁.1 ≠ x₂.1 := fun hxe ↦ false_of_two_shared hv (w₀ := (x₁.1, vy, 0))
    (w₁ := ((x₁.1 : ℤ) + 1, vy, 0)) (by simp)
    ⟨mem_corners_leftSq.mpr ⟨Or.inl rfl, h₁.2.1, rfl⟩,
      mem_corners_leftSq.mpr ⟨Or.inl (by dsimp; omega), h₂.2.1, rfl⟩⟩
    ⟨mem_corners_leftSq.mpr ⟨Or.inr rfl, h₁.2.1, rfl⟩,
      mem_corners_leftSq.mpr ⟨Or.inr (by dsimp; omega), h₂.2.1, rfl⟩⟩
  have hy_ne : y₁.1 ≠ y₂.1 := fun hye ↦ false_of_two_shared hv (w₀ := (vx, y₁.1, 0))
    (w₁ := (vx, (y₁.1 : ℤ) + 1, 0)) (by simp)
    ⟨mem_corners_leftSq.mpr ⟨h₁.1, Or.inl rfl, rfl⟩,
      mem_corners_leftSq.mpr ⟨h₂.1, Or.inl (by dsimp; omega), rfl⟩⟩
    ⟨mem_corners_leftSq.mpr ⟨h₁.1, Or.inr rfl, rfl⟩,
      mem_corners_leftSq.mpr ⟨h₂.1, Or.inr (by dsimp; omega), rfl⟩⟩
  rcases (by omega : x₂.1 = x₁.1 + 1 ∨ x₁.1 = x₂.1 + 1) with hx | hx <;>
    rcases (by omega : y₂.1 = y₁.1 + 1 ∨ y₁.1 = y₂.1 + 1) with hy | hy
  · rw [vertexParity_mk, show decide (Odd (vx + vy + vz)) = decide (Odd (x₁.1 + y₁.1)) from
        decide_odd_int_nat (by omega),
      show x₂ = ⟨x₁.1 + 1, hx ▸ x₂.2⟩ from Fin.ext hx,
      show y₂ = ⟨y₁.1 + 1, hy ▸ y₂.2⟩ from Fin.ext hy]
    exact diagId_leftSq_pos_step (hx ▸ x₂.2) (hy ▸ y₂.2)
  · rw [vertexParity_mk, show decide (Odd (vx + vy + vz)) = decide (Odd (x₁.1 + y₂.1)) from
        decide_odd_int_nat (by omega),
      show x₂ = ⟨x₁.1 + 1, hx ▸ x₂.2⟩ from Fin.ext hx,
      show y₁ = ⟨y₂.1 + 1, hy ▸ y₁.2⟩ from Fin.ext hy]
    exact diagId_leftSq_neg_step (hx ▸ x₂.2) (hy ▸ y₁.2)
  · rw [vertexParity_mk, show decide (Odd (vx + vy + vz)) = decide (Odd (x₂.1 + y₁.1)) from
        decide_odd_int_nat (by omega),
      show x₁ = ⟨x₂.1 + 1, hx ▸ x₁.2⟩ from Fin.ext hx,
      show y₂ = ⟨y₁.1 + 1, hy ▸ y₂.2⟩ from Fin.ext hy]
    exact (diagId_leftSq_neg_step (hx ▸ x₁.2) (hy ▸ y₂.2)).symm
  · rw [vertexParity_mk, show decide (Odd (vx + vy + vz)) = decide (Odd (x₂.1 + y₂.1)) from
        decide_odd_int_nat (by omega),
      show x₁ = ⟨x₂.1 + 1, hx ▸ x₁.2⟩ from Fin.ext hx,
      show y₁ = ⟨y₂.1 + 1, hy ▸ y₁.2⟩ from Fin.ext hy]
    exact (diagId_leftSq_pos_step (hx ▸ x₁.2) (hy ▸ y₁.2)).symm

private lemma diagId_eq_of_inter_rightSq {n m : ℕ} {x₁ y₁ x₂ y₂ : Fin n} {v : ℤ × ℤ × ℤ}
    (hv : squareCorners (PrismSquare.rightSq (m := m) x₁ y₁) ∩
      squareCorners (PrismSquare.rightSq (m := m) x₂ y₂) = {v}) :
    diagId (.rightSq (m := m) x₁ y₁, vertexParity v) =
      diagId (.rightSq (m := m) x₂ y₂, vertexParity v) := by
  have hmem := Finset.mem_inter.mp (hv ▸ Finset.mem_singleton_self v)
  rcases v with ⟨vx, vy, vz⟩
  have h₁ := mem_corners_rightSq.mp hmem.1; have h₂ := mem_corners_rightSq.mp hmem.2
  dsimp only at h₁ h₂
  have hx_ne : x₁.1 ≠ x₂.1 := fun hxe ↦ false_of_two_shared hv (w₀ := (x₁.1, vy, m))
    (w₁ := ((x₁.1 : ℤ) + 1, vy, m)) (by simp)
    ⟨mem_corners_rightSq.mpr ⟨Or.inl rfl, h₁.2.1, rfl⟩,
      mem_corners_rightSq.mpr ⟨Or.inl (by dsimp; omega), h₂.2.1, rfl⟩⟩
    ⟨mem_corners_rightSq.mpr ⟨Or.inr rfl, h₁.2.1, rfl⟩,
      mem_corners_rightSq.mpr ⟨Or.inr (by dsimp; omega), h₂.2.1, rfl⟩⟩
  have hy_ne : y₁.1 ≠ y₂.1 := fun hye ↦ false_of_two_shared hv (w₀ := (vx, y₁.1, m))
    (w₁ := (vx, (y₁.1 : ℤ) + 1, m)) (by simp)
    ⟨mem_corners_rightSq.mpr ⟨h₁.1, Or.inl rfl, rfl⟩,
      mem_corners_rightSq.mpr ⟨h₂.1, Or.inl (by dsimp; omega), rfl⟩⟩
    ⟨mem_corners_rightSq.mpr ⟨h₁.1, Or.inr rfl, rfl⟩,
      mem_corners_rightSq.mpr ⟨h₂.1, Or.inr (by dsimp; omega), rfl⟩⟩
  rcases (by omega : x₂.1 = x₁.1 + 1 ∨ x₁.1 = x₂.1 + 1) with hx | hx <;>
    rcases (by omega : y₂.1 = y₁.1 + 1 ∨ y₁.1 = y₂.1 + 1) with hy | hy
  · rw [vertexParity_mk, show decide (Odd (vx + vy + vz)) = decide (Odd (x₁.1 + y₁.1 + m)) from
        decide_odd_int_nat (by omega),
      show x₂ = ⟨x₁.1 + 1, hx ▸ x₂.2⟩ from Fin.ext hx,
      show y₂ = ⟨y₁.1 + 1, hy ▸ y₂.2⟩ from Fin.ext hy]
    exact diagId_rightSq_pos_step (hx ▸ x₂.2) (hy ▸ y₂.2)
  · rw [vertexParity_mk, show decide (Odd (vx + vy + vz)) = decide (Odd (x₁.1 + y₂.1 + m)) from
        decide_odd_int_nat (by omega),
      show x₂ = ⟨x₁.1 + 1, hx ▸ x₂.2⟩ from Fin.ext hx,
      show y₁ = ⟨y₂.1 + 1, hy ▸ y₁.2⟩ from Fin.ext hy]
    exact diagId_rightSq_neg_step (hx ▸ x₂.2) (hy ▸ y₁.2)
  · rw [vertexParity_mk, show decide (Odd (vx + vy + vz)) = decide (Odd (x₂.1 + y₁.1 + m)) from
        decide_odd_int_nat (by omega),
      show x₁ = ⟨x₂.1 + 1, hx ▸ x₁.2⟩ from Fin.ext hx,
      show y₂ = ⟨y₁.1 + 1, hy ▸ y₂.2⟩ from Fin.ext hy]
    exact (diagId_rightSq_neg_step (hx ▸ x₁.2) (hy ▸ y₂.2)).symm
  · rw [vertexParity_mk, show decide (Odd (vx + vy + vz)) = decide (Odd (x₂.1 + y₂.1 + m)) from
        decide_odd_int_nat (by omega),
      show x₁ = ⟨x₂.1 + 1, hx ▸ x₁.2⟩ from Fin.ext hx,
      show y₁ = ⟨y₂.1 + 1, hy ▸ y₁.2⟩ from Fin.ext hy]
    exact (diagId_rightSq_pos_step (hx ▸ x₁.2) (hy ▸ y₁.2)).symm

private def SqRectEdgeCase {n : ℕ} (f : Fin 4) (x y u : Fin n) (j : ℕ) : Prop :=
  (u.1 = j ∧
      ((f = 0 ∧ x.1 = n - 1 ∧ y.1 = j - 1) ∨ (f = 1 ∧ x.1 = n - j ∧ y.1 = n - 1) ∨
        (f = 2 ∧ x.1 = 0 ∧ y.1 = n - j) ∨ (f = 3 ∧ x.1 = j - 1 ∧ y.1 = 0))) ∨
    (u.1 = j - 1 ∧
      ((f = 0 ∧ x.1 = n - 1 ∧ y.1 = j) ∨ (f = 1 ∧ x.1 = n - 1 - j ∧ y.1 = n - 1) ∨
        (f = 2 ∧ x.1 = 0 ∧ y.1 = n - 1 - j) ∨ (f = 3 ∧ x.1 = j ∧ y.1 = 0)))

private lemma sq_rect_edge_classify {n : ℕ} (x y : Fin n) (f : Fin 4) (u : Fin n) (vx vy : ℤ)
    (hxy : (vx = x.1 ∨ vx = (x.1 : ℤ) + 1) ∧ (vy = y.1 ∨ vy = (y.1 : ℤ) + 1))
    (hp : (vx, vy) = perimPoint n (f.1 * n + u.1) ∨ (vx, vy) = perimPoint n (f.1 * n + u.1 + 1))
    (hnc : ¬ ((vx = 0 ∨ vx = n) ∧ (vy = 0 ∨ vy = n)))
    (hno2 : ¬ (let p₀ := perimPoint n (f.1 * n + u.1); let p₁ := perimPoint n (f.1 * n + u.1 + 1)
      ((p₀.1 = x.1 ∨ p₀.1 = (x.1 : ℤ) + 1) ∧ (p₀.2 = y.1 ∨ p₀.2 = (y.1 : ℤ) + 1)) ∧
        ((p₁.1 = x.1 ∨ p₁.1 = (x.1 : ℤ) + 1) ∧ (p₁.2 = y.1 ∨ p₁.2 = (y.1 : ℤ) + 1)))) :
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ (vx, vy) = perimPoint n (f.1 * n + j) ∧
      SqRectEdgeCase f x y u j := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt x.pos
  have hx_lt := x.2; have hy_lt := y.2; have hu_lt := u.2
  obtain ⟨j, hj_eq, hj_rel⟩ :
      ∃ j : ℕ, (vx, vy) = perimPoint n (f.1 * n + j) ∧ (j = u.1 ∨ j = u.1 + 1) := by
    rcases hp with h₀ | h₁
    · exact ⟨u.1, h₀, Or.inl rfl⟩
    · exact ⟨u.1 + 1, by rwa [← Nat.add_assoc], Or.inr rfl⟩
  have hj_bounds : 1 ≤ j ∧ j < n := by
    have hmod_ne : (f.1 * n + j) % n ≠ 0 := fun hmod ↦ hnc (by
      have hc := (perimPoint_corner_iff hn (f.1 * n + j)).mpr hmod
      rwa [← congrArg Prod.fst hj_eq, ← congrArg Prod.snd hj_eq] at hc)
    rw [Nat.add_comm, Nat.add_mul_mod_self_right] at hmod_ne
    rcases hj_rel with rfl | rfl
    · rw [Nat.mod_eq_of_lt hu_lt] at hmod_ne; omega
    · rcases eq_or_lt_of_le (by omega : u.1 + 1 ≤ n) with heq | hlt
      · rw [heq, Nat.mod_self] at hmod_ne; exact False.elim (hmod_ne rfl)
      · omega
  refine ⟨j, hj_bounds.1, hj_bounds.2, hj_eq, ?_⟩
  dsimp only [SqRectEdgeCase]
  rcases fin4_cases' f with rfl | rfl | rfl | rfl
  · simp only [Fin.val_zero, zero_mul, zero_add] at hj_eq hno2
    rw [perimPoint_side_zero hn (by omega)] at hj_eq
    rw [perimPoint_side_zero hn (by omega : u.1 ≤ n),
      perimPoint_side_zero hn (by omega : u.1 + 1 ≤ n)] at hno2
    rcases Prod.mk.inj hj_eq with ⟨rfl, rfl⟩; dsimp only at hno2
    rcases hj_rel with rfl | rfl
    · exact Or.inl ⟨rfl, Or.inl ⟨rfl, by omega, by omega⟩⟩
    · exact Or.inr ⟨by omega, Or.inl ⟨rfl, by omega, by omega⟩⟩
  · simp only [Fin.val_one, one_mul] at hj_eq hno2
    rw [perimPoint_side_one hn (by omega)] at hj_eq
    rw [perimPoint_side_one hn (by omega : u.1 ≤ n), show n + u.1 + 1 = n + (u.1 + 1) by omega,
      perimPoint_side_one hn (by omega : u.1 + 1 ≤ n)] at hno2
    rcases Prod.mk.inj hj_eq with ⟨rfl, rfl⟩; dsimp only at hno2
    rcases hj_rel with rfl | rfl
    · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)⟩
    · exact Or.inr ⟨by omega, Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)⟩
  · simp only [show (2 : Fin 4).1 = 2 from rfl] at hj_eq hno2
    rw [perimPoint_side_two hn (by omega)] at hj_eq
    rw [perimPoint_side_two hn (by omega : u.1 ≤ n), show 2 * n + u.1 + 1 = 2 * n + (u.1 + 1) by
      omega, perimPoint_side_two hn (by omega : u.1 + 1 ≤ n)] at hno2
    rcases Prod.mk.inj hj_eq with ⟨rfl, rfl⟩; dsimp only at hno2
    rcases hj_rel with rfl | rfl
    · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))⟩
    · exact Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))⟩
  · simp only [show (3 : Fin 4).1 = 3 from rfl] at hj_eq hno2
    rw [perimPoint_side_three hn (by omega)] at hj_eq
    rw [perimPoint_side_three hn (by omega : u.1 ≤ n), show 3 * n + u.1 + 1 = 3 * n + (u.1 + 1) by
      omega, perimPoint_side_three hn (by omega : u.1 + 1 ≤ n)] at hno2
    rcases Prod.mk.inj hj_eq with ⟨rfl, rfl⟩; dsimp only at hno2
    rcases hj_rel with rfl | rfl
    · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))⟩
    · exact Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))⟩

private lemma diagId_eq_of_inter_leftSq_rect {n m : ℕ} (hm : 1 ≤ m) {x y : Fin n}
    {f : Fin 4} {u : Fin n} {z : Fin m} {v : ℤ × ℤ × ℤ}
    (hv : squareCorners (PrismSquare.leftSq (m := m) x y) ∩
      squareCorners (PrismSquare.rect f u z) = {v}) :
    diagId (.leftSq (m := m) x y, vertexParity v) = diagId (.rect f u z, vertexParity v) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt x.pos
  have hmem := Finset.mem_inter.mp (hv ▸ Finset.mem_singleton_self v)
  rcases v with ⟨vx, vy, vz⟩
  have h₁ := mem_corners_leftSq.mp hmem.1; have h₂ := mem_corners_rect.mp hmem.2
  dsimp only at h₁ h₂
  have hvz : vz = 0 := h₁.2.2; subst hvz
  have hz0 : z = ⟨0, hm⟩ := by apply Fin.ext; dsimp; omega
  subst hz0
  have hnc : ¬ ((vx = 0 ∨ vx = n) ∧ (vy = 0 ∨ vy = n)) := fun hc ↦
    not_adj_across_isCuboidCorner ⟨hc.1, hc.2, Or.inl rfl⟩ hv
  obtain ⟨j, hj₁, hj₂, hj_eq, hcases⟩ := sq_rect_edge_classify x y f u vx vy
    ⟨h₁.1, h₁.2.1⟩ h₂.1 hnc (fun ⟨hp₀, hp₁⟩ ↦ by
      have hne := perimPoint_ne_succ hn (f.1 * n + u.1)
      exact false_of_two_shared hv
        (w₀ := ((perimPoint n (f.1 * n + u.1)).1, (perimPoint n (f.1 * n + u.1)).2, 0))
        (w₁ := ((perimPoint n (f.1 * n + u.1 + 1)).1, (perimPoint n (f.1 * n + u.1 + 1)).2, 0))
        (fun h ↦ by
          simp only [Prod.mk.injEq] at h
          exact hne (Prod.ext h.1 h.2.1))
        ⟨mem_corners_leftSq.mpr ⟨hp₀.1, hp₀.2, rfl⟩, mem_corners_rect.mpr ⟨Or.inl rfl, Or.inl rfl⟩⟩
        ⟨mem_corners_leftSq.mpr ⟨hp₁.1, hp₁.2, rfl⟩,
          mem_corners_rect.mpr ⟨Or.inr rfl, Or.inl rfl⟩⟩)
  have hpar : vertexParity (vx, vy, 0) = decide (Odd (n + (f.1 * n + j))) := by
    have hvx := congrArg Prod.fst hj_eq; have hvy := congrArg Prod.snd hj_eq
    dsimp only at hvx hvy; rw [hvx, hvy]
    simpa only [Nat.cast_zero, Nat.add_zero] using vertexParity_perimPoint hn (f.1 * n + j) 0
  have hedges := diagId_leftSq_rect_edges (n := n) hm hj₁ hj₂
  rw [hpar]
  rcases hcases with ⟨hu, ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩⟩ |
      ⟨hu, ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩⟩
  · rw [show x = ⟨n - 1, by omega⟩ from Fin.ext hx, show y = ⟨j - 1, by omega⟩ from Fin.ext hy,
      show u = ⟨j, hj₂⟩ from Fin.ext hu]; simpa using hedges.1
  · rw [show x = ⟨n - j, by omega⟩ from Fin.ext hx, show y = ⟨n - 1, by omega⟩ from Fin.ext hy,
      show u = ⟨j, hj₂⟩ from Fin.ext hu]; simpa using hedges.2.2.1
  · rw [show x = ⟨0, by omega⟩ from Fin.ext hx, show y = ⟨n - j, by omega⟩ from Fin.ext hy,
      show u = ⟨j, hj₂⟩ from Fin.ext hu]; simpa using hedges.2.2.2.2.1
  · rw [show x = ⟨j - 1, by omega⟩ from Fin.ext hx, show y = ⟨0, by omega⟩ from Fin.ext hy,
      show u = ⟨j, hj₂⟩ from Fin.ext hu]; simpa using hedges.2.2.2.2.2.2.1
  · rw [show x = ⟨n - 1, by omega⟩ from Fin.ext hx, show y = ⟨j, hj₂⟩ from Fin.ext hy,
      show u = ⟨j - 1, by omega⟩ from Fin.ext hu]; simpa using hedges.2.1
  · rw [show x = ⟨n - 1 - j, by omega⟩ from Fin.ext hx,
      show y = ⟨n - 1, by omega⟩ from Fin.ext hy,
      show u = ⟨j - 1, by omega⟩ from Fin.ext hu]; simpa using hedges.2.2.2.1
  · rw [show x = ⟨0, by omega⟩ from Fin.ext hx, show y = ⟨n - 1 - j, by omega⟩ from Fin.ext hy,
      show u = ⟨j - 1, by omega⟩ from Fin.ext hu]; simpa using hedges.2.2.2.2.2.1
  · rw [show x = ⟨j, hj₂⟩ from Fin.ext hx, show y = ⟨0, by omega⟩ from Fin.ext hy,
      show u = ⟨j - 1, by omega⟩ from Fin.ext hu]; simpa using hedges.2.2.2.2.2.2.2

private lemma diagId_eq_of_inter_rightSq_rect {n m : ℕ} (hm : 1 ≤ m) {x y : Fin n}
    {f : Fin 4} {u : Fin n} {z : Fin m} {v : ℤ × ℤ × ℤ}
    (hv : squareCorners (PrismSquare.rightSq (m := m) x y) ∩
      squareCorners (PrismSquare.rect f u z) = {v}) :
    diagId (.rightSq (m := m) x y, vertexParity v) = diagId (.rect f u z, vertexParity v) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt x.pos
  have hmem := Finset.mem_inter.mp (hv ▸ Finset.mem_singleton_self v)
  rcases v with ⟨vx, vy, vz⟩
  have h₁ := mem_corners_rightSq.mp hmem.1; have h₂ := mem_corners_rect.mp hmem.2
  dsimp only at h₁ h₂
  have hvz : vz = (m : ℤ) := h₁.2.2; subst hvz
  have hz_lt := z.2
  have hzm : z = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by apply Fin.ext; dsimp; omega
  subst hzm
  have hz_rhs : (m : ℤ) = ((m - 1 : ℕ) : ℤ) + 1 := by omega
  have hnc : ¬ ((vx = 0 ∨ vx = n) ∧ (vy = 0 ∨ vy = n)) := fun hc ↦
    not_adj_across_isCuboidCorner ⟨hc.1, hc.2, Or.inr rfl⟩ hv
  obtain ⟨j, hj₁, hj₂, hj_eq, hcases⟩ := sq_rect_edge_classify x y f u vx vy
    ⟨h₁.1, h₁.2.1⟩ h₂.1 hnc (fun ⟨hp₀, hp₁⟩ ↦ by
      have hne := perimPoint_ne_succ hn (f.1 * n + u.1)
      exact false_of_two_shared hv
        (w₀ := ((perimPoint n (f.1 * n + u.1)).1, (perimPoint n (f.1 * n + u.1)).2, m))
        (w₁ := ((perimPoint n (f.1 * n + u.1 + 1)).1, (perimPoint n (f.1 * n + u.1 + 1)).2, m))
        (fun h ↦ by
          simp only [Prod.mk.injEq] at h
          exact hne (Prod.ext h.1 h.2.1))
        ⟨mem_corners_rightSq.mpr ⟨hp₀.1, hp₀.2, rfl⟩,
          mem_corners_rect.mpr ⟨Or.inl rfl, Or.inr hz_rhs⟩⟩
        ⟨mem_corners_rightSq.mpr ⟨hp₁.1, hp₁.2, rfl⟩,
          mem_corners_rect.mpr ⟨Or.inr rfl, Or.inr hz_rhs⟩⟩)
  have hpar : vertexParity (vx, vy, m) = decide (Odd (n + (f.1 * n + j) + m)) := by
    have hvx := congrArg Prod.fst hj_eq; have hvy := congrArg Prod.snd hj_eq
    dsimp only at hvx hvy; rw [hvx, hvy]
    exact vertexParity_perimPoint hn (f.1 * n + j) m
  have hedges := diagId_rightSq_rect_edges (n := n) hm hj₁ hj₂
  rw [hpar]
  rcases hcases with ⟨hu, ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩⟩ |
      ⟨hu, ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩⟩
  · rw [show x = ⟨n - 1, by omega⟩ from Fin.ext hx, show y = ⟨j - 1, by omega⟩ from Fin.ext hy,
      show u = ⟨j, hj₂⟩ from Fin.ext hu]; simpa using hedges.1
  · rw [show x = ⟨n - j, by omega⟩ from Fin.ext hx, show y = ⟨n - 1, by omega⟩ from Fin.ext hy,
      show u = ⟨j, hj₂⟩ from Fin.ext hu]; simpa using hedges.2.2.1
  · rw [show x = ⟨0, by omega⟩ from Fin.ext hx, show y = ⟨n - j, by omega⟩ from Fin.ext hy,
      show u = ⟨j, hj₂⟩ from Fin.ext hu]; simpa using hedges.2.2.2.2.1
  · rw [show x = ⟨j - 1, by omega⟩ from Fin.ext hx, show y = ⟨0, by omega⟩ from Fin.ext hy,
      show u = ⟨j, hj₂⟩ from Fin.ext hu]; simpa using hedges.2.2.2.2.2.2.1
  · rw [show x = ⟨n - 1, by omega⟩ from Fin.ext hx, show y = ⟨j, hj₂⟩ from Fin.ext hy,
      show u = ⟨j - 1, by omega⟩ from Fin.ext hu]; simpa using hedges.2.1
  · rw [show x = ⟨n - 1 - j, by omega⟩ from Fin.ext hx,
      show y = ⟨n - 1, by omega⟩ from Fin.ext hy,
      show u = ⟨j - 1, by omega⟩ from Fin.ext hu]; simpa using hedges.2.2.2.1
  · rw [show x = ⟨0, by omega⟩ from Fin.ext hx, show y = ⟨n - 1 - j, by omega⟩ from Fin.ext hy,
      show u = ⟨j - 1, by omega⟩ from Fin.ext hu]; simpa using hedges.2.2.2.2.2.1
  · rw [show x = ⟨j, hj₂⟩ from Fin.ext hx, show y = ⟨0, by omega⟩ from Fin.ext hy,
      show u = ⟨j - 1, by omega⟩ from Fin.ext hu]; simpa using hedges.2.2.2.2.2.2.2

private lemma diagId_eq_of_inter_rect_up {n m : ℕ} {f₁ f₂ : Fin 4} {u₁ u₂ : Fin n}
    {z₁ z₂ : Fin m} {v : ℤ × ℤ × ℤ} (hz : z₂.1 = z₁.1 + 1)
    (hv : squareCorners (PrismSquare.rect f₁ u₁ z₁) ∩
      squareCorners (PrismSquare.rect f₂ u₂ z₂) = {v}) :
    diagId (.rect f₁ u₁ z₁, vertexParity v) = diagId (.rect f₂ u₂ z₂, vertexParity v) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt u₁.pos
  have hmem := Finset.mem_inter.mp (hv ▸ Finset.mem_singleton_self v)
  rcases v with ⟨vx, vy, vz⟩
  have h₁ := mem_corners_rect.mp hmem.1; have h₂ := mem_corners_rect.mp hmem.2
  dsimp only at h₁ h₂
  have hvz : vz = ((z₁.1 + 1 : ℕ) : ℤ) := by push_cast; omega
  let t₁ := f₁.1 * n + u₁.1; let t₂ := f₂.1 * n + u₂.1
  have ht₁ : t₁ < 4 * n := face_offset_lt f₁ u₁
  have ht₂ : t₂ < 4 * n := face_offset_lt f₂ u₂
  have ht_ne : t₁ ≠ t₂ := fun hte ↦ by
    have hne := perimPoint_ne_succ hn t₁
    exact false_of_two_shared hv
      (w₀ := ((perimPoint n t₁).1, (perimPoint n t₁).2, vz))
      (w₁ := ((perimPoint n (t₁ + 1)).1, (perimPoint n (t₁ + 1)).2, vz))
      (fun h ↦ by
        simp only [Prod.mk.injEq] at h
        exact hne (Prod.ext h.1 h.2.1))
      ⟨mem_corners_rect.mpr ⟨Or.inl rfl, h₁.2⟩,
        mem_corners_rect.mpr ⟨Or.inl (congrArg (perimPoint n) hte), h₂.2⟩⟩
      ⟨mem_corners_rect.mpr ⟨Or.inr rfl, h₁.2⟩,
        mem_corners_rect.mpr ⟨Or.inr (congrArg (fun t ↦ perimPoint n (t + 1)) hte), h₂.2⟩⟩
  have hsucc_mod : ∀ {a : ℕ}, a < 4 * n →
      (a + 1) % (4 * n) = if a + 1 = 4 * n then 0 else a + 1 := fun {a} ha ↦ by
    split_ifs with heq <;> [rw [heq, Nat.mod_self]; exact Nat.mod_eq_of_lt (by omega)]
  have hf_div : ∀ (f : Fin 4) (u : Fin n),
      (f.1 * n + u.1) / n = f.1 ∧ (f.1 * n + u.1) % n = u.1 := fun f u ↦
    ⟨by rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt u.2, Nat.add_zero],
      by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]⟩
  rcases h₁.1 with hp₁ | hp₁ <;> rcases h₂.1 with hp₂ | hp₂
  · exfalso
    have hm_eq := (perimPoint_eq_iff hn).mp (hp₁.symm.trans hp₂)
    rw [Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] at hm_eq
    exact ht_ne hm_eq
  · have hm_eq := (perimPoint_eq_iff hn).mp (hp₁.symm.trans hp₂)
    have ht₁_eq : t₁ = (t₂ + 1) % (4 * n) := by rwa [Nat.mod_eq_of_lt ht₁] at hm_eq
    have hpar : vertexParity (vx, vy, vz) = decide (Odd (n + t₂ + z₁.1)) := by
      have hvx := congrArg Prod.fst hp₂; have hvy := congrArg Prod.snd hp₂
      dsimp only at hvx hvy; rw [hvx, hvy, hvz, vertexParity_perimPoint hn (t₂ + 1) (z₁.1 + 1)]
      exact decide_odd_nat_congr (by omega)
    have hstep := diagId_rect_neg_step (n := n) (m := m) (t := t₂) (z := z₁.1) ht₂ (hz ▸ z₂.2)
    have hs₁ : PrismSquare.rect f₁ u₁ z₁ =
        .rect ⟨((t₂ + 1) % (4 * n)) / n, (Nat.div_lt_iff_lt_mul hn).2
          (Nat.mod_lt _ (by omega))⟩ ⟨((t₂ + 1) % (4 * n)) % n, Nat.mod_lt _ hn⟩ z₁ := by
      simp only [PrismSquare.rect.injEq, Fin.ext_iff, and_true]
      exact ⟨(hf_div f₁ u₁).1.symm.trans (congrArg (· / n) ht₁_eq),
        (hf_div f₁ u₁).2.symm.trans (congrArg (· % n) ht₁_eq)⟩
    have hs₂ : PrismSquare.rect f₂ u₂ z₂ =
        .rect ⟨t₂ / n, (Nat.div_lt_iff_lt_mul hn).2 ht₂⟩ ⟨t₂ % n, Nat.mod_lt _ hn⟩
          ⟨z₁.1 + 1, hz ▸ z₂.2⟩ := by
      simp only [PrismSquare.rect.injEq, Fin.ext_iff]
      exact ⟨(hf_div f₂ u₂).1.symm, (hf_div f₂ u₂).2.symm, hz⟩
    rw [hpar, hs₁, hs₂]; exact hstep.symm
  · have hm_eq := (perimPoint_eq_iff hn).mp (hp₁.symm.trans hp₂)
    have ht₂_eq : t₂ = (t₁ + 1) % (4 * n) := by
      rw [Nat.mod_eq_of_lt ht₂] at hm_eq; exact hm_eq.symm
    have hpar : vertexParity (vx, vy, vz) = decide (Odd (n + t₁ + z₁.1)) := by
      have hvx := congrArg Prod.fst hp₁; have hvy := congrArg Prod.snd hp₁
      dsimp only at hvx hvy; rw [hvx, hvy, hvz, vertexParity_perimPoint hn (t₁ + 1) (z₁.1 + 1)]
      exact decide_odd_nat_congr (by omega)
    have hstep := diagId_rect_pos_step (n := n) (m := m) (t := t₁) (z := z₁.1) ht₁ (hz ▸ z₂.2)
    have hs₁ : PrismSquare.rect f₁ u₁ z₁ =
        .rect ⟨t₁ / n, (Nat.div_lt_iff_lt_mul hn).2 ht₁⟩ ⟨t₁ % n, Nat.mod_lt _ hn⟩ z₁ := by
      simp only [PrismSquare.rect.injEq, Fin.ext_iff, and_true]
      exact ⟨(hf_div f₁ u₁).1.symm, (hf_div f₁ u₁).2.symm⟩
    have hs₂ : PrismSquare.rect f₂ u₂ z₂ =
        .rect ⟨((t₁ + 1) % (4 * n)) / n, (Nat.div_lt_iff_lt_mul hn).2
          (Nat.mod_lt _ (by omega))⟩ ⟨((t₁ + 1) % (4 * n)) % n, Nat.mod_lt _ hn⟩
          ⟨z₁.1 + 1, hz ▸ z₂.2⟩ := by
      simp only [PrismSquare.rect.injEq, Fin.ext_iff]
      exact ⟨(hf_div f₂ u₂).1.symm.trans (congrArg (· / n) ht₂_eq),
        (hf_div f₂ u₂).2.symm.trans (congrArg (· % n) ht₂_eq), hz⟩
    rw [hpar, hs₁, hs₂]; exact hstep
  · exfalso
    have hm_eq := (perimPoint_eq_iff hn).mp (hp₁.symm.trans hp₂)
    rw [hsucc_mod ht₁, hsucc_mod ht₂] at hm_eq
    split_ifs at hm_eq <;> exact ht_ne (by omega)

/-- Every diagonal step in `localDiagGraph n m` (`1 ≤ m`) preserves the canonical diagonal label
`diagId`. -/
theorem diagId_eq_of_adj {n m : ℕ} (hm : 1 ≤ m) {p q : PrismSquare n m × Bool}
    (h : (localDiagGraph n m).Adj p q) : diagId p = diagId q := by
  rcases p with ⟨s₁, b₁⟩; rcases q with ⟨s₂, b₂⟩
  obtain ⟨hb, v, hv, hpar⟩ := (localDiagGraph_adj_def _ _).mp h
  dsimp only at hb hv hpar; subst hb; subst hpar
  cases s₁ with
  | leftSq x₁ y₁ =>
    cases s₂ with
    | leftSq x₂ y₂ => exact diagId_eq_of_inter_leftSq hv
    | rightSq x₂ y₂ =>
      exfalso; have hmem := Finset.mem_inter.mp (hv ▸ Finset.mem_singleton_self v)
      have := (mem_corners_leftSq.mp hmem.1).2.2; have := (mem_corners_rightSq.mp hmem.2).2.2
      omega
    | rect f₂ u₂ z₂ => exact diagId_eq_of_inter_leftSq_rect hm hv
  | rightSq x₁ y₁ =>
    cases s₂ with
    | leftSq x₂ y₂ =>
      exfalso; have hmem := Finset.mem_inter.mp (hv ▸ Finset.mem_singleton_self v)
      have := (mem_corners_rightSq.mp hmem.1).2.2; have := (mem_corners_leftSq.mp hmem.2).2.2
      omega
    | rightSq x₂ y₂ => exact diagId_eq_of_inter_rightSq hv
    | rect f₂ u₂ z₂ => exact diagId_eq_of_inter_rightSq_rect hm hv
  | rect f₁ u₁ z₁ =>
    cases s₂ with
    | leftSq _ _ => rw [Finset.inter_comm] at hv; exact (diagId_eq_of_inter_leftSq_rect hm hv).symm
    | rightSq _ _ =>
      rw [Finset.inter_comm] at hv; exact (diagId_eq_of_inter_rightSq_rect hm hv).symm
    | rect f₂ u₂ z₂ =>
      have hmem := Finset.mem_inter.mp (hv ▸ Finset.mem_singleton_self v)
      have h₁ := mem_corners_rect.mp hmem.1; have h₂ := mem_corners_rect.mp hmem.2
      have hz_ne : z₁.1 ≠ z₂.1 := fun hze ↦ false_of_two_shared hv
        (w₀ := (v.1, v.2.1, z₁.1)) (w₁ := (v.1, v.2.1, (z₁.1 : ℤ) + 1)) (by simp)
        ⟨mem_corners_rect.mpr ⟨h₁.1, Or.inl rfl⟩,
          mem_corners_rect.mpr ⟨h₂.1, Or.inl (by dsimp; omega)⟩⟩
        ⟨mem_corners_rect.mpr ⟨h₁.1, Or.inr rfl⟩,
          mem_corners_rect.mpr ⟨h₂.1, Or.inr (by dsimp; omega)⟩⟩
      have h₁z := h₁.2; have h₂z := h₂.2
      rcases (by omega : z₂.1 = z₁.1 + 1 ∨ z₁.1 = z₂.1 + 1) with hz | hz
      · exact diagId_eq_of_inter_rect_up hz hv
      · rw [Finset.inter_comm] at hv; exact (diagId_eq_of_inter_rect_up hz hv).symm

/-- Reachability in `localDiagGraph n m` (`1 ≤ m`) implies equality of canonical diagonal labels
under `diagId`. -/
theorem diagId_eq_of_reachable {n m : ℕ} (hm : 1 ≤ m) {p q : PrismSquare n m × Bool}
    (h : (localDiagGraph n m).Reachable p q) : diagId p = diagId q := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (diagId_eq_of_adj hm hadj).trans ih

/-- Well-defined descent of `diagId` from parity-tagged squares to maximal diagonals
(`MaximalDiagonal n m`, `1 ≤ m`). -/
def maximalDiagonalToLabel {n m : ℕ} (hm : 1 ≤ m) (C : MaximalDiagonal n m) : DiagLabel n m :=
  C.lift diagId fun _ _ w _ ↦ diagId_eq_of_reachable hm ⟨w⟩

/-- Evaluating `maximalDiagonalToLabel` on `diagOf s b` returns `diagId (s, b)`. -/
@[simp, grind =]
theorem maximalDiagonalToLabel_diagOf {n m : ℕ} (hm : 1 ≤ m) (s : PrismSquare n m) (b : Bool) :
    maximalDiagonalToLabel hm (diagOf s b) = diagId (s, b) := by
  unfold maximalDiagonalToLabel; exact Eq.refl _

/-- Evaluating `maximalDiagonalToLabel` on `connectedComponentMk p` returns `diagId p`. -/
@[simp, grind =]
theorem maximalDiagonalToLabel_connectedComponentMk {n m : ℕ} (hm : 1 ≤ m)
    (p : PrismSquare n m × Bool) :
    maximalDiagonalToLabel hm ((localDiagGraph n m).connectedComponentMk p) = diagId p := by
  unfold maximalDiagonalToLabel; exact Eq.refl _

/-- `maximalDiagonalToLabel` preserves global vertex parity. -/
@[simp, grind =]
theorem parity_maximalDiagonalToLabel {n m : ℕ} (hm : 1 ≤ m) (C : MaximalDiagonal n m) :
    (maximalDiagonalToLabel hm C).parity = C.parity := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h p => rw [maximalDiagonalToLabel_connectedComponentMk]; exact parity_diagId p

/-- Sufficient criterion for bishop independence (`1 ≤ m`): if both `s ↦ diagId (s, false)` and
`s ↦ diagId (s, true)` are injective on `S`, then `S` is an independent set in
`squarePrismBishopGraph n m`. -/
theorem isIndepSet_of_diagId_injOn {n m : ℕ} (hm : 1 ≤ m) {S : Set (PrismSquare n m)}
    (hf : Set.InjOn (fun s ↦ diagId (s, false)) S)
    (ht : Set.InjOn (fun s ↦ diagId (s, true)) S) :
    (squarePrismBishopGraph n m).IsIndepSet S := by
  rw [isIndepSet_iff_diagOf_injOn]
  refine ⟨fun u hu v hv heq ↦ hf hu hv ?_, fun u hu v hv heq ↦ ht hu hv ?_⟩ <;>
    exact diagId_eq_of_reachable hm (diagOf_eq_iff_reachable.mp heq)

/-! ### Reachability of Fibres of `diagId` and the Bijection `MaximalDiagonal ≃ DiagLabel` -/

private def rayPosSq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (v : ℕ) : PrismSquare n m × Bool :=
  (rectByPerim hn v ⟨0, hm⟩, decide (Odd (n + v)))

private def rayNegSq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (v : ℕ) : PrismSquare n m × Bool :=
  (rectByPerim hn (v + 4 * n - 1) ⟨0, hm⟩, decide (Odd (n + v)))

private def canonRep {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    DiagLabel n m → PrismSquare n m × Bool
  | .openLeftPos => (.leftSq ⟨0, hn⟩ ⟨0, hn⟩, false)
  | .openLeftNeg => (.leftSq ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, decide (Odd n))
  | .openRightPos => (.rightSq ⟨0, hn⟩ ⟨0, hn⟩, decide (Odd m))
  | .openRightNeg => (.rightSq ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, decide (Odd (n + m)))
  | .openBase q => rayPosSq hn hm (q.1 * n)
  | .openAux q =>
    if m % n = 0 then rayNegSq hn hm (q.1 * n)
    else rayPosSq hn hm (q.1 * n + (n - m % n))
  | .closedFirst i j => rayPosSq hn hm (i.1 * n + (j.1 + 1))
  | .closedSecond i j => rayPosSq hn hm (i.1 * n + (n - m % n + 1 + j.1))

private lemma mod_four_mul_mod_two (n a : ℕ) : (a % (4 * n)) % 2 = a % 2 := by
  have hdiv : 4 * (n * (a / (4 * n))) + a % (4 * n) = a := by
    rw [← Nat.mul_assoc]; exact Nat.div_add_mod a (4 * n)
  omega

private lemma rayNegSq_congr_mod {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {v₁ v₂ : ℕ}
    (h : v₁ % (4 * n) = v₂ % (4 * n)) : rayNegSq hn hm v₁ = rayNegSq hn hm v₂ := by
  have hpar : decide (Odd (n + v₁)) = decide (Odd (n + v₂)) := by
    have := mod_four_mul_mod_two n v₁; have := mod_four_mul_mod_two n v₂
    exact decide_odd_nat_congr (by omega)
  have hsub : ∀ v : ℕ, (v + 4 * n - 1) % (4 * n) = (v % (4 * n) + 4 * n - 1) % (4 * n) := by
    intro v; have := Nat.mod_add_div v (4 * n)
    rw [show v + 4 * n - 1 = (v % (4 * n) + 4 * n - 1) + (4 * n) * (v / (4 * n)) by omega,
      Nat.add_mul_mod_self_left]
  exact Prod.ext ((rectByPerim_eq_iff hn).mpr ⟨by rw [hsub v₁, hsub v₂, h], rfl⟩) hpar

private lemma rayNegSq_eq_of_pos {n m v : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hv : 1 ≤ v) :
    rayNegSq hn hm v = (rectByPerim hn (v - 1) ⟨0, hm⟩, decide (Odd (n + v))) := by
  dsimp only [rayNegSq]
  rw [show v + 4 * n - 1 = (v - 1) + 4 * n by omega, rectByPerim_add_four_mul]

private lemma reach_cast {n m : ℕ} {p₁ q₁ p₂ q₂ : PrismSquare n m × Bool}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (h : (localDiagGraph n m).Reachable p₂ q₂) :
    (localDiagGraph n m).Reachable p₁ q₁ := hp ▸ hq ▸ h

private lemma reachable_leftSq_pos_add (n m x y k : ℕ) (hx : x + k < n) (hy : y + k < n) :
    (localDiagGraph n m).Reachable
      (.leftSq ⟨x, by omega⟩ ⟨y, by omega⟩, decide (Odd (x + y)))
      (.leftSq ⟨x + k, hx⟩ ⟨y + k, hy⟩, decide (Odd (x + y))) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    exact (ih (by omega) (by omega)).trans
      (adj_localDiagGraph_leftSq_pos (x := x + k) (y := y + k) hx hy
        (decide_odd_nat_congr (by omega))).reachable

private lemma reachable_leftSq_neg_steps (n m x y k : ℕ) (hx : x + k < n) (hy : y + k < n) :
    (localDiagGraph n m).Reachable
      (.leftSq ⟨x, by omega⟩ ⟨y + k, hy⟩, decide (Odd (x + (y + k) + 1)))
      (.leftSq ⟨x + k, hx⟩ ⟨y, by omega⟩, decide (Odd (x + (y + k) + 1))) := by
  induction k generalizing x with
  | zero => exact .refl _
  | succ k ih =>
    have hadj := adj_localDiagGraph_leftSq_neg (n := n) (m := m) (x := x) (y := y + k)
      (by omega) hy (b := decide (Odd (x + (y + (k + 1)) + 1))) (decide_odd_nat_congr (by omega))
    have hpar : decide (Odd (x + (y + (k + 1)) + 1)) = decide (Odd (x + 1 + (y + k) + 1)) :=
      decide_odd_nat_congr (by omega)
    rw [hpar] at hadj ⊢
    refine hadj.reachable.trans (reach_cast rfl ?_ (ih (x + 1) (by omega) (by omega)))
    exact Prod.ext (congrArg₂ PrismSquare.leftSq (Fin.ext (by dsimp; omega)) rfl) rfl

private lemma reachable_rightSq_pos_add (n m x y k : ℕ) (hx : x + k < n) (hy : y + k < n) :
    (localDiagGraph n m).Reachable
      (.rightSq ⟨x, by omega⟩ ⟨y, by omega⟩, decide (Odd (x + y + m)))
      (.rightSq ⟨x + k, hx⟩ ⟨y + k, hy⟩, decide (Odd (x + y + m))) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    exact (ih (by omega) (by omega)).trans
      (adj_localDiagGraph_rightSq_pos (x := x + k) (y := y + k) hx hy
        (decide_odd_nat_congr (by omega))).reachable

private lemma reachable_rightSq_neg_steps (n m x y k : ℕ) (hx : x + k < n) (hy : y + k < n) :
    (localDiagGraph n m).Reachable
      (.rightSq ⟨x, by omega⟩ ⟨y + k, hy⟩, decide (Odd (x + (y + k) + m + 1)))
      (.rightSq ⟨x + k, hx⟩ ⟨y, by omega⟩, decide (Odd (x + (y + k) + m + 1))) := by
  induction k generalizing x with
  | zero => exact .refl _
  | succ k ih =>
    have hadj := adj_localDiagGraph_rightSq_neg (n := n) (m := m) (x := x) (y := y + k)
      (by omega) hy (b := decide (Odd (x + (y + (k + 1)) + m + 1)))
      (decide_odd_nat_congr (by omega))
    have hpar : decide (Odd (x + (y + (k + 1)) + m + 1)) =
        decide (Odd (x + 1 + (y + k) + m + 1)) := decide_odd_nat_congr (by omega)
    rw [hpar] at hadj ⊢
    refine hadj.reachable.trans (reach_cast rfl ?_ (ih (x + 1) (by omega) (by omega)))
    exact Prod.ext (congrArg₂ PrismSquare.rightSq (Fin.ext (by dsimp; omega)) rfl) rfl

private lemma reachable_rayNegSq_rayPosSq {n m q j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hq : q < 4) (hj₁ : 1 ≤ j) (hj₂ : j < n) :
    (localDiagGraph n m).Reachable
      (rayNegSq hn hm (q * n + j))
      (rayPosSq hn hm (((q + 1) % 4) * n + (n - j))) := by
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
  · rw [zero_mul, zero_add, rayNegSq_eq_of_pos hn hm hj₁, show (0 + 1) % 4 = 1 from rfl, one_mul]
    have h₁ := (adj_localDiagGraph_leftSq_rect_side0_neg hn hm hj₁ hj₂ rfl).symm.reachable
    have h₂ := (reachable_leftSq_neg_steps n m j j (n - 1 - j) (by omega) (by omega)).symm
    have h₃ := (adj_localDiagGraph_leftSq_rect_side1_pos hn hm (j := n - j) (by omega) (by omega)
      (b := decide (Odd (n + j))) (decide_odd_nat_congr (by omega))).reachable
    refine h₁.trans ((reach_cast ?_ ?_ h₂).trans (reach_cast rfl ?_ h₃))
    · exact Prod.ext (congrArg₂ PrismSquare.leftSq (Fin.ext (by dsimp; omega)) rfl)
        (decide_odd_nat_congr (by omega))
    · exact Prod.ext (congrArg₂ PrismSquare.leftSq (Fin.ext (by dsimp; omega))
        (Fin.ext (by dsimp; omega))) (decide_odd_nat_congr (by omega))
    · exact Prod.ext rfl (decide_odd_nat_congr (by omega))
  · rw [one_mul, rayNegSq_eq_of_pos hn hm (by omega), show (1 + 1) % 4 = 2 from rfl]
    have h₁ := (adj_localDiagGraph_leftSq_rect_side1_neg hn hm hj₁ hj₂
      (b := decide (Odd (n + (n + j)))) (decide_odd_nat_congr (by omega))).symm.reachable
    have h₂ := (reachable_leftSq_pos_add n m 0 j (n - 1 - j) (by omega) (by omega)).symm
    have h₃ := (adj_localDiagGraph_leftSq_rect_side2_pos hn hm (j := n - j) (by omega) (by omega)
      (b := decide (Odd (n + (n + j)))) (decide_odd_nat_congr (by omega))).reachable
    refine h₁.trans ((reach_cast ?_ ?_ h₂).trans (reach_cast rfl ?_ h₃))
    · exact Prod.ext (congrArg₂ PrismSquare.leftSq (Fin.ext (by dsimp; omega))
        (Fin.ext (by dsimp; omega))) (decide_odd_nat_congr (by omega))
    · exact Prod.ext (congrArg₂ PrismSquare.leftSq rfl (Fin.ext (by dsimp; omega)))
        (decide_odd_nat_congr (by omega))
    · exact Prod.ext rfl (decide_odd_nat_congr (by omega))
  · rw [rayNegSq_eq_of_pos hn hm (by omega), show (2 + 1) % 4 = 3 from rfl]
    have h₁ := (adj_localDiagGraph_leftSq_rect_side2_neg hn hm hj₁ hj₂
      (b := decide (Odd (n + (2 * n + j)))) (decide_odd_nat_congr (by omega))).symm.reachable
    have h₂ := reachable_leftSq_neg_steps n m 0 0 (n - 1 - j) (by omega) (by omega)
    have h₃ := (adj_localDiagGraph_leftSq_rect_side3_pos hn hm (j := n - j) (by omega) (by omega)
      (b := decide (Odd (n + (2 * n + j)))) (decide_odd_nat_congr (by omega))).reachable
    refine h₁.trans ((reach_cast ?_ ?_ h₂).trans (reach_cast rfl ?_ h₃))
    · exact Prod.ext (congrArg₂ PrismSquare.leftSq rfl (Fin.ext (by dsimp; omega)))
        (decide_odd_nat_congr (by omega))
    · exact Prod.ext (congrArg₂ PrismSquare.leftSq (Fin.ext (by dsimp; omega)) rfl)
        (decide_odd_nat_congr (by omega))
    · exact Prod.ext rfl (decide_odd_nat_congr (by omega))
  · rw [rayNegSq_eq_of_pos hn hm (by omega), show (3 + 1) % 4 = 0 from rfl, zero_mul, zero_add]
    have h₁ := (adj_localDiagGraph_leftSq_rect_side3_neg hn hm hj₁ hj₂
      (b := decide (Odd (n + (3 * n + j)))) (decide_odd_nat_congr (by omega))).symm.reachable
    have h₂ := reachable_leftSq_pos_add n m j 0 (n - 1 - j) (by omega) (by omega)
    have h₃ := (adj_localDiagGraph_leftSq_rect_side0_pos hn hm (j := n - j) (by omega) (by omega)
      (b := decide (Odd (n + (3 * n + j)))) (decide_odd_nat_congr (by omega))).reachable
    refine h₁.trans ((reach_cast ?_ ?_ h₂).trans (reach_cast rfl ?_ h₃))
    · exact Prod.ext rfl (decide_odd_nat_congr (by omega))
    · exact Prod.ext (congrArg₂ PrismSquare.leftSq (Fin.ext (by dsimp; omega))
        (Fin.ext (by dsimp; omega))) (decide_odd_nat_congr (by omega))
    · exact Prod.ext rfl (decide_odd_nat_congr (by omega))

private lemma reachable_rayPosSq_rectByPerim {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (v k : ℕ) (hk : k < m) :
    (localDiagGraph n m).Reachable (rayPosSq hn hm v)
      (rectByPerim hn (v + k) ⟨k, hk⟩, decide (Odd (n + v))) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    exact (ih (by omega)).trans (adj_localDiagGraph_rect_pos hn (v + k) hk
      (decide_odd_nat_congr (by omega))).reachable

private lemma reachable_rectByPerim_rayNegSq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (t k : ℕ) (hk : k < m) :
    (localDiagGraph n m).Reachable
      (rectByPerim hn t ⟨k, hk⟩, decide (Odd (n + t + k + 1)))
      (rayNegSq hn hm ((t + 1 + k) % (4 * n))) := by
  induction k generalizing t with
  | zero =>
    rw [Nat.add_zero, rayNegSq_congr_mod hn hm (Nat.mod_mod _ _)]
    dsimp only [rayNegSq]
    rw [show t + 1 + 4 * n - 1 = t + 4 * n by omega, rectByPerim_add_four_mul]
    rw [show decide (Odd (n + t + 0 + 1)) = decide (Odd (n + (t + 1))) from
      decide_odd_nat_congr (by omega)]
  | succ k ih =>
    have hadj := adj_localDiagGraph_rect_neg (n := n) (m := m) hn t hk
      (b := decide (Odd (n + t + (k + 1) + 1))) (decide_odd_nat_congr (by omega))
    have hpar : decide (Odd (n + t + (k + 1) + 1)) = decide (Odd (n + (t + 1) + k + 1)) :=
      decide_odd_nat_congr (by omega)
    refine hadj.symm.reachable.trans ?_
    rw [hpar]
    simpa only [show t + 1 + 1 + k = t + 1 + (k + 1) by omega] using ih (t + 1) (by omega)

private lemma reachable_rightSq_reflect {n m qR dR : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hqR : qR < 4) (hdR₁ : 1 ≤ dR) (hdR₂ : dR < n) :
    let b := decide (Odd (n + (qR * n + dR) + m))
    (localDiagGraph n m).Reachable
      (rectByPerim hn (qR * n + dR - 1) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, b)
      (rectByPerim hn (((qR + 1) % 4) * n + (n - dR)) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, b) := by
  dsimp only
  rcases (by omega : qR = 0 ∨ qR = 1 ∨ qR = 2 ∨ qR = 3) with rfl | rfl | rfl | rfl
  · rw [zero_mul, zero_add, show (0 + 1) % 4 = 1 from rfl, one_mul]
    have h₁ := (adj_localDiagGraph_rightSq_rect_side0_neg hn hm hdR₁ hdR₂ rfl).symm.reachable
    have h₂ := (reachable_rightSq_neg_steps n m dR dR (n - 1 - dR) (by omega) (by omega)).symm
    have h₃ := (adj_localDiagGraph_rightSq_rect_side1_pos hn hm (j := n - dR) (by omega) (by omega)
      (b := decide (Odd (n + dR + m))) (decide_odd_nat_congr (by omega))).reachable
    refine h₁.trans ((reach_cast ?_ ?_ h₂).trans h₃)
    · exact Prod.ext (congrArg₂ PrismSquare.rightSq (Fin.ext (by dsimp; omega)) rfl)
        (decide_odd_nat_congr (by omega))
    · exact Prod.ext (congrArg₂ PrismSquare.rightSq (Fin.ext (by dsimp; omega))
        (Fin.ext (by dsimp; omega))) (decide_odd_nat_congr (by omega))
  · rw [one_mul, show (1 + 1) % 4 = 2 from rfl]
    have h₁ := (adj_localDiagGraph_rightSq_rect_side1_neg hn hm hdR₁ hdR₂
      (b := decide (Odd (n + (n + dR) + m))) (decide_odd_nat_congr (by omega))).symm.reachable
    have h₂ := (reachable_rightSq_pos_add n m 0 dR (n - 1 - dR) (by omega) (by omega)).symm
    have h₃ := (adj_localDiagGraph_rightSq_rect_side2_pos hn hm (j := n - dR) (by omega) (by omega)
      (b := decide (Odd (n + (n + dR) + m))) (decide_odd_nat_congr (by omega))).reachable
    refine h₁.trans ((reach_cast ?_ ?_ h₂).trans h₃)
    · exact Prod.ext (congrArg₂ PrismSquare.rightSq (Fin.ext (by dsimp; omega))
        (Fin.ext (by dsimp; omega))) (decide_odd_nat_congr (by omega))
    · exact Prod.ext (congrArg₂ PrismSquare.rightSq rfl (Fin.ext (by dsimp; omega)))
        (decide_odd_nat_congr (by omega))
  · rw [show (2 + 1) % 4 = 3 from rfl]
    have h₁ := (adj_localDiagGraph_rightSq_rect_side2_neg hn hm hdR₁ hdR₂
      (b := decide (Odd (n + (2 * n + dR) + m))) (decide_odd_nat_congr (by omega))).symm.reachable
    have h₂ := reachable_rightSq_neg_steps n m 0 0 (n - 1 - dR) (by omega) (by omega)
    have h₃ := (adj_localDiagGraph_rightSq_rect_side3_pos hn hm (j := n - dR) (by omega) (by omega)
      (b := decide (Odd (n + (2 * n + dR) + m))) (decide_odd_nat_congr (by omega))).reachable
    refine h₁.trans ((reach_cast ?_ ?_ h₂).trans h₃)
    · exact Prod.ext (congrArg₂ PrismSquare.rightSq rfl (Fin.ext (by dsimp; omega)))
        (decide_odd_nat_congr (by omega))
    · exact Prod.ext (congrArg₂ PrismSquare.rightSq (Fin.ext (by dsimp; omega)) rfl)
        (decide_odd_nat_congr (by omega))
  · rw [show (3 + 1) % 4 = 0 from rfl, zero_mul, zero_add]
    have h₁ := (adj_localDiagGraph_rightSq_rect_side3_neg hn hm hdR₁ hdR₂
      (b := decide (Odd (n + (3 * n + dR) + m))) (decide_odd_nat_congr (by omega))).symm.reachable
    have h₂ := reachable_rightSq_pos_add n m dR 0 (n - 1 - dR) (by omega) (by omega)
    have h₃ := (adj_localDiagGraph_rightSq_rect_side0_pos hn hm (j := n - dR) (by omega) (by omega)
      (b := decide (Odd (n + (3 * n + dR) + m))) (decide_odd_nat_congr (by omega))).reachable
    refine h₁.trans ((reach_cast ?_ ?_ h₂).trans h₃)
    · exact Prod.ext rfl (decide_odd_nat_congr (by omega))
    · exact Prod.ext (congrArg₂ PrismSquare.rightSq (Fin.ext (by dsimp; omega))
        (Fin.ext (by dsimp; omega))) (decide_odd_nat_congr (by omega))

private lemma reachable_rayPosSq_bounce {n m v qR dR : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hqR : qR < 4) (hdR₁ : 1 ≤ dR) (hdR₂ : dR < n)
    (hw : (v + m) % (4 * n) = qR * n + dR) :
    (localDiagGraph n m).Reachable (rayPosSq hn hm v)
      (rayNegSq hn hm ((((qR + 1) % 4) * n + (n - dR) + m) % (4 * n))) := by
  have hup := reachable_rayPosSq_rectByPerim hn hm v (m - 1) (Nat.sub_lt hm zero_lt_one)
  have hdiv := Nat.mod_add_div (v + m) (4 * n)
  have hmod_top : (v + (m - 1)) % (4 * n) = (qR * n + dR - 1) % (4 * n) := by
    rw [show v + (m - 1) = (qR * n + dR - 1) + (4 * n) * ((v + m) / (4 * n)) by omega,
      Nat.add_mul_mod_self_left]
  have hpar_top : decide (Odd (n + v)) = decide (Odd (n + (qR * n + dR) + m)) := by
    have hmod2 := mod_four_mul_mod_two n (v + m); rw [hw] at hmod2
    exact decide_odd_nat_congr (by omega)
  have htop_eq : (rectByPerim hn (v + (m - 1)) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩,
      decide (Odd (n + v))) =
      (rectByPerim hn (qR * n + dR - 1) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩,
        decide (Odd (n + (qR * n + dR) + m))) :=
    Prod.ext ((rectByPerim_eq_iff hn).mpr ⟨hmod_top, rfl⟩) hpar_top
  rw [htop_eq] at hup
  refine hup.trans ((reachable_rightSq_reflect hn hm hqR hdR₁ hdR₂).trans ?_)
  have hpar_dn : decide (Odd (n + (qR * n + dR) + m)) =
      decide (Odd (n + (((qR + 1) % 4) * n + (n - dR)) + (m - 1) + 1)) := by
    rcases (by omega : qR = 0 ∨ qR = 1 ∨ qR = 2 ∨ qR = 3) with rfl | rfl | rfl | rfl <;>
      exact decide_odd_nat_congr (by omega)
  rw [hpar_dn]
  simpa only [show ((qR + 1) % 4) * n + (n - dR) + 1 + (m - 1) =
      ((qR + 1) % 4) * n + (n - dR) + m by omega] using
    reachable_rectByPerim_rayNegSq hn hm (((qR + 1) % 4) * n + (n - dR)) (m - 1)
      (Nat.sub_lt hm zero_lt_one)

private lemma mul_add_mod_four_mul {n : ℕ} (a : ℕ) {b : ℕ} (hb : b < n) :
    (a * n + b) % (4 * n) = (a % 4) * n + b := by
  have ha : a = a % 4 + 4 * (a / 4) := (Nat.mod_add_div a 4).symm
  have hexp : a * n + b = ((a % 4) * n + b) + (4 * n) * (a / 4) := by
    conv_lhs => rw [ha]
    rw [Nat.add_mul, Nat.mul_assoc 4 (a / 4) n, Nat.mul_comm (a / 4) n, ← Nat.mul_assoc]; omega
  have hlt : (a % 4) * n + b < 4 * n := by
    have := Nat.mul_le_mul_right n (show a % 4 ≤ 3 by omega); omega
  rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma reachable_openBase_bounce {n m q₀ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hr_pos : 0 < m % n) :
    (localDiagGraph n m).Reachable
      (rayPosSq hn hm (q₀ * n))
      (rayNegSq hn hm (((q₀ + 2 * (m / n) + 2) % 4) * n)) := by
  set k := m / n; set r := m % n
  have hr_lt : r < n := Nat.mod_lt m hn
  have hm_eq : m = k * n + r := by dsimp [k, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod m n).symm
  have hw : (q₀ * n + m) % (4 * n) = ((q₀ + k) % 4) * n + r := by
    rw [show q₀ * n + m = (q₀ + k) * n + r by rw [hm_eq, Nat.add_mul]; omega]
    exact mul_add_mod_four_mul _ hr_lt
  have hb := reachable_rayPosSq_bounce hn hm (qR := (q₀ + k) % 4) (dR := r)
    (Nat.mod_lt _ (by omega)) hr_pos hr_lt hw
  have hrhs : ((((q₀ + k) % 4 + 1) % 4) * n + (n - r) + m) % (4 * n) =
      ((q₀ + 2 * k + 2) % 4) * n := by
    rw [show (((q₀ + k) % 4 + 1) % 4) * n + (n - r) + m =
        (((q₀ + k) % 4 + 1) % 4 + k + 1) * n + 0 by
      rw [hm_eq, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega]
    rw [mul_add_mod_four_mul _ hn, Nat.add_zero]; congr 1; omega
  rwa [hrhs] at hb

private lemma reachable_closedFirst_shift {n m q j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hq : q < 2) (hj₁ : 1 ≤ j) (hfirst : j + m % n < n) (hk_even : ¬ Odd (m / n)) :
    (localDiagGraph n m).Reachable
      (rayPosSq hn hm (q * n + j))
      (rayPosSq hn hm ((q + 2) * n + j)) := by
  set k := m / n; set r := m % n
  have hm_eq : m = k * n + r := by dsimp [k, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod m n).symm
  have hw : (q * n + j + m) % (4 * n) = ((q + k) % 4) * n + (j + r) := by
    rw [show q * n + j + m = (q + k) * n + (j + r) by rw [hm_eq, Nat.add_mul]; omega]
    exact mul_add_mod_four_mul _ hfirst
  have hb := reachable_rayPosSq_bounce hn hm (qR := (q + k) % 4) (dR := j + r)
    (Nat.mod_lt _ (by omega)) (by omega) hfirst hw
  set qM := (((q + k) % 4 + 1) % 4 + k) % 4
  have hrhs : ((((q + k) % 4 + 1) % 4) * n + (n - (j + r)) + m) % (4 * n) =
      qM * n + (n - j) := by
    rw [show (((q + k) % 4 + 1) % 4) * n + (n - (j + r)) + m =
        (((q + k) % 4 + 1) % 4 + k) * n + (n - j) by rw [hm_eq, Nat.add_mul]; omega]
    exact mul_add_mod_four_mul _ (by omega)
  rw [hrhs] at hb
  have href := reachable_rayNegSq_rayPosSq hn hm (q := qM) (j := n - j)
    (Nat.mod_lt _ (by omega)) (by omega) (by omega)
  rw [Nat.not_odd_iff_even] at hk_even; obtain ⟨c, hc⟩ := hk_even
  rw [show (qM + 1) % 4 = q + 2 by dsimp [qM]; omega, show n - (n - j) = j by omega] at href
  exact hb.trans href

private lemma reachable_closedSecond_shift {n m q j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hq : q < 2) (hj₂ : j < n) (hsec : n < j + m % n) (hk_odd : Odd (m / n)) :
    (localDiagGraph n m).Reachable
      (rayPosSq hn hm (q * n + j))
      (rayPosSq hn hm ((q + 2) * n + j)) := by
  set k := m / n; set r := m % n
  have hr_lt : r < n := Nat.mod_lt m hn
  have hm_eq : m = k * n + r := by dsimp [k, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod m n).symm
  have hw : (q * n + j + m) % (4 * n) = ((q + k + 1) % 4) * n + (j + r - n) := by
    rw [show q * n + j + m = (q + k + 1) * n + (j + r - n) by
      rw [hm_eq, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega]
    exact mul_add_mod_four_mul _ (by omega)
  have hb := reachable_rayPosSq_bounce hn hm (qR := (q + k + 1) % 4) (dR := j + r - n)
    (Nat.mod_lt _ (by omega)) (by omega) (by omega) hw
  set qM := (((q + k + 1) % 4 + 1) % 4 + k + 1) % 4
  have hrhs : ((((q + k + 1) % 4 + 1) % 4) * n + (n - (j + r - n)) + m) % (4 * n) =
      qM * n + (n - j) := by
    rw [show (((q + k + 1) % 4 + 1) % 4) * n + (n - (j + r - n)) + m =
        (((q + k + 1) % 4 + 1) % 4 + k + 1) * n + (n - j) by
      rw [hm_eq, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega]
    exact mul_add_mod_four_mul _ (by omega)
  rw [hrhs] at hb
  have href := reachable_rayNegSq_rayPosSq hn hm (q := qM) (j := n - j)
    (Nat.mod_lt _ (by omega)) (by omega) (by omega)
  obtain ⟨c, hc⟩ := hk_odd
  rw [show (qM + 1) % 4 = q + 2 by dsimp [qM]; omega, show n - (n - j) = j by omega] at href
  exact hb.trans href

private lemma reachable_rayPosSq_canonRep {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (v : ℕ) (hv : v < 4 * n) :
    (localDiagGraph n m).Reachable
      (rayPosSq hn hm v)
      (canonRep hn hm (diagLabelOfRay hn v hv true)) := by
  let q := v / n; let j := v % n
  have hq : q < 4 := (Nat.div_lt_iff_lt_mul hn).2 hv
  have hj_lt : j < n := Nat.mod_lt v hn
  have hv_eq : v = q * n + j := by dsimp [q, j]; rw [Nat.mul_comm]; exact (Nat.div_add_mod v n).symm
  by_cases hj0 : j = 0
  · have hv0 : v = q * n := by omega
    rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := by omega) hv0 rfl,
      diagLabelOfRay_mul_true hn ⟨q, hq⟩,
      show rayPosSq hn hm v = rayPosSq hn hm (q * n) from congrArg (rayPosSq hn hm) hv0]
    exact .refl _
  · rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := by omega) hv_eq rfl,
      diagLabelOfRay_true_of_mod_ne_zero hn hq (by omega) hj_lt,
      show rayPosSq hn hm v = rayPosSq hn hm (q * n + j) from congrArg (rayPosSq hn hm) hv_eq]
    dsimp only
    by_cases haux : 0 < m % n ∧ j = n - m % n
    · rw [dite_eq_left_of_eq_true (eq_true haux)]
      dsimp only [canonRep]; rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega), ← haux.2]
    · rw [dite_eq_right_of_eq_false (eq_false haux)]
      by_cases hfirst : j + m % n < n
      · rw [dite_eq_left_of_eq_true (eq_true hfirst)]
        dsimp only [canonRep]; rw [show j - 1 + 1 = j by omega]
        by_cases hk : Odd (m / n)
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          by_cases hq2 : q < 2
          · rw [Nat.mod_eq_of_lt hq2]
          · conv_lhs => rw [show q = q % 2 + 2 by omega]
            exact (reachable_closedFirst_shift hn hm (by omega) (by omega) hfirst hk).symm
      · rw [dite_eq_right_of_eq_false (eq_false hfirst)]
        dsimp only [canonRep]; have := Nat.mod_lt m hn
        rw [show n - m % n + 1 + (j - (n - m % n + 1)) = j by omega]
        by_cases hk : Odd (m / n)
        · simp only [hk, ↓reduceIte]
          by_cases hq2 : q < 2
          · rw [Nat.mod_eq_of_lt hq2]
          · conv_lhs => rw [show q = q % 2 + 2 by omega]
            exact (reachable_closedSecond_shift hn hm (by omega) hj_lt (by omega) hk).symm
        · simp [hk]

private lemma reachable_rayNegSq_canonRep {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (v : ℕ) (hv : v < 4 * n) :
    (localDiagGraph n m).Reachable
      (rayNegSq hn hm v)
      (canonRep hn hm (diagLabelOfRay hn v hv false)) := by
  let q := v / n; let j := v % n
  have hq : q < 4 := (Nat.div_lt_iff_lt_mul hn).2 hv
  have hj_lt : j < n := Nat.mod_lt v hn
  have hv_eq : v = q * n + j := by
    dsimp [q, j]; rw [Nat.mul_comm]; exact (Nat.div_add_mod v n).symm
  by_cases hj0 : j = 0
  · have hv0 : v = q * n := by omega
    rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := by omega) hv0 rfl,
      diagLabelOfRay_mul_false hn ⟨q, hq⟩,
      show rayNegSq hn hm v = rayNegSq hn hm (q * n) from congrArg (rayNegSq hn hm) hv0]
    split_ifs with hr0
    · dsimp only [canonRep]; simp [hr0]
    · dsimp only [canonRep]
      set z : ℤ := (q : ℤ) - 2 * ((m / n : ℕ) : ℤ) - 2
      have hz0 : 0 ≤ z % 4 := Int.emod_nonneg z (by omega)
      set q₀ : ℕ := (z % 4).toNat
      have hq₀_coe : (q₀ : ℤ) = z % 4 := Int.toNat_of_nonneg hz0
      have hq_eq : (q₀ + 2 * (m / n) + 2) % 4 = q := by
        have hZ : (((q₀ + 2 * (m / n) + 2) % 4 : ℕ) : ℤ) = (q : ℤ) := by
          rw [Int.natCast_emod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, hq₀_coe,
            Nat.cast_ofNat, Nat.cast_ofNat]
          have hexp : z % 4 + 2 * ((m / n : ℕ) : ℤ) + 2 = (q : ℤ) + 4 * (- (z / 4)) := by
            have hd₁ := Int.emod_add_mul_ediv z 4
            dsimp only [z] at hd₁ ⊢; omega
          rw [hexp, Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt (Int.natCast_nonneg q) (by exact_mod_cast hq)]
        exact Int.ofNat.inj hZ
      have hb := reachable_openBase_bounce (q₀ := q₀) hn hm (Nat.pos_of_ne_zero hr0)
      rw [hq_eq] at hb; exact hb.symm
  · have hlt_ref : ((q + 1) % 4) * n + (n - j) < 4 * n := by
      have := Nat.mul_le_mul_right n (show (q + 1) % 4 ≤ 3 by omega); omega
    rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := by omega) hv_eq rfl,
      diagLabelOfRay_false_of_mod_ne_zero hn hq (by omega) hj_lt,
      show rayNegSq hn hm v = rayNegSq hn hm (q * n + j) from congrArg (rayNegSq hn hm) hv_eq]
    exact (reachable_rayNegSq_rayPosSq hn hm hq (by omega) hj_lt).trans
      (reachable_rayPosSq_canonRep hn hm _ hlt_ref)

private lemma toNat_sub_emod_add_mod {n : ℕ} (hn : 1 ≤ n) (t z : ℕ) :
    ((((t : ℤ) - (z : ℤ)) % (4 * (n : ℤ))).toNat + z) % (4 * n) = t % (4 * n) := by
  set v := (((t : ℤ) - (z : ℤ)) % (4 * (n : ℤ))).toNat
  have hv_coe : (v : ℤ) = ((t : ℤ) - (z : ℤ)) % (4 * (n : ℤ)) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hdiv := Int.emod_add_mul_ediv ((t : ℤ) - (z : ℤ)) (4 * (n : ℤ))
  have hmodZ : (((v + z) % (4 * n) : ℕ) : ℤ) = ((t % (4 * n) : ℕ) : ℤ) := by
    rw [Int.natCast_emod, Int.natCast_emod, Nat.cast_add, hv_coe, Nat.cast_mul, Nat.cast_ofNat]
    have hexp : ((t : ℤ) - (z : ℤ)) % (4 * (n : ℤ)) + (z : ℤ) =
        (t : ℤ) - (4 * (n : ℤ)) * (((t : ℤ) - (z : ℤ)) / (4 * (n : ℤ))) := by omega
    rw [hexp, Int.sub_eq_add_neg, ← Int.mul_neg, Int.add_mul_emod_self_left]
  exact Int.ofNat.inj hmodZ

private lemma toNat_sub_emod_mod_two {n : ℕ} (hn : 1 ≤ n) (t z : ℕ) :
    (((t : ℤ) - (z : ℤ)) % (4 * (n : ℤ))).toNat % 2 = (t + z) % 2 := by
  set v := (((t : ℤ) - (z : ℤ)) % (4 * (n : ℤ))).toNat
  have hv_coe : (v : ℤ) = ((t : ℤ) - (z : ℤ)) % (4 * (n : ℤ)) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hdiv := Int.emod_add_mul_ediv ((t : ℤ) - (z : ℤ)) (4 * (n : ℤ))
  rw [Int.mul_assoc 4 (n : ℤ)] at hdiv
  have hZ : ((v % 2 : ℕ) : ℤ) = (((t + z) % 2 : ℕ) : ℤ) := by
    rw [Int.natCast_emod, Int.natCast_emod, hv_coe]; push_cast; omega
  exact Int.ofNat.inj hZ

private lemma beq_decide_odd_false_iff {a : ℕ} {b : Bool}
    (h : ¬(decide (Odd a) == b) = true) : b = decide (Odd (a + 1)) := by
  have h1 : decide (Odd (a + 1)) = !decide (Odd a) := by
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> simp [Nat.odd_iff, ha] <;> omega
  rw [h1]; cases hd : decide (Odd a) <;> cases b <;> simp_all

private lemma reachable_canonRep_rect {n m : ℕ} (hm : 1 ≤ m) (f : Fin 4) (u : Fin n)
    (z : Fin m) (b : Bool) :
    (localDiagGraph n m).Reachable (.rect f u z, b)
      (canonRep (Nat.succ_le_of_lt u.pos) hm (diagId (.rect f u z, b))) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt u.pos
  rw [diagId_rect]; dsimp only
  set t := f.1 * n + u.1
  rw [← rectByPerim_face_offset hn f u z]
  split_ifs with hsl
  · simp only [beq_iff_eq] at hsl; subst hsl
    set v := (((t : ℤ) - (z.1 : ℤ)) % (4 * (n : ℤ))).toNat
    have hup := reachable_rayPosSq_rectByPerim hn hm v z.1 z.2
    have hmod : (v + z.1) % (4 * n) = t % (4 * n) := toNat_sub_emod_add_mod hn t z.1
    have hpar : decide (Odd (n + v)) = decide (Odd (n + t + z.1)) := by
      have hm2 := toNat_sub_emod_mod_two hn t z.1
      exact decide_odd_nat_congr (by dsimp [v] at hm2 ⊢; omega)
    rw [show (rectByPerim hn t z, decide (Odd (n + t + z.1))) =
        (rectByPerim hn (v + z.1) z, decide (Odd (n + v))) from
      Prod.ext ((rectByPerim_eq_iff hn).mpr ⟨hmod.symm, rfl⟩) hpar.symm]
    exact hup.symm.trans (reachable_rayPosSq_canonRep hn hm v
      ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))))
  · rw [beq_decide_odd_false_iff hsl]
    exact (reachable_rectByPerim_rayNegSq hn hm t z.1 z.2).trans
      (reachable_rayNegSq_canonRep hn hm ((t + 1 + z.1) % (4 * n)) (Nat.mod_lt _ (by omega)))

private lemma reachable_canonRep_of_rectByPerim {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p : PrismSquare n m × Bool} {t : ℕ} {z : Fin m} {b : Bool}
    (hr : (localDiagGraph n m).Reachable p (rectByPerim hn t z, b)) :
    (localDiagGraph n m).Reachable p (canonRep hn hm (diagId p)) := by
  rw [diagId_eq_of_reachable hm hr, rectByPerim_def]
  rw [rectByPerim_def] at hr
  exact hr.trans (reachable_canonRep_rect hm _ _ z b)

private lemma reachable_canonRep {n m : ℕ} (hm : 1 ≤ m) (p : PrismSquare n m × Bool) :
    (localDiagGraph n m).Reachable p
      (canonRep (one_le_of_prismSquare p.1) hm (diagId p)) := by
  rcases p with ⟨s, b⟩
  have hn : 1 ≤ n := one_le_of_prismSquare s
  cases s with
  | rect f u z => exact reachable_canonRep_rect hm f u z b
  | leftSq x y =>
    have hx := x.2; have hy := y.2
    by_cases hsl : (decide (Odd (x.1 + y.1)) == b) = true
    · simp only [beq_iff_eq] at hsl; subst hsl
      by_cases hxy : x.1 = y.1
      · have hid : diagId (PrismSquare.leftSq (m := m) x y, decide (Odd (x.1 + y.1))) =
            .openLeftPos := by rw [diagId_leftSq]; dsimp only; simp [hxy]
        rw [hid]; dsimp only [canonRep]
        refine reach_cast ?_ ?_ (reachable_leftSq_pos_add n m 0 0 x.1 (by omega) (by omega)).symm
        · exact Prod.ext (congrArg₂ PrismSquare.leftSq (Fin.ext (by dsimp; omega))
            (Fin.ext (by dsimp; omega))) (decide_odd_nat_congr (by omega))
        · exact Prod.ext rfl (by simp)
      · by_cases hyx : y.1 < x.1
        · have hw := reachable_leftSq_pos_add n m x.1 y.1 (n - 1 - x.1) (by omega) (by omega)
          have hadj := (adj_localDiagGraph_leftSq_rect_side0_pos hn hm (j := n - (x.1 - y.1))
            (by omega) (by omega) (b := decide (Odd (x.1 + y.1)))
            (decide_odd_nat_congr (by omega))).reachable
          refine reachable_canonRep_of_rectByPerim hn hm (hw.trans (reach_cast ?_ rfl hadj))
          exact Prod.ext (congrArg₂ PrismSquare.leftSq (Fin.ext (by dsimp; omega))
            (Fin.ext (by dsimp; omega))) rfl
        · have hw := reachable_leftSq_pos_add n m x.1 y.1 (n - 1 - y.1) (by omega) (by omega)
          have hadj := (adj_localDiagGraph_leftSq_rect_side1_neg hn hm (j := y.1 - x.1)
            (by omega) (by omega) (b := decide (Odd (x.1 + y.1)))
            (decide_odd_nat_congr (by omega))).reachable
          refine reachable_canonRep_of_rectByPerim hn hm (hw.trans (reach_cast ?_ rfl hadj))
          exact Prod.ext (congrArg₂ PrismSquare.leftSq (Fin.ext (by dsimp; omega))
            (Fin.ext (by dsimp; omega))) rfl
    · have hb := beq_decide_odd_false_iff hsl; subst hb
      by_cases hsum : x.1 + y.1 + 1 = n
      · have hid : diagId (PrismSquare.leftSq (m := m) x y, decide (Odd (x.1 + y.1 + 1))) =
            .openLeftNeg := by
          rw [diagId_leftSq]; dsimp only
          rw [ite_eq_right_iff.mpr (fun h ↦ by
              simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff] at h; omega),
            ite_eq_left_iff.mpr (fun h ↦ absurd hsum h)]
        rw [hid]; dsimp only [canonRep]
        refine reach_cast ?_ ?_
          (reachable_leftSq_neg_steps n m 0 y.1 x.1 (by omega) (by omega)).symm
        · exact Prod.ext (congrArg₂ PrismSquare.leftSq (Fin.ext (by dsimp; omega)) rfl)
            (decide_odd_nat_congr (by omega))
        · exact Prod.ext (congrArg₂ PrismSquare.leftSq rfl (Fin.ext (by dsimp; omega)))
            (decide_odd_nat_congr (by omega))
      · by_cases hlt : x.1 + y.1 + 1 < n
        · have hw := reachable_leftSq_neg_steps n m x.1 0 y.1 (by omega) (by omega)
          have hadj := (adj_localDiagGraph_leftSq_rect_side3_pos hn hm (j := x.1 + y.1 + 1)
            (by omega) hlt (b := decide (Odd (x.1 + y.1 + 1)))
            (decide_odd_nat_congr (by omega))).reachable
          refine reachable_canonRep_of_rectByPerim hn hm
            ((reach_cast ?_ ?_ hw).trans hadj)
          · exact Prod.ext (congrArg₂ PrismSquare.leftSq rfl (Fin.ext (by dsimp; omega)))
              (decide_odd_nat_congr (by omega))
          · exact Prod.ext rfl (decide_odd_nat_congr (by omega))
        · set j := x.1 + y.1 + 1 - n
          have hw := reachable_leftSq_neg_steps n m x.1 j (n - 1 - x.1) (by omega)
            (by dsimp [j]; omega)
          have hadj := (adj_localDiagGraph_leftSq_rect_side0_neg hn hm (j := j)
            (by dsimp [j]; omega) (by dsimp [j]; omega) (b := decide (Odd (x.1 + y.1 + 1)))
            (decide_odd_nat_congr (by dsimp [j]; omega))).reachable
          refine reachable_canonRep_of_rectByPerim hn hm ((reach_cast ?_ ?_ hw).trans hadj)
          · exact Prod.ext (congrArg₂ PrismSquare.leftSq rfl (Fin.ext (by dsimp [j]; omega)))
              (decide_odd_nat_congr (by dsimp [j]; omega))
          · exact Prod.ext (congrArg₂ PrismSquare.leftSq (Fin.ext (by dsimp; omega)) rfl)
              (decide_odd_nat_congr (by dsimp [j]; omega))
  | rightSq x y =>
    have hx := x.2; have hy := y.2
    by_cases hsl : (decide (Odd (x.1 + y.1 + m)) == b) = true
    · simp only [beq_iff_eq] at hsl; subst hsl
      by_cases hxy : x.1 = y.1
      · have hid : diagId (PrismSquare.rightSq (m := m) x y, decide (Odd (x.1 + y.1 + m))) =
            .openRightPos := by rw [diagId_rightSq]; dsimp only; simp [hxy]
        rw [hid]; dsimp only [canonRep]
        refine reach_cast ?_ ?_ (reachable_rightSq_pos_add n m 0 0 x.1 (by omega) (by omega)).symm
        · exact Prod.ext (congrArg₂ PrismSquare.rightSq (Fin.ext (by dsimp; omega))
            (Fin.ext (by dsimp; omega))) (decide_odd_nat_congr (by omega))
        · exact Prod.ext rfl (decide_odd_nat_congr (by omega))
      · by_cases hyx : y.1 < x.1
        · have hw := reachable_rightSq_pos_add n m x.1 y.1 (n - 1 - x.1) (by omega) (by omega)
          have hadj := (adj_localDiagGraph_rightSq_rect_side0_pos hn hm (j := n - (x.1 - y.1))
            (by omega) (by omega) (b := decide (Odd (x.1 + y.1 + m)))
            (decide_odd_nat_congr (by omega))).reachable
          refine reachable_canonRep_of_rectByPerim hn hm (hw.trans (reach_cast ?_ rfl hadj))
          exact Prod.ext (congrArg₂ PrismSquare.rightSq (Fin.ext (by dsimp; omega))
            (Fin.ext (by dsimp; omega))) rfl
        · have hw := reachable_rightSq_pos_add n m x.1 y.1 (n - 1 - y.1) (by omega) (by omega)
          have hadj := (adj_localDiagGraph_rightSq_rect_side1_neg hn hm (j := y.1 - x.1)
            (by omega) (by omega) (b := decide (Odd (x.1 + y.1 + m)))
            (decide_odd_nat_congr (by omega))).reachable
          refine reachable_canonRep_of_rectByPerim hn hm (hw.trans (reach_cast ?_ rfl hadj))
          exact Prod.ext (congrArg₂ PrismSquare.rightSq (Fin.ext (by dsimp; omega))
            (Fin.ext (by dsimp; omega))) rfl
    · have hb := beq_decide_odd_false_iff hsl; subst hb
      by_cases hsum : x.1 + y.1 + 1 = n
      · have hid : diagId (PrismSquare.rightSq (m := m) x y, decide (Odd (x.1 + y.1 + m + 1))) =
            .openRightNeg := by
          rw [diagId_rightSq]; dsimp only
          rw [ite_eq_right_iff.mpr (fun h ↦ by
              simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff] at h; omega),
            ite_eq_left_iff.mpr (fun h ↦ absurd hsum h)]
        rw [hid]; dsimp only [canonRep]
        refine reach_cast ?_ ?_
          (reachable_rightSq_neg_steps n m 0 y.1 x.1 (by omega) (by omega)).symm
        · exact Prod.ext (congrArg₂ PrismSquare.rightSq (Fin.ext (by dsimp; omega)) rfl)
            (decide_odd_nat_congr (by omega))
        · exact Prod.ext (congrArg₂ PrismSquare.rightSq rfl (Fin.ext (by dsimp; omega)))
            (decide_odd_nat_congr (by omega))
      · by_cases hlt : x.1 + y.1 + 1 < n
        · have hw := reachable_rightSq_neg_steps n m x.1 0 y.1 (by omega) (by omega)
          have hadj := (adj_localDiagGraph_rightSq_rect_side3_pos hn hm (j := x.1 + y.1 + 1)
            (by omega) hlt (b := decide (Odd (x.1 + y.1 + m + 1)))
            (decide_odd_nat_congr (by omega))).reachable
          refine reachable_canonRep_of_rectByPerim hn hm
            ((reach_cast ?_ ?_ hw).trans hadj)
          · exact Prod.ext (congrArg₂ PrismSquare.rightSq rfl (Fin.ext (by dsimp; omega)))
              (decide_odd_nat_congr (by omega))
          · exact Prod.ext rfl (decide_odd_nat_congr (by omega))
        · set j := x.1 + y.1 + 1 - n
          have hw := reachable_rightSq_neg_steps n m x.1 j (n - 1 - x.1) (by omega)
            (by dsimp [j]; omega)
          have hadj := (adj_localDiagGraph_rightSq_rect_side0_neg hn hm (j := j)
            (by dsimp [j]; omega) (by dsimp [j]; omega) (b := decide (Odd (x.1 + y.1 + m + 1)))
            (decide_odd_nat_congr (by dsimp [j]; omega))).reachable
          refine reachable_canonRep_of_rectByPerim hn hm ((reach_cast ?_ ?_ hw).trans hadj)
          · exact Prod.ext (congrArg₂ PrismSquare.rightSq rfl (Fin.ext (by dsimp [j]; omega)))
              (decide_odd_nat_congr (by dsimp [j]; omega))
          · exact Prod.ext (congrArg₂ PrismSquare.rightSq (Fin.ext (by dsimp; omega)) rfl)
              (decide_odd_nat_congr (by dsimp [j]; omega))

/-- Two parity-tagged unit squares on an `n × n × m` square prism (`1 ≤ m`) carry the same
canonical diagonal label under `diagId` only if they lie in the same connected component of
`localDiagGraph n m`. -/
theorem reachable_of_diagId_eq {n m : ℕ} (hm : 1 ≤ m) {p q : PrismSquare n m × Bool}
    (h : diagId p = diagId q) : (localDiagGraph n m).Reachable p q := by
  have hp := reachable_canonRep hm p
  have hq := reachable_canonRep hm q
  have hrep : canonRep (one_le_of_prismSquare p.1) hm (diagId p) =
      canonRep (one_le_of_prismSquare q.1) hm (diagId q) := by rw [h]
  rw [hrep] at hp
  exact hp.trans hq.symm

/-- Canonical equivalence between maximal diagonals (`MaximalDiagonal n m`) and canonical diagonal
labels (`DiagLabel n m`) on an `n × n × m` square prism (`1 ≤ n`, `1 ≤ m`). -/
noncomputable def maximalDiagonalEquivDiagLabel {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    MaximalDiagonal n m ≃ DiagLabel n m :=
  Equiv.ofBijective (maximalDiagonalToLabel hm)
    ⟨fun C₁ C₂ h ↦ by
      induction C₁ using SimpleGraph.ConnectedComponent.ind with
      | h p =>
        induction C₂ using SimpleGraph.ConnectedComponent.ind with
        | h q =>
          rw [maximalDiagonalToLabel_connectedComponentMk,
            maximalDiagonalToLabel_connectedComponentMk] at h
          exact SimpleGraph.ConnectedComponent.eq.mpr (reachable_of_diagId_eq hm h),
     fun L ↦ by
      obtain ⟨⟨s, b⟩, hL⟩ := diagId_surjective hn hm L
      exact ⟨diagOf s b, (maximalDiagonalToLabel_diagOf hm s b).trans hL⟩⟩

/-- `maximalDiagonalEquivDiagLabel` acts on maximal diagonals via `maximalDiagonalToLabel`. -/
@[simp, grind =]
theorem maximalDiagonalEquivDiagLabel_apply {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (C : MaximalDiagonal n m) :
    maximalDiagonalEquivDiagLabel hn hm C = maximalDiagonalToLabel hm C := by
  unfold maximalDiagonalEquivDiagLabel; exact Eq.refl _

/-- Exact characterization of bishop independent sets on an `n × n × m` square prism (`1 ≤ m`):
`S` is independent in `squarePrismBishopGraph n m` if and only if both `s ↦ diagId (s, false)` and
`s ↦ diagId (s, true)` are injective on `S`. -/
theorem isIndepSet_iff_diagId_injOn {n m : ℕ} (hm : 1 ≤ m) {S : Set (PrismSquare n m)} :
    (squarePrismBishopGraph n m).IsIndepSet S ↔
      Set.InjOn (fun s ↦ diagId (s, false)) S ∧ Set.InjOn (fun s ↦ diagId (s, true)) S := by
  refine ⟨fun h ↦ ?_, fun ⟨hf, ht⟩ ↦ isIndepSet_of_diagId_injOn hm hf ht⟩
  obtain ⟨hf, ht⟩ := isIndepSet_iff_diagOf_injOn.mp h
  refine ⟨fun u hu v hv heq ↦ hf hu hv ?_, fun u hu v hv heq ↦ ht hu hv ?_⟩ <;>
    exact diagOf_eq_iff_reachable.mpr (reachable_of_diagId_eq hm heq)

/-! ### Closed vs. Open Classification, Open-Diagonal Count, and Square-Face Traversal -/

private lemma diagId_canonRep {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (L : DiagLabel n m) :
    diagId (canonRep hn hm L) = L := by
  obtain ⟨p, rfl⟩ := diagId_surjective hn hm L
  exact (diagId_eq_of_reachable hm (reachable_canonRep hm p)).symm

private lemma exists_cuboidCorner_of_isClosedLabel_eq_false {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {L : DiagLabel n m} (hL : L.isClosedLabel = false) :
    ∃ (q : PrismSquare n m × Bool) (dir : Bool),
      diagId q = L ∧ IsCuboidCorner n m (activeCorner q dir) := by
  suffices h : ∃ (q : PrismSquare n m × Bool) (v : ℤ × ℤ × ℤ),
      diagId q = L ∧ v ∈ squareCorners q.1 ∧ vertexParity v = q.2 ∧ IsCuboidCorner n m v by
    obtain ⟨q, v, hId, hv, hpar, hc⟩ := h
    rcases (mem_squareCorners_and_vertexParity_iff q v).mp ⟨hv, hpar⟩ with rfl | rfl
    · exact ⟨q, false, hId, hc⟩
    · exact ⟨q, true, hId, hc⟩
  cases L with
  | openLeftPos =>
    exact ⟨canonRep hn hm .openLeftPos, (0, 0, 0), diagId_canonRep hn hm _,
      mem_squareCorners_iff.mpr ⟨0, rfl⟩, rfl, ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩⟩
  | openLeftNeg =>
    exact ⟨canonRep hn hm .openLeftNeg, (0, (n : ℤ), 0), diagId_canonRep hn hm _,
      mem_squareCorners_iff.mpr ⟨3, by simp [canonRep]; omega⟩,
      by rw [vertexParity_mk]; exact decide_odd_int_nat (by omega),
      ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl⟩⟩
  | openRightPos =>
    exact ⟨canonRep hn hm .openRightPos, (0, 0, (m : ℤ)), diagId_canonRep hn hm _,
      mem_squareCorners_iff.mpr ⟨0, rfl⟩,
      by rw [vertexParity_mk]; exact decide_odd_int_nat (by omega),
      ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl⟩⟩
  | openRightNeg =>
    exact ⟨canonRep hn hm .openRightNeg, (0, (n : ℤ), (m : ℤ)), diagId_canonRep hn hm _,
      mem_squareCorners_iff.mpr ⟨3, by simp [canonRep]; omega⟩,
      by rw [vertexParity_mk]; exact decide_odd_int_nat (by push_cast; omega),
      ⟨Or.inl rfl, Or.inr rfl, Or.inr rfl⟩⟩
  | openBase q =>
    refine ⟨canonRep hn hm (.openBase q), squareCornerAt (canonRep hn hm (.openBase q)).1 0,
      diagId_canonRep hn hm _, mem_squareCorners_iff.mpr ⟨0, rfl⟩, ?_, ?_⟩
    · dsimp only [canonRep, rayPosSq]
      simpa using vertexParity_perimPoint hn (q.1 * n) 0
    · dsimp only [canonRep, rayPosSq]; rw [squareCornerAt_rectByPerim_zero]
      exact (isCuboidCorner_perimPoint_iff hn (q.1 * n) 0).mpr ⟨Nat.mul_mod_left q.1 n, Or.inl rfl⟩
  | openAux q =>
    by_cases hr0 : m % n = 0
    · refine ⟨canonRep hn hm (.openAux q), squareCornerAt (canonRep hn hm (.openAux q)).1 1,
        diagId_canonRep hn hm _, mem_squareCorners_iff.mpr ⟨1, rfl⟩, ?_, ?_⟩
      · dsimp only [canonRep]; simp only [hr0, ↓reduceIte]; dsimp only [rayNegSq]
        rw [squareCornerAt_rectByPerim_one, show q.1 * n + 4 * n - 1 + 1 = q.1 * n + 4 * n by omega,
          perimPoint_add_four_mul]
        simpa using vertexParity_perimPoint hn (q.1 * n) 0
      · dsimp only [canonRep]; simp only [hr0, ↓reduceIte]; dsimp only [rayNegSq]
        rw [squareCornerAt_rectByPerim_one, show q.1 * n + 4 * n - 1 + 1 = q.1 * n + 4 * n by omega,
          perimPoint_add_four_mul]
        exact (isCuboidCorner_perimPoint_iff hn (q.1 * n) 0).mpr
          ⟨Nat.mul_mod_left q.1 n, Or.inl rfl⟩
    · set v₀ := q.1 * n + (n - m % n)
      set t := v₀ + (m - 1)
      let p₁ : PrismSquare n m × Bool :=
        (rectByPerim hn t ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, decide (Odd (n + v₀)))
      have hreach := reachable_rayPosSq_rectByPerim hn hm v₀ (m - 1) (Nat.sub_lt hm zero_lt_one)
      have hrep : canonRep hn hm (.openAux q) = rayPosSq hn hm v₀ := by
        dsimp only [canonRep]; simp [hr0, v₀]
      refine ⟨p₁, squareCornerAt p₁.1 2, ?_, mem_squareCorners_iff.mpr ⟨2, rfl⟩, ?_, ?_⟩
      · rw [← diagId_eq_of_reachable hm hreach, ← hrep, diagId_canonRep]
      · dsimp only [p₁]
        rw [squareCornerAt_rectByPerim_two, show ((m - 1 : ℕ) : ℤ) + 1 = ((m : ℕ) : ℤ) by omega,
          vertexParity_perimPoint hn (t + 1) m]
        exact decide_odd_nat_congr (by dsimp [t, v₀]; omega)
      · dsimp only [p₁]
        rw [squareCornerAt_rectByPerim_two, show ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) by omega]
        refine (isCuboidCorner_perimPoint_iff hn (t + 1) m).mpr ⟨?_, Or.inr rfl⟩
        have hm_eq : m = (m / n) * n + m % n := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod m n).symm
        have hr_lt : m % n < n := Nat.mod_lt m hn
        rw [show t + 1 = (q.1 + m / n + 1) * n by
          dsimp [t, v₀]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega, Nat.mul_mod_left]
  | closedFirst _ _ | closedSecond _ _ => exact nomatch hL

/-- A maximal diagonal `C` on an `n × n × m` square prism (`1 ≤ m`) is closed if and only if its
canonical diagonal label `maximalDiagonalToLabel hm C` satisfies `isClosedLabel = true`. -/
theorem isClosed_iff_isClosedLabel {n m : ℕ} (hm : 1 ≤ m) (C : MaximalDiagonal n m) :
    C.IsClosed ↔ (maximalDiagonalToLabel hm C).isClosedLabel = true := by
  obtain ⟨s₀, _⟩ := nonempty_squares_maximalDiagonal C
  have hn : 1 ≤ n := one_le_of_prismSquare s₀
  refine ⟨fun hC ↦ ?_, fun hL ↦ ?_⟩
  · by_contra hnot
    rw [Bool.not_eq_true] at hnot
    obtain ⟨q, dir, hq_id, hc⟩ := exists_cuboidCorner_of_isClosedLabel_eq_false hn hm hnot
    have hqC : (localDiagGraph n m).connectedComponentMk q = C := by
      induction C using SimpleGraph.ConnectedComponent.ind with
      | h p =>
        rw [maximalDiagonalToLabel_connectedComponentMk] at hq_id
        exact SimpleGraph.ConnectedComponent.eq.mpr (reachable_of_diagId_eq hm hq_id)
    exact ((MaximalDiagonal.isOpen_iff_exists_isCuboidCorner hm C).mpr ⟨q, dir, hqC, hc⟩) hC
  · by_contra hnot
    obtain ⟨q, dir, hqC, hc⟩ :=
      (MaximalDiagonal.isOpen_iff_exists_isCuboidCorner hm C).mp hnot
    rw [← hqC, maximalDiagonalToLabel_connectedComponentMk] at hL
    obtain ⟨hcx, hcy, hcz⟩ := (isCuboidCorner_def n m (activeCorner q dir)).mp hc
    have hfalse := isClosedLabel_diagId_of_corner (activeCorner_mem_squareCorners q dir)
      (vertexParity_activeCorner q dir) hcx hcy hcz
    rw [hfalse] at hL; exact Bool.false_ne_true hL

/-- A maximal diagonal `C` (`1 ≤ m`) is open if and only if its canonical diagonal label has
`isClosedLabel = false`. -/
theorem isOpen_iff_isClosedLabel_eq_false {n m : ℕ} (hm : 1 ≤ m) (C : MaximalDiagonal n m) :
    C.IsOpen ↔ (maximalDiagonalToLabel hm C).isClosedLabel = false := by
  rw [MaximalDiagonal.isOpen_iff_not_isClosed, isClosed_iff_isClosedLabel hm, Bool.not_eq_true]

/-- On any `n × n × m` square prism (`1 ≤ n`, `1 ≤ m`), there are exactly `12` open maximal
diagonals. -/
theorem card_open_maximalDiagonal {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Nat.card {C : MaximalDiagonal n m // C.IsOpen} = 12 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_open_diagLabel n m]
  refine Finset.card_bij (fun C _ ↦ maximalDiagonalEquivDiagLabel hn hm C) ?_
    (fun _ _ _ _ h ↦ (maximalDiagonalEquivDiagLabel hn hm).injective h) ?_
  · intro C hC
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, maximalDiagonalEquivDiagLabel_apply,
      ← isOpen_iff_isClosedLabel_eq_false hm] using hC
  · intro L hL
    refine ⟨(maximalDiagonalEquivDiagLabel hn hm).symm L, ?_,
      (maximalDiagonalEquivDiagLabel hn hm).apply_symm_apply L⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOpen_iff_isClosedLabel_eq_false hm]
      at hL ⊢
    rwa [← maximalDiagonalEquivDiagLabel_apply hn hm,
      (maximalDiagonalEquivDiagLabel hn hm).apply_symm_apply]

/-- Exact total count of maximal diagonals on an `n × n × m` square prism (`1 ≤ n`, `1 ≤ m`). -/
theorem card_maximalDiagonal {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Fintype.card (MaximalDiagonal n m) =
      if Odd (m / n) then
        (if m % n = 0 then 4 * n + 8 else 4 * n - 2 * (m % n) + 6)
      else
        (if m % n = 0 then 2 * n + 10 else 2 * n + 2 * (m % n) + 6) := by
  rw [Fintype.card_congr (maximalDiagonalEquivDiagLabel hn hm), card_diagLabel hn]

/-- Every closed maximal diagonal on an `n × n × m` square prism (`1 ≤ m`) visits both `n × n`
square faces (`PrismSquare.leftSq` and `PrismSquare.rightSq`) at least once. -/
theorem closed_maximalDiagonal_passes_both_square_faces {n m : ℕ} (hm : 1 ≤ m)
    (C : MaximalDiagonal n m) (hC : C.IsClosed) :
    (∃ x y : Fin n, PrismSquare.leftSq x y ∈ C.squares) ∧
      (∃ x y : Fin n, PrismSquare.rightSq x y ∈ C.squares) := by
  obtain ⟨s₀, _⟩ := nonempty_squares_maximalDiagonal C
  have hn : 1 ≤ n := one_le_of_prismSquare s₀
  have hL : (maximalDiagonalToLabel hm C).isClosedLabel = true :=
    (isClosed_iff_isClosedLabel hm C).mp hC
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h p =>
    rw [maximalDiagonalToLabel_connectedComponentMk] at hL
    obtain ⟨⟨x₁, y₁, b₁, h₁⟩, ⟨x₂, y₂, b₂, h₂⟩⟩ :=
      exists_leftSq_and_rightSq_of_isClosedLabel hn hm hL
    have hc₁ : diagOf (.leftSq x₁ y₁) b₁ = (localDiagGraph n m).connectedComponentMk p :=
      SimpleGraph.ConnectedComponent.eq.mpr (reachable_of_diagId_eq hm h₁)
    have hc₂ : diagOf (.rightSq x₂ y₂) b₂ = (localDiagGraph n m).connectedComponentMk p :=
      SimpleGraph.ConnectedComponent.eq.mpr (reachable_of_diagId_eq hm h₂)
    exact ⟨⟨x₁, y₁, hc₁ ▸ mem_squares_diagOf_self (.leftSq x₁ y₁) b₁⟩,
      ⟨x₂, y₂, hc₂ ▸ mem_squares_diagOf_self (.rightSq x₂ y₂) b₂⟩⟩

/-! ### Diagonal-Counting and Even-Even Parity Upper Bounds on Bishop Independence -/

/-- General diagonal-counting upper bound on the bishop independence number of an `n × n × m`
square prism (`1 ≤ n`, `1 ≤ m`). -/
theorem indepNum_squarePrismBishopGraph_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (squarePrismBishopGraph n m).indepNum ≤
      if Odd (m / n) then
        (if m % n = 0 then 2 * n + 4 else 2 * n + 3 - m % n)
      else
        (if m % n = 0 then n + 5 else n + 3 + m % n) := by
  have hle := indepNum_le_half_card_maximalDiagonal n m
  rw [card_maximalDiagonal hn hm] at hle
  have hmod : m % n < n := Nat.mod_lt m hn
  split_ifs at hle ⊢ <;> omega

/-- Quotient-remainder form (`m = k * n + r`, `r < n`, `1 ≤ k * n + r`) of the diagonal-counting
upper bound on `(squarePrismBishopGraph n (k * n + r)).indepNum`. -/
theorem indepNum_squarePrismBishopGraph_mul_add_le {n k r : ℕ} (hr : r < n)
    (hm : 1 ≤ k * n + r) :
    (squarePrismBishopGraph n (k * n + r)).indepNum ≤
      if Odd k then
        (if r = 0 then 2 * n + 4 else 2 * n + 3 - r)
      else
        (if r = 0 then n + 5 else n + 3 + r) := by
  have hn : 1 ≤ n := by omega
  have hdiv : (k * n + r) / n = k := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : (k * n + r) % n = r := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simpa only [hdiv, hmod] using indepNum_squarePrismBishopGraph_le hn hm

/-- Sharpened $\mathfrak{P}$-parity upper bound on `(squarePrismBishopGraph n m).indepNum` when
`1 ≤ n`, `1 ≤ m`, and both `n` and `m` are even. -/
theorem indepNum_squarePrismBishopGraph_le_even_even {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hne : Even n) (hme : Even m) :
    (squarePrismBishopGraph n m).indepNum ≤
      if Odd (m / n) then 2 * n - m % n else n + m % n := by
  refine (indepNum_le_card_maximalDiagonal_parity n m true).trans ?_
  rw [← card_parity_true_diagLabel_even_even hn hne hme]
  refine le_of_eq (Finset.card_bij (fun C _ ↦ maximalDiagonalEquivDiagLabel hn hm C) ?_
    (fun _ _ _ _ h ↦ (maximalDiagonalEquivDiagLabel hn hm).injective h) ?_)
  · intro C hC
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, maximalDiagonalEquivDiagLabel_apply,
      parity_maximalDiagonalToLabel] using hC
  · intro L hL
    refine ⟨(maximalDiagonalEquivDiagLabel hn hm).symm L, ?_,
      (maximalDiagonalEquivDiagLabel hn hm).apply_symm_apply L⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
    rwa [← parity_maximalDiagonalToLabel hm, ← maximalDiagonalEquivDiagLabel_apply hn hm,
      (maximalDiagonalEquivDiagLabel hn hm).apply_symm_apply]

end Papers.arxiv_2006_16014
