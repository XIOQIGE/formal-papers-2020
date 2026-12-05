module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Dahari, Nati Linial, "Hyperpaths", arXiv:2011.09936 (arXiv:2011.09936v1),
https://arxiv.org/abs/2011.09936. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_09936.SimplicialPrelims
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Full Matrices and Reconstruction of the Boundary Operator

Formalizes the first half of Section 6 (Full Matrices) of Amir Dahari and Nati
Linial, *Hyperpaths* (`arXiv:2011.09936v1`) — see `FullMatrixTransfer` for the reduced matrix
`\mathbf{F}_{n, c}` and full-rank transfer:

1. **The full binary matrix `F_{n, c}`** (Definition 6.1, Equation (6.1)):
   `fullMatrix n c` on `FullPair n = {p : ZMod n × ZMod n // p ≠ (0, 0)}` of size
   `(n^2 - 1) × (n^2 - 1)`, decomposed as `1 + P_{yz} + P_{zx}` for explicit permutations
   `fullPermYZ` and `fullPermZX`.
2. **Reconstruction of the boundary matrix `M_{n, c} = A_{n, c}`** (Claim 6.2):
   `fullDerivedMatrix n c` formed from row differences `ρ_{u, v} - ρ_{v, u}` (`u < v`) and
   columns `(x, y, z)` (`x < y`, `x ≠ z`, `y ≠ z`, `x + y + c * z = 0`), proved equal to
   `boundaryOperatorMatrix 2 n c` under the `(x, y, z)` face orientation and having the same rank.

## Main declarations

- `Papers.arxiv_2011_09936.FullPair`,
  `Papers.arxiv_2011_09936.card_fullPair`,
  `Papers.arxiv_2011_09936.fullThird`,
  `Papers.arxiv_2011_09936.fullMatrix`,
  `Papers.arxiv_2011_09936.fullPermYZ`,
  `Papers.arxiv_2011_09936.fullPermZX`,
  `Papers.arxiv_2011_09936.fullPair_three_disjoint`,
  `Papers.arxiv_2011_09936.fullMatrix_eq_one_add_permMatrix`.
- `Papers.arxiv_2011_09936.OrderedPair`,
  `Papers.arxiv_2011_09936.OrderedFaceTriple`,
  `Papers.arxiv_2011_09936.fullDerivedMatrix`,
  `Papers.arxiv_2011_09936.fullDerivedMatrix_eq_boundaryOperatorMatrix`,
  `Papers.arxiv_2011_09936.rank_fullDerivedMatrix_eq`.

## Source correspondence

- `arXiv:2011.09936v1`, Section 6:
  - Definition 6.1 (lines 1059–1068) and Equation (6.1) (lines 1070–1074):
    `FullPair`, `fullMatrix`, `fullPermYZ`, `fullPermZX`,
    `fullMatrix_eq_one_add_permMatrix`.
  - Claim 6.2 (lines 1075–1100): `fullDerivedMatrix`,
    `fullDerivedMatrix_eq_boundaryOperatorMatrix`, `rank_fullDerivedMatrix_eq`.

## Formalization Notes

- Minor orientation note in Claim 6.2 (lines 1079–1086):
  `M_{n, c}` assigns each `2`-face `{x, y, z}` (`x < y`, `x + y + c * z = 0`) the ordered
  orientation `(x, y, z)`, which differs by `-1` from the `<`-sorted orientation `(x, z, y)` of
  `boundaryOperatorMatrix 2 n c` whenever `x < z < y` (consistent with Section 2.2, line 180,
  where changing the orientation of a `d`-simplex multiplies its column by `-1`).
-/

@[expose] public section

open scoped Papers.arxiv_2011_09936 Matrix

namespace Papers.arxiv_2011_09936

/-! ### 1. The full binary matrix `F_{n, c}` and its permutation decomposition -/

section FullMatrixDef

/-- Nonzero ordered pairs `(x, y) ∈ 𝔽_n^2 \ {(0, 0)}` indexing the rows (and via `z = -(x+y)/c`
the columns) of the full matrix `F_{n, c}`. -/
abbrev FullPair (n : ℕ) : Type := {p : ZMod n × ZMod n // p ≠ (0, 0)}

/-- Cardinality of `FullPair n` is `n^2 - 1`. -/
theorem card_fullPair (n : ℕ) [NeZero n] : Fintype.card (FullPair n) = n ^ 2 - 1 := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card, sq, Fintype.card_unique]

/-- Unique third coordinate `z = -(x + y) / c` solving `x + y + c * z = 0` in `𝔽_n`. -/
def fullThird {n : ℕ} (c : ZMod n) (p : ZMod n × ZMod n) : ZMod n :=
  -(p.1 + p.2) * c⁻¹

theorem fullThird_def {n : ℕ} (c : ZMod n) (p : ZMod n × ZMod n) :
    fullThird c p = -(p.1 + p.2) * c⁻¹ := rfl

@[simp, grind =]
theorem mul_fullThird_add {n : ℕ} [Fact n.Prime] {c : ZMod n} (hc0 : c ≠ 0)
    (p : ZMod n × ZMod n) : p.1 + p.2 + c * fullThird c p = 0 := by
  rw [fullThird_def]
  calc p.1 + p.2 + c * (-(p.1 + p.2) * c⁻¹)
      = (p.1 + p.2) * (1 - c * c⁻¹) := by ring
    _ = 0 := by rw [mul_inv_cancel₀ hc0, sub_self, mul_zero]

theorem fullThird_eq_iff {n : ℕ} [Fact n.Prime] {c : ZMod n} (hc0 : c ≠ 0)
    {p : ZMod n × ZMod n} {z : ZMod n} :
    fullThird c p = z ↔ p.1 + p.2 + c * z = 0 := by
  constructor
  · rintro rfl; exact mul_fullThird_add hc0 p
  · intro h
    rw [fullThird_def]
    have hcz : c * z = -(p.1 + p.2) := by linear_combination h
    calc -(p.1 + p.2) * c⁻¹ = (c * z) * c⁻¹ := by rw [hcz]
      _ = z * (c * c⁻¹) := by ring
      _ = z := by rw [mul_inv_cancel₀ hc0, mul_one]

/-- The `(n^2 - 1) × (n^2 - 1)` full binary matrix `F_{n, c}`: entry `[(u, v), (x, y)]` is `1` iff
`(u, v)` is one of `(x, y)`, `(y, z)`, or `(z, x)` where `z = -(x + y) / c`. -/
def fullMatrix (n : ℕ) (c : ZMod n) : Matrix (FullPair n) (FullPair n) ℚ :=
  Matrix.of fun u v ↦
    if u.1 = v.1 ∨ u.1 = (v.1.2, fullThird c v.1) ∨ u.1 = (fullThird c v.1, v.1.1) then 1 else 0

theorem fullMatrix_def (n : ℕ) (c : ZMod n) :
    fullMatrix n c = Matrix.of fun u v ↦
      if u.1 = v.1 ∨ u.1 = (v.1.2, fullThird c v.1) ∨ u.1 = (fullThird c v.1, v.1.1) then 1
      else 0 := rfl

@[simp, grind =]
theorem fullMatrix_apply (n : ℕ) (c : ZMod n) (u v : FullPair n) :
    fullMatrix n c u v =
      if u.1 = v.1 ∨ u.1 = (v.1.2, fullThird c v.1) ∨ u.1 = (fullThird c v.1, v.1.1) then 1
      else 0 := rfl

section Decomposition

variable {n : ℕ} [Fact n.Prime] {c : ZMod n}

theorem yz_ne_zero (hc0 : c ≠ 0) (v : FullPair n) :
    (v.1.2, fullThird c v.1) ≠ (0, 0) := by
  intro h
  have hy : v.1.2 = 0 := congrArg Prod.fst h
  have hz : fullThird c v.1 = 0 := congrArg Prod.snd h
  have hsum := mul_fullThird_add hc0 v.1
  rw [hy, hz, add_zero, mul_zero, add_zero] at hsum
  exact v.2 (Prod.ext hsum hy)

theorem zx_ne_zero (hc0 : c ≠ 0) (v : FullPair n) :
    (fullThird c v.1, v.1.1) ≠ (0, 0) := by
  intro h
  have hz : fullThird c v.1 = 0 := congrArg Prod.fst h
  have hx : v.1.1 = 0 := congrArg Prod.snd h
  have hsum := mul_fullThird_add hc0 v.1
  rw [hx, hz, zero_add, mul_zero, add_zero] at hsum
  exact v.2 (Prod.ext hx hsum)

theorem yz_inv_ne_zero (hc0 : c ≠ 0) (u : FullPair n) :
    (-(u.1.1 + c * u.1.2), u.1.1) ≠ (0, 0) := by
  intro h
  have ha : u.1.1 = 0 := congrArg Prod.snd h
  have hb : -(u.1.1 + c * u.1.2) = 0 := congrArg Prod.fst h
  rw [ha, zero_add, neg_eq_zero] at hb
  exact u.2 (Prod.ext ha ((mul_eq_zero.mp hb).resolve_left hc0))

theorem zx_inv_ne_zero (hc0 : c ≠ 0) (u : FullPair n) :
    (u.1.2, -(u.1.2 + c * u.1.1)) ≠ (0, 0) := by
  intro h
  have hb : u.1.2 = 0 := congrArg Prod.fst h
  have ha : -(u.1.2 + c * u.1.1) = 0 := congrArg Prod.snd h
  rw [hb, zero_add, neg_eq_zero] at ha
  exact u.2 (Prod.ext ((mul_eq_zero.mp ha).resolve_left hc0) hb)

/-- The permutation on `FullPair n` corresponding to `(x, y) ↦ (y, z)` where `z = -(x + y) / c`. -/
def fullPermYZ (hc0 : c ≠ 0) : Equiv.Perm (FullPair n) where
  toFun v := ⟨(v.1.2, fullThird c v.1), yz_ne_zero hc0 v⟩
  invFun u := ⟨(-(u.1.1 + c * u.1.2), u.1.1), yz_inv_ne_zero hc0 u⟩
  left_inv v := by
    apply Subtype.ext; apply Prod.ext
    · dsimp only
      rw [fullThird_def]
      calc -(v.1.2 + c * (-(v.1.1 + v.1.2) * c⁻¹))
          = -(v.1.2 - (v.1.1 + v.1.2) * (c * c⁻¹)) := by ring
        _ = -(v.1.2 - (v.1.1 + v.1.2)) := by rw [mul_inv_cancel₀ hc0, mul_one]
        _ = v.1.1 := by ring
    · rfl
  right_inv u := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · dsimp only; rw [fullThird_eq_iff hc0]; ring

/-- The permutation on `FullPair n` corresponding to `(x, y) ↦ (z, x)` where `z = -(x + y) / c`. -/
def fullPermZX (hc0 : c ≠ 0) : Equiv.Perm (FullPair n) where
  toFun v := ⟨(fullThird c v.1, v.1.1), zx_ne_zero hc0 v⟩
  invFun u := ⟨(u.1.2, -(u.1.2 + c * u.1.1)), zx_inv_ne_zero hc0 u⟩
  left_inv v := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · dsimp only
      rw [fullThird_def]
      calc -(v.1.1 + c * (-(v.1.1 + v.1.2) * c⁻¹))
          = -(v.1.1 - (v.1.1 + v.1.2) * (c * c⁻¹)) := by ring
        _ = -(v.1.1 - (v.1.1 + v.1.2)) := by rw [mul_inv_cancel₀ hc0, mul_one]
        _ = v.1.2 := by ring
  right_inv u := by
    apply Subtype.ext; apply Prod.ext
    · dsimp only; rw [fullThird_eq_iff hc0]; ring
    · rfl

@[simp, grind =]
theorem fullPermYZ_apply {c : ZMod n} (hc0 : c ≠ 0) (v : FullPair n) :
    (fullPermYZ (c := c) hc0 v).1 = (v.1.2, fullThird c v.1) := rfl

@[simp, grind =]
theorem fullPermZX_apply {c : ZMod n} (hc0 : c ≠ 0) (v : FullPair n) :
    (fullPermZX (c := c) hc0 v).1 = (fullThird c v.1, v.1.1) := rfl

theorem fullPair_three_disjoint (hc0 : c ≠ 0) (hc_neg2 : c ≠ -2) (v : FullPair n) :
    v.1 ≠ (v.1.2, fullThird c v.1) ∧
      v.1 ≠ (fullThird c v.1, v.1.1) ∧
      (v.1.2, fullThird c v.1) ≠ (fullThird c v.1, v.1.1) := by
  have hsum := mul_fullThird_add hc0 v.1
  have hne : ∀ x y z : ZMod n, x + y + c * z = 0 → (x, y) ≠ (0, 0) →
      x = y → y = z → False := by
    intro x y z hxyz hp hxy hyz
    subst hxy; subst hyz
    have hmul : (c + 2) * x = 0 := by linear_combination hxyz
    have hc2 : c + 2 ≠ 0 := fun h ↦ hc_neg2 (by linear_combination h)
    exact hp (Prod.ext ((mul_eq_zero.mp hmul).resolve_left hc2)
      ((mul_eq_zero.mp hmul).resolve_left hc2))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    simp only [Prod.ext_iff] at h
  · exact hne _ _ _ hsum v.2 h.1 h.2
  · exact hne _ _ _ hsum v.2 h.2.symm (h.2.trans h.1)
  · exact hne _ _ _ hsum v.2 (h.1.trans h.2).symm h.1

/-- **Permutation decomposition of `F_{n, c}`** (Equation (6.1)):
when `n` is prime and `c ≠ 0, -2`, `F_{n, c} = I + P_{yz} + P_{zx}` as a sum of the identity
matrix and two permutation matrices. -/
theorem fullMatrix_eq_one_add_permMatrix (hc0 : c ≠ 0) (hc_neg2 : c ≠ -2) :
    fullMatrix n c =
      (1 : Matrix (FullPair n) (FullPair n) ℚ) +
        Equiv.Perm.permMatrix ℚ (fullPermYZ (c := c) hc0)⁻¹ +
        Equiv.Perm.permMatrix ℚ (fullPermZX (c := c) hc0)⁻¹ := by
  classical
  ext u v
  have hdisj := fullPair_three_disjoint hc0 hc_neg2 v
  have hyz : (fullPermYZ (c := c) hc0)⁻¹ u = v ↔ u.1 = (v.1.2, fullThird c v.1) := by
    change (fullPermYZ (c := c) hc0).symm u = v ↔ _
    rw [Equiv.symm_apply_eq, Subtype.ext_iff, fullPermYZ_apply]
  have hzx : (fullPermZX (c := c) hc0)⁻¹ u = v ↔ u.1 = (fullThird c v.1, v.1.1) := by
    change (fullPermZX (c := c) hc0).symm u = v ↔ _
    rw [Equiv.symm_apply_eq, Subtype.ext_iff, fullPermZX_apply]
  have huv : u = v ↔ u.1 = v.1 := Subtype.ext_iff
  simp only [fullMatrix_apply, Matrix.add_apply, Matrix.one_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    huv, hyz, hzx]
  by_cases h1 : u.1 = v.1
  · have hn1 : v.1 ≠ (v.1.2, fullThird c v.1) := hdisj.1
    have hn2 : v.1 ≠ (fullThird c v.1, v.1.1) := hdisj.2.1
    simp [h1, hn1, hn2]
  · by_cases h2 : u.1 = (v.1.2, fullThird c v.1)
    · have hn1 : (v.1.2, fullThird c v.1) ≠ v.1 := hdisj.1.symm
      have hn2 : (v.1.2, fullThird c v.1) ≠ (fullThird c v.1, v.1.1) := hdisj.2.2
      simp [h2, hn1, hn2]
    · by_cases h3 : u.1 = (fullThird c v.1, v.1.1)
      · have hn1 : (fullThird c v.1, v.1.1) ≠ v.1 := hdisj.2.1.symm
        have hn2 : (fullThird c v.1, v.1.1) ≠ (v.1.2, fullThird c v.1) := hdisj.2.2.symm
        simp [h3, hn1, hn2]
      · simp [h1, h2, h3]

end Decomposition

end FullMatrixDef

/-! ### 2. Reconstruction of the boundary matrix `M_{n, c} = A_{n, c}` -/

section BoundaryReconstruction

/-- Ordered pairs `(u, v) ∈ 𝔽_n^2` with `u < v` under `0 < 1 < ⋯ < n - 1`, indexing the rows of
`M_{n, c}`. -/
abbrev OrderedPair (n : ℕ) [NeZero n] : Type := {p : ZMod n × ZMod n // p.1 < p.2}

/-- Ordered `2`-face triples `(x, y, z) ∈ 𝔽_n^3` with `x < y`, `x ≠ z`, `y ≠ z`, and
`x + y + c * z = 0`, indexing the columns of `M_{n, c}`. -/
abbrev OrderedFaceTriple (n : ℕ) [NeZero n] (c : ZMod n) : Type :=
  {t : ZMod n × ZMod n × ZMod n //
    t.1 < t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.1 + t.2.1 + c * t.2.2 = 0}

theorem orderedPair_ne_zero {n : ℕ} [NeZero n] (p : OrderedPair n) : p.1 ≠ (0, 0) :=
  fun h ↦ (ne_of_lt p.2) ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)

theorem orderedPair_swap_ne_zero {n : ℕ} [NeZero n] (p : OrderedPair n) :
    (p.1.2, p.1.1) ≠ (0, 0) :=
  fun h ↦ (ne_of_lt p.2) ((congrArg Prod.snd h).trans (congrArg Prod.fst h).symm)

theorem orderedFaceTriple_ne_zero {n : ℕ} [NeZero n] {c : ZMod n}
    (t : OrderedFaceTriple n c) : (t.1.1, t.1.2.1) ≠ (0, 0) :=
  fun h ↦ (ne_of_lt t.2.1) ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)

/-- The matrix `M_{n, c}` obtained from `F_{n, c}` by row differences `ρ_{u, v} - ρ_{v, u}`
(`u < v`) restricted to `OrderedFaceTriple n c` columns. -/
def fullDerivedMatrix (n : ℕ) [NeZero n] (c : ZMod n) :
    Matrix (OrderedPair n) (OrderedFaceTriple n c) ℚ :=
  Matrix.of fun r t ↦
    fullMatrix n c ⟨r.1, orderedPair_ne_zero r⟩ ⟨(t.1.1, t.1.2.1), orderedFaceTriple_ne_zero t⟩ -
      fullMatrix n c ⟨(r.1.2, r.1.1), orderedPair_swap_ne_zero r⟩
        ⟨(t.1.1, t.1.2.1), orderedFaceTriple_ne_zero t⟩

theorem fullDerivedMatrix_def (n : ℕ) [NeZero n] (c : ZMod n) :
    fullDerivedMatrix n c = Matrix.of fun r t ↦
      fullMatrix n c ⟨r.1, orderedPair_ne_zero r⟩
          ⟨(t.1.1, t.1.2.1), orderedFaceTriple_ne_zero t⟩ -
        fullMatrix n c ⟨(r.1.2, r.1.1), orderedPair_swap_ne_zero r⟩
          ⟨(t.1.1, t.1.2.1), orderedFaceTriple_ne_zero t⟩ := rfl

@[simp, grind =]
theorem fullDerivedMatrix_apply (n : ℕ) [NeZero n] (c : ZMod n)
    (r : OrderedPair n) (t : OrderedFaceTriple n c) :
    fullDerivedMatrix n c r t =
      fullMatrix n c ⟨r.1, orderedPair_ne_zero r⟩
          ⟨(t.1.1, t.1.2.1), orderedFaceTriple_ne_zero t⟩ -
        fullMatrix n c ⟨(r.1.2, r.1.1), orderedPair_swap_ne_zero r⟩
          ⟨(t.1.1, t.1.2.1), orderedFaceTriple_ne_zero t⟩ := rfl

section BoundaryMatch

variable {n : ℕ} [Fact n.Prime] {c : ZMod n}

theorem pair_min_lt_max {α : Type*} [LinearOrder α] {s : Finset α}
    (hs : s.card = 2) (hne : s.Nonempty := Finset.card_pos.mp (by omega)) :
    s.min' hne < s.max' hne := by
  apply lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ hne))
  intro heq
  have hle : s.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ le_antisymm
    (le_trans (Finset.le_max' _ a ha) (heq ▸ Finset.min'_le _ b hb))
    (le_trans (Finset.le_max' _ b hb) (heq ▸ Finset.min'_le _ a ha))
  omega

/-- Canonical bijection between `1`-cells (edges) of `X_{2, n, c}` and `OrderedPair n`. -/
noncomputable def edgeEquivOrderedPair (n : ℕ) [NeZero n] (c : ZMod n) :
    (hyperpathComplex 2 n c).RealizationCell 1 ≃ OrderedPair n where
  toFun τ :=
    ⟨(τ.1.1.min' (Finset.card_pos.mp (by omega)), τ.1.1.max' (Finset.card_pos.mp (by omega))),
      pair_min_lt_max τ.2⟩
  invFun p :=
    ⟨⟨{p.1.1, p.1.2}, (mem_hyperpathComplex_iff_of_pos (by omega)).mpr
      ⟨by simp, Or.inl (by rw [Finset.card_pair (ne_of_lt p.2)])⟩⟩,
      Finset.card_pair (ne_of_lt p.2)⟩
  left_inv τ := by
    apply AbstractSimplicialComplex.RealizationCell.ext
    have hne : τ.1.1.Nonempty := Finset.card_pos.mp (by omega)
    have hlt := pair_min_lt_max τ.2 hne
    change ({τ.1.1.min' hne, τ.1.1.max' hne} : Finset (ZMod n)) = τ.1.1
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · exact Finset.insert_subset (Finset.min'_mem _ hne)
        (Finset.singleton_subset_iff.mpr (Finset.max'_mem _ hne))
    · rw [Finset.card_pair hlt.ne, τ.2]
  right_inv p := by
    apply Subtype.ext
    have hne : ({p.1.1, p.1.2} : Finset (ZMod n)).Nonempty := by simp
    have hmin : ({p.1.1, p.1.2} : Finset (ZMod n)).min' hne = p.1.1 :=
      le_antisymm (Finset.min'_le _ _ (by simp))
        (Finset.le_min' _ _ _ fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> [exact le_rfl; exact le_of_lt p.2])
    have hmax : ({p.1.1, p.1.2} : Finset (ZMod n)).max' hne = p.1.2 :=
      le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> [exact le_of_lt p.2; exact le_rfl])
        (Finset.le_max' _ _ (by simp))
    exact Prod.ext hmin hmax

theorem edgeEquivOrderedPair_symm_val (n : ℕ) [NeZero n] (c : ZMod n) (p : OrderedPair n) :
    ((edgeEquivOrderedPair n c).symm p).1.1 = ({p.1.1, p.1.2} : Finset (ZMod n)) := rfl

theorem card_three_of_orderedFaceTriple {c : ZMod n} (t : OrderedFaceTriple n c) :
    ({t.1.1, t.1.2.1, t.1.2.2} : Finset (ZMod n)).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [ne_of_lt t.2.1, t.2.2.1]),
    Finset.card_pair t.2.2.2.1]

/-- Canonical bijection between `2`-cells of `X_{2, n, c}` (for `c ≠ 1`) and
`OrderedFaceTriple n c`, placing the unique `c`-weighted special vertex in third position `z` and
ordering the remaining two vertices `x < y`. -/
noncomputable def faceEquivOrderedTriple (hc1 : c ≠ 1) :
    (hyperpathComplex 2 n c).RealizationCell 2 ≃
      OrderedFaceTriple n c where
  toFun σ :=
    let hlin : IsLinearHyperpathFace c σ.1.1 :=
      isLinearHyperpathFace_of_realizationCell (by omega) σ
    let z := specialVertex hlin
    let hz_mem : z ∈ σ.1.1 := specialVertex_mem hlin
    let rest := σ.1.1.erase z
    have hrest_card : rest.card = 2 := by rw [Finset.card_erase_of_mem hz_mem, σ.2]
    have hrest_ne : rest.Nonempty := Finset.card_pos.mp (by omega)
    let x := rest.min' hrest_ne
    let y := rest.max' hrest_ne
    have hxy : x < y := pair_min_lt_max hrest_card hrest_ne
    have hx_mem : x ∈ rest := Finset.min'_mem _ hrest_ne
    have hy_mem : y ∈ rest := Finset.max'_mem _ hrest_ne
    have hxz : x ≠ z := (Finset.mem_erase.mp hx_mem).1
    have hyz : y ≠ z := (Finset.mem_erase.mp hy_mem).1
    have hrest_eq : rest = {x, y} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hx_mem (Finset.singleton_subset_iff.mpr hy_mem))
      (by rw [Finset.card_pair hxy.ne, hrest_card])).symm
    have hσ_eq : σ.1.1 = insert z {x, y} := by
      rw [← hrest_eq]; exact (Finset.insert_erase hz_mem).symm
    have hsum : x + y + c * z = 0 := by
      have hs := specialVertex_spec hlin
      have hsum_w : ∑ w ∈ σ.1.1, w = z + (x + y) := by
        rw [hσ_eq, Finset.sum_insert (by simp [hxz.symm, hyz.symm]), Finset.sum_pair hxy.ne]
      rw [hsum_w] at hs
      linear_combination hs
    ⟨(x, y, z), hxy, hxz, hyz, hsum⟩
  invFun t :=
    ⟨⟨{t.1.1, t.1.2.1, t.1.2.2},
      (mem_hyperpathComplex_iff_of_card_eq (by omega)
        (card_three_of_orderedFaceTriple t)).mpr
        ((isLinearHyperpathFace_three_iff
          (ne_of_lt t.2.1) t.2.2.1 t.2.2.2.1).mpr
          (Or.inr (Or.inr (by linear_combination t.2.2.2.2))))⟩,
      card_three_of_orderedFaceTriple t⟩
  left_inv σ := by
    apply AbstractSimplicialComplex.RealizationCell.ext
    dsimp only
    let hlin := isLinearHyperpathFace_of_realizationCell (by omega) σ
    let z := specialVertex hlin
    let hz_mem := specialVertex_mem hlin
    let rest := σ.1.1.erase z
    have hrest_card : rest.card = 2 := by rw [Finset.card_erase_of_mem hz_mem, σ.2]
    have hrest_ne : rest.Nonempty := Finset.card_pos.mp (by omega)
    have hlt := pair_min_lt_max hrest_card hrest_ne
    have hrest_eq : rest = {rest.min' hrest_ne, rest.max' hrest_ne} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (Finset.min'_mem _ hrest_ne)
          (Finset.singleton_subset_iff.mpr (Finset.max'_mem _ hrest_ne)))
        (by rw [Finset.card_pair hlt.ne, hrest_card])).symm
    have hσ_eq : σ.1.1 = insert z {rest.min' hrest_ne, rest.max' hrest_ne} := by
      rw [← hrest_eq]; exact (Finset.insert_erase hz_mem).symm
    change ({rest.min' hrest_ne, rest.max' hrest_ne, z} : Finset (ZMod n)) = σ.1.1
    rw [hσ_eq]; ext a; simp [or_comm, or_assoc]
  right_inv t := by
    apply Subtype.ext
    dsimp only
    let σ_mem : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (ZMod n)) ∈
        hyperpathComplex 2 n c :=
      (mem_hyperpathComplex_iff_of_card_eq (by omega)
        (card_three_of_orderedFaceTriple t)).mpr
        ((isLinearHyperpathFace_three_iff
          (ne_of_lt t.2.1) t.2.2.1 t.2.2.2.1).mpr
          (Or.inr (Or.inr (by linear_combination t.2.2.2.2))))
    let σ : (hyperpathComplex 2 n c).RealizationCell 2 :=
      ⟨⟨{t.1.1, t.1.2.1, t.1.2.2}, σ_mem⟩, card_three_of_orderedFaceTriple t⟩
    let hlin := isLinearHyperpathFace_of_realizationCell (by omega) σ
    have hz_eq : specialVertex hlin = t.1.2.2 := by
      apply specialVertex_eq hc1 hlin
      have hsum3 : ∑ w ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset (ZMod n)), w =
          t.1.1 + t.1.2.1 + t.1.2.2 := by
        rw [Finset.sum_insert (by simp [ne_of_lt t.2.1, t.2.2.1]),
          Finset.sum_pair t.2.2.2.1, add_assoc]
      change (c - 1) * t.1.2.2 + ∑ w ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset (ZMod n)), w = 0
      rw [hsum3]; linear_combination t.2.2.2.2
    have hrest : σ.1.1.erase (specialVertex hlin) =
        ({t.1.1, t.1.2.1} : Finset (ZMod n)) := by
      rw [hz_eq]
      change ({t.1.1, t.1.2.1, t.1.2.2} : Finset (ZMod n)).erase t.1.2.2 = {t.1.1, t.1.2.1}
      ext w
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by
          rintro ⟨hwz, rfl | rfl | rfl⟩
          exacts [Or.inl rfl, Or.inr rfl, False.elim (hwz rfl)],
        by
          rintro (rfl | rfl)
          exacts [⟨t.2.2.1, Or.inl rfl⟩, ⟨t.2.2.2.1, Or.inr (Or.inl rfl)⟩]⟩
    have hne : (σ.1.1.erase (specialVertex hlin)).Nonempty := by
      rw [hrest]; simp
    have hmin : (σ.1.1.erase (specialVertex hlin)).min' hne = t.1.1 :=
      le_antisymm (Finset.min'_le _ _ (by rw [hrest]; simp))
        (Finset.le_min' _ _ _ fun w hw ↦ by
          rw [hrest, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> [exact le_rfl; exact le_of_lt t.2.1])
    have hmax : (σ.1.1.erase (specialVertex hlin)).max' hne = t.1.2.1 :=
      le_antisymm (Finset.max'_le _ _ _ fun w hw ↦ by
        rw [hrest, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> [exact le_of_lt t.2.1; exact le_rfl])
        (Finset.le_max' _ _ (by rw [hrest]; simp))
    change (Finset.min' _ _, Finset.max' _ _, specialVertex _) = t.1
    rw [hmin, hmax, hz_eq]

/-- Orientation sign between the ordered triple `(x, y, z)` (`x < y`) of `M_{n, c}` and the
`<`-sorted orientation of `{x, y, z}` in `boundaryOperatorMatrix 2 n c`: `-1` when `x < z < y`,
and `1` otherwise. -/
def faceTripleSign {n : ℕ} [NeZero n] {c : ZMod n} (t : OrderedFaceTriple n c) : ℚ :=
  if t.1.1 < t.1.2.2 ∧ t.1.2.2 < t.1.2.1 then -1 else 1

theorem faceTripleSign_def {n : ℕ} [NeZero n] {c : ZMod n} (t : OrderedFaceTriple n c) :
    faceTripleSign t = if t.1.1 < t.1.2.2 ∧ t.1.2.2 < t.1.2.1 then -1 else 1 := rfl

theorem isUnit_faceTripleSign {n : ℕ} [NeZero n] {c : ZMod n} (t : OrderedFaceTriple n c) :
    IsUnit (faceTripleSign t) := by
  rw [faceTripleSign_def]; split_ifs <;> norm_num

private theorem vertexEmbedding_triple_zmod {K : AbstractSimplicialComplex (ZMod n)}
    (σ : K.RealizationCell 2) {a b d : ZMod n} (hab : a < b) (hbd : b < d)
    (hσ : σ.1.1 = {a, b, d}) :
    σ.vertexEmbedding 0 = a ∧ σ.vertexEmbedding 1 = b ∧ σ.vertexEmbedding 2 = d := by
  let g : Fin 3 → ZMod n := ![a, b, d]
  have hmono : StrictMono g :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> [exact hab; exact hbd]
  have hfg : ∀ i : Fin 3, ∃ j : Fin 3, σ.vertexEmbedding i = g j := fun i ↦ by
    have hmem : σ.vertexEmbedding i ∈ ({a, b, d} : Finset (ZMod n)) := by
      rw [← hσ]
      exact σ.vertexEmbedding_mem i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  let eFun : Fin 3 → Fin 3 := fun i ↦ (hfg i).choose
  have he : ∀ i : Fin 3, g (eFun i) = σ.vertexEmbedding i := fun i ↦ (hfg i).choose_spec.symm
  have hem : StrictMono eFun := fun i j hij ↦ by
    by_contra hnot
    have hgle : g (eFun j) ≤ g (eFun i) := hmono.monotone (le_of_not_gt hnot)
    rw [he, he] at hgle
    exact not_lt_of_ge hgle (σ.strictMono_vertexEmbedding hij)
  have hall : ∀ i : Fin 3, σ.vertexEmbedding i = g i := fun i ↦ by
    rw [← he i, hem.eq_id, id]
  exact ⟨hall 0, hall 1, hall 2⟩

private theorem boundaryCell_sorted_three {K : AbstractSimplicialComplex (ZMod n)}
    (σ : K.RealizationCell 2) (τ : K.RealizationCell 1) {a b d : ZMod n}
    (hab : a < b) (hbd : b < d) (hσ : σ.1.1 = {a, b, d})
    {u v : ZMod n} (huv : u < v) (hτ : τ.1.1 = {u, v}) :
    TauCeti.OrderedSimplicialChain.boundaryCell ℚ σ τ =
      (if (u, v) = (b, d) then 1 else 0) - (if (u, v) = (a, d) then 1 else 0) +
        (if (u, v) = (a, b) then 1 else 0) := by
  have had : a < d := lt_trans hab hbd
  obtain ⟨hv0, hv1, hv2⟩ := vertexEmbedding_triple_zmod σ hab hbd hσ
  have herase_iff : ∀ j : Fin 3, ∀ w : ZMod n,
      w ∈ (σ.face j).1.1 ↔ w ∈ σ.1.1 ∧ w ≠ σ.vertexEmbedding j := fun j w ↦
    (iff_of_eq (congrArg (fun s : Finset (ZMod n) ↦ w ∈ s)
      (AbstractSimplicialComplex.RealizationCell.face_val σ j))).trans
      (by rw [@Finset.mem_erase (ZMod n) LinearOrder.toDecidableEq, and_comm])
  have hf0 : (σ.face 0).1.1 = {b, d} := by
    rw [Finset.ext_iff]; intro w; rw [herase_iff 0 w, hσ, hv0]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨rfl | rfl | rfl, hw⟩; exacts [False.elim (hw rfl), Or.inl rfl, Or.inr rfl],
      by
        rintro (rfl | rfl)
        exacts [⟨Or.inr (Or.inl rfl), hab.ne'⟩, ⟨Or.inr (Or.inr rfl), had.ne'⟩]⟩
  have hf1 : (σ.face 1).1.1 = {a, d} := by
    rw [Finset.ext_iff]; intro w; rw [herase_iff 1 w, hσ, hv1]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨rfl | rfl | rfl, hw⟩; exacts [Or.inl rfl, False.elim (hw rfl), Or.inr rfl],
      by rintro (rfl | rfl); exacts [⟨Or.inl rfl, hab.ne⟩, ⟨Or.inr (Or.inr rfl), hbd.ne'⟩]⟩
  have hf2 : (σ.face 2).1.1 = {a, b} := by
    rw [Finset.ext_iff]; intro w; rw [herase_iff 2 w, hσ, hv2]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨rfl | rfl | rfl, hw⟩; exacts [Or.inl rfl, Or.inr rfl, False.elim (hw rfl)],
      by rintro (rfl | rfl); exacts [⟨Or.inl rfl, had.ne⟩, ⟨Or.inr (Or.inl rfl), hbd.ne⟩]⟩
  have hpair_iff : ∀ p q : ZMod n, p < q →
      (({u, v} : Finset (ZMod n)) = {p, q} ↔ (u, v) = (p, q)) := fun p q hpq ↦ by
    constructor
    · intro h
      have hu : u ∈ ({p, q} : Finset (ZMod n)) := h ▸ by simp
      have hv : v ∈ ({p, q} : Finset (ZMod n)) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact False.elim (huv.ne rfl)
      · rfl
      · exact False.elim (lt_asymm huv hpq)
      · exact False.elim (huv.ne rfl)
    · intro h; rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; rfl
  have hfeq0 : σ.face 0 = τ ↔ (u, v) = (b, d) := by
    rw [← hpair_iff b d hbd, ← hτ, ← hf0]
    exact ⟨fun h ↦ (congrArg (fun c' ↦ c'.1.1) h).symm,
      fun h ↦ AbstractSimplicialComplex.RealizationCell.ext h.symm⟩
  have hfeq1 : σ.face 1 = τ ↔ (u, v) = (a, d) := by
    rw [← hpair_iff a d had, ← hτ, ← hf1]
    exact ⟨fun h ↦ (congrArg (fun c' ↦ c'.1.1) h).symm,
      fun h ↦ AbstractSimplicialComplex.RealizationCell.ext h.symm⟩
  have hfeq2 : σ.face 2 = τ ↔ (u, v) = (a, b) := by
    rw [← hpair_iff a b hab, ← hτ, ← hf2]
    exact ⟨fun h ↦ (congrArg (fun c' ↦ c'.1.1) h).symm,
      fun h ↦ AbstractSimplicialComplex.RealizationCell.ext h.symm⟩
  rw [TauCeti.OrderedSimplicialChain.boundaryCell_def, Finsupp.finsetSum_apply, Fin.sum_univ_three]
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Fin.val_zero, pow_zero,
    Fin.val_one, pow_one, Fin.val_two, hfeq0, hfeq1, hfeq2]
  norm_num only
  ring

private theorem orderedPair_eq_ite_helper {n : ℕ} [NeZero n] (r : OrderedPair n)
    {p q : ZMod n} (hpq : p < q) :
    (r.1 ≠ (q, p)) ∧ ((r.1.2, r.1.1) ≠ (p, q)) ∧ ((r.1.2, r.1.1) = (q, p) ↔ r.1 = (p, q)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_,
    ⟨fun h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
      fun h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩⟩
  · have h1 : r.1.1 = q := congrArg Prod.fst h
    have h2 : r.1.2 = p := congrArg Prod.snd h
    have hr := r.2; rw [h1, h2] at hr; exact lt_asymm hr hpq
  · have h2 : r.1.2 = p := congrArg Prod.fst h
    have h1 : r.1.1 = q := congrArg Prod.snd h
    have hr := r.2; rw [h1, h2] at hr; exact lt_asymm hr hpq

private theorem ite_three_disjoint_eq_pos (P₁ P₂ P₃ : Prop) [Decidable P₁] [Decidable P₂]
    [Decidable P₃] (h12 : ¬ (P₁ ∧ P₂)) (h13 : ¬ (P₁ ∧ P₃)) (h23 : ¬ (P₂ ∧ P₃)) :
    (if P₁ then (1 : ℚ) else 0) - (if P₂ then 1 else 0) + (if P₃ then 1 else 0) =
      (if P₁ ∨ P₃ then 1 else 0) - (if P₂ then 1 else 0) := by
  by_cases h1 : P₁ <;> by_cases h2 : P₂ <;> by_cases h3 : P₃ <;> simp_all

private theorem ite_three_disjoint_eq_neg (P₁ P₂ P₃ : Prop) [Decidable P₁] [Decidable P₂]
    [Decidable P₃] (h12 : ¬ (P₁ ∧ P₃)) (h13 : ¬ (P₂ ∧ P₃)) (h23 : ¬ (P₁ ∧ P₂)) :
    (if P₁ then (1 : ℚ) else 0) - (if P₂ then 1 else 0) + (if P₃ then 1 else 0) =
      -1 * ((if P₂ then (1 : ℚ) else 0) - (if P₁ ∨ P₃ then 1 else 0)) := by
  by_cases h1 : P₁ <;> by_cases h2 : P₂ <;> by_cases h3 : P₃ <;> simp_all

private theorem boundaryOperatorMatrix_face_entry_zx {c : ZMod n} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (r : OrderedPair n) (t : OrderedFaceTriple n c) (hzx : t.1.2.2 < t.1.1) :
    boundaryOperatorMatrix 2 n c
        ((edgeEquivOrderedPair n c).symm r) ((faceEquivOrderedTriple hc1).symm t) =
      faceTripleSign t * fullDerivedMatrix n c r t := by
  classical
  have hz_eq : fullThird c (t.1.1, t.1.2.1) = t.1.2.2 := (fullThird_eq_iff hc0).mpr t.2.2.2.2
  set x := t.1.1; set y := t.1.2.1; set z := t.1.2.2
  have hxy : x < y := t.2.1; have hxz : x ≠ z := t.2.2.1; have hzy : z < y := lt_trans hzx hxy
  have h1 := orderedPair_eq_ite_helper r hxy
  have h2 := orderedPair_eq_ite_helper r hzy
  have h3 := orderedPair_eq_ite_helper r hzx
  have hσ_val : ((faceEquivOrderedTriple hc1).symm t).1.1 = {z, x, y} := by
    change ({x, y, z} : Finset (ZMod n)) = {z, x, y}
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hM : fullDerivedMatrix n c r t =
      (if r.1 = (x, y) ∨ r.1 = (z, x) then 1 else 0) - (if r.1 = (z, y) then 1 else 0) := by
    simp only [fullDerivedMatrix_apply, fullMatrix_apply, hz_eq, x, y, z,
      h2.1, h1.2.1, h2.2.2, h3.2.1, false_or, or_false]
  rw [boundaryOperatorMatrix_apply, hM, faceTripleSign_def,
    ite_eq_right (fun h : x < z ∧ z < y ↦ lt_asymm hzx h.1), one_mul]
  change TauCeti.OrderedSimplicialChain.boundaryCell ℚ
    ((faceEquivOrderedTriple hc1).symm t) ((edgeEquivOrderedPair n c).symm r) = _
  rw [boundaryCell_sorted_three _ _ hzx hxy hσ_val r.2 rfl]
  exact ite_three_disjoint_eq_pos (r.1 = (x, y)) (r.1 = (z, y)) (r.1 = (z, x))
    (fun ⟨ha, hb⟩ ↦ hxz ((Prod.ext_iff.mp ha).1.symm.trans (Prod.ext_iff.mp hb).1))
    (fun ⟨ha, hb⟩ ↦ hxz ((Prod.ext_iff.mp ha).1.symm.trans (Prod.ext_iff.mp hb).1))
    (fun ⟨ha, hb⟩ ↦ hxy.ne.symm ((Prod.ext_iff.mp ha).2.symm.trans (Prod.ext_iff.mp hb).2))

private theorem boundaryOperatorMatrix_face_entry_xzy {c : ZMod n} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (r : OrderedPair n) (t : OrderedFaceTriple n c) (hxz_lt : t.1.1 < t.1.2.2)
    (hzy : t.1.2.2 < t.1.2.1) :
    boundaryOperatorMatrix 2 n c
        ((edgeEquivOrderedPair n c).symm r) ((faceEquivOrderedTriple hc1).symm t) =
      faceTripleSign t * fullDerivedMatrix n c r t := by
  classical
  have hz_eq : fullThird c (t.1.1, t.1.2.1) = t.1.2.2 := (fullThird_eq_iff hc0).mpr t.2.2.2.2
  set x := t.1.1; set y := t.1.2.1; set z := t.1.2.2
  have hxy : x < y := t.2.1; have hxz : x ≠ z := t.2.2.1; have hyz : y ≠ z := t.2.2.2.1
  have h1 := orderedPair_eq_ite_helper r hxy
  have h2 := orderedPair_eq_ite_helper r hzy
  have h3 := orderedPair_eq_ite_helper r hxz_lt
  have hσ_val : ((faceEquivOrderedTriple hc1).symm t).1.1 = {x, z, y} := by
    change ({x, y, z} : Finset (ZMod n)) = {x, z, y}
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hM : fullDerivedMatrix n c r t =
      (if r.1 = (x, y) then 1 else 0) - (if r.1 = (z, y) ∨ r.1 = (x, z) then 1 else 0) := by
    simp only [fullDerivedMatrix_apply, fullMatrix_apply, hz_eq, x, y, z,
      h2.1, h3.1, h1.2.1, h2.2.2, h3.2.2, false_or, or_false]
  rw [boundaryOperatorMatrix_apply, hM, faceTripleSign_def,
    ite_eq_left (⟨hxz_lt, hzy⟩ : x < z ∧ z < y)]
  change TauCeti.OrderedSimplicialChain.boundaryCell ℚ
    ((faceEquivOrderedTriple hc1).symm t) ((edgeEquivOrderedPair n c).symm r) = _
  rw [boundaryCell_sorted_three _ _ hxz_lt hzy hσ_val r.2 rfl]
  exact ite_three_disjoint_eq_neg (r.1 = (z, y)) (r.1 = (x, y)) (r.1 = (x, z))
    (fun ⟨ha, hb⟩ ↦ hxz.symm ((Prod.ext_iff.mp ha).1.symm.trans (Prod.ext_iff.mp hb).1))
    (fun ⟨ha, hb⟩ ↦ hyz ((Prod.ext_iff.mp ha).2.symm.trans (Prod.ext_iff.mp hb).2))
    (fun ⟨ha, hb⟩ ↦ hxz.symm ((Prod.ext_iff.mp ha).1.symm.trans (Prod.ext_iff.mp hb).1))

private theorem boundaryOperatorMatrix_face_entry_yz {c : ZMod n} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (r : OrderedPair n) (t : OrderedFaceTriple n c) (hyz_lt : t.1.2.1 < t.1.2.2) :
    boundaryOperatorMatrix 2 n c
        ((edgeEquivOrderedPair n c).symm r) ((faceEquivOrderedTriple hc1).symm t) =
      faceTripleSign t * fullDerivedMatrix n c r t := by
  classical
  have hz_eq : fullThird c (t.1.1, t.1.2.1) = t.1.2.2 := (fullThird_eq_iff hc0).mpr t.2.2.2.2
  set x := t.1.1; set y := t.1.2.1; set z := t.1.2.2
  have hxy : x < y := t.2.1; have hyz : y ≠ z := t.2.2.2.1
  have hxz_lt : x < z := lt_trans hxy hyz_lt
  have h1 := orderedPair_eq_ite_helper r hxy
  have h2 := orderedPair_eq_ite_helper r hyz_lt
  have h3 := orderedPair_eq_ite_helper r hxz_lt
  have hσ_val : ((faceEquivOrderedTriple hc1).symm t).1.1 = {x, y, z} := rfl
  have hM : fullDerivedMatrix n c r t =
      (if r.1 = (x, y) ∨ r.1 = (y, z) then 1 else 0) - (if r.1 = (x, z) then 1 else 0) := by
    simp only [fullDerivedMatrix_apply, fullMatrix_apply, hz_eq, x, y, z,
      h3.1, h1.2.1, h2.2.1, h3.2.2, false_or, or_false]
  rw [boundaryOperatorMatrix_apply, hM, faceTripleSign_def,
    ite_eq_right (fun h : x < z ∧ z < y ↦ lt_asymm hyz_lt h.2), one_mul]
  change TauCeti.OrderedSimplicialChain.boundaryCell ℚ
    ((faceEquivOrderedTriple hc1).symm t) ((edgeEquivOrderedPair n c).symm r) = _
  rw [boundaryCell_sorted_three _ _ hxy hyz_lt hσ_val r.2 rfl]
  have heq := ite_three_disjoint_eq_pos (r.1 = (y, z)) (r.1 = (x, z)) (r.1 = (x, y))
    (fun ⟨ha, hb⟩ ↦ hxy.ne.symm ((Prod.ext_iff.mp ha).1.symm.trans (Prod.ext_iff.mp hb).1))
    (fun ⟨ha, hb⟩ ↦ hxy.ne.symm ((Prod.ext_iff.mp ha).1.symm.trans (Prod.ext_iff.mp hb).1))
    (fun ⟨ha, hb⟩ ↦ hyz.symm ((Prod.ext_iff.mp ha).2.symm.trans (Prod.ext_iff.mp hb).2))
  simpa only [or_comm (a := (r.1 = (y, z))) (b := (r.1 = (x, y)))] using heq

private theorem boundaryOperatorMatrix_face_entry (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (r : OrderedPair n) (t : OrderedFaceTriple n c) :
    boundaryOperatorMatrix 2 n c
        ((edgeEquivOrderedPair n c).symm r) ((faceEquivOrderedTriple hc1).symm t) =
      faceTripleSign t * fullDerivedMatrix n c r t := by
  rcases lt_trichotomy t.1.2.2 t.1.1 with hzx | heq_zx | hxz_lt
  · exact boundaryOperatorMatrix_face_entry_zx hc0 hc1 r t hzx
  · exact False.elim (t.2.2.1 heq_zx.symm)
  · rcases lt_trichotomy t.1.2.2 t.1.2.1 with hzy | heq_zy | hyz_lt
    · exact boundaryOperatorMatrix_face_entry_xzy hc0 hc1 r t hxz_lt hzy
    · exact False.elim (t.2.2.2.1 heq_zy.symm)
    · exact boundaryOperatorMatrix_face_entry_yz hc0 hc1 r t hyz_lt

/-- **Claim 6.2**: under the canonical edge and face bijections,
reindexing `M_{n, c}` (`fullDerivedMatrix n c`) matches `boundaryOperatorMatrix 2 n c` up to the
column orientation sign `faceTripleSign` (`-1` when `x < z < y`, `+1` otherwise). -/
theorem fullDerivedMatrix_eq_boundaryOperatorMatrix (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    (fullDerivedMatrix n c).reindex
        (edgeEquivOrderedPair n c).symm (faceEquivOrderedTriple hc1).symm =
      boundaryOperatorMatrix 2 n c *
        Matrix.diagonal (fun σ ↦ faceTripleSign (faceEquivOrderedTriple hc1 σ)) := by
  ext τ σ
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.mul_diagonal]
  have h := boundaryOperatorMatrix_face_entry hc0 hc1
    (edgeEquivOrderedPair n c τ) (faceEquivOrderedTriple hc1 σ)
  simp only [Equiv.symm_apply_apply] at h
  have hsq : faceTripleSign (faceEquivOrderedTriple hc1 σ) *
      faceTripleSign (faceEquivOrderedTriple hc1 σ) = 1 := by
    rw [faceTripleSign_def]; split_ifs <;> norm_num
  rw [h, mul_assoc, mul_comm (fullDerivedMatrix n c _ _), ← mul_assoc, hsq, one_mul]

/-- Rank equality `rank(M_{n, c}) = rank(A_{n, c})` (Claim 6.2). -/
theorem rank_fullDerivedMatrix_eq (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    (fullDerivedMatrix n c).rank =
      (boundaryOperatorMatrix 2 n c).rank := by
  classical
  have hre := congrArg Matrix.rank (fullDerivedMatrix_eq_boundaryOperatorMatrix hc0 hc1)
  rw [Matrix.rank_reindex] at hre
  rw [hre]
  refine Matrix.rank_mul_eq_left_of_isUnit_det _ _ ?_
  rw [Matrix.det_diagonal, IsUnit.prod_iff]
  intro σ _
  exact isUnit_faceTripleSign _

end BoundaryMatch

end BoundaryReconstruction

end Papers.arxiv_2011_09936
