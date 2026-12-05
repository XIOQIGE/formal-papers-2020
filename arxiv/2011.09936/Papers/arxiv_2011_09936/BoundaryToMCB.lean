module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Dahari, Nati Linial, "Hyperpaths", arXiv:2011.09936 (arXiv:2011.09936v1),
https://arxiv.org/abs/2011.09936. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_09936.CirculantBlockMethod
public import Papers.arxiv_2011_09936.FullMatrixTransfer
public import Papers.arxiv_2011_09936.NumberTheory

/-!
# Reduction of the Boundary Matrix `A_{n, c}` to MCB Form `S_{n, c}`

Formalizes Section 3.2 (From `A` to MCB) of Amir Dahari and Nati Linial,
*Hyperpaths* (`arXiv:2011.09936v1`):

1. **Non-star reduction & multiplicative orbit decomposition**:
   - Star-edge deletion `{0, k}` (`k ∈ 𝔽_n^*`) preserves the rank of `boundaryOperatorMatrix 2 n c`
     (`rank_nonStarBoundary_eq`).
   - Non-star edges decompose into `h = (n - 1) / 2` antipodal edges `u • {1, -1}` and
     `t = (n - 3) / 2` regular `(ZMod n)ˣ`-orbits `u • {1, rowLeader lam α}`
     (`nonStarEdgeEquiv`).
   - The `2`-faces decompose into `h` antipodal `2`-faces `u • {1, -1, 0}` (`specialVertex = 0`)
     and `t` regular `(ZMod n)ˣ`-orbits `u • {1, colLeader ..., colLeaderZ ...}`, consisting of
     `t - 1` nonzero column leaders omitting the leader of `-(c + 1)⁻¹` plus the unique orbit
     represented by `{1, 0, -c⁻¹}` (`twoFaceOrbitEquiv`).

## Main declarations

- `Papers.arxiv_2011_09936.faceThirdOfOne`,
  `Papers.arxiv_2011_09936.NonStarEdge`,
  `Papers.arxiv_2011_09936.nonStarBoundaryMatrix`,
  `Papers.arxiv_2011_09936.rank_nonStarBoundary_eq`.
- `Papers.arxiv_2011_09936.rowLeader`,
  `Papers.arxiv_2011_09936.orbitLeader`,
  `Papers.arxiv_2011_09936.excludedLeaderIdx`,
  `Papers.arxiv_2011_09936.colLeader`,
  `Papers.arxiv_2011_09936.colLeaderZ`,
  `Papers.arxiv_2011_09936.nonStarEdgeEquiv`,
  `Papers.arxiv_2011_09936.twoFaceOrbitEquiv`.

## Source correspondence

- `arXiv:2011.09936v1`, Section 3.2 (lines 484–594):
  `rank_nonStarBoundary_eq`, `nonStarEdgeEquiv`, `twoFaceOrbitEquiv`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped Papers.arxiv_2011_09936 BigOperators Matrix

namespace Papers.arxiv_2011_09936

/-! ### 1. Prime-field parameters and star-row elimination on `A_{n, c}` -/

section Parameters

lemma odd_prime_five_le {n : ℕ} [Fact n.Prime] {c : ZMod n}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) :
    5 ≤ n := by
  have hp := (Fact.out : n.Prime)
  have h2le := hp.two_le
  have hne2 : n ≠ 2 := by
    rintro rfl
    have hval : c.val = 0 ∨ c.val = 1 := by
      have hlt : c.val < 2 := c.val_lt
      omega
    rcases hval with h | h
    · exact hc0 (by rw [← ZMod.natCast_zmod_val c, h]; rfl)
    · exact hc1 (by rw [← ZMod.natCast_zmod_val c, h]; rfl)
  have hne3 : n ≠ 3 := by
    rintro rfl
    have hval : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by
      have hlt : c.val < 3 := c.val_lt
      omega
    rcases hval with h | h | h
    · exact hc0 (by rw [← ZMod.natCast_zmod_val c, h]; rfl)
    · exact hc1 (by rw [← ZMod.natCast_zmod_val c, h]; rfl)
    · exact hc_neg1 (by rw [← ZMod.natCast_zmod_val c, h]; rfl)
  have hodd : Odd n := hp.odd_of_ne_two hne2
  obtain ⟨k, rfl⟩ := hodd
  have hgt : 3 < 2 * k + 1 := lt_of_le_of_ne (by omega) hne3.symm
  omega

private lemma two_lt_of_five_le {n : ℕ} (hn5 : 5 ≤ n) : 2 < n := by omega

private lemma half_sub_one_pos {n : ℕ} (hn5 : 5 ≤ n) : 0 < (n - 1) / 2 := by omega

private lemma block_count_pos {n : ℕ} (hn5 : 5 ≤ n) : 0 < (n - 3) / 2 := by omega

lemma two_mul_half_sub_one {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) :
    2 * ((n - 1) / 2) = n - 1 := by
  have hodd := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  obtain ⟨k, rfl⟩ := hodd
  omega

lemma two_mul_block_count_add_two {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) :
    2 * ((n - 3) / 2) + 2 = n - 1 := by
  have hodd := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  obtain ⟨k, rfl⟩ := hodd
  omega

lemma neg_one_units_ne_one {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) :
    (-1 : (ZMod n)ˣ) ≠ 1 := by
  intro h
  have hval : (-1 : ZMod n) = 1 := congrArg Units.val h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by linear_combination -hval
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

lemma two_zmod_ne_zero {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h0
  have h0' : ((2 : ℕ) : ZMod n) = 0 := by simpa using h0
  have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h0'
  exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)

/-- Auxiliary third vertex `z = -(1 + y) / c` solving `1 + y + c * z = 0` in `𝔽_n`. -/
def faceThirdOfOne {n : ℕ} (c y : ZMod n) : ZMod n := -(1 + y) * c⁻¹

theorem faceThirdOfOne_def {n : ℕ} (c y : ZMod n) :
    faceThirdOfOne c y = -(1 + y) * c⁻¹ := rfl

@[simp, grind =]
theorem mul_faceThirdOfOne_add {n : ℕ} [Fact n.Prime] {c : ZMod n} (hc0 : c ≠ 0) (y : ZMod n) :
    1 + y + c * faceThirdOfOne c y = 0 := by
  rw [faceThirdOfOne_def]
  calc 1 + y + c * (-(1 + y) * c⁻¹) = (1 + y) * (1 - c * c⁻¹) := by ring
    _ = 0 := by rw [mul_inv_cancel₀ hc0, sub_self, mul_zero]

theorem faceThirdOfOne_eq_iff {n : ℕ} [Fact n.Prime] {c : ZMod n} (hc0 : c ≠ 0) (y z : ZMod n) :
    faceThirdOfOne c y = z ↔ 1 + y + c * z = 0 := by
  constructor
  · rintro rfl; exact mul_faceThirdOfOne_add hc0 y
  · intro h
    rw [faceThirdOfOne_def]
    have hcz : c * z = -(1 + y) := by linear_combination h
    calc -(1 + y) * c⁻¹ = (c * z) * c⁻¹ := by rw [hcz]
      _ = z * (c * c⁻¹) := by ring
      _ = z := by rw [mul_inv_cancel₀ hc0, mul_one]

theorem faceThirdOfOne_zero {n : ℕ} (c : ZMod n) : faceThirdOfOne c 0 = -c⁻¹ := by
  simp [faceThirdOfOne_def]

theorem faceThirdOfOne_neg_one {n : ℕ} (c : ZMod n) : faceThirdOfOne c (-1) = 0 := by
  simp [faceThirdOfOne_def]

lemma faceThirdOfOne_ne_one_and_self {n : ℕ} [Fact n.Prime] {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) {y : ZMod n} (hy_bad1 : y ≠ -c - 1)
    (hy_bad2 : y ≠ -(c + 1)⁻¹) :
    faceThirdOfOne c y ≠ 1 ∧ faceThirdOfOne c y ≠ y := by
  constructor
  · intro h
    have hs := (faceThirdOfOne_eq_iff hc0 y 1).mp h
    exact hy_bad1 (by linear_combination hs)
  · intro h
    have hs := (faceThirdOfOne_eq_iff hc0 y y).mp h
    have hc1 : c + 1 ≠ 0 := fun h0 ↦ hc_neg1 (by linear_combination h0)
    have hmul : (c + 1) * y = -1 := by linear_combination hs
    apply hy_bad2
    calc y = (c + 1)⁻¹ * ((c + 1) * y) := by rw [← mul_assoc, inv_mul_cancel₀ hc1, one_mul]
      _ = -(c + 1)⁻¹ := by rw [hmul]; ring

lemma faceThirdOfOne_ne_zero {n : ℕ} [Fact n.Prime] {c : ZMod n} (hc0 : c ≠ 0) {y : ZMod n}
    (hy_neg1 : y ≠ -1) : faceThirdOfOne c y ≠ 0 := by
  intro h
  have hs := (faceThirdOfOne_eq_iff hc0 y 0).mp h
  exact hy_neg1 (by linear_combination hs)

end Parameters

/-! ### 2. Non-star boundary matrix rank preservation (`L487`) -/

section NonStarBoundary

/-- Non-star `1`-cells (edges `{u, v}` with `0 ∉ {u, v}`) of `X_{2, n, c}`. -/
abbrev NonStarEdge (n : ℕ) (c : ZMod n) : Type :=
  {τ : (hyperpathComplex 2 n c).RealizationCell 1 //
    (0 : ZMod n) ∉ τ.1.1}

/-- The `C(n - 1, 2) × C(n - 1, 2)` submatrix of `A_{n, c}` obtained by deleting all `n - 1` star
rows `{0, k}` (`k ∈ 𝔽_n^*`). -/
noncomputable def nonStarBoundaryMatrix (n : ℕ) [NeZero n] (c : ZMod n) :
    Matrix (NonStarEdge n c) ((hyperpathComplex 2 n c).RealizationCell 2)
      ℚ :=
  (boundaryOperatorMatrix 2 n c).submatrix Subtype.val id

theorem nonStarBoundaryMatrix_def (n : ℕ) [NeZero n] (c : ZMod n) :
    nonStarBoundaryMatrix n c =
      (boundaryOperatorMatrix 2 n c).submatrix Subtype.val id := rfl

@[simp, grind =]
theorem nonStarBoundaryMatrix_apply (n : ℕ) [NeZero n] (c : ZMod n) (τ : NonStarEdge n c)
    (σ : (hyperpathComplex 2 n c).RealizationCell 2) :
    nonStarBoundaryMatrix n c τ σ =
      boundaryOperatorMatrix 2 n c τ.1 σ := rfl

private noncomputable def nonStarPairEquivEdge {n : ℕ} [NeZero n] (c : ZMod n) :
    NonStarOrderedPair n ≃ NonStarEdge n c where
  toFun p := ⟨(edgeEquivOrderedPair n c).symm ⟨p.1, p.2.2⟩, by
    rw [edgeEquivOrderedPair_symm_val]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨p.2.1.ne, (lt_trans p.2.1 p.2.2).ne⟩⟩
  invFun τ :=
    let p := edgeEquivOrderedPair n c τ.1
    ⟨p.1, by
      have hp_val : ({p.1.1, p.1.2} : Finset (ZMod n)) = τ.1.1 :=
        congrArg (fun x :
            (hyperpathComplex 2 n c).RealizationCell 1 ↦ x.1.1)
          ((edgeEquivOrderedPair n c).symm_apply_apply τ.1)
      have hp0 : p.1.1 ≠ 0 := fun h0 ↦ τ.2 (hp_val ▸ h0 ▸ by simp)
      have hle : (0 : ZMod n) ≤ p.1.1 := by
        rw [zmod_le_iff_val_le, ZMod.val_zero]; exact Nat.zero_le _
      exact ⟨lt_of_le_of_ne hle hp0.symm, p.2⟩⟩
  left_inv p := by
    apply Subtype.ext
    change ((edgeEquivOrderedPair n c) ((edgeEquivOrderedPair n c).symm ⟨p.1, p.2.2⟩)).1 = p.1
    rw [Equiv.apply_symm_apply]
  right_inv τ := by
    apply Subtype.ext
    exact (edgeEquivOrderedPair n c).symm_apply_apply τ.1

private theorem nonStarBoundary_entry_eq_nonStarDerived {n : ℕ} [Fact n.Prime] {c : ZMod n}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (p : NonStarOrderedPair n) (t : OrderedFaceTriple n c) :
    nonStarBoundaryMatrix n c (nonStarPairEquivEdge c p) ((faceEquivOrderedTriple hc1).symm t) =
      nonStarDerivedMatrix n c p t * faceTripleSign t := by
  have heqv := congrArg
    (fun M : Matrix ((hyperpathComplex 2 n c).RealizationCell 1)
        ((hyperpathComplex 2 n c).RealizationCell 2) ℚ ↦
      M ((edgeEquivOrderedPair n c).symm ⟨p.1, p.2.2⟩) ((faceEquivOrderedTriple hc1).symm t))
    (fullDerivedMatrix_eq_boundaryOperatorMatrix hc0 hc1)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Matrix.mul_diagonal] at heqv
  have hsq : faceTripleSign t * faceTripleSign t = 1 := by
    rw [faceTripleSign_def]; split_ifs <;> norm_num
  have h1 : (nonStarPairEquivEdge c p).1 = (edgeEquivOrderedPair n c).symm ⟨p.1, p.2.2⟩ := rfl
  rw [nonStarBoundaryMatrix_apply, h1]
  have heqv' := congrArg (· * faceTripleSign t) heqv
  rw [mul_assoc, hsq, mul_one] at heqv'
  rw [← heqv']
  rfl

/-- Deleting the `n - 1` star rows `{0, k}` preserves the rank of the rational boundary matrix
`boundaryOperatorMatrix 2 n c` (Section 3.2, line 487). -/
theorem rank_nonStarBoundary_eq {n : ℕ} [Fact n.Prime] {c : ZMod n}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg2 : c ≠ -2) :
    (nonStarBoundaryMatrix n c).rank =
      (boundaryOperatorMatrix 2 n c).rank := by
  classical
  have hmat :
      (nonStarBoundaryMatrix n c).reindex (nonStarPairEquivEdge c).symm
          (faceEquivOrderedTriple hc1) =
        nonStarDerivedMatrix n c *
          Matrix.diagonal (fun t : OrderedFaceTriple n c ↦ faceTripleSign t) := by
    ext p t
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.mul_diagonal]
    exact nonStarBoundary_entry_eq_nonStarDerived hc0 hc1 p t
  have hdet : IsUnit (Matrix.diagonal (fun t : OrderedFaceTriple n c ↦ faceTripleSign t)).det := by
    rw [Matrix.det_diagonal, IsUnit.prod_iff]
    intro t _
    exact isUnit_faceTripleSign t
  have hr := congrArg Matrix.rank hmat
  rw [Matrix.rank_reindex, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet,
    rank_nonStarDerivedMatrix_eq_fullDerivedMatrix hc0 hc_neg2,
    rank_fullDerivedMatrix_eq hc0 hc1] at hr
  exact hr

theorem card_nonStarEdge {n : ℕ} [NeZero n] (c : ZMod n) :
    Fintype.card (NonStarEdge n c) = (n - 1).choose 2 := by
  rw [Fintype.card_congr (nonStarPairEquivEdge c).symm, card_nonStarOrderedPair]

end NonStarBoundary

/-! ### 3. Multiplicative orbit decomposition and leaders (`L495–512`) -/

section OrbitDecomposition

/-- Two antipodal vertex pairs `{u, -u}` and `{v, -v}` coincide iff `u = v` or `u = -v`. -/
lemma antipodal_unit_pair_eq_iff {n : ℕ} [Fact n.Prime] (u v : (ZMod n)ˣ) :
    (({(u : ZMod n), -(u : ZMod n)} : Finset (ZMod n)) = {(v : ZMod n), -(v : ZMod n)}) ↔
      u = v ∨ u = -v := by
  constructor
  · intro h
    have hu : (u : ZMod n) ∈ ({(v : ZMod n), -(v : ZMod n)} : Finset (ZMod n)) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h1 | h1
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext h1)
  · rintro (rfl | rfl)
    · rfl
    · ext x; simp only [Units.val_neg, neg_neg, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Unit power `lam ^ α` for `0 ≤ α < (n - 1) / 2`, parametrizing the `h = (n - 1) / 2` antipodal
pairs `{u, -u}` and antipodal `2`-faces `{u, -u, 0}` without repetition. -/
def unitHalfPow {n : ℕ} (lam : (ZMod n)ˣ) (α : Fin ((n - 1) / 2)) : (ZMod n)ˣ :=
  lam ^ (α : ℕ)

theorem unitHalfPow_def {n : ℕ} (lam : (ZMod n)ˣ) (α : Fin ((n - 1) / 2)) :
    unitHalfPow lam α = lam ^ (α : ℕ) := rfl

/-- Injectivity up to negation of `unitHalfPow lam` on `Fin ((n - 1) / 2)`. -/
lemma unitHalfPow_inj {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) :
    ∀ α β : Fin ((n - 1) / 2),
      unitHalfPow lam α = unitHalfPow lam β ∨
      unitHalfPow lam α = -unitHalfPow lam β → α = β := by
  intro α β h
  have hneg : (-1 : (ZMod n)ˣ) = lam ^ ((n - 1) / 2) :=
    (pow_dlog hlam (-1)).symm.trans (by rw [dlog_neg_one (two_lt_of_five_le hn5) hlam])
  have hn1 : n - 1 = 2 * ((n - 1) / 2) := (two_mul_half_sub_one hn5).symm
  rcases h with heq | hneq
  · have hd := congrArg (dlog hlam) heq
    rw [unitHalfPow_def, unitHalfPow_def, dlog_pow, dlog_pow,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hd
    exact Fin.ext hd
  · have heq2 : lam ^ (α : ℕ) = lam ^ ((β : ℕ) + (n - 1) / 2) := by
      rw [pow_add, ← hneg]
      change unitHalfPow lam α = unitHalfPow lam β * -1
      rw [hneq, mul_neg_one]
    have hd := congrArg (dlog hlam) heq2
    rw [dlog_pow, dlog_pow, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hd
    omega

/-- **Row leader** `x_α := lam ^ (α + 1)` for `α : Fin ((n - 3) / 2)`. Since
`1 ≤ α + 1 ≤ (n - 3) / 2 < (n + 1) / 2 ≤ log(x_α⁻¹)`, `x_α` is always the canonical representative
of `{x_α, x_α⁻¹}` with smaller discrete logarithm. -/
def rowLeader {n : ℕ} (lam : (ZMod n)ˣ) (α : Fin ((n - 3) / 2)) : (ZMod n)ˣ :=
  lam ^ ((α : ℕ) + 1)

theorem rowLeader_def {n : ℕ} (lam : (ZMod n)ˣ) (α : Fin ((n - 3) / 2)) :
    rowLeader lam α = lam ^ ((α : ℕ) + 1) := rfl

@[simp, grind =]
theorem dlog_rowLeader {n : ℕ} [Fact n.Prime] {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (α : Fin ((n - 3) / 2)) :
    dlog hlam (rowLeader lam α) = (α : ℕ) + 1 := by
  have hn1 : (α : ℕ) + 1 < n - 1 := by omega
  rw [rowLeader_def, dlog_pow, Nat.mod_eq_of_lt hn1]

@[grind =]
theorem dlog_rowLeader_inv {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (α : Fin ((n - 3) / 2)) :
    dlog hlam (rowLeader lam α)⁻¹ = n - 1 - ((α : ℕ) + 1) := by
  rw [dlog_inv, dlog_rowLeader hlam α]
  have hlt : n - 1 - ((α : ℕ) + 1) < n - 1 := by omega
  exact Nat.mod_eq_of_lt hlt

/-- Every row leader `rowLeader lam α` has strictly smaller discrete logarithm than its inverse. -/
lemma dlog_rowLeader_lt_inv {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (α : Fin ((n - 3) / 2)) :
    dlog hlam (rowLeader lam α) < dlog hlam (rowLeader lam α)⁻¹ := by
  have hn1 : n - 1 = 2 * ((n - 3) / 2) + 2 := (two_mul_block_count_add_two hn5).symm
  rw [dlog_rowLeader hlam α, dlog_rowLeader_inv hn5 hlam α]
  omega

/-- Injectivity of `rowLeader lam` on `Fin ((n - 3) / 2)`. -/
lemma rowLeader_injective {n : ℕ} [Fact n.Prime] {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) : Function.Injective (rowLeader lam) := by
  intro α₁ α₂ h
  have hd := congrArg (dlog hlam) h
  rw [dlog_rowLeader hlam α₁, dlog_rowLeader hlam α₂] at hd
  exact Fin.ext (by omega)

/-- Every row leader `rowLeader lam α` is distinct from `1`. -/
lemma rowLeader_ne_one {n : ℕ} [Fact n.Prime] {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (α : Fin ((n - 3) / 2)) :
    rowLeader lam α ≠ 1 := by
  intro h
  have hd := congrArg (dlog hlam) h
  rw [dlog_rowLeader hlam α, dlog_one hlam] at hd
  omega

/-- Every row leader `rowLeader lam α` is distinct from `-1`. -/
lemma rowLeader_ne_neg_one {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (α : Fin ((n - 3) / 2)) :
    rowLeader lam α ≠ -1 := by
  intro h
  have hd := congrArg (dlog hlam) h
  have hn1 : n - 1 = 2 * ((n - 3) / 2) + 2 := (two_mul_block_count_add_two hn5).symm
  rw [dlog_rowLeader hlam α, dlog_neg_one (two_lt_of_five_le hn5) hlam] at hd
  omega

/-- No row leader equals the inverse of any row leader. -/
lemma rowLeader_ne_inv {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (α β : Fin ((n - 3) / 2)) :
    rowLeader lam α ≠ (rowLeader lam β)⁻¹ := by
  intro h
  have hd := congrArg (dlog hlam) h
  have hn1 : n - 1 = 2 * ((n - 3) / 2) + 2 := (two_mul_block_count_add_two hn5).symm
  rw [dlog_rowLeader hlam α, dlog_rowLeader_inv hn5 hlam β] at hd
  omega

/-- Canonical leader of the orbit `{u, u⁻¹}` (`u ∉ {1, -1}`): picks `u` if `log(u) ≤ log(u⁻¹)`
and `u⁻¹` otherwise. -/
noncomputable def orbitLeader {n : ℕ} [Fact n.Prime] {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (u : (ZMod n)ˣ) : (ZMod n)ˣ :=
  if dlog hlam u ≤ dlog hlam u⁻¹ then u else u⁻¹

theorem orbitLeader_def {n : ℕ} [Fact n.Prime] {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (u : (ZMod n)ˣ) :
    orbitLeader hlam u = if dlog hlam u ≤ dlog hlam u⁻¹ then u else u⁻¹ := rfl

/-- Orbit leader is invariant under inversion for `u ∉ {1, -1}`. -/
lemma orbitLeader_inv {n : ℕ} [Fact n.Prime] {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) {u : (ZMod n)ˣ} (hu1 : u ≠ 1) (huneg : u ≠ -1) :
    orbitLeader hlam u⁻¹ = orbitLeader hlam u := by
  have hne : dlog hlam u ≠ dlog hlam u⁻¹ := by
    intro heq
    have hinv := dlog_injective hlam heq
    have hsq : u ^ 2 = 1 := by
      rw [pow_two]
      calc u * u = u * u⁻¹ := by rw [← hinv]
        _ = 1 := mul_inv_cancel u
    rcases (sq_eq_one_iff.mp (congrArg Units.val hsq)) with h | h
    · exact hu1 (Units.ext h)
    · exact huneg (Units.ext h)
  rw [orbitLeader_def, orbitLeader_def, inv_inv]
  by_cases h : dlog hlam u ≤ dlog hlam u⁻¹
  · have hnot : ¬ dlog hlam u⁻¹ ≤ dlog hlam u := fun h' ↦ hne (le_antisymm h h')
    rw [ite_eq_left h, ite_eq_right hnot]
  · have h' : dlog hlam u⁻¹ ≤ dlog hlam u := le_of_not_ge h
    rw [ite_eq_right h, ite_eq_left h']

/-- Every `u ∉ {1, -1}` in `(ZMod n)ˣ` belongs to `{rowLeader lam α, (rowLeader lam α)⁻¹}` for a
unique index `α`. -/
lemma exists_rowLeader_of_unit {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) {u : (ZMod n)ˣ} (hu1 : u ≠ 1) (huneg : u ≠ -1) :
    ∃! α : Fin ((n - 3) / 2), u = rowLeader lam α ∨ u = (rowLeader lam α)⁻¹ := by
  have hodd : Odd n := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  have hsub : n - 1 = 2 * ((n - 3) / 2) + 2 := by obtain ⟨k, rfl⟩ := hodd; omega
  have hlt : dlog hlam u < n - 1 := dlog_lt hlam u
  have hd0 : dlog hlam u ≠ 0 := fun h0 ↦ hu1 (dlog_injective hlam (h0.trans (dlog_one hlam).symm))
  have hd_half : dlog hlam u ≠ (n - 1) / 2 := fun h0 ↦
    huneg (dlog_injective hlam (h0.trans (dlog_neg_one (two_lt_of_five_le hn5) hlam).symm))
  have hhalf_eq : (n - 1) / 2 = (n - 3) / 2 + 1 := by obtain ⟨k, rfl⟩ := hodd; omega
  by_cases hsmall : dlog hlam u ≤ (n - 3) / 2
  · refine ⟨⟨dlog hlam u - 1, by omega⟩, Or.inl ?_, ?_⟩
    · rw [rowLeader_def]; change u = lam ^ (dlog hlam u - 1 + 1)
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd0)), pow_dlog]
    · intro β hβ
      have hβ_lt : (β : ℕ) < (n - 3) / 2 := β.isLt
      rcases hβ with h1 | h1
      · have hd := congrArg (dlog hlam) h1
        rw [dlog_rowLeader hlam β] at hd
        exact Fin.ext (by dsimp only; omega)
      · have hd := congrArg (dlog hlam) h1
        rw [dlog_rowLeader_inv hn5 hlam β] at hd
        omega
  · have hbig : (n - 1) / 2 < dlog hlam u := by omega
    refine ⟨⟨n - 1 - dlog hlam u - 1, by omega⟩, Or.inr ?_, ?_⟩
    · rw [rowLeader_def]
      have hexp : n - 1 - dlog hlam u - 1 + 1 = n - 1 - dlog hlam u := by omega
      change u = (lam ^ (n - 1 - dlog hlam u - 1 + 1))⁻¹
      rw [hexp]
      apply eq_inv_of_mul_eq_one_right
      calc lam ^ (n - 1 - dlog hlam u) * u
          = lam ^ (n - 1 - dlog hlam u) * lam ^ dlog hlam u := by rw [pow_dlog hlam u]
        _ = lam ^ (n - 1 - dlog hlam u + dlog hlam u) := (pow_add _ _ _).symm
        _ = lam ^ (n - 1) := by rw [Nat.sub_add_cancel hlt.le]
        _ = 1 := by rw [← hlam, pow_orderOf_eq_one]
    · intro β hβ
      have hβ_lt : (β : ℕ) < (n - 3) / 2 := β.isLt
      rcases hβ with h1 | h1
      · have hd := congrArg (dlog hlam) h1
        rw [dlog_rowLeader hlam β] at hd
        omega
      · have hd := congrArg (dlog hlam) h1
        rw [dlog_rowLeader_inv hn5 hlam β] at hd
        exact Fin.ext (by dsimp only; omega)

/-- For every `u ∉ {1, -1}`, `orbitLeader hlam u` equals `rowLeader lam α` for a unique `α`. -/
lemma rowLeader_of_orbitLeader {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) {u : (ZMod n)ˣ} (hu1 : u ≠ 1) (huneg : u ≠ -1) :
    ∃! α : Fin ((n - 3) / 2), orbitLeader hlam u = rowLeader lam α := by
  obtain ⟨α, hα, _⟩ := exists_rowLeader_of_unit hn5 hlam hu1 huneg
  have horb : orbitLeader hlam u = rowLeader lam α := by
    have hlt := dlog_rowLeader_lt_inv hn5 hlam α
    rcases hα with rfl | rfl
    · rw [orbitLeader_def, ite_eq_left hlt.le]
    · rw [orbitLeader_inv hlam (rowLeader_ne_one hlam α) (rowLeader_ne_neg_one hn5 hlam α),
        orbitLeader_def, ite_eq_left hlt.le]
  exact ⟨α, horb, fun β hβ ↦ rowLeader_injective hlam (hβ.symm.trans horb)⟩

/-- Index set of non-star edges decomposed into `h = (n - 1) / 2` antipodal edges `Sum.inl α` and
`t * (n - 1)` regular-orbit edges `Sum.inr (α, i)` representing `lam ^ i • {1, rowLeader lam α}`. -/
noncomputable def nonStarEdgeEquiv {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) (c : ZMod n)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) :
    Fin ((n - 1) / 2) ⊕ (Fin ((n - 3) / 2) × Fin (n - 1)) ≃ NonStarEdge n c :=
  let antipodal : Fin ((n - 1) / 2) → NonStarEdge n c := fun α ↦
    let u := unitHalfPow lam α
    have hne : (u : ZMod n) ≠ -(u : ZMod n) := by
      intro h
      have h2 : (2 : ZMod n) * (u : ZMod n) = 0 := by linear_combination h
      exact u.ne_zero ((mul_eq_zero.mp h2).resolve_left (two_zmod_ne_zero hn5))
    have hcard : ({(u : ZMod n), -(u : ZMod n)} : Finset (ZMod n)).card = 2 :=
      Finset.card_pair hne
    ⟨⟨⟨{(u : ZMod n), -(u : ZMod n)},
        (mem_hyperpathComplex_iff_of_pos (by omega)).mpr
          ⟨by simp, Or.inl (by omega)⟩⟩, hcard⟩, by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨u.ne_zero.symm, (neg_ne_zero.mpr u.ne_zero).symm⟩⟩
  let reg : Fin ((n - 3) / 2) × Fin (n - 1) → NonStarEdge n c := fun ⟨α, i⟩ ↦
    let u := lam ^ (i : ℕ)
    let x := rowLeader lam α
    have hne : (u : ZMod n) ≠ (u : ZMod n) * (x : ZMod n) := by
      intro h
      have h1 : (1 : ZMod n) = (x : ZMod n) := u.mul_right_inj.mp (by simpa using h)
      exact rowLeader_ne_one hlam α (Units.ext h1.symm)
    have hcard : ({(u : ZMod n), (u : ZMod n) * (x : ZMod n)} : Finset (ZMod n)).card = 2 :=
      Finset.card_pair hne
    ⟨⟨⟨{(u : ZMod n), (u : ZMod n) * (x : ZMod n)},
        (mem_hyperpathComplex_iff_of_pos (by omega)).mpr
          ⟨by simp, Or.inl (by omega)⟩⟩, hcard⟩, by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨u.ne_zero.symm, (mul_ne_zero u.ne_zero x.ne_zero).symm⟩⟩
  let toFun : Fin ((n - 1) / 2) ⊕ (Fin ((n - 3) / 2) × Fin (n - 1)) → NonStarEdge n c :=
    Sum.elim antipodal reg
  have hanti_eq : ∀ α β : Fin ((n - 1) / 2), antipodal α = antipodal β → α = β := fun α β h ↦ by
    have hv : ({(unitHalfPow lam α : ZMod n), -(unitHalfPow lam α : ZMod n)} :
        Finset (ZMod n)) =
        {(unitHalfPow lam β : ZMod n), -(unitHalfPow lam β : ZMod n)} :=
      congrArg (fun τ : NonStarEdge n c ↦ τ.1.1.1) h
    exact unitHalfPow_inj hn5 hlam α β ((antipodal_unit_pair_eq_iff _ _).mp hv)
  have hreg_disj_anti : ∀ (α : Fin ((n - 1) / 2)) (p : Fin ((n - 3) / 2) × Fin (n - 1)),
      antipodal α ≠ reg p := fun α ⟨β, i⟩ h ↦ by
    have hv : ({(unitHalfPow lam α : ZMod n), -(unitHalfPow lam α : ZMod n)} :
        Finset (ZMod n)) =
        {((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n),
          ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam β : ZMod n)} :=
      congrArg (fun τ : NonStarEdge n c ↦ τ.1.1.1) h
    have hm1 : ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) ∈
        ({(unitHalfPow lam α : ZMod n), -(unitHalfPow lam α : ZMod n)} :
          Finset (ZMod n)) := hv ▸ by simp
    have hm2 : ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam β : ZMod n) ∈
        ({(unitHalfPow lam α : ZMod n), -(unitHalfPow lam α : ZMod n)} :
          Finset (ZMod n)) := hv ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · have hu := h1.trans h2.symm
      have heq : (1 : ZMod n) = (rowLeader lam β : ZMod n) :=
        (lam ^ (i : ℕ)).mul_right_inj.mp (by simpa using hu)
      exact rowLeader_ne_one hlam β (Units.ext heq.symm)
    · have hu : ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam β : ZMod n) =
          -((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) := h2.trans (congrArg Neg.neg h1).symm
      have heq : (rowLeader lam β : ZMod n) = -1 :=
        (lam ^ (i : ℕ)).mul_right_inj.mp (by simpa [mul_neg_one] using hu)
      exact rowLeader_ne_neg_one hn5 hlam β (Units.ext heq)
    · have h1' : -((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) = (unitHalfPow lam α : ZMod n) := by
        linear_combination -h1
      have hu : ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam β : ZMod n) =
          -((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) := h2.trans h1'.symm
      have heq : (rowLeader lam β : ZMod n) = -1 :=
        (lam ^ (i : ℕ)).mul_right_inj.mp (by simpa [mul_neg_one] using hu)
      exact rowLeader_ne_neg_one hn5 hlam β (Units.ext heq)
    · have hu := h1.trans h2.symm
      have heq : (1 : ZMod n) = (rowLeader lam β : ZMod n) :=
        (lam ^ (i : ℕ)).mul_right_inj.mp (by simpa using hu)
      exact rowLeader_ne_one hlam β (Units.ext heq.symm)
  have hreg_inj : Function.Injective reg := fun ⟨α₁, i₁⟩ ⟨α₂, i₂⟩ h ↦ by
    have hv : ({((lam ^ (i₁ : ℕ) : (ZMod n)ˣ) : ZMod n),
          ((lam ^ (i₁ : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α₁ : ZMod n)} :
          Finset (ZMod n)) =
        {((lam ^ (i₂ : ℕ) : (ZMod n)ˣ) : ZMod n),
          ((lam ^ (i₂ : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α₂ : ZMod n)} :=
      congrArg (fun τ : NonStarEdge n c ↦ τ.1.1.1) h
    have hm1 : ((lam ^ (i₁ : ℕ) : (ZMod n)ˣ) : ZMod n) ∈
        ({((lam ^ (i₂ : ℕ) : (ZMod n)ˣ) : ZMod n),
          ((lam ^ (i₂ : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α₂ : ZMod n)} :
          Finset (ZMod n)) := hv ▸ by simp
    have hm2 : ((lam ^ (i₁ : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α₁ : ZMod n) ∈
        ({((lam ^ (i₂ : ℕ) : (ZMod n)ˣ) : ZMod n),
          ((lam ^ (i₂ : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α₂ : ZMod n)} :
          Finset (ZMod n)) := hv ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact False.elim (rowLeader_ne_one hlam α₁
        (Units.ext ((lam ^ (i₁ : ℕ)).mul_right_inj.mp (by simpa using h1.trans h2.symm)).symm))
    · have hi : lam ^ (i₁ : ℕ) = lam ^ (i₂ : ℕ) := Units.ext h1
      have hd := congrArg (dlog hlam) hi
      rw [dlog_pow, dlog_pow, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hd
      have hi_eq : i₁ = i₂ := Fin.ext hd
      subst hi_eq
      have hx : rowLeader lam α₁ = rowLeader lam α₂ :=
        Units.ext ((lam ^ (i₁ : ℕ)).mul_right_inj.mp h2)
      exact Prod.ext (rowLeader_injective hlam hx) rfl
    · have hmul1 : lam ^ (i₁ : ℕ) = lam ^ (i₂ : ℕ) * rowLeader lam α₂ := Units.ext h1
      have hmul2 : lam ^ (i₁ : ℕ) * rowLeader lam α₁ = lam ^ (i₂ : ℕ) := Units.ext h2
      have hinv : rowLeader lam α₁ = (rowLeader lam α₂)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        apply mul_left_cancel (a := lam ^ (i₁ : ℕ))
        calc lam ^ (i₁ : ℕ) * (rowLeader lam α₁ * rowLeader lam α₂)
            = (lam ^ (i₁ : ℕ) * rowLeader lam α₁) * rowLeader lam α₂ := (mul_assoc _ _ _).symm
          _ = lam ^ (i₂ : ℕ) * rowLeader lam α₂ := by rw [hmul2]
          _ = lam ^ (i₁ : ℕ) := hmul1.symm
          _ = lam ^ (i₁ : ℕ) * 1 := (mul_one _).symm
      exact False.elim (rowLeader_ne_inv hn5 hlam α₁ α₂ hinv)
    · exact False.elim (rowLeader_ne_one hlam α₁
        (Units.ext ((lam ^ (i₁ : ℕ)).mul_right_inj.mp (by simpa using h1.trans h2.symm)).symm))
  have hinj : Function.Injective toFun := fun a b h ↦ by
    rcases a with α | p <;> rcases b with β | q
    · exact congrArg Sum.inl (hanti_eq α β h)
    · exact False.elim (hreg_disj_anti α q h)
    · exact False.elim (hreg_disj_anti β p h.symm)
    · exact congrArg Sum.inr (hreg_inj h)
  have hcard_eq :
      Fintype.card (Fin ((n - 1) / 2) ⊕ (Fin ((n - 3) / 2) × Fin (n - 1))) =
        Fintype.card (NonStarEdge n c) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, card_nonStarEdge]
    have hodd : Odd n := (Fact.out : n.Prime).odd_of_ne_two (by omega)
    obtain ⟨m, rfl⟩ := hodd
    have hm2 : 2 ≤ m := by omega
    have hdiv1 : (2 * m + 1 - 1) / 2 = m := by omega
    have hdiv2 : (2 * m + 1 - 3) / 2 = m - 1 := by omega
    have hm_sub : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hdiv1, hdiv2, hm_sub, Nat.choose_two_right]
    calc m + (m - 1) * (2 * m) = m * (1 + 2 * (m - 1)) := by ring
      _ = m * (2 * m - 1) := by congr 1; omega
      _ = 2 * m * (2 * m - 1) / 2 := by
        rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, hcard_eq⟩)

@[simp, grind =]
theorem nonStarEdgeEquiv_inl_val {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) (c : ZMod n)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (α : Fin ((n - 1) / 2)) :
    (nonStarEdgeEquiv hn5 c hlam (Sum.inl α)).1.1.1 =
      {((lam ^ (α : ℕ) : (ZMod n)ˣ) : ZMod n), -((lam ^ (α : ℕ) : (ZMod n)ˣ) : ZMod n)} := by
  simp only [nonStarEdgeEquiv, Equiv.ofBijective_apply, Sum.elim_inl, unitHalfPow]

@[simp, grind =]
theorem nonStarEdgeEquiv_inr_val {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) (c : ZMod n)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (α : Fin ((n - 3) / 2)) (i : Fin (n - 1)) :
    (nonStarEdgeEquiv hn5 c hlam (Sum.inr (α, i))).1.1.1 =
      {((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n),
        ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α : ZMod n)} := by
  simp only [nonStarEdgeEquiv, Equiv.ofBijective_apply, Sum.elim_inr]

/-- For `c ≠ -1` and `c ≠ -2`, `-(c + 1)⁻¹ ≠ 1` in `(ZMod n)ˣ`. -/
lemma neg_inv_add_one_ne_one {n : ℕ} [Fact n.Prime] {c : ZMod n}
    (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) :
    Units.mk0 (-(c + 1)⁻¹)
      (neg_ne_zero.mpr (inv_ne_zero (fun h ↦ hc_neg1 (by linear_combination h)))) ≠ 1 := by
  have hc1 : c + 1 ≠ 0 := fun h ↦ hc_neg1 (by linear_combination h)
  intro h
  have hv : -(c + 1 : ZMod n)⁻¹ = 1 := congrArg Units.val h
  have hmul := congrArg ((c + 1) * ·) hv
  have hneg1 : (-1 : ZMod n) = c + 1 := by
    calc (-1 : ZMod n) = -((c + 1) * (c + 1)⁻¹) := by rw [mul_inv_cancel₀ hc1]
      _ = (c + 1) * -(c + 1)⁻¹ := by ring
      _ = (c + 1) * 1 := hmul
      _ = c + 1 := mul_one _
  exact hc_neg2 (by linear_combination -hneg1)

/-- For `c ≠ 0` and `c ≠ -1`, `-(c + 1)⁻¹ ≠ -1` in `(ZMod n)ˣ`. -/
lemma neg_inv_add_one_ne_neg_one {n : ℕ} [Fact n.Prime] {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) :
    Units.mk0 (-(c + 1)⁻¹)
      (neg_ne_zero.mpr (inv_ne_zero (fun h ↦ hc_neg1 (by linear_combination h)))) ≠ -1 := by
  have hc1 : c + 1 ≠ 0 := fun h ↦ hc_neg1 (by linear_combination h)
  intro h
  have hv : -(c + 1 : ZMod n)⁻¹ = -1 := congrArg Units.val h
  have hmul := congrArg ((c + 1) * ·) hv
  have hneg1 : (-1 : ZMod n) = -(c + 1) := by
    calc (-1 : ZMod n) = -((c + 1) * (c + 1)⁻¹) := by rw [mul_inv_cancel₀ hc1]
      _ = (c + 1) * -(c + 1)⁻¹ := by ring
      _ = (c + 1) * -1 := hmul
      _ = -(c + 1) := by ring
  exact hc0 (by linear_combination hneg1)

/-- The unique row-leader index `α_bad : Fin ((n - 3) / 2)` whose orbit `{x, x⁻¹}` contains
`-(c + 1)⁻¹` (and `-c - 1`). -/
noncomputable def excludedLeaderIdx {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) : Fin ((n - 3) / 2) :=
  (rowLeader_of_orbitLeader hn5 hlam (neg_inv_add_one_ne_one hc_neg1 hc_neg2)
    (neg_inv_add_one_ne_neg_one hc0 hc_neg1)).choose

/-- Characterization of `excludedLeaderIdx`: its `rowLeader` equals `orbitLeader` of
`-(c + 1)⁻¹`, hence lies in `{-(c + 1)⁻¹, -c - 1}`. -/
theorem rowLeader_excludedLeaderIdx_eq {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) :
    rowLeader lam (excludedLeaderIdx hn5 hc0 hc_neg1 hc_neg2 hlam) =
      orbitLeader hlam (Units.mk0 (-(c + 1)⁻¹)
        (neg_ne_zero.mpr (inv_ne_zero (fun h ↦ hc_neg1 (by linear_combination h))))) :=
  (rowLeader_of_orbitLeader hn5 hlam (neg_inv_add_one_ne_one hc_neg1 hc_neg2)
    (neg_inv_add_one_ne_neg_one hc0 hc_neg1)).choose_spec.1.symm

/-- Unfolding `rowLeader_excludedLeaderIdx_eq`: the excluded row leader is either `-(c + 1)⁻¹` or
its inverse `-c - 1`. -/
theorem rowLeader_excludedLeaderIdx_eq_or {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) :
    (rowLeader lam (excludedLeaderIdx hn5 hc0 hc_neg1 hc_neg2 hlam) : ZMod n) = -(c + 1)⁻¹ ∨
      (rowLeader lam (excludedLeaderIdx hn5 hc0 hc_neg1 hc_neg2 hlam) : ZMod n) = -c - 1 := by
  have hrl := rowLeader_excludedLeaderIdx_eq hn5 hc0 hc_neg1 hc_neg2 hlam
  have hc1 : c + 1 ≠ 0 := fun h ↦ hc_neg1 (by linear_combination h)
  have hbad_nz : -(c + 1)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hc1)
  set u0 : (ZMod n)ˣ := Units.mk0 (-(c + 1)⁻¹) hbad_nz
  have hu0_inv : (u0⁻¹ : ZMod n) = -c - 1 := by
    change (-(c + 1 : ZMod n)⁻¹)⁻¹ = -c - 1
    rw [inv_neg, inv_inv]; ring
  rw [hrl, orbitLeader_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr hu0_inv

/-- Canonical ordering of the `t = (n - 3) / 2` column leaders `y_β ∈ 𝔽_n` of `S_{n, c}`:
for `β < t - 1`, `colLeader` takes `rowLeader lam (α_bad.succAbove β)` (all row leaders except
`rowLeader lam α_bad`, in ascending `α`-order, matching e.g. `[4, 8, 3, 6]` for `n = 13, c = 5`),
and at `β = t - 1`, `colLeader` takes `0` (`z = -c⁻¹`). -/
noncomputable def colLeader {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (β : Fin ((n - 3) / 2)) : ZMod n :=
  if h : (β : ℕ) + 1 < (n - 3) / 2 then
    let α_bad : Fin ((n - 3) / 2 - 1 + 1) :=
      (excludedLeaderIdx hn5 hc0 hc_neg1 hc_neg2 hlam).cast (by omega)
    let β' : Fin ((n - 3) / 2 - 1) := ⟨β, by omega⟩
    (rowLeader lam ((α_bad.succAbove β').cast (by omega)) : ZMod n)
  else 0

theorem colLeader_def {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (β : Fin ((n - 3) / 2)) :
    colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β =
      if h : (β : ℕ) + 1 < (n - 3) / 2 then
        let α_bad : Fin ((n - 3) / 2 - 1 + 1) :=
          (excludedLeaderIdx hn5 hc0 hc_neg1 hc_neg2 hlam).cast (by omega)
        let β' : Fin ((n - 3) / 2 - 1) := ⟨β, by omega⟩
        (rowLeader lam ((α_bad.succAbove β').cast (by omega)) : ZMod n)
      else 0 := rfl

/-- At the last column block `β = (n - 3) / 2 - 1`, `colLeader` equals `0`. -/
theorem colLeader_last {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) {β : Fin ((n - 3) / 2)}
    (hβ : (β : ℕ) + 1 = (n - 3) / 2) :
    colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β = 0 := by
  rw [colLeader_def, dite_eq_right (by omega)]

/-- `colLeader β = 0` if and only if `β` is the last column block `(β : ℕ) + 1 = (n - 3) / 2`. -/
theorem colLeader_eq_zero_iff {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (β : Fin ((n - 3) / 2)) :
    colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β = 0 ↔ (β : ℕ) + 1 = (n - 3) / 2 := by
  rw [colLeader_def]
  split_ifs with h
  · exact ⟨fun h0 ↦ False.elim ((rowLeader lam _).ne_zero h0), fun h' ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩

/-- Companion third coordinate `z_β = -(1 + colLeader β) / c` of the column leader face
`(1, colLeader β, z_β)`. -/
noncomputable def colLeaderZ {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (β : Fin ((n - 3) / 2)) : ZMod n :=
  faceThirdOfOne c (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)

theorem colLeaderZ_def {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (β : Fin ((n - 3) / 2)) :
    colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β =
      faceThirdOfOne c (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β) := rfl

/-- At the last column block `β = (n - 3) / 2 - 1`, `colLeaderZ` equals `-c⁻¹`. -/
theorem colLeaderZ_last {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) {β : Fin ((n - 3) / 2)}
    (hβ : (β : ℕ) + 1 = (n - 3) / 2) :
    colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β = -c⁻¹ := by
  rw [colLeaderZ_def, colLeader_last hn5 hc0 hc_neg1 hc_neg2 hlam hβ, faceThirdOfOne_zero]

/-- For every regular column leader `colLeader β`, `colLeader β ≠ 1`. -/
lemma colLeader_ne_one {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (β : Fin ((n - 3) / 2)) :
    colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β ≠ 1 := by
  rw [colLeader_def]
  split_ifs with h
  · exact fun h1 ↦ rowLeader_ne_one hlam _ (Units.ext h1)
  · exact zero_ne_one

/-- For every column leader `colLeader β`, `colLeader β ≠ -1`. -/
lemma colLeader_ne_neg_one {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (β : Fin ((n - 3) / 2)) :
    colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β ≠ -1 := by
  let : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  rw [colLeader_def]
  split_ifs with h
  · exact fun h1 ↦ rowLeader_ne_neg_one hn5 hlam _ (Units.ext h1)
  · exact fun h0 ↦ one_ne_zero (by linear_combination h0 : (1 : ZMod n) = 0)

/-- Every `colLeader β` avoids the excluded pair `-c - 1` and `-(c + 1)⁻¹`. -/
lemma colLeader_ne_bad {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (β : Fin ((n - 3) / 2)) :
    colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β ≠ -c - 1 ∧
      colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β ≠ -(c + 1)⁻¹ := by
  have hc1 : c + 1 ≠ 0 := fun h ↦ hc_neg1 (by linear_combination h)
  have hbad1_nz : -c - 1 ≠ 0 := fun h ↦ hc_neg1 (by linear_combination -h)
  have hbad2_nz : -(c + 1)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hc1)
  rw [colLeader_def]
  split_ifs with h
  · set α_bad_raw := excludedLeaderIdx hn5 hc0 hc_neg1 hc_neg2 hlam
    set α_bad : Fin ((n - 3) / 2 - 1 + 1) := α_bad_raw.cast (by omega)
    set β' : Fin ((n - 3) / 2 - 1) := ⟨β, by omega⟩
    have hne_idx : (α_bad.succAbove β').cast (by omega) ≠ α_bad_raw := fun heq ↦ by
      have hval : (α_bad.succAbove β' : ℕ) = (α_bad : ℕ) :=
        (Fin.val_cast _ (α_bad.succAbove β')).symm.trans
          ((congrArg Fin.val heq).trans (Fin.val_cast _ α_bad_raw).symm)
      exact α_bad.succAbove_ne β' (Fin.ext hval)
    have hrl := rowLeader_excludedLeaderIdx_eq hn5 hc0 hc_neg1 hc_neg2 hlam
    set u0 : (ZMod n)ˣ := Units.mk0 (-(c + 1)⁻¹) hbad2_nz
    have hu0_inv : (u0⁻¹ : ZMod n) = -c - 1 := by
      change (-(c + 1 : ZMod n)⁻¹)⁻¹ = -c - 1
      rw [inv_neg, inv_inv]; ring
    have horb : orbitLeader hlam u0 = u0 ∨ orbitLeader hlam u0 = u0⁻¹ := by
      rw [orbitLeader_def]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · have hu_eq : rowLeader lam ((α_bad.succAbove β').cast (by omega)) = u0⁻¹ :=
        Units.ext (h1.trans hu0_inv.symm)
      rcases horb with h0 | h0
      · have hinv : rowLeader lam ((α_bad.succAbove β').cast (by omega)) =
            (rowLeader lam α_bad_raw)⁻¹ := by
          rw [hrl, h0]; exact hu_eq
        exact rowLeader_ne_inv hn5 hlam _ _ hinv
      · exact hne_idx (rowLeader_injective hlam (hu_eq.trans (hrl.trans h0).symm))
    · have hu_eq : rowLeader lam ((α_bad.succAbove β').cast (by omega)) = u0 := Units.ext h2
      rcases horb with h0 | h0
      · exact hne_idx (rowLeader_injective hlam (hu_eq.trans (hrl.trans h0).symm))
      · have hinv : rowLeader lam ((α_bad.succAbove β').cast (by omega)) =
            (rowLeader lam α_bad_raw)⁻¹ := by
          rw [hrl, h0, inv_inv]; exact hu_eq
        exact rowLeader_ne_inv hn5 hlam _ _ hinv
  · exact ⟨hbad1_nz.symm, hbad2_nz.symm⟩

/-- Every nonzero row leader `rowLeader lam α` other than `excludedLeaderIdx` appears as
`colLeader β` for a unique column `β` with `(β : ℕ) + 1 < (n - 3) / 2`. -/
theorem exists_colLeader_eq_rowLeader {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) {α : Fin ((n - 3) / 2)}
    (hα : α ≠ excludedLeaderIdx hn5 hc0 hc_neg1 hc_neg2 hlam) :
    ∃ β : Fin ((n - 3) / 2), (β : ℕ) + 1 < (n - 3) / 2 ∧
      colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β = (rowLeader lam α : ZMod n) := by
  have ht : 0 < (n - 3) / 2 := block_count_pos hn5
  let α_bad : Fin ((n - 3) / 2 - 1 + 1) :=
    (excludedLeaderIdx hn5 hc0 hc_neg1 hc_neg2 hlam).cast (by omega)
  let α' : Fin ((n - 3) / 2 - 1 + 1) := α.cast (by omega)
  have hne : α' ≠ α_bad := fun h ↦ hα (Fin.ext (by
    have hv := congrArg (fun x : Fin ((n - 3) / 2 - 1 + 1) ↦ (x : ℕ)) h
    simpa [α', α_bad] using hv))
  obtain ⟨β', hβ'⟩ := Fin.exists_succAbove_eq hne
  refine ⟨⟨β', by omega⟩, by dsimp only; omega, ?_⟩
  rw [colLeader_def, dite_eq_left (by dsimp only; omega)]
  have hcast :
      (α_bad.succAbove (⟨(β' : ℕ), by omega⟩ : Fin ((n - 3) / 2 - 1))).cast
        (by omega) = α := by
    apply Fin.ext
    have hβval : (⟨(β' : ℕ), by omega⟩ : Fin ((n - 3) / 2 - 1)) = β' :=
      Fin.ext rfl
    rw [Fin.val_cast, hβval, hβ']
    rfl
  exact congrArg (fun idx ↦ (rowLeader lam idx : ZMod n)) hcast

/-- The three vertices `1`, `colLeader β`, and `colLeaderZ β` are pairwise distinct. -/
lemma colLeader_triple_ne {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (β : Fin ((n - 3) / 2)) :
    (1 : ZMod n) ≠ colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β ∧
      (1 : ZMod n) ≠ colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β ∧
      colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β ≠ colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β := by
  have hy1 := (colLeader_ne_one hn5 hc0 hc_neg1 hc_neg2 hlam β).symm
  have hbad := colLeader_ne_bad hn5 hc0 hc_neg1 hc_neg2 hlam β
  have hz := faceThirdOfOne_ne_one_and_self hc0 hc_neg1 hbad.1 hbad.2
  exact ⟨hy1, hz.1.symm, hz.2.symm⟩

/-- Every companion third vertex `colLeaderZ β` is nonzero. -/
lemma colLeaderZ_ne_zero {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (β : Fin ((n - 3) / 2)) :
    colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β ≠ 0 :=
  faceThirdOfOne_ne_zero hc0 (colLeader_ne_neg_one hn5 hc0 hc_neg1 hc_neg2 hlam β)

private lemma colLeader_injective {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) :
    Function.Injective (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam) := by
  intro β₁ β₂ h
  rw [colLeader_def, colLeader_def] at h
  split_ifs at h with h1 h2
  · have hu : rowLeader lam _ = rowLeader lam _ := Units.ext h
    have hc := rowLeader_injective hlam hu
    let α_bad : Fin ((n - 3) / 2 - 1 + 1) :=
      (excludedLeaderIdx hn5 hc0 hc_neg1 hc_neg2 hlam).cast (by omega)
    have hsa : α_bad.succAbove (⟨β₁, by omega⟩ : Fin ((n - 3) / 2 - 1)) =
        α_bad.succAbove (⟨β₂, by omega⟩ : Fin ((n - 3) / 2 - 1)) := by
      apply Fin.ext
      simpa [α_bad] using congrArg Fin.val hc
    have hinj' := Fin.succAbove_right_injective (p := α_bad) hsa
    exact Fin.ext (congrArg (fun x : Fin ((n - 3) / 2 - 1) ↦ (x : ℕ)) hinj')
  · exact False.elim ((rowLeader lam _).ne_zero h)
  · exact False.elim ((rowLeader lam _).ne_zero h.symm)
  · exact Fin.ext (by omega)

/-- Every regular-orbit `2`-face `lam ^ j • {1, y_β, z_β}` has unique `c`-weighted vertex
`lam ^ j * z_β` (`c ≠ 1`). -/
private lemma colLeader_regular_face_inj {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) :
    let reg : Fin ((n - 3) / 2) × Fin (n - 1) →
        (hyperpathComplex 2 n c).RealizationCell 2 :=
      fun ⟨β, j⟩ ↦
        let u := (lam ^ (j : ℕ) : (ZMod n)ˣ)
        let y := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
        let z := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
        have htr := colLeader_triple_ne hn5 hc0 hc_neg1 hc_neg2 hlam β
        have h01 : (u : ZMod n) ≠ (u : ZMod n) * y :=
          fun h ↦ htr.1 (u.mul_right_inj.mp (by simpa using h))
        have h02 : (u : ZMod n) ≠ (u : ZMod n) * z :=
          fun h ↦ htr.2.1 (u.mul_right_inj.mp (by simpa using h))
        have h12 : (u : ZMod n) * y ≠ (u : ZMod n) * z :=
          fun h ↦ htr.2.2 (u.mul_right_inj.mp h)
        have hcard : ({(u : ZMod n), (u : ZMod n) * y, (u : ZMod n) * z} :
            Finset (ZMod n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
        have hlin : IsLinearHyperpathFace c
            {(u : ZMod n), (u : ZMod n) * y, (u : ZMod n) * z} :=
          (isLinearHyperpathFace_three_iff h01 h02 h12).mpr
            (Or.inr (Or.inr (by
              have hs := mul_faceThirdOfOne_add hc0 y
              calc c * ((u : ZMod n) * z) + (u : ZMod n) + (u : ZMod n) * y =
                  (u : ZMod n) * (1 + y + c * z) := by ring
                _ = 0 := by rw [show z = faceThirdOfOne c y from rfl, hs, mul_zero])))
        ⟨⟨{(u : ZMod n), (u : ZMod n) * y, (u : ZMod n) * z},
          (mem_hyperpathComplex_iff_of_card_eq (by omega) hcard).mpr
            hlin⟩, hcard⟩
    Function.Injective reg := by
  intro reg ⟨β₁, j₁⟩ ⟨β₂, j₂⟩ h
  have hs := congrArg (fun σ :
      (hyperpathComplex 2 n c).RealizationCell 2 ↦ σ.1.1) h
  set u₁ := (lam ^ (j₁ : ℕ) : (ZMod n)ˣ)
  set u₂ := (lam ^ (j₂ : ℕ) : (ZMod n)ˣ)
  set y₁ := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β₁
  set y₂ := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β₂
  set z₁ := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β₁
  set z₂ := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β₂
  have htr₁ := colLeader_triple_ne hn5 hc0 hc_neg1 hc_neg2 hlam β₁
  have htr₂ := colLeader_triple_ne hn5 hc0 hc_neg1 hc_neg2 hlam β₂
  have hz_eq : (u₁ : ZMod n) * z₁ = (u₂ : ZMod n) * z₂ := by
    have hmem₁ : (u₁ : ZMod n) + (u₁ : ZMod n) * y₁ + c * ((u₁ : ZMod n) * z₁) = 0 := by
      have hm := mul_faceThirdOfOne_add hc0 y₁
      calc (u₁ : ZMod n) + (u₁ : ZMod n) * y₁ + c * ((u₁ : ZMod n) * z₁) =
          (u₁ : ZMod n) * (1 + y₁ + c * z₁) := by ring
        _ = 0 := by rw [show z₁ = faceThirdOfOne c y₁ from rfl, hm, mul_zero]
    have hmem₂ : (u₂ : ZMod n) + (u₂ : ZMod n) * y₂ + c * ((u₂ : ZMod n) * z₂) = 0 := by
      have hm := mul_faceThirdOfOne_add hc0 y₂
      calc (u₂ : ZMod n) + (u₂ : ZMod n) * y₂ + c * ((u₂ : ZMod n) * z₂) =
          (u₂ : ZMod n) * (1 + y₂ + c * z₂) := by ring
        _ = 0 := by rw [show z₂ = faceThirdOfOne c y₂ from rfl, hm, mul_zero]
    have hc_sum₁ : (c - 1) * ((u₁ : ZMod n) * z₁) +
        ∑ w ∈ (reg (β₁, j₁)).1.1, w = 0 := by
      change (c - 1) * ((u₁ : ZMod n) * z₁) +
          ∑ w ∈ ({(u₁ : ZMod n), (u₁ : ZMod n) * y₁, (u₁ : ZMod n) * z₁} :
            Finset (ZMod n)), w = 0
      have h01 : (u₁ : ZMod n) ≠ (u₁ : ZMod n) * y₁ :=
        fun e ↦ htr₁.1 (u₁.mul_right_inj.mp (by simpa using e))
      have h02 : (u₁ : ZMod n) ≠ (u₁ : ZMod n) * z₁ :=
        fun e ↦ htr₁.2.1 (u₁.mul_right_inj.mp (by simpa using e))
      have h12 : (u₁ : ZMod n) * y₁ ≠ (u₁ : ZMod n) * z₁ :=
        fun e ↦ htr₁.2.2 (u₁.mul_right_inj.mp e)
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
      linear_combination hmem₁
    have hc_sum₂ : (c - 1) * ((u₂ : ZMod n) * z₂) +
        ∑ w ∈ (reg (β₁, j₁)).1.1, w = 0 := by
      rw [hs]
      change (c - 1) * ((u₂ : ZMod n) * z₂) +
          ∑ w ∈ ({(u₂ : ZMod n), (u₂ : ZMod n) * y₂, (u₂ : ZMod n) * z₂} :
            Finset (ZMod n)), w = 0
      have h01 : (u₂ : ZMod n) ≠ (u₂ : ZMod n) * y₂ :=
        fun e ↦ htr₂.1 (u₂.mul_right_inj.mp (by simpa using e))
      have h02 : (u₂ : ZMod n) ≠ (u₂ : ZMod n) * z₂ :=
        fun e ↦ htr₂.2.1 (u₂.mul_right_inj.mp (by simpa using e))
      have h12 : (u₂ : ZMod n) * y₂ ≠ (u₂ : ZMod n) * z₂ :=
        fun e ↦ htr₂.2.2 (u₂.mul_right_inj.mp e)
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
      linear_combination hmem₂
    exact unique_special_vertex_of_ne_one hc1 hc_sum₁ hc_sum₂
  have hpair_eq : ({(u₁ : ZMod n), (u₁ : ZMod n) * y₁} : Finset (ZMod n)) =
      {(u₂ : ZMod n), (u₂ : ZMod n) * y₂} := by
    have he := congrArg (fun s : Finset (ZMod n) ↦ s.erase ((u₁ : ZMod n) * z₁)) hs
    have he1 : ({(u₁ : ZMod n), (u₁ : ZMod n) * y₁, (u₁ : ZMod n) * z₁} :
        Finset (ZMod n)).erase ((u₁ : ZMod n) * z₁) = {(u₁ : ZMod n), (u₁ : ZMod n) * y₁} := by
      ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      have h02 : (u₁ : ZMod n) ≠ (u₁ : ZMod n) * z₁ :=
        fun e ↦ htr₁.2.1 (u₁.mul_right_inj.mp (by simpa using e))
      have h12 : (u₁ : ZMod n) * y₁ ≠ (u₁ : ZMod n) * z₁ :=
        fun e ↦ htr₁.2.2 (u₁.mul_right_inj.mp e)
      exact ⟨by
          rintro ⟨hne, rfl | rfl | rfl⟩
          exacts [Or.inl rfl, Or.inr rfl, False.elim (hne rfl)],
        by rintro (rfl | rfl); exacts [⟨h02, Or.inl rfl⟩, ⟨h12, Or.inr (Or.inl rfl)⟩]⟩
    have he2 : ({(u₂ : ZMod n), (u₂ : ZMod n) * y₂, (u₂ : ZMod n) * z₂} :
        Finset (ZMod n)).erase ((u₂ : ZMod n) * z₂) = {(u₂ : ZMod n), (u₂ : ZMod n) * y₂} := by
      ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      have h02 : (u₂ : ZMod n) ≠ (u₂ : ZMod n) * z₂ :=
        fun e ↦ htr₂.2.1 (u₂.mul_right_inj.mp (by simpa using e))
      have h12 : (u₂ : ZMod n) * y₂ ≠ (u₂ : ZMod n) * z₂ :=
        fun e ↦ htr₂.2.2 (u₂.mul_right_inj.mp e)
      exact ⟨by
          rintro ⟨hne, rfl | rfl | rfl⟩
          exacts [Or.inl rfl, Or.inr rfl, False.elim (hne rfl)],
        by rintro (rfl | rfl); exacts [⟨h02, Or.inl rfl⟩, ⟨h12, Or.inr (Or.inl rfl)⟩]⟩
    change (({(u₁ : ZMod n), (u₁ : ZMod n) * y₁, (u₁ : ZMod n) * z₁} : Finset (ZMod n)).erase
      ((u₁ : ZMod n) * z₁)) = _ at he
    rw [he1, hz_eq] at he
    exact he.trans he2
  have hm1 : (u₁ : ZMod n) ∈ ({(u₂ : ZMod n), (u₂ : ZMod n) * y₂} : Finset (ZMod n)) :=
    hpair_eq ▸ by simp
  have hm2 : (u₁ : ZMod n) * y₁ ∈ ({(u₂ : ZMod n), (u₂ : ZMod n) * y₂} : Finset (ZMod n)) :=
    hpair_eq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
  · exact False.elim (htr₁.1 (u₁.mul_right_inj.mp (by simpa using h1.trans h2.symm)))
  · have hj : lam ^ (j₁ : ℕ) = lam ^ (j₂ : ℕ) := Units.ext h1
    have hd := congrArg (dlog hlam) hj
    rw [dlog_pow, dlog_pow, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hd
    have hj_eq : j₁ = j₂ := Fin.ext hd
    subst hj_eq
    have hy : y₁ = y₂ := u₁.mul_right_inj.mp h2
    exact Prod.ext (colLeader_injective hn5 hc0 hc_neg1 hc_neg2 hlam hy) rfl
  · have hu12 : (u₁ : ZMod n) = (u₂ : ZMod n) * y₂ := h1
    have hu21 : (u₁ : ZMod n) * y₁ = (u₂ : ZMod n) := h2
    have hy1_nz : y₁ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hu21; exact u₂.ne_zero hu21.symm
    have hy2_nz : y₂ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hu12; exact u₁.ne_zero hu12
    have hprod_one : y₁ * y₂ = 1 := by
      have hmul : (u₂ : ZMod n) * (y₁ * y₂) = (u₂ : ZMod n) * 1 := by
        calc (u₂ : ZMod n) * (y₁ * y₂) = ((u₂ : ZMod n) * y₂) * y₁ := by ring
          _ = (u₁ : ZMod n) * y₁ := by rw [← hu12]
          _ = (u₂ : ZMod n) * 1 := by rw [hu21, mul_one]
      exact u₂.mul_right_inj.mp hmul
    have hy_inv : Units.mk0 y₁ hy1_nz = (Units.mk0 y₂ hy2_nz)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      ext; simpa using hprod_one
    exfalso
    have hy1_lt : (β₁ : ℕ) + 1 < (n - 3) / 2 := by
      by_contra hnot
      have hz0 : y₁ = 0 := by dsimp only [y₁]; rw [colLeader_def, dite_eq_right hnot]
      exact hy1_nz hz0
    have hy2_lt : (β₂ : ℕ) + 1 < (n - 3) / 2 := by
      by_contra hnot
      have hz0 : y₂ = 0 := by dsimp only [y₂]; rw [colLeader_def, dite_eq_right hnot]
      exact hy2_nz hz0
    let α_bad : Fin ((n - 3) / 2 - 1 + 1) :=
      (excludedLeaderIdx hn5 hc0 hc_neg1 hc_neg2 hlam).cast (by omega)
    have hrl1 : Units.mk0 y₁ hy1_nz =
        rowLeader lam ((α_bad.succAbove ⟨β₁, by omega⟩).cast (by omega)) := Units.ext (by
      rw [Units.val_mk0]; change colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β₁ = _
      rw [colLeader_def, dite_eq_left hy1_lt])
    have hrl2 : Units.mk0 y₂ hy2_nz =
        rowLeader lam ((α_bad.succAbove ⟨β₂, by omega⟩).cast (by omega)) := Units.ext (by
      rw [Units.val_mk0]; change colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β₂ = _
      rw [colLeader_def, dite_eq_left hy2_lt])
    rw [hrl1, hrl2] at hy_inv
    exact rowLeader_ne_inv hn5 hlam _ _ hy_inv
  · exact False.elim (htr₁.1 (u₁.mul_right_inj.mp (by simpa using h1.trans h2.symm)))

/-- Orbit decomposition of all `2`-faces of `X_{2, n, c}` into `h = (n - 1) / 2` antipodal faces
`lam ^ α • {1, -1, 0}` (`Sum.inl α`) and `t * (n - 1)` regular-orbit faces
`lam ^ j • {1, colLeader β, colLeaderZ β}` (`Sum.inr (β, j)`). -/
noncomputable def twoFaceOrbitEquiv {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) :
    Fin ((n - 1) / 2) ⊕ (Fin ((n - 3) / 2) × Fin (n - 1)) ≃
      (hyperpathComplex 2 n c).RealizationCell 2 :=
  let antipodal : Fin ((n - 1) / 2) →
      (hyperpathComplex 2 n c).RealizationCell 2 := fun α ↦
    let u := unitHalfPow lam α
    have hne : (u : ZMod n) ≠ -(u : ZMod n) := fun h ↦
      u.ne_zero ((mul_eq_zero.mp
        (by linear_combination h : (2 : ZMod n) * (u : ZMod n) = 0)).resolve_left
        (two_zmod_ne_zero hn5))
    have hcard : ({(u : ZMod n), -(u : ZMod n), 0} : Finset (ZMod n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne, u.ne_zero]),
        Finset.card_pair (neg_ne_zero.mpr u.ne_zero)]
    have hlin : IsLinearHyperpathFace c
        ({(u : ZMod n), -(u : ZMod n), 0} : Finset (ZMod n)) :=
      (isLinearHyperpathFace_three_iff hne u.ne_zero
        (neg_ne_zero.mpr u.ne_zero)).mpr (Or.inr (Or.inr (by ring)))
    ⟨⟨{(u : ZMod n), -(u : ZMod n), 0},
      (mem_hyperpathComplex_iff_of_card_eq (by omega) hcard).mpr
        hlin⟩, hcard⟩
  let reg : Fin ((n - 3) / 2) × Fin (n - 1) →
      (hyperpathComplex 2 n c).RealizationCell 2 := fun ⟨β, j⟩ ↦
    let u := (lam ^ (j : ℕ) : (ZMod n)ˣ)
    let y := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
    let z := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
    have htr := colLeader_triple_ne hn5 hc0 hc_neg1 hc_neg2 hlam β
    have h01 : (u : ZMod n) ≠ (u : ZMod n) * y :=
      fun h ↦ htr.1 (u.mul_right_inj.mp (by simpa using h))
    have h02 : (u : ZMod n) ≠ (u : ZMod n) * z :=
      fun h ↦ htr.2.1 (u.mul_right_inj.mp (by simpa using h))
    have h12 : (u : ZMod n) * y ≠ (u : ZMod n) * z :=
      fun h ↦ htr.2.2 (u.mul_right_inj.mp h)
    have hcard : ({(u : ZMod n), (u : ZMod n) * y, (u : ZMod n) * z} :
        Finset (ZMod n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
    have hlin : IsLinearHyperpathFace c
        {(u : ZMod n), (u : ZMod n) * y, (u : ZMod n) * z} :=
      (isLinearHyperpathFace_three_iff h01 h02 h12).mpr
        (Or.inr (Or.inr (by
          have hs := mul_faceThirdOfOne_add hc0 y
          calc c * ((u : ZMod n) * z) + (u : ZMod n) + (u : ZMod n) * y =
              (u : ZMod n) * (1 + y + c * z) := by ring
            _ = 0 := by rw [show z = faceThirdOfOne c y from rfl, hs, mul_zero])))
    ⟨⟨{(u : ZMod n), (u : ZMod n) * y, (u : ZMod n) * z},
      (mem_hyperpathComplex_iff_of_card_eq (by omega) hcard).mpr
        hlin⟩, hcard⟩
  let toFun := Sum.elim antipodal reg
  have hanti_inj : Function.Injective antipodal := fun α β h ↦ by
    have hv : ({(unitHalfPow lam α : ZMod n), -(unitHalfPow lam α : ZMod n), 0} :
        Finset (ZMod n)) =
        {(unitHalfPow lam β : ZMod n), -(unitHalfPow lam β : ZMod n), 0} :=
      congrArg (fun σ : (hyperpathComplex 2 n c).RealizationCell 2 ↦
        σ.1.1) h
    have hpair : ({(unitHalfPow lam α : ZMod n), -(unitHalfPow lam α : ZMod n)} :
        Finset (ZMod n)) =
        {(unitHalfPow lam β : ZMod n), -(unitHalfPow lam β : ZMod n)} := by
      have he := congrArg (fun s : Finset (ZMod n) ↦ s.erase 0) hv
      ext w
      have hm := congrArg (w ∈ ·) he
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hm
      have h0a := (unitHalfPow lam α).ne_zero
      have h0b := (unitHalfPow lam β).ne_zero
      constructor
      · intro hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        have hne0 : w ≠ 0 := by rcases hw with rfl | rfl <;> simp [h0a]
        have hm' := (hm.mp ⟨hne0, by rcases hw with rfl | rfl <;> simp⟩).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm' with rfl | rfl | h0
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hne0 h0)
      · intro hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        have hne0 : w ≠ 0 := by rcases hw with rfl | rfl <;> simp [h0b]
        have hm' := (hm.mpr ⟨hne0, by rcases hw with rfl | rfl <;> simp⟩).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm' with rfl | rfl | h0
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hne0 h0)
    exact unitHalfPow_inj hn5 hlam α β ((antipodal_unit_pair_eq_iff _ _).mp hpair)
  have hdisj : ∀ α p, antipodal α ≠ reg p := fun α ⟨β, j⟩ h ↦ by
    have hs := congrArg (fun σ :
        (hyperpathComplex 2 n c).RealizationCell 2 ↦ σ.1.1) h
    set u := unitHalfPow lam α
    set v := (lam ^ (j : ℕ) : (ZMod n)ˣ)
    set y := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
    set z := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
    have h0_mem : (0 : ZMod n) ∈ (reg (β, j)).1.1 := by rw [← hs]; simp [antipodal]
    change (0 : ZMod n) ∈ ({(v : ZMod n), (v : ZMod n) * y, (v : ZMod n) * z} :
      Finset (ZMod n)) at h0_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0_mem
    rcases h0_mem with h1 | h1 | h1
    · exact v.ne_zero h1.symm
    · have htr := colLeader_triple_ne hn5 hc0 hc_neg1 hc_neg2 hlam β
      have hne1 : (u : ZMod n) ≠ -(u : ZMod n) := fun e ↦
        u.ne_zero ((mul_eq_zero.mp
          (by linear_combination e : (2 : ZMod n) * (u : ZMod n) = 0)).resolve_left
          (two_zmod_ne_zero hn5))
      have hsum_anti : (c - 1) * 0 + ∑ w ∈ (antipodal α).1.1, w = 0 := by
        change (c - 1) * 0 +
            ∑ w ∈ ({(u : ZMod n), -(u : ZMod n), 0} : Finset (ZMod n)), w = 0
        rw [Finset.sum_insert (by simp [hne1, u.ne_zero]),
          Finset.sum_pair (neg_ne_zero.mpr u.ne_zero)]
        ring
      have hsum_reg : (c - 1) * ((v : ZMod n) * z) + ∑ w ∈ (antipodal α).1.1, w = 0 := by
        rw [hs]
        change (c - 1) * ((v : ZMod n) * z) +
            ∑ w ∈ ({(v : ZMod n), (v : ZMod n) * y, (v : ZMod n) * z} : Finset (ZMod n)), w = 0
        have h01 : (v : ZMod n) ≠ (v : ZMod n) * y :=
          fun e ↦ htr.1 (v.mul_right_inj.mp (by simpa using e))
        have h02 : (v : ZMod n) ≠ (v : ZMod n) * z :=
          fun e ↦ htr.2.1 (v.mul_right_inj.mp (by simpa using e))
        have h12 : (v : ZMod n) * y ≠ (v : ZMod n) * z :=
          fun e ↦ htr.2.2 (v.mul_right_inj.mp e)
        rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
        have hm := mul_faceThirdOfOne_add hc0 y
        calc (c - 1) * ((v : ZMod n) * z) + ((v : ZMod n) + ((v : ZMod n) * y + (v : ZMod n) * z)) =
            (v : ZMod n) * (1 + y + c * z) := by ring
          _ = 0 := by rw [show z = faceThirdOfOne c y from rfl, hm, mul_zero]
      have hz0 := unique_special_vertex_of_ne_one hc1 hsum_anti hsum_reg
      exact colLeaderZ_ne_zero hn5 hc0 hc_neg1 hc_neg2 hlam β
        ((mul_eq_zero.mp hz0.symm).resolve_left v.ne_zero)
    · exact colLeaderZ_ne_zero hn5 hc0 hc_neg1 hc_neg2 hlam β
        ((mul_eq_zero.mp h1.symm).resolve_left v.ne_zero)
  have hinj : Function.Injective toFun := fun a b h ↦ by
    rcases a with α | p <;> rcases b with β | q
    · exact congrArg Sum.inl (hanti_inj h)
    · exact False.elim (hdisj α q h)
    · exact False.elim (hdisj β p h.symm)
    · exact congrArg Sum.inr (colLeader_regular_face_inj hn5 hc0 hc1 hc_neg1 hc_neg2 hlam h)
  have hcard_eq :
      Fintype.card (Fin ((n - 1) / 2) ⊕ (Fin ((n - 3) / 2) × Fin (n - 1))) =
        Fintype.card ((hyperpathComplex 2 n c).RealizationCell 2) := by
    have h1 := Fintype.card_congr (nonStarEdgeEquiv hn5 c hlam)
    rw [card_nonStarEdge] at h1
    rw [h1, ← Nat.card_eq_fintype_card,
      card_realizationCell_hyperpathComplex (by omega)
        (by simpa using hc_neg2) hc1]
  Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, hcard_eq⟩)

@[simp, grind =]
theorem twoFaceOrbitEquiv_inl_val {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (α : Fin ((n - 1) / 2)) :
    (twoFaceOrbitEquiv hn5 hc0 hc1 hc_neg1 hc_neg2 hlam (Sum.inl α)).1.1 =
      {((lam ^ (α : ℕ) : (ZMod n)ˣ) : ZMod n),
        -((lam ^ (α : ℕ) : (ZMod n)ˣ) : ZMod n), 0} := by
  simp only [twoFaceOrbitEquiv, Equiv.ofBijective_apply, Sum.elim_inl, unitHalfPow]

@[simp, grind =]
theorem twoFaceOrbitEquiv_inr_val {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (β : Fin ((n - 3) / 2)) (j : Fin (n - 1)) :
    (twoFaceOrbitEquiv hn5 hc0 hc1 hc_neg1 hc_neg2 hlam (Sum.inr (β, j))).1.1 =
      {((lam ^ (j : ℕ) : (ZMod n)ˣ) : ZMod n),
        ((lam ^ (j : ℕ) : (ZMod n)ˣ) : ZMod n) * colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β,
        ((lam ^ (j : ℕ) : (ZMod n)ˣ) : ZMod n) * colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β} := by
  simp only [twoFaceOrbitEquiv, Equiv.ofBijective_apply, Sum.elim_inr]

end OrbitDecomposition

end Papers.arxiv_2011_09936
