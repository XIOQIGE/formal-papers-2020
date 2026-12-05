module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Dahari, Nati Linial, "Hyperpaths", arXiv:2011.09936 (arXiv:2011.09936v1),
https://arxiv.org/abs/2011.09936. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_09936.ReducedSMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Block Polynomial Decomposition `B_{[x, y]} = T_1 + T_2 + T_3` and Running Example

Formalizes Section 4 (`S` as a polynomial matrix, lines 595–637) and the running example
calculations for `n = 13`, `λ = 2`, `c = 5` (lines 538–570, 747–799) of Amir Dahari and Nati
Linial, *Hyperpaths* (`arXiv:2011.09936v1`):

1. **Three-term decomposition of circulant blocks**:
   - `Papers.arxiv_2011_09936.blockTerm1Coeff`,
     `Papers.arxiv_2011_09936.blockTerm2Coeff`,
     `Papers.arxiv_2011_09936.blockTerm3Coeff` give the `Fin (n - 1) → ℚ` coefficient vectors of
     `T_1`, `T_2`, `T_3` corresponding to the edges `(1, y)`, `(1, z)`, and `(y, z)` of `(1, y, z)`.
   - `Papers.arxiv_2011_09936.reducedSBlockCoeff_eq_sum_three` proves
     `S_{n, c}[α, β] = T_1 + T_2 + T_3` at the level of circulant block coefficients, and
     `Papers.arxiv_2011_09936.circulant_reducedSBlockCoeff_eq_sum_three` lifts this to
     `P = Matrix.cyclicShift`.
   - `Papers.arxiv_2011_09936.blockTerm1Eval`,
     `Papers.arxiv_2011_09936.blockTerm2Eval`,
     `Papers.arxiv_2011_09936.blockTerm3Eval` give the complex scalar evaluations `T_i(w)`, with
     closed-form case formulas at `(n - 1)`-st roots of unity (`w ^ (n - 1) = 1`) and explicit
     vanishing lemmas for the deleted antipodal/star edge cases (`y = c - 1, z = -1` and
     `y = 0, z = -c⁻¹`).
2. **Running Example `n = 13, λ = 2, c = 5`**:
   - Row leaders `[2, 4, 8, 3, 6]`, excluded leader `2` (`excludedLeaderIdx = 0`), column leaders
     `[4, 8, 3, 6, 0]` with `z = [12, 6, 7, 9, 5]`.
   - Exact verification of `B_{[3, 4]} = P^2`, the full `5 × 5` polynomial-block matrix `S_{13, 5}`,
     and the evaluated `5 × 5` matrix `\underline{S}_{13, 5}(ω_3)`.

## Main declarations

- `Papers.arxiv_2011_09936.blockTerm1Coeff`,
  `Papers.arxiv_2011_09936.blockTerm2Coeff`,
  `Papers.arxiv_2011_09936.blockTerm3Coeff`,
  `Papers.arxiv_2011_09936.reducedSBlockCoeff_eq_sum_three`,
  `Papers.arxiv_2011_09936.circulant_reducedSBlockCoeff_eq_sum_three`.
- `Papers.arxiv_2011_09936.blockTerm1Eval`,
  `Papers.arxiv_2011_09936.blockTerm2Eval`,
  `Papers.arxiv_2011_09936.blockTerm3Eval`,
  `Papers.arxiv_2011_09936.reducedSEval_eq_sum_three`,
  `Papers.arxiv_2011_09936.blockTerm2Eval_eq_zero_of_colLeaderZ_eq_neg_one`,
  `Papers.arxiv_2011_09936.blockTerm1Eval_last_eq_zero`,
  `Papers.arxiv_2011_09936.blockTerm3Eval_last_eq_zero`.
- `Papers.arxiv_2011_09936.rowLeader_runningExample13`,
  `Papers.arxiv_2011_09936.excludedLeaderIdx_runningExample13`,
  `Papers.arxiv_2011_09936.colLeader_runningExample13`,
  `Papers.arxiv_2011_09936.colLeaderZ_runningExample13`,
  `Papers.arxiv_2011_09936.block34_runningExample13`,
  `Papers.arxiv_2011_09936.reducedSBlock_runningExample13`,
  `Papers.arxiv_2011_09936.reducedSEval_runningExample13_omega3`.

## Source correspondence

- `arXiv:2011.09936v1`, Section 4 (lines 595–637): `blockTerm1Coeff`, `blockTerm2Coeff`,
  `blockTerm3Coeff`, `reducedSBlockCoeff_eq_sum_three`, `reducedSEval_eq_sum_three`.
- `arXiv:2011.09936v1`, Running Example (lines 538–570, 763–797):
  `block34_runningExample13`, `reducedSBlock_runningExample13`,
  `reducedSEval_runningExample13_omega3`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped Papers.arxiv_2011_09936 BigOperators Matrix

namespace Papers.arxiv_2011_09936

/-! ### 1. Three-term decomposition `B_{[x, y]} = T_1 + T_2 + T_3` -/

section BlockTerms

/-- First-term circulant coefficients `T_1` (`I` if `y = x`, `-P^{-\log x}` if `y = x⁻¹`, else `0`),
corresponding to edge `(1, y)` in `(1, y, z)`. -/
noncomputable def blockTerm1Coeff {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1)
    (α β : Fin ((n - 3) / 2)) (i : Fin (n - 1)) : ℚ :=
  let x : ZMod n := (rowLeader lam α : ZMod n)
  let y : ZMod n := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
  if y = x then if (i : ℕ) = 0 then 1 else 0
  else if y = x⁻¹ then
    if (i : ℕ) = n - 1 - dlog hlam (rowLeader lam α) then -1 else 0
  else 0

theorem blockTerm1Coeff_def {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1)
    (α β : Fin ((n - 3) / 2)) (i : Fin (n - 1)) :
    blockTerm1Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i =
      let x : ZMod n := (rowLeader lam α : ZMod n)
      let y : ZMod n := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
      if y = x then if (i : ℕ) = 0 then 1 else 0
      else if y = x⁻¹ then
        if (i : ℕ) = n - 1 - dlog hlam (rowLeader lam α) then -1 else 0
      else 0 := rfl

/-- Second-term circulant coefficients `T_2` (`-I` if `z = x`, `P^{-\log x}` if `z = x⁻¹`,
else `0`), corresponding to edge `(1, z)` in `(1, y, z)`. -/
noncomputable def blockTerm2Coeff {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1)
    (α β : Fin ((n - 3) / 2)) (i : Fin (n - 1)) : ℚ :=
  let x : ZMod n := (rowLeader lam α : ZMod n)
  let z : ZMod n := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
  if z = x then if (i : ℕ) = 0 then -1 else 0
  else if z = x⁻¹ then
    if (i : ℕ) = n - 1 - dlog hlam (rowLeader lam α) then 1 else 0
  else 0

theorem blockTerm2Coeff_def {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1)
    (α β : Fin ((n - 3) / 2)) (i : Fin (n - 1)) :
    blockTerm2Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i =
      let x : ZMod n := (rowLeader lam α : ZMod n)
      let z : ZMod n := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
      if z = x then if (i : ℕ) = 0 then -1 else 0
      else if z = x⁻¹ then
        if (i : ℕ) = n - 1 - dlog hlam (rowLeader lam α) then 1 else 0
      else 0 := rfl

/-- Third-term circulant coefficients `T_3` (`0` if `y = 0`, `P^{\log y}` if `z * y⁻¹ = x`,
`-P^{\log z}` if `z * y⁻¹ = x⁻¹`, else `0`), corresponding to edge `(y, z)` in `(1, y, z)`. -/
noncomputable def blockTerm3Coeff {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1)
    (α β : Fin ((n - 3) / 2)) (i : Fin (n - 1)) : ℚ :=
  let x : ZMod n := (rowLeader lam α : ZMod n)
  let y : ZMod n := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
  let z : ZMod n := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
  if hy : y = 0 then 0
  else if z * y⁻¹ = x then
    if (i : ℕ) = dlogZMod hlam y hy then 1 else 0
  else if z * y⁻¹ = x⁻¹ then
    if (i : ℕ) = dlogZMod hlam z (colLeaderZ_ne_zero hn5 hc0 hc_neg1 hc_neg2 hlam β) then
      -1
    else 0
  else 0

theorem blockTerm3Coeff_def {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1)
    (α β : Fin ((n - 3) / 2)) (i : Fin (n - 1)) :
    blockTerm3Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i =
      let x : ZMod n := (rowLeader lam α : ZMod n)
      let y : ZMod n := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
      let z : ZMod n := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
      if hy : y = 0 then 0
      else if z * y⁻¹ = x then
        if (i : ℕ) = dlogZMod hlam y hy then 1 else 0
      else if z * y⁻¹ = x⁻¹ then
        if (i : ℕ) = dlogZMod hlam z (colLeaderZ_ne_zero hn5 hc0 hc_neg1 hc_neg2 hlam β) then
          -1
        else 0
      else 0 := rfl

private lemma unit_coe_inv_eq {n : ℕ} [Fact n.Prime] (u : (ZMod n)ˣ) :
    ((u⁻¹ : (ZMod n)ˣ) : ZMod n) = (u : ZMod n)⁻¹ := by
  exact Units.val_inv_eq_inv_val u

private lemma rowLeader_val_ne_inv {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (α : Fin ((n - 3) / 2)) :
    (rowLeader lam α : ZMod n) ≠ (rowLeader lam α : ZMod n)⁻¹ := by
  intro h
  exact rowLeader_ne_inv hn5 hlam α α (Units.ext (h.trans (unit_coe_inv_eq _).symm))

private lemma lam_pow_eq_one_iff_val_zero {n : ℕ} [Fact n.Prime] {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (i : Fin (n - 1)) :
    ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) = 1 ↔ (i : ℕ) = 0 := by
  constructor
  · intro h
    have hu : lam ^ (i : ℕ) = 1 := Units.ext h
    have hd := congrArg (dlog hlam) hu
    rw [dlog_pow, dlog_one, Nat.mod_eq_of_lt i.isLt] at hd
    exact hd
  · intro h
    rw [h, pow_zero, Units.val_one]

private lemma lam_pow_eq_rowLeader_inv_iff {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (α : Fin ((n - 3) / 2)) (i : Fin (n - 1)) :
    ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) = (rowLeader lam α : ZMod n)⁻¹ ↔
      (i : ℕ) = n - 1 - dlog hlam (rowLeader lam α) := by
  constructor
  · intro h
    have hu : lam ^ (i : ℕ) = (rowLeader lam α)⁻¹ :=
      Units.ext (h.trans (unit_coe_inv_eq _).symm)
    have hd := congrArg (dlog hlam) hu
    rw [dlog_pow, Nat.mod_eq_of_lt i.isLt, dlog_rowLeader_inv hn5 hlam α] at hd
    rw [dlog_rowLeader hlam α]
    exact hd
  · intro h
    have hexp : n - 1 - dlog hlam (rowLeader lam α) = dlog hlam (rowLeader lam α)⁻¹ := by
      rw [dlog_rowLeader_inv hn5 hlam α, dlog_rowLeader hlam α]
    have hu : lam ^ (i : ℕ) = (rowLeader lam α)⁻¹ := by
      rw [h, hexp, pow_dlog]
    exact (congrArg Units.val hu).trans (unit_coe_inv_eq _)

private lemma lam_pow_eq_zmod_iff {n : ℕ} [Fact n.Prime] {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) {w : ZMod n} (hw : w ≠ 0) (i : Fin (n - 1)) :
    ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) = w ↔ (i : ℕ) = dlogZMod hlam w hw := by
  constructor
  · intro h
    have hu : lam ^ (i : ℕ) = Units.mk0 w hw := Units.ext h
    have hd := congrArg (dlog hlam) hu
    rw [dlog_pow, Nat.mod_eq_of_lt i.isLt, ← dlogZMod_def] at hd
    exact hd
  · intro h
    rw [h, Units.val_pow_eq_pow_val, pow_dlogZMod]

private lemma orientedEdgeDot_one_rhs_iff {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (α : Fin ((n - 3) / 2))
    (i : Fin (n - 1)) (w : ZMod n) :
    orientedEdgeDot (((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n),
        ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α : ZMod n)) (1, w) =
      if w = (rowLeader lam α : ZMod n) then if (i : ℕ) = 0 then 1 else 0
      else if w = (rowLeader lam α : ZMod n)⁻¹ then
        if (i : ℕ) = n - 1 - dlog hlam (rowLeader lam α) then -1 else 0
      else 0 := by
  set u := ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n)
  set x := (rowLeader lam α : ZMod n)
  have hx_ne : x ≠ x⁻¹ := rowLeader_val_ne_inv hn5 hlam α
  have h1 : (u, u * x) = (1, w) ↔ w = x ∧ (i : ℕ) = 0 := by
    constructor
    · intro h
      have hu : u = 1 := congrArg Prod.fst h
      have hux : u * x = w := congrArg Prod.snd h
      have hi0 : (i : ℕ) = 0 := (lam_pow_eq_one_iff_val_zero hlam i).mp hu
      rw [hu, one_mul] at hux
      exact ⟨hux.symm, hi0⟩
    · rintro ⟨rfl, hi0⟩
      have hu : u = 1 := (lam_pow_eq_one_iff_val_zero hlam i).mpr hi0
      rw [hu, one_mul]
  have h2 : (u, u * x) = (w, 1) ↔
      w = x⁻¹ ∧ (i : ℕ) = n - 1 - dlog hlam (rowLeader lam α) := by
    constructor
    · intro h
      have hu : u = w := congrArg Prod.fst h
      have hux : u * x = 1 := congrArg Prod.snd h
      have hinv : u = x⁻¹ := eq_inv_of_mul_eq_one_left hux
      exact ⟨hu.symm.trans hinv, (lam_pow_eq_rowLeader_inv_iff hn5 hlam α i).mp hinv⟩
    · rintro ⟨rfl, hi⟩
      have hu : u = x⁻¹ := (lam_pow_eq_rowLeader_inv_iff hn5 hlam α i).mpr hi
      rw [hu, inv_mul_cancel₀ (rowLeader lam α).ne_zero]
  rw [orientedEdgeDot_def]
  by_cases hwx : w = x
  · have hne_wxinv : w ≠ x⁻¹ := hwx ▸ hx_ne
    have hnot2 : (u, u * x) ≠ (w, 1) := fun h ↦ hne_wxinv (h2.mp h).1
    rw [ite_eq_left hwx]
    by_cases hi0 : (i : ℕ) = 0
    · rw [ite_eq_left (h1.mpr ⟨hwx, hi0⟩), ite_eq_left hi0]
    · rw [ite_eq_right (fun h ↦ hi0 (h1.mp h).2), ite_eq_right hnot2, ite_eq_right hi0]
  · rw [ite_eq_right hwx]
    have hnot1 : (u, u * x) ≠ (1, w) := fun h ↦ hwx (h1.mp h).1
    rw [ite_eq_right hnot1]
    by_cases hwxinv : w = x⁻¹
    · rw [ite_eq_left hwxinv]
      by_cases hi : (i : ℕ) = n - 1 - dlog hlam (rowLeader lam α)
      · rw [ite_eq_left (h2.mpr ⟨hwxinv, hi⟩), ite_eq_left hi]
      · rw [ite_eq_right (fun h ↦ hi (h2.mp h).2), ite_eq_right hi]
    · rw [ite_eq_right hwxinv, ite_eq_right (fun h ↦ hwxinv (h2.mp h).1)]

/-- `blockTerm1Coeff` equals the `(1, y)` edge-incidence contribution
`orientedEdgeDot (u, u * x) (1, y)`. -/
theorem blockTerm1Coeff_eq_orientedEdgeDot {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1)
    (α β : Fin ((n - 3) / 2)) (i : Fin (n - 1)) :
    blockTerm1Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i =
      orientedEdgeDot (((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n),
          ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α : ZMod n))
        (1, colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β) := by
  rw [blockTerm1Coeff_def, orientedEdgeDot_one_rhs_iff hn5 hlam α i]

/-- `blockTerm2Coeff` equals the negated `(1, z)` edge-incidence contribution
`-orientedEdgeDot (u, u * x) (1, z)`. -/
theorem blockTerm2Coeff_eq_neg_orientedEdgeDot {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1)
    (α β : Fin ((n - 3) / 2)) (i : Fin (n - 1)) :
    blockTerm2Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i =
      -orientedEdgeDot (((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n),
          ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α : ZMod n))
        (1, colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β) := by
  rw [blockTerm2Coeff_def, orientedEdgeDot_one_rhs_iff hn5 hlam α i]
  dsimp only
  by_cases h1 : colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β = (rowLeader lam α : ZMod n)
  · simp only [h1, ↓reduceIte]; split_ifs <;> ring
  · simp only [h1, ↓reduceIte]
    by_cases h2 : colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β = (rowLeader lam α : ZMod n)⁻¹
    · simp only [h2, ↓reduceIte]; split_ifs <;> ring
    · simp only [h2, ↓reduceIte, neg_zero]

/-- `blockTerm3Coeff` equals the `(y, z)` edge-incidence contribution
`orientedEdgeDot (u, u * x) (y, z)`. -/
theorem blockTerm3Coeff_eq_orientedEdgeDot {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1)
    (α β : Fin ((n - 3) / 2)) (i : Fin (n - 1)) :
    blockTerm3Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i =
      orientedEdgeDot (((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n),
          ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α : ZMod n))
        (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β,
          colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β) := by
  rw [blockTerm3Coeff_def, orientedEdgeDot_def]
  dsimp only
  have hz : colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β ≠ 0 :=
    colLeaderZ_ne_zero hn5 hc0 hc_neg1 hc_neg2 hlam β
  have hu : ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) ≠ 0 := (lam ^ (i : ℕ)).ne_zero
  have hx : (rowLeader lam α : ZMod n) ≠ 0 := (rowLeader lam α).ne_zero
  have hx_ne : (rowLeader lam α : ZMod n) ≠ (rowLeader lam α : ZMod n)⁻¹ :=
    rowLeader_val_ne_inv hn5 hlam α
  by_cases hy : colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β = 0
  · have hnot1 : (((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n),
        ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α : ZMod n)) ≠
        (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β,
          colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β) :=
      fun h ↦ hu ((congrArg Prod.fst h).trans hy)
    have hnot2 : (((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n),
        ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α : ZMod n)) ≠
        (colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β,
          colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β) :=
      fun h ↦ mul_ne_zero hu hx ((congrArg Prod.snd h).trans hy)
    rw [ite_eq_right hnot1, ite_eq_right hnot2]
    simp only [hy, ↓reduceDIte]
  · simp only [hy, ↓reduceDIte]
    have h1 : (((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n),
        ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α : ZMod n)) =
        (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β,
          colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β) ↔
        colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β *
          (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹ = (rowLeader lam α : ZMod n) ∧
        (i : ℕ) = dlogZMod hlam (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β) hy := by
      constructor
      · intro h
        have huy : ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) =
            colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β := congrArg Prod.fst h
        have huxz : ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α : ZMod n) =
            colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β := congrArg Prod.snd h
        have hzy : colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β *
            (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹ = (rowLeader lam α : ZMod n) := by
          rw [← huxz, huy, mul_comm (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β) _, mul_assoc,
            mul_inv_cancel₀ hy, mul_one]
        exact ⟨hzy, (lam_pow_eq_zmod_iff hlam hy i).mp huy⟩
      · rintro ⟨hzy, hi⟩
        have huy : ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) =
            colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β :=
          (lam_pow_eq_zmod_iff hlam hy i).mpr hi
        have huxz : ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α : ZMod n) =
            colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β := by
          rw [huy, ← hzy]
          calc colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β *
                (colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β *
                  (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹)
              = colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β *
                  (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β *
                    (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹) := by ring
            _ = colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β := by rw [mul_inv_cancel₀ hy, mul_one]
        exact Prod.ext huy huxz
    have h2 : (((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n),
        ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α : ZMod n)) =
        (colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β,
          colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β) ↔
        colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β *
          (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹ = (rowLeader lam α : ZMod n)⁻¹ ∧
        (i : ℕ) = dlogZMod hlam (colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β) hz := by
      constructor
      · intro h
        have huz : ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) =
            colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β := congrArg Prod.fst h
        have huxy : ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α : ZMod n) =
            colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β := congrArg Prod.snd h
        have hzx : colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β * (rowLeader lam α : ZMod n) =
            colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β := huz ▸ huxy
        have hzy : colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β *
            (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹ = (rowLeader lam α : ZMod n)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          calc colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β *
                (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹ * (rowLeader lam α : ZMod n)
              = (colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β * (rowLeader lam α : ZMod n)) *
                  (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹ := by ring
            _ = colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β *
                  (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹ := by rw [hzx]
            _ = 1 := mul_inv_cancel₀ hy
        exact ⟨hzy, (lam_pow_eq_zmod_iff hlam hz i).mp huz⟩
      · rintro ⟨hzy, hi⟩
        have huz : ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) =
            colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β :=
          (lam_pow_eq_zmod_iff hlam hz i).mpr hi
        have huxy : ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α : ZMod n) =
            colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β := by
          rw [huz]
          have hinv_eq : (colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β *
              (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹)⁻¹ =
              ((rowLeader lam α : ZMod n)⁻¹)⁻¹ := congrArg Inv.inv hzy
          rw [inv_inv, mul_inv, inv_inv] at hinv_eq
          calc colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β * (rowLeader lam α : ZMod n)
              = colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β *
                  ((colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹ *
                    colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β) := by rw [← hinv_eq]
            _ = (colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β *
                  (colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹) *
                  colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β := by ring
            _ = colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β := by rw [mul_inv_cancel₀ hz, one_mul]
        exact Prod.ext huz huxy
    by_cases hzyx :
        colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β *
            (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹ = (rowLeader lam α : ZMod n)
    · have hne_inv :
          colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β *
            (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹ ≠ (rowLeader lam α : ZMod n)⁻¹ :=
        hzyx ▸ hx_ne
      have hnot2 : (((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n),
          ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α : ZMod n)) ≠
          (colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β,
            colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β) :=
        fun h ↦ hne_inv (h2.mp h).1
      rw [ite_eq_left hzyx]
      by_cases hi : (i : ℕ) = dlogZMod hlam (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β) hy
      · rw [ite_eq_left (h1.mpr ⟨hzyx, hi⟩), ite_eq_left hi]
      · rw [ite_eq_right (fun h ↦ hi (h1.mp h).2), ite_eq_right hnot2, ite_eq_right hi]
    · rw [ite_eq_right hzyx]
      have hnot1 : (((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n),
          ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α : ZMod n)) ≠
          (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β,
            colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β) :=
        fun h ↦ hzyx (h1.mp h).1
      rw [ite_eq_right hnot1]
      by_cases hzyxinv :
          colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β *
            (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹ = (rowLeader lam α : ZMod n)⁻¹
      · rw [ite_eq_left hzyxinv]
        by_cases hi : (i : ℕ) = dlogZMod hlam (colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β) hz
        · rw [ite_eq_left (h2.mpr ⟨hzyxinv, hi⟩), ite_eq_left hi]
        · rw [ite_eq_right (fun h ↦ hi (h2.mp h).2), ite_eq_right hi]
      · rw [ite_eq_right hzyxinv, ite_eq_right (fun h ↦ hzyxinv (h2.mp h).1)]

/-- **Section 4 coefficient decomposition**: `B_{[x, y]} = T_1 + T_2 + T_3` at the coefficient level
for every `α β : Fin ((n - 3) / 2)` and `i : Fin (n - 1)`. -/
theorem reducedSBlockCoeff_eq_sum_three {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1)
    (α β : Fin ((n - 3) / 2)) (i : Fin (n - 1)) :
    reducedSBlockCoeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i =
      blockTerm1Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i +
        blockTerm2Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i +
        blockTerm3Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i := by
  rw [reducedSBlockCoeff_apply,
    blockTerm1Coeff_eq_orientedEdgeDot,
    blockTerm2Coeff_eq_neg_orientedEdgeDot,
    blockTerm3Coeff_eq_orientedEdgeDot]
  ring

/-- **Matrix polynomial decomposition**: every circulant block `B_{[x_α, y_β]}` of `S_{n, c}` equals
`T_1(P) + T_2(P) + T_3(P)` in `M_{n - 1}(ℚ)` where `P = Matrix.cyclicShift ℚ (n - 1)`. -/
theorem circulant_reducedSBlockCoeff_eq_sum_three {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n)
    {c : ZMod n} (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1)
    (α β : Fin ((n - 3) / 2)) :
    Matrix.circulant (reducedSBlockCoeff hn5 hc0 hc_neg1 hc_neg2 hlam α β) =
      ∑ i : Fin (n - 1),
        blockTerm1Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i •
          (Matrix.cyclicShift ℚ (n - 1)) ^ (i : ℕ) +
      ∑ i : Fin (n - 1),
        blockTerm2Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i •
          (Matrix.cyclicShift ℚ (n - 1)) ^ (i : ℕ) +
      ∑ i : Fin (n - 1),
        blockTerm3Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i •
          (Matrix.cyclicShift ℚ (n - 1)) ^ (i : ℕ) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  rw [Matrix.circulant_eq_sum_cyclicShift_pow]
  simp_rw [reducedSBlockCoeff_eq_sum_three hn5 hc0 hc_neg1 hc_neg2 hlam α β, add_smul,
    Finset.sum_add_distrib]

/-- Scalar complex evaluation `T_1(w)` of the first block polynomial term at `w : ℂ`. -/
noncomputable def blockTerm1Eval {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (w : ℂ)
    (α β : Fin ((n - 3) / 2)) : ℂ :=
  ∑ i : Fin (n - 1),
    (blockTerm1Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i : ℂ) * w ^ (i : ℕ)

theorem blockTerm1Eval_def {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (w : ℂ)
    (α β : Fin ((n - 3) / 2)) :
    blockTerm1Eval hn5 hc0 hc_neg1 hc_neg2 hlam w α β =
      ∑ i : Fin (n - 1),
        (blockTerm1Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i : ℂ) * w ^ (i : ℕ) := rfl

/-- Scalar complex evaluation `T_2(w)` of the second block polynomial term at `w : ℂ`. -/
noncomputable def blockTerm2Eval {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (w : ℂ)
    (α β : Fin ((n - 3) / 2)) : ℂ :=
  ∑ i : Fin (n - 1),
    (blockTerm2Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i : ℂ) * w ^ (i : ℕ)

theorem blockTerm2Eval_def {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (w : ℂ)
    (α β : Fin ((n - 3) / 2)) :
    blockTerm2Eval hn5 hc0 hc_neg1 hc_neg2 hlam w α β =
      ∑ i : Fin (n - 1),
        (blockTerm2Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i : ℂ) * w ^ (i : ℕ) := rfl

/-- Scalar complex evaluation `T_3(w)` of the third block polynomial term at `w : ℂ`. -/
noncomputable def blockTerm3Eval {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (w : ℂ)
    (α β : Fin ((n - 3) / 2)) : ℂ :=
  ∑ i : Fin (n - 1),
    (blockTerm3Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i : ℂ) * w ^ (i : ℕ)

theorem blockTerm3Eval_def {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (w : ℂ)
    (α β : Fin ((n - 3) / 2)) :
    blockTerm3Eval hn5 hc0 hc_neg1 hc_neg2 hlam w α β =
      ∑ i : Fin (n - 1),
        (blockTerm3Coeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i : ℂ) * w ^ (i : ℕ) := rfl

/-- **Section 4 scalar evaluation decomposition**:
`\underline{S}_{n, c}(w)[α, β] = T_1(w) + T_2(w) + T_3(w)`. -/
theorem reducedSEval_eq_sum_three {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (w : ℂ)
    (α β : Fin ((n - 3) / 2)) :
    reducedSEval hn5 hc0 hc_neg1 hc_neg2 hlam w α β =
      blockTerm1Eval hn5 hc0 hc_neg1 hc_neg2 hlam w α β +
        blockTerm2Eval hn5 hc0 hc_neg1 hc_neg2 hlam w α β +
        blockTerm3Eval hn5 hc0 hc_neg1 hc_neg2 hlam w α β := by
  rw [reducedSEval_apply, blockTerm1Eval_def, blockTerm2Eval_def, blockTerm3Eval_def]
  simp_rw [reducedSBlockCoeff_eq_sum_three hn5 hc0 hc_neg1 hc_neg2 hlam α β, Rat.cast_add,
    add_mul, Finset.sum_add_distrib]

private lemma sum_fin_ite_eq {m : ℕ} {k : ℕ} (hk : k < m) (v : ℂ) (w : ℂ) :
    (∑ i : Fin m, ((if (i : ℕ) = k then v else 0) * w ^ (i : ℕ))) = v * w ^ k := by
  let kFin : Fin m := ⟨k, hk⟩
  rw [Finset.sum_eq_single kFin]
  · simp [kFin]
  · intro i _ hne
    have hne' : (i : ℕ) ≠ k := fun h ↦ hne (Fin.ext h)
    simp [hne']
  · intro hmem
    exact absurd (Finset.mem_univ kFin) hmem

private lemma zpow_sub_eq_neg_zpow {n : ℕ} {w : ℂ} (hw : w ^ (n - 1) = 1) (hn : n ≥ 2)
    {d : ℕ} (hd : d ≤ n - 1) :
    w ^ (n - 1 - d) = w ^ (-(d : ℤ)) := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hn1 : n - 1 ≠ 0 := by omega
    rw [h0, zero_pow hn1] at hw
    exact zero_ne_one hw
  calc w ^ (n - 1 - d)
      = w ^ ((n - 1 - d : ℕ) : ℤ) := (zpow_natCast w _).symm
    _ = w ^ (((n - 1 : ℕ) : ℤ) - (d : ℤ)) := by
        rw [Int.ofNat_sub hd]
    _ = w ^ ((n - 1 : ℕ) : ℤ) * w ^ (-(d : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ hw_ne]
    _ = w ^ (n - 1) * w ^ (-(d : ℤ)) := by rw [zpow_natCast]
    _ = w ^ (-(d : ℤ)) := by rw [hw, one_mul]

/-- Closed-form formula for `T_1(w)` (`1` when `y = x`, `-w ^ (n - 1 - log x)` when `y = x⁻¹`,
and `0` otherwise). -/
theorem blockTerm1Eval_eq {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (w : ℂ)
    (α β : Fin ((n - 3) / 2)) :
    blockTerm1Eval hn5 hc0 hc_neg1 hc_neg2 hlam w α β =
      let x : ZMod n := (rowLeader lam α : ZMod n)
      let y : ZMod n := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
      if y = x then 1
      else if y = x⁻¹ then -w ^ (n - 1 - dlog hlam (rowLeader lam α))
      else 0 := by
  rw [blockTerm1Eval_def]
  simp_rw [blockTerm1Coeff_def]
  by_cases hyx : colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β = (rowLeader lam α : ZMod n)
  · simp only [hyx, ↓reduceIte]
    have h0 : 0 < n - 1 := by omega
    calc (∑ i : Fin (n - 1),
            ((if (i : ℕ) = 0 then (1 : ℚ) else 0 : ℚ) : ℂ) * w ^ (i : ℕ))
        = ∑ i : Fin (n - 1), ((if (i : ℕ) = 0 then (1 : ℂ) else 0) * w ^ (i : ℕ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
      _ = 1 * w ^ 0 := sum_fin_ite_eq h0 1 w
      _ = 1 := by simp
  · simp only [hyx, ↓reduceIte]
    by_cases hyxinv : colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β = (rowLeader lam α : ZMod n)⁻¹
    · simp only [hyxinv, ↓reduceIte]
      have hd_pos : 0 < dlog hlam (rowLeader lam α) := by
        rw [dlog_rowLeader]; omega
      have hlt : n - 1 - dlog hlam (rowLeader lam α) < n - 1 := by omega
      calc (∑ i : Fin (n - 1),
              ((if (i : ℕ) = n - 1 - dlog hlam (rowLeader lam α) then (-1 : ℚ) else 0 : ℚ) : ℂ) *
                w ^ (i : ℕ))
          = ∑ i : Fin (n - 1),
              ((if (i : ℕ) = n - 1 - dlog hlam (rowLeader lam α) then (-1 : ℂ) else 0) *
                w ^ (i : ℕ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
        _ = (-1 : ℂ) * w ^ (n - 1 - dlog hlam (rowLeader lam α)) := sum_fin_ite_eq hlt (-1) w
        _ = -w ^ (n - 1 - dlog hlam (rowLeader lam α)) := by ring
    · simp only [hyxinv, ↓reduceIte, Rat.cast_zero, zero_mul, Finset.sum_const_zero]

/-- Closed-form formula for `T_1(w)` at an `(n - 1)`-st root of unity (`w ^ (n - 1) = 1`):
`1` if `y = x`, `-w ^ (-log x)` if `y = x⁻¹`, and `0` otherwise. -/
theorem blockTerm1Eval_eq_of_pow_eq_one {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) {w : ℂ} (hw : w ^ (n - 1) = 1)
    (α β : Fin ((n - 3) / 2)) :
    blockTerm1Eval hn5 hc0 hc_neg1 hc_neg2 hlam w α β =
      let x : ZMod n := (rowLeader lam α : ZMod n)
      let y : ZMod n := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
      if y = x then 1
      else if y = x⁻¹ then -w ^ (-(dlog hlam (rowLeader lam α) : ℤ))
      else 0 := by
  rw [blockTerm1Eval_eq]
  have hd_le : dlog hlam (rowLeader lam α) ≤ n - 1 := (dlog_lt hlam _).le
  rw [zpow_sub_eq_neg_zpow hw (by omega) hd_le]

/-- Closed-form formula for `T_2(w)` (`-1` when `z = x`, `w ^ (n - 1 - log x)` when `z = x⁻¹`,
and `0` otherwise). -/
theorem blockTerm2Eval_eq {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (w : ℂ)
    (α β : Fin ((n - 3) / 2)) :
    blockTerm2Eval hn5 hc0 hc_neg1 hc_neg2 hlam w α β =
      let x : ZMod n := (rowLeader lam α : ZMod n)
      let z : ZMod n := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
      if z = x then -1
      else if z = x⁻¹ then w ^ (n - 1 - dlog hlam (rowLeader lam α))
      else 0 := by
  rw [blockTerm2Eval_def]
  simp_rw [blockTerm2Coeff_def]
  by_cases hzx : colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β = (rowLeader lam α : ZMod n)
  · simp only [hzx, ↓reduceIte]
    have h0 : 0 < n - 1 := by omega
    calc (∑ i : Fin (n - 1),
            ((if (i : ℕ) = 0 then (-1 : ℚ) else 0 : ℚ) : ℂ) * w ^ (i : ℕ))
        = ∑ i : Fin (n - 1), ((if (i : ℕ) = 0 then (-1 : ℂ) else 0) * w ^ (i : ℕ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
      _ = (-1 : ℂ) * w ^ 0 := sum_fin_ite_eq h0 (-1) w
      _ = -1 := by simp
  · simp only [hzx, ↓reduceIte]
    by_cases hzxinv : colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β = (rowLeader lam α : ZMod n)⁻¹
    · simp only [hzxinv, ↓reduceIte]
      have hd_pos : 0 < dlog hlam (rowLeader lam α) := by
        rw [dlog_rowLeader]; omega
      have hlt : n - 1 - dlog hlam (rowLeader lam α) < n - 1 := by omega
      calc (∑ i : Fin (n - 1),
              ((if (i : ℕ) = n - 1 - dlog hlam (rowLeader lam α) then (1 : ℚ) else 0 : ℚ) : ℂ) *
                w ^ (i : ℕ))
          = ∑ i : Fin (n - 1),
              ((if (i : ℕ) = n - 1 - dlog hlam (rowLeader lam α) then (1 : ℂ) else 0) *
                w ^ (i : ℕ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
        _ = (1 : ℂ) * w ^ (n - 1 - dlog hlam (rowLeader lam α)) := sum_fin_ite_eq hlt 1 w
        _ = w ^ (n - 1 - dlog hlam (rowLeader lam α)) := one_mul _
    · simp only [hzxinv, ↓reduceIte, Rat.cast_zero, zero_mul, Finset.sum_const_zero]

/-- Closed-form formula for `T_2(w)` at an `(n - 1)`-st root of unity (`w ^ (n - 1) = 1`):
`-1` if `z = x`, `w ^ (-log x)` if `z = x⁻¹`, and `0` otherwise. -/
theorem blockTerm2Eval_eq_of_pow_eq_one {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) {w : ℂ} (hw : w ^ (n - 1) = 1)
    (α β : Fin ((n - 3) / 2)) :
    blockTerm2Eval hn5 hc0 hc_neg1 hc_neg2 hlam w α β =
      let x : ZMod n := (rowLeader lam α : ZMod n)
      let z : ZMod n := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
      if z = x then -1
      else if z = x⁻¹ then w ^ (-(dlog hlam (rowLeader lam α) : ℤ))
      else 0 := by
  rw [blockTerm2Eval_eq]
  have hd_le : dlog hlam (rowLeader lam α) ≤ n - 1 := (dlog_lt hlam _).le
  rw [zpow_sub_eq_neg_zpow hw (by omega) hd_le]

/-- Closed-form formula for `T_3(w)`: `0` if `y = 0`, `w ^ (log y)` if `z * y⁻¹ = x`,
`-w ^ (log z)` if `z * y⁻¹ = x⁻¹`, and `0` otherwise. -/
theorem blockTerm3Eval_eq {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (w : ℂ)
    (α β : Fin ((n - 3) / 2)) :
    blockTerm3Eval hn5 hc0 hc_neg1 hc_neg2 hlam w α β =
      let x : ZMod n := (rowLeader lam α : ZMod n)
      let y : ZMod n := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
      let z : ZMod n := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
      if hy : y = 0 then 0
      else if z * y⁻¹ = x then w ^ dlogZMod hlam y hy
      else if z * y⁻¹ = x⁻¹ then
        -w ^ dlogZMod hlam z (colLeaderZ_ne_zero hn5 hc0 hc_neg1 hc_neg2 hlam β)
      else 0 := by
  rw [blockTerm3Eval_def]
  simp_rw [blockTerm3Coeff_def]
  by_cases hy : colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β = 0
  · simp [hy]
  · simp only [hy, ↓reduceDIte]
    by_cases hzyx :
        colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β *
            (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹ =
          (rowLeader lam α : ZMod n)
    · simp only [hzyx, ↓reduceIte]
      have hlt : dlogZMod hlam (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β) hy < n - 1 :=
        dlogZMod_lt hlam _ hy
      calc (∑ i : Fin (n - 1),
              ((if (i : ℕ) = dlogZMod hlam (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β) hy
                  then (1 : ℚ) else 0 : ℚ) : ℂ) * w ^ (i : ℕ))
          = ∑ i : Fin (n - 1),
              ((if (i : ℕ) = dlogZMod hlam (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β) hy
                  then (1 : ℂ) else 0) * w ^ (i : ℕ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
        _ = 1 * w ^ dlogZMod hlam (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β) hy :=
          sum_fin_ite_eq hlt 1 w
        _ = w ^ dlogZMod hlam (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β) hy := one_mul _
    · simp only [hzyx, ↓reduceIte]
      by_cases hzyxinv :
          colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β *
              (colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)⁻¹ =
            (rowLeader lam α : ZMod n)⁻¹
      · simp only [hzyxinv, ↓reduceIte]
        set hz := colLeaderZ_ne_zero hn5 hc0 hc_neg1 hc_neg2 hlam β
        have hlt : dlogZMod hlam (colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β) hz < n - 1 :=
          dlogZMod_lt hlam _ hz
        calc (∑ i : Fin (n - 1),
                ((if (i : ℕ) = dlogZMod hlam (colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β) hz
                    then (-1 : ℚ) else 0 : ℚ) : ℂ) * w ^ (i : ℕ))
            = ∑ i : Fin (n - 1),
                ((if (i : ℕ) = dlogZMod hlam (colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β) hz
                    then (-1 : ℂ) else 0) * w ^ (i : ℕ)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
          _ = (-1 : ℂ) * w ^ dlogZMod hlam (colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β) hz :=
            sum_fin_ite_eq hlt (-1) w
          _ = -w ^ dlogZMod hlam (colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β) hz := by ring
      · simp only [hzyxinv, ↓reduceIte, Rat.cast_zero, zero_mul, Finset.sum_const_zero]

/-- Exceptional column `y = c - 1` (`z = -1`): since `(1, -1)` is antipodal and deleted from
`S_{n, c}`, `T_2` vanishes identically across all rows `α`. -/
theorem blockTerm2Eval_eq_zero_of_colLeaderZ_eq_neg_one {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n)
    {c : ZMod n} (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (w : ℂ)
    (α β : Fin ((n - 3) / 2))
    (hz : colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β = -1) :
    blockTerm2Eval hn5 hc0 hc_neg1 hc_neg2 hlam w α β = 0 := by
  rw [blockTerm2Eval_eq]
  have h1 : colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β ≠ (rowLeader lam α : ZMod n) := by
    rw [hz]
    exact fun h ↦ rowLeader_ne_neg_one hn5 hlam α (Units.ext h.symm)
  have h2 : colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β ≠ (rowLeader lam α : ZMod n)⁻¹ := by
    rw [hz]
    intro h
    have hunit : (rowLeader lam α)⁻¹ = -1 := Units.ext ((unit_coe_inv_eq _).trans h.symm)
    have heq : rowLeader lam α = -1 := by
      calc rowLeader lam α = ((rowLeader lam α)⁻¹)⁻¹ := (inv_inv _).symm
        _ = (-1 : (ZMod n)ˣ)⁻¹ := by rw [hunit]
        _ = -1 := inv_neg_one
    exact rowLeader_ne_neg_one hn5 hlam α heq
  rw [ite_eq_right h1, ite_eq_right h2]

/-- Exceptional column `β = t - 1` (`y = 0, z = -c⁻¹`): since `(1, 0)` is a star edge and deleted
from `S_{n, c}`, `T_1` vanishes identically across all rows `α`. -/
theorem blockTerm1Eval_last_eq_zero {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (w : ℂ)
    (α β : Fin ((n - 3) / 2)) (hβ : (β : ℕ) + 1 = (n - 3) / 2) :
    blockTerm1Eval hn5 hc0 hc_neg1 hc_neg2 hlam w α β = 0 := by
  rw [blockTerm1Eval_eq, colLeader_last hn5 hc0 hc_neg1 hc_neg2 hlam hβ]
  have h1 : (0 : ZMod n) ≠ (rowLeader lam α : ZMod n) := (rowLeader lam α).ne_zero.symm
  have h2 : (0 : ZMod n) ≠ (rowLeader lam α : ZMod n)⁻¹ :=
    (inv_ne_zero (rowLeader lam α).ne_zero).symm
  rw [ite_eq_right h1, ite_eq_right h2]

/-- Exceptional column `β = t - 1` (`y = 0, z = -c⁻¹`): since `(0, -c⁻¹)` is a star edge and
deleted from `S_{n, c}`, `T_3` vanishes identically across all rows `α`. -/
theorem blockTerm3Eval_last_eq_zero {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (w : ℂ)
    (α β : Fin ((n - 3) / 2)) (hβ : (β : ℕ) + 1 = (n - 3) / 2) :
    blockTerm3Eval hn5 hc0 hc_neg1 hc_neg2 hlam w α β = 0 := by
  have hcol := colLeader_last hn5 hc0 hc_neg1 hc_neg2 hlam hβ
  rw [blockTerm3Eval_eq]
  simp only [hcol, ↓reduceDIte]

end BlockTerms

/-! ### 2. Running Example (`n = 13`, `λ = 2`, `c = 5`) -/

section RunningExample

/-- `c = 5` is nonzero modulo `13`. -/
lemma unitFive13_ne_zero : (unitFive13 : ZMod 13) ≠ 0 := by
  rw [val_unitFive13]; decide

/-- `c = 5` is not `-1` modulo `13`. -/
lemma unitFive13_ne_neg_one : (unitFive13 : ZMod 13) ≠ -1 := by
  rw [val_unitFive13]; decide

/-- `c = 5` is not `-2` modulo `13`. -/
lemma unitFive13_ne_neg_two : (unitFive13 : ZMod 13) ≠ -2 := by
  rw [val_unitFive13]; decide

/-- Row leaders for `n = 13, λ = 2`: `[2, 4, 8, 3, 6]`. -/
theorem rowLeader_runningExample13 :
    (fun α : Fin 5 ↦ (rowLeader unitTwo13 (α.cast (by decide)) : ZMod 13)) =
      ![2, 4, 8, 3, 6] := by
  ext α
  rw [rowLeader_def, Units.val_pow_eq_pow_val, val_unitTwo13]
  fin_cases α <;> decide

/-- Excluded row-leader index for `n = 13, λ = 2, c = 5` is `0` (leader `2 = -(5 + 1)⁻¹`). -/
theorem excludedLeaderIdx_runningExample13 :
    excludedLeaderIdx (by decide) unitFive13_ne_zero unitFive13_ne_neg_one unitFive13_ne_neg_two
        orderOf_unitTwo13 =
      ⟨0, by decide⟩ := by
  have hrl := rowLeader_excludedLeaderIdx_eq_or (by decide) unitFive13_ne_zero
    unitFive13_ne_neg_one unitFive13_ne_neg_two orderOf_unitTwo13
  have hinv : ((5 : ZMod 13) + 1)⁻¹ = 11 := inv_eq_of_mul_eq_one_right (by decide)
  have hval : (rowLeader unitTwo13 (excludedLeaderIdx (by decide) unitFive13_ne_zero
      unitFive13_ne_neg_one unitFive13_ne_neg_two orderOf_unitTwo13) : ZMod 13) = 2 ∨
      (rowLeader unitTwo13 (excludedLeaderIdx (by decide) unitFive13_ne_zero
        unitFive13_ne_neg_one unitFive13_ne_neg_two orderOf_unitTwo13) : ZMod 13) = 7 := by
    rcases hrl with h | h
    · left; rw [h, val_unitFive13, hinv]; decide
    · right; rw [h, val_unitFive13]; decide
  generalize hidx : excludedLeaderIdx (by decide) unitFive13_ne_zero unitFive13_ne_neg_one
    unitFive13_ne_neg_two orderOf_unitTwo13 = idx at hval
  rcases idx with ⟨k, hk⟩
  interval_cases k
  · rfl
  all_goals
    exfalso
    rcases hval with h | h <;>
      · rw [rowLeader_def, Units.val_pow_eq_pow_val, val_unitTwo13] at h
        dsimp only at h
        revert h; decide

private lemma colLeader_runningExample13_aux (k : ℕ) (hk : k < 4) :
    colLeader (by decide) unitFive13_ne_zero unitFive13_ne_neg_one unitFive13_ne_neg_two
        orderOf_unitTwo13 ⟨k, by omega⟩ =
      (2 : ZMod 13) ^ (k + 2) := by
  have hlt : (⟨k, by omega⟩ : Fin ((13 - 3) / 2)).val + 1 < (13 - 3) / 2 := by dsimp; omega
  rw [colLeader_def]
  simp only [hlt, ↓reduceDIte, excludedLeaderIdx_runningExample13]
  have hsucc :
      (((⟨0, by decide⟩ : Fin ((13 - 3) / 2)).cast (by decide)).succAbove
        (⟨k, by omega⟩ : Fin ((13 - 3) / 2 - 1))).cast (by decide) =
      (⟨k + 1, by omega⟩ : Fin ((13 - 3) / 2)) := by
    apply Fin.ext
    change (Fin.succAbove (0 : Fin 5) ⟨k, by omega⟩ : ℕ) = k + 1
    rw [Fin.succAbove_zero, Fin.val_succ]
  rw [hsucc, rowLeader_def, Units.val_pow_eq_pow_val, val_unitTwo13]

/-- Column leaders `y_β` for `n = 13, λ = 2, c = 5`: `[4, 8, 3, 6, 0]`. -/
theorem colLeader_runningExample13 :
    (fun β : Fin 5 ↦
        colLeader (by decide) unitFive13_ne_zero unitFive13_ne_neg_one unitFive13_ne_neg_two
          orderOf_unitTwo13 (β.cast (by decide))) =
      ![4, 8, 3, 6, 0] := by
  ext β
  fin_cases β
  · have h : (⟨0, by decide⟩ : Fin 5).cast (by decide) =
        (⟨0, by omega⟩ : Fin ((13 - 3) / 2)) := Fin.ext rfl
    rw [h, colLeader_runningExample13_aux 0 (by decide)]; decide
  · have h : (⟨1, by decide⟩ : Fin 5).cast (by decide) =
        (⟨1, by omega⟩ : Fin ((13 - 3) / 2)) := Fin.ext rfl
    rw [h, colLeader_runningExample13_aux 1 (by decide)]; decide
  · have h : (⟨2, by decide⟩ : Fin 5).cast (by decide) =
        (⟨2, by omega⟩ : Fin ((13 - 3) / 2)) := Fin.ext rfl
    rw [h, colLeader_runningExample13_aux 2 (by decide)]; decide
  · have h : (⟨3, by decide⟩ : Fin 5).cast (by decide) =
        (⟨3, by omega⟩ : Fin ((13 - 3) / 2)) := Fin.ext rfl
    rw [h, colLeader_runningExample13_aux 3 (by decide)]; decide
  · exact colLeader_last (by decide) unitFive13_ne_zero unitFive13_ne_neg_one
      unitFive13_ne_neg_two orderOf_unitTwo13 (by simp)

/-- Companion third coordinates `z_β` for `n = 13, λ = 2, c = 5`: `[12, 6, 7, 9, 5]`. -/
theorem colLeaderZ_runningExample13 :
    (fun β : Fin 5 ↦
        colLeaderZ (by decide) unitFive13_ne_zero unitFive13_ne_neg_one unitFive13_ne_neg_two
          orderOf_unitTwo13 (β.cast (by decide))) =
      ![12, 6, 7, 9, 5] := by
  ext β
  have hc := congrFun colLeader_runningExample13 β
  have h5inv : (5 : ZMod 13)⁻¹ = 8 := inv_eq_of_mul_eq_one_right (by decide)
  rw [colLeaderZ_def, faceThirdOfOne_def]
  fin_cases β
  all_goals
    dsimp only at hc ⊢
    rw [hc, val_unitFive13, h5inv]
    decide

private def dotInt13 (a b : ZMod 13 × ZMod 13) : ℤ :=
  if a = b then 1 else if a = (b.2, b.1) then -1 else 0

private lemma orientedEdgeDot_eq_dotInt13 (a b : ZMod 13 × ZMod 13) :
    orientedEdgeDot a b = (dotInt13 a b : ℚ) := by
  rw [orientedEdgeDot_def, dotInt13]
  split_ifs <;> norm_num

private def runningCoeffInt13 (α β : Fin 5) (i : Fin 12) : ℤ :=
  let x := (![2, 4, 8, 3, 6] : Fin 5 → ZMod 13) α
  let y := (![4, 8, 3, 6, 0] : Fin 5 → ZMod 13) β
  let z := (![12, 6, 7, 9, 5] : Fin 5 → ZMod 13) β
  let u := (2 : ZMod 13) ^ (i : ℕ)
  dotInt13 (u, u * x) (1, y) - dotInt13 (u, u * x) (1, z) + dotInt13 (u, u * x) (y, z)

private def runningBlockEntry13 : Fin 5 → Fin 5 → ℤ × ℕ :=
  ![
    ![(0, 0), (0, 0), (1, 11), (0, 0), (0, 0)],
    ![(1, 0), (1, 3), (0, 0), (0, 0), (0, 0)],
    ![(0, 0), (1, 0), (0, 0), (1, 5), (1, 9)],
    ![(1, 2), (0, 0), (1, 0), (1, 8), (0, 0)],
    ![(0, 0), (-1, 0), (-1, 11), (1, 0), (0, 0)]
  ]

private def runningBlockSpec13 (α β : Fin 5) (i : Fin 12) : ℤ :=
  let (s, k) := runningBlockEntry13 α β
  if (i : ℕ) = k then s else 0

private lemma runningCoeffInt13_eq_spec :
    ∀ α : Fin 5, ∀ β : Fin 5, ∀ i : Fin 12,
      runningCoeffInt13 α β i = runningBlockSpec13 α β i := by
  decide

private lemma reducedSBlockCoeff_runningExample13_val (α β : Fin 5) (i : Fin 12) :
    reducedSBlockCoeff (by decide) unitFive13_ne_zero unitFive13_ne_neg_one unitFive13_ne_neg_two
        orderOf_unitTwo13 (α.cast (by decide)) (β.cast (by decide)) (i.cast (by decide)) =
      (runningBlockSpec13 α β i : ℚ) := by
  rw [reducedSBlockCoeff_apply]
  have hx : (rowLeader unitTwo13 (α.cast (by decide)) : ZMod 13) =
      (![2, 4, 8, 3, 6] : Fin 5 → ZMod 13) α :=
    congrFun rowLeader_runningExample13 α
  have hy : colLeader (by decide) unitFive13_ne_zero unitFive13_ne_neg_one unitFive13_ne_neg_two
      orderOf_unitTwo13 (β.cast (by decide)) = (![4, 8, 3, 6, 0] : Fin 5 → ZMod 13) β :=
    congrFun colLeader_runningExample13 β
  have hz : colLeaderZ (by decide) unitFive13_ne_zero unitFive13_ne_neg_one unitFive13_ne_neg_two
      orderOf_unitTwo13 (β.cast (by decide)) = (![12, 6, 7, 9, 5] : Fin 5 → ZMod 13) β :=
    congrFun colLeaderZ_runningExample13 β
  have hu : ((unitTwo13 ^ ((i.cast (by decide) : Fin (13 - 1)) : ℕ) : (ZMod 13)ˣ) : ZMod 13) =
      (2 : ZMod 13) ^ (i : ℕ) := by
    rw [Fin.val_cast, Units.val_pow_eq_pow_val, val_unitTwo13]
  rw [hx, hy, hz, hu]
  dsimp only
  rw [orientedEdgeDot_eq_dotInt13, orientedEdgeDot_eq_dotInt13,
    orientedEdgeDot_eq_dotInt13, ← Int.cast_sub, ← Int.cast_add]
  exact congrArg Int.cast (runningCoeffInt13_eq_spec α β i)

private lemma circulant_unit_eq_pow (k : ℕ) (hk : k < 12) :
    Matrix.circulant (fun i : Fin 12 ↦ if (i : ℕ) = k then (1 : ℚ) else 0) =
      (Matrix.cyclicShift ℚ 12) ^ k := by
  rw [Matrix.cyclicShift_pow, Nat.mod_eq_of_lt hk]

private lemma circulant_neg_unit_eq_neg_pow (k : ℕ) (hk : k < 12) :
    Matrix.circulant (fun i : Fin 12 ↦ if (i : ℕ) = k then (-1 : ℚ) else 0) =
      -((Matrix.cyclicShift ℚ 12) ^ k) := by
  rw [← circulant_unit_eq_pow k hk, ← Matrix.circulant_neg]
  congr 1; ext i; dsimp; split_ifs <;> ring

/-- Running Example (`main_extended.tex:570`): block `B_{[3, 4]}` in `S_{13, 5}` (`α = 3`, `β = 0`)
equals `P^2`, where `P = Matrix.cyclicShift ℚ 12`. -/
theorem block34_runningExample13 :
    Matrix.circulant
        (reducedSBlockCoeff (by decide) unitFive13_ne_zero unitFive13_ne_neg_one
          unitFive13_ne_neg_two orderOf_unitTwo13 ⟨3, by decide⟩ ⟨0, by decide⟩) =
      (Matrix.cyclicShift ℚ 12) ^ 2 := by
  have hcoeff :
      reducedSBlockCoeff (by decide) unitFive13_ne_zero unitFive13_ne_neg_one
          unitFive13_ne_neg_two orderOf_unitTwo13 ⟨3, by decide⟩ ⟨0, by decide⟩ =
        fun i : Fin 12 ↦ if (i : ℕ) = 2 then 1 else 0 := by
    ext i
    have h := reducedSBlockCoeff_runningExample13_val ⟨3, by decide⟩ ⟨0, by decide⟩ i
    change reducedSBlockCoeff (by decide) unitFive13_ne_zero unitFive13_ne_neg_one
        unitFive13_ne_neg_two orderOf_unitTwo13 ⟨3, by decide⟩ ⟨0, by decide⟩ i =
      (runningBlockSpec13 ⟨3, by decide⟩ ⟨0, by decide⟩ i : ℚ) at h
    rw [h]
    dsimp [runningBlockSpec13, runningBlockEntry13]
    split_ifs <;> norm_num
  rw [hcoeff, circulant_unit_eq_pow 2 (by decide)]

private lemma circulant_runningBlockSpec13 (α β : Fin 5) :
    Matrix.circulant (fun i : Fin 12 ↦ (runningBlockSpec13 α β i : ℚ)) =
      ((runningBlockEntry13 α β).1 : ℚ) •
        (Matrix.cyclicShift ℚ 12) ^ (runningBlockEntry13 α β).2 := by
  have hk : (runningBlockEntry13 α β).2 < 12 := by
    fin_cases α <;> fin_cases β <;> decide
  have h : (fun i : Fin 12 ↦ (runningBlockSpec13 α β i : ℚ)) =
      ((runningBlockEntry13 α β).1 : ℚ) •
        (fun i : Fin 12 ↦ if (i : ℕ) = (runningBlockEntry13 α β).2 then (1 : ℚ) else 0) := by
    ext i
    dsimp [runningBlockSpec13]
    split_ifs <;> simp
  rw [h, Matrix.circulant_smul, circulant_unit_eq_pow _ hk]

private lemma eval_runningBlockSpec13 (α β : Fin 5) :
    (∑ i : Fin 12,
        ((runningBlockSpec13 α β i : ℚ) : ℂ) * (Matrix.primRootComplex 3) ^ (i : ℕ)) =
      ((runningBlockEntry13 α β).1 : ℂ) *
        (Matrix.primRootComplex 3) ^ (runningBlockEntry13 α β).2 := by
  have hk : (runningBlockEntry13 α β).2 < 12 := by
    fin_cases α <;> fin_cases β <;> decide
  calc (∑ i : Fin 12,
          ((runningBlockSpec13 α β i : ℚ) : ℂ) * (Matrix.primRootComplex 3) ^ (i : ℕ))
      = ∑ i : Fin 12,
          ((if (i : ℕ) = (runningBlockEntry13 α β).2 then ((runningBlockEntry13 α β).1 : ℂ)
            else 0) * (Matrix.primRootComplex 3) ^ (i : ℕ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [runningBlockSpec13]
        split_ifs <;> simp
    _ = ((runningBlockEntry13 α β).1 : ℂ) *
          (Matrix.primRootComplex 3) ^ (runningBlockEntry13 α β).2 :=
        sum_fin_ite_eq hk _ _

/-- Running Example (`main_extended.tex:766–777`): complete verification of every block `B_{[x, y]}`
of `S_{13, 5}` in terms of `P = Matrix.cyclicShift ℚ 12`. -/
theorem reducedSBlock_runningExample13 (α β : Fin 5) :
    Matrix.circulant
        (reducedSBlockCoeff (by decide) unitFive13_ne_zero unitFive13_ne_neg_one
          unitFive13_ne_neg_two orderOf_unitTwo13 (α.cast (by decide)) (β.cast (by decide))) =
      let P := Matrix.cyclicShift ℚ 12
      (![
        ![0, 0, P ^ 11, 0, 0],
        ![1, P ^ 3, 0, 0, 0],
        ![0, 1, 0, P ^ 5, P ^ 9],
        ![P ^ 2, 0, 1, P ^ 8, 0],
        ![0, -1, -(P ^ 11), 1, 0]
      ] : Matrix (Fin 5) (Fin 5) (Matrix (Fin 12) (Fin 12) ℚ)) α β := by
  have hcirc :
      Matrix.circulant (reducedSBlockCoeff (by decide) unitFive13_ne_zero unitFive13_ne_neg_one
          unitFive13_ne_neg_two orderOf_unitTwo13 (α.cast (by decide)) (β.cast (by decide))) =
        Matrix.circulant (fun i : Fin 12 ↦ (runningBlockSpec13 α β i : ℚ)) := by
    congr 1; ext i; exact reducedSBlockCoeff_runningExample13_val α β i
  rw [hcirc, circulant_runningBlockSpec13 α β]
  fin_cases α <;> fin_cases β <;>
    simp only [runningBlockEntry13, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg,
      zero_smul, one_smul, neg_smul, pow_zero]

/-- Running Example (`main_extended.tex:785–797`): complete entrywise verification of
`\underline{S}_{13, 5}(ω_3)` where `ω_3 = Matrix.primRootComplex 3`. -/
theorem reducedSEval_runningExample13_omega3 (α β : Fin 5) :
    reducedSEval (by decide) unitFive13_ne_zero unitFive13_ne_neg_one unitFive13_ne_neg_two
        orderOf_unitTwo13 (Matrix.primRootComplex 3) (α.cast (by decide)) (β.cast (by decide)) =
      let w := Matrix.primRootComplex 3
      (![
        ![0, 0, w ^ 2, 0, 0],
        ![1, 1, 0, 0, 0],
        ![0, 1, 0, w ^ 2, 1],
        ![w ^ 2, 0, 1, w ^ 2, 0],
        ![0, -1, -(w ^ 2), 1, 0]
      ] : Matrix (Fin 5) (Fin 5) ℂ) α β := by
  have hw3 : (Matrix.primRootComplex 3) ^ 3 = 1 := Matrix.primRootComplex_pow_self 3
  have hw5 : (Matrix.primRootComplex 3) ^ 5 = (Matrix.primRootComplex 3) ^ 2 := by
    calc (Matrix.primRootComplex 3) ^ 5
        = (Matrix.primRootComplex 3) ^ 3 * (Matrix.primRootComplex 3) ^ 2 := by ring
      _ = (Matrix.primRootComplex 3) ^ 2 := by rw [hw3, one_mul]
  have hw8 : (Matrix.primRootComplex 3) ^ 8 = (Matrix.primRootComplex 3) ^ 2 := by
    calc (Matrix.primRootComplex 3) ^ 8
        = ((Matrix.primRootComplex 3) ^ 3) ^ 2 * (Matrix.primRootComplex 3) ^ 2 := by ring
      _ = (Matrix.primRootComplex 3) ^ 2 := by rw [hw3, one_pow, one_mul]
  have hw9 : (Matrix.primRootComplex 3) ^ 9 = 1 := by
    calc (Matrix.primRootComplex 3) ^ 9 = ((Matrix.primRootComplex 3) ^ 3) ^ 3 := by ring
      _ = 1 := by rw [hw3, one_pow]
  have hw11 : (Matrix.primRootComplex 3) ^ 11 = (Matrix.primRootComplex 3) ^ 2 := by
    calc (Matrix.primRootComplex 3) ^ 11
        = ((Matrix.primRootComplex 3) ^ 3) ^ 3 * (Matrix.primRootComplex 3) ^ 2 := by ring
      _ = (Matrix.primRootComplex 3) ^ 2 := by rw [hw3, one_pow, one_mul]
  rw [reducedSEval_apply]
  have hsum :
      (∑ i : Fin (13 - 1),
        (reducedSBlockCoeff (by decide) unitFive13_ne_zero unitFive13_ne_neg_one
          unitFive13_ne_neg_two orderOf_unitTwo13 (α.cast (by decide)) (β.cast (by decide))
          i : ℂ) * (Matrix.primRootComplex 3) ^ (i : ℕ)) =
        ∑ i : Fin 12,
          ((runningBlockSpec13 α β i : ℚ) : ℂ) * (Matrix.primRootComplex 3) ^ (i : ℕ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hval := reducedSBlockCoeff_runningExample13_val α β (i.cast (by decide))
    change reducedSBlockCoeff (by decide) unitFive13_ne_zero unitFive13_ne_neg_one
        unitFive13_ne_neg_two orderOf_unitTwo13 (α.cast (by decide)) (β.cast (by decide)) i =
      (runningBlockSpec13 α β i : ℚ) at hval
    rw [hval]
  rw [hsum, eval_runningBlockSpec13 α β]
  fin_cases α <;> fin_cases β <;>
    simp only [runningBlockEntry13, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg,
      zero_mul, one_mul, neg_mul, pow_zero, hw3, hw5, hw8, hw9, hw11]

end RunningExample

end Papers.arxiv_2011_09936
