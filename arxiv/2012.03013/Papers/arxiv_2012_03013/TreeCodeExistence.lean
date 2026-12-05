module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pavel Pudlák, "On matrices potentially useful for tree codes", arXiv:2012.03013 (v1),
https://arxiv.org/abs/2012.03013v1. Original paper copyright (c) 2020 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2012_03013.RandomFullRank
public import Papers.arxiv_2012_03013.TreeCodeConstruction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-!
# End-to-End Tree Code Existence and Concrete Domain Witnesses

This module combines the randomized full-rank block matrix existence theorems from
`Papers.arxiv_2012_03013.RandomFullRank` with the normal-form tree code constructions of
`Papers.arxiv_2012_03013.TreeCodeConstruction` to state the end-to-end existence theorem for
linear `(2t + 1, t)`-tree codes over quadratic-size fields (Proposition 3), the combined
`(3, 1)`-tree code existence (Propositions 1 and 2), the triangular total nonsingularity bridge for
`Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : F)`, and concrete non-vacuity witnesses on finite
prime fields and `ℚ`.

## Main declarations

* `Papers.arxiv_2012_03013.proposition_three_treeCode`: full Proposition 3 (`1 ≤ t`, `1 ≤ n`,
  `|F| ≥ 2 * n ^ 2`) producing a linear `(2t + 1, t)`-tree code `C` of block length `n` over `F`
  with rate `t / (2t + 1)`, minimum relative distance `> 1 / 2` (hence `≥ 1 / 2`), and
  `rate + δ ≥ 1 - 1 / (4t + 2)`.
* `Papers.arxiv_2012_03013.exists_linearTreeCode_three_one_of_card`: combined Propositions 1 and 2
  producing a linear `(3, 1)`-tree code over any field `F` with `|F| ≥ 2 * n ^ 2`.
* `Papers.arxiv_2012_03013.isTriangularTotallyNonsingular_lowerPascal`: bridges the `n × n`
  lower-triangular Pascal matrix over any characteristic-zero field `F` to
  `IsTriangularTotallyNonsingular`.
* `Papers.arxiv_2012_03013.pascal_treeCode_props`: verifies that
  `blockColCode (interleaveIdentity (pascalBlockMatrix n F))` is a linear `(3, 1)`-tree code over
  any characteristic-zero field `F` (`1 ≤ n`) with rate `1 / 3` and distance `> 1 / 2`.
* `Papers.arxiv_2012_03013.proposition_three_zmod11_witness`,
  `Papers.arxiv_2012_03013.proposition_four_singleton_zmod11_witness`,
  `Papers.arxiv_2012_03013.proposition_two_finiteField_sequence_witness`, and
  `Papers.arxiv_2012_03013.pascal_rat_witness`: concrete non-vacuity witnesses on `ZMod 11`,
  growing prime-field sequences `ZMod (p n)`, and `ℚ`.

## Source correspondence

Compiled source `matrices.tex` (`arXiv:2012.03013v1`):
* Section 1 (`L30`) & Section 3 (`L156`): triangular total nonsingularity of the Pascal matrix over
  characteristic-zero fields (`ℚ`, `ℝ`) and its `(2, 1)`-block restriction.
* Section 3, Propositions 1 & 2 (, , `L110-L198`): `(3, 1)`-tree code
  existence for `|F| ≥ 2n^2` and asymptotic probability `→ 1` for growing finite fields.
* Section 4, Proposition 3 (`L213-L234`): complete end-to-end existence of `(2t + 1, t)`-tree
  codes with rate `t / (2t + 1)`, distance `≥ 1 / 2` (in fact `> 1 / 2`), and
  `r + δ ≥ 1 - 1 / (4t + 2)` when `|F| ≥ 2n^2`.

## Formalization Notes

None (Proposition 3 uses the corrected failure-event sense from `Papers.arxiv_2012_03013.Errata`
via `Papers.arxiv_2012_03013.RandomFullRank`).
-/

public section

namespace Papers.arxiv_2012_03013

/-! ### 1. End-to-end existence theorems (Propositions 1–3) -/

/-- **Proposition 3 (`matrices.tex:213-218`)**: For all `1 ≤ t`, `1 ≤ n`, and every field `F`
with `|F| ≥ 2 * n ^ 2`, there exists a linear `(2t + 1, t)`-tree code `C` of block length `n` over
`F` with rate `t / (2t + 1)` and minimum block relative distance strictly greater than `1 / 2`
(hence `≥ 1 / 2`), so that `treeCodeRate C + treeCodeMinRelDist C ≥ 1 - 1 / (4t + 2)`. -/
theorem proposition_three_treeCode {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n)
    {F : Type*} [Field F] (hF : ((2 * n ^ 2 : ℕ) : ENat) ≤ ENat.card F) :
    ∃ C : TauCeti.LinearCode F (Fin n × Fin (2 * t + 1)),
      IsLinearTreeCode n (2 * t + 1) t C ∧
        treeCodeRate C = (t : ℝ) / ((2 * t + 1 : ℕ) : ℝ) ∧
        1 / 2 ≤ treeCodeMinRelDist C ∧
        1 / 2 < treeCodeMinRelDist C ∧
        1 - 1 / ((4 * t + 2 : ℕ) : ℝ) ≤ treeCodeRate C + treeCodeMinRelDist C := by
  obtain ⟨M, hM⟩ := exists_isBlockTriangularTotallyFullRank_succ ht hn hF
  obtain ⟨C, hCode, hRate, hDistLt, hDistLe, hSum⟩ :=
    exists_linearTreeCode_two_mul_add_one ht hn hM
  exact ⟨C, hCode, hRate, hDistLe, hDistLt, hSum⟩

/-- Combined Propositions 1 and 2 (`matrices.tex:110-156`): for every `1 ≤ n` and every field `F`
with `|F| ≥ 2 * n ^ 2`, there exists a linear `(3, 1)`-tree code `C` of block length `n` over `F`
having rate `1 / 3` and minimum block relative distance strictly greater than `1 / 2`. -/
theorem exists_linearTreeCode_three_one_of_card {n : ℕ} (hn : 1 ≤ n)
    {F : Type*} [Field F] (hF : ((2 * n ^ 2 : ℕ) : ENat) ≤ ENat.card F) :
    ∃ C : TauCeti.LinearCode F (Fin n × Fin 3),
      IsLinearTreeCode n 3 1 C ∧
        treeCodeRate C = 1 / 3 ∧
        1 / 2 < treeCodeMinRelDist C := by
  obtain ⟨M, hM⟩ := exists_isBlockTriangularTotallyFullRank_two_one hn hF
  exact proposition_one_treeCode hn hM

/-! ### 2. Characteristic-zero Pascal matrix bridges -/

/-- Over any characteristic-zero field `F` (such as `ℚ` or `ℝ`), the `n × n` lower-triangular
Pascal matrix `Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : F)` is triangular totally
nonsingular. -/
theorem isTriangularTotallyNonsingular_lowerPascal (n : ℕ) (F : Type*) [Field F] [CharZero F] :
    IsTriangularTotallyNonsingular (Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : F)) := by
  rw [isTriangularTotallyNonsingular_iff_field]
  refine ⟨(isConsistentWith_triangularPattern_iff_isLowerTriangular _).mpr ?_,
    fun _ _ _ hr hc hAdm ↦ ?_⟩
  · intro i j hij
    have hlt : i.1 < j.1 := hij
    simp [Nat.choose_eq_zero_of_lt hlt]
  · exact Matrix.det_submatrix_lowerPascal_ne_zero hr hc
      ((isAdmissible_submatrix_triangularPattern_iff hr hc).mp hAdm)

/-- Over any characteristic-zero field `F` and block length `1 ≤ n`, interleaving the Pascal
`(2, 1)`-block matrix `pascalBlockMatrix n F` with the identity yields an explicit linear
`(3, 1)`-tree code of rate `1 / 3` and minimum block relative distance strictly greater than
`1 / 2`. -/
theorem pascal_treeCode_props {n : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F] [CharZero F] :
    let C := blockColCode (interleaveIdentity (pascalBlockMatrix n F))
    IsLinearTreeCode n 3 1 C ∧
      treeCodeRate C = 1 / 3 ∧
      1 / 2 < treeCodeMinRelDist C := by
  dsimp only
  have hM : IsBlockTriangularTotallyFullRank (pascalBlockMatrix n F) :=
    isBlockTriangularTotallyFullRank_pascalBlockMatrix n
  refine ⟨isLinearTreeCode_blockColCode_normalFormExtend (by decide : 1 ≤ 3)
      hM.isBlockConsistentWith, ?_,
    lt_half_treeCodeMinRelDist_blockColCode_normalFormExtend hn (by decide) (by decide) hM⟩
  simpa using treeCodeRate_blockColCode_normalFormExtend hn (by decide : 1 ≤ 3)
    hM.isBlockConsistentWith

/-! ### 3. Concrete intended-domain non-vacuity witnesses -/

section ZMod11Witness

local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Concrete finite-field witness for Proposition 3: over `ZMod 11` (`11 ≥ 2 * 2 ^ 2 = 8`), there
exists a linear `(5, 2)`-tree code `C` of block length `2` with rate `2 / 5`, minimum relative
distance `> 1 / 2`, and `treeCodeRate C + treeCodeMinRelDist C ≥ 9 / 10`. -/
theorem proposition_three_zmod11_witness :
    ∃ C : TauCeti.LinearCode (ZMod 11) (Fin 2 × Fin 5),
      IsLinearTreeCode 2 5 2 C ∧
        treeCodeRate C = 2 / 5 ∧
        1 / 2 < treeCodeMinRelDist C ∧
        (9 : ℝ) / 10 ≤ treeCodeRate C + treeCodeMinRelDist C := by
  have hCard : ((2 * 2 ^ 2 : ℕ) : ENat) ≤ ENat.card (ZMod 11) := by
    rw [ENat.card_eq_coe_fintype_card, ZMod.card]
    norm_num
  obtain ⟨C, hCode, hRate, _, hDist, hSum⟩ :=
    proposition_three_treeCode (t := 2) (n := 2) (by decide) (by decide) (F := ZMod 11) hCard
  refine ⟨C, hCode, ?_, hDist, ?_⟩
  · simpa using hRate
  · have hEq : (9 : ℝ) / 10 = 1 - 1 / ((4 * 2 + 2 : ℕ) : ℝ) := by norm_num
    linarith

/-- Concrete finite-field witness showing that the asymptotic Singleton bound (Proposition 4) is
jointly inhabited with `0 < t < s`, `1 ≤ n`, and a nontrivial linear `(5, 2)`-tree code over
`ZMod 11` of block length `2` (`2 * 2 ^ 2 ≤ 11`). -/
theorem proposition_four_singleton_zmod11_witness :
    ∃ c : ℝ, 0 < c ∧ ∃ C : TauCeti.LinearCode (ZMod 11) (Fin 2 × Fin 5),
      IsLinearTreeCode 2 5 2 C ∧
        treeCodeRate C = 2 / 5 ∧
        1 / 2 < treeCodeMinRelDist C ∧
        treeCodeRate C + treeCodeMinRelDist C ≤ 1 + 1 / (c * 2) := by
  obtain ⟨c, hc, hBound⟩ := linearTreeCode_singleton_bound (s := 5) (t := 2) (by decide) (by decide)
  obtain ⟨C, hCode, hRate, hDist, _⟩ := proposition_three_zmod11_witness
  refine ⟨c, hc, C, hCode, hRate, hDist, ?_⟩
  simpa using hBound 2 (by decide) (ZMod 11) C hCode

end ZMod11Witness

/-- Concrete asymptotic prime-field witness for Proposition 2: there exists a sequence of finite
fields `F : ℕ → Type` satisfying `n ^ 2 / |F n| → 0` and therefore having the total full rank
probability tend to `1` as `n → ∞`. -/
theorem proposition_two_finiteField_sequence_witness :
    ∃ (F : ℕ → Type) (_ : ∀ n, Field (F n)) (_ : ∀ n, Fintype (F n))
      (_ : ∀ n, DecidableEq (F n)),
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / (Fintype.card (F n) : ℝ))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ blockProb (a := 2) (b := 1) (triangularPattern n) (Finset.mem_univ (0 : F n))
          {M | IsBlockTriangularTotallyFullRank M}) Filter.atTop (nhds 1) := by
  classical
  choose p hpLe hpPrime using fun n : ℕ ↦ Nat.exists_infinite_primes (2 * n ^ 3 + 2)
  have : ∀ n : ℕ, Fact (Nat.Prime (p n)) := fun n ↦ ⟨hpPrime n⟩
  have hRate : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / (Fintype.card (ZMod (p n)) : ℝ))
      Filter.atTop (nhds 0) := by
    have hNonneg : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) ^ 2 / (Fintype.card (ZMod (p n)) : ℝ) :=
      fun n ↦ by positivity
    have hUpper : ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ) ^ 2 / (Fintype.card (ZMod (p n)) : ℝ) ≤ 1 / (2 * (n : ℝ)) := by
      rw [Filter.eventually_atTop]
      refine ⟨1, fun n hn ↦ ?_⟩
      rw [ZMod.card]
      have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpReal : (2 : ℝ) * (n : ℝ) ^ 3 + 2 ≤ (p n : ℝ) := by exact_mod_cast hpLe n
      have hDenPos : (0 : ℝ) < (p n : ℝ) := Nat.cast_pos.mpr (hpPrime n).pos
      rw [div_le_div_iff₀ hDenPos (mul_pos (by norm_num) hnPos)]
      nlinarith
    have hTendstoZero : Filter.Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) Filter.atTop (nhds 0) := by
      have hEq : (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) = fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ)⁻¹ := by
        ext n; ring
      rw [hEq]
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTendstoZero
      (Filter.Eventually.of_forall hNonneg) hUpper
  exact ⟨fun n ↦ ZMod (p n), inferInstance, inferInstance, inferInstance, hRate,
    prob_isBlockTriangularTotallyFullRank_two_one_tendsto_one (fun n ↦ ZMod (p n)) hRate⟩

/-- Concrete characteristic-zero witness on `ℚ` for block length `3`: the `3 × 3`
lower-triangular Pascal matrix is triangular totally nonsingular, and
`interleaveIdentity (pascalBlockMatrix 3 ℚ)` generates a linear `(3, 1)`-tree code of rate `1 / 3`
and minimum relative distance `> 1 / 2`. -/
theorem pascal_rat_witness :
    IsTriangularTotallyNonsingular (Matrix.of fun (i j : Fin 3) ↦ (i.1.choose j.1 : ℚ)) ∧
      IsLinearTreeCode 3 3 1 (blockColCode (interleaveIdentity (pascalBlockMatrix 3 ℚ))) ∧
      treeCodeRate (blockColCode (interleaveIdentity (pascalBlockMatrix 3 ℚ))) = 1 / 3 ∧
      1 / 2 < treeCodeMinRelDist
        (blockColCode (interleaveIdentity (pascalBlockMatrix 3 ℚ))) :=
  ⟨isTriangularTotallyNonsingular_lowerPascal 3 ℚ, pascal_treeCode_props (by decide) ℚ⟩

end Papers.arxiv_2012_03013
