module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md. Shariful Islam, Md. Robiul Islam, Md.
   Shorif Hossan, Md. Hasan Kibria, "Binomial Coefficients in a Row of Pascal's Triangle from
   Extension of Power of Eleven: Newton's Unfinished Work", arXiv:2005.14490 (v1),
   https://arxiv.org/abs/2005.14490v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2005_14490.MainTheorem
import Mathlib.Tactic

/-!
# Worked Examples from `arXiv:2005.14490v1`

Formal verification of the concrete examples and boundary-failure illustrations in Sections II
and III of Md. Shariful Islam, Md. Robiul Islam, Md. Shorif Hossan, and Md. Hasan Kibria,
*Binomial Coefficients in a Row of Pascal's Triangle from Extension of Power of Eleven:
Newton's Unfinished Work* (`arXiv:2005.14490v1`), covering `n = 0, …, 7`, `n = 9, 10`,
`n = 15`, `n = 16`, and `n = 51`.

## Main declarations

- `Papers.arxiv_2005_14490.example_pascalRows_zero_to_six`: rows `0` through `6` of Pascal's
  triangle (Figure 1, `main.tex:146–151`).
- `Papers.arxiv_2005_14490.example_powers_of_eleven` and
  `Papers.arxiv_2005_14490.example_eleven_pow_five_fails`: powers `11^1, …, 11^4` and carry
  overflow at `11^5 = 161051` (`main.tex:153–179`).
- `Papers.arxiv_2005_14490.example_powers_of_101` and
  `Papers.arxiv_2005_14490.example_101_pow_nine_fails`: powers `101^5, 101^6, 101^7` and
  carry overflow at `101^9 = 1093685272684360901` (`main.tex:180–219`).
- `Papers.arxiv_2005_14490.example_1001_pow_nine` and
  `Papers.arxiv_2005_14490.example_1001_pow_ten`: rows `9` and `10` from `1001^9` and
  `1001^10` (`main.tex:220–256, 267–268`).
- `Papers.arxiv_2005_14490.example_10001_pow_fifteen`: row `15` from `10001^15`
  (`main.tex:270–277`).
- `Papers.arxiv_2005_14490.example_100001_pow_sixteen`: row `16` from `100001^16`
  (`main.tex:278–283`).
- `Papers.arxiv_2005_14490.example_row_fifty_one_central`: `Θ(51) = 14`,
  `extendedElevenBase 51 = 1000000000000001`, central binomial coefficient
  `Nat.choose 51 25 = 247959266474052`, and full row `51` recovery (`main.tex:283–350`).

## Source correspondence

- `main.tex` Section II (, lines 146–256)
  and Section III (lines 267–350).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2005_14490

private lemma zeroCount_eq_of_bounds {n k : ℕ}
    (hlo : 10 ^ k ≤ Nat.choose n (n / 2)) (hhi : Nat.choose n (n / 2) < 10 ^ (k + 1)) :
    zeroCount n = k := by
  rw [zeroCount_eq_natLog,
    Nat.log_eq_iff (Or.inr ⟨by decide, Nat.ne_of_gt (Nat.choose_pos (Nat.div_le_self n 2))⟩)]
  exact ⟨hlo, hhi⟩

/-! ### Figure 1: Rows `0` through `6` of Pascal's Triangle (`main.tex:146–151`) -/

/-- Verification of rows `0` through `6` of Pascal's triangle shown in Figure 1
(`main.tex:146–151`). -/
theorem example_pascalRows_zero_to_six :
    pascalRow 0 = [1] ∧
      pascalRow 1 = [1, 1] ∧
      pascalRow 2 = [1, 2, 1] ∧
      pascalRow 3 = [1, 3, 3, 1] ∧
      pascalRow 4 = [1, 4, 6, 4, 1] ∧
      pascalRow 5 = [1, 5, 10, 10, 5, 1] ∧
      pascalRow 6 = [1, 6, 15, 20, 15, 6, 1] := by
  decide

/-! ### Powers of `11` (`main.tex:153–179`) -/

/-- For `n ∈ {1, 2, 3, 4}`, `Θ(n) = 0`, so `1Θ1 = 11` and `11^1, …, 11^4` give rows `1` through
`4` of Pascal's triangle (`main.tex:153–169`). -/
theorem example_powers_of_eleven :
    zeroCount 1 = 0 ∧ zeroCount 2 = 0 ∧ zeroCount 3 = 0 ∧ zeroCount 4 = 0 ∧
      extendedElevenBase 1 ^ 1 = 11 ∧
      extendedElevenBase 2 ^ 2 = 121 ∧
      extendedElevenBase 3 ^ 3 = 1331 ∧
      extendedElevenBase 4 ^ 4 = 14641 ∧
      (List.range 5).map (fun k => digitBlock 1 (11 ^ 4) (k + 1)) = [1, 4, 6, 4, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact zeroCount_eq_of_bounds (by decide) (by decide)
  · exact zeroCount_eq_of_bounds (by decide) (by decide)
  · exact zeroCount_eq_of_bounds (by decide) (by decide)
  · exact zeroCount_eq_of_bounds (by decide) (by decide)
  · have h : zeroCount 1 = 0 := zeroCount_eq_of_bounds (by decide) (by decide)
    simp [extendedElevenBase, h]
  · have h : zeroCount 2 = 0 := zeroCount_eq_of_bounds (by decide) (by decide)
    simp [extendedElevenBase, h]
  · have h : zeroCount 3 = 0 := zeroCount_eq_of_bounds (by decide) (by decide)
    simp [extendedElevenBase, h]
  · have h : zeroCount 4 = 0 := zeroCount_eq_of_bounds (by decide) (by decide)
    simp [extendedElevenBase, h]
  · decide

/-- Carry overflow at `n = 5` (`main.tex:172–179`): `11^5 = 161051`, whose 3rd single-digit block
from the right is `0 ≠ 10 = Nat.choose 5 2`. -/
theorem example_eleven_pow_five_fails :
    11 ^ 5 = 161051 ∧ digitBlock 1 (11 ^ 5) 3 = 0 ∧ Nat.choose 5 2 = 10 := by
  decide

/-! ### Powers of `101` (`main.tex:180–219`) -/

/-- For `n ∈ {5, 6, 7}`, `Θ(n) = 1`, so `1Θ1 = 101` and partitioning `101^5`, `101^6`, and
`101^7` into 2-digit blocks from the right recovers rows `5`, `6`, and `7` (`main.tex:204–214`). -/
theorem example_powers_of_101 :
    zeroCount 5 = 1 ∧ zeroCount 6 = 1 ∧ zeroCount 7 = 1 ∧
      101 ^ 5 = 10510100501 ∧
      101 ^ 6 = 1061520150601 ∧
      101 ^ 7 = 107213535210701 ∧
      (List.range 6).map (fun k => digitBlock 2 (101 ^ 5) (k + 1)) = pascalRow 5 ∧
      (List.range 7).map (fun k => digitBlock 2 (101 ^ 6) (k + 1)) = pascalRow 6 ∧
      (List.range 8).map (fun k => digitBlock 2 (101 ^ 7) (k + 1)) = pascalRow 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact zeroCount_eq_of_bounds (by decide) (by decide)
  · exact zeroCount_eq_of_bounds (by decide) (by decide)
  · exact zeroCount_eq_of_bounds (by decide) (by decide)
  · norm_num
  · norm_num
  · norm_num
  · decide
  · decide
  · decide

/-- Carry overflow at `n = 9` (`main.tex:216–219`): `101^9 = 1093685272684360901`, whose 5th
2-digit block from the right is `26 ≠ 126 = Nat.choose 9 4`. -/
theorem example_101_pow_nine_fails :
    101 ^ 9 = 1093685272684360901 ∧ digitBlock 2 (101 ^ 9) 5 = 26 ∧ Nat.choose 9 4 = 126 := by
  refine ⟨by norm_num, ?_, by decide⟩
  norm_num [digitBlock]

/-! ### Powers of `1001` for `n = 9, 10` (`main.tex:248–256, 267–268`) -/

/-- For `n = 9`, `Θ(9) = 2`, `1Θ1 = 1001`, `1001^9 = 1009036084126126084036009001`, and its
3-digit blocks from the right give row `9` of Pascal's triangle (`main.tex:248–253, 267`). -/
theorem example_1001_pow_nine :
    zeroCount 9 = 2 ∧
      extendedElevenBase 9 = 1001 ∧
      1001 ^ 9 = 1009036084126126084036009001 ∧
      (List.range 10).map (fun k => digitBlock 3 (1001 ^ 9) (k + 1)) =
        [1, 9, 36, 84, 126, 126, 84, 36, 9, 1] := by
  have hθ : zeroCount 9 = 2 := zeroCount_eq_of_bounds (by decide) (by decide)
  refine ⟨hθ, ?_, by norm_num, ?_⟩
  · simp [extendedElevenBase, hθ]
  · decide

/-- For `n = 10`, `Θ(10) = 2`, `1Θ1 = 1001`, `1001^10 = 1010045120210252210120045010001`, and its
3-digit blocks from the right give row `10` of Pascal's triangle (`main.tex:254–256, 267`). -/
theorem example_1001_pow_ten :
    zeroCount 10 = 2 ∧
      extendedElevenBase 10 = 1001 ∧
      1001 ^ 10 = 1010045120210252210120045010001 ∧
      (List.range 11).map (fun k => digitBlock 3 (1001 ^ 10) (k + 1)) =
        [1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1] := by
  have hθ : zeroCount 10 = 2 := zeroCount_eq_of_bounds (by decide) (by decide)
  refine ⟨hθ, ?_, by norm_num, ?_⟩
  · simp [extendedElevenBase, hθ]
  · decide

/-! ### Power of `10001` for `n = 15` (`main.tex:270–277`) -/

/-- For `n = 15`, `Θ(15) = 3`, `1Θ1 = 10001`,
`10001^15 = 1001501050455136530035005643564355005300313650455010500150001`, and its 4-digit blocks
from the right give row `15` of Pascal's triangle (`main.tex:270–277`). -/
theorem example_10001_pow_fifteen :
    zeroCount 15 = 3 ∧
      extendedElevenBase 15 = 10001 ∧
      10001 ^ 15 = 1001501050455136530035005643564355005300313650455010500150001 ∧
      (List.range 16).map (fun k => digitBlock 4 (10001 ^ 15) (k + 1)) =
        [1, 15, 105, 455, 1365, 3003, 5005, 6435, 6435, 5005, 3003, 1365, 455, 105, 15, 1] := by
  have hθ : zeroCount 15 = 3 := zeroCount_eq_of_bounds (by decide) (by decide)
  refine ⟨hθ, ?_, by norm_num, ?_⟩
  · simp only [extendedElevenBase, hθ]; rfl
  · decide

/-! ### Power of `100001` for `n = 16` (`main.tex:278–283`) -/

/-- For `n = 16`, `Θ(16) = 4`, `1Θ1 = 100001`,
`100001^16 = 100016001200056001820043680800811440128701144008008043680182000560001200001600001`,
and its 5-digit blocks from the right give row `16` of Pascal's triangle (`main.tex:278–283`). -/
theorem example_100001_pow_sixteen :
    zeroCount 16 = 4 ∧
      extendedElevenBase 16 = 100001 ∧
      100001 ^ 16 =
        100016001200056001820043680800811440128701144008008043680182000560001200001600001 ∧
      (List.range 17).map (fun k => digitBlock 5 (100001 ^ 16) (k + 1)) =
        [1, 16, 120, 560, 1820, 4368, 8008, 11440, 12870,
         11440, 8008, 4368, 1820, 560, 120, 16, 1] := by
  have hθ : zeroCount 16 = 4 := zeroCount_eq_of_bounds (by decide) (by decide)
  refine ⟨hθ, ?_, by norm_num, ?_⟩
  · simp only [extendedElevenBase, hθ]; rfl
  · decide

/-! ### Power of `1000000000000001` for `n = 51` (`main.tex:283–350`) -/

/-- For `n = 51`, `Θ(51) = 14`, `1Θ1 = 1000000000000001`, the two central binomial coefficients
`Nat.choose 51 25` and `Nat.choose 51 26` equal `247959266474052`, and partitioning
`1000000000000001^51` into 15-digit blocks from the right recovers row `51` of Pascal's
triangle (`main.tex:283–350`). -/
theorem example_row_fifty_one_central :
    zeroCount 51 = 14 ∧
      extendedElevenBase 51 = 1000000000000001 ∧
      Nat.choose 51 25 = 247959266474052 ∧
      digitBlock 15 (1000000000000001 ^ 51) 26 = 247959266474052 ∧
      digitBlock 15 (1000000000000001 ^ 51) 27 = 247959266474052 ∧
      (List.range 52).map (fun k => digitBlock 15 (1000000000000001 ^ 51) (k + 1)) =
        pascalRow 51 := by
  have hθ : zeroCount 51 = 14 := by
    refine zeroCount_eq_of_bounds ?_ ?_
    · decide
    · decide
  have hbase : extendedElevenBase 51 = 1000000000000001 := by
    simp only [extendedElevenBase, hθ]; rfl
  have hrow :
      (List.range 52).map (fun k => digitBlock 15 (1000000000000001 ^ 51) (k + 1)) =
        pascalRow 51 := by
    simpa [hθ, hbase] using theorem1_pascalRow_eq_digitBlocks 51
  refine ⟨hθ, hbase, by decide, ?_, ?_, hrow⟩
  · have h26 := theorem1_digitBlock_eq_choose 51 26 (by decide)
    rw [hθ, hbase] at h26
    exact h26.trans (by decide)
  · have h27 := theorem1_digitBlock_eq_choose 51 27 (by decide)
    rw [hθ, hbase] at h27
    exact h27.trans (by decide)

end Papers.arxiv_2005_14490
