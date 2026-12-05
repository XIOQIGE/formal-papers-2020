module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Vladimir Belavin, Gleb
   Koshevoy, "Periods of the multiple Berglund–Hübsch–Krawitz mirrors", arXiv:2012.03320
   (arXiv:2012.03320v2), https://arxiv.org/abs/2012.03320, DOI:
   https://doi.org/10.1007/s11005-021-01439-5. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03320.Defs
public import PaperLib.AlgebraicGeometry.Singularity.AtomicExponent

/-!
# Appendix Table 1: The 111 Loop–Chain Calabi–Yau Mirror Pairs

Verbatim transcription and kernel-checked verification of all $111$ five-variable loop--chain
Calabi--Yau threefold pairs ($N = 1, \dots, 111$) sharing an ambient weighted projective space
$\mathbb{P}^4(k_0, k_1, k_2, k_3, k_4)$, formalized from `arXiv:2012.03320v2`
(`revised_version.tex`, Appendix Table 1) under standard Lean axioms.

## Main declarations

- **Row representation and table lookup**:
  - `vec5`, `LoopChainMirrorRow`, `table1Rows`, `table1Rows_zero`, `table1Rows_three`,
    `table1Rows_four`.
- **Structural and arithmetic properties over `Fin 111`**:
  - `table1Rows_kShared_last_eq_one`, `table1Rows_kShared_pos`, `table1Rows_kMirLoop_pos`,
    `table1Rows_kMirChain_pos`, `table1Rows_aLoop_ge_two`, `table1Rows_aChain_ge_two`,
    `table1Rows_isCanonicalExponentTuple_aLoop`, `table1Rows_isCanonicalExponentTuple_aChain`,
    `table1Rows_aLoop_eq_aChain_init`, `table1Rows_gcd_kShared_eq_one`,
    `table1Rows_gcd_kMirLoop_eq_one`, `table1Rows_gcd_kMirChain_eq_one`.
- **Calabi–Yau quasi-homogeneity equations and `PaperLib` bridges**:
  - `table1Rows_loop_sum_mul_eq`, `table1Rows_chain_sum_mul_eq`,
    `table1Rows_loopTranspose_sum_mul_eq`, `table1Rows_chainTranspose_sum_mul_eq`,
    `table1Rows_loop_isNonsingularExponent`, `table1Rows_loop_hasPositiveRationalWeights`,
    `table1Rows_loop_isStrictCalabiYauExponent`, `table1Rows_loop_clearedWeight`,
    `table1Rows_loop_clearedWeightDegree`, `table1Rows_chain_isNonsingularExponent`,
    `table1Rows_chain_hasPositiveRationalWeights`, `table1Rows_chain_isStrictCalabiYauExponent`,
    `table1Rows_chain_clearedWeight`, `table1Rows_chain_clearedWeightDegree`,
    `table1Rows_loopTranspose_isNonsingularExponent`,
    `table1Rows_loopTranspose_hasPositiveRationalWeights`,
    `table1Rows_loopTranspose_isStrictCalabiYauExponent`,
    `table1Rows_loopTranspose_clearedWeight`, `table1Rows_loopTranspose_clearedWeightDegree`,
    `table1Rows_chainTranspose_isNonsingularExponent`,
    `table1Rows_chainTranspose_hasPositiveRationalWeights`,
    `table1Rows_chainTranspose_isStrictCalabiYauExponent`,
    `table1Rows_chainTranspose_clearedWeight`, `table1Rows_chainTranspose_clearedWeightDegree`,
    `table1Rows_loop_clearedWeight_eq_chain`, `table1Rows_loop_clearedWeightDegree_eq_chain`.

## Source correspondence

Specification file: `revised_version.tex`, Appendix Table 1
(`\label{table:Chain-Loop-Mirrors}`, L787–L912), Section 2, and Section 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03320

open Matrix

section TableData

/-- Five-component tuple `Fin 5 → ℕ` built from five natural numbers. -/
@[expose]
def vec5 (a₀ a₁ a₂ a₃ a₄ : ℕ) : Fin 5 → ℕ
  | ⟨0, _⟩ => a₀
  | ⟨1, _⟩ => a₁
  | ⟨2, _⟩ => a₂
  | ⟨3, _⟩ => a₃
  | ⟨4, _⟩ => a₄

/-- Zeroth entry of `vec5`. -/
@[simp, grind =] theorem vec5_zero (a₀ a₁ a₂ a₃ a₄ : ℕ) : vec5 a₀ a₁ a₂ a₃ a₄ 0 = a₀ := rfl

/-- First entry of `vec5`. -/
@[simp, grind =] theorem vec5_one (a₀ a₁ a₂ a₃ a₄ : ℕ) : vec5 a₀ a₁ a₂ a₃ a₄ 1 = a₁ := rfl

/-- Second entry of `vec5`. -/
@[simp, grind =] theorem vec5_two (a₀ a₁ a₂ a₃ a₄ : ℕ) : vec5 a₀ a₁ a₂ a₃ a₄ 2 = a₂ := rfl

/-- Third entry of `vec5`. -/
@[simp, grind =] theorem vec5_three (a₀ a₁ a₂ a₃ a₄ : ℕ) : vec5 a₀ a₁ a₂ a₃ a₄ 3 = a₃ := rfl

/-- Fourth entry of `vec5`. -/
@[simp, grind =] theorem vec5_four (a₀ a₁ a₂ a₃ a₄ : ℕ) : vec5 a₀ a₁ a₂ a₃ a₄ 4 = a₄ := rfl

/-- A row of Appendix Table 1, recording a pair of
five-variable chain and loop invertible potentials sharing an ambient weighted projective space
$\mathbb{P}^4(k_0, k_1, k_2, k_3, k_4)$ along with their mirror weights $k(2)$ and $k(1)$. -/
@[ext]
structure LoopChainMirrorRow where
  /-- Mirror chain weights $\{k_i(2)\}$ for $C(A^C)^{\mathsf{T}}$. -/
  kMirChain : Fin 5 → ℕ
  /-- Chain exponent tuple $\{A_i\}^C = \{A_i\}^{C(\mathrm{mir})}$. -/
  aChain : Fin 5 → ℕ
  /-- Shared weighted projective space weights $\{k_i\}$. -/
  kShared : Fin 5 → ℕ
  /-- Loop exponent tuple $\{A_i\}^L = \{A_i\}^{L(\mathrm{mir})}$. -/
  aLoop : Fin 5 → ℕ
  /-- Mirror loop weights $\{k_i(1)\}$ for $L(A^L)^{\mathsf{T}}$. -/
  kMirLoop : Fin 5 → ℕ

private structure RawRow where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ
  k0 : ℕ
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ
  k4 : ℕ
  b0 : ℕ
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ
  b4 : ℕ
  l0 : ℕ
  l1 : ℕ
  l2 : ℕ
  l3 : ℕ
  l4 : ℕ
  deriving DecidableEq

private def rawRowToRow (r : RawRow) : LoopChainMirrorRow where
  kMirChain := vec5 r.c0 r.c1 r.c2 r.c3 r.c4
  aChain := vec5 r.a0 r.a1 r.a2 r.a3 r.a4
  kShared := vec5 r.k0 r.k1 r.k2 r.k3 r.k4
  aLoop := vec5 r.b0 r.b1 r.b2 r.b3 r.b4
  kMirLoop := vec5 r.l0 r.l1 r.l2 r.l3 r.l4

private def table1Raw : Vector RawRow 111 := #v[
  ⟨126, 42, 70, 13, 1, 2, 3, 3, 14, 239, 92, 55, 74,
    17, 1, 2, 3, 3, 14, 147, 77, 26, 43, 8, 1⟩,
  ⟨270, 90, 150, 13, 17, 2, 3, 3, 30, 31, 12, 7, 10,
    1, 1, 2, 3, 3, 30, 19, 157, 58, 91, 8, 17⟩,
  ⟨6, 2, 2, 1, 1, 2, 3, 5, 10, 11, 4, 3, 2,
    1, 1, 2, 3, 5, 10, 7, 83, 36, 31, 16, 25⟩,
  ⟨216, 36, 66, 61, 53, 2, 6, 6, 6, 7, 3, 1, 1,
    1, 1, 2, 6, 6, 6, 4, 97, 25, 37, 35, 53⟩,
  ⟨64, 48, 52, 51, 41, 4, 4, 4, 4, 5, 1, 1, 1,
    1, 1, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1⟩,
  ⟨96, 32, 20, 43, 1, 2, 3, 8, 4, 149, 52, 45, 14,
    37, 1, 2, 3, 8, 4, 97, 62, 21, 13, 28, 1⟩,
  ⟨132, 44, 20, 61, 7, 2, 3, 11, 4, 29, 10, 9, 2,
    7, 1, 2, 3, 11, 4, 19, 83, 30, 13, 40, 7⟩,
  ⟨160, 40, 28, 73, 19, 2, 4, 10, 4, 13, 5, 3, 1,
    3, 1, 2, 4, 10, 4, 8, 89, 27, 17, 45, 19⟩,
  ⟨108, 27, 63, 17, 1, 2, 4, 3, 9, 199, 82, 35, 59,
    22, 1, 2, 4, 3, 9, 117, 63, 16, 37, 10, 1⟩,
  ⟨168, 42, 98, 17, 11, 2, 4, 3, 14, 29, 12, 5, 9,
    2, 1, 2, 4, 3, 14, 17, 93, 26, 57, 10, 11⟩,
  ⟨324, 36, 204, 37, 47, 2, 9, 3, 12, 13, 6, 1, 4,
    1, 1, 2, 9, 3, 12, 7, 151, 22, 109, 20, 47⟩,
  ⟨120, 24, 54, 31, 11, 2, 5, 4, 6, 19, 8, 3, 4,
    3, 1, 2, 5, 4, 6, 11, 64, 15, 31, 18, 11⟩,
  ⟨224, 32, 104, 43, 45, 2, 7, 4, 8, 9, 4, 1, 2,
    1, 1, 2, 7, 4, 8, 5, 34, 7, 19, 8, 15⟩,
  ⟨180, 15, 115, 49, 1, 2, 12, 3, 5, 311, 146, 19, 83,
    62, 1, 2, 12, 3, 5, 165, 95, 8, 61, 26, 1⟩,
  ⟨450, 15, 295, 121, 19, 2, 30, 3, 5, 41, 20, 1, 11,
    8, 1, 2, 30, 3, 5, 21, 221, 8, 151, 62, 19⟩,
  ⟨126, 18, 78, 29, 1, 2, 7, 3, 6, 223, 100, 23, 62,
    37, 1, 2, 7, 3, 6, 123, 69, 10, 43, 16, 1⟩,
  ⟨324, 18, 210, 73, 23, 2, 18, 3, 6, 25, 12, 1, 7,
    4, 1, 2, 18, 3, 6, 13, 157, 10, 109, 38, 23⟩,
  ⟨288, 24, 184, 49, 31, 2, 12, 3, 8, 17, 8, 1, 5,
    2, 1, 2, 12, 3, 8, 9, 137, 14, 97, 26, 31⟩,
  ⟨112, 16, 52, 43, 1, 2, 7, 4, 4, 181, 80, 21, 34,
    45, 1, 2, 7, 4, 4, 101, 62, 9, 29, 24, 1⟩,
  ⟨128, 16, 60, 49, 3, 2, 8, 4, 4, 69, 31, 7, 13,
    17, 1, 2, 8, 4, 4, 38, 23, 3, 11, 9, 1⟩,
  ⟨160, 16, 76, 61, 7, 2, 10, 4, 4, 37, 17, 3, 7,
    9, 1, 2, 10, 4, 4, 20, 83, 9, 41, 33, 7⟩,
  ⟨272, 16, 132, 103, 21, 2, 17, 4, 4, 21, 10, 1, 4,
    5, 1, 2, 17, 4, 4, 11, 44, 3, 23, 18, 7⟩,
  ⟨180, 45, 21, 113, 1, 2, 4, 15, 3, 247, 94, 59, 11,
    82, 1, 2, 4, 15, 3, 153, 111, 28, 13, 70, 1⟩,
  ⟨300, 75, 21, 193, 11, 2, 4, 25, 3, 37, 14, 9, 1,
    12, 1, 2, 4, 25, 3, 23, 181, 48, 13, 120, 11⟩,
  ⟨234, 39, 33, 145, 17, 2, 6, 13, 3, 19, 8, 3, 1,
    6, 1, 2, 6, 13, 3, 11, 127, 24, 19, 84, 17⟩,
  ⟨100, 20, 36, 41, 3, 2, 5, 5, 4, 53, 22, 9, 8,
    13, 1, 2, 5, 5, 4, 31, 19, 4, 7, 8, 1⟩,
  ⟨210, 15, 81, 113, 1, 2, 14, 5, 3, 307, 144, 19, 41,
    102, 1, 2, 14, 5, 3, 163, 111, 8, 43, 60, 1⟩,
  ⟨480, 15, 189, 257, 19, 2, 32, 5, 3, 37, 18, 1, 5,
    12, 1, 2, 32, 5, 3, 19, 237, 8, 97, 132, 19⟩,
  ⟨324, 27, 69, 193, 35, 2, 12, 9, 3, 13, 6, 1, 1,
    4, 1, 2, 12, 9, 3, 7, 157, 16, 37, 104, 35⟩,
  ⟨220, 20, 84, 89, 27, 2, 11, 5, 4, 13, 6, 1, 2,
    3, 1, 2, 11, 5, 4, 7, 35, 4, 15, 16, 9⟩,
  ⟨224, 28, 60, 97, 39, 2, 8, 7, 4, 9, 4, 1, 1,
    2, 1, 2, 8, 7, 4, 5, 35, 6, 11, 18, 13⟩,
  ⟨24, 24, 16, 7, 1, 3, 2, 3, 8, 65, 14, 23, 19,
    8, 1, 3, 2, 3, 8, 51, 37, 38, 25, 11, 2⟩,
  ⟨27, 27, 18, 7, 2, 3, 2, 3, 9, 37, 8, 13, 11,
    4, 1, 3, 2, 3, 9, 29, 41, 43, 28, 11, 4⟩,
  ⟨33, 33, 22, 7, 4, 3, 2, 3, 11, 23, 5, 8, 7,
    2, 1, 3, 2, 3, 11, 18, 49, 53, 34, 11, 8⟩,
  ⟨25, 25, 10, 13, 2, 3, 2, 5, 5, 31, 6, 13, 5,
    6, 1, 3, 2, 5, 5, 25, 39, 41, 16, 21, 4⟩,
  ⟨32, 48, 20, 27, 1, 4, 2, 4, 4, 101, 15, 41, 19,
    25, 1, 4, 2, 4, 4, 86, 27, 41, 17, 23, 1⟩,
  ⟨72, 108, 30, 43, 35, 4, 2, 6, 6, 7, 1, 3, 1,
    1, 1, 4, 2, 6, 6, 6, 53, 97, 25, 37, 35⟩,
  ⟨28, 28, 8, 19, 1, 3, 2, 7, 4, 65, 12, 29, 7,
    16, 1, 3, 2, 7, 4, 53, 45, 46, 13, 31, 2⟩,
  ⟨52, 52, 8, 37, 7, 3, 2, 13, 4, 17, 3, 8, 1,
    4, 1, 3, 2, 13, 4, 14, 81, 88, 13, 61, 14⟩,
  ⟨9, 9, 2, 5, 2, 3, 2, 9, 5, 11, 2, 5, 1,
    2, 1, 3, 2, 9, 5, 9, 67, 77, 16, 41, 20⟩,
  ⟨30, 45, 25, 19, 1, 4, 2, 3, 5, 101, 16, 37, 27,
    20, 1, 4, 2, 3, 5, 85, 25, 38, 21, 16, 1⟩,
  ⟨36, 54, 30, 19, 5, 4, 2, 3, 6, 25, 4, 9, 7,
    4, 1, 4, 2, 3, 6, 21, 29, 46, 25, 16, 5⟩,
  ⟨18, 99, 39, 59, 1, 12, 2, 3, 3, 157, 8, 61, 35,
    52, 1, 12, 2, 3, 3, 149, 17, 94, 37, 56, 1⟩,
  ⟨9, 54, 21, 32, 1, 13, 2, 3, 3, 85, 4, 33, 19,
    28, 1, 13, 2, 3, 3, 81, 17, 103, 40, 61, 2⟩,
  ⟨9, 63, 24, 37, 2, 15, 2, 3, 3, 49, 2, 19, 11,
    16, 1, 15, 2, 3, 3, 47, 17, 121, 46, 71, 4⟩,
  ⟨9, 81, 30, 47, 4, 19, 2, 3, 3, 31, 1, 12, 7,
    10, 1, 19, 2, 3, 3, 30, 17, 157, 58, 91, 8⟩,
  ⟨15, 45, 20, 17, 8, 7, 2, 3, 5, 11, 1, 4, 3,
    2, 1, 7, 2, 3, 5, 10, 25, 83, 36, 31, 16⟩,
  ⟨66, 99, 15, 83, 1, 4, 2, 11, 3, 181, 24, 85, 11,
    60, 1, 4, 2, 11, 3, 157, 57, 86, 13, 72, 1⟩,
  ⟨126, 189, 15, 163, 11, 4, 2, 21, 3, 31, 4, 15, 1,
    10, 1, 4, 2, 21, 3, 27, 107, 166, 13, 142, 11⟩,
  ⟨21, 42, 9, 32, 1, 5, 2, 7, 3, 73, 8, 33, 7,
    24, 1, 5, 2, 7, 3, 65, 37, 75, 16, 57, 2⟩,
  ⟨39, 78, 9, 62, 7, 5, 2, 13, 3, 19, 2, 9, 1,
    6, 1, 5, 2, 13, 3, 17, 67, 141, 16, 111, 14⟩,
  ⟨27, 81, 12, 59, 10, 7, 2, 9, 3, 13, 1, 6, 1,
    4, 1, 7, 2, 9, 3, 12, 47, 151, 22, 109, 20⟩,
  ⟨7, 14, 3, 8, 3, 5, 2, 7, 4, 9, 1, 4, 1,
    2, 1, 5, 2, 7, 4, 8, 15, 34, 7, 19, 8⟩,
  ⟨30, 75, 21, 53, 1, 6, 2, 5, 3, 127, 12, 55, 17,
    42, 1, 6, 2, 5, 3, 115, 27, 68, 19, 48, 1⟩,
  ⟨15, 45, 12, 31, 2, 7, 2, 5, 3, 37, 3, 16, 5,
    12, 1, 7, 2, 5, 3, 34, 27, 83, 22, 57, 4⟩,
  ⟨72, 48, 84, 11, 1, 3, 3, 2, 12, 205, 56, 37, 94,
    17, 1, 3, 3, 2, 12, 149, 52, 35, 61, 8, 1⟩,
  ⟨168, 112, 196, 11, 17, 3, 3, 2, 28, 29, 8, 5, 14,
    1, 1, 3, 3, 2, 28, 21, 116, 83, 141, 8, 17⟩,
  ⟨60, 24, 78, 17, 1, 3, 5, 2, 6, 163, 48, 19, 68,
    27, 1, 3, 5, 2, 6, 115, 42, 17, 55, 12, 1⟩,
  ⟨168, 48, 228, 23, 37, 3, 7, 2, 12, 13, 4, 1, 6,
    1, 1, 3, 7, 2, 12, 9, 104, 35, 157, 16, 37⟩,
  ⟨32, 24, 52, 19, 1, 4, 4, 2, 4, 109, 23, 17, 41,
    27, 1, 4, 4, 2, 4, 86, 25, 19, 41, 15, 1⟩,
  ⟨80, 48, 136, 23, 33, 4, 5, 2, 8, 9, 2, 1, 4,
    1, 1, 4, 5, 2, 8, 7, 18, 13, 35, 6, 11⟩,
  ⟨88, 16, 124, 35, 1, 3, 11, 2, 4, 229, 72, 13, 86,
    57, 1, 3, 11, 2, 4, 157, 60, 11, 85, 24, 1⟩,
  ⟨184, 16, 268, 71, 13, 3, 23, 2, 4, 37, 12, 1, 14,
    9, 1, 3, 23, 2, 4, 25, 120, 11, 181, 48, 13⟩,
  ⟨132, 24, 186, 35, 19, 3, 11, 2, 6, 19, 6, 1, 8,
    3, 1, 3, 11, 2, 6, 13, 84, 17, 127, 24, 19⟩,
  ⟨64, 24, 116, 35, 17, 4, 8, 2, 4, 13, 3, 1, 5,
    3, 1, 4, 8, 2, 4, 10, 45, 19, 89, 27, 17⟩,
  ⟨48, 60, 114, 29, 37, 6, 4, 2, 6, 7, 1, 1, 3,
    1, 1, 6, 4, 2, 6, 6, 35, 53, 97, 25, 37⟩,
  ⟨24, 32, 44, 19, 1, 5, 3, 2, 4, 101, 16, 21, 38,
    25, 1, 5, 3, 2, 4, 85, 20, 27, 37, 16, 1⟩,
  ⟨140, 56, 26, 197, 1, 3, 5, 14, 2, 223, 60, 43, 8,
    111, 1, 3, 5, 14, 2, 163, 102, 41, 19, 144, 1⟩,
  ⟨75, 30, 13, 106, 1, 3, 5, 15, 2, 119, 32, 23, 4,
    59, 1, 3, 5, 15, 2, 87, 109, 44, 19, 155, 2⟩,
  ⟨85, 34, 13, 121, 2, 3, 5, 17, 2, 67, 18, 13, 2,
    33, 1, 3, 5, 17, 2, 49, 123, 50, 19, 177, 4⟩,
  ⟨105, 42, 13, 151, 4, 3, 5, 21, 2, 41, 11, 8, 1,
    20, 1, 3, 5, 21, 2, 30, 151, 62, 19, 221, 8⟩,
  ⟨54, 18, 16, 73, 1, 3, 6, 9, 2, 89, 25, 14, 5,
    44, 1, 3, 6, 9, 2, 64, 77, 26, 23, 105, 2⟩,
  ⟨78, 26, 16, 109, 5, 3, 6, 13, 2, 25, 7, 4, 1,
    12, 1, 3, 6, 13, 2, 18, 109, 38, 23, 157, 10⟩,
  ⟨49, 14, 19, 64, 1, 3, 7, 7, 2, 83, 24, 11, 6,
    41, 1, 3, 7, 7, 2, 59, 69, 20, 27, 91, 2⟩,
  ⟨72, 18, 22, 97, 7, 3, 8, 9, 2, 17, 5, 2, 1,
    8, 1, 3, 8, 9, 2, 12, 97, 26, 31, 137, 14⟩,
  ⟨56, 42, 26, 99, 1, 4, 4, 7, 2, 125, 24, 29, 9,
    62, 1, 4, 4, 7, 2, 101, 45, 34, 21, 80, 1⟩,
  ⟨64, 48, 26, 115, 3, 4, 4, 8, 2, 47, 9, 11, 3,
    23, 1, 4, 4, 8, 2, 38, 17, 13, 7, 31, 1⟩,
  ⟨88, 66, 26, 163, 9, 4, 4, 11, 2, 21, 4, 5, 1,
    10, 1, 4, 4, 11, 2, 17, 23, 18, 7, 44, 3⟩,
  ⟨50, 30, 34, 83, 3, 4, 5, 5, 2, 39, 8, 7, 4,
    19, 1, 4, 5, 5, 2, 31, 13, 8, 9, 22, 1⟩,
  ⟨120, 16, 86, 137, 1, 3, 15, 4, 2, 223, 70, 13, 28,
    111, 1, 3, 15, 4, 2, 153, 82, 11, 59, 94, 1⟩,
  ⟨216, 16, 158, 245, 13, 3, 27, 4, 2, 31, 10, 1, 4,
    15, 1, 3, 27, 4, 2, 21, 142, 11, 107, 166, 13⟩,
  ⟨50, 10, 28, 61, 1, 3, 10, 5, 2, 89, 27, 8, 9,
    44, 1, 3, 10, 5, 2, 62, 69, 14, 39, 85, 2⟩,
  ⟨55, 10, 31, 67, 2, 3, 11, 5, 2, 49, 15, 4, 5,
    24, 1, 3, 11, 5, 2, 34, 75, 14, 43, 93, 4⟩,
  ⟨65, 10, 37, 79, 4, 3, 13, 5, 2, 29, 9, 2, 3,
    14, 1, 3, 13, 5, 2, 20, 87, 14, 51, 109, 8⟩,
  ⟨85, 10, 49, 103, 8, 3, 17, 5, 2, 19, 6, 1, 2,
    9, 1, 3, 17, 5, 2, 13, 111, 14, 67, 141, 16⟩,
  ⟨84, 14, 34, 109, 11, 3, 12, 7, 2, 13, 4, 1, 1,
    6, 1, 3, 12, 7, 2, 9, 109, 20, 47, 151, 22⟩,
  ⟨80, 30, 58, 131, 21, 4, 8, 5, 2, 9, 2, 1, 1,
    4, 1, 4, 8, 5, 2, 7, 19, 8, 15, 34, 7⟩,
  ⟨72, 96, 22, 169, 1, 5, 3, 12, 2, 191, 26, 61, 8,
    95, 1, 5, 3, 12, 2, 165, 62, 83, 19, 146, 1⟩,
  ⟨39, 52, 11, 92, 1, 5, 3, 13, 2, 103, 14, 33, 4,
    51, 1, 5, 3, 13, 2, 89, 67, 90, 19, 159, 2⟩,
  ⟨45, 60, 11, 107, 2, 5, 3, 15, 2, 59, 8, 19, 2,
    29, 1, 5, 3, 15, 2, 51, 77, 104, 19, 185, 4⟩,
  ⟨57, 76, 11, 137, 4, 5, 3, 19, 2, 37, 5, 12, 1,
    18, 1, 5, 3, 19, 2, 32, 97, 132, 19, 237, 8⟩,
  ⟨42, 70, 26, 113, 1, 6, 3, 7, 2, 139, 16, 43, 10,
    69, 1, 6, 3, 7, 2, 123, 37, 62, 23, 100, 1⟩,
  ⟨54, 90, 26, 149, 5, 6, 3, 9, 2, 35, 4, 11, 2,
    17, 1, 6, 3, 9, 2, 31, 47, 80, 23, 132, 5⟩,
  ⟨14, 14, 8, 31, 3, 5, 4, 7, 2, 13, 2, 3, 1,
    6, 1, 5, 4, 7, 2, 11, 15, 16, 9, 35, 4⟩,
  ⟨18, 78, 58, 97, 1, 14, 3, 3, 2, 155, 8, 43, 26,
    77, 1, 14, 3, 3, 2, 147, 17, 74, 55, 92, 1⟩,
  ⟨9, 42, 31, 52, 1, 15, 3, 3, 2, 83, 4, 23, 14,
    41, 1, 15, 3, 3, 2, 79, 17, 80, 59, 99, 2⟩,
  ⟨9, 48, 35, 59, 2, 17, 3, 3, 2, 47, 2, 13, 8,
    23, 1, 17, 3, 3, 2, 45, 17, 92, 67, 113, 4⟩,
  ⟨9, 60, 43, 73, 4, 21, 3, 3, 2, 29, 1, 8, 5,
    14, 1, 21, 3, 3, 2, 28, 17, 116, 83, 141, 8⟩,
  ⟨24, 64, 38, 89, 1, 9, 3, 4, 2, 127, 10, 37, 16,
    63, 1, 9, 3, 4, 2, 117, 22, 59, 35, 82, 1⟩,
  ⟨24, 80, 46, 109, 5, 11, 3, 4, 2, 31, 2, 9, 4,
    15, 1, 11, 3, 4, 2, 29, 22, 75, 43, 102, 5⟩,
  ⟨36, 84, 34, 127, 7, 8, 3, 6, 2, 23, 2, 7, 2,
    11, 1, 8, 3, 6, 2, 21, 32, 77, 31, 116, 7⟩,
  ⟨21, 56, 19, 85, 8, 9, 3, 7, 2, 13, 1, 4, 1,
    6, 1, 9, 3, 7, 2, 12, 37, 104, 35, 157, 16⟩,
  ⟨32, 40, 38, 77, 5, 6, 4, 4, 2, 23, 3, 5, 3,
    11, 1, 6, 4, 4, 2, 20, 27, 35, 33, 67, 5⟩,
  ⟨20, 30, 22, 59, 9, 7, 4, 5, 2, 9, 1, 2, 1,
    4, 1, 7, 4, 5, 2, 8, 11, 18, 13, 35, 6⟩,
  ⟨48, 18, 58, 67, 1, 4, 8, 3, 2, 125, 28, 13, 21,
    62, 1, 4, 8, 3, 2, 97, 37, 14, 45, 52, 1⟩,
  ⟨84, 18, 106, 115, 13, 4, 14, 3, 2, 17, 4, 1, 3,
    8, 1, 4, 14, 3, 2, 13, 61, 14, 81, 88, 13⟩,
  ⟨9, 6, 13, 16, 1, 5, 6, 3, 2, 29, 5, 4, 5,
    14, 1, 5, 6, 3, 2, 24, 29, 20, 43, 53, 4⟩,
  ⟨21, 12, 31, 37, 4, 5, 7, 3, 2, 17, 3, 2, 3,
    8, 1, 5, 7, 3, 2, 14, 33, 20, 51, 61, 8⟩,
  ⟨27, 12, 41, 47, 8, 5, 9, 3, 2, 11, 2, 1, 2,
    5, 1, 5, 9, 3, 2, 9, 41, 20, 67, 77, 16⟩,
  ⟨48, 40, 62, 113, 25, 6, 6, 4, 2, 7, 1, 1, 1,
    3, 1, 6, 6, 4, 2, 6, 37, 35, 53, 97, 25⟩,
  ⟨12, 18, 22, 31, 1, 7, 4, 3, 2, 53, 6, 11, 9,
    26, 1, 7, 4, 3, 2, 47, 21, 32, 39, 55, 2⟩
]

/-- The $N$-th row ($N = \mathrm{idx} + 1 \in \{1, \dots, 111\}$) of Appendix Table 1. -/
def table1Rows (idx : Fin 111) : LoopChainMirrorRow :=
  rawRowToRow table1Raw[idx]

private theorem table1Rows_zero_aux :
    table1Rows 0 =
      { kMirChain := vec5 126 42 70 13 1
        aChain := vec5 2 3 3 14 239
        kShared := vec5 92 55 74 17 1
        aLoop := vec5 2 3 3 14 147
        kMirLoop := vec5 77 26 43 8 1 } := by
  have h : table1Raw[(0 : Fin 111)] =
      ⟨126, 42, 70, 13, 1, 2, 3, 3, 14, 239, 92, 55, 74, 17, 1, 2, 3, 3, 14, 147,
        77, 26, 43, 8, 1⟩ := by decide
  exact congrArg rawRowToRow h

/-- Explicit values for the first row (`idx = 0`) of Appendix Table 1. -/
theorem table1Rows_zero :
    table1Rows 0 =
      { kMirChain := vec5 126 42 70 13 1
        aChain := vec5 2 3 3 14 239
        kShared := vec5 92 55 74 17 1
        aLoop := vec5 2 3 3 14 147
        kMirLoop := vec5 77 26 43 8 1 } :=
  table1Rows_zero_aux

private theorem table1Rows_three_aux :
    table1Rows 3 =
      { kMirChain := vec5 216 36 66 61 53
        aChain := vec5 2 6 6 6 7
        kShared := vec5 3 1 1 1 1
        aLoop := vec5 2 6 6 6 4
        kMirLoop := vec5 97 25 37 35 53 } := by
  have h : table1Raw[(3 : Fin 111)] =
      ⟨216, 36, 66, 61, 53, 2, 6, 6, 6, 7, 3, 1, 1, 1, 1, 2, 6, 6, 6, 4,
        97, 25, 37, 35, 53⟩ := by decide
  exact congrArg rawRowToRow h

/-- Explicit values for the fourth row (`idx = 3`) of Appendix Table 1. -/
theorem table1Rows_three :
    table1Rows 3 =
      { kMirChain := vec5 216 36 66 61 53
        aChain := vec5 2 6 6 6 7
        kShared := vec5 3 1 1 1 1
        aLoop := vec5 2 6 6 6 4
        kMirLoop := vec5 97 25 37 35 53 } :=
  table1Rows_three_aux

private theorem table1Rows_four_aux :
    table1Rows 4 =
      { kMirChain := vec5 64 48 52 51 41
        aChain := vec5 4 4 4 4 5
        kShared := vec5 1 1 1 1 1
        aLoop := vec5 4 4 4 4 4
        kMirLoop := vec5 1 1 1 1 1 } := by
  have h : table1Raw[(4 : Fin 111)] =
      ⟨64, 48, 52, 51, 41, 4, 4, 4, 4, 5, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4,
        1, 1, 1, 1, 1⟩ := by decide
  exact congrArg rawRowToRow h

/-- Explicit values for the fifth row (`idx = 4`) of Appendix Table 1. -/
theorem table1Rows_four :
    table1Rows 4 =
      { kMirChain := vec5 64 48 52 51 41
        aChain := vec5 4 4 4 4 5
        kShared := vec5 1 1 1 1 1
        aLoop := vec5 4 4 4 4 4
        kMirLoop := vec5 1 1 1 1 1 } :=
  table1Rows_four_aux

private def natGcd5 (a₀ a₁ a₂ a₃ a₄ : ℕ) : ℕ :=
  Nat.gcd a₀ (Nat.gcd a₁ (Nat.gcd a₂ (Nat.gcd a₃ a₄)))

private def sum5 (f : Fin 5 → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4

private def RawRowSpec (r : RawRow) : Prop :=
  let d := r.k0 + r.k1 + r.k2 + r.k3 + r.k4
  let d1 := r.l0 + r.l1 + r.l2 + r.l3 + r.l4
  let d2 := r.c0 + r.c1 + r.c2 + r.c3 + r.c4
  r.k4 = 1 ∧
  (1 ≤ r.k0 ∧ 1 ≤ r.k1 ∧ 1 ≤ r.k2 ∧ 1 ≤ r.k3 ∧ 1 ≤ r.k4) ∧
  (1 ≤ r.l0 ∧ 1 ≤ r.l1 ∧ 1 ≤ r.l2 ∧ 1 ≤ r.l3 ∧ 1 ≤ r.l4) ∧
  (1 ≤ r.c0 ∧ 1 ≤ r.c1 ∧ 1 ≤ r.c2 ∧ 1 ≤ r.c3 ∧ 1 ≤ r.c4) ∧
  (2 ≤ r.b0 ∧ 2 ≤ r.b1 ∧ 2 ≤ r.b2 ∧ 2 ≤ r.b3 ∧ 2 ≤ r.b4) ∧
  (2 ≤ r.a0 ∧ 2 ≤ r.a1 ∧ 2 ≤ r.a2 ∧ 2 ≤ r.a3 ∧ 2 ≤ r.a4) ∧
  (r.b0 = r.a0 ∧ r.b1 = r.a1 ∧ r.b2 = r.a2 ∧ r.b3 = r.a3) ∧
  natGcd5 r.k0 r.k1 r.k2 r.k3 r.k4 = 1 ∧
  natGcd5 r.l0 r.l1 r.l2 r.l3 r.l4 = 1 ∧
  natGcd5 r.c0 r.c1 r.c2 r.c3 r.c4 = 1 ∧
  (r.a0 * r.k0 + r.k1 = d ∧
    r.a1 * r.k1 + r.k2 = d ∧
    r.a2 * r.k2 + r.k3 = d ∧
    r.a3 * r.k3 + r.k4 = d ∧
    r.a4 * r.k4 = d ∧
    r.b4 * r.k4 + r.k0 = d) ∧
  (r.b0 * r.l0 + r.l4 = d1 ∧
    r.b1 * r.l1 + r.l0 = d1 ∧
    r.b2 * r.l2 + r.l1 = d1 ∧
    r.b3 * r.l3 + r.l2 = d1 ∧
    r.b4 * r.l4 + r.l3 = d1) ∧
  (r.a0 * r.c0 = d2 ∧
    r.a1 * r.c1 + r.c0 = d2 ∧
    r.a2 * r.c2 + r.c1 = d2 ∧
    r.a3 * r.c3 + r.c2 = d2 ∧
    r.a4 * r.c4 + r.c3 = d2)

private instance instDecidableRawRowSpec (r : RawRow) : Decidable (RawRowSpec r) := by
  unfold RawRowSpec
  infer_instance

private def RowSpec (r : LoopChainMirrorRow) : Prop :=
  let d := sum5 r.kShared
  let d1 := sum5 r.kMirLoop
  let d2 := sum5 r.kMirChain
  r.kShared 4 = 1 ∧
  (1 ≤ r.kShared 0 ∧ 1 ≤ r.kShared 1 ∧ 1 ≤ r.kShared 2 ∧
    1 ≤ r.kShared 3 ∧ 1 ≤ r.kShared 4) ∧
  (1 ≤ r.kMirLoop 0 ∧ 1 ≤ r.kMirLoop 1 ∧ 1 ≤ r.kMirLoop 2 ∧
    1 ≤ r.kMirLoop 3 ∧ 1 ≤ r.kMirLoop 4) ∧
  (1 ≤ r.kMirChain 0 ∧ 1 ≤ r.kMirChain 1 ∧ 1 ≤ r.kMirChain 2 ∧
    1 ≤ r.kMirChain 3 ∧ 1 ≤ r.kMirChain 4) ∧
  (2 ≤ r.aLoop 0 ∧ 2 ≤ r.aLoop 1 ∧ 2 ≤ r.aLoop 2 ∧
    2 ≤ r.aLoop 3 ∧ 2 ≤ r.aLoop 4) ∧
  (2 ≤ r.aChain 0 ∧ 2 ≤ r.aChain 1 ∧ 2 ≤ r.aChain 2 ∧
    2 ≤ r.aChain 3 ∧ 2 ≤ r.aChain 4) ∧
  (r.aLoop 0 = r.aChain 0 ∧ r.aLoop 1 = r.aChain 1 ∧
    r.aLoop 2 = r.aChain 2 ∧ r.aLoop 3 = r.aChain 3) ∧
  natGcd5 (r.kShared 0) (r.kShared 1) (r.kShared 2) (r.kShared 3) (r.kShared 4) = 1 ∧
  natGcd5 (r.kMirLoop 0) (r.kMirLoop 1) (r.kMirLoop 2) (r.kMirLoop 3) (r.kMirLoop 4) = 1 ∧
  natGcd5 (r.kMirChain 0) (r.kMirChain 1) (r.kMirChain 2) (r.kMirChain 3) (r.kMirChain 4) = 1 ∧
  (r.aChain 0 * r.kShared 0 + r.kShared 1 = d ∧
    r.aChain 1 * r.kShared 1 + r.kShared 2 = d ∧
    r.aChain 2 * r.kShared 2 + r.kShared 3 = d ∧
    r.aChain 3 * r.kShared 3 + r.kShared 4 = d ∧
    r.aChain 4 * r.kShared 4 = d ∧
    r.aLoop 4 * r.kShared 4 + r.kShared 0 = d) ∧
  (r.aLoop 0 * r.kMirLoop 0 + r.kMirLoop 4 = d1 ∧
    r.aLoop 1 * r.kMirLoop 1 + r.kMirLoop 0 = d1 ∧
    r.aLoop 2 * r.kMirLoop 2 + r.kMirLoop 1 = d1 ∧
    r.aLoop 3 * r.kMirLoop 3 + r.kMirLoop 2 = d1 ∧
    r.aLoop 4 * r.kMirLoop 4 + r.kMirLoop 3 = d1) ∧
  (r.aChain 0 * r.kMirChain 0 = d2 ∧
    r.aChain 1 * r.kMirChain 1 + r.kMirChain 0 = d2 ∧
    r.aChain 2 * r.kMirChain 2 + r.kMirChain 1 = d2 ∧
    r.aChain 3 * r.kMirChain 3 + r.kMirChain 2 = d2 ∧
    r.aChain 4 * r.kMirChain 4 + r.kMirChain 3 = d2)

private lemma table1Raw_spec : ∀ idx : Fin 111, RawRowSpec table1Raw[idx] := by
  decide

private lemma table1Rows_rowSpec (idx : Fin 111) : RowSpec (table1Rows idx) := by
  simpa [table1Rows, RawRowSpec, RowSpec, rawRowToRow, vec5, sum5] using table1Raw_spec idx

private lemma finset_univ_fin5 : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by
  decide

private lemma gcd_univ_fin5 (f : Fin 5 → ℕ) :
    (Finset.univ : Finset (Fin 5)).gcd f = natGcd5 (f 0) (f 1) (f 2) (f 3) (f 4) := by
  rw [finset_univ_fin5, Finset.gcd_insert, Finset.gcd_insert, Finset.gcd_insert,
    Finset.gcd_insert, Finset.gcd_singleton, normalize_eq]
  rfl

private lemma sum_univ_fin5_eq_sum5 (f : Fin 5 → ℕ) :
    (∑ j : Fin 5, f j) = sum5 f := by
  rw [Fin.sum_univ_five]
  rfl

/-- For every row in Appendix Table 1, the fifth shared weight equals $1$ ($k_4 = 1$). -/
theorem table1Rows_kShared_last_eq_one (idx : Fin 111) :
    (table1Rows idx).kShared 4 = 1 :=
  (table1Rows_rowSpec idx).1

/-- For every row in Appendix Table 1, all shared weights $k_j$ are positive ($k_j \ge 1$). -/
theorem table1Rows_kShared_pos (idx : Fin 111) (j : Fin 5) :
    1 ≤ (table1Rows idx).kShared j := by
  rcases (table1Rows_rowSpec idx).2.1 with ⟨h0, h1, h2, h3, h4⟩
  fin_cases j <;> assumption

/-- For every row in Appendix Table 1, all mirror loop weights $k_j(1)$ are positive. -/
theorem table1Rows_kMirLoop_pos (idx : Fin 111) (j : Fin 5) :
    1 ≤ (table1Rows idx).kMirLoop j := by
  rcases (table1Rows_rowSpec idx).2.2.1 with ⟨h0, h1, h2, h3, h4⟩
  fin_cases j <;> assumption

/-- For every row in Appendix Table 1, all mirror chain weights $k_j(2)$ are positive. -/
theorem table1Rows_kMirChain_pos (idx : Fin 111) (j : Fin 5) :
    1 ≤ (table1Rows idx).kMirChain j := by
  rcases (table1Rows_rowSpec idx).2.2.2.1 with ⟨h0, h1, h2, h3, h4⟩
  fin_cases j <;> assumption

/-- For every row in Appendix Table 1, all loop exponents satisfy $A_j^L \ge 2$. -/
theorem table1Rows_aLoop_ge_two (idx : Fin 111) (j : Fin 5) :
    2 ≤ (table1Rows idx).aLoop j := by
  rcases (table1Rows_rowSpec idx).2.2.2.2.1 with ⟨h0, h1, h2, h3, h4⟩
  fin_cases j <;> assumption

/-- For every row in Appendix Table 1, all chain exponents satisfy $A_j^C \ge 2$. -/
theorem table1Rows_aChain_ge_two (idx : Fin 111) (j : Fin 5) :
    2 ≤ (table1Rows idx).aChain j := by
  rcases (table1Rows_rowSpec idx).2.2.2.2.2.1 with ⟨h0, h1, h2, h3, h4⟩
  fin_cases j <;> assumption

/-- For every row in Appendix Table 1, `(table1Rows idx).aLoop` is a canonical exponent tuple. -/
theorem table1Rows_isCanonicalExponentTuple_aLoop (idx : Fin 111) :
    IsCanonicalExponentTuple (table1Rows idx).aLoop :=
  (isCanonicalExponentTuple_iff _).mpr (table1Rows_aLoop_ge_two idx)

/-- For every row in Appendix Table 1, `(table1Rows idx).aChain` is a canonical exponent tuple. -/
theorem table1Rows_isCanonicalExponentTuple_aChain (idx : Fin 111) :
    IsCanonicalExponentTuple (table1Rows idx).aChain :=
  (isCanonicalExponentTuple_iff _).mpr (table1Rows_aChain_ge_two idx)

/-- For every row in Appendix Table 1, the first four loop and chain exponents coincide
($A_j^L = A_j^C$ for $j < 4$). -/
theorem table1Rows_aLoop_eq_aChain_init (idx : Fin 111) {j : Fin 5} (hj : j.1 < 4) :
    (table1Rows idx).aLoop j = (table1Rows idx).aChain j := by
  rcases (table1Rows_rowSpec idx).2.2.2.2.2.2.1 with ⟨h0, h1, h2, h3⟩
  rcases j with ⟨_ | _ | _ | _ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · dsimp at hj; omega
  · omega

/-- For every row in Appendix Table 1, the shared weights $k_j$ are coprime ($\gcd_j k_j = 1$). -/
theorem table1Rows_gcd_kShared_eq_one (idx : Fin 111) :
    (Finset.univ : Finset (Fin 5)).gcd (table1Rows idx).kShared = 1 := by
  rw [gcd_univ_fin5]
  exact (table1Rows_rowSpec idx).2.2.2.2.2.2.2.1

/-- For every row in Appendix Table 1, the mirror loop weights $k_j(1)$ are coprime. -/
theorem table1Rows_gcd_kMirLoop_eq_one (idx : Fin 111) :
    (Finset.univ : Finset (Fin 5)).gcd (table1Rows idx).kMirLoop = 1 := by
  rw [gcd_univ_fin5]
  exact (table1Rows_rowSpec idx).2.2.2.2.2.2.2.2.1

/-- For every row in Appendix Table 1, the mirror chain weights $k_j(2)$ are coprime. -/
theorem table1Rows_gcd_kMirChain_eq_one (idx : Fin 111) :
    (Finset.univ : Finset (Fin 5)).gcd (table1Rows idx).kMirChain = 1 := by
  rw [gcd_univ_fin5]
  exact (table1Rows_rowSpec idx).2.2.2.2.2.2.2.2.2.1

private lemma sum_loopExponentMatrix_mul (a k : Fin 5 → ℕ) (i : Fin 5) :
    ∑ j : Fin 5, loopExponentMatrix a i j * k j =
      match i with
      | ⟨0, _⟩ => a 0 * k 0 + k 1
      | ⟨1, _⟩ => a 1 * k 1 + k 2
      | ⟨2, _⟩ => a 2 * k 2 + k 3
      | ⟨3, _⟩ => a 3 * k 3 + k 4
      | ⟨4, _⟩ => a 4 * k 4 + k 0 := by
  fin_cases i <;> simp [Fin.sum_univ_five, loopExponentMatrix_apply, Nat.add_comm]

private lemma sum_chainExponentMatrix_mul (a k : Fin 5 → ℕ) (i : Fin 5) :
    ∑ j : Fin 5, chainExponentMatrix a i j * k j =
      match i with
      | ⟨0, _⟩ => a 0 * k 0 + k 1
      | ⟨1, _⟩ => a 1 * k 1 + k 2
      | ⟨2, _⟩ => a 2 * k 2 + k 3
      | ⟨3, _⟩ => a 3 * k 3 + k 4
      | ⟨4, _⟩ => a 4 * k 4 := by
  fin_cases i <;> simp [Fin.sum_univ_five, chainExponentMatrix_apply]

private lemma sum_loopExponentMatrix_transpose_mul (a k : Fin 5 → ℕ) (i : Fin 5) :
    ∑ j : Fin 5, (loopExponentMatrix a)ᵀ i j * k j =
      match i with
      | ⟨0, _⟩ => a 0 * k 0 + k 4
      | ⟨1, _⟩ => a 1 * k 1 + k 0
      | ⟨2, _⟩ => a 2 * k 2 + k 1
      | ⟨3, _⟩ => a 3 * k 3 + k 2
      | ⟨4, _⟩ => a 4 * k 4 + k 3 := by
  fin_cases i <;> simp [Fin.sum_univ_five, loopExponentMatrix_apply, Nat.add_comm]

private lemma sum_chainExponentMatrix_transpose_mul (a k : Fin 5 → ℕ) (i : Fin 5) :
    ∑ j : Fin 5, (chainExponentMatrix a)ᵀ i j * k j =
      match i with
      | ⟨0, _⟩ => a 0 * k 0
      | ⟨1, _⟩ => a 1 * k 1 + k 0
      | ⟨2, _⟩ => a 2 * k 2 + k 1
      | ⟨3, _⟩ => a 3 * k 3 + k 2
      | ⟨4, _⟩ => a 4 * k 4 + k 3 := by
  fin_cases i <;> simp [Fin.sum_univ_five, chainExponentMatrix_apply, Nat.add_comm]

/-- For every row in Appendix Table 1, $L(A^L)$ satisfies the Calabi–Yau weight equations with
weights $k$ and degree $\sum_j k_j$. -/
theorem table1Rows_loop_sum_mul_eq (idx : Fin 111) (i : Fin 5) :
    ∑ j : Fin 5, loopExponentMatrix (table1Rows idx).aLoop i j * (table1Rows idx).kShared j =
      ∑ j : Fin 5, (table1Rows idx).kShared j := by
  rw [sum_loopExponentMatrix_mul, sum_univ_fin5_eq_sum5]
  rcases (table1Rows_rowSpec idx).2.2.2.2.2.2.1 with ⟨ha0, ha1, ha2, ha3⟩
  rcases (table1Rows_rowSpec idx).2.2.2.2.2.2.2.2.2.2.1 with ⟨h0, h1, h2, h3, _, h4⟩
  fin_cases i
  · simpa [ha0] using h0
  · simpa [ha1] using h1
  · simpa [ha2] using h2
  · simpa [ha3] using h3
  · exact h4

/-- For every row in Appendix Table 1, $C(A^C)$ satisfies the Calabi–Yau weight equations with
weights $k$ and degree $\sum_j k_j$. -/
theorem table1Rows_chain_sum_mul_eq (idx : Fin 111) (i : Fin 5) :
    ∑ j : Fin 5, chainExponentMatrix (table1Rows idx).aChain i j * (table1Rows idx).kShared j =
      ∑ j : Fin 5, (table1Rows idx).kShared j := by
  rw [sum_chainExponentMatrix_mul, sum_univ_fin5_eq_sum5]
  rcases (table1Rows_rowSpec idx).2.2.2.2.2.2.2.2.2.2.1 with ⟨h0, h1, h2, h3, h4, _⟩
  fin_cases i <;> assumption

/-- For every row in Appendix Table 1, $L(A^L)^{\mathsf{T}}$ satisfies the Calabi–Yau weight
equations with mirror loop weights $k(1)$ and degree $\sum_j k_j(1)$. -/
theorem table1Rows_loopTranspose_sum_mul_eq (idx : Fin 111) (i : Fin 5) :
    ∑ j : Fin 5, (loopExponentMatrix (table1Rows idx).aLoop)ᵀ i j *
        (table1Rows idx).kMirLoop j =
      ∑ j : Fin 5, (table1Rows idx).kMirLoop j := by
  rw [sum_loopExponentMatrix_transpose_mul, sum_univ_fin5_eq_sum5]
  rcases (table1Rows_rowSpec idx).2.2.2.2.2.2.2.2.2.2.2.1 with ⟨h0, h1, h2, h3, h4⟩
  fin_cases i <;> assumption

/-- For every row in Appendix Table 1, $C(A^C)^{\mathsf{T}}$ satisfies the Calabi–Yau weight
equations with mirror chain weights $k(2)$ and degree $\sum_j k_j(2)$. -/
theorem table1Rows_chainTranspose_sum_mul_eq (idx : Fin 111) (i : Fin 5) :
    ∑ j : Fin 5, (chainExponentMatrix (table1Rows idx).aChain)ᵀ i j *
        (table1Rows idx).kMirChain j =
      ∑ j : Fin 5, (table1Rows idx).kMirChain j := by
  rw [sum_chainExponentMatrix_transpose_mul, sum_univ_fin5_eq_sum5]
  rcases (table1Rows_rowSpec idx).2.2.2.2.2.2.2.2.2.2.2.2 with ⟨h0, h1, h2, h3, h4⟩
  fin_cases i <;> assumption

private lemma row_bridge_aux {M : Matrix (Fin 5) (Fin 5) ℕ} (hM : M.IsNonsingularExponent)
    {k : Fin 5 → ℕ} (hk_pos : ∀ j : Fin 5, 1 ≤ k j)
    (hgcd : (Finset.univ : Finset (Fin 5)).gcd k = 1)
    (hsum : ∀ i : Fin 5, ∑ j : Fin 5, M i j * k j = ∑ j : Fin 5, k j) :
    M.HasPositiveRationalWeights ∧ M.clearedWeight = k ∧
      M.clearedWeightDegree = ∑ j : Fin 5, k j ∧ M.IsStrictCalabiYauExponent := by
  obtain ⟨hpos, hcw, hdeg, hcy⟩ :=
    clearedWeight_eq_of_sum_mul_eq_of_gcd_eq_one hM hk_pos hgcd hsum
  exact ⟨hpos, hcw, hdeg, hcy rfl⟩

/-- For every row in Appendix Table 1, $L(A^L)$ is non-singular. -/
theorem table1Rows_loop_isNonsingularExponent (idx : Fin 111) :
    (loopExponentMatrix (table1Rows idx).aLoop).IsNonsingularExponent :=
  isNonsingularExponent_loopExponentMatrix (by decide : 2 ≤ 5) (table1Rows_aLoop_ge_two idx)

/-- For every row in Appendix Table 1, $L(A^L)$ has positive rational weights. -/
theorem table1Rows_loop_hasPositiveRationalWeights (idx : Fin 111) :
    (loopExponentMatrix (table1Rows idx).aLoop).HasPositiveRationalWeights :=
  (row_bridge_aux (table1Rows_loop_isNonsingularExponent idx) (table1Rows_kShared_pos idx)
    (table1Rows_gcd_kShared_eq_one idx) (table1Rows_loop_sum_mul_eq idx)).1

/-- For every row in Appendix Table 1, $L(A^L)$ is a strict Calabi–Yau exponent matrix. -/
theorem table1Rows_loop_isStrictCalabiYauExponent (idx : Fin 111) :
    (loopExponentMatrix (table1Rows idx).aLoop).IsStrictCalabiYauExponent :=
  (row_bridge_aux (table1Rows_loop_isNonsingularExponent idx) (table1Rows_kShared_pos idx)
    (table1Rows_gcd_kShared_eq_one idx) (table1Rows_loop_sum_mul_eq idx)).2.2.2

/-- For every row in Appendix Table 1, the cleared weights of $L(A^L)$ equal `kShared`. -/
theorem table1Rows_loop_clearedWeight (idx : Fin 111) :
    (loopExponentMatrix (table1Rows idx).aLoop).clearedWeight = (table1Rows idx).kShared :=
  (row_bridge_aux (table1Rows_loop_isNonsingularExponent idx) (table1Rows_kShared_pos idx)
    (table1Rows_gcd_kShared_eq_one idx) (table1Rows_loop_sum_mul_eq idx)).2.1

/-- For every row in Appendix Table 1, the cleared degree of $L(A^L)$ equals `∑ j, kShared j`. -/
theorem table1Rows_loop_clearedWeightDegree (idx : Fin 111) :
    (loopExponentMatrix (table1Rows idx).aLoop).clearedWeightDegree =
      ∑ j : Fin 5, (table1Rows idx).kShared j :=
  (row_bridge_aux (table1Rows_loop_isNonsingularExponent idx) (table1Rows_kShared_pos idx)
    (table1Rows_gcd_kShared_eq_one idx) (table1Rows_loop_sum_mul_eq idx)).2.2.1

/-- For every row in Appendix Table 1, $C(A^C)$ is non-singular. -/
theorem table1Rows_chain_isNonsingularExponent (idx : Fin 111) :
    (chainExponentMatrix (table1Rows idx).aChain).IsNonsingularExponent :=
  (isNonsingularExponent_chainExponentMatrix_iff _).mpr fun j ↦ by
    have := table1Rows_aChain_ge_two idx j; omega

/-- For every row in Appendix Table 1, $C(A^C)$ has positive rational weights. -/
theorem table1Rows_chain_hasPositiveRationalWeights (idx : Fin 111) :
    (chainExponentMatrix (table1Rows idx).aChain).HasPositiveRationalWeights :=
  (row_bridge_aux (table1Rows_chain_isNonsingularExponent idx) (table1Rows_kShared_pos idx)
    (table1Rows_gcd_kShared_eq_one idx) (table1Rows_chain_sum_mul_eq idx)).1

/-- For every row in Appendix Table 1, $C(A^C)$ is a strict Calabi–Yau exponent matrix. -/
theorem table1Rows_chain_isStrictCalabiYauExponent (idx : Fin 111) :
    (chainExponentMatrix (table1Rows idx).aChain).IsStrictCalabiYauExponent :=
  (row_bridge_aux (table1Rows_chain_isNonsingularExponent idx) (table1Rows_kShared_pos idx)
    (table1Rows_gcd_kShared_eq_one idx) (table1Rows_chain_sum_mul_eq idx)).2.2.2

/-- For every row in Appendix Table 1, the cleared weights of $C(A^C)$ equal `kShared`. -/
theorem table1Rows_chain_clearedWeight (idx : Fin 111) :
    (chainExponentMatrix (table1Rows idx).aChain).clearedWeight = (table1Rows idx).kShared :=
  (row_bridge_aux (table1Rows_chain_isNonsingularExponent idx) (table1Rows_kShared_pos idx)
    (table1Rows_gcd_kShared_eq_one idx) (table1Rows_chain_sum_mul_eq idx)).2.1

/-- For every row in Appendix Table 1, the cleared degree of $C(A^C)$ equals `∑ j, kShared j`. -/
theorem table1Rows_chain_clearedWeightDegree (idx : Fin 111) :
    (chainExponentMatrix (table1Rows idx).aChain).clearedWeightDegree =
      ∑ j : Fin 5, (table1Rows idx).kShared j :=
  (row_bridge_aux (table1Rows_chain_isNonsingularExponent idx) (table1Rows_kShared_pos idx)
    (table1Rows_gcd_kShared_eq_one idx) (table1Rows_chain_sum_mul_eq idx)).2.2.1

/-- For every row in Appendix Table 1, $L(A^L)^{\mathsf{T}}$ is non-singular. -/
theorem table1Rows_loopTranspose_isNonsingularExponent (idx : Fin 111) :
    (loopExponentMatrix (table1Rows idx).aLoop)ᵀ.IsNonsingularExponent :=
  (isNonsingularExponent_transpose_iff _).mpr (table1Rows_loop_isNonsingularExponent idx)

/-- For every row in Appendix Table 1, $L(A^L)^{\mathsf{T}}$ has positive rational weights. -/
theorem table1Rows_loopTranspose_hasPositiveRationalWeights (idx : Fin 111) :
    (loopExponentMatrix (table1Rows idx).aLoop)ᵀ.HasPositiveRationalWeights :=
  (row_bridge_aux (table1Rows_loopTranspose_isNonsingularExponent idx)
    (table1Rows_kMirLoop_pos idx) (table1Rows_gcd_kMirLoop_eq_one idx)
    (table1Rows_loopTranspose_sum_mul_eq idx)).1

/-- For every row in Appendix Table 1, $L(A^L)^{\mathsf{T}}$ is a strict Calabi–Yau exponent
matrix. -/
theorem table1Rows_loopTranspose_isStrictCalabiYauExponent (idx : Fin 111) :
    (loopExponentMatrix (table1Rows idx).aLoop)ᵀ.IsStrictCalabiYauExponent :=
  (row_bridge_aux (table1Rows_loopTranspose_isNonsingularExponent idx)
    (table1Rows_kMirLoop_pos idx) (table1Rows_gcd_kMirLoop_eq_one idx)
    (table1Rows_loopTranspose_sum_mul_eq idx)).2.2.2

/-- For every row in Appendix Table 1, the cleared weights of $L(A^L)^{\mathsf{T}}$ equal
`kMirLoop`. -/
theorem table1Rows_loopTranspose_clearedWeight (idx : Fin 111) :
    (loopExponentMatrix (table1Rows idx).aLoop)ᵀ.clearedWeight = (table1Rows idx).kMirLoop :=
  (row_bridge_aux (table1Rows_loopTranspose_isNonsingularExponent idx)
    (table1Rows_kMirLoop_pos idx) (table1Rows_gcd_kMirLoop_eq_one idx)
    (table1Rows_loopTranspose_sum_mul_eq idx)).2.1

/-- For every row in Appendix Table 1, the cleared degree of $L(A^L)^{\mathsf{T}}$ equals
`∑ j, kMirLoop j`. -/
theorem table1Rows_loopTranspose_clearedWeightDegree (idx : Fin 111) :
    (loopExponentMatrix (table1Rows idx).aLoop)ᵀ.clearedWeightDegree =
      ∑ j : Fin 5, (table1Rows idx).kMirLoop j :=
  (row_bridge_aux (table1Rows_loopTranspose_isNonsingularExponent idx)
    (table1Rows_kMirLoop_pos idx) (table1Rows_gcd_kMirLoop_eq_one idx)
    (table1Rows_loopTranspose_sum_mul_eq idx)).2.2.1

/-- For every row in Appendix Table 1, $C(A^C)^{\mathsf{T}}$ is non-singular. -/
theorem table1Rows_chainTranspose_isNonsingularExponent (idx : Fin 111) :
    (chainExponentMatrix (table1Rows idx).aChain)ᵀ.IsNonsingularExponent :=
  (isNonsingularExponent_transpose_iff _).mpr (table1Rows_chain_isNonsingularExponent idx)

/-- For every row in Appendix Table 1, $C(A^C)^{\mathsf{T}}$ has positive rational weights. -/
theorem table1Rows_chainTranspose_hasPositiveRationalWeights (idx : Fin 111) :
    (chainExponentMatrix (table1Rows idx).aChain)ᵀ.HasPositiveRationalWeights :=
  (row_bridge_aux (table1Rows_chainTranspose_isNonsingularExponent idx)
    (table1Rows_kMirChain_pos idx) (table1Rows_gcd_kMirChain_eq_one idx)
    (table1Rows_chainTranspose_sum_mul_eq idx)).1

/-- For every row in Appendix Table 1, $C(A^C)^{\mathsf{T}}$ is a strict Calabi–Yau exponent
matrix. -/
theorem table1Rows_chainTranspose_isStrictCalabiYauExponent (idx : Fin 111) :
    (chainExponentMatrix (table1Rows idx).aChain)ᵀ.IsStrictCalabiYauExponent :=
  (row_bridge_aux (table1Rows_chainTranspose_isNonsingularExponent idx)
    (table1Rows_kMirChain_pos idx) (table1Rows_gcd_kMirChain_eq_one idx)
    (table1Rows_chainTranspose_sum_mul_eq idx)).2.2.2

/-- For every row in Appendix Table 1, the cleared weights of $C(A^C)^{\mathsf{T}}$ equal
`kMirChain`. -/
theorem table1Rows_chainTranspose_clearedWeight (idx : Fin 111) :
    (chainExponentMatrix (table1Rows idx).aChain)ᵀ.clearedWeight = (table1Rows idx).kMirChain :=
  (row_bridge_aux (table1Rows_chainTranspose_isNonsingularExponent idx)
    (table1Rows_kMirChain_pos idx) (table1Rows_gcd_kMirChain_eq_one idx)
    (table1Rows_chainTranspose_sum_mul_eq idx)).2.1

/-- For every row in Appendix Table 1, the cleared degree of $C(A^C)^{\mathsf{T}}$ equals
`∑ j, kMirChain j`. -/
theorem table1Rows_chainTranspose_clearedWeightDegree (idx : Fin 111) :
    (chainExponentMatrix (table1Rows idx).aChain)ᵀ.clearedWeightDegree =
      ∑ j : Fin 5, (table1Rows idx).kMirChain j :=
  (row_bridge_aux (table1Rows_chainTranspose_isNonsingularExponent idx)
    (table1Rows_kMirChain_pos idx) (table1Rows_gcd_kMirChain_eq_one idx)
    (table1Rows_chainTranspose_sum_mul_eq idx)).2.2.1

/-- For every row in Appendix Table 1, $L(A^L)$ and $C(A^C)$ have identical cleared weights. -/
theorem table1Rows_loop_clearedWeight_eq_chain (idx : Fin 111) :
    (loopExponentMatrix (table1Rows idx).aLoop).clearedWeight =
      (chainExponentMatrix (table1Rows idx).aChain).clearedWeight := by
  rw [table1Rows_loop_clearedWeight, table1Rows_chain_clearedWeight]

/-- For every row in Appendix Table 1, $L(A^L)$ and $C(A^C)$ have identical cleared degrees. -/
theorem table1Rows_loop_clearedWeightDegree_eq_chain (idx : Fin 111) :
    (loopExponentMatrix (table1Rows idx).aLoop).clearedWeightDegree =
      (chainExponentMatrix (table1Rows idx).aChain).clearedWeightDegree := by
  rw [table1Rows_loop_clearedWeightDegree, table1Rows_chain_clearedWeightDegree]

end TableData

end Papers.arxiv_2012_03320
