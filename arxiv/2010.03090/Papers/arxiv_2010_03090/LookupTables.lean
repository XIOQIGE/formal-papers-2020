module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Keiser, Daniel Lemire, "Validating
   UTF-8 In Less Than One Instruction Per Byte", arXiv:2010.03090,
   https://arxiv.org/abs/2010.03090, DOI: https://doi.org/10.1002/spe.2920. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_03090.UTF8Spec

/-!
# Vectorized Nibble Classification Tables for the `lookup` Algorithm

Formalizes Section 6.1 (*Invalid 2–Byte Sequences*, Tables `tab:invalid2bytepatterns`,
`tab:errorpatterns`, `tab:illustraiton`, and Figure 1 `fig:pseudocpp`, `main.tex:477–583`)
of John Keiser and Daniel Lemire,
*"Validating UTF-8 In Less Than One Instruction Per Byte"* (`arXiv:2010.03090`).

## Main definitions

- `hiNibble`, `loNibble`: 4-bit high (`b >>> 4`) and low (`b &&& 0x0F`) nibble extractors.
- `table1`, `table2`, `table3`: the three 16-entry nibble lookup tables (`Fin 16 → UInt8`)
  matching Figure 1 and Table 9 (`tab:illustraiton`) bit-for-bit.
- `classifyPair`: 12-bit 3-table classification
  `table1 (hiNibble b₁) &&& table2 (loNibble b₁) &&& table3 (hiNibble b₂)`.
- `ErrTooLong`, `ErrTooShort`, `ErrOverlong2`, `ErrSurrogate`, `ErrOverlong3`,
  `ErrOverlong4OrTooLargeLow`, `ErrTooLargeHigh`, `IsTwoByteError`: the seven consolidated
  2-byte error patterns of Table 8 (`tab:errorpatterns`).

## Main results

- `classifyPair_bit0_iff` through `classifyPair_bit7_iff`: exact bit-by-bit equivalence
  between the 8 output bits of `classifyPair b₁ b₂` and the 8 rows of Table 8
  (`tab:errorpatterns`, under the fixed bit-index permutation used in Table 9).
- `classifyPair_errBits_zero_iff`: bits `0..6` of `classifyPair b₁ b₂` are all `0` if and
  only if `(b₁, b₂)` triggers none of the 7 error patterns of Table 8.
- `classifyPair_ascii_left`: any ASCII byte `a < 0x80` produces the same `classifyPair`
  result as `0x00` (used by the Section 6.4 ASCII fast path).
- `table9_illustration_exact`: exact verification of all 11 columns and 4 lookup rows in
  Table 9 (`tab:illustraiton`, `main.tex:571–580`).
-/

public section

namespace Papers.arxiv_2010_03090

/-! ### Nibble Extraction (`main.tex:514, 556–558`) -/

/-- Extracts the high 4-bit nibble `b >>> 4` as an index in `Fin 16`. -/
def hiNibble (b : UInt8) : Fin 16 :=
  ⟨(b >>> 4).toNat, by
    rw [UInt8.toNat_shiftRight]
    have hlt : b.toNat < 256 := b.toNat_lt
    simp only [UInt8.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega⟩

/-- Extracts the low 4-bit nibble `b &&& 0x0F` as an index in `Fin 16`. -/
def loNibble (b : UInt8) : Fin 16 :=
  ⟨(b &&& 0x0F).toNat, by
    rw [UInt8.toNat_and]
    have hmod : b.toNat &&& 15 < 16 := by
      have h : b.toNat &&& 15 = b.toNat % 16 := by
        simpa using Nat.and_two_pow_sub_one_eq_mod b.toNat 4
      omega
    simpa [UInt8.toNat_ofNat] using hmod⟩

theorem hiNibble_val (b : UInt8) : (hiNibble b).val = b.toNat / 16 := by
  simp only [hiNibble, UInt8.toNat_shiftRight, UInt8.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  exact Nat.shiftRight_eq_div_pow b.toNat 4

theorem loNibble_val (b : UInt8) : (loNibble b).val = b.toNat % 16 := by
  simp only [loNibble, UInt8.toNat_and, UInt8.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  simpa using Nat.and_two_pow_sub_one_eq_mod b.toNat 4

/-! ### The Three 16-Entry Lookup Tables (Figure 1 & Table 9, `main.tex:556–580`) -/

/-- Lookup table 1 (`byte_1_high`, indexed by `prev1 >>> 4`), matching Table 9 bit-for-bit:
- bit 0 (`0x01`): Too Short (Table 8 bit 1)
- bit 1 (`0x02`): Too Long (Table 8 bit 0)
- bit 2 (`0x04`): Overlong 3-byte (Table 8 bit 4)
- bit 3 (`0x08`): Too Large `0xF4..0xFF` + `0x90..0xBF` (Table 8 bit 6)
- bit 4 (`0x10`): Surrogate (Table 8 bit 3)
- bit 5 (`0x20`): Overlong 2-byte (Table 8 bit 2)
- bit 6 (`0x40`): Overlong 4-byte / Too Large `0xF0, 0xF5..0xFF` + `0x80..0x8F` (Table 8 bit 5)
- bit 7 (`0x80`): Two Continuations (Table 8 bit 7). -/
def table1 (i : Fin 16) : UInt8 :=
  match i.val with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => 0x02
  | 8 | 9 | 10 | 11 => 0x80
  | 12 => 0x21
  | 13 => 0x01
  | 14 => 0x15
  | 15 => 0x49
  | _ => 0x00

/-- Lookup table 2 (`byte_1_low`, indexed by `prev1 &&& 0x0F`), matching Table 9 bit-for-bit. -/
def table2 (i : Fin 16) : UInt8 :=
  match i.val with
  | 0 => 0xE7
  | 1 => 0xA3
  | 2 | 3 => 0x83
  | 4 => 0x8B
  | 13 => 0xDB
  | _ => 0xCB

/-- Lookup table 3 (`byte_2_high`, indexed by `input >>> 4`), matching Table 9 bit-for-bit. -/
def table3 (i : Fin 16) : UInt8 :=
  match i.val with
  | 8 => 0xE6
  | 9 => 0xAE
  | 10 | 11 => 0xBA
  | _ => 0x01

/-- Scalar 2-byte classification routine from Figure 1 (`fig:pseudocpp`, `main.tex:553–560`):
combines three 16-entry nibble lookups on `(b₁ >>> 4, b₁ &&& 0x0F, b₂ >>> 4)` via bitwise AND. -/
def classifyPair (b₁ b₂ : UInt8) : UInt8 :=
  table1 (hiNibble b₁) &&& table2 (loNibble b₁) &&& table3 (hiNibble b₂)

/-! ### Table 8 (`tab:errorpatterns`, `main.tex:522–539`) Semantic Error Predicates -/

/-- Table 8 Row 0: Too Long (ASCII `0xxxxxxx` followed by continuation `10xxxxxx`). -/
def ErrTooLong (b₁ b₂ : UInt8) : Prop :=
  b₁ < 0x80 ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0xBF

/-- Table 8 Row 1: Too Short (multi-byte lead `11xxxxxx` followed by non-continuation). -/
def ErrTooShort (b₁ b₂ : UInt8) : Prop :=
  0xC0 ≤ b₁ ∧ (b₂ < 0x80 ∨ 0xC0 ≤ b₂)

/-- Table 8 Row 2: Overlong 2-Byte (`0xC0..0xC1` followed by continuation `10xxxxxx`). -/
def ErrOverlong2 (b₁ b₂ : UInt8) : Prop :=
  (0xC0 ≤ b₁ ∧ b₁ ≤ 0xC1) ∧ (0x80 ≤ b₂ ∧ b₂ ≤ 0xBF)

/-- Table 8 Row 3: Surrogate (`0xED` followed by `0xA0..0xBF`). -/
def ErrSurrogate (b₁ b₂ : UInt8) : Prop :=
  b₁ = 0xED ∧ (0xA0 ≤ b₂ ∧ b₂ ≤ 0xBF)

/-- Table 8 Row 4: Overlong 3-Byte (`0xE0` followed by `0x80..0x9F`). -/
def ErrOverlong3 (b₁ b₂ : UInt8) : Prop :=
  b₁ = 0xE0 ∧ (0x80 ≤ b₂ ∧ b₂ ≤ 0x9F)

/-- Table 8 Row 5: Overlong 4-Byte + Too Large (`0xF0` or `0xF5..0xFF` followed by `0x80..0x8F`). -/
def ErrOverlong4OrTooLargeLow (b₁ b₂ : UInt8) : Prop :=
  (b₁ = 0xF0 ∨ 0xF5 ≤ b₁) ∧ (0x80 ≤ b₂ ∧ b₂ ≤ 0x8F)

/-- Table 8 Row 6: Too Large (`0xF4..0xFF` followed by `0x90..0xBF`). -/
def ErrTooLargeHigh (b₁ b₂ : UInt8) : Prop :=
  0xF4 ≤ b₁ ∧ (0x90 ≤ b₂ ∧ b₂ ≤ 0xBF)

/-- Table 8 Row 7 (not an error): Two consecutive continuation bytes (`10xxxxxx`, `10xxxxxx`). -/
def IsTwoContinuations (b₁ b₂ : UInt8) : Prop :=
  (0x80 ≤ b₁ ∧ b₁ ≤ 0xBF) ∧ (0x80 ≤ b₂ ∧ b₂ ≤ 0xBF)

/-- Disjunction of all seven 2-byte error patterns in Table 8 (`tab:errorpatterns`). -/
def IsTwoByteError (b₁ b₂ : UInt8) : Prop :=
  ErrTooShort b₁ b₂ ∨ ErrTooLong b₁ b₂ ∨ ErrOverlong3 b₁ b₂ ∨ ErrTooLargeHigh b₁ b₂ ∨
  ErrSurrogate b₁ b₂ ∨ ErrOverlong2 b₁ b₂ ∨ ErrOverlong4OrTooLargeLow b₁ b₂

/-! ### Bit-Exact Characterization of `classifyPair` Across All 65,536 Byte Pairs -/

private theorem bit_and_three (a b c : UInt8) (k : Nat) :
    (a &&& b &&& c).toBitVec.getLsbD k =
      (a.toBitVec.getLsbD k && b.toBitVec.getLsbD k && c.toBitVec.getLsbD k) := by
  simp [UInt8.toBitVec_and]

private theorem table1_bit0 : ∀ i : Fin 16,
    (table1 i).toBitVec.getLsbD 0 = decide (12 ≤ i.val) := by decide

private theorem table2_bit0 : ∀ i : Fin 16,
    (table2 i).toBitVec.getLsbD 0 = true := by decide

private theorem table3_bit0 : ∀ i : Fin 16,
    (table3 i).toBitVec.getLsbD 0 = decide (i.val < 8 ∨ 12 ≤ i.val) := by decide

private theorem table1_bit1 : ∀ i : Fin 16,
    (table1 i).toBitVec.getLsbD 1 = decide (i.val < 8) := by decide

private theorem table2_bit1 : ∀ i : Fin 16,
    (table2 i).toBitVec.getLsbD 1 = true := by decide

private theorem table3_bit1 : ∀ i : Fin 16,
    (table3 i).toBitVec.getLsbD 1 = decide (8 ≤ i.val ∧ i.val ≤ 11) := by decide

private theorem table1_bit2 : ∀ i : Fin 16,
    (table1 i).toBitVec.getLsbD 2 = decide (i.val = 14) := by decide

private theorem table2_bit2 : ∀ i : Fin 16,
    (table2 i).toBitVec.getLsbD 2 = decide (i.val = 0) := by decide

private theorem table3_bit2 : ∀ i : Fin 16,
    (table3 i).toBitVec.getLsbD 2 = decide (8 ≤ i.val ∧ i.val ≤ 9) := by decide

private theorem table1_bit3 : ∀ i : Fin 16,
    (table1 i).toBitVec.getLsbD 3 = decide (i.val = 15) := by decide

private theorem table2_bit3 : ∀ i : Fin 16,
    (table2 i).toBitVec.getLsbD 3 = decide (4 ≤ i.val) := by decide

private theorem table3_bit3 : ∀ i : Fin 16,
    (table3 i).toBitVec.getLsbD 3 = decide (9 ≤ i.val ∧ i.val ≤ 11) := by decide

private theorem table1_bit4 : ∀ i : Fin 16,
    (table1 i).toBitVec.getLsbD 4 = decide (i.val = 14) := by decide

private theorem table2_bit4 : ∀ i : Fin 16,
    (table2 i).toBitVec.getLsbD 4 = decide (i.val = 13) := by decide

private theorem table3_bit4 : ∀ i : Fin 16,
    (table3 i).toBitVec.getLsbD 4 = decide (10 ≤ i.val ∧ i.val ≤ 11) := by decide

private theorem table1_bit5 : ∀ i : Fin 16,
    (table1 i).toBitVec.getLsbD 5 = decide (i.val = 12) := by decide

private theorem table2_bit5 : ∀ i : Fin 16,
    (table2 i).toBitVec.getLsbD 5 = decide (i.val ≤ 1) := by decide

private theorem table3_bit5 : ∀ i : Fin 16,
    (table3 i).toBitVec.getLsbD 5 = decide (8 ≤ i.val ∧ i.val ≤ 11) := by decide

private theorem table1_bit6 : ∀ i : Fin 16,
    (table1 i).toBitVec.getLsbD 6 = decide (i.val = 15) := by decide

private theorem table2_bit6 : ∀ i : Fin 16,
    (table2 i).toBitVec.getLsbD 6 = decide (i.val = 0 ∨ 5 ≤ i.val) := by decide

private theorem table3_bit6 : ∀ i : Fin 16,
    (table3 i).toBitVec.getLsbD 6 = decide (i.val = 8) := by decide

private theorem table1_bit7 : ∀ i : Fin 16,
    (table1 i).toBitVec.getLsbD 7 = decide (8 ≤ i.val ∧ i.val ≤ 11) := by decide

private theorem table2_bit7 : ∀ i : Fin 16,
    (table2 i).toBitVec.getLsbD 7 = true := by decide

private theorem table3_bit7 : ∀ i : Fin 16,
    (table3 i).toBitVec.getLsbD 7 = decide (8 ≤ i.val ∧ i.val ≤ 11) := by decide

/-- Bit 0 of `classifyPair b₁ b₂` is set iff `(b₁, b₂)` matches Table 8's `Too Short` pattern. -/
theorem classifyPair_bit0_iff (b₁ b₂ : UInt8) :
    (classifyPair b₁ b₂).toBitVec.getLsbD 0 = true ↔ ErrTooShort b₁ b₂ := by
  unfold classifyPair ErrTooShort
  rw [bit_and_three, table1_bit0, table2_bit0, table3_bit0]
  simp only [hiNibble_val, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat]
  have h1 : b₁.toNat < 256 := b₁.toNat_lt
  have h2 : b₂.toNat < 256 := b₂.toNat_lt
  omega

/-- Bit 1 of `classifyPair b₁ b₂` is set iff `(b₁, b₂)` matches Table 8's `Too Long` pattern. -/
theorem classifyPair_bit1_iff (b₁ b₂ : UInt8) :
    (classifyPair b₁ b₂).toBitVec.getLsbD 1 = true ↔ ErrTooLong b₁ b₂ := by
  unfold classifyPair ErrTooLong
  rw [bit_and_three, table1_bit1, table2_bit1, table3_bit1]
  simp only [hiNibble_val, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat]
  have h1 : b₁.toNat < 256 := b₁.toNat_lt
  have h2 : b₂.toNat < 256 := b₂.toNat_lt
  omega

/-- Bit 2 of `classifyPair b₁ b₂` is set iff `(b₁, b₂)` matches Table 8's `Overlong (3-Byte)`. -/
theorem classifyPair_bit2_iff (b₁ b₂ : UInt8) :
    (classifyPair b₁ b₂).toBitVec.getLsbD 2 = true ↔ ErrOverlong3 b₁ b₂ := by
  unfold classifyPair ErrOverlong3
  rw [bit_and_three, table1_bit2, table2_bit2, table3_bit2]
  simp only [hiNibble_val, loNibble_val, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj]
  have h1 : b₁.toNat < 256 := b₁.toNat_lt
  have h2 : b₂.toNat < 256 := b₂.toNat_lt
  omega

/-- Bit 3 of `classifyPair b₁ b₂` is set iff `(b₁, b₂)` matches Table 8's `Too Large` high row. -/
theorem classifyPair_bit3_iff (b₁ b₂ : UInt8) :
    (classifyPair b₁ b₂).toBitVec.getLsbD 3 = true ↔ ErrTooLargeHigh b₁ b₂ := by
  unfold classifyPair ErrTooLargeHigh
  rw [bit_and_three, table1_bit3, table2_bit3, table3_bit3]
  simp only [hiNibble_val, loNibble_val, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
  have h1 : b₁.toNat < 256 := b₁.toNat_lt
  have h2 : b₂.toNat < 256 := b₂.toNat_lt
  omega

/-- Bit 4 of `classifyPair b₁ b₂` is set iff `(b₁, b₂)` matches Table 8's `Surrogate` pattern. -/
theorem classifyPair_bit4_iff (b₁ b₂ : UInt8) :
    (classifyPair b₁ b₂).toBitVec.getLsbD 4 = true ↔ ErrSurrogate b₁ b₂ := by
  unfold classifyPair ErrSurrogate
  rw [bit_and_three, table1_bit4, table2_bit4, table3_bit4]
  simp only [hiNibble_val, loNibble_val, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj]
  have h1 : b₁.toNat < 256 := b₁.toNat_lt
  have h2 : b₂.toNat < 256 := b₂.toNat_lt
  omega

/-- Bit 5 of `classifyPair b₁ b₂` is set iff `(b₁, b₂)` matches Table 8's `Overlong (2-Byte)`. -/
theorem classifyPair_bit5_iff (b₁ b₂ : UInt8) :
    (classifyPair b₁ b₂).toBitVec.getLsbD 5 = true ↔ ErrOverlong2 b₁ b₂ := by
  unfold classifyPair ErrOverlong2
  rw [bit_and_three, table1_bit5, table2_bit5, table3_bit5]
  simp only [hiNibble_val, loNibble_val, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
  have h1 : b₁.toNat < 256 := b₁.toNat_lt
  have h2 : b₂.toNat < 256 := b₂.toNat_lt
  omega

/-- Bit 6 of `classifyPair b₁ b₂` is set iff `(b₁, b₂)` matches Table 8's `Overlong (4-Byte)`
plus `Too Large` low-continuation row. -/
theorem classifyPair_bit6_iff (b₁ b₂ : UInt8) :
    (classifyPair b₁ b₂).toBitVec.getLsbD 6 = true ↔ ErrOverlong4OrTooLargeLow b₁ b₂ := by
  unfold classifyPair ErrOverlong4OrTooLargeLow
  rw [bit_and_three, table1_bit6, table2_bit6, table3_bit6]
  simp only [hiNibble_val, loNibble_val, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj]
  have h1 : b₁.toNat < 256 := b₁.toNat_lt
  have h2 : b₂.toNat < 256 := b₂.toNat_lt
  omega

/-- Bit 7 of `classifyPair b₁ b₂` is set iff both `b₁` and `b₂` are continuation bytes
(Table 8 Row 7, `main.tex:537`). -/
theorem classifyPair_bit7_iff (b₁ b₂ : UInt8) :
    (classifyPair b₁ b₂).toBitVec.getLsbD 7 = true ↔ IsTwoContinuations b₁ b₂ := by
  unfold classifyPair IsTwoContinuations
  rw [bit_and_three, table1_bit7, table2_bit7, table3_bit7]
  simp only [hiNibble_val, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
  have h1 : b₁.toNat < 256 := b₁.toNat_lt
  have h2 : b₂.toNat < 256 := b₂.toNat_lt
  omega

/-- Exact 7-bit error mask characterization: bits `0..6` of `classifyPair b₁ b₂` are all `0`
if and only if `(b₁, b₂)` matches none of the 7 consolidated error patterns of Table 8. -/
theorem classifyPair_errBits_zero_iff (b₁ b₂ : UInt8) :
    (classifyPair b₁ b₂ &&& 0x7F = 0) ↔ ¬ IsTwoByteError b₁ b₂ := by
  have hmask : ∀ k < 8, (0x7F : UInt8).toBitVec.getLsbD k = decide (k < 7) := by
    intro k hk
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hall_bits : (classifyPair b₁ b₂ &&& 0x7F = 0) ↔
      ∀ k < 7, (classifyPair b₁ b₂).toBitVec.getLsbD k = false := by
    constructor
    · intro h k hk
      have hb := congrArg (fun x : UInt8 => x.toBitVec.getLsbD k) h
      rw [UInt8.toBitVec_and, BitVec.getLsbD_and, hmask k (by omega)] at hb
      simpa [hk] using hb
    · intro h
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      rw [UInt8.toBitVec_and, BitVec.getLsbD_and, hmask k hk]
      by_cases hk7 : k < 7
      · simp [hk7, h k hk7]
      · simp [hk7]
  rw [hall_bits]
  unfold IsTwoByteError
  rw [← classifyPair_bit0_iff, ← classifyPair_bit1_iff, ← classifyPair_bit2_iff,
    ← classifyPair_bit3_iff, ← classifyPair_bit4_iff, ← classifyPair_bit5_iff,
    ← classifyPair_bit6_iff]
  constructor
  · intro h hor
    rcases hor with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · exact Bool.false_ne_true ((h 0 (by omega)).symm.trans h0)
    · exact Bool.false_ne_true ((h 1 (by omega)).symm.trans h1)
    · exact Bool.false_ne_true ((h 2 (by omega)).symm.trans h2)
    · exact Bool.false_ne_true ((h 3 (by omega)).symm.trans h3)
    · exact Bool.false_ne_true ((h 4 (by omega)).symm.trans h4)
    · exact Bool.false_ne_true ((h 5 (by omega)).symm.trans h5)
    · exact Bool.false_ne_true ((h 6 (by omega)).symm.trans h6)
  · intro hnot k hk
    cases hbit : (classifyPair b₁ b₂).toBitVec.getLsbD k
    · rfl
    · exfalso
      apply hnot
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl hbit
      · exact Or.inr (Or.inl hbit)
      · exact Or.inr (Or.inr (Or.inl hbit))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hbit)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbit))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbit)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hbit)))))

/-- ASCII left-invariance: for any ASCII byte `a < 0x80`, `classifyPair a b₂ = classifyPair 0 b₂`.
This underpins both virtual zero-initialization (`main.tex:470`) and the ASCII fast path
(`main.tex:607–615`). -/
theorem classifyPair_ascii_left {a : UInt8} (ha : a < 0x80) (b₂ : UInt8) :
    classifyPair a b₂ = classifyPair 0 b₂ := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hlt : a.toNat < 128 := by simpa [UInt8.toNat_ofNat] using UInt8.lt_iff_toNat_lt.mp ha
  have hhi : (hiNibble a).val < 8 := by rw [hiNibble_val]; omega
  have ht1 : table1 (hiNibble a) = 0x02 := by
    have hv : (hiNibble a).val = 0 ∨ (hiNibble a).val = 1 ∨ (hiNibble a).val = 2 ∨
        (hiNibble a).val = 3 ∨ (hiNibble a).val = 4 ∨ (hiNibble a).val = 5 ∨
        (hiNibble a).val = 6 ∨ (hiNibble a).val = 7 := by omega
    unfold table1
    rcases hv with h | h | h | h | h | h | h | h <;> simp [h]
  have ht1_0 : table1 (hiNibble 0) = 0x02 := by decide
  have ht2_bit1 : (table2 (loNibble a)).toBitVec.getLsbD 1 = true := table2_bit1 (loNibble a)
  have ht2_0_bit1 : (table2 (loNibble 0)).toBitVec.getLsbD 1 = true := table2_bit1 (loNibble 0)
  unfold classifyPair
  rw [ht1, ht1_0, bit_and_three, bit_and_three]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · rw [ht2_bit1, ht2_0_bit1]
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp

/-- `pshufb` indexing (`loNibble`) of `b >>> 4` recovers `hiNibble b`. -/
theorem loNibble_shr4 (b : UInt8) : loNibble (b >>> 4) = hiNibble b := by
  apply Fin.ext
  rw [loNibble_val, hiNibble_val, UInt8.toNat_shiftRight]
  have hlt : b.toNat < 256 := b.toNat_lt
  simp only [UInt8.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- `pshufb` indexing (`loNibble`) of `b &&& 0x0F` recovers `loNibble b`. -/
theorem loNibble_and_0F (b : UInt8) : loNibble (b &&& 0x0F) = loNibble b := by
  apply Fin.ext
  rw [loNibble_val, loNibble_val, UInt8.toNat_and]
  have h15 : (0x0F : UInt8).toNat = 15 := rfl
  rw [h15, Nat.and_two_pow_sub_one_eq_mod _ 4]
  simp only [Nat.reducePow, Nat.mod_mod]

/-- Figure 1's three `pshufb` lookups (`loNibble` indexing of `b₁ >>> 4`, `b₁ &&& 0x0F`, and
`b₂ >>> 4`) combined with bitwise AND equal `classifyPair b₁ b₂`. -/
theorem pshufb_three_tables_eq_classifyPair (b₁ b₂ : UInt8) :
    table1 (loNibble (b₁ >>> 4)) &&& table2 (loNibble (b₁ &&& 0x0F)) &&&
      table3 (loNibble (b₂ >>> 4)) = classifyPair b₁ b₂ := by
  rw [loNibble_shr4, loNibble_and_0F, loNibble_shr4]
  rfl

/-- Bits `0..6` of `classifyPair b₁ b₂` are nonzero iff `(b₁, b₂)` triggers one of the 7
Table 8 error patterns. -/
theorem classifyPair_errBits_ne_zero_iff (b₁ b₂ : UInt8) :
    (classifyPair b₁ b₂ &&& 0x7F) ≠ 0 ↔ IsTwoByteError b₁ b₂ := by
  rw [ne_eq, classifyPair_errBits_zero_iff, Classical.not_not]

/-- XORing `classifyPair b₁ b₂` with `0x80` when `expectTwoConts = true` (and `0x00` otherwise)
yields `0` iff `(b₁, b₂)` has no 2-byte error and matches `expectTwoConts` on consecutive
continuation bytes. -/
theorem classifyPair_xor_bit7_eq_zero_iff (b₁ b₂ : UInt8) (expectTwoConts : Bool) :
    (classifyPair b₁ b₂ ^^^ (if expectTwoConts then (0x80 : UInt8) else 0x00)) = 0 ↔
      ¬ IsTwoByteError b₁ b₂ ∧ (IsTwoContinuations b₁ b₂ ↔ expectTwoConts = true) := by
  have hbit7_mask : ∀ k < 8,
      ((if expectTwoConts then (0x80 : UInt8) else 0x00).toBitVec.getLsbD k) =
        (decide (k = 7) && expectTwoConts) := by
    intro k hk
    cases expectTwoConts <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.and_false,
      Bool.and_true]
    · simp
    · have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have herr_iff : ¬ IsTwoByteError b₁ b₂ ↔
      ∀ k < 7, (classifyPair b₁ b₂).toBitVec.getLsbD k = false := by
    rw [← classifyPair_errBits_zero_iff]
    have hmask : ∀ k < 8, (0x7F : UInt8).toBitVec.getLsbD k = decide (k < 7) := by
      intro k hk
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    constructor
    · intro h k hk
      have hb := congrArg (fun x : UInt8 => x.toBitVec.getLsbD k) h
      rw [UInt8.toBitVec_and, BitVec.getLsbD_and, hmask k (by omega)] at hb
      simpa [hk] using hb
    · intro h
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      rw [UInt8.toBitVec_and, BitVec.getLsbD_and, hmask k hk]
      by_cases hk7 : k < 7
      · simp [hk7, h k hk7]
      · simp [hk7]
  rw [herr_iff, ← classifyPair_bit7_iff]
  constructor
  · intro h
    constructor
    · intro k hk
      have hb := congrArg (fun x : UInt8 => x.toBitVec.getLsbD k) h
      rw [UInt8.toBitVec_xor, BitVec.getLsbD_xor, hbit7_mask k (by omega)] at hb
      have hne : k ≠ 7 := by omega
      simpa [hne] using hb
    · have hb := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 7) h
      rw [UInt8.toBitVec_xor, BitVec.getLsbD_xor, hbit7_mask 7 (by omega)] at hb
      simp only [decide_true, Bool.true_and, UInt8.toBitVec_ofNat, BitVec.getLsbD_zero] at hb
      cases hc : (classifyPair b₁ b₂).toBitVec.getLsbD 7 <;> cases expectTwoConts <;> simp_all
  · rintro ⟨hlow, h7⟩
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [UInt8.toBitVec_xor, BitVec.getLsbD_xor, hbit7_mask k hk]
    by_cases hk7 : k < 7
    · have hne : k ≠ 7 := by omega
      simp [hne, hlow k hk7]
    · have heq : k = 7 := by omega
      subst heq
      simp only [decide_true, Bool.true_and, UInt8.toBitVec_ofNat, BitVec.getLsbD_zero]
      cases hc : (classifyPair b₁ b₂).toBitVec.getLsbD 7 <;> cases expectTwoConts <;> simp_all

/-- `IsTwoContinuations b₁ b₂` holds iff both `b₁` and `b₂` are UTF-8 continuation bytes. -/
theorem isTwoContinuations_iff (b₁ b₂ : UInt8) :
    IsTwoContinuations b₁ b₂ ↔
      isContinuationByte b₁ = true ∧ isContinuationByte b₂ = true := by
  unfold IsTwoContinuations
  rw [isContinuationByte_iff, isContinuationByte_iff]

/-- After an ASCII byte `b₁ < 0x80`, `(b₁, b₂)` has no 2-byte error iff `b₂` is not a
continuation byte. -/
theorem not_isTwoByteError_of_ascii_iff {b₁ : UInt8} (hb₁ : b₁ < 0x80) (b₂ : UInt8) :
    ¬ IsTwoByteError b₁ b₂ ↔ isContinuationByte b₂ = false := by
  unfold IsTwoByteError ErrTooShort ErrTooLong ErrOverlong3 ErrTooLargeHigh
    ErrSurrogate ErrOverlong2 ErrOverlong4OrTooLargeLow
  rw [isContinuationByte_eq_false_iff]
  simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat, ← UInt8.toNat_inj]
    at hb₁ ⊢
  omega

/-- Before an ASCII byte `b₂ < 0x80`, `(b₁, b₂)` has no 2-byte error iff `b₁ < 0xC0`. -/
theorem not_isTwoByteError_of_ascii_right_iff (b₁ : UInt8) {b₂ : UInt8} (hb₂ : b₂ < 0x80) :
    ¬ IsTwoByteError b₁ b₂ ↔ b₁ < 0xC0 := by
  unfold IsTwoByteError ErrTooShort ErrTooLong ErrOverlong3 ErrTooLargeHigh
    ErrSurrogate ErrOverlong2 ErrOverlong4OrTooLargeLow
  simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat, ← UInt8.toNat_inj]
    at hb₂ ⊢
  omega

/-- Starting from a continuation byte `0x80 ≤ b₁ ≤ 0xBF`, `(b₁, b₂)` never triggers any of the
7 two-byte error patterns (3- and 4-byte continuation validity is checked via bit 7 instead). -/
theorem not_isTwoByteError_of_cont {b₁ : UInt8} (hb₁ : isContinuationByte b₁ = true) (b₂ : UInt8) :
    ¬ IsTwoByteError b₁ b₂ := by
  rw [isContinuationByte_iff] at hb₁
  unfold IsTwoByteError ErrTooShort ErrTooLong ErrOverlong3 ErrTooLargeHigh
    ErrSurrogate ErrOverlong2 ErrOverlong4OrTooLargeLow
  simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat, ← UInt8.toNat_inj]
    at hb₁ ⊢
  omega

/-- Invalid leading bytes (`0xC0`, `0xC1`, or `0xF5..0xFF`) always trigger a 2-byte error
regardless of the following byte `b₂`. -/
theorem isTwoByteError_of_invalid_lead {b₁ : UInt8}
    (hb₁ : (0xC0 ≤ b₁ ∧ b₁ ≤ 0xC1) ∨ 0xF5 ≤ b₁) (b₂ : UInt8) :
    IsTwoByteError b₁ b₂ := by
  unfold IsTwoByteError ErrTooShort ErrTooLong ErrOverlong3 ErrTooLargeHigh
    ErrSurrogate ErrOverlong2 ErrOverlong4OrTooLargeLow
  simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat, ← UInt8.toNat_inj]
    at hb₁ ⊢
  omega

/-- For a valid 2-byte lead `0xC2 ≤ b₁ ≤ 0xDF`, `(b₁, b₂)` has no 2-byte error iff
`IsValid2Byte b₁ b₂`. -/
theorem not_isTwoByteError_of_lead2_iff {b₁ : UInt8} (hlo : 0xC2 ≤ b₁) (hhi : b₁ ≤ 0xDF)
    (b₂ : UInt8) :
    ¬ IsTwoByteError b₁ b₂ ↔ IsValid2Byte b₁ b₂ := by
  unfold IsTwoByteError ErrTooShort ErrTooLong ErrOverlong3 ErrTooLargeHigh
    ErrSurrogate ErrOverlong2 ErrOverlong4OrTooLargeLow
  rw [isValid2Byte_iff]
  simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat, ← UInt8.toNat_inj]
    at hlo hhi ⊢
  omega

/-- For a 3-byte lead `0xE0 ≤ b₁ ≤ 0xEF` and any continuation byte `b₃`, `(b₁, b₂)` has no
2-byte error iff `IsValid3Byte b₁ b₂ b₃`. -/
theorem not_isTwoByteError_of_lead3_iff {b₁ : UInt8} (hlo : 0xE0 ≤ b₁) (hhi : b₁ ≤ 0xEF)
    {b₂ b₃ : UInt8} (hb₃ : isContinuationByte b₃ = true) :
    ¬ IsTwoByteError b₁ b₂ ↔ IsValid3Byte b₁ b₂ b₃ := by
  rw [isContinuationByte_iff] at hb₃
  unfold IsTwoByteError ErrTooShort ErrTooLong ErrOverlong3 ErrTooLargeHigh
    ErrSurrogate ErrOverlong2 ErrOverlong4OrTooLargeLow
  rw [isValid3Byte_iff]
  simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat, ← UInt8.toNat_inj]
    at hlo hhi hb₃ ⊢
  omega

/-- For a 4-byte lead `0xF0 ≤ b₁ ≤ 0xF4` and any continuation bytes `b₃, b₄`, `(b₁, b₂)` has no
2-byte error iff `IsValid4Byte b₁ b₂ b₃ b₄`. -/
theorem not_isTwoByteError_of_lead4_iff {b₁ : UInt8} (hlo : 0xF0 ≤ b₁) (hhi : b₁ ≤ 0xF4)
    {b₂ b₃ b₄ : UInt8} (hb₃ : isContinuationByte b₃ = true) (hb₄ : isContinuationByte b₄ = true) :
    ¬ IsTwoByteError b₁ b₂ ↔ IsValid4Byte b₁ b₂ b₃ b₄ := by
  rw [isContinuationByte_iff] at hb₃ hb₄
  unfold IsTwoByteError ErrTooShort ErrTooLong ErrOverlong3 ErrTooLargeHigh
    ErrSurrogate ErrOverlong2 ErrOverlong4OrTooLargeLow
  rw [isValid4Byte_iff]
  simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat, ← UInt8.toNat_inj]
    at hlo hhi hb₃ hb₄ ⊢
  omega

/-! ### Exact Verification of Table 9 (`tab:illustraiton`, `main.tex:566–582`) -/

/-- Exact bit-for-bit verification of Table 9 (`tab:illustraiton`, `main.tex:571–580`) for the
11-byte null-terminated input `[0x39, 0xC3, 0xA7, 0xE9, 0x8F, 0xA1, 0xF0, 0x9F, 0x98, 0x80, 0x00]`
with zero previous input: all four rows (`byte_1_high`, `byte_1_low`, `byte_2_high`, and
their bitwise AND `classify`) match Table 9 identically. -/
theorem table9_illustration_exact :
    let input : List UInt8 := [0x39, 0xC3, 0xA7, 0xE9, 0x8F, 0xA1, 0xF0, 0x9F, 0x98, 0x80, 0x00]
    let prev1 : List UInt8 := [0x00, 0x39, 0xC3, 0xA7, 0xE9, 0x8F, 0xA1, 0xF0, 0x9F, 0x98, 0x80]
    (prev1.map fun b => table1 (hiNibble b)) =
      [0x02, 0x02, 0x21, 0x80, 0x15, 0x80, 0x80, 0x49, 0x80, 0x80, 0x80] ∧
    (prev1.map fun b => table2 (loNibble b)) =
      [0xE7, 0xCB, 0x83, 0xCB, 0xCB, 0xCB, 0xA3, 0xE7, 0xCB, 0xCB, 0xE7] ∧
    (input.map fun b => table3 (hiNibble b)) =
      [0x01, 0x01, 0xBA, 0x01, 0xE6, 0xBA, 0x01, 0xAE, 0xAE, 0xE6, 0x01] ∧
    (List.zipWith classifyPair prev1 input) =
      [0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x00, 0x00, 0x80, 0x80, 0x00] := by
  decide

/-! ### Source Note Witness for Table 6 (`tab:invalid2bytepatterns`) vs. Table 8 -/

/-- Witness confirming that the consolidated 7-pattern Table 8 (`tab:errorpatterns`,
`main.tex:528–536`) is sharp on the 4-byte boundary pairs `0xF0 0x90` (valid `U+010000` prefix),
`0xF0 0x8F` (overlong 4-byte), `0xF4 0x8F` (valid `U+10FFFF` prefix), `0xF4 0x90` (too large
`U+110000` prefix), and 5-byte lead `0xF8 0x80`, correcting the informal summary typos in Table 6
(`tab:invalid2bytepatterns`, `main.tex:485,486,489,491`). -/
theorem table8_boundary_sharpness :
    ¬ IsTwoByteError 0xF0 0x90 ∧
    IsTwoByteError 0xF0 0x8F ∧
    ¬ IsTwoByteError 0xF4 0x8F ∧
    IsTwoByteError 0xF4 0x90 ∧
    IsTwoByteError 0xF8 0x80 ∧
    IsTwoByteError 0xC2 0xC2 := by
  simp only [← classifyPair_errBits_ne_zero_iff]
  decide

end Papers.arxiv_2010_03090

end
