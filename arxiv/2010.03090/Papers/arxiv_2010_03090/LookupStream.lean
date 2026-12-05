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
public import Papers.arxiv_2010_03090.LookupTables

/-!
# SIMD Vector Primitives and Stream-Level Correctness of `lookup`

Formalizes the SIMD register model, saturated subtraction, 3- and 4-byte continuation checking,
incomplete-stream check, and stream-level equivalence theorem underlying Sections 6.1–6.3
(`main.tex:468–605`) of John Keiser and Daniel Lemire,
*"Validating UTF-8 In Less Than One Instruction Per Byte"* (`arXiv:2010.03090`).

## Main definitions

- `SimdVec`, `simdZero`, `simdSplat`, `simdOr`, `simdAnd`, `simdXor`, `simdShr4`,
  `simdLookup16`, `simdPrev`, `simdIsZero`, `simdClassify`: register-width-generic SIMD byte
  operations (`w ≥ 3`) matching Figure 1 (`fig:pseudocpp`, `main.tex:553–560`).
- `subSat`, `simdSubSat`, `mustBe23`, `lookupStep`: unsigned saturated subtraction
  (`main.tex:598`), expected 3rd/4th continuation mask (`must23_80`), and combined XOR step.
- `incompleteThreshold`, `incompleteCheck`: Section 6.3 end-of-stream check (`main.tex:604`).
- `getByte`, `LookupStreamValid`: zero-extended byte access and the stream-level specification
  of Sections 6.1–6.3.

## Main results

- `simdClassify_apply`, `mustBe23_apply`, `lookupStep_apply_eq_zero_iff`: exact lane-wise
  characterizations of `simdClassify`, `mustBe23`, and `lookupStep`.
- `subSat_pos_iff`, `subSat_0xDF_ne_zero_iff`, `subSat_0xEF_ne_zero_iff`,
  `uint8_max_eq_right_iff`: exactness of saturated-subtraction and unsigned-maximum emulations
  of unsigned comparisons (`main.tex:598, 604`).
- `incompleteCheck_eq_zero_iff`: equivalence with `last[w-1] < 0xC0 ∧ last[w-2] < 0xE0 ∧
  last[w-3] < 0xF0`.
- `lookupStreamValid_iff_isValidUTF8Bytes`: exact stream-level equivalence with canonical UTF-8
  validity.
- `table9_lookupStep_zero`: exact verification of the Table 9 continuation mask
  (`main.tex:584–590`) and zero error output on Table 9's 11-byte example.
-/

public section

namespace Papers.arxiv_2010_03090

/-! ### SIMD Byte Vector Primitives (Section 6, `main.tex:468–475, 553–560`) -/

/-- A `w`-byte SIMD vector register (e.g. `w = 16` for 128-bit SSE/NEON, `w = 32` for 256-bit
AVX2, `w = 64` for 512-bit AVX-512). -/
abbrev SimdVec (w : Nat) : Type := Fin w → UInt8

/-- All-zero SIMD register. -/
def simdZero {w : Nat} : SimdVec w := fun _ => 0

/-- Constant-broadcast SIMD register. -/
def simdSplat {w : Nat} (b : UInt8) : SimdVec w := fun _ => b

/-- Lane-wise bitwise OR of two SIMD registers. -/
def simdOr {w : Nat} (a b : SimdVec w) : SimdVec w := fun i => a i ||| b i

/-- Lane-wise bitwise AND of two SIMD registers. -/
def simdAnd {w : Nat} (a b : SimdVec w) : SimdVec w := fun i => a i &&& b i

/-- Lane-wise bitwise XOR of two SIMD registers. -/
def simdXor {w : Nat} (a b : SimdVec w) : SimdVec w := fun i => a i ^^^ b i

/-- Lane-wise logical right shift by 4 bits. -/
def simdShr4 {w : Nat} (a : SimdVec w) : SimdVec w := fun i => a i >>> 4

/-- Vectorized 16-entry nibble lookup (`vpshufb` / `vtbl`, `main.tex:512`), indexing `tbl` by
the low 4 bits (`loNibble`) of each lane of `idx`. -/
def simdLookup16 {w : Nat} (tbl : Fin 16 → UInt8) (idx : SimdVec w) : SimdVec w :=
  fun i => tbl (loNibble (idx i))

/-- Register-shifting alignment operator `m_k(prev, cur)` (`input.prev<k>(previous_input)`,
`main.tex:469, 519, 555`): shifts `cur` right by `k` bytes, pulling the last `k` bytes of `prev`
into lanes `0..k-1`. -/
def simdPrev {w : Nat} (k : Nat) (hk : k ≤ w) (prev cur : SimdVec w) : SimdVec w :=
  fun i =>
    if h : i.val < k then
      prev ⟨w - k + i.val, by omega⟩
    else
      cur ⟨i.val - k, by omega⟩

/-- Returns `true` iff every lane of `v` is `0`. -/
def simdIsZero {w : Nat} (v : SimdVec w) : Bool :=
  (List.finRange w).all fun i => v i == 0

/-- `simdIsZero v = true` iff `v = simdZero`. -/
theorem simdIsZero_eq_true_iff {w : Nat} (v : SimdVec w) :
    simdIsZero v = true ↔ v = simdZero := by
  simp [simdIsZero, List.all_eq_true, funext_iff, simdZero]

/-- Lane-wise evaluation of `simdZero`. -/
theorem simdZero_apply {w : Nat} (i : Fin w) : simdZero i = 0 := by
  rfl

/-- Lane-wise evaluation of `simdOr`. -/
theorem simdOr_apply {w : Nat} (a b : SimdVec w) (i : Fin w) :
    simdOr a b i = (a i ||| b i) := by
  rfl

/-- Lane-wise evaluation of `simdXor`. -/
theorem simdXor_apply {w : Nat} (a b : SimdVec w) (i : Fin w) :
    simdXor a b i = (a i ^^^ b i) := by
  rfl

/-- Right identity of `simdOr` with `simdZero`. -/
@[simp]
theorem simdOr_simdZero {w : Nat} (a : SimdVec w) : simdOr a simdZero = a := by
  funext i; simp [simdOr, simdZero]

/-- Lane-wise evaluation of `simdPrev`. -/
theorem simdPrev_apply {w : Nat} (k : Nat) (hk : k ≤ w) (prev cur : SimdVec w) (i : Fin w) :
    simdPrev k hk prev cur i =
      if h : i.val < k then prev ⟨w - k + i.val, by omega⟩ else cur ⟨i.val - k, by omega⟩ := by
  rfl

/-- Figure 1 (`fig:pseudocpp`, `main.tex:553–560`) vectorized 2-byte classification routine. -/
def simdClassify {w : Nat} (hw : 1 ≤ w) (cur prev : SimdVec w) : SimdVec w :=
  let prev1 := simdPrev 1 hw prev cur
  let byte1High := simdLookup16 table1 (simdShr4 prev1)
  let byte1Low := simdLookup16 table2 (simdAnd prev1 (simdSplat 0x0F))
  let byte2High := simdLookup16 table3 (simdShr4 cur)
  simdAnd (simdAnd byte1High byte1Low) byte2High

/-- Lane `i` of `simdClassify hw cur prev` equals `classifyPair (simdPrev 1 hw prev cur i) (cur i)`.
-/
theorem simdClassify_apply {w : Nat} (hw : 1 ≤ w) (cur prev : SimdVec w) (i : Fin w) :
    simdClassify hw cur prev i = classifyPair (simdPrev 1 hw prev cur i) (cur i) := by
  unfold simdClassify simdAnd simdLookup16 simdShr4 simdSplat
  exact pshufb_three_tables_eq_classifyPair (simdPrev 1 hw prev cur i) (cur i)

/-! ### Saturated Subtraction, `mustBe23`, `lookupStep`, and `incompleteCheck` -/

/-- Unsigned 8-bit saturated subtraction (`vpsubusb` / `vqsub`, `main.tex:598`). -/
def subSat (a b : UInt8) : UInt8 :=
  if a ≤ b then 0 else a - b

/-- Lane-wise unsigned saturated subtraction on SIMD registers. -/
def simdSubSat {w : Nat} (a b : SimdVec w) : SimdVec w :=
  fun i => subSat (a i) (b i)

/-- `subSat a b = 0` iff `a ≤ b`. -/
theorem subSat_eq_zero_iff (a b : UInt8) : subSat a b = 0 ↔ a ≤ b := by
  unfold subSat
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    constructor
    · intro hzero
      exfalso
      have hsub := congrArg UInt8.toNat hzero
      rw [UInt8.toNat_sub] at hsub
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h hsub
      have ha : a.toNat < 256 := a.toNat_lt
      have hb : b.toNat < 256 := b.toNat_lt
      omega
    · intro hle
      exact absurd hle h

/-- `subSat a b ≠ 0` iff `b < a` (`main.tex:598`). -/
theorem subSat_ne_zero_iff (a b : UInt8) : subSat a b ≠ 0 ↔ b < a := by
  rw [ne_eq, subSat_eq_zero_iff]
  simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt]
  omega

/-- `0 < subSat a b` iff `b < a` (`main.tex:598`). -/
theorem subSat_pos_iff (a b : UInt8) : 0 < subSat a b ↔ b < a := by
  rw [← subSat_ne_zero_iff a b]
  simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat, ne_eq, ← UInt8.toNat_inj]
  omega

/-- Saturated subtraction by `0xDF = 0xE0 - 1` is nonzero iff `0xE0 ≤ b` (`111xxxxx`,
`main.tex:598`). -/
theorem subSat_0xDF_ne_zero_iff (b : UInt8) : subSat b 0xDF ≠ 0 ↔ 0xE0 ≤ b := by
  rw [subSat_ne_zero_iff]
  simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
  omega

/-- Saturated subtraction by `0xEF = 0xF0 - 1` is nonzero iff `0xF0 ≤ b` (`1111xxxx`,
`main.tex:598`). -/
theorem subSat_0xEF_ne_zero_iff (b : UInt8) : subSat b 0xEF ≠ 0 ↔ 0xF0 ≤ b := by
  rw [subSat_ne_zero_iff]
  simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
  omega

/-- Unsigned maximum alternative (`main.tex:604`): `max a b = b` iff `a ≤ b`. -/
theorem uint8_max_eq_right_iff (a b : UInt8) : max a b = b ↔ a ≤ b := by
  simp only [max, Max.max]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · constructor
    · intro hab; rw [hab]; exact UInt8.le_refl b
    · intro hle; exact absurd hle h

/-- Bitwise OR of two bytes is `0` iff both bytes are `0`. -/
theorem uint8_or_eq_zero_iff (a b : UInt8) : (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor <;>
    · apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      have hb := congrArg (fun x : UInt8 => x.toBitVec.getLsbD k) h
      rw [UInt8.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_ofNat,
        BitVec.getLsbD_zero] at hb
      cases ha : a.toBitVec.getLsbD k <;> cases hbb : b.toBitVec.getLsbD k <;> simp_all
  · rintro ⟨rfl, rfl⟩
    decide

/-- Lane-wise OR of two SIMD registers is `simdZero` iff both registers are `simdZero`. -/
theorem simdOr_eq_zero_iff {w : Nat} (a b : SimdVec w) :
    simdOr a b = simdZero ↔ a = simdZero ∧ b = simdZero := by
  simp only [funext_iff, simdOr, simdZero, uint8_or_eq_zero_iff]
  exact forall_and

/-- Computes the Section 6.2 `must23_80` mask (`main.tex:589–598`): lane `i` is `0x80` iff
`subSat (prev2 i) 0xDF ||| subSat (prev3 i) 0xEF` is nonzero, i.e., `prev2 i ≥ 0xE0` or
`prev3 i ≥ 0xF0`, and `0x00` otherwise. -/
def mustBe23 {w : Nat} (prev2 prev3 : SimdVec w) : SimdVec w :=
  fun i =>
    let is3rd := subSat (prev2 i) 0xDF
    let is4th := subSat (prev3 i) 0xEF
    if (is3rd ||| is4th) == 0 then 0x00 else 0x80

/-- Lane `i` of `mustBe23 prev2 prev3` is `0x80` iff `0xE0 ≤ prev2 i ∨ 0xF0 ≤ prev3 i`,
and `0x00` otherwise. -/
theorem mustBe23_apply {w : Nat} (prev2 prev3 : SimdVec w) (i : Fin w) :
    mustBe23 prev2 prev3 i =
      if decide (0xE0 ≤ prev2 i ∨ 0xF0 ≤ prev3 i) then 0x80 else 0x00 := by
  unfold mustBe23
  have hiff : (subSat (prev2 i) 0xDF ||| subSat (prev3 i) 0xEF) = 0 ↔
      ¬ (0xE0 ≤ prev2 i ∨ 0xF0 ≤ prev3 i) := by
    rw [uint8_or_eq_zero_iff, not_or, ← not_ne_iff, ← not_ne_iff,
      subSat_0xDF_ne_zero_iff, subSat_0xEF_ne_zero_iff]
  by_cases h : 0xE0 ≤ prev2 i ∨ 0xF0 ≤ prev3 i
  · have hne : (subSat (prev2 i) 0xDF ||| subSat (prev3 i) 0xEF) ≠ 0 := by
      intro hz; exact hiff.mp hz h
    simp [h, hne]
  · have hz : (subSat (prev2 i) 0xDF ||| subSat (prev3 i) 0xEF) = 0 := hiff.mpr h
    simp [h, hz]

/-- One full SIMD `lookup` step on register `cur` with preceding register `prev`
(Sections 6.1–6.2, `main.tex:553–598`): XORs `simdClassify` with `mustBe23`, so a lane is `0`
iff no 2-byte error fires and bit 7 matches the expected 3- and 4-byte continuation locations. -/
def lookupStep {w : Nat} (hw : 3 ≤ w) (prev cur : SimdVec w) : SimdVec w :=
  let prev2 := simdPrev 2 (by omega) prev cur
  let prev3 := simdPrev 3 hw prev cur
  simdXor (simdClassify (by omega) cur prev) (mustBe23 prev2 prev3)

/-- Lane-wise formula for `lookupStep`. -/
theorem lookupStep_apply {w : Nat} (hw : 3 ≤ w) (prev cur : SimdVec w) (i : Fin w) :
    lookupStep hw prev cur i =
      (classifyPair (simdPrev 1 (by omega) prev cur i) (cur i) ^^^
        mustBe23 (simdPrev 2 (by omega) prev cur) (simdPrev 3 hw prev cur) i) := by
  unfold lookupStep simdXor
  rw [simdClassify_apply]

/-- Exact lane-wise correctness of `lookupStep`: lane `i` vanishes iff `(prev1[i], cur[i])` has
no Table 8 error and is a pair of continuation bytes iff `prev2[i] ≥ 0xE0` or `prev3[i] ≥ 0xF0`.
-/
theorem lookupStep_apply_eq_zero_iff {w : Nat} (hw : 3 ≤ w) (prev cur : SimdVec w) (i : Fin w) :
    lookupStep hw prev cur i = 0 ↔
      ¬ IsTwoByteError (simdPrev 1 (by omega) prev cur i) (cur i) ∧
        (IsTwoContinuations (simdPrev 1 (by omega) prev cur i) (cur i) ↔
          0xE0 ≤ simdPrev 2 (by omega) prev cur i ∨ 0xF0 ≤ simdPrev 3 hw prev cur i) := by
  rw [lookupStep_apply, mustBe23_apply, classifyPair_xor_bit7_eq_zero_iff]
  simp only [decide_eq_true_eq]

/-- Threshold vector for the Section 6.3 incomplete-stream check (`main.tex:604`):
`0xBF` at lane `w - 1`, `0xDF` at lane `w - 2`, `0xEF` at lane `w - 3`, and `0xFF` elsewhere. -/
def incompleteThreshold (w : Nat) : SimdVec w :=
  fun i =>
    if i.val = w - 1 then 0xBF
    else if i.val = w - 2 then 0xDF
    else if i.val = w - 3 then 0xEF
    else 0xFF

/-- Section 6.3 incomplete-stream check (`main.tex:604`) via unsigned saturated subtraction
against `incompleteThreshold`. -/
def incompleteCheck {w : Nat} (last : SimdVec w) : SimdVec w :=
  simdSubSat last (incompleteThreshold w)

/-- `incompleteCheck last = simdZero` iff the last three bytes of `last` satisfy the exact
Section 6.3 bounds: `last[w-1] < 0xC0`, `last[w-2] < 0xE0`, and `last[w-3] < 0xF0`
(`main.tex:604`). -/
theorem incompleteCheck_eq_zero_iff {w : Nat} (hw : 3 ≤ w) (last : SimdVec w) :
    incompleteCheck last = simdZero ↔
      last ⟨w - 1, by omega⟩ < 0xC0 ∧
      last ⟨w - 2, by omega⟩ < 0xE0 ∧
      last ⟨w - 3, by omega⟩ < 0xF0 := by
  simp only [funext_iff, incompleteCheck, simdSubSat, simdZero, subSat_eq_zero_iff,
    incompleteThreshold]
  constructor
  · intro h
    have h1 := h ⟨w - 1, by omega⟩
    have h2 := h ⟨w - 2, by omega⟩
    have h3 := h ⟨w - 3, by omega⟩
    have hne1 : w - 2 ≠ w - 1 := by omega
    have hne2 : w - 3 ≠ w - 1 := by omega
    have hne3 : w - 3 ≠ w - 2 := by omega
    simp only [↓reduceIte, hne1, hne2, hne3] at h1 h2 h3
    simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h1 h2 h3 ⊢
    omega
  · rintro ⟨h1, h2, h3⟩ i
    simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h1 h2 h3
    split_ifs with c1 c2 c3
    · have hi : i = ⟨w - 1, by omega⟩ := Fin.ext c1
      rw [hi]; simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]; omega
    · have hi : i = ⟨w - 2, by omega⟩ := Fin.ext c2
      rw [hi]; simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]; omega
    · have hi : i = ⟨w - 3, by omega⟩ := Fin.ext c3
      rw [hi]; simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]; omega
    · simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
      have hlt : (last i).toNat < 256 := (last i).toNat_lt
      omega

/-! ### Stream-Level Equivalence (`LookupStreamValid bs ↔ IsValidUTF8Bytes bs`) -/

/-- Zero-extended byte access on a byte list: returns `bs[k]` when `0 ≤ k < bs.length` and `0`
outside the stream (`main.tex:470, 572`). -/
def getByte (bs : List UInt8) (k : Int) : UInt8 :=
  if h : 0 ≤ k ∧ k.toNat < bs.length then
    bs[k.toNat]'(h.2)
  else
    0

/-- Out-of-bounds negative index yields `0`. -/
theorem getByte_of_neg {bs : List UInt8} {k : Int} (hk : k < 0) :
    getByte bs k = 0 := by
  unfold getByte
  split_ifs with h
  · omega
  · rfl

/-- In-bounds non-negative index returns `bs[n]`. -/
theorem getByte_of_nat {bs : List UInt8} {n : Nat} (hn : n < bs.length) :
    getByte bs (n : Int) = bs[n] := by
  unfold getByte
  have h : (0 : Int) ≤ n ∧ (n : Int).toNat < bs.length := ⟨by omega, by simpa using hn⟩
  rw [dite_eq_left h]
  rfl

/-- Out-of-bounds index at or past `bs.length` yields `0`. -/
theorem getByte_of_ge {bs : List UInt8} {k : Int} (hk : (bs.length : Int) ≤ k) :
    getByte bs k = 0 := by
  unfold getByte
  split_ifs with h
  · omega
  · rfl

private theorem getByte_append_left {bs₁ bs₂ : List UInt8} {k : Int}
    (hk : k < (bs₁.length : Int)) :
    getByte (bs₁ ++ bs₂) k = getByte bs₁ k := by
  by_cases hneg : k < 0
  · rw [getByte_of_neg hneg, getByte_of_neg hneg]
  · have hn : k.toNat < bs₁.length := by omega
    have h1 : (0 : Int) ≤ k ∧ k.toNat < (bs₁ ++ bs₂).length := by
      simp only [List.length_append]; omega
    have h2 : (0 : Int) ≤ k ∧ k.toNat < bs₁.length := ⟨by omega, hn⟩
    unfold getByte
    rw [dite_eq_left h1, dite_eq_left h2]
    exact List.getElem_append_left hn

private theorem getByte_append_right {bs₁ bs₂ : List UInt8} {k : Int}
    (hk : (bs₁.length : Int) ≤ k) :
    getByte (bs₁ ++ bs₂) k = getByte bs₂ (k - bs₁.length) := by
  by_cases hge : ((bs₁ ++ bs₂).length : Int) ≤ k
  · have hge2 : (bs₂.length : Int) ≤ k - bs₁.length := by
      simp only [List.length_append] at hge; omega
    rw [getByte_of_ge hge, getByte_of_ge hge2]
  · have h1 : (0 : Int) ≤ k ∧ k.toNat < (bs₁ ++ bs₂).length := by omega
    have h2 : (0 : Int) ≤ k - bs₁.length ∧ (k - bs₁.length).toNat < bs₂.length := by
      simp only [List.length_append] at hge; omega
    unfold getByte
    rw [dite_eq_left h1, dite_eq_left h2]
    have hge_nat : bs₁.length ≤ k.toNat := by omega
    rw [List.getElem_append_right hge_nat]
    congr 1
    omega

/-- Stream-level specification of the Section 6.1–6.3 `lookup` algorithm:
every position `i < bs.length` has no 2-byte error and has two consecutive continuations iff
`bs[i-2] ≥ 0xE0` or `bs[i-3] ≥ 0xF0`, and the stream ends without an incomplete sequence. -/
def LookupStreamValid (bs : List UInt8) : Prop :=
  (∀ i < bs.length,
    ¬ IsTwoByteError (getByte bs ((i : Int) - 1)) (getByte bs (i : Int)) ∧
    (IsTwoContinuations (getByte bs ((i : Int) - 1)) (getByte bs (i : Int)) ↔
      0xE0 ≤ getByte bs ((i : Int) - 2) ∨ 0xF0 ≤ getByte bs ((i : Int) - 3))) ∧
  (getByte bs ((bs.length : Int) - 1) < 0xC0 ∧
   getByte bs ((bs.length : Int) - 2) < 0xE0 ∧
   getByte bs ((bs.length : Int) - 3) < 0xF0)

/-- Characterization of `LookupStreamValid` in terms of per-index pair and boundary bounds. -/
theorem lookupStreamValid_iff (bs : List UInt8) :
    LookupStreamValid bs ↔
      (∀ i < bs.length,
        ¬ IsTwoByteError (getByte bs ((i : Int) - 1)) (getByte bs (i : Int)) ∧
        (IsTwoContinuations (getByte bs ((i : Int) - 1)) (getByte bs (i : Int)) ↔
          0xE0 ≤ getByte bs ((i : Int) - 2) ∨ 0xF0 ≤ getByte bs ((i : Int) - 3))) ∧
      (getByte bs ((bs.length : Int) - 1) < 0xC0 ∧
       getByte bs ((bs.length : Int) - 2) < 0xE0 ∧
       getByte bs ((bs.length : Int) - 3) < 0xF0) := by
  rfl

private theorem lookupStreamValid_nil : LookupStreamValid [] := by
  unfold LookupStreamValid
  refine ⟨fun i hi => by simp at hi, ?_⟩
  simp only [List.length_nil]
  rw [getByte_of_neg (by omega), getByte_of_neg (by omega), getByte_of_neg (by omega)]
  decide

private theorem lookupStreamValid_first_not_cont {bs : List UInt8}
    (h : LookupStreamValid bs) (hne : 0 < bs.length) :
    isContinuationByte (getByte bs 0) = false := by
  have h0 := (h.1 0 hne).1
  rw [show ((0 : Nat) : Int) - 1 = -1 from rfl, getByte_of_neg (k := -1) (by omega)] at h0
  exact (not_isTwoByteError_of_ascii_iff (by decide) _).mp h0

private theorem lookupStreamValid_of_char {ch : List UInt8} (h : IsValidUTF8CharBytes ch) :
    LookupStreamValid ch := by
  have h0c : isContinuationByte 0 = false := by decide
  have h0e : ¬ ((0xE0 : UInt8) ≤ 0) := by decide
  have h0f : ¬ ((0xF0 : UInt8) ≤ 0) := by decide
  match ch with
  | [] => simp at h
  | [b₀] =>
    rw [isValidUTF8CharBytes_singleton_iff, isValid1Byte_iff] at h
    have hb₀_lt : b₀ < 0x80 := by
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h ⊢; omega
    unfold LookupStreamValid
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      rw [show ((0 : Nat) : Int) - 1 = -1 from rfl, show ((0 : Nat) : Int) - 2 = -2 from rfl,
        show ((0 : Nat) : Int) - 3 = -3 from rfl, getByte_of_neg (k := -1) (by omega),
        getByte_of_neg (k := -2) (by omega), getByte_of_neg (k := -3) (by omega),
        getByte_of_nat (n := 0) (by simp)]
      simp only [List.getElem_cons_zero]
      constructor
      · exact (not_isTwoByteError_of_ascii_iff (by decide) b₀).mpr
          (isContinuationByte_eq_false_iff.mpr (Or.inl hb₀_lt))
      · rw [isTwoContinuations_iff]; simp [h0c, h0e, h0f]
    · rw [show (([b₀] : List UInt8).length : Int) - 1 = ((0 : Nat) : Int) from rfl,
        getByte_of_nat (n := 0) (by simp)]
      simp only [List.getElem_cons_zero]
      simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₀_lt ⊢; omega
    · rw [show (([b₀] : List UInt8).length : Int) - 2 = -1 from rfl,
        getByte_of_neg (k := -1) (by omega)]
      decide
    · rw [show (([b₀] : List UInt8).length : Int) - 3 = -2 from rfl,
        getByte_of_neg (k := -2) (by omega)]
      decide
  | [b₀, b₁] =>
    rw [isValidUTF8CharBytes_pair_iff] at h
    have hspec := isValid2Byte_iff.mp h
    have hb₀_lo : 0xC2 ≤ b₀ := hspec.1.1
    have hb₀_hi : b₀ ≤ 0xDF := hspec.1.2
    have hb₁_hi : b₁ ≤ 0xBF := hspec.2.2
    have hb₀_nc : isContinuationByte b₀ = false := by
      rw [isContinuationByte_eq_false_iff]
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₀_lo ⊢
      omega
    unfold LookupStreamValid
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have hcases : i = 0 ∨ i = 1 := by omega
      rcases hcases with rfl | rfl
      · rw [show ((0 : Nat) : Int) - 1 = -1 from rfl, show ((0 : Nat) : Int) - 2 = -2 from rfl,
          show ((0 : Nat) : Int) - 3 = -3 from rfl, getByte_of_neg (k := -1) (by omega),
          getByte_of_neg (k := -2) (by omega), getByte_of_neg (k := -3) (by omega),
          getByte_of_nat (n := 0) (by simp)]
        simp only [List.getElem_cons_zero]
        constructor
        · exact (not_isTwoByteError_of_ascii_iff (by decide) b₀).mpr hb₀_nc
        · rw [isTwoContinuations_iff]; simp [h0c, h0e, h0f]
      · rw [show ((1 : Nat) : Int) - 1 = ((0 : Nat) : Int) from rfl,
          show ((1 : Nat) : Int) - 2 = -1 from rfl, show ((1 : Nat) : Int) - 3 = -2 from rfl,
          getByte_of_nat (n := 0) (by simp), getByte_of_nat (n := 1) (by simp),
          getByte_of_neg (k := -1) (by omega), getByte_of_neg (k := -2) (by omega)]
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        constructor
        · exact (not_isTwoByteError_of_lead2_iff hb₀_lo hb₀_hi b₁).mpr h
        · rw [isTwoContinuations_iff]; simp [hb₀_nc, h0e, h0f]
    · rw [show (([b₀, b₁] : List UInt8).length : Int) - 1 = ((1 : Nat) : Int) from rfl,
        getByte_of_nat (n := 1) (by simp)]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₁_hi ⊢
      omega
    · rw [show (([b₀, b₁] : List UInt8).length : Int) - 2 = ((0 : Nat) : Int) from rfl,
        getByte_of_nat (n := 0) (by simp)]
      simp only [List.getElem_cons_zero]
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₀_hi ⊢
      omega
    · rw [show (([b₀, b₁] : List UInt8).length : Int) - 3 = -1 from rfl,
        getByte_of_neg (k := -1) (by omega)]
      decide
  | [b₀, b₁, b₂] =>
    rw [isValidUTF8CharBytes_triple_iff] at h
    have hspec := isValid3Byte_iff.mp h
    have hb₀_lo : 0xE0 ≤ b₀ := by
      rcases hspec.1 with ⟨rfl, _⟩ | ⟨⟨h1, _⟩, _⟩ | ⟨rfl, _⟩ | ⟨⟨h1, _⟩, _⟩ <;>
      · simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at *; omega
    have hb₀_hi : b₀ ≤ 0xEF := by
      rcases hspec.1 with ⟨rfl, _⟩ | ⟨⟨_, h2⟩, _⟩ | ⟨rfl, _⟩ | ⟨⟨_, h2⟩, _⟩ <;>
      · simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at *; omega
    have hb₁_c : isContinuationByte b₁ = true := by
      rw [isContinuationByte_iff]
      rcases hspec.1 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;>
      · simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h2 ⊢; omega
    have hb₂_c : isContinuationByte b₂ = true := isContinuationByte_iff.mpr hspec.2
    have hb₀_nc : isContinuationByte b₀ = false := by
      rw [isContinuationByte_eq_false_iff]
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₀_lo ⊢
      omega
    unfold LookupStreamValid
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · rw [show ((0 : Nat) : Int) - 1 = -1 from rfl, show ((0 : Nat) : Int) - 2 = -2 from rfl,
          show ((0 : Nat) : Int) - 3 = -3 from rfl, getByte_of_neg (k := -1) (by omega),
          getByte_of_neg (k := -2) (by omega), getByte_of_neg (k := -3) (by omega),
          getByte_of_nat (n := 0) (by simp)]
        simp only [List.getElem_cons_zero]
        constructor
        · exact (not_isTwoByteError_of_ascii_iff (by decide) b₀).mpr hb₀_nc
        · rw [isTwoContinuations_iff]; simp [h0c, h0e, h0f]
      · rw [show ((1 : Nat) : Int) - 1 = ((0 : Nat) : Int) from rfl,
          show ((1 : Nat) : Int) - 2 = -1 from rfl, show ((1 : Nat) : Int) - 3 = -2 from rfl,
          getByte_of_nat (n := 0) (by simp), getByte_of_nat (n := 1) (by simp),
          getByte_of_neg (k := -1) (by omega), getByte_of_neg (k := -2) (by omega)]
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        constructor
        · exact (not_isTwoByteError_of_lead3_iff hb₀_lo hb₀_hi hb₂_c).mpr h
        · rw [isTwoContinuations_iff]; simp [hb₀_nc, h0e, h0f]
      · rw [show ((2 : Nat) : Int) - 1 = ((1 : Nat) : Int) from rfl,
          show ((2 : Nat) : Int) - 2 = ((0 : Nat) : Int) from rfl,
          show ((2 : Nat) : Int) - 3 = -1 from rfl,
          getByte_of_nat (n := 1) (by simp), getByte_of_nat (n := 2) (by simp),
          getByte_of_nat (n := 0) (by simp), getByte_of_neg (k := -1) (by omega)]
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        constructor
        · exact not_isTwoByteError_of_cont hb₁_c b₂
        · rw [isTwoContinuations_iff]
          exact ⟨fun _ => Or.inl hb₀_lo, fun _ => ⟨hb₁_c, hb₂_c⟩⟩
    · rw [show (([b₀, b₁, b₂] : List UInt8).length : Int) - 1 = ((2 : Nat) : Int) from rfl,
        getByte_of_nat (n := 2) (by simp)]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      have h2 := hspec.2.2
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h2 ⊢; omega
    · rw [show (([b₀, b₁, b₂] : List UInt8).length : Int) - 2 = ((1 : Nat) : Int) from rfl,
        getByte_of_nat (n := 1) (by simp)]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      have h1 := (isContinuationByte_iff.mp hb₁_c).2
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h1 ⊢; omega
    · rw [show (([b₀, b₁, b₂] : List UInt8).length : Int) - 3 = ((0 : Nat) : Int) from rfl,
        getByte_of_nat (n := 0) (by simp)]
      simp only [List.getElem_cons_zero]
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₀_hi ⊢
      omega
  | [b₀, b₁, b₂, b₃] =>
    rw [isValidUTF8CharBytes_quad_iff] at h
    have hspec := isValid4Byte_iff.mp h
    have hb₀_lo : 0xF0 ≤ b₀ := by
      rcases hspec.1 with ⟨rfl, _⟩ | ⟨⟨h1, _⟩, _⟩ | ⟨rfl, _⟩ <;>
      · simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at *; omega
    have hb₀_hi : b₀ ≤ 0xF4 := by
      rcases hspec.1 with ⟨rfl, _⟩ | ⟨⟨_, h2⟩, _⟩ | ⟨rfl, _⟩ <;>
      · simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at *; omega
    have hb₀_e0 : 0xE0 ≤ b₀ := by
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hb₀_lo ⊢; omega
    have hb₁_c : isContinuationByte b₁ = true := by
      rw [isContinuationByte_iff]
      rcases hspec.1 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;>
      · simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h2 ⊢; omega
    have hb₂_c : isContinuationByte b₂ = true := isContinuationByte_iff.mpr hspec.2.1
    have hb₃_c : isContinuationByte b₃ = true := isContinuationByte_iff.mpr hspec.2.2
    have hb₀_nc : isContinuationByte b₀ = false := by
      rw [isContinuationByte_eq_false_iff]
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₀_lo ⊢
      omega
    unfold LookupStreamValid
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [show ((0 : Nat) : Int) - 1 = -1 from rfl, show ((0 : Nat) : Int) - 2 = -2 from rfl,
          show ((0 : Nat) : Int) - 3 = -3 from rfl, getByte_of_neg (k := -1) (by omega),
          getByte_of_neg (k := -2) (by omega), getByte_of_neg (k := -3) (by omega),
          getByte_of_nat (n := 0) (by simp)]
        simp only [List.getElem_cons_zero]
        constructor
        · exact (not_isTwoByteError_of_ascii_iff (by decide) b₀).mpr hb₀_nc
        · rw [isTwoContinuations_iff]; simp [h0c, h0e, h0f]
      · rw [show ((1 : Nat) : Int) - 1 = ((0 : Nat) : Int) from rfl,
          show ((1 : Nat) : Int) - 2 = -1 from rfl, show ((1 : Nat) : Int) - 3 = -2 from rfl,
          getByte_of_nat (n := 0) (by simp), getByte_of_nat (n := 1) (by simp),
          getByte_of_neg (k := -1) (by omega), getByte_of_neg (k := -2) (by omega)]
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        constructor
        · exact (not_isTwoByteError_of_lead4_iff hb₀_lo hb₀_hi hb₂_c hb₃_c).mpr h
        · rw [isTwoContinuations_iff]; simp [hb₀_nc, h0e, h0f]
      · rw [show ((2 : Nat) : Int) - 1 = ((1 : Nat) : Int) from rfl,
          show ((2 : Nat) : Int) - 2 = ((0 : Nat) : Int) from rfl,
          show ((2 : Nat) : Int) - 3 = -1 from rfl,
          getByte_of_nat (n := 1) (by simp), getByte_of_nat (n := 2) (by simp),
          getByte_of_nat (n := 0) (by simp), getByte_of_neg (k := -1) (by omega)]
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        constructor
        · exact not_isTwoByteError_of_cont hb₁_c b₂
        · rw [isTwoContinuations_iff]
          exact ⟨fun _ => Or.inl hb₀_e0, fun _ => ⟨hb₁_c, hb₂_c⟩⟩
      · rw [show ((3 : Nat) : Int) - 1 = ((2 : Nat) : Int) from rfl,
          show ((3 : Nat) : Int) - 2 = ((1 : Nat) : Int) from rfl,
          show ((3 : Nat) : Int) - 3 = ((0 : Nat) : Int) from rfl,
          getByte_of_nat (n := 2) (by simp), getByte_of_nat (n := 3) (by simp),
          getByte_of_nat (n := 1) (by simp), getByte_of_nat (n := 0) (by simp)]
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        constructor
        · exact not_isTwoByteError_of_cont hb₂_c b₃
        · rw [isTwoContinuations_iff]
          exact ⟨fun _ => Or.inr hb₀_lo, fun _ => ⟨hb₂_c, hb₃_c⟩⟩
    · rw [show (([b₀, b₁, b₂, b₃] : List UInt8).length : Int) - 1 = ((3 : Nat) : Int) from rfl,
        getByte_of_nat (n := 3) (by simp)]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      have h3 := hspec.2.2.2
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h3 ⊢; omega
    · rw [show (([b₀, b₁, b₂, b₃] : List UInt8).length : Int) - 2 = ((2 : Nat) : Int) from rfl,
        getByte_of_nat (n := 2) (by simp)]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      have h2 := hspec.2.1.2
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h2 ⊢; omega
    · rw [show (([b₀, b₁, b₂, b₃] : List UInt8).length : Int) - 3 = ((1 : Nat) : Int) from rfl,
        getByte_of_nat (n := 1) (by simp)]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      have h1 := (isContinuationByte_iff.mp hb₁_c).2
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h1 ⊢; omega
  | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at h

private theorem lookupStreamValid_append {bs₁ bs₂ : List UInt8}
    (h₁ : LookupStreamValid bs₁) (h₂ : LookupStreamValid bs₂) :
    LookupStreamValid (bs₁ ++ bs₂) := by
  have hb₁1 : getByte bs₁ ((bs₁.length : Int) - 1) < 0xC0 := h₁.2.1
  have hb₁2 : getByte bs₁ ((bs₁.length : Int) - 2) < 0xE0 := h₁.2.2.1
  have hb₁3 : getByte bs₁ ((bs₁.length : Int) - 3) < 0xF0 := h₁.2.2.2
  unfold LookupStreamValid
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases hlt : i < bs₁.length
    · rw [getByte_append_left (by omega), getByte_append_left (by omega),
        getByte_append_left (by omega), getByte_append_left (by omega)]
      exact h₁.1 i hlt
    · have hj_lt : i - bs₁.length < bs₂.length := by
        simp only [List.length_append] at hi; omega
      generalize hjdef : i - bs₁.length = j at hj_lt
      have hij : (i : Int) = (bs₁.length : Int) + j := by omega
      have hcur : getByte (bs₁ ++ bs₂) (i : Int) = getByte bs₂ (j : Int) := by
        rw [getByte_append_right (by omega)]; congr 1; omega
      by_cases hj0 : j = 0
      · subst hj0
        have hp1 : getByte (bs₁ ++ bs₂) ((i : Int) - 1) =
            getByte bs₁ ((bs₁.length : Int) - 1) := by
          rw [getByte_append_left (by omega)]; congr 1; omega
        have hp2 : getByte (bs₁ ++ bs₂) ((i : Int) - 2) =
            getByte bs₁ ((bs₁.length : Int) - 2) := by
          rw [getByte_append_left (by omega)]; congr 1; omega
        have hp3 : getByte (bs₁ ++ bs₂) ((i : Int) - 3) =
            getByte bs₁ ((bs₁.length : Int) - 3) := by
          rw [getByte_append_left (by omega)]; congr 1; omega
        rw [hcur, hp1, hp2, hp3]
        have hnc : isContinuationByte (getByte bs₂ 0) = false :=
          lookupStreamValid_first_not_cont h₂ (by omega)
        constructor
        · by_cases hasc : getByte bs₁ ((bs₁.length : Int) - 1) < 0x80
          · exact (not_isTwoByteError_of_ascii_iff hasc _).mpr hnc
          · have hcont : isContinuationByte (getByte bs₁ ((bs₁.length : Int) - 1)) = true := by
              rw [isContinuationByte_iff]
              simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat]
                at hb₁1 hasc ⊢
              omega
            exact not_isTwoByteError_of_cont hcont _
        · rw [isTwoContinuations_iff]
          have hne2 : ¬ (0xE0 ≤ getByte bs₁ ((bs₁.length : Int) - 2)) := by
            simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₁2 ⊢
            omega
          have hne3 : ¬ (0xF0 ≤ getByte bs₁ ((bs₁.length : Int) - 3)) := by
            simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₁3 ⊢
            omega
          simp [hnc, hne2, hne3]
      · by_cases hj1 : j = 1
        · subst hj1
          have hstep := h₂.1 1 (by omega)
          have hp1 : getByte (bs₁ ++ bs₂) ((i : Int) - 1) = getByte bs₂ ((1 : Int) - 1) := by
            rw [getByte_append_right (by omega)]; congr 1; omega
          have hp2 : getByte (bs₁ ++ bs₂) ((i : Int) - 2) =
              getByte bs₁ ((bs₁.length : Int) - 1) := by
            rw [getByte_append_left (by omega)]; congr 1; omega
          have hp3 : getByte (bs₁ ++ bs₂) ((i : Int) - 3) =
              getByte bs₁ ((bs₁.length : Int) - 2) := by
            rw [getByte_append_left (by omega)]; congr 1; omega
          rw [hcur, hp1, hp2, hp3]
          refine ⟨hstep.1, ?_⟩
          have hne2 : ¬ (0xE0 ≤ getByte bs₁ ((bs₁.length : Int) - 1)) := by
            simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₁1 ⊢
            omega
          have hne3 : ¬ (0xF0 ≤ getByte bs₁ ((bs₁.length : Int) - 2)) := by
            simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₁2 ⊢
            omega
          have hstep2 := hstep.2
          rw [getByte_of_neg (k := ((1 : Nat) : Int) - 2) (by omega),
            getByte_of_neg (k := ((1 : Nat) : Int) - 3) (by omega)] at hstep2
          have h0e : ¬ ((0xE0 : UInt8) ≤ 0) := by decide
          have h0f : ¬ ((0xF0 : UInt8) ≤ 0) := by decide
          simpa [hne2, hne3, h0e, h0f] using hstep2
        · by_cases hj2 : j = 2
          · subst hj2
            have hstep := h₂.1 2 (by omega)
            have hp1 : getByte (bs₁ ++ bs₂) ((i : Int) - 1) = getByte bs₂ ((2 : Int) - 1) := by
              rw [getByte_append_right (by omega)]; congr 1; omega
            have hp2 : getByte (bs₁ ++ bs₂) ((i : Int) - 2) = getByte bs₂ ((2 : Int) - 2) := by
              rw [getByte_append_right (by omega)]; congr 1; omega
            have hp3 : getByte (bs₁ ++ bs₂) ((i : Int) - 3) =
                getByte bs₁ ((bs₁.length : Int) - 1) := by
              rw [getByte_append_left (by omega)]; congr 1; omega
            rw [hcur, hp1, hp2, hp3]
            refine ⟨hstep.1, ?_⟩
            have hne3 : ¬ (0xF0 ≤ getByte bs₁ ((bs₁.length : Int) - 1)) := by
              simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₁1 ⊢
              omega
            have hstep2 := hstep.2
            rw [getByte_of_neg (k := ((2 : Nat) : Int) - 3) (by omega)] at hstep2
            have h0f : ¬ ((0xF0 : UInt8) ≤ 0) := by decide
            simpa [hne3, h0f] using hstep2
          · have hp1 : getByte (bs₁ ++ bs₂) ((i : Int) - 1) = getByte bs₂ ((j : Int) - 1) := by
              rw [getByte_append_right (by omega)]; congr 1; omega
            have hp2 : getByte (bs₁ ++ bs₂) ((i : Int) - 2) = getByte bs₂ ((j : Int) - 2) := by
              rw [getByte_append_right (by omega)]; congr 1; omega
            have hp3 : getByte (bs₁ ++ bs₂) ((i : Int) - 3) = getByte bs₂ ((j : Int) - 3) := by
              rw [getByte_append_right (by omega)]; congr 1; omega
            rw [hcur, hp1, hp2, hp3]
            exact h₂.1 j hj_lt
  · by_cases hlen : bs₂.length = 0
    · rw [getByte_append_left (by simp [hlen]; omega)]
      have heq : (((bs₁ ++ bs₂).length : Int) - 1) = (bs₁.length : Int) - 1 := by simp [hlen]
      rw [heq]; exact hb₁1
    · rw [getByte_append_right (by simp; omega)]
      have heq : (((bs₁ ++ bs₂).length : Int) - 1 - bs₁.length) = (bs₂.length : Int) - 1 := by
        simp; omega
      rw [heq]; exact h₂.2.1
  · by_cases hlen : bs₂.length < 2
    · rw [getByte_append_left (by simp; omega)]
      have hcases : bs₂.length = 0 ∨ bs₂.length = 1 := by omega
      rcases hcases with h0 | h1
      · have heq : (((bs₁ ++ bs₂).length : Int) - 2) = (bs₁.length : Int) - 2 := by simp [h0]
        rw [heq]; exact hb₁2
      · have heq : (((bs₁ ++ bs₂).length : Int) - 2) = (bs₁.length : Int) - 1 := by
          simp [h1]; omega
        rw [heq]
        simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₁1 ⊢; omega
    · rw [getByte_append_right (by simp; omega)]
      have heq : (((bs₁ ++ bs₂).length : Int) - 2 - bs₁.length) = (bs₂.length : Int) - 2 := by
        simp; omega
      rw [heq]; exact h₂.2.2.1
  · by_cases hlen : bs₂.length < 3
    · rw [getByte_append_left (by simp; omega)]
      have hcases : bs₂.length = 0 ∨ bs₂.length = 1 ∨ bs₂.length = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have heq : (((bs₁ ++ bs₂).length : Int) - 3) = (bs₁.length : Int) - 3 := by simp [h0]
        rw [heq]; exact hb₁3
      · have heq : (((bs₁ ++ bs₂).length : Int) - 3) = (bs₁.length : Int) - 2 := by
          simp [h1]; omega
        rw [heq]
        simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₁2 ⊢; omega
      · have heq : (((bs₁ ++ bs₂).length : Int) - 3) = (bs₁.length : Int) - 1 := by
          simp [h2]; omega
        rw [heq]
        simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₁1 ⊢; omega
    · rw [getByte_append_right (by simp; omega)]
      have heq : (((bs₁ ++ bs₂).length : Int) - 3 - bs₁.length) = (bs₂.length : Int) - 3 := by
        simp; omega
      rw [heq]; exact h₂.2.2.2

private theorem lookupStreamValid_of_isValidUTF8Bytes {bs : List UInt8}
    (h : IsValidUTF8Bytes bs) : LookupStreamValid bs := by
  rw [isValidUTF8Bytes_iff_exists_chars] at h
  rcases h with ⟨cs, rfl⟩
  induction cs with
  | nil => exact lookupStreamValid_nil
  | cons c rest ih =>
    simp only [List.flatMap_cons]
    have hch : IsValidUTF8CharBytes (String.utf8EncodeChar c) :=
      isValidUTF8CharBytes_iff_exists_char.mpr ⟨c, rfl⟩
    exact lookupStreamValid_append (lookupStreamValid_of_char hch) ih

private theorem lookupStreamValid_drop_valid {bs : List UInt8} (h : LookupStreamValid bs) :
    ∀ n k, bs.length - k = n → k ≤ bs.length →
      getByte bs ((k : Int) - 1) < 0xC0 →
      getByte bs ((k : Int) - 2) < 0xE0 →
      getByte bs ((k : Int) - 3) < 0xF0 →
      IsValidUTF8Bytes (bs.drop k) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hnk hkle hb1 hb2 hb3
    by_cases hkeq : k = bs.length
    · subst hkeq
      rw [List.drop_length]
      exact isValidUTF8Bytes_nil
    · have hklt : k < bs.length := by omega
      set b₀ := bs[k]'hklt
      have hgb₀ : getByte bs (k : Int) = b₀ := getByte_of_nat hklt
      have hstep0 := h.1 k hklt
      rw [hgb₀] at hstep0
      have hb₀_nc : isContinuationByte b₀ = false := by
        by_cases hasc : getByte bs ((k : Int) - 1) < 0x80
        · exact (not_isTwoByteError_of_ascii_iff hasc b₀).mp hstep0.1
        · have hp1c : isContinuationByte (getByte bs ((k : Int) - 1)) = true := by
            rw [isContinuationByte_iff]
            simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat]
              at hb1 hasc ⊢
            omega
          have hno23 : ¬ (0xE0 ≤ getByte bs ((k : Int) - 2) ∨
              0xF0 ≤ getByte bs ((k : Int) - 3)) := by
            simp only [not_or, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat]
              at hb2 hb3 ⊢
            omega
          have hnot2c : ¬ IsTwoContinuations (getByte bs ((k : Int) - 1)) b₀ :=
            fun h2c => hno23 (hstep0.2.mp h2c)
          rw [isTwoContinuations_iff] at hnot2c
          cases hc : isContinuationByte b₀
          · rfl
          · exact absurd ⟨hp1c, hc⟩ hnot2c
      have hb₀_cases : b₀ < 0x80 ∨ (0xC0 ≤ b₀ ∧ b₀ ≤ 0xC1) ∨ (0xC2 ≤ b₀ ∧ b₀ ≤ 0xDF) ∨
          (0xE0 ≤ b₀ ∧ b₀ ≤ 0xEF) ∨ (0xF0 ≤ b₀ ∧ b₀ ≤ 0xF4) ∨ 0xF5 ≤ b₀ := by
        have hnc' := isContinuationByte_eq_false_iff.mp hb₀_nc
        simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hnc' ⊢
        omega
      rcases hb₀_cases with hasc | hbad | h2 | h3 | h4 | hbad5
      · have hdrop : bs.drop k = [b₀] ++ bs.drop (k + 1) := by
          rw [List.drop_eq_getElem_cons hklt]; rfl
        have hch : IsValidUTF8CharBytes [b₀] := by
          rw [isValidUTF8CharBytes_singleton_iff, isValid1Byte_iff]
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hasc ⊢
          omega
        rcases isValidUTF8CharBytes_iff_exists_char.mp hch with ⟨c, hc⟩
        rw [hdrop, hc, isValidUTF8Bytes_utf8EncodeChar_append_iff]
        apply ih (bs.length - (k + 1)) (by omega) (k + 1) rfl (by omega)
        · have heq : (((k + 1 : Nat) : Int) - 1) = (k : Int) := by omega
          rw [heq, hgb₀]
          simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hasc ⊢; omega
        · have heq : (((k + 1 : Nat) : Int) - 2) = (k : Int) - 1 := by omega
          rw [heq]
          simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb1 ⊢; omega
        · have heq : (((k + 1 : Nat) : Int) - 3) = (k : Int) - 2 := by omega
          rw [heq]
          simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb2 ⊢; omega
      · exfalso
        by_cases hlast : k + 1 = bs.length
        · have hge := h.2.1
          have heq : (bs.length : Int) - 1 = (k : Int) := by omega
          rw [heq, hgb₀] at hge
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hbad hge
          omega
        · have hstep1 := (h.1 (k + 1) (by omega)).1
          have heq : (((k + 1 : Nat) : Int) - 1) = (k : Int) := by omega
          rw [heq, hgb₀] at hstep1
          exact hstep1 (isTwoByteError_of_invalid_lead (Or.inl hbad) _)
      · have hk1 : k + 1 < bs.length := by
          by_contra hge
          have hlast : (bs.length : Int) - 1 = (k : Int) := by omega
          have hend := h.2.1
          rw [hlast, hgb₀] at hend
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h2 hend
          omega
        set b₁ := bs[k + 1]'hk1
        have hgb₁ : getByte bs ((k + 1 : Nat) : Int) = b₁ := getByte_of_nat hk1
        have hstep1 := (h.1 (k + 1) hk1).1
        have heq1 : (((k + 1 : Nat) : Int) - 1) = (k : Int) := by omega
        rw [heq1, hgb₀, hgb₁] at hstep1
        have hv2 : IsValid2Byte b₀ b₁ := (not_isTwoByteError_of_lead2_iff h2.1 h2.2 b₁).mp hstep1
        have hch : IsValidUTF8CharBytes [b₀, b₁] := isValidUTF8CharBytes_pair_iff.mpr hv2
        rcases isValidUTF8CharBytes_iff_exists_char.mp hch with ⟨c, hc⟩
        have hdrop : bs.drop k = [b₀, b₁] ++ bs.drop (k + 2) := by
          rw [List.drop_eq_getElem_cons hklt, List.drop_eq_getElem_cons hk1]; rfl
        rw [hdrop, hc, isValidUTF8Bytes_utf8EncodeChar_append_iff]
        have hb₁_hi := (isValid2Byte_iff.mp hv2).2.2
        apply ih (bs.length - (k + 2)) (by omega) (k + 2) rfl (by omega)
        · have heq : (((k + 2 : Nat) : Int) - 1) = ((k + 1 : Nat) : Int) := by omega
          rw [heq, hgb₁]
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₁_hi ⊢
          omega
        · have heq : (((k + 2 : Nat) : Int) - 2) = (k : Int) := by omega
          rw [heq, hgb₀]
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h2 ⊢
          omega
        · have heq : (((k + 2 : Nat) : Int) - 3) = (k : Int) - 1 := by omega
          rw [heq]
          simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb1 ⊢; omega
      · have hk1 : k + 1 < bs.length := by
          by_contra hge
          have hlast : (bs.length : Int) - 1 = (k : Int) := by omega
          have hend := h.2.1
          rw [hlast, hgb₀] at hend
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h3 hend
          omega
        have hk2 : k + 2 < bs.length := by
          by_contra hge
          have hlast : (bs.length : Int) - 2 = (k : Int) := by omega
          have hend := h.2.2.1
          rw [hlast, hgb₀] at hend
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h3 hend
          omega
        set b₁ := bs[k + 1]'hk1
        set b₂ := bs[k + 2]'hk2
        have hgb₁ : getByte bs ((k + 1 : Nat) : Int) = b₁ := getByte_of_nat hk1
        have hgb₂ : getByte bs ((k + 2 : Nat) : Int) = b₂ := getByte_of_nat hk2
        have hstep1 := (h.1 (k + 1) hk1).1
        have heq1 : (((k + 1 : Nat) : Int) - 1) = (k : Int) := by omega
        rw [heq1, hgb₀, hgb₁] at hstep1
        have hstep2 := (h.1 (k + 2) hk2).2
        have heq21 : (((k + 2 : Nat) : Int) - 1) = ((k + 1 : Nat) : Int) := by omega
        have heq22 : (((k + 2 : Nat) : Int) - 2) = (k : Int) := by omega
        rw [heq21, heq22, hgb₁, hgb₂, hgb₀] at hstep2
        have ⟨hb₁_c, hb₂_c⟩ := (isTwoContinuations_iff b₁ b₂).mp (hstep2.mpr (Or.inl h3.1))
        have hv3 : IsValid3Byte b₀ b₁ b₂ :=
          (not_isTwoByteError_of_lead3_iff h3.1 h3.2 hb₂_c).mp hstep1
        have hch : IsValidUTF8CharBytes [b₀, b₁, b₂] := isValidUTF8CharBytes_triple_iff.mpr hv3
        rcases isValidUTF8CharBytes_iff_exists_char.mp hch with ⟨c, hc⟩
        have hdrop : bs.drop k = [b₀, b₁, b₂] ++ bs.drop (k + 3) := by
          rw [List.drop_eq_getElem_cons hklt, List.drop_eq_getElem_cons hk1,
            List.drop_eq_getElem_cons hk2]
          rfl
        rw [hdrop, hc, isValidUTF8Bytes_utf8EncodeChar_append_iff]
        have hb₁_hi := (isContinuationByte_iff.mp hb₁_c).2
        have hb₂_hi := (isContinuationByte_iff.mp hb₂_c).2
        apply ih (bs.length - (k + 3)) (by omega) (k + 3) rfl (by omega)
        · have heq : (((k + 3 : Nat) : Int) - 1) = ((k + 2 : Nat) : Int) := by omega
          rw [heq, hgb₂]
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₂_hi ⊢
          omega
        · have heq : (((k + 3 : Nat) : Int) - 2) = ((k + 1 : Nat) : Int) := by omega
          rw [heq, hgb₁]
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₁_hi ⊢
          omega
        · have heq : (((k + 3 : Nat) : Int) - 3) = (k : Int) := by omega
          rw [heq, hgb₀]
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h3 ⊢
          omega
      · have hb₀_e0 : 0xE0 ≤ b₀ := by
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h4 ⊢; omega
        have hk1 : k + 1 < bs.length := by
          by_contra hge
          have hlast : (bs.length : Int) - 1 = (k : Int) := by omega
          have hend := h.2.1
          rw [hlast, hgb₀] at hend
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h4 hend
          omega
        have hk2 : k + 2 < bs.length := by
          by_contra hge
          have hlast : (bs.length : Int) - 2 = (k : Int) := by omega
          have hend := h.2.2.1
          rw [hlast, hgb₀] at hend
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h4 hend
          omega
        have hk3 : k + 3 < bs.length := by
          by_contra hge
          have hlast : (bs.length : Int) - 3 = (k : Int) := by omega
          have hend := h.2.2.2
          rw [hlast, hgb₀] at hend
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h4 hend
          omega
        set b₁ := bs[k + 1]'hk1
        set b₂ := bs[k + 2]'hk2
        set b₃ := bs[k + 3]'hk3
        have hgb₁ : getByte bs ((k + 1 : Nat) : Int) = b₁ := getByte_of_nat hk1
        have hgb₂ : getByte bs ((k + 2 : Nat) : Int) = b₂ := getByte_of_nat hk2
        have hgb₃ : getByte bs ((k + 3 : Nat) : Int) = b₃ := getByte_of_nat hk3
        have hstep1 := (h.1 (k + 1) hk1).1
        have heq1 : (((k + 1 : Nat) : Int) - 1) = (k : Int) := by omega
        rw [heq1, hgb₀, hgb₁] at hstep1
        have hstep2 := (h.1 (k + 2) hk2).2
        have heq21 : (((k + 2 : Nat) : Int) - 1) = ((k + 1 : Nat) : Int) := by omega
        have heq22 : (((k + 2 : Nat) : Int) - 2) = (k : Int) := by omega
        rw [heq21, heq22, hgb₁, hgb₂, hgb₀] at hstep2
        have ⟨hb₁_c, hb₂_c⟩ := (isTwoContinuations_iff b₁ b₂).mp (hstep2.mpr (Or.inl hb₀_e0))
        have hstep3 := (h.1 (k + 3) hk3).2
        have heq31 : (((k + 3 : Nat) : Int) - 1) = ((k + 2 : Nat) : Int) := by omega
        have heq33 : (((k + 3 : Nat) : Int) - 3) = (k : Int) := by omega
        rw [heq31, heq33, hgb₂, hgb₃, hgb₀] at hstep3
        have ⟨_, hb₃_c⟩ := (isTwoContinuations_iff b₂ b₃).mp (hstep3.mpr (Or.inr h4.1))
        have hv4 : IsValid4Byte b₀ b₁ b₂ b₃ :=
          (not_isTwoByteError_of_lead4_iff h4.1 h4.2 hb₂_c hb₃_c).mp hstep1
        have hch : IsValidUTF8CharBytes [b₀, b₁, b₂, b₃] := isValidUTF8CharBytes_quad_iff.mpr hv4
        rcases isValidUTF8CharBytes_iff_exists_char.mp hch with ⟨c, hc⟩
        have hdrop : bs.drop k = [b₀, b₁, b₂, b₃] ++ bs.drop (k + 4) := by
          rw [List.drop_eq_getElem_cons hklt, List.drop_eq_getElem_cons hk1,
            List.drop_eq_getElem_cons hk2, List.drop_eq_getElem_cons hk3]
          rfl
        rw [hdrop, hc, isValidUTF8Bytes_utf8EncodeChar_append_iff]
        have hb₁_hi := (isContinuationByte_iff.mp hb₁_c).2
        have hb₂_hi := (isContinuationByte_iff.mp hb₂_c).2
        have hb₃_hi := (isContinuationByte_iff.mp hb₃_c).2
        apply ih (bs.length - (k + 4)) (by omega) (k + 4) rfl (by omega)
        · have heq : (((k + 4 : Nat) : Int) - 1) = ((k + 3 : Nat) : Int) := by omega
          rw [heq, hgb₃]
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₃_hi ⊢
          omega
        · have heq : (((k + 4 : Nat) : Int) - 2) = ((k + 2 : Nat) : Int) := by omega
          rw [heq, hgb₂]
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₂_hi ⊢
          omega
        · have heq : (((k + 4 : Nat) : Int) - 3) = ((k + 1 : Nat) : Int) := by omega
          rw [heq, hgb₁]
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hb₁_hi ⊢
          omega
      · exfalso
        by_cases hlast : k + 1 = bs.length
        · have hge := h.2.1
          have heq : (bs.length : Int) - 1 = (k : Int) := by omega
          rw [heq, hgb₀] at hge
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hbad5 hge
          omega
        · have hstep1 := (h.1 (k + 1) (by omega)).1
          have heq : (((k + 1 : Nat) : Int) - 1) = (k : Int) := by omega
          rw [heq, hgb₀] at hstep1
          exact hstep1 (isTwoByteError_of_invalid_lead (Or.inr hbad5) _)

/-- Stream-level equivalence of the Section 6.1–6.3 `lookup` conditions and canonical UTF-8
validity (`IsValidUTF8Bytes`). -/
theorem lookupStreamValid_iff_isValidUTF8Bytes (bs : List UInt8) :
    LookupStreamValid bs ↔ IsValidUTF8Bytes bs := by
  constructor
  · intro h
    simpa using lookupStreamValid_drop_valid h bs.length 0 (by omega) (by omega)
      (by rw [getByte_of_neg (by omega)]; decide)
      (by rw [getByte_of_neg (by omega)]; decide)
      (by rw [getByte_of_neg (by omega)]; decide)
  · exact lookupStreamValid_of_isValidUTF8Bytes

/-- Exact verification of the Table 9 continuation mask (`main.tex:584–590`), zero error
output of `lookupStep`, and zero `incompleteCheck` on the 11-byte null-terminated string from
Table 9 (`tab:illustraiton`). -/
theorem table9_lookupStep_zero :
    let input : List UInt8 := [0x39, 0xC3, 0xA7, 0xE9, 0x8F, 0xA1, 0xF0, 0x9F, 0x98, 0x80, 0x00]
    let cur : SimdVec 11 := fun i => getByte input (i.val : Int)
    let prev2 : SimdVec 11 := simdPrev 2 (by omega) simdZero cur
    let prev3 : SimdVec 11 := simdPrev 3 (by omega) simdZero cur
    (List.finRange 11).map (mustBe23 prev2 prev3) =
      [0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x00, 0x00, 0x80, 0x80, 0x00] ∧
    simdIsZero (lookupStep (w := 11) (by omega) simdZero cur) = true ∧
    simdIsZero (incompleteCheck (w := 11) cur) = true := by
  intro input cur prev2 prev3
  have hmust : (List.finRange 11).map (mustBe23 prev2 prev3) =
      [0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x00, 0x00, 0x80, 0x80, 0x00] := by decide
  have hinc : simdIsZero (incompleteCheck (w := 11) cur) = true := by decide
  have hcls : (List.finRange 11).map (fun i => simdClassify (w := 11) (by omega) cur simdZero i) =
      [0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x00, 0x00, 0x80, 0x80, 0x00] := by
    have ht9 := table9_illustration_exact.2.2.2
    simp only [simdClassify_apply]
    simpa [List.finRange, cur, prev2, prev3, input, simdPrev, simdZero, getByte] using ht9
  have hstep : simdIsZero (lookupStep (w := 11) (by omega) simdZero cur) = true := by
    rw [simdIsZero_eq_true_iff]
    funext i
    have h1 : simdClassify (w := 11) (by omega) cur simdZero i =
        ([0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x00, 0x00, 0x80, 0x80, 0x00] : List UInt8)[i.val] :=
      by
      have := congrArg (fun l => l[i.val]?) hcls
      simpa using this
    have h2 : mustBe23 prev2 prev3 i =
        ([0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x00, 0x00, 0x80, 0x80, 0x00] : List UInt8)[i.val] :=
      by
      have := congrArg (fun l => l[i.val]?) hmust
      simpa using this
    unfold lookupStep simdXor
    rw [h1, h2]
    simp [simdZero]
  exact ⟨hmust, hstep, hinc⟩

end Papers.arxiv_2010_03090

end
