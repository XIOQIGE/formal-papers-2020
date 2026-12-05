module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. C. Hillyard, Yunlu Liaozheng, Sai
   Vineeth K. R, "Huskysort", arXiv:2012.00866, https://arxiv.org/abs/2012.00866. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00866.Defs
public import Mathlib.Order.Fin.Basic

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Huskysort: Algorithm 4 (`stringToLong`) and Concrete Encoders

Formalization of Algorithm 4 (`stringToLong`, `main.tex:493-517`), the Java encoding constants
and methods (`asciiToLong`, `unicodeToLong`, `main.tex:624-658`), and the perfect-encoding
domain claims in §3.2 (`main.tex:385-388`) and §3.4 (`main.tex:420`) of *Huskysort*
(`arXiv:2012.00866`).

## Main definitions

* `Papers.arxiv_2012_00866.stringToUInt64`, `Papers.arxiv_2012_00866.stringToLong`:
  Bit-packing string encoder (Algorithm 4, `main.tex:493-517`).
* `Papers.arxiv_2012_00866.asciiToLong`, `Papers.arxiv_2012_00866.unicodeToLong`,
  `Papers.arxiv_2012_00866.fiveBitToLong`, `Papers.arxiv_2012_00866.sixBitToLong`:
  Concrete 7-bit ASCII, 16-bit Unicode (with `>>> 1`), 5-bit case-independent, and 6-bit
  case-dependent string encoders (`main.tex:386-387, 626-657`).
* `Papers.arxiv_2012_00866.asciiCharSeqCoder`,
  `Papers.arxiv_2012_00866.unicodeCharSeqCoder`,
  `Papers.arxiv_2012_00866.fiveBitCharSeqCoder`,
  `Papers.arxiv_2012_00866.sixBitCharSeqCoder`:
  Algorithm 3 `CharSeqCoder` instances.
* `Papers.arxiv_2012_00866.NanoDateTime128`, `Papers.arxiv_2012_00866.nanoDateTimeToLong`,
  `Papers.arxiv_2012_00866.nanoDateTimeCoder`: 128-year nanosecond timestamp coder
  (`main.tex:385`).

## Main results

* `Papers.arxiv_2012_00866.stringToLong_mono`,
  `Papers.arxiv_2012_00866.stringToLong_strictMono`:
  Weak monotonicity on all valid code-unit sequences and strict monotonicity (perfection) on
  length-bounded sequences when `bitWidth * maxLength ≤ 63`.
* `Papers.arxiv_2012_00866.asciiCharSeqCoder_isSound`,
  `Papers.arxiv_2012_00866.fiveBitCharSeqCoder_isSound`,
  `Papers.arxiv_2012_00866.sixBitCharSeqCoder_isSound`,
  `Papers.arxiv_2012_00866.unicodeCharSeqCoder_isSound`,
  `Papers.arxiv_2012_00866.nanoDateTimeCoder_isSound`: Soundness of every concrete coder.
* `Papers.arxiv_2012_00866.unicodeToLong_mono`,
  `Papers.arxiv_2012_00866.unicodeToLong_precision_fourth_char`,
  `Papers.arxiv_2012_00866.unicodeToLong_collision_fourth_char_lsb`,
  `Papers.arxiv_2012_00866.unicodeToLong_without_shift_inverts`: Exact formalization of the
  `3 15/16`-character Unicode precision (`main.tex:420`) and why the `>>> 1` shift in
  `main.tex:627` is required for signed Java `long` monotonicity.
* `Papers.arxiv_2012_00866.asciiToLong_length_sharp`,
  `Papers.arxiv_2012_00866.stringToLong_nul_collision`: Sharpness and non-NUL witnesses.
-/

public section

namespace Papers.arxiv_2012_00866

/-! ### Encoding Constants (`main.tex:386-387, 649-657`) -/

/-- `BITS_LONG = 64` (`main.tex:649`). -/
abbrev bitsLong : Nat := 64

/-- `BIT_WIDTH_UNICODE = 16` (`main.tex:650`). -/
abbrev bitWidthUnicode : Nat := 16

/-- `MAX_LENGTH_UNICODE = 64 / 16 = 4` (`main.tex:651`). -/
abbrev maxLengthUnicode : Nat := bitsLong / bitWidthUnicode

/-- `MASK_UNICODE = 0xFFFF` (`main.tex:652-653`). -/
abbrev maskUnicode : UInt64 := 0xFFFF

/-- `BIT_WIDTH_ASCII = 7` (`main.tex:654`). -/
abbrev bitWidthAscii : Nat := 7

/-- `MAX_LENGTH_ASCII = 64 / 7 = 9` (`main.tex:655`). -/
abbrev maxLengthAscii : Nat := bitsLong / bitWidthAscii

/-- `maxLengthAscii = 9` (`main.tex:655`). -/
theorem maxLengthAscii_eq : maxLengthAscii = 9 := by
  rfl

/-- `MASK_ASCII = 0x7F` (`main.tex:656`). -/
abbrev maskAscii : UInt64 := 0x7F

/-- Bit width for 5-bit case-independent English letters (`main.tex:386`). -/
abbrev bitWidthFive : Nat := 5

/-- Maximum perfect word length for 5-bit English letters (`main.tex:386`). -/
abbrev maxLengthFive : Nat := 12

/-- 5-bit mask (`0x1F`). -/
abbrev maskFive : UInt64 := 0x1F

/-- Bit width for 6-bit case-dependent strings (`main.tex:387`). -/
abbrev bitWidthSix : Nat := 6

/-- Maximum perfect length for 6-bit case-dependent strings (`main.tex:387`). -/
abbrev maxLengthSix : Nat := 10

/-- 6-bit mask (`0x3F`). -/
abbrev maskSix : UInt64 := 0x3F

/-! ### Algorithm 4 (`stringToLong`) and Concrete Encoders -/

/-- Unsigned 64-bit bit-packing core of Algorithm 4 (`stringToLong`, `main.tex:493-517`). -/
def stringToUInt64 (str : List Nat) (maxLength bitWidth : Nat) (mask : UInt64) : UInt64 :=
  let prefixChars := str.take maxLength
  let padding := maxLength - prefixChars.length
  let body :=
    if mask == 0 then
      prefixChars.foldl (fun acc c ↦ (acc <<< bitWidth.toUInt64) ||| c.toUInt64) 0
    else
      prefixChars.foldl (fun acc c ↦ (acc <<< bitWidth.toUInt64) ||| (c.toUInt64 &&& mask)) 0
  body <<< (bitWidth * padding).toUInt64

/-- Algorithm 4 (`stringToLong`, `main.tex:493-517`): packs up to `maxLength` characters of width
`bitWidth` (optionally masked by `mask`) into a signed 64-bit integer (`Int64`, Java `long`). -/
def stringToLong (str : List Nat) (maxLength bitWidth : Nat) (mask : UInt64) : Int64 :=
  (stringToUInt64 str maxLength bitWidth mask).toInt64

/-- `asciiToLong` (`main.tex:640-642`): packs up to 9 seven-bit ASCII characters (63 bits). -/
def asciiToLong (str : List Nat) : Int64 :=
  stringToLong str maxLengthAscii bitWidthAscii maskAscii

/-- `unicodeToLong` (`main.tex:626-628`): packs up to 4 sixteen-bit Unicode code units and
performs an unsigned right shift by 1 bit (`>>> 1`), clearing the sign bit and preserving
`3 + 15/16` characters (`63` bits, `main.tex:420`). -/
def unicodeToLong (str : List Nat) : Int64 :=
  ((stringToUInt64 str maxLengthUnicode bitWidthUnicode maskUnicode) >>> 1).toInt64

/-- 5-bit case-independent English word coder (`main.tex:386`, up to 12 characters = 60 bits). -/
def fiveBitToLong (str : List Nat) : Int64 :=
  stringToLong str maxLengthFive bitWidthFive maskFive

/-- 6-bit case-dependent string coder (`main.tex:387`, up to 10 characters = 60 bits). -/
def sixBitToLong (str : List Nat) : Int64 :=
  stringToLong str maxLengthSix bitWidthSix maskSix

/-- Algorithm 3 `CharSeqCoder` for 7-bit ASCII strings (`main.tex:640-656`). -/
def asciiCharSeqCoder : CharSeqCoder where
  encode := asciiToLong
  perfectForLength := fun len ↦ decide (len ≤ maxLengthAscii)

/-- `asciiCharSeqCoder` certifies perfect encoding iff `len ≤ maxLengthAscii` (`= 9`,
`main.tex:655`). -/
@[simp]
theorem asciiCharSeqCoder_perfectForLength (len : Nat) :
    asciiCharSeqCoder.perfectForLength len = decide (len ≤ maxLengthAscii) := by
  rfl

/-- Algorithm 3 `CharSeqCoder` for UTF-16 Unicode strings (`main.tex:420, 626-628`), perfect on
lengths `≤ 3`. -/
def unicodeCharSeqCoder : CharSeqCoder where
  encode := unicodeToLong
  perfectForLength := fun len ↦ decide (len ≤ 3)

/-- `unicodeCharSeqCoder` certifies perfect encoding iff `len ≤ 3` (`main.tex:420`). -/
@[simp]
theorem unicodeCharSeqCoder_perfectForLength (len : Nat) :
    unicodeCharSeqCoder.perfectForLength len = decide (len ≤ 3) := by
  rfl

/-- Algorithm 3 `CharSeqCoder` for 5-bit case-independent English words (`main.tex:386`). -/
def fiveBitCharSeqCoder : CharSeqCoder where
  encode := fiveBitToLong
  perfectForLength := fun len ↦ decide (len ≤ maxLengthFive)

/-- `fiveBitCharSeqCoder` certifies perfect encoding iff `len ≤ maxLengthFive` (`= 12`,
`main.tex:386`). -/
@[simp]
theorem fiveBitCharSeqCoder_perfectForLength (len : Nat) :
    fiveBitCharSeqCoder.perfectForLength len = decide (len ≤ maxLengthFive) := by
  rfl

/-- Algorithm 3 `CharSeqCoder` for 6-bit case-dependent strings (`main.tex:387`). -/
def sixBitCharSeqCoder : CharSeqCoder where
  encode := sixBitToLong
  perfectForLength := fun len ↦ decide (len ≤ maxLengthSix)

/-- `sixBitCharSeqCoder` certifies perfect encoding iff `len ≤ maxLengthSix` (`= 10`,
`main.tex:387`). -/
@[simp]
theorem sixBitCharSeqCoder_perfectForLength (len : Nat) :
    sixBitCharSeqCoder.perfectForLength len = decide (len ≤ maxLengthSix) := by
  rfl

/-- Nanosecond upper bound for a 128-year span (even if every year has 366 days,
`main.tex:385`). -/
abbrev nanoSpan128Years : Nat := 128 * 366 * 86400 * 1000000000

/-- Exact nanosecond count `128 * 366 * 86400 * 10^9 = 4047667200000000000` (`main.tex:385`). -/
theorem nanoSpan128Years_eq : nanoSpan128Years = 4047667200000000000 := by
  norm_num [nanoSpan128Years]

/-- A nanosecond-resolution date-time timestamp over 128 years (`main.tex:385`). -/
abbrev NanoDateTime128 := Fin nanoSpan128Years

/-- Perfect 64-bit `Int64` encoding of 128-year nanosecond timestamps (`main.tex:385`). -/
def nanoDateTimeToLong (t : NanoDateTime128) : Int64 :=
  Int64.ofNat t.val

/-- Concrete `HuskyCoder` for 128-year nanosecond timestamps (`main.tex:385`). -/
def nanoDateTimeCoder : HuskyCoder NanoDateTime128 where
  encode := nanoDateTimeToLong
  perfect := true

/-- `nanoDateTimeCoder` is always marked perfect (`main.tex:385`). -/
@[simp]
theorem nanoDateTimeCoder_perfect : nanoDateTimeCoder.perfect = true := by
  rfl

/-! ### Exact Base-`2 ^ w` Positional Model `packedNat` -/

/-- Pure natural-number positional value of packing up to `m` code units of width `w` bits
(most significant character first, right-padded with zeros). -/
def packedNat : List Nat → Nat → Nat → Nat
  | _, 0, _ => 0
  | [], _ + 1, _ => 0
  | c :: cs, m + 1, w => c * 2 ^ (w * m) + packedNat cs m w

/-- Upper bound `packedNat str m w < 2 ^ (w * m)` whenever every character fits in `w` bits. -/
theorem packedNat_lt : ∀ (str : List Nat) (m w : Nat),
    (∀ c ∈ str, c < 2 ^ w) → packedNat str m w < 2 ^ (w * m)
  | _, 0, w, _ => by simp [packedNat]
  | [], m + 1, w, _ => by
      simp only [packedNat]
      exact Nat.two_pow_pos _
  | c :: cs, m + 1, w, h => by
      simp only [packedNat]
      have hc : c < 2 ^ w := h c (List.mem_cons_self ..)
      have htail : packedNat cs m w < 2 ^ (w * m) :=
        packedNat_lt cs m w (fun x hx ↦ h x (List.mem_cons_of_mem c hx))
      have hpow : 2 ^ (w * (m + 1)) = 2 ^ w * 2 ^ (w * m) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hpow]
      have h1 : c + 1 ≤ 2 ^ w := hc
      have h2 : (c + 1) * 2 ^ (w * m) ≤ 2 ^ w * 2 ^ (w * m) := Nat.mul_le_mul_right _ h1
      have h3 : c * 2 ^ (w * m) + packedNat cs m w < (c + 1) * 2 ^ (w * m) := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left htail _
      omega

private theorem packedNat_take : ∀ (str : List Nat) (m w : Nat),
    packedNat (str.take m) m w = packedNat str m w
  | _, 0, _ => by simp [packedNat]
  | [], _ + 1, _ => by simp [packedNat]
  | c :: cs, m + 1, w => by
      simp only [List.take_succ_cons, packedNat]
      rw [packedNat_take cs m w]

private theorem testBit_mul_two_pow_add {x c w i : Nat} (hc : c < 2 ^ w) :
    (x * 2 ^ w + c).testBit i = if i < w then c.testBit i else x.testBit (i - w) := by
  by_cases hi : i < w
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ w = 2 ^ i * 2 ^ (w - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
    have hdiv : (x * 2 ^ w + c) / 2 ^ i = x * 2 ^ (w - i) + c / 2 ^ i := by
      have h1 : x * 2 ^ w + c = 2 ^ i * (x * 2 ^ (w - i)) + c := by rw [hpow]; ring
      rw [h1, Nat.mul_add_div (Nat.two_pow_pos i)]
    have heven : 2 ∣ 2 ^ (w - i) := by
      have hsub : w - i = (w - i - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      exact ⟨2 ^ (w - i - 1), by ring⟩
    rcases heven with ⟨k, hk⟩
    have h2 : x * (2 * k) + c / 2 ^ i = 2 * (x * k) + c / 2 ^ i := by ring
    rw [hdiv, hk, h2, Nat.mul_add_mod]
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hle : w ≤ i := Nat.le_of_not_lt hi
    have hpow : 2 ^ i = 2 ^ w * 2 ^ (i - w) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hle]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdivw : (x * 2 ^ w + c) / 2 ^ w = x := by
      rw [Nat.mul_comm x (2 ^ w), Nat.mul_add_div (Nat.two_pow_pos w),
        Nat.div_eq_of_lt hc, Nat.add_zero]
    rw [hdivw]

private theorem nat_mul_two_pow_lor_eq_add {x c w : Nat} (hc : c < 2 ^ w) :
    (x * 2 ^ w) ||| c = x * 2 ^ w + c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_lor, testBit_mul_two_pow_add hc]
  have hmul : (x * 2 ^ w).testBit i = if i < w then false else x.testBit (i - w) := by
    have h := testBit_mul_two_pow_add (x := x) (c := 0) (w := w) (i := i) (Nat.two_pow_pos w)
    simpa using h
  rw [hmul]
  by_cases hi : i < w
  · simp [hi]
  · have hc_zero : c.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega)
        (Nat.le_of_not_lt hi)))
    simp [hi, hc_zero]

private theorem nat_land_two_pow_sub_one {c w : Nat} (hc : c < 2 ^ w) :
    c &&& (2 ^ w - 1) = c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < w
  · simp [hi]
  · have hc_zero : c.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega)
        (Nat.le_of_not_lt hi)))
    simp [hi, hc_zero]

private theorem nat_toUInt64_toNat_eq {n : Nat} (hn : n < 2 ^ 64) :
    n.toUInt64.toNat = n := by
  simp only [Nat.toUInt64, UInt64.ofNat, UInt64.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private def bodyNat (w : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => c * 2 ^ (w * cs.length) + bodyNat w cs

private theorem bodyNat_mul_padding (w : Nat) : ∀ (xs : List Nat) (m : Nat),
    xs.length ≤ m → bodyNat w xs * 2 ^ (w * (m - xs.length)) = packedNat xs m w
  | [], 0, _ => by simp [bodyNat, packedNat]
  | [], m + 1, _ => by simp [bodyNat, packedNat]
  | c :: cs, m + 1, hlen => by
      simp only [List.length_cons] at hlen
      simp only [bodyNat, packedNat, List.length_cons, Nat.add_mul]
      have hsub : m + 1 - (cs.length + 1) = m - cs.length := by omega
      rw [hsub, bodyNat_mul_padding w cs m (by omega)]
      congr 1
      rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)]

private theorem foldl_step_toNat (w : Nat) (mask : UInt64)
    (hw : 0 < w) (hw64 : w < 64) (hmask : mask = 0 ∨ mask.toNat = 2 ^ w - 1) :
    ∀ (xs : List Nat) (init : UInt64) (k : Nat),
      w * (k + xs.length) ≤ 64 →
      init.toNat < 2 ^ (w * k) →
      (∀ c ∈ xs, c < 2 ^ w) →
      (xs.foldl (fun acc c ↦
        if mask == 0 then (acc <<< w.toUInt64) ||| c.toUInt64
        else (acc <<< w.toUInt64) ||| (c.toUInt64 &&& mask)) init).toNat =
        init.toNat * 2 ^ (w * xs.length) + bodyNat w xs
  | [], init, _, _, _, _ => by simp [bodyNat]
  | c :: cs, init, k, hbound, hinit, hchars => by
      simp only [List.length_cons] at hbound
      simp only [List.foldl_cons, bodyNat, List.length_cons]
      have hc : c < 2 ^ w := hchars c (List.mem_cons_self ..)
      have hc64 : c < 2 ^ 64 := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega))
      have hw_mod : w.toUInt64.toNat % 64 = w := by
        rw [nat_toUInt64_toNat_eq (by omega), Nat.mod_eq_of_lt hw64]
      have hwk_le : w * (k + 1) ≤ 64 := by
        have h1 : w * (k + 1) ≤ w * (k + (cs.length + 1)) :=
          Nat.mul_le_mul_left w (by omega)
        omega
      have hshift_lt : init.toNat * 2 ^ w < 2 ^ (w * (k + 1)) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right hinit (Nat.two_pow_pos w)
      have hshift_lt64 : init.toNat * 2 ^ w < 2 ^ 64 :=
        Nat.lt_of_lt_of_le hshift_lt (Nat.pow_le_pow_right (by omega) hwk_le)
      have hnext_val :
          (if mask == 0 then (init <<< w.toUInt64) ||| c.toUInt64
           else (init <<< w.toUInt64) ||| (c.toUInt64 &&& mask)).toNat =
          init.toNat * 2 ^ w + c := by
        have hsh : (init <<< w.toUInt64).toNat = init.toNat * 2 ^ w := by
          rw [UInt64.toNat_shiftLeft, hw_mod, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hshift_lt64]
        have hc_toNat : c.toUInt64.toNat = c := nat_toUInt64_toNat_eq hc64
        by_cases hm0 : mask = 0
        · simp only [hm0, beq_self_eq_true, ↓reduceIte, UInt64.toNat_or, hsh, hc_toNat]
          exact nat_mul_two_pow_lor_eq_add hc
        · have hmval : mask.toNat = 2 ^ w - 1 := hmask.resolve_left hm0
          have hbeq : (mask == 0) = false := beq_false_of_ne hm0
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_or, UInt64.toNat_and,
            hsh, hc_toNat, hmval, nat_land_two_pow_sub_one hc]
          exact nat_mul_two_pow_lor_eq_add hc
      have hnext_lt : (if mask == 0 then (init <<< w.toUInt64) ||| c.toUInt64
          else (init <<< w.toUInt64) ||| (c.toUInt64 &&& mask)).toNat < 2 ^ (w * (k + 1)) := by
        rw [hnext_val, Nat.mul_add, Nat.mul_one, Nat.pow_add]
        have h1 : (init.toNat + 1) * 2 ^ w ≤ 2 ^ (w * k) * 2 ^ w :=
          Nat.mul_le_mul_right _ hinit
        have h2 : init.toNat * 2 ^ w + c < (init.toNat + 1) * 2 ^ w := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hc _
        omega
      have hbound' : w * (k + 1 + cs.length) ≤ 64 := by
        have : k + 1 + cs.length = k + (cs.length + 1) := by omega
        rw [this]; exact hbound
      have hih := foldl_step_toNat w mask hw hw64 hmask cs
        (if mask == 0 then (init <<< w.toUInt64) ||| c.toUInt64
         else (init <<< w.toUInt64) ||| (c.toUInt64 &&& mask))
        (k + 1) hbound' hnext_lt (fun x hx ↦ hchars x (List.mem_cons_of_mem c hx))
      rw [hih, hnext_val]
      have hexp : w * (cs.length + 1) = w + w * cs.length := by ring
      rw [hexp, Nat.pow_add, Nat.add_mul, Nat.mul_assoc]
      ring

/-- Exact natural-number value of Algorithm 4 (`stringToUInt64`, `main.tex:493-517`): whenever
`w * m ≤ 64`, `0 < w < 64`, all code units are `< 2 ^ w`, and `mask` is `0` or `2 ^ w - 1`,
Algorithm 4 computes `packedNat str m w` with zero 64-bit overflow. -/
theorem stringToUInt64_toNat {str : List Nat} {m w : Nat} {mask : UInt64}
    (hw : 0 < w) (hw64 : w < 64) (hbound : w * m ≤ 64)
    (hmask : mask = 0 ∨ mask.toNat = 2 ^ w - 1)
    (hchars : ∀ c ∈ str, c < 2 ^ w) :
    (stringToUInt64 str m w mask).toNat = packedNat str m w := by
  unfold stringToUInt64
  dsimp only
  set pfx := str.take m
  have hpfx_le : pfx.length ≤ m := by simp [pfx]
  have hpfx_chars : ∀ c ∈ pfx, c < 2 ^ w := fun c hc ↦ hchars c (List.mem_of_mem_take hc)
  have hbody_eq :
      (if mask == 0 then
        pfx.foldl (fun acc c ↦ (acc <<< w.toUInt64) ||| c.toUInt64) 0
      else
        pfx.foldl (fun acc c ↦ (acc <<< w.toUInt64) ||| (c.toUInt64 &&& mask)) 0).toNat =
      bodyNat w pfx := by
    have hfold := foldl_step_toNat w mask hw hw64 hmask pfx 0 0
      (by simp only [Nat.zero_add]; exact Nat.le_trans (Nat.mul_le_mul_left w hpfx_le) hbound)
      (by simp) hpfx_chars
    have hcongr :
        (if mask == 0 then
          pfx.foldl (fun acc c ↦ (acc <<< w.toUInt64) ||| c.toUInt64) 0
        else
          pfx.foldl (fun acc c ↦ (acc <<< w.toUInt64) ||| (c.toUInt64 &&& mask)) 0) =
        pfx.foldl (fun acc c ↦
          if mask == 0 then (acc <<< w.toUInt64) ||| c.toUInt64
          else (acc <<< w.toUInt64) ||| (c.toUInt64 &&& mask)) 0 := by
      by_cases hm : mask == 0 <;> simp [hm]
    rw [hcongr, hfold]
    simp
  set body :=
    if mask == 0 then
      pfx.foldl (fun acc c ↦ (acc <<< w.toUInt64) ||| c.toUInt64) 0
    else
      pfx.foldl (fun acc c ↦ (acc <<< w.toUInt64) ||| (c.toUInt64 &&& mask)) 0
  by_cases hempty : pfx = []
  · have hbody0 : body.toNat = 0 := by rw [hbody_eq, hempty]; rfl
    have hstr_empty : packedNat pfx m w = 0 := by rw [hempty]; cases m <;> rfl
    rw [← packedNat_take str m w]
    rw [UInt64.toNat_shiftLeft, hbody0, Nat.zero_shiftLeft, Nat.zero_mod, hstr_empty]
  · have hpfx_pos : 0 < pfx.length := List.length_pos_of_ne_nil hempty
    have hpad_lt : w * (m - pfx.length) < 64 := by
      have h1 : w * (m - pfx.length) + w * pfx.length = w * m := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hpfx_le]
      have h2 : 0 < w * pfx.length := Nat.mul_pos hw hpfx_pos
      omega
    have hpad_mod : (w * (m - pfx.length)).toUInt64.toNat % 64 = w * (m - pfx.length) := by
      rw [nat_toUInt64_toNat_eq (by omega), Nat.mod_eq_of_lt hpad_lt]
    have hprod_eq : body.toNat * 2 ^ (w * (m - pfx.length)) = packedNat str m w := by
      rw [hbody_eq, bodyNat_mul_padding w pfx m hpfx_le, packedNat_take]
    have hprod_lt : packedNat str m w < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (packedNat_lt str m w hchars)
        (Nat.pow_le_pow_right (by omega) hbound)
    rw [UInt64.toNat_shiftLeft, hpad_mod, Nat.shiftLeft_eq, hprod_eq, Nat.mod_eq_of_lt hprod_lt]

/-- Conversion lemma: when an unsigned 64-bit word has value `< 2 ^ 63`, its sign bit is 0, so
casting to signed `Int64` preserves its exact integer value. -/
private theorem uint64_toInt64_toInt_of_lt {u : UInt64} (hu : u.toNat < 2 ^ 63) :
    u.toInt64.toInt = (u.toNat : Int) := by
  change u.toBitVec.toInt = (u.toNat : Int)
  rw [BitVec.toInt_eq_toNat_of_lt]
  · rfl
  · change 2 * u.toNat < 2 ^ 64; omega

/-- Exact signed `Int64` value of Algorithm 4 (`stringToLong`) when `w * m ≤ 63` (sign bit is 0). -/
theorem stringToLong_toInt {str : List Nat} {m w : Nat} {mask : UInt64}
    (hw : 0 < w) (hw64 : w < 64) (hbound : w * m ≤ 63)
    (hmask : mask = 0 ∨ mask.toNat = 2 ^ w - 1)
    (hchars : ∀ c ∈ str, c < 2 ^ w) :
    (stringToLong str m w mask).toInt = (packedNat str m w : Int) := by
  unfold stringToLong
  have hnat := stringToUInt64_toNat (str := str) (m := m) (w := w) (mask := mask)
    hw hw64 (by omega) hmask hchars
  have hlt : (stringToUInt64 str m w mask).toNat < 2 ^ 63 := by
    rw [hnat]
    exact Nat.lt_of_lt_of_le (packedNat_lt str m w hchars)
      (Nat.pow_le_pow_right (by omega) hbound)
  rw [uint64_toInt64_toInt_of_lt hlt, hnat]

/-! ### Monotonicity and Perfection of `packedNat` and `stringToLong` -/

/-- Monotonicity of `packedNat` on all valid (non-NUL) `w`-bit code-unit sequences. -/
theorem packedNat_mono {w : Nat} : ∀ (m : Nat) (s t : List Nat),
    ValidCodeUnits w s → ValidCodeUnits w t → seqLe s t →
    packedNat s m w ≤ packedNat t m w
  | 0, _, _, _, _, _ => by simp [packedNat]
  | _ + 1, [], _, _, _, _ => by simp [packedNat]
  | _ + 1, a :: as, [], _, _, hle => by
      exfalso
      rcases hle with h | h
      · exact List.cons_ne_nil a as h
      · cases h
  | m + 1, a :: as, b :: bs, hs, ht, hle => by
      rw [validCodeUnits_iff] at hs ht
      have has : ∀ c ∈ as, c < 2 ^ w := fun c hc ↦ (hs c (List.mem_cons_of_mem a hc)).2
      simp only [packedNat]
      rcases hle with heq | hlt
      · injection heq with hab htl
        subst hab; subst htl; exact Nat.le_refl _
      · cases hlt with
        | rel hab =>
            have htail : packedNat as m w < 2 ^ (w * m) := packedNat_lt as m w has
            have h1 : (a + 1) * 2 ^ (w * m) ≤ b * 2 ^ (w * m) := Nat.mul_le_mul_right _ hab
            have h2 : a * 2 ^ (w * m) + packedNat as m w < (a + 1) * 2 ^ (w * m) := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left htail _
            omega
        | cons htl =>
            have ih := packedNat_mono m as bs
              ((validCodeUnits_iff w as).mpr fun c hc ↦ hs c (List.mem_cons_of_mem a hc))
              ((validCodeUnits_iff w bs).mpr fun c hc ↦ ht c (List.mem_cons_of_mem a hc))
              (Or.inr htl)
            exact Nat.add_le_add_left ih _

/-- Strict monotonicity of `packedNat` on valid (non-NUL) `w`-bit code-unit sequences of length
`≤ m`: no collisions or inversions occur (`p = 0`, `main.tex:382-387`). -/
theorem packedNat_strictMono {w : Nat} : ∀ (m : Nat) (s t : List Nat),
    ValidCodeUnits w s → ValidCodeUnits w t →
    s.length ≤ m → t.length ≤ m → seqLt s t →
    packedNat s m w < packedNat t m w
  | 0, s, t, _, _, _, htl, hlt => by
      cases t with
      | nil => cases hlt
      | cons _ _ => simp at htl
  | m + 1, [], b :: bs, _, ht, _, _, _ => by
      rw [validCodeUnits_iff] at ht
      have hb : 1 ≤ b := (ht b (List.mem_cons_self ..)).1
      simp only [packedNat]
      have hpos : 0 < b * 2 ^ (w * m) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
      omega
  | _ + 1, _ :: _, [], _, _, _, _, hlt => by cases hlt
  | m + 1, a :: as, b :: bs, hs, ht, hsl, htl, hlt => by
      rw [validCodeUnits_iff] at hs ht
      simp only [List.length_cons] at hsl htl
      simp only [packedNat]
      cases hlt with
      | rel hab =>
          have has : ∀ c ∈ as, c < 2 ^ w := fun c hc ↦ (hs c (List.mem_cons_of_mem a hc)).2
          have htail : packedNat as m w < 2 ^ (w * m) := packedNat_lt as m w has
          have h1 : (a + 1) * 2 ^ (w * m) ≤ b * 2 ^ (w * m) := Nat.mul_le_mul_right _ hab
          have h2 : a * 2 ^ (w * m) + packedNat as m w < (a + 1) * 2 ^ (w * m) := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left htail _
          omega
      | cons htl' =>
          have ih := packedNat_strictMono m as bs
            ((validCodeUnits_iff w as).mpr fun c hc ↦ hs c (List.mem_cons_of_mem a hc))
            ((validCodeUnits_iff w bs).mpr fun c hc ↦ ht c (List.mem_cons_of_mem a hc))
            (by omega) (by omega) htl'
          exact Nat.add_lt_add_left ih _

/-- General monotonicity of Algorithm 4 (`stringToLong`): for `w * m ≤ 63` and valid non-NUL
`w`-bit strings, `stringToLong` is weakly order-preserving (never introduces strict reversals). -/
theorem stringToLong_mono {m w : Nat} {mask : UInt64}
    (hw : 0 < w) (hw64 : w < 64) (hbound : w * m ≤ 63)
    (hmask : mask = 0 ∨ mask.toNat = 2 ^ w - 1)
    {s t : List Nat} (hs : ValidCodeUnits w s) (ht : ValidCodeUnits w t) (hle : seqLe s t) :
    stringToLong s m w mask ≤ stringToLong t m w mask := by
  have hs' := (validCodeUnits_iff w s).mp hs
  have ht' := (validCodeUnits_iff w t).mp ht
  rw [Int64.le_iff_toInt_le]
  rw [stringToLong_toInt hw hw64 hbound hmask (fun c hc ↦ (hs' c hc).2)]
  rw [stringToLong_toInt hw hw64 hbound hmask (fun c hc ↦ (ht' c hc).2)]
  exact Int.ofNat_le.mpr (packedNat_mono m s t hs ht hle)

/-- General perfection theorem for Algorithm 4 (`stringToLong`): for `w * m ≤ 63` and valid
non-NUL `w`-bit strings of length `≤ m`, `stringToLong` is strictly order-preserving (`p = 0`). -/
theorem stringToLong_strictMono {m w : Nat} {mask : UInt64}
    (hw : 0 < w) (hw64 : w < 64) (hbound : w * m ≤ 63)
    (hmask : mask = 0 ∨ mask.toNat = 2 ^ w - 1)
    {s t : List Nat} (hs : ValidCodeUnits w s) (ht : ValidCodeUnits w t)
    (hsl : s.length ≤ m) (htl : t.length ≤ m) (hlt : seqLt s t) :
    stringToLong s m w mask < stringToLong t m w mask := by
  have hs' := (validCodeUnits_iff w s).mp hs
  have ht' := (validCodeUnits_iff w t).mp ht
  rw [Int64.lt_iff_toInt_lt]
  rw [stringToLong_toInt hw hw64 hbound hmask (fun c hc ↦ (hs' c hc).2)]
  rw [stringToLong_toInt hw hw64 hbound hmask (fun c hc ↦ (ht' c hc).2)]
  exact Int.ofNat_lt.mpr (packedNat_strictMono m s t hs ht hsl htl hlt)

/-! ### Concrete Coder Soundness (`main.tex:385-388, 420, 626-657`) -/

/-- `asciiToLong` (`main.tex:640-642`) is monotone on all non-NUL 7-bit ASCII strings. -/
theorem asciiToLong_mono {s t : List Nat}
    (hs : ValidCodeUnits 7 s) (ht : ValidCodeUnits 7 t) (hle : seqLe s t) :
    asciiToLong s ≤ asciiToLong t :=
  stringToLong_mono (by decide) (by decide) (by decide) (Or.inr (by decide)) hs ht hle

/-- `asciiCharSeqCoder` is sound on non-NUL 7-bit ASCII strings: all lengths `≤ 9` are encoded
perfectly (`9 * 7 = 63` bits, `main.tex:640-656`). -/
theorem asciiCharSeqCoder_isSound :
    asciiCharSeqCoder.IsSoundOn (ValidCodeUnits 7) := by
  rw [CharSeqCoder.isSoundOn_iff]
  intro s t hs ht hsl htl hlt
  simp only [asciiCharSeqCoder, decide_eq_true_eq] at hsl htl ⊢
  exact stringToLong_strictMono (by decide) (by decide) (by decide) (Or.inr (by decide))
    hs ht hsl htl hlt

/-- 5-bit case-independent English word coder (`main.tex:386`) is sound for lengths `≤ 12`
(`12 * 5 = 60 ≤ 63` bits). -/
theorem fiveBitCharSeqCoder_isSound :
    fiveBitCharSeqCoder.IsSoundOn (ValidCodeUnits 5) := by
  rw [CharSeqCoder.isSoundOn_iff]
  intro s t hs ht hsl htl hlt
  simp only [fiveBitCharSeqCoder, decide_eq_true_eq] at hsl htl ⊢
  exact stringToLong_strictMono (by decide) (by decide) (by decide) (Or.inr (by decide))
    hs ht hsl htl hlt

/-- 6-bit case-dependent string coder (`main.tex:387`) is sound for lengths `≤ 10`
(`10 * 6 = 60 ≤ 63` bits). -/
theorem sixBitCharSeqCoder_isSound :
    sixBitCharSeqCoder.IsSoundOn (ValidCodeUnits 6) := by
  rw [CharSeqCoder.isSoundOn_iff]
  intro s t hs ht hsl htl hlt
  simp only [sixBitCharSeqCoder, decide_eq_true_eq] at hsl htl ⊢
  exact stringToLong_strictMono (by decide) (by decide) (by decide) (Or.inr (by decide))
    hs ht hsl htl hlt

/-- Exact signed `Int64` value of `unicodeToLong` (`main.tex:626-628`): the `>>> 1` unsigned
right shift divides `packedNat s 4 16` by `2`, yielding a value `< 2 ^ 63`. -/
theorem unicodeToLong_toInt {s : List Nat} (hs : ValidCodeUnits 16 s) :
    (unicodeToLong s).toInt = ((packedNat s 4 16 / 2 : Nat) : Int) := by
  unfold unicodeToLong
  have hs' := (validCodeUnits_iff 16 s).mp hs
  have hnat : (stringToUInt64 s maxLengthUnicode bitWidthUnicode maskUnicode).toNat =
      packedNat s 4 16 :=
    stringToUInt64_toNat (by decide) (by decide) (by decide) (Or.inr (by decide))
      (fun c hc ↦ (hs' c hc).2)
  have hshift :
      ((stringToUInt64 s maxLengthUnicode bitWidthUnicode maskUnicode) >>> 1).toNat =
        packedNat s 4 16 / 2 := by
    rw [UInt64.toNat_shiftRight]
    have hmod : (1 : UInt64).toNat % 64 = 1 := by decide
    rw [hmod, Nat.shiftRight_eq_div_pow, Nat.pow_one, hnat]
  have hlt : ((stringToUInt64 s maxLengthUnicode bitWidthUnicode maskUnicode) >>> 1).toNat <
      2 ^ 63 := by
    rw [hshift]
    have hlt64 : packedNat s 4 16 < 2 ^ 64 :=
      packedNat_lt s 4 16 (fun c hc ↦ (hs' c hc).2)
    omega
  rw [uint64_toInt64_toInt_of_lt hlt, hshift]

/-- `unicodeToLong` (`main.tex:626-628`) is monotone on ALL non-NUL 16-bit Unicode strings,
introducing zero strict reversals. -/
theorem unicodeToLong_mono {s t : List Nat}
    (hs : ValidCodeUnits 16 s) (ht : ValidCodeUnits 16 t) (hle : seqLe s t) :
    unicodeToLong s ≤ unicodeToLong t := by
  rw [Int64.le_iff_toInt_le, unicodeToLong_toInt hs, unicodeToLong_toInt ht]
  exact Int.ofNat_le.mpr (Nat.div_le_div_right (packedNat_mono 4 s t hs ht hle))

private theorem packedNat_four_of_length_le_three : ∀ (s : List Nat),
    s.length ≤ 3 → packedNat s 4 16 = packedNat s 3 16 * 2 ^ 16
  | [], _ => by simp [packedNat]
  | [a], _ => by simp [packedNat]; ring
  | [a, b], _ => by simp [packedNat]; ring
  | [a, b, c], _ => by simp [packedNat]; ring
  | _ :: _ :: _ :: _ :: _, h => by simp at h

/-- `unicodeCharSeqCoder` is sound on non-NUL UTF-16 strings of length `≤ 3` (`main.tex:420,
626-628`): when lengths are `≤ 3`, the low 16 bits are zero so `>>> 1` preserves strict order. -/
theorem unicodeCharSeqCoder_isSound :
    unicodeCharSeqCoder.IsSoundOn (ValidCodeUnits 16) := by
  rw [CharSeqCoder.isSoundOn_iff]
  intro s t hs ht hsl htl hlt
  simp only [unicodeCharSeqCoder, decide_eq_true_eq] at hsl htl ⊢
  rw [Int64.lt_iff_toInt_lt, unicodeToLong_toInt hs, unicodeToLong_toInt ht]
  rw [packedNat_four_of_length_le_three s hsl, packedNat_four_of_length_le_three t htl]
  have hstrict : packedNat s 3 16 < packedNat t 3 16 :=
    packedNat_strictMono 3 s t hs ht hsl htl hlt
  have hd : ∀ n : Nat, (n * 2 ^ 16) / 2 = n * 2 ^ 15 := fun n ↦ by
    have : 2 ^ 16 = 2 ^ 15 * 2 := by norm_num
    rw [this, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by omega)]
  rw [hd, hd]
  exact Int.ofNat_lt.mpr (Nat.mul_lt_mul_of_pos_right hstrict (by norm_num))

/-- Exact `3 15/16`-character precision of `unicodeToLong` (`main.tex:420`): two 4-character
UTF-16 strings sharing their first 3 code units are strictly separated iff the upper 15 bits
(`c / 2`) of their 4th code unit differ. -/
theorem unicodeToLong_precision_fourth_char {a b c d₁ d₂ : Nat}
    (hs : ValidCodeUnits 16 [a, b, c, d₁]) (ht : ValidCodeUnits 16 [a, b, c, d₂])
    (hd : d₁ / 2 < d₂ / 2) :
    unicodeToLong [a, b, c, d₁] < unicodeToLong [a, b, c, d₂] := by
  rw [Int64.lt_iff_toInt_lt, unicodeToLong_toInt hs, unicodeToLong_toInt ht]
  simp only [packedNat, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  have heven : ∀ k : Nat, (a * 2 ^ (16 * 3) + (b * 2 ^ (16 * 2) + (c * 2 ^ 16 + k))) / 2 =
      a * 2 ^ 47 + b * 2 ^ 31 + c * 2 ^ 15 + k / 2 := fun k ↦ by
    have hsplit : a * 2 ^ (16 * 3) + (b * 2 ^ (16 * 2) + (c * 2 ^ 16 + k)) =
        2 * (a * 2 ^ 47 + b * 2 ^ 31 + c * 2 ^ 15) + k := by ring
    rw [hsplit, Nat.mul_add_div (by omega)]
  rw [heven d₁, heven d₂]
  exact Int.ofNat_lt.mpr (by omega)

/-- Sharpness of `3 15/16` characters (`main.tex:420`): two valid 4-character UTF-16 strings
differing only in the least significant bit of the 4th character collide under `unicodeToLong`. -/
theorem unicodeToLong_collision_fourth_char_lsb :
    ValidCodeUnits 16 [1, 1, 1, 2] ∧ ValidCodeUnits 16 [1, 1, 1, 3] ∧
    seqLt [1, 1, 1, 2] [1, 1, 1, 3] ∧
    unicodeToLong [1, 1, 1, 2] = unicodeToLong [1, 1, 1, 3] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [validCodeUnits_iff]
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> omega
  · rw [validCodeUnits_iff]
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> omega
  · exact List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.rel (by omega))))
  · decide

/-- Necessity of `>>> 1` in `unicodeToLong` (`main.tex:627`): without the unsigned right shift,
a code unit `≥ 0x8000` sets the sign bit of signed `Int64`, inverting `[0x0041] < [0x8000]`. -/
theorem unicodeToLong_without_shift_inverts :
    ValidCodeUnits 16 [0x0041] ∧ ValidCodeUnits 16 [0x8000] ∧
    seqLt [0x0041] [0x8000] ∧
    stringToLong [0x8000] maxLengthUnicode bitWidthUnicode maskUnicode <
      stringToLong [0x0041] maxLengthUnicode bitWidthUnicode maskUnicode := by
  refine ⟨?_, ?_, List.Lex.rel (by omega), by decide⟩
  · rw [validCodeUnits_iff]; intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; omega
  · rw [validCodeUnits_iff]; intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; omega

/-- Sharpness of `MAX_LENGTH_ASCII = 9` (`main.tex:655`): two distinct 10-character ASCII
strings collide under `asciiToLong`. -/
theorem asciiToLong_length_sharp :
    let s := List.replicate 10 65
    let t := List.replicate 9 65 ++ [66]
    ValidCodeUnits 7 s ∧ ValidCodeUnits 7 t ∧ seqLt s t ∧
    asciiToLong s = asciiToLong t := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · rw [validCodeUnits_iff]; intro c hc
    rw [List.mem_replicate] at hc; rcases hc with ⟨_, rfl⟩; omega
  · rw [validCodeUnits_iff]; intro c hc
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with ⟨_, rfl⟩ | rfl <;> omega
  · change seqLt [65, 65, 65, 65, 65, 65, 65, 65, 65, 65]
      [65, 65, 65, 65, 65, 65, 65, 65, 65, 66]
    exact List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.cons
      (List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.cons
        (List.Lex.rel (by omega))))))))))

/-- Necessity of nonzero code units (`ValidCodeUnits`) for prefix injectivity in Algorithm 4:
a NUL code `0` collides with right-padding (`[] < [0]`, yet `asciiToLong [] = asciiToLong [0]`). -/
theorem stringToLong_nul_collision :
    seqLt [] [0] ∧ asciiToLong [] = asciiToLong [0] :=
  ⟨List.Lex.nil, by decide⟩

/-- Soundness of the 128-year nanosecond date-time coder (`main.tex:385`):
`128 * 366 * 86400 * 10^9 = 4047667200000000000 < 2^63`, so `nanoDateTimeCoder` is strictly
order-preserving (`perfect = true`). -/
theorem nanoDateTimeCoder_isSound : nanoDateTimeCoder.IsSound := by
  rw [HuskyCoder.isSound_iff]
  intro _ x y hxy
  simp only [nanoDateTimeCoder, nanoDateTimeToLong]
  rw [Int64.lt_iff_toInt_lt]
  have hx : x.val < 2 ^ 63 := lt_trans x.isLt (by norm_num [nanoSpan128Years])
  have hy : y.val < 2 ^ 63 := lt_trans y.isLt (by norm_num [nanoSpan128Years])
  have hval : ∀ n : Nat, n < 2 ^ 63 → (Int64.ofNat n).toInt = (n : Int) := fun n hn ↦ by
    have h1 : Int64.ofNat n = n.toUInt64.toInt64 := rfl
    rw [h1, uint64_toInt64_toInt_of_lt]
    · rw [nat_toUInt64_toNat_eq (lt_trans hn (by norm_num))]
    · rw [nat_toUInt64_toNat_eq (lt_trans hn (by norm_num))]; exact hn
  rw [hval x.val hx, hval y.val hy]
  exact Int.ofNat_lt.mpr hxy

end Papers.arxiv_2012_00866
