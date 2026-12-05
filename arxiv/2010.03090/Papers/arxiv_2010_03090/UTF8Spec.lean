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

public import Mathlib.Computability.Language

/-!
# UTF-8 Specification, Normalization, Sortability, and Validation Rules

Formalizes Sections 2 and 3 of John Keiser and Daniel Lemire,
*"Validating UTF-8 In Less Than One Instruction Per Byte"* (`arXiv:2010.03090`),
built directly on Lean 4's canonical `ByteArray.IsValidUTF8`, `Char`, and
`String.utf8EncodeChar` definitions together with Mathlib's `Language`.

## Main definitions

- `IsValidUTF8Bytes`: canonical UTF-8 validity of a byte sequence `List UInt8`, defined as
  `bs.toByteArray.IsValidUTF8`.
- `utf8Language`: the formal language of valid UTF-8 byte sequences (`Language UInt8`).
- `IsValid1Byte`, `IsValid2Byte`, `IsValid3Byte`, `IsValid4Byte`, `IsValidUTF8CharBytes`:
  the RFC 3629 byte-range grammar from Table 1 (`tab:unicode`).
- `decodeWellFormedCodePoint`, `satisfiesRuleOverlong`, `satisfiesRuleTooLarge`,
  `satisfiesRuleNotSurrogate`: the six UTF-8 validation rules (a)–(f) of Section 3.

## Main results

- `isValidUTF8CharBytes_iff_exists_char`: Table 1 byte ranges characterize exact
  `String.utf8EncodeChar` outputs for valid Unicode scalar values `Char`.
- `isValidUTF8CharBytes_iff_six_rules`: equivalence between Table 1 byte ranges and
  the six validation rules (a)–(f) of Section 3 (`main.tex:287–295`).
- `utf8Encode_injective` and `utf8Encode_lex_iff`: UTF-8 normalization (unique encoding)
  and byte-for-byte lexicographic sortability (`main.tex:273–278`).
- `isValidUTF8Bytes_append_of_leading_iff` and `isValidUTF8Bytes_append_ascii_iff`:
  splitting at leading bytes and ASCII padding preserve UTF-8 validity.
-/

public section

namespace Papers.arxiv_2010_03090

/-! ### Byte Classification Predicates (Section 2, `main.tex:205–214`) -/

/-- An ASCII byte has most significant bit `0`, i.e. value in `0x00..0x7F`. -/
def isAsciiByte (b : UInt8) : Bool :=
  b < 0x80

/-- A UTF-8 continuation byte has top two bits `10`, i.e. value in `0x80..0xBF`. -/
abbrev isContinuationByte (b : UInt8) : Bool :=
  b.isUTF8ContinuationByte

/-- A non-continuation byte (`b < 0x80` or `0xC0 ≤ b`). Following Section 2 footnote 1 and
Table 5, ASCII bytes and multi-byte start bytes are treated as leading bytes. -/
def isLeadingByte (b : UInt8) : Bool :=
  !b.isUTF8ContinuationByte

theorem isAsciiByte_iff {b : UInt8} : isAsciiByte b = true ↔ b < 0x80 := by
  simp [isAsciiByte]

theorem isContinuationByte_iff {b : UInt8} :
    isContinuationByte b = true ↔ 0x80 ≤ b ∧ b ≤ 0xBF := by
  rw [isContinuationByte, UInt8.isUTF8ContinuationByte_iff_le_and_lt]
  simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat]
  omega

theorem isContinuationByte_eq_false_iff {b : UInt8} :
    isContinuationByte b = false ↔ b < 0x80 ∨ 0xC0 ≤ b := by
  rw [Bool.eq_false_iff, ne_eq, isContinuationByte_iff]
  simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat]
  omega

theorem isLeadingByte_iff {b : UInt8} :
    isLeadingByte b = true ↔ b < 0x80 ∨ 0xC0 ≤ b := by
  simp only [isLeadingByte, Bool.not_eq_true']
  exact isContinuationByte_eq_false_iff

theorem isAsciiByte_implies_not_cont {b : UInt8} (h : isAsciiByte b = true) :
    isContinuationByte b = false := by
  rw [isAsciiByte_iff] at h
  exact isContinuationByte_eq_false_iff.mpr (Or.inl h)

/-! ### Canonical UTF-8 Validity and Language -/

/-- Canonical UTF-8 validity on byte lists, reusing Lean 4's `ByteArray.IsValidUTF8`. -/
def IsValidUTF8Bytes (bs : List UInt8) : Prop :=
  bs.toByteArray.IsValidUTF8

/-- The formal language of valid UTF-8 byte sequences. -/
def utf8Language : Language UInt8 :=
  { bs | IsValidUTF8Bytes bs }

@[simp]
theorem mem_utf8Language {bs : List UInt8} : bs ∈ utf8Language ↔ IsValidUTF8Bytes bs :=
  Iff.rfl

theorem isValidUTF8Bytes_iff_exists_chars {bs : List UInt8} :
    IsValidUTF8Bytes bs ↔ ∃ cs : List Char, bs = cs.flatMap String.utf8EncodeChar := by
  constructor
  · rintro ⟨cs, hcs⟩
    exact ⟨cs, List.toByteArray_inj.mp hcs⟩
  · rintro ⟨cs, rfl⟩
    exact ⟨cs, rfl⟩

theorem isValidUTF8Bytes_iff_validateUTF8 {bs : List UInt8} :
    IsValidUTF8Bytes bs ↔ bs.toByteArray.validateUTF8 = true :=
  ByteArray.validateUTF8_eq_true_iff.symm

@[simp]
theorem isValidUTF8Bytes_nil : IsValidUTF8Bytes [] := by
  rw [isValidUTF8Bytes_iff_exists_chars]
  exact ⟨[], rfl⟩

theorem isValidUTF8Bytes_utf8EncodeChar (c : Char) :
    IsValidUTF8Bytes (String.utf8EncodeChar c) := by
  rw [isValidUTF8Bytes_iff_exists_chars]
  exact ⟨[c], by simp⟩

theorem isValidUTF8Bytes_append {bs₁ bs₂ : List UInt8}
    (h₁ : IsValidUTF8Bytes bs₁) (h₂ : IsValidUTF8Bytes bs₂) :
    IsValidUTF8Bytes (bs₁ ++ bs₂) := by
  rw [isValidUTF8Bytes_iff_exists_chars] at h₁ h₂ ⊢
  rcases h₁ with ⟨cs₁, rfl⟩
  rcases h₂ with ⟨cs₂, rfl⟩
  exact ⟨cs₁ ++ cs₂, by simp [List.flatMap_append]⟩

theorem isValidUTF8Bytes_utf8EncodeChar_append_iff (c : Char) (bs : List UInt8) :
    IsValidUTF8Bytes (String.utf8EncodeChar c ++ bs) ↔ IsValidUTF8Bytes bs := by
  unfold IsValidUTF8Bytes
  rw [List.toByteArray_append, ← List.utf8Encode_singleton]
  exact ByteArray.isValidUTF8_utf8Encode_singleton_append_iff

/-! ### Table 1 (`tab:unicode`, `main.tex:222–246`): Single-Character Byte Ranges -/

/-- Valid 1-byte (ASCII) UTF-8 character (`U+0000..U+007F`). -/
def IsValid1Byte (b₁ : UInt8) : Prop :=
  b₁ ≤ 0x7F

/-- Valid 2-byte UTF-8 character (`U+0080..U+07FF`). -/
def IsValid2Byte (b₁ b₂ : UInt8) : Prop :=
  (0xC2 ≤ b₁ ∧ b₁ ≤ 0xDF) ∧ (0x80 ≤ b₂ ∧ b₂ ≤ 0xBF)

/-- Valid 3-byte UTF-8 character (`U+0800..U+D7FF` and `U+E000..U+FFFF`). -/
def IsValid3Byte (b₁ b₂ b₃ : UInt8) : Prop :=
  ((b₁ = 0xE0 ∧ 0xA0 ≤ b₂ ∧ b₂ ≤ 0xBF) ∨
    ((0xE1 ≤ b₁ ∧ b₁ ≤ 0xEC) ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0xBF) ∨
    (b₁ = 0xED ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0x9F) ∨
    ((0xEE ≤ b₁ ∧ b₁ ≤ 0xEF) ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0xBF)) ∧
  (0x80 ≤ b₃ ∧ b₃ ≤ 0xBF)

/-- Valid 4-byte UTF-8 character (`U+010000..U+10FFFF`). -/
def IsValid4Byte (b₁ b₂ b₃ b₄ : UInt8) : Prop :=
  ((b₁ = 0xF0 ∧ 0x90 ≤ b₂ ∧ b₂ ≤ 0xBF) ∨
    ((0xF1 ≤ b₁ ∧ b₁ ≤ 0xF3) ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0xBF) ∨
    (b₁ = 0xF4 ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0x8F)) ∧
  (0x80 ≤ b₃ ∧ b₃ ≤ 0xBF) ∧ (0x80 ≤ b₄ ∧ b₄ ≤ 0xBF)

/-- RFC 3629 single-character UTF-8 byte-range specification (Table 1, `tab:unicode`). -/
def IsValidUTF8CharBytes : List UInt8 → Prop
  | [b₁] => IsValid1Byte b₁
  | [b₁, b₂] => IsValid2Byte b₁ b₂
  | [b₁, b₂, b₃] => IsValid3Byte b₁ b₂ b₃
  | [b₁, b₂, b₃, b₄] => IsValid4Byte b₁ b₂ b₃ b₄
  | _ => False

theorem isValid1Byte_iff {b₁ : UInt8} : IsValid1Byte b₁ ↔ b₁ ≤ 0x7F :=
  Iff.rfl

theorem isValid2Byte_iff {b₁ b₂ : UInt8} :
    IsValid2Byte b₁ b₂ ↔ (0xC2 ≤ b₁ ∧ b₁ ≤ 0xDF) ∧ (0x80 ≤ b₂ ∧ b₂ ≤ 0xBF) :=
  Iff.rfl

theorem isValid3Byte_iff {b₁ b₂ b₃ : UInt8} :
    IsValid3Byte b₁ b₂ b₃ ↔
      ((b₁ = 0xE0 ∧ 0xA0 ≤ b₂ ∧ b₂ ≤ 0xBF) ∨
        ((0xE1 ≤ b₁ ∧ b₁ ≤ 0xEC) ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0xBF) ∨
        (b₁ = 0xED ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0x9F) ∨
        ((0xEE ≤ b₁ ∧ b₁ ≤ 0xEF) ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0xBF)) ∧
      (0x80 ≤ b₃ ∧ b₃ ≤ 0xBF) :=
  Iff.rfl

theorem isValid4Byte_iff {b₁ b₂ b₃ b₄ : UInt8} :
    IsValid4Byte b₁ b₂ b₃ b₄ ↔
      ((b₁ = 0xF0 ∧ 0x90 ≤ b₂ ∧ b₂ ≤ 0xBF) ∨
        ((0xF1 ≤ b₁ ∧ b₁ ≤ 0xF3) ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0xBF) ∨
        (b₁ = 0xF4 ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0x8F)) ∧
      (0x80 ≤ b₃ ∧ b₃ ≤ 0xBF) ∧ (0x80 ≤ b₄ ∧ b₄ ≤ 0xBF) :=
  Iff.rfl

@[simp]
theorem isValidUTF8CharBytes_nil_iff : IsValidUTF8CharBytes [] ↔ False :=
  Iff.rfl

@[simp]
theorem isValidUTF8CharBytes_singleton_iff {b₁ : UInt8} :
    IsValidUTF8CharBytes [b₁] ↔ IsValid1Byte b₁ :=
  Iff.rfl

@[simp]
theorem isValidUTF8CharBytes_pair_iff {b₁ b₂ : UInt8} :
    IsValidUTF8CharBytes [b₁, b₂] ↔ IsValid2Byte b₁ b₂ :=
  Iff.rfl

@[simp]
theorem isValidUTF8CharBytes_triple_iff {b₁ b₂ b₃ : UInt8} :
    IsValidUTF8CharBytes [b₁, b₂, b₃] ↔ IsValid3Byte b₁ b₂ b₃ :=
  Iff.rfl

@[simp]
theorem isValidUTF8CharBytes_quad_iff {b₁ b₂ b₃ b₄ : UInt8} :
    IsValidUTF8CharBytes [b₁, b₂, b₃, b₄] ↔ IsValid4Byte b₁ b₂ b₃ b₄ :=
  Iff.rfl

@[simp]
theorem isValidUTF8CharBytes_five_iff {b₁ b₂ b₃ b₄ b₅ : UInt8} {rest : List UInt8} :
    IsValidUTF8CharBytes (b₁ :: b₂ :: b₃ :: b₄ :: b₅ :: rest) ↔ False :=
  Iff.rfl

private theorem uint8_ofNat_eq_iff {n : Nat} (hn : n < 256) {b : UInt8} :
    UInt8.ofNat n = b ↔ n = b.toNat := by
  constructor
  · intro h
    have := congrArg UInt8.toNat h
    rw [UInt8.toNat_ofNat'] at this
    omega
  · intro h
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    omega

theorem isValid1Byte_iff_exists_char {b₁ : UInt8} :
    IsValid1Byte b₁ ↔ ∃ c : Char, String.utf8EncodeChar c = [b₁] := by
  constructor
  · intro h
    simp only [IsValid1Byte, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h
    have hv : b₁.toNat.isValidChar := by unfold Nat.isValidChar; omega
    refine ⟨Char.ofNatAux b₁.toNat hv, ?_⟩
    have hval : (Char.ofNatAux b₁.toNat hv).val.toNat = b₁.toNat := by simp [Char.ofNatAux]
    simp only [String.utf8EncodeChar, hval, h, ↓reduceIte, List.cons.injEq, and_true]
    exact (uint8_ofNat_eq_iff (by omega)).mpr rfl
  · rintro ⟨c, hc⟩
    have hlen : c.utf8Size = 1 := by
      have := congrArg List.length hc
      simpa [String.length_utf8EncodeChar] using this
    have hval : c.val.toNat ≤ 127 := Char.utf8Size_eq_one_iff.mp hlen
    simp only [String.utf8EncodeChar, hval, ↓reduceIte, List.cons.injEq, and_true] at hc
    have hb : c.val.toNat = b₁.toNat := (uint8_ofNat_eq_iff (by omega)).mp hc
    simp only [IsValid1Byte, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
    omega

theorem isValid2Byte_iff_exists_char {b₁ b₂ : UInt8} :
    IsValid2Byte b₁ b₂ ↔ ∃ c : Char, String.utf8EncodeChar c = [b₁, b₂] := by
  constructor
  · intro h
    simp only [IsValid2Byte, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h
    let n : Nat := (b₁.toNat - 192) * 64 + (b₂.toNat - 128)
    have hn_lo : 128 ≤ n := by omega
    have hn_hi : n ≤ 2047 := by omega
    have hv : n.isValidChar := by unfold Nat.isValidChar; omega
    refine ⟨Char.ofNatAux n hv, ?_⟩
    have hval : (Char.ofNatAux n hv).val.toNat = n := by simp [Char.ofNatAux]
    have hnot1 : ¬ n ≤ 127 := by omega
    simp only [String.utf8EncodeChar, hval, hnot1, hn_hi, ↓reduceIte, List.cons.injEq, and_true]
    exact ⟨(uint8_ofNat_eq_iff (by omega)).mpr (by omega),
      (uint8_ofNat_eq_iff (by omega)).mpr (by omega)⟩
  · rintro ⟨c, hc⟩
    have hlen : c.utf8Size = 2 := by
      have := congrArg List.length hc
      simpa [String.length_utf8EncodeChar] using this
    have ⟨hlo, hhi⟩ := Char.utf8Size_eq_two_iff.mp hlen
    have hlo' : 127 < c.val.toNat := hlo
    have hhi' : c.val.toNat ≤ 2047 := hhi
    have hnot1 : ¬ c.val.toNat ≤ 127 := by omega
    simp only [String.utf8EncodeChar, hnot1, hhi', ↓reduceIte, List.cons.injEq, and_true] at hc
    have hb₁ : c.val.toNat / 64 % 32 + 192 = b₁.toNat :=
      (uint8_ofNat_eq_iff (by omega)).mp hc.1
    have hb₂ : c.val.toNat % 64 + 128 = b₂.toNat :=
      (uint8_ofNat_eq_iff (by omega)).mp hc.2
    simp only [IsValid2Byte, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
    omega

theorem isValid3Byte_iff_exists_char {b₁ b₂ b₃ : UInt8} :
    IsValid3Byte b₁ b₂ b₃ ↔ ∃ c : Char, String.utf8EncodeChar c = [b₁, b₂, b₃] := by
  constructor
  · intro h
    simp only [IsValid3Byte, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat,
      ← UInt8.toNat_inj] at h
    let n : Nat := (b₁.toNat - 224) * 4096 + (b₂.toNat - 128) * 64 + (b₃.toNat - 128)
    have hn_lo : 2048 ≤ n := by omega
    have hn_hi : n ≤ 65535 := by omega
    have hv : n.isValidChar := by unfold Nat.isValidChar; omega
    refine ⟨Char.ofNatAux n hv, ?_⟩
    have hval : (Char.ofNatAux n hv).val.toNat = n := by simp [Char.ofNatAux]
    have hnot1 : ¬ n ≤ 127 := by omega
    have hnot2 : ¬ n ≤ 2047 := by omega
    simp only [String.utf8EncodeChar, hval, hnot1, hnot2, hn_hi, ↓reduceIte,
      List.cons.injEq, and_true]
    exact ⟨(uint8_ofNat_eq_iff (by omega)).mpr (by omega),
      (uint8_ofNat_eq_iff (by omega)).mpr (by omega),
      (uint8_ofNat_eq_iff (by omega)).mpr (by omega)⟩
  · rintro ⟨c, hc⟩
    have hlen : c.utf8Size = 3 := by
      have := congrArg List.length hc
      simpa [String.length_utf8EncodeChar] using this
    have ⟨hlo, hhi⟩ := Char.utf8Size_eq_three_iff.mp hlen
    have hlo' : 2047 < c.val.toNat := hlo
    have hhi' : c.val.toNat ≤ 65535 := hhi
    have hvalid : c.val.toNat < 55296 ∨ 57343 < c.val.toNat ∧ c.val.toNat < 1114112 := c.valid
    have hnot1 : ¬ c.val.toNat ≤ 127 := by omega
    have hnot2 : ¬ c.val.toNat ≤ 2047 := by omega
    simp only [String.utf8EncodeChar, hnot1, hnot2, hhi', ↓reduceIte,
      List.cons.injEq, and_true] at hc
    have hb₁ : c.val.toNat / 4096 % 16 + 224 = b₁.toNat :=
      (uint8_ofNat_eq_iff (by omega)).mp hc.1
    have hb₂ : c.val.toNat / 64 % 64 + 128 = b₂.toNat :=
      (uint8_ofNat_eq_iff (by omega)).mp hc.2.1
    have hb₃ : c.val.toNat % 64 + 128 = b₃.toNat :=
      (uint8_ofNat_eq_iff (by omega)).mp hc.2.2
    simp only [IsValid3Byte, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj]
    omega

theorem isValid4Byte_iff_exists_char {b₁ b₂ b₃ b₄ : UInt8} :
    IsValid4Byte b₁ b₂ b₃ b₄ ↔ ∃ c : Char, String.utf8EncodeChar c = [b₁, b₂, b₃, b₄] := by
  constructor
  · intro h
    simp only [IsValid4Byte, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat,
      ← UInt8.toNat_inj] at h
    let n : Nat :=
      (b₁.toNat - 240) * 262144 + (b₂.toNat - 128) * 4096 +
      (b₃.toNat - 128) * 64 + (b₄.toNat - 128)
    have hn_lo : 65536 ≤ n := by omega
    have hn_hi : n ≤ 1114111 := by omega
    have hv : n.isValidChar := by unfold Nat.isValidChar; omega
    refine ⟨Char.ofNatAux n hv, ?_⟩
    have hval : (Char.ofNatAux n hv).val.toNat = n := by simp [Char.ofNatAux]
    have hnot1 : ¬ n ≤ 127 := by omega
    have hnot2 : ¬ n ≤ 2047 := by omega
    have hnot3 : ¬ n ≤ 65535 := by omega
    simp only [String.utf8EncodeChar, hval, hnot1, hnot2, hnot3, ↓reduceIte,
      List.cons.injEq, and_true]
    exact ⟨(uint8_ofNat_eq_iff (by omega)).mpr (by omega),
      (uint8_ofNat_eq_iff (by omega)).mpr (by omega),
      (uint8_ofNat_eq_iff (by omega)).mpr (by omega),
      (uint8_ofNat_eq_iff (by omega)).mpr (by omega)⟩
  · rintro ⟨c, hc⟩
    have hlen : c.utf8Size = 4 := by
      have := congrArg List.length hc
      simpa [String.length_utf8EncodeChar] using this
    have hlo : 65535 < c.val.toNat := Char.utf8Size_eq_four_iff.mp hlen
    have hvalid : c.val.toNat < 55296 ∨ 57343 < c.val.toNat ∧ c.val.toNat < 1114112 := c.valid
    have hnot1 : ¬ c.val.toNat ≤ 127 := by omega
    have hnot2 : ¬ c.val.toNat ≤ 2047 := by omega
    have hnot3 : ¬ c.val.toNat ≤ 65535 := by omega
    simp only [String.utf8EncodeChar, hnot1, hnot2, hnot3, ↓reduceIte,
      List.cons.injEq, and_true] at hc
    have hb₁ : c.val.toNat / 262144 % 8 + 240 = b₁.toNat :=
      (uint8_ofNat_eq_iff (by omega)).mp hc.1
    have hb₂ : c.val.toNat / 4096 % 64 + 128 = b₂.toNat :=
      (uint8_ofNat_eq_iff (by omega)).mp hc.2.1
    have hb₃ : c.val.toNat / 64 % 64 + 128 = b₃.toNat :=
      (uint8_ofNat_eq_iff (by omega)).mp hc.2.2.1
    have hb₄ : c.val.toNat % 64 + 128 = b₄.toNat :=
      (uint8_ofNat_eq_iff (by omega)).mp hc.2.2.2
    simp only [IsValid4Byte, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj]
    omega

/-- Table 1 (`tab:unicode`, `main.tex:222–246`) characterizes the exact set of UTF-8 encodings
of valid Unicode characters. -/
theorem isValidUTF8CharBytes_iff_exists_char {bs : List UInt8} :
    IsValidUTF8CharBytes bs ↔ ∃ c : Char, bs = String.utf8EncodeChar c := by
  match bs with
  | [] =>
    simp only [IsValidUTF8CharBytes, false_iff, not_exists]
    intro c h
    exact String.utf8EncodeChar_ne_nil h.symm
  | [b₁] =>
    simpa [IsValidUTF8CharBytes, eq_comm] using isValid1Byte_iff_exists_char (b₁ := b₁)
  | [b₁, b₂] =>
    simpa [IsValidUTF8CharBytes, eq_comm] using isValid2Byte_iff_exists_char (b₁ := b₁) (b₂ := b₂)
  | [b₁, b₂, b₃] =>
    simpa [IsValidUTF8CharBytes, eq_comm] using
      isValid3Byte_iff_exists_char (b₁ := b₁) (b₂ := b₂) (b₃ := b₃)
  | [b₁, b₂, b₃, b₄] =>
    simpa [IsValidUTF8CharBytes, eq_comm] using
      isValid4Byte_iff_exists_char (b₁ := b₁) (b₂ := b₂) (b₃ := b₃) (b₄ := b₄)
  | _ :: _ :: _ :: _ :: _ :: _ =>
    simp only [IsValidUTF8CharBytes, false_iff, not_exists]
    intro c h
    have hlen := congrArg List.length h
    have hle := Char.utf8Size_le_four c
    rw [String.length_utf8EncodeChar] at hlen
    simp at hlen
    omega

/-! ### Section 3 Six Validation Rules (a)–(f) (`main.tex:287–338`) -/

/-- Decodes a structurally well-formed 1–4 byte UTF-8 sequence (enforcing rules (a) `< 5` header
bits, (b) exact continuation count, and (c) non-continuation leading byte) into its raw big-endian
payload code point, returning `none` for malformed byte sequences. -/
def decodeWellFormedCodePoint : List UInt8 → Option Nat
  | [b₁] =>
    if b₁ ≤ 0x7F then some b₁.toNat else none
  | [b₁, b₂] =>
    if 0xC0 ≤ b₁ ∧ b₁ ≤ 0xDF ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0xBF then
      some ((b₁.toNat - 0xC0) * 64 + (b₂.toNat - 0x80))
    else none
  | [b₁, b₂, b₃] =>
    if 0xE0 ≤ b₁ ∧ b₁ ≤ 0xEF ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0xBF ∧ 0x80 ≤ b₃ ∧ b₃ ≤ 0xBF then
      some ((b₁.toNat - 0xE0) * 4096 + (b₂.toNat - 0x80) * 64 + (b₃.toNat - 0x80))
    else none
  | [b₁, b₂, b₃, b₄] =>
    if 0xF0 ≤ b₁ ∧ b₁ ≤ 0xF7 ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0xBF ∧
        0x80 ≤ b₃ ∧ b₃ ≤ 0xBF ∧ 0x80 ≤ b₄ ∧ b₄ ≤ 0xBF then
      some ((b₁.toNat - 0xF0) * 262144 + (b₂.toNat - 0x80) * 4096 +
        (b₃.toNat - 0x80) * 64 + (b₄.toNat - 0x80))
    else none
  | _ => none

/-- Rule (d) Overlong (`main.tex:291`): minimal byte length for decoded code point `cp`. -/
def satisfiesRuleOverlong (len cp : Nat) : Prop :=
  len = 1 ∨ (len = 2 ∧ 0x7F < cp) ∨ (len = 3 ∧ 0x7FF < cp) ∨ (len = 4 ∧ 0xFFFF < cp)

/-- Rule (e) Too Large (`main.tex:292`): decoded code point is at most `U+10FFFF`. -/
def satisfiesRuleTooLarge (cp : Nat) : Prop :=
  cp ≤ 0x10FFFF

/-- Rule (f) Surrogate (`main.tex:293`): decoded code point is outside `U+D800..U+DFFF`. -/
def satisfiesRuleNotSurrogate (cp : Nat) : Prop :=
  ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDFFF)

/-- Equivalence between the Table 1 byte ranges (`tab:unicode`) and the six UTF-8 validation
rules (a)–(f) of Section 3 (`main.tex:287–295`). -/
theorem isValidUTF8CharBytes_iff_six_rules {bs : List UInt8} :
    IsValidUTF8CharBytes bs ↔
      ∃ cp, decodeWellFormedCodePoint bs = some cp ∧
        satisfiesRuleOverlong bs.length cp ∧
        satisfiesRuleTooLarge cp ∧
        satisfiesRuleNotSurrogate cp := by
  match bs with
  | [] => simp [IsValidUTF8CharBytes, decodeWellFormedCodePoint]
  | [b₁] =>
    simp only [IsValidUTF8CharBytes, IsValid1Byte, decodeWellFormedCodePoint, List.length_cons,
      List.length_nil, satisfiesRuleOverlong, satisfiesRuleTooLarge, satisfiesRuleNotSurrogate]
    by_cases h : b₁ ≤ 0x7F
    · simp only [h, ↓reduceIte, Option.some.injEq, exists_eq_left', true_or, true_and, true_iff]
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h
      omega
    · simp [h]
  | [b₁, b₂] =>
    simp only [IsValidUTF8CharBytes, IsValid2Byte, decodeWellFormedCodePoint, List.length_cons,
      List.length_nil, satisfiesRuleOverlong, satisfiesRuleTooLarge, satisfiesRuleNotSurrogate]
    constructor
    · intro h
      have hcond : 0xC0 ≤ b₁ ∧ b₁ ≤ 0xDF ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h ⊢
        omega
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h
      refine ⟨(b₁.toNat - 0xC0) * 64 + (b₂.toNat - 0x80), ?_,
        Or.inr (Or.inl ⟨trivial, by omega⟩), by omega, by omega⟩
      split_ifs
      rfl
    · rintro ⟨cp, hdec, hover, _, _⟩
      split_ifs at hdec with hcond
      rcases Option.some.inj hdec with rfl
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hcond ⊢
      omega
  | [b₁, b₂, b₃] =>
    simp only [IsValidUTF8CharBytes, IsValid3Byte, decodeWellFormedCodePoint, List.length_cons,
      List.length_nil, satisfiesRuleOverlong, satisfiesRuleTooLarge, satisfiesRuleNotSurrogate]
    constructor
    · intro h
      have hcond : 0xE0 ≤ b₁ ∧ b₁ ≤ 0xEF ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0xBF ∧ 0x80 ≤ b₃ ∧ b₃ ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h ⊢
        omega
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h
      refine ⟨(b₁.toNat - 0xE0) * 4096 + (b₂.toNat - 0x80) * 64 + (b₃.toNat - 0x80), ?_,
        Or.inr (Or.inr (Or.inl ⟨trivial, by omega⟩)), by omega, by omega⟩
      split_ifs
      rfl
    · rintro ⟨cp, hdec, hover, _, hsur⟩
      split_ifs at hdec with hcond
      rcases Option.some.inj hdec with rfl
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at hcond ⊢
      omega
  | [b₁, b₂, b₃, b₄] =>
    simp only [IsValidUTF8CharBytes, IsValid4Byte, decodeWellFormedCodePoint, List.length_cons,
      List.length_nil, satisfiesRuleOverlong, satisfiesRuleTooLarge, satisfiesRuleNotSurrogate]
    constructor
    · intro h
      have hcond : 0xF0 ≤ b₁ ∧ b₁ ≤ 0xF7 ∧ 0x80 ≤ b₂ ∧ b₂ ≤ 0xBF ∧
          0x80 ≤ b₃ ∧ b₃ ≤ 0xBF ∧ 0x80 ≤ b₄ ∧ b₄ ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h ⊢
        omega
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h
      refine ⟨(b₁.toNat - 0xF0) * 262144 + (b₂.toNat - 0x80) * 4096 +
          (b₃.toNat - 0x80) * 64 + (b₄.toNat - 0x80), ?_,
        Or.inr (Or.inr (Or.inr ⟨trivial, by omega⟩)), by omega, by omega⟩
      split_ifs
      rfl
    · rintro ⟨cp, hdec, hover, hlarge, _⟩
      split_ifs at hdec with hcond
      rcases Option.some.inj hdec with rfl
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at hcond ⊢
      omega
  | _ :: _ :: _ :: _ :: _ :: _ =>
    simp [IsValidUTF8CharBytes, decodeWellFormedCodePoint]

/-! ### Structural Lemmas: Character Splitting, Leading-Byte Boundaries, and ASCII Padding -/

/-- Every byte after index `0` in `String.utf8EncodeChar c` is a continuation byte, while index `0`
is never a continuation byte. -/
theorem utf8EncodeChar_byte_roles (c : Char) :
    ∀ i (hi : i < (String.utf8EncodeChar c).length),
      (i = 0 → isContinuationByte (String.utf8EncodeChar c)[i] = false) ∧
      (0 < i → isContinuationByte (String.utf8EncodeChar c)[i] = true) := by
  have hvalid : IsValidUTF8CharBytes (String.utf8EncodeChar c) :=
    isValidUTF8CharBytes_iff_exists_char.mpr ⟨c, rfl⟩
  match h : String.utf8EncodeChar c with
  | [] =>
    rw [h] at hvalid; exact False.elim hvalid
  | [b₁] =>
    rw [h] at hvalid
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    refine ⟨fun _ => ?_, fun hpos => by omega⟩
    rw [isContinuationByte_eq_false_iff]
    simp only [IsValidUTF8CharBytes, IsValid1Byte, List.getElem_cons_zero, UInt8.le_iff_toNat_le,
      UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hvalid ⊢
    omega
  | [b₁, b₂] =>
    rw [h] at hvalid
    intro i hi
    have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl
    · refine ⟨fun _ => ?_, fun hpos => by omega⟩
      rw [isContinuationByte_eq_false_iff]
      simp only [IsValidUTF8CharBytes, IsValid2Byte, List.getElem_cons_zero, UInt8.le_iff_toNat_le,
        UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hvalid ⊢
      omega
    · refine ⟨fun h0 => by omega, fun _ => ?_⟩
      rw [isContinuationByte_iff]
      simp only [IsValidUTF8CharBytes, IsValid2Byte, List.getElem_cons_succ, List.getElem_cons_zero,
        UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hvalid ⊢
      omega
  | [b₁, b₂, b₃] =>
    rw [h] at hvalid
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases this with rfl | rfl | rfl
    · refine ⟨fun _ => ?_, fun hpos => by omega⟩
      rw [isContinuationByte_eq_false_iff]
      simp only [IsValidUTF8CharBytes, IsValid3Byte, List.getElem_cons_zero, UInt8.le_iff_toNat_le,
        UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at hvalid ⊢
      omega
    · refine ⟨fun h0 => by omega, fun _ => ?_⟩
      rw [isContinuationByte_iff]
      simp only [IsValidUTF8CharBytes, IsValid3Byte, List.getElem_cons_succ, List.getElem_cons_zero,
        UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at hvalid ⊢
      omega
    · refine ⟨fun h0 => by omega, fun _ => ?_⟩
      rw [isContinuationByte_iff]
      simp only [IsValidUTF8CharBytes, IsValid3Byte, List.getElem_cons_succ, List.getElem_cons_zero,
        UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hvalid ⊢
      omega
  | [b₁, b₂, b₃, b₄] =>
    rw [h] at hvalid
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
    rcases this with rfl | rfl | rfl | rfl
    · refine ⟨fun _ => ?_, fun hpos => by omega⟩
      rw [isContinuationByte_eq_false_iff]
      simp only [IsValidUTF8CharBytes, IsValid4Byte, List.getElem_cons_zero, UInt8.le_iff_toNat_le,
        UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at hvalid ⊢
      omega
    · refine ⟨fun h0 => by omega, fun _ => ?_⟩
      rw [isContinuationByte_iff]
      simp only [IsValidUTF8CharBytes, IsValid4Byte, List.getElem_cons_succ, List.getElem_cons_zero,
        UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at hvalid ⊢
      omega
    · refine ⟨fun h0 => by omega, fun _ => ?_⟩
      rw [isContinuationByte_iff]
      simp only [IsValidUTF8CharBytes, IsValid4Byte, List.getElem_cons_succ, List.getElem_cons_zero,
        UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hvalid ⊢
      omega
    · refine ⟨fun h0 => by omega, fun _ => ?_⟩
      rw [isContinuationByte_iff]
      simp only [IsValidUTF8CharBytes, IsValid4Byte, List.getElem_cons_succ, List.getElem_cons_zero,
        UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hvalid ⊢
      omega
  | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [h] at hvalid; exact False.elim hvalid

/-- A nonempty valid UTF-8 byte sequence cannot begin with a continuation byte. -/
theorem isValidUTF8Bytes_cons_not_cont {b : UInt8} {bs : List UInt8}
    (h : IsValidUTF8Bytes (b :: bs)) : isContinuationByte b = false := by
  rw [isValidUTF8Bytes_iff_exists_chars] at h
  rcases h with ⟨cs, hcs⟩
  cases cs with
  | nil => simp at hcs
  | cons c cs' =>
    cases he : String.utf8EncodeChar c with
    | nil => exact absurd he String.utf8EncodeChar_ne_nil
    | cons b₀ rest =>
      simp only [List.flatMap_cons, he, List.cons_append, List.cons.injEq] at hcs
      rcases hcs with ⟨rfl, _⟩
      have hrole := (utf8EncodeChar_byte_roles c 0 (by rw [he]; simp)).1 rfl
      simpa [he] using hrole

/-- Splitting a valid UTF-8 sequence at a non-continuation boundary preserves UTF-8 validity on
both sides (`main.tex:449` and `main.tex:604`). -/
theorem isValidUTF8Bytes_append_of_leading_iff {bs₁ bs₂ : List UInt8}
    (hlead : ∀ b rest, bs₂ = b :: rest → isContinuationByte b = false) :
    IsValidUTF8Bytes (bs₁ ++ bs₂) ↔ IsValidUTF8Bytes bs₁ ∧ IsValidUTF8Bytes bs₂ := by
  constructor
  · intro h
    rw [isValidUTF8Bytes_iff_exists_chars] at h
    rcases h with ⟨cs, hcs⟩
    have key : ∀ (cs : List Char) (bs₁ bs₂ : List UInt8),
        (∀ b rest, bs₂ = b :: rest → isContinuationByte b = false) →
        bs₁ ++ bs₂ = cs.flatMap String.utf8EncodeChar →
        IsValidUTF8Bytes bs₁ ∧ IsValidUTF8Bytes bs₂ := by
      intro cs
      induction cs with
      | nil =>
        intro bs₁ bs₂ _ hEq
        simp only [List.flatMap_nil, List.append_eq_nil_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        exact ⟨isValidUTF8Bytes_nil, isValidUTF8Bytes_nil⟩
      | cons c cs' ih =>
        intro bs₁ bs₂ hl hEq
        simp only [List.flatMap_cons] at hEq
        rcases List.append_eq_append_iff.mp hEq with ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩
        · cases u with
          | nil =>
            simp only [List.append_nil, List.nil_append] at h1 h2
            refine ⟨h1 ▸ isValidUTF8Bytes_utf8EncodeChar c, ?_⟩
            rw [isValidUTF8Bytes_iff_exists_chars]
            exact ⟨cs', h2⟩
          | cons b rest =>
            cases bs₁ with
            | nil =>
              simp only [List.nil_append] at h1
              refine ⟨isValidUTF8Bytes_nil, ?_⟩
              rw [isValidUTF8Bytes_iff_exists_chars]
              exact ⟨c :: cs', by rw [List.flatMap_cons, h1, h2]⟩
            | cons a as =>
              exfalso
              have hcont_false : isContinuationByte b = false :=
                hl b (rest ++ cs'.flatMap String.utf8EncodeChar) h2
              have hidx : (a :: as).length < (String.utf8EncodeChar c).length := by
                rw [h1, List.length_append]
                simp
              have hpos : 0 < (a :: as).length := by simp
              have hcont_true := (utf8EncodeChar_byte_roles c (a :: as).length hidx).2 hpos
              have hget : (String.utf8EncodeChar c)[(a :: as).length]'hidx = b := by
                simp [h1]
              rw [hget] at hcont_true
              rw [hcont_false] at hcont_true
              cases hcont_true
        · have ⟨hu, h2v⟩ := ih u bs₂ hl h2.symm
          exact ⟨h1 ▸ isValidUTF8Bytes_append (isValidUTF8Bytes_utf8EncodeChar c) hu, h2v⟩
    exact key cs bs₁ bs₂ hlead hcs
  · rintro ⟨h₁, h₂⟩
    exact isValidUTF8Bytes_append h₁ h₂

/-- Any sequence consisting solely of ASCII bytes (`< 0x80`) is valid UTF-8. -/
theorem isValidUTF8Bytes_of_all_ascii {bs : List UInt8}
    (h : ∀ b ∈ bs, isAsciiByte b = true) : IsValidUTF8Bytes bs := by
  induction bs with
  | nil => exact isValidUTF8Bytes_nil
  | cons b rest ih =>
    have hb : IsValid1Byte b := by
      have hlt := isAsciiByte_iff.mp (h b (by simp))
      simp only [IsValid1Byte, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt,
        UInt8.toNat_ofNat] at hlt ⊢
      omega
    obtain ⟨c, hc⟩ := isValid1Byte_iff_exists_char.mp hb
    have hrest : IsValidUTF8Bytes rest := ih fun x hx => h x (by simp [hx])
    have heq : b :: rest = String.utf8EncodeChar c ++ rest := by simp [hc]
    rw [heq]
    exact isValidUTF8Bytes_append (isValidUTF8Bytes_utf8EncodeChar c) hrest

/-- Padding a byte sequence on the right with ASCII bytes (e.g. `0x00` bytes at the end of a
partial SIMD register, Section 6.3, `main.tex:604`) preserves UTF-8 validity. -/
theorem isValidUTF8Bytes_append_ascii_iff {bs pad : List UInt8}
    (hpad : ∀ b ∈ pad, isAsciiByte b = true) :
    IsValidUTF8Bytes (bs ++ pad) ↔ IsValidUTF8Bytes bs := by
  rw [isValidUTF8Bytes_append_of_leading_iff]
  · simp [isValidUTF8Bytes_of_all_ascii hpad]
  · intro b rest hEq
    subst hEq
    exact isAsciiByte_implies_not_cont (hpad b (by simp))

/-- Head-character decomposition of `IsValidUTF8Bytes`: a nonempty byte list is valid UTF-8
if and only if it begins with a valid 1-, 2-, 3-, or 4-byte UTF-8 character followed by a
valid UTF-8 tail. -/
theorem isValidUTF8Bytes_cons_iff {b : UInt8} {rest : List UInt8} :
    IsValidUTF8Bytes (b :: rest) ↔
      (IsValid1Byte b ∧ IsValidUTF8Bytes rest) ∨
      (∃ b₂ tail, rest = b₂ :: tail ∧ IsValid2Byte b b₂ ∧ IsValidUTF8Bytes tail) ∨
      (∃ b₂ b₃ tail, rest = b₂ :: b₃ :: tail ∧ IsValid3Byte b b₂ b₃ ∧ IsValidUTF8Bytes tail) ∨
      (∃ b₂ b₃ b₄ tail, rest = b₂ :: b₃ :: b₄ :: tail ∧
        IsValid4Byte b b₂ b₃ b₄ ∧ IsValidUTF8Bytes tail) := by
  constructor
  · intro h
    rw [isValidUTF8Bytes_iff_exists_chars] at h
    rcases h with ⟨cs, hcs⟩
    cases cs with
    | nil => simp at hcs
    | cons c cs' =>
      have hchar : IsValidUTF8CharBytes (String.utf8EncodeChar c) :=
        isValidUTF8CharBytes_iff_exists_char.mpr ⟨c, rfl⟩
      have htail : IsValidUTF8Bytes (cs'.flatMap String.utf8EncodeChar) :=
        isValidUTF8Bytes_iff_exists_chars.mpr ⟨cs', rfl⟩
      match he : String.utf8EncodeChar c with
      | [] => exact absurd he String.utf8EncodeChar_ne_nil
      | [b₁] =>
        rw [he] at hchar
        simp only [List.flatMap_cons, he, List.cons_append, List.nil_append,
          List.cons.injEq] at hcs
        rcases hcs with ⟨rfl, rfl⟩
        exact Or.inl ⟨hchar, htail⟩
      | [b₁, b₂] =>
        rw [he] at hchar
        simp only [List.flatMap_cons, he, List.cons_append, List.nil_append,
          List.cons.injEq] at hcs
        rcases hcs with ⟨rfl, rfl⟩
        exact Or.inr (Or.inl ⟨b₂, cs'.flatMap String.utf8EncodeChar, rfl, hchar, htail⟩)
      | [b₁, b₂, b₃] =>
        rw [he] at hchar
        simp only [List.flatMap_cons, he, List.cons_append, List.nil_append,
          List.cons.injEq] at hcs
        rcases hcs with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inl
          ⟨b₂, b₃, cs'.flatMap String.utf8EncodeChar, rfl, hchar, htail⟩))
      | [b₁, b₂, b₃, b₄] =>
        rw [he] at hchar
        simp only [List.flatMap_cons, he, List.cons_append, List.nil_append,
          List.cons.injEq] at hcs
        rcases hcs with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr
          ⟨b₂, b₃, b₄, cs'.flatMap String.utf8EncodeChar, rfl, hchar, htail⟩))
      | _ :: _ :: _ :: _ :: _ :: _ =>
        rw [he] at hchar; exact False.elim hchar
  · rintro (⟨h1, ht⟩ | ⟨b₂, tail, rfl, h2, ht⟩ | ⟨b₂, b₃, tail, rfl, h3, ht⟩ |
      ⟨b₂, b₃, b₄, tail, rfl, h4, ht⟩)
    · obtain ⟨c, hc⟩ := isValid1Byte_iff_exists_char.mp h1
      have heq : b :: rest = String.utf8EncodeChar c ++ rest := by simp [hc]
      rw [heq]
      exact isValidUTF8Bytes_append (isValidUTF8Bytes_utf8EncodeChar c) ht
    · obtain ⟨c, hc⟩ := isValid2Byte_iff_exists_char.mp h2
      have heq : b :: b₂ :: tail = String.utf8EncodeChar c ++ tail := by simp [hc]
      rw [heq]
      exact isValidUTF8Bytes_append (isValidUTF8Bytes_utf8EncodeChar c) ht
    · obtain ⟨c, hc⟩ := isValid3Byte_iff_exists_char.mp h3
      have heq : b :: b₂ :: b₃ :: tail = String.utf8EncodeChar c ++ tail := by simp [hc]
      rw [heq]
      exact isValidUTF8Bytes_append (isValidUTF8Bytes_utf8EncodeChar c) ht
    · obtain ⟨c, hc⟩ := isValid4Byte_iff_exists_char.mp h4
      have heq : b :: b₂ :: b₃ :: b₄ :: tail = String.utf8EncodeChar c ++ tail := by simp [hc]
      rw [heq]
      exact isValidUTF8Bytes_append (isValidUTF8Bytes_utf8EncodeChar c) ht

/-! ### Section 2 Normalization and Sortability (`main.tex:273–278`) -/

/-- UTF-8 normalization (`main.tex:275`): two Unicode character sequences have identical UTF-8
byte encodings if and only if they are identical character sequences. -/
theorem utf8Encode_injective {s₁ s₂ : List Char} :
    s₁.utf8Encode = s₂.utf8Encode ↔ s₁ = s₂ := by
  constructor
  · intro h
    have hdec := congrArg ByteArray.utf8Decode? h
    rw [List.utf8Decode?_utf8Encode, List.utf8Decode?_utf8Encode] at hdec
    have harr := Option.some.inj hdec
    simpa using congrArg Array.toList harr
  · rintro rfl; rfl

/-- UTF-8 encodes each character as a prefix-free code: no encoding of a character is a strict
prefix of another, and distinct characters differ at their first differing byte in the exact
same order as their Unicode scalar values. -/
private theorem utf8EncodeChar_lex_append {c₁ c₂ : Char} {r₁ r₂ : List UInt8}
    (hlt : c₁ < c₂) :
    List.Lex (· < ·) (String.utf8EncodeChar c₁ ++ r₁) (String.utf8EncodeChar c₂ ++ r₂) := by
  have hchar : String.utf8EncodeChar c₁ < String.utf8EncodeChar c₂ :=
    String.utf8EncodeChar_lt_utf8EncodeChar_iff.mpr hlt
  have hnotpref : ¬ (String.utf8EncodeChar c₁ <+: String.utf8EncodeChar c₂) := by
    rintro ⟨t, ht⟩
    have hbyte : [c₁].utf8Encode ++ t.toByteArray = [c₂].utf8Encode := by
      rw [List.utf8Encode_singleton, List.utf8Encode_singleton, ← List.toByteArray_append, ht]
    have hp := List.isPrefix_of_utf8Encode_append_eq_utf8Encode t.toByteArray hbyte
    rcases hp with ⟨u, hu⟩
    cases u with
    | nil =>
      simp only [List.append_nil, List.cons.injEq, and_true] at hu
      subst hu
      exact Nat.lt_irrefl _ hlt
    | cons x xs =>
      simp at hu
  have aux : ∀ (a b r₁ r₂ : List UInt8),
      a < b → ¬ (a <+: b) → List.Lex (· < ·) (a ++ r₁) (b ++ r₂) := by
    intro a
    induction a with
    | nil =>
      intro b _ _ _ hnp
      exact absurd List.nil_prefix hnp
    | cons x xs ih =>
      intro b r₁ r₂ hlt' hnp
      cases b with
      | nil =>
        cases hlt'
      | cons y ys =>
        cases hlt' with
        | rel hxy =>
          exact List.Lex.rel hxy
        | cons hrest =>
          apply List.Lex.cons
          apply ih ys r₁ r₂ hrest
          intro hp
          exact hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
  exact aux (String.utf8EncodeChar c₁) (String.utf8EncodeChar c₂) r₁ r₂ hchar hnotpref

/-- UTF-8 byte-for-byte sortability (`main.tex:275`): a Unicode string is lexicographically
smaller than another if and only if its UTF-8 byte sequence is lexicographically smaller
under unsigned byte comparison. -/
theorem utf8Encode_lex_iff (s₁ s₂ : List Char) :
    List.Lex (· < ·) s₁ s₂ ↔
      List.Lex (· < ·) (s₁.flatMap String.utf8EncodeChar) (s₂.flatMap String.utf8EncodeChar) := by
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil => simp
    | cons c cs =>
      simp only [List.flatMap_nil, List.flatMap_cons]
      cases he : String.utf8EncodeChar c with
      | nil => exact absurd he String.utf8EncodeChar_ne_nil
      | cons b rest => simp
  | cons c₁ cs₁ ih =>
    cases s₂ with
    | nil =>
      simp only [List.flatMap_nil, List.flatMap_cons]
      cases he : String.utf8EncodeChar c₁ with
      | nil => exact absurd he String.utf8EncodeChar_ne_nil
      | cons b rest => simp
    | cons c₂ cs₂ =>
      simp only [List.flatMap_cons]
      rcases Nat.lt_trichotomy c₁.val.toNat c₂.val.toNat with hlt | heq | hgt
      · have hlt' : c₁ < c₂ := hlt
        constructor
        · intro _; exact utf8EncodeChar_lex_append hlt'
        · intro _; exact List.Lex.rel hlt'
      · have hc : c₁ = c₂ := Char.ext (UInt32.toNat_inj.mp heq)
        subst hc
        have hsame : ∀ (p a b : List UInt8),
            List.Lex (· < ·) (p ++ a) (p ++ b) ↔ List.Lex (· < ·) a b := by
          intro p a b
          induction p with
          | nil => simp
          | cons x xs ihp =>
            constructor
            · intro h
              cases h with
              | rel hxx =>
                rw [UInt8.lt_iff_toNat_lt] at hxx
                omega
              | cons hrest => exact ihp.mp hrest
            · intro h
              exact List.Lex.cons (ihp.mpr h)
        rw [hsame, ← ih cs₂]
        constructor
        · intro h
          cases h with
          | rel hcc => exact absurd hcc (Nat.lt_irrefl _)
          | cons hrest => exact hrest
        · intro h
          exact List.Lex.cons h
      · have hgt' : c₂ < c₁ := hgt
        constructor
        · intro h
          cases h with
          | rel hlt => exact absurd hlt (Nat.lt_asymm hgt)
          | cons _ => exact absurd rfl (Nat.ne_of_gt hgt)
        · intro h
          have hrev := utf8EncodeChar_lex_append (r₁ := cs₂.flatMap String.utf8EncodeChar)
            (r₂ := cs₁.flatMap String.utf8EncodeChar) hgt'
          exfalso
          have hasym : ∀ (a b : List UInt8),
              List.Lex (· < ·) a b → List.Lex (· < ·) b a → False := by
            intro a
            induction a with
            | nil =>
              intro b _ hba
              cases hba
            | cons x xs iha =>
              intro b hab hba
              cases b with
              | nil => cases hab
              | cons y ys =>
                cases hab with
                | rel hxy =>
                  cases hba with
                  | rel hyx =>
                    rw [UInt8.lt_iff_toNat_lt] at hxy hyx
                    omega
                  | cons _ =>
                    rw [UInt8.lt_iff_toNat_lt] at hxy
                    omega
                | cons hrest =>
                  cases hba with
                  | rel hyx =>
                    rw [UInt8.lt_iff_toNat_lt] at hyx
                    omega
                  | cons hrest' => exact iha ys hrest hrest'
          exact hasym _ _ h hrev

/-! ### Verified Examples from Sections 2–3 (Tables 2, 3, 4 & BOM) -/

/-- The UTF-8 Byte Order Mark `0xEF 0xBB 0xBF` (`U+FEFF`) is valid UTF-8 (`main.tex:219`). -/
theorem bom_isValidUTF8Bytes : IsValidUTF8Bytes [0xEF, 0xBB, 0xBF] := by
  rw [isValidUTF8Bytes_iff_validateUTF8]; decide

/-- Table 2 (`tab:utfexample`, `main.tex:254–268`): ASCII `'9'` (`U+0039`), 2-byte `U+00A3`,
3-byte `U+93E1`, and 4-byte `U+1F600` encodings are valid UTF-8. -/
theorem table2_examples_valid :
    IsValidUTF8Bytes [0x39] ∧
    IsValidUTF8Bytes [0xC2, 0xA3] ∧
    IsValidUTF8Bytes [0xE9, 0x8F, 0xA1] ∧
    IsValidUTF8Bytes [0xF0, 0x9F, 0x98, 0x80] := by
  simp only [isValidUTF8Bytes_iff_validateUTF8]; decide

/-- Table 3 (`table:malformedbytesequenceexamples`, `main.tex:308–311`): Too Long, Too Short,
and 5-byte sequences are invalid UTF-8. -/
theorem table3_malformed_invalid :
    ¬ IsValidUTF8Bytes [0x39, 0x80] ∧
    ¬ IsValidUTF8Bytes [0xE9, 0x8F, 0x39] ∧
    ¬ IsValidUTF8Bytes [0xFA, 0x90, 0x90, 0x80, 0x80] := by
  simp only [isValidUTF8Bytes_iff_validateUTF8]; decide

/-- Table 4 (`table:invalidunicodecharacterexamples`, `main.tex:327–328`) and overlong `'a'`
(`main.tex:337`): surrogate `U+DE00`, too-large `U+110000`, and 3-byte overlong `'a'` are invalid
UTF-8. -/
theorem table4_and_overlong_invalid :
    ¬ IsValidUTF8Bytes [0xED, 0xB8, 0x80] ∧
    ¬ IsValidUTF8Bytes [0xF4, 0x90, 0x80, 0x80] ∧
    ¬ IsValidUTF8Bytes [0xE0, 0x81, 0xA1] := by
  simp only [isValidUTF8Bytes_iff_validateUTF8]; decide

end Papers.arxiv_2010_03090

end
