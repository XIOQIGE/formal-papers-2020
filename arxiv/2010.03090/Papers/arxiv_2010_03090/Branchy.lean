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
# Branchy Range Validator and `branchy-ascii` Optimization

Formalizes Section 4 (*Branchy Range Validator*, Algorithm 1 `algo:branchvalidation`,
`main.tex:339–391`) of John Keiser and Daniel Lemire,
*"Validating UTF-8 In Less Than One Instruction Per Byte"* (`arXiv:2010.03090`).

## Main definitions

- `branchyValidatePrinted`: literal transcription of printed Algorithm 1 (`main.tex:348–385`),
  retaining the printed `0x80..0x9F` rejection range on `0xF0` (`main.tex:369`) and
  `0xA0..0xBF` rejection range on `0xF4` (`main.tex:376`).
- `branchyStep`, `branchyValidate`: the repaired Branchy Range Validator using the RFC 3629 /
  Table 1 / Table 5 4-byte continuation ranges (`0x80..0x8F` rejected on `0xF0`;
  `0x90..0xBF` rejected on `0xF4`).
- `packWord8`, `asciiMask64`, `isAsciiWord8`, `isAsciiWord16`, `branchyAsciiValidate`:
  the 8-byte and 16-byte masked ASCII fast path (`branchy-ascii`, `main.tex:387–391`).

## Main results

- `branchyValidatePrinted_rejects_valid_u10000`,
  `branchyValidatePrinted_rejects_valid_smiley`,
  `branchyValidatePrinted_accepts_invalid_u110000`: concrete counterexamples documenting the
  printed Algorithm 1 4-byte range discrepancy (`main.tex:369,376`).
- `branchyValidate_eq_true_iff`: exact soundness and completeness of `branchyValidate`
  against `IsValidUTF8Bytes`.
- `isAsciiWord8_eq_true_iff`, `isAsciiWord16_eq_true_iff`: bit-exact correctness of the
  `0x8080808080808080` 8-byte and 16-byte ASCII register masks.
- `branchyAsciiValidate_eq_true_iff`: exact soundness and completeness of `branchy-ascii`.
-/

public section

namespace Papers.arxiv_2010_03090

/-! ### Literal Printed Algorithm 1 (`algo:branchvalidation`, `main.tex:348–385`) -/

/-- Literal formalization of Algorithm 1 (`algo:branchvalidation`, `main.tex:348–385`),
preserving the printed 4-byte `c₁` bounds at `main.tex:369` (`0x80..0x9F` rejected for `0xF0`)
and `main.tex:376` (`0xA0..0xBF` rejected for `0xF4`). -/
def branchyValidatePrinted : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    if b ≤ 0x7F then
      branchyValidatePrinted rest
    else if 0xC2 ≤ b ∧ b ≤ 0xDF then
      match rest with
      | c₁ :: tail => isContinuationByte c₁ && branchyValidatePrinted tail
      | _ => false
    else if b == 0xE0 then
      match rest with
      | c₁ :: c₂ :: tail =>
        isContinuationByte c₁ && isContinuationByte c₂ &&
          !(0x80 ≤ c₁ && c₁ ≤ 0x9F) && branchyValidatePrinted tail
      | _ => false
    else if b == 0xED then
      match rest with
      | c₁ :: c₂ :: tail =>
        isContinuationByte c₁ && isContinuationByte c₂ &&
          !(0xA0 ≤ c₁ && c₁ ≤ 0xBF) && branchyValidatePrinted tail
      | _ => false
    else if (0xE1 ≤ b ∧ b ≤ 0xEC) ∨ (0xEE ≤ b ∧ b ≤ 0xEF) then
      match rest with
      | c₁ :: c₂ :: tail =>
        isContinuationByte c₁ && isContinuationByte c₂ && branchyValidatePrinted tail
      | _ => false
    else if b == 0xF0 then
      match rest with
      | c₁ :: c₂ :: c₃ :: tail =>
        isContinuationByte c₁ && isContinuationByte c₂ && isContinuationByte c₃ &&
          !(0x80 ≤ c₁ && c₁ ≤ 0x9F) && branchyValidatePrinted tail
      | _ => false
    else if 0xF1 ≤ b ∧ b ≤ 0xF3 then
      match rest with
      | c₁ :: c₂ :: c₃ :: tail =>
        isContinuationByte c₁ && isContinuationByte c₂ && isContinuationByte c₃ &&
          branchyValidatePrinted tail
      | _ => false
    else if b == 0xF4 then
      match rest with
      | c₁ :: c₂ :: c₃ :: tail =>
        isContinuationByte c₁ && isContinuationByte c₂ && isContinuationByte c₃ &&
          !(0xA0 ≤ c₁ && c₁ ≤ 0xBF) && branchyValidatePrinted tail
      | _ => false
    else
      false

/-- Counterexample to printed Algorithm 1 (`main.tex:369`): the valid 4-byte UTF-8 character
`U+010000` (`0xF0 0x90 0x80 0x80`, Table 1) is rejected by the printed `0x80..0x9F` bound. -/
theorem branchyValidatePrinted_rejects_valid_u10000 :
    IsValidUTF8Bytes [0xF0, 0x90, 0x80, 0x80] ∧
      branchyValidatePrinted [0xF0, 0x90, 0x80, 0x80] = false := by
  constructor
  · rw [isValidUTF8Bytes_iff_validateUTF8]; decide
  · decide

/-- Counterexample to printed Algorithm 1 (`main.tex:369`): the paper's own Table 2 emoji
example `U+1F600` (`0xF0 0x9F 0x98 0x80`) is valid UTF-8 yet rejected by printed Algorithm 1. -/
theorem branchyValidatePrinted_rejects_valid_smiley :
    IsValidUTF8Bytes [0xF0, 0x9F, 0x98, 0x80] ∧
      branchyValidatePrinted [0xF0, 0x9F, 0x98, 0x80] = false := by
  constructor
  · rw [isValidUTF8Bytes_iff_validateUTF8]; decide
  · decide

/-- Counterexample to printed Algorithm 1 (`main.tex:376`): the paper's own Table 4 Too-Large
example `U+110000` (`0xF4 0x90 0x80 0x80`) is invalid UTF-8 yet accepted by printed
Algorithm 1 because only `c₁ ∈ 0xA0..0xBF` is rejected instead of `0x90..0xBF`. -/
theorem branchyValidatePrinted_accepts_invalid_u110000 :
    ¬ IsValidUTF8Bytes [0xF4, 0x90, 0x80, 0x80] ∧
      branchyValidatePrinted [0xF4, 0x90, 0x80, 0x80] = true := by
  constructor
  · rw [isValidUTF8Bytes_iff_validateUTF8]; decide
  · decide

/-! ### Repaired Branchy Range Validator (`algo:branchvalidation`, Sharp RFC 3629 Ranges) -/

/-- Single character iteration of the repaired Branchy Range Validator (Algorithm 1 with exact
Table 1 / Table 5 4-byte bounds: `c₁ ∈ 0x80..0x8F` rejected on `0xF0`, and `c₁ ∈ 0x90..0xBF`
rejected on `0xF4`). Returns `some tail` on a valid leading character and `none` on error. -/
def branchyStep : List UInt8 → Option (List UInt8)
  | [] => none
  | b :: rest =>
    if b ≤ 0x7F then
      some rest
    else if 0xC2 ≤ b ∧ b ≤ 0xDF then
      match rest with
      | c₁ :: tail => if isContinuationByte c₁ then some tail else none
      | _ => none
    else if b == 0xE0 then
      match rest with
      | c₁ :: c₂ :: tail =>
        if isContinuationByte c₁ && isContinuationByte c₂ && !(0x80 ≤ c₁ && c₁ ≤ 0x9F) then
          some tail
        else none
      | _ => none
    else if b == 0xED then
      match rest with
      | c₁ :: c₂ :: tail =>
        if isContinuationByte c₁ && isContinuationByte c₂ && !(0xA0 ≤ c₁ && c₁ ≤ 0xBF) then
          some tail
        else none
      | _ => none
    else if (0xE1 ≤ b ∧ b ≤ 0xEC) ∨ (0xEE ≤ b ∧ b ≤ 0xEF) then
      match rest with
      | c₁ :: c₂ :: tail =>
        if isContinuationByte c₁ && isContinuationByte c₂ then some tail else none
      | _ => none
    else if b == 0xF0 then
      match rest with
      | c₁ :: c₂ :: c₃ :: tail =>
        if isContinuationByte c₁ && isContinuationByte c₂ && isContinuationByte c₃ &&
            !(0x80 ≤ c₁ && c₁ ≤ 0x8F) then
          some tail
        else none
      | _ => none
    else if 0xF1 ≤ b ∧ b ≤ 0xF3 then
      match rest with
      | c₁ :: c₂ :: c₃ :: tail =>
        if isContinuationByte c₁ && isContinuationByte c₂ && isContinuationByte c₃ then
          some tail
        else none
      | _ => none
    else if b == 0xF4 then
      match rest with
      | c₁ :: c₂ :: c₃ :: tail =>
        if isContinuationByte c₁ && isContinuationByte c₂ && isContinuationByte c₃ &&
            !(0x90 ≤ c₁ && c₁ ≤ 0xBF) then
          some tail
        else none
      | _ => none
    else
      none

private theorem branchyStep_length_lt {bs tail : List UInt8}
    (h : branchyStep bs = some tail) : tail.length < bs.length := by
  cases bs with
  | nil => simp [branchyStep] at h
  | cons b rest =>
    simp only [branchyStep] at h
    split_ifs at h
    · cases Option.some.inj h; simp
    · cases rest with
      | nil => cases h
      | cons c₁ t =>
        dsimp only at h; split_ifs at h
        cases Option.some.inj h; simp only [List.length_cons]; omega
    · cases rest with
      | nil => cases h
      | cons c₁ t₁ =>
        cases t₁ with
        | nil => cases h
        | cons c₂ t =>
          dsimp only at h; split_ifs at h
          cases Option.some.inj h; simp only [List.length_cons]; omega
    · cases rest with
      | nil => cases h
      | cons c₁ t₁ =>
        cases t₁ with
        | nil => cases h
        | cons c₂ t =>
          dsimp only at h; split_ifs at h
          cases Option.some.inj h; simp only [List.length_cons]; omega
    · cases rest with
      | nil => cases h
      | cons c₁ t₁ =>
        cases t₁ with
        | nil => cases h
        | cons c₂ t =>
          dsimp only at h; split_ifs at h
          cases Option.some.inj h; simp only [List.length_cons]; omega
    · cases rest with
      | nil => cases h
      | cons c₁ t₁ =>
        cases t₁ with
        | nil => cases h
        | cons c₂ t₂ =>
          cases t₂ with
          | nil => cases h
          | cons c₃ t =>
            dsimp only at h; split_ifs at h
            cases Option.some.inj h; simp only [List.length_cons]; omega
    · cases rest with
      | nil => cases h
      | cons c₁ t₁ =>
        cases t₁ with
        | nil => cases h
        | cons c₂ t₂ =>
          cases t₂ with
          | nil => cases h
          | cons c₃ t =>
            dsimp only at h; split_ifs at h
            cases Option.some.inj h; simp only [List.length_cons]; omega
    · cases rest with
      | nil => cases h
      | cons c₁ t₁ =>
        cases t₁ with
        | nil => cases h
        | cons c₂ t₂ =>
          cases t₂ with
          | nil => cases h
          | cons c₃ t =>
            dsimp only at h; split_ifs at h
            cases Option.some.inj h; simp only [List.length_cons]; omega

/-- Exact characterization of `branchyStep`: it consumes a valid 1–4 byte UTF-8 character prefix
from `bs` if and only if one exists. -/
theorem branchyStep_eq_some_iff {bs tail : List UInt8} :
    branchyStep bs = some tail ↔
      ∃ pref, bs = pref ++ tail ∧ IsValidUTF8CharBytes pref := by
  cases bs with
  | nil =>
    simp only [branchyStep, reduceCtorEq, false_iff, not_exists, not_and]
    intro pref h
    rcases List.append_eq_nil_iff.mp h.symm with ⟨rfl, _⟩
    exact isValidUTF8CharBytes_nil_iff.mp
  | cons b rest =>
    constructor
    · intro h
      simp only [branchyStep] at h
      split_ifs at h with h1 h2 hE0 hED h3o hF0 h4o hF4
      · rcases Option.some.inj h with rfl
        exact ⟨[b], rfl, isValidUTF8CharBytes_singleton_iff.mpr (isValid1Byte_iff.mpr h1)⟩
      · cases rest with
        | nil => cases h
        | cons c₁ t =>
          dsimp only at h; split_ifs at h with hc₁
          rcases Option.some.inj h with rfl
          exact ⟨[b, c₁], rfl,
            isValidUTF8CharBytes_pair_iff.mpr
              (isValid2Byte_iff.mpr ⟨h2, isContinuationByte_iff.mp hc₁⟩)⟩
      · have hb : b = 0xE0 := beq_iff_eq.mp hE0
        subst hb
        cases rest with
        | nil => cases h
        | cons c₁ t₁ =>
          cases t₁ with
          | nil => cases h
          | cons c₂ t =>
            dsimp only at h; split_ifs at h with hc
            rcases Option.some.inj h with rfl
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              decide_eq_false_iff_not, isContinuationByte_iff] at hc
            refine ⟨[0xE0, c₁, c₂], rfl,
              isValidUTF8CharBytes_triple_iff.mpr
                (isValid3Byte_iff.mpr ⟨Or.inl ⟨rfl, ?_, hc.1.1.2⟩, hc.1.2⟩)⟩
            simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hc ⊢; omega
      · have hb : b = 0xED := beq_iff_eq.mp hED
        subst hb
        cases rest with
        | nil => cases h
        | cons c₁ t₁ =>
          cases t₁ with
          | nil => cases h
          | cons c₂ t =>
            dsimp only at h; split_ifs at h with hc
            rcases Option.some.inj h with rfl
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              decide_eq_false_iff_not, isContinuationByte_iff] at hc
            refine ⟨[0xED, c₁, c₂], rfl,
              isValidUTF8CharBytes_triple_iff.mpr
                (isValid3Byte_iff.mpr ⟨Or.inr (Or.inr (Or.inl ⟨rfl, hc.1.1.1, ?_⟩)), hc.1.2⟩)⟩
            simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hc ⊢; omega
      · cases rest with
        | nil => cases h
        | cons c₁ t₁ =>
          cases t₁ with
          | nil => cases h
          | cons c₂ t =>
            dsimp only at h; split_ifs at h with hc
            rcases Option.some.inj h with rfl
            simp only [Bool.and_eq_true, isContinuationByte_iff] at hc
            refine ⟨[b, c₁, c₂], rfl,
              isValidUTF8CharBytes_triple_iff.mpr (isValid3Byte_iff.mpr ⟨?_, hc.2⟩)⟩
            rcases h3o with hEC | hEF
            · exact Or.inr (Or.inl ⟨hEC, hc.1⟩)
            · exact Or.inr (Or.inr (Or.inr ⟨hEF, hc.1⟩))
      · have hb : b = 0xF0 := beq_iff_eq.mp hF0
        subst hb
        cases rest with
        | nil => cases h
        | cons c₁ t₁ =>
          cases t₁ with
          | nil => cases h
          | cons c₂ t₂ =>
            cases t₂ with
            | nil => cases h
            | cons c₃ t =>
              dsimp only at h; split_ifs at h with hc
              rcases Option.some.inj h with rfl
              simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
                decide_eq_false_iff_not, isContinuationByte_iff] at hc
              refine ⟨[0xF0, c₁, c₂, c₃], rfl,
                isValidUTF8CharBytes_quad_iff.mpr
                  (isValid4Byte_iff.mpr ⟨Or.inl ⟨rfl, ?_, hc.1.1.1.2⟩, hc.1.1.2, hc.1.2⟩)⟩
              simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hc ⊢; omega
      · cases rest with
        | nil => cases h
        | cons c₁ t₁ =>
          cases t₁ with
          | nil => cases h
          | cons c₂ t₂ =>
            cases t₂ with
            | nil => cases h
            | cons c₃ t =>
              dsimp only at h; split_ifs at h with hc
              rcases Option.some.inj h with rfl
              simp only [Bool.and_eq_true, isContinuationByte_iff] at hc
              exact ⟨[b, c₁, c₂, c₃], rfl,
                isValidUTF8CharBytes_quad_iff.mpr
                  (isValid4Byte_iff.mpr ⟨Or.inr (Or.inl ⟨h4o, hc.1.1⟩), hc.1.2, hc.2⟩)⟩
      · have hb : b = 0xF4 := beq_iff_eq.mp hF4
        subst hb
        cases rest with
        | nil => cases h
        | cons c₁ t₁ =>
          cases t₁ with
          | nil => cases h
          | cons c₂ t₂ =>
            cases t₂ with
            | nil => cases h
            | cons c₃ t =>
              dsimp only at h; split_ifs at h with hc
              rcases Option.some.inj h with rfl
              simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
                decide_eq_false_iff_not, isContinuationByte_iff] at hc
              refine ⟨[0xF4, c₁, c₂, c₃], rfl,
                isValidUTF8CharBytes_quad_iff.mpr
                  (isValid4Byte_iff.mpr
                    ⟨Or.inr (Or.inr ⟨rfl, hc.1.1.1.1, ?_⟩), hc.1.1.2, hc.1.2⟩)⟩
              simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hc ⊢; omega
    · rintro ⟨pref, heq, hchar⟩
      match pref with
      | [] =>
        simp only [isValidUTF8CharBytes_nil_iff] at hchar
      | [b₁] =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have h1 : b ≤ 0x7F := isValid1Byte_iff.mp (isValidUTF8CharBytes_singleton_iff.mp hchar)
        simp only [branchyStep, h1, ↓reduceIte]
      | [b₁, c₁] =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have h2 := isValid2Byte_iff.mp (isValidUTF8CharBytes_pair_iff.mp hchar)
        have hnot1 : ¬ b ≤ 0x7F := by
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2 ⊢; omega
        have hc₁ : isContinuationByte c₁ = true := isContinuationByte_iff.mpr h2.2
        simp only [branchyStep, hnot1, h2.1, hc₁, and_self, ↓reduceIte]
      | [b₁, c₁, c₂] =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        rcases isValid3Byte_iff.mp (isValidUTF8CharBytes_triple_iff.mp hchar) with ⟨h12, hc₂⟩
        have hc₂' : isContinuationByte c₂ = true := isContinuationByte_iff.mpr hc₂
        rcases h12 with ⟨rfl, h2l, h2u⟩ | ⟨hEC, hc₁⟩ | ⟨rfl, h2l, h2u⟩ | ⟨hEF, hc₁⟩
        · have hc₁' : isContinuationByte c₁ = true := by
            rw [isContinuationByte_iff]
            simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2l h2u ⊢; omega
          have hnotr : (decide (0x80 ≤ c₁) && decide (c₁ ≤ 0x9F)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt8.le_iff_toNat_le,
              UInt8.toNat_ofNat] at h2l ⊢
            omega
          simp [branchyStep, hc₁', hc₂', hnotr]
        · have hnot1 : ¬ b ≤ 0x7F := by
            simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hEC ⊢; omega
          have hnot2 : ¬ (0xC2 ≤ b ∧ b ≤ 0xDF) := by
            simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hEC ⊢; omega
          have hneE0 : (b == 0xE0) = false := by
            rw [beq_eq_false_iff_ne]
            intro h; subst h; simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hEC; omega
          have hneED : (b == 0xED) = false := by
            rw [beq_eq_false_iff_ne]
            intro h; subst h; simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hEC; omega
          have h3o : (0xE1 ≤ b ∧ b ≤ 0xEC) ∨ (0xEE ≤ b ∧ b ≤ 0xEF) := Or.inl hEC
          simp [branchyStep, hnot1, hnot2, hneE0, hneED, h3o, isContinuationByte_iff.mpr hc₁, hc₂']
        · have hc₁' : isContinuationByte c₁ = true := by
            rw [isContinuationByte_iff]
            simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2l h2u ⊢; omega
          have hnotr : (decide (0xA0 ≤ c₁) && decide (c₁ ≤ 0xBF)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt8.le_iff_toNat_le,
              UInt8.toNat_ofNat] at h2u ⊢
            omega
          simp [branchyStep, hc₁', hc₂', hnotr]
        · have hnot1 : ¬ b ≤ 0x7F := by
            simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hEF ⊢; omega
          have hnot2 : ¬ (0xC2 ≤ b ∧ b ≤ 0xDF) := by
            simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hEF ⊢; omega
          have hneE0 : (b == 0xE0) = false := by
            rw [beq_eq_false_iff_ne]
            intro h; subst h; simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hEF; omega
          have hneED : (b == 0xED) = false := by
            rw [beq_eq_false_iff_ne]
            intro h; subst h; simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hEF; omega
          have h3o : (0xE1 ≤ b ∧ b ≤ 0xEC) ∨ (0xEE ≤ b ∧ b ≤ 0xEF) := Or.inr hEF
          simp [branchyStep, hnot1, hnot2, hneE0, hneED, h3o, isContinuationByte_iff.mpr hc₁, hc₂']
      | [b₁, c₁, c₂, c₃] =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        rcases isValid4Byte_iff.mp (isValidUTF8CharBytes_quad_iff.mp hchar) with ⟨h12, hc₂, hc₃⟩
        have hc₂' : isContinuationByte c₂ = true := isContinuationByte_iff.mpr hc₂
        have hc₃' : isContinuationByte c₃ = true := isContinuationByte_iff.mpr hc₃
        rcases h12 with ⟨rfl, h2l, h2u⟩ | ⟨h4o, hc₁⟩ | ⟨rfl, h2l, h2u⟩
        · have hc₁' : isContinuationByte c₁ = true := by
            rw [isContinuationByte_iff]
            simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2l h2u ⊢; omega
          have hnotr : (decide (0x80 ≤ c₁) && decide (c₁ ≤ 0x8F)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt8.le_iff_toNat_le,
              UInt8.toNat_ofNat] at h2l ⊢
            omega
          simp [branchyStep, hc₁', hc₂', hc₃', hnotr]
        · have hnot1 : ¬ b ≤ 0x7F := by
            simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h4o ⊢; omega
          have hnot2 : ¬ (0xC2 ≤ b ∧ b ≤ 0xDF) := by
            simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h4o ⊢; omega
          have hneE0 : (b == 0xE0) = false := by
            rw [beq_eq_false_iff_ne]
            intro h; subst h; simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h4o; omega
          have hneED : (b == 0xED) = false := by
            rw [beq_eq_false_iff_ne]
            intro h; subst h; simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h4o; omega
          have hnot3o : ¬ ((0xE1 ≤ b ∧ b ≤ 0xEC) ∨ (0xEE ≤ b ∧ b ≤ 0xEF)) := by
            simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h4o ⊢; omega
          have hneF0 : (b == 0xF0) = false := by
            rw [beq_eq_false_iff_ne]
            intro h; subst h; simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h4o; omega
          simp [branchyStep, hnot1, hnot2, hneE0, hneED, hnot3o, hneF0, h4o,
            isContinuationByte_iff.mpr hc₁, hc₂', hc₃']
        · have hc₁' : isContinuationByte c₁ = true := by
            rw [isContinuationByte_iff]
            simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2l h2u ⊢; omega
          have hnotr : (decide (0x90 ≤ c₁) && decide (c₁ ≤ 0xBF)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt8.le_iff_toNat_le,
              UInt8.toNat_ofNat] at h2u ⊢
            omega
          simp [branchyStep, hc₁', hc₂', hc₃', hnotr]
      | _ :: _ :: _ :: _ :: _ :: _ =>
        simp only [isValidUTF8CharBytes_five_iff] at hchar

/-- Repaired Branchy Range Validator (Algorithm 1 with exact RFC 3629 / Table 1 / Table 5
4-byte ranges). -/
def branchyValidate (bs : List UInt8) : Bool :=
  if bs.isEmpty then
    true
  else
    match h : branchyStep bs with
    | some tail =>
      have : tail.length < bs.length := branchyStep_length_lt h
      branchyValidate tail
    | none => false
termination_by bs.length
decreasing_by exact branchyStep_length_lt h

/-- Soundness and completeness of the repaired Branchy Range Validator (Algorithm 1):
`branchyValidate bs = true` if and only if `bs` is valid UTF-8. -/
theorem branchyValidate_eq_true_iff (bs : List UInt8) :
    branchyValidate bs = true ↔ IsValidUTF8Bytes bs := by
  have strong : ∀ n (l : List UInt8), l.length ≤ n →
      (branchyValidate l = true ↔ IsValidUTF8Bytes l) := by
    intro n
    induction n with
    | zero =>
      intro l hl
      cases l with
      | nil => simp [branchyValidate]
      | cons _ _ => simp at hl
    | succ n ih =>
      intro l hl
      cases l with
      | nil => simp [branchyValidate]
      | cons b rest =>
        rw [branchyValidate]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        cases h : branchyStep (b :: rest) with
        | none =>
          simp only [Bool.false_eq_true, false_iff]
          intro hvalid
          rw [isValidUTF8Bytes_iff_exists_chars] at hvalid
          rcases hvalid with ⟨cs, hcs⟩
          cases cs with
          | nil => simp at hcs
          | cons c cs' =>
            have hsome : branchyStep (b :: rest) = some (cs'.flatMap String.utf8EncodeChar) :=
              branchyStep_eq_some_iff.mpr
                ⟨String.utf8EncodeChar c, hcs,
                  isValidUTF8CharBytes_iff_exists_char.mpr ⟨c, rfl⟩⟩
            rw [h] at hsome
            cases hsome
        | some tail =>
          have hlt := branchyStep_length_lt h
          have iht := ih tail (by omega)
          obtain ⟨pref, heq, hchar⟩ := branchyStep_eq_some_iff.mp h
          obtain ⟨c, rfl⟩ := isValidUTF8CharBytes_iff_exists_char.mp hchar
          rw [heq, isValidUTF8Bytes_utf8EncodeChar_append_iff]
          exact iht
  exact strong bs.length bs (Nat.le_refl _)

/-! ### Section 4 ASCII Optimization (`branchy-ascii`, `main.tex:387–391`) -/

/-- The 8-byte ASCII sign-bit mask `0x8080808080808080` (`main.tex:389`). -/
def asciiMask64 : UInt64 :=
  0x8080808080808080

/-- Packs 8 consecutive bytes into a 64-bit little-endian register (`main.tex:389`). -/
def packWord8 (b : Fin 8 → UInt8) : UInt64 :=
  (b 0).toUInt64 |||
  ((b 1).toUInt64 <<< 8) |||
  ((b 2).toUInt64 <<< 16) |||
  ((b 3).toUInt64 <<< 24) |||
  ((b 4).toUInt64 <<< 32) |||
  ((b 5).toUInt64 <<< 40) |||
  ((b 6).toUInt64 <<< 48) |||
  ((b 7).toUInt64 <<< 56)

/-- 8-byte ASCII register test: `(packWord8 b &&& 0x8080808080808080) == 0`. -/
def isAsciiWord8 (b : Fin 8 → UInt8) : Bool :=
  (packWord8 b &&& asciiMask64) == 0

/-- 16-byte dual-register ASCII test (`branchy-ascii`, `main.tex:390`): bitwise OR of two
8-byte registers masked against `0x8080808080808080`. -/
def isAsciiWord16 (b : Fin 16 → UInt8) : Bool :=
  ((packWord8 (fun i => b ⟨i.val, by omega⟩) |||
    packWord8 (fun i => b ⟨i.val + 8, by omega⟩)) &&& asciiMask64) == 0

private theorem uint8_lt_128_iff_getLsbD_seven (x : UInt8) :
    x < 0x80 ↔ x.toBitVec.getLsbD 7 = false := by
  rw [UInt8.lt_iff_toNat_lt]
  have hbit : x.toBitVec.getLsbD 7 = ((x.toNat / 128) % 2 == 1) := by
    simp [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, Nat.testBit,
      Nat.shiftRight_eq_div_pow]
  have hlt : x.toNat < 256 := x.toNat_lt
  rw [hbit]
  simp only [UInt8.toNat_ofNat, beq_eq_false_iff_ne]
  omega

private theorem getLsbD_shift_byte (x : UInt8) (s : UInt64) (hs : s.toNat < 64)
    (k : Nat) (hk : k < 64) :
    (x.toUInt64 <<< s).toBitVec.getLsbD k =
      (decide (s.toNat ≤ k ∧ k < s.toNat + 8) && x.toBitVec.getLsbD (k - s.toNat)) := by
  have hsh : (x.toUInt64 <<< s).toBitVec = x.toUInt64.toBitVec <<< s.toNat := by
    rw [UInt64.toBitVec_shiftLeft]
    have hmod : (s.toBitVec % 64).toNat = s.toNat := by
      simp [BitVec.toNat_umod, Nat.mod_eq_of_lt hs]
    exact congrArg (fun n : Nat => x.toUInt64.toBitVec <<< n) hmod
  rw [hsh, BitVec.getLsbD_shiftLeft]
  simp only [hk, decide_true, Bool.true_and, UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  by_cases hge : s.toNat ≤ k
  · have hnotlt : ¬ k < s.toNat := by omega
    have hlt64 : k - s.toNat < 64 := by omega
    simp only [hnotlt, hge, hlt64, decide_false, Bool.not_false, decide_true, Bool.true_and,
      true_and]
    by_cases hlt8 : k < s.toNat + 8
    · simp [hlt8]
    · simp only [hlt8, decide_false, Bool.false_and]
      exact BitVec.getLsbD_of_ge x.toBitVec (k - s.toNat) (by omega)
  · have hlt : k < s.toNat := by omega
    simp [hlt, hge]

private theorem getLsbD_packWord8 (b : Fin 8 → UInt8) (k : Fin 64) :
    (packWord8 b).toBitVec.getLsbD k.val =
      (b ⟨k.val / 8, by omega⟩).toBitVec.getLsbD (k.val % 8) := by
  have hk : k.val < 64 := k.isLt
  unfold packWord8
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or]
  have h0 : (b 0).toUInt64.toBitVec.getLsbD k.val =
      (decide (k.val < 8) && (b 0).toBitVec.getLsbD k.val) := by
    rw [UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
    simp only [hk, decide_true, Bool.true_and]
    by_cases hlt : k.val < 8
    · simp [hlt]
    · simp only [hlt, decide_false, Bool.false_and]
      exact BitVec.getLsbD_of_ge (b 0).toBitVec k.val (by omega)
  rw [h0,
    getLsbD_shift_byte (b 1) 8 (by decide) k.val hk,
    getLsbD_shift_byte (b 2) 16 (by decide) k.val hk,
    getLsbD_shift_byte (b 3) 24 (by decide) k.val hk,
    getLsbD_shift_byte (b 4) 32 (by decide) k.val hk,
    getLsbD_shift_byte (b 5) 40 (by decide) k.val hk,
    getLsbD_shift_byte (b 6) 48 (by decide) k.val hk,
    getLsbD_shift_byte (b 7) 56 (by decide) k.val hk]
  have hdiv : k.val / 8 = 0 ∨ k.val / 8 = 1 ∨ k.val / 8 = 2 ∨ k.val / 8 = 3 ∨
      k.val / 8 = 4 ∨ k.val / 8 = 5 ∨ k.val / 8 = 6 ∨ k.val / 8 = 7 := by omega
  have hmod : k.val % 8 = k.val - 8 * (k.val / 8) := by omega
  rw [hmod]
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd]
  have hd : ∀ (p : Prop) [Decidable p], p → decide p = true := fun _ _ hp => decide_eq_true hp
  have hnd : ∀ (p : Prop) [Decidable p], ¬ p → decide p = false := fun _ _ hp => decide_eq_false hp
  rcases hdiv with h | h | h | h | h | h | h | h <;> simp only [h]
  · simp [hd _ (show k.val < 8 by omega), hnd _ (show ¬ (8 ≤ k.val ∧ k.val < 16) by omega),
      hnd _ (show ¬ (16 ≤ k.val ∧ k.val < 24) by omega),
      hnd _ (show ¬ (24 ≤ k.val ∧ k.val < 32) by omega),
      hnd _ (show ¬ (32 ≤ k.val ∧ k.val < 40) by omega),
      hnd _ (show ¬ (40 ≤ k.val ∧ k.val < 48) by omega),
      hnd _ (show ¬ (48 ≤ k.val ∧ k.val < 56) by omega),
      hnd _ (show ¬ 56 ≤ k.val by omega)]
  · simp [hnd _ (show ¬ k.val < 8 by omega), hd _ (show 8 ≤ k.val ∧ k.val < 16 by omega),
      hnd _ (show ¬ (16 ≤ k.val ∧ k.val < 24) by omega),
      hnd _ (show ¬ (24 ≤ k.val ∧ k.val < 32) by omega),
      hnd _ (show ¬ (32 ≤ k.val ∧ k.val < 40) by omega),
      hnd _ (show ¬ (40 ≤ k.val ∧ k.val < 48) by omega),
      hnd _ (show ¬ (48 ≤ k.val ∧ k.val < 56) by omega),
      hnd _ (show ¬ 56 ≤ k.val by omega)]
  · simp [hnd _ (show ¬ k.val < 8 by omega), hnd _ (show ¬ (8 ≤ k.val ∧ k.val < 16) by omega),
      hd _ (show 16 ≤ k.val ∧ k.val < 24 by omega),
      hnd _ (show ¬ (24 ≤ k.val ∧ k.val < 32) by omega),
      hnd _ (show ¬ (32 ≤ k.val ∧ k.val < 40) by omega),
      hnd _ (show ¬ (40 ≤ k.val ∧ k.val < 48) by omega),
      hnd _ (show ¬ (48 ≤ k.val ∧ k.val < 56) by omega),
      hnd _ (show ¬ 56 ≤ k.val by omega)]
  · simp [hnd _ (show ¬ k.val < 8 by omega), hnd _ (show ¬ (8 ≤ k.val ∧ k.val < 16) by omega),
      hnd _ (show ¬ (16 ≤ k.val ∧ k.val < 24) by omega),
      hd _ (show 24 ≤ k.val ∧ k.val < 32 by omega),
      hnd _ (show ¬ (32 ≤ k.val ∧ k.val < 40) by omega),
      hnd _ (show ¬ (40 ≤ k.val ∧ k.val < 48) by omega),
      hnd _ (show ¬ (48 ≤ k.val ∧ k.val < 56) by omega),
      hnd _ (show ¬ 56 ≤ k.val by omega)]
  · simp [hnd _ (show ¬ k.val < 8 by omega), hnd _ (show ¬ (8 ≤ k.val ∧ k.val < 16) by omega),
      hnd _ (show ¬ (16 ≤ k.val ∧ k.val < 24) by omega),
      hnd _ (show ¬ (24 ≤ k.val ∧ k.val < 32) by omega),
      hd _ (show 32 ≤ k.val ∧ k.val < 40 by omega),
      hnd _ (show ¬ (40 ≤ k.val ∧ k.val < 48) by omega),
      hnd _ (show ¬ (48 ≤ k.val ∧ k.val < 56) by omega),
      hnd _ (show ¬ 56 ≤ k.val by omega)]
  · simp [hnd _ (show ¬ k.val < 8 by omega), hnd _ (show ¬ (8 ≤ k.val ∧ k.val < 16) by omega),
      hnd _ (show ¬ (16 ≤ k.val ∧ k.val < 24) by omega),
      hnd _ (show ¬ (24 ≤ k.val ∧ k.val < 32) by omega),
      hnd _ (show ¬ (32 ≤ k.val ∧ k.val < 40) by omega),
      hd _ (show 40 ≤ k.val ∧ k.val < 48 by omega),
      hnd _ (show ¬ (48 ≤ k.val ∧ k.val < 56) by omega),
      hnd _ (show ¬ 56 ≤ k.val by omega)]
  · simp [hnd _ (show ¬ k.val < 8 by omega), hnd _ (show ¬ (8 ≤ k.val ∧ k.val < 16) by omega),
      hnd _ (show ¬ (16 ≤ k.val ∧ k.val < 24) by omega),
      hnd _ (show ¬ (24 ≤ k.val ∧ k.val < 32) by omega),
      hnd _ (show ¬ (32 ≤ k.val ∧ k.val < 40) by omega),
      hnd _ (show ¬ (40 ≤ k.val ∧ k.val < 48) by omega),
      hd _ (show 48 ≤ k.val ∧ k.val < 56 by omega),
      hnd _ (show ¬ 56 ≤ k.val by omega)]
  · simp [hnd _ (show ¬ k.val < 8 by omega), hnd _ (show ¬ (8 ≤ k.val ∧ k.val < 16) by omega),
      hnd _ (show ¬ (16 ≤ k.val ∧ k.val < 24) by omega),
      hnd _ (show ¬ (24 ≤ k.val ∧ k.val < 32) by omega),
      hnd _ (show ¬ (32 ≤ k.val ∧ k.val < 40) by omega),
      hnd _ (show ¬ (40 ≤ k.val ∧ k.val < 48) by omega),
      hnd _ (show ¬ (48 ≤ k.val ∧ k.val < 56) by omega),
      hd _ (show 56 ≤ k.val by omega)]

private theorem asciiMask64_getLsbD (k : Fin 64) :
    asciiMask64.toBitVec.getLsbD k.val = decide (k.val % 8 = 7) := by
  revert k
  decide

/-- Correctness of the 8-byte ASCII mask (`main.tex:389`):
`(packWord8 b &&& 0x8080808080808080) = 0` if and only if every one of the 8 bytes is ASCII. -/
theorem isAsciiWord8_eq_true_iff (b : Fin 8 → UInt8) :
    isAsciiWord8 b = true ↔ ∀ i : Fin 8, isAsciiByte (b i) = true := by
  simp only [isAsciiWord8, beq_iff_eq, isAsciiByte_iff, uint8_lt_128_iff_getLsbD_seven]
  constructor
  · intro h i
    have hlt : 8 * i.val + 7 < 64 := by omega
    have hbv := congrArg (fun w : UInt64 => w.toBitVec.getLsbD (8 * i.val + 7)) h
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, getLsbD_packWord8 b ⟨8 * i.val + 7, hlt⟩,
      asciiMask64_getLsbD ⟨8 * i.val + 7, hlt⟩] at hbv
    have hidx : (⟨(8 * i.val + 7) / 8, by omega⟩ : Fin 8) = i := by
      apply Fin.ext; simp; omega
    have hmod : (8 * i.val + 7) % 8 = 7 := by omega
    rw [hidx, hmod] at hbv
    simpa using hbv
  · intro hall
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, getLsbD_packWord8 b ⟨k, hk⟩,
      asciiMask64_getLsbD ⟨k, hk⟩]
    by_cases hmod : k % 8 = 7
    · rw [hmod, hall ⟨k / 8, by omega⟩]
      simp
    · simp [hmod]

/-- Correctness of the 16-byte dual-register ASCII mask (`branchy-ascii`, `main.tex:390`):
`((w₁ ||| w₂) &&& 0x8080808080808080) = 0` if and only if all 16 bytes are ASCII. -/
theorem isAsciiWord16_eq_true_iff (b : Fin 16 → UInt8) :
    isAsciiWord16 b = true ↔ ∀ i : Fin 16, isAsciiByte (b i) = true := by
  let lo : Fin 8 → UInt8 := fun i => b ⟨i.val, by omega⟩
  let hi : Fin 8 → UInt8 := fun i => b ⟨i.val + 8, by omega⟩
  have hdist :
      ((packWord8 lo ||| packWord8 hi) &&& asciiMask64 == 0) =
        ((packWord8 lo &&& asciiMask64 == 0) && (packWord8 hi &&& asciiMask64 == 0)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro h
      have hbit : ∀ k < 64,
          (((packWord8 lo).toBitVec.getLsbD k || (packWord8 hi).toBitVec.getLsbD k) &&
            asciiMask64.toBitVec.getLsbD k) = false := by
        intro k hk
        have := congrArg (fun w : UInt64 => w.toBitVec.getLsbD k) h
        simpa [UInt64.toBitVec_and, UInt64.toBitVec_or] using this
      constructor
      · apply UInt64.toBitVec_inj.mp
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        have := hbit k hk
        cases h1 : (packWord8 lo).toBitVec.getLsbD k <;>
          cases h2 : (packWord8 hi).toBitVec.getLsbD k <;>
          cases h3 : asciiMask64.toBitVec.getLsbD k <;>
          simp_all [UInt64.toBitVec_and]
      · apply UInt64.toBitVec_inj.mp
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        have := hbit k hk
        cases h1 : (packWord8 lo).toBitVec.getLsbD k <;>
          cases h2 : (packWord8 hi).toBitVec.getLsbD k <;>
          cases h3 : asciiMask64.toBitVec.getLsbD k <;>
          simp_all [UInt64.toBitVec_and]
    · rintro ⟨hlo, hhi⟩
      apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      have h1 := congrArg (fun w : UInt64 => w.toBitVec.getLsbD k) hlo
      have h2 := congrArg (fun w : UInt64 => w.toBitVec.getLsbD k) hhi
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and] at h1 h2
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
      have hz : (0 : UInt64).toBitVec.getLsbD k = false := by simp
      rw [hz] at h1 h2 ⊢
      cases hlo_b : (packWord8 lo).toBitVec.getLsbD k <;>
        cases hhi_b : (packWord8 hi).toBitVec.getLsbD k <;>
        cases hm_b : asciiMask64.toBitVec.getLsbD k <;>
        simp_all
  change ((packWord8 lo ||| packWord8 hi) &&& asciiMask64 == 0) = true ↔ _
  rw [hdist, Bool.and_eq_true]
  change (isAsciiWord8 lo = true ∧ isAsciiWord8 hi = true) ↔ _
  rw [isAsciiWord8_eq_true_iff, isAsciiWord8_eq_true_iff]
  constructor
  · rintro ⟨hlo, hhi⟩ i
    by_cases hlt : i.val < 8
    · exact hlo ⟨i.val, hlt⟩
    · have hi' := hhi ⟨i.val - 8, by omega⟩
      have hfin : (⟨i.val - 8 + 8, by omega⟩ : Fin 16) = i := by apply Fin.ext; simp; omega
      simpa [hi, hfin] using hi'
  · intro hall
    exact ⟨fun i => hall ⟨i.val, by omega⟩, fun i => hall ⟨i.val + 8, by omega⟩⟩

/-- The `branchy-ascii` validator (`main.tex:387–391`): whenever at least 16 bytes remain and
the 16-byte dual-word OR mask (`isAsciiWord16`) confirms all 16 bytes are ASCII, advances by
16 bytes; otherwise validates one UTF-8 character via `branchyStep`. -/
def branchyAsciiValidate (bs : List UInt8) : Bool :=
  if bs.isEmpty then
    true
  else if h16 : 16 ≤ bs.length then
    if isAsciiWord16 (fun i => bs[i.val]'(by omega)) then
      branchyAsciiValidate (bs.drop 16)
    else
      match h : branchyStep bs with
      | some tail =>
        have : tail.length < bs.length := branchyStep_length_lt h
        branchyAsciiValidate tail
      | none => false
  else
    match h : branchyStep bs with
    | some tail =>
      have : tail.length < bs.length := branchyStep_length_lt h
      branchyAsciiValidate tail
    | none => false
termination_by bs.length
decreasing_by
  · simp; omega
  · exact branchyStep_length_lt h
  · exact branchyStep_length_lt h

/-- Soundness and completeness of `branchy-ascii` (`main.tex:387–391`):
`branchyAsciiValidate bs = true` if and only if `bs` is valid UTF-8. -/
theorem branchyAsciiValidate_eq_true_iff (bs : List UInt8) :
    branchyAsciiValidate bs = true ↔ IsValidUTF8Bytes bs := by
  have strong : ∀ n (l : List UInt8), l.length ≤ n →
      (branchyAsciiValidate l = true ↔ IsValidUTF8Bytes l) := by
    intro n
    induction n with
    | zero =>
      intro l hl
      cases l with
      | nil => simp [branchyAsciiValidate]
      | cons _ _ => simp at hl
    | succ n ih =>
      intro l hl
      cases l with
      | nil => simp [branchyAsciiValidate]
      | cons b rest =>
        have hstep_iff :
            (match h : branchyStep (b :: rest) with
              | some tail => branchyAsciiValidate tail
              | none => false) = true ↔ IsValidUTF8Bytes (b :: rest) := by
          cases h : branchyStep (b :: rest) with
          | none =>
            simp only [Bool.false_eq_true, false_iff]
            intro hvalid
            rw [isValidUTF8Bytes_iff_exists_chars] at hvalid
            rcases hvalid with ⟨cs, hcs⟩
            cases cs with
            | nil => simp at hcs
            | cons c cs' =>
              have hsome : branchyStep (b :: rest) = some (cs'.flatMap String.utf8EncodeChar) :=
                branchyStep_eq_some_iff.mpr
                  ⟨String.utf8EncodeChar c, hcs,
                    isValidUTF8CharBytes_iff_exists_char.mpr ⟨c, rfl⟩⟩
              rw [h] at hsome
              cases hsome
          | some tail =>
            have hlt := branchyStep_length_lt h
            have iht := ih tail (by omega)
            obtain ⟨pref, heq, hchar⟩ := branchyStep_eq_some_iff.mp h
            obtain ⟨c, rfl⟩ := isValidUTF8CharBytes_iff_exists_char.mp hchar
            rw [heq, isValidUTF8Bytes_utf8EncodeChar_append_iff]
            exact iht
        rw [branchyAsciiValidate]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        by_cases h16 : 16 ≤ (b :: rest).length
        · simp only [h16, ↓reduceDIte]
          by_cases hasc : isAsciiWord16 (fun i => (b :: rest)[i.val]'(by omega)) = true
          · simp only [hasc, ↓reduceIte]
            have hall := (isAsciiWord16_eq_true_iff _).mp hasc
            have htake : ∀ x ∈ (b :: rest).take 16, isAsciiByte x = true := by
              intro x hx
              rw [List.mem_iff_getElem] at hx
              rcases hx with ⟨i, hi, rfl⟩
              have hi16 : i < 16 := by simp at hi; omega
              rw [List.getElem_take]
              exact hall ⟨i, hi16⟩
            have hlen_drop : ((b :: rest).drop 16).length ≤ n := by simp at hl ⊢; omega
            rw [ih _ hlen_drop]
            have hsplit : b :: rest = (b :: rest).take 16 ++ (b :: rest).drop 16 :=
              (List.take_append_drop 16 (b :: rest)).symm
            conv_rhs => rw [hsplit]
            have hvalid_take : IsValidUTF8Bytes ((b :: rest).take 16) :=
              isValidUTF8Bytes_of_all_ascii htake
            constructor
            · intro hdrop
              exact isValidUTF8Bytes_append hvalid_take hdrop
            · intro hboth
              have peel : ∀ (p q : List UInt8), (∀ x ∈ p, isAsciiByte x = true) →
                  IsValidUTF8Bytes (p ++ q) → IsValidUTF8Bytes q := by
                intro p
                induction p with
                | nil => intro q _ hq; exact hq
                | cons a as ihp =>
                  intro q ha hvalid
                  have ha1 : IsValid1Byte a := by
                    have hlt := isAsciiByte_iff.mp (ha a (by simp))
                    rw [isValid1Byte_iff]
                    simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt,
                      UInt8.toNat_ofNat] at hlt ⊢; omega
                  obtain ⟨c, hc⟩ := isValid1Byte_iff_exists_char.mp ha1
                  have h' : IsValidUTF8Bytes (String.utf8EncodeChar c ++ (as ++ q)) := by
                    simpa [hc] using hvalid
                  rw [isValidUTF8Bytes_utf8EncodeChar_append_iff] at h'
                  exact ihp q (fun x hx => ha x (by simp [hx])) h'
              exact peel _ _ htake hboth
          · simp only [hasc, Bool.false_eq_true, ↓reduceIte]
            exact hstep_iff
        · simp only [h16, ↓reduceDIte]
          exact hstep_iff
  exact strong bs.length bs (Nat.le_refl _)

end Papers.arxiv_2010_03090

end
