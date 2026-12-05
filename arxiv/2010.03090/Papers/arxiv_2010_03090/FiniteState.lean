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

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Languages.MyhillNerode
public import Mathlib.Computability.DFA
public import Papers.arxiv_2010_03090.UTF8Spec

/-!
# Nine-State Finite-State Machine Validator and Myhill–Nerode Minimality

Formalizes Section 5 (*Finite-State Machine*, Table 5 `tab:state-transitions`,
`main.tex:392–457`) of John Keiser and Daniel Lemire,
*"Validating UTF-8 In Less Than One Instruction Per Byte"* (`arXiv:2010.03090`),
using `Cslib.Automata.DA.FinAcc`, `Cslib.Computability.Languages.MyhillNerode`,
and `Mathlib.Computability.DFA`.

## Main definitions

- `FsmState`: the 9 states of the UTF-8 validator automaton (`valid`, `oneMore`, `twoMore`,
  `threeMore`, `threeByteOverlong`, `threeByteSurrogate`, `fourByteOverlong`,
  `fourByteTooLarge`, `error`).
- `byteClassTable`, `stateOffset`, `transitionTable`, `fsmStepTwoTable`: the 256-entry
  byte-category table (`Fin 12`) and 108-entry flat state-transition table (`main.tex:411–423`).
- `utf8Automaton`: the 9-state automaton as a `Cslib.Automata.DA.FinAcc FsmState UInt8`.
- `utf8DFA`: the corresponding `Mathlib` `DFA UInt8 FsmState`.
- `fsmValidate`: executable validator based on `utf8Automaton`.

## Main results

- `printedContMidRange_empty`: witness documenting the printed range typo
  `10|010000..001111` (`0x90..0x8F`) in `main.tex:415,426` (intended `0x90..0x9F`).
- `fsmStepTwoTable_eq_fsmStep`: exact equivalence of the two-table lookup (`256 + 108` entries)
  and the Table 5 transition function.
- `utf8Automaton_accepts_iff`, `utf8Automaton_language_eq`, `fsmValidate_eq_true_iff`:
  exact soundness and completeness of the 9-state FSM against `IsValidUTF8Bytes`.
- `utf8Language_min_states`, `utf8Automaton_isMinimal`, `utf8Automaton_unique_minimal`:
  9 states is the unique Myhill–Nerode minimum for UTF-8 validation.
- `fsmValidate_split3`: exactness of the 3-way interleaved split at leading-byte boundaries
  (`main.tex:449–450`).
-/

public section

namespace Papers.arxiv_2010_03090

open Cslib.Automata

/-! ### Nine States and Twelve Byte Categories (Section 5, `main.tex:397–443`) -/

/-- The nine states of the UTF-8 finite-state validator (`main.tex:399–404`, Table 5). -/
inductive FsmState : Type
  | valid
  | oneMore
  | twoMore
  | threeMore
  | threeByteOverlong
  | threeByteSurrogate
  | fourByteOverlong
  | fourByteTooLarge
  | error
  deriving DecidableEq, Repr, BEq

/-- Bijection between `FsmState` and `Fin 9` encoding state indices `0..8`. -/
def fsmStateEquivFin9 : FsmState ≃ Fin 9 where
  toFun
    | .valid => 0
    | .oneMore => 1
    | .twoMore => 2
    | .threeMore => 3
    | .threeByteOverlong => 4
    | .threeByteSurrogate => 5
    | .fourByteOverlong => 6
    | .fourByteTooLarge => 7
    | .error => 8
  invFun
    | ⟨0, _⟩ => .valid
    | ⟨1, _⟩ => .oneMore
    | ⟨2, _⟩ => .twoMore
    | ⟨3, _⟩ => .threeMore
    | ⟨4, _⟩ => .threeByteOverlong
    | ⟨5, _⟩ => .threeByteSurrogate
    | ⟨6, _⟩ => .fourByteOverlong
    | ⟨7, _⟩ => .fourByteTooLarge
    | ⟨8, _⟩ => .error
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFiniteFsmState : Finite FsmState :=
  Finite.of_equiv (Fin 9) fsmStateEquivFin9.symm

instance instFintypeFsmState : Fintype FsmState :=
  Fintype.ofEquiv (Fin 9) fsmStateEquivFin9.symm

/-- The automaton has exactly 9 states (`main.tex:397`). -/
theorem card_fsmState : Nat.card FsmState = 9 := by
  rw [Nat.card_congr fsmStateEquivFin9, Nat.card_fin]

/-- Source note witness (`main.tex:415,426`): the printed middle continuation range
`10|010000..001111` (`0x90..0x8F`) is empty; in particular `0x90` fails `0x90 ≤ b ∧ b ≤ 0x8F`,
whereas `{0x80..0x8F, 0x90..0x9F, 0xA0..0xBF}` partitions all continuation bytes `0x80..0xBF`. -/
theorem printedContMidRange_empty :
    (∀ b : UInt8, ¬ (0x90 ≤ b ∧ b ≤ 0x8F)) ∧
    (∀ b : UInt8, isContinuationByte b = true ↔
      (0x80 ≤ b ∧ b ≤ 0x8F) ∨ (0x90 ≤ b ∧ b ≤ 0x9F) ∨ (0xA0 ≤ b ∧ b ≤ 0xBF)) := by
  constructor
  · intro b ⟨h1, h2⟩
    simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h2
    omega
  · intro b
    rw [isContinuationByte_iff]
    simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
    omega

/-- The 256-entry byte-category lookup table mapping each byte to one of 12 categories
(`main.tex:411–421`):
- `0`: ASCII (`0x00..0x7F`)
- `1`: Continuation Low (`0x80..0x8F`)
- `2`: Continuation Mid (`0x90..0x9F`)
- `3`: Continuation High (`0xA0..0xBF`)
- `4`: 2-byte lead (`0xC2..0xDF`)
- `5`: 3-byte overlong lead (`0xE0`)
- `6`: 3-byte normal lead (`0xE1..0xEC`, `0xEE..0xEF`)
- `7`: 3-byte surrogate lead (`0xED`)
- `8`: 4-byte overlong lead (`0xF0`)
- `9`: 4-byte normal lead (`0xF1..0xF3`)
- `10`: 4-byte too-large lead (`0xF4`)
- `11`: invalid leading byte (`0xC0..0xC1`, `0xF5..0xFF`). -/
def byteClassTable (b : UInt8) : Fin 12 :=
  if b ≤ 0x7F then 0
  else if b ≤ 0x8F then 1
  else if b ≤ 0x9F then 2
  else if b ≤ 0xBF then 3
  else if b ≤ 0xC1 then 11
  else if b ≤ 0xDF then 4
  else if b == 0xE0 then 5
  else if b ≤ 0xEC then 6
  else if b == 0xED then 7
  else if b ≤ 0xEF then 6
  else if b == 0xF0 then 8
  else if b ≤ 0xF3 then 9
  else if b == 0xF4 then 10
  else 11

/-- Direct transition function of the 9-state UTF-8 automaton (Table 5, `tab:state-transitions`,
`main.tex:425–443`). -/
def fsmStep (s : FsmState) (b : UInt8) : FsmState :=
  match s with
  | .valid =>
    if b ≤ 0x7F then .valid
    else if 0xC2 ≤ b ∧ b ≤ 0xDF then .oneMore
    else if b == 0xE0 then .threeByteOverlong
    else if (0xE1 ≤ b ∧ b ≤ 0xEC) ∨ (0xEE ≤ b ∧ b ≤ 0xEF) then .twoMore
    else if b == 0xED then .threeByteSurrogate
    else if b == 0xF0 then .fourByteOverlong
    else if 0xF1 ≤ b ∧ b ≤ 0xF3 then .threeMore
    else if b == 0xF4 then .fourByteTooLarge
    else .error
  | .oneMore =>
    if 0x80 ≤ b ∧ b ≤ 0xBF then .valid else .error
  | .twoMore =>
    if 0x80 ≤ b ∧ b ≤ 0xBF then .oneMore else .error
  | .threeMore =>
    if 0x80 ≤ b ∧ b ≤ 0xBF then .twoMore else .error
  | .threeByteOverlong =>
    if 0xA0 ≤ b ∧ b ≤ 0xBF then .oneMore else .error
  | .threeByteSurrogate =>
    if 0x80 ≤ b ∧ b ≤ 0x9F then .oneMore else .error
  | .fourByteOverlong =>
    if 0x90 ≤ b ∧ b ≤ 0xBF then .twoMore else .error
  | .fourByteTooLarge =>
    if 0x80 ≤ b ∧ b ≤ 0x8F then .twoMore else .error
  | .error => .error

/-- The `error` state is sticky: any byte transitions `error` back to `error` (`main.tex:405`). -/
@[simp]
theorem fsmStep_error (b : UInt8) : fsmStep .error b = .error := by
  rfl

/-! ### Two-Table Implementation (`main.tex:419–423`) -/

/-- State offset as a multiple of 12 (`0, 12, 24, ..., 96`; `main.tex:422`). -/
def stateOffset (s : FsmState) : Nat :=
  12 * (fsmStateEquivFin9 s).val

/-- Transition from state `s` on byte category `c : Fin 12` (Table 5). -/
def transitionByClass (s : FsmState) (c : Fin 12) : FsmState :=
  match s, c.val with
  | .valid, 0 => .valid
  | .valid, 4 => .oneMore
  | .valid, 5 => .threeByteOverlong
  | .valid, 6 => .twoMore
  | .valid, 7 => .threeByteSurrogate
  | .valid, 8 => .fourByteOverlong
  | .valid, 9 => .threeMore
  | .valid, 10 => .fourByteTooLarge
  | .oneMore, 1 => .valid
  | .oneMore, 2 => .valid
  | .oneMore, 3 => .valid
  | .twoMore, 1 => .oneMore
  | .twoMore, 2 => .oneMore
  | .twoMore, 3 => .oneMore
  | .threeMore, 1 => .twoMore
  | .threeMore, 2 => .twoMore
  | .threeMore, 3 => .twoMore
  | .threeByteOverlong, 3 => .oneMore
  | .threeByteSurrogate, 1 => .oneMore
  | .threeByteSurrogate, 2 => .oneMore
  | .fourByteOverlong, 2 => .twoMore
  | .fourByteOverlong, 3 => .twoMore
  | .fourByteTooLarge, 1 => .twoMore
  | _, _ => .error

/-- Flat 108-entry (`9 × 12`) second lookup table indexed by `stateOffset s + class`
(`main.tex:421–423`). -/
def transitionTable (idx : Fin 108) : FsmState :=
  transitionByClass (fsmStateEquivFin9.symm ⟨idx.val / 12, by omega⟩) ⟨idx.val % 12, by omega⟩

/-- Two-table transition step (`main.tex:419–423`): looks up the byte category in the 256-entry
`byteClassTable`, adds the state offset (multiple of 12), and looks up the next state in the
108-entry `transitionTable`. -/
def fsmStepTwoTable (s : FsmState) (b : UInt8) : FsmState :=
  let c := byteClassTable b
  have hlt : stateOffset s + c.val < 108 := by
    have hs : (fsmStateEquivFin9 s).val < 9 := (fsmStateEquivFin9 s).isLt
    have hc : c.val < 12 := c.isLt
    unfold stateOffset
    omega
  transitionTable ⟨stateOffset s + c.val, hlt⟩

private theorem fsmStepTwoTable_eq_fsmStep_lo (s : FsmState) :
    ∀ n : Fin 128, fsmStepTwoTable s (UInt8.ofNat n.val) = fsmStep s (UInt8.ofNat n.val) := by
  cases s <;> decide

private theorem fsmStepTwoTable_eq_fsmStep_hi (s : FsmState) :
    ∀ n : Fin 128,
      fsmStepTwoTable s (UInt8.ofNat (n.val + 128)) = fsmStep s (UInt8.ofNat (n.val + 128)) := by
  cases s <;> decide

/-- Equivalence of the two-table lookup (`256 + 108` entries, `main.tex:419–423`) with the
direct Table 5 transition function `fsmStep` on all states and all 256 bytes. -/
theorem fsmStepTwoTable_eq_fsmStep (s : FsmState) (b : UInt8) :
    fsmStepTwoTable s b = fsmStep s b := by
  have hlt : b.toNat < 256 := b.toNat_lt
  have hof : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
  rw [← hof]
  by_cases h : b.toNat < 128
  · exact fsmStepTwoTable_eq_fsmStep_lo s ⟨b.toNat, h⟩
  · have hge : b.toNat - 128 + 128 = b.toNat := by omega
    rw [← hge]
    exact fsmStepTwoTable_eq_fsmStep_hi s ⟨b.toNat - 128, by omega⟩

/-! ### Canonical `Cslib` and `Mathlib` Automata -/

/-- The 9-state UTF-8 validator formalized as a `Cslib.Automata.DA.FinAcc` automaton
(`main.tex:397–443`). -/
def utf8Automaton : DA.FinAcc FsmState UInt8 where
  tr := fsmStep
  start := .valid
  accept := {.valid}

/-- The 9-state UTF-8 validator formalized as a `Mathlib` `DFA`. -/
def utf8DFA : DFA UInt8 FsmState where
  step := fsmStep
  start := .valid
  accept := {.valid}

/-- Executable boolean UTF-8 validator using the 9-state finite-state machine. -/
def fsmValidate (bs : List UInt8) : Bool :=
  decide (utf8Automaton.mtr utf8Automaton.start bs = .valid)

private theorem utf8Automaton_mtr_cons (s : FsmState) (b : UInt8) (rest : List UInt8) :
    utf8Automaton.mtr s (b :: rest) = utf8Automaton.mtr (fsmStep s b) rest := by
  have h : b :: rest = [b] ++ rest := rfl
  rw [h, Cslib.FLTS.mtr_append_eq]
  have h1 : utf8Automaton.mtr s [b] = fsmStep s b := by
    have hn : ([] : List UInt8) ++ [b] = [b] := rfl
    rw [← hn, Cslib.FLTS.mtr_concat_eq, Cslib.FLTS.mtr_nil_eq]
    rfl
  rw [h1]

/-- Exact language invariant characterizing the suffixes accepted from each of the 9 states. -/
private def AcceptsFromState : FsmState → List UInt8 → Prop
  | .valid, bs => IsValidUTF8Bytes bs
  | .oneMore, bs =>
    ∃ c₁ rest, bs = c₁ :: rest ∧ (0x80 ≤ c₁ ∧ c₁ ≤ 0xBF) ∧ IsValidUTF8Bytes rest
  | .twoMore, bs =>
    ∃ c₁ c₂ rest, bs = c₁ :: c₂ :: rest ∧
      (0x80 ≤ c₁ ∧ c₁ ≤ 0xBF) ∧ (0x80 ≤ c₂ ∧ c₂ ≤ 0xBF) ∧ IsValidUTF8Bytes rest
  | .threeMore, bs =>
    ∃ c₁ c₂ c₃ rest, bs = c₁ :: c₂ :: c₃ :: rest ∧
      (0x80 ≤ c₁ ∧ c₁ ≤ 0xBF) ∧ (0x80 ≤ c₂ ∧ c₂ ≤ 0xBF) ∧ (0x80 ≤ c₃ ∧ c₃ ≤ 0xBF) ∧
      IsValidUTF8Bytes rest
  | .threeByteOverlong, bs =>
    ∃ c₁ c₂ rest, bs = c₁ :: c₂ :: rest ∧
      (0xA0 ≤ c₁ ∧ c₁ ≤ 0xBF) ∧ (0x80 ≤ c₂ ∧ c₂ ≤ 0xBF) ∧ IsValidUTF8Bytes rest
  | .threeByteSurrogate, bs =>
    ∃ c₁ c₂ rest, bs = c₁ :: c₂ :: rest ∧
      (0x80 ≤ c₁ ∧ c₁ ≤ 0x9F) ∧ (0x80 ≤ c₂ ∧ c₂ ≤ 0xBF) ∧ IsValidUTF8Bytes rest
  | .fourByteOverlong, bs =>
    ∃ c₁ c₂ c₃ rest, bs = c₁ :: c₂ :: c₃ :: rest ∧
      (0x90 ≤ c₁ ∧ c₁ ≤ 0xBF) ∧ (0x80 ≤ c₂ ∧ c₂ ≤ 0xBF) ∧ (0x80 ≤ c₃ ∧ c₃ ≤ 0xBF) ∧
      IsValidUTF8Bytes rest
  | .fourByteTooLarge, bs =>
    ∃ c₁ c₂ c₃ rest, bs = c₁ :: c₂ :: c₃ :: rest ∧
      (0x80 ≤ c₁ ∧ c₁ ≤ 0x8F) ∧ (0x80 ≤ c₂ ∧ c₂ ≤ 0xBF) ∧ (0x80 ≤ c₃ ∧ c₃ ≤ 0xBF) ∧
      IsValidUTF8Bytes rest
  | .error, _ => False

private theorem acceptsFromState_step_iff (s : FsmState) (b : UInt8) (rest : List UInt8) :
    AcceptsFromState (fsmStep s b) rest ↔ AcceptsFromState s (b :: rest) := by
  cases s with
  | valid =>
    simp only [AcceptsFromState, isValidUTF8Bytes_cons_iff, isValid1Byte_iff, isValid2Byte_iff,
      isValid3Byte_iff, isValid4Byte_iff, fsmStep]
    split_ifs with h1 h2 hE0 h3o hED hF0 h4o hF4
    · constructor
      · intro hr; exact Or.inl ⟨h1, hr⟩
      · rintro (⟨_, hr⟩ | ⟨_, _, _, ⟨h2', _⟩, _⟩ | ⟨_, _, _, _, ⟨h3', _⟩, _⟩ |
          ⟨_, _, _, _, _, ⟨h4', _⟩, _⟩)
        · exact hr
        · exfalso; simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h2'; omega
        · exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h1 h3'
          omega
        · exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h1 h4'
          omega
    · constructor
      · rintro ⟨c₁, t, rfl, hc₁, ht⟩
        exact Or.inr (Or.inl ⟨c₁, t, rfl, ⟨h2, hc₁⟩, ht⟩)
      · rintro (⟨h1', _⟩ | ⟨c₁, t, rfl, ⟨_, hc₁⟩, ht⟩ | ⟨_, _, _, _, ⟨h3', _⟩, _⟩ |
          ⟨_, _, _, _, _, ⟨h4', _⟩, _⟩)
        · exact absurd h1' h1
        · exact ⟨c₁, t, rfl, hc₁, ht⟩
        · exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h2 h3'
          omega
        · exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h2 h4'
          omega
    · have hb : b = 0xE0 := beq_iff_eq.mp hE0
      subst hb
      constructor
      · rintro ⟨c₁, c₂, t, rfl, hc₁, hc₂, ht⟩
        exact Or.inr (Or.inr (Or.inl ⟨c₁, c₂, t, rfl, ⟨Or.inl ⟨rfl, hc₁⟩, hc₂⟩, ht⟩))
      · rintro (⟨h1', _⟩ | ⟨_, _, _, ⟨h2', _⟩, _⟩ | ⟨c₁, c₂, t, rfl, ⟨h12, hc₂⟩, ht⟩ |
          ⟨_, _, _, _, _, ⟨h4', _⟩, _⟩)
        · exact absurd h1' h1
        · exact absurd h2' h2
        · refine ⟨c₁, c₂, t, rfl, ?_, hc₂, ht⟩
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h12 ⊢
          omega
        · exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h4'
          omega
    · constructor
      · rintro ⟨c₁, c₂, t, rfl, hc₁, hc₂, ht⟩
        rcases h3o with hEC | hEF
        · exact Or.inr (Or.inr (Or.inl
            ⟨c₁, c₂, t, rfl, ⟨Or.inr (Or.inl ⟨hEC, hc₁⟩), hc₂⟩, ht⟩))
        · exact Or.inr (Or.inr (Or.inl
            ⟨c₁, c₂, t, rfl, ⟨Or.inr (Or.inr (Or.inr ⟨hEF, hc₁⟩)), hc₂⟩, ht⟩))
      · rintro (⟨h1', _⟩ | ⟨_, _, _, ⟨h2', _⟩, _⟩ | ⟨c₁, c₂, t, rfl, ⟨h12, hc₂⟩, ht⟩ |
          ⟨_, _, _, _, _, ⟨h4', _⟩, _⟩)
        · exact absurd h1' h1
        · exact absurd h2' h2
        · refine ⟨c₁, c₂, t, rfl, ?_, hc₂, ht⟩
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h3o h12 ⊢
          omega
        · exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h3o h4'
          omega
    · have hb : b = 0xED := beq_iff_eq.mp hED
      subst hb
      constructor
      · rintro ⟨c₁, c₂, t, rfl, hc₁, hc₂, ht⟩
        exact Or.inr (Or.inr (Or.inl
          ⟨c₁, c₂, t, rfl, ⟨Or.inr (Or.inr (Or.inl ⟨rfl, hc₁⟩)), hc₂⟩, ht⟩))
      · rintro (⟨h1', _⟩ | ⟨_, _, _, ⟨h2', _⟩, _⟩ | ⟨c₁, c₂, t, rfl, ⟨h12, hc₂⟩, ht⟩ |
          ⟨_, _, _, _, _, ⟨h4', _⟩, _⟩)
        · exact absurd h1' h1
        · exact absurd h2' h2
        · refine ⟨c₁, c₂, t, rfl, ?_, hc₂, ht⟩
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h12 ⊢
          omega
        · exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h4'
          omega
    · have hb : b = 0xF0 := beq_iff_eq.mp hF0
      subst hb
      constructor
      · rintro ⟨c₁, c₂, c₃, t, rfl, hc₁, hc₂, hc₃, ht⟩
        exact Or.inr (Or.inr (Or.inr
          ⟨c₁, c₂, c₃, t, rfl, ⟨Or.inl ⟨rfl, hc₁⟩, hc₂, hc₃⟩, ht⟩))
      · rintro (⟨h1', _⟩ | ⟨_, _, _, ⟨h2', _⟩, _⟩ | ⟨_, _, _, _, ⟨h3', _⟩, _⟩ |
          ⟨c₁, c₂, c₃, t, rfl, ⟨h12, hc₂, hc₃⟩, ht⟩)
        · exact absurd h1' h1
        · exact absurd h2' h2
        · exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h3'
          omega
        · refine ⟨c₁, c₂, c₃, t, rfl, ?_, hc₂, hc₃, ht⟩
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h12 ⊢
          omega
    · constructor
      · rintro ⟨c₁, c₂, c₃, t, rfl, hc₁, hc₂, hc₃, ht⟩
        exact Or.inr (Or.inr (Or.inr
          ⟨c₁, c₂, c₃, t, rfl, ⟨Or.inr (Or.inl ⟨h4o, hc₁⟩), hc₂, hc₃⟩, ht⟩))
      · rintro (⟨h1', _⟩ | ⟨_, _, _, ⟨h2', _⟩, _⟩ | ⟨_, _, _, _, ⟨h3', _⟩, _⟩ |
          ⟨c₁, c₂, c₃, t, rfl, ⟨h12, hc₂, hc₃⟩, ht⟩)
        · exact absurd h1' h1
        · exact absurd h2' h2
        · exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h4o h3'
          omega
        · refine ⟨c₁, c₂, c₃, t, rfl, ?_, hc₂, hc₃, ht⟩
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h4o h12 ⊢
          omega
    · have hb : b = 0xF4 := beq_iff_eq.mp hF4
      subst hb
      constructor
      · rintro ⟨c₁, c₂, c₃, t, rfl, hc₁, hc₂, hc₃, ht⟩
        exact Or.inr (Or.inr (Or.inr
          ⟨c₁, c₂, c₃, t, rfl, ⟨Or.inr (Or.inr ⟨rfl, hc₁⟩), hc₂, hc₃⟩, ht⟩))
      · rintro (⟨h1', _⟩ | ⟨_, _, _, ⟨h2', _⟩, _⟩ | ⟨_, _, _, _, ⟨h3', _⟩, _⟩ |
          ⟨c₁, c₂, c₃, t, rfl, ⟨h12, hc₂, hc₃⟩, ht⟩)
        · exact absurd h1' h1
        · exact absurd h2' h2
        · exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h3'
          omega
        · refine ⟨c₁, c₂, c₃, t, rfl, ?_, hc₂, hc₃, ht⟩
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, ← UInt8.toNat_inj] at h12 ⊢
          omega
    · simp only [false_iff]
      rintro (⟨h1', _⟩ | ⟨_, _, _, ⟨h2', _⟩, _⟩ | ⟨_, _, _, _, ⟨h3', _⟩, _⟩ |
        ⟨_, _, _, _, _, ⟨h4', _⟩, _⟩)
      · exact h1 h1'
      · exact h2 h2'
      · rcases h3' with ⟨rfl, _⟩ | ⟨hEC, _⟩ | ⟨rfl, _⟩ | ⟨hEF, _⟩
        · exact hE0 rfl
        · exact h3o (Or.inl hEC)
        · exact hED rfl
        · exact h3o (Or.inr hEF)
      · rcases h4' with ⟨rfl, _⟩ | ⟨h4o', _⟩ | ⟨rfl, _⟩
        · exact hF0 rfl
        · exact h4o h4o'
        · exact hF4 rfl
  | oneMore =>
    simp only [fsmStep]
    split_ifs with hb
    · simp [AcceptsFromState, hb]
    · simp only [AcceptsFromState, false_iff, not_exists, not_and]
      intro c₁ r heq hc₁
      rcases List.cons.inj heq with ⟨rfl, rfl⟩
      exact absurd hc₁ hb
  | twoMore =>
    simp only [fsmStep]
    split_ifs with hb
    · simp only [AcceptsFromState]
      constructor
      · rintro ⟨c₂, r, rfl, hc₂, hr⟩; exact ⟨b, c₂, r, rfl, hb, hc₂, hr⟩
      · rintro ⟨_, c₂, r, heq, _, hc₂, hr⟩
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        exact ⟨c₂, r, rfl, hc₂, hr⟩
    · simp only [AcceptsFromState, false_iff, not_exists, not_and]
      intro c₁ c₂ r heq hc₁
      rcases List.cons.inj heq with ⟨rfl, rfl⟩
      exact absurd hc₁ hb
  | threeMore =>
    simp only [fsmStep]
    split_ifs with hb
    · simp only [AcceptsFromState]
      constructor
      · rintro ⟨c₂, c₃, r, rfl, hc₂, hc₃, hr⟩; exact ⟨b, c₂, c₃, r, rfl, hb, hc₂, hc₃, hr⟩
      · rintro ⟨_, c₂, c₃, r, heq, _, hc₂, hc₃, hr⟩
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        exact ⟨c₂, c₃, r, rfl, hc₂, hc₃, hr⟩
    · simp only [AcceptsFromState, false_iff, not_exists, not_and]
      intro c₁ c₂ c₃ r heq hc₁
      rcases List.cons.inj heq with ⟨rfl, rfl⟩
      exact absurd hc₁ hb
  | threeByteOverlong =>
    simp only [fsmStep]
    split_ifs with hb
    · simp only [AcceptsFromState]
      constructor
      · rintro ⟨c₂, r, rfl, hc₂, hr⟩; exact ⟨b, c₂, r, rfl, hb, hc₂, hr⟩
      · rintro ⟨_, c₂, r, heq, _, hc₂, hr⟩
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        exact ⟨c₂, r, rfl, hc₂, hr⟩
    · simp only [AcceptsFromState, false_iff, not_exists, not_and]
      intro c₁ c₂ r heq hc₁
      rcases List.cons.inj heq with ⟨rfl, rfl⟩
      exact absurd hc₁ hb
  | threeByteSurrogate =>
    simp only [fsmStep]
    split_ifs with hb
    · simp only [AcceptsFromState]
      constructor
      · rintro ⟨c₂, r, rfl, hc₂, hr⟩; exact ⟨b, c₂, r, rfl, hb, hc₂, hr⟩
      · rintro ⟨_, c₂, r, heq, _, hc₂, hr⟩
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        exact ⟨c₂, r, rfl, hc₂, hr⟩
    · simp only [AcceptsFromState, false_iff, not_exists, not_and]
      intro c₁ c₂ r heq hc₁
      rcases List.cons.inj heq with ⟨rfl, rfl⟩
      exact absurd hc₁ hb
  | fourByteOverlong =>
    simp only [fsmStep]
    split_ifs with hb
    · simp only [AcceptsFromState]
      constructor
      · rintro ⟨c₂, c₃, r, rfl, hc₂, hc₃, hr⟩; exact ⟨b, c₂, c₃, r, rfl, hb, hc₂, hc₃, hr⟩
      · rintro ⟨_, c₂, c₃, r, heq, _, hc₂, hc₃, hr⟩
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        exact ⟨c₂, c₃, r, rfl, hc₂, hc₃, hr⟩
    · simp only [AcceptsFromState, false_iff, not_exists, not_and]
      intro c₁ c₂ c₃ r heq hc₁
      rcases List.cons.inj heq with ⟨rfl, rfl⟩
      exact absurd hc₁ hb
  | fourByteTooLarge =>
    simp only [fsmStep]
    split_ifs with hb
    · simp only [AcceptsFromState]
      constructor
      · rintro ⟨c₂, c₃, r, rfl, hc₂, hc₃, hr⟩; exact ⟨b, c₂, c₃, r, rfl, hb, hc₂, hc₃, hr⟩
      · rintro ⟨_, c₂, c₃, r, heq, _, hc₂, hc₃, hr⟩
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        exact ⟨c₂, c₃, r, rfl, hc₂, hc₃, hr⟩
    · simp only [AcceptsFromState, false_iff, not_exists, not_and]
      intro c₁ c₂ c₃ r heq hc₁
      rcases List.cons.inj heq with ⟨rfl, rfl⟩
      exact absurd hc₁ hb
  | error =>
    simp [fsmStep, AcceptsFromState]

private theorem utf8Automaton_mtr_eq_valid_iff (bs : List UInt8) (s : FsmState) :
    utf8Automaton.mtr s bs = .valid ↔ AcceptsFromState s bs := by
  induction bs generalizing s with
  | nil =>
    rw [Cslib.FLTS.mtr_nil_eq]
    cases s <;> simp [AcceptsFromState]
  | cons b rest ih =>
    rw [utf8Automaton_mtr_cons, ih (fsmStep s b), acceptsFromState_step_iff]

/-- Soundness and completeness of the 9-state UTF-8 automaton (`main.tex:397–443`):
`utf8Automaton` accepts `bs` if and only if `bs` is valid UTF-8. -/
theorem utf8Automaton_accepts_iff (bs : List UInt8) :
    Acceptor.Accepts utf8Automaton bs ↔ IsValidUTF8Bytes bs := by
  change utf8Automaton.mtr utf8Automaton.start bs ∈ utf8Automaton.accept ↔ IsValidUTF8Bytes bs
  change utf8Automaton.mtr .valid bs = .valid ↔ IsValidUTF8Bytes bs
  exact utf8Automaton_mtr_eq_valid_iff bs .valid

/-- The language accepted by `utf8Automaton` is exactly `utf8Language`. -/
theorem utf8Automaton_language_eq :
    Acceptor.language utf8Automaton = utf8Language := by
  ext bs
  rw [Acceptor.mem_language, mem_utf8Language]
  exact utf8Automaton_accepts_iff bs

/-- Soundness and completeness of the executable boolean FSM validator `fsmValidate`. -/
theorem fsmValidate_eq_true_iff (bs : List UInt8) :
    fsmValidate bs = true ↔ IsValidUTF8Bytes bs := by
  simp only [fsmValidate, decide_eq_true_eq]
  exact utf8Automaton_mtr_eq_valid_iff bs .valid

/-- Exact equivalence of `utf8DFA` (`Mathlib.Computability.DFA`) with `utf8Language`. -/
theorem utf8DFA_accepts_eq : utf8DFA.accepts = utf8Language := by
  have hfold : ∀ (s : FsmState) (bs : List UInt8),
      utf8DFA.evalFrom s bs = utf8Automaton.mtr s bs := by
    intro s bs
    induction bs generalizing s with
    | nil => rw [DFA.evalFrom_nil, Cslib.FLTS.mtr_nil_eq]
    | cons b rest ih =>
      rw [DFA.evalFrom_cons, utf8Automaton_mtr_cons]
      exact ih (fsmStep s b)
  ext bs
  rw [DFA.mem_accepts, mem_utf8Language]
  change utf8DFA.evalFrom .valid bs = .valid ↔ IsValidUTF8Bytes bs
  rw [hfold]
  exact utf8Automaton_mtr_eq_valid_iff bs .valid

/-- Valid UTF-8 byte sequences form a regular language (`Mathlib` `Language.IsRegular`). -/
theorem utf8Language_isRegular : utf8Language.IsRegular := by
  rw [Language.isRegular_iff]
  exact ⟨FsmState, inferInstance, utf8DFA, utf8DFA_accepts_eq⟩

/-! ### Three-Way Interleaved Split Correctness (`main.tex:449–450`) -/

/-- Correctness of splitting an input into three regions each starting at a leading
(non-continuation) byte for interleaved FSM validation (`main.tex:449–450`). -/
theorem fsmValidate_split3 (s₁ s₂ s₃ : List UInt8)
    (h₂ : ∀ b rest, s₂ = b :: rest → isContinuationByte b = false)
    (h₃ : ∀ b rest, s₃ = b :: rest → isContinuationByte b = false) :
    fsmValidate (s₁ ++ s₂ ++ s₃) = (fsmValidate s₁ && fsmValidate s₂ && fsmValidate s₃) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, fsmValidate_eq_true_iff]
  rw [isValidUTF8Bytes_append_of_leading_iff h₃, isValidUTF8Bytes_append_of_leading_iff h₂]

/-! ### Myhill–Nerode 9-State Minimality (`Cslib.Computability.Languages.MyhillNerode`) -/

/-- Canonical reaching prefix for each of the 9 states of `utf8Automaton`. -/
def stateWitness : FsmState → List UInt8
  | .valid => []
  | .oneMore => [0xC2]
  | .twoMore => [0xE1]
  | .threeMore => [0xF1]
  | .threeByteOverlong => [0xE0]
  | .threeByteSurrogate => [0xED]
  | .fourByteOverlong => [0xF0]
  | .fourByteTooLarge => [0xF4]
  | .error => [0xFF]

/-- Each witness prefix reaches its corresponding state in `utf8Automaton`. -/
theorem utf8Automaton_mtr_stateWitness (s : FsmState) :
    utf8Automaton.mtr utf8Automaton.start (stateWitness s) = s := by
  cases s <;> decide

private theorem exists_distinguishing_suffix :
    ∀ s₁ s₂ : FsmState, s₁ ≠ s₂ →
      ∃ z ∈ ([[], [0x80], [0x80, 0x80], [0xA0, 0x80],
          [0x80, 0x80, 0x80], [0x90, 0x80, 0x80]] : List (List UInt8)),
        decide (utf8Automaton.mtr s₁ z = .valid) ≠ decide (utf8Automaton.mtr s₂ z = .valid) := by
  decide

private theorem stateWitness_nerode_ne {s₁ s₂ : FsmState} (hne : s₁ ≠ s₂) :
    ¬ (utf8Language.NerodeCongruence).r (stateWitness s₁) (stateWitness s₂) := by
  rw [← utf8Automaton_language_eq, Language.da_nerodeCongruence_iff]
  rw [utf8Automaton_mtr_stateWitness s₁, utf8Automaton_mtr_stateWitness s₂]
  intro hall
  obtain ⟨z, _, hne_dec⟩ := exists_distinguishing_suffix s₁ s₂ hne
  have hiff : utf8Automaton.mtr s₁ z = .valid ↔ utf8Automaton.mtr s₂ z = .valid := by
    simpa [utf8Automaton] using hall z
  exact hne_dec (decide_eq_decide.mpr hiff)

/-- Lower bound via `Cslib` Myhill–Nerode (`Language.dfa_num_state_ge`): every finite
deterministic automaton accepting `utf8Language` has at least 9 states. -/
theorem utf8Language_min_states {State : Type*} [Finite State]
    (M : DA.FinAcc State UInt8) (hm : Acceptor.language M = utf8Language) :
    9 ≤ Nat.card State := by
  let ws : Set (List UInt8) := Set.range stateWitness
  have hfin : Finite ws := (Set.finite_range stateWitness).to_subtype
  have hpair : ws.Pairwise (fun x y => ¬ (utf8Language.NerodeCongruence).r x y) := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hne
    exact stateWitness_nerode_ne (fun h => hne (congrArg stateWitness h))
  have hle := Language.dfa_num_state_ge (l := utf8Language) (ws := ws) hpair hm
  have hinj : Function.Injective stateWitness := by
    intro s₁ s₂ h
    by_contra hne
    have := stateWitness_nerode_ne hne
    rw [h] at this
    exact this ((utf8Language.NerodeCongruence).iseqv.refl _)
  have hcard : Nat.card ws = 9 := by
    rw [Nat.card_congr (Equiv.ofInjective stateWitness hinj).symm, card_fsmState]
  omega

/-- The 9-state automaton `utf8Automaton` is a minimal deterministic automaton for
`utf8Language` (`Cslib.Automata.DA.FinAcc.IsMinimalAutomaton`). -/
theorem utf8Automaton_isMinimal :
    utf8Automaton.IsMinimalAutomaton utf8Language := by
  refine ⟨utf8Automaton_language_eq, ?_⟩
  have hfinQ : Finite utf8Language.NerodeQuotient :=
    Language.IsRegular.iff_finite_nerodeQuotient.mp utf8Language_isRegular
  have hge : 9 ≤ Nat.card utf8Language.NerodeQuotient :=
    utf8Language_min_states utf8Language.NerodeCongruenceDA
      (Language.nerodeCongruenceDA_language_eq utf8Language)
  have hle : Nat.card utf8Language.NerodeQuotient ≤ Nat.card FsmState := by
    rw [← utf8Automaton_language_eq]
    exact Language.dfa_num_state_min (M := utf8Automaton)
  rw [card_fsmState] at hle ⊢
  omega

/-- Up to unique state bijection, `utf8Automaton` is the unique minimal DFA recognizing valid
UTF-8 (`Cslib.Automata.DA.FinAcc.unique_minimal`). -/
theorem utf8Automaton_unique_minimal :
    ∃! φ : FsmState ≃ utf8Language.NerodeQuotient,
      ∀ x, φ (utf8Automaton.mtr utf8Automaton.start x) = ⟦ x ⟧ :=
  DA.FinAcc.unique_minimal utf8Language utf8Language_isRegular utf8Automaton_isMinimal

end Papers.arxiv_2010_03090

end
