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
public import Papers.arxiv_2010_03090.Branchy
public import Papers.arxiv_2010_03090.FiniteState
public import Papers.arxiv_2010_03090.LookupTables
public import Papers.arxiv_2010_03090.LookupStream

/-!
# Chunked SIMD `lookup` Validator, Blockwise ASCII Fast Path, and Validator Equivalence

Formalizes the chunked register loop with zero-padding (Sections 6.1–6.3, `main.tex:468–605`),
the blockwise ASCII fast path (Section 6.4, `main.tex:607–615`), invalid 3- and 4-byte pattern
witnesses (`tab:invalid34bytepatterns`, `main.tex:494–508`), and the unified equivalence of all
UTF-8 validators in John Keiser and Daniel Lemire,
*"Validating UTF-8 In Less Than One Instruction Per Byte"* (`arXiv:2010.03090`).

## Main definitions

- `padCount`, `padToMultiple`, `chunkVec`, `toChunks`: zero-padding to a multiple of `w` and
  register-width-generic slicing into `w`-byte SIMD vectors.
- `lookupChunksAux`, `lookupValidate`: the full vectorized `lookup` validator for arbitrary
  register width `w ≥ 3`.
- `isAsciiVec`, `simdOrBlock`, `lookupAsciiChunksAux`, `lookupAsciiValidate`: the Section 6.4
  blockwise ASCII fast path skipping classification on all-ASCII blocks of `m ≥ 1` registers.

## Main results

- `isValidUTF8Bytes_padToMultiple_iff`: trailing zero-padding preserves UTF-8 validity.
- `lookupValidate_eq_true_iff`: soundness and completeness of `lookupValidate w hw` for every
  register width `w ≥ 3`.
- `isAsciiByte_iff_int8_nonneg`, `isAsciiVec_simdOrBlock_iff`: exactness of the signed-byte
  non-negativity check and blockwise bitwise-OR ASCII test (`main.tex:609–612`).
- `lookupAsciiValidate_eq_lookupValidate`, `lookupAsciiValidate_eq_true_iff`: exact equivalence
  and correctness of the Section 6.4 blockwise ASCII fast path for every `w ≥ 3` and `m ≥ 1`.
- `invalid34byte_patterns_rejected`: rejection witnesses for all seven rows of
  Table `tab:invalid34bytepatterns` (`main.tex:500–506`).
- `all_validators_equivalent`, `validators_joint_witness`: unified equivalence across all
  validators in Sections 2–6 and non-degenerate joint witnesses at SSE/NEON and AVX2 widths.
-/

public section

namespace Papers.arxiv_2010_03090

open Cslib.Automata

/-! ### Chunked SIMD `lookup` Validator with Zero-Padding (Sections 6.1–6.3) -/

/-- Number of trailing `0x00` bytes needed to pad length `n` to a multiple of `w`. -/
def padCount (w n : Nat) : Nat :=
  if n % w = 0 then 0 else w - n % w

/-- Pads `bs` with trailing `0x00` (ASCII) bytes so its length is a multiple of `w`
(`main.tex:604`). -/
def padToMultiple (w : Nat) (bs : List UInt8) : List UInt8 :=
  bs ++ List.replicate (padCount w bs.length) 0x00

/-- Zero-padding to a multiple of `w` preserves UTF-8 validity (`main.tex:604`). -/
theorem isValidUTF8Bytes_padToMultiple_iff (w : Nat) (bs : List UInt8) :
    IsValidUTF8Bytes (padToMultiple w bs) ↔ IsValidUTF8Bytes bs := by
  unfold padToMultiple
  apply isValidUTF8Bytes_append_ascii_iff
  intro b hb
  rw [List.mem_replicate] at hb
  rw [hb.2, isAsciiByte_iff]
  decide

private theorem padToMultiple_length_mul {w : Nat} (hw : 0 < w) (bs : List UInt8) :
    (padToMultiple w bs).length / w * w = (padToMultiple w bs).length := by
  unfold padToMultiple padCount
  rw [List.length_append, List.length_replicate]
  split_ifs with h
  · rw [Nat.add_zero]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  · have hmod_lt : bs.length % w < w := Nat.mod_lt _ hw
    have hmod_pos : 0 < bs.length % w := by omega
    have hmod0 : (bs.length + (w - bs.length % w)) % w = 0 := by
      have hdiv := Nat.div_add_mod bs.length w
      have hsum : bs.length + (w - bs.length % w) = w * (bs.length / w + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hsum, Nat.mul_mod_right]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod0)

/-- Extracts the `c`-th `w`-byte SIMD register from `bs` (zero-padded beyond `bs.length`). -/
def chunkVec (w : Nat) (bs : List UInt8) (c : Nat) : SimdVec w :=
  fun i => getByte bs ((c * w + i.val : Nat) : Int)

/-- Splits `padToMultiple w bs` into its sequence of `w`-byte SIMD registers. -/
def toChunks (w : Nat) (bs : List UInt8) : List (SimdVec w) :=
  let padded := padToMultiple w bs
  (List.range (padded.length / w)).map (chunkVec w padded)

private theorem simdPrev_chunkVec {w k : Nat} (hk : k ≤ w) (bs : List UInt8)
    (c : Nat) (i : Fin w) :
    simdPrev k hk (if c = 0 then simdZero else chunkVec w bs (c - 1)) (chunkVec w bs c) i =
      getByte bs (((c * w + i.val : Nat) : Int) - k) := by
  rw [simdPrev_apply]
  split_ifs with hi hc
  · rw [simdZero_apply, getByte_of_neg]
    subst hc; simp only [Nat.zero_mul, Nat.zero_add]; omega
  · unfold chunkVec
    congr 1
    have hmul : (c - 1) * w + (w - k + i.val) = c * w + i.val - k := by
      cases c with
      | zero => exact absurd rfl hc
      | succ c' =>
        simp only [Nat.add_sub_cancel, Nat.succ_mul]
        omega
    have hge : k ≤ c * w + i.val := by
      cases c with
      | zero => exact absurd rfl hc
      | succ c' => rw [Nat.succ_mul]; omega
    rw [hmul]
    omega
  · unfold chunkVec
    congr 1
    dsimp only
    omega

/-- Stateful SIMD loop processing a list of `w`-byte registers, accumulating lane-wise error
flags by bitwise OR and performing the final Section 6.3 `incompleteCheck` (`main.tex:469–475,
604`). -/
def lookupChunksAux {w : Nat} (hw : 3 ≤ w) :
    SimdVec w → SimdVec w → List (SimdVec w) → SimdVec w
  | prev, err, [] => simdOr err (incompleteCheck prev)
  | prev, err, cur :: rest =>
    lookupChunksAux hw cur (simdOr err (lookupStep hw prev cur)) rest

private theorem lookupChunksAux_eq_zero_iff {w : Nat} (hw : 3 ≤ w) :
    ∀ (chunks : List (SimdVec w)) (prev err : SimdVec w),
      lookupChunksAux hw prev err chunks = simdZero ↔
        err = simdZero ∧
        (∀ idx (hidx : idx < chunks.length),
          lookupStep hw (if _h0 : idx = 0 then prev else chunks[idx - 1]'(by omega))
            (chunks[idx]'hidx) = simdZero) ∧
        incompleteCheck (if hne : chunks = [] then prev else chunks.getLast hne) = simdZero := by
  intro chunks
  induction chunks with
  | nil =>
    intro prev err
    simp only [lookupChunksAux, simdOr_eq_zero_iff, List.length_nil, Nat.not_lt_zero,
      IsEmpty.forall_iff, implies_true, true_and, ↓reduceDIte]
  | cons cur rest ih =>
    intro prev err
    simp only [lookupChunksAux]
    rw [ih cur (simdOr err (lookupStep hw prev cur)), simdOr_eq_zero_iff]
    constructor
    · rintro ⟨⟨herr, hstep0⟩, hrest, hinc⟩
      refine ⟨herr, ?_, ?_⟩
      · intro idx hidx
        cases idx with
        | zero => simpa using hstep0
        | succ idx' =>
          have h := hrest idx' (by simpa using hidx)
          cases idx' with
          | zero => simpa using h
          | succ idx'' => simpa using h
      · cases rest with
        | nil => simpa using hinc
        | cons r rs => simpa using hinc
    · rintro ⟨herr, hall, hinc⟩
      refine ⟨⟨herr, ?_⟩, ?_, ?_⟩
      · have h0 := hall 0 (by simp)
        simp only [↓reduceDIte, List.getElem_cons_zero] at h0
        exact h0
      · intro idx hidx
        have h := hall (idx + 1) (by simpa using hidx)
        cases idx with
        | zero => simpa using h
        | succ idx' => simpa using h
      · cases rest with
        | nil => simpa using hinc
        | cons r rs => simpa using hinc

/-- Full vectorized `lookup` UTF-8 validator (Sections 6.1–6.3, `main.tex:458–605`) for arbitrary
SIMD register width `w ≥ 3`. -/
def lookupValidate (w : Nat) (hw : 3 ≤ w) (bs : List UInt8) : Bool :=
  simdIsZero (lookupChunksAux hw simdZero simdZero (toChunks w bs))

/-- Soundness and completeness of the SIMD `lookup` UTF-8 validator (Sections 6.1–6.3) for
every register width `w ≥ 3`. -/
theorem lookupValidate_eq_true_iff (w : Nat) (hw : 3 ≤ w) (bs : List UInt8) :
    lookupValidate w hw bs = true ↔ IsValidUTF8Bytes bs := by
  rw [← isValidUTF8Bytes_padToMultiple_iff w bs, ← lookupStreamValid_iff_isValidUTF8Bytes]
  set padded := padToMultiple w bs
  have hlen : padded.length / w * w = padded.length := padToMultiple_length_mul (by omega) bs
  unfold lookupValidate toChunks
  rw [simdIsZero_eq_true_iff, lookupChunksAux_eq_zero_iff, lookupStreamValid_iff]
  simp only [true_and]
  set q := padded.length / w
  have hchunks_len : ((List.range q).map (chunkVec w padded)).length = q := by simp
  constructor
  · rintro ⟨hall, hinc⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      have hc : i / w < q := by
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [hlen]; exact hi)
      have hstep := hall (i / w) (by simpa [hchunks_len] using hc)
      have hlane := congrFun hstep ⟨i % w, Nat.mod_lt i (by omega)⟩
      have hprev_eq :
          (if _h0 : i / w = 0 then simdZero
            else ((List.range q).map (chunkVec w padded))[i / w - 1]'(by
              rw [hchunks_len]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hc)) =
          (if i / w = 0 then simdZero else chunkVec w padded (i / w - 1)) := by
        split_ifs with h0
        · rfl
        · simp [List.getElem_map, List.getElem_range]
      have hcur_eq : ((List.range q).map (chunkVec w padded))[i / w]'(by
          rw [hchunks_len]; omega) =
          chunkVec w padded (i / w) := by
        simp [List.getElem_map, List.getElem_range]
      rw [hprev_eq, hcur_eq, simdZero_apply, lookupStep_apply_eq_zero_iff,
        simdPrev_chunkVec, simdPrev_chunkVec, simdPrev_chunkVec] at hlane
      have hpos : i / w * w + i % w = i := Nat.div_add_mod' i w
      simpa [chunkVec, hpos] using hlane
    · by_cases hq : q = 0
      · have hplen : padded.length = 0 := by rw [← hlen, hq, Nat.zero_mul]
        rw [hplen]
        simp only [Nat.cast_zero, zero_sub]
        rw [getByte_of_neg (by omega), getByte_of_neg (by omega), getByte_of_neg (by omega)]
        decide
      · have hne : (List.range q).map (chunkVec w padded) ≠ [] := by simp [hq]
        have hlast_eq : ((List.range q).map (chunkVec w padded)).getLast hne =
            chunkVec w padded (q - 1) := by
          rw [List.getLast_eq_getElem]
          simp [List.getElem_map, List.getElem_range]
        rw [dite_eq_right hne, hlast_eq, incompleteCheck_eq_zero_iff hw] at hinc
        have hqmul : (q - 1) * w + w = padded.length := by
          have hq1 : (q - 1) + 1 = q := by omega
          rw [← Nat.add_one_mul, hq1, hlen]
        have h1 : (((q - 1) * w + (w - 1) : Nat) : Int) = (padded.length : Int) - 1 := by omega
        have h2 : (((q - 1) * w + (w - 2) : Nat) : Int) = (padded.length : Int) - 2 := by omega
        have h3 : (((q - 1) * w + (w - 3) : Nat) : Int) = (padded.length : Int) - 3 := by omega
        unfold chunkVec at hinc
        simpa [h1, h2, h3] using hinc
  · rintro ⟨hstream, hend⟩
    constructor
    · intro idx hidx
      have hqidx : idx < q := by simpa [hchunks_len] using hidx
      have hprev_eq :
          (if _h0 : idx = 0 then simdZero
            else ((List.range q).map (chunkVec w padded))[idx - 1]'(by
              rw [hchunks_len]; omega)) =
          (if idx = 0 then simdZero else chunkVec w padded (idx - 1)) := by
        split_ifs with h0
        · rfl
        · simp [List.getElem_map, List.getElem_range]
      have hcur_eq : ((List.range q).map (chunkVec w padded))[idx]'(by
          rw [hchunks_len]; omega) =
          chunkVec w padded idx := by
        simp [List.getElem_map, List.getElem_range]
      rw [hprev_eq, hcur_eq]
      funext i
      rw [simdZero_apply, lookupStep_apply_eq_zero_iff,
        simdPrev_chunkVec, simdPrev_chunkVec, simdPrev_chunkVec]
      have hlt : idx * w + i.val < padded.length := by
        have h1 : (idx + 1) * w ≤ q * w := Nat.mul_le_mul_right w (by omega)
        rw [Nat.succ_mul] at h1
        omega
      simpa [chunkVec] using hstream (idx * w + i.val) hlt
    · by_cases hq : q = 0
      · have hempty : (List.range q).map (chunkVec w padded) = [] := by simp [hq]
        rw [dite_eq_left hempty, incompleteCheck_eq_zero_iff hw]
        simp only [simdZero_apply]
        decide
      · have hne : (List.range q).map (chunkVec w padded) ≠ [] := by simp [hq]
        have hlast_eq : ((List.range q).map (chunkVec w padded)).getLast hne =
            chunkVec w padded (q - 1) := by
          rw [List.getLast_eq_getElem]
          simp [List.getElem_map, List.getElem_range]
        rw [dite_eq_right hne, hlast_eq, incompleteCheck_eq_zero_iff hw]
        have hqmul : (q - 1) * w + w = padded.length := by
          have hq1 : (q - 1) + 1 = q := by omega
          rw [← Nat.add_one_mul, hq1, hlen]
        have h1 : (((q - 1) * w + (w - 1) : Nat) : Int) = (padded.length : Int) - 1 := by omega
        have h2 : (((q - 1) * w + (w - 2) : Nat) : Int) = (padded.length : Int) - 2 := by omega
        have h3 : (((q - 1) * w + (w - 3) : Nat) : Int) = (padded.length : Int) - 3 := by omega
        unfold chunkVec
        simpa [h1, h2, h3] using hend

/-! ### Section 6.4 Blockwise ASCII Fast Path (`main.tex:607–615`) -/

private theorem ascii_int8_lo :
    ∀ k : Fin 128, UInt8.ofNat k.val < 0x80 ∧ (0 : Int8) ≤ (UInt8.ofNat k.val).toInt8 := by
  decide

private theorem ascii_int8_hi :
    ∀ k : Fin 128, ¬ (UInt8.ofNat (k.val + 128) < 0x80) ∧
      ¬ ((0 : Int8) ≤ (UInt8.ofNat (k.val + 128)).toInt8) := by
  decide

/-- Exact signed-byte criterion (`main.tex:612`): a byte `b` is ASCII (`< 0x80`) iff its
two's-complement signed 8-bit interpretation `b.toInt8` is non-negative (`≥ 0`).
(Documents and corrects the prose slip at `main.tex:609` writing "negative" instead of
"non-negative", matching `main.tex:612`.) -/
theorem isAsciiByte_iff_int8_nonneg (b : UInt8) :
    isAsciiByte b = true ↔ (0 : Int8) ≤ b.toInt8 := by
  rw [isAsciiByte_iff]
  by_cases hlt : b.toNat < 128
  · have hb : b = UInt8.ofNat (⟨b.toNat, hlt⟩ : Fin 128).val := by simp
    rw [hb]
    have ⟨h1, h2⟩ := ascii_int8_lo ⟨b.toNat, hlt⟩
    exact ⟨fun _ => h2, fun _ => h1⟩
  · have hlt2 : b.toNat - 128 < 128 := by have := b.toNat_lt; omega
    have hb : b = UInt8.ofNat ((⟨b.toNat - 128, hlt2⟩ : Fin 128).val + 128) := by
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat']
      dsimp only
      have := b.toNat_lt
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hb]
    have ⟨h1, h2⟩ := ascii_int8_hi ⟨b.toNat - 128, hlt2⟩
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

/-- Bitwise OR of two bytes is ASCII iff both bytes are ASCII (`main.tex:612`). -/
theorem isAsciiByte_or_iff (a b : UInt8) :
    isAsciiByte (a ||| b) = true ↔ isAsciiByte a = true ∧ isAsciiByte b = true := by
  simp only [isAsciiByte_iff]
  have hmsb : ∀ x : UInt8, x < 0x80 ↔ x.toBitVec.getLsbD 7 = false := by
    intro x
    rw [UInt8.lt_iff_toNat_lt, BitVec.getLsbD_eq_getElem (by omega),
      BitVec.getElem_eq_testBit_toNat, UInt8.toNat_toBitVec, Nat.testBit_eq_decide_div_mod_eq]
    have hlt : x.toNat < 256 := x.toNat_lt
    simp only [UInt8.toNat_ofNat, Nat.reducePow, decide_eq_false_iff_not]
    omega
  rw [hmsb, hmsb, hmsb, UInt8.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_false_iff]

/-- Returns `true` iff every lane of SIMD register `v` is an ASCII byte (`< 0x80`). -/
def isAsciiVec {w : Nat} (v : SimdVec w) : Bool :=
  (List.finRange w).all fun i => isAsciiByte (v i)

/-- `isAsciiVec v = true` iff every lane of `v` is strictly less than `0x80`. -/
theorem isAsciiVec_eq_true_iff {w : Nat} (v : SimdVec w) :
    isAsciiVec v = true ↔ ∀ i : Fin w, v i < 0x80 := by
  simp [isAsciiVec, List.all_eq_true, isAsciiByte_iff]

/-- Bitwise OR of a block of SIMD registers (`main.tex:612`). -/
def simdOrBlock {w : Nat} (block : List (SimdVec w)) : SimdVec w :=
  block.foldl simdOr simdZero

/-- Correctness of the Section 6.4 blockwise bitwise-OR ASCII test (`main.tex:612`):
the bitwise OR of a block of SIMD registers is all ASCII iff every register in the block is all
ASCII. -/
theorem isAsciiVec_simdOrBlock_iff {w : Nat} (block : List (SimdVec w)) :
    isAsciiVec (simdOrBlock block) = true ↔ ∀ v ∈ block, isAsciiVec v = true := by
  have hfold : ∀ (l : List (SimdVec w)) (acc : SimdVec w),
      isAsciiVec (l.foldl simdOr acc) = true ↔
        isAsciiVec acc = true ∧ ∀ v ∈ l, isAsciiVec v = true := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons v vs ih =>
      intro acc
      rw [List.foldl_cons, ih]
      have hor : isAsciiVec (simdOr acc v) = true ↔
          isAsciiVec acc = true ∧ isAsciiVec v = true := by
        simp only [isAsciiVec_eq_true_iff, simdOr_apply]
        constructor
        · intro h
          exact ⟨fun i => isAsciiByte_iff.mp ((isAsciiByte_or_iff (acc i) (v i)).mp
              (isAsciiByte_iff.mpr (h i))).1,
            fun i => isAsciiByte_iff.mp ((isAsciiByte_or_iff (acc i) (v i)).mp
              (isAsciiByte_iff.mpr (h i))).2⟩
        · rintro ⟨ha, hv⟩ i
          exact isAsciiByte_iff.mp ((isAsciiByte_or_iff (acc i) (v i)).mpr
            ⟨isAsciiByte_iff.mpr (ha i), isAsciiByte_iff.mpr (hv i)⟩)
      rw [hor]
      simp only [List.mem_cons, forall_eq_or_imp, and_assoc]
  unfold simdOrBlock
  rw [hfold]
  have hzero : isAsciiVec (simdZero (w := w)) = true := by
    rw [isAsciiVec_eq_true_iff]
    intro _; rw [simdZero_apply]; decide
  simp [hzero]

/-- Any all-ASCII register satisfies `incompleteCheck v = simdZero`. -/
theorem incompleteCheck_of_ascii {w : Nat} (hw : 3 ≤ w) {v : SimdVec w}
    (hv : isAsciiVec v = true) :
    incompleteCheck v = simdZero := by
  rw [isAsciiVec_eq_true_iff] at hv
  rw [incompleteCheck_eq_zero_iff hw]
  have h1 := hv ⟨w - 1, by omega⟩
  have h2 := hv ⟨w - 2, by omega⟩
  have h3 := hv ⟨w - 3, by omega⟩
  simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h1 h2 h3 ⊢
  omega

/-- When `prev` is all ASCII, `lookupStep hw prev cur` is identically equal to
`lookupStep hw simdZero cur` (`main.tex:609–612`). -/
theorem lookupStep_ascii_prev_eq {w : Nat} (hw : 3 ≤ w) {prev : SimdVec w}
    (hprev : isAsciiVec prev = true) (cur : SimdVec w) :
    lookupStep hw prev cur = lookupStep hw simdZero cur := by
  rw [isAsciiVec_eq_true_iff] at hprev
  funext i
  rw [lookupStep_apply, lookupStep_apply, mustBe23_apply, mustBe23_apply]
  have hcls : classifyPair (simdPrev 1 (by omega) prev cur i) (cur i) =
      classifyPair (simdPrev 1 (by omega) simdZero cur i) (cur i) := by
    rw [simdPrev_apply, simdPrev_apply]
    split_ifs with h
    · rw [simdZero_apply]
      exact classifyPair_ascii_left (hprev _) (cur i)
    · rfl
  have hm2 : (0xE0 ≤ simdPrev 2 (by omega) prev cur i) ↔
      (0xE0 ≤ simdPrev 2 (by omega) simdZero cur i) := by
    rw [simdPrev_apply, simdPrev_apply]
    split_ifs with h
    · have hp := hprev ⟨w - 2 + i.val, by omega⟩
      rw [simdZero_apply]
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hp ⊢
      omega
    · exact Iff.rfl
  have hm3 : (0xF0 ≤ simdPrev 3 hw prev cur i) ↔
      (0xF0 ≤ simdPrev 3 hw simdZero cur i) := by
    rw [simdPrev_apply, simdPrev_apply]
    split_ifs with h
    · have hp := hprev ⟨w - 3 + i.val, by omega⟩
      rw [simdZero_apply]
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hp ⊢
      omega
    · exact Iff.rfl
  rw [hcls]
  simp only [hm2, hm3]

/-- When `cur` is all ASCII, `lookupStep hw prev cur = simdZero` iff
`incompleteCheck prev = simdZero` (`main.tex:610–611`). -/
theorem lookupStep_eq_zero_of_ascii_cur {w : Nat} (hw : 3 ≤ w) (prev : SimdVec w)
    {cur : SimdVec w} (hcur : isAsciiVec cur = true) :
    lookupStep hw prev cur = simdZero ↔ incompleteCheck prev = simdZero := by
  rw [isAsciiVec_eq_true_iff] at hcur
  rw [incompleteCheck_eq_zero_iff hw]
  simp only [funext_iff, simdZero_apply, lookupStep_apply_eq_zero_iff]
  have hnot2c : ∀ b (i : Fin w), ¬ IsTwoContinuations b (cur i) := by
    intro b i h2c
    have hci := ((isTwoContinuations_iff b (cur i)).mp h2c).2
    rw [isContinuationByte_iff] at hci
    have hlt := hcur i
    simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hci hlt
    omega
  constructor
  · intro hall
    have h0 := hall ⟨0, by omega⟩
    have hp1 : simdPrev 1 (by omega) prev cur ⟨0, by omega⟩ = prev ⟨w - 1, by omega⟩ := by
      simp [simdPrev_apply]
    have hp2 : simdPrev 2 (by omega) prev cur ⟨0, by omega⟩ = prev ⟨w - 2, by omega⟩ := by
      simp [simdPrev_apply]
    have hp3 : simdPrev 3 hw prev cur ⟨0, by omega⟩ = prev ⟨w - 3, by omega⟩ := by
      simp [simdPrev_apply]
    rw [hp1, hp2, hp3] at h0
    have hlt1 : prev ⟨w - 1, by omega⟩ < 0xC0 :=
      (not_isTwoByteError_of_ascii_right_iff _ (hcur ⟨0, by omega⟩)).mp h0.1
    have hnot23 : ¬ (0xE0 ≤ prev ⟨w - 2, by omega⟩ ∨ 0xF0 ≤ prev ⟨w - 3, by omega⟩) :=
      fun hor => hnot2c _ _ (h0.2.mpr hor)
    simp only [not_or, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hnot23 ⊢
    exact ⟨hlt1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩ i
    rw [not_isTwoByteError_of_ascii_right_iff _ (hcur i)]
    constructor
    · rw [simdPrev_apply]
      split_ifs with hi
      · have hi0 : i.val = 0 := by omega
        have heq : (⟨w - 1 + i.val, by omega⟩ : Fin w) = ⟨w - 1, by omega⟩ := by
          apply Fin.ext; simp [hi0]
        rw [heq]; exact h1
      · have hci := hcur ⟨i.val - 1, by omega⟩
        simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hci ⊢; omega
    · constructor
      · intro h2c; exact absurd h2c (hnot2c _ _)
      · intro hor
        exfalso
        rcases hor with hor2 | hor3
        · rw [simdPrev_apply] at hor2
          split_ifs at hor2 with hi
          · have hcases : i.val = 0 ∨ i.val = 1 := by omega
            rcases hcases with hi0 | hi1
            · have heq : (⟨w - 2 + i.val, by omega⟩ : Fin w) = ⟨w - 2, by omega⟩ := by
                apply Fin.ext; simp [hi0]
              rw [heq] at hor2
              simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h2 hor2
              omega
            · have heq : (⟨w - 2 + i.val, by omega⟩ : Fin w) = ⟨w - 1, by omega⟩ := by
                apply Fin.ext; simp [hi1]; omega
              rw [heq] at hor2
              simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h1 hor2
              omega
          · have hci := hcur ⟨i.val - 2, by omega⟩
            simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hci hor2
            omega
        · rw [simdPrev_apply] at hor3
          split_ifs at hor3 with hi
          · have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
            rcases hcases with hi0 | hi1 | hi2
            · have heq : (⟨w - 3 + i.val, by omega⟩ : Fin w) = ⟨w - 3, by omega⟩ := by
                apply Fin.ext; simp [hi0]
              rw [heq] at hor3
              simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h3 hor3
              omega
            · have heq : (⟨w - 3 + i.val, by omega⟩ : Fin w) = ⟨w - 2, by omega⟩ := by
                apply Fin.ext; simp [hi1]; omega
              rw [heq] at hor3
              simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h2 hor3
              omega
            · have heq : (⟨w - 3 + i.val, by omega⟩ : Fin w) = ⟨w - 1, by omega⟩ := by
                apply Fin.ext; simp [hi2]; omega
              rw [heq] at hor3
              simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h1 hor3
              omega
          · have hci := hcur ⟨i.val - 3, by omega⟩
            simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at hci hor3
            omega

/-- Processes SIMD registers in blocks of `m` registers (`main.tex:609–612`): when a full block
of `m` registers has an all-ASCII bitwise OR, checks `incompleteCheck prev`, skips `lookupStep`
for the entire block, and resets `prev := simdZero`; otherwise processes the block lane-by-lane.
-/
def lookupAsciiChunksAux {w : Nat} (hw : 3 ≤ w) (m : Nat) (hm : 1 ≤ m) :
    SimdVec w → SimdVec w → List (SimdVec w) → SimdVec w
  | prev, err, [] => simdOr err (incompleteCheck prev)
  | prev, err, cur :: rest =>
    let block := (cur :: rest).take m
    let tail := (cur :: rest).drop m
    if block.length = m ∧ isAsciiVec (simdOrBlock block) = true then
      lookupAsciiChunksAux hw m hm simdZero (simdOr err (incompleteCheck prev)) tail
    else
      let state := block.foldl
        (fun (pe : SimdVec w × SimdVec w) v => (v, simdOr pe.2 (lookupStep hw pe.1 v)))
        (prev, err)
      lookupAsciiChunksAux hw m hm state.1 state.2 tail
termination_by _ _ chunks => chunks.length
decreasing_by
  · simp only [List.length_drop, List.length_cons]; omega
  · simp only [List.length_drop, List.length_cons]; omega

private theorem lookupChunksAux_append {w : Nat} (hw : 3 ≤ w) :
    ∀ (l₁ l₂ : List (SimdVec w)) (prev err : SimdVec w),
      lookupChunksAux hw prev err (l₁ ++ l₂) =
        let state := l₁.foldl
          (fun (pe : SimdVec w × SimdVec w) v => (v, simdOr pe.2 (lookupStep hw pe.1 v)))
          (prev, err)
        lookupChunksAux hw state.1 state.2 l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ prev err; rfl
  | cons v vs ih =>
    intro l₂ prev err
    simp only [List.cons_append, lookupChunksAux, List.foldl_cons]
    exact ih l₂ v (simdOr err (lookupStep hw prev v))

private theorem lookupChunksAux_ascii_prev_eq_zero_iff {w : Nat} (hw : 3 ≤ w)
    (chunks : List (SimdVec w)) {prev : SimdVec w} (hprev : isAsciiVec prev = true)
    (err : SimdVec w) :
    lookupChunksAux hw prev err chunks = simdZero ↔
      lookupChunksAux hw simdZero err chunks = simdZero := by
  cases chunks with
  | nil =>
    simp only [lookupChunksAux, simdOr_eq_zero_iff]
    have h1 : incompleteCheck prev = simdZero := incompleteCheck_of_ascii hw hprev
    have h0 : incompleteCheck (simdZero (w := w)) = simdZero := by
      apply incompleteCheck_of_ascii hw
      rw [isAsciiVec_eq_true_iff]; intro _; rw [simdZero_apply]; decide
    simp [h1, h0]
  | cons cur rest =>
    simp only [lookupChunksAux]
    rw [lookupStep_ascii_prev_eq hw hprev cur]

private theorem lookupChunksAux_ascii_block_eq_zero_iff {w : Nat} (hw : 3 ≤ w) :
    ∀ (block tail : List (SimdVec w)) (prev err : SimdVec w),
      block ≠ [] →
      (∀ v ∈ block, isAsciiVec v = true) →
      (lookupChunksAux hw prev err (block ++ tail) = simdZero ↔
        lookupChunksAux hw simdZero (simdOr err (incompleteCheck prev)) tail = simdZero) := by
  intro block
  induction block with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons v vs ih =>
    intro tail prev err _ hall
    have hv : isAsciiVec v = true := hall v (List.mem_cons_self ..)
    simp only [List.cons_append, lookupChunksAux]
    have hstep_iff : simdOr err (lookupStep hw prev v) = simdZero ↔
        simdOr err (incompleteCheck prev) = simdZero := by
      rw [simdOr_eq_zero_iff, simdOr_eq_zero_iff, lookupStep_eq_zero_of_ascii_cur hw prev hv]
    cases vs with
    | nil =>
      simp only [List.nil_append]
      rw [lookupChunksAux_ascii_prev_eq_zero_iff hw tail hv]
      rw [lookupChunksAux_eq_zero_iff, lookupChunksAux_eq_zero_iff, hstep_iff]
    | cons v' vs' =>
      have hall' : ∀ u ∈ v' :: vs', isAsciiVec u = true :=
        fun u hu => hall u (List.mem_cons_of_mem v hu)
      rw [ih tail v (simdOr err (lookupStep hw prev v)) (List.cons_ne_nil _ _) hall']
      rw [incompleteCheck_of_ascii hw hv, simdOr_simdZero]
      rw [lookupChunksAux_eq_zero_iff, lookupChunksAux_eq_zero_iff, hstep_iff]

private theorem lookupAsciiChunksAux_eq_zero_iff {w : Nat} (hw : 3 ≤ w) (m : Nat) (hm : 1 ≤ m) :
    ∀ (n : Nat) (chunks : List (SimdVec w)), chunks.length ≤ n →
      ∀ (prev err : SimdVec w),
        lookupAsciiChunksAux hw m hm prev err chunks = simdZero ↔
          lookupChunksAux hw prev err chunks = simdZero := by
  intro n
  induction n with
  | zero =>
    intro chunks hlen prev err
    have hempty : chunks = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hempty
    simp [lookupAsciiChunksAux, lookupChunksAux]
  | succ n ih =>
    intro chunks hlen prev err
    cases chunks with
    | nil => simp [lookupAsciiChunksAux, lookupChunksAux]
    | cons cur rest =>
      rw [lookupAsciiChunksAux.eq_2]
      set full := cur :: rest
      set block := full.take m
      set tail := full.drop m
      have hsplit : full = block ++ tail := (List.take_append_drop m full).symm
      have htail_len : tail.length ≤ n := by
        simp only [tail, full, List.length_drop, List.length_cons] at hlen ⊢
        omega
      split_ifs with hfast
      · rw [ih tail htail_len simdZero (simdOr err (incompleteCheck prev))]
        have hne : block ≠ [] := by
          intro heq
          have := hfast.1
          rw [heq, List.length_nil] at this
          omega
        have hall : ∀ v ∈ block, isAsciiVec v = true :=
          (isAsciiVec_simdOrBlock_iff block).mp hfast.2
        conv_rhs => rw [hsplit]
        exact (lookupChunksAux_ascii_block_eq_zero_iff hw block tail prev err hne hall).symm
      · rw [ih tail htail_len]
        conv_rhs => rw [hsplit, lookupChunksAux_append]

/-- Section 6.4 SIMD `lookup` UTF-8 validator with blockwise ASCII fast path (`main.tex:607–615`),
for arbitrary register width `w ≥ 3` and block size `m ≥ 1` (e.g. 64-byte blocks via `w = 32,
m = 2` for AVX2 or `w = 16, m = 4` for SSE/NEON). -/
def lookupAsciiValidate (w m : Nat) (hw : 3 ≤ w) (hm : 1 ≤ m) (bs : List UInt8) : Bool :=
  simdIsZero (lookupAsciiChunksAux hw m hm simdZero simdZero (toChunks w bs))

/-- The Section 6.4 blockwise ASCII fast path computes the exact same Boolean result as
`lookupValidate` on every byte list. -/
theorem lookupAsciiValidate_eq_lookupValidate (w m : Nat) (hw : 3 ≤ w) (hm : 1 ≤ m)
    (bs : List UInt8) :
    lookupAsciiValidate w m hw hm bs = lookupValidate w hw bs := by
  apply Bool.eq_iff_iff.mpr
  unfold lookupAsciiValidate lookupValidate
  rw [simdIsZero_eq_true_iff, simdIsZero_eq_true_iff]
  exact lookupAsciiChunksAux_eq_zero_iff hw m hm (toChunks w bs).length (toChunks w bs)
    (Nat.le_refl _) simdZero simdZero

/-- Soundness and completeness of the Section 6.4 blockwise ASCII fast-path validator for every
SIMD register width `w ≥ 3` and block size `m ≥ 1`. -/
theorem lookupAsciiValidate_eq_true_iff (w m : Nat) (hw : 3 ≤ w) (hm : 1 ≤ m) (bs : List UInt8) :
    lookupAsciiValidate w m hw hm bs = true ↔ IsValidUTF8Bytes bs := by
  rw [lookupAsciiValidate_eq_lookupValidate, lookupValidate_eq_true_iff]

/-! ### Invalid 3- and 4-Byte Pattern Witnesses and Overall Equivalence -/

/-- Concrete witnesses for all seven rows of Table `tab:invalid34bytepatterns`
(`main.tex:500–506`): Extra 3rd Byte (`110 | 10 | 10`), Extra 4th Byte (`1110 | 10 | 10 | 10`),
Extra 5th Byte (`10 | 10 | 10 | 10`), Missing 3rd Byte (followed by ASCII or multi-byte lead),
and Missing 4th Byte (followed by ASCII or multi-byte lead) are all rejected by `lookupValidate`. -/
theorem invalid34byte_patterns_rejected :
    ∀ bs ∈ ([
      [0xC2, 0x80, 0x80],
      [0xE1, 0x80, 0x80, 0x80],
      [0xF0, 0x90, 0x80, 0x80, 0x80],
      [0xE1, 0x80, 0x41],
      [0xE1, 0x80, 0xC2, 0x80],
      [0xF0, 0x90, 0x80, 0x41],
      [0xF0, 0x90, 0x80, 0xC2, 0x80]
    ] : List (List UInt8)),
      lookupValidate 16 (by omega) bs = false ∧ ¬ IsValidUTF8Bytes bs := by
  intro bs hbs
  have hinvalid : bs.toByteArray.validateUTF8 = false := by
    revert bs hbs
    decide
  have hnot : ¬ IsValidUTF8Bytes bs := by
    rw [isValidUTF8Bytes_iff_validateUTF8, hinvalid]
    decide
  refine ⟨?_, hnot⟩
  rw [Bool.eq_false_iff, ne_eq, lookupValidate_eq_true_iff 16 (by omega) bs]
  exact hnot

/-- Unified equivalence theorem: for every byte list `bs`, every register width `w ≥ 3`, and
every ASCII fast-path block size `m ≥ 1`, canonical UTF-8 validity (`IsValidUTF8Bytes`), the
repaired Section 4 branchy validator (`branchyValidate`), `branchy-ascii` (`branchyAsciiValidate`),
the Section 5 nine-state automaton (`Acceptor.Accepts utf8Automaton` and `fsmValidate`), the
Section 6 SIMD `lookup` validator (`lookupValidate`), and its Section 6.4 blockwise ASCII fast
path (`lookupAsciiValidate`) all agree. -/
theorem all_validators_equivalent (w m : Nat) (hw : 3 ≤ w) (hm : 1 ≤ m) (bs : List UInt8) :
    (IsValidUTF8Bytes bs ↔ branchyValidate bs = true) ∧
    (IsValidUTF8Bytes bs ↔ branchyAsciiValidate bs = true) ∧
    (IsValidUTF8Bytes bs ↔ Acceptor.Accepts utf8Automaton bs) ∧
    (IsValidUTF8Bytes bs ↔ fsmValidate bs = true) ∧
    (IsValidUTF8Bytes bs ↔ lookupValidate w hw bs = true) ∧
    (IsValidUTF8Bytes bs ↔ lookupAsciiValidate w m hw hm bs = true) :=
  ⟨(branchyValidate_eq_true_iff bs).symm,
   (branchyAsciiValidate_eq_true_iff bs).symm,
   (utf8Automaton_accepts_iff bs).symm,
   (fsmValidate_eq_true_iff bs).symm,
   (lookupValidate_eq_true_iff w hw bs).symm,
   (lookupAsciiValidate_eq_true_iff w m hw hm bs).symm⟩

/-- Non-degenerate joint witness evaluating all validators at SSE/NEON (`w = 16, m = 4`, 64-byte
blocks) and AVX2 (`w = 32, m = 2`, 64-byte blocks) on a valid multi-width UTF-8 stream
(1-, 2-, 3-, and 4-byte characters) and on an invalid 4-byte overlong stream. -/
theorem validators_joint_witness :
    let validStream : List UInt8 :=
      [0x39, 0xC3, 0xA7, 0xE9, 0x8F, 0xA1, 0xF0, 0x9F, 0x98, 0x80, 0x00]
    let invalidStream : List UInt8 := [0xF0, 0x8F, 0x80, 0x80]
    (IsValidUTF8Bytes validStream ∧
      branchyValidate validStream = true ∧
      branchyAsciiValidate validStream = true ∧
      fsmValidate validStream = true ∧
      lookupValidate 16 (by omega) validStream = true ∧
      lookupAsciiValidate 16 4 (by omega) (by omega) validStream = true ∧
      lookupValidate 32 (by omega) validStream = true ∧
      lookupAsciiValidate 32 2 (by omega) (by omega) validStream = true) ∧
    (¬ IsValidUTF8Bytes invalidStream ∧
      lookupAsciiValidate 32 2 (by omega) (by omega) invalidStream = false) := by
  intro validStream invalidStream
  refine ⟨?_, ?_⟩
  · have hv : IsValidUTF8Bytes validStream := by
      rw [isValidUTF8Bytes_iff_validateUTF8]; decide
    have heq16 := all_validators_equivalent 16 4 (by omega) (by omega) validStream
    have heq32 := all_validators_equivalent 32 2 (by omega) (by omega) validStream
    exact ⟨hv, heq16.1.mp hv, heq16.2.1.mp hv, heq16.2.2.2.1.mp hv,
      heq16.2.2.2.2.1.mp hv, heq16.2.2.2.2.2.mp hv, heq32.2.2.2.2.1.mp hv,
      heq32.2.2.2.2.2.mp hv⟩
  · have hnot : ¬ IsValidUTF8Bytes invalidStream := by
      rw [isValidUTF8Bytes_iff_validateUTF8]; decide
    refine ⟨hnot, ?_⟩
    rw [Bool.eq_false_iff, ne_eq, lookupAsciiValidate_eq_true_iff 32 2 (by omega) (by omega)]
    exact hnot

end Papers.arxiv_2010_03090

end
