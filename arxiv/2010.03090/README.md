# Validating UTF-8 In Less Than One Instruction Per Byte (`arXiv:2010.03090`)

Lean 4 formalization of the UTF-8 specification, validation algorithms, automaton minimality, and
vectorized SIMD `lookup` correctness proofs from John Keiser and Daniel Lemire,
*"Validating UTF-8 In Less Than One Instruction Per Byte"*.

## Source & Attribution

- **Title**: *Validating UTF-8 In Less Than One Instruction Per Byte*
- **Author(s)**: John Keiser, Daniel Lemire
- **Copyright**: Copyright © 2020 John Keiser, Daniel Lemire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.03090 (`arXiv:2010.03090`); DOI: https://doi.org/10.1002/spe.2920
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Overview

All formal declarations live under `namespace Papers.arxiv_2010_03090` and reuse canonical
upstream carriers from Lean 4 core (`ByteArray.IsValidUTF8`, `String.utf8EncodeChar`,
`ByteArray.validateUTF8`, `UInt8.isUTF8ContinuationByte`), `Cslib` (`Cslib.Automata.DA.FinAcc`,
`Cslib.Automata.Acceptor`, `Cslib.Computability.Languages.MyhillNerode`), and `Mathlib`
(`Language`, `DFA`, `Language.IsRegular`).

| Module | Paper Section | Main Formalized Content |
|---|---|---|
| `UTF8Spec.lean` | Sections 2–3 | Canonical UTF-8 validity (`IsValidUTF8Bytes`), Table 1 byte ranges (`IsValid1Byte`–`IsValid4Byte`), equivalence with the 6 Section 3 rules (`isValidUTF8CharBytes_iff_six_rules`), normalization (`utf8Encode_injective`), lexicographic order preservation (`utf8Encode_lex_iff`), BOM & Tables 2–4 examples. |
| `Branchy.lean` | Section 4 | Literal printed Algorithm 1 (`branchyValidatePrinted`) with 3 counterexamples, repaired validator (`branchyValidate_eq_true_iff`), 8- and 16-byte masked `branchy-ascii` fast path (`isAsciiWord8_eq_true_iff`, `isAsciiWord16_eq_true_iff`, `branchyAsciiValidate_eq_true_iff`). |
| `FiniteState.lean` | Section 5 | 9-state automaton (`utf8Automaton`, `utf8DFA`), 256+108 two-table implementation (`fsmStepTwoTable_eq_fsmStep`), soundness & completeness (`utf8Automaton_accepts_iff`, `fsmValidate_eq_true_iff`), 3-way leading-byte split (`fsmValidate_split3`), and `Cslib` Myhill–Nerode 9-state minimality (`utf8Language_min_states`, `utf8Automaton_isMinimal`, `utf8Automaton_unique_minimal`). |
| `LookupTables.lean` | Section 6.1 | Nibble extractors (`hiNibble`, `loNibble`), 16-entry lookup tables (`table1`, `table2`, `table3`), Figure 1 `classifyPair`, exact bit-by-bit characterization across all 65,536 byte pairs (`classifyPair_bit0_iff`–`classifyPair_bit7_iff`, `classifyPair_errBits_zero_iff`), ASCII left-invariance (`classifyPair_ascii_left`), exact Table 9 verification (`table9_illustration_exact`), and Table 8 boundary sharpness (`table8_boundary_sharpness`). |
| `LookupStream.lean` | Sections 6.1–6.3 | Width-generic SIMD model (`SimdVec w`, `w ≥ 3`), saturated subtraction (`subSat_pos_iff`, `subSat_0xDF_ne_zero_iff`, `subSat_0xEF_ne_zero_iff`), `mustBe23`, `lookupStep_apply_eq_zero_iff`, Section 6.3 `incompleteCheck_eq_zero_iff`, stream-level equivalence (`lookupStreamValid_iff_isValidUTF8Bytes`), and exact Table 9 `mustBe23`/`lookupStep` check (`table9_lookupStep_zero`). |
| `LookupAlgorithm.lean` | Sections 6.1–6.4 | Zero-padding (`isValidUTF8Bytes_padToMultiple_iff`), chunked SIMD `lookupValidate_eq_true_iff` for all `w ≥ 3`, Section 6.4 signed-byte and blockwise bitwise-OR ASCII fast path (`isAsciiByte_iff_int8_nonneg`, `isAsciiVec_simdOrBlock_iff`, `lookupAsciiValidate_eq_true_iff` for all `w ≥ 3, m ≥ 1`), Table 7 (`tab:invalid34bytepatterns`) rejection (`invalid34byte_patterns_rejected`), unified validator equivalence (`all_validators_equivalent`), and joint witnesses (`validators_joint_witness`). |

**Scope note on Section 7 (Experiments):** Section 7 (`main.tex:617–818`) reports empirical CPU
throughput and instruction-count benchmarks on Intel Skylake and AMD Rome processors. As empirical
hardware measurements rather than mathematical claims, Section 7 is outside the scope of this
deductive formalization; every mathematical specification, algorithm, table, and correctness
property in Sections 2–6 is formalized unconditionally.

## Formalization Notes

During formalization of `main.tex` (`arXiv:2010.03090`), we
identified and resolved the following minor typographical discrepancies in the source text, each
documented with compiling Lean witnesses:

1. **Algorithm 1 (`algo:branchvalidation`) 4-byte continuation ranges (`main.tex:369, 376`):**
   - For leading byte `0xF0`, line 369 prints `c₁ ∈ 10|000000..011111` (`0x80..0x9F`) instead of
     `10|000000..001111` (`0x80..0x8F`), causing the literal printed pseudocode to reject all
     valid `U+010000..U+01FFFF` characters (including `U+010000` and Table 2's smiley `U+1F600`).
     Witnessed by `Papers.arxiv_2010_03090.branchyValidatePrinted_rejects_valid_u10000` and
     `Papers.arxiv_2010_03090.branchyValidatePrinted_rejects_valid_smiley`.
   - For leading byte `0xF4`, line 376 prints `c₁ ∈ 10|100000..111111` (`0xA0..0xBF`) instead of
     `10|010000..111111` (`0x90..0xBF`), causing the literal printed pseudocode to accept invalid
     code points `U+110000..U+11FFFF` (including Table 4's `0xF4 0x90 0x80 0x80`). Witnessed by
     `Papers.arxiv_2010_03090.branchyValidatePrinted_accepts_invalid_u110000`.
   - The repaired validator `Papers.arxiv_2010_03090.branchyValidate` uses the RFC 3629 /
     Table 1 / Table 5 ranges and is proved sound and complete in `branchyValidate_eq_true_iff`.

2. **Section 5 / Table 5 middle continuation range and state-offset wording (`main.tex:415, 422, 426`):**
   - Lines 415 and 426 print the middle continuation category as `10|010000..001111` (`0x90..0x8F`),
     which is an empty byte range; the intended range is `10|010000..011111` (`0x90..0x9F`,
     matching the `%0x90-` / `%0xa0-` comments in `main.tex:426–427`). Witnessed by
     `Papers.arxiv_2010_03090.printedContMidRange_empty`.
   - Line 422 states that state values are multiples of 12 "from 0 to 108"; the 9 states have
     offsets `0, 12, …, 96` inside the `9 × 12 = 108`-entry flat table (`indices 0..107`),
     formalized in `stateOffset` and `transitionTable` (`fsmStepTwoTable_eq_fsmStep`).

3. **Table 6 (`tab:invalid2bytepatterns`) vs. consolidated Table 8 (`main.tex:485, 486, 489, 491, 528–536`):**
   - The preliminary 9-row summary Table 6 (`tab:invalid2bytepatterns`) prints `11110|000 10|0` (row
     `Overlong (4-Byte)`), omits `11 | 11` (row `Too Short`), prints `11110|100 10|1` (row
     `Too Large`), and prints `111111` (missing `0xF8..0xFB`). The consolidated 7-pattern Table 8
     (`tab:errorpatterns`, `main.tex:528–536`) and Table 9 (`tab:illustraiton`, `main.tex:571–580`)
     are exact; sharpness on all boundary pairs is witnessed by
     `Papers.arxiv_2010_03090.table8_boundary_sharpness` and
     `Papers.arxiv_2010_03090.table9_illustration_exact`.

4. **Section 6 minor prose and table slips (`main.tex:500–501, 514, 528–536, 595, 609`):**
   - Line 514 refers to "the low nibble of the next byte", whereas Figure 1 (`main.tex:558`) and
     Table 9 (`main.tex:576`) correctly index `table3` by the high nibble (`input >>> 4`).
   - Bits `0..6` in Table 8 (`tab:errorpatterns`) appear in a fixed permutation relative to the
     concrete C++ bitmask values in Table 9 (`tab:illustraiton`); `LookupTables.lean` matches all
     33 hex entries of Table 9 verbatim and proves the exact bit-level characterization
     (`classifyPair_bit0_iff` through `classifyPair_bit7_iff`).
   - Table 7 (`tab:invalid34bytepatterns`, `main.tex:500–501`) prints `11 | 10 | 10` (intended 2-byte
     lead `110 | 10 | 10`) and `111 | 10 | 10 | 10` (intended 3-byte lead `1110 | 10 | 10 | 10`);
     rejection of all seven invalid 3- and 4-byte patterns is proved in
     `Papers.arxiv_2010_03090.invalid34byte_patterns_rejected`.
   - Line 609 writes that ASCII bytes "are all negative (using two's complement)", contradicting
     line 612 ("non-negative"); `Papers.arxiv_2010_03090.isAsciiByte_iff_int8_nonneg` proves
     the exact two's-complement equivalence `isAsciiByte b = true ↔ (0 : Int8) ≤ b.toInt8`.
   - Table 2 (`main.tex:258`) displays `¢` (`U+00A2`) alongside code point `U+00A3` (`C2 A3`, `£`),
     whereas Table 9 (`main.tex:571`) encodes `C3 A7` (`ç`, `U+00E7`).
