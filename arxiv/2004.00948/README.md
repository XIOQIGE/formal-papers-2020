# Two high capacity text steganography schemes based on color coding (`arXiv:2004.00948`)

Lean 4 formalization of Juvet K. Sadié, Leonel Moyou Metcheka, and René Ndoundam, *"Two high
capacity text steganography schemes based on color coding"* (`arXiv:2004.00948`), proving every
algorithmic round-trip property, combinatorial/asymptotic capacity formula, comparison theorem,
and analytical table in `main.tex` under standard Lean axioms.

## Source & Attribution

- **Title**: *Two high capacity text steganography schemes based on color coding*
- **Author(s)**: Juvet K. Sadié, Leonel Moyou Metcheka, René Ndoundam
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2004.00948 (`arXiv:2004.00948`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2004_00948` and are exported by
`Papers/arxiv_2004_00948.lean`:

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2004_00948/Defs.lean` | Sections 2–4 | `ColoredChar`, `ColorPalette`, `rgb24Palette` (`exists_rgb24Palette_iff`), MSB-first `Cslib.BitString` bijection `bitStringEquivFin`, 8-bit ASCII `charsToBits`, `chunkExact` / `flattenBlocks` |
| `Papers/arxiv_2004_00948/LZW.lean` | Section 2.2 | Lossless generic LZW codec (`lzwDecode_lzwEncode`), general distinct-digram expansion (`lzwEncode_of_distinct_digrams`, `lzwFixed_no_compression`, `lzwShared_no_compression`), exact verification of Tables 1–3 (`table1_lzwFixed_codes`, `table1_lzwFixed_bitSize`, `table2_initialDict`, `table2_lzwShared_codes`, `table2_lzwShared_bitSize`, `table3_lzw_expansion`) |
| `Papers/arxiv_2004_00948/MyrvoldRuskey.lean` | Section 2.3 | Myrvold–Ruskey unranking and ranking (`myrvoldRuskeyUnrank`, `myrvoldRuskeyUnrankWithKey`, `myrvoldRuskeyRank`, literal dual-array loop `myrvoldRuskeyRankLoop_eq`), full bijection `myrvoldRuskeyEquiv : Equiv.Perm (Fin n) ≃ Fin (n !)`, keyed relative round-trip (`myrvoldRuskeyRank_key_relative`), Experimentation 1 permutations (`experiment1_unrank_961996`, `experiment1_unrank_1152457`) |
| `Papers/arxiv_2004_00948/PermutationScheme.lean` | Section 3 | Scheme 1 codec (`scheme1Embed`, `scheme1Retrieve`), cover preservation (`scheme1Embed_chars`), lossless retrieval (`scheme1Retrieve_embed`), Stirling Equation (1) (`stirling_factorial_isEquivalent`), base-2 identity (`stirling_base2_identity`), Proposition convergence (`tendsto_logb_factorial_sub_stirlingBits`, `tendsto_scheme1ExactCapacityPct_sub_stirling`), constant error bound (`logb_two_exp_one_bounds`, `abs_scheme1PaperCapacityPct_sub_stirling_lt`), Table 4 (`table4_permBlockBits`, `table4_exactCapacityPct`), space-skipping Remark (`space_skipping_reduces_capacity`), Experimentation 1 verification (`experiment1_block_values`, `experiment1_twoBlock_roundtrip`) |
| `Papers/arxiv_2004_00948/NumerationScheme.lean` | Section 4 | Scheme 2 codec (`scheme2Embed`, `scheme2FixedEmbed`, `scheme2Retrieve`), cover preservation (`scheme2Embed_chars`, `scheme2FixedEmbed_chars`), lossless retrieval (`scheme2Retrieve_embed`, `scheme2Retrieve_fixedEmbed`), Equations (2)–(4) (`scheme2_coloring_count`, `scheme2_bit_count`, `scheme2Capacity_eq`), Section 4.4.1 table (`table5_scheme2CapacityPct_powers_of_two`, `table5_scheme2CapacityPct_ten`, `scheme2CapacityPct_rgb24_max`), strict capacity dominance over Scheme 1 (`factorial_lt_pow_self`, `scheme1ExactCapacityPct_lt_scheme2`), asymptotic gap (`tendsto_scheme2_sub_scheme1_capacityPct`), joint non-vacuity (`scheme1_and_scheme2_joint_nonvacuity`) |

## Paper-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 2.2, LZW losslessness (`main.tex:54`) | `lzwDecode_lzwEncode` |
| Section 2.2.1 & Table 1 (`main.tex:56-88`) | `lzwFixed_no_compression`, `table1_lzwFixed_codes`, `table1_lzwFixed_bitSize` |
| Section 2.2.2 & Table 2 (`main.tex:90-107`) | `lzwShared_no_compression`, `table2_initialDict`, `table2_lzwShared_codes`, `table2_lzwShared_bitSize` |
| Section 2.2.3 & Table 3 (`main.tex:113-123`) | `table3_lzw_expansion` |
| Section 2.3, Myrvold–Ruskey bijection (`main.tex:139-165`) | `myrvoldRuskeyRankStep_eq`, `myrvoldRuskeyRankLoop_eq`, `myrvoldRuskeyRank_lt_factorial`, `myrvoldRuskeyRank_unrank`, `myrvoldRuskeyUnrank_rank`, `myrvoldRuskeyEquiv` |
| Section 3.1–3.2, Scheme 1 codec (`main.tex:170-214`) | `pow_permBlockBits_le_factorial`, `permBlockBits_maximal`, `scheme1Embed_chars`, `scheme1Retrieve_embed`, `scheme1BitStream_roundtrip` |
| Section 3.3.1, Equation (1) & Stirling rewrite (`main.tex:253-273`) | `perm_color_count`, `stirling_factorial_isEquivalent`, `stirling_base2_identity` |
| Section 3.3.1, Proposition (`main.tex:276-281`) | `scheme1StirlingBits_le_logb_factorial`, `tendsto_logb_factorial_sub_stirlingBits`, `tendsto_scheme1ExactCapacityPct_sub_stirling`, `logb_two_exp_one_bounds`, `abs_scheme1PaperCapacityPct_sub_stirling_lt` |
| Section 3.3.1, Table 4 (, `main.tex:283-303`) | `table4_permBlockBits`, `table4_exactCapacityPct` |
| Section 3.3.1, Remark (`main.tex:305`) | `space_skipping_reduces_capacity` |
| Section 3.3.2, Experimentation 1 (`main.tex:307-356`) | `experiment1_block_values`, `experiment1_unrank_961996`, `experiment1_unrank_1152457`, `experiment1_twoBlock_roundtrip` |
| Section 4.1–4.3, Scheme 2 codec (`main.tex:404-500`) | `exists_rgb24Palette_iff`, `scheme2Embed_chars`, `scheme2FixedEmbed_chars`, `scheme2Retrieve_embed`, `scheme2Retrieve_fixedEmbed` |
| Section 4.4.1, Equations (2)–(4) (`main.tex:505-516`) | `scheme2_coloring_count`, `scheme2_bit_count`, `scheme2Capacity_eq` |
| Section 4.4.1, Capacity Table (`main.tex:520-544`) | `scheme2CapacityPct_two_pow`, `table5_scheme2CapacityPct_powers_of_two`, `table5_scheme2CapacityPct_ten`, `scheme2CapacityPct_rgb24_max` |
| Section 4 & Conclusion, Scheme 2 vs. Scheme 1 (`main.tex:402, 596-604`) | `factorial_lt_pow_self`, `scheme1ExactCapacityPct_lt_scheme2`, `tendsto_scheme2_sub_scheme1_capacityPct` |

## Formalization Notes

- **Stirling constant and asymptotic Proposition (`main.tex:267-281`)**: The paper approximates
  $\log_2 e = 1 / \ln 2 \approx 1.44269504\ldots$ by the 6-decimal truncation `1.442695` in the
  Proposition formula. We formalize both the exact Stirling expression (`scheme1StirlingCapacityPct`)
  and the paper's decimal-truncated formula (`scheme1PaperCapacityPct`), proving asymptotic
  convergence of the exact capacity to `scheme1StirlingCapacityPct` and a uniform error bound
  `|scheme1PaperCapacityPct n - scheme1StirlingCapacityPct n| < 1e-6` for all `n ≥ 1`.
- **Table 4 intermediate rounding (`main.tex:283-303`)**: All six integer bit capacities
  `M = ⌊log₂(n!)⌋` (`21, 44, 61, 117, 272, 295`) are verified identically in `table4_permBlockBits`.
  In `table4_exactCapacityPct`, we verify the exact rational values of `100 * M / (8 * n)`
  (`26.25, 34.375, 38.125, 45.703125, 170/3, 57.6171875`); in the source table, `P = M / 8` was
  rounded to one decimal place before computing `100 * P / n` in rows `n = 20, 32, 64` (yielding
  `38%`, `45.63%`, `57.66%` instead of `38.125%`, `45.703125%`, `57.6171875%`), and `34.375%` was
  truncated to `34.37%`.
- **Fixed-width bit blocks and delimiter availability (`main.tex:181, 212, 407, 465`)**:
  - In Scheme 1, Step 3c of Retrieval converts each rank `Nperm < 2^t` back to its fixed-width
    `t`-bit MSB-first representation (preserving leading zeros, as required for `b_1` in
    Experimentation 1, `main.tex:323`). For arbitrary bitstreams whose bit length is not a multiple
    of `t`, an outer framing or length convention is needed; `scheme1Retrieve_embed` and
    `scheme1BitStream_roundtrip` formalize exact block-aligned recovery.
  - In Scheme 2, when cover characters remain after the embedded digits (`q < |C|`), Step 3a
    (`main.tex:465`) colors the next character with a delimiter outside the `B`-color table `T`.
    Inside the 24-bit RGB space `Fin (2 ^ 24)`, `exists_rgb24Palette_iff` shows that such a
    distinct delimiter exists if and only if `B < 2 ^ 24` (whereas `B = 2 ^ 24` applies when the
    payload fills the cover text exactly to EOF).
- **Empirical outputs excluded from formalization**: The Ubuntu 16.04 `ncompress` (`compress -v`)
  output of 44 bytes (`352` bits) in Section 2.2.3 (`main.tex:109-111`), the external visual PDF
  figures (`image*.pdf`, not included in the staged TeX archive), and the experimental space-aware
  stego-text percentages in Sections 3.3.2–3.3.3 and 4.4.2–4.4.3 are empirical measurements rather
  than mathematical theorems; the underlying theoretical mechanism for reduced experimental
  capacity when spaces are skipped (Remark, `main.tex:305`) is proved in
  `space_skipping_reduces_capacity`.
