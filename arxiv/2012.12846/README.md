# Improved Algorithm for Computing the Maximum-volume Bichromatic Separating Box

Lean 4 formalization of the sound geometric theory, combinatorial upper bounds, sharp repairs,
and general-position counterexample refutations for Bogdan Armaselu's preprint
*Improved Algorithm for Computing the Maximum-volume Bichromatic Separating Box*
(`arXiv:2012.12846`).

> **Scope notice**: All definitions, preliminary properties (Observations 1–4), Section 3
> support-count bounds, and sound case upper bounds (Cases 2, 3, 4, 6, 7 upper bound, 8, and the
> sharp `Θ(m²)` repair for Case 1) are proved in Lean 4 under standard Lean axioms (`propext`,
> `Classical.choice`, `Quot.sound`). Six compiled claims of `arXiv:2012.12846` — **Lemma 1**,
> the literal enumeration reading of **Lemma 2**, Section 3 case-breakdown exhaustiveness, the
> Case 1 `O(m)` claim, the Case 5 `O(m²)` claim, and the Case 6 `O(1)`-per-top-support step —
> fail under all standing hypotheses of the paper and are formally disproved on general-position
> instances satisfying all standing hypotheses (`Papers.arxiv_2012_12846.standing_hypotheses_nonvacuous`).
> Downstream claims that rely strictly on those refuted results (the optimal-box reading of
> **Lemma 2** and **Theorem 1**) are not formalized.

## Source & Attribution

- **Title**: *Improved Algorithm for Computing the Maximum-volume Bichromatic Separating Box*
- **Author(s)**: Bogdan Armaselu
- **Copyright**: Copyright © 2020 Bogdan Armaselu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.12846 (`arXiv:2012.12846`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

All refutation theorems below are proved with zero `sorry` under standard Lean axioms on
general-position point sets satisfying all standing hypotheses of Sections 1–2
(`StandingHyps`: nonempty red set `R`, blue set `B` disjoint from `S_min`, finite `S_max`, and
pairwise distinct coordinates across `R ∪ B` on all three axes; joint non-vacuity is established in
`Papers.arxiv_2012_12846.standing_hypotheses_nonvacuous`):

- **Lemma 1 (`main.tex:556-569`, `arXiv:2012.12846`)**:
  Disproved by `Papers.arxiv_2012_12846.lemma_1_refuted`,
  `Papers.arxiv_2012_12846.lemma_1_no_totally_monotone_completion_fixed_rows`,
  `Papers.arxiv_2012_12846.lemma_1_defined_not_contiguous`, and
  `Papers.arxiv_2012_12846.lemma_1_yz_projection_not_argmax_preserving`.
- **Lemma 2 — literal enumeration reading (`main.tex:575-578`, `arXiv:2012.12846`)**:
  Disproved by `Papers.arxiv_2012_12846.lemma_2_case_7_omega_m_cubed` and
  `Papers.arxiv_2012_12846.lemma_2_literal_not_quadratic`.
- **Section 3 Case-Breakdown Exhaustiveness (`main.tex:248, 276-292`, `arXiv:2012.12846`)**:
  Disproved by `Papers.arxiv_2012_12846.section_3_cases_not_exhaustive` and
  `Papers.arxiv_2012_12846.section_3_outside_cases_not_quadratic`.
- **Section 3, Case 1 `O(m)` candidate-box bound (`ss:cases-1`, `main.tex:297-317`, `arXiv:2012.12846`)**:
  Disproved by `Papers.arxiv_2012_12846.case_1_omega_m_squared` and
  `Papers.arxiv_2012_12846.case_1_not_linear` (repaired to tight `Θ(m²)` together with
  `Papers.arxiv_2012_12846.case_1_sharp_upper_bound`).
- **Section 3, Case 5 `O(m²)` candidate-box bound (`ss:cases-5`, `main.tex:410-436`, `arXiv:2012.12846`)**:
  Disproved by `Papers.arxiv_2012_12846.case_5_omega_m_cubed` and
  `Papers.arxiv_2012_12846.case_5_not_quadratic`.
- **Section 3, Case 6 `O(1)`-per-top-support claim (`ss:cases-6`, `main.tex:455`, `arXiv:2012.12846`)**:
  Disproved by `Papers.arxiv_2012_12846.case_6_omega_m_per_top_support` and
  `Papers.arxiv_2012_12846.case_6_per_top_support_unbounded` (repaired to the paper's stated
  `O(m²)` total bound for Case 6 via the `(p_F, p_R)` cascade in
  `Papers.arxiv_2012_12846.case_6_canonical_card_le`).

Downstream results not formalized (depend on refuted Lemma 1, Lemma 2 literal enumeration,
Section 3 case-breakdown exhaustiveness, Case 1 `O(m)`, and Case 5 `O(m²)`): **Lemma 2**
(`main.tex:575-578`, optimal-box computation in `O(m²)` time via SMAWK on `M[k]`, which depends
strictly on refuted Lemma 1) and **Theorem 1** (`main.tex:582-585`, `O(m² + n)` MBSB algorithm,
which depends strictly on Section 3 exhaustiveness, the `O(m²)` bounds for Cases 1 and 5, and
Lemma 2).

## Formalization Notes

1. **Lemma 1 (`main.tex:556-569`, `arXiv:2012.12846`) — Case 7 matrix `M[k]` is neither contiguous
   nor totally monotone**:
   In Section 3 (Subsection 3.9, "The Data Structure"), for a fixed front-left pair `k` in `LF`,
   `M[k][i][j]` records the volume of the Case 7 candidate box determined by the `i`-th top-back
   pair in `TRK` and the `j`-th bottom-right pair in `BRF`. When no external blue points block any
   `(i, j)` pair, the volume factors as `(y_F - y_K(i))` times the `XZ`-area
   `(x_R(j) - x_L) * (z_T(i) - z_B(j))`, which *does* satisfy the inverse Monge / total
   monotonicity inequality (`Papers.arxiv_2012_12846.xzArea_monge` and
   `Papers.arxiv_2012_12846.unblocked_case7_totally_monotone`). However, under all standing
   hypotheses of `arXiv:2012.12846`, three issues occur simultaneously on the explicit 2-red,
   19-blue integer general-position instance `(lemma1Red, lemma1Blue)`
   (`Papers.arxiv_2012_12846.standing_hypotheses_nonvacuous`):
   - A single blue blocker `q ∈ BRK` can invalidate an interior entry `(0, 1)` while keeping both
     `(0, 0)` and `(0, 2)` valid Case 7 boxes (`Papers.arxiv_2012_12846.lemma1Box_0_1_not_separating`,
     `Papers.arxiv_2012_12846.lemma_1_defined_not_contiguous`), so the defined region of a row need
     not be contiguous (`main.tex:562`).
   - Projecting onto the `YZ`-plane supporting `H = H_R` (`main.tex:564-568`) drops the
     column-dependent width factor `x_R(j) - x_L`, changing the optimal valid column in rows
     `0, 1, 2, 3` from `(2, 1, 2, 3)` to `(0, 0, 0, 0)`
     (`Papers.arxiv_2012_12846.lemma_1_yz_projection_not_argmax_preserving`).
   - Replacing invalid entries with any real sentinel below row `0`'s valid maximum (in particular
     `0` or `-∞`) makes it impossible to achieve weak total monotonicity or weak inverse total
     monotonicity under *any* row permutation, *any* column permutation, and *any* per-row strictly
     monotone rescaling (`Papers.arxiv_2012_12846.lemma_1_no_totally_monotone_completion_fixed_rows`,
     `Papers.arxiv_2012_12846.lemma_1_refuted`).

2. **Lemma 2 (`main.tex:575-578`, `arXiv:2012.12846`) — `Θ(m³)` Case 7 candidate boxes**:
   The statement at `main.tex:577` reads *"All candidate boxes in case 7 can be computed in `O(m²)`
   time."* On the literal enumeration reading, `Papers.arxiv_2012_12846.lemma_2_case_7_omega_m_cubed`
   and `Papers.arxiv_2012_12846.lemma_2_literal_not_quadratic` exhibit for every `k : ℕ` a
   general-position instance with `B.card ≤ 3k + 9` having `k³` distinct Case 7 candidate boxes
   (tight against the `4 * m³` upper bound in `Papers.arxiv_2012_12846.case_7_canonical_card_le`).
   On the optimal-box reading intended by the preceding derivation at `main.tex:571-573`, the
   reduction relies directly on applying SMAWK to the matrix `M[k]` via refuted Lemma 1.

3. **Section 3 case-breakdown exhaustiveness (`main.tex:248, 276-292`, `arXiv:2012.12846`)**:
   Section 3 lists eight cases, each requiring either at least 4 supports in some halfspace of
   `S_min` (Cases 1–7) or 3 supports in each of two opposite corner regions (Case 8, which implies
   at least 3 supports in each coordinate halfspace of `C`). However, a candidate box can have
   two supports in each of three pairwise-non-adjacent edge regions (`TK`, `BR`, `LF`), placing
   exactly 2 supports in every one of the 6 halfspaces of `S_min`. In
   `Papers.arxiv_2012_12846.section_3_cases_not_exhaustive` and
   `Papers.arxiv_2012_12846.section_3_outside_cases_not_quadratic`, a general-position family with
   `B.card ≤ 3k + 9` realizes `k³ = Ω(m³)` such candidate boxes, none of which belong to Cases 1–8.

4. **Case 1 sharp repair from `O(m)` to tight `Θ(m²)` (`main.tex:297-317`, `arXiv:2012.12846`)**:
   The analysis of Case 1 assumes that the 4 supports inside `H_R ∩ H_K` determine only `O(m)`
   boxes, whereas a 2D staircase in `TRK` (supporting `back` and `top`) and an independent 2D
   staircase in `BRK` (supporting `bottom` and `right`), paired with a single `FR` front support
   and a single left support, generate `k² = Ω(m²)` distinct Case 1 boxes with `B.card ≤ 2k + 9`
   (`Papers.arxiv_2012_12846.case_1_omega_m_squared`,
   `Papers.arxiv_2012_12846.case_1_not_linear`). Conversely, our unified 5-in-halfspace bound
   (`five_in_halfspace_card_le`, `five_in_any_halfspace_card_le`,
   `Papers.arxiv_2012_12846.case_1_sharp_upper_bound`) shows that at most `12 * m²` candidate
   boxes have 5 supports in any halfspace, pinning Case 1 down to tight `Θ(m²)` (and simultaneously
   proving the `O(m²)` bounds for Cases 2 and 3).

5. **Case 5 `O(m²)` claim (`main.tex:410-436`, `arXiv:2012.12846`)**:
   In `Papers.arxiv_2012_12846.case_5_omega_m_cubed` and
   `Papers.arxiv_2012_12846.case_5_not_quadratic`, pairing a staircase in `TRK` (`2` supports in
   `H_R ∩ C_{H_F}`), interleaved pairs `(p_B ∈ BRK, p_R ∈ BRF)` (`1` support in `H_R ∩ C_{H_F}` and
   `1` in `H_R \ C_{H_F}`), and an independent staircase in `LF` (`2` supports outside `H_R`) yields
   `k³ = Ω(m³)` distinct Case 5 candidate boxes with `B.card ≤ 4k + 8`.

6. **Case 6 intermediate claim and sound `O(m²)` repair (`main.tex:438-456`, `arXiv:2012.12846`)**:
   Line `main.tex:455` asserts that each fixed top support `p_T ∈ TRK` participates in only `O(1)`
   Case 6 candidate boxes. `Papers.arxiv_2012_12846.case_6_omega_m_per_top_support` and
   `Papers.arxiv_2012_12846.case_6_per_top_support_unbounded` construct a general-position family
   (`B.card ≤ 5k + 7`) in which a single `p_T ∈ TRK` supports `k = Ω(m)` distinct Case 6 boxes.
   Nevertheless, the paper's overall `O(m²)` bound for Case 6 *is* true and is proved directly in
   `Papers.arxiv_2012_12846.case_6_canonical_card_le` (`≤ m²`) by keying on `(y_F, x_R)` and
   showing the deterministic 4-step cascade
   `(y_F, x_R) ↦ z_B (BRF) ↦ y_K (BRK) ↦ z_T (TRK) ↦ x_L` (Observation 1).

7. **Observation 1 four-adjacent-face precision (`obs:prelim-1`, `main.tex:184-188`, `arXiv:2012.12846`)**:
   Line `main.tex:186` writes *"once adjacent supports are established"* and line `main.tex:187`
   illustrates this with *"once the top and back supports of `S` are established, the right support
   of `S` can be found by extending `S` to the right until it hits a blue point"*. Uniqueness of
   face `f` in fact requires *all four* faces perpendicular (adjacent) to `f`
   (`Papers.arxiv_2012_12846.obs_prelim_1`); fixing only two adjacent faces (top and back) does
   not uniquely determine the right face (`Papers.arxiv_2012_12846.obs_prelim_1_two_adjacent_not_unique`).

## Modules & Correspondence

| Source item (`main.tex`) | Lean module | Key declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Section 1–2 definitions (`S_min`, `S_max`, 26 regions, candidate boxes, MBSB, `RP`, `main.tex:48-179`) | `Defs.lean`, `Preliminaries.lean` | `AxisBox`, `minEnclosingBox`, `maxEnclosingBox`, `StandingHyps`, `Region26`, `IsCandidateBox`, `IsMBSB`, `maxRectPoly`, `region26_partition_sdiff`, `isCandidateBox_iff_maximal_extension`, `exists_mbsb_candidate` | Formalized |
| Observation 1 (`obs:prelim-1`, `main.tex:184-188`) | `Preliminaries.lean` | `obs_prelim_1`, `obs_prelim_1_two_adjacent_not_unique` | Formalized |
| Observation 2 (`obs:prelim-2`, `main.tex:197-200`) | `Preliminaries.lean` | `obs_prelim_2_prism`, `staircase2D_corners_card_le` | Formalized |
| Observation 3 (`obs:prelim-3`, `main.tex:211-214`) | `Preliminaries.lean` | `obs_prelim_3_staircase` | Formalized |
| Observation 4 (`obs:prelim-4`, `main.tex:226-229`) | `CornerTriples.lean` | `obs_prelim_4`, `obs_prelim_4_pairs`, `corners3D_card_le` | Formalized |
| Section 3 support-count bounds (`main.tex:237-246`) | `CasesBounds.lean` | `supports_in_halfspace_le_five`, `supports_in_inter_halfspaces_le_four`, `supports_in_two_edge_regions_le_three`, `supports_in_corner_region_le_three` | Formalized |
| Section 3 case breakdown (`main.tex:248, 276-292`) | `CasesBounds.lean`, `Section3Refutations.lean` | `InCase1`–`InCase8`, `InAnyOfCases1to8`, `section_3_cases_not_exhaustive`, `section_3_outside_cases_not_quadratic` | Refuted (`Ω(m³)` outside Cases 1–8) |
| Case 1 (`ss:cases-1`, `main.tex:297-317`) | `CasesBounds.lean`, `Section3Refutations.lean` | `case_1_omega_m_squared`, `case_1_not_linear`, `case_1_sharp_upper_bound` | Refuted (`O(m)`), repaired to tight `Θ(m²)` |
| Cases 2 & 3 (`ss:cases-2`, `ss:cases-3`, `main.tex:319-391`) | `CasesBounds.lean` | `five_in_halfspace_card_le`, `five_in_any_halfspace_card_le`, `case_2_card_le`, `case_3_card_le` | Formalized (`≤ 12 m²`) |
| Case 4 (`ss:cases-4`, `main.tex:393-408`) | `CasesBounds.lean` | `case_4_canonical_card_le` | Formalized (`≤ m`) |
| Case 5 (`ss:cases-5`, `main.tex:410-436`) | `Case56Refutations.lean` | `case_5_omega_m_cubed`, `case_5_not_quadratic` | Refuted (`Ω(m³)`) |
| Case 6 (`ss:cases-6`, `main.tex:438-456`) | `CasesBounds.lean`, `Case56Refutations.lean` | `case_6_canonical_card_le`, `case_6_omega_m_per_top_support`, `case_6_per_top_support_unbounded` | Intermediate `O(1)` step refuted; `≤ m²` proved |
| Case 7 upper bound (`ss:cases-7`, `main.tex:458-477`) | `CasesBounds.lean` | `case_7_canonical_card_le` | Formalized (`≤ 4 m³`) |
| Case 8 (`ss:cases-8`, `main.tex:479-496`) | `CasesBounds.lean` | `case_8_card_le` | Formalized (`≤ 32 m²`) |
| Lemma 1 (`main.tex:556-569`) | `Lemma1Refutation.lean` | `standing_hypotheses_nonvacuous`, `unblocked_case7_totally_monotone`, `lemma_1_defined_not_contiguous`, `lemma_1_yz_projection_not_argmax_preserving`, `lemma_1_no_totally_monotone_completion_fixed_rows`, `lemma_1_refuted` | Refuted (unblocked positive case also proved) |
| Lemma 2 (`main.tex:575-578`) | `Section3Refutations.lean` | `lemma_2_case_7_omega_m_cubed`, `lemma_2_literal_not_quadratic` | Literal enumeration refuted (`Ω(m³)`); optimal-box reading omitted (depends on refuted Lemma 1) |
| Theorem 1 (`main.tex:582-585`) | — | — | Omitted (depends on refuted Section 3 exhaustiveness, Cases 1 & 5, Lemma 1 & Lemma 2) |
