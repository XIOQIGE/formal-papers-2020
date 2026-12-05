# Random Multilinear Maps and the Erdős Box Problem (`arXiv:2011.09024v3`)

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of David Conlon, Cosmin Pohoata, and
Dmitriy Zakharov, *Random multilinear maps and the Erdős box problem* (`arXiv:2011.09024v3`,
*Discrete Analysis* 2021:17, 8 pp.).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing the compiled source
`pohoata2021_v3.tex` (`arXiv:2011.09024v3`; *Discrete Analysis*
2021:17) by David Conlon, Cosmin Pohoata, and Dmitriy Zakharov.

### 1. Boundary Case $s = 1$ in the Asymptotic Clause of Claim 3

- **Source location**: `pohoata2021_v3.tex`
  (`arXiv:2011.09024v3`), Section 2.2, line 253 ("Fix positive integers $d$, $r$ and $s$"),
  Claim 3 (lines 265–267: "Then $\mathbb{E}[|\mathcal{F}|] \sim q^{2ds - 2^d r}$"),
  and equation on line 281
  ("$\mathbb{E}[|\mathcal{F}|] = (q^s - 1)^d (q^s - q)^d q^{-2^d r} \sim q^{2ds - 2^d r}$").
- **Note**: Under the stated standing assumptions of Section 2.2 (and Theorem 2), $s = 1$ is a
  valid positive integer (satisfying $d(s - 1) = 0 < (2^d - 1) r$ for all $d \ge 2$ and $r \ge 1$).
  When $s = 1$, the vector space $V = \mathbb{F}_q^1$ has dimension $1$, so no pair of vectors in
  $V$ is linearly independent and the factor $(q^s - q)^d = (q - q)^d = 0$ vanishes identically for
  every prime power $q$. Hence $\mathbb{E}[|\mathcal{F}|] = 0$ for every finite field
  $\mathbb{F}_q$, whereas $q^{2ds - 2^d r} > 0$, so the asymptotic equivalence
  $\mathbb{E}[|\mathcal{F}|] / q^{2ds - 2^d r} \to 1$ as $q \to \infty$ does not hold at $s = 1$.
- **Impact on the rest of the paper**: None. The exact formula
  $\mathbb{E}[|\mathcal{F}|] = (q^s - 1)^d (q^s - q)^d q^{-2^d r}$ holds for all $d, r, s \ge 1$
  (and yields $\mathbb{E}[|\mathcal{B}|] = 0$ at $s = 1$), so Lemma 1, Theorem 2, Corollary 1,
  and Corollary 2 remain completely true without any change to their hypotheses.
- **Lean counterexample**:
  - `Papers.arxiv_2011_09024.expect_card_boxTuples_s_eq_one`
    (`Papers/arxiv_2011_09024/Asymptotics.lean`) proves that for every $d \ge 1$, $r \ge 1$,
    $s = 1$, and every finite field $F$, $\mathbb{E}[|\mathcal{F}|] = 0$.
  - `Papers.arxiv_2011_09024.not_tendsto_expect_card_boxTuples_ratio_s_eq_one`
    (`Papers/arxiv_2011_09024/Asymptotics.lean`) proves concretely for $d = 2, r = 1, s = 1$
    (which satisfies every hypothesis of Theorem 2 and Section 2.2) over every prime field
    $\mathbb{F}_p = \mathrm{ZMod}\;p$ that $\mathbb{E}[|\mathcal{F}|] = 0$, and that the
    ratio $\mathbb{E}[|\mathcal{F}|] / q^{2ds - 2^d r}$ fails to tend to $1$ as $q \to \infty$.
  - `Papers.arxiv_2011_09024.not_tendsto_expect_card_boxTuples_ratio_primes_s_eq_one`
    (`Papers/arxiv_2011_09024/Asymptotics.lean`) strengthens this to every $d \ge 1$, $r \ge 1$ and
    restriction along prime $q$.
- **Sharp repaired formalization**:
  - `Papers.arxiv_2011_09024.expect_card_boxTuples`
    (`Papers/arxiv_2011_09024/Construction.lean`) establishes the exact identity
    $\mathbb{E}[|\mathcal{F}|] = (q^s - 1)^d (q^s - q)^d q^{-2^d r}$ for all $d, r, s \ge 1$.
  - `Papers.arxiv_2011_09024.tendsto_expect_card_boxTuples_ratio`
    (`Papers/arxiv_2011_09024/Asymptotics.lean`) proves the asymptotic equivalence
    $\mathbb{E}[|\mathcal{F}|] \sim q^{2ds - 2^d r}$ as $q \to \infty$ under the sharp condition
    $s \ge 2$.

## Source & Attribution

- **Title**: *Random multilinear maps and the Erdős box problem*
- **Authors**: David Conlon, Cosmin Pohoata, and Dmitriy Zakharov
- **Copyright**: Copyright © 2020 David Conlon, Cosmin Pohoata, and Dmitriy Zakharov (retained
  under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2011.09024> (`arXiv:2011.09024v3`; published in *Discrete
  Analysis* 2021:17, 8 pp., DOI `10.19086/da.28336`; compiled LaTeX source
  `pohoata2021_v3.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The licensed source material is provided as-is and without
  warranties of any kind (see Section 5 of the CC BY 4.0 license at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization
  (`Papers/arxiv_2011_09024/*.lean`, this `README.md`) is an AI-generated adapted work translating
  and formalizing the mathematical definitions, statements, and proofs from the source paper into
  Lean 4. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope & Foundations

- **Complete, unconditional formalization under standard Lean axioms**: Every theorem, proposition,
  lemma, claim, and corollary in `pohoata2021_v3.tex` — including the main lower bound for the
  Erdős box problem (Theorem 2), the universal ceiling lower bound (Corollary 1), the
  Gunderson–Rödl–Sidorenko bound (Theorem 1) and its comparison with Corollary 1, and the optimal
  counting bound for $K_{2,\dots,2}^{(d)}$-free hypergraphs (Corollary 2) — is proved
  unconditionally in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
  with **zero** `sorry`s, **zero** custom axioms, **zero** megatheorems, and **zero** conditional
  or open-conjecture hypotheses.
- **External prerequisite proved from scratch**: The counting corollary (Corollary 2) relies
  on Ferber–McKinley–Samotij (2020, Theorem 9), which is proved in full generality in
  `PaperLib.Combinatorics.HypergraphRegularity.SparseEnumeration` from the hypergraph container
  theorem in `PaperLib.Combinatorics.HypergraphRegularity.Container`.
- **Canonical carriers**: Complete multipartite $d$-uniform hypergraphs $K_{2,\dots,2}^{(d)}$,
  extremal numbers $\mathrm{ex}_d(n, K_{2,\dots,2}^{(d)})$, and labeled $K_{2,\dots,2}^{(d)}$-free
  hypergraph families $\mathcal{F}_n(K_{2,\dots,2}^{(d)})$ are modeled directly on
  `TauCeti.UniformHypergraph`, `TauCeti.UniformHypergraph.completeMultipartite`,
  `TauCeti.UniformHypergraph.singleTuranNumber`, and `TauCeti.UniformHypergraph.freeHypergraphs`.
  Multilinear forms and affine hulls are modeled directly on Mathlib's `MultilinearMap` and
  `affineSpan`, with uniform distributions on `PMF.uniformFintype`.
- **Formalization notes**: One minor boundary-case note at $s = 1$ in the asymptotic clause of Claim
  3 (with compiling counterexample and adjusted formulation; main theorems unaffected). See
  `## Formalization Notes`.

## Module Structure and Source Correspondence

Module root: `Papers.arxiv_2011_09024` (all paper declarations in
`namespace Papers.arxiv_2011_09024` across the submodules under `Papers/arxiv_2011_09024/`).

| Module | Source section (`pohoata2021_v3.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`LinearAlgebra.lean`](Papers/arxiv_2011_09024/LinearAlgebra.lean) | Section 2.1 (Claim 1, lines 209–228) & Section 2.2 evaluation helpers | `restrictSubmodule`, `restrictSubmodule_surjective`, `card_preimage_restrictSubmodule`, `map_uniformOfFintype_restrictSubmodule`, `restrictSubmoduleTuple`, `map_uniformOfFintype_restrictSubmoduleTuple`, `evalTuple_surjective`, `card_filter_tuple_eval_eq_one`, `evalBox_surjective`, `card_filter_tuple_evalBox_eq_one`, `linearIndependent_of_evalBox_eq_one`, `card_linearIndependent_pairs` |
| [`AffineLines.lean`](Papers/arxiv_2011_09024/AffineLines.lean) | Section 2.1 (Proposition 1, lines 232–249) & Section 2.2 affine-line lemmas (lines 295–306) | `multilinearMap_apply_eq_of_mem_affineSpan_pair`, `multilinearMap_apply_eq_one_of_mem_affineSpan_pair`, `affineLine`, `affineLine_eq_of_mem_of_ne`, `finrank_direction_affineLine`, `card_affineLine`, `card_affineLine_finset`, `card_distinct_pairs_on_affineLine`, `card_distinct_pairs_on_affineLine_finset`, `zmodThreeBilinearWitness` |
| [`Construction.lean`](Papers/arxiv_2011_09024/Construction.lean) | Section 2.2 construction, expectations & deletion bound (Claims 2–3, Lemma 1, lines 253–324) | `boxHypergraph`, `edgeTuples`, `boxTuples`, `badEdgeTuples`, `multilinearHypergraph`, `cleanedHypergraph`, `not_embeds_boxHypergraph_cleanedHypergraph`, `uniformExpect`, `uniformExpect_eq_pmf_sum`, `exists_ge_uniformExpect`, `expect_card_edgeTuples`, `expect_card_boxTuples`, `card_badEdgeTuples_mul_le`, `card_badEdgeTuples_le_inv_pow_mul`, `expect_card_badEdgeTuples_le` |
| [`MainTheorem.lean`](Papers/arxiv_2011_09024/MainTheorem.lean) | Section 1 (Theorem 2, Corollary 1, lines 141–163) & Section 2.2 completion (lines 323–337) | `exists_cleanedHypergraph_card_edges_ge`, `singleTuranNumber_boxHypergraph_mul_pow_ge`, `singleTuranNumber_boxHypergraph_mono`, `exists_boxFree_prime_subsequence_asymptotic`, `exists_le_singleTuranNumber_boxHypergraph`, `rpow_isBigO_singleTuranNumber_boxHypergraph`, `not_dvd_two_pow_sub_one`, `div_lt_ceil_two_pow_sub_one_div`, `deletion_exponent_lt_ceil_exponent`, `mul_ceil_sub_one_lt_two_pow_sub_one`, `exists_le_singleTuranNumber_boxHypergraph_ceil`, `rpow_isBigO_singleTuranNumber_boxHypergraph_ceil`, `rpow_isBigO_singleTuranNumber_boxHypergraph_two`, `rpow_isBigO_singleTuranNumber_boxHypergraph_three` |
| [`Comparisons.lean`](Papers/arxiv_2011_09024/Comparisons.lean) | Section 1 (Equations (1)–(3), Theorem 1, Corollary 1, coprimality & comparisons, lines 115–163) | `rpow_singleTuranNumber_completeMultipartite_isBigO`, `rpow_singleTuranNumber_boxHypergraph_isBigO`, `singleTuranNumber_boxHypergraph_two_isTheta`, `rpow_isBigO_singleTuranNumber_boxHypergraph_deletion`, `grsParamExists_iff_coprime`, `grsParamExists_of_prime`, `grsParamExists_of_two_pow`, `not_grsParamExists_mul`, `not_grsParamExists_examples`, `pos_proportion_not_grsParamExists`, `grsParam`, `rpow_isBigO_singleTuranNumber_boxHypergraph_grs`, `rpow_isBigO_singleTuranNumber_boxHypergraph_grsParam_of_exists`, `rpow_isBigO_singleTuranNumber_boxHypergraph_grsParam`, `ceil_exponent_ge_grs_exponent`, `ceil_exponent_lt_grs_exponent_of_not_two_pow`, `ceil_exponent_eq_grs_exponent_of_two_pow` |
| [`Asymptotics.lean`](Papers/arxiv_2011_09024/Asymptotics.lean) | Section 2.2 asymptotic ratios (Claims 2–3, Lemma 1), $s = 1$ witness, & concrete witnesses | `tendsto_expect_card_edgeTuples_ratio`, `tendsto_expect_card_boxTuples_ratio`, `tendsto_crux_prefactor`, `expect_card_boxTuples_s_eq_one`, `not_tendsto_expect_card_boxTuples_ratio_s_eq_one`, `not_tendsto_expect_card_boxTuples_ratio_primes_s_eq_one`, `exists_cleanedHypergraph_witness_two_zmod5`, `exists_cleanedHypergraph_witness_three_zmod3` |
| [`Counting.lean`](Papers/arxiv_2011_09024/Counting.lean) | Section 1 (Corollary 2, lines 197–202) | `two_le_card_boxHypergraph_edges`, `maxUniformDensity_boxHypergraph`, `boxFreeHypergraphs`, `two_pow_singleTuranNumber_le_card_boxFreeHypergraphs`, `exists_frequently_card_boxFreeHypergraphs_le`, `exists_seq_card_boxFreeHypergraphs_le` |
| `PaperLib.Combinatorics.HypergraphRegularity.SparseEnumeration` | Cited external result `[FMS20, Theorem 9]` (Ferber–McKinley–Samotij 2020) | `TauCeti.UniformHypergraph.maxUniformDensity`, `exists_frequently_record_singleTuranNumber`, `exists_balanced_copy_hypergraph`, `exists_frequently_card_freeHypergraphs_le_two_pow_singleTuranNumber` |

## Verification Commands

```bash
lake build --no-ansi -q Papers_arxiv_2011_09024
lake exe runLinter --no-build Papers_arxiv_2011_09024
lake exe module-system Papers_arxiv_2011_09024
lake exe axioms --module Papers.arxiv_2011_09024.Comparisons
lake exe axioms --module Papers.arxiv_2011_09024.Asymptotics
lake exe axioms --module Papers.arxiv_2011_09024.Counting
```
