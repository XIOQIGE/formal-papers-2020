# A Quadratic Lower Bound for Algebraic Branching Programs

Lean 4 formalization of:

**Prerona Chatterjee, Mrinal Kumar, Adrian She, and Ben Lee Volk**,
*A Quadratic Lower Bound for Algebraic Branching Programs*,
35th Computational Complexity Conference (CCC 2020), LIPIcs, Vol. 169, pp. 2:1–2:13,
DOI: [10.4230/LIPIcs.CCC.2020.2](https://doi.org/10.4230/LIPIcs.CCC.2020.2).

## Source & Attribution

- **Title**: *A Quadratic Lower Bound for Algebraic Branching Programs*
- **Author(s)**: Prerona Chatterjee, Mrinal Kumar, Adrian She, Ben Lee Volk
- **Copyright**: Copyright © Prerona Chatterjee, Mrinal Kumar, Adrian She, Ben Lee Volk (retained under CC BY 3.0).
- **Source**: `lipics-ccc-2020-2`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2020.2; LIPIcs CCC 2020
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live strictly inside `namespace Papers.lipics_ccc_2020_2`, built on canonical
`Mathlib` (`MvPolynomial`, `MvPolynomial.zeroLocus`, `MvPolynomial.vanishingIdeal`, `ringKrullDim`,
`AlgebraicClosure`, `MvPolynomial.pderiv`) and `PaperLib`
(`PaperLib.Computability.Circuit.AffineBranchingProgram`) carriers.

| Module | Contents |
| --- | --- |
| `Papers/lipics_ccc_2020_2/Defs.lean` | `powerSumPoly`, `HasZeroConstTerm`, `affineVariety`, `affineDim`, `UnlayeredABP`, `LayeredABP` (Def 1), `MultilayeredABP` (Def 8), and canonical `UnlayeredABP.ofPaperLibABP` embedding from `PaperLib.AlgebraicBranchingProgram` |
| `Papers/lipics_ccc_2020_2/AlgebraicGeometry.lean` | Lemmas 5 and 6 (Krull dimension lower bound & monotonicity), Claim 12 (zero-dimensionality via finite quotient + Koszul syzygy descent), and Lemma 11 (robust algebraic lower bound `n ≤ 2m + 2r`) |
| `Papers/lipics_ccc_2020_2/Decomposition.lean` | Formal degree & depth API, Lemma 4 (Kumar's decomposition), `MultilayeredABP.toUnlayered` / `LayeredABP.toUnlayered`, and `UnlayeredABP.pruneIsolated` |
| `Papers/lipics_ccc_2020_2/LayeredCut.lean` | Claim 14 (scalar-edge layer contraction), Lemma 13 (single-ABP layer cut), Lemma 15 (multilayered cut: sharp window & open-interval variant), and Claim 16 (single-step depth reduction with exact constant `0.005`) |
| `Papers/lipics_ccc_2020_2/FormalDegreeLowerBound.lean` | Theorem 10 (robust formal-degree `≤ n` lower bound), Theorem 9 (Kumar's `Ω(n²)` lower bound), §1.2 `O(n²/Δ)` upper bound `powerSumLayeredABP`, and witness `theorem_10_witness` |
| `Papers/lipics_ccc_2020_2/ValiantCut.lean` | Definition 17 (`UnlayeredABP.cut`), Claim 18, Lemma 19 (Valiant's depth-halving lemma), Lemma 20 (mid-depth hitting set), and Lemma 21 (single-step `9d/10` unlayered depth reduction) |
| `Papers/lipics_ccc_2020_2/UnlayeredDepthReduction.lean` | Corollary 22 (iterated unlayered depth reduction: explicit quantitative `corollary_22_explicit` and asymptotic `corollary_22`) |
| `Papers/lipics_ccc_2020_2/Main.lean` | Theorems 7 and 2 (layered `Ω(n²/Δ)` and `Ω(n²)` lower bounds), Corollary 23 and Theorem 3 (unlayered `Ω(n log n / (log log n + log Δ))` lower bound), Case-1 counterexamples (`lemma_15_literal_counterexample`, `theorem_7_unbounded_delta_counterexample`, `claim_16_unbounded_delta_counterexample`), and witnesses (`theorem_2_witness`, `theorem_3_witness`) |
| `Papers/lipics_ccc_2020_2.lean` | Root umbrella module re-exporting all submodules |

## Claim-to-Declaration Map

| Paper Item | Source Location | Lean Declaration (`Papers.lipics_ccc_2020_2.*`) |
| --- | --- | --- |
| Definition 1 (ABP) | `paper.md:52–56` | `LayeredABP` (`Defs.lean`) |
| Theorem 2 (`Ω(n²)` layered ABP lower bound) | `paper.md:79` | `theorem_2`, `theorem_2_multilayered`, `theorem_2_witness` (`Main.lean`) |
| §1.2 Upper bound (`O(n²/Δ)` ABP for `∑ xᵢⁿ`) | `paper.md:83` | `powerSumLayeredABP`, `size_powerSumLayeredABP_le`, `hasDegLe_powerSumLayeredABP`, `toMvPolynomial_powerSumLayeredABP` (`FormalDegreeLowerBound.lean`) |
| Theorem 3 (unlayered ABP edge lower bound) | `paper.md:89` | `theorem_3`, `theorem_3_const_deg`, `theorem_3_paperLib`, `theorem_3_witness` (`Main.lean`) |
| Lemma 4 (Kumar decomposition) | `paper.md:155–183` | `lemma_4` (`Decomposition.lean`) |
| Lemma 5 (`dim V(S) ≥ n - |S|`) | `paper.md:195` | `lemma_5`, `lemma_5_general` (`AlgebraicGeometry.lean`) |
| Lemma 6 (`V₁ ⊆ V₂ → dim V₁ ≤ dim V₂`) | `paper.md:196` | `lemma_6` (`AlgebraicGeometry.lean`) |
| Theorem 7 (`Ω(n²/Δ)` layered ABP lower bound) | `paper.md:202, 456` | `theorem_7`, `theorem_7_multilayered`, `theorem_7_unbounded_delta_counterexample` (`Main.lean`) |
| Definition 8 (Multilayered ABP) | `paper.md:210–216` | `MultilayeredABP` (`Defs.lean`) |
| Theorem 9 (Kumar formal-degree `≤ n` bound) | `paper.md:224` | `theorem_9`, `theorem_9_explicit`, `theorem_9_paperLib` (`FormalDegreeLowerBound.lean`) |
| Theorem 10 (robust formal-degree `≤ n` bound) | `paper.md:228–312` | `theorem_10`, `theorem_10_real`, `theorem_10_multilayered`, `theorem_10_layered`, `theorem_10_witness` (`FormalDegreeLowerBound.lean`) |
| Lemma 11 (`m ≥ n/2 - r`) | `paper.md:238–272` | `lemma_11`, `lemma_11_rat` (`AlgebraicGeometry.lean`) |
| Claim 12 (`dim V(xᵢᴰ - gᵢ) = 0`) | `paper.md:265–271` | `claim_12` (`AlgebraicGeometry.lean`) |
| Lemma 13 (single-ABP layer cut) | `paper.md:318–382` | `lemma_13` (`LayeredCut.lean`) |
| Claim 14 (scalar-edge layer removal) | `paper.md:364–411` | `claim_14_last`, `claim_14_first` (`LayeredCut.lean`) |
| Lemma 15 (multilayered layer cut) | `paper.md:415–453` | `lemma_15`, `lemma_15_open_interval`, `lemma_15_at_layer` (`LayeredCut.lean`), `lemma_15_literal_counterexample` (`Main.lean`) |
| Claim 16 (one-step layered depth reduction) | `paper.md:474–531` | `claim_16` (`LayeredCut.lean`), `claim_16_unbounded_delta_counterexample` (`Main.lean`) |
| Definition 17 (`cut(A, v)`) | `paper.md:537–543` | `UnlayeredABP.cut` (`ValiantCut.lean`) |
| Claim 18 (properties of `cut(A, v)`) | `paper.md:547–565` | `claim_18` (`ValiantCut.lean`) |
| Lemma 19 (Valiant's lemma) | `paper.md:569–575` | `lemma_19` (`ValiantCut.lean`) |
| Lemma 20 (mid-depth vertex hitting set) | `paper.md:579–588` | `lemma_20` (`ValiantCut.lean`) |
| Lemma 21 (one-step unlayered depth reduction) | `paper.md:592–605` | `lemma_21` (`ValiantCut.lean`) |
| Corollary 22 (iterated unlayered depth reduction) | `paper.md:609–635` | `corollary_22`, `corollary_22_explicit`, `corollary_22_explicit_all_depth` (`UnlayeredDepthReduction.lean`) |
| Corollary 23 (unlayered edge lower bound) | `paper.md:638–642` | `corollary_23` (`Main.lean`) |

## Formalization Notes

Three minor boundary/hypothesis discrepancies in the published text (`doi:10.4230/LIPIcs.CCC.2020.2`)
were identified during formalization, proved via concrete counterexamples under standard Lean
axioms, and resolved cleanly with sharp statements that preserve all downstream proofs and exact
constants:

1. **Lemma 15 (`paper.md:415–453`, layer-count rounding when `d ≡ 1, 2 (mod 3)`):**
   The literal statement takes the minimum over all integers `j ∈ (d/3, 2d/3)` and asserts that the
   resulting multilayered ABP has at most `⌊2d/3⌋` layers. However, for `d = 7`, `j = 3 ∈ (7/3, 14/3)`
   gives `d - j + 1 = 5 > 4 = ⌊14/3⌋`. In `Papers.lipics_ccc_2020_2.lemma_15_literal_counterexample`
   (`Main.lean`), we construct an explicit `7`-layer ABP over `ℚ` on `4` variables with edge degree
   `≤ 1` computing `∑_{i=1}^4 x_i^4` whose 3rd layer has width `1`, and prove via Lemma 11 that no
   multilayered ABP with `≤ 4` layers and edge degree `≤ 1` can compute `∑ x_i^4 - P₁ Q₁ + δ`.
   The sharp repair (`Papers.lipics_ccc_2020_2.lemma_15`, `LayeredCut.lean`) minimizes over the
   symmetric interior window `j₁ ∈ [d - ⌊2d/3⌋ + 1, ⌊2d/3⌋]` (for `d ≥ 5`), yielding at most
   `⌊2d/3⌋` layers; for `d ≥ 10` this window contains at least `d/5` integers, which suffices to
   establish `Claim 16` with the paper's exact constant `0.005`. We also prove the open-interval
   variant `Papers.lipics_ccc_2020_2.lemma_15_open_interval` with bound `⌊2d/3⌋ + 1` layers.

2. **Theorem 7 and Claim 16 (`paper.md:202, 456, 474–482`, upper bound on `Δ`):**
   Without an upper bound on `Δ` relative to `n`, the `Ω(n²/Δ)` bound in Theorem 7 fails at `Δ = n`:
   a `2`-vertex single-edge ABP labeled by `∑_{i=1}^n x_i^n` has size `2` while `n²/Δ = n` grows
   without bound (`Papers.lipics_ccc_2020_2.theorem_7_unbounded_delta_counterexample`, `Main.lean`).
   Similarly, literal Claim 16 fails without an upper bound on `Δ`: at `n = 2000`, `Δ = 2000`,
   `τ = 2`, `r = 0`, `R = 0` over `ℚ`, the non-empty `1`-component `2`-layer multilayered ABP
   `MultilayeredABP.ofLayered (powerSumLayeredABP ℚ 2000 2000 _ _)` satisfies `char(ℚ) ∤ 2000`,
   `HasDegLe 2000`, `n / Δ = 1 ≤ 2 = d_k`, `size = 2 ≤ 0.001 n²/Δ`, and computes
   `∑_{i=1}^{2000} x_i^{2000}`, whereas `⌊2 d_k / 3⌋ = 1` layers is impossible
   (`Papers.lipics_ccc_2020_2.claim_16_unbounded_delta_counterexample`, `Main.lean`).
   Matching Theorem 10 and the paper's proof, `Papers.lipics_ccc_2020_2.claim_16`, `theorem_7`,
   and `theorem_7_multilayered` establish the sharp bounds under `1 ≤ Δ` and `10 · Δ ≤ n`, while the
   `Δ = 1` specialization `Papers.lipics_ccc_2020_2.theorem_2` holds for every `n : ℕ` with
   `char(F) ∤ n`.

3. **Theorem 3 and Corollary 23 (`paper.md:89, 638`, matching hypotheses across restatements):**
   Section 1.2's Theorem 3 states `char(F) ∤ n` while leaving `1 ≤ Δ = n^{o(1)}` implicit from
   Corollary 22, whereas Section 4's Corollary 23 states `Δ = n^{o(1)}` while omitting `char(F) ∤ n`.
   Both `Papers.lipics_ccc_2020_2.theorem_3` and `Papers.lipics_ccc_2020_2.corollary_23`
   explicitly combine both standing hypotheses (`char(F) ∤ n`, `1 ≤ Δ n`, and
   `log₂(Δ n) / log₂ n → 0`), and `UnlayeredABP.pruneIsolated` handles arbitrary unlayered ABPs
   without assuming absence of isolated vertices.
