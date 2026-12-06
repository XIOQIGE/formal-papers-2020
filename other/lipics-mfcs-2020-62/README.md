# Sensitivity Lower Bounds from Linear Dependencies

## Source & Attribution

- **Title**: *Sensitivity Lower Bounds from Linear Dependencies*
- **Author(s)**: Sophie Laplante, Reza Naserasr, and Anupa Sunny
- **Copyright**: Copyright © Sophie Laplante, Reza Naserasr, and Anupa Sunny (retained under CC BY 3.0).
- **Source**: `lipics-mfcs-2020-62`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2020.62; LIPIcs MFCS 2020
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes *Sensitivity Lower Bounds from Linear Dependencies* (Sophie Laplante, Reza Naserasr, and Anupa Sunny, LIPIcs MFCS 2020, `10.4230/LIPIcs.MFCS.2020.62`) in Lean 4 under `Papers.lipics_mfcs_2020_62`, building on Boolean-cube, query-complexity, and spectral hypercube infrastructure from `Cslib` and `CslibFrontier`.

### Modules

| Module | Contents |
| --- | --- |
| [Umbrella.lean](Papers/lipics_mfcs_2020_62/Umbrella.lean) | Umbrella exports and `joint_nonvacuity_witness` |
| [Zaslavsky.lean](Papers/lipics_mfcs_2020_62/Zaslavsky.lean) | Signed graphs, walk signs, switching equivalence, `theorem12_zaslavsky` |
| [SignedHypercube.lean](Papers/lipics_mfcs_2020_62/SignedHypercube.lean) | `H_n` bipartition, negative-4-cycle signatures (`2^(2^n-1)` count), `V⁺`/`V⁻`, Prop 11–15, Obs 10, Thm 1 |
| [LinearDependencies.lean](Papers/lipics_mfcs_2020_62/LinearDependencies.lean) | `LinearRelation`, Lemma 18, Theorem 16, Corollary 17, Corollary 19, Theorem 2, Corollary 3 |
| [BooleanSensitivity.lean](Papers/lipics_mfcs_2020_62/BooleanSensitivity.lean) | `Definition 5`, Yao–Shi iff, Theorem 7 (`bs ≤ deg²`), Problem 6 (`bs ≤ s⁴`), Theorem 8, Corollaries 4 and 20 |
| [Chakraborty.lean](Papers/lipics_mfcs_2020_62/Chakraborty.lean) | `Definition 21` (`f_{n,k}`), `6k - 2` measures on `n = k²`, refutations of literal Prop 22 & Prop 23(1), repaired `O(·)` bounds via Cor 4, unconditional Prop 23(2) |
| [FurtherDiscussion.lean](Papers/lipics_mfcs_2020_62/FurtherDiscussion.lean) | Weighted Huang (`Theorem 24`), tightness and `AND-of-ORs` (`Theorem 25`), minimal dependencies & `V⁺` bases (`Sec 6.3`) |

## Formalization Notes

1. **Zero-dimensional edge case (`n = 0`)**:
   - In `SignedHypercube.lean` (`paper.md:157-183`), at `n = 0`, `√0 = 0` and `H_0` has no edges, so `vecPlus` and `vecMinus` are identically `0`, making `V⁺ = V⁻ = ⊥` with `finrank = 0` (rather than `2 ^ (0 - 1) = 1`). Hence `proposition13_vecPlus_linearIndependent`, `proposition13_vecMinus_linearIndependent`, `corollary14_finrank_ge`, `proposition11_finrank_eq`, `theorem16_second_neighborhood`, and `corollary17_edge_degree_prod` carry `hn : 1 ≤ n`, while `theorem1_huang` (`2 ^ n < 2 * #S`), `theorem24_weighted_huang` (`2 ^ n < 2 * #S`), `corollary4_degree_le_sensitivityFor_mul`, `theorem8_gotsman_linial` (`2 * #S ≠ 2 ^ n`), and `theorem25_regular_subgraph` hold for all `n : ℕ` (resp. `k : ℕ`).
   - In `BooleanSensitivity.lean` (`paper.md:92`), `yao_shi_iff` holds for `hn : 1 ≤ n` because at `n = 0` every vertex has even weight and the `n = 0` parity-balanced predicate on `{0, 1}⁰` differs from `degree f = 0`.
2. **Theorem 16 support vs. ambient subset (`paper.md:233-237`)**:
   - In the paper, `H_F` is the subgraph induced by the nonzero coefficients `F.support` of the relation `F`, and `theorem16_of_subset` establishes the second-neighborhood bound for any `K ⊇ F.support`, specializing at `K = F.support` to `theorem16_second_neighborhood`.
3. **Weighted hypercube edge magnitudes (`paper.md:350-355`)**:
   - When an edge weight `a i` is negative, `a i` enters the weighted sum via its magnitude `|a i|` (`theorem24_weighted_huang`), matching the sign-invariant weight sum `∑ y ∈ inducedNeighbors S x, |weight|` and specializing to signed weights `a i` itself under `∀ i, 0 < a i` (`theorem24_weighted_huang_pos`).
4. **Theorem 25 connected-component regularity (`paper.md:362`)**:
   - Every vertex `x ∈ F.support` in a linear relation with `∀ y ∈ F.support, inducedDegree F.support y ≤ k` must achieve `inducedDegree F.support x = k`, so all of `F.support` (in particular, the degree-`k` vertices) induces a `k`-regular subgraph (`theorem25_all_degrees_eq_of_max_le_sqrt`, `theorem25_regular_subgraph`), witnessed cleanly at `k = 2, n = 4` by `andOfOrs_witness_tight` (`AND-of-ORs`, `paper.md:366`).
5. **Source discrepancies in Section 5.3 — Chakraborty's family (`paper.md:318-343`)**:
   - Under `Definition 21` (`paper.md:318-326`, formalized verbatim as `chakrabortyAuxFn` and `chakrabortyFn`), every valid `k²`-block of `g_k` has first block `110^{k-2}` (`2` sensitive ones and `k - 2` sensitive zeros) and `k - 1` remaining blocks starting with five `1`s (`5(k - 1)` sensitive ones) plus a trailing `111` in the last block (`3` sensitive ones), giving `2 + (k - 2) + 5(k - 1) + 3 = 6k - 2` total sensitive bits on `x ∈ g_k⁻¹(1)` rather than `k`. Thus on `n = k²` (`k ≥ 8`), `chakrabortyFn_square_measures` establishes exact values `s₁(f_{k², k}) = 6k - 2`, `bs(f_{k², k}) = 6k - 2`, and `deg(f_{k², k}) = 6k - 2` (and `sensitivityFor_true_chakrabortyFn_ge`, `degree_chakrabortyFn_ge` extend `6k - 2` to all `n ≥ k²`).
   - Consequently, the literal constant-factor formulas stated in `Proposition 22(1)` (`s₁ = k`, `s₀ = n / k²`), `Proposition 22(2)` (`bs = n / k`), and `Proposition 23(1)` (`deg ≤ n / k`) are mathematically false as stated under `Definition 21`, and are formally disproved without extra hypotheses:
     - `proposition22_part1_s1_refuted`: `n = 64, k = 8` gives `s₁(f_{64, 8}) = 46 ≠ 8`.
     - `proposition22_part1_s0_refuted`: `n = 2048, k = 8` (`64 ∣ 2048`) gives overlapping substrings yielding `s₀(f_{2048, 8}) ≥ 33 > 32 = 2048 / 64`.
     - `proposition22_part2_refuted`: `n = 64, k = 8` gives `bs(f_{64, 8}) = 46 ≠ 8 = 64 / 8`.
     - `proposition23_part1_refuted`: `n = 64, k = 8` gives `deg(f_{64, 8}) = 46 > 8 = 64 / 8`.
   - The repaired asymptotic upper bounds hold unconditionally for all `k ≥ 8` and `n ≥ k²`:
     - `sensitivityFor_true_chakrabortyFn_le`, `sensitivityFor_true_chakrabortyFn_eq`: `s₁(f_{n, k}) = 6k - 2` (so `s₁(f_{n, k}) = O(k)`).
     - `sensitivityFor_false_chakrabortyFn_le`, `sensitivityFor_false_chakrabortyFn_real_le`: `k² · s₀(f_{n, k}) ≤ 3n`, i.e. `s₀(f_{n, k}) ≤ 3 · (n / k²) = O(n / k²)`, proved by showing any two near-accepting length-`k²` windows at distance `≤ k² - k` can only differ by `1` (hence at most `2` fit in any window of length `k² - k + 1`).
     - `proposition23_part1_repaired`, `proposition23_part1_repaired_real`: `k · deg(f_{n, k}) ≤ 18n`, i.e. `deg(f_{n, k}) ≤ 18 · (n / k) = O(n / k)`, derived via `corollary4_degree_le_sensitivityFor_mul` (`deg ≤ s₀ · s₁`) from the repaired `s₀` and `s₁` bounds.
   - Meanwhile, the lower bound `Proposition 23(2)` (`deg(f_{n, k}) ≥ √(n / k)`) holds unconditionally for all `k ≥ 8` and `n ≥ k²` (`proposition23_part2`, `proposition23_part2_sqrt`), proved via `degree_chakrabortyFn_ge` for `n ≤ k (6k - 2)²` and disjoint length-`(k - 2)` sensitive blocks at `1ⁿ` together with `theorem7_blockSensitivity_le_degree_sq` for larger `n`.

## Fidelity Table

| Source label (`paper.md:line`) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| --- | --- | --- | --- | --- | --- | --- |
| Theorem 1 (`paper.md:29`) | `theorem1_huang`, `theorem1_huang_ge_add_one` | `\|V\| > 2^{n-1}` vs `2^n < 2 * #S` (and `2^(n-1)+1 ≤ #S`) | `∃ x ∈ S, √n ≤ d_S(x)` matches verbatim | `BitString`, `inducedDegree` | standard Lean axioms; all `n : ℕ` | Exact |
| Theorem 2 (`paper.md:44`) | `theorem2_second_neighborhood_of_card_gt` | `\|F\| ≥ 2^{n-1} + 1` matches verbatim | `∃ u ∈ odd, v ∈ even` with `\|N^F\| + \|N₂^F\| ≥ n` | `oddVertices`, `evenVertices`, `inducedDegree`, `uniqueTwoPathNeighbors` | Derived from `theorem16_of_subset` | Exact |
| Corollary 3 (`paper.md:48`) | `corollary3_edge_degree_prod_of_card_gt` | `\|F\| ≥ 2^{n-1} + 1` matches verbatim | `∃ u ~ v` in `F` with `d_F(u) * d_F(v) ≥ n` | `inducedDegree`, `hypercubeGraph` | Derived from `theorem16_of_subset` | Exact |
| Corollary 4 (`paper.md:52`) | `corollary4_adjacent_pair`, `corollary4_degree_le_sensitivityFor_mul` | All `f : BooleanFunction n` (unconditional) | `deg(f) ≤ s₀(f) * s₁(f)` (and adjacent witnesses) | `QueryComplexity.degree`, `sensitivityFor` | Applied in Sec 5.3 | Exact |
| Definition 5 (`paper.md:72`) | `IsParityBalanced` | Boolean `f : BitString n → Bool` | Equal count of even/odd 1-inputs | `evenVertices`, `oddVertices` | Used in `yao_shi_iff` | Exact |
| Sec 2.3 Yao–Shi (`paper.md:78-92`) | `multilinearPoly`, `yao_shi_iff`, `degree_eq_card_of_not_isParityBalanced` | `1 ≤ n` for `iff`; unconditional `¬ IsParityBalanced → deg(f) = n` | `deg(f) = n ↔ ¬ IsParityBalanced f` | `QueryComplexity.degree`, `multilinearPoly` | Edge case `n = 0` documented | Exact |
| Problem 6 (`paper.md:98`) | `problem6_blockSensitivity_le_sensitivity_pow_four` | All `f : BooleanFunction n` | `bs(f) ≤ s(f) ^ 4` | `blockSensitivity`, `sensitivity` | Derived from Tal + Corollary 4 (`corollary20`) | Exact |
| Theorem 7 (`paper.md:108`) | `theorem7_blockSensitivity_le_degree_sq` | All `f : BooleanFunction n` | `bs(f) ≤ deg(f) ^ 2` | `blockSensitivity`, `degree` | Nisan–Szegedy + Tal symmetrization | Exact |
| Theorem 8 (`paper.md:118`) | `theorem8_gotsman_linial` | Monotone `h : ℕ → ℝ`, `2 * #S ≠ 2 ^ n` | Graph degree `≥ h n` ↔ `s(f) ≥ h (deg f)` | `inducedDegree`, `sensitivity`, `degree` | Holds for all `n : ℕ` | Exact |
| Definition 9 (`paper.md:135`) | `vecPlus`, `vecMinus`, `subspacePlus`, `subspaceMinus` | Vertex `x` and `HypercubeSignature n` | `±√n` on diagonal, `σ(x, y)` on neighbors | `HypercubeSignature` | Nonzero only on closed neighborhood | Exact |
| Observation 10 (`paper.md:153`) | `observation10_degree_ge_sqrt_of_linear_dep` | Nontrivial `∑ c x • x⁺ = 0` on `S` | `∃ x ∈ S, √n ≤ inducedDegree S x` | `vecPlus`, `inducedDegree` | Direct max-coefficient proof | Exact |
| Proposition 11 (`paper.md:157`) | `proposition11_finrank_eq` | `1 ≤ n`, arbitrary `σ : HypercubeSignature n` | `finrank ℝ V⁺ = 2^(n-1)` and `finrank ℝ V⁻ = 2^(n-1)` | `subspacePlus`, `subspaceMinus` | Combining Cor 14 and Prop 15 | Exact |
| Sec 4.1 Count (`paper.md:167`) | `card_hypercubeSignature` | Finite `HypercubeSignature n` (`n : ℕ`) | `Fintype.card (HypercubeSignature n) = 2 ^ (2 ^ n - 1)` | `canonicalSignature`, `switchSignature`, `theorem12_zaslavsky` | Exact bijection with switching classes | Exact |
| Theorem 12 (`paper.md:171`) | `theorem12_zaslavsky` | Any simple graph `G` and `σ₁, σ₂` | `IsSwitchingOf σ₁ σ₂ ↔` equal signs on all cycles | `GraphSignature`, `walkSign`, `IsSwitchingOf` | Zaslavsky's Theorem 3.2 | Exact |
| Proposition 13 (`paper.md:177`) | `proposition13_vecPlus_linearIndependent`, `proposition13_vecMinus_linearIndependent` | `1 ≤ n`, independent set `I` | `{x⁺ \| x ∈ I}` and `{x⁻ \| x ∈ I}` linearly independent | `hypercubeGraph.IsIndepSet`, `vecPlus`, `vecMinus` | Coordinate isolation argument | Exact |
| Corollary 14 (`paper.md:183`) | `corollary14_finrank_ge` | `1 ≤ n`, arbitrary `σ` | `2^(n-1) ≤ finrank V⁺` and `2^(n-1) ≤ finrank V⁻` | `oddVertices_isIndepSet` | Immediate from Prop 13 | Exact |
| Proposition 15 (`paper.md:187`) | `dotProduct_vecPlus_vecMinus`, `proposition15_orthogonal` | Arbitrary `σ`, all `u ∈ V⁺, v ∈ V⁻` | `dotProduct u v = 0` | `vecPlus`, `vecMinus` | 4 Hamming-distance cases | Exact |
| Sec 4.3 Matrix (`paper.md:219-222`) | `signedAdjMatrix_sq`, `signedAdjMatrix_factor_zero` | Arbitrary `σ` | `A² = n • I` and `(A + √n I)(A - √n I) = 0` | `signedAdjMatrix` | Equivalence with orthogonality | Exact |
| Theorem 16 (`paper.md:237`) | `theorem16_of_subset`, `theorem16_second_neighborhood` | `1 ≤ n`, nontrivial `LinearRelation σ` | `∃ u ∈ odd, v ∈ even` in `H_F` with `\|N^F\| + \|N₂^F\| ≥ n` | `LinearRelation`, `uniqueTwoPathNeighbors` | Strict strengthening of Thm 2 | Exact |
| Corollary 17 (`paper.md:241`) | `corollary17_edge_degree_prod` | `1 ≤ n`, nontrivial `LinearRelation σ` | `∃ u ~ v` in `H_F` with `d_F(u) * d_F(v) ≥ n` | `inducedDegree` | Max-degree neighbor of Thm 16 vertex | Exact |
| Lemma 18 (`paper.md:247`) | `lemma18_odd`, `lemma18_even`, `lemma18_odd_of_subset`, `lemma18_even_of_subset` | Any `LinearRelation σ` and `K ⊇ F.support` | `(n - d_F(x)) a_x = ∑_{z ∈ N₂^F(x)} \hat{σ}_F(x, z) a_z` (and even) | `extendedSign`, `uniqueTwoPathNeighbors` | Double-sum cancellation over `C_4` | Exact |
| Corollary 19 (`paper.md:297`) | `corollary19_degree_ge_sqrt` | Nontrivial `LinearRelation σ` (`n : ℕ`) | `∃ u ∈ F.support, √n ≤ inducedDegree F.support u` | `LinearRelation` | Direct from Obs 10 / Cor 17 | Exact |
| Corollary 20 (`paper.md:311`) | `corollary20_blockSensitivity_le_sensitivityFor_sq` | All `f : BooleanFunction n` | `bs(f) ≤ s₀(f)² * s₁(f)²` | `blockSensitivity`, `sensitivityFor` | From Thm 7 and Cor 4 | Exact |
| Definition 21 (`paper.md:318`) | `chakrabortyAuxFn`, `chakrabortyFn` | `k, n : ℕ` (`k ≥ 8, n ≥ k²`) | Substring acceptance of `g_k` | `BitString` | Verbatim regex/block definition | Exact |
| Proposition 22(1) (`paper.md:332`) | `proposition22_part1_s1_refuted`, `proposition22_part1_s0_refuted`, `sensitivityFor_true_chakrabortyFn_eq`, `sensitivityFor_false_chakrabortyFn_le`, `sensitivityFor_false_chakrabortyFn_real_le` | `8 ≤ k, k² ≤ n` (and `k² ∣ n` in refutation) | Literal `s₁=k, s₀=n/k²` disproved; repaired `s₁ = 6k - 2` and `s₀ ≤ 3n/k²` | `chakrabortyFn`, `sensitivityFor` | Disproof + repaired `O(k)`, `O(n/k²)` bounds | Refuted (repaired) |
| Proposition 22(2) (`paper.md:333`) | `proposition22_part2_refuted`, `chakrabortyFn_square_measures` | Literal `8 ≤ k, k² ≤ n` | Formally disproved: `bs(f_{64,8}) = 46 ≠ 8` | `chakrabortyFn`, `blockSensitivity` | Disproof + exact `6k - 2` formula on `k²` | Refuted |
| Proposition 23(1) (`paper.md:339`) | `proposition23_part1_refuted`, `proposition23_part1_repaired`, `proposition23_part1_repaired_real` | `8 ≤ k, k² ≤ n` | Literal `deg ≤ n/k` disproved (`46 > 8`); repaired `deg ≤ 18n/k` via Cor 4 | `chakrabortyFn`, `degree` | Disproof + repaired `O(n/k)` via Corollary 4 | Refuted (repaired) |
| Proposition 23(2) (`paper.md:340`) | `proposition23_part2`, `proposition23_part2_sqrt` | `8 ≤ k`, `k * k ≤ n` | Unconditional `√(n / k) ≤ deg(f_{n, k})` | `chakrabortyFn`, `degree` | `degree_chakrabortyFn_ge` + disjoint blocks at `1ⁿ` | Exact |
| Theorem 24 (`paper.md:352`) | `theorem24_weighted_huang`, `theorem24_weighted_huang_pos`, `theorem24_weighted_huang_ge_add_one`, `theorem24_weighted_huang_pos_ge_add_one` | `∀ i, a i ≠ 0` (resp. `0 < a i`), `2^n < 2 * #S` (and `2^(n-1)+1 ≤ #S`) | `∃ x ∈ S, √(∑ (a i)²) ≤ weightedDegree S x` | `weightedVecPlus`, `weightedVecMinus` | Weighted subspace dimension count; all `n : ℕ` | Exact |
| Theorem 25 (`paper.md:362`) | `theorem25_all_degrees_eq_of_max_le_sqrt`, `theorem25_regular_subgraph`, `andOfOrs_witness_tight` | `k : ℕ`, `F.Nontrivial`, max degree `≤ k` in `H_{k²}` | All vertices in `F.support` have degree `k` (`k`-regular) | `LinearRelation`, `andOfOrsFn` | Witnessed at `k = 2, n = 4` | Exact |
| Sec 6.3 Dependencies (`paper.md:376-384`) | `minimal_linear_dependency`, `orthogonal_vecPlus_of_same_parity`, `linearIndependent_of_isBasic`, `subspacePlus_eq_span_odd`, `subspacePlus_eq_span_even`, `subspacePlus_eq_span_halfCube` | `1 ≤ n`, arbitrary `σ`, coordinate `i : Fin n` | Closed neighborhood relation, same-parity orthogonality, `U^odd`/`U^even`/half-cube bases of `V⁺` | `IsBasicLinearIndependent`, `halfCube` | Exact algebraic identities | Exact |
