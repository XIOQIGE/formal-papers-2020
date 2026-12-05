# The Power of Many Samples in Query Complexity (`lipics-icalp-2020-9`)

Lean 4 formalization of *The Power of Many Samples in Query Complexity* (LIPIcs ICALP 2020),
establishing the equivalence between correlated-samples query complexity `Corr(f)`, selection query
complexity `Sel(f)`, and randomized query complexity `R(f)`, the distribution-specific separation
between `Corr` and `Sel` on parity, and the randomized composition theorem
`R(f ∘ g) = Ω(fbs(f) · R(g))`.

## Source & Attribution

- **Title**: *The Power of Many Samples in Query Complexity*
- **Author(s)**: Andrew Bassilakis, Andrew Drucker, Mika Göös, Lunjia Hu, Weiyun Ma, and Li-Yang Tan
- **Copyright**: Copyright © Andrew Bassilakis, Andrew Drucker, Mika Göös, Lunjia Hu, Weiyun Ma, and Li-Yang Tan (retained under CC BY 3.0).
- **Source**: `lipics-icalp-2020-9`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.9; LIPIcs ICALP 2020
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All public declarations live in `namespace Papers.lipics_icalp_2020_9` and are re-exported by
`Papers/lipics_icalp_2020_9.lean`.

| Paper Result | Lean Declaration | Module |
| --- | --- | --- |
| Fact 1.1 (Error reduction for `Corr`) | `fact_1_1_corr_error_reduction`, `exists_amplified_kCorr` | `ErrorReduction.lean` |
| Theorem 1.2 (`Corr(f) = Θ(R(f))`) | `theorem_1_2_corr_eq_theta_randomized`, `theorem_1_2_total` | `Bootstrap.lean` |
| Theorem 1.3 (Item 1: `Corr ≤ O(Sel)`) | `theorem_1_3_item1` | `Selection.lean` |
| Theorem 1.3 (Item 2: `XOR_n` separation) | `theorem_1_3_item2`, `xorSelectionDist` | `SelectionLowerBound.lean` |
| Theorem 1.3 (Item 3: no error reduction for `Sel`) | `theorem_1_3_item3` | `SelectionLowerBound.lean` |
| Corollary 1.4 (`Sel(f) = Θ(R(f))`) | `corollary_1_4_sel_eq_theta_randomized`, `corollary_1_4_total` | `Selection.lean` |
| Conjecture 1.5 (Randomized Composition Conjecture) | `RandomizedCompositionConjecture` (stated as a `Prop`) | `Composition.lean` |
| Theorem 1.6 (`R(f ∘ g) = Ω(fbs(f) · R(g))`) | `theorem_1_6_randomized_composition`, `theorem_1_6_total` | `Composition.lean` |
| Definition 3.1 (Likelihood booster) | `IsLikelihoodBooster` | `LikelihoodBooster.lean` |
| Definition 3.2 (Overall likelihood booster) | `IsOverallLikelihoodBooster` | `LikelihoodBooster.lean` |
| Definition 3.3 (Uniform likelihood booster) | `IsUniformLikelihoodBooster` | `LikelihoodBooster.lean` |
| Lemma 3.4 (Booster to distinguisher) | `lemma_3_4_distinguisher_of_likelihoodBooster` | `LikelihoodBooster.lean` |
| Lemma 3.5 (Distinguisher to booster) | `lemma_3_5_likelihoodBooster_of_distinguisher` | `LikelihoodBooster.lean` |
| Corollary 3.6 (Distinguisher to overall booster) | `corollary_3_6_overallLikelihoodBooster_of_distinguisher` | `LikelihoodBooster.lean` |
| Lemma 3.7 (Uniform booster to single-sample booster) | `lemma_3_7_likelihoodBooster_of_uniform` | `LikelihoodBooster.lean` |
| Theorem 4.1 (Bootstrapping overall to uniform) | `theorem_4_1_bootstrap_uniform` | `Bootstrap.lean` |
| Lemma 4.2 (Submartingale drift vs. variance) | `lemma_4_2_submartingale` | `BootstrapMartingale.lean` |
| Lemma 4.3 (Expected per-phase progress) | `lemma_4_3_phase_progress` | `Bootstrap.lean` |
| Lemma 4.4 (Logarithmic inequality) | `lemma_4_4_log_ineq` | `BootstrapMartingale.lean` |
| Lemma 5.1 (`Corr(f, P) = Θ(biCorr(f, P))`) | `lemma_5_1_corr_eq_theta_biCorr`, `lemma_5_1_dist_free` | `Selection.lean` |
| Claim 5.2 (`biCorr_ε(f, P) ≤ Sel_ε(f, mix P.d0 P.d1)`) | `claim_5_2_biCorr_le_sel` | `Selection.lean` |
| Concrete non-vacuity witnesses | `witness_fbs_parity_three`, `witness_parity_five` | `Composition.lean` |

## Upstream Reuse

- Randomized query complexity for total functions is bridged directly to
  `Cslib.QueryComplexity.randomizedComplexity` (`partialRandomizedComplexity_ofTotal`), with Yao's
  minimax theorem and majority error amplification reused from `CslibFrontier.Computability.RandomizedCost`
  (`Cslib.RandomizedCost.ecomplexity_eq_iSup_distributional`, `Cslib.RandomizedCost.Solves.amplify`).
- Ordinary block sensitivity (`Cslib.QueryComplexity.blockSensitivity`) and parity (`Cslib.parity`,
  `Cslib.QueryComplexity.blockSensitivity_parity`) are imported from `Cslib` and `CslibFrontier`.
- Hoeffding concentration for independent Bernoulli sums in Fact 1.1 is proved via Mathlib's
  `ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` / explicit Chernoff bound.

## Formalization Notes

- **Explicit universal constants**: Rather than hiding asymptotic constants in `O(·)` / `Ω(·)`,
  all inequalities carry explicit concrete constants (`corrToRandConst`, `bootstrapPhaseFactor`,
  `compConst`, `144`, `40000`) proved unconditionally under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- **Martingale formulation in Section 4**: Rather than padding the bootstrapping decision tree with
  dummy vertices to equalize path lengths, `BootstrapMartingale.lean` proves exact tree-induction
  martingale identities (`condExp_otllr_sub_eq_driftSum`, `condExp_martingale_sq_eq_varSum`) and
  `Bootstrap.lean` carries an `r`-phase induction on the potential
  `progress v + 0.001 * r * 1[halted v]`, yielding the exact same halting probability bound
  `≥ 0.99` with a cleaner structural proof.
- **Non-vacuity witnesses**: `witness_fbs_parity_three` proves `fbs(XOR_3) = 3` and instantiates
  Theorem 1.6 on `XOR_3 ∘ XOR_3`; `witness_parity_five` instantiates `xorSelectionDist` on `XOR_5`
  together with Theorems 1.2 and 1.3.
