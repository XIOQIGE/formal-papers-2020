# Non-Adaptive Matroid Prophet Inequalities (`arXiv:2011.09406`)

This package contains a complete Lean 4 formalization of *Non-Adaptive Matroid Prophet Inequalities*
by Shuchi Chawla, Kira Goldner, Anna R. Karlin, and J. Benjamin Miller (`arXiv:2011.09406`). Every
compiled mathematical claim in the source paper—the two `1/2`-approximation non-adaptive
`k`-uniform matroid prophet inequalities (Section 3), the ex-ante relaxation and Bernoulli coupling
to the matroid polytope (Section 4, Lemma 1), and the `1/32`-approximation non-adaptive graphic
matroid prophet inequality via low-in-degree graph orientation and random directed cuts (Section 5,
Lemma 2, Corollary 1, Claim 1, Algorithm 1, and Theorem 2)—is proved with zero `sorry`s under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two minor formalization
notes documented below and backed by compiling Lean witnesses.

## Source & Attribution

- **Title**: *Non-Adaptive Matroid Prophet Inequalities*
- **Author(s)**: Shuchi Chawla, Kira Goldner, Anna R. Karlin, J. Benjamin Miller
- **Copyright**: Copyright © 2020 Shuchi Chawla, Kira Goldner, Anna R. Karlin, J. Benjamin Miller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.09406 (`arXiv:2011.09406`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2011_09406` and are re-exported by
`Papers.arxiv_2011_09406`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2: Matroid, matroid polytope (`main.tex:475-494`) | `matroidPolytope`, `convex_matroidPolytope`, `convexHull_indep_subset_matroidPolytope` | `Defs.lean` |
| Section 2: Matroid prophet inequality instance & non-adaptive threshold algorithm (`main.tex:495-501`) | `ThresholdRule`, `greedyThresholdSelect`, `algVal`, `alg`, `optVal`, `opt`, `alg_le_opt` | `Defs.lean` |
| Section 3: Probabilistic `1/2`-approximation for `k`-uniform matroids (`main.tex:521-530`) | `kUniform_probabilistic_prophet_inequality` | `UniformProphet.lean` |
| Section 3: `OPT/(2k)` threshold `1/2`-approximation for `k`-uniform matroids (`main.tex:553-562`) | `kUniform_half_opt_prophet_inequality` | `UniformProphet.lean` |
| Section 4: Worst-case non-decreasing greedy ordering (`main.tex:609-615`) | `greedy_weight_ge_of_pairwise_le` | `ExAnteReduction.lean` |
| Section 4, Lemma 1 (`main.tex:618-653`): Ex-ante relaxation & Bernoulli reduction | `exAnte_bernoulli_reduction`, `exists_topQuantile_threshold`, `exists_measurable_optIndep`, `exists_deterministic_thresholdRule_ge_bernoulli` | `ExAnteReduction.lean` |
| Section 4, Lemma 1 (`main.tex:626-629`): Exact Bernoulli coupling `ALG(X) ≥ ALG(X')` | `avg_alg_realizedRule_eq`, `bernoulli_exact_coupling_ge`, `bernoulli_exact_coupling_eq`, `bernoulli_exact_coupling_continuous` | `BernoulliCoupling.lean` |
| Section 5: Blocking probability `b_i(S)` (`main.tex:789-799`) | `blockingProb`, `measure_mem_closure_eq_blockingProb`, `alg_ge_sum_expected_unblocked` | `Defs.lean` |
| Section 5, Lemma 2 (`main.tex:803-813`): Low-in-degree graph orientation | `inMass`, `exists_orientation_inMass_le_half` | `GraphicProphet.lean` |
| Section 5, Corollary 1 (`main.tex:815-830`): Incoming blockage bound | `blockingProb_sdiff_outEdges_le_half` | `GraphicProphet.lean` |
| Section 5, Claim 1 (`main.tex:837-857`): Random directed cut bound | `cutEdges`, `expected_randomCut_ge_one_eighth` | `GraphicProphet.lean` |
| Section 5, Algorithm 1 & Step 3 derandomization (`main.tex:866-877`) | `exists_cut_ge_one_eighth`, `graphic_matroid_prophet_inequality_randomized` | `GraphicProphet.lean` |
| Section 5, Theorem 2 (`main.tex:880-895`): `1/32`-approximation for graphic matroids | `graphic_matroid_prophet_inequality`, `graphic_matroid_prophet_inequality_continuous`, `simpleGraph_prophet_inequality` | `GraphicProphet.lean` |
| Intended-domain non-vacuity witnesses (`K₃` cycle matroid and `2`-uniform matroid) | `nonvacuity_graphic_matroid_k3`, `nonvacuity_orientation_and_cut_k3`, `nonvacuity_kUniform_two_three` | `NotesAndWitnesses.lean` |

## Module Overview

- [`Papers/arxiv_2011_09406.lean`](Papers/arxiv_2011_09406/): root export module importing all six
  submodules.
- [`Defs.lean`](Papers/arxiv_2011_09406/Defs.lean): matroid polytope (`matroidPolytope`), non-adaptive threshold rules
  (`ThresholdRule`), online greedy selection (`greedyThresholdSelect`), realized/expected values
  (`optVal`, `opt`, `algVal`, `alg`), Bernoulli subset weights (`bernoulliSubsetWeight`), blocking
  probabilities (`blockingProb`), and the order-oblivious unblocked-element lower bound
  (`alg_ge_sum_expected_unblocked`).
- [`UniformProphet.lean`](Papers/arxiv_2011_09406/UniformProphet.lean): Section 3 non-adaptive `1/2`-approximation prophet
  inequalities on `Matroid.unifOn Set.univ k`.
- [`ExAnteReduction.lean`](Papers/arxiv_2011_09406/ExAnteReduction.lean): Section 4 worst-case greedy ordering via Abel
  summation, Neyman–Pearson top-quantile thresholds (`QuantileThreshold`) handling both continuous
  and atomic distributions, measurable prophet-optimum selection, finite-multilinearity
  derandomization, and Lemma 1 (`exAnte_bernoulli_reduction`).
- [`BernoulliCoupling.lean`](Papers/arxiv_2011_09406/BernoulliCoupling.lean): exact order-by-order coupling between the
  original random weights `X` under quantile thresholds and the Bernoulli instance `X'`
  (`bernoulli_exact_coupling_ge`, `bernoulli_exact_coupling_eq`, and
  `bernoulli_exact_coupling_continuous`).
- [`GraphicProphet.lean`](Papers/arxiv_2011_09406/GraphicProphet.lean): Section 5 orientation existence (Lemma 2),
  incoming blockage bound (Corollary 1), random directed cut analysis (Claim 1), deterministic cut
  selection, and Theorem 2 (deterministic, randomized Algorithm 1, atomless `WithTop ℝ`, and
  `SimpleGraph` formulations).
- [`NotesAndWitnesses.lean`](Papers/arxiv_2011_09406/NotesAndWitnesses.lean): formalization-note witnesses and
  unconditional non-degenerate intended-domain non-vacuity theorems.

## Upstream Library Reuse

This formalization builds directly on canonical upstream carriers rather than redefining matroids,
graphs, orientations, or independence:

- **`Mathlib`**: `Matroid`, `Matroid.Indep`, `Matroid.closure`, `Matroid.IsBasis'`, `Graph`,
  `Graph.induce`, `Graph.restrict`, `Graph.ofSimpleGraph`, `SimpleGraph`,
  `ProbabilityTheory.iIndepFun`, `IndepFun.integral_fun_mul_eq_mul_integral`, and `Measure.pi`.
- **`PaperLib`**: `Matroid.rk`, `Matroid.unifOn` (`PaperLib.Combinatorics.Matroid.Rank`),
  `Graph.cycleMatroid` (`PaperLib.Combinatorics.Graph.CycleMatroid`), and forest vertex-edge
  counting / bridge reachability (`PaperLib.Combinatorics.Graph.Tree`).
- **`TauCeti`**: `Graph.Orientation`, `Graph.Orientation.ofHead`, and loop-orientation
  characterizations (`TauCeti.Combinatorics.Graph.Orientation.Basic`).

## Formalization Notes

During formalization of `arXiv:2011.09406`, two minor discrepancies between literal formulas in
`main.tex` and the mathematical argument were identified and resolved while preserving all main
theorems unconditionally:

1. **Quantile threshold vs. conditional-expectation threshold (`main.tex:650`, `main.tex:872`):**
   In the proof of Lemma 1 (`main.tex:643-650`), `t_i` is defined as the upper-tail conditional
   expectation `E[X_i | X_i ≥ F_i⁻¹(1 - p_i)]`, and line 650 then writes *"couple `X` and `X'`,
   so that `X_i ≥ t_i` if and only if `X'_i = t_i`"*. Similarly, Algorithm 1 Step 4
   (`main.tex:872`) sets `T_i = t_i` (also omitting the `1/4` scaling `p'_i = p_i / 4` used in the
   proof of Theorem 2 at `main.tex:890`). Setting the threshold literally to the conditional
   expectation `t_i` rather than the upper quantile `F_i⁻¹(1 - p'_i)` does not preserve acceptance
   probability `p'_i` and can violate `32 · ALG ≥ OPT` even on a single-edge graph `K₂`. As proved
   in `Papers.arxiv_2011_09406.literal_expectation_threshold_counterexample`, when the unique
   edge `e₀` of `K₂` takes value `99/100` with probability `99/100` and `199/100` with probability
   `1/100`, we have `OPT = 1`, `p_{e₀} = 1`, and `t_{e₀} = E[X_{e₀}] = 1`, yet the literal
   threshold `T_{e₀} = 1` accepts with probability `1/100 ≠ 1` and yields `ALG = 199/10000`, so
   `32 · ALG < OPT`. Using the scaled quantile threshold `F_i⁻¹(1 - p_i / 4)` (with randomized
   tie-breaking at point masses, derandomized via finite multilinearity into a single deterministic
   `ThresholdRule` for general distributions and a pure `WithTop ℝ` threshold for atomless
   distributions) restores both exact active probability `p_i / 4` and expected accepted value
   `≥ (p_i / 4) t_i`, establishing Lemma 1 (`exAnte_bernoulli_reduction`,
   `bernoulli_exact_coupling_ge`) and Theorem 2 (`graphic_matroid_prophet_inequality`,
   `graphic_matroid_prophet_inequality_randomized`,
   `graphic_matroid_prophet_inequality_continuous`) unconditionally.

2. **Non-loop condition in Corollary 1 (`main.tex:815-824`):**
   In Lean's general multigraph carrier `Graph V E`, edges may be self-loops (`o.tail i = o.head i`).
   A self-loop `i` is a loop in `G.cycleMatroid` (`i ∈ closure ∅`), so `b_i(S \ out(v)) = 1 > 1/2`
   even when `p ≡ 0` and every vertex has `inMass = 0 ≤ 1/2`, as witnessed by
   `Papers.arxiv_2011_09406.selfLoop_blockingProb_eq_one`. Corollary 1
   (`blockingProb_sdiff_outEdges_le_half`) is therefore stated with the explicit non-loop hypothesis
   `o.tail i ≠ o.head i` (automatically satisfied by every edge of any loopless graph or
   `SimpleGraph`). Lemma 2, Claim 1 (`expected_randomCut_ge_one_eighth`), and Theorem 2
   (`graphic_matroid_prophet_inequality`) hold verbatim for arbitrary finite multigraphs including
   self-loops, because any loop has `p_i = 0` in the matroid polytope.
