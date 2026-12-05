# An Estimator for Matching Size in Low Arboricity Graphs with Two Applications

Lean 4 (`v4.36.0`) formalization of Hossein Jowhari, *An Estimator for Matching Size in Low
Arboricity Graphs with Two Applications* (`arXiv:2011.11706`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An Estimator for Matching Size in Low Arboricity Graphs with Two Applications*
- **Author(s)**: Hossein Jowhari
- **Copyright**: Copyright © 2020 Hossein Jowhari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.11706 (`arXiv:2011.11706`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2011_11706`) | Summary |
| :--- | :--- | :--- |
| Definition (`main.tex:215-220`) | `IsLocallySuperior`, `locallySuperiorCount` | Locally superior vertices and count `ℓ(G)` |
| Observation `obs:Y` (`main.tex:357-361`) | `obs_pair_not_both_in_Y2` | `y` and `M(y)` cannot both lie in `Y₂ = N(X₂)` |
| Observation `obs:X2degree` (`main.tex:375-378`) | `obs_X2_degree_ge` | Every `x ∈ X₂` has degree at least `α + 1` |
| Lemma `lem:locally superior` (`main.tex:290-294`) | `locallySuperiorCount_bounds_of_arboricity` | `m(G) ≤ ℓ(G) ≤ (α + 2) m(G)` for arboricity `≤ α` |
| Observation `obs:Y''` (`main.tex:505-510`) | `obs_Y''_assignment` | Injective assignment `Y'' → Y₁ ⊕ M₃` avoiding `Y' \ {y'}` |
| Lemma `lem:planar` (`main.tex:430-434`) | `locallySuperiorCount_le_planar` | `2 ℓ(G) ≤ 7 m(G)` (`ℓ(G) ≤ 3.5 m(G)`) for planar `G` |
| Algorithm 1 & Lemma `lem:locally superioralg` (`main.tex:855-878`) | `highLevelEstimatorPMF`, `highLevelEstimator_prob_bound` | `(1 ± ε)`-approximation to `ℓ(G)` with probability `≥ 7/8` |
| Theorem `thm:planar` (`main.tex:943-948`) | `planarMatchingStream`, `streaming_planar_matching_approx` | One-pass vertex-arrival streaming `(3.5 + ε)`-approx in `O((√n / ε²) log n)` bits |
| Lemma `lem:Sample` (`main.tex:1026-1033`) | `samplePMF`, `samplePMF_contains_max_matching` | `Sample_{100k, 2, O(log k)}` contains a size-`m(G)` matching w.p. `≥ 1 - 1/k^c` |
| Lemma `lem:vorotnikova` (`main.tex:1058-1062`) | `vorotnikovaEstimator`, `vorotnikova_estimator_bounds` | `m(G) ≤ A'(G) ≤ 12.5 m(G)` (proved via `A'(G) ≤ 8 m(G)`) |
| Simultaneous Protocol Theorem (`main.tex:1096-1102`) | `simultaneous_protocol_planar_exact_small`, `simultaneous_protocol_planar` | Public-coin vertex-partition `(3.5 + ε)`-approx w.p. `≥ 3/4` |
| Threshold counterexample & witnesses | `vorotnikova_threshold_counterexample`, `joint_nonvacuity_witness` | `K_{1,4}` threshold witness and `C_4` joint non-vacuity |

## Module Structure

- `Papers/arxiv_2011_11706/Defs.lean`: core graph definitions (`IsLocallySuperior`, `matchingSize`,
  `HasArboricityLE`), matching partner involution, maximal-matching `2`-approximation, and length
  `1`, `3`, `5`, `7` augmenting-path impossibility lemmas.
- `Papers/arxiv_2011_11706/Arboricity.lean`: recursive assignment procedure (`AssignmentDecomp`),
  Observations `obs:Y` and `obs:X2degree`, and Lemma `lem:locally superior`.
- `Papers/arxiv_2011_11706/Vorotnikova.lean`: planar bipartite and induced-subgraph edge bounds
  from `SimpleGraph.IsTopologicallyPlanar.euler_edge_bounds`, and Lemma `lem:vorotnikova`.
- `Papers/arxiv_2011_11706/Planar.lean`: Observation `obs:Y''` and Lemma `lem:planar`
  (`2 ℓ(G) ≤ 7 m(G)`).
- `Papers/arxiv_2011_11706/Algorithm1.lean`: finite uniform Markov/Chebyshev inequalities and
  hypergeometric moment analysis of Algorithm 1 (`highLevelEstimator_prob_bound`).
- `Papers/arxiv_2011_11706/EdgeSamplingBase.lean`: definitions of `Sample_{b, 2, r}`
  (`sampleOnePMF`, `samplePMF`, `sampleWithSelector`) and deterministic heavy/light matching
  extension (`exists_matching_of_light_and_heavy`).
- `Papers/arxiv_2011_11706/EdgeSampling.lean`: probabilistic heavy/light analysis of
  `Sample_{100k, 2, r}` (`samplePMF_contains_max_matching` and
  `sampleWithSelector_three_trials_approx`).
- `Papers/arxiv_2011_11706/Streaming.lean`: `IsVertexArrivalStream`, concrete two-thread
  `Cslib.Streaming.Randomized` implementation (`planarMatchingStream`), bit-space bound
  (`planarMatchingStream_spaceLE`), and Theorem `thm:planar`.
- `Papers/arxiv_2011_11706/Simultaneous.lean`: `VertexPartition`, `PlayerInput`, public-coin
  `SimultaneousProtocol`, explicit `Cslib.BitString` communication bound, and both the exact
  small-matching (`r₂ = O(log k)`) and `O((n^(2/3) / ε²) log n)`-bit (`r₂ = 3`) simultaneous
  protocol theorems.
- `Papers/arxiv_2011_11706/Witnesses.lean`: explicit topological planar embeddings of `K_{1,4}`
  and `C_4` in `ℂ`, `vorotnikova_threshold_counterexample`, and `joint_nonvacuity_witness`.
- `Papers/arxiv_2011_11706.lean`: top-level umbrella module re-exporting all submodules.

## Formalization Notes

1. **Case-switching threshold in the simultaneous protocol (`main.tex:1092, 1107-1108`, `arXiv:2011.11706`)**:
   In `main.tex:1092`, the referee selects Thread 1 when `z₃ ≥ k / 12.5`, and `main.tex:1107-1108`
   infers `m(G) ≥ k / 12.5` from Lemma `lem:vorotnikova` (`m(G) ≤ A'(G) ≤ 12.5 m(G)`). That
   implication does not hold in general: on the planar star graph `K_{1,4}` with `k = 25`,
   `A'(K_{1,4}) = 4 ≥ 25 / 12.5 = 2` while `m(K_{1,4}) = 1 < 2` (verified in
   `Papers.arxiv_2011_11706.vorotnikova_threshold_counterexample`). Changing the referee
   threshold to `z₃ ≥ k` makes both branches valid: `z₃ ≥ k` implies `m(G) ≥ z₃ / 12.5 ≥ k / 12.5`
   (giving `s ≥ n / ℓ(G)`), while `z₃ < k` implies `m(G) ≤ z₃ < k`. In addition, the Thread-1
   sample size `s` is clamped to `min n ⌈12.5 n / k⌉` so sampling without replacement remains
   well-defined for small `n` (where `s = n` yields exact `ℓ(G)`).

2. **Bit-complexity vs. word-complexity and Thread-2 repetitions (`main.tex:85, 89, 250, 267, 947, 1085, 1100, 1124`, `arXiv:2011.11706`)**:
   Throughout the abstract (`main.tex:85, 89`), introduction (`main.tex:250, 267`), and proofs
   (`main.tex:913, 922, 1124`), space and per-player communication are stated in bits with a
   `log n` factor (`O((√n / ε²) log n)` bits for streaming and `O((n^(2/3) / ε²) log n)` bits for
   simultaneous communication), while the theorem statements (`main.tex:947, 1100`) omit the
   `log n` bit-width of vertex identifiers and degrees (word complexity). Furthermore, in the
   simultaneous protocol, running `r₂ = O(log k)` repetitions of `Sample_{100k, 2, 1}` in Thread 2
   (`main.tex:1084-1085`) incurs `O(n^(2/3) log² n)` bits per player (from `r₂ b² log n` in
   `main.tex:1052`). We formalize both:
   - `Papers.arxiv_2011_11706.simultaneous_protocol_planar_exact_small` keeps
     `r₂ = Nat.clog 2 (16 * k) + 1`, recovering exact `m(G)` when `A'(G) < k` with communication
     `O(n^(2/3) (ε⁻² + log n) log n)` bits per player;
   - `Papers.arxiv_2011_11706.simultaneous_protocol_planar` uses `r₂ = 3` constant trials
     (which already guarantees a `(4 / 3)`-approximation in the small-matching branch with
     probability `≥ 7 / 8`), achieving the full `(3.5 + ε)`-approximation on all planar graphs
     with `O((n^(2/3) / ε²) log n)` bits per player.

3. **Proof completion in Lemma `lem:planar` (`main.tex:500-501, 666-669`, `arXiv:2011.11706`)**:
   Both Observation `obs:Y''` and Lemma `lem:planar` hold verbatim as stated. In the proof of
   Lemma `lem:planar`, a vertex `y' ∈ (L ∩ Y') \ Y''` of degree at least `3` may still be adjacent
   to its partner's assigned unmatched vertex in `X₁`, placing one incident edge outside `E''`.
   Augmenting `Y''` inside the proof to also include vertices of `L ∩ Y'` having an unmatched
   neighbor (assigning each to `M(y') ∈ Y₁`, which cannot have another neighbor in `Y'` by absence
   of length-5 augmenting paths) preserves Observation `obs:Y''` and ensures all edges incident to
   `Y'''` lie in `E''`.
