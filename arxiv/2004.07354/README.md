# Efficient Algorithms for Battleship (`arXiv:2004.07354`)

A complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of *Efficient Algorithms for Battleship*
by Loïc Crombez, Guilherme D. da Fonseca, and Yan Gerard (`arXiv:2004.07354`), proved
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Efficient Algorithms for Battleship*
- **Author(s)**: Loïc Crombez, Guilherme D. da Fonseca, Yan Gerard
- **Copyright**: © 2020 Loïc Crombez, Guilherme da Fonseca, and Yan Gerard
- **Source**: https://arxiv.org/abs/2004.07354 (`arXiv:2004.07354`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

The formalization lives entirely in `namespace Papers.arxiv_2004_07354` and builds directly on
canonical upstream libraries:

- **`Cslib.DecisionTree`** (`CslibFrontier.Computability.DecisionTree.Basic`,
  `CslibFrontier.Computability.DecisionTree.Leaves`): Battleship shooting algorithms are modeled
  as `Cslib.DecisionTree (ℤ × ℤ) (ℤ × ℤ)` with hit oracle `hitOracle S p q = decide (p + q ∈ S)`,
  and `misses` is proved equal to the count of `false` answers along `Cslib.DecisionTree.path`
  (`misses_eq_count_path`).
- **`Mathlib`**: `convexHull ℝ` (`Mathlib.Analysis.Convex.Hull`), `SimpleGraph.Reachable` /
  `SimpleGraph.induce` (`Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected`),
  `Asymptotics.IsBigO` (`Mathlib.Analysis.Asymptotics.Defs`), `Real.log`
  (`Mathlib.Analysis.SpecialFunctions.Log.Basic`), and `Collinear`
  (`Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional`).

### Modules

| Module | Contents |
|---|---|
| `Papers/arxiv_2004_07354.lean` | Top-level export module |
| `Papers/arxiv_2004_07354/Defs.lean` | Decision tree complexity `c(S)`, parallelogram-free sets, polyominoes, HV-convexity, digital convexity, lattice width `w(S)`, lattice diameter `d(S)` |
| `Papers/arxiv_2004_07354/Preliminaries.lean` | General upper bound `c(S) ≤ n - 1`, line segment complexity `c(S) = 1`, Theorem 1 (parallelogram-free `c(S) = n - 1`), bidirectional ray-shooting combinator |
| `Papers/arxiv_2004_07354/HVConvex.lean` | Lemmas 1–2, Claims 1–2, Staircase Shooting Algorithm, Theorem 2 (`O(log n)` complexity for HV-convex polyominoes) |
| `Papers/arxiv_2004_07354/LatticeGeometry.lean` | `GL₂(ℤ)` unimodular maps, Chord Maximizer at a Vertex Lemma, `gcd` characterization of lattice diameter |
| `Papers/arxiv_2004_07354/BaranyFuredi.lean` | Lemma 3 (`l:Barany`, Bárány–Füredi 2001): unconditional upper bound `w(S) ≤ ⌊(4/3) d(S)⌋ + 1`, sharpness for all `d ≥ 1`, and boundary witness at `d = 0` |
| `Papers/arxiv_2004_07354/BlaschkeLebesgue.lean` | Elementary horizontal-slice lattice triangle count, Lemma 4 (`l:bla`, repaired for `|S| ≥ 3` + boundary counterexamples), Lemma 5 (`l:bla2`, unconditional `|S| ≥ (1/4) w(S)²`) |
| `Papers/arxiv_2004_07354/DigitalConvex.lean` | Claim 3 (`c:dio`), Width Shooting Algorithm, Theorem 3 (`t:final`, `O(log log n)` complexity for digital convex sets), non-degenerate witnesses |

## Paper-to-Lean Result Mapping

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2004_07354.*`) |
|---|---|
| General upper bound (`c(S) ≤ n - 1`, `main.tex:173`) | `battleshipComplexity_le_card_sub_one` |
| Horizontal segment (`c(S) = 1`, `main.tex:144-146`) | `battleshipComplexity_horizSegment` |
| Theorem 1 (Parallelogram-free shapes, `main.tex:204-206`) | `battleshipComplexity_eq_card_sub_one_of_isParallelogramFree` |
| Lemma 1 (`l:hv_stair`, `main.tex:242-244`) | `hv_stair_step` |
| Lemma 2 (`l:hv_monotonic`, `main.tex:254-256`) | `hv_rightEndpoints_monotonic_pairwise`, `hv_rightEndpoints_monotonic` |
| Claim 1 (`c:topmost`, `main.tex:326-329`) | `staircase_topmost_unique_double_miss` |
| Claim 2 (`c:bound`, `main.tex:341-344`) | `staircase_best_shot_miss_bound` |
| Theorem 2 (`t:HV`, `main.tex:281-283`) | `battleshipComplexity_le_hvConvex`, `hvConvex_battleshipComplexity_bigO`, `hvConvex_maxComplexity_isBigO` |
| Lemma 3 (`l:Barany`, `main.tex:402-404`) | `barany_furedi_width_le`, `barany_furedi_width_le_floor`, `barany_furedi_sharp`, `barany_furedi_sharp_fails_zero` |
| Lemma 4 (`l:bla`, `main.tex:409-411`) | `discrete_blaschke_lebesgue`, `discrete_blaschke_lebesgue_of_width_pos`, `discrete_blaschke_lebesgue_counterexample_singleton`, `discrete_blaschke_lebesgue_counterexample_pair`, `discrete_blaschke_lebesgue_step_iii_counterexample` |
| Lemma 5 (`l:bla2`, `main.tex:426-428`) | `discrete_blaschke_lebesgue_simple`, `latticeWidth_sq_le_four_mul_card` |
| Claim 3 (`c:dio`, `main.tex:460-462`) | `width_shooting_at_most_one_per_line`, `card_hullLatticePoints_bidirRaySlice_le_width_add_one` |
| Theorem 3 (`t:final`, `main.tex:441-443`) | `battleshipComplexity_le_digitalConvex`, `digitalConvex_battleshipComplexity_bigO`, `digitalConvex_maxComplexity_isBigO` |

## Formalization Notes

During formalization of `arXiv:2004.07354`, two small boundary-case refinements were identified and
verified by explicit Lean counterexamples and repaired theorems:

1. **Lemma 3 (`l:Barany`, `main.tex:402-404`, `arXiv:2004.07354`) — tightness at `d(S) = 0`**:
   The upper bound `w(S) ≤ ⌊(4/3) d(S)⌋ + 1` holds unconditionally for every digital convex set
   (`Papers.arxiv_2004_07354.barany_furedi_width_le`,
   `Papers.arxiv_2004_07354.barany_furedi_width_le_floor`), and the sharpness statement ("for any
   fixed diameter, this bound is best possible") holds for every positive diameter `d ≥ 1`
   (`Papers.arxiv_2004_07354.barany_furedi_sharp`). At `d = 0`, any digital convex set has at
   most one point and hence satisfies `w(S) = 0 < 1 = ⌊(4/3) · 0⌋ + 1`, witnessed by
   `Papers.arxiv_2004_07354.barany_furedi_sharp_fails_zero`.
2. **Lemma 4 (`l:bla`, `main.tex:409-411`, `arXiv:2004.07354`) — small-cardinality boundary and
   degenerate-quadrilateral step**:
   The inequality `n ≥ (3/8) w(S)² - (1/2) w(S) + 3` does not hold for `n ∈ {1, 2}`: the singleton
   `{(0, 0)}` and the two-point segment `{(0, 0), (1, 0)}` are digital convex sets with `w(S) = 0`,
   giving right-hand side `3 > n`
   (`Papers.arxiv_2004_07354.discrete_blaschke_lebesgue_counterexample_singleton`,
   `Papers.arxiv_2004_07354.discrete_blaschke_lebesgue_counterexample_pair`). Moreover,
   intermediate step (iii) of the proof (`n ≥ (1/2) d(S) w(S) + 3`, `main.tex:419`) assumes at
   least `e ≥ 4` boundary lattice points on the quadrilateral `xayb`, which fails when `x` or `y`
   coincides with `a` or `b` and `xayb` degenerates to a triangle — witnessed by the unit triangle
   `{(0, 0), (1, 0), (0, 1)}` (`n = 3`, `d = 1`, `w = 1`, right-hand side `3.5 > 3`;
   `Papers.arxiv_2004_07354.discrete_blaschke_lebesgue_step_iii_counterexample`). Using the
   sharp triangle bound `2 n ≥ d(S) w(S) + 5`
   (`Papers.arxiv_2004_07354.two_mul_card_ge_diam_mul_width_add_five`), the conclusion of
   Lemma 4 holds for all digital convex sets with `|S| ≥ 3`
   (`Papers.arxiv_2004_07354.discrete_blaschke_lebesgue`) and automatically whenever `w(S) ≥ 1`
   (`Papers.arxiv_2004_07354.discrete_blaschke_lebesgue_of_width_pos`), while Lemma 5 (`l:bla2`,
   `n ≥ (1/4) w(S)²`) holds unconditionally for all digital convex sets
   (`Papers.arxiv_2004_07354.discrete_blaschke_lebesgue_simple`).
