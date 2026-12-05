# Online Simple Knapsack with Reservation Costs (`arXiv:2009.14043`)

Lean 4 (`v4.36.0`) formalization of all definitions, algorithms, lemmas, and theorems in *Online Simple Knapsack with Reservation Costs* (`arXiv:2009.14043`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Online Simple Knapsack with Reservation Costs*
- **Author(s)**: Hans-Joachim Boeckenhauer, Elisabet Burjons, Fabian Frei, Juraj Hromkovic, Henri Lotze, Peter Rossmanith
- **Copyright**: Copyright © 2020 Hans-Joachim Boeckenhauer, Elisabet Burjons, Fabian Frei, Juraj Hromkovic, Henri Lotze, Peter Rossmanith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.14043 (`arXiv:2009.14043`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All declarations live in `namespace Papers.arxiv_2009_14043` and are re-exported by `Papers/arxiv_2009_14043.lean`, reusing Mathlib's `Real.goldenRatio` (`φ`), `Real.sqrt`, `Real.cos`, and `Real.arccos`.

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2009_14043`) | Summary |
| :--- | :--- | :--- |
| Model (`ReserveKP`, Sec. 1.2) | `ValidInstance`, `optGain`, `Action`, `OnlineAlgorithm`, `OnlineAlgorithm.gain`, `IsCompetitive`, `OnlineAlgorithm.IsNonrejecting` | Deterministic online simple knapsack with reservation cost factor `α` |
| Algorithm 1 (`alg:alphatinyupperb`, Sec. 2.1) | `algTiny`, `tinyRatio`, `tinyMu` | Rejecting algorithm for small reservation costs |
| Theorem 1 (`thm:ubtiny`, Sec. 2.1) | `thm_ubtiny`, `algTiny_competitive` | Tight upper bound `2` on `(0, 1/4]` and `(1 + √(5 - 4α)) / (2(1 - α))` on `[1/4, √2 - 1)` |
| Theorem 2 (`thm:ubsmall`, Sec. 2.2) | `thm_ubsmall` | Ratio `≤ 2 + α` for `0 < α ≤ 1/2` |
| Theorem 3 (`thm:ubsmall2`, Sec. 2.2) | `thm_ubsmall2`, `algMedium_competitive`, `algMedium_isNonrejecting` | Ratio `≤ 2 + α` for `1/2 < α < φ - 1` (nonrejecting) |
| Algorithm 2 (`fig:Asub`, Sec. 2.2) | `algMedium` | Nonrejecting threshold-trigger algorithm (`τ = 1 / (2 + α)`) |
| Lemma 4 (`lem:res_size`, Sec. 2.2) | `lem_res_size` | Reserved size `R < 1 / ((2 + α)(1 - α))` |
| Lemma 5 (`lem:minpack`, Sec. 2.2) | `lem_minpack` | Packing `≥ 1 / ((2 + α)(1 - α))` yields ratio `≤ 2 + α` |
| Lemma 6 (`lem:order`, Sec. 2.2) | `lem_order` | Prefix-sorting reduction preserving ratio `> 2 + α` |
| `α₄` characterization (`main.tex:801-807`) | `alpha4`, `alpha4_poly`, `alpha4_bounds`, `alpha4_unique_in_Icc` | Trigonometric closed form `α₄ ∈ (0.445, 0.446)` |
| Lemma 7 (`lem:largeitems`, Sec. 2.2) | `lem_largeitems` | At most 1 large item (`0 < α ≤ α₄`) or 2 (`α₄ < α ≤ 1/2`) before trigger |
| Lemma 8 (`lem:smallelements`, Sec. 2.2) | `lem_smallelements_insert_before_trigger`, `lem_smallelements` | Small-item insertion before trigger achieves ratio `≤ 2 + α` or improves ratio |
| Algorithm 3 (`fig:Alub`, Sec. 2.3) | `algLarge` | Nonrejecting threshold-trigger algorithm (`τ = 1 - α`) |
| Lemma 9 (`lem:res_size_bigalpha`, Sec. 2.3) | `lem_res_size_bigalpha` | Reserved size `R < 1` |
| Lemma 10 (`lem:order2`, Sec. 2.3) | `lem_order2` | Prefix-sorting reduction preserving ratio `> 1 / (1 - α)` |
| Theorem 11 (`thm:ublarge`, Sec. 2.3) | `thm_ublarge`, `algLarge_isNonrejecting` | Ratio `≤ 1 / (1 - α)` for `φ - 1 ≤ α < 1` (nonrejecting) |
| Theorem 12 (`lb:smallalpha`, Sec. 3.1) | `thm_lb_smallalpha` | Lower bound `2` for all `α > 0` |
| Generic 4-item adversary (`fig:adv4items`, `equ:min_main`) | `adversary_four_item_bound`, `adversary_two_item_bound`, `adversary_one_item_bound` | Adversarial tree reduction |
| Theorem 13 (`lb:smallalphabetter`, Sec. 3.2) | `thm_lb_smallalphabetter_a`, `thm_lb_smallalphabetter_b`, `thm_lb_smallalphabetter_c`, `thm_lb_smallalphabetter`, `thm_lb_alpha_one` | Tight lower bounds on `[0.225, √2 - 1]`, `[√2 - 1, φ - 1]`, `[φ - 1, 1)`, plus unboundedness at `α = 1` |
| Theorem 14 (`thm:nonrejectinglb`, Sec. 4) | `thm_nonrejectinglb` | Lower bound `2 + α` for all nonrejecting algorithms (`0 < α`, in particular `0 < α ≤ 1`) |
| Table 1 summary (`main.tex:128-140`) | `tight_competitive_ratio`, `exists_nonvacuous_witnesses` | Combined tight upper & lower bounds across all four regimes of `(0, 1)` |

## Module Layout

- `Papers/arxiv_2009_14043/Defs.lean`: Core `ReserveKP` problem definitions, online algorithm model, competitive ratio, nonrejection, and greedy packing.
- `Papers/arxiv_2009_14043/Trigger.lean`: Threshold-trigger algorithm framework, universal reservation bound, nonrejection criterion, and inversion-eliminating prefix sorting.
- `Papers/arxiv_2009_14043/UpperSmall.lean`: Section 2.1 (Algorithm 1 and Theorem 1).
- `Papers/arxiv_2009_14043/UpperLarge.lean`: Section 2.3 (Algorithm 3, Lemmas 9–10, and Theorem 11).
- `Papers/arxiv_2009_14043/UpperMedium.lean`: Section 2.2 (Algorithm 2, `α₄` characterization, Theorems 2–3, Lemmas 4–7, and nonrejection).
- `Papers/arxiv_2009_14043/UpperMediumSmall.lean`: Lemma 8 (small-item insertion before trigger).
- `Papers/arxiv_2009_14043/LowerBounds.lean`: Section 3 (Theorem 12, 1-, 2-, and 4-item adversaries, Theorem 13, and `α = 1` boundary).
- `Papers/arxiv_2009_14043/Nonrejecting.lean`: Section 4 (Theorem 14), unified Table 1 tightness theorem, and non-vacuity witnesses.
- `Papers/arxiv_2009_14043.lean`: Thin public re-export umbrella.

## Formalization Notes

- **Boundary point `α = 1` in Theorem 13(c) (`lb:smallalphabetter`, `main.tex:1466`, `arXiv:2009.14043`)**: The source states the lower bound `1 / (1 - α)` for `φ - 1 ≤ α ≤ 1`. At `α = 1`, `1 / (1 - α)` is undefined and no finite competitive ratio is achievable. In the formalization, `Papers.arxiv_2009_14043.thm_lb_smallalphabetter_c` proves the finite lower bound `1 / (1 - α) ≤ ρ` for `φ - 1 ≤ α < 1`, and `Papers.arxiv_2009_14043.thm_lb_alpha_one` proves that no deterministic online algorithm achieves any finite competitive ratio at `α = 1`.
- **Root uniqueness domain in Section 2.2 (`main.tex:801-807, 861-864`, `arXiv:2009.14043`)**: The source text describes `α₄` and `0.5` as the unique positive real roots of `1 - 2α - α^2 + α^3` and `2 - 4α - α^2 + 2α^3`, respectively. Both roots are unique in the standing reservation-cost domain `[0, 1]` (`Papers.arxiv_2009_14043.alpha4_unique_in_Icc`), while over `(0, ∞)` each polynomial also has a second positive root strictly greater than `1`, witnessed by `Papers.arxiv_2009_14043.cubic_alpha4_second_pos_root` (`≈ 1.8019`) and `Papers.arxiv_2009_14043.cubic_half_second_pos_root` (`√2`).
- **Intermediate proof steps in Sections 2.1 and 2.2**: The formal proofs of `thm_ubtiny` and `thm_ubsmall2` establish the exact theorem statements of `arXiv:2009.14043` unconditionally, streamlining minor intermediate algebraic steps in the informal exposition (for instance, replacing the intermediate bound `α / (1 - α) < 1 - α` at `main.tex:1038` with the direct factorization `(1 - α)(2 + α)(1 - (1 + α)x - αR' - 1/(2 + α)) ≥ (1 - α - α^2)(1 - (2 + α)x) > 0` valid throughout `0 ≤ α < φ - 1`).
