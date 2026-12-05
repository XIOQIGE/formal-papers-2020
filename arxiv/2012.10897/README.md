# Achieving Positive Rates with Predetermined Dictionaries (`arXiv:2012.10897v1`)

Lean 4 formalization of Ghurumuruhan Ganesan, *Achieving positive rates with predetermined
dictionaries* (`arXiv:2012.10897v1`).

## Formalization Notes

The notes below record discrepancies identified between the compiled LaTeX source
(`Submission-34-latex.tex`, `arXiv:2012.10897v1`) and exact
mathematical statements.

### 1. Strict Error Bound in Proposition 1

- **Source location**: `Submission-34-latex.tex:374-379`
  (Proposition ) and `:392` (proof).
- **Note**:
  Equation `(4.1)` (`dx_def`, `:358`) defines an $\varepsilon$-probable set via the non-strict
  probability lower bound
  $$\mathbb{P}(\theta_x \in D(x, \varepsilon)) \ge 1 - \varepsilon,$$
  and Proposition  claims that if $M < \#\mathcal{X}_0 / (d_L(\varepsilon) \cdot d_R(\varepsilon))$, then there exist a code $\mathcal{C} \subseteq \mathcal{X}_0$ of size $M$ and a decoder $g$ with **strict** decoding error probability $q(\mathcal{C}, g, \mathcal{D}) < \varepsilon$ (`:378`). However, the proof (`:392`) establishes that the conflict-set decoder succeeds with probability at least $1 - \varepsilon$, i.e. $q(\mathcal{C}, g, \mathcal{D}) \le \varepsilon$ ("at most $\varepsilon$").
- **Counterexample (`standard Lean axioms` only)**:
  In `Papers/arxiv_2012_10897/ConflictSetDecoding.lean`,
  `Papers.arxiv_2012_10897.conflict_set_decoding_strict_false` and
  `Papers.arxiv_2012_10897.not_forall_conflict_set_decoding_strict` construct a concrete erasure
  channel with $\mathcal{X}_0 = \mathrm{Fin}\,5$, $\mathcal{Y}_0 = \mathrm{Option}\,(\mathrm{Fin}\,5)$,
  $\varepsilon = 1/2$, $M = 2$, $D(x) = \{\mathrm{some}\,x\}$, and
  $\mathbb{P}(\theta_x = \mathrm{some}\,x) = \mathbb{P}(\theta_x = \mathrm{none}) = 1/2$.
  Here $1 - \varepsilon = 1/2 \le \mathbb{P}(\theta_x \in D(x))$ and
  $M = 2 < 5 / (1 \cdot 1) = \#\mathcal{X}_0 / (d_L \cdot d_R)$, yet for every code $\mathcal{C}$ of
  size $2$ and every decoder $g : \mathcal{Y}_0 \to \mathcal{C}$, some codeword $x \in \mathcal{C}$
  differs from $g(\mathrm{none})$ and therefore incurs error probability at least
  $\mathbb{P}(\theta_x = \mathrm{none}) = 1/2 = \varepsilon$.
- **Repair and downstream impact**:
  - `Papers.arxiv_2012_10897.conflict_set_decoding_le` proves the sharp bound
    $q(\mathcal{C}, g, \mathcal{D}) \le \varepsilon$ under the non-strict hypothesis
    $1 - \varepsilon \le \mathbb{P}(\theta_x \in D(x))$.
  - `Papers.arxiv_2012_10897.conflict_set_decoding_lt_of_strict` proves the strict conclusion
    $q(\mathcal{C}, g, \mathcal{D}) < \varepsilon$ under the strengthened strict hypothesis
    $1 - \varepsilon < \mathbb{P}(\theta_x \in D(x))$.
  - Downstream Theorem 2 (, `Papers.arxiv_2012_10897.general_channel_positive_rate_achievable`)
    retains its strict error bound $q(\mathcal{C}_n, g_n) < \varepsilon$ unconditionally by applying
    `conflict_set_decoding_le` at tolerance $\delta = \varepsilon / 2 < \varepsilon$.

## Source & Attribution

- **Title**: *Achieving positive rates with predetermined dictionaries*
- **Author(s)**: Ghurumuruhan Ganesan
- **Copyright**: Copyright © 2020 Ghurumuruhan Ganesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.10897 (`arXiv:2012.10897v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

All definitions, propositions, theorems, corollaries, and examples in the compiled TeX source
(`Submission-34-latex.tex`) are formalized inside
`namespace Papers.arxiv_2012_10897` and proved with zero `sorry`s strictly under standard Lean
axioms, with no external axiom extensions or unproved conjectures:

- In Proposition 1 (, `Submission-34-latex.tex:374-379`), the literal strict
  inequality `q(C, g, D) < ε` under the weak assumption `1 - ε ≤ P(θ_x ∈ D(x))` is refuted by a
  finite erasure-channel counterexample and repaired to the sharp bound `q(C, g, D) ≤ ε` (as well
  as `< ε` under strict `1 - ε < P(θ_x ∈ D(x))`). Downstream Theorem 2 retains
  its strict `< ε` error bound by running conflict-set decoding at tolerance `δ = ε / 2`. See
  `## Formalization Notes`.
- For the Section 2 binary symmetric channel specialization (`Submission-34-latex.tex:226`),
  `binary_symmetric_channel_positive_rate_achievable` retains Theorem 1's standing bound
  `p = 2 * p_f < 1 / 2` (`p_f < 1 / 4`) while proving positive-rate achievability directly
  without requiring `μ_e(n) → ∞` because erasures vanish almost surely.
- Figure 1 (`alpha_not.eps`) plots the numerical curve `1 - α₀` vs. `p`; the paper's quantitative
  claim at asymmetry `Δ = 0.05` and crossover probability `p = 0.08` is proved rigorously as an
  exact inequality (`bacThreshold (2 / 25) (1 / 20) < 1`), together with both unrestricted and
  dictionary-constrained achievability witnesses.

## Module Map

| Module | Contents |
|:--- |:--- |
| [../arxiv-2012.10897.lean](Papers/arxiv_2012_10897/) | Root export importing all six paper modules |
| [BinaryChannelDefs.lean](Papers/arxiv_2012_10897/BinaryChannelDefs.lean) | Section 2 binary substitution/erasure channel, dictionary & unrestricted achievability, Gilbert-Varshamov packing, two-stage decoder |
| [BinaryChannelThm.lean](Papers/arxiv_2012_10897/BinaryChannelThm.lean) | Two-sided multiplicative Chernoff bound, Theorem 1, unrestricted & BSC specializations, non-vacuity witness |
| [ConflictSetDecoding.lean](Papers/arxiv_2012_10897/ConflictSetDecoding.lean) | Section 4.1 bipartite conflict-set decoding, amended Proposition 1, strict variant, finite counterexample, witness |
| [TypicalSets.lean](Papers/arxiv_2012_10897/TypicalSets.lean) | Sections 3 & 4.2 base-`\|X\|` conditional entropies, two-sided typical sets, Chebyshev concentration, slice-sum identity |
| [GeneralChannel.lean](Papers/arxiv_2012_10897/GeneralChannel.lean) | Sections 3 & 4.2 good input set `A_{n,4}(δ)`, fiber cardinality bounds, `ChannelBlockCode` bridge, Theorem 2, dictionary & unrestricted achievability, witness |
| [BinaryAsymmetricExample.lean](Papers/arxiv_2012_10897/BinaryAsymmetricExample.lean) | Section 3 binary asymmetric channel entropies (`InformationTheory.binaryAsymmetricChannel` on `Bool`), threshold `α₀`, achievability corollaries, Figure 1 witnesses (`Δ = 0.05`, `p = 0.08`) |

## Key Formalized Results

| Source Item | Lean Declaration (`Papers.arxiv_2012_10897.*`) | Notes |
|:--- |:--- |:--- |
| Binary substitution/erasure channel (`:180`) | `binaryChannelCorrupt`, `binaryChannelError`, `IsDictionaryAchievableRate`, `IsBinaryAchievableRate` | `Option (Fin 2)` channel model; dictionary & unrestricted achievability |
| Gilbert-Varshamov packing (`:243-255`) | `exists_code_gilbert_subset`, `exists_code_gilbert_binary_entropy_bound` | Uses `TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase` |
| Two-stage decoder (`:258-265`) | `reduceWord`, `twoStageDecoder`, `twoStageDecoder_correct` | Corrects whenever `2 * T_f + T_e < d` |
| Theorem 1 (, `:216-221`) | `binary_channel_positive_rate_achievable`, `binary_channel_unrestricted_positive_rate_achievable`, `exists_nontrivial_binary_channel_witness` | Infinite-product channel witness included |
| BSC special case (`:226`) | `binary_symmetric_channel_positive_rate_achievable` | Direct proof handling `p_e = 0` with `p_f < 1 / 4` |
| Proposition 1 (, `:374-379`) | `conflict_set_decoding_le`, `conflict_set_decoding_lt_of_strict` | Repaired (`≤ ε`); strict `< ε` refuted in `conflict_set_decoding_strict_false` / `not_forall_conflict_set_decoding_strict` |
| Typical sets & weak law (`:401-422`) | `margTypicalFinset`, `typicalPairFinset`, `typicalSlice`, `prob_typicalPairFinset_ge`, `sum_typicalSlice_eq_sum_typicalPairFinset` | Base-`\|X\|` Chebyshev concentration |
| Good input set & fibers (`:444-488`) | `goodInputFinset`, `prob_goodInputFinset_ge`, `card_goodInputFinset_ge`, `card_typicalSlice_le`, `card_conflict_typicalSlice_le` | Fiber bounds for `A_{n,4}(δ)` and `D_n(x, δ)` |
| Theorem 2 (, `:300-305`) | `general_channel_positive_rate_achievable`, `generalChannelError_eq_maxBlockError`, `exists_nontrivial_general_channel_witness` | Bridges to `InformationTheory.maxBlockError` |
| Dictionary & unrestricted corollaries (`:306`) | `general_channel_dictionary_rate_achievable`, `general_channel_unrestricted_achievable` | `F`-achievable corollary and `InformationTheory.IsAchievableMaxRate` |
| Section 3 Example & Fig. 1 (`:313-330`) | `pmfEntropyBase_uniformFintype_bool`, `pmfEntropyBase_channelOutputPMF_binaryAsymmetricChannel`, `condEntropyYGivenXBase_uniformFintype_binaryAsymmetricChannel`, `condEntropyXGivenYBase_uniformFintype_binaryAsymmetricChannel`, `bacThreshold`, `condEntropy_sum_binaryAsymmetricChannel`, `binaryAsymmetricChannel_positive_rate_achievable`, `binaryAsymmetricChannel_unrestricted_achievable`, `bacThreshold_witness_lt_one`, `exists_binaryAsymmetricChannel_figure1_positive_rate`, `exists_binaryAsymmetricChannel_figure1_dictionary_rate` | Uses `InformationTheory.binaryAsymmetricChannel` on `Bool`; exact proof of `1 - α₀ > 0` at `Δ = 0.05`, `p = 0.08` |
