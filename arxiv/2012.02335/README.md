# Tight Chang's-Lemma-Type Bounds for Boolean Functions (`arXiv:2012.02335v2`)

Lean 4 (`v4.36.0`) formalization of:

> Sourav Chakraborty, Nikhil S. Mande, Rajat Mittal, Tulasimohan Molli, Manaswi Paraashar, and
> Swagato Sanyal, *"Tight Chang's-lemma-type bounds for Boolean functions"*, `arXiv:2012.02335v2`,
> https://arxiv.org/abs/2012.02335.

Every definition, observation, fact, claim, lemma, algorithm, theorem, and corollary in the
compiled source (`main.tex`) — including all cited results of
Chang (2002), Gopalan et al. (2011), Bernasconi and Codenotti (1999), Tsang et al. (2013),
Sanyal (2019), and Chattopadhyay et al. (2019) — is proved from first principles under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero megatheorem
axioms.

## Source & Attribution

- **Title**: *Tight Chang's-lemma-type bounds for Boolean functions*
- **Author(s)**: Sourav Chakraborty, Nikhil S. Mande, Rajat Mittal, Tulasimohan Molli, Manaswi Paraashar, Swagato Sanyal
- **Copyright**: Copyright © 2020 Sourav Chakraborty, Nikhil S. Mande, Rajat Mittal, Tulasimohan Molli, Manaswi Paraashar, Swagato Sanyal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.02335 (`arXiv:2012.02335v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Representation and Standing Conventions

- Boolean domains `{-1, 1}^n` are modeled by the canonical finite Boolean cube `ι → Bool` (or
  `Fin n → Bool`), with `+1 ↔ false` and `-1 ↔ true` via `Cslib.BitString.signVal`, parity
  characters `Cslib.BitString.chi`, Walsh–Fourier coefficients `Cslib.BitString.fourierCoeff`,
  parity evaluations `Cslib.parityOn`, and `𝔽₂`-polynomial degree via `Cslib.BitString.totalDegree`
  and `Cslib.BitString.bitVal`.
- Following `main.tex:260, 775, 829`, logarithms are taken base `2` (`Real.logb 2`), non-constant
  Boolean functions satisfy the standing hypothesis `k(f) ≥ 2` (equivalently `1 < k(f)`), and
  addressing/arity parameters `t = 2^m`, `t' = 2^{m'}`, `a = 2^{ma}`, and `ℓ = 2^{mℓ}` are exact
  powers of `2` (with explicit dyadic rounding in the parameter instantiations of Section 6.3 and
  the canonical inner-product bent function `PaperLib.BooleanFunction.innerProductBent s` on `2 s`
  variables).

## Module Overview

### Paper Modules (`namespace Papers.arxiv_2012_02335`)

- `Papers/arxiv_2012_02335.lean` — Top-level umbrella exporting all paper modules.
- `Papers/arxiv_2012_02335/Preliminaries.lean` — Section 1 (Lemma `lem:chang`), Section 4
  (`weight`, `supp`, `sparsity`, `rank`, `maxSuppEntropy`, `maxRankEntropy`, Parseval, uncertainty
  principle, Fourier granularity, `𝔽₂`-degree vs. sparsity and Fourier basis-change invariance,
  Sanyal's rank bound, parameter relationships, `AND`, bent functions, point indicators,
  Addressing, and composed Addressing), and Appendix A (equivalence of the dimension-bound and
  weight-bound forms of Chang's lemma).
- `Papers/arxiv_2012_02335/LowerBounds.lean` — Section 1.1 (Chang's-lemma threshold bounds for
  `t ∈ {k(f), k'(f), k''(f)}`), Section 2 (TWXZ constant-affine-subspace lemma and weighted
  first-level Fourier bound), Section 5.1 (coset sparsity sum, main technical lemma, Algorithm 1
  `NAPDT`, iteration bound, **Theorem 1.3**, and **Theorem 1.4**), and Section 5.2 (CHLT first-level
  bound, weighted basis corollary, Lemma 5.4, **Theorem 1.6**, and Corollary 5.7).
- `Papers/arxiv_2012_02335/Constructions.lean`,
  `Papers/arxiv_2012_02335/StandardConstructions.lean`, and
  `Papers/arxiv_2012_02335/ModifiedConstructions.lean` — Section 6.1–6.2 definitions and exact
  Fourier analyses of `AD_{t, t'}`, `AB_{t', ℓ}`, `AAB_{t, t', ℓ}`, `AD_{t, t', a}`, `mAND_{t', p}`,
  and `mAD_{t, t', p}`, the Composition Lemma, and the full four-row summary table (including the
  exact max-supp-entropy `k'(mAD_{t, t', p}) = 2^p t t' / 4`).
- `Papers/arxiv_2012_02335/Tightness.lean` and
  `Papers/arxiv_2012_02335/DominatingChang.lean` — Section 6.3 parameter-setting claims and matching
  tightness upper bounds (**Theorem 1.5** and **Theorem 1.7**), and Section 7 uniform dominance over
  Chang's lemma across all thresholds for `AD_{t, t}` (Claim 7.1).

### Shared `PaperLib` Modules (`namespace PaperLib.BooleanFunction`)

- `PaperLib/Combinatorics/BooleanFunction/ParitySpace.lean` and
  `PaperLib/Combinatorics/BooleanFunction/FourierMeasures.lean` — `𝔽₂` parity-vector geometry,
  Fourier support/sparsity/spectral norm/rank/large spectrum/`𝔽₂`-degree, uncertainty principle,
  Fourier basis change, Fourier granularity (Gopalan et al. 2011), Bernasconi–Codenotti
  degree-sparsity bound, and bent functions (including inner-product bent functions).
- `PaperLib/Combinatorics/BooleanFunction/ChangLemma.lean` — Chang's lemma via level-`1` Fourier
  concentration (`Cslib.BitString.levelWeight_one_indicator_le`) and quantitative equivalence
  between its dimension-bound and weight-bound formulations.
- `PaperLib/Combinatorics/BooleanFunction/ConstantSubspace.lean` and
  `PaperLib/Combinatorics/BooleanFunction/RankSparsity.lean` — Tsang–Wong–Xie–Zhang (2013)
  constant-parity-subspace lemma (`|Γ| ≤ ‖f̂‖₁`), parity-fiber coset sparsity decomposition,
  weighted Sanyal rank bound (`r(f) ≤ 12 √(δ(f) k(f)) log₂ k(f)`), and Sanyal's rank-sparsity bound
  (`r(f) ≤ 12 √(k(f)) log₂ k(f)`).
- `PaperLib/Combinatorics/BooleanFunction/FirstLevelDegree.lean` — Chattopadhyay–Hatami–Lovett–Tal
  (2019) level-`1` Fourier bound (`∑_i |f̂({i})| ≤ 4 deg_{𝔽₂}(f)`) via Smolensky low-degree phase
  agreement (`Cslib.BitString.card_le_of_forall_exists_agree`) and its weighted refinement
  (`∑_i |f̂({i})| ≤ 32 δ(f) deg_{𝔽₂}(f)`).

## Correspondence Table (`main.tex` to `Papers.arxiv_2012_02335`)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2012_02335.*`) |
| --- | --- |
| Lemma 1.1 `lem:chang` (L234), Lemma 9.2 `lem:chang restate` (L2819) | `chang_lemma` (`ChangLemmaWeightForm`) |
| Equations (1)–(3) (L275, L283, L292) | `chang_bound_threshold_k`, `chang_bound_threshold_k'`, `chang_bound_threshold_k''` |
| **Theorem 1.3** `thm:delta lower bound in terms of rk only` (L307) | `thm_delta_lower_bound_rk` |
| **Theorem 1.4** `thm:delta lower bound in terms of rk and also k'` (L328) | `thm_delta_lower_bound_rk_k'` |
| **Theorem 1.5** `thm:delta upper bound in terms of rk and also k'` (L346) | `thm_delta_upper_bound_rk_k'` |
| **Theorem 1.6** `thm:delta lower bound in terms of rk and also k''` (L458) | `thm_delta_lower_bound_rk_k''` |
| **Theorem 1.7** `thm:delta upper bound in terms of rk and also k''` (L471) | `thm_delta_upper_bound_rk_k''`, `thm_delta_upper_bound_rk_k''_full_range` |
| Lemma 2.1 `lem:TWXZ13` (L625) | `twxz_constant_affine_subspace` |
| Lemma 2.2 `lem:CHLT_improvement` (L688) | `chlt_level_one_improvement` |
| Def. `defi:weight` (L794), Obs. `obs:weight, empty Fourier` (L802) | `weight`, `fourierCoeff_empty_eq_one_sub_two_weight` |
| Def. `defi: Fouriersupport` (L809), Def. `defi:sparsity` (L821) | `realFourierSupport`, `supp`, `realFourierSparsity`, `sparsity` |
| Thm. 4.6 `thm:Parseval` (L831), Lemma 4.7 `lem:uncertainity principle` (L840) | `parseval`, `uncertainty_principle_lemma` |
| Lemma 4.8 `lem:granularity` (L847), Lemma 4.9 `lem:ftwodeg and Fourier sparsity` (L852) | `granularity_lemma`, `f2Degree_le_log_sparsity` |
| Claim 4.10 `thm:ftwo_deg_does_not_change` (L860), Cor. 4.11 `cor:chlt-implication` (L885) | `f2Degree_invariant_of_fourier_basis_change`, `sum_abs_fourierCoeff_basis_le_four_log_sparsity` |
| Defs. Restriction & Affine Restriction (L893, L897) | `restrictToSet`, `parityAffineSubspace`, `affineRestrict` |
| Fact `fact:Fourier AND` (L911) | `boolAnd`, `fourierCoeff_boolAnd` |
| Def. `defi:bent` (L922), Obs. `obs: bentfcoeffs` (L927) | `IsBentFunction`, `abs_fourierCoeff_bent` |
| Def. `defi:ind` (L932), Obs. `obs:indexpansion` (L945) | `pointIndicator`, `fourierCoeff_pointIndicator` |
| Def. `defi:Addressing` (L952), Obs. `obs:sum_b char = 0 ` (L961), Obs. `obs:addexpansion` (L967) | `addressing`, `sum_prod_signVal_eq_zero`, `addressing_eq_sum_indicator`, `fourierCoeff_addressing` |
| Def. `defi:composedaddressing` (L976) | `composedAddressing`, `uniformComposedAddressing` |
| Def. `defi:rank` (L988), Thm. 4.24 `thm:Sanyal-original` (L998), Obs. `obs: napdt_implies_rank_ub` (L1007) | `rank`, `sanyal_rank_upper_bound`, `rank_le_card_of_affineRestrict_const` |
| Def. `defi:max entropy, max rank entropy` (L1014) | `maxSuppEntropy`, `largeSpectrum_eq_supp_iff`, `maxRankEntropy`, `maxRankEntropy_spec` |
| Lemma 4.27 `lem:relationships between rk and k'` (L1030) | `parameter_relationships` |
| Claim 4.28 `claim:delta at least k/k'^2` (L1086), Claim 4.29 `claim:lone_le_sqrt_kdelta` (L1106) | `weight_ge_sparsity_div_eight_maxSuppEntropy_sq`, `spectralNorm_le_three_sqrt_sparsity_mul_weight` |
| Obs. `obs:properties of AND, Bent and Addressing` (L1133) | `properties_of_boolAnd`, `properties_of_bent`, `properties_of_addressing` |
| Alg. `alg:NAPDT` (L1187), Obs. `obs:coset_sparsity_sum` (L1227) | `NapdtState`, `napdtMinFiber`, `napdtOutput`, `napdtOutput_spec`, `coset_sparsity_sum` |
| Lemma 5.2 `lem:main_lemma` (L1247), Lemma 5.3 `lem:q_i bound` (L1334) | `main_technical_lemma`, `napdt_iteration_q_bound` |
| Lemma 5.4 `lem:delta lower bound in terms of rk and also k''` (L1427) | `lemma_delta_lower_bound_rk_k''` |
| Thm. 5.5 `thm:CHLT` (L1439), Cor. 5.6 `cor:improved chlt-implication` (L1477) | `chlt_level_one_bound`, `improved_chlt_basis_bound` |
| Cor. 5.7 `cor:all delta lower bound in terms of rk and also k''` (L1513) | `cor_all_delta_lower_bound_rk_k''` |
| Defs. `defi:ADtt'`, `defi:ADtt'a`, `defi:AB`, `defi:AAB`, `defi:mAND`, `defi:mAD` (L1539–L1611) | `adAnd`, `adHugeAnd`, `andOfBent`, `adAndOfBent`, `modifiedAnd`, `modifiedAd` |
| Claim 6.7 `claim:fnproperties` (L1622) | `constructed_functions_summary` |
| Lemma `lem:properties of composition of addressing and g` (L1657) | `composition_lemma`, `fourierCoeff_uniformComposedAddressing` |
| Claims `claim:properties of ADtt'`, `AND of Bent`, `AAB`, `ADtt'a`, `mAND Fourier expansion`, `mAD` (L1682–L2201) | `properties_of_adAnd`, `properties_of_andOfBent`, `properties_of_adAndOfBent`, `properties_of_adHugeAnd`, `fourierCoeff_modifiedAnd`, `properties_of_modifiedAd` |
| Claims 6.11–6.14 `setting parameters` (L2347, L2362, L2374, L2388) | `setting_params_tight_line_k'`, `setting_params_tight_curve_k'`, `setting_params_tight_curve_k''`, `setting_params_tight_line_k''` |
| Claim 7.1 `claim: beating changs lemma for all thresholds for ADtt'` (L2673) | `beating_chang_all_thresholds` |
| Lemma 9.1 `lem:chang original` (L2811), Claim 9.3 `clm:monotone` (L2827), Equivalence (L2839) | `chang_lemma_common`, `monotoneOn_eta_mul_logb_inv`, `chang_lemma_common_iff_weight` |

## Formalization Notes

Five minor compiled-source discrepancies in `arXiv:2012.02335v2` (`main.tex`) were identified and
repaired with exact statements and (where applicable) public counterexample witnesses verified under
standard Lean axioms; none affects the asymptotic conclusions of the paper:

1. **Non-constant-fiber hypothesis in Lemma 5.2** (Lemma `lem:main_lemma`, `main.tex:1247`,
   `arXiv:2012.02335v2`): `Papers.arxiv_2012_02335.main_technical_lemma` includes an explicit
   hypothesis `hnonconst` requiring that at least one parity fiber of `Γ` is non-constant. This
   condition is always satisfied inside Algorithm 1's `while` loop prior to termination, whereas
   without it (for example, when `Γ` consists of all singletons) every fiber is constant.
2. **Leading constant in Lemma 5.3** (Lemma `lem:q_i bound`, `main.tex:1334, 1373`,
   `arXiv:2012.02335v2`): `Papers.arxiv_2012_02335.napdt_iteration_q_bound` repairs the leading
   constant from `6` to `12` in `q_i ≤ 12 √(k(f) δ(f)) / ℓ_{i-1} · (ℓ_{i-1} - ℓ_i)`. At
   `main.tex:1373`, substituting `δ(f_min) / k(f_min) ≤ 4 k(f) δ(f) / ℓ_{i-1}^2` into
   `6 √(δ(f_min) / k(f_min))` omitted the factor `√4 = 2`. The asymptotic `O(√(k(f) δ(f)) log k(f))`
   bound of Theorem 1.3 is unaffected.
3. **Sparsity of `AB_{t', ℓ}` and `AAB_{t, t', ℓ}`** (Claim `claim:properties of AND of Bent`,
   `main.tex:1707`, and Claim 6.8 `claim:properties of AAB`, `main.tex:1721`, `arXiv:2012.02335v2`):
   the statement at `main.tex:1707` writes `k(AB_{t', ℓ}) = 1 + t'/2 + ℓ t'/2`, whereas the proof's
   own support partition and count (`main.tex:1916–1933`) give the exact sparsity
   `k(AB_{t', ℓ}) = 1 + (t'/2 - 1) + ℓ t'/2 = t'/2 + ℓ t'/2 = (ℓ + 1) t' / 2` (witnessed at
   `t' = 4, ℓ = 4` with `k(AB_{4, 4}) = 10 ≠ 11` in
   `Papers.arxiv_2012_02335.andOfBent_sparsity_ne_literal`). Substituting this into the
   Composition Lemma yields `k(AAB_{t, t', ℓ}) = 1 + t^2 ((ℓ + 1) t' / 2 - 1)` rather than
   `1 + t^2 (ℓ + 1) t' / 2` (witnessed at `t = 2, t' = 4, ℓ = 4` with `k(AAB_{2, 4, 4}) = 37 ≠ 41`
   in `Papers.arxiv_2012_02335.adAndOfBent_sparsity_ne_literal`). The exact formulas are proved in
   `Papers.arxiv_2012_02335.properties_of_andOfBent` and
   `Papers.arxiv_2012_02335.properties_of_adAndOfBent`, and `k(AAB_{t, t', ℓ}) = Θ(t^2 t' ℓ)` in
   Claims 6.7 and 6.12 and Theorem 1.5 is unchanged.
4. **Sign factors in the Fourier expansion of `mAND_{t', p}`** (Claim 6.10
   `claim:mAND Fourier expansion`, `main.tex:2196–2198`, `arXiv:2012.02335v2`): matching Fact
   `fact:Fourier AND` (`main.tex:918`, `2 (-1)^{|S| + 1} / 2^n`), the three non-empty nonzero cases
   carry an extra factor of `-1`, giving `2 (-1)^{|S| + 1} / t'` (`T = ∅, 1 ∉ S, S ≠ ∅`),
   `2 (-1)^{|S| + 1} (1 - 2 / 2^p) / t'` (`T = ∅, 1 ∈ S`), and `4 (-1)^{|S| + |T|} / (2^p t')`
   (`T ≠ ∅, 1 ∈ S`) (witnessed at `t' = 4, p = 2, S = {2}, T = ∅` with coefficient `+1/2 ≠ -1/2` in
   `Papers.arxiv_2012_02335.modifiedAnd_fourierCoeff_sign_counterexample`, and proved in
   `Papers.arxiv_2012_02335.fourierCoeff_modifiedAnd`). All coefficient magnitudes and Claim 6.9
   `claim:properties of mAD` are unaffected.
5. **Lower endpoint `κ'' ≥ 2 ρ` for `log₂(κ'' / ρ)` in Theorem 1.7** (Theorem
   `thm:delta upper bound in terms of rk and also k''`, `main.tex:473`, `arXiv:2012.02335v2`): the
   statement writes `ρ ≤ κ'' ≤ κ` with weight `Θ(max {(1/κ)(ρ/log₂ κ)^2, ρ / (κ'' log₂(κ''/ρ))})`,
   while the proof (`main.tex:479, 2376`) restricts to `e ρ ≤ κ'' ≤ κ`; for `κ'' = ρ + 1`, the term
   `ρ / (κ'' log₂(κ''/ρ))` diverges as `ρ → ∞`, exceeding `δ(f) ≤ 1` for every Boolean function
   (witnessed in `Papers.arxiv_2012_02335.not_thm_delta_upper_bound_rk_k''_at_rho_succ`). Both the
   exact literal formula for `2 ρ ≤ κ'' ≤ κ`
   (`Papers.arxiv_2012_02335.thm_delta_upper_bound_rk_k''`) and the full `ρ ≤ κ'' ≤ κ` extension
   with `log₂(2 κ'' / ρ)` (`Papers.arxiv_2012_02335.thm_delta_upper_bound_rk_k''_full_range`) are
   proved.
