# Wedge-Lifted Codes (`arXiv:2011.12435v1`)

Lean 4 formalization of *Wedge-Lifted Codes* by Jabari Hastings, Amy Kanne, Ray Li, and Mary Wootters (`arXiv:2011.12435v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Off-by-One Redundancy Bound in Corollary 3.12

- **Compiled source location (`arXiv:2011.12435v1`)**:
  - `cosets.tex`, lines 62–73 (`Corollary 3.12`, ).
- **Note**:
  Corollary 3.12 states that for any subgroup $H \le \mathbb{F}_q^\times$ (with $q = 2^\ell$), coset collection $\mathcal{H} = \{gH : g \in \mathbb{F}_q^\times\}$, and $t = (q - 1)/|H|$, the $(\mathcal{H}, q)$ wedge-lifted code $\mathcal{C} \subseteq \mathbb{F}_q^{q^2}$ of length $N = q^2$ has redundancy at most $t\sqrt{N}$. In the proof (`cosets.tex`, line 70), the number of multiples of $|H|$ in $\{0, 1, \dots, q - 1\}$ is counted as $(q - 1)/|H| = t$. Because both endpoints $0$ and $q - 1$ are divisible by $|H|$ (as $|H|$ divides $|\mathbb{F}_q^\times| = q - 1$), there are $(q - 1)/|H| + 1 = t + 1$ such multiples ($0, |H|, 2|H|, \dots, q - 1$). Each multiple contributes $q = \sqrt{N}$ pairs $(a, b)$, yielding at most $(t + 1)\sqrt{N}$ bad monomials and redundancy at most $(t + 1)\sqrt{N}$ rather than $t\sqrt{N}$.
- **Lean counterexample**:
  `Papers.arxiv_2011_12435.counterexample_cor_fvy_zero_q_four` in `Papers/arxiv_2011_12435/CosetTradeoff.lean` instantiates Corollary 3.12 on $F = \mathbb{F}_4$ (`GaloisField 2 2`, $q = 4$, $N = 16$, $\sqrt{N} = 4$) and the full multiplicative subgroup $H = \mathbb{F}_4^\times$ ($|H| = 3$, $\mathcal{H} = \{\mathbb{F}_4^\times\}$, $t = (4 - 1)/3 = 1$). There are $7$ $(\mathcal{H}, 4)$-bad monomials ($X^3, X^3 Y, X^3 Y^2, Y^3, X Y^3, X^2 Y^3, X^3 Y^3$), and the linear relation $X^3 + Y^3$ is the sole bad-monomial combination vanishing on all wedges, so $\dim_{\mathbb{F}_4} \mathcal{C} = 10$ and `codeRedundancy C = 6 > 4 = t * Fintype.card F`.
- **Sharp amended statement & downstream recovery**:
  `Papers.arxiv_2011_12435.coset_wedgeLiftedCode_drgp_and_codeRedundancy_le` proves that for every finite field $F$ of characteristic $2$, subgroup $H \le F^\times$, and $t = (|F| - 1)/|H|$, the $(\mathcal{H}, |F|)$ wedge-lifted code has the $t$-DRGP and `codeRedundancy C ≤ (t + 1) * Fintype.card F` (which is $(t + 1)\sqrt{N}$). Although the paper's proofs of Corollary 3.13 (, `cosets.tex` lines 74–86) and Theorem 4.2 (, `trace.tex` lines 36–42) invoke Corollary 3.12 directly, both downstream statements hold **literally as stated** with redundancy at most $t\sqrt{N}$ (`exists_wedgeLiftedCode_fvy_tradeoff` and `exists_binary_wedgeTraceCode_fvy`): for the dyadic factor orders $h = \prod_{i: a_i = 1} (2^{2^i n} + 1)$ of binary weight at most $2^b$, once $n$ is large enough that $2^{2^{2^b} - 1} \le t$, the overlaps between the fixed-difference bad-pair slices $F(2^j h)$ ($0 \le j < 2^{2^b}$) and $F(0)$ sum to at least $q = \sqrt{N}$ (`card_cosetBadPairFinset_dyadic_le`), offsetting the extra boundary slice.

## Source & Attribution

- **Title**: *Wedge-Lifted Codes*
- **Author(s)**: Jabari Hastings, Amy Kanne, Ray Li, Mary Wootters
- **Copyright**: Copyright © 2020 Jabari Hastings, Amy Kanne, Ray Li, Mary Wootters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.12435 (`arXiv:2011.12435v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every definition, observation, lemma, proposition, theorem, and corollary in the compiled source of `arXiv:2011.12435v1` (`intro.tex`, `prelim.tex`, `resultintro.tex`, `wedge.tex`, `cosets.tex`, `instantiations.tex`, and `trace.tex`) is formalized inside `namespace Papers.arxiv_2011_12435` under standard Lean axioms:

- **Main Theorem (`Theorem 1.2` / , )**: Formalized in `exists_binary_wedgeTraceCode_main_le` (for the direct coordinatewise trace code $\mathrm{tr}_2(\mathcal{C})$) and `exists_binary_wedgeTraceCode_main` (for an explicit binary linear subcode achieving exact redundancy). For every positive integer $d \ge 1$ and arbitrarily large $N = t^{2d}$ ($t = 2^{\ell'} = N^{1/(2d)}$), there exist binary linear codes of length $N$ having the $(t - 1)$-disjoint repair group property ($t$-DRGP) and redundancy $K^\perp = t^{\log_2(2 - 2^{-d})}\sqrt{N}$.
- **Subfield-Index $q$-ary Construction (`Theorem 3.18` / )**: Formalized in `qary_wedgeLiftedCode_properties` and `exists_qary_wedgeLiftedCode_subfieldIndex`, establishing block length $q^2$, alphabet size $q = 2^{\ell' d}$, redundancy at most $(2^{d + 1} - 1)^{\ell'}$, and the $(2^{\ell'} - 1)$-DRGP.
- **Corollary 3.12 Repair & Literal Dense $\alpha \in (0, 1/2)$ Trade-off**: Corollary 3.12 has an off-by-one boundary count ($t + 1$ multiples of $|H|$ in $\{0, \dots, q - 1\}$ rather than $t$); see `## Formalization Notes` for a concrete $q = 4$ counterexample (`counterexample_cor_fvy_zero_q_four`) and the sharp general amended bound $(t + 1)\sqrt{N}$ (`coset_wedgeLiftedCode_drgp_and_codeRedundancy_le`). By accounting for overlaps between the fixed-difference slices $F(2^j |H|)$ and $F(0)$ (`card_cosetBadPairFinset_dyadic_le`), both **Corollary 3.13** (, `exists_wedgeLiftedCode_fvy_tradeoff`) and **Theorem 4.2** (, `exists_binary_wedgeTraceCode_fvy`) hold literally as stated with redundancy at most $t\sqrt{N}$.

## Module Map

| Source Section | Source File | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §1 Introduction (Def. 1.1, Thm. 1.2) | `intro.tex` | `Preliminaries.lean`, `InstantiationsAndTrace.lean` | `codeLength`, `codeDimension`, `codeRedundancy`, `HasDisjointRepairGroupProperty`, `exists_binary_wedgeTraceCode_main` |
| §2.1 Bitwise operations, $2$-shadow, Lucas, line restriction | `prelim.tex` | `Preliminaries.lean` | `InTwoShadow`, `lucas_theorem_modEq`, `choose_mod_two_eq_one_iff_inTwoShadow`, `evalBivar`, `polyLineRestriction` |
| §2.2 Trace codes & Delsarte's bounds (Def. 2.5, Thm. 2.6) | `prelim.tex` | `Preliminaries.lean` | `fieldTrace`, `wordTrace`, `traceCode`, `delsarte_traceCode_dimension_bounds`, `codeRedundancy_traceCode_le` |
| §3.1 Wedges, wedge-lifted codes, rate & DRGP (Defs. 3.1–3.5, Obs. 3.6, Prop. 3.7) | `resultintro.tex`, `wedge.tex` | `WedgeLiftedCode.lean` | `wedgeLine`, `wedgePoints`, `wedgeRestriction`, `wedgeLiftedCode`, `IsWedgeGoodMonomial`, `IsWedgeBadMonomial`, `codeRedundancy_wedgeLiftedCode_le_card_badMonomialSet`, `hasDisjointRepairGroupProperty_wedgeLiftedCode` |
| §3.2 Coset characterization & dense trade-off (Fact 3.8, Lem. 3.9, Lem. 3.10, Cors. 3.11–3.13) | `cosets.tex` | `WedgeLiftedCode.lean`, `MonomialCount.lean`, `CosetTradeoff.lean` | `unitCosets`, `sum_subgroup_pow_eq`, `isWedgeBadMonomial_unitCosets_iff`, `card_cosetBadPairFinset_dyadic_le`, `coset_wedgeLiftedCode_drgp_and_codeRedundancy_le`, `counterexample_cor_fvy_zero_q_four`, `exists_wedgeLiftedCode_fvy_tradeoff` |
| §3.3 Instantiations & exact count (Obs. 3.14–3.15, Lem. 3.16, Cor. 3.17, Thm. 3.18) | `instantiations.tex` | `MonomialCount.lean`, `InstantiationsAndTrace.lean` | `testBit_sub_of_inTwoShadow`, `dvd_div_two_pow_sub_one_iff_periodic_bits`, `isWedgeBadMonomial_subfieldIndex_iff`, `card_badMonomialSet_subfieldIndex_eq`, `qary_wedgeLiftedCode_properties`, `exists_qary_wedgeLiftedCode_subfieldIndex` |
| §4 Trace of wedge-lifted codes (Lem. 4.1, Thm. 1.2, Thm. 4.2) | `trace.tex` | `InstantiationsAndTrace.lean` | `traceCode_wedgeLiftedCode_properties`, `exists_binary_wedgeTraceCode_main_le`, `exists_binary_wedgeTraceCode_main`, `exists_binary_wedgeTraceCode_fvy` |
