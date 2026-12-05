# Near-Sunflowers and Focal Families (`arXiv:2010.05992v1`)

Formalization in Lean 4 (`v4.36.0`, `module` system) of Noga Alon and Ron Holzman,
*Near-sunflowers and focal families* (`arXiv:2010.05992v1`, `near1.tex`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Near-sunflowers and focal families*
- **Author(s)**: Noga Alon, Ron Holzman
- **Copyright**: Copyright © 2020 Noga Alon, Ron Holzman (preprint `arXiv:2010.05992v1`, submitted 2020-10-12; published in *Israel Journal of Mathematics*, 2023; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.05992 (`arXiv:2010.05992v1`); DOI: https://doi.org/10.1007/s11856-023-2500-1 (*Israel Journal of Mathematics*, 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, theorems, corollaries, and open-problem
statements in `near1.tex` (Sections 1–6), verified under standard
Lean axioms:

- **Definitions & Symmetries**: Sunflowers (Section 1), near-sunflowers (Definition 1.1), focal
  families (Definition 1.2), $q$-ary focal families (Section 3), one-sided $b$-focal families
  (Definition 5.1), complement and symbol-flip dualities, and extremal size functions
  $g^{\mathrm{ns}}_r(n)$, $g^{\mathrm{ff}}_r(n)$, $g^{q\textrm{-}\mathrm{ff}}_r(n)$,
  $g^{b\textrm{-}\mathrm{ff}}_r(n)$, and $g^{b\textrm{-}\mathrm{ff}}_r(n,k)$.
- **Main Binary & $q$-ary Extremal Bounds**: Partition upper bounds and probabilistic
  alteration lower bounds for binary near-sunflowers and binary and $q$-ary focal families
  (Theorem 1.3 and Theorem 3.1), the explicit $r = 4$ constants $(8/5)^{1/3}$ and
  $2^{1/3}$ (Section 1), and the constructive Reed–Solomon code lower bound over $\mathbb{F}_q$
  for prime powers $q \ge n$ (Proposition 3.2).
- **Binary Linear Codes (`r = 4`)**: Complete proof of the First McEliece–Rodemich–Rumsey–Welch
  (MRRW) upper bound in `PaperLib.InformationTheory.Coding.LinearProgramming` (via Delsarte's
  linear programming bound and the Navon–Samorodnitsky Walsh–Fourier spectral covering bound),
  together with the existence of three pairs of sets with pairwise disjoint symmetric differences
  in families of size at least $2^{0.44n}$ (Theorem 4.1) and the resulting existence of a
  $4$-element focal family in binary linear codes of dimension at least $0.44n$
  (Corollary 4.2).
- **One-Sided Focal Families**: Double-counting upper bound for $k$-uniform $b$-focal-free
  families (Theorem 5.2), binomial summation bound and exact exponential asymptotic
  base $1 + \frac{r-2}{(r-1)^{(r-1)/(r-2)}}$ (Corollary 5.3), and the $r = 3$
  ($5/4$) and $r = 4$ ($< 2^{0.47}$) specializations.
- **Uniform Families & Pairwise Intersecting Symmetric Differences**: Formal statement of the
  open $k$-uniform near-sunflower conjecture (Conjecture 6.1, `NearSunflowerConjecture`) as a
  universe-polymorphic `Prop` predicate alongside unconditional base cases ($r \le 3$, $k = 0$,
  $k = 1$) and the Erdős–Rado reduction, plus the $2.148^k$ upper bound for $k$-uniform families
  in which every ordered quadruple of distinct sets has intersecting symmetric differences
  $A \triangle B$ and $C \triangle D$ (Theorem 6.2).

## Module Map

- `PaperLib/InformationTheory/Coding/LinearProgramming.lean`: General $q$-ary Delsarte linear
  programming bound (`CodingTheory.delsarte_lp_bound`), Navon–Samorodnitsky hypercube
  Walsh–Fourier spectral covering bound (`CodingTheory.hypercube_spectral_code_bound`), weighted
  AM–GM binary entropy tangent inequality (`Real.rpow_two_qaryEntropyBase_le`), and First MRRW
  bound (`CodingTheory.mrrw_first_bound`, `Finset.mrrw_first_bound_symmDiff`).
- `Papers/arxiv_2010_05992/Defs.lean`: Core predicates (`IsSunflower`, `IsNearSunflower`,
  `IsBinaryNearSunflower`, `IsFocalWithFocus`, `IsFocalFamily`, `IsOneSidedFocalWithFocus`,
  `IsOneSidedFocalFamily`, `IsSetOneFocalFamily`), set-vector indicator equivalence
  `equivZMod2Fun`, extremal functions (`maxNearSunflowerFreeCard`, `maxFocalFreeCard`,
  `maxQaryFocalFreeCard`, `maxOneSidedFocalFreeCard`, `maxUniformOneSidedFocalFreeCard`),
  complement/flip dualities, and `Fin 4` benchmarks.
- `Papers/arxiv_2010_05992/MainBounds.lean`: Partition upper bounds, probabilistic alteration
  lower bounds, `thm_main` (Theorem 1.3), `thm_main_r_four`, `thm_q` (Theorem 3.1), and
  Reed–Solomon construction `le_maxQaryFocalFreeCard_of_isPrimePow` (Proposition 3.2).
- `Papers/arxiv_2010_05992/LinearCodeBound.lean`: Rate estimates `mrrwFirstRate_213_lt` and
  `mrrwFirstRate_287_lt`, `exists_three_pairs_pairwise_disjoint_symmDiff` (Theorem 4.1),
  and `exists_focal_four_of_linearCode` (Corollary 4.2).
- `Papers/arxiv_2010_05992/OneSided.lean`: Uniform one-sided upper bounds
  `maxUniformOneSidedFocalFreeCard_one_le` and `maxUniformOneSidedFocalFreeCard_zero_le`
  (Theorem 5.2), summation and asymptotic bounds `maxOneSidedFocalFreeCard_le_sum`,
  `oneSidedUpperSum_eventually_between`, `tendsto_oneSidedUpperSum_rpow`, and
  `maxOneSidedFocalFreeCard_eventually_le` (Corollary 5.3), plus $r = 3, 4$ specializations.
- `Papers/arxiv_2010_05992/UniformSymmetricDiff.lean`: Open conjecture `NearSunflowerConjecture`
  (Conjecture 6.1), Erdős–Rado and small-parameter bounds, entropy ratio bound
  `rpow_qaryEntropyBase_div_lt`, and `card_le_rpow_of_sized_pairwise_inter_symmDiff`
  (Theorem 6.2).

## Formalization Notes

- **Proposition 3.2** (`le_maxQaryFocalFreeCard_of_isPrimePow`): The formal statement explicitly
  includes Section 3's standing assumption $r \ge 3$ (stated in Theorem 1.3 and Theorem 3.1 and
  implicit in the exponent $\lceil (r - 2)n / (r - 1) \rceil$).
