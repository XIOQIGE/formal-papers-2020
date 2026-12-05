# Formalization of *Hyperoperations in Exponential Fields* (`arXiv:2012.04093`)

Complete Lean 4 formalization of Juan Diego Jaramillo's preprint *"Hyperoperations in Exponential
Fields"* (`arXiv:2012.04093`, submitted 2020-12-07), staged under `arXiv:2012.04093`.
All declarations live inside `namespace Papers.arxiv_2012_04093` and export through the umbrella
module `Papers/arxiv_2012_04093.lean`.

## Source & Attribution

- **Title**: *Hyperoperations in exponential fields*
- **Author(s)**: Juan Diego Jaramillo
- **Copyright**: Copyright © 2020 Juan Diego Jaramillo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.04093 (`arXiv:2012.04093`); arXiv math.AC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Compiled source coverage**: All definitions, notations, remarks, lemmas, propositions,
  theorems, corollaries, worked examples, and diagram structures across the compiled TeX tree
  (`ms.tex` and `\input`ted files `0-intro.tex` through `9-embedding.tex`, together with Figures
  `fig1a.pdf`, `fig1b.pdf`, and `fig2.pdf`; uncompiled comments and `bib.tex` bibliography entries
  are outside theorem scope) are formalized with full proofs and zero `sorry`s.
- **Source discrepancies & repairs**: Four literal statement discrepancies in `arXiv:2012.04093`
  are resolved with compiling counterexamples to the literal claims and full proofs of the
  repaired statements (see [Formalization Notes](#formalization-notes)).

## Canonical Library Reuse

The formalization builds directly on canonical `Mathlib` and `PaperLib` types and theorems:
- `Order.natLevelSet`, `Order.NatLevel`, `Order.commHyperop`, `Order.natLevelEquiv`, and
  `Order.natLevelRingEquiv` (`PaperLib.Algebra.Order.NatLevel.Basic`) for the descending
  exponential level filtration, commutative hyperoperations $F_n$, and ordered commutative
  semiring structures on $\stackrel{n}{\mathbb{N}}$
- `hyperoperation` (`Mathlib.Data.Nat.Hyperoperation`) for regular hyperoperations $H_n$
- `Nat.log` (`Mathlib.Data.Nat.Log`) for the discrete inverse logarithm $L$
- `Nat.digits`, `Nat.ofDigits`, and `Nat.ofDigits_digits` (`Mathlib.Data.Nat.Digits`) for base-$w_0$
  expansions
- `AddCon` (`Mathlib.GroupTheory.Congruence.Basic`) and `Algebra.GrothendieckAddGroup`
  (`Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup`) for the Grothendieck integer rings
- `IsFractionRing` and `FractionRing` (`Mathlib.RingTheory.Localization.FractionRing`) for quotient
  fields
- `CauSeq.Completion.Cauchy` (`Mathlib.Algebra.Order.CauSeq.Completion`), `ℝ`, and
  `Real.ringEquivCauchy` (`Mathlib.Basic.Real.Basic`) for Cauchy completions
- `CategoryTheory.Groupoid` (`Mathlib.CategoryTheory.Groupoid`) for level-shifting groupoid
  equivalences
- `Real.exp`, `Real.log`, `Real.sinh`, `Real.cosh`, `NNReal`, `ENat` (`ℕ∞`), `EReal`, `PNat` (`ℕ+`),
  `Ideal`, `MaxTropical (WithBot ℝ)`, and `MinTropical (WithTop ℝᵒᵈ)`
  (`Mathlib.Algebra.Tropical.Basic`) for real embeddings, Euler's infinite power tower convergence,
  probability/log semirings, the max-tropical limit, extended constructions, and the asymptotic
  tower semiring

## Module Map

| Module | Source Sections | Principal Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2012_04093.lean`](Papers/arxiv_2012_04093/) | Umbrella export | Re-exports all 9 modules below |
| [`Defs.lean`](Papers/arxiv_2012_04093/Defs.lean) | `1-semirings.tex` L1–234 | `H`, `E`, `L`, `natLevelSet`, `natLevelSet_succ_ssubset`, `NatLevel`, `F`, `prop_mrule`, `natLevelRingEquiv` |
| [`SemiringsAndAdjoint.lean`](Papers/arxiv_2012_04093/SemiringsAndAdjoint.lean) | `1-semirings.tex` L23–173, L274–468; Figs. 1a–1b | `hSemiring`, `F_closure`–`F_mul_assoc`, `natLevelStepRingEquiv`, `natLevelAddSubmonoid`, `ltLevel`, `prop_mono`, `prop_monday`, `eq_tetration`, `tetrationInt`, `adConj`, `IsExponentialSeq`, `IsExponentialOn` |
| [`NewSequences.lean`](Papers/arxiv_2012_04093/NewSequences.lean) | `2-new-seq.tex` L1–157 | `levelSucc`, `levelPred`, `levelHyperop`, `levelHyperopCommSemiring`, `th_oxford`, `coro_cromwell`, `lem_cornell`, `prop_janeiro`, `prop_3to2`, `prop_manchester` |
| [`PeanoTree.lean`](Papers/arxiv_2012_04093/PeanoTree.lean) | `2-new-seq.tex` L158–309; Fig. 2 | `peanoIndexAdd`, `treeEval`, `treeSet`, `TreeLevel`, `treeS`, `treeHyp`, `treeExp`, `treeLog`, `treeHyperopCommSemiring`, `treeExpComposeRingEquiv`, `treeLevelBaseRingEquiv`, `prop_canada`, `prop_august`, `prop_august_unrepaired_counterexample`, `prop_tree_shift`, `prop_tree_shift_peanoIndexAdd`, `prop_tree_shift_unrepaired_counterexample`, `fig2_branching_witness` |
| [`PowerSeriesRepresentation.lean`](Papers/arxiv_2012_04093/PowerSeriesRepresentation.lean) | `3-rep-numb.tex` L1–92 | `seriesPartial`, `levelSeriesEval`, `natLevel_powerSeries_existsUnique`, `HereditaryTree`, `toHereditaryTree`, `existsUnique_level_hereditaryTree`, `hereditary266Base3`, `hereditary266Base2` |
| [`Integers.lean`](Papers/arxiv_2012_04093/Integers.lean) | `4-fields.tex`, `5-fields.tex`, `6-fields.tex` | `ZSquare`, `mkZ`, `invT`, `stepESquare`, `stepLSquare`, `prop_piscis`, `prop_aries`, `natSubsemiringSquare`, `zClassSet_ne_succ`, `zClassSet_range_inter_empty`, `zSquareAddEquivGrothendieck`, `zSquareRingEquivInt` |
| [`QuotientAndRealFields.lean`](Papers/arxiv_2012_04093/QuotientAndRealFields.lean) | `7-fields.tex`, `8-fields.tex` | `QBox`, `mkQ`, `prop_river`, `prop_boca`, `kalimanTZero`, `kalimanT`, `instFieldQBox`, `prop_odesa`, `stepEBoxRingEquiv`, `instIsFractionRingQBox`, `qBoxRingEquivRat`, `qClassSet_ne_succ`, `qBox_eq_mul_kalimanT`, `qAbs`, `qDist`, `RBox`, `stepERealBox`, `rBoxRingEquivReal`, `qBoxUniformExtend`, `qBoxCauchyExtend` |
| [`RealEmbedding.lean`](Papers/arxiv_2012_04093/RealEmbedding.lean) | `9-embedding.tex` L1–166 | `expOmega`, `logOmega`, `RealLevel`, `RatRLevel`, `IntRLevel`, `NatRLevel`, `not_natRSet_subset_succ`, `not_realRSet_subset_succ`, `realRSet_succ_ssubset`, `natRSet_succ_ssubset`, `intRSet_incomparable`, `ratRSet_incomparable`, `bullet`, `eq_lebron_real`, `isExponentialOn_expOmega_real`, `psi`, `psiSquare`, `psiBox`, `qBoxGroupoidEquiv`, `infPowerTower`, `tendsto_infPowerTowerSeq`, `infPowerTower_rational_witness`, `realNonnegLevelEquivNNReal`, `logSemiringEquivNNReal`, `tendsto_addMinusOne_atTop_maxTropical`, `tendsto_addMinusOne_atTop_minTropical` |
| [`AsymptoticAndExtended.lean`](Papers/arxiv_2012_04093/AsymptoticAndExtended.lean) | `9-embedding.tex` L167–302 | `NatLevelExt`, `ValidExtPair`, `ZSquareExt`, `addExt?`, `curlyTSquareAddEquiv`, `expEReal`, `psiSquareExt`, `eq_baki1`–`eq_baki4`, `eq_enzo`, `bulletEReal_zeroPred_right_real`, `bulletEReal_top_right_real`, `curlyTRealAddEquiv`, `AsympNat`, `AsympPairLevel`, `litFMul`, `erratum4_no_semiring_structure`, `repFMul`, `instCommSemiringAsympPairLevel`, `asympIdeal`, `asympStarSet_not_ideal`, `asympPairLevel_nontrivial_and_proper_ideal` |

## Formalization Notes

1. **Base-choice hypothesis in Proposition `prop:august` (`2-new-seq.tex:268–290`, `arXiv:2012.04093`)**:
   - *Source discrepancy*: The literal statement assumes $w_k = w_{k-1} \:[{\bf n}_k : 4]\: (n_k + 1)$ and concludes $E_{{\bf n}_k}(a) = E_{{\bf n}_{k-1}}(a)$ for $a \in \stackrel{{\bf n}_k}{\mathbb{N}}$. However, $[{\bf n}_k : 4]$ acts on $\stackrel{{\bf n}_k}{\mathbb{N}}$, whereas $w_{k-1} \in \stackrel{{\bf n}_{k-1}}{\mathbb{N}}$ need not lie in $\stackrel{{\bf n}_k}{\mathbb{N}}$, and lines 285–286 of the proof substitute $L_{{\bf n}_{k-1}}^{n_k}(w_k) = w_{k-1}$, which corresponds to the level-$(k-1)$ tetration condition $w_k = w_{k-1} \:[{\bf n}_{k-1} : 4]\: \stackrel{{\bf n}_{k-1}}{n_k + 1} = E_{{\bf n}_{k-1}}^{n_k}(w_{k-1})$.
   - *Counterexample*: `Papers.arxiv_2012_04093.prop_august_unrepaired_counterexample` (`PeanoTree.lean`) shows that for `base [] = 2` (with `∀ p, 2 ≤ base p`) at `q = []`, `n = 1`, the level-`[1]` element `a₀ = 2` satisfies `a₀ [[1] : 4] a₀ = 2` and `a₀ [[1] : 4] (toTreeLevel base [1] 2) = 2`, whereas `4 ≤ (treeBase base [1]).val` and `a₀ [[1] : 3] (toTreeLevel base [1] 2) = 2 ≠ 16 = E_{[]}(4)`; at `n = 3`, `2 ∉ treeSet base [3]`.
   - *Formalized repair*: `treeBase_concat_eq_tetration_iff` and `treeBase_concat_eq_iterate_exp_iff` show the level-$(k-1)$ tetration condition is equivalent to `base (q ++ [n]) = base q`, and `prop_august` proves `E_{\mathbf{n}_k}(a) = E_{\mathbf{n}_{k-1}}(a)` under this sharp condition.

2. **Base-choice hypothesis and level bound in the shifted-index proposition (`2-new-seq.tex:291–308`, `arXiv:2012.04093`)**:
   - *Source discrepancy*: The literal statement writes $w_{k-1} = w_{k-2} \:[{\bf n}_{k-1} : 4]\: (n_{k-1} + 1)$ and concludes $\stackrel{{\bf n}_k}{\mathbb{N}} = \stackrel{{\bf n}_{k-1} + n_k}{\mathbb{N}}$ and $a \:[{\bf n}_k : m]\: b = a \:[{\bf n}_{k-1} + n_k : m]\: b$; the proof invokes `prop:august` for $E_{{\bf n}_{k-1}} = E_{{\bf n}_{k-2}}$, tacitly requiring $k \ge 2$ and the shifted level-$(k-2)$ tetration condition $w_{k-1} = w_{k-2} \:[{\bf n}_{k-2} : 4]\: \stackrel{{\bf n}_{k-2}}{n_{k-1} + 1}$.
   - *Counterexample*: `Papers.arxiv_2012_04093.prop_tree_shift_unrepaired_counterexample` (`PeanoTree.lean`) proves that taking `a₀ = 2` at index `[1]` yields `{2 [[1] : 3] a} ≠ \stackrel{[2]}{\mathbb{N}}$.
   - *Formalized repair*: Assuming depth $k \ge 2$ (`idx = p ++ [n₁, n₂]`) and the level-$(k-2)$ tetration hypothesis, `prop_tree_shift_set`, `prop_tree_shift_hyp`, `prop_tree_shift`, and `prop_tree_shift_peanoIndexAdd` establish both the set equality and hyperoperation equality.

3. **Descending level-set inclusions for $\mathbb{N}_n$ and $\mathbb{R}_n$ (`9-embedding.tex:14–16`, `arXiv:2012.04093`)**:
   - *Source discrepancy*: The remark writes $\mathbb{N}_n \subset \mathbb{N}_{n+1}$ and $\mathbb{R}_n \subset \mathbb{R}_{n+1}$. Because $\mathbb{N}_{n+1} = \exp_\omega(\mathbb{N}_n)$ and $\mathbb{R}_{n+1} = \exp_\omega(\mathbb{R}_n)$ with $\exp_\omega(y) > 0$, the inclusions run in the reverse direction: $\mathbb{N}_{n+1} \subset \mathbb{N}_n$ (for integer $\omega \ge 2$) and $\mathbb{R}_{n+1} \subset \mathbb{R}_n$ (for real $\omega > 0, \omega \neq 1$), with $0_n = \exp_\omega^n(0) \in \mathbb{N}_n \setminus \mathbb{R}_{n+1}$.
   - *Counterexamples*: `Papers.arxiv_2012_04093.not_natRSet_subset_succ` and `Papers.arxiv_2012_04093.not_realRSet_subset_succ` (`RealEmbedding.lean`) refute the forward inclusions for all $w_0 \ge 2$, $\omega > 0$ ($\omega \neq 1$), and $n \in \mathbb{N}$.
   - *Formalized repair*: `natRSet_succ_ssubset` and `realRSet_succ_ssubset` prove the strict descending inclusions $\mathbb{N}_{n+1} \subset \mathbb{N}_n$ and $\mathbb{R}_{n+1} \subset \mathbb{R}_n$; `natRSet_noninteger_incomparable`, `intRSet_incomparable`, and `ratRSet_incomparable` establish non-inclusion in both directions for non-integer $\omega$ on $\mathbb{N}_n$ and for integer/rational level sets $\mathbb{Z}_n, \mathbb{Q}_n$.

4. **Additive-zero absorption in the asymptotic semiring $(R_n \cup R_{n+1}, \mathcal{F}_n, \mathcal{F}_{n+1})$ (`9-embedding.tex:243–301`, `arXiv:2012.04093`)**:
   - *Source discrepancy*: Item 6 of both the $n = 0$ and $n \ge 1$ asymptotic constructions specifies $\mathcal{F}_{n+1}(a, b) = b$ for all $a \in R_n$ and $b \in R_{n+1}^\ast$. Since $0_{R_n} = \mathcal{E}^n(0) \in R_n$ while $0_{R_n} \notin R_{n+1}^\ast$, this sets $\mathcal{F}_{n+1}(0_{R_n}, b) = b \neq 0_{R_n}$, violating semiring absorption $0 \cdot b = 0$; once absorption is restored, $R_{n+1}^\ast$ omits $0_{R_n} \cdot b = 0_{R_n}$, and the Golan ideal `[GO99]` on $R_n \cup R_{n+1}$ is $R_{n+1}^\ast \cup \{0_{R_n}\}$. (Minor typographical points in the same remark—symmetrizing items 3 and 6, $R_1^\ast = R_1 \setminus \{\mathcal{E}(0)\}$, and ideal notation $I$—are resolved consistently.)
   - *Counterexamples*: `Papers.arxiv_2012_04093.erratum4_litFMul_zero_star`, `Papers.arxiv_2012_04093.erratum4_not_zero_mul`, and `Papers.arxiv_2012_04093.erratum4_no_semiring_structure` (`AsymptoticAndExtended.lean`) prove that no `Semiring` structure on `AsympPairLevel n` with `0 = asympPairZero n` can realize `litFMul n`; `asympStarSet_not_ideal` confirms $R_{n+1}^\ast$ alone cannot be a semiring `Ideal`.
   - *Formalized repair*: `repFMul` restricts item 6 to $a \in R_n^\ast = R_n \setminus \{0_{R_n}\}$ (symmetrically in both arguments) and sets $\mathcal{F}_{n+1}(0_{R_n}, b) = \mathcal{F}_{n+1}(b, 0_{R_n}) = 0_{R_n}$ for $b \in R_{n+1}^\ast$. `instCommSemiringAsympPairLevel` proves $(R_n \cup R_{n+1}, \mathcal{F}_n, \mathcal{F}_{n+1})$ is a `CommSemiring`, `instAddCommSemigroupAsympStarLevel` proves $(R_{n+1}^\ast, \mathcal{F}_n)$ is an `AddCommSemigroup`, and `asympIdeal` realizes $R_{n+1}^\ast \cup \{0_{R_n}\}$ as a `Mathlib` `Ideal (AsympPairLevel n)` (`asympPairLevel_nontrivial_and_proper_ideal`).
