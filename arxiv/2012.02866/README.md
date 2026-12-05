# Conglomerated Filters, Statistical Measures, and Representations by Ultrafilters

Lean 4 formalization of the mathematical results of Vladimir Kadets and Dmytro Seliutin,
*Conglomerated filters, statistical measures, and representations by ultrafilters* (`arXiv:2012.02866v1`).

## Formalization Notes

The notes below record one minor lower-bound omission encountered when formalizing Vladimir Kadets and
Dmytro Seliutin, *Conglomerated filters, statistical measures, and representations by ultrafilters*
(`arXiv:2012.02866v1`, `main.tex`).

### 1. Lower Bound $2 \le \alpha$ in Theorem 3.13 (`main.tex` lines 437–439)

- **Source statement (`arXiv:2012.02866v1`, `main.tex`, lines 437–439, Theorem 3.13)**:
  > For every cardinality $\alpha$ smaller than the continuum, there exist a free filter with a
  > minimal representation of exactly that cardinality.
- **Note**:
  In Definition 3.8 (`main.tex`, lines 384–388), a minimal collection $W$ of
  free ultrafilters is explicitly defined as a collection *consisting of at least two elements*
  satisfying $\bigcap W \neq \bigcap (W \setminus \{\mathfrak{U}\})$ for every $\mathfrak{U} \in W$
  (and the immediately following results in lines 452 and 470 explicitly include the hypothesis
  $n \ge 2$). Consequently, for the finite cardinals $\alpha = 0$ and $\alpha = 1$ (both strictly
  smaller than the continuum $\mathfrak{c} = 2^{\aleph_0}$), no collection $W$ of cardinality
  $\alpha$ satisfies the definition of a minimal representation (moreover, for $\alpha = 0$, the
  empty intersection $\bigcap \emptyset = \mathcal{P}(\mathbb{N})$ is not a proper filter). Note
  that for $\alpha = 1$, a single free ultrafilter $\mathfrak{U}$ *is* min-representable via the
  separate ultrafilter clause of Definition 3.8 (`isMinRepresentable_ultrafilterInter_of_finite`).
- **Lean counterexample (`Papers/arxiv-2012.02866/UltrafilterIntersections.lean`)**:
  - `Papers.arxiv_2012_02866.two_le_card_of_isMinimalUltrafilterColl` proves $2 \le \#W$ for every
    minimal collection $W$ of free ultrafilters.
  - `Papers.arxiv_2012_02866.not_exists_isMinimalUltrafilterRep_of_card_lt_two` (along with the
    explicit specializations `not_exists_isMinimalUltrafilterRep_card_zero` and
    `not_exists_isMinimalUltrafilterRep_card_one`) refutes the existence of a free filter admitting
    a minimal representation of cardinality $\alpha$ whenever $\alpha < 2$.
- **Amended statement (`Papers/arxiv-2012.02866/UltrafilterIntersections.lean`)**:
  - `Papers.arxiv_2012_02866.exists_isFree_isMinimalUltrafilterRep_of_card_lt_continuum` proves
    the statement for every cardinal $\alpha$ satisfying $2 \le \alpha$ and $\alpha < \mathfrak{c}$,
    and `Papers.arxiv_2012_02866.exists_isFree_isMinimalUltrafilterRep_of_card_le_continuum`
    extends it to all cardinals $2 \le \alpha \le \mathfrak{c}$.

## Source & Attribution

- **Title**: *Conglomerated filters, statistical measures, and representations by ultrafilters*
- **Author(s)**: Vladimir Kadets, Dmytro Seliutin
- **Copyright**: Copyright © 2020 Vladimir Kadets, Dmytro Seliutin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.02866v1 (`arXiv:2012.02866v1`); arXiv math.FA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

Every formalizable definition, remark, lemma, proposition, theorem, and corollary in Sections 1–4 of
`arXiv:2012.02866v1` (including the Baire-category tree construction of Section 4.1, Sierpiński's and
Talagrand's outer-measure and non-measurability theorems and the Strong Law of Large Numbers
construction of Section 4.2, and the generalized Banach limit and shift-invariance constructions of
Section 4.3) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external axioms. Open research questions posed in Section 4 (Problems
4.1–4.4 and 4.6–4.8) are documented in context without assuming any unproven hypotheses.

All paper-specific declarations reside in `namespace Papers.arxiv_2012_02866` and are re-exported
by `Papers/arxiv-2012.02866.lean`. For a formalization note on the lower bound $2 \le \alpha$ in
Theorem 3.13, see `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`main.tex`) | Lean Module | Highlights |
|:--- |:--- |:--- |
| Section 1 (Introduction, Remark 1.1) & Definitions across Sections 2–3 | `Papers/arxiv-2012.02866/Defs.lean` | `StatisticalMeasure` (with `AddContent` bridge), `statisticalFilter`, `ultrafilterStatisticalMeasure`, `convexSumStatisticalMeasure`, `erdosUlamDensity`, `erdosUlamFilter`, `statisticalConvFilter`, `filterTrace`, `IsPoor`, `IsConglomerated`, `ultrafilterInter`, `IsUltrafilterRep`, `IsMinimalUltrafilterColl`, `IsMinRepresentable`, `IsExtremelyNotMinRepresentable`, `IsInavoidable` |
| Abstract & Section 2 | `Papers/arxiv-2012.02866/PoorConglomerated.lean` | Poorness of statistical-measure filters (`isPoor_statisticalFilter`); continuum-sized almost disjoint grill families and non-statisticality of conglomerated filters (`IsConglomerated.exists_continuum_almostDisjoint`, `IsConglomerated.not_exists_statisticalMeasure`, `IsConglomerated.not_exists_countable_ultrafilterRep`); conglomeration of Fréchet, summable, Erdős–Ulam, and natural-density statistical convergence filters (`isConglomerated_cofinite`, `isConglomerated_summableFilter`, `isConglomerated_erdosUlamFilter`, `not_exists_statisticalMeasure_statisticalConvFilter`) |
| Section 3 | `Papers/arxiv-2012.02866/UltrafilterIntersections.lean` | Grill monotonicity & complement exclusion; continuum-bounded representations (`exists_ultrafilterRep_card_le_continuum`); uniqueness of finite ultrafilter intersections (`eq_of_finite_of_ultrafilterInter_eq`); trace restrictions (`exists_disjoint_union_and_filterTrace_eq`, `exists_mem_filterTrace_eq_of_isMinimalUltrafilterRep`); extreme non-min-representability of Fréchet, summable, and Erdős–Ulam filters; minimal representations of cardinality $2 \le \alpha \le \mathfrak{c}$ (`exists_isFree_isMinimalUltrafilterRep_of_card_lt_continuum`); disjoint partitions of $\mathbb{N}$ (`exists_partition_of_countable_isMinimalUltrafilterColl`, `exists_partition_of_finite_ultrafilterColl`); non-uniqueness of countably infinite minimal representations (`exists_isFree_ultrafilter_notMem_of_infinite_minimal`); inavoidable ultrafilters & uniqueness of minimal representations (`isMinimalUltrafilterRep_unique`) |
| Section 1 (lines 151–153), Section 4.1 & Section 4.3 | `Papers/arxiv-2012.02866/BaireAndShift.lean` | Meagerness of Baire-measurable free filters (`isMeagre_cantorSet_of_baireMeasurableSet`); binary-tree construction of continuum-sized almost disjoint positive families (`exists_continuum_almostDisjoint_of_isMeagre`); failure of the Baire property and Borel/analytic measurability for statistical-measure filters (`not_baireMeasurableSet_statisticalFilter`); Cesàro ultralimit Banach limits and non-uniqueness (`cesaroBanachLimit`, `exists_ne_isBanachLimit`); shift-invariant statistical measures (`banachLimitStatisticalMeasure`) and integer-shifted ultrafilter intersections (`ultrafilterIntShift`) |
| Section 4.2 (Corollary 4.5) & Section 4.3 (line 618) | `Papers/arxiv-2012.02866/StatisticalMeasurability.lean` | Fair-coin product measure $\nu$ on $2^{\mathbb{N}}$ (`cantorCoinMeasure`); Sierpiński's theorem $\nu^*(\mathfrak{U}) = 1$ (`cantorCoinMeasure_ultrafilter_eq_one`); Talagrand's theorem $\nu^*(\mathfrak{F}) = 1$ and $\nu$-non-measurability for countable intersections of free ultrafilters (`cantorCoinMeasure_countable_ultrafilterInter_eq_one`, `not_nullMeasurableSet_countable_ultrafilterInter`); Strong Law of Large Numbers evaluation for $\mu_{\mathfrak{U}}$ and Corollary 4.5 (`not_exists_countable_ultrafilterRep_cesaroUltrafilterMeasure`, `exists_statisticalMeasure_not_countable_ultrafilterRep`) |
