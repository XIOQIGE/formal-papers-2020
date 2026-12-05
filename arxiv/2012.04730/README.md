# An Axiomatic Approach to Tensor Rank Functions (`arXiv:2012.04730v1`)

Lean 4 formalization of Wayne W. Wheeler, *An Axiomatic Approach to Tensor Rank Functions*
(`arXiv:2012.04730v1`, `arXiv math.FA (2020)`), built on canonical multidimensional array,
mode-$n$ unfolding, Tucker contraction, CP rank, and higher-order SVD carriers from `Mathlib`,
`TauCeti`, and `PaperLib`. All results are proved in `namespace Papers.arxiv_2012_04730`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An Axiomatic Approach to Tensor Rank Functions*
- **Author(s)**: Wayne W. Wheeler
- **Copyright**: Copyright © 2020 Wayne W. Wheeler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.04730 (`arXiv:2012.04730v1`); arXiv math.FA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, lemma, proposition, corollary, and counterexample in the compiled
source (`axioms.tex`) is formalized and verified under standard Lean axioms:

- **Section 2 (Background and Notation)**: real tensors (`RealTensor`), zero and rank-one tensors,
  diagonal tensors and superdiagonal entry count, identity tensors $\mathcal{I}_{M,N}$, subtensors
  and submatrices, mode permutations, trailing dimension-$1$ and matrix embeddings, mode-$n$
  unfolding $\mathbf{X}_{(n)}$ (together with Kolda's colexicographic column ordering), mode-$n$
  matrix products, the Tucker operator $\llbracket \mathcal{X}; \mathbf{A}^{(1)}, \dots,
  \mathbf{A}^{(N)} \rrbracket$, and Proposition 2.1 (`prop:unfold`, Kolda Proposition 3.7(c)).
- **Section 3 (QZC Rank Functions and the Submax Rank)**: Definition 3.1 (`IsQZCRankFunction`),
  Proposition 3.2 (pointwise minimum and maximum closure), Proposition 3.3 (`prop:min`, unique
  minimum QZC rank function $\mu$), multilinear rank, max rank, submax rank, Lemma 3.4
  (`lem:rank`), Proposition 3.5, Corollary 3.6 (`cor:tucker`), the equivalence relation $\sim$
  (`TensorEquiv`), Proposition 3.7 (`prop:mincond`, constructive characterization of $\mu$), Example
  3.8 (`ex:diagonal`, showing $\mu(\mathcal{D}) = 2 < 3 = \sigma(\mathcal{D})$), Proposition 3.9
  (`prop:add0`), and Example 3.10 (`ex:slab`, showing QZC rank can strictly increase when a slab
  of zeros is appended).
- **Section 4 (Axioms for Tensor Rank Functions)**: Definition 4.1 (`IsTensorRankFunction`),
  verification that canonical polyadic (CP) rank satisfies (TR1)–(TR6), Proposition 4.2
  (`prop:subtensor`), superdiagonal lower bound $\mathrm{diagCount}(\mathcal{D}) \le
  r(\mathcal{D})$ for order $N \ge 2$, Proposition 4.3 (`prop:zero`), invariance under appending
  slabs of zeros, implication from tensor rank functions to QZC rank functions, the unique minimum
  tensor rank function (`minTensorRank`), Proposition 4.4 (mode-wise index permutation invariance),
  and HOSVD core rank invariance.

## Formalization Notes

- **Order hypothesis in the Section 4 diagonal lower bound (`IsTensorRankFunction.diagCount_le`)**:
  In Section 4, the inline discussion following Proposition 4.2 shows that any diagonal tensor
  $\mathcal{D}$ with $D$ nonzero diagonal entries satisfies $D \le r(\mathcal{D})$ for every tensor
  rank function $r$, using Axiom (TR2) ($r(\mathcal{I}_{D,N}) = D$, which assumes $N \ge 2$). In
  the formal statement `IsTensorRankFunction.diagCount_le` (in
  `Papers/arxiv_2012_04730/TensorRankProps.lean`), we make this order assumption explicit via
  `2 ≤ D.order`. For order $N = 1$, a nonzero vector such as $v = (1, 1) \in \mathbb{R}^2$ is
  vacuously diagonal with `diagCount v = 2`, yet is rank-one and therefore satisfies $r(v) = 1 < 2$
  by Axiom (TR1).

## Module Structure

- `Papers/arxiv_2012_04730.lean` (`Papers.arxiv_2012_04730`): root module re-exporting all 12
  submodules.
- `Papers/arxiv_2012_04730/Defs.lean`: core tensor carriers and operations (`RealTensor`,
  `zeroTensor`, `IsZero`, `smulTensor`, `IsRankOne`, `IsDiagonal`, `diagCount`, `identityTensor`,
  `IsSubtensor`, `sliceMatrix`, `IsSubmatrixOf`, `permuteModes`, `appendOneDim`, `embedMatrix`).
- `Papers/arxiv_2012_04730/Unfolding.lean`: mode-$n$ unfolding (`modeUnfold`, `koldaColEquiv`,
  `koldaModeUnfold`), mode-$n$ matrix product (`modeMul`, `modeMul_comm`, `modeMul_modeMul`),
  Tucker operator (`tucker`), and Proposition 2.1 (`modeUnfold_tucker`, `tucker_of_modeUnfold_eq`,
  `tucker_iff_forall_modeUnfold_eq`, `tucker_iff_exists_modeUnfold_eq`, `tucker_tfae_modeUnfold`).
- `Papers/arxiv_2012_04730/QZCRank.lean`: Definition 3.1 (`IsQZCRankFunction`), Proposition 3.2
  (`IsQZCRankFunction.min`, `IsQZCRankFunction.max`), and the equivalence relation $\sim$
  (`TensorEquivStep`, `TensorEquiv`, `largeModes`, `sliceMatrix_rank_eq_of_tensorEquiv`).
- `Papers/arxiv_2012_04730/LargeModeRank.lean`: Proposition 3.9 (`largeModeQZCRank`,
  `IsLargeModeConditions`, `eq_largeModeQZCRank_of_conditions`,
  `existsUnique_isLargeModeConditions`, `isQZCRankFunction_of_largeModeConditions`) and Example
  3.10 (`zeroSlabTensor`, `example_slab_strict_lt`).
- `Papers/arxiv_2012_04730/MinQZCRank.lean`: partial order `QZCRankLE`, Proposition 3.3
  (`minQZCRank`, `minQZCRank_le`, `isQZCRankFunction_minQZCRank`, `minQZCRank_unique`), and the
  candidate sets `minCondIdentitySet`, `minCondSubmatrixSet`, and `charMinQZCRank`.
- `Papers/arxiv_2012_04730/MinQZCRankChar.lean`: Proposition 3.7 (`isQZCRankFunction_of_minCond`,
  `isQZCRankFunction_charMinQZCRank`, `eq_minQZCRank_of_char`).
- `Papers/arxiv_2012_04730/MultilinearRank.lean`: `multilinearRank`, `maxRank`, `submaxMultiset`,
  `submaxFin`, `submaxRank`, `submax_example_1233`,
  `isRankOne_of_forall_ne_rank_modeUnfold_le_one`, `isQZCRankFunction_maxRank`, and
  `isQZCRankFunction_submaxRank`.
- `Papers/arxiv_2012_04730/TuckerSelection.lean`: `maxRank_exceeds_mode_dim_example`, Lemma 3.4
  (`selectorMatrix`, `isSubtensor_modeMul_selectorMatrix`,
  `modeMul_selectorMatrix_subtensor_and_rank`, `exists_subtensor_modeMul_selector`), Proposition 3.5
  (`exists_subtensor_dims_eq_multilinearRank`), and Corollary 3.6 (`cor_tucker_maxRank`,
  `cor_tucker_submaxRank`).
- `Papers/arxiv_2012_04730/DiagonalCounterexample.lean`: Example 3.8 (`diagThreeNeg`,
  `diagThreeNeg_isDiagonal`, `multilinearRank_diagThreeNeg`, `submaxRank_diagThreeNeg`,
  `minQZCRank_diagThreeNeg`, `minQZCRank_ne_submaxRank`).
- `Papers/arxiv_2012_04730/TensorRank.lean`: Definition 4.1 (`IsTensorRankFunction`,
  `IsTensorRankFunction.order_two_eq`), CP rank (`cpRankTensor`,
  `isTensorRankFunction_cpRankTensor`), and Tucker monotonicity and left-inverse invariance
  (`IsTensorRankFunction.tucker_le`, `IsTensorRankFunction.modeMul_eq_of_leftInverse`,
  `IsTensorRankFunction.tucker_eq_of_leftInverse`).
- `Papers/arxiv_2012_04730/TensorRankProps.lean`: Proposition 4.2
  (`IsTensorRankFunction.subtensor_le`), superdiagonal lower bound
  (`IsTensorRankFunction.diagCount_le`, `diagCount_diagThreeNeg`,
  `IsTensorRankFunction.three_le_diagThreeNeg`), Proposition 4.3 (`IsTensorRankFunction.zero_iff`),
  zero-slab invariance (`appendZeroSlabMatrix`, `IsTensorRankFunction.modeMul_appendZeroSlab_eq`),
  and QZC rank implication (`IsTensorRankFunction.isQZCRankFunction`).
- `Papers/arxiv_2012_04730/TensorRankHOSVD.lean`: pointwise minimum (`IsTensorRankFunction.min`),
  `TensorRankLE`, `minTensorRank`, `isTensorRankFunction_minTensorRank`, `minTensorRank_le`,
  `minTensorRank_unique`, Proposition 4.4 (`permuteModeIndices`,
  `IsTensorRankFunction.permuteModeIndices_eq`), and HOSVD core invariance
  (`IsTensorRankFunction.tucker_unitary_eq`, `IsTensorRankFunction.eq_of_isHOSVD_same_core`,
  `IsTensorRankFunction.exists_hosvd_core_eq`).
