# Intrinsic characterizations of $C$-realcompact spaces (`arXiv:2007.05210v1`)

## Source & Attribution

- **Title**: *Intrinsic characterizations of $C$-realcompact spaces*
- **Author(s)**: Sudip Kumar Acharyya, Rakesh Bharati, Atasi Deb Ray
- **Copyright**: Copyright © 2020 Sudip Kumar Acharyya, Rakesh Bharati, Atasi Deb Ray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.05210 (`arXiv:2007.05210v1`); DOI: https://doi.org/10.4995/agt.2021.13696; Published (math.GN, DOI 10.4995/agt.2021.13696)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, theorems, corollaries, proofs, and illustrative examples in *Intrinsic characterizations of $C$-realcompact spaces* (`arXiv:2007.05210v1`). All declarations in `Papers/arxiv_2007_05210/` live inside `namespace Papers.arxiv_2007_05210` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Architecture

### Reusable Mathematical Foundations (`PaperLib/`)

- `PaperLib/Topology/Compactification/Banaschewski.lean`: Banaschewski zero-dimensional compactification $\beta_0 X$ (`TopologicalSpace.Banaschewski`), canonical embedding $\eta_0 : X \to \beta_0 X$ (`TopologicalSpace.banaschewskiUnit`), dense embedding on zero-dimensional $T_0$ spaces (`TopologicalSpace.isDenseEmbedding_banaschewskiUnit`), universal $C$-extension property (`TopologicalSpace.banaschewskiExtend`), and continuous extension $f^* : \beta_0 X \to \mathrm{OnePoint}(\mathbb{Z})$ (`TopologicalSpace.banaschewskiOnePointExtend`).
- `PaperLib/Topology/Compactness/FinallyCompact.lean`: finally $\theta$-compact spaces (`TopologicalSpace.IsFinallyCompact`), specializations at $\theta = \aleph_0$ (`CompactSpace`) and $\theta = \aleph_1$ (`LindelofSpace`), the closed-family intersection characterization (`TopologicalSpace.isFinallyCompact_iff_forall_isClosed_sInter_nonempty`), and the closed-set ideals `TopologicalSpace.ClosedSetIdeal.finallyCompact` and `TopologicalSpace.ClosedSetIdeal.lindelof`.
- `PaperLib/Topology/ContinuousMap/CountableRange.lean`: subring $C_c(X)$ of continuous real-valued functions with countable range (`ContinuousMap.countableRangeSubring`), unit and $z$-ideal structure, total order and Archimedean characterization on $C_c(X)/M$, Banaschewski maximal ideals $M_c^p$ (`ContinuousMap.banaschewskiMaximalIdeal`), characterization of real maximal ideals (`ContinuousMap.isRealMaximalIdeal_banaschewskiMaximalIdeal_tfae`), fixed ideals (`TopologicalSpace.IsFixedIdeal`), and $c$-realcompact spaces (`TopologicalSpace.IsCRealcompact`).

### Paper Formalization (`Papers/arxiv_2007_05210/`)

- `Papers/arxiv_2007_05210/Basic.lean`: $c$-stable families (`IsCStable`), $c_c$-realcompactness (`IsCCRealcompact`), $c_{\mathcal{P}}$-stability (`IsCPStable`), $c_{\mathcal{P}}$-compactness (`IsCPCompact`), $\upsilon_0^{\mathcal{P}}(X)$ (`upsilon0P`), $\upsilon_0(X)$ (`upsilon0`), and Theorems 2.1, 2.2, and 2.3.
- `Papers/arxiv_2007_05210/Permanence.lean`: $\mathbb{Z}$-embedded subsets (`IsZEmbedded`) and Theorem 2.4 parts (1)–(6) (`theorem_2_4_1`–`theorem_2_4_6`, `theorem_2_4`).
- `Papers/arxiv_2007_05210/Realcompactification.lean`: construction of the $c_c$-realcompactification $\upsilon^c X$ (`UpsilonC`), dense embedding (`isDenseEmbedding_upsilonCUnit`), $c_c$-realcompactness of $\upsilon^c X$ (`isCCRealcompact_upsilonC`), extension into regular $c_c$-realcompact spaces (`upsilonCExtend`), and Theorem 2.5 (`theorem_2_5`).
- `Papers/arxiv_2007_05210/CPCompact.lean`: Theorem 3.1 (`theorem_3_1`), ideal monotonicity (`isCPCompact_mono`), Theorem 3.3 (`theorem_3_3`), Theorem 3.4 (`theorem_3_4`), Theorem 3.5 (`theorem_3_5`), Lindelöf corollary (`corollary_3_5_lindelof`), and the $[0, \omega_1)$ example (`not_isCRealcompact_firstUncountableOrdinal`, `isFinallyCompact_firstUncountableOrdinal`).

## Formalized Results

| Paper Reference | Lean Declaration |
|---|---|
| §1, Definition of $c$-stable family | `Papers.arxiv_2007_05210.IsCStable` |
| §1, Definition of $c_c$-realcompact space | `Papers.arxiv_2007_05210.IsCCRealcompact` |
| §1, Definition of $c_{\mathcal{P}}$-stable family | `Papers.arxiv_2007_05210.IsCPStable` |
| §1, Definition of $c_{\mathcal{P}}$-compact space | `Papers.arxiv_2007_05210.IsCPCompact` |
| §2, Theorem 2.1 | `Papers.arxiv_2007_05210.theorem_2_1` |
| §2, Theorem 2.2 | `Papers.arxiv_2007_05210.theorem_2_2` |
| §2, Theorem 2.3 | `Papers.arxiv_2007_05210.theorem_2_3` |
| §2, Theorem 2.4 (1)–(6) | `Papers.arxiv_2007_05210.theorem_2_4_1`–`theorem_2_4_6`, `theorem_2_4` |
| §2, Theorem 2.5 ($\upsilon^c X$) | `Papers.arxiv_2007_05210.UpsilonC`, `upsilonCUnit`, `upsilonCExtend`, `theorem_2_5` |
| §3, Subspaces $\upsilon_0^{\mathcal{P}}(X)$ and $\upsilon_0(X)$ | `Papers.arxiv_2007_05210.upsilon0P`, `upsilon0`, `upsilon0P_top_eq_upsilon0` |
| §3, Theorem 3.1 | `Papers.arxiv_2007_05210.theorem_3_1` |
| §3, Ideal monotonicity & consequences | `Papers.arxiv_2007_05210.isCPCompact_mono`, `IsCPCompact.isCCRealcompact`, `IsCPCompact.isCRealcompact` |
| §3, Theorem 3.3 (negative answer to Question 3.2) | `Papers.arxiv_2007_05210.theorem_3_3` |
| §3, Example $[0, \omega_1)$ | `Papers.arxiv_2007_05210.not_isCRealcompact_firstUncountableOrdinal`, `isFinallyCompact_firstUncountableOrdinal` |
| §3, Theorem 3.4 | `Papers.arxiv_2007_05210.theorem_3_4` |
| §3, Theorem 3.5 | `Papers.arxiv_2007_05210.theorem_3_5` |
| §3, Corollary (Lindelöf case $\theta = \aleph_1$) | `Papers.arxiv_2007_05210.corollary_3_5_lindelof` |
