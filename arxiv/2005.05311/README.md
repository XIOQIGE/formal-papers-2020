# Completeness and injectivity (`arXiv:2005.05311v1`)

Lean 4 formalization of Soichiro Fujii, *Completeness and injectivity* (`arXiv:2005.05311v1`).

## Source & Attribution

- **Title**: *Completeness and injectivity*
- **Author(s)**: Soichiro Fujii
- **Copyright**: Copyright © 2020 Soichiro Fujii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.05311 (`arXiv:2005.05311v1`); DOI: https://doi.org/10.1016/j.topol.2020.107503; Topology and its Applications, 301:107503, 2021 (Rank #180)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All results in `Papers/arxiv_2005_05311/` are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external axiomatized theorems, and zero open-conjecture hypotheses.
- All declarations live inside `namespace Papers.arxiv_2005_05311`, built on canonical shared carriers from `Mathlib` and `PaperLib` (including `IsQuantale` and residuations from `PaperLib.Algebra.Order.InvolutiveQuantale`, the Poset Adjoint Functor Theorem from `PaperLib.Order.CompleteLattice.Adjoint`, metric hyperconvexity from `PaperLib.Topology.MetricSpace.AdmissibleHull` and `PaperLib.Topology.MetricSpace.IsbellHull`, and $T_0$-quasi-metric spaces and their hyperconvex hull from `PaperLib.Topology.QuasiMetric.Basic` and `PaperLib.Topology.QuasiMetric.HyperconvexHull`).
- As noted in Section 1 and Section 7 of `arXiv:2005.05311v1`, `[0, ∞]`-valued Lawvere metric spaces (`LawvereMetricSpace`) allow infinite distances and non-skeletal identifications, whereas classical di-spaces ($T_0$-quasi-metric spaces with finite `ℝ`-valued distances) do not; accordingly, Proposition 7.6 (`lawvereMetricSpace_isIsbellConvex_iff_isComplete`) is proved on `LawvereMetricSpace` while Theorem 1.3 (`thm_KKO`) is proved directly on canonical `T₀`-quasi-metric spaces (`Metric.IsT0QuasiMetric`, `Metric.IsQHyperconvex`, `IsDiSpaceInjective`) via `Metric.QuasiHyperconvexHull`.

## Module Map & Result Index

| Module | Paper Section(s) | Main Declarations |
|:--- |:--- |:--- |
| `Quantales.lean` | Section 2 | `residual_adjointness`, `poset_adjoint_functor_right`, `poset_adjoint_functor_left`, `TwoQuantale`, `LawvereQuantale`, `LocaleQuantale`, `UltrametricQuantale`, `freeQuantale_isQuantale`, `RelQuantale` |
| `QCategories.lean` | Section 3 | `QCat`, `QCat.ofPreorder`, `twoQCatStructEquivPreorder`, `LawvereMetricSpace`, `UltrametricQCat`, `PowMonoidCat`, `QCat.IsSkeletal`, `QCat.IsPowerOf`, `QCat.IsCopowerOf`, `QCat.IsComplete`, `QFunctor`, `qEmbeddingProperty`, `lanQFunctor`, `ranQFunctor`, `lem_complete_injective` |
| `Hyperconvex.lean` | Section 1 (`thm:AP`) | `IsMetricNonexpansive`, `IsMetricIsometricEmbedding`, `IsMetricInjective`, `thm_AP`, `isHyperconvex_maxPlane`, `not_isHyperconvex_euclideanPlane` |
| `MacNeille.lean` | Section 4 | `QPresheaf`, `QCopresheaf`, `yonedaFunctor`, `coyonedaFunctor`, `presheafIsoLowerSet`, `copresheafIsoUpperSet`, `isbellLeft`, `isbellRight`, `isbellAdjunction`, `MacNeilleOb`, `QCat.macNeille`, `macNeilleEmbedding`, `macNeilleReflector`, `prop_Isb_skeletal`, `prop_Isb_complete` |
| `InjectiveEnvelope.lean` | Section 5 | `IsHInjective`, `IsEssential`, `IsInjectiveEnvelope`, `inj_hull_uniqueness`, `cor_inj_env_iso`, `inj_env_property_essential`, `inj_env_property_injective` |
| `MainTheorems.lean` | Section 6, Section 1 (`thm:main_envelope`, `thm:main`, `thm:BB`) | `QFunctor.IsDense`, `QFunctor.IsCodense`, `prop_ess_emb_characterisation`, `thm_main_envelope`, `macNeille_extremal_essential`, `macNeille_extremal_injective`, `thm_main`, `IsPosetInjective`, `IsPosetComplete`, `thm_BB`, `thm_BB_completeLattice` |
| `IsbellConvexity.lean` | Section 7, Section 1 (`thm:KKO`) | `QMatrix`, `qMatrix_adjointness`, `IsUpperLowerCompat`, `prop_Isbell_hull_alternatively`, `exists_macNeilleOb_ge_of_compat`, `isComplete_iff_surjective_macNeilleEmbedding`, `cor_completeness_alternatively`, `LawvereMetricSpace.IsIsbellConvex`, `lawvereMetricSpace_isIsbellConvex_iff_isComplete`, `UltrametricQCat.isQSphericallyComplete_iff_isComplete`, `IsDiSpaceInjective`, `thm_KKO` |
