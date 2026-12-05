# Formalization of `arXiv:2006.03938v5`

Lean 4 formalization of R. García-Delgado, *Covariant functors commuting with direct limits*,
`arXiv:2006.03938v5`. All definitions, constructions, claims, propositions, and the main theorem
of Sections 1–2 and the Appendix are proved in full under standard Lean axioms. For Theorem 2.1
(`main.tex:282-284`), the formalization includes both a counterexample to the literal "half exact"
wording in the theorem statement and a full proof under the "right exact" hypothesis stated in
the Abstract and Introduction and used throughout the proof (see
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Covariant functors commuting with direct limits*
- **Author(s)**: R. García-Delgado
- **Copyright**: Copyright © 2023 R. García-Delgado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.03938 (`arXiv:2006.03938v5`); arXiv math.CT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

All results are formalized on canonical `Mathlib` carriers (`ModuleCat`, `CategoryTheory.Limits`, `CategoryTheory.ShortComplex.ShortExact`, `CategoryTheory.Projective`, `Module.Free`, `DirectSum`, `Submodule`).

## Module Map

| File | Paper section | Key declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2006_03938.lean`](Papers/arxiv_2006_03938/) | Umbrella | Re-exports all four modules |
| [`Defs.lean`](Papers/arxiv_2006_03938/Defs.lean) | §§1–2 | `IsHalfExact`, `IsRightExact`, `IsTypeLSigmaStar`, `IsTypeLSigmaStarOnProjectives`, `freePresObj`, `freePresMap`, `freePresSurj`, `freePresKer`, `freePresIncl`, `freePresKerMap`, `freePresFunctor`, `freePresKerFunctor`, `freePresShortComplex`, `freePresShortComplex_shortExact`, `freePresDirectSystemShortComplex` |
| [`DirectLimits.lean`](Papers/arxiv_2006_03938/DirectLimits.lean) | §1 (Prop. 1.1 / Rotman Prop. 7.98, eqs. `submodulo N`, `prop exact lim directo`, `Lsigma`) | `directLimitQuotCocone`, `directLimitQuotIsColimit`, `directLimitQuotIsoColimit`, `directLimit_exists_rep`, `directLimitQuot_exists_rep`, `directLimit_ι_eq_zero_iff`, `directLimitQuotIncl_eq_zero_iff`, `proposition_1_1_i`, `proposition_1_1_ii`, `directLimit_map_unique`, `directLimit_shortExact`, `colimitComparison`, `isTypeLSigmaStar_iff_isIso_colimitComparison` |
| [`DirectLimitCommutation.lean`](Papers/arxiv_2006_03938/DirectLimitCommutation.lean) | §2 & Appendix (Claims 1–3, Props. A1–A2, Theorem 2.1) | `claim_1`, `freePresColimitMap`, `freePresFunctor_preservesColimit`, `proposition_A1_tau_isIso`, `freePresColimitIso`, `freePresKerColimitMap`, `freePresKerFunctor_preservesColimit`, `proposition_A2_theta_isIso`, `freePresKerColimitIso`, `claim_2`, `tauHat`, `thetaHat`, `claim_3_i`, `claim_3_ii`, `diagram_satelite_comm_left`, `diagram_satelite_comm_right`, `theorem_2_1`, `theorem_2_1_colimitComparison`, `theorem_2_1_nonvacuous` |
| [`HalfExactCounterexample.lean`](Papers/arxiv_2006_03938/HalfExactCounterexample.lean) | §2 (Theorem 2.1 literal wording note) | `modTwoSum`, `homModTwoSumFunctor`, `homModTwoSumFunctor_nontrivial`, `homModTwoSumFunctor_isHalfExact`, `homModTwoSumFunctor_isTypeLSigmaStarOnProjectives`, `homModTwoSumFunctor_not_isTypeLSigmaStar`, `theorem_2_1_halfExact_counterexample`, `disproof_theorem_2_1_halfExact`, `theorem_2_1_standing_hypotheses_inhabited` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2006_03938'
```

## Formalization Notes

### Theorem 2.1 (, `main.tex:282-284`, `arXiv:2006.03938v5`)

- **Statement in the source**: The compiled theorem statement at `main.tex:282-284` reads:
  > *Let $T$ be a one variable covariant half exact functor. If $T$ commutes with direct limits of projective modules, then $T$ is of the type $L\Sigma^*$.*

  By contrast, both the Abstract (`main.tex:158`) and the Introduction (`main.tex:169`) explicitly
  state that $T$ is a covariant **right exact** functor, and the proof (`main.tex:377-453`,
  especially the exact rows $T(M^\gamma) \to T(P^\gamma) \to T(A^\gamma) \to 0$ and
  $T(M) \to T(P) \to T(A) \to 0$ in `main.tex:380-381` and diagram `\eqref{diagrama-satelite}`
  at `main.tex:408-409`) uses right exactness of $T$.

- **Disproof of the literal half-exact wording**: Under the weaker hypothesis that $T$ is only
  half exact, the conclusion does not hold. Over $\Lambda = \Lambda_1 = \mathbb{Z}$, let
  $M = \bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ (`Papers.arxiv_2006_03938.modTwoSum`)
  and consider the covariant additive functor $T = \operatorname{Hom}_{\mathbb{Z}}(M, -)$
  (`Papers.arxiv_2006_03938.homModTwoSumFunctor`):
  1. $T$ is left exact, hence half exact (`Papers.arxiv_2006_03938.homModTwoSumFunctor_isHalfExact`),
     and nontrivial (`Papers.arxiv_2006_03938.homModTwoSumFunctor_nontrivial`).
  2. Every projective $\mathbb{Z}$-module is $2$-torsion-free, and any directed direct limit of
     $2$-torsion-free $\mathbb{Z}$-modules is again $2$-torsion-free; since $2 \cdot M = 0$,
     $T$ vanishes on every projective $\mathbb{Z}$-module and on every directed colimit of
     projective $\mathbb{Z}$-modules, so $T$ commutes with direct limits of projective modules
     (`Papers.arxiv_2006_03938.homModTwoSumFunctor_isTypeLSigmaStarOnProjectives`).
  3. Writing $M = \varinjlim_{n \in \mathbb{N}} \bigoplus_{k < n} \mathbb{Z}/2\mathbb{Z}$, the
     identity map $\operatorname{id}_M \in T(M)$ does not factor through any finite stage, so
     $T$ is not of type $L\Sigma^*$
     (`Papers.arxiv_2006_03938.homModTwoSumFunctor_not_isTypeLSigmaStar`).

  The formal counterexample, disproof, and standing-hypothesis non-vacuity witness are proved
  under standard Lean axioms in:
  - `Papers.arxiv_2006_03938.theorem_2_1_halfExact_counterexample`
  - `Papers.arxiv_2006_03938.disproof_theorem_2_1_halfExact`
  - `Papers.arxiv_2006_03938.theorem_2_1_standing_hypotheses_inhabited`

- **Sharp repair**: Replacing `IsHalfExact T` by `IsRightExact T` (matching the Abstract,
  Introduction, and proof of `arXiv:2006.03938v5`) yields a true theorem, proved in full
  universe generality in `Papers.arxiv_2006_03938.theorem_2_1` (with comparison-map corollary
  `Papers.arxiv_2006_03938.theorem_2_1_colimitComparison` and non-degenerate witness
  `Papers.arxiv_2006_03938.theorem_2_1_nonvacuous`), following the paper's proof via Claims 1–3
  and Appendix Propositions A1–A2.
