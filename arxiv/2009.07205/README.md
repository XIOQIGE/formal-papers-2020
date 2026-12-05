# Intersection of a Partitional and a General Infinite Matroid (`arXiv:2009.07205`)

Lean 4 formalization of Attila Joó, *"Intersection of a partitional and a general infinite matroid"*, *Discrete Mathematics* **344** (2021), 112514 (`https://doi.org/10.1016/j.disc.2021.112514`, `main.tex`).

## Source & Attribution

- **Title**: *Intersection of a partitional and a general infinite matroid*
- **Author(s)**: Attila Joó
- **Copyright**: Copyright © 2020 Attila Joó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.07205 (`arXiv:2009.07205`, updated 2021-06-10); published version in *Discrete Mathematics* **344** (2021), 112514 (https://doi.org/10.1016/j.disc.2021.112514)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Conjecture 1.1 (Nash-Williams's Matroid Intersection Conjecture)**: represented canonically as `Prop` definitions `Matroid.MatroidIntersectionConjectureFor` / `Matroid.MatroidIntersectionConjecture` (and finitary specializations `Matroid.FinitaryMatroidIntersectionConjectureFor` / `Matroid.FinitaryMatroidIntersectionConjecture`) in `PaperLib.Combinatorics.Matroid.InfiniteUniform`.
- **Question 1.3**: represented as `Papers.arxiv_2009_07205.ExistsNontrivialLineDenseModFinAntichain` on the quotient poset `Papers.arxiv_2009_07205.ModFin α` (`𝒫(α) / fin` ordered by `[X] ⊆* [Y] ↔ (X \ Y).Finite`), together with a complete, unconditional proof (under standard Lean axioms) of the Bowler–Geschke equivalence (`Papers.arxiv_2009_07205.exists_isUniform_not_finitary_not_cofinitary_iff` and `Papers.arxiv_2009_07205.exists_isUniform_ground_eq_not_finitary_not_cofinitary_iff`).
- **Question 1.5**: represented as `Papers.arxiv_2009_07205.CountablePartitionalIntersectionQuestionFor` / `Papers.arxiv_2009_07205.CountablePartitionalIntersectionQuestion`, together with its conditional deduction from `Matroid.MatroidIntersectionConjecture` and its equivalence with `Matroid ℕ` (`Papers.arxiv_2009_07205.countablePartitionalIntersectionQuestion_iff_nat`).

## Module Map

| Module | Scope | Key Declarations |
|:--- |:--- |:--- |
| `PaperLib.Combinatorics.Matroid.InfiniteUniform` | Shared infinite-matroid foundations (Sections 1 & 2.2) | `Matroid.Cofinitary`, `Matroid.IsUniform`, `Matroid.isUniform_iff_indep_or_spanning`, `Matroid.IsUniform.exists_isBase_indep_or_isBase_indep`, `Matroid.IsUniform.eq_freeOn_or_exists_eq_unifOn`, `Matroid.IsUniform.isBase_of_mem_closure`, `Matroid.disjointSigma_closure_eq`, `Matroid.disjointSigma_contract_biUnion`, `Matroid.IsPartitional`, `Matroid.HasIntersectionProperty`, `Matroid.hasIntersectionProperty_of_finite`, `Matroid.MatroidIntersectionConjecture` |
| `Papers.arxiv_2009_07205.Preliminaries` | Sections 1 & 2.1 (`B`-matroids, Fact 2.1, `span_M`, Question 1.3 & Bowler–Geschke equivalence, Question 1.5) | `Papers.arxiv_2009_07205.IsBMatroidIndep`, `Papers.arxiv_2009_07205.existsUnique_matroid_of_isBMatroidIndep`, `Papers.arxiv_2009_07205.finitary_isCircuit_axioms`, `Papers.arxiv_2009_07205.isBase_finite_and_ncard_eq_of_finite`, `Papers.arxiv_2009_07205.isBase_cardinalMk_eq_of_finite`, `Papers.arxiv_2009_07205.closure_eq_union_contract_dep`, `Papers.arxiv_2009_07205.ModFin`, `Papers.arxiv_2009_07205.ExistsNontrivialLineDenseModFinAntichain`, `Papers.arxiv_2009_07205.exists_isUniform_not_finitary_not_cofinitary_iff`, `Papers.arxiv_2009_07205.CountablePartitionalIntersectionQuestion` |
| `Papers.arxiv_2009_07205.MainTheorem` | Section 3 & Main Theorem 1.4 (Observation 3.1, Lemmas 3.2–3.3, Observation 3.4, Condition 3.5, Theorem 3.6) | `Papers.arxiv_2009_07205.exists_maximal_common_indep_disjointSigma_fin`, `Papers.arxiv_2009_07205.maximal_common_indep_disjointSigma_fin_iff`, `Papers.arxiv_2009_07205.disjointSigma_biUnion_eq_disjointSum_and_delete_eq_contract`, `Papers.arxiv_2009_07205.NoBlockUnionIndepBase`, `Papers.arxiv_2009_07205.exists_isBase_indep_subset_closure_fin`, `Papers.arxiv_2009_07205.hasIntersectionProperty_disjointSigma_fin` |

## Formalization Notes

All theorem, proposition, lemma, corollary, fact, and observation statements hold verbatim without extra hypotheses. Two minor proof-step details in Section 3 are handled cleanly in `MainTheorem.lean`:

1. **Theorem 1.4 (proof step at `main.tex:462`)**: `(N ＼ W).closure I_N = N.closure I_N \ W` excludes any `N`-loops lying inside `W`; their union with `W` nonetheless satisfies `W ∪ (N ／ W).closure I_N = W ∪ N.closure I_N` (`Papers.arxiv_2009_07205.disjointSigma_union_contract_closure_eq`), so `E \ (W ∪ (N ／ W).closure I_N) = E \ (W ∪ N.closure I_N)` holds identically.
2. **Theorem 3.6 (proof step at `main.tex:499`)**: when `n ≥ 1` and every summand `(U i).E` is empty (`M.E = ∅`), Condition 3.5 (`Papers.arxiv_2009_07205.NoBlockUnionIndepBase`) holds vacuously while `Θ(I) = univ`; `M.E = ∅` is discharged directly (`B = ∅`), and on `M.E.Nonempty` the strict inclusion `Θ(I) ≠ univ` holds as written.
