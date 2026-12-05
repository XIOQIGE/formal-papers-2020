# A New Class of Minimal Asymptotic Bases (`arXiv:2006.14562v1`)

## Source & Attribution

- **Title**: *A new class of minimal asymptotic bases*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2020 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.14562 (`arXiv:2006.14562v1`); Combinatorial and Additive Number Theory V, Springer, New York, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Melvyn B. Nathanson's paper
*A new class of minimal asymptotic bases* (`arXiv:2006.14562v1`), developing
$\mathcal{G}$-adic numeration partition bases $A_{\mathcal{G}}(\mathcal{W})$ and proving
explicit interval-density criteria under which $A_{\mathcal{G}}(\mathcal{W})$ is a minimal
asymptotic additive basis of order $h \ge 2$.

## Scope

- **Source text formalized**: `main.tex` (`arXiv:2006.14562v1`),
  lines 1–831 stopping at `\end{document}`.
- **Coverage**: Formalizes every mathematical definition, equation, lemma, theorem, and corollary
  of Sections 1–2, together with the $\{2, 3\}$-quotient $\mathcal{G}$-adic family property
  ($g_{2i} = 6^i$) from Section 3 (Open Problem 3), constructive periodic $t$-block minimal bases,
  a base-$2$ non-minimal partition witness, and concrete non-vacuity instantiations on
  `Nat.GAdic.alternatingSeq` and `Nat.GAdic.factorialSeq`. Open research questions in Section 3
  are left open as in the source, with constructive positive/negative instances provided.

## Module Structure & Source Correspondence

| Module | Source Section / Labels | Main Formalized Declarations |
|:--- |:--- |:--- |
| [arxiv-2006.14562.lean](Papers/arxiv_2006_14562/) | Paper umbrella | Re-exports all modules below |
| [GAdicBasis.lean](Papers/arxiv_2006_14562/GAdicBasis.lean) | Sec. 1, eqs. `(1)`–`(4)`, Lemma 1 (`MinBasis:lemma:Gbound`) | `IsAddBasisOfOrder`, `gAdic_div_add_eq_prod`, `gAdic_le_and_lt_succ_iff_max'_eq`, `IsGAdicFinsetRep`, `exists_gAdicFinsetRep`, `gAdicFinsetRep_unique`, `gAdicSet`, `IsPartition`, `gAdicPartitionBasis` |
| [AsymptoticBasis.lean](Papers/arxiv_2006_14562/AsymptoticBasis.lean) | Sec. 1, Theorems 1–2 (`MinBasis:theorem:basis`, `MinBasis:theorem:Abasis`) | `nsmul_gAdicPartitionBasis_eq_Ici`, `isAsymptoticAddBasisOfOrder_gAdicPartitionBasis`, `gAdicPartitionBasis_isAsymptoticAddBasis_and_nsmul`, `insert_zero_isAddBasisOfOrder`, `insert_zero_not_isMinimalAsymptoticAddBasisOfOrder` |
| [PrefixInequality.lean](Papers/arxiv_2006_14562/PrefixInequality.lean) | Sec. 2, Lemma 2 (`MinBasis:lemma:ineqM`) | `sum_filter_le_sum_filter_of_gAdic_eq`, `sum_filter_finset_le_sum_sigma_of_eq` |
| [MinimalBasis.lean](Papers/arxiv_2006_14562/MinimalBasis.lean) | Sec. 2, Theorem 3 (`MinBasis:theorem:NewMinBasis`) & Corollary 1 | `isMinimalAsymptoticAddBasisOfOrder_gAdicPartitionBasis`, `isMinimalAsymptoticAddBasisOfOrder_gAdicPartitionBasis_nat`, `isMinimalAsymptoticAddBasisOfOrder_two_of_consecutive` |
| [Examples.lean](Papers/arxiv_2006_14562/Examples.lean) | Sec. 3 (`MinBasis:problem-c`) & concrete witnesses | `quotProdSeq`, `isSeq_quotProdSeq`, `quotProdSeq_two_mul_eq_six_pow`, `quotProdSeq_twoThreeQuotChoice_injective`, `blockModPartition`, `isMinimalAsymptoticAddBasisOfOrder_blockModPartition`, `alternatingSeq_blockModPartition_minimal`, `factorialSeq_blockModPartition_minimal`, `alternatingSeq_consecutive_minimal_two`, `gAdicSet_powSeq_eq_gadicSet`, `powSeq_two_finite_part_not_minimal` |

## Upstream Mathematical Carriers

All definitions and theorems build on shared canonical infrastructure from `Mathlib` and
`PaperLib`:

- $\mathcal{G}$-adic sequences, quotient bases `Nat.GAdic.quotBase`, digits `Nat.GAdic.digit`,
  lengths `Nat.GAdic.len`, and unique representations from
  `PaperLib.NumberTheory.GAdic.Basic`.
- Asymptotic additive bases `Set.IsAsymptoticAddBasisOfOrder`, minimal asymptotic bases
  `Set.IsMinimalAsymptoticAddBasisOfOrder`, and essential sumsets `Set.essentialSumset` from
  `PaperLib.NumberTheory.AsymptoticBasis.Basic`.
- Fixed-base $g$-adic sets `Nat.gadicSet` and binary non-minimal partition counterexample from
  `PaperLib.NumberTheory.AsymptoticBasis.Radix` and `.Gadic`.

All declarations in `Papers/arxiv_2006_14562/` reside inside `namespace Papers.arxiv_2006_14562`.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2006_14562'
lake exe axioms --module 'Papers.arxiv_2006_14562'
```
