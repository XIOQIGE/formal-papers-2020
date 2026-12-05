# Nondeterministic and Randomized Boolean Hierarchies in Communication Complexity

Lean 4 formalization of *Nondeterministic and Randomized Boolean Hierarchies in Communication
Complexity* (Toniann Pitassi, Morgan Shirley, and Thomas Watson, LIPIcs ICALP 2020, Article 92).
Every definition, lemma, theorem, and corollary of the paper is proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
megatheorem axioms.

## Source & Attribution

- **Title**: *Nondeterministic and Randomized Boolean Hierarchies in Communication Complexity*
- **Author(s)**: Toniann Pitassi, Morgan Shirley, and Thomas Watson
- **Copyright**: Copyright © Toniann Pitassi, Morgan Shirley, and Thomas Watson (retained under CC BY 3.0).
- **Source**: `lipics-icalp-2020-92`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.92; LIPIcs ICALP 2020
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All declarations live in `namespace Papers.lipics_icalp_2020_92`, building directly on canonical
upstream definitions from `Mathlib`, `Cslib`, and `CslibFrontier`:

- Communication protocols and public-coin randomized protocols:
  `Cslib.Communication.Protocol`, `Cslib.Communication.PublicCoin`.
- Decision trees and propositional DNFs:
  `Cslib.DecisionTree`, `Cslib.Logic.PL.Term`, `Cslib.Logic.PL.DNF`.
- Index-gadget lifting infrastructure:
  `Cslib.Communication.Lifting.ind`, `Cslib.Communication.Lifting.ofDecisionTree`,
  `Cslib.Communication.Lifting.IsDense`, `Cslib.Communication.Lifting.exists_forall_eq_of_isDense`,
  `Cslib.Communication.Lifting.exists_max_violates_or_empty`, `Cslib.Communication.Lifting.SimState`,
  `Cslib.Communication.Lifting.SimState.Good`.

### Module Overview

| Module | Contents |
| :--- | :--- |
| [Models.lean](Papers/lipics_icalp_2020_92/Models.lean) | Base models (`NP^cc`, `NP^dt`, `RP^cc`, `RP^dt`, `Δ_q`, `⊕_q`, `NP(q)`, `RP(q)`), complexities, and semantic API lemmas (Defs 5–7). |
| [Defs.lean](Papers/lipics_icalp_2020_92/Defs.lean) | Parallel/single-oracle models (`P_‖^{C[q]}`, `P^{C(q)[1]}`), decision lists (`DL`, `DL(q)`), total and partial classes (Defs 9–10, 15–18). |
| [Monotone.lean](Papers/lipics_icalp_2020_92/Monotone.lean) | Monotone Boolean functions, mind-change characterization, and one-sided-error amplification for `NP` and `RP` in communication and query complexity. |
| [Hierarchy.lean](Papers/lipics_icalp_2020_92/Hierarchy.lean) | Parity-form equivalence (Lemma 8), single-oracle equivalence `P_‖^{C[q]} = Θ(P^{C(q)[1]})` (Lemma 11), and alternating decision-list equivalence `DL(q) = Θ(NP(q))` (Lemma 19). |
| [Inclusions.lean](Papers/lipics_icalp_2020_92/Inclusions.lean) | Quantitative and asymptotic inclusions of Figure 1 for both total and partial functions. |
| [TotalCollapse.lean](Papers/lipics_icalp_2020_92/TotalCollapse.lean) | Disjoint rectangle-cover separation and total-function collapse `P_‖^{C[q]cc} = C(q+1)^cc ∩ coC(q+1)^cc` (Theorem 2). |
| [Theorem1.lean](Papers/lipics_icalp_2020_92/Theorem1.lean) | Bipartite common-neighbors lemma (Lemma 12), `coRP(q)^cc ⊈ NP(q)^cc` for total functions via `¬(⊕_q NonEq)` (Theorem 1), and total-hierarchy strictness corollaries. |
| [Lifting.lean](Papers/lipics_icalp_2020_92/Lifting.lean) | Full-range lemma (Lemma 20), density restoration (Lemma 21), Algorithm 1 simulation (Lemma 22), and `NP(q)` query-to-communication lifting (Theorem 4.(i)). |
| [LiftingPPar.lean](Papers/lipics_icalp_2020_92/LiftingPPar.lean) | Leaf-preserving Raz–McKenzie simulation combined with Algorithm 1 for `P_‖^{NP[q]}` lifting (Theorem 4.(ii)) and combined Theorem 4. |
| [GapOr.lean](Papers/lipics_icalp_2020_92/GapOr.lean) | `⊕_q GapOR` (Definition 13), `NP(q)^dt(¬(⊕_q GapOR)) = Ω_q(n)` (Lemma 14), and easy-direction `RP(q)` lifting. |
| [Theorem3.lean](Papers/lipics_icalp_2020_92/Theorem3.lean) | `Which ⊕_{q+1} GapOR`, `RP(q+1)^cc ∩ coRP(q+1)^cc ⊈ P_‖^{NP[q]cc}` for partial functions via `Which ⊕_{q+1} GapOR ∘ g^N` (Theorem 3), partial-hierarchy strictness corollaries, and non-vacuity witnesses. |

## Theorem-to-Declaration Mapping

| Paper Result | Lean Declaration (`Papers.lipics_icalp_2020_92.*`) | Module |
| :--- | :--- | :--- |
| Definition 5 (`Δ_q`, `⊕_q`) | `delta`, `parityVec` | `Models.lean` |
| Definitions 6–7 (`NP(q)`, `RP(q)`) | `NPqCc`, `NPqDt`, `RPqCc`, `RPqDt`, `npqCcComplexity`, `rpqCcComplexity`, `npqDtComplexity`, `rpqDtComplexity` | `Models.lean` |
| Definitions 9–10 (`P_‖^{C[q]}`) | `PParNPcc`, `PParRPcc`, `PParNPdt`, `PParRPdt`, `pParNpCcComplexity`, `pParRpCcComplexity`, `pParNpDtComplexity`, `pParRpDtComplexity` | `Defs.lean` |
| Definitions 15–18 (`DL`, `DL(q)`) | `RectDL`, `ConjDL`, `AltRectDL`, `AltConjDL`, `dlCcComplexity`, `dlDtComplexity`, `dlqCcComplexity`, `dlqDtComplexity` | `Defs.lean` |
| Lemma 8 (Parity equivalence) | `lemma8_npCc`, `lemma8_npDt`, `lemma8_rpCc`, `lemma8_rpDt` | `Hierarchy.lean` |
| Lemma 11 (`P_‖^{C[q]} = Θ(P^{C(q)[1]})`) | `lemma11_npCc`, `lemma11_rpCc`, `lemma11_npDt`, `lemma11_rpDt` | `Hierarchy.lean` |
| Lemma 19 (`DL(q) = Θ(NP(q))`) | `lemma19_cc`, `lemma19_dt`, `dlq_cc_partial_eq_np_cc_partial`, `dlq_dt_partial_eq_npq_dt_partial` | `Hierarchy.lean` |
| Figure 1 inclusions | `RP_cc_total_subset_NP_cc_total`, `NP_cc_total_subset_PPar`, `PPar_NP_cc_total_subset_NP_succ`, `RP_cc_partial_subset_NP_cc_partial`, `PPar_NP_cc_partial_subset_NP_succ`, etc. | `Inclusions.lean` |
| Theorem 2 (Total collapse) | `theorem2_np`, `theorem2_rp`, `theorem2` | `TotalCollapse.lean` |
| Lemma 12 (Common neighbors) | `lemma12_bipartite_common_neighbors` | `Theorem1.lean` |
| Theorem 1 (`coRP(q)^cc ⊈ NP(q)^cc` total) | `theorem1`, `npqCcComplexity_neg_parityNonEq_lb`, `theorem1Family` | `Theorem1.lean` |
| Total-hierarchy strictness | `coNP_cc_total_not_subset_NP`, `coRP_cc_total_not_subset_RP`, `NP_cc_total_ssubset_PPar`, `RP_cc_total_ssubset_PPar`, `PPar_NP_cc_total_ssubset_NP_succ`, `PPar_RP_cc_total_ssubset_RP_succ` | `Theorem1.lean` |
| Lemma 20 (Full range) | `lemma20_fullRange_on`, `lemma20_fullRange` | `Lifting.lean` |
| Lemma 21 (Density restoration) | `lemma21_density_restoration_on`, `lemma21_density_restoration` | `Lifting.lean` |
| Lemma 22 (Algorithm 1 simulation) | `lemma22_simulation_on`, `lemma22_simulation` | `Lifting.lean` |
| Theorem 4.(i) (`NP(q)` lifting) | `theorem4_i`, `dlqDtComplexity_mul_log_le_dlqCcComplexity`, `npqCcComplexity_lift_le` | `Lifting.lean` |
| Theorem 4.(ii) (`P_‖^{NP[q]}` lifting) | `theorem4_ii`, `theorem4`, `pOneNpqDtComplexity_mul_log_le_pOneNpqCcComplexity`, `pParNpCcComplexity_lift_le` | `LiftingPPar.lean` |
| Definition 13 (`⊕_q GapOR`) | `gapOr`, `parityGapOr`, `rpDtComplexity_gapOr_le_one`, `rpqDtComplexity_parityGapOr_le` | `GapOr.lean` |
| Lemma 14 (`NP(q)^dt(¬(⊕_q GapOR)) = Ω(n)`) | `lemma14_neg_parityGapOr_lb` | `GapOr.lean` |
| Theorem 3 (`RP(q+1)^cc ∩ coRP(q+1)^cc ⊈ P_‖^{NP[q]cc}` partial) | `theorem3`, `whichParityGapOr`, `theorem3Family`, `pParNpCcComplexity_lift_whichParityGapOr_lb` | `Theorem3.lean` |
| Partial-hierarchy strictness | `PPar_NP_cc_partial_ssubset_inter_succ`, `PPar_RP_cc_partial_ssubset_inter_succ`, `PPar_NP_cc_partial_ssubset_NP_succ`, `PPar_RP_cc_partial_ssubset_RP_succ` | `Theorem3.lean` |
| Model non-vacuity witnesses | `nonvacuity_total_models`, `nonvacuity_partial_models` | `Theorem3.lean` |
