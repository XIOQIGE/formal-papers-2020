# Formalization of *A short proof of Spectral Sequences of Filtered Complexes* (`arXiv:2002.06394v1`)

## Formalization Notes

Two minor typographical transpositions appear in the compiled LaTeX source of Rui Xiong, *A short proof of Spectral Sequences of Filtered Complexes* (`arXiv:2002.06394v1`):

1. **Transposed right-hand sides for $Z_{pq}^0$ and $B_{pq}^0$ (Section 5, lines 227 and 233 of `On_the_proof_of_Spectral_Sequences_of_Filtered_Complex.tex`)**:
   - In Section 5, the two displayed chains write
     $$Z_{pq}^0 = F_{p-1} C_{p+q} + F_p K_{p+q} \cap F_p C_{p+q} = F_{p-1} C_{p+q}$$
     and
     $$B_{pq}^0 = F_{p-1} C_{p+q} + F_{p-1} I_{p+q} \cap F_p C_{p+q} = F_p C_{p+q},$$
     whereas the very next line (line 236) states the intended conclusion
     $$E_{pq}^0 = \frac{Z_{pq}^0}{B_{pq}^0} = \frac{F_p C_{p+q}}{F_{p-1} C_{p+q}}.$$
   - Because $F_p C_{p+q} \subseteq d^{-1}(F_p C_{p+q-1}) = F_p K_{p+q}$ and $d(F_{p-1} C_{p+q+1}) = F_{p-1} I_{p+q} \subseteq F_{p-1} C_{p+q} \subseteq F_p C_{p+q}$, the right-hand sides of the two intermediate equations are transposed: the true identities are $Z_{pq}^0 = F_p C_{p+q}$ and $B_{pq}^0 = F_{p-1} C_{p+q}$.
   - **Formalization**: `FilteredChainComplex.ZPage_zero_eq` and `FilteredChainComplex.BPage_zero_eq` in `Papers/arxiv_2002_06394/Convergence.lean` prove the true identities $Z_{pq}^0 = F_p C_{p+q}$ and $B_{pq}^0 = F_{p-1} C_{p+q}$, and `FilteredChainComplex.section5_swapped_rhs_counterexample` exhibits a concrete filtered chain complex (`twoStepContractibleFilteredComplex` at $(p, q) = (0, 0)$) where $Z_{0,0}^0 \neq F_{-1} C_0$ and $B_{0,0}^0 \neq F_0 C_0$.

2. **Transposed lattice labels in the dual butterfly Hasse diagram (Section 6, lines 310 and 313 of `On_the_proof_of_Spectral_Sequences_of_Filtered_Complex.tex`)**:
   - In the second Hasse diagram of Section 6 (immediately following Theorem 9 ), the middle node is drawn as $(B \cap C) + (A \cap D)$ above $A + C$ and the bottom node as $B \cap D$ below $A + C \cap B$ and $C + A \cap D$.
   - Under the hypotheses $A \subseteq B$ and $C \subseteq D$, we have $(B \cap C) + (A \cap D) \subseteq A + C \cap B \subseteq A + C$, whereas $(B \cap C) + (A \cap D) \subseteq B \cap D \subseteq A + D \cap B \subseteq (A + D) \cap (B + C)$; thus the labels $(B \cap C) + (A \cap D)$ and $B \cap D$ are vertically transposed in that diagram.
   - **Formalization**: `dual_butterfly_lattice_inclusions` in `Papers/arxiv_2002_06394/Butterfly.lean` formalizes the exact inclusion relations among all eight nodes of the dual butterfly diagram.

## Source & Attribution

- **Title**: *A short proof of Spectral Sequences of Filtered Complexes*
- **Author(s)**: Rui Xiong
- **Copyright**: Copyright © 2020 Rui Xiong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.06394 (`arXiv:2002.06394v1`); arXiv math.RA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of every mathematical definition, lemma, proposition, and theorem in Sections 1–6 of Rui Xiong, *A short proof of Spectral Sequences of Filtered Complexes* (`arXiv:2002.06394v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Following the source paper, the formalization develops the spectral sequence of an increasing `ℤ`-indexed filtration on a homological chain complex of `R`-modules over an associative ring `R` purely via submodule lattice identities and functorial Zassenhaus butterfly isomorphisms, avoiding element-by-element diagram chasing.

## Module Map

- `Papers/arxiv_2002_06394.lean`: Root module re-exporting all submodules below.
- `Papers/arxiv_2002_06394/Butterfly.lean` (Sections 1, 2, and 6):
  - `modular_law`: Lemma 1, `(A ⊔ B) ⊓ C = A ⊔ (B ⊓ C)` for `A ≤ C`.
  - `iSup_sup_inf_of_directed`, `iInf_sup_inf_of_exists_eq_iInf`, `iInf_sup_inf_of_exists_le`: Lemma 2, exchange of directed suprema and bounded-below infima with `A ⊔ (· ⊓ B)`.
  - `butterflyEquiv`: Lemma 3, Zassenhaus' butterfly isomorphism `(A ⊔ (D ⊓ B)) / (A ⊔ (C ⊓ B)) ≃ₗ[R] (C ⊔ (B ⊓ D)) / (C ⊔ (A ⊓ D))`.
  - `functorialButterfly`, `functorialButterfly_surjective`, `functorialButterfly_injective`, `adjointButterflyEquiv`: Section 2 functoriality, Lemma 5, Lemma 6, and Theorem 7.
  - `extendedButterflyEquiv₁`, `extendedButterflyEquiv₂`, `extendedButterflyEquiv₃`, `extendedButterflyEquiv_comp`: Section 6 Theorem 9, four-term extended Zassenhaus butterfly isomorphisms and lattice inclusion diagrams.
- `Papers/arxiv_2002_06394/SpectralSequence.lean` (Section 3):
  - `FilteredChainComplex`: chain complex `C_•` in `ModuleCat R` equipped with an increasing `ℤ`-indexed filtration `F_p C_n` preserved by the differential.
  - `ZPage`, `BPage`, `ZInfty`, `BInfty`, `EPage`, `EInfty`: page submodules `Z_{pq}^r`, `B_{pq}^r`, limit submodules `Z_{pq}^∞`, `B_{pq}^∞`, page terms `E_{pq}^r = Z_{pq}^r / B_{pq}^r`, and `E_{pq}^∞ = Z_{pq}^∞ / B_{pq}^∞`.
  - `zQuotEquivBQuot`: canonical isomorphism `Z_{pq}^r / Z_{pq}^{r+1} ≃ₗ[R] B_{p-r, q+r-1}^{r+1} / B_{p-r, q+r-1}^r`.
  - `dPage`, `dPage_comp_dPage`, `ker_dPage`, `range_dPageIn`, `pageHomologyEquiv`: page differentials `d_{pq}^r : E_{pq}^r →ₗ[R] E_{p-r, q+r-1}^r`, `d^r ∘ d^r = 0`, `ker d^r = Z_{pq}^{r+1} / B_{pq}^r`, `im d^r = B_{pq}^{r+1} / B_{pq}^r`, and `ker d^r / im d^r ≃ₗ[R] E_{pq}^{r+1}`.
- `Papers/arxiv_2002_06394/Convergence.lean` (Sections 4 and 5):
  - `IsExhaustive`, `IsBoundedBelow`: exhaustiveness (`⋃_p F_p C_n = C_n`) and boundedness below (`F_{p₀} C_n = 0` for `p₀ ≪ 0`) of a filtration.
  - `filHomology`, `homologyFil`, `homologyQuotEquivComplexHomology`: induced filtration `F_p H_n = im d + (F_p C_n ⊓ ker d)` on homology `H_n(C_•)`.
  - `eInftyEquivGradedHomology`, `eInftyEquivGradedHomologyQuot`: Theorem 8, `E_{pq}^∞ ≃ₗ[R] F_p H_{p+q} / F_{p-1} H_{p+q}`.
  - `iSup_filHomology_eq_ker`, `iInf_filHomology_eq_range`: exhaustiveness (`⋃_p F_p H_n = ker d`) and boundedness below (`⋂_p F_p H_n = im d`) of the induced homology filtration.
  - `ZPage_zero_eq`, `BPage_zero_eq`, `ePageZeroEquiv`, `dPageZero_comm`: Section 5 identifications `Z_{pq}^0 = F_p C_{p+q}`, `B_{pq}^0 = F_{p-1} C_{p+q}`, `E_{pq}^0 ≃ₗ[R] F_p C_{p+q} / F_{p-1} C_{p+q}`, and agreement of `d_{pq}^0` with the differential induced by `d`.
  - `twoStepContractibleFilteredComplex`: concrete non-degenerate filtered chain complex over `ℤ` verifying all standing hypotheses and convergence.

## Scope

- Every mathematical statement and proof in Sections 1–6 of `arXiv:2002.06394v1` (Section 7 contains only historical remarks) is formalized inside `namespace Papers.arxiv_2002_06394` and checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Two minor typographical label transpositions in `arXiv:2002.06394v1` (in Section 5 and Section 6) are documented in `## Formalization Notes`.
