# A General Conditional BER Expression of Rectangular QAM in the Presence of Phase Noise

Lean 4 formalization of **Thanh V. Pham, Thang V. Nguyen, and Anh T. Pham**, *"A General Conditional BER Expression of Rectangular QAM in the Presence of Phase Noise"*, `arXiv:2012.03422v1` (2020).

## Overview & Verification Scope

This formalization covers the mathematical definitions, constructions, lemmas, propositions, and main closed-form bit-error rate (BER) theorems of `arXiv:2012.03422v1` inside `namespace Papers.arxiv_2012_03422`. Every theorem is proved unconditionally with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Numerical Monte Carlo simulation plots in Section IV (Figures 3–4) compare the paper's analytical formulas against empirical simulation curves and are outside the mathematical theorem-proving scope.

## Module Map

| Module | Paper Equations / Results | Key Declarations (`Papers.arxiv_2012_03422`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2012_03422/GrayCode.lean` | Section II-A, Proposition 1, Eq. (4) | `brgcCodeword`, `brgcSequence`, `bitSequence`, `bitSequenceList`, `bitSequence_apply_of_two_le`, `bitSequenceList_eq` |
| `Papers/arxiv_2012_03422/GaussianErrorProb.lean` | Section II-B / Section III, Eqs. (13), (24)–(26) | `erfcEReal`, `erealShiftScale`, `psi`, `inScaledIco`, `gaussianReal_Iio_eq_erfc`, `gaussianReal_Ici_eq_erfc`, `gaussianReal_interval_eq_erfcEReal` |
| `Papers/arxiv_2012_03422/PamDecisionRegions.lean` | Section II-B, Eqs. (1)–(3), (5)–(12), (14)–(17) | `pamLevel`, `pamHalfDist`, `pam_avgSymbolEnergy`, `deltaEReal`, `inBitOneRegion`, `inBitZeroRegion`, `bitOnePos`, `bitZeroPos`, `inBitOneRegion_iff_not_inBitZeroRegion`, `bitOnePos_eq_filter_pamLevel`, `bitZeroPos_eq_filter_pamLevel` |
| `Papers/arxiv_2012_03422/PamBer.lean` | Section II-B, Eq. (13) | `pamNoiseMeasure`, `pamReceived`, `pamBitErrorEvent`, `pamBitBerContribution`, `pamBer`, `pamBitBerClosedForm`, `pamBitBerContribution_eq_closedForm`, `pamBer_eq_closedForm`, `pamBer_one_eq` |
| `Papers/arxiv_2012_03422/QamPhaseNoiseBer.lean` | Section III, Eqs. (18)–(25) | `qamHalfDist`, `qam_avgSymbolEnergy`, `qam_passband_demod_identity`, `qamReceivedI`, `qamReceivedQ`, `qamConditionalBer`, `qamIBitClosedForm`, `qamQBitClosedForm`, `qamConditionalBerClosedForm`, `qamIBitBerContribution_eq_closedForm`, `qamQBitBerContribution_eq_closedForm`, `qamConditionalBer_eq_closedForm`, `squareQamConditionalBer_zero_eq_pamBer`, `qamConditionalBer_two_two` |
| `Papers/arxiv_2012_03422.lean` | Root umbrella | Re-exports all five modules above |

## Source & Attribution

- **Title**: *A General Conditional BER Expression of Rectangular QAM in the Presence of Phase Noise*
- **Author(s)**: Thanh V. Pham, Thang V. Nguyen, Anh T. Pham
- **Copyright**: Copyright © 2020 Thanh V. Pham, Thang V. Nguyen, Anh T. Pham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.03422 (`arXiv:2012.03422v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
