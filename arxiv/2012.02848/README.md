# Deterministic Random Number Generator Attack against the Kirchhoff-Law-Johnson-Noise Secure Key Exchange Protocol

Lean 4 (`v4.36.0`) formalization of the Kirchhoff-Law-Johnson-Noise (KLJN) protocol model, ideal
Gaussian security, deterministic bilateral and unilateral random number generator (RNG) attacks,
and geometric waiting-time analysis from Christiana Chamon, Shahriar Ferdous, and Laszlo Kish
(`arXiv:2012.02848`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Deterministic Random Number Generator Attack against the Kirchhoff-Law-Johnson-Noise Secure Key Exchange Protocol*
- **Author(s)**: Christiana Chamon, Shahriar Ferdous, Laszlo Kish
- **Copyright**: Copyright © 2020 Christiana Chamon, Shahriar Ferdous, Laszlo Kish (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.02848 (`arXiv:2012.02848`); DOI: https://doi.org/10.1142/S0219477521500462
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2012_02848` and are re-exported by
`Papers/arxiv_2012_02848.lean`.

- **`Papers/arxiv_2012_02848/Defs.lean`** — Binary resistor selection (`ResistorChoice`),
  physical KLJN circuit parameters (`KLJNCircuit`), thermal noise generators
  (`KLJNNoiseGenerators`), Kirchhoff wire current Eq. (4) (`wireCurrent`), wire voltage Eq. (3)
  (`wireVoltage`), parallel resistance Eq. (6) (`parallelResistance`), Johnson mean-square wire
  voltage Eq. (5) (`johnsonMeanSquareVoltage`), secure/insecure state predicates
  (`IsSecureState`, `IsInsecureState`), and the Fig. 4 physical circuit (`fig4Circuit`).
- **`Papers/arxiv_2012_02848/KLJNSecurity.lean`** — Symmetric-key encryption/decryption
  Eqs. (1)–(2) and One-Time Pad perfect secrecy via `Cslib.Crypto.Protocols.PerfectSecrecy`, the
  three mean-square wire voltage levels (Fig. 3), honest-party decoding, first-principles
  probabilistic derivation of Johnson's formula Eq. (5) and thermal equilibrium
  ($\mathrm{Cov}(U_{\mathrm{w}}, I_{\mathrm{w}}) = 0$), and unconditional Gaussian security
  (`idealKLJN_jointLaw_high_low_eq_low_high`) via `Mathlib.Probability.Distributions.Gaussian`.
- **`Papers/arxiv_2012_02848/Attacks.lean`** — Bilateral parameter knowledge attack
  (Section II.A: flat-line correct waveform vs. divergent spikes on the incorrect waveform, exact
  accidental ratio coincidence condition, labeled and unlabeled recovery of $R_{\mathrm{B}}$,
  recovery of $R_{\mathrm{A}}$ via Eq. (4), and full instantaneous recovery
  `bilateralAttack_recovers_key`), unilateral parameter knowledge attack (Section II.B:
  instantaneous impossibility without Alice's RNG `unilateral_cannot_solve_rA_instantaneously`,
  and full BEP recovery `unilateralAttack_recovers_key` via Eqs. (3), (5), and (6)), plus a
  non-degenerate physical witness on `fig4Circuit` (`fig4_attack_witness`).
- **`Papers/arxiv_2012_02848/Timing.lean`** — Waiting/verification time analysis (Section II.C,
  Eqs. (7)–(10)): single-step uniform collision probability $p_0 = 1/2^\Delta$ and $n$-step match
  probability $p = p_0^n$ via `Cslib.Probability.PMF` and `CslibFrontier.Probability.Collision`,
  Cauchy–Schwarz uniformity optimality, target-hitting bound $\le 1/2^\Delta$, geometric
  waiting-time survival probability and expectation $1/(2^\Delta - 1)$ via
  `Mathlib.Probability.Distributions.Geometric`, Nyquist autocorrelation time
  $\tau = 1/(2\Delta f_{\mathrm{B}})$, continuous-time exponential decay
  $p_0^{t/\tau} \to 0$, explicit waiting-time threshold guarantee, and a concrete Fig. 4 witness
  (`fig4_timing_witness`).

## Source-to-Lean Correspondence (`main.tex`)

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2012_02848.*`) |
| :--- | :--- |
| §I.A, Eqs. (1)–(2) (, , `main.tex:75-85`) | `SymmetricEncryptionScheme`, `symmetricCipher_dec_enc`, `oneTimePad`, `oneTimePad_perfectlySecret`, `perfectlySecret_keySpace_ge` |
| §I.B, Eq. (3) (, `main.tex:103-105`) | `wireVoltage`, `wireVoltage_eq_bob`, `wireVoltage_eq_weighted_avg`, `wireVoltage_eq_alice` |
| §I.B, Eq. (4) (, `main.tex:107-109`) | `wireCurrent`, `wireCurrent_eq`, `wireCurrent_mul_add`, `wireCurrent_eq_zero_iff` |
| §I.B, Eq. (5) (, `main.tex:113-115`) | `johnsonMeanSquareVoltage`, `variance_wireVoltage_eq_johnson`, `wireVoltage_second_moment_eq_johnson`, `parallelResistance_of_johnsonMeanSquareVoltage` |
| §I.B, Eq. (6) (, `main.tex:119-121`) | `parallelResistance`, `parallelResistance_comm`, `parallelResistance_inv`, `recover_rA_from_parallelResistance`, `recover_rB_from_parallelResistance` |
| §I.B, Fig. 3 three voltage levels & ideal security (`main.tex:125-135`) | `stateMeanSquareVoltage_strict_order`, `card_image_stateMeanSquareVoltage`, `stateMeanSquareVoltage_eq_low_low_iff`, `stateMeanSquareVoltage_eq_high_high_iff`, `stateMeanSquareVoltage_eq_middle_iff`, `stateMeanSquareVoltage_injective_given_bob`, `bob_recovers_alice_resistance_from_meanSquareVoltage`, `covariance_wireVoltage_wireCurrent_eq_zero`, `indepFun_wireVoltage_wireCurrent`, `idealKLJN_jointLaw_high_low_eq_low_high`, `idealKLJN_gaussian_witness` |
| §II.A, Bilateral attack & Fig. 4 (, , `main.tex:150-162`) | `bobCandidateResistance`, `bobCandidateResistance_correct`, `bobCandidateResistance_wrong`, `bobCandidateResistance_wrong_divergent_spikes`, `bobCandidateResistance_eq_expected_iff`, `bobCandidateResistance_unlabeled_flat_line_recovery`, `aliceCandidateResistance`, `aliceCandidateResistance_correct`, `aliceCandidateResistance_wrong`, `aliceCandidateResistance_eq_expected_iff`, `bilateralAttack_recovers_key`, `bilateralAttack_recovers_key_over_set`, `fig4Circuit`, `fig4_attack_witness` |
| §II.B, Unilateral attack (, `main.tex:164-167`) | `unilateral_cannot_solve_rA_instantaneously`, `unilateralAliceResistance`, `unilateralAliceResistance_correct`, `unilateralAttack_recovers_key` |
| §II.C, Eq. (7) (, `main.tex:170-176`) | `singleStepMatchProb`, `uniformBitstring_collisionProbability`, `uniformBitstring_independent_eq_prob`, `singleStepMatchProb_le_collisionProbability`, `uniformBitstring_target_hit_le` |
| §II.C, Eq. (8) (, `main.tex:178-183`) | `uniformBitstring_multiStep_collisionProbability`, `uniformBitstring_multiStep_eq_prob`, `distinguishProb`, `geometricWaiting_singleton_prob`, `geometricWaiting_tail_eq_pow`, `geometricWaiting_expectation`, `tendsto_multiStepMatchProb_zero` |
| §II.C, Eqs. (9)–(10) (, , `main.tex:184-196`) | `nyquistAutocorrTime`, `div_nyquistAutocorrTime`, `continuousMatchProb`, `continuousMatchProb_eq_two_rpow`, `continuousMatchProb_nyquist`, `continuousMatchProb_nat_mul`, `continuousMatchProb_strictAnti_time`, `tendsto_continuousMatchProb_zero`, `continuousMatchProb_le_eps`, `fig4_timing_witness` |

## Upstream Libraries Reused

- **`Cslib`**: `Cslib.Crypto.Protocols.PerfectSecrecy.{EncScheme, otp, otp_perfectlySecret}`,
  `Cslib.Probability.PMF.uniformOfFintype`.
- **`CslibFrontier`**: `Cslib.Probability.PMF.{collisionProbability, collisionProbability_uniform,
  collisionProbability_eq_probability, collisionProbability_eq_sum}`.
- **`Mathlib`**: `ProbabilityTheory.{gaussianReal, HasGaussianLaw, HasLaw, IndepFun, variance,
  covariance, geometricMeasure}`.

## Formalization Notes

- The source paper (`arXiv:2012.02848`) presents its theoretical results in physics/cryptography
  prose and display equations (1)–(10) without formal theorem environments. Each prose derivation
  and equation is formalized as a precise Lean theorem with explicit domain hypotheses
  ($0 < R_{\mathrm{L}} < R_{\mathrm{H}}$, $k, T_{\mathrm{eff}}, \Delta f_{\mathrm{B}} > 0$,
  $I_{\mathrm{w}}(t) \ne 0$, and $\Delta \ge 1$ where strict decay or nonzero distinguishing
  probability is asserted).
- In Section II.A–II.C (`main.tex:152,170`), the paper notes that an instant can fail to resolve
  a candidate waveform when the noises match or yield an accidental voltage-to-current ratio
  equal to $R_{\mathrm{H}}$ or $R_{\mathrm{L}}$. The formalization characterizes this exact
  coincidence locus (`bobCandidateResistance_wrong_eq_expected_iff`,
  `aliceCandidateResistance_wrong_eq_expected_iff`), proves indistinguishability when
  $U_{\mathrm{A}}(t) = U_{\mathrm{B}}(t)$ (`wireObservables_indistinguishable_of_equal_noises`),
  proves unlabeled flat-line recovery when the incorrect waveform varies across two samples
  (`bobCandidateResistance_unlabeled_flat_line_recovery`), and bounds the single-step accidental
  target-hitting probability by $1 / 2^\Delta$ (`uniformBitstring_target_hit_le`).
- In Section II.C (`main.tex:178-196`), Eq. (8) $p = p_0^n$ is formalized both as the exact
  $n$-step collision probability of independent uniform $\Delta$-bit RNG sequences and as the
  survival probability `(geometricMeasure (distinguishProb Δ)).real (Set.Ici n)` of the geometric
  waiting-time distribution; the Nyquist approximation $\tau \approx 1/(2\Delta f_{\mathrm{B}})$
  is formalized using the exact Nyquist relation $\tau = 1/(2\Delta f_{\mathrm{B}})$.
