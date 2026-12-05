# Computing Power, Key Length and Cryptanalysis. An Unending Battle?

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, cryptographic reductions,
asymptotic complexity classifications, key-lifetime estimation models, and quantitative tables in
Aristides Dasso, Ana Funes, Daniel Riesco, and Germán Montejano,
*Computing Power, Key Length and Cryptanalysis. An Unending Battle?* (`arXiv:2011.00985v1`),
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Computing Power, Key Length and Cryptanalysis. An Unending Battle?*
- **Author(s)**: Aristides Dasso, Ana Funes, Daniel Riesco, Germán Montejano
- **Copyright**: Copyright © 2020 Aristides Dasso, Ana Funes, Daniel Riesco, Germán Montejano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.00985 (`arXiv:2011.00985v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Upstream Reuse

The preprint analyzes factoring-based public-key security (RSA) by combining:
1. RSA encryption, decryption, and factoring attacks (Sections 1–3, Equations (1) and (3), and the unnumbered Section 2 decryption equation),
2. General Number Field Sieve (GNFS) sub-exponential `L`-notation complexity (Section 3.2, Equation (4)),
3. Moore's law computing-power doubling and combined key-lifetime estimation (Sections 4–6), and
4. Quantitative evaluations across historical RSA benchmarks (Tables 2–8).

Historical survey prose, the empirical Figure 1 plot, Table 1's external literature summary, and
Table 2's raw empirical MIPS-year records carry no standalone theorem obligations beyond the
checked arithmetic ratios.

All cryptographic and complexity-theoretic carriers directly reuse canonical upstream declarations:
- `CslibFrontier.Crypto.Computational.RSATrapdoor`: `Cslib.Crypto.RSAPublicKey`,
  `Cslib.Crypto.RSADesc`, `Cslib.Crypto.rsaEval`, `Cslib.Crypto.rsaInvert`,
  `Cslib.Crypto.rsaInvert_rsaEval`, `Cslib.Crypto.rsaEval_rsaInvert`,
  `Cslib.Crypto.rsaEval_bijective_fin`, `Cslib.Crypto.rsa_pow_mul_modEq`.
- `CslibFrontier.Crypto.Computational.RSAAttacks`:
  `Cslib.Crypto.succProbability_modulusFactoringGame_le_rsaInversionGame`,
  `Cslib.Crypto.RSAOneWay.modulusFactoringHard`,
  `Cslib.Crypto.totientHard_iff_modulusFactoringHard`.
- `Cslib.Foundations.Data.Nat.PolynomialBound`: `Cslib.PolynomiallyBounded`.
- `CslibFrontier.Foundations.Data.Nat.Subexponential`: `Cslib.SubexponentiallyBounded`.
- `Mathlib`: `Nat.Prime`, `Nat.totient`, `ZMod`, `lucas_primality`, `Real.log`, `Real.logb`,
  `Real.exp`, `Asymptotics.IsLittleO`, and `Mathlib.Analysis.Complex.ExponentialBounds`.

## Module Structure

- `Papers/arxiv_2011_00985.lean` — Top-level umbrella re-exporting all modules in
  `namespace Papers.arxiv_2011_00985`.
- `Papers/arxiv_2011_00985/RSACryptosystem.lean` — Jevons' 1874 semiprime factorization
  (`8,616,460,799 = 89,681 × 96,079`), RSA encryption/decryption correctness on `Fin n` and
  `ZMod n`, concrete non-degenerate intended-domain witness `jevonsRSADesc` (`e = 65,537`),
  security-level step scaling `2^b`, deterministic 3-step factoring attack (Eq. (3)), and
  PPT factoring-to-RSA hardness reductions.
- `Papers/arxiv_2011_00985/GNFSComplexity.lean` — `L`-notation `L[n, u, c]`, GNFS effort
  `L[n] = L[n, 1/3, (64/9)^(1/3)]`, sharp rational enclosure `1.922999 < (64/9)^(1/3) < 1.923`,
  boundary regimes (`u = 0` polynomial, `u = 1` exponential), monotonicity, super-polynomial and
  sub-exponential classifications bridged to `Cslib.PolynomiallyBounded` and
  `Cslib.SubexponentiallyBounded`, and strict asymptotic dominance of GNFS over MPQS (`u = 1/2`).
- `Papers/arxiv_2011_00985/KeyLengthModel.lean` — Moore's law factoring-time decay `mooreTime`
  and exact doubling-period inversion `mooreTime_eq_iff_period_eq`, GNFS `effortRatio`,
  `estimatedFactorTime`, `combinedFactorTime`, exact security-threshold criterion
  `combinedFactorTime_ge_iff`, eventual obsolescence of any fixed key length
  (`exists_time_combinedFactorTime_lt`), arbitrary finite-horizon achievability
  (`exists_bitLength_combinedFactorTime_ge`), cubic bit-length growth sufficiency under GNFS
  (`tendsto_combinedFactorTime_cubic_bitLength`), and exponential bit-length lower bounds under
  polynomial-time factoring breakthroughs (`polyTime_breakthrough_forces_exponential_bitLength`).
- `Papers/arxiv_2011_00985/NumericalTables.lean` — Verified numerical bounds for Tables 3, 4, 5,
  6, and 8 strictly under standard Lean axioms, together with compiling disproofs and sharp
  repairs for three arithmetic discrepancies in the source preprint.

## Source Correspondence

| Preprint location (`arXiv:2011.00985v1`) | Main Lean declaration(s) in `Papers.arxiv_2011_00985` |
| :--- | :--- |
| Section 1 (Jevons' number `8,616,460,799`) | `jevonsPrime₁_prime`, `jevonsPrime₂_prime`, `jevons_factorization`, `jevons_unique_nontrivial_factorization`, `jevons_totient` |
| Section 2, Eq. (1) and unnumbered decryption equation (RSA cryptosystem) | `RSAPublicKey`, `RSADesc`, `rsaEncrypt`, `rsaDecrypt`, `rsa_totient_eq`, `rsa_decryption_coprime`, `rsa_decrypt_encrypt`, `rsa_encrypt_decrypt`, `rsa_encrypt_bijective`, `rsa_zmod_decrypt_encrypt`, `rsa_zmod_encrypt_decrypt`, `jevonsRSADesc` |
| Section 3 (Security level `2^b` steps) | `securityLevelSteps`, `securityLevelSteps_succ`, `securityLevelSteps_strictMono` |
| Section 3.2, Eq. (3) (Factoring attack) | `recoverPrivateExponent`, `factoring_attack_recovers_private_key`, `factoring_attack_decrypts`, `factoring_attack_decrypts_zmod`, `rsa_factoring_reduction_prob`, `rsa_oneWay_implies_factoringHard`, `rsa_totientHard_iff_factoringHard` |
| Section 3.2, Eq. (4) (GNFS `L`-notation) | `lNotation`, `gnfsConstant`, `gnfsConstant_bounds`, `gnfsEffort`, `lNotation_zero`, `lNotation_one`, `lNotation_strictMono_n`, `isLittleO_rpow_lNotationBitLength`, `isLittleO_lNotationBitLength_two_rpow`, `not_polynomiallyBounded_gnfsEffortNat`, `subexponentiallyBounded_gnfsEffortNat`, `gnfs_isLittleO_mpqs` |
| Section 4.1 & Table 3 | `table3_rsa512_speedup`, `table3_rsa768_bitlength_ratio`, `table3_rsa768_time_ratio` |
| Section 4.2 & Table 4 (Moore's law) | `mooreTime`, `impliedDoublingPeriod`, `mooreTime_eq_iff_period_eq`, `table4_projected_hours_18m`, `table4_implied_doubling_period` |
| Sections 4.3, 5, 6 & Tables 5, 6, 8 | `effortRatio`, `estimatedFactorTime`, `combinedFactorTime`, `combinedFactorTime_ge_iff`, `exists_time_combinedFactorTime_lt`, `exists_bitLength_combinedFactorTime_ge`, `tendsto_combinedFactorTime_cubic_bitLength`, `polyTime_breakthrough_forces_exponential_bitLength`, `table5_effortRatios_two_pow`, `table6_estimatedTimes_4h`, `table8_oneMinute_rsa1024_gt_14_years`, `table8_oneMinute_rsa2048_gt_16_billion_years` |
| Table 7 & Section 5 (see Formalization Notes) | `table7_row1_2015`..`table7_row3_2018`, `table7_row4_2021_disproof`..`table7_row8_2111_disproof`, `table7_corrected_halving_schedule`, `table7_one_minute_threshold`, `table7_inverse_linear_artifact` |
| Table 2 & Section 3.2 (see Formalization Notes) | `table2_rsa155_extrapolation_disproof` |
| Section 5 (see Formalization Notes) | `section5_year_diff_2039_2018` |

## Formalization Notes

During formalization of `arXiv:2011.00985v1`, three statement/arithmetic discrepancies in the
compiled preprint were identified and verified with explicit Lean 4 counterexamples and sharp
repairs under standard Lean axioms:

1. **Table 7 and Section 5 — Doubling elapsed years instead of incrementing by 1.5 years:**
   Under the stated hypothesis of computing power doubling every `1.5` years starting from
   `240` minutes (`4` hours) for RSA-512 in 2015, the Moore's law factoring time after `t` years is
   `mooreTime 240 (3 / 2) t = 240 * 2^(-(t / 1.5))`. While rows 1–3 (`2015`, `2016.5`, `2018`)
   agree (`table7_row1_2015`, `table7_row2_2016_5`, `table7_row3_2018`), rows 4–8 double the
   cumulative elapsed years (`6, 12, 24, 48, 96`) alongside each halving of factoring time
   (`30, 15, 7.5, 3.75, 1.875` minutes), which obeys an inverse-linear law `t * T = 180`
   (`table7_inverse_linear_artifact`) rather than exponential decay. Under 1.5-year doubling, the
   exact factoring times at elapsed years `6, 12, 24, 48, 96` are `15`, `15 / 16`, `15 / 4096`
   (`≈ 0.00366` min in 2039 rather than `7.5` min), `240 / 2^32`, and `240 / 2^64` minutes
   (`table7_row4_2021_disproof` through `table7_row8_2111_disproof`). The repaired halving schedule
   `240 / 2^k` occurs at elapsed times `1.5 * k` years (`2015` through `2025.5`,
   `table7_corrected_halving_schedule`), reaching `1` minute at
   `1.5 * log₂(240) ∈ (11.86, 11.87)` years (`table7_one_minute_threshold`, late 2026).

2. **Section 3.2 vs. Table 2 — RSA-155 extrapolation ratio:**
   Table 2 lists RSA-155's actual effort as `8,400` MIPS-years and the extrapolations from RSA-140
   and RSA-130 as `16,800` and `33,600` MIPS-years, respectively. Section 3.2 reports these as
   "differences of 33,6 and 2 times respectively with the actual effort taken." While
   `16,800 / 8,400 = 2`, the RSA-130 extrapolation ratio relative to `8,400` is
   `33,600 / 8,400 = 4 ≠ 33.6` (`table2_rsa155_extrapolation_disproof`); the figure `33.6` is
   instead `33,600 / 1,000`, the ratio relative to RSA-130's own `1,000` MIPS-years.

3. **Section 5 — Year difference:**
   The prose states "by the year 2039, just 22 years away (from 2018)", whereas
   `2039 - 2018 = 21 ≠ 22` (`section5_year_diff_2039_2018`).

4. **Table 5, 6, and 8 benchmark calibration note:**
   In Table 5, the preprint evaluates Equation (4) on the specific RSA
   Factoring Challenge moduli (which are slightly below `2^b`) using the rounded constant
   `c = 1.923`. In `NumericalTables.lean`, we prove interval bounds using the exact GNFS constant
   `c = (64 / 9)^(1 / 3)` both at the canonical powers `2^b` and uniformly over every `b`-bit
   modulus `n ∈ [2^(b - 1), 2^b]`, confirming the paper's key thresholds (`> 14` years for
   RSA-1024 and `> 16` billion years for every 2048-bit modulus when RSA-512 takes 1 minute).
