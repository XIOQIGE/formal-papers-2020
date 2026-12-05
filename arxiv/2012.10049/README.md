# Privacy Enhanced DigiLocker using Ciphertext-Policy Attribute-Based Encryption

Lean 4 formalization of Puneet Bakshi and Sukumar Nandi, *Privacy Enhanced DigiLocker using
Ciphertext-Policy Attribute-Based Encryption* (`arXiv:2012.10049`), proved under standard Lean
axioms with zero `sorry`.

## Source & Attribution

- **Title**: *Privacy Enhanced DigiLocker using Ciphertext-Policy Attribute-Based Encryption*
- **Author(s)**: Puneet Bakshi, Sukumar Nandi
- **Copyright**: Copyright © 2020 Puneet Bakshi, Sukumar Nandi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.10049 (`arXiv:2012.10049`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper proposes a two-party precomputed-token Ciphertext-Policy Attribute-Based Encryption
(CP-ABE) scheme for DigiLocker e-documents (building on the Bethencourt–Sahai–Waters construction),
in which a subscriber and an issuer cooperatively generate reusable partial encryption tokens
`CTtok_{S_{iv}}` and `CTtok_{I_{iv}}`, combine them into `CTtok_{iv}`, re-randomize the combined
token per document to encrypt a symmetric document key `SK_{ivw}`, and prove IND-sAtt-CPA security
under the Decision Bilinear Diffie–Hellman (DBDH) assumption.

All definitions and proofs live in `namespace Papers.arxiv_2012_10049` and reuse canonical
cryptographic abstractions from `Mathlib`, `Cslib`, and `CslibFrontier`:

- **Pairing groups & DBDH (`CslibFrontier.Crypto.Computational.Pairing`,
  `CslibFrontier.Crypto.Computational.Pairing.Assumptions`)**: `Cslib.Crypto.PairingGroupFamily`,
  `Cslib.Crypto.PrimeOrderGroupFamily`, `Cslib.Crypto.dbdhRealExperiment`,
  `Cslib.Crypto.dbdhRandomExperiment`, `Cslib.Crypto.dbdhAdvantage`, and
  `Cslib.Crypto.PairingGroupFamily.DecisionBDH`.
- **Shamir secret sharing (`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear`,
  `.Interpolation`)**: `Cslib.Crypto.Shamir.Polynomial.sharingPolynomial`, `lagrangeWeightAtZero`,
  `reconstruct_sharingPolynomial_eq_secret`, and `reconstruct_eq_sum_lagrangeWeightAtZero`.
- **Symmetric hybrid cipher, games & probabilistic oracles
  (`CslibFrontier.Crypto.Computational.Encryption.Cipher`, `CslibFrontier.Crypto.Game`,
  `CslibFrontier.Crypto.Negligible.Basic`, `CslibFrontier.Languages.Probabilistic.Oracle`,
  `.Simulation`, `CslibFrontier.Probability.PMF.Uniform`)**: `Cslib.Crypto.Cipher`,
  `Cslib.Crypto.Cipher.Correct`, `Cslib.Crypto.Game`, `Cslib.Crypto.Negligible`,
  `Cslib.Languages.Probabilistic.ProbComp`, `Cslib.Languages.Probabilistic.ProbOracleComp`, and
  `Cslib.Probability.PMF.uniformOfFintype`.

Every mathematical claim of the paper is formalized, together with compiling counterexamples and
sharp repairs for four technical discrepancies verified in `main.tex`
(detailed in `## Formalization Notes` below).

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2012_10049.lean` | Public umbrella re-exporting all four paper modules. |
| `Papers/arxiv_2012_10049/AccessTree.lean` | Threshold access trees (`AccessTree`), two-party policies (`PolicyTree`), top-down Shamir sharing (`encPartialShares`), linearity/re-randomization lemmas, and bottom-up Lagrange reconstruction (`reconstructTree`). |
| `Papers/arxiv_2012_10049/Scheme.lean` | Symmetric prime-order bilinear pairings (`SymmetricPairing`), Setup, cooperative Token Generation, repaired and literal Encryption, Key Generation, hybrid CP-ABE Decryption, full correctness and key-redundancy proofs, and Section 5 discrepancy counterexamples. |
| `Papers/arxiv_2012_10049/SecurityDiscrepancies.lean` | Pairing-test distinguisher for the literal Section 6 simulator key (`(p - 2) / p` advantage), literal challenge-ciphertext counterexamples, and standard-model known-discrete-log key-extraction attack (`1 / 2` guessing advantage). |
| `Papers/arxiv_2012_10049/SecurityROM.lean` | Re-randomization distributional invariance, interactive Random Oracle Model IND-sAtt-CPA game, exact zero-loss DBDH reduction (`ε` in standard DBDH, `ε / 2` in the coin-flip DBDH game), lift to `PairingGroupFamily.DecisionBDH`, and concrete joint witness over `ZMod 7`. |

## Paper-to-Lean Mapping

| Paper section / equation (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2012_10049` | Notes |
| :--- | :--- | :--- |
| §4.1 Bilinear pairing (`main.tex:90-95`) | `SymmetricPairing`, `SymmetricPairing.ofPairingGroupFamily`, `zmodSymmetricPairing` | Additive group notation; bridges `Cslib.Crypto.PairingGroupFamily` when `P.G₁ = P.G₀.self`. |
| §4.2 DBDH assumption (`main.tex:97-98`) | `Cslib.Crypto.dbdhRealExperiment`, `Cslib.Crypto.dbdhRandomExperiment`, `Cslib.Crypto.dbdhAdvantage`, `Cslib.Crypto.PairingGroupFamily.DecisionBDH`, `dbdhCoinFlipGame` | Reuses upstream `CslibFrontier` DBDH definitions directly. |
| §4.3 IND-sAtt-CPA security model (`main.tex:100-116`) | `IndSAttCpaOracleSpec`, `IndSAttCpaAdversary`, `indSAttCpaProg`, `indSAttCpaGame`, `indSAttCpaGuessingAdvantage`, `indSAttCpaFamilyGame` | Full adaptive Phase-I / Challenge / Phase-II oracle model in the ROM (see Note 4). |
| §4.4 Access tree & satisfaction (`main.tex:118-122`) | `AccessTree`, `AccessTree.orGate`, `AccessTree.andGate`, `AccessTree.WellFormed`, `AccessTree.FitsOrder`, `AccessTree.eval`, `AccessTree.satisfies`, `AccessTree.eval_eq_true_iff`, `AccessTree.satisfies_mono` | Recursive threshold gates `1 ≤ k_x ≤ num_x`. |
| §5 Setup (`main.tex:127-133`) | `PublicKey`, `MasterSecretKey`, `setupDet` | `β ∈ (ZMod p)ˣ` (required by `1 / β` in Key Generation). |
| §5.1 `encPartial(T, r)` (`main.tex:141`) | `EncPartialCoins`, `LeafShares`, `encPartialShares`, `encPartialShares_add`, `encPartialShares_const_add`, `encPartialShares_smul` | Built directly on `Cslib.Crypto.Shamir.Polynomial.sharingPolynomial`. |
| §5.2 Token Generation & Fig. 1 (`main.tex:143-223`) | `PolicyTree`, `PartialToken`, `genPartialToken`, `CombinedToken`, `combineTokens`, `combineTokens_c1`, `combineTokens_c2` | Preserves distinct subscriber/issuer subtrees `T_S`, `T_I` with overlapping attributes. |
| §5.3 Encryption (`main.tex:225-237`) | `Ciphertext`, `encryptFromToken`, `encryptLiteralFromToken`, `encryptDirect`, `HybridCiphertext`, `encryptHybrid`, `encryptFromToken_eq_encryptDirect_smul`, `encryptWithReRand_pmf_eq_encryptDirect` | Repaired `C4_y = r_{ie} • C4_y^{tok}` alongside literal `encryptLiteralFromToken` (see Note 1). |
| §5.4 Key Generation & redundancy (`main.tex:239-251`) | `AttrPrivateKey`, `keyGenDet`, `decryptKey_key_redundancy` | Proves keys for `S₁ ⊆ S₂` are strictly superseded by keys for `S₂`. |
| §5.5 Leaf & internal `DecryptNode` (`main.tex:254-274`) | `decryptLeaf`, `decryptSubtree`, `reconstructTree`, `decryptLeaf_correct`, `decryptSubtree_correct`, `decryptSubtree_none_of_not_satisfies` | Full Lagrange interpolation correctness and unauthorized-set rejection. |
| §5.5 Top-level `Decrypt` & hybrid recovery (`main.tex:275-289`) | `decryptKey`, `decryptHybrid`, `decryptKey_correct`, `decryptKey_none_of_not_satisfies`, `decryptHybrid_correct` | Uses additive-AND root combiner `A = A_S + A_I` (see Note 2). |
| §6 Security reduction (`main.tex:291-368`) | `simDistinguisher`, `sim_dbdhReal_eq_indSAttCpaGame`, `sim_dbdhRandom_succProbability`, `indSAttCpa_advantage_eq_dbdhAdvantage`, `dbdhCoinFlip_advantage_eq_half_indSAttCpa`, `familySimDistinguisher`, `indSAttCpaFamily_advantage_eq_dbdh`, `negligible_indSAttCpaFamily_of_decisionBDH` | Repaired in the ROM with exact zero-loss DBDH equality and exact `ε / 2` coin-flip advantage (see Notes 3–4). |
| Concrete joint witness | `witnessPairing7`, `witnessPolicy`, `witnessOtpCipher`, `witnessAdversary`, `nonvacuity_digilocker_cpabe_witness` | Non-degenerate `ZMod 7` instance inhabiting policy satisfaction, decryption, rejection, pairing test, and ROM reduction. |

## Formalization Notes

During formalization of `arXiv:2012.10049` (`main.tex`), four
technical discrepancies were identified between the literal equations in `main.tex` and the
claimed correctness and security properties. For each item we provide both a compiling
counterexample theorem under standard Lean axioms and a sharp mathematical repair whose full proof
is verified in this package.

1. **Missing re-randomization factor `r_{ie}` in `C4_y` during Encryption (§5.3, `main.tex:234`;
   §5.5, `main.tex:259-261`).**
   In `main.tex:233-234`, re-randomizing the combined token produces
   `C3_y = g^{r_{ie} q_y(0)}` while leaving `C4_y = H(attr(y))^{q_y(0)}` without the exponent
   `r_{ie}` (and `main.tex:259` writes `C4_y`/`C5_y` for the leaf ciphertext pair `C3_x`/`C4_x`).
   In leaf decryption (`main.tex:260-261`), the quotient
   `e(g^r H(attr(x))^{r_j}, g^{r_{ie} q_x(0)}) / e(g^{r_j}, H(attr(x))^{q_x(0)})`
   does not cancel the `H(attr(x))` factor whenever `r_j ≠ 0`, `r_{ie} ≠ 1`, `q_x(0) ≠ 0`, and
   `H(attr(x)) ≠ 1`; instead it leaves an extraneous factor
   `e(g, H(attr(x)))^{r_j (r_{ie} - 1) q_x(0)}`.
   - *Verified counterexample*: `Papers.arxiv_2012_10049.literal_leaf_decryption_exact_error`
     and `Papers.arxiv_2012_10049.literal_leaf_decryption_counterexample` (`Scheme.lean`).
   - *Sharp repair*: re-randomize both leaf components by `r_{ie}`, setting
     `C4_y = (C4_y^{tok})^{r_{ie}} = H(attr(y))^{r_{ie} q_y(0)}` (`encryptFromToken`), under
     which leaf, subtree, symmetric-key, and hybrid decryption all hold unconditionally
     (`decryptLeaf_correct`, `decryptSubtree_correct`, `decryptKey_correct`,
     `decryptHybrid_correct`), and re-randomizing by any `r_{ie} ∈ (ZMod p)ˣ` preserves the exact
     ciphertext distribution (`encryptWithReRand_pmf_eq_encryptDirect`).

2. **Root combiner between subscriber and issuer subtrees `T_S` and `T_I` (§5.2, Fig. 1,
   `main.tex:159, 187-223`; §5.5, `main.tex:265-275`).**
   In Token Generation (`main.tex:187-223`), the subscriber runs `encPartial(T_S, r_s)` and the
   issuer independently runs `encPartial(T_I, r_i)`, combining their header components into
   `C1 = e(g, g)^{α (r_s + r_i)}` and `C2 = g^{β (r_s + r_i)}`. However, Figure 1
   (`main.tex:159`) labels the root node `R` with an OR gate (`∨`), and §5.5 (`main.tex:265-275`)
   applies Shamir polynomial interpolation at `R` to claim
   `A = DecryptNode(CT, ASK, R) = e(g, g)^{r r_{ie} (r_s + r_i)}`. Neither an OR root (which
   recovers only `r_s` or `r_i`) nor 2-of-2 Shamir interpolation over child indices `{1, 2}`
   (whose Lagrange weights at `0` are `Δ_{1,{1,2}}(0) = 2` and `Δ_{2,{1,2}}(0) = -1`, recovering
   `2 r_s - r_i`) recovers `r_s + r_i` in general.
   - *Verified counterexamples*: `Papers.arxiv_2012_10049.or_root_decryption_counterexample` and
     `Papers.arxiv_2012_10049.shamir_and_root_decryption_counterexample` (`Scheme.lean`).
   - *Sharp repair*: combine the two independently shared subtrees at the root by group
     multiplication (additive in the exponent), `A = A_S · A_I = e(g, g)^{r r_{ie} (r_s + r_i)}`,
     requiring both `T_S` and `T_I` to be satisfied (`PolicyTree.satisfies`, `decryptKey`).

3. **Literal Section 6 simulator key-distribution mismatch and challenge-ciphertext typos
   (§6, `main.tex:312-315, 333-335, 344, 346, 355`).**
   In §6 (`main.tex:313, 333-335`), for attributes `a_j ∉ T*`, the simulator forms
   `D_j = g^{r/b} H(j)^{r_j} = g^{-(r' + a)} H(j)^{r_j}` while setting `r = -b(r' + a)` in
   `D = g^{(α + r) / β}`. Real keys (`main.tex:244-248`) always satisfy the publicly verifiable
   pairing check `e(D, g^β) · e(D'_j, H(j)) = e(g, g)^α · e(D_j, g)`, whereas the literal
   simulated key has exponent `r / b` instead of `r` in `D_j` and fails this check whenever
   `b ≠ 1` and `r' + a ≠ 0`. Consequently, a single-query adversary distinguishes the literal
   simulator from the real key-generation oracle with exact advantage `(p - 2) / p` (approaching
   `1` as `p → ∞`), contradicting the perfect-simulation claim at `main.tex:355`. Additionally,
   `main.tex:344` omits `α` in `e(g, g)^{α(r_s + r_i)} m_b = e(g, g)^c m_b` and `main.tex:346`
   writes `g^{β(r_s + r_i)} = g^β g^c` instead of `g^{β c} = (g^c)^β`.
   - *Verified counterexamples*: `Papers.arxiv_2012_10049.keyPairingCheck_realKey`,
     `Papers.arxiv_2012_10049.not_keyPairingCheck_literalSimKey`,
     `Papers.arxiv_2012_10049.literalSim_pairingTest_advantage_eq`,
     `Papers.arxiv_2012_10049.literal_challenge_c1_counterexample`, and
     `Papers.arxiv_2012_10049.literal_challenge_c2_counterexample` (`SecurityDiscrepancies.lean`).
   - *Sharp repair*: see Note 4 below (`SecurityROM.lean`), where the challenge ciphertext uses
     `C1 = Z_μ · e(g, g^c)^{x'} · m_bit` and `C2 = (g^c)^β`, and every simulated key has the exact
     real-world distribution.

4. **Standard-model fixed hash `H` vs. Random Oracle Model (§5, `main.tex:127, 239-289`; §6,
   `main.tex:291-368`).**
   In `main.tex:127`, `H : {0, 1}* → G` is specified only as an arbitrary fixed hash function. If
   the adversary knows the discrete logarithm `h_j = log_g H(j)` for even a single attribute
   `j ∉ T*` (for instance `H(j) = g^{h_j}`), a single admissible Phase-I key query for `{j}`
   returns `(D, D_j, D'_j)` from which the adversary directly recovers
   `g^r = D_j · (D'_j)^{-h_j}` and forges a universal key `(D_x = g^r, D'_x = 1)` for every
   attribute `x`, decrypting any challenge ciphertext (for both the repaired and literal schemes)
   and winning IND-sAtt-CPA with exact guessing advantage `1 / 2`.
   - *Verified counterexamples*: `Papers.arxiv_2012_10049.extractGr_eq`,
     `Papers.arxiv_2012_10049.knownDLog_forgedKey_decrypts_repaired`,
     `Papers.arxiv_2012_10049.knownDLog_forgedKey_decrypts_literal`, and
     `Papers.arxiv_2012_10049.knownDLog_attack_guessingAdvantage` (`SecurityDiscrepancies.lean`).
   - *Sharp repair*: model `H` as a lazy Random Oracle (`IndSAttCpaOracleSpec`,
     `realOracleHandler`, `indSAttCpaGame`) and program `H(j) = g^{u_j}` for `j ∈ T*` and
     `H(j) = g^a · g^{u_j}` for `j ∉ T*`, with `r = r' - a b`, `r_j = b + r'_j`, and
     `r_s = c - r_i` (`simOracleHandler`, `buildSimChallengeCiphertext`, `simDistinguisher`).
     Under this repair, `sim_dbdhReal_eq_indSAttCpaGame` establishes exact zero-loss `PMF` equality
     between `dbdhRealExperiment` and `indSAttCpaGame`, `sim_dbdhRandom_succProbability` proves
     exact probability `1 / 2` in `dbdhRandomExperiment`, `indSAttCpa_advantage_eq_dbdhAdvantage`
     proves `ε = dbdhAdvantage`, `dbdhCoinFlip_advantage_eq_half_indSAttCpa` recovers the paper's
     exact `ε / 2` coin-flip DBDH advantage (`main.tex:365`), and
     `negligible_indSAttCpaFamily_of_decisionBDH` lifts the reduction to
     `Cslib.Crypto.PairingGroupFamily.DecisionBDH`.
