# Fog based Secure Framework for Personal Health Records Systems (`arXiv:2011.06211v1`)

Lean 4 (`v4.36.0`) formalization of the bilinear-pairing, monotone access-tree, and fog-assisted
ciphertext-policy attribute-based encryption (CP-ABE) protocol of Nkenyereye, Islam, Hossain,
Abdullah-Al-Wadud, and Alamri, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Fog based Secure Framework for Personal Health Records Systems*
- **Author(s)**: Lewis Nkenyereye, S. M. Riazul Islam, Mahmud Hossain, M. Abdullah-Al-Wadud, Atif Alamri
- **Copyright**: Copyright © 2020 Lewis Nkenyereye, S. M. Riazul Islam, Mahmud Hossain, M. Abdullah-Al-Wadud, Atif Alamri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.06211v1 (`arXiv:2011.06211v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical primitives, protocol algorithms, algebraic correctness
proofs, access-control properties, and message-size formulas in `arXiv:2011.06211v1`
(Sections 3.3, 4.1–4.3, 5.1, and 5.2), together with formal counterexamples and sharp repairs for
literal algebraic and definitional discrepancies found in the source text (documented under
[Formalization Notes](#formalization-notes)).

- Section 5.1 of the paper presents informal prose security arguments (without formal computational
  hardness reductions or attack games); the formalization proves the exact algebraic,
  signature-gating, time-window, access-control, monotonicity, and gate-level Shamir
  information-theoretic secrecy guarantees that follow directly from the protocol specification.
- The empirical Python / Charm / PBC runtime benchmarks in the second Section 5.2 (Figure 2) are
  experimental measurements rather than mathematical claims and are outside the scope of
  formalization.

## Module Structure

All declarations live in `namespace Papers.arxiv_2011_06211` and are re-exported by
`Papers/arxiv_2011_06211.lean`:

- `Papers/arxiv_2011_06211/BilinearPairing.lean`: prime-order `ZMod p` exponentiation (`gpow`),
  symmetric bilinear pairings (`BilinearPairing`, §3.3.1), derived symmetry and bimultiplicativity,
  Lagrange interpolation in the exponent (`lagrange_gpow_reconstruct`,
  `lagrangeWeightAtZero_gpow_reconstruct`), and the concrete pairing `canonicalPairing p` on
  `Multiplicative (ZMod p)`.
- `Papers/arxiv_2011_06211/AccessTree.lean`: threshold access trees (`AccessTree`, §3.3.2),
  well-formedness (`WellFormed`, `HasNonzeroIndices`), satisfaction (`Satisfies`), OR/AND gate
  characterizations, canonical upward-closed `AccessStructure` bridge (`toAccessStructure`),
  general refutation of the literal downward-closed clause (`not_isDownwardClosed_of_wellFormed`),
  and gate-level Shamir secrecy (`gateShamirParams`, `gateShamir_unauthorized_viewDist_eq`,
  `gateShamir_unauthorized_mutualInfo_eq_zero`).
- `Papers/arxiv_2011_06211/Protocol.lean`: Algorithms 1–4 (`SetupSecrets`, `PublicKey`,
  `MasterKey`, `setup`, `setupLiteral`, `SecretKey`, `keyGen`, `keyGenLiteral`, `ShareTree`,
  `CiphertextTree`, `CiphertextBody`, `SignedCiphertext`, `encryptTree`, `encryptBody`,
  `symmetricKey`, `computeFvk`, `lagrangeCombineShares`, `decryptNode`, `combineRootAndVK`,
  `recoverKey`, `decrypt`) and §5.2 message-size formulas (`setupMessageSize_eq`,
  `secretKeyMessageSize_eq`, `ciphertextMessageSize_eq`).
- `Papers/arxiv_2011_06211/Correctness.lean`: Equation (5) (`computeFvk_eq`), leaf and recursive
  `DecryptNode` completeness and soundness (`decryptNode_leaf_eq_some`,
  `decryptNode_eq_some_of_satisfies`, `decryptNode_eq_none_of_not_satisfies`,
  `decryptNode_isSome_iff_satisfies`), repaired Equation (6) (`recoverKey_repaired_eq`), and
  end-to-end decryption and fine-grained access control (`decrypt_eq_some_symmetricKey`,
  `decrypt_honest_signed_eq_some`, `decrypt_eq_none_of_not_satisfies`, `decrypt_isSome_iff`,
  `decrypt_mono_attrs`).
- `Papers/arxiv_2011_06211/Discrepancies.lean`: exact characterizations and concrete compiling
  counterexamples for the literal source discrepancies (`recoverKey_literal_eq`,
  `recoverKey_literal_eq_symmetricKey_iff`, `counterexample_literal_eq6`,
  `computeFvk_literal_h2_eq`, `computeFvk_literal_h2_eq_target_iff`,
  `counterexample_literal_eq1_eq5`, `key_g2_eq_key_g1_iff`, `counterexample_literal_g2_key`,
  `counterexample_downwardClosed_policy`), a pairing-based BLS signature scheme
  (`blsSignatureScheme`, `blsSignatureScheme_correct`, `blsSignatureScheme_verify_iff`), and the
  unconditional non-degenerate joint-hypothesis witness (`protocol_nonvacuity_witness`).

## Upstream Declarations Reused

- **CslibFrontier**:
  - `Cslib.Crypto.Protocols.SecretSharing.AccessStructure` (`AccessStructure.union`,
    `AccessStructure.inter`, `AccessStructure.not_authorized_of_subset`)
  - `Cslib.Crypto.Protocols.SecretSharing.shamirUniformAccessScheme`,
    `shamirAccessStructure`, `shamirUniform_viewDist_eq`, `shamirUniform_mutualInfo_eq_zero`
  - `Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero`,
    `reconstruct_eq_sum_lagrangeWeightAtZero`
  - `Lagrange.eval_eq_sum_eval_basis_mul_eval`
  - `Cslib.Crypto.Signature.Scheme`, `Cslib.Crypto.Signature.Scheme.Correct`
  - `Cslib.ProbComp.uniform`, `Cslib.ProbComp.eval`
- **Cslib**:
  - `Cslib.Crypto.Protocols.SecretSharing.Shamir.Params`, `Shamir.authorized`,
    `Shamir.Polynomial.reconstruct_eq_constantCoeff_of_eval_eq`
  - `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.mutualInfo`
- **Mathlib**:
  - `ZMod`, `Polynomial`, `Lagrange.basis`, `Multiplicative`, `pow_card_eq_one'`, `orderOf_eq_prime`

## Source-to-Lean Correspondence

| Paper section / equation (`arXiv:2011.06211v1`) | Lean declaration(s) |
| :--- | :--- |
| §3.3.1 Bilinear pairing | `BilinearPairing`, `BilinearPairing.pair_symm`, `pair_mul_left`, `pair_mul_right`, `canonicalPairing` |
| §3.3.2 Access structure & threshold tree | `AccessTree`, `AccessTree.Satisfies`, `AccessTree.toAccessStructure`, `satisfies_or_gate_iff`, `satisfies_and_gate_iff`, `not_isDownwardClosed_of_wellFormed` |
| §4.1 System initialization / Alg. 1 / Eq. (1) | `SetupSecrets`, `PublicKey`, `MasterKey`, `setup`, `setupLiteral` |
| §4.2 Private key generation / Alg. 2 | `SecretKey`, `keyGen`, `keyGenLiteral` |
| §4.3 PHR encryption / Alg. 3 | `ShareTree`, `ShareTree.Valid`, `CiphertextTree`, `CiphertextBody`, `SignedCiphertext`, `encryptTree`, `encryptBody`, `symmetricKey` |
| §4.3 PHR decryption / Alg. 4 | `computeFvk`, `lagrangeCombineShares`, `decryptNode`, `combineRootAndVK`, `recoverKey`, `decrypt` |
| §4.3, Eq. (5) verification pairing | `computeFvk_eq`, `computeFvk_literal_h2_eq_target_iff`, `counterexample_literal_eq1_eq5` |
| §4.3, Eq. (6) symmetric key recovery | `recoverKey_repaired_eq`, `recoverKey_literal_eq_symmetricKey_iff`, `counterexample_literal_eq6` |
| §5.1 Security & access control | `decrypt_honest_signed_eq_some`, `decrypt_eq_none_of_verify_false`, `decrypt_eq_none_of_not_mem_validTimes`, `decrypt_eq_none_of_not_satisfies`, `decrypt_isSome_iff`, `decrypt_mono_attrs`, `gateShamir_unauthorized_viewDist_eq`, `gateShamir_unauthorized_mutualInfo_eq_zero` |
| §5.2 Message size | `setupMessageSize_eq`, `secretKeyMessageSize_eq`, `ciphertextMessageSize_eq` |

## Formalization Notes

During formalization of `arXiv:2011.06211v1`, several literal statement discrepancies were
identified and resolved with compiling counterexamples and sharp repairs under standard Lean
axioms:

1. **Algorithm 2 secret-key exponent `D` and Equation (6) (§4.2–4.3)**:
   Algorithm 2 prints `D = g_1^{\alpha + r / \beta_1}`, and Equation (6) writes
   `e(h_1^s, g_1^{\alpha + r/\beta_1}) / e(g_1, g_1)^{rs} = e(g_1, g_1)^{\alpha s}` with
   `h_1 = g_1^{\beta_1}`. Expanding the bilinear pairing yields
   `e(g_1, g_1)^{\beta_1 s (\alpha + r/\beta_1) - rs} = e(g_1, g_1)^{\beta_1 \alpha s}`
   (`Papers.arxiv_2011_06211.recoverKey_literal_eq`), which equals `e(g_1, g_1)^{\alpha s}`
   if and only if `\beta_1 = 1 \lor \alpha = 0 \lor s = 0`
   (`Papers.arxiv_2011_06211.recoverKey_literal_eq_symmetricKey_iff`). This literal formula is
   refuted under all Algorithm 1 standing constraints (`\beta_1 \neq 0`, `\beta_2 \neq 0`,
   `\beta_1 \neq \beta_2`) in `Papers.arxiv_2011_06211.counterexample_literal_eq6` (`p = 5`,
   `\alpha = 1`, `\beta_1 = 2`, `\beta_2 = 3`, `r = 1`, `s = 1`). Using the standard
   Bethencourt–Sahai–Waters exponent `D = (g_1^\alpha \cdot g_1^r)^{1/\beta_1} = g_1^{(\alpha + r)/\beta_1}`
   (`Papers.arxiv_2011_06211.keyGen`), Equation (6) and full decryption hold unconditionally
   (`Papers.arxiv_2011_06211.recoverKey_repaired_eq`,
   `Papers.arxiv_2011_06211.decrypt_eq_some_symmetricKey`).

2. **Equation (1) public parameter `h_2` vs. Equation (5) (§4.1, §4.3)**:
   Equation (1) prints `h_1 = g_1^{\beta_1}, h_2 = g_1^{\beta_1}`, whereas Equation (5)
   substitutes `h_2 = g_1^{\beta_2}` to cancel `\beta_2` against `E = g_1^{r/\beta_2}`. Under
   the literal Equation (1) definition `h_2 = g_1^{\beta_1}` (`setupLiteral`), `F_{v_k}`
   evaluates to `e(g_1, g_1)^{r \cdot q_{v_k}(0) \cdot (\beta_1/\beta_2)}`
   (`Papers.arxiv_2011_06211.computeFvk_literal_h2_eq`), which under `\beta_1 \neq \beta_2`
   matches `e(g_1, g_1)^{r \cdot q_{v_k}(0)}` if and only if `r = 0 \lor q_{v_k}(0) = 0`
   (`Papers.arxiv_2011_06211.computeFvk_literal_h2_eq_target_iff`), refuted in
   `Papers.arxiv_2011_06211.counterexample_literal_eq1_eq5`. Setting `h_2 = g_1^{\beta_2}`
   (`setup`) restores Equation (5) (`Papers.arxiv_2011_06211.computeFvk_eq`).

3. **Section 3.3.2 monotonicity inclusion direction**:
   Section 3.3.2 defines a collection `\mathbb{A}` to be monotone if
   `B \in \mathbb{A}` and `C \subseteq B` implies `C \in \mathbb{A}` (downward closure),
   reversing the standard upward-closure requirement `B \subseteq C \implies C \in \mathbb{A}`
   used by threshold access trees. `Papers.arxiv_2011_06211.not_isDownwardClosed_of_wellFormed`
   and `Papers.arxiv_2011_06211.counterexample_downwardClosed_policy` prove that every
   satisfiable well-formed threshold access tree is upward-closed (`AccessTree.toAccessStructure`)
   and fails the literal downward-closed condition.

4. **Additional minor notational clarifications**:
   - **Hash codomain (Algorithm 1 step 3 vs. Algorithms 2–4 and Equation (5))**: Algorithm 1 step 3
     lists `H_1 : \{0,1\}^* \to \mathbb{Z}_p`, while Algorithms 2–4 and Equation (5) apply `H` as a
     group-valued hash into `G_1`. The formalization models `hashAttr : Attr → G₁` and
     `hashVK : VK → G₁` directly into `G₁`.
   - **Session key generator (Algorithm 3 vs. Equations (1) and (6))**: Algorithm 3 prints
     `K = e(g_1, g_2)^{\alpha s}`, while Equation (1) publishes `e(g_1, g_1)^\alpha` and
     Equation (6) recovers `K = e(g_1, g_1)^{\alpha s}`. For `g_2 = g_1^c`, these coincide iff
     `c = 1 \lor \alpha = 0 \lor s = 0` (`Papers.arxiv_2011_06211.key_g2_eq_key_g1_iff`,
     `counterexample_literal_g2_key`).
   - **Threshold lower bound (§3.3.2 vs. Algorithm 3)**: Section 3.3.2 writes
     `0 \le k_x \le \mathrm{num}_x`, while Algorithm 3 sets polynomial degree `d_x = k_x - 1`;
     `AccessTree.WellFormed` enforces `1 \le k_x \le \mathrm{num}_x`.
   - **Leaf `DecryptNode` formula and top-level `(R, v_k)` sharing (Algorithms 3–4)**:
     Algorithm 4 omits the explicit leaf pairing formula
     `e(D_j, C_y) / e(D_j', C_y')` and leaves the degree-1 sharing between `R` and `v_k` implicit
     in Algorithm 3; both are made explicit in `decryptNode` and `encryptBody` /
     `combineRootAndVK`.
   - **Ciphertext size symbol (§5.2)**: Section 5.2 writes `|C_T| + |\alpha| = |C|`
     where `\sigma` is the signature of `C = (CT, \sigma)`; formalized as
     `ciphertextMessageSize_eq`.
