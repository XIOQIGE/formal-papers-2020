# Efficient Algorithm for Generating Pauli Coordinates for an Arbitrary Linear Operator (`arXiv:2011.08942`)

Lean 4 formalization of Daniel Gunlycke, Mark C. Palenik, Alex R. Emmert, and Sean A. Fischer,
*Efficient algorithm for generating Pauli coordinates for an arbitrary linear operator*
(`arXiv:2011.08942`). All mathematical claims, algorithmic identities, complexity bounds, and the
Section 4 relativistic interacting spin-zero boson application are formalized with zero `sorry`s
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with four minor
sign/indexing/coefficient discrepancies in the source preprint documented alongside compiling
counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Efficient algorithm for generating Pauli coordinates for an arbitrary linear operator*
- **Author(s)**: Daniel Gunlycke, Mark C. Palenik, Alex R. Emmert, Sean A. Fischer
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2011.08942 (`arXiv:2011.08942`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

- **`PaperLib.LinearAlgebra.Matrix.WalshHadamard`**: `Matrix.qubitTensor`, `Matrix.bitsEquiv`,
  `Matrix.bitIndex`, `Matrix.qubitTensor_bitsEquiv_apply`, `Matrix.qubitTensor_mul`,
  `Matrix.qubitTensor_one`, `Matrix.qubitTensor_transpose`, `Matrix.qubitTensor_conjTranspose`.
- **`TauCeti.LinearAlgebra.Matrix.Pauli`**: `TauCeti.pauli`, `TauCeti.isHermitian_pauli`,
  `TauCeti.pauli_mul_self`.
- **`CslibFrontier.Foundations.Quantum.Pauli` & `CslibFrontier.Foundations.Quantum.PauliTwirl`**:
  `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.pauliString` (bridged directly
  to `pauliMat` and `pauliTensor` in `Defs.lean`).
- **`Mathlib`**: `Matrix`, `intervalIntegral`, `Finsupp`, `Module.End`, `Real.logb`,
  `Real.pi_gt_d6` / `Real.pi_lt_d6`, `Nat.choose`, `Nat.clog`, and convexity of `Real.exp`.

## Module Structure

All declarations live in `namespace Papers.arxiv_2011_08942` and are re-exported by
`Papers/arxiv_2011_08942.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2011_08942/Defs.lean` | Padding injection (`padMatrix`, `minQubitCount`), binary/crumb bijection (`qubitBit`, `indexToCrumbEquiv`, `crumbToNat`, `interlaceNat`), single- and multi-qubit matrix units (`tauMat`, `tauTensor`) and Pauli tensors (`pauliMat`, `pauliTensor`, `phaseFactor`), transformation matrices (`mMat`, `bigM`), Table 1 signs (`thetaSign`), crumb flip (`flipCrumb`), and iterative coordinate maps (`iterStep`, `iterCoord`, `pauliCoord`, `pauliCoordLiteral`). |
| `Papers/arxiv_2011_08942/PauliTransform.lean` | Matrix-unit and Pauli basis expansions, unitarity/Hermiticity/trace orthogonality of `pauliTensor`, involutory symmetry of `mMat` and `bigM`, separability (`iterCoord_full_eq_bigM_mulVec`), in-place butterfly update (`iterStep_butterfly`), main reconstruction and uniqueness theorems (`sum_pauliCoord_smul_pauliTensor`, `pauliCoord_eq_trace`, `pauliCoordEquiv`), reality for Hermitian operators, transpose symmetry, bit-interlacing/XOR identities, and Formalization Notes 1 and 4. |
| `Papers/arxiv_2011_08942/Complexity.lean` | Dense complexity `N^2 log₂ N < N^3` (Eq. 21), exact sparsity of `bigM` (`2^Q` per row/col, `8^Q` total, Fig. 1), sparse coordinate-tracking equivalence (`sparseIterCoord_eq_iterCoord`), worst-case density and coordinate bounds (`L_sparse`, `L_intermediate`, Eqs. 22–25) including convexity upper bound and endpoint matching, and exact extreme regimes (singleton, dense, diagonal). |
| `Papers/arxiv_2011_08942/BosonicFock.lean` | Exact 1D box sine/cosine and four-sine integrals via `intervalIntegral` (including Formalization Note 2), algebraic bosonic Fock space with exact CCRs and Fock-state generation (L369–390), free Klein–Gordon diagonalization and vacuum ground state (L349–373), and exact `S₄`-symmetrized quartic normal ordering with all nine coefficients `(3, 6, 12, 6, 1, 4, 6, 4, 1)` (L377–385). |
| `Papers/arxiv_2011_08942/BosonicExample.lean` | Truncated Fock space dimension `(M + N)! / (M! N!)` (Eq. 37), real-symmetric Hermitian truncated Hamiltonian matrix (Eq. 38), general `N`-independent first-order perturbation energy `E^{(1)}` (L419), exact two-mode massless box mode energies (`3π/2`, `√3 π`), exact `57` nonzero entries for `M = 2, N = 4` (L405), end-to-end 4-qubit Pauli transformation with `Δ = 100`, and Formalization Note 3. |

## Source-to-Lean Theorem Mapping

| Source Location (`main.tex`) | Mathematical Statement | Lean Declaration(s) |
| :--- | :--- | :--- |
| Sec. 2, Eq. (1b), L54–66 | `n ≤ 2^⌈log₂ n⌉`, block-diagonal padding `padMatrix` with `Δ`, subspace action & quadratic-form decomposition | `minQubitCount`, `le_two_pow_minQubitCount`, `padMatrix`, `padMatrix_injective`, `padMatrix_isHermitian`, `padMatrix_mulVec_padVec`, `padMatrix_quadForm` |
| Sec. 2, Eqs. (3)–(7), L70–120 | Matrix units `τ_r`, tensor basis `T_{r_Q}`, interlaced crumb bijection `{(i, j)} ≃ {r_Q}` | `tauMat`, `tauTensor`, `indexToCrumbEquiv`, `sum_initCoord_smul_tauTensor`, `eq_initCoord_of_sum_tauTensor`, `tauTensorBasis` |
| Sec. 2, Eqs. (8)–(11), L125–150 | Pauli matrices `s_r`, `S_{r_Q}` (Hermitian, involutory, unitary, trace-orthogonal) and Cslib/TauCeti bridges | `pauliMat`, `pauliTensor`, `pauliMat_one_reindex_bool`, `pauliMat_three_reindex_bool`, `pauliTensor_reindex_eq_cslib_pauliString`, `pauliTensor_isHermitian`, `pauliTensor_mul_self`, `pauliTensor_mem_unitaryGroup`, `trace_pauliTensor_mul` |
| Sec. 2, Eqs. (12)–(16), L150–185 | Transformation matrices `m` and `M = ⨂_q m`, involutory symmetry `M² = 2^Q I`, exact Pauli expansion & trace formula (repaired phase convention; see Note 1) | `mMat`, `bigM`, `mMat_transpose`, `mMat_mul_self`, `bigM_transpose`, `bigM_mul_self`, `pauliTensor_eq_sum_bigM`, `pauliTensor_eq_sum_mMatTrue`, `sum_pauliCoord_smul_pauliTensor`, `pauliCoord_eq_trace`, `eq_pauliCoord_of_sum_pauliTensor`, `pauliCoordEquiv`, `pauliTensorBasis`, `pauliCoord_isHermitian_im_zero` |
| Sec. 2, Eqs. (17)–(18b), Table 1, L186–230 | Separability `c^{(Q)} = M c^{(0)}`, qubit-step recurrence `c^{(q+1)}_r = θ_{r_q} c^{(q)}_r + c^{(q)}_{\bar r^{(q)}}`, commutativity of qubit steps | `iterStep`, `iterCoord`, `iterStep_eq_sum_mMat`, `iterStep_eq_eq17`, `iterStep_comm`, `iterCoord_eq_partial_bigM`, `iterCoord_full_eq_bigM_mulVec` |
| Sec. 3.1, Fig. 1, Eq. (21), L245–283 | Dense count `N^2 log₂ N < N^3`, sparsity of `M` (`2^Q` per row/col, `8^Q` total), bit interlacing (`(6, 3) ↦ 45 = (231)_4`), XOR flip `r ^^^ (3 <<< 2q)`, in-place butterfly update (Eq. `e.new`; see Note 4) | `denseCoordCount_eq_logb`, `denseCoordCount_lt_cube`, `bigM_row_support_card`, `bigM_col_support_card`, `bigM_nonzero_card`, `crumbToNat_flipCrumb`, `interlace_example_6_3`, `iterStep_butterfly` |
| Sec. 3.2, Eqs. (22)–(25), L285–335 | Sparse coordinate tracking equivalence, worst-case density `ℓ_q`, `L_sparse = 2(N - 1)l`, `L_intermediate = N^2[log₂(Nℓ) + 2(1 - ℓ)]`, convexity bound `L ≤ L_intermediate`, endpoint matching, extreme regimes (singleton, dense, diagonal) | `sparseIterCoord_eq_iterCoord`, `card_trackedSet_le`, `sum_card_trackedSet_le_totalWorstCoords`, `totalWorstCoords_eq_sparse`, `totalWorstCoords_le_intermediate`, `totalWorstCoords_eq_intermediate_of_pow_two`, `intermediateCoordBound_at_critical`, `intermediateCoordBound_at_dense`, `sum_card_support_singleton`, `sum_card_trackedSet_univ`, `sum_card_trackedSet_diagCrumbs`, `pauliCoord_eq_zero_of_isDiag` |
| Sec. 4, L349–373 | 1D box sine/cosine orthonormality, algebraic bosonic Fock space, exact CCRs `[a_μ, a†_ν] = δ_{μ,ν}`, free Klein–Gordon diagonalization & vacuum ground state | `sin_mul_sin_box_integral`, `cos_mul_cos_box_integral`, `comm_annihilOp_createOp`, `comm_annihilOp_annihilOp`, `comm_createOp_createOp`, `fockInner_annihilOp`, `kleinGordon_bare_eq`, `freeHam_ket`, `freeHam_vacuum_ground_state` |
| Sec. 4, L377–386 | Exact 1D four-sine integral (repaired sign product; see Note 2), `S₄`-symmetrized quartic normal ordering with coefficients `(3, 6, 12, 6, 1, 4, 6, 4, 1)` | `fourSineIntegral_eq`, `boxCoupling_eq_integrals`, `quartic_normal_order`, `quarticHam_eq_normal` |
| Sec. 4, Eqs. (37)–(38), L388–406 | Fock-state generation `∏ (n_μ!)^{-1/2} (a†_μ)^{n_μ} \|0⟩`, truncated dimension `(M+N)!/(M! N!)` (`n = 15` for `M = 2, N = 4`, `Q = 4`), real-symmetric Hermitian Hamiltonian matrix, exact `57` nonzero entries, 4-qubit Pauli transformation with `Δ = 100` | `fockKet_eq_prod_createOp`, `card_truncatedFockFinset`, `card_truncatedFockFinset_factorial`, `truncatedFock_twoMode_four_card`, `truncatedHamMatrix_isHermitian`, `truncatedHamMatrix_transpose`, `card_truncatedFock_twoMode_four`, `twoMode_nonzero_card_eq_57`, `twoMode_padded_pauli_pipeline` |
| Sec. 4, L417–425 | General `N`-independent first-order energy `E^{(1)} = ⟨0 \| V \| 0⟩`, two-mode energies `3π/2 ≈ 4.712` and `√3 π ≈ 5.441`, exact two-mode `E^{(1)}` and perturbation slope (see Note 3) | `firstOrderEnergy_eq`, `twoMode_energy1`, `twoMode_energy2`, `twoMode_energy_natural_bounds`, `twoMode_firstOrderEnergy_eq_exact`, `twoModeE1_natural_units`, `twoModeSlope_bounds` |

## Formalization Notes

During formal verification of `arXiv:2011.08942` (`main.tex`), four
minor sign, indexing, or specialization discrepancies were identified in compiled expressions.
All four are repairable without affecting the main algorithmic architecture or complexity bounds;
each is accompanied by a compiling counterexample theorem under standard Lean axioms and its sharp
repair.

1. **Phase-factor sign convention for `σ_y` in Eqs. (8), (10), (12), (14)–(16)
   (`main.tex:125–185`, `arXiv:2011.08942`)**:
   In Eq. (8), `σ₂ = -i s₂ = -τ₁ + τ₂` and Eq. (10) sets `Θ_{r_Q} = i^{#2(r_Q)}`, whereas row `2`
   of the transformation matrix `m` in Eq. (14) is `(0, 1, -1, 0)`, which corresponds to
   `τ₁ - τ₂ = +i s₂ = -σ₂`. Consequently, evaluating Eq. (12) literally with Eq. (10) and Eq. (14)
   yields `-s₂ ≠ s₂` at `Q = 1, r = 2` (proved in
   `Papers.arxiv_2011_08942.eq12_literal_counterexample`), and evaluating the literal Eq. (15)–(16)
   algorithm computes the exact Pauli coordinates of the transpose `Aᵀ` rather than `A` for every
   `Q` and every `A` (proved in
   `Papers.arxiv_2011_08942.pauliCoordLiteral_eq_pauliCoord_transpose` and
   `Papers.arxiv_2011_08942.sum_pauliCoordLiteral_smul_pauliTensor`), so for the Hermitian
   operator `A = σ_y` it reconstructs `-σ_y ≠ σ_y` (proved in
   `Papers.arxiv_2011_08942.eq15_literal_counterexample`). The discrepancy does not appear in
   Section 4 because the bosonic Hamiltonian matrix is symmetric (`Aᵀ = A`,
   `Papers.arxiv_2011_08942.pauliCoordLiteral_eq_pauliCoord_of_symmetric`).
   **Repair**: retaining Eq. (14)'s symmetric involutory `m`, Eqs. (17)–(18), Table 1, Eq. (`e.new`),
   and all complexity bounds verbatim, using `σ̃₂ = +i s₂ = τ₁ - τ₂` and swapping `Θ` with
   `Θ⁻¹ = (-i)^{#2(r_Q)}` in Eqs. (12) and (15)–(16) restores exact reconstruction for arbitrary
   linear operators (`Papers.arxiv_2011_08942.pauliTensor_eq_sum_bigM` and
   `Papers.arxiv_2011_08942.sum_pauliCoord_smul_pauliTensor`). The dual repair keeping literal
   Eq. (8)/(10) and negating row `2` of `m` is also verified in
   `Papers.arxiv_2011_08942.pauliTensor_eq_sum_mMatTrue`.

2. **Sign factor in the 1D four-sine box integral (`main.tex:383–385`, `arXiv:2011.08942`)**:
   The coupling formula for `V_{μνξo}` writes the sign factor in the four-sine integral as
   `(-1)^{s_μ + s_ν + s_ξ + s_o}` with `s_μ, s_ν, s_ξ, s_o ∈ {±1}`. Because the sum of four `±1`
   integers is always even, `(-1)^{s_μ + s_ν + s_ξ + s_o}` is identically `+1`, whereas the exact
   trigonometric product-to-sum expansion carries the sign product `s_μ s_ν s_ξ s_o`. At
   `(μ, ν, ξ, o) = (1, 1, 1, 3)` for any `L > 0`, the true 1D integral evaluates to `-1 / (2 L)`
   while the literal formula yields `+1 / (2 L)` (proved in
   `Papers.arxiv_2011_08942.fourSineSumLiteral_counterexample`). The discrepancy is invisible in
   Section 4's two-mode box because whenever all four mode indices lie in `{1, 2}`, every
   zero-sum sign tuple has two `+1`s and two `-1`s, so both formulas agree identically
   (`Papers.arxiv_2011_08942.fourSineSum_eq_literal_of_le_two`).
   **Repair**: replacing `(-1)^{s_μ + s_ν + s_ξ + s_o}` with the product `s_μ s_ν s_ξ s_o` yields
   the exact integral identity for all `μ, ν, ξ, o : ℕ`
   (`Papers.arxiv_2011_08942.fourSineIntegral_eq` and
   `Papers.arxiv_2011_08942.boxCoupling_eq_integrals`).

3. **Two-mode cross-term coefficient in `E^{(1)}` (`main.tex:422–425`, `arXiv:2011.08942`)**:
   The general first-order perturbation formula in `main.tex:419` (`firstOrderEnergy_eq`) is exact:
   `E^{(1)} = (3λ/4!) ((ħc)³/(4Ω)) ∑_{μ,ξ} (ħω_μ ħω_ξ)⁻¹ ∏_α (1 + δ_{μ_α, ξ_α}/2)`, and the
   two-mode scaled energies `ħω₁ L = 3πħc/2 ≈ 4.712` and `ħω₂ L = √3 π ħc ≈ 5.441` are exact
   (`twoMode_energy1`, `twoMode_energy2`, `twoMode_energy_natural_bounds`). However, for the two
   modes `(1, 1, 1)` and `(2, 1, 1)` in the `2L × L × L` box (`Ω = 2L³`), the off-diagonal pairs
   `((1,1,1), (2,1,1))` and `((2,1,1), (1,1,1))` still match in both `y` and `z`, contributing
   `8 × (1 · (3/2) · (3/2)) = 18` each, for a combined cross-term coefficient of **36** rather
   than **16** (the value `16 = 8 + 8` arises if the per-axis Kronecker delta `δ_{μ_α, ξ_α}` is
   replaced by the vector delta `δ_{μ, ξ}`). For every `L, ħ, c > 0` and `λ ≠ 0`, the exact vacuum
   expectation value `⟨0 | V | 0⟩` disagrees with the literal `main.tex:423` expression
   (`Papers.arxiv_2011_08942.twoModeE1_literal_ne_exact`).
   **Repair**: replacing `16` with `36` gives the exact identity
   `Papers.arxiv_2011_08942.twoMode_firstOrderEnergy_eq_exact`, with natural-unit slope
   `β_exact = (21 + 8√3)/(512 π²) ≈ 6.898 × 10⁻³`, while the literal `16` formula reproduces
   `β_literal = (21 + (32/9)√3)/(512 π²) ≈ 5.374 × 10⁻³` matching `main.tex:425`
   (`Papers.arxiv_2011_08942.twoModeE1_natural_units`,
   `Papers.arxiv_2011_08942.twoModeSlope_bounds`).

4. **Bit index `(2q)` vs. `(2q + 1)` in the prose sign rule (`main.tex:265`, `arXiv:2011.08942`)**:
   Under 0-based least-significant-bit indexing consistent with `i_q` being bit `q` of `i` and
   `r_q = 2 i_q + j_q`, bit `2q` of the interlaced integer `r` is `j_q`, while `i_q` (which
   governs `θ_{r_q} = (-1)^{i_q}` in Table 1 and Eq. `e.new`, `main.tex:275`) is bit `2q + 1` (the
   higher bit of crumb `q`). At the paper's own example `Q = 3, i = 6, j = 3, q = 0` (`r = 45`,
   `r_0 = 1`), `θ_{r_0} = +1` and bit `2q + 1 = 1` is `0`, whereas bit `2q = 0` is `1` (proved in
   `Papers.arxiv_2011_08942.bit_index_2q_counterexample`).
   **Repair**: indexing `i_q` at bit `2q + 1` and `j_q` at bit `2q` yields exact bit-level
   identities for all `Q`, `i`, `j`, and `q` (`Papers.arxiv_2011_08942.interlaceNat_testBit_odd`,
   `Papers.arxiv_2011_08942.interlaceNat_testBit_even`, and
   `Papers.arxiv_2011_08942.crumbToNat_flipCrumb`).
