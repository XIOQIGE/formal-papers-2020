# Travelling Waves in the Boussinesq Type Systems (`arXiv:2011.09543`)

Formalization in Lean 4 of Evgueni Dinvay, *"Travelling waves in the Boussinesq type systems"* (`arXiv:2011.09543v2`, `draft_03.tex`), proved inside `namespace Papers.arxiv_2011_09543` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Compiled source reference: Evgueni Dinvay, *"Travelling waves in the Boussinesq type systems"*, `arXiv:2011.09543v2` (`draft_03.tex`), DOI `10.1016/j.matpur.2022.04.006`, *Journal de Mathématiques Pures et Appliquées* (2022).

---

### 1. Sign of the Cubic Operator `T(v, v, v)` in Reducing Eq. (1.2) to Eq. (1.3) and Sections 5.1–5.4

- **Source location**: Section 1 reduction (`draft_03.tex:309`) and the Section 5 concrete formulas for the `(a, b, c, d)`-Boussinesq (`draft_03.tex:1688`), ASMP (`draft_03.tex:1749`), HP (`draft_03.tex:1785`), and DDK (`draft_03.tex:1843`) models.
- **Source statement**: After solving the second equation of Eq. (1.2) (`-ω K_d v + K_c η + v^2 / 2 = 0`) for `η = ω K_c⁻¹ K_d v - K_c⁻¹(v^2 / 2)`, `draft_03.tex:309` states that reducing Eq. (1.2) to Eq. (1.3) gives `T(v, v, v) = +K_b⁻¹ K_c K_d⁻¹(v K_c⁻¹ v^2 / 2)`. Lines 1688, 1749, 1785, and 1843 likewise display positive signs on `T` in Sections 5.1–5.4.
- **Note**: Substituting `η = ω K_c⁻¹ K_d v - K_c⁻¹(v^2 / 2)` into the first equation `-ω K_b η + K_a v + η v = 0` of Eq. (1.2) yields
  `-ω^2 K_b K_c⁻¹ K_d v + K_a v + (1/2) ω K_b K_c⁻¹(v^2) + ω (K_c⁻¹ K_d v) v - (1/2) v K_c⁻¹(v^2) = 0`.
  Multiplying through by `-K_b⁻¹ K_c K_d⁻¹` puts the quadratic terms on the right-hand side with positive coefficients `ω F v^2 + ω G(v H v)` and the cubic term with a negative coefficient:
  `T(v, v, v) = -(1/2) K_b⁻¹ K_c K_d⁻¹(v K_c⁻¹(v^2))`.
- **Witness (`Papers/arxiv_2011_09543/AsmpHpModels.lean`)**:
  For the ASMP system (`K_a = K`, `K_b = K_c = K_d = 1`), `asmp_pos_sign_mismatch` proves that for any nontrivial solution `v ≠ 0` of Eq. (1.3) with the literal positive-sign cubic operator `asmpT_pos(f, g, h) = (1/2) f g h`, setting `η = asmpEta ω v = ω v - v^2 / 2` leaves nonzero residual `-ω η + K v + η v = -v^3 ≠ 0` in the first equation of Eq. (1.2).
- **Formalized statements (`Papers/arxiv_2011_09543/{AbcdModel,AsmpHpModels,DdkModel}.lean`)**:
  - `solvesAbcdTravellingSys_iff_solvesSolitaryEq`, `solvesAsmpTravellingSys_iff_solvesSolitaryEq`, `solvesHpTravellingSys_iff_solvesSolitaryEq`, and `solvesDdkTravellingSys_iff_solvesSolitaryEq` establish exact equivalence between the coupled system Eq. (1.2) and Eq. (1.3) with the sign-corrected cubic operators (`abcdT`, `asmpT`, `hpT`, `ddkT`), and `*_travelling_wave_existence` deduce existence, local uniqueness, and `O_{H^s}(|ε|^{3/2})` KdV approximation for `(η^ε, v^ε)`.
  - `abcd_solitary_existence_pos`, `asmp_solitary_existence_pos`, `hp_solitary_existence_pos`, and `ddk_solitary_existence_pos` additionally confirm that Eq. (1.3) with the literal positive-sign cubic operators (`abcdT_pos`, `asmpT_pos`, `hpT_pos`, `ddkT_pos`) also admits branches with the same asymptotic rate.

---

### 2. Literal `L¹` Bound in Lemma 1 (Eq. (3.1)) for Negative Regularity Exponents

- **Source location**: Section 3, Lemma 1 / Eq. (3.1) (`draft_03.tex:815-844`).
- **Source statement**: For `a, b, c ∈ ℝ` satisfying `a + b + c > 1 / 2`, `a + b ≥ 0`, `a + c ≥ 0`, and `b + c ≥ 0`, Lemma 1 (Eq. (3.1)) writes `‖f g h‖_{L^1} ≲ ‖f‖_{H^a} ‖g‖_{H^b} ‖h‖_{H^c}` for all `f ∈ H^a(ℝ)`, `g ∈ H^b(ℝ)`, and `h ∈ H^c(ℝ)`.
- **Note**: When `min(a, b, c) < 0` (such as `(a, b, c) = (1, 1, -1)`, which arises in Corollary 1 at `s = 1`), elements of `H^c(ℝ)` are tempered distributions that need not be locally integrable functions, and even for smooth real-valued even Schwartz functions `φ, ψ, χ ∈ 𝓢(ℝ, ℝ)`, the `L¹` norm `∫ |φ(x) ψ(x) χ(x)| dx` is not controlled by `‖φ‖_{H^1} ‖ψ‖_{H^1} ‖χ‖_{H^{-1}}`. The true Selberg–Tesfahun estimate on the full regularity cone `a + b + c > 1 / 2`, `a + b, a + c, b + c ≥ 0` (which is what Corollaries 1 and 2 actually use via duality) is the signed trilinear pairing bound `|∫ f g h dx| ≲ ‖f‖_{H^a} ‖g‖_{H^b} ‖h‖_{H^c}`, while the literal `L¹` bound holds when `a, b, c ≥ 0`.
- **Witness (`Papers/arxiv_2011_09543/Section3FullSpace.lean`, `PaperLib/Analysis/Sobolev/SelbergTesfahun.lean`)**:
  - `selberg_tesfahun_literal_L1_false_evenReal` constructs real-valued even Schwartz functions `φ(x) = ψ(x) = e^{-π x^2}` and `χ_n(x) = cos(2π n x) e^{-π x^2}` (`n ∈ ℕ`), showing that `∫ |φ(x) ψ(x) χ_n(x)| dx ≥ (1 / 2) √(1 / 3) > 0` for all `n` whereas `‖χ_n‖_{H^{-1}(ℝ)} → 0` as `n → ∞` (with `not_exists_schwartz_L1_bound_one_one_neg_one` providing the complex-modulated counterpart in `PaperLib`).
- **Formalized statements (`Papers/arxiv_2011_09543/Section3FullSpace.lean`, `PaperLib/Analysis/Sobolev/SelbergTesfahun.lean`)**:
  - `selberg_tesfahun_trilinear_bound` (wrapping `BesselPotentialSpace.norm_selbergTesfahunTrilinear_le`) establishes the continuous trilinear pairing bound `‖selbergTesfahunTrilinear ... f g h‖ ≤ C ‖f‖_{H^a} ‖g‖_{H^b} ‖h‖_{H^c}` across the full regularity cone `a + b + c > 1 / 2`, `a + b, a + c, b + c ≥ 0`.
  - `selberg_tesfahun_nonneg_L1_bound` (wrapping `BesselPotentialSpace.exists_norm_mul_mul_L1_le`) establishes the literal `L¹` bound `∫ ‖f g h‖ ≤ C ‖f‖_{H^a} ‖g‖_{H^b} ‖h‖_{H^c}` whenever `a, b, c ≥ 0` and `a + b + c > 1 / 2`.

---

### 3. Theorem 1 Asymptotic Rate (`o_{H^s}(ε)`) and Sharpness Remark on Power-Law Rates

- **Source location**: Section 2, Assumption 2 and Theorem 1 (`draft_03.tex:773-802`), and Section 4, Eq. (4.2).
- **Source statement**: Under Assumptions 1 and 2 (`‖T_ε‖ ≲ |ε|^{-sₜ}` and `‖T_ε(σ, σ, σ)‖_{H^s} = o(1/ε)` as `ε → 0` for some `sₜ < 2`), Theorem 1 of `draft_03.tex` (`arXiv:2011.09543v2`) asserts existence, local uniqueness, and `V^ε = σ + o_{H^s}(ε)` for `s ≥ 1`.
- **Formalized statements (`Papers/arxiv_2011_09543/MainTheorem.lean`)**:
  - `main_theorem` formalizes Theorem 1 of `draft_03.tex` verbatim under Assumptions 1 and 2 alone, proving `Tendsto (fun ε ↦ ‖V ε - σ‖ / |ε|) (𝓝[≠] 0) (𝓝 0)`.
  - `main_theorem_unconditional` proves the strictly stronger unconditional bound `‖V^ε - σ‖_{H^s} ≤ C (|ε|^{(3 - 2β)/(2 - β)} + ε^2 ‖T_ε(σ, σ, σ)‖_{H^s})` under Assumptions 1 and 2 alone, from which `main_theorem` follows directly.
  - `main_theorem_repaired` refines the estimate to `O_{H^s}(|ε|^{(3 - 2β)/(2 - β)} + |ε|^{4 - 2 max(sₕ, sₜ)})` under the sharp additional hypothesis `ε^2 ‖T_ε(σ, σ, σ)‖_{H^s} ≤ C_T (|ε|^{(3 - 2β)/(2 - β)} + |ε|^{4 - 2 max(sₕ, sₜ)})`.
  - `main_theorem_of_soliton_bound` yields `O_{H^s}(|ε|^{(3 - 2β)/(2 - β)})` whenever `‖T_ε(σ, σ, σ)‖_{H^s} = O(1)` (which holds in all four Section 5 applications).
- **Sharpness remark (`Papers/arxiv_2011_09543/Counterexample.lean`)**:
  `Counterexample.lean` shows that Theorem 1's `o_{H^s}(ε)` conclusion is sharp in the sense that Assumptions 1 and 2 alone do not force the stronger quantitative power-law rate `O_{H^s}(|ε|^{(3 - 2β)/(2 - β)} + |ε|^{4 - 2 max(sₕ, sₜ)})`. Taking the smooth ASMP symbol quadruple `(whithamM, asmpF, asmpG, asmpH)` (`β = 0`, `sₕ = 0`, `γ = 9 / 2`) at `s = 1`, we define `ceEll : H_e^1(ℝ) →L[ℝ] ℝ` via `L²(ℝ)` pairing with `g₀(x) = |x|^{-5/8} 1_{|x| ≥ 1} ∈ L²(ℝ)` and `ceT(f, g, h) := (ceEll f * ceEll g) • h`. Here `isAdmissibleTrilinearOp_ceT` verifies Assumption 2 with `sₜ = 1 < 2` (so `main_theorem` applies and `ceT` satisfies Theorem 1's `V^ε = σ + o_{H^1}(ε)` bound), while `ε^2 ‖(ceT)_ε(σ, σ, σ)‖_{H^1} ~ ε^{5/4}`, and `main_theorem_literal_rate_false` / `main_theorem_literal_rate_false_twosided` prove that no branch solving Eq. (1.3) on `(0, ε₀)` can satisfy `‖V^ε - σ‖_{H^1} ≤ C (|ε|^{3/2} + |ε|^2)`.

## Source & Attribution

- **Title**: *Travelling waves in the Boussinesq type systems*
- **Author(s)**: Evgueni Dinvay
- **Copyright**: Copyright © 2022 Evgueni Dinvay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.09543 (`arXiv:2011.09543v2`); DOI: https://doi.org/10.1016/j.matpur.2022.04.006; Journal de Mathématiques Pures et Appliquées
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every theorem in `Papers/arxiv_2011_09543/` depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), verified with `lake exe axioms --module Papers.arxiv_2011_09543`.
- **Canonical carriers**: Solutions, multipliers, and solitons live in the full complex Bessel-potential spaces `H^s(ℝ) = BesselPotentialSpace ℝ ℂ s 2` and the even real subspaces `EvenRealBesselSpace s` (`H_e^s(ℝ) ⊆ H^s(ℝ)`) from `TauCeti.Analysis.Sobolev.BesselPotential.*` and `PaperLib.Analysis.Sobolev.EvenRealBessel.*`, with product bounds from `PaperLib.Analysis.Sobolev.SelbergTesfahun` and the implicit function theorem from `PaperLib.Analysis.Calculus.PointwiseImplicit`.
- **Formalization notes summary**:
  1. **Sign of `T(v, v, v)` from Eq. (1.2)** (`draft_03.tex:309, 1688, 1749, 1785, 1843`): Eliminating `η` in Eq. (1.2) yields a negative sign on the cubic operator `T(v, v, v)`. Each Section 5 module proves exact system equivalence and coupled travelling-wave existence for the sign-corrected cubic operator (`abcdT`, `asmpT`, `hpT`, `ddkT`), proves an explicit mismatch theorem for ASMP (`asmp_pos_sign_mismatch`), and also proves solitary-wave existence for Eq. (1.3) with the literal positive-sign operators (`*_solitary_existence_pos`).
  2. **Literal `L¹` bound in Lemma 1 / Eq. (3.1)** (`draft_03.tex:815-844`): Eq. (3.1) writes `‖f g h‖_{L^1} ≲ ‖f‖_{H^a} ‖g‖_{H^b} ‖h‖_{H^c}` on the full cone `a + b + c > 1 / 2`, `a + b, a + c, b + c ≥ 0`. When `min(a, b, c) < 0` (such as `(1, 1, -1)`), we record the counterexample on real-valued even Schwartz functions (`selberg_tesfahun_literal_L1_false_evenReal`), prove the signed trilinear pairing bound on the full cone (`selberg_tesfahun_trilinear_bound`), and prove the literal `L¹` bound for `a, b, c ≥ 0` (`selberg_tesfahun_nonneg_L1_bound`).
  3. **Theorem 1 `o_{H^s}(ε)` rate and sharpness** (`draft_03.tex:773-802`, Eq. (4.2)): We formalize Theorem 1 verbatim (`main_theorem`) from the strictly stronger unconditional bound `main_theorem_unconditional`, establish quantitative power-law refinements (`main_theorem_repaired`, `main_theorem_of_soliton_bound`), and show in `Counterexample.lean` that Assumptions 1 and 2 alone do not yield the stronger power-law rate `O_{H^s}(|ε|^{(3-2β)/(2-β)} + |ε|^{4 - 2 max(sₕ, sₜ)})` without an extra bound on `ε^2 ‖T_ε(σ, σ, σ)‖_{H^s}`.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root re-export | `Papers/arxiv_2011_09543.lean` | Public exports of all 13 submodules |
| §1–§2: Solitary equation Eq. (1.3) | `PhiMap.lean` | `SolvesSolitaryEq`, `SolvesSolitaryEqGeneral` |
| §2: Assumption 1, Eqs. (2.7)–(2.8) | `Symbols.lean` | `IsAdmissibleSymbolQuadruple`, `gamma`, `waveSpeed`, `exists_isAdmissibleSymbolQuadruple`, `exists_not_isAdmissibleSymbolQuadruple` |
| §2: Assumption 2 & multipliers | `Operators.lean` | `rescaleSymbol`, `physMultOp`, `opM`/`opF`/`opG`/`opG0`/`opH`, `invSumOpEps`, `invDiffScaledOpEps`, `invSqDiffScaledOpEps`, `rescaleTrilinear`, `IsAdmissibleTrilinearOp`, `cubicAlgMul`, `exists_not_isAdmissibleTrilinearOp` |
| §3: Lemma 1 (Eq. (3.1)), Corollaries 1–2 (`H^s` & `H_e^s`) | `Section3FullSpace.lean`, `Preliminaries.lean` | `selberg_tesfahun_trilinear_bound`, `selberg_tesfahun_nonneg_L1_bound`, `selberg_tesfahun_literal_L1_false_evenReal`, `physBesselFullConjMul`, `norm_physBesselFullConjMul_le`, `fullBilinearGHEps`, `exists_norm_fullBilinearGHEps_le`, `bilinearGH`, `bilinearGHEps`, `exists_norm_bilinearGHEps_le`, `exists_norm_bilinearGHEps_soliton_le`, `exists_norm_physBessel_inv_two_bilinearGHEps_sub_le` |
| §3: Lemma 2, Corollary 3 (`H^s` & `H_e^s`) | `Symbols.lean`, `Section3FullSpace.lean`, `Preliminaries.lean` | `symbol_diff_bessel_bound`, `inv_waveSpeed_add_symbol_bessel_bound`, `exists_norm_physBesselFull_inv_two_sub_const_le`, `exists_norm_physBessel_inv_two_sub_const_le`, `exists_norm_physBesselFull_inv_two_invSumOp_sub_le`, `exists_norm_physBessel_inv_two_invSumOp_sub_le` |
| §3: Lemmas 3–4, Eqs. (3.2)–(3.3) (`H^s` & `H_e^s`) | `Symbols.lean`, `Section3FullSpace.lean`, `Preliminaries.lean` | `stefanov_wright_resolvent_bound`, `exists_norm_fullInvDiffScaledOp_sub_le`, `exists_norm_invDiffScaledOp_sub_le`, `exists_norm_invSqDiffScaledOp_le`, `kdvLinearizedEquiv_isInvertible` |
| §4: Fixed-point map Eqs. (4.1)–(4.2) | `PhiMap.lean` | `phiMap`, `phiVertDeriv`, `solvesSolitaryEq_iff_phiMap_zero`, `hasFDerivAt_phiMap`, `exists_norm_phiMap_sub_kdv_le`, `exists_norm_phiMap_soliton_le`, `continuousAt_phiMap_soliton` |
| §2 & §4: Theorem 1 | `MainTheorem.lean` | `continuousAt_phiVertDeriv`, `main_theorem`, `main_theorem_unconditional`, `main_theorem_repaired`, `main_theorem_of_soliton_bound` |
| §5: Whitham kernel Eq. (5.5) and `√K` | `WhithamSymbols.lean`, `WhithamOperators.lean` | `whithamK`, `whithamM`, `iteratedDeriv_two_whithamM_zero`, `isAdmissibleSymbolQuadruple_whitham`, `whithamKOp`, `whithamKSmoothOp`, `whithamKInvOp`, `whithamKSqSmoothOp` |
| §5.1: `(a, b, c, d)`-Boussinesq systems, Eqs. (5.1)–(5.4) | `AbcdSymbols.lean`, `AbcdModel.lean` | `abcdM`/`F`/`G`/`H`, `IsAbcdAdmissible`, `exists_isAdmissibleSymbolQuadruple_abcd`, `abcdT`, `abcdT_pos`, `SolvesAbcdTravellingSys`, `solvesAbcdTravellingSys_iff_solvesSolitaryEq`, `abcd_travelling_wave_existence`, `abcd_solitary_existence_pos`, `exists_isAbcdAdmissible` |
| §5.2–§5.3: ASMP and Hur–Pandey (HP) models | `AsmpHpModels.lean` | `asmpF`/`G`/`H`/`T`/`T_pos`, `SolvesAsmpTravellingSys`, `asmp_pos_sign_mismatch`, `asmp_travelling_wave_existence`, `asmp_solitary_existence_pos`; `hpF`/`G`/`H`/`T`/`T_pos`, `SolvesHpTravellingSys`, `hp_travelling_wave_existence`, `hp_solitary_existence_pos` |
| §5.4: Dinvay–Dutykh–Kalisch (DDK) model | `DdkModel.lean` | `ddkF`/`G`/`H`/`T`/`T_pos`, `SolvesDdkTravellingSys`, `solvesDdkTravellingSys_iff_solvesSolitaryEq`, `ddk_travelling_wave_existence`, `ddk_solitary_existence_pos` |
| Sharpness remark on power-law rates | `Counterexample.lean` | `ceEll`, `ceT`, `isAdmissibleTrilinearOp_ceT`, `main_theorem_literal_rate_false`, `main_theorem_literal_rate_false_twosided` |
