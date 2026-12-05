# Bump attractors and waves in networks of leaky integrate-and-fire neurons

Lean 4 formalization of the analytical framework of D. Avitabile, J. L. Davis, and K. C. A.
Wedgwood, *Bump attractors and waves in networks of leaky integrate-and-fire neurons*
(`arXiv:2009.07960v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

All citations below refer to the compiled LaTeX source `da-jd-kw-SIREV.tex` of
`arXiv:2009.07960v2` (D. Avitabile, J. L. Davis, and K. C. A. Wedgwood, *Bump attractors and waves
in networks of leaky integrate-and-fire neurons*, updated 2021-12-14). Each item below is backed by
a compiling counterexample on an explicit travelling-wave solution built from the paper's
exponential coupling functions (eq. (2.3)) together with a proved amended statement, all under
standard Lean axioms.

---

### 1. Synaptic profile formula (eq. (3.11), Section 3.3, `da-jd-kw-SIREV.tex:1148-1155`)

- **Source statement (`arXiv:2009.07960v2`, `da-jd-kw-SIREV.tex:1148-1155`)**: Following
  Proposition 3.6, the text defines `s_m(x, t) = ∑_{j ∈ ℕ_m} (S τ_j)(x, t)` and states that in a
  `TW_m` this satisfies `s_m(x, t) = σ_m(c t - x; c, T)` with
  `σ_m(ξ; c, T) = (1 / c) ∑_{j=1}^m ∫_0^∞ w(y - ξ + c T_j) p(y / c) dy` (eq. (3.11)).
- **Note**: Two distinct quantities are conflated here:
  1. `∑_j (S τ_j)(x, t)` is the time-filtered synaptic contribution to the voltage, which includes
     the outer exponential convolution `(1 / c) ∫_{-∞}^ξ exp((z - ξ) / c) (⋯) dz` from eq. (3.10).
  2. The unfiltered continuum synaptic input `∑_j ∫_{-∞}^∞ w(x - y) α(t - τ_j(y)) dy` (the
     continuum analogue of `s_i(t)` in eq. (2.5)) reduces under `u = c(t - T_j) - y` (unit
     Jacobian) to `∑_j ∫_0^∞ w(u - ξ + c T_j) p(u / c) du` with no `1 / c` prefactor.
- **Counterexample (`Papers.arxiv_2009_07960.erratum_sigXi_counterexample`, `Witnesses.lean`)**:
  On the explicit `TW_1` solution with `w(x) = (1/5) exp(-|x|)`, `p(t) = exp(-t)`, `I = 19/20`,
  `c = 1`, `T = (0)` (`tw1_isTravellingWave`), we have
  `∑_j (S τ_j)(0, 0) = 1 / 20`, whereas `σ_1(0; 1, 0) = 1 / 10 ≠ 1 / 20`.
- **Amended statements (`TravellingWaves.lean`)**:
  - `unfilteredSynapticInput_twFiringFun`:
    `∑_j ∫_ℝ w(x - y) α(t - τ_j(y)) dy = ∑_j ∫_0^∞ w(y - (c t - x) + c T_j) p(y / c) dy`.
  - `filteredSynapticSum_twFiringFun`:
    `∑_j (S τ_j)(x, t) = (1 / c) ∫_{-∞}^{c t - x} exp((z - (c t - x)) / c) * (unfilteredSynapticProfile w p c T z) dz`.

---

### 2. Sign in the `m = 1` speed compatibility condition (Section 3.4, `da-jd-kw-SIREV.tex:1195-1200`)

- **Source statement (`arXiv:2009.07960v2`, `da-jd-kw-SIREV.tex:1195-1200`)**: For `m = 1` with
  `T_1 = 0`, the threshold condition `ν_1(0^-; c, 0) = 1` from Problem 3.7 (eqs. (3.12)–(3.13)) is
  written as `c ∫_{-∞}^0 ∫_0^∞ exp(s) w(c(y - s)) p(y) dy ds = I - 1`.
- **Note**: Substituting `ξ = 0`, `T_1 = 0` into eq. (3.10) gives
  `I + c ∫_{-∞}^0 ∫_0^∞ exp(s) w(c(y - s)) p(y) dy ds = 1`, so the right-hand side is `1 - I`
  rather than `I - 1` (in particular, in the excitable regime `I < 1` with `w > 0, p > 0`, the
  left-hand side is positive while `I - 1 < 0`).
- **Counterexample (`Papers.arxiv_2009_07960.erratum_m1_compat_sign_counterexample`,
  `Witnesses.lean`)**: On `tw1_isTravellingWave` (`I = 19/20`, `c = 1`), the integral evaluates to
  `1 / 20 = 1 - I ≠ -1 / 20 = I - 1`.
- **Amended statement (`Papers.arxiv_2009_07960.coarseTW_one_compat_iff`,
  `TravellingWaves.lean`)**: Under `CouplingHyp w p η`, `0 < c`, and `T 0 = 0`,
  `ν_1(0^-; c, T) = 1` if and only if
  `c ∫_{-∞}^0 ∫_0^∞ exp(s) w(c(y - s)) p(y) dy ds = 1 - I`.

---

### 3. Omitted `exp(T_{ji})` factor in the linearised operator `L` (Lemma D.1 and Lemma D.4 Part 1, Appendix D, `da-jd-kw-SIREV.tex:2171-2197, 2341-2364, 2459-2482`)

- **Source statement (`arXiv:2009.07960v2`, `da-jd-kw-SIREV.tex:2175-2180, 2357-2363, 2469-2482`)**:
  In Lemma D.1, the linearised operator is stated as
  `(L φ)_i = ∑_{j ∈ ℕ_m} [ (φ_i - φ_j) 1_{j < i} + ∫_{c T_{ji}}^∞ e^{-y/c} w(y) ψ_{ij}(y) (φ_i - φ_j(· - y)) dy ]`,
  without a factor `e^{T_{ji}}` inside the sum over `j`. In the Appendix D derivation (lines
  2341–2356), the individual `j`-th contributions of `S` and `R` correctly carry `e^{T_{ji}}`,
  after which line 2358 divides the sum over `j` by `ε e^{T_{ji}}`. In Lemma D.4 (lines
  2469–2482), however, the Evans matrix `M_{ij}(z)` retains the factor `e^{T_{ji}}`, and Part 1
  asserts that for any root `λ` of `E(z) = det(D - M(z))` there exists a nonzero
  `Φ ∈ ker(D - M(λ))` with `Φ e^{λ x} ∈ ker L`.
- **Note**: For `m ≥ 2`, `e^{T_{ji}} = e^{T_j - T_i}` depends on the summation index `j`
  and cannot be factored out of `∑_j`. Omitting `e^{T_{ji}}` inside the sum breaks both the
  linearisation of `V_m` (Lemma D.1 Part 2) and the spectral correspondence
  `(L(Φ e^{λ ·}))(x) = e^{λ x}(D - M(λ))Φ` (Lemma D.4 Part 1) whenever `m ≥ 2`. (In
  addition, lines 2185–2186 write the domain of `ψ_{ij}` as `[c T_{ij}, ∞)` and `i, j ∈ ℕ_n`,
  whereas the integral and proof at line 2208 use `[c T_{ji}, ∞)` and `ℕ_m`.)
- **Counterexample (`Papers.arxiv_2009_07960.erratum_linearVM_missing_expT_counterexample`,
  `ErrataCounterexamples.lean`)**: On the explicit `TW_2` solution with `w(x) = (1/10) exp(-|x|)`,
  `p(t) = exp(-t)`, `c = 1`, `T = (0, 4)`, `I = 1 - (1 + exp(-4)) / 40`, and `η = 1/2`
  (`tw2_isTravellingWave`), `E` has a real root `λ ∈ (-1/2, -1/5) ⊂ 𝔻_{-1/2, 1/2}` such that for
  every nonzero `Φ ∈ ker(D - M(λ))`, the printed operator without `e^{T_{ji}}` satisfies
  `(L_printed (Φ e^{λ ·}))_0(0) ≠ 0`, whereas the repaired operator with `e^{T_{ji}}` annihilates
  `Φ e^{λ ·}`.
- **Amended statements (`Linearization.lean`, `Stability.lean`)**: Defining
  `(L φ)_i(x) = ∑_j e^{T_{ji}} [ (φ_i(x) - φ_j(x)) 1_{j < i} + ∫_{c T_{ji}}^∞ e^{-y/c} w(y) ψ_{ij}(y) (φ_i(x) - φ_j(x - y)) dy ]`
  (`linearVMFun`, `linearVMOp`) makes Lemma D.1 Part 1 (`linearVMOp`), Lemma D.1 Part 2
  (`hasDerivAt_voltageMapping_perturb`, `linearVM_eq_zero_of_perturbed_solutions`,
  `voltageMapping_perturb_isBigO_sq_of_bounded`), and Lemma D.4 Part 1
  (`linearVMOp_expMode`, `twStability_part1`) all hold simultaneously with the paper's exact
  matrices `M(z)` and `D`.

---

### 4. Boundedness hypothesis for the `O(ε²)` linearisation remainder (Lemma D.1 Part 2, Appendix D, `da-jd-kw-SIREV.tex:2191-2196, 2341-2364`)

- **Source statement (`arXiv:2009.07960v2`, `da-jd-kw-SIREV.tex:2191-2196, 2341-2364`)**:
  Lemma D.1 Part 2 states that for `0 < ε ≪ 1` and any `φ ∈ C_η(ℝ, ℝ^m)`, if `τ + ε φ` are firing
  functions of an `m`-spike CIFM solution, then `0 = L φ + O(ε)` on `ℝ` (eq. (D.1)), derived from
  second-order `O(ε²)` expansions of `S` and `R` (lines 2341–2356).
- **Note**: The pointwise Gateaux derivative at `ε = 0` (`hasDerivAt_voltageMapping_perturb`) and
  the resulting first-order linearised identity `L φ = 0` for perturbed solution families
  (`linearVM_eq_zero_of_perturbed_solutions`) hold for every `φ ∈ C_η(ℝ, ℝ^m)` without any
  boundedness assumption. However, the stronger quantitative second-order remainder estimate
  `(V_m(τ + ε φ) - V_m(τ) - ε L φ)_i(x) = O(ε²)` as `ε → 0` does not hold for arbitrary unbounded
  perturbations in `C_η(ℝ, ℝ^m)`: when `φ(y)` grows exponentially like `e^{η y}`, the shifted
  causal argument in `(S(τ_j + ε φ_j))(x, τ_i(x) + ε φ_i(x))` crosses `0` at large `y`, producing
  a positive tail contribution that dominates `ε²` whenever `η > 1/2`.
- **Counterexample (`Papers.arxiv_2009_07960.erratum_linearVM_unbounded_not_isBigO_sq`,
  `ErrataCounterexamples.lean`)**: On `tw1_isTravellingWave` (`w(x) = (1/5) exp(-|x|)`,
  `p(t) = exp(-t)`, `I = 19/20`, `c = 1`, `T = (0)`, satisfying Hypothesis 3.1 with `η = 3/4`),
  the unbounded perturbation `φ(y) = (-exp((3/4) y)) ∈ C_{3/4}(ℝ, ℝ)` has second-order remainder
  at `(x, i) = (0, 0)` that is not `O(ε²)` as `ε → 0`.
- **Formalized statements (`Linearization.lean`)**:
  - `hasDerivAt_voltageMapping_perturb` and `linearVM_eq_zero_of_perturbed_solutions` hold for all
    `φ ∈ C_η(ℝ, ℝ^m)` without boundedness.
  - `voltageMapping_perturb_isBigO_sq_of_bounded` establishes the quantitative `O(ε²)` remainder
    under the explicit boundedness hypothesis `∃ M, ∀ y, ‖φ y‖ ≤ M`.

---

### 5. Initial-phase vanishing for oscillatory modes (Definition D.3 and Lemma D.4 Part 3, Appendix D, `da-jd-kw-SIREV.tex:2431-2441, 2488-2490, 2542-2561`)

- **Source statement (`arXiv:2009.07960v2`, `da-jd-kw-SIREV.tex:2431-2441, 2488-2490, 2542-2561`)**:
  Definition D.3 requires that for every `ε > 0` there exists `δ > 0` such that
  `|φ_i(-c T_i)| < δ` implies `|φ_i(x)| < ε` for all `(i, x) ∈ ℕ_m × (-c T_i, ∞)`. Lemma D.4
  Part 3 asserts that if `λ ∈ 𝔻_{-η, 0} \ i ℝ` is a root of `E`, then `TW_m` is asymptotically
  linearly stable to perturbations `φ(x) = Φ e^{λ x} + Φ^* e^{λ^* x}` (with
  `Φ ∈ ker(D - M(λ))`).
- **Note**: When `λ = μ + i ω` has `ω ≠ 0`, a nonzero eigenvector `Φ ∈ ker(D - M(λ))` can
  satisfy `Re(Φ_i e^{-λ c T_i}) = 0` for a component with `Φ_i ≠ 0`. For such a phase, the real
  perturbation `φ_i(x) = 2 Re(Φ_i e^{λ x})` vanishes at the initial point `x = -c T_i` (so
  `|φ_i(-c T_i)| = 0 < δ` for every `δ > 0`) while attaining nonzero amplitude on `(-c T_i, ∞)`,
  violating the implication `|φ_i(-c T_i)| < δ → |φ_i(x)| < ε` of Definition D.3. In Appendix D
  (eq. (D.8) and line 2553), the proof instead controls the complex mode amplitude `|Φ|_∞ < ε / K`.
- **Counterexample (`Papers.arxiv_2009_07960.erratum_stability_phase_counterexample`,
  `ErrataCounterexamples.lean`)**: On the explicit Mexican-hat `TW_1` solution with
  `w(x) = (3/20) exp(-4|x|) - (2/25) exp(-3|x|)`, `p(t) = exp(-t)`, `I = 999/1000`, `c = 1`,
  `T = (0)`, and `η = 29/10` (`mexicanHat_tw1_isTravellingWave`), `E` has a non-real root
  `λ = μ + i ω ∈ 𝔻_{-29/10, 0} \ i ℝ` with `ω > 0`. Choosing `Φ = (i) ∈ ker(D - M(λ))` gives
  `φ(x) = -2 e^{μ x} sin(ω x) ∈ ker L` with `φ(0) = 0` and `|φ(π / (2 ω))| = 2 e^{μ π / (2 ω)} > 0`,
  refuting `IsLinearlyStableTo` and `IsAsymptoticallyLinearlyStableTo` for `φ`.
- **Amended statements (`Stability.lean`)**: For any root `λ ∈ 𝔻_{-η, 0} \ i ℝ` of `E`,
  1. `realExpMode_bound_and_tendsto`: uniform mode-amplitude stability (`‖Φ‖ < δ → ‖φ_i(x)‖ < ε`
     for all `x > -c T_i`, matching eq. (D.8) and line 2553) together with `‖φ(x)‖ → 0` as `x → ∞`;
  2. `twStability_part3_complex`: Definition D.3 holds literally with `δ = ε` for the complex
     eigenmode family `{ Φ e^{λ ·} : Φ ∈ ker(D - M(λ)) }`;
  3. `twStability_part3_real_of_im_zero`: Definition D.3 holds literally with `δ = ε` for the full
     real eigenmode family `{ Φ e^{λ ·} + Φ^* e^{λ^* ·} }` whenever `Im λ = 0`;
  4. `twStability_part3_real_ray_of_phase` and `exists_rotated_eigenvector_nonvanishing_phase`:
     for every `λ ∈ 𝔻_{-η, 0} \ i ℝ` and every `Φ ∈ ker(D - M(λ))` satisfying the non-vanishing
     initial phase condition `∀ i, Φ_i ≠ 0 → Re(Φ_i e^{-λ c T_i}) ≠ 0` (which can always be
     achieved by rotating any nonzero `Φ₀` by a unit scalar `e^{i θ}`), Definition D.3 and
     asymptotic decay hold along the real ray `{ s (Φ e^{λ ·} + Φ^* e^{λ^* ·}) : s ∈ ℝ }`.

## Source & Attribution

- **Title**: *Bump attractors and waves in networks of leaky integrate-and-fire neurons*
- **Author(s)**: D. Avitabile, J. L. Davis, K. C. A. Wedgwood
- **Copyright**: Copyright © 2020 D. Avitabile, J. L. Davis, K. C. A. Wedgwood (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.07960 (`arXiv:2009.07960v2`, updated 2021-12-14); arXiv math.DS (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, coupling hypotheses, lemmas, propositions,
corollaries, and bifurcation problem formulations in `arXiv:2009.07960v2` under standard Lean
axioms, with no extra axioms or unproved assumptions:

- The homogeneous equilibrium and linear stability of the autonomous discrete integrate-and-fire
  model (Section 2, eq. (2.8)) and verification that the concrete exponential coupling kernels
  (eq. (2.3)) satisfy the standing coupling hypotheses (Hypothesis 3.1).
- The continuous integrate-and-fire model (CIFM) `m`-spike solution framework (Definition 3.2),
  synaptic and reset operators `S` and `R` (Definition 3.3), mapping properties
  `S : C(ℝ) → BC(ℝ²)` and `R : C(ℝ) → B(ℝ²)` (Lemma A.1), the voltage-mapping characterization
  (Proposition 3.4), and left-limit threshold equivalence (Corollary B.1) (Section 3.1–3.2,
  Appendices A–B).
- Multi-spike travelling waves `TW_m` (Definition 3.5), reflection symmetry `x ↦ -x`, the closed
  travelling-wave profile `ν_m(ξ; c, T)` (Proposition 3.6, eq. (3.10), Proposition C.1), phase
  invariance, equivalence with the coarse root-finding problem (Problem 3.7), the `m = 1` speed
  compatibility relation, and the grazing-point problem (Problem E.1) (Section 3.3–3.4,
  Appendices C and E).
- Linearisation of the voltage mapping around a `TW_m` (Lemma D.1): the exponentially weighted
  Banach space `C_η(ℝ, ℂ^m)` (`ExpWeightedMap`), `ℂ`-linearity and boundedness of `L` on
  `C_η(ℝ, ℂ^m)`, exact Gateaux differentiability for all perturbations `φ ∈ C_η(ℝ, ℝ^m)`, and
  quantitative `O(ε²)` Taylor expansion for bounded perturbations (Section 3.1, Appendix D).
- Spectral stability via Definition D.3 and Lemma D.4 (Evans matrix `M(z)` and determinant
  `E(z) = det(D - M(z))`, eq. (D.7)): conjugate symmetry, the translational zero mode, sharp
  left-half-plane stability results, and the Hopf bifurcation problem (Problem E.2) (Appendices D
  and E).
- Explicit closed-form `TW_1`, `TW_2`, and Mexican-hat `TW_1` solutions constructed from eq. (2.3),
  establishing joint non-vacuity of the main hypotheses and providing compiling counterexamples for
  the five statement discrepancies documented in `## Formalization Notes`.

Numerical time-stepping simulations of the discrete model, pseudo-arclength continuation curves,
composite-wave collision plots, and empirical bump-attractor speed statistics in Sections 2, 4,
and 5 are computational illustrations rather than formal theorems and are outside the scope of this
formalization.

## Section-to-Module Mapping

| Paper section / items (`arXiv:2009.07960v2`) | Lean module (`Papers.arxiv_2009_07960.*`) | Key declarations |
|:--- |:--- |:--- |
| §3.1 (`C_η(ℝ, ℂ^m)`, `da-jd-kw-SIREV.tex:939-956`) | `WeightedSpace` | `MemExpWeighted`, `ExpWeightedMap`, `ExpWeightedMap.mkOfBound`, `ExpWeightedMap.toWeightedBCF` |
| §2 (eq. (2.3)), §3.1–3.4 (Hypothesis 3.1, Definition 3.2, Definition 3.3, Definition 3.5, eq. (3.10), Problem 3.7), App. E (Problem E.1) | `Defs` | `heaviside`, `alpha`, `MemWeightedL1`, `weightedL1Norm`, `CouplingHyp`, `firingSet`, `synapticOp`, `resetOp`, `voltageMapping`, `IsMSpikeSolution`, `twFiringFun`, `IsTravellingWave`, `nuProfile`, `IsCoarseTWSolution`, `IsGrazingPoint`, `couplingHyp_expKernel_expPostSynaptic` |
| §2 (eq. (2.8), `da-jd-kw-SIREV.tex:835-838`), §3.2 (Proposition 3.4), App. A–B (Lemma A.1, Corollary B.1) | `VoltageMapping` | `difmRhs_eq_zero_iff`, `difmSolution_hasDerivAt`, `difmSolution_tendsto_eq`, `synapticOp_eq_integral_psiTime`, `psiTime_sub_le`, `resetOp_isBounded`, `synapticOp_continuous`, `synapticOpBCF`, `exists_mSpikeSolution_iff`, `voltageMapping_eq_one_on_firingSet_iff_leftLimit` |
| §3.3–3.4 (Proposition 3.6, eq. (3.11), Problem 3.7, `m = 1` compat.), App. C (Proposition C.1), App. E (Problem E.1) | `TravellingWaves` | `isTravellingWave_reflect`, `voltageMapping_twFiringFun`, `unfilteredSynapticInput_twFiringFun`, `filteredSynapticSum_twFiringFun`, `nuProfile_add`, `isCoarseTWSolution_iff_isTravellingWave_phaseZero`, `exists_isCoarseTWSolution_of_isTravellingWave`, `coarseTW_one_compat_iff`, `IsGrazingPoint.not_isCoarseTWSolution` |
| App. D (Lemma D.1 Parts 1 & 2, eq. (D.1)) | `Linearization` | `psiKernel`, `psiKernel_eq_ibp`, `exp_neg_div_mul_abs_psiKernel_le`, `linearVMFun`, `printedLinearVMFun`, `linearVMOp`, `linearVMOp_complex_smul`, `hasDerivAt_voltageMapping_perturb`, `linearVM_eq_zero_of_perturbed_solutions`, `voltageMapping_perturb_isBigO_sq_of_bounded` |
| App. D (Definition D.3, Lemma D.4 Parts 1–3, eqs. (D.7)–(D.8)), App. E (Problem E.2) | `Stability` | `strip`, `evansMatrix`, `evansDiag`, `evansFun`, `expMode`, `realExpMode`, `constMode`, `IsLinearlyStableTo`, `IsLinearlyStableFamily`, `evansFun_conj`, `linearVMOp_expMode`, `twStability_part1`, `twStability_part2`, `realExpMode_bound_and_tendsto`, `twStability_part3_complex`, `twStability_part3_real_of_im_zero`, `twStability_part3_real_ray_of_phase`, `exists_rotated_eigenvector_nonvanishing_phase`, `IsHopfPoint` |
| Explicit `TW_1`, `TW_2`, Mexican-hat `TW_1` witnesses & Notes #1–#2 | `Witnesses` | `nuProfile_expKernel_one`, `tw1_isTravellingWave`, `tw2_isTravellingWave`, `mexicanHat_tw1_isTravellingWave`, `erratum_sigXi_counterexample`, `erratum_m1_compat_sign_counterexample` |
| Explicit Evans functions & Notes #3–#5 | `ErrataCounterexamples` | `psiKernel_expPostSynaptic_one`, `evansFun_mexicanHat_eq`, `erratum_linearVM_missing_expT_counterexample`, `erratum_linearVM_unbounded_not_isBigO_sq`, `erratum_stability_phase_counterexample` |
