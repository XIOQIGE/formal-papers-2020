# Localised time-periodic solutions of discrete nonlinear Klein-Gordon systems with convex on-site potentials (`arXiv:2011.09738v1`)

Lean 4 formalization of Dirk Hennig's preprint *Localised time-periodic solutions of discrete nonlinear Klein-Gordon systems with convex on-site potentials* (`arXiv:2011.09738v1`, 19 November 2020), constructed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. All Lean declarations live inside `namespace Papers.arxiv_2011_09738`.

Because the preprint's headline existence theorem (`Theorem (eq:As)`, `main.tex:139-147`) and several functional-analytic steps in its proof fail as stated under Condition **A** and $\Omega^2 > 1 + 4\kappa$ alone, this formalization proves explicit machine-checked counterexamples refuting `Theorem (eq:As)` and its non-compactness/differentiability/pointwise-Fourier subclaims (see `## Refuted Key Results` and [Formalization Notes](#formalization-notes)), proves all sound definitions, operator bounds, 1D Sobolev embedding `X^2 ↪ C^1`, and Remark (i) `C^3` regularity bootstrap, and formalizes repaired weak-coupling breather existence and Remark (ii) exponential spatial decay around non-degenerate anti-integrable seed orbits.

## Source & Attribution

- **Title**: *Localised time-periodic solutions of discrete nonlinear Klein-Gordon systems with convex on-site potentials*
- **Author(s)**: Dirk Hennig
- **Copyright**: Copyright © 2020 Dirk Hennig (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.09738 (`arXiv:2011.09738v1`); arXiv nlin.PS (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- Theorem 1 (main.tex:139, arXiv:2011.09738v1) (the paper's sole unnumbered `Theorem`, carrying display equation `(10)` / ): refuted by `Papers.arxiv_2011_09738.main_theorem_refuted` and `Papers.arxiv_2011_09738.main_theorem_nonlinear_refuted` (with standing-hypothesis non-vacuity `Papers.arxiv_2011_09738.standing_hypotheses_nonvacuous`, plus `Papers.arxiv_2011_09738.counterexample_harmonic_potential`, `Papers.arxiv_2011_09738.counterexample_harmonic_potential_concrete`, `Papers.arxiv_2011_09738.counterexample_high_frequency`, and `Papers.arxiv_2011_09738.counterexample_high_frequency_saturable`; see [Formalization Notes](#formalization-notes)). The claim asserts that Condition **A** and $\Omega^2 > 1 + 4\kappa$ guarantee a nonzero $T$-periodic ($T = 2\pi/\Omega$) solution $q \in H^2([0, T]; \ell^2(\mathbb{Z}))$ with zero time average; this fails for `harmonicPotential` ($V(x) = \frac{1}{2}x^2$) and for nonlinear potentials (including with $1 \le K_{\mathrm{low}}$, remainder sign `main.tex:101`, $\exists x,\, W'(x) \neq 0$, and $\kappa > 0$) whenever $\Omega^2 > K_{\mathrm{high}} + 4\kappa$. Subclaim counterexamples (`main.tex:101, 209, 234-256, 262-286, 312-338, 370-374`) are proved in [`Counterexamples.lean`](Papers/arxiv_2011_09738/Counterexamples.lean), [`ErrataCounterexamples.lean`](Papers/arxiv_2011_09738/ErrataCounterexamples.lean), and [`ExponentialDecay.lean`](Papers/arxiv_2011_09738/ExponentialDecay.lean).

Downstream results not formalized (depend on refuted Theorem 1): None. The preprint contains no subsequent numbered theorems, lemmas, propositions, or corollaries strictly depending on the main theorem (only a brief closing prose sentence at `main.tex:390-391` mentioning higher-dimensional lattices $\mathbb{Z}^d$ via the same argument). Both Remark (i) (`main.tex:368`) and Remark (ii) (`main.tex:370-374`), together with repaired weak-coupling breather existence and exponential spatial decay, are formalized under standard Lean axioms.

## Scope

- **Canonical carriers and sound results**:
  - Built on canonical `Mathlib` carriers (`lp (fun _ : ℤ => ℝ) 2`, `lp (fun _ : ℤ => ℂ) 2`, `AddCircle (2 * Real.pi / Ω)`, `MeasureTheory.Lp`, `HilbertBasis` / `IsHilbertSum`, `ℝ →ᵇ ℝ`, `ℝ →ᵇ LatticeL2`, and `ContractingWith`).
  - Formalizes Condition **A**, the discrete Klein-Gordon lattice system (`IsClassicalLatticeSolution`) and conserved coercive Hamiltonian energy (`hamiltonianEnergy_const`, `hamiltonianEnergy_coercive`), the linearized phonon dispersion relation $\omega^2(k) = 1 + 4\kappa\sin^2(k/2)$ and non-resonance condition $\Omega^2 > 1 + 4\kappa$, the periodic Hilbert/Sobolev spaces $X^0$ and $X^2$, the linear wave-lattice operator $M$ and bounded inverse $M^{-1}$ with sharp bounds (`normX0Sq_linearWaveOpInv_le`, `normX2Sq_linearWaveOpInv_le`), the projected Nemitskii operator $N$ and fixed-point map $S = M^{-1} \circ N$ with $m^{-4}$ `L^2(dk)` Fourier decay and energy bounds, the 1D Sobolev embedding `X^2 ↪ C^1` (`sobolev_embedding_X2_contDiff1`), and the full Remark (i) $C^3$ regularity bootstrap (`projected_wave_bootstrap_contDiff3`, `weak_fixed_point_bootstrap_remark_i`, `fixedPointOp_bootstrap_contDiff3`, `smoothness_bootstrap_remark_i`).
  - Repaired breather existence (`exists_nontrivial_breather_weak_coupling`, instantiated jointly in `breather_seed_nonvacuous`) and Remark (ii) exponential spatial decay (`exists_exponentially_decaying_breather_weak_coupling`, instantiated in `breather_exponential_decay_nonvacuous`, paired with `counterexample_weighted_noncompact` showing weighted spaces $X^2_\alpha \hookrightarrow X^0_\alpha$ remain non-compact).

## Module Map

Root module: [`Papers/arxiv_2011_09738.lean`](Papers/arxiv_2011_09738/).

| Module | Contents & Key Declarations |
| :--- | :--- |
| [`Potential.lean`](Papers/arxiv_2011_09738/Potential.lean) | Remainder potential `remainderPotential`, discrete Laplacian `discreteLaplacian`, Hamiltonian `hamiltonianEnergy`, Condition **A** (`PotentialConditionAWith`, `PotentialConditionA`), quadratic/derivative/Lipschitz bounds, `IsClassicalLatticeSolution`, `isClassicalLatticeSolution_iff_semilinear`, `hamiltonianEnergy_const`, `hamiltonianEnergy_coercive`, repaired remainder sign `remainder_nonneg_and_same_sign_of_one_le_K_low`, `harmonicPotential`, `saturableConvexPotential`. |
| [`SpatialOperators.lean`](Papers/arxiv_2011_09738/SpatialOperators.lean) | `period`, dispersion `phononDispersionSq`, plane-wave equivalences `phonon_plane_wave_complex` / `phonon_plane_wave_real`, `nonresonant_phonon_frequency`, multiplier bounds `inv_fourierMultiplier_bound`, `ℓ^2(ℤ)` shift operators, `discreteLaplacianOp`, `spatialModeOp` / `spatialModeInv` (via Neumann series), `spatialFourierLp`, `plancherel_spatial`. |
| [`PeriodicHilbert.lean`](Papers/arxiv_2011_09738/PeriodicHilbert.lean) | `PeriodicL2`, `meanL2`, `zeroMeanSubmodule`, `ZeroMeanPeriodicL2` ($X^0$), `normX0Sq`, `projZeroMean`, `temporalFourierCoeff` (`temporalFourierCoeff_conj_symm`), `cosBasis` / `sinBasis` / `modeEmbed`, `fourierEquivX0`, `fourier_normX0Sq`, `jointFourierCoeff`, `plancherel_normX0Sq`. |
| [`SobolevWaveOp.lean`](Papers/arxiv_2011_09738/SobolevWaveOp.lean) | `ZeroMeanPeriodicH2` ($X^2$) with inner product and `normX2Sq`, `fourier_normX2Sq`, `normX0Sq_le_normX2Sq`, `linearWaveOp` ($M$), `linearWaveOpInv` ($M^{-1}$), two-sided inverse identities (`linearWaveOp_inv_left`, `linearWaveOp_inv_right`), sharp operator bounds `normX0Sq_linearWaveOpInv_le` and `normX2Sq_linearWaveOpInv_le`. |
| [`NemitskiiFixedPoint.lean`](Papers/arxiv_2011_09738/NemitskiiFixedPoint.lean) | `nemitskiiL2`, `nemitskiiRaw`, projected Nemitskii operator `nemitskiiOp`, Lipschitz and range bounds (`nemitskiiOp_lipschitz`, `nemitskiiOp_range_bound`), half-period anti-symmetry preservation `nemitskiiOp_eq_nemitskiiRaw_of_halfPeriodAntisymm`, composed map `fixedPointOp` ($S = M^{-1} \circ N$), `fixedPointOp_eq_zero_of_contraction`, `fixedPointOp_fourier_decay`, `fixedPointOp_jointFourier_decay`, `nemitskiiOp_energy_bound`. |
| [`Counterexamples.lean`](Papers/arxiv_2011_09738/Counterexamples.lean) | `wirtinger_inequality_periodic`, `integral_neg_mul_second_deriv_eq_integral_deriv_sq`, `trivial_solution_of_linear_growth_bound`, `counterexample_harmonic_potential`, `counterexample_high_frequency`, `counterexample_high_frequency_saturable`, `shiftMode`, `counterexample_noncompact_embedding`, `standing_hypotheses_nonvacuous`, `main_theorem_refuted`, `main_theorem_nonlinear_refuted`. |
| [`SobolevRegularity.lean`](Papers/arxiv_2011_09738/SobolevRegularity.lean) | Classical-to-$X^2$ bridge (`classicalPeriodicToH2`, `normX2Sq_classicalPeriodicToH2`), explicit $C^1$ Fourier representative `fourierSeriesRep` and `sobolev_embedding_X2_contDiff1` ($X^2 \hookrightarrow C^1$), Remark (i) $C^3$ bootstrap strictly under Condition **A** (`projected_wave_bootstrap_contDiff3`, `weak_fixed_point_bootstrap_remark_i`, `antisymm_nemitskiiOp_bootstrap_remark_i`, `weak_wave_eq_of_fixedPointOp`, `fixedPointOp_bootstrap_contDiff3`), weak rigidity bridges `weak_solution_eq_zero_of_linear_growth_bound` and `antisymm_fixedPoint_eq_zero_of_linear_growth_bound`. |
| [`AntiIntegrablePaths.lean`](Papers/arxiv_2011_09738/AntiIntegrablePaths.lean) | Remark (i) `smoothness_bootstrap_remark_i`, Banach spaces `SymmetricHalfPeriodScalar` and `SymmetricHalfPeriodPath`, unexcited-site Green's operator `freeSiteGreenFun` with ODE and uniform/$L^2$ bounds (`freeSiteGreenFun_ode`, `freeSiteGreenFun_abs_le`). |
| [`AntiIntegrableGreen.lean`](Papers/arxiv_2011_09738/AntiIntegrableGreen.lean) | Full-lattice uncoupled linearized Green's operator `latGreen` (`rawLatGreen`, `norm_latGreen_le`, `latGreen_sub`) and single-site seed path `seedPath` (`norm_seedPath_pos`). |
| [`BreatherExistence.lean`](Papers/arxiv_2011_09738/BreatherExistence.lean) | `discreteLaplacianPath`, centered remainder `nonlinearRemainderPath`, continuation operator `antiIntegrableMap`, repaired weak-coupling existence theorem `exists_nontrivial_breather_weak_coupling`. |
| [`ConcreteSeedOrbit.lean`](Papers/arxiv_2011_09738/ConcreteSeedOrbit.lean) | Explicit `C^3` even convex potential `concretePotential` (`PotentialConditionAWith concretePotential 1 61`), `concreteOmega = 32 / 13`, time-angle map `concreteTimeMap` and `C^3` inverse `concreteTheta`, exact periodic seed orbit `concreteOrbit` solving `concreteOrbit_ode`. |
| [`ConcreteBreatherSeed.lean`](Papers/arxiv_2011_09738/ConcreteBreatherSeed.lean) | Fundamental Hill system `concreteHillSol1` / `concreteHillSol2`, constant Wronskian `concreteHillWronskian` (`= 256 / 25`), explicit bounded Hill inverse `concreteHillGreen`, and non-vacuous instantiation `breather_seed_nonvacuous`. |
| [`ExponentialDecay.lean`](Papers/arxiv_2011_09738/ExponentialDecay.lean) | Exponentially weighted closed subset `expWeightedPathSet`, repaired Remark (ii) weak-coupling exponential spatial decay `exists_exponentially_decaying_breather_weak_coupling` and `breather_exponential_decay_nonvacuous`, weighted norms `weightedX0NormSq` / `weightedX2NormSq`, and weighted non-compactness refutation `counterexample_weighted_noncompact`. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2011_09738/ErrataCounterexamples.lean) | `softeningConvexPotential`, `counterexample_softening_remainder_sign`, `counterexample_boundL_sharp`, `counterexample_Y0_noncompact`, `counterexample_Y0_noncompact_forall`, `counterexample_nemitskiiRaw_not_zeroMean`, `pulseX0`, `counterexample_nemitskiiOp_not_fderivAt_zero`, `counterexample_nemitskiiRaw_not_fderivAt_zero`, `counterexample_frechet_deriv_not_zeroMean`, `altBlockL2`, `altStepState`, `counterexample_FcN_pointwise_fail`, `counterexample_fixedPointOp_not_subset_Y0`. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2011_09738'
lake exe axioms --module 'Papers.arxiv_2011_09738'
```

## Formalization Notes

All line numbers and labels below refer to the compiled LaTeX source of Dirk Hennig, *Localised time-periodic solutions of discrete nonlinear Klein-Gordon systems with convex on-site potentials* (`arXiv:2011.09738v1`, `main.tex`). Every counterexample and sharp repair is verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Remainder Potential Sign Under Condition **A** (`main.tex:101`, `main.tex:320`)

- **Source statement**: Under Condition **A** (`main.tex:75-93`: $V$ even, nonnegative, $C^2$, $V(0) = V'(0) = 0$, $V''(0) = 1$, and $0 < \underline{K} \le V''(x) \le \overline{K}$ for all $x \in \mathbb{R}$), line 101 writes $V'(x) = x + W'(x)$ "with non-negative $W(x)$ and $\mathrm{sign}(V'(x)) = \mathrm{sign}(W'(x))$". Line 320 also uses $W \ge 0$ in `eq:Af` to infer $\|q(t)\|_{\ell^2}^2 \le 2E$ from $E = H$.
- **Discrepancy**: Condition **A** allows softening convex potentials whose second derivative dips below $1$ ($\underline{K} < 1$). For such potentials, $W(x) = V(x) - \frac{1}{2} x^2$ can be negative and $W'(x)$ can have sign opposite to $V'(x)$ for $x \neq 0$, and coercivity of the Hamiltonian yields $\|q\|_{\ell^2}^2 \le 2E / \underline{K}$ rather than $2E$.
- **Lean counterexample** ([`ErrataCounterexamples.lean`](Papers/arxiv_2011_09738/ErrataCounterexamples.lean)):
  - `counterexample_softening_remainder_sign` constructs the smooth even convex potential `softeningConvexPotential` ($V(x) = \frac{3}{8}x^2 + \frac{1}{4} x \arctan x - \frac{1}{8} \log(1 + x^2)$), proving `PotentialConditionAWith softeningConvexPotential (3 / 4) (5 / 4)` together with `remainderPotential softeningConvexPotential 1 < 0`, `0 < deriv softeningConvexPotential 1`, and `deriv (remainderPotential softeningConvexPotential) 1 < 0`.
- **Lean repair** ([`Potential.lean`](Papers/arxiv_2011_09738/Potential.lean)):
  - `remainder_nonneg_and_same_sign_of_one_le_K_low` proves $W(x) \ge 0$ and $V'(x) W'(x) \ge 0$ for all $x \in \mathbb{R}$ under the additional hardening condition $1 \le \underline{K}$.
  - `hamiltonianEnergy_coercive` establishes the general coercivity bound $\frac{1}{2}\underline{K}\,\|q\|_{\ell^2}^2 \le H(q, p)$ for $\kappa \ge 0$ and arbitrary $\underline{K} > 0$.

### 2. Overbroad Existence Claim in the Harmonic and High-Frequency Regimes (`main.tex:139-147`, `eq:As`; `main.tex:354-356`)

- **Source statement**: The main theorem (`main.tex:139-147`, `eq:As`) states that whenever Condition **A** holds and $\Omega^2 > 1 + 4\kappa$, there exist nonzero $T$-periodic ($T = 2\pi/\Omega$) solutions $q \in H^2([0, T]; \ell^2(\mathbb{Z}))$ of `eq:system` with zero time average $\int_0^T q_n(t)\,dt = 0$. In the proof (`main.tex:354-356`), a fixed point $q = S(q)$ is asserted to be nonzero because $\Omega^2 > 1 + 4\kappa$ requires nonlinearity.
- **Discrepancies**:
  1. **Harmonic potentials ($W \equiv 0$)**: Condition **A** does not exclude the linear potential $V(x) = \frac{1}{2}x^2$, for which $\kappa \ge 0$ and $\Omega^2 > 1 + 4\kappa$ force every zero-mean $T$-periodic $H^2([0, T]; \ell^2(\mathbb{Z}))$ solution to be identically zero.
  2. **High-frequency rigidity for nonlinear potentials ($\Omega^2 > \overline{K} + 4\kappa$)**: Even when $V$ is strictly nonlinear ($W' \not\equiv 0$) and satisfies $1 \le \underline{K}$ and the remainder sign property (`main.tex:101`), whenever $\kappa \ge 0$ and $\Omega^2 > \overline{K} + 4\kappa$ (note $\overline{K} \ge 1$ since $V''(0) = 1$, so $\Omega^2 > 1 + 4\kappa$ holds automatically), multiplying `eq:system` by $q_n$, integrating over $[0, T]$, and combining Wirtinger's inequality with discrete summation by parts gives $\Omega^2 \|q\|_{L^2}^2 \le (\overline{K} + 4\kappa)\|q\|_{L^2}^2$, forcing $q \equiv 0$. Furthermore, in the contraction regime $\sqrt{1 + \overline{K}^2} < \Omega^2 - (1 + 4\kappa)$, $q = 0$ is the unique fixed point of $S = M^{-1} \circ N$ in $X^0$.
- **Lean counterexamples** ([`Counterexamples.lean`](Papers/arxiv_2011_09738/Counterexamples.lean), [`NemitskiiFixedPoint.lean`](Papers/arxiv_2011_09738/NemitskiiFixedPoint.lean), [`SobolevRegularity.lean`](Papers/arxiv_2011_09738/SobolevRegularity.lean)):
  - `standing_hypotheses_nonvacuous` proves non-vacuity of all standing hypotheses of `Theorem (eq:As)` simultaneously with $1 \le \underline{K}$, remainder sign, strict nonlinearity $W'(1) \neq 0$, and $\kappa > 0$ on `saturableConvexPotential`, $\underline{K} = 1$, $\overline{K} = 2$, $\kappa = 1$, $\Omega = 3$.
  - `main_theorem_refuted` negates `Theorem (eq:As)` directly (`counterexample_harmonic_potential` and `counterexample_harmonic_potential_concrete` on `harmonicPotential`, specialized at $\kappa = 1$, $\Omega = 3$).
  - `main_theorem_nonlinear_refuted` negates `Theorem (eq:As)` even after adding hardening ($1 \le \underline{K}$), remainder sign (`main.tex:101`), strict nonlinearity ($\exists x,\, W'(x) \neq 0$), and positive coupling ($\kappa > 0$) (`trivial_solution_of_linear_growth_bound`, `counterexample_high_frequency`, and `counterexample_high_frequency_saturable` on `saturableConvexPotential` at $\kappa = 1$, $\Omega = 3$).
  - `weak_solution_eq_zero_of_linear_growth_bound` and `antisymm_fixedPoint_eq_zero_of_linear_growth_bound` transfer the high-frequency rigidity to $X^2$ weak solutions and half-period anti-symmetric fixed points of $S$.
  - `fixedPointOp_eq_zero_of_contraction` proves uniqueness of the trivial fixed point $q = 0$ for `fixedPointOp` when $\sqrt{1 + \overline{K}^2} < \Omega^2 - (1 + 4\kappa)$.
- **Lean repair** ([`BreatherExistence.lean`](Papers/arxiv_2011_09738/BreatherExistence.lean), [`ConcreteBreatherSeed.lean`](Papers/arxiv_2011_09738/ConcreteBreatherSeed.lean)):
  - `exists_nontrivial_breather_weak_coupling` replaces the unrestricted existence claim by weak-coupling continuation from an anti-integrable ($\kappa = 0$) non-degenerate time-even half-period anti-symmetric single-site $C^2$ periodic orbit $x_0$ of frequency $\Omega > 1$ with a $C^3$ potential $V$ satisfying Condition **A** and bounded linearized Hill inverse $G_0$, yielding nonzero $C^3$ $T$-periodic breathers in $H^2([0, T]; \ell^2(\mathbb{Z}))$ with zero time mean for all $|\kappa| \le \kappa_0$.
  - `breather_seed_nonvacuous` proves all hypotheses of `exists_nontrivial_breather_weak_coupling` are jointly inhabited by `concretePotential`, `concreteOmega = 32 / 13`, `concreteOrbit`, and `concreteHillGreen`.

### 3. Non-Compactness of `X^2 ↪ X^0` and of `Y^0` in `X^0` (`main.tex:209, 330-338`, `eq:range`)

- **Source statement**: Line 209 states that $X^2$ is compactly embedded in $X^0$ ($X^2 \Subset X^0$), and lines 330–338 (`eq:range`) state that $Y^0 = \{p \in X^0 : |\hat{\tilde{p}}_{k,m}| \le M / m^2\}$ is compact in $X^0$ for every $M > 0$.
- **Discrepancy**: Because the infinite lattice $\mathbb{Z}$ is invariant under spatial shifts ($\ell^2(\mathbb{Z})$ is infinite-dimensional), translating a single-site periodic mode along $\mathbb{Z}$ keeps the $X^2$ norm constant and preserves the $m^{-2}$ Fourier decay bound in $Y^0$, while keeping distinct translates uniformly bounded away from each other in $X^0$. Hence neither $X^2 \hookrightarrow X^0$ nor $Y^0 \subset X^0$ is compact.
- **Lean counterexamples** ([`Counterexamples.lean`](Papers/arxiv_2011_09738/Counterexamples.lean), [`ErrataCounterexamples.lean`](Papers/arxiv_2011_09738/ErrataCounterexamples.lean)):
  - `counterexample_noncompact_embedding` proves for every $\Omega > 0$ that `shiftMode Ω N` ($\delta_{n, N} \sin(\Omega t)$) lies in $X^2$ with constant squared norm `x2NormSq (2 * π / Ω) (shiftMode Ω N) = (1 + Ω^2 + Ω^4) / 2`, yet `x0NormSq (2 * π / Ω) (shiftMode Ω N - shiftMode Ω N') = 1` for all $N \neq N'$, so no injective subsequence is Cauchy in $X^0$.
  - `counterexample_Y0_noncompact` and `counterexample_Y0_noncompact_forall` prove for every $\Omega > 0$ and $M > 0$ that `(2 * M) • shiftModeX0 hΩ N` obeys `‖jointFourierCoeff Ω (seq N) m k‖ ≤ M / m^2` a.e. (and the `L^2` decay `2 ∫ ‖jointFourierCoeff‖^2 ≤ 1 / (2 m^4)` at $M = 1/2$), while `‖seq N - seq N'‖^2 = 4 * M^2` for $N \neq N'$, so no injective sequence is Cauchy in $X^0$.
- **Lean repair** ([`BreatherExistence.lean`](Papers/arxiv_2011_09738/BreatherExistence.lean)):
  - The repaired proof avoids Schauder's compactness hypothesis on $X^0$ and works directly via the Banach contraction mapping principle (`ContractingWith.exists_fixedPoint'`) on a closed ball in the Banach space `SymmetricHalfPeriodPath Ω`.

### 4. Operator Norm Bound for `M^{-1} : X^0 → X^2` (`main.tex:234-256`, `eq:boundL`)

- **Source statement**: Lines 234–256 (`eq:boundL`) bound $\|M^{-1}\|_{X^0, X^2}$ by $(\Omega^2 - (1 + 4\kappa))^{-1}$, dropping the Sobolev weight factor $(1 + (\Omega m)^2 + (\Omega m)^4)^{1/2}$ between lines 252 and 254.
- **Discrepancy**: $(\Omega^2 - (1 + 4\kappa))^{-1}$ bounds $\|M^{-1}\|_{X^0 \to X^0}$, whereas the sharp $X^0 \to X^2$ operator norm bound carries the factor $\sqrt{1 + \Omega^2 + \Omega^4} > 1$.
- **Lean counterexample** ([`ErrataCounterexamples.lean`](Papers/arxiv_2011_09738/ErrataCounterexamples.lean)):
  - `counterexample_boundL_sharp` constructs at $\Omega = 2$, $\kappa = 0$ a single-mode element $q \in X^0$ ($m = 1$) with `normX0Sq 2 q = 1` and `normX2Sq 2 (linearWaveOpInv 2 0 q) = 21 / 9 > 1 / 9 = (1 / (2^2 - 1))^2 * normX0Sq 2 q`.
- **Lean repair** ([`SobolevWaveOp.lean`](Papers/arxiv_2011_09738/SobolevWaveOp.lean)):
  - `normX0Sq_linearWaveOpInv_le` proves $\|M^{-1} q\|_{X^0}^2 \le (\Omega^2 - (1 + 4\kappa))^{-2} \|q\|_{X^0}^2$.
  - `normX2Sq_linearWaveOpInv_le` proves the sharp $X^2$ bound $\|M^{-1} q\|_{X^2}^2 \le \frac{1 + \Omega^2 + \Omega^4}{(\Omega^2 - (1 + 4\kappa))^2} \|q\|_{X^0}^2$.

### 5. Zero Time-Mean Preservation of the Nemitskii Operator `N` (`main.tex:262-272`, `eq:G`)

- **Source statement**: Lines 262–272 define the nonlinear Nemitskii operator `(N(u))_n = -W'(u_n)` directly as a mapping $N : X^0 \to X^0$, implicitly assuming that if $u$ has zero time average then $-W'(u)$ also has zero time average.
- **Discrepancy**: Nonlinear composition $t \mapsto -W'(u_n(t))$ need not preserve zero time average for general $u \in X^0$, even under Condition **A** with even $V$.
- **Lean counterexample** ([`ErrataCounterexamples.lean`](Papers/arxiv_2011_09738/ErrataCounterexamples.lean)):
  - `counterexample_nemitskiiRaw_not_zeroMean` exhibits at $\Omega = 2\pi$ ($T = 1$) a piecewise-constant zero-mean state $u \in X^0$ supported at site $n = 0$ (equal to $2$ on $(0, 1/3)$ and $-1$ on $[1/3, 1)$) whose image under `nemitskiiRaw (2 * Real.pi) saturableConvexPotential` lies outside `zeroMeanSubmodule (2 * Real.pi)`.
- **Lean repair** ([`NemitskiiFixedPoint.lean`](Papers/arxiv_2011_09738/NemitskiiFixedPoint.lean)):
  - `nemitskiiOp` projects `nemitskiiRaw` onto `zeroMeanSubmodule Ω` via the orthogonal projection `projZeroMean Ω`, preserving Lipschitz continuity and range bounds (`nemitskiiOp_lipschitz`, `nemitskiiOp_range_bound`).
  - `nemitskiiOp_eq_nemitskiiRaw_of_halfPeriodAntisymm` proves that on half-period anti-symmetric states $u(t + T/2) = -u(t)$ (`IsHalfPeriodAntisymm`), evenness of $V$ (oddness of $W'$) ensures `nemitskiiRaw` preserves half-period anti-symmetry and automatically has zero time average without projection.

### 6. Non-Differentiability of `N` on `X^0` and Formal Differential `-W''(u)h ∉ X^0` (`main.tex:267-286`, `eq:Frechet`)

- **Source statement**: Lines 267–286 claim that the Nemitskii operator $N$ is Fréchet differentiable at every $u \in X^0$ with bounded linear derivative $N'(u)[h] = -W''(u) h \in X^0$ and $\|N'(u)\|_{\mathcal{L}(X^0, X^0)} \le \sqrt{1 + \overline{K}^2}$ (`eq:Frechet`), and deduce continuity of $N$ from this.
- **Discrepancies**:
  1. **Failure of Fréchet differentiability on $L^2_{\mathrm{per}}$ and $X^0$**: Standard $L^2$ Nemitskii differentiability fails for strictly nonlinear smooth maps with bounded second derivative; shrinking-width pulses with small $L^2$ norm but $O(1)$ pointwise amplitude witness non-differentiability even at $u = 0$.
  2. **Failure of `-W''(u)h ∈ X^0`**: Even when $u$ and $h$ lie in $X^0$, the formal pointwise product $t \mapsto -W''(u(t)) h(t)$ need not have zero time average.
- **Lean counterexamples** ([`ErrataCounterexamples.lean`](Papers/arxiv_2011_09738/ErrataCounterexamples.lean)):
  - `counterexample_nemitskiiOp_not_fderivAt_zero` and `counterexample_nemitskiiRaw_not_fderivAt_zero` prove via the zero-mean shrinking pulses `pulseX0 ε` ($\| \mathrm{pulseX0}\,\varepsilon \|_{X^0}^2 = 2\varepsilon$) that neither `nemitskiiOp (2 * Real.pi) saturableConvexPotential` nor `nemitskiiRaw (2 * Real.pi) saturableConvexPotential` has a Fréchet derivative at $0$.
  - `counterexample_frechet_deriv_not_zeroMean` exhibits $u = h \in X^0$ (the $(2, -1)$ piecewise step at site $n = 0$) whose formal differential $-W''(u) h$ has time average $-1/5 \neq 0$ and lies outside `zeroMeanSubmodule (2 * Real.pi)`.
- **Lean repair** ([`NemitskiiFixedPoint.lean`](Papers/arxiv_2011_09738/NemitskiiFixedPoint.lean)):
  - `nemitskiiOp_lipschitz` directly proves global Lipschitz continuity $\sqrt{1 + \overline{K}^2}$ on $X^0$ from the mean-value Lipschitz bound on $W'$ and orthogonal projection without invoking Fréchet differentiability of $N$.

### 7. Pointwise Fourier Bound `eq:FcN` and `S(X^0) ⊂ Y^0` (`main.tex:312-317, 329-338`, `eq:FcN`, `eq:range`)

- **Source statement**: Line 314 (`eq:FcN`) asserts that for every $q \in X^0$, $k \in [0, 2\pi]$, and $m \in \mathbb{Z} \setminus \{0\}$, the joint Fourier transform $\hat{\tilde{S}}(q)_{k,m}$ satisfies the pointwise bound $|\hat{\tilde{S}}(q)_{k,m}|^2 \le \|N(q)\|_{X^0}^2 / (m^4 (\Omega^2 - (1 + 4\kappa))^2)$, and lines 329–338 infer $S(X^0) \subset Y^0$ (`eq:range`).
- **Discrepancy**: Parseval's identity in $k$ bounds the $L^2([0, 2\pi], \frac{dk}{2\pi})$ average of $|\hat{\tilde{N}}_{k,m}|^2$, not its pointwise supremum in $k$. Localized spatial oscillation (e.g., an alternating-sign block of length $L$ concentrating amplitude $L/2$ near $k = \pi$) grows like $\sqrt{L}$ relative to the $L^2$ norm, violating pointwise `eq:FcN` and `eq:range` on a set of positive measure.
- **Lean counterexamples** ([`ErrataCounterexamples.lean`](Papers/arxiv_2011_09738/ErrataCounterexamples.lean)):
  - `counterexample_FcN_pointwise_fail` proves at $\Omega = 2$, $\kappa = 0$, $m = 1$, $V = \mathrm{saturableConvexPotential}$ that `altStepState 3000` violates `eq:FcN` on the positive-Haar-measure arc around $k = \pi$.
  - `counterexample_fixedPointOp_not_subset_Y0` proves at $E = 1500$ that `altStepState 3000` satisfies $\|q\|_{X^0}^2 \le 2E$ yet maps outside `Y^0` (`main.tex:330-338`).
- **Lean repair** ([`NemitskiiFixedPoint.lean`](Papers/arxiv_2011_09738/NemitskiiFixedPoint.lean)):
  - `fixedPointOp_fourier_decay` and `fixedPointOp_jointFourier_decay` prove the exact `L^2(dk)` Fourier mode decay bounds `‖fourierAnalysis Ω (S q) i‖^2 ≤ ...` and `∫ ‖jointFourierCoeff Ω (S q) m k‖^2 dk ≤ ...`.

### 8. Remarks (i) and (ii): `C^3` Regularity Bootstrap and Exponentially Weighted Spatial Decay (`main.tex:368-374`)

- **Remark (i) (`main.tex:368`)**: Verified in [`SobolevRegularity.lean`](Papers/arxiv_2011_09738/SobolevRegularity.lean) strictly under Condition **A** ($V \in C^2$, without needing $V \in C^3$): `sobolev_embedding_X2_contDiff1` proves $X^2 \hookrightarrow C^1$ via the explicit Fourier series representative `fourierSeriesRep Ω u`, and `projected_wave_bootstrap_contDiff3`, `weak_fixed_point_bootstrap_remark_i`, `antisymm_nemitskiiOp_bootstrap_remark_i`, and `fixedPointOp_bootstrap_contDiff3` establish the $C^3$ bootstrap for weak solutions and fixed points of $S$.
- **Remark (ii) (`main.tex:370-374`)**:
  - **Negative weighted-compactness note**: Line 373 claims that replacing the standard $\ell^2$ norm by an exponentially weighted $\ell^2_\alpha$ norm yields an existence proof "in the same manner as the general one above" (i.e., via Schauder compactness of $X^2_\alpha \hookrightarrow X^0_\alpha$). In [`ExponentialDecay.lean`](Papers/arxiv_2011_09738/ExponentialDecay.lean), `counterexample_weighted_noncompact` proves that for every $\alpha \in \mathbb{R}$ and $\Omega > 0$, the exponentially rescaled translates `weightedShiftMode α Ω N` remain bounded in $X^2_\alpha$ while maintaining pairwise squared $X^0_\alpha$ distance $1$, so $X^2_\alpha \hookrightarrow X^0_\alpha$ still fails to be compact on $\mathbb{Z}$.
  - **Repaired positive exponential decay**: `exists_exponentially_decaying_breather_weak_coupling` and `breather_exponential_decay_nonvacuous` prove via Banach contraction on the closed exponentially weighted subset `expWeightedPathSet Ω r α` that for every $\alpha > 0$ and small $|\kappa| \le \kappa_0$, the weak-coupling single-site breather admits the uniform exponential spatial decay bound $|q_n(t)| \le C \exp(-\alpha |n|)$.
