# Low Depth Algorithms for Quantum Amplitude Estimation (`arXiv:2012.03348`)

Lean 4 formalization of the mathematical definitions, algorithms, lemmas, propositions, theorems,
corollaries, and asymptotic analyses in Tudor Giurgica-Tiron, Iordanis Kerenidis, Farrokh Labib,
Anupam Prakash, and William Zeng, *"Low depth algorithms for quantum amplitude estimation"*
(`arXiv:2012.03348`, DOI `10.22331/q-2022-06-27-745`).

All results are formalized in `namespace Papers.arxiv_2012_03348` and proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or
megatheorem axioms. Every formalizable mathematical result of Sections 2, 3, and Appendix A is
formalized; Section 4 (`main.tex:813–888`) consists solely of empirical numerical simulations and
benchmark plots (Figures 6–10) with no formal mathematical claims. As in the source paper
(`main.tex:373–394`), **Theorem 2.3** (`thm:Bvm_proof_of_MLE`) is proved conditionally on the
Bernstein–von Mises Gaussian-TV approximation, accompanied by an unconditional joint-hypothesis
non-vacuity witness on the Gaussian location model.

## Source & Attribution

- **Title**: *Low depth algorithms for quantum amplitude estimation*
- **Author(s)**: Tudor Giurgica-Tiron, Iordanis Kerenidis, Farrokh Labib, Anupam Prakash, William Zeng
- **Copyright**: Copyright © 2020 Tudor Giurgica-Tiron, Iordanis Kerenidis, Farrokh Labib, Anupam Prakash, William Zeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.03348 (`arXiv:2012.03348v1`, 2020 preprint); published in *Quantum* **6**, 745 (2022), DOI: https://doi.org/10.22331/q-2022-06-27-745
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2012_03348.lean` | Root export module re-exporting all seven submodules |
| `Papers/arxiv_2012_03348/QuantumAmplitude.lean` | Amplitude amplification iterates (`eq:ae`, `eq:hae`), Hadamard measurement probabilities, depolarizing noise channel and **Proposition 2.4** (`prop:prob_under_noise`, `eq:depoldef`) |
| `Papers/arxiv_2012_03348/Chernoff.lean` | Multiplicative Chernoff bounds (**Theorem 3.2**), Bernoulli distinguishing via midpoint rule and exact MLE (**Corollary 3.3**, `c1`), and majority-median probability boosting |
| `Papers/arxiv_2012_03348/PowerLawAE.lean` | Fisher information of Grover measurements (**Proposition 2.2**, `propf`), power-law schedule depth/query/Fisher bounds, noisy Fisher information, Cramér–Rao bound (`cramer`), and optimal noisy exponent (**Proposition 2.5**, `prop:pwl_exponent_noise`) |
| `Papers/arxiv_2012_03348/BernsteinVonMises.lean` | Appendix A regularity conditions (`BvMRegularity`), exact Gaussian location verification and conjugate posterior, disproof of the literal fixed-center **Theorem 2.1** (`thm:bvm`), 1D Gaussian KL divergence & Pinsker TV bound, Gaussian tail bounds, and unconditional MLE-centered BvM theorem on the Gaussian location model |
| `Papers/arxiv_2012_03348/PowerLawAEAccuracy.lean` | Algorithm 2.1 (`AE:pls`) log-likelihood singularity and posterior-mode analysis, posterior median and sample accuracy from Gaussian TV closeness, **Theorem 2.3** (`thm:Bvm_proof_of_MLE`), and unconditional non-vacuity witness |
| `Papers/arxiv_2012_03348/QoPrime.lean` | Chinese Remainder Theorem (**Theorem 3.1**, `crt`), uniform trigonometric inversion, noisy & noiseless per-modulus sample bounds (**Lemmas 3.9 & 3.4**, `lem:two`, `lem:one`), Hadamard parity & branch bounds (**Propositions 3.5 & 3.6**, `p2`, `p3`), **Theorem 3.7** (QoPrime Main Theorem), boundary counterexamples, and concrete non-vacuity witness |
| `Papers/arxiv_2012_03348/QoPrimeAsymptotics.lean` | Explicit odd pairwise coprime moduli (**Lemma 3.8**, `lemma:coprimes`), noiseless group scaling and `k*(ε) = log(1/ε)` optimality (`eq:noiselessalgo`, `eq:noiselessprefactor`, `eq:noiselesslimit`), noisy quantum lower envelope (`eq:prefactor`), and noisy classical limit (`eq:noisylimit`) |

### Upstream Libraries Reused

- **`Cslib`**: `Cslib.Quantum.{ket, measureProb, IsDensityMatrix, pureState}` (quantum state/density-matrix formalism), `Cslib.Probability.PMF.{pi, pi_sum_abs_sub_mean_ge_card_mul, pi_sum_le_mean_sub_card_mul, pi_sum_ge_mean_add_card_mul}` (product Bernoulli sampling and Hoeffding-type concentration), and `Cslib.Probability.ofReal_tvDist_sq_div_two_le_klDiv` (Pinsker's inequality).
- **`TauCeti`**: `TauCeti.Probability.{cdf_gaussianReal_self, cdf_gaussianReal_eq_cdf_zero_one, cdf_gaussianReal_pos, strictMono_cdf_gaussianReal, measureReal_Ioi_gaussianReal_eq_cdf, measureReal_Ici_gaussianReal_eq_cdf}` (Gaussian CDF identities) and `TauCeti.llr_withDensity_exp` (log-likelihood ratio of exponential densities).
- **`Mathlib`**: `ProbabilityTheory.gaussianReal`, `MeasureTheory.tvDist`, `InformationTheory.klDiv`, `MeasureTheory.Measure.hasLaw_sum_pi_convolutionPower`, `Nat.chineseRemainder`, `Real.arccos`, `deriv`, and `Filter.Tendsto`.

## Paper-to-Lean Correspondence

All Lean identifiers below live in `namespace Papers.arxiv_2012_03348`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| **Theorem 2.1** (`thm:bvm`, `main.tex:307–316`) — Bernstein–von Mises | `BvMRegularity`, `gaussianLocationModel_satisfies_BvMRegularity`, `gaussianLocation_bayesPosterior_eq`, `bvm_fixed_center_false` (disproof of literal fixed-center statement), `gaussianLocation_bvm_mle_centered` (unconditional MLE-centered BvM on the Gaussian location model) |
| **Proposition 2.2** (`propf`, `main.tex:328–341`) — Fisher information of Grover iterate | `bernoulliFisherInfo`, `bernoulliNegExpectedDeriv2`, `propf_fisherInfo_var`, `propf_fisherInfo_neg_expected_deriv2`, `scheduleFisherInfo_eq` |
| **Algorithm 2.1** (`AE:pls`, `main.tex:352–368`) & schedule scaling (`main.tex:378–388`) | `powerLawDepth`, `powerLawRounds`, `powerLawMaxDepth`, `powerLawTotalCalls`, `powerLawFisherInfo`, `powerLaw_schedule_bounds_of_K`, `powerLaw_tradeoff_small_eps`, `eventually_log_inv_le_rpow_neg_two_mul`, `majority_boost_of_bernoulli`, `powerLaw_loglik_zero_in_Ioo`, `tvDist_small_not_control_mode` |
| **Theorem 2.3** (`thm:Bvm_proof_of_MLE`, `main.tex:373–389`) — Power-law AE accuracy | `powerLawAE_median_accuracy_of_bvm` (corrected MLE-centered posterior median), `powerLawAE_sample_accuracy_of_bvm` (posterior sample accuracy), `gaussianLocationModel_bvm_nonvacuity_witness` |
| **Proposition 2.4** (`prop:prob_under_noise`, `eq:depoldef`, `main.tex:408–413`) — Depolarizing noise | `depolarizingChannel`, `noisyGroverState`, `isDensityMatrix_depolarizingChannel`, `noisyGroverState_eq`, `depolarizing_prob_outcome_one`, `depolarizing_prob_outcome_zero` |
| Noisy Fisher information & Cramér–Rao bound (`cramer`, `main.tex:419–433`) | `noisyGroverProbOfAlpha`, `noisy_bernoulli_fisherInfo_eq`, `cramer_rao_finite`, `noisyPowerLawFisherInfo`, `noisy_powerLaw_fisherInfo_upper_bound` |
| **Proposition 2.5** (`prop:pwl_exponent_noise`, `main.tex:437–441`) — Optimal noisy exponent | `optimal_powerLaw_exponent_noise` |
| **Theorem 3.1** (`crt`, `main.tex:468–483`) — Chinese Remainder Theorem | `crtReconstruct`, `crt_spec`, `crt_mod_eq`, `crt_int_modEq`, `crt_unique`, `crt_shift_equivariance` |
| **Theorem 3.2** (`main.tex:487–494`) — Multiplicative Chernoff bounds | `multiplicative_chernoff_lower`, `multiplicative_chernoff_lower_lt`, `multiplicative_chernoff_upper`, `multiplicative_chernoff_upper_gt`, `multiplicative_chernoff_two_sided`, `multiplicative_chernoff_two_sided_without_two_false` |
| **Corollary 3.3** (`c1`, `main.tex:499–512`) — Bernoulli distinguishing | `midpointClassifier`, `bernoulliBinaryMLE`, `bernoulli_distinguish_midpoint`, `bernoulli_distinguish_mle` |
| Amplitude amplification & Hadamard iterates (`eq:ae`, `eq:hae`, `main.tex:522–534`) | `groverIterate_initState`, `measureProb_groverIterate_zero`, `measureProb_groverIterate_one`, `measureProb_hadamardSecond_groverIterate_same_ancilla`, `hadamardSecond_hadamardIterate_initState_same_ancilla`, `subspaceHadamardIterate_initState`, `eq_hae_literal_k0_ne_counterexample`, `measureProb_hadamardSecond_groverIterate_orthogonal_ancilla` |
| **Lemma 3.4** (`lem:one`, `main.tex:609–626`) — Noiseless per-modulus sample complexity | `qoprimeArccosEst`, `qoprime_arccos_est_error_lt`, `qoprime_noiseless_estimate_prob_bound` |
| **Proposition 3.5** (`p2`, `main.tex:632–634`) — Interior branch | `hadamard_parity_prob_gap`, `qoprimeBranchInEst`, `qoprime_branch_in_interval` |
| **Proposition 3.6** (`p3`, `main.tex:649–651`) — Exterior shifted branch | `shifted_remainder_mem_good_interval`, `qoprimeBranchOutEst`, `qoprime_branch_out_interval` |
| **Theorem 3.7** (`main.tex:657–676`) — QoPrime Main Theorem | `fractional_interval_intersection_nonempty`, `crt_fractional_reconstruction_exact`, `qoprime_main_theorem`, `qoprime_non_strict_quarter_counterexample`, `qoprime_boundary_wraparound_counterexample`, `qoprime_nonvacuity_witness` |
| **Lemma 3.8** (`lemma:coprimes`, `main.tex:682–685`) — Pairwise coprime odd moduli | `sylvesterOdd`, `coprimeModuli`, `coprimeModuli_odd_and_ge_three`, `coprimeModuli_pairwise_coprime`, `coprimeModuli_tendsto_rpow`, `exists_coprime_moduli_asymp` |
| Noiseless QoPrime asymptotics (`eq:noiselessalgo`, `eq:noiselessprefactor`, `eq:noiselesslimit`, `main.tex:691–726`) | `qoprime_noiseless_group_asymp`, `qoprimeNoiselessCallsCont`, `qoprime_noiseless_k_opt_min`, `qoprime_noiseless_optimal_limit` |
| **Lemma 3.9** (`lem:two`, `main.tex:744–748`) — Noisy per-modulus sample complexity | `qoprimeDenoisedProb`, `qoprime_noisy_estimate_prob_bound` |
| Noisy QoPrime asymptotics (`eq:noisyalgo`, `eq:prefactor`, `eq:noisylimit`, `main.tex:753–795`) | `qoprimeNoisyCalls`, `qoprimeNoisyOptK`, `qoprime_noisy_calls_lower_bound`, `qoprime_noisy_classical_limit` |
| **Appendix A** (`BvM`, `main.tex:900–955`) — BvM regularity conditions | `BvMRegularity`, `gaussianLocationModel_satisfies_BvMRegularity` |

## Formalization Notes

During formalization of `arXiv:2012.03348`, the following points in the compiled source text
required mathematical refinement or explicit disambiguation. Each item is accompanied by a
compiling Lean counterexample or disproof theorem and a sharp repaired theorem proved under
standard Lean axioms.

1. **Centering of the Gaussian approximation in Theorem 2.1 (`thm:bvm`, `main.tex:307–316`)**:
   The statement of Theorem 2.1 approximates the posterior distribution $R_n$ in total variation
   distance by $Q_{n, \alpha^*} = \mathcal{N}(\alpha^*, 1/(n I(\alpha^*)))$, centered at the
   deterministic true parameter $\alpha^*$, and asserts that $d_{\mathrm{TV}}(R_n, Q_{n,\alpha^*})
   = o(1/\sqrt{n})$ in probability. Because the posterior center fluctuates at scale
   $O_P(1/\sqrt{n})$ around $\alpha^*$ (tracking the maximum-likelihood estimator $\hat{\alpha}_n$),
   the total variation distance to the fixed-center Gaussian $\mathcal{N}(\alpha^*, 1/(n I(\alpha^*)))$
   stays bounded away from zero with constant probability even for the textbook Gaussian location
   model $\mathcal{N}(\theta, 1)$ with standard normal prior (which satisfies all nine Appendix A
   regularity conditions, verified in `gaussianLocationModel_satisfies_BvMRegularity`).
   - Disproof of the literal fixed-center statement: `bvm_fixed_center_false` (via
     `gaussianLocation_fixedCenter_tvDist_lower`).
   - Repaired MLE-centered theorem (standard Bernstein–von Mises centering at $\hat{\alpha}_n =
     \bar{X}_n$, proved for the 1D Gaussian location model rather than arbitrary `BvMRegularity`
     models): `gaussianLocation_bvm_mle_centered`.

2. **Algorithm 2.1 (`AE:pls`, `main.tex:352–368`) & Theorem 2.3 (`thm:Bvm_proof_of_MLE`, `main.tex:373–389`)**:
   - Step 6 of Algorithm 2.1 (`main.tex:363`) writes $\cos((2m_k+1)\theta)$ and
     $\sin((2m_k+1)\theta)$ in the likelihood without squaring, whereas Appendix A (`main.tex:903`)
     gives the intended squared measurement probabilities $\cos^2$ and $\sin^2$.
   - As noted by the authors in Appendix A (`main.tex:953`), on the full interval $[0, \pi/2]$ the
     likelihood factors $\cos^2((2m_k+1)\theta)$ vanish at interior points for every $m_k \ge 1$
     (`powerLaw_loglik_zero_in_Ioo`), so boundedness of the log-likelihood requires restricting the
     prior support to a neighborhood $\Theta$ avoiding those zeros.
   - In the proof of Theorem 2.3 (`main.tex:382–386`), small total variation distance between a
     posterior $P$ and a Gaussian does not by itself control the location of an arbitrary posterior
     mode/argmax (`tvDist_small_not_control_mode`, since modifying a density on a set of tiny
     measure can place a spike anywhere). In contrast, small TV distance rigorously controls every
     posterior median (`posterior_median_dist_le_of_tvDist_gaussian`) and posterior samples
     (`posterior_sample_accuracy_of_tvDist_gaussian`). Both the corrected MLE-centered posterior
     median theorem (`powerLawAE_median_accuracy_of_bvm`, which takes MLE concentration alongside
     MLE-centered BvM TV closeness as explicit hypotheses) and the posterior-sample accuracy theorem
     (`powerLawAE_sample_accuracy_of_bvm`) are proved, together with a concrete non-vacuity witness
     (`gaussianLocationModel_bvm_nonvacuity_witness`).

3. **Outcome-label sign convention in Proposition 2.4 (`prop:prob_under_noise`, `eq:depoldef`, `main.tex:408–413`)**:
   Under the depolarizing noise channel `eq:depoldef` starting from $\cos\theta |0\rangle +
   \sin\theta |1\rangle$, the expression $\frac{1}{2} - \frac{1}{2} e^{-\gamma k}
   \cos(2(2k+1)\theta)$ reduces at $\gamma = 0$ to $\sin^2((2k+1)\theta)$, which is the probability
   of outcome $|1\rangle$ (`depolarizing_prob_outcome_one`), while outcome $|0\rangle$ has the
   complementary sign $\frac{1}{2} + \frac{1}{2} e^{-\gamma k} \cos(2(2k+1)\theta)$
   (`depolarizing_prob_outcome_zero`). Because Fisher information is symmetric under $p \mapsto 1 - p$,
   both outcomes yield the exact same noisy Fisher information (`noisy_bernoulli_fisherInfo_eq`).

4. **Missing factor of $2$ in the two-sided Multiplicative Chernoff Bound (Theorem 3.2, `main.tex:493`)**:
   The third inequality of Theorem 3.2 states $\Pr[|X - \mu| \ge \delta \mu] \le
   e^{-\mu \delta^2 / 3}$ without the union-bound factor of $2$. For a single $\mathrm{Bernoulli}(1/2)$
   variable ($\mu = 1/2$, $\delta = 1/2$), the left-hand side equals $1$ while $e^{-1/24} < 1$
   (`multiplicative_chernoff_two_sided_without_two_false`). The sharp repaired two-sided bound
   with factor $2$ is proved in `multiplicative_chernoff_two_sided`, and all downstream results
   (**Corollary 3.3**, **Lemmas 3.4 & 3.9**, **Theorem 3.7**) are proved using it.

5. **Hadamard-basis iterate (`eq:hae`, `main.tex:530`) and measurement sign (`main.tex:629, 646`)**:
   - The displayed expression in `eq:hae` writes the iterate in the $\{|+\rangle, |-\rangle\}$ basis
     using the final Hadamard-rotated amplitudes $\cos((2k+1)\theta - \pi/4)$ and
     $\sin((2k+1)\theta - \pi/4)$, which differ from the unrotated state
     $|\phi_0\rangle = \cos\theta |0\rangle + \sin\theta |1\rangle$ at $k = 0$
     (`eq_hae_literal_k0_ne_counterexample`). Moreover, measuring the second register in the
     Hadamard basis exhibits the $\cos^2((2k+1)\theta - \pi/4)$ interference when the good/bad
     ancilla registers coincide (`measureProb_hadamardSecond_groverIterate_same_ancilla`), whereas
     for orthogonal ancilla states $\langle x | x' \rangle = 0$ the measurement probability is
     identically $1/2$ (`measureProb_hadamardSecond_groverIterate_orthogonal_ancilla`); alternatively,
     acting within the 2D Grover subspace directly yields `subspaceHadamardIterate_initState`.
   - Lines `main.tex:629` and `646` write $\cos^2(\cdots + \pi/4)$ instead of
     $\cos^2(\cdots - \pi/4)$, which reverses the parity assignment between $t = 0$ and $t = 1$.
     Using the actual probability $\cos^2((2k+1)\theta - \pi/4)$ gives $p_+ \ge 3/4$ for even $t$
     and $p_+ \le 1/4$ for odd $t$ (`hadamard_parity_prob_gap`), matching Algorithm 3.1 line 586
     and Propositions 3.5–3.6 (`qoprime_branch_in_interval`, `qoprime_branch_out_interval`).

6. **Strict `< 1/4` error and modular boundary wraparound in Theorem 3.7 (`main.tex:610, 633, 650, 657–676`)**:
   - Lemmas 3.4 and 3.9 and Propositions 3.5 and 3.6 state a non-strict error bound $\le 1/4$ for
     the modular remainders. Allowing equality at $1/4$ breaks Chinese Remainder Theorem alignment
     at half-integer values of $M$ (`qoprime_non_strict_quarter_counterexample`: for $N_1 = 3$,
     $N_2 = 5$, $M = 7.5$, remainders shifted by $+1/4$ and $-1/4$ yield CRT reconstruction error
     $5.5$). The trigonometric inversion actually achieves a **strict** $< 1/4$ error
     (`qoprime_arccos_est_error_lt`), which guarantees that the half-width intervals intersect
     nonemptily (`fractional_interval_intersection_nonempty`) and yields strict circular error
     $< 1/2$ modulo $N$ (hence angle error $< \pi/(4N)$) everywhere (`crt_fractional_reconstruction_exact`,
     `qoprime_main_theorem`).
   - For $M \in [0, 1/2) \cup (N - 1/2, N]$, modular reconstruction modulo $N$ can wrap across
     $0 \equiv N \pmod N$ (`qoprime_boundary_wraparound_counterexample` at $M = 0.05$), so the
     non-modular real error bound $|\hat{M} - M| < 1/2$ holds on $M \in [1/2, N - 1/2]$, while the
     circular distance modulo $N$ is $< 1/2$ on all of $[0, N]$.

7. **Group-divisibility and noise-regime conditions in `eq:noiselessalgo` (`main.tex:697`) and `eq:noisylimit` (`main.tex:789–794`)**:
   - In the noiseless group-product scaling (`main.tex:691–700`), if $q \nmid k$ and the moduli are
     partitioned into disjoint groups leaving a smaller remainder group of size $k \bmod q < q$,
     that remainder group has larger depth $\Theta(\varepsilon^{-(1 - (k \bmod q)/k)})$. Thus the
     stated depth $\Theta(\varepsilon^{-(1 - q/k)})$ holds for equal-size-$q$ groups (for instance
     when $q \mid k$, or using overlapping size-$q$ covering groups), as formalized in
     `qoprime_noiseless_group_asymp`.
   - In the noisy classical limit `eq:noisylimit` (`main.tex:788–795`), the optimal parameter
     $k^*(\varepsilon, \gamma) = \frac{\log(\pi/\varepsilon)}{\log(\frac{\log(1/\varepsilon)}
     {2\gamma \log(\pi/\varepsilon)})}$ tends to $+\infty$ (so $\lceil k^*/(k^*-1)\rceil = 2$)
     precisely in the regime $0 < \gamma < 1/2$, under which `qoprime_noisy_classical_limit`
     proves the exact limit $\lim_{\varepsilon \to 0^+} \varepsilon^2 N(k^*, k^*-1, \gamma,
     \varepsilon, \delta) = 2C (2\gamma e)\log(8/\delta)$.
