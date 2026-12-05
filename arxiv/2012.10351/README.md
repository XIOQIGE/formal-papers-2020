# Universal Approximation in Dropout Neural Networks (`arXiv:2012.10351v1`)

Lean 4 formalization of *Universal Approximation in Dropout Neural Networks* (`arXiv:2012.10351v1`).

## Source & Attribution

- **Title**: *Universal Approximation in Dropout Neural Networks*
- **Author(s)**: Oxana A. Manita, Mark A. Peletier, Jacobus W. Portegies, Jaron Sanders, Albert Senen-Cerda
- **Copyright**: Copyright © 2020 Oxana A. Manita, Mark A. Peletier, Jacobus W. Portegies, Jaron Sanders, Albert Senen-Cerda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.10351 (`arXiv:2012.10351v1`); arXiv cs.LG (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all compiled definitions, lemmas, propositions, theorems, corollaries, and
mathematical examples in `UADNNs.tex` (`arXiv:2012.10351v1`) inside
`namespace Papers.arxiv_2012_10351`, proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Three minor discrepancies in the compiled source — a missing minus sign in the literal left
one-sided derivative formula (Eq. (34), `UADNNs.tex:1007`), an invalid intermediate bound on the
unweighted event $\mathcal{E}_{F,N}(\delta_1)$ inside the proof of Lemma 16
(`UADNNs.tex:2465–2511`), and the literal quantifier order in Lemma 3 (`UADNNs.tex:285–305`) —
are documented collegially under `## Formalization Notes` below with compiling counterexamples in
`ErrataWitnesses.lean`, and repaired so that all downstream theorems (`lem_copy_input_intro`,
Lemma 16, Theorem 15, and Corollary 4) are proved in full.

The paper's shallow-network universal approximation prerequisites (Leshno–Lin–Pinkus–Schocken
theorem in $L^p(\mu)$ and $C(K)$) are proved under standard Lean axioms in the reusable
`PaperLib.Analysis.Approximation.LeshnoNetwork.{Mollification,UniversalApprox}` modules and
imported directly.

## Module Map

- `Papers/arxiv-2012.10351.lean`: umbrella module re-exporting all modules below.
- `Papers/arxiv-2012.10351/NetworkDefs.lean`: Hadamard product, Frobenius-norm matrix bounds, ReLU,
  `FeedforwardNet`, shallow-network bridge (`PaperLib.Analysis.Approximation.ShallowNetwork.Basic`),
  `DropoutNet`, independent linear combinations, and `DDNNClass`.
- `Papers/arxiv-2012.10351/ProbHelpers.lean`: compact sup seminorm (`unitCubeSupSeminorm`),
  `L^r(μ)` seminorm (`memLpSeminorm`), weak law of large numbers and bounded `L^q` convergence
  helpers, and Bernoulli product probability spaces.
- `Papers/arxiv-2012.10351/DropoutClasses.lean`: `FeedforwardArch`, node-dropout and dropconnect
  specifications (shallow and deep), `DDNNClass` closure proofs, and the input-dropout
  counterexample (`example_dropout_on_input`).
- `Papers/arxiv-2012.10351/RandomApprox.lean`: Section 3 random-approximation theory
  (`function_in_span_dropout_expectations`, `thm_approximation_in_probability`, `cor_main`,
  `cor_leshno_shallow_dropconnect_Lp`, `cor_leshno_shallow_nodeDropout_Lp`, Section 3.2 examples,
  and `ex_MC_bad_regular`).
- `Papers/arxiv-2012.10351/ExplicitCoeffs.lean`: Section 3.3 explicit inclusion-exclusion
  coefficients (`example_mu_identity`, `example_expectation_subset`,
  `coefficients_aU_under_independence_conditions`).
- `Papers/arxiv-2012.10351/DropoutTreeDefs.lean`: Section 4.1–4.2 `FilteredBaseNet`, recursive
  radii `ValidRadii` / `constructRadii`, `DropoutTree` on `SimpleGraph.IsTree`, random and
  deterministic tree evaluations, and `ApProp`.
- `Papers/arxiv-2012.10351/CopyInput.lean`: Section 4.3 `MuInputCopyHom`, `IsMuInputCopy`,
  `lem_copy_input`, `lem_copy_input_intro`, and `lem_propprob_inheritance`.
- `Papers/arxiv-2012.10351/FullDropoutTree.lean`: Section 4.3 inductive attachment of i.i.d. child
  subtrees and existence of full dropout-trees satisfying `ApProp` (`exists_fullDropoutTree_apProp`).
- `Papers/arxiv-2012.10351/PrecompositionDefs.lean`: Section 4.4 first-layer precompositions,
  corrected one-sided derivatives at `0`, natural/identity/ReLU examples, and `AlphaNPrecomp`.
- `Papers/arxiv-2012.10351/SteppingStone.lean`: Section 4.4 `lem_Main_average_stepping_stone` via
  even/odd index pairing and WLLN.
- `Papers/arxiv-2012.10351/MainAverage.lean`: Section 4.4 `th_main_average`.
- `Papers/arxiv-2012.10351/DropconnectReLUArch.lean`: `IsReLUArch`, `expectedFilter`, and
  3-layer ReLU dropconnect realization helpers.
- `Papers/arxiv-2012.10351/DropconnectReLU.lean`: `co_dropconnect_relu_average` and
  `co_dropconnect_relu_average_exists`.
- `Papers/arxiv-2012.10351/ErrataWitnesses.lean`: compiling counterexamples and repairs for the
  three minor source discrepancies documented under `## Formalization Notes` below.

## Source Correspondence (`UADNNs.tex`, `arXiv:2012.10351v1`)

| Source item (`UADNNs.tex`) | Lean declaration(s) in `Papers.arxiv_2012_10351` |
| :--- | :--- |
| Theorem 1 (L209–220) | `thm_approximation_in_probability_intro` |
| Corollary 2 (L258–269) | `cor_main` |
| Lemma 3 (L285–305, repaired quantifier order) | `lem_copy_input_intro` |
| Corollary 4 (L312–328) | `co_dropconnect_relu_average`, `co_dropconnect_relu_average_exists` |
| Section 2 specifications (L386–458) | `FeedforwardNet`, `DropoutNet`, `FeedforwardArch`, `nodeDropoutNet`, `dropconnectNet` |
| Theorem 5 (L468–492) | `thm_approximation_in_probability`, `thm_approximation_in_probability_with_coeffs` |
| Example 1: one-hidden-layer dropconnect (L502–542) | `example_one_hidden_layer_dropconnect` |
| Example 2: deep dropconnect (L547–551) | `example_deep_dropconnect` |
| Example 3: deep node-dropout (L554–565) | `example_deep_node_dropout`, `variance_le_integral_unitCubeSupSeminorm_sq` |
| Example 4 (L568–579) | `example_dropout_on_input` |
| Corollary 6 (L591–602) | `cor_main`, `cor_main_of_lt`, `cor_main_indepFinSum` |
| Corollary 7: Leshno $L^r(\mu)$ universal approximation (L606–617) | `cor_leshno_shallow_dropconnect_Lp`, `cor_leshno_shallow_nodeDropout_Lp` |
| Proposition 8 (L636–646) | `coefficients_aU_under_independence_conditions`, `coefficients_aU_partition`, `coefficients_aU_dropconnect`, `coefficients_aU_dropoutNet` |
| Example 5 (L655–668) | `ex_MC_bad_regular` |
| Definition: vertex level & dropout-tree (L772–794) | `treeLevel`, `DropoutTree`, `DropoutTree.IsFull` |
| Definition: $\mu$-input-copy (L803–811) | `MuInputCopyHom`, `IsMuInputCopy` |
| Definition: $\mathsf{ApProp}$ (L885–910) | `ApProp` |
| Lemma 12 (L913–919) | `lem_propprob_inheritance` |
| Lemma 13 (L923–944) | `lem_copy_input`, `lem_copy_input_of_hadamard_eq`, `lem_copy_input_fin_iid` |
| Full dropout-tree existence (Section 4.3, L849–944) | `exists_fullDropoutTree_apProp`, `exists_fullDropoutTree_apProp_of_family` |
| Definition: precomposition & $(\alpha, N)$-precomposition (L956–958, L1040–1063) | `AlphaNPrecomp`, `nnGammaXi`, `nnGammaXiAvgFilt` |
| Examples 6–8: natural, identity, and ReLU precompositions (L996–998, L1031–1038) | `nnGammaXiAvgFilt_naturalPrecomp`, `example_zeroth_layer_id`, `example_zeroth_layer_relu` |
| Theorem 15 (L1067–1113) | `th_main_average` |
| Lemma 16 (L1117–1141) | `lem_Main_average_stepping_stone` |
| Lemma 17 (L1202–1218) | `function_in_span_dropout_expectations` |
| Lemma 18 (L1299–1315) | `example_mu_identity` |
| Lemma 19 (L1357–1370) | `example_expectation_subset`, `example_expectation_subset_filter`, `example_expectation_subset_partition` |
| Source discrepancy witnesses (`UADNNs.tex:285–305`, `1007`, `2465–2511`) | `erratum_literalLeftSlope_id`, `erratum_literalLeftSlope_abs_counterexample`, `erratum_oscillation_bound_false_relu`, `erratum_oscillation_bound_false_abs`, `erratum_oscillation_bound_false_id_oscillatingG`, `bernoulli_oscillation_counterexample_pos_prob`, `erratum_intro_lemma_literal_openBall`, `erratum_intro_lemma_literal_copyInputSup` |

## Formalization Notes

1. **Sign of the left one-sided derivative $\sigma_-$ (Eq. (34), `UADNNs.tex:1007`, `arXiv:2012.10351v1`)**:
   Eq. (34) defines $\sigma_- := \lim_{\alpha \downarrow 0} (\sigma_0(-\alpha) - \sigma_0(0)) / \alpha$, omitting the minus sign in the denominator.
   Under this literal formula, $\sigma_0(y) = y$ yields $\sigma_- = -1$ and $\sigma_+ = 1$ ($\sigma_- + \sigma_+ = 0$), conflicting with Example 7 (`UADNNs.tex:1031–1034`) and causing division by zero in Eq. (37) (`UADNNs.tex:1060`), while $\sigma_0(x) = |x|$ satisfies every literal assumption of Lemma 16 and Theorem 15 ($\sigma_- = \sigma_+ = 1$) even though the alternating sum $\Xi^\ell(x)$ vanishes identically for all $\alpha > 0$, $N \ge 1$, and $x \in \mathbb{R}$.
   Compiling counterexamples and repairs are in `Papers/arxiv-2012.10351/ErrataWitnesses.lean` (`Papers.arxiv_2012_10351.erratum_literalLeftSlope_id`, `Papers.arxiv_2012_10351.erratum_literalLeftSlope_abs_counterexample`).
   Using the standard left derivative at $0$, $\sigma_- := \lim_{\alpha \downarrow 0} (\sigma_0(-\alpha) - \sigma_0(0)) / (-\alpha)$ (`HasDerivWithinAt σ₀ σ_minus (Set.Iic 0) 0`), gives $\sigma_- = \sigma_+ = 1$ for $\mathrm{id}$ (`Papers.arxiv_2012_10351.repaired_slope_id`), excludes $|\cdot|$ via $\sigma_- + \sigma_+ = 0$ (`Papers.arxiv_2012_10351.repaired_slope_abs`), and makes Lemma 16, Theorem 15, and Corollary 4 hold in full.

2. **Intermediate oscillation estimate on $\mathcal{E}_{F,N}(\delta_1)$ (Lemma 16 proof, `UADNNs.tex:2465–2511`, `arXiv:2012.10351v1`)**:
   In the Appendix proof of Lemma 16, `UADNNs.tex:2476–2511` asserts that controlling the unweighted empirical deviation $\bigl|(2N)^{-1} \sum_{i=1}^{2N} F^{\ell,i}/\mathbb{E}[F^\ell_{rc}] - 1\bigr| < \delta_1$ yields a bound $\le C_1 \delta_1$ on the alternatingly weighted sum $(2N)^{-1} \sum_{i=1}^{2N} (F^{\ell,i}/\mathbb{E}[F^\ell_{rc}] - 1)(-1)^i \sigma_0((-1)^i \alpha (I \odot G^{\ell,i}) x)_c$.
   On the alternating filter $F_i = \mathbf{1}_{\mathrm{Even}(i)}$ (which has mean $E_F = 1/2$, unweighted deviation $0 < \delta_1$, and positive probability $2^{-2N}$ under i.i.d. $\mathrm{Bernoulli}(1/2)$), the weighted sum equals $\alpha/2$ for $\sigma_0 = \mathrm{ReLU}$ and $\alpha$ for $\sigma_0 = |\cdot|$ at $x = 1$ (`Papers.arxiv_2012_10351.erratum_oscillation_bound_false_relu`, `Papers.arxiv_2012_10351.erratum_oscillation_bound_false_abs`, `Papers.arxiv_2012_10351.erratum_oscillation_bound_false_id_oscillatingG`, `Papers.arxiv_2012_10351.bernoulli_oscillation_counterexample_pos_prob`).
   The statement of Lemma 16 itself holds as stated: `Papers/arxiv-2012.10351/SteppingStone.lean` replaces that step by pairing consecutive even and odd indices $(2k, 2k+1)$ (`evenOddEquiv`, `measurePreserving_evenOddPair`) and applying the weak law of large numbers directly to the $N$ i.i.d. pair summands.

3. **Quantifier order in Lemma 3 (`UADNNs.tex:285–305`, `arXiv:2012.10351v1`)**:
   Literally read, Lemma 3 quantifies *"for every $K > 0$ there exists a $\delta > 0$ such that [Eq. (6), `UADNNs.tex:287–303`] converges to zero in probability as $N \to \infty$"*, placing $\exists \delta > 0$ outside the convergence-in-probability tolerance $\forall \rho > 0$ (unlike Lemma 13 at `UADNNs.tex:925`).
   For any $\delta > 0$, taking $m = n = 1$, $\sigma = \mathrm{id}$, $W = 1$, $b = 0$, $F^i \equiv 1$, $K = 1$, $\rho = \delta / 4$, $x = 0$, and $\tilde{x}^i = \delta / 2 \in B(0, \delta)$ makes the supremum error at least $\delta / 2 > \rho$ with probability $1$ for every $N \ge 1$ (`Papers.arxiv_2012_10351.erratum_intro_lemma_literal_openBall`, `Papers.arxiv_2012_10351.erratum_intro_lemma_literal_copyInputSup`).
   Placing $\rho > 0$ before $\exists \delta > 0$ (`Papers.arxiv_2012_10351.lem_copy_input_intro`, matching Lemma 13) repairs this discrepancy and holds in full.

4. **Independence between $F$ and $G$ filter sequences in Lemma 16 and Theorem 15 (`UADNNs.tex:1058–1141, 2662`, `arXiv:2012.10351v1`)**:
   Section 4.4 defines $\{F^{\ell, i}\}_{i \ge 1}$ and $\{G^{\ell, i}\}_{i \ge 1}$ as sequences of mutually independent copies of $F^\ell$ and $G^\ell$, and the proof at `UADNNs.tex:2662` uses independence between $F^{\ell, i}$ and $G^{\ell, i}$ to factor $\mathbb{E}[F^{\ell, i}_{rc} G^{\ell, i}_{cc}] = \mathbb{E}[F^{\ell}_{rc}] \mathbb{E}[G^{\ell}_{cc}]$.
   In `PrecompositionDefs.lean`, `IsAlphaNLeafSample.FG_indep` makes this independence between the $F$ and $G$ sequences explicit; without it (e.g., if $F^{\ell, i} = G^{\ell, i}$), the cross-expectation becomes $\mathbb{E}[(F^{\ell}_{rc})^2] \neq \mathbb{E}[F^\ell_{rc}]^2$ and the rescaled weights $V^\ell$ in Eq. (37) do not converge to $W^{(1)}$.

5. **Hypotheses and quantifiers in Corollary 7 (`UADNNs.tex:606–617`, `arXiv:2012.10351v1`)**:
   Corollary 7 invokes Proposition 1 of Leshno et al. (1993) for an a.e.-nonpolynomial activation $\sigma : \mathbb{R} \to \mathbb{R}$, which requires $\sigma$ to be measurable and locally bounded (`hσ_meas` and `hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Set.Icc (-R) R, |σ t| ≤ M`).
   Additionally, the source statement writes $\mathbb{R}^n$ for the input space $\mathbb{R}^d$, leaves $\zeta \in L^r(\mu)$, $q \in [1, \infty)$, and $p \in [0, 1)$ implicit, and writes $h$ for $g$ in the $L^q$ display. Both `cor_leshno_shallow_dropconnect_Lp` and `cor_leshno_shallow_nodeDropout_Lp` in `RandomApprox.lean` bind these parameters explicitly with `hσ_meas`, `hσ_loc`, and `hp : (p : ℝ) < 1`.
