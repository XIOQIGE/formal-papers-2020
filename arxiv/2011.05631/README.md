# Supercloseness of Finite Element Method on a Bakhvalov-Type Mesh for a Singularly Perturbed Problem with Two Parameters

## Source & Attribution

- **Title**: *Supercloseness of finite element method on a Bakhvalov-type mesh for a singularly perturbed problem with two parameters*
- **Author(s)**: Jin Zhang, Yanhui Lv
- **Copyright**: Copyright © 2020 Jin Zhang, Yanhui Lv (retained under CC BY 4.0)
- **Source**: [arXiv:2011.05631v2](https://arxiv.org/abs/2011.05631v2) (`arXiv:2011.05631v2`, `math.NA`, submitted 2020-11-11, updated 2021-01-04)
- **License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer**: Provided without warranties as stated in Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation notice**: This is an AI-generated Lean 4 formalization adapting the mathematical definitions, statements, and proofs from the source paper. No endorsement by the original authors is implied.

## Overview & Scope

This package formalizes the mathematical analysis of the linear finite element method on a Bakhvalov-type mesh for the one-dimensional two-parameter singularly perturbed convection–reaction–diffusion boundary value problem

$$-\varepsilon_1 u'' + \varepsilon_2 b(x) u' + c(x) u = f(x) \quad \text{in } \Omega = (0, 1), \qquad u(0) = u(1) = 0,$$

with $0 < \varepsilon_1, \varepsilon_2$, $b(x) \ge \lambda > 0$, $c(x) \ge \beta > 0$, and $c(x) - \tfrac{1}{2}\varepsilon_2 b'(x) \ge \gamma > 0$ on $\bar{\Omega} = [0, 1]$ (Eqs. (1)–(3)).

All theoretical results in Sections 1–4 (well-posedness, characteristic-root inequalities, derivative bounds, Shishkin decomposition, Bakhvalov-type mesh estimates, interpolation bounds, convection-term supercloseness estimates, Theorem 1, Theorem 2, and Theorem 3) and the exact-solution benchmark in Section 5 are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using the canonical `TauCeti` Sobolev spaces `H¹(0, 1)` (`TauCeti.W1p`) and `H¹₀(0, 1)` (`TauCeti.W1p0`). Section 5's floating-point convergence tables (Tables 1–6) are empirical numerical outputs and are not formalized.

All declarations live in `namespace Papers.arxiv_2011_05631` under `Papers/arxiv_2011_05631/` (with [`Convergence.lean`](Papers/arxiv_2011_05631/Convergence.lean) importing all other modules in the package).

## Section-to-Module Mapping

| Paper section | Content | Lean module(s) |
|:--- |:--- |:--- |
| Section 1 | Problem formulation (Eqs. (1)–(3)), Sobolev spaces, energy norm | `Defs.lean` |
| Section 2.1 | Characteristic roots `μ₀, μ₁`, inequalities (4)–(5), Lemma 1, Shishkin decomposition `u = S + E₀ + E₁` (Eqs. (6)–(7)) | `Defs.lean`, `Mesh.lean`, `Regularity.lean`, `Decomposition.lean` |
| Section 2.2 | Bakhvalov-type mesh (Eqs. (8)–(9)), weak/FEM formulations (Eqs. (10)–(11)), coercivity, Lax–Milgram well-posedness, Galerkin orthogonality | `Defs.lean`, `ElementCalculus.lean`, `FiniteElement.lean` |
| Section 2.3 | Mesh-size bounds (Lemma 2), weighted exponential bounds (Lemma 3, Eqs. (13)–(14)), mesh-difference bounds (Lemma 4) | `Mesh.lean` |
| Section 3 | Modified interpolant `Π u = S^I + E₀^I + π E₁` (Eqs. (17)–(20)), Lemma 5 (`‖P E₁‖_E`), Lemma 6 (`L²`), Lemma 7 (`H¹`), Theorem 1 (`‖u - u^I‖_E`) | `Defs.lean`, `Interpolation.lean`, `Convergence.lean` |
| Section 4 | Eight-term error decomposition (Eq. (22)), `I = 0` (Eq. (23)), `II + VI + VII + VIII` (Eq. (24)), `|III|` (Eq. (25)), Lemma 8 (`|IV|`), Lemma 9 (`|V|`), `‖Π u - u^N‖_E` (Eq. (40)), Theorem 2 (`‖u^I - u^N‖_E`), Theorem 3 (`‖u - u^N‖_E`) | `FiniteElement.lean`, `ConvectionLeft.lean`, `ConvectionBounds.lean`, `Convergence.lean` |
| Section 5 | Constant-coefficient exact-solution benchmark and simultaneous instantiation of Theorems 1–3 | `Benchmark.lean`, `Convergence.lean` |

## Main Results

| Source item | Lean declaration | Module |
|:--- |:--- |:--- |
| Inequalities (4)–(5) | `mu0_le_mu1`, `max_inv_mu0_eps1_mu1_le`, `eps2_mul_mu0_le`, `eps2_mul_inv_sqrt_eps1_mu1_le` | `Mesh.lean` |
| Weak & FEM well-posedness (Eqs. (10)–(11)) | `bilinearForm_coercive_energy`, `existsUnique_weakSolution`, `existsUnique_feSolution`, `galerkin_orthogonality` | `FiniteElement.lean` |
| Elliptic regularity | `weakSolution_isClassicalSolution`, `classicalSolution_exists_weakSolution` | `Regularity.lean` |
| Lemma 1 | `solution_deriv_bounds`, `solution_iteratedDeriv_bounds` | `Decomposition.lean` |
| Shishkin decomposition (Eqs. (6)–(7)) | `exists_shishkin_decomposition`, `exists_shishkin_decomposition_Ioo` | `Decomposition.lean` |
| Lemma 2 | `bakhvalov_meshSize_bounds`, `meshSize_le_inv_N` | `Mesh.lean` |
| Lemma 3 (Eqs. (13)–(14)) | `bakhvalov_meshSize_pow_mul_exp_left`, `bakhvalov_meshSize_pow_mul_exp_right` | `Mesh.lean` |
| Lemma 4 | `bakhvalov_meshSize_diff_mul_exp_le`, `bakhvalov_max_meshSize_diff_mul_exp_le` | `Mesh.lean` |
| Lemma 5 | `projE1_energyNorm_le` | `Interpolation.lean` |
| Lemma 6 | `interp_l2Norm_bounds` | `Interpolation.lean` |
| Lemma 7 | `interp_h1SemiNorm_bounds` | `Interpolation.lean` |
| Theorem 1 | `interp_energyNorm_le` | `Convergence.lean` |
| Eight-term identity (Eq. (22)) & `I = 0` (Eq. (23)) | `bilinearForm_piU_sub_eq_eight_terms`, `termI_eq_zero` | `Convergence.lean`, `FiniteElement.lean` |
| Combined terms `II + VI + VII + VIII` (Eq. (24)) | `terms_II_VI_VII_VIII_le` | `Convergence.lean` |
| Smooth convection `|III|` (Eq. (25)) | `termIII_smooth_convection_le` | `ConvectionLeft.lean` |
| Lemma 8 (`|IV|`) | `termIV_leftLayer_convection_le` | `ConvectionBounds.lean` |
| Lemma 9 (`|V|`) | `termV_rightLayer_convection_le` | `ConvectionBounds.lean` |
| Modified-interpolant bound (Eq. (40)) | `chi_energyNorm_le` | `Convergence.lean` |
| Theorem 2 | `supercloseness_energyNorm_le` | `Convergence.lean` |
| Theorem 3 | `uniform_convergence_energyNorm_le` | `Convergence.lean` |
| Section 5 exact solution & witness | `benchmarkExactSol_isClassicalSolution`, `benchmark_headline_theorems_inhabited` | `Benchmark.lean`, `Convergence.lean` |

## Formalization Notes

- **Explicit smoothness assumptions (Theorems 1–3, Lemma 8)**: Section 1 of the manuscript assumes that $b, c, f$ are "sufficiently smooth" on $[0, 1]$. The Lean statements make the regularity needed by each proof explicit: $b, c, f \in C^2([0, 1])$ for Theorem 1 (`interp_energyNorm_le`), $b \in C^1([0, 1])$ for Lemma 8 (`termIV_leftLayer_convection_le`, explicitly retaining the variable-$b$ derivative terms in the Linß-identity integration by parts), and $b, c, f \in C^3([0, 1])$ for Theorems 2–3 (`supercloseness_energyNorm_le`, `uniform_convergence_energyNorm_le`), together with the standing Section 1–2 assumptions ($b \ge \lambda > 0$, $c \ge \beta > 0$, $c - \tfrac{1}{2}\varepsilon_2 b' \ge \gamma > 0$, $q\|b'\|_\infty \varepsilon_2 \le \kappa(1 - p)$, $\tau \ge 5/2$, $N \ge 16$ with $4 \mid N$, $\mu_0^{-1} \le N^{-1}$, and $\sigma_0, \sigma_1 \le 1/4$).
- **Lemma 3 (Eq. (14))**: The printed right-layer index list writes $i = 3N/4 + 1, N/4 + 2, \dots, N - 1$, where the second index is a typographical slip for $3N/4 + 2$. `bakhvalov_meshSize_pow_mul_exp_right` proves the intended bound over $3N/4 + 1 \le i \le N - 1$.
- **Lemma 4 (Eq. (16))**: In the intermediate calculation for $T_{N/4 - 3}$, the printed proof rewrites $(1 - \xi(1/4 - 2N^{-1}))^\tau$ as $(\mu_0^{-1} + \xi N^{-1})^\tau$, omitting the factor of $2$ on $\xi N^{-1}$. The statement of Lemma 4 holds as written, and `bakhvalov_max_meshSize_diff_mul_exp_le` proves it with explicit constant $32\tau / p$.
- **Lemma 9**: The displayed inequality in Lemma 9 prints $|\mathrm{VII}|$ in place of $|\mathrm{V}|$, while the preceding text and proof estimate Term $\mathrm{V} = -\varepsilon_2 \int_0^1 b(\pi E_1 - E_1)\chi'\,dx$. `termV_rightLayer_convection_le` proves the intended estimate $|\mathrm{V}| \le C \varepsilon_2^{1/2} N^{-2} \|\chi\|_E$.
