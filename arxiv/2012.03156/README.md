# Quadratic Dynamics Over Hyperbolic Numbers (`arXiv:2012.03156`)

Lean 4 (`v4.36.0`, `module` system) formalization of Sandra Hayes, *Quadratic Dynamics Over Hyperbolic Numbers* (`arXiv:2012.03156`, dated Nov. 25, 2020), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Source & Attribution

- **Title**: *Quadratic Dynamics Over Hyperbolic Numbers*
- **Author(s)**: Sandra Hayes
- **Copyright**: Copyright © 2020 Sandra Hayes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.03156 (`arXiv:2012.03156`); arXiv math.DS (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, algebraic identities, theorems, lemmas, and topological classifications in the compiled text of `main.tex` (lines 1–191):

- **Hyperbolic numbers and Lorentz-invariant modulus**: `SplitComplex ℝ` equipped with the Euclidean product topology, hyperbolic unit $j$ ($j^2 = 1$, $j \neq \pm 1$), characterization of zero divisors as nonzero elements on the diagonals $x = \pm y$, non-invertibility of zero divisors, and invariance of $\sqrt{|x^2 - y^2|}$ under `unitary (SplitComplex ℝ)` and Lorentz boosts $\cosh t + j \sinh t$.
- **Characteristic coordinates and Theorem 1**: idempotent basis $\{\alpha, \alpha^*\}$ with $\alpha = \frac{1}{2}(1 - j)$ and $\alpha^* = \frac{1}{2}(1 + j)$, matrix conjugacy $T = \begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$ satisfying $T(f_c^n(z)) = f_{c_1}^n(X) + j f_{c_2}^n(Y)$, **Theorem 1** ($\mathbf{M_H} = S$), diagonal and intercept geometry of $S$, and the modulus-bounded Mandelbrot set $\mathbf{M_H} = S \cup D$.
- **Real filled Julia sets and Lemma 2**: fixed points $p_\pm = \frac{1 \pm \sqrt{1 - 4c}}{2}$, characterization $\mathbf{K}_{\mathbf{R}}(f_c) = \mathbf{K}(f_c) \cap \mathbb{R}$, and all three regimes of **Lemma 2** ($c > 1/4$, $c \in [-2, 1/4]$, and $c < -2$, proving $\mathbf{K}_{\mathbf{R}}(f_c)$ is a Cantor set in $[-p_+, p_+]$ via expanding `arcsin(x / p_+)` coordinates).
- **Hyperbolic filled Julia sets, Lemma 1, and Theorem 2**: product representation under $T$ (**Lemma 1**), all four topological regimes of **Theorem 2 (i)–(iv)** (connected filled rectangle for $c \in S$, Cantor set and totally disconnected for $c_1, c_2 < -2$, disconnected and not totally disconnected for mixed parameters, and empty when $c_1 > 1/4$ or $c_2 > 1/4$), and concrete parameter witnesses across every regime.

The closing open questions (lines 162–164, referring to Rochon's bicomplex Riemann zeta function and open-ended generalizations) are not formal claims of the paper and are left unformalized.

## Module Structure

| Module | Paper Section / Content | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2012_03156.Hyperbolic` | Algebra, zero divisors, Lorentz invariance, $T$, **Theorem 1**, $\mathbf{M_H} = S \cup D$ | `hyperbolicUnit`, `zeroDivisor_iff`, `hyperbolicModulus_lorentz_invariant`, `charCoordEquiv_iterate_hyperbolicQuadMap`, `hyperbolicMandelbrotSet_eq_square`, `modulusHyperbolicMandelbrotSet_eq` |
| `Papers.arxiv_2012_03156.RealJulia` | Fixed points $p_\pm$, **Lemma 2** ($c > 1/4$, $c \in [-2, 1/4]$, $c < -2$) | `realFilledJuliaSet`, `realQuadMap_fixedPt_iff`, `realFilledJuliaSet_eq_empty_of_gt_quarter`, `realFilledJuliaSet_eq_Icc_of_mem_Icc`, `isCantorSet_realFilledJuliaSet_of_lt_neg_two` |
| `Papers.arxiv_2012_03156.HyperbolicJulia` | **Lemma 1**, **Theorem 2 (i)–(iv)**, concrete parameter witnesses | `hyperbolicFilledJuliaSet`, `image_charCoordEquiv_hyperbolicFilledJuliaSet`, `hyperbolicFilledJuliaSet_connected_of_mem_square`, `hyperbolicFilledJuliaSet_cantor_of_lt_neg_two`, `hyperbolicFilledJuliaSet_mixed_of_mem_Icc_and_lt`, `hyperbolicFilledJuliaSet_empty_of_gt_quarter`, `hyperbolicFilledJuliaSet_classification` |
| `Papers.arxiv_2012_03156` | Umbrella re-export module | Re-exports all three submodules |
