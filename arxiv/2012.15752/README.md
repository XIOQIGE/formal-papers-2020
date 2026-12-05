# Solutions of Functional Equation $I(I(y, x), I(x, y)) = I(x, y)$ Involving Fuzzy Implications

Lean 4 formalization of Nageswara Rao Vemuri, *Some solutions of functional equation $I(I(y,x), I(x,y))=I(x,y)$ involving fuzzy implications* (`arXiv:2012.15752v1`).

## Source & Attribution

- **Title**: *Some solutions of functional equation $I(I(y,x), I(x,y))=I(x,y)$ involving fuzzy implications*
- **Author(s)**: Nageswara Rao Vemuri
- **Copyright**: Copyright © 2020 Nageswara Rao Vemuri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.15752 (`arXiv:2012.15752v1`); arXiv math.GM (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This formalization covers all definitions, lemmas, propositions, theorems, and examples in the compiled TeX source `NRV_IE.tex` (`arXiv:2012.15752v1`), built directly on canonical `unitInterval`, `TNorm`, `SNorm`, `IsFuzzyNegation`, `IsFuzzyImplication`, `FuzzyImplication`, `IsFGenerator`, `fImplication`, `IsGGenerator`, and `gImplication` definitions from `PaperLib`.

All proofs are checked completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero custom axioms. Three compiled statements in Section 2.5 (**Theorem 2.16**, **Lemma 2.17**, and the forward implication of **Theorem 2.19**) are false as stated in `arXiv:2012.15752v1` (refuted by the nonlinear $g$-generator $g_{\mathrm{sqrt}}(x) = \sqrt{x}$); we formalize public standard-Lean-axioms disproof theorems, non-vacuity witnesses, and sharp repairs alongside an intermediate piecewise formula counterexample in Section 2.2, as detailed below.

## Refuted Key Results

- **Theorem 2.16** (`NRV_IE.tex:394–397`, `arXiv:2012.15752v1`): claims that if a $g$-generated fuzzy implication $I_g$ satisfies `(IE)`, then $g(x) = g(1) \cdot x$ for all $x \in [0, 1]$. Refuted by `Papers.arxiv_2012_15752.not_thm_FE_gen` (via `Papers.arxiv_2012_15752.sqrtGGenerator` and `Papers.arxiv_2012_15752.sqrtGGenerator_half_ne_linear`; standing-hypothesis non-vacuity witnessed by `Papers.arxiv_2012_15752.exists_gGenerator_satisfiesIE_ne_goguen`; sharp characterization proved in `Papers.arxiv_2012_15752.satisfiesIE_gImplication_iff_linear_lower_bound`).
- **Lemma 2.17** (`NRV_IE.tex:416–419`, `arXiv:2012.15752v1`): repeats the conjunction $g(1) < \infty$ and $g(x) = g(1) \cdot x$ for all $x \in [0, 1]$ whenever $I_g$ satisfies `(IE)`. Refuted by `Papers.arxiv_2012_15752.not_lemma_g_imp_FE` (while the finiteness conclusion $g(1) < \infty$ holds and is proved in `Papers.arxiv_2012_15752.lemma_g_imp_FE_1`).
- **Theorem 2.19** (`NRV_IE.tex:441–451`, `arXiv:2012.15752v1`): claims that $I_g$ satisfies `(IE)` if and only if $I_g = I_{\mathrm{GG}}$. Refuted by `Papers.arxiv_2012_15752.not_thm_I_g_complete_sol` (via `Papers.arxiv_2012_15752.gImplication_sqrtGGenerator_ne_goguen`). The converse direction `(ii) => (i)` is proved in `Papers.arxiv_2012_15752.thm_I_g_complete_sol_converse`, and the sharp characterization $I_g = I_{\mathrm{GG}} \iff \text{(IE)} \wedge \text{(OP)}$ is proved in `Papers.arxiv_2012_15752.thm_I_g_complete_sol_sharp`.
- **Intermediate piecewise formula in Proof of Theorem 2.5(ii)** (`NRV_IE.tex:258–264`, `arXiv:2012.15752v1`): the proof displays a piecewise formula for $I_{S_D, N}$ that requires non-vanishing $N$. Refuted for general fuzzy negations by `Papers.arxiv_2012_15752.not_anImplication_drastic_eq_piecewise` and `Papers.arxiv_2012_15752.not_anImplication_drastic_eq_piecewise_godel` (sharp characterization proved in `Papers.arxiv_2012_15752.anImplication_drastic_eq_piecewise_of_nonVanishing`; Theorem 2.5(ii) itself holds unconditionally and is proved in `Papers.arxiv_2012_15752.satisfiesIE_anImplication_drastic`).

All remaining statements in the source paper are proved unconditionally (including Lemma 2.17(i) in `Papers.arxiv_2012_15752.lemma_g_imp_FE_1`, Theorem 2.19(ii) $\implies$ (i) in `Papers.arxiv_2012_15752.thm_I_g_complete_sol_converse`, Theorem 2.5(ii) in `Papers.arxiv_2012_15752.satisfiesIE_anImplication_drastic`, and the sharp characterizations); Theorem 2.19 is the final theorem of Section 2.5, and Section 3 is a prose conclusion with no additional claims.

## Formalization Notes

1. **Intermediate Piecewise Formula in the Proof of Theorem 2.5(ii)** (`NRV_IE.tex:258–264`, `arXiv:2012.15752v1`):
   - For $S = S_D$ (the drastic triangular conorm) and an arbitrary fuzzy negation $N$, the proof writes $I_{S_D, N}(x, y) = y$ if $x = 1$, $N(x)$ if $y = 0$, and $1$ otherwise. That piecewise identity holds if and only if $N$ is *non-vanishing* ($N(x) = 0 \iff x = 1$; cf. Baczyński & Jayaram, *Fuzzy Implications*, Proposition 2.4.8), a hypothesis not assumed in Theorem 2.5. When $N(x) = 0$ for some $x < 1$ and $y \in (0, 1)$, $S_D(N(x), y) = S_D(0, y) = y \neq 1$.
   - The Gödel threshold negation $N_{\mathrm{G}}(0) = 1$, $N_{\mathrm{G}}(x) = 0$ ($x > 0$) at $(x, y) = (1/2, 1/2)$ gives $I_{S_D, N_{\mathrm{G}}}(1/2, 1/2) = 1/2 \neq 1$ (`not_anImplication_drastic_eq_piecewise_godel`, universal disproof `not_anImplication_drastic_eq_piecewise`), while the sharp equivalence is proved in `anImplication_drastic_eq_piecewise_of_nonVanishing` and Theorem 2.5(ii) itself is proved unconditionally in `satisfiesIE_anImplication_drastic` (`Basic.lean`).

2. **Nonlinear $g$-Generators Satisfying `(IE)` (Theorem 2.16, Lemma 2.17, and Theorem 2.19)** (`NRV_IE.tex:394–456`, `arXiv:2012.15752v1`):
   - In the proof of Theorem 2.16 (`NRV_IE.tex:409–410`), the pseudoinverse $g_1^{(-1)}$ (where $g_1(x) = g(x) / g(1)$) is inverted as $g_1^{-1}$ at $\frac{1}{x} g_1(x)$. When $g(x) > g(1) \cdot x$ on $(0, 1)$, one has $\frac{1}{x} g_1(x) > 1 = g_1(1)$, so $g_1^{(-1)}(\frac{1}{x} g_1(x)) = 1$ lies in the constant saturation region $[g_1(1), \infty]$ where $g_1^{(-1)}$ is not injective. Any $g$-generator with $g(1) < \infty$ and $g(x) \ge g(1) \cdot x$ on $[0, 1]$ generates an implication $I_g$ satisfying `(IP)` and therefore `(IE)` by Lemma 2.14 (`NRV_IE.tex:381–383`).
   - Concrete counterexample and non-vacuity witness: $g_{\mathrm{sqrt}}(x) = \sqrt{x}$ on $[0, 1]$ is a $g$-generator (`isGGenerator_sqrtGGenerator`) whose generated implication $I_{g_{\mathrm{sqrt}}}(x, y) = \min(1, y / x^2)$ ($x > 0$) satisfies `(IP)` (`hasIdentityPrinciple_gImplication_sqrtGGenerator`) and `(IE)` (`satisfiesIE_gImplication_sqrtGGenerator`), yet $g_{\mathrm{sqrt}}(1/2) = 1/\sqrt{2} \neq 1/2 = g_{\mathrm{sqrt}}(1) \cdot (1/2)$ (`sqrtGGenerator_half_ne_linear`) and $I_{g_{\mathrm{sqrt}}}(1/2, 1/8) = 1/2 \neq 1/4 = I_{\mathrm{GG}}(1/2, 1/8)$ (`gImplication_sqrtGGenerator_ne_goguen`), packaged in `exists_gGenerator_satisfiesIE_ne_goguen` (`GGenerated.lean`).
   - Disproofs and sharp characterizations: `Papers.arxiv_2012_15752.not_thm_FE_gen` (Theorem 2.16), `Papers.arxiv_2012_15752.not_lemma_g_imp_FE` (Lemma 2.17), and `Papers.arxiv_2012_15752.not_thm_I_g_complete_sol` (Theorem 2.19) formally refute these three claims under standard Lean axioms, alongside the sharp characterizations `satisfiesIE_gImplication_iff_hasIdentityPrinciple`, `satisfiesIE_gImplication_iff_linear_lower_bound`, and `thm_I_g_complete_sol_sharp` (`GGenerated.lean`).

## Module Map

- [`Papers/arxiv_2012_15752.lean`](Papers/arxiv_2012_15752/): root module re-exporting all formalization submodules.
- [`Papers/arxiv_2012_15752/Basic.lean`](Papers/arxiv_2012_15752/Basic.lean):
  - Functional equations `(IE)` (`SatisfiesIE`) and `(GFE)` (`SatisfiesGFE`), and left neutrality on the range of $I$ (`HasLeftNeutralityOnRange`).
  - Vemuri–Jayaram composition $(I \triangledown J)(x, y) = I(J(y, x), J(x, y))$ (`triangledown`, `FuzzyImplication.triangledown`), closure on fuzzy implications (`triangledown_isFuzzyImplication`), associativity (`triangledown_assoc`), and idempotent characterization of `(IE)` (`triangledown_self_eq_self_iff`).
  - Theorem 2.1 (`thm_OP_FE`): under `(OP)`, $I$ satisfies `(IE)` iff $I$ satisfies `(NP)` on its range, plus the corollary under `(IP)` and `(NP)` (`satisfiesIE_of_hasIdentityPrinciple_of_hasLeftNeutrality`).
  - Theorem 2.3 (`thm_FE_R_imp`, `thm_FE_rImplication`): every $R$-implication $I_T$ satisfies `(IE)`.
  - Theorem 2.5 (`thm_SN_imp_cases_FE`): $(S, N)$-implications satisfy `(IE)` when $S = S_{\mathbf{M}}$ (`SNorm.godel`), $S = S_D$ (`SNorm.drastic`), or $S(N(x), x) = 1$, together with `not_anImplication_drastic_eq_piecewise` and `not_anImplication_drastic_eq_piecewise_godel` analyzing the intermediate piecewise formula in case (ii).
- [`Papers/arxiv_2012_15752/QLAndFGenerated.lean`](Papers/arxiv_2012_15752/QLAndFGenerated.lean):
  - $QL$-operations (`qlOperation`) and $QL$-implications (`IsQLImplication`, `qlImplication`), global left neutrality (`hasLeftNeutrality_qlOperation`), and Lemma 2.7 (`lemma_QL_IP`: `(IP)` implies `(IE)` for $QL$-implications).
  - Theorem 2.8 (`ql_imp_FE`, `qlImplication_satisfiesIE`): $QL$-implications satisfy `(IE)` when (i) $S$ is a positive t-conorm (`qlOperation_eq_weber_of_isPositiveSNorm`), (ii) $T = T_{\mathbf{M}}$ (`hasIdentityPrinciple_qlOperation_godel`, `satisfiesIE_qlOperation_godel`, `isQLImplication_godel_lukasiewicz`), or (iii) $S = S_D$, $N$ is non-vanishing, and $T$ is positive (`qlOperation_drastic_eq_piecewise`, `satisfiesIE_qlOperation_drastic`, `isQLImplication_drastic_of_nonVanishing_of_isPositiveTNorm`).
  - Theorem 2.10 (`thm_no_fImplication_satisfiesIE`): no $f$-generated fuzzy implication satisfies `(IE)`.
- [`Papers/arxiv_2012_15752/GGenerated.lean`](Papers/arxiv_2012_15752/GGenerated.lean):
  - Positive finite rescaling invariance $I_{c \cdot g} = I_g$ (`gImplication_const_mul`) and normalized generator $g_1(x) = g(x) / g(1)$ (`normalizedGGenerator`, `isGGenerator_normalizedGGenerator`).
  - Lemma 2.12 (`lemma_g_imp_FE_1`: $g(1) < \infty$ when $I_g$ satisfies `(IE)`), Lemma 2.13 (`lemma_g_gen_imp_g_1_FE`), Lemma 2.14 (`lemma_g_imp_IP_FE`: `(IP)` implies `(IE)`), and Example 2.15 (`example_goguen_gImplication_FE`).
  - Theorem 2.18 (`thm_I_g_andOP`): equivalence of `(OP)` for $I_g$, linearity $g(x) = c \cdot x$ ($0 < c < \infty$), and $I_g = I_{\mathrm{GG}}$.
  - Theorem 2.19(ii) $\implies$ (i) (`thm_I_g_complete_sol_converse`), direct disproofs (`not_thm_FE_gen`, `not_lemma_g_imp_FE`, `not_thm_I_g_complete_sol`), standing-hypothesis non-vacuity (`exists_gGenerator_satisfiesIE_ne_goguen`), sharp characterizations repairing Theorem 2.16, Lemma 2.17, and Theorem 2.19(i) $\implies$ (ii) (`satisfiesIE_gImplication_iff_hasIdentityPrinciple`, `satisfiesIE_gImplication_iff_linear_lower_bound`, `thm_I_g_complete_sol_sharp`), and the square-root generator counterexample `sqrtGGenerator` (`satisfiesIE_gImplication_sqrtGGenerator`, `sqrtGGenerator_half_ne_linear`, `gImplication_sqrtGGenerator_ne_goguen`).
