# Commutator lengths in general linear group over a skew-field (`arXiv:2008.11773v3`)

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2008.11773v3`).

### Constant Term in Theorem 1 Proof Display ($s(\kappa^d)$)

1. **Section 3, line 500 (proof of Theorem 1, propagated to Corollary 1, lines 317–321, and Corollary 2, line 601)**:
   - **Statement in `arXiv:2008.11773v3`**: Line 500 states
     $$s(\kappa^d) = d(8n^2 - 13n + 8) - 2n^2 + 3n - 1.$$
   - **Note**: Evaluating $s(\kappa) = \max(0, \kappa_1 - 2) + \sum_{i=2}^{n-1} \max(0, \kappa_i - 1)$ on $\kappa^d = d\mu + (4d - 1)\lambda$ with $\mu = (6, 3, \dots, 3)$, $\lambda_1 = 2(n - 1)$, and $\lambda_i = 4(n - i)$ ($2 \le i \le n - 1$) yields
     $$\kappa^d_1 - 2 = 6d + (4d - 1)\cdot 2(n - 1) - 2 = d(8n - 2) - 2n,$$
     $$\sum_{i=2}^{n-1} (\kappa^d_i - 1) = \sum_{i=2}^{n-1} \bigl(3d + (4d - 1)\cdot 4(n - i) - 1\bigr) = d(8n^2 - 21n + 10) - 2n^2 + 5n - 2,$$
     so the exact value is
     $$s(\kappa^d) = d(8n^2 - 13n + 8) - 2n^2 + 3n - 2,$$
     which is $1$ smaller than the displayed right-hand side on line 500.
   - **Witness**: `erratum_sKappa_kappaPow_finTwo_one` in `Papers/arxiv_2008_11773/SingleCommutator.lean` proves for $n = 2$, $d = 1$ that `sKappa (kappaPow 2 1) = 10`, whereas the displayed formula gives `1 * (8 * 2 ^ 2 - 13 * 2 + 8) - (2 * 2 ^ 2 - 3 * 2 + 1) = 11`.
   - **Resolution**: Since $s(\kappa^d)$ is an upper bound on the commutator length of $\tau$, Theorem 1 (`theorem_lengthOfTau`), Corollary 1 (`corollary_lower`), and Corollary 2 (`corollary_necessary`) all remain valid as stated, while our formalization also proves the sharper `- 2` identity `sKappa_kappaPow` (`theorem_lengthOfTau_sharp`, `corollary_lower_sharp`, and `corollary_necessary_sharp` with $6n^2 - 10n + 6$).

### Minor Typographical Notes in Proofs (Resolved Directly in Lean)

No further mathematical discrepancies were encountered; the following typographical slips in `main.tex` are noted for completeness:

- **Line 250 (Equation (2))**: the second case prints `$j \ne k, i \ne q$` instead of `$j \ne p, i \ne q$` (`commutatorElement_transvectionUnit_eq_one` in `ElementaryRelations.lean`).
- **Line 426 (Lemma 5)**: the final subscript prints `$H_{\kappa^p}$` instead of `$H_{\le \kappa^p}$` (`mem_hBounded_mul_uvu_of_isCommutatorProduct` in `LowerBound.lean`).
- **Line 430 (Lemma 6)**: prints `$\kappa \in \mathbb{N}_0^{d-1}$` instead of `$\kappa \in \mathbb{N}_0^{n-1}$` (`hBoundedSet_mul_uvu_inter_diagonalSubgroup` in `LowerBound.lean`).
- **Line 521 (Lemma 10)**: prints `$d_n \in \mathbb{N}_0$` for `$d_i \in \mathbb{N}_0$` (`lemma_conj` in `ConjugacyReduction.lean`).
- **Line 570 (Lemma 11)**: prints `$[v' h_1 v'^{-1}, u' \tau v^{-1}]$` instead of `$[v' h_1 v'^{-1}, u' \tau v'^{-1}]$` (`exists_commutator_factors_of_lower_mul_diag_mul_upper` in `UpperBound.lean`).

## Source & Attribution

- **Title**: *Commutator lengths in general linear group over a skew-field*
- **Author(s)**: Pavel Gvozdevsky
- **Copyright**: Copyright © 2020 Pavel Gvozdevsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2008.11773 (`arXiv:2008.11773v3`); DOI: https://doi.org/10.1007/s10958-022-05975-w; Journal of Mathematical Sciences (United States), Vol 264:1 (2022), pp. 29–38
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, notations, intermediate lemmas, theorems, and corollaries of Pavel B. Gvozdevsky's paper (`main.tex`, `arXiv:2008.11773v3`) in Lean 4, including self-contained proofs of the external prerequisites cited from Artin (Dieudonné determinant) and Egorchenkova–Gordeev (prescribed Gauss decomposition and $D$-regularity). All declarations across `Papers.arxiv_2008_11773` and the companion library module `PaperLib.LinearAlgebra.GeneralLinearGroup.DieudonneDeterminant` compile **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized theorems.

All paper-specific declarations live inside `namespace Papers.arxiv_2008_11773`.

## Module Map

| Module | Contents | Source Anchor |
|:--- |:--- |:--- |
| `PaperLib.LinearAlgebra.GeneralLinearGroup.DieudonneDeterminant` | Dieudonné determinant `GL ι D →* Abelianization Dˣ`, kernel `E(ι, D)`, `[GL, GL] = E` (outside `n = 2, F₂`) | Section 2.1–2.2 (Artin, *Geometric Algebra*) |
| `Papers.arxiv_2008_11773.WordCommutatorLength` | Cyclic shift and interleaved/inverted word commutator-length bounds | Section 3 (Lemmas 7–8) |
| `Papers.arxiv_2008_11773.ElementaryRelations` | Adjacent indices `adjLeft`/`adjRight`, `h_{i,j}(\varepsilon)`, `X_{i,j}`, Steinberg relations (1)–(4), `Z(E(n, R))` | Section 2.1 (Equations (1)–(4)) |
| `Papers.arxiv_2008_11773.LinearGroupNotations` | Triangular subgroups `B`, `B⁻`, normalizers, intersections, `U_k`, `V_k`, `H_{≤ κ}`, widths `c, C, C'`, central `+ 1` bound | Sections 2.2–2.3, 3 |
| `Papers.arxiv_2008_11773.DivisionAlgebraRescaling` | Wedderburn infinite center, central reduced-norm rescaling, `ℍ[ℝ]ˣ` width `1` benchmark | Section 4 (Theorem 2, Lemma 11) |
| `Papers.arxiv_2008_11773.SylvesterRegularity` | Sylvester operator and upper/lower unitriangular commutator surjectivity | Section 4 (Egorchenkova–Gordeev, Prop. 4.1) |
| `Papers.arxiv_2008_11773.PrescribedGaussBlocks` | Bordered transvection conjugation, center characterization, and Schur complement factorization | Section 4 (Egorchenkova–Gordeev, Thm. 2.1) |
| `Papers.arxiv_2008_11773.PrescribedGauss` | Prescribed Gauss decomposition `v diag(1, ..., 1, τ) u` for non-central matrices over arbitrary division rings | Section 4 (Egorchenkova–Gordeev, Thm. 2.1) |
| `Papers.arxiv_2008_11773.BruhatGaussLower` | Exponents `λ, μ, κ^p`, absorption (Lemma 1), inductive `V`-factorization, Lemmas 2–3 | Section 3 |
| `Papers.arxiv_2008_11773.LowerBound` | Lemmas 4–6, `s(κ)`, Lemma 9, exact `s(κ^d)`, Theorem 1, Corollary 1 | Section 3 |
| `Papers.arxiv_2008_11773.ConjugacyReduction` | Steinberg LDU factorization, downward conjugation step, tuple-partition reduction, Lemma 10 | Section 4 |
| `Papers.arxiv_2008_11773.UpperBound` | Lemma 11 and Theorem 2 in finite and `ℕ∞` ceiling forms, plus `ℍ[ℝ]` witnesses | Section 4 |
| `Papers.arxiv_2008_11773.SingleCommutator` | Corollaries 2–5, joint `ℍ[ℝ]` theorem, `n = 2, d = 1` constant-term witness | Section 5, Section 3 (line 500) |

## Main Results Verified

- **Theorem 1**: `theorem_lengthOfTau` (and sharp `theorem_lengthOfTau_sharp` with `- 2` instead of `- 1`) in `Papers/arxiv_2008_11773/LowerBound.lean`.
- **Corollary 1**: `corollary_lower`, `corollary_lower_sharp`, `corollary_lower_top`, and `corollary_lower_real` in `Papers/arxiv_2008_11773/LowerBound.lean`.
- **Theorem 2**: `theorem_upper_gl`, `theorem_upper_elementary`, `theorem_upper_gl_enat`, `theorem_upper_elementary_enat`, and `theorem_upper` in `Papers/arxiv_2008_11773/UpperBound.lean`.
- **Single-commutator criteria (Section 5)**:
  - **Corollary 2**: `corollary_necessary` (and sharp `corollary_necessary_sharp`),
  - **Corollary 3**: `corollary_sufficient_gl`,
  - **Corollary 4**: `corollary_sufficient_elementary`,
  - **Corollary 5**: `corollary_stable_elementary_single_commutator` (and `isCommutatorProduct_one_stableElementarySubgroup`) for the stable elementary group $E(D)$ without finiteness hypotheses on $c$,
  - `quatReal_joint_main_theorems` instantiating exact commutator widths $c = C = C' = 1$ and stable single-commutator surjectivity on Hamilton's quaternions $\mathbb{H}[\mathbb{R}]$.
