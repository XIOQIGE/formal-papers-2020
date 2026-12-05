# $\mathcal{P}$-Canonical Forms and Drazin Inverses (`arXiv:2007.10199v5`)

Lean 4 formalization of Mohammed Mouçouf, *$\mathcal{P}$-canonical forms and Drazin inverses* (`arXiv:2007.10199v5`).

## Source & Attribution

- **Title**: *P-canonical forms and Drazin inverses*
- **Author(s)**: Mohammed Moucouf
- **Copyright**: Copyright © 2020 Mohammed Moucouf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.10199 (`arXiv:2007.10199v5`, updated 2021-09-27); arXiv math.RA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

Every definition, proposition, theorem, corollary, remark, and worked example in Sections 1–4 of `arXiv:2007.10199v5` is formalized in `namespace Papers.arxiv_2007_10199` with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Sections 1 & 2 (`Defs.lean`, `RecurrenceCanonicalForm.lean`)**:
  - Sequence spaces $\mathcal{C}_F = (\mathbb{N} \to F)$, nonzero geometric sequences $\mathcal{S}^*$, Kronecker delta sequences $\mathcal{S}^\circ$, $\mathcal{S} = \mathcal{S}^* \cup \mathcal{S}^\circ$, group algebra isomorphism $F_{\mathcal{S}^*} \simeq_F F[F^\times]$, direct-sum decomposition $F_{\mathcal{S}} = F_{\mathcal{S}^\circ} \oplus F_{\mathcal{S}^*}$, and characteristic polynomial characterizations.
  - Binomial sequences $\Lambda_i = (\binom{k}{i})_{k \ge 0}$ and dual binomial sequences $\widetilde{\Lambda}_i = (\binom{-k}{i})_{k \ge 0}$, Riordan's product formula, Vandermonde dual inversion, involutory algebra automorphism $\chi$ of $F\langle\mathcal{T}\rangle$, linear disjointness of $F\langle\mathcal{T}\rangle$ and $F_{\mathcal{S}^*}$, transcendence of $\Gamma = (0, 1, 2, \dots)$ over $F_{\mathcal{S}^*}$ in characteristic $0$, and direct sum $F_{\mathcal{S}}[\mathcal{T}] = F_{\mathcal{S}^\circ} \oplus F_{\mathcal{S}^*}[\mathcal{T}]$ (**Proposition 2.1**, **Remark 2.2**).
  - Purely geometric sequences (**Definition 2.3**), eventual agreement characterization (**Lemma 2.4**), and shift-equivalence characterization (**Remark 2.5**).
- **Section 3 — Matrix $\mathcal{P}$-Canonical Forms (`MatrixSpectral.lean`, `MatrixPCanonicalForm.lean`)**:
  - Matrix sequence isomorphism $\mathbf{M}_q(\mathcal{C}_F) \simeq_F \mathbf{M}_q(F)^{\mathbb{N}}$, existence and uniqueness of the matrix $\mathcal{P}$-canonical form, explicit formulas and nilpotency/index/Jordan–Chevalley properties of $N(A)$ and $\mathcal{A}_0, \dots, \mathcal{A}_m$ (**Proposition 3.1(1)–(8)**), eigenvalue and invertibility criteria (**Remarks 3.2–3.4**), index characterization by eventual agreement with a purely geometric sequence (**Corollary 3.5**), minimal polynomial degree bounds (**Corollary 3.6**), diagonalizability criterion (**Corollary 3.7**), and additive Jordan–Chevalley decomposition $A_s = \mathcal{A}_0(1)$, $A_n = A - A_s = N(A)(1) + \mathcal{A}_1(1)$ (**Corollary 3.8**).
- **Section 4 Part 1 — Drazin Inverses via $\mathcal{P}$-Canonical Forms (`DrazinPCanonicalForm.lean`)**:
  - Operators $\theta$, $\theta_\Psi = \Psi \oplus \theta$, $\theta_0$, $\widetilde{\theta}$, $\widetilde{\theta}_\Psi$, and $\widetilde{\theta}_0$, including explicit counterexamples showing $\theta_\Psi$ is not multiplicative in general.
  - Main formula $\pmb{A}_d = \widetilde{\theta}_0(\pmb{A}) + \pmb{0}_0 \pi_0$ (**Theorem 4.1**), integral-domain extension via $\overline{\mathrm{Frac}(R)}$ (**Remark 4.2**), reciprocal spectral expansion $A_d = \sum_{j=1}^p \pi_j \sum_{i=0}^m (-1)^i \lambda_j^{-i-1}(A - \lambda_j I_q)^i$ (**Remark 4.3**), general polynomial basis invariance (**Theorem 4.4**), and power basis $\mathcal{H} = (\Gamma^i)_{i \ge 0}$ with Stirling numbers of the second kind (**Theorem 4.5**).
- **Section 4 Part 2 — Real Trigonometric Decomposition & Coordinate Changes (`RealPCanonicalForm.lean`, `RealRecurrence.lean`)**:
  - Real/complex trigonometric identities $\frac{1}{2}(\pmb{\lambda} + \pmb{\overline{\lambda}}) = [r, \cos(\theta)]$ and $\frac{1}{2\mathrm{i}}(\pmb{\lambda} - \pmb{\overline{\lambda}}) = [r, \sin(\theta)]$, linear independence and transcendence of $\Gamma$ over $\mathbb{R}_{\mathbb{S}}$, characteristic polynomial characterizations and basis theorem for $\mathbb{R}_{\mathcal{S}^\circ} \oplus \mathbb{R}_{\mathbb{S}}[\Gamma]$, Stirling numbers of the first kind, and existence, uniqueness, and Drazin inverse evaluation by plugging $-k$ for $k$ in the real $\mathcal{P}$-canonical form relative to $(\mathbb{S}, \mathcal{H})$ (**Theorem 4.6**) and relative to $(\mathbb{S}, \mathcal{T})$ (**Proposition 4.7**).
  - Equivalence of the maximal nonzero-eigenvalue index bound for $(\mathcal{S}^*, \mathcal{H})$ and $(\mathcal{S}^*, \mathcal{T})$ in characteristic $0$ (**Remark 4.8**), together with $\mathcal{A}'_0 = \mathcal{A}_0$, $A_s = \mathcal{A}'_0(1)$, and the Stirling coordinate transformation formulas between $(\mathcal{S}^*, \mathcal{T})$ and $(\mathcal{S}^*, \mathcal{H})$ (**Remark 4.9**).
- **Worked Examples (`Examples.lean`)**:
  - Complete formalizations of **Examples 3.9, 4.10, 4.11, and 4.12** (including Jordan–Chevalley parts $A_s, A_n, B_s$, minimal polynomials over $\mathbb{R}$ and $\mathbb{C}$, and Drazin inverse formulas), together with explicit counterexamples and verified corrected statements for the minor discrepancies noted below.

## Formalization Notes

During formalization of `arXiv:2007.10199v5`, four minor statement adjustments or printed discrepancies were identified and verified in Lean:

1. **Nilpotent boundary case in Proposition 3.1(4) (`main.tex:229`)**:
   - **Original statement**: $\mathcal{A}_i = 0$ if and only if $i > m$, where $m = \max\{t_1 - 1, \dots, t_p - 1\}$.
   - **Mathematical note**: When $A$ is nilpotent ($p = 0$), the nonzero spectrum is empty so $m = \max\emptyset$ is vacuous, while $\mathcal{A}_0 = 0$ (even at $i = 0$). In the formalization, `maxNonzeroMultPred A` defaults to `0` on the empty `Finset`, so `i > 0` fails to capture `i = 0` when `A` is nilpotent.
   - **Formalization**: `Papers.arxiv_2007_10199.matrixPCfCoeff_eq_zero_iff` states the equivalence $\mathcal{A}_i = 0 \iff m < i$ under the explicit hypothesis `¬ IsNilpotent A`, accompanied by the unconditional characterization `Papers.arxiv_2007_10199.matrixPCfCoeff_eq_zero_iff_forall` ($\mathcal{A}_i = 0 \iff \forall \mu \in \mathrm{spec}^*(A),\, t_\mu \le i$) and `Papers.arxiv_2007_10199.isNilpotent_iff_forall_matrixPCfCoeff_eq_zero` (Proposition 3.1(3)).

2. **Inverse Stirling coordinate factor in Remark 4.9 (`main.tex:504`)**:
   - **Original statement**: The change of coordinates from $(\mathcal{S}^*, \mathcal{H})$ to $(\mathcal{S}^*, \mathcal{T})$ is written as $\mathcal{A}_i = \sum_{j=0}^m j!\, S(j, i)\, \mathcal{A}'_j$, alongside the forward formula $\mathcal{A}'_i = \sum_{j=0}^m \frac{s(j, i)}{j!}\, \mathcal{A}_j$ (`main.tex:506`).
   - **Mathematical note**: Substituting $\Gamma^j = \sum_{i=0}^j i!\, S(j, i)\, \Lambda_i$ (Theorem 4.5) into $\sum_{j=0}^m \mathcal{A}'_j \Gamma^j = \sum_{i=0}^m \mathcal{A}_i \Lambda_i$ yields the coefficient $i!\, S(j, i)$ rather than $j!\, S(j, i)$. For the $3 \times 3$ unipotent Jordan block $A = J_3(1)$ ($m = 2$) at $i = 1, k = 0$, the printed expression evaluates at entry $(0, 2)$ to $\frac{1}{2}$ whereas $\mathcal{A}_1(0)_{0, 2} = 0$.
   - **Formal verification & repair**: The forward formula is proved in `Papers.arxiv_2007_10199.matrixGammaPCfCoeff_eq_sum_range_stirlingFirst`, the corrected inverse formula with $i!\, S(j, i)$ is proved in `Papers.arxiv_2007_10199.matrixPCfCoeff_eq_sum_factorial_stirlingSecond_gammaPCfCoeff`, and the $J_3(1)$ counterexample to the printed factor $j!\, S(j, i)$ is proved in `Papers.arxiv_2007_10199.remark49_printed_inverse_ne_matrixPCfCoeff`.

3. **Sign slip in $(E_d^k)_{32}$ in Example 4.12 (`main.tex:616`)**:
   - **Original statement**: For $x \in \mathbb{C}$ and $k \ge 1$, the $(3, 2)$ entry $a_{32}(k)$ of $E_d^k$ is printed as
     $$a_{32}(k) = -2^{-k+2}\!\left(\cos\!\left(\frac{k\pi}{6}\right) - \frac{5}{4}\sin\!\left(\frac{k\pi}{6}\right)\right) + 4\delta_{-k}(x).$$
   - **Mathematical note**: Substituting $-k$ for $k$ in $e_{32}(k) = -2^{k+2}(\cos(k\pi/6) - \frac{5}{4}\sin(k\pi/6)) + 4\delta_k(x)$ (`main.tex:591`) flips the sign of $\sin(k\pi/6)$ from $-$ to $+$. Evaluating the printed formula at $k = 1$ gives $-\sqrt{3} + \frac{5}{4} + 4\delta_{-1}(x)$, whereas $(E_d)_{32} = \frac{-4\sqrt{3} - 5}{4} + 4\delta_{-1}(x)$ (`main.tex:601`), a difference of $\frac{5}{2} \ne 0$ for every $x \in \mathbb{C}$.
   - **Formal verification & repair**: Proved distinct at $k = 1$ for every $x \in \mathbb{C}$ in `Papers.arxiv_2007_10199.exampleE_printed_a32_ne_drazinInverse`, and proved with the corrected sign $+ \frac{5}{4}\sin(k\pi/6)$ for all $k \ge 1$ and $x \in \mathbb{C}$ in `Papers.arxiv_2007_10199.exampleE_drazinInverse_pow_eq_corrected`.

4. **Minimal polynomial formula in Example 4.12 (`main.tex:619-622`)**:
   - **Original statement**: The minimal polynomial of $E$ is printed as
     $$(X - x)(X - 2e^{\frac{\pi\mathrm{i}}{6}})^2 (X - e^{\frac{-\pi\mathrm{i}}{6}})^2 = (X - x)(X^2 - 2\sqrt{3}\,X + 4).$$
   - **Mathematical note**: The left-hand side has degree $5$ (with squared factors and a missing factor of $2$ in the third root) and does not equal the degree-$3$ right-hand side for any $x \in \mathbb{C}$. Moreover, while the degree-$3$ right-hand side is the minimal polynomial of $E$ for every $x \notin \{\sqrt{3} + \mathrm{i}, \sqrt{3} - \mathrm{i}\}$, when $x \in \{\sqrt{3} + \mathrm{i}, \sqrt{3} - \mathrm{i}\}$ the matrix $E$ remains diagonalizable with only two distinct eigenvalues, so its minimal polynomial drops to the quadratic $X^2 - 2\sqrt{3}\,X + 4$.
   - **Formal verification**: The degree-$5$ vs. degree-$3$ inequality is proved in `Papers.arxiv_2007_10199.exampleE_printed_minpoly_lhs_ne_rhs`, the generic cubic minimal polynomial is proved in `Papers.arxiv_2007_10199.exampleE_minpoly_of_ne`, and the special-root quadratic reduction is proved in `Papers.arxiv_2007_10199.exampleE_minpoly_of_eq_root` and `Papers.arxiv_2007_10199.exampleE_printed_minpoly_rhs_ne_of_rootPos`.

## Modules

- [`Defs.lean`](Papers/arxiv_2007_10199/Defs.lean) — Core sequence spaces, binomial sequences, spectral projections, and $\mathcal{P}$-canonical form definitions.
- [`RecurrenceCanonicalForm.lean`](Papers/arxiv_2007_10199/RecurrenceCanonicalForm.lean) — Sections 1 and 2 canonical forms for linear recurrence sequences (Proposition 2.1, Remark 2.2, Definition 2.3, Lemma 2.4, Remark 2.5).
- [`MatrixSpectral.lean`](Papers/arxiv_2007_10199/MatrixSpectral.lean) — Matrix sequence algebra isomorphism, uniqueness, and spectral projection API.
- [`MatrixPCanonicalForm.lean`](Papers/arxiv_2007_10199/MatrixPCanonicalForm.lean) — Section 3 matrix $\mathcal{P}$-canonical form properties and corollaries (Proposition 3.1, Remarks 3.2–3.4, Corollaries 3.5–3.8).
- [`DrazinPCanonicalForm.lean`](Papers/arxiv_2007_10199/DrazinPCanonicalForm.lean) — Section 4 Part 1 Drazin inverse $\mathcal{P}$-canonical form theorems and polynomial basis invariance (Theorems 4.1, 4.4, 4.5; Remarks 4.2–4.3).
- [`RealPCanonicalForm.lean`](Papers/arxiv_2007_10199/RealPCanonicalForm.lean) — Section 4 Part 2 real trigonometric $\mathcal{P}$-canonical forms, Stirling numbers of the first kind, Theorem 4.6, Proposition 4.7, and Remarks 4.8–4.9.
- [`RealRecurrence.lean`](Papers/arxiv_2007_10199/RealRecurrence.lean) — Real linear recurrence space characterizations, basis theorem, and existence/uniqueness for Theorem 4.6 and Proposition 4.7.
- [`Examples.lean`](Papers/arxiv_2007_10199/Examples.lean) — Worked Examples 3.9, 4.10, 4.11, and 4.12 together with counterexamples and repairs for the discrepancies noted in `## Formalization Notes`.
