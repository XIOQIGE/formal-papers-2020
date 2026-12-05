# Inequalities for Generalized Matrix Function and Inner Product (`arXiv:2003.05230v2`)

Lean 4 formalization of **Inequalities for generalized matrix function and inner product** by
Yang Huang, Yongtao Li, Lihua Feng, and Weijun Liu (`arXiv:2003.05230v2`, *Journal of Mathematical
Inequalities*, 16(1), 143–156, 2022, DOI `10.7153/jmi-2022-16-11`).

## Formalization Notes

Clarifications and verified statement discrepancies identified while formalizing **Inequalities
for generalized matrix function and inner product** (`arXiv:2003.05230v2`, `main.tex`).

### 1. Copy-paste typographical slip in Corollary 2.5 (Section 2, `main.tex:446-457`)

- **Printed statement**: In the second inequality of Corollary 2.5 (`main.tex:454`), the third
  term on the left-hand side is printed as $\mathrm{det}_2 B$:
  $$\mathrm{per}_2(A+B+C) + \mathrm{per}_2 A + \mathrm{det}_2 B + \mathrm{per}_2 C
  \ge \mathrm{per}_2(A+B) + \mathrm{per}_2(A+C) + \mathrm{per}_2(B+C).$$
- **Mathematical clarification**: This is a copy-paste typographical slip from Corollary 2.4
  (`main.tex:408`). The proof of Corollary 2.5 (`main.tex:459-463`) explicitly sets $G = S_n$ and
  $\chi \equiv 1$ in Theorem 2.3, which produces $\mathrm{per}_2 B$ rather than $\mathrm{det}_2 B$.
  The literal printed inequality with $\mathrm{det}_2 B$ fails, for example, for $m = 1$, $n = 2$,
  $A = C = 0$, and $B = J_2$ (the $2 \times 2$ all-ones matrix), where $\mathrm{per}_2 B = 2$ and
  $\mathrm{det}_2 B = 0$, reducing the literal inequality to $2 + 0 + 0 + 0 \ge 2 + 0 + 2$.
- **Formalized repair** (`Papers/arxiv_2003_05230/PartialMatrixFunctions.lean`):
  `Papers.arxiv_2003_05230.firstPartialFun_three_ineq_permanent` and
  `Papers.arxiv_2003_05230.secondPartialFun_three_ineq_permanent` prove the intended permanent
  inequalities for both $\mathrm{per}_1$ and $\mathrm{per}_2$.

### 2. Omitted sign condition in Proposition 3.3 (Section 3, `main.tex:606-647`)

- **Printed statement**: For vectors $u, v, w$ in a real Euclidean space with $u + w = v$,
  Proposition 3.3 states that
  $$M(u, v, w) = \begin{bmatrix} \langle u, u \rangle & \langle u, v \rangle & -\langle u, w \rangle \\ \langle v, u \rangle & \langle v, v \rangle & \langle v, w \rangle \\ -\langle w, u \rangle & \langle w, v \rangle & \langle w, w \rangle \end{bmatrix}$$
  is positive semidefinite.
- **Mathematical clarification**: In the proof (`main.tex:628-629`), $\cos(\alpha + \beta) =
  \cos(\pi - \gamma)$ is written as $\cos \gamma$ rather than $-\cos \gamma$, which masks the
  determinant $\det R = 4 \cos \alpha \cos \beta \cos \gamma$ of the correlation matrix $R$.
  Expanding the quadratic form and determinant directly under $u + w = v$ gives
  $$x^T M(u, v, w) x = \langle u, v \rangle (x_0 + x_1)^2 + \langle w, v \rangle (x_1 + x_2)^2
  - \langle u, w \rangle (x_0 + x_2)^2$$
  and
  $$\det M(u, u + w, w) = -4 \langle u, w \rangle \langle u, v \rangle \langle w, v \rangle
  = -4 \langle u, w \rangle \bigl(\|u\|^2 + \langle u, w \rangle\bigr)
  \bigl(\|w\|^2 + \langle u, w \rangle\bigr).$$
  Hence $M(u, v, w)$ is positive semidefinite if and only if all three inner-product inequalities
  hold simultaneously:
  $$\langle u, w \rangle \le 0, \qquad 0 \le \langle u, v \rangle, \qquad 0 \le \langle w, v \rangle$$
  (geometrically, for nonzero $u, v, w$, all three interior angles of the triangle formed by
  $u, w, -v$ are acute or right). No downstream result in `arXiv:2003.05230v2` depends on
  Proposition 3.3.
- **Formalized counterexample & characterization** (`Papers/arxiv_2003_05230/DragomirInequality.lean`):
  - Counterexample: `Papers.arxiv_2003_05230.prop43_counterexample_fin_two` takes $u = (1, 0)$,
    $w = (1, 1)$, and $v = u + w = (2, 1)$ in `EuclideanSpace ℝ (Fin 2)`, proving $u + w = v$,
    linear independence of $u, w$, $\det M(u, v, w) = -24$, and that $M(u, v, w)$ is not positive
    semidefinite.
  - Exact characterization: `Papers.arxiv_2003_05230.det_signedTriangleGram_of_add_eq`,
    `Papers.arxiv_2003_05230.posSemidef_signedTriangleGram_iff` (for `InnerProductSpace ℝ V`), and
    `Papers.arxiv_2003_05230.posSemidef_signedTriangleGramFin_iff` (for `Fin n → ℝ`) prove that
    under $u + w = v$, $M(u, v, w)$ is positive semidefinite if and only if
    $\langle u, w \rangle \le 0 \wedge 0 \le \langle u, v \rangle \wedge 0 \le \langle w, v \rangle$.

## Source & Attribution

- **Title**: Inequalities for generalized matrix function and inner product
- **Authors / Creators**: Yang Huang, Yongtao Li, Lihua Feng, Weijun Liu
- **Preprint & Publication**: [arXiv:2003.05230](https://arxiv.org/abs/2003.05230) (`arXiv:2003.05230v2`),
  *Journal of Mathematical Inequalities*, 16(1), 143–156, 2022, DOI `10.7153/jmi-2022-16-11`
- **Copyright**: Copyright © 2020 the author(s)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (Legal Code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5
  of the CC BY 4.0 Legal Code (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4
  formalization and accompanying documentation adapted from the original preprint by translating
  its definitions, theorems, propositions, lemmas, corollaries, and proofs into machine-checked
  Lean 4 code.
- **No Endorsement**: This adapted formalization is an independent work and does not imply
  endorsement by the original authors or the *Journal of Mathematical Inequalities*.

## Module Map

All declarations live in `namespace Papers.arxiv_2003_05230`:

| Module | Paper Section | Contents |
| --- | --- | --- |
| [`TensorPowers.lean`](Papers/arxiv_2003_05230/TensorPowers.lean) | Section 1 & supporting | Kronecker tensor powers $\otimes^r A$, generalized matrix functions $\mathrm{d}_\chi^G(A)$, symmetrizers (Eqs. (5)–(6)), and the Merris–Schur identity, together with additional supporting exterior/symmetric powers $\wedge^r A, \vee^r A$ and symmetric eigenvalue functionals $p_r, e_r, s_r$. |
| [`Proposition21.lean`](Papers/arxiv_2003_05230/Proposition21.lean) | Section 2 & supporting | Partial traces $\mathrm{tr}_1 A, \mathrm{tr}_2 A$ (Section 2), together with additional supporting lemmas on tensor, exterior, and symmetric powers (multiplicativity, traces, determinants including Sylvester–Franke $\det(\wedge^r A) = (\det A)^{\binom{n-1}{r-1}}$, positivity, and superadditivity). |
| [`PartialMatrixFunctions.lean`](Papers/arxiv_2003_05230/PartialMatrixFunctions.lean) | Section 2 | Block extraction, commutation-permuted block transpose $\widetilde{A}$, partial matrix functions $(\mathrm{d}_\chi^G)_1, (\mathrm{d}_\chi^G)_2$, positivity of partial matrix functions, Lemma 2.1 (Eq. (9)), Lemma 2.2 (principal submatrix embedding), Theorem 2.3 (Eqs. (10)–(11)), Corollary 2.4 ($\det_1, \det_2$), Corollary 2.5 ($\mathrm{per}_1, \mathrm{per}_2$, repaired from printed $\mathrm{det}_2 B$), plus supporting inequalities for $\mathrm{tr}, p_r, e_r, s_r$. |
| [`BlockCorollaries.lean`](Papers/arxiv_2003_05230/BlockCorollaries.lean) | Sections 1 & 2 | Lin–Sra block determinantal superadditivity (Eq. (7)), Section 2 Remark specializations (two-term block $\det_2$, scalar $m = 1$ determinantal inequalities), Section 1 scalar specializations (Eqs. (1)–(4): Minkowski–Loewner, Merris, Paksoy–Turkmen–Zhang, Chang–Paksoy–Zhang), supporting two-term block inequalities for $\mathrm{tr}, \det, \mathrm{per}, \mathrm{d}_\chi^G, p_r, e_r, s_r$, and a strictness witness in $\mathbb{M}_2(\mathbb{M}_2)$. |
| [`DragomirInequality.lean`](Papers/arxiv_2003_05230/DragomirInequality.lean) | Section 3 | Positivity of $3 \times 3$ trace, determinant, and real-part Gram matrices (Eqs. (12)–(13)), Lemma 3.1 (Eq. (14)) and Section 3 Remark counterexamples ($B$ and $C$), Corollary 3.2 (modulus Gram matrix), Proposition 3.3 (exact characterization and counterexample), Theorem 3.4 (Dragomir's inequality, Eqs. (15)–(16)), and Section 3 Remark (Zhang's Eq. (17) and stronger Dragomir form). |
| [`TriangleInequalities.lean`](Papers/arxiv_2003_05230/TriangleInequalities.lean) | Section 4 | Angles $\Phi$ and $\Psi$, phase minimization (Eq. (18)), Theorem 4.1 (Krein's and Lin's angle triangle inequalities, Eqs. (19)–(20)), Proposition 4.2 (two-sided difference and cyclic sum bounds), Corollary 4.3 (Wang–Zhang inner-product triangle inequalities for $|\cdot|$ and $\mathrm{Re}(\cdot)$ under the standing nonzero-vector convention of Section 4), and a strict complex witness. |

## Verification & Scope

- Every theorem and lemma in `Papers.arxiv_2003_05230` is proved with zero `sorry`s under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- All 12 numbered items of `arXiv:2003.05230v2` are covered: 11 valid results are proved (with the
  typographical slip in Corollary 2.5 repaired and the standing nonzero-vector convention of
  Section 4 stated explicitly in Corollary 4.3), and Proposition 3.3 is refuted with a concrete
  counterexample and exact necessary-and-sufficient characterization in `## Formalization Notes`.
