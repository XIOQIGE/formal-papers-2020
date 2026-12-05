# A Proof of Anđelić–Fonseca Conjectures on the Determinant of Some Toeplitz Matrices and Their Generalization (`arXiv:2004.01186v1`)

## Source & Attribution

- **Title**: *A proof of Anđelić–Fonseca conjectures on the determinant of some Toeplitz matrices and their generalization*
- **Author(s)**: Bakytzhan Kurmanbek, Yerlan Amanbek, Yogi Erlangga
- **Copyright**: Copyright © 2020 Bakytzhan Kurmanbek, Yerlan Amanbek, Yogi Erlangga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.01186 (`arXiv:2004.01186v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes every definition, lemma, and theorem of Kurmanbek, Amanbek, and Erlangga (`arXiv:2004.01186v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or conditional conjectures.

The paper studies the $n \times n$ nonsymmetric Toeplitz matrix $B_n(a, b)$ whose entries equal $1$ on the four consecutive diagonals $-1 \le i - j \le 2$, $a$ on the upper-right offset $i - j = 2 - n$, $b$ on the upper-right corner offset $i - j = 1 - n$, and $0$ elsewhere:

$$
\det B_n(a, b) = \begin{cases}
(a - 1)^2, & \text{if } n \equiv 0 \pmod{4}, \\
a^2 + b + 1, & \text{if } n \equiv 1 \pmod{4}, \\
a^2 + 2a - b, & \text{if } n \equiv 2 \pmod{4}, \\
a^2, & \text{if } n \equiv 3 \pmod{4}.
\end{cases}
$$

Specializing $(a, b) = (0, 1)$ and $(a, b) = (1, 0)$ yields the two 4-periodic determinant formulas conjectured by Anđelić and Fonseca (2020). Because the determinant identities are purely polynomial in the matrix entries, all main results are proved over an arbitrary commutative ring `R`, accompanied by explicit specializations to `ℝ`, residue-class corollaries, concrete Section 4 numerical evaluations (including $n = 5, 6, 7, 8$ and $n = 10000$), and small-dimension witnesses establishing the sharpness of the non-overlapping corner-band dimension thresholds ($n \ge 3$ for $A_n$, $G_n$, and $P_n$; $n \ge 4$ for $M_n$, $K_n$, and $B_n(a, b)$; and $n \ge 5$ for $L_n$ and $T_n$, covering the paper's $n \ge 5$ regime).

## Module Structure

All declarations reside in `namespace Papers.arxiv_2004_01186`:

| Paper Section & Statements | Module | Main Lean Declarations |
|:--- |:--- |:--- |
| Section 1, Equation (1) | `Papers/arxiv_2004_01186/Defs.lean` | `symbolB`, `matB`, `symbolC`, `matC`, `symbolA`, `matA`, `symbolM`, `matM`, `symbolP`, `matP`, `isToeplitz_matB`, `matC_eq_matB`, `matA_eq_matB`, `matM_eq_matB`, `matP_eq_matB` |
| Section 2.1, Lemma 3 | `Papers/arxiv_2004_01186/Defs.lean` | `det_matC_add_three`, `det_matC_add_four`, `det_matC_sub_four`, `det_matC_eq_sub_four`, `det_matC` |
| Section 2.1, Theorem 1 | `Papers/arxiv_2004_01186/Conjectures.lean` | `det_matA_eq_det_matC_add`, `det_matA`, `det_matA_of_five_le`, `det_matA_real`, `det_matA_one_real`, `det_matA_two_real` |
| Section 2.2, Lemma 4, Lemma 5, Theorem 2 | `Papers/arxiv_2004_01186/Conjectures.lean` | `det_matK`, `det_matK_three_sharpness`, `det_matL`, `det_matL_four_sharpness`, `det_matM_eq_sub_add`, `det_matM_eq_det_matC_comb`, `det_matM`, `det_matM_of_five_le`, `det_matM_real`, `det_matM_one_real`, `det_matM_two_real`, `det_matM_three_real` |
| Section 3, Lemma 7, Lemma 8, Lemma 9, Theorem 6; Section 4 | `Papers/arxiv_2004_01186/Generalization.lean` | `det_matG`, `det_matG_two_sharpness`, `det_matT_of_five_le`, `det_matT`, `det_matP`, `det_matP_two_sharpness`, `det_matB_eq_last_col_expansion`, `det_matB_eq_det_matC_comb`, `det_matB_of_four_le`, `det_matB`, `det_matB_real`, `det_matB_zero_one`, `det_matB_one_zero`, `det_matB_three_sharpness`, `det_matB_real_ten_thousand_zero_one`, `det_matB_real_ten_thousand_one_zero` |

## Formalization Notes

The manuscript treats $n$ as large enough for the matrix displays (e.g., $n \ge 5$ in Theorem 6 and Section 4) so that the upper-right corner entries do not collide with the four-diagonal band $-1 \le i - j \le 2$ and all shifted indices $C_{n-k}$ are well defined. In the Lean formalization, we adopt the standard empty-determinant convention $C_0 = \det(\mathrm{matC}\;R\;0) = 1$ and include explicit, sharp dimension lower bounds on the six statements where the paper omits an explicit threshold:

- **Theorem 1** (`det_matA`, `det_matA_real`): requires `3 ≤ n` (with `5 ≤ n` specialization `det_matA_of_five_le`). For $n \in \{1, 2\}$, the corner offset $1 - n$ overlaps the diagonal band $-1 \le i - j \le 2$, giving $\det A_1 = 1 \ne 2$ and $\det A_2 = 0 \ne -1$ (`det_matA_one_real`, `det_matA_two_real`).
- **Theorem 2** (`det_matM`, `det_matM_real`): requires `4 ≤ n` (with `5 ≤ n` specialization `det_matM_of_five_le`). For $n \in \{1, 2, 3\}$, the superdiagonal offset $2 - n$ overlaps the diagonal band $-1 \le i - j \le 2$, giving $\det M_1 = 1 \ne 2$, $\det M_2 = 0 \ne 3$, and $\det M_3 = 0 \ne 1$ (`det_matM_one_real`, `det_matM_two_real`, `det_matM_three_real`).
- **Theorem 2 proof display typo** (`arXiv_proof_conjectures_det_toeplitz.tex:692`): in the intermediate expansion $M_n = A_{n-1} - K_{n-1} + L_{n-1}$, substituting Lemma 4 into $-K_{n-1}$ prints $(1 + (-1)^n)$ instead of $(1 + (-1)^{n-1})$; the next line (line 694) gives the correct reduced identity $M_n = C_n(1 + 2(-1)^{n-1}) - 2(-1)^{n-1} C_{n-1} + 1$, which is formalized directly for all `4 ≤ n` in `det_matM_eq_det_matC_comb`.
- **Lemma 4** (`det_matK`): requires `4 ≤ n` so that $C_{n-4}$ is defined (with $C_0 = 1$). At $n = 3$, rows $1$ and $2$ (0-indexed) of $K_3$ coincide, so $\det K_3 = 0$, whereas under truncated subtraction `Nat.sub` the right-hand side evaluates to $1 \ne 0$ (`det_matK_three_sharpness`).
- **Lemma 5** (`det_matL`): requires `5 ≤ n` so that $C_{n-5}$ is defined (with $C_0 = 1$). At $n = 4$, $\det L_4 = 0$, whereas under `Nat.sub` truncation the right-hand side evaluates to $1 \ne 0$ (`det_matL_four_sharpness`).
- **Lemma 7** (`det_matG`): requires `3 ≤ n`. At $n = 2$, the parameter $a$ is masked by the $j \le 1$ band, so $\det G_2(a) = 0$, whereas $C_1 - C_0 + a(-1)^3 = -a \ne 0$ for $a \ne 0$ (`det_matG_two_sharpness`).
- **Lemma 9** (`det_matP`): requires `3 ≤ n` so that $C_{n-3}$ is defined (with $C_0 = 1$). At $n = 2$, the corner parameter $a$ lies inside the $-1 \le i - j \le 2$ band, so $\det P_2(a) = 0$, whereas under `Nat.sub` truncation the right-hand side evaluates to $1 - a \ne 0$ for $a \ne 1$ (`det_matP_two_sharpness`).

In addition, Theorem 6 (stated in the paper for $n \ge 5$) and Lemma 8 (stated for $n \ge 6$) are formalized both verbatim (`det_matB`, `det_matB_real`, `det_matT`) and in their sharp extensions down to `4 ≤ n` (`det_matB_of_four_le`, with sharpness witnesses `det_matB_one_sharpness`, `det_matB_two_sharpness`, `det_matB_three_sharpness`) and `5 ≤ n` (`det_matT_of_five_le`), and all main determinant identities are proved over an arbitrary commutative ring `R` alongside their `ℝ` specializations.
