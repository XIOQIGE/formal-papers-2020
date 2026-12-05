# Weighted CBMO Estimates for Commutators of the Matrix Hausdorff Operator on the Heisenberg Group

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, lemmas, propositions, and main theorems of Amna Ajaib and Amjad Hussain (`arXiv:2002.06785v1`).

## Formalization Notes

### 1. Local Exponent Typo in Definition 2.5 (`main.tex:200`)

- **Source location**: `main.tex:196`–`202` (Section 2, Definition 2.5).
- **Note**: Definition 2.5 defines the homogeneous weighted Herz space $\dot{K}^{\alpha, p}_q(\mathbb{H}^n; w)$ on measurable functions $f \in L^q_{\mathrm{loc}}(\mathbb{H}^n \setminus \{1\}; w)$ (`main.tex:198`), but the displayed quasi-norm in `main.tex:200` prints $\|f\|_{L^p(E_k; w)}^p$ inside the dyadic sum instead of $\|f\|_{L^q(E_k; w)}^p$. As confirmed by the $L^q_{\mathrm{loc}}(\mathbb{H}^n \setminus \{1\}; w)$ domain in `main.tex:198`, the coincidence $\dot{K}^{\alpha, p}_p(\mathbb{H}^n; 1) = L^p(\mathbb{H}^n; |\cdot|_h^{\alpha p})$ noted immediately afterward (`main.tex:202`), and every dyadic Herz expansion in Section 3 (`main.tex:305`, `main.tex:482`, `main.tex:638`), the inner Lebesgue exponent on each annulus $E_k$ is $q$. Accordingly, `weightedHerzENNReal`, `MemWeightedHerz`, and `weightedHerzSpace` formalize $\|f\|_{\dot{K}^{\alpha, p}_q(\mathbb{H}^n; w)} = \left(\sum_{k \in \mathbb{Z}} w(B_k)^{\alpha p / Q} \|f\|_{L^q(E_k; w)}^p\right)^{1/p}$.

### 2. Extended-Real Encoding of $s > q_2 r_w / (r_w - 1)$ in Theorem 3.1 (`main.tex:253`)

- **Source location**: `main.tex:251`–`278` (Section 3, Theorem 3.1).
- **Note**: For an $A_1(\mathbb{H}^n)$ weight $w$, the critical reverse-Hölder index $r_w = \sup\{\sigma > 1 : w \in RH_\sigma\}$ (`criticalReverseHolderIndex w : ℝ≥0∞`) takes values in $(1, \infty]$, including $r_w = \infty$ for $RH_\infty$ weights such as the unweighted case $w = 1$ (`criticalReverseHolderIndex_one`). Over all $r_w \in (1, \infty]$ and $1 \le q_2 < \infty$, the condition $s > q_2 r_w / (r_w - 1)$ (interpreting $r_w / (r_w - 1) = 1$ when $r_w = \infty$) is equivalent to $q_2 < s$ together with $\mathrm{ofReal}(s / (s - q_2)) < r_w$, avoiding indeterminate $\infty - 1$ or $\infty > \infty$ arithmetic in `ℝ≥0∞`. This domain-faithful encoding is used in `exists_reverseHolder_exponent`, `theorem_1_1_part_one`, `theorem_1_1_part_two`, and `theorem_1_1`.

### 3. Standing Local Integrability of Commutator Symbols and Power Weights $\beta > -n$ (`main.tex:142`, `main.tex:204`–`213`, `main.tex:280`–`299`)

- **Source location**: `main.tex:142` (Section 1), `main.tex:204`–`213` (Section 2, Definition 2.6), and `main.tex:280`–`299` (Section 3, Theorem 3.2).
- **Note**: Section 1 (`main.tex:142`) introduces commutator symbols under the standing hypothesis $b \in L^1_{\mathrm{loc}}(\mathbb{H}^n)$, ensuring that unweighted Haar ball averages $b_B = \frac{1}{|B|} \int_B b(x)\,dx$ in Definition 2.6 exist for all weights. In Theorem 3.2 (`main.tex:280`–`299`), `cbmo_powerWeight_dyadic_step_le` proves the dyadic ball-average oscillation bound directly for every $\beta > -Q$ (and hence every $\beta > -n$) via the zero-mean annulus identity on $B(1, 2 R_2) \setminus B(1, R)$, without requiring $v(x) = |x|_h^\beta$ to lie in $A_q(\mathbb{H}^n)$. Both `theorem_1_1` and `theorem_1_2` take `(∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball 1 R) volume)` explicitly.

### 4. Finiteness Guard for Matrix Korányi Norms (`main.tex:218`–`221`, `main.tex:238`–`244`, `main.tex:251`–`299`)

- **Source location**: `main.tex:218`–`221` (Section 2, Lemma 2.7), `main.tex:238`–`244` (Section 2, Proposition 2.8), and `main.tex:251`–`299` (Section 3, Theorems 3.1–3.2).
- **Note**: Because the Korányi norm scales with degree $1$ on horizontal coordinates and degree $1/2$ on the vertical coordinate $\tau$, an invertible matrix $M$ that mixes horizontal and vertical coordinates (for example, swapping $x_1$ and $\tau$ on $\mathbb{H}^1$) has an unbounded Korányi ratio $\sup_{x \neq 1} |M x|_h / |x|_h = \infty$. In Mathlib, `Real.sSup` defaults to `0` on sets that are not bounded above, so Lemma 2.7, Proposition 2.8, and Theorems 3.1–3.2 state finiteness of $\|M\|$ (and $\|M^{-1}\|$ where used) explicitly via `HasFiniteMatrixKoranyiNorm`.

### 5. Implicit Multiplicative Constant and Omitted Function Argument in Theorems 3.1 and 3.2 (`main.tex:256`, `main.tex:268`, `main.tex:285`)

- **Source location**: `main.tex:251`–`278` (Section 3, Theorem 3.1) and `main.tex:280`–`299` (Section 3, Theorem 3.2).
- **Note**: The displayed norm inequalities in Theorem 3.1(i) (`main.tex:256`) and Theorem 3.1(ii) (`main.tex:268`) write $\le K_1$ and $\le K_2$ without an explicit multiplicative constant, whereas the proof in Section 3 concludes with $\preceq$ (`main.tex:532`) and Theorem 3.2 writes $\preceq K_3$ (`main.tex:285`). In addition, the left-hand sides of Theorem 3.1(ii) (`main.tex:268`) and Theorem 3.2 (`main.tex:285`) print $\|T^b_{\Phi, A}\|$ with the argument $f$ omitted. Accordingly, `theorem_1_1_part_one`, `theorem_1_1_part_two`, `theorem_1_1`, and `theorem_1_2` formalize the constant-adjusted estimates (`∃ C > 0, ...`) applied to $T^b_{\Phi, A} f$.

### 6. Finite Lebesgue and Herz Exponents in Theorem 3.1 (`main.tex:252`)

- **Source location**: `main.tex:251`–`254` (Section 3, Theorem 3.1), `main.tex:196`–`202` (Section 2, Definition 2.5), and `main.tex:204`–`213` (Section 2, Definition 2.6).
- **Note**: Theorem 3.1 (`main.tex:252`) writes $1 \le p, q, q_1, q_2 \le \infty$, whereas Definition 2.5 (`main.tex:197`) defines $\dot{K}^{\alpha, p}_q(\mathbb{H}^n; w)$ for $0 < p, q < \infty$, Definition 2.6 (`main.tex:205`) defines $C\dot{M}O^q(\mathbb{H}^n; w)$ for $1 < q < \infty$, and the proof in Section 3 applies finite-exponent Hölder and weighted $L^q$ estimates. Accordingly, `theorem_1_1_part_one`, `theorem_1_1_part_two`, and `theorem_1_1` formalize the finite exponent range $1 \le p, q_1, q_2 < \infty$ and $1 < q < \infty$ with $1/s = 1/q_1 + 1/q$.

### 7. Multiplicative Doubling Constant in Proposition 2.3 (`main.tex:181`–`182`)

- **Source location**: `main.tex:178`–`183` (Section 2, Proposition 2.3).
- **Note**: The first sentence of Proposition 2.3 gives the two-sided ball-subset comparison $C_1 (|E|/|B|)^p \le w(E)/w(B) \le C_2 (|E|/|B|)^{(r-1)/r}$ for $w \in A_p \cap RH_r(\mathbb{H}^n)$, formalized in `proposition_P1` ($p > 1$) and `proposition_P1_one` ($p = 1$). The second sentence (`main.tex:181`–`182`) states $w(B(x_0, \lambda R)) \le \lambda^{Qp} w(B(x_0, R))$ for $\lambda > 1$ without a multiplicative constant. Without a constant factor, this inequality fails—for example, on $\mathbb{H}^1$ ($Q = 4$), the weight $w = \mathbf{1}_{B(1, 1)} + 2\,\mathbf{1}_{B(1, 1)^c} \in A_1 \cap RH_2$ satisfies $w(B(1, 2)) = 31\,|B(1, 1)| > 16\,|B(1, 1)| = 2^Q w(B(1, 1))$. With the constant $C = C_1^{-1}$, the doubling estimate $w(B(x_0, \lambda R)) \le C \lambda^{Qp} w(B(x_0, R))$ follows directly from the lower bound of `proposition_P1` and `proposition_P1_one`.

## Source & Attribution

- **Title**: *Weighted CBMO estimates for the commutators of matrix Hausdorff operator on Heisenberg group*
- **Author(s)**: Amna Ajaib, Amjad Hussain
- **Copyright**: Copyright © 2020 Amna Ajaib, Amjad Hussain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.06785v1 (`arXiv:2002.06785v1`); arXiv math.CA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

The formalization models the $n$-dimensional Heisenberg group $\mathbb{H}^n$ via `HeisenbergGroupN n` equipped with its left-invariant Haar measure `volume`, homogeneous dimension $Q = 2n + 2$ (`homDim n`), Korányi homogeneous norm $|x|_h$ (`koranyiNorm`), and Muckenhoupt $A_1 / A_p$ and reverse-Hölder weight classes (`MeasureTheory.IsMuckenhouptOne`, `MeasureTheory.IsMuckenhouptWeight`, `MeasureTheory.IsReverseHolder`).

All definitions, intermediate propositions and lemmas, and both main theorems of `arXiv:2002.06785v1` are formalized and proved in `namespace Papers.arxiv_2002_06785`:

1. **Homogeneous Weighted Herz Spaces (Definition 2.5, `main.tex:196`–`202`)**:
   - `MemWeightedLocLp`, `weightedHerzENNReal`, `MemWeightedHerz`, and `weightedHerzSpace` formalize $\dot{K}^{\alpha, p}_q(\mathbb{H}^n; w)$, together with equivalence to finiteness of the Herz quasi-norm (`memWeightedHerz_iff_weightedHerzENNReal_lt_top`) and the coincidence $\dot{K}^{\alpha, p}_p(\mathbb{H}^n; 1) = L^p(\mathbb{H}^n; |\cdot|_h^{\alpha p})$ (`weightedHerzENNReal_one_self_equiv`, `memWeightedHerz_one_self_iff`).
2. **General $A_1(\mathbb{H}^n)$ Weighted Herz Boundedness (Theorem 3.1, `main.tex:251`–`278`)**:
   - `theorem_1_1_part_one` (Case (i), $1 / q_1 + \alpha_1 / Q \ge 0$) and `theorem_1_1_part_two` (Case (ii), $\alpha_1 / Q + 1 / q_1 < 0$), combined in `theorem_1_1`, for $1 \le p, q_1, q_2 < \infty$, $1 < q < \infty$, $\alpha_1 < 0$, $w \in A_1(\mathbb{H}^n)$, and all $1 < r_w \le \infty$.
3. **Power-Weight Herz Boundedness (Theorem 3.2, `main.tex:280`–`299`)**:
   - `theorem_1_2` for $v(x) = |x|_h^\beta$ across the full parameter range $\beta > -n$, $1 \le p < \infty$, $1 < q, q_1, q_2 < \infty$, $1 / q_2 = 1 / q + 1 / q_1$, and $1 / q + \alpha_2 / Q = \alpha_1 / Q$, covering both $\alpha_1 = 0$ and $\alpha_1 \neq 0$.
4. **Joint Intended-Domain Non-Vacuity Witnesses**:
   - `nonvacuity_witness_theorem_1_1`, `nonvacuity_witness_theorem_1_1_unweighted_endpoint` (witnessing $w = 1$ with $r_w = \infty$ and $q_2 = 1$), and `nonvacuity_witness_theorem_1_2` (witnessing $\beta = 5 > Q(q - 1) = 4$) on $\mathbb{H}^1$ ($n = 1$, $Q = 4$) with parabolic dilation matrix $A(y) = \mathrm{diag}(2, 2, 4)$.

## Section-to-Module Mapping

| Source Location (`arXiv:2002.06785v1`) | Mathematical Content | Lean 4 Module & Declarations |
| --- | --- | --- |
| Section 1 (`main.tex:74`–`145`) | Homogeneous dimension $Q = 2n+2$, scalar & matrix Hausdorff operators $T_\Phi, T_{\Phi, A}$, commutator $T^b_{\Phi, A}$ (Eq. (1.5)) | `Defs.lean`: `homDim`, `scalarHausdorffOp`, `matrixHausdorffOp`, `matrixHausdorffCommutator` |
| Section 2, Definition 2.1 (`main.tex:153`–`160`) | Muckenhoupt weight classes $A_p(\mathbb{H}^n)$ and $A_1(\mathbb{H}^n)$ | `Defs.lean`: `MeasureTheory.IsMuckenhouptWeight`, `MeasureTheory.IsMuckenhouptOne` |
| Section 2, Definition 2.2 (`main.tex:164`–`171`) | Reverse-Hölder classes $RH_r(\mathbb{H}^n)$ and critical index $r_w$ | `Defs.lean`: `criticalReverseHolderIndex`; `WeightsAndMinkowski.lean`: `criticalReverseHolderIndex_one`, `exists_reverseHolder_exponent` |
| Section 2, Proposition 2.3 (`main.tex:178`–`183`) | $A_p \cap RH_r$ ball-subset measure comparison | `WeightsAndMinkowski.lean`: `proposition_P1`, `proposition_P1_one` |
| Section 2, Proposition 2.4 (`main.tex:184`–`187`) | $A_p(\mathbb{H}^n)$ ball average vs. weighted $L^p$ comparison | `WeightsAndMinkowski.lean`: `proposition_P2`, `proposition_P2_lintegral`, `proposition_P2_one_lintegral` |
| Section 2, Definition 2.5 (`main.tex:196`–`202`) | Homogeneous weighted Herz spaces $\dot{K}^{\alpha, p}_q(\mathbb{H}^n; w)$, dyadic balls/annuli $B_k, E_k$, and $\dot{K}^{\alpha, p}_p(\mathbb{H}^n; 1) = L^p(\mathbb{H}^n; |\cdot|_h^{\alpha p})$ | `Defs.lean`: `dyadicBall`, `dyadicAnnulus`, `weightedSetMeasure`, `weightedLpENNReal`, `MemWeightedLocLp`, `weightedHerzENNReal`, `MemWeightedHerz`, `weightedHerzSpace`; `MatricesAndBalls.lean`: `memWeightedHerz_iff_weightedHerzENNReal_lt_top`, `weightedHerzENNReal_one_self_equiv`, `memWeightedHerz_one_self_iff` |
| Section 2, Definition 2.6 (`main.tex:204`–`213`) | Weighted central BMO semi-norm $\|b\|_{C\dot{M}O^q(\mathbb{H}^n; w)}$ (Eq. (2.1)) | `Defs.lean`: `ballAverage`, `weightedCBMOENNReal` |
| Section 2, Lemma 2.7 (`main.tex:218`–`221`) & Eq. (2.5) (`main.tex:234`–`236`) | Matrix action $M x$, Korányi matrix norm $\|M\|$ (Eq. (2.3)), $G(M, \beta)$, determinant (Eq. (2.2)) & product bounds | `Defs.lean`: `matrixAct`, `HasFiniteMatrixKoranyiNorm`, `matrixKoranyiNorm`, `matrixBoundG`; `MatricesAndBalls.lean`: `koranyiNorm_matrixAct_le`, `inv_matrixKoranyiNorm_mul_le_koranyiNorm_matrixAct`, `matrixKoranyiNorm_rpow_neg_homDim_le_abs_det_inv`, `matrixBoundG_mul` |
| Section 2, Proposition 2.8 (`main.tex:238`–`244`) & Eq. (2.4) (`main.tex:224`–`226`) | Power-weight matrix pullback $v(M x) \le G(M, \beta) v(x)$ and ball measure $v(B(1, R))$ | `MatricesAndBalls.lean`: `powerWeight_matrixAct_le`, `weightedSetMeasure_powerWeight_ball`, `isMuckenhouptOne_powerWeight`, `isMuckenhouptWeight_powerWeight` |
| Section 3, Theorem 3.1 (`main.tex:251`–`278`), Eqs. (3.1)–(3.14) (`main.tex:308`–`514`) | General $A_1(\mathbb{H}^n)$ boundedness of $T^b_{\Phi, A}$ on $\dot{K}^{\alpha_1, p}_{q_1}(\mathbb{H}^n; w) \to \dot{K}^{\alpha_2, p}_{q_2}(\mathbb{H}^n; w)$ | `InnerBound.lean`: `inner_commutator_bound`; `Theorem1.lean`: `theorem_1_1_part_one`, `theorem_1_1_part_two`, `theorem_1_1` |
| Section 3, Theorem 3.2 (`main.tex:280`–`299`), Eqs. (3.15)–(3.21) (`main.tex:566`–`648`) | Power-weight ($v(x) = |x|_h^\beta$, $\beta > -n$) boundedness of $T^b_{\Phi, A}$ | `WeightsAndMinkowski.lean`: `cbmo_powerWeight_dyadic_step_le`, `cbmo_powerWeight_ballAverage_sub_of_lt_one`, `cbmo_powerWeight_ballAverage_sub_of_ge_one`; `Theorem2Inner.lean`: `inner_commutator_bound_powerWeight`; `Theorem2.lean`: `theorem_1_2` |
| Joint Non-Vacuity Witnesses | Intended-domain witnesses for Theorems 3.1 and 3.2 (including $w = 1, q_2 = 1$ and $\beta > Q(q - 1)$) | `Witnesses.lean`: `nonvacuity_witness_theorem_1_1`, `nonvacuity_witness_theorem_1_1_unweighted_endpoint`, `nonvacuity_witness_theorem_1_2` |
