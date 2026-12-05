# Numerical Radius Inequalities for Products and Sums of Semi-Hilbertian Space Operators (`arXiv:2012.12034v1`)

## Formalization Notes

Source: Pintu Bhunia, Kais Feki, Kallol Paul, *Numerical radius inequalities for products and sums of semi-Hilbertian space operators*, `arXiv:2012.12034v1` (`math.FA`, submitted 2020-12-19).

---

### 1. Theorem 2.9 (`main.tex:459-470`), Corollary 2.10 (`main.tex:493-496`), and Proof Step at `main.tex:481`

#### Summary of Discrepancy

Theorem 2.9 (`main.tex:459-470`) states that for $T, S \in \mathcal{B}_{A^{1/2}}(\mathcal{H})$ with $T$ $A$-positive,
$$\omega_A(TS) \le \|T\|_A \omega_A(S) \quad \text{and} \quad \omega_A(ST) \le \|T\|_A \omega_A(S),$$
and Corollary 2.10 (`main.tex:493-496`) specializes this to $A = I$ on a complex Hilbert space $\mathcal{H}$:
$$\omega(TS) \le \|T\| \omega(S) \quad \text{and} \quad \omega(ST) \le \|T\| \omega(S)$$
for positive $T \in \mathcal{B}(\mathcal{H})$. (Note that the unproved Remark 2.11, part 2 at `main.tex:501-502` also depends on the refuted Corollary 2.10.)

Neither inequality holds in general. The proof at `main.tex:481` asserts that for $A$-positive $T$ and every $\alpha \in [0, 1]$,
$$\|T - \alpha \|T\|_A I\|_A = (1 - \alpha) \|T\|_A.$$
Because the induced positive operator $\widetilde{T}$ on the energy completion $\overline{\mathcal{R}(A^{1/2})}$ has spectrum contained in $[0, \|T\|_A]$ (rather than concentrated at $\|T\|_A$), the spectral mapping theorem instead gives
$$\|T - \alpha \|T\|_A I\|_A = \sup_{\lambda \in \sigma(\widetilde{T})} |\lambda - \alpha \|T\|_A| \le \max\{\alpha, 1 - \alpha\} \|T\|_A \quad (\alpha \in [0, 1]),$$
which equals $(1 - \alpha)\|T\|_A$ in general only for $\alpha \in [0, \tfrac{1}{2}]$ (or when $\sigma(\widetilde{T}) = \{\|T\|_A\}$). At $\alpha = 1$, $\|T - \|T\|_A I\|_A$ can equal $\|T\|_A$ rather than $0$.

#### Formalized Counterexamples (`Papers/arxiv_2012_12034/ErrataCounterexamples.lean`)

1. **Counterexample to Corollary 2.10 (`counterexample_corollary_2_10`)**:
   On $\mathcal{H} = \mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), take
   $$T = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} \ge 0 \quad (\|T\| = 2), \qquad S = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} \quad \left(\omega(S) = \frac{1}{2}\right).$$
   Then $\|T\|\omega(S) = 1$, whereas $TS = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$ and $ST = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ satisfy
   $$\omega(TS) \ge \left\langle u_1, TS u_1 \right\rangle = \frac{6}{5} > 1 = \|T\|\omega(S), \qquad \omega(ST) \ge \left\langle u_2, ST u_2 \right\rangle = \frac{6}{5} > 1 = \|T\|\omega(S)$$
   for the unit vectors $u_1 = \frac{1}{\sqrt{5}}(1, 2)^T$ and $u_2 = \frac{1}{\sqrt{5}}(2, 1)^T$.

2. **Counterexample to Theorem 2.9 (`counterexample_theorem_2_9`)**:
   On $\mathcal{H} = \mathbb{C}^2$, take $A = \mathrm{diag}(2, 1) \ge 0$ ($A \ne 0, I$),
   $$T = \begin{pmatrix} 1/2 & 1/2 \\ 1 & 1 \end{pmatrix} \quad \left(A T = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} \ge 0,\ \|T\|_A \le \frac{3}{2}\right), \qquad S = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} \quad \left(\omega_A(S) \le \frac{\sqrt{2}}{2}\right).$$
   Then $\|T\|_A \omega_A(S) \le \frac{3\sqrt{2}}{4} \approx 1.0607$, whereas using the $A$-unit vectors $u_1 = (\frac{1}{\sqrt{10}}, \frac{2}{\sqrt{5}})^T$ and $u_2 = (\frac{2}{\sqrt{10}}, \frac{1}{\sqrt{5}})^T$ gives
   $$\omega_A(TS) \ge \frac{4 + \sqrt{2}}{5} \approx 1.0828 > \frac{3\sqrt{2}}{4}, \qquad \omega_A(ST) \ge \frac{4 + 2\sqrt{2}}{5} \approx 1.3657 > \frac{3\sqrt{2}}{4}.$$

3. **Counterexample to `main.tex:481` (`counterexample_shift_norm_step`)**:
   On $\mathcal{H} = \mathbb{C}^2$, for $T = \mathrm{diag}(1, 0) \ge 0$ ($\|T\| = 1$) and $\alpha = 1 \in [0, 1]$,
   $$\|T - \alpha \|T\| I\| = \|\mathrm{diag}(0, -1)\| = 1 \ne (1 - \alpha)\|T\| = 0.$$

#### Amended Statements (`Papers/arxiv_2012_12034/ProductInequalities.lean`)

Evaluating the decomposition $TS = (T - \alpha \|T\|_A I)S + \alpha \|T\|_A S$ with the corrected bound $\|T - \alpha \|T\|_A I\|_A \le \max\{\alpha, 1 - \alpha\}\|T\|_A$ at the optimal parameter $\alpha = \frac{1}{2}$ (and using $\|S\|_A \le 2\omega_A(S)$) yields the amended inequalities:

- **`theorem_2_9_repaired`**: For $T, S \in \mathcal{B}_{A^{1/2}}(\mathcal{H})$ with $T$ $A$-positive,
  $$\omega_A(TS) \le \frac{1}{2}\|T\|_A \big(\|S\|_A + \omega_A(S)\big) \le \frac{3}{2}\|T\|_A \omega_A(S)$$
  and
  $$\omega_A(ST) \le \frac{1}{2}\|T\|_A \big(\|S\|_A + \omega_A(S)\big) \le \frac{3}{2}\|T\|_A \omega_A(S).$$
- **`corollary_2_10_repaired`**: For $T, S \in \mathcal{B}(\mathcal{H})$ with $T \ge 0$,
  $$\omega(TS) \le \frac{1}{2}\|T\| \big(\|S\| + \omega(S)\big) \le \frac{3}{2}\|T\| \omega(S)$$
  and
  $$\omega(ST) \le \frac{1}{2}\|T\| \big(\|S\| + \omega(S)\big) \le \frac{3}{2}\|T\| \omega(S),$$
  recovering the classical bound of Abu-Omar and Kittaneh (*J. Operator Theory* 72:2 (2014), 521–527, Cor. 2.6; noted at `main.tex:502`).

## Source & Attribution

- **Title**: *Numerical radius inequalities for products and sums of semi-Hilbertian space operators*
- **Authors**: Pintu Bhunia, Kais Feki, Kallol Paul
- **arXiv Identifier**: `arXiv:2012.12034v1` (`math.FA`, submitted 2020-12-19)
- **URL**: https://arxiv.org/abs/2012.12034
- **Source License**: Creative Commons Zero v1.0 Universal (`CC0 1.0`, https://creativecommons.org/publicdomain/zero/1.0/; legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Attribution & Disclaimer**: Adapted (AI-generated Lean 4 formalization) from Pintu Bhunia, Kais Feki, and Kallol Paul, *Numerical radius inequalities for products and sums of semi-Hilbertian space operators*, `arXiv:2012.12034v1`. The original source is dedicated to the public domain under `CC0 1.0` and is provided without warranties (Section 4(b) of `CC0 1.0`); no endorsement by the original authors is implied.

## Scope & Summary

This formalization covers all definitions, preliminary lemmas, product inequalities (Section 2), and sum inequalities (Section 3) of `arXiv:2012.12034v1` for bounded linear operators on a complex Hilbert space $\mathcal{H}$ equipped with the positive semidefinite sesquilinear form $\langle x, y \rangle_A = \langle A x, y \rangle$ ($0 \le A \in \mathcal{B}(\mathcal{H})$), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Upfront Formalization notes**: Theorem 2.9 (`main.tex:459-470`) and Corollary 2.10 (`main.tex:493-496`) do not hold as stated in the source because `main.tex:481` asserts $\|T - \alpha \|T\|_A I\|_A = (1 - \alpha)\|T\|_A$ for all $\alpha \in [0, 1]$ and $A$-positive $T$, whereas in general $\|T - \alpha \|T\|_A I\|_A \le \max\{\alpha, 1 - \alpha\}\|T\|_A$. Explicit $2 \times 2$ counterexamples (`counterexample_corollary_2_10`, `counterexample_theorem_2_9`, `counterexample_shift_norm_step`) and the amended bounds (`theorem_2_9_repaired`, `corollary_2_10_repaired`) are proved in Lean and documented in `## Formalization Notes`.

## Module Structure

| Module | Contents |
| --- | --- |
| [`Papers/arxiv_2012_12034.lean`](Papers/arxiv_2012_12034/) | Root export importing all six paper modules |
| [`Preliminaries.lean`](Papers/arxiv_2012_12034/Preliminaries.lean) | $A$-real part $\Re_A(T)$, $A$-spectral radius $r_A(T)$ ((1.5), (1.6), (1.7)), Yamazaki's identity ((1.4)), Lemma 2.1 |
| [`ClassicalSumInequalities.lean`](Papers/arxiv_2012_12034/ClassicalSumInequalities.lean) | Hilbert-space auxiliary inequalities: Buzano, Dragomir, Bohr, Kato mixed Schwarz, McCarthy, and `main.tex` (3.8), (3.9), (3.10) |
| [`BlockOperators.lean`](Papers/arxiv_2012_12034/BlockOperators.lean) | $2 \times 2$ operator matrices on $\mathcal{H} \oplus \mathcal{H}$, Lemma 2.4, Lemma 2.5 ((2.6)), Lemma 3.3 |
| [`ProductInequalities.lean`](Papers/arxiv_2012_12034/ProductInequalities.lean) | Section 2: Theorem 2.2, Remark 2.3, Theorem 2.6, Corollary 2.8, and amended Theorem 2.9 & Corollary 2.10 |
| [`SumInequalities.lean`](Papers/arxiv_2012_12034/SumInequalities.lean) | Section 3: Lemma 3.1, Theorem 3.2, Theorem 3.4, Lemma 3.5, Theorem 3.6, Corollary 3.7, Theorem 3.9, Theorem 3.10, Corollary 3.11, Theorem 3.12, Theorem 3.13, Corollary 3.14 |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2012_12034/ErrataCounterexamples.lean) | Explicit $2 \times 2$ counterexamples (`counterexample_corollary_2_10`, `counterexample_theorem_2_9`, `counterexample_shift_norm_step`) and non-degenerate joint domain witness (`intended_domain_nonvacuity_witness`) |

## Statement-by-Statement Correspondence

| Source Reference (`main.tex`) | Informal Result | Lean Declaration (`Papers.arxiv_2012_12034.*`) | Module | Status |
| --- | --- | --- | --- | --- |
| Sec. 1, `main.tex:125` | $A$-real part $\Re_A(T) = \frac{1}{2}(T + T^{\sharp_A})$ | `aRealPart` | `Preliminaries.lean` | Formalized |
| Sec. 1, (1.5) | $A$-spectral radius $r_A(T) = \inf_{n \ge 1} \|T^n\|_A^{1/n}$ | `aSpectralRadius`, `aSpectralRadius_eq_iInf` | `Preliminaries.lean` | Formalized |
| Sec. 1, (1.6) | Commutativity $r_A(TS) = r_A(ST)$ | `aSpectralRadius_comp_comm` | `Preliminaries.lean` | Formalized |
| Sec. 1, (1.7) | $r_A(T) \le \omega_A(T)$ | `aSpectralRadius_le_semiNumericalRadius` | `Preliminaries.lean` | Formalized |
| Sec. 1, (1.4) | Yamazaki's identity $\omega_A(T) = \sup_{\theta \in \mathbb{R}} \|\Re_A(e^{i\theta}T)\|_A$ | `semiNumericalRadius_eq_iSup_deformedOpSeminorm_aRealPart` | `Preliminaries.lean` | Formalized |
| Lemma 2.1 | $\|T\|_A = \omega_A(T) = r_A(T)$ for $A$-selfadjoint $T$ | `lemma_2_1` | `Preliminaries.lean` | Formalized |
| Theorem 2.2 | $\omega_A(TS) \le \|T\|_A \omega_A(S) + \frac{1}{2}\omega_A(TS \pm S T^{\sharp_A})$ | `theorem_2_2_sub`, `theorem_2_2_add`, `theorem_2_2` | `ProductInequalities.lean` | Formalized |
| Remark 2.3 | $\omega_A(TS \pm S T^{\sharp_A}) \le 2 \|T\|_A \omega_A(S)$ | `remark_2_3` | `ProductInequalities.lean` | Formalized |
| Lemma 2.4 | $\omega_{\mathbb{A}}\begin{pmatrix} 0 & T \\ S & 0 \end{pmatrix} = \frac{1}{2}\|T + S\|_A$ for $A$-positive $T, S$ | `lemma_2_4` | `BlockOperators.lean` | Formalized |
| Lemma 2.5, (2.6) | $\omega_{\mathbb{A}}\begin{pmatrix} T & 0 \\ 0 & S \end{pmatrix} = \max\{\omega_A(T), \omega_A(S)\}$ and norm formulas | `lemma_2_5_a`, `lemma_2_5_a_semiAdjoint`, `lemma_2_5_b_offDiag`, `lemma_2_5_b_diag` | `BlockOperators.lean` | Formalized |
| Theorem 2.6 | $\omega_A(TS) \le \frac{1}{2}\omega_A(ST) + \frac{1}{4}(\|T\|_A\|S\|_A + \|TS\|_A)$ | `theorem_2_6` | `ProductInequalities.lean` | Formalized |
| Corollary 2.8 | $\omega_A(TS) \le \frac{1}{2}(\omega_A(ST) + \|T\|_A \|S\|_A)$ | `corollary_2_8` | `ProductInequalities.lean` | Formalized |
| Theorem 2.9 | Product bound for $A$-positive $T$: repaired to $\frac{1}{2}\|T\|_A(\|S\|_A + \omega_A(S)) \le \frac{3}{2}\|T\|_A\omega_A(S)$ | `theorem_2_9_repaired`, `counterexample_theorem_2_9` | `ProductInequalities.lean`, `ErrataCounterexamples.lean` | Repaired (see `## Formalization Notes`) |
| Corollary 2.10 | Hilbert specialization ($A = I$): repaired to $\frac{1}{2}\|T\|(\|S\| + \omega(S)) \le \frac{3}{2}\|T\|\omega(S)$ | `corollary_2_10_repaired`, `counterexample_corollary_2_10` | `ProductInequalities.lean`, `ErrataCounterexamples.lean` | Repaired (see `## Formalization Notes`) |
| Lemma 3.1 | Semi-inner product Dragomir inequality | `lemma_3_1` | `SumInequalities.lean` | Formalized |
| Theorem 3.2 | $\omega_A(T+S) \le \sqrt{\frac{1}{2}(\|TT^{\sharp_A}+SS^{\sharp_A}\|_A + \|TT^{\sharp_A}-SS^{\sharp_A}\|_A) + \omega_A(ST^{\sharp_A}) + 2\omega_A(T)\omega_A(S)}$ | `theorem_3_2` | `SumInequalities.lean` | Formalized |
| Lemma 3.3 | Spectral radius bound for $T_1 S_1 + T_2 S_2$ | `lemma_3_3` | `BlockOperators.lean` | Formalized |
| Theorem 3.4 | $\omega_A(T+S) \le \frac{1}{2}[\omega_A(T)+\omega_A(S)+\sqrt{(\omega_A(T)-\omega_A(S))^2 + 4\sup_\theta \|\Re_A(e^{i\theta}T)\Re_A(e^{i\theta}S)\|_A}] \le \omega_A(T)+\omega_A(S)$ | `theorem_3_4` | `SumInequalities.lean` | Formalized |
| Lemma 3.5 | Semi-inner product Buzano inequality | `lemma_3_5` | `SumInequalities.lean` | Formalized |
| Theorem 3.6 | $\omega_A(T+S) \le \sqrt{\omega_A^2(T) + \omega_A^2(S) + \frac{1}{2}\|T^{\sharp_A}T + S S^{\sharp_A}\|_A + \omega_A(ST)}$ | `theorem_3_6` | `SumInequalities.lean` | Formalized |
| Corollary 3.7 | $\omega_A(T) \le \frac{1}{2}\sqrt{\|TT^{\sharp_A} + T^{\sharp_A}T\|_A + 2\omega_A(T^2)} \le \frac{\sqrt{2}}{2}\sqrt{\|T^{\sharp_A}T + TT^{\sharp_A}\|_A}$ | `corollary_3_7` | `SumInequalities.lean` | Formalized |
| Theorem 3.9 | $\omega_A(T+S) \le \sqrt{\omega_A^2(T+iS) + \omega_A(ST) + \|T\|_A\|S\|_A} \le \omega_A(T)+\omega_A(S)$ ($A$-selfadjoint $T, S$) | `theorem_3_9` | `SumInequalities.lean` | Formalized |
| Sec. 3, (3.8)–(3.10) | Classical $4n$-th and $2n$-th power sum inequalities on Hilbert spaces | `classical_sum_pow_four_le`, `classical_sum_pow_two_le`, `classical_sum_pow_two_complex_le` | `ClassicalSumInequalities.lean` | Formalized |
| Theorem 3.10 & Corollary 3.11 | $4n$-th power bound for $k$-operator sums in $\mathcal{B}_A(\mathcal{H})$ and $k = n = 1$ case | `theorem_3_10`, `corollary_3_11` | `SumInequalities.lean` | Formalized |
| Theorem 3.12 | $2n$-th power norm bound for $k$-operator sums in $\mathcal{B}_A(\mathcal{H})$ | `theorem_3_12` | `SumInequalities.lean` | Formalized |
| Theorem 3.13 & Corollary 3.14 | $2n$-th power complex combination bound for $k$-operator sums and $k = n = 1$ case | `theorem_3_13`, `corollary_3_14` | `SumInequalities.lean` | Formalized |
