# $\sigma$-Stable Matrices (`arXiv:2012.04601v1`)

## Formalization Notes

All items below refer to the compiled source `main.tex` (`arXiv:2012.04601v1`, submitted 2020-11-30). Each note is accompanied by a verified concrete witness in `Papers/arxiv_2012_04601/ScalingRelation.lean`.

### 1. Real vs. Complex $\sigma$ in the $\sigma$-Stability Definition (`main.tex`, line 68)

- **Source statement**: Line 68 defines a matrix $\mathbf{M}$ to be $\sigma$-stable if *"there exists some positive real value of $\sigma$ at which $\operatorname{Re}(\lambda_{max(\mathbf{M}_{\sigma})}) = 0$, while any larger real-part of $\sigma$ results in $\operatorname{Re}(\lambda_{max(\mathbf{M}_{\sigma})}) < 0$"*, whereas Theorem 1 and Theorem 2 explicitly restrict $\sigma \in \mathbb{R}$.
- **Clarification & formalization**: Requiring Hurwitz stability of $\mathbf{M}_\sigma$ for **all** complex $\sigma \in \mathbb{C}$ with $\operatorname{Re}(\sigma) > \sigma_0$ fails for oscillatory $\sigma$-stable matrices whose threshold $\sigma_0$ is determined by a nonzero imaginary-part eigenvalue pair (where the complex Routh–Hurwitz determinant $\Delta_3$ depends negatively on $(\operatorname{Im}\sigma)^2$). Accordingly, `IsSigmaStable` quantifies over real $\sigma > \sigma_0$, which includes both monotonic and oscillatory $\sigma$-stable matrices.
- **Verified witness**: `Papers.arxiv_2012_04601.errata_complex_sigma_not_hurwitz_witness` verifies that `oscillatoryThreeByThreeWitness` satisfies `IsSigmaStable` with threshold $\sigma_0 = 1/2 > 0$, yet `diagScale oscillatoryThreeByThreeWitness.toComplex (1 + 100 * Complex.I)` (with $\operatorname{Re}(1 + 100i) = 1 > 1/2$) is not complex Hurwitz stable.

### 2. Vanishing of the $(n - i)$-th Coefficient of $p_i(\sigma)$ (`main.tex`, line 82)

- **Source statement**: Line 82 states parenthetically that in each coefficient polynomial $p_i(\sigma) = \sum_{j=0}^{n-i} q_j \sigma^j$, *"other terms [are] also potentially absent (but never the $(n-i)^{th}$ term)"*.
- **Clarification & formalization**: As shown in `charpolyCoeffPoly_coeff_top`, the $(n - i)$-th coefficient of $p_i(\sigma)$ equals the $(n - i)$-th elementary symmetric polynomial $\sum_{|S| = n - i} \prod_{k \in S} (-M_{k,k})$ of the negated diagonal entries. It can vanish when diagonal entries are zero or have cancelling signs (which is why the immediately following sentence restricts to matrices whose elementary symmetric sums of negated diagonal entries are strictly positive).
- **Verified witness**: `Papers.arxiv_2012_04601.errata_zero_top_coeff_witness` exhibits $M = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$, where $(p_0).\mathrm{coeff}\ 2 = 0$ and $(p_1).\mathrm{coeff}\ 1 = 0$.

### 3. Root Multiplicity and Sign Alternation in Theorem 1 (`main.tex`, lines 86–89, )

- **Source statement**: Theorem 1 states that *"The real-valued roots $({\sigma_{i,1},...,\sigma_{i,k}} \in \mathbb{R})$ of each $p_i$ indicate the point of respective coefficient sign change in the characteristic polynomial given the value of $\sigma$ of $\mathbf{M}_{\sigma}$."*
- **Clarification & formalization**: A polynomial $p_i(\sigma)$ changes strict sign across a real root $r$ if and only if $r$ has **odd multiplicity** (`charpolyCoeffPoly_sign_change_at_odd_root`), whereas across a real root of **even multiplicity** $p_i(\sigma)$ preserves strict sign (`charpolyCoeffPoly_no_sign_change_at_even_root`). The second assertion of Theorem 1—that $p_i(\sigma) > 0$ for all real $\sigma$ strictly above the largest real root of $p_i$—holds unconditionally regardless of multiplicities (`charpolyCoeffPoly_eval_pos_of_max_root_lt`).
- **Verified witness**: `Papers.arxiv_2012_04601.errata_even_multiplicity_no_sign_change_witness` exhibits the genuinely $\sigma$-stable $3 \times 3$ matrix $M = \begin{pmatrix} 0 & 1 & 0 \\ 0 & -1 & 1 \\ -1 & 0 & -1 \end{pmatrix}$ (`IsSigmaStable M` with threshold $\sigma_0 = (1/2)^{1/3} > 0$ and characteristic polynomial $x^3 + 2\sigma x^2 + \sigma^2 x + 1$), where $p_1(\sigma) = \sigma^2$ has a real root at $\sigma = 0$ of even multiplicity $2$ and satisfies $p_1(\sigma) \ge 0$ for all $\sigma \in \mathbb{R}$.

### 4. Diagonal Dominance Scope in the Proof of Theorem 1 (`main.tex`, line 92)

- **Source statement**: The proof of Theorem 1 remarks that *"any $\sigma$-stable matrix can be made stable through diagonal dominance"*.
- **Clarification & formalization**: While strict negativity of all diagonal entries ($M_{k,k} < 0$) guarantees Hurwitz stability for sufficiently large $\operatorname{Re}(\sigma)$ via Gershgorin's circle theorem (`isComplexHurwitzStable_diagScale_of_diag_neg_of_gt`), a $\sigma$-stable matrix can have zero diagonal entries and therefore fail to be diagonally dominant for every $\sigma \in \mathbb{R}$. Theorem 1 itself holds unconditionally for all $\sigma$-stable matrices via Stodola's necessary coefficient-positivity criterion (`charpolyCoeffPoly_eval_pos_of_gt_threshold`) without requiring diagonal dominance.
- **Verified witness**: `Papers.arxiv_2012_04601.errata_non_diagonally_dominant_sigma_stable_witness` verifies that the $3 \times 3$ companion matrix `oscillatoryThreeByThreeWitness` is $\sigma$-stable with threshold $\sigma_0 = 1/2 > 0$, while its $(0,0)$ and $(1,1)$ diagonal entries vanish so `diagScale M σ` is never strictly diagonally dominant for any $\sigma \in \mathbb{R}$.

### 5. Scalar Proportionality Between $P_{\bar{\mathbf{M}}_0}$ and $p_0$ (`main.tex`, lines 118–123)

- **Source statement**: Line 122 writes that for $\bar{\mathbf{M}}_0 = -\mathbf{D}^{-1}\mathbf{M} + \mathbf{I}$, *"The characteristic polynomial of $\bar{\mathbf{M}}_0$ in $x$ is the same polynomial as that for the last coefficient $p_0$ in $\sigma$ of the characteristic polynomial of $\mathbf{M}_{\sigma}$ ($P_{\bar{\mathbf{M}}_0} = p_0$, $p_0 = (-1)^n \det(\mathbf{M}_{\sigma})$)"*.
- **Clarification & formalization**: Assuming $\mathbf{D}$ is invertible ($M_{k,k} \neq 0$ for all $k$), $P_{\bar{\mathbf{M}}_0}$ and $p_0$ are scalar multiples of one another:
  $$P_{\bar{\mathbf{M}}_0} = (-1)^n \left(\prod_{k} M_{k,k}\right)^{-1} p_0$$
  (`charpoly_diagInvScale_eq_smul_charpolyCoeffPoly_zero`), so they are equal as polynomials if and only if $(-1)^n \prod_k M_{k,k} = 1$ (`charpoly_diagInvScale_eq_charpolyCoeffPoly_zero_iff`). Because the scalar factor is nonzero whenever $M_{k,k} \neq 0$ for all $k$, the two polynomials always share the exact same roots (`charpoly_diagInvScale_isRoot_iff`), so setting $\sigma = \lambda_{\max}(\bar{\mathbf{M}}_0)$ still forces $p_0(\sigma) = 0$ and $\det(\mathbf{M}_\sigma) = 0$ (`zero_mem_spectrum_diagScale_of_isRoot_charpoly_diagInvScale`).
- **Verified witness**: `Papers.arxiv_2012_04601.errata_scaling_charpoly_scalar_factor_witness` exhibits $M = \begin{pmatrix} -2 & 1 \\ 1 & -2 \end{pmatrix}$, where $P_{\bar{\mathbf{M}}_0}(x) = x^2 - \frac{1}{4}$ and $p_0(\sigma) = 4\sigma^2 - 1 = 4 P_{\bar{\mathbf{M}}_0}(\sigma)$ differ by $(-1)^2 \det(\mathbf{D}) = 4 \neq 1$ while sharing the roots $\sigma = \pm \frac{1}{2}$.

## Source & Attribution

- **Title**: *$\sigma$-Stable Matrices*
- **Author(s)**: Michael Thorne
- **Copyright**: Copyright © 2020 Michael Thorne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.04601 (`arXiv:2012.04601v1`, version `v1`, submitted 2020-11-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all definitions, algebraic identities, theorems, and corollaries in `main.tex` (`arXiv:2012.04601v1`), proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

1. **Diagonal Scaling & $\sigma$-Stability (`Papers/arxiv_2012_04601/Defs.lean`)**:
   - $M_\sigma = M - (1 - \sigma) D$ (`diagScale`) and $\sigma$-stability (`IsSigmaStable`), requiring a positive threshold $\sigma_0 > 0$ with `spectralAbscissa (diagScale M σ₀) = 0` and Hurwitz stability of `diagScale M σ` for all real $\sigma > \sigma_0$.
   - Coefficient polynomials $p_i(\sigma) \in \mathbb{R}[X]$ (`charpolyCoeffPoly`), real root sets $\Omega$ (`coeffRealRootSet`, `coeffRealRoots`), and scaled matrix $\bar{M}_0 = -D^{-1} M + I$ (`diagInvScale`).
   - Concrete non-vacuity witnesses on $2 \times 2$ (`coupledTwoByTwoWitness`, threshold $\sigma_0 = 2$ with real zero leading eigenvalue) and $3 \times 3$ (`oscillatoryThreeByThreeWitness`, threshold $\sigma_0 = 1/2$ with purely imaginary leading eigenvalues $\pm i\sqrt{2}$).
2. **Coefficient-Polynomial Structure & Diagonal Dominance (`Papers/arxiv_2012_04601/CoeffPolyStructure.lean`)**:
   - Principal-minor expansion of $p_i(\sigma)$ (`charpolyCoeffPoly_eq_sum_minors`) and degree bound $\deg p_i \le n - i$ (`charpolyCoeffPoly_natDegree_le`).
   - Vanishing of the $(n - i - 1)$-th coefficient of $p_i(\sigma)$ (`charpolyCoeffPoly_coeff_sub_one_eq_zero`).
   - Elementary-symmetric formula for the $\sigma^{n - i}$ coefficient (`charpolyCoeffPoly_coeff_top`), equivalence with strictly negative diagonal entries (`forall_diag_neg_iff_coeff_top_pos`), and Gershgorin Hurwitz stability for large $\operatorname{Re}(\sigma)$ (`isComplexHurwitzStable_diagScale_of_diag_neg_of_gt`, `isHurwitzStable_diagScale_of_diag_neg_of_gt`).
3. **Sign Changes, Theorem 1, Theorem 2 & Corollary 1 (`Papers/arxiv_2012_04601/StabilityThreshold.lean`)**:
   - **Theorem 1**: strict positivity of $p_i(\sigma)$ above all real roots (`charpolyCoeffPoly_eval_pos_of_forall_isRoot_lt`, `charpolyCoeffPoly_eval_pos_of_max_root_lt`, `charpolyCoeffPoly_eval_pos_of_no_isRoot`), strict sign alternation across odd-multiplicity real roots (`charpolyCoeffPoly_sign_change_at_odd_root`, `charpolyCoeffPoly_neg_below_max_odd_root`), and sign preservation across even-multiplicity real roots (`charpolyCoeffPoly_no_sign_change_at_even_root`).
   - Obrechkoff positive-coefficient real-root exclusion (`obrechkoff_no_nonneg_real_root_of_coeff_pos`, `not_zero_mem_spectrum_of_max'_coeffRealRoots_lt`).
   - **Theorem 2**: $\max(\Omega) = \sigma_0$ when $0$ is the leading eigenvalue of $M_{\sigma_0}$ (`max'_coeffRealRoots_eq_of_isSigmaStable_of_zero_eigenvalue`).
   - **Corollary 1**: $\max(\Omega) \le \sigma_0$ when the leading eigenvalue of $M_{\sigma_0}$ has zero real part and nonzero imaginary part (`max'_coeffRealRoots_le_of_isSigmaStable_of_imag_leading_eigenvalue`).
4. **Scaling Relation & Formalization notes Witnesses (`Papers/arxiv_2012_04601/ScalingRelation.lean`)**:
   - Polynomial proportionality $(diagInvScale\ M).\mathrm{charpoly} = (-1)^n (\prod_k M_{k,k})^{-1} p_0$ (`charpoly_diagInvScale_eq_smul_charpolyCoeffPoly_zero`), necessary and sufficient condition for literal equality (`charpoly_diagInvScale_eq_charpolyCoeffPoly_zero_iff`), root equivalence (`charpoly_diagInvScale_isRoot_iff`), and the zero-eigenvalue scaling theorem (`zero_mem_spectrum_diagScale_of_isRoot_charpoly_diagInvScale`).
