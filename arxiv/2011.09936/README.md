# Hyperpaths (`arXiv:2011.09936v1`)

Lean 4 (`v4.36.0`) formalization of Amir Dahari and Nati Linial, *Hyperpaths*, proving all compiled mathematical definitions, lemmas, propositions, and theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Formalization Notes

All items below refer strictly to the compiled text prior to `\end{document}` in `main_extended.tex` (`arXiv:2011.09936v1`, excluding commented-out `\begin{comment}...\end{comment}` blocks).

### Adjusted Formulations

1. **Missing divisibility hypothesis in Claim 1.3 for `c = 1` (Section 1, lines 93–95)**
   - **Source statement**: For an integer $d \ge 1$ and prime $n$, the second sentence of Claim 1.3 states unconditionally that if $c = 1$, then $X_{d, n, 1}$ has $\frac{1}{d+1}\binom{n-1}{d}$ $d$-faces.
   - **Note**: When $n \mid d + 1$ (equivalently $1 \equiv -d \pmod{n}$, so $c = 1$ coincides with the excluded value $c = -d$), the $d$-faces are the $(d+1)$-subsets summing to $0 \pmod n$ and are not partitioned into $(d+1)$-fold overcounts of $(d-1)$-faces; in particular $\frac{1}{d+1}\binom{n-1}{d}$ need not even be an integer.
   - **Lean counterexample**: `Papers.arxiv_2011_09936.claim_right_number_counterexample` in [`SimplicialPrelims.lean`](Papers/arxiv_2011_09936/SimplicialPrelims.lean) proves for $d = 2, n = 3, c = 1$ that $X_{2, 3, 1}$ has `1` $2$-face (`{0, 1, 2}`), whereas $\frac{1}{3}\binom{2}{2} = \frac{1}{3} \ne 1$.
   - **Formalized statement**: `Papers.arxiv_2011_09936.card_realizationCell_hyperpathComplex_one` and `Papers.arxiv_2011_09936.card_realizationCell_hyperpathComplex_one_rat` in [`SimplicialPrelims.lean`](Papers/arxiv_2011_09936/SimplicialPrelims.lean) prove the exact face count under the additional condition `(1 : ZMod n) ≠ -(d : ZMod n)` (equivalently `¬ n ∣ d + 1`).

2. **Sign typo in Running Example matrix `\underline{S}_{13, 5}(\omega_3)` (Section 5, line 888)**
   - **Source statement**: The $5 \times 5$ matrix display for $\underline{S}_{13, 5}(\omega_3)$ in line 888 prints `-1` in row $3$ (`(1, 8)`, `α = 2`), column $5$ (`(1, 0, 5)`, `β = 4`).
   - **Note**: The entry at `(α = 2, β = 4)` in $S_{13, 5}$ is $P^9$ (line 773), and evaluating at $\omega_3$ gives $\omega_3^9 = +1$, matching `+1` in the earlier display of $\underline{S}_{13, 5}(\omega_3)$ at line 792 and ensuring $v_{13, 3} \cdot \underline{S}_{13, 5}(\omega_3) = 0$.
   - **Lean verification**: `Papers.arxiv_2011_09936.erratum_runningExample13_entry_2_4` in [`NonAcyclic.lean`](Papers/arxiv_2011_09936/NonAcyclic.lean) and `Papers.arxiv_2011_09936.reducedSEval_runningExample13_omega3` in [`BlockPolynomials.lean`](Papers/arxiv_2011_09936/BlockPolynomials.lean) prove that entry `(2, 4)` equals `1` and `1 ≠ -1`.

3. **Eligible-parameter denominator in Claim 5.6 vs Figure 3 (Section 5.1, lines 993 and 998–1000)**
   - **Source statement**: Figure 3 (line 993) defines the acyclic ratio over all *eligible* parameters $c \in \mathbb{F}_n^* \setminus \{\pm 1, -2\}$ (denominator $n - 4$), and Claim 5.6 (lines 998–1000) states that for every prime $n$ the acyclic ratio is at most $\varphi((n-1)/2) / ((n-1)/2)$, whose proof (lines 1005–1017) uses the denominator $n - 1 = |\mathbb{F}_n^*|$.
   - **Note**: Over all $n - 1$ elements of $\mathbb{F}_n^*$, the bound $\varphi((n-1)/2) / ((n-1)/2)$ holds for every prime $n \ge 5$. However, with the eligible-parameter denominator $n - 4$, the ratio exceeds $\varphi((n-1)/2) / ((n-1)/2)$ for small primes $n = 5$ and $n = 7$.
   - **Lean counterexamples**:
     - `Papers.arxiv_2011_09936.eligibleAcyclicRatio_five_eq_one` in [`AsymptoticConjecture.lean`](Papers/arxiv_2011_09936/AsymptoticConjecture.lean) proves `eligibleAcyclicRatio 5 = 1 > 1/2 = φ(2)/2` (since $c = 2$ is the unique eligible unit and $X_{2, 5, 2}$ is a $2$-hyperpath).
     - `Papers.arxiv_2011_09936.eligibleAcyclicRatio_seven_eq_one` in [`AsymptoticConjecture.lean`](Papers/arxiv_2011_09936/AsymptoticConjecture.lean) proves `eligibleAcyclicRatio 7 = 1 > 2/3 = φ(3)/3` (since all three eligible units $c \in \{2, 3, 4\}$ yield $2$-hyperpaths).
   - **Amended theorems**: `Papers.arxiv_2011_09936.claim_conjecture_ratio_all_units` establishes the $\varphi((n-1)/2) / ((n-1)/2)$ upper bound over all units in `(ZMod n)ˣ` (denominator $n - 1$), and `Papers.arxiv_2011_09936.claim_conjecture_ratio_eligible_sharp` establishes the sharp bound $\frac{n - 1}{n - 4} \cdot \frac{\varphi((n-1)/2)}{(n-1)/2}$ (together with the exact excluded-order bound) for `eligibleAcyclicRatio n` for all primes $n \ge 5$.

4. **Small-prime boundary $n > 5$ in Section 5.2 for $c^2 + c - 1 \equiv 0 \pmod{n}$ (lines 1023–1024)**
   - **Source statement**: Section 5.2 states that $X_{2, n, c}$ is non-acyclic whenever $c \in \mathbb{F}_n^* \setminus \{\pm 1, -2\}$ satisfies $c^2 + c - 1 \equiv 0 \pmod{n}$, by setting $\tilde{v}_{n, (n-1)/2}[-c-1] = 0$ in the left kernel vector $v_{n, (n-1)/2}$.
   - **Note**: When $n = 5$, $t = (n - 3)/2 = 1$, so $v_{5, 2}$ has only one coordinate (namely `-c - 1 = 2`), and setting that coordinate to `0` produces the zero vector $\tilde{v}_{5, 2} = 0$. Consequently, the construction fails at $n = 5, c = 2$ (where $2^2 + 2 - 1 = 5 \equiv 0 \pmod 5$ and $2 \notin \{0, \pm 1, -2\}$), and $X_{2, 5, 2}$ is in fact acyclic.
   - **Lean counterexample**: `Papers.arxiv_2011_09936.sec53_small_prime_five_counterexample` in [`AsymptoticConjecture.lean`](Papers/arxiv_2011_09936/AsymptoticConjecture.lean) proves `(2 : ZMod 5) ≠ 0, ±1, -2`, `2^2 + 2 - 1 = 0`, and that `hyperpathComplex 2 5 2` is both a `2`-hypertree and a `2`-hyperpath.
   - **Formalized statement**: `Papers.arxiv_2011_09936.not_isHypertree_two_of_sq_add_sub_one_eq_zero` in [`AsymptoticConjecture.lean`](Papers/arxiv_2011_09936/AsymptoticConjecture.lean) proves non-acyclicity under the sharp condition `5 < n` (and `Papers.arxiv_2011_09936.nonAcyclic_sq_add_sub_one_witness11` witnesses this at $n = 11, c = 7$).

### Conventions & Minor Typos

- **Block-swap stride notation (Section 3, lines 348–349)**: The displayed matrix-entry indices in lines 348–349 print $i \cdot r + k$ and $i \cdot r + l$ in place of $i \cdot t + k$ and $i \cdot t + l$, whereas Equation (3.7) (line 323) defines $\varphi(\alpha r + \beta) = \beta t + \alpha$. `Papers.arxiv_2011_09936.mcbBlockSwapPerm` in [`CirculantBlockMethod.lean`](Papers/arxiv_2011_09936/CirculantBlockMethod.lean) follows $\varphi(\alpha r + \beta) = \beta t + \alpha$.
- **Matrix multiplication exponent $\omega$ (Section 3.1, Proposition 3.7, lines 443, 446, 467)**: Line 443 defines $\omega$ as the infimum exponent (multiplication in $O(n^{\omega + \epsilon})$ operations for every $\epsilon > 0$), while Proposition 3.7 (line 446) and its proof (line 467) write $O(t^\omega)$ and $O(r^{1 + \epsilon} t^2 + r^\epsilon t^\omega)$. Both `Papers.arxiv_2011_09936.corollary_T_op_bound` (assuming $O(t^\omega)$) and `Papers.arxiv_2011_09936.corollary_T_op_bound_rpow_add` (assuming $O(t^{\omega + \epsilon})$) are proved in [`CirculantBlockMethod.lean`](Papers/arxiv_2011_09936/CirculantBlockMethod.lean).
- **Face orientation convention in Section 6 (Claim 6.2, lines 1079–1086)**: $M_{n, c}$ assigns each $2$-face $\{x, y, z\}$ ($x < y$, $x + y + c z = 0$) the ordered orientation $(x, y, z)$, which differs by a sign $-1$ from the $<$-sorted boundary orientation $(x, z, y)$ whenever $x < z < y$ (consistent with Section 2.2, line 180). `Papers.arxiv_2011_09936.fullDerivedMatrix_eq_boundaryOperatorMatrix` in [`FullMatrix.lean`](Papers/arxiv_2011_09936/FullMatrix.lean) makes this explicit via the diagonal sign factor `faceTripleSign`.
- **Duplicate column representative in Section 6 (lines 1110 and 1132)**: Line 1110 deletes column $f_{(-(c+1)a, a, a)}$ and retains $f_{(a, -(c+1)a, a)}$, while line 1132 labels the remaining columns $(-(c+1)x, x, x)$. As noted at line 1102, these two columns of $F_{n, c}$ are identical, so either representative yields the same matrix $\mathbf{F}_{n, c}$ up to column relabeling (`Papers.arxiv_2011_09936.rank_fullMatrixReduced_eq` in [`FullMatrixTransfer.lean`](Papers/arxiv_2011_09936/FullMatrixTransfer.lean)).

## Source & Attribution

- **Title**: Hyperpaths
- **Authors**: Amir Dahari, Nati Linial (listed as Nathan Linial in the LaTeX manuscript)
- **Copyright**: Copyright © 2020 Amir Dahari and Nati Linial (retained under CC BY 4.0)
- **Source**: [arXiv:2011.09936](https://arxiv.org/abs/2011.09936) (formalized version: `arXiv:2011.09936v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is licensed without warranties (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2011_09936/` and `README.md` are an AI-generated formalization adapted from the `arXiv:2011.09936v1` LaTeX source. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

- **Source scope**: All compiled material prior to `\end{document}` in `main_extended.tex` (`arXiv:2011.09936v1`), excluding commented-out `\begin{comment}...\end{comment}` draft blocks (such as the unproved 11-polynomial claim at lines 1026–1053).
- **Open conjecture**: Conjecture 5.5 (Section 5.1) is an open asymptotic conjecture in the source paper and is formalized as the `Prop` definition `Papers.arxiv_2011_09936.HyperpathAsymptoticConjecture` rather than asserted as a theorem.
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization notes & adjusted formulations**: Several minor statement discrepancies found during formalization (missing `¬ n ∣ d + 1` in the `c = 1` face count of Claim 1.3, a `-1` sign typo in the `5 × 5` running example matrix for `n = 13`, denominator `n - 4` vs `n - 1` at `n = 5, 7` in Claim 5.6, and the `n > 5` boundary for `c^2 + c - 1 = 0` in Section 5.2) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2011.09936v1`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Hypertree & hyperpath definitions (reusable theory) | [`PaperLib/AlgebraicTopology/SimplicialComplex/Hypertree.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicTopology/SimplicialComplex/Hypertree.lean) | `AbstractSimplicialComplex.IsHypertree`, `AbstractSimplicialComplex.IsHyperpath`, `AbstractSimplicialComplex.boundaryMatrix` |
| Matrices with circulant blocks (reusable theory) | [`PaperLib/LinearAlgebra/Matrix/CirculantBlock.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/CirculantBlock.lean) | `Matrix.IsCirculantBlock`, `Matrix.circulantBlockEval`, `Matrix.isUnit_circulantBlock_iff_isUnit_poly` |
| Sub-polynomial divisor bound (reusable theory) | [`PaperLib/NumberTheory/SmoothNumbers/DivisorTotient.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/SmoothNumbers/DivisorTotient.lean) | `Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow` |
| Sec. 1 & 3.2: `X_{d, n, c}`, uniqueness, `𝔽_n^*`-action, `A_{n, c}` | [`Defs.lean`](Papers/arxiv_2011_09936/Defs.lean) | `IsLinearHyperpathFace`, `hyperpathComplex`, `boundaryOperatorMatrix`, `hyperpathComplexUnitsEquiv` |
| Sec. 1 & 2: face counts, degree `≤ d+1`, `1`-cycles, `X_{2,13,5}` | [`SimplicialPrelims.lean`](Papers/arxiv_2011_09936/SimplicialPrelims.lean) | `card_realizationCell_hyperpathComplex`, `isHyperpath_iff_isHypertree_hyperpathComplex`, `not_isHypertree_hyperpathComplex_one` |
| Sec. 2.1, 3.1 & 5: orders, `dlog`, GCD & totient identities | [`NumberTheory.lean`](Papers/arxiv_2011_09936/NumberTheory.lean) | `dlog`, `gcd_dlog_half_eq_gcd_div_orderOf`, `totient_mul_eq_gcd_mul_rat`, `card_orderOf_eq_sub_one_div_eq_totient_half_ratio` |
| Sec. 3 & 3.1: MCB similarity, Horner eval, complexity bounds | [`CirculantBlockMethod.lean`](Papers/arxiv_2011_09936/CirculantBlockMethod.lean) | `mcb_similar_blockDiagonal`, `hornerEvalWithOps`, `mcbDivisorInvertibleCheck_iff_isUnit`, `corollary_T_op_bound` |
| Sec. 6 (part 1): full matrix `F_{n, c}` and `M_{n, c} = A_{n, c}` | [`FullMatrix.lean`](Papers/arxiv_2011_09936/FullMatrix.lean) | `fullMatrix_eq_one_add_permMatrix`, `fullDerivedMatrix_eq_boundaryOperatorMatrix`, `rank_fullDerivedMatrix_eq` |
| Sec. 6 (part 2): reduced full matrix `\mathbf{F}_{n, c}` and rank transfer | [`FullMatrixTransfer.lean`](Papers/arxiv_2011_09936/FullMatrixTransfer.lean) | `rank_fullMatrix_le`, `rank_fullMatrixReduced_eq`, `isHypertree_of_rank_fullMatrix`, `isHyperpath_of_rank_fullMatrix` |
| Sec. 3.2 (part 1): star deletion & orbit decomposition | [`BoundaryToMCB.lean`](Papers/arxiv_2011_09936/BoundaryToMCB.lean) | `rank_nonStarBoundary_eq`, `nonStarEdgeEquiv`, `twoFaceOrbitEquiv` |
| Sec. 3.2 (part 2): reduced matrix `S_{n, c}` & cyclotomic test | [`ReducedSMatrix.lean`](Papers/arxiv_2011_09936/ReducedSMatrix.lean) | `reducedSMatrix`, `isHyperpath_two_iff_isUnit_reducedSMatrix`, `isHyperpath_two_iff_forall_divisors_det_ne_zero` |
| Sec. 4: `T_1 + T_2 + T_3` block decomposition & `n = 13` checks | [`BlockPolynomials.lean`](Papers/arxiv_2011_09936/BlockPolynomials.lean) | `reducedSBlockCoeff_eq_sum_three`, `reducedSEval_eq_sum_three`, `reducedSEval_runningExample13_omega3` |
| Sec. 5 & excluded `c ∈ {1, -1, -2}` non-acyclicity | [`NonAcyclic.lean`](Papers/arxiv_2011_09936/NonAcyclic.lean) | `singularity_property_T`, `not_isHypertree_two_of_c_one`, `not_isHypertree_two_of_c_neg_one`, `not_isHypertree_two_of_c_neg_two` |
| Sec. 5.1 & 5.2: Conjecture 5.5, ratios, `c^2+c-1=0` | [`AsymptoticConjecture.lean`](Papers/arxiv_2011_09936/AsymptoticConjecture.lean) | `HyperpathAsymptoticConjecture`, `claim_conjecture_ratio_all_units`, `claim_conjecture_ratio_eligible_sharp`, `not_isHypertree_two_of_sq_add_sub_one_eq_zero` |
