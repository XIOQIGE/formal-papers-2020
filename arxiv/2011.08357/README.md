# Formalization of `arXiv:2011.08357v1`

Lean 4 formalization of Dene Lepine, *Explicit formulas for Eigenvalues of Capelli operators for
the Lie superalgebra $\frak{osp}(1|2n)$* (`arXiv:2011.08357v1`), proved completely under standard
Lean axioms (with zero `sorry` and zero custom axioms).

## Source & Attribution

- **Title**: *Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra $\frak{osp}(1|2n)$*
- **Author(s)**: Dene Lepine
- **Copyright**: Copyright © 2020 Dene Lepine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.08357 (`arXiv:2011.08357v1`); arXiv math.RT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

- **Scope**: Every compiled definition, lemma, proposition, theorem, and corollary in
  `CdCalculation.tex` (`arXiv:2011.08357v1`) is formalized in full inside
  `namespace Papers.arxiv_2011_08357` across the 15 modules in `Papers/arxiv_2011_08357/`.
  (The uncompiled `\details{...}` block in `CdCalculation.tex` lines 720–880 is disabled by the
  default `\newtoggle{details}` toggle and does not appear in the compiled article.)
- **Source discrepancies**: Six local typographical/indexing discrepancies in `CdCalculation.tex`
  (`arXiv:2011.08357v1`) are documented below under `## Formalization Notes` with formal
  counterexamples proved in `Papers/arxiv_2011_08357/Errata.lean` and sharp repairs used
  throughout the formalization.

## Formalization Notes

Every discrepancy below in `CdCalculation.tex` (`arXiv:2011.08357v1`) is local and repairable;
all downstream theorems in the paper hold as stated under the intended definitions and are proved
in full in `Papers/arxiv_2011_08357/`. Formal counterexamples on the genuine carriers are proved
under standard Lean axioms in `Papers/arxiv_2011_08357/Errata.lean`.

### 1. First-order $\partial_y$ in place of $\partial_y^2$ in $\nabla^2$ (`CdCalculation.tex:211`)

- **Compiled source**: `CdCalculation.tex:211` (`arXiv:2011.08357v1`) defines the super Laplace operator as
  $\nabla^2 = \partial_y - 2\sum_{1 \le i \le n} \partial_{i+n}\partial_i$.
- **Discrepancy**: With first-order $\partial_y$ instead of second-order $\partial_y^2$, the
  $\mathfrak{sl}_2(\mathbb{C})$ commutation relations (lines 213–215) and Lemma 5.1 (`LapRRel`,
  line 970) fail: at $n = 1$ (satisfying the standing hypothesis $n > 0$ from line 144) and
  $w = 1 \in \mathcal{P}^0(\mathbb{C}^{1|2})$, $\nabla_{\mathrm{bad}}^2(R^2 \cdot 1) = 2y - 4$,
  whereas `LapRRel` gives $-2 \cdot 1$ (whose $y$-coefficient is $0$).
- **Formal counterexample**: `Papers.arxiv_2011_08357.erratum_laplace_first_order_y`
  (`Papers/arxiv_2011_08357/Errata.lean`).
- **Repair**: Define $\nabla^2 := \partial_y^2 - 2\sum_{1 \le i \le n} \partial_{i+n}\partial_i$
  (`Papers.arxiv_2011_08357.laplaceOp` in `Harmonics.lean`), under which the
  $\mathfrak{sl}_2(\mathbb{C})$ relations, `LapRRel`, and all downstream results hold.

### 2. Number of nested summation indices in $S_{\mu,\nu,j}$ (`CdCalculation.tex:504`)

- **Compiled source**: Definition 3.14(i), `CdCalculation.tex:504` (`arXiv:2011.08357v1`), writes $j + 1$ nested
  summations $\sum_{t_0=j}^{\mu_2-1}\sum_{t_1=j-1}^{t_0-1}\dotsb\sum_{t_j=0}^{t_{j-1}-1}$ for
  $S_{\mu,\nu,j}$ when $j \ge 1$ and $\mu_2 > j$.
- **Discrepancy**: At $j = 1$, this gives two nested sums ($t_0, t_1$) instead of one ($t_0$); for
  $n = 2, d = 4, \mu = (2,2), \nu = (2,0)$, the literal double sum evaluates to $1$, giving
  $(\ell_\nu - \ell_{\nu_{(0)}}) \cdot 1 = 2 \neq 4 = S_{\mu,\nu,0} - S_{\mu,\nu_{(0)},0}$,
  contradicting Lemma 3.15 (`StoJ1Lemma`, line 518).
- **Formal counterexample**: `Papers.arxiv_2011_08357.erratum_symSum_extra_index`
  (`Papers/arxiv_2011_08357/Errata.lean`).
- **Repair**: $S_{\mu,\nu,j}$ is the complete homogeneous symmetric polynomial of degree $\mu_2 - j$
  in $(\ell_{\nu_{(0)}}, \dots, \ell_{\nu_{(j-1)}}, \ell_\nu)$, i.e., $j$ nested summations
  (`Papers.arxiv_2011_08357.symSumS` in `Matrices.lean`), which matches the base case $j = 0$,
  the diagonal value $S_{\mu,\nu,j} = 1$ at $\mu_2 = j$, and the induction step in Lemma 3.15.

### 3. Product lower limit $j = 1$ in place of $j = 0$ in `MdScalarThm` (`CdCalculation.tex:572`)

- **Compiled source**: Theorem 3.17 (`MdScalarThm`, `CdCalculation.tex:572`, `arXiv:2011.08357v1`) writes
  $$a = \prod_{j=1}^{\min(\lfloor d/2 \rfloor, n) - 1} \left( \det(V(2j, \dots, d)) \prod_{\nu \in \Lambda_{d,n,j+1}^*} 2(\ell_\nu - \ell_{\nu_{(j)}}) \right).$$
- **Discrepancy**: Starting the outer product at $j = 1$ omits the $j = 0$ factor produced by the
  first application of Lemma 3.16 (`Njlemma`, lines 544–550, valid for $0 \le j \le \min(\lfloor d/2 \rfloor, n) - 1$)
  in the proof on lines 581–584. At $d = 2, n = 1$, starting at $j = 1$ produces an empty product
  giving $1$, whereas $\det(M_2') = 4$.
- **Formal counterexample**: `Papers.arxiv_2011_08357.erratum_mdScalarThm_lower_limit`
  (`Papers/arxiv_2011_08357/Errata.lean`).
- **Repair**: Start the outer product at $j = 0$ (`Papers.arxiv_2011_08357.det_matrixMdScalar` in
  `Matrices.lean`), matching the proof of Theorem 3.17.

### 4. Dual-basis denominator $2\lambda_2 - 2n - 1$ in proof of Lemma 5.2 (`CdCalculation.tex:994`)

- **Compiled source**: In the proof of Lemma 5.2 (`CapRecursion`, `CdCalculation.tex:994`, `arXiv:2011.08357v1`),
  the dual basis denominator is printed as $2\lambda_2(2\lambda_2 - 2n - 1)$ instead of
  $2\lambda_2(2\lambda_1 - 2n - 1)$ (while lines 992 and 996 print the correct factor
  $2\lambda_2(2\lambda_1 - 2n - 1)$).
- **Discrepancy**: At $n = 1, \lambda = (2, 1) \in \Lambda_1^*$,
  $2\lambda_2(2\lambda_2 - 2n - 1) = -2 \neq 2 = 2\lambda_2(2\lambda_1 - 2n - 1)$.
- **Formal counterexample**: `Papers.arxiv_2011_08357.erratum_dualBasis_denom_line994`
  (`Papers/arxiv_2011_08357/Errata.lean`).
- **Repair**: Use $2\lambda_2(2\lambda_1 - 2n - 1)$ as in lines 992 and 996
  (`Papers.arxiv_2011_08357.capelliOp_recursion` in `CapelliEigenvalues.lean`).

### 5. Denominator factor $\lambda_1$ in place of $\lambda_2$ in `CapEvalRecursive` (`CdCalculation.tex:1004`)

- **Compiled source**: Proposition 5.3 (`CapEvalRecursive`, `CdCalculation.tex:1004`, `arXiv:2011.08357v1`) states
  $$c_\lambda(\mu) = \frac{\mu_2(\mu_1 - (n + \frac{1}{2}))}{\lambda_1(\lambda_1 - (n + \frac{1}{2}))} c_\nu(\eta).$$
- **Discrepancy**: The leading denominator factor is $\lambda_2$ (as derived in the paper's own
  proof on line 1012 and used in Corollary 5.4 on line 1021), not $\lambda_1$. At
  $n = 1, \lambda = \mu = (2, 1) \in \Lambda_1^*$ (so $\nu = \eta = (1, 0)$), the genuine Capelli
  eigenvalues satisfy $c_{(2,1)}(2,1) = 1$ and $c_{(1,0)}(1,0) = 1$, whereas the formula with
  $\lambda_1$ in the denominator evaluates to $1/2 \neq 1$.
- **Formal counterexample**: `Papers.arxiv_2011_08357.erratum_capEvalRecursive_lambda1_denom`
  (`Papers/arxiv_2011_08357/Errata.lean`).
- **Repair**: Replace the leading denominator factor $\lambda_1$ by $\lambda_2$
  (`Papers.arxiv_2011_08357.capelliEigenvalue_recursive` in `CapelliEigenvalues.lean`).

### 6. Euler-factor typo $x + y - n - \frac{1}{n}$ in Eq. (5.2) (`CdCalculation.tex:1054`)

- **Compiled source**: In the proof of Lemma 5.5 (`EigenProperties`, Eq. (5.2), `CdCalculation.tex:1054`, `arXiv:2011.08357v1`),
  after substituting $x = \mu_1 - n - \frac{1}{2}$ and $y = \mu_2$, the Euler eigenvalue factor
  $\mu_1 + \mu_2$ is rewritten as $(x + y - n - \frac{1}{n})^{\lambda_1 - \lambda_2}$.
- **Discrepancy**: Since $x + y = \mu_1 + \mu_2 - n - \frac{1}{2}$, we have
  $\mu_1 + \mu_2 = x + y + n + \frac{1}{2}$, not $x + y - n - \frac{1}{n}$. At
  $n = 1, \mu = (1, 0) \in \Lambda_1^*$, the actual Euler eigenvalue on $V_\mu$ is
  $\mu_1 + \mu_2 = 1$, whereas $x + y - n - \frac{1}{n} = -\frac{5}{2} \neq 1$.
- **Formal counterexample**: `Papers.arxiv_2011_08357.erratum_evalAsPoly_line1054`
  (`Papers/arxiv_2011_08357/Errata.lean`).
- **Repair**: Use $(x + y + n + \frac{1}{2})^{\lambda_1 - \lambda_2}$, which is symmetric in
  $(x, y)$ and equals $(\mu_1 + \mu_2)^{\lambda_1 - \lambda_2}$
  (`Papers.arxiv_2011_08357.exists_poly_capelliEigenvalue_harmonic` in `CapelliEigenvalues.lean`).

## Module Structure

| Module | Summary |
| :--- | :--- |
| `Combinatorics.lean` | Index sets $\mathbb{P}_{k,n}, \mathbb{P}_{k,n}^*, \Lambda_{d,n}, \Lambda_{d,n}^*, \Lambda_{d,n,j}, \Lambda_{d,n,j}^*$, projections $\nu_{(j)}$, Casimir index $\ell_\nu$, and root multiplicities $f(d,s), g_k(s)$ |
| `Matrices.lean` | Matrices $M_d, M_d', N_j$, symmetric sums $S_{\mu,\nu,j}$, and $\det(M_d')$ (`MdScalarThm`) |
| `Determinant.lean` | Column-reduced matrices $M_{d,s}$, factorization of $\det(M_d)$ (`MainTheorem`), and $\det(M_d)(n) \neq 0$ |
| `KnopSahi.lean` | Two-variable Knop–Sahi interpolation polynomials $P_\nu^\rho$ ($\rho = (-n-\frac{1}{2}, 0)$), uniqueness, shift property, and evaluation formulas |
| `SuperPoly.lean` | Superpolynomial algebra $\mathcal{P}(\mathbb{C}^{1|2n})$, superderivations $\partial_y, \partial_i$, degree and parity gradings, Euler operator $E$, and $\mathcal{PD}(V)$ |
| `Superalgebra.lean` | Lie superalgebras $\mathfrak{osp}(1|2n)$ and $\mathfrak{gosp}(1|2n)$, action on $\mathcal{P}(V)$, universal enveloping superalgebra $\mathfrak{U}(\mathfrak{g})$, Casimir $C$, central $Z$, and $\mathcal{PD}(V)^{\mathfrak{g}}$ |
| `Casimir.lean` | Supercenter $\mathcal{Z}(\mathfrak{g})$, centrality of $C$ and $Z$, canonical homomorphism $\mathcal{Z}(\mathfrak{g}) \to \mathcal{PD}(V)^{\mathfrak{g}}$, and highest-weight eigenvalues (Remark 3.7) |
| `DiffPairing.lean` | Constant-coefficient operators $\mathcal{D}^k(V)$, pairing $\mathcal{D}^k(V) \simeq \mathcal{P}^k(V)^*$, $\mathcal{PD}^k(V) \simeq \mathrm{End}(\mathcal{P}^k(V))$, and order filtration $\bigoplus_{k=0}^d \mathcal{PD}^k(V)$ |
| `Harmonics.lean` | $\mathfrak{sl}_2(\mathbb{C})$-triple, commutation of $R^2$ with $\mathfrak{osp}(1|2n)$, `LapRRel`, and Fischer decomposition (`FischerDecomp`) |
| `FockInner.lean` | Bargmann–Fock and super-Hermitian pairings, $\nabla^2$ commutation with $\mathfrak{osp}(1|2n)$, Cartan weight projectors, and existence of highest-weight vectors |
| `HarmonicHw.lean` | Explicit highest-weight vectors in $\mathcal{H}_k$ ($0 \le k \le 2n+1$) and non-vanishing super-Hermitian self-pairing |
| `Representation.lean` | Irreducibility of $\mathcal{H}_k$ (`HkIrred`), irreducible summands $V_\nu = R^{2\nu_2}\mathcal{H}_{\nu_1-\nu_2}$, direct sum Eq. (2.3), Remark 3.7 on $V_\nu$, and Schur's lemma on $\mathcal{PD}(V)^{\mathfrak{g}}$ |
| `CapelliOperators.lean` | Capelli operators $D_\nu$, Capelli basis of $\mathcal{PD}(V)^{\mathfrak{g}}$, eigenvalues $c_\nu(\mu)$, Theorem 2.7 (`MainIntroTheorem`), and Problem 2.1 (`AbstractCapelliProblem`) |
| `CapelliEigenvalues.lean` | Section 5 (`CapRecursion`, `CapEvalRecursive`, `RecurEvalEq`, `EigenProperties`, `CapHarmFormula`) and Theorem 2.6 (`CapEvalThm`) |
| `Errata.lean` | Formal counterexamples for all six compiled source discrepancies in `## Formalization Notes` |

## Correspondence with Compiled Source (`CdCalculation.tex`, `arXiv:2011.08357v1`)

| Paper Result | Source Location | Lean Declaration (`Papers.arxiv_2011_08357.*`) |
| :--- | :--- | :--- |
| Problem 2.1 (`AbstractCapelliProblem`) | §2, L203–205 | `centerToPolyDiffInvariant_surjective` (`CapelliOperators.lean`) |
| Lemma 2.2 (`HkIrred`) | §2, L219–224 | `harmonicHomog_isHighestWeightOspModule` (`Representation.lean`) |
| Lemma 2.3 (`FischerDecomp`) | §2, L228–236 | `fischer_isInternal`, `superPolyHomog_eq_rSq_of_gt` (`Harmonics.lean`) |
| Decomposition Eq. (2.3) (`Pdecomp`) | §2, L243–245 | `irredSummand_isInternal` (`Representation.lean`) |
| Definition 2.4 (`Capelli Operator`) & Eq. (2.6) (`CapIso`) | §2, L255–261 | `capelliOp`, `capelliBasis`, `polyDiffInvariantEquivDirectSum` (`CapelliOperators.lean`) |
| Theorem 2.6 (`CapEvalThm`) | §2, L278–302 | `capelliEigenvalue_eq_knopSahi`, `capelliEigenvalue_explicit` (`CapelliEigenvalues.lean`) |
| Theorem 2.7 (`MainIntroTheorem`) | §2, L312–317 | `capelliOp_mem_span_basisElemUEA`, `exists_coeffs_capelliOp_eq_sum_basisElemUEA` (`CapelliOperators.lean`) |
| Lemma 3.2 (`prelemma`) & Corollary 3.4 | §3, L347–378 | `card_lambdaSet_eq_card_dualLambdaSet`, `card_lambdaSub_eq_card_dualLambdaSub` (`Combinatorics.lean`) |
| Remark 3.7 (Casimir eigenvalue) | §3, L405–407 | `casimirOp_apply_mem_irredSummand`, `basisElemUEA_apply_mem_irredSummand` (`Representation.lean`) |
| Lemma 3.8 (`LeadingIsMatrx`) & Remark 3.9 | §3, L453–463 | `det_matrixMd_eq_det_matrixMdScalar_mul_monic`, `natDegree_det_matrixMd_of_ne_zero` (`Matrices.lean`) |
| Corollary 3.11 (`NuSubjCorollary`), Lemma 3.12 (`distNudistEll`), Corollary 3.13 (`EllvNotEllvj`) | §3, L474–493 | `nuProj_nuProj`, `ellCoeff_ne_of_ne_of_partSize_eq`, `ellCoeff_ne_ellCoeff_nuProj` (`Combinatorics.lean`) |
| Lemma 3.15 (`StoJ1Lemma`), Lemma 3.16 (`Njlemma`), Theorem 3.17 (`MdScalarThm`) | §3, L515–585 | `symSumS_sub_nuProj`, `det_matrixNj_step`, `det_matrixMdScalar` (`Matrices.lean`) |
| Lemma 4.1 (`FactorLambda`) & Lemma 4.2 (`EllsAdded`) | §4, L604–654 | `dvd_lambdaEntryPolyRat_sub`, `ellCoeff_add_sub_one_mem` (`Determinant.lean`, `Combinatorics.lean`) |
| Lemma 4.4 (`detMatrixds`) & Lemma 4.6 (`SumEquality`) | §4, L668–682, L881–918 | `det_matrixMds`, `dvd_det_matrixMd`, `sum_pairCount_eq_sum_snd` (`Determinant.lean`, `Combinatorics.lean`) |
| Theorem 4.7 (`MainTheorem`) | §4, L922–940 | `det_matrixMd_eq`, `aeval_det_matrixMd_nat_ne_zero` (`Determinant.lean`) |
| Lemma 5.1 (`LapRRel`) | §5, L967–979 | `laplaceOp_rSqOp_pow_apply` (`Harmonics.lean`) |
| Lemma 5.2 (`CapRecursion`) | §5, L981–998 | `capelliOp_recursion` (`CapelliEigenvalues.lean`) |
| Proposition 5.3 (`CapEvalRecursive`) | §5, L1001–1014 | `capelliEigenvalue_recursive` (`CapelliEigenvalues.lean`) |
| Corollary 5.4 (`RecurEvalEq`) | §5, L1018–1037 | `capelliEigenvalue_iterated` (`CapelliEigenvalues.lean`) |
| Lemma 5.5 (`EigenProperties`) | §5, L1041–1058 | `exists_poly_capelliEigenvalue_harmonic` (`CapelliEigenvalues.lean`) |
| Proposition 5.6 (Knop–Sahi harmonic formula) | §5, L1064–1069 | `isKnopSahiPoly_knopSahiHarmPoly`, `eval_knopSahiHarmPoly_div_norm` (`KnopSahi.lean`) |
| Proposition 5.7 (`CapHarmFormula`) | §5, L1073–1078 | `capelliEigenvalue_harmonic_eq_knopSahi`, `capelliEigenvalue_harmonic_explicit` (`CapelliEigenvalues.lean`) |
