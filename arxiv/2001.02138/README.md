# Formalization of Nguyễn Sum, *A note on the action of the primitive Milnor operations on the Dickson invariants* (`arXiv:2001.02138v5`)

## Source & Attribution

- **Title**: *A note on the action of the primitive Milnor operations on the Dickson invariants*
- **Author(s)**: Nguyen Sum (Nguyễn Sum)
- **Copyright**: Copyright © 2020 Nguyen Sum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.02138 (`arXiv:2001.02138v5`); arXiv math.AT (submitted 2020-01-07, updated 2024-01-23)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the entire mathematical content of `arXiv:2001.02138v5` for an arbitrary prime $p$ under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all definitions and theorems stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`MvPolynomial (Fin n) (ZMod p)`, `Matrix.GeneralLinearGroup (Fin n) (ZMod p)`, `FixedPoints.subalgebra`, `MvPowerSeries`, `Derivation`, `MvPolynomial.mooreDetPoly`, and `MvPolynomial.dicksonInvariant`).

- **Milnor's dual Hopf coalgebra and the mod-$p$ Steenrod algebra $\mathcal{A}(p)$**: Constructs $\mathcal{A}(p)_* = \Lambda(\tau_0, \tau_1, \dots) \otimes \mathbb{F}_p[\xi_1, \xi_2, \dots]$ with Milnor's coproduct and counit, proves coassociativity and counitality, constructs the graded dual algebra $\mathcal{A}(p)$, defines the Milnor operations $St^R$, Steenrod powers $P^k$ / squares $Sq^k$, primitive operations $St^{\Delta_i}$, and Bockstein $\beta$, and establishes the left $\mathcal{A}(p)$-module action on $P_n = \mathbb{F}_p[x_1, \dots, x_n]$ and $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$.
- **Dickson invariants and bracket determinants**: Defines $[e_0, \dots, e_{n-1}]$, $L_n$, $L_{n, s}$, and $Q_{n, s} = L_{n, s} / L_n$, identifies $Q_{n, s}$ with `MvPolynomial.dicksonInvariant` and $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$ with $\mathbb{F}_p[Q_{n, 0}, \dots, Q_{n, n-1}]$ (Theorem 2.1), proves Sum's row-addition recurrence (Proposition 2.4), and develops the recurrences and explicit expansions of $P_{n, i, s} = -[0, \dots, \widehat{s - 1}, \dots, n - 1, i - 1] / L_n$ and $R_{n, i} = [0, 1, \dots, n - 2, i - 1] / L_n$.
- **Main theorem and corollaries**: Proves Sum's main formula for $St^{\Delta_i}(Q_{n, s})$ for all primes $p$, $0 \le s < n$, and $i \ge 1$ (Theorem 2.2), deduces the Smith–Switzer–Wilkerson formula for $1 \le i \le n$ (Proposition 2.3), Sum's bracket formula (Theorem 2.5), and Corollaries 2.6, 2.7, and 2.8 verbatim.

## Module Inventory & Paper-to-Lean Mapping

| Paper reference (`arXiv:2001.02138v5`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| §1: Grading of $P_n = \mathbb{F}_p[x_1, \dots, x_n]$ ($\dim x_j = 1$ for $p=2$, $2$ for $p>2$) | `polyVarDeg`, `MilnorSeq`, `milnorSeqDeg` | [`DualSteenrod.lean`](Papers/arxiv_2001_02138/DualSteenrod.lean) |
| §1: Dual Steenrod algebra $\mathcal{A}(p)_*$, Milnor coproduct $\psi$, counit $\varepsilon$ | `ExtAlg`, `DualSteenrodCoalg`, `milnorCoprod`, `milnorCounit`, `milnorCoprod_coassoc` | [`DualSteenrod.lean`](Papers/arxiv_2001_02138/DualSteenrod.lean) |
| §1: Graded dual Milnor basis and coproduct structure constants | `MilnorBasisIdx`, `dualBasisElem`, `milnorCoprodCoeff` | [`SteenrodCoproduct.lean`](Papers/arxiv_2001_02138/SteenrodCoproduct.lean) |
| §1: Mod-$p$ Steenrod algebra $\mathcal{A}(p)$, $St^R$, $P^k$, $Sq^k$, $St^{\Delta_i}$, $\beta$ | `SteenrodAlgebra`, `stMilnor`, `steenrodP`, `steenrodSq`, `stPrimitive`, `bocksteinOp`, `bocksteinOp_sq_eq_zero` | [`SteenrodAlgebra.lean`](Papers/arxiv_2001_02138/SteenrodAlgebra.lean) |
| §1: Action of $\mathcal{A}(p)$ on $P_n$, Cartan formula, $\mathrm{GL}_n(\mathbb{F}_p)$-equivariance, inherited action on $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$ | `stMilnorAction`, `steenrodPAction`, `steenrodPAction_unique`, `stPrimitiveAction`, `stPrimitiveDerivation`, `generalLinearGroup_smul_stMilnorAction`, `stPrimitiveFixedPointsAction` | [`SteenrodAction.lean`](Papers/arxiv_2001_02138/SteenrodAction.lean) |
| §2: Bracket determinants $[e_0, \dots, e_{n-1}]$, $L_n$, $L_{n, s}$, $Q_{n, s} = L_{n, s}/L_n$, $Q_{n, 0} = L_n^{p-1}$ | `dicksonBracket`, `dicksonL`, `dicksonLSub`, `dicksonL_dvd_dicksonBracket`, `dicksonQuot`, `dicksonQ`, `dicksonQ_zero` | [`DicksonBrackets.lean`](Papers/arxiv_2001_02138/DicksonBrackets.lean) |
| §2, Theorem 2.1 (Dickson): $P_n^{\mathrm{GL}_n(\mathbb{F}_p)} = \mathbb{F}_p[Q_{n, 0}, \dots, Q_{n, n-1}]$ | `dicksonQ_eq_dicksonInvariant`, `generalLinear_fixedPoints_eq_adjoin_dicksonQ`, `algebraicIndependent_dicksonQ`, `dicksonInvariantAlgEquiv` | [`DicksonBrackets.lean`](Papers/arxiv_2001_02138/DicksonBrackets.lean) |
| §2, Theorem 2.2: $St^{\Delta_i}(Q_{n, s}) = (-1)^n Q_{n, 0}(P_{n, i, s}^p + R_{n, i}^p Q_{n, s})$ | `stPrimitiveAction_dicksonQ`, `stPrimitiveAction_dicksonQ_two`, `stPrimitiveFixedPointsAction_dicksonQ` | [`MainResult.lean`](Papers/arxiv_2001_02138/MainResult.lean) |
| §2, Proposition 2.3 (Smith–Switzer–Wilkerson): $St^{\Delta_i}(Q_{n, s})$ for $1 \le i \le n$ | `stPrimitiveAction_dicksonQ_of_le_vars` | [`MainResult.lean`](Papers/arxiv_2001_02138/MainResult.lean) |
| §2, Proposition 2.4 (Sum): $[e_0, \dots, e_{n-1} + n] = \sum_{s=0}^{n-1} (-1)^{n+s-1} [e_0, \dots, e_{n-1} + s] Q_{n, s}^{p^{e_{n-1}}}$ | `dicksonBracket_update_add`, `dicksonBracket_snoc_add_succ`, `dicksonBracket_update_last_add` | [`DicksonBrackets.lean`](Papers/arxiv_2001_02138/DicksonBrackets.lean) |
| §2, Theorem 2.5 (Sum): $St^{\Delta_i}(Q_{n, s}) = (-1)^n [0, 1, \dots, \hat{s}, \dots, n - 1, i] L_n^{p - 2}$ | `stPrimitiveAction_dicksonQ_eq_bracket` | [`MainResult.lean`](Papers/arxiv_2001_02138/MainResult.lean) |
| §2, Corollary 2.6: Explicit formulas for $St^{\Delta_{n+1}}(Q_{n, s})$ and $St^{\Delta_{n+2}}(Q_{n, s})$ | `stPrimitiveAction_dicksonQ_add_one`, `stPrimitiveAction_dicksonQ_add_two` | [`MainResult.lean`](Papers/arxiv_2001_02138/MainResult.lean) |
| §2, Corollary 2.7: Explicit formula for $St^{\Delta_{n+3}}(Q_{n, s})$ via $P_{n, n+3, s}$ and $R_{n, n+3}$ | `dicksonP_add_three`, `dicksonR_add_three`, `stPrimitiveAction_dicksonQ_add_three`, `stPrimitiveAction_dicksonQ_add_three_two` | [`DicksonBrackets.lean`](Papers/arxiv_2001_02138/DicksonBrackets.lean), [`MainResult.lean`](Papers/arxiv_2001_02138/MainResult.lean) |
| §2, Corollary 2.8: $St^{\Delta_i}(Q_{n, 0}^{p-1} Q_{n, s}) = (-1)^n Q_{n, 0}^p P_{n, i, s}^p \in \ker(St^{\Delta_i})$ | `stPrimitiveAction_dicksonQ_zero_pow_mul`, `stPrimitiveAction_dicksonQ_zero_pow_mul_two`, `stPrimitiveAction_dicksonQ_zero_pow_mul_mem_ker` | [`MainResult.lean`](Papers/arxiv_2001_02138/MainResult.lean) |
