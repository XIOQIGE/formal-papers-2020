# Formalization of "A bijection proof of the Capelli's identity" (`arXiv:2006.10047v1`)

Complete, self-contained Lean 4 formalization of *A bijection proof of the Capelli's identity* by
Rui Xiong (`arXiv:2006.10047v1`), covering all sections (Sections 1--6), combinatorial algorithms,
operator identities, worked examples, concrete joint witnesses, and verified counterexamples for
display typos in the preprint.

## Source & Attribution

- **Title**: A bijection proof of the Capelli's identity
- **Author & Copyright**: Rui Xiong; original paper copyright (c) 2020 Rui Xiong
- **Source**: `arXiv:2006.10047v1` (<https://arxiv.org/abs/2006.10047>), `math.CO` / `math.RT` (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC-BY-4.0`,
  <https://creativecommons.org/licenses/by/4.0/>; legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (see
  Section 5 of the license legal code)
- **Modifications / Adaptation Notice**: Adapted as an AI-generated Lean 4 formalization under
  Apache-2.0 (`Google DeepMind`); mathematical statements and proofs were translated and formalized
  in Lean 4, and no endorsement by the original author is implied

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2006_10047/Config.lean` | Section 2 & Section 4 combinatorics: `CapelliConfig`, stage filtration `inStage` / `inFinal` / `inStageStar`, step map `lambdaStep`, partner preimage `partnerConfig`, fiber decomposition, full composition `lambdaFull`, and the $n = 8$ worked diagram trace `exampleConfig8_trace` |
| `Papers/arxiv_2006_10047/DiffOperators.lean` | Noncommutative column determinants `colDet` / `revColDet`, polynomial differential operator algebra `DiffEnd V R`, normal ordering `normalOrder` ($G(x)H(\partial)$), anti-normal ordering `antiNormalOrder` ($H(\partial)G(x)$), and Weyl commutator identities |
| `Papers/arxiv_2006_10047/CapelliIdentity.lean` | Sections 1 & 3: polarization operators `polarD`, configuration operators `deltaConfig`, **Theorem 1** (`capelli_step_identity`), **Corollary 2** (`capelli_full_fiber_identity`), descending-order identity (`capelli_reversed_identity`), and **Capelli's Identity** (`capelli_identity`) |
| `Papers/arxiv_2006_10047/CapelliCauchyBinet.lean` | Section 4: classical Cauchy--Binet formula (`cauchy_binet_det_mul_transpose`), **Theorem 3** (`capelli_cauchy_binet_identity`, `capelli_cauchy_binet_of_lt`), vanishing for $m > n$ (`capelli_cauchy_binet_eq_zero_of_gt`), and partial-run factorization (`section4_partial_sum_identity`, `section4_prefix_factorization`) |
| `Papers/arxiv_2006_10047/TurnbullIdentity.lean` | Section 5: symmetric polynomial algebra `SymPoly n R`, symmetric polarization operators `turnbullS`, two-factor commutation (`turnbull_two_factor_comm`), sign-reversing involution `turnbullInvolution`, **Lemma 4** (`turnbull_sum_step_lemma`), and **Turnbull's Identity** (`turnbull_identity`) |
| `Papers/arxiv_2006_10047/CayleyIdentity.lean` | Section 6: dual operators `dualD` ($d_{ij} = D_{ji} + n\delta_{ij}$), anti-normal-ordered bijection proof (`dual_capelli_step_identity`, `dual_capelli_identity`), eigenvalue action on $\det(X)^r$ (`polarD_det`, `polarD_det_pow`, `dualD_det_pow`), and the **Cayley Identity** (`cayley_identity`, `cayley_identity_succ`, `cayley_identity_one`) |
| `Papers/arxiv_2006_10047/Counterexamples.lean` | Shared-carrier disproofs of preprint display typos (`not_capelli_cauchy_binet_literal_n_sub_i`, `not_capelli_cauchy_binet_literal_n_sub_m`, `not_turnbull_literal_minus_shift`, `not_turnbull_literal_parenthesis_rhs`), verification of the Section 5 fiberwise failure (`not_turnbull_fiberwise_step`), and unconditional concrete joint witnesses (`witness_configs_nontrivial`, `joint_headline_witnesses`) |

## Paper-to-Lean Theorem Mapping

| Paper Reference | Mathematical Content | Lean Declaration |
| :--- | :--- | :--- |
| Section 1, lines 36--55 & Section 3, line 228 | Classical Capelli's identity $\det(D_{ij} + \delta_{ij}(n - i)) = \det(x_{ij})\det(\partial/\partial x_{ij})$ | `Papers.arxiv_2006_10047.capelli_identity` |
| Section 2, lines 80--84 | Configuration set $\mathcal{C}^1$, fixed-point pointer characterization, and fiber cardinality $\prod_{\sigma(i)=i} i$ | `Papers.arxiv_2006_10047.CapelliConfig.equivFixedAssign`, `Papers.arxiv_2006_10047.CapelliConfig.card_filter_perm` |
| Section 2, lines 107--127 | Filtration $\mathcal{C}^m$, terminal bijection $\mathcal{C} \simeq \mathcal{S}_n$, step map $\Lambda^m : \mathcal{C}^m \to \mathcal{C}^{m+1}$, and exact fiber structure | `Papers.arxiv_2006_10047.CapelliConfig.finalEquivPerm`, `Papers.arxiv_2006_10047.fiber_lambdaStep_of_ge`, `Papers.arxiv_2006_10047.fiber_lambdaStep_of_lt` |
| Section 2, lines 94--102, 130--139 | Worked $n = 8$ chord-diagram example trace | `Papers.arxiv_2006_10047.exampleConfig8_trace` |
| Section 3, line 147 | Normal-ordering map $G(x)H(y) \mapsto G(x)H(\partial/\partial x)$ | `Papers.arxiv_2006_10047.normalOrder_pure_mul` |
| Section 3, **Theorem 1** (lines 162--164) | Fiberwise step identity $(-1)^\sigma \Delta(\sigma, \varphi, m+1) = \sum_{\Lambda^m(\sigma', \varphi')=(\sigma, \varphi)} (-1)^{\sigma'} \Delta(\sigma', \varphi', m)$ | `Papers.arxiv_2006_10047.capelli_step_identity` |
| Section 3, **Corollary 2** (lines 193--196) | Full-run fiber identity $(-1)^\sigma \Delta(\sigma, \varphi, n+1) = \sum_{\Lambda(\sigma', \varphi')=(\sigma, \varphi)} (-1)^{\sigma'} \Delta(\sigma', \varphi', 1)$ | `Papers.arxiv_2006_10047.capelli_full_fiber_identity` |
| Section 3, lines 201--227 | Descending-order summed operator identity before row reversal | `Papers.arxiv_2006_10047.capelli_reversed_identity` |
| Section 4, lines 233--263 | Prefix-fixing filtration $\mathcal{C}^{m+1}_*$ (`lambdaRange_fixes_prefix_iff`), partial sum (`section4_partial_sum_identity`), and normal-ordering factorization (`section4_prefix_factorization`) | `Papers.arxiv_2006_10047.lambdaRange_fixes_prefix_iff`, `Papers.arxiv_2006_10047.section4_partial_sum_identity`, `Papers.arxiv_2006_10047.section4_prefix_factorization` |
| Section 4, **Theorem 3** (lines 266--287) | Capelli--Cauchy--Binet identity (with sharp diagonal shift $m - i$) and classical Cauchy--Binet formula | `Papers.arxiv_2006_10047.capelli_cauchy_binet_identity`, `Papers.arxiv_2006_10047.capelli_cauchy_binet_of_lt`, `Papers.arxiv_2006_10047.cauchy_binet_det_mul_transpose` |
| Section 5, lines 358--359 | Failure of the fiberwise step identity for Turnbull's $\Sigma(\sigma, \varphi, m)$ | `Papers.arxiv_2006_10047.not_turnbull_fiberwise_step` |
| Section 5, lines 371--382 | Two-factor symmetric commutation formula for $S_{st} S_{pq}$ | `Papers.arxiv_2006_10047.turnbull_two_factor_comm` |
| Section 5, **Lemma 4** (lines 363--366) | Summed stage identity $\sum_{\mathcal{C}^{m+1}} (-1)^\sigma \Sigma(\sigma, \varphi, m+1) = \sum_{\mathcal{C}^m} (-1)^{\sigma'} \Sigma(\sigma', \varphi', m)$ via involution $D$ | `Papers.arxiv_2006_10047.turnbull_sum_step_lemma`, `Papers.arxiv_2006_10047.sum_turnbullCrossOp_eq_zero` |
| Section 5, line 344 | Turnbull's identity $\det(S_{ij} + \delta_{ij}(n - i)) = \det(x_{ij})\det((1 + \delta_{jk})\partial/\partial x_{jk})$ | `Papers.arxiv_2006_10047.turnbull_identity` |
| Section 6, lines 477--506 | Dual operators $d_{ij} = D_{ji} + n\delta_{ij}$, anti-normal ordering $H(\partial)G(x)$, dual step identity, and dual Capelli identity $\det(d_{ij} - \delta_{ij}(n - i)) = \det(\partial/\partial x_{ij})\det(x_{ij})$ | `Papers.arxiv_2006_10047.dualD_eq_polarD_add`, `Papers.arxiv_2006_10047.antiNormalOrder_pure_mul`, `Papers.arxiv_2006_10047.dual_capelli_step_identity`, `Papers.arxiv_2006_10047.dual_capelli_identity` |
| Section 6, lines 457, 507--522 | Eigenvalue action on $\det(x_{ij})^r$ and the **Cayley Identity** $\det(\partial/\partial x_{ij})(\det(x_{ij})^s) = s(s+1)\cdots(s+n-1)\det(x_{ij})^{s-1}$ | `Papers.arxiv_2006_10047.polarD_det_pow`, `Papers.arxiv_2006_10047.dualD_det_pow`, `Papers.arxiv_2006_10047.cayley_identity`, `Papers.arxiv_2006_10047.cayley_identity_one` |

## Formalization Notes

### Zero-Indexed Matrix and Filtration Conventions

To align cleanly with Mathlib's `Fin n` and `Matrix (Fin m) (Fin n)`, 1-indexed matrix coordinates
$1 \le i \le m$ in the paper correspond to 0-indexed coordinates `i : Fin m` (`0 ≤ i.val < m`).
Under this translation:
- The 1-indexed diagonal shift $n - i$ ($1 \le i \le n$) equals `n - 1 - i.val` (`0 ≤ i.val < n`),
  ranging from $n - 1$ at the top-left entry `i = 0` down to $0$ at the bottom-right entry
  `i = n - 1`.
- Similarly, the 1-indexed stage $\mathcal{C}^m$ ($1 \le m \le n + 1$) corresponds to
  `CapelliConfig.inStage r` ($0 \le r \le n$, with `r = m - 1`), so `inStage 0` is the full
  configuration set $\mathcal{C}^1$ and `inFinal` (`inStage n`) is $\mathcal{C}^{n+1} = \mathcal{C}$.

### Noncommutative Column Determinant

Following Section 1 (lines 53--55), for any $m \times m$ array `M : Fin m → Fin m → A` in a
(generally noncommutative) ring `A`, `colDet M` is defined as the left-to-right column expansion
$\sum_{\sigma \in \mathcal{S}_m} (-1)^\sigma M_{\sigma(0), 0} \cdots M_{\sigma(m-1), m-1}$, while
`revColDet M` reverses the column multiplication order and satisfies
`revColDet M = colDet (fun i j => M (Fin.rev i) (Fin.rev j))` (`revColDet_eq_colDet_rev`).
Differential operators act concretely as $R$-linear endomorphisms `Module.End R (MvPolynomial V R)`
on multivariate polynomial rings over an arbitrary commutative ring `R`.

### Theorem 3 Diagonal Shift Discrepancy

In Section 4, **Theorem 3** (lines 266--287), the displayed $m \times m$ matrix on the left-hand
side (lines 268--273) contains copy-paste remnants from the $(n - m) \times (n - m)$ block matrix
indexed by $n, \dots, m + 1$ on lines 249--254: it writes $D_{11} + (n - m)$ at entry $(1, 1)$ and
$D_{n, n-1}$ at entry $(1, 2)$ (line 269), $D_{n-1, n-1} + 1$ at entry $(2, 2)$ (line 270), and
$D_{mm}$ at entry $(m, 1)$ together with $D_{1, n-1}$ at entry $(m, 2)$ (line 272). Running the
Section 3 bijection on an $m \times m$ determinant of polarization operators
$D_{ij} = \sum_{k=1}^n x_{ik} \partial/\partial x_{jk}$ over an $m \times n$ variable array
produces the classical Capelli--Cauchy--Binet diagonal shift $\delta_{ij}(m - i)$ in 1-indexed
coordinates (`m - 1 - i.val` in 0-indexed `Fin m`), depending only on the row count $m$ and
independent of the column count $n$.

We prove both directions in Lean:
- `not_capelli_cauchy_binet_literal_n_sub_i` and `not_capelli_cauchy_binet_literal_n_sub_m` in
  `Counterexamples.lean` formally disprove the literal shifts `n - 1 - i.val` and `n - m - i.val`
  for $m < n$ over $\mathbb{Z}$ on the shared carrier `RectDiffOp m n ℤ` (at $m = 1, n = 2$ acting
  on $1 \in \mathbb{Z}[x]$, where $(D_{00} + 1)(1) = 1 \ne 0 = \sum_{k=0}^1 x_{0k}\partial_{0k}(1)$).
- `capelli_cauchy_binet_identity` and `capelli_cauchy_binet_of_lt` in `CapelliCauchyBinet.lean`
  prove the sharp Capelli--Cauchy--Binet identity for all $m, n \in \mathbb{N}$ (and specifically
  $m < n$), plus `capelli_cauchy_binet_eq_zero_of_gt` showing identical vanishing when $m > n$.

### Turnbull Identity Sign and Parenthesis Typos

In Section 5, line 344 displays Turnbull's identity as
$\det(S_{ij} - \delta_{ij}(n - i)) = \det(x_{ij})\det((1 + \delta_{jk}\frac{\partial}{\partial x_{jk}}))$,
which contains two typographical errors relative to the body of Section 5:
1. A minus sign `-` instead of `+` before $\delta_{ij}(n - i)$: line 356 defines
   $\tilde{\Sigma}_{\sigma(i)i} = +1$ for $i = \sigma(i), \varphi(i) < i$, and since there are
   $i - 1$ choices of $\varphi(i) < i$ for each 1-indexed $i \in \{1, \dots, n\}$, summing
   **Lemma 4** produces diagonal shift $+(i - 1)$ in 1-indexed descending order (from $n - 1$ at
   $i = n$ down to $0$ at $i = 1$), hence $+(n - i)$ after index reversal $i \mapsto n + 1 - i$
   (just as in Section 3).
2. A misplaced parenthesis `(1 + \delta_{jk}\partial/\partial x_{jk})` instead of
   `(1 + \delta_{jk})\partial/\partial x_{jk}` (written unambiguously on line 384).

In `Counterexamples.lean`, `not_turnbull_literal_minus_shift` disproves the `-` sign on `SymDiffOp n ℤ`
(at $n = 2$ on $x_{\{1,1\}}$), and `not_turnbull_literal_parenthesis_rhs` disproves the literal
parenthesization (at $n = 1$ on $1$). In `TurnbullIdentity.lean`, `turnbull_identity` proves the
full Turnbull identity over any commutative ring `R`, modeled cleanly on
`SymPoly n R = MvPolynomial (Sym2 (Fin n)) R` so $x_{ij} = x_{ji}$ holds definitionally via
`xSym_symm`.

### Minor Display Typos in Section 3

Three minor typographical slips appear in intermediate motivation displays in Section 3 and do not
affect any theorem statements: line 211 writes $\frac{\partial}{\partial x_{11}}$ twice in row 1
instead of $\frac{\partial}{\partial x_{1n}}$ at entry $(1, n)$; line 220 writes
$+\delta_{\sigma(1)1} 1$ instead of $+\delta_{\sigma(1)1} 0$ (corrected immediately on line 225 as
$D_{11}$); and line 223 writes $D_{n-1, n-1} + 1$ instead of $D_{n-1, n-1} + (n - 2)$. Note also
that lines 569--1013 of `A_bijection_proof_of_the_Capelli_identity.tex` appear after
`\end{document}` and are inactive scratch notes excluded by LaTeX compilation.
