# The $H$ and $J$ Functional in the Theory of Complete Exponential Sums (`arXiv:2012.08211v1`)

Lean 4 formalization of James Wright, *"The $H$ and $J$ functional in the theory of complete exponential sums"* (`arXiv:2012.08211v1`, compiled LaTeX in `main.tex`, lines 1–2544 through `\end{document}`).

## Scope & Verification Status

- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2012_08211` and are re-exported from [`Papers/arxiv-2012.08211.lean`](Papers/arxiv_2012_08211/).
- **Canonical carriers**: Built directly on `ℚ_[p]` (`Padic`), `ℤ_[p]` (`PadicInt`), `PadicAlgCl p`, `Polynomial`/`MvPolynomial` with `Polynomial.hasseDeriv` and `MvPolynomial.hasseDeriv`, `TauCeti.localAddHaar ℚ_[p]` (Haar measure on `ℚ_[p]` and its product `Measure.pi` on `Fin n → ℚ_[p]`), `ZMod.stdAddChar`, and the unconditional Weil bound `ZMod.norm_sum_stdAddChar_polyDiv_le`.
- **Source scope & formalization notes**: Every formalizable compiled result in `main.tex` (Sections 1–16, lines 1–2544) is formalized. Text inside `\begin{comment}...\end{comment}` blocks and post-`\end{document}` draft material (lines 2545–2830) is excluded, as are the expository archimedean remarks in Section 5 (`Comparing to the euclidean case`, lines 574–617) and the heuristic three-root illustration in Section 1 (lines 222–231). Four verified discrepancies between the stated and provable formulations in `arXiv:2012.08211v1`—together with compiling Lean counterexamples and amended statements—are documented in `## Formalization Notes`. In addition:
  - In Theorem 1.1 (`completeExpSum_lower_bound`), the sharpened lower bound $(1/4)\min(1, J_{a p^{-m} f}^{-1}) \le |S_m(a f_c)|$ is stated under the Section 6 proof hypothesis $\exists k \in \mathbb{Z},\; J_{p^{-m} f} = p^k$ (`main.tex` L661 & L683).
  - Extended $\min(1, x^{-1})$ is uniformly represented without division-by-zero artifacts as `(max 1 x)⁻¹` (which equals `1` whenever `x ≤ 1`, including `x = 0`).

## Module Structure & Source Map

| Module | Source sections / results (`main.tex`) | Headline declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2012_08211/Basic.lean) | Sec. 1–2 (Introduction, Notation) | `padicAddChar`, `completeExpSum`, `univarH`, `univarJ`, `univarHInf`, `univarJInf`, `univarOscInt`, `univarOscIntFull`, `completeExpSum_eq_univarOscIntFull`, `univarHInf_eq_sInf_int`, `univarJInf_eq_sInf_int`, `integral_padicAddChar_mul_padicIntSet`, `integral_norm_rpow_neg_half_le_four` |
| [`MvBasic.lean`](Papers/arxiv_2012_08211/MvBasic.lean) | Sec. 1–2 (several variables) | `padicProdMeasure`, `padicIntBox`, `padicBoxBall`, `SL_n(ℤ)` measure invariance, `mvH`, `mvJ`, `mvHInf`, `mvJInf`, `congruenceCount`, `mvOscInt`, `mvOscIntFull` |
| [`GaussNormHensel.lean`](Papers/arxiv_2012_08211/GaussNormHensel.lean) | Sec. 8 & 16 (Lemma 8.3 and its proof) | `padicGaussNorm`, `padicGaussNormPlus`, `exists_root_of_higher_hensel`, `exists_eval_eq_zero_of_higher_hensel` |
| [`SublevelStructure.lean`](Papers/arxiv_2012_08211/SublevelStructure.lean) | Sec. 8 & 15 (Proposition 8.1 and its proof) | `exists_deriv_root_of_sublevel_general`, `exists_deriv_root_of_sublevel_of_lt_prime`, `exists_deriv_root_le_k_of_sublevel_of_lt_prime`, `not_exists_deriv_root_le_k_sublevel_five`, `not_exists_deriv_root_exact_radius_two` |
| [`SublevelMeasure.lean`](Papers/arxiv_2012_08211/SublevelMeasure.lean) | Sec. 8 (Corollary 8.2, Remark) & Weil bound | `sublevel_subset_biUnion_balls_general`, `sublevel_subset_biUnion_balls_of_lt_prime`, `measure_sublevel_le`, `measure_sublevel_scale_invariant`, `measure_sublevel_real_thresholds`, `norm_sum_stdAddChar_poly_le`, `norm_sum_exp_intPoly_mod_prime_le` |
| [`HomogeneousPoly.lean`](Papers/arxiv_2012_08211/HomogeneousPoly.lean) | Sec. 3 (Lemma 3.1, eq. (12)) | `exists_int_unit_dirPow_basis`, `exists_padic_unit_dirPow_basis`, `exists_universal_dir_hasseDeriv_decomp` |
| [`CongruenceBounds.lean`](Papers/arxiv_2012_08211/CongruenceBounds.lean) | Sec. 1, 4 & 9 (Proposition 1.6) | `exists_mvSublevel_bound`, `congruence_n1_lower_bound`, `congruence_n1_lower_bound_intVal`, `congruence_bound_several`, `congruence_bound_univar` |
| [`SeveralVariables.lean`](Papers/arxiv_2012_08211/SeveralVariables.lean) | Sec. 1 & 10 (Lemmas 10.1–10.2, Theorem 1.5 + Remark) | `mvOscInt_bound`, `mvOscIntFull_bound`, `univarOscInt_bound_mul_p` |
| [`PhongStein.lean`](Papers/arxiv_2012_08211/PhongStein.lean) | Sec. 7 (Proof of Proposition 1.3, Steps 1 & 2) | `phongSteinBound`, `phongStein_first_step`, `inv_univarHInf_le_phongSteinBound`, `phongStein_second_step`, `zpow_neg_add_half_le_phongSteinBound`, `phongSteinBound_le_loxtonVaughan`, `phongSteinBound_zpow_neg_smul_le_loxtonVaughan` |
| [`UnivariateFirst.lean`](Papers/arxiv_2012_08211/UnivariateFirst.lean) | Sec. 11–12 (Proof of Theorem 1.2, parts 1–2) | `univar_ball_constancy`, `univar_ball_integral_zero_of_lt`, `univar_oscInt_reduction_to_sStar`, `univarFStar`, `univar_oscInt_reduction_to_FStar`, `univarFStar_deriv_one_two`, `univarFStar_hasseDeriv_le`, `univarFStar_hasseDeriv_const_on_ball` |
| [`UnivariateCluster.lean`](Papers/arxiv_2012_08211/UnivariateCluster.lean) | Sec. 13 (Cluster covering) | `univarFStarReps`, `univarClusters`, `univarFStar_eq_biUnion_balls`, `univarFStarReps_eq_image_clusters`, `card_univarClusters_le` |
| [`UnivariateShift.lean`](Papers/arxiv_2012_08211/UnivariateShift.lean) | Sec. 14 (Final push, Claim 1) | `shiftedPoly`, `univarFStar_shiftedPoly`, `section14_claim1` |
| [`UnivariateClaim2.lean`](Papers/arxiv_2012_08211/UnivariateClaim2.lean) | Sec. 14 (Final push, Claim 2) | `section14_claim2` |
| [`UnivariatePush.lean`](Papers/arxiv_2012_08211/UnivariatePush.lean) | Sec. 14 (Final push, mod-$p$ push) | `shiftedModPoly`, `shiftedModPoly_nonconst`, `univarFStar_cluster_approx` |
| [`MainTheorems.lean`](Papers/arxiv_2012_08211/MainTheorems.lean) | Sec. 1 (Theorem 1.2, Proposition 1.3, Corollary 1.4) | `univarOscInt_refined`, `univarOscInt_bound`, `univarOscIntFull_bound_min_one`, `univarOscIntFull_le_phongStein`, `completeExpSum_le_loxtonVaughan` |
| [`ExpSumLower.lean`](Papers/arxiv_2012_08211/ExpSumLower.lean) | Sec. 1 & 6 (Theorem 1.1 and its lower bound) | `univarSublevelSup`, `univarAlpha`, `univarSublevelSup_lower_bound`, `univarAlpha_lower_bound`, `univarAlpha_le_const`, `exists_padic_lower_bound`, `completeExpSum_bound`, `completeExpSum_lower_bound` |
| [`SharpnessAndErrata.lean`](Papers/arxiv_2012_08211/SharpnessAndErrata.lean) | Sec. 1 ($d=1, 2$), Sec. 5 (Sharpness of Theorem 1.2), Formalization notes 2, 3 & 4 | `exists_cubic_sharpness_coeffs`, `section5_cubic_sharpness_claim`, `section5_cubic_oscInt_eval`, `completeExpSum_deg_one`, `norm_completeExpSum_deg_two`, `erratum2_exp_sum_below_counterexample`, `erratum3a_non_pow_H_counterexample`, `erratum3b_FPrime_card_counterexample`, `erratum4_deg_two_linear_counterexample` |

## Formalization Notes

The notes below record verified discrepancies between the compiled LaTeX source of James Wright, *"The $H$ and $J$ functional in the theory of complete exponential sums"* (`arXiv:2012.08211v1`, `main.tex`, lines 1–2544) and the provable statements formalized in `Papers/arxiv-2012.08211/`. Each item is backed by a compiling Lean 4 counterexample proved under standard Lean axioms.

### 1. Proposition 8.1 and Corollary 8.2 (`main.tex` L997–1037, proof in Section 15 L2180–2363)

**Source statement**: Given $Q \in \mathbb{Q}_p[X]$ of degree $d$, $z \in \mathbb{Z}_p$, $L \ge 1$, and $k \ge 1$ with $|Q(z)|_p \le p^{-L}$ and $|Q^{(k)}(z)/k!|_p \ge 1$, Proposition 8.1 asserts that there exists a root $z_* \in \mathbb{Q}_p$ of $Q^{(j)}$ for some $0 \le j \le k$ satisfying $|z - z_*|_p \le p^{-L/k}$, and Corollary 8.2 (eq. (22)) covers the sublevel set by balls of exact radius $p^{-L/k}$ around roots of $Q, Q', \dots, Q^{(d-1)}$.

**Discrepancies**:
1. **Derivative order bound when $\lambda > 1$**: In Section 15 (L2207), when the Gauss norm $\lambda = \max_j |c_j|_p > 1$, the proof replaces $k$ with the maximal-Gauss-norm index $n_* = n$, which can exceed $k$ (up to $d$). In that regime no root of $Q^{(j)}$ for $0 \le j \le k$ need exist at all in $\mathbb{Q}_p$, even with $p > d$.
   - **Verified counterexample** (`SublevelStructure.lean`, `not_exists_deriv_root_le_k_sublevel_five`): over $\mathbb{Q}_5$, $Q(X) = 5^{-10} X^3 + X + 5$ ($\deg Q = 3 < 5$) at $z = 0 \in \mathbb{Z}_5$ with $k = 1$, $L = 1$ satisfies $|Q(0)|_5 = 5^{-1} \le 5^{-1}$ and $|Q'(0)|_5 = 1$, yet neither $Q$ nor $Q'$ has a root anywhere in $\mathbb{Q}_5$.
2. **Factorial radius loss when $p \le d$**: When $p \le \deg Q$, equating iterated derivatives with Hasse derivatives introduces $p$-adic factorial factors (ignored via the informal remark in Section 15), affecting both Proposition 8.1 and the ball containment (22) in Corollary 8.2.
   - **Verified counterexample** (`SublevelStructure.lean`, `not_exists_deriv_root_exact_radius_two`): over $\mathbb{Q}_2$, $Q(X) = X^2 + 2X + 2$ ($\deg Q = 2 = p$, Gauss norm $\le 1$) at $z = 0 \in \mathbb{Z}_2$ with $k = 2$, $L = 1$ satisfies $|Q(0)|_2 = 2^{-1}$ and $|(Q^{(2)}/2!)(0)|_2 = 1$, yet no iterated derivative $Q^{(j)}$ ($0 \le j \le 2$) vanishes in $\mathbb{Z}_2$ within distance $2^{-1/2}$ of $0$.

**Repair in formalization**:
- In `SublevelStructure.lean`, `exists_deriv_root_of_sublevel_general` covers all primes $p$ with $0 \le j < \deg Q$ and explicit factorial radius factor $|d!|_p^{-2^d}$; `exists_deriv_root_of_sublevel_of_lt_prime` removes the factorial factor when $p > \deg Q$; and `exists_deriv_root_le_k_of_sublevel_of_lt_prime` recovers $0 \le j \le k$ when $p > \deg Q$ and $\lambda \le 1$.
- In `SublevelMeasure.lean`, `sublevel_subset_biUnion_balls_general` and `sublevel_subset_biUnion_balls_of_lt_prime` formalize (22) with the same factorial factor (dropping to $1$ when $p > \deg Q$). The measure estimate (23) (`measure_sublevel_le`) and its scale-invariant Remark (24) (`measure_sublevel_scale_invariant`, `measure_sublevel_real_thresholds`) hold unconditionally for all primes $p$, with the factorial factor absorbed into the degree-only constant `sublevelConst d`.

### 2. Theorem 1.1, eq. (2) (`main.tex` L97–100 and L695)

**Source statement**: For $f \in \mathbb{Z}[X]$ of degree $d \ge 1$ and $p > d$, there exist integers $a, c \in \mathbb{Z}$ such that
$$(0.25)\, p^{-1} \min(1, J_{a p^{-m} f}^{-1}) < |S_m(a f_c)| \le C_d \min(1, p^{-m} J_{a p^{-m} f}^{-1}),$$
with the extra factor $p^{-m}$ also appearing on the left-hand side of the display at L695.

**Discrepancy**: The upper bound (1) applied to $a f_c$ gives $C_d \min(1, J_{a p^{-m} f}^{-1})$, without an extra factor of $p^{-m}$. With the extra $p^{-m}$ factor on the right-hand side, the upper inequality fails for $f(X) = X^2$ for sufficiently large $m$, for every odd prime $p > 2$, every constant $K \in \mathbb{R}$, and every $a \in \mathbb{Z} \setminus \{0\}$ and $c \in \mathbb{Z}$ (since $|S_m(a(X^2 - cX))| = p^{-(m-k)/2} = \min(1, J_{a p^{-m} f}^{-1})$ when $m \ge k = \operatorname{ord}_p(a)$, which exceeds $K p^{-m} J_{a p^{-m} f}^{-1}$ as $m \to \infty$). In addition, the witnesses $a, c \in \mathbb{Z}$ depend on $p$ and $m$ as well as $f$, and $a \neq 0$ is needed to avoid the degenerate zero-polynomial witness.

- **Verified counterexample** (`SharpnessAndErrata.lean`, `erratum2_exp_sum_below_counterexample`): for every odd prime $p > 2$, every $K \in \mathbb{R}$, every $a \in \mathbb{Z} \setminus \{0\}$, and every $c \in \mathbb{Z}$, there exists $m \in \mathbb{N}$ such that $K p^{-m} \min(1, J_{a p^{-m}(X^2 - cX)}^{-1}) < |S_m(a(X^2 - cX))|$.

**Repair in formalization**: `completeExpSum_lower_bound` (`ExpSumLower.lean`) proves the two-sided bound without the extra $p^{-m}$ factor and with explicit non-degeneracy $a \neq 0$:
$$(1/4)\, p^{-1} \min(1, J_{a p^{-m} f}^{-1}) < |S_m(a f_c)| \le C_d \min(1, J_{a p^{-m} f}^{-1}).$$

### 3. Theorem 1.2, eq. (3) and Section 13 (`main.tex` L143–159, L1855, L1903, L1914–2035)

**Source statements**:
- **(3a)** Theorem 1.2 (L147) and Section 12 (L1855, L1903) assert that when $\epsilon = 1$ in (3), one has $p^s = H = H_P(z_*) = |P'(z_*)|$.
- **(3b)** Section 13 (L1914–2029) partitions the critical set $\mathcal{F} = \mathcal{F}' \cup \mathcal{F}''$ with $\mathcal{F}'' = \{t \in \mathcal{F} : |t|_p \le p^{-s_* + 1}\}$ and asserts (L1968, L2006, L2023) that distinct elements $t, t' \in \mathcal{F}'$ satisfy $|t - t'|_p \ge p^{-s_* + 2}$, concluding $\#\mathcal{F}' \lesssim_d 1$ and hence a single mod-$p$ exponential sum around $0$ in (3).

**Discrepancies**:
- **(3a)** Since $H > 0$ is an arbitrary positive real parameter in $I_P(H)$, $H$ need not be an integer power of $p$ even when $I_P(H) = I_P$ is the Section 5 cubic with $\epsilon = 1$: the exact relation is the bracketing $p^{s-1} < H \le p^s = H_P(z_*) = |P'(z_*)|$.
  - **Verified counterexample** (`SharpnessAndErrata.lean`, `erratum3a_non_pow_H_counterexample`): on the Section 5 cubic $P(X) = a X^3 + b X$ ($p > 3$, $r \ge 1$, $3 a_0 s^2 + b_0 \not\equiv 0 \pmod p$), the threshold $H = p^{r - 1/4}$ satisfies $p^{r-1} < H \le p^r$, is not an integer power of $p$, and gives $I_P(H) = I_P$.
- **(3b)** Points in $\mathcal{F}$ are balls of radius $p^{-s_*}$, so distinct representatives in $\mathcal{F}'$ are only separated by $|t - t'|_p \ge p^{-s_*+1}$ rather than $p^{-s_*+2}$, and critical clusters of radius $p^{-(s_*-1)}$ can sit at up to $d(d-1)/2$ centers $r_0 \in \mathbb{Z}_p$ away from $0$, each contributing a unimodular phase factor $c_i = \mathrm{e}(P(r_0))$ ($\|c_i\| = 1$).
  - **Verified counterexample** (`SharpnessAndErrata.lean`, `erratum3b_FPrime_card_counterexample`): for every prime $p > 3$ and $r \ge 2$, translating the Section 5 cubic to $z = 1$ via $P(X) = P_0(X - 1) - P_0(-1)$ preserves $P(0) = 0$, $\deg P = 3$, and $\max_{j \ge 2} |c_j|_p > 1$, yet makes the neighborhood around $0$ empty ($\mathcal{F}'' = \emptyset$) while placing $p - 1$ pairwise disjoint $p^{-r}$-balls centered at $1 + p^{r-1} w$ ($1 \le w < p$) inside $\mathcal{F}'$, disproving $\#\mathcal{F}' \lesssim_d 1$.

**Repair in formalization**:
- `UnivariateCluster.lean` (`card_univarClusters_le`) applies Section 13's higher-order Hensel argument to the set `univarClusters P H sStar` of $p^{-(s_*-1)}$-clusters intersecting `univarFStar P H sStar`, proving that at most $d(d-1)/2$ clusters occur.
- `UnivariateShift.lean`, `UnivariateClaim2.lean`, and `UnivariatePush.lean` translate each cluster center $r_0$ to the origin and push each cluster to a mod-$p$ polynomial sum of degree $\le d$ with nonconstant reduction mod $p$ and unimodular phase factor `c` (`‖c‖ = 1`).
- `MainTheorems.lean` (`univarOscInt_refined`) establishes (3) as a sum of $M \le d(d-1)/2$ mod-$p$ exponential sums with unimodular phases `c i` (`‖c i‖ = 1`, with $M = 0$ corresponding to $\epsilon = 0$ and $M \ge 1$ to $\epsilon = 1$), satisfying $p^{s-1} < H \le p^s = H_P(z_*) = |P'(z_*)|$, $J_P(z_*) = |P''(z_*)/2|^{1/2} = p^{s - 1/2}$, and (4). All downstream consequences—(5) (`univarOscInt_bound`), Proposition 1.3 (`univarOscIntFull_le_phongStein`), and Corollary 1.4 (`completeExpSum_le_loxtonVaughan`)—hold verbatim.

### 4. Section 1 Degree-2 Illustration (`main.tex` L110–118)

**Source statement**: For $d = 2$, $p > 2$, and $f(z) = b z^2 + e z \in \mathbb{Z}[X]$ with $b \neq 0$ and $|b|_p = p^{-k}$, the source states $|S_m(f)| = p^{-(m-k)/2}$ if $k \le m$ and $|S_m(f)| = 1$ if $m \le k$, illustrating (2) with $a = 1$ and $c = 0$.

**Discrepancy**: When $p^{\min(m, k)} \nmid e$, the linear term $e z$ does not vanish modulo $p^{\min(m, k)}$ while $b z^2 \equiv 0 \pmod{p^k}$, so averaging over shifts by multiples of $p^{\max(0, m-k)}$ makes $S_m(f) = 0$ by additive character orthogonality, rather than $\min(1, J_{p^{-m} f}^{-1}) > 0$.

- **Verified counterexample** (`SharpnessAndErrata.lean`, `erratum4_deg_two_linear_counterexample`): for every odd prime $p > 2$, $f(X) = p X^2 + X$ ($k = 1 = m$) satisfies $\deg f = 2$, $|p|_p = p^{-1}$, and $J_{p^{-1} f} = 1$ (so $\min(1, J_{p^{-1} f}^{-1}) = 1$), yet $|S_1(f)| = 0$.

**Repair in formalization**: `norm_completeExpSum_deg_two` (`SharpnessAndErrata.lean`) proves the complete exact identity for every odd prime $p > 2$, $m \in \mathbb{N}$, $b \neq 0$, and $e \in \mathbb{Z}$:
$$|S_m(b X^2 + e X)| = \begin{cases} \min(1, J_{p^{-m} f}^{-1}) & \text{if } p^{\min(m, k)} \mid e, \\ 0 & \text{if } p^{\min(m, k)} \nmid e. \end{cases}$$
(Taking $c = e$ and $a = 1$ in (2) kills the linear term and always achieves $|S_m(f_c)| = \min(1, J_{p^{-m} f}^{-1})$.)

## Source & Attribution

- **Title**: *The $H$ and $J$ functional in the theory of complete exponential sums*
- **Author**: James Wright
- **Source**: `arXiv:2012.08211v1` (2020-12-15), <https://arxiv.org/abs/2012.08211v1>
- **Original copyright**: Copyright (c) 2020 James Wright
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties as set forth in the license.
- **Modifications**: This directory is an AI-generated Lean 4 formalization adapting the mathematical statements and proofs of the source paper, with minor statement repairs documented in `## Formalization Notes`. No endorsement by the original author is implied.
