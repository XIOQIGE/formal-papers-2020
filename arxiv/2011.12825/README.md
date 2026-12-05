# An Inertial Tseng's Extragradient Method for Solving Multi-Valued Variational Inequalities with One Projection

Lean 4 formalization of `arXiv:2011.12825v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below document compiled-statement discrepancies in Changjie Fang, Ruirui Zhang, and
Shenglan Chen, *An inertial Tseng's extragradient method for solving multi-valued variational
inequalities with one projection* (`arXiv:2011.12825v1`, `An_inertial_Tseng_method.tex`), together
with the corresponding counterexamples and amended statements in Lean 4.

### 1. Positivity of $\mu$ in Proposition 2.1 (lines 171–175)

- **Source statement**: Proposition 2.1 (citing Li and He, 2009) states that
  $x \in C$ and $w \in A(x)$ solve $\mathrm{MVI}(A, C)$ (1.1) if and only if
  $r_\mu(x, w) := x - P_C(x - \mu w) = 0$, without specifying $\mu > 0$ (which is stated explicitly
  in Li and He, 2009 and in the immediately following Proposition 2.2, line 176).
- **Discrepancy and counterexample**: When $\mu \le 0$, $r_\mu(x, w) = 0$ does not imply that
  $(x, w)$ solves $\mathrm{MVI}(A, C)$. On `EuclideanSpace ℝ (Fin 1)` with convex constraint
  $g(z) = \max(-z_0, z_0 - 1)$, $C = \{z \mid g(z) \le 0\} = [0, 1]$, and the constant continuous
  monotone compact-convex-valued operator $A(z) = \{e_0\}$ (with nonempty solution set $S = \{0\}$
  satisfying Eq. (2.2)), the pair $x = e_0 \in C$, $w = e_0 \in A(e_0)$ satisfies
  $r_\mu(e_0, e_0) = 0$ for every $\mu \le 0$ while $\langle e_0, 0 - e_0 \rangle = -1 < 0$; see
  `Papers.«arxiv_2011_12825».projResidual_nonpos_counterexample` in `Preliminaries.lean`.
- **Formalized statement**: `Papers.«arxiv_2011_12825».isMVISolutionPair_iff_projResidual_eq_zero` proves the
  equivalence under `0 < μ`.

### 2. Slater Strict Feasibility in Procedure A and Propositions 3.1–3.2 (lines 215–228)

- **Source statement**: Section 2 (lines 122–125) introduces $C:= \{x \in \mathbb{R}^n \mid g(x)
  \le 0\}$ for a convex function $g : \mathbb{R}^n \to \mathbb{R}$, and Section 3 states Procedure A
  (with a minor typographical `-` in place of `= y_n -` in Step 1 on line 217:
  $y_{n+1} = y_n - 2 g(y_n) \frac{w_n}{\|w_n\|^2}$), Proposition 3.1 (line 223,
  citing Kulikov and Fazylov, 1984: *"The number of iterations in Procedure A is finite"*), and
  Proposition 3.2 (lines 225–228, citing Konnov, 1998: $\|R(x) - y\| \le \|x - y\|$
  for all $y \in C$ and $R(x) \in C$), without stating Slater's strict feasibility condition
  $\exists z_0 \in \mathbb{R}^n,\; g(z_0) < 0$ assumed in both Kulikov and Fazylov (1984) and
  Konnov (1998).
- **Discrepancy and counterexample**: Without $\exists z_0,\; g(z_0) < 0$, Procedure A need not
  terminate in finitely many steps even when $g$ is globally convex, $C = \{x \mid g(x) \le 0\}$ is
  nonempty, closed, and convex, and $A$ is continuous and monotone with nonempty compact convex
  values and nonempty solution set $S$ satisfying Eq. (2.2). On `EuclideanSpace ℝ (Fin 1)`
  with $g(x) = |x_0|$ ($C = \{0\}$) and $A(x) = \{0\}$ ($S = \{0\}$), starting Procedure A at
  $e_0 = (1)$ produces the period-2 sequence $y_{2k} = e_0$, $y_{2k+1} = -e_0$, which never enters
  $C$; see `Papers.«arxiv_2011_12825».procedureA_not_terminating_without_slater` in `ProcedureA.lean`.
- **Formalized statements**: `Papers.«arxiv_2011_12825».IsProcedureASeq.exists_mem_sublevelSet`,
  `Papers.«arxiv_2011_12825».exists_procedureAIter_mem_sublevelSet`, and
  `Papers.«arxiv_2011_12825».procedureA_mem_and_norm_sub_le` prove finite termination and the Konnov Fejér
  properties under explicit Slater strict feasibility `∃ z₀ : E, g z₀ < 0` (while
  `Papers.«arxiv_2011_12825».norm_procedureA_sub_le` holds unconditionally for all convex $g$). For closed
  convex sets with empty interior (such as Example 4.2), Algorithm 3.1 and Theorem 3.1 are also
  formalized with $R = P_C$ (`Papers.«arxiv_2011_12825».IsInertialTsengProjRun`,
  `Papers.«arxiv_2011_12825».inertialTsengProjSeq`).

### 3. Lower Hemicontinuity in Lemma 3.1 (linesearch well-definedness, lines 258–288)

- **Source statement**: The unlabelled first lemma of Section 3 (compiled as Lemma 3.1, line 258)
  states: *"Suppose that the assumption (2.2) holds, then for any $\gamma \in (0, 1)$ and
  $x_n \in C$, the linesearch procedure in Algorithm 3.1 is well defined."* Its proof (lines 273 and
  286) invokes lower semicontinuity and continuity of $A$ (introduced later in Theorem 3.1,
  line 522) together with $\mu \in (0, 1)$ from Algorithm 3.1, while making no use
  of Eq. (2.2).
- **Discrepancy and counterexample**: Under Eq. (2.2) alone (without lower hemicontinuity of
  $A$ on $C$), the backtracking linesearch need not terminate. On `EuclideanSpace ℝ (Fin 1)` with
  $g(z) = \max(-z_0, z_0 - 1)$ (satisfying Slater's condition at $z_0 = 1/2$), $C = [0, 1]$, and
  $A(z) = \{0\}$ for $z_0 < 1$ and $A(z) = \{e_0\}$ for $z_0 \ge 1$, the mapping $A$ is monotone on
  $C$ (hence pseudomonotone and satisfying Eq. (2.2)) with nonempty compact convex values
  and nonempty solution set $S = [0, 1)$, yet at $w_n = x_n = e_0 \in C$, $u_n = e_0 \in A(e_0)$,
  and $\mu = \gamma = 1/2$, every $m \ge 0$ yields $P_C(w_n - \gamma^m u_n) = 1 - 2^{-m} < 1$ and
  $\nu = 0$, so $\gamma^m \|u_n - \nu\| = 2^{-m} > \frac{1}{2} \cdot 2^{-m} = \mu \|r_{\gamma^m}(w_n, u_n)\|$;
  see `Papers.«arxiv_2011_12825».linesearch_not_terminating_without_lhc` in `Linesearch.lean`.
- **Formalized statement**: `Papers.«arxiv_2011_12825».exists_isMinimalLinesearchStep_of_lowerHemicontinuousOn`
  proves finite termination for all $\mu > 0$ and $\gamma \in (0, 1)$ assuming `LowerHemicontinuousOn A C`
  and nonempty values on $C$ (with specializations to `IsSetValuedContinuousOn A C` and
  `IsSetValuedContinuous A`).

### 4. Empirical Inertial Parameter Choices in Section 4 (Example 4.1, Example 4.2, lines 597 & 633)

- **Source text**: In Section 4, after Example 4.1 (line 597) and Example 4.2
  (line 633), the numerical experiments select $(\mu, \gamma, \alpha) =
  (0.98, 0.91, 0.03)$ and $(\mu, \gamma, \alpha) = (0.14, 0.10, 0.72)$ respectively (alongside minor
  domain/codomain notation typos $A : K \to 2^{\mathbb{R}^2}$ on lines 592 and 628, where Example 4.2
  has $n = 4$). In addition, Example 4.1 satisfies the standing Minty solution property Eq.
  (2.2) (`Papers.«arxiv_2011_12825».hasMintySolutionProperty_example41Op`) and all hypotheses of
  Theorem 3.1, though $A$ itself is not pseudomonotone on $C = [0, 10]^2$
  (`Papers.«arxiv_2011_12825».not_isSetPseudomonotoneOn_example41Op`).
- **Parameter comparison and admissible bounds**: While testing larger inertial factors $\alpha \in
  (0, 1)$ is common in numerical experiments, the values $\alpha = 0.03$ (at $\mu = 0.98$, where
  $1 - \frac{4}{\sqrt{8\tau + 1} + 3} \approx 0.00981$) and $\alpha = 0.72$ (at $\mu = 0.14$, where
  $1 - \frac{4}{\sqrt{8\tau + 1} + 3} \approx 0.2923 < 1/3$) exceed the sufficient Lyapunov bound
  Eq. (3.12) of Lemma 3.4; see
  `Papers.«arxiv_2011_12825».not_example41Alpha_lt_inertialThreshold` and
  `Papers.«arxiv_2011_12825».not_example42Alpha_lt_inertialThreshold` in `Examples.lean`. Positive inertial
  parameters strictly satisfying Eq. (3.12) ($\alpha = 0.009$ at $\mu = 0.98$ and
  $\alpha = 0.29$ at $\mu = 0.14$) are verified in
  `Papers.«arxiv_2011_12825».example41AdmissibleAlpha_lt_inertialThreshold` and
  `Papers.«arxiv_2011_12825».example42AdmissibleAlpha_lt_inertialThreshold`, yielding unconditional global
  strong convergence on both benchmark examples
  (`Papers.«arxiv_2011_12825».tendsto_inertialTsengProcedureASeq_example41`,
  `Papers.«arxiv_2011_12825».exists_tendsto_inertialTsengProjSeq_example42`).

## Source & Attribution

- **Title**: *An inertial Tseng's extragradient method for solving multi-valued variational inequalities with one projection*
- **Authors**: Changjie Fang, Ruirui Zhang, Shenglan Chen
- **Copyright**: Copyright © 2020 Changjie Fang, Ruirui Zhang, and Shenglan Chen (retained under Creative Commons Attribution 4.0 International)
- **Source**: https://arxiv.org/abs/2011.12825 (`arXiv:2011.12825v1`, 25 November 2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2011.12825/` and `Papers/arxiv-2011.12825.lean`, together with `README.md`, constitute an AI-generated Lean 4 formalization adapted from `arXiv:2011.12825v1`. Mathematical definitions, statements, and proofs from the preprint have been translated and formalized in Lean 4, with routine formalization hypotheses and minor statement discrepancies documented in `## Formalization Notes`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, procedures, propositions, lemmas, theorems,
and benchmark problem instances in Sections 1–4 of `arXiv:2011.12825v1` in Lean with standard
axioms (zero custom or external axioms and zero unproven conjecture hypotheses):

- **Hilbert and Euclidean generality**: Hilbert-space results (variational inequality definitions,
  metric projections, projected residual characterizations and step-size scaling bounds, affine norm
  identities, the Alvarez–Attouch inertial scalar recurrence, Opial's weak convergence principle,
  Armijo–Tseng backtracking termination under lower hemicontinuity, Tseng extragradient contraction,
  and Lyapunov asymptotic regularity) are proved on general real inner product and complete real
  inner product spaces `E`. Results relying on Bolzano–Weierstrass norm compactness or subgradient
  local boundedness (Kulikov–Fazylov finite termination of Procedure A under Slater's condition and
  strong global convergence of Algorithm 3.1) are proved on finite-dimensional real inner product
  spaces (and proper real inner product spaces for metric-projection runs), specializing directly to
  `EuclideanSpace ℝ (Fin n)`.
- **Feasibility retractions**: Because Procedure A requires Slater's strict feasibility condition
  $\exists z_0,\; g(z_0) < 0$ for finite termination whereas general nonempty closed convex sets
  (such as the affine-constrained feasible set in Example 4.2) may have empty interior, Section 3's
  algorithm and convergence theory are formalized for both concrete realizations: `procedureA g` on
  `sublevelSet g` under Slater's condition and `Metric.nearestPointProj C` on arbitrary nonempty
  closed convex sets `C`.
- **Numerical tables and figures**: In Section 4, both multi-valued benchmark problems (Example 4.1
  on `EuclideanSpace ℝ (Fin 2)` and Example 4.2 on `EuclideanSpace ℝ (Fin 4)`), their structural and
  monotonicity properties, exact solution sets, inertial-parameter bounds, and end-to-end global
  strong convergence from arbitrary initial points are proved formally; the empirical MATLAB CPU
  timings and iteration counts in Tables 1–2 and Figures 1–2 are numerical experiments rather than
  formal theorems.

## Section-to-Module Mapping

| Paper Section (`arXiv:2011.12825v1`) | Lean Module | Key Declarations (`namespace Papers.«arxiv_2011_12825»`) |
|:--- |:--- |:--- |
| Section 1 (Eq. (1.1)) & Section 2 (Lemma 2.1, Propositions 2.1–2.2, Lemmas 2.2–2.4) | `Papers/arxiv_2011_12825/Preliminaries.lean` | `IsMVISolutionPair`, `IsMVISolution`, `mviSolutionSet`, `IsSetValuedContinuous`, `sublevelSet`, `convexSubdiff`, `IsSetMonotoneOn`, `IsSetPseudomonotoneOn`, `HasMintySolutionProperty`, `projResidual`, `isMVISolutionPair_iff_projResidual_eq_zero`, `projResidual_norm_bounds`, `norm_smul_add_one_sub_smul_sq`, `summable_posPart_sub_and_exists_tendsto_of_inertial_rec`, `exists_mem_and_tendsto_toWeakSpace_of_forall_norm_tendsto`, `exists_mem_and_tendsto_of_forall_norm_tendsto` |
| Section 3, Procedure A & Propositions 3.1–3.2 | `Papers/arxiv_2011_12825/ProcedureA.lean` | `procedureAStep`, `IsProcedureASeq`, `procedureAIter`, `procedureA`, `IsProcedureASeq.exists_mem_sublevelSet`, `exists_procedureAIter_mem_sublevelSet`, `procedureA_mem_sublevelSet`, `norm_procedureA_sub_le`, `procedureA_mem_and_norm_sub_le` |
| Section 3, Algorithm 3.1 Step 3–4, Lemma 3.1 (linesearch), Lemma 3.2 | `Papers/arxiv_2011_12825/Linesearch.lean` | `IsLinesearchCandidate`, `IsMinimalLinesearchStep`, `linesearchExponent`, `linesearchStep`, `linesearchCert`, `exists_isMinimalLinesearchStep_of_lowerHemicontinuousOn`, `mem_mviSolutionSet_of_projResidual_linesearch_eq_zero`, `tsengExtragradStep`, `norm_tsengExtragradStep_sub_sq_le` |
| Section 3, Algorithm 3.1, Lemma 3.3, Lemma 3.4, Theorem 3.1 | `Papers/arxiv_2011_12825/Convergence.lean` | `inertialThreshold`, `IsInertialTsengProcedureARun`, `inertialTsengProcedureASeq`, `IsInertialTsengProjRun`, `inertialTsengProjSeq`, `IsInertialTsengProcedureARun.norm_sub_sq_le`, `IsInertialTsengProcedureARun.exists_tendsto_norm_sub_and_tendsto_extrapolated`, `IsInertialTsengProcedureARun.exists_mem_mviSolutionSet_and_tendsto`, `exists_mem_mviSolutionSet_and_tendsto_inertialTsengProcedureASeq`, `exists_mem_mviSolutionSet_and_tendsto_inertialTsengProjSeq_of_pseudomonotone` |
| Section 4, Examples 4.1 & 4.2 | `Papers/arxiv_2011_12825/Examples.lean` | `example41Set`, `example41SublevelFun`, `example41Op`, `mviSolutionSet_example41Op`, `hasMintySolutionProperty_example41Op`, `example42Set`, `example42SublevelFun`, `example42Op`, `isSetPseudomonotoneOn_example42Op`, `mviSolutionSet_example42Op`, `tendsto_inertialTsengProcedureASeq_example41`, `exists_tendsto_inertialTsengProjSeq_example42` |
| Umbrella re-export | `Papers/arxiv_2011_12825.lean` | Re-exports all five modules above |
