# Efficient Exponential Runge–Kutta Methods of High Order (`arXiv:2009.12714v1`)

Lean 4 (`module` system) formalization of Vu Thai Luan, *"Efficient exponential Runge--Kutta
methods of high order: construction and implementation"*, `arXiv:2009.12714v1` (submitted
2020-09-26; published in *BIT Numerical Mathematics*, Vol. 61, 2021, online 2021-01-18, DOI
`10.1007/s10543-020-00834-z`).

## Source & Attribution

- **Title**: *Efficient exponential Runge--Kutta methods of high order: construction and implementation*
- **Author(s)**: Vu Thai Luan
- **Copyright**: Copyright © 2020 Vu Thai Luan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.12714 (`arXiv:2009.12714v1`, submitted 2020-09-26); arXiv math.NA; published in *BIT Numerical Mathematics* (Vol. 61, 2021, online 2021-01-18), DOI `10.1007/s10543-020-00834-z`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace & axioms**: All declarations live in `namespace Papers.arxiv_2009_12714`, carry zero
  `sorry`s, and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalized mathematical scope**: Covers Sections 1–5 and the exact PDE/discretization setups
  of Section 6 in `Efficient_expRK_revised.tex`: explicit expRK tableaux and `phipmComb`
  evaluations, analytic $C_0$-semigroup discrete parabolic smoothing `(3.5)` via Hankel contour
  integration and Abel summation, Yosida strong-convergence transfer of Table 3.1 stiff order
  conditions (`Cond1`–`Cond16`), local truncation expansion `(3.1)`–`(3.2)`, global convergence
  Theorem 3.1 (`theorem_3_1`, error bound `(3.7)`) up to order 5 with joint non-vacuity on an
  unbounded-growth analytic semigroup (`theorem_3_1_nonvacuous`), `expRK2s2`–`expRK5s8` order
  classifications and counterexamples, the new parallel-stage families `expRK4s6` and `expRK5s10`,
  the §4.2(b) $s = 9$ impossibility proof (`no_expRK5s9_parallel_strong_cond11`, together with
  joint hypothesis non-vacuity `no_expRK5s9_parallel_strong_cond11_hypotheses_nonvacuous`), and §5
  `phipm_simul_iom` identities.
- **Non-formal empirical content**: Section 6 MATLAB execution timings, empirical step-count
  Table 6.1, and error/CPU-time plots (Figures 6.1–6.4) are empirical numerical benchmarks outside
  formal proof scope, while all PDEs, initial/boundary conditions, finite-difference matrices, DFT
  operators, and reaction nonlinearities for Examples 6.1–6.3 are formalized in
  [Papers/arxiv_2009_12714/Schemes.lean](Papers/arxiv_2009_12714/Schemes.lean).

## Formalization Notes

Nine typographical index, sign, or coefficient discrepancies in `Efficient_expRK_revised.tex`
(`arXiv:2009.12714v1`) are formally disproved on raw literal definitions under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in
[Papers/arxiv_2009_12714/Errata.lean](Papers/arxiv_2009_12714/Errata.lean), and repaired on the
canonical scheme definitions in
[Papers/arxiv_2009_12714/Schemes.lean](Papers/arxiv_2009_12714/Schemes.lean) for all downstream
order-condition and convergence proofs:

1. **`expRK3s3` step formula referencing `D_{n2}` instead of `D_{n3}`**
   (`Efficient_expRK_revised.tex:209`, equation `(2.6)`, §2.2):
   The third line prints
   `u_{n+1} = u_n + \varphi_1(hA) h F(t_n, u_n) + \varphi_2(hA)\tfrac{3}{2} h D_{n2}`, placing
   weight $\frac{3}{2}\varphi_2(hA)$ on $D_{n2}$ instead of $D_{n3}$ (cf. Hochbruck–Ostermann 2005).
   On `expRK3s3RawTableau`, [Errata.lean](Papers/arxiv_2009_12714/Errata.lean) proves
   `raw_expRK3s3_hasNonnegScales`, `raw_expRK3s3_hasUnitNodes` (for $0 \le c_2 \le 1$),
   `raw_expRK3s3_not_cond1` ($c_2 \ne 2/3$), `raw_expRK3s3_not_weakCond3` ($0 \le c_2, c_2 \ne 2/3$),
   `raw_expRK3s3_not_cond3` ($c_2 \ne 0$, even at $c_2 = 2/3$), and joint witness
   `raw_expRK3s3_witness_half` ($c_2 = 1/2$).
   The repaired `Papers.arxiv_2009_12714.expRK3s3Tableau` places $\frac{3}{2}\varphi_2(Z)$ on
   stage `2` ($D_{n3}$), giving `expRK3s3Tableau_satisfiesThm31` and
   `expRK3s3Tableau_converges_order3`.

2. **`expRK5s10` internal stages `U_{nq}` writing `+\beta_5` instead of `-\beta_5`**
   (`Efficient_expRK_revised.tex:636`, §4.2(a) unnumbered `expRK5s10` display, and `:828`, §5 `(iv)`):
   Both displays print `+\beta_5 D_{n5} - \beta_6 D_{n6} - \beta_7 D_{n7}` (resp. `+\beta_5 d_5`),
   whereas solving $\psi_{2,q} = \psi_{3,q} = \psi_{4,q} = 0$ via `(4.20)`
   (`Efficient_expRK_revised.tex:595`) requires $-\beta_5$.
   On `expRK5s10RawTableau`, [Errata.lean](Papers/arxiv_2009_12714/Errata.lean) proves
   `raw_expRK5s10_hasNonnegScales`, `raw_expRK5s10_psiStage3_ne_zero` ($\psi_{3,q}(0) \ne 0$ for
   $q \in \{7,8,9\}$), `raw_expRK5s10_not_cond5`, `raw_expRK5s10_concrete_not_cond5`, and
   `raw_expRK5s10_impl_iv_ne_stage` (with `raw_expRK5s10_impl_defect_ne_zero`).
   Repaired `expRK5s10Tableau`, `expRK5s10Concrete`, and `expRK5s10_phipm_iv` use $-\beta_5$ on stage
   index `4` ($D_{n5}$), giving `expRK5s10Tableau_satisfiesThm31`,
   `expRK5s10Concrete_satisfiesThm31`, `expRK5s10Tableau_converges_order5`,
   `expRK5s10Concrete_converges_order5`, and `theorem_3_1_nonvacuous`.

3. **`expRK5s10` §5 step `(v)` missing leading minus sign on `\varphi_3` vector**
   (`Efficient_expRK_revised.tex:834`, §5 `(v)`):
   The $\varphi_3$ entry of `V` prints `\beta_8 d_8 + \beta_9 d_9 + \beta_{10} d_{10}`, omitting
   the leading minus sign displayed at `:639`. `raw_expRK5s10_impl_v_ne_step` proves disagreement
   with `expRK5s10Concrete.step` on `E = ℝ, A = 0, g(t, u) = t^2`; `expRK5s10_phipm_v` restores the
   minus sign.

4. **`expRK4s5` §5 step `(vi)` coefficient `5 d_5` instead of `4 d_5`**
   (`Efficient_expRK_revised.tex:744`, §5 `(vi)`):
   Item `(vi)` writes `-d_4 + 5 d_5` in the $\varphi_2$ entry of `V`, whereas `(2.7)` (`:223`)
   writes `-D_{n4} + 4 D_{n5}`. `raw_expRK4s5_impl_vi_ne_step` (with
   `raw_expRK4s5_impl_vi_defect_ne_zero`) proves disagreement with `expRK4s5Tableau.step` on
   `E = ℝ, A = 0, g(t, u) = t`; `expRK4s5_phipm_vi` uses `-d 3 + 4 • d 4`.

5. **`expRK4s6` §5 step `(iii)` missing factor `2` in `\varphi_3` vector**
   (`Efficient_expRK_revised.tex:756`, §5 `(iii)`):
   Item `(iii)` omits the factor `2` in `\frac{1}{(c_3-c_4)c_3} d_3 - \frac{1}{(c_3-c_4)c_4} d_4`,
   whereas `(4.10c)` (`:514`) displays factor `2`. `raw_expRK4s6_impl_iii_ne_stage` (with
   `raw_expRK4s6_impl_iii_defect_ne_zero`) proves disagreement with `expRK4s6Concrete.stage` at
   stage index `4` (`U_{n5}`); `expRK4s6_phipm_iii` restores `(2 : ℝ) • (...)`.

6. **`expRK5s8` §5 step `(ii)` omitting factor `1/2` in `\varphi_2` vector**
   (`Efficient_expRK_revised.tex:771`, §5 `(ii)`):
   Item `(ii)` writes `d_2 / c_3^2` ($c_3 = 1/2$), omitting the factor `1/2` from `(2.8)`
   (`:231`). `raw_expRK5s8_impl_ii_ne_stage` (with `raw_expRK5s8_impl_defect_ne_zero`) proves
   disagreement with `expRK5s8Tableau.stage` at index `2` (`U_{n3}`) on `E = ℝ, A = 0, g(t,u) = t`;
   `expRK5s8_phipm_ii` restores `(1 / 2) / (1 / 2)^2`.

7. **`expRK5s8` §5 step `(iii)` omitting factor `1/8` in `\varphi_2` vector**
   (`Efficient_expRK_revised.tex:774`, §5 `(iii)`):
   Item `(iii)` writes `d_3 / c_4^2` ($c_4 = 1/4$), omitting the factor `1/8` from `(2.8)`
   (`:232`). `raw_expRK5s8_impl_iii_ne_stage` proves disagreement with `expRK5s8Tableau.stage` at
   index `3` (`U_{n4}`) on `E = ℝ, A = 0, g(t,u) = t`; `expRK5s8_phipm_iii` restores `(1 / 8) / (1 / 4)^2`.

8. **`expRK5s8` §5 step `(iv)` omitting factor `1/2` in `\varphi_2` vector**
   (`Efficient_expRK_revised.tex:777`, §5 `(iv)`):
   Item `(iv)` writes `(-d_3 + 4 d_4) / c_5^2` ($c_5 = 1/2$), omitting the factor `1/2` from `(2.8)`
   (`:234`). `raw_expRK5s8_impl_iv_ne_stage` proves disagreement with `expRK5s8Tableau.stage` at
   index `4` (`U_{n5}`) on `E = ℝ, A = 0, g(t,u) = t`; `expRK5s8_phipm_iv` restores `(1 / 2) / (1 / 2)^2`.

9. **`expRK5s8` §5 step `(v)` omitting factors `1/25` and `1/125`**
   (`Efficient_expRK_revised.tex:780`, §5 `(v)`):
   Item `(v)` writes `(8 d_4 - 2 d_5) / c_6^2` and `(-32 d_4 + 16 d_5) / c_6^3` ($c_6 = 1/5$),
   omitting the factors `1/25` and `1/125` from `(2.8)` (`:237–238`).
   `raw_expRK5s8_impl_v_ne_stage` proves disagreement with `expRK5s8Tableau.stage` at index `5`
   (`U_{n6}`) on `E = ℝ, A = 0, g(t,u) = t`; `expRK5s8_phipm_v` restores `(1 / 25) / (1 / 5)^2`
   and `(1 / 125) / (1 / 5)^3`.

Harmless minor typesetting slips in `Efficient_expRK_revised.tex` that do not affect theorem
validity: `(2.2)` (`:164–166`) and Remark 2.1 (`:264`) index vector dimensions loosely; `(3.8)`
(`:411`) writes $G_{p-1,n}$ where $f^{(p-1)}(t_n)$ is intended (matching `(3.1)` at `:289–290`);
`:726` prints `\mathtt{imo}` for `\mathtt{iom}`; `:783` prints `d_{n6}` for `d_6`; and `:889`
prints $\Psi(0,t)=\Psi_0(x)$ for $\Psi(x,0)=\Psi_0(x)$. By contrast, `d_2/c_2` in §5 `expRK4s6`
`(ii)` (`:754`) and `expRK5s10` `(ii)` (`:817`) is exact since $c_k^2(d_2/c_2) = (c_k^2/c_2) d_2$.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2009_12714/Defs.lean](Papers/arxiv_2009_12714/Defs.lean) | `ExpRKTableau`, bounded & $C_0$-semigroup evolutions, `phipmComb`, `psi`/`psiStage`, Table 3.1 `Cond1`–`Cond16`, `WeakCond*`, `SatisfiesThm31OrderConditions` |
| [Papers/arxiv_2009_12714/DiscreteSmoothing.lean](Papers/arxiv_2009_12714/DiscreteSmoothing.lean) | Uniform discrete parabolic smoothing bound `(3.5)` for analytic semigroups |
| [Papers/arxiv_2009_12714/SemigroupBounds.lean](Papers/arxiv_2009_12714/SemigroupBounds.lean) | Shifted $\varphi$-weight factorization, Abel summation `(3.8)`–`(3.9)`, Yosida transfer, Duhamel Taylor remainder |
| [Papers/arxiv_2009_12714/Schemes.lean](Papers/arxiv_2009_12714/Schemes.lean) | `expRK2s2`, `expRK3s3` (repaired), `expRK4s5`, `expRK5s8`, `expRK4s6`, `expRK5s10` (repaired), parallelism, §5 `phipm` formulas, §6 Examples 6.1–6.3 |
| [Papers/arxiv_2009_12714/OrderConditions.lean](Papers/arxiv_2009_12714/OrderConditions.lean) | Strong-to-weakened bridges, nilpotent $\varphi$-basis independence, Table 3.1 proofs/counterexamples, §4.2(b) $s=9$ impossibility and non-vacuity |
| [Papers/arxiv_2009_12714/Errata.lean](Papers/arxiv_2009_12714/Errata.lean) | Standard-Lean-axioms disproofs of the 9 typographical source discrepancies |
| [Papers/arxiv_2009_12714/Convergence.lean](Papers/arxiv_2009_12714/Convergence.lean) | `IsMildSolutionOn`, `StripSmoothness`, master step/stage expansions, remainder bounds |
| [Papers/arxiv_2009_12714/LocalTruncation.lean](Papers/arxiv_2009_12714/LocalTruncation.lean) | Local truncation expansion `(3.1)`–`(3.2)` (`local_truncation_eq_add_rem`) |
| [Papers/arxiv_2009_12714/GlobalConvergence.lean](Papers/arxiv_2009_12714/GlobalConvergence.lean) | Strip stability, recursion `(3.6)`/`(3.9)`, `theorem_3_1`, concrete order 2–5 corollaries, `theorem_3_1_nonvacuous` |

## Source-to-Lean Cross-Reference

| Source reference (`Efficient_expRK_revised.tex`) | Lean declaration(s) (`Papers.arxiv_2009_12714.*`) |
| :--- | :--- |
| §1 `(1.1)`–`(1.4)` (`L97`–`L127`): semilinear IVP, expRK method, $\varphi_k$ | `ExpRKTableau`, `ExpRKTableau.{stage,stageDefect,step,trajectory}`, `ExpRKTableau.{semigroupStage,semigroupStep,semigroupTrajectory}`, `add_smul_phiSeries_one_eq_exp_add` |
| §2.1 `(2.1)`–`(2.4)` (`L157`–`L185`): linear combinations of $\varphi$-functions | `phipmComb`, `phipmComb_eq_sum`, `phipmComb_smul` |
| §2.2 `(2.5)` (`L198`–`L203`): `expRK2s2` | `expRK2s2Tableau`, `expRK2s2Tableau_{stage_one,step}` |
| §2.2 `(2.6)` (`L205`–`L211`): `expRK3s3` (repaired) | `expRK3s3Tableau`, `expRK3s3RawTableau`, `raw_expRK3s3_*` |
| §2.2 `(2.7)` (`L213`–`L225`): `expRK4s5` | `expRK4s5Tableau`, `expRK4s5Tableau_{stage_one..four,step}` |
| §2.2 `(2.8)` (`L228`–`L258`): `expRK5s8` | `expRK5s8Tableau`, `expRK5s8Tableau_{stage_one..seven,step}` |
| §2.2 Remarks 2.1 & 2.2 (`L260`–`L272`): sequential coupling & relaxed conditions | `not_expRK4s5Tableau_cond5`, `expRK4s5Tableau_weakCond5..7`, `not_expRK5s8Tableau_cond9`, `expRK5s8Tableau_weakCond9..16` |
| §3.1 `(3.1)`–`(3.3)`, Table 3.1 (`L287`–`L362`) | `ExpRKTableau.{psi,psiStage}`, `Cond1`–`Cond16`, `WeakCond*`, `local_truncation_eq_add_rem` |
| §3.2 Assumptions 1–2, `(3.4)`–`(3.5)` (`L367`–`L380`) | `exists_discrete_parabolic_smoothing{,_seq,_real,_seq_real}`, `IsMildSolutionOn`, `StripSmoothness` |
| §3.2 Global recursion `(3.6)`–`(3.9)` & Theorem 3.1 (`L385`–`L422`) | `semigroupStage_step_strip_stability`, `global_error_recursion`, `exists_abel_bound_of_isAnalyticSemigroup`, `theorem_3_1`, `theorem_3_1_nonvacuous` |
| §4.1 `(4.1)`–`(4.10)` & Remark 4.1 (`L433`–`L525`): `expRK4s6` | `expRK4s6Tableau`, `expRK4s6Concrete`, `expRK4s6Tableau_{sparsity,stage_three_indep,stage_four_five_indep}`, `expRK4s6Tableau_satisfiesThm31`, `expRK4s6{Tableau,Concrete}_converges_order4`, `expRK_psiStage_one_eval_zero_ne_zero`, `expRK_psiStage_two_not_both_zero` |
| §4.2(a) `(4.11)`–`(4.26)` & Remark 4.2 (`L533`–`L672`): `expRK5s10` | `alphaCoeff`, `betaCoeff`, `gammaCoeff`, `expRK5s10Tableau`, `expRK5s10RawTableau`, `expRK5s10Concrete`, `expRK5s10Tableau_{sparsity,stage_three_indep,stage_mid_indep,stage_high_indep}`, `expRK5s10{Tableau,Concrete}_satisfiesThm31`, `expRK5s10{Tableau,Concrete}_converges_order5`, `raw_expRK5s10_*` |
| §4.2(b) `(4.27)`–`(4.29)` (`L674`–`L700`): $s = 9$ impossibility | `no_expRK5s9_parallel_strong_cond11`, `no_expRK5s9_parallel_strong_cond11_hypotheses_nonvacuous`, `phi23_linIndep_{nilp3,real}`, `phiMomentsMat` |
| §5 `(5.1)`–`(5.3)` (`L703`–`L838`): `phipm_simul_iom` realizations | `expRK4s5_phipm_{i..vi}`, `expRK5s8_phipm_{i..xi}`, `expRK4s6_phipm_{i..iv}`, `expRK5s10_phipm_{i..v}`, `raw_expRK*impl_*` |
| §6 Examples 6.1–6.3, `(6.1)`–`(6.4)` (`L851`–`L940`): PDE & spatial-discretization setups | `ex1{ExactSol,Source,FDMatrix,LinearOp,Nonlinearity,Init,ExactSol_pde}`, `ex2{Potential,InitCond,DFT,IDFT,LinearOp,Nonlinearity,Init}`, `ex3{DomainLen,Laplacian,LinearOp,Nonlinearity,Init}` |
