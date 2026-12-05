module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Agheli, Mohammad Javad Emadi, Hamzeh
   Beyranvand, "Designing Cost- and Energy-Efficient Cell-Free Massive MIMO Network with Fiber
   and FSO Fronthaul Links", arXiv:2011.08511 (v1), https://arxiv.org/abs/2011.08511. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08511.FronthaulOptimization

/-!
# Comparative Statics, Interior Counterexamples, and Table II Benchmark Non-Vacuity

This module formalizes the comparative statics of the Proposition 2 fiber access-point formula,
explicit interior counterexamples to the Section IV-B monotonicity claims in `Manuscript.tex:407`,
the Section V capacity-ratio monotonicity of network power and deployment cost in
`Manuscript.tex:617`, and joint Table II benchmark and propagation non-vacuity under standard Lean
axioms.

## Main declarations

* Circuit/constant power (`Manuscript.tex:407`):
  `Papers.arxiv_2011_08511.prop2UnconstrainedRoot_strictAnti_circuitPower`,
  `Papers.arxiv_2011_08511.prop2OptimalMOF_anti_circuitPower`,
  `Papers.arxiv_2011_08511.prop2OptimalMOF_strictAnti_circuitPower_of_pos`,
  `Papers.arxiv_2011_08511.prop2OptimalMOFClamped_anti_circuitPower`.
* Optical-fiber comparative statics (refuting `Manuscript.tex:407`):
  `Papers.arxiv_2011_08511.hasDerivAt_prop2UnconstrainedRoot_gammaOF`,
  `Papers.arxiv_2011_08511.prop2UnconstrainedRoot_strictMonoOn_gammaOF`,
  `Papers.arxiv_2011_08511.prop2UnconstrainedRoot_strictMonoOn_PfhOF`,
  `Papers.arxiv_2011_08511.prop2UnconstrainedRoot_strictMonoOn_muOF`.
* FSO comparative statics (refuting `Manuscript.tex:407`):
  `Papers.arxiv_2011_08511.hasDerivAt_prop2UnconstrainedRoot_gammaFSO`,
  `Papers.arxiv_2011_08511.prop2UnconstrainedRoot_strictAntiOn_gammaFSO`,
  `Papers.arxiv_2011_08511.prop2UnconstrainedRoot_strictAntiOn_PfhFSO`,
  `Papers.arxiv_2011_08511.prop2UnconstrainedRoot_strictAntiOn_muFSO`.
* Total AP count `M` and interior Table II counterexamples:
  `Papers.arxiv_2011_08511.prop2UnconstrainedRoot_sub_M_fixedGammaEp`,
  `Papers.arxiv_2011_08511.prop2UnconstrainedRoot_lt_iff_M_fixedGammaEp`,
  `Papers.arxiv_2011_08511.prop2UnconstrainedRoot_uniform_M_eq`,
  `Papers.arxiv_2011_08511.prop2UnconstrainedRoot_uniform_strictMono_of_pos`,
  `Papers.arxiv_2011_08511.prop2UnconstrainedRoot_strictAnti_M_uniform_table2_N2`,
  `Papers.arxiv_2011_08511.prop2OptimalMOF_strictMono_OF_interior_counterexample`,
  `Papers.arxiv_2011_08511.prop2OptimalMOF_strictAnti_FSO_interior_counterexample`,
  `Papers.arxiv_2011_08511.prop2OptimalMOF_strictAnti_M_heterogeneous_interior_counterexample`.
* Section V `N`-monotonicity (`Manuscript.tex:617`) and Table II joint non-vacuity:
  `Papers.arxiv_2011_08511.networkPowerConsumption_eq_add_mul_N`,
  `Papers.arxiv_2011_08511.networkPowerConsumption_strictMono_N`,
  `Papers.arxiv_2011_08511.networkPowerPlusCost_strictMono_N`,
  `Papers.arxiv_2011_08511.table2Benchmark_joint_nonvacuity`,
  `Papers.arxiv_2011_08511.table2Propagation_joint_nonvacuity`.

## Source correspondence

* Section IV-B (`\label{Sec:Sec4}`), Proposition 2 (`\label{Eq:Eq28}`, `Manuscript.tex:407`):
  circuit-power, optical-fiber, FSO, and total AP-count theorems and interior counterexamples.
* Section V (`\label{Sec:Sec5}`, `\label{Fig:Fig.5}`, `Manuscript.tex:617`, `\label{Table:Tab2}`):
  `networkPowerConsumption_eq_add_mul_N`, `networkPowerConsumption_strictMono_N`,
  `networkPowerPlusCost_strictMono_N`, and Table II joint non-vacuity theorems.

## Source notes

* In `arXiv:2011.08511v1`, Section IV-B (`Manuscript.tex:407`) claims Equation (20)
  (`\label{Eq:Eq28}`) makes $M_{\mathrm{OF}}^*$ increase with $M$, decrease with optical-fiber
  power/cost ($\Gamma_{\mathrm{OF}}, P_{\mathrm{fh,OF}}, \mu_{\mathrm{OF}}$), and increase with
  FSO power/cost ($\Gamma_{\mathrm{FSO}}, P_{\mathrm{fh,FSO}}, \mu_{\mathrm{FSO}}$). Only the
  circuit/constant-power claim holds unconditionally for `prop2OptimalMOF`; the OF and FSO signs
  are reversed on $\kappa_2, \kappa_3, \kappa_4 > 0$, and $M$-monotonicity fails both uniformly at
  Table II's $N = 2$ (slope $-433/244$) and at $N = 4$ under heterogeneous AP powers.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal NNReal Real

namespace Papers.arxiv_2011_08511

/-! ### Circuit and Constant Fronthaul Power Comparative Statics -/

private theorem gammaEp_le_of_le {M : ℕ} (K ρ_u η : ℝ) {P_AP P_AP' P_0 P_0' : Fin M → ℝ}
    (hPAP : ∀ m, P_AP m ≤ P_AP' m) (hP0 : ∀ m, P_0 m ≤ P_0' m) :
    gammaEp K ρ_u η P_AP P_0 ≤ gammaEp K ρ_u η P_AP' P_0' := by
  rw [gammaEp_def, gammaEp_def]
  linarith [Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ add_le_add (hPAP m) (hP0 m)]

private theorem gammaEp_lt_of_lt {M : ℕ} (K ρ_u η : ℝ) {P_AP P_AP' P_0 P_0' : Fin M → ℝ}
    (hPAP : ∀ m, P_AP m ≤ P_AP' m) (hP0 : ∀ m, P_0 m ≤ P_0' m)
    (hlt : ∃ m₀ : Fin M, P_AP m₀ + P_0 m₀ < P_AP' m₀ + P_0' m₀) :
    gammaEp K ρ_u η P_AP P_0 < gammaEp K ρ_u η P_AP' P_0' := by
  rcases hlt with ⟨m₀, hm₀⟩; rw [gammaEp_def, gammaEp_def]
  linarith [Finset.sum_lt_sum (fun m (_ : m ∈ Finset.univ) ↦ add_le_add (hPAP m) (hP0 m))
    ⟨m₀, Finset.mem_univ m₀, hm₀⟩]

/-- Increasing access-point circuit powers $P_m$ or constant fronthaul powers $P_{0,m}$
strictly decreases the unconstrained stationary fiber access-point root whenever $\kappa_2 > 0$
and $\kappa_4 > 0$. -/
theorem prop2UnconstrainedRoot_strictAnti_circuitPower
    {M : ℕ} (κ1 : ℝ) {κ2 κ4 : ℝ} (K ρ_u η Γ_FSO : ℝ) {P_AP P_AP' P_0 P_0' : Fin M → ℝ}
    (hκ2 : 0 < κ2) (hκ4 : 0 < κ4) (hPAP : ∀ m, P_AP m ≤ P_AP' m) (hP0 : ∀ m, P_0 m ≤ P_0' m)
    (hlt : ∃ m₀ : Fin M, P_AP m₀ + P_0 m₀ < P_AP' m₀ + P_0' m₀) :
    prop2UnconstrainedRoot κ1 κ2 (kappa3 (M : ℝ) (gammaEp K ρ_u η P_AP' P_0') Γ_FSO) κ4 <
      prop2UnconstrainedRoot κ1 κ2 (kappa3 (M : ℝ) (gammaEp K ρ_u η P_AP P_0) Γ_FSO) κ4 := by
  refine prop2UnconstrainedRoot_strictAnti_kappa3 κ1 hκ2 hκ4 ?_
  rw [kappa3_def, kappa3_def]; linarith [gammaEp_lt_of_lt K ρ_u η hPAP hP0 hlt]

/-- Increasing access-point circuit powers $P_m$ or constant fronthaul powers $P_{0,m}$
makes `prop2OptimalMOF` nonincreasing whenever $\kappa_2 > 0$ and $\kappa_4 > 0$. -/
theorem prop2OptimalMOF_anti_circuitPower
    {M : ℕ} (κ1 : ℝ) {κ2 κ4 : ℝ} (K ρ_u η Γ_FSO : ℝ) {P_AP P_AP' P_0 P_0' : Fin M → ℝ}
    (hκ2 : 0 < κ2) (hκ4 : 0 < κ4) (hPAP : ∀ m, P_AP m ≤ P_AP' m) (hP0 : ∀ m, P_0 m ≤ P_0' m) :
    prop2OptimalMOF κ1 κ2 (kappa3 (M : ℝ) (gammaEp K ρ_u η P_AP' P_0') Γ_FSO) κ4 ≤
      prop2OptimalMOF κ1 κ2 (kappa3 (M : ℝ) (gammaEp K ρ_u η P_AP P_0) Γ_FSO) κ4 := by
  simp only [prop2OptimalMOF_def]
  refine max_le_max_left 0 ((prop2UnconstrainedRoot_strictAnti_kappa3 κ1 hκ2 hκ4).antitone ?_)
  rw [kappa3_def, kappa3_def]; linarith [gammaEp_le_of_le K ρ_u η hPAP hP0]

/-- When `prop2OptimalMOF` is strictly positive at `(P_AP, P_0)`, strictly increasing
$P_m + P_{0,m}$ at any access point strictly decreases `prop2OptimalMOF`. -/
theorem prop2OptimalMOF_strictAnti_circuitPower_of_pos
    {M : ℕ} (κ1 : ℝ) {κ2 κ4 : ℝ} (K ρ_u η Γ_FSO : ℝ) {P_AP P_AP' P_0 P_0' : Fin M → ℝ}
    (hκ2 : 0 < κ2) (hκ4 : 0 < κ4) (hPAP : ∀ m, P_AP m ≤ P_AP' m) (hP0 : ∀ m, P_0 m ≤ P_0' m)
    (hlt : ∃ m₀ : Fin M, P_AP m₀ + P_0 m₀ < P_AP' m₀ + P_0' m₀)
    (hpos : 0 < prop2OptimalMOF κ1 κ2 (kappa3 (M : ℝ) (gammaEp K ρ_u η P_AP P_0) Γ_FSO) κ4) :
    prop2OptimalMOF κ1 κ2 (kappa3 (M : ℝ) (gammaEp K ρ_u η P_AP' P_0') Γ_FSO) κ4 <
      prop2OptimalMOF κ1 κ2 (kappa3 (M : ℝ) (gammaEp K ρ_u η P_AP P_0) Γ_FSO) κ4 := by
  simp only [prop2OptimalMOF_def] at hpos ⊢
  have hr : 0 < prop2UnconstrainedRoot κ1 κ2
      (kappa3 (M : ℝ) (gammaEp K ρ_u η P_AP P_0) Γ_FSO) κ4 := by
    simpa [lt_max_iff] using hpos
  rw [max_eq_right hr.le, max_lt_iff]
  exact ⟨hr, prop2UnconstrainedRoot_strictAnti_circuitPower κ1 K ρ_u η Γ_FSO hκ2 hκ4 hPAP hP0 hlt⟩

/-- Increasing access-point circuit powers $P_m$ or constant fronthaul powers $P_{0,m}$
makes `prop2OptimalMOFClamped` nonincreasing whenever $\kappa_2 > 0$ and $\kappa_4 > 0$. -/
theorem prop2OptimalMOFClamped_anti_circuitPower
    {M : ℕ} (κ1 : ℝ) {κ2 κ4 : ℝ} (K ρ_u η Γ_FSO : ℝ) {P_AP P_AP' P_0 P_0' : Fin M → ℝ}
    (hκ2 : 0 < κ2) (hκ4 : 0 < κ4) (hPAP : ∀ m, P_AP m ≤ P_AP' m) (hP0 : ∀ m, P_0 m ≤ P_0' m) :
    prop2OptimalMOFClamped (M : ℝ) κ1 κ2 (kappa3 (M : ℝ) (gammaEp K ρ_u η P_AP' P_0') Γ_FSO) κ4 ≤
      prop2OptimalMOFClamped (M : ℝ) κ1 κ2
        (kappa3 (M : ℝ) (gammaEp K ρ_u η P_AP P_0) Γ_FSO) κ4 := by
  simp only [prop2OptimalMOFClamped_eq_min]
  exact min_le_min_left (M : ℝ)
    (prop2OptimalMOF_anti_circuitPower κ1 K ρ_u η Γ_FSO hκ2 hκ4 hPAP hP0)

/-! ### Optical-Fiber Fronthaul Parameters Comparative Statics -/

/-- Exact first derivative of `prop2UnconstrainedRoot` with respect to $\Gamma_{\mathrm{OF}}$,
equal to $(\kappa_3 N) / (2 \kappa_4^2)$ and strictly positive when $N > 0$ and $\kappa_3 > 0$. -/
theorem hasDerivAt_prop2UnconstrainedRoot_gammaOF
    {κ1 κ2 κ3 N Γ_FSO Γ_OF : ℝ} (hκ2 : κ2 ≠ 0) (hκ4 : kappa4 N Γ_FSO Γ_OF ≠ 0) :
    HasDerivAt (fun Γ_OF' ↦ prop2UnconstrainedRoot κ1 κ2 κ3 (kappa4 N Γ_FSO Γ_OF'))
      ((κ3 * N) / (2 * (kappa4 N Γ_FSO Γ_OF) ^ 2)) Γ_OF := by
  have hκ4_d : HasDerivAt (fun x : ℝ ↦ kappa4 N Γ_FSO x) N Γ_OF := by
    simpa [kappa4_def] using ((hasDerivAt_id Γ_OF).const_mul N).sub_const Γ_FSO
  have hnum : HasDerivAt (fun x : ℝ ↦ κ1 * kappa4 N Γ_FSO x - κ2 * κ3) (κ1 * N) Γ_OF :=
    (hκ4_d.const_mul κ1).sub_const (κ2 * κ3)
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * κ2 * kappa4 N Γ_FSO x) (2 * κ2 * N) Γ_OF := by
    simpa [mul_assoc] using hκ4_d.const_mul (2 * κ2)
  have hfun : (fun x : ℝ ↦ prop2UnconstrainedRoot κ1 κ2 κ3 (kappa4 N Γ_FSO x)) =
      (fun x : ℝ ↦ κ1 * kappa4 N Γ_FSO x - κ2 * κ3) /
        (fun x : ℝ ↦ 2 * κ2 * kappa4 N Γ_FSO x) := by
    ext x; rw [prop2UnconstrainedRoot_def]; rfl
  refine (hfun ▸ hnum.div hden (mul_ne_zero (mul_ne_zero (by norm_num) hκ2) hκ4)).congr_deriv ?_
  field_simp; ring

/-- For $N > 0$, $\kappa_2 > 0$, and $\kappa_3 > 0$, `prop2UnconstrainedRoot` is strictly
increasing in $\Gamma_{\mathrm{OF}}$ on $\{\Gamma_{\mathrm{OF}} \mid \Gamma_{\mathrm{FSO}} <
N \Gamma_{\mathrm{OF}}\}$. -/
theorem prop2UnconstrainedRoot_strictMonoOn_gammaOF
    (κ1 : ℝ) {κ2 κ3 N : ℝ} (Γ_FSO : ℝ) (hN : 0 < N) (hκ2 : 0 < κ2) (hκ3 : 0 < κ3) :
    StrictMonoOn (fun Γ_OF ↦ prop2UnconstrainedRoot κ1 κ2 κ3 (kappa4 N Γ_FSO Γ_OF))
      {Γ_OF | Γ_FSO < N * Γ_OF} := by
  intro a ha b hb hab; dsimp only
  have ha0 : 0 < kappa4 N Γ_FSO a := by rw [kappa4_def]; exact sub_pos.mpr ha
  have hb0 : 0 < kappa4 N Γ_FSO b := by rw [kappa4_def]; exact sub_pos.mpr hb
  have hlt : kappa4 N Γ_FSO a < kappa4 N Γ_FSO b := by
    rw [kappa4_def, kappa4_def]; linarith [mul_lt_mul_of_pos_left hab hN]
  exact prop2UnconstrainedRoot_strictMono_kappa4 κ1 hκ2 hκ3 ha0 hb0 hlt

/-- For $B_s, C_{\mathrm{FSO}}, N, \kappa_2, \kappa_3 > 0$, `prop2UnconstrainedRoot` is strictly
increasing in $P_{\mathrm{fh,OF}}$ on the positive-$\kappa_4$ domain. -/
theorem prop2UnconstrainedRoot_strictMonoOn_PfhOF
    (κ1 : ℝ) {κ2 κ3 N B_s C_FSO : ℝ} (Γ_FSO μ_OF : ℝ)
    (hB : 0 < B_s) (hC : 0 < C_FSO) (hN : 0 < N) (hκ2 : 0 < κ2) (hκ3 : 0 < κ3) :
    StrictMonoOn
      (fun P ↦ prop2UnconstrainedRoot κ1 κ2 κ3 (kappa4 N Γ_FSO (gammaOF B_s C_FSO P μ_OF)))
      {P | Γ_FSO < N * gammaOF B_s C_FSO P μ_OF} := by
  intro a ha b hb hab; dsimp only
  refine prop2UnconstrainedRoot_strictMonoOn_gammaOF κ1 Γ_FSO hN hκ2 hκ3 ha hb ?_
  rw [gammaOF_def, gammaOF_def]
  exact mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_left hab hB]) hC

/-- For $C_{\mathrm{FSO}}, N, \kappa_2, \kappa_3 > 0$, `prop2UnconstrainedRoot` is strictly
increasing in $\mu_{\mathrm{OF}}$ on the positive-$\kappa_4$ domain. -/
theorem prop2UnconstrainedRoot_strictMonoOn_muOF
    (κ1 : ℝ) {κ2 κ3 N : ℝ} (B_s : ℝ) {C_FSO : ℝ} (Γ_FSO P_fh_OF : ℝ)
    (hC : 0 < C_FSO) (hN : 0 < N) (hκ2 : 0 < κ2) (hκ3 : 0 < κ3) :
    StrictMonoOn
      (fun μ ↦ prop2UnconstrainedRoot κ1 κ2 κ3 (kappa4 N Γ_FSO (gammaOF B_s C_FSO P_fh_OF μ)))
      {μ | Γ_FSO < N * gammaOF B_s C_FSO P_fh_OF μ} := by
  intro a ha b hb hab; dsimp only
  refine prop2UnconstrainedRoot_strictMonoOn_gammaOF κ1 Γ_FSO hN hκ2 hκ3 ha hb ?_
  rw [gammaOF_def, gammaOF_def]; exact mul_lt_mul_of_pos_left (by linarith) hC

/-! ### FSO Fronthaul Parameters Comparative Statics -/

/-- Exact first derivative of `prop2UnconstrainedRoot` with respect to $\Gamma_{\mathrm{FSO}}$,
where $M \Gamma_{\mathrm{FSO}}$ cancels to yield
$-(\Gamma_{ep} + M N \Gamma_{\mathrm{OF}}) / (2 \kappa_4^2)$. -/
theorem hasDerivAt_prop2UnconstrainedRoot_gammaFSO
    {κ1 κ2 M Γ_ep N Γ_FSO Γ_OF : ℝ} (hκ2 : κ2 ≠ 0) (hκ4 : kappa4 N Γ_FSO Γ_OF ≠ 0) :
    HasDerivAt
      (fun Γ_FSO' ↦ prop2UnconstrainedRoot κ1 κ2 (kappa3 M Γ_ep Γ_FSO') (kappa4 N Γ_FSO' Γ_OF))
      (-(Γ_ep + M * N * Γ_OF) / (2 * (kappa4 N Γ_FSO Γ_OF) ^ 2)) Γ_FSO := by
  have hκ3_d : HasDerivAt (fun x : ℝ ↦ kappa3 M Γ_ep x) M Γ_FSO := by
    simpa [kappa3_def] using ((hasDerivAt_id Γ_FSO).const_mul M).const_add Γ_ep
  have hκ4_d : HasDerivAt (fun x : ℝ ↦ kappa4 N x Γ_OF) (-1) Γ_FSO := by
    simpa [kappa4_def] using (hasDerivAt_id Γ_FSO).const_sub (N * Γ_OF)
  have hnum : HasDerivAt (fun x : ℝ ↦ κ1 * kappa4 N x Γ_OF - κ2 * kappa3 M Γ_ep x)
      (κ1 * (-1) - κ2 * M) Γ_FSO := (hκ4_d.const_mul κ1).sub (hκ3_d.const_mul κ2)
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * κ2 * kappa4 N x Γ_OF) (2 * κ2 * (-1)) Γ_FSO := by
    simpa [mul_assoc] using hκ4_d.const_mul (2 * κ2)
  have hfun : (fun x : ℝ ↦
        prop2UnconstrainedRoot κ1 κ2 (kappa3 M Γ_ep x) (kappa4 N x Γ_OF)) =
      (fun x : ℝ ↦ κ1 * kappa4 N x Γ_OF - κ2 * kappa3 M Γ_ep x) /
        (fun x : ℝ ↦ 2 * κ2 * kappa4 N x Γ_OF) := by
    ext x; rw [prop2UnconstrainedRoot_def]; rfl
  refine (hfun ▸ hnum.div hden (mul_ne_zero (mul_ne_zero (by norm_num) hκ2) hκ4)).congr_deriv ?_
  rw [kappa3_def, kappa4_def]
  have hden' : N * Γ_OF - Γ_FSO ≠ 0 := by rwa [← kappa4_def]
  field_simp [hden']; ring

/-- For $\kappa_2 > 0$ and $\Gamma_{ep} + M N \Gamma_{\mathrm{OF}} > 0$,
`prop2UnconstrainedRoot` is strictly decreasing in $\Gamma_{\mathrm{FSO}}$ on
$\{\Gamma_{\mathrm{FSO}} \mid \Gamma_{\mathrm{FSO}} < N \Gamma_{\mathrm{OF}}\}$. -/
theorem prop2UnconstrainedRoot_strictAntiOn_gammaFSO
    (κ1 : ℝ) {κ2 M Γ_ep N Γ_OF : ℝ} (hκ2 : 0 < κ2) (hpos : 0 < Γ_ep + M * N * Γ_OF) :
    StrictAntiOn
      (fun Γ_FSO ↦ prop2UnconstrainedRoot κ1 κ2 (kappa3 M Γ_ep Γ_FSO) (kappa4 N Γ_FSO Γ_OF))
      {Γ_FSO | Γ_FSO < N * Γ_OF} := by
  intro a ha b hb hab; dsimp only
  have ha0 : 0 < kappa4 N a Γ_OF := by rw [kappa4_def]; exact sub_pos.mpr ha
  have hb0 : 0 < kappa4 N b Γ_OF := by rw [kappa4_def]; exact sub_pos.mpr hb
  rw [← sub_pos, prop2UnconstrainedRoot_eq_sub hκ2.ne' hb0.ne',
    prop2UnconstrainedRoot_eq_sub hκ2.ne' ha0.ne']
  have ha' : N * Γ_OF - a ≠ 0 := (sub_pos.mpr ha).ne'
  have hb' : N * Γ_OF - b ≠ 0 := (sub_pos.mpr hb).ne'
  have hdiff :
      (κ1 / (2 * κ2) - kappa3 M Γ_ep a / (2 * kappa4 N a Γ_OF)) -
        (κ1 / (2 * κ2) - kappa3 M Γ_ep b / (2 * kappa4 N b Γ_OF)) =
      ((Γ_ep + M * N * Γ_OF) * (b - a)) / (2 * kappa4 N a Γ_OF * kappa4 N b Γ_OF) := by
    rw [kappa3_def, kappa3_def, kappa4_def, kappa4_def]; field_simp [ha', hb']; ring
  rw [hdiff]; exact div_pos (mul_pos hpos (sub_pos.mpr hab)) (by positivity)

/-- For $B_s, C_{\mathrm{FSO}}, \kappa_2 > 0$ and $\Gamma_{ep} + M N \Gamma_{\mathrm{OF}} > 0$,
`prop2UnconstrainedRoot` is strictly decreasing in $P_{\mathrm{fh,FSO}}$ on the
positive-$\kappa_4$ domain. -/
theorem prop2UnconstrainedRoot_strictAntiOn_PfhFSO
    (κ1 : ℝ) {κ2 M Γ_ep N B_s C_FSO : ℝ} (μ_FSO Γ_OF : ℝ)
    (hB : 0 < B_s) (hC : 0 < C_FSO) (hκ2 : 0 < κ2) (hpos : 0 < Γ_ep + M * N * Γ_OF) :
    StrictAntiOn
      (fun P ↦ prop2UnconstrainedRoot κ1 κ2
        (kappa3 M Γ_ep (gammaFSO B_s C_FSO P μ_FSO))
        (kappa4 N (gammaFSO B_s C_FSO P μ_FSO) Γ_OF))
      {P | gammaFSO B_s C_FSO P μ_FSO < N * Γ_OF} := by
  intro a ha b hb hab; dsimp only
  refine prop2UnconstrainedRoot_strictAntiOn_gammaFSO κ1 hκ2 hpos ha hb ?_
  rw [gammaFSO_def, gammaFSO_def]
  exact mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_left hab hB]) hC

/-- For $C_{\mathrm{FSO}}, \kappa_2 > 0$ and $\Gamma_{ep} + M N \Gamma_{\mathrm{OF}} > 0$,
`prop2UnconstrainedRoot` is strictly decreasing in $\mu_{\mathrm{FSO}}$ on the
positive-$\kappa_4$ domain. -/
theorem prop2UnconstrainedRoot_strictAntiOn_muFSO
    (κ1 : ℝ) {κ2 M Γ_ep N : ℝ} (B_s : ℝ) {C_FSO : ℝ} (P_fh_FSO Γ_OF : ℝ)
    (hC : 0 < C_FSO) (hκ2 : 0 < κ2) (hpos : 0 < Γ_ep + M * N * Γ_OF) :
    StrictAntiOn
      (fun μ ↦ prop2UnconstrainedRoot κ1 κ2
        (kappa3 M Γ_ep (gammaFSO B_s C_FSO P_fh_FSO μ))
        (kappa4 N (gammaFSO B_s C_FSO P_fh_FSO μ) Γ_OF))
      {μ | gammaFSO B_s C_FSO P_fh_FSO μ < N * Γ_OF} := by
  intro a ha b hb hab; dsimp only
  refine prop2UnconstrainedRoot_strictAntiOn_gammaFSO κ1 hκ2 hpos ha hb ?_
  rw [gammaFSO_def, gammaFSO_def]; exact mul_lt_mul_of_pos_left (by linarith) hC

/-! ### Total Access-Point Count $M$ Dependence and Interior Counterexamples -/

/-- Exact increment of `prop2UnconstrainedRoot` between $M_1$ and $M_2$ access points for fixed
traffic-independent power $\Gamma_{ep}$ using $L_2 = M \alpha_{\mathrm{OF}}$. -/
theorem prop2UnconstrainedRoot_sub_M_fixedGammaEp
    {M₁ M₂ K ρ_u η β δSq α_FSO Γ_ep Γ_FSO κ2 κ4 : ℝ} (hκ2 : κ2 ≠ 0) (hκ4 : κ4 ≠ 0) :
    let α_OF := alphaOF K ρ_u η β δSq
    prop2UnconstrainedRoot (kappa1Repaired M₂ (paramL2 M₂ K ρ_u η β δSq) α_FSO)
        κ2 (kappa3 M₂ Γ_ep Γ_FSO) κ4 -
      prop2UnconstrainedRoot (kappa1Repaired M₁ (paramL2 M₁ K ρ_u η β δSq) α_FSO)
        κ2 (kappa3 M₁ Γ_ep Γ_FSO) κ4 =
      (M₂ - M₁) * ((α_OF + α_FSO) / (2 * κ2) - Γ_FSO / (2 * κ4)) := by
  dsimp only
  rw [prop2UnconstrainedRoot_eq_sub hκ2 hκ4, prop2UnconstrainedRoot_eq_sub hκ2 hκ4,
    kappa1Repaired_def, kappa1Repaired_def, paramL2_eq_mul_alphaOF, paramL2_eq_mul_alphaOF,
    kappa3_def, kappa3_def]
  ring

/-- For fixed $\Gamma_{ep}$, $M_1 < M_2$, $\kappa_2 > 0$, and $\kappa_4 > 0$,
`prop2UnconstrainedRoot` strictly increases from $M_1$ to $M_2$ iff
$\Gamma_{\mathrm{FSO}} / (2 \kappa_4) < (\alpha_{\mathrm{OF}} + \alpha_{\mathrm{FSO}}) /
(2 \kappa_2)$. -/
theorem prop2UnconstrainedRoot_lt_iff_M_fixedGammaEp
    {M₁ M₂ K ρ_u η β δSq α_FSO Γ_ep Γ_FSO κ2 κ4 : ℝ}
    (hM : M₁ < M₂) (hκ2 : 0 < κ2) (hκ4 : 0 < κ4) :
    let α_OF := alphaOF K ρ_u η β δSq
    prop2UnconstrainedRoot (kappa1Repaired M₁ (paramL2 M₁ K ρ_u η β δSq) α_FSO)
        κ2 (kappa3 M₁ Γ_ep Γ_FSO) κ4 <
      prop2UnconstrainedRoot (kappa1Repaired M₂ (paramL2 M₂ K ρ_u η β δSq) α_FSO)
        κ2 (kappa3 M₂ Γ_ep Γ_FSO) κ4 ↔
      Γ_FSO / (2 * κ4) < (α_OF + α_FSO) / (2 * κ2) := by
  dsimp only
  rw [← sub_pos, prop2UnconstrainedRoot_sub_M_fixedGammaEp hκ2.ne' hκ4.ne',
    mul_pos_iff_of_pos_left (sub_pos.mpr hM), sub_pos]

/-- Under uniform AP powers $P_m \equiv P_{\mathrm{AP}}$ and $P_{0,m} \equiv P_{0}$,
`prop2UnconstrainedRoot` is affine in $M$ with intercept $-(K \rho_u \eta) / (2 \kappa_4)$. -/
theorem prop2UnconstrainedRoot_uniform_M_eq
    (M : ℕ) {K ρ_u η β δSq α_FSO P_m P_0m Γ_FSO κ2 κ4 : ℝ} (hκ2 : κ2 ≠ 0) (hκ4 : κ4 ≠ 0) :
    let α_OF := alphaOF K ρ_u η β δSq
    prop2UnconstrainedRoot
        (kappa1Repaired (M : ℝ) (paramL2 (M : ℝ) K ρ_u η β δSq) α_FSO) κ2
        (kappa3 (M : ℝ) (gammaEp K ρ_u η (fun _ : Fin M ↦ P_m) (fun _ : Fin M ↦ P_0m)) Γ_FSO)
        κ4 =
      ((α_OF + α_FSO) / (2 * κ2) - (P_m + P_0m + Γ_FSO) / (2 * κ4)) * (M : ℝ) -
        (K * ρ_u * η) / (2 * κ4) := by
  dsimp only
  rw [prop2UnconstrainedRoot_eq_sub hκ2 hκ4, kappa1Repaired_def, paramL2_eq_mul_alphaOF,
    kappa3_def, gammaEp_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Structural dichotomy under uniform AP powers: when $K \rho_u \eta, \kappa_2, \kappa_4 > 0$,
positivity of `prop2UnconstrainedRoot` at $M_1$ forces a strictly positive $M$-slope, so
`prop2UnconstrainedRoot` strictly increases to every $M_2 > M_1$. -/
theorem prop2UnconstrainedRoot_uniform_strictMono_of_pos
    {M₁ M₂ : ℕ} {K ρ_u η β δSq α_FSO P_m P_0m Γ_FSO κ2 κ4 : ℝ}
    (hKρη : 0 < K * ρ_u * η) (hκ2 : 0 < κ2) (hκ4 : 0 < κ4) (hM : M₁ < M₂)
    (hpos : 0 < prop2UnconstrainedRoot
      (kappa1Repaired (M₁ : ℝ) (paramL2 (M₁ : ℝ) K ρ_u η β δSq) α_FSO) κ2
      (kappa3 (M₁ : ℝ)
        (gammaEp K ρ_u η (fun _ : Fin M₁ ↦ P_m) (fun _ : Fin M₁ ↦ P_0m)) Γ_FSO) κ4) :
    prop2UnconstrainedRoot
        (kappa1Repaired (M₁ : ℝ) (paramL2 (M₁ : ℝ) K ρ_u η β δSq) α_FSO) κ2
        (kappa3 (M₁ : ℝ)
          (gammaEp K ρ_u η (fun _ : Fin M₁ ↦ P_m) (fun _ : Fin M₁ ↦ P_0m)) Γ_FSO) κ4 <
      prop2UnconstrainedRoot
        (kappa1Repaired (M₂ : ℝ) (paramL2 (M₂ : ℝ) K ρ_u η β δSq) α_FSO) κ2
        (kappa3 (M₂ : ℝ)
          (gammaEp K ρ_u η (fun _ : Fin M₂ ↦ P_m) (fun _ : Fin M₂ ↦ P_0m)) Γ_FSO) κ4 := by
  rw [prop2UnconstrainedRoot_uniform_M_eq M₁ hκ2.ne' hκ4.ne'] at hpos ⊢
  rw [prop2UnconstrainedRoot_uniform_M_eq M₂ hκ2.ne' hκ4.ne']
  set s := (alphaOF K ρ_u η β δSq + α_FSO) / (2 * κ2) - (P_m + P_0m + Γ_FSO) / (2 * κ4)
  have hc_pos : 0 < (K * ρ_u * η) / (2 * κ4) := div_pos hKρη (by positivity)
  have hs_pos : 0 < s := by
    by_contra hs_le; push Not at hs_le
    linarith only [hpos, hc_pos, mul_nonpos_of_nonpos_of_nonneg hs_le (Nat.cast_nonneg M₁)]
  linarith only [mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hM : (M₁ : ℝ) < M₂) hs_pos]

private theorem table2_N2_uniform_root_eq {β : ℝ} (hβ : 0 < β) (M : ℕ) :
    prop2UnconstrainedRoot
        (kappa1Repaired (M : ℝ) (paramL2 (M : ℝ) (10 : ℝ) 0.1 0.5 β table2NoisePower)
          (alphaFSO (10 : ℝ) 0.1 0.5 β table2NoisePower 2))
        (kappa2 2 2 (alphaFSO (10 : ℝ) 0.1 0.5 β table2NoisePower 2)
          (alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower))
        (kappa3 (M : ℝ)
          (gammaEp (10 : ℝ) 0.1 0.5 (fun _ : Fin M ↦ (0.2 : ℝ)) (fun _ : Fin M ↦ (0.825 : ℝ)))
          (gammaFSO 20e6 2 0.3e-9 0.003))
        (kappa4 2 (gammaFSO 20e6 2 0.3e-9 0.003) (gammaOF 20e6 2 0.25e-9 0.03)) =
      -(433 / 244) * (M : ℝ) - 125 / 61 := by
  set α := alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower
  have hα_pos : 0 < α :=
    alphaOF_pos (by norm_num) (by norm_num) (by norm_num) hβ table2NoisePower_pos
  have hαFSO : alphaFSO (10 : ℝ) 0.1 0.5 β table2NoisePower 2 = α / 3 := by
    rw [alphaFSO_eq_alphaOF_div, show (2 : ℝ) ^ (2 : ℝ) - 1 = 3 by norm_num]
  have hκ2 : kappa2 2 2 (alphaFSO (10 : ℝ) 0.1 0.5 β table2NoisePower 2) α = (4 / 15) * α := by
    rw [kappa2_def, hαFSO, show (2 : ℝ) ^ ((2 : ℝ) * 2) - 1 = 15 by norm_num]; ring
  have hκ2_pos : 0 < (4 / 15) * α := by positivity
  have hΓFSO : gammaFSO 20e6 2 0.3e-9 0.003 = 9 / 500 := by norm_num [gammaFSO_def]
  have hκ4 : kappa4 2 (gammaFSO 20e6 2 0.3e-9 0.003) (gammaOF 20e6 2 0.25e-9 0.03) =
      61 / 500 := by norm_num [kappa4_def, gammaFSO_def, gammaOF_def]
  rw [prop2UnconstrainedRoot_uniform_M_eq M (by rw [hκ2]; exact hκ2_pos.ne')
    (by rw [hκ4]; norm_num), hκ2, hαFSO, hκ4, hΓFSO]
  field_simp [hα_pos.ne']; ring

/-- On the Table II benchmark at $N = 2$ with uniform AP powers $P_m = 0.2$, $P_{0,m} = 0.825$,
and any $\beta > 0$, `prop2UnconstrainedRoot` is strictly decreasing in $M : \mathbb{N}$ with
slope $-(433/244) < 0$ per access point. -/
theorem prop2UnconstrainedRoot_strictAnti_M_uniform_table2_N2 {β : ℝ} (hβ : 0 < β) :
    let K : ℕ := 10; let C_FSO : ℝ := 2; let N : ℝ := 2
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let δSq : ℝ := table2NoisePower
    let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825
    let P_fh_FSO : ℝ := 0.3e-9; let P_fh_OF : ℝ := 0.25e-9
    let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
    let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO; let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
    let Γ_FSO := gammaFSO B_s C_FSO P_fh_FSO μ_FSO; let Γ_OF := gammaOF B_s C_FSO P_fh_OF μ_OF
    let κ2 := kappa2 N C_FSO α_FSO α_OF; let κ4 := kappa4 N Γ_FSO Γ_OF
    StrictAnti (fun M : ℕ ↦
      prop2UnconstrainedRoot
        (kappa1Repaired (M : ℝ) (paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq) α_FSO) κ2
        (kappa3 (M : ℝ)
          (gammaEp (K : ℝ) ρ_u η (fun _ : Fin M ↦ P_m) (fun _ : Fin M ↦ P_0m)) Γ_FSO) κ4) := by
  dsimp only; simp only [Nat.cast_ofNat]
  intro M₁ M₂ hM; dsimp only
  rw [table2_N2_uniform_root_eq hβ M₁, table2_N2_uniform_root_eq hβ M₂]
  linarith only [(Nat.cast_lt.mpr hM : (M₁ : ℝ) < M₂)]

private theorem table2_N4_opt_eq {β : ℝ} (hβ : 0 < β) (M κ3 κ4 v : ℝ)
    (hκ4 : κ4 ≠ 0) (hv_nonneg : 0 ≤ v) (hv_eq : M * (85 / 42) - κ3 / (2 * κ4) = v) :
    let α_FSO := alphaFSO (10 : ℝ) 0.1 0.5 β table2NoisePower 2
    let α_OF := alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower
    prop2OptimalMOF (kappa1Repaired M (paramL2 M 10 0.1 0.5 β table2NoisePower) α_FSO)
      (kappa2 4 2 α_FSO α_OF) κ3 κ4 = v := by
  dsimp only
  set α := alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower
  have hα_pos : 0 < α :=
    alphaOF_pos (by norm_num) (by norm_num) (by norm_num) hβ table2NoisePower_pos
  have hαFSO : alphaFSO (10 : ℝ) 0.1 0.5 β table2NoisePower 2 = α / 3 := by
    rw [alphaFSO_eq_alphaOF_div, show (2 : ℝ) ^ (2 : ℝ) - 1 = 3 by norm_num]
  have hκ2 : kappa2 4 2 (alphaFSO (10 : ℝ) 0.1 0.5 β table2NoisePower 2) α = (28 / 85) * α := by
    rw [kappa2_def, hαFSO, show (2 : ℝ) ^ ((4 : ℝ) * 2) - 1 = 255 by norm_num]; ring
  have hκ2_pos : 0 < (28 / 85) * α := by positivity
  have hroot :
      prop2UnconstrainedRoot (kappa1Repaired M (paramL2 M 10 0.1 0.5 β table2NoisePower) (α / 3))
        (kappa2 4 2 (α / 3) α) κ3 κ4 = v := by
    rw [← hαFSO, hκ2, prop2UnconstrainedRoot_eq_sub hκ2_pos.ne' hκ4,
      kappa1Repaired_def, paramL2_eq_mul_alphaOF, hαFSO, ← hv_eq]
    field_simp [hα_pos.ne']; ring
  rw [prop2OptimalMOF_def, hαFSO, hroot, max_eq_right hv_nonneg]

/-- Explicit interior ($0 < M_{\mathrm{OF}}^* < M$) counterexample on the Table II benchmark at
$N = 4$ for any $\beta > 0$: increasing $(P_{\mathrm{fh,OF}}, \mu_{\mathrm{OF}})$ from
$(0.25 \times 10^{-9}, 0.03)$ to $(0.28 \times 10^{-9}, 0.035)$ while preserving
$\mu_{\mathrm{FSO}} \le \mu_{\mathrm{OF}}$ and $P_{\mathrm{fh,OF}} \le P_{\mathrm{fh,FSO}}$
strictly increases `prop2OptimalMOF` (and `prop2OptimalMOFClamped`). -/
theorem prop2OptimalMOF_strictMono_OF_interior_counterexample {β : ℝ} (hβ : 0 < β) :
    let M : ℕ := 100; let K : ℕ := 10; let C_FSO : ℝ := 2; let N : ℝ := 4
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5
    let δSq : ℝ := table2NoisePower; let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825
    let P_fh_FSO : ℝ := 0.3e-9; let μ_FSO : ℝ := 0.003
    let P_fh_OF₁ : ℝ := 0.25e-9; let μ_OF₁ : ℝ := 0.03
    let P_fh_OF₂ : ℝ := 0.28e-9; let μ_OF₂ : ℝ := 0.035
    let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
    let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO; let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
    let Γ_ep := gammaEp (K : ℝ) ρ_u η (fun _ : Fin M ↦ P_m) (fun _ : Fin M ↦ P_0m)
    let Γ_FSO := gammaFSO B_s C_FSO P_fh_FSO μ_FSO
    let Γ_OF₁ := gammaOF B_s C_FSO P_fh_OF₁ μ_OF₁; let Γ_OF₂ := gammaOF B_s C_FSO P_fh_OF₂ μ_OF₂
    let κ1 := kappa1Repaired (M : ℝ) L2 α_FSO; let κ2 := kappa2 N C_FSO α_FSO α_OF
    let κ3 := kappa3 (M : ℝ) Γ_ep Γ_FSO
    let κ4₁ := kappa4 N Γ_FSO Γ_OF₁; let κ4₂ := kappa4 N Γ_FSO Γ_OF₂
    let opt₁ := prop2OptimalMOF κ1 κ2 κ3 κ4₁; let opt₂ := prop2OptimalMOF κ1 κ2 κ3 κ4₂
    μ_FSO ≤ μ_OF₁ ∧ P_fh_OF₁ ≤ P_fh_FSO ∧ μ_FSO ≤ μ_OF₂ ∧ P_fh_OF₂ ≤ P_fh_FSO ∧
      P_fh_OF₁ < P_fh_OF₂ ∧ μ_OF₁ < μ_OF₂ ∧ 0 < opt₁ ∧ opt₁ < opt₂ ∧ opt₂ < (M : ℝ) ∧
      prop2OptimalMOFClamped (M : ℝ) κ1 κ2 κ3 κ4₁ = opt₁ ∧
      prop2OptimalMOFClamped (M : ℝ) κ1 κ2 κ3 κ4₂ = opt₂ := by
  dsimp only; simp only [Nat.cast_ofNat]
  have hκ3 : kappa3 100
      (gammaEp 10 0.1 0.5 (fun _ : Fin 100 ↦ (0.2 : ℝ)) (fun _ : Fin 100 ↦ (0.825 : ℝ)))
      (gammaFSO 20e6 2 0.3e-9 0.003) = 524 / 5 := by
    norm_num [kappa3_def, gammaEp_def, gammaFSO_def]
  have hκ4₁ : kappa4 4 (gammaFSO 20e6 2 0.3e-9 0.003) (gammaOF 20e6 2 0.25e-9 0.03) =
      131 / 500 := by norm_num [kappa4_def, gammaFSO_def, gammaOF_def]
  have hκ4₂ : kappa4 4 (gammaFSO 20e6 2 0.3e-9 0.003) (gammaOF 20e6 2 0.28e-9 0.035) =
      767 / 2500 := by norm_num [kappa4_def, gammaFSO_def, gammaOF_def]
  rw [prop2OptimalMOFClamped_eq_min, prop2OptimalMOFClamped_eq_min, hκ3, hκ4₁, hκ4₂,
    table2_N4_opt_eq hβ 100 (524 / 5) (131 / 500) (50 / 21) (by norm_num) (by norm_num)
      (by norm_num),
    table2_N4_opt_eq hβ 100 (524 / 5) (767 / 2500) (508750 / 16107) (by norm_num) (by norm_num)
      (by norm_num)]
  norm_num [min_def]

/-- Explicit interior ($0 < M_{\mathrm{OF}}^* < M$) counterexample on the Table II benchmark at
$N = 4$ for any $\beta > 0$: increasing $(P_{\mathrm{fh,FSO}}, \mu_{\mathrm{FSO}})$ from
$(0.27 \times 10^{-9}, 0.0025)$ to $(0.3 \times 10^{-9}, 0.003)$ while preserving
$\mu_{\mathrm{FSO}} \le \mu_{\mathrm{OF}}$ and $P_{\mathrm{fh,OF}} \le P_{\mathrm{fh,FSO}}$
strictly decreases `prop2OptimalMOF` (and `prop2OptimalMOFClamped`). -/
theorem prop2OptimalMOF_strictAnti_FSO_interior_counterexample {β : ℝ} (hβ : 0 < β) :
    let M : ℕ := 100; let K : ℕ := 10; let C_FSO : ℝ := 2; let N : ℝ := 4
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5
    let δSq : ℝ := table2NoisePower; let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825
    let P_fh_FSO₁ : ℝ := 0.27e-9; let μ_FSO₁ : ℝ := 0.0025
    let P_fh_FSO₂ : ℝ := 0.3e-9; let μ_FSO₂ : ℝ := 0.003
    let P_fh_OF : ℝ := 0.25e-9; let μ_OF : ℝ := 0.03
    let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
    let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO; let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
    let Γ_ep := gammaEp (K : ℝ) ρ_u η (fun _ : Fin M ↦ P_m) (fun _ : Fin M ↦ P_0m)
    let Γ_FSO₁ := gammaFSO B_s C_FSO P_fh_FSO₁ μ_FSO₁
    let Γ_FSO₂ := gammaFSO B_s C_FSO P_fh_FSO₂ μ_FSO₂
    let Γ_OF := gammaOF B_s C_FSO P_fh_OF μ_OF
    let κ1 := kappa1Repaired (M : ℝ) L2 α_FSO; let κ2 := kappa2 N C_FSO α_FSO α_OF
    let κ3₁ := kappa3 (M : ℝ) Γ_ep Γ_FSO₁; let κ3₂ := kappa3 (M : ℝ) Γ_ep Γ_FSO₂
    let κ4₁ := kappa4 N Γ_FSO₁ Γ_OF; let κ4₂ := kappa4 N Γ_FSO₂ Γ_OF
    let opt₁ := prop2OptimalMOF κ1 κ2 κ3₁ κ4₁; let opt₂ := prop2OptimalMOF κ1 κ2 κ3₂ κ4₂
    μ_FSO₁ ≤ μ_OF ∧ P_fh_OF ≤ P_fh_FSO₁ ∧ μ_FSO₂ ≤ μ_OF ∧ P_fh_OF ≤ P_fh_FSO₂ ∧
      P_fh_FSO₁ < P_fh_FSO₂ ∧ μ_FSO₁ < μ_FSO₂ ∧ 0 < opt₂ ∧ opt₂ < opt₁ ∧ opt₁ < (M : ℝ) ∧
      prop2OptimalMOFClamped (M : ℝ) κ1 κ2 κ3₁ κ4₁ = opt₁ ∧
      prop2OptimalMOFClamped (M : ℝ) κ1 κ2 κ3₂ κ4₂ = opt₂ := by
  dsimp only; simp only [Nat.cast_ofNat]
  have hκ3₁ : kappa3 100
      (gammaEp 10 0.1 0.5 (fun _ : Fin 100 ↦ (0.2 : ℝ)) (fun _ : Fin 100 ↦ (0.825 : ℝ)))
      (gammaFSO 20e6 2 0.27e-9 0.0025) = 5229 / 50 := by
    norm_num [kappa3_def, gammaEp_def, gammaFSO_def]
  have hκ3₂ : kappa3 100
      (gammaEp 10 0.1 0.5 (fun _ : Fin 100 ↦ (0.2 : ℝ)) (fun _ : Fin 100 ↦ (0.825 : ℝ)))
      (gammaFSO 20e6 2 0.3e-9 0.003) = 524 / 5 := by
    norm_num [kappa3_def, gammaEp_def, gammaFSO_def]
  have hκ4₁ : kappa4 4 (gammaFSO 20e6 2 0.27e-9 0.0025) (gammaOF 20e6 2 0.25e-9 0.03) =
      1321 / 5000 := by norm_num [kappa4_def, gammaFSO_def, gammaOF_def]
  have hκ4₂ : kappa4 4 (gammaFSO 20e6 2 0.3e-9 0.003) (gammaOF 20e6 2 0.25e-9 0.03) =
      131 / 500 := by norm_num [kappa4_def, gammaFSO_def, gammaOF_def]
  rw [prop2OptimalMOFClamped_eq_min, prop2OptimalMOFClamped_eq_min, hκ3₁, hκ3₂, hκ4₁, hκ4₂,
    table2_N4_opt_eq hβ 100 (5229 / 50) (1321 / 5000) (123800 / 27741) (by norm_num) (by norm_num)
      (by norm_num),
    table2_N4_opt_eq hβ 100 (524 / 5) (131 / 500) (50 / 21) (by norm_num) (by norm_num)
      (by norm_num)]
  norm_num [min_def]

/-- Explicit interior ($0 < M_{\mathrm{OF}}^* < 100$) counterexample on the Table II benchmark at
$N = 4$ for any $\beta > 0$: adding an access point ($M = 100 \to 101$) with circuit power
$P_{100} = 0.7$ strictly decreases `prop2OptimalMOF` (and `prop2OptimalMOFClamped`). -/
theorem prop2OptimalMOF_strictAnti_M_heterogeneous_interior_counterexample
    {β : ℝ} (hβ : 0 < β) :
    let M₁ : ℕ := 100; let M₂ : ℕ := 101; let K : ℕ := 10; let C_FSO : ℝ := 2; let N : ℝ := 4
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let δSq : ℝ := table2NoisePower
    let P_AP₁ : Fin M₁ → ℝ := fun _ ↦ 0.2; let P_0₁ : Fin M₁ → ℝ := fun _ ↦ 0.825
    let P_AP₂ : Fin M₂ → ℝ := fun m ↦ if m.1 < 100 then 0.2 else 0.7
    let P_0₂ : Fin M₂ → ℝ := fun _ ↦ 0.825
    let P_fh_FSO : ℝ := 0.3e-9; let P_fh_OF : ℝ := 0.25e-9
    let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
    let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO; let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
    let Γ_FSO := gammaFSO B_s C_FSO P_fh_FSO μ_FSO; let Γ_OF := gammaOF B_s C_FSO P_fh_OF μ_OF
    let κ1₁ := kappa1Repaired (M₁ : ℝ) (paramL2 (M₁ : ℝ) (K : ℝ) ρ_u η β δSq) α_FSO
    let κ1₂ := kappa1Repaired (M₂ : ℝ) (paramL2 (M₂ : ℝ) (K : ℝ) ρ_u η β δSq) α_FSO
    let κ2 := kappa2 N C_FSO α_FSO α_OF
    let κ3₁ := kappa3 (M₁ : ℝ) (gammaEp (K : ℝ) ρ_u η P_AP₁ P_0₁) Γ_FSO
    let κ3₂ := kappa3 (M₂ : ℝ) (gammaEp (K : ℝ) ρ_u η P_AP₂ P_0₂) Γ_FSO
    let κ4 := kappa4 N Γ_FSO Γ_OF
    let opt₁ := prop2OptimalMOF κ1₁ κ2 κ3₁ κ4; let opt₂ := prop2OptimalMOF κ1₂ κ2 κ3₂ κ4
    0 < opt₂ ∧ opt₂ < opt₁ ∧ opt₁ < (M₁ : ℝ) ∧
      prop2OptimalMOFClamped (M₁ : ℝ) κ1₁ κ2 κ3₁ κ4 = opt₁ ∧
      prop2OptimalMOFClamped (M₂ : ℝ) κ1₂ κ2 κ3₂ κ4 = opt₂ := by
  dsimp only; simp only [Nat.cast_ofNat]
  have hsum101 :
      ∑ m : Fin 101, ((if m.1 < 100 then (0.2 : ℝ) else 0.7) + 0.825) = 104.025 := by
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ m : Fin 100, ((if (m : ℕ) < 100 then (0.2 : ℝ) else 0.7) + 0.825) =
        1.025 := fun m ↦ by simp [m.isLt]; norm_num
    simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceIte]
    rw [Finset.sum_congr rfl fun m _ ↦ hcast m]; simp; norm_num
  have hκ3₁ : kappa3 100
      (gammaEp 10 0.1 0.5 (fun _ : Fin 100 ↦ (0.2 : ℝ)) (fun _ : Fin 100 ↦ (0.825 : ℝ)))
      (gammaFSO 20e6 2 0.3e-9 0.003) = 524 / 5 := by
    norm_num [kappa3_def, gammaEp_def, gammaFSO_def]
  have hκ3₂ : kappa3 101
      (gammaEp 10 0.1 0.5 (fun m : Fin 101 ↦ if m.1 < 100 then (0.2 : ℝ) else 0.7)
        (fun _ : Fin 101 ↦ (0.825 : ℝ)))
      (gammaFSO 20e6 2 0.3e-9 0.003) = 106343 / 1000 := by
    rw [kappa3_def, gammaEp_def, hsum101, gammaFSO_def]; norm_num
  have hκ4 : kappa4 4 (gammaFSO 20e6 2 0.3e-9 0.003) (gammaOF 20e6 2 0.25e-9 0.03) =
      131 / 500 := by norm_num [kappa4_def, gammaFSO_def, gammaOF_def]
  rw [prop2OptimalMOFClamped_eq_min, prop2OptimalMOFClamped_eq_min, hκ3₁, hκ3₂, hκ4,
    table2_N4_opt_eq hβ 100 (524 / 5) (131 / 500) (50 / 21) (by norm_num) (by norm_num)
      (by norm_num),
    table2_N4_opt_eq hβ 101 (106343 / 1000) (131 / 500) (16067 / 11004)
      (by norm_num) (by norm_num) (by norm_num)]
  norm_num [min_def]

/-! ### Section V Capacity-Ratio $N$ Monotonicity -/

private theorem sum_apFronthaulCapacity_mul {M : ℕ} (M_FSO : ℕ) (C_FSO N : ℝ) (w : Fin M → ℝ) :
    ∑ m : Fin M, apFronthaulCapacity M_FSO C_FSO N m * w m =
      C_FSO * (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < M_FSO), w m) +
        N * (C_FSO * ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ M_FSO ≤ m.1), w m) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin M))
    (fun m : Fin M ↦ m.1 < M_FSO) (fun m : Fin M ↦ apFronthaulCapacity M_FSO C_FSO N m * w m)
  have hfilter : Finset.univ.filter (fun m : Fin M ↦ ¬ m.1 < M_FSO) =
      Finset.univ.filter (fun m : Fin M ↦ M_FSO ≤ m.1) := by ext m; simp
  rw [← hsplit, hfilter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun m hm ↦ by
      rw [apFronthaulCapacity_of_lt M_FSO C_FSO N (Finset.mem_filter.mp hm).2]
  · exact Finset.sum_congr rfl fun m hm ↦ by
      rw [apFronthaulCapacity_of_le M_FSO C_FSO N (Finset.mem_filter.mp hm).2,
        fiberFronthaulCapacity_eq, mul_assoc]

/-- Affine decomposition of total network power consumption `networkPowerConsumption` in the
fiber-to-FSO capacity ratio $N$, isolating the $N$-proportional optical-fiber traffic power
$N B_s C_{\mathrm{FSO}} \sum_{m \ge M_{\mathrm{FSO}}} P_{\mathrm{fh},m}$. -/
theorem networkPowerConsumption_eq_add_mul_N {M K : ℕ} (M_FSO : ℕ)
    (B_s ρ_u C_FSO N : ℝ) (η : Fin K → ℝ) (P_AP P_fh P_0 : Fin M → ℝ) :
    networkPowerConsumption B_s ρ_u η P_AP (apFronthaulCapacity M_FSO C_FSO N) P_fh P_0 =
      ((∑ k : Fin K, userTransmitPower ρ_u (η k)) + (∑ m : Fin M, P_AP m) +
        B_s * C_FSO * (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < M_FSO), P_fh m) +
        ∑ m : Fin M, P_0 m) +
        N * (B_s * C_FSO * ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ M_FSO ≤ m.1), P_fh m) := by
  rw [networkPowerConsumption_def, sum_apFronthaulCapacity_mul]; ring

/-- When at least one AP uses optical fiber ($M_{\mathrm{FSO}} < M$) with $B_s > 0$,
$C_{\mathrm{FSO}} > 0$, and $P_{\mathrm{fh},m} > 0$, total network power consumption is strictly
increasing in $N$. -/
theorem networkPowerConsumption_strictMono_N {M K M_FSO : ℕ}
    (hM : M_FSO < M) {B_s C_FSO : ℝ} (ρ_u : ℝ) (η : Fin K → ℝ) (P_AP P_fh P_0 : Fin M → ℝ)
    (hB : 0 < B_s) (hC : 0 < C_FSO) (hPfh : ∀ m : Fin M, M_FSO ≤ m.1 → 0 < P_fh m) :
    StrictMono (fun N : ℝ ↦
      networkPowerConsumption B_s ρ_u η P_AP (apFronthaulCapacity M_FSO C_FSO N) P_fh P_0) := by
  intro N₁ N₂ hN; dsimp only
  rw [networkPowerConsumption_eq_add_mul_N, networkPowerConsumption_eq_add_mul_N]
  have hsum_pos : 0 < ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ M_FSO ≤ m.1), P_fh m :=
    Finset.sum_pos (fun m hm ↦ hPfh m (Finset.mem_filter.mp hm).2) ⟨⟨M_FSO, hM⟩, by simp⟩
  linarith [mul_lt_mul_of_pos_right hN (mul_pos (mul_pos hB hC) hsum_pos)]

/-- When at least one AP uses optical fiber ($M_{\mathrm{FSO}} < M$) with
$C_{\mathrm{FSO}} > 0$ and $B_s P_{\mathrm{fh},m} + \mu_m > 0$ on fiber links, the total power
plus deployment cost $P_{\mathrm{net}} + \Omega_{\mathrm{fh}}$ is strictly increasing in $N$. -/
theorem networkPowerPlusCost_strictMono_N {M K M_FSO : ℕ}
    (hM : M_FSO < M) {B_s C_FSO : ℝ} (ρ_u : ℝ) (η : Fin K → ℝ) (P_AP P_fh P_0 μ : Fin M → ℝ)
    (hC : 0 < C_FSO)
    (hpos : ∀ m : Fin M, M_FSO ≤ m.1 → 0 < B_s * P_fh m + μ m) :
    StrictMono (fun N : ℝ ↦
      networkPowerConsumption B_s ρ_u η P_AP (apFronthaulCapacity M_FSO C_FSO N) P_fh P_0 +
        fronthaulDeploymentCost (apFronthaulCapacity M_FSO C_FSO N) μ) := by
  intro N₁ N₂ hN; dsimp only
  have hdec (N : ℝ) :
      networkPowerConsumption B_s ρ_u η P_AP (apFronthaulCapacity M_FSO C_FSO N) P_fh P_0 +
          fronthaulDeploymentCost (apFronthaulCapacity M_FSO C_FSO N) μ =
        ((∑ k : Fin K, userTransmitPower ρ_u (η k)) + (∑ m : Fin M, P_AP m) +
          C_FSO * ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < M_FSO),
            (B_s * P_fh m + μ m) + ∑ m : Fin M, P_0 m) +
          N * (C_FSO * ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ M_FSO ≤ m.1),
            (B_s * P_fh m + μ m)) := by
    rw [networkPowerConsumption_def, fronthaulDeploymentCost_def,
      sum_apFronthaulCapacity_mul, sum_apFronthaulCapacity_mul]
    have hl :
        B_s * (C_FSO * ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < M_FSO), P_fh m) +
            C_FSO * ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < M_FSO), μ m =
          C_FSO * ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < M_FSO),
            (B_s * P_fh m + μ m) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hr :
        B_s * (N * (C_FSO * ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ M_FSO ≤ m.1), P_fh m)) +
            N * (C_FSO * ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ M_FSO ≤ m.1), μ m) =
          N * (C_FSO * ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ M_FSO ≤ m.1),
            (B_s * P_fh m + μ m)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    linarith [hl, hr]
  rw [hdec N₁, hdec N₂]
  have hsum_pos :
      0 < ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ M_FSO ≤ m.1), (B_s * P_fh m + μ m) :=
    Finset.sum_pos (fun m hm ↦ hpos m (Finset.mem_filter.mp hm).2) ⟨⟨M_FSO, hM⟩, by simp⟩
  linarith [mul_lt_mul_of_pos_right hN (mul_pos hC hsum_pos)]

/-! ### Joint Table II Benchmark and Propagation Non-Vacuity -/

/-- Joint intended-domain non-vacuity on the Table II benchmark configuration ($M = 100$,
$K = 10$, $M_{\mathrm{FSO}} = 52$, $M_{\mathrm{OF}} = 48$, $C_{\mathrm{FSO}} = 2$, $N = 2$,
$\delta^2 = \mathrm{table2NoisePower}$) for any homogeneous fading $\beta > 0$, simultaneously
witnessing $\mathcal{P}_1/\mathcal{P}_2$ feasibility, positivity of quantization distortions,
SINRs, and energy efficiency, moment-to-closed-form identities, and positivity of all Table I
and Proposition 2 aggregate parameters. -/
theorem table2Benchmark_joint_nonvacuity {β : ℝ} (hβ : 0 < β) :
    let M : ℕ := 100; let K : ℕ := 10; let M_FSO : ℕ := 52; let M_OF : ℕ := 48
    let C_FSO : ℝ := 2; let N : ℝ := 2
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5
    let δSq : ℝ := table2NoisePower; let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825
    let P_fh_FSO : ℝ := 0.3e-9; let P_fh_OF : ℝ := 0.25e-9
    let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
    let C_vec : Fin M → ℝ := apFronthaulCapacity M_FSO C_FSO N
    let η_vec : Fin K → ℝ := fun _ ↦ η; let β_mat : Fin M → Fin K → ℝ := fun _ _ ↦ β
    let δSq_vec : Fin M → ℝ := fun _ ↦ δSq
    let D_vec : Fin M → ℝ := apQuantizationDistortion ρ_u η_vec β_mat δSq_vec C_vec
    let P_AP : Fin M → ℝ := fun _ ↦ P_m; let P_0 : Fin M → ℝ := fun _ ↦ P_0m
    let P_fh : Fin M → ℝ := fun m ↦ if m.1 < M_FSO then P_fh_FSO else P_fh_OF
    let μ_vec : Fin M → ℝ := fun m ↦ if m.1 < M_FSO then μ_FSO else μ_OF
    let L1 := paramL1 (M : ℝ) ρ_u η β; let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
    let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO
    let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
    let Γ_ep := gammaEp (K : ℝ) ρ_u η P_AP P_0
    let Γ_FSO := gammaFSO B_s C_FSO P_fh_FSO μ_FSO
    let Γ_OF := gammaOF B_s C_FSO P_fh_OF μ_OF
    M_FSO ≤ M ∧ M_OF = M - M_FSO ∧
      IsFeasibleP1 M (M_FSO : ℝ) (M_OF : ℝ) N ∧ IsFeasibleP2 M (M_OF : ℝ) N ∧
      (∀ m : Fin M, 0 < D_vec m) ∧
      (∀ k : Fin K, 0 < uplinkSINR ρ_u η_vec β_mat δSq_vec D_vec k ∧
        uplinkSINR_moment ρ_u η_vec β_mat δSq_vec D_vec k =
          uplinkSINR ρ_u η_vec β_mat δSq_vec D_vec k) ∧
      0 < energyEfficiency B_s ρ_u η_vec β_mat δSq_vec D_vec P_AP
        C_vec P_fh P_0 μ_vec ∧
      energyEfficiency_moment B_s ρ_u η_vec β_mat δSq_vec D_vec P_AP
        C_vec P_fh P_0 μ_vec =
        p3Objective (K : ℝ) B_s (M : ℝ) (M_OF : ℝ) N
          L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ∧
      0 < L1 ∧ 0 < L2 ∧ 0 < α_FSO ∧ 0 < α_OF ∧ 0 < Γ_ep ∧ 0 < Γ_FSO ∧ 0 < Γ_OF ∧
      0 < kappa1Repaired (M : ℝ) L2 α_FSO ∧ 0 < kappa2 N C_FSO α_FSO α_OF ∧
      0 < kappa3 (M : ℝ) Γ_ep Γ_FSO ∧ 0 < kappa4 N Γ_FSO Γ_OF := by
  dsimp only; simp only [Nat.cast_ofNat]
  have hδ : 0 < table2NoisePower := table2NoisePower_pos
  have hC : ∀ m : Fin 100, 0 < apFronthaulCapacity 52 2 2 m := fun m ↦ by
    rw [apFronthaulCapacity_def]; split_ifs <;> norm_num [fiberFronthaulCapacity_def]
  have hD : ∀ m : Fin 100, 0 < apQuantizationDistortion 0.1 (fun _ : Fin 10 ↦ (0.5 : ℝ))
      (fun _ _ ↦ β) (fun _ ↦ table2NoisePower) (apFronthaulCapacity 52 2 2) m := fun m ↦
    apQuantizationDistortion_pos (by norm_num) (fun _ ↦ by norm_num) (fun _ _ ↦ hβ.le) hδ (hC m)
  have hαOF : 0 < alphaOF 10 0.1 0.5 β table2NoisePower :=
    alphaOF_pos (by norm_num) (by norm_num) (by norm_num) hβ hδ
  have hαFSO : 0 < alphaFSO 10 0.1 0.5 β table2NoisePower 2 :=
    alphaFSO_pos (by norm_num) (by norm_num) (by norm_num) hβ hδ (by norm_num)
  have hL1 : 0 < paramL1 100 0.1 0.5 β :=
    paramL1_pos (by norm_num) (by norm_num) (by norm_num) hβ.ne'
  have hL2 : 0 < paramL2 100 10 0.1 0.5 β table2NoisePower :=
    paramL2_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ hδ
  have hΓep : 0 < gammaEp 10 0.1 0.5 (fun _ : Fin 100 ↦ (0.2 : ℝ))
      (fun _ : Fin 100 ↦ (0.825 : ℝ)) :=
    gammaEp_pos (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hΓFSO : 0 < gammaFSO 20e6 2 0.3e-9 0.003 :=
    gammaFSO_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hΓOF : 0 < gammaOF 20e6 2 0.25e-9 0.03 :=
    gammaOF_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by decide, by decide, by rw [isFeasibleP1_iff]; norm_num,
    by rw [isFeasibleP2_iff]; norm_num, hD, ?_, ?_, ?_,
    hL1, hL2, hαFSO, hαOF, hΓep, hΓFSO, hΓOF, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨uplinkSINR_pos (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
        (fun _ _ ↦ hβ.le) (fun _ ↦ hδ.le) (fun m ↦ (hD m).le) ⟨0, hβ⟩,
      theorem1_uplink_sinr (by norm_num) (fun _ ↦ by norm_num) (fun _ _ ↦ hβ.le)
        (fun _ ↦ hδ.le) (fun m ↦ (hD m).le) k⟩
  · exact energyEfficiency_pos (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
      (fun _ _ ↦ hβ.le) (fun _ ↦ hδ.le) (fun m ↦ (hD m).le) (fun _ ↦ by norm_num)
      (fun m ↦ (hC m).le) (fun m ↦ by split_ifs <;> norm_num) (fun _ ↦ by norm_num)
      (fun m ↦ by split_ifs <;> norm_num) ⟨0, by norm_num, 0, hβ⟩
  · rw [energyEfficiency_moment_eq_energyEfficiency _ _ _ _ _ _ (by norm_num)
      (fun _ ↦ by norm_num) (fun _ _ ↦ hβ.le) (fun _ ↦ hδ.le) (fun m ↦ (hD m).le)]
    exact energyEfficiency_eq_p3Objective (by decide) (by decide) 2 2 20e6 0.1 0.5 β
      table2NoisePower 0.3e-9 0.25e-9 0.003 0.03 _ _
  · rw [kappa1Repaired_def]; positivity
  · rw [kappa2_def, alphaFSO_eq_alphaOF_div,
      show alphaOF 10 0.1 0.5 β table2NoisePower / ((2 : ℝ) ^ (2 : ℝ) - 1) -
        alphaOF 10 0.1 0.5 β table2NoisePower / ((2 : ℝ) ^ ((2 : ℝ) * 2) - 1) =
        (4 / 15) * alphaOF 10 0.1 0.5 β table2NoisePower by norm_num; ring]
    positivity
  · rw [kappa3_def]; positivity
  · norm_num [kappa4_def, gammaFSO_def, gammaOF_def]

/-- Joint Table II propagation, shadowing, noise-power, and Proposition 1 / Proposition 2 formula
admissibility witness: combines `table2PathLossOffset_bounds`, strict three-slope path-loss
ordering across $d = 5 < 30 < 100$ ($d_0 = 10, d_1 = 50$), positivity of `largeScaleFading`,
mean and covariance moments under `shadowingMeasure 100 10` at $\vartheta = 0.5$,
`table2NoisePower_bounds`, Proposition 1 repaired formula admissibility, and Proposition 2 formula
interior range ($0 < \mathrm{prop2OptimalMOF} = 50 / 21 < 100$ at $N = 4$ for all $\beta > 0$,
disproved as an energy-efficiency maximizer in `HomogeneousOptimizationAnalysis`). -/
theorem table2Propagation_joint_nonvacuity :
    (140 < table2PathLossOffset ∧ table2PathLossOffset < 141) ∧
    (threeSlopePathLoss table2PathLossOffset 10 50 100 <
        threeSlopePathLoss table2PathLossOffset 10 50 30 ∧
      threeSlopePathLoss table2PathLossOffset 10 50 30 <
        threeSlopePathLoss table2PathLossOffset 10 50 5) ∧
    (∀ d z : ℝ, 0 < largeScaleFading (threeSlopePathLoss table2PathLossOffset 10 50 d) 8 z) ∧
    (∫ x, correlatedShadowingRV 0.5 (0 : Fin 100) (0 : Fin 10) x ∂shadowingMeasure 100 10 = 0 ∧
      ∫ x, (correlatedShadowingRV 0.5 (0 : Fin 100) (0 : Fin 10) x) ^ 2
        ∂shadowingMeasure 100 10 = 1 ∧
      ∫ x, correlatedShadowingRV 0.5 (0 : Fin 100) (0 : Fin 10) x *
          correlatedShadowingRV 0.5 (0 : Fin 100) (1 : Fin 10) x
        ∂shadowingMeasure 100 10 = 0.5 ∧
      ∫ x, correlatedShadowingRV 0.5 (0 : Fin 100) (0 : Fin 10) x *
          correlatedShadowingRV 0.5 (1 : Fin 100) (0 : Fin 10) x
        ∂shadowingMeasure 100 10 = 0.5 ∧
      ∫ x, correlatedShadowingRV 0.5 (0 : Fin 100) (0 : Fin 10) x *
          correlatedShadowingRV 0.5 (1 : Fin 100) (1 : Fin 10) x
        ∂shadowingMeasure 100 10 = 0) ∧
    (6.3621e-13 < table2NoisePower ∧ table2NoisePower < 6.3630e-13) ∧
    (let M : ℕ := 100; let K : ℕ := 10; let M_OF : ℕ := 48; let C_FSO : ℝ := 2
      let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let β : ℝ := 1
      let δSq : ℝ := table2NoisePower; let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825
      let P_fh_FSO : ℝ := 0.3e-9; let P_fh_OF : ℝ := 0.25e-9
      let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
      let L1 := paramL1 (M : ℝ) ρ_u η β; let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
      let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO; let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
      let Γ_ep := gammaEp (K : ℝ) ρ_u η (fun _ : Fin M ↦ P_m) (fun _ : Fin M ↦ P_0m)
      let Γ_FSO := gammaFSO B_s C_FSO P_fh_FSO μ_FSO; let Γ_OF := gammaOF B_s C_FSO P_fh_OF μ_OF
      let lam2 := lambda2 (M : ℝ) (M_OF : ℝ) L2 α_FSO; let lam3 := lambda3 lam2 α_OF (M_OF : ℝ)
      let lam4 := lambda4 (M : ℝ) (M_OF : ℝ) Γ_ep Γ_FSO
      let lam1_e := lambda1Exact L1 lam2 lam4 C_FSO Γ_OF (M_OF : ℝ)
      0 < prop1ChiRepaired L1 lam1_e lam2 lam3 ∧
        prop1ChiRepaired L1 lam1_e lam2 lam3 < (2 : ℝ) ^ (-(2 : ℝ)) ∧
        1 ≤ prop1OptimalNRepaired 2 L1 lam1_e lam2 lam3) ∧
    (∀ {β : ℝ}, 0 < β →
      let M : ℕ := 100; let K : ℕ := 10; let C_FSO : ℝ := 2; let N : ℝ := 4
      let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let δSq : ℝ := table2NoisePower
      let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825
      let P_fh_FSO : ℝ := 0.3e-9; let P_fh_OF : ℝ := 0.25e-9
      let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
      let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
      let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO; let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
      let Γ_ep := gammaEp (K : ℝ) ρ_u η (fun _ : Fin M ↦ P_m) (fun _ : Fin M ↦ P_0m)
      let Γ_FSO := gammaFSO B_s C_FSO P_fh_FSO μ_FSO; let Γ_OF := gammaOF B_s C_FSO P_fh_OF μ_OF
      let κ1 := kappa1Repaired (M : ℝ) L2 α_FSO; let κ2 := kappa2 N C_FSO α_FSO α_OF
      let κ3 := kappa3 (M : ℝ) Γ_ep Γ_FSO; let κ4 := kappa4 N Γ_FSO Γ_OF
      0 < prop2OptimalMOF κ1 κ2 κ3 κ4 ∧ prop2OptimalMOF κ1 κ2 κ3 κ4 < (M : ℝ) ∧
        prop2OptimalMOFClamped (M : ℝ) κ1 κ2 κ3 κ4 = prop2OptimalMOF κ1 κ2 κ3 κ4) := by
  refine ⟨table2PathLossOffset_bounds, ?_, fun d z ↦ largeScaleFading_pos _ 8 z,
    ⟨integral_correlatedShadowingRV _ _ _,
      integral_sq_correlatedShadowingRV (by norm_num) (by norm_num) _ _, ?_, ?_, ?_⟩,
    table2NoisePower_bounds, prop1ChiRepaired_lt_rpow_neg_two_table2, ?_⟩
  · rw [threeSlopePathLoss_of_gt_d1 _ 10 50 100 (by norm_num),
      threeSlopePathLoss_of_gt_d0_le_d1 _ 10 50 30 (by norm_num) (by norm_num),
      threeSlopePathLoss_of_le_d0 _ 10 50 (by norm_num) (by norm_num : (5 : ℝ) ≤ 10)]
    have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10)
      (by norm_num) (by norm_num : (10 : ℝ) < 30)
    have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10)
      (by norm_num) (by norm_num : (30 : ℝ) < 50)
    have h3 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10)
      (by norm_num) (by norm_num : (50 : ℝ) < 100)
    exact ⟨by linarith, by linarith⟩
  · rw [integral_correlatedShadowingRV_mul (by norm_num) (by norm_num)]
    simp [show (0 : Fin 10) ≠ (1 : Fin 10) by decide]
  · rw [integral_correlatedShadowingRV_mul (by norm_num) (by norm_num)]
    simp [show (0 : Fin 100) ≠ (1 : Fin 100) by decide]; norm_num
  · rw [integral_correlatedShadowingRV_mul (by norm_num) (by norm_num)]
    simp [show (0 : Fin 100) ≠ (1 : Fin 100) by decide,
      show (0 : Fin 10) ≠ (1 : Fin 10) by decide]
  · intro β hβ; dsimp only
    rcases prop2OptimalMOF_strictMono_OF_interior_counterexample hβ with
      ⟨_, _, _, _, _, _, hpos, hlt12, hlt2M, hc1, _⟩
    exact ⟨hpos, hlt12.trans hlt2M, hc1⟩

end Papers.arxiv_2011_08511
