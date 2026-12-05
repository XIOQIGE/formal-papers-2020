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

public import Papers.arxiv_2011_08511.PerformanceAnalysis
public import Papers.arxiv_2011_08511.PropagationModel

/-!
# Fronthaul Link Design, Energy Efficiency, and Homogeneous Optimization Reduction

Formalizes the fronthaul deployment cost, total network power consumption, cost-aware energy
efficiency, problems $\mathcal{P}_1, \dots, \mathcal{P}_4$, unconditioned discrete reductions
($M_{\mathrm{FSO}} + M_{\mathrm{OF}} = M$), and $N = 0$ totalization guards, all under standard
Lean axioms. (The variable-active-AP $\mathcal{P}_1$ model $M_{\mathrm{FSO}} + M_{\mathrm{OF}} \le
M$
and its Table II monotonicity counterexample live in `ActiveFronthaulDesign.lean`.)

## Main declarations and source correspondence

* Section IV-A (`\label{Sec:Sec4}`, Eqs. (14)–(15) `\label{Eq:Eq21}`–`\label{Eq:Eq22}`):
  `fronthaulDeploymentCost`, `userTransmitPower`, `networkPowerConsumption`, `energyEfficiency`,
  `energyEfficiency_moment`, `energyEfficiency_moment_eq_energyEfficiency`,
  `energyEfficiency_nonneg`, `energyEfficiency_pos`.
* Section II (`\label{Sec:Sec2}`, $M_{\mathrm{OF}} = M - M_{\mathrm{FSO}}$), Section IV-B
  (Eqs. (16)–(18) `\label{Eq:Eq23}`, `\label{Eq:Eq25}`, `\label{Eq:Eq26}`), Table I
  (`\label{Table:Tab1}`): `IsFeasibleP1`, `IsFeasibleP2`, `IsFeasibleP2Pos`,
  `IsFeasibleP2Physical`, `isFeasibleP1_of_eq_sub_iff_isFeasibleP2`, `isFeasibleP2_of_eq_sub`,
  `p2GeneralObjective`, `p2GeneralObjective_eq_p2Objective`, `p2Objective`, `IsMaximizerP1`,
  `IsMaximizerP2`, `IsMaximizerP3`, `IsMaximizerP3Pos`, `p1PartitionObjective`,
  `p1PartitionObjective_eq_p2Objective`, `IsDiscreteMaximizerP1Partition`,
  `IsDiscreteMaximizerP2`, `IsDiscreteMaximizerP3`,
  `isDiscreteMaximizerP1Partition_of_isMaximizerP1`,
  `isDiscreteMaximizerP2_iff_isMaximizerP2`,
  `isDiscreteMaximizerP1Partition_iff_isDiscreteMaximizerP2`,
  `isDiscreteMaximizerP2_iff_isDiscreteMaximizerP3`, `isDiscreteMaximizerP3_of_isMaximizerP3`,
  `paramL1`, `paramL2`, `alphaFSO`, `alphaOF`, `gammaEp`, `gammaFSO`, `gammaOF`, `p3Objective`,
  `p3Objective_N_zero`, `p3Objective_N_zero_totalization_artifact`,
  `energyEfficiency_eq_p3Objective`, `p2Objective_eq_p3Objective`.
* Proposition 1 parameters (`\label{Eq:Eq27}`) and Appendix B (`\label{App:App2}`, Eqs. (29)–(31)
  `\label{Eq:Eq34}`–`\label{Eq:Eq36}`): `lambdaObjective`, `p3Objective_eq_mul_lambdaObjective`,
  `p4Objective`, `IsMaximizerP4`, `IsMaximizerP4Pos`, `isMaximizerP3_iff_isMaximizerP4`,
  `isMaximizerP3Pos_of_isMaximizerP3`, `isMaximizerP4Pos_of_isMaximizerP4`,
  `lambdaHighCapApprox`, `lambdaHighCapApprox_eq_neg_logb`, `lambda2`, `lambda3`, `lambda4`,
  `lambda1Exact`, `lambda1Printed`, `lambdaHighCapInTermsOfLambda`,
  `lambdaHighCapApprox_eq_lambdaHighCapInTermsOfLambda`.

## Source notes

* Section IV-B (`\label{Eq:Eq23}`, `Manuscript.tex:311–318`) states $\mathcal{P}_1$ with
  $M_{\mathrm{FSO}} + M_{\mathrm{OF}} \le M$ and reduces to $\mathcal{P}_2$ (`\label{Eq:Eq25}`)
  via $M_{\mathrm{FSO}} = M - M_{\mathrm{OF}}$. Under Section II's full-partition assumption
  (`Manuscript.tex:122`, $M_{\mathrm{OF}} = M - M_{\mathrm{FSO}}$), this is exact
  (`p1PartitionObjective_eq_p2Objective`,
  `isDiscreteMaximizerP1Partition_iff_isDiscreteMaximizerP2`). See `ActiveFronthaulDesign.lean` for
  the literal variable-active-AP interpretation and its Table II counterexample.
* Section II (`Manuscript.tex:123`) specifies $N \ge 1$ ($C_{\mathrm{OF}} = N C_{\mathrm{FSO}}$),
  whereas `Manuscript.tex:313, 329, 343, 696` write $N \ge 0$; at $N = 0$ ($M_{\mathrm{OF}} > 0$),
  $2^{N C_{\mathrm{FSO}}} - 1 = 0$ makes fiber quantization distortion vanish artificially under
  totalized division (`IsFeasibleP2Pos`, `IsFeasibleP2Physical`, `p3Objective_N_zero`,
  `p3Objective_N_zero_totalization_artifact`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal NNReal Real

namespace Papers.arxiv_2011_08511

/-! ### Section IV-A: Energy Efficiency and Power/Cost Models -/

/-- Total fronthaul deployment cost $\Omega_{\mathrm{fh}} = \sum_{m=1}^M C_m \mu_m$ across all `M`
access points, where $C_m$ is the fronthaul link capacity and $\mu_m$ is the deployment cost
coefficient of the $m$th access point. -/
noncomputable def fronthaulDeploymentCost {M : ℕ} (C μ : Fin M → ℝ) : ℝ := ∑ m : Fin M, C m * μ m

/-- Definitional expansion of `fronthaulDeploymentCost`. -/
theorem fronthaulDeploymentCost_def {M : ℕ} (C μ : Fin M → ℝ) :
    fronthaulDeploymentCost C μ = ∑ m : Fin M, C m * μ m := by rfl

/-- The total fronthaul deployment cost is nonnegative when capacities and cost coefficients are
nonnegative. -/
theorem fronthaulDeploymentCost_nonneg {M : ℕ} {C μ : Fin M → ℝ}
    (hC : ∀ m, 0 ≤ C m) (hμ : ∀ m, 0 ≤ μ m) :
    0 ≤ fronthaulDeploymentCost C μ :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (hC m) (hμ m)

/-- Uplink transmit power $P_k = \rho_u \eta_k$ of user equipment $k$ with maximum transmit power
$\rho_u$ and power control coefficient $\eta_k$. -/
noncomputable def userTransmitPower (ρ_u η_k : ℝ) : ℝ := ρ_u * η_k

/-- Definitional expansion of `userTransmitPower`. -/
theorem userTransmitPower_def (ρ_u η_k : ℝ) : userTransmitPower ρ_u η_k = ρ_u * η_k := by rfl

/-- Simplification of `userTransmitPower` to the product $\rho_u \eta_k$. -/
@[simp]
theorem userTransmitPower_eq (ρ_u η_k : ℝ) : userTransmitPower ρ_u η_k = ρ_u * η_k := by rfl

/-- The user transmit power is nonnegative when $\rho_u \ge 0$ and $\eta_k \ge 0$. -/
theorem userTransmitPower_nonneg {ρ_u η_k : ℝ} (hρ : 0 ≤ ρ_u) (hη : 0 ≤ η_k) :
    0 ≤ userTransmitPower ρ_u η_k := mul_nonneg hρ hη

/-- Total network power consumption
$P_{\mathrm{net}} = \sum_{k=1}^K P_k + \sum_{m=1}^M P_m + B_s \sum_{m=1}^M C_m P_{\mathrm{fh},m} +
\sum_{m=1}^M P_{0,m}$ combining user uplink transmit powers, access-point circuit powers,
traffic-dependent fronthaul powers, and constant traffic-independent fronthaul powers. -/
noncomputable def networkPowerConsumption {M K : ℕ} (B_s ρ_u : ℝ) (η : Fin K → ℝ)
    (P_AP C P_fh P_0 : Fin M → ℝ) : ℝ :=
  (∑ k : Fin K, userTransmitPower ρ_u (η k)) + (∑ m : Fin M, P_AP m) +
    B_s * (∑ m : Fin M, C m * P_fh m) + (∑ m : Fin M, P_0 m)

/-- Definitional expansion of `networkPowerConsumption`. -/
theorem networkPowerConsumption_def {M K : ℕ} (B_s ρ_u : ℝ) (η : Fin K → ℝ)
    (P_AP C P_fh P_0 : Fin M → ℝ) :
    networkPowerConsumption B_s ρ_u η P_AP C P_fh P_0 =
      (∑ k : Fin K, userTransmitPower ρ_u (η k)) + (∑ m : Fin M, P_AP m) +
        B_s * (∑ m : Fin M, C m * P_fh m) + (∑ m : Fin M, P_0 m) := by rfl

/-- The total network power consumption is nonnegative when all bandwidth, power, and capacity
parameters are nonnegative. -/
theorem networkPowerConsumption_nonneg {M K : ℕ} {B_s ρ_u : ℝ} {η : Fin K → ℝ}
    {P_AP C P_fh P_0 : Fin M → ℝ}
    (hB : 0 ≤ B_s) (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k)
    (hPAP : ∀ m, 0 ≤ P_AP m) (hC : ∀ m, 0 ≤ C m)
    (hPfh : ∀ m, 0 ≤ P_fh m) (hP0 : ∀ m, 0 ≤ P_0 m) :
    0 ≤ networkPowerConsumption B_s ρ_u η P_AP C P_fh P_0 := by
  rw [networkPowerConsumption_def]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact Finset.sum_nonneg fun k _ ↦ userTransmitPower_nonneg hρ (hη k)
  · exact Finset.sum_nonneg fun m _ ↦ hPAP m
  · exact mul_nonneg hB (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hC m) (hPfh m))
  · exact Finset.sum_nonneg fun m _ ↦ hP0 m

/-- Cost-aware network energy efficiency
$\mathrm{EE} = (B_s \sum_{k=1}^K R_{u,k}) / (P_{\mathrm{net}} + \Omega_{\mathrm{fh}})$ (in
bits/Joule) defined from the closed-form uplink sum rate. -/
noncomputable def energyEfficiency {M K : ℕ} (B_s ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D P_AP C P_fh P_0 μ : Fin M → ℝ) : ℝ :=
  (B_s * uplinkSumRate ρ_u η β δSq D) /
    (networkPowerConsumption B_s ρ_u η P_AP C P_fh P_0 + fronthaulDeploymentCost C μ)

/-- Definitional expansion of `energyEfficiency`. -/
theorem energyEfficiency_def {M K : ℕ} (B_s ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D P_AP C P_fh P_0 μ : Fin M → ℝ) :
    energyEfficiency B_s ρ_u η β δSq D P_AP C P_fh P_0 μ =
      (B_s * uplinkSumRate ρ_u η β δSq D) /
        (networkPowerConsumption B_s ρ_u η P_AP C P_fh P_0 + fronthaulDeploymentCost C μ) := by rfl

/-- Cost-aware network energy efficiency defined directly from the moment-based achievable uplink
rates `uplinkAchievableRate_moment` over the proper complex Gaussian space `uplinkMeasure`. -/
noncomputable def energyEfficiency_moment {M K : ℕ} (B_s ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D P_AP C P_fh P_0 μ : Fin M → ℝ) : ℝ :=
  (B_s * ∑ k : Fin K, uplinkAchievableRate_moment ρ_u η β δSq D k) /
    (networkPowerConsumption B_s ρ_u η P_AP C P_fh P_0 + fronthaulDeploymentCost C μ)

/-- Definitional expansion of `energyEfficiency_moment`. -/
theorem energyEfficiency_moment_def {M K : ℕ} (B_s ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D P_AP C P_fh P_0 μ : Fin M → ℝ) :
    energyEfficiency_moment B_s ρ_u η β δSq D P_AP C P_fh P_0 μ =
      (B_s * ∑ k : Fin K, uplinkAchievableRate_moment ρ_u η β δSq D k) /
        (networkPowerConsumption B_s ρ_u η P_AP C P_fh P_0 + fronthaulDeploymentCost C μ) := by rfl

/-- The moment-based network energy efficiency `energyEfficiency_moment` over `uplinkMeasure`
coincides with the closed-form network energy efficiency `energyEfficiency`. -/
theorem energyEfficiency_moment_eq_energyEfficiency {M K : ℕ} (B_s : ℝ) {ρ_u : ℝ}
    {η : Fin K → ℝ} {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (P_AP C P_fh P_0 μ : Fin M → ℝ)
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) :
    energyEfficiency_moment B_s ρ_u η β δSq D P_AP C P_fh P_0 μ =
      energyEfficiency B_s ρ_u η β δSq D P_AP C P_fh P_0 μ := by
  rw [energyEfficiency_moment_def, energyEfficiency_def, uplinkSumRate_def]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦
    uplinkAchievableRate_moment_eq_uplinkAchievableRate hρ hη hβ hδ hD k

/-- The network energy efficiency is nonnegative whenever all bandwidth, power, fading, noise
variance, capacity, and cost parameters are nonnegative. -/
theorem energyEfficiency_nonneg {M K : ℕ} {B_s ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D P_AP C P_fh P_0 μ : Fin M → ℝ}
    (hB : 0 ≤ B_s) (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (hPAP : ∀ m, 0 ≤ P_AP m)
    (hC : ∀ m, 0 ≤ C m) (hPfh : ∀ m, 0 ≤ P_fh m) (hP0 : ∀ m, 0 ≤ P_0 m)
    (hμ : ∀ m, 0 ≤ μ m) :
    0 ≤ energyEfficiency B_s ρ_u η β δSq D P_AP C P_fh P_0 μ := by
  rw [energyEfficiency_def]
  exact div_nonneg (mul_nonneg hB (uplinkSumRate_nonneg hρ hη hβ hδ hD))
    (add_nonneg (networkPowerConsumption_nonneg hB hρ hη hPAP hC hPfh hP0)
      (fronthaulDeploymentCost_nonneg hC hμ))

/-- The network energy efficiency is strictly positive whenever $B_s > 0$, $\rho_u > 0$, all
parameters are nonnegative, and at least one user has positive power control coefficient
$\eta_k > 0$ and positive large-scale fading $\beta_{mk} > 0$ to some access point. -/
theorem energyEfficiency_pos {M K : ℕ} {B_s ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D P_AP C P_fh P_0 μ : Fin M → ℝ}
    (hB : 0 < B_s) (hρ : 0 < ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (hPAP : ∀ m, 0 ≤ P_AP m)
    (hC : ∀ m, 0 ≤ C m) (hPfh : ∀ m, 0 ≤ P_fh m) (hP0 : ∀ m, 0 ≤ P_0 m)
    (hμ : ∀ m, 0 ≤ μ m)
    (hk : ∃ k : Fin K, 0 < η k ∧ ∃ m : Fin M, 0 < β m k) :
    0 < energyEfficiency B_s ρ_u η β δSq D P_AP C P_fh P_0 μ := by
  rw [energyEfficiency_def]
  refine div_pos (mul_pos hB (uplinkSumRate_pos hρ hη hβ hδ hD hk)) ?_
  rcases hk with ⟨k₀, hηk₀, _⟩
  have hPk : 0 < ∑ k : Fin K, userTransmitPower ρ_u (η k) :=
    Finset.sum_pos' (fun k _ ↦ userTransmitPower_nonneg hρ.le (hη k))
      ⟨k₀, Finset.mem_univ k₀, mul_pos hρ hηk₀⟩
  have hPnet : 0 < networkPowerConsumption B_s ρ_u η P_AP C P_fh P_0 := by
    rw [networkPowerConsumption_def]
    have h1 : 0 ≤ ∑ m : Fin M, P_AP m := Finset.sum_nonneg fun m _ ↦ hPAP m
    have h2 : 0 ≤ B_s * ∑ m : Fin M, C m * P_fh m :=
      mul_nonneg hB.le (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hC m) (hPfh m))
    have h3 : 0 ≤ ∑ m : Fin M, P_0 m := Finset.sum_nonneg fun m _ ↦ hP0 m
    linarith
  linarith [fronthaulDeploymentCost_nonneg hC hμ]

/-! ### Section IV-B: Optimization Problems $\mathcal{P}_1, \mathcal{P}_2, \mathcal{P}_3$ -/

/-- Feasibility constraints $M_{\mathrm{FSO}} \ge 0$, $M_{\mathrm{OF}} \ge 0$, $N \ge 0$, and
$M_{\mathrm{FSO}} + M_{\mathrm{OF}} \le M$ of the primary fronthaul optimization problem
$\mathcal{P}_1$. -/
def IsFeasibleP1 (M : ℕ) (M_FSO M_OF N : ℝ) : Prop :=
  0 ≤ M_FSO ∧ 0 ≤ M_OF ∧ 0 ≤ N ∧ M_FSO + M_OF ≤ (M : ℝ)

/-- Definitional expansion of `IsFeasibleP1`. -/
theorem isFeasibleP1_def (M : ℕ) (M_FSO M_OF N : ℝ) :
    IsFeasibleP1 M M_FSO M_OF N =
      (0 ≤ M_FSO ∧ 0 ≤ M_OF ∧ 0 ≤ N ∧ M_FSO + M_OF ≤ (M : ℝ)) := by rfl

/-- Characterization of feasibility for problem $\mathcal{P}_1$. -/
@[simp]
theorem isFeasibleP1_iff (M : ℕ) (M_FSO M_OF N : ℝ) :
    IsFeasibleP1 M M_FSO M_OF N ↔
      0 ≤ M_FSO ∧ 0 ≤ M_OF ∧ 0 ≤ N ∧ M_FSO + M_OF ≤ (M : ℝ) := by rfl

/-- Feasibility constraints $0 \le M_{\mathrm{OF}} \le M$ and $N \ge 0$ of the reduced two-variable
optimization problems $\mathcal{P}_2$ and $\mathcal{P}_3$ after substituting
$M_{\mathrm{FSO}} = M - M_{\mathrm{OF}}$. -/
def IsFeasibleP2 (M : ℕ) (M_OF N : ℝ) : Prop := 0 ≤ M_OF ∧ M_OF ≤ (M : ℝ) ∧ 0 ≤ N

/-- Definitional expansion of `IsFeasibleP2`. -/
theorem isFeasibleP2_def (M : ℕ) (M_OF N : ℝ) :
    IsFeasibleP2 M M_OF N = (0 ≤ M_OF ∧ M_OF ≤ (M : ℝ) ∧ 0 ≤ N) := by rfl

/-- Characterization of feasibility for problem $\mathcal{P}_2$. -/
@[simp]
theorem isFeasibleP2_iff (M : ℕ) (M_OF N : ℝ) :
    IsFeasibleP2 M M_OF N ↔ 0 ≤ M_OF ∧ M_OF ≤ (M : ℝ) ∧ 0 ≤ N := by rfl

/-- Positive-capacity-ratio feasibility constraints $0 \le M_{\mathrm{OF}} \le M$ and $0 < N$
excluding the degenerate $N = 0$ endpoint where $2^{N C_{\mathrm{FSO}}} - 1 = 0$. -/
def IsFeasibleP2Pos (M : ℕ) (M_OF N : ℝ) : Prop := 0 ≤ M_OF ∧ M_OF ≤ (M : ℝ) ∧ 0 < N

/-- Definitional expansion of `IsFeasibleP2Pos`. -/
theorem isFeasibleP2Pos_def (M : ℕ) (M_OF N : ℝ) :
    IsFeasibleP2Pos M M_OF N = (0 ≤ M_OF ∧ M_OF ≤ (M : ℝ) ∧ 0 < N) := by rfl

/-- Characterization of positive-capacity-ratio feasibility for problem $\mathcal{P}_2$. -/
@[simp]
theorem isFeasibleP2Pos_iff (M : ℕ) (M_OF N : ℝ) :
    IsFeasibleP2Pos M M_OF N ↔ 0 ≤ M_OF ∧ M_OF ≤ (M : ℝ) ∧ 0 < N := by rfl

/-- Every positive-capacity-ratio feasible point satisfies `IsFeasibleP2`. -/
theorem isFeasibleP2_of_isFeasibleP2Pos {M : ℕ} {M_OF N : ℝ}
    (h : IsFeasibleP2Pos M M_OF N) : IsFeasibleP2 M M_OF N :=
  ⟨h.1, h.2.1, h.2.2.le⟩

/-- Physical feasibility constraints $0 \le M_{\mathrm{OF}} \le M$ and $1 \le N$ matching
Section II (`Manuscript.tex:123`, $C_{\mathrm{OF}} = N C_{\mathrm{FSO}}$ for $N \ge 1$). -/
def IsFeasibleP2Physical (M : ℕ) (M_OF N : ℝ) : Prop := 0 ≤ M_OF ∧ M_OF ≤ (M : ℝ) ∧ 1 ≤ N

/-- Definitional expansion of `IsFeasibleP2Physical`. -/
theorem isFeasibleP2Physical_def (M : ℕ) (M_OF N : ℝ) :
    IsFeasibleP2Physical M M_OF N = (0 ≤ M_OF ∧ M_OF ≤ (M : ℝ) ∧ 1 ≤ N) := by rfl

/-- Characterization of physical feasibility for problem $\mathcal{P}_2$. -/
@[simp]
theorem isFeasibleP2Physical_iff (M : ℕ) (M_OF N : ℝ) :
    IsFeasibleP2Physical M M_OF N ↔ 0 ≤ M_OF ∧ M_OF ≤ (M : ℝ) ∧ 1 ≤ N := by rfl

/-- Every physically feasible point ($1 \le N$) satisfies `IsFeasibleP2Pos`. -/
theorem isFeasibleP2Pos_of_isFeasibleP2Physical {M : ℕ} {M_OF N : ℝ}
    (h : IsFeasibleP2Physical M M_OF N) : IsFeasibleP2Pos M M_OF N := by
  rcases h with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, lt_of_lt_of_le zero_lt_one h3⟩

/-- Under the full-allocation substitution $M_{\mathrm{FSO}} = M - M_{\mathrm{OF}}$, the
$\mathcal{P}_1$ constraint set is equivalent to the $\mathcal{P}_2$ constraint set. -/
theorem isFeasibleP1_of_eq_sub_iff_isFeasibleP2 (M : ℕ) (M_OF N : ℝ) :
    IsFeasibleP1 M ((M : ℝ) - M_OF) M_OF N ↔ IsFeasibleP2 M M_OF N := by
  simp only [IsFeasibleP1, IsFeasibleP2]
  exact ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h2, sub_nonneg.mp h1, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨sub_nonneg.mpr h2, h1, h3, by linarith⟩⟩

/-- Every discrete fronthaul partition $M_{\mathrm{OF}} = M - M_{\mathrm{FSO}}$ with
$N \ge 0$ satisfies the continuous feasibility constraints of $\mathcal{P}_2$. -/
theorem isFeasibleP2_of_eq_sub {M M_FSO M_OF : ℕ} {N : ℝ}
    (hOF : M_OF = M - M_FSO) (hN : 0 ≤ N) :
    IsFeasibleP2 M (M_OF : ℝ) N := by
  refine ⟨Nat.cast_nonneg _, ?_, hN⟩
  exact_mod_cast (hOF ▸ Nat.sub_le M M_FSO)

/-- General per-AP objective function of optimization problem $\mathcal{P}_2$ (Equation (17)
`\label{Eq:Eq25}`, `Manuscript.tex:329`), retaining arbitrary per-access-point fronthaul power
$P_{\mathrm{fh}, m}$ and deployment cost $\mu_m$ under the full-allocation partition
$M_{\mathrm{FSO}} = M - M_{\mathrm{OF}}$. -/
noncomputable def p2GeneralObjective {M K : ℕ} (B_s ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq P_AP P_0 P_fh μ : Fin M → ℝ)
    (C_FSO : ℝ) (M_OF : ℕ) (N : ℝ) : ℝ :=
  energyEfficiency B_s ρ_u η β δSq
    (apQuantizationDistortion ρ_u η β δSq (apFronthaulCapacity (M - M_OF) C_FSO N))
    P_AP (apFronthaulCapacity (M - M_OF) C_FSO N) P_fh P_0 μ

/-- Definitional expansion of `p2GeneralObjective`. -/
theorem p2GeneralObjective_def {M K : ℕ} (B_s ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq P_AP P_0 P_fh μ : Fin M → ℝ)
    (C_FSO : ℝ) (M_OF : ℕ) (N : ℝ) :
    p2GeneralObjective B_s ρ_u η β δSq P_AP P_0 P_fh μ C_FSO M_OF N =
      energyEfficiency B_s ρ_u η β δSq
        (apQuantizationDistortion ρ_u η β δSq (apFronthaulCapacity (M - M_OF) C_FSO N))
        P_AP (apFronthaulCapacity (M - M_OF) C_FSO N) P_fh P_0 μ := by rfl

/-- Objective function of optimization problem $\mathcal{P}_2$ (Equation (17)
`\label{Eq:Eq25}`), obtained by substituting the full-allocation fronthaul partition
$M_{\mathrm{FSO}} = M - M_{\mathrm{OF}}$ into `energyEfficiency` with uniform FSO/OF
fronthaul power and cost parameters. -/
noncomputable def p2Objective {M K : ℕ} (B_s ρ_u : ℝ) (η : Fin K → ℝ) (β : Fin M → Fin K → ℝ)
    (δSq P_AP P_0 : Fin M → ℝ) (C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF : ℝ)
    (M_OF : ℕ) (N : ℝ) : ℝ :=
  energyEfficiency B_s ρ_u η β δSq
    (apQuantizationDistortion ρ_u η β δSq (apFronthaulCapacity (M - M_OF) C_FSO N))
    P_AP (apFronthaulCapacity (M - M_OF) C_FSO N)
    (fun m ↦ if m.1 < M - M_OF then P_fh_FSO else P_fh_OF) P_0
    (fun m ↦ if m.1 < M - M_OF then μ_FSO else μ_OF)

/-- Definitional expansion of `p2Objective`. -/
theorem p2Objective_def {M K : ℕ} (B_s ρ_u : ℝ) (η : Fin K → ℝ) (β : Fin M → Fin K → ℝ)
    (δSq P_AP P_0 : Fin M → ℝ) (C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF : ℝ)
    (M_OF : ℕ) (N : ℝ) :
    p2Objective B_s ρ_u η β δSq P_AP P_0 C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF M_OF N =
      energyEfficiency B_s ρ_u η β δSq
        (apQuantizationDistortion ρ_u η β δSq (apFronthaulCapacity (M - M_OF) C_FSO N))
        P_AP (apFronthaulCapacity (M - M_OF) C_FSO N)
        (fun m ↦ if m.1 < M - M_OF then P_fh_FSO else P_fh_OF) P_0
        (fun m ↦ if m.1 < M - M_OF then μ_FSO else μ_OF) := by rfl

/-- Specialization of the general per-AP objective `p2GeneralObjective` (`Manuscript.tex:329`)
to uniform FSO/fiber fronthaul power and deployment cost parameters (`Manuscript.tex:337`) yields
`p2Objective`. -/
theorem p2GeneralObjective_eq_p2Objective {M K : ℕ} (B_s ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq P_AP P_0 : Fin M → ℝ)
    (C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF : ℝ) (M_OF : ℕ) (N : ℝ) :
    p2GeneralObjective B_s ρ_u η β δSq P_AP P_0
        (fun m ↦ if m.1 < M - M_OF then P_fh_FSO else P_fh_OF)
        (fun m ↦ if m.1 < M - M_OF then μ_FSO else μ_OF) C_FSO M_OF N =
      p2Objective B_s ρ_u η β δSq P_AP P_0 C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF M_OF N := by
  rw [p2GeneralObjective_def, p2Objective_def]

/-- Desired-signal power parameter $L_1 = M^2 \rho_u \eta \beta^2$ under homogeneous large-scale
fading $\beta$ and uniform power control $\eta$. -/
noncomputable def paramL1 (M ρ_u η β : ℝ) : ℝ := M ^ 2 * ρ_u * η * β ^ 2

/-- Definitional expansion of `paramL1`. -/
theorem paramL1_def (M ρ_u η β : ℝ) : paramL1 M ρ_u η β = M ^ 2 * ρ_u * η * β ^ 2 := by rfl

/-- Unquantized interference-plus-thermal-noise denominator parameter
$L_2 = M K \rho_u \eta \beta^2 + M \delta^2 \beta$. -/
noncomputable def paramL2 (M K ρ_u η β δSq : ℝ) : ℝ := M * K * ρ_u * η * β ^ 2 + M * δSq * β

/-- Definitional expansion of `paramL2`. -/
theorem paramL2_def (M K ρ_u η β δSq : ℝ) :
    paramL2 M K ρ_u η β δSq = M * K * ρ_u * η * β ^ 2 + M * δSq * β := by rfl

/-- Per-AP FSO quantization distortion weight
$\alpha_{\mathrm{FSO}} = \frac{K \rho_u \eta \beta + \delta^2}{2^{C_{\mathrm{FSO}}} - 1} \beta$. -/
noncomputable def alphaFSO (K ρ_u η β δSq C_FSO : ℝ) : ℝ :=
  ((K * ρ_u * η * β + δSq) / ((2 : ℝ) ^ C_FSO - 1)) * β

/-- Definitional expansion of `alphaFSO`. -/
theorem alphaFSO_def (K ρ_u η β δSq C_FSO : ℝ) :
    alphaFSO K ρ_u η β δSq C_FSO =
      ((K * ρ_u * η * β + δSq) / ((2 : ℝ) ^ C_FSO - 1)) * β := by rfl

/-- Unscaled per-AP optical-fiber quantization distortion weight
$\alpha_{\mathrm{OF}} = (K \rho_u \eta \beta + \delta^2) \beta$. -/
noncomputable def alphaOF (K ρ_u η β δSq : ℝ) : ℝ := (K * ρ_u * η * β + δSq) * β

/-- Definitional expansion of `alphaOF`. -/
theorem alphaOF_def (K ρ_u η β δSq : ℝ) :
    alphaOF K ρ_u η β δSq = (K * ρ_u * η * β + δSq) * β := by rfl

/-- Traffic-independent network power parameter
$\Gamma_{ep} = K \rho_u \eta + \sum_{m=1}^M (P_m + P_{0,m})$. -/
noncomputable def gammaEp {M : ℕ} (K ρ_u η : ℝ) (P_AP P_0 : Fin M → ℝ) : ℝ :=
  K * ρ_u * η + ∑ m : Fin M, (P_AP m + P_0 m)

/-- Definitional expansion of `gammaEp`. -/
theorem gammaEp_def {M : ℕ} (K ρ_u η : ℝ) (P_AP P_0 : Fin M → ℝ) :
    gammaEp K ρ_u η P_AP P_0 = K * ρ_u * η + ∑ m : Fin M, (P_AP m + P_0 m) := by rfl

/-- Per-AP FSO fronthaul power-plus-cost parameter
$\Gamma_{\mathrm{FSO}} = C_{\mathrm{FSO}} (B_s P_{\mathrm{fh,FSO}} + \mu_{\mathrm{FSO}})$. -/
noncomputable def gammaFSO (B_s C_FSO P_fh_FSO μ_FSO : ℝ) : ℝ :=
  C_FSO * (B_s * P_fh_FSO + μ_FSO)

/-- Definitional expansion of `gammaFSO`. -/
theorem gammaFSO_def (B_s C_FSO P_fh_FSO μ_FSO : ℝ) :
    gammaFSO B_s C_FSO P_fh_FSO μ_FSO = C_FSO * (B_s * P_fh_FSO + μ_FSO) := by rfl

/-- Per-AP optical-fiber fronthaul power-plus-cost base parameter
$\Gamma_{\mathrm{OF}} = C_{\mathrm{FSO}} (B_s P_{\mathrm{fh,OF}} + \mu_{\mathrm{OF}})$. -/
noncomputable def gammaOF (B_s C_FSO P_fh_OF μ_OF : ℝ) : ℝ := C_FSO * (B_s * P_fh_OF + μ_OF)

/-- Definitional expansion of `gammaOF`. -/
theorem gammaOF_def (B_s C_FSO P_fh_OF μ_OF : ℝ) :
    gammaOF B_s C_FSO P_fh_OF μ_OF = C_FSO * (B_s * P_fh_OF + μ_OF) := by rfl

/-- Algebraic factorization $L_2 = M \alpha_{\mathrm{OF}}$. -/
theorem paramL2_eq_mul_alphaOF (M K ρ_u η β δSq : ℝ) :
    paramL2 M K ρ_u η β δSq = M * alphaOF K ρ_u η β δSq := by
  rw [paramL2_def, alphaOF_def]; ring

/-- Algebraic relation $\alpha_{\mathrm{FSO}} = \alpha_{\mathrm{OF}} / (2^{C_{\mathrm{FSO}}} - 1)$
linking the FSO and optical-fiber quantization distortion weights. -/
theorem alphaFSO_eq_alphaOF_div (K ρ_u η β δSq C_FSO : ℝ) :
    alphaFSO K ρ_u η β δSq C_FSO = alphaOF K ρ_u η β δSq / ((2 : ℝ) ^ C_FSO - 1) := by
  rw [alphaFSO_def, alphaOF_def, div_mul_eq_mul_div]

/-- Positivity of `paramL1` when $M \ne 0$, $\rho_u > 0$, $\eta > 0$, and $\beta \ne 0$. -/
theorem paramL1_pos {M ρ_u η β : ℝ} (hM : M ≠ 0) (hρ : 0 < ρ_u) (hη : 0 < η) (hβ : β ≠ 0) :
    0 < paramL1 M ρ_u η β := by rw [paramL1_def]; positivity

/-- Positivity of `alphaOF` when $K \ge 0$, $\rho_u \ge 0$, $\eta \ge 0$, $\beta > 0$, and
$\delta^2 > 0$. -/
theorem alphaOF_pos {K ρ_u η β δSq : ℝ}
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ_u) (hη : 0 ≤ η) (hβ : 0 < β) (hδ : 0 < δSq) :
    0 < alphaOF K ρ_u η β δSq := by
  rw [alphaOF_def]
  have h1 : 0 ≤ K * ρ_u * η * β := by positivity
  exact mul_pos (by linarith) hβ

/-- Positivity of `paramL2` when $M > 0$, $K \ge 0$, $\rho_u \ge 0$, $\eta \ge 0$, $\beta > 0$,
and $\delta^2 > 0$. -/
theorem paramL2_pos {M K ρ_u η β δSq : ℝ}
    (hM : 0 < M) (hK : 0 ≤ K) (hρ : 0 ≤ ρ_u) (hη : 0 ≤ η) (hβ : 0 < β) (hδ : 0 < δSq) :
    0 < paramL2 M K ρ_u η β δSq := by
  rw [paramL2_eq_mul_alphaOF]; exact mul_pos hM (alphaOF_pos hK hρ hη hβ hδ)

/-- Positivity of `alphaFSO` when $K \ge 0$, $\rho_u \ge 0$, $\eta \ge 0$, $\beta > 0$,
$\delta^2 > 0$, and $C_{\mathrm{FSO}} > 0$. -/
theorem alphaFSO_pos {K ρ_u η β δSq C_FSO : ℝ}
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ_u) (hη : 0 ≤ η) (hβ : 0 < β) (hδ : 0 < δSq) (hC : 0 < C_FSO) :
    0 < alphaFSO K ρ_u η β δSq C_FSO := by
  rw [alphaFSO_eq_alphaOF_div]
  exact div_pos (alphaOF_pos hK hρ hη hβ hδ)
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hC))

/-- Positivity of `gammaEp` when $K > 0$, $\rho_u > 0$, $\eta > 0$, and the per-AP circuit and
constant fronthaul powers are nonnegative. -/
theorem gammaEp_pos {M : ℕ} {K ρ_u η : ℝ} {P_AP P_0 : Fin M → ℝ}
    (hK : 0 < K) (hρ : 0 < ρ_u) (hη : 0 < η)
    (hPAP : ∀ m, 0 ≤ P_AP m) (hP0 : ∀ m, 0 ≤ P_0 m) :
    0 < gammaEp K ρ_u η P_AP P_0 := by
  rw [gammaEp_def]
  have hsum : 0 ≤ ∑ m : Fin M, (P_AP m + P_0 m) :=
    Finset.sum_nonneg fun m _ ↦ add_nonneg (hPAP m) (hP0 m)
  have hprod : 0 < K * ρ_u * η := by positivity
  linarith

/-- Positivity of `gammaFSO` when $C_{\mathrm{FSO}} > 0$, $B_s \ge 0$,
$P_{\mathrm{fh,FSO}} \ge 0$, and $\mu_{\mathrm{FSO}} > 0$. -/
theorem gammaFSO_pos {B_s C_FSO P_fh_FSO μ_FSO : ℝ}
    (hB : 0 ≤ B_s) (hC : 0 < C_FSO) (hPfh : 0 ≤ P_fh_FSO) (hμ : 0 < μ_FSO) :
    0 < gammaFSO B_s C_FSO P_fh_FSO μ_FSO := by
  rw [gammaFSO_def]; exact mul_pos hC (by linarith [mul_nonneg hB hPfh])

/-- Positivity of `gammaOF` when $C_{\mathrm{FSO}} > 0$, $B_s \ge 0$,
$P_{\mathrm{fh,OF}} \ge 0$, and $\mu_{\mathrm{OF}} > 0$. -/
theorem gammaOF_pos {B_s C_FSO P_fh_OF μ_OF : ℝ}
    (hB : 0 ≤ B_s) (hC : 0 < C_FSO) (hPfh : 0 ≤ P_fh_OF) (hμ : 0 < μ_OF) :
    0 < gammaOF B_s C_FSO P_fh_OF μ_OF := by
  rw [gammaOF_def]; exact mul_pos hC (by linarith [mul_nonneg hB hPfh])

/-- Objective function of optimization problem $\mathcal{P}_3$ expressing the network energy
efficiency under homogeneous channel and link parameters in terms of $M_{\mathrm{OF}}$ and $N$. -/
noncomputable def p3Objective
    (K B_s M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ) : ℝ :=
  (K * B_s *
    Real.logb 2
      (1 + L1 / (L2 + (M - M_OF) * α_FSO + M_OF * (α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1))))) /
    (Γ_ep + (M - M_OF) * Γ_FSO + N * M_OF * Γ_OF)

/-- Definitional expansion of `p3Objective`. -/
theorem p3Objective_def
    (K B_s M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ) :
    p3Objective K B_s M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO =
      (K * B_s *
        Real.logb 2
          (1 + L1 / (L2 + (M - M_OF) * α_FSO + M_OF * (α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1))))) /
        (Γ_ep + (M - M_OF) * Γ_FSO + N * M_OF * Γ_OF) := by rfl

/-- At the boundary value $N = 0$, $2^{0 \cdot C_{\mathrm{FSO}}} - 1 = 0$, so Lean's totalized
division `_ / 0 = 0` makes `α_OF / ((2 : ℝ) ^ (0 * C_FSO) - 1)` vanish identically in
`p3Objective`. -/
theorem p3Objective_N_zero
    (K B_s M M_OF L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ) :
    (2 : ℝ) ^ ((0 : ℝ) * C_FSO) - 1 = 0 ∧
      p3Objective K B_s M M_OF 0 L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO =
        (K * B_s * Real.logb 2 (1 + L1 / (L2 + (M - M_OF) * α_FSO))) /
          (Γ_ep + (M - M_OF) * Γ_FSO) := by
  have hpow : (2 : ℝ) ^ ((0 : ℝ) * C_FSO) - 1 = 0 := by simp
  refine ⟨hpow, ?_⟩
  rw [p3Objective_def, hpow, div_zero, mul_zero, add_zero, zero_mul, zero_mul, add_zero]

/-- Totalization artifact witness at $N = 0$: when $M_{\mathrm{OF}} > 0$ and all physical
parameters are positive with $L_2 + (M - M_{\mathrm{OF}}) \alpha_{\mathrm{FSO}} > 0$ and
$\Gamma_{ep} + (M - M_{\mathrm{OF}}) \Gamma_{\mathrm{FSO}} > 0$, `p3Objective` at the
unphysical endpoint $N = 0$ strictly exceeds `p3Objective` at any $N > 0$ because Lean
totalizes `_ / 0 = 0` at $N = 0$ (eliminating fiber quantization noise while paying zero fiber
power and cost). -/
theorem p3Objective_N_zero_totalization_artifact
    {K B_s M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ}
    (hK : 0 < K) (hB : 0 < B_s) (hMOF : 0 < M_OF) (hN : 0 < N) (hC : 0 < C_FSO)
    (hL1 : 0 < L1) (hbase : 0 < L2 + (M - M_OF) * α_FSO) (hαOF : 0 < α_OF)
    (hΓbase : 0 < Γ_ep + (M - M_OF) * Γ_FSO) (hΓOF : 0 < Γ_OF) :
    p3Objective K B_s M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO <
      p3Objective K B_s M M_OF 0 L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO := by
  rw [(p3Objective_N_zero K B_s M M_OF L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO).2,
    p3Objective_def]
  have hpow : 0 < (2 : ℝ) ^ (N * C_FSO) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos hN hC))
  have hfiber_pos : 0 < M_OF * (α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1)) :=
    mul_pos hMOF (div_pos hαOF hpow)
  have hdenN : L2 + (M - M_OF) * α_FSO <
      L2 + (M - M_OF) * α_FSO + M_OF * (α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1)) :=
    lt_add_of_pos_right _ hfiber_pos
  have hsinr_lt :
      1 + L1 / (L2 + (M - M_OF) * α_FSO + M_OF * (α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1))) <
        1 + L1 / (L2 + (M - M_OF) * α_FSO) := by
    have hdiv := div_lt_div_of_pos_left hL1 hbase hdenN
    gcongr
  have harg_pos :
      0 < 1 + L1 / (L2 + (M - M_OF) * α_FSO + M_OF * (α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1))) :=
    add_pos zero_lt_one (div_pos hL1 (lt_trans hbase hdenN))
  have hlog_lt :
      Real.logb 2
          (1 + L1 / (L2 + (M - M_OF) * α_FSO + M_OF * (α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1)))) <
        Real.logb 2 (1 + L1 / (L2 + (M - M_OF) * α_FSO)) :=
    Real.logb_lt_logb (by norm_num) harg_pos hsinr_lt
  have hnum_lt :
      K * B_s *
          Real.logb 2
            (1 + L1 / (L2 + (M - M_OF) * α_FSO + M_OF * (α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1)))) <
        K * B_s * Real.logb 2 (1 + L1 / (L2 + (M - M_OF) * α_FSO)) :=
    mul_lt_mul_of_pos_left hlog_lt (mul_pos hK hB)
  have hnum0_pos :
      0 < K * B_s * Real.logb 2 (1 + L1 / (L2 + (M - M_OF) * α_FSO)) :=
    mul_pos (mul_pos hK hB)
      (Real.logb_pos (by norm_num) (lt_add_of_pos_right 1 (div_pos hL1 hbase)))
  have hcost_lt : Γ_ep + (M - M_OF) * Γ_FSO < Γ_ep + (M - M_OF) * Γ_FSO + N * M_OF * Γ_OF :=
    lt_add_of_pos_right _ (mul_pos (mul_pos hN hMOF) hΓOF)
  exact lt_trans (div_lt_div_of_pos_right hnum_lt (lt_trans hΓbase hcost_lt))
    (div_lt_div_of_pos_left hnum0_pos hΓbase hcost_lt)

/-- Exact reduction of the multi-AP, multi-user network energy efficiency `energyEfficiency` to
`p3Objective` when all access links experience homogeneous large-scale fading $\beta$, all users
have equal power control $\eta$, all access points have equal thermal noise variance $\delta^2$,
and FSO/fiber fronthaul links share uniform power and cost coefficients across `M_FSO` FSO links
and `M_OF = M - M_FSO` optical-fiber links. -/
theorem energyEfficiency_eq_p3Objective {M K M_FSO M_OF : ℕ}
    (hM : M_FSO ≤ M) (hOF : M_OF = M - M_FSO)
    (C_FSO N B_s ρ_u η β δSq P_fh_FSO P_fh_OF μ_FSO μ_OF : ℝ) (P_AP P_0 : Fin M → ℝ) :
    energyEfficiency B_s ρ_u (fun _ : Fin K ↦ η) (fun _ _ ↦ β) (fun _ ↦ δSq)
        (apQuantizationDistortion ρ_u (fun _ : Fin K ↦ η) (fun _ _ ↦ β)
          (fun _ ↦ δSq) (apFronthaulCapacity M_FSO C_FSO N))
        P_AP (apFronthaulCapacity M_FSO C_FSO N)
        (fun m ↦ if m.1 < M_FSO then P_fh_FSO else P_fh_OF)
        P_0
        (fun m ↦ if m.1 < M_FSO then μ_FSO else μ_OF) =
      p3Objective (K : ℝ) B_s (M : ℝ) (M_OF : ℝ) N
        (paramL1 (M : ℝ) ρ_u η β)
        (paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq)
        (alphaFSO (K : ℝ) ρ_u η β δSq C_FSO)
        (alphaOF (K : ℝ) ρ_u η β δSq)
        (gammaEp (K : ℝ) ρ_u η P_AP P_0)
        (gammaFSO B_s C_FSO P_fh_FSO μ_FSO)
        (gammaOF B_s C_FSO P_fh_OF μ_OF)
        C_FSO := by
  have hMFSO : (M_FSO : ℝ) = (M : ℝ) - (M_OF : ℝ) := by
    have hadd : M_FSO + M_OF = M := by omega
    have hcast : (M_FSO : ℝ) + (M_OF : ℝ) = (M : ℝ) := by exact_mod_cast hadd
    linarith
  have hD_sum :
      ∑ m : Fin M,
          apQuantizationDistortion ρ_u (fun _ : Fin K ↦ η) (fun _ _ ↦ β)
            (fun _ ↦ δSq) (apFronthaulCapacity M_FSO C_FSO N) m * β =
        ((M : ℝ) - (M_OF : ℝ)) * alphaFSO (K : ℝ) ρ_u η β δSq C_FSO +
          (M_OF : ℝ) *
            (alphaOF (K : ℝ) ρ_u η β δSq / ((2 : ℝ) ^ (N * C_FSO) - 1)) := by
    have hcongr :
        (fun m : Fin M ↦
          apQuantizationDistortion ρ_u (fun _ : Fin K ↦ η) (fun _ _ ↦ β)
            (fun _ ↦ δSq) (apFronthaulCapacity M_FSO C_FSO N) m * β) =
        fun m : Fin M ↦
          if m.1 < M_FSO then alphaFSO (K : ℝ) ρ_u η β δSq C_FSO
          else alphaOF (K : ℝ) ρ_u η β δSq / ((2 : ℝ) ^ (N * C_FSO) - 1) := by
      ext m
      simp only [apQuantizationDistortion_def, optimalQuantizationDistortion_def,
        apFronthaulCapacity_def, fiberFronthaulCapacity_def, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, alphaFSO_def, alphaOF_def]
      split_ifs <;> ring
    rw [hcongr, sum_fin_ite_lt_of_eq_sub hM hOF, hMFSO]
  have hSINR (k : Fin K) :
      uplinkSINR ρ_u (fun _ : Fin K ↦ η) (fun _ _ ↦ β) (fun _ ↦ δSq)
          (apQuantizationDistortion ρ_u (fun _ : Fin K ↦ η) (fun _ _ ↦ β)
            (fun _ ↦ δSq) (apFronthaulCapacity (M := M) M_FSO C_FSO N)) k =
        paramL1 (M : ℝ) ρ_u η β /
          (paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq +
            ((M : ℝ) - (M_OF : ℝ)) * alphaFSO (K : ℝ) ρ_u η β δSq C_FSO +
            (M_OF : ℝ) *
              (alphaOF (K : ℝ) ρ_u η β δSq / ((2 : ℝ) ^ (N * C_FSO) - 1))) := by
    rw [uplinkSINR_def]
    have hnum : ρ_u * η * (∑ _m : Fin M, β) ^ 2 = paramL1 (M : ℝ) ρ_u η β := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, paramL1_def]
      ring
    have hden :
        ∑ m : Fin M,
            (ρ_u * (∑ _k' : Fin K, η * β) + δSq +
              apQuantizationDistortion ρ_u (fun _ : Fin K ↦ η) (fun _ _ ↦ β)
                (fun _ ↦ δSq) (apFronthaulCapacity (M := M) M_FSO C_FSO N) m) * β =
          paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq +
            ((M : ℝ) - (M_OF : ℝ)) * alphaFSO (K : ℝ) ρ_u η β δSq C_FSO +
            (M_OF : ℝ) *
              (alphaOF (K : ℝ) ρ_u η β δSq / ((2 : ℝ) ^ (N * C_FSO) - 1)) := by
      have hsplit :
          (fun m : Fin M ↦
            (ρ_u * (∑ _k' : Fin K, η * β) + δSq +
              apQuantizationDistortion ρ_u (fun _ : Fin K ↦ η) (fun _ _ ↦ β)
                (fun _ ↦ δSq) (apFronthaulCapacity (M := M) M_FSO C_FSO N) m) * β) =
          fun m : Fin M ↦
            (ρ_u * ((K : ℝ) * (η * β)) + δSq) * β +
              apQuantizationDistortion ρ_u (fun _ : Fin K ↦ η) (fun _ _ ↦ β)
                (fun _ ↦ δSq) (apFronthaulCapacity (M := M) M_FSO C_FSO N) m * β := by
        ext m; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [hsplit, Finset.sum_add_distrib, hD_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, paramL2_def]
      ring
    rw [hnum, hden]
  have hRate :
      B_s * uplinkSumRate ρ_u (fun _ : Fin K ↦ η) (fun _ _ ↦ β) (fun _ ↦ δSq)
          (apQuantizationDistortion ρ_u (fun _ : Fin K ↦ η) (fun _ _ ↦ β)
            (fun _ ↦ δSq) (apFronthaulCapacity (M := M) M_FSO C_FSO N)) =
        (K : ℝ) * B_s *
          Real.logb 2
            (1 + paramL1 (M : ℝ) ρ_u η β /
              (paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq +
                ((M : ℝ) - (M_OF : ℝ)) * alphaFSO (K : ℝ) ρ_u η β δSq C_FSO +
                (M_OF : ℝ) *
                  (alphaOF (K : ℝ) ρ_u η β δSq / ((2 : ℝ) ^ (N * C_FSO) - 1)))) := by
    rw [uplinkSumRate_def]; simp_rw [uplinkAchievableRate_def, hSINR]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hPowerCost :
      networkPowerConsumption B_s ρ_u (fun _ : Fin K ↦ η) P_AP (apFronthaulCapacity M_FSO C_FSO N)
          (fun m ↦ if m.1 < M_FSO then P_fh_FSO else P_fh_OF) P_0 +
        fronthaulDeploymentCost (apFronthaulCapacity (M := M) M_FSO C_FSO N)
          (fun m ↦ if m.1 < M_FSO then μ_FSO else μ_OF) =
      gammaEp (K : ℝ) ρ_u η P_AP P_0 +
        ((M : ℝ) - (M_OF : ℝ)) * gammaFSO B_s C_FSO P_fh_FSO μ_FSO +
        N * (M_OF : ℝ) * gammaOF B_s C_FSO P_fh_OF μ_OF := by
    rw [networkPowerConsumption_def, fronthaulDeploymentCost_def,
      sum_apFronthaulCapacity_mul_ite hM hOF C_FSO N P_fh_FSO P_fh_OF,
      sum_apFronthaulCapacity_mul_ite hM hOF C_FSO N μ_FSO μ_OF,
      gammaEp_def, gammaFSO_def, gammaOF_def, Finset.sum_add_distrib, hMFSO,
      fiberFronthaulCapacity_def]
    simp only [userTransmitPower_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  rw [energyEfficiency_def, p3Objective_def, hRate, hPowerCost]

/-- Exact reduction of `p2Objective` (Equation (17) `\label{Eq:Eq25}`) to `p3Objective`
(Equation (18) `\label{Eq:Eq26}`) for `M_OF ≤ M` under homogeneous channel, noise, power, and
fronthaul parameters. -/
theorem p2Objective_eq_p3Objective {M K M_OF : ℕ} (hM : M_OF ≤ M)
    (B_s ρ_u η₀ β₀ δSq₀ : ℝ) (P_AP P_0 : Fin M → ℝ)
    (C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF N : ℝ) :
    p2Objective B_s ρ_u (fun _ : Fin K ↦ η₀) (fun _ _ ↦ β₀) (fun _ ↦ δSq₀) P_AP P_0
        C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF M_OF N =
      p3Objective (K : ℝ) B_s (M : ℝ) (M_OF : ℝ) N
        (paramL1 (M : ℝ) ρ_u η₀ β₀)
        (paramL2 (M : ℝ) (K : ℝ) ρ_u η₀ β₀ δSq₀)
        (alphaFSO (K : ℝ) ρ_u η₀ β₀ δSq₀ C_FSO)
        (alphaOF (K : ℝ) ρ_u η₀ β₀ δSq₀)
        (gammaEp (K : ℝ) ρ_u η₀ P_AP P_0)
        (gammaFSO B_s C_FSO P_fh_FSO μ_FSO)
        (gammaOF B_s C_FSO P_fh_OF μ_OF)
        C_FSO := by
  rw [p2Objective_def]
  exact energyEfficiency_eq_p3Objective (Nat.sub_le M M_OF) (Nat.sub_sub_self hM).symm
    C_FSO N B_s ρ_u η₀ β₀ δSq₀ P_fh_FSO P_fh_OF μ_FSO μ_OF P_AP P_0

/-- Predicate stating that $(M_{\mathrm{FSO}}, M_{\mathrm{OF}}, N)$ maximizes `obj` over
discrete AP counts $(M_{\mathrm{FSO}}', M_{\mathrm{OF}}' : \mathbb{N})$ and capacity ratio
$N' : \mathbb{R}$ satisfying the $\mathcal{P}_1$ feasible set `IsFeasibleP1 M`. -/
def IsMaximizerP1 (obj : ℕ → ℕ → ℝ → ℝ) (M M_FSO M_OF : ℕ) (N : ℝ) : Prop :=
  IsFeasibleP1 M (M_FSO : ℝ) (M_OF : ℝ) N ∧
    ∀ M_FSO' M_OF' : ℕ, ∀ N' : ℝ, IsFeasibleP1 M (M_FSO' : ℝ) (M_OF' : ℝ) N' →
      obj M_FSO' M_OF' N' ≤ obj M_FSO M_OF N

/-- Definitional expansion of `IsMaximizerP1`. -/
theorem isMaximizerP1_def (obj : ℕ → ℕ → ℝ → ℝ) (M M_FSO M_OF : ℕ) (N : ℝ) :
    IsMaximizerP1 obj M M_FSO M_OF N =
      (IsFeasibleP1 M (M_FSO : ℝ) (M_OF : ℝ) N ∧
        ∀ M_FSO' M_OF' : ℕ, ∀ N' : ℝ, IsFeasibleP1 M (M_FSO' : ℝ) (M_OF' : ℝ) N' →
          obj M_FSO' M_OF' N' ≤ obj M_FSO M_OF N) := by rfl

/-- Characterization of maximizers for problem $\mathcal{P}_1$. -/
theorem isMaximizerP1_iff (obj : ℕ → ℕ → ℝ → ℝ) (M M_FSO M_OF : ℕ) (N : ℝ) :
    IsMaximizerP1 obj M M_FSO M_OF N ↔
      IsFeasibleP1 M (M_FSO : ℝ) (M_OF : ℝ) N ∧
        ∀ M_FSO' M_OF' : ℕ, ∀ N' : ℝ, IsFeasibleP1 M (M_FSO' : ℝ) (M_OF' : ℝ) N' →
          obj M_FSO' M_OF' N' ≤ obj M_FSO M_OF N := by rfl

/-- Predicate stating that $(M_{\mathrm{OF}}, N)$ maximizes `obj` over discrete fiber AP counts
$(M_{\mathrm{OF}}' : \mathbb{N})$ and capacity ratio $N' : \mathbb{R}$ satisfying the
$\mathcal{P}_2$ feasible set `IsFeasibleP2 M`. -/
def IsMaximizerP2 (obj : ℕ → ℝ → ℝ) (M M_OF : ℕ) (N : ℝ) : Prop :=
  IsFeasibleP2 M (M_OF : ℝ) N ∧
    ∀ M_OF' : ℕ, ∀ N' : ℝ, IsFeasibleP2 M (M_OF' : ℝ) N' → obj M_OF' N' ≤ obj M_OF N

/-- Definitional expansion of `IsMaximizerP2`. -/
theorem isMaximizerP2_def (obj : ℕ → ℝ → ℝ) (M M_OF : ℕ) (N : ℝ) :
    IsMaximizerP2 obj M M_OF N =
      (IsFeasibleP2 M (M_OF : ℝ) N ∧
        ∀ M_OF' : ℕ, ∀ N' : ℝ, IsFeasibleP2 M (M_OF' : ℝ) N' →
          obj M_OF' N' ≤ obj M_OF N) := by rfl

/-- Characterization of maximizers for problem $\mathcal{P}_2$. -/
theorem isMaximizerP2_iff (obj : ℕ → ℝ → ℝ) (M M_OF : ℕ) (N : ℝ) :
    IsMaximizerP2 obj M M_OF N ↔
      IsFeasibleP2 M (M_OF : ℝ) N ∧
        ∀ M_OF' : ℕ, ∀ N' : ℝ, IsFeasibleP2 M (M_OF' : ℝ) N' →
          obj M_OF' N' ≤ obj M_OF N := by rfl

/-- Predicate stating that $(M_{\mathrm{OF}}, N)$ maximizes `p3Objective` over the
$\mathcal{P}_2$ feasible set `IsFeasibleP2 M`. -/
def IsMaximizerP3
    (M : ℕ) (K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ) : Prop :=
  IsFeasibleP2 M M_OF N ∧
    ∀ M_OF' N' : ℝ, IsFeasibleP2 M M_OF' N' →
      p3Objective K B_s (M : ℝ) M_OF' N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≤
        p3Objective K B_s (M : ℝ) M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO

/-- Definitional expansion of `IsMaximizerP3`. -/
theorem isMaximizerP3_def
    (M : ℕ) (K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ) :
    IsMaximizerP3 M K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N =
      (IsFeasibleP2 M M_OF N ∧
        ∀ M_OF' N' : ℝ, IsFeasibleP2 M M_OF' N' →
          p3Objective K B_s (M : ℝ) M_OF' N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≤
            p3Objective K B_s (M : ℝ) M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO) := by
  rfl

/-- Characterization of maximizers for problem $\mathcal{P}_3$. -/
theorem isMaximizerP3_iff
    (M : ℕ) (K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ) :
    IsMaximizerP3 M K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N ↔
      IsFeasibleP2 M M_OF N ∧
        ∀ M_OF' N' : ℝ, IsFeasibleP2 M M_OF' N' →
          p3Objective K B_s (M : ℝ) M_OF' N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≤
            p3Objective K B_s (M : ℝ) M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO := by
  rfl

/-- Predicate stating that $(M_{\mathrm{OF}}, N)$ maximizes `p3Objective` over the
positive-capacity-ratio feasible set `IsFeasibleP2Pos M` ($0 \le M_{\mathrm{OF}} \le M$ and
$0 < N$). -/
def IsMaximizerP3Pos
    (M : ℕ) (K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ) : Prop :=
  IsFeasibleP2Pos M M_OF N ∧
    ∀ M_OF' N' : ℝ, IsFeasibleP2Pos M M_OF' N' →
      p3Objective K B_s (M : ℝ) M_OF' N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≤
        p3Objective K B_s (M : ℝ) M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO

/-- Definitional expansion of `IsMaximizerP3Pos`. -/
theorem isMaximizerP3Pos_def
    (M : ℕ) (K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ) :
    IsMaximizerP3Pos M K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N =
      (IsFeasibleP2Pos M M_OF N ∧
        ∀ M_OF' N' : ℝ, IsFeasibleP2Pos M M_OF' N' →
          p3Objective K B_s (M : ℝ) M_OF' N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≤
            p3Objective K B_s (M : ℝ) M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO) := by
  rfl

/-- Characterization of positive-capacity-ratio maximizers for problem $\mathcal{P}_3$. -/
theorem isMaximizerP3Pos_iff
    (M : ℕ) (K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ) :
    IsMaximizerP3Pos M K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N ↔
      IsFeasibleP2Pos M M_OF N ∧
        ∀ M_OF' N' : ℝ, IsFeasibleP2Pos M M_OF' N' →
          p3Objective K B_s (M : ℝ) M_OF' N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≤
            p3Objective K B_s (M : ℝ) M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO := by
  rfl

/-- Any $\mathcal{P}_3$ maximizer over `IsFeasibleP2` with $0 < N$ restricts to a maximizer
over `IsFeasibleP2Pos`. -/
theorem isMaximizerP3Pos_of_isMaximizerP3
    {M : ℕ} {K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ}
    (hmax : IsMaximizerP3 M K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N) (hN : 0 < N) :
    IsMaximizerP3Pos M K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N :=
  ⟨⟨hmax.1.1, hmax.1.2.1, hN⟩,
    fun M_OF' N' h' ↦ hmax.2 M_OF' N' (isFeasibleP2_of_isFeasibleP2Pos h')⟩

/-! ### Section II Full-Partition Model (`M_FSO + M_OF = M`) -/

/-- Energy efficiency objective of problem $\mathcal{P}_1$ under Section II's full-partition
model ($M_{\mathrm{OF}} = M - M_{\mathrm{FSO}}$), where the first $M_{\mathrm{FSO}}$ access
points use FSO fronthaul links and the remaining $M - M_{\mathrm{FSO}}$ access points use
optical-fiber fronthaul links. -/
noncomputable def p1PartitionObjective {M K : ℕ} (B_s ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq P_AP P_0 : Fin M → ℝ)
    (C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF : ℝ) (M_FSO : ℕ) (N : ℝ) : ℝ :=
  energyEfficiency B_s ρ_u η β δSq
    (apQuantizationDistortion ρ_u η β δSq (apFronthaulCapacity M_FSO C_FSO N))
    P_AP (apFronthaulCapacity M_FSO C_FSO N)
    (fun m ↦ if m.1 < M_FSO then P_fh_FSO else P_fh_OF) P_0
    (fun m ↦ if m.1 < M_FSO then μ_FSO else μ_OF)

/-- Definitional expansion of `p1PartitionObjective`. -/
theorem p1PartitionObjective_def {M K : ℕ} (B_s ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq P_AP P_0 : Fin M → ℝ)
    (C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF : ℝ) (M_FSO : ℕ) (N : ℝ) :
    p1PartitionObjective B_s ρ_u η β δSq P_AP P_0 C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF M_FSO N =
      energyEfficiency B_s ρ_u η β δSq
        (apQuantizationDistortion ρ_u η β δSq (apFronthaulCapacity M_FSO C_FSO N))
        P_AP (apFronthaulCapacity M_FSO C_FSO N)
        (fun m ↦ if m.1 < M_FSO then P_fh_FSO else P_fh_OF) P_0
        (fun m ↦ if m.1 < M_FSO then μ_FSO else μ_OF) := by rfl

/-- Under the Section II full-partition relation $M_{\mathrm{OF}} = M - M_{\mathrm{FSO}}$ with
$M_{\mathrm{FSO}} \le M$, `p1PartitionObjective` at $M_{\mathrm{FSO}}$ coincides identically
with `p2Objective` at $M_{\mathrm{OF}}$ since $M - (M - M_{\mathrm{FSO}}) = M_{\mathrm{FSO}}$. -/
theorem p1PartitionObjective_eq_p2Objective {M K M_FSO M_OF : ℕ}
    (hM : M_FSO ≤ M) (hOF : M_OF = M - M_FSO)
    (B_s ρ_u : ℝ) (η : Fin K → ℝ) (β : Fin M → Fin K → ℝ) (δSq P_AP P_0 : Fin M → ℝ)
    (C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF N : ℝ) :
    p1PartitionObjective B_s ρ_u η β δSq P_AP P_0 C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF
        M_FSO N =
      p2Objective B_s ρ_u η β δSq P_AP P_0 C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF M_OF N := by
  rw [p1PartitionObjective_def, p2Objective_def, show M - M_OF = M_FSO by omega]

/-- Discrete maximizer predicate for problem $\mathcal{P}_1$ over full fronthaul partitions
$(M_{\mathrm{FSO}}, M_{\mathrm{OF}}, N)$ satisfying $M_{\mathrm{FSO}} + M_{\mathrm{OF}} = M$ and
$N \ge 0$. -/
def IsDiscreteMaximizerP1Partition (obj : ℕ → ℕ → ℝ → ℝ) (M M_FSO M_OF : ℕ) (N : ℝ) : Prop :=
  M_FSO + M_OF = M ∧ 0 ≤ N ∧
    ∀ M_FSO' M_OF' : ℕ, ∀ N' : ℝ, M_FSO' + M_OF' = M → 0 ≤ N' →
      obj M_FSO' M_OF' N' ≤ obj M_FSO M_OF N

/-- Definitional expansion of `IsDiscreteMaximizerP1Partition`. -/
theorem isDiscreteMaximizerP1Partition_def
    (obj : ℕ → ℕ → ℝ → ℝ) (M M_FSO M_OF : ℕ) (N : ℝ) :
    IsDiscreteMaximizerP1Partition obj M M_FSO M_OF N =
      (M_FSO + M_OF = M ∧ 0 ≤ N ∧
        ∀ M_FSO' M_OF' : ℕ, ∀ N' : ℝ, M_FSO' + M_OF' = M → 0 ≤ N' →
          obj M_FSO' M_OF' N' ≤ obj M_FSO M_OF N) := by rfl

/-- Characterization of discrete maximizers for the full-partition problem $\mathcal{P}_1$. -/
theorem isDiscreteMaximizerP1Partition_iff
    (obj : ℕ → ℕ → ℝ → ℝ) (M M_FSO M_OF : ℕ) (N : ℝ) :
    IsDiscreteMaximizerP1Partition obj M M_FSO M_OF N ↔
      M_FSO + M_OF = M ∧ 0 ≤ N ∧
        ∀ M_FSO' M_OF' : ℕ, ∀ N' : ℝ, M_FSO' + M_OF' = M → 0 ≤ N' →
          obj M_FSO' M_OF' N' ≤ obj M_FSO M_OF N := by rfl

/-- Discrete maximizer predicate for problem $\mathcal{P}_2$ over integer optical-fiber AP counts
$M_{\mathrm{OF}} \le M$ and capacity ratios $N \ge 0$. -/
def IsDiscreteMaximizerP2 (obj : ℕ → ℝ → ℝ) (M M_OF : ℕ) (N : ℝ) : Prop :=
  M_OF ≤ M ∧ 0 ≤ N ∧
    ∀ M_OF' : ℕ, ∀ N' : ℝ, M_OF' ≤ M → 0 ≤ N' → obj M_OF' N' ≤ obj M_OF N

/-- Definitional expansion of `IsDiscreteMaximizerP2`. -/
theorem isDiscreteMaximizerP2_def (obj : ℕ → ℝ → ℝ) (M M_OF : ℕ) (N : ℝ) :
    IsDiscreteMaximizerP2 obj M M_OF N =
      (M_OF ≤ M ∧ 0 ≤ N ∧
        ∀ M_OF' : ℕ, ∀ N' : ℝ, M_OF' ≤ M → 0 ≤ N' → obj M_OF' N' ≤ obj M_OF N) := by rfl

/-- Characterization of discrete maximizers for problem $\mathcal{P}_2$. -/
theorem isDiscreteMaximizerP2_iff (obj : ℕ → ℝ → ℝ) (M M_OF : ℕ) (N : ℝ) :
    IsDiscreteMaximizerP2 obj M M_OF N ↔
      M_OF ≤ M ∧ 0 ≤ N ∧
        ∀ M_OF' : ℕ, ∀ N' : ℝ, M_OF' ≤ M → 0 ≤ N' → obj M_OF' N' ≤ obj M_OF N := by rfl

/-- Discrete maximizer predicate for problem $\mathcal{P}_3$ over integer optical-fiber AP counts
$M_{\mathrm{OF}} \le M$ and capacity ratios $N \ge 0$. -/
def IsDiscreteMaximizerP3
    (M : ℕ) (K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ)
    (M_OF : ℕ) (N : ℝ) : Prop :=
  M_OF ≤ M ∧ 0 ≤ N ∧
    ∀ M_OF' : ℕ, ∀ N' : ℝ, M_OF' ≤ M → 0 ≤ N' →
      p3Objective K B_s (M : ℝ) (M_OF' : ℝ) N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≤
        p3Objective K B_s (M : ℝ) (M_OF : ℝ) N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO

/-- Definitional expansion of `IsDiscreteMaximizerP3`. -/
theorem isDiscreteMaximizerP3_def
    (M : ℕ) (K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ)
    (M_OF : ℕ) (N : ℝ) :
    IsDiscreteMaximizerP3 M K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N =
      (M_OF ≤ M ∧ 0 ≤ N ∧
        ∀ M_OF' : ℕ, ∀ N' : ℝ, M_OF' ≤ M → 0 ≤ N' →
          p3Objective K B_s (M : ℝ) (M_OF' : ℝ) N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≤
            p3Objective K B_s (M : ℝ) (M_OF : ℝ) N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO) := by
  rfl

/-- Characterization of discrete maximizers for problem $\mathcal{P}_3$. -/
theorem isDiscreteMaximizerP3_iff
    (M : ℕ) (K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ)
    (M_OF : ℕ) (N : ℝ) :
    IsDiscreteMaximizerP3 M K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N ↔
      M_OF ≤ M ∧ 0 ≤ N ∧
        ∀ M_OF' : ℕ, ∀ N' : ℝ, M_OF' ≤ M → 0 ≤ N' →
          p3Objective K B_s (M : ℝ) (M_OF' : ℝ) N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≤
            p3Objective K B_s (M : ℝ) (M_OF : ℝ) N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO := by
  rfl

/-- Equivalence between `IsDiscreteMaximizerP2` and `IsMaximizerP2`, since
`0 ≤ (M_OF : ℝ) ∧ (M_OF : ℝ) ≤ M ↔ M_OF ≤ M`. -/
theorem isDiscreteMaximizerP2_iff_isMaximizerP2
    (obj : ℕ → ℝ → ℝ) (M M_OF : ℕ) (N : ℝ) :
    IsDiscreteMaximizerP2 obj M M_OF N ↔ IsMaximizerP2 obj M M_OF N := by
  rw [isDiscreteMaximizerP2_iff, isMaximizerP2_iff]
  simp only [isFeasibleP2_iff, Nat.cast_nonneg, Nat.cast_le, true_and]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun M' N' h' ↦ h3 M' N' h'.1 h'.2⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun M' N' h1' h2' ↦ h3 M' N' ⟨h1', h2'⟩⟩⟩

/-- Every $\mathcal{P}_1$ maximizer over `M_FSO + M_OF ≤ M` whose allocation is a full partition
`M_FSO + M_OF = M` restricts to `IsDiscreteMaximizerP1Partition`. -/
theorem isDiscreteMaximizerP1Partition_of_isMaximizerP1
    {obj : ℕ → ℕ → ℝ → ℝ} {M M_FSO M_OF : ℕ} {N : ℝ}
    (hmax : IsMaximizerP1 obj M M_FSO M_OF N) (hsum : M_FSO + M_OF = M) :
    IsDiscreteMaximizerP1Partition obj M M_FSO M_OF N := by
  rw [isMaximizerP1_iff, isFeasibleP1_iff] at hmax
  rw [isDiscreteMaximizerP1Partition_iff]
  refine ⟨hsum, hmax.1.2.2.1, fun M_FSO' M_OF' N' hsum' hN' ↦ ?_⟩
  refine hmax.2 M_FSO' M_OF' N' ((isFeasibleP1_iff M (M_FSO' : ℝ) (M_OF' : ℝ) N').mpr
    ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, hN', ?_⟩)
  exact_mod_cast hsum'.le

/-- Unconditioned discrete equivalence between the Section II full-partition formulation of
$\mathcal{P}_1$ ($M_{\mathrm{FSO}} + M_{\mathrm{OF}} = M$) and problem $\mathcal{P}_2$:
$(M_{\mathrm{FSO}}, M_{\mathrm{OF}}, N)$ maximizes `p1PartitionObjective` over all full
partitions if and only if $(M_{\mathrm{OF}}, N)$ maximizes `p2Objective` over $M_{\mathrm{OF}} \le
M$ and $N \ge 0$. -/
theorem isDiscreteMaximizerP1Partition_iff_isDiscreteMaximizerP2
    {M K M_FSO M_OF : ℕ} (hsum : M_FSO + M_OF = M)
    (B_s ρ_u : ℝ) (η : Fin K → ℝ) (β : Fin M → Fin K → ℝ) (δSq P_AP P_0 : Fin M → ℝ)
    (C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF N : ℝ) :
    IsDiscreteMaximizerP1Partition
        (fun M_FSO' _ N' ↦
          p1PartitionObjective B_s ρ_u η β δSq P_AP P_0 C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF
            M_FSO' N')
        M M_FSO M_OF N ↔
      IsDiscreteMaximizerP2
        (p2Objective B_s ρ_u η β δSq P_AP P_0 C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF)
        M M_OF N := by
  rw [isDiscreteMaximizerP1Partition_iff, isDiscreteMaximizerP2_iff]
  have hM_FSO : M_FSO ≤ M := by omega
  have hOF_sub : M_OF = M - M_FSO := by omega
  have hM_OF : M_OF ≤ M := by omega
  have hbase := p1PartitionObjective_eq_p2Objective hM_FSO hOF_sub B_s ρ_u η β δSq P_AP P_0
    C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF N
  constructor
  · rintro ⟨_, hN, hmax⟩
    refine ⟨hM_OF, hN, fun M_OF' N' hM' hN' ↦ ?_⟩
    have hsum' : M - M_OF' + M_OF' = M := by omega
    have heq' := p1PartitionObjective_eq_p2Objective (Nat.sub_le M M_OF')
      (Nat.sub_sub_self hM').symm B_s ρ_u η β δSq P_AP P_0
      C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF N'
    rw [← heq', ← hbase]
    exact hmax (M - M_OF') M_OF' N' hsum' hN'
  · rintro ⟨_, hN, hmax⟩
    refine ⟨hsum, hN, fun M_FSO' M_OF' N' hsum' hN' ↦ ?_⟩
    have heq' := p1PartitionObjective_eq_p2Objective (M_FSO := M_FSO') (M_OF := M_OF')
      (by omega) (by omega) B_s ρ_u η β δSq P_AP P_0 C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF N'
    rw [heq', hbase]
    exact hmax M_OF' N' (by omega) hN'

/-- Unconditioned discrete equivalence between $\mathcal{P}_2$ and $\mathcal{P}_3$ under
homogeneous power control $\eta$, large-scale fading $\beta$, thermal noise $\delta^2$, and
uniform FSO/fiber power and cost parameters. -/
theorem isDiscreteMaximizerP2_iff_isDiscreteMaximizerP3
    {M K M_OF : ℕ} (B_s ρ_u η₀ β₀ δSq₀ : ℝ) (P_AP P_0 : Fin M → ℝ)
    (C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF N : ℝ) :
    IsDiscreteMaximizerP2
        (p2Objective B_s ρ_u (fun _ : Fin K ↦ η₀) (fun _ _ ↦ β₀) (fun _ ↦ δSq₀) P_AP P_0
          C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF)
        M M_OF N ↔
      IsDiscreteMaximizerP3 M (K : ℝ) B_s
        (paramL1 (M : ℝ) ρ_u η₀ β₀)
        (paramL2 (M : ℝ) (K : ℝ) ρ_u η₀ β₀ δSq₀)
        (alphaFSO (K : ℝ) ρ_u η₀ β₀ δSq₀ C_FSO)
        (alphaOF (K : ℝ) ρ_u η₀ β₀ δSq₀)
        (gammaEp (K : ℝ) ρ_u η₀ P_AP P_0)
        (gammaFSO B_s C_FSO P_fh_FSO μ_FSO)
        (gammaOF B_s C_FSO P_fh_OF μ_OF)
        C_FSO M_OF N := by
  rw [isDiscreteMaximizerP2_iff, isDiscreteMaximizerP3_iff]
  constructor
  · rintro ⟨hM, hN, hmax⟩
    refine ⟨hM, hN, fun M_OF' N' hM' hN' ↦ ?_⟩
    rw [← p2Objective_eq_p3Objective hM' B_s ρ_u η₀ β₀ δSq₀ P_AP P_0
        C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF N',
      ← p2Objective_eq_p3Objective hM B_s ρ_u η₀ β₀ δSq₀ P_AP P_0
        C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF N]
    exact hmax M_OF' N' hM' hN'
  · rintro ⟨hM, hN, hmax⟩
    refine ⟨hM, hN, fun M_OF' N' hM' hN' ↦ ?_⟩
    rw [p2Objective_eq_p3Objective hM' B_s ρ_u η₀ β₀ δSq₀ P_AP P_0
        C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF N',
      p2Objective_eq_p3Objective hM B_s ρ_u η₀ β₀ δSq₀ P_AP P_0
        C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF N]
    exact hmax M_OF' N' hM' hN'

/-- Every continuous-relaxation maximizer of $\mathcal{P}_3$ at an integer optical-fiber AP count
$M_{\mathrm{OF}} : \mathbb{N}$ automatically yields a discrete maximizer of $\mathcal{P}_3$ over
$M_{\mathrm{OF}}' \le M$. -/
theorem isDiscreteMaximizerP3_of_isMaximizerP3
    {M : ℕ} {K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ} {M_OF : ℕ} {N : ℝ}
    (hmax : IsMaximizerP3 M K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO (M_OF : ℝ) N) :
    IsDiscreteMaximizerP3 M K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N := by
  rw [isMaximizerP3_iff, isFeasibleP2_iff] at hmax
  rw [isDiscreteMaximizerP3_iff]
  refine ⟨Nat.cast_le.mp hmax.1.2.1, hmax.1.2.2, fun M_OF' N' hM' hN' ↦ ?_⟩
  exact hmax.2 (M_OF' : ℝ) N'
    ((isFeasibleP2_iff M (M_OF' : ℝ) N').mpr ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hM', hN'⟩)

/-! ### Normalized Objective and Auxiliary Parameters for Fixed-$M_{\mathrm{OF}}$ Optimization -/

/-- Normalized objective function $\Lambda(N, M_{\mathrm{OF}})$ obtained from `p3Objective` by
factoring out the positive constant $K B_s$. -/
noncomputable def lambdaObjective
    (M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ) : ℝ :=
  Real.logb 2
      (1 + L1 / (L2 + (M - M_OF) * α_FSO + M_OF * (α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1)))) /
    (Γ_ep + (M - M_OF) * Γ_FSO + N * M_OF * Γ_OF)

/-- Definitional expansion of `lambdaObjective`. -/
theorem lambdaObjective_def
    (M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ) :
    lambdaObjective M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO =
      Real.logb 2
          (1 + L1 / (L2 + (M - M_OF) * α_FSO + M_OF * (α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1)))) /
        (Γ_ep + (M - M_OF) * Γ_FSO + N * M_OF * Γ_OF) := by rfl

/-- The $\mathcal{P}_3$ objective equals $K B_s$ times the normalized objective
`lambdaObjective`. -/
theorem p3Objective_eq_mul_lambdaObjective
    (K B_s M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ) :
    p3Objective K B_s M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO =
      (K * B_s) * lambdaObjective M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO := by
  rw [p3Objective_def, lambdaObjective_def, mul_div_assoc]

/-- Objective function of optimization problem $\mathcal{P}_4$ (Equation (29)
`\label{Eq:Eq34}`), defined as the normalized energy-efficiency objective `lambdaObjective`. -/
noncomputable def p4Objective
    (M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ) : ℝ :=
  lambdaObjective M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO

/-- Definitional expansion of `p4Objective` as `lambdaObjective`. -/
theorem p4Objective_def
    (M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ) :
    p4Objective M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO =
      lambdaObjective M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO := by rfl

/-- Predicate stating that $(M_{\mathrm{OF}}, N)$ maximizes `p4Objective` over the
$\mathcal{P}_2$ feasible set `IsFeasibleP2 M`. -/
def IsMaximizerP4
    (M : ℕ) (L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ) : Prop :=
  IsFeasibleP2 M M_OF N ∧
    ∀ M_OF' N' : ℝ, IsFeasibleP2 M M_OF' N' →
      p4Objective (M : ℝ) M_OF' N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≤
        p4Objective (M : ℝ) M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO

/-- Definitional expansion of `IsMaximizerP4`. -/
theorem isMaximizerP4_def
    (M : ℕ) (L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ) :
    IsMaximizerP4 M L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N =
      (IsFeasibleP2 M M_OF N ∧
        ∀ M_OF' N' : ℝ, IsFeasibleP2 M M_OF' N' →
          p4Objective (M : ℝ) M_OF' N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≤
            p4Objective (M : ℝ) M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO) := by
  rfl

/-- Characterization of maximizers for problem $\mathcal{P}_4$. -/
theorem isMaximizerP4_iff
    (M : ℕ) (L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ) :
    IsMaximizerP4 M L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N ↔
      IsFeasibleP2 M M_OF N ∧
        ∀ M_OF' N' : ℝ, IsFeasibleP2 M M_OF' N' →
          p4Objective (M : ℝ) M_OF' N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≤
            p4Objective (M : ℝ) M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO := by
  rfl

/-- Predicate stating that $(M_{\mathrm{OF}}, N)$ maximizes `p4Objective` over the
positive-capacity-ratio feasible set `IsFeasibleP2Pos M` ($0 \le M_{\mathrm{OF}} \le M$ and
$0 < N$). -/
def IsMaximizerP4Pos
    (M : ℕ) (L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ) : Prop :=
  IsFeasibleP2Pos M M_OF N ∧
    ∀ M_OF' N' : ℝ, IsFeasibleP2Pos M M_OF' N' →
      p4Objective (M : ℝ) M_OF' N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≤
        p4Objective (M : ℝ) M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO

/-- Definitional expansion of `IsMaximizerP4Pos`. -/
theorem isMaximizerP4Pos_def
    (M : ℕ) (L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ) :
    IsMaximizerP4Pos M L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N =
      (IsFeasibleP2Pos M M_OF N ∧
        ∀ M_OF' N' : ℝ, IsFeasibleP2Pos M M_OF' N' →
          p4Objective (M : ℝ) M_OF' N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≤
            p4Objective (M : ℝ) M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO) := by
  rfl

/-- Characterization of positive-capacity-ratio maximizers for problem $\mathcal{P}_4$. -/
theorem isMaximizerP4Pos_iff
    (M : ℕ) (L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ) :
    IsMaximizerP4Pos M L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N ↔
      IsFeasibleP2Pos M M_OF N ∧
        ∀ M_OF' N' : ℝ, IsFeasibleP2Pos M M_OF' N' →
          p4Objective (M : ℝ) M_OF' N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≤
            p4Objective (M : ℝ) M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO := by
  rfl

/-- Any $\mathcal{P}_4$ maximizer over `IsFeasibleP2` with $0 < N$ restricts to a maximizer
over `IsFeasibleP2Pos`. -/
theorem isMaximizerP4Pos_of_isMaximizerP4
    {M : ℕ} {L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ}
    (hmax : IsMaximizerP4 M L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N) (hN : 0 < N) :
    IsMaximizerP4Pos M L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N :=
  ⟨⟨hmax.1.1, hmax.1.2.1, hN⟩,
    fun M_OF' N' h' ↦ hmax.2 M_OF' N' (isFeasibleP2_of_isFeasibleP2Pos h')⟩

/-- Equivalence of optimization problems $\mathcal{P}_3$ and $\mathcal{P}_4$ (Equation (29)
`\label{Eq:Eq34}`): for $K > 0$ and $B_s > 0$, $(M_{\mathrm{OF}}, N)$ maximizes `p3Objective`
over `IsFeasibleP2 M` if and only if it maximizes `p4Objective` over `IsFeasibleP2 M`. -/
theorem isMaximizerP3_iff_isMaximizerP4
    {M : ℕ} {K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ}
    (hK : 0 < K) (hB : 0 < B_s) :
    IsMaximizerP3 M K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N ↔
      IsMaximizerP4 M L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N := by
  have hKB : 0 < K * B_s := mul_pos hK hB
  rw [isMaximizerP3_iff, isMaximizerP4_iff]
  simp only [p4Objective_def, p3Objective_eq_mul_lambdaObjective, mul_le_mul_iff_right₀ hKB]

/-- High-capacity approximation of $\Lambda(N, M_{\mathrm{OF}})$ for $2^{N C_{\mathrm{FSO}}} \gg 1$
and high SINR, replacing $1 + L_1 / D$ by $L_1 / D$ and $(2^{N C_{\mathrm{FSO}}} - 1)^{-1}$ by
$2^{-N C_{\mathrm{FSO}}}$. -/
noncomputable def lambdaHighCapApprox
    (M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ) : ℝ :=
  Real.logb 2
      (L1 / (L2 + (M - M_OF) * α_FSO + M_OF * α_OF * (2 : ℝ) ^ (-N * C_FSO))) /
    (Γ_ep + (M - M_OF) * Γ_FSO + N * M_OF * Γ_OF)

/-- Definitional expansion of `lambdaHighCapApprox`. -/
theorem lambdaHighCapApprox_def
    (M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ) :
    lambdaHighCapApprox M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO =
      Real.logb 2
          (L1 / (L2 + (M - M_OF) * α_FSO + M_OF * α_OF * (2 : ℝ) ^ (-N * C_FSO))) /
        (Γ_ep + (M - M_OF) * Γ_FSO + N * M_OF * Γ_OF) := by rfl

/-- Inverted-argument logarithm representation of `lambdaHighCapApprox`. -/
theorem lambdaHighCapApprox_eq_neg_logb
    (M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ) :
    lambdaHighCapApprox M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO =
      -Real.logb 2
          ((L2 + (M - M_OF) * α_FSO + M_OF * α_OF * (2 : ℝ) ^ (-N * C_FSO)) / L1) /
        (Γ_ep + (M - M_OF) * Γ_FSO + N * M_OF * Γ_OF) := by
  rw [lambdaHighCapApprox_def,
    ← inv_div (L2 + (M - M_OF) * α_FSO + M_OF * α_OF * (2 : ℝ) ^ (-N * C_FSO)) L1,
    Real.logb_inv]

/-- Auxiliary interference-plus-FSO-quantization parameter
$\lambda_2 = L_2 + (M - M_{\mathrm{OF}}) \alpha_{\mathrm{FSO}}$ for fixed $M_{\mathrm{OF}}$. -/
noncomputable def lambda2 (M M_OF L2 α_FSO : ℝ) : ℝ := L2 + (M - M_OF) * α_FSO

/-- Definitional expansion of `lambda2`. -/
theorem lambda2_def (M M_OF L2 α_FSO : ℝ) :
    lambda2 M M_OF L2 α_FSO = L2 + (M - M_OF) * α_FSO := by rfl

/-- Dimensionless scaling parameter
$\lambda_3 = \lambda_2 / (\alpha_{\mathrm{OF}} M_{\mathrm{OF}} \ln 2)$. -/
noncomputable def lambda3 (lam2 α_OF M_OF : ℝ) : ℝ := lam2 / (α_OF * M_OF * Real.log 2)

/-- Definitional expansion of `lambda3`. -/
theorem lambda3_def (lam2 α_OF M_OF : ℝ) :
    lambda3 lam2 α_OF M_OF = lam2 / (α_OF * M_OF * Real.log 2) := by rfl

/-- Auxiliary baseline-plus-FSO power/cost parameter
$\lambda_4 = \Gamma_{ep} + (M - M_{\mathrm{OF}}) \Gamma_{\mathrm{FSO}}$ for fixed
$M_{\mathrm{OF}}$. -/
noncomputable def lambda4 (M M_OF Γ_ep Γ_FSO : ℝ) : ℝ := Γ_ep + (M - M_OF) * Γ_FSO

/-- Definitional expansion of `lambda4`. -/
theorem lambda4_def (M M_OF Γ_ep Γ_FSO : ℝ) :
    lambda4 M M_OF Γ_ep Γ_FSO = Γ_ep + (M - M_OF) * Γ_FSO := by rfl

/-- Exact linear-coefficient parameter
$\lambda_1 = (1 + 1 / \ln 2) + \log_2(\lambda_2 / L_1) +
\lambda_4 C_{\mathrm{FSO}} / (\Gamma_{\mathrm{OF}} M_{\mathrm{OF}})$ in the quadratic reduction for
$\chi = 2^{-N C_{\mathrm{FSO}}}$. -/
noncomputable def lambda1Exact (L1 lam2 lam4 C_FSO Γ_OF M_OF : ℝ) : ℝ :=
  (1 + 1 / Real.log 2) + Real.logb 2 (lam2 / L1) + (lam4 * C_FSO) / (Γ_OF * M_OF)

/-- Definitional expansion of `lambda1Exact`. -/
theorem lambda1Exact_def (L1 lam2 lam4 C_FSO Γ_OF M_OF : ℝ) :
    lambda1Exact L1 lam2 lam4 C_FSO Γ_OF M_OF =
      (1 + 1 / Real.log 2) + Real.logb 2 (lam2 / L1) + (lam4 * C_FSO) / (Γ_OF * M_OF) := by rfl

/-- Printed linear-coefficient parameter
$\lambda_1 = 2.443 + \log_2(\lambda_2 / L_1) +
\lambda_4 C_{\mathrm{FSO}} / (\Gamma_{\mathrm{OF}} M_{\mathrm{OF}})$ using the three-decimal
approximation $1 + 1 / \ln 2 \approx 2.443$. -/
noncomputable def lambda1Printed (L1 lam2 lam4 C_FSO Γ_OF M_OF : ℝ) : ℝ :=
  2.443 + Real.logb 2 (lam2 / L1) + (lam4 * C_FSO) / (Γ_OF * M_OF)

/-- Definitional expansion of `lambda1Printed`. -/
theorem lambda1Printed_def (L1 lam2 lam4 C_FSO Γ_OF M_OF : ℝ) :
    lambda1Printed L1 lam2 lam4 C_FSO Γ_OF M_OF =
      2.443 + Real.logb 2 (lam2 / L1) + (lam4 * C_FSO) / (Γ_OF * M_OF) := by rfl

/-- High-capacity objective expressed in terms of the auxiliary parameters $\lambda_2$ and
$\lambda_4$ as a function of the capacity ratio $N$. -/
noncomputable def lambdaHighCapInTermsOfLambda
    (L1 lam2 lam4 α_OF C_FSO Γ_OF M_OF N : ℝ) : ℝ :=
  -Real.logb 2 ((lam2 + M_OF * α_OF * (2 : ℝ) ^ (-N * C_FSO)) / L1) /
    (lam4 + N * M_OF * Γ_OF)

/-- Definitional expansion of `lambdaHighCapInTermsOfLambda`. -/
theorem lambdaHighCapInTermsOfLambda_def
    (L1 lam2 lam4 α_OF C_FSO Γ_OF M_OF N : ℝ) :
    lambdaHighCapInTermsOfLambda L1 lam2 lam4 α_OF C_FSO Γ_OF M_OF N =
      -Real.logb 2 ((lam2 + M_OF * α_OF * (2 : ℝ) ^ (-N * C_FSO)) / L1) /
        (lam4 + N * M_OF * Γ_OF) := by rfl

/-- `lambdaHighCapApprox` coincides with `lambdaHighCapInTermsOfLambda` evaluated at
$\lambda_2 = \mathrm{lambda2}(M, M_{\mathrm{OF}}, L_2, \alpha_{\mathrm{FSO}})$ and
$\lambda_4 = \mathrm{lambda4}(M, M_{\mathrm{OF}}, \Gamma_{ep}, \Gamma_{\mathrm{FSO}})$. -/
theorem lambdaHighCapApprox_eq_lambdaHighCapInTermsOfLambda
    (M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ) :
    lambdaHighCapApprox M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO =
      lambdaHighCapInTermsOfLambda L1 (lambda2 M M_OF L2 α_FSO)
        (lambda4 M M_OF Γ_ep Γ_FSO) α_OF C_FSO Γ_OF M_OF N := by
  rw [lambdaHighCapApprox_eq_neg_logb, lambdaHighCapInTermsOfLambda_def,
    lambda2_def, lambda4_def]

end Papers.arxiv_2011_08511
