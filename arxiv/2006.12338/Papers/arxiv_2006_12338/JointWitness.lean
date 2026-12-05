module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Dvorkin, Ferdinando Fioretto,
   Pascal Van Hentenryck, Jalal Kazempour, Pierre Pinson, "Differentially Private Convex
   Optimization with Feasibility Guarantees", arXiv:2006.12338 (v1),
   https://arxiv.org/abs/2006.12338. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_12338.PrivacyComposition
public import Papers.arxiv_2006_12338.Reformulations
public import Papers.arxiv_2006_12338.EnergySensitivity

import PaperLib.InformationTheory.DifferentialPrivacy.TrajectoryGaussianMechanism
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Intended-Domain Witness on a Connected Three-Bus DC-OPF Network

Constructs a non-degenerate connected three-bus triangle DC-OPF system `jointWitnessNet`
embedded into standard form `BaseProblem 12 3 9` on the compact demand box $D = [8, 9]^3$,
verifying jointly on one real intended-domain object:

1. **Deterministic uncongested optimality & $\ell_1$-sensitivity** (Proposition 1 repair):
   strictly interior line flows, `EnergyNetwork.IsOptimalAllocation`, `BaseProblem.IsOptimal`, and
   `HasL1Sensitivity α D jointWitnessOptSupply α` via
   `l1VecNorm_optimal_sub_le_of_uncongested_quadraticCost`.
2. **Query implementability, balance, and differential privacy** (Definitions 1–2, Eq. `(4)`,
   Theorems 2–5): `IsImplementableQuery` for both a 2-coordinate identity query `jointWitnessIdMat`
   and a disjoint sum query `jointWitnessSumMat`, `SatisfiesBalanceEquations`, pure
   $(\varepsilon = 1)$-DP for PIQ and PSQ, $(\varepsilon = 1/2, \delta = 1/10)$-DP for Gaussian PIQ,
   and $T = 2$ iterative composition achieving acceptance probability at least $1 - 1/25$.
3. **Analytic SOCP, rectangular scenario box, and variance control** (Sections 4–5,
   Equations `(6)`–`(9)`, Theorem 6): joint `SatisfiesAnalyticSOCP` and
   `IsChanceConstrainedFeasible` under both Laplace and Gaussian noise, `2^9`-vertex robust
   equivalence and `IsMeasureJCCFeasible` on `[-2, 2]^9`, and Section 4
   ("Objective function reformulation") / Section 5 Equations `(8)`–`(9)` variance identities and
   convexity.
-/

public section

namespace Papers.arxiv_2006_12338

open MeasureTheory ProbabilityTheory Matrix
open PaperLib PaperLib.ProbabilityTheory
open scoped BigOperators Matrix ENNReal NNReal

section JointThreeBusWitness

/-- Connected three-bus unit-susceptance triangle DC-OPF network with separable strictly convex
quadratic generation cost $c(p) = p_0 + 20 p_1 + 20 p_2 + \frac{1}{10}(p_0^2 + p_1^2 + p_2^2)$,
supply limits $p \in [0, 30]^3$, and symmetric line-flow limits $f(\theta) \in [-20, 20]^3$. -/
noncomputable def jointWitnessNet : EnergyNetwork (Fin 3) (Fin 3) where
  sendNode := ![0, 1, 0]
  recvNode := ![1, 2, 2]
  edgeWeight := fun _ ↦ 1
  edgeWeight_nonneg := fun _ ↦ by norm_num
  pMin := ![0, 0, 0]
  pMax := ![30, 30, 30]
  fMin := ![-20, -20, -20]
  fMax := ![20, 20, 20]
  supplyCost := quadraticCost ![1, 20, 20] ![1 / 10, 1 / 10, 1 / 10]
  convex_supplyCost := convexOn_quadraticCost _ fun i ↦ by fin_cases i <;> norm_num

theorem jointWitnessNet_def :
    jointWitnessNet =
      { sendNode := ![0, 1, 0]
        recvNode := ![1, 2, 2]
        edgeWeight := fun _ ↦ 1
        edgeWeight_nonneg := fun _ ↦ by norm_num
        pMin := ![0, 0, 0]
        pMax := ![30, 30, 30]
        fMin := ![-20, -20, -20]
        fMax := ![20, 20, 20]
        supplyCost := quadraticCost ![1, 20, 20] ![1 / 10, 1 / 10, 1 / 10]
        convex_supplyCost := convexOn_quadraticCost _ fun i ↦ by fin_cases i <;> norm_num } := by
  rfl

/-- Compact admissible demand domain $D = [8, 9]^3 \subset \mathbb{R}^3$. -/
def jointWitnessDemandDomain : Set (Fin 3 → ℝ) :=
  {d | ∀ i : Fin 3, d i ∈ Set.Icc 8 9}

/-- Optimal nodal supply $p^\star(d) = (d_0 + d_1 + d_2, 0, 0)$ for $d \in [8, 9]^3$. -/
def jointWitnessOptSupply (d : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![d 0 + d 1 + d 2, 0, 0]

/-- Optimal nodal phase angles $\theta^\star(d)$ serving `jointWitnessOptSupply d` at $d$. -/
noncomputable def jointWitnessOptAngle (d : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, (-2 * d 1 - d 2) / 3, (-d 1 - 2 * d 2) / 3]

/-- Stochastic baseline supply $\tilde{p}(d) = (d_0 + d_1 + d_2 - 10, 5, 5)$ ensuring strictly
positive feasibility slack across all supply bounds on $D = [8, 9]^3$. -/
def jointWitnessBaseSupply (d : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![d 0 + d 1 + d 2 - 10, 5, 5]

/-- Stochastic baseline phase angles $\tilde{\theta}(d)$ satisfying
$B \tilde{\theta}(d) = \tilde{p}(d) - d$. -/
noncomputable def jointWitnessBaseAngle (d : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, (15 - 2 * d 1 - d 2) / 3, (15 - d 1 - 2 * d 2) / 3]

/-- Embedded baseline decision vector $\tilde{z}(d) \in \mathbb{R}^9$ for
`jointWitnessNet.toBaseProblem`. -/
noncomputable def jointWitnessZTilde (d : Fin 3 → ℝ) : Fin 9 → ℝ :=
  embedAllocation (jointWitnessBaseSupply d) (jointWitnessBaseAngle d)

/-- Identity-query selector releasing supplies $(p_0, p_1)$ in $\mathbb{R}^9$. -/
def jointWitnessIdMat : Matrix (Fin 9) (Fin 9) ℝ :=
  selectorMatrix ![true, true, false, false, false, false, false, false, false]

/-- Linear recourse matrix $Z \in \mathcal{Q}(I)$ balancing perturbations on released supplies
$(p_0, p_1)$ using bus $2$ supply and phase angles $\theta^+$. -/
noncomputable def jointWitnessIdRecourse : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun r k ↦
    if k = 0 then ![1, 0, -1, 1 / 3, 0, -1 / 3, 0, 0, 0] r
    else if k = 1 then ![0, 1, -1, 0, 1 / 3, -1 / 3, 0, 0, 0] r
    else 0

/-- Disjoint sum-query matrix $S = [1, 1, 0, \dots, 0] \in \mathbb{R}^{1 \times 9}$ releasing the
aggregate supply $p_0 + p_1$. -/
def jointWitnessSumMat : Matrix (Fin 1) (Fin 9) ℝ :=
  Matrix.of ![![1, 1, 0, 0, 0, 0, 0, 0, 0]]

/-- Sum-query recourse matrix $Z_S \in \mathcal{Q}(S) \subset \mathbb{R}^{9 \times 1}$ matching
column `0` of `jointWitnessIdRecourse`. -/
noncomputable def jointWitnessSumRecourse : Matrix (Fin 9) (Fin 1) ℝ :=
  Matrix.of fun r _ ↦ ![1, 0, -1, 1 / 3, 0, -1 / 3, 0, 0, 0] r

private lemma jointWitnessNet_laplacian_apply (u v : Fin 3) :
    jointWitnessNet.laplacian u v = if u = v then 2 else -1 := by
  rw [jointWitnessNet.laplacian_def, ElectricalNetwork.busSusceptanceMatrix_def, Matrix.mul_apply]
  fin_cases u <;> fin_cases v <;>
    simp [jointWitnessNet_def, ElectricalNetwork.directedIncidenceMatrix_apply,
      ElectricalNetwork.lineSusceptanceMatrix_apply, Fin.sum_univ_three] <;>
    norm_num

private lemma jointWitnessNet_supplyCost_eq (p : Fin 3 → ℝ) :
    jointWitnessNet.supplyCost p =
      p 0 + 20 * p 1 + 20 * p 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) / 10 := by
  change quadraticCost ![1, 20, 20] ![1 / 10, 1 / 10, 1 / 10] p = _
  rw [quadraticCost_eq_sum, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Connectedness of `jointWitnessNet` via nonsingularity of its bus-`0` slack-reduced Laplacian. -/
theorem jointWitnessNet_connected :
    IsUnit (ElectricalNetwork.slackReducedMatrix jointWitnessNet.laplacian 0).det := by
  set R := ElectricalNetwork.slackReducedMatrix jointWitnessNet.laplacian 0
  let M : Matrix {v : Fin 3 // v ≠ 0} {v : Fin 3 // v ≠ 0} ℝ :=
    Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else 1 / 3
  have huniv : (Finset.univ : Finset {v : Fin 3 // v ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨v, hv⟩
    fin_cases v <;> first | exact absurd rfl hv | simp
  have hRM : R * M = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.mul_apply, Matrix.one_apply, huniv, Finset.sum_pair (by decide)]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | exact absurd rfl hj |
      (simp only [R, M, ElectricalNetwork.slackReducedMatrix_apply,
        jointWitnessNet_laplacian_apply, of_apply]; norm_num)
  exact isUnit_iff_exists_inv.mpr ⟨M.det, by rw [← det_mul, hRM, det_one]⟩

/-- Deterministic optimality, strict interior flow slack, `toBaseProblem` optimality equivalence,
and unconditional $\ell_1$-sensitivity on `jointWitnessNet` across $D = [8, 9]^3$. -/
theorem jointWitness_uncongested_deterministic_sensitivity :
    IsUnit (ElectricalNetwork.slackReducedMatrix jointWitnessNet.laplacian 0).det ∧
      (∀ d ∈ jointWitnessDemandDomain,
        jointWitnessNet.IsOptimalAllocation d (jointWitnessOptSupply d) (jointWitnessOptAngle d) ∧
        jointWitnessNet.toBaseProblem.IsOptimal d
          (embedAllocation (jointWitnessOptSupply d) (jointWitnessOptAngle d)) ∧
        ∀ e : Fin 3,
          jointWitnessNet.fMin e < jointWitnessNet.edgeFlow (jointWitnessOptAngle d) e ∧
          jointWitnessNet.edgeFlow (jointWitnessOptAngle d) e < jointWitnessNet.fMax e) ∧
      ∀ α : ℝ, HasL1Sensitivity α jointWitnessDemandDomain jointWitnessOptSupply α := by
  have hopt_feas : ∀ d ∈ jointWitnessDemandDomain,
      jointWitnessNet.IsFeasibleAllocation d (jointWitnessOptSupply d) (jointWitnessOptAngle d) ∧
      ∀ e : Fin 3,
        jointWitnessNet.fMin e < jointWitnessNet.edgeFlow (jointWitnessOptAngle d) e ∧
        jointWitnessNet.edgeFlow (jointWitnessOptAngle d) e < jointWitnessNet.fMax e := by
    intro d hd
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
    simp only [Set.mem_Icc] at h0 h1 h2
    have hflow : ∀ e : Fin 3,
        jointWitnessNet.fMin e < jointWitnessNet.edgeFlow (jointWitnessOptAngle d) e ∧
        jointWitnessNet.edgeFlow (jointWitnessOptAngle d) e < jointWitnessNet.fMax e := by
      have hf0 : jointWitnessNet.edgeFlow (jointWitnessOptAngle d) 0 =
          (2 * d 1 + d 2) / 3 := by
        simp [EnergyNetwork.edgeFlow_apply, jointWitnessNet_def, jointWitnessOptAngle]; ring
      have hf1 : jointWitnessNet.edgeFlow (jointWitnessOptAngle d) 1 = (d 2 - d 1) / 3 := by
        simp [EnergyNetwork.edgeFlow_apply, jointWitnessNet_def, jointWitnessOptAngle]; ring
      have hf2 : jointWitnessNet.edgeFlow (jointWitnessOptAngle d) 2 =
          (d 1 + 2 * d 2) / 3 := by
        simp [EnergyNetwork.edgeFlow_apply, jointWitnessNet_def, jointWitnessOptAngle]; ring
      have hmin : ∀ e : Fin 3, jointWitnessNet.fMin e = -20 := fun e ↦ by
        fin_cases e <;> simp [jointWitnessNet_def]
      have hmax : ∀ e : Fin 3, jointWitnessNet.fMax e = 20 := fun e ↦ by
        fin_cases e <;> simp [jointWitnessNet_def]
      intro e
      rw [hmin, hmax]
      fin_cases e
      · change -20 < jointWitnessNet.edgeFlow (jointWitnessOptAngle d) 0 ∧
          jointWitnessNet.edgeFlow (jointWitnessOptAngle d) 0 < 20
        rw [hf0]; exact ⟨by linarith, by linarith⟩
      · change -20 < jointWitnessNet.edgeFlow (jointWitnessOptAngle d) 1 ∧
          jointWitnessNet.edgeFlow (jointWitnessOptAngle d) 1 < 20
        rw [hf1]; exact ⟨by linarith, by linarith⟩
      · change -20 < jointWitnessNet.edgeFlow (jointWitnessOptAngle d) 2 ∧
          jointWitnessNet.edgeFlow (jointWitnessOptAngle d) 2 < 20
        rw [hf2]; exact ⟨by linarith, by linarith⟩
    refine ⟨jointWitnessNet.isFeasibleAllocation_iff.mpr
      ⟨?_, fun i ↦ ?_, fun e ↦ ⟨(hflow e).1.le, (hflow e).2.le⟩⟩,
      hflow⟩
    · ext i
      simp only [mulVec, dotProduct, Fin.sum_univ_three, jointWitnessNet_laplacian_apply,
        Pi.sub_apply]
      fin_cases i <;>
        simp [jointWitnessOptSupply, jointWitnessOptAngle] <;> ring
    · fin_cases i
      · change (0 : ℝ) ≤ d 0 + d 1 + d 2 ∧ d 0 + d 1 + d 2 ≤ 30
        exact ⟨by linarith, by linarith⟩
      · simp [jointWitnessNet_def, jointWitnessOptSupply]
      · simp [jointWitnessNet_def, jointWitnessOptSupply]
  have hopt : ∀ d ∈ jointWitnessDemandDomain,
      jointWitnessNet.IsOptimalAllocation d (jointWitnessOptSupply d) (jointWitnessOptAngle d) := by
    intro d hd
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
    simp only [Set.mem_Icc] at h0 h1 h2
    refine jointWitnessNet.isOptimalAllocation_iff.mpr ⟨(hopt_feas d hd).1, fun p θ hpθ ↦ ?_⟩
    have hsum : p 0 + p 1 + p 2 = d 0 + d 1 + d 2 := by
      simpa [Fin.sum_univ_three] using EnergyNetwork.sum_supply_eq_sum_demand hpθ
    have hp0 : p 0 = d 0 + d 1 + d 2 - p 1 - p 2 := by linarith
    have hp1 : 0 ≤ p 1 := by
      simpa [jointWitnessNet_def] using ((jointWitnessNet.isFeasibleAllocation_iff.mp hpθ).2.1 1).1
    have hp2 : 0 ≤ p 2 := by
      simpa [jointWitnessNet_def] using ((jointWitnessNet.isFeasibleAllocation_iff.mp hpθ).2.1 2).1
    have hid : jointWitnessNet.supplyCost p -
        jointWitnessNet.supplyCost (jointWitnessOptSupply d) =
      (19 - (d 0 + d 1 + d 2) / 5) * (p 1 + p 2) +
        ((p 1 + p 2) ^ 2 + p 1 ^ 2 + p 2 ^ 2) / 10 := by
      rw [jointWitnessNet_supplyCost_eq, jointWitnessNet_supplyCost_eq, hp0]
      simp only [jointWitnessOptSupply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hcoeff : 0 ≤ 19 - (d 0 + d 1 + d 2) / 5 := by linarith
    have ht1 : 0 ≤ (19 - (d 0 + d 1 + d 2) / 5) * (p 1 + p 2) := by positivity
    have ht2 : 0 ≤ ((p 1 + p 2) ^ 2 + p 1 ^ 2 + p 2 ^ 2) / 10 := by positivity
    linarith
  have hpMin : ∀ i : Fin 3, 0 ≤ jointWitnessNet.pMin i := fun i ↦ by
    fin_cases i <;> simp [jointWitnessNet_def]
  refine ⟨jointWitnessNet_connected, fun d hd ↦ ?_, fun α ↦ ?_⟩
  · refine ⟨hopt d hd,
      (jointWitnessNet.isOptimalAllocation_iff_toBaseProblem_isOptimal hpMin d _ _).mp
        (hopt d hd),
      (hopt_feas d hd).2⟩
  · rw [hasL1Sensitivity_iff]
    intro d hd d' hd' hα
    exact l1VecNorm_optimal_sub_le_of_uncongested_quadraticCost jointWitnessNet
      ⟨0, jointWitnessNet_connected⟩ (fun i ↦ by fin_cases i <;> norm_num)
      (fun _ ↦ rfl) (hopt d hd) (hopt d' hd') hα (hopt_feas d hd).2 (hopt_feas d' hd').2

private lemma fin_sum_nine (f : Fin 9 → ℝ) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have huniv : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma jointWitness_id_and_sum_props :
    IsDiagSelector jointWitnessIdMat ∧
      jointWitnessIdRecourse ∈ IdentityRecourseSet jointWitnessIdMat ∧
      jointWitnessNet.baseEqMat * jointWitnessIdRecourse = 0 ∧
      IsDisjointSumMatrix jointWitnessSumMat ∧
      jointWitnessSumRecourse ∈ SumRecourseSet jointWitnessSumMat ∧
      jointWitnessNet.baseEqMat * jointWitnessSumRecourse = 0 := by
  have hI : IsDiagSelector jointWitnessIdMat := isDiagSelector_selectorMatrix _
  have hZ : jointWitnessIdRecourse ∈ IdentityRecourseSet jointWitnessIdMat := by
    rw [mem_identityRecourseSet_iff_of_isDiagSelector hI]
    intro i hi
    fin_cases i
    · refine ⟨by simp [jointWitnessIdRecourse], fun j hj ↦ ?_⟩
      fin_cases j <;> first | exact absurd rfl hj | simp [jointWitnessIdRecourse]
    · refine ⟨by simp [jointWitnessIdRecourse], fun j hj ↦ ?_⟩
      fin_cases j <;> first | exact absurd rfl hj | simp [jointWitnessIdRecourse]
    all_goals (exfalso; simp [jointWitnessIdMat] at hi)
  have hGZ : jointWitnessNet.baseEqMat * jointWitnessIdRecourse = 0 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_add (a := 3) (b := 6)]
    fin_cases i <;> fin_cases k <;>
      simp [EnergyNetwork.baseEqMat_apply, jointWitnessNet_laplacian_apply,
        jointWitnessIdRecourse, Fin.sum_univ_three, Fin.sum_univ_six] <;>
      norm_num
  have hS : IsDisjointSumMatrix jointWitnessSumMat := by
    rw [isDisjointSumMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun j i₁ i₂ _ _ ↦ Fin.ext (by omega)⟩
    fin_cases i; fin_cases j <;> simp [jointWitnessSumMat]
  have hZS : jointWitnessSumRecourse ∈ SumRecourseSet jointWitnessSumMat := by
    rw [mem_sumRecourseSet_iff]
    ext i j
    rcases Fin.eq_zero i with rfl
    rcases Fin.eq_zero j with rfl
    rw [Matrix.mul_apply, fin_sum_nine]
    simp [jointWitnessSumMat, jointWitnessSumRecourse]
  have hGZS : jointWitnessNet.baseEqMat * jointWitnessSumRecourse = 0 := by
    ext i j
    rcases Fin.eq_zero j with rfl
    have heq : (jointWitnessNet.baseEqMat * jointWitnessSumRecourse) i 0 =
        (jointWitnessNet.baseEqMat * jointWitnessIdRecourse) i 0 := rfl
    rw [heq, hGZ, Matrix.zero_apply, Matrix.zero_apply]
  exact ⟨hI, hZ, hGZ, hS, hZS, hGZS⟩

private lemma jointWitness_balance (d : Fin 3 → ℝ) :
    SatisfiesBalanceEquations jointWitnessNet.baseEqMat d
      (jointWitnessZTilde d) jointWitnessIdRecourse ∧
    SatisfiesBalanceEquations jointWitnessNet.baseEqMat d
      (jointWitnessZTilde d) jointWitnessSumRecourse := by
  have hGZ : jointWitnessNet.baseEqMat * jointWitnessIdRecourse = 0 :=
    jointWitness_id_and_sum_props.2.2.1
  have hGZS : jointWitnessNet.baseEqMat * jointWitnessSumRecourse = 0 :=
    jointWitness_id_and_sum_props.2.2.2.2.2
  have hz : jointWitnessNet.baseEqMat *ᵥ jointWitnessZTilde d = d := by
    rw [jointWitnessZTilde, EnergyNetwork.baseEqMat_mulVec, extractSupply_embedAllocation,
      extractTheta_embedAllocation]
    ext i
    simp only [Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_three,
      jointWitnessNet_laplacian_apply]
    fin_cases i <;>
      simp [jointWitnessBaseSupply, jointWitnessBaseAngle] <;> ring
  exact ⟨satisfiesBalanceEquations_iff.mpr ⟨hz, hGZ⟩,
    satisfiesBalanceEquations_iff.mpr ⟨hz, hGZS⟩⟩

private lemma jointWitness_sensitivities (α : ℝ) :
    HasL1Sensitivity α jointWitnessDemandDomain
      (fun d ↦ jointWitnessIdMat *ᵥ jointWitnessZTilde d) α ∧
    HasL2Sensitivity α jointWitnessDemandDomain
      (fun d ↦ jointWitnessIdMat *ᵥ jointWitnessZTilde d) α ∧
    HasL1Sensitivity α jointWitnessDemandDomain
      (fun d ↦ jointWitnessSumMat *ᵥ jointWitnessZTilde d) α := by
  have hsub : ∀ d d' : Fin 3 → ℝ,
      |(d 0 + d 1 + d 2) - (d' 0 + d' 1 + d' 2)| ≤ l1VecNorm (d - d') := fun d d' ↦ by
    rw [l1VecNorm_apply, Fin.sum_univ_three]
    calc |(d 0 + d 1 + d 2) - (d' 0 + d' 1 + d' 2)|
        = |(d 0 - d' 0) + ((d 1 - d' 1) + (d 2 - d' 2))| := by ring_nf
      _ ≤ |d 0 - d' 0| + |(d 1 - d' 1) + (d 2 - d' 2)| := abs_add_le _ _
      _ ≤ |d 0 - d' 0| + (|d 1 - d' 1| + |d 2 - d' 2|) := by
          linarith [abs_add_le (d 1 - d' 1) (d 2 - d' 2)]
      _ = |d 0 - d' 0| + |d 1 - d' 1| + |d 2 - d' 2| := by ring
  have hid_eq : ∀ (d d' : Fin 3 → ℝ) (i : Fin 9),
      (jointWitnessIdMat *ᵥ jointWitnessZTilde d - jointWitnessIdMat *ᵥ jointWitnessZTilde d') i =
        if i = 0 then (d 0 + d 1 + d 2) - (d' 0 + d' 1 + d' 2) else 0 := by
    intro d d' i
    rw [Pi.sub_apply, mulVec, mulVec, dotProduct, dotProduct, fin_sum_nine, fin_sum_nine]
    fin_cases i <;>
      simp [jointWitnessIdMat, jointWitnessZTilde, jointWitnessBaseSupply]
  have hsum_eq : ∀ d d' : Fin 3 → ℝ,
      (jointWitnessSumMat *ᵥ jointWitnessZTilde d - jointWitnessSumMat *ᵥ jointWitnessZTilde d')
          0 =
        (d 0 + d 1 + d 2) - (d' 0 + d' 1 + d' 2) := by
    intro d d'
    rw [Pi.sub_apply, mulVec, mulVec, dotProduct, dotProduct, fin_sum_nine, fin_sum_nine]
    simp [jointWitnessSumMat, jointWitnessZTilde, jointWitnessBaseSupply]
  refine ⟨hasL1Sensitivity_iff.mpr fun d _ d' _ hα ↦ ?_,
    hasL2Sensitivity_iff.mpr fun d _ d' _ hα ↦ ?_,
    hasL1Sensitivity_iff.mpr fun d _ d' _ hα ↦ ?_⟩
  · rw [l1VecNorm_apply, Finset.sum_eq_single (0 : Fin 9)
      (fun i _ hi ↦ by simp [hid_eq d d' i, hi]) (by simp), hid_eq d d' 0]
    simp only [↓reduceIte]
    exact (hsub d d').trans hα.l1VecNorm_sub_le
  · rw [l2VecNorm_eq_sqrt_sum_sq, Finset.sum_eq_single (0 : Fin 9)
      (fun i _ hi ↦ by simp [hid_eq d d' i, hi]) (by simp), hid_eq d d' 0]
    simp only [↓reduceIte, Real.sqrt_sq_eq_abs]
    exact (hsub d d').trans hα.l1VecNorm_sub_le
  · rw [l1VecNorm_apply, Fin.sum_univ_one, hsum_eq d d']
    exact (hsub d d').trans hα.l1VecNorm_sub_le

private lemma jointWitness_row_slack_ge_five {d : Fin 3 → ℝ} (hd : d ∈ jointWitnessDemandDomain)
    (i : Fin 12) :
    5 ≤ jointWitnessNet.baseIneqRhs i -
      (jointWitnessNet.baseIneqMat *ᵥ jointWitnessZTilde d) i := by
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
  simp only [Set.mem_Icc] at h0 h1 h2
  have hθ1 : (15 - 2 * d 1 - d 2) / 3 ≤ 0 := by linarith
  have hθ2 : (15 - d 1 - 2 * d 2) / 3 ≤ 0 := by linarith
  have hm0 : max (0 : ℝ) 0 = 0 := max_self 0
  have hm0n : max (-(0 : ℝ)) 0 = 0 := by norm_num
  have hm1 : max ((15 - 2 * d 1 - d 2) / 3) 0 = 0 := max_eq_right hθ1
  have hm2 : max ((15 - d 1 - 2 * d 2) / 3) 0 = 0 := max_eq_right hθ2
  have hm1n : max (-((15 - 2 * d 1 - d 2) / 3)) 0 = -((15 - 2 * d 1 - d 2) / 3) :=
    max_eq_left (neg_nonneg.mpr hθ1)
  have hm2n : max (-((15 - d 1 - 2 * d 2) / 3)) 0 = -((15 - d 1 - 2 * d 2) / 3) :=
    max_eq_left (neg_nonneg.mpr hθ2)
  rw [EnergyNetwork.baseIneqRhs_apply, mulVec, dotProduct, fin_sum_nine]
  fin_cases i <;>
    simp only [EnergyNetwork.baseIneqMat_apply, jointWitnessNet_def, jointWitnessZTilde,
      jointWitnessBaseSupply, jointWitnessBaseAngle, embedAllocation_apply,
      ElectricalNetwork.lineSusceptanceMatrix_apply] <;>
    norm_num <;>
    linarith [hm0, hm0n, hm1, hm2, hm1n, hm2n]

private lemma jointWitness_baseIneq_mul_idRecourse_cols (i : Fin 12) (k : Fin 9) :
    (k ≠ 0 → k ≠ 1 → (jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i k = 0) ∧
      ((jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i 0 ^ 2 +
        (jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i 1 ^ 2 ≤ 2) ∧
      (|(jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i 0| +
        |(jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i 1| ≤ 2) := by
  have hk_zero : ∀ r : Fin 9, k ≠ 0 → k ≠ 1 → jointWitnessIdRecourse r k = 0 := by
    intro r hk0 hk1
    simp [jointWitnessIdRecourse, hk0, hk1]
  refine ⟨fun hk0 hk1 ↦ ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [hk_zero r hk0 hk1, mul_zero]
  · rw [Matrix.mul_apply, Matrix.mul_apply, fin_sum_nine, fin_sum_nine]
    fin_cases i <;>
      simp [EnergyNetwork.baseIneqMat_apply, jointWitnessNet_def, jointWitnessIdRecourse,
        ElectricalNetwork.lineSusceptanceMatrix_apply] <;>
      norm_num
  · rw [Matrix.mul_apply, Matrix.mul_apply, fin_sum_nine, fin_sum_nine]
    fin_cases i <;>
      simp [EnergyNetwork.baseIneqMat_apply, jointWitnessNet_def, jointWitnessIdRecourse,
        ElectricalNetwork.lineSusceptanceMatrix_apply] <;>
      norm_num

private lemma jointWitness_row_l2_le_sqrt_two (i : Fin 12) :
    l2VecNorm (fun k : Fin 9 ↦ (jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i k) ≤
      Real.sqrt 2 := by
  rw [l2VecNorm_eq_sqrt_sum_sq, fin_sum_nine]
  refine Real.sqrt_le_sqrt ?_
  have hc := jointWitness_baseIneq_mul_idRecourse_cols i
  have hz : ∀ k : Fin 9, k ≠ 0 → k ≠ 1 →
      (jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i k = 0 :=
    fun k hk0 hk1 ↦ (hc k).1 hk0 hk1
  rw [hz 2 (by decide) (by decide), hz 3 (by decide) (by decide),
    hz 4 (by decide) (by decide), hz 5 (by decide) (by decide),
    hz 6 (by decide) (by decide), hz 7 (by decide) (by decide),
    hz 8 (by decide) (by decide)]
  simpa using (hc 0).2.1

private lemma jointWitness_socp_laplace (b : ℝ) (hb : 0 < b) (hb_le : b ≤ 1 / 5) :
    ∀ d ∈ jointWitnessDemandDomain,
      SatisfiesAnalyticSOCP jointWitnessNet.baseIneqMat jointWitnessNet.baseIneqRhs
        ((Real.sqrt 2 * b) • (1 : Matrix (Fin 9) (Fin 9) ℝ))
        (fun _ ↦ ProbabilityTheory.gaussSafetyFactor (1 / 60))
        (jointWitnessZTilde d) jointWitnessIdRecourse := by
  intro d hd
  rw [satisfiesAnalyticSOCP_iff]
  intro i
  have hnorm :
      l2VecNorm (fun k : Fin 9 ↦
          ((jointWitnessNet.baseIneqMat * jointWitnessIdRecourse *
            ((Real.sqrt 2 * b) • (1 : Matrix (Fin 9) (Fin 9) ℝ))) i k)) ≤ 2 * b := by
    have hsmul : (fun k : Fin 9 ↦
          ((jointWitnessNet.baseIneqMat * jointWitnessIdRecourse *
            ((Real.sqrt 2 * b) • (1 : Matrix (Fin 9) (Fin 9) ℝ))) i k)) =
        fun k : Fin 9 ↦ (Real.sqrt 2 * b) *
          ((jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i k) := by
      ext k; simp [Matrix.mul_smul]
    rw [hsmul, l2VecNorm_eq_sqrt_sum_sq]
    simp_rw [mul_pow, ← Finset.mul_sum]
    have hs : 0 ≤ Real.sqrt 2 * b := by positivity
    rw [show Real.sqrt 2 ^ 2 * b ^ 2 * ∑ x : Fin 9,
          (jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i x ^ 2 =
        (Real.sqrt 2 * b) ^ 2 * ∑ x : Fin 9,
          (jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i x ^ 2 by ring]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs, ← l2VecNorm_eq_sqrt_sum_sq]
    calc (Real.sqrt 2 * b) *
          l2VecNorm (fun k : Fin 9 ↦ (jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i k)
        ≤ (Real.sqrt 2 * b) * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_left (jointWitness_row_l2_le_sqrt_two i) hs
      _ = (Real.sqrt 2 * Real.sqrt 2) * b := by ring
      _ = 2 * b := by rw [Real.mul_self_sqrt zero_le_two]
  have hg : ProbabilityTheory.gaussSafetyFactor (1 / 60) ≤ 4 := by
    rw [ProbabilityTheory.gaussSafetyFactor_apply]
    have h16 : (2 : ℝ) / (9 * (1 / 60)) ≤ 4 ^ 2 := by norm_num
    exact (Real.sqrt_le_sqrt h16).trans_eq (Real.sqrt_sq (by norm_num))
  have hterm : ProbabilityTheory.gaussSafetyFactor (1 / 60) *
      l2VecNorm (fun k : Fin 9 ↦
        ((jointWitnessNet.baseIneqMat * jointWitnessIdRecourse *
          ((Real.sqrt 2 * b) • (1 : Matrix (Fin 9) (Fin 9) ℝ))) i k)) ≤ 5 := by
    calc ProbabilityTheory.gaussSafetyFactor (1 / 60) *
          l2VecNorm (fun k : Fin 9 ↦
            ((jointWitnessNet.baseIneqMat * jointWitnessIdRecourse *
              ((Real.sqrt 2 * b) • (1 : Matrix (Fin 9) (Fin 9) ℝ))) i k))
        ≤ 4 * (2 * b) := mul_le_mul hg hnorm (l2VecNorm_nonneg _) (by norm_num)
      _ ≤ 4 * (2 * (1 / 5)) := by linarith
      _ ≤ 5 := by norm_num
  linarith [jointWitness_row_slack_ge_five hd i]

private lemma jointWitness_socp_gaussian :
    ∀ d ∈ jointWitnessDemandDomain,
      SatisfiesAnalyticSOCP jointWitnessNet.baseIneqMat jointWitnessNet.baseIneqRhs
        (((1 / 2 : ℝ)) • (1 : Matrix (Fin 9) (Fin 9) ℝ))
        (fun _ ↦ (gaussianReal 0 1).quantile (1 - 1 / 60))
        (jointWitnessZTilde d) jointWitnessIdRecourse := by
  intro d hd
  have hq : (gaussianReal 0 1).quantile (1 - 1 / 60) ≤
      ProbabilityTheory.gaussSafetyFactor (1 / 60) := by
    have ht0 : (0 : ℝ) < 1 - 1 / 60 := by norm_num
    have ht1 : (1 - 1 / 60 : ℝ) < 1 := by norm_num
    refine (Measure.quantile_le_iff (gaussianReal 0 1) ht0 ht1).mpr ?_
    rw [cdf_eq_real]
    have hsym := ProbabilityTheory.IsSymmetricUnimodalZero.of_gaussianReal 1
    have hLp : MemLp id 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
    have hmom : ∫ x, x ^ 2 ∂gaussianReal 0 1 ≤ (1 : ℝ) ^ 2 := by
      have hv := variance_of_integral_eq_zero (μ := gaussianReal 0 1)
        aemeasurable_id integral_id_gaussianReal
      rw [variance_id_gaussianReal] at hv
      norm_num at hv
      linarith [hv]
    have hI := hsym.measureReal_Iic_ge_of_gaussSafetyFactor hLp (c := -gaussSafetyFactor (1 / 60))
      (η := 1 / 60) (σ := 1) (by norm_num) zero_le_one hmom (by simp)
    have hset : {x : ℝ | -gaussSafetyFactor (1 / 60) + x ≤ 0} =
        Set.Iic (gaussSafetyFactor (1 / 60)) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iic]; constructor <;> intro h <;> linarith
    rwa [hset] at hI
  rw [satisfiesAnalyticSOCP_iff]
  intro i
  have hnorm :
      l2VecNorm (fun k : Fin 9 ↦
          ((jointWitnessNet.baseIneqMat * jointWitnessIdRecourse *
            (((1 / 2 : ℝ)) • (1 : Matrix (Fin 9) (Fin 9) ℝ))) i k)) ≤
        (1 / 2 : ℝ) * Real.sqrt 2 := by
    have hsmul : (fun k : Fin 9 ↦
          ((jointWitnessNet.baseIneqMat * jointWitnessIdRecourse *
            (((1 / 2 : ℝ)) • (1 : Matrix (Fin 9) (Fin 9) ℝ))) i k)) =
        fun k : Fin 9 ↦ (1 / 2 : ℝ) *
          ((jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i k) := by
      ext k; simp [Matrix.mul_smul]
    rw [hsmul, l2VecNorm_eq_sqrt_sum_sq]
    simp_rw [mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num), ← l2VecNorm_eq_sqrt_sum_sq]
    exact mul_le_mul_of_nonneg_left (jointWitness_row_l2_le_sqrt_two i) (by norm_num)
  have hprod_sq :
      ((ProbabilityTheory.gaussSafetyFactor (1 / 60)) * ((1 / 2 : ℝ) * Real.sqrt 2)) ^ 2 ≤
        5 ^ 2 := by
    rw [ProbabilityTheory.gaussSafetyFactor_apply, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt zero_le_two]
    norm_num
  have hprod : ProbabilityTheory.gaussSafetyFactor (1 / 60) * ((1 / 2 : ℝ) * Real.sqrt 2) ≤ 5 :=
    le_of_sq_le_sq hprod_sq (by positivity)
  have hterm : (gaussianReal 0 1).quantile (1 - 1 / 60) *
      l2VecNorm (fun k : Fin 9 ↦
        ((jointWitnessNet.baseIneqMat * jointWitnessIdRecourse *
          (((1 / 2 : ℝ)) • (1 : Matrix (Fin 9) (Fin 9) ℝ))) i k)) ≤ 5 := by
    calc (gaussianReal 0 1).quantile (1 - 1 / 60) *
          l2VecNorm (fun k : Fin 9 ↦
            ((jointWitnessNet.baseIneqMat * jointWitnessIdRecourse *
              (((1 / 2 : ℝ)) • (1 : Matrix (Fin 9) (Fin 9) ℝ))) i k))
        ≤ ProbabilityTheory.gaussSafetyFactor (1 / 60) * ((1 / 2 : ℝ) * Real.sqrt 2) :=
          mul_le_mul hq hnorm (l2VecNorm_nonneg _)
            (ProbabilityTheory.gaussSafetyFactor_pos (by norm_num)).le
      _ ≤ 5 := hprod
  linarith [jointWitness_row_slack_ge_five hd i]

private lemma jointWitness_boxVertex_feasible :
    ∀ d ∈ jointWitnessDemandDomain, ∀ v : Fin 9 → Bool,
      jointWitnessNet.baseIneqMat *ᵥ jointWitnessZTilde d ≤
        jointWitnessNet.baseIneqRhs -
          jointWitnessNet.baseIneqMat *ᵥ
            (jointWitnessIdRecourse *ᵥ
              ChanceConstrained.boxVertex (fun _ : Fin 9 ↦ (-2 : ℝ)) (fun _ ↦ 2) v) := by
  intro d hd v i
  have hz_bnd : ∀ ξ ∈ Set.Icc (fun _ : Fin 9 ↦ (-2 : ℝ)) (fun _ ↦ 2),
      |(jointWitnessNet.baseIneqMat *ᵥ (jointWitnessIdRecourse *ᵥ ξ)) i| ≤ 4 := by
    intro ξ hξ
    have hξ0 : |ξ 0| ≤ 2 := abs_le.mpr ⟨hξ.1 0, hξ.2 0⟩
    have hξ1 : |ξ 1| ≤ 2 := abs_le.mpr ⟨hξ.1 1, hξ.2 1⟩
    rw [Matrix.mulVec_mulVec, mulVec, dotProduct, fin_sum_nine]
    have hc := jointWitness_baseIneq_mul_idRecourse_cols i
    have hz : ∀ k : Fin 9, k ≠ 0 → k ≠ 1 →
        (jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i k = 0 :=
      fun k hk0 hk1 ↦ (hc k).1 hk0 hk1
    rw [hz 2 (by decide) (by decide), hz 3 (by decide) (by decide),
      hz 4 (by decide) (by decide), hz 5 (by decide) (by decide),
      hz 6 (by decide) (by decide), hz 7 (by decide) (by decide),
      hz 8 (by decide) (by decide)]
    simp only [zero_mul, add_zero]
    calc |(jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i 0 * ξ 0 +
          (jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i 1 * ξ 1|
        ≤ |(jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i 0 * ξ 0| +
          |(jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i 1 * ξ 1| := abs_add_le _ _
      _ = |(jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i 0| * |ξ 0| +
          |(jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i 1| * |ξ 1| := by
            rw [abs_mul, abs_mul]
      _ ≤ |(jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i 0| * 2 +
          |(jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i 1| * 2 := by
            gcongr
      _ = (|(jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i 0| +
          |(jointWitnessNet.baseIneqMat * jointWitnessIdRecourse) i 1|) * 2 := by ring
      _ ≤ 2 * 2 := mul_le_mul_of_nonneg_right (hc 0).2.2 (by norm_num)
      _ = 4 := by norm_num
  have hvmem := ChanceConstrained.boxVertex_mem_Icc
    (fun _ : Fin 9 ↦ (by norm_num : (-2 : ℝ) ≤ 2)) v
  have hbi := (abs_le.mp (hz_bnd _ hvmem)).2
  have hslack := jointWitness_row_slack_ge_five hd i
  simp only [Pi.sub_apply]
  linarith

private lemma jointWitness_laplace_box_mass {b : ℝ} (hb : 0 < b) (hb_le : b ≤ 1 / 5) :
    (1 - 1 / 5 : ℝ) ≤ (piqLaplaceNoise 9 b).real
      (Set.Icc (fun _ : Fin 9 ↦ (-2 : ℝ)) (fun _ ↦ 2)) := by
  have hprob1 : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have hprob9 : IsProbabilityMeasure (piqLaplaceNoise 9 b) := by
    rw [piqLaplaceNoise_def]
    exact InformationTheory.isProbabilityMeasure_laplacePiMeasure hb 0
  have hexp10 : Real.exp (-2 / b) ≤ 1 / 243 := by
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h10 : (243 : ℝ) ≤ Real.exp 10 := by
      have hp : (3 : ℝ) ^ 5 ≤ Real.exp 2 ^ 5 := pow_le_pow_left₀ (by norm_num) h3 5
      rw [← Real.exp_nat_mul] at hp
      norm_num at hp ⊢; exact hp
    have hdiv : 10 ≤ 2 / b := by
      rw [le_div_iff₀ hb]
      linarith
    have hexp_ge : (243 : ℝ) ≤ Real.exp (2 / b) := h10.trans (Real.exp_le_exp.mpr hdiv)
    rw [show (-2 : ℝ) / b = -(2 / b) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have h1d : ∀ k : Fin 9,
      ((piqLaplaceNoise 9 b).real {ξ : Fin 9 → ℝ | ξ k ∈ Set.Icc (-2 : ℝ) 2}ᶜ) ≤ 1 / 243 := by
    intro k
    have hmap : (piqLaplaceNoise 9 b).map (Function.eval k) =
        TauCeti.Probability.laplaceMeasure 0 b := by
      rw [piqLaplaceNoise_def]
      exact InformationTheory.laplacePiMeasure_map_eval hb 0 k
    have hcompl : {ξ : Fin 9 → ℝ | ξ k ∈ Set.Icc (-2 : ℝ) 2}ᶜ =
        (Function.eval k) ⁻¹' (Set.Icc (-2 : ℝ) 2)ᶜ := by
      ext ξ; simp
    rw [hcompl, ← map_measureReal_apply (measurable_pi_apply k) measurableSet_Icc.compl, hmap,
      probReal_compl_eq_one_sub measurableSet_Icc]
    have hle2 := TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb
      (b := b) (μ := 0) (x := -2) (by norm_num)
    have hgt2 := TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb
      (b := b) (μ := 0) (x := 2) (by norm_num)
    have hIio : (TauCeti.Probability.laplaceMeasure 0 b).real (Set.Iio (-2)) ≤
        Real.exp (-2 / b) / 2 := by
      refine (measureReal_mono (Set.Iio_subset_Iic_self : Set.Iio (-2 : ℝ) ⊆ Set.Iic (-2))).trans
        ?_
      exact le_of_eq (by simpa using hle2)
    have hSplit : (Set.Icc (-2 : ℝ) 2)ᶜ = Set.Iio (-2) ∪ Set.Ioi 2 := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        not_and, not_le]
      exact ⟨fun h ↦ or_iff_not_imp_left.mpr fun hlt ↦ h (not_lt.mp hlt),
        fun h h1 ↦ h.elim (fun h2 ↦ absurd h1 h2.not_ge) id⟩
    have hU := measureReal_union_le (μ := TauCeti.Probability.laplaceMeasure 0 b)
      (Set.Iio (-2)) (Set.Ioi 2)
    rw [← hSplit, probReal_compl_eq_one_sub measurableSet_Icc] at hU
    have hneg : -(2 - (0 : ℝ)) / b = -2 / b := by ring
    rw [hneg] at hgt2
    linarith
  have hIcc : Set.Icc (fun _ : Fin 9 ↦ (-2 : ℝ)) (fun _ ↦ 2) =
      (⋃ k : Fin 9, {ξ : Fin 9 → ℝ | ξ k ∈ Set.Icc (-2 : ℝ) 2}ᶜ)ᶜ := by
    ext ξ; simp [Pi.le_def, forall_and]
  have hmeas : ∀ k : Fin 9, MeasurableSet {ξ : Fin 9 → ℝ | ξ k ∈ Set.Icc (-2 : ℝ) 2}ᶜ :=
    fun k ↦ (measurableSet_Icc.preimage (measurable_pi_apply k)).compl
  rw [hIcc, probReal_compl_eq_one_sub (MeasurableSet.iUnion hmeas)]
  have hunion := (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun k _ ↦ h1d k)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hunion
  linarith

/-- Joint end-to-end verification of query implementability (`IsImplementableQuery`), balance
equations (`SatisfiesBalanceEquations`), pure Laplace differential privacy (Theorems 2 and 3),
Gaussian $(\varepsilon, \delta)$-differential privacy (Theorem 4), $T = 2$ iterative composition
(Theorem 5), SOCP and chance-constrained feasibility (`SatisfiesAnalyticSOCP`,
`IsChanceConstrainedFeasible`), rectangular vertex equivalence (Equation `(6)`), and Section 4
("Objective function reformulation") / Section 5 Equations `(8)`–`(9)` variance identities and
convexity on `jointWitnessNet.toBaseProblem`. -/
theorem jointWitness_stochastic_chanceConstrained_dp_laplace_and_gaussian :
    let P := jointWitnessNet.toBaseProblem
    let I := jointWitnessIdMat
    let Z := jointWitnessIdRecourse
    let S := jointWitnessSumMat
    let ZS := jointWitnessSumRecourse
    let zT := jointWitnessZTilde
    let D := jointWitnessDemandDomain
    let PξL := piqLaplaceNoise 9 (1 / 10)
    let PξG := isotropicGaussianNoise 9 (1 / 2)
    let cLin : Fin 9 → ℝ := ![1, 20, 20, 0, 0, 0, 0, 0, 0]
    let cQuad₁ : Fin 9 → ℝ := ![1, 20, 20, 0, 0, 0, 0, 0, 0]
    let cQuad₂ : Fin 9 → ℝ := ![1 / 10, 1 / 10, 1 / 10, 0, 0, 0, 0, 0, 0]
    IsImplementableQuery P.eqMat (IdentityRecourseSet I) ∧
      IsImplementableQuery P.eqMat (SumRecourseSet S) ∧
      IsPureAlphaDPOn (1 / 10) D (piqReleaseMeasure I zT (fun _ ↦ Z) PξL) 1 ∧
      IsPureAlphaDPOn (1 / 10) D
        (psqReleaseMeasure S zT (fun _ ↦ ZS) (piqLaplaceNoise 1 (1 / 10))) 1 ∧
      IsAlphaDPOn (1 / 10) D (piqGaussianMeasure I zT (fun _ ↦ Z) (1 / 2)) (1 / 2) (1 / 10) ∧
      (∀ d ∈ D,
        SatisfiesBalanceEquations P.eqMat d (zT d) Z ∧
        IsChanceConstrainedFeasible P d (IdentityRecourseSet I) PξL (1 / 5) (zT d) Z ∧
        IsChanceConstrainedFeasible P d (IdentityRecourseSet I) PξG (1 / 5) (zT d) Z ∧
        ChanceConstrained.IsMeasureJCCFeasible PξL
          (affineInequalityConstraint P.ineqMat P.ineqRhs) (1 / 5) (zT d, Z) ∧
        (∀ ξ ∈ Set.Icc (fun _ : Fin 9 ↦ (-2 : ℝ)) (fun _ ↦ 2),
          P.ineqMat *ᵥ affineRecourse (zT d) Z ξ ≤ P.ineqRhs)) ∧
      (let stepRelease := piqReleaseMeasure I zT (fun _ ↦ Z) (piqLaplaceNoise 9 (1 / 5))
       let accept := fun y : Fin 9 → ℝ ↦ 0 ≤ y 0 ∧ y 0 ≤ 30 ∧ 0 ≤ y 1 ∧ y 1 ≤ 30
       let iterMech := fun d ↦
         (Measure.pi fun _ : Fin 2 ↦ stepRelease d).map (sequentialAcceptSelect accept)
       iterStepBound (1 / 5) (1 / 25) = 2 ∧
         IsPureAlphaDPOn (1 / 10) D iterMech 1 ∧
         ∀ d ∈ D, 1 - (1 / 25 : ℝ) ≤ (iterMech d).real {y | accept y}) ∧
      (∀ d ∈ D,
        expectedCost (quadraticCost cQuad₁ cQuad₂) PξL (zT d) Z =
          analyticQuadraticExpectedCost cQuad₁ cQuad₂
            ((2 * (1 / 10 : ℝ) ^ 2) • (1 : Matrix (Fin 9) (Fin 9) ℝ)) (zT d) Z) ∧
      ConvexOn ℝ Set.univ
        (fun x : (Fin 9 → ℝ) × Matrix (Fin 9) (Fin 9) ℝ ↦
          lossVarianceTradeoffObj (1 / 2) cLin
            ((Real.sqrt 2 * (1 / 10)) • (1 : Matrix (Fin 9) (Fin 9) ℝ)) x.1 x.2) ∧
      ConvexOn ℝ Set.univ
        (fun x : (Fin 9 → ℝ) × Matrix (Fin 9) (Fin 9) ℝ ↦
          variableVarianceTradeoffObj (1 / 2) (quadraticCost cQuad₁ cQuad₂) PξL
            ((Real.sqrt 2 * (1 / 10)) • (1 : Matrix (Fin 9) (Fin 9) ℝ)) x.1 x.2) := by
  intro P I Z S ZS zT D PξL PξG cLin cQuad₁ cQuad₂
  obtain ⟨hI, hZ, hGZ, hS, hZS, hGZS⟩ := jointWitness_id_and_sum_props
  obtain ⟨hSens1, hSens2, hSensSum⟩ := jointWitness_sensitivities (1 / 10)
  have hImpI : IsImplementableQuery P.eqMat (IdentityRecourseSet I) := by
    dsimp only [P]
    rw [EnergyNetwork.toBaseProblem_eqMat]
    exact isImplementableQuery_iff.mpr ⟨Z, hZ, hGZ⟩
  have hImpS : IsImplementableQuery P.eqMat (SumRecourseSet S) := by
    dsimp only [P]
    rw [EnergyNetwork.toBaseProblem_eqMat]
    exact isImplementableQuery_iff.mpr ⟨ZS, hZS, hGZS⟩
  have hDP_piq : IsPureAlphaDPOn (1 / 10) D (piqReleaseMeasure I zT (fun _ ↦ Z) PξL) 1 := by
    have h := (isPureAlphaDPOn_piqReleaseMeasure hI (Δ := 1 / 10) (ε := 1) (by norm_num)
      one_pos (fun _ _ ↦ hZ) hSens1).1
    simpa [PξL] using h
  have hDP_psq : IsPureAlphaDPOn (1 / 10) D
      (psqReleaseMeasure S zT (fun _ ↦ ZS) (piqLaplaceNoise 1 (1 / 10))) 1 := by
    have h := isPureAlphaDPOn_psqReleaseMeasure (Δ := 1 / 10) (ε := 1) (by norm_num)
      one_pos (fun _ _ ↦ hZS) hSensSum
    simpa using h
  have hσ_gauss : (1 / 10 : ℝ) * Real.sqrt (2 * Real.log (1.25 / (1 / 10))) / (1 / 2) ≤ 1 / 2 := by
    have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp3 : (12.5 : ℝ) < Real.exp 3 := by
      have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 := by norm_num
      rw [h3, Real.exp_nat_mul]
      calc (12.5 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
        _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀ hexp1 (by norm_num) (by decide)
    have hlog : Real.log (1.25 / (1 / 10)) < 3 := by
      refine (Real.log_lt_iff_lt_exp (by norm_num)).mpr ?_
      calc (1.25 : ℝ) / (1 / 10) = 12.5 := by norm_num
        _ < Real.exp 3 := hexp3
    have hsq : Real.sqrt (2 * Real.log (1.25 / (1 / 10))) ≤ 2.5 := by
      refine (Real.sqrt_le_sqrt (show 2 * Real.log (1.25 / (1 / 10)) ≤ 2 * 3 by
        linarith)).trans ?_
      have h6 : (2 * 3 : ℝ) ≤ 2.5 ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt h6).trans_eq (Real.sqrt_sq (by norm_num))
    linarith
  have hDP_gauss : IsAlphaDPOn (1 / 10) D
      (piqGaussianMeasure I zT (fun _ ↦ Z) (1 / 2)) (1 / 2) (1 / 10) :=
    isAlphaDPOn_piqGaussianMeasure hI ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num) hσ_gauss (fun _ _ ↦ hZ) hSens2
  have hJCC_lap : ∀ d ∈ D, IsChanceConstrainedFeasible P d (IdentityRecourseSet I) PξL (1 / 5)
      (zT d) Z := by
    intro d hd
    have hμ : ∀ _ : Fin 9, ProbabilityTheory.IsSymmetricUnimodalZero
        (TauCeti.Probability.laplaceMeasure 0 (1 / 10)) :=
      fun _ ↦ ProbabilityTheory.IsSymmetricUnimodalZero.of_laplaceMeasure (by norm_num)
    have hLp : ∀ _ : Fin 9, MemLp id 2 (TauCeti.Probability.laplaceMeasure 0 (1 / 10)) := fun _ ↦
      (memLp_two_iff_integrable_sq
        (TauCeti.Probability.integrable_id_laplaceMeasure 0).aestronglyMeasurable).mpr
        (by simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1 / 10) 0 2)
    have hdiag : ((Real.sqrt 2 * (1 / 10)) • (1 : Matrix (Fin 9) (Fin 9) ℝ)) =
        Matrix.diagonal fun _ : Fin 9 ↦
          Real.sqrt (∫ x, x ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 (1 / 10)) := by
      have hmom : ∫ x, x ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 (1 / 10) =
          2 * (1 / 10 : ℝ) ^ 2 := by
        simpa using InformationTheory.integral_sq_sub_laplaceMeasure (b := 1 / 10) (by norm_num)
          (0 : ℝ)
      have hsq : Real.sqrt (2 * (1 / 10 : ℝ) ^ 2) = Real.sqrt 2 * (1 / 10) := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (by norm_num)]
      ext j k; by_cases hjk : j = k
      · subst hjk
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Matrix.diagonal_apply_eq]
        rw [hmom, hsq]
      · simp [hjk]
    have hsocp : SatisfiesAnalyticSOCP P.ineqMat P.ineqRhs
        ((Real.sqrt 2 * (1 / 10)) • (1 : Matrix (Fin 9) (Fin 9) ℝ))
        (fun _ ↦ ProbabilityTheory.gaussSafetyFactor (1 / 60)) (zT d) Z := by
      dsimp only [P, zT, Z]
      rw [EnergyNetwork.toBaseProblem_ineqMat, EnergyNetwork.toBaseProblem_ineqRhs]
      exact jointWitness_socp_laplace (1 / 10) (by norm_num) (by norm_num) d hd
    rw [hdiag] at hsocp
    have hsum : ∑ _ : Fin 12, (1 / 60 : ℝ) ≤ 1 / 5 := by norm_num
    have hbal : SatisfiesBalanceEquations P.eqMat d (zT d) Z := by
      dsimp only [P, zT, Z]
      rw [EnergyNetwork.toBaseProblem_eqMat]
      exact (jointWitness_balance d).1
    rw [show PξL = Measure.pi fun _ : Fin 9 ↦ TauCeti.Probability.laplaceMeasure 0 (1 / 10) by
      simp [PξL, piqLaplaceNoise_def, InformationTheory.laplacePiMeasure_def]]
    exact isChanceConstrainedFeasible_of_satisfiesAnalyticSOCP_gauss P d (IdentityRecourseSet I)
      hμ hLp (fun _ ↦ by norm_num) hsum hZ hbal hsocp
  have hJCC_gauss : ∀ d ∈ D, IsChanceConstrainedFeasible P d (IdentityRecourseSet I) PξG (1 / 5)
      (zT d) Z := by
    intro d hd
    have hprob : IsProbabilityMeasure PξG := by
      dsimp only [PξG]
      have heq : isotropicGaussianNoise 9 (1 / 2) =
          InformationTheory.gaussianPiMeasure (0 : Fin 9 → ℝ)
            (NNReal.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _)) := by
        rw [isotropicGaussianNoise_def, InformationTheory.gaussianPiMeasure_def]
        rfl
      rw [heq]
      exact InformationTheory.isProbabilityMeasure_gaussianPiMeasure 0 _
    have hsocpG : SatisfiesAnalyticSOCP P.ineqMat P.ineqRhs
        (((1 / 2 : ℝ)) • (1 : Matrix (Fin 9) (Fin 9) ℝ))
        (fun _ ↦ (gaussianReal 0 1).quantile (1 - 1 / 60)) (zT d) Z := by
      dsimp only [P, zT, Z]
      rw [EnergyNetwork.toBaseProblem_ineqMat, EnergyNetwork.toBaseProblem_ineqRhs]
      exact jointWitness_socp_gaussian d hd
    have hind := (satisfiesAnalyticSOCP_gaussian_iff P.ineqMat P.ineqRhs (zT d) Z
      (σ := 1 / 2) (ηBar := fun _ ↦ 1 / 60) (by norm_num)
      (fun _ ↦ ⟨by norm_num, by norm_num⟩)).mp hsocpG
    have hbal : SatisfiesBalanceEquations P.eqMat d (zT d) Z := by
      dsimp only [P, zT, Z]
      rw [EnergyNetwork.toBaseProblem_eqMat]
      exact (jointWitness_balance d).1
    refine isChanceConstrainedFeasible_iff.mpr ⟨hZ,
      isMeasureJCCFeasible_of_individual_sum_le P.ineqMat P.ineqRhs (zT d) Z hind
        (by norm_num),
      (ae_eqMat_affineRecourse_of_satisfiesBalanceEquations hbal _).2⟩
  have hbox_mass : (1 - 1 / 5 : ℝ) ≤
      PξL.real (Set.Icc (fun _ : Fin 9 ↦ (-2 : ℝ)) (fun _ ↦ 2)) :=
    jointWitness_laplace_box_mass (by norm_num) (by norm_num)
  have hT2 : iterStepBound (1 / 5) (1 / 25) = 2 := by
    rw [iterStepBound_def]
    have h25 : (1 / 25 : ℝ) = (1 / 5 : ℝ) ^ 2 := by norm_num
    have hdiv : Real.log (1 / 25) / Real.log (1 / 5) = 2 := by
      rw [h25, Real.log_pow]
      have hne : Real.log (1 / 5 : ℝ) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
      field_simp [hne]; norm_num
    rw [hdiv]; norm_num
  let accept : (Fin 9 → ℝ) → Prop := fun y ↦ 0 ≤ y 0 ∧ y 0 ≤ 30 ∧ 0 ≤ y 1 ∧ y 1 ≤ 30
  have hAcc : MeasurableSet {y : Fin 9 → ℝ | accept y} := by
    have hEq : {y : Fin 9 → ℝ | accept y} =
        ((Function.eval (0 : Fin 9)) ⁻¹' Set.Icc 0 30) ∩
        ((Function.eval (1 : Fin 9)) ⁻¹' Set.Icc 0 30) := by
      ext y; simp [accept, Set.mem_Icc, and_assoc]
    rw [hEq]
    exact (measurableSet_Icc.preimage (measurable_pi_apply 0)).inter
      (measurableSet_Icc.preimage (measurable_pi_apply 1))
  have hIter := iterative_piq_pureAlphaDP_and_feasibility hI (η := 1 / 5) (μ := 1 / 25) (k := 1)
    (Δ := 1 / 10) (ε := 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num) one_pos hT2 (fun _ _ ↦ hZ) hSens1 hAcc
  have hIter' :
      IsPureAlphaDPOn (1 / 10) D
        (fun d ↦ (Measure.pi fun _ : Fin 2 ↦
          piqReleaseMeasure I zT (fun _ ↦ Z) (piqLaplaceNoise 9 (1 / 5)) d).map
            (sequentialAcceptSelect accept)) 1 ∧
        ∀ d ∈ D,
          1 - (1 / 5 : ℝ) ≤
              (piqReleaseMeasure I zT (fun _ ↦ Z) (piqLaplaceNoise 9 (1 / 5)) d).real
                {y | accept y} →
            1 - (1 / 5 : ℝ) ^ (1 + 1) ≤
                ((Measure.pi fun _ : Fin 2 ↦
                  piqReleaseMeasure I zT (fun _ ↦ Z) (piqLaplaceNoise 9 (1 / 5)) d).map
                    (sequentialAcceptSelect accept)).real {y | accept y} ∧
              1 - (1 / 25 : ℝ) ≤
                ((Measure.pi fun _ : Fin 2 ↦
                  piqReleaseMeasure I zT (fun _ ↦ Z) (piqLaplaceNoise 9 (1 / 5)) d).map
                    (sequentialAcceptSelect accept)).real {y | accept y} := by
    dsimp only at hIter
    rw [show ((1 + 1 : ℕ) : ℝ) * (1 / 10) / 1 = 1 / 5 by norm_num] at hIter
    exact hIter
  have hIter_acc : ∀ d ∈ D, 1 - (1 / 25 : ℝ) ≤
      ((Measure.pi fun _ : Fin 2 ↦
        piqReleaseMeasure I zT (fun _ ↦ Z) (piqLaplaceNoise 9 (1 / 5)) d).map
          (sequentialAcceptSelect accept)).real {y | accept y} := by
    intro d hd
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
    simp only [Set.mem_Icc] at h0 h1 h2
    have hsingle : (1 - 1 / 5 : ℝ) ≤
        (piqReleaseMeasure I zT (fun _ ↦ Z) (piqLaplaceNoise 9 (1 / 5)) d).real
          {y | accept y} := by
      rw [piqReleaseMeasure_def]
      have hm : Measurable fun ξ : Fin 9 → ℝ ↦ I *ᵥ affineRecourse (zT d) Z ξ := by
        simp only [affineRecourse_apply]
        exact ((Matrix.mulVecLin I).continuous_of_finiteDimensional.measurable).comp
          (((Matrix.mulVecLin Z).continuous_of_finiteDimensional.measurable).const_add _)
      have _ : IsProbabilityMeasure (piqLaplaceNoise 9 (1 / 5)) := by
        rw [piqLaplaceNoise_def]
        exact InformationTheory.isProbabilityMeasure_laplacePiMeasure (by norm_num) 0
      rw [map_measureReal_apply hm hAcc]
      refine (jointWitness_laplace_box_mass (b := 1 / 5) (by norm_num) le_rfl).trans
        (measureReal_mono fun ξ hξ ↦ ?_)
      have hξ0 : ξ 0 ∈ Set.Icc (-2 : ℝ) 2 := ⟨hξ.1 0, hξ.2 0⟩
      have hξ1 : ξ 1 ∈ Set.Icc (-2 : ℝ) 2 := ⟨hξ.1 1, hξ.2 1⟩
      have hy0 : (I *ᵥ affineRecourse (zT d) Z ξ) 0 = d 0 + d 1 + d 2 - 10 + ξ 0 := by
        rw [affineRecourse_apply, mulVec, dotProduct, fin_sum_nine]
        simp only [Pi.add_apply, mulVec, dotProduct, fin_sum_nine]
        simp [I, Z, zT, jointWitnessIdMat, jointWitnessIdRecourse, jointWitnessZTilde,
          jointWitnessBaseSupply]
      have hy1 : (I *ᵥ affineRecourse (zT d) Z ξ) 1 = 5 + ξ 1 := by
        rw [affineRecourse_apply, mulVec, dotProduct, fin_sum_nine]
        simp only [Pi.add_apply, mulVec, dotProduct, fin_sum_nine]
        simp [I, Z, zT, jointWitnessIdMat, jointWitnessIdRecourse, jointWitnessZTilde,
          jointWitnessBaseSupply]
      change accept (I *ᵥ affineRecourse (zT d) Z ξ)
      simp only [accept, hy0, hy1]
      exact ⟨by linarith [hξ0.1], by linarith [hξ0.2], by linarith [hξ1.1], by linarith [hξ1.2]⟩
    exact (hIter'.2 d hd hsingle).2
  have _ : IsProbabilityMeasure PξL := by
    dsimp only [PξL]; rw [piqLaplaceNoise_def]
    exact InformationTheory.isProbabilityMeasure_laplacePiMeasure (by norm_num) 0
  have hc_int : ∀ (z : Fin 9 → ℝ) (Zm : Matrix (Fin 9) (Fin 9) ℝ),
      Integrable (fun ξ ↦ quadraticCost cQuad₁ cQuad₂ (affineRecourse z Zm ξ)) PξL := by
    intro z Zm
    have hprob1 : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (1 / 10)) :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (by norm_num) 0
    have hLp1 : MemLp id 2 (TauCeti.Probability.laplaceMeasure 0 (1 / 10)) :=
      (memLp_two_iff_integrable_sq
        (TauCeti.Probability.integrable_id_laplaceMeasure 0).aestronglyMeasurable).mpr
        (by simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1 / 10) 0 2)
    have hLp : ∀ k : Fin 9, MemLp (fun ξ : Fin 9 → ℝ ↦ ξ k) 2 PξL := fun k ↦ by
      dsimp only [PξL]; rw [piqLaplaceNoise_def, InformationTheory.laplacePiMeasure_def]
      exact hLp1.comp_measurePreserving (measurePreserving_eval _ k)
    have haff : ∀ ξ : Fin 9 → ℝ, quadraticCost cQuad₁ cQuad₂ (affineRecourse z Zm ξ) =
        ∑ i : Fin 9, (cQuad₁ i * (z i + ∑ k : Fin 9, Zm i k * ξ k) +
          cQuad₂ i * (z i + ∑ k : Fin 9, Zm i k * ξ k) ^ 2) := fun ξ ↦ by
      rw [quadraticCost_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [affineRecourse_apply, mulVec, dotProduct]
    simp_rw [haff]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hsumLp : MemLp (fun ξ : Fin 9 → ℝ ↦ ∑ k : Fin 9, Zm i k * ξ k) 2 PξL := by
      have h := Finset.sum_induction (s := Finset.univ)
        (f := fun k (ξ : Fin 9 → ℝ) ↦ Zm i k * ξ k)
        (p := fun g ↦ MemLp g 2 PξL) (fun _ _ ha hb ↦ ha.add hb) (memLp_const 0)
        fun k _ ↦ (hLp k).const_mul (Zm i k)
      rwa [show (∑ k : Fin 9, fun ξ : Fin 9 → ℝ ↦ Zm i k * ξ k) =
          (fun ξ : Fin 9 → ℝ ↦ ∑ k : Fin 9, Zm i k * ξ k) from
        funext fun ξ ↦ Finset.sum_apply ξ Finset.univ _] at h
    have hcoord : MemLp (fun ξ : Fin 9 → ℝ ↦ z i + ∑ k : Fin 9, Zm i k * ξ k) 2 PξL :=
      (memLp_const (z i)).add hsumLp
    have hsqInt : Integrable (fun ξ : Fin 9 → ℝ ↦ (z i + ∑ k : Fin 9, Zm i k * ξ k) ^ 2) PξL := by
      have h := hcoord.integrable_mul hcoord
      rwa [show ((fun ξ : Fin 9 → ℝ ↦ z i + ∑ k : Fin 9, Zm i k * ξ k) *
          (fun ξ : Fin 9 → ℝ ↦ z i + ∑ k : Fin 9, Zm i k * ξ k)) =
          fun ξ : Fin 9 → ℝ ↦ (z i + ∑ k : Fin 9, Zm i k * ξ k) ^ 2 from
        funext fun ξ ↦ (sq _).symm] at h
    exact ((hcoord.integrable one_le_two).const_mul _).add (hsqInt.const_mul _)
  refine ⟨hImpI, hImpS, hDP_piq, hDP_psq, hDP_gauss, fun d hd ↦ ?_,
    ⟨hT2, hIter'.1, hIter_acc⟩,
    fun d _ ↦ expectedCost_quadraticCost_piqLaplaceNoise cQuad₁ cQuad₂ (zT d) Z (by norm_num),
    convexOn_lossVarianceTradeoffObj (by norm_num) cLin _,
    convexOn_variableVarianceTradeoffObj ⟨by norm_num, by norm_num⟩
      (convexOn_quadraticCost cQuad₁ fun i ↦ by dsimp only [cQuad₂]; fin_cases i <;> norm_num)
      hc_int _⟩
  have hbal : SatisfiesBalanceEquations P.eqMat d (zT d) Z := by
    dsimp only [P, zT, Z]
    rw [EnergyNetwork.toBaseProblem_eqMat]
    exact (jointWitness_balance d).1
  have hvert : ∀ v : Fin 9 → Bool, P.ineqMat *ᵥ zT d ≤ P.ineqRhs -
      P.ineqMat *ᵥ (Z *ᵥ ChanceConstrained.boxVertex (fun _ : Fin 9 ↦ (-2 : ℝ))
        (fun _ ↦ 2) v) := by
    dsimp only [P, zT, Z]
    rw [EnergyNetwork.toBaseProblem_ineqMat, EnergyNetwork.toBaseProblem_ineqRhs]
    exact jointWitness_boxVertex_feasible d hd
  exact ⟨hbal, hJCC_lap d hd, hJCC_gauss d hd,
    isMeasureJCCFeasible_of_boxVertex_affine (fun _ ↦ by norm_num) P.ineqMat P.ineqRhs
      (zT d) Z hbox_mass hvert,
    (forall_mem_Icc_affineRecourse_le_iff_boxVertex (fun _ ↦ by norm_num)
      P.ineqMat P.ineqRhs (zT d) Z).mpr hvert⟩

/-- Theorem 6 (`margellos_sample_chanceConstrainedFeasible_confidence`) instantiated directly on
the concrete three-bus network `jointWitnessNet.toBaseProblem` for every `d ∈ [8, 9]^3` and
constant policy `(fun _ ↦ jointWitnessZTilde d, fun _ ↦ jointWitnessIdRecourse)` under
`piqLaplaceNoise 9 (1 / 10)`: establishes the `1 - 1 / 10` confidence bound together with strictly
positive `(4 / 5) ^ N` antecedent probability on the `[-2, 2]^9` hypercube. -/
theorem jointWitness_margellos_sample_confidence {N : ℕ}
    (hN_bound : ChanceConstrained.margellosSampleBound 9 (1 / 5) (1 / 10) ≤ N)
    (hN : 0 < N := ChanceConstrained.pos_of_margellosSampleBound (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hN_bound) :
    let P := jointWitnessNet.toBaseProblem
    let Pξ := piqLaplaceNoise 9 (1 / 10)
    let Q := IdentityRecourseSet jointWitnessIdMat
    ∀ d ∈ jointWitnessDemandDomain,
      let z : (Fin N → Fin 9 → ℝ) → Fin 9 → ℝ := fun _ ↦ jointWitnessZTilde d
      let Z : (Fin N → Fin 9 → ℝ) → Matrix (Fin 9) (Fin 9) ℝ :=
        fun _ ↦ jointWitnessIdRecourse
      (1 - (1 / 10 : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ Pξ).real
        {ω : Fin N → Fin 9 → ℝ |
          ((∀ v : Fin 9 → Bool,
            P.ineqMat *ᵥ z ω ≤ P.ineqRhs - P.ineqMat *ᵥ (Z ω *ᵥ ChanceConstrained.boxVertex
              (ChanceConstrained.sampleBoxLower hN ω)
              (ChanceConstrained.sampleBoxUpper hN ω) v)) ∧
            Z ω ∈ Q ∧ SatisfiesBalanceEquations P.eqMat d (z ω) (Z ω)) →
            IsChanceConstrainedFeasible P d Q Pξ (1 / 5) (z ω) (Z ω)}) ∧
      ((4 / 5 : ℝ) ^ N ≤ (Measure.pi fun _ : Fin N ↦ Pξ).real
        {ω : Fin N → Fin 9 → ℝ |
          (∀ v : Fin 9 → Bool,
            P.ineqMat *ᵥ z ω ≤ P.ineqRhs - P.ineqMat *ᵥ (Z ω *ᵥ ChanceConstrained.boxVertex
              (ChanceConstrained.sampleBoxLower hN ω)
              (ChanceConstrained.sampleBoxUpper hN ω) v)) ∧
            Z ω ∈ Q ∧ SatisfiesBalanceEquations P.eqMat d (z ω) (Z ω)} ∧
        0 < (Measure.pi fun _ : Fin N ↦ Pξ).real
          {ω : Fin N → Fin 9 → ℝ |
            (∀ v : Fin 9 → Bool,
              P.ineqMat *ᵥ z ω ≤ P.ineqRhs - P.ineqMat *ᵥ (Z ω *ᵥ ChanceConstrained.boxVertex
                (ChanceConstrained.sampleBoxLower hN ω)
                (ChanceConstrained.sampleBoxUpper hN ω) v)) ∧
              Z ω ∈ Q ∧ SatisfiesBalanceEquations P.eqMat d (z ω) (Z ω)}) := by
  intro P Pξ Q d hd z Z
  have hprob : IsProbabilityMeasure Pξ := by
    dsimp only [Pξ]; rw [piqLaplaceNoise_def]
    exact InformationTheory.isProbabilityMeasure_laplacePiMeasure (by norm_num) 0
  refine ⟨margellos_sample_chanceConstrainedFeasible_confidence P d Q Pξ z Z
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hN_bound hN, ?_⟩
  let B : Set (Fin 9 → ℝ) := Set.Icc (fun _ : Fin 9 ↦ (-2 : ℝ)) (fun _ ↦ 2)
  have hB_mass : (4 / 5 : ℝ) ≤ Pξ.real B := by
    have h := jointWitness_laplace_box_mass (b := 1 / 10) (by norm_num) (by norm_num)
    change (1 - 1 / 5 : ℝ) ≤ Pξ.real B at h
    linarith
  have hBoxN : (4 / 5 : ℝ) ^ N ≤
      (Measure.pi fun _ : Fin N ↦ Pξ).real (Set.univ.pi fun _ : Fin N ↦ B) := by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_fin]
    simp_rw [← measureReal_def]
    exact pow_le_pow_left₀ (by norm_num) hB_mass N
  have hsub : (Set.univ.pi fun _ : Fin N ↦ B) ⊆
      {ω : Fin N → Fin 9 → ℝ |
        (∀ v : Fin 9 → Bool,
          P.ineqMat *ᵥ z ω ≤ P.ineqRhs - P.ineqMat *ᵥ (Z ω *ᵥ ChanceConstrained.boxVertex
            (ChanceConstrained.sampleBoxLower hN ω)
            (ChanceConstrained.sampleBoxUpper hN ω) v)) ∧
          Z ω ∈ Q ∧ SatisfiesBalanceEquations P.eqMat d (z ω) (Z ω)} := by
    intro ω hω
    refine ⟨fun v ↦ ?_, jointWitness_id_and_sum_props.2.1, ?_⟩
    · have hsubBox : ChanceConstrained.sampleBoundingBox hN ω ⊆ B :=
        ChanceConstrained.sampleBoundingBox_subset_Icc_iff.mpr fun k ↦ hω k (Set.mem_univ k)
      have hvB : ChanceConstrained.boxVertex (ChanceConstrained.sampleBoxLower hN ω)
          (ChanceConstrained.sampleBoxUpper hN ω) v ∈ B :=
        hsubBox (ChanceConstrained.mem_sampleBoundingBox_iff.mpr
          (ChanceConstrained.boxVertex_mem_Icc
            (ChanceConstrained.sampleBoxLower_le_sampleBoxUpper hN ω) v))
      have hAll := (forall_mem_Icc_affineRecourse_le_iff_boxVertex
        (lower := fun _ : Fin 9 ↦ (-2 : ℝ)) (upper := fun _ : Fin 9 ↦ (2 : ℝ))
        (fun _ ↦ by norm_num) P.ineqMat P.ineqRhs (z ω) (Z ω)).mpr (by
          dsimp only [P, z, Z]
          rw [EnergyNetwork.toBaseProblem_ineqMat, EnergyNetwork.toBaseProblem_ineqRhs]
          exact jointWitness_boxVertex_feasible d hd)
      have hξ := hAll _ hvB
      rw [affineRecourse_apply, Matrix.mulVec_add] at hξ
      intro i
      exact le_sub_iff_add_le.mpr (hξ i)
    · dsimp only [P, z, Z]
      rw [EnergyNetwork.toBaseProblem_eqMat]
      exact (jointWitness_balance d).1
  have hge := hBoxN.trans (measureReal_mono hsub)
  exact ⟨hge, lt_of_lt_of_le (pow_pos (by norm_num) N) hge⟩

end JointThreeBusWitness

end Papers.arxiv_2006_12338
