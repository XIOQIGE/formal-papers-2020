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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2006_12338.EnergyAllocation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DC-OPF $\ell_1$-Sensitivity Counterexample and Uncongested Repairs

Formalization of the connected three-bus congested DC-OPF counterexample to the literal vector
$\ell_1$-sensitivity claim of Proposition 1 and two sharp sensitivity repairs (coordinatewise
monotone dispatch and uncongested strictly convex dispatch on connected networks) from Section 6
of Vladimir Dvorkin, Ferdinando Fioretto, Pascal Van Hentenryck, Jalal Kazempour, and Pierre
Pinson, *Differentially Private Convex Optimization with Feasibility Guarantees*
(`arXiv:2006.12338v1`), formalized under standard Lean axioms.

## Main declarations

- **Connected three-bus congested counterexample**:
  `quadraticCost_eq_sum`, `convexOn_quadraticCost`, `congestedTriangleNet`,
  `congestedDemandBase`, `congestedDemandPerturbed`, `congestedOptSupplyBase`,
  `congestedOptSupplyPerturbed`, `congestedTriangle_optimal_l1Sensitivity_counterexample`,
  `not_hasL1Sensitivity_congestedTriangle`.
- **Sharp vector $\ell_1$-sensitivity repairs**:
  `l1VecNorm_sub_le_of_monotone_allocation`, `hasL1Sensitivity_of_monotone_allocation`,
  `monotone_optimal_of_uncongested_strictConvex`,
  `l1VecNorm_optimal_sub_le_of_uncongested_strictConvex`,
  `hasL1Sensitivity_of_uncongested_strictConvex`,
  `strictConvexOn_quadraticScalar`, `l1VecNorm_optimal_sub_le_of_uncongested_quadraticCost`.

## Formalization notes

See `Papers/arxiv-2006.12338/README.md` (`## Formalization Notes`) for Proposition 1 (`arxiv.tex`,
lines 638–653): the proof
establishes $|\sum_{i \in N} p^\star_i - \sum_{i \in N} p^{\star\prime}_i| \le \alpha$ from power
balance, which implies $\|p^\star - p^{\star\prime}\|_1 \le \alpha$ when $p^\star - p^{\star\prime}$
has uniform coordinatewise sign (automatically on connected networks with separable strictly convex
generation costs and strict interior line-flow slack), whereas under binding line congestion a
single-bus demand increase of $\alpha = 3/10$ on `congestedTriangleNet` forces redispatch
$\|p^\star - p^{\star\prime}\|_1 = 9/10 > 3/10$.
-/

public section

namespace Papers.arxiv_2006_12338

open Matrix
open scoped BigOperators Matrix

/-! ### 1. Connected three-bus congested DC-OPF counterexample to
literal $\|p^\star - p^{\star\prime}\|_1 \le \alpha$ -/

section CongestedTriangleCounterexample

/-- Separable sum expansion of `quadraticCost c₁ c₂ p`. -/
theorem quadraticCost_eq_sum {n : ℕ} (c₁ c₂ p : Fin n → ℝ) :
    quadraticCost c₁ c₂ p = ∑ i : Fin n, (c₁ i * p i + c₂ i * p i ^ 2) := by
  rw [quadraticCost_def, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- Convexity of `quadraticCost c₁ c₂` whenever all quadratic weights $c_{2,i}$ are
nonnegative. -/
theorem convexOn_quadraticCost {n : ℕ} (c₁ : Fin n → ℝ) {c₂ : Fin n → ℝ}
    (hc₂ : ∀ i : Fin n, 0 ≤ c₂ i) :
    ConvexOn ℝ Set.univ (quadraticCost c₁ c₂) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  simp only [quadraticCost_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiff :
      a * (c₁ i * p i + c₂ i * p i ^ 2) + (1 - a) * (c₁ i * q i + c₂ i * q i ^ 2) -
        (c₁ i * (a * p i + (1 - a) * q i) + c₂ i * (a * p i + (1 - a) * q i) ^ 2) =
      c₂ i * a * (1 - a) * (p i - q i) ^ 2 := by ring
  have h1a : 0 ≤ 1 - a := by linarith
  have hci : 0 ≤ c₂ i := hc₂ i
  have hnonneg : 0 ≤ c₂ i * a * (1 - a) * (p i - q i) ^ 2 := by positivity
  rw [hb_eq]
  linarith

/-- Connected three-bus unit-susceptance triangle DC-OPF network with strictly convex separable
quadratic generation cost $c(p) = p_0 + 3 p_1 + \frac{9}{5} p_2 + \frac{1}{10}(p_0^2 + p_1^2 +
p_2^2)$ and symmetric thermal limit $|f_0(\theta)| \le \frac{1}{3}$ on edge $0 \to 1$. -/
noncomputable def congestedTriangleNet : EnergyNetwork (Fin 3) (Fin 3) where
  sendNode := ![0, 1, 0]
  recvNode := ![1, 2, 2]
  edgeWeight := fun _ ↦ 1
  edgeWeight_nonneg := fun _ ↦ by norm_num
  pMin := ![0, 0, 0]
  pMax := ![10, 10, 10]
  fMin := ![-1 / 3, -10, -10]
  fMax := ![1 / 3, 10, 10]
  supplyCost := quadraticCost ![1, 3, 9 / 5] ![1 / 10, 1 / 10, 1 / 10]
  convex_supplyCost := convexOn_quadraticCost _ fun i ↦ by fin_cases i <;> norm_num

theorem congestedTriangleNet_def :
    congestedTriangleNet =
      { sendNode := ![0, 1, 0]
        recvNode := ![1, 2, 2]
        edgeWeight := fun _ ↦ 1
        edgeWeight_nonneg := fun _ ↦ by norm_num
        pMin := ![0, 0, 0]
        pMax := ![10, 10, 10]
        fMin := ![-1 / 3, -10, -10]
        fMax := ![1 / 3, 10, 10]
        supplyCost := quadraticCost ![1, 3, 9 / 5] ![1 / 10, 1 / 10, 1 / 10]
        convex_supplyCost := convexOn_quadraticCost _ fun i ↦ by fin_cases i <;> norm_num } := by
  rfl

/-- Baseline nodal demand $d = (\frac{1}{2}, \frac{1}{2}, \frac{1}{2}) \in [\frac{1}{2}, 1]^3$. -/
noncomputable def congestedDemandBase : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]

theorem congestedDemandBase_def :
    congestedDemandBase = ![1 / 2, 1 / 2, 1 / 2] := by rfl

/-- Neighboring nodal demand $d' = (\frac{1}{2}, \frac{4}{5}, \frac{1}{2}) \in [\frac{1}{2}, 1]^3$
differing from `congestedDemandBase` by $\alpha = \frac{3}{10}$ at bus $1$. -/
noncomputable def congestedDemandPerturbed : Fin 3 → ℝ := ![1 / 2, 4 / 5, 1 / 2]

theorem congestedDemandPerturbed_def :
    congestedDemandPerturbed = ![1 / 2, 4 / 5, 1 / 2] := by rfl

/-- Unique optimal supply $p^\star = (1, 0, \frac{1}{2})$ at `congestedDemandBase`. -/
noncomputable def congestedOptSupplyBase : Fin 3 → ℝ := ![1, 0, 1 / 2]

theorem congestedOptSupplyBase_def :
    congestedOptSupplyBase = ![1, 0, 1 / 2] := by rfl

/-- Optimal phase-angle vector $\theta^\star = (\frac{1}{6}, -\frac{1}{6}, 0)$ at
`congestedDemandBase`. -/
noncomputable def congestedOptAngleBase : Fin 3 → ℝ := ![1 / 6, -1 / 6, 0]

theorem congestedOptAngleBase_def :
    congestedOptAngleBase = ![1 / 6, -1 / 6, 0] := by rfl

/-- Unique optimal supply $p^{\star\prime} = (\frac{7}{10}, 0, \frac{11}{10})$ at
`congestedDemandPerturbed`. -/
noncomputable def congestedOptSupplyPerturbed : Fin 3 → ℝ := ![7 / 10, 0, 11 / 10]

theorem congestedOptSupplyPerturbed_def :
    congestedOptSupplyPerturbed = ![7 / 10, 0, 11 / 10] := by rfl

/-- Optimal phase-angle vector $\theta^{\star\prime} = (-\frac{2}{15}, -\frac{7}{15}, 0)$ at
`congestedDemandPerturbed`. -/
noncomputable def congestedOptAnglePerturbed : Fin 3 → ℝ := ![-2 / 15, -7 / 15, 0]

theorem congestedOptAnglePerturbed_def :
    congestedOptAnglePerturbed = ![-2 / 15, -7 / 15, 0] := by rfl

private lemma congestedTriangleNet_laplacian_apply (u v : Fin 3) :
    congestedTriangleNet.laplacian u v = if u = v then 2 else -1 := by
  rw [congestedTriangleNet.laplacian_def, ElectricalNetwork.busSusceptanceMatrix_def,
    Matrix.mul_apply]
  fin_cases u <;> fin_cases v <;>
    simp [congestedTriangleNet_def, ElectricalNetwork.directedIncidenceMatrix_apply,
      ElectricalNetwork.lineSusceptanceMatrix_apply, Fin.sum_univ_three] <;>
    norm_num

private lemma congestedTriangleNet_supplyCost_eq (p : Fin 3 → ℝ) :
    congestedTriangleNet.supplyCost p =
      p 0 + 3 * p 1 + 9 / 5 * p 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) / 10 := by
  change quadraticCost ![1, 3, 9 / 5] ![1 / 10, 1 / 10, 1 / 10] p = _
  rw [quadraticCost_eq_sum, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Connectedness of `congestedTriangleNet`: its slack-reduced bus susceptance matrix at bus `0`
is nonsingular. -/
theorem congestedTriangleNet_connected :
    IsUnit (ElectricalNetwork.slackReducedMatrix congestedTriangleNet.laplacian 0).det := by
  set R := ElectricalNetwork.slackReducedMatrix congestedTriangleNet.laplacian 0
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
        congestedTriangleNet_laplacian_apply, of_apply]; norm_num)
  exact isUnit_iff_exists_inv.mpr ⟨M.det, by rw [← det_mul, hRM, det_one]⟩

/-- The demand pair `(congestedDemandBase, congestedDemandPerturbed)` is
$\frac{3}{10}$-indistinguishable. -/
theorem alphaIndistinguishable_congestedDemands :
    AlphaIndistinguishable (3 / 10) congestedDemandBase congestedDemandPerturbed := by
  rw [alphaIndistinguishable_iff]
  refine ⟨1, ?_, fun j hj ↦ ?_⟩
  · simp [congestedDemandBase_def, congestedDemandPerturbed_def]
    norm_num
  · fin_cases j
    · rfl
    · exact absurd rfl hj
    · rfl

/-- Elementary Kirchhoff identity on `congestedTriangleNet`: the difference between net injections
at buses `0` and `1` equals $3 f_0(\theta)$. -/
theorem congestedTriangleNet_kirchhoff_diff (θ : Fin 3 → ℝ) :
    (congestedTriangleNet.laplacian *ᵥ θ) 0 - (congestedTriangleNet.laplacian *ᵥ θ) 1 =
      3 * congestedTriangleNet.edgeFlow θ 0 := by
  simp only [mulVec, dotProduct, Fin.sum_univ_three, congestedTriangleNet_laplacian_apply,
    EnergyNetwork.edgeFlow_apply]
  simp only [congestedTriangleNet_def]
  norm_num
  ring

private lemma congestedTriangleNet_supply_diff_le {d p θ : Fin 3 → ℝ}
    (hfeas : congestedTriangleNet.IsFeasibleAllocation d p θ) :
    p 0 - p 1 ≤ 1 + d 0 - d 1 := by
  rcases congestedTriangleNet.isFeasibleAllocation_iff.mp hfeas with ⟨hbal, _, hf⟩
  have h01 := congestedTriangleNet_kirchhoff_diff θ
  rw [hbal] at h01
  have hf0 : congestedTriangleNet.edgeFlow θ 0 ≤ 1 / 3 := by
    simpa [congestedTriangleNet_def] using (hf 0).2
  simp only [Pi.sub_apply] at h01
  linarith

/-- `(congestedOptSupplyBase, congestedOptAngleBase)` is feasible at `congestedDemandBase`. -/
theorem isFeasibleAllocation_congestedBase :
    congestedTriangleNet.IsFeasibleAllocation
      congestedDemandBase congestedOptSupplyBase congestedOptAngleBase := by
  rw [congestedTriangleNet.isFeasibleAllocation_iff]
  refine ⟨?_, fun i ↦ ?_, fun e ↦ ?_⟩
  · ext i
    simp only [mulVec, dotProduct, Fin.sum_univ_three, congestedTriangleNet_laplacian_apply,
      Pi.sub_apply]
    fin_cases i <;>
      simp [congestedDemandBase_def, congestedOptSupplyBase_def, congestedOptAngleBase_def] <;>
      norm_num
  · fin_cases i <;> simp [congestedTriangleNet_def, congestedOptSupplyBase_def]; norm_num
  · fin_cases e <;>
      simp [EnergyNetwork.edgeFlow_apply, congestedTriangleNet_def, congestedOptAngleBase_def] <;>
      norm_num

private lemma congestedBase_sq_le_cost_sub {p θ : Fin 3 → ℝ}
    (hfeas : congestedTriangleNet.IsFeasibleAllocation congestedDemandBase p θ) :
    ((p 0 - 1) ^ 2 + p 1 ^ 2 + (p 2 - 1 / 2) ^ 2) / 10 ≤
      congestedTriangleNet.supplyCost p -
        congestedTriangleNet.supplyCost congestedOptSupplyBase := by
  have hsum : p 0 + p 1 + p 2 = 3 / 2 := by
    have h := EnergyNetwork.sum_supply_eq_sum_demand hfeas
    simp only [Fin.sum_univ_three, congestedDemandBase_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  have hdiff : p 0 - p 1 ≤ 1 := by
    have h := congestedTriangleNet_supply_diff_le hfeas
    simp only [congestedDemandBase_def, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linarith
  have hp1 : 0 ≤ p 1 := by
    simpa [congestedTriangleNet_def] using
      ((congestedTriangleNet.isFeasibleAllocation_iff.mp hfeas).2.1 1).1
  have hid : congestedTriangleNet.supplyCost p -
      congestedTriangleNet.supplyCost congestedOptSupplyBase =
    19 / 10 * (p 0 + p 1 + p 2 - 3 / 2) + 7 / 10 * (1 - (p 0 - p 1)) + 2 / 5 * p 1 +
      ((p 0 - 1) ^ 2 + p 1 ^ 2 + (p 2 - 1 / 2) ^ 2) / 10 := by
    rw [congestedTriangleNet_supplyCost_eq, congestedTriangleNet_supplyCost_eq]
    simp only [congestedOptSupplyBase_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  linarith

/-- Global optimality of `(congestedOptSupplyBase, congestedOptAngleBase)` at
`congestedDemandBase`. -/
theorem isOptimalAllocation_congestedBase :
    congestedTriangleNet.IsOptimalAllocation
      congestedDemandBase congestedOptSupplyBase congestedOptAngleBase := by
  refine congestedTriangleNet.isOptimalAllocation_iff.mpr ⟨isFeasibleAllocation_congestedBase, ?_⟩
  intro p θ hfeas
  have hsq : 0 ≤ ((p 0 - 1) ^ 2 + p 1 ^ 2 + (p 2 - 1 / 2) ^ 2) / 10 := by positivity
  linarith [congestedBase_sq_le_cost_sub hfeas]

/-- Strict uniqueness of the optimal supply vector `congestedOptSupplyBase` at
`congestedDemandBase`. -/
theorem unique_optimal_congestedBase (p θ : Fin 3 → ℝ)
    (hopt : congestedTriangleNet.IsOptimalAllocation congestedDemandBase p θ) :
    p = congestedOptSupplyBase := by
  rcases congestedTriangleNet.isOptimalAllocation_iff.mp hopt with ⟨hfeas, hle⟩
  have hle_star :=
    hle congestedOptSupplyBase congestedOptAngleBase isFeasibleAllocation_congestedBase
  have hsq_le : (p 0 - 1) ^ 2 + p 1 ^ 2 + (p 2 - 1 / 2) ^ 2 ≤ 0 := by
    linarith [congestedBase_sq_le_cost_sub hfeas]
  have h0 : p 0 = 1 := by nlinarith [sq_nonneg (p 0 - 1), sq_nonneg (p 1), sq_nonneg (p 2 - 1 / 2)]
  have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0 - 1), sq_nonneg (p 1), sq_nonneg (p 2 - 1 / 2)]
  have h2 : p 2 = 1 / 2 := by
    nlinarith [sq_nonneg (p 0 - 1), sq_nonneg (p 1), sq_nonneg (p 2 - 1 / 2)]
  ext i
  fin_cases i <;> simp [congestedOptSupplyBase_def, h0, h1, h2]

/-- `(congestedOptSupplyPerturbed, congestedOptAnglePerturbed)` is feasible at
`congestedDemandPerturbed`. -/
theorem isFeasibleAllocation_congestedPerturbed :
    congestedTriangleNet.IsFeasibleAllocation
      congestedDemandPerturbed congestedOptSupplyPerturbed congestedOptAnglePerturbed := by
  rw [congestedTriangleNet.isFeasibleAllocation_iff]
  refine ⟨?_, fun i ↦ ?_, fun e ↦ ?_⟩
  · ext i
    simp only [mulVec, dotProduct, Fin.sum_univ_three, congestedTriangleNet_laplacian_apply,
      Pi.sub_apply]
    fin_cases i <;>
      simp [congestedDemandPerturbed_def, congestedOptSupplyPerturbed_def,
        congestedOptAnglePerturbed_def] <;>
      norm_num
  · fin_cases i <;>
      simp [congestedTriangleNet_def, congestedOptSupplyPerturbed_def] <;>
      norm_num
  · fin_cases e <;>
      simp [EnergyNetwork.edgeFlow_apply, congestedTriangleNet_def,
        congestedOptAnglePerturbed_def] <;>
      norm_num

private lemma congestedPerturbed_sq_le_cost_sub {p θ : Fin 3 → ℝ}
    (hfeas : congestedTriangleNet.IsFeasibleAllocation congestedDemandPerturbed p θ) :
    ((p 0 - 7 / 10) ^ 2 + p 1 ^ 2 + (p 2 - 11 / 10) ^ 2) / 10 ≤
      congestedTriangleNet.supplyCost p -
        congestedTriangleNet.supplyCost congestedOptSupplyPerturbed := by
  have hsum : p 0 + p 1 + p 2 = 9 / 5 := by
    have h := EnergyNetwork.sum_supply_eq_sum_demand hfeas
    simp only [Fin.sum_univ_three, congestedDemandPerturbed_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  have hdiff : p 0 - p 1 ≤ 7 / 10 := by
    have h := congestedTriangleNet_supply_diff_le hfeas
    simp only [congestedDemandPerturbed_def, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linarith
  have hp1 : 0 ≤ p 1 := by
    simpa [congestedTriangleNet_def] using
      ((congestedTriangleNet.isFeasibleAllocation_iff.mp hfeas).2.1 1).1
  have hid : congestedTriangleNet.supplyCost p -
      congestedTriangleNet.supplyCost congestedOptSupplyPerturbed =
    101 / 50 * (p 0 + p 1 + p 2 - 9 / 5) + 22 / 25 * (7 / 10 - (p 0 - p 1)) + 1 / 10 * p 1 +
      ((p 0 - 7 / 10) ^ 2 + p 1 ^ 2 + (p 2 - 11 / 10) ^ 2) / 10 := by
    rw [congestedTriangleNet_supplyCost_eq, congestedTriangleNet_supplyCost_eq]
    simp only [congestedOptSupplyPerturbed_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  linarith

/-- Global optimality of `(congestedOptSupplyPerturbed, congestedOptAnglePerturbed)` at
`congestedDemandPerturbed`. -/
theorem isOptimalAllocation_congestedPerturbed :
    congestedTriangleNet.IsOptimalAllocation
      congestedDemandPerturbed congestedOptSupplyPerturbed congestedOptAnglePerturbed := by
  refine congestedTriangleNet.isOptimalAllocation_iff.mpr
    ⟨isFeasibleAllocation_congestedPerturbed, ?_⟩
  intro p θ hfeas
  have hsq : 0 ≤ ((p 0 - 7 / 10) ^ 2 + p 1 ^ 2 + (p 2 - 11 / 10) ^ 2) / 10 := by positivity
  linarith [congestedPerturbed_sq_le_cost_sub hfeas]

/-- Strict uniqueness of the optimal supply vector `congestedOptSupplyPerturbed` at
`congestedDemandPerturbed`. -/
theorem unique_optimal_congestedPerturbed (p θ : Fin 3 → ℝ)
    (hopt : congestedTriangleNet.IsOptimalAllocation congestedDemandPerturbed p θ) :
    p = congestedOptSupplyPerturbed := by
  rcases congestedTriangleNet.isOptimalAllocation_iff.mp hopt with ⟨hfeas, hle⟩
  have hle_star := hle congestedOptSupplyPerturbed congestedOptAnglePerturbed
    isFeasibleAllocation_congestedPerturbed
  have hsq_le : (p 0 - 7 / 10) ^ 2 + p 1 ^ 2 + (p 2 - 11 / 10) ^ 2 ≤ 0 := by
    linarith [congestedPerturbed_sq_le_cost_sub hfeas]
  have h0 : p 0 = 7 / 10 := by
    nlinarith [sq_nonneg (p 0 - 7 / 10), sq_nonneg (p 1), sq_nonneg (p 2 - 11 / 10)]
  have h1 : p 1 = 0 := by
    nlinarith [sq_nonneg (p 0 - 7 / 10), sq_nonneg (p 1), sq_nonneg (p 2 - 11 / 10)]
  have h2 : p 2 = 11 / 10 := by
    nlinarith [sq_nonneg (p 0 - 7 / 10), sq_nonneg (p 1), sq_nonneg (p 2 - 11 / 10)]
  ext i
  fin_cases i <;> simp [congestedOptSupplyPerturbed_def, h0, h1, h2]

/-- Aggregate total-supply difference on the congested triangle equals $\frac{3}{10} = \alpha$. -/
theorem abs_sum_congestedOptSupply_sub :
    |(∑ i : Fin 3, congestedOptSupplyBase i) -
      (∑ i : Fin 3, congestedOptSupplyPerturbed i)| = 3 / 10 := by
  simp [Fin.sum_univ_three, congestedOptSupplyBase_def, congestedOptSupplyPerturbed_def]
  norm_num

/-- Vector $\ell_1$ difference between the uniquely optimal supplies on the congested triangle
equals $\frac{9}{10} = 3 \alpha$. -/
theorem l1VecNorm_congestedOptSupply_sub :
    l1VecNorm (congestedOptSupplyBase - congestedOptSupplyPerturbed) = 9 / 10 := by
  simp [Fin.sum_univ_three, congestedOptSupplyBase_def, congestedOptSupplyPerturbed_def]
  norm_num

/-- The uniquely optimal supplies on `congestedTriangleNet` violate
$\|p^\star - p^{\star\prime}\|_1 \le \frac{3}{10}$. -/
theorem not_l1VecNorm_congestedOptSupply_sub_le :
    ¬ l1VecNorm (congestedOptSupplyBase - congestedOptSupplyPerturbed) ≤ 3 / 10 := by
  rw [l1VecNorm_congestedOptSupply_sub]
  norm_num

/-- Complete counterexample package for congested DC-OPF nodal $\ell_1$-sensitivity:
`congestedTriangleNet` is connected, `congestedDemandBase` and `congestedDemandPerturbed` are
$\frac{3}{10}$-indistinguishable, `congestedOptSupplyBase` and `congestedOptSupplyPerturbed` are
the strictly unique optimal supply allocations, their aggregate total-supply difference satisfies
$|\sum_i p_i^\star - \sum_i p_i^{\star\prime}| = \frac{3}{10}$, yet
$\|p^\star - p^{\star\prime}\|_1 = \frac{9}{10} > \frac{3}{10}$. -/
theorem congestedTriangle_optimal_l1Sensitivity_counterexample :
    IsUnit (ElectricalNetwork.slackReducedMatrix congestedTriangleNet.laplacian 0).det ∧
      AlphaIndistinguishable (3 / 10) congestedDemandBase congestedDemandPerturbed ∧
      congestedTriangleNet.IsOptimalAllocation
        congestedDemandBase congestedOptSupplyBase congestedOptAngleBase ∧
      (∀ p θ, congestedTriangleNet.IsOptimalAllocation congestedDemandBase p θ →
        p = congestedOptSupplyBase) ∧
      congestedTriangleNet.IsOptimalAllocation
        congestedDemandPerturbed congestedOptSupplyPerturbed congestedOptAnglePerturbed ∧
      (∀ p θ, congestedTriangleNet.IsOptimalAllocation congestedDemandPerturbed p θ →
        p = congestedOptSupplyPerturbed) ∧
      |(∑ i : Fin 3, congestedOptSupplyBase i) -
        (∑ i : Fin 3, congestedOptSupplyPerturbed i)| = 3 / 10 ∧
      l1VecNorm (congestedOptSupplyBase - congestedOptSupplyPerturbed) = 9 / 10 ∧
      ¬ l1VecNorm (congestedOptSupplyBase - congestedOptSupplyPerturbed) ≤ 3 / 10 :=
  ⟨congestedTriangleNet_connected,
    alphaIndistinguishable_congestedDemands,
    isOptimalAllocation_congestedBase,
    unique_optimal_congestedBase,
    isOptimalAllocation_congestedPerturbed,
    unique_optimal_congestedPerturbed,
    abs_sum_congestedOptSupply_sub,
    l1VecNorm_congestedOptSupply_sub,
    not_l1VecNorm_congestedOptSupply_sub_le⟩

/-- No optimal supply map `pOpt` on any demand domain $D$ containing `congestedDemandBase` and
`congestedDemandPerturbed` can satisfy `HasL1Sensitivity (3 / 10) D pOpt (3 / 10)` on
`congestedTriangleNet`. -/
theorem not_hasL1Sensitivity_congestedTriangle {D : Set (Fin 3 → ℝ)}
    (hd : congestedDemandBase ∈ D) (hd' : congestedDemandPerturbed ∈ D)
    {pOpt : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hopt : ∀ d ∈ D, ∃ θ, congestedTriangleNet.IsOptimalAllocation d (pOpt d) θ) :
    ¬ HasL1Sensitivity (3 / 10) D pOpt (3 / 10) := by
  intro hsens
  obtain ⟨θ, hθ⟩ := hopt congestedDemandBase hd
  obtain ⟨θ', hθ'⟩ := hopt congestedDemandPerturbed hd'
  have hp := unique_optimal_congestedBase (pOpt congestedDemandBase) θ hθ
  have hp' := unique_optimal_congestedPerturbed (pOpt congestedDemandPerturbed) θ' hθ'
  have hle := (hasL1Sensitivity_iff.mp hsens)
    congestedDemandBase hd congestedDemandPerturbed hd' alphaIndistinguishable_congestedDemands
  rw [hp, hp'] at hle
  exact not_l1VecNorm_congestedOptSupply_sub_le hle

end CongestedTriangleCounterexample

/-! ### 2. Sharp vector $\ell_1$-sensitivity repairs: monotone dispatch and uncongested DC-OPF -/

section SensitivityRepairs

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Coordinatewise monotone dispatch repair: if two feasible allocations $(p, \theta)$ and
$(p', \theta')$ on $\alpha$-indistinguishable demands satisfy either $p \le p'$ coordinatewise or
$p' \le p$ coordinatewise, then $\|p - p'\|_1 \le \alpha$. -/
theorem l1VecNorm_sub_le_of_monotone_allocation (N : EnergyNetwork V E) {α : ℝ}
    {d p θ d' p' θ' : V → ℝ}
    (hfeas : N.IsFeasibleAllocation d p θ) (hfeas' : N.IsFeasibleAllocation d' p' θ')
    (hα : AlphaIndistinguishable α d d')
    (hmono : (∀ i : V, p i ≤ p' i) ∨ (∀ i : V, p' i ≤ p i)) :
    l1VecNorm (p - p') ≤ α := by
  have habs := EnergyNetwork.abs_sum_supply_sub_le_of_alphaIndistinguishable hfeas hfeas' hα
  rcases hmono with hle | hge
  · have hsum : l1VecNorm (p - p') = (∑ i : V, p' i) - (∑ i : V, p i) := by
      rw [l1VecNorm_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.sub_apply, abs_of_nonpos (sub_nonpos.mpr (hle i)), neg_sub]
    rw [hsum]
    calc (∑ i : V, p' i) - (∑ i : V, p i)
        ≤ |(∑ i : V, p i) - (∑ i : V, p' i)| := by
          rw [abs_sub_comm]
          exact le_abs_self _
      _ ≤ α := habs
  · have hsum : l1VecNorm (p - p') = (∑ i : V, p i) - (∑ i : V, p' i) := by
      rw [l1VecNorm_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.sub_apply, abs_of_nonneg (sub_nonneg.mpr (hge i))]
    rw [hsum]
    exact le_trans (le_abs_self _) habs

/-- Domain-level `HasL1Sensitivity α D pOpt α` corollary for any feasible dispatch map `pOpt`
that is coordinatewise comparable on $\alpha$-indistinguishable demand pairs. -/
theorem hasL1Sensitivity_of_monotone_allocation (N : EnergyNetwork V E) {α : ℝ}
    {D : Set (V → ℝ)} {pOpt : (V → ℝ) → (V → ℝ)}
    (hfeas : ∀ d ∈ D, ∃ θ, N.IsFeasibleAllocation d (pOpt d) θ)
    (hmono : ∀ d ∈ D, ∀ d' ∈ D, AlphaIndistinguishable α d d' →
      (∀ i : V, pOpt d i ≤ pOpt d' i) ∨ (∀ i : V, pOpt d' i ≤ pOpt d i)) :
    HasL1Sensitivity α D pOpt α := by
  rw [hasL1Sensitivity_iff]
  intro d hd d' hd' hα
  obtain ⟨θ, hθ⟩ := hfeas d hd
  obtain ⟨θ', hθ'⟩ := hfeas d' hd'
  exact l1VecNorm_sub_le_of_monotone_allocation N hθ hθ' hα (hmono d hd d' hd' hα)

private lemma strictConvexOn_pair_sum_lt {ψ : ℝ → ℝ} (hψ : StrictConvexOn ℝ Set.univ ψ)
    {x y δ : ℝ} (hxy : x < y) (hδ_pos : 0 < δ) (hδ_lt : δ < y - x) :
    ψ (x + δ) + ψ (y - δ) < ψ x + ψ y := by
  have hsub_pos : 0 < y - x := sub_pos.mpr hxy
  let t : ℝ := δ / (y - x)
  have ht_pos : 0 < t := div_pos hδ_pos hsub_pos
  have ht_lt : t < 1 := (div_lt_one hsub_pos).mpr hδ_lt
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
  have hsum1 : (1 - t) + t = 1 := sub_add_cancel 1 t
  have hne : x ≠ y := ne_of_lt hxy
  have hx_comb : (1 - t) • x + t • y = x + δ := by
    simp only [smul_eq_mul, t]
    field_simp [ne_of_gt hsub_pos]
    ring
  have hy_comb : t • x + (1 - t) • y = y - δ := by
    simp only [smul_eq_mul, t]
    field_simp [ne_of_gt hsub_pos]
    ring
  have h₁ := hψ.2 trivial trivial hne h1t_pos ht_pos hsum1
  have h₂ := hψ.2 trivial trivial hne ht_pos h1t_pos (by linarith)
  rw [hx_comb] at h₁
  rw [hy_comb] at h₂
  simp only [smul_eq_mul] at h₁ h₂
  linarith

/-- On any connected network whose generation cost is a sum of strictly convex scalar bus costs
$\sum_{i \in V} \psi_i(p_i)$, any two optimal allocations $(p^\star, \theta^\star)$ and
$(p^{\star\prime}, \theta^{\star\prime})$ with strict interior line-flow slack automatically
satisfy coordinatewise comparability $(\forall i, p^\star_i \le p^{\star\prime}_i) \vee
(\forall i, p^{\star\prime}_i \le p^\star_i)$. -/
theorem monotone_optimal_of_uncongested_strictConvex (N : EnergyNetwork V E)
    (hconn : ∃ s : V, IsUnit (ElectricalNetwork.slackReducedMatrix N.laplacian s).det)
    {ψ : V → ℝ → ℝ}
    (hcost : ∀ p : V → ℝ, N.supplyCost p = ∑ i : V, ψ i (p i))
    (hstrict : ∀ i : V, StrictConvexOn ℝ Set.univ (ψ i))
    {d pStar θStar d' pStar' θStar' : V → ℝ}
    (hopt : N.IsOptimalAllocation d pStar θStar)
    (hopt' : N.IsOptimalAllocation d' pStar' θStar')
    (hslack : ∀ e : E, N.fMin e < N.edgeFlow θStar e ∧ N.edgeFlow θStar e < N.fMax e)
    (hslack' : ∀ e : E, N.fMin e < N.edgeFlow θStar' e ∧ N.edgeFlow θStar' e < N.fMax e) :
    (∀ i : V, pStar i ≤ pStar' i) ∨ (∀ i : V, pStar' i ≤ pStar i) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  have huv : u ≠ v := fun heq ↦ by subst heq; linarith
  obtain ⟨s, hdet⟩ := hconn
  rw [N.laplacian_def] at hdet
  let w : V → ℝ := fun i ↦ (if i = v then (1 : ℝ) else 0) - (if i = u then 1 else 0)
  have hw_sum : ∑ i : V, w i = 0 := by simp [w, Finset.sum_sub_distrib]
  let η : V → ℝ :=
    ElectricalNetwork.slackLiftMatrix s
      (ElectricalNetwork.slackReducedMatrix
        (ElectricalNetwork.busSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight) s)⁻¹ *ᵥ w
  have hBη : N.laplacian *ᵥ η = w := by
    rw [N.laplacian_def]
    exact ElectricalNetwork.busSusceptanceMatrix_mulVec_slackLift_eq hdet hw_sum
  let Δ : ℝ := min (pStar u - pStar' u) (pStar' v - pStar v)
  have hΔ_pos : 0 < Δ := lt_min (sub_pos.mpr hu) (sub_pos.mpr hv)
  let M : ℝ := 1 + ∑ e : E, |N.edgeFlow η e|
  have hM_pos : 0 < M := by
    linarith [Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) ↦ abs_nonneg (N.edgeFlow η e)]
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ δ < Δ ∧
      (∀ e : E, N.fMin e ≤ N.edgeFlow (θStar + δ • η) e ∧
        N.edgeFlow (θStar + δ • η) e ≤ N.fMax e) ∧
      (∀ e : E, N.fMin e ≤ N.edgeFlow (θStar' - δ • η) e ∧
        N.edgeFlow (θStar' - δ • η) e ≤ N.fMax e) := by
    by_cases hE : (Finset.univ : Finset E).Nonempty
    · let slackE : E → ℝ := fun e ↦
        min (min (N.edgeFlow θStar e - N.fMin e) (N.fMax e - N.edgeFlow θStar e))
            (min (N.edgeFlow θStar' e - N.fMin e) (N.fMax e - N.edgeFlow θStar' e))
      have hslackE_pos : ∀ e : E, 0 < slackE e := fun e ↦
        lt_min (lt_min (sub_pos.mpr (hslack e).1) (sub_pos.mpr (hslack e).2))
          (lt_min (sub_pos.mpr (hslack' e).1) (sub_pos.mpr (hslack' e).2))
      let S : ℝ := Finset.univ.inf' hE slackE
      have hS_pos : 0 < S := (Finset.lt_inf'_iff hE).mpr fun e _ ↦ hslackE_pos e
      let δ : ℝ := min (Δ / 2) (S / M)
      have hδ_pos : 0 < δ := lt_min (half_pos hΔ_pos) (div_pos hS_pos hM_pos)
      have hδ_lt : δ < Δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hΔ_pos)
      have hflow_bound : ∀ e : E, |δ * N.edgeFlow η e| ≤ slackE e := fun e ↦ by
        have he_le_sum : |N.edgeFlow η e| ≤ ∑ e' : E, |N.edgeFlow η e'| :=
          Finset.single_le_sum (f := fun e' : E ↦ |N.edgeFlow η e'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ e)
        rw [abs_mul, abs_of_pos hδ_pos]
        calc δ * |N.edgeFlow η e|
            ≤ (S / M) * M := mul_le_mul (min_le_right _ _) (by linarith) (abs_nonneg _)
                (le_of_lt (div_pos hS_pos hM_pos))
          _ = S := div_mul_cancel₀ S (ne_of_gt hM_pos)
          _ ≤ slackE e := Finset.inf'_le slackE (Finset.mem_univ e)
      refine ⟨δ, hδ_pos, hδ_lt, fun e ↦ ?_, fun e ↦ ?_⟩
      · rw [N.edgeFlow_add, N.edgeFlow_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hb := abs_le.mp (hflow_bound e)
        have h₁ : slackE e ≤ N.edgeFlow θStar e - N.fMin e :=
          le_trans (min_le_left _ _) (min_le_left _ _)
        have h₂ : slackE e ≤ N.fMax e - N.edgeFlow θStar e :=
          le_trans (min_le_left _ _) (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
      · rw [N.edgeFlow_sub, N.edgeFlow_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hb := abs_le.mp (hflow_bound e)
        have h₁ : slackE e ≤ N.edgeFlow θStar' e - N.fMin e :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have h₂ : slackE e ≤ N.fMax e - N.edgeFlow θStar' e :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
    · refine ⟨Δ / 2, half_pos hΔ_pos, half_lt_self hΔ_pos,
        fun e ↦ False.elim (hE ⟨e, Finset.mem_univ e⟩),
        fun e ↦ False.elim (hE ⟨e, Finset.mem_univ e⟩)⟩
  rcases hδ_exists with ⟨δ, hδ_pos, hδ_lt, hflow₁, hflow₂⟩
  rcases N.isOptimalAllocation_iff.mp hopt with ⟨hfeas, hmin⟩
  rcases N.isOptimalAllocation_iff.mp hopt' with ⟨hfeas', hmin'⟩
  rcases N.isFeasibleAllocation_iff.mp hfeas with ⟨hbal, hp_box, _⟩
  rcases N.isFeasibleAllocation_iff.mp hfeas' with ⟨hbal', hp_box', _⟩
  let p₁ : V → ℝ := pStar + δ • w
  let p₂ : V → ℝ := pStar' - δ • w
  have hδ_u : δ < pStar u - pStar' u := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_v : δ < pStar' v - pStar v := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  have hfeas₁ : N.IsFeasibleAllocation d p₁ (θStar + δ • η) := by
    rw [N.isFeasibleAllocation_iff]
    refine ⟨?_, fun i ↦ ?_, hflow₁⟩
    · rw [mulVec_add, mulVec_smul, hbal, hBη]
      ext i; simp only [p₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
    · simp only [p₁, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne i u with rfl | hiu
      · simp only [huv, ↓reduceIte, zero_sub, mul_neg, mul_one]
        exact ⟨le_trans (hp_box' i).1 (by linarith), le_trans (by linarith) (hp_box i).2⟩
      · rcases eq_or_ne i v with rfl | hiv
        · simp only [huv.symm, ↓reduceIte, sub_zero, mul_one]
          exact ⟨le_trans (hp_box i).1 (by linarith), le_trans (by linarith) (hp_box' i).2⟩
        · simp only [hiv, hiu, ↓reduceIte, sub_zero, mul_zero, add_zero]; exact hp_box i
  have hfeas₂ : N.IsFeasibleAllocation d' p₂ (θStar' - δ • η) := by
    rw [N.isFeasibleAllocation_iff]
    refine ⟨?_, fun i ↦ ?_, hflow₂⟩
    · rw [mulVec_sub, mulVec_smul, hbal', hBη]
      ext i; simp only [p₂, Pi.sub_apply, Pi.smul_apply]; ring
    · simp only [p₂, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne i u with rfl | hiu
      · simp only [huv, ↓reduceIte, zero_sub, mul_neg, mul_one, sub_neg_eq_add]
        exact ⟨le_trans (hp_box' i).1 (by linarith), le_trans (by linarith) (hp_box i).2⟩
      · rcases eq_or_ne i v with rfl | hiv
        · simp only [huv.symm, ↓reduceIte, sub_zero, mul_one]
          exact ⟨le_trans (hp_box i).1 (by linarith), le_trans (by linarith) (hp_box' i).2⟩
        · simp only [hiv, hiu, ↓reduceIte, sub_zero, mul_zero]; exact hp_box' i
  have hopt_sum : N.supplyCost pStar + N.supplyCost pStar' ≤
      N.supplyCost p₁ + N.supplyCost p₂ :=
    add_le_add (hmin p₁ (θStar + δ • η) hfeas₁) (hmin' p₂ (θStar' - δ • η) hfeas₂)
  have hu_lt : ψ u (p₁ u) + ψ u (p₂ u) < ψ u (pStar u) + ψ u (pStar' u) := by
    have hp₁u : p₁ u = pStar u - δ := by simp [p₁, w, huv]; ring
    have hp₂u : p₂ u = pStar' u + δ := by simp [p₂, w, huv]
    rw [hp₁u, hp₂u]
    linarith [strictConvexOn_pair_sum_lt (hstrict u) hu hδ_pos hδ_u]
  have hv_lt : ψ v (p₁ v) + ψ v (p₂ v) < ψ v (pStar v) + ψ v (pStar' v) := by
    have hp₁v : p₁ v = pStar v + δ := by simp [p₁, w, huv.symm]
    have hp₂v : p₂ v = pStar' v - δ := by simp [p₂, w, huv.symm]
    rw [hp₁v, hp₂v]
    exact strictConvexOn_pair_sum_lt (hstrict v) hv hδ_pos hδ_v
  have hsum_lt : N.supplyCost p₁ + N.supplyCost p₂ <
      N.supplyCost pStar + N.supplyCost pStar' := by
    rw [hcost p₁, hcost p₂, hcost pStar, hcost pStar', ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨u, Finset.mem_univ u, hu_lt⟩
    rcases eq_or_ne i u with rfl | hiu
    · exact le_of_lt hu_lt
    · rcases eq_or_ne i v with rfl | hiv
      · exact le_of_lt hv_lt
      · simp [p₁, p₂, w, hiu, hiv]
  linarith

/-- Sharp uncongested DC-OPF sensitivity repair: on any connected network with separable strictly
convex bus generation costs $\sum_{i \in V} \psi_i(p_i)$, if optimal allocations $(p^\star,
\theta^\star)$ and $(p^{\star\prime}, \theta^{\star\prime})$ on $\alpha$-indistinguishable demands
have strict interior line-flow slack, then $\|p^\star - p^{\star\prime}\|_1 \le \alpha$. -/
theorem l1VecNorm_optimal_sub_le_of_uncongested_strictConvex (N : EnergyNetwork V E)
    (hconn : ∃ s : V, IsUnit (ElectricalNetwork.slackReducedMatrix N.laplacian s).det)
    {ψ : V → ℝ → ℝ}
    (hcost : ∀ p : V → ℝ, N.supplyCost p = ∑ i : V, ψ i (p i))
    (hstrict : ∀ i : V, StrictConvexOn ℝ Set.univ (ψ i))
    {α : ℝ} {d pStar θStar d' pStar' θStar' : V → ℝ}
    (hopt : N.IsOptimalAllocation d pStar θStar)
    (hopt' : N.IsOptimalAllocation d' pStar' θStar')
    (hα : AlphaIndistinguishable α d d')
    (hslack : ∀ e : E, N.fMin e < N.edgeFlow θStar e ∧ N.edgeFlow θStar e < N.fMax e)
    (hslack' : ∀ e : E, N.fMin e < N.edgeFlow θStar' e ∧ N.edgeFlow θStar' e < N.fMax e) :
    l1VecNorm (pStar - pStar') ≤ α :=
  l1VecNorm_sub_le_of_monotone_allocation N
    (N.isOptimalAllocation_iff.mp hopt).1
    (N.isOptimalAllocation_iff.mp hopt').1
    hα
    (monotone_optimal_of_uncongested_strictConvex N hconn hcost hstrict hopt hopt' hslack hslack')

/-- Domain-level `HasL1Sensitivity α D pOpt α` guarantee on an uncongested demand domain $D$ for
any connected network with separable strictly convex generation costs. -/
theorem hasL1Sensitivity_of_uncongested_strictConvex (N : EnergyNetwork V E)
    (hconn : ∃ s : V, IsUnit (ElectricalNetwork.slackReducedMatrix N.laplacian s).det)
    {ψ : V → ℝ → ℝ}
    (hcost : ∀ p : V → ℝ, N.supplyCost p = ∑ i : V, ψ i (p i))
    (hstrict : ∀ i : V, StrictConvexOn ℝ Set.univ (ψ i))
    {α : ℝ} {D : Set (V → ℝ)} {pOpt : (V → ℝ) → (V → ℝ)}
    (hopt_uncongested : ∀ d ∈ D, ∃ θStar, N.IsOptimalAllocation d (pOpt d) θStar ∧
      ∀ e : E, N.fMin e < N.edgeFlow θStar e ∧ N.edgeFlow θStar e < N.fMax e) :
    HasL1Sensitivity α D pOpt α := by
  rw [hasL1Sensitivity_iff]
  intro d hd d' hd' hα
  obtain ⟨θStar, hopt, hslack⟩ := hopt_uncongested d hd
  obtain ⟨θStar', hopt', hslack'⟩ := hopt_uncongested d' hd'
  exact l1VecNorm_optimal_sub_le_of_uncongested_strictConvex N hconn hcost hstrict
    hopt hopt' hα hslack hslack'

/-- Any scalar quadratic generation cost $x \mapsto c_1 x + c_2 x^2$ with strictly positive
quadratic coefficient $c_2 > 0$ is strictly convex on $\mathbb{R}$. -/
theorem strictConvexOn_quadraticScalar {c₁ c₂ : ℝ} (hc₂ : 0 < c₂) :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ c₁ * x + c₂ * x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  simp only [smul_eq_mul, hb_eq]
  have hdiff :
      a * (c₁ * x + c₂ * x ^ 2) + (1 - a) * (c₁ * y + c₂ * y ^ 2) -
        (c₁ * (a * x + (1 - a) * y) + c₂ * (a * x + (1 - a) * y) ^ 2) =
      c₂ * a * (1 - a) * (x - y) ^ 2 := by ring
  have h1a : 0 < 1 - a := by linarith
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hpos : 0 < c₂ * a * (1 - a) * (x - y) ^ 2 := by positivity
  linarith

/-- Specialization of the uncongested DC-OPF $\ell_1$-sensitivity theorem to separable quadratic
cost `quadraticCost c₁ c₂` with strictly positive diagonal coefficients $c_{2,i} > 0$. -/
theorem l1VecNorm_optimal_sub_le_of_uncongested_quadraticCost {v e : ℕ}
    (N : EnergyNetwork (Fin v) (Fin e))
    (hconn : ∃ s : Fin v, IsUnit (ElectricalNetwork.slackReducedMatrix N.laplacian s).det)
    {c₁ c₂ : Fin v → ℝ} (hc₂ : ∀ i : Fin v, 0 < c₂ i)
    (hcost : ∀ p : Fin v → ℝ, N.supplyCost p = quadraticCost c₁ c₂ p)
    {α : ℝ} {d pStar θStar d' pStar' θStar' : Fin v → ℝ}
    (hopt : N.IsOptimalAllocation d pStar θStar)
    (hopt' : N.IsOptimalAllocation d' pStar' θStar')
    (hα : AlphaIndistinguishable α d d')
    (hslack : ∀ l : Fin e, N.fMin l < N.edgeFlow θStar l ∧ N.edgeFlow θStar l < N.fMax l)
    (hslack' : ∀ l : Fin e, N.fMin l < N.edgeFlow θStar' l ∧ N.edgeFlow θStar' l < N.fMax l) :
    l1VecNorm (pStar - pStar') ≤ α :=
  l1VecNorm_optimal_sub_le_of_uncongested_strictConvex N hconn
    (fun p ↦ (hcost p).trans (quadraticCost_eq_sum c₁ c₂ p))
    (fun i ↦ strictConvexOn_quadraticScalar (hc₂ i)) hopt hopt' hα hslack hslack'

end SensitivityRepairs

end Papers.arxiv_2006_12338
