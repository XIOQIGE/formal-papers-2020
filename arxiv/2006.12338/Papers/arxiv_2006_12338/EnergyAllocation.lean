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

public import Papers.arxiv_2006_12338.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy Resource Allocation Model, `BaseProblem` Embedding, and Aggregate Balance

Formalization of the deterministic DC optimal power flow / energy resource allocation model
`(10a)`–`(10d)`, its standard-form `BaseProblem` embedding, and unconditional aggregate supply
conservation from Section 6 of Vladimir Dvorkin, Ferdinando Fioretto, Pascal Van Hentenryck,
Jalal Kazempour, and Pierre Pinson, *Differentially Private Convex Optimization with Feasibility
Guarantees* (`arXiv:2006.12338v1`), formalized under standard Lean axioms.

## Main declarations

- **Structural & conservation properties**:
  `EnergyNetwork.sum_laplacian_mulVec`, `EnergyNetwork.sum_supply_eq_sum_demand`,
  `EnergyNetwork.isFeasibleAllocation_add_const_iff`,
  `EnergyNetwork.isOptimalAllocation_add_const_iff`,
  `EnergyNetwork.convex_feasibleAllocationSet`.
- **Standard-form embedding into `BaseProblem`**:
  `extractSupply`, `extractThetaPos`, `extractThetaNeg`, `extractTheta`, `embedAllocation`,
  `EnergyNetwork.baseIneqMat`, `EnergyNetwork.baseIneqRhs`, `EnergyNetwork.baseEqMat`,
  `EnergyNetwork.toBaseProblem`, `EnergyNetwork.toBaseProblem_isFeasible_iff`,
  `EnergyNetwork.isFeasibleAllocation_iff_toBaseProblem_isFeasible`,
  `EnergyNetwork.isOptimalAllocation_iff_toBaseProblem_isOptimal`,
  `EnergyNetwork.toBaseProblem_isOptimal_iff`.
- **Aggregate total-supply sensitivity**:
  `EnergyNetwork.abs_sum_supply_sub_eq_abs_sum_demand_sub`,
  `EnergyNetwork.abs_sum_supply_sub_le_of_alphaIndistinguishable`.

## Source correspondence

- `arxiv.tex`, Section 6 (`\label{sec:experiments}`, lines 623–653),
  Equations `(10a)`–`(10d)` (`\label{problem_det}`) and Proposition 1 aggregate balance.
-/

public section

namespace Papers.arxiv_2006_12338

open Matrix
open scoped BigOperators Matrix

/-! ### 1. Structural, gauge-invariance, and conservation properties of `EnergyNetwork` -/

namespace EnergyNetwork

section StructuralProperties

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (N : EnergyNetwork V E)

/-- The nodal injections $B \theta$ induced by any phase-angle vector $\theta$ sum to zero across
all buses. -/
theorem sum_laplacian_mulVec (θ : V → ℝ) :
    ∑ i : V, (N.laplacian *ᵥ θ) i = 0 := by
  rw [N.laplacian_def]
  exact ElectricalNetwork.sum_busSusceptanceMatrix_mulVec N.sendNode N.recvNode N.edgeWeight θ

/-- Shifting all nodal potentials by a uniform constant $c$ leaves $B \theta$ unchanged. -/
theorem laplacian_mulVec_add_const (θ : V → ℝ) (c : ℝ) :
    N.laplacian *ᵥ (fun i ↦ θ i + c) = N.laplacian *ᵥ θ := by
  rw [N.laplacian_def]
  exact ElectricalNetwork.busSusceptanceMatrix_mulVec_add_const
    N.sendNode N.recvNode N.edgeWeight θ c

/-- Shifting all nodal potentials by a uniform constant $c$ leaves all edge flows unchanged. -/
theorem edgeFlow_add_const (θ : V → ℝ) (c : ℝ) :
    N.edgeFlow (fun i ↦ θ i + c) = N.edgeFlow θ := by
  rw [N.edgeFlow_def, N.edgeFlow_def]
  exact ElectricalNetwork.lineSusceptanceMatrix_mulVec_add_const
    N.sendNode N.recvNode N.edgeWeight θ c

/-- Linearity of `edgeFlow` with respect to addition of phase-angle vectors. -/
theorem edgeFlow_add (θ₁ θ₂ : V → ℝ) :
    N.edgeFlow (θ₁ + θ₂) = N.edgeFlow θ₁ + N.edgeFlow θ₂ := by
  simp only [N.edgeFlow_def, mulVec_add]

/-- Linearity of `edgeFlow` with respect to subtraction of phase-angle vectors. -/
theorem edgeFlow_sub (θ₁ θ₂ : V → ℝ) :
    N.edgeFlow (θ₁ - θ₂) = N.edgeFlow θ₁ - N.edgeFlow θ₂ := by
  simp only [N.edgeFlow_def, mulVec_sub]

/-- Homogeneity of `edgeFlow` under scalar multiplication of phase-angle vectors. -/
theorem edgeFlow_smul (c : ℝ) (θ : V → ℝ) :
    N.edgeFlow (c • θ) = c • N.edgeFlow θ := by
  simp only [N.edgeFlow_def, mulVec_smul]

/-- Aggregate conservation of power: for any feasible allocation $(p, \theta)$ serving nodal
demand $d$, total supply equals total demand. -/
theorem sum_supply_eq_sum_demand {N : EnergyNetwork V E} {d p θ : V → ℝ}
    (hfeas : N.IsFeasibleAllocation d p θ) :
    ∑ i : V, p i = ∑ i : V, d i := by
  have hbal := (N.isFeasibleAllocation_iff.mp hfeas).1
  have hsum : ∑ i : V, (p - d) i = 0 := by
    rw [← hbal]
    exact N.sum_laplacian_mulVec θ
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, sub_eq_zero] at hsum
  exact hsum

/-- Equivalent difference form $\sum_i p_i - \sum_i d_i = 0$ of aggregate power balance. -/
theorem sum_supply_sub_sum_demand_eq_zero {N : EnergyNetwork V E} {d p θ : V → ℝ}
    (hfeas : N.IsFeasibleAllocation d p θ) :
    (∑ i : V, p i) - (∑ i : V, d i) = 0 :=
  sub_eq_zero.mpr (sum_supply_eq_sum_demand hfeas)

/-- Potential gauge invariance of feasibility: shifting $\theta$ by a constant $c$ preserves
`IsFeasibleAllocation`. -/
theorem isFeasibleAllocation_add_const_iff (d p θ : V → ℝ) (c : ℝ) :
    N.IsFeasibleAllocation d p (fun i ↦ θ i + c) ↔ N.IsFeasibleAllocation d p θ := by
  simp only [isFeasibleAllocation_iff, N.laplacian_mulVec_add_const, N.edgeFlow_add_const]

/-- Potential gauge invariance of optimality: shifting $\theta^\star$ by a constant $c$ preserves
`IsOptimalAllocation`. -/
theorem isOptimalAllocation_add_const_iff (d pStar θStar : V → ℝ) (c : ℝ) :
    N.IsOptimalAllocation d pStar (fun i ↦ θStar i + c) ↔
      N.IsOptimalAllocation d pStar θStar := by
  simp only [isOptimalAllocation_iff, isFeasibleAllocation_add_const_iff]

/-- Joint convexity of the feasible supply-and-angle region
$\{(p, \theta) \mid \text{feasible for } d\}$ for every demand vector $d$. -/
theorem convex_feasibleAllocationSet (d : V → ℝ) :
    Convex ℝ {pθ : (V → ℝ) × (V → ℝ) | N.IsFeasibleAllocation d pθ.1 pθ.2} := by
  intro ⟨p₁, θ₁⟩ h₁ ⟨p₂, θ₂⟩ h₂ a b ha hb hab
  change N.IsFeasibleAllocation d p₁ θ₁ at h₁
  change N.IsFeasibleAllocation d p₂ θ₂ at h₂
  change N.IsFeasibleAllocation d (a • p₁ + b • p₂) (a • θ₁ + b • θ₂)
  rcases N.isFeasibleAllocation_iff.mp h₁ with ⟨hbal₁, hp₁, hf₁⟩
  rcases N.isFeasibleAllocation_iff.mp h₂ with ⟨hbal₂, hp₂, hf₂⟩
  rw [N.isFeasibleAllocation_iff]
  refine ⟨?_, fun i ↦ ?_, fun e ↦ ?_⟩
  · rw [mulVec_add, mulVec_smul, mulVec_smul, hbal₁, hbal₂]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc a * (p₁ i - d i) + b * (p₂ i - d i)
        = a * p₁ i + b * p₂ i - (a + b) * d i := by ring
      _ = a * p₁ i + b * p₂ i - d i := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · calc N.pMin i = (a + b) * N.pMin i := by rw [hab, one_mul]
        _ = a * N.pMin i + b * N.pMin i := by ring
        _ ≤ a * p₁ i + b * p₂ i :=
          add_le_add (mul_le_mul_of_nonneg_left (hp₁ i).1 ha)
            (mul_le_mul_of_nonneg_left (hp₂ i).1 hb)
    · calc a * p₁ i + b * p₂ i
          ≤ a * N.pMax i + b * N.pMax i :=
            add_le_add (mul_le_mul_of_nonneg_left (hp₁ i).2 ha)
              (mul_le_mul_of_nonneg_left (hp₂ i).2 hb)
        _ = (a + b) * N.pMax i := by ring
        _ = N.pMax i := by rw [hab, one_mul]
  · rw [N.edgeFlow_add, N.edgeFlow_smul, N.edgeFlow_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · calc N.fMin e = (a + b) * N.fMin e := by rw [hab, one_mul]
        _ = a * N.fMin e + b * N.fMin e := by ring
        _ ≤ a * N.edgeFlow θ₁ e + b * N.edgeFlow θ₂ e :=
          add_le_add (mul_le_mul_of_nonneg_left (hf₁ e).1 ha)
            (mul_le_mul_of_nonneg_left (hf₂ e).1 hb)
    · calc a * N.edgeFlow θ₁ e + b * N.edgeFlow θ₂ e
          ≤ a * N.fMax e + b * N.fMax e :=
            add_le_add (mul_le_mul_of_nonneg_left (hf₁ e).2 ha)
              (mul_le_mul_of_nonneg_left (hf₂ e).2 hb)
        _ = (a + b) * N.fMax e := by ring
        _ = N.fMax e := by rw [hab, one_mul]

end StructuralProperties

end EnergyNetwork

/-! ### 2. Standard-form embedding of `EnergyNetwork` into `BaseProblem` -/

section StandardFormEmbedding

/-- Extracts the nodal supply block $p \in \mathbb{R}^v$ from the split nonnegative variable
vector $z = (p, \theta^+, \theta^-) \in \mathbb{R}^{3v}$. -/
def extractSupply {v : ℕ} (z : Fin (3 * v) → ℝ) : Fin v → ℝ :=
  fun i ↦ z ⟨i.1, by omega⟩

theorem extractSupply_def {v : ℕ} (z : Fin (3 * v) → ℝ) :
    extractSupply z = fun i ↦ z ⟨i.1, by omega⟩ := by rfl

@[simp]
theorem extractSupply_apply {v : ℕ} (z : Fin (3 * v) → ℝ) (i : Fin v) :
    extractSupply z i = z ⟨i.1, by omega⟩ := by rfl

@[simp]
theorem extractSupply_add {v : ℕ} (z₁ z₂ : Fin (3 * v) → ℝ) :
    extractSupply (z₁ + z₂) = extractSupply z₁ + extractSupply z₂ := by
  ext i
  simp

@[simp]
theorem extractSupply_smul {v : ℕ} (a : ℝ) (z : Fin (3 * v) → ℝ) :
    extractSupply (a • z) = a • extractSupply z := by
  ext i
  simp

/-- Extracts the positive phase-angle block $\theta^+ \in \mathbb{R}^v$ from
$z = (p, \theta^+, \theta^-) \in \mathbb{R}^{3v}$. -/
def extractThetaPos {v : ℕ} (z : Fin (3 * v) → ℝ) : Fin v → ℝ :=
  fun i ↦ z ⟨v + i.1, by omega⟩

theorem extractThetaPos_def {v : ℕ} (z : Fin (3 * v) → ℝ) :
    extractThetaPos z = fun i ↦ z ⟨v + i.1, by omega⟩ := by rfl

@[simp]
theorem extractThetaPos_apply {v : ℕ} (z : Fin (3 * v) → ℝ) (i : Fin v) :
    extractThetaPos z i = z ⟨v + i.1, by omega⟩ := by rfl

/-- Extracts the negative phase-angle block $\theta^- \in \mathbb{R}^v$ from
$z = (p, \theta^+, \theta^-) \in \mathbb{R}^{3v}$. -/
def extractThetaNeg {v : ℕ} (z : Fin (3 * v) → ℝ) : Fin v → ℝ :=
  fun i ↦ z ⟨2 * v + i.1, by omega⟩

theorem extractThetaNeg_def {v : ℕ} (z : Fin (3 * v) → ℝ) :
    extractThetaNeg z = fun i ↦ z ⟨2 * v + i.1, by omega⟩ := by rfl

@[simp]
theorem extractThetaNeg_apply {v : ℕ} (z : Fin (3 * v) → ℝ) (i : Fin v) :
    extractThetaNeg z i = z ⟨2 * v + i.1, by omega⟩ := by rfl

/-- Reconstructs the unconstrained nodal phase-angle vector $\theta = \theta^+ - \theta^-$ from
$z = (p, \theta^+, \theta^-) \in \mathbb{R}^{3v}$. -/
def extractTheta {v : ℕ} (z : Fin (3 * v) → ℝ) : Fin v → ℝ :=
  extractThetaPos z - extractThetaNeg z

theorem extractTheta_def {v : ℕ} (z : Fin (3 * v) → ℝ) :
    extractTheta z = extractThetaPos z - extractThetaNeg z := by rfl

@[simp]
theorem extractTheta_apply {v : ℕ} (z : Fin (3 * v) → ℝ) (i : Fin v) :
    extractTheta z i = extractThetaPos z i - extractThetaNeg z i := by rfl

/-- Packs $(p, \theta)$ into $\mathbb{R}^{3v}$ via the nonnegative split
$\theta_i = \max(\theta_i, 0) - \max(-\theta_i, 0)$. -/
def embedAllocation {v : ℕ} (p θ : Fin v → ℝ) : Fin (3 * v) → ℝ :=
  fun j ↦
    if h₁ : j.1 < v then p ⟨j.1, h₁⟩
    else if h₂ : j.1 < 2 * v then max (θ ⟨j.1 - v, by omega⟩) 0
    else max (-θ ⟨j.1 - 2 * v, by omega⟩) 0

theorem embedAllocation_def {v : ℕ} (p θ : Fin v → ℝ) :
    embedAllocation p θ = fun j ↦
      if h₁ : j.1 < v then p ⟨j.1, h₁⟩
      else if h₂ : j.1 < 2 * v then max (θ ⟨j.1 - v, by omega⟩) 0
      else max (-θ ⟨j.1 - 2 * v, by omega⟩) 0 := by rfl

@[simp]
theorem embedAllocation_apply {v : ℕ} (p θ : Fin v → ℝ) (j : Fin (3 * v)) :
    embedAllocation p θ j =
      if h₁ : j.1 < v then p ⟨j.1, h₁⟩
      else if h₂ : j.1 < 2 * v then max (θ ⟨j.1 - v, by omega⟩) 0
      else max (-θ ⟨j.1 - 2 * v, by omega⟩) 0 := by rfl

@[simp]
theorem extractSupply_embedAllocation {v : ℕ} (p θ : Fin v → ℝ) :
    extractSupply (embedAllocation p θ) = p := by
  ext i
  simp [i.2]

theorem extractThetaPos_embedAllocation {v : ℕ} (p θ : Fin v → ℝ) (i : Fin v) :
    extractThetaPos (embedAllocation p θ) i = max (θ i) 0 := by
  have h₁ : ¬ v + i.1 < v := by omega
  have h₂ : v + i.1 < 2 * v := by omega
  simp only [extractThetaPos_apply, embedAllocation_apply, h₁, h₂, ↓reduceDIte]
  congr 2
  ext
  simp

theorem extractThetaNeg_embedAllocation {v : ℕ} (p θ : Fin v → ℝ) (i : Fin v) :
    extractThetaNeg (embedAllocation p θ) i = max (-θ i) 0 := by
  have h₁ : ¬ 2 * v + i.1 < v := by omega
  have h₂ : ¬ 2 * v + i.1 < 2 * v := by omega
  simp only [extractThetaNeg_apply, embedAllocation_apply, h₁, h₂, ↓reduceDIte]
  congr 3
  ext
  simp

@[simp]
theorem extractTheta_embedAllocation {v : ℕ} (p θ : Fin v → ℝ) :
    extractTheta (embedAllocation p θ) = θ := by
  ext i
  rw [extractTheta_apply, extractThetaPos_embedAllocation, extractThetaNeg_embedAllocation]
  rcases le_or_gt 0 (θ i) with hθ | hθ
  · rw [max_eq_left hθ, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (le_of_lt hθ), max_eq_left (by linarith)]
    ring

/-- If nodal supplies $p$ are nonnegative, `embedAllocation p θ` lies in $z \ge 0$. -/
theorem embedAllocation_nonneg {v : ℕ} {p : Fin v → ℝ} (hp : ∀ i : Fin v, 0 ≤ p i)
    (θ : Fin v → ℝ) (j : Fin (3 * v)) :
    0 ≤ embedAllocation p θ j := by
  rw [embedAllocation_apply]
  split_ifs with h₁ h₂
  · exact hp ⟨j.1, h₁⟩
  · exact le_max_right _ _
  · exact le_max_right _ _

private lemma sum_fin_three_mul {v : ℕ} (f : Fin (3 * v) → ℝ) :
    ∑ j : Fin (3 * v), f j =
      (∑ i : Fin v, f ⟨i.1, by omega⟩) +
      (∑ i : Fin v, f ⟨v + i.1, by omega⟩) +
      (∑ i : Fin v, f ⟨2 * v + i.1, by omega⟩) := by
  let eqv : Fin ((v + v) + v) ≃ Fin (3 * v) := finCongr (by omega)
  rw [← Equiv.sum_comp eqv f, Fin.sum_univ_add, Fin.sum_univ_add]
  have hs₁ : (∑ i : Fin v, f (eqv (Fin.castAdd v (Fin.castAdd v i)))) =
      ∑ i : Fin v, f ⟨i.1, by omega⟩ :=
    Finset.sum_congr rfl fun i _ ↦ congrArg f (by ext; simp [eqv])
  have hs₂ : (∑ i : Fin v, f (eqv (Fin.castAdd v (Fin.natAdd v i)))) =
      ∑ i : Fin v, f ⟨v + i.1, by omega⟩ :=
    Finset.sum_congr rfl fun i _ ↦ congrArg f (by ext; simp [eqv]; omega)
  have hs₃ : (∑ i : Fin v, f (eqv (Fin.natAdd (v + v) i))) =
      ∑ i : Fin v, f ⟨2 * v + i.1, by omega⟩ :=
    Finset.sum_congr rfl fun i _ ↦ congrArg f (by ext; simp [eqv]; omega)
  rw [hs₁, hs₂, hs₃]

namespace EnergyNetwork

variable {v e : ℕ} (N : EnergyNetwork (Fin v) (Fin e))

/-- Equality constraint matrix $G = [I_v,\; -B,\; B] \in \mathbb{R}^{v \times 3v}$ encoding
$p - B \theta^+ + B \theta^- = d$. -/
def baseEqMat : Matrix (Fin v) (Fin (3 * v)) ℝ :=
  Matrix.of fun i j ↦
    if _h₁ : j.1 < v then (if i.1 = j.1 then 1 else 0)
    else if _h₂ : j.1 < 2 * v then -N.laplacian i ⟨j.1 - v, by omega⟩
    else N.laplacian i ⟨j.1 - 2 * v, by omega⟩

theorem baseEqMat_def :
    N.baseEqMat = Matrix.of fun i j ↦
      if _h₁ : j.1 < v then (if i.1 = j.1 then 1 else 0)
      else if _h₂ : j.1 < 2 * v then -N.laplacian i ⟨j.1 - v, by omega⟩
      else N.laplacian i ⟨j.1 - 2 * v, by omega⟩ := by rfl

@[simp]
theorem baseEqMat_apply (i : Fin v) (j : Fin (3 * v)) :
    N.baseEqMat i j =
      if _h₁ : j.1 < v then (if i.1 = j.1 then 1 else 0)
      else if _h₂ : j.1 < 2 * v then -N.laplacian i ⟨j.1 - v, by omega⟩
      else N.laplacian i ⟨j.1 - 2 * v, by omega⟩ := by rfl

/-- Inequality constraint matrix $A \in \mathbb{R}^{(2v + 2e) \times 3v}$ stacking the four bound
blocks $-p \le -\underline{p}$, $p \le \overline{p}$, $-f(\theta^+ - \theta^-) \le -\underline{f}$,
and $f(\theta^+ - \theta^-) \le \overline{f}$. -/
def baseIneqMat : Matrix (Fin (2 * v + 2 * e)) (Fin (3 * v)) ℝ :=
  Matrix.of fun r j ↦
    if _hr₁ : r.1 < v then
      if j.1 < v then (if r.1 = j.1 then -1 else 0) else 0
    else if _hr₂ : r.1 < 2 * v then
      if j.1 < v then (if r.1 - v = j.1 then 1 else 0) else 0
    else if _hr₃ : r.1 < 2 * v + e then
      if _hj₁ : j.1 < v then 0
      else if _hj₂ : j.1 < 2 * v then
        -ElectricalNetwork.lineSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight
          ⟨r.1 - 2 * v, by omega⟩ ⟨j.1 - v, by omega⟩
      else
        ElectricalNetwork.lineSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight
          ⟨r.1 - 2 * v, by omega⟩ ⟨j.1 - 2 * v, by omega⟩
    else
      if _hj₁ : j.1 < v then 0
      else if _hj₂ : j.1 < 2 * v then
        ElectricalNetwork.lineSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight
          ⟨r.1 - (2 * v + e), by omega⟩ ⟨j.1 - v, by omega⟩
      else
        -ElectricalNetwork.lineSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight
          ⟨r.1 - (2 * v + e), by omega⟩ ⟨j.1 - 2 * v, by omega⟩

theorem baseIneqMat_def :
    N.baseIneqMat = Matrix.of fun r j ↦
      if _hr₁ : r.1 < v then
        if j.1 < v then (if r.1 = j.1 then -1 else 0) else 0
      else if _hr₂ : r.1 < 2 * v then
        if j.1 < v then (if r.1 - v = j.1 then 1 else 0) else 0
      else if _hr₃ : r.1 < 2 * v + e then
        if _hj₁ : j.1 < v then 0
        else if _hj₂ : j.1 < 2 * v then
          -ElectricalNetwork.lineSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight
            ⟨r.1 - 2 * v, by omega⟩ ⟨j.1 - v, by omega⟩
        else
          ElectricalNetwork.lineSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight
            ⟨r.1 - 2 * v, by omega⟩ ⟨j.1 - 2 * v, by omega⟩
      else
        if _hj₁ : j.1 < v then 0
        else if _hj₂ : j.1 < 2 * v then
          ElectricalNetwork.lineSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight
            ⟨r.1 - (2 * v + e), by omega⟩ ⟨j.1 - v, by omega⟩
        else
          -ElectricalNetwork.lineSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight
            ⟨r.1 - (2 * v + e), by omega⟩ ⟨j.1 - 2 * v, by omega⟩ := by rfl

@[simp]
theorem baseIneqMat_apply (r : Fin (2 * v + 2 * e)) (j : Fin (3 * v)) :
    N.baseIneqMat r j =
      if _hr₁ : r.1 < v then
        if j.1 < v then (if r.1 = j.1 then -1 else 0) else 0
      else if _hr₂ : r.1 < 2 * v then
        if j.1 < v then (if r.1 - v = j.1 then 1 else 0) else 0
      else if _hr₃ : r.1 < 2 * v + e then
        if _hj₁ : j.1 < v then 0
        else if _hj₂ : j.1 < 2 * v then
          -ElectricalNetwork.lineSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight
            ⟨r.1 - 2 * v, by omega⟩ ⟨j.1 - v, by omega⟩
        else
          ElectricalNetwork.lineSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight
            ⟨r.1 - 2 * v, by omega⟩ ⟨j.1 - 2 * v, by omega⟩
      else
        if _hj₁ : j.1 < v then 0
        else if _hj₂ : j.1 < 2 * v then
          ElectricalNetwork.lineSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight
            ⟨r.1 - (2 * v + e), by omega⟩ ⟨j.1 - v, by omega⟩
        else
          -ElectricalNetwork.lineSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight
            ⟨r.1 - (2 * v + e), by omega⟩ ⟨j.1 - 2 * v, by omega⟩ := by rfl

/-- Right-hand side vector $b = (-\underline{p}, \overline{p}, -\underline{f}, \overline{f}) \in
\mathbb{R}^{2v + 2e}$ for the standard-form inequality constraints $A z \le b$. -/
def baseIneqRhs : Fin (2 * v + 2 * e) → ℝ :=
  fun r ↦
    if hr₁ : r.1 < v then -N.pMin ⟨r.1, hr₁⟩
    else if _hr₂ : r.1 < 2 * v then N.pMax ⟨r.1 - v, by omega⟩
    else if _hr₃ : r.1 < 2 * v + e then -N.fMin ⟨r.1 - 2 * v, by omega⟩
    else N.fMax ⟨r.1 - (2 * v + e), by omega⟩

theorem baseIneqRhs_def :
    N.baseIneqRhs = fun r ↦
      if hr₁ : r.1 < v then -N.pMin ⟨r.1, hr₁⟩
      else if _hr₂ : r.1 < 2 * v then N.pMax ⟨r.1 - v, by omega⟩
      else if _hr₃ : r.1 < 2 * v + e then -N.fMin ⟨r.1 - 2 * v, by omega⟩
      else N.fMax ⟨r.1 - (2 * v + e), by omega⟩ := by rfl

@[simp]
theorem baseIneqRhs_apply (r : Fin (2 * v + 2 * e)) :
    N.baseIneqRhs r =
      if hr₁ : r.1 < v then -N.pMin ⟨r.1, hr₁⟩
      else if _hr₂ : r.1 < 2 * v then N.pMax ⟨r.1 - v, by omega⟩
      else if _hr₃ : r.1 < 2 * v + e then -N.fMin ⟨r.1 - 2 * v, by omega⟩
      else N.fMax ⟨r.1 - (2 * v + e), by omega⟩ := by rfl

/-- Standard-form `BaseProblem` representation of `N : EnergyNetwork (Fin v) (Fin e)` in variables
$z = (p, \theta^+, \theta^-) \in \mathbb{R}_+^{3v}$. -/
def toBaseProblem : BaseProblem (2 * v + 2 * e) v (3 * v) where
  cost z := N.supplyCost (extractSupply z)
  ineqMat := N.baseIneqMat
  ineqRhs := N.baseIneqRhs
  eqMat := N.baseEqMat
  convex_cost :=
    ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ by
      simpa using N.convex_supplyCost.2 trivial trivial ha hb hab⟩

theorem toBaseProblem_def :
    N.toBaseProblem =
      { cost := fun z ↦ N.supplyCost (extractSupply z)
        ineqMat := N.baseIneqMat
        ineqRhs := N.baseIneqRhs
        eqMat := N.baseEqMat
        convex_cost := ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ by
          simpa using N.convex_supplyCost.2 trivial trivial ha hb hab⟩ } := by rfl

@[simp]
theorem toBaseProblem_cost (z : Fin (3 * v) → ℝ) :
    N.toBaseProblem.cost z = N.supplyCost (extractSupply z) := by rfl

@[simp]
theorem toBaseProblem_ineqMat : N.toBaseProblem.ineqMat = N.baseIneqMat := by rfl

@[simp]
theorem toBaseProblem_ineqRhs : N.toBaseProblem.ineqRhs = N.baseIneqRhs := by rfl

@[simp]
theorem toBaseProblem_eqMat : N.toBaseProblem.eqMat = N.baseEqMat := by rfl

/-- Action of `baseEqMat` on $z = (p, \theta^+, \theta^-)$:
$G z = p - B(\theta^+ - \theta^-)$. -/
theorem baseEqMat_mulVec (z : Fin (3 * v) → ℝ) :
    N.baseEqMat *ᵥ z = extractSupply z - N.laplacian *ᵥ extractTheta z := by
  ext i
  rw [mulVec, dotProduct, sum_fin_three_mul, Pi.sub_apply]
  have hs₁ : (∑ k : Fin v, N.baseEqMat i ⟨k.1, by omega⟩ * z ⟨k.1, by omega⟩) =
      extractSupply z i := by
    rw [Finset.sum_eq_single i]
    · simp [i.2]
    · intro k _ hki
      have hne : i.1 ≠ k.1 := mt Fin.ext hki.symm
      simp [k.2, hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hs₂ : (∑ k : Fin v, N.baseEqMat i ⟨v + k.1, by omega⟩ * z ⟨v + k.1, by omega⟩) =
      -(N.laplacian *ᵥ extractThetaPos z) i := by
    rw [mulVec, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk₁ : ¬ v + k.1 < v := by omega
    have hk₂ : v + k.1 < 2 * v := by omega
    simp only [baseEqMat_apply, hk₁, hk₂, ↓reduceDIte, neg_mul, extractThetaPos_apply]
    congr 2; congr 1; ext; simp
  have hs₃ : (∑ k : Fin v, N.baseEqMat i ⟨2 * v + k.1, by omega⟩ * z ⟨2 * v + k.1, by omega⟩) =
      (N.laplacian *ᵥ extractThetaNeg z) i := by
    rw [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk₁ : ¬ 2 * v + k.1 < v := by omega
    have hk₂ : ¬ 2 * v + k.1 < 2 * v := by omega
    simp only [baseEqMat_apply, hk₁, hk₂, ↓reduceDIte, extractThetaNeg_apply]
    congr 1; congr 1; ext; simp
  rw [hs₁, hs₂, hs₃, extractTheta_def, mulVec_sub, Pi.sub_apply]
  ring

private lemma baseIneqMat_mulVec_row_pMin (z : Fin (3 * v) → ℝ) (i : Fin v) :
    (N.baseIneqMat *ᵥ z) ⟨i.1, by omega⟩ = -extractSupply z i := by
  rw [mulVec, dotProduct, sum_fin_three_mul]
  have hs₁ : (∑ k : Fin v, N.baseIneqMat ⟨i.1, by omega⟩ ⟨k.1, by omega⟩ * z ⟨k.1, by omega⟩) =
      -extractSupply z i := by
    rw [Finset.sum_eq_single i]
    · simp [i.2]
    · intro k _ hki
      have hne : i.1 ≠ k.1 := mt Fin.ext hki.symm
      simp [i.2, k.2, hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hs₂ : (∑ k : Fin v,
      N.baseIneqMat ⟨i.1, by omega⟩ ⟨v + k.1, by omega⟩ * z ⟨v + k.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have hk : ¬ v + k.1 < v := by omega
      simp [i.2, hk]
  have hs₃ : (∑ k : Fin v,
      N.baseIneqMat ⟨i.1, by omega⟩ ⟨2 * v + k.1, by omega⟩ * z ⟨2 * v + k.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have hk : ¬ 2 * v + k.1 < v := by omega
      simp [i.2, hk]
  rw [hs₁, hs₂, hs₃]; ring

private lemma baseIneqMat_mulVec_row_pMax (z : Fin (3 * v) → ℝ) (i : Fin v) :
    (N.baseIneqMat *ᵥ z) ⟨v + i.1, by omega⟩ = extractSupply z i := by
  rw [mulVec, dotProduct, sum_fin_three_mul]
  have hr₁ : ¬ v + i.1 < v := by omega
  have hr₂ : v + i.1 < 2 * v := by omega
  have hs₁ : (∑ k : Fin v,
      N.baseIneqMat ⟨v + i.1, by omega⟩ ⟨k.1, by omega⟩ * z ⟨k.1, by omega⟩) =
        extractSupply z i := by
    rw [Finset.sum_eq_single i]
    · simp [hr₁, hr₂, i.2]
    · intro k _ hki
      have hne : i.1 ≠ k.1 := mt Fin.ext hki.symm
      simp [hr₁, hr₂, k.2, hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hs₂ : (∑ k : Fin v,
      N.baseIneqMat ⟨v + i.1, by omega⟩ ⟨v + k.1, by omega⟩ * z ⟨v + k.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have hk : ¬ v + k.1 < v := by omega
      simp [hr₁, hr₂, hk]
  have hs₃ : (∑ k : Fin v,
      N.baseIneqMat ⟨v + i.1, by omega⟩ ⟨2 * v + k.1, by omega⟩ *
        z ⟨2 * v + k.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have hk : ¬ 2 * v + k.1 < v := by omega
      simp [hr₁, hr₂, hk]
  rw [hs₁, hs₂, hs₃]; ring

private lemma baseIneqMat_mulVec_row_fMin (z : Fin (3 * v) → ℝ) (l : Fin e) :
    (N.baseIneqMat *ᵥ z) ⟨2 * v + l.1, by omega⟩ = -N.edgeFlow (extractTheta z) l := by
  rw [mulVec, dotProduct, sum_fin_three_mul]
  set F := ElectricalNetwork.lineSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight
  have hr₁ : ¬ 2 * v + l.1 < v := by omega
  have hr₂ : ¬ 2 * v + l.1 < 2 * v := by omega
  have hr₃ : 2 * v + l.1 < 2 * v + e := by omega
  have hs₁ : (∑ k : Fin v,
      N.baseIneqMat ⟨2 * v + l.1, by omega⟩ ⟨k.1, by omega⟩ * z ⟨k.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [hr₁, hr₂, hr₃, k.2]
  have hs₂ : (∑ k : Fin v,
      N.baseIneqMat ⟨2 * v + l.1, by omega⟩ ⟨v + k.1, by omega⟩ * z ⟨v + k.1, by omega⟩) =
        -(F *ᵥ extractThetaPos z) l := by
    rw [mulVec, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk₁ : ¬ v + k.1 < v := by omega
    have hk₂ : v + k.1 < 2 * v := by omega
    simp only [baseIneqMat_apply, hr₁, hr₂, hr₃, hk₁, hk₂, ↓reduceDIte, neg_mul,
      extractThetaPos_apply]
    congr 2; congr 1 <;> (ext; simp)
  have hs₃ : (∑ k : Fin v,
      N.baseIneqMat ⟨2 * v + l.1, by omega⟩ ⟨2 * v + k.1, by omega⟩ * z ⟨2 * v + k.1, by omega⟩) =
        (F *ᵥ extractThetaNeg z) l := by
    rw [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk₁ : ¬ 2 * v + k.1 < v := by omega
    have hk₂ : ¬ 2 * v + k.1 < 2 * v := by omega
    simp only [baseIneqMat_apply, hr₁, hr₂, hr₃, hk₁, hk₂, ↓reduceDIte, extractThetaNeg_apply]
    congr 1; congr 1 <;> (ext; simp)
  rw [hs₁, hs₂, hs₃, N.edgeFlow_def, extractTheta_def, mulVec_sub, Pi.sub_apply]; ring

private lemma baseIneqMat_mulVec_row_fMax (z : Fin (3 * v) → ℝ) (l : Fin e) :
    (N.baseIneqMat *ᵥ z) ⟨2 * v + e + l.1, by omega⟩ = N.edgeFlow (extractTheta z) l := by
  rw [mulVec, dotProduct, sum_fin_three_mul]
  set F := ElectricalNetwork.lineSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight
  have hr₁ : ¬ 2 * v + e + l.1 < v := by omega
  have hr₂ : ¬ 2 * v + e + l.1 < 2 * v := by omega
  have hr₃ : ¬ 2 * v + e + l.1 < 2 * v + e := by omega
  have hs₁ : (∑ k : Fin v,
      N.baseIneqMat ⟨2 * v + e + l.1, by omega⟩ ⟨k.1, by omega⟩ * z ⟨k.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [hr₁, hr₂, hr₃, k.2]
  have hs₂ : (∑ k : Fin v,
      N.baseIneqMat ⟨2 * v + e + l.1, by omega⟩ ⟨v + k.1, by omega⟩ * z ⟨v + k.1, by omega⟩) =
        (F *ᵥ extractThetaPos z) l := by
    rw [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk₁ : ¬ v + k.1 < v := by omega
    have hk₂ : v + k.1 < 2 * v := by omega
    simp only [baseIneqMat_apply, hr₁, hr₂, hr₃, hk₁, hk₂, ↓reduceDIte, extractThetaPos_apply]
    congr 1; congr 1 <;> (ext; simp)
  have hs₃ : (∑ k : Fin v,
      N.baseIneqMat ⟨2 * v + e + l.1, by omega⟩ ⟨2 * v + k.1, by omega⟩ *
        z ⟨2 * v + k.1, by omega⟩) = -(F *ᵥ extractThetaNeg z) l := by
    rw [mulVec, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk₁ : ¬ 2 * v + k.1 < v := by omega
    have hk₂ : ¬ 2 * v + k.1 < 2 * v := by omega
    simp only [baseIneqMat_apply, hr₁, hr₂, hr₃, hk₁, hk₂, ↓reduceDIte, neg_mul,
      extractThetaNeg_apply]
    congr 2; congr 1 <;> (ext; simp)
  rw [hs₁, hs₂, hs₃, N.edgeFlow_def, extractTheta_def, mulVec_sub, Pi.sub_apply]; ring

/-- Affine-constraint equivalence between `N.toBaseProblem.IsAffineFeasible d z` and
`N.IsFeasibleAllocation d (extractSupply z) (extractTheta z)`. -/
theorem toBaseProblem_isAffineFeasible_iff (d : Fin v → ℝ) (z : Fin (3 * v) → ℝ) :
    N.toBaseProblem.IsAffineFeasible d z ↔
      N.IsFeasibleAllocation d (extractSupply z) (extractTheta z) := by
  rw [N.toBaseProblem.isAffineFeasible_iff, N.isFeasibleAllocation_iff, toBaseProblem_ineqMat,
    toBaseProblem_ineqRhs, toBaseProblem_eqMat, N.baseEqMat_mulVec]
  have heq : (extractSupply z - N.laplacian *ᵥ extractTheta z = d) ↔
      (N.laplacian *ᵥ extractTheta z = extractSupply z - d) := by
    constructor <;> intro h <;> ext i <;>
      have hi := congrFun h i <;> simp only [Pi.sub_apply] at hi ⊢ <;> linarith
  rw [heq]
  constructor
  · rintro ⟨hineq, hbal⟩
    refine ⟨hbal, fun i ↦ ⟨?_, ?_⟩, fun l ↦ ⟨?_, ?_⟩⟩
    · have h := hineq ⟨i.1, by omega⟩
      rw [N.baseIneqMat_mulVec_row_pMin, baseIneqRhs_apply] at h
      simp only [i.2, ↓reduceDIte] at h; linarith
    · have h := hineq ⟨v + i.1, by omega⟩
      have hr₁ : ¬ v + i.1 < v := by omega
      have hr₂ : v + i.1 < 2 * v := by omega
      rw [N.baseIneqMat_mulVec_row_pMax, baseIneqRhs_apply] at h
      simp only [hr₁, hr₂, ↓reduceDIte] at h
      rwa [show (⟨v + i.1 - v, by omega⟩ : Fin v) = i by ext; simp] at h
    · have h := hineq ⟨2 * v + l.1, by omega⟩
      have hr₁ : ¬ 2 * v + l.1 < v := by omega
      have hr₂ : ¬ 2 * v + l.1 < 2 * v := by omega
      have hr₃ : 2 * v + l.1 < 2 * v + e := by omega
      rw [N.baseIneqMat_mulVec_row_fMin, baseIneqRhs_apply] at h
      simp only [hr₁, hr₂, hr₃, ↓reduceDIte] at h
      rw [show (⟨2 * v + l.1 - 2 * v, by omega⟩ : Fin e) = l by ext; simp] at h; linarith
    · have h := hineq ⟨2 * v + e + l.1, by omega⟩
      have hr₁ : ¬ 2 * v + e + l.1 < v := by omega
      have hr₂ : ¬ 2 * v + e + l.1 < 2 * v := by omega
      have hr₃ : ¬ 2 * v + e + l.1 < 2 * v + e := by omega
      rw [N.baseIneqMat_mulVec_row_fMax, baseIneqRhs_apply] at h
      simp only [hr₁, hr₂, hr₃, ↓reduceDIte] at h
      rwa [show (⟨2 * v + e + l.1 - (2 * v + e), by omega⟩ : Fin e) = l by ext; simp] at h
  · rintro ⟨hbal, hp, hf⟩
    refine ⟨fun r ↦ ?_, hbal⟩
    by_cases hr₁ : r.1 < v
    · let i : Fin v := ⟨r.1, hr₁⟩
      rw [show r = ⟨i.1, by omega⟩ by ext; rfl, N.baseIneqMat_mulVec_row_pMin, baseIneqRhs_apply]
      simp only [i.2, ↓reduceDIte]; linarith [(hp i).1]
    · by_cases hr₂ : r.1 < 2 * v
      · let i : Fin v := ⟨r.1 - v, by omega⟩
        have hr₁' : ¬ v + i.1 < v := by omega
        have hr₂' : v + i.1 < 2 * v := by omega
        rw [show r = ⟨v + i.1, by omega⟩ by ext; simp [i]; omega,
          N.baseIneqMat_mulVec_row_pMax, baseIneqRhs_apply]
        simp only [hr₁', hr₂', ↓reduceDIte]
        rw [show (⟨v + i.1 - v, by omega⟩ : Fin v) = i by ext; simp]; exact (hp i).2
      · by_cases hr₃ : r.1 < 2 * v + e
        · let l : Fin e := ⟨r.1 - 2 * v, by omega⟩
          have hr₁' : ¬ 2 * v + l.1 < v := by omega
          have hr₂' : ¬ 2 * v + l.1 < 2 * v := by omega
          have hr₃' : 2 * v + l.1 < 2 * v + e := by omega
          rw [show r = ⟨2 * v + l.1, by omega⟩ by ext; simp [l]; omega,
            N.baseIneqMat_mulVec_row_fMin, baseIneqRhs_apply]
          simp only [hr₁', hr₂', hr₃', ↓reduceDIte]
          rw [show (⟨2 * v + l.1 - 2 * v, by omega⟩ : Fin e) = l by ext; simp]
          linarith [(hf l).1]
        · let l : Fin e := ⟨r.1 - (2 * v + e), by omega⟩
          have hr₁' : ¬ 2 * v + e + l.1 < v := by omega
          have hr₂' : ¬ 2 * v + e + l.1 < 2 * v := by omega
          have hr₃' : ¬ 2 * v + e + l.1 < 2 * v + e := by omega
          rw [show r = ⟨2 * v + e + l.1, by omega⟩ by ext; simp [l]; omega,
            N.baseIneqMat_mulVec_row_fMax, baseIneqRhs_apply]
          simp only [hr₁', hr₂', hr₃', ↓reduceDIte]
          rw [show (⟨2 * v + e + l.1 - (2 * v + e), by omega⟩ : Fin e) = l by ext; simp]
          exact (hf l).2

/-- Characterization of `N.toBaseProblem.IsFeasible d z` in terms of nonnegativity $z \ge 0$ and
DC-OPF feasibility of `(extractSupply z, extractTheta z)`. -/
theorem toBaseProblem_isFeasible_iff (d : Fin v → ℝ) (z : Fin (3 * v) → ℝ) :
    N.toBaseProblem.IsFeasible d z ↔
      (∀ j : Fin (3 * v), 0 ≤ z j) ∧
        N.IsFeasibleAllocation d (extractSupply z) (extractTheta z) := by
  rw [N.toBaseProblem.isFeasible_iff, ← N.toBaseProblem.isAffineFeasible_iff,
    N.toBaseProblem_isAffineFeasible_iff]

/-- Under nonnegative minimum supply bounds $\underline{p} \ge 0$, `(p, θ)` is feasible for `N`
if and only if `embedAllocation p θ` is feasible for `N.toBaseProblem`. -/
theorem isFeasibleAllocation_iff_toBaseProblem_isFeasible
    (hpMin : ∀ i : Fin v, 0 ≤ N.pMin i) (d p θ : Fin v → ℝ) :
    N.IsFeasibleAllocation d p θ ↔
      N.toBaseProblem.IsFeasible d (embedAllocation p θ) := by
  rw [N.toBaseProblem_isFeasible_iff, extractSupply_embedAllocation,
    extractTheta_embedAllocation]
  constructor
  · intro hfeas
    have hp_nonneg : ∀ i : Fin v, 0 ≤ p i := fun i ↦
      le_trans (hpMin i) ((N.isFeasibleAllocation_iff.mp hfeas).2.1 i).1
    exact ⟨embedAllocation_nonneg hp_nonneg θ, hfeas⟩
  · exact And.right

/-- Under nonnegative minimum supply bounds $\underline{p} \ge 0$, `(pStar, θStar)` is globally
optimal for `N` if and only if `embedAllocation pStar θStar` is globally optimal for
`N.toBaseProblem`. -/
theorem isOptimalAllocation_iff_toBaseProblem_isOptimal
    (hpMin : ∀ i : Fin v, 0 ≤ N.pMin i) (d pStar θStar : Fin v → ℝ) :
    N.IsOptimalAllocation d pStar θStar ↔
      N.toBaseProblem.IsOptimal d (embedAllocation pStar θStar) := by
  rw [N.isOptimalAllocation_iff, N.toBaseProblem.isOptimal_iff,
    ← N.isFeasibleAllocation_iff_toBaseProblem_isFeasible hpMin]
  constructor
  · rintro ⟨hfeas, hopt⟩
    refine ⟨hfeas, fun z hz ↦ ?_⟩
    rw [toBaseProblem_cost, toBaseProblem_cost, extractSupply_embedAllocation]
    exact hopt (extractSupply z) (extractTheta z)
      ((N.toBaseProblem_isFeasible_iff d z).mp hz).2
  · rintro ⟨hfeas, hopt⟩
    refine ⟨hfeas, fun p θ hpθ ↦ ?_⟩
    have hz := (N.isFeasibleAllocation_iff_toBaseProblem_isFeasible hpMin d p θ).mp hpθ
    simpa [toBaseProblem_cost, extractSupply_embedAllocation] using
      hopt (embedAllocation p θ) hz

/-- Under nonnegative minimum supply bounds $\underline{p} \ge 0$, a split vector `zStar` is
globally optimal for `N.toBaseProblem` if and only if `zStar` is feasible for `N.toBaseProblem`
and `(extractSupply zStar, extractTheta zStar)` is globally optimal for `N`. -/
theorem toBaseProblem_isOptimal_iff
    (hpMin : ∀ i : Fin v, 0 ≤ N.pMin i) (d : Fin v → ℝ) (zStar : Fin (3 * v) → ℝ) :
    N.toBaseProblem.IsOptimal d zStar ↔
      N.toBaseProblem.IsFeasible d zStar ∧
        N.IsOptimalAllocation d (extractSupply zStar) (extractTheta zStar) := by
  constructor
  · intro hopt
    have hfeas := (N.toBaseProblem.isOptimal_iff.mp hopt).1
    have hfeas_alloc := ((N.toBaseProblem_isFeasible_iff d zStar).mp hfeas).2
    refine ⟨hfeas, N.isOptimalAllocation_iff.mpr ⟨hfeas_alloc, fun p θ hpθ ↦ ?_⟩⟩
    have hz := (N.isFeasibleAllocation_iff_toBaseProblem_isFeasible hpMin d p θ).mp hpθ
    simpa [toBaseProblem_cost, extractSupply_embedAllocation] using
      (N.toBaseProblem.isOptimal_iff.mp hopt).2 (embedAllocation p θ) hz
  · rintro ⟨hfeas, hopt_alloc⟩
    refine N.toBaseProblem.isOptimal_iff.mpr ⟨hfeas, fun z hz ↦ ?_⟩
    have hz_alloc := ((N.toBaseProblem_isFeasible_iff d z).mp hz).2
    exact (N.isOptimalAllocation_iff.mp hopt_alloc).2 (extractSupply z) (extractTheta z) hz_alloc

end EnergyNetwork

end StandardFormEmbedding

/-! ### 3. Aggregate total-supply sensitivity on $\alpha$-indistinguishable demands -/

namespace EnergyNetwork

section AggregateSensitivity

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {N : EnergyNetwork V E}

/-- For any two feasible allocations serving demands $d$ and $d'$, the difference in aggregate
total supply equals the difference in aggregate total demand. -/
theorem sum_supply_sub_eq_sum_demand_sub {d p θ d' p' θ' : V → ℝ}
    (hfeas : N.IsFeasibleAllocation d p θ) (hfeas' : N.IsFeasibleAllocation d' p' θ') :
    (∑ i : V, p i) - (∑ i : V, p' i) = (∑ i : V, d i) - (∑ i : V, d' i) := by
  rw [sum_supply_eq_sum_demand hfeas, sum_supply_eq_sum_demand hfeas']

/-- Absolute aggregate supply change equals absolute aggregate demand change for any two feasible
allocations. -/
theorem abs_sum_supply_sub_eq_abs_sum_demand_sub {d p θ d' p' θ' : V → ℝ}
    (hfeas : N.IsFeasibleAllocation d p θ) (hfeas' : N.IsFeasibleAllocation d' p' θ') :
    |(∑ i : V, p i) - (∑ i : V, p' i)| = |(∑ i : V, d i) - (∑ i : V, d' i)| :=
  congrArg abs (sum_supply_sub_eq_sum_demand_sub hfeas hfeas')

/-- Unconditional aggregate total-supply sensitivity: for any two feasible allocations serving
$\alpha$-indistinguishable demands $d$ and $d'$,
$|\sum_{i \in V} p_i - \sum_{i \in V} p'_i| \le \alpha$. -/
theorem abs_sum_supply_sub_le_of_alphaIndistinguishable {α : ℝ} {d p θ d' p' θ' : V → ℝ}
    (hfeas : N.IsFeasibleAllocation d p θ) (hfeas' : N.IsFeasibleAllocation d' p' θ')
    (hα : AlphaIndistinguishable α d d') :
    |(∑ i : V, p i) - (∑ i : V, p' i)| ≤ α := by
  rw [abs_sum_supply_sub_eq_abs_sum_demand_sub hfeas hfeas', ← Finset.sum_sub_distrib]
  calc |∑ i : V, (d i - d' i)|
      ≤ ∑ i : V, |d i - d' i| := Finset.abs_sum_le_sum_abs _ _
    _ = l1VecNorm (d - d') := by simp
    _ ≤ α := hα.l1VecNorm_sub_le

/-- Signed aggregate total-supply bound $\sum_{i \in V} p_i - \sum_{i \in V} p'_i \le \alpha$
under $\alpha$-indistinguishability. -/
theorem sum_supply_sub_le_of_alphaIndistinguishable {α : ℝ} {d p θ d' p' θ' : V → ℝ}
    (hfeas : N.IsFeasibleAllocation d p θ) (hfeas' : N.IsFeasibleAllocation d' p' θ')
    (hα : AlphaIndistinguishable α d d') :
    (∑ i : V, p i) - (∑ i : V, p' i) ≤ α :=
  le_of_abs_le (abs_sum_supply_sub_le_of_alphaIndistinguishable hfeas hfeas' hα)

end AggregateSensitivity

end EnergyNetwork

end Papers.arxiv_2006_12338
