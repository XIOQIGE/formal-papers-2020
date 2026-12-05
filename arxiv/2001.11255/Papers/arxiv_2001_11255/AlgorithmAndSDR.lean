module

/- Source paper attribution (adapted work):
   Title: Towards Power-Efficient Aerial Communications via Dynamic Multi-UAV Cooperation
   Authors: Lin Xiang, Lei Lei, Symeon Chatzinotas, Björn Ottersten, Robert Schober
   Source: https://arxiv.org/abs/2001.11255 (arXiv:2001.11255v1)
   Copyright: Copyright © 2020 Lin Xiang, Lei Lei, Symeon Chatzinotas, Björn Ottersten,
     Robert Schober
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
     Canonical URL: https://creativecommons.org/licenses/by/4.0/
     Legal Code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of Warranties: Provided "as is" without warranties of any kind (CC BY 4.0 §5).
   Adaptation Notice: This Lean 4 formalization is an AI-generated derivative work adapted from
     arXiv:2001.11255v1; no endorsement by the original authors is implied. -/

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2001_11255.Reformulation

import Mathlib.Analysis.Matrix.PosDef

/-!
# Iterative CCP Algorithm, Semidefinite Relaxation (12), and Non-Vacuity

This module formalizes Section IV-B of Xiang et al., *Towards Power-Efficient Aerial
Communications via Dynamic Multi-UAV Cooperation* (`arXiv:2001.11255v1`, lines 525–680):

1. **Constrained Convex-Concave Procedure (CCP)** for the reverse-convex DC program `(8)`:
   - First-order Taylor minorant `f̃₂(x | x₀) = f₂(x₀) + ∇f₂(x₀)ᵀ (x - x₀)` (eq. `(9)`)
     and supporting-hyperplane lower bound `f̃₂(x | x₀) ≤ f₂(x)` for differentiable convex `f₂`.
   - Subproblem `(10)` feasibility (`ccp_subproblem_feasible_implies_feasible`), global
     upper-bound property `f₀(x_{(m)}) ≥ f₀*` (`ccp_next_ge_opt`), monotonic descent
     `f₀(x_{(m)}) ≤ f₀(x_{(m-1)})` (`ccp_next_le_prev`), sequence monotonicity
     (`ccp_sequence_antitone`), and KKT stationarity at CCP fixed points (`ccp_fixedPoint_isKKT`).
   - Algorithm 1 (lines 595–610) execution (`runAlgorithm1`) and finite termination
     (`runAlgorithm1_terminates`). (Full iterate-subsequence convergence from `[17]` and
     `β → ∞` convergence to eq. `(6)` are out of scope.)
2. **Semidefinite Relaxation (SDR) `(12)`** for initializing `w_{(0)}` (lines 650–680):
   - Transmit power objective (`sdrSlotWeightedPower`, `sdrTotalWeightedPower`) and exact
     relation to `totalWeightedPower` (`totalWeightedPower_eq_sdrTotalWeightedPower_add_nav`).
   - Rank-1 outer-product lifting `W = w wᴴ` (`Matrix.vecMulVec w (star w)`), proving positive
     semidefiniteness (`C10`), `rank(W) = 1` for `w ≠ 0` (`C11`), exact trace identities
     `tr(W) = ‖w‖²`, `tr(W g gᴴ) = |gᴴ w|²`, and `tr(W G Gᴴ) = ‖Gᴴ w‖²`, and spectral
     rank-1 PSD factorization and beamforming recovery (`exists_vec_of_posSemidef_rank_one`,
     `sdr_policy_recovery`). (The rank-1 optimality claim of `[18, Theorem 1]` when dropping
     `C11` is out of scope.)
   - Equivalence between `C1`, `C2`, `C4`, `C5`, `C6` on `(w, d, q)` and the corrected SDR
     formulation on rank-1 Hermitian matrices `(W_F, W)` (`beamforming_lift_satisfies_sdr`).
3. **Path-Loss Denominator Scaling in SDR `(12)`**: Proves that the printed path-loss denominators
   `A_{l,k} d_{l,k,t}^α` (missing the `⁻¹` exponent from eqs. `(4)`–`(5)`) in eq. `(12)`
   (lines 664–665) contradict `C5` on rank-1 lifted beamformers whenever `A_{l,k} ≠ 1`.
4. **End-to-End Non-Vacuity**: Constructs a concrete, non-degenerate `L = 2, K = 2, N = 2, M = 2,
   T = 2` multi-UAV cooperative network satisfying all joint constraints `C1`–`C9`
   simultaneously.
-/

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Topology

public section

namespace Papers.arxiv_2001_11255

/-! ### Constrained Convex-Concave Procedure (CCP) and Algorithm 1 (Section IV-B) -/

/-- General reverse-convex / difference-of-convex (DC) program `(8)` (lines 530–534): minimize a
convex objective `obj` over a convex domain `domain` subject to `m` DC inequality constraints
`f₁ i x - f₂ i x ≤ 0`, where each `f₁ i` and `f₂ i` is convex on `domain` and `f₂ i` admits
Fréchet derivative `f₂' i x` at every `x ∈ domain`. -/
structure DCProgram (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) where
  /-- Convex constraint set `𝒳` (`C1`, `C2`, `C5bBar`, `C6bBar`, `C7`). -/
  domain : Set E
  /-- Convexity of `𝒳`. -/
  domain_convex : Convex ℝ domain
  /-- Convex objective function `f₀(x)`. -/
  obj : E → ℝ
  /-- Convexity of `f₀` on `𝒳`. -/
  obj_convex : ConvexOn ℝ domain obj
  /-- Convex components `f₁` of the DC constraints. -/
  f₁ : Fin m → E → ℝ
  /-- Convex components `f₂` of the DC constraints. -/
  f₂ : Fin m → E → ℝ
  /-- Fréchet derivatives `∇f₂(x)` on `𝒳`. -/
  f₂' : Fin m → E → (E →L[ℝ] ℝ)
  /-- Convexity of each `f₁ i` on `𝒳`. -/
  f₁_convex : ∀ i, ConvexOn ℝ domain (f₁ i)
  /-- Convexity of each `f₂ i` on `𝒳`. -/
  f₂_convex : ∀ i, ConvexOn ℝ domain (f₂ i)
  /-- Fréchet differentiability of each `f₂ i` on `𝒳`. -/
  f₂_hasFDerivAt : ∀ i, ∀ x ∈ domain, HasFDerivAt (f₂ i) (f₂' i x) x

/-- Feasibility of a point `x` for the DC program `(8)`. -/
def DCProgram.IsFeasible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (P : DCProgram E m) (x : E) : Prop :=
  x ∈ P.domain ∧ ∀ i, P.f₁ i x - P.f₂ i x ≤ 0

/-- Global optimality of `xStar` for the DC program `(8)`. -/
def DCProgram.IsOptimal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (P : DCProgram E m) (xStar : E) : Prop :=
  P.IsFeasible xStar ∧ ∀ x, P.IsFeasible x → P.obj xStar ≤ P.obj x

/-- First-order Taylor minorant `f̃₂(x | x₀) ≜ f₂(x₀) + ∇f₂(x₀)ᵀ (x - x₀)` (eq. `(9)`,
line 555). -/
def DCProgram.taylorMinorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (P : DCProgram E m) (i : Fin m) (x₀ x : E) : ℝ :=
  P.f₂ i x₀ + P.f₂' i x₀ (x - x₀)

@[simp]
lemma DCProgram.taylorMinorant_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (P : DCProgram E m) (i : Fin m) (x₀ : E) :
    P.taylorMinorant i x₀ x₀ = P.f₂ i x₀ := by
  simp [DCProgram.taylorMinorant]

/-- **Supporting-hyperplane lower bound** (line 569): for any convex Fréchet-differentiable `f₂ i`
on convex `domain` and any `x₀, x ∈ domain`, `f̃₂(x | x₀) ≤ f₂(x)`. -/
theorem DCProgram.taylorMinorant_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (P : DCProgram E m) (i : Fin m) {x₀ x : E}
    (hx₀ : x₀ ∈ P.domain) (hx : x ∈ P.domain) :
    P.taylorMinorant i x₀ x ≤ P.f₂ i x := by
  rw [DCProgram.taylorMinorant]
  have hderiv : HasFDerivAt (P.f₂ i) (P.f₂' i x₀) x₀ := P.f₂_hasFDerivAt i x₀ hx₀
  have hderiv' : HasFDerivAt (P.f₂ i) (P.f₂' i x₀) (x₀ + (0 : ℝ) • (x - x₀)) := by
    simpa using hderiv
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • (x - x₀)) (x - x₀) 0 := by
    simpa using (hid.smul_const (x - x₀)).const_add x₀
  have hcomp : HasDerivAt (fun t : ℝ ↦ P.f₂ i (x₀ + t • (x - x₀))) (P.f₂' i x₀ (x - x₀)) 0 := by
    have hc : HasDerivAt ((P.f₂ i) ∘ fun t : ℝ ↦ x₀ + t • (x - x₀))
        ((P.f₂' i x₀) (x - x₀)) 0 :=
      hderiv'.comp_hasDerivAt 0 hline
    simpa [Function.comp_def] using hc
  have htend : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (P.f₂ i (x₀ + t • (x - x₀)) - P.f₂ i x₀))
      (𝓝[>] 0) (𝓝 (P.f₂' i x₀ (x - x₀))) := by
    simpa using hcomp.tendsto_slope_zero_right
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0 := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (P.f₂ i (x₀ + t • (x - x₀)) - P.f₂ i x₀) ≤ P.f₂ i x - P.f₂ i x₀ := by
    filter_upwards [hpos, hlt] with t ht0 ht1
    have h1t : 0 ≤ 1 - t := by linarith
    have hpt : x₀ + t • (x - x₀) = (1 - t) • x₀ + t • x := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hconv := (P.f₂_convex i).2 hx₀ hx h1t (le_of_lt ht0) (by ring)
    rw [← hpt] at hconv
    simp only [smul_eq_mul] at hconv ⊢
    have hsub : P.f₂ i (x₀ + t • (x - x₀)) - P.f₂ i x₀ ≤ t * (P.f₂ i x - P.f₂ i x₀) := by
      linarith
    calc
      t⁻¹ * (P.f₂ i (x₀ + t • (x - x₀)) - P.f₂ i x₀)
        ≤ t⁻¹ * (t * (P.f₂ i x - P.f₂ i x₀)) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 (le_of_lt ht0))
      _ = P.f₂ i x - P.f₂ i x₀ := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt ht0), one_mul]
  have hle : P.f₂' i x₀ (x - x₀) ≤ P.f₂ i x - P.f₂ i x₀ :=
    le_of_tendsto htend hev
  linarith

/-- Feasibility of `x` for the CCP convex subproblem `(10)` (lines 564–566) linearized at `x₀`. -/
def DCProgram.IsSubproblemFeasible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (P : DCProgram E m) (x₀ x : E) : Prop :=
  x ∈ P.domain ∧ ∀ i, P.f₁ i x - P.taylorMinorant i x₀ x ≤ 0

/-- Optimality of `xOpt` for the CCP convex subproblem `(10)` linearized at `x₀`. -/
def DCProgram.IsSubproblemOptimal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (P : DCProgram E m) (x₀ xOpt : E) : Prop :=
  P.IsSubproblemFeasible x₀ xOpt ∧ ∀ x, P.IsSubproblemFeasible x₀ x → P.obj xOpt ≤ P.obj x

/-- **CCP Property 1** (lines 573–575): Any feasible point (and hence any optimal solution) of the
convexified subproblem `(10)` at `x₀ ∈ domain` is feasible for the original DC program `(8)`. -/
theorem ccp_subproblem_feasible_implies_feasible {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (P : DCProgram E m) {x₀ x : E}
    (hx₀ : x₀ ∈ P.domain) (hsub : P.IsSubproblemFeasible x₀ x) :
    P.IsFeasible x := by
  refine ⟨hsub.1, fun i ↦ ?_⟩
  have hmin := P.taylorMinorant_le i hx₀ hsub.1
  linarith [hsub.2 i]

/-- **CCP Property 2** (lines 576–578): The optimal value `f₀(x_{(m)})` of subproblem `(10)` is a
valid upper bound `f₀(x_{(m)}) ≥ f₀*` on the optimal value `f₀(x*)` of `(8)`. -/
theorem ccp_next_ge_opt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (P : DCProgram E m) {x₀ xOpt xStar : E}
    (hx₀ : x₀ ∈ P.domain) (hopt : P.IsSubproblemOptimal x₀ xOpt) (hstar : P.IsOptimal xStar) :
    P.obj xStar ≤ P.obj xOpt :=
  hstar.2 xOpt (ccp_subproblem_feasible_implies_feasible P hx₀ hopt.1)

/-- **CCP Property 3** (lines 579–581): Because `x_{(m-1)}` is feasible for subproblem `(10)`
linearized at `x_{(m-1)}`, the next iterate satisfies `f₀(x_{(m)}) ≤ f₀(x_{(m-1)})`. -/
theorem ccp_next_le_prev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (P : DCProgram E m) {x₀ xOpt : E}
    (hx₀ : P.IsFeasible x₀) (hopt : P.IsSubproblemOptimal x₀ xOpt) :
    P.obj xOpt ≤ P.obj x₀ := by
  apply hopt.2 x₀
  refine ⟨hx₀.1, fun i ↦ ?_⟩
  rw [P.taylorMinorant_self]
  exact hx₀.2 i

/-- An iterative CCP sequence `{x_{(m)}}_{m ∈ ℕ}` generated by Algorithm 1 from a feasible
starting point `x_{(0)}`. -/
def IsCCPSequence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (P : DCProgram E m) (x : ℕ → E) : Prop :=
  P.IsFeasible (x 0) ∧ ∀ k : ℕ, P.IsSubproblemOptimal (x k) (x (k + 1))

/-- Every iterate `x_{(m)}` of a CCP sequence remains feasible for `(8)`. -/
theorem ccp_sequence_feasible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (P : DCProgram E m) {x : ℕ → E} (hseq : IsCCPSequence P x) :
    ∀ k : ℕ, P.IsFeasible (x k) := by
  intro k
  induction k with
  | zero => exact hseq.1
  | succ k ih => exact ccp_subproblem_feasible_implies_feasible P ih.1 (hseq.2 k).1

/-- **Monotonic descent of Algorithm 1** (lines 582–584): the sequence of objective values
`{f₀(x_{(m)})}_{m ∈ ℕ}` is non-increasing (`Antitone`). -/
theorem ccp_sequence_antitone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (P : DCProgram E m) {x : ℕ → E} (hseq : IsCCPSequence P x) :
    Antitone (fun k : ℕ ↦ P.obj (x k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  exact ccp_next_le_prev P (ccp_sequence_feasible P hseq k) (hseq.2 k)

/-- KKT stationarity predicate for the DC program `(8)` at `xStar` (lines 586–588): `xStar` is
feasible and there exist Lagrange multipliers `μ_i ≥ 0` satisfying complementary slackness
`μ_i (f_{1,i}(x*) - f_{2,i}(x*)) = 0` and the first-order variational optimality condition
`(∇f₀(x*) + ∑_i μ_i (∇f_{1,i}(x*) - ∇f_{2,i}(x*))) (y - x*) ≥ 0` for all `y ∈ domain`. -/
def DCProgram.IsKKTPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (P : DCProgram E m) (xStar : E) : Prop :=
  P.IsFeasible xStar ∧
    ∃ (obj' : E →L[ℝ] ℝ) (f₁' : Fin m → E →L[ℝ] ℝ) (μ : Fin m → ℝ),
      HasFDerivAt P.obj obj' xStar ∧
      (∀ i, HasFDerivAt (P.f₁ i) (f₁' i) xStar) ∧
      (∀ i, 0 ≤ μ i) ∧
      (∀ i, μ i * (P.f₁ i xStar - P.f₂ i xStar) = 0) ∧
      ∀ y ∈ P.domain, (obj' + ∑ i, μ i • (f₁' i - P.f₂' i xStar)) (y - xStar) ≥ 0

/-- KKT optimality predicate for the convex subproblem `(10)` linearized at `x₀` and evaluated at
`xStar`. -/
def DCProgram.IsSubproblemKKT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (P : DCProgram E m) (x₀ xStar : E) : Prop :=
  P.IsSubproblemFeasible x₀ xStar ∧
    ∃ (obj' : E →L[ℝ] ℝ) (f₁' : Fin m → E →L[ℝ] ℝ) (μ : Fin m → ℝ),
      HasFDerivAt P.obj obj' xStar ∧
      (∀ i, HasFDerivAt (P.f₁ i) (f₁' i) xStar) ∧
      (∀ i, 0 ≤ μ i) ∧
      (∀ i, μ i * (P.f₁ i xStar - P.taylorMinorant i x₀ xStar) = 0) ∧
      ∀ y ∈ P.domain, (obj' + ∑ i, μ i • (f₁' i - P.f₂' i x₀)) (y - xStar) ≥ 0

/-- **KKT stationarity of CCP fixed points** (lines 586–588): any fixed point `x*` of the CCP
subproblem `(10)` satisfying the subproblem KKT conditions is a KKT stationary point of the
original reverse-convex DC program `(8)`. -/
theorem ccp_fixedPoint_isKKT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (P : DCProgram E m) {xStar : E} (hkkt : P.IsSubproblemKKT xStar xStar) :
    P.IsKKTPoint xStar := by
  refine ⟨ccp_subproblem_feasible_implies_feasible P hkkt.1.1 hkkt.1, ?_⟩
  rcases hkkt.2 with ⟨obj', f₁', μ, hobj, hf₁, hμ, hcomp, hvar⟩
  refine ⟨obj', f₁', μ, hobj, hf₁, hμ, fun i ↦ ?_, hvar⟩
  have hi := hcomp i
  rwa [P.taylorMinorant_self] at hi

/-- Fuel-bounded execution of Algorithm 1 (lines 595–610) starting from `m = 1`: repeats
`m ← m + 1` until `error = f₀(x_{(m-1)}) - f₀(x_{(m)}) ≤ tol` or `m > maxIter`. -/
noncomputable def runAlgorithm1Loop (objVal : ℕ → ℝ) (tol : ℝ) (maxIter : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m =>
      if objVal (m - 1) - objVal m ≤ tol ∨ maxIter < m then m
      else runAlgorithm1Loop objVal tol maxIter fuel (m + 1)

/-- Stopping iteration `m ≥ 1` returned by Algorithm 1 (lines 601–609). -/
noncomputable def runAlgorithm1 (objVal : ℕ → ℝ) (tol : ℝ) (maxIter : ℕ) : ℕ :=
  runAlgorithm1Loop objVal tol maxIter (maxIter + 1) 1

private lemma runAlgorithm1Loop_bounds (objVal : ℕ → ℝ) (tol : ℝ) (maxIter : ℕ) :
    ∀ fuel m : ℕ, m ≤ runAlgorithm1Loop objVal tol maxIter fuel m ∧
      runAlgorithm1Loop objVal tol maxIter fuel m ≤ m + fuel
  | 0, m => ⟨le_rfl, by simp [runAlgorithm1Loop]⟩
  | fuel + 1, m => by
      simp only [runAlgorithm1Loop]
      split_ifs
      · exact ⟨le_rfl, Nat.le_add_right m (fuel + 1)⟩
      · obtain ⟨h1, h2⟩ := runAlgorithm1Loop_bounds objVal tol maxIter fuel (m + 1)
        exact ⟨Nat.le_trans (Nat.le_succ m) h1, by omega⟩

private lemma runAlgorithm1Loop_stopping (objVal : ℕ → ℝ) (tol : ℝ) (maxIter : ℕ) :
    ∀ fuel m : ℕ, m + fuel ≥ maxIter + 1 →
      let mStop := runAlgorithm1Loop objVal tol maxIter fuel m
      objVal (mStop - 1) - objVal mStop ≤ tol ∨ maxIter < mStop
  | 0, m, hge => by
      simp only [runAlgorithm1Loop, add_zero] at hge ⊢
      exact Or.inr (by omega)
  | fuel + 1, m, hge => by
      simp only [runAlgorithm1Loop]
      split_ifs with hcond
      · exact hcond
      · exact runAlgorithm1Loop_stopping objVal tol maxIter fuel (m + 1) (by omega)

/-- **Finite termination of Algorithm 1** (lines 595–610): `runAlgorithm1` returns a stopping
iteration `mStop` satisfying `1 ≤ mStop ≤ maxIter + 2` at which the `UNTIL` termination condition
`f₀(x_{(mStop-1)}) - f₀(x_{(mStop)}) ≤ ε` or `mStop > N_it` holds. -/
theorem runAlgorithm1_terminates (objVal : ℕ → ℝ) (tol : ℝ) (maxIter : ℕ) :
    let mStop := runAlgorithm1 objVal tol maxIter
    1 ≤ mStop ∧ mStop ≤ maxIter + 2 ∧
      (objVal (mStop - 1) - objVal mStop ≤ tol ∨ maxIter < mStop) := by
  dsimp only [runAlgorithm1]
  obtain ⟨h1, h2⟩ := runAlgorithm1Loop_bounds objVal tol maxIter (maxIter + 1) 1
  have h3 := runAlgorithm1Loop_stopping objVal tol maxIter (maxIter + 1) 1 (by omega)
  exact ⟨h1, by omega, h3⟩

/-! ### Semidefinite Relaxation (12) and Rank-1 Lifting (Section IV-B, lines 650–680) -/

/-- Rank-1 Hermitian outer-product lifting `W = w wᴴ` (`Matrix.vecMulVec w (star w)`) used in
eq. `(12)` (lines 651–652). -/
def liftVecToHermitian {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec w.ofLp (star w.ofLp)

/-- Positive semidefiniteness `W = w wᴴ ⪰ 0` (`C10`, line 666). -/
theorem posSemidef_liftVecToHermitian {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) :
    (liftVecToHermitian w).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp [liftVecToHermitian, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · intro x
    have hcalc : star x ⬝ᵥ ((liftVecToHermitian w) *ᵥ x) =
        star (∑ i : Fin n, x i * star (w.ofLp i)) * (∑ i : Fin n, x i * star (w.ofLp i)) := by
      simp only [dotProduct, Matrix.mulVec, liftVecToHermitian, Matrix.vecMulVec_apply,
        Pi.star_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hcalc]
    exact star_mul_self_nonneg _

/-- Rank upper bound `rank(w wᴴ) ≤ 1`. -/
theorem rank_liftVecToHermitian_le_one {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) :
    (liftVecToHermitian w).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le w.ofLp (star w.ofLp)

/-- **Rank-one property `C11`** (line 667): for any nonzero beamforming vector `w ≠ 0`,
`rank(w wᴴ) = 1`. -/
theorem rank_liftVecToHermitian_eq_one {n : ℕ} {w : EuclideanSpace ℂ (Fin n)} (hw : w ≠ 0) :
    (liftVecToHermitian w).rank = 1 := by
  have hle : (liftVecToHermitian w).rank ≤ 1 := rank_liftVecToHermitian_le_one w
  have hne : (liftVecToHermitian w).rank ≠ 0 := by
    intro h0
    have hbot : LinearMap.range (liftVecToHermitian w).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp h0
    have hzero_mat : liftVecToHermitian w = 0 := by
      ext i j
      have hv : (liftVecToHermitian w) *ᵥ Pi.single j (1 : ℂ) = 0 := by
        have hmem : (liftVecToHermitian w) *ᵥ Pi.single j (1 : ℂ) ∈
            LinearMap.range (liftVecToHermitian w).mulVecLin := ⟨Pi.single j 1, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hmem
      have hcomp := congrFun hv i
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.zero_apply] at hcomp
      exact hcomp
    apply hw
    ext i
    have hii := congrFun (congrFun hzero_mat i) i
    simp only [liftVecToHermitian, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply] at hii
    exact mul_self_eq_zero.mp (by simpa [Complex.mul_conj] using hii)
  omega

/-- Trace-norm identity `tr(w wᴴ) = (‖w‖² : ℂ)` used in `C1`, `C2`, `C4`, and the objective of
eq. `(12)`. -/
theorem trace_liftVecToHermitian {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) :
    Matrix.trace (liftVecToHermitian w) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace, EuclideanSpace.norm_sq_eq]
  simp only [liftVecToHermitian, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    RCLike.star_def, Complex.mul_conj, Complex.ofReal_sum, Complex.normSq_eq_norm_sq]

/-- Trace inner-product identity `tr((w wᴴ)(g gᴴ)) = (|gᴴ w|² : ℂ)` used in `C5` of eq. `(12)`.
-/
theorem trace_liftVecToHermitian_mul_outer {n : ℕ} (g w : EuclideanSpace ℂ (Fin n)) :
    Matrix.trace (liftVecToHermitian w * liftVecToHermitian g) =
      ((‖⟪g, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm : ((‖⟪g, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = star ⟪g, w⟫_ℂ * ⟪g, w⟫_ℂ := by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm, PiLp.inner_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, liftVecToHermitian,
    Matrix.vecMulVec_apply, Pi.star_apply, RCLike.inner_apply, RCLike.star_def, map_sum,
    map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma complex_ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Trace matrix-quadratic identity `tr((w wᴴ)(G Gᴴ)) = (‖Gᴴ w‖² : ℂ)` used in `C6` of eq. `(12)`.
-/
theorem trace_liftVecToHermitian_mul_mat {n m : ℕ} (G : Matrix (Fin n) (Fin m) ℂ)
    (w : EuclideanSpace ℂ (Fin n)) :
    Matrix.trace (liftVecToHermitian w * (G * Gᴴ)) =
      ((‖WithLp.toLp 2 (Gᴴ *ᵥ w.ofLp)‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  simp_rw [complex_ofReal_norm_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, liftVecToHermitian,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin m)))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Semidefinite matrix optimization variables `(W_{F,l,t}, W_{l,k,t})` for SDR problem `(12)`
(lines 660–668). -/
structure SDRMatrixVars (dim : NetworkDimensions) where
  /-- Fronthaul beamforming covariance matrices `W_{F,l,t} ∈ ℂ^{N × N}`. -/
  fronthaulMat : Fin dim.numUavs → Fin dim.numSlots →
    Matrix (Fin dim.bsAntennas) (Fin dim.bsAntennas) ℂ
  /-- Data beamforming covariance matrices `W_{l,k,t} ∈ ℂ^{M × M}`. -/
  dataMat : Fin dim.numUavs → Fin dim.numUsers → Fin dim.numSlots →
    Matrix (Fin dim.uavAntennas) (Fin dim.uavAntennas) ℂ

/-- Rank-1 matrix lift of a beamforming policy `(w_F, w)`. -/
def liftBeamformer {dim : NetworkDimensions} (pol : BeamformingPolicy dim) : SDRMatrixVars dim where
  fronthaulMat := fun l t ↦ liftVecToHermitian (pol.fronthaulBeam l t)
  dataMat := fun l k t ↦ liftVecToHermitian (pol.dataBeam l k t)

/-- SDR constraint `C1` (line 661): `∑_{l ∈ ℒ} tr(W_{F,l,t}) ≤ P_{BS}^{max}`. -/
def SatisfiesSDRC1 {dim : NetworkDimensions} (pwr : PowerCostParams dim)
    (W : SDRMatrixVars dim) : Prop :=
  ∀ t, ∑ l : Fin dim.numUavs, Complex.re (Matrix.trace (W.fronthaulMat l t)) ≤ pwr.bsMaxPower

/-- SDR constraint `C2` (line 662): `∑_{k ∈ 𝒦} tr(W_{l,k,t}) ≤ P_l^{max} - P_{Nav,l,t}`. -/
noncomputable def SatisfiesSDRC2 {dim : NetworkDimensions} (pwr : PowerCostParams dim)
    (traj : Trajectory dim) (W : SDRMatrixVars dim) : Prop :=
  ∀ l t,
    ∑ k : Fin dim.numUsers, Complex.re (Matrix.trace (W.dataMat l k t)) ≤
      pwr.uavMaxPower l - navigationPower pwr traj l t

/-- SDR constraint `C4` (line 663): `tr(W_{l,k,t}) ≤ P_l^{max} q_{l,k}` for all `t`. -/
def SatisfiesSDRC4 {dim : NetworkDimensions} (pwr : PowerCostParams dim)
    (q : Fin dim.numUavs → Fin dim.numUsers → ℝ) (W : SDRMatrixVars dim) : Prop :=
  ∀ l k t, Complex.re (Matrix.trace (W.dataMat l k t)) ≤ pwr.uavMaxPower l * q l k

/-- Fronthaul SINR margin factor `γ_{F,l} = 1 + 1 / (2^{∑_k q_{l,k} R_k^{min}} - 1)` defined in
line 669 of `UAV20200130.tex`. -/
noncomputable def fronthaulMarginFactor {dim : NetworkDimensions} (qos : QoSParams dim)
    (q : Fin dim.numUavs → Fin dim.numUsers → ℝ) (l : Fin dim.numUavs) : ℝ :=
  1 + ((2 : ℝ) ^ (∑ k : Fin dim.numUsers, q l k * qos.minRate k) - 1)⁻¹

/-- Corrected SDR constraint `C5` (line 664 with path-loss factor `A_{l,k}^{-1} d_{l,k,t}^α`
consistent with eq. `(4)` and Section IV-A2). -/
noncomputable def SatisfiesSDRC5Corrected {dim : NetworkDimensions} (ch : ChannelParams dim)
    (qos : QoSParams dim) (traj : Trajectory dim) (W : SDRMatrixVars dim) : Prop :=
  ∀ k t,
    ch.userNoiseVar k ≤
      ∑ l : Fin dim.numUavs,
        Complex.re (Matrix.trace
          ((sinrMarginFactor qos k • W.dataMat l k t -
              ∑ j : Fin dim.numUsers, W.dataMat l j t) *
            liftVecToHermitian (ch.dataFading l k))) /
          ((ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k)

/-- Corrected SDR constraint `C6` (line 665 with path-loss factor `A_{F,l}^{-1} d_{F,l,t}^α`
consistent with eq. `(5)` and Section IV-A2). -/
noncomputable def SatisfiesSDRC6Corrected {dim : NetworkDimensions} (ch : ChannelParams dim)
    (qos : QoSParams dim) (traj : Trajectory dim)
    (q : Fin dim.numUavs → Fin dim.numUsers → ℝ) (W : SDRMatrixVars dim) : Prop :=
  ∀ l t,
    ch.fronthaulNoiseVar l ≤
      Complex.re (Matrix.trace
        ((fronthaulMarginFactor qos q l • W.fronthaulMat l t -
            ∑ j : Fin dim.numUavs, W.fronthaulMat j t) *
          (ch.fronthaulFading l * (ch.fronthaulFading l)ᴴ))) /
        ((ch.fronthaulGain l)⁻¹ * bsDistance ch traj l t ^ ch.fronthaulExponent l)

/-- SDR positive semidefiniteness constraint `C10` (line 666). -/
def SatisfiesSDRC10 {dim : NetworkDimensions} (W : SDRMatrixVars dim) : Prop :=
  (∀ l t, (W.fronthaulMat l t).PosSemidef) ∧ (∀ l k t, (W.dataMat l k t).PosSemidef)

/-- SDR rank-one constraint `C11` (line 667). -/
def SatisfiesSDRC11 {dim : NetworkDimensions} (W : SDRMatrixVars dim) : Prop :=
  (∀ l t, (W.fronthaulMat l t).rank = 1) ∧ (∀ l k t, (W.dataMat l k t).rank = 1)

/-- **Exact equivalence of rank-1 lifted beamformers in SDR `(12)`** (lines 651–680): for any
beamforming policy `pol` with nonzero beams and positive link distances, `pol` satisfies `C1`,
`C2`, `C4`, `C5`, and `C6` if and only if its rank-1 lift `liftBeamformer pol` satisfies the
corrected SDR constraints `SDRC1`, `SDRC2`, `SDRC4`, `SDRC5Corrected`, `SDRC6Corrected`, `C10`,
and `C11`. -/
theorem beamforming_lift_satisfies_sdr {dim : NetworkDimensions} (ch : ChannelParams dim)
    (pwr : PowerCostParams dim) (qos : QoSParams dim) (traj : Trajectory dim)
    (pol : BeamformingPolicy dim)
    (hdistD : ∀ l k t, 0 < ueDistance ch traj l k t)
    (hdistF : ∀ l t, 0 < bsDistance ch traj l t)
    (hrate : ∀ l, 0 < ∑ k : Fin dim.numUsers, pol.coop l k * qos.minRate k)
    (hwF : ∀ l t, pol.fronthaulBeam l t ≠ 0)
    (hwD : ∀ l k t, pol.dataBeam l k t ≠ 0) :
    (SatisfiesC1 pwr pol ∧ SatisfiesC2 pwr traj pol ∧ SatisfiesC4 pwr pol ∧
      SatisfiesC5 ch qos traj pol ∧ SatisfiesC6 ch qos traj pol) ↔
    (SatisfiesSDRC1 pwr (liftBeamformer pol) ∧
      SatisfiesSDRC2 pwr traj (liftBeamformer pol) ∧
      SatisfiesSDRC4 pwr pol.coop (liftBeamformer pol) ∧
      SatisfiesSDRC5Corrected ch qos traj (liftBeamformer pol) ∧
      SatisfiesSDRC6Corrected ch qos traj pol.coop (liftBeamformer pol) ∧
      SatisfiesSDRC10 (liftBeamformer pol) ∧
      SatisfiesSDRC11 (liftBeamformer pol)) := by
  have hc1 : SatisfiesC1 pwr pol ↔ SatisfiesSDRC1 pwr (liftBeamformer pol) := by
    rw [satisfiesC1_iff]
    simp only [SatisfiesSDRC1, liftBeamformer, trace_liftVecToHermitian, Complex.ofReal_re]
  have hc2 : SatisfiesC2 pwr traj pol ↔ SatisfiesSDRC2 pwr traj (liftBeamformer pol) := by
    rw [satisfiesC2_iff]
    simp only [SatisfiesSDRC2, liftBeamformer, trace_liftVecToHermitian, Complex.ofReal_re]
    refine forall₂_congr fun l t ↦ ?_
    constructor <;> intro h <;> linarith
  have hc4 : SatisfiesC4 pwr pol ↔ SatisfiesSDRC4 pwr pol.coop (liftBeamformer pol) := by
    rw [c4_iff_forall_norm_sq_le]
    simp only [SatisfiesSDRC4, liftBeamformer, trace_liftVecToHermitian, Complex.ofReal_re]
  have hc5 : SatisfiesC5 ch qos traj pol ↔
      SatisfiesSDRC5Corrected ch qos traj (liftBeamformer pol) := by
    rw [satisfiesC5_iff]
    refine forall₂_congr fun k t ↦ ?_
    rw [c5_iff_algebraic ch qos traj pol k t (fun l ↦ hdistD l k t)]
    have hsum_eq :
        (∑ l : Fin dim.numUavs,
          (sinrMarginFactor qos k * ‖⟪ch.dataFading l k, pol.dataBeam l k t⟫_ℂ‖ ^ 2 -
              ∑ j : Fin dim.numUsers, ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2) /
            ((ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k)) =
        (∑ l : Fin dim.numUavs,
          Complex.re (Matrix.trace
            ((sinrMarginFactor qos k • (liftBeamformer pol).dataMat l k t -
                ∑ j : Fin dim.numUsers, (liftBeamformer pol).dataMat l j t) *
              liftVecToHermitian (ch.dataFading l k))) /
            ((ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1
      have hmat :
          (sinrMarginFactor qos k • (liftBeamformer pol).dataMat l k t -
              ∑ j : Fin dim.numUsers, (liftBeamformer pol).dataMat l j t) *
            liftVecToHermitian (ch.dataFading l k) =
          (sinrMarginFactor qos k : ℂ) •
              ((liftBeamformer pol).dataMat l k t * liftVecToHermitian (ch.dataFading l k)) -
            ∑ j : Fin dim.numUsers,
              ((liftBeamformer pol).dataMat l j t * liftVecToHermitian (ch.dataFading l k)) := by
        rw [sub_mul, Finset.sum_mul, smul_mul_assoc]
        rfl
      rw [hmat, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sum]
      simp only [liftBeamformer, trace_liftVecToHermitian_mul_outer, smul_eq_mul,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
    rw [hsum_eq]
  have hc6 : SatisfiesC6 ch qos traj pol ↔
      SatisfiesSDRC6Corrected ch qos traj pol.coop (liftBeamformer pol) := by
    rw [satisfiesC6_iff]
    refine forall₂_congr fun l t ↦ ?_
    rw [c6_iff_algebraic ch qos traj pol l t (hdistF l t)]
    have hγF_pos : 0 < (2 : ℝ) ^ (∑ k : Fin dim.numUsers, pol.coop l k * qos.minRate k) - 1 := by
      have h1 : (1 : ℝ) < (2 : ℝ) ^ (∑ k : Fin dim.numUsers, pol.coop l k * qos.minRate k) :=
        Real.one_lt_rpow (by norm_num) (hrate l)
      linarith
    have hmargin : fronthaulMarginFactor qos pol.coop l =
        1 + ((2 : ℝ) ^ (∑ k : Fin dim.numUsers, pol.coop l k * qos.minRate k) - 1)⁻¹ := by
      unfold fronthaulMarginFactor; rfl
    have hmat :
        Complex.re (Matrix.trace
          ((fronthaulMarginFactor qos pol.coop l • (liftBeamformer pol).fronthaulMat l t -
              ∑ j : Fin dim.numUavs, (liftBeamformer pol).fronthaulMat j t) *
            (ch.fronthaulFading l * (ch.fronthaulFading l)ᴴ))) =
        fronthaulMarginFactor qos pol.coop l *
            ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam l t).ofLp)‖ ^ 2 -
          ∑ j : Fin dim.numUavs,
            ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2 := by
      have hexp :
          (fronthaulMarginFactor qos pol.coop l • (liftBeamformer pol).fronthaulMat l t -
              ∑ j : Fin dim.numUavs, (liftBeamformer pol).fronthaulMat j t) *
            (ch.fronthaulFading l * (ch.fronthaulFading l)ᴴ) =
          (fronthaulMarginFactor qos pol.coop l : ℂ) •
              ((liftBeamformer pol).fronthaulMat l t *
                (ch.fronthaulFading l * (ch.fronthaulFading l)ᴴ)) -
            ∑ j : Fin dim.numUavs,
              ((liftBeamformer pol).fronthaulMat j t *
                (ch.fronthaulFading l * (ch.fronthaulFading l)ᴴ)) := by
        rw [sub_mul, Finset.sum_mul, smul_mul_assoc]
        rfl
      rw [hexp, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sum]
      simp only [liftBeamformer, trace_liftVecToHermitian_mul_mat, smul_eq_mul,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
    rw [hmat, hmargin]
    have hden_pos : 0 < ch.fronthaulNoiseVar l * (ch.fronthaulGain l)⁻¹ *
          bsDistance ch traj l t ^ ch.fronthaulExponent l +
        ∑ j ∈ Finset.univ.erase l,
          ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2 := by
      refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact mul_pos (mul_pos (ch.fronthaulNoiseVar_pos l) (inv_pos.2 (ch.fronthaulGain_pos l)))
        (Real.rpow_pos_of_pos (hdistF l t) _)
    have hpath_pos : 0 < (ch.fronthaulGain l)⁻¹ *
        bsDistance ch traj l t ^ ch.fronthaulExponent l :=
      mul_pos (inv_pos.2 (ch.fronthaulGain_pos l)) (Real.rpow_pos_of_pos (hdistF l t) _)
    rw [le_div_iff₀ hden_pos, le_div_iff₀ hpath_pos]
    have hsplit :
        ∑ j : Fin dim.numUavs,
          ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2 =
        (∑ j ∈ Finset.univ.erase l,
          ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2) +
          ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam l t).ofLp)‖ ^ 2 :=
      (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ l)).symm
    rw [hsplit]
    set γF := (2 : ℝ) ^ (∑ k : Fin dim.numUsers, pol.coop l k * qos.minRate k) - 1
    set sig := ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam l t).ofLp)‖ ^ 2
    set interf := ∑ j ∈ Finset.univ.erase l,
      ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2
    set σF := ch.fronthaulNoiseVar l
    set pF := (ch.fronthaulGain l)⁻¹ * bsDistance ch traj l t ^ ch.fronthaulExponent l
    have hσp : σF * pF =
        ch.fronthaulNoiseVar l * (ch.fronthaulGain l)⁻¹ *
          bsDistance ch traj l t ^ ch.fronthaulExponent l := by
      simp only [σF, pF]; ring
    rw [← hσp]
    constructor
    · intro hle
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hγF_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hγF_pos.ne', one_mul] at hmul
      linarith
    · intro hle
      have hmul := mul_le_mul_of_nonneg_left hle hγF_pos.le
      have hmul_lhs : γF * (σF * pF + interf) = γF * (σF * pF) + γF * interf := by ring
      rw [hmul_lhs]
      have hsimp :
          γF * ((1 + γF⁻¹) * sig - (interf + sig)) = sig - γF * interf := by
        calc
          γF * ((1 + γF⁻¹) * sig - (interf + sig))
            = (γF * γF⁻¹) * sig - γF * interf := by ring
          _ = 1 * sig - γF * interf := by rw [mul_inv_cancel₀ hγF_pos.ne']
          _ = sig - γF * interf := by ring
      linarith
  have hc10 : SatisfiesSDRC10 (liftBeamformer pol) :=
    ⟨fun l t ↦ posSemidef_liftVecToHermitian _, fun l k t ↦ posSemidef_liftVecToHermitian _⟩
  have hc11 : SatisfiesSDRC11 (liftBeamformer pol) :=
    ⟨fun l t ↦ rank_liftVecToHermitian_eq_one (hwF l t),
     fun l k t ↦ rank_liftVecToHermitian_eq_one (hwD l k t)⟩
  tauto

/-- Instantaneous weighted transmit sum-power objective
`∑_{l ∈ ℒ} (α_0 tr(W_{F,l,t}) + ∑_{k ∈ 𝒦} α_l tr(W_{l,k,t}))` in slot `t` of SDR `(12)`
(line 660). Because SDR `(12)` fixes `d = d_{(0)}`, the navigation term `α_l P_{Nav,l,t}` is
constant with respect to `W`, and summing over `t ∈ 𝒯` yields the transmit-power part of
`totalWeightedPower` from eq. `(6)`. -/
noncomputable def sdrSlotWeightedPower {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (W : SDRMatrixVars dim) (t : Fin dim.numSlots) : ℝ :=
  ∑ l : Fin dim.numUavs,
    (cost.bsWeight * Complex.re (Matrix.trace (W.fronthaulMat l t)) +
      cost.uavWeight l * ∑ k : Fin dim.numUsers, Complex.re (Matrix.trace (W.dataMat l k t)))

/-- Total block weighted transmit sum-power `∑_{t ∈ 𝒯} sdrSlotWeightedPower cost W t` of SDR
`(12)`. -/
noncomputable def sdrTotalWeightedPower {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (W : SDRMatrixVars dim) : ℝ :=
  ∑ t : Fin dim.numSlots, sdrSlotWeightedPower cost W t

/-- Exact decomposition of the eq. `(6)` objective `totalWeightedPower` on a beamforming policy
`pol` into the SDR `(12)` transmit objective on `liftBeamformer pol` plus the weighted
navigation power (which is constant when `d = d_{(0)}` is fixed). -/
theorem totalWeightedPower_eq_sdrTotalWeightedPower_add_nav {dim : NetworkDimensions}
    (cost : PowerCostParams dim) (traj : Trajectory dim) (pol : BeamformingPolicy dim) :
    totalWeightedPower cost traj pol =
      sdrTotalWeightedPower cost (liftBeamformer pol) +
        ∑ t : Fin dim.numSlots, ∑ l : Fin dim.numUavs,
          cost.uavWeight l * navigationPower cost traj l t := by
  rw [totalWeightedPower_def, sdrTotalWeightedPower, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [slotWeightedPower_def, sdrSlotWeightedPower]
  simp only [liftBeamformer, trace_liftVecToHermitian, Complex.ofReal_re, mul_add,
    Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- **Spectral rank-1 PSD factorization**: every complex Hermitian positive-semidefinite matrix `W`
of rank `1` admits a nonzero column vector `w ∈ ℂⁿ` such that `w wᴴ = W`. -/
theorem exists_vec_of_posSemidef_rank_one {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W.PosSemidef) (hrank : W.rank = 1) :
    ∃ w : EuclideanSpace ℂ (Fin n), w ≠ 0 ∧ liftVecToHermitian w = W := by
  have hH : W.IsHermitian := hW.isHermitian
  have hcard : Fintype.card {i : Fin n // Matrix.IsHermitian.eigenvalues hH i ≠ 0} = 1 := by
    rw [← Matrix.IsHermitian.rank_eq_card_non_zero_eigs hH]
    exact hrank
  obtain ⟨⟨i₀, hi₀⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hcard
  have hzero_of_ne : ∀ k : Fin n, k ≠ i₀ → Matrix.IsHermitian.eigenvalues hH k = 0 := by
    intro k hk
    by_contra hk_ne
    have heq := huniq ⟨k, hk_ne⟩
    exact hk (congrArg Subtype.val heq)
  have heig₀_nonneg : 0 ≤ Matrix.IsHermitian.eigenvalues hH i₀ := hW.eigenvalues_nonneg i₀
  have heig₀_pos : 0 < Matrix.IsHermitian.eigenvalues hH i₀ :=
    lt_of_le_of_ne heig₀_nonneg (Ne.symm hi₀)
  let c : ℂ := ((Real.sqrt (Matrix.IsHermitian.eigenvalues hH i₀) : ℝ) : ℂ)
  let w : EuclideanSpace ℂ (Fin n) := c • Matrix.IsHermitian.eigenvectorBasis hH i₀
  refine ⟨w, ?_, ?_⟩
  · have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr heig₀_pos).ne'
    exact smul_ne_zero hc_ne ((Matrix.IsHermitian.eigenvectorBasis hH).orthonormal.ne_zero i₀)
  · ext i j
    have hspec := Matrix.IsHermitian.spectral_theorem hH
    have hmat_ij :
        W i j =
          ∑ k : Fin n,
            (Matrix.IsHermitian.eigenvectorUnitary hH : Matrix (Fin n) (Fin n) ℂ) i k *
              ((Matrix.IsHermitian.eigenvalues hH k : ℝ) : ℂ) *
              star ((Matrix.IsHermitian.eigenvectorUnitary hH :
                Matrix (Fin n) (Fin n) ℂ) j k) := by
      conv_lhs => rw [hspec, Unitary.conjStarAlgAut_apply]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, RCLike.star_def,
        Function.comp_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      congr 1
      simp [mul_ite]
    have hsum_single :
        (∑ k : Fin n,
          (Matrix.IsHermitian.eigenvectorUnitary hH : Matrix (Fin n) (Fin n) ℂ) i k *
            ((Matrix.IsHermitian.eigenvalues hH k : ℝ) : ℂ) *
            star ((Matrix.IsHermitian.eigenvectorUnitary hH :
              Matrix (Fin n) (Fin n) ℂ) j k)) =
          (Matrix.IsHermitian.eigenvectorUnitary hH : Matrix (Fin n) (Fin n) ℂ) i i₀ *
            ((Matrix.IsHermitian.eigenvalues hH i₀ : ℝ) : ℂ) *
            star ((Matrix.IsHermitian.eigenvectorUnitary hH :
              Matrix (Fin n) (Fin n) ℂ) j i₀) := by
      refine Finset.sum_eq_single i₀ ?_ (fun hnot ↦ absurd (Finset.mem_univ i₀) hnot)
      intro k _ hk
      simp [hzero_of_ne k hk]
    rw [hmat_ij, hsum_single]
    simp only [liftVecToHermitian, Matrix.vecMulVec_apply, Pi.star_apply, w, PiLp.smul_apply,
      smul_eq_mul, star_mul, Matrix.IsHermitian.eigenvectorUnitary_apply, RCLike.star_def]
    have hc_star :
        c * (starRingEnd ℂ) c = ((Matrix.IsHermitian.eigenvalues hH i₀ : ℝ) : ℂ) := by
      simp only [c, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt heig₀_nonneg]
    calc
      c * (hH.eigenvectorBasis i₀).ofLp i *
          ((starRingEnd ℂ) ((hH.eigenvectorBasis i₀).ofLp j) * (starRingEnd ℂ) c)
        = (hH.eigenvectorBasis i₀).ofLp i * (c * (starRingEnd ℂ) c) *
            (starRingEnd ℂ) ((hH.eigenvectorBasis i₀).ofLp j) := by
            ring
      _ = (hH.eigenvectorBasis i₀).ofLp i *
            ((Matrix.IsHermitian.eigenvalues hH i₀ : ℝ) : ℂ) *
            (starRingEnd ℂ) ((hH.eigenvectorBasis i₀).ofLp j) := by
            rw [hc_star]

/-- **Beamforming recovery from rank-1 SDR `(12)` solutions**: given binary cooperation decisions
`q` and rank-1 PSD matrices `W` satisfying the corrected SDR constraints `C1`, `C2`, `C4`, `C5`,
`C6`, `C10`, and `C11` with positive distances and active fronthaul rates (`∑_k q_{l,k} R_k^{min} >
0`), principal-eigenvector factorization yields a beamforming policy `pol` with `pol.coop = q`,
`liftBeamformer pol = W`, full satisfaction of `C1`–`C6`, and matching weighted transmit power.
(Establishing that optimal solutions of the relaxed SDP obtained by dropping `C11` always satisfy
`rank = 1`, cited in the source to `[18, Theorem 1]`, is out of scope.) -/
theorem sdr_policy_recovery {dim : NetworkDimensions} (ch : ChannelParams dim)
    (pwr : PowerCostParams dim) (qos : QoSParams dim) (traj : Trajectory dim)
    (q : Fin dim.numUavs → Fin dim.numUsers → ℝ) (W : SDRMatrixVars dim)
    (hdistD : ∀ l k t, 0 < ueDistance ch traj l k t)
    (hdistF : ∀ l t, 0 < bsDistance ch traj l t)
    (hrate : ∀ l, 0 < ∑ k : Fin dim.numUsers, q l k * qos.minRate k)
    (hq : ∀ l k, q l k = 0 ∨ q l k = 1)
    (hc1 : SatisfiesSDRC1 pwr W)
    (hc2 : SatisfiesSDRC2 pwr traj W)
    (hc4 : SatisfiesSDRC4 pwr q W)
    (hc5 : SatisfiesSDRC5Corrected ch qos traj W)
    (hc6 : SatisfiesSDRC6Corrected ch qos traj q W)
    (hc10 : SatisfiesSDRC10 W)
    (hc11 : SatisfiesSDRC11 W) :
    ∃ pol : BeamformingPolicy dim,
      pol.coop = q ∧
      liftBeamformer pol = W ∧
      SatisfiesC1 pwr pol ∧
      SatisfiesC2 pwr traj pol ∧
      SatisfiesC3 pol ∧
      SatisfiesC4 pwr pol ∧
      SatisfiesC5 ch qos traj pol ∧
      SatisfiesC6 ch qos traj pol ∧
      totalWeightedPower pwr traj pol =
        sdrTotalWeightedPower pwr W +
          ∑ t : Fin dim.numSlots, ∑ l : Fin dim.numUavs,
            pwr.uavWeight l * navigationPower pwr traj l t := by
  have hf : ∀ l t, ∃ w : EuclideanSpace ℂ (Fin dim.bsAntennas),
      w ≠ 0 ∧ liftVecToHermitian w = W.fronthaulMat l t :=
    fun l t ↦ exists_vec_of_posSemidef_rank_one (hc10.1 l t) (hc11.1 l t)
  have hd : ∀ l k t, ∃ w : EuclideanSpace ℂ (Fin dim.uavAntennas),
      w ≠ 0 ∧ liftVecToHermitian w = W.dataMat l k t :=
    fun l k t ↦ exists_vec_of_posSemidef_rank_one (hc10.2 l k t) (hc11.2 l k t)
  let pol : BeamformingPolicy dim :=
    { dataBeam := fun l k t ↦ (hd l k t).choose
      fronthaulBeam := fun l t ↦ (hf l t).choose
      coop := q }
  have hlift : liftBeamformer pol = W := by
    cases W
    dsimp [liftBeamformer]
    congr 1
    · funext l t; exact (hf l t).choose_spec.2
    · funext l k t; exact (hd l k t).choose_spec.2
  have hwF : ∀ l t, pol.fronthaulBeam l t ≠ 0 := fun l t ↦ (hf l t).choose_spec.1
  have hwD : ∀ l k t, pol.dataBeam l k t ≠ 0 := fun l k t ↦ (hd l k t).choose_spec.1
  have hc3 : SatisfiesC3 pol := (satisfiesC3_iff pol).mpr ((isBinaryCooperation_iff pol).mpr hq)
  have hsdr := (beamforming_lift_satisfies_sdr ch pwr qos traj pol hdistD hdistF hrate hwF hwD).mpr
  have hc_conj :
      SatisfiesC1 pwr pol ∧ SatisfiesC2 pwr traj pol ∧ SatisfiesC4 pwr pol ∧
        SatisfiesC5 ch qos traj pol ∧ SatisfiesC6 ch qos traj pol := by
    apply hsdr
    rw [hlift]
    exact ⟨hc1, hc2, hc4, hc5, hc6, hc10, hc11⟩
  refine ⟨pol, rfl, hlift, hc_conj.1, hc_conj.2.1, hc3, hc_conj.2.2.1, hc_conj.2.2.2.1,
    hc_conj.2.2.2.2, ?_⟩
  rw [totalWeightedPower_eq_sdrTotalWeightedPower_add_nav, hlift]

/-! ### Path-Loss Denominator Scaling in SDR `(12)` -/

/-- Printed SDR `C5` formula in eq. `(12)` (line 664), which divides by `A_{l,k} d_{l,k,t}^α`
instead of `A_{l,k}^{-1} d_{l,k,t}^α`. -/
noncomputable def SatisfiesSDRC5Printed {dim : NetworkDimensions} (ch : ChannelParams dim)
    (qos : QoSParams dim) (traj : Trajectory dim) (W : SDRMatrixVars dim) : Prop :=
  ∀ k t,
    ch.userNoiseVar k ≤
      ∑ l : Fin dim.numUavs,
        Complex.re (Matrix.trace
          ((sinrMarginFactor qos k • W.dataMat l k t -
              ∑ j : Fin dim.numUsers, W.dataMat l j t) *
            liftVecToHermitian (ch.dataFading l k))) /
          (ch.dataGain l k * ueDistance ch traj l k t ^ ch.dataExponent l k)

/-- **Counterexample to printed SDR `(12)` path-loss scaling**: when `A_{l,k} = 10`
(so `A_{l,k} ≠ A_{l,k}^{-1}`), a rank-1 beamforming policy satisfying the true SINR constraint
`SatisfiesC5` fails the printed SDR inequality `SatisfiesSDRC5Printed` in eq. `(12)`. -/
theorem counterexample_sdr_eq12_inconsistent_with_c5 :
    ∃ (dim : NetworkDimensions) (ch : ChannelParams dim) (qos : QoSParams dim)
      (traj : Trajectory dim) (pol : BeamformingPolicy dim),
      SatisfiesC5 ch qos traj pol ∧
      ¬ SatisfiesSDRC5Printed ch qos traj (liftBeamformer pol) := by
  let dim : NetworkDimensions :=
    { numUavs := 1, numUsers := 1, bsAntennas := 1, uavAntennas := 1, numSlots := 1
      numUavs_pos := zero_lt_one, numUsers_pos := zero_lt_one
      uavAntennas_pos := zero_lt_one, numSlots_pos := zero_lt_one
      bsAntennas_ge_numUavs := le_rfl, totalUavAntennas_ge_numUsers := le_rfl }
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
  let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let c1 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  let ch : ChannelParams dim :=
    { uePos := fun _ ↦ e0, bsPos := e0
      dataGain := fun _ _ ↦ 10, dataExponent := fun _ _ ↦ 1, dataFading := fun _ _ ↦ c1
      fronthaulGain := fun _ ↦ 1, fronthaulExponent := fun _ ↦ 1, fronthaulFading := fun _ ↦ 0
      userNoiseVar := fun _ ↦ 1, fronthaulNoiseVar := fun _ ↦ 1
      dataGain_pos := fun _ _ ↦ by norm_num, dataExponent_pos := fun _ _ ↦ zero_lt_one
      fronthaulGain_pos := fun _ ↦ zero_lt_one, fronthaulExponent_pos := fun _ ↦ zero_lt_one
      userNoiseVar_pos := fun _ ↦ zero_lt_one, fronthaulNoiseVar_pos := fun _ ↦ zero_lt_one }
  let qos : QoSParams dim := { minSinr := fun _ ↦ 1, minSinr_pos := fun _ ↦ zero_lt_one }
  let traj : Trajectory dim := { initPos := fun _ ↦ e1, pos := fun _ _ ↦ e1 }
  let pol : BeamformingPolicy dim :=
    { dataBeam := fun _ _ _ ↦ c1, fronthaulBeam := fun _ _ ↦ 0, coop := fun _ _ ↦ 1 }
  have hdist : ueDistance ch traj 0 0 0 = 1 := by
    rw [ueDistance_def]
    have hsq : ‖e1 - e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e1, e0, Fin.sum_univ_three]
    have hnonneg : 0 ≤ ‖e1 - e0‖ := norm_nonneg _
    nlinarith
  have hinner : ‖⟪c1, c1⟫_ℂ‖ ^ 2 = 1 := by
    have h : ⟪c1, c1⟫_ℂ = 1 := by
      rw [PiLp.inner_apply]
      simp [c1]
    rw [h]
    norm_num
  refine ⟨dim, ch, qos, traj, pol, ?_, ?_⟩
  · rw [satisfiesC5_iff]
    dsimp only [dim]
    intro (k : Fin 1) (t : Fin 1)
    fin_cases k; fin_cases t
    simp only [Fin.zero_eta]
    rw [dataSinr_def]
    simp only [dataLinkPower_def, hdist, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Finset.erase_singleton, Finset.sum_empty]
    change (1 : ℝ) ≤ (10 * ‖⟪c1, c1⟫_ℂ‖ ^ 2 / (1 : ℝ) ^ (1 : ℝ)) / (1 + 0)
    rw [hinner]
    norm_num
  · intro hprint
    have h0 := hprint 0 0
    have htr :
        Complex.re (Matrix.trace
          ((sinrMarginFactor qos 0 • (liftBeamformer pol).dataMat 0 0 0 -
              ∑ j : Fin 1, (liftBeamformer pol).dataMat 0 j 0) *
            liftVecToHermitian (ch.dataFading 0 0))) =
        (sinrMarginFactor qos 0 - 1) * ‖⟪c1, c1⟫_ℂ‖ ^ 2 := by
      have hexp :
          (sinrMarginFactor qos 0 • (liftBeamformer pol).dataMat 0 0 0 -
              ∑ j : Fin 1, (liftBeamformer pol).dataMat 0 j 0) *
            liftVecToHermitian (ch.dataFading 0 0) =
          ((sinrMarginFactor qos 0 - 1 : ℝ) : ℂ) •
            ((liftBeamformer pol).dataMat 0 0 0 * liftVecToHermitian (ch.dataFading 0 0)) := by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        ext i j
        simp [Complex.ofReal_sub, sub_mul]
      rw [hexp, Matrix.trace_smul]
      simp only [liftBeamformer, trace_liftVecToHermitian_mul_outer, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h0 htr
    rw [htr, hdist, sinrMarginFactor_def, hinner] at h0
    change (1 : ℝ) ≤ ((1 + (1 : ℝ)⁻¹ - 1) * 1) / (10 * (1 : ℝ) ^ (1 : ℝ)) at h0
    norm_num at h0

/-! ### End-to-End Non-Vacuity on a Genuine Multi-UAV Cooperative Network -/

/-- **Non-vacuity of joint optimization problem `(6)`**: There exists a concrete, non-degenerate
`L = 2, K = 2, N = 2, M = 2, T = 2` multi-UAV cooperative aerial network with distinct UAV
positions (`d^{min} = 1 > 0`), distinct ground users, positive propulsion and communication power
weights, positive minimum user rates `R_k^{min} = 1`, nonzero complex beamforming vectors, and
active multi-UAV cooperation (`q_{l,k} = 1`) that satisfies all joint constraints `C1`–`C9`
simultaneously (`IsJointlyFeasible`). -/
theorem exists_jointly_feasible_multi_uav_network :
    ∃ (dim : NetworkDimensions) (ch : ChannelParams dim) (pwr : PowerCostParams dim)
      (qos : QoSParams dim) (nav : NavLimits)
      (traj : Trajectory dim) (pol : BeamformingPolicy dim),
      dim.numUavs = 2 ∧
      dim.numUsers = 2 ∧
      (∀ l k, pol.coop l k = 1) ∧
      (∀ l k t, pol.dataBeam l k t ≠ 0) ∧
      (∀ l t, pol.fronthaulBeam l t ≠ 0) ∧
      IsJointlyFeasible ch pwr qos nav traj pol := by
  let dim : NetworkDimensions :=
    { numUavs := 2, numUsers := 2, bsAntennas := 2, uavAntennas := 2, numSlots := 2
      numUavs_pos := by norm_num, numUsers_pos := by norm_num
      uavAntennas_pos := by norm_num, numSlots_pos := by norm_num
      bsAntennas_ge_numUavs := le_rfl, totalUavAntennas_ge_numUsers := by norm_num }
  let u0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
  let u1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let p0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let p1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
  let b0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let ch : ChannelParams dim :=
    { uePos := fun k ↦ if k = 0 then u0 else u1
      bsPos := u0
      dataGain := fun _ _ ↦ 1
      dataExponent := fun _ _ ↦ 2
      dataFading := fun _ k ↦ if k = 0 then b0 else b1
      fronthaulGain := fun _ ↦ 2
      fronthaulExponent := fun _ ↦ 2
      fronthaulFading := fun l ↦
        Matrix.of fun i j : Fin 2 ↦ if i = l ∧ j = 0 then (1 : ℂ) else 0
      userNoiseVar := fun _ ↦ 1
      fronthaulNoiseVar := fun _ ↦ 1
      dataGain_pos := fun _ _ ↦ zero_lt_one
      dataExponent_pos := fun _ _ ↦ by norm_num
      fronthaulGain_pos := fun _ ↦ by norm_num
      fronthaulExponent_pos := fun _ ↦ by norm_num
      userNoiseVar_pos := fun _ ↦ zero_lt_one
      fronthaulNoiseVar_pos := fun _ ↦ zero_lt_one }
  let pwr : PowerCostParams dim :=
    { bsMaxPower := 100
      uavMaxPower := fun _ ↦ 100
      hoverPower := 1
      movePowerCoeff := 1
      uavWeight := fun _ ↦ 1 / 4
      bsMaxPower_pos := by norm_num
      uavMaxPower_pos := fun _ ↦ by norm_num
      hoverPower_nonneg := zero_le_one
      movePowerCoeff_nonneg := zero_le_one
      uavWeight_nonneg := fun _ ↦ by norm_num
      sum_uavWeight_le_one := by simp; norm_num }
  let qos : QoSParams dim := { minSinr := fun _ ↦ 1, minSinr_pos := fun _ ↦ zero_lt_one }
  let nav : NavLimits :=
    { maxStepDist := 10
      minSepDist := 1
      navMin := u0
      navMax := p1
      maxStepDist_nonneg := by norm_num
      minSepDist_nonneg := zero_le_one
      navMin_le_navMax := fun c ↦ by fin_cases c <;> simp [u0, p1] }
  let traj : Trajectory dim :=
    { initPos := fun l ↦ if l = 0 then p0 else p1
      pos := fun l _ ↦ if l = 0 then p0 else p1 }
  let pol : BeamformingPolicy dim :=
    { dataBeam := fun _ k _ ↦ if k = 0 then b0 else b1
      fronthaulBeam := fun l _ ↦ if l = 0 then b0 else b1
      coop := fun _ _ ↦ 1 }
  have hb0_norm : ‖b0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [b0, Fin.sum_univ_two]
  have hb1_norm : ‖b1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [b1, Fin.sum_univ_two]
  have hb0_ne : b0 ≠ 0 := by
    intro h; have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [b0] at h0
  have hb1_ne : b1 ≠ 0 := by
    intro h; have h1 := congrFun (congrArg WithLp.ofLp h) 1; simp [b1] at h1
  have hinner00 : ‖⟪b0, b0⟫_ℂ‖ ^ 2 = 1 := by
    have h : ⟪b0, b0⟫_ℂ = 1 := by rw [PiLp.inner_apply]; simp [b0, Fin.sum_univ_two]
    rw [h]; norm_num
  have hinner11 : ‖⟪b1, b1⟫_ℂ‖ ^ 2 = 1 := by
    have h : ⟪b1, b1⟫_ℂ = 1 := by rw [PiLp.inner_apply]; simp [b1, Fin.sum_univ_two]
    rw [h]; norm_num
  have hinner01 : ‖⟪b0, b1⟫_ℂ‖ ^ 2 = 0 := by
    have h : ⟪b0, b1⟫_ℂ = 0 := by rw [PiLp.inner_apply]; simp [b0, b1, Fin.sum_univ_two]
    rw [h]; norm_num
  have hinner10 : ‖⟪b1, b0⟫_ℂ‖ ^ 2 = 0 := by
    have h : ⟪b1, b0⟫_ℂ = 0 := by rw [PiLp.inner_apply]; simp [b0, b1, Fin.sum_univ_two]
    rw [h]; norm_num
  have hp0u0 : ‖p0 - u0‖ = 1 := by
    have hsq : ‖p0 - u0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [p0, u0, Fin.sum_univ_three]
    have hn : 0 ≤ ‖p0 - u0‖ := norm_nonneg _
    nlinarith
  have hp1u1 : ‖p1 - u1‖ = 1 := by
    have hsq : ‖p1 - u1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [p1, u1, Fin.sum_univ_three]
    have hn : 0 ≤ ‖p1 - u1‖ := norm_nonneg _
    nlinarith
  have hp0u1 : ‖p0 - u1‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [p0, u1, Fin.sum_univ_three]; norm_num
  have hp1u0 : ‖p1 - u0‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [p1, u0, Fin.sum_univ_three]; norm_num
  have hp0p1 : ‖p0 - p1‖ = 1 := by
    have hsq : ‖p0 - p1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [p0, p1, Fin.sum_univ_three]
    have hn : 0 ≤ ‖p0 - p1‖ := norm_nonneg _
    nlinarith
  have hp1p0 : ‖p1 - p0‖ = 1 := by
    rw [norm_sub_rev]; exact hp0p1
  have hprev : ∀ l t, prevUavPos traj l t = if l = 0 then p0 else p1 := by
    intro l t
    fin_cases t
    · rw [prevUavPos_zero]
    · rw [prevUavPos_succ]
  have hnav : ∀ l t, navigationPower pwr traj l t = 1 := by
    intro l t
    rw [navigationPower_def, hprev l t]
    simp [traj, pwr]
  have hfh_norm : ∀ l j : Fin 2,
      ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j 0).ofLp)‖ ^ 2 =
        if l = j then 1 else 0 := by
    intro l j
    rw [EuclideanSpace.norm_sq_eq]
    dsimp only [dim]
    fin_cases l <;> fin_cases j <;>
      simp [ch, pol, b0, b1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨dim, ch, pwr, qos, nav, traj, pol, rfl, rfl, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · intro l k _
    fin_cases k <;> simp [pol, hb0_ne, hb1_ne]
  · intro l _
    fin_cases l <;> simp [pol, hb0_ne, hb1_ne]
  · rw [isJointlyFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- C1
      rw [satisfiesC1_iff]
      dsimp only [dim]
      intro (t : Fin 2)
      simp only [pol, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, hb0_norm, hb1_norm,
        pwr]
      norm_num
    · -- C2
      rw [satisfiesC2_iff]
      dsimp only [dim]
      intro (l : Fin 2) (t : Fin 2)
      rw [hnav]
      simp only [pol, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, hb0_norm, hb1_norm,
        pwr]
      norm_num
    · -- C3
      rw [satisfiesC3_iff, isBinaryCooperation_iff]
      intro _ _; exact Or.inr rfl
    · -- C4
      rw [c4_iff_forall_norm_sq_le]
      dsimp only [dim]
      intro (l : Fin 2) (k : Fin 2) (t : Fin 2)
      fin_cases l <;> fin_cases k <;>
        simp [pol, hb0_norm, hb1_norm, pwr]
    · -- C5
      rw [satisfiesC5_iff]
      dsimp only [dim]
      intro (k : Fin 2) (t : Fin 2)
      rw [dataSinr_def]
      simp only [dataLinkPower_def, ueDistance_def]
      have hrate1 : qos.minSinr k = 1 := rfl
      rw [hrate1]
      fin_cases k <;> fin_cases t
      · have her0 : Finset.univ.erase (⟨0, by decide⟩ : Fin 2) = {⟨1, by decide⟩} := by decide
        rw [her0]
        simp only [ch, pol, traj, Fin.sum_univ_two, Finset.sum_singleton, Fin.isValue,
          ↓reduceIte, one_ne_zero]
        simp [hb0_norm, hinner01, hp0u0, hp1u0]
      · have her0 : Finset.univ.erase (⟨0, by decide⟩ : Fin 2) = {⟨1, by decide⟩} := by decide
        rw [her0]
        simp only [ch, pol, traj, Fin.sum_univ_two, Finset.sum_singleton, Fin.isValue,
          ↓reduceIte, one_ne_zero]
        simp [hb0_norm, hinner01, hp0u0, hp1u0]
      · have her1 : Finset.univ.erase (⟨1, by decide⟩ : Fin 2) = {⟨0, by decide⟩} := by decide
        rw [her1]
        simp only [ch, pol, traj, Fin.sum_univ_two, Finset.sum_singleton, Fin.isValue,
          ↓reduceIte, one_ne_zero]
        simp [hb1_norm, hinner10, hp0u1, hp1u1]
      · have her1 : Finset.univ.erase (⟨1, by decide⟩ : Fin 2) = {⟨0, by decide⟩} := by decide
        rw [her1]
        simp only [ch, pol, traj, Fin.sum_univ_two, Finset.sum_singleton, Fin.isValue,
          ↓reduceIte, one_ne_zero]
        simp [hb1_norm, hinner10, hp0u1, hp1u1]
    · -- C6
      rw [satisfiesC6_iff]
      dsimp only [dim]
      intro (l : Fin 2) (t : Fin 2)
      rw [fronthaulSinr_def]
      simp only [fronthaulLinkPower_def, bsDistance_def]
      have hsumR : ∑ k : Fin 2, pol.coop l k * qos.minRate k = 1 := by
        simp only [pol, QoSParams.minRate_def, qos, Fin.sum_univ_two, one_mul]
        norm_num [Real.logb_self_eq_one]
      rw [hsumR]
      have hbeam_eq : ∀ j : Fin 2, pol.fronthaulBeam j t = pol.fronthaulBeam j 0 := fun _ ↦ rfl
      simp only [hbeam_eq, hfh_norm]
      fin_cases l
      · have her0 : Finset.univ.erase (⟨0, by decide⟩ : Fin 2) = {⟨1, by decide⟩} := by decide
        rw [her0]
        simp only [ch, traj, Finset.sum_singleton, Fin.isValue, ↓reduceIte]
        simp [hp0u0]
      · have her1 : Finset.univ.erase (⟨1, by decide⟩ : Fin 2) = {⟨0, by decide⟩} := by decide
        rw [her1]
        simp only [ch, traj, Finset.sum_singleton, Fin.isValue, ↓reduceIte]
        simp [hp1u0]
        norm_num
    · -- C7
      rw [satisfiesC7_iff]
      intro l t
      rw [hprev l t]
      simp [traj, nav]
    · -- C8
      rw [satisfiesC8_iff]
      dsimp only [dim]
      intro (l₁ : Fin 2) (l₂ : Fin 2) (t : Fin 2) hne
      fin_cases l₁ <;> fin_cases l₂
      · exact absurd rfl hne
      · simp [traj, nav, hp0p1]
      · simp [traj, nav, hp1p0]
      · exact absurd rfl hne
    · -- C9
      rw [satisfiesC9_iff]
      dsimp only [dim]
      intro (l : Fin 2) (t : Fin 2) c
      fin_cases l <;> fin_cases c <;> simp [traj, nav, u0, p0, p1]

end Papers.arxiv_2001_11255
