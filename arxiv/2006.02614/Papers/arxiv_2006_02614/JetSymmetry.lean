module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achilles D. Speliotopoulos, "Constrained
   Dynamics: Generalized Lie Symmetries, Singular Lagrangians, and the Passage to Hamiltonian
   Mechanics", arXiv:2006.02614 (v1), https://arxiv.org/abs/2006.02614, DOI:
   https://doi.org/10.1088/2399-6528/ab923c. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_02614.PhaseSpaceDefs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Generalized Lie Symmetries on Jet Space and Projection to the Lagrange Kernel
Second-order Euler–Lagrange jet operators, solution orbits, coordinate-free variational
prolongation identities, time-modulated local gauge symmetries, and the projected jet-symmetry
bundle `K` identified with `ker Ω_L`, under standard Lean axioms.
## Main declarations
- **Jet operator & orbits**: `eulerLagrangeJetOp`, `IsEulerLagrangeTrajectoryOn`,
  `eulerLagrangeOrbit`, `accel_sub_mem_hessianKer`,
  `mem_firstOrderConstraintSet_of_eulerLagrangeJetOp_eq_zero`.
- **Prolongation & local gauge symmetries**: `jetTotalDeriv`,
  `hasDerivAt_eulerLagrangeJetOp_variation`, `fderiv_eulerLagrangeJetOp_of_accelSection`,
  `freeSingularLagrangian`, `linearCoupledAlmostRegularLagrangian`, `repaired_lemma_GS`,
  `localGauge_variation_iff`.
- **Projected bundle `K` & Section III.C**: `fst_lieBracket_prolongation`, `jetProjectedSymmetry`,
  `jetProjectedSymmetry_eq_omegaLKer`, `lieBracket_mem_jetProjectedSymmetry`,
  `finrank_jetProjectedSymmetry_eq_two_mul_iff`, `secondClassAlmostRegularLagrangian`.
## Source correspondence
Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`), Section II
(`\label{&L-Sym}`–`\label{e}`, lines 355–556) and Section III.C (`\label{A-Proj}`,
lines 1060–1092).
## Formalization notes
Two claims require qualification (`Papers/arxiv-2006.02614/README.md`): (1) unmodulated Lemma 1
(`\label{GS}`, `\label{sol}`) fails on `freeSingularLagrangian` and
`linearCoupledAlmostRegularLagrangian`, repaired by `repaired_lemma_GS` and
`localGauge_variation_iff`; (2) `dim K = 2 N₀` holds iff `reducedForceBilin L u = 0`
(`finrank_jetProjectedSymmetry_eq_two_mul_iff`; see `secondClassAlmostRegularLagrangian`).
-/

public section
namespace Papers.arxiv_2006_02614
open Filter Set TauCeti ContinuousLinearMap
open scoped Topology ContDiff

/-! ### 1. Euler–Lagrange jet operator, trajectory orbits, and first-order constraints -/
section EulerLagrangeJet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Second-order Euler–Lagrange jet operator `Δ(u, a) = Ψ(u) + M(u) a` (`\label{delta}`). -/
noncomputable def eulerLagrangeJetOp (L : E × E → ℝ) (u : E × E) (a : E) : StrongDual ℝ E :=
  solvfForceForm L u + lagrangianHessian L u a
theorem eulerLagrangeJetOp_def (L : E × E → ℝ) (u : E × E) (a : E) :
    eulerLagrangeJetOp L u a = solvfForceForm L u + lagrangianHessian L u a := by rfl
@[simp, grind =] theorem eulerLagrangeJetOp_apply (L : E × E → ℝ) (u : E × E) (a w : E) :
    eulerLagrangeJetOp L u a w = solvfForceForm L u w + lagrangianHessian L u a w := by
  rw [eulerLagrangeJetOp_def, add_apply]
/-- Classical Lagrange-derivative expansion `Δ(q, v, a) · w = N(v, w) + M(a, w) - ∂_q L · w`. -/
theorem eulerLagrangeJetOp_eq_lagrange_deriv {L : E × E → ℝ} {u : E × E}
    (hL : ContDiffAt ℝ 2 L u) (a w : E) : eulerLagrangeJetOp L u a w =
      lagrangianMixedDeriv L u u.2 w + lagrangianHessian L u a w -
        fderiv ℝ (fun q ↦ L (q, u.2)) u.1 w := by
  rw [eulerLagrangeJetOp_apply, solvfForceForm_apply, energy_posDeriv_add_force_eq hL w]; ring
/-- Second-order Euler–Lagrange trajectory predicate `Δ(q(t), q̇(t), q̈(t)) = 0` on `I`. -/
def IsEulerLagrangeTrajectoryOn (L : E × E → ℝ) (I : Set ℝ) (q : ℝ → E) : Prop :=
  ∀ t ∈ I, DifferentiableAt ℝ q t ∧ DifferentiableAt ℝ (deriv q) t ∧
    eulerLagrangeJetOp L (q t, deriv q t) (deriv (deriv q) t) = 0
theorem isEulerLagrangeTrajectoryOn_def (L : E × E → ℝ) (I : Set ℝ) (q : ℝ → E) :
    IsEulerLagrangeTrajectoryOn L I q = ∀ t ∈ I, DifferentiableAt ℝ q t ∧
      DifferentiableAt ℝ (deriv q) t ∧
      eulerLagrangeJetOp L (q t, deriv q t) (deriv (deriv q) t) = 0 := by rfl
@[simp, grind =] theorem isEulerLagrangeTrajectoryOn_iff {L : E × E → ℝ} {I : Set ℝ} {q : ℝ → E} :
    IsEulerLagrangeTrajectoryOn L I q ↔ ∀ t ∈ I, DifferentiableAt ℝ q t ∧
      DifferentiableAt ℝ (deriv q) t ∧
      eulerLagrangeJetOp L (q t, deriv q t) (deriv (deriv q) t) = 0 := Iff.rfl
/-- Solution orbit `O(u₀)` of Euler–Lagrange trajectories sharing initial state `u₀` at `t₀`. -/
def eulerLagrangeOrbit (L : E × E → ℝ) (I : Set ℝ) (t₀ : ℝ) (u₀ : E × E) : Set (ℝ → E) :=
  {q | IsEulerLagrangeTrajectoryOn L I q ∧ (q t₀, deriv q t₀) = u₀}
theorem eulerLagrangeOrbit_def (L : E × E → ℝ) (I : Set ℝ) (t₀ : ℝ) (u₀ : E × E) :
    eulerLagrangeOrbit L I t₀ u₀ =
      {q | IsEulerLagrangeTrajectoryOn L I q ∧ (q t₀, deriv q t₀) = u₀} := by rfl
@[simp, grind =] theorem mem_eulerLagrangeOrbit_iff {L : E × E → ℝ} {I : Set ℝ} {t₀ : ℝ}
    {u₀ : E × E} {q : ℝ → E} : q ∈ eulerLagrangeOrbit L I t₀ u₀ ↔
      IsEulerLagrangeTrajectoryOn L I q ∧ (q t₀, deriv q t₀) = u₀ := Iff.rfl
/-- Orbit trajectories share initial acceleration up to `hessianKer L u₀` (lines 415–419). -/
theorem accel_sub_mem_hessianKer {L : E × E → ℝ} {I : Set ℝ} {t₀ : ℝ} {u₀ : E × E} {q Q : ℝ → E}
    (hq : q ∈ eulerLagrangeOrbit L I t₀ u₀) (hQ : Q ∈ eulerLagrangeOrbit L I t₀ u₀)
    (ht₀ : t₀ ∈ I) : deriv (deriv Q) t₀ - deriv (deriv q) t₀ ∈ hessianKer L u₀ := by
  have hq0 := (hq.1 t₀ ht₀).2.2; have hQ0 := (hQ.1 t₀ ht₀).2.2
  rw [hq.2, eulerLagrangeJetOp_def] at hq0; rw [hQ.2, eulerLagrangeJetOp_def] at hQ0
  rw [mem_hessianKer_iff, map_sub]; refine ContinuousLinearMap.ext fun w ↦ ?_
  have h1 := congr_arg (· w) hq0; have h2 := congr_arg (· w) hQ0
  simp only [add_apply, sub_apply, zero_apply] at h1 h2 ⊢; linarith
/-- Vanishing of `eulerLagrangeJetOp` forces `u ∈ firstOrderConstraintSet L U` (`\label{e}`). -/
theorem mem_firstOrderConstraintSet_of_eulerLagrangeJetOp_eq_zero {L : E × E → ℝ}
    {U : Set (E × E)} {u : E × E} {a : E} (hu : u ∈ U) (hL : ContDiffAt ℝ 2 L u)
    (hΔ : eulerLagrangeJetOp L u a = 0) : u ∈ firstOrderConstraintSet L U := by
  refine mem_firstOrderConstraintSet_iff.mpr ⟨hu, fun c hc ↦ ?_⟩
  have h0 : eulerLagrangeJetOp L u a c = 0 := by rw [hΔ]; rfl
  rwa [eulerLagrangeJetOp_apply, lagrangianHessian_symm hL a c, mem_hessianKer_iff.mp hc,
    zero_apply, add_zero] at h0
/-- Every Euler–Lagrange trajectory lies on `firstOrderConstraintSet L U` inside `U`. -/
theorem trajectory_mem_firstOrderConstraintSet {L : E × E → ℝ} {U : Set (E × E)} {I : Set ℝ}
    {q : ℝ → E} {t : ℝ} (hq : IsEulerLagrangeTrajectoryOn L I q) (ht : t ∈ I)
    (hu : (q t, deriv q t) ∈ U) (hL : ContDiffAt ℝ 2 L (q t, deriv q t)) :
    (q t, deriv q t) ∈ firstOrderConstraintSet L U :=
  mem_firstOrderConstraintSet_of_eulerLagrangeJetOp_eq_zero hu hL (hq t ht).2.2
end EulerLagrangeJet

/-! ### 2. Total time derivative and coordinate-free variational prolongation identity -/
section VariationalProlongation
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Total time derivative `(d/dt) ρ(u, a) = dρ_u(u.2, a)` along a second-order jet `(u, a)`. -/
noncomputable def jetTotalDeriv (ρ : E × E → F) (u : E × E) (a : E) : F := fderiv ℝ ρ u (u.2, a)
theorem jetTotalDeriv_def (ρ : E × E → F) (u : E × E) (a : E) :
    jetTotalDeriv ρ u a = fderiv ℝ ρ u (u.2, a) := by rfl
/-- Chain rule identifying the time derivative of `s ↦ ρ(q s, v s)` with `jetTotalDeriv`. -/
theorem hasDerivAt_comp_trajectory {ρ : E × E → F} {q v a : ℝ → E} {t : ℝ}
    (hρ : DifferentiableAt ℝ ρ (q t, v t)) (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (a t) t) :
    HasDerivAt (fun s ↦ ρ (q s, v s)) (jetTotalDeriv ρ (q t, v t) (a t)) t :=
  hρ.hasFDerivAt.comp_hasDerivAt t (hq.prodMk hv)
private theorem sndFDeriv_L_mixed_hessian {L : E × E → ℝ} {x : E × E} (hx : ContDiffAt ℝ 2 L x)
    (δq δv w : E) : lagrangianMixedDeriv L x δq w + lagrangianHessian L x δv w =
      fderiv ℝ (fderiv ℝ L) x (δq, δv) (0, w) := by
  let projR : StrongDual ℝ (E × E) →L[ℝ] StrongDual ℝ E := (compL ℝ E (E × E) ℝ).flip (inr ℝ E E)
  have hev : (fun y : E × E ↦ (linearLegendreMap L y).2) =ᶠ[𝓝 x]
      fun y ↦ projR (fderiv ℝ L y) := by
    filter_upwards [hx.eventually (by simp)] with y hy
    have hy1 : DifferentiableAt ℝ L (y.1, y.2) := Prod.eta y ▸ hy.differentiableAt two_ne_zero
    rw [linearLegendreMap_snd, fderiv_slice_right hy1, Prod.eta]; rfl
  have hdL' := (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 := (projR.hasFDerivAt.comp x hdL'.hasFDerivAt).congr_of_eventuallyEq hev
  exact congr_arg (fun T : E × E →L[ℝ] StrongDual ℝ E ↦ T (δq, δv) w)
    ((hasFDerivAt_linearLegendreMap hx).snd.unique h1)
private theorem eulerLagrangeJetOp_eq_sndFDeriv {L : E × E → ℝ} {x : E × E}
    (hx : ContDiffAt ℝ 2 L x) (a w : E) : eulerLagrangeJetOp L x a w =
      fderiv ℝ (fderiv ℝ L) x (x.2, a) (0, w) - fderiv ℝ L x (w, 0) := by
  have hx1 : DifferentiableAt ℝ L (x.1, x.2) := Prod.eta x ▸ hx.differentiableAt two_ne_zero
  rw [eulerLagrangeJetOp_eq_lagrange_deriv hx a w, sndFDeriv_L_mixed_hessian hx x.2 a w,
    fderiv_slice_left hx1, Prod.eta]; rfl
private theorem force_add_hessian_eq_sndFDeriv {L : E × E → ℝ} {x : E × E}
    (hx : ContDiffAt ℝ 2 L x) (w r r' : E) :
    lagrangianForceBilin L x w r + lagrangianHessian L x r' w =
      fderiv ℝ (fderiv ℝ L) x (r, r') (0, w) - fderiv ℝ (fderiv ℝ L) x (w, 0) (0, r) := by
  have h1 := sndFDeriv_L_mixed_hessian hx r r' w; have h2 := sndFDeriv_L_mixed_hessian hx w 0 r
  rw [map_zero, zero_apply, add_zero] at h2; rw [lagrangianForceBilin_apply]; linarith
private theorem hasDerivAt_force_add_hessian_gen {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    (hL : ContDiffOn ℝ 3 L U) {q v a η η' ξ ξ' : ℝ → E} {t : ℝ} (hu : (q t, v t) ∈ U)
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v (a t) t) (hη : HasDerivAt η (η' t) t)
    (hξ : HasDerivAt ξ (ξ' t) t) (w : E) : HasDerivAt
      (fun s ↦ lagrangianForceBilin L (q s, v s) w (η s) + lagrangianHessian L (q s, v s) (ξ s) w)
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ L)) (q t, v t) (v t, a t) (η t, ξ t) (0, w) +
          fderiv ℝ (fderiv ℝ L) (q t, v t) (η' t, ξ' t) (0, w)) -
        (fderiv ℝ (fderiv ℝ (fderiv ℝ L)) (q t, v t) (v t, a t) (w, 0) (0, η t) +
          fderiv ℝ (fderiv ℝ L) (q t, v t) (w, 0) (0, η' t))) t := by
  let u := (q t, v t); have hL3 : ContDiffAt ℝ 3 L u := hL.contDiffAt (hU.mem_nhds hu)
  have hL2_ev := (hL3.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)
  have hzu : HasDerivAt (fun s ↦ (q s, v s)) (v t, a t) t := hq.prodMk hv
  have hdH₂ := ((hL3.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hR : HasDerivAt (fun s ↦ (η s, ξ s)) (η' t, ξ' t) t := hη.prodMk hξ
  have h0η : HasDerivAt (fun s ↦ ((0 : E), η s)) (0, η' t) t :=
    (hasDerivAt_const t (0 : E)).prodMk hη
  have hH₂_t := HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ (fderiv ℝ L))
    (f := fun s ↦ (q s, v s)) t hdH₂.hasFDerivAt hzu
  have hterm1 := (ContinuousLinearMap.apply ℝ ℝ ((0 : E), w)).hasFDerivAt.comp_hasDerivAt t
    (hH₂_t.clm_apply hR)
  have hterm2 := ((ContinuousLinearMap.apply ℝ (StrongDual ℝ (E × E))
    (w, (0 : E))).hasFDerivAt.comp_hasDerivAt t hH₂_t).clm_apply h0η
  have hev : (fun s ↦ lagrangianForceBilin L (q s, v s) w (η s) +
      lagrangianHessian L (q s, v s) (ξ s) w) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ (fderiv ℝ L) (q s, v s) (η s, ξ s) (0, w) -
        fderiv ℝ (fderiv ℝ L) (q s, v s) (w, 0) (0, η s) := by
    filter_upwards [hzu.continuousAt.eventually hL2_ev] with s hs
    exact force_add_hessian_eq_sndFDeriv hs w (η s) (ξ s)
  exact ((hterm1.sub hterm2).congr_of_eventuallyEq hev).congr_deriv (by dsimp [u]; simp)
/-- Differentiability of `s ↦ F(q s, v s)(w, η s) + M(q s, v s)(η' s, w)` at `t`. -/
theorem differentiableAt_force_add_hessian {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    (hL : ContDiffOn ℝ 3 L U) {q v a η η' η'' : ℝ → E} {t : ℝ} (hu : (q t, v t) ∈ U)
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v (a t) t) (hη : HasDerivAt η (η' t) t)
    (hη' : HasDerivAt η' (η'' t) t) (w : E) : DifferentiableAt ℝ
      (fun s ↦ lagrangianForceBilin L (q s, v s) w (η s) +
        lagrangianHessian L (q s, v s) (η' s) w) t :=
  (hasDerivAt_force_add_hessian_gen hU hL hu hq hv hη hη' w).differentiableAt
/-- Coordinate-free variational prolongation identity for `eulerLagrangeJetOp` (`\label{e1}`). -/
theorem hasDerivAt_eulerLagrangeJetOp_variation {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    (hL : ContDiffOn ℝ 3 L U) {q v a η η' η'' : ℝ → E} {t : ℝ} (hu : (q t, v t) ∈ U)
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v (a t) t) (hη : HasDerivAt η (η' t) t)
    (hη' : HasDerivAt η' (η'' t) t) (w : E) : HasDerivAt
      (fun ε : ℝ ↦ eulerLagrangeJetOp L (q t + ε • η t, v t + ε • η' t) (a t + ε • η'' t) w)
      (fderiv ℝ (fun x ↦ eulerLagrangeJetOp L (x, v t) (a t) (η t)) (q t) w +
        deriv (fun s ↦ lagrangianForceBilin L (q s, v s) w (η s) +
          lagrangianHessian L (q s, v s) (η' s) w) t) 0 := by
  let u := (q t, v t); have hL3 : ContDiffAt ℝ 3 L u := hL.contDiffAt (hU.mem_nhds hu)
  have hL2 : ContDiffAt ℝ 2 L u := hL3.of_le (by norm_num)
  have hdH₁ := ((hL3.fderiv_right (m := 2) (by norm_num)).differentiableAt two_ne_zero).hasFDerivAt
  have hdH₂ := ((hL3.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let γ (ε : ℝ) : E × E := (q t + ε • η t, v t + ε • η' t)
  let α (ε : ℝ) : E × E := (v t + ε • η' t, a t + ε • η'' t)
  have hγ0 : γ 0 = u := by simp [γ, u]
  have hα0 : α 0 = (v t, a t) := by simp [α]
  have hγ : HasDerivAt γ (η t, η' t) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const ((η t, η' t) : E × E)).const_add u).congr_deriv (by simp)
  have hα : HasDerivAt α (η' t, η'' t) 0 := (((hasDerivAt_id (0 : ℝ)).smul_const
    ((η' t, η'' t) : E × E)).const_add (v t, a t)).congr_deriv (by simp)
  have hH₂_ε := HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ (fderiv ℝ L)) (f := γ) 0
    (hγ0 ▸ hdH₂.hasFDerivAt) hγ
  have hε1 : HasDerivAt (fun ε ↦ fderiv ℝ (fderiv ℝ L) (γ ε) (α ε) (0, w))
      (fderiv ℝ (fderiv ℝ L) u (η' t, η'' t) (0, w) +
        fderiv ℝ (fderiv ℝ (fderiv ℝ L)) u (η t, η' t) (v t, a t) (0, w)) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : E), w)).hasFDerivAt.comp_hasDerivAt 0
      (hH₂_ε.clm_apply hα)).congr_deriv (by dsimp; rw [hγ0, hα0, add_apply]; abel)
  have hH₁_ε := HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ L) (f := γ) 0 (hγ0 ▸ hdH₁) hγ
  have hε2 : HasDerivAt (fun ε ↦ fderiv ℝ L (γ ε) (w, 0))
      (fderiv ℝ (fderiv ℝ L) u (η t, η' t) (w, 0)) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (w, (0 : E))).hasFDerivAt.comp_hasDerivAt 0
      hH₁_ε).congr_deriv (by dsimp; rw [hγ0])
  have hev_ε : (fun ε ↦ eulerLagrangeJetOp L (γ ε) (a t + ε • η'' t) w) =ᶠ[𝓝 0]
      fun ε ↦ fderiv ℝ (fderiv ℝ L) (γ ε) (α ε) (0, w) - fderiv ℝ L (γ ε) (w, 0) := by
    filter_upwards [(hγ0 ▸ hγ.continuousAt.tendsto).eventually (hL2.eventually (by simp))] with ε
    exact fun hε ↦ eulerLagrangeJetOp_eq_sndFDeriv hε (a t + ε • η'' t) w
  have hinl : HasFDerivAt (fun x : E ↦ (x, v t)) (inl ℝ E E) (q t) :=
    (hasFDerivAt_id (q t)).prodMk (hasFDerivAt_const (v t) (q t))
  have hx1 := ((HasFDerivAt.comp (g := fderiv ℝ (fderiv ℝ L)) (f := fun x : E ↦ (x, v t)) (q t)
    hdH₂.hasFDerivAt hinl).clm_apply (hasFDerivAt_const (v t, a t) (q t))).clm_apply
    (hasFDerivAt_const ((0 : E), η t) (q t))
  have hx2 := (HasFDerivAt.comp (g := fderiv ℝ L) (f := fun x : E ↦ (x, v t)) (q t)
    hdH₁ hinl).clm_apply (hasFDerivAt_const (η t, (0 : E)) (q t))
  have hev_x : (fun x : E ↦ eulerLagrangeJetOp L (x, v t) (a t) (η t)) =ᶠ[𝓝 (q t)]
      fun x ↦ fderiv ℝ (fderiv ℝ L) (x, v t) (v t, a t) (0, η t) -
        fderiv ℝ L (x, v t) (η t, 0) := by
    filter_upwards [hinl.continuousAt.eventually (hL2.eventually (by simp))] with x hx
    exact eulerLagrangeJetOp_eq_sndFDeriv hx (a t) (η t)
  have hRHS1 : fderiv ℝ (fun x ↦ eulerLagrangeJetOp L (x, v t) (a t) (η t)) (q t) w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ L)) u (w, 0) (v t, a t) (0, η t) -
        fderiv ℝ (fderiv ℝ L) u (w, 0) (η t, 0) := by
    rw [((hx1.sub hx2).congr_of_eventuallyEq hev_x).fderiv]; simp
  have hRHS2 := (hasDerivAt_force_add_hessian_gen hU hL hu hq hv hη hη' w).deriv
  have hsymm2 := (hL2.isSymmSndFDerivAt (by simp)).eq (w, 0) (η t, η' t)
  have hsplit2 : fderiv ℝ (fderiv ℝ L) u (w, 0) (η t, 0) +
      fderiv ℝ (fderiv ℝ L) u (w, 0) (0, η' t) = fderiv ℝ (fderiv ℝ L) u (w, 0) (η t, η' t) := by
    rw [← map_add]; congr 1; ext <;> simp
  have hsymm3 := (hL3.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)
  have hs3a := congr_arg (· (0, η t)) (hsymm3.eq (w, 0) (v t, a t))
  have hs3b := congr_arg (· (0, w)) (hsymm3.eq (v t, a t) (η t, η' t))
  refine ((hε1.sub hε2).congr_of_eventuallyEq hev_ε).congr_deriv ?_
  rw [hRHS1, hRHS2, hs3a, hs3b]; linarith [hsplit2, hsymm2]
/-- Local acceleration-graph specialization recovering `-M(∂_q acc · w, η)` (`\label{e1}`). -/
theorem fderiv_eulerLagrangeJetOp_of_accelSection {L : E × E → ℝ} {acc : E × E → E}
    {q v a η : ℝ → E} {t : ℝ} (hL : ContDiffAt ℝ 2 L (q t, v t))
    (hacc_diff : DifferentiableAt ℝ acc (q t, v t)) (hacc_at : acc (q t, v t) = a t)
    (hacc_sol : ∀ᶠ x in 𝓝 (q t), eulerLagrangeJetOp L (x, v t) (acc (x, v t)) = 0) (w : E) :
    fderiv ℝ (fun x ↦ eulerLagrangeJetOp L (x, v t) (a t) (η t)) (q t) w =
      -lagrangianHessian L (q t, v t) (fderiv ℝ (fun x ↦ acc (x, v t)) (q t) w) (η t) := by
  have hH₂_cont : ContinuousAt (fderiv ℝ (fderiv ℝ L)) (q t, v t) :=
    ((hL.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  let A (x : E) : E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (η t)).comp
    (lagrangianHessian L (x, v t))
  have hinl : ContinuousAt (fun x : E ↦ (x, v t)) (q t) :=
    continuousAt_id.prodMk continuousAt_const
  have hA_eq : A =ᶠ[𝓝 (q t)] fun x ↦ ((ContinuousLinearMap.apply ℝ ℝ ((0 : E), η t)).comp
      (fderiv ℝ (fderiv ℝ L) (x, v t))).comp (inr ℝ E E) := by
    filter_upwards [hinl.eventually (hL.eventually (by simp))] with x hx
    ext δv; simpa [A] using sndFDeriv_L_mixed_hessian hx 0 δv (η t)
  let C : ((E × E) →L[ℝ] StrongDual ℝ (E × E)) →L[ℝ] (E →L[ℝ] ℝ) :=
    ((compL ℝ E (E × E) ℝ).flip (inr ℝ E E)).comp
      ((compL ℝ (E × E) (StrongDual ℝ (E × E)) ℝ) (ContinuousLinearMap.apply ℝ ℝ ((0 : E), η t)))
  have hA_cont : ContinuousAt A (q t) :=
    (C.continuous.continuousAt.comp (ContinuousAt.comp (f := fun x : E ↦ (x, v t))
      hH₂_cont hinl)).congr hA_eq.symm
  have hslice : DifferentiableAt ℝ (fun x ↦ acc (x, v t)) (q t) :=
    hacc_diff.comp (q t) (differentiableAt_id.prodMk (differentiableAt_const (v t)))
  let δ (x : E) : E := acc (x, v t) - a t
  have h0 : HasFDerivAt (fun p : E × E ↦ A p.2 p.1) ((A (q t)).comp (fst ℝ E E))
      (δ (q t), q t) := by
    rw [show δ (q t) = 0 by simp [δ, hacc_at]]; exact hA_cont.hasFDerivAt_clm_apply_zero
  have hprod : HasFDerivAt (fun x ↦ A x (δ x))
      ((A (q t)).comp (fderiv ℝ (fun x ↦ acc (x, v t)) (q t))) (q t) :=
    (HasFDerivAt.comp (g := fun p : E × E ↦ A p.2 p.1) (f := fun x ↦ (δ x, x)) (q t) h0
      ((hslice.hasFDerivAt.sub_const (a t)).prodMk (hasFDerivAt_id _))).congr_fderiv
      (by ext; simp)
  have hev : (fun x ↦ eulerLagrangeJetOp L (x, v t) (a t) (η t)) =ᶠ[𝓝 (q t)]
      fun x ↦ -A x (δ x) := by
    filter_upwards [hacc_sol] with x hx
    have hx0 : eulerLagrangeJetOp L (x, v t) (acc (x, v t)) (η t) = 0 := by rw [hx]; rfl
    simp only [eulerLagrangeJetOp_apply, A, δ, comp_apply, apply_apply, map_sub] at hx0 ⊢
    linarith
  rw [(hprod.neg.congr_of_eventuallyEq hev).fderiv]; simp [A]
/-- Prolongation variation formula on a local Euler–Lagrange acceleration graph (`\label{e1}`). -/
theorem hasDerivAt_eulerLagrangeJetOp_variation_of_accelSection {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {acc : E × E → E} {q v a η η' η'' : ℝ → E} {t : ℝ}
    (hu : (q t, v t) ∈ U) (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v (a t) t)
    (hη : HasDerivAt η (η' t) t) (hη' : HasDerivAt η' (η'' t) t)
    (hacc_diff : DifferentiableAt ℝ acc (q t, v t)) (hacc_at : acc (q t, v t) = a t)
    (hacc_sol : ∀ᶠ x in 𝓝 (q t), eulerLagrangeJetOp L (x, v t) (acc (x, v t)) = 0) (w : E) :
    HasDerivAt
      (fun ε : ℝ ↦ eulerLagrangeJetOp L (q t + ε • η t, v t + ε • η' t) (a t + ε • η'' t) w)
      (-lagrangianHessian L (q t, v t) (fderiv ℝ (fun x ↦ acc (x, v t)) (q t) w) (η t) +
        deriv (fun s ↦ lagrangianForceBilin L (q s, v s) w (η s) +
          lagrangianHessian L (q s, v s) (η' s) w) t) 0 := by
  rw [← fderiv_eulerLagrangeJetOp_of_accelSection
    ((hL.contDiffAt (hU.mem_nhds hu)).of_le (by norm_num)) hacc_diff hacc_at hacc_sol w]
  exact hasDerivAt_eulerLagrangeJetOp_variation hU hL hu hq hv hη hη' w
end VariationalProlongation

/-! ### 3. Erratum 1 counterexamples and sharp repaired Lemma 1 (`\label{GS}`, `\label{sol}`) -/
section SemiregularModel
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
private noncomputable def semiregularModel (ℓ : StrongDual ℝ E) (B : E →L[ℝ] StrongDual ℝ E)
    (u : E × E) : ℝ := (1 / 2 : ℝ) * (ℓ u.2) ^ 2 + B u.1 u.2
private theorem contDiff_semiregularModel (ℓ : StrongDual ℝ E) (B : E →L[ℝ] StrongDual ℝ E) :
    ContDiff ℝ ∞ (semiregularModel ℓ B) :=
  (contDiff_const.mul ((ℓ.contDiff.comp contDiff_snd).pow 2)).add
    (isBoundedBilinearMap_apply.contDiff.comp
      ((B.contDiff.comp contDiff_fst).prodMk contDiff_snd))
private theorem linearLegendreMap_semiregularModel_snd (ℓ : StrongDual ℝ E)
    (B : E →L[ℝ] StrongDual ℝ E) (u : E × E) :
    (linearLegendreMap (semiregularModel ℓ B) u).2 = ℓ u.2 • ℓ + B u.1 := by
  rw [linearLegendreMap_snd]; have hq : (fun v ↦ semiregularModel ℓ B (u.1, v)) =
      fun v ↦ (1 / 2 : ℝ) * (ℓ v * ℓ v) + B u.1 v := funext fun _ ↦ by simp [semiregularModel, sq]
  have hd := (((ℓ.hasFDerivAt (x := u.2)).mul (ℓ.hasFDerivAt (x := u.2))).const_mul
    (1 / 2 : ℝ)).add (B u.1).hasFDerivAt
  rw [hq]; exact (hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul]; ring)).fderiv
private theorem lagrangianHessian_semiregularModel (ℓ : StrongDual ℝ E)
    (B : E →L[ℝ] StrongDual ℝ E) (u : E × E) (w₁ w₂ : E) :
    lagrangianHessian (semiregularModel ℓ B) u w₁ w₂ = ℓ w₁ * ℓ w₂ := by
  let T : E →L[ℝ] StrongDual ℝ E := ((ContinuousLinearMap.id ℝ ℝ).smulRight ℓ).comp ℓ
  have hfn : (fun v ↦ (linearLegendreMap (semiregularModel ℓ B) (u.1, v)).2) =
      fun v ↦ T v + B u.1 := funext fun v ↦ linearLegendreMap_semiregularModel_snd ℓ B (u.1, v)
  rw [lagrangianHessian_def, hfn, (T.hasFDerivAt.add_const (B u.1)).fderiv]; simp [T]
private theorem lagrangianMixedDeriv_semiregularModel (ℓ : StrongDual ℝ E)
    (B : E →L[ℝ] StrongDual ℝ E) (u : E × E) (δq w : E) :
    lagrangianMixedDeriv (semiregularModel ℓ B) u δq w = B δq w := by
  have hfn : (fun q ↦ (linearLegendreMap (semiregularModel ℓ B) (q, u.2)).2) =
      fun q ↦ ℓ u.2 • ℓ + B q :=
    funext fun q ↦ linearLegendreMap_semiregularModel_snd ℓ B (q, u.2)
  rw [lagrangianMixedDeriv_def, hfn, (B.hasFDerivAt.const_add (ℓ u.2 • ℓ)).fderiv]
private theorem eulerLagrangeJetOp_semiregularModel (ℓ : StrongDual ℝ E)
    (B : E →L[ℝ] StrongDual ℝ E) (u : E × E) (a w : E) :
    eulerLagrangeJetOp (semiregularModel ℓ B) u a w = ℓ a * ℓ w + B u.2 w - B w u.2 := by
  have hL2 : ContDiffAt ℝ 2 (semiregularModel ℓ B) u :=
    (contDiff_semiregularModel ℓ B).contDiffAt.of_le (by norm_num)
  let S : StrongDual ℝ E := (ContinuousLinearMap.apply ℝ ℝ u.2).comp B
  have hfn : (fun q ↦ semiregularModel ℓ B (q, u.2)) =
      fun q ↦ (1 / 2 : ℝ) * (ℓ u.2) ^ 2 + S q := rfl
  rw [eulerLagrangeJetOp_eq_lagrange_deriv hL2, hfn,
    (S.hasFDerivAt.const_add ((1 / 2 : ℝ) * (ℓ u.2) ^ 2)).fderiv,
    lagrangianMixedDeriv_semiregularModel, lagrangianHessian_semiregularModel]
  simp only [S, comp_apply, apply_apply]; ring
private theorem hessianKer_semiregularModel_fst (B : (ℝ × F) →L[ℝ] StrongDual ℝ (ℝ × F))
    (u : (ℝ × F) × (ℝ × F)) : hessianKer (semiregularModel (fst ℝ ℝ F) B) u =
      (⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ F) := by
  ext ⟨z₁, z₂⟩; simp only [mem_hessianKer_iff, ContinuousLinearMap.ext_iff, zero_apply,
    lagrangianHessian_semiregularModel, coe_fst', Submodule.mem_prod, Submodule.mem_bot,
    Submodule.mem_top, and_true]
  exact ⟨fun h ↦ by simpa using h (1, 0), fun hz w ↦ by simp [hz]⟩
private theorem finrank_hessianKer_semiregularModel_fst [FiniteDimensional ℝ F]
    (B : (ℝ × F) →L[ℝ] StrongDual ℝ (ℝ × F)) (u : (ℝ × F) × (ℝ × F)) :
    Module.finrank ℝ (hessianKer (semiregularModel (fst ℝ ℝ F) B) u) = Module.finrank ℝ F := by
  rw [hessianKer_semiregularModel_fst,
    (Submodule.prodEquiv (⊥ : Submodule ℝ ℝ) (⊤ : Submodule ℝ F)).finrank_eq,
    Module.finrank_prod, finrank_bot, finrank_top, zero_add]
private theorem isAlmostRegular_semiregularModel_fst [FiniteDimensional ℝ F]
    (B : (ℝ × F) →L[ℝ] StrongDual ℝ (ℝ × F)) {M : ℕ}
    (hω : ∀ u, Module.finrank ℝ (omegaLKer (semiregularModel (fst ℝ ℝ F) B) u) = M) :
    IsAlmostRegularLagrangianOn (semiregularModel (fst ℝ ℝ F) B) univ (Module.finrank ℝ F) := by
  let L := semiregularModel (fst ℝ ℝ F) B; rw [isAlmostRegularLagrangianOn_iff]
  refine ⟨isOpen_univ, univ_nonempty, (contDiff_semiregularModel _ B).contDiffOn,
    fun u _ ↦ finrank_hessianKer_semiregularModel_fst B u, ⟨M, fun u _ ↦ hω u⟩, ?_, inferInstance⟩
  rintro _ ⟨u₀, -, rfl⟩; have hfib : {u ∈ (univ : Set ((ℝ × F) × (ℝ × F))) |
      linearLegendreMap L u = linearLegendreMap L u₀} =
      (fun s : F ↦ (u₀.1, (u₀.2.1, s))) '' univ := by
    ext ⟨q, v₁, v₂⟩; constructor
    · rintro ⟨-, hFL⟩; have hq : q = u₀.1 := by simpa [L] using congr_arg Prod.fst hFL
      have hv : (linearLegendreMap L (q, v₁, v₂)).2 = (linearLegendreMap L u₀).2 :=
        congr_arg Prod.snd hFL
      rw [linearLegendreMap_semiregularModel_snd, linearLegendreMap_semiregularModel_snd,
        hq] at hv
      have hv₁ : v₁ = u₀.2.1 := by
        simpa using congr_arg (· ((1 : ℝ), (0 : F))) (add_right_cancel hv)
      exact ⟨v₂, mem_univ _, by rw [hq, hv₁]⟩
    · rintro ⟨s, -, h⟩; rcases Prod.mk.inj h with ⟨rfl, hv⟩; rcases Prod.mk.inj hv with ⟨rfl, rfl⟩
      refine ⟨mem_univ _, Prod.ext (by simp [L]) ?_⟩
      rw [linearLegendreMap_semiregularModel_snd, linearLegendreMap_semiregularModel_snd]; rfl
  rw [hfib]; exact isConnected_univ.image _ (by fun_prop)
end SemiregularModel

section CounterexamplesErratum1
/-- Translation direction `(1, 0)` lies outside `hessianKer singularBenchmarkLagrangian u`. -/
theorem singularBenchmark_translation_not_mem_hessianKer (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    ((1 : ℝ), (0 : ℝ)) ∉ hessianKer singularBenchmarkLagrangian u := by
  rw [hessianKer_singularBenchmarkLagrangian, Submodule.mem_span_singleton]
  rintro ⟨c, hc⟩; have h1 : c * 0 = 1 := congr_arg Prod.fst hc; norm_num at h1
private noncomputable def planarBilin (κ : ℝ) : (ℝ × ℝ) →L[ℝ] StrongDual ℝ (ℝ × ℝ) :=
  ((κ • ContinuousLinearMap.id ℝ ℝ).smulRight (snd ℝ ℝ ℝ)).comp (fst ℝ ℝ ℝ)
private noncomputable abbrev planarCoupledModel (κ : ℝ) :=
  semiregularModel (fst ℝ ℝ ℝ) (planarBilin κ)
private theorem isAlmostRegular_planarCoupledModel (κ : ℝ) :
    IsAlmostRegularLagrangianOn (planarCoupledModel κ) univ 1 := by
  rw [← Module.finrank_self ℝ]
  refine isAlmostRegular_semiregularModel_fst (planarBilin κ) (M := 2) fun u ↦ ?_
  have hL2 : ContDiffAt ℝ 2 (planarCoupledModel κ) u :=
    (contDiff_semiregularModel _ _).contDiffAt.of_le (by norm_num)
  have hF0 : reducedForceBilin (planarCoupledModel κ) u = 0 := by
    ext ⟨⟨z₁, z₂⟩, hz⟩ ⟨⟨w₁, w₂⟩, hw⟩
    rw [hessianKer_semiregularModel_fst, Submodule.mem_prod, Submodule.mem_bot] at hz hw
    rcases hz with ⟨rfl, -⟩; rcases hw with ⟨rfl, -⟩
    simp [lagrangianForceBilin_apply, lagrangianMixedDeriv_semiregularModel, planarBilin]
  have h2 := (finrank_omegaLKer_eq_two_mul_iff hL2).mpr hF0
  rwa [finrank_hessianKer_semiregularModel_fst, Module.finrank_self] at h2
/-- Free singular almost-regular Lagrangian `L((q₁, q₂), (v₁, v₂)) = (1/2) v₁²`. -/
noncomputable def freeSingularLagrangian (u : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := (1 / 2 : ℝ) * u.2.1 ^ 2
theorem freeSingularLagrangian_def (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    freeSingularLagrangian u = (1 / 2 : ℝ) * u.2.1 ^ 2 := by rfl
@[simp, grind =] theorem freeSingularLagrangian_apply (q v : ℝ × ℝ) :
    freeSingularLagrangian (q, v) = (1 / 2 : ℝ) * v.1 ^ 2 := by rfl
private theorem freeSingular_eq_model : freeSingularLagrangian = planarCoupledModel 0 :=
  funext fun _ ↦ by
    simp [freeSingularLagrangian, planarCoupledModel, semiregularModel, planarBilin]
/-- Global almost-regularity of `freeSingularLagrangian` on `Set.univ` with `N₀ = 1`. -/
theorem isAlmostRegularLagrangianOn_freeSingularLagrangian :
    IsAlmostRegularLagrangianOn freeSingularLagrangian univ 1 :=
  freeSingular_eq_model ▸ isAlmostRegular_planarCoupledModel 0
theorem eulerLagrangeJetOp_freeSingularLagrangian_apply (u) (a w : ℝ × ℝ) :
    eulerLagrangeJetOp freeSingularLagrangian u a w = a.1 * w.1 := by
  rw [freeSingular_eq_model, eulerLagrangeJetOp_semiregularModel]; simp [planarBilin]
/-- Counterexample 1a to unmodulated Lemma 1 (`\label{GS}`): `ρ _ = (1, 0)` has zero variation. -/
theorem freeSingular_translation_counterexample :
    let ρ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun _ ↦ ((1 : ℝ), (0 : ℝ))
    (∀ u a w, HasDerivAt (fun ε : ℝ ↦ eulerLagrangeJetOp freeSingularLagrangian
        (u.1 + ε • ρ u, u.2 + ε • jetTotalDeriv ρ u a) (a + ε • 0) w) 0 0) ∧
      ∀ u, ρ u ∉ hessianKer freeSingularLagrangian u :=
  ⟨fun _ a w ↦ by
      simp only [eulerLagrangeJetOp_freeSingularLagrangian_apply, smul_zero, add_zero]
      exact hasDerivAt_const 0 (a.1 * w.1),
   fun _ ↦ by rw [freeSingular_eq_model, hessianKer_semiregularModel_fst]; simp⟩
/-- Linearly coupled almost-regular Lagrangian `L((q₁, q₂), (v₁, v₂)) = (1/2) v₁² + q₁ v₂`. -/
noncomputable def linearCoupledAlmostRegularLagrangian (u : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (1 / 2 : ℝ) * u.2.1 ^ 2 + u.1.1 * u.2.2
theorem linearCoupledAlmostRegularLagrangian_def (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    linearCoupledAlmostRegularLagrangian u = (1 / 2 : ℝ) * u.2.1 ^ 2 + u.1.1 * u.2.2 := by rfl
@[simp, grind =] theorem linearCoupledAlmostRegularLagrangian_apply (q v : ℝ × ℝ) :
    linearCoupledAlmostRegularLagrangian (q, v) = (1 / 2 : ℝ) * v.1 ^ 2 + q.1 * v.2 := by rfl
private theorem linearCoupled_eq_model :
    linearCoupledAlmostRegularLagrangian = planarCoupledModel 1 := funext fun _ ↦ by
  simp [linearCoupledAlmostRegularLagrangian, planarCoupledModel, semiregularModel, planarBilin]
/-- Global almost-regularity of `linearCoupledAlmostRegularLagrangian` (`N₀ = 1`). -/
theorem isAlmostRegularLagrangianOn_linearCoupledAlmostRegularLagrangian :
    IsAlmostRegularLagrangianOn linearCoupledAlmostRegularLagrangian univ 1 :=
  linearCoupled_eq_model ▸ isAlmostRegular_planarCoupledModel 1
theorem eulerLagrangeJetOp_linearCoupled_apply (u) (a w : ℝ × ℝ) :
    eulerLagrangeJetOp linearCoupledAlmostRegularLagrangian u a w =
      (a.1 - u.2.2) * w.1 + u.2.1 * w.2 := by
  rw [linearCoupled_eq_model, eulerLagrangeJetOp_semiregularModel]; simp [planarBilin]; ring
/-- Every constant path `fun _ ↦ c` solves `linearCoupledAlmostRegularLagrangian`. -/
theorem const_isEulerLagrangeTrajectoryOn_linearCoupled (c : ℝ × ℝ) :
    IsEulerLagrangeTrajectoryOn linearCoupledAlmostRegularLagrangian univ (fun _ ↦ c) :=
  fun _ _ ↦ ⟨differentiableAt_const c, by simp [deriv_const'],
    ContinuousLinearMap.ext fun _ ↦ by simp [deriv_const']⟩
/-- Counterexample 1b to unmodulated Lemma 1 (`\label{GS}`, `\label{sol}`). -/
theorem linearCoupled_gauge_counterexample :
    let ρ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun _ ↦ ((0 : ℝ), (1 : ℝ))
    (∀ u, ρ u ∈ hessianKer linearCoupledAlmostRegularLagrangian u) ∧
      (∀ u a w, HasDerivAt (fun ε : ℝ ↦ eulerLagrangeJetOp linearCoupledAlmostRegularLagrangian
          (u.1 + ε • ρ u, u.2 + ε • jetTotalDeriv ρ u a) (a + ε • 0) w) 0 0) ∧
      ∀ u a, lagrangianForceBilin linearCoupledAlmostRegularLagrangian u (1, 0) (ρ u) +
          lagrangianHessian linearCoupledAlmostRegularLagrangian u
            (jetTotalDeriv ρ u a) (1, 0) = -1 := by
  have hρz (u : (ℝ × ℝ) × (ℝ × ℝ)) (a : ℝ × ℝ) :
      jetTotalDeriv (fun _ : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((0 : ℝ), (1 : ℝ))) u a = 0 := by
    rw [jetTotalDeriv_def, (hasFDerivAt_const (𝕜 := ℝ) ((0 : ℝ), (1 : ℝ)) u).fderiv]; rfl
  refine ⟨fun u ↦ by rw [linearCoupled_eq_model, hessianKer_semiregularModel_fst]; simp,
    fun u a w ↦ by
      simp only [hρz, smul_zero, add_zero, eulerLagrangeJetOp_linearCoupled_apply]
      exact hasDerivAt_const 0 ((a.1 - u.2.2) * w.1 + u.2.1 * w.2),
    fun u a ↦ by
      rw [hρz, map_zero, zero_apply, add_zero, linearCoupled_eq_model, lagrangianForceBilin_apply,
        lagrangianMixedDeriv_semiregularModel, lagrangianMixedDeriv_semiregularModel]
      simp [planarBilin]⟩
end CounterexamplesErratum1

section RepairedLemmaGS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Perturbations `q + δ • (ε • r)` with `ε t₀ = deriv ε t₀ = 0` preserve initial state. -/
theorem localGaugePerturb_init_eq {q r : ℝ → E} {ε : ℝ → ℝ} {t₀ : ℝ}
    (hq : DifferentiableAt ℝ q t₀) (hr : DifferentiableAt ℝ r t₀)
    (hε_diff : DifferentiableAt ℝ ε t₀) (hε0 : ε t₀ = 0) (hdε0 : deriv ε t₀ = 0) (δ : ℝ) :
    let Q := fun s ↦ q s + δ • (ε s • r s); (Q t₀, deriv Q t₀) = (q t₀, deriv q t₀) := by
  intro Q; have hη : HasDerivAt (fun s ↦ ε s • r s) 0 t₀ := by
    have h := hε_diff.hasDerivAt.smul hr.hasDerivAt
    rw [hε0, hdε0, zero_smul, zero_smul, add_zero] at h; exact h
  have hQ : HasDerivAt Q (deriv q t₀) t₀ := by
    have h := hq.hasDerivAt.add (hη.const_smul δ); rw [smul_zero, add_zero] at h; exact h
  exact Prod.ext (by simp [Q, hε0]) hQ.deriv
/-- Exact prolongation variation of `eulerLagrangeJetOp` under `η(s) = ε(s) • ρ(q s, v s)`. -/
theorem hasDerivAt_eulerLagrangeJetOp_localGauge {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    (hL : ContDiffOn ℝ 3 L U) {ρ : E × E → E} {q v a r' r'' : ℝ → E} {ε : ℝ → ℝ} {t : ℝ}
    (hu : (q t, v t) ∈ U) (hq : ∀ᶠ s in 𝓝 t, HasDerivAt q (v s) s)
    (hv : ∀ᶠ s in 𝓝 t, HasDerivAt v (a s) s) (hρ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ ρ (q s, v s))
    (hr' : ∀ᶠ s in 𝓝 t, r' s = jetTotalDeriv ρ (q s, v s) (a s)) (hr'' : HasDerivAt r' (r'' t) t)
    (hε : ContDiff ℝ 2 ε) (w : E) :
    let η := fun s ↦ ε s • ρ (q s, v s); let η' := fun s ↦ deriv ε s • ρ (q s, v s) + ε s • r' s
    let η'' := fun s ↦ deriv (deriv ε) s • ρ (q s, v s) + (2 * deriv ε s) • r' s + ε s • r'' s
    HasDerivAt
      (fun δ : ℝ ↦ eulerLagrangeJetOp L (q t + δ • η t, v t + δ • η' t) (a t + δ • η'' t) w)
      (ε t * fderiv ℝ (fun x ↦ eulerLagrangeJetOp L (x, v t) (a t) (ρ (q t, v t))) (q t) w +
        deriv (fun s ↦ ε s * (lagrangianForceBilin L (q s, v s) w (ρ (q s, v s)) +
            lagrangianHessian L (q s, v s) (jetTotalDeriv ρ (q s, v s) (a s)) w) +
          deriv ε s * lagrangianHessian L (q s, v s) (ρ (q s, v s)) w) t) 0 := by
  intro η η' η''; have hr_ev : ∀ᶠ s in 𝓝 t, HasDerivAt (fun τ ↦ ρ (q τ, v τ)) (r' s) s := by
    filter_upwards [hq, hv, hρ, hr'] with s hqs hvs hρs hr's
    rw [hr's]; exact hasDerivAt_comp_trajectory hρs hqs hvs
  have hε1 (s : ℝ) := (hε.contDiffAt.differentiableAt two_ne_zero).hasDerivAt (x := s)
  have hε2 : HasDerivAt (deriv ε) (deriv (deriv ε) t) t :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t
      ((hε.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero)).hasDerivAt
  have hη_t : HasDerivAt η (η' t) t :=
    ((hε1 t).smul hr_ev.self_of_nhds).congr_deriv (add_comm _ _)
  have hη'_t : HasDerivAt η' (η'' t) t := ((hε2.smul hr_ev.self_of_nhds).add
    ((hε1 t).smul hr'')).congr_deriv (by simp only [η'', two_mul, add_smul]; abel)
  have hsmul_x : fderiv ℝ (fun x ↦ eulerLagrangeJetOp L (x, v t) (a t) (η t)) (q t) w =
      ε t * fderiv ℝ (fun x ↦ eulerLagrangeJetOp L (x, v t) (a t) (ρ (q t, v t))) (q t) w := by
    rw [show (fun x ↦ eulerLagrangeJetOp L (x, v t) (a t) (η t)) =
      ε t • fun x ↦ eulerLagrangeJetOp L (x, v t) (a t) (ρ (q t, v t)) from
      funext fun x ↦ map_smul _ _ _, fderiv_const_smul_field]; rfl
  have hlin_ev : (fun s ↦ lagrangianForceBilin L (q s, v s) w (η s) +
      lagrangianHessian L (q s, v s) (η' s) w) =ᶠ[𝓝 t]
      fun s ↦ ε s * (lagrangianForceBilin L (q s, v s) w (ρ (q s, v s)) +
          lagrangianHessian L (q s, v s) (jetTotalDeriv ρ (q s, v s) (a s)) w) +
        deriv ε s * lagrangianHessian L (q s, v s) (ρ (q s, v s)) w := by
    filter_upwards [hr'] with s hrs
    simp only [η, η', hrs, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
  rw [← hsmul_x, ← hlin_ev.deriv_eq]
  exact hasDerivAt_eulerLagrangeJetOp_variation hU hL hu hq.self_of_nhds
    hv.self_of_nhds hη_t hη'_t w
/-- Sharp repaired Lemma 1 (`\label{GS}`, `\label{sol}`) for time-modulated variations at `t₁`. -/
theorem repaired_lemma_GS {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    (hL : ContDiffOn ℝ 3 L U) {ρ : E × E → E} {q v a r' r'' : ℝ → E} {t₀ t₁ : ℝ} (hne : t₁ ≠ t₀)
    (hu : (q t₁, v t₁) ∈ U) (hq : ∀ᶠ s in 𝓝 t₁, HasDerivAt q (v s) s)
    (hv : ∀ᶠ s in 𝓝 t₁, HasDerivAt v (a s) s) (hρ : ∀ᶠ s in 𝓝 t₁, DifferentiableAt ℝ ρ (q s, v s))
    (hr' : ∀ᶠ s in 𝓝 t₁, r' s = jetTotalDeriv ρ (q s, v s) (a s))
    (hr'' : HasDerivAt r' (r'' t₁) t₁)
    (hvar : ∀ ε : ℝ → ℝ, ContDiff ℝ ∞ ε → ε t₀ = 0 → deriv ε t₀ = 0 → ∀ w : E,
      let η := fun s ↦ ε s • ρ (q s, v s); let η' := fun s ↦ deriv ε s • ρ (q s, v s) + ε s • r' s
      let η'' := fun s ↦ deriv (deriv ε) s • ρ (q s, v s) + (2 * deriv ε s) • r' s + ε s • r'' s
      HasDerivAt (fun δ : ℝ ↦ eulerLagrangeJetOp L (q t₁ + δ • η t₁, v t₁ + δ • η' t₁)
        (a t₁ + δ • η'' t₁) w) 0 0) : ρ (q t₁, v t₁) ∈ hessianKer L (q t₁, v t₁) ∧
      ((∀ᶠ s in 𝓝 t₁, ρ (q s, v s) ∈ hessianKer L (q s, v s)) →
        ∀ w : E, lagrangianForceBilin L (q t₁, v t₁) w (ρ (q t₁, v t₁)) +
          lagrangianHessian L (q t₁, v t₁) (jetTotalDeriv ρ (q t₁, v t₁) (a t₁)) w = 0) := by
  let β (w : E) (s : ℝ) : ℝ := lagrangianForceBilin L (q s, v s) w (ρ (q s, v s)) +
    lagrangianHessian L (q s, v s) (jetTotalDeriv ρ (q s, v s) (a s)) w
  let μ (w : E) (s : ℝ) : ℝ := lagrangianHessian L (q s, v s) (ρ (q s, v s)) w
  have hr_ev : ∀ᶠ s in 𝓝 t₁, HasDerivAt (fun τ ↦ ρ (q τ, v τ)) (r' s) s := by
    filter_upwards [hq, hv, hρ, hr'] with s hqs hvs hρs hr's
    rw [hr's]; exact hasDerivAt_comp_trajectory hρs hqs hvs
  have hβ_diff (w : E) : DifferentiableAt ℝ (β w) t₁ :=
    (differentiableAt_force_add_hessian hU hL hu hq.self_of_nhds hv.self_of_nhds
      hr_ev.self_of_nhds hr'' w).congr_of_eventuallyEq
      (by filter_upwards [hr'] with s hs; simp [β, hs])
  have hμ_diff (w : E) : DifferentiableAt ℝ (μ w) t₁ := by
    simpa [μ] using (hasDerivAt_force_add_hessian_gen hU hL (η := fun _ ↦ 0) (η' := fun _ ↦ 0)
      (ξ := fun s ↦ ρ (q s, v s)) (ξ' := r') hu hq.self_of_nhds hv.self_of_nhds
      (hasDerivAt_const t₁ (0 : E)) hr_ev.self_of_nhds w).differentiableAt
  have hkey (ε : ℝ → ℝ) (hε : ContDiff ℝ ∞ ε) (hε0 : ε t₀ = 0) (hdε0 : deriv ε t₀ = 0) (w : E) :=
    (hasDerivAt_eulerLagrangeJetOp_localGauge hU hL hu hq hv hρ hr' hr''
      (hε.of_le (by simp)) w).unique (hvar ε hε hε0 hdε0 w)
  have hsub_ne : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr hne
  have hlin (c s : ℝ) : HasDerivAt (fun τ : ℝ ↦ τ - c) 1 s := (hasDerivAt_id s).sub_const c
  have hsq (c s : ℝ) : HasDerivAt (fun τ : ℝ ↦ (τ - c) ^ 2) (2 * (s - c)) s :=
    (((hlin c s).mul (hlin c s)).congr_of_eventuallyEq
      (EventuallyEq.of_eq (funext fun τ ↦ sq (τ - c)))).congr_deriv (by ring)
  refine ⟨mem_hessianKer_iff.mpr (ContinuousLinearMap.ext fun w ↦ ?_), fun hker w ↦ ?_⟩
  · let ε₂ (s : ℝ) : ℝ := (s - t₀) ^ 2 * (s - t₁) ^ 2
    have hε₂_smooth : ContDiff ℝ ∞ ε₂ := by unfold ε₂; fun_prop
    have hdε₂ (s : ℝ) : HasDerivAt ε₂
        (2 * (s - t₀) * (s - t₁) ^ 2 + (s - t₀) ^ 2 * (2 * (s - t₁))) s :=
      ((hsq t₀ s).mul (hsq t₁ s)).congr_deriv (by ring)
    have hddε₂ : HasDerivAt (deriv ε₂) (2 * (t₁ - t₀) ^ 2) t₁ := by
      rw [show deriv ε₂ = fun s ↦ 2 * (s - t₀) * (s - t₁) ^ 2 + (s - t₀) ^ 2 * (2 * (s - t₁)) from
        funext fun s ↦ (hdε₂ s).deriv]
      exact ((((hlin t₀ t₁).const_mul 2).mul (hsq t₁ t₁)).add
        ((hsq t₀ t₁).mul ((hlin t₁ t₁).const_mul 2))).congr_deriv (by ring)
    have hk := hkey ε₂ hε₂_smooth (by simp [ε₂]) (by simp [(hdε₂ t₀).deriv]) w
    have hε₂_t₁ : ε₂ t₁ = 0 := by simp [ε₂]
    have hdε₂_t₁ : deriv ε₂ t₁ = 0 := by simp [(hdε₂ t₁).deriv]
    have hprod_d : HasDerivAt (fun s ↦ ε₂ s * β w s + deriv ε₂ s * μ w s)
        (2 * (t₁ - t₀) ^ 2 * μ w t₁) t₁ := (((hdε₂ t₁).mul (hβ_diff w).hasDerivAt).add
      (hddε₂.mul (hμ_diff w).hasDerivAt)).congr_deriv (by simp [hε₂_t₁, hdε₂_t₁])
    rw [hε₂_t₁, zero_mul, zero_add, hprod_d.deriv, mul_eq_zero] at hk
    exact hk.resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hsub_ne))
  · let ε₁ (s : ℝ) : ℝ := (s - t₀) ^ 2 * (s - t₁)
    have hε₁_smooth : ContDiff ℝ ∞ ε₁ := by unfold ε₁; fun_prop
    have hdε₁ (s : ℝ) : HasDerivAt ε₁ (2 * (s - t₀) * (s - t₁) + (s - t₀) ^ 2) s :=
      ((hsq t₀ s).mul (hlin t₁ s)).congr_deriv (by ring)
    have hk := hkey ε₁ hε₁_smooth (by simp [ε₁]) (by simp [(hdε₁ t₀).deriv]) w
    have hε₁_t₁ : ε₁ t₁ = 0 := by simp [ε₁]
    have hev_μ0 : (fun s ↦ ε₁ s * β w s + deriv ε₁ s * μ w s) =ᶠ[𝓝 t₁] fun s ↦ ε₁ s * β w s := by
      filter_upwards [hker] with s hs; simp [μ, mem_hessianKer_iff.mp hs]
    have hprod_d : HasDerivAt (fun s ↦ ε₁ s * β w s) ((t₁ - t₀) ^ 2 * β w t₁) t₁ :=
      ((hdε₁ t₁).mul (hβ_diff w).hasDerivAt).congr_deriv (by simp [hε₁_t₁])
    rw [hε₁_t₁, zero_mul, zero_add, hev_μ0.deriv_eq, hprod_d.deriv, mul_eq_zero] at hk
    exact hk.resolve_left (pow_ne_zero 2 hsub_ne)
/-- Position derivative of `x ↦ Δ(x, v t, a t)(z)` vanishes on `acc` for `z ∈ hessianKer`. -/
theorem fderiv_eulerLagrangeJetOp_hessianKer_eq_zero_of_accelSection {L : E × E → ℝ}
    {acc : E × E → E} {q v a : ℝ → E} {t : ℝ} (hL : ContDiffAt ℝ 2 L (q t, v t))
    (hacc_diff : DifferentiableAt ℝ acc (q t, v t)) (hacc_at : acc (q t, v t) = a t)
    (hacc_sol : ∀ᶠ x in 𝓝 (q t), eulerLagrangeJetOp L (x, v t) (acc (x, v t)) = 0) {z : E}
    (hz : z ∈ hessianKer L (q t, v t)) :
    fderiv ℝ (fun x ↦ eulerLagrangeJetOp L (x, v t) (a t) z) (q t) = 0 :=
  ContinuousLinearMap.ext fun w ↦ by
    rw [fderiv_eulerLagrangeJetOp_of_accelSection (η := fun _ ↦ z) hL hacc_diff hacc_at
      hacc_sol w, lagrangianHessian_symm hL, mem_hessianKer_iff.mp hz, zero_apply, neg_zero,
      zero_apply]
/-- Necessary and sufficient criterion (`↔`) for local-gauge symmetry on `I \ {t₀}`. -/
theorem localGauge_variation_iff {L : E × E → ℝ} {U : Set (E × E)} {I : Set ℝ} (hU : IsOpen U)
    (hI : IsOpen I) (hL : ContDiffOn ℝ 3 L U) {ρ : E × E → E} {q v a r' r'' : ℝ → E} {t₀ : ℝ}
    (hu : ∀ t ∈ I, (q t, v t) ∈ U) (hq : ∀ t ∈ I, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ I, HasDerivAt v (a t) t) (hρ : ∀ t ∈ I, DifferentiableAt ℝ ρ (q t, v t))
    (hr' : ∀ t ∈ I, r' t = jetTotalDeriv ρ (q t, v t) (a t))
    (hr'' : ∀ t ∈ I, HasDerivAt r' (r'' t) t)
    (hΔ_ker : ∀ t ∈ I, ∀ z ∈ hessianKer L (q t, v t),
      fderiv ℝ (fun x ↦ eulerLagrangeJetOp L (x, v t) (a t) z) (q t) = 0) :
    (∀ t ∈ I, t ≠ t₀ → ∀ ε : ℝ → ℝ, ContDiff ℝ ∞ ε → ε t₀ = 0 → deriv ε t₀ = 0 → ∀ w : E,
      let η := fun s ↦ ε s • ρ (q s, v s); let η' := fun s ↦ deriv ε s • ρ (q s, v s) + ε s • r' s
      let η'' := fun s ↦ deriv (deriv ε) s • ρ (q s, v s) + (2 * deriv ε s) • r' s + ε s • r'' s
      HasDerivAt (fun δ : ℝ ↦ eulerLagrangeJetOp L (q t + δ • η t, v t + δ • η' t)
        (a t + δ • η'' t) w) 0 0) ↔ ∀ t ∈ I, t ≠ t₀ → ρ (q t, v t) ∈ hessianKer L (q t, v t) ∧
        ∀ w : E, lagrangianForceBilin L (q t, v t) w (ρ (q t, v t)) +
          lagrangianHessian L (q t, v t) (jetTotalDeriv ρ (q t, v t) (a t)) w = 0 := by
  have hI_diff : IsOpen (I \ {t₀}) := hI.sdiff isClosed_singleton
  have ev {P : ℝ → Prop} {s : ℝ} (hs : s ∈ I) (h : ∀ τ ∈ I, P τ) : ∀ᶠ τ in 𝓝 s, P τ :=
    Eventually.mono (hI.mem_nhds hs) h
  refine ⟨fun hvar t ht hne ↦ ?_, fun hcond t ht hne ε hε _ _ w ↦ ?_⟩
  · have hstep (s : ℝ) (hs : s ∈ I) (hsne : s ≠ t₀) := repaired_lemma_GS hU hL hsne (hu s hs)
      (ev hs hq) (ev hs hv) (ev hs hρ) (ev hs hr') (hr'' s hs) (hvar s hs hsne)
    refine ⟨(hstep t ht hne).1, (hstep t ht hne).2 ?_⟩
    filter_upwards [hI_diff.mem_nhds ⟨ht, hne⟩] with s ⟨hs, hsne⟩; exact (hstep s hs hsne).1
  · have hd := hasDerivAt_eulerLagrangeJetOp_localGauge hU hL (hu t ht) (ev ht hq) (ev ht hv)
      (ev ht hρ) (ev ht hr') (hr'' t ht) (hε.of_le (by simp)) w
    have hzero_x : fderiv ℝ (fun x ↦ eulerLagrangeJetOp L (x, v t) (a t) (ρ (q t, v t)))
        (q t) w = 0 := by rw [hΔ_ker t ht _ (hcond t ht hne).1]; rfl
    have hev0 : (fun s ↦ ε s * (lagrangianForceBilin L (q s, v s) w (ρ (q s, v s)) +
          lagrangianHessian L (q s, v s) (jetTotalDeriv ρ (q s, v s) (a s)) w) +
        deriv ε s * lagrangianHessian L (q s, v s) (ρ (q s, v s)) w) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hI_diff.mem_nhds ⟨ht, hne⟩] with s ⟨hs, hsne⟩
      rcases hcond s hs hsne with ⟨hker_s, hsol_s⟩
      rw [hsol_s w, mem_hessianKer_iff.mp hker_s, zero_apply]; ring
    refine hd.congr_deriv ?_; rw [hzero_x, mul_zero, zero_add, hev0.deriv_eq, deriv_const]
end RepairedLemmaGS

/-! ### 4. Projected jet-symmetry bundle `K` and Section III.C (`\label{A-Proj}`) -/
section JetProjectedSymmetry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Phase-space `(q, v)` part of `[pr g₁, pr g₂]` equals `[K₁, K₂]` (Eq. (15), lines 529–535). -/
theorem fst_lieBracket_prolongation {K₁ K₂ : E × E → E × E} {α₁ α₂ : (E × E) × E → E}
    {p : (E × E) × E} (hK₁ : DifferentiableAt ℝ K₁ p.1) (hK₂ : DifferentiableAt ℝ K₂ p.1)
    (hα₁ : DifferentiableAt ℝ α₁ p) (hα₂ : DifferentiableAt ℝ α₂ p) :
    (VectorField.lieBracket ℝ (fun x ↦ (K₁ x.1, α₁ x)) (fun x ↦ (K₂ x.1, α₂ x)) p).1 =
      VectorField.lieBracket ℝ K₁ K₂ p.1 := by
  have hd₁ : HasFDerivAt (fun x : (E × E) × E ↦ (K₁ x.1, α₁ x))
      (((fderiv ℝ K₁ p.1).comp (fst ℝ (E × E) E)).prod (fderiv ℝ α₁ p)) p :=
    (hK₁.hasFDerivAt.comp p (fst ℝ (E × E) E).hasFDerivAt).prodMk hα₁.hasFDerivAt
  have hd₂ : HasFDerivAt (fun x : (E × E) × E ↦ (K₂ x.1, α₂ x))
      (((fderiv ℝ K₂ p.1).comp (fst ℝ (E × E) E)).prod (fderiv ℝ α₂ p)) p :=
    (hK₂.hasFDerivAt.comp p (fst ℝ (E × E) E).hasFDerivAt).prodMk hα₂.hasFDerivAt
  rw [VectorField.lieBracket, VectorField.lieBracket, hd₁.fderiv, hd₂.fderiv]; rfl
/-- Projected jet-symmetry subspace `K(u) ⊆ E × E` (Eq. (16), lines 543–553; Eq. (43)). -/
noncomputable def jetProjectedSymmetry (L : E × E → ℝ) (u : E × E) : Submodule ℝ (E × E) :=
  (hessianKer L u).comap (LinearMap.fst ℝ E E) ⊓
    LinearMap.ker ((lagrangianForceForm L u).toLinearMap.comp (LinearMap.fst ℝ E E) +
      (lagrangianHessian L u).toLinearMap.comp (LinearMap.snd ℝ E E))
theorem jetProjectedSymmetry_def (L : E × E → ℝ) (u : E × E) :
    jetProjectedSymmetry L u = (hessianKer L u).comap (LinearMap.fst ℝ E E) ⊓
      LinearMap.ker ((lagrangianForceForm L u).toLinearMap.comp (LinearMap.fst ℝ E E) +
        (lagrangianHessian L u).toLinearMap.comp (LinearMap.snd ℝ E E)) := by rfl
@[simp, grind =] theorem mem_jetProjectedSymmetry_iff {L : E × E → ℝ} {u k : E × E} :
    k ∈ jetProjectedSymmetry L u ↔ k.1 ∈ hessianKer L u ∧
      ∀ w : E, lagrangianForceBilin L u w k.1 + lagrangianHessian L u k.2 w = 0 := by
  simp [jetProjectedSymmetry_def, ContinuousLinearMap.ext_iff]
/-- Exact equality `jetProjectedSymmetry L u = omegaLKer L u` (`\label{A-Proj}`, line 1081). -/
theorem jetProjectedSymmetry_eq_omegaLKer {L : E × E → ℝ} {u : E × E}
    (hL : ContDiffAt ℝ 2 L u) : jetProjectedSymmetry L u = omegaLKer L u := by
  ext k; rw [mem_jetProjectedSymmetry_iff, mem_omegaLKer_iff hL]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Horizontal projection of `jetProjectedSymmetry L u` lands in `reducedHessianKer L u`. -/
theorem fst_mem_reducedHessianKer_of_mem_jetProjectedSymmetry {L : E × E → ℝ} {u k : E × E}
    (hL : ContDiffAt ℝ 2 L u) (hk : k ∈ jetProjectedSymmetry L u) :
    k.1 ∈ reducedHessianKer L u :=
  fst_mem_reducedHessianKer_of_mem_omegaLKer hL (jetProjectedSymmetry_eq_omegaLKer hL ▸ hk)
/-- Involutivity of `jetProjectedSymmetry L` on an open domain `U` when `L` is `C^3` on `U`. -/
theorem lieBracket_mem_jetProjectedSymmetry {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    (hL : ContDiffOn ℝ 3 L U) {K₁ K₂ : E × E → E × E} (hK₁_diff : DifferentiableOn ℝ K₁ U)
    (hK₂_diff : DifferentiableOn ℝ K₂ U) (hK₁ : ∀ x ∈ U, K₁ x ∈ jetProjectedSymmetry L x)
    (hK₂ : ∀ x ∈ U, K₂ x ∈ jetProjectedSymmetry L x) :
    ∀ u ∈ U, VectorField.lieBracket ℝ K₁ K₂ u ∈ jetProjectedSymmetry L u := by
  have hL2 (x : E × E) (hx : x ∈ U) : ContDiffAt ℝ 2 L x :=
    (hL.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num)
  intro u hu; rw [jetProjectedSymmetry_eq_omegaLKer (hL2 u hu)]
  exact lieBracket_mem_omegaLKer hU hL hK₁_diff hK₂_diff
    (fun x hx ↦ jetProjectedSymmetry_eq_omegaLKer (hL2 x hx) ▸ hK₁ x hx)
    (fun x hx ↦ jetProjectedSymmetry_eq_omegaLKer (hL2 x hx) ▸ hK₂ x hx) u hu
/-- Dimension formula `finrank (jetProjectedSymmetry L u) = N₀ + D̄` in finite dimensions. -/
theorem finrank_jetProjectedSymmetry [FiniteDimensional ℝ E] {L : E × E → ℝ} {u : E × E}
    (hL : ContDiffAt ℝ 2 L u) : Module.finrank ℝ (jetProjectedSymmetry L u) =
      Module.finrank ℝ (hessianKer L u) + Module.finrank ℝ (reducedHessianKer L u) := by
  rw [jetProjectedSymmetry_eq_omegaLKer hL, finrank_omegaLKer hL]
/-- Sharp criterion `finrank (jetProjectedSymmetry L u) = 2 * N₀ ↔ reducedForceBilin L u = 0`. -/
theorem finrank_jetProjectedSymmetry_eq_two_mul_iff [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {u : E × E} (hL : ContDiffAt ℝ 2 L u) :
    Module.finrank ℝ (jetProjectedSymmetry L u) = 2 * Module.finrank ℝ (hessianKer L u) ↔
      reducedForceBilin L u = 0 := by
  rw [jetProjectedSymmetry_eq_omegaLKer hL, finrank_omegaLKer_eq_two_mul_iff hL]
end JetProjectedSymmetry

section CounterexampleErratum2
/-- Second-class Lagrangian `L((q₁, q₂, q₃), (v₁, v₂, v₃)) = (1/2) v₁² + (1/2)(q₂ v₃ - q₃ v₂)`. -/
noncomputable def secondClassAlmostRegularLagrangian (u : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ :=
  (1 / 2 : ℝ) * u.2.1 ^ 2 + (1 / 2 : ℝ) * (u.1.2.1 * u.2.2.2 - u.1.2.2 * u.2.2.1)
theorem secondClassAlmostRegularLagrangian_def (u : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    secondClassAlmostRegularLagrangian u =
      (1 / 2 : ℝ) * u.2.1 ^ 2 + (1 / 2 : ℝ) * (u.1.2.1 * u.2.2.2 - u.1.2.2 * u.2.2.1) := by rfl
@[simp, grind =] theorem secondClassAlmostRegularLagrangian_apply (q v : ℝ × ℝ × ℝ) :
    secondClassAlmostRegularLagrangian (q, v) =
      (1 / 2 : ℝ) * v.1 ^ 2 + (1 / 2 : ℝ) * (q.2.1 * v.2.2 - q.2.2 * v.2.1) := by rfl
private noncomputable def π₂3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))
private noncomputable def π₃3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))
private noncomputable def secondClassBilin : (ℝ × ℝ × ℝ) →L[ℝ] StrongDual ℝ (ℝ × ℝ × ℝ) :=
  (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).smulRight π₃3).comp π₂3 -
    (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).smulRight π₂3).comp π₃3
private theorem secondClass_eq_model : secondClassAlmostRegularLagrangian =
    semiregularModel (fst ℝ ℝ (ℝ × ℝ)) secondClassBilin := funext fun _ ↦ by
  simp only [secondClassAlmostRegularLagrangian_def, semiregularModel, secondClassBilin, π₂3, π₃3,
    sub_apply, comp_apply, smulRight_apply, smul_apply, coe_id', id_eq, coe_fst', coe_snd',
    smul_eq_mul]; ring
private theorem contDiff_secondClass : ContDiff ℝ ∞ secondClassAlmostRegularLagrangian :=
  secondClass_eq_model ▸ contDiff_semiregularModel _ secondClassBilin
private theorem forceBilin_secondClass (u) (w₁ w₂ : ℝ × ℝ × ℝ) :
    lagrangianForceBilin secondClassAlmostRegularLagrangian u w₁ w₂ =
      w₁.2.2 * w₂.2.1 - w₁.2.1 * w₂.2.2 := by
  rw [lagrangianForceBilin_apply, secondClass_eq_model, lagrangianMixedDeriv_semiregularModel,
    lagrangianMixedDeriv_semiregularModel]
  simp only [secondClassBilin, π₂3, π₃3, sub_apply, comp_apply, smulRight_apply, smul_apply,
    coe_id', id_eq, coe_fst', coe_snd', smul_eq_mul]; ring
/-- Exact Hessian kernel `hessianKer secondClassAlmostRegularLagrangian u = ⊥ × ⊤` (`z.1 = 0`). -/
theorem hessianKer_secondClassAlmostRegularLagrangian (u) :
    hessianKer secondClassAlmostRegularLagrangian u =
      (⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ (ℝ × ℝ)) := by
  rw [secondClass_eq_model]; exact hessianKer_semiregularModel_fst secondClassBilin u
/-- Nonvanishing reduced force bilinear form `F̄ ≠ 0` for `secondClassAlmostRegularLagrangian`. -/
theorem reducedForceBilin_secondClassAlmostRegularLagrangian_ne_zero (u) :
    reducedForceBilin secondClassAlmostRegularLagrangian u ≠ 0 := by
  intro h0; have hval : reducedForceBilin secondClassAlmostRegularLagrangian u
      ⟨(0, 1, 0), by simp [hessianKer_secondClassAlmostRegularLagrangian]⟩
      ⟨(0, 0, 1), by simp [hessianKer_secondClassAlmostRegularLagrangian]⟩ = 0 := by rw [h0]; rfl
  simp only [reducedForceBilin_apply, forceBilin_secondClass] at hval; norm_num at hval
private theorem reducedHessianKer_secondClass (u) :
    reducedHessianKer secondClassAlmostRegularLagrangian u = ⊥ := by
  ext ⟨c₁, c₂, c₃⟩; simp only [mem_reducedHessianKer_iff,
    hessianKer_secondClassAlmostRegularLagrangian, Submodule.mem_prod, Submodule.mem_bot,
    Submodule.mem_top, and_true, forceBilin_secondClass, Prod.mk_eq_zero]
  exact ⟨fun ⟨hc₁, hz⟩ ↦ ⟨hc₁, by simpa using hz (0, 0, 1) rfl,
    by have h := hz (0, 1, 0) rfl; linarith⟩,
    fun ⟨hc₁, hc₂, hc₃⟩ ↦ ⟨hc₁, fun _ _ ↦ by simp [hc₂, hc₃]⟩⟩
@[simp] theorem finrank_reducedHessianKer_secondClassAlmostRegularLagrangian (u) :
    Module.finrank ℝ (reducedHessianKer secondClassAlmostRegularLagrangian u) = 0 := by
  rw [reducedHessianKer_secondClass, finrank_bot]
private theorem finrank_omegaLKer_secondClass (u) :
    Module.finrank ℝ (omegaLKer secondClassAlmostRegularLagrangian u) = 2 := by
  rw [finrank_omegaLKer (contDiff_secondClass.contDiffAt.of_le (by simp)),
    finrank_reducedHessianKer_secondClassAlmostRegularLagrangian, add_zero, secondClass_eq_model,
    finrank_hessianKer_semiregularModel_fst, Module.finrank_prod, Module.finrank_self]
@[simp] theorem finrank_jetProjectedSymmetry_secondClassAlmostRegularLagrangian (u) :
    Module.finrank ℝ (jetProjectedSymmetry secondClassAlmostRegularLagrangian u) = 2 := by
  rw [jetProjectedSymmetry_eq_omegaLKer (contDiff_secondClass.contDiffAt.of_le (by simp)),
    finrank_omegaLKer_secondClass]
/-- Global almost-regularity of `secondClassAlmostRegularLagrangian` (`N₀ = 2`). -/
theorem isAlmostRegularLagrangianOn_secondClassAlmostRegularLagrangian :
    IsAlmostRegularLagrangianOn secondClassAlmostRegularLagrangian univ 2 := by
  have h := isAlmostRegular_semiregularModel_fst secondClassBilin (M := 2) fun u ↦
    secondClass_eq_model ▸ finrank_omegaLKer_secondClass u
  rwa [← secondClass_eq_model, Module.finrank_prod, Module.finrank_self] at h
/-- Explicit 4-parameter family `t ↦ (q₁ + v₁ * t, q₂, q₃)` of Euler–Lagrange trajectories. -/
theorem affine_isEulerLagrangeTrajectoryOn_secondClass (q₁ q₂ q₃ v₁ : ℝ) :
    IsEulerLagrangeTrajectoryOn secondClassAlmostRegularLagrangian univ
      (fun t ↦ (q₁ + v₁ * t, q₂, q₃)) := by
  let γ (t : ℝ) : ℝ × ℝ × ℝ := (q₁ + v₁ * t, q₂, q₃)
  have hdγ (s : ℝ) : HasDerivAt γ (v₁, 0, 0) s :=
    ((((hasDerivAt_id s).const_mul v₁).const_add q₁).congr_deriv (mul_one v₁)).prodMk
      ((hasDerivAt_const s q₂).prodMk (hasDerivAt_const s q₃))
  have hderiv1 : deriv γ = fun _ ↦ (v₁, 0, 0) := funext fun s ↦ (hdγ s).deriv
  intro t _; refine ⟨(hdγ t).differentiableAt, hderiv1 ▸ differentiableAt_const _, ?_⟩
  rw [hderiv1, deriv_const]; refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [secondClass_eq_model, eulerLagrangeJetOp_semiregularModel]
  simp [π₂3, π₃3, secondClassBilin]
end CounterexampleErratum2
end Papers.arxiv_2006_02614
