module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Khatana, Murti V. Salapaka,
   "DC-DistADMM: ADMM Algorithm for Constrained Distributed Optimization over Directed Graphs",
   arXiv:2003.13742 (v7), https://arxiv.org/abs/2003.13742, DOI:
   https://doi.org/10.1109/TAC.2022.3221856. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_13742.SublinearRate
public import PaperLib.Optimization.FirstOrder.StrongSmooth

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Geometric Rate of Convergence (`r = 0, m = 0` Specialization) (Section IV.B & Appendix J)

This module formalizes the geometric (linear) convergence analysis of DC-DistADMM from Section IV.B
and Appendix J of Vivek Khatana and Murti V. Salapaka, *"DC-DistADMM: ADMM Algorithm for
Constrained Distributed Optimization over Directed Graphs"*, `arXiv:2003.13742v7` (IEEE
Transactions on Automatic Control, 2022; DOI `10.1109/TAC.2022.3221856`), under standard Lean
axioms:
- Section 1: `paperLyapunov`, `linearContractDelta`, and Remark 3.
- Section 2: `grad_eq_of_mem_subdifferential_of_mem_interior`, Assumption 5 network bounds
  (`network_restricted_strong_convex_of_agents`, `network_hasLipschitzGrad_of_agents`),
  `young_split_ineq`, and `unique_primal_saddle_of_restricted_strong`.
- Section 3: `thm_linearrate_unconstrained` (`r = 0, m = 0` sharp positive specialization on the
  closed-left interval `[1 / (1 + Δ), 1)`) and `thm_linearrate_unconstrained_witness`.
  (Case-2 disproofs of general Theorem 5 `\label{thm:linearrate}` live in
  `Papers.arxiv_2003_13742.LinearCounterexamples`.)

## Source correspondence
- `Arxiv_after_final_submission.tex` (`arXiv:2003.13742v7`):
  Section IV.B (`L1019-1053`), Appendix J (`L1626-1748`).
-/

public section

namespace Papers.arxiv_2003_13742

open Filter Topology Finset
open scoped InnerProductSpace

/-! ### 1. Lyapunov energy `s_k`, contraction factor `Δ`, and Remark 3 -/

section LyapunovAndRemark

variable {V : Type*} [Fintype V] {p m r : ℕ}

/-- Agent solution residual Lyapunov energy
`s_k = (γ / 2) ‖x - x^*‖² + (1 / (2γ)) ‖λ - λ^*‖² + (1 / (2γ)) ‖μ - μ^*‖²`
(`Arxiv_after_final_submission.tex:1028`). -/
noncomputable def paperLyapunov (γ : ℝ) (xStar lamStar : NetworkSpace V (p + m))
    (muStar : NetworkSpace V r) (x lam : NetworkSpace V (p + m)) (mu : NetworkSpace V r) : ℝ :=
  (γ / 2) * ‖x - xStar‖ ^ 2 + (1 / (2 * γ)) * ‖lam - lamStar‖ ^ 2 +
    (1 / (2 * γ)) * ‖mu - muStar‖ ^ 2

/-- Definitional unfolding of `paperLyapunov`. -/
theorem paperLyapunov_def (γ : ℝ) (xStar lamStar : NetworkSpace V (p + m))
    (muStar : NetworkSpace V r) (x lam : NetworkSpace V (p + m)) (mu : NetworkSpace V r) :
    paperLyapunov γ xStar lamStar muStar x lam mu = (γ / 2) * ‖x - xStar‖ ^ 2 +
      (1 / (2 * γ)) * ‖lam - lamStar‖ ^ 2 + (1 / (2 * γ)) * ‖mu - muStar‖ ^ 2 := by rfl

@[simp, grind =]
theorem paperLyapunov_self (γ : ℝ) (xStar lamStar : NetworkSpace V (p + m))
    (muStar : NetworkSpace V r) :
    paperLyapunov γ xStar lamStar muStar xStar lamStar muStar = 0 := by simp [paperLyapunov_def]

/-- Nonnegativity of `paperLyapunov` whenever `0 ≤ γ`. -/
theorem paperLyapunov_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (xStar lamStar : NetworkSpace V (p + m))
    (muStar : NetworkSpace V r) (x lam : NetworkSpace V (p + m)) (mu : NetworkSpace V r) :
    0 ≤ paperLyapunov γ xStar lamStar muStar x lam mu := by rw [paperLyapunov_def]; positivity

/-- Contraction parameter `Δ := (1 - 1 / δ) * min 1 ν` (`Arxiv_after_final_submission.tex:1028`).
-/
noncomputable def linearContractDelta (δ ν : ℝ) : ℝ := (1 - 1 / δ) * min 1 ν

/-- Definitional unfolding of `linearContractDelta`. -/
theorem linearContractDelta_def (δ ν : ℝ) :
    linearContractDelta δ ν = (1 - 1 / δ) * min 1 ν := by rfl

/-- Positivity of `linearContractDelta δ ν` for `1 < δ` and `0 < ν`. -/
theorem linearContractDelta_pos {δ ν : ℝ} (hδ : 1 < δ) (hν : 0 < ν) :
    0 < linearContractDelta δ ν :=
  linearContractDelta_def δ ν ▸
    mul_pos (sub_pos.mpr (div_lt_one (zero_lt_one.trans hδ) |>.mpr hδ)) (lt_min zero_lt_one hν)

/-- Remark 3 upper bound (`\label{rem:rho_interval}`, `Arxiv_after_final_submission.tex:1046`):
`1 - 1 / δ ≤ 1 / 2` whenever `1 < δ ≤ 1 + 2 σ γ / (L² + γ²)` and `0 < σ ≤ L`, `0 < γ`. -/
theorem linear_delta_upper_le_half {σ L γ δ : ℝ} (_hσ : 0 < σ) (hL : 0 < L) (hγ : 0 < γ)
    (hσL : σ ≤ L) (hδ : δ ∈ Set.Ioc 1 (1 + 2 * σ * γ / (L ^ 2 + γ ^ 2))) :
    1 - 1 / δ ≤ 1 / 2 := by
  have hamgm : 2 * σ * γ ≤ L ^ 2 + γ ^ 2 := by
    have h1 : 2 * σ * γ ≤ 2 * L * γ := by nlinarith
    linarith [sq_nonneg (L - γ)]
  have hfrac : 2 * σ * γ / (L ^ 2 + γ ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr hamgm
  have hinv : 1 / 2 ≤ 1 / δ := one_div_le_one_div_of_le (zero_lt_one.trans hδ.1)
    (hδ.2.trans (by linarith))
  linarith

/-- Remark 3 interval (`\label{rem:rho_interval}`, `Arxiv_after_final_submission.tex:1050`):
`2 / 3 ≤ 1 / (1 + Δ) < 1`. -/
theorem one_div_one_add_delta_bounds {σ L γ δ ν : ℝ} (hσ : 0 < σ) (hL : 0 < L) (hγ : 0 < γ)
    (hσL : σ ≤ L) (hν : 0 < ν) (hδ : δ ∈ Set.Ioc 1 (1 + 2 * σ * γ / (L ^ 2 + γ ^ 2))) :
    2 / 3 ≤ 1 / (1 + linearContractDelta δ ν) ∧ 1 / (1 + linearContractDelta δ ν) < 1 := by
  have hΔ_pos := linearContractDelta_pos hδ.1 hν
  have hhalf := linear_delta_upper_le_half hσ hL hγ hσL hδ
  have h1 : 0 < 1 - 1 / δ := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hδ.1)).mpr hδ.1)
  have hΔ_le : linearContractDelta δ ν ≤ 1 / 2 := by
    rw [linearContractDelta_def]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) h1.le).trans (by linarith)
  refine ⟨?_, (div_lt_one (by linarith)).mpr (by linarith)⟩
  rw [le_div_iff₀ (by linarith)]; linarith

end LyapunovAndRemark

/-! ### 2. Interior subgradient equality & network Assumption 5 -/

section InteriorAndNetworkAssump

/-- At any interior point `x ∈ interior X`, every subgradient of `agentExtendedObj f X 0`
coincides with the Fréchet gradient `g_x` of `f`. -/
theorem grad_eq_of_mem_subdifferential_of_mem_interior {p : ℕ} {f : AgentSpace p → ℝ}
    {X : Set (AgentSpace p)} {x : AgentSpace (p + 0)} {g_x : AgentSpace p}
    {v : AgentSpace (p + 0)} (hf : HasFDerivAt f (innerSL ℝ g_x) x) (hx : x ∈ interior X)
    (hv : v ∈ TauCeti.subdifferential (innerₗ (AgentSpace (p + 0)))
      (agentExtendedObj f X 0) x) : v = g_x := by
  let ψ : AgentSpace p → ℝ := fun z ↦ f z - ⟪v, z⟫_ℝ
  have hloc : IsLocalMin ψ x := by
    refine Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hx) fun z hz ↦ ?_
    have hmem : ∀ {w : AgentSpace p}, w ∈ X → w ∈ agentConstraintSet X 0 := fun {w} hw ↦ by
      rw [mem_agentConstraintSet_iff, splitHead_zero_eq_id]
      exact ⟨hw, Subsingleton.elim (splitTail p 0 _) (0 : AgentSpace 0) ▸ zero_mem_nonnegOrthant 0⟩
    have hle := TauCeti.add_le_of_mem_subdifferential (innerₗ (AgentSpace (p + 0))) hv z
    rw [agentExtendedObj_of_mem (hmem (interior_subset hx)), agentExtendedObj_of_mem (hmem hz),
      splitHead_zero_eq_id, splitHead_zero_eq_id, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    simp only [innerₗ_apply_apply, inner_sub_left] at hle
    rw [real_inner_comm v z, real_inner_comm v x] at hle
    change ψ x ≤ ψ z; dsimp only [ψ]; linarith
  have hd : HasFDerivAt ψ (innerSL ℝ (g_x - v)) x :=
    (hf.sub (innerSL ℝ v).hasFDerivAt).congr_fderiv (by ext w; simp)
  have hinner0 : ⟪g_x - v, g_x - v⟫_ℝ = 0 := by
    have h1 := DFunLike.congr_fun (hloc.hasFDerivAt_eq_zero hd) (g_x - v)
    rwa [innerSL_apply_apply] at h1
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hinner0)).symm

/-- Network restricted strong convexity aggregated from
local `IsRestrictedStronglyConvexOn` predicates (`m = 0`). -/
theorem network_restricted_strong_convex_of_agents {V : Type*} [Fintype V] {p : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {g : V → AgentSpace p → AgentSpace p} {σ_i : V → ℝ} {σ : ℝ}
    {xStar : NetworkSpace V (p + 0)}
    (hf : ∀ i : V, IsRestrictedStronglyConvexOn (xStar i) (X i) (σ_i i) (fTilde i) (g i))
    (hσ : ∀ i : V, σ ≤ σ_i i)
    {x : NetworkSpace V (p + 0)} (hx : x ∈ productConstraintSet X 0) :
    σ * ‖x - xStar‖ ^ 2 ≤
      ⟪toNetwork (fun i ↦ g i (x i)) - toNetwork (fun i ↦ g i (xStar i)), x - xStar⟫_ℝ := by
  rw [network_norm_sq, Finset.mul_sum, network_inner_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hxi : x i ∈ X i := by
    have hi := mem_productConstraintSet_iff.mp hx i
    rw [mem_agentConstraintSet_iff, splitHead_zero_eq_id] at hi; exact hi.1
  simpa [PiLp.sub_apply, toNetwork_apply] using
    (mul_le_mul_of_nonneg_right (hσ i) (sq_nonneg _)).trans ((hf i).restricted_strong (x i) hxi)

/-- Network Lipschitz gradient bound aggregated from local `TauCeti.HasLipschitzGrad` predicates. -/
theorem network_hasLipschitzGrad_of_agents {V : Type*} [Fintype V] {p : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {g : V → AgentSpace p → AgentSpace p}
    {L_i : V → ℝ} {L : ℝ} (hf : ∀ i : V, TauCeti.HasLipschitzGrad (L_i i) (fTilde i) (g i))
    (hL : ∀ i : V, L_i i ≤ L) (x y : NetworkSpace V p) :
    ‖toNetwork (fun i ↦ g i (x i)) - toNetwork (fun i ↦ g i (y i))‖ ≤ L * ‖x - y‖ := by
  rcases isEmpty_or_nonempty V with hE | ⟨⟨i₀⟩⟩
  · simp [Subsingleton.elim (toNetwork (fun i ↦ g i (x i)) - toNetwork (fun i ↦ g i (y i))) 0,
      Subsingleton.elim (x - y) 0]
  · have hL_nn : 0 ≤ L := (hf i₀).nonneg.trans (hL i₀)
    have hsq : ‖toNetwork (fun i ↦ g i (x i)) - toNetwork (fun i ↦ g i (y i))‖ ^ 2 ≤
        (L * ‖x - y‖) ^ 2 := by
      rw [network_norm_sq, mul_pow, network_norm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [PiLp.sub_apply, toNetwork_apply]
      have hle := ((hf i).lipschitz (x i) (y i)).trans
        (mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _))
      simpa [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL_nn (norm_nonneg _))).2 hle
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL_nn (norm_nonneg _))).1 hsq

/-- Young's splitting inequality (`Arxiv_after_final_submission.tex:1659, 1675`):
`(1 - 1 / δ) * ‖r‖ ^ 2 ≤ ‖q + r‖ ^ 2 + (δ - 1) * ‖q‖ ^ 2` for `δ > 1`. -/
theorem young_split_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ : ℝ} (hδ : 1 < δ) (q r : E) :
    (1 - 1 / δ) * ‖r‖ ^ 2 ≤ ‖q + r‖ ^ 2 + (δ - 1) * ‖q‖ ^ 2 := by
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ
  have hsq : 0 ≤ ‖δ • q + r‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hδ_pos.le, real_inner_smul_left] at hsq
  have hid : ‖q + r‖ ^ 2 + (δ - 1) * ‖q‖ ^ 2 - (1 - 1 / δ) * ‖r‖ ^ 2 =
      δ⁻¹ * (δ ^ 2 * ‖q‖ ^ 2 + 2 * (δ * ⟪q, r⟫_ℝ) + ‖r‖ ^ 2) := by
    rw [norm_add_sq_real]; field_simp [hδ_pos.ne']; ring
  linarith [mul_nonneg (inv_nonneg.mpr hδ_pos.le) hsq]

private lemma restricted_strong_convex_midpoint_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {xStar : E} {C : Set E} {σ : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsRestrictedStronglyConvexOn xStar C σ f g) {z : E} (hz : z ∈ C) :
    ⟪g xStar, z - xStar⟫_ℝ + (σ / 4) * ‖z - xStar‖ ^ 2 ≤ f z - f xStar := by
  let m : E := (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • z
  have hm_sub : m - xStar = (1 / 2 : ℝ) • (z - xStar) := by dsimp only [m]; rw [smul_sub]; module
  have hzm : z - m = (1 / 2 : ℝ) • (z - xStar) := by dsimp only [m]; rw [smul_sub]; module
  have h1 := hf.convex_obj.add_inner_le_of_hasFDerivAt (hf.hasFDerivAt xStar) m
  have h2 := hf.convex_obj.add_inner_le_of_hasFDerivAt (hf.hasFDerivAt m) z
  have h3 := hf.restricted_strong m (hf.convex_set hf.xStar_mem hz (by norm_num) (by norm_num)
    (by norm_num))
  have hnorm : ‖m - xStar‖ ^ 2 = (1 / 4 : ℝ) * ‖z - xStar‖ ^ 2 := by
    rw [hm_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  rw [hnorm] at h3; rw [hm_sub, real_inner_smul_right] at h1
  rw [hzm, real_inner_smul_right, show ⟪g m, z - xStar⟫_ℝ =
    ⟪g xStar, z - xStar⟫_ℝ + 2 * ⟪g m - g xStar, m - xStar⟫_ℝ by
      rw [hm_sub, real_inner_smul_right, inner_sub_left]; ring] at h2
  linarith

/-- Uniqueness of the primal saddle-point coordinate under Assumption 5 when `xStar` lies in
the componentwise interior (`Arxiv_after_final_submission.tex:1024-1026`). -/
theorem unique_primal_saddle_of_restricted_strong {V : Type*} [Fintype V] {p r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + 0) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {g : V → AgentSpace p → AgentSpace p} {σ_i : V → ℝ}
    {xStar yStar lamStar : NetworkSpace V (p + 0)} {muStar : NetworkSpace V r}
    {xInf yInf lamInf : NetworkSpace V (p + 0)} {muInf : NetworkSpace V r}
    (hsadStar : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
    (hsadInf : IsDcSaddlePoint fTilde X A b xInf yInf lamInf muInf)
    (hstrong : ∀ i : V, IsRestrictedStronglyConvexOn (xStar i) (X i) (σ_i i) (fTilde i) (g i))
    (hxStar_int : ∀ i : V, xStar i ∈ interior (X i)) :
    xInf = xStar := by
  obtain ⟨hxyS, ⟨x₀S, hx₀S⟩, hAxS, hsumS, _, hxsubS, hxS_mem, hminS⟩ :=
    isDcSaddlePoint_props hsadStar
  obtain ⟨hxyI, ⟨x₀I, hx₀I⟩, hAxI, _, _, _, hxI_mem, hminI⟩ := isDcSaddlePoint_props hsadInf
  have hF_eq : networkFiniteObj fTilde xInf = networkFiniteObj fTilde xStar := le_antisymm
    (hminI xStar ⟨hxS_mem, hxyS ▸ hsadStar.y_mem⟩ hAxS)
    (hminS xInf ⟨hxI_mem, hxyI ▸ hsadInf.y_mem⟩ hAxI)
  have hg_star : ∀ i : V, g i (xStar i) = -(lamStar i + (A i).adjoint (muStar i)) := fun i ↦
    (grad_eq_of_mem_subdifferential_of_mem_interior ((hstrong i).hasFDerivAt (xStar i))
      (hxStar_int i) (hxsubS i)).symm
  have hsum_quad : ∑ i : V, (σ_i i / 4) * ‖xInf i - xStar i‖ ^ 2 ≤ 0 := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ by
      have hi := mem_productConstraintSet_iff.mp hxI_mem i
      rw [mem_agentConstraintSet_iff, splitHead_zero_eq_id] at hi
      have := restricted_strong_convex_midpoint_sub_le (hstrong i) hi.1
      rwa [hg_star i] at this
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
    have hF_diff : ∑ i : V, fTilde i (xInf i) - ∑ i : V, fTilde i (xStar i) = 0 := by
      simpa [networkFiniteObj_apply, splitHead_zero_eq_id] using sub_eq_zero.mpr hF_eq
    have hlam_inner : ∑ i : V, ⟪lamStar i, xInf i - xStar i⟫_ℝ = 0 := by
      have hc : ∀ i : V, xInf i - xStar i = x₀I - x₀S := fun i ↦ by
        simp [hx₀I, hx₀S, replicateVec_apply]
      simp_rw [hc, ← sum_inner, hsumS, inner_zero_left]
    have hmu_inner : ∑ i : V, ⟪(A i).adjoint (muStar i), xInf i - xStar i⟫_ℝ = 0 := by
      rw [show (∑ i : V, ⟪(A i).adjoint (muStar i), xInf i - xStar i⟫_ℝ) =
          ⟪(blockDiag A).adjoint muStar, xInf - xStar⟫_ℝ by
        rw [network_inner_eq_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← blockDiag_adjoint_apply, PiLp.sub_apply],
        ContinuousLinearMap.adjoint_inner_left, map_sub, hAxI, hAxS, sub_self, inner_zero_right]
    simp_rw [inner_neg_left, inner_add_left, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      hlam_inner, hmu_inner, add_zero, neg_zero] at hsum; linarith
  have hzero : ∀ i : V, ‖xInf i - xStar i‖ = 0 := fun i ↦ by
    have hle := (Finset.single_le_sum (f := fun j ↦ (σ_i j / 4) * ‖xInf j - xStar j‖ ^ 2)
      (fun j _ ↦ mul_nonneg (div_nonneg (hstrong j).sigma_pos.le (by norm_num))
        (sq_nonneg _)) (Finset.mem_univ i)).trans hsum_quad
    have hpos : 0 < σ_i i / 4 := div_pos (hstrong i).sigma_pos (by norm_num)
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖xInf i - xStar i‖])
  ext i j; rw [sub_eq_zero.mp (norm_eq_zero.mp (hzero i))]

end InteriorAndNetworkAssump

/-! ### 3. Theorem 5: geometric convergence rate -/

section LinearRateTheorem

section StepContraction

variable {V : Type*} [Fintype V] {p r : ℕ}
  {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
  {A : V → (AgentSpace (p + 0) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
  {g : V → AgentSpace p → AgentSpace p} {σ_i L_i : V → ℝ} {σ L γ δ ν : ℝ}
  {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + 0)} {mu : ℕ → NetworkSpace V r}
  {xStar yStar lamStar : NetworkSpace V (p + 0)} {muStar : NetworkSpace V r}

private lemma gradF_xStar_eq (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
    (hstrong : ∀ i : V, IsRestrictedStronglyConvexOn (xStar i) (X i) (σ_i i) (fTilde i) (g i))
    (hxStar_int : ∀ i : V, xStar i ∈ interior (X i)) :
    toNetwork (fun i ↦ g i (xStar i)) = -(lamStar + (blockDiag A).adjoint muStar) := by
  obtain ⟨_, _, _, _, _, hxsub, _, _⟩ := isDcSaddlePoint_props hsad; ext i j
  have hi := grad_eq_of_mem_subdifferential_of_mem_interior ((hstrong i).hasFDerivAt (xStar i))
    (hxStar_int i) (hxsub i)
  simp only [toNetwork_apply, PiLp.neg_apply, PiLp.add_apply]; rw [blockDiag_adjoint_apply]
  simpa [PiLp.neg_apply, PiLp.add_apply] using (congrArg (fun v : AgentSpace p ↦ v j) hi).symm

private lemma gradF_xSucc2_eq (hprob : StandingConvexProblem fTilde X)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    (hsmooth : ∀ i : V, TauCeti.HasLipschitzGrad (L_i i) (fTilde i) (g i))
    (k : ℕ) (hx_int : ∀ i : V, x (k + 2) i ∈ interior (X i)) :
    toNetwork (fun i ↦ g i (x (k + 2) i)) =
      -(lam (k + 2) + γ • (y (k + 2) - y (k + 1)) + (blockDiag A).adjoint (mu (k + 2))) := by
  ext i j
  have hi := grad_eq_of_mem_subdifferential_of_mem_interior
    ((hsmooth i).hasFDerivAt (x (k + 2) i)) (hx_int i) (isDcDistAdmmRun_x_subgrad hprob hrun (k +
      1) i)
  simp only [toNetwork_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
  rw [blockDiag_adjoint_apply]
  simpa [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] using
    (congrArg (fun v : AgentSpace p ↦ v j) hi).symm

private lemma three_point_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) :
    ⟪a - b, b - c⟫_ℝ = (1 / 2 : ℝ) * (‖c - a‖ ^ 2 - ‖b - a‖ ^ 2 - ‖b - c‖ ^ 2) := by
  have h := four_point_inner_identity a b b c
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_sub, norm_sub_rev a c, norm_sub_rev a b] at h
  linarith

end StepContraction

section UnconstrainedLinearRate

private lemma inner_replicateVec_lam_sub_lam {V : Type*} [Fintype V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + m)} {mu : ℕ → NetworkSpace V r}
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu) (z : AgentSpace (p + m)) (k : ℕ) :
    ⟪replicateVec V z, lam (k + 2) - lam (k + 1)⟫_ℝ =
      γ * ⟪replicateVec V z,
        consensusError γ (x (k + 2)) (lam (k + 1)) (y (k + 2)) -
        consensusError γ (x (k + 1)) (lam k) (y (k + 1))⟫_ℝ := by
  have h1 : ∑ i : V, lam (k + 1) i =
      γ • ∑ i : V, consensusError γ (x (k + 1)) (lam k) (y (k + 1)) i := by
    rw [hrun.lam_update k]; exact sum_dcDualUpdate_eq_sum_consensusError hrun.gamma_pos.ne' _ _ _
  have h2 : ∑ i : V, lam (k + 2) i =
      γ • ∑ i : V, consensusError γ (x (k + 2)) (lam (k + 1)) (y (k + 2)) i := by
    rw [hrun.lam_update (k + 1)]
    exact sum_dcDualUpdate_eq_sum_consensusError hrun.gamma_pos.ne' _ _ _
  rw [network_inner_eq_sum, network_inner_eq_sum]
  simp_rw [replicateVec_apply, PiLp.sub_apply, ← inner_sum, Finset.sum_sub_distrib, h1, h2,
    ← smul_sub, real_inner_smul_right]

private lemma lyapunov_norm_bounds {V : Type*} [Fintype V] {p : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x₀ lamInf yk lamk : NetworkSpace V (p + 0)) :
    let Vk := dcLyapunov γ x₀ lamInf (0 : NetworkSpace V 0) yk lamk 0
    γ * ‖yk - x₀‖ ≤ Real.sqrt (2 * γ) * Real.sqrt Vk ∧
      ‖lamk - lamInf‖ ≤ Real.sqrt (2 * γ) * Real.sqrt Vk := by
  intro Vk
  have hVk : Vk = (γ / 2) * ‖yk - x₀‖ ^ 2 + (1 / (2 * γ)) * ‖lamk - lamInf‖ ^ 2 := by
    dsimp only [Vk]; rw [dcLyapunov_def]; simp
  have hpy : 0 ≤ (γ / 2) * ‖yk - x₀‖ ^ 2 := by positivity
  have hpl : 0 ≤ (1 / (2 * γ)) * ‖lamk - lamInf‖ ^ 2 := by positivity
  have hrt : ∀ {t : ℝ}, 0 ≤ t → t ^ 2 ≤ 2 * γ * Vk →
      t ≤ Real.sqrt (2 * γ) * Real.sqrt Vk := fun {t} ht hsq ↦ by
    rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hsq
  refine ⟨hrt (mul_nonneg hγ.le (norm_nonneg _)) ?_, hrt (norm_nonneg _) ?_⟩
  · rw [show (γ * ‖yk - x₀‖) ^ 2 = (2 * γ) * ((γ / 2) * ‖yk - x₀‖ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [show ‖lamk - lamInf‖ ^ 2 = (2 * γ) * ((1 / (2 * γ)) * ‖lamk - lamInf‖ ^ 2) by
      field_simp [hγ.ne']]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma gradF_diff_unconstrained {V : Type*} [Fintype V] {p : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + 0) →L[ℝ] AgentSpace 0)} {b : V → AgentSpace 0}
    {g : V → AgentSpace p → AgentSpace p} {σ_i L_i : V → ℝ} {γ : ℝ}
    {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + 0)} {mu : ℕ → NetworkSpace V 0}
    {x₀ yInf lamInf : NetworkSpace V (p + 0)} {muInf : NetworkSpace V 0}
    (hprob : StandingConvexProblem fTilde X)
    (hsad : IsDcSaddlePoint fTilde X A b x₀ yInf lamInf muInf)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    (hstrong : ∀ i : V, IsRestrictedStronglyConvexOn (x₀ i) (X i) (σ_i i) (fTilde i) (g i))
    (hsmooth : ∀ i : V, TauCeti.HasLipschitzGrad (L_i i) (fTilde i) (g i))
    (hx₀_int : ∀ i : V, x₀ i ∈ interior (X i)) (k : ℕ)
    (hx_int : ∀ i : V, x (k + 2) i ∈ interior (X i)) :
    toNetwork (fun i ↦ g i (x (k + 2) i)) - toNetwork (fun i ↦ g i (x₀ i)) =
      (lamInf - lam (k + 2)) - γ • (y (k + 2) - y (k + 1)) := by
  have hg1 := gradF_xStar_eq hsad hstrong hx₀_int
  have hg2 := gradF_xSucc2_eq hprob hrun hsmooth k hx_int
  simp only [Subsingleton.elim muInf 0, Subsingleton.elim (mu (k + 2)) 0, map_zero, add_zero]
    at hg1 hg2
  ext i j
  have h1 := congrArg (fun v : NetworkSpace V (p + 0) ↦ v i j) hg1
  have h2 := congrArg (fun v : NetworkSpace V (p + 0) ↦ v i j) hg2
  simp only [toNetwork_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at h1 h2 ⊢
  linarith

private lemma unconstrained_step_drop_le {V : Type*} [Fintype V] {p : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + 0) →L[ℝ] AgentSpace 0)} {b : V → AgentSpace 0}
    {g : V → AgentSpace p → AgentSpace p} {σ_i L_i : V → ℝ} {σ γ ρ : ℝ}
    {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + 0)} {mu : ℕ → NetworkSpace V 0}
    {x₀ lamInf : NetworkSpace V (p + 0)} {muInf : NetworkSpace V 0}
    (hprob : StandingConvexProblem fTilde X)
      (hsad : IsDcSaddlePoint fTilde X A b x₀ x₀ lamInf muInf)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    (hstrong : ∀ i : V, IsRestrictedStronglyConvexOn (x₀ i) (X i) (σ_i i) (fTilde i) (g i))
    (hsmooth : ∀ i : V, TauCeti.HasLipschitzGrad (L_i i) (fTilde i) (g i))
    (hσ_le : ∀ i : V, σ ≤ σ_i i) (hx₀_int : ∀ i : V, x₀ i ∈ interior (X i))
    (hρ_pos : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : ∀ k : ℕ, ε k = ρ ^ k)
    (k : ℕ) (hx_int : ∀ i : V, x (k + 2) i ∈ interior (X i)) :
    let Vseq : ℕ → ℝ := fun t ↦ dcLyapunov γ x₀ lamInf (0 : NetworkSpace V 0) (y t) (lam t) 0
    let n : ℝ := (Fintype.card V : ℝ)
    σ * ‖x (k + 2) - x₀‖ ^ 2 + (γ / 2) * ‖y (k + 2) - y (k + 1)‖ ^ 2 +
        (1 / (2 * γ)) * ‖lam (k + 2) - lam (k + 1)‖ ^ 2 ≤
      Vseq (k + 1) - Vseq (k + 2) +
        (6 * Real.sqrt (2 * γ) * Real.sqrt n) * ρ ^ (k + 1) * Real.sqrt (Vseq (k + 2)) +
        (4 * Real.sqrt (2 * γ) * Real.sqrt n) * ρ ^ (k + 1) * Real.sqrt (Vseq (k + 1)) +
        (4 * γ * n) * (ρ ^ (k + 1)) ^ 2 := by
  intro Vseq n
  have hγ := hrun.gamma_pos
  obtain ⟨_, _, _, _, hlam_sad, _, _, _⟩ := isDcSaddlePoint_props hsad
  have hx2_mem : x (k + 2) ∈ productConstraintSet X 0 := mem_productConstraintSet_iff.mpr fun i ↦
    ((isDcXUpdate_def _ _ _ _ _ _ _ _ _).mp (hrun.x_update (k + 1) i)).1
  have hstrong_net := network_restricted_strong_convex_of_agents hstrong hσ_le hx2_mem
  have hgrad_diff := gradF_diff_unconstrained hprob hsad hrun hstrong hsmooth hx₀_int k hx_int
  set yBar1 := exactYOpt γ (x (k + 1)) (lam k); set yBar2 := exactYOpt γ (x (k + 2)) (lam (k + 1))
  set e1 := consensusError γ (x (k + 1)) (lam k) (y (k + 1))
  set e2 := consensusError γ (x (k + 2)) (lam (k + 1)) (y (k + 2))
  have hlam_eq : lam (k + 2) - lam (k + 1) = γ • (x (k + 2) - y (k + 2)) := by
    rw [hrun.lam_update (k + 1), dcDualUpdate_def]; abel
  have hlam_y_mono : ⟪lamInf - lam (k + 2), y (k + 2) - x₀⟫_ℝ ≤
      ⟪e2, lam (k + 2) - lamInf⟫_ℝ - γ * ⟪e2, y (k + 2) - x₀⟫_ℝ := by
    have h1 := TauCeti.add_le_of_mem_subdifferential (innerₗ (NetworkSpace V (p + 0)))
      (dcDualUpdate_exactYOpt_mem_subdiff_consensusZero hγ.ne' (x (k + 2)) (lam (k + 1))) x₀
    have h2 := TauCeti.add_le_of_mem_subdifferential (innerₗ (NetworkSpace V (p + 0)))
      hlam_sad yBar2
    rw [epsConsensusIndicator_of_mem (exactYOpt_mem_epsConsensusSet le_rfl γ _ _),
      epsConsensusIndicator_of_mem hsad.y_mem, zero_add, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at h1
    rw [epsConsensusIndicator_of_mem hsad.y_mem,
      epsConsensusIndicator_of_mem (exactYOpt_mem_epsConsensusSet le_rfl γ _ _),
      zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h2
    have h1' : 0 ≤ ⟪yBar2 - x₀, lam (k + 2) - γ • e2⟫_ℝ := by
      rw [show lam (k + 2) - γ • e2 = dcDualUpdate γ (x (k + 2)) yBar2 (lam (k + 1)) by
        dsimp only [e2]; rw [hrun.lam_update (k + 1), dcDualUpdate_def, dcDualUpdate_def,
          consensusError_def]; module]
      change ⟪x₀ - yBar2, _⟫_ℝ ≤ 0 at h1
      rwa [show x₀ - yBar2 = -(yBar2 - x₀) by abel, inner_neg_left, neg_nonpos] at h1
    have hybar : yBar2 - x₀ = (y (k + 2) - x₀) + e2 := by
      dsimp only [e2]; rw [consensusError_def]; abel
    rw [inner_sub_right, real_inner_smul_right] at h1'
    have hge : 0 ≤ ⟪(y (k + 2) - x₀) + e2, lam (k + 2) - lamInf⟫_ℝ - γ * ⟪yBar2 - x₀, e2⟫_ℝ := by
      rw [← hybar, inner_sub_right]; linarith [show ⟪yBar2 - x₀, lamInf⟫_ℝ ≤ 0 from h2]
    rw [inner_add_left, hybar, inner_add_left, real_inner_self_eq_norm_sq,
      show ⟪y (k + 2) - x₀, e2⟫_ℝ = ⟪e2, y (k + 2) - x₀⟫_ℝ from real_inner_comm _ _] at hge
    have hrev : ⟪y (k + 2) - x₀, lam (k + 2) - lamInf⟫_ℝ =
        -⟪lamInf - lam (k + 2), y (k + 2) - x₀⟫_ℝ := by
      rw [real_inner_comm, show lam (k + 2) - lamInf = -(lamInf - lam (k + 2)) by abel,
        inner_neg_left]
    linarith [show 0 ≤ γ * ‖e2‖ ^ 2 by positivity]
  have hx_split : x (k + 2) - x₀ = (y (k + 2) - x₀) + γ⁻¹ • (lam (k + 2) - lam (k + 1)) := by
    rw [hlam_eq, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]; abel
  have hinner_id :
      ⟪lamInf - lam (k + 2), x (k + 2) - x₀⟫_ℝ - γ * ⟪y (k + 2) - y (k + 1), x (k + 2) - x₀⟫_ℝ =
        ⟪lamInf - lam (k + 2), y (k + 2) - x₀⟫_ℝ +
        (1 / γ) * ⟪lamInf - lam (k + 2), lam (k + 2) - lam (k + 1)⟫_ℝ +
        γ * ⟪x₀ - y (k + 2), y (k + 2) - y (k + 1)⟫_ℝ -
        ⟪y (k + 2) - y (k + 1), lam (k + 2) - lam (k + 1)⟫_ℝ := by
    conv_lhs => rw [hx_split]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, one_div,
      show ⟪y (k + 2) - y (k + 1), y (k + 2) - x₀⟫_ℝ =
        ⟪y (k + 2) - x₀, y (k + 2) - y (k + 1)⟫_ℝ from real_inner_comm _ _,
      show y (k + 2) - x₀ = -(x₀ - y (k + 2)) by abel, inner_neg_left]
    have hmul : γ * (γ⁻¹ * ⟪y (k + 2) - y (k + 1), lam (k + 2) - lam (k + 1)⟫_ℝ) =
        ⟪y (k + 2) - y (k + 1), lam (k + 2) - lam (k + 1)⟫_ℝ := by field_simp [hγ.ne']
    linarith
  have h3pt : (1 / γ) * ⟪lamInf - lam (k + 2), lam (k + 2) - lam (k + 1)⟫_ℝ +
        γ * ⟪x₀ - y (k + 2), y (k + 2) - y (k + 1)⟫_ℝ =
      Vseq (k + 1) - Vseq (k + 2) - (γ / 2) * ‖y (k + 2) - y (k + 1)‖ ^ 2 -
        (1 / (2 * γ)) * ‖lam (k + 2) - lam (k + 1)‖ ^ 2 := by
    rw [three_point_inner, three_point_inner]
    dsimp only [Vseq]; rw [dcLyapunov_def, dcLyapunov_def]; simp; field_simp [hγ.ne']; ring
  have hylam_cross : -⟪y (k + 2) - y (k + 1), lam (k + 2) - lam (k + 1)⟫_ℝ =
      -γ * ⟪yBar2 - yBar1, e2 - e1⟫_ℝ + ⟪e2 - e1, lam (k + 2) - lam (k + 1)⟫_ℝ := by
    have hrep : yBar2 - yBar1 = replicateVec V (networkMeanVec (x (k + 2) + γ⁻¹ • lam (k + 1)) -
        networkMeanVec (x (k + 1) + γ⁻¹ • lam k)) := by
      ext i j; simp [yBar1, yBar2, exactYOpt_apply, replicateVec_apply, networkMeanVec_def]
    have horth := inner_replicateVec_lam_sub_lam hrun
      (networkMeanVec (x (k + 2) + γ⁻¹ • lam (k + 1)) -
        networkMeanVec (x (k + 1) + γ⁻¹ • lam k)) k
    rw [← hrep] at horth
    rw [show y (k + 2) - y (k + 1) = (yBar2 - yBar1) - (e2 - e1) by
      dsimp only [e1, e2]; rw [consensusError_def, consensusError_def]; abel,
      inner_sub_left, neg_sub, horth]; ring
  set E_k : ℝ := Real.sqrt n * ρ ^ (k + 1)
  have hE_nn : 0 ≤ E_k := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hρ_pos.le _)
  have he2_raw : ‖e2‖ ≤ Real.sqrt n * ρ ^ (k + 2) := by
    simpa [e2, n, hε] using norm_consensusError_le (hrun.y_update (k + 1))
  have he1_raw : ‖e1‖ ≤ E_k := by
    simpa [e1, E_k, n, hε] using norm_consensusError_le (hrun.y_update k)
  have he2_bd : ‖e2‖ ≤ E_k := he2_raw.trans (mul_le_mul_of_nonneg_left
    (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hρ_pos.le _) hρ1)
    (Real.sqrt_nonneg _))
  have hed_bd : ‖e2 - e1‖ ≤ 2 * E_k :=
    (norm_sub_le e2 e1).trans ((add_le_add he2_bd he1_raw).trans_eq (two_mul E_k).symm)
  have hybar_bd : ‖yBar2 - yBar1‖ ≤ ‖y (k + 2) - x₀‖ + ‖y (k + 1) - x₀‖ + 2 * E_k := by
    rw [show yBar2 - yBar1 = (y (k + 2) - x₀) - (y (k + 1) - x₀) + (e2 - e1) by
      dsimp only [e1, e2]; rw [consensusError_def, consensusError_def]; abel]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) hed_bd)
  have hlamd_bd : ‖lam (k + 2) - lam (k + 1)‖ ≤ ‖lam (k + 2) - lamInf‖ + ‖lam (k + 1) - lamInf‖ :=
    by rw [show lam (k + 2) - lam (k + 1) = (lam (k + 2) - lamInf) - (lam (k + 1) - lamInf) by
        abel]; exact norm_sub_le _ _
  obtain ⟨hy1_bd, hl1_bd⟩ := lyapunov_norm_bounds hγ x₀ lamInf (y (k + 1)) (lam (k + 1))
  obtain ⟨hy2_bd, hl2_bd⟩ := lyapunov_norm_bounds hγ x₀ lamInf (y (k + 2)) (lam (k + 2))
  have herr1 : ⟪e2, lam (k + 2) - lamInf⟫_ℝ - γ * ⟪e2, y (k + 2) - x₀⟫_ℝ ≤
      2 * Real.sqrt (2 * γ) * E_k * Real.sqrt (Vseq (k + 2)) := by
    have h1 := (real_inner_le_norm e2 (lam (k + 2) - lamInf)).trans
      (mul_le_mul he2_bd hl2_bd (norm_nonneg _) hE_nn)
    have h2 : -γ * ⟪e2, y (k + 2) - x₀⟫_ℝ ≤ Real.sqrt (2 * γ) * E_k * Real.sqrt (Vseq (k + 2)) := by
      rw [show -γ * ⟪e2, y (k + 2) - x₀⟫_ℝ = ⟪e2, -(γ • (y (k + 2) - x₀))⟫_ℝ by
        rw [inner_neg_right, real_inner_smul_right]; ring]
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hγ.le]
      exact (mul_le_mul he2_bd hy2_bd (by positivity) hE_nn).trans_eq (by ring)
    linarith
  have herr2 : -γ * ⟪yBar2 - yBar1, e2 - e1⟫_ℝ + ⟪e2 - e1, lam (k + 2) - lam (k + 1)⟫_ℝ ≤
      4 * Real.sqrt (2 * γ) * E_k * Real.sqrt (Vseq (k + 2)) +
      4 * Real.sqrt (2 * γ) * E_k * Real.sqrt (Vseq (k + 1)) + 4 * γ * E_k ^ 2 := by
    have ha : -γ * ⟪yBar2 - yBar1, e2 - e1⟫_ℝ ≤
        2 * E_k * (γ * ‖y (k + 2) - x₀‖ + γ * ‖y (k + 1) - x₀‖ + 2 * γ * E_k) := by
      have h_in : ⟪-(yBar2 - yBar1), e2 - e1⟫_ℝ ≤
          (‖y (k + 2) - x₀‖ + ‖y (k + 1) - x₀‖ + 2 * E_k) * (2 * E_k) :=
        (real_inner_le_norm _ _).trans (by
          rw [norm_neg]; exact mul_le_mul hybar_bd hed_bd (norm_nonneg _) (by positivity))
      rw [show -γ * ⟪yBar2 - yBar1, e2 - e1⟫_ℝ = γ * ⟪-(yBar2 - yBar1), e2 - e1⟫_ℝ by
        rw [inner_neg_left]; ring]
      exact (mul_le_mul_of_nonneg_left h_in hγ.le).trans_eq (by ring)
    have hb := (real_inner_le_norm (e2 - e1) (lam (k + 2) - lam (k + 1))).trans
      (mul_le_mul hed_bd hlamd_bd (norm_nonneg _) (by positivity))
    nlinarith [hE_nn]
  rw [hgrad_diff, inner_sub_left, real_inner_smul_left] at hstrong_net
  have hE_sq : 4 * γ * E_k ^ 2 = 4 * γ * n * (ρ ^ (k + 1)) ^ 2 := by
    dsimp only [E_k]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have h6 : 6 * Real.sqrt (2 * γ) * E_k * Real.sqrt (Vseq (k + 2)) =
      6 * Real.sqrt (2 * γ) * Real.sqrt n * ρ ^ (k + 1) * Real.sqrt (Vseq (k + 2)) := by
    dsimp only [E_k]; ring
  have h4 : 4 * Real.sqrt (2 * γ) * E_k * Real.sqrt (Vseq (k + 1)) =
      4 * Real.sqrt (2 * γ) * Real.sqrt n * ρ ^ (k + 1) * Real.sqrt (Vseq (k + 1)) := by
    dsimp only [E_k]; ring
  linarith [hstrong_net, hinner_id, hlam_y_mono, h3pt, hylam_cross, herr1, herr2, hE_sq, h6, h4]

private lemma complete_square_sqrt_le {u1 u2 α C₁ C₂ C₃ r : ℝ}
    (hu1 : 0 ≤ u1) (_hu2 : 0 ≤ u2) (hα : 0 < α) (hr : 0 ≤ r)
    (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂) (hC3 : 0 ≤ C₃)
    (h : u2 ^ 2 ≤ α * u1 ^ 2 + α * C₁ * r * u2 + α * C₂ * r * u1 + α * C₃ * r ^ 2) :
    u2 ≤ Real.sqrt α * u1 + (α * C₁ + (α * C₂ / (2 * Real.sqrt α) + Real.sqrt (α * C₃))) * r := by
  set K₀ := α * C₂ / (2 * Real.sqrt α) + Real.sqrt (α * C₃)
  set a := α * C₁ * r; set s := Real.sqrt α * u1 + K₀ * r
  have ha_nn : 0 ≤ a := by positivity
  have hs_nn : 0 ≤ s := add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hu1) (by positivity)
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have h2K : α * C₂ ≤ 2 * K₀ * Real.sqrt α := by
    have hsqα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    calc α * C₂ = (α * C₂ / (2 * Real.sqrt α)) * (2 * Real.sqrt α) := by field_simp [hsqα]
      _ ≤ K₀ * (2 * Real.sqrt α) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (by positivity)
      _ = 2 * K₀ * Real.sqrt α := by ring
  have hKsq : α * C₃ ≤ K₀ ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ α * C₃)]
    exact sq_le_sq' (by linarith [Real.sqrt_nonneg (α * C₃)])
      (le_add_of_nonneg_left (by positivity))
  have hb_ge : α * u1 ^ 2 + α * C₂ * r * u1 + α * C₃ * r ^ 2 ≤ s ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h2K (mul_nonneg hr hu1)
    have h2 := mul_le_mul_of_nonneg_right hKsq (sq_nonneg r)
    have h3 : α * u1 ^ 2 = (Real.sqrt α * u1) ^ 2 := by rw [mul_pow, Real.sq_sqrt hα.le]
    dsimp only [s]; rw [add_pow_two]; linarith
  have hcomp : (u2 - a / 2) ^ 2 ≤ (s + a / 2) ^ 2 := by
    have hs_prod : 0 ≤ a * s := mul_nonneg ha_nn hs_nn; nlinarith
  have hroot := (Real.sqrt_le_sqrt hcomp).trans_eq (Real.sqrt_sq (by linarith))
  rw [Real.sqrt_sq_eq_abs] at hroot
  linarith [le_abs_self (u2 - a / 2), show a + K₀ * r = (α * C₁ + K₀) * r by dsimp [a]; ring]

private lemma sqrt_geom_decay {u : ℕ → ℝ} {q M : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hstep : ∀ k, u (k + 1) ≤ q * u k + M * (q ^ 2) ^ (k + 1)) :
    ∀ k : ℕ, u k ≤ (u 0 + M * q / (1 - q)) * q ^ k := by
  have hind : ∀ k : ℕ, u k ≤ q ^ k * u 0 + M * q ^ (k + 1) * ∑ j ∈ range k, q ^ j := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have h1 := (hstep k).trans (add_le_add (mul_le_mul_of_nonneg_left ih hq0.le) le_rfl)
      have hq2 : (q ^ 2) ^ (k + 1) = q ^ (k + 2) * q ^ k := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      linarith [show q * (q ^ k * u 0 + M * q ^ (k + 1) * ∑ j ∈ range k, q ^ j) +
          M * (q ^ 2) ^ (k + 1) =
          q ^ (k + 1) * u 0 + M * q ^ (k + 2) * (∑ j ∈ range k, q ^ j + q ^ k) by
        rw [hq2, pow_succ' q k, pow_succ' q (k + 1)]; ring]
  intro k
  have hsum : ∑ j ∈ range k, q ^ j ≤ 1 / (1 - q) := by
    have hid : (1 - q) * ∑ j ∈ range k, q ^ j = 1 - q ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, mul_add, ih, pow_succ']; ring
    rw [le_div_iff₀ (sub_pos.mpr hq1), mul_comm]; linarith [pow_nonneg hq0.le k]
  refine (hind k).trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq ?_)
  rw [pow_succ]; ring

private lemma unconstrained_V_step {V : Type*} [Fintype V] [Nonempty V] {p : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + 0) →L[ℝ] AgentSpace 0)} {b : V → AgentSpace 0}
    {g : V → AgentSpace p → AgentSpace p} {σ_i L_i : V → ℝ} {σ L γ δ ρ : ℝ}
    {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + 0)} {mu : ℕ → NetworkSpace V 0}
    {x₀ lamInf : NetworkSpace V (p + 0)} {muInf : NetworkSpace V 0}
    (hprob : StandingConvexProblem fTilde X)
      (hsad : IsDcSaddlePoint fTilde X A b x₀ x₀ lamInf muInf)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    (hstrong : ∀ i : V, IsRestrictedStronglyConvexOn (x₀ i) (X i) (σ_i i) (fTilde i) (g i))
    (hsmooth : ∀ i : V, TauCeti.HasLipschitzGrad (L_i i) (fTilde i) (g i))
    (hσ_le : ∀ i : V, σ ≤ σ_i i) (hL_le : ∀ i : V, L_i i ≤ L)
    (hx₀_int : ∀ i : V, x₀ i ∈ interior (X i)) (hδ : δ ∈ Set.Ioc 1 (1 + 2 * σ * γ / (L ^ 2 +
      γ ^ 2)))
    (hρ_pos : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : ∀ k : ℕ, ε k = ρ ^ k) (k : ℕ)
    (hx_int : ∀ i : V, x (k + 2) i ∈ interior (X i)) :
    (1 + linearContractDelta δ 1) *
        dcLyapunov γ x₀ lamInf (0 : NetworkSpace V 0) (y (k + 2)) (lam (k + 2)) 0 ≤
      dcLyapunov γ x₀ lamInf (0 : NetworkSpace V 0) (y (k + 1)) (lam (k + 1)) 0 +
        (6 * Real.sqrt (2 * γ) * Real.sqrt (Fintype.card V : ℝ)) * ρ ^ (k + 1) *
          Real.sqrt (dcLyapunov γ x₀ lamInf (0 : NetworkSpace V 0) (y (k + 2)) (lam (k + 2)) 0) +
        (4 * Real.sqrt (2 * γ) * Real.sqrt (Fintype.card V : ℝ)) * ρ ^ (k + 1) *
          Real.sqrt (dcLyapunov γ x₀ lamInf (0 : NetworkSpace V 0) (y (k + 1)) (lam (k + 1)) 0) +
        (4 * γ * (Fintype.card V : ℝ)) * (ρ ^ (k + 1)) ^ 2 := by
  have hγ := hrun.gamma_pos
  have hdrop := unconstrained_step_drop_le hprob hsad hrun hstrong hsmooth hσ_le hx₀_int
    hρ_pos hρ1 hε k hx_int
  set V1 := dcLyapunov γ x₀ lamInf (0 : NetworkSpace V 0) (y (k + 1)) (lam (k + 1)) 0
  set V2 := dcLyapunov γ x₀ lamInf (0 : NetworkSpace V 0) (y (k + 2)) (lam (k + 2)) 0
  set n : ℝ := (Fintype.card V : ℝ)
  change σ * ‖x (k + 2) - x₀‖ ^ 2 + (γ / 2) * ‖y (k + 2) - y (k + 1)‖ ^ 2 +
      (1 / (2 * γ)) * ‖lam (k + 2) - lam (k + 1)‖ ^ 2 ≤
    V1 - V2 + (6 * Real.sqrt (2 * γ) * Real.sqrt n) * ρ ^ (k + 1) * Real.sqrt V2 +
      (4 * Real.sqrt (2 * γ) * Real.sqrt n) * ρ ^ (k + 1) * Real.sqrt V1 +
      (4 * γ * n) * (ρ ^ (k + 1)) ^ 2 at hdrop
  have hq1 : (1 - 1 / δ) * ‖lam (k + 2) - lamInf‖ ^ 2 ≤
      γ ^ 2 * ‖y (k + 2) - y (k + 1)‖ ^ 2 + (δ - 1) * L ^ 2 * ‖x (k + 2) - x₀‖ ^ 2 := by
    let q₁ := toNetwork (fun i ↦ g i (x₀ i)) - toNetwork (fun i ↦ g i (x (k + 2) i))
    have hqr : q₁ + (lamInf - lam (k + 2)) = γ • (y (k + 2) - y (k + 1)) := by
      have hg := gradF_diff_unconstrained hprob hsad hrun hstrong hsmooth hx₀_int k hx_int
      dsimp only [q₁]; ext i j
      have hij := congrArg (fun v : NetworkSpace V (p + 0) ↦ v i j) hg
      simp only [toNetwork_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        at hij ⊢; linarith
    have hy := young_split_ineq hδ.1 q₁ (lamInf - lam (k + 2))
    rw [hqr, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow, norm_sub_rev] at hy
    have hlip := network_hasLipschitzGrad_of_agents hsmooth hL_le x₀ (x (k + 2))
    rw [norm_sub_rev x₀ (x (k + 2))] at hlip
    change ‖q₁‖ ≤ L * ‖x (k + 2) - x₀‖ at hlip
    have hL_nn : 0 ≤ L := (hsmooth (Classical.arbitrary V)).nonneg.trans (hL_le _)
    have hlip_sq : ‖q₁‖ ^ 2 ≤ L ^ 2 * ‖x (k + 2) - x₀‖ ^ 2 := by
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg q₁) (mul_nonneg hL_nn (norm_nonneg _))).2 hlip
    have hmul_lip := mul_le_mul_of_nonneg_left hlip_sq (by linarith [hδ.1] : 0 ≤ δ - 1)
    rw [← mul_assoc] at hmul_lip
    linarith only [hy, hmul_lip]
  have hq2 : (1 - 1 / δ) * γ ^ 2 * ‖y (k + 2) - x₀‖ ^ 2 ≤
      ‖lam (k + 2) - lam (k + 1)‖ ^ 2 + (δ - 1) * γ ^ 2 * ‖x (k + 2) - x₀‖ ^ 2 := by
    have hqr : γ • (x (k + 2) - x₀) + γ • (x₀ - y (k + 2)) = lam (k + 2) - lam (k + 1) := by
      rw [hrun.lam_update (k + 1), dcDualUpdate_def, ← smul_add, sub_add_sub_cancel]; abel
    have hy := young_split_ineq hδ.1 (γ • (x (k + 2) - x₀)) (γ • (x₀ - y (k + 2)))
    rw [hqr, norm_smul, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow, mul_pow,
      norm_sub_rev x₀] at hy
    linarith only [hy]
  have hdiv := div_le_div_of_nonneg_right (add_le_add hq1 hq2) (by positivity : 0 ≤ 2 * γ)
  have hL1 : ((1 - 1 / δ) * ‖lam (k + 2) - lamInf‖ ^ 2 +
      (1 - 1 / δ) * γ ^ 2 * ‖y (k + 2) - x₀‖ ^ 2) / (2 * γ) = (1 - 1 / δ) * V2 := by
    dsimp only [V2]; rw [dcLyapunov_def]; simp; field_simp [hγ.ne']; ring
  have hR1 : (γ ^ 2 * ‖y (k + 2) - y (k + 1)‖ ^ 2 + (δ - 1) * L ^ 2 * ‖x (k + 2) - x₀‖ ^ 2 +
      (‖lam (k + 2) - lam (k + 1)‖ ^ 2 + (δ - 1) * γ ^ 2 * ‖x (k + 2) - x₀‖ ^ 2)) / (2 * γ) =
      (γ / 2) * ‖y (k + 2) - y (k + 1)‖ ^ 2 + (1 / (2 * γ)) * ‖lam (k + 2) - lam (k + 1)‖ ^ 2 +
      ((δ - 1) * (L ^ 2 + γ ^ 2) / (2 * γ)) * ‖x (k + 2) - x₀‖ ^ 2 := by field_simp [hγ.ne']; ring
  have hδ_σ : (δ - 1) * (L ^ 2 + γ ^ 2) / (2 * γ) ≤ σ := by
    have hden : 0 < L ^ 2 + γ ^ 2 := by positivity
    calc (δ - 1) * (L ^ 2 + γ ^ 2) / (2 * γ)
        ≤ (2 * σ * γ / (L ^ 2 + γ ^ 2)) * (L ^ 2 + γ ^ 2) / (2 * γ) := by gcongr; linarith [hδ.2]
      _ = σ := by field_simp [hγ.ne', hden.ne']
  have hx_σ := mul_le_mul_of_nonneg_right hδ_σ (sq_nonneg ‖x (k + 2) - x₀‖)
  have hΔ_eq : linearContractDelta δ 1 = 1 - 1 / δ := by rw [linearContractDelta_def]; simp
  rw [add_mul, one_mul, hΔ_eq]
  linarith only [hdrop, hdiv, hL1, hR1, hx_σ]

/-- **Positive unconstrained specialization (`r = 0, m = 0`) of Theorem 5**:
under Standing Assumptions 1–5 (`StandingConvexProblem`, `IsDcSaddlePoint`,
`IsRestrictedStronglyConvexOn` + `HasLipschitzGrad`), interior iterates, `δ ∈ (1, 1 + 2σγ/(L²+γ²)]`,
`ρ ∈ [1 / (1 + Δ), 1)` (including the left endpoint `ρ = 1 / (1 + Δ)`), and `ε k = ρ ^ k`, there
exists a saddle point `(x₀, yInf, lamInf, muInf)` and a **fixed** constant `Υ ≥ 0` (independent of
`K` and `ε`) such that `s_K ≤ Υ * ρ ^ K` for all `K : ℕ`. -/
theorem thm_linearrate_unconstrained {V : Type*} [Fintype V] [Nonempty V] {p : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + 0) →L[ℝ] AgentSpace 0)} {b : V → AgentSpace 0}
    {g : V → AgentSpace p → AgentSpace p} {σ_i L_i : V → ℝ} {σ L γ δ ρ : ℝ}
    {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + 0)} {mu : ℕ → NetworkSpace V 0}
    {x₀ y₀ lam₀ : NetworkSpace V (p + 0)} {mu₀ : NetworkSpace V 0}
    (hprob : StandingConvexProblem fTilde X) (hsad : IsDcSaddlePoint fTilde X A b x₀ y₀ lam₀ mu₀)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    (hstrong : ∀ i : V, IsRestrictedStronglyConvexOn (x₀ i) (X i) (σ_i i) (fTilde i) (g i))
    (hsmooth : ∀ i : V, TauCeti.HasLipschitzGrad (L_i i) (fTilde i) (g i))
    (hσ_pos : 0 < σ) (hσ_le : ∀ i : V, σ ≤ σ_i i) (_hL_pos : 0 < L) (hL_le : ∀ i : V, L_i i ≤ L)
    (hx₀_int : ∀ i : V, x₀ i ∈ interior (X i))
    (hx_int : ∀ (k : ℕ) (i : V), x (k + 1) i ∈ interior (X i))
    (hδ : δ ∈ Set.Ioc 1 (1 + 2 * σ * γ / (L ^ 2 + γ ^ 2)))
    (hρ : ρ ∈ Set.Ico (1 / (1 + linearContractDelta δ 1)) 1) (hε : ∀ k : ℕ, ε k = ρ ^ k) :
    ∃ (yInf lamInf : NetworkSpace V (p + 0)) (muInf : NetworkSpace V 0),
      IsDcSaddlePoint fTilde X A b x₀ yInf lamInf muInf ∧
        ∃ Υ ≥ 0, ∀ K : ℕ,
          paperLyapunov γ x₀ lamInf muInf (x K) (lam K) (mu K) ≤ Υ * ρ ^ K := by
  have hγ := hrun.gamma_pos; have hΔ_pos := linearContractDelta_pos hδ.1 zero_lt_one
  let α : ℝ := 1 / (1 + linearContractDelta δ 1)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hαρ : α ≤ ρ := hρ.1; have hρ1 : ρ < 1 := hρ.2; have hρ_pos : 0 < ρ := hα_pos.trans_le hαρ
  have hanti : Antitone ε := fun m n hmn ↦ by
    rw [hε m, hε n]; exact pow_le_pow_of_le_one hρ_pos.le hρ1.le hmn
  have hsum₂ : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * ε (k + 1)) := by
    have hnorm : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ_pos.le]
    have hpow1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 1 * ρ ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one (k := 1) hnorm
    have hpow2 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 1 * ρ ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr hpow1
    exact hpow2.congr fun k ↦ by simp [hε, pow_one, Nat.cast_add, Nat.cast_one]
  obtain ⟨_, yInf, lamInf, muInf, hsadInf, _, _, hxInf_eq_yInf, _, _, _, _, _⟩ :=
    thm_convergence hprob hsad hrun hanti hsum₂
  have hxInf_eq := unique_primal_saddle_of_restricted_strong hsad hsadInf hstrong hx₀_int
  rw [hxInf_eq] at hsadInf; rw [hxInf_eq] at hxInf_eq_yInf
  have hsad' : IsDcSaddlePoint fTilde X A b x₀ x₀ lamInf muInf := hxInf_eq_yInf ▸ hsadInf
  refine ⟨yInf, lamInf, muInf, hsadInf, ?_⟩
  let Vseq : ℕ → ℝ := fun t ↦ dcLyapunov γ x₀ lamInf (0 : NetworkSpace V 0) (y t) (lam t) 0
  let n : ℝ := (Fintype.card V : ℝ); let C₁ : ℝ := 6 * Real.sqrt (2 * γ) * Real.sqrt n
  let C₂ : ℝ := 4 * Real.sqrt (2 * γ) * Real.sqrt n; let C₃ : ℝ := 4 * γ * n
  let M : ℝ := α * C₁ + (α * C₂ / (2 * Real.sqrt α) + Real.sqrt (α * C₃))
  have hM_nn : 0 ≤ M := by positivity
  let q : ℝ := Real.sqrt ρ
  have hq0 : 0 < q := Real.sqrt_pos.mpr hρ_pos
  have hq1 : q < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hρ1)
  have hq2 : q ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
  have hsqrt_q : ∀ k : ℕ, Real.sqrt (Vseq (k + 2)) ≤ q * Real.sqrt (Vseq (k + 1)) +
      M * (q ^ 2) ^ (k + 1) := fun k ↦ by
    have hstep := unconstrained_V_step hprob hsad' hrun hstrong hsmooth
      hσ_le hL_le hx₀_int hδ hρ_pos hρ1.le hε k (hx_int (k + 1))
    set V1 := Vseq (k + 1); set V2 := Vseq (k + 2)
    have hstep' : (1 + linearContractDelta δ 1) * V2 ≤ V1 +
        C₁ * ρ ^ (k + 1) * Real.sqrt V2 + C₂ * ρ ^ (k + 1) * Real.sqrt V1 +
        C₃ * (ρ ^ (k + 1)) ^ 2 := hstep
    have hdiv := div_le_div_of_nonneg_right hstep' (by linarith : 0 ≤ 1 + linearContractDelta δ 1)
    have hL : (1 + linearContractDelta δ 1) * V2 / (1 + linearContractDelta δ 1) = V2 :=
      mul_div_cancel_left₀ V2 (by linarith : 1 + linearContractDelta δ 1 ≠ 0)
    have hR : (V1 + C₁ * ρ ^ (k + 1) * Real.sqrt V2 + C₂ * ρ ^ (k + 1) * Real.sqrt V1 +
        C₃ * (ρ ^ (k + 1)) ^ 2) / (1 + linearContractDelta δ 1) =
        α * V1 + α * C₁ * ρ ^ (k + 1) * Real.sqrt V2 +
        α * C₂ * ρ ^ (k + 1) * Real.sqrt V1 + α * C₃ * (ρ ^ (k + 1)) ^ 2 := by
      dsimp only [α]; ring
    have hsq1 : Real.sqrt V1 ^ 2 = V1 := Real.sq_sqrt (dcLyapunov_nonneg hγ.le _ _ _ _ _ _)
    have hsq2 : Real.sqrt V2 ^ 2 = V2 := Real.sq_sqrt (dcLyapunov_nonneg hγ.le _ _ _ _ _ _)
    have hV_div : Real.sqrt V2 ^ 2 ≤ α * Real.sqrt V1 ^ 2 +
        α * C₁ * ρ ^ (k + 1) * Real.sqrt V2 +
        α * C₂ * ρ ^ (k + 1) * Real.sqrt V1 + α * C₃ * (ρ ^ (k + 1)) ^ 2 := by
      rw [hsq1, hsq2]; linarith only [hdiv, hL, hR]
    rw [hq2]
    exact (complete_square_sqrt_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hα_pos
      (pow_nonneg hρ_pos.le _) (by positivity) (by positivity) (by positivity) hV_div).trans
      (add_le_add (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hαρ) (Real.sqrt_nonneg _)) le_rfl)
  have hu_bd := sqrt_geom_decay (u := fun k ↦ Real.sqrt (Vseq (k + 1))) hq0 hq1 hM_nn hsqrt_q
  set C_u : ℝ := Real.sqrt (Vseq 1) + M * q / (1 - q)
  have hCu_nn : 0 ≤ C_u := add_nonneg (Real.sqrt_nonneg _)
    (div_nonneg (mul_nonneg hM_nn hq0.le) (sub_pos.mpr hq1).le)
  have hV_bd : ∀ k : ℕ, Vseq (k + 1) ≤ C_u ^ 2 * ρ ^ k := fun k ↦ by
    have hV_nn : 0 ≤ Vseq (k + 1) := dcLyapunov_nonneg hγ.le _ _ _ _ _ _
    rw [← Real.sq_sqrt hV_nn, ← hq2, ← pow_mul, mul_comm 2 k, pow_mul, ← mul_pow]
    have hnn_sum : 0 ≤ Real.sqrt (Vseq (k + 1)) + C_u * q ^ k :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hCu_nn (pow_nonneg hq0.le k))
    exact sq_le_sq' (by linarith) (hu_bd k)
  set C_err : ℝ := C₁ * C_u * q + C₂ * C_u + C₃ * ρ
  have hx_bd : ∀ k : ℕ, (γ / 2) * ‖x (k + 2) - x₀‖ ^ 2 ≤
      (γ / (2 * σ)) * (C_u ^ 2 + C_err) * ρ ^ k := fun k ↦ by
    have hp1 : ρ ^ (k + 1) ≤ ρ ^ k := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hρ_pos.le k) hρ1.le
    have hq_le : q ^ k * ρ ^ (k + 1) ≤ ρ ^ k :=
      (mul_le_mul (pow_le_one₀ hq0.le hq1.le) hp1 (pow_nonneg hρ_pos.le _) zero_le_one).trans_eq
        (one_mul _)
    have h1 : Real.sqrt (Vseq (k + 2)) * ρ ^ (k + 1) ≤ C_u * q * ρ ^ k :=
      (mul_le_mul_of_nonneg_right (hu_bd (k + 1)) (pow_nonneg hρ_pos.le _)).trans (by
        rw [pow_succ' q k]
        calc C_u * (q * q ^ k) * ρ ^ (k + 1) = C_u * q * (q ^ k * ρ ^ (k + 1)) := by ring
          _ ≤ C_u * q * ρ ^ k := mul_le_mul_of_nonneg_left hq_le (by positivity))
    have h2 : Real.sqrt (Vseq (k + 1)) * ρ ^ (k + 1) ≤ C_u * ρ ^ k :=
      (mul_le_mul_of_nonneg_right (hu_bd k) (pow_nonneg hρ_pos.le _)).trans (by
        calc C_u * q ^ k * ρ ^ (k + 1) = C_u * (q ^ k * ρ ^ (k + 1)) := by ring
          _ ≤ C_u * ρ ^ k := mul_le_mul_of_nonneg_left hq_le hCu_nn)
    have h3 : (ρ ^ (k + 1)) ^ 2 ≤ ρ * ρ ^ k := by
      have h1_le : ρ ^ (k + 1) ≤ ρ := by
        rw [pow_succ']; exact mul_le_of_le_one_right hρ_pos.le (pow_le_one₀ hρ_pos.le hρ1.le)
      rw [sq]; exact mul_le_mul h1_le hp1 (pow_nonneg hρ_pos.le _) hρ_pos.le
    have hσx : σ * ‖x (k + 2) - x₀‖ ^ 2 ≤ (C_u ^ 2 + C_err) * ρ ^ k := by
      have hd := unconstrained_step_drop_le hprob hsad' hrun hstrong hsmooth hσ_le hx₀_int
        hρ_pos hρ1.le hε k (hx_int (k + 1))
      set V1 := Vseq (k + 1); set V2 := Vseq (k + 2)
      have hd' : σ * ‖x (k + 2) - x₀‖ ^ 2 + (γ / 2) * ‖y (k + 2) - y (k + 1)‖ ^ 2 +
          (1 / (2 * γ)) * ‖lam (k + 2) - lam (k + 1)‖ ^ 2 ≤
          V1 - V2 + C₁ * ρ ^ (k + 1) * Real.sqrt V2 + C₂ * ρ ^ (k + 1) * Real.sqrt V1 +
          C₃ * (ρ ^ (k + 1)) ^ 2 := hd
      have hV1 : V1 ≤ C_u ^ 2 * ρ ^ k := hV_bd k
      have hV2_nn : 0 ≤ V2 := dcLyapunov_nonneg hγ.le x₀ lamInf 0 (y (k + 2)) (lam (k + 2)) 0
      have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C₁)
      have hm2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C₂)
      have hm3 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C₃)
      have hy_nn : 0 ≤ (γ / 2) * ‖y (k + 2) - y (k + 1)‖ ^ 2 := by positivity
      have hl_nn : 0 ≤ (1 / (2 * γ)) * ‖lam (k + 2) - lam (k + 1)‖ ^ 2 := by positivity
      have hC_eq : (C_u ^ 2 + C_err) * ρ ^ k =
          C_u ^ 2 * ρ ^ k + C₁ * (C_u * q * ρ ^ k) + C₂ * (C_u * ρ ^ k) + C₃ * (ρ * ρ ^ k) := by
        dsimp only [C_err]; ring
      have hmul1 : C₁ * ρ ^ (k + 1) * Real.sqrt V2 = C₁ * (Real.sqrt V2 * ρ ^ (k + 1)) := by ring
      have hmul2 : C₂ * ρ ^ (k + 1) * Real.sqrt V1 = C₂ * (Real.sqrt V1 * ρ ^ (k + 1)) := by ring
      linarith only [hd', hV1, hV2_nn, hm1, hm2, hm3, hy_nn, hl_nn, hC_eq, hmul1, hmul2]
    have hmul := mul_le_mul_of_nonneg_left hσx (by positivity : 0 ≤ γ / (2 * σ))
    rw [← mul_assoc, show (γ / (2 * σ)) * σ = γ / 2 by field_simp [hσ_pos.ne']] at hmul
    exact hmul.trans_eq (by ring)
  let C_x : ℝ := (γ / (2 * σ)) * (C_u ^ 2 + C_err)
  let s0 := paperLyapunov γ x₀ lamInf muInf (x 0) (lam 0) (mu 0)
  let Υ : ℝ := max s0 (max (((γ / 2) * ‖x 1 - x₀‖ ^ 2 + C_u ^ 2) / ρ) (C_x / ρ ^ 2 + C_u ^ 2 / ρ))
  refine ⟨Υ, (paperLyapunov_nonneg hγ.le _ _ _ _ _ _).trans (le_max_left _ _), fun K ↦ ?_⟩
  have hs_eq : ∀ t : ℕ, paperLyapunov γ x₀ lamInf muInf (x t) (lam t) (mu t) ≤
      (γ / 2) * ‖x t - x₀‖ ^ 2 + Vseq t := fun t ↦ by
    rw [paperLyapunov_def, Subsingleton.elim (mu t) 0, Subsingleton.elim muInf 0, sub_self,
      norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    dsimp only [Vseq]; rw [dcLyapunov_def]
    simp only [sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    linarith [show 0 ≤ (γ / 2) * ‖y t - x₀‖ ^ 2 by positivity]
  rcases K with _ | _ | k
  · rw [pow_zero, mul_one]; exact le_max_left s0 _
  · have hV1 : Vseq 1 ≤ C_u ^ 2 := by simpa using hV_bd 0
    have h1 : paperLyapunov γ x₀ lamInf muInf (x 1) (lam 1) (mu 1) ≤
        ((γ / 2) * ‖x 1 - x₀‖ ^ 2 + C_u ^ 2) / ρ * ρ ^ 1 := by
      rw [pow_one, div_mul_cancel₀ _ hρ_pos.ne']; linarith [hs_eq 1]
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (pow_nonneg hρ_pos.le 1))
  · have hV_k2 : Vseq (k + 2) ≤ (C_u ^ 2 / ρ) * ρ ^ (k + 2) := by
      have h1 := hV_bd (k + 1)
      rwa [show C_u ^ 2 * ρ ^ (k + 1) = (C_u ^ 2 / ρ) * ρ ^ (k + 2) by
        rw [pow_succ' ρ (k + 1)]; field_simp [hρ_pos.ne']] at h1
    have hx_k2 : (γ / 2) * ‖x (k + 2) - x₀‖ ^ 2 ≤ (C_x / ρ ^ 2) * ρ ^ (k + 2) := by
      have h1 := hx_bd k
      rwa [show C_x * ρ ^ k = (C_x / ρ ^ 2) * ρ ^ (k + 2) by rw [pow_add]; field_simp [hρ_pos.ne']]
        at h1
    exact (by linarith [hs_eq (k + 2)] : paperLyapunov γ x₀ lamInf muInf (x (k + 2))
      (lam (k + 2)) (mu (k + 2)) ≤ (C_x / ρ ^ 2 + C_u ^ 2 / ρ) * ρ ^ (k + 2)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (pow_nonneg hρ_pos.le _))

end UnconstrainedLinearRate

end LinearRateTheorem

/-! ### 4. Nontrivial execution witness -/

section LinearWitness

private def linVec1 (c : ℝ) : AgentSpace 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ c
private lemma linVec1_apply (c : ℝ) (j : Fin 1) : (linVec1 c) j = c := rfl
private lemma linVec1_of_agent (v : AgentSpace 1) : linVec1 (v 0) = v := by
  ext j; rw [Fin.eq_zero j, linVec1_apply]
private lemma linInner_vec1 (a b : ℝ) : ⟪linVec1 a, linVec1 b⟫_ℝ = a * b := by
  rw [PiLp.inner_apply]; simp [linVec1_apply, mul_comm]
private lemma linNorm_sq_vec1 (c : ℝ) : ‖linVec1 c‖ ^ 2 = c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [linVec1_apply]
private def linBox (R : ℝ) : Set (AgentSpace 1) := {z : AgentSpace 1 | z 0 ∈ Set.Icc (-R) R}

private lemma linVec1_mem_interior_box {R c : ℝ} (hc1 : -R < c) (hc2 : c < R) :
    linVec1 c ∈ interior (linBox R) :=
  mem_interior.mpr ⟨(fun z : AgentSpace 1 ↦ z 0) ⁻¹' Set.Ioo (-R) R,
    fun _ hz ↦ Set.Ioo_subset_Icc_self hz,
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0), ⟨hc1, hc2⟩⟩

private lemma convexOn_quad1 {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ConvexOn ℝ Set.univ (fun z : AgentSpace 1 ↦ a * (z 0 - b) ^ 2) :=
  ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hid : s * (a * (u 0 - b) ^ 2) + t * (a * (v 0 - b) ^ 2) -
        a * (s * u 0 + t * v 0 - b) ^ 2 = a * (s * t * (u 0 - v 0) ^ 2) := by
      rw [show s = 1 - t by linarith]; ring
    nlinarith [mul_nonneg ha (mul_nonneg (mul_nonneg hs ht) (sq_nonneg (u 0 - v 0)))]⟩

private lemma hasLipschitzGrad_quad1 {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    TauCeti.HasLipschitzGrad (2 * a) (fun z : AgentSpace 1 ↦ a * (z 0 - b) ^ 2)
      (fun z ↦ linVec1 (2 * a * (z 0 - b))) := by
  refine ⟨by positivity, fun x ↦ ?_, fun u v ↦ ?_⟩
  · let proj0 : AgentSpace 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    refine (((proj0.hasFDerivAt.sub_const b).pow 2).const_mul a).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    have h1 : proj0 (linVec1 (v 0)) = v 0 := rfl; have h2 : proj0 x = x 0 := rfl
    rw [← linVec1_of_agent v]
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, h1, h2, innerSL_apply_apply, linInner_vec1]
    ring
  · rw [← linVec1_of_agent (u - v), ← linVec1_of_agent (linVec1 _ - linVec1 _), PiLp.sub_apply,
      PiLp.sub_apply, linVec1_apply, linVec1_apply]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).1
      (by rw [linNorm_sq_vec1, mul_pow, linNorm_sq_vec1]; exact le_of_eq (by ring))

private lemma isDcXUpdate_of_kkt {p m r : ℕ} {fTilde : AgentSpace p → ℝ} {Xi : Set (AgentSpace p)}
    {Ai : AgentSpace (p + m) →L[ℝ] AgentSpace r} {bi : AgentSpace r} {γ : ℝ}
    {yi lami xNexti : AgentSpace (p + m)} {mui : AgentSpace r} (g : AgentSpace p → AgentSpace p)
    (hf : ConvexOn ℝ Set.univ fTilde)
    (hd : HasFDerivAt fTilde (innerSL ℝ (g (splitHead p m xNexti))) (splitHead p m xNexti))
    (hγ : 0 ≤ γ) (hmem : xNexti ∈ agentConstraintSet Xi m)
    (hstat : (splitHead p m).adjoint (g (splitHead p m xNexti)) + lami + γ • (xNexti - yi) +
      Ai.adjoint mui + γ • Ai.adjoint (Ai xNexti - bi) = 0) :
    IsDcXUpdate fTilde Xi Ai bi γ yi lami mui xNexti := by
  refine (isDcXUpdate_def _ _ _ _ _ _ _ _ _).mpr ⟨hmem, fun z _ ↦ ?_⟩
  have hconv := hf.add_inner_le_of_hasFDerivAt hd (splitHead p m z)
  rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left] at hconv
  have hny : ‖z - yi‖ ^ 2 =
      ‖xNexti - yi‖ ^ 2 + 2 * ⟪xNexti - yi, z - xNexti⟫_ℝ + ‖z - xNexti‖ ^ 2 := by
    rw [show z - yi = (xNexti - yi) + (z - xNexti) by abel, norm_add_sq_real]
  have hnA : ‖Ai z - bi‖ ^ 2 = ‖Ai xNexti - bi‖ ^ 2 +
      2 * ⟪Ai.adjoint (Ai xNexti - bi), z - xNexti⟫_ℝ + ‖Ai (z - xNexti)‖ ^ 2 := by
    rw [show Ai z - bi = (Ai xNexti - bi) + Ai (z - xNexti) by rw [map_sub]; abel,
      norm_add_sq_real, ContinuousLinearMap.adjoint_inner_left]
  have hlam : ⟪lami, z - yi⟫_ℝ - ⟪lami, xNexti - yi⟫_ℝ = ⟪lami, z - xNexti⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  have hmu : ⟪mui, Ai z - bi⟫_ℝ - ⟪mui, Ai xNexti - bi⟫_ℝ = ⟪Ai.adjoint mui, z - xNexti⟫_ℝ := by
    rw [← inner_sub_right, show (Ai z - bi) - (Ai xNexti - bi) = Ai (z - xNexti) by
      rw [map_sub]; abel, ContinuousLinearMap.adjoint_inner_left]
  have h0 : ⟪(splitHead p m).adjoint (g (splitHead p m xNexti)) + lami + γ • (xNexti - yi) +
      Ai.adjoint mui + γ • Ai.adjoint (Ai xNexti - bi), z - xNexti⟫_ℝ = 0 := by
    rw [hstat, inner_zero_left]
  simp only [inner_add_left, real_inner_smul_left] at h0
  nlinarith [hconv, hny, hnA, hlam, hmu, h0, hγ, sq_nonneg ‖z - xNexti‖,
    sq_nonneg ‖Ai (z - xNexti)‖]

private lemma isEpsConsensusOutput_of_rep {p : ℕ} {γ ε : ℝ} (hε : 0 ≤ ε)
    {xNext lamk : NetworkSpace (Fin 2) p} {z : AgentSpace p}
    (hmean : networkMeanVec (xNext + γ⁻¹ • lamk) = z) :
    IsEpsConsensusOutput γ ε xNext lamk (replicateVec (Fin 2) z) := by
  rw [isEpsConsensusOutput_def]
  exact ⟨fun _ _ ↦ by simpa [replicateVec_apply] using hε,
    fun _ ↦ by simpa [hmean, replicateVec_apply] using hε⟩

private lemma standingBox1 {R : ℝ} (hR : 0 ≤ R) {fTilde : Fin 2 → AgentSpace 1 → ℝ}
    (hf : ∀ i : Fin 2, ConvexOn ℝ Set.univ (fTilde i)) :
    StandingConvexProblem fTilde (fun _ ↦ linBox R) :=
  ⟨fun _ ↦ ⟨0, by simp [linBox, hR]⟩,
    fun _ ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0),
    fun _ ↦ Metric.isBounded_iff.mpr ⟨2 * R, fun u hu v hv ↦ by
      rw [dist_eq_norm, ← linVec1_of_agent (u - v), PiLp.sub_apply,
        ← Real.sqrt_sq (norm_nonneg _), linNorm_sq_vec1, Real.sqrt_sq_eq_abs, abs_le]
      exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩⟩,
    fun _ _ hx _ hy _ _ ha hb hab ↦ convex_Icc (-R) R hx hy ha hb hab, hf⟩

/-- Unconditional, non-degenerate 2-agent execution witness (`V = Fin 2`, `p = 1`, `m = 0`, `r = 0`,
`X 0 = X 1 = [-2, 2]`, asymmetric `fTilde 0 ≠ fTilde 1` with `σ = 1 < L = 2`, `lam 0 = 0`,
`x 0 ≠ x₀`, `γ = 1`, `δ = 7 / 5`, left-endpoint `ρ = 1 / (1 + Δ)`) satisfying every hypothesis
and conclusion of `thm_linearrate_unconstrained`. -/
theorem thm_linearrate_unconstrained_witness :
    ∃ (fTilde : Fin 2 → AgentSpace 1 → ℝ) (X : Fin 2 → Set (AgentSpace 1))
      (A : Fin 2 → (AgentSpace (1 + 0) →L[ℝ] AgentSpace 0)) (b : Fin 2 → AgentSpace 0)
      (g : Fin 2 → AgentSpace 1 → AgentSpace 1) (σ_i L_i : Fin 2 → ℝ) (σ L γ δ ρ : ℝ)
      (ε : ℕ → ℝ) (x y lam : ℕ → NetworkSpace (Fin 2) 1) (mu : ℕ → NetworkSpace (Fin 2) 0)
      (x₀ y₀ lam₀ : NetworkSpace (Fin 2) 1) (mu₀ : NetworkSpace (Fin 2) 0),
      fTilde 0 ≠ fTilde 1 ∧ σ < L ∧ lam 0 = 0 ∧ x 0 ≠ x₀ ∧ x₀ ≠ 0 ∧
      StandingConvexProblem fTilde X ∧ IsDcSaddlePoint fTilde X A b x₀ y₀ lam₀ mu₀ ∧
      IsDcDistAdmmRun fTilde X A b γ ε x y lam mu ∧
      (∀ i : Fin 2, IsRestrictedStronglyConvexOn (x₀ i) (X i) (σ_i i) (fTilde i) (g i)) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad (L_i i) (fTilde i) (g i)) ∧
      0 < σ ∧ (∀ i : Fin 2, σ ≤ σ_i i) ∧ 0 < L ∧ (∀ i : Fin 2, L_i i ≤ L) ∧
      (∀ i : Fin 2, x₀ i ∈ interior (X i)) ∧
      (∀ (k : ℕ) (i : Fin 2), x (k + 1) i ∈ interior (X i)) ∧
      δ ∈ Set.Ioc 1 (1 + 2 * σ * γ / (L ^ 2 + γ ^ 2)) ∧
      ρ ∈ Set.Ico (1 / (1 + linearContractDelta δ 1)) 1 ∧ (∀ k : ℕ, ε k = ρ ^ k) ∧
      ∃ (yInf lamInf : NetworkSpace (Fin 2) 1) (muInf : NetworkSpace (Fin 2) 0),
        IsDcSaddlePoint fTilde X A b x₀ yInf lamInf muInf ∧
        ∃ Υ ≥ 0, ∀ K : ℕ,
          paperLyapunov (p := 1) (m := 0) γ x₀ lamInf muInf (x K) (lam K) (mu K) ≤ Υ * ρ ^ K := by
  let fTilde : Fin 2 → AgentSpace 1 → ℝ :=
    fun i z ↦ if i = 0 then (1 / 2) * (z 0 - 1 / 2) ^ 2 else (z 0 - 1 / 2) ^ 2
  let X : Fin 2 → Set (AgentSpace 1) := fun _ ↦ linBox 2
  let A : Fin 2 → (AgentSpace (1 + 0) →L[ℝ] AgentSpace 0) := fun _ ↦ 0
  let b : Fin 2 → AgentSpace 0 := fun _ ↦ 0
  let g : Fin 2 → AgentSpace 1 → AgentSpace 1 :=
    fun i z ↦ if i = 0 then linVec1 (z 0 - 1 / 2) else linVec1 (2 * (z 0 - 1 / 2))
  let σ_i : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let x₀ : NetworkSpace (Fin 2) 1 := replicateVec (Fin 2) (linVec1 (1 / 2))
  let x : ℕ → NetworkSpace (Fin 2) 1 | 0 => 0 | _ + 1 => x₀
  let y : ℕ → NetworkSpace (Fin 2) 1 := fun _ ↦ x₀
  let lam : ℕ → NetworkSpace (Fin 2) 1 := fun _ ↦ 0; let mu : ℕ → NetworkSpace (Fin 2) 0 :=
    fun _ ↦ 0
  have hprob := standingBox1 (R := 2) (fTilde := fTilde) (by norm_num) (Fin.forall_fin_two.mpr
    ⟨by simpa [fTilde] using convexOn_quad1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 / 2),
     by simpa [fTilde] using convexOn_quad1 one_pos.le (1 / 2)⟩)
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (σ_i i) (fTilde i) (g i) :=
    Fin.forall_fin_two.mpr
      ⟨by simpa [σ_i, fTilde, g] using hasLipschitzGrad_quad1 (by norm_num : (0 : ℝ) ≤
        1 / 2) (1 / 2),
       by simpa [σ_i, fTilde, g] using hasLipschitzGrad_quad1 one_pos.le (1 / 2)⟩
  have hstrong : ∀ i : Fin 2, IsRestrictedStronglyConvexOn (x₀ i) (X i) (σ_i i) (fTilde i) (g i) :=
    fun i ↦ ⟨hprob.constraint_convex i, by simp [X, linBox, x₀, linVec1_apply]; norm_num,
      hprob.obj_convexOn i, by revert i; exact Fin.forall_fin_two.mpr (by norm_num [σ_i]),
      (hsmooth i).hasFDerivAt, fun z _ ↦ by
        fin_cases i
        · simp only [σ_i, g, x₀, replicateVec_apply]
          change 1 * ‖z - linVec1 (1 / 2)‖ ^ 2 ≤
            ⟪linVec1 (z 0 - 1 / 2) - linVec1 (1 / 2 - 1 / 2), z - linVec1 (1 / 2)⟫_ℝ
          rw [← linVec1_of_agent (z - linVec1 (1 / 2)), PiLp.sub_apply, linVec1_apply,
            linNorm_sq_vec1, ← linVec1_of_agent (linVec1 _ - linVec1 _), PiLp.sub_apply,
            linVec1_apply, linVec1_apply, linInner_vec1]; ring_nf; exact le_rfl
        · simp only [σ_i, g, x₀, replicateVec_apply]
          change 2 * ‖z - linVec1 (1 / 2)‖ ^ 2 ≤
            ⟪linVec1 (2 * (z 0 - 1 / 2)) - linVec1 (2 * (1 / 2 - 1 / 2)), z - linVec1 (1 / 2)⟫_ℝ
          rw [← linVec1_of_agent (z - linVec1 (1 / 2)), PiLp.sub_apply, linVec1_apply,
            linNorm_sq_vec1, ← linVec1_of_agent (linVec1 _ - linVec1 _), PiLp.sub_apply,
            linVec1_apply, linVec1_apply, linInner_vec1]; ring_nf; exact le_rfl⟩
  have hsad : IsDcSaddlePoint fTilde X A b x₀ x₀ 0 0 :=
    isDcSaddlePoint_of_kkt rfl (Subsingleton.elim _ _)
      (mem_subdifferential_epsConsensusIndicator_zero_iff.mpr
        ⟨replicateVec_mem_epsConsensusSet le_rfl _, by simp⟩) fun i ↦ by
      have hx₀_mem : x₀ i ∈ agentConstraintSet (X i) 0 := by
        rw [mem_agentConstraintSet_iff, splitHead_zero_eq_id]
        exact ⟨by simp [X, linBox, x₀, linVec1_apply]; norm_num,
          Subsingleton.elim (splitTail 1 0 _) (0 : AgentSpace 0) ▸ zero_mem_nonnegOrthant 0⟩
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨agentExtendedObj_ne_bot _ _ _ _, agentExtendedObj_ne_top_iff.mpr hx₀_mem, fun z ↦ ?_⟩
      rw [agentExtendedObj_of_mem hx₀_mem]
      by_cases hz : z ∈ agentConstraintSet (X i) 0
      · rw [agentExtendedObj_of_mem hz, ← EReal.coe_add, EReal.coe_le_coe_iff,
          splitHead_zero_eq_id, splitHead_zero_eq_id]
        change fTilde i (x₀ i) + ⟪z - x₀ i, -(0 + (A i).adjoint (0 : AgentSpace 0))⟫_ℝ ≤ fTilde i z
        simp only [map_zero, add_zero, neg_zero, inner_zero_right]
        fin_cases i <;> · dsimp only [fTilde, x₀]; simp only [linVec1_apply, replicateVec_apply,
          sub_self, zero_pow two_ne_zero, mul_zero]; positivity
      · rw [agentExtendedObj_of_notMem hz]; exact le_top
  have hδ : (7 / 5 : ℝ) ∈ Set.Ioc 1 (1 + 2 * 1 * 1 / (2 ^ 2 + 1 ^ 2)) := by norm_num
  let ρ := 1 / (1 + linearContractDelta (7 / 5) 1)
  have hρ_bounds :=
    one_div_one_add_delta_bounds one_pos (by norm_num) one_pos (by norm_num) one_pos hδ
  have hρ : ρ ∈ Set.Ico (1 / (1 + linearContractDelta (7 / 5) 1)) 1 := ⟨le_rfl, hρ_bounds.2⟩
  have hρ_pos : 0 < ρ := by linarith [hρ_bounds.1]
  have hx₀_int : ∀ i : Fin 2, x₀ i ∈ interior (X i) := fun _ ↦ by
    simpa [x₀, X] using linVec1_mem_interior_box (R := 2) (c := 1 / 2) (by norm_num) (by norm_num)
  have hrun : IsDcDistAdmmRun fTilde X A b 1 (fun k ↦ ρ ^ k) x y lam mu := by
    refine ⟨one_pos, fun k ↦ pow_pos hρ_pos k, rfl, fun k i ↦ ?_, fun k ↦ ?_,
      fun k ↦ by ext i j; simp [dcDualUpdate_apply, x, y, lam], fun _ ↦ Subsingleton.elim _ _⟩
    · refine isDcXUpdate_of_kkt (g i) (hprob.obj_convexOn i)
        (by rw [splitHead_zero_eq_id]; exact (hsmooth i).hasFDerivAt (x (k + 1) i)) one_pos.le
        (by rw [mem_agentConstraintSet_iff,
          splitHead_zero_eq_id]; exact ⟨interior_subset (hx₀_int i),
          Subsingleton.elim (splitTail 1 0 (x (k + 1) i)) (0 : AgentSpace 0) ▸
            zero_mem_nonnegOrthant 0⟩) ?_
      rw [adjoint_splitHead, joinVec_zero_tail, splitHead_zero_eq_id]
      ext j; fin_cases i <;> simp [g, x, y, lam, mu, A, b, x₀, replicateVec_apply, linVec1_apply]
    · rw [show y (k + 1) = replicateVec (Fin 2) (linVec1 (1 / 2)) by rfl]
      refine isEpsConsensusOutput_of_rep (pow_nonneg hρ_pos.le _) ?_
      rw [networkMeanVec_def, Fin.sum_univ_two]; ext j
      simp [x, lam, x₀, replicateVec_apply, linVec1_apply]; ring
  have hne1 : fTilde 0 ≠ fTilde 1 := fun h ↦ by
    have hv := congrArg (fun f : AgentSpace 1 → ℝ ↦ f (linVec1 0)) h
    norm_num [fTilde, linVec1_apply] at hv
  have hne2 : x 0 ≠ x₀ := fun h ↦ by
    have hv := congrArg (fun v : NetworkSpace (Fin 2) 1 ↦ v 0 0) h
    norm_num [x, x₀, replicateVec_apply, linVec1_apply] at hv
  have hne3 : x₀ ≠ 0 := fun h ↦ by
    have hv := congrArg (fun v : NetworkSpace (Fin 2) 1 ↦ v 0 0) h
    norm_num [x₀, replicateVec_apply, linVec1_apply] at hv
  exact ⟨fTilde, X, A, b, g, σ_i, σ_i, 1, 2, 1, 7 / 5, ρ, fun k ↦ ρ ^ k, x, y, lam, mu,
    x₀, x₀, 0, 0, hne1, by norm_num, rfl, hne2, hne3,
    hprob, hsad, hrun, hstrong, hsmooth, one_pos, Fin.forall_fin_two.mpr (by norm_num [σ_i]),
    by norm_num, Fin.forall_fin_two.mpr (by norm_num [σ_i]), hx₀_int, fun _ ↦ hx₀_int, hδ, hρ,
    fun _ ↦ rfl, thm_linearrate_unconstrained hprob hsad hrun hstrong hsmooth one_pos
      (Fin.forall_fin_two.mpr (by norm_num [σ_i])) (by norm_num)
      (Fin.forall_fin_two.mpr (by norm_num [σ_i])) hx₀_int (fun _ ↦ hx₀_int) hδ hρ (fun _ ↦ rfl)⟩

end LinearWitness

end Papers.arxiv_2003_13742
