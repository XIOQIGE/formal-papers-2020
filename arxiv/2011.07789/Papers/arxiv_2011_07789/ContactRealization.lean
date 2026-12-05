module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-hua Weng, Tao Chen, Nan-jing Huang,
   Donal O'Regan, "A new class of fractional impulsive differential hemivariational inequalities
   with an application", arXiv:2011.07789v1, https://arxiv.org/abs/2011.07789. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07789.ContactSolvability

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Korn Partition Corollaries and Concrete Impulsive Realizations

This module complements Sections 3–5 of Weng–Chen–Huang–O'Regan (`arXiv:2011.07789v1`) with three
components under standard Lean axioms:

1. **Clamped Korn Coercivity Corollaries for Section 5**:
   `exists_korn_bound_contactDisplacementSpace`, `kornConst_contactDisplacementSpace`,
   `existsUnique_contact_abstract_of_partition`, and
   `existsUnique_contact_variational_of_partition`, deriving Korn's inequality directly from
   domain connectedness and `IsContactBoundaryPartition` (`σ_∂(Σ₁) > 0`).
2. **Concrete `m = 1` State-Dependent Impulsive Realization for Sections 3 & 4**:
   `unitHalfImpulseGrid` (`T = 1`, interior jump node `τ₁ = 1 / 2`) together with explicit
   nonlinear operators instantiating `Hypf`, `HypI`, `HypA`, `HypN`, `HypNStrong`, `HypJ`, `Hypg`,
   `HypO`, `HypJStar`, and `HypOStar`, culminating in `existsUnique_scalarModel_diff`,
   `converges_scalarModel_perturbed`, and `witness_theorem41_scalarModel`.
3. **Concrete 2D Unit-Disk Frictional Contact Realization for Section 5 (`m = 1`)**:
   `unitDiskOpens` (`B(0, 1) ⊆ ℝ²`), three-way boundary partition
   `isContactBoundaryPartition_unitDisk`, isotropic Hooke law, quadratic contact/friction
   potentials and perturbations, discontinuous step-jump body force `unitDiskStepBodyForce`, and
   state-dependent traction feedback instantiating `HypElasticity`, `HypContactF`, `HypContactI`,
   `HypContactJNu`, `HypContactJTau`, `HypContactBodyForce`, `HypContactSmallness`,
   `HypContactJStar`, and `HypContactSmallnessStar`, culminating in
   `existsUnique_unitDisk_contact_variational` and `witness_theorem52_unitDisk_contact`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
  VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2011_07789

/-! ### 1. Clamped Korn Coercivity Corollaries for Section 5 -/

section KornPartitionCorollaries

variable {d m : ℕ}

/-- **Korn's first clamped inequality on `ContactDisplacementSpace`** (`\label{e.6.v11}`):
on a connected bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) equipped with a three-way boundary
partition `∂Ω = Σ₁ ∪ Σ₂ ∪ Σ₃` satisfying `σ_∂(Σ₁) > 0`, there exists `C_korn > 0` such that
`C_korn ‖u‖² ≤ ‖contactStrainL u‖²` for every `u ∈ 𝒱`. -/
theorem exists_korn_bound_contactDisplacementSpace (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsContactBoundaryPartition Ω S₁ S₂ S₃) :
    ∃ C_korn : ℝ, 0 < C_korn ∧ ∀ u : ContactDisplacementSpace hd hΩ S₁,
      C_korn * ‖u‖ ^ 2 ≤ ‖contactStrainL hd hΩ S₁ u‖ ^ 2 := by
  obtain ⟨C_korn, hC_pos, hkorn⟩ := exists_korn_bound_mixedDirichletH1Vec hd hΩ hconn hpart
  refine ⟨C_korn, hC_pos, fun u ↦ ?_⟩
  obtain ⟨hnorm, hstrain⟩ := norm_toMixedDirichlet_and_contactStrainL hd hΩ S₁ u
  simpa only [hnorm, hstrain] using hkorn (u : MixedDirichletH1Vec hd hΩ S₁)

/-- Canonical clamped Korn coercivity constant on `ContactDisplacementSpace` extracted from
`IsConnected Ω` and `IsContactBoundaryPartition Ω S₁ S₂ S₃`. -/
def kornConst_contactDisplacementSpace (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsContactBoundaryPartition Ω S₁ S₂ S₃) : ℝ :=
  (exists_korn_bound_contactDisplacementSpace hd hΩ hconn hpart).choose

/-- Positivity of `kornConst_contactDisplacementSpace`. -/
theorem kornConst_contactDisplacementSpace_pos (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsContactBoundaryPartition Ω S₁ S₂ S₃) :
    0 < kornConst_contactDisplacementSpace hd hΩ hconn hpart :=
  (exists_korn_bound_contactDisplacementSpace hd hΩ hconn hpart).choose_spec.1

/-- Strain coercivity estimate for `kornConst_contactDisplacementSpace`. -/
theorem kornConst_contactDisplacementSpace_bound (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsContactBoundaryPartition Ω S₁ S₂ S₃)
    (u : ContactDisplacementSpace hd hΩ S₁) :
    kornConst_contactDisplacementSpace hd hΩ hconn hpart * ‖u‖ ^ 2 ≤
      ‖contactStrainL hd hΩ S₁ u‖ ^ 2 :=
  (exists_korn_bound_contactDisplacementSpace hd hΩ hconn hpart).choose_spec.2 u

/-- **Partition form of Theorem 5.1 (`\label{hvinqdl}`, abstract formulation)**:
unique solvability of Problem 5.3 (`\label{p4}`) directly from `IsConnected Ω` and
`IsContactBoundaryPartition Ω S₁ S₂ S₃`, deriving Korn coercivity internally. -/
theorem existsUnique_contact_abstract_of_partition (g : ImpulseGrid m) (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsContactBoundaryPartition Ω S₁ S₂ S₃)
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ‖ν x‖ = 1)
    {κ p M₁ L_𝔸 m_𝔸 c_bar0 α_ν1 c_bar1 α_ν2 c₀ : ℝ}
    {φ : ℝ → ℝ}
    {Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂}
    {F_op : ℝ → BoundaryL2Vec Ω S₂ → ContactDisplacementSpace hd hΩ S₁ → BoundaryL2Vec Ω S₂}
    {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    {j_ν : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f₀ : ℝ → VolumeL2Vec Ω}
    (h𝔸 : HypElasticity Ω L_𝔸 m_𝔸 𝔸)
    (hF : HypContactF g hd hΩ S₁ S₂ κ p M₁ φ F_op)
    (hjν : HypContactJNu Ω S₃ c_bar0 α_ν1 j_ν)
    (hjτ : HypContactJTau Ω S₃ c_bar1 α_ν2 j_τ)
    (hf₀ : HypContactBodyForce g f₀)
    (hc₀_pos : 0 < c₀)
    (hc₀_trace : ‖contactTraceLpL hd hΩ S₁ S₃‖ ≤ c₀)
    (hc₀_trac : ‖tractionTraceL hd hΩ S₁ S₂‖ ≤ c₀)
    (h0 : HypContactSmallness g κ M₁
      (m_𝔸 * kornConst_contactDisplacementSpace hd hΩ hconn hpart) α_ν1 α_ν2 c₀)
    (f₂₀ : BoundaryL2Vec Ω S₂) :
    ∃! sol : ImpulsiveCont g (BoundaryL2Vec Ω S₂) ×
        ImpulsiveCont g (ContactDisplacementSpace hd hΩ S₁),
      IsAbstractContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op
        (fun _ ↦ contactElasticOp hd hΩ S₁ 𝔸) (fun _ ↦ j_ν) (fun _ ↦ j_τ) f₀ sol.1 sol.2 :=
  existsUnique_contact_abstract g hd hΩ hν_meas hν_unit h𝔸
    (kornConst_contactDisplacementSpace_pos hd hΩ hconn hpart)
    (kornConst_contactDisplacementSpace_bound hd hΩ hconn hpart)
    hF hjν hjτ hf₀ hc₀_pos hc₀_trace hc₀_trac h0 f₂₀

/-- **Partition form of Theorem 5.1 (`\label{hvinqdl}`, variational formulation)**:
unique solvability of Problem 5.2 (`\label{p3}`) directly from `IsConnected Ω` and
`IsContactBoundaryPartition Ω S₁ S₂ S₃`, deriving Korn coercivity internally. -/
theorem existsUnique_contact_variational_of_partition (g : ImpulseGrid m) (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsContactBoundaryPartition Ω S₁ S₂ S₃)
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ‖ν x‖ = 1)
    {κ p M₁ L_𝔸 m_𝔸 c_bar0 α_ν1 c_bar1 α_ν2 c₀ : ℝ}
    {φ : ℝ → ℝ}
    {Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂}
    {F_op : ℝ → BoundaryL2Vec Ω S₂ → ContactDisplacementSpace hd hΩ S₁ → BoundaryL2Vec Ω S₂}
    {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    {j_ν : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f₀ : ℝ → VolumeL2Vec Ω}
    (h𝔸 : HypElasticity Ω L_𝔸 m_𝔸 𝔸)
    (hF : HypContactF g hd hΩ S₁ S₂ κ p M₁ φ F_op)
    (hjν : HypContactJNu Ω S₃ c_bar0 α_ν1 j_ν)
    (hjτ : HypContactJTau Ω S₃ c_bar1 α_ν2 j_τ)
    (hf₀ : HypContactBodyForce g f₀)
    (hc₀_pos : 0 < c₀)
    (hc₀_trace : ‖contactTraceLpL hd hΩ S₁ S₃‖ ≤ c₀)
    (hc₀_trac : ‖tractionTraceL hd hΩ S₁ S₂‖ ≤ c₀)
    (h0 : HypContactSmallness g κ M₁
      (m_𝔸 * kornConst_contactDisplacementSpace hd hΩ hconn hpart) α_ν1 α_ν2 c₀)
    (f₂₀ : BoundaryL2Vec Ω S₂) :
    ∃! sol : ImpulsiveCont g (BoundaryL2Vec Ω S₂) ×
        ImpulsiveCont g (ContactDisplacementSpace hd hΩ S₁),
      IsVariationalContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op 𝔸 f₀
        (fun _ ↦ j_ν) (fun _ ↦ j_τ) sol.1 sol.2 :=
  existsUnique_contact_variational g hd hΩ hν_meas hν_unit h𝔸
    (kornConst_contactDisplacementSpace_pos hd hΩ hconn hpart)
    (kornConst_contactDisplacementSpace_bound hd hΩ hconn hpart)
    hF hjν hjτ hf₀ hc₀_pos hc₀_trace hc₀_trac h0 f₂₀

end KornPartitionCorollaries

/-! ### 2. Shared Impulsive Grid (`m = 1`), Radial Contraction, and Quadratic Potentials -/

section SharedRealizationTools

/-- Concrete `m = 1` impulse grid `0 = τ₀ < τ₁ = 1/2 < τ₂ = 1` on `[0, 1]` with one interior
impulse node at `t = 1 / 2`. -/
def unitHalfImpulseGrid : ImpulseGrid 1 where
  T := 1
  τ := ![0, 1 / 2, 1]
  strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    norm_num
  zero_eq := rfl
  last_eq := rfl

/-- Terminal horizon of `unitHalfImpulseGrid`. -/
@[simp] theorem unitHalfImpulseGrid_T : unitHalfImpulseGrid.T = 1 := by rfl

/-- Interior impulse node of `unitHalfImpulseGrid` at `1 / 2`. -/
@[simp] theorem unitHalfImpulseGrid_node_first : unitHalfImpulseGrid.node 0 = 1 / 2 := by rfl

private lemma one_lt_gamma_half : 1 < Real.Gamma (1 / 2) := by
  have h := Real.Gamma_mul_Gamma_add_half (1 / 2)
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by ring
  have h2 : 2 * (1 / 2 : ℝ) = 1 := by ring
  have h3 : (1 : ℝ) - 1 = 0 := by ring
  rw [h1, h2, h3, Real.Gamma_one, mul_one, Real.rpow_zero, one_mul, one_mul] at h
  rw [h, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])

/-- Smooth bounded radial Lipschitz map `v ↦ (1 + ‖v‖)⁻¹ • v` on any real normed space. -/
def radialCap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : E :=
  (1 + ‖v‖)⁻¹ • v

/-- Uniform unit bound `‖radialCap v‖ ≤ 1`. -/
theorem norm_radialCap_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ‖radialCap v‖ ≤ 1 := by
  have hpos : 0 < 1 + ‖v‖ := by linarith [norm_nonneg v]
  rw [radialCap, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos,
    mul_one]
  linarith [norm_nonneg v]

/-- Global `2`-Lipschitz estimate `‖radialCap u - radialCap v‖ ≤ 2 * ‖u - v‖`. -/
theorem norm_radialCap_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) :
    ‖radialCap u - radialCap v‖ ≤ 2 * ‖u - v‖ := by
  let a : ℝ := (1 + ‖u‖)⁻¹
  let b : ℝ := (1 + ‖v‖)⁻¹
  have hu_pos : 0 < 1 + ‖u‖ := by linarith [norm_nonneg u]
  have hv_pos : 0 < 1 + ‖v‖ := by linarith [norm_nonneg v]
  have ha_nn : 0 ≤ a := inv_nonneg.mpr hu_pos.le
  have hb_nn : 0 ≤ b := inv_nonneg.mpr hv_pos.le
  have ha_le : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg u])
  have hbv_le : b * ‖v‖ ≤ 1 := by
    dsimp only [b]
    rw [inv_mul_le_iff₀ hv_pos, mul_one]
    linarith [norm_nonneg v]
  have hsplit : radialCap u - radialCap v = a • (u - v) + (a - b) • v := by
    change a • u - b • v = a • (u - v) + (a - b) • v
    rw [smul_sub, sub_smul]
    abel
  have hab : a - b = (‖v‖ - ‖u‖) * a * b := by
    dsimp only [a, b]
    field_simp
    ring
  have h1 : ‖a • (u - v)‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha_nn]
    exact (mul_le_mul_of_nonneg_right ha_le (norm_nonneg _)).trans_eq (one_mul _)
  have h2 : ‖(a - b) • v‖ ≤ ‖u - v‖ := by
    rw [norm_smul, hab, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ha_nn,
      abs_of_nonneg hb_nn, mul_assoc, mul_assoc]
    have hab_le : a * (b * ‖v‖) ≤ 1 :=
      (mul_le_mul ha_le hbv_le (mul_nonneg hb_nn (norm_nonneg v)) zero_le_one).trans_eq (mul_one 1)
    have hnorm_diff : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le u v
    exact (mul_le_mul hnorm_diff hab_le (by positivity) (norm_nonneg _)).trans_eq (mul_one _)
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

private lemma hasStrictFDerivAt_quadNormSq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (α : ℝ) (z : E) :
    HasStrictFDerivAt (fun w : E ↦ (α / 2) * ‖w‖ ^ 2) (α • innerSL ℝ z) z := by
  have hfun : (fun w : E ↦ (α / 2) * ‖w‖ ^ 2) = fun w : E ↦ (α / 2) * ⟪w, w⟫_ℝ :=
    funext fun w ↦ by rw [real_inner_self_eq_norm_sq]
  rw [hfun]
  have hd := ((hasStrictFDerivAt_id z).inner ℝ (hasStrictFDerivAt_id z)).const_mul (α / 2)
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    innerSL_apply_apply, smul_eq_mul, id_eq]
  rw [real_inner_comm z v]
  ring

private lemma locallyLipschitzOn_quadNormSq {E : Type*} [NormedAddCommGroup E] (α : ℝ) :
    LocallyLipschitzOn Set.univ (fun w : E ↦ (α / 2) * ‖w‖ ^ 2) := by
  intro z _
  let K : ℝ≥0 := ⟨|α| * (‖z‖ + 1), by positivity⟩
  refine ⟨K, Metric.ball z 1, nhdsWithin_univ z ▸ Metric.ball_mem_nhds z zero_lt_one, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  have hu_le : ‖u‖ ≤ ‖z‖ + 1 := by
    have h1 := norm_sub_norm_le u z
    have h2 : ‖u - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    linarith
  have hv_le : ‖v‖ ≤ ‖z‖ + 1 := by
    have h1 := norm_sub_norm_le v z
    have h2 : ‖v - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    linarith
  rw [Real.dist_eq, dist_eq_norm]
  calc |(α / 2) * ‖u‖ ^ 2 - (α / 2) * ‖v‖ ^ 2|
      = (|α| / 2) * (|‖u‖ - ‖v‖| * (‖u‖ + ‖v‖)) := by
        rw [show (α / 2) * ‖u‖ ^ 2 - (α / 2) * ‖v‖ ^ 2 =
          (α / 2) * ((‖u‖ - ‖v‖) * (‖u‖ + ‖v‖)) by ring]
        rw [abs_mul, abs_div, Nat.abs_ofNat, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
    _ ≤ (|α| / 2) * (‖u - v‖ * (2 * (‖z‖ + 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (abs_norm_sub_norm_le u v) (by linarith)
          (add_nonneg (norm_nonneg u) (norm_nonneg v)) (norm_nonneg _)
    _ = (K : ℝ) * ‖u - v‖ := by
        change _ = (|α| * (‖z‖ + 1)) * ‖u - v‖
        ring

private lemma clarkeSubdiff_quadNormSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (z : E) :
    clarkeSubdiff (fun w : E ↦ (α / 2) * ‖w‖ ^ 2) z = {α • innerSL ℝ z} :=
  clarkeSubdiff_eq_singleton_of_hasStrictFDerivAt (hasStrictFDerivAt_quadNormSq α z)

private lemma clarkeDirDeriv_quadNormSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (z v : E) :
    clarkeDirDeriv (fun w : E ↦ (α / 2) * ‖w‖ ^ 2) z v = α * ⟪z, v⟫_ℝ := by
  rw [clarkeDirDeriv_eq_of_hasStrictFDerivAt (hasStrictFDerivAt_quadNormSq α z) v]
  simp [smul_eq_mul]

private lemma norm_smul_innerSL_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (z : E) :
    ‖c • innerSL ℝ z‖ ≤ |c| * ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm]

end SharedRealizationTools

/-! ### 3. Concrete `m = 1` State-Dependent Impulsive Model for Sections 3 and 4 -/

section ConcreteScalarModel

/-- Nonlinear state-dependent fractional drift `f(t, z, y) = (1/16) (1 + t) (radialCap z +
radialCap y)` on `Z₁ = Z₂ = ℝ`. -/
def scalarFeedbackDrift (t z y : ℝ) : ℝ :=
  (1 / 16) * (1 + t) * (radialCap z + radialCap y)

/-- State-dependent impulse map `Θ₀(z) = (1/2) z + 1` at `τ₁ = 1/2`. -/
def scalarImpulseMap (_ : Fin 1) (z : ℝ) : ℝ :=
  (1 / 2) * z + 1

/-- Strongly monotone time-dependent operator `A(t, y) = ((4 + t) y) • id` on `ℝ`. -/
def scalarEllipticOp (t y : ℝ) : StrongDual ℝ ℝ :=
  ((4 + t) * y) • ContinuousLinearMap.id ℝ ℝ

/-- Identity trace operator `N = id : ℝ →L[ℝ] ℝ` (both compact and surjective on `ℝ`). -/
def scalarIdentityTrace : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.id ℝ ℝ

/-- Smooth potential `J(t, y) = (1 + t) (y² / 2)` on `ℝ`. -/
def scalarQuadraticPotential (t y : ℝ) : ℝ :=
  ((1 + t) / 2) * ‖y‖ ^ 2

/-- Smooth bounded-gradient rational perturbation `J_δ(t, y) = (1 + t)(y² / 2) +
(1/4) min(max(δ, 0), 1) (1 + y²)⁻¹`. -/
def scalarPerturbedPotential (δ t y : ℝ) : ℝ :=
  ((1 + t) / 2) * ‖y‖ ^ 2 + (1 / 4) * min (max δ 0) 1 * (1 + y ^ 2)⁻¹

/-- State-dependent affine load operator `gOp(t, z) = (1 + t + (1/2) z) • id` on `ℝ`. -/
def scalarLoadMap (t z : ℝ) : StrongDual ℝ ℝ :=
  (1 + t + (1 / 2) * z) • ContinuousLinearMap.id ℝ ℝ

/-- Concrete `m = 1` realization of `(Hf)` (`Hypf`). -/
theorem hypf_scalarFeedbackDrift :
    Hypf unitHalfImpulseGrid (1 / 2) (1 / 4) (1 / 4) (fun _ ↦ 1 / 4) scalarFeedbackDrift := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 unitHalfImpulseGrid.T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  rw [hypf_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, memLp_const (1 / 4 : ℝ),
    fun _ _ ↦ by norm_num, ?_⟩
  · intro z y
    dsimp only [scalarFeedbackDrift]
    exact (((continuous_const.mul (continuous_const.add continuous_id)).mul
      continuous_const)).continuousOn
  · intro t ht z₁ z₂ y₁ y₂
    rw [unitHalfImpulseGrid_T] at ht
    have ht_bd : |(1 / 16 : ℝ) * (1 + t)| ≤ 1 / 8 := by
      rw [abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    calc ‖scalarFeedbackDrift t z₁ y₁ - scalarFeedbackDrift t z₂ y₂‖
        = |(1 / 16 : ℝ) * (1 + t)| *
            ‖(radialCap z₁ - radialCap z₂) + (radialCap y₁ - radialCap y₂)‖ := by
          dsimp only [scalarFeedbackDrift]
          rw [show (1 / 16 : ℝ) * (1 + t) * (radialCap z₁ + radialCap y₁) -
              (1 / 16) * (1 + t) * (radialCap z₂ + radialCap y₂) =
            (1 / 16 * (1 + t)) * ((radialCap z₁ - radialCap z₂) + (radialCap y₁ - radialCap y₂))
            by ring, norm_mul, Real.norm_eq_abs]
      _ ≤ (1 / 8) * (2 * ‖z₁ - z₂‖ + 2 * ‖y₁ - y₂‖) := by
          refine mul_le_mul ht_bd ?_ (norm_nonneg _) (by norm_num)
          exact (norm_add_le _ _).trans
            (add_le_add (norm_radialCap_sub_le z₁ z₂) (norm_radialCap_sub_le y₁ y₂))
      _ = (1 / 4) * (‖z₁ - z₂‖ + ‖y₁ - y₂‖) := by ring
  · intro t ht z y
    rw [unitHalfImpulseGrid_T] at ht
    have ht_nn : 0 ≤ (1 / 16 : ℝ) * (1 + t) := by linarith [ht.1]
    have hsum : ‖radialCap z + radialCap y‖ ≤ 2 :=
      (norm_add_le _ _).trans
        ((add_le_add (norm_radialCap_le_one z) (norm_radialCap_le_one y)).trans_eq (by norm_num))
    dsimp only [scalarFeedbackDrift]
    rw [norm_mul, Real.norm_of_nonneg ht_nn]
    calc (1 / 16 : ℝ) * (1 + t) * ‖radialCap z + radialCap y‖
        ≤ (1 / 16) * 2 * 2 := mul_le_mul (by linarith [ht.2]) hsum (norm_nonneg _) (by norm_num)
      _ = 1 / 4 := by ring

/-- Concrete `m = 1` realization of `(HI)` (`HypI`). -/
theorem hypI_scalarImpulseMap :
    HypI (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) scalarImpulseMap := by
  rw [hypI_iff]
  intro j
  refine ⟨by norm_num, ?_, fun z₁ z₂ ↦ ?_⟩
  · intro s hs
    obtain ⟨R, hR⟩ := hs.subset_closedBall 0
    refine isBounded_iff_forall_norm_le.mpr ⟨(1 / 2) * max R 0 + 1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_le : ‖z‖ ≤ max R 0 := by
      have h1 : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hz
      exact h1.trans (le_max_left R 0)
    dsimp only [scalarImpulseMap]
    calc ‖(1 / 2 : ℝ) * z + 1‖ ≤ (1 / 2) * ‖z‖ + 1 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_one]
      _ ≤ (1 / 2) * max R 0 + 1 := by linarith
  · dsimp only [scalarImpulseMap]
    rw [show (1 / 2 : ℝ) * z₁ + 1 - ((1 / 2) * z₂ + 1) = (1 / 2) * (z₁ - z₂) by ring,
      norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Concrete `m = 1` realization of `(HA)` (`HypA`). -/
theorem hypA_scalarEllipticOp :
    HypA unitHalfImpulseGrid 4 scalarEllipticOp := by
  rw [hypA_iff]
  refine ⟨by norm_num, fun y ↦ ?_, fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · dsimp only [scalarEllipticOp]
    exact (((continuous_const.add continuous_id).mul continuous_const).smul
      continuous_const).continuousOn
  · intro s hs
    obtain ⟨R, hR⟩ := hs.subset_closedBall 0
    rw [unitHalfImpulseGrid_T] at ht
    refine isBounded_iff_forall_norm_le.mpr ⟨5 * max R 0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy_le : ‖y‖ ≤ max R 0 :=
      (by simpa [mem_closedBall, dist_zero_right] using hR hy : ‖y‖ ≤ R).trans (le_max_left R 0)
    dsimp only [scalarEllipticOp]
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (by linarith [ht.1])]
    calc (4 + t) * ‖y‖ * ‖ContinuousLinearMap.id ℝ ℝ‖
        ≤ 5 * max R 0 * 1 := by
          refine mul_le_mul ?_ ContinuousLinearMap.norm_id_le (norm_nonneg _) (by positivity)
          exact mul_le_mul (by linarith [ht.2]) hy_le (norm_nonneg y) (by norm_num)
      _ = 5 * max R 0 := mul_one _
  · refine isDemicontinuous_of_continuous ?_
    exact (continuous_const.mul continuous_id).smul continuous_const
  · rw [unitHalfImpulseGrid_T] at ht
    refine ⟨by norm_num, fun y₁ y₂ ↦ ?_⟩
    dsimp only [scalarEllipticOp]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    have hdiff : (4 + t) * y₁ * (y₁ - y₂) - (4 + t) * y₂ * (y₁ - y₂) =
        (4 + t) * (y₁ - y₂) ^ 2 := by ring
    rw [hdiff]
    nlinarith [ht.1, sq_nonneg (y₁ - y₂)]

/-- Concrete `m = 1` realization of `(HN)` (`HypN`). -/
theorem hypN_scalarIdentityTrace :
    HypN scalarIdentityTrace :=
  hypN_iff.mpr (isCompactOperator_id_iff_locallyCompactSpace.mpr inferInstance)

/-- Concrete `m = 1` realization of the literal printed `(HN)` (`HypNStrong`). -/
theorem hypNStrong_scalarIdentityTrace :
    HypNStrong scalarIdentityTrace :=
  hypNStrong_iff.mpr ⟨isCompactOperator_id_iff_locallyCompactSpace.mpr inferInstance,
    Function.surjective_id⟩

/-- Concrete `m = 1` realization of `(HJ)` (`HypJ`). -/
theorem hypJ_scalarQuadraticPotential :
    HypJ unitHalfImpulseGrid 2 1 scalarQuadraticPotential := by
  rw [hypJ_iff]
  refine ⟨by norm_num, by norm_num, fun x ↦ ?_, fun t _ ↦ locallyLipschitzOn_quadNormSq (1 + t),
    fun t ht x θ hθ ↦ ?_, fun t ht y₁ y₂ θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  · dsimp only [scalarQuadraticPotential]
    exact (((continuous_const.add continuous_id).div_const 2).mul continuous_const).continuousOn
  · rw [unitHalfImpulseGrid_T] at ht
    change θ ∈ clarkeSubdiff (fun w ↦ ((1 + t) / 2) * ‖w‖ ^ 2) x at hθ
    rw [clarkeSubdiff_quadNormSq (1 + t) x, Set.mem_singleton_iff] at hθ
    subst hθ
    calc ‖(1 + t) • innerSL ℝ x‖
        ≤ |1 + t| * ‖x‖ := norm_smul_innerSL_le (1 + t) x
      _ ≤ 2 * (‖x‖ + 1) := by
          rw [abs_of_nonneg (by linarith [ht.1])]
          nlinarith [ht.2, norm_nonneg x]
  · rw [unitHalfImpulseGrid_T] at ht
    change θ₁ ∈ clarkeSubdiff (fun w ↦ ((1 + t) / 2) * ‖w‖ ^ 2) y₁ at hθ₁
    change θ₂ ∈ clarkeSubdiff (fun w ↦ ((1 + t) / 2) * ‖w‖ ^ 2) y₂ at hθ₂
    rw [clarkeSubdiff_quadNormSq (1 + t) y₁, Set.mem_singleton_iff] at hθ₁
    rw [clarkeSubdiff_quadNormSq (1 + t) y₂, Set.mem_singleton_iff] at hθ₂
    subst hθ₁; subst hθ₂
    simp only [sub_apply, smul_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hpos : 0 ≤ (1 + t) * (y₁ - y₂) ^ 2 := mul_nonneg (by linarith [ht.1]) (sq_nonneg _)
    nlinarith [sq_nonneg (y₁ - y₂)]

private lemma hasStrictFDerivAt_inv_one_add_sq (c y : ℝ) :
    HasStrictFDerivAt (fun x : ℝ ↦ c * (1 + x ^ 2)⁻¹)
      ((c * (-(2 * y) / (1 + y ^ 2) ^ 2)) • ContinuousLinearMap.id ℝ ℝ) y := by
  have h1 : HasStrictDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (0 + 2 * y ^ (2 - 1)) y :=
    (hasStrictDerivAt_const y (1 : ℝ)).add (hasStrictDerivAt_pow 2 y)
  have h1' : HasStrictDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * y) y := by
    simpa using h1
  have hinv : HasStrictDerivAt (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)
      (-((1 + y ^ 2) ^ 2)⁻¹ * (2 * y)) y :=
    (hasStrictDerivAt_inv (by positivity : (1 + y ^ 2 : ℝ) ≠ 0)).comp y h1'
  have h2 : HasStrictDerivAt (fun x : ℝ ↦ c * (1 + x ^ 2)⁻¹)
      (c * (-((1 + y ^ 2) ^ 2)⁻¹ * (2 * y))) y :=
    hinv.const_mul c
  refine h2.hasStrictFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

private lemma hasStrictFDerivAt_scalarPerturbedPotential (δ t y : ℝ) :
    let ε : ℝ := (1 / 4) * min (max δ 0) 1
    HasStrictFDerivAt (scalarPerturbedPotential δ t)
      ((1 + t) • innerSL ℝ y +
        (ε * (-(2 * y) / (1 + y ^ 2) ^ 2)) • ContinuousLinearMap.id ℝ ℝ) y := by
  intro ε
  exact (hasStrictFDerivAt_quadNormSq (1 + t) y).add (hasStrictFDerivAt_inv_one_add_sq ε y)

private lemma locallyLipschitzOn_inv_one_add_sq (c : ℝ) :
    LocallyLipschitzOn Set.univ (fun x : ℝ ↦ c * (1 + x ^ 2)⁻¹) := by
  have hlip : LipschitzWith ⟨|c|, abs_nonneg c⟩ (fun x : ℝ ↦ c * (1 + x ^ 2)⁻¹) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hpos_a : 0 < 1 + a ^ 2 := by positivity
    have hpos_b : 0 < 1 + b ^ 2 := by positivity
    have hdiff : c * (1 + a ^ 2)⁻¹ - c * (1 + b ^ 2)⁻¹ =
        c * ((b - a) * (a + b) / ((1 + a ^ 2) * (1 + b ^ 2))) := by
      field_simp
      ring
    have hsum_le : |a + b| ≤ (1 + a ^ 2) * (1 + b ^ 2) := by
      have hab : |a + b| ≤ |a| + |b| := abs_add_le a b
      have ha1 : |a| ≤ (1 + a ^ 2) / 2 := by nlinarith [sq_nonneg (|a| - 1), sq_abs a]
      have hb1 : |b| ≤ (1 + b ^ 2) / 2 := by nlinarith [sq_nonneg (|b| - 1), sq_abs b]
      nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg (sq_nonneg a) (sq_nonneg b)]
    have hfrac_le : |a + b| / ((1 + a ^ 2) * (1 + b ^ 2)) ≤ 1 :=
      (div_le_one (mul_pos hpos_a hpos_b)).mpr hsum_le
    rw [hdiff, abs_mul, abs_div, abs_mul, abs_sub_comm b a,
      abs_of_pos (mul_pos hpos_a hpos_b), mul_div_assoc]
    change |c| * (|a - b| * (|a + b| / ((1 + a ^ 2) * (1 + b ^ 2)))) ≤ |c| * |a - b|
    calc |c| * (|a - b| * (|a + b| / ((1 + a ^ 2) * (1 + b ^ 2))))
        ≤ |c| * (|a - b| * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hfrac_le (abs_nonneg _)) (abs_nonneg c)
      _ = |c| * |a - b| := by ring
  exact hlip.locallyLipschitz.locallyLipschitzOn

/-- Concrete `m = 1` realization of `(HJ)` for the perturbed potential family. -/
theorem hypJ_scalarPerturbedPotential (δ : ℝ) :
    HypJ unitHalfImpulseGrid 3 1 (scalarPerturbedPotential δ) := by
  let ε : ℝ := (1 / 4) * min (max δ 0) 1
  have hε_nn : 0 ≤ ε := by positivity
  have hε_le : ε ≤ 1 / 4 := by
    dsimp only [ε]
    nlinarith [min_le_right (max δ 0) 1]
  rw [hypJ_iff]
  refine ⟨by norm_num, by norm_num, fun x ↦ ?_, fun t _ ↦ ?_, fun t ht x θ hθ ↦ ?_,
    fun t ht y₁ y₂ θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  · dsimp only [scalarPerturbedPotential]
    exact ((((continuous_const.add continuous_id).div_const 2).mul continuous_const).add
      continuous_const).continuousOn
  · exact (locallyLipschitzOn_quadNormSq (1 + t)).add (locallyLipschitzOn_inv_one_add_sq ε)
  · rw [unitHalfImpulseGrid_T] at ht
    rw [clarkeSubdiff_eq_singleton_of_hasStrictFDerivAt
      (hasStrictFDerivAt_scalarPerturbedPotential δ t x), Set.mem_singleton_iff] at hθ
    subst hθ
    have h2y_le : |-(2 * x) / (1 + x ^ 2) ^ 2| ≤ 1 := by
      rw [abs_div, abs_neg, abs_mul, Nat.abs_ofNat,
        abs_of_pos (show 0 < (1 + x ^ 2) ^ 2 by positivity), div_le_one (by positivity)]
      nlinarith [sq_nonneg (|x| - 1), sq_abs x, sq_nonneg (x ^ 2)]
    have hterm2 : ‖(ε * (-(2 * x) / (1 + x ^ 2) ^ 2)) • ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε_nn]
      calc ε * |-(2 * x) / (1 + x ^ 2) ^ 2| * ‖ContinuousLinearMap.id ℝ ℝ‖
          ≤ (1 / 4) * 1 * 1 := by
            refine mul_le_mul ?_ ContinuousLinearMap.norm_id_le (by positivity) (by norm_num)
            exact mul_le_mul hε_le h2y_le (abs_nonneg _) (by norm_num)
        _ ≤ 1 := by norm_num
    refine (norm_add_le _ _).trans ?_
    have hterm1 : ‖(1 + t) • innerSL ℝ x‖ ≤ 2 * ‖x‖ := by
      refine (norm_smul_innerSL_le (1 + t) x).trans ?_
      rw [abs_of_nonneg (by linarith [ht.1])]
      nlinarith [ht.2, norm_nonneg x]
    linarith [norm_nonneg x]
  · rw [unitHalfImpulseGrid_T] at ht
    rw [clarkeSubdiff_eq_singleton_of_hasStrictFDerivAt
      (hasStrictFDerivAt_scalarPerturbedPotential δ t y₁), Set.mem_singleton_iff] at hθ₁
    rw [clarkeSubdiff_eq_singleton_of_hasStrictFDerivAt
      (hasStrictFDerivAt_scalarPerturbedPotential δ t y₂), Set.mem_singleton_iff] at hθ₂
    subst hθ₁; subst hθ₂
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      RCLike.inner_apply, conj_trivial, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    let D : ℝ := (1 + y₁ ^ 2) ^ 2 * (1 + y₂ ^ 2) ^ 2
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    let P : ℝ := -1 + 2 * y₁ * y₂ + y₁ * y₂ * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2)
    have hP_nonneg : 0 ≤ 2 * D + P := by
      have hsos : 2 * D + P =
          1 + (y₁ + y₂) ^ 2 + 3 * y₁ ^ 2 + 3 * y₂ ^ 2 + (3 / 2) * y₁ ^ 4 + (3 / 2) * y₂ ^ 4 +
            8 * y₁ ^ 2 * y₂ ^ 2 + (1 / 2) * (y₁ ^ 2 + y₁ * y₂) ^ 2 +
            (1 / 2) * (y₂ ^ 2 + y₁ * y₂) ^ 2 + 4 * y₁ ^ 4 * y₂ ^ 2 +
            4 * y₁ ^ 2 * y₂ ^ 4 + 2 * y₁ ^ 4 * y₂ ^ 4 := by
        dsimp only [D, P]
        ring
      rw [hsos]
      positivity
    have hpert_ge : -4 * (y₁ - y₂) ^ 2 ≤
        (-(2 * y₁) / (1 + y₁ ^ 2) ^ 2 - -(2 * y₂) / (1 + y₂ ^ 2) ^ 2) * (y₁ - y₂) := by
      have halg : (-(2 * y₁) / (1 + y₁ ^ 2) ^ 2 - -(2 * y₂) / (1 + y₂ ^ 2) ^ 2) * (y₁ - y₂) -
          (-4 * (y₁ - y₂) ^ 2) = 2 * (y₁ - y₂) ^ 2 * (2 * D + P) / D := by
        dsimp only [D, P]
        field_simp
        ring
      have hrhs : 0 ≤ 2 * (y₁ - y₂) ^ 2 * (2 * D + P) / D :=
        div_nonneg (mul_nonneg (by positivity) hP_nonneg) hD_pos.le
      linarith
    have hquad_eq :
        (1 + t) * ((y₁ - y₂) * y₁) +
            1 / 4 * min (max δ 0) 1 * (-(2 * y₁) / (1 + y₁ ^ 2) ^ 2) * (y₁ - y₂) -
          ((1 + t) * ((y₁ - y₂) * y₂) +
            1 / 4 * min (max δ 0) 1 * (-(2 * y₂) / (1 + y₂ ^ 2) ^ 2) * (y₁ - y₂)) =
        (1 + t) * (y₁ - y₂) ^ 2 +
          ε * ((-(2 * y₁) / (1 + y₁ ^ 2) ^ 2 - -(2 * y₂) / (1 + y₂ ^ 2) ^ 2) * (y₁ - y₂)) := by
      dsimp only [ε]
      ring
    rw [hquad_eq]
    have h1 : -4 * ε * (y₁ - y₂) ^ 2 ≤
        ε * ((-(2 * y₁) / (1 + y₁ ^ 2) ^ 2 - -(2 * y₂) / (1 + y₂ ^ 2) ^ 2) * (y₁ - y₂)) := by
      have hm := mul_le_mul_of_nonneg_left hpert_ge hε_nn
      linarith
    nlinarith [ht.1, hε_le, sq_nonneg (y₁ - y₂)]

/-- Concrete `m = 1` realization of `(Hg)` (`Hypg`). -/
theorem hypg_scalarLoadMap :
    Hypg unitHalfImpulseGrid (1 / 2) scalarLoadMap := by
  rw [hypg_iff]
  refine ⟨by norm_num, fun z ↦ ?_, fun t _ z₁ z₂ ↦ ?_⟩
  · dsimp only [scalarLoadMap]
    exact (((continuous_const.add continuous_id).add continuous_const).smul
      continuous_const).continuousOn
  · dsimp only [scalarLoadMap]
    rw [← sub_smul, show 1 + t + (1 / 2 : ℝ) * z₁ - (1 + t + (1 / 2) * z₂) =
        (1 / 2) * (z₁ - z₂) by ring, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.norm_eq_abs]
    calc (1 / 2 : ℝ) * ‖z₁ - z₂‖ * ‖ContinuousLinearMap.id ℝ ℝ‖
        ≤ (1 / 2) * ‖z₁ - z₂‖ * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
      _ = (1 / 2) * ‖z₁ - z₂‖ := mul_one _

/-- Concrete `m = 1` realization of `(HO)` (`HypO`). -/
theorem hypO_scalarModel :
    HypO unitHalfImpulseGrid (1 / 2) (1 / 4) 4 1 (1 / 2) scalarIdentityTrace := by
  rw [hypO_iff, unitHalfImpulseGrid_T, Real.one_rpow]
  have hnorm : ‖scalarIdentityTrace‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hsq : ‖scalarIdentityTrace‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg scalarIdentityTrace]
  have hgam : 1 < Real.Gamma (1 / 2) := one_lt_gamma_half
  refine ⟨by linarith, ?_⟩
  rw [div_lt_one (by nlinarith)]
  nlinarith

/-- Concrete `m = 1` realization of `(HJ^*)` (`HypJStar`). -/
theorem hypJStar_scalarPerturbedPotential :
    HypJStar unitHalfImpulseGrid scalarIdentityTrace scalarQuadraticPotential
      scalarPerturbedPotential := by
  rw [hypJStar_iff]
  refine ⟨fun δ ↦ max δ 0, fun δ hδ ↦ le_max_right δ 0, ?_, ?_⟩
  · intro δ hδ t _ y θ hθ θδ hθδ
    dsimp only [scalarIdentityTrace] at hθ hθδ ⊢
    rw [ContinuousLinearMap.id_apply] at hθ hθδ
    change θ ∈ clarkeSubdiff (fun w ↦ ((1 + t) / 2) * ‖w‖ ^ 2) y at hθ
    rw [clarkeSubdiff_quadNormSq (1 + t) y, Set.mem_singleton_iff] at hθ
    rw [clarkeSubdiff_eq_singleton_of_hasStrictFDerivAt
      (hasStrictFDerivAt_scalarPerturbedPotential δ t y), Set.mem_singleton_iff] at hθδ
    subst hθ; subst hθδ
    let ε : ℝ := (1 / 4) * min (max δ 0) 1
    have hε_nn : 0 ≤ ε := by positivity
    have hε_le_δ : ε ≤ max δ 0 := by
      dsimp only [ε]
      nlinarith [min_le_left (max δ 0) 1, le_max_right δ 0]
    have h2y_le : |-(2 * y) / (1 + y ^ 2) ^ 2| ≤ 1 := by
      rw [abs_div, abs_neg, abs_mul, Nat.abs_ofNat,
        abs_of_pos (show 0 < (1 + y ^ 2) ^ 2 by positivity), div_le_one (by positivity)]
      nlinarith [sq_nonneg (|y| - 1), sq_abs y, sq_nonneg (y ^ 2)]
    have hdiff : ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.id ℝ ℝ)
          ((1 + t) • innerSL ℝ y) -
        ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.id ℝ ℝ)
          ((1 + t) • innerSL ℝ y +
            (ε * (-(2 * y) / (1 + y ^ 2) ^ 2)) • ContinuousLinearMap.id ℝ ℝ) =
        (-(ε * (-(2 * y) / (1 + y ^ 2) ^ 2))) • ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.ext fun v ↦ by simp [ContinuousLinearMap.precomp, smul_eq_mul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hε_nn]
    calc ε * |-(2 * y) / (1 + y ^ 2) ^ 2| * ‖ContinuousLinearMap.id ℝ ℝ‖
        ≤ max δ 0 * 1 * 1 := by
          refine mul_le_mul ?_ ContinuousLinearMap.norm_id_le (by positivity) (by positivity)
          exact mul_le_mul hε_le_δ h2y_le (abs_nonneg _) (le_max_right δ 0)
      _ = max δ 0 := by ring
  · have hcont : Continuous (fun δ : ℝ ↦ max δ 0) := continuous_id.max continuous_const
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Concrete `m = 1` realization of `(HO^*)` (`HypOStar`). -/
theorem hypOStar_scalarModel :
    HypOStar unitHalfImpulseGrid (1 / 2) (1 / 4) 4 (1 / 2) (fun _ ↦ 1) scalarIdentityTrace := by
  rw [hypOStar_iff]
  refine ⟨2, by norm_num, by norm_num, fun _ _ ↦ ?_⟩
  rw [unitHalfImpulseGrid_T, Real.one_rpow]
  have hnorm : ‖scalarIdentityTrace‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hsq : ‖scalarIdentityTrace‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg scalarIdentityTrace]
  have hgam : 1 < Real.Gamma (1 / 2) := one_lt_gamma_half
  refine ⟨by linarith, ?_⟩
  rw [div_lt_one (by nlinarith)]
  nlinarith

private lemma surjective_inclusionInDoubleDual_real :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) := fun Φ ↦
  ⟨Φ (ContinuousLinearMap.id ℝ ℝ), ContinuousLinearMap.ext fun φ ↦ by
    have hφ : φ = (φ 1) • ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.ext fun x ↦ by simpa [smul_eq_mul, mul_comm] using φ.map_smul x 1
    calc NormedSpace.inclusionInDoubleDual ℝ ℝ (Φ (ContinuousLinearMap.id ℝ ℝ)) φ
        = φ (Φ (ContinuousLinearMap.id ℝ ℝ)) := rfl
      _ = (Φ (ContinuousLinearMap.id ℝ ℝ)) * φ 1 := by
          simpa [smul_eq_mul] using φ.map_smul (Φ (ContinuousLinearMap.id ℝ ℝ)) 1
      _ = Φ ((φ 1) • ContinuousLinearMap.id ℝ ℝ) := by
          rw [Φ.map_smul, smul_eq_mul, mul_comm]
      _ = Φ φ := by rw [← hφ]⟩

/-- End-to-end solvability of the concrete `m = 1` state-dependent impulsive system on `[0, 1]`
via Theorem 3.1 (`existsUnique_fidhvi_diff`). -/
theorem existsUnique_scalarModel_diff (z₀ : ℝ) :
    ∃! sol : ImpulsiveCont unitHalfImpulseGrid ℝ × ImpulsiveCont unitHalfImpulseGrid ℝ,
      IsFIDHVIDiffSolution (1 / 2) z₀ scalarImpulseMap scalarFeedbackDrift scalarEllipticOp
        scalarIdentityTrace scalarQuadraticPotential scalarLoadMap sol.1 sol.2 :=
  existsUnique_fidhvi_diff surjective_inclusionInDoubleDual_real
    surjective_inclusionInDoubleDual_real hypA_scalarEllipticOp hypf_scalarFeedbackDrift
    hypN_scalarIdentityTrace hypJ_scalarQuadraticPotential hypg_scalarLoadMap hypO_scalarModel
    scalarImpulseMap z₀

/-- End-to-end perturbation stability of the concrete `m = 1` impulsive system on `[0, 1]` via
Theorem 4.1 (`converges_perturbed_fidhvi`). -/
theorem converges_scalarModel_perturbed (z₀ : ℝ)
    {z y : ImpulsiveCont unitHalfImpulseGrid ℝ}
    {z_δ y_δ : ℝ → ImpulsiveCont unitHalfImpulseGrid ℝ}
    (hsol : IsFIDHVIMildSolution (1 / 2) z₀ scalarImpulseMap scalarFeedbackDrift scalarEllipticOp
      scalarIdentityTrace scalarQuadraticPotential scalarLoadMap z y)
    (hsol_δ : ∀ δ > 0, IsFIDHVIMildSolution (1 / 2) z₀ scalarImpulseMap
      scalarFeedbackDrift scalarEllipticOp scalarIdentityTrace (scalarPerturbedPotential δ)
      scalarLoadMap (z_δ δ) (y_δ δ)) :
    (Tendsto (fun δ ↦ ‖z_δ δ - z‖) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ ↦ ‖y_δ δ - y‖) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ t ∈ Icc 0 unitHalfImpulseGrid.T,
      Tendsto (fun δ ↦ z_δ δ t) (𝓝[>] 0) (𝓝 (z t)) ∧
      Tendsto (fun δ ↦ y_δ δ t) (𝓝[>] 0) (𝓝 (y t)) :=
  converges_perturbed_fidhvi hypA_scalarEllipticOp hypf_scalarFeedbackDrift hypI_scalarImpulseMap
    hypJ_scalarQuadraticPotential hypg_scalarLoadMap hypO_scalarModel
    hypJStar_scalarPerturbedPotential hsol hsol_δ

/-- Unconditional ground witness for Theorem 4.1 on the concrete `m = 1` scalar model:
extracts the unique unperturbed and perturbed mild solutions and proves uniform and pointwise
convergence as `δ → 0⁺`. -/
theorem witness_theorem41_scalarModel (z₀ : ℝ) :
    ∃ z y : ImpulsiveCont unitHalfImpulseGrid ℝ,
    ∃ z_δ y_δ : ℝ → ImpulsiveCont unitHalfImpulseGrid ℝ,
      IsFIDHVIMildSolution (1 / 2) z₀ scalarImpulseMap scalarFeedbackDrift scalarEllipticOp
        scalarIdentityTrace scalarQuadraticPotential scalarLoadMap z y ∧
      (∀ δ > 0, IsFIDHVIMildSolution (1 / 2) z₀ scalarImpulseMap
        scalarFeedbackDrift scalarEllipticOp scalarIdentityTrace (scalarPerturbedPotential δ)
        scalarLoadMap (z_δ δ) (y_δ δ)) ∧
      (Tendsto (fun δ ↦ ‖z_δ δ - z‖) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun δ ↦ ‖y_δ δ - y‖) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ t ∈ Icc 0 unitHalfImpulseGrid.T,
        Tendsto (fun δ ↦ z_δ δ t) (𝓝[>] 0) (𝓝 (z t)) ∧
        Tendsto (fun δ ↦ y_δ δ t) (𝓝[>] 0) (𝓝 (y t)) := by
  have hex0 := existsUnique_fidhvi surjective_inclusionInDoubleDual_real
    surjective_inclusionInDoubleDual_real hypA_scalarEllipticOp hypf_scalarFeedbackDrift
    hypN_scalarIdentityTrace hypJ_scalarQuadraticPotential hypg_scalarLoadMap hypO_scalarModel
    scalarImpulseMap z₀
  have hexδ : ∀ δ > 0, ∃! sol : ImpulsiveCont unitHalfImpulseGrid ℝ ×
      ImpulsiveCont unitHalfImpulseGrid ℝ,
      IsFIDHVIMildSolution (1 / 2) z₀ scalarImpulseMap scalarFeedbackDrift scalarEllipticOp
        scalarIdentityTrace (scalarPerturbedPotential δ) scalarLoadMap sol.1 sol.2 :=
    fun δ hδ ↦ existsUnique_perturbed_fidhvi surjective_inclusionInDoubleDual_real
      surjective_inclusionInDoubleDual_real hypA_scalarEllipticOp hypf_scalarFeedbackDrift
      hypN_scalarIdentityTrace (fun δ _ ↦ hypJ_scalarPerturbedPotential δ) hypg_scalarLoadMap
      hypOStar_scalarModel scalarImpulseMap z₀ hδ
  let sol0 := hex0.choose
  have hsol0 : IsFIDHVIMildSolution (1 / 2) z₀ scalarImpulseMap scalarFeedbackDrift scalarEllipticOp
      scalarIdentityTrace scalarQuadraticPotential scalarLoadMap sol0.1 sol0.2 :=
    hex0.choose_spec.1
  let solδ : ℝ → ImpulsiveCont unitHalfImpulseGrid ℝ × ImpulsiveCont unitHalfImpulseGrid ℝ :=
    fun δ ↦ if hδ : 0 < δ then (hexδ δ hδ).choose else 0
  have hsolδ : ∀ δ > 0, IsFIDHVIMildSolution (1 / 2) z₀ scalarImpulseMap
      scalarFeedbackDrift scalarEllipticOp scalarIdentityTrace (scalarPerturbedPotential δ)
      scalarLoadMap (solδ δ).1 (solδ δ).2 := fun δ hδ ↦ by
    dsimp only [solδ]
    rw [dite_eq_left hδ]
    exact (hexδ δ hδ).choose_spec.1
  exact ⟨sol0.1, sol0.2, fun δ ↦ (solδ δ).1, fun δ ↦ (solδ δ).2, hsol0, hsolδ,
    converges_scalarModel_perturbed z₀ hsol0 hsolδ⟩

end ConcreteScalarModel

/-! ### 4. Concrete 2D Unit-Disk Frictional Contact Realization (`m = 1`) for Section 5 -/

section UnitDiskContactModel

/-- Open unit disk `Ω = B(0, 1) ⊆ ℝ²`. -/
def unitDiskOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The 2D unit disk is a bounded `C^{1,0}` domain. -/
theorem isBoundedCkHolderDomain_unitDisk :
    IsBoundedCkHolderDomain 1 0 (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) :=
  isBoundedCkHolderDomain_ball (by decide) le_rfl le_rfl zero_le_one zero_lt_one
    (0 : EuclideanSpace ℝ (Fin 2))

/-- The 2D unit disk is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_unitDisk :
    IsBoundedLipschitzDomain (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) :=
  isBoundedCkHolderDomain_unitDisk.isBoundedLipschitzDomain

/-- The 2D unit disk is connected. -/
theorem isConnected_unitDisk :
    IsConnected (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩,
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected⟩

/-- Clamped Dirichlet boundary arc `Σ₁ = {x ∈ ∂B(0, 1) | x₀ ≤ 0}`. -/
def unitDiskClampedS1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ frontier (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) | x 0 ≤ 0}

/-- Traction Neumann boundary arc `Σ₂ = {x ∈ ∂B(0, 1) | 0 < x₀ ∧ 0 ≤ x₁}`. -/
def unitDiskTractionS2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ frontier (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) | 0 < x 0 ∧ 0 ≤ x 1}

/-- Frictional contact boundary arc `Σ₃ = {x ∈ ∂B(0, 1) | 0 < x₀ ∧ x₁ < 0}`. -/
def unitDiskContactS3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ frontier (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) | 0 < x 0 ∧ x 1 < 0}

private lemma measurableSet_unitDiskClampedS1 : MeasurableSet unitDiskClampedS1 :=
  isClosed_frontier.measurableSet.inter
    (measurableSet_le (PiLp.continuous_apply 2 _ 0).measurable measurable_const)

private lemma measurableSet_unitDiskTractionS2 : MeasurableSet unitDiskTractionS2 :=
  isClosed_frontier.measurableSet.inter
    ((measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 1).measurable))

private lemma measurableSet_unitDiskContactS3 : MeasurableSet unitDiskContactS3 :=
  isClosed_frontier.measurableSet.inter
    ((measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_lt (PiLp.continuous_apply 2 _ 1).measurable measurable_const))

/-- Concrete realization of `IsContactBoundaryPartition` on the 2D unit disk. -/
theorem isContactBoundaryPartition_unitDisk :
    IsContactBoundaryPartition unitDiskOpens unitDiskClampedS1 unitDiskTractionS2
      unitDiskContactS3 := by
  rw [isContactBoundaryPartition_iff]
  refine ⟨measurableSet_unitDiskClampedS1, measurableSet_unitDiskTractionS2,
    measurableSet_unitDiskContactS3, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt_of_ge h1.2 h2.2.1
  · exact Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt_of_ge h1.2 h2.2.1
  · exact Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt_of_ge h1.2.2 h2.2.2
  · ext x
    simp only [Set.mem_union]
    refine ⟨fun h ↦ h.elim (fun h12 ↦ h12.elim And.left And.left) And.left, fun hx ↦ ?_⟩
    rcases le_or_gt (x 0) 0 with h0 | h0
    · exact Or.inl (Or.inl ⟨hx, h0⟩)
    · rcases le_or_gt 0 (x 1) with h1 | h1
      · exact Or.inl (Or.inr ⟨hx, h0, h1⟩)
      · exact Or.inr ⟨hx, h0, h1⟩
  · let Ωset : Set (EuclideanSpace ℝ (Fin 2)) := unitDiskOpens
    have hfr_pos : 0 < euclideanSurfaceMeasure Ωset (frontier Ωset) :=
      euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
        isBoundedLipschitzDomain_unitDisk ⟨0, Metric.mem_ball_self zero_lt_one⟩
    let negIso : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearIsometryEquiv.neg ℝ
    have hcov : frontier Ωset ⊆ unitDiskClampedS1 ∪ negIso '' unitDiskClampedS1 := by
      intro x hx
      rcases le_or_gt (x 0) 0 with h0 | h0
      · exact Or.inl ⟨hx, h0⟩
      · refine Or.inr ⟨-x, ⟨?_, ?_⟩, neg_neg x⟩
        · change x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) at hx
          change -x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
          rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
            mem_sphere_zero_iff_norm] at hx ⊢
          rw [norm_neg, hx]
        · simp only [PiLp.neg_apply]
          linarith
    have himg_eq : μHE[2 - 1] (negIso '' unitDiskClampedS1) = μHE[2 - 1] unitDiskClampedS1 :=
      negIso.isometry.euclideanHausdorffMeasure_image unitDiskClampedS1
    have hs1_inter : unitDiskClampedS1 ∩ frontier Ωset = unitDiskClampedS1 :=
      Set.inter_eq_self_of_subset_left fun _ hx ↦ hx.1
    rw [euclideanSurfaceMeasure_apply Ωset measurableSet_unitDiskClampedS1, hs1_inter]
    rw [euclideanSurfaceMeasure_apply Ωset isClosed_frontier.measurableSet, inter_self] at hfr_pos
    by_contra hnot
    have hz : μHE[2 - 1] unitDiskClampedS1 = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hnot)
    have hfr_zero : μHE[2 - 1] (frontier Ωset) ≤ 0 := by
      calc μHE[2 - 1] (frontier Ωset)
          ≤ μHE[2 - 1] (unitDiskClampedS1 ∪ negIso '' unitDiskClampedS1) := measure_mono hcov
        _ ≤ μHE[2 - 1] unitDiskClampedS1 + μHE[2 - 1] (negIso '' unitDiskClampedS1) :=
            measure_union_le _ _
        _ = 0 := by rw [himg_eq, hz, add_zero]
    exact hfr_pos.ne' (nonpos_iff_eq_zero.mp hfr_zero)

/-- Outward unit normal `ν(x) = x` on `∂B(0, 1) ⊆ ℝ²`. -/
def unitDiskOutwardNormal (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := x

/-- Strong measurability of `unitDiskOutwardNormal` on `Σ₃`. -/
theorem aestronglyMeasurable_unitDiskOutwardNormal :
    AEStronglyMeasurable unitDiskOutwardNormal
      ((euclideanSurfaceMeasure (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))).restrict
        unitDiskContactS3) :=
  measurable_id.aestronglyMeasurable

/-- Unit-length property `‖unitDiskOutwardNormal x‖ = 1` a.e. on `Σ₃`. -/
theorem norm_unitDiskOutwardNormal_ae :
    ∀ᵐ x ∂((euclideanSurfaceMeasure (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))).restrict
      unitDiskContactS3), ‖unitDiskOutwardNormal x‖ = 1 := by
  filter_upwards [ae_restrict_mem measurableSet_unitDiskContactS3] with x hx
  have hfr : x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := hx.1
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm] at hfr
  exact hfr

/-- Isotropic Hooke elasticity law `𝔸(x, ξ) = 2 • ξ` on `unitDiskOpens`. -/
def unitDiskHookeTensor (_ : EuclideanSpace ℝ (Fin 2)) (ξ : SymmMatrix 2) : SymmMatrix 2 :=
  (2 : ℝ) • ξ

/-- Concrete realization of `\bm{H}(\mathbb{A})` (`HypElasticity`) on `unitDiskOpens`. -/
theorem hypElasticity_unitDiskHookeTensor :
    HypElasticity unitDiskOpens 2 2 unitDiskHookeTensor := by
  rw [hypElasticity_iff]
  refine ⟨by norm_num, by norm_num, fun _ ↦ aestronglyMeasurable_const, ?_, ?_, ?_⟩
  · simp [unitDiskHookeTensor]
  · refine Filter.Eventually.of_forall fun _ ζ₁ ζ₂ ↦ ?_
    dsimp only [unitDiskHookeTensor]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg zero_le_two]
  · refine Filter.Eventually.of_forall fun _ ζ₁ ζ₂ ↦ ?_
    dsimp only [unitDiskHookeTensor]
    rw [← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- Clamped Korn coercivity constant on `unitDiskOpens` with clamped boundary
`unitDiskClampedS1`. -/
def unitDiskKornConst : ℝ :=
  kornConst_contactDisplacementSpace (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
    isConnected_unitDisk isContactBoundaryPartition_unitDisk

/-- Combined trace operator bound `c₀ ≥ 1` on `unitDiskOpens`. -/
def unitDiskTraceBound : ℝ :=
  max ‖contactTraceLpL (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
    unitDiskClampedS1 unitDiskContactS3‖
    (max ‖tractionTraceL (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
      unitDiskClampedS1 unitDiskTractionS2‖ 1)

private lemma unitDiskKornConst_pos : 0 < unitDiskKornConst :=
  kornConst_contactDisplacementSpace_pos (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
    isConnected_unitDisk isContactBoundaryPartition_unitDisk

private lemma one_le_unitDiskTraceBound : 1 ≤ unitDiskTraceBound :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Calibrated normal/tangential contact stiffness parameter `α_0 > 0` on `unitDiskContactS3`. -/
def unitDiskCouplingStiffness : ℝ :=
  unitDiskKornConst / (4 * unitDiskTraceBound ^ 2)

/-- Calibrated traction feedback Lipschitz gain `M₁ > 0` on `unitDiskTractionS2`. -/
def unitDiskFeedbackGain : ℝ :=
  unitDiskKornConst / (8 * unitDiskTraceBound)

private lemma unitDiskCouplingStiffness_pos : 0 < unitDiskCouplingStiffness := by
  dsimp only [unitDiskCouplingStiffness]
  have h1 := unitDiskKornConst_pos
  have h2 : 0 < unitDiskTraceBound := lt_of_lt_of_le zero_lt_one one_le_unitDiskTraceBound
  positivity

private lemma unitDiskFeedbackGain_pos : 0 < unitDiskFeedbackGain := by
  dsimp only [unitDiskFeedbackGain]
  have h1 := unitDiskKornConst_pos
  have h2 : 0 < unitDiskTraceBound := lt_of_lt_of_le zero_lt_one one_le_unitDiskTraceBound
  positivity

/-- Quadratic normal compliance potential `j_ν(x, r) = (α_0 / 2) r²`. -/
def unitDiskNormalPotential (_ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  (unitDiskCouplingStiffness / 2) * ‖r‖ ^ 2

/-- Quadratic tangential friction potential `j_τ(x, z) = (α_0 / 2) ‖z‖²`. -/
def unitDiskTangentialPotential (_ : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (unitDiskCouplingStiffness / 2) * ‖z‖ ^ 2

/-- Perturbed normal compliance potential `j_{νδ}(x, r)`. -/
def unitDiskPerturbedNormalPotential (δ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  (unitDiskCouplingStiffness * (1 + (1 / 2) * min (max δ 0) 1) / 2) * ‖r‖ ^ 2

/-- Perturbed tangential friction potential `j_{τδ}(x, z)`. -/
def unitDiskPerturbedTangentialPotential (δ : ℝ) (_ : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (unitDiskCouplingStiffness * (1 + (1 / 2) * min (max δ 0) 1) / 2) * ‖z‖ ^ 2

private lemma hypContactJNu_quad (α : ℝ) (hα : 0 < α) :
    HypContactJNu unitDiskOpens unitDiskContactS3 α α (fun _ r ↦ (α / 2) * ‖r‖ ^ 2) := by
  rw [hypContactJNu_iff]
  refine ⟨hα.le, hα, fun _ ↦ aestronglyMeasurable_const,
    Filter.Eventually.of_forall fun _ ↦ locallyLipschitzOn_quadNormSq α, ?_, by simp, ?_⟩
  · refine Filter.Eventually.of_forall fun _ r ξ hξ ↦ ?_
    rw [clarkeSubdiff_quadNormSq α r, Set.mem_singleton_iff] at hξ
    subst hξ
    calc ‖α • innerSL ℝ r‖ ≤ |α| * ‖r‖ := norm_smul_innerSL_le α r
      _ = α * |r| := by rw [abs_of_pos hα, Real.norm_eq_abs]
      _ ≤ α * (1 + |r|) := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg r]) hα.le
  · refine Filter.Eventually.of_forall fun _ r₁ r₂ ↦ ?_
    rw [clarkeDirDeriv_quadNormSq α r₁ (r₂ - r₁), clarkeDirDeriv_quadNormSq α r₂ (r₁ - r₂)]
    simp only [RCLike.inner_apply, conj_trivial]
    have hle : α * ((r₂ - r₁) * r₁) + α * ((r₁ - r₂) * r₂) = -α * (r₁ - r₂) ^ 2 := by ring
    rw [hle, sq_abs]
    nlinarith [sq_nonneg (r₁ - r₂)]

private lemma hypContactJTau_quad (α : ℝ) (hα : 0 < α) :
    HypContactJTau unitDiskOpens unitDiskContactS3 α α (fun _ z ↦ (α / 2) * ‖z‖ ^ 2) := by
  rw [hypContactJTau_iff]
  refine ⟨hα.le, hα, fun _ ↦ aestronglyMeasurable_const,
    Filter.Eventually.of_forall fun _ ↦ locallyLipschitzOn_quadNormSq α, ?_, by simp, ?_⟩
  · refine Filter.Eventually.of_forall fun _ z ξ hξ ↦ ?_
    rw [clarkeSubdiff_quadNormSq α z, Set.mem_singleton_iff] at hξ
    subst hξ
    calc ‖α • innerSL ℝ z‖ ≤ |α| * ‖z‖ := norm_smul_innerSL_le α z
      _ = α * ‖z‖ := by rw [abs_of_pos hα]
      _ ≤ α * (1 + ‖z‖) := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg z]) hα.le
  · refine Filter.Eventually.of_forall fun _ z₁ z₂ ↦ ?_
    rw [clarkeDirDeriv_quadNormSq α z₁ (z₂ - z₁), clarkeDirDeriv_quadNormSq α z₂ (z₁ - z₂)]
    have hsum : ⟪z₁, z₂ - z₁⟫_ℝ + ⟪z₂, z₁ - z₂⟫_ℝ = -‖z₁ - z₂‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right, inner_sub_right, inner_sub_left,
        inner_sub_right, inner_sub_right, real_inner_comm z₂ z₁]
      ring
    have halg : α * ⟪z₁, z₂ - z₁⟫_ℝ + α * ⟪z₂, z₁ - z₂⟫_ℝ =
        α * (⟪z₁, z₂ - z₁⟫_ℝ + ⟪z₂, z₁ - z₂⟫_ℝ) := by ring
    rw [halg, hsum]
    nlinarith [sq_nonneg ‖z₁ - z₂‖]

/-- Concrete realization of `\bm{H}(j_{\nu})` (`HypContactJNu`) on `unitDiskOpens`. -/
theorem hypContactJNu_unitDiskNormalPotential :
    HypContactJNu unitDiskOpens unitDiskContactS3 unitDiskCouplingStiffness
      unitDiskCouplingStiffness unitDiskNormalPotential :=
  hypContactJNu_quad unitDiskCouplingStiffness unitDiskCouplingStiffness_pos

/-- Concrete realization of `\bm{H}(j_{\tau})` (`HypContactJTau`) on `unitDiskOpens`. -/
theorem hypContactJTau_unitDiskTangentialPotential :
    HypContactJTau unitDiskOpens unitDiskContactS3 unitDiskCouplingStiffness
      unitDiskCouplingStiffness unitDiskTangentialPotential :=
  hypContactJTau_quad unitDiskCouplingStiffness unitDiskCouplingStiffness_pos

/-- Concrete realization of `\bm{H}(j_{\nu\delta})` for the perturbed 2D unit-disk normal
potential. -/
theorem hypContactJNu_unitDiskPerturbedNormalPotential (δ : ℝ) :
    HypContactJNu unitDiskOpens unitDiskContactS3
      (unitDiskCouplingStiffness * (1 + (1 / 2) * min (max δ 0) 1))
      (unitDiskCouplingStiffness * (1 + (1 / 2) * min (max δ 0) 1))
      (unitDiskPerturbedNormalPotential δ) :=
  hypContactJNu_quad _ (mul_pos unitDiskCouplingStiffness_pos
    (by linarith [le_min (le_max_right δ 0) zero_le_one]))

/-- Concrete realization of `\bm{H}(j_{\tau\delta})` for the perturbed 2D unit-disk tangential
potential. -/
theorem hypContactJTau_unitDiskPerturbedTangentialPotential (δ : ℝ) :
    HypContactJTau unitDiskOpens unitDiskContactS3
      (unitDiskCouplingStiffness * (1 + (1 / 2) * min (max δ 0) 1))
      (unitDiskCouplingStiffness * (1 + (1 / 2) * min (max δ 0) 1))
      (unitDiskPerturbedTangentialPotential δ) :=
  hypContactJTau_quad _ (mul_pos unitDiskCouplingStiffness_pos
    (by linarith [le_min (le_max_right δ 0) zero_le_one]))

/-- Concrete realization of `\bm{H}(j^*)` (`HypContactJStar`) on `unitDiskOpens`. -/
theorem hypContactJStar_unitDiskPotentials :
    HypContactJStar unitDiskOpens unitDiskContactS3 unitDiskNormalPotential
      unitDiskTangentialPotential unitDiskPerturbedNormalPotential
      unitDiskPerturbedTangentialPotential := by
  rw [hypContactJStar_iff]
  have hα := unitDiskCouplingStiffness_pos
  refine ⟨fun δ ↦ unitDiskCouplingStiffness * max δ 0, fun δ _ ↦ by positivity,
    fun δ hδ ↦ Filter.Eventually.of_forall fun _ r ξ hξ ξδ hξδ ↦ ?_,
    fun δ hδ ↦ Filter.Eventually.of_forall fun _ b ξ hξ ξδ hξδ ↦ ?_, ?_⟩
  · change ξ ∈ clarkeSubdiff (fun w ↦ (unitDiskCouplingStiffness / 2) * ‖w‖ ^ 2) r at hξ
    change ξδ ∈ clarkeSubdiff
      (fun w ↦ (unitDiskCouplingStiffness * (1 + (1 / 2) * min (max δ 0) 1) / 2) * ‖w‖ ^ 2) r
      at hξδ
    rw [clarkeSubdiff_quadNormSq _ r, Set.mem_singleton_iff] at hξ
    rw [clarkeSubdiff_quadNormSq _ r, Set.mem_singleton_iff] at hξδ
    subst hξ; subst hξδ
    rw [← sub_smul]
    refine (norm_smul_innerSL_le _ r).trans ?_
    rw [Real.norm_eq_abs, show unitDiskCouplingStiffness -
        unitDiskCouplingStiffness * (1 + (1 / 2) * min (max δ 0) 1) =
      -(unitDiskCouplingStiffness * ((1 / 2) * min (max δ 0) 1)) by ring, abs_neg, abs_mul,
      abs_of_pos hα]
    have hle : |(1 / 2 : ℝ) * min (max δ 0) 1| ≤ max δ 0 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [min_le_left (max δ 0) 1, le_max_right δ 0]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle hα.le) (abs_nonneg r)
  · change ξ ∈ clarkeSubdiff (fun w ↦ (unitDiskCouplingStiffness / 2) * ‖w‖ ^ 2) b at hξ
    change ξδ ∈ clarkeSubdiff
      (fun w ↦ (unitDiskCouplingStiffness * (1 + (1 / 2) * min (max δ 0) 1) / 2) * ‖w‖ ^ 2) b
      at hξδ
    rw [clarkeSubdiff_quadNormSq _ b, Set.mem_singleton_iff] at hξ
    rw [clarkeSubdiff_quadNormSq _ b, Set.mem_singleton_iff] at hξδ
    subst hξ; subst hξδ
    rw [← sub_smul]
    refine (norm_smul_innerSL_le _ b).trans ?_
    rw [show unitDiskCouplingStiffness -
        unitDiskCouplingStiffness * (1 + (1 / 2) * min (max δ 0) 1) =
      -(unitDiskCouplingStiffness * ((1 / 2) * min (max δ 0) 1)) by ring, abs_neg, abs_mul,
      abs_of_pos hα]
    have hle : |(1 / 2 : ℝ) * min (max δ 0) 1| ≤ max δ 0 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [min_le_left (max δ 0) 1, le_max_right δ 0]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle hα.le) (norm_nonneg b)
  · have hcont : Continuous (fun δ : ℝ ↦ unitDiskCouplingStiffness * max δ 0) :=
      continuous_const.mul (continuous_id.max continuous_const)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Spatially constant nonzero volume field `(1, 1) ∈ L²(B(0, 1); ℝ²)`. -/
def unitDiskConstVolumeField : VolumeL2Vec unitDiskOpens :=
  have : IsFiniteMeasure
      (volume.restrict (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBoundedCkHolderDomain_unitDisk.volume_lt_top⟩
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)))

/-- Piecewise-continuous body-force density `f₀ ∈ ℐ𝒞([0, 1]; L²(B(0, 1); ℝ²))` with an explicit
nonzero step jump at `τ₁ = 1 / 2`. -/
def unitDiskStepBodyForce : ImpulsiveCont unitHalfImpulseGrid (VolumeL2Vec unitDiskOpens) :=
  ImpulsiveCont.addImpulses (f := fun t ↦ (1 + t) • unitDiskConstVolumeField)
    (((continuous_const.add continuous_id).smul continuous_const).continuousOn)
    (fun _ ↦ unitDiskConstVolumeField)

/-- The body-force density `unitDiskStepBodyForce` has a genuinely nonzero jump at `τ₁ = 1 / 2`. -/
theorem unitDiskStepBodyForce_jump_ne : unitDiskStepBodyForce.jump 0 ≠ 0 := by
  rw [unitDiskStepBodyForce, ImpulsiveCont.jump_addImpulses]
  intro hzero
  have : IsFiniteMeasure
      (volume.restrict (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBoundedCkHolderDomain_unitDisk.volume_lt_top⟩
  have h0 : (unitDiskConstVolumeField 0 :
      Lp ℝ 2 (volume.restrict (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))))) = 0 := by
    simpa using congrArg (fun v : VolumeL2Vec unitDiskOpens ↦ v 0) hzero
  have hae : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) =ᵐ[
      volume.restrict (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
    have h1 := MemLp.coeFn_toLp (p := 2)
      (μ := volume.restrict (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))))
      (memLp_const (1 : ℝ))
    have h2 : ((unitDiskConstVolumeField 0 : Lp ℝ 2 _) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (unitDiskOpens : Set _)] 0 := by
      rw [h0]
      exact Lp.coeFn_zero ℝ 2 _
    exact h1.symm.trans h2
  have hvol0 : volume (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
    have hrestr : (volume.restrict (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))))
        {x | ¬((1 : ℝ) = 0)} = 0 := ae_iff.mp hae
    have huniv : {x : EuclideanSpace ℝ (Fin 2) | ¬((1 : ℝ) = 0)} = Set.univ := by
      ext x; simp
    rw [huniv, Measure.restrict_apply_univ] at hrestr
    exact hrestr
  exact isBoundedCkHolderDomain_unitDisk.volume_pos.ne' hvol0

/-- Concrete `m = 1` realization of `\bm{H}(\bm{f})` (`HypContactBodyForce`) for a discontinuous
piecewise-continuous body force on `unitDiskOpens`. -/
theorem hypContactBodyForce_unitDiskStepBodyForce :
    HypContactBodyForce unitHalfImpulseGrid unitDiskStepBodyForce :=
  hypContactBodyForce_of_impulsiveCont unitHalfImpulseGrid unitDiskStepBodyForce

/-- Traction impulse contraction `Θ₀(f₂) = (1/2) • f₂` on `L²(Σ₂; ℝ²)`. -/
def unitDiskTractionImpulse (_ : Fin 1)
    (f₂ : BoundaryL2Vec unitDiskOpens unitDiskTractionS2) :
    BoundaryL2Vec unitDiskOpens unitDiskTractionS2 :=
  (1 / 2 : ℝ) • f₂

/-- Concrete `m = 1` realization of `\bm{H}(I)` (`HypContactI`) on `unitDiskOpens`. -/
theorem hypContactI_unitDiskTractionImpulse :
    HypContactI unitDiskOpens unitDiskTractionS2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
      unitDiskTractionImpulse := by
  rw [hypContactI_iff, hypI_iff]
  intro _
  refine ⟨by norm_num, ?_, fun z₁ z₂ ↦ ?_⟩
  · intro s hs
    obtain ⟨R, hR⟩ := hs.subset_closedBall 0
    refine isBounded_iff_forall_norm_le.mpr ⟨(1 / 2) * max R 0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_le : ‖z‖ ≤ max R 0 :=
      (by simpa [mem_closedBall, dist_zero_right] using hR hz : ‖z‖ ≤ R).trans (le_max_left R 0)
    dsimp only [unitDiskTractionImpulse]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  · dsimp only [unitDiskTractionImpulse]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- State-dependent boundary traction feedback operator `F_op(t, f₂, u)` on `unitDiskOpens`. -/
def unitDiskTractionFeedback (t : ℝ)
    (f₂ : BoundaryL2Vec unitDiskOpens unitDiskTractionS2)
    (u : ContactDisplacementSpace (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
      unitDiskClampedS1) :
    BoundaryL2Vec unitDiskOpens unitDiskTractionS2 :=
  let γ₂ := tractionTraceL (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
    unitDiskClampedS1 unitDiskTractionS2
  (unitDiskFeedbackGain / (4 * max ‖γ₂‖ 1)) • ((1 + t) • (radialCap f₂ + radialCap (γ₂ u)))

/-- Concrete `m = 1` realization of `\bm{H}(F)` (`HypContactF`) on `unitDiskOpens`. -/
theorem hypContactF_unitDiskTractionFeedback :
    HypContactF unitHalfImpulseGrid (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
      unitDiskClampedS1 unitDiskTractionS2 (1 / 2) (1 / 4) unitDiskFeedbackGain
      (fun _ ↦ unitDiskFeedbackGain) unitDiskTractionFeedback := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 unitHalfImpulseGrid.T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let γ₂ := tractionTraceL (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
    unitDiskClampedS1 unitDiskTractionS2
  have hη := unitDiskFeedbackGain_pos
  have hM_pos : 0 < max ‖γ₂‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [hypContactF_iff, hypf_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, hη, ?_, ?_, memLp_const unitDiskFeedbackGain,
    fun _ _ ↦ hη.le, ?_⟩
  · intro z y
    dsimp only [unitDiskTractionFeedback]
    exact (Continuous.smul
      (f := fun _ : ℝ ↦ unitDiskFeedbackGain / (4 * max ‖γ₂‖ 1)) continuous_const
      (Continuous.smul (f := fun t : ℝ ↦ 1 + t) (continuous_const.add continuous_id)
        continuous_const)).continuousOn
  · intro t ht z₁ z₂ y₁ y₂
    rw [unitHalfImpulseGrid_T] at ht
    have ht_le : |1 + t| ≤ 2 := by
      rw [abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    dsimp only [unitDiskTractionFeedback]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), ← smul_sub, norm_smul,
      Real.norm_eq_abs]
    have hrad :
        ‖radialCap z₁ + radialCap (γ₂ y₁) - (radialCap z₂ + radialCap (γ₂ y₂))‖ ≤
          2 * max ‖γ₂‖ 1 * (‖z₁ - z₂‖ + ‖y₁ - y₂‖) := by
      rw [show radialCap z₁ + radialCap (γ₂ y₁) - (radialCap z₂ + radialCap (γ₂ y₂)) =
          (radialCap z₁ - radialCap z₂) + (radialCap (γ₂ y₁) - radialCap (γ₂ y₂)) by abel]
      have hγ_diff : ‖γ₂ y₁ - γ₂ y₂‖ ≤ max ‖γ₂‖ 1 * ‖y₁ - y₂‖ := by
        rw [← map_sub]
        exact (γ₂.le_opNorm (y₁ - y₂)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      have hz_diff : ‖z₁ - z₂‖ ≤ max ‖γ₂‖ 1 * ‖z₁ - z₂‖ :=
        (one_mul ‖z₁ - z₂‖).symm.trans_le
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      refine (norm_add_le _ _).trans ?_
      have h1 := norm_radialCap_sub_le z₁ z₂
      have h2 := (norm_radialCap_sub_le (γ₂ y₁) (γ₂ y₂)).trans
        (mul_le_mul_of_nonneg_left hγ_diff zero_le_two)
      nlinarith
    calc unitDiskFeedbackGain / (4 * max ‖γ₂‖ 1) *
            (|1 + t| * ‖radialCap z₁ + radialCap (γ₂ y₁) - (radialCap z₂ + radialCap (γ₂ y₂))‖)
        ≤ unitDiskFeedbackGain / (4 * max ‖γ₂‖ 1) *
            (2 * (2 * max ‖γ₂‖ 1 * (‖z₁ - z₂‖ + ‖y₁ - y₂‖))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul ht_le hrad (norm_nonneg _) zero_le_two
      _ = unitDiskFeedbackGain * (‖z₁ - z₂‖ + ‖y₁ - y₂‖) := by
          field_simp
          ring
  · intro t ht z y
    rw [unitHalfImpulseGrid_T] at ht
    dsimp only [unitDiskTractionFeedback]
    have ht1_nn : 0 ≤ 1 + t := by linarith [ht.1]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_of_nonneg ht1_nn]
    have hsum : ‖radialCap z + radialCap (γ₂ y)‖ ≤ 2 :=
      (norm_add_le _ _).trans
        ((add_le_add (norm_radialCap_le_one z) (norm_radialCap_le_one (γ₂ y))).trans_eq
          (by norm_num))
    have hmax1 : 1 ≤ max ‖γ₂‖ 1 := le_max_right _ _
    calc unitDiskFeedbackGain / (4 * max ‖γ₂‖ 1) * ((1 + t) * ‖radialCap z + radialCap (γ₂ y)‖)
        ≤ unitDiskFeedbackGain / (4 * 1) * (2 * 2) := by
          refine mul_le_mul ?_ ?_ (mul_nonneg ht1_nn (norm_nonneg _)) (by positivity)
          · exact div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith)
          · exact mul_le_mul (by linarith [ht.2]) hsum (norm_nonneg _) zero_le_two
      _ = unitDiskFeedbackGain := by ring

/-- Concrete `m = 1` realization of `\bm{H}(0)` (`HypContactSmallness`) on `unitDiskOpens`. -/
theorem hypContactSmallness_unitDiskModel :
    HypContactSmallness unitHalfImpulseGrid (1 / 2) unitDiskFeedbackGain
      (2 * unitDiskKornConst) unitDiskCouplingStiffness unitDiskCouplingStiffness
      unitDiskTraceBound := by
  rw [hypContactSmallness_iff, unitHalfImpulseGrid_T, Real.one_rpow]
  have hK := unitDiskKornConst_pos
  have hc0 : 0 < unitDiskTraceBound := lt_of_lt_of_le zero_lt_one one_le_unitDiskTraceBound
  have hgam : 1 < Real.Gamma (1 / 2) := one_lt_gamma_half
  have hprod1 : (unitDiskCouplingStiffness + unitDiskCouplingStiffness) *
      unitDiskTraceBound ^ 2 = unitDiskKornConst / 2 := by
    dsimp only [unitDiskCouplingStiffness]
    field_simp
    ring
  have hprod2 : 1 * unitDiskFeedbackGain * unitDiskTraceBound = unitDiskKornConst / 8 := by
    dsimp only [unitDiskFeedbackGain]
    field_simp
  rw [hprod1, hprod2]
  refine ⟨by linarith, ?_⟩
  rw [div_lt_one (by nlinarith)]
  nlinarith

/-- Concrete `m = 1` realization of `\bm{H}(0^*)` (`HypContactSmallnessStar`) on `unitDiskOpens`. -/
theorem hypContactSmallnessStar_unitDiskModel :
    HypContactSmallnessStar unitHalfImpulseGrid (1 / 2) unitDiskFeedbackGain
      (2 * unitDiskKornConst)
      (fun δ ↦ unitDiskCouplingStiffness * (1 + (1 / 2) * min (max δ 0) 1))
      (fun δ ↦ unitDiskCouplingStiffness * (1 + (1 / 2) * min (max δ 0) 1))
      unitDiskTraceBound := by
  rw [hypContactSmallnessStar_iff]
  have hK := unitDiskKornConst_pos
  have hc0 : 0 < unitDiskTraceBound := lt_of_lt_of_le zero_lt_one one_le_unitDiskTraceBound
  have hgam : 1 < Real.Gamma (1 / 2) := one_lt_gamma_half
  refine ⟨unitDiskKornConst, hK, by linarith, fun δ _ ↦ ?_⟩
  rw [unitHalfImpulseGrid_T, Real.one_rpow]
  have hmin_le : min (max δ 0) 1 ≤ 1 := min_le_right _ _
  have hmin_nn : 0 ≤ min (max δ 0) 1 := by positivity
  have hprod_le : (unitDiskCouplingStiffness * (1 + (1 / 2) * min (max δ 0) 1) +
      unitDiskCouplingStiffness * (1 + (1 / 2) * min (max δ 0) 1)) * unitDiskTraceBound ^ 2 ≤
      (3 / 4) * unitDiskKornConst := by
    have heq : (unitDiskCouplingStiffness * (1 + (1 / 2) * min (max δ 0) 1) +
        unitDiskCouplingStiffness * (1 + (1 / 2) * min (max δ 0) 1)) * unitDiskTraceBound ^ 2 =
        (unitDiskKornConst / 2) * (1 + (1 / 2) * min (max δ 0) 1) := by
      dsimp only [unitDiskCouplingStiffness]
      field_simp
      ring
    rw [heq]
    nlinarith
  have hprod2 : 1 * unitDiskFeedbackGain * unitDiskTraceBound = unitDiskKornConst / 8 := by
    dsimp only [unitDiskFeedbackGain]
    field_simp
  rw [hprod2]
  refine ⟨by linarith, ?_⟩
  rw [div_lt_one (by nlinarith)]
  nlinarith

/-- End-to-end existence and uniqueness of the variational contact solution on the 2D unit disk
with `m = 1` traction impulses and discontinuous step-jump body force (`Theorem 5.1`). -/
theorem existsUnique_unitDisk_contact_variational
    (f₂₀ : BoundaryL2Vec unitDiskOpens unitDiskTractionS2) :
    ∃! sol : ImpulsiveCont unitHalfImpulseGrid (BoundaryL2Vec unitDiskOpens unitDiskTractionS2) ×
        ImpulsiveCont unitHalfImpulseGrid
          (ContactDisplacementSpace (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
            unitDiskClampedS1),
      IsVariationalContactSolution (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
        unitDiskClampedS1 unitDiskTractionS2 unitDiskContactS3 unitDiskOutwardNormal (1 / 2) f₂₀
        unitDiskTractionImpulse unitDiskTractionFeedback unitDiskHookeTensor
        unitDiskStepBodyForce (fun _ ↦ unitDiskNormalPotential)
        (fun _ ↦ unitDiskTangentialPotential) sol.1 sol.2 :=
  existsUnique_contact_variational_of_partition unitHalfImpulseGrid (by decide : 0 < 2)
    isBoundedLipschitzDomain_unitDisk isConnected_unitDisk isContactBoundaryPartition_unitDisk
    aestronglyMeasurable_unitDiskOutwardNormal norm_unitDiskOutwardNormal_ae
    hypElasticity_unitDiskHookeTensor hypContactF_unitDiskTractionFeedback
    hypContactJNu_unitDiskNormalPotential hypContactJTau_unitDiskTangentialPotential
    hypContactBodyForce_unitDiskStepBodyForce
    (lt_of_lt_of_le zero_lt_one one_le_unitDiskTraceBound)
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    hypContactSmallness_unitDiskModel f₂₀

/-- Unconditional ground witness for Theorem 5.2 on the 2D unit disk with `m = 1` traction
impulses and discontinuous step-jump body force: extracts the unique unperturbed and perturbed
abstract contact solutions and proves uniform and pointwise convergence as `δ → 0⁺`. -/
theorem witness_theorem52_unitDisk_contact
    (f₂₀ : BoundaryL2Vec unitDiskOpens unitDiskTractionS2) :
    ∃ f₂ : ImpulsiveCont unitHalfImpulseGrid (BoundaryL2Vec unitDiskOpens unitDiskTractionS2),
    ∃ u : ImpulsiveCont unitHalfImpulseGrid
      (ContactDisplacementSpace (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
        unitDiskClampedS1),
    ∃ f₂δ : ℝ → ImpulsiveCont unitHalfImpulseGrid
      (BoundaryL2Vec unitDiskOpens unitDiskTractionS2),
    ∃ uδ : ℝ → ImpulsiveCont unitHalfImpulseGrid
      (ContactDisplacementSpace (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
        unitDiskClampedS1),
      IsAbstractContactSolution (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
        unitDiskClampedS1 unitDiskTractionS2 unitDiskContactS3 unitDiskOutwardNormal (1 / 2) f₂₀
        unitDiskTractionImpulse unitDiskTractionFeedback
        (fun _ ↦ contactElasticOp (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
          unitDiskClampedS1 unitDiskHookeTensor)
        (fun _ ↦ unitDiskNormalPotential) (fun _ ↦ unitDiskTangentialPotential)
        unitDiskStepBodyForce f₂ u ∧
      (∀ δ > 0, IsPerturbedAbstractContactSolution unitHalfImpulseGrid (by decide : 0 < 2)
        isBoundedLipschitzDomain_unitDisk unitDiskClampedS1 unitDiskTractionS2 unitDiskContactS3
        unitDiskOutwardNormal (1 / 2) f₂₀ unitDiskTractionImpulse unitDiskTractionFeedback
        unitDiskHookeTensor (unitDiskPerturbedNormalPotential δ)
        (unitDiskPerturbedTangentialPotential δ) unitDiskStepBodyForce (f₂δ δ) (uδ δ)) ∧
      (Tendsto (fun δ ↦ ‖f₂δ δ - f₂‖) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun δ ↦ ‖uδ δ - u‖) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ t ∈ Icc 0 unitHalfImpulseGrid.T,
        Tendsto (fun δ ↦ f₂δ δ t) (𝓝[>] 0) (𝓝 (f₂ t)) ∧
        Tendsto (fun δ ↦ uδ δ t) (𝓝[>] 0) (𝓝 (u t)) := by
  have hc₀_pos : 0 < unitDiskTraceBound := lt_of_lt_of_le zero_lt_one one_le_unitDiskTraceBound
  have hc₀_trace : ‖contactTraceLpL (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
      unitDiskClampedS1 unitDiskContactS3‖ ≤ unitDiskTraceBound := le_max_left _ _
  have hc₀_trac : ‖tractionTraceL (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
      unitDiskClampedS1 unitDiskTractionS2‖ ≤ unitDiskTraceBound :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC_korn := kornConst_contactDisplacementSpace_pos (by decide : 0 < 2)
    isBoundedLipschitzDomain_unitDisk isConnected_unitDisk isContactBoundaryPartition_unitDisk
  have hkorn := kornConst_contactDisplacementSpace_bound (by decide : 0 < 2)
    isBoundedLipschitzDomain_unitDisk isConnected_unitDisk isContactBoundaryPartition_unitDisk
  have hex0 := existsUnique_contact_abstract unitHalfImpulseGrid (by decide : 0 < 2)
    isBoundedLipschitzDomain_unitDisk aestronglyMeasurable_unitDiskOutwardNormal
    norm_unitDiskOutwardNormal_ae (Θ := unitDiskTractionImpulse)
    hypElasticity_unitDiskHookeTensor hC_korn hkorn
    hypContactF_unitDiskTractionFeedback hypContactJNu_unitDiskNormalPotential
    hypContactJTau_unitDiskTangentialPotential hypContactBodyForce_unitDiskStepBodyForce
    hc₀_pos hc₀_trace hc₀_trac hypContactSmallness_unitDiskModel f₂₀
  have hexδ : ∀ δ > 0, ∃! sol :
      ImpulsiveCont unitHalfImpulseGrid (BoundaryL2Vec unitDiskOpens unitDiskTractionS2) ×
      ImpulsiveCont unitHalfImpulseGrid
        (ContactDisplacementSpace (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
          unitDiskClampedS1),
      IsPerturbedAbstractContactSolution unitHalfImpulseGrid (by decide : 0 < 2)
        isBoundedLipschitzDomain_unitDisk unitDiskClampedS1 unitDiskTractionS2 unitDiskContactS3
        unitDiskOutwardNormal (1 / 2) f₂₀ unitDiskTractionImpulse unitDiskTractionFeedback
        unitDiskHookeTensor (unitDiskPerturbedNormalPotential δ)
        (unitDiskPerturbedTangentialPotential δ) unitDiskStepBodyForce sol.1 sol.2 :=
    fun δ hδ ↦ existsUnique_perturbed_contact_abstract unitHalfImpulseGrid (by decide : 0 < 2)
      isBoundedLipschitzDomain_unitDisk aestronglyMeasurable_unitDiskOutwardNormal
      norm_unitDiskOutwardNormal_ae (Θ := unitDiskTractionImpulse)
      hypElasticity_unitDiskHookeTensor hC_korn hkorn
      hypContactF_unitDiskTractionFeedback
      (fun δ _ ↦ hypContactJNu_unitDiskPerturbedNormalPotential δ)
      (fun δ _ ↦ hypContactJTau_unitDiskPerturbedTangentialPotential δ)
      hypContactBodyForce_unitDiskStepBodyForce hc₀_pos hc₀_trace hc₀_trac
      hypContactSmallnessStar_unitDiskModel f₂₀ hδ
  let sol0 := hex0.choose
  have hsol0 := hex0.choose_spec.1
  let solδ : ℝ →
      ImpulsiveCont unitHalfImpulseGrid (BoundaryL2Vec unitDiskOpens unitDiskTractionS2) ×
      ImpulsiveCont unitHalfImpulseGrid
        (ContactDisplacementSpace (by decide : 0 < 2) isBoundedLipschitzDomain_unitDisk
          unitDiskClampedS1) :=
    fun δ ↦ if hδ : 0 < δ then (hexδ δ hδ).choose else 0
  have hsolδ : ∀ δ > 0, IsPerturbedAbstractContactSolution unitHalfImpulseGrid (by decide : 0 < 2)
      isBoundedLipschitzDomain_unitDisk unitDiskClampedS1 unitDiskTractionS2 unitDiskContactS3
      unitDiskOutwardNormal (1 / 2) f₂₀ unitDiskTractionImpulse unitDiskTractionFeedback
      unitDiskHookeTensor (unitDiskPerturbedNormalPotential δ)
      (unitDiskPerturbedTangentialPotential δ) unitDiskStepBodyForce (solδ δ).1 (solδ δ).2 :=
    fun δ hδ ↦ by
      dsimp only [solδ]
      rw [dite_eq_left hδ]
      exact (hexδ δ hδ).choose_spec.1
  exact ⟨sol0.1, sol0.2, fun δ ↦ (solδ δ).1, fun δ ↦ (solδ δ).2, hsol0, hsolδ,
    converges_perturbed_contact_abstract unitHalfImpulseGrid (by decide : 0 < 2)
      isBoundedLipschitzDomain_unitDisk aestronglyMeasurable_unitDiskOutwardNormal
      norm_unitDiskOutwardNormal_ae hypElasticity_unitDiskHookeTensor hC_korn hkorn
      hypContactF_unitDiskTractionFeedback hypContactI_unitDiskTractionImpulse
      hypContactJNu_unitDiskNormalPotential hypContactJTau_unitDiskTangentialPotential
      (fun δ _ ↦ hypContactJNu_unitDiskPerturbedNormalPotential δ)
      (fun δ _ ↦ hypContactJTau_unitDiskPerturbedTangentialPotential δ)
      hypContactBodyForce_unitDiskStepBodyForce hc₀_pos hc₀_trace hc₀_trac
      hypContactSmallness_unitDiskModel hypContactJStar_unitDiskPotentials
      hypContactSmallnessStar_unitDiskModel hsol0 hsolδ⟩

end UnitDiskContactModel

end Papers.arxiv_2011_07789
