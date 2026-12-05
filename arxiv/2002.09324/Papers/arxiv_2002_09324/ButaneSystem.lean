module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Vandecasteele, Giovanni Samaey,
   "A micro-macro Markov chain Monte Carlo method for molecular dynamics using reaction coordinate
   proposals I: direct reconstruction", arXiv:2002.09324 (v1), https://arxiv.org/abs/2002.09324.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09324.ThreeAtomSystem

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# United-Atom Butane Gibbs Measure, Free Energy, and mM-MCMC

This module formalizes Section 5.3 of `arXiv:2002.09324v1`, building on `ThreeAtomSystem.lean`
and `MolecularPotentials.lean` to prove:

1. Regularity (`IsRegularReactionCoord butaneTorsionRC`), image (`(-π, π]`), and non-constancy of
   `‖∇ϕ(x)‖^2 = (x_4^2 + x_5^2)⁻¹` on `butaneRegularSet`.
2. Normalizability (`0 < Z < ∞`, `IsProbabilityMeasure`) of `gibbsMeasure β butaneConfigPotential`.
3. Exact co-area marginal invariant density and `freeEnergy = butaneTorsionPotential ϕ + const`
   on `ϕ ∈ (-π, π)`.
4. Exact fiber reconstruction (`microAcceptProb_butane_exact = 1`) and Theorem 1 `microMacroKernel`
   ergodicity (`butane_microMacroKernel_convergence`).

## Main declarations

* `Papers.«arxiv-2002.09324».butaneConfigPotential`,
  `Papers.«arxiv-2002.09324».butaneTorsionRC`, `Papers.«arxiv-2002.09324».butaneRegularSet`,
  `Papers.«arxiv-2002.09324».rcImage_butaneTorsionRC`,
  `Papers.«arxiv-2002.09324».norm_gradient_butaneTorsion_sq`,
  `Papers.«arxiv-2002.09324».exists_ne_norm_gradient_butaneTorsion_sq`,
  `Papers.«arxiv-2002.09324».isRegularReactionCoord_butaneTorsionRC`,
  `Papers.«arxiv-2002.09324».isProbabilityMeasure_gibbsMeasure_butaneConfigPotential`,
  `Papers.«arxiv-2002.09324».butaneFiberConst`,
  `Papers.«arxiv-2002.09324».lintegral_gibbsUnnormDensity_butaneConfigPotential_rcCoareaMeasure`,
  `Papers.«arxiv-2002.09324».rcMarginalDensity_butaneConfigPotential`,
  `Papers.«arxiv-2002.09324».freeEnergy_butaneConfigPotential`,
  `Papers.«arxiv-2002.09324».butaneReconDensity`, `Papers.«arxiv-2002.09324».butaneCoarseTarget`,
  `Papers.«arxiv-2002.09324».microAcceptProb_butane_exact`,
  `Papers.«arxiv-2002.09324».butane_microMacroKernel_convergence`.

## Source correspondence

* `main.tex`:
  * `\label{subsec:butane}`, Table 5, Table 6 (lines 705–789).
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter ProbabilityTheory
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2002_09324

section ButaneSystem

/-- Six-degree-of-freedom Cartesian-dihedral united-atom butane potential on `ℝ^6`, mapping
`x = (r_1, r_2, θ_1, θ_2, u_4, u_5)` to `butaneInternalPotential` with third bond length
`r_3 = √(u_4^2 + u_5^2)` and torsion angle `ϕ = Complex.arg (u_4 + u_5 i)`
(`\label{subsec:butane}`). -/
def butaneConfigPotential (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  butaneInternalPotential (WithLp.toLp 2 ![x 0, x 1, Real.sqrt ((x 4) ^ 2 + (x 5) ^ 2),
    x 2, x 3, Complex.arg ((x 4 : ℂ) + (x 5 : ℂ) * Complex.I)])

/-- Definitional unfold lemma for `butaneConfigPotential`. -/
theorem butaneConfigPotential_def (x : EuclideanSpace ℝ (Fin 6)) :
    butaneConfigPotential x = butaneInternalPotential (WithLp.toLp 2 ![x 0, x 1,
      Real.sqrt ((x 4) ^ 2 + (x 5) ^ 2), x 2, x 3,
      Complex.arg ((x 4 : ℂ) + (x 5 : ℂ) * Complex.I)]) := by rfl

/-- Pointwise evaluation of `butaneConfigPotential` in terms of bond, angle, and torsion terms. -/
@[simp, grind =]
theorem butaneConfigPotential_apply (x : EuclideanSpace ℝ (Fin 6)) :
    butaneConfigPotential x =
      butaneBondTerm (x 0) + butaneBondTerm (x 1) +
        butaneBondTerm (Real.sqrt ((x 4) ^ 2 + (x 5) ^ 2)) +
        butaneAngleTerm (x 2) + butaneAngleTerm (x 3) +
        butaneTorsionPotential (Complex.arg ((x 4 : ℂ) + (x 5 : ℂ) * Complex.I)) := by
  rw [butaneConfigPotential, butaneInternalPotential_apply]; rfl

/-- Torsion-angle reaction coordinate `ξ(x) = ϕ(x) = Complex.arg (x_4 + x_5 i)` on `ℝ^6` taking
values in `EuclideanSpace ℝ (Fin 1)` (`\label{subsec:butane}`, line 736). -/
def butaneTorsionRC (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![Complex.arg ((x 4 : ℂ) + (x 5 : ℂ) * Complex.I)]

/-- Definitional unfold lemma for `butaneTorsionRC`. -/
theorem butaneTorsionRC_def (x : EuclideanSpace ℝ (Fin 6)) :
    butaneTorsionRC x =
      WithLp.toLp 2 ![Complex.arg ((x 4 : ℂ) + (x 5 : ℂ) * Complex.I)] := by rfl

/-- Pointwise evaluation of `butaneTorsionRC`. -/
@[simp, grind =]
theorem butaneTorsionRC_apply (x : EuclideanSpace ℝ (Fin 6)) :
    butaneTorsionRC x =
      WithLp.toLp 2 ![Complex.arg ((x 4 : ℂ) + (x 5 : ℂ) * Complex.I)] := by rfl

/-- Open full-measure regular slit locus `{x ∈ ℝ^6 | 0 < x 4 ∨ x 5 ≠ 0}` for `butaneTorsionRC`. -/
def butaneRegularSet : Set (EuclideanSpace ℝ (Fin 6)) := {x | 0 < x 4 ∨ x 5 ≠ 0}

/-- Definitional unfold lemma for `butaneRegularSet`. -/
theorem butaneRegularSet_def :
    butaneRegularSet = {x : EuclideanSpace ℝ (Fin 6) | 0 < x 4 ∨ x 5 ≠ 0} := by rfl

/-- Membership characterization for `butaneRegularSet`. -/
@[simp, grind =]
theorem mem_butaneRegularSet_iff (x : EuclideanSpace ℝ (Fin 6)) :
    x ∈ butaneRegularSet ↔ 0 < x 4 ∨ x 5 ≠ 0 := by rfl

private lemma radial_bond_lower_bound (r r0 : ℝ) :
    (1 / 2 : ℝ) * r ^ 2 - r0 ^ 2 ≤ (r - r0) ^ 2 := by
  have h : 0 ≤ (1 / 2 : ℝ) * (r - 2 * r0) ^ 2 := by positivity
  linarith

private lemma integrable_abs_sub_add_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun t : ℝ ↦ (|t - c| + c) * Real.exp (-a * (t - c) ^ 2)) volume := by
  have h1 : Integrable (fun s : ℝ ↦ |s| * Real.exp (-a * s ^ 2)) volume :=
    (integrable_mul_exp_neg_mul_sq ha).norm.congr (Eventually.of_forall fun s ↦ by
      simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  have h2 : Integrable (fun s : ℝ ↦ (|s| + c) * Real.exp (-a * s ^ 2)) volume :=
    (h1.add ((integrable_exp_neg_mul_sq ha).const_mul c)).congr
      (Eventually.of_forall fun s ↦ by dsimp; ring)
  exact h2.comp_sub_right c

private lemma hausdorff_ball_null_of_lt {k m d : ℕ} (hkm : k < m)
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)} (hf : Isometry f)
    (hcompact : ∀ n : ℕ, μHE[k] (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) n) ≠ ⊤) :
    μHE[m] (Set.range f) = 0 := by
  rw [← Set.image_univ, hf.euclideanHausdorffMeasure_image]
  have hcov : (Set.univ : Set (EuclideanSpace ℝ (Fin k))) =
      ⋃ n : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) n := by
    ext t; simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right,
      true_iff]
    exact exists_nat_ge ‖t‖
  rw [hcov, measure_iUnion_null_iff]
  intro n
  rcases Measure.euclideanHausdorffMeasure_zero_or_top hkm
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) n) with h0 | htop
  · exact h0
  · exact absurd htop (hcompact n)

private def butanePlaneProj : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      ![(0 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ),
        (EuclideanSpace.proj 4 : StrongDual ℝ (EuclideanSpace ℝ (Fin 6))),
        (EuclideanSpace.proj 5 : StrongDual ℝ (EuclideanSpace ℝ (Fin 6)))])

private lemma butanePlaneProj_apply (x : EuclideanSpace ℝ (Fin 6)) :
    butanePlaneProj x = WithLp.toLp 2 ![0, x 4, x 5] := by ext i; fin_cases i <;> rfl

private lemma butaneTorsion_eq_threeAtomAngle_comp (x : EuclideanSpace ℝ (Fin 6)) :
    butaneTorsionRC x 0 = threeAtomAngle (butanePlaneProj x) := by
  rw [butaneTorsionRC_apply, threeAtomAngle_apply, butanePlaneProj_apply]; rfl

private lemma measurable_butaneBondTerm_comp {α : Type*} [MeasurableSpace α]
    {g : α → ℝ} (hg : Measurable g) : Measurable fun x ↦ butaneBondTerm (g x) := by
  rw [show (fun x ↦ butaneBondTerm (g x)) = fun x ↦
      (1 / 2) * butaneBondStiffness * (g x - butaneEqBondLength) ^ 2 from
    funext fun _ ↦ butaneBondTerm_apply _]
  exact measurable_const.mul ((hg.sub measurable_const).pow_const 2)

private lemma measurable_butaneAngleTerm_comp {α : Type*} [MeasurableSpace α]
    {g : α → ℝ} (hg : Measurable g) : Measurable fun x ↦ butaneAngleTerm (g x) := by
  rw [show (fun x ↦ butaneAngleTerm (g x)) = fun x ↦
      (1 / 2) * butaneAngleStiffness * (g x - butaneEqAngle) ^ 2 from
    funext fun _ ↦ butaneAngleTerm_apply _]
  exact measurable_const.mul ((hg.sub measurable_const).pow_const 2)

private lemma measurable_butaneConfigPotential : Measurable butaneConfigPotential := by
  have hc (i : Fin 6) : Measurable fun x : EuclideanSpace ℝ (Fin 6) ↦ x i :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
  have hr3 : Measurable fun x : EuclideanSpace ℝ (Fin 6) ↦
      Real.sqrt ((x 4) ^ 2 + (x 5) ^ 2) := (((hc 4).pow_const 2).add ((hc 5).pow_const 2)).sqrt
  have harg : Measurable fun x : EuclideanSpace ℝ (Fin 6) ↦
      Complex.arg ((x 4 : ℂ) + (x 5 : ℂ) * Complex.I) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 6) ↦
        Complex.arg ((x 4 : ℂ) + (x 5 : ℂ) * Complex.I)) = threeAtomAngle ∘ butanePlaneProj from
      funext fun x ↦ by rw [Function.comp_apply, threeAtomAngle_apply, butanePlaneProj_apply]; rfl]
    exact measurable_threeAtomAngle.comp butanePlaneProj.continuous.measurable
  rw [show butaneConfigPotential = fun x ↦ butaneBondTerm (x 0) + butaneBondTerm (x 1) +
      butaneBondTerm (Real.sqrt ((x 4) ^ 2 + (x 5) ^ 2)) + butaneAngleTerm (x 2) +
      butaneAngleTerm (x 3) + butaneTorsionPotential (Complex.arg ((x 4 : ℂ) +
        (x 5 : ℂ) * Complex.I)) from funext butaneConfigPotential_apply]
  exact (((((measurable_butaneBondTerm_comp (hc 0)).add
    (measurable_butaneBondTerm_comp (hc 1))).add
    (measurable_butaneBondTerm_comp hr3)).add
    (measurable_butaneAngleTerm_comp (hc 2))).add
    (measurable_butaneAngleTerm_comp (hc 3))).add (measurable_butaneTorsionPotential.comp harg)

private lemma measurable_butaneTorsionRC : Measurable butaneTorsionRC := by
  rw [show butaneTorsionRC = threeAtomAngleRC ∘ butanePlaneProj from funext fun x ↦ by
    ext i; fin_cases i; rw [Function.comp_apply, threeAtomAngleRC_apply]
    exact butaneTorsion_eq_threeAtomAngle_comp x]
  exact measurable_threeAtomAngleRC.comp butanePlaneProj.continuous.measurable

/-- The image `rcImage butaneTorsionRC` is `(-π, π]` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
theorem rcImage_butaneTorsionRC :
    rcImage butaneTorsionRC =
      {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Ioc (-Real.pi) Real.pi} := by
  ext z; rw [mem_rcImage_iff, Set.mem_ofPred_eq]
  refine ⟨by rintro ⟨x, rfl⟩; rw [butaneTorsionRC_apply]; exact Complex.arg_mem_Ioc _,
    fun hz ↦ ⟨WithLp.toLp 2 ![0, 0, 0, 0, Real.cos (z 0), Real.sin (z 0)], ?_⟩⟩
  ext i; fin_cases i; rw [butaneTorsionRC_apply]; simpa using Complex.arg_cos_add_sin_mul_I hz

private lemma hasGradientAt_butaneTorsion {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ butaneRegularSet) :
    HasGradientAt (fun y ↦ butaneTorsionRC y 0)
      (WithLp.toLp 2 fun i : Fin 6 ↦ match i with
        | 4 => -(x 5) / ((x 4) ^ 2 + (x 5) ^ 2)
        | 5 => (x 4) / ((x 4) ^ 2 + (x 5) ^ 2)
        | _ => 0) x := by
  have hx3 : butanePlaneProj x ∈ threeAtomRegularSet := by
    rw [mem_butaneRegularSet_iff] at hx
    rw [mem_threeAtomRegularSet_iff, butanePlaneProj_apply]; exact hx
  have hg3 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_threeAtomAngle hx3)
  rw [show (fun y ↦ butaneTorsionRC y 0) = threeAtomAngle ∘ butanePlaneProj from
    funext butaneTorsion_eq_threeAtomAngle_comp, hasGradientAt_iff_hasFDerivAt]
  refine (hg3.comp x butanePlaneProj.hasFDerivAt).congr_fderiv ?_
  ext v
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply, butanePlaneProj_apply, butanePlaneProj_apply,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_six]
  simp

/-- Squared norm of the torsion-angle gradient on `butaneRegularSet`:
`‖∇ϕ(x)‖^2 = (x_4^2 + x_5^2)⁻¹`, depending explicitly on `r_3^2 = x_4^2 + x_5^2`. -/
theorem norm_gradient_butaneTorsion_sq {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ butaneRegularSet) :
    ‖gradient (fun y ↦ butaneTorsionRC y 0) x‖ ^ 2 = ((x 4) ^ 2 + (x 5) ^ 2)⁻¹ := by
  rw [(hasGradientAt_butaneTorsion hx).gradient, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_six]
  have hr2_pos : 0 < (x 4) ^ 2 + (x 5) ^ 2 := by
    rw [mem_butaneRegularSet_iff] at hx
    rcases hx with hx4 | hx5
    · positivity
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx5)
  change (0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 +
      (-(x 5) / ((x 4) ^ 2 + (x 5) ^ 2)) ^ 2 + ((x 4) / ((x 4) ^ 2 + (x 5) ^ 2)) ^ 2 = _
  field_simp [hr2_pos.ne']; ring

/-- Non-constancy of `‖∇ϕ(x)‖^2` on `butaneRegularSet` (confirming line 753 of `main.tex`, why
constant-diffusion Langevin coarse proposals differ from the exact effective dynamics of `ϕ`). -/
theorem exists_ne_norm_gradient_butaneTorsion_sq :
    ∃ x y : EuclideanSpace ℝ (Fin 6),
      x ∈ butaneRegularSet ∧ y ∈ butaneRegularSet ∧
      ‖gradient (fun u ↦ butaneTorsionRC u 0) x‖ ^ 2 ≠
        ‖gradient (fun u ↦ butaneTorsionRC u 0) y‖ ^ 2 := by
  let x : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 0, 0, 0, 1, 0]
  let y : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 0, 0, 0, 2, 0]
  have hx : x ∈ butaneRegularSet := by rw [mem_butaneRegularSet_iff]; left; simp [x]
  have hy : y ∈ butaneRegularSet := by rw [mem_butaneRegularSet_iff]; left; simp [y]
  refine ⟨x, y, hx, hy, ?_⟩
  rw [norm_gradient_butaneTorsion_sq hx, norm_gradient_butaneTorsion_sq hy]
  change ((1 : ℝ) ^ 2 + 0 ^ 2)⁻¹ ≠ ((2 : ℝ) ^ 2 + 0 ^ 2)⁻¹; norm_num

private lemma isOpen_butaneRegularSet : IsOpen butaneRegularSet := by
  have h4 : IsOpen {x : EuclideanSpace ℝ (Fin 6) | 0 < x 4} :=
    isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 4)
  have h5 : IsOpen {x : EuclideanSpace ℝ (Fin 6) | x 5 ≠ 0} :=
    isOpen_ne.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 5)
  simpa only [butaneRegularSet_def, Set.ofPred_or] using h4.union h5

/-- Regularity (`IsRegularReactionCoord`) of the united-atom butane torsion reaction coordinate
`butaneTorsionRC` on `ℝ^6`. -/
theorem isRegularReactionCoord_butaneTorsionRC : IsRegularReactionCoord butaneTorsionRC := by
  have hcompl : volume butaneRegularSetᶜ = 0 := by
    let p : Submodule ℝ (EuclideanSpace ℝ (Fin 6)) := LinearMap.ker (EuclideanSpace.projₗ 5)
    have hp_ne : p ≠ ⊤ := fun htop ↦ by
      have hmem : EuclideanSpace.single (5 : Fin 6) (1 : ℝ) ∈ p := htop ▸ Submodule.mem_top
      simp [p, LinearMap.mem_ker] at hmem
    refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_submodule volume p hp_ne)
    rw [Set.mem_compl_iff, mem_butaneRegularSet_iff, not_or, not_not] at hx; exact hx.2
  refine isRegularReactionCoord_surj_of_gradient measurable_butaneTorsionRC
    isOpen_butaneRegularSet.measurableSet hcompl fun x hx ↦ ⟨hasGradientAt_butaneTorsion hx, ?_⟩
  rw [(hasGradientAt_butaneTorsion hx).gradient.symm, norm_gradient_butaneTorsion_sq hx]
  rw [mem_butaneRegularSet_iff] at hx
  rcases hx with hx4 | hx5
  · positivity
  · exact inv_ne_zero (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx5)).ne'

/-- Strict positivity of `gibbsPartitionFun β butaneConfigPotential` for all `β ∈ ℝ`. -/
theorem gibbsPartitionFun_butaneConfigPotential_pos (β : ℝ) :
    0 < gibbsPartitionFun β butaneConfigPotential :=
  gibbsPartitionFun_pos β measurable_butaneConfigPotential

/-- Finiteness of `gibbsPartitionFun β butaneConfigPotential ≠ ⊤` whenever `0 < β`. -/
theorem gibbsPartitionFun_butaneConfigPotential_ne_top {β : ℝ} (hβ : 0 < β) :
    gibbsPartitionFun β butaneConfigPotential ≠ ⊤ := by
  have hbb : 0 < β * ((1 / 2 : ℝ) * butaneBondStiffness) := by
    rw [butaneBondStiffness_eq]; positivity
  have hba : 0 < β * ((1 / 2 : ℝ) * butaneAngleStiffness) := by
    rw [butaneAngleStiffness_eq]; positivity
  have hb4 : 0 < β * ((1 / 4 : ℝ) * butaneBondStiffness) := by
    rw [butaneBondStiffness_eq]; positivity
  let fb : ℝ → ℝ := fun t ↦
    Real.exp (-(β * ((1 / 2 : ℝ) * butaneBondStiffness)) * (t - butaneEqBondLength) ^ 2)
  let fa : ℝ → ℝ := fun t ↦
    Real.exp (-(β * ((1 / 2 : ℝ) * butaneAngleStiffness)) * (t - butaneEqAngle) ^ 2)
  let fp : ℝ → ℝ := fun t ↦ Real.exp (-(β * ((1 / 4 : ℝ) * butaneBondStiffness)) * t ^ 2)
  let fi : Fin 6 → ℝ → ℝ := fun i ↦ match i with
    | 0 => fb | 1 => fb | 2 => fa | 3 => fa | 4 => fp | 5 => fp
  have hfi_int : ∀ i : Fin 6, Integrable (fi i) volume := fun i ↦ by
    fin_cases i
    · exact (integrable_exp_neg_mul_sq hbb).comp_sub_right _
    · exact (integrable_exp_neg_mul_sq hbb).comp_sub_right _
    · exact (integrable_exp_neg_mul_sq hba).comp_sub_right _
    · exact (integrable_exp_neg_mul_sq hba).comp_sub_right _
    · exact integrable_exp_neg_mul_sq hb4
    · exact integrable_exp_neg_mul_sq hb4
  let C : ℝ := Real.exp (β * ((1 / 2 : ℝ) * butaneBondStiffness * butaneEqBondLength ^ 2))
  have hprod_int : Integrable (fun u : Fin 6 → ℝ ↦ ∏ i : Fin 6, fi i (u i)) volume := by
    change Integrable _ (Measure.pi fun _ : Fin 6 ↦ (volume : Measure ℝ))
    exact Integrable.fintype_prod_dep hfi_int
  have hF_int : Integrable (fun u : Fin 6 → ℝ ↦ C * ∏ i : Fin 6, fi i (u i)) volume :=
    hprod_int.const_mul C
  have hle (u : Fin 6 → ℝ) : gibbsUnnormDensity β butaneConfigPotential (WithLp.toLp 2 u) ≤
      ENNReal.ofReal (C * ∏ i : Fin 6, fi i (u i)) := by
    rw [gibbsUnnormDensity_apply, butaneConfigPotential_apply, butaneBondTerm_apply,
      butaneBondTerm_apply, butaneBondTerm_apply, butaneAngleTerm_apply, butaneAngleTerm_apply]
    apply ENNReal.ofReal_le_ofReal
    let r3 := Real.sqrt ((u 4) ^ 2 + (u 5) ^ 2)
    have hlow := radial_bond_lower_bound r3 butaneEqBondLength
    rw [show r3 ^ 2 = (u 4) ^ 2 + (u 5) ^ 2 from
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hlow
    have hmul_low := mul_le_mul_of_nonneg_left hlow hbb.le
    have hmul_tor := mul_nonneg hβ.le
      (butaneTorsionPotential_nonneg (Complex.arg ((u 4 : ℂ) + (u 5 : ℂ) * Complex.I)))
    have hprod_exp : C * (∏ i : Fin 6, fi i (u i)) =
        Real.exp (β * ((1 / 2 : ℝ) * butaneBondStiffness * butaneEqBondLength ^ 2) +
          (-(β * ((1 / 2 : ℝ) * butaneBondStiffness)) * (u 0 - butaneEqBondLength) ^ 2 +
            -(β * ((1 / 2 : ℝ) * butaneBondStiffness)) * (u 1 - butaneEqBondLength) ^ 2 +
            -(β * ((1 / 2 : ℝ) * butaneAngleStiffness)) * (u 2 - butaneEqAngle) ^ 2 +
            -(β * ((1 / 2 : ℝ) * butaneAngleStiffness)) * (u 3 - butaneEqAngle) ^ 2 +
            -(β * ((1 / 4 : ℝ) * butaneBondStiffness)) * (u 4) ^ 2 +
            -(β * ((1 / 4 : ℝ) * butaneBondStiffness)) * (u 5) ^ 2)) := by
      simp only [Fin.prod_univ_six, C, fi, fb, fa, fp, ← Real.exp_add]
    rw [hprod_exp]; apply Real.exp_le_exp.mpr
    have h0 : ((WithLp.toLp 2 u) 0 - butaneEqBondLength) ^ 2 = (u 0 - butaneEqBondLength) ^ 2 := rfl
    have h1 : ((WithLp.toLp 2 u) 1 - butaneEqBondLength) ^ 2 = (u 1 - butaneEqBondLength) ^ 2 := rfl
    have h2 : ((WithLp.toLp 2 u) 2 - butaneEqAngle) ^ 2 = (u 2 - butaneEqAngle) ^ 2 := rfl
    have h3 : ((WithLp.toLp 2 u) 3 - butaneEqAngle) ^ 2 = (u 3 - butaneEqAngle) ^ 2 := rfl
    have h45 : √((WithLp.toLp 2 u) 4 ^ 2 + (WithLp.toLp 2 u) 5 ^ 2) = r3 := rfl
    have harg : Complex.arg (((WithLp.toLp 2 u) 4 : ℂ) +
        ((WithLp.toLp 2 u) 5 : ℂ) * Complex.I) =
        Complex.arg ((u 4 : ℂ) + (u 5 : ℂ) * Complex.I) := rfl
    rw [h0, h1, h2, h3, h45, harg]
    have hr_bd : β * ((1 / 4 : ℝ) * butaneBondStiffness) * (u 4) ^ 2 +
        β * ((1 / 4 : ℝ) * butaneBondStiffness) * (u 5) ^ 2 -
        β * ((1 / 2 : ℝ) * butaneBondStiffness * butaneEqBondLength ^ 2) ≤
        β * ((1 / 2 : ℝ) * butaneBondStiffness * (r3 - butaneEqBondLength) ^ 2) := by
      calc β * ((1 / 4 : ℝ) * butaneBondStiffness) * (u 4) ^ 2 +
            β * ((1 / 4 : ℝ) * butaneBondStiffness) * (u 5) ^ 2 -
            β * ((1 / 2 : ℝ) * butaneBondStiffness * butaneEqBondLength ^ 2)
          = (β * ((1 / 2 : ℝ) * butaneBondStiffness)) *
              ((1 / 2 : ℝ) * ((u 4) ^ 2 + (u 5) ^ 2) - butaneEqBondLength ^ 2) := by ring
        _ ≤ (β * ((1 / 2 : ℝ) * butaneBondStiffness)) * (r3 - butaneEqBondLength) ^ 2 := hmul_low
        _ = β * ((1 / 2 : ℝ) * butaneBondStiffness * (r3 - butaneEqBondLength) ^ 2) := by ring
    calc -β * (1 / 2 * butaneBondStiffness * (u 0 - butaneEqBondLength) ^ 2 +
          1 / 2 * butaneBondStiffness * (u 1 - butaneEqBondLength) ^ 2 +
          1 / 2 * butaneBondStiffness * (r3 - butaneEqBondLength) ^ 2 +
          1 / 2 * butaneAngleStiffness * (u 2 - butaneEqAngle) ^ 2 +
          1 / 2 * butaneAngleStiffness * (u 3 - butaneEqAngle) ^ 2 +
          butaneTorsionPotential (Complex.arg ((u 4 : ℂ) + (u 5 : ℂ) * Complex.I)))
        = -(β * ((1 / 2 : ℝ) * butaneBondStiffness)) * (u 0 - butaneEqBondLength) ^ 2 +
            -(β * ((1 / 2 : ℝ) * butaneBondStiffness)) * (u 1 - butaneEqBondLength) ^ 2 +
            -(β * ((1 / 2 : ℝ) * butaneAngleStiffness)) * (u 2 - butaneEqAngle) ^ 2 +
            -(β * ((1 / 2 : ℝ) * butaneAngleStiffness)) * (u 3 - butaneEqAngle) ^ 2 -
            β * ((1 / 2 : ℝ) * butaneBondStiffness * (r3 - butaneEqBondLength) ^ 2) -
            β * butaneTorsionPotential (Complex.arg ((u 4 : ℂ) + (u 5 : ℂ) * Complex.I)) := by ring
      _ ≤ -(β * ((1 / 2 : ℝ) * butaneBondStiffness)) * (u 0 - butaneEqBondLength) ^ 2 +
            -(β * ((1 / 2 : ℝ) * butaneBondStiffness)) * (u 1 - butaneEqBondLength) ^ 2 +
            -(β * ((1 / 2 : ℝ) * butaneAngleStiffness)) * (u 2 - butaneEqAngle) ^ 2 +
            -(β * ((1 / 2 : ℝ) * butaneAngleStiffness)) * (u 3 - butaneEqAngle) ^ 2 -
            (β * ((1 / 4 : ℝ) * butaneBondStiffness) * (u 4) ^ 2 +
              β * ((1 / 4 : ℝ) * butaneBondStiffness) * (u 5) ^ 2 -
              β * ((1 / 2 : ℝ) * butaneBondStiffness * butaneEqBondLength ^ 2)) - 0 :=
          sub_le_sub (sub_le_sub_left hr_bd _) hmul_tor
      _ = _ := by ring
  rw [gibbsPartitionFun_def, ← (PiLp.volume_preserving_toLp (Fin 6)).map_eq, lintegral_map
    (measurable_gibbsUnnormDensity β measurable_butaneConfigPotential) (WithLp.measurable_toLp 2 _)]
  exact ne_of_lt (lt_of_le_of_lt (lintegral_mono hle)
    (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm _) hF_int.2))

/-- For every `0 < β`, `gibbsMeasure β butaneConfigPotential` is a probability measure on `ℝ^6`. -/
theorem isProbabilityMeasure_gibbsMeasure_butaneConfigPotential {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (gibbsMeasure β butaneConfigPotential) :=
  isProbabilityMeasure_gibbsMeasure
    (gibbsPartitionFun_butaneConfigPotential_pos β)
    (gibbsPartitionFun_butaneConfigPotential_ne_top hβ)

/-- Five-dimensional fiber integral constant for united-atom butane over `(r_1, r_2, θ_1, θ_2, r_3)`
with `r_3 > 0`, factoring out the `ϕ`-independent bond and angle Boltzmann weights together with the
polar Jacobian `r_3` from `‖∇ϕ‖⁻¹`. -/
def butaneFiberConst (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ p : EuclideanSpace ℝ (Fin 5),
    Set.indicator {q : EuclideanSpace ℝ (Fin 5) | 0 < q 4}
      (fun q ↦ ENNReal.ofReal (q 4 * Real.exp (-β *
        (butaneBondTerm (q 0) + butaneBondTerm (q 1) + butaneBondTerm (q 4) +
          butaneAngleTerm (q 2) + butaneAngleTerm (q 3))))) p

/-- Definitional unfold lemma for `butaneFiberConst`. -/
theorem butaneFiberConst_def (β : ℝ) :
    butaneFiberConst β =
      ∫⁻ p : EuclideanSpace ℝ (Fin 5),
        Set.indicator {q : EuclideanSpace ℝ (Fin 5) | 0 < q 4}
          (fun q ↦ ENNReal.ofReal (q 4 * Real.exp (-β *
            (butaneBondTerm (q 0) + butaneBondTerm (q 1) + butaneBondTerm (q 4) +
              butaneAngleTerm (q 2) + butaneAngleTerm (q 3))))) p := by rfl

private lemma measurable_butaneFiberIntegrand (β : ℝ) :
    Measurable fun q : EuclideanSpace ℝ (Fin 5) ↦ ENNReal.ofReal (q 4 * Real.exp (-β *
      (butaneBondTerm (q 0) + butaneBondTerm (q 1) + butaneBondTerm (q 4) +
        butaneAngleTerm (q 2) + butaneAngleTerm (q 3)))) := by
  have hc (i : Fin 5) : Measurable fun q : EuclideanSpace ℝ (Fin 5) ↦ q i :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
  have hsum : Measurable fun q : EuclideanSpace ℝ (Fin 5) ↦
      butaneBondTerm (q 0) + butaneBondTerm (q 1) + butaneBondTerm (q 4) +
        butaneAngleTerm (q 2) + butaneAngleTerm (q 3) :=
    ((((measurable_butaneBondTerm_comp (hc 0)).add (measurable_butaneBondTerm_comp (hc 1))).add
      (measurable_butaneBondTerm_comp (hc 4))).add (measurable_butaneAngleTerm_comp (hc 2))).add
      (measurable_butaneAngleTerm_comp (hc 3))
  exact ((hc 4).mul (hsum.const_mul (-β)).exp).ennreal_ofReal

/-- Strict positivity of `butaneFiberConst β` for all `β ∈ ℝ`. -/
theorem butaneFiberConst_pos (β : ℝ) : 0 < butaneFiberConst β := by
  let S : Set (EuclideanSpace ℝ (Fin 5)) := {q | 0 < q 4}
  have hS_open : IsOpen S := isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 4)
  rw [butaneFiberConst_def, lintegral_indicator hS_open.measurableSet,
    setLIntegral_pos_iff (measurable_butaneFiberIntegrand β)]
  refine (hS_open.measure_pos volume ⟨WithLp.toLp 2 ![0, 0, 0, 0, 1], by simp [S]⟩).trans_le
    (measure_mono fun q (hq : 0 < q 4) ↦ ⟨?_, hq⟩)
  simp only [Function.mem_support, ne_eq]
  exact (ENNReal.ofReal_pos.mpr (mul_pos hq (Real.exp_pos _))).ne'

/-- Finiteness of `butaneFiberConst β` whenever `0 < β`. -/
theorem butaneFiberConst_ne_top {β : ℝ} (hβ : 0 < β) : butaneFiberConst β ≠ ⊤ := by
  have hbb : 0 < β * ((1 / 2 : ℝ) * butaneBondStiffness) := by
    rw [butaneBondStiffness_eq]; positivity
  have hba : 0 < β * ((1 / 2 : ℝ) * butaneAngleStiffness) := by
    rw [butaneAngleStiffness_eq]; positivity
  let fb : ℝ → ℝ := fun t ↦
    Real.exp (-(β * ((1 / 2 : ℝ) * butaneBondStiffness)) * (t - butaneEqBondLength) ^ 2)
  let fa : ℝ → ℝ := fun t ↦
    Real.exp (-(β * ((1 / 2 : ℝ) * butaneAngleStiffness)) * (t - butaneEqAngle) ^ 2)
  let fr : ℝ → ℝ := fun t ↦ (|t - butaneEqBondLength| + butaneEqBondLength) * fb t
  let fi : Fin 5 → ℝ → ℝ := fun i ↦ match i with
    | 0 => fb | 1 => fb | 2 => fa | 3 => fa | 4 => fr
  have hprod_int : Integrable (fun u : Fin 5 → ℝ ↦ ∏ i : Fin 5, fi i (u i)) volume := by
    change Integrable _ (Measure.pi fun _ : Fin 5 ↦ (volume : Measure ℝ))
    exact Integrable.fintype_prod_dep fun i ↦ by
      fin_cases i
      · exact (integrable_exp_neg_mul_sq hbb).comp_sub_right _
      · exact (integrable_exp_neg_mul_sq hbb).comp_sub_right _
      · exact (integrable_exp_neg_mul_sq hba).comp_sub_right _
      · exact (integrable_exp_neg_mul_sq hba).comp_sub_right _
      · exact integrable_abs_sub_add_mul_exp_neg_sq hbb butaneEqBondLength
  have hind_m : Measurable (Set.indicator {q : EuclideanSpace ℝ (Fin 5) | 0 < q 4}
      (fun q ↦ ENNReal.ofReal (q 4 * Real.exp (-β * (butaneBondTerm (q 0) +
        butaneBondTerm (q 1) + butaneBondTerm (q 4) +
        butaneAngleTerm (q 2) + butaneAngleTerm (q 3)))))) :=
    (measurable_butaneFiberIntegrand β).indicator
      (measurableSet_Ioi.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 4).measurable)
  rw [butaneFiberConst_def, ← (PiLp.volume_preserving_toLp (Fin 5)).map_eq,
    lintegral_map hind_m (WithLp.measurable_toLp 2 _)]
  have hle (u : Fin 5 → ℝ) : Set.indicator {q : EuclideanSpace ℝ (Fin 5) | 0 < q 4}
      (fun q ↦ ENNReal.ofReal (q 4 * Real.exp (-β * (butaneBondTerm (q 0) +
        butaneBondTerm (q 1) + butaneBondTerm (q 4) +
        butaneAngleTerm (q 2) + butaneAngleTerm (q 3))))) (WithLp.toLp 2 u) ≤
      ENNReal.ofReal (∏ i : Fin 5, fi i (u i)) := by
    by_cases hu : 0 < (WithLp.toLp 2 u) 4
    · rw [Set.indicator_of_mem hu]; apply ENNReal.ofReal_le_ofReal
      have hbound : u 4 ≤ |u 4 - butaneEqBondLength| + butaneEqBondLength := by
        linarith [le_abs_self (u 4 - butaneEqBondLength)]
      have hprod_eq : ∏ i : Fin 5, fi i (u i) =
          (|u 4 - butaneEqBondLength| + butaneEqBondLength) *
            Real.exp (-β * (butaneBondTerm (u 0) + butaneBondTerm (u 1) +
              butaneBondTerm (u 4) + butaneAngleTerm (u 2) + butaneAngleTerm (u 3))) := by
        calc ∏ i : Fin 5, fi i (u i)
            = (|u 4 - butaneEqBondLength| + butaneEqBondLength) *
                (fb (u 0) * fb (u 1) * fa (u 2) * fa (u 3) * fb (u 4)) := by
              rw [Fin.prod_univ_five]; dsimp only [fi, fr]; ring
          _ = _ := by
              dsimp only [fb, fa]; simp only [butaneBondTerm_apply, butaneAngleTerm_apply,
                ← Real.exp_add]
              congr 2; ring
      change u 4 * _ ≤ _; rw [hprod_eq]; exact mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem hu]; exact bot_le
  exact ne_of_lt (lt_of_le_of_lt (lintegral_mono hle)
    (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm _) hprod_int.2))

private def butaneRayEmbed (ϕ : ℝ) (p : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 fun i : Fin 6 ↦ match i with
    | 0 => p 0 | 1 => p 1 | 2 => p 2 | 3 => p 3
    | 4 => p 4 * Real.cos ϕ | 5 => p 4 * Real.sin ϕ

private lemma butaneRayEmbed_isometry (ϕ : ℝ) : Isometry (butaneRayEmbed ϕ) :=
  Isometry.of_dist_eq fun p q ↦ by
    simp only [EuclideanSpace.dist_eq, Fin.sum_univ_six, Fin.sum_univ_five, Real.dist_eq, sq_abs]
    congr 1
    change (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 + (p 3 - q 3) ^ 2 +
        (p 4 * Real.cos ϕ - q 4 * Real.cos ϕ) ^ 2 + (p 4 * Real.sin ϕ - q 4 * Real.sin ϕ) ^ 2 =
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 + (p 3 - q 3) ^ 2 + (p 4 - q 4) ^ 2
    linear_combination (p 4 - q 4) ^ 2 * Real.cos_sq_add_sin_sq ϕ

private lemma butaneRayEmbed_proj_mem {ϕ : ℝ} (hϕ : ϕ ∈ Set.Ioo (-Real.pi) Real.pi)
    {p : EuclideanSpace ℝ (Fin 5)} (hp : 0 < p 4) :
    butaneRayEmbed ϕ p ∈ butaneRegularSet := by
  rw [mem_butaneRegularSet_iff]; change 0 < p 4 * Real.cos ϕ ∨ p 4 * Real.sin ϕ ≠ 0
  rcases eq_or_ne ϕ 0 with rfl | hne
  · left; simpa using hp
  · right; intro h0; rcases mul_eq_zero.mp h0 with hp0 | hsin0
    · exact hp.ne' hp0
    · exact hne ((Real.sin_eq_zero_iff_of_lt_of_lt hϕ.1 hϕ.2).mp hsin0)

private lemma butaneRayEmbed_arg {ϕ : ℝ} (hϕ : ϕ ∈ Set.Ioc (-Real.pi) Real.pi)
    {p : EuclideanSpace ℝ (Fin 5)} (hp : 0 < p 4) :
    Complex.arg (((butaneRayEmbed ϕ p 4 : ℝ) : ℂ) +
        ((butaneRayEmbed ϕ p 5 : ℝ) : ℂ) * Complex.I) = ϕ := by
  change Complex.arg (((p 4 * Real.cos ϕ : ℝ) : ℂ) +
      ((p 4 * Real.sin ϕ : ℝ) : ℂ) * Complex.I) = ϕ
  rw [show ((p 4 * Real.cos ϕ : ℝ) : ℂ) + ((p 4 * Real.sin ϕ : ℝ) : ℂ) * Complex.I =
      (p 4 : ℂ) * (Complex.cos ϕ + Complex.sin ϕ * Complex.I) by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring]
  exact Complex.arg_mul_cos_add_sin_mul_I hp hϕ

private lemma image_butaneRayEmbed_halfSpace {ϕ : ℝ} (hϕ : ϕ ∈ Set.Ioo (-Real.pi) Real.pi) :
    butaneRayEmbed ϕ '' {p : EuclideanSpace ℝ (Fin 5) | 0 < p 4} =
      butaneRegularSet ∩ rcLevelSet butaneTorsionRC (WithLp.toLp 2 ![ϕ]) := by
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_rcLevelSet_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩; refine ⟨butaneRayEmbed_proj_mem hϕ hp, ?_⟩
    ext i; fin_cases i; rw [butaneTorsionRC_apply]; exact butaneRayEmbed_arg ⟨hϕ.1, hϕ.2.le⟩ hp
  · rintro ⟨hx_reg, hx_lvl⟩
    have hx_ang : Complex.arg ((x 4 : ℂ) + (x 5 : ℂ) * Complex.I) = ϕ := by
      simpa [butaneTorsionRC_apply] using congr_fun (congr_arg WithLp.ofLp hx_lvl) 0
    let r3 := Real.sqrt ((x 4) ^ 2 + (x 5) ^ 2)
    have hr3_pos : 0 < r3 := by
      rw [mem_butaneRegularSet_iff] at hx_reg; dsimp [r3]; rw [Real.sqrt_pos]
      rcases hx_reg with hx4 | hx5
      · positivity
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx5)
    have hnorm : ‖(x 4 : ℂ) + (x 5 : ℂ) * Complex.I‖ = r3 := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [r3, pow_two]
    refine ⟨WithLp.toLp 2 fun i : Fin 5 ↦ match i with
        | 0 => x 0 | 1 => x 1 | 2 => x 2 | 3 => x 3 | 4 => r3, hr3_pos, ?_⟩
    ext i; fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · change r3 * Real.cos ϕ = x 4
      have hc := Complex.norm_mul_cos_arg ((x 4 : ℂ) + (x 5 : ℂ) * Complex.I)
      rw [hnorm, hx_ang] at hc; simpa using hc
    · change r3 * Real.sin ϕ = x 5
      have hs := Complex.norm_mul_sin_arg ((x 4 : ℂ) + (x 5 : ℂ) * Complex.I)
      rw [hnorm, hx_ang] at hs; simpa using hs

private lemma rcLevelSet_butaneTorsionRC_diff_regularSet {ϕ : ℝ}
    (hϕ : ϕ ∈ Set.Ioo (-Real.pi) Real.pi) :
    butaneRegularSetᶜ ∩ rcLevelSet butaneTorsionRC (WithLp.toLp 2 ![ϕ]) ⊆
      {x : EuclideanSpace ℝ (Fin 6) | x 4 = 0 ∧ x 5 = 0} := by
  intro x ⟨hx_nreg, hx_lvl⟩
  rw [Set.mem_compl_iff, mem_butaneRegularSet_iff, not_or, not_lt, not_not] at hx_nreg
  have hx_ang : Complex.arg ((x 4 : ℂ) + (x 5 : ℂ) * Complex.I) = ϕ := by
    simpa [butaneTorsionRC_apply] using congr_fun (congr_arg WithLp.ofLp hx_lvl) 0
  rcases lt_or_eq_of_le hx_nreg.1 with hx4_neg | hx4_zero
  · rw [hx_nreg.2] at hx_ang
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.arg_ofReal_of_neg hx4_neg] at hx_ang
    exact absurd hx_ang.symm hϕ.2.ne
  · exact ⟨hx4_zero, hx_nreg.2⟩

private lemma hausdorff5_butane_axis_zero :
    μHE[5] {x : EuclideanSpace ℝ (Fin 6) | x 4 = 0 ∧ x 5 = 0} = 0 := by
  let f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 6) :=
    fun t ↦ WithLp.toLp 2 fun i : Fin 6 ↦ match i with
      | 0 => t 0 | 1 => t 1 | 2 => t 2 | 3 => t 3 | _ => 0
  have hf_iso : Isometry f := Isometry.of_dist_eq fun a b ↦ by
    simp only [EuclideanSpace.dist_eq, Fin.sum_univ_six, Fin.sum_univ_four, Real.dist_eq, sq_abs]
    congr 1; change (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 + (a 3 - b 3) ^ 2 +
      (0 - 0) ^ 2 + (0 - 0) ^ 2 = _; ring
  have hrange : Set.range f = {x : EuclideanSpace ℝ (Fin 6) | x 4 = 0 ∧ x 5 = 0} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨by rintro ⟨t, rfl⟩; exact ⟨rfl, rfl⟩, fun ⟨hx4, hx5⟩ ↦ ⟨WithLp.toLp 2 fun i : Fin 4 ↦
        match i with | 0 => x 0 | 1 => x 1 | 2 => x 2 | 3 => x 3, ?_⟩⟩
    ext i; fin_cases i <;> [rfl; rfl; rfl; rfl; exact hx4.symm; exact hx5.symm]
  rw [← hrange]
  refine hausdorff_ball_null_of_lt (by omega : 4 < 5) hf_iso fun n ↦ ?_
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 4]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) n).measure_lt_top.ne

private lemma rcGramMatrix_det_butaneTorsionRC (x : EuclideanSpace ℝ (Fin 6)) :
    (rcGramMatrix butaneTorsionRC x).det = ‖gradient (fun y ↦ butaneTorsionRC y 0) x‖ ^ 2 :=
  rcGramMatrix_det_eq_norm_gradient_sq butaneTorsionRC x

private lemma not_differentiableAt_butaneTorsion_of_neg_axis {x : EuclideanSpace ℝ (Fin 6)}
    (hx4 : x 4 < 0) (hx5 : x 5 = 0) :
    ¬ DifferentiableAt ℝ (fun y ↦ butaneTorsionRC y 0) x := by
  intro hd
  let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 6) :=
    fun v ↦ WithLp.toLp 2 fun i : Fin 6 ↦ match i with
      | 0 => x 0 | 1 => x 1 | 2 => x 2 | 3 => x 3 | 4 => v 1 | 5 => v 2
  have hψ_diff : DifferentiableAt ℝ ψ (butanePlaneProj x) := by
    have hpi : DifferentiableAt ℝ (fun (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 6) ↦ match i with
        | 0 => x 0 | 1 => x 1 | 2 => x 2 | 3 => x 3 | 4 => v 1 | 5 => v 2)
        (butanePlaneProj x) := differentiableAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact (EuclideanSpace.proj 1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))).differentiableAt
      · exact (EuclideanSpace.proj 2 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))).differentiableAt
    exact (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).symm.toContinuousLinearEquiv.differentiableAt.comp _
      hpi
  have hψ0 : ψ (butanePlaneProj x) = x := by
    ext i; fin_cases i <;> simp [ψ, butanePlaneProj_apply]
  have hcomp : (fun y ↦ butaneTorsionRC y 0) ∘ ψ = threeAtomAngle := by
    funext v; simp [butaneTorsionRC_apply, threeAtomAngle_apply, ψ]
  have hdiff3 : DifferentiableAt ℝ threeAtomAngle (butanePlaneProj x) := by
    rw [← hcomp]; exact (hψ0 ▸ hd).comp (butanePlaneProj x) hψ_diff
  exact not_differentiableAt_threeAtomAngle_of_neg_axis
    (by simpa [butanePlaneProj_apply] using hx4) (by simpa [butanePlaneProj_apply] using hx5)
    hdiff3

private lemma rcCoareaMeasure_butaneTorsionRC_pi :
    rcCoareaMeasure butaneTorsionRC (WithLp.toLp 2 ![Real.pi]) = 0 := by
  refine rcCoareaMeasure_eq_zero_of_not_differentiableAt measurable_butaneTorsionRC
    fun x hx_lvl ↦ ?_
  have hx_ang : Complex.arg ((x 4 : ℂ) + (x 5 : ℂ) * Complex.I) = Real.pi := by
    simpa [butaneTorsionRC_apply] using congr_fun (congr_arg WithLp.ofLp hx_lvl) 0
  rw [Complex.arg_eq_pi_iff] at hx_ang
  exact not_differentiableAt_butaneTorsion_of_neg_axis
    (by simpa using hx_ang.1) (by simpa using hx_ang.2)

private lemma lintegral_rcCoareaMeasure_butaneTorsionRC {ϕ : ℝ}
    (hϕ : ϕ ∈ Set.Ioo (-Real.pi) Real.pi)
    {f : EuclideanSpace ℝ (Fin 6) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(rcCoareaMeasure butaneTorsionRC (WithLp.toLp 2 ![ϕ])) =
      ∫⁻ p : EuclideanSpace ℝ (Fin 5),
        Set.indicator {q : EuclideanSpace ℝ (Fin 5) | 0 < q 4}
          (fun q ↦ ENNReal.ofReal (q 4) * f (butaneRayEmbed ϕ q)) p := by
  refine lintegral_rcCoareaMeasure_halfSpace measurable_butaneTorsionRC
    isOpen_butaneRegularSet.measurableSet
    (measurableSet_Ioi.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 4).measurable)
    (butaneRayEmbed_isometry ϕ) (fun p ↦ p 4)
    (measure_mono_null (rcLevelSet_butaneTorsionRC_diff_regularSet hϕ) hausdorff5_butane_axis_zero)
    (image_butaneRayEmbed_halfSpace hϕ) (fun p (hp : 0 < p 4) ↦ ?_) hf
  rw [rcGramMatrix_det_butaneTorsionRC,
    norm_gradient_butaneTorsion_sq (butaneRayEmbed_proj_mem hϕ hp)]
  have hsq : ((butaneRayEmbed ϕ p 4) ^ 2 + (butaneRayEmbed ϕ p 5) ^ 2) = (p 4) ^ 2 := by
    change (p 4 * Real.cos ϕ) ^ 2 + (p 4 * Real.sin ϕ) ^ 2 = (p 4) ^ 2
    linear_combination (p 4) ^ 2 * Real.cos_sq_add_sin_sq ϕ
  rw [hsq, Real.sqrt_inv, Real.sqrt_sq hp.le]

/-- Exact co-area fiber integral of `gibbsUnnormDensity β butaneConfigPotential` over every torsion
level set `ϕ ∈ (-π, π)` (`\label{subsec:butane}`, lines 739–742): the torsion potential
`butaneTorsionPotential ϕ` separates cleanly from the 5D vibrational fiber integral
`butaneFiberConst β`. -/
theorem lintegral_gibbsUnnormDensity_butaneConfigPotential_rcCoareaMeasure {β ϕ : ℝ}
    (hϕ : ϕ ∈ Set.Ioo (-Real.pi) Real.pi) :
    ∫⁻ x, gibbsUnnormDensity β butaneConfigPotential x
        ∂(rcCoareaMeasure butaneTorsionRC (WithLp.toLp 2 ![ϕ])) =
      butaneFiberConst β * ENNReal.ofReal (Real.exp (-β * butaneTorsionPotential ϕ)) := by
  rw [lintegral_rcCoareaMeasure_butaneTorsionRC hϕ
    (measurable_gibbsUnnormDensity β measurable_butaneConfigPotential)]
  let Hplus : Set (EuclideanSpace ℝ (Fin 5)) := {q | 0 < q 4}
  have hH_m : MeasurableSet Hplus :=
    measurableSet_Ioi.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 4).measurable
  let fibFn : EuclideanSpace ℝ (Fin 5) → ℝ≥0∞ :=
    Hplus.indicator fun q ↦ ENNReal.ofReal (q 4 * Real.exp (-β *
      (butaneBondTerm (q 0) + butaneBondTerm (q 1) + butaneBondTerm (q 4) +
        butaneAngleTerm (q 2) + butaneAngleTerm (q 3))))
  have hcongr : (fun p : EuclideanSpace ℝ (Fin 5) ↦
      Hplus.indicator (fun q ↦ ENNReal.ofReal (q 4) *
        gibbsUnnormDensity β butaneConfigPotential (butaneRayEmbed ϕ q)) p) =
      fun p ↦ ENNReal.ofReal (Real.exp (-β * butaneTorsionPotential ϕ)) * fibFn p := by
    funext p; by_cases hp : p ∈ Hplus
    · have hp_pos : 0 < p 4 := hp
      rw [Set.indicator_of_mem hp]; dsimp only [fibFn]
      rw [Set.indicator_of_mem hp, gibbsUnnormDensity_apply, butaneConfigPotential_apply,
        butaneRayEmbed_arg ⟨hϕ.1, hϕ.2.le⟩ hp_pos]
      have hr3 : Real.sqrt ((butaneRayEmbed ϕ p 4) ^ 2 + (butaneRayEmbed ϕ p 5) ^ 2) = p 4 := by
        change Real.sqrt ((p 4 * Real.cos ϕ) ^ 2 + (p 4 * Real.sin ϕ) ^ 2) = p 4
        rw [show (p 4 * Real.cos ϕ) ^ 2 + (p 4 * Real.sin ϕ) ^ 2 = (p 4) ^ 2 by
          linear_combination (p 4) ^ 2 * Real.cos_sq_add_sin_sq ϕ, Real.sqrt_sq hp_pos.le]
      have h0 : butaneRayEmbed ϕ p 0 = p 0 := rfl
      have h1 : butaneRayEmbed ϕ p 1 = p 1 := rfl
      have h2 : butaneRayEmbed ϕ p 2 = p 2 := rfl
      have h3 : butaneRayEmbed ϕ p 3 = p 3 := rfl
      rw [hr3, h0, h1, h2, h3, ← ENNReal.ofReal_mul hp_pos.le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      calc p 4 * Real.exp (-β * (butaneBondTerm (p 0) + butaneBondTerm (p 1) +
              butaneBondTerm (p 4) + butaneAngleTerm (p 2) + butaneAngleTerm (p 3) +
              butaneTorsionPotential ϕ))
          = p 4 * (Real.exp (-β * butaneTorsionPotential ϕ) *
              Real.exp (-β * (butaneBondTerm (p 0) + butaneBondTerm (p 1) +
                butaneBondTerm (p 4) + butaneAngleTerm (p 2) + butaneAngleTerm (p 3)))) := by
            rw [← Real.exp_add]; congr 2; ring
        _ = _ := by ring
    · simp [fibFn, hp]
  rw [lintegral_congr (congrFun hcongr),
    lintegral_const_mul _ ((measurable_butaneFiberIntegrand β).indicator hH_m), mul_comm]
  rfl

/-- Exact marginal invariant density `μ_0(ϕ)` of the united-atom butane torsion reaction coordinate
on `ϕ ∈ (-π, π)` (`\label{subsec:butane}`, line 747): a positive `β`-dependent normalization
constant times `exp(-β * butaneTorsionPotential ϕ)`. -/
theorem rcMarginalDensity_butaneConfigPotential {β ϕ : ℝ}
    (hϕ : ϕ ∈ Set.Ioo (-Real.pi) Real.pi) :
    rcMarginalDensity β butaneConfigPotential butaneTorsionRC (WithLp.toLp 2 ![ϕ]) =
      ((gibbsPartitionFun β butaneConfigPotential).toReal⁻¹ * (butaneFiberConst β).toReal) *
        Real.exp (-β * butaneTorsionPotential ϕ) :=
  rcMarginalDensity_eq_of_fiber
    (lintegral_gibbsUnnormDensity_butaneConfigPotential_rcCoareaMeasure hϕ)

/-- Exact reaction-coordinate free energy `freeEnergy` of united-atom butane on `ϕ ∈ (-π, π)`
(`\label{subsec:butane}`, lines 739–742): equals `butaneTorsionPotential ϕ` up to an explicit
`ϕ`-independent additive constant. -/
theorem freeEnergy_butaneConfigPotential {β ϕ : ℝ} (hβ : 0 < β)
    (hϕ : ϕ ∈ Set.Ioo (-Real.pi) Real.pi) :
    freeEnergy β butaneConfigPotential butaneTorsionRC (WithLp.toLp 2 ![ϕ]) =
      butaneTorsionPotential ϕ -
        (1 / β) * Real.log ((gibbsPartitionFun β butaneConfigPotential).toReal⁻¹ *
          (butaneFiberConst β).toReal) :=
  freeEnergy_eq_sub_log_of_marginal hβ (rcMarginalDensity_butaneConfigPotential hϕ)
    (gibbsPartitionFun_butaneConfigPotential_pos β)
    (gibbsPartitionFun_butaneConfigPotential_ne_top hβ)
    (butaneFiberConst_pos β) (butaneFiberConst_ne_top hβ)

/-- Exact normalized fiber reconstruction density `ν̄(x | z)` for united-atom butane
(`\label{subsec:butane}`, line 749): normalized by `(butaneFiberConst β)⁻¹`. -/
def butaneReconDensity (β : ℝ) (x : EuclideanSpace ℝ (Fin 6))
    (_z : EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  (butaneFiberConst β)⁻¹ *
    ENNReal.ofReal (Real.exp (-β *
      (butaneBondTerm (x 0) + butaneBondTerm (x 1) +
        butaneBondTerm (Real.sqrt ((x 4) ^ 2 + (x 5) ^ 2)) +
        butaneAngleTerm (x 2) + butaneAngleTerm (x 3))))

/-- Definitional unfold lemma for `butaneReconDensity`. -/
theorem butaneReconDensity_def (β : ℝ) :
    butaneReconDensity β = fun x _ ↦ (butaneFiberConst β)⁻¹ *
      ENNReal.ofReal (Real.exp (-β *
        (butaneBondTerm (x 0) + butaneBondTerm (x 1) +
          butaneBondTerm (Real.sqrt ((x 4) ^ 2 + (x 5) ^ 2)) +
          butaneAngleTerm (x 2) + butaneAngleTerm (x 3)))) := by rfl

/-- Pointwise evaluation of `butaneReconDensity`. -/
@[simp, grind =]
theorem butaneReconDensity_apply (β : ℝ) (x : EuclideanSpace ℝ (Fin 6))
    (z : EuclideanSpace ℝ (Fin 1)) :
    butaneReconDensity β x z = (butaneFiberConst β)⁻¹ *
      ENNReal.ofReal (Real.exp (-β *
        (butaneBondTerm (x 0) + butaneBondTerm (x 1) +
          butaneBondTerm (Real.sqrt ((x 4) ^ 2 + (x 5) ^ 2)) +
          butaneAngleTerm (x 2) + butaneAngleTerm (x 3)))) := by rfl

/-- Exact coarse unnormalized macroscopic target `μ̄_0(z) = butaneFiberConst β * exp(-β A(z_0))`
for united-atom butane (`\label{subsec:butane}`, line 747). -/
def butaneCoarseTarget (β : ℝ) (z : EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  butaneFiberConst β * ENNReal.ofReal (Real.exp (-β * butaneTorsionPotential (z 0)))

/-- Definitional unfold lemma for `butaneCoarseTarget`. -/
theorem butaneCoarseTarget_def (β : ℝ) :
    butaneCoarseTarget β = fun z ↦
      butaneFiberConst β * ENNReal.ofReal (Real.exp (-β * butaneTorsionPotential (z 0))) := by rfl

/-- Pointwise evaluation of `butaneCoarseTarget`. -/
@[simp, grind =]
theorem butaneCoarseTarget_apply (β : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    butaneCoarseTarget β z =
      butaneFiberConst β * ENNReal.ofReal (Real.exp (-β * butaneTorsionPotential (z 0))) := by rfl

private lemma measurable_uncurry_butaneReconDensity (β : ℝ) :
    Measurable (Function.uncurry (butaneReconDensity β)) := by
  have hc (i : Fin 6) : Measurable fun p : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 1) ↦
      p.1 i := (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable.comp measurable_fst
  have hr3 : Measurable fun p : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 1) ↦
      Real.sqrt ((p.1 4) ^ 2 + (p.1 5) ^ 2) :=
    (((hc 4).pow_const 2).add ((hc 5).pow_const 2)).sqrt
  have hsum : Measurable fun p : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 1) ↦
      butaneBondTerm (p.1 0) + butaneBondTerm (p.1 1) +
        butaneBondTerm (Real.sqrt ((p.1 4) ^ 2 + (p.1 5) ^ 2)) +
        butaneAngleTerm (p.1 2) + butaneAngleTerm (p.1 3) :=
    ((((measurable_butaneBondTerm_comp (hc 0)).add (measurable_butaneBondTerm_comp (hc 1))).add
      (measurable_butaneBondTerm_comp hr3)).add (measurable_butaneAngleTerm_comp (hc 2))).add
      (measurable_butaneAngleTerm_comp (hc 3))
  exact measurable_const.mul ((hsum.const_mul (-β)).exp.ennreal_ofReal)

private lemma butaneReconDensity_pos {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin 6))
    (z : EuclideanSpace ℝ (Fin 1)) : 0 < butaneReconDensity β x z := by
  rw [butaneReconDensity_apply]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (butaneFiberConst_ne_top hβ))
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

private lemma butaneReconDensity_ne_top (β : ℝ) (x : EuclideanSpace ℝ (Fin 6))
    (z : EuclideanSpace ℝ (Fin 1)) : butaneReconDensity β x z ≠ ⊤ := by
  rw [butaneReconDensity_apply]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (butaneFiberConst_pos β).ne')
    ENNReal.ofReal_ne_top

private lemma lintegral_butaneReconDensity_le_one {β : ℝ} (hβ : 0 < β)
    (z : EuclideanSpace ℝ (Fin 1)) :
    ∫⁻ x', butaneReconDensity β x' z ∂(rcCoareaMeasure butaneTorsionRC z) ≤ 1 := by
  have hz_eq : z = WithLp.toLp 2 ![z 0] := by ext i; fin_cases i; simp
  by_cases hz_mem : z 0 ∈ Set.Ioc (-Real.pi) Real.pi
  · rcases lt_or_eq_of_le hz_mem.2 with hz_lt | hz_pi
    · have hH_m : MeasurableSet {q : EuclideanSpace ℝ (Fin 5) | 0 < q 4} :=
        measurableSet_Ioi.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 4).measurable
      refine lintegral_recon_le_one_of_halfSpace (butaneFiberConst_pos β)
        (butaneFiberConst_ne_top hβ) ((measurable_butaneFiberIntegrand β).indicator hH_m)
        rfl (by
          rw [hz_eq]
          exact lintegral_rcCoareaMeasure_butaneTorsionRC ⟨hz_mem.1, hz_lt⟩
            (measurable_uncurry_butaneReconDensity β).of_uncurry_right)
        fun p hp ↦ ?_
      have hp_pos : 0 < p 4 := hp
      rw [butaneReconDensity_apply]
      have hr3 : Real.sqrt ((butaneRayEmbed (z 0) p 4) ^ 2 +
          (butaneRayEmbed (z 0) p 5) ^ 2) = p 4 := by
        change Real.sqrt ((p 4 * Real.cos (z 0)) ^ 2 + (p 4 * Real.sin (z 0)) ^ 2) = p 4
        rw [show (p 4 * Real.cos (z 0)) ^ 2 + (p 4 * Real.sin (z 0)) ^ 2 = (p 4) ^ 2 by
          linear_combination (p 4) ^ 2 * Real.cos_sq_add_sin_sq (z 0), Real.sqrt_sq hp_pos.le]
      have h0 : butaneRayEmbed (z 0) p 0 = p 0 := rfl
      have h1 : butaneRayEmbed (z 0) p 1 = p 1 := rfl
      have h2 : butaneRayEmbed (z 0) p 2 = p 2 := rfl
      have h3 : butaneRayEmbed (z 0) p 3 = p 3 := rfl
      rw [hr3, h0, h1, h2, h3, ← mul_assoc, mul_comm (ENNReal.ofReal (p 4)), mul_assoc,
        ← ENNReal.ofReal_mul hp_pos.le]
    · rw [hz_eq, hz_pi, rcCoareaMeasure_butaneTorsionRC_pi, lintegral_zero_measure]
      exact zero_le_one
  · have hnot : z ∉ rcImage butaneTorsionRC := by
      rw [rcImage_butaneTorsionRC, Set.mem_ofPred_eq]; exact hz_mem
    rw [rcCoareaMeasure_eq_zero_of_notMem_rcImage hnot, lintegral_zero_measure]; exact zero_le_one

private lemma gibbsUnnormDensity_butane_eq_exact {β : ℝ} (hβ : 0 < β)
    (y : EuclideanSpace ℝ (Fin 6)) :
    gibbsUnnormDensity β butaneConfigPotential y =
      butaneCoarseTarget β (butaneTorsionRC y) * butaneReconDensity β y (butaneTorsionRC y) := by
  have htor : (butaneTorsionRC y) 0 = Complex.arg ((y 4 : ℂ) + (y 5 : ℂ) * Complex.I) := by
    rw [butaneTorsionRC_apply]; rfl
  rw [gibbsUnnormDensity_apply, butaneConfigPotential_apply, butaneCoarseTarget_apply,
    butaneReconDensity_apply, htor,
    show Real.exp (-β * (butaneBondTerm (y 0) + butaneBondTerm (y 1) +
        butaneBondTerm (Real.sqrt ((y 4) ^ 2 + (y 5) ^ 2)) +
        butaneAngleTerm (y 2) + butaneAngleTerm (y 3) +
        butaneTorsionPotential (Complex.arg ((y 4 : ℂ) + (y 5 : ℂ) * Complex.I)))) =
      Real.exp (-β * butaneTorsionPotential (Complex.arg ((y 4 : ℂ) + (y 5 : ℂ) * Complex.I))) *
        Real.exp (-β * (butaneBondTerm (y 0) + butaneBondTerm (y 1) +
          butaneBondTerm (Real.sqrt ((y 4) ^ 2 + (y 5) ^ 2)) +
          butaneAngleTerm (y 2) + butaneAngleTerm (y 3))) by
      rw [← Real.exp_add]; congr 1; ring,
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (butaneFiberConst β), mul_assoc,
    ← mul_assoc (butaneFiberConst β),
    ENNReal.mul_inv_cancel (butaneFiberConst_pos β).ne' (butaneFiberConst_ne_top hβ), one_mul]

private lemma butaneCoarseTarget_pos (β : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    0 < butaneCoarseTarget β z := by
  rw [butaneCoarseTarget_apply]
  exact ENNReal.mul_pos (butaneFiberConst_pos β).ne' (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

private lemma butaneCoarseTarget_ne_top {β : ℝ} (hβ : 0 < β) (z : EuclideanSpace ℝ (Fin 1)) :
    butaneCoarseTarget β z ≠ ⊤ := by
  rw [butaneCoarseTarget_apply]
  exact ENNReal.mul_ne_top (butaneFiberConst_ne_top hβ) ENNReal.ofReal_ne_top

/-- Exact reconstruction on united-atom butane (`\label{subsec:butane}`, Table 6, line 786):
with exact coarse target `butaneCoarseTarget β` and exact fiber `butaneReconDensity β`, the
microscopic acceptance probability `microAcceptProb` equals `1` everywhere on `ℝ^6 × ℝ^6`. -/
theorem microAcceptProb_butane_exact {β : ℝ} (hβ : 0 < β) (x x' : EuclideanSpace ℝ (Fin 6)) :
    microAcceptProb (gibbsUnnormDensity β butaneConfigPotential) butaneTorsionRC
      (butaneCoarseTarget β) (butaneReconDensity β) x x' = 1 :=
  microAcceptProb_eq_one_of_exact (gibbsUnnormDensity_butane_eq_exact hβ)
    (fun _ ↦ butaneCoarseTarget_pos β _) (fun _ ↦ butaneCoarseTarget_ne_top hβ _)
    (fun y ↦ butaneReconDensity_pos hβ y _) (fun y ↦ butaneReconDensity_ne_top β y _) x x'

/-- **Theorem 1 instantiation on united-atom butane** (`\label{subsec:butane}`): for any `0 < β`,
`0 < σSq`, and measurable coarse drift `drift` (including Euler–Maruyama Langevin proposals on
`butaneTorsionPotential` at `\beta = 10^{-2}`, `\Delta t = 5 \cdot 10^{-4}`), `microMacroKernel` is
a Markov kernel on `ℝ^6` leaving `gibbsMeasure β butaneConfigPotential` invariant and is
irreducible, general-state-space aperiodic, Harris recurrent, and Birkhoff ergodic. -/
theorem butane_microMacroKernel_convergence {β σSq : ℝ} (hβ : 0 < β) (hσ : 0 < σSq)
    {drift : ℝ → ℝ} (hdrift : Measurable drift) :
    let μ := gibbsUnnormDensity β butaneConfigPotential
    let ξ := butaneTorsionRC
    let μBar0 := butaneCoarseTarget β
    let q0 := coarseGaussianProposal σSq drift
    let νBar := butaneReconDensity β
    let K := microMacroKernel μ ξ μBar0 q0 νBar
    let πG := gibbsMeasure β butaneConfigPotential
    ∃ _ : IsMarkovKernel K,
      K.Invariant πG ∧ Kernel.IsIrreducible πG K ∧ K.IsAperiodicGeneral ∧
      K.IsHarrisRecurrent πG ∧
      (∀ {g : EuclideanSpace ℝ (Fin 6) → ℝ}, Integrable g πG → ∀ x₀,
        ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (Measure.dirac x₀) K,
          Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (ω (k + 1))) atTop
            (𝓝 (∫ x, g x ∂πG))) := by
  have hμ0_m : Measurable (butaneCoarseTarget β) := by
    change Measurable fun z : EuclideanSpace ℝ (Fin 1) ↦
      butaneFiberConst β * ENNReal.ofReal (Real.exp (-β * butaneTorsionPotential (z 0)))
    exact measurable_const.mul (((measurable_butaneTorsionPotential.comp
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable).const_mul (-β)).exp.ennreal_ofReal)
  exact microMacroKernel_convergence_of_bounds
    (measurable_gibbsUnnormDensity β measurable_butaneConfigPotential)
    (gibbsUnnormDensity_pos β butaneConfigPotential)
    (gibbsUnnormDensity_ne_top β butaneConfigPotential)
    (gibbsPartitionFun_butaneConfigPotential_pos β)
    (gibbsPartitionFun_butaneConfigPotential_ne_top hβ)
    isRegularReactionCoord_butaneTorsionRC hμ0_m
    (fun z _ ↦ butaneCoarseTarget_pos β z) (butaneCoarseTarget_ne_top hβ)
    (measurable_uncurry_coarseGaussianProposal σSq hdrift)
    (fun _ _ _ _ ↦ coarseGaussianProposal_pos hσ drift _ _)
    (coarseGaussianProposal_ne_top σSq drift)
    (fun z ↦ (lintegral_coarseGaussianProposal_eq_one hσ drift z).le)
    (measurable_uncurry_butaneReconDensity β)
    (fun y ↦ butaneReconDensity_pos hβ y _) (fun y ↦ butaneReconDensity_ne_top β y _)
    (lintegral_butaneReconDensity_le_one hβ)

end ButaneSystem

end Papers.arxiv_2002_09324
