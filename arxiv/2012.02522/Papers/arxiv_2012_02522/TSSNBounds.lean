module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-pei Lee, "Accelerating Inexact
   Successive Quadratic Approximation for Regularized Optimization Through Manifold
   Identification", arXiv:2012.02522 (v5), https://arxiv.org/abs/2012.02522v5, DOI:
   https://doi.org/10.1007/s10107-022-01916-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothCalculus
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import PaperLib.Optimization.VariationalAnalysis.ManifoldIdentification
public import Papers.arxiv_2012_02522.SubproblemMinimization

import PaperLib.Optimization.FirstOrder.SemismoothNewton
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Manifold Newton Bounds, Lemma 4 (`lemma:qt`), and Lemma 5 (`lemma:yt`)

Formalization of the Stage-2 manifold Newton definitions, active-manifold stationarity, convexity
and gradient lower bounds under manifold sharpness, the quadratic-approximation / locally Lipschitz
Hessian equivalence (`eq:semismoothp`), Lemma 4 (`lemma:qt`), and Lemma 5 (`lemma:yt`, Parts 1 and
2) of Ching-pei Lee (`arXiv:2012.02522v5`, `vmmanifold-arxiv.tex`),
proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_02522

open Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### Section 1: Manifold Newton Definitions -/

section ManifoldNewtonDefs

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Positive semidefiniteness of the Clarke generalized Hessian on `U` (Eq. (27)). -/
def IsGeneralizedHessianPSD (gφ : Y → Y) (U : Set Y) : Prop :=
  ∀ y ∈ U, ∀ B ∈ VariationalAnalysis.clarkeJacobian gφ y,
    B.toLinearMap.IsSymmetric ∧ ∀ v : Y, 0 ≤ ⟪v, B v⟫_ℝ

/-- Logical characterization of `IsGeneralizedHessianPSD`. -/
@[grind =] theorem isGeneralizedHessianPSD_iff {gφ : Y → Y} {U : Set Y} :
    IsGeneralizedHessianPSD gφ U ↔ ∀ y ∈ U, ∀ B ∈ VariationalAnalysis.clarkeJacobian gφ y,
      B.toLinearMap.IsSymmetric ∧ ∀ v : Y, 0 ≤ ⟪v, B v⟫_ℝ := Iff.rfl

/-- Damped Newton operator `H_t = B_t + μ_t I` with `μ_t = c ‖g‖^ρ` (Eq. (25)). -/
def newtonOp (B : Y →L[ℝ] Y) (c ρ : ℝ) (g : Y) : Y →L[ℝ] Y :=
  B + (c * ‖g‖ ^ ρ) • ContinuousLinearMap.id ℝ Y

/-- Defining formula for `newtonOp`. -/
theorem newtonOp_def (B : Y →L[ℝ] Y) (c ρ : ℝ) (g : Y) :
    newtonOp B c ρ g = B + (c * ‖g‖ ^ ρ) • ContinuousLinearMap.id ℝ Y := (rfl)

/-- Pointwise evaluation of `newtonOp`. -/
@[simp, grind =] theorem newtonOp_apply (B : Y →L[ℝ] Y) (c ρ : ℝ) (g v : Y) :
    newtonOp B c ρ g v = B v + (c * ‖g‖ ^ ρ) • v := (rfl)

/-- Coercivity `μ ‖v‖^2 ≤ ⟪H v, v⟫` of `newtonOp B c ρ g` when `B ⪰ 0` (Eq. (30)). -/
theorem newtonOp_coercive {B : Y →L[ℝ] Y} (hB : ∀ v : Y, 0 ≤ ⟪v, B v⟫_ℝ) (c ρ : ℝ) (g v : Y) :
    (c * ‖g‖ ^ ρ) * ‖v‖ ^ 2 ≤ ⟪newtonOp B c ρ g v, v⟫_ℝ := by
  rw [newtonOp_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, real_inner_comm v (B v)]; linarith [hB v]

/-- Truncated semismooth Newton (TSSN) residual stopping criterion (Eq. (26)). -/
def SatisfiesTSSNStop (B : Y →L[ℝ] Y) (c ρ : ℝ) (g q : Y) : Prop :=
  ‖newtonOp B c ρ g q + g‖ ≤ (1 / 10 : ℝ) * min ‖g‖ (‖g‖ ^ (1 + ρ))

/-- Logical characterization of `SatisfiesTSSNStop`. -/
@[simp, grind =] theorem satisfiesTSSNStop_iff {B : Y →L[ℝ] Y} {c ρ : ℝ} {g q : Y} :
    SatisfiesTSSNStop B c ρ g q ↔
      ‖newtonOp B c ρ g q + g‖ ≤ (1 / 10 : ℝ) * min ‖g‖ (‖g‖ ^ (1 + ρ)) := Iff.rfl

/-- Residual upper bound `‖H q + g‖ ≤ 0.1 ‖g‖^(1 + ρ)` from `SatisfiesTSSNStop` (Eq. (29)). -/
theorem SatisfiesTSSNStop.norm_residual_le_rpow {B : Y →L[ℝ] Y} {c ρ : ℝ} {g q : Y}
    (h : SatisfiesTSSNStop B c ρ g q) : ‖newtonOp B c ρ g q + g‖ ≤ (1 / 10 : ℝ) * ‖g‖ ^ (1 + ρ) :=
  h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))

/-- Local manifold sharpness on `U` (Eq. (28)), with `Fφ yStar ≤ Fφ y` guarding real powers. -/
def SatisfiesManifoldSharpness (Fφ : Y → ℝ) (yStar : Y) (U : Set Y) (ζ θHat : ℝ) : Prop :=
  0 < ζ ∧ 0 < θHat ∧ θHat ≤ 1 / 2 ∧
    ∀ y ∈ U, Fφ yStar ≤ Fφ y ∧ ζ ^ θHat * ‖y - yStar‖ ≤ (Fφ y - Fφ yStar) ^ θHat

omit [InnerProductSpace ℝ Y] in
/-- Logical characterization of `SatisfiesManifoldSharpness`. -/
@[grind =] theorem satisfiesManifoldSharpness_iff {Fφ : Y → ℝ} {yStar : Y} {U : Set Y}
    {ζ θHat : ℝ} : SatisfiesManifoldSharpness Fφ yStar U ζ θHat ↔ 0 < ζ ∧ 0 < θHat ∧
      θHat ≤ 1 / 2 ∧ ∀ y ∈ U, Fφ yStar ≤ Fφ y ∧ ζ ^ θHat * ‖y - yStar‖ ≤ (Fφ y - Fφ yStar) ^ θHat :=
  Iff.rfl

end ManifoldNewtonDefs

/-! ### Section 2: Manifold Stationarity, Convexity, and Gradient Lower Bound -/

section ManifoldConvexityAndSharpness

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Stationarity on the active manifold (Sec. 4.2, lines 2215-2216): `0 ∈ ∂F(xStar)` and partial
smoothness along `M` with local parameterization `φ` (`φ yStar = xStar`) imply `gφ yStar = 0`. -/
theorem manifoldGrad_eq_zero_of_stationary
    {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {M : Set E} {xStar : E}
    {φ : Y → E} {yStar : Y} {gφ : Y → Y}
    (hstat : (0 : E) ∈ compositeSubdiff grad ψ xStar)
    (hf : HasFDerivAt f (innerSL ℝ (grad xStar)) xStar)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M xStar) (hφ_eq : φ yStar = xStar)
    (hφ_M : ∀ᶠ y in 𝓝 yStar, φ y ∈ M) (hφ_diff : DifferentiableAt ℝ φ yStar)
    (hgφ : HasFDerivAt (fun y ↦ TauCeti.compositeObj f ψ (φ y)) (innerSL ℝ (gφ yStar)) yStar) :
    gφ yStar = 0 := by
  obtain ⟨W, hW_open, hxW, _, _, g, _, hψg⟩ := hps.exists_isEmbeddedSubmanifold_and_contDiffOn
  let Fg : Y → ℝ := fun y ↦ f (φ y) + g (φ y)
  have hφ_MW : ∀ᶠ y in 𝓝 yStar, φ y ∈ M ∩ W :=
    hφ_M.and (hφ_diff.continuousAt.preimage_mem_nhds (hφ_eq.symm ▸ hW_open.mem_nhds hxW))
  have hfg_deriv : HasFDerivAt Fg (innerSL ℝ (gφ yStar)) yStar := hgφ.congr_of_eventuallyEq <|
    hφ_MW.mono fun y hy ↦ by
      simp only [Fg, TauCeti.compositeObj_def, hψg (φ y) hy, EReal.toReal_coe]
  have hsub_ineq : ∀ᶠ y in 𝓝 yStar,
      Fg yStar + (f (φ y) - f (φ yStar) - ⟪grad xStar, φ y - xStar⟫_ℝ) ≤ Fg y :=
    hφ_MW.mono fun y hy ↦ by
      have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E)
        (zero_mem_compositeSubdiff_iff.mp hstat) (by rw [hψg (φ y) hy]; exact EReal.coe_ne_top _)
      rw [hψg xStar ⟨hps.mem, hxW⟩, hψg (φ y) hy, EReal.toReal_coe, EReal.toReal_coe,
        innerₗ_apply_apply, inner_neg_right, real_inner_comm (grad xStar) (φ y - xStar)] at hle
      dsimp only [Fg]; rw [hφ_eq]; linarith
  have hzero_inner : ∀ h : Y, 0 ≤ ⟪gφ yStar, h⟫_ℝ := fun h ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ yStar + t • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add yStar
    have hφ_l : HasDerivAt (fun t : ℝ ↦ φ (yStar + t • h)) (fderiv ℝ φ yStar h) 0 :=
      (by simpa using hφ_diff.hasFDerivAt :
        HasFDerivAt φ (fderiv ℝ φ yStar) (yStar + (0 : ℝ) • h)).comp_hasDerivAt 0 hline
    have hf_l := (by simpa [hφ_eq] using hf :
      HasFDerivAt f (innerSL ℝ (grad xStar)) (φ (yStar + (0 : ℝ) • h))).comp_hasDerivAt 0 hφ_l
    have hr : HasDerivAt (fun t : ℝ ↦ Fg yStar + (f (φ (yStar + t • h)) - f (φ yStar) -
        ⟪grad xStar, φ (yStar + t • h) - xStar⟫_ℝ)) 0 0 := by
      simpa [sub_self, hφ_eq] using ((hf_l.sub_const (f (φ yStar))).sub
        (HasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) (grad xStar))
          (hφ_l.sub_const xStar))).const_add (Fg yStar)
    have hδ_d := ((by simpa using hfg_deriv :
      HasFDerivAt Fg (innerSL ℝ (gφ yStar)) (yStar + (0 : ℝ) • h)).comp_hasDerivAt 0 hline).sub hr
    rw [sub_zero] at hδ_d
    have hline_c : Tendsto (fun t : ℝ ↦ yStar + t • h) (𝓝[>] (0 : ℝ)) (𝓝 yStar) := by
      simpa using (tendsto_const_nhds (x := yStar)).add
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi (0 : ℝ)))).smul_const h)
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hδ_d).mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht)) ?_
    filter_upwards [self_mem_nhdsWithin, hline_c.eventually hsub_ineq] with t ht0 ht_le
    rw [slope_def_field]; rw [hφ_eq] at ht_le
    simpa [hφ_eq] using div_nonneg (sub_nonneg.2 ht_le) ht0.le
  have hneg := hzero_inner (-gφ yStar); rw [inner_neg_right, real_inner_self_eq_norm_sq] at hneg
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (gφ yStar)])

/-- PSD Clarke generalized Hessian on convex open `U` (Eq. (27)) implies `ConvexOn ℝ U Fφ`. -/
theorem convexOn_of_isGeneralizedHessianPSD [FiniteDimensional ℝ Y]
    {Fφ : Y → ℝ} {gφ : Y → Y} {U : Set Y} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hF : ∀ y ∈ U, HasFDerivAt Fφ (innerSL ℝ (gφ y)) y)
    (hg_lip : ∀ y ∈ U, ∃ (K : ℝ≥0) (V : Set Y), V ∈ 𝓝 y ∧ LipschitzOnWith K gφ V)
    (hpsd : IsGeneralizedHessianPSD gφ U) : ConvexOn ℝ U Fφ := by
  have hg_cont : ∀ y ∈ U, ContinuousAt gφ y := fun y hy ↦
    let ⟨_, _, hV, hlip⟩ := hg_lip y hy; hlip.continuousOn.continuousAt hV
  have hF_lip : ∀ y ∈ U, VariationalAnalysis.IsLocallyLipschitzAt Fφ y := fun y hy ↦ by
    obtain ⟨K, _, hV, hlip⟩ := (hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (eventually_of_mem (hU_open.mem_nhds hy) hF)
      ((innerSL ℝ).continuous.continuousAt.comp (hg_cont y hy))).exists_lipschitzOnWith
    exact ⟨K, K.2, _, hV, fun a ha b hb ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.1 hlip) a ha b hb⟩
  have hsub : ∀ y ∈ U, VariationalAnalysis.clarkeGradSubdiff Fφ y = {gφ y} := fun y hy ↦
    HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt
      (eventually_of_mem (hU_open.mem_nhds hy) hF) (hg_cont y hy)
  refine (by simp [strongConvexOn_iff_convex] : StrongConvexOn U 0 Fφ → _) <|
    (VariationalAnalysis.strongConvexOn_iff_monotone_clarkeGradSubdiff hU_open hU_conv hF_lip).2
      fun x hx y hy gx hgx gy hgy ↦ by
        rw [hsub x hx, mem_singleton_iff] at hgx; rw [hsub y hy, mem_singleton_iff] at hgy
        subst hgx hgy; simp only [zero_mul]
        rcases eq_or_ne y x with rfl | hyx
        · simp
        · let d : Y := x - y; let h : Y → ℝ := fun z ↦ ⟪d, gφ z⟫_ℝ
          obtain ⟨z, hz_seg, w, hw, hmv⟩ :=
            VariationalAnalysis.exists_mem_openSegment_inner_clarkeGradSubdiff_eq (f := h) hyx
              fun z hz ↦ by
                obtain ⟨K, V, hV, hlip⟩ := hg_lip z (hU_conv.segment_subset hy hx hz)
                refine ⟨‖d‖ * K, by positivity, V, hV, fun a ha b hb ↦ ?_⟩
                change |⟪d, gφ a⟫_ℝ - ⟪d, gφ b⟫_ℝ| ≤ (‖d‖ * (K : ℝ)) * ‖a - b‖
                rw [← inner_sub_right]
                exact (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left (by
                  simpa [dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.1 hlip) a ha b hb)
                  (norm_nonneg _)).trans_eq (by ring)
          have hzU := hU_conv.openSegment_subset hy hx hz_seg
          obtain ⟨_, V, hV, hlip⟩ := hg_lip z hzU
          rw [show h = (innerSL ℝ d) ∘ gφ from rfl,
            VariationalAnalysis.clarkeGradSubdiff_comp_eq_of_hasStrictFDerivAt hV hlip
              (innerSL ℝ d).hasStrictFDerivAt] at hw
          obtain ⟨M, hM, rfl⟩ := hw
          rw [show gradient (innerSL ℝ d) (gφ z) = d by
            rw [gradient, (innerSL ℝ d).hasFDerivAt.fderiv,
              show innerSL ℝ d = InnerProductSpace.toDual ℝ Y d by ext v; simp,
              LinearIsometryEquiv.symm_apply_apply]] at hmv
          calc (0 : ℝ) ≤ ⟪d, M d⟫_ℝ := (hpsd z hzU M hM).2 d
            _ = ⟪M.adjoint d, d⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left M d d).symm
            _ = ⟪gφ x - gφ y, d⟫_ℝ := by rw [← hmv, real_inner_comm]; simp [h, inner_sub_right]

/-- Convex gradient lower bound from manifold sharpness (Eq. (36)):
`ζ * ‖y - yStar‖ ^ ((1 - θHat) / θHat) ≤ ‖gφ y‖` for all `y ∈ U`. -/
theorem norm_grad_ge_of_sharpness
    {Fφ : Y → ℝ} {gφ : Y → Y} {yStar : Y} {U : Set Y} {ζ θHat : ℝ}
    (hyStar : yStar ∈ U) (hconv : ConvexOn ℝ U Fφ)
    (hF : ∀ y ∈ U, HasFDerivAt Fφ (innerSL ℝ (gφ y)) y)
    (hsharp : SatisfiesManifoldSharpness Fφ yStar U ζ θHat) :
    ∀ y ∈ U, ζ * ‖y - yStar‖ ^ ((1 - θHat) / θHat) ≤ ‖gφ y‖ := by
  obtain ⟨hζ, hθ0, hθhalf, hsh⟩ := hsharp; intro y hy
  rcases eq_or_ne y yStar with rfl | hne
  · rw [sub_self, norm_zero, Real.zero_rpow (div_pos (by linarith) hθ0).ne', mul_zero]
    exact norm_nonneg _
  · have hdist : 0 < ‖y - yStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have htan : Fφ y - Fφ yStar ≤ ⟪gφ y, y - yStar⟫_ℝ := by
      have hline : HasDerivAt (fun t : ℝ ↦ y + t • (yStar - y)) (yStar - y) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (yStar - y)).const_add y
      have hlim_le : ⟪gφ y, yStar - y⟫_ℝ ≤ Fφ yStar - Fφ y := le_of_tendsto
        ((hasDerivAt_iff_tendsto_slope.1 ((by simpa using hF y hy :
          HasFDerivAt Fφ (innerSL ℝ (gφ y)) (y + (0 : ℝ) • (yStar - y))).comp_hasDerivAt 0
            hline)).mono_left (nhdsWithin_mono 0 (s := Ioi 0) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht))
        (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
            rw [slope_def_field, Function.comp_apply, Function.comp_apply, zero_smul, add_zero,
              sub_zero, div_le_iff₀ ht.1]
            have hc := hconv.2 hy hyStar (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
            rw [show (1 - t) • y + t • yStar = y + t • (yStar - y) by
              rw [sub_smul, one_smul, smul_sub]; abel, smul_eq_mul, smul_eq_mul] at hc; linarith)
      rw [← neg_sub y yStar, inner_neg_right] at hlim_le; linarith
    obtain ⟨hF_ge, hsh_y⟩ := hsh y hy
    have hpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_pos_of_pos hζ _).le hdist.le)
      hsh_y (div_nonneg zero_le_one hθ0.le)
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hζ _).le hdist.le, ← Real.rpow_mul hζ.le,
      ← Real.rpow_mul (sub_nonneg.2 hF_ge), mul_one_div_cancel hθ0.ne',
      Real.rpow_one, Real.rpow_one] at hpow
    have hmul := hpow.trans (htan.trans (real_inner_le_norm _ _))
    rw [show 1 / θHat = (1 - θHat) / θHat + 1 by field_simp [hθ0.ne']; ring,
      Real.rpow_add hdist, Real.rpow_one, ← mul_assoc] at hmul
    exact le_of_mul_le_mul_right hmul hdist

end ManifoldConvexityAndSharpness

/-! ### Section 3: Lemma 4 (TSSN Step Error and Norm Bounds) -/

section Lemma4

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- **Lemma 4 (intermediate error bound, Eq. (31))**: under strong semismoothness at `yStar` and
PSD generalized Hessian on `U ∈ 𝓝 yStar`, `‖y + q - yStar‖` obeys Eq. (31) for `gφ y ≠ 0`. -/
theorem tssn_step_error_bound
    {gφ : Y → Y} {yStar : Y} {U : Set Y} {c ρ : ℝ} (hg0 : gφ yStar = 0)
    (hss : Optimization.IsStronglySemismoothWrtAt gφ (VariationalAnalysis.clarkeJacobian gφ) yStar)
    (hpsd : IsGeneralizedHessianPSD gφ U) (hU : U ∈ 𝓝 yStar) (hc : 0 < c) :
    ∃ C_s ≥ (0 : ℝ), ∃ U' ⊆ U, IsOpen U' ∧ yStar ∈ U' ∧
      ∀ y ∈ U', gφ y ≠ 0 → ∀ B ∈ VariationalAnalysis.clarkeJacobian gφ y, ∀ q : Y,
        SatisfiesTSSNStop B c ρ (gφ y) q →
        ‖y + q - yStar‖ ≤ ‖y - yStar‖ + (c * ‖gφ y‖ ^ ρ)⁻¹ * (C_s * ‖y - yStar‖ ^ 2) +
          (1 / 10 : ℝ) * (c * ‖gφ y‖ ^ ρ)⁻¹ * ‖gφ y‖ ^ (1 + ρ) := by
  obtain ⟨_, _, _, C_s, hCs, hquad⟩ := hss
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hquad
  refine ⟨C_s, hCs, Metric.ball yStar (min r₁ r₂),
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁, Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min hr₁ hr₂), fun y hy hgne B hB q hstop ↦ ?_⟩
  have hyU := hball₁ (Metric.ball_subset_ball (min_le_left _ _) hy)
  set r_ss : Y := gφ y - gφ yStar - B (y - yStar)
  have hss_y : ‖r_ss‖ ≤ C_s * ‖y - yStar‖ ^ 2 := by
    simpa [r_ss, add_sub_cancel] using hball₂ (show y - yStar ∈ Metric.ball (0 : Y) r₂ by
      rw [Metric.mem_ball, dist_zero_right]
      exact (dist_eq_norm y yStar ▸ Metric.mem_ball.1 hy).trans_le (min_le_right _ _))
      B (by simpa [add_sub_cancel] using hB)
  set μ : ℝ := c * ‖gφ y‖ ^ ρ
  have hμ : 0 < μ := mul_pos hc (Real.rpow_pos_of_pos (norm_pos_iff.2 hgne) ρ)
  set H := newtonOp B c ρ (gφ y); have hcoerc := newtonOp_coercive (hpsd y hyU B hB).2 c ρ (gφ y)
  let eH := Optimization.posDefEquiv H hμ hcoerc; set ψt : Y := H q + gφ y
  have hH_id : H (y + q - yStar) = ψt - r_ss + μ • (y - yStar) := by
    rw [show y + q - yStar = q + (y - yStar) by abel, map_add, newtonOp_apply]
    change H q + (B (y - yStar) + μ • (y - yStar)) =
      (H q + gφ y) - (gφ y - gφ yStar - B (y - yStar)) + μ • (y - yStar)
    rw [hg0, sub_zero]; abel
  calc ‖y + q - yStar‖ = ‖(eH.symm : Y →L[ℝ] Y) (H (y + q - yStar))‖ :=
        congrArg norm (eH.symm_apply_apply _).symm
    _ ≤ μ⁻¹ * (‖ψt‖ + ‖r_ss‖ + ‖μ • (y - yStar)‖) := by
        refine ((eH.symm : Y →L[ℝ] Y).le_opNorm _).trans ?_; rw [hH_id]
        exact (mul_le_mul_of_nonneg_right (Optimization.norm_posDefEquiv_symm_le H hμ hcoerc)
          (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left
            (by linarith [norm_add_le (ψt - r_ss) (μ • (y - yStar)), norm_sub_le ψt r_ss])
            (inv_nonneg.2 hμ.le))
    _ = μ⁻¹ * ‖ψt‖ + μ⁻¹ * ‖r_ss‖ + ‖y - yStar‖ := by
        rw [norm_smul, Real.norm_of_nonneg hμ.le]; field_simp [hμ.ne']
    _ ≤ μ⁻¹ * ((1 / 10 : ℝ) * ‖gφ y‖ ^ (1 + ρ)) + μ⁻¹ * (C_s * ‖y - yStar‖ ^ 2) + ‖y - yStar‖ := by
        have hψt := hstop.norm_residual_le_rpow; gcongr
    _ = ‖y - yStar‖ + μ⁻¹ * (C_s * ‖y - yStar‖ ^ 2) + (1 / 10 : ℝ) * μ⁻¹ * ‖gφ y‖ ^ (1 + ρ) := by
        ring

/-- **Lemma 4 (`lemma:qt`, Eq. (29))**: under the hypotheses of `tssn_step_error_bound`,
`‖q‖ ≤ 2 ‖y - yStar‖ + μ⁻¹ C_s ‖y - yStar‖² + 0.1 μ⁻¹ ‖gφ y‖^(1 + ρ)`. -/
theorem tssn_step_norm_bound
    {gφ : Y → Y} {yStar : Y} {U : Set Y} {c ρ : ℝ} (hg0 : gφ yStar = 0)
    (hss : Optimization.IsStronglySemismoothWrtAt gφ (VariationalAnalysis.clarkeJacobian gφ) yStar)
    (hpsd : IsGeneralizedHessianPSD gφ U) (hU : U ∈ 𝓝 yStar) (hc : 0 < c) :
    ∃ C_s ≥ (0 : ℝ), ∃ U' ⊆ U, IsOpen U' ∧ yStar ∈ U' ∧
      ∀ y ∈ U', gφ y ≠ 0 → ∀ B ∈ VariationalAnalysis.clarkeJacobian gφ y, ∀ q : Y,
        SatisfiesTSSNStop B c ρ (gφ y) q →
        ‖q‖ ≤ 2 * ‖y - yStar‖ + (c * ‖gφ y‖ ^ ρ)⁻¹ * (C_s * ‖y - yStar‖ ^ 2) +
          (1 / 10 : ℝ) * (c * ‖gφ y‖ ^ ρ)⁻¹ * ‖gφ y‖ ^ (1 + ρ) := by
  obtain ⟨C_s, hCs, U', hU'sub, hU'open, hyStar, hbd⟩ := tssn_step_error_bound hg0 hss hpsd hU hc
  refine ⟨C_s, hCs, U', hU'sub, hU'open, hyStar, fun y hy hgne B hB q hstop ↦ ?_⟩
  have htri := norm_sub_le (y + q - yStar) (y - yStar)
  rw [show (y + q - yStar) - (y - yStar) = q by abel] at htri; linarith [hbd y hy hgne B hB q hstop]

end Lemma4

/-! ### Section 4: Hessian Approximation Bridge and Lemma 5 (`lemma:yt`) -/

section Lemma5

section HessianBridge

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A locally Lipschitz Hessian `Bφ` of `gφ` on a convex set `U` yields the quadratic Taylor
approximation `‖gφ y₁ - gφ y₂ - Bφ y₂ (y₁ - y₂)‖ ≤ L_H ‖y₁ - y₂‖²` (`eq:semismoothp`). -/
theorem exists_hessian_quad_approx_of_lipschitzOnWith
    {gφ : Y → Y} {Bφ : Y → (Y →L[ℝ] Y)} {U : Set Y} {L_H : ℝ≥0}
    (hU_conv : Convex ℝ U) (hB : ∀ y ∈ U, HasFDerivAt gφ (Bφ y) y)
    (hL : LipschitzOnWith L_H Bφ U) :
    ∀ y₁ ∈ U, ∀ y₂ ∈ U, ‖gφ y₁ - gφ y₂ - Bφ y₂ (y₁ - y₂)‖ ≤ (L_H : ℝ) * ‖y₁ - y₂‖ ^ 2 := by
  intro y₁ hy₁ y₂ hy₂
  have hs_sub : segment ℝ y₂ y₁ ⊆ U := hU_conv.segment_subset hy₂ hy₁
  have hfd : ∀ z ∈ segment ℝ y₂ y₁, HasFDerivWithinAt gφ (Bφ z) (segment ℝ y₂ y₁) z :=
    fun z hz ↦ (hB z (hs_sub hz)).hasFDerivWithinAt
  have hbd : ∀ z ∈ segment ℝ y₂ y₁, ‖Bφ z - Bφ y₂‖ ≤ (L_H : ℝ) * ‖y₁ - y₂‖ := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hlip : ‖Bφ (a • y₂ + b • y₁) - Bφ y₂‖ ≤ (L_H : ℝ) * ‖a • y₂ + b • y₁ - y₂‖ := by
      simpa [dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.1 hL) (a • y₂ + b • y₁)
        (hs_sub ⟨a, b, ha, hb, hab, rfl⟩) y₂ hy₂
    have hsub : a • y₂ + b • y₁ - y₂ = b • (y₁ - y₂) := by
      calc a • y₂ + b • y₁ - y₂
          = a • y₂ + b • y₁ - (a + b) • y₂ := by rw [hab, one_smul]
        _ = b • (y₁ - y₂) := by rw [add_smul, smul_sub]; abel
    have hnorm_le : ‖a • y₂ + b • y₁ - y₂‖ ≤ ‖y₁ - y₂‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg hb]
      calc b * ‖y₁ - y₂‖ ≤ 1 * ‖y₁ - y₂‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ = ‖y₁ - y₂‖ := one_mul _
    exact hlip.trans (mul_le_mul_of_nonneg_left hnorm_le L_H.2)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (φ := Bφ y₂) hfd hbd
    (convex_segment y₂ y₁) (left_mem_segment ℝ y₂ y₁) (right_mem_segment ℝ y₂ y₁)
  exact hmvt.trans_eq (by ring)

/-- Conversely, the quadratic Taylor approximation (`eq:semismoothp`) on an open neighborhood `U` of
`yStar` implies that `Bφ` is locally Lipschitz on a smaller ball around `yStar`. -/
theorem exists_lipschitzOnWith_of_hessian_quad_approx
    {gφ : Y → Y} {Bφ : Y → (Y →L[ℝ] Y)} {U : Set Y} {yStar : Y}
    (hU_open : IsOpen U) (hyStar : yStar ∈ U)
    (hquad : ∃ C_H ≥ (0 : ℝ), ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      ‖gφ y₁ - gφ y₂ - Bφ y₂ (y₁ - y₂)‖ ≤ C_H * ‖y₁ - y₂‖ ^ 2) :
    ∃ r > (0 : ℝ), Metric.ball yStar r ⊆ U ∧
      ∃ L_H : ℝ≥0, LipschitzOnWith L_H Bφ (Metric.ball yStar r) := by
  obtain ⟨C_H, hCH, hq⟩ := hquad
  obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.1 hU_open yStar hyStar
  let r : ℝ := R / 3
  have hr : 0 < r := div_pos hR (by norm_num)
  have hballr_sub : Metric.ball yStar r ⊆ U :=
    (Metric.ball_subset_ball (show r ≤ R by dsimp only [r]; linarith)).trans hballR
  let L_H : ℝ≥0 := ⟨6 * C_H, by positivity⟩
  refine ⟨r, hr, hballr_sub, L_H, lipschitzOnWith_iff_dist_le_mul.2 fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  rcases eq_or_ne y₁ y₂ with rfl | hne
  · simp
  · rw [dist_eq_norm, dist_eq_norm]
    set d : ℝ := ‖y₁ - y₂‖
    have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have h1_lt : ‖y₁ - yStar‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy₁
    have h2_lt : ‖y₂ - yStar‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy₂
    have hd_lt : d < 2 * r := by
      have htri : ‖y₁ - y₂‖ ≤ ‖y₁ - yStar‖ + ‖y₂ - yStar‖ := by
        rw [show y₁ - y₂ = (y₁ - yStar) - (y₂ - yStar) by abel]
        exact norm_sub_le _ _
      linarith
    change ‖Bφ y₁ - Bφ y₂‖ ≤ (6 * C_H) * d
    refine (Bφ y₁ - Bφ y₂).opNorm_le_bound (by positivity) fun v ↦ ?_
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · have hv : 0 < ‖v‖ := norm_pos_iff.2 hv0
      set t : ℝ := d / ‖v‖
      have ht : 0 < t := div_pos hd hv
      set h : Y := t • v
      have hh_norm : ‖h‖ = d := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ hv.ne']
      have hy2h_U : y₂ + h ∈ U := hballR <| by
        rw [Metric.mem_ball, dist_eq_norm]
        have htri : ‖y₂ + h - yStar‖ ≤ ‖y₂ - yStar‖ + ‖h‖ := by
          rw [show y₂ + h - yStar = (y₂ - yStar) + h by abel]
          exact norm_add_le _ _
        dsimp only [r] at h2_lt hd_lt
        linarith
      have hid : (Bφ y₁ - Bφ y₂) h =
          (gφ (y₂ + h) - gφ y₂ - Bφ y₂ (y₂ + h - y₂)) -
            (gφ (y₂ + h) - gφ y₁ - Bφ y₁ (y₂ + h - y₁)) +
            (gφ y₂ - gφ y₁ - Bφ y₁ (y₂ - y₁)) := by
        rw [sub_apply, add_sub_cancel_left,
          show y₂ + h - y₁ = (y₂ - y₁) + h by abel, map_add]
        abel
      have ht1 : ‖gφ (y₂ + h) - gφ y₂ - Bφ y₂ (y₂ + h - y₂)‖ ≤ C_H * d ^ 2 := by
        simpa [add_sub_cancel_left, hh_norm] using hq (y₂ + h) hy2h_U y₂ (hballr_sub hy₂)
      have hdiff2 : ‖y₂ + h - y₁‖ ≤ 2 * d := by
        have htri : ‖y₂ + h - y₁‖ ≤ ‖y₂ - y₁‖ + ‖h‖ := by
          rw [show y₂ + h - y₁ = (y₂ - y₁) + h by abel]
          exact norm_add_le _ _
        rw [norm_sub_rev y₂ y₁, hh_norm] at htri
        linarith
      have ht2 : ‖gφ (y₂ + h) - gφ y₁ - Bφ y₁ (y₂ + h - y₁)‖ ≤ 4 * C_H * d ^ 2 := by
        have hsq : ‖y₂ + h - y₁‖ ^ 2 ≤ (2 * d) ^ 2 := by
          nlinarith [norm_nonneg (y₂ + h - y₁), hd]
        calc ‖gφ (y₂ + h) - gφ y₁ - Bφ y₁ (y₂ + h - y₁)‖
            ≤ C_H * ‖y₂ + h - y₁‖ ^ 2 := hq (y₂ + h) hy2h_U y₁ (hballr_sub hy₁)
          _ ≤ C_H * (2 * d) ^ 2 := mul_le_mul_of_nonneg_left hsq hCH
          _ = 4 * C_H * d ^ 2 := by ring
      have ht3 : ‖gφ y₂ - gφ y₁ - Bφ y₁ (y₂ - y₁)‖ ≤ C_H * d ^ 2 := by
        simpa [norm_sub_rev y₂ y₁] using hq y₂ (hballr_sub hy₂) y₁ (hballr_sub hy₁)
      have hbh : ‖(Bφ y₁ - Bφ y₂) h‖ ≤ 6 * C_H * d ^ 2 := by
        have htri1 := norm_add_le
          ((gφ (y₂ + h) - gφ y₂ - Bφ y₂ (y₂ + h - y₂)) -
            (gφ (y₂ + h) - gφ y₁ - Bφ y₁ (y₂ + h - y₁)))
          (gφ y₂ - gφ y₁ - Bφ y₁ (y₂ - y₁))
        have htri2 := norm_sub_le
          (gφ (y₂ + h) - gφ y₂ - Bφ y₂ (y₂ + h - y₂))
          (gφ (y₂ + h) - gφ y₁ - Bφ y₁ (y₂ + h - y₁))
        rw [hid]
        linarith
      have hscale : t * ‖(Bφ y₁ - Bφ y₂) v‖ ≤ t * (6 * C_H * d * ‖v‖) := by
        have hlhs : ‖(Bφ y₁ - Bφ y₂) h‖ = t * ‖(Bφ y₁ - Bφ y₂) v‖ := by
          rw [show (Bφ y₁ - Bφ y₂) h = t • (Bφ y₁ - Bφ y₂) v from map_smul _ t v,
            norm_smul, Real.norm_of_nonneg ht.le]
        have hrhs : t * (6 * C_H * d * ‖v‖) = 6 * C_H * d ^ 2 := by
          dsimp only [t]; field_simp [hv.ne']
        linarith
      exact le_of_mul_le_mul_left hscale ht

/-- Under the quadratic Taylor approximation (`eq:semismoothp`) on an open neighborhood `U` of
`yStar`, the Clarke Jacobian of `gφ` collapses to the singleton `{Bφ y}` on a ball around `yStar`.
-/
theorem clarkeJacobian_eq_singleton_of_hessian_quad_approx
    {gφ : Y → Y} {Bφ : Y → (Y →L[ℝ] Y)} {U : Set Y} {yStar : Y}
    (hU_open : IsOpen U) (hyStar : yStar ∈ U) (hB : ∀ y ∈ U, HasFDerivAt gφ (Bφ y) y)
    (hquad : ∃ C_H ≥ (0 : ℝ), ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      ‖gφ y₁ - gφ y₂ - Bφ y₂ (y₁ - y₂)‖ ≤ C_H * ‖y₁ - y₂‖ ^ 2) :
    ∃ r > (0 : ℝ), Metric.ball yStar r ⊆ U ∧
      ∀ y ∈ Metric.ball yStar r, VariationalAnalysis.clarkeJacobian gφ y = {Bφ y} := by
  obtain ⟨r, hr, hball_sub, _, hlip⟩ :=
    exists_lipschitzOnWith_of_hessian_quad_approx hU_open hyStar hquad
  refine ⟨r, hr, hball_sub, fun y hy ↦ ?_⟩
  have hB_cont : ContinuousAt Bφ y :=
    hlip.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hy)
  have hB_ev : ∀ᶠ z in 𝓝 y, HasFDerivAt gφ (Bφ z) z :=
    eventually_of_mem (hU_open.mem_nhds (hball_sub hy)) hB
  exact (hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hB_ev hB_cont).clarkeJacobian_eq_singleton

end HessianBridge

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A twice Fréchet differentiable function with positive semidefinite Hessian `Bφ` on a convex set
`U` is convex on `U`. -/
theorem convexOn_of_hessian_psd
    {Fφ : Y → ℝ} {gφ : Y → Y} {Bφ : Y → (Y →L[ℝ] Y)} {U : Set Y}
    (hU_conv : Convex ℝ U)
    (hF : ∀ y ∈ U, HasFDerivAt Fφ (innerSL ℝ (gφ y)) y)
    (hB : ∀ y ∈ U, HasFDerivAt gφ (Bφ y) y)
    (hpsd : ∀ y ∈ U, ∀ v : Y, 0 ≤ ⟪v, Bφ y v⟫_ℝ) :
    ConvexOn ℝ U Fφ := by
  refine ⟨hU_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let γ : ℝ → Y := fun t ↦ x + t • (y - x)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
    have hcomb : γ t = (1 - t) • x + t • y := by
      dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    exact hU_conv hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  let φ : ℝ → ℝ := fun t ↦ Fφ (γ t)
  let φ' : ℝ → ℝ := fun t ↦ ⟪gφ (γ t), y - x⟫_ℝ
  let φ'' : ℝ → ℝ := fun t ↦ ⟪Bφ (γ t) (y - x), y - x⟫_ℝ
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    simpa only [φ, φ', Function.comp_def, innerSL_apply_apply] using
      (hF (γ t) (hγ_mem t ht)).comp_hasDerivAt t (hγ_deriv t)
  have hφ'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht ↦ by
    have hBg : HasDerivAt (gφ ∘ γ) (Bφ (γ t) (y - x)) t :=
      (hB (γ t) (hγ_mem t ht)).comp_hasDerivAt t (hγ_deriv t)
    simpa only [φ', φ'', Function.comp_apply, inner_zero_right, zero_add] using
      HasDerivAt.inner ℝ hBg (hasDerivAt_const t (y - x))
  have hconv_line : ConvexOn ℝ (Icc (0 : ℝ) 1) φ :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (0 : ℝ) 1)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ (hφ'_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        dsimp only [φ'']
        rw [real_inner_comm]
        exact hpsd (γ t) (hγ_mem t (interior_subset ht)) (y - x))
  have hineq := hconv_line.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ha hb hab
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ]
  have hγb : γ (a • (0 : ℝ) + b • (1 : ℝ)) = a • x + b • y := by
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, γ]
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq, sub_smul, one_smul, smul_sub]; abel
  simpa only [φ, hγ0, hγ1, hγb] using hineq

/-- Direct Lemma 4 (`lemma:qt`, `eq:bd1` and `eq:q`) for a twice-differentiable manifold objective
satisfying the quadratic Taylor approximation (`eq:semismoothp`) and PSD Hessian on `U`. -/
theorem tssn_step_error_bound_of_hessian_quad_approx [FiniteDimensional ℝ Y]
    {gφ : Y → Y} {Bφ : Y → (Y →L[ℝ] Y)} {U : Set Y} {yStar : Y} {C_H c ρ : ℝ}
    (hg0 : gφ yStar = 0) (hyStar : yStar ∈ U)
    (hquad : ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      ‖gφ y₁ - gφ y₂ - Bφ y₂ (y₁ - y₂)‖ ≤ C_H * ‖y₁ - y₂‖ ^ 2)
    (hpsd : ∀ y ∈ U, ∀ v : Y, 0 ≤ ⟪v, Bφ y v⟫_ℝ) (hc : 0 < c) :
    ∀ y ∈ U, gφ y ≠ 0 → ∀ q : Y, SatisfiesTSSNStop (Bφ y) c ρ (gφ y) q →
      ‖y + q - yStar‖ ≤ ‖y - yStar‖ + (c * ‖gφ y‖ ^ ρ)⁻¹ * (C_H * ‖y - yStar‖ ^ 2) +
        (1 / 10 : ℝ) * (c * ‖gφ y‖ ^ ρ)⁻¹ * ‖gφ y‖ ^ (1 + ρ) ∧
      ‖q‖ ≤ 2 * ‖y - yStar‖ + (c * ‖gφ y‖ ^ ρ)⁻¹ * (C_H * ‖y - yStar‖ ^ 2) +
        (1 / 10 : ℝ) * (c * ‖gφ y‖ ^ ρ)⁻¹ * ‖gφ y‖ ^ (1 + ρ) := by
  intro y hy hgne q hstop
  set r_ss : Y := gφ yStar - gφ y - Bφ y (yStar - y)
  have hss_y : ‖r_ss‖ ≤ C_H * ‖y - yStar‖ ^ 2 := by
    simpa [r_ss, norm_sub_rev yStar y] using hquad yStar hyStar y hy
  set μ : ℝ := c * ‖gφ y‖ ^ ρ
  have hμ : 0 < μ := mul_pos hc (Real.rpow_pos_of_pos (norm_pos_iff.2 hgne) ρ)
  set H := newtonOp (Bφ y) c ρ (gφ y)
  have hcoerc := newtonOp_coercive (hpsd y hy) c ρ (gφ y)
  let eH := Optimization.posDefEquiv H hμ hcoerc
  set ψt : Y := H q + gφ y
  have hH_id : H (y + q - yStar) = ψt + r_ss + μ • (y - yStar) := by
    rw [show y + q - yStar = q + (y - yStar) by abel, map_add, newtonOp_apply]
    change H q + (Bφ y (y - yStar) + μ • (y - yStar)) =
      (H q + gφ y) + (gφ yStar - gφ y - Bφ y (yStar - y)) + μ • (y - yStar)
    rw [hg0, show yStar - y = -(y - yStar) by abel, map_neg]
    abel
  have herr : ‖y + q - yStar‖ ≤ ‖y - yStar‖ + μ⁻¹ * (C_H * ‖y - yStar‖ ^ 2) +
      (1 / 10 : ℝ) * μ⁻¹ * ‖gφ y‖ ^ (1 + ρ) := by
    calc ‖y + q - yStar‖ = ‖(eH.symm : Y →L[ℝ] Y) (H (y + q - yStar))‖ :=
          congrArg norm (eH.symm_apply_apply _).symm
      _ ≤ μ⁻¹ * (‖ψt‖ + ‖r_ss‖ + ‖μ • (y - yStar)‖) := by
          refine ((eH.symm : Y →L[ℝ] Y).le_opNorm _).trans ?_
          rw [hH_id]
          exact (mul_le_mul_of_nonneg_right (Optimization.norm_posDefEquiv_symm_le H hμ hcoerc)
            (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left
              (by linarith [norm_add_le (ψt + r_ss) (μ • (y - yStar)), norm_add_le ψt r_ss])
              (inv_nonneg.2 hμ.le))
      _ = μ⁻¹ * ‖ψt‖ + μ⁻¹ * ‖r_ss‖ + ‖y - yStar‖ := by
          rw [norm_smul, Real.norm_of_nonneg hμ.le]; field_simp [hμ.ne']
      _ ≤ μ⁻¹ * ((1 / 10 : ℝ) * ‖gφ y‖ ^ (1 + ρ)) + μ⁻¹ * (C_H * ‖y - yStar‖ ^ 2) +
            ‖y - yStar‖ := by
          have hψt := hstop.norm_residual_le_rpow; gcongr
      _ = ‖y - yStar‖ + μ⁻¹ * (C_H * ‖y - yStar‖ ^ 2) +
            (1 / 10 : ℝ) * μ⁻¹ * ‖gφ y‖ ^ (1 + ρ) := by
          ring
  refine ⟨herr, ?_⟩
  have htri := norm_sub_le (y + q - yStar) (y - yStar)
  rw [show (y + q - yStar) - (y - yStar) = q by abel] at htri
  linarith

private lemma norm_grad_add_step_le
    {gφ : Y → Y} {Bφ : Y → (Y →L[ℝ] Y)} {U : Set Y} {C_H c ρ : ℝ}
    (hquad : ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      ‖gφ y₁ - gφ y₂ - Bφ y₂ (y₁ - y₂)‖ ≤ C_H * ‖y₁ - y₂‖ ^ 2)
    (hc : 0 < c) {y q : Y} (hy : y ∈ U) (hyq : y + q ∈ U)
    (hstop : SatisfiesTSSNStop (Bφ y) c ρ (gφ y) q) :
    ‖gφ (y + q)‖ ≤ C_H * ‖q‖ ^ 2 + (c * ‖gφ y‖ ^ ρ) * ‖q‖ +
      (1 / 10 : ℝ) * ‖gφ y‖ ^ (1 + ρ) := by
  set μ : ℝ := c * ‖gφ y‖ ^ ρ
  have hμ_nonneg : 0 ≤ μ := mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) ρ)
  have hid : gφ (y + q) = (gφ (y + q) - gφ y - Bφ y (y + q - y)) - μ • q +
      (newtonOp (Bφ y) c ρ (gφ y) q + gφ y) := by
    rw [newtonOp_apply, add_sub_cancel_left]; abel
  have h1 : ‖gφ (y + q) - gφ y - Bφ y (y + q - y)‖ ≤ C_H * ‖q‖ ^ 2 := by
    simpa [add_sub_cancel_left] using hquad (y + q) hyq y hy
  have h2 : ‖μ • q‖ = μ * ‖q‖ := by
    rw [norm_smul, Real.norm_of_nonneg hμ_nonneg]
  have h3 : ‖newtonOp (Bφ y) c ρ (gφ y) q + gφ y‖ ≤ (1 / 10 : ℝ) * ‖gφ y‖ ^ (1 + ρ) :=
    hstop.norm_residual_le_rpow
  have htri1 := norm_add_le
    ((gφ (y + q) - gφ y - Bφ y (y + q - y)) - μ • q) (newtonOp (Bφ y) c ρ (gφ y) q + gφ y)
  have htri2 := norm_sub_le (gφ (y + q) - gφ y - Bφ y (y + q - y)) (μ • q)
  rw [hid]
  linarith

private lemma local_grad_bounds_of_sharpness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {M : Set E} {xStar : E}
    {φ : Y → E} {gφ : Y → Y} {Bφ : Y → (Y →L[ℝ] Y)} {U : Set Y} {yStar : Y}
    {C_H ζ θHat : ℝ}
    (hstat : (0 : E) ∈ compositeSubdiff grad ψ xStar)
    (hf : HasFDerivAt f (innerSL ℝ (grad xStar)) xStar)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M xStar)
    (hU_open : IsOpen U) (hyStar : yStar ∈ U) (hφ_eq : φ yStar = xStar)
    (hφ_M : ∀ y ∈ U, φ y ∈ M) (hφ_diff : DifferentiableAt ℝ φ yStar)
    (hF : ∀ y ∈ U, HasFDerivAt (fun z ↦ TauCeti.compositeObj f ψ (φ z)) (innerSL ℝ (gφ y)) y)
    (hB : ∀ y ∈ U, HasFDerivAt gφ (Bφ y) y)
    (hCH : 0 ≤ C_H)
    (hquad : ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      ‖gφ y₁ - gφ y₂ - Bφ y₂ (y₁ - y₂)‖ ≤ C_H * ‖y₁ - y₂‖ ^ 2)
    (hpsd : ∀ y ∈ U, ∀ v : Y, 0 ≤ ⟪v, Bφ y v⟫_ℝ)
    (hsharp : SatisfiesManifoldSharpness
      (fun z ↦ TauCeti.compositeObj f ψ (φ z)) yStar U ζ θHat) :
    gφ yStar = 0 ∧
    ∃ r₀ > (0 : ℝ), r₀ ≤ 1 ∧ Metric.ball yStar r₀ ⊆ U ∧
      ∃ L_K > (0 : ℝ),
        (∀ y ∈ Metric.ball yStar r₀, ζ * ‖y - yStar‖ ^ ((1 - θHat) / θHat) ≤ ‖gφ y‖) ∧
        (∀ y ∈ Metric.ball yStar r₀, ‖gφ y‖ ≤ L_K * ‖y - yStar‖) := by
  have hg0 : gφ yStar = 0 := manifoldGrad_eq_zero_of_stationary hstat hf hps hφ_eq
    (eventually_of_mem (hU_open.mem_nhds hyStar) hφ_M) hφ_diff (hF yStar hyStar)
  obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.1 hU_open yStar hyStar
  let r₀ : ℝ := min R 1
  have hr₀ : 0 < r₀ := lt_min hR zero_lt_one
  have hr₀_le : r₀ ≤ 1 := min_le_right R 1
  have hball₀ : Metric.ball yStar r₀ ⊆ U :=
    (Metric.ball_subset_ball (min_le_left R 1)).trans hballR
  have hconv₀ : ConvexOn ℝ (Metric.ball yStar r₀) (fun z ↦ TauCeti.compositeObj f ψ (φ z)) :=
    convexOn_of_hessian_psd (convex_ball yStar r₀)
      (fun y hy ↦ hF y (hball₀ hy)) (fun y hy ↦ hB y (hball₀ hy))
      (fun y hy ↦ hpsd y (hball₀ hy))
  have hsharp₀ : SatisfiesManifoldSharpness (fun z ↦ TauCeti.compositeObj f ψ (φ z))
      yStar (Metric.ball yStar r₀) ζ θHat :=
    ⟨hsharp.1, hsharp.2.1, hsharp.2.2.1, fun y hy ↦ hsharp.2.2.2 y (hball₀ hy)⟩
  have hgrad_lo : ∀ y ∈ Metric.ball yStar r₀,
      ζ * ‖y - yStar‖ ^ ((1 - θHat) / θHat) ≤ ‖gφ y‖ :=
    norm_grad_ge_of_sharpness (Metric.mem_ball_self hr₀) hconv₀
      (fun y hy ↦ hF y (hball₀ hy)) hsharp₀
  let L_K : ℝ := ‖Bφ yStar‖ + C_H * r₀ + 1
  have hLK : 0 < L_K := by positivity
  refine ⟨hg0, r₀, hr₀, hr₀_le, hball₀, L_K, hLK, hgrad_lo, fun y hy ↦ ?_⟩
  have hd_lt : ‖y - yStar‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hrem : ‖gφ y - Bφ yStar (y - yStar)‖ ≤ C_H * ‖y - yStar‖ ^ 2 := by
    simpa [hg0] using hquad y (hball₀ hy) yStar hyStar
  have htri : ‖gφ y‖ ≤ ‖gφ y - Bφ yStar (y - yStar)‖ + ‖Bφ yStar (y - yStar)‖ := by
    simpa [sub_add_cancel] using norm_add_le (gφ y - Bφ yStar (y - yStar)) (Bφ yStar (y - yStar))
  have hlin : ‖Bφ yStar (y - yStar)‖ ≤ ‖Bφ yStar‖ * ‖y - yStar‖ := (Bφ yStar).le_opNorm _
  have hsq : C_H * ‖y - yStar‖ ^ 2 ≤ (C_H * r₀) * ‖y - yStar‖ := by
    have h1 : C_H * ‖y - yStar‖ ≤ C_H * r₀ := mul_le_mul_of_nonneg_left hd_lt.le hCH
    calc C_H * ‖y - yStar‖ ^ 2 = (C_H * ‖y - yStar‖) * ‖y - yStar‖ := by ring
      _ ≤ (C_H * r₀) * ‖y - yStar‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  dsimp only [L_K]
  linarith [norm_nonneg (y - yStar)]

/-- **Lemma 5, Part 1 (`lemma:yt`, `eq:quadconv`)**: for `ρ ∈ (0, 1]` and quadratic manifold
sharpness (`θHat = 1 / 2`), a single TSSN step achieves order-`(1 + ρ)` local contraction in both
iterate distance and gradient norm. -/
theorem lemma_yt_part1 [FiniteDimensional ℝ Y]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {M : Set E} {xStar : E}
    {φ : Y → E} {gφ : Y → Y} {Bφ : Y → (Y →L[ℝ] Y)} {U : Set Y} {yStar : Y} {c ρ ζ : ℝ}
    (hstat : (0 : E) ∈ compositeSubdiff grad ψ xStar)
    (hf : HasFDerivAt f (innerSL ℝ (grad xStar)) xStar)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M xStar)
    (hU_open : IsOpen U) (hyStar : yStar ∈ U) (hφ_eq : φ yStar = xStar)
    (hφ_M : ∀ y ∈ U, φ y ∈ M) (hφ_diff : DifferentiableAt ℝ φ yStar)
    (hF : ∀ y ∈ U, HasFDerivAt (fun z ↦ TauCeti.compositeObj f ψ (φ z)) (innerSL ℝ (gφ y)) y)
    (hB : ∀ y ∈ U, HasFDerivAt gφ (Bφ y) y)
    (hquad : ∃ C_H ≥ (0 : ℝ), ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      ‖gφ y₁ - gφ y₂ - Bφ y₂ (y₁ - y₂)‖ ≤ C_H * ‖y₁ - y₂‖ ^ 2)
    (hpsd : ∀ y ∈ U, ∀ v : Y, 0 ≤ ⟪v, Bφ y v⟫_ℝ)
    (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hsharp : SatisfiesManifoldSharpness
      (fun z ↦ TauCeti.compositeObj f ψ (φ z)) yStar U ζ (1 / 2)) :
    ∃ C_d > (0 : ℝ), ∃ C_g > (0 : ℝ), ∃ U' ⊆ U, IsOpen U' ∧ yStar ∈ U' ∧
      ∀ y ∈ U', y ≠ yStar → ∀ q : Y, SatisfiesTSSNStop (Bφ y) c ρ (gφ y) q →
        y + q ∈ U ∧
        ‖y + q - yStar‖ ≤ C_d * ‖y - yStar‖ ^ (1 + ρ) ∧
        ‖gφ (y + q)‖ ≤ C_g * ‖gφ y‖ ^ (1 + ρ) := by
  obtain ⟨C_H, hCH, hq⟩ := hquad
  obtain ⟨hg0, r₀, hr₀, hr₀_le, hball₀, L_K, hLK, hgrad_lo_raw, hgrad_hi⟩ :=
    local_grad_bounds_of_sharpness hstat hf hps hU_open hyStar hφ_eq hφ_M hφ_diff hF hB hCH hq
      hpsd hsharp
  have hζ : 0 < ζ := hsharp.1
  have hgrad_lo : ∀ y ∈ Metric.ball yStar r₀, ζ * ‖y - yStar‖ ≤ ‖gφ y‖ := fun y hy ↦ by
    have h := hgrad_lo_raw y hy
    rwa [show (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  let K_q : ℝ := 2 + (c * ζ ^ ρ)⁻¹ * C_H + (1 / 10 : ℝ) * c⁻¹ * L_K
  have hKq_pos : 0 < K_q := by positivity
  let r₁ : ℝ := min (r₀ / 2) (r₀ / (2 * (K_q + 1)))
  have hr₁ : 0 < r₁ := lt_min (by positivity) (by positivity)
  have hr₁_le : r₁ ≤ r₀ := (min_le_left _ _).trans (by linarith)
  have hball₁₀ : Metric.ball yStar r₁ ⊆ Metric.ball yStar r₀ := Metric.ball_subset_ball hr₁_le
  let M_q : ℝ := K_q * ζ⁻¹
  let C_g : ℝ := C_H * M_q ^ 2 * L_K ^ (1 - ρ) + c * M_q + 1 / 10
  have hCg : 0 < C_g := by positivity
  let C_d : ℝ := ζ⁻¹ * C_g * L_K ^ (1 + ρ)
  have hCd : 0 < C_d := by positivity
  refine ⟨C_d, hCd, C_g, hCg, Metric.ball yStar r₁, hball₁₀.trans hball₀, Metric.isOpen_ball,
    Metric.mem_ball_self hr₁, fun y hy hyne q hstop ↦ ?_⟩
  have hy₀ : y ∈ Metric.ball yStar r₀ := hball₁₀ hy
  set d : ℝ := ‖y - yStar‖
  have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hyne)
  have hd_lt_r₁ : d < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hd_le_one : d ≤ 1 := hd_lt_r₁.le.trans (hr₁_le.trans hr₀_le)
  have hlo_y : ζ * d ≤ ‖gφ y‖ := hgrad_lo y hy₀
  have hhi_y : ‖gφ y‖ ≤ L_K * d := hgrad_hi y hy₀
  have hg_pos : 0 < ‖gφ y‖ := lt_of_lt_of_le (mul_pos hζ hd) hlo_y
  have hg_ne : gφ y ≠ 0 := norm_pos_iff.1 hg_pos
  have hq_raw := (tssn_step_error_bound_of_hessian_quad_approx hg0 hyStar hq hpsd hc y
    (hball₀ hy₀) hg_ne q hstop).2
  have hq_bd : ‖q‖ ≤ K_q * d := by
    have hpow_lo : (ζ * d) ^ ρ ≤ ‖gφ y‖ ^ ρ :=
      Real.rpow_le_rpow (mul_pos hζ hd).le hlo_y hρ0.le
    have hinv_le : (c * ‖gφ y‖ ^ ρ)⁻¹ ≤ (c * (ζ * d) ^ ρ)⁻¹ :=
      inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos (mul_pos hζ hd) ρ))
        (mul_le_mul_of_nonneg_left hpow_lo hc.le)
    have hterm2 : (c * ‖gφ y‖ ^ ρ)⁻¹ * (C_H * d ^ 2) ≤ (c * ζ ^ ρ)⁻¹ * C_H * d := by
      have hdiv : d ^ 2 / d ^ ρ ≤ d := by
        rw [← Real.rpow_two d, ← Real.rpow_sub hd 2 ρ]
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hd hd_le_one (show (1 : ℝ) ≤ 2 - ρ by linarith)
      calc (c * ‖gφ y‖ ^ ρ)⁻¹ * (C_H * d ^ 2)
          ≤ (c * (ζ * d) ^ ρ)⁻¹ * (C_H * d ^ 2) :=
            mul_le_mul_of_nonneg_right hinv_le (mul_nonneg hCH (sq_nonneg d))
        _ = (c * ζ ^ ρ)⁻¹ * C_H * (d ^ 2 / d ^ ρ) := by
            rw [Real.mul_rpow hζ.le hd.le]; ring
        _ ≤ (c * ζ ^ ρ)⁻¹ * C_H * d := mul_le_mul_of_nonneg_left hdiv (by positivity)
    have hterm3 : (1 / 10 : ℝ) * (c * ‖gφ y‖ ^ ρ)⁻¹ * ‖gφ y‖ ^ (1 + ρ) ≤
        (1 / 10 : ℝ) * c⁻¹ * L_K * d := by
      have hsimp : (c * ‖gφ y‖ ^ ρ)⁻¹ * ‖gφ y‖ ^ (1 + ρ) = c⁻¹ * ‖gφ y‖ := by
        rw [Real.rpow_add hg_pos 1 ρ, Real.rpow_one]
        have hgr : ‖gφ y‖ ^ ρ ≠ 0 := (Real.rpow_pos_of_pos hg_pos ρ).ne'
        field_simp [hc.ne', hgr]
      rw [mul_assoc, hsimp]
      have h1 : c⁻¹ * ‖gφ y‖ ≤ c⁻¹ * (L_K * d) :=
        mul_le_mul_of_nonneg_left hhi_y (inv_nonneg.2 hc.le)
      linarith
    dsimp only [K_q]
    linarith
  have hyq_ball₀ : y + q ∈ Metric.ball yStar r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖y + q - yStar‖ ≤ d + ‖q‖ := by
      rw [show y + q - yStar = (y - yStar) + q by abel]
      exact norm_add_le _ _
    have h1 : d < r₀ / 2 := hd_lt_r₁.trans_le (min_le_left _ _)
    have h2 : ‖q‖ ≤ r₀ / 2 := by
      have hKq_div : K_q * (r₀ / (2 * (K_q + 1))) ≤ r₀ / 2 := by
        rw [show K_q * (r₀ / (2 * (K_q + 1))) = (K_q / (K_q + 1)) * (r₀ / 2) by field_simp]
        calc (K_q / (K_q + 1)) * (r₀ / 2) ≤ 1 * (r₀ / 2) :=
              mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).2 (by linarith))
                (by positivity)
          _ = r₀ / 2 := one_mul _
      exact hq_bd.trans ((mul_le_mul_of_nonneg_left
        (hd_lt_r₁.le.trans (min_le_right _ _)) hKq_pos.le).trans hKq_div)
    linarith
  have hyq_U : y + q ∈ U := hball₀ hyq_ball₀
  have hgrad_step : ‖gφ (y + q)‖ ≤ C_g * ‖gφ y‖ ^ (1 + ρ) := by
    have hstep := norm_grad_add_step_le hq hc (hball₀ hy₀) hyq_U hstop
    have hq_g : ‖q‖ ≤ M_q * ‖gφ y‖ := by
      have hd_g : d ≤ ζ⁻¹ * ‖gφ y‖ := by
        have := mul_le_mul_of_nonneg_left hlo_y (inv_nonneg.2 hζ.le)
        rwa [inv_mul_cancel_left₀ hζ.ne'] at this
      exact hq_bd.trans ((mul_le_mul_of_nonneg_left hd_g hKq_pos.le).trans_eq (by
        dsimp only [M_q]; ring))
    have hg_le_LK : ‖gφ y‖ ≤ L_K := hhi_y.trans (by nlinarith)
    have hpow_g2 : ‖gφ y‖ ^ 2 ≤ L_K ^ (1 - ρ) * ‖gφ y‖ ^ (1 + ρ) := by
      have heq : ‖gφ y‖ ^ 2 = ‖gφ y‖ ^ (1 - ρ) * ‖gφ y‖ ^ (1 + ρ) := by
        rw [← Real.rpow_two, ← Real.rpow_add hg_pos]
        congr 1; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hg_pos.le hg_le_LK (by linarith))
        (Real.rpow_nonneg hg_pos.le _)
    have ht1 : C_H * ‖q‖ ^ 2 ≤ (C_H * M_q ^ 2 * L_K ^ (1 - ρ)) * ‖gφ y‖ ^ (1 + ρ) := by
      have hq2 : ‖q‖ ^ 2 ≤ M_q ^ 2 * ‖gφ y‖ ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg q) hq_g
        nlinarith [sq_nonneg ‖q‖, sq_nonneg (M_q * ‖gφ y‖)]
      calc C_H * ‖q‖ ^ 2 ≤ C_H * (M_q ^ 2 * ‖gφ y‖ ^ 2) := mul_le_mul_of_nonneg_left hq2 hCH
        _ = (C_H * M_q ^ 2) * ‖gφ y‖ ^ 2 := by ring
        _ ≤ (C_H * M_q ^ 2) * (L_K ^ (1 - ρ) * ‖gφ y‖ ^ (1 + ρ)) :=
            mul_le_mul_of_nonneg_left hpow_g2 (by positivity)
        _ = (C_H * M_q ^ 2 * L_K ^ (1 - ρ)) * ‖gφ y‖ ^ (1 + ρ) := by ring
    have ht2 : (c * ‖gφ y‖ ^ ρ) * ‖q‖ ≤ (c * M_q) * ‖gφ y‖ ^ (1 + ρ) := by
      calc (c * ‖gφ y‖ ^ ρ) * ‖q‖ ≤ (c * ‖gφ y‖ ^ ρ) * (M_q * ‖gφ y‖) :=
            mul_le_mul_of_nonneg_left hq_g (by positivity)
        _ = (c * M_q) * (‖gφ y‖ * ‖gφ y‖ ^ ρ) := by ring
        _ = (c * M_q) * ‖gφ y‖ ^ (1 + ρ) := by rw [Real.rpow_add hg_pos 1 ρ, Real.rpow_one]
    dsimp only [C_g]
    linarith
  have hdist_step : ‖y + q - yStar‖ ≤ C_d * d ^ (1 + ρ) := by
    have hlo_next := hgrad_lo (y + q) hyq_ball₀
    have hg_pow : ‖gφ y‖ ^ (1 + ρ) ≤ L_K ^ (1 + ρ) * d ^ (1 + ρ) := by
      rw [← Real.mul_rpow hLK.le hd.le]
      exact Real.rpow_le_rpow hg_pos.le hhi_y (by linarith)
    have hmul : ζ * ‖y + q - yStar‖ ≤ (C_g * L_K ^ (1 + ρ)) * d ^ (1 + ρ) := by
      calc ζ * ‖y + q - yStar‖ ≤ ‖gφ (y + q)‖ := hlo_next
        _ ≤ C_g * ‖gφ y‖ ^ (1 + ρ) := hgrad_step
        _ ≤ C_g * (L_K ^ (1 + ρ) * d ^ (1 + ρ)) := mul_le_mul_of_nonneg_left hg_pow hCg.le
        _ = (C_g * L_K ^ (1 + ρ)) * d ^ (1 + ρ) := by ring
    have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hζ.le)
    rw [inv_mul_cancel_left₀ hζ.ne'] at this
    exact this.trans_eq (by dsimp only [C_d]; ring)
  exact ⟨hyq_U, hdist_step, hgrad_step⟩

private lemma lemma_yt_part2_ball [FiniteDimensional ℝ Y]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {M : Set E} {xStar : E}
    {φ : Y → E} {gφ : Y → Y} {Bφ : Y → (Y →L[ℝ] Y)} {U : Set Y} {yStar : Y}
    {c ζ θHat : ℝ}
    (hstat : (0 : E) ∈ compositeSubdiff grad ψ xStar)
    (hf : HasFDerivAt f (innerSL ℝ (grad xStar)) xStar)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M xStar)
    (hU_open : IsOpen U) (hyStar : yStar ∈ U) (hφ_eq : φ yStar = xStar)
    (hφ_M : ∀ y ∈ U, φ y ∈ M) (hφ_diff : DifferentiableAt ℝ φ yStar)
    (hF : ∀ y ∈ U, HasFDerivAt (fun z ↦ TauCeti.compositeObj f ψ (φ z)) (innerSL ℝ (gφ y)) y)
    (hB : ∀ y ∈ U, HasFDerivAt gφ (Bφ y) y)
    (hquad : ∃ C_H ≥ (0 : ℝ), ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      ‖gφ y₁ - gφ y₂ - Bφ y₂ (y₁ - y₂)‖ ≤ C_H * ‖y₁ - y₂‖ ^ 2)
    (hpsd : ∀ y ∈ U, ∀ v : Y, 0 ≤ ⟪v, Bφ y v⟫_ℝ)
    (hc : 0 < c) (hθ_lo : (3 / 8 : ℝ) ≤ θHat)
    (hsharp : SatisfiesManifoldSharpness
      (fun z ↦ TauCeti.compositeObj f ψ (φ z)) yStar U ζ θHat) :
    ∃ C_d > (0 : ℝ), ∃ C_g > (0 : ℝ), ∃ r₁ > (0 : ℝ), ∃ L_K > (0 : ℝ),
      Metric.ball yStar r₁ ⊆ U ∧
      (∀ y ∈ Metric.ball yStar r₁, ‖gφ y‖ ≤ L_K * ‖y - yStar‖) ∧
      ∀ y ∈ Metric.ball yStar r₁, y ≠ yStar →
        ∀ q : Y, SatisfiesTSSNStop (Bφ y) c (69 / 100) (gφ y) q →
          y + q ∈ U ∧
          ‖y + q - yStar‖ ≤ C_d * ‖y - yStar‖ ^ (1014 / 1000 : ℝ) ∧
          ‖gφ (y + q)‖ ≤ C_g * ‖gφ y‖ ^ (1014 / 1000 : ℝ) := by
  obtain ⟨C_H, hCH, hq⟩ := hquad
  obtain ⟨hg0, r₀, hr₀, hr₀_le, hball₀, L_K, hLK, hgrad_lo, hgrad_hi⟩ :=
    local_grad_bounds_of_sharpness hstat hf hps hU_open hyStar hφ_eq hφ_M hφ_diff hF hB hCH hq
      hpsd hsharp
  have hζ : 0 < ζ := hsharp.1
  have hθ0 : 0 < θHat := hsharp.2.1
  have hθ_hi : θHat ≤ 1 / 2 := hsharp.2.2.1
  set α : ℝ := (1 - θHat) / θHat
  have hα_lo : 1 ≤ α := (le_div_iff₀ hθ0).2 (by linarith)
  have hα_hi : α ≤ 5 / 3 := (div_le_iff₀ hθ0).2 (by linarith)
  have hα_pos : 0 < α := by linarith
  have hα_inv_lo : (3 / 5 : ℝ) ≤ α⁻¹ := by
    rw [show (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ hα_pos hα_hi
  let K_q : ℝ := 2 + (c * ζ ^ (69 / 100 : ℝ))⁻¹ * C_H + (1 / 10 : ℝ) * c⁻¹ * L_K
  have hKq_pos : 0 < K_q := by positivity
  let t₀ : ℝ := min (r₀ / 2) (r₀ / (2 * (K_q + 1)))
  have ht₀ : 0 < t₀ := lt_min (by positivity) (by positivity)
  have ht₀_le_one : t₀ ≤ 1 := (min_le_left _ _).trans (by linarith)
  let r₁ : ℝ := t₀ ^ 2
  have hr₁ : 0 < r₁ := sq_pos_of_pos ht₀
  have hr₁_le_t₀ : r₁ ≤ t₀ := by dsimp only [r₁]; nlinarith
  have hr₁_le_r₀ : r₁ ≤ r₀ := hr₁_le_t₀.trans ((min_le_left _ _).trans (by linarith))
  have hball₁₀ : Metric.ball yStar r₁ ⊆ Metric.ball yStar r₀ := Metric.ball_subset_ball hr₁_le_r₀
  let C_grad : ℝ := C_H * K_q ^ 2 + 2 * c * L_K ^ (69 / 100 : ℝ) + C_H +
    (1 / 5 : ℝ) * L_K ^ (169 / 100 : ℝ)
  have hCgrad : 0 < C_grad := by positivity
  let C_d : ℝ := (ζ⁻¹ * C_grad) ^ α⁻¹
  have hCd : 0 < C_d := Real.rpow_pos_of_pos (by positivity) _
  let C_g : ℝ := C_grad * ζ⁻¹ ^ (1014 / 1000 : ℝ)
  have hCg : 0 < C_g := by positivity
  refine ⟨C_d, hCd, C_g, hCg, r₁, hr₁, L_K, hLK, hball₁₀.trans hball₀,
    fun y hy ↦ hgrad_hi y (hball₁₀ hy), fun y hy hyne q hstop ↦ ?_⟩
  have hy₀ : y ∈ Metric.ball yStar r₀ := hball₁₀ hy
  set d : ℝ := ‖y - yStar‖
  have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hyne)
  have hd_lt_r₁ : d < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hd_le_one : d ≤ 1 := hd_lt_r₁.le.trans (hr₁_le_r₀.trans hr₀_le)
  have hlo_53 : ζ * d ^ (5 / 3 : ℝ) ≤ ‖gφ y‖ := by
    calc ζ * d ^ (5 / 3 : ℝ) ≤ ζ * d ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd_le_one hα_hi) hζ.le
      _ ≤ ‖gφ y‖ := hgrad_lo y hy₀
  have hhi_y : ‖gφ y‖ ≤ L_K * d := hgrad_hi y hy₀
  have hg_pos : 0 < ‖gφ y‖ :=
    lt_of_lt_of_le (mul_pos hζ (Real.rpow_pos_of_pos hd _)) hlo_53
  have hg_ne : gφ y ≠ 0 := norm_pos_iff.1 hg_pos
  have hq_raw := (tssn_step_error_bound_of_hessian_quad_approx hg0 hyStar hq hpsd hc y
    (hball₀ hy₀) hg_ne q hstop).2
  have hd_le_85 : d ≤ d ^ (85 / 100 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hd hd_le_one (by norm_num : (85 / 100 : ℝ) ≤ 1)
  have hq_bd : ‖q‖ ≤ K_q * d ^ (85 / 100 : ℝ) := by
    have hpow_lo : ζ ^ (69 / 100 : ℝ) * d ^ (115 / 100 : ℝ) ≤ ‖gφ y‖ ^ (69 / 100 : ℝ) := by
      have h1 := Real.rpow_le_rpow (mul_nonneg hζ.le (Real.rpow_nonneg hd.le _))
        hlo_53 (by norm_num : (0 : ℝ) ≤ 69 / 100)
      rw [Real.mul_rpow hζ.le (Real.rpow_nonneg hd.le _), ← Real.rpow_mul hd.le,
        show (5 / 3 : ℝ) * (69 / 100 : ℝ) = 115 / 100 by norm_num] at h1
      exact h1
    have hinv_le : (c * ‖gφ y‖ ^ (69 / 100 : ℝ))⁻¹ ≤
        (c * (ζ ^ (69 / 100 : ℝ) * d ^ (115 / 100 : ℝ)))⁻¹ :=
      inv_anti₀ (mul_pos hc (mul_pos (Real.rpow_pos_of_pos hζ _) (Real.rpow_pos_of_pos hd _)))
        (mul_le_mul_of_nonneg_left hpow_lo hc.le)
    have hterm2 : (c * ‖gφ y‖ ^ (69 / 100 : ℝ))⁻¹ * (C_H * d ^ 2) ≤
        (c * ζ ^ (69 / 100 : ℝ))⁻¹ * C_H * d ^ (85 / 100 : ℝ) := by
      have hdiv : d ^ 2 / d ^ (115 / 100 : ℝ) = d ^ (85 / 100 : ℝ) := by
        rw [← Real.rpow_two d, ← Real.rpow_sub hd 2 (115 / 100)]
        congr 1; norm_num
      calc (c * ‖gφ y‖ ^ (69 / 100 : ℝ))⁻¹ * (C_H * d ^ 2)
          ≤ (c * (ζ ^ (69 / 100 : ℝ) * d ^ (115 / 100 : ℝ)))⁻¹ * (C_H * d ^ 2) :=
            mul_le_mul_of_nonneg_right hinv_le (mul_nonneg hCH (sq_nonneg d))
        _ = (c * ζ ^ (69 / 100 : ℝ))⁻¹ * C_H * (d ^ 2 / d ^ (115 / 100 : ℝ)) := by ring
        _ = (c * ζ ^ (69 / 100 : ℝ))⁻¹ * C_H * d ^ (85 / 100 : ℝ) := by rw [hdiv]
    have hterm3 : (1 / 10 : ℝ) * (c * ‖gφ y‖ ^ (69 / 100 : ℝ))⁻¹ *
          ‖gφ y‖ ^ (1 + (69 / 100 : ℝ)) ≤
        (1 / 10 : ℝ) * c⁻¹ * L_K * d ^ (85 / 100 : ℝ) := by
      have hsimp : (c * ‖gφ y‖ ^ (69 / 100 : ℝ))⁻¹ * ‖gφ y‖ ^ (1 + (69 / 100 : ℝ)) =
          c⁻¹ * ‖gφ y‖ := by
        rw [Real.rpow_add hg_pos 1 (69 / 100), Real.rpow_one]
        have hgr : ‖gφ y‖ ^ (69 / 100 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hg_pos _).ne'
        field_simp [hc.ne', hgr]
      rw [mul_assoc, hsimp]
      have h1 : ‖gφ y‖ ≤ L_K * d ^ (85 / 100 : ℝ) :=
        hhi_y.trans (mul_le_mul_of_nonneg_left hd_le_85 hLK.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)
        (inv_nonneg.2 hc.le))
      linarith
    dsimp only [K_q]
    linarith
  have hyq_ball₀ : y + q ∈ Metric.ball yStar r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖y + q - yStar‖ ≤ d + ‖q‖ := by
      rw [show y + q - yStar = (y - yStar) + q by abel]
      exact norm_add_le _ _
    have h1 : d < r₀ / 2 := hd_lt_r₁.trans_le (hr₁_le_t₀.trans (min_le_left _ _))
    have hd85_le : d ^ (85 / 100 : ℝ) ≤ t₀ := by
      calc d ^ (85 / 100 : ℝ) ≤ (t₀ ^ 2) ^ (85 / 100 : ℝ) :=
            Real.rpow_le_rpow hd.le hd_lt_r₁.le (by norm_num)
        _ = t₀ ^ (170 / 100 : ℝ) := by
            rw [← Real.rpow_two t₀, ← Real.rpow_mul ht₀.le]
            congr 1; norm_num
        _ ≤ t₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht₀ ht₀_le_one (by norm_num)
        _ = t₀ := Real.rpow_one t₀
    have h2 : ‖q‖ ≤ r₀ / 2 := by
      have hKq_div : K_q * (r₀ / (2 * (K_q + 1))) ≤ r₀ / 2 := by
        rw [show K_q * (r₀ / (2 * (K_q + 1))) = (K_q / (K_q + 1)) * (r₀ / 2) by field_simp]
        calc (K_q / (K_q + 1)) * (r₀ / 2) ≤ 1 * (r₀ / 2) :=
              mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).2 (by linarith))
                (by positivity)
          _ = r₀ / 2 := one_mul _
      exact hq_bd.trans ((mul_le_mul_of_nonneg_left
        (hd85_le.trans (min_le_right _ _)) hKq_pos.le).trans hKq_div)
    linarith
  have hyq_U : y + q ∈ U := hball₀ hyq_ball₀
  have hgrad_169 : ‖gφ (y + q)‖ ≤ C_grad * d ^ (169 / 100 : ℝ) := by
    have hstep := norm_grad_add_step_le hq hc (hball₀ hy₀) hyq_U hstop
    set μ : ℝ := c * ‖gφ y‖ ^ (69 / 100 : ℝ)
    have hμ : 0 < μ := mul_pos hc (Real.rpow_pos_of_pos hg_pos _)
    have hq_sq : C_H * ‖q‖ ^ 2 ≤ (C_H * K_q ^ 2) * d ^ (169 / 100 : ℝ) := by
      have h1 : ‖q‖ ^ 2 ≤ K_q ^ 2 * d ^ (170 / 100 : ℝ) := by
        have hsq := mul_self_le_mul_self (norm_nonneg q) hq_bd
        have hpow : (d ^ (85 / 100 : ℝ)) * (d ^ (85 / 100 : ℝ)) = d ^ (170 / 100 : ℝ) := by
          rw [← Real.rpow_add hd]; congr 1; norm_num
        nlinarith [sq_nonneg ‖q‖, hpow]
      have h2 : d ^ (170 / 100 : ℝ) ≤ d ^ (169 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hd hd_le_one (by norm_num)
      calc C_H * ‖q‖ ^ 2 ≤ C_H * (K_q ^ 2 * d ^ (170 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hCH
        _ ≤ C_H * (K_q ^ 2 * d ^ (169 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg K_q)) hCH
        _ = (C_H * K_q ^ 2) * d ^ (169 / 100 : ℝ) := by ring
    have hg_169 : ‖gφ y‖ ^ (1 + (69 / 100 : ℝ)) ≤
        L_K ^ (169 / 100 : ℝ) * d ^ (169 / 100 : ℝ) := by
      rw [show (1 + (69 / 100 : ℝ)) = 169 / 100 by norm_num, ← Real.mul_rpow hLK.le hd.le]
      exact Real.rpow_le_rpow hg_pos.le hhi_y (by norm_num)
    have hμq : μ * ‖q‖ ≤ (2 * c * L_K ^ (69 / 100 : ℝ) + C_H +
        (1 / 10 : ℝ) * L_K ^ (169 / 100 : ℝ)) * d ^ (169 / 100 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hq_raw hμ.le
      have hcancel : μ * (2 * d + μ⁻¹ * (C_H * d ^ 2) +
          (1 / 10 : ℝ) * μ⁻¹ * ‖gφ y‖ ^ (1 + (69 / 100 : ℝ))) =
          2 * μ * d + C_H * d ^ 2 + (1 / 10 : ℝ) * ‖gφ y‖ ^ (1 + (69 / 100 : ℝ)) := by
        field_simp [hμ.ne']
      rw [hcancel] at hmul
      have h2μd : 2 * μ * d ≤ (2 * c * L_K ^ (69 / 100 : ℝ)) * d ^ (169 / 100 : ℝ) := by
        have hg69 : ‖gφ y‖ ^ (69 / 100 : ℝ) ≤ L_K ^ (69 / 100 : ℝ) * d ^ (69 / 100 : ℝ) := by
          rw [← Real.mul_rpow hLK.le hd.le]
          exact Real.rpow_le_rpow hg_pos.le hhi_y (by norm_num)
        have hdpow : d ^ (69 / 100 : ℝ) * d = d ^ (169 / 100 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one d]
          rw [← Real.rpow_add hd]; congr 1; norm_num
        calc 2 * μ * d = 2 * c * ‖gφ y‖ ^ (69 / 100 : ℝ) * d := by dsimp only [μ]; ring
          _ ≤ 2 * c * (L_K ^ (69 / 100 : ℝ) * d ^ (69 / 100 : ℝ)) * d := by gcongr
          _ = (2 * c * L_K ^ (69 / 100 : ℝ)) * (d ^ (69 / 100 : ℝ) * d) := by ring
          _ = (2 * c * L_K ^ (69 / 100 : ℝ)) * d ^ (169 / 100 : ℝ) := by rw [hdpow]
      have hd2 : C_H * d ^ 2 ≤ C_H * d ^ (169 / 100 : ℝ) := by
        rw [← Real.rpow_two d]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hd hd_le_one (by norm_num)) hCH
      linarith
    dsimp only [C_grad]
    linarith
  have hdist_step : ‖y + q - yStar‖ ≤ C_d * d ^ (1014 / 1000 : ℝ) := by
    have hlo_next : ζ * ‖y + q - yStar‖ ^ α ≤ C_grad * d ^ (169 / 100 : ℝ) :=
      (hgrad_lo (y + q) hyq_ball₀).trans hgrad_169
    have hpow_le : ‖y + q - yStar‖ ^ α ≤ (ζ⁻¹ * C_grad) * d ^ (169 / 100 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlo_next (inv_nonneg.2 hζ.le)
      rw [inv_mul_cancel_left₀ hζ.ne'] at this
      exact this.trans_eq (by ring)
    have hraised := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow_le
      (inv_nonneg.2 hα_pos.le)
    rw [Real.rpow_rpow_inv (norm_nonneg _) hα_pos.ne',
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hd.le _), ← Real.rpow_mul hd.le] at hraised
    have hexp : (1014 / 1000 : ℝ) ≤ (169 / 100 : ℝ) * α⁻¹ := by linarith
    exact hraised.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd_le_one hexp) hCd.le)
  have hgrad_step : ‖gφ (y + q)‖ ≤ C_g * ‖gφ y‖ ^ (1014 / 1000 : ℝ) := by
    have hd_pow : d ^ (5 / 3 : ℝ) ≤ ζ⁻¹ * ‖gφ y‖ := by
      have := mul_le_mul_of_nonneg_left hlo_53 (inv_nonneg.2 hζ.le)
      rwa [inv_mul_cancel_left₀ hζ.ne'] at this
    have hd_le_g : d ≤ (ζ⁻¹ * ‖gφ y‖) ^ (3 / 5 : ℝ) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hd.le _) hd_pow (by norm_num : (0 : ℝ) ≤ 3 / 5)
      rw [← Real.rpow_mul hd.le, show (5 / 3 : ℝ) * (3 / 5 : ℝ) = 1 by norm_num,
        Real.rpow_one] at h1
      exact h1
    have hd169 : d ^ (169 / 100 : ℝ) ≤ ζ⁻¹ ^ (1014 / 1000 : ℝ) * ‖gφ y‖ ^ (1014 / 1000 : ℝ) := by
      have h1 := Real.rpow_le_rpow hd.le hd_le_g (by norm_num : (0 : ℝ) ≤ 169 / 100)
      rw [← Real.rpow_mul (by positivity),
        show (3 / 5 : ℝ) * (169 / 100 : ℝ) = 1014 / 1000 by norm_num,
        Real.mul_rpow (inv_nonneg.2 hζ.le) hg_pos.le] at h1
      exact h1
    calc ‖gφ (y + q)‖ ≤ C_grad * d ^ (169 / 100 : ℝ) := hgrad_169
      _ ≤ C_grad * (ζ⁻¹ ^ (1014 / 1000 : ℝ) * ‖gφ y‖ ^ (1014 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hd169 hCgrad.le
      _ = C_g * ‖gφ y‖ ^ (1014 / 1000 : ℝ) := by dsimp only [C_g]; ring
  exact ⟨hyq_U, hdist_step, hgrad_step⟩

/-- **Lemma 5, Part 2 (`lemma:yt`, `eq:superlinear`)**: for `ρ = 69 / 100` and manifold sharpness
exponent `θHat ≥ 3 / 8`, a single TSSN step achieves order-`1.014` contraction and therefore
superlinear (`o(d_t)` and `o(‖g^t‖)`) local contraction. -/
theorem lemma_yt_part2 [FiniteDimensional ℝ Y]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {M : Set E} {xStar : E}
    {φ : Y → E} {gφ : Y → Y} {Bφ : Y → (Y →L[ℝ] Y)} {U : Set Y} {yStar : Y}
    {c ζ θHat : ℝ}
    (hstat : (0 : E) ∈ compositeSubdiff grad ψ xStar)
    (hf : HasFDerivAt f (innerSL ℝ (grad xStar)) xStar)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M xStar)
    (hU_open : IsOpen U) (hyStar : yStar ∈ U) (hφ_eq : φ yStar = xStar)
    (hφ_M : ∀ y ∈ U, φ y ∈ M) (hφ_diff : DifferentiableAt ℝ φ yStar)
    (hF : ∀ y ∈ U, HasFDerivAt (fun z ↦ TauCeti.compositeObj f ψ (φ z)) (innerSL ℝ (gφ y)) y)
    (hB : ∀ y ∈ U, HasFDerivAt gφ (Bφ y) y)
    (hquad : ∃ C_H ≥ (0 : ℝ), ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      ‖gφ y₁ - gφ y₂ - Bφ y₂ (y₁ - y₂)‖ ≤ C_H * ‖y₁ - y₂‖ ^ 2)
    (hpsd : ∀ y ∈ U, ∀ v : Y, 0 ≤ ⟪v, Bφ y v⟫_ℝ)
    (hc : 0 < c) (hθ_lo : (3 / 8 : ℝ) ≤ θHat)
    (hsharp : SatisfiesManifoldSharpness
      (fun z ↦ TauCeti.compositeObj f ψ (φ z)) yStar U ζ θHat) :
    (∃ C_d > (0 : ℝ), ∃ C_g > (0 : ℝ), ∃ U' ⊆ U, IsOpen U' ∧ yStar ∈ U' ∧
      ∀ y ∈ U', y ≠ yStar → ∀ q : Y, SatisfiesTSSNStop (Bφ y) c (69 / 100) (gφ y) q →
        y + q ∈ U ∧
        ‖y + q - yStar‖ ≤ C_d * ‖y - yStar‖ ^ (1014 / 1000 : ℝ) ∧
        ‖gφ (y + q)‖ ≤ C_g * ‖gφ y‖ ^ (1014 / 1000 : ℝ)) ∧
    (∀ ε > (0 : ℝ), ∃ U_ε ⊆ U, IsOpen U_ε ∧ yStar ∈ U_ε ∧
      ∀ y ∈ U_ε, y ≠ yStar → ∀ q : Y, SatisfiesTSSNStop (Bφ y) c (69 / 100) (gφ y) q →
        ‖y + q - yStar‖ ≤ ε * ‖y - yStar‖ ∧ ‖gφ (y + q)‖ ≤ ε * ‖gφ y‖) := by
  obtain ⟨C_d, hCd, C_g, hCg, r₁, hr₁, L_K, hLK, hball₁, hgrad_hi, hrate⟩ :=
    lemma_yt_part2_ball hstat hf hps hU_open hyStar hφ_eq hφ_M hφ_diff hF hB hquad hpsd hc hθ_lo
      hsharp
  refine ⟨⟨C_d, hCd, C_g, hCg, Metric.ball yStar r₁, hball₁, Metric.isOpen_ball,
    Metric.mem_ball_self hr₁, hrate⟩, fun ε hε ↦ ?_⟩
  let r_ε : ℝ := min r₁ (min ((ε / C_d) ^ (1000 / 14 : ℝ))
    (L_K⁻¹ * (ε / C_g) ^ (1000 / 14 : ℝ)))
  have hr_ε : 0 < r_ε := lt_min hr₁ (lt_min (Real.rpow_pos_of_pos (div_pos hε hCd) _)
    (mul_pos (inv_pos.2 hLK) (Real.rpow_pos_of_pos (div_pos hε hCg) _)))
  have hsub₁ : Metric.ball yStar r_ε ⊆ Metric.ball yStar r₁ :=
    Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨Metric.ball yStar r_ε, hsub₁.trans hball₁, Metric.isOpen_ball,
    Metric.mem_ball_self hr_ε, fun y hy hyne q hstop ↦ ?_⟩
  obtain ⟨_, hd_bd, hg_bd⟩ := hrate y (hsub₁ hy) hyne q hstop
  set d : ℝ := ‖y - yStar‖
  have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hyne)
  have hd_lt : d < r_ε := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hd_eps : ‖y + q - yStar‖ ≤ ε * d := by
    have hd_pow_le : d ^ (14 / 1000 : ℝ) ≤ ε / C_d := by
      have hle : d ≤ (ε / C_d) ^ (1000 / 14 : ℝ) :=
        hd_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h1 := Real.rpow_le_rpow hd.le hle (by norm_num : (0 : ℝ) ≤ 14 / 1000)
      rw [← Real.rpow_mul (div_pos hε hCd).le,
        show (1000 / 14 : ℝ) * (14 / 1000 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hsplit : d ^ (1014 / 1000 : ℝ) = d ^ (14 / 1000 : ℝ) * d := by
      rw [show (1014 / 1000 : ℝ) = 14 / 1000 + 1 by norm_num, Real.rpow_add hd, Real.rpow_one]
    calc ‖y + q - yStar‖ ≤ C_d * d ^ (1014 / 1000 : ℝ) := hd_bd
      _ = (C_d * d ^ (14 / 1000 : ℝ)) * d := by rw [hsplit]; ring
      _ ≤ (C_d * (ε / C_d)) * d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_pow_le hCd.le) hd.le
      _ = ε * d := by rw [mul_div_cancel₀ _ hCd.ne']
  have hg_eps : ‖gφ (y + q)‖ ≤ ε * ‖gφ y‖ := by
    rcases eq_or_ne ‖gφ y‖ 0 with hg0' | hgne'
    · rw [hg0', Real.zero_rpow (by norm_num), mul_zero] at hg_bd
      rw [hg0', mul_zero]; exact hg_bd
    · have hg_pos : 0 < ‖gφ y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgne')
      have hg_le : ‖gφ y‖ ≤ (ε / C_g) ^ (1000 / 14 : ℝ) := by
        have hd_le : d ≤ L_K⁻¹ * (ε / C_g) ^ (1000 / 14 : ℝ) :=
          hd_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
        calc ‖gφ y‖ ≤ L_K * d := hgrad_hi y (hsub₁ hy)
          _ ≤ L_K * (L_K⁻¹ * (ε / C_g) ^ (1000 / 14 : ℝ)) :=
              mul_le_mul_of_nonneg_left hd_le hLK.le
          _ = (ε / C_g) ^ (1000 / 14 : ℝ) := mul_inv_cancel_left₀ hLK.ne' _
      have hg_pow_le : ‖gφ y‖ ^ (14 / 1000 : ℝ) ≤ ε / C_g := by
        have h1 := Real.rpow_le_rpow hg_pos.le hg_le (by norm_num : (0 : ℝ) ≤ 14 / 1000)
        rw [← Real.rpow_mul (div_pos hε hCg).le,
          show (1000 / 14 : ℝ) * (14 / 1000 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
        exact h1
      have hsplit : ‖gφ y‖ ^ (1014 / 1000 : ℝ) = ‖gφ y‖ ^ (14 / 1000 : ℝ) * ‖gφ y‖ := by
        rw [show (1014 / 1000 : ℝ) = 14 / 1000 + 1 by norm_num, Real.rpow_add hg_pos, Real.rpow_one]
      calc ‖gφ (y + q)‖ ≤ C_g * ‖gφ y‖ ^ (1014 / 1000 : ℝ) := hg_bd
        _ = (C_g * ‖gφ y‖ ^ (14 / 1000 : ℝ)) * ‖gφ y‖ := by rw [hsplit]; ring
        _ ≤ (C_g * (ε / C_g)) * ‖gφ y‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_pow_le hCg.le) hg_pos.le
        _ = ε * ‖gφ y‖ := by rw [mul_div_cancel₀ _ hCg.ne']
  exact ⟨hd_eps, hg_eps⟩

end Lemma5

end Papers.arxiv_2012_02522
