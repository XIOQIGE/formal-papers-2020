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

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG
public import Papers.arxiv_2012_02522.IdentificationCriteria
public import Papers.arxiv_2012_02522.TSSNBounds

import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
import PaperLib.Optimization.NonsmoothOptimization.CompositeWeakMoreau
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Stage-2 Superlinear Convergence (Theorem 6) and Remark 1

Formalization of Section 4.2 Stage-2 results of Ching-pei Lee (`arXiv:2012.02522v5`):
local bi-Lipschitz distance equivalence on `C²` embedded manifolds (Eq. (40)), the Stage-2
proximal-gradient update `pgStep` (Eq. (24)) with its Lipschitz bound (Eq. (42)) and active
manifold identification, Stage-2 iterate predicates (`IsLocalParam`, `IsStage2Step`,
`IsStage2Iterates`), Theorem 6 (`thm:super`, proved in two parts as `thm_super_part1` and
`thm_super_part2`), and Remark 1 (finite termination of PCG in `d` iterations), all proved under
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_02522

open Filter Set Topology
open scoped InnerProductSpace NNReal Matrix MatrixOrder

/-! ### Section 5: Local Immersion, PG Identification, and Stage-2 Definitions -/

section Stage2Helpers

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma isProxRegularAt_of_isGammaZero {ψ : E → EReal} {xStar : E}
    (hψ : IsGammaZero ψ) (hx : ψ xStar ≠ ⊤) :
    VariationalAnalysis.IsProxRegularAt ψ xStar := by
  have hccp : NonsmoothOptimization.IsClosedConvexProper ψ :=
    NonsmoothOptimization.isClosedConvexProper_iff.2
      ⟨hψ.isProper, hψ.lowerSemicontinuous, hψ.convex_epigraph⟩
  have hlsc := hψ.lowerSemicontinuous.isLocallyLowerSemicontinuousAt (hψ.ne_bot xStar) hx
  rw [VariationalAnalysis.isProxRegularAt_iff]
  refine ⟨hlsc, fun vBar hvBar ↦ ?_⟩
  rw [VariationalAnalysis.isProxRegularAtFor_iff]
  refine ⟨hlsc, hvBar, 1, zero_lt_one, 0, le_rfl, fun x _ x' _ _ v hv ↦ ?_⟩
  have hv_sub : v ∈ TauCeti.subdifferential (innerₗ E) ψ x := by
    have h1 := hv.1
    rwa [NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper hccp]
      at h1
  rcases eq_or_ne (ψ x') ⊤ with hx' | hx'
  · rw [hx']; exact le_top
  · have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hv_sub hx'
    simp only [innerₗ_apply_apply] at hle; rw [real_inner_comm] at hle
    rw [← EReal.coe_toReal hx' (hψ.ne_bot x'), EReal.coe_le_coe_iff]
    linarith

private lemma isSubdiffContinuousAt_of_isGammaZero {ψ : E → EReal} {xStar : E}
    (hψ : IsGammaZero ψ) (hx : ψ xStar ≠ ⊤) :
    VariationalAnalysis.IsSubdiffContinuousAt ψ xStar := by
  have hccp : NonsmoothOptimization.IsClosedConvexProper ψ :=
    NonsmoothOptimization.isClosedConvexProper_iff.2
      ⟨hψ.isProper, hψ.lowerSemicontinuous, hψ.convex_epigraph⟩
  rw [VariationalAnalysis.isSubdiffContinuousAt_iff]
  intro vBar hvBar
  rw [VariationalAnalysis.isSubdiffContinuousAtFor_iff]
  refine ⟨hvBar, fun x v hv hx_lim hv_lim ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  have hlow_lt : (((ψ xStar).toReal - ε : ℝ) : EReal) < ψ xStar := by
    conv_rhs => rw [← EReal.coe_toReal hx (hψ.ne_bot xStar)]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  have hlsc_ev : ∀ᶠ n in atTop, (((ψ xStar).toReal - ε : ℝ) : EReal) < ψ (x n) :=
    hx_lim.eventually (hψ.lowerSemicontinuous xStar _ hlow_lt)
  have hinner_lim : Tendsto (fun n ↦ ⟪v n, xStar - x n⟫_ℝ) atTop (𝓝 0) := by
    simpa using hv_lim.inner ((tendsto_const_nhds (x := xStar)).sub hx_lim)
  have hinner_ev : ∀ᶠ n in atTop, |⟪v n, xStar - x n⟫_ℝ| < ε := by
    simpa [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.1 hinner_lim ε hε
  filter_upwards [hlsc_ev, hinner_ev] with n hn_lsc hn_in
  have hvn : v n ∈ TauCeti.subdifferential (innerₗ E) ψ (x n) := by
    have h1 := hv n
    rwa [NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper hccp]
      at h1
  have hxn_top : ψ (x n) ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hvn
  rw [← EReal.coe_toReal hxn_top (hψ.ne_bot (x n)), EReal.coe_lt_coe_iff] at hn_lsc
  have hup := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hvn hx
  simp only [innerₗ_apply_apply] at hup; rw [real_inner_comm] at hup
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith [(abs_lt.1 hn_in).1]⟩

/-- Local bi-Lipschitz distance equivalence (Eq. (40)): if `φ : Y → E` is `C²` at `yStar` with
injective derivative `fderiv ℝ φ yStar`, then `‖φ y - φ yStar‖ = Θ(‖y - yStar‖)` near `yStar`. -/
theorem exists_norm_comp_equiv_of_injective_fderiv [FiniteDimensional ℝ Y]
    {φ : Y → E} {yStar : Y} (hφ : ContDiffAt ℝ 2 φ yStar)
    (hinj : Function.Injective (fderiv ℝ φ yStar)) :
    ∃ c_lo > (0 : ℝ), ∃ c_hi > (0 : ℝ), ∃ U₁ : Set Y, IsOpen U₁ ∧ yStar ∈ U₁ ∧
      ∀ y ∈ U₁, c_lo * ‖y - yStar‖ ≤ ‖φ y - φ yStar‖ ∧ ‖φ y - φ yStar‖ ≤ c_hi * ‖y - yStar‖ := by
  let L := fderiv ℝ φ yStar
  obtain ⟨m, hm, hm_le⟩ : ∃ m > (0 : ℝ), ∀ v : Y, m * ‖v‖ ≤ ‖L v‖ := by
    by_cases hsub : Subsingleton Y
    · exact ⟨1, zero_lt_one, fun v ↦ by rw [Subsingleton.elim v 0]; simp⟩
    · have : Nontrivial Y := not_subsingleton_iff_nontrivial.1 hsub
      obtain ⟨w, hw⟩ := exists_ne (0 : Y)
      obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : Y) 1).exists_isMinOn
        ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.2 hw).ne']⟩
        L.continuous.norm.continuousOn
      refine ⟨‖L u₀‖, norm_pos_iff.2 fun h ↦ by
        have hu0 : u₀ = 0 := hinj (h.trans (map_zero L).symm)
        simp [hu0] at hu₀, fun v ↦ ?_⟩
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
        have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Y) 1 := by
          simp [norm_smul, inv_mul_cancel₀ hvpos.ne']
        have hle := mul_le_mul_of_nonneg_right (hmin hmem) hvpos.le
        dsimp only at hle
        rwa [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvpos.le), mul_comm (‖v‖⁻¹),
          mul_assoc, inv_mul_cancel₀ hvpos.ne', mul_one] at hle
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((hφ.differentiableAt (by decide)).hasFDerivAt.isLittleO.bound (half_pos hm))
  refine ⟨m / 2, half_pos hm, ‖L‖ + m / 2, by positivity, Metric.ball yStar r,
    Metric.isOpen_ball, Metric.mem_ball_self hr, fun y hy ↦ ?_⟩
  have herr : ‖φ y - φ yStar - L (y - yStar)‖ ≤ m / 2 * ‖y - yStar‖ := hball hy
  have h1 := norm_sub_le (φ y - φ yStar) (φ y - φ yStar - L (y - yStar))
  rw [show (φ y - φ yStar) - (φ y - φ yStar - L (y - yStar)) = L (y - yStar) by abel] at h1
  have h2 := norm_add_le (φ y - φ yStar - L (y - yStar)) (L (y - yStar)); rw [sub_add_cancel] at h2
  exact ⟨by linarith [hm_le (y - yStar)], by linarith [L.le_opNorm (y - yStar)]⟩

/-- Stage-2 proximal-gradient step (Eq. (24)): `prox^{LHat • I}_ψ (x - LHat⁻¹ • grad x)`. -/
def pgStep (grad : E → E) (ψ : E → EReal) (LHat : ℝ) (x : E) : E :=
  weightedProx ψ (LHat • ContinuousLinearMap.id ℝ E) 1 (x - LHat⁻¹ • grad x)

/-- Defining formula for `pgStep`. -/
theorem pgStep_def (grad : E → E) (ψ : E → EReal) (LHat : ℝ) (x : E) : pgStep grad ψ LHat x =
    weightedProx ψ (LHat • ContinuousLinearMap.id ℝ E) 1 (x - LHat⁻¹ • grad x) := (rfl)

/-- Equivalence of `pgStep` (Eq. (24)) with the exact SQA step for `H = LHat • I`. -/
theorem pgStep_eq_add_quadApproxMinimizer [CompleteSpace E] {grad : E → E} {ψ : E → EReal}
    {LHat : ℝ} (hψ : IsGammaZero ψ) (hLHat : 0 < LHat) (x : E) : pgStep grad ψ LHat x =
      x + quadApproxMinimizer grad ψ (LHat • ContinuousLinearMap.id ℝ E) x := by
  have hΛ := isMetricOperator_smul_id (E := E) hLHat
  symm; rw [pgStep_def, eq_weightedProx_iff hψ hΛ zero_lt_one]
  have hspec := quadApproxMinimizer_spec (grad := grad) hψ hΛ x
  rwa [show (1 / 1 : ℝ) • (LHat • ContinuousLinearMap.id ℝ E) ((x - LHat⁻¹ • grad x) -
      (x + quadApproxMinimizer grad ψ (LHat • ContinuousLinearMap.id ℝ E) x)) = -(grad x +
        (LHat • ContinuousLinearMap.id ℝ E) (quadApproxMinimizer grad ψ _ x)) by
    simp only [one_div, inv_one, one_smul, smul_apply, ContinuousLinearMap.id_apply, smul_sub,
      smul_add, smul_smul, mul_inv_cancel₀ hLHat.ne', one_mul]; abel]

/-- Local Lipschitz bound for the Stage-2 PG step around a stationary point (Eq. (42)). -/
theorem norm_pgStep_sub_le [CompleteSpace E] {f : E → ℝ} {grad : E → E} {ψ : E → EReal}
    {L LHat : ℝ} {xStar : E} (hψ : IsGammaZero ψ) (hLHat : 0 < LHat)
    (hf : IsLocallyLSmoothAt L f grad xStar) (hstat : (0 : E) ∈ compositeSubdiff grad ψ xStar) :
    ∃ U ∈ 𝓝 xStar, ∀ x ∈ U, ‖pgStep grad ψ LHat x - xStar‖ ≤ (1 + LHat⁻¹ * L) * ‖x - xStar‖ := by
  obtain ⟨_, U, hU, _, hlip⟩ := isLocallyLSmoothAt_iff.mp hf
  have hΛ := isMetricOperator_smul_id (E := E) hLHat
  have hfix : xStar = pgStep grad ψ LHat xStar := by
    rw [pgStep_def, eq_weightedProx_iff hψ hΛ zero_lt_one]
    simpa [smul_smul, mul_inv_cancel₀ hLHat.ne'] using zero_mem_compositeSubdiff_iff.mp hstat
  refine ⟨U, hU, fun x hx ↦ ?_⟩
  have hne := hψ.isMaximalMonotone_subdifferential.precondResolvent_firm_nonexpansive hΛ
    zero_lt_one (x - LHat⁻¹ • grad x) (xStar - LHat⁻¹ • grad xStar)
  have hsq (v : E) : MonotoneOperator.metricNorm (LHat • ContinuousLinearMap.id ℝ E) v ^ 2 =
      LHat * ‖v‖ ^ 2 := by rw [MonotoneOperator.metricNorm_sq hΛ]; simp [inner_smul_right]
  rw [← weightedProx_def, ← weightedProx_def, ← pgStep_def, ← pgStep_def, ← hfix] at hne
  simp only [hsq] at hne
  rw [show (x - LHat⁻¹ • grad x) - (xStar - LHat⁻¹ • grad xStar) =
    (x - xStar) - LHat⁻¹ • (grad x - grad xStar) by rw [smul_sub]; abel] at hne
  have hle : ‖pgStep grad ψ LHat x - xStar‖ ≤ ‖(x - xStar) - LHat⁻¹ • (grad x - grad xStar)‖ :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg ‖(x - LHat⁻¹ • grad x - pgStep grad ψ LHat x) -
      (xStar - LHat⁻¹ • grad xStar - xStar)‖]) (norm_nonneg _)
  have htri : ‖(x - xStar) - LHat⁻¹ • (grad x - grad xStar)‖ ≤
      ‖x - xStar‖ + LHat⁻¹ * ‖grad x - grad xStar‖ := by
    simpa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hLHat.le)] using
      norm_sub_le (x - xStar) (LHat⁻¹ • (grad x - grad xStar))
  have hgl := hlip x hx xStar (mem_of_mem_nhds hU)
  exact (hle.trans htri).trans <| (by gcongr : ‖x - xStar‖ + LHat⁻¹ * ‖grad x - grad xStar‖ ≤
    ‖x - xStar‖ + LHat⁻¹ * (L * ‖x - xStar‖)).trans_eq (by ring)

/-- Active-manifold identification for the Stage-2 PG step (lines 2169-2172 & 2490-2492). -/
theorem eventually_pgStep_mem_manifold [FiniteDimensional ℝ E]
    {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {M : Set E} {L LHat : ℝ} {xStar : E}
    (hψ : IsGammaZero ψ) (hLHat : 0 < LHat) (hf : IsLocallyLSmoothAt L f grad xStar)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M xStar)
    (hnod : -grad xStar ∈ intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ E) ψ xStar)) :
    ∀ᶠ x in 𝓝 xStar, pgStep grad ψ LHat x ∈ M := by
  by_contra hnot
  have hfail (n : ℕ) : ∃ x ∈ Metric.ball xStar ((n : ℝ) + 1)⁻¹, pgStep grad ψ LHat x ∉ M := by
    by_contra hall; push Not at hall
    exact hnot (mem_of_superset (Metric.ball_mem_nhds xStar (by positivity)) hall)
  choose xs hxs_ball hxs_notM using hfail
  have hxs_lim : Tendsto xs atTop (𝓝 xStar) := Metric.tendsto_atTop.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn ↦ (Metric.mem_ball.1 (hxs_ball n)).trans_le <| (inv_anti₀
      (by positivity : (0 : ℝ) < (N : ℝ) + 1) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans
      (by simpa [one_div] using hN.le)⟩
  let ws : ℕ → E := fun n ↦ pgStep grad ψ LHat (xs n)
  obtain ⟨U_pg, hU_pg, hpg_bd⟩ := norm_pgStep_sub_le hψ hLHat hf
    (zero_mem_compositeSubdiff_iff.mpr (intrinsicInterior_subset hnod))
  have hws_lim : Tendsto ws atTop (𝓝 xStar) := tendsto_iff_norm_sub_tendsto_zero.2 <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n ↦ (1 + LHat⁻¹ * L) * ‖xs n - xStar‖) atTop (𝓝 0) by
        simpa using (tendsto_const_nhds (x := 1 + LHat⁻¹ * L)).mul
          (tendsto_iff_norm_sub_tendsto_zero.1 hxs_lim))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hxs_lim.eventually hU_pg).mono fun n hn ↦ hpg_bd (xs n) hn)
  let vs : ℕ → E := fun n ↦ LHat • (xs n - ws n) - grad (xs n)
  have hvs_mem (n : ℕ) : vs n ∈ TauCeti.subdifferential (innerₗ E) ψ (ws n) := by
    have hsp := weightedProx_spec hψ (isMetricOperator_smul_id (E := E) hLHat) zero_lt_one
      (xs n - LHat⁻¹ • grad (xs n))
    rwa [← pgStep_def, show (1 / 1 : ℝ) • (LHat • ContinuousLinearMap.id ℝ E)
      ((xs n - LHat⁻¹ • grad (xs n)) - ws n) = vs n by
      simp only [ws, pgStep_def, vs, one_div, inv_one, one_smul, smul_apply,
        ContinuousLinearMap.id_apply, smul_sub, smul_smul, mul_inv_cancel₀ hLHat.ne', one_mul]
      abel] at hsp
  have hvs_lim : Tendsto vs atTop (𝓝 (-grad xStar)) := by
    simpa [vs] using ((hxs_lim.sub hws_lim).const_smul LHat).sub
      (hf.continuousAt_grad.tendsto.comp hxs_lim)
  obtain ⟨W, _, hxW, _, _, g, _, hψg⟩ := hps.exists_isEmbeddedSubmanifold_and_contDiffOn
  have hxtop : ψ xStar ≠ ⊤ := by rw [hψg xStar ⟨hps.mem, hxW⟩]; exact EReal.coe_ne_top _
  have hccp : NonsmoothOptimization.IsClosedConvexProper ψ :=
    NonsmoothOptimization.isClosedConvexProper_iff.2
      ⟨hψ.isProper, hψ.lowerSemicontinuous, hψ.convex_epigraph⟩
  have hsub (x : E) :=
    NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper hccp x
  obtain ⟨n, hn⟩ := (hps.eventually_mem_of_isProxRegularAt
    (isProxRegularAt_of_isGammaZero hψ hxtop) (isSubdiffContinuousAt_of_isGammaZero hψ hxtop)
    (by rwa [hsub xStar]) (Eventually.of_forall fun n ↦ by rw [hsub]; exact hvs_mem n)
    hws_lim hvs_lim).exists
  exact hxs_notM n hn

/-- Local `C²` manifold parameterization `φ : Y → E` around `yStar` onto `M` near `xStar`. -/
def IsLocalParam (φ : Y → E) (M : Set E) (U : Set Y) (yStar : Y) (xStar : E) : Prop :=
  IsOpen U ∧ yStar ∈ U ∧ φ yStar = xStar ∧ ContDiffAt ℝ 2 φ yStar ∧
    Function.Injective (fderiv ℝ φ yStar) ∧ Set.InjOn φ U ∧ (∀ y ∈ U, φ y ∈ M) ∧
    ∀ U' ∈ 𝓝 yStar, ∃ V' ∈ 𝓝 xStar, V' ∩ M ⊆ φ '' (U ∩ U')

/-- Logical characterization of `IsLocalParam`. -/
@[grind =] theorem isLocalParam_iff {φ : Y → E} {M : Set E} {U : Set Y} {yStar : Y}
    {xStar : E} : IsLocalParam φ M U yStar xStar ↔ IsOpen U ∧ yStar ∈ U ∧ φ yStar = xStar ∧
      ContDiffAt ℝ 2 φ yStar ∧ Function.Injective (fderiv ℝ φ yStar) ∧ Set.InjOn φ U ∧
      (∀ y ∈ U, φ y ∈ M) ∧ ∀ U' ∈ 𝓝 yStar, ∃ V' ∈ 𝓝 xStar, V' ∩ M ⊆ φ '' (U ∩ U') := Iff.rfl

/-- Single Stage-2 update step of Algorithm 2: PG (`isPG = true`) or unit-step TSSN (`false`). -/
def IsStage2Step (grad : E → E) (ψ : E → EReal) (LHat : ℝ) (φ : Y → E) (gφ : Y → Y)
    (U : Set Y) (yStar : Y) (c ρ : ℝ) (isPG : Bool) (x xNext : E) : Prop :=
  if isPG then xNext = pgStep grad ψ LHat x
  else ∃ y ∈ U, φ y = x ∧ ((y = yStar ∧ xNext = φ yStar) ∨
    (y ≠ yStar ∧ ∃ B ∈ VariationalAnalysis.clarkeJacobian gφ y, ∃ q : Y,
      SatisfiesTSSNStop B c ρ (gφ y) q ∧ xNext = φ (y + q)))

/-- Logical characterization of `IsStage2Step`. -/
@[grind =] theorem isStage2Step_iff {grad : E → E} {ψ : E → EReal} {LHat : ℝ} {φ : Y → E}
    {gφ : Y → Y} {U : Set Y} {yStar : Y} {c ρ : ℝ} {isPG : Bool} {x xNext : E} :
    IsStage2Step grad ψ LHat φ gφ U yStar c ρ isPG x xNext ↔
      if isPG then xNext = pgStep grad ψ LHat x else ∃ y ∈ U, φ y = x ∧
        ((y = yStar ∧ xNext = φ yStar) ∨ (y ≠ yStar ∧
          ∃ B ∈ VariationalAnalysis.clarkeJacobian gφ y, ∃ q : Y,
            SatisfiesTSSNStop B c ρ (gφ y) q ∧ xNext = φ (y + q))) := Iff.rfl

/-- Stage-2 alternating PG / unit-step TSSN iterate sequence from iteration `t₀` onwards. -/
def IsStage2Iterates (grad : E → E) (ψ : E → EReal) (LHat : ℝ) (φ : Y → E) (gφ : Y → Y)
    (U : Set Y) (yStar : Y) (c ρ : ℝ) (t₀ : ℕ) (startPG : Bool) (x : ℕ → E) : Prop :=
  ∀ t ≥ t₀, IsStage2Step grad ψ LHat φ gφ U yStar c ρ (decide (Even (t - t₀)) == startPG)
    (x t) (x (t + 1))

/-- Logical characterization of `IsStage2Iterates`. -/
@[grind =] theorem isStage2Iterates_iff {grad : E → E} {ψ : E → EReal} {LHat : ℝ}
    {φ : Y → E} {gφ : Y → Y} {U : Set Y} {yStar : Y} {c ρ : ℝ} {t₀ : ℕ} {startPG : Bool}
    {x : ℕ → E} : IsStage2Iterates grad ψ LHat φ gφ U yStar c ρ t₀ startPG x ↔
      ∀ t ≥ t₀, IsStage2Step grad ψ LHat φ gφ U yStar c ρ (decide (Even (t - t₀)) == startPG)
        (x t) (x (t + 1)) := Iff.rfl

end Stage2Helpers

/-! ### Section 6: Theorem 6 (Two-Step Superlinear and Quadratic Convergence) -/

section Theorem6

private lemma tendsto_nhds_of_twoStep_half_contraction
    {E : Type*} [NormedAddCommGroup E] {x : ℕ → E} {xStar : E} {t₀ : ℕ}
    (hstep : ∀ t ≥ t₀, ‖x (t + 2) - xStar‖ ≤ (1 / 2 : ℝ) * ‖x t - xStar‖) :
    Tendsto x atTop (𝓝 xStar) := by
  have hpow : ∀ k m : ℕ, m ≥ t₀ →
      ‖x (m + 2 * k) - xStar‖ ≤ (1 / 2 : ℝ) ^ k * ‖x m - xStar‖ := by
    intro k
    induction k with
    | zero => intro m _; simp
    | succ k ih =>
      intro m hm
      rw [show m + 2 * (k + 1) = (m + 2 * k) + 2 by ring]
      calc ‖x ((m + 2 * k) + 2) - xStar‖
          ≤ (1 / 2 : ℝ) * ‖x (m + 2 * k) - xStar‖ := hstep _ (by omega)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖x m - xStar‖) :=
            mul_le_mul_of_nonneg_left (ih m hm) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖x m - xStar‖ := by rw [pow_succ']; ring
  let M₀ : ℝ := max ‖x t₀ - xStar‖ ‖x (t₀ + 1) - xStar‖
  have hM₀ : 0 ≤ M₀ := le_max_of_le_left (norm_nonneg _)
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : 0 < M₀ + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨t₀ + 2 * K, fun t ht ↦ ?_⟩
  let k : ℕ := (t - t₀) / 2
  let r : ℕ := (t - t₀) % 2
  have hk_ge : K ≤ k := by omega
  have ht_eq : t = (t₀ + r) + 2 * k := by omega
  have hm_bd : ‖x (t₀ + r) - xStar‖ ≤ M₀ := by
    have hr_cases : r = 0 ∨ r = 1 := by omega
    rcases hr_cases with hr0 | hr1
    · rw [hr0, add_zero]; exact le_max_left _ _
    · rw [hr1]; exact le_max_right _ _
  have hpow_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge
  rw [dist_eq_norm, ht_eq]
  calc ‖x ((t₀ + r) + 2 * k) - xStar‖
      ≤ (1 / 2 : ℝ) ^ k * ‖x (t₀ + r) - xStar‖ := hpow k (t₀ + r) (by omega)
    _ ≤ (1 / 2 : ℝ) ^ K * M₀ :=
        mul_le_mul hpow_le hm_bd (norm_nonneg _) (by positivity)
    _ < (1 / 2 : ℝ) ^ K * (M₀ + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ < ε := (lt_div_iff₀ (by linarith : 0 < M₀ + 1)).1 hK

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma stage2_superlinear_core [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {M : Set E} {L LHat : ℝ} {xStar : E}
    {φ : Y → E} {gφ : Y → Y} {Bφ : Y → (Y →L[ℝ] Y)} {U : Set Y} {yStar : Y} {c ρ_step α : ℝ}
    (hψ : IsGammaZero ψ) (hLHat : 0 < LHat) (hf : IsLocallyLSmoothAt L f grad xStar)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M xStar)
    (hnod : SatisfiesNondegeneracy grad ψ xStar)
    (hparam : IsLocalParam φ M U yStar xStar)
    (hB : ∀ y ∈ U, HasFDerivAt gφ (Bφ y) y)
    (hquad : ∃ C_H ≥ (0 : ℝ), ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      ‖gφ y₁ - gφ y₂ - Bφ y₂ (y₁ - y₂)‖ ≤ C_H * ‖y₁ - y₂‖ ^ 2)
    (hα : 1 < α)
    (C_d : ℝ) (hCd : 0 < C_d) (U_yt : Set Y) (hUyt_sub : U_yt ⊆ U)
    (hUyt_open : IsOpen U_yt) (hyStar_yt : yStar ∈ U_yt)
    (hyt : ∀ y ∈ U_yt, y ≠ yStar → ∀ q : Y, SatisfiesTSSNStop (Bφ y) c ρ_step (gφ y) q →
      y + q ∈ U ∧ ‖y + q - yStar‖ ≤ C_d * ‖y - yStar‖ ^ α) :
    ∃ V_init ∈ 𝓝 xStar, ∃ C_x > (0 : ℝ), ∃ U_safe ⊆ U_yt, IsOpen U_safe ∧ yStar ∈ U_safe ∧
      (∃ c_lo > (0 : ℝ), ∃ c_hi > (0 : ℝ), ∀ y ∈ U_safe,
        c_lo * ‖y - yStar‖ ≤ ‖φ y - xStar‖ ∧ ‖φ y - xStar‖ ≤ c_hi * ‖y - yStar‖) ∧
      ∀ (t₀ : ℕ) (startPG : Bool) (x : ℕ → E),
        x t₀ ∈ V_init → IsStage2Iterates grad ψ LHat φ gφ U yStar c ρ_step t₀ startPG x →
        Tendsto x atTop (𝓝 xStar) ∧
        (∀ t ≥ t₀ + 1, x t ∈ M) ∧
        (∀ t ≥ t₀, x t ∈ M → ∃ y ∈ U_safe, φ y = x t) ∧
        (∀ t ≥ t₀, ‖x (t + 2) - xStar‖ ≤ C_x * ‖x t - xStar‖ ^ α) := by
  obtain ⟨hU_open, hyStar, hφ_eq, hφ_c2, hφ_inj_d, hφ_injOn, hφ_M, hφ_surj⟩ := hparam
  obtain ⟨c_lo, hc_lo, c_hi, hc_hi, U₁, hU₁_open, hyStar₁, hU₁_equiv⟩ :=
    exists_norm_comp_equiv_of_injective_fderiv hφ_c2 hφ_inj_d
  obtain ⟨r_cl, hr_cl, hball_cl_sub, hcl_eq⟩ :=
    clarkeJacobian_eq_singleton_of_hessian_quad_approx hU_open hyStar hB hquad
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1
    ((hUyt_open.inter (hU₁_open.inter Metric.isOpen_ball)).mem_nhds
      ⟨hyStar_yt, hyStar₁, Metric.mem_ball_self hr_cl⟩)
  let r_safe : ℝ := min r₀ ((2 * C_d)⁻¹ ^ (α - 1)⁻¹)
  have hr_safe : 0 < r_safe := lt_min hr₀ (Real.rpow_pos_of_pos (by positivity) _)
  let U_safe : Set Y := Metric.ball yStar r_safe
  have hUsafe_open : IsOpen U_safe := Metric.isOpen_ball
  have hyStar_safe : yStar ∈ U_safe := Metric.mem_ball_self hr_safe
  have hUsafe_yt : U_safe ⊆ U_yt := fun y hy ↦
    (hball₀ (Metric.ball_subset_ball (min_le_left _ _) hy)).1
  have hUsafe_U₁ : U_safe ⊆ U₁ := fun y hy ↦
    (hball₀ (Metric.ball_subset_ball (min_le_left _ _) hy)).2.1
  have hUsafe_cl : U_safe ⊆ Metric.ball yStar r_cl := fun y hy ↦
    (hball₀ (Metric.ball_subset_ball (min_le_left _ _) hy)).2.2
  have hUsafe_U : U_safe ⊆ U := hUsafe_yt.trans hUyt_sub
  obtain ⟨V_pull, hVpull, hpull_sub⟩ := hφ_surj U_safe (hUsafe_open.mem_nhds hyStar_safe)
  obtain ⟨V_pg, hVpg, hpg_bd⟩ :=
    norm_pgStep_sub_le hψ hLHat hf hnod.zero_mem_compositeSubdiff
  have hV_M : ∀ᶠ x in 𝓝 xStar, pgStep grad ψ LHat x ∈ M :=
    eventually_pgStep_mem_manifold hψ hLHat hf hps
      (satisfiesNondegeneracy_iff_neg_grad_mem_intrinsicInterior.mp hnod)
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.mem_nhds_iff.1 (Filter.inter_mem hVpg (Filter.inter_mem hV_M hVpull))
  let K_pg : ℝ := 1 + LHat⁻¹ * L
  have hKpg : 1 < K_pg := by
    have hL : 0 < L := hf.pos
    dsimp only [K_pg]; linarith [mul_pos (inv_pos.2 hLHat) hL]
  let C_tssn : ℝ := c_hi * C_d * c_lo⁻¹ ^ α
  have hCtssn : 0 < C_tssn := by positivity
  let C_xA : ℝ := c_hi * C_d * (c_lo⁻¹ * K_pg) ^ α
  let C_xB : ℝ := K_pg * C_tssn
  let C_x : ℝ := max C_xA C_xB
  have hCx : 0 < C_x := lt_max_iff.2 (Or.inr (mul_pos (by linarith) hCtssn))
  have hCtssn_le_Cx : C_tssn ≤ C_x := by
    have : C_tssn ≤ C_xB := le_mul_of_one_le_left hCtssn.le hKpg.le
    exact this.trans (le_max_right _ _)
  let r_V : ℝ := min r₁ ((2 * K_pg * C_x)⁻¹ ^ (α - 1)⁻¹)
  have hr_V : 0 < r_V := lt_min hr₁ (Real.rpow_pos_of_pos (by positivity) _)
  let V : Set E := Metric.ball xStar r_V
  let V_init : Set E := Metric.ball xStar (r_V / K_pg)
  have hV_sub : V ⊆ V_pg ∩ ({x | pgStep grad ψ LHat x ∈ M} ∩ V_pull) :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  have hVinit_V : V_init ⊆ V :=
    Metric.ball_subset_ball (div_le_self hr_V.le hKpg.le)
  have hhalf_bd : ∀ x ∈ V, C_x * ‖x - xStar‖ ^ α ≤ (2 * K_pg)⁻¹ * ‖x - xStar‖ := by
    intro x hx
    rcases eq_or_ne x xStar with rfl | hne
    · simp [Real.zero_rpow (by linarith : α ≠ 0)]
    · have hdx : 0 < ‖x - xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have hx_lt : ‖x - xStar‖ < r_V := by simpa [V, Metric.mem_ball, dist_eq_norm] using hx
      have hpow_le : ‖x - xStar‖ ^ (α - 1) ≤ (2 * K_pg * C_x)⁻¹ := by
        have h1 := Real.rpow_le_rpow hdx.le (hx_lt.le.trans (min_le_right _ _))
          (by linarith : 0 ≤ α - 1)
        rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith : α - 1 ≠ 0),
          Real.rpow_one] at h1
      calc C_x * ‖x - xStar‖ ^ α
          = C_x * (‖x - xStar‖ ^ (α - 1) * ‖x - xStar‖) := by
            conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hdx, Real.rpow_one]
        _ = (C_x * ‖x - xStar‖ ^ (α - 1)) * ‖x - xStar‖ := by ring
        _ ≤ (C_x * (2 * K_pg * C_x)⁻¹) * ‖x - xStar‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCx.le) hdx.le
        _ = (2 * K_pg)⁻¹ * ‖x - xStar‖ := by field_simp [hCx.ne', (by linarith : K_pg ≠ 0)]
  have hpg_step : ∀ x ∈ V_init, pgStep grad ψ LHat x ∈ V ∩ M ∧
      ‖pgStep grad ψ LHat x - xStar‖ ≤ K_pg * ‖x - xStar‖ := by
    intro x hx
    have hxV := hVinit_V hx
    have hxM : pgStep grad ψ LHat x ∈ M := (hV_sub hxV).2.1
    have hbd := hpg_bd x (hV_sub hxV).1
    have hx_lt : ‖x - xStar‖ < r_V / K_pg := by
      simpa [V_init, Metric.mem_ball, dist_eq_norm] using hx
    have hnext_lt : ‖pgStep grad ψ LHat x - xStar‖ < r_V :=
      hbd.trans_lt ((mul_lt_mul_of_pos_left hx_lt (by linarith)).trans_eq
        (mul_div_cancel₀ _ (by linarith : K_pg ≠ 0)))
    exact ⟨⟨by simpa [V, Metric.mem_ball, dist_eq_norm] using hnext_lt, hxM⟩, hbd⟩
  have hpull_mem : ∀ x ∈ V, x ∈ M → ∃ y ∈ U_safe, φ y = x := by
    intro x hx hxM
    obtain ⟨y, hy, hyx⟩ := hpull_sub ⟨(hV_sub hx).2.2, hxM⟩
    exact ⟨y, hy.2, hyx⟩
  have htssn_step : ∀ x xNext : E, x ∈ V → x ∈ M →
      IsStage2Step grad ψ LHat φ gφ U yStar c ρ_step false x xNext →
      xNext ∈ V_init ∩ M ∧ ‖xNext - xStar‖ ≤ C_tssn * ‖x - xStar‖ ^ α := by
    intro x xNext hxV hxM hstep
    rw [isStage2Step_iff] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    obtain ⟨y, hy_safe, hyx⟩ := hpull_mem x hxV hxM
    obtain ⟨y', hy'U, hy'x, hbranch⟩ := hstep
    have hy'y : y' = y := hφ_injOn hy'U (hUsafe_U hy_safe) (hy'x.trans hyx.symm)
    subst hy'y
    have hbd : ‖xNext - xStar‖ ≤ C_tssn * ‖x - xStar‖ ^ α ∧ xNext ∈ M := by
      rcases hbranch with ⟨rfl, rfl⟩ | ⟨hyne, B, hB_cl, q, hstop, rfl⟩
      · rw [hφ_eq, sub_self, norm_zero]
        exact ⟨mul_nonneg hCtssn.le (Real.rpow_nonneg (norm_nonneg _) _), hφ_eq ▸ hφ_M _ hy'U⟩
      · rw [hcl_eq y' (hUsafe_cl hy_safe), mem_singleton_iff] at hB_cl
        subst hB_cl
        obtain ⟨hyqU, hyq_bd⟩ := hyt y' (hUsafe_yt hy_safe) hyne q hstop
        have hyq_safe : y' + q ∈ U_safe := by
          have hy'_lt : ‖y' - yStar‖ < r_safe := by
            simpa [U_safe, Metric.mem_ball, dist_eq_norm] using hy_safe
          have hdy' : 0 < ‖y' - yStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hyne)
          have hpow_le : ‖y' - yStar‖ ^ (α - 1) ≤ (2 * C_d)⁻¹ := by
            have h1 := Real.rpow_le_rpow hdy'.le
              (hy'_lt.le.trans (min_le_right _ _)) (by linarith : 0 ≤ α - 1)
            rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith : α - 1 ≠ 0),
              Real.rpow_one] at h1
          have hhalf : C_d * ‖y' - yStar‖ ^ α ≤ (1 / 2 : ℝ) * ‖y' - yStar‖ := by
            calc C_d * ‖y' - yStar‖ ^ α
                = (C_d * ‖y' - yStar‖ ^ (α - 1)) * ‖y' - yStar‖ := by
                  conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hdy', Real.rpow_one]
                  ring
              _ ≤ (C_d * (2 * C_d)⁻¹) * ‖y' - yStar‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCd.le) hdy'.le
              _ = (1 / 2 : ℝ) * ‖y' - yStar‖ := by field_simp [hCd.ne']
          have hlt : ‖y' + q - yStar‖ < r_safe :=
            lt_of_le_of_lt (le_trans hyq_bd hhalf) (by linarith)
          simpa [U_safe, Metric.mem_ball, dist_eq_norm] using hlt
        have hlo := (hU₁_equiv y' (hUsafe_U₁ hy_safe)).1
        have hhi := (hU₁_equiv (y' + q) (hUsafe_U₁ hyq_safe)).2
        rw [hφ_eq, hyx] at hlo
        rw [hφ_eq] at hhi
        have hy_le : ‖y' - yStar‖ ≤ c_lo⁻¹ * ‖x - xStar‖ := by
          have := mul_le_mul_of_nonneg_left hlo (inv_nonneg.2 hc_lo.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hc_lo.ne', one_mul] at this
        have hpow_le := Real.rpow_le_rpow (norm_nonneg _) hy_le (by linarith : 0 ≤ α)
        rw [Real.mul_rpow (inv_nonneg.2 hc_lo.le) (norm_nonneg _)] at hpow_le
        refine ⟨?_, hφ_M _ hyqU⟩
        calc ‖φ (y' + q) - xStar‖
            ≤ c_hi * ‖y' + q - yStar‖ := hhi
          _ ≤ c_hi * (C_d * ‖y' - yStar‖ ^ α) := mul_le_mul_of_nonneg_left hyq_bd hc_hi.le
          _ ≤ c_hi * (C_d * (c_lo⁻¹ ^ α * ‖x - xStar‖ ^ α)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hCd.le) hc_hi.le
          _ = C_tssn * ‖x - xStar‖ ^ α := by dsimp only [C_tssn]; ring
    have hnext_lt : ‖xNext - xStar‖ < r_V / K_pg := by
      have h1 : C_tssn * ‖x - xStar‖ ^ α ≤ C_x * ‖x - xStar‖ ^ α :=
        mul_le_mul_of_nonneg_right hCtssn_le_Cx (Real.rpow_nonneg (norm_nonneg _) _)
      have h2 := hhalf_bd x hxV
      have hx_lt : ‖x - xStar‖ < r_V := by simpa [V, Metric.mem_ball, dist_eq_norm] using hxV
      calc ‖xNext - xStar‖ ≤ (2 * K_pg)⁻¹ * ‖x - xStar‖ := hbd.1.trans (h1.trans h2)
        _ < (2 * K_pg)⁻¹ * r_V := mul_lt_mul_of_pos_left hx_lt (by positivity)
        _ ≤ r_V / K_pg := by
          rw [show (2 * K_pg)⁻¹ * r_V = (1 / 2 : ℝ) * (r_V / K_pg) by ring]
          have : 0 < r_V / K_pg := div_pos hr_V (by linarith)
          linarith
    exact ⟨⟨by simpa [V_init, Metric.mem_ball, dist_eq_norm] using hnext_lt, hbd.2⟩, hbd.1⟩
  refine ⟨V_init, Metric.ball_mem_nhds xStar (div_pos hr_V (by linarith)), C_x, hCx,
    U_safe, hUsafe_yt, hUsafe_open, hyStar_safe,
    ⟨c_lo, hc_lo, c_hi, hc_hi, fun y hy ↦ hφ_eq ▸ hU₁_equiv y (hUsafe_U₁ hy)⟩,
    fun t₀ startPG x hx0 hiter ↦ ?_⟩
  have hflip_gen : ∀ n : ℕ,
      (decide (Even (n + 1)) == startPG) = !(decide (Even n) == startPG) := fun n ↦ by
    simp only [Nat.even_add_one, decide_not]
    cases decide (Even n) <;> cases startPG <;> rfl
  have hev0 : decide (Even 0) = true := by decide
  have hinv : ∀ k : ℕ,
      (if decide (Even k) == startPG then x (t₀ + k) ∈ V_init ∧ (1 ≤ k → x (t₀ + k) ∈ M)
       else x (t₀ + k) ∈ V ∩ M) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      by_cases hst : startPG = true
      · simp [hst, hx0]
      · have hst' : startPG = false := Bool.eq_false_iff.2 hst
        simp only [hst', hev0, Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
        have hstep0 := hiter t₀ le_rfl
        rw [Nat.sub_self, hev0, Bool.true_beq, hst', isStage2Step_iff] at hstep0
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep0
        obtain ⟨y, hyU, hyx, _⟩ := hstep0
        exact ⟨hVinit_V hx0, hyx ▸ hφ_M y hyU⟩
    | succ k ih =>
      have hstepk := hiter (t₀ + k) (by omega)
      rw [show (t₀ + k) - t₀ = k by omega] at hstepk
      rw [hflip_gen k]
      by_cases hk : (decide (Even k) == startPG) = true
      · simp only [hk, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at ih ⊢
        rw [hk, isStage2Step_iff] at hstepk
        simp only [↓reduceIte] at hstepk
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega, hstepk]
        exact (hpg_step _ ih.1).1
      · have hk' : (decide (Even k) == startPG) = false := Bool.eq_false_iff.2 hk
        simp only [hk', Bool.false_eq_true, ↓reduceIte, Bool.not_false] at ih ⊢
        rw [hk', isStage2Step_iff] at hstepk
        have htssn := (htssn_step (x (t₀ + k)) (x (t₀ + k + 1)) ih.1 ih.2 hstepk).1
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega]
        exact ⟨htssn.1, fun _ ↦ htssn.2⟩
  have hxV : ∀ t ≥ t₀, x t ∈ V := fun t ht ↦ by
    have hk := hinv (t - t₀)
    rw [show t₀ + (t - t₀) = t by omega] at hk
    by_cases h : (decide (Even (t - t₀)) == startPG) = true
    · simp only [h, ↓reduceIte] at hk; exact hVinit_V hk.1
    · simp only [Bool.eq_false_iff.2 h, Bool.false_eq_true, ↓reduceIte] at hk; exact hk.1
  have hxM : ∀ t ≥ t₀ + 1, x t ∈ M := fun t ht ↦ by
    have hk := hinv (t - t₀)
    rw [show t₀ + (t - t₀) = t by omega] at hk
    by_cases h : (decide (Even (t - t₀)) == startPG) = true
    · simp only [h, ↓reduceIte] at hk; exact hk.2 (by omega)
    · simp only [Bool.eq_false_iff.2 h, Bool.false_eq_true, ↓reduceIte] at hk; exact hk.2
  have hx_two : ∀ t ≥ t₀, ‖x (t + 2) - xStar‖ ≤ C_x * ‖x t - xStar‖ ^ α := fun t ht ↦ by
    have hk := hinv (t - t₀)
    rw [show t₀ + (t - t₀) = t by omega] at hk
    have hstep0 := hiter t ht
    have hstep1 := hiter (t + 1) (by omega)
    have hflip : (decide (Even (t + 1 - t₀)) == startPG) =
        !(decide (Even (t - t₀)) == startPG) := by
      rw [show t + 1 - t₀ = (t - t₀) + 1 by omega]
      exact hflip_gen (t - t₀)
    by_cases h : (decide (Even (t - t₀)) == startPG) = true
    · simp only [h, ↓reduceIte] at hk
      rw [h, isStage2Step_iff] at hstep0
      simp only [↓reduceIte] at hstep0
      have hpg := hpg_step (x t) hk.1
      rw [← hstep0] at hpg
      rw [hflip, h, Bool.not_true] at hstep1
      have htssn := (htssn_step (x (t + 1)) (x (t + 2)) hpg.1.1 hpg.1.2 hstep1).2
      have hpow_pg : ‖x (t + 1) - xStar‖ ^ α ≤ K_pg ^ α * ‖x t - xStar‖ ^ α := by
        rw [← Real.mul_rpow (by linarith) (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) hpg.2 (by linarith)
      calc ‖x (t + 2) - xStar‖ ≤ C_tssn * ‖x (t + 1) - xStar‖ ^ α := htssn
        _ ≤ C_tssn * (K_pg ^ α * ‖x t - xStar‖ ^ α) :=
            mul_le_mul_of_nonneg_left hpow_pg hCtssn.le
        _ = C_xA * ‖x t - xStar‖ ^ α := by
            dsimp only [C_xA, C_tssn]
            rw [Real.mul_rpow (inv_nonneg.2 hc_lo.le) (by linarith)]
            ring
        _ ≤ C_x * ‖x t - xStar‖ ^ α :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
    · have hf' : (decide (Even (t - t₀)) == startPG) = false := Bool.eq_false_iff.2 h
      simp only [hf', Bool.false_eq_true, ↓reduceIte] at hk
      rw [hf'] at hstep0
      have htssn := htssn_step (x t) (x (t + 1)) hk.1 hk.2 hstep0
      rw [hflip, hf', Bool.not_false, isStage2Step_iff] at hstep1
      simp only [↓reduceIte] at hstep1
      have hpg := hpg_step (x (t + 1)) htssn.1.1
      rw [← hstep1] at hpg
      calc ‖x (t + 2) - xStar‖ ≤ K_pg * ‖x (t + 1) - xStar‖ := hpg.2
        _ ≤ K_pg * (C_tssn * ‖x t - xStar‖ ^ α) :=
            mul_le_mul_of_nonneg_left htssn.2 (by linarith)
        _ = C_xB * ‖x t - xStar‖ ^ α := by dsimp only [C_xB]; ring
        _ ≤ C_x * ‖x t - xStar‖ ^ α :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hx_lim : Tendsto x atTop (𝓝 xStar) :=
    tendsto_nhds_of_twoStep_half_contraction fun t ht ↦
      (hx_two t ht).trans <| (hhalf_bd (x t) (hxV t ht)).trans <|
        mul_le_mul_of_nonneg_right
          ((inv_anti₀ (by norm_num) (by linarith : (2 : ℝ) ≤ 2 * K_pg)).trans_eq (by norm_num))
          (norm_nonneg _)
  exact ⟨hx_lim, hxM, fun t ht htM ↦ hpull_mem (x t) (hxV t ht) htM, hx_two⟩

private lemma local_grad_bounds_super
    {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {M : Set E} {xStar : E}
    {φ : Y → E} {gφ : Y → Y} {Bφ : Y → (Y →L[ℝ] Y)} {U : Set Y} {yStar : Y} {ζ : ℝ}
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
    (hsharp : SatisfiesManifoldSharpness
      (fun z ↦ TauCeti.compositeObj f ψ (φ z)) yStar U ζ (1 / 2)) :
    ∃ r₀ > (0 : ℝ), Metric.ball yStar r₀ ⊆ U ∧ ∃ L_K > (0 : ℝ),
      ∀ y ∈ Metric.ball yStar r₀, ζ * ‖y - yStar‖ ≤ ‖gφ y‖ ∧ ‖gφ y‖ ≤ L_K * ‖y - yStar‖ := by
  obtain ⟨C_H, hCH, hq⟩ := hquad
  have hg0 : gφ yStar = 0 := manifoldGrad_eq_zero_of_stationary hstat hf hps hφ_eq
    (eventually_of_mem (hU_open.mem_nhds hyStar) hφ_M) hφ_diff (hF yStar hyStar)
  obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.1 hU_open yStar hyStar
  let r₀ : ℝ := min R 1
  have hr₀ : 0 < r₀ := lt_min hR zero_lt_one
  have hball₀ : Metric.ball yStar r₀ ⊆ U :=
    (Metric.ball_subset_ball (min_le_left R 1)).trans hballR
  have hconv₀ : ConvexOn ℝ (Metric.ball yStar r₀) (fun z ↦ TauCeti.compositeObj f ψ (φ z)) :=
    convexOn_of_hessian_psd (convex_ball yStar r₀)
      (fun y hy ↦ hF y (hball₀ hy)) (fun y hy ↦ hB y (hball₀ hy))
      (fun y hy ↦ hpsd y (hball₀ hy))
  obtain ⟨hζ, hθ0, hθhalf, hsh⟩ := satisfiesManifoldSharpness_iff.1 hsharp
  have hsharp₀ : SatisfiesManifoldSharpness (fun z ↦ TauCeti.compositeObj f ψ (φ z))
      yStar (Metric.ball yStar r₀) ζ (1 / 2) :=
    satisfiesManifoldSharpness_iff.2 ⟨hζ, hθ0, hθhalf, fun y hy ↦ hsh y (hball₀ hy)⟩
  have hgrad_lo := norm_grad_ge_of_sharpness (Metric.mem_ball_self hr₀) hconv₀
    (fun y hy ↦ hF y (hball₀ hy)) hsharp₀
  let L_K : ℝ := ‖Bφ yStar‖ + C_H * r₀ + 1
  refine ⟨r₀, hr₀, hball₀, L_K, by positivity, fun y hy ↦ ⟨?_, ?_⟩⟩
  · have h := hgrad_lo y hy
    rwa [show (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  · have hd_lt : ‖y - yStar‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hrem : ‖gφ y - Bφ yStar (y - yStar)‖ ≤ C_H * ‖y - yStar‖ ^ 2 := by
      simpa [hg0] using hq y (hball₀ hy) yStar hyStar
    have htri : ‖gφ y‖ ≤ ‖gφ y - Bφ yStar (y - yStar)‖ + ‖Bφ yStar (y - yStar)‖ := by
      simpa [sub_add_cancel] using norm_add_le (gφ y - Bφ yStar (y - yStar)) (Bφ yStar (y - yStar))
    have hlin : ‖Bφ yStar (y - yStar)‖ ≤ ‖Bφ yStar‖ * ‖y - yStar‖ := (Bφ yStar).le_opNorm _
    have hsq : C_H * ‖y - yStar‖ ^ 2 ≤ (C_H * r₀) * ‖y - yStar‖ := by
      have h1 : C_H * ‖y - yStar‖ ≤ C_H * r₀ := mul_le_mul_of_nonneg_left hd_lt.le hCH
      calc C_H * ‖y - yStar‖ ^ 2 = (C_H * ‖y - yStar‖) * ‖y - yStar‖ := by ring
        _ ≤ (C_H * r₀) * ‖y - yStar‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    dsimp only [L_K]
    linarith [norm_nonneg (y - yStar)]

/-- **Theorem 6, Part 1 (`thm:super`, Eq. (27))**: under `ρ ∈ (0, 1]` and quadratic manifold
sharpness (`θHat = 1 / 2`), Stage 2 converges two-step superlinearly of order `1 + ρ` (and
quadratically when `ρ = 1`) in both iterate distance and manifold gradient norm. -/
theorem thm_super_part1 [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {M : Set E} {L LHat : ℝ} {xStar : E}
    {φ : Y → E} {gφ : Y → Y} {Bφ : Y → (Y →L[ℝ] Y)} {U : Set Y} {yStar : Y} {c ρ ζ : ℝ}
    (hψ : IsGammaZero ψ) (hLHat : 0 < LHat) (hf : IsLocallyLSmoothAt L f grad xStar)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M xStar)
    (hnod : SatisfiesNondegeneracy grad ψ xStar)
    (hparam : IsLocalParam φ M U yStar xStar)
    (hF : ∀ y ∈ U, HasFDerivAt (fun z ↦ TauCeti.compositeObj f ψ (φ z)) (innerSL ℝ (gφ y)) y)
    (hB : ∀ y ∈ U, HasFDerivAt gφ (Bφ y) y)
    (hquad : ∃ C_H ≥ (0 : ℝ), ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      ‖gφ y₁ - gφ y₂ - Bφ y₂ (y₁ - y₂)‖ ≤ C_H * ‖y₁ - y₂‖ ^ 2)
    (hpsd : ∀ y ∈ U, ∀ v : Y, 0 ≤ ⟪v, Bφ y v⟫_ℝ)
    (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hsharp : SatisfiesManifoldSharpness
      (fun z ↦ TauCeti.compositeObj f ψ (φ z)) yStar U ζ (1 / 2)) :
    ∃ V ∈ 𝓝 xStar, ∀ (t₀ : ℕ) (startPG : Bool) (x : ℕ → E),
      x t₀ ∈ V → x t₀ ∈ M → IsStage2Iterates grad ψ LHat φ gφ U yStar c ρ t₀ startPG x →
      Tendsto x atTop (𝓝 xStar) ∧
      (∀ t ≥ t₀, x t ∈ M) ∧
      (∃ C_x > (0 : ℝ), ∀ t ≥ t₀, ‖x (t + 2) - xStar‖ ≤ C_x * ‖x t - xStar‖ ^ (1 + ρ)) ∧
      (∃ C_g > (0 : ℝ), ∃ y : ℕ → Y, (∀ t ≥ t₀, y t ∈ U ∧ φ (y t) = x t) ∧
        ∀ t ≥ t₀, ‖gφ (y (t + 2))‖ ≤ C_g * ‖gφ (y t)‖ ^ (1 + ρ)) := by
  have hstat := hnod.zero_mem_compositeSubdiff
  have hf_deriv := hf.hasFDerivAt_self
  have hφ_diff := (isLocalParam_iff.1 hparam).2.2.2.1.differentiableAt (by decide)
  obtain ⟨hU_open, hyStar, hφ_eq, _, _, _, hφ_M, _⟩ := isLocalParam_iff.1 hparam
  obtain ⟨C_d, hCd, _, _, U_yt, hUyt_sub, hUyt_open, hyStar_yt, hyt⟩ :=
    lemma_yt_part1 hstat hf_deriv hps hU_open hyStar hφ_eq hφ_M
      hφ_diff hF hB hquad hpsd hc hρ0 hρ1 hsharp
  obtain ⟨r₀, hr₀, _hball₀, L_K, hLK, hgrad_bd⟩ :=
    local_grad_bounds_super hstat hf_deriv hps hU_open hyStar hφ_eq
      hφ_M hφ_diff hF hB hquad hpsd hsharp
  obtain ⟨V, hV, C_x, hCx, U_safe, hUsafe_sub, _, _, ⟨c_lo, hc_lo, c_hi, hc_hi, hφ_equiv⟩,
      hcore⟩ :=
    stage2_superlinear_core hψ hLHat hf hps hnod hparam hB hquad (by linarith : 1 < 1 + ρ)
      C_d hCd (U_yt ∩ Metric.ball yStar r₀) (Set.inter_subset_left.trans hUyt_sub)
      (hUyt_open.inter Metric.isOpen_ball) ⟨hyStar_yt, Metric.mem_ball_self hr₀⟩
      (fun y hy hyne q hstop ↦ let ⟨hu, hd, _⟩ := hyt y hy.1 hyne q hstop; ⟨hu, hd⟩)
  refine ⟨V, hV, fun t₀ startPG x hxV hxM0 hiter ↦ ?_⟩
  obtain ⟨hx_lim, hxM_succ, hx_pull, hx_two⟩ := hcore t₀ startPG x hxV hiter
  have hxM_all : ∀ t ≥ t₀, x t ∈ M := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hgt
    · exact hxM0
    · exact hxM_succ t hgt
  have hy_ex : ∀ t, ∃ yt : Y, t ≥ t₀ → yt ∈ U_safe ∧ φ yt = x t := fun t ↦ by
    by_cases ht : t ≥ t₀
    · obtain ⟨yt, hy_safe, hy_eq⟩ := hx_pull t ht (hxM_all t ht)
      exact ⟨yt, fun _ ↦ ⟨hy_safe, hy_eq⟩⟩
    · exact ⟨yStar, fun h ↦ absurd h ht⟩
  choose y hy_spec using hy_ex
  have hζ : 0 < ζ := (satisfiesManifoldSharpness_iff.1 hsharp).1
  let C_g : ℝ := L_K * c_lo⁻¹ * C_x * (c_hi * ζ⁻¹) ^ (1 + ρ)
  refine ⟨hx_lim, hxM_all, ⟨C_x, hCx, hx_two⟩, C_g, by positivity, y,
    fun t ht ↦ let ⟨hs, heq⟩ := hy_spec t ht; ⟨hUyt_sub (hUsafe_sub hs).1, heq⟩,
    fun t ht ↦ ?_⟩
  obtain ⟨hys, hyeq⟩ := hy_spec t ht
  obtain ⟨hy2s, hy2eq⟩ := hy_spec (t + 2) (by omega)
  have hg2 := (hgrad_bd (y (t + 2)) (hUsafe_sub hy2s).2).2
  have hg0 := (hgrad_bd (y t) (hUsafe_sub hys).2).1
  have hφ2 := (hφ_equiv (y (t + 2)) hy2s).1
  have hφ0 := (hφ_equiv (y t) hys).2
  rw [hy2eq] at hφ2
  rw [hyeq] at hφ0
  have hy2_le : ‖y (t + 2) - yStar‖ ≤ c_lo⁻¹ * ‖x (t + 2) - xStar‖ := by
    have := mul_le_mul_of_nonneg_left hφ2 (inv_nonneg.2 hc_lo.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc_lo.ne', one_mul] at this
  have hy0_le : ‖y t - yStar‖ ≤ ζ⁻¹ * ‖gφ (y t)‖ := by
    have := mul_le_mul_of_nonneg_left hg0 (inv_nonneg.2 hζ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hζ.ne', one_mul] at this
  have hx0_le : ‖x t - xStar‖ ≤ (c_hi * ζ⁻¹) * ‖gφ (y t)‖ := by
    calc ‖x t - xStar‖ ≤ c_hi * ‖y t - yStar‖ := hφ0
      _ ≤ c_hi * (ζ⁻¹ * ‖gφ (y t)‖) := mul_le_mul_of_nonneg_left hy0_le hc_hi.le
      _ = (c_hi * ζ⁻¹) * ‖gφ (y t)‖ := by ring
  have hx0_pow : ‖x t - xStar‖ ^ (1 + ρ) ≤ (c_hi * ζ⁻¹) ^ (1 + ρ) * ‖gφ (y t)‖ ^ (1 + ρ) := by
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hx0_le (by linarith)
  calc ‖gφ (y (t + 2))‖ ≤ L_K * ‖y (t + 2) - yStar‖ := hg2
    _ ≤ L_K * (c_lo⁻¹ * ‖x (t + 2) - xStar‖) := mul_le_mul_of_nonneg_left hy2_le hLK.le
    _ ≤ L_K * (c_lo⁻¹ * (C_x * ‖x t - xStar‖ ^ (1 + ρ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hx_two t ht) (inv_nonneg.2 hc_lo.le))
          hLK.le
    _ ≤ L_K * (c_lo⁻¹ * (C_x * ((c_hi * ζ⁻¹) ^ (1 + ρ) * ‖gφ (y t)‖ ^ (1 + ρ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx0_pow
          hCx.le) (inv_nonneg.2 hc_lo.le)) hLK.le
    _ = C_g * ‖gφ (y t)‖ ^ (1 + ρ) := by dsimp only [C_g]; ring

/-- **Theorem 6, Part 2 (`thm:super`)**: for `ρ = 69 / 100` and manifold sharpness exponent
`θHat ≥ 3 / 8`, Stage 2 converges two-step superlinearly (`‖x (t + 2) - xStar‖ = o(‖x t - xStar‖)`)
without assuming `x t₀ ∈ M`. -/
theorem thm_super_part2 [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {M : Set E} {L LHat : ℝ} {xStar : E}
    {φ : Y → E} {gφ : Y → Y} {Bφ : Y → (Y →L[ℝ] Y)} {U : Set Y} {yStar : Y} {c ζ θHat : ℝ}
    (hψ : IsGammaZero ψ) (hLHat : 0 < LHat) (hf : IsLocallyLSmoothAt L f grad xStar)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M xStar)
    (hnod : SatisfiesNondegeneracy grad ψ xStar)
    (hparam : IsLocalParam φ M U yStar xStar)
    (hF : ∀ y ∈ U, HasFDerivAt (fun z ↦ TauCeti.compositeObj f ψ (φ z)) (innerSL ℝ (gφ y)) y)
    (hB : ∀ y ∈ U, HasFDerivAt gφ (Bφ y) y)
    (hquad : ∃ C_H ≥ (0 : ℝ), ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      ‖gφ y₁ - gφ y₂ - Bφ y₂ (y₁ - y₂)‖ ≤ C_H * ‖y₁ - y₂‖ ^ 2)
    (hpsd : ∀ y ∈ U, ∀ v : Y, 0 ≤ ⟪v, Bφ y v⟫_ℝ)
    (hc : 0 < c) (hθ_lo : (3 / 8 : ℝ) ≤ θHat)
    (hsharp : SatisfiesManifoldSharpness
      (fun z ↦ TauCeti.compositeObj f ψ (φ z)) yStar U ζ θHat) :
    ∃ V ∈ 𝓝 xStar, ∀ (t₀ : ℕ) (startPG : Bool) (x : ℕ → E),
      x t₀ ∈ V → IsStage2Iterates grad ψ LHat φ gφ U yStar c (69 / 100) t₀ startPG x →
      Tendsto x atTop (𝓝 xStar) ∧
      (∀ t ≥ t₀ + 1, x t ∈ M) ∧
      Asymptotics.IsLittleO atTop (fun t ↦ x (t + 2) - xStar) (fun t ↦ x t - xStar) := by
  have hstat := hnod.zero_mem_compositeSubdiff
  have hf_deriv := hf.hasFDerivAt_self
  obtain ⟨hU_open, hyStar, hφ_eq, hφ_c2, _, _, hφ_M, _⟩ := isLocalParam_iff.1 hparam
  have hφ_diff := hφ_c2.differentiableAt (by decide)
  obtain ⟨⟨C_d, hCd, _, _, U_yt, hUyt_sub, hUyt_open, hyStar_yt, hyt⟩, _⟩ :=
    lemma_yt_part2 hstat hf_deriv hps hU_open hyStar hφ_eq hφ_M
      hφ_diff hF hB hquad hpsd hc hθ_lo hsharp
  obtain ⟨V, hV, C_x, hCx, _, _, _, _, _, hcore⟩ :=
    stage2_superlinear_core hψ hLHat hf hps hnod hparam hB hquad
      (by norm_num : (1 : ℝ) < 1014 / 1000) C_d hCd U_yt hUyt_sub hUyt_open hyStar_yt
      (fun y hy hyne q hstop ↦ let ⟨hu, hd, _⟩ := hyt y hy hyne q hstop; ⟨hu, hd⟩)
  refine ⟨V, hV, fun t₀ startPG x hxV hiter ↦ ?_⟩
  obtain ⟨hx_lim, hxM_succ, _, hx_two⟩ := hcore t₀ startPG x hxV hiter
  refine ⟨hx_lim, hxM_succ, Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_⟩
  let δ : ℝ := (ε / C_x) ^ (1000 / 14 : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hCx) _
  have hnorm_lim : Tendsto (fun t ↦ ‖x t - xStar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hx_lim
  have hev_lt : ∀ᶠ t in atTop, ‖x t - xStar‖ < δ :=
    (hnorm_lim.eventually (Metric.ball_mem_nhds 0 hδ)).mono fun _ hy ↦ by
      simpa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hy
  filter_upwards [eventually_ge_atTop t₀, hev_lt] with t ht hlt
  rcases eq_or_ne (x t) xStar with hxt | hxt
  · have h0 : ‖x t - xStar‖ = 0 := by rw [hxt, sub_self, norm_zero]
    calc ‖x (t + 2) - xStar‖ ≤ C_x * ‖x t - xStar‖ ^ (1014 / 1000 : ℝ) := hx_two t ht
      _ = 0 := by rw [h0, Real.zero_rpow (by norm_num), mul_zero]
      _ = ε * ‖x t - xStar‖ := by rw [h0, mul_zero]
  · have hd : 0 < ‖x t - xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hxt)
    have hpow_le : ‖x t - xStar‖ ^ (14 / 1000 : ℝ) ≤ ε / C_x := by
      have h1 := Real.rpow_le_rpow hd.le hlt.le (by norm_num : (0 : ℝ) ≤ 14 / 1000)
      rwa [← Real.rpow_mul (div_pos hε hCx).le,
        show (1000 / 14 : ℝ) * (14 / 1000 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hsplit : ‖x t - xStar‖ ^ (1014 / 1000 : ℝ) =
        ‖x t - xStar‖ ^ (14 / 1000 : ℝ) * ‖x t - xStar‖ := by
      rw [show (1014 / 1000 : ℝ) = 14 / 1000 + 1 by norm_num, Real.rpow_add hd, Real.rpow_one]
    calc ‖x (t + 2) - xStar‖ ≤ C_x * ‖x t - xStar‖ ^ (1014 / 1000 : ℝ) := hx_two t ht
      _ = (C_x * ‖x t - xStar‖ ^ (14 / 1000 : ℝ)) * ‖x t - xStar‖ := by rw [hsplit]; ring
      _ ≤ (C_x * (ε / C_x)) * ‖x t - xStar‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCx.le) hd.le
      _ = ε * ‖x t - xStar‖ := by rw [mul_div_cancel₀ _ hCx.ne']

end Theorem6

/-! ### Section 6: Remark 1 (Finite Termination of PCG in `d` Steps) -/

section Remark1

/-- **Remark 1 (lines 2560-2572)**: for symmetric positive-definite
`H, K : Matrix (Fin d) (Fin d) ℝ`, PCG computes the exact solution of `H q = -g` in `d` steps,
hence satisfies Eq. (26) for every `ρ : ℝ`. -/
theorem pcg_newton_exact_in_dim_steps {d : ℕ}
    {H K : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (hK : K.PosDef)
    (g q₀ : EuclideanSpace ℝ (Fin d)) :
    let q_d := H.pcgIterate K (-g) q₀ d
    H.toEuclideanLin q_d + g = 0 ∧
      ∀ ρ : ℝ, ‖H.toEuclideanLin q_d + g‖ ≤ (1 / 10 : ℝ) * min ‖g‖ (‖g‖ ^ (1 + ρ)) := by
  intro q_d; let S := CFC.sqrt K
  have hS : IsUnit S.det := (by
    rw [show S = CFC.sqrt K from rfl, hK.posSemidef.det_sqrt,
      RCLike.sqrt_of_nonneg hK.posSemidef.det_nonneg]
    exact (Real.sqrt_pos.mpr hK.det_pos).ne' : S.det ≠ 0).isUnit
  have hHu : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH.isUnit
  have hHhat_inv : (H.pcgPrecondMatrix K)⁻¹ = S⁻¹ * H⁻¹ * S⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [Matrix.pcgPrecondMatrix_def, show S * H * S * (S⁻¹ * H⁻¹ * S⁻¹) =
        S * (H * ((S * S⁻¹) * H⁻¹)) * S⁻¹ by simp only [Matrix.mul_assoc],
      Matrix.mul_nonsing_inv S hS, Matrix.one_mul, Matrix.mul_nonsing_inv H hHu,
      Matrix.mul_one, Matrix.mul_nonsing_inv S hS]
  have hmul : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)),
      (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := fun A B v ↦ by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hres : H.toEuclideanLin q_d + g = 0 := by
    have hq_eq : q_d = H⁻¹.toEuclideanLin (-g) := by
      dsimp only [q_d]
      rw [Matrix.pcgIterate_def, Matrix.cgIterate_eq_of_card_le
        (Matrix.posDef_pcgPrecondMatrix hH hK) (S.toEuclideanLin (-g))
        (S⁻¹.toEuclideanLin q₀) (by simp : Fintype.card (Fin d) ≤ d), hHhat_inv, ← hmul, ← hmul]
      change (S * (S⁻¹ * H⁻¹ * S⁻¹) * S).toEuclideanLin (-g) = H⁻¹.toEuclideanLin (-g)
      rw [show S * (S⁻¹ * H⁻¹ * S⁻¹) * S = (S * S⁻¹) * H⁻¹ * (S⁻¹ * S) by
        simp only [Matrix.mul_assoc], Matrix.mul_nonsing_inv S hS, Matrix.nonsing_inv_mul S hS,
        Matrix.one_mul, Matrix.mul_one]
    rw [hq_eq, ← hmul, Matrix.mul_nonsing_inv H hHu]; simp [Matrix.toEuclideanLin]
  exact ⟨hres, fun ρ ↦ by
    rw [hres, norm_zero]
    exact mul_nonneg (by norm_num) (le_min (norm_nonneg g) (Real.rpow_nonneg (norm_nonneg g) _))⟩

end Remark1

end Papers.arxiv_2012_02522
