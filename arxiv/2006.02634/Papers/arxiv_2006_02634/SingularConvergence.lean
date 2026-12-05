module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Hang Xiao, Jia-hui Lv,
   "Continuation Newton methods with the residual trust-region time-stepping scheme for
   nonlinear equations", arXiv:2006.02634, https://arxiv.org/abs/2006.02634. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_02634.FlowAndConservation
public import PaperLib.Optimization.TrustRegion.ConvergenceRate

/-!
# Singular Jacobian Convergence Analysis (`arXiv:2006.02634`)

Formalizes Section 3 (second half) of Xin-long Luo, Hang Xiao, and Jia-hui Lv, *Continuation Newton
methods with the residual trust-region time-stepping scheme for nonlinear equations*
(`arXiv:2006.02634`, `ptctrnle.tex`), establishing global and local superlinear convergence of
Algorithm CNMTr when the Jacobian `J(x)` is singular due to a linear conservation law
`⟪c, F(x)⟫ = 0` and satisfies a one-sided Lipschitz condition on the orthogonal subspace
`S_c = {y | ⟪c, y⟫ = 0}`.

## Main declarations

- `HasOneSidedLipschitzOnSubspace`: one-sided Lipschitz condition `⟪y, J(x) y⟫ ≤ -ν ‖y‖²` on
  `S_c = {y | ⟪c, y⟫ = 0}` (eq. (60)).
- `shiftedNegJacobian_injective_of_oneSidedLipschitz`,
  `shiftedNegJacobian_bijective_of_oneSidedLipschitz`,
  `regNewtonStep_mem_orthogonalComplementLine`,
  `singular_shiftedNegJacobian_nonsingular_and_orthogonal`: Property 2 on nonsingularity of
  `μ I - J(x)` for `μ > 0` and orthogonality `⟪c, s_k⟫ = 0` (eqs. (61)–(64)).
- `regNewtonStep_norm_le_of_oneSidedLipschitz`, `singular_predicted_reduction_lower_bound`:
  Lemma 3 bounding `‖s_k‖` and the predicted residual reduction
  `‖F(x_k)‖ - ‖F(x_k) + J(x_k) s_k‖` (eqs. (65)–(69)).
- `singular_trustRegionRatio_accuracy`, `singular_stepSize_lower_bound`:
  Lemma 4 on `|1 - ρ_k|` and the uniform positive lower bound `Δt_k ≥ δ_s > 0` (eqs. (70)–(74)).
- `singular_residual_norm_tendsto_zero`: Theorem 3 showing `liminf_{k → ∞} ‖F(x_k)‖ = 0` and
  `lim_{k → ∞} ‖F(x_k)‖ = 0` (eq. (75)).
- `singular_local_limit_and_orthogonal`, `singular_local_stepSize_tendsto_atTop`,
  `singular_local_linear_convergence`, `singular_local_superlinear_convergence`,
  `singular_local_superlinear_convergence_full`, `singular_local_convergesQSuperlinearlyTo`:
  Theorem 4 on `Δt_k → ∞`, linear convergence, and superlinear convergence to a cluster point `x*`
  (eqs. (76)–(86)).

## Source correspondence

- Section 3 (eq. (60), Property 2, eqs. (61)–(64)): `HasOneSidedLipschitzOnSubspace`,
  `shiftedNegJacobian_injective_of_oneSidedLipschitz`,
  `shiftedNegJacobian_bijective_of_oneSidedLipschitz`,
  `regNewtonStep_mem_orthogonalComplementLine`,
  `singular_shiftedNegJacobian_nonsingular_and_orthogonal`.
- Section 3 (Lemma 3, eqs. (65)–(69)): `regNewtonStep_norm_le_of_oneSidedLipschitz`,
  `singular_predicted_reduction_lower_bound`.
- Section 3 (Lemma 4, eqs. (70)–(74)): `singular_trustRegionRatio_accuracy`,
  `singular_stepSize_lower_bound`.
- Section 3 (Theorem 3, eq. (75)): `singular_residual_norm_tendsto_zero`.
- Section 3 (Theorem 4, eqs. (76)–(86)): `singular_local_limit_and_orthogonal`,
  `singular_local_stepSize_tendsto_atTop`, `singular_local_linear_convergence`,
  `singular_local_superlinear_convergence`, `singular_local_superlinear_convergence_full`,
  `singular_local_convergesQSuperlinearlyTo`.
-/

public section

namespace Papers.arxiv_2006_02634

section OneSidedLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equation `\eqref{OSLC}`: `J(x) = fderiv ℝ F x` satisfies the one-sided Lipschitz condition
with constant `ν` on the orthogonal subspace `S_c = {y | ⟪c, y⟫_ℝ = 0}` when
`⟪y, J(x) y⟫_ℝ ≤ -ν ‖y‖²` for all `x` and all `y ∈ S_c`. -/
def HasOneSidedLipschitzOnSubspace (F : E → E) (c : E) (nu : ℝ) : Prop :=
  ∀ x y : E, inner ℝ c y = 0 → inner ℝ y (fderiv ℝ F x y) ≤ -nu * ‖y‖ ^ 2

@[simp]
theorem hasOneSidedLipschitzOnSubspace_iff (F : E → E) (c : E) (nu : ℝ) :
    HasOneSidedLipschitzOnSubspace F c nu ↔
      ∀ x y : E, inner ℝ c y = 0 → inner ℝ y (fderiv ℝ F x y) ≤ -nu * ‖y‖ ^ 2 :=
  Iff.rfl

theorem hasOneSidedLipschitzOnSubspace_apply {F : E → E} {c : E} {nu : ℝ}
    (h : HasOneSidedLipschitzOnSubspace F c nu) (x y : E) (hy : inner ℝ c y = 0) :
    inner ℝ y (fderiv ℝ F x y) ≤ -nu * ‖y‖ ^ 2 :=
  h x y hy

end OneSidedLipschitz

section PropertyPrononsig

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem shiftedNegJacobian_inner_self_ge {F : E → E} {c : E} {x y : E} (mu : ℝ) {nu : ℝ}
    (hoslc : ∀ z : E, inner ℝ c z = 0 → inner ℝ z (fderiv ℝ F x z) ≤ -nu * ‖z‖ ^ 2)
    (hy : inner ℝ c y = 0) :
    (mu + nu) * ‖y‖ ^ 2 ≤ inner ℝ y (shiftedNegJacobian F x mu y) := by
  have h1 := hoslc y hy
  rw [shiftedNegJacobian_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

/-- Property  (part 1a, `\eqref{ASINJX}`): under the linear conservation law
`⟪c, F x⟫ = 0` and the one-sided Lipschitz condition on `S_c`, the operator `μ I - J(x)` is
injective for every `μ > 0`. -/
theorem shiftedNegJacobian_injective_of_oneSidedLipschitz {F : E → E} {c : E} {x : E} {mu nu : ℝ}
    (hcons : HasLinearConservationLaw F c) (hF : DifferentiableAt ℝ F x) (hnu : 0 < nu)
    (hoslc : ∀ y : E, inner ℝ c y = 0 → inner ℝ y (fderiv ℝ F x y) ≤ -nu * ‖y‖ ^ 2)
    (hmu : 0 < mu) :
    Function.Injective (shiftedNegJacobian F x mu) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have horth_J := hasLinearConservationLaw_fderiv hcons hF y
  have horth_op : inner ℝ c (shiftedNegJacobian F x mu y) = 0 := by rw [hy, inner_zero_right]
  rw [shiftedNegJacobian_apply, inner_sub_right, inner_smul_right, horth_J, sub_zero] at horth_op
  have hcy : inner ℝ c y = 0 := (mul_eq_zero.mp horth_op).resolve_left hmu.ne'
  have hcoerc := shiftedNegJacobian_inner_self_ge mu hoslc hcy
  rw [hy, inner_zero_right] at hcoerc
  have hpos : 0 < mu + nu := add_pos hmu hnu
  have hsq_le : ‖y‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖y‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg ‖y‖)))

/-- Property  (part 1b): in a finite-dimensional real inner product space,
`μ I - J(x)` is bijective for every `μ > 0`. -/
theorem shiftedNegJacobian_bijective_of_oneSidedLipschitz [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {x : E} {mu nu : ℝ}
    (hcons : HasLinearConservationLaw F c) (hF : DifferentiableAt ℝ F x) (hnu : 0 < nu)
    (hoslc : ∀ y : E, inner ℝ c y = 0 → inner ℝ y (fderiv ℝ F x y) ≤ -nu * ‖y‖ ^ 2)
    (hmu : 0 < mu) :
    Function.Bijective (shiftedNegJacobian F x mu) :=
  bijective_of_injective_finiteDimensional (shiftedNegJacobian F x mu)
    (shiftedNegJacobian_injective_of_oneSidedLipschitz hcons hF hnu hoslc hmu)

/-- Property  (part 2, `\eqref{SK}`–`\eqref{SKNULLC}`): any step `s` solving
`(μ I - J(x)) s = (Δt / (1 + Δt)) • F x` with `μ > 0` satisfies `⟪c, s⟫ = 0`, i.e.
`s ∈ orthogonalComplementLine c`. -/
theorem regNewtonStep_mem_orthogonalComplementLine {F : E → E} {c : E} {x s : E}
    (hcons : HasLinearConservationLaw F c) (hF : DifferentiableAt ℝ F x)
    {mu dt : ℝ} (hmu : 0 < mu)
    (hs : shiftedNegJacobian F x mu s = (dt / (1 + dt)) • F x) :
    inner ℝ c s = 0 ∧ s ∈ orthogonalComplementLine c := by
  have horth := regNewtonStep_orthogonal hcons hF hmu.ne' hs
  exact ⟨horth, (mem_orthogonalComplementLine_iff c s).mpr horth⟩

/-- Property  combined statement on a finite-dimensional real inner product
space. -/
theorem singular_shiftedNegJacobian_nonsingular_and_orthogonal [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {x : E} {mu nu : ℝ}
    (hcons : HasLinearConservationLaw F c) (hF : DifferentiableAt ℝ F x) (hnu : 0 < nu)
    (hoslc : ∀ y : E, inner ℝ c y = 0 → inner ℝ y (fderiv ℝ F x y) ≤ -nu * ‖y‖ ^ 2)
    (hmu : 0 < mu) :
    Function.Bijective (shiftedNegJacobian F x mu) ∧
      ∀ (s : E) (dt : ℝ), shiftedNegJacobian F x mu s = (dt / (1 + dt)) • F x →
        inner ℝ c s = 0 ∧ s ∈ orthogonalComplementLine c :=
  ⟨shiftedNegJacobian_bijective_of_oneSidedLipschitz hcons hF hnu hoslc hmu,
    fun _ _ hs ↦ regNewtonStep_mem_orthogonalComplementLine hcons hF hmu hs⟩

end PropertyPrononsig

section PredictedReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lemma  (part 1, `\eqref{SKJKLEFK}`, `\eqref{SKLESFK}`): upper bound on
the regularized continuation Newton step norm `‖s‖ ≤ (1 / (μ + ν)) (Δt / (1 + Δt)) ‖F(x)‖`. -/
theorem regNewtonStep_norm_le_of_oneSidedLipschitz {F : E → E} {c : E} {x s : E} {mu nu dt : ℝ}
    (hcons : HasLinearConservationLaw F c) (hF : DifferentiableAt ℝ F x) (hnu : 0 < nu)
    (hoslc : ∀ y : E, inner ℝ c y = 0 → inner ℝ y (fderiv ℝ F x y) ≤ -nu * ‖y‖ ^ 2)
    (hmu : 0 < mu) (hdt : 0 < dt)
    (hs : shiftedNegJacobian F x mu s = (dt / (1 + dt)) • F x) :
    ‖s‖ ≤ (1 / (mu + nu)) * (dt / (1 + dt)) * ‖F x‖ := by
  have hcs : inner ℝ c s = 0 := (regNewtonStep_mem_orthogonalComplementLine hcons hF hmu hs).1
  have hcoerc := shiftedNegJacobian_inner_self_ge mu hoslc hcs
  have hinner_eq : inner ℝ s (shiftedNegJacobian F x mu s) =
      (dt / (1 + dt)) * inner ℝ s (F x) := by rw [hs, inner_smul_right]
  have hratio_nonneg : 0 ≤ dt / (1 + dt) := div_nonneg hdt.le (by linarith)
  have hquad : (mu + nu) * ‖s‖ ^ 2 ≤ (dt / (1 + dt)) * (‖s‖ * ‖F x‖) := by
    calc
      (mu + nu) * ‖s‖ ^ 2 ≤ inner ℝ s (shiftedNegJacobian F x mu s) := hcoerc
      _ = (dt / (1 + dt)) * inner ℝ s (F x) := hinner_eq
      _ ≤ (dt / (1 + dt)) * (‖s‖ * ‖F x‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm s (F x)) hratio_nonneg
  have hpos : 0 < mu + nu := add_pos hmu hnu
  by_cases hsnorm : ‖s‖ = 0
  · rw [hsnorm]
    exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr hpos.le) hratio_nonneg) (norm_nonneg _)
  · have hspos : 0 < ‖s‖ := lt_of_le_of_ne (norm_nonneg s) (Ne.symm hsnorm)
    have hlin : (mu + nu) * ‖s‖ ≤ (dt / (1 + dt)) * ‖F x‖ := by nlinarith
    calc
      ‖s‖ = ((mu + nu) * ‖s‖) / (mu + nu) := by field_simp [hpos.ne']
      _ ≤ ((dt / (1 + dt)) * ‖F x‖) / (mu + nu) := div_le_div_of_nonneg_right hlin hpos.le
      _ = (1 / (mu + nu)) * (dt / (1 + dt)) * ‖F x‖ := by ring

private theorem singular_predicted_reduction_ge_mu {F : E → E} {c : E} {x s : E} {mu nu dt : ℝ}
    (hcons : HasLinearConservationLaw F c) (hF : DifferentiableAt ℝ F x) (hnu : 0 < nu)
    (hoslc : ∀ y : E, inner ℝ c y = 0 → inner ℝ y (fderiv ℝ F x y) ≤ -nu * ‖y‖ ^ 2)
    (hmu : 0 < mu) (hdt : 0 < dt)
    (hs : shiftedNegJacobian F x mu s = (dt / (1 + dt)) • F x) :
    (nu / (mu + nu)) * (dt / (1 + dt)) * ‖F x‖ ≤ ‖F x‖ - ‖F x + fderiv ℝ F x s‖ := by
  have hdt1 : 1 + dt ≠ 0 := by linarith
  have hpos : 0 < mu + nu := add_pos hmu hnu
  have hstep_norm := regNewtonStep_norm_le_of_oneSidedLipschitz hcons hF hnu hoslc hmu hdt hs
  have hlin_eq : F x + fderiv ℝ F x s = (1 / (1 + dt)) • F x + mu • s := by
    rw [shiftedNegJacobian_apply] at hs
    have hJ : fderiv ℝ F x s = mu • s - (dt / (1 + dt)) • F x := by
      calc
        fderiv ℝ F x s = mu • s - (mu • s - fderiv ℝ F x s) := by abel
        _ = mu • s - (dt / (1 + dt)) • F x := by rw [hs]
    rw [hJ]
    have hcoeff : (1 : ℝ) - dt / (1 + dt) = 1 / (1 + dt) := by
      field_simp [hdt1]
      ring
    calc
      F x + (mu • s - (dt / (1 + dt)) • F x)
          = ((1 : ℝ) - dt / (1 + dt)) • F x + mu • s := by
            rw [sub_smul, one_smul]
            abel
      _ = (1 / (1 + dt)) • F x + mu • s := by rw [hcoeff]
  have hnorm_lin : ‖F x + fderiv ℝ F x s‖ ≤
      (1 / (1 + dt)) * ‖F x‖ + mu * ((1 / (mu + nu)) * (dt / (1 + dt)) * ‖F x‖) := by
    rw [hlin_eq]
    calc
      ‖(1 / (1 + dt)) • F x + mu • s‖
          ≤ ‖(1 / (1 + dt)) • F x‖ + ‖mu • s‖ := norm_add_le _ _
      _ = (1 / (1 + dt)) * ‖F x‖ + mu * ‖s‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (by linarith)),
            Real.norm_of_nonneg hmu.le]
      _ ≤ (1 / (1 + dt)) * ‖F x‖ + mu * ((1 / (mu + nu)) * (dt / (1 + dt)) * ‖F x‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hstep_norm hmu.le)
  have halg : (1 : ℝ) - 1 / (1 + dt) - mu * ((1 / (mu + nu)) * (dt / (1 + dt))) =
      (nu / (mu + nu)) * (dt / (1 + dt)) := by
    field_simp [hdt1, hpos.ne']
    ring
  calc
    (nu / (mu + nu)) * (dt / (1 + dt)) * ‖F x‖
        = ((1 : ℝ) - 1 / (1 + dt) - mu * ((1 / (mu + nu)) * (dt / (1 + dt)))) * ‖F x‖ := by
          rw [halg]
    _ = ‖F x‖ - ((1 / (1 + dt)) * ‖F x‖ + mu * ((1 / (mu + nu)) * (dt / (1 + dt)) * ‖F x‖)) := by
          ring
    _ ≤ ‖F x‖ - ‖F x + fderiv ℝ F x s‖ := sub_le_sub_left hnorm_lin _

/-- Lemma  (part 2, `\eqref{LINAPPFK1}`, `\eqref{FKMINFKJSK}`,
`\eqref{SJPRERED}`): predicted reduction lower bound
`c_s * (Δt / (1 + Δt)) * ‖F(x)‖ ≤ ‖F(x)‖ - ‖F(x) + J(x) s‖` with `c_s = ν / (c_ε + ν) ∈ (0, 1)`. -/
theorem singular_predicted_reduction_lower_bound {F : E → E} {c : E} {x s : E}
    {mu cEps nu dt : ℝ}
    (hcons : HasLinearConservationLaw F c) (hF : DifferentiableAt ℝ F x) (hnu : 0 < nu)
    (hoslc : ∀ y : E, inner ℝ c y = 0 → inner ℝ y (fderiv ℝ F x y) ≤ -nu * ‖y‖ ^ 2)
    (hmu : 0 < mu) (hmu_le : mu ≤ cEps) (hdt : 0 < dt)
    (hs : shiftedNegJacobian F x mu s = (dt / (1 + dt)) • F x) :
    let cs := nu / (cEps + nu)
    0 < cs ∧ cs < 1 ∧ cs * (dt / (1 + dt)) * ‖F x‖ ≤ ‖F x‖ - ‖F x + fderiv ℝ F x s‖ := by
  intro cs
  have hden_pos : 0 < cEps + nu := by linarith
  have hle_mu : cs ≤ nu / (mu + nu) :=
    div_le_div_of_nonneg_left hnu.le (add_pos hmu hnu) (by linarith)
  have hratio_nonneg : 0 ≤ dt / (1 + dt) := div_nonneg hdt.le (by linarith)
  refine ⟨div_pos hnu hden_pos, (div_lt_one hden_pos).mpr (by linarith), ?_⟩
  calc
    cs * (dt / (1 + dt)) * ‖F x‖
        ≤ (nu / (mu + nu)) * (dt / (1 + dt)) * ‖F x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle_mu hratio_nonneg) (norm_nonneg _)
    _ ≤ ‖F x‖ - ‖F x + fderiv ℝ F x s‖ :=
          singular_predicted_reduction_ge_mu hcons hF hnu hoslc hmu hdt hs

private theorem cnmtrSeq_singular_bijective_and_trialStep [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {nu : ℝ}
    (hcons : HasLinearConservationLaw F c) (hF : ∀ x : E, DifferentiableAt ℝ F x)
    (hnu : 0 < nu) (hoslc : HasOneSidedLipschitzOnSubspace F c nu)
    (sched : TrustRegionSchedule) (x₀ : E) (k : ℕ) :
    let it := cnmtrSeq F sched x₀ k
    0 < it.currentMu sched ∧ it.currentMu sched ≤ sched.cEps ∧
      Function.Bijective (shiftedNegJacobian F it.point (it.currentMu sched)) ∧
      shiftedNegJacobian F it.point (it.currentMu sched) (it.trialStep F sched) =
        (it.stepSize / (1 + it.stepSize)) • F it.point := by
  intro it
  have hmu := cnmtrSeq_currentMu_pos_and_le F sched x₀ k
  have hbij_all : ∀ j ≤ k, ∀ mu : ℝ, 0 < mu → mu ≤ sched.cEps →
      Function.Bijective (shiftedNegJacobian F (cnmtrSeq F sched x₀ j).point mu) :=
    fun j _ mu hmu_pos _ ↦
      shiftedNegJacobian_bijective_of_oneSidedLipschitz hcons (hF _) hnu (hoslc _) hmu_pos
  exact ⟨hmu.1, hmu.2, hbij_all k le_rfl _ hmu.1 hmu.2,
    it.shiftedNegJacobian_trialStep F sched (cnmtrSeq_predictor_eq F sched x₀ k hbij_all)⟩

end PredictedReduction

section TimeStepLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lemma  (part 1, `\eqref{SLIPAPUB}`, `\eqref{FXK1JXKSK}`, `\eqref{SESTRHO}`):
at any iterate `x_k` with `F(x_k) ≠ 0`, the trust-region ratio satisfies
`|1 - ρ_k| ≤ (L / (2 ν²)) (Δt_k / (1 + Δt_k)) ‖F(x_k)‖`. -/
theorem singular_trustRegionRatio_accuracy [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {nu : ℝ} {L : NNReal}
    (hF : ∀ x : E, DifferentiableAt ℝ F x) (hlip : LipschitzWith L (fderiv ℝ F))
    (hcons : HasLinearConservationLaw F c) (hnu : 0 < nu)
    (hoslc : HasOneSidedLipschitzOnSubspace F c nu)
    (sched : TrustRegionSchedule) (x₀ : E) (k : ℕ)
    (hFx : F (cnmtrSeq F sched x₀ k).point ≠ 0) :
    let it := cnmtrSeq F sched x₀ k
    |1 - trustRegionRatio F it.point (it.trialStep F sched)| ≤
      ((L : ℝ) / (2 * nu ^ 2)) * (it.stepSize / (1 + it.stepSize)) * ‖F it.point‖ := by
  intro it
  set xk := it.point
  set sk := it.trialStep F sched
  set dtk := it.stepSize
  set muk := it.currentMu sched
  obtain ⟨hmuk_pos, _, _, hs⟩ :=
    cnmtrSeq_singular_bijective_and_trialStep hcons hF hnu hoslc sched x₀ k
  have hdtk_pos : 0 < dtk := cnmtrSeq_stepSize_pos F sched x₀ k
  have hsnorm : ‖sk‖ ≤ (1 / (muk + nu)) * (dtk / (1 + dtk)) * ‖F xk‖ :=
    regNewtonStep_norm_le_of_oneSidedLipschitz hcons (hF xk) hnu (hoslc xk) hmuk_pos hdtk_pos hs
  have hrem_taylor : ‖F (xk + sk) - F xk - fderiv ℝ F xk sk‖ ≤
      (1 / 2 : ℝ) * (L : ℝ) * ‖sk‖ ^ 2 :=
    taylor_remainder_bound_of_lipschitzOn_fderiv convex_univ (Set.mem_univ xk)
      (Set.mem_univ (xk + sk)) (fun z _ ↦ hF z) (lipschitzOnWith_univ.mpr hlip)
  have hmunu_pos : 0 < muk + nu := add_pos hmuk_pos hnu
  have hratio_nonneg : 0 ≤ dtk / (1 + dtk) := div_nonneg hdtk_pos.le (by linarith)
  have hL_nonneg : 0 ≤ (L : ℝ) := NNReal.coe_nonneg L
  have hrem : ‖F (xk + sk) - F xk - fderiv ℝ F xk sk‖ ≤
      (1 / 2 : ℝ) * (L : ℝ) * ((1 / (muk + nu)) * (dtk / (1 + dtk)) * ‖F xk‖) ^ 2 :=
    hrem_taylor.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg sk) hsnorm 2) (by positivity))
  have hpred_ge : (nu / (muk + nu)) * (dtk / (1 + dtk)) * ‖F xk‖ ≤
      ‖F xk‖ - ‖F xk + fderiv ℝ F xk sk‖ :=
    singular_predicted_reduction_ge_mu hcons (hF xk) hnu (hoslc xk) hmuk_pos hdtk_pos hs
  have hFx_pos : 0 < ‖F xk‖ := norm_pos_iff.mpr hFx
  have hdtk_ratio_pos : 0 < dtk / (1 + dtk) := div_pos hdtk_pos (by linarith)
  have hlow_pos : 0 < (nu / (muk + nu)) * (dtk / (1 + dtk)) * ‖F xk‖ :=
    mul_pos (mul_pos (div_pos hnu hmunu_pos) hdtk_ratio_pos) hFx_pos
  have hpred_pos : 0 < ‖F xk‖ - ‖F xk + fderiv ℝ F xk sk‖ := lt_of_lt_of_le hlow_pos hpred_ge
  have hratio_le := abs_one_sub_trustRegionRatio_le hpred_pos hrem
  have hdiv_le :
      ((1 / 2 : ℝ) * (L : ℝ) * ((1 / (muk + nu)) * (dtk / (1 + dtk)) * ‖F xk‖) ^ 2) /
        (‖F xk‖ - ‖F xk + fderiv ℝ F xk sk‖) ≤
      ((1 / 2 : ℝ) * (L : ℝ) * ((1 / (muk + nu)) * (dtk / (1 + dtk)) * ‖F xk‖) ^ 2) /
        ((nu / (muk + nu)) * (dtk / (1 + dtk)) * ‖F xk‖) :=
    div_le_div_of_nonneg_left (by positivity) hlow_pos hpred_ge
  have hsimp :
      ((1 / 2 : ℝ) * (L : ℝ) * ((1 / (muk + nu)) * (dtk / (1 + dtk)) * ‖F xk‖) ^ 2) /
        ((nu / (muk + nu)) * (dtk / (1 + dtk)) * ‖F xk‖) =
      ((L : ℝ) / (2 * nu * (muk + nu))) * (dtk / (1 + dtk)) * ‖F xk‖ := by
    field_simp [hmunu_pos.ne', hnu.ne', hdtk_ratio_pos.ne', hFx_pos.ne']
  have hnu_sq_le : ((L : ℝ) / (2 * nu * (muk + nu))) * (dtk / (1 + dtk)) * ‖F xk‖ ≤
      ((L : ℝ) / (2 * nu ^ 2)) * (dtk / (1 + dtk)) * ‖F xk‖ := by
    have hden : 2 * nu ^ 2 ≤ 2 * nu * (muk + nu) := by nlinarith
    have hfrac : (L : ℝ) / (2 * nu * (muk + nu)) ≤ (L : ℝ) / (2 * nu ^ 2) :=
      div_le_div_of_nonneg_left hL_nonneg (by positivity) hden
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfrac hratio_nonneg) (norm_nonneg _)
  exact hratio_le.trans (hdiv_le.trans (hsimp.le.trans hnu_sq_le))

private theorem cnmtrSeq_singular_residual_norm_antitone [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {nu : ℝ}
    (hcons : HasLinearConservationLaw F c) (hF : ∀ x : E, DifferentiableAt ℝ F x)
    (hnu : 0 < nu) (hoslc : HasOneSidedLipschitzOnSubspace F c nu)
    (sched : TrustRegionSchedule) (x₀ : E) :
    Antitone (fun k ↦ ‖F (cnmtrSeq F sched x₀ k).point‖) := by
  refine cnmtrSeq_residual_norm_antitone F sched x₀ (fun k ↦ ?_)
  set it := cnmtrSeq F sched x₀ k
  obtain ⟨hmuk_pos, hmuk_le, _, hs⟩ :=
    cnmtrSeq_singular_bijective_and_trialStep hcons hF hnu hoslc sched x₀ k
  have hdtk_pos : 0 < it.stepSize := cnmtrSeq_stepSize_pos F sched x₀ k
  obtain ⟨hcs_pos, _, hbound⟩ := singular_predicted_reduction_lower_bound hcons (hF it.point) hnu
    (hoslc it.point) hmuk_pos hmuk_le hdtk_pos hs
  have hnonneg : 0 ≤ (nu / (sched.cEps + nu)) * (it.stepSize / (1 + it.stepSize)) * ‖F it.point‖ :=
    mul_nonneg (mul_nonneg hcs_pos.le (div_nonneg hdtk_pos.le (by linarith))) (norm_nonneg _)
  linarith

/-- Lemma  (part 2, `\eqref{SPARDELAT}`, `\eqref{SDTGEPN}`): when the
algorithm does not terminate at an exact root (`∀ k, F(x_k) ≠ 0`), the adaptive time step
`Δt_k` stays uniformly bounded away from zero: `∃ δ_s > 0, ∀ k, δ_s ≤ Δt_k`. -/
theorem singular_stepSize_lower_bound [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {nu : ℝ} {L : NNReal}
    (hF : ∀ x : E, DifferentiableAt ℝ F x) (hlip : LipschitzWith L (fderiv ℝ F))
    (hcons : HasLinearConservationLaw F c) (hnu : 0 < nu)
    (hoslc : HasOneSidedLipschitzOnSubspace F c nu)
    (sched : TrustRegionSchedule) (x₀ : E)
    (hnonzero : ∀ k : ℕ, F (cnmtrSeq F sched x₀ k).point ≠ 0) :
    ∃ deltaS > 0, ∀ k : ℕ, deltaS ≤ (cnmtrSeq F sched x₀ k).stepSize := by
  have hant := cnmtrSeq_singular_residual_norm_antitone hcons hF hnu hoslc sched x₀
  by_cases hL : (L : ℝ) = 0
  · refine ⟨sched.dt0, sched.dt0_pos, fun k ↦ ?_⟩
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hacc := singular_trustRegionRatio_accuracy hF hlip hcons hnu hoslc sched x₀ k
        (hnonzero k)
      simp only [hL, zero_div, zero_mul] at hacc
      have heta1 : |1 - trustRegionRatio F (cnmtrSeq F sched x₀ k).point
          ((cnmtrSeq F sched x₀ k).trialStep F sched)| ≤ sched.eta1 :=
        hacc.trans sched.eta1_pos.le
      rw [cnmtrSeq_succ, cnmtrStep_stepSize, updateStepSize_of_le_eta1 heta1]
      exact ih.trans (le_mul_of_one_le_left
        (cnmtrSeq_stepSize_pos F sched x₀ k).le sched.gamma1_gt_one.le)
  · have hL_pos : 0 < (L : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg L) (Ne.symm hL)
    have hFx0_pos : 0 < ‖F x₀‖ := norm_pos_iff.mpr (hnonzero 0)
    set barDeltaS := (2 * nu ^ 2 * sched.eta1) / ((L : ℝ) * ‖F x₀‖)
    have hbar_pos : 0 < barDeltaS :=
      div_pos (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hnu)) sched.eta1_pos)
        (mul_pos hL_pos hFx0_pos)
    set deltaS := min sched.dt0 (sched.gamma2 * barDeltaS)
    refine ⟨deltaS, lt_min sched.dt0_pos (mul_pos sched.gamma2_pos hbar_pos), fun k ↦ ?_⟩
    induction k with
    | zero => exact min_le_left _ _
    | succ k ih =>
      set dtk := (cnmtrSeq F sched x₀ k).stepSize
      have hdtk_pos : 0 < dtk := cnmtrSeq_stepSize_pos F sched x₀ k
      rw [cnmtrSeq_succ, cnmtrStep_stepSize]
      by_cases hle_bar : dtk ≤ barDeltaS
      · have hacc := singular_trustRegionRatio_accuracy hF hlip hcons hnu hoslc sched x₀ k
          (hnonzero k)
        have hdt_lt : dtk / (1 + dtk) ≤ barDeltaS :=
          (div_le_self hdtk_pos.le (by linarith)).trans hle_bar
        have hFx_le : ‖F (cnmtrSeq F sched x₀ k).point‖ ≤ ‖F x₀‖ := hant (Nat.zero_le k)
        have heta1 : |1 - trustRegionRatio F (cnmtrSeq F sched x₀ k).point
            ((cnmtrSeq F sched x₀ k).trialStep F sched)| ≤ sched.eta1 := by
          calc
            |1 - trustRegionRatio F (cnmtrSeq F sched x₀ k).point
                ((cnmtrSeq F sched x₀ k).trialStep F sched)|
                ≤ ((L : ℝ) / (2 * nu ^ 2)) * (dtk / (1 + dtk)) *
                    ‖F (cnmtrSeq F sched x₀ k).point‖ := hacc
            _ ≤ ((L : ℝ) / (2 * nu ^ 2)) * barDeltaS * ‖F x₀‖ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hdt_lt (by positivity))
                  hFx_le (norm_nonneg _) (by positivity)
            _ = sched.eta1 := by
                dsimp only [barDeltaS]
                field_simp [hnu.ne', hL_pos.ne', hFx0_pos.ne']
        rw [updateStepSize_of_le_eta1 heta1]
        exact ih.trans (le_mul_of_one_le_left hdtk_pos.le sched.gamma1_gt_one.le)
      · push Not at hle_bar
        have hlow := gamma2_mul_le_updateStepSize (eta1 := sched.eta1) (eta2 := sched.eta2)
          (rho := trustRegionRatio F (cnmtrSeq F sched x₀ k).point
            ((cnmtrSeq F sched x₀ k).trialStep F sched))
          sched.gamma1_gt_one sched.gamma2_lt_one hdtk_pos
        have hg2 : sched.gamma2 * barDeltaS ≤ sched.gamma2 * dtk :=
          mul_le_mul_of_nonneg_left hle_bar.le sched.gamma2_pos.le
        exact (min_le_right _ _).trans (hg2.trans hlow)

end TimeStepLowerBound

section GlobalConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Theorem  (`\eqref{SFKTOZ}`): under the one-sided Lipschitz condition on
`S_c` and Lipschitz continuity of `J`, the residual norms `‖F(x_k)‖` generated by Algorithm CNMTr
satisfy both `liminf_{k → ∞} ‖F(x_k)‖ = 0` and `lim_{k → ∞} ‖F(x_k)‖ = 0`. -/
theorem singular_residual_norm_tendsto_zero [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {nu : ℝ} {L : NNReal}
    (hF : ∀ x : E, DifferentiableAt ℝ F x) (hlip : LipschitzWith L (fderiv ℝ F))
    (hcons : HasLinearConservationLaw F c) (hnu : 0 < nu)
    (hoslc : HasOneSidedLipschitzOnSubspace F c nu)
    (sched : TrustRegionSchedule) (x₀ : E) :
    Filter.liminf (fun k ↦ ‖F (cnmtrSeq F sched x₀ k).point‖) Filter.atTop = 0 ∧
      Filter.Tendsto (fun k ↦ ‖F (cnmtrSeq F sched x₀ k).point‖) Filter.atTop (nhds 0) := by
  have hant := cnmtrSeq_singular_residual_norm_antitone hcons hF hnu hoslc sched x₀
  by_cases hex : ∃ k₀ : ℕ, F (cnmtrSeq F sched x₀ k₀).point = 0
  · obtain ⟨k₀, hk₀⟩ := hex
    have hev : (fun k ↦ ‖F (cnmtrSeq F sched x₀ k).point‖) =ᶠ[Filter.atTop] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
      have hle : ‖F (cnmtrSeq F sched x₀ k).point‖ ≤ ‖F (cnmtrSeq F sched x₀ k₀).point‖ :=
        hant hk
      rw [hk₀, norm_zero] at hle
      exact le_antisymm hle (norm_nonneg _)
    have htend : Filter.Tendsto (fun k ↦ ‖F (cnmtrSeq F sched x₀ k).point‖)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr' hev.symm
    exact ⟨htend.liminf_eq, htend⟩
  · have hnonzero : ∀ k : ℕ, F (cnmtrSeq F sched x₀ k).point ≠ 0 := fun k hk ↦ hex ⟨k, hk⟩
    obtain ⟨deltaS, hdeltaS_pos, hdt_bound⟩ :=
      singular_stepSize_lower_bound hF hlip hcons hnu hoslc sched x₀ hnonzero
    set cs := nu / (sched.cEps + nu)
    have hcs_pos : 0 < cs := div_pos hnu (by linarith [sched.cEps_pos])
    set alpha := sched.etaA * cs * (deltaS / (1 + deltaS))
    have halpha_pos : 0 < alpha :=
      mul_pos (mul_pos sched.etaA_pos hcs_pos) (div_pos hdeltaS_pos (by linarith))
    refine antitone_nonneg_tendsto_zero_of_frequent_drop hant (fun _ ↦ norm_nonneg _) halpha_pos ?_
    intro N
    obtain ⟨k, hkN, hacc_true⟩ := cnmtrSeq_frequently_accepted hdeltaS_pos hdt_bound N
    refine ⟨k, hkN, ?_⟩
    set it := cnmtrSeq F sched x₀ k
    set xk := it.point
    set sk := it.trialStep F sched
    set dtk := it.stepSize
    have hdtk_pos : 0 < dtk := cnmtrSeq_stepSize_pos F sched x₀ k
    obtain ⟨hmuk_pos, hmuk_le, _, hs⟩ :=
      cnmtrSeq_singular_bijective_and_trialStep hcons hF hnu hoslc sched x₀ k
    have hpred := (singular_predicted_reduction_lower_bound hcons (hF xk) hnu (hoslc xk)
      hmuk_pos hmuk_le hdtk_pos hs).2.2
    have hrho_ge : sched.etaA ≤ trustRegionRatio F xk sk := by
      by_contra hnot
      have hfalse := (cnmtrStep_point_of_rejected F sched hnot).2
      dsimp only [it] at hfalse
      rw [cnmtrSeq_succ, hfalse] at hacc_true
      cases hacc_true
    have hpred_nonneg : 0 ≤ ‖F xk‖ - ‖F xk + fderiv ℝ F xk sk‖ :=
      le_trans (mul_nonneg (mul_nonneg hcs_pos.le (div_nonneg hdtk_pos.le (by linarith)))
        (norm_nonneg _)) hpred
    have hpred_le : ‖F xk + fderiv ℝ F xk sk‖ ≤ ‖F xk‖ := by linarith
    rw [trustRegionRatio_of_le hpred_le] at hrho_ge
    have hpred_ne : ‖F xk‖ - ‖F xk + fderiv ℝ F xk sk‖ ≠ 0 := by
      intro hz
      rw [hz, div_zero] at hrho_ge
      linarith [sched.etaA_pos]
    have hpred_pos : 0 < ‖F xk‖ - ‖F xk + fderiv ℝ F xk sk‖ :=
      lt_of_le_of_ne hpred_nonneg (Ne.symm hpred_ne)
    have hact_drop : sched.etaA * (‖F xk‖ - ‖F xk + fderiv ℝ F xk sk‖) ≤
        ‖F xk‖ - ‖F (xk + sk)‖ :=
      (le_div_iff₀ hpred_pos).mp hrho_ge
    have hpoint_eq : (cnmtrSeq F sched x₀ (k + 1)).point = xk + sk := by
      rw [cnmtrSeq_succ]
      refine (cnmtrStep_point_of_accepted F sched ?_).1
      rw [trustRegionRatio_of_le hpred_le]
      exact hrho_ge
    have hdt_mono : deltaS / (1 + deltaS) ≤ dtk / (1 + dtk) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [hdt_bound k]
    rw [hpoint_eq]
    calc
      alpha * ‖F xk‖ = sched.etaA * (cs * (deltaS / (1 + deltaS)) * ‖F xk‖) := by
        dsimp only [alpha]
        ring
      _ ≤ sched.etaA * (cs * (dtk / (1 + dtk)) * ‖F xk‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt_mono hcs_pos.le)
            (norm_nonneg _))
          sched.etaA_pos.le
      _ ≤ sched.etaA * (‖F xk‖ - ‖F xk + fderiv ℝ F xk sk‖) :=
        mul_le_mul_of_nonneg_left hpred sched.etaA_pos.le
      _ ≤ ‖F xk‖ - ‖F (xk + sk)‖ := hact_drop

end GlobalConvergence

section LocalSuperlinearConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Theorem  (part 1): every cluster point `x*` of `{x_k}` satisfies `F(x*) = 0`
and `⟪c, x_k - x*⟫ = 0` for all `k`. -/
theorem singular_local_limit_and_orthogonal [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {nu : ℝ} {L : NNReal}
    (hF : ∀ x : E, DifferentiableAt ℝ F x) (hlip : LipschitzWith L (fderiv ℝ F))
    (hcons : HasLinearConservationLaw F c) (hnu : 0 < nu)
    (hoslc : HasOneSidedLipschitzOnSubspace F c nu)
    (sched : TrustRegionSchedule) (x₀ xStar : E) {φ : ℕ → ℕ}
    (hphi : StrictMono φ)
    (hlim : Filter.Tendsto (fun i ↦ (cnmtrSeq F sched x₀ (φ i)).point)
      Filter.atTop (nhds xStar)) :
    F xStar = 0 ∧ ∀ k : ℕ, inner ℝ c ((cnmtrSeq F sched x₀ k).point - xStar) = 0 := by
  have hF_tendsto := (singular_residual_norm_tendsto_zero hF hlip hcons hnu hoslc sched x₀).2
  have hsub_zero : Filter.Tendsto (fun i ↦ ‖F (cnmtrSeq F sched x₀ (φ i)).point‖)
      Filter.atTop (nhds 0) :=
    hF_tendsto.comp hphi.tendsto_atTop
  have hsub_star : Filter.Tendsto (fun i ↦ ‖F (cnmtrSeq F sched x₀ (φ i)).point‖)
      Filter.atTop (nhds ‖F xStar‖) :=
    ((hF xStar).continuousAt.norm).tendsto.comp hlim
  have hFxStar : F xStar = 0 := norm_eq_zero.mp (tendsto_nhds_unique hsub_star hsub_zero)
  have hbij : ∀ k : ℕ, ∀ mu : ℝ, 0 < mu → mu ≤ sched.cEps →
      Function.Bijective (shiftedNegJacobian F (cnmtrSeq F sched x₀ k).point mu) :=
    fun k mu hmu _ ↦
      shiftedNegJacobian_bijective_of_oneSidedLipschitz hcons (hF _) hnu (hoslc _) hmu
  have hinv : ∀ k : ℕ, inner ℝ c (cnmtrSeq F sched x₀ k).point = inner ℝ c x₀ :=
    cnmtrSeq_preserves_linearConservationLaw hcons sched x₀ hF hbij
  have hinner_lim : Filter.Tendsto (fun i ↦ inner ℝ c (cnmtrSeq F sched x₀ (φ i)).point)
      Filter.atTop (nhds (inner ℝ c xStar)) :=
    ((innerSL ℝ c).continuous.tendsto xStar).comp hlim
  have hinner_const : Filter.Tendsto (fun i ↦ inner ℝ c (cnmtrSeq F sched x₀ (φ i)).point)
      Filter.atTop (nhds (inner ℝ c x₀)) := by
    have heq : (fun i ↦ inner ℝ c (cnmtrSeq F sched x₀ (φ i)).point) = fun _ ↦ inner ℝ c x₀ := by
      ext i
      exact hinv (φ i)
    rw [heq]
    exact tendsto_const_nhds
  have hcStar : inner ℝ c xStar = inner ℝ c x₀ := tendsto_nhds_unique hinner_lim hinner_const
  refine ⟨hFxStar, fun k ↦ ?_⟩
  rw [inner_sub_right, hinv k, hcStar, sub_self]

private theorem singular_eventually_ratio_le_eta1 [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {nu : ℝ} {L : NNReal}
    (hF : ∀ x : E, DifferentiableAt ℝ F x) (hlip : LipschitzWith L (fderiv ℝ F))
    (hcons : HasLinearConservationLaw F c) (hnu : 0 < nu)
    (hoslc : HasOneSidedLipschitzOnSubspace F c nu)
    (sched : TrustRegionSchedule) (x₀ : E)
    (hnonzero : ∀ k : ℕ, F (cnmtrSeq F sched x₀ k).point ≠ 0) :
    ∃ KF : ℕ, ∀ k ≥ KF,
      |1 - trustRegionRatio F (cnmtrSeq F sched x₀ k).point
        ((cnmtrSeq F sched x₀ k).trialStep F sched)| ≤ sched.eta1 ∧
      (cnmtrSeq F sched x₀ (k + 1)).point =
        (cnmtrSeq F sched x₀ k).point + (cnmtrSeq F sched x₀ k).trialStep F sched ∧
      (cnmtrSeq F sched x₀ (k + 1)).accepted = true ∧
      (cnmtrSeq F sched x₀ (k + 1)).stepSize =
        sched.gamma1 * (cnmtrSeq F sched x₀ k).stepSize := by
  have hF_tendsto := (singular_residual_norm_tendsto_zero hF hlip hcons hnu hoslc sched x₀).2
  have hratio_le_eta1 : ∃ KF : ℕ, ∀ k ≥ KF,
      |1 - trustRegionRatio F (cnmtrSeq F sched x₀ k).point
        ((cnmtrSeq F sched x₀ k).trialStep F sched)| ≤ sched.eta1 := by
    by_cases hL : (L : ℝ) = 0
    · refine ⟨0, fun k _ ↦ ?_⟩
      have hacc := singular_trustRegionRatio_accuracy hF hlip hcons hnu hoslc sched x₀ k
        (hnonzero k)
      simp only [hL, zero_div, zero_mul] at hacc
      exact hacc.trans sched.eta1_pos.le
    · have hL_pos : 0 < (L : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg L) (Ne.symm hL)
      set thresh := (2 * nu ^ 2 * sched.eta1) / (L : ℝ)
      have hthresh_pos : 0 < thresh :=
        div_pos (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hnu)) sched.eta1_pos) hL_pos
      obtain ⟨KF, hKF⟩ := Filter.eventually_atTop.mp
        (hF_tendsto.eventually (gt_mem_nhds hthresh_pos))
      refine ⟨KF, fun k hk ↦ ?_⟩
      have hacc := singular_trustRegionRatio_accuracy hF hlip hcons hnu hoslc sched x₀ k
        (hnonzero k)
      have hdtk_pos : 0 < (cnmtrSeq F sched x₀ k).stepSize :=
        cnmtrSeq_stepSize_pos F sched x₀ k
      have hdt_le_one : (cnmtrSeq F sched x₀ k).stepSize /
          (1 + (cnmtrSeq F sched x₀ k).stepSize) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith)
      calc
        |1 - trustRegionRatio F (cnmtrSeq F sched x₀ k).point
            ((cnmtrSeq F sched x₀ k).trialStep F sched)|
            ≤ ((L : ℝ) / (2 * nu ^ 2)) * ((cnmtrSeq F sched x₀ k).stepSize /
                (1 + (cnmtrSeq F sched x₀ k).stepSize)) *
                ‖F (cnmtrSeq F sched x₀ k).point‖ := hacc
        _ ≤ ((L : ℝ) / (2 * nu ^ 2)) * 1 * thresh :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdt_le_one (by positivity))
              (hKF k hk).le (norm_nonneg _) (by positivity)
        _ = sched.eta1 := by
            dsimp only [thresh]
            field_simp [hnu.ne', hL_pos.ne']
  obtain ⟨KF, hKF⟩ := hratio_le_eta1
  refine ⟨KF, fun k hk ↦ ?_⟩
  have hrho_close := hKF k hk
  have hrho_ge_sub : 1 - sched.eta1 ≤ trustRegionRatio F (cnmtrSeq F sched x₀ k).point
      ((cnmtrSeq F sched x₀ k).trialStep F sched) := by
    linarith [(abs_le.mp hrho_close).2]
  have hetaA_le : sched.etaA ≤ trustRegionRatio F (cnmtrSeq F sched x₀ k).point
      ((cnmtrSeq F sched x₀ k).trialStep F sched) := by
    linarith [sched.etaA_le_one_sub_eta2, sched.eta1_lt_eta2]
  have hstep_pt := cnmtrStep_point_of_accepted F sched hetaA_le
  refine ⟨hrho_close, ?_, ?_, ?_⟩
  · simpa [cnmtrSeq_succ] using hstep_pt.1
  · simpa [cnmtrSeq_succ] using hstep_pt.2
  · rw [cnmtrSeq_succ, cnmtrStep_stepSize, updateStepSize_of_le_eta1 hrho_close]

/-- Theorem  (part 2, `\eqref{DELTOINF}`): when no iterate hits an exact root,
`Δt_{k+1} = γ_1 Δt_k` for all sufficiently large `k` and `lim_{k → ∞} Δt_k = ∞`. -/
theorem singular_local_stepSize_tendsto_atTop [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {nu : ℝ} {L : NNReal}
    (hF : ∀ x : E, DifferentiableAt ℝ F x) (hlip : LipschitzWith L (fderiv ℝ F))
    (hcons : HasLinearConservationLaw F c) (hnu : 0 < nu)
    (hoslc : HasOneSidedLipschitzOnSubspace F c nu)
    (sched : TrustRegionSchedule) (x₀ : E)
    (hnonzero : ∀ k : ℕ, F (cnmtrSeq F sched x₀ k).point ≠ 0) :
    Filter.Tendsto (fun k ↦ (cnmtrSeq F sched x₀ k).stepSize) Filter.atTop Filter.atTop := by
  obtain ⟨KF, hKF⟩ := singular_eventually_ratio_le_eta1 hF hlip hcons hnu hoslc sched x₀ hnonzero
  have hgeom : ∀ m : ℕ,
      (cnmtrSeq F sched x₀ (m + KF)).stepSize =
        sched.gamma1 ^ m * (cnmtrSeq F sched x₀ KF).stepSize := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have heq : m + 1 + KF = m + KF + 1 := by omega
      rw [heq, (hKF (m + KF) (Nat.le_add_left KF m)).2.2.2, ih, pow_succ']
      ring
  have hdtKF_pos : 0 < (cnmtrSeq F sched x₀ KF).stepSize := cnmtrSeq_stepSize_pos F sched x₀ KF
  have hshift : Filter.Tendsto (fun m : ℕ ↦ (cnmtrSeq F sched x₀ (m + KF)).stepSize)
      Filter.atTop Filter.atTop := by
    have hpow : Filter.Tendsto (fun m : ℕ ↦ sched.gamma1 ^ m * (cnmtrSeq F sched x₀ KF).stepSize)
        Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt sched.gamma1_gt_one).atTop_mul_const hdtKF_pos
    simpa [hgeom] using hpow
  exact (Filter.tendsto_add_atTop_iff_nat KF).mp hshift

private theorem singular_error_step_bound [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {nu : ℝ} {L : NNReal}
    (hF : ∀ x : E, DifferentiableAt ℝ F x) (hlip : LipschitzWith L (fderiv ℝ F))
    (hcons : HasLinearConservationLaw F c) (hnu : 0 < nu)
    (hoslc : HasOneSidedLipschitzOnSubspace F c nu)
    (sched : TrustRegionSchedule) (x₀ xStar : E) (hFxStar : F xStar = 0)
    (k : ℕ) (horth : inner ℝ c ((cnmtrSeq F sched x₀ (k + 1)).point - xStar) = 0)
    (hsucc : (cnmtrSeq F sched x₀ (k + 1)).point =
      (cnmtrSeq F sched x₀ k).point + (cnmtrSeq F sched x₀ k).trialStep F sched) :
    let xk := (cnmtrSeq F sched x₀ k).point
    let xk1 := (cnmtrSeq F sched x₀ (k + 1)).point
    let muk := (cnmtrSeq F sched x₀ k).currentMu sched
    let dtk := (cnmtrSeq F sched x₀ k).stepSize
    ‖xk1 - xStar‖ ≤
      ((muk + ‖fderiv ℝ F xk‖ / dtk + (1 / 2 : ℝ) * (L : ℝ) * ‖xk - xStar‖) / (muk + nu)) *
        ‖xk - xStar‖ := by
  intro xk xk1 muk dtk
  set ek := xk - xStar
  set ek1 := xk1 - xStar
  set sk := (cnmtrSeq F sched x₀ k).trialStep F sched
  obtain ⟨hmuk_pos, _, _, hs⟩ :=
    cnmtrSeq_singular_bijective_and_trialStep hcons hF hnu hoslc sched x₀ k
  have hdtk_pos : 0 < dtk := cnmtrSeq_stepSize_pos F sched x₀ k
  have hdtk1 : 1 + dtk ≠ 0 := by linarith
  have hek1_eq : ek1 = ek + sk := by
    dsimp only [ek1, ek, sk, xk1, xk]
    rw [hsucc]
    abel
  set rem := F xStar - F xk - fderiv ℝ F xk (xStar - xk)
  have hFxk_eq : F xk = fderiv ℝ F xk ek - rem := by
    have hneg : xStar - xk = -ek := by
      dsimp only [ek]
      abel
    dsimp only [rem]
    rw [hFxStar, zero_sub, hneg, map_neg]
    abel
  have hop_eq : shiftedNegJacobian F xk muk ek1 =
      muk • ek - (1 / (1 + dtk)) • fderiv ℝ F xk ek - (dtk / (1 + dtk)) • rem := by
    rw [hek1_eq, map_add, hs, shiftedNegJacobian_apply, hFxk_eq]
    have hcoeff : (1 : ℝ) - dtk / (1 + dtk) = 1 / (1 + dtk) := by
      field_simp [hdtk1]
      ring
    calc
      (muk • ek - fderiv ℝ F xk ek) + (dtk / (1 + dtk)) • (fderiv ℝ F xk ek - rem)
          = muk • ek - (1 : ℝ) • fderiv ℝ F xk ek +
              ((dtk / (1 + dtk)) • fderiv ℝ F xk ek - (dtk / (1 + dtk)) • rem) := by
            rw [smul_sub (dtk / (1 + dtk)), one_smul]
      _ = muk • ek - ((1 : ℝ) - dtk / (1 + dtk)) • fderiv ℝ F xk ek -
              (dtk / (1 + dtk)) • rem := by
            rw [sub_smul]
            abel
      _ = muk • ek - (1 / (1 + dtk)) • fderiv ℝ F xk ek - (dtk / (1 + dtk)) • rem := by
            rw [hcoeff]
  have hrem_norm : ‖rem‖ ≤ (1 / 2 : ℝ) * (L : ℝ) * ‖ek‖ ^ 2 := by
    have hneg : xStar - xk = -ek := by
      dsimp only [ek]
      abel
    have hsum : xk + (xStar - xk) = xStar := add_sub_cancel xk xStar
    have ht := taylor_remainder_bound_of_lipschitzOn_fderiv (F := F) (S := Set.univ)
      (L := L) (x := xk) (s := xStar - xk) convex_univ (Set.mem_univ xk)
      (Set.mem_univ (xk + (xStar - xk))) (fun z _ ↦ hF z) (lipschitzOnWith_univ.mpr hlip)
    dsimp only [rem]
    rw [hsum] at ht
    have hnorm_neg : ‖xStar - xk‖ = ‖ek‖ := by rw [hneg, norm_neg]
    rwa [hnorm_neg] at ht
  have hop_norm : ‖shiftedNegJacobian F xk muk ek1‖ ≤
      (muk + ‖fderiv ℝ F xk‖ / dtk + (1 / 2 : ℝ) * (L : ℝ) * ‖ek‖) * ‖ek‖ := by
    rw [hop_eq]
    have h1 : ‖muk • ek‖ = muk * ‖ek‖ := by
      rw [norm_smul, Real.norm_of_nonneg hmuk_pos.le]
    have h2 : ‖(1 / (1 + dtk)) • fderiv ℝ F xk ek‖ ≤ (‖fderiv ℝ F xk‖ / dtk) * ‖ek‖ := by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (by linarith))]
      have hinv_le : 1 / (1 + dtk) ≤ 1 / dtk :=
        one_div_le_one_div_of_le hdtk_pos (by linarith)
      calc
        (1 / (1 + dtk)) * ‖fderiv ℝ F xk ek‖
            ≤ (1 / dtk) * (‖fderiv ℝ F xk‖ * ‖ek‖) :=
              mul_le_mul hinv_le (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
                (one_div_nonneg.mpr hdtk_pos.le)
        _ = (‖fderiv ℝ F xk‖ / dtk) * ‖ek‖ := by ring
    have h3 : ‖(dtk / (1 + dtk)) • rem‖ ≤ ((1 / 2 : ℝ) * (L : ℝ) * ‖ek‖) * ‖ek‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hdtk_pos.le (by linarith))]
      have hdt_le_one : dtk / (1 + dtk) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc
        (dtk / (1 + dtk)) * ‖rem‖ ≤ 1 * ((1 / 2 : ℝ) * (L : ℝ) * ‖ek‖ ^ 2) :=
          mul_le_mul hdt_le_one hrem_norm (norm_nonneg _) zero_le_one
        _ = ((1 / 2 : ℝ) * (L : ℝ) * ‖ek‖) * ‖ek‖ := by ring
    calc
      ‖muk • ek - (1 / (1 + dtk)) • fderiv ℝ F xk ek - (dtk / (1 + dtk)) • rem‖
          ≤ ‖muk • ek - (1 / (1 + dtk)) • fderiv ℝ F xk ek‖ +
              ‖(dtk / (1 + dtk)) • rem‖ := norm_sub_le _ _
      _ ≤ (‖muk • ek‖ + ‖(1 / (1 + dtk)) • fderiv ℝ F xk ek‖) +
              ‖(dtk / (1 + dtk)) • rem‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (muk * ‖ek‖ + (‖fderiv ℝ F xk‖ / dtk) * ‖ek‖) +
              ((1 / 2 : ℝ) * (L : ℝ) * ‖ek‖) * ‖ek‖ := add_le_add (add_le_add h1.le h2) h3
      _ = (muk + ‖fderiv ℝ F xk‖ / dtk + (1 / 2 : ℝ) * (L : ℝ) * ‖ek‖) * ‖ek‖ := by ring
  have hcoerc := shiftedNegJacobian_inner_self_ge muk (hoslc xk) horth
  have hcs_op : inner ℝ ek1 (shiftedNegJacobian F xk muk ek1) ≤
      ‖ek1‖ * ‖shiftedNegJacobian F xk muk ek1‖ := real_inner_le_norm _ _
  have hpos : 0 < muk + nu := add_pos hmuk_pos hnu
  have hek1_le : ‖ek1‖ ≤ ‖shiftedNegJacobian F xk muk ek1‖ / (muk + nu) := by
    by_cases hek1_zero : ‖ek1‖ = 0
    · rw [hek1_zero]
      exact div_nonneg (norm_nonneg _) hpos.le
    · have hek1_pos : 0 < ‖ek1‖ := lt_of_le_of_ne (norm_nonneg ek1) (Ne.symm hek1_zero)
      have hmul : (muk + nu) * ‖ek1‖ ≤ ‖shiftedNegJacobian F xk muk ek1‖ := by nlinarith
      exact (le_div_iff₀ hpos).mpr (by linarith)
  exact hek1_le.trans
    ((div_le_div_of_nonneg_right hop_norm hpos.le).trans_eq (mul_div_right_comm _ _ _))

private theorem singular_exists_tail_const_of_root [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {nu : ℝ}
    (hcons : HasLinearConservationLaw F c) (hF : ∀ x : E, DifferentiableAt ℝ F x)
    (hnu : 0 < nu) (hoslc : HasOneSidedLipschitzOnSubspace F c nu)
    (sched : TrustRegionSchedule) (x₀ xStar : E) {φ : ℕ → ℕ}
    (hphi : StrictMono φ)
    (hlim : Filter.Tendsto (fun i ↦ (cnmtrSeq F sched x₀ (φ i)).point)
      Filter.atTop (nhds xStar))
    (hex : ∃ k₀ : ℕ, F (cnmtrSeq F sched x₀ k₀).point = 0) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, (cnmtrSeq F sched x₀ k).point = xStar := by
  obtain ⟨k₀, hk₀⟩ := hex
  have hant := cnmtrSeq_singular_residual_norm_antitone hcons hF hnu hoslc sched x₀
  have hFzero : ∀ k ≥ k₀, F (cnmtrSeq F sched x₀ k).point = 0 := by
    intro k hk
    have hle : ‖F (cnmtrSeq F sched x₀ k).point‖ ≤ ‖F (cnmtrSeq F sched x₀ k₀).point‖ :=
      hant hk
    rw [hk₀, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hconst : ∀ m : ℕ, (cnmtrSeq F sched x₀ (k₀ + m)).point =
      (cnmtrSeq F sched x₀ k₀).point := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      set k := k₀ + m
      obtain ⟨_, _, hbij, hs⟩ :=
        cnmtrSeq_singular_bijective_and_trialStep hcons hF hnu hoslc sched x₀ k
      rw [hFzero k (Nat.le_add_right k₀ m), smul_zero] at hs
      have hsk_zero : (cnmtrSeq F sched x₀ k).trialStep F sched = 0 :=
        hbij.injective (hs.trans (map_zero _).symm)
      have hrho_zero : trustRegionRatio F (cnmtrSeq F sched x₀ k).point
          ((cnmtrSeq F sched x₀ k).trialStep F sched) = 0 := by
        rw [hsk_zero, trustRegionRatio_def, hFzero k (Nat.le_add_right k₀ m)]
        simp
      have hrej : ¬ sched.etaA ≤ trustRegionRatio F (cnmtrSeq F sched x₀ k).point
          ((cnmtrSeq F sched x₀ k).trialStep F sched) := by
        rw [hrho_zero]
        exact not_le.mpr sched.etaA_pos
      rw [← Nat.add_assoc, cnmtrSeq_succ, (cnmtrStep_point_of_rejected F sched hrej).1, ih]
  have hev_eq : (fun i ↦ (cnmtrSeq F sched x₀ (φ i)).point) =ᶠ[Filter.atTop]
      fun _ ↦ (cnmtrSeq F sched x₀ k₀).point := by
    filter_upwards [hphi.tendsto_atTop.eventually_ge_atTop k₀] with i hi
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hi
    rw [hm, hconst m]
  have hxStar_eq : xStar = (cnmtrSeq F sched x₀ k₀).point :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev_eq.symm)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [hconst m, hxStar_eq]

private theorem singular_local_linear_data [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {nu : ℝ} {L : NNReal}
    (hF : ∀ x : E, DifferentiableAt ℝ F x) (hlip : LipschitzWith L (fderiv ℝ F))
    (hcons : HasLinearConservationLaw F c) (hnu : 0 < nu)
    (hoslc : HasOneSidedLipschitzOnSubspace F c nu)
    (sched : TrustRegionSchedule) (x₀ xStar : E) {φ : ℕ → ℕ}
    (hphi : StrictMono φ)
    (hlim : Filter.Tendsto (fun i ↦ (cnmtrSeq F sched x₀ (φ i)).point)
      Filter.atTop (nhds xStar))
    (hnonzero : ∀ k : ℕ, F (cnmtrSeq F sched x₀ k).point ≠ 0) :
    ∃ K : ℕ, ∃ M : ℝ, 0 < M ∧
      (∀ k ≥ K, ‖fderiv ℝ F (cnmtrSeq F sched x₀ k).point‖ ≤ M) ∧
      (∀ k ≥ K, (cnmtrSeq F sched x₀ (k + 1)).point =
        (cnmtrSeq F sched x₀ k).point + (cnmtrSeq F sched x₀ k).trialStep F sched) ∧
      (∀ k ≥ K, (cnmtrSeq F sched x₀ k).accepted = true) ∧
      (∀ k ≥ K, ‖(cnmtrSeq F sched x₀ (k + 1)).point - xStar‖ ≤
        ((sched.cEps + nu / 2) / (sched.cEps + nu)) *
          ‖(cnmtrSeq F sched x₀ k).point - xStar‖) := by
  obtain ⟨hFxStar, horth⟩ :=
    singular_local_limit_and_orthogonal hF hlip hcons hnu hoslc sched x₀ xStar hphi hlim
  obtain ⟨KF, hKF⟩ := singular_eventually_ratio_le_eta1 hF hlip hcons hnu hoslc sched x₀ hnonzero
  have hdt_inf := singular_local_stepSize_tendsto_atTop hF hlip hcons hnu hoslc sched x₀ hnonzero
  set M := ‖fderiv ℝ F xStar‖ + 1
  have hM_pos : 0 < M := by positivity
  set r0 : ℝ := if (L : ℝ) = 0 then 1 else min 1 (1 / (L : ℝ))
  have hr0_pos : 0 < r0 := by
    dsimp only [r0]
    split_ifs with hL
    · exact zero_lt_one
    · exact lt_min zero_lt_one
        (one_div_pos.mpr (lt_of_le_of_ne (NNReal.coe_nonneg L) (Ne.symm hL)))
  set r1 : ℝ := if (L : ℝ) = 0 then r0 else min r0 (nu / (2 * (L : ℝ)))
  have hr1_pos : 0 < r1 := by
    dsimp only [r1]
    split_ifs with hL
    · exact hr0_pos
    · have hL_pos : 0 < (L : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg L) (Ne.symm hL)
      exact lt_min hr0_pos (div_pos hnu (by positivity))
  have hr1_le_r0 : r1 ≤ r0 := by
    dsimp only [r1]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hJac_bound : ∀ z : E, ‖z - xStar‖ ≤ r0 → ‖fderiv ℝ F z‖ ≤ M := by
    intro z hz
    have hdiff : ‖fderiv ℝ F z - fderiv ℝ F xStar‖ ≤ (L : ℝ) * ‖z - xStar‖ := by
      simpa [dist_eq_norm] using hlip.dist_le_mul z xStar
    have hprod : (L : ℝ) * ‖z - xStar‖ ≤ 1 := by
      by_cases hL : (L : ℝ) = 0
      · simp [hL]
      · have hL_pos : 0 < (L : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg L) (Ne.symm hL)
        have hr0_eq : r0 = min 1 (1 / (L : ℝ)) := ite_eq_right_iff.mpr fun h ↦ absurd h hL
        have hz' : ‖z - xStar‖ ≤ 1 / (L : ℝ) := hz.trans (hr0_eq ▸ min_le_right _ _)
        calc
          (L : ℝ) * ‖z - xStar‖ ≤ (L : ℝ) * (1 / (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hz' hL_pos.le
          _ = 1 := mul_one_div_cancel hL_pos.ne'
    have htri : ‖fderiv ℝ F z‖ ≤ ‖fderiv ℝ F z - fderiv ℝ F xStar‖ + ‖fderiv ℝ F xStar‖ := by
      simpa using norm_add_le (fderiv ℝ F z - fderiv ℝ F xStar) (fderiv ℝ F xStar)
    linarith
  have hLip_err_bound : ∀ z : E, ‖z - xStar‖ ≤ r1 →
      (1 / 2 : ℝ) * (L : ℝ) * ‖z - xStar‖ ≤ nu / 4 := by
    intro z hz
    by_cases hL : (L : ℝ) = 0
    · simp [hL]
      linarith
    · have hL_pos : 0 < (L : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg L) (Ne.symm hL)
      have hr1_eq : r1 = min r0 (nu / (2 * (L : ℝ))) := ite_eq_right_iff.mpr fun h ↦ absurd h hL
      have hz' : ‖z - xStar‖ ≤ nu / (2 * (L : ℝ)) := hz.trans (hr1_eq ▸ min_le_right _ _)
      calc
        (1 / 2 : ℝ) * (L : ℝ) * ‖z - xStar‖
            ≤ (1 / 2 : ℝ) * (L : ℝ) * (nu / (2 * (L : ℝ))) :=
              mul_le_mul_of_nonneg_left hz' (by positivity)
        _ = nu / 4 := by
            field_simp [hL_pos.ne']
            ring
  obtain ⟨Kdt, hKdt⟩ := Filter.eventually_atTop.mp (hdt_inf.eventually_ge_atTop (4 * M / nu))
  have hlim_norm : Filter.Tendsto (fun i ↦ ‖(cnmtrSeq F sched x₀ (φ i)).point - xStar‖)
      Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hlim)
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.mp
    ((hlim_norm.eventually (gt_mem_nhds hr1_pos)).and
      (hphi.tendsto_atTop.eventually_ge_atTop (max (KF + 1) Kdt)))
  set K := φ i₀
  have hK_KF1 : KF + 1 ≤ K := le_trans (le_max_left _ _) (hi₀ i₀ le_rfl).2
  have hK_Kdt : Kdt ≤ K := le_trans (le_max_right _ _) (hi₀ i₀ le_rfl).2
  have heK_le : ‖(cnmtrSeq F sched x₀ K).point - xStar‖ ≤ r1 := (hi₀ i₀ le_rfl).1.le
  set q := (sched.cEps + nu / 2) / (sched.cEps + nu)
  have hq_lt_one : q < 1 := (div_lt_one (by linarith [sched.cEps_pos])).mpr (by linarith)
  have hstep_contr : ∀ k : ℕ, KF ≤ k → Kdt ≤ k →
      ‖(cnmtrSeq F sched x₀ k).point - xStar‖ ≤ r1 →
      ‖(cnmtrSeq F sched x₀ (k + 1)).point - xStar‖ ≤
        q * ‖(cnmtrSeq F sched x₀ k).point - xStar‖ := by
    intro k hk_KF hk_Kdt hek
    have hstep := singular_error_step_bound hF hlip hcons hnu hoslc sched x₀ xStar hFxStar
      k (horth (k + 1)) (hKF k hk_KF).2.1
    have hJac := hJac_bound (cnmtrSeq F sched x₀ k).point (hek.trans hr1_le_r0)
    have hLip := hLip_err_bound (cnmtrSeq F sched x₀ k).point hek
    have hdt_pos : 0 < (cnmtrSeq F sched x₀ k).stepSize := cnmtrSeq_stepSize_pos F sched x₀ k
    have hM_div : ‖fderiv ℝ F (cnmtrSeq F sched x₀ k).point‖ /
        (cnmtrSeq F sched x₀ k).stepSize ≤ nu / 4 := by
      rw [div_le_iff₀ hdt_pos]
      have h1 : 4 * M ≤ (cnmtrSeq F sched x₀ k).stepSize * nu :=
        (div_le_iff₀ hnu).mp (hKdt k hk_Kdt)
      linarith
    obtain ⟨hmuk_pos, hmuk_le⟩ := cnmtrSeq_currentMu_pos_and_le F sched x₀ k
    have hnum : (cnmtrSeq F sched x₀ k).currentMu sched +
        ‖fderiv ℝ F (cnmtrSeq F sched x₀ k).point‖ / (cnmtrSeq F sched x₀ k).stepSize +
        (1 / 2 : ℝ) * (L : ℝ) * ‖(cnmtrSeq F sched x₀ k).point - xStar‖ ≤
        (cnmtrSeq F sched x₀ k).currentMu sched + nu / 2 := by linarith
    have hcoef : ((cnmtrSeq F sched x₀ k).currentMu sched +
        ‖fderiv ℝ F (cnmtrSeq F sched x₀ k).point‖ / (cnmtrSeq F sched x₀ k).stepSize +
        (1 / 2 : ℝ) * (L : ℝ) * ‖(cnmtrSeq F sched x₀ k).point - xStar‖) /
        ((cnmtrSeq F sched x₀ k).currentMu sched + nu) ≤ q := by
      have h1 := div_le_div_of_nonneg_right hnum (add_pos hmuk_pos hnu).le
      have h2 : ((cnmtrSeq F sched x₀ k).currentMu sched + nu / 2) /
          ((cnmtrSeq F sched x₀ k).currentMu sched + nu) ≤ q := by
        dsimp only [q]
        rw [div_le_div_iff₀ (add_pos hmuk_pos hnu) (by linarith [sched.cEps_pos])]
        nlinarith
      exact h1.trans h2
    exact hstep.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  have hmain : ∀ m : ℕ,
      ‖(cnmtrSeq F sched x₀ (m + K)).point - xStar‖ ≤ r1 ∧
      ‖(cnmtrSeq F sched x₀ (m + K + 1)).point - xStar‖ ≤
        q * ‖(cnmtrSeq F sched x₀ (m + K)).point - xStar‖ := by
    intro m
    induction m with
    | zero =>
      simpa using ⟨heK_le, hstep_contr K (by omega) hK_Kdt heK_le⟩
    | succ m ih =>
      have he_succ_le : ‖(cnmtrSeq F sched x₀ (m + 1 + K)).point - xStar‖ ≤ r1 := by
        have heq : m + 1 + K = m + K + 1 := by omega
        rw [heq]
        calc
          ‖(cnmtrSeq F sched x₀ (m + K + 1)).point - xStar‖
              ≤ q * ‖(cnmtrSeq F sched x₀ (m + K)).point - xStar‖ := ih.2
          _ ≤ 1 * r1 := mul_le_mul hq_lt_one.le ih.1 (norm_nonneg _) zero_le_one
          _ = r1 := one_mul r1
      exact ⟨he_succ_le, hstep_contr (m + 1 + K) (by omega) (by omega) he_succ_le⟩
  refine ⟨K, M, hM_pos, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    have heq : k = m + K := by omega
    rw [heq]
    exact hJac_bound _ ((hmain m).1.trans hr1_le_r0)
  · intro k hk
    exact (hKF k (by omega)).2.1
  · intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact (hKF k' (by omega)).2.2.1
  · intro k hk
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    have heq : k = m + K := by omega
    rw [heq]
    exact (hmain m).2

/-- Theorem  (part 3, `\eqref{EK1LESUP}`): the sequence `{x_k}` converges
linearly to `x*` (`‖x_{k+1} - x*‖ ≤ q ‖x_k - x*‖` for `k ≥ K` with `q ∈ (0, 1)`) and
`lim_{k → ∞} x_k = x*`. -/
theorem singular_local_linear_convergence [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {nu : ℝ} {L : NNReal}
    (hF : ∀ x : E, DifferentiableAt ℝ F x) (hlip : LipschitzWith L (fderiv ℝ F))
    (hcons : HasLinearConservationLaw F c) (hnu : 0 < nu)
    (hoslc : HasOneSidedLipschitzOnSubspace F c nu)
    (sched : TrustRegionSchedule) (x₀ xStar : E) {φ : ℕ → ℕ}
    (hphi : StrictMono φ)
    (hlim : Filter.Tendsto (fun i ↦ (cnmtrSeq F sched x₀ (φ i)).point)
      Filter.atTop (nhds xStar)) :
    (∃ K : ℕ, ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k ≥ K,
      ‖(cnmtrSeq F sched x₀ (k + 1)).point - xStar‖ ≤
        q * ‖(cnmtrSeq F sched x₀ k).point - xStar‖) ∧
      Filter.Tendsto (fun k ↦ (cnmtrSeq F sched x₀ k).point) Filter.atTop (nhds xStar) := by
  by_cases hex : ∃ k₀ : ℕ, F (cnmtrSeq F sched x₀ k₀).point = 0
  · obtain ⟨k₀, hconst⟩ := singular_exists_tail_const_of_root hcons hF hnu hoslc sched x₀ xStar
      hphi hlim hex
    refine ⟨⟨k₀, 1 / 2, ⟨by norm_num, by norm_num⟩, fun k hk ↦ ?_⟩, ?_⟩
    · rw [hconst (k + 1) (by omega), hconst k hk, sub_self, norm_zero, mul_zero]
    · have hev : (fun k ↦ (cnmtrSeq F sched x₀ k).point) =ᶠ[Filter.atTop] fun _ ↦ xStar := by
        filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
        exact hconst k hk
      exact tendsto_const_nhds.congr' hev.symm
  · have hnonzero : ∀ k : ℕ, F (cnmtrSeq F sched x₀ k).point ≠ 0 := fun k hk ↦ hex ⟨k, hk⟩
    obtain ⟨K, _, _, _, _, _, hlin⟩ :=
      singular_local_linear_data hF hlip hcons hnu hoslc sched x₀ xStar hphi hlim hnonzero
    set q := (sched.cEps + nu / 2) / (sched.cEps + nu)
    have hq_mem : q ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith [sched.cEps_pos]) (by linarith [sched.cEps_pos]),
        (div_lt_one (by linarith [sched.cEps_pos])).mpr (by linarith)⟩
    have hgeom : ∀ m : ℕ, ‖(cnmtrSeq F sched x₀ (m + K)).point - xStar‖ ≤
        q ^ m * ‖(cnmtrSeq F sched x₀ K).point - xStar‖ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have heq : m + 1 + K = m + K + 1 := by omega
        rw [heq, pow_succ']
        calc
          ‖(cnmtrSeq F sched x₀ (m + K + 1)).point - xStar‖
              ≤ q * ‖(cnmtrSeq F sched x₀ (m + K)).point - xStar‖ :=
                hlin (m + K) (Nat.le_add_left K m)
          _ ≤ q * (q ^ m * ‖(cnmtrSeq F sched x₀ K).point - xStar‖) :=
                mul_le_mul_of_nonneg_left ih hq_mem.1.le
          _ = q * q ^ m * ‖(cnmtrSeq F sched x₀ K).point - xStar‖ := by ring
    have hpow_tendsto : Filter.Tendsto
        (fun m : ℕ ↦ q ^ m * ‖(cnmtrSeq F sched x₀ K).point - xStar‖)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_mem.1.le hq_mem.2).mul_const
        ‖(cnmtrSeq F sched x₀ K).point - xStar‖
    have hshift_norm : Filter.Tendsto
        (fun m : ℕ ↦ ‖(cnmtrSeq F sched x₀ (m + K)).point - xStar‖)
        Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_tendsto
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall hgeom)
    have hnorm_tendsto : Filter.Tendsto
        (fun k ↦ ‖(cnmtrSeq F sched x₀ k).point - xStar‖) Filter.atTop (nhds 0) :=
      (Filter.tendsto_add_atTop_iff_nat K).mp hshift_norm
    exact ⟨⟨K, q, hq_mem, hlin⟩,
      tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tendsto)⟩

/-- Theorem  (part 4, `\eqref{SUPEK1EK}`): superlinear convergence of `{x_k}`
to `x*`, expressed both as `∀ ε > 0, ∃ K, ∀ k ≥ K, ‖x_{k+1} - x*‖ ≤ ε ‖x_k - x*‖` and as
`lim_{k → ∞} ‖x_{k+1} - x*‖ / ‖x_k - x*‖ = 0` when `x_k ≠ x*` eventually. -/
theorem singular_local_superlinear_convergence [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {nu : ℝ} {L : NNReal}
    (hF : ∀ x : E, DifferentiableAt ℝ F x) (hlip : LipschitzWith L (fderiv ℝ F))
    (hcons : HasLinearConservationLaw F c) (hnu : 0 < nu)
    (hoslc : HasOneSidedLipschitzOnSubspace F c nu)
    (sched : TrustRegionSchedule) (x₀ xStar : E) {φ : ℕ → ℕ}
    (hphi : StrictMono φ)
    (hlim : Filter.Tendsto (fun i ↦ (cnmtrSeq F sched x₀ (φ i)).point)
      Filter.atTop (nhds xStar)) :
    (∀ eps > 0, ∃ K : ℕ, ∀ k ≥ K,
      ‖(cnmtrSeq F sched x₀ (k + 1)).point - xStar‖ ≤
        eps * ‖(cnmtrSeq F sched x₀ k).point - xStar‖) ∧
    ((∀ᶠ k in Filter.atTop, (cnmtrSeq F sched x₀ k).point ≠ xStar) →
      Filter.Tendsto
        (fun k ↦ ‖(cnmtrSeq F sched x₀ (k + 1)).point - xStar‖ /
          ‖(cnmtrSeq F sched x₀ k).point - xStar‖)
        Filter.atTop (nhds 0)) := by
  by_cases hex : ∃ k₀ : ℕ, F (cnmtrSeq F sched x₀ k₀).point = 0
  · obtain ⟨k₀, hconst⟩ := singular_exists_tail_const_of_root hcons hF hnu hoslc sched x₀ xStar
      hphi hlim hex
    refine ⟨fun eps _ ↦ ⟨k₀, fun k hk ↦ ?_⟩, fun hne ↦ ?_⟩
    · rw [hconst (k + 1) (by omega), hconst k hk, sub_self, norm_zero, mul_zero]
    · obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (hne.and (Filter.eventually_ge_atTop k₀))
      exact absurd (hconst k (hk k le_rfl).2) (hk k le_rfl).1
  · have hnonzero : ∀ k : ℕ, F (cnmtrSeq F sched x₀ k).point ≠ 0 := fun k hk ↦ hex ⟨k, hk⟩
    obtain ⟨hFxStar, horth⟩ :=
      singular_local_limit_and_orthogonal hF hlip hcons hnu hoslc sched x₀ xStar hphi hlim
    obtain ⟨K, M, _, hJac, hsucc, hacc, _⟩ :=
      singular_local_linear_data hF hlip hcons hnu hoslc sched x₀ xStar hphi hlim hnonzero
    have hdt_inf :=
      singular_local_stepSize_tendsto_atTop hF hlip hcons hnu hoslc sched x₀ hnonzero
    have hx_tendsto :=
      (singular_local_linear_convergence hF hlip hcons hnu hoslc sched x₀ xStar hphi hlim).2
    obtain ⟨Kmu, hKmu⟩ := Filter.eventually_atTop.mp
      (hdt_inf.eventually_gt_atTop (1 / sched.cEps))
    set rate : ℕ → ℝ := fun k ↦
      ((1 / (cnmtrSeq F sched x₀ k).stepSize + M / (cnmtrSeq F sched x₀ k).stepSize +
        (1 / 2 : ℝ) * (L : ℝ) * ‖(cnmtrSeq F sched x₀ k).point - xStar‖) / nu)
    have hbound_rate : ∀ k ≥ max K Kmu,
        ‖(cnmtrSeq F sched x₀ (k + 1)).point - xStar‖ ≤
          rate k * ‖(cnmtrSeq F sched x₀ k).point - xStar‖ := by
      intro k hk
      have hkK : K ≤ k := le_trans (le_max_left _ _) hk
      have hkKmu : Kmu ≤ k := le_trans (le_max_right _ _) hk
      have hstep := singular_error_step_bound hF hlip hcons hnu hoslc sched x₀ xStar hFxStar
        k (horth (k + 1)) (hsucc k hkK)
      have hmu_eq : (cnmtrSeq F sched x₀ k).currentMu sched =
          1 / (cnmtrSeq F sched x₀ k).stepSize := by
        rw [ContinuationIterate.currentMu_of_accepted (hacc k hkK)]
        exact regParam_of_gt (hKmu k hkKmu)
      have hdt_pos : 0 < (cnmtrSeq F sched x₀ k).stepSize :=
        cnmtrSeq_stepSize_pos F sched x₀ k
      have hmuk_pos : 0 < (cnmtrSeq F sched x₀ k).currentMu sched :=
        (cnmtrSeq_currentMu_pos_and_le F sched x₀ k).1
      have hnum : (cnmtrSeq F sched x₀ k).currentMu sched +
          ‖fderiv ℝ F (cnmtrSeq F sched x₀ k).point‖ / (cnmtrSeq F sched x₀ k).stepSize +
          (1 / 2 : ℝ) * (L : ℝ) * ‖(cnmtrSeq F sched x₀ k).point - xStar‖ ≤
          1 / (cnmtrSeq F sched x₀ k).stepSize + M / (cnmtrSeq F sched x₀ k).stepSize +
            (1 / 2 : ℝ) * (L : ℝ) * ‖(cnmtrSeq F sched x₀ k).point - xStar‖ := by
        rw [hmu_eq]
        have hM_div : ‖fderiv ℝ F (cnmtrSeq F sched x₀ k).point‖ /
            (cnmtrSeq F sched x₀ k).stepSize ≤ M / (cnmtrSeq F sched x₀ k).stepSize :=
          div_le_div_of_nonneg_right (hJac k hkK) hdt_pos.le
        linarith
      have hcoef : ((cnmtrSeq F sched x₀ k).currentMu sched +
          ‖fderiv ℝ F (cnmtrSeq F sched x₀ k).point‖ / (cnmtrSeq F sched x₀ k).stepSize +
          (1 / 2 : ℝ) * (L : ℝ) * ‖(cnmtrSeq F sched x₀ k).point - xStar‖) /
          ((cnmtrSeq F sched x₀ k).currentMu sched + nu) ≤ rate k := by
        dsimp only [rate]
        have h1 := div_le_div_of_nonneg_right hnum (add_pos hmuk_pos hnu).le
        have h2 : (1 / (cnmtrSeq F sched x₀ k).stepSize + M / (cnmtrSeq F sched x₀ k).stepSize +
            (1 / 2 : ℝ) * (L : ℝ) * ‖(cnmtrSeq F sched x₀ k).point - xStar‖) /
            ((cnmtrSeq F sched x₀ k).currentMu sched + nu) ≤
            (1 / (cnmtrSeq F sched x₀ k).stepSize + M / (cnmtrSeq F sched x₀ k).stepSize +
              (1 / 2 : ℝ) * (L : ℝ) * ‖(cnmtrSeq F sched x₀ k).point - xStar‖) / nu :=
          div_le_div_of_nonneg_left (by positivity) hnu (by linarith)
        exact h1.trans h2
      exact hstep.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
    have hinv_dt : Filter.Tendsto (fun k ↦ 1 / (cnmtrSeq F sched x₀ k).stepSize)
        Filter.atTop (nhds 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hdt_inf
    have hM_dt : Filter.Tendsto (fun k ↦ M / (cnmtrSeq F sched x₀ k).stepSize)
        Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv_dt.const_mul M
    have herr_norm : Filter.Tendsto (fun k ↦ ‖(cnmtrSeq F sched x₀ k).point - xStar‖)
        Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hx_tendsto)
    have hrate_tendsto : Filter.Tendsto rate Filter.atTop (nhds 0) := by
      have hsum : Filter.Tendsto
          (fun k ↦ 1 / (cnmtrSeq F sched x₀ k).stepSize + M / (cnmtrSeq F sched x₀ k).stepSize +
            (1 / 2 : ℝ) * (L : ℝ) * ‖(cnmtrSeq F sched x₀ k).point - xStar‖)
          Filter.atTop (nhds (0 + 0 + (1 / 2 : ℝ) * (L : ℝ) * 0)) :=
        (hinv_dt.add hM_dt).add (herr_norm.const_mul _)
      simpa [rate] using hsum.div_const nu
    refine ⟨fun eps heps ↦ ?_, fun hne ↦ ?_⟩
    · obtain ⟨K', hK'⟩ := Filter.eventually_atTop.mp
        ((hrate_tendsto.eventually (gt_mem_nhds heps)).and
          (Filter.eventually_ge_atTop (max K Kmu)))
      refine ⟨K', fun k hk ↦ ?_⟩
      calc
        ‖(cnmtrSeq F sched x₀ (k + 1)).point - xStar‖
            ≤ rate k * ‖(cnmtrSeq F sched x₀ k).point - xStar‖ :=
              hbound_rate k (hK' k hk).2
        _ ≤ eps * ‖(cnmtrSeq F sched x₀ k).point - xStar‖ :=
              mul_le_mul_of_nonneg_right (hK' k hk).1.le (norm_nonneg _)
    · have hev_le : (fun k ↦ ‖(cnmtrSeq F sched x₀ (k + 1)).point - xStar‖ /
          ‖(cnmtrSeq F sched x₀ k).point - xStar‖) ≤ᶠ[Filter.atTop] rate := by
        filter_upwards [hne, Filter.eventually_ge_atTop (max K Kmu)] with k hne_k hk
        have hpos : 0 < ‖(cnmtrSeq F sched x₀ k).point - xStar‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr hne_k)
        exact (div_le_iff₀ hpos).mpr (hbound_rate k hk)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate_tendsto
        (Filter.Eventually.of_forall fun _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))
        hev_le

/-- Theorem  (complete statement, `\eqref{SLSESTRHO}`–`\eqref{SUPEK1EK}`):
if `{x_k}` has a subsequence converging to `x*` and no iterate hits an exact root, then
`F(x*) = 0`, `⟪c, x_k - x*⟫ = 0` for all `k`, `Δt_k → ∞`, and `{x_k}` converges linearly and
superlinearly to `x*`. -/
theorem singular_local_superlinear_convergence_full [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {nu : ℝ} {L : NNReal}
    (hF : ∀ x : E, DifferentiableAt ℝ F x) (hlip : LipschitzWith L (fderiv ℝ F))
    (hcons : HasLinearConservationLaw F c) (hnu : 0 < nu)
    (hoslc : HasOneSidedLipschitzOnSubspace F c nu)
    (sched : TrustRegionSchedule) (x₀ xStar : E) {φ : ℕ → ℕ}
    (hphi : StrictMono φ)
    (hlim : Filter.Tendsto (fun i ↦ (cnmtrSeq F sched x₀ (φ i)).point)
      Filter.atTop (nhds xStar))
    (hnonzero : ∀ k : ℕ, F (cnmtrSeq F sched x₀ k).point ≠ 0) :
    (F xStar = 0 ∧ ∀ k : ℕ, inner ℝ c ((cnmtrSeq F sched x₀ k).point - xStar) = 0) ∧
    Filter.Tendsto (fun k ↦ (cnmtrSeq F sched x₀ k).stepSize) Filter.atTop Filter.atTop ∧
    ((∃ K : ℕ, ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k ≥ K,
      ‖(cnmtrSeq F sched x₀ (k + 1)).point - xStar‖ ≤
        q * ‖(cnmtrSeq F sched x₀ k).point - xStar‖) ∧
      Filter.Tendsto (fun k ↦ (cnmtrSeq F sched x₀ k).point) Filter.atTop (nhds xStar)) ∧
    ((∀ eps > 0, ∃ K : ℕ, ∀ k ≥ K,
      ‖(cnmtrSeq F sched x₀ (k + 1)).point - xStar‖ ≤
        eps * ‖(cnmtrSeq F sched x₀ k).point - xStar‖) ∧
      ((∀ᶠ k in Filter.atTop, (cnmtrSeq F sched x₀ k).point ≠ xStar) →
        Filter.Tendsto
          (fun k ↦ ‖(cnmtrSeq F sched x₀ (k + 1)).point - xStar‖ /
            ‖(cnmtrSeq F sched x₀ k).point - xStar‖)
          Filter.atTop (nhds 0))) :=
  ⟨singular_local_limit_and_orthogonal hF hlip hcons hnu hoslc sched x₀ xStar hphi hlim,
    singular_local_stepSize_tendsto_atTop hF hlip hcons hnu hoslc sched x₀ hnonzero,
    singular_local_linear_convergence hF hlip hcons hnu hoslc sched x₀ xStar hphi hlim,
    singular_local_superlinear_convergence hF hlip hcons hnu hoslc sched x₀ xStar hphi hlim⟩

/-- Theorem 4 expressed via the shared `PaperLib.Optimization.ConvergesQSuperlinearlyTo`
carrier from `PaperLib.Optimization.TrustRegion.ConvergenceRate`. -/
theorem singular_local_convergesQSuperlinearlyTo [FiniteDimensional ℝ E]
    {F : E → E} {c : E} {nu : ℝ} {L : NNReal}
    (hF : ∀ x : E, DifferentiableAt ℝ F x) (hlip : LipschitzWith L (fderiv ℝ F))
    (hcons : HasLinearConservationLaw F c) (hnu : 0 < nu)
    (hoslc : HasOneSidedLipschitzOnSubspace F c nu)
    (sched : TrustRegionSchedule) (x₀ xStar : E) {φ : ℕ → ℕ}
    (hphi : StrictMono φ)
    (hlim : Filter.Tendsto (fun i ↦ (cnmtrSeq F sched x₀ (φ i)).point)
      Filter.atTop (nhds xStar)) :
    Optimization.ConvergesQSuperlinearlyTo
      (fun k ↦ (cnmtrSeq F sched x₀ k).point) xStar := by
  rw [Optimization.convergesQSuperlinearlyTo_iff]
  intro eps heps
  obtain ⟨K, hK⟩ :=
    (singular_local_superlinear_convergence hF hlip hcons hnu hoslc sched x₀ xStar hphi hlim).1
      eps heps
  refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  simpa [dist_eq_norm] using hK k hk

/-- Intended-domain joint-satisfiability check for the singular Jacobian regime on
`EuclideanSpace ℝ (Fin 2)`: the conservation-law system `F(x₀, x₁) = (x₁ - x₀, x₀ - x₁)` with
conservation vector `c = (1, 1) ≠ 0` has singular Jacobian everywhere
(`¬ Surjective (fderiv ℝ F x)`), satisfies `HasLinearConservationLaw F c` and
`HasOneSidedLipschitzOnSubspace F c 2`, and from initial point `x₀ = (1, 0)` (`F x₀ ≠ 0`)
generates a bounded sequence preserving `x₀ + x₁ = 1` whose unique cluster point
`x* = (1/2, 1/2)` is approached Q-superlinearly by Algorithm CNMTr. -/
theorem singular_conservation_sanity_check :
    let F : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 ![v 1 - v 0, v 0 - v 1]
          map_add' := fun u v ↦ by
            ext i
            fin_cases i <;> (simp; ring)
          map_smul' := fun r v ↦ by
            ext i
            fin_cases i <;> (simp; ring) }
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    c ≠ 0 ∧
      F x₀ ≠ 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ¬ Function.Surjective (fderiv ℝ F x)) ∧
      HasLinearConservationLaw F c ∧
      HasOneSidedLipschitzOnSubspace F c 2 ∧
      (∀ k : ℕ, inner ℝ c (cnmtrSeq F defaultSchedule x₀ k).point = inner ℝ c x₀) ∧
      Filter.Tendsto (fun k : ℕ ↦ ‖F (cnmtrSeq F defaultSchedule x₀ k).point‖)
        Filter.atTop (nhds 0) ∧
      Optimization.ConvergesQSuperlinearlyTo
        (fun k : ℕ ↦ (cnmtrSeq F defaultSchedule x₀ k).point) xStar := by
  intro F c x₀ xStar
  have hdiff : ∀ x : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ F x := fun _ ↦ F.differentiableAt
  have hfderiv : fderiv ℝ F = fun _ ↦ F := by
    ext x v i
    rw [F.fderiv]
  have hlip : LipschitzWith 0 (fderiv ℝ F) := by
    rw [hfderiv]
    exact LipschitzWith.const F
  have hc_ne : c ≠ 0 := by
    intro h0
    have hcoord : c 0 = 0 := by rw [h0]; rfl
    change (1 : ℝ) = 0 at hcoord
    norm_num at hcoord
  have hx₀_ne : F x₀ ≠ 0 := by
    intro h0
    have hcoord : (F x₀) 0 = 0 := by rw [h0]; rfl
    change (0 : ℝ) - 1 = 0 at hcoord
    norm_num at hcoord
  have hcons : HasLinearConservationLaw F c := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    change (F x) 0 * c 0 + (F x) 1 * c 1 = 0
    have h0 : (F x) 0 = x 1 - x 0 := rfl
    have h1 : (F x) 1 = x 0 - x 1 := rfl
    have hc0 : c 0 = 1 := rfl
    have hc1 : c 1 = 1 := rfl
    rw [h0, h1, hc0, hc1]
    ring
  have hoslc : HasOneSidedLipschitzOnSubspace F c 2 := by
    intro x y hy
    rw [F.fderiv]
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hy
    have hcy : y 0 * c 0 + y 1 * c 1 = 0 := hy
    have hc0 : c 0 = 1 := rfl
    have hc1 : c 1 = 1 := rfl
    rw [hc0, hc1] at hcy
    have hy1 : y 1 = -y 0 := by linarith
    rw [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
    change (F y) 0 * y 0 + (F y) 1 * y 1 ≤ -2 * (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2)
    have hFy0 : (F y) 0 = y 1 - y 0 := rfl
    have hFy1 : (F y) 1 = y 0 - y 1 := rfl
    rw [hFy0, hFy1]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hy1]
    nlinarith [sq_nonneg (y 0)]
  have hbij : ∀ k : ℕ, ∀ mu : ℝ, 0 < mu → mu ≤ defaultSchedule.cEps →
      Function.Bijective (shiftedNegJacobian F (cnmtrSeq F defaultSchedule x₀ k).point mu) :=
    fun _ mu hmu _ ↦
      shiftedNegJacobian_bijective_of_oneSidedLipschitz hcons (hdiff _) zero_lt_two (hoslc _) hmu
  have hinv : ∀ k : ℕ, inner ℝ c (cnmtrSeq F defaultSchedule x₀ k).point = inner ℝ c x₀ :=
    cnmtrSeq_preserves_linearConservationLaw hcons defaultSchedule x₀ hdiff hbij
  have hres :=
    (singular_residual_norm_tendsto_zero hdiff hlip hcons zero_lt_two hoslc defaultSchedule x₀).2
  have hconv : Filter.Tendsto (fun k : ℕ ↦ (cnmtrSeq F defaultSchedule x₀ k).point)
      Filter.atTop (nhds xStar) := by
    have hsum_eq : ∀ k : ℕ,
        (cnmtrSeq F defaultSchedule x₀ k).point 0 +
          (cnmtrSeq F defaultSchedule x₀ k).point 1 = 1 := by
      intro k
      have hk := hinv k
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hk
      have hlhs : (cnmtrSeq F defaultSchedule x₀ k).point 0 * c 0 +
          (cnmtrSeq F defaultSchedule x₀ k).point 1 * c 1 =
          x₀ 0 * c 0 + x₀ 1 * c 1 := hk
      have hc0 : c 0 = 1 := rfl
      have hc1 : c 1 = 1 := rfl
      have hx00 : x₀ 0 = 1 := rfl
      have hx01 : x₀ 1 = 0 := rfl
      rw [hc0, hc1, hx00, hx01] at hlhs
      linarith
    have herr_le : ∀ k : ℕ,
        ‖(cnmtrSeq F defaultSchedule x₀ k).point - xStar‖ ≤
          ‖F (cnmtrSeq F defaultSchedule x₀ k).point‖ := by
      intro k
      set z := (cnmtrSeq F defaultSchedule x₀ k).point
      have hzsum := hsum_eq k
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two, Fin.sum_univ_two]
      have hd0 : (z - xStar) 0 = z 0 - 1 / 2 := rfl
      have hd1 : (z - xStar) 1 = z 1 - 1 / 2 := rfl
      have hf0 : (F z) 0 = z 1 - z 0 := rfl
      have hf1 : (F z) 1 = z 0 - z 1 := rfl
      rw [hd0, hd1, hf0, hf1]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    have hnorm0 : Filter.Tendsto
        (fun k : ℕ ↦ ‖(cnmtrSeq F defaultSchedule x₀ k).point - xStar‖)
        Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hres
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall herr_le)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0
  refine ⟨hc_ne, hx₀_ne,
    fun x ↦ hasLinearConservationLaw_not_surjective hcons hc_ne (hdiff x),
    hcons, hoslc, hinv, hres, ?_⟩
  exact singular_local_convergesQSuperlinearlyTo hdiff hlip hcons zero_lt_two hoslc
    defaultSchedule x₀ xStar strictMono_id hconv

end LocalSuperlinearConvergence

end Papers.arxiv_2006_02634
