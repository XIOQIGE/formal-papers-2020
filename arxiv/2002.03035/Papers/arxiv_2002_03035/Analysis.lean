module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adil Salim, Anna Korba, Giulia Luise, "The
   Wasserstein Proximal Gradient Algorithm", arXiv:2002.03035v3, https://arxiv.org/abs/2002.03035.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_03035.Algorithm

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Non-Asymptotic Analysis of the Wasserstein Proximal Gradient Algorithm

Formalization under standard Lean axioms of the non-asymptotic convergence analysis for the
Wasserstein Forward-Backward Euler scheme on `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))`
minimizing the composite functional `𝒢(μ) = ℰ_F(μ) + ℋ(μ)`.

## Main declarations

* `Papers.arxiv_2002_03035.lem_forward` and
  `Papers.arxiv_2002_03035.otMap_forwardStep_comp_forwardMap_ae_eq_id`: Brenier optimality of the
  forward gradient map `I - γ ∇ F`, preservation of Lebesgue absolute continuity (`P₂ʳ(ℝᵈ)`) for
  `γ * L < 1`, and almost-everywhere inversion of the backward optimal transport map.
* `Papers.arxiv_2002_03035.jkoSubgrad` and `Papers.arxiv_2002_03035.lem_jko`: canonical strong
  Fréchet subgradient witness `γ⁻¹ • (T_μ^ν - I) ∈ ∂ℋ(μ)` and domain/regularity properties of JKO
  minimizers, together with iterate regularity (`isRegularWasserstein_mu_of_isFBSequence`,
  `isRegularWasserstein_nu_succ_of_isFBSequence`) and trajectory uniqueness (`unique_isFBSequence`,
  `existsUnique_isFBSequence_of_assumptionB2`).
* `Papers.arxiv_2002_03035.lem_general_geo_cvx`: subgradient inequality along generalized geodesics
  `⟨ξ ∘ T_ν^μ, T_ν^π - T_ν^μ⟩_ν ≤ ℋ(π) - ℋ(μ)` for functionals convex along generalized geodesics.
* `Papers.arxiv_2002_03035.fbMapY`, `Papers.arxiv_2002_03035.fbMapX`,
  `Papers.arxiv_2002_03035.thm_descent`, and `Papers.arxiv_2002_03035.compositeObj_mu_succ_le`:
  forward-backward transport maps `Y_{n+1} = T_{ν_{n+1}}^{μ_{n+1}}` and
  `X_{n+1} = Y_{n+1} ∘ (I - γ ∇ F)`, explicit-implicit Euler transport identities, potential
  smoothness descent bound, and composite objective descent without convexity of `F`.
* `Papers.arxiv_2002_03035.lem_evi_prox`, `Papers.arxiv_2002_03035.lem_evi_grad`,
  `Papers.arxiv_2002_03035.prop_evi_strong`, and `Papers.arxiv_2002_03035.prop_evi`: proximal and
  gradient step Evolution Variational Inequalities and the composite discrete EVI.
* `Papers.arxiv_2002_03035.thm_evi`, `Papers.arxiv_2002_03035.cor_cvx_lyapunov`,
  `Papers.arxiv_2002_03035.cor_cvx`, `Papers.arxiv_2002_03035.cor_cvx_ereal`,
  `Papers.arxiv_2002_03035.dist_sq_le_pow_mul_of_isFBSequence`, and
  `Papers.arxiv_2002_03035.cor_scvx`: specialization of the discrete EVI to global minimizers
  `μ_star`, `O(1 / n)` sublinear objective convergence in the convex case, and `(1 - γ λ)^n` linear
  Wasserstein convergence in the strongly convex case.

## Source correspondence

Read against `Analysis.tex` (Section 4) and `proofs.tex` (Appendices C–K, lines 49–288 of
`arXiv:2002.03035v3`):

* Subsection 4.1 (`Analysis.tex:10–45`, Appendices C–E, `proofs.tex:49–133`):
  - Lemma 2 (`Analysis.tex:13–18`, Appendix C, `proofs.tex:49–77`, Eqs. (23)–(26)):
    `otMap_forwardStep_ae_eq_of_mul_le_one`, `isRegularWasserstein_forwardStep`, `lem_forward`,
    `otMap_forwardStep_comp_forwardMap_ae_eq_id`.
  - Lemma 3 and Eq. (19) (`Analysis.tex:19–33`, Appendix D, `proofs.tex:79–81`): `jkoSubgrad`,
    `jkoSubgrad_mem_strongSubdiff`, `otMap_eq_id_add_smul_jkoSubgrad`, `lem_jko`,
    `otMap_ae_eq_id_sub_smul_jkoSubgrad_comp`.
  - Iterate regularity and trajectory uniqueness (`Analysis.tex:34–35`):
    `apply_ne_top_mu_succ_of_isFBSequence`, `mem_effectiveDomain_mu_succ_of_isFBSequence`,
    `isRegularWasserstein_mu_of_isFBSequence`, `isRegularWasserstein_nu_succ_of_isFBSequence`,
    `unique_isFBSequence`, `existsUnique_isFBSequence_of_assumptionB2`.
  - Lemma 4 (`Analysis.tex:37–44`, Eq. (20), Appendix E, `proofs.tex:109–133`, Eq. (27)):
    `lem_general_geo_cvx`.
* Subsection 4.2 (`Analysis.tex:49–59`, Appendix F, `proofs.tex:135–203`):
  - Transport maps and identities (Eqs. (29)–(32), (36)): `fbMapY`, `fbMapX`, `fbMapY_ae_eq`,
    `fbMapX_ae_eq`, `pushforwardL2_fbMapX`, `potentialObj_mu_succ_toReal_le`.
  - Theorem 5 (`Analysis.tex:52–58`, Appendix F, `proofs.tex:135–203`): `thm_descent`,
    `compositeObj_mu_succ_le`.
* Subsection 4.3 (`Analysis.tex:61–91`, Appendices G–I, `proofs.tex:205–261`):
  - Lemma 6 (`Analysis.tex:65–70`, Appendix G, `proofs.tex:205–217`, Eq. (37)):
    `lem_evi_prox_step`, `lem_evi_prox`.
  - Lemma 7 (`Analysis.tex:72–77`, Appendix H, `proofs.tex:219–235`, Eq. (38)):
    `dist_sq_forwardStep_le`, `lem_evi_grad`, `lem_evi_grad_ereal`.
  - Proposition 8 and Eq. (21) (`Analysis.tex:79–91`, Appendix I, `proofs.tex:237–261`, Eq. (40)):
    `prop_evi_strong`, `prop_evi`.
* Subsection 4.4 (`Analysis.tex:92–120`, Appendices J–K, `proofs.tex:270–288`):
  - Theorem 9 (`Analysis.tex:94–99`): `thm_evi`, `thm_evi_ereal`.
  - Corollary 10 (`Analysis.tex:101–106`, Appendix J, `proofs.tex:270–281`): `cor_cvx_lyapunov`,
    `cor_cvx`, `cor_cvx_ereal`.
  - Corollary 11 (`Analysis.tex:107–112`, Appendix K, `proofs.tex:283–288`):
    `dist_sq_le_pow_mul_of_isFBSequence`, `cor_scvx`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Gradient RealInnerProductSpace

namespace Papers.arxiv_2002_03035

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "P2[" d "]" => TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))
local notation "meas[" d ", " μ "]" =>
  ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)))

/-! ### Identification of optimal transport maps and iterate regularity -/

/-- Auxiliary forward-step potential `u(x) = ‖x‖² / 2 - γ F(x)` whose gradient is `I - γ ∇ F`. -/
private def forwardPotential {d : ℕ} (F : E[d] → ℝ) (γ : ℝ) (x : E[d]) : ℝ :=
  ‖x‖ ^ 2 / 2 - γ * F x

/-- Under `AssumptionA1 L F`, `forwardPotential F γ` has gradient `forwardMap F γ x` at every
`x`. -/
private theorem hasGradientAt_forwardPotential {d : ℕ} {L : ℝ} {F : E[d] → ℝ}
    (hA1 : AssumptionA1 L F) (γ : ℝ) (x : E[d]) :
    HasGradientAt (forwardPotential F γ) (forwardMap F γ x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hnorm : HasFDerivAt (fun y : E[d] ↦ ‖y‖ ^ 2 / 2)
      (InnerProductSpace.toDual ℝ E[d] x) x := by
    have heq : (fun y : E[d] ↦ ‖y‖ ^ 2 / 2) = fun y : E[d] ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
      ext y; ring
    rw [heq]
    refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    ring
  have hF : HasFDerivAt (fun y : E[d] ↦ γ * F y)
      (γ • InnerProductSpace.toDual ℝ E[d] (∇ F x)) x :=
    ((hasGradientAt_iff_hasFDerivAt.1 (hA1.hasGradientAt x)).const_mul γ).congr_fderiv (by
      ext v; simp)
  refine (hnorm.sub hF).congr_fderiv ?_
  ext v
  simp [forwardMap_apply, map_sub, map_smul]

/-- Quadratic lower bound `u x + ⟪(I - γ ∇ F) x, y - x⟫ + ((1 - γ L) / 2) ‖x - y‖² ≤ u y` on the
forward-step potential `u(x) = ‖x‖² / 2 - γ F(x)` for `0 ≤ γ`. -/
private theorem forwardPotential_quadratic_lower {d : ℕ} {L : ℝ} {F : E[d] → ℝ}
    (hA1 : AssumptionA1 L F) {γ : ℝ} (hγ : 0 ≤ γ) (x y : E[d]) :
    forwardPotential F γ x + ⟪forwardMap F γ x, y - x⟫ +
      (1 - γ * L) / 2 * ‖x - y‖ ^ 2 ≤ forwardPotential F γ y := by
  have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫ + ‖x - y‖ ^ 2 := by
    have hadd := norm_add_sq_real x (y - x)
    rw [add_sub_cancel, norm_sub_rev] at hadd
    exact hadd
  have hsm : γ * F y ≤ γ * F x + γ * ⟪∇ F x, y - x⟫ + γ * (L / 2 * ‖x - y‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left (hA1.apply_le_add_inner_add x y) hγ
    linarith
  have hinn : ⟪forwardMap F γ x, y - x⟫ = ⟪x, y - x⟫ - γ * ⟪∇ F x, y - x⟫ := by
    rw [forwardMap_apply, inner_sub_left, real_inner_smul_left]
  simp only [forwardPotential]
  linarith

/-- Convexity of `forwardPotential F γ` on `ℝᵈ` when `0 ≤ γ` and `γ * L ≤ 1`. -/
private theorem convexOn_forwardPotential {d : ℕ} {L : ℝ} {F : E[d] → ℝ}
    (hA1 : AssumptionA1 L F) {γ : ℝ} (hγ : 0 ≤ γ) (hγL : γ * L ≤ 1) :
    ConvexOn ℝ univ (forwardPotential F γ) := by
  have hsupp : ∀ z w : E[d],
      forwardPotential F γ z + ⟪forwardMap F γ z, w - z⟫ ≤ forwardPotential F γ w := fun z w ↦ by
    have hq := forwardPotential_quadratic_lower hA1 hγ z w
    have hnn : 0 ≤ (1 - γ * L) / 2 * ‖z - w‖ ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.2 hγL) zero_le_two) (sq_nonneg _)
    linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : E[d] := a • x + b • y
  have hx := mul_le_mul_of_nonneg_left (hsupp z x) ha
  have hy := mul_le_mul_of_nonneg_left (hsupp z y) hb
  have hvec : a • (x - z) + b • (y - z) = 0 := by
    simp only [z, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
  have hzero : a * ⟪forwardMap F γ z, x - z⟫ + b * ⟪forwardMap F γ z, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hvec, inner_zero_right]
  have hsum : a * forwardPotential F γ z + b * forwardPotential F γ z = forwardPotential F γ z := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- For `0 ≤ γ`, `γ * L ≤ 1`, and `μ ∈ P₂ʳ(ℝᵈ)`, the Brenier optimal transport map from `μ` to the
forward pushforward `forwardStep F γ μ` coincides `μ`-almost everywhere with `forwardMap F γ`. -/
theorem otMap_forwardStep_ae_eq_of_mul_le_one {d : ℕ} {L : ℝ} {F : E[d] → ℝ}
    (hA1 : AssumptionA1 L F) {γ : ℝ} (hγ : 0 ≤ γ) (hγL : γ * L ≤ 1)
    {μ : P2[d]} (hμ : IsRegularWasserstein μ) :
    otMap μ (forwardStep F γ μ) =ᵐ[meas[d, μ]] forwardMap F γ :=
  otMap_ae_eq_of_convexOn_hasGradientAt hμ (convexOn_forwardPotential hA1 hγ hγL)
    (hasGradientAt_forwardPotential hA1 γ) (hA1.memLp_forwardMap γ μ)
    (hA1.forwardStep_eq_pushforwardL2 γ μ)

/-- Co-Lipschitz lower bound `(1 - γ * L) * ‖x - y‖ ≤ ‖forwardMap F γ x - forwardMap F γ y‖` under
`AssumptionA1 L F` and `0 ≤ γ`. -/
private theorem mul_norm_sub_le_norm_forwardMap_sub {d : ℕ} {L : ℝ} {F : E[d] → ℝ}
    (hA1 : AssumptionA1 L F) {γ : ℝ} (hγ : 0 ≤ γ) (x y : E[d]) :
    (1 - γ * L) * ‖x - y‖ ≤ ‖forwardMap F γ x - forwardMap F γ y‖ := by
  have hsub : x - y = (forwardMap F γ x - forwardMap F γ y) + γ • (∇ F x - ∇ F y) := by
    simp only [forwardMap_apply, smul_sub]
    abel
  have htri : ‖x - y‖ ≤ ‖forwardMap F γ x - forwardMap F γ y‖ + γ * ‖∇ F x - ∇ F y‖ := by
    calc ‖x - y‖
        = ‖(forwardMap F γ x - forwardMap F γ y) + γ • (∇ F x - ∇ F y)‖ := congrArg norm hsub
      _ ≤ ‖forwardMap F γ x - forwardMap F γ y‖ + ‖γ • (∇ F x - ∇ F y)‖ := norm_add_le _ _
      _ = ‖forwardMap F γ x - forwardMap F γ y‖ + γ * ‖∇ F x - ∇ F y‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ]
  have hlip : γ * ‖∇ F x - ∇ F y‖ ≤ γ * (L * ‖x - y‖) :=
    mul_le_mul_of_nonneg_left (hA1.lipschitz_grad x y) hγ
  linarith

/-- For `0 ≤ γ`, `γ * L < 1`, and `μ ∈ P₂ʳ(ℝᵈ)`, the forward-Euler pushforward
`forwardStep F γ μ` belongs to `P₂ʳ(ℝᵈ)`. -/
theorem isRegularWasserstein_forwardStep {d : ℕ} {L : ℝ} {F : E[d] → ℝ}
    (hA1 : AssumptionA1 L F) {γ : ℝ} (hγ : 0 ≤ γ) (hγL : γ * L < 1)
    {μ : P2[d]} (hμ : IsRegularWasserstein μ) :
    IsRegularWasserstein (forwardStep F γ μ) := by
  rw [isRegularWasserstein_iff, hA1.coe_forwardStep γ μ]
  set T : E[d] → E[d] := forwardMap F γ
  have hpos : 0 < 1 - γ * L := sub_pos.2 hγL
  have hT_inj : Function.Injective T := fun x y hxy ↦ by
    have hle := mul_norm_sub_le_norm_forwardMap_sub hA1 hγ x y
    change (1 - γ * L) * ‖x - y‖ ≤ ‖T x - T y‖ at hle
    rw [hxy, sub_self, norm_zero] at hle
    have hnorm0 : ‖x - y‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hpos
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hnorm0)
  set g : E[d] → E[d] := Function.invFun T
  have hleft : Function.LeftInverse g T := Function.leftInverse_invFun hT_inj
  set K : ℝ≥0 := ((1 - γ * L)⁻¹).toNNReal
  have hg_lip : LipschitzOnWith K g (range T) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    rcases hu with ⟨x, rfl⟩
    rcases hv with ⟨y, rfl⟩
    rw [hleft x, hleft y, dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal _ (inv_nonneg.2 hpos.le)]
    have hle : (1 - γ * L) * ‖x - y‖ ≤ ‖T x - T y‖ :=
      mul_norm_sub_le_norm_forwardMap_sub hA1 hγ x y
    exact (le_inv_mul_iff₀ hpos).2 hle
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  rw [Measure.map_apply (hA1.measurable_forwardMap γ) hs]
  have hsub : T ⁻¹' s ⊆ g '' (s ∩ range T) := fun x hx ↦ ⟨T x, ⟨hx, mem_range_self x⟩, hleft x⟩
  have hs_null : (volume : Measure E[d]) (s ∩ range T) = 0 :=
    measure_mono_null inter_subset_left hvol
  have himg_null : (volume : Measure E[d]) (g '' (s ∩ range T)) = 0 :=
    LipschitzOnWith.addHaar_image_eq_zero (volume : Measure E[d]) (volume : Measure E[d]) le_rfl
      (hg_lip.mono inter_subset_right) hs_null
  exact measure_mono_null hsub (hμ.absolutelyContinuous himg_null)

/-- **Optimal transport map and regularity of the forward Euler step**: if `F` is `L`-smooth,
`0 ≤ γ`, `γ * L < 1`, and `μ ∈ P₂ʳ(ℝᵈ)`, then the optimal transport map from `μ` to
`forwardStep F γ μ = (I - γ ∇ F)_# μ` equals `I - γ ∇ F` `μ`-almost everywhere, and
`forwardStep F γ μ` belongs to `P₂ʳ(ℝᵈ)`. -/
theorem lem_forward {d : ℕ} {L : ℝ} {F : E[d] → ℝ}
    (hA1 : AssumptionA1 L F) {γ : ℝ} (hγ : 0 ≤ γ) (hγL : γ * L < 1)
    {μ : P2[d]} (hμ : IsRegularWasserstein μ) :
    otMap μ (forwardStep F γ μ) =ᵐ[meas[d, μ]] forwardMap F γ ∧
      IsRegularWasserstein (forwardStep F γ μ) :=
  ⟨otMap_forwardStep_ae_eq_of_mul_le_one hA1 hγ hγL.le hμ,
    isRegularWasserstein_forwardStep hA1 hγ hγL hμ⟩

/-- Under `AssumptionA1 L F`, `0 ≤ γ`, `γ * L < 1`, and `μ ∈ P₂ʳ(ℝᵈ)`, the optimal transport map
from `forwardStep F γ μ` back to `μ` satisfies `T_{(I - γ ∇ F)_# μ}^μ ∘ (I - γ ∇ F) =ᵐ[μ] id`. -/
theorem otMap_forwardStep_comp_forwardMap_ae_eq_id {d : ℕ} {L : ℝ} {F : E[d] → ℝ}
    (hA1 : AssumptionA1 L F) {γ : ℝ} (hγ : 0 ≤ γ) (hγL : γ * L < 1)
    {μ : P2[d]} (hμ : IsRegularWasserstein μ) :
    (otMap (forwardStep F γ μ) μ ∘ forwardMap F γ) =ᵐ[meas[d, μ]] id := by
  obtain ⟨hot, hν⟩ := lem_forward hA1 hγ hγL hμ
  filter_upwards [(otMap_comp_otMap_ae_eq_id hμ hν).1, hot] with x hcomp hx
  simpa only [Function.comp_apply, hx] using hcomp

/-- Canonical strong Fréchet subgradient witness `x ↦ γ⁻¹ • (T_μ^ν(x) - x)` associated with a JKO
minimizer `μ ∈ JKO_{γ ℋ}(ν)`. -/
def jkoSubgrad {d : ℕ} (γ : ℝ) (μ ν : P2[d]) (x : E[d]) : E[d] :=
  γ⁻¹ • (otMap μ ν x - x)

/-- Defining lambda formula for `jkoSubgrad`. -/
theorem jkoSubgrad_def {d : ℕ} (γ : ℝ) (μ ν : P2[d]) :
    jkoSubgrad γ μ ν = fun x ↦ γ⁻¹ • (otMap μ ν x - x) := by rfl

/-- Pointwise evaluation formula for `jkoSubgrad`. -/
@[simp, grind =]
theorem jkoSubgrad_apply {d : ℕ} (γ : ℝ) (μ ν : P2[d]) (x : E[d]) :
    jkoSubgrad γ μ ν x = γ⁻¹ • (otMap μ ν x - x) := by rfl

/-- Borel measurability of `jkoSubgrad γ μ ν`. -/
theorem measurable_jkoSubgrad {d : ℕ} (γ : ℝ) (μ ν : P2[d]) :
    Measurable (jkoSubgrad γ μ ν) := by
  rw [jkoSubgrad_def]
  exact ((measurable_otMap μ ν).sub measurable_id).const_smul γ⁻¹

/-- Resolvent decomposition `T_μ^ν = I + γ • jkoSubgrad γ μ ν` for every `γ ≠ 0`. -/
theorem otMap_eq_id_add_smul_jkoSubgrad {d : ℕ} {γ : ℝ} (hγ : γ ≠ 0) (μ ν : P2[d]) :
    otMap μ ν = fun x ↦ x + γ • jkoSubgrad γ μ ν x := by
  ext x
  rw [jkoSubgrad_apply, smul_smul, mul_inv_cancel₀ hγ, one_smul, add_sub_cancel]

/-- Under `AssumptionB1 H` and `0 < γ`, for any JKO minimizer `μ ∈ jko γ H ν`, the canonical
witness `jkoSubgrad γ μ ν` belongs to `strongSubdiff H μ`. -/
theorem jkoSubgrad_mem_strongSubdiff {d : ℕ} {H : P2[d] → EReal} {γ : ℝ} {μ ν : P2[d]}
    (hB1 : AssumptionB1 H) (hγ : 0 < γ) (hμ : μ ∈ jko γ H ν) :
    jkoSubgrad γ μ ν ∈ strongSubdiff H μ := by
  have htop : H μ ≠ ⊤ := apply_ne_top_of_mem_jko hγ hB1.isProper hμ
  rw [jkoSubgrad_def]
  exact mem_strongSubdiff_of_mem_jko hγ hμ (hB1.ne_bot μ) htop
    (hB1.isRegularWasserstein_of_ne_top htop)

/-- **Domain membership, regularity, and subdifferential optimality of JKO steps**: under
`AssumptionB1 H` and `0 < γ`, any `μ ∈ jko γ H ν` lies in `effectiveDomain H ⊆ P₂ʳ(ℝᵈ)` and admits
a strong Fréchet subgradient `ξ ∈ strongSubdiff H μ` with `otMap μ ν = I + γ • ξ`. -/
theorem lem_jko {d : ℕ} {H : P2[d] → EReal} {γ : ℝ} {μ ν : P2[d]}
    (hB1 : AssumptionB1 H) (hγ : 0 < γ) (hμ : μ ∈ jko γ H ν) :
    μ ∈ effectiveDomain H ∧ IsRegularWasserstein μ ∧
      ∃ ξ ∈ strongSubdiff H μ, otMap μ ν = fun x ↦ x + γ • ξ x := by
  have htop : H μ ≠ ⊤ := apply_ne_top_of_mem_jko hγ hB1.isProper hμ
  exact ⟨mem_effectiveDomain_iff.2 htop, hB1.isRegularWasserstein_of_ne_top htop,
    jkoSubgrad γ μ ν, jkoSubgrad_mem_strongSubdiff hB1 hγ hμ,
    otMap_eq_id_add_smul_jkoSubgrad hγ.ne' μ ν⟩

/-- Backward transport fixed-point equation `T_ν^μ =ᵐ[ν] I - γ • (jkoSubgrad γ μ ν ∘ T_ν^μ)` for a
regular basepoint `ν ∈ P₂ʳ(ℝᵈ)` and JKO minimizer `μ ∈ jko γ H ν`. -/
theorem otMap_ae_eq_id_sub_smul_jkoSubgrad_comp {d : ℕ} {H : P2[d] → EReal} {γ : ℝ} {μ ν : P2[d]}
    (hB1 : AssumptionB1 H) (hγ : 0 < γ) (hν : IsRegularWasserstein ν) (hμ : μ ∈ jko γ H ν) :
    otMap ν μ =ᵐ[meas[d, ν]] fun y ↦ y - γ • jkoSubgrad γ μ ν (otMap ν μ y) := by
  have hμ_reg : IsRegularWasserstein μ := (lem_jko hB1 hγ hμ).2.1
  have hres := otMap_eq_id_add_smul_jkoSubgrad hγ.ne' μ ν
  filter_upwards [(otMap_comp_otMap_ae_eq_id hν hμ_reg).1] with y hy
  have hy' : otMap ν μ y + γ • jkoSubgrad γ μ ν (otMap ν μ y) = y := by
    simpa only [Function.comp_apply, hres, id_eq] using hy
  exact eq_sub_of_add_eq hy'

/-- Every post-initial iterate `μ (n + 1)` of a Forward-Backward Euler sequence has finite
regularizer value `H (μ (n + 1)) ≠ ⊤` under `AssumptionB1 H` and `0 < γ`. -/
theorem apply_ne_top_mu_succ_of_isFBSequence {d : ℕ} {F : E[d] → ℝ} {H : P2[d] → EReal}
    {γ : ℝ} {μ ν : ℕ → P2[d]} (hB1 : AssumptionB1 H) (hγ : 0 < γ)
    (hFB : IsFBSequence F H γ μ ν) (n : ℕ) : H (μ (n + 1)) ≠ ⊤ :=
  apply_ne_top_of_mem_jko hγ hB1.isProper (hFB.mu_succ n)

/-- Every post-initial iterate `μ (n + 1)` of a Forward-Backward Euler sequence lies in
`effectiveDomain H` under `AssumptionB1 H` and `0 < γ`. -/
theorem mem_effectiveDomain_mu_succ_of_isFBSequence {d : ℕ} {F : E[d] → ℝ} {H : P2[d] → EReal}
    {γ : ℝ} {μ ν : ℕ → P2[d]} (hB1 : AssumptionB1 H) (hγ : 0 < γ)
    (hFB : IsFBSequence F H γ μ ν) (n : ℕ) : μ (n + 1) ∈ effectiveDomain H :=
  mem_effectiveDomain_iff.2 (apply_ne_top_mu_succ_of_isFBSequence hB1 hγ hFB n)

/-- Every iterate `μ n` of a Forward-Backward Euler sequence starting at `μ 0 ∈ P₂ʳ(ℝᵈ)` belongs to
`P₂ʳ(ℝᵈ)` under `AssumptionB1 H` and `0 < γ`. -/
theorem isRegularWasserstein_mu_of_isFBSequence {d : ℕ} {F : E[d] → ℝ} {H : P2[d] → EReal}
    {γ : ℝ} {μ ν : ℕ → P2[d]} (hB1 : AssumptionB1 H) (hγ : 0 < γ)
    (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν) :
    ∀ n : ℕ, IsRegularWasserstein (μ n)
  | 0 => hμ₀
  | n + 1 => (lem_jko hB1 hγ (hFB.mu_succ n)).2.1

/-- Every intermediate forward iterate `ν (n + 1)` of a Forward-Backward Euler sequence starting at
`μ 0 ∈ P₂ʳ(ℝᵈ)` belongs to `P₂ʳ(ℝᵈ)` when `0 < γ` and `γ * L < 1`. -/
theorem isRegularWasserstein_nu_succ_of_isFBSequence {d : ℕ} {L : ℝ} {F : E[d] → ℝ}
    {H : P2[d] → EReal} {γ : ℝ} {μ ν : ℕ → P2[d]} (hA1 : AssumptionA1 L F)
    (hB1 : AssumptionB1 H) (hγ : 0 < γ) (hγL : γ * L < 1) (hμ₀ : IsRegularWasserstein (μ 0))
    (hFB : IsFBSequence F H γ μ ν) (n : ℕ) : IsRegularWasserstein (ν (n + 1)) := by
  rw [hFB.nu_succ n]
  exact isRegularWasserstein_forwardStep hA1 hγ.le hγL
    (isRegularWasserstein_mu_of_isFBSequence hB1 hγ hμ₀ hFB n)

/-- **Uniqueness of the Forward-Backward Euler trajectory**: under `AssumptionA1 L F`,
`AssumptionB1 H`, `AssumptionB3 H`, `0 < γ`, and `γ * L < 1`, any two Forward-Backward Euler
trajectories `(μ₁, ν₁)` and `(μ₂, ν₂)` initialized at the same regular law `μ₀ ∈ P₂ʳ(ℝᵈ)` satisfy
`μ₁ n = μ₂ n` and `ν₁ (n + 1) = ν₂ (n + 1)` for all `n : ℕ`. -/
theorem unique_isFBSequence {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ₀ : P2[d]} {μ₁ ν₁ μ₂ ν₂ : ℕ → P2[d]} (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H)
    (hB3 : AssumptionB3 H) (hγ : 0 < γ) (hγL : γ * L < 1) (hμ₀ : IsRegularWasserstein μ₀)
    (h₁ : μ₁ 0 = μ₀) (h₂ : μ₂ 0 = μ₀) (hFB₁ : IsFBSequence F H γ μ₁ ν₁)
    (hFB₂ : IsFBSequence F H γ μ₂ ν₂) :
    (∀ n : ℕ, μ₁ n = μ₂ n) ∧ (∀ n : ℕ, ν₁ (n + 1) = ν₂ (n + 1)) := by
  have hμ_eq : ∀ n : ℕ, μ₁ n = μ₂ n := by
    intro n
    induction n with
    | zero => exact h₁.trans h₂.symm
    | succ k ih =>
      have hν_eq : ν₁ (k + 1) = ν₂ (k + 1) := by rw [hFB₁.nu_succ k, hFB₂.nu_succ k, ih]
      have hν_reg : IsRegularWasserstein (ν₁ (k + 1)) :=
        isRegularWasserstein_nu_succ_of_isFBSequence hA1 hB1 hγ hγL (h₁.symm ▸ hμ₀) hFB₁ k
      exact subsingleton_jko_of_isGenGeodesicallyConvex hγ hB1.isProper
        hB3.isGenGeodesicallyConvex hν_reg (hFB₁.mu_succ k) (hν_eq ▸ hFB₂.mu_succ k)
  exact ⟨hμ_eq, fun n ↦ by rw [hFB₁.nu_succ n, hFB₂.nu_succ n, hμ_eq n]⟩

/-- **Existence and uniqueness of the Forward-Backward Euler iterate sequence**: under
`AssumptionA1 L F` and `AssumptionB1`–`AssumptionB3` on `H`, there exists `γ₁ > 0` such that for
every step size `γ ∈ (0, γ₁)`, `γ * L < 1` holds and every regular initial distribution
`μ₀ ∈ P₂ʳ(ℝᵈ)` admits a unique iterate sequence `μ : ℕ → P₂(ℝᵈ)` with `μ 0 = μ₀` generated by the
Forward-Backward Euler scheme. -/
theorem existsUnique_isFBSequence_of_assumptionB2 {d : ℕ} {L : ℝ} {F : E[d] → ℝ}
    {H : P2[d] → EReal} (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H)
    (hB2 : AssumptionB2 H) (hB3 : AssumptionB3 H) :
    ∃ γ₁ > 0, ∀ γ ∈ Ioo 0 γ₁, γ * L < 1 ∧
      ∀ μ₀ : P2[d], IsRegularWasserstein μ₀ →
        ∃! μ : ℕ → P2[d], μ 0 = μ₀ ∧ ∃ ν : ℕ → P2[d], IsFBSequence F H γ μ ν := by
  obtain ⟨γ₀, hγ₀, hex⟩ := hB2.exists_isFBSequence F
  by_cases hL : 0 < L
  · refine ⟨min γ₀ (1 / L), lt_min hγ₀ (one_div_pos.2 hL), fun γ hγ ↦ ?_⟩
    have hγ₀' : γ ∈ Ioo 0 γ₀ := ⟨hγ.1, hγ.2.trans_le (min_le_left _ _)⟩
    have hγL : γ * L < 1 :=
      (gamma_lt_one_div_iff_mul_lt_one hL).1 (hγ.2.trans_le (min_le_right _ _))
    refine ⟨hγL, fun μ₀ hμ₀ ↦ ?_⟩
    obtain ⟨μ, ν, hμ0, hFB⟩ := hex γ hγ₀' μ₀
    refine ⟨μ, ⟨hμ0, ν, hFB⟩, ?_⟩
    rintro μ' ⟨hμ'0, ν', hFB'⟩
    exact funext (unique_isFBSequence hA1 hB1 hB3 hγ.1 hγL hμ₀ hμ'0 hμ0 hFB' hFB).1
  · have hL0 : L = 0 := le_antisymm (not_lt.1 hL) hA1.nonneg
    refine ⟨γ₀, hγ₀, fun γ hγ ↦ ?_⟩
    have hγL : γ * L < 1 := by rw [hL0, mul_zero]; exact zero_lt_one
    refine ⟨hγL, fun μ₀ hμ₀ ↦ ?_⟩
    obtain ⟨μ, ν, hμ0, hFB⟩ := hex γ hγ μ₀
    refine ⟨μ, ⟨hμ0, ν, hFB⟩, ?_⟩
    rintro μ' ⟨hμ'0, ν', hFB'⟩
    exact funext (unique_isFBSequence hA1 hB1 hB3 hγ.1 hγL hμ₀ hμ'0 hμ0 hFB' hFB).1

/-! ### Subgradient inequality for generalized geodesically convex functionals -/

/-- **Subgradient inequality along generalized geodesics**: under `AssumptionB1 H` and
`AssumptionB3 H`, if `ν ∈ P₂ʳ(ℝᵈ)`, `μ, π ∈ P₂(ℝᵈ)`, and `ξ ∈ strongSubdiff H μ`, then
`⟨ξ ∘ T_ν^μ, T_ν^π - T_ν^μ⟩_ν ≤ H(π) - H(μ)`. -/
theorem lem_general_geo_cvx {d : ℕ} {H : P2[d] → EReal} {ν μ π : P2[d]} {ξ : E[d] → E[d]}
    (hB1 : AssumptionB1 H) (hB3 : AssumptionB3 H) (hν : IsRegularWasserstein ν)
    (hξ : ξ ∈ strongSubdiff H μ) :
    ((l2Inner ν (ξ ∘ otMap ν μ) (fun x ↦ otMap ν π x - otMap ν μ x) : ℝ) : EReal) ≤
      H π - H μ := by
  have hμ_bot : H μ ≠ ⊥ := ne_bot_of_mem_strongSubdiff hξ
  have hμ_top : H μ ≠ ⊤ := ne_top_of_mem_strongSubdiff hξ
  have hξ_Lp : MemLp ξ 2 meas[d, μ] := memLp_of_mem_strongSubdiff hξ
  have hμ : IsRegularWasserstein μ := hB1.isRegularWasserstein_of_ne_top hμ_top
  have hμ_coe : H μ = ((H μ).toReal : EReal) := (EReal.coe_toReal hμ_top hμ_bot).symm
  by_cases hπ_top : H π = ⊤
  · rw [hπ_top, hμ_coe, EReal.top_sub_coe]
    exact le_top
  have hπ_coe : H π = ((H π).toReal : EReal) := (EReal.coe_toReal hπ_top (hB1.ne_bot π)).symm
  rw [hπ_coe, hμ_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  set I : ℝ := l2Inner ν (ξ ∘ otMap ν μ) (fun x ↦ otMap ν π x - otMap ν μ x)
  set φ : E[d] → E[d] := fun y ↦ otMap ν π (otMap μ ν y) - y
  have hφ_comp : MemLp (otMap ν π ∘ otMap μ ν) 2 meas[d, μ] :=
    (memLp_comp_iff_of_map_eq (measurable_otMap μ ν).aemeasurable (map_otMap hμ ν).symm
      (measurable_otMap ν π).aestronglyMeasurable).2 (memLp_otMap hν π)
  have hφ : MemLp φ 2 meas[d, μ] := hφ_comp.sub (memLp_id_wasserstein μ)
  have hcomp_id : (otMap μ ν ∘ otMap ν μ) =ᵐ[meas[d, ν]] id :=
    (otMap_comp_otMap_ae_eq_id hν hμ).1
  have hφ_ae : (φ ∘ otMap ν μ) =ᵐ[meas[d, ν]] fun x ↦ otMap ν π x - otMap ν μ x :=
    hcomp_id.mono fun x hx ↦ by
      have hx' : otMap μ ν (otMap ν μ x) = x := hx
      simp only [φ, Function.comp_apply, hx']
  have hinner : l2Inner μ ξ φ = I := by
    rw [← l2Inner_comp_eq_of_map_eq (measurable_otMap ν μ).aemeasurable (map_otMap hν μ).symm
      hξ_Lp.aestronglyMeasurable hφ.aestronglyMeasurable]
    exact l2Inner_congr_ae .rfl hφ_ae
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨r, hr, hev⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_le_of_mem_strongSubdiff hξ hφ hδ)
  set ε : ℝ := min (r / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hr) (by norm_num)
  have hε_lt_r : dist ε 0 < r := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hε_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hε_Icc : ε ∈ Icc (0 : ℝ) 1 := ⟨hε_pos.le, (min_le_right _ _).trans (by norm_num)⟩
  have hpush_eq :
      pushforwardL2 μ (fun y ↦ y + ε • φ y)
        ((memLp_id_wasserstein μ).add (hφ.const_smul ε)) =
      pushforwardL2 ν (fun x ↦ otMap ν μ x + ε • (otMap ν π x - otMap ν μ x))
        ((memLp_otMap hν μ).add
          (((memLp_otMap hν π).sub (memLp_otMap hν μ)).const_smul ε)) := by
    apply wassersteinSpace_ext
    have hmeas_pert : Measurable fun y : E[d] ↦ y + ε • φ y :=
      measurable_id.add
        ((((measurable_otMap ν π).comp (measurable_otMap μ ν)).sub measurable_id).const_smul ε)
    rw [coe_pushforwardL2, coe_pushforwardL2, ← map_otMap hν μ,
      Measure.map_map hmeas_pert (measurable_otMap ν μ)]
    refine Measure.map_congr (hcomp_id.mono fun x hx ↦ ?_)
    have hx' : otMap μ ν (otMap ν μ x) = x := hx
    simp only [φ, Function.comp_apply, hx']
  have hlo := hev hε_lt_r
  have hhi := hB3.isGenGeodesicallyConvex.apply_le_add_smul_sub μ π hν hε_Icc
  rw [hpush_eq] at hlo
  have hcomb := hlo.trans hhi
  rw [hμ_coe, hπ_coe, hinner, abs_of_pos hε_pos, ← EReal.coe_add, ← EReal.coe_mul,
    ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcomb
  have hmul : ε * I ≤ ε * ((H π).toReal - (H μ).toReal + δ) := by linarith
  exact le_of_mul_le_mul_left hmul hε_pos

/-! ### Forward-backward transport maps and composite objective descent -/

/-- Backward-step optimal transport map `Y_{n+1} = T_{ν_{n+1}}^{μ_{n+1}}` along a Forward-Backward
Euler sequence. -/
def fbMapY {d : ℕ} (ν μ : ℕ → P2[d]) (n : ℕ) : E[d] → E[d] :=
  otMap (ν (n + 1)) (μ (n + 1))

/-- Defining formula for `fbMapY`. -/
theorem fbMapY_def {d : ℕ} (ν μ : ℕ → P2[d]) (n : ℕ) :
    fbMapY ν μ n = otMap (ν (n + 1)) (μ (n + 1)) := by rfl

/-- Pointwise evaluation formula for `fbMapY`. -/
@[simp, grind =]
theorem fbMapY_apply {d : ℕ} (ν μ : ℕ → P2[d]) (n : ℕ) (y : E[d]) :
    fbMapY ν μ n y = otMap (ν (n + 1)) (μ (n + 1)) y := by rfl

/-- Borel measurability of `fbMapY ν μ n`. -/
theorem measurable_fbMapY {d : ℕ} (ν μ : ℕ → P2[d]) (n : ℕ) : Measurable (fbMapY ν μ n) := by
  rw [fbMapY_def]
  exact measurable_otMap _ _

/-- Composed forward-backward transport map `X_{n+1} = Y_{n+1} ∘ (I - γ ∇ F)` pushing `μ n` forward
to `μ (n + 1)`. -/
def fbMapX {d : ℕ} (F : E[d] → ℝ) (γ : ℝ) (ν μ : ℕ → P2[d]) (n : ℕ) : E[d] → E[d] :=
  fbMapY ν μ n ∘ forwardMap F γ

/-- Defining composition formula for `fbMapX`. -/
theorem fbMapX_def {d : ℕ} (F : E[d] → ℝ) (γ : ℝ) (ν μ : ℕ → P2[d]) (n : ℕ) :
    fbMapX F γ ν μ n = fbMapY ν μ n ∘ forwardMap F γ := by rfl

/-- Pointwise evaluation formula for `fbMapX`. -/
@[simp, grind =]
theorem fbMapX_apply {d : ℕ} (F : E[d] → ℝ) (γ : ℝ) (ν μ : ℕ → P2[d]) (n : ℕ) (x : E[d]) :
    fbMapX F γ ν μ n x = fbMapY ν μ n (forwardMap F γ x) := by rfl

/-- Borel measurability of `fbMapX F γ ν μ n` under `AssumptionA1 L F`. -/
theorem measurable_fbMapX {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (hA1 : AssumptionA1 L F)
    (γ : ℝ) (ν μ : ℕ → P2[d]) (n : ℕ) : Measurable (fbMapX F γ ν μ n) := by
  rw [fbMapX_def]
  exact (measurable_fbMapY ν μ n).comp (hA1.measurable_forwardMap γ)

/-- Square-integrability `fbMapY ν μ n ∈ L²(ν (n + 1))` along a regular Forward-Backward Euler
sequence. -/
theorem memLp_fbMapY {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) (hγ : 0 < γ)
    (hγL : γ * L < 1) (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν) (n : ℕ) :
    MemLp (fbMapY ν μ n) 2 meas[d, ν (n + 1)] := by
  rw [fbMapY_def]
  exact memLp_otMap (isRegularWasserstein_nu_succ_of_isFBSequence hA1 hB1 hγ hγL hμ₀ hFB n)
    (μ (n + 1))

/-- Square-integrability `fbMapX F γ ν μ n ∈ L²(μ n)` along a regular Forward-Backward Euler
sequence. -/
theorem memLp_fbMapX {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) (hγ : 0 < γ)
    (hγL : γ * L < 1) (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν) (n : ℕ) :
    MemLp (fbMapX F γ ν μ n) 2 meas[d, μ n] := by
  have hmap : meas[d, ν (n + 1)] = meas[d, μ n].map (forwardMap F γ) := by
    rw [hFB.nu_succ n, hA1.coe_forwardStep γ (μ n)]
  rw [fbMapX_def]
  exact (memLp_comp_iff_of_map_eq (hA1.measurable_forwardMap γ).aemeasurable hmap
    (measurable_fbMapY ν μ n).aestronglyMeasurable).2
    (memLp_fbMapY hA1 hB1 hγ hγL hμ₀ hFB n)

/-- Backward transport identity `Y_{n+1} =ᵐ[ν_{n+1}] I - γ • (jkoSubgrad ∘ Y_{n+1})` along a
Forward-Backward Euler sequence. -/
theorem fbMapY_ae_eq {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) (hγ : 0 < γ)
    (hγL : γ * L < 1) (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν) (n : ℕ) :
    fbMapY ν μ n =ᵐ[meas[d, ν (n + 1)]]
      fun y ↦ y - γ • jkoSubgrad γ (μ (n + 1)) (ν (n + 1)) (fbMapY ν μ n y) := by
  rw [fbMapY_def]
  exact otMap_ae_eq_id_sub_smul_jkoSubgrad_comp hB1 hγ
    (isRegularWasserstein_nu_succ_of_isFBSequence hA1 hB1 hγ hγL hμ₀ hFB n) (hFB.mu_succ n)

/-- Explicit-implicit Euler transport identity
`X_{n+1} =ᵐ[μ_n] I - γ • ∇ F - γ • (jkoSubgrad ∘ X_{n+1})` along a Forward-Backward Euler
sequence. -/
theorem fbMapX_ae_eq {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) (hγ : 0 < γ)
    (hγL : γ * L < 1) (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν) (n : ℕ) :
    fbMapX F γ ν μ n =ᵐ[meas[d, μ n]] fun x ↦
      x - γ • ∇ F x - γ • jkoSubgrad γ (μ (n + 1)) (ν (n + 1)) (fbMapX F γ ν μ n x) := by
  have hmap : meas[d, ν (n + 1)] = meas[d, μ n].map (forwardMap F γ) := by
    rw [hFB.nu_succ n, hA1.coe_forwardStep γ (μ n)]
  have hY : ∀ᵐ y ∂(meas[d, μ n].map (forwardMap F γ)),
      fbMapY ν μ n y =
        y - γ • jkoSubgrad γ (μ (n + 1)) (ν (n + 1)) (fbMapY ν μ n y) :=
    hmap ▸ fbMapY_ae_eq hA1 hB1 hγ hγL hμ₀ hFB n
  filter_upwards [ae_of_ae_map (hA1.measurable_forwardMap γ).aemeasurable hY] with x hx
  simpa only [fbMapX_apply, forwardMap_apply] using hx

/-- Pushing `μ n` forward in `P₂(ℝᵈ)` by `fbMapX F γ ν μ n` yields `μ (n + 1)`. -/
theorem pushforwardL2_fbMapX {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) (hγ : 0 < γ)
    (hγL : γ * L < 1) (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν) (n : ℕ)
    (hX : MemLp (fbMapX F γ ν μ n) 2 meas[d, μ n] :=
      memLp_fbMapX hA1 hB1 hγ hγL hμ₀ hFB n) :
    pushforwardL2 (μ n) (fbMapX F γ ν μ n) hX = μ (n + 1) := by
  apply wassersteinSpace_ext
  have hν_reg := isRegularWasserstein_nu_succ_of_isFBSequence hA1 hB1 hγ hγL hμ₀ hFB n
  rw [coe_pushforwardL2, fbMapX_def,
    ← Measure.map_map (measurable_fbMapY ν μ n) (hA1.measurable_forwardMap γ),
    ← hA1.coe_forwardStep γ (μ n), ← hFB.nu_succ n, fbMapY_def, map_otMap hν_reg (μ (n + 1))]

/-- Square-integrability of the pulled-back canonical JKO subgradient
`jkoSubgrad γ (μ (n + 1)) (ν (n + 1)) ∘ fbMapX F γ ν μ n` in `L²(μ n)`. -/
private theorem memLp_jkoSubgrad_comp_fbMapX {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal}
    {γ : ℝ} {μ ν : ℕ → P2[d]} (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) (hγ : 0 < γ)
    (hγL : γ * L < 1) (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν) (n : ℕ) :
    MemLp (jkoSubgrad γ (μ (n + 1)) (ν (n + 1)) ∘ fbMapX F γ ν μ n) 2 meas[d, μ n] := by
  have hX := memLp_fbMapX hA1 hB1 hγ hγL hμ₀ hFB n
  have hpush := pushforwardL2_fbMapX hA1 hB1 hγ hγL hμ₀ hFB n hX
  have hmap : meas[d, μ (n + 1)] = meas[d, μ n].map (fbMapX F γ ν μ n) := by
    rw [← hpush, coe_pushforwardL2]
  exact (memLp_comp_iff_of_map_eq (measurable_fbMapX hA1 γ ν μ n).aemeasurable hmap
    (measurable_jkoSubgrad γ (μ (n + 1)) (ν (n + 1))).aestronglyMeasurable).2
    (memLp_of_mem_strongSubdiff (jkoSubgrad_mem_strongSubdiff hB1 hγ (hFB.mu_succ n)))

/-- **Smoothness descent bound on the potential energy `ℰ_F`**: along a Forward-Backward Euler
trajectory with `0 < γ` and `γ * L < 1`,
`ℰ_F(μ_{n+1}) ≤ ℰ_F(μ_n) - γ ⟨∇ F, ∇ F + ξ ∘ X_{n+1}⟩_{μ_n} + (L γ² / 2) ‖∇ F + ξ ∘ X_{n+1}‖_{μ_n}²`
for `ξ = jkoSubgrad γ (μ (n + 1)) (ν (n + 1))`. -/
theorem potentialObj_mu_succ_toReal_le {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal}
    {γ : ℝ} {μ ν : ℕ → P2[d]} (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) (hγ : 0 < γ)
    (hγL : γ * L < 1) (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν) (n : ℕ) :
    (potentialObj F (μ (n + 1))).toReal ≤
      (potentialObj F (μ n)).toReal -
        γ * l2Inner (μ n) (∇ F)
          (fun x ↦ ∇ F x + jkoSubgrad γ (μ (n + 1)) (ν (n + 1)) (fbMapX F γ ν μ n x)) +
        L * γ ^ 2 / 2 * l2Norm (μ n)
          (fun x ↦ ∇ F x + jkoSubgrad γ (μ (n + 1)) (ν (n + 1)) (fbMapX F γ ν μ n x)) ^ 2 := by
  set ξ : E[d] → E[d] := jkoSubgrad γ (μ (n + 1)) (ν (n + 1))
  set X : E[d] → E[d] := fbMapX F γ ν μ n
  have hX_Lp : MemLp X 2 meas[d, μ n] := memLp_fbMapX hA1 hB1 hγ hγL hμ₀ hFB n
  have hξX_Lp : MemLp (fun x ↦ ξ (X x)) 2 meas[d, μ n] :=
    memLp_jkoSubgrad_comp_fbMapX hA1 hB1 hγ hγL hμ₀ hFB n
  set g : E[d] → E[d] := fun x ↦ ∇ F x + ξ (X x)
  have hg_Lp : MemLp g 2 meas[d, μ n] := (hA1.memLp_gradient (μ n)).add hξX_Lp
  have hpush : pushforwardL2 (μ n) X hX_Lp = μ (n + 1) :=
    pushforwardL2_fbMapX hA1 hB1 hγ hγL hμ₀ hFB n hX_Lp
  have hpot_succ : (potentialObj F (μ (n + 1))).toReal = ∫ x, F (X x) ∂meas[d, μ n] := by
    rw [← hpush, hA1.toReal_potentialObj_pushforwardL2 (μ n) hX_Lp]
  have hae_bound : ∀ᵐ x ∂meas[d, μ n],
      F (X x) ≤ F x - γ * ⟪∇ F x, g x⟫ + L * γ ^ 2 / 2 * ‖g x‖ ^ 2 := by
    filter_upwards [fbMapX_ae_eq hA1 hB1 hγ hγL hμ₀ hFB n] with x hx
    have hx' : X x = x - γ • ∇ F x - γ • ξ (X x) := hx
    have hdiff_x : X x - x = -(γ • g x) := by
      calc X x - x
          = (x - γ • ∇ F x - γ • ξ (X x)) - x := congrArg (· - x) hx'
        _ = -(γ • g x) := by simp only [g]; module
    have hnorm_x : ‖x - X x‖ ^ 2 = γ ^ 2 * ‖g x‖ ^ 2 := by
      rw [norm_sub_rev, hdiff_x, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsm := hA1.apply_le_add_inner_add x (X x)
    rw [hdiff_x, inner_neg_right, real_inner_smul_right, hnorm_x] at hsm
    linarith
  have hint_lhs : Integrable (fun x ↦ F (X x)) meas[d, μ n] :=
    hA1.integrable_comp_of_memLp hX_Lp
  have hint_inn : Integrable (fun x ↦ γ * ⟪∇ F x, g x⟫) meas[d, μ n] :=
    (integrable_inner_of_memLp (hA1.memLp_gradient (μ n)) hg_Lp).const_mul γ
  have hint1 : Integrable (fun x ↦ F x - γ * ⟪∇ F x, g x⟫) meas[d, μ n] :=
    (hA1.integrable (μ n)).sub hint_inn
  have hint2 : Integrable (fun x ↦ L * γ ^ 2 / 2 * ‖g x‖ ^ 2) meas[d, μ n] :=
    (integrable_norm_sq_of_memLp hg_Lp).const_mul (L * γ ^ 2 / 2)
  have hint_rhs :
      Integrable (fun x ↦ F x - γ * ⟪∇ F x, g x⟫ + L * γ ^ 2 / 2 * ‖g x‖ ^ 2) meas[d, μ n] :=
    hint1.add hint2
  have hint_le := integral_mono_ae hint_lhs hint_rhs hae_bound
  rw [integral_add hint1 hint2, integral_sub (hA1.integrable (μ n)) hint_inn,
    integral_const_mul, integral_const_mul, ← hA1.toReal_potentialObj (μ n), ← l2Inner_def,
    ← l2NormSq_def, ← l2Norm_sq] at hint_le
  rwa [hpot_succ]

/-- Subtracting a nonnegative coerced real in `EReal` does not increase any extended real value. -/
private theorem ereal_sub_coe_le_self (a : EReal) {c : ℝ} (hc : 0 ≤ c) :
    a - (c : EReal) ≤ a := by
  cases a with
  | bot => simp
  | coe r =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  | top => simp

/-- **Composite objective descent theorem**: without any convexity assumption on `F`, under
`AssumptionA1 L F`, `AssumptionB1 H`, `AssumptionB3 H`, `0 < γ`, `γ * L < 1`, and
`μ 0 ∈ P₂ʳ(ℝᵈ)`, every step of a Forward-Backward Euler sequence admits a strong Fréchet
subgradient `ξ ∈ strongSubdiff H (μ (n + 1))` such that
`𝒢(μ_{n+1}) ≤ 𝒢(μ_n) - γ (1 - L γ / 2) ‖∇ F + ξ ∘ X_{n+1}‖_{μ_n}²`. -/
theorem thm_descent {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) (hB3 : AssumptionB3 H)
    (hγ : 0 < γ) (hγL : γ * L < 1) (hμ₀ : IsRegularWasserstein (μ 0))
    (hFB : IsFBSequence F H γ μ ν) (n : ℕ) :
    ∃ ξ ∈ strongSubdiff H (μ (n + 1)),
      compositeObj F H (μ (n + 1)) ≤
        compositeObj F H (μ n) -
          ((γ * (1 - L * γ / 2) *
            l2Norm (μ n) (fun x ↦ ∇ F x + ξ (fbMapX F γ ν μ n x)) ^ 2 : ℝ) : EReal) := by
  set ξ : E[d] → E[d] := jkoSubgrad γ (μ (n + 1)) (ν (n + 1))
  have hξ : ξ ∈ strongSubdiff H (μ (n + 1)) := jkoSubgrad_mem_strongSubdiff hB1 hγ (hFB.mu_succ n)
  refine ⟨ξ, hξ, ?_⟩
  by_cases hμn_top : H (μ n) = ⊤
  · rw [(compositeObj_eq_top_iff hA1 (μ n)).2 hμn_top, EReal.top_sub_coe]
    exact le_top
  have hμsucc_top : H (μ (n + 1)) ≠ ⊤ := apply_ne_top_mu_succ_of_isFBSequence hB1 hγ hFB n
  have hν_reg : IsRegularWasserstein (ν (n + 1)) :=
    isRegularWasserstein_nu_succ_of_isFBSequence hA1 hB1 hγ hγL hμ₀ hFB n
  have hμn_reg : IsRegularWasserstein (μ n) :=
    isRegularWasserstein_mu_of_isFBSequence hB1 hγ hμ₀ hFB n
  have hgeo := lem_general_geo_cvx hB1 hB3 hν_reg (π := μ n) hξ
  rw [← EReal.coe_toReal hμn_top (hB1.ne_bot (μ n)),
    ← EReal.coe_toReal hμsucc_top (hB1.ne_bot (μ (n + 1))), ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hgeo
  set X : E[d] → E[d] := fbMapX F γ ν μ n
  set g : E[d] → E[d] := fun x ↦ ∇ F x + ξ (X x)
  have hξX_Lp : MemLp (fun x ↦ ξ (X x)) 2 meas[d, μ n] :=
    memLp_jkoSubgrad_comp_fbMapX hA1 hB1 hγ hγL hμ₀ hFB n
  have hg_Lp : MemLp g 2 meas[d, μ n] := (hA1.memLp_gradient (μ n)).add hξX_Lp
  have hmap_nu : meas[d, ν (n + 1)] = meas[d, μ n].map (forwardMap F γ) := by
    rw [hFB.nu_succ n, hA1.coe_forwardStep γ (μ n)]
  have hpull : l2Inner (ν (n + 1)) (ξ ∘ otMap (ν (n + 1)) (μ (n + 1)))
      (fun y ↦ otMap (ν (n + 1)) (μ n) y - otMap (ν (n + 1)) (μ (n + 1)) y) =
      γ * l2Inner (μ n) (fun x ↦ ξ (X x)) g := by
    have htr := l2Inner_comp_eq_of_map_eq (f := ξ ∘ otMap (ν (n + 1)) (μ (n + 1)))
      (g := fun y ↦ otMap (ν (n + 1)) (μ n) y - otMap (ν (n + 1)) (μ (n + 1)) y)
      (hA1.measurable_forwardMap γ).aemeasurable hmap_nu
      ((measurable_jkoSubgrad γ (μ (n + 1)) (ν (n + 1))).comp
        (measurable_otMap _ _)).aestronglyMeasurable
      ((measurable_otMap _ _).sub (measurable_otMap _ _)).aestronglyMeasurable
    rw [← htr]
    have hcomp_inv : (otMap (ν (n + 1)) (μ n) ∘ forwardMap F γ) =ᵐ[meas[d, μ n]] id := by
      rw [hFB.nu_succ n]
      exact otMap_forwardStep_comp_forwardMap_ae_eq_id hA1 hγ.le hγL hμn_reg
    have hrhs_ae :
        ((fun y ↦ otMap (ν (n + 1)) (μ n) y - otMap (ν (n + 1)) (μ (n + 1)) y) ∘ forwardMap F γ) =ᵐ[
          meas[d, μ n]] fun x ↦ γ • g x := by
      filter_upwards [hcomp_inv, fbMapX_ae_eq hA1 hB1 hγ hγL hμ₀ hFB n] with x hinv hx
      have hinv' : otMap (ν (n + 1)) (μ n) (forwardMap F γ x) = x := hinv
      have hx' : X x = x - γ • ∇ F x - γ • ξ (X x) := hx
      change otMap (ν (n + 1)) (μ n) (forwardMap F γ x) - X x = γ • g x
      rw [hinv']
      calc x - X x
          = x - (x - γ • ∇ F x - γ • ξ (X x)) := congrArg (x - ·) hx'
        _ = γ • g x := by simp only [g]; module
    have hlhs_eq : (ξ ∘ otMap (ν (n + 1)) (μ (n + 1))) ∘ forwardMap F γ = fun x ↦ ξ (X x) := rfl
    rw [hlhs_eq, l2Inner_congr_ae .rfl hrhs_ae, l2Inner_fun_smul_right]
  rw [hpull] at hgeo
  have hF_desc := potentialObj_mu_succ_toReal_le hA1 hB1 hγ hγL hμ₀ hFB n
  change (potentialObj F (μ (n + 1))).toReal ≤
    (potentialObj F (μ n)).toReal - γ * l2Inner (μ n) (∇ F) g +
      L * γ ^ 2 / 2 * l2Norm (μ n) g ^ 2 at hF_desc
  have hsum_inner :
      l2Inner (μ n) (∇ F) g + l2Inner (μ n) (fun x ↦ ξ (X x)) g = l2Norm (μ n) g ^ 2 := by
    rw [← l2Inner_fun_add_left (hA1.memLp_gradient (μ n)) hξX_Lp hg_Lp,
      l2Inner_self_eq_l2NormSq, l2Norm_sq]
  rw [compositeObj_eq_coe_add_of_ne_top hA1 hB1 hμsucc_top,
    compositeObj_eq_coe_add_of_ne_top hA1 hB1 hμn_top, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  nlinarith

/-- Monotonicity `𝒢(μ_{n+1}) ≤ 𝒢(μ_n)` of the composite objective along a Forward-Backward Euler
trajectory for `0 < γ` and `γ * L < 1`. -/
theorem compositeObj_mu_succ_le {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) (hB3 : AssumptionB3 H)
    (hγ : 0 < γ) (hγL : γ * L < 1) (hμ₀ : IsRegularWasserstein (μ 0))
    (hFB : IsFBSequence F H γ μ ν) (n : ℕ) :
    compositeObj F H (μ (n + 1)) ≤ compositeObj F H (μ n) := by
  obtain ⟨ξ, -, hdesc⟩ := thm_descent hA1 hB1 hB3 hγ hγL hμ₀ hFB n
  have hcoeff : 0 ≤ γ * (1 - L * γ / 2) *
      l2Norm (μ n) (fun x ↦ ∇ F x + ξ (fbMapX F γ ν μ n x)) ^ 2 := by
    have h1 : 0 ≤ 1 - L * γ / 2 := by linarith
    exact mul_nonneg (mul_nonneg hγ.le h1) (sq_nonneg _)
  exact hdesc.trans (ereal_sub_coe_le_self _ hcoeff)

/-! ### Discrete Evolution Variational Inequality (EVI) -/

/-- `EReal` simplification `(a : EReal) - (c : EReal) * ((r : EReal) - ⊤) - (b : EReal) = ⊤` for
`0 < c` (when the comparison measure lies outside the effective domain). -/
private theorem ereal_sub_mul_sub_top_sub_eq_top {a b c r : ℝ} (hc : 0 < c) :
    (a : EReal) - (c : EReal) * ((r : EReal) - ⊤) - (b : EReal) = ⊤ := by
  have h1 : (r : EReal) - ⊤ = ⊥ := by
    change (r : EReal) + -⊤ = ⊥
    simp
  have h2 : (c : EReal) * ⊥ = ⊥ := EReal.coe_mul_bot_of_pos hc
  rw [h1, h2]
  change (a : EReal) + -⊥ - (b : EReal) = ⊤
  simp

/-- Single-step proximal Evolution Variational Inequality for `ν ∈ P₂ʳ(ℝᵈ)` and `μ ∈ jko γ H ν`
with the canonical subgradient witness `jkoSubgrad γ μ ν`. -/
theorem lem_evi_prox_step {d : ℕ} {H : P2[d] → EReal} {γ : ℝ} {μ ν : P2[d]}
    (hB1 : AssumptionB1 H) (hB3 : AssumptionB3 H) (hγ : 0 < γ) (hν : IsRegularWasserstein ν)
    (hμ : μ ∈ jko γ H ν) (π : P2[d]) :
    ((dist μ π ^ 2 : ℝ) : EReal) ≤
      ((dist ν π ^ 2 : ℝ) : EReal) - ((2 * γ : ℝ) : EReal) * (H μ - H π) -
        ((γ ^ 2 * l2Norm μ (jkoSubgrad γ μ ν) ^ 2 : ℝ) : EReal) := by
  set ξ : E[d] → E[d] := jkoSubgrad γ μ ν
  have hξ : ξ ∈ strongSubdiff H μ := jkoSubgrad_mem_strongSubdiff hB1 hγ hμ
  have hμ_top : H μ ≠ ⊤ := ne_top_of_mem_strongSubdiff hξ
  have hμ_coe : H μ = ((H μ).toReal : EReal) := (EReal.coe_toReal hμ_top (hB1.ne_bot μ)).symm
  by_cases hπ_top : H π = ⊤
  · rw [hμ_coe, hπ_top, ereal_sub_mul_sub_top_sub_eq_top (by positivity : 0 < 2 * γ)]
    exact le_top
  have hπ_coe : H π = ((H π).toReal : EReal) := (EReal.coe_toReal hπ_top (hB1.ne_bot π)).symm
  rw [hμ_coe, hπ_coe, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub,
    EReal.coe_le_coe_iff]
  set Y : E[d] → E[d] := otMap ν μ
  have hcoupl : dist μ π ^ 2 ≤ l2NormSq ν (fun y ↦ Y y - otMap ν π y) :=
    dist_sq_le_l2NormSq_of_map_eq (memLp_otMap hν μ) (memLp_otMap hν π)
      (map_otMap hν μ).symm (map_otMap hν π).symm
  have hξY_Lp : MemLp (fun y ↦ ξ (Y y)) 2 meas[d, ν] :=
    (memLp_comp_iff_of_map_eq (measurable_otMap ν μ).aemeasurable (map_otMap hν μ).symm
      (measurable_jkoSubgrad γ μ ν).aestronglyMeasurable).2 (memLp_of_mem_strongSubdiff hξ)
  have hv_Lp : MemLp (fun y ↦ Y y - otMap ν π y) 2 meas[d, ν] :=
    (memLp_otMap hν μ).sub (memLp_otMap hν π)
  have hu_ae : (fun y ↦ y - otMap ν π y) =ᵐ[meas[d, ν]]
      fun y ↦ (Y y - otMap ν π y) + γ • ξ (Y y) := by
    filter_upwards [otMap_ae_eq_id_sub_smul_jkoSubgrad_comp hB1 hγ hν hμ] with y hy
    have hy' : Y y = y - γ • ξ (Y y) := hy
    calc y - otMap ν π y
        = (Y y + γ • ξ (Y y)) - otMap ν π y := by rw [eq_sub_iff_add_eq.1 hy']
      _ = (Y y - otMap ν π y) + γ • ξ (Y y) := by module
  have hexp : l2NormSq ν (fun y ↦ y - otMap ν π y) =
      l2NormSq ν (fun y ↦ Y y - otMap ν π y) +
        2 * γ * l2Inner ν (fun y ↦ ξ (Y y)) (fun y ↦ Y y - otMap ν π y) +
        γ ^ 2 * l2NormSq ν (fun y ↦ ξ (Y y)) := by
    have hsmul_Lp : MemLp (fun y ↦ γ • ξ (Y y)) 2 meas[d, ν] := hξY_Lp.const_smul γ
    rw [l2NormSq_congr_ae hu_ae, l2NormSq_fun_add hv_Lp hsmul_Lp,
      l2Inner_fun_smul_right, l2Inner_comm ν _ (fun y ↦ ξ (Y y)), l2NormSq_fun_smul]
    ring
  have hdist_nu : dist ν π ^ 2 = l2NormSq ν (fun y ↦ y - otMap ν π y) :=
    dist_sq_eq_l2NormSq_sub_otMap hν π
  have hnorm_xi : l2NormSq ν (fun y ↦ ξ (Y y)) = l2Norm μ ξ ^ 2 := by
    have htr := l2NormSq_comp_eq_of_map_eq (f := ξ) (measurable_otMap ν μ).aemeasurable
      (map_otMap hν μ).symm (measurable_jkoSubgrad γ μ ν).aestronglyMeasurable
    change l2NormSq ν (fun y ↦ ξ (Y y)) = l2NormSq μ ξ at htr
    rw [htr, l2Norm_sq]
  have hgeo := lem_general_geo_cvx hB1 hB3 hν (π := π) hξ
  rw [hπ_coe, hμ_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hgeo
  change l2Inner ν (fun y ↦ ξ (Y y)) (fun y ↦ otMap ν π y - Y y) ≤
    (H π).toReal - (H μ).toReal at hgeo
  have hneg_inner :
      l2Inner ν (fun y ↦ ξ (Y y)) (fun y ↦ Y y - otMap ν π y) =
        -l2Inner ν (fun y ↦ ξ (Y y)) (fun y ↦ otMap ν π y - Y y) := by
    have hfun : (fun y ↦ Y y - otMap ν π y) = fun y ↦ -(otMap ν π y - Y y) :=
      funext fun y ↦ (neg_sub (otMap ν π y) (Y y)).symm
    rw [hfun, l2Inner_fun_neg_right]
  have hgeo_mul :
      -2 * γ * l2Inner ν (fun y ↦ ξ (Y y)) (fun y ↦ Y y - otMap ν π y) ≤
        -2 * γ * ((H μ).toReal - (H π).toReal) := by
    rw [hneg_inner]
    nlinarith
  rw [hnorm_xi] at hexp
  linarith

/-- **Proximal step discrete EVI**: along a Forward-Backward Euler sequence under `AssumptionA1`,
`AssumptionB1`, `AssumptionB3`, `0 < γ`, `γ * L < 1`, and `μ 0 ∈ P₂ʳ(ℝᵈ)`, for every `n : ℕ` and
`π ∈ P₂(ℝᵈ)` there exists `ξ ∈ strongSubdiff H (μ (n + 1))` such that
`W₂²(μ_{n+1}, π) ≤ W₂²(ν_{n+1}, π) - 2γ (ℋ(μ_{n+1}) - ℋ(π)) - γ² ‖ξ‖_{μ_{n+1}}²`. -/
theorem lem_evi_prox {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) (hB3 : AssumptionB3 H)
    (hγ : 0 < γ) (hγL : γ * L < 1) (hμ₀ : IsRegularWasserstein (μ 0))
    (hFB : IsFBSequence F H γ μ ν) (n : ℕ) (π : P2[d]) :
    ∃ ξ ∈ strongSubdiff H (μ (n + 1)),
      ((dist (μ (n + 1)) π ^ 2 : ℝ) : EReal) ≤
        ((dist (ν (n + 1)) π ^ 2 : ℝ) : EReal) -
          ((2 * γ : ℝ) : EReal) * (H (μ (n + 1)) - H π) -
          ((γ ^ 2 * l2Norm (μ (n + 1)) ξ ^ 2 : ℝ) : EReal) :=
  ⟨jkoSubgrad γ (μ (n + 1)) (ν (n + 1)), jkoSubgrad_mem_strongSubdiff hB1 hγ (hFB.mu_succ n),
    lem_evi_prox_step hB1 hB3 hγ
      (isRegularWasserstein_nu_succ_of_isFBSequence hA1 hB1 hγ hγL hμ₀ hFB n) (hFB.mu_succ n) π⟩

/-- Single-step forward-Euler contraction and EVI bound for any `μ, π ∈ P₂(ℝᵈ)` under
`AssumptionA1 L F`, `AssumptionA2 lam F`, and `0 ≤ γ`. -/
theorem dist_sq_forwardStep_le {d : ℕ} {L lam : ℝ} {F : E[d] → ℝ}
    (hA1 : AssumptionA1 L F) (hA2 : AssumptionA2 lam F) {γ : ℝ} (hγ : 0 ≤ γ) (μ π : P2[d]) :
    dist (forwardStep F γ μ) π ^ 2 ≤
      (1 - γ * lam) * dist μ π ^ 2 -
        2 * γ * ((potentialObj F μ).toReal - (potentialObj F π).toReal) +
        γ ^ 2 * l2Norm μ (∇ F) ^ 2 := by
  obtain ⟨υ₀, hυ₀, hcost⟩ := (isLeast_coupling_cost μ π).1
  have : IsProbabilityMeasure υ₀ := hυ₀.isProbabilityMeasure
  set T : E[d] → E[d] := forwardMap F γ
  have hTm : Measurable T := hA1.measurable_forwardMap γ
  set Φ : E[d] × E[d] → E[d] × E[d] := fun z ↦ (T z.1, z.2)
  have hΦm : Measurable Φ := (hTm.comp measurable_fst).prodMk measurable_snd
  set υ₁ : Measure (E[d] × E[d]) := υ₀.map Φ
  have hυ₁ : TauCeti.IsCoupling υ₁ meas[d, forwardStep F γ μ] meas[d, π] := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hΦm, hA1.coe_forwardStep γ μ,
        ← hυ₀.fst_eq, Measure.fst, Measure.map_map hTm measurable_fst]
      rfl
    · rw [Measure.snd, Measure.map_map measurable_snd hΦm, ← hυ₀.snd_eq, Measure.snd]
      rfl
  have hW_le : dist (forwardStep F γ μ) π ^ 2 ≤ ∫ z, ‖T z.1 - z.2‖ ^ 2 ∂υ₀ := by
    have hmeas : AEStronglyMeasurable (fun w : E[d] × E[d] ↦ ‖w.1 - w.2‖ ^ 2) υ₁ := by fun_prop
    refine (TauCeti.WassersteinSpace.dist_sq_le_integral hυ₁).trans_eq ?_
    rw [integral_map hΦm.aemeasurable hmeas]
  have hint_lhs : Integrable (fun z : E[d] × E[d] ↦ ‖T z.1 - z.2‖ ^ 2) υ₀ := by
    have : IsProbabilityMeasure υ₁ := hυ₁.isProbabilityMeasure
    have hint₁ := TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
      (hυ₁.fst_eq ▸ (forwardStep F γ μ).hasFiniteMoment) (hυ₁.snd_eq ▸ π.hasFiniteMoment)
    exact (integrable_map_measure (by fun_prop) hΦm.aemeasurable).1 hint₁
  have hint_dist : Integrable (fun z : E[d] × E[d] ↦ ‖z.1 - z.2‖ ^ 2) υ₀ :=
    TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
      (hυ₀.fst_eq ▸ μ.hasFiniteMoment) (hυ₀.snd_eq ▸ π.hasFiniteMoment)
  have hint_F1 : Integrable (fun z : E[d] × E[d] ↦ F z.1) υ₀ := by
    have hf := hA1.integrable μ
    rw [← hυ₀.fst_eq, Measure.fst] at hf
    exact (integrable_map_measure hA1.continuous.aestronglyMeasurable
      measurable_fst.aemeasurable).1 hf
  have hint_F2 : Integrable (fun z : E[d] × E[d] ↦ F z.2) υ₀ := by
    have hf := hA1.integrable π
    rw [← hυ₀.snd_eq, Measure.snd] at hf
    exact (integrable_map_measure hA1.continuous.aestronglyMeasurable
      measurable_snd.aemeasurable).1 hf
  have hint_grad : Integrable (fun z : E[d] × E[d] ↦ ‖∇ F z.1‖ ^ 2) υ₀ := by
    have hg := integrable_norm_sq_of_memLp (hA1.memLp_gradient μ)
    rw [← hυ₀.fst_eq, Measure.fst] at hg
    exact (integrable_map_measure (hA1.measurable_gradient.norm.pow_const 2).aestronglyMeasurable
      measurable_fst.aemeasurable).1 hg
  have hpt : ∀ z : E[d] × E[d],
      ‖T z.1 - z.2‖ ^ 2 ≤
        (1 - γ * lam) * ‖z.1 - z.2‖ ^ 2 - 2 * γ * (F z.1 - F z.2) + γ ^ 2 * ‖∇ F z.1‖ ^ 2 := by
    intro z
    have hsub : T z.1 - z.2 = (z.1 - z.2) - γ • ∇ F z.1 := by
      simp only [T, forwardMap_apply]
      abel
    have hsq : ‖T z.1 - z.2‖ ^ 2 =
        ‖z.1 - z.2‖ ^ 2 - 2 * γ * ⟪∇ F z.1, z.1 - z.2⟫ + γ ^ 2 * ‖∇ F z.1‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (z.1 - z.2),
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hscvx := hA2.apply_le_sub_inner_sub hA1.differentiable z.1 z.2
    have hscvx' : F z.1 - F z.2 + lam / 2 * ‖z.1 - z.2‖ ^ 2 ≤ ⟪∇ F z.1, z.1 - z.2⟫ := by
      have : -⟪∇ F z.1, z.2 - z.1⟫ = ⟪∇ F z.1, z.1 - z.2⟫ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hscvx' (by positivity : 0 ≤ 2 * γ)
    linarith
  have hint_t1 : Integrable (fun z : E[d] × E[d] ↦ (1 - γ * lam) * ‖z.1 - z.2‖ ^ 2) υ₀ :=
    hint_dist.const_mul (1 - γ * lam)
  have hint_subF : Integrable (fun z : E[d] × E[d] ↦ F z.1 - F z.2) υ₀ :=
    hint_F1.sub hint_F2
  have hint_t2 : Integrable (fun z : E[d] × E[d] ↦ 2 * γ * (F z.1 - F z.2)) υ₀ :=
    hint_subF.const_mul (2 * γ)
  have hint_t12 : Integrable (fun z : E[d] × E[d] ↦
      (1 - γ * lam) * ‖z.1 - z.2‖ ^ 2 - 2 * γ * (F z.1 - F z.2)) υ₀ :=
    hint_t1.sub hint_t2
  have hint_t3 : Integrable (fun z : E[d] × E[d] ↦ γ ^ 2 * ‖∇ F z.1‖ ^ 2) υ₀ :=
    hint_grad.const_mul (γ ^ 2)
  have hint_rhs : Integrable (fun z : E[d] × E[d] ↦
      (1 - γ * lam) * ‖z.1 - z.2‖ ^ 2 - 2 * γ * (F z.1 - F z.2) + γ ^ 2 * ‖∇ F z.1‖ ^ 2) υ₀ :=
    hint_t12.add hint_t3
  have hint_mono := integral_mono hint_lhs hint_rhs hpt
  have hI_F1 : ∫ z, F z.1 ∂υ₀ = (potentialObj F μ).toReal := by
    rw [hA1.toReal_potentialObj μ, ← hυ₀.fst_eq, Measure.fst,
      integral_map measurable_fst.aemeasurable hA1.continuous.aestronglyMeasurable]
  have hI_F2 : ∫ z, F z.2 ∂υ₀ = (potentialObj F π).toReal := by
    rw [hA1.toReal_potentialObj π, ← hυ₀.snd_eq, Measure.snd,
      integral_map measurable_snd.aemeasurable hA1.continuous.aestronglyMeasurable]
  have hI_grad : ∫ z, ‖∇ F z.1‖ ^ 2 ∂υ₀ = l2Norm μ (∇ F) ^ 2 := by
    rw [l2Norm_sq, l2NormSq_def, ← hυ₀.fst_eq, Measure.fst,
      integral_map measurable_fst.aemeasurable
        (hA1.measurable_gradient.norm.pow_const 2).aestronglyMeasurable]
  have hcost' : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂υ₀ = dist μ π ^ 2 := hcost
  rw [integral_add hint_t12 hint_t3, integral_sub hint_t1 hint_t2,
    integral_const_mul, integral_const_mul, integral_sub hint_F1 hint_F2, integral_const_mul,
    hcost', hI_F1, hI_F2, hI_grad] at hint_mono
  exact hW_le.trans hint_mono

/-- **Forward gradient step discrete EVI**: under `AssumptionA1 L F`, `AssumptionA2 lam F`, and
`0 ≤ γ`, along any Forward-Backward Euler sequence `(μ, ν)`,
`W₂²(ν_{n+1}, π) ≤ (1 - γ λ) W₂²(μ_n, π) - 2γ (ℰ_F(μ_n) - ℰ_F(π)) + γ² ‖∇ F‖_{μ_n}²`. -/
theorem lem_evi_grad {d : ℕ} {L lam : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} (hA1 : AssumptionA1 L F) (hA2 : AssumptionA2 lam F) (hγ : 0 ≤ γ)
    (hFB : IsFBSequence F H γ μ ν) (n : ℕ) (π : P2[d]) :
    dist (ν (n + 1)) π ^ 2 ≤
      (1 - γ * lam) * dist (μ n) π ^ 2 -
        2 * γ * ((potentialObj F (μ n)).toReal - (potentialObj F π).toReal) +
        γ ^ 2 * l2Norm (μ n) (∇ F) ^ 2 := by
  rw [hFB.nu_succ n]
  exact dist_sq_forwardStep_le hA1 hA2 hγ (μ n) π

/-- Extended-real formulation of `lem_evi_grad`. -/
theorem lem_evi_grad_ereal {d : ℕ} {L lam : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} (hA1 : AssumptionA1 L F) (hA2 : AssumptionA2 lam F) (hγ : 0 ≤ γ)
    (hFB : IsFBSequence F H γ μ ν) (n : ℕ) (π : P2[d]) :
    ((dist (ν (n + 1)) π ^ 2 : ℝ) : EReal) ≤
      (((1 - γ * lam) * dist (μ n) π ^ 2 : ℝ) : EReal) -
        ((2 * γ : ℝ) : EReal) * (potentialObj F (μ n) - potentialObj F π) +
        ((γ ^ 2 * l2Norm (μ n) (∇ F) ^ 2 : ℝ) : EReal) := by
  have hreal := lem_evi_grad hA1 hA2 hγ hFB n π
  rw [← EReal.coe_toReal (hA1.potentialObj_ne_top (μ n)) (hA1.potentialObj_ne_bot (μ n)),
    ← EReal.coe_toReal (hA1.potentialObj_ne_top π) (hA1.potentialObj_ne_bot π),
    ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hreal

/-- **Strengthened discrete Evolution Variational Inequality**: under `AssumptionA1 L F`,
`AssumptionA2 lam F`, `AssumptionB1 H`, `AssumptionB3 H`, `0 < γ`, `γ * L < 1`, and
`μ 0 ∈ P₂ʳ(ℝᵈ)`, for every `n : ℕ` and `π ∈ P₂(ℝᵈ)` there exists `ξ ∈ strongSubdiff H (μ (n + 1))`
such that
`W₂²(μ_{n+1}, π) ≤ (1 - γ λ) W₂²(μ_n, π) - 2γ (𝒢(μ_{n+1}) - 𝒢(π))`
`- γ² (1 - γ L) ‖∇ F + ξ ∘ X_{n+1}‖_{μ_n}²`. -/
theorem prop_evi_strong {d : ℕ} {L lam : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} (hA1 : AssumptionA1 L F) (hA2 : AssumptionA2 lam F)
    (hB1 : AssumptionB1 H) (hB3 : AssumptionB3 H) (hγ : 0 < γ) (hγL : γ * L < 1)
    (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν) (n : ℕ) (π : P2[d]) :
    ∃ ξ ∈ strongSubdiff H (μ (n + 1)),
      ((dist (μ (n + 1)) π ^ 2 : ℝ) : EReal) ≤
        (((1 - γ * lam) * dist (μ n) π ^ 2 : ℝ) : EReal) -
          ((2 * γ : ℝ) : EReal) * (compositeObj F H (μ (n + 1)) - compositeObj F H π) -
          ((γ ^ 2 * (1 - γ * L) *
            l2Norm (μ n) (fun x ↦ ∇ F x + ξ (fbMapX F γ ν μ n x)) ^ 2 : ℝ) : EReal) := by
  set ξ : E[d] → E[d] := jkoSubgrad γ (μ (n + 1)) (ν (n + 1))
  have hξ : ξ ∈ strongSubdiff H (μ (n + 1)) := jkoSubgrad_mem_strongSubdiff hB1 hγ (hFB.mu_succ n)
  refine ⟨ξ, hξ, ?_⟩
  have hμsucc_top : H (μ (n + 1)) ≠ ⊤ := apply_ne_top_mu_succ_of_isFBSequence hB1 hγ hFB n
  by_cases hπ_top : H π = ⊤
  · rw [compositeObj_eq_coe_add_of_ne_top hA1 hB1 hμsucc_top,
      (compositeObj_eq_top_iff hA1 π).2 hπ_top,
      ereal_sub_mul_sub_top_sub_eq_top (by positivity : 0 < 2 * γ)]
    exact le_top
  rw [compositeObj_eq_coe_add_of_ne_top hA1 hB1 hμsucc_top,
    compositeObj_eq_coe_add_of_ne_top hA1 hB1 hπ_top, ← EReal.coe_sub, ← EReal.coe_mul,
    ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hν_reg : IsRegularWasserstein (ν (n + 1)) :=
    isRegularWasserstein_nu_succ_of_isFBSequence hA1 hB1 hγ hγL hμ₀ hFB n
  have hprox := lem_evi_prox_step hB1 hB3 hγ hν_reg (hFB.mu_succ n) π
  rw [← EReal.coe_toReal hμsucc_top (hB1.ne_bot (μ (n + 1))),
    ← EReal.coe_toReal hπ_top (hB1.ne_bot π), ← EReal.coe_sub, ← EReal.coe_mul,
    ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hprox
  change dist (μ (n + 1)) π ^ 2 ≤
    dist (ν (n + 1)) π ^ 2 - 2 * γ * ((H (μ (n + 1))).toReal - (H π).toReal) -
      γ ^ 2 * l2Norm (μ (n + 1)) ξ ^ 2 at hprox
  have hgrad := lem_evi_grad hA1 hA2 hγ.le hFB n π
  set X : E[d] → E[d] := fbMapX F γ ν μ n
  set g : E[d] → E[d] := fun x ↦ ∇ F x + ξ (X x)
  have hF_desc := potentialObj_mu_succ_toReal_le hA1 hB1 hγ hγL hμ₀ hFB n
  change (potentialObj F (μ (n + 1))).toReal ≤
    (potentialObj F (μ n)).toReal - γ * l2Inner (μ n) (∇ F) g +
      L * γ ^ 2 / 2 * l2Norm (μ n) g ^ 2 at hF_desc
  have hX_Lp : MemLp X 2 meas[d, μ n] := memLp_fbMapX hA1 hB1 hγ hγL hμ₀ hFB n
  have hξX_Lp : MemLp (fun x ↦ ξ (X x)) 2 meas[d, μ n] :=
    memLp_jkoSubgrad_comp_fbMapX hA1 hB1 hγ hγL hμ₀ hFB n
  have hpush : pushforwardL2 (μ n) X hX_Lp = μ (n + 1) :=
    pushforwardL2_fbMapX hA1 hB1 hγ hγL hμ₀ hFB n hX_Lp
  have hnorm_trans : l2Norm (μ (n + 1)) ξ ^ 2 = l2NormSq (μ n) (fun x ↦ ξ (X x)) := by
    have htr := l2NormSq_pushforwardL2 (μ n) hX_Lp (f := ξ)
      (hpush ▸ (measurable_jkoSubgrad γ (μ (n + 1)) (ν (n + 1))).aestronglyMeasurable)
    rw [l2Norm_sq, ← hpush, htr]
    rfl
  have hnorm_g : l2Norm (μ n) g ^ 2 =
      l2NormSq (μ n) (∇ F) + 2 * l2Inner (μ n) (∇ F) (fun x ↦ ξ (X x)) +
        l2NormSq (μ n) (fun x ↦ ξ (X x)) := by
    rw [l2Norm_sq, l2NormSq_fun_add (hA1.memLp_gradient (μ n)) hξX_Lp]
  have hinner_g :
      l2Inner (μ n) (∇ F) g =
        l2NormSq (μ n) (∇ F) + l2Inner (μ n) (∇ F) (fun x ↦ ξ (X x)) := by
    rw [l2Inner_fun_add_right (hA1.memLp_gradient (μ n)) (hA1.memLp_gradient (μ n)) hξX_Lp,
      l2Inner_self_eq_l2NormSq]
  have hnorm_F : l2Norm (μ n) (∇ F) ^ 2 = l2NormSq (μ n) (∇ F) := l2Norm_sq (μ n) (∇ F)
  have hF_mul :
      2 * γ * (potentialObj F (μ (n + 1))).toReal ≤
        2 * γ * (potentialObj F (μ n)).toReal - 2 * γ ^ 2 * l2Inner (μ n) (∇ F) g +
          L * γ ^ 3 * l2Norm (μ n) g ^ 2 := by
    have := mul_le_mul_of_nonneg_left hF_desc (by positivity : 0 ≤ 2 * γ)
    linarith
  nlinarith

/-- **Discrete Evolution Variational Inequality**: under `AssumptionA1 L F`, `AssumptionA2 lam F`,
`AssumptionB1 H`, `AssumptionB3 H`, `0 < γ`, `γ * L < 1`, and `μ 0 ∈ P₂ʳ(ℝᵈ)`, for every `n : ℕ`
and `π ∈ P₂(ℝᵈ)`,
`W₂²(μ_{n+1}, π) ≤ (1 - γ λ) W₂²(μ_n, π) - 2γ (𝒢(μ_{n+1}) - 𝒢(π))`. -/
theorem prop_evi {d : ℕ} {L lam : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} (hA1 : AssumptionA1 L F) (hA2 : AssumptionA2 lam F)
    (hB1 : AssumptionB1 H) (hB3 : AssumptionB3 H) (hγ : 0 < γ) (hγL : γ * L < 1)
    (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν) (n : ℕ) (π : P2[d]) :
    ((dist (μ (n + 1)) π ^ 2 : ℝ) : EReal) ≤
      (((1 - γ * lam) * dist (μ n) π ^ 2 : ℝ) : EReal) -
        ((2 * γ : ℝ) : EReal) * (compositeObj F H (μ (n + 1)) - compositeObj F H π) := by
  obtain ⟨ξ, -, hstrong⟩ := prop_evi_strong hA1 hA2 hB1 hB3 hγ hγL hμ₀ hFB n π
  have hcoeff : 0 ≤ γ ^ 2 * (1 - γ * L) *
      l2Norm (μ n) (fun x ↦ ∇ F x + ξ (fbMapX F γ ν μ n x)) ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg γ) (sub_nonneg.2 hγL.le)) (sq_nonneg _)
  exact hstrong.trans (ereal_sub_coe_le_self _ hcoeff)

/-! ### Non-asymptotic convergence rates in the convex and strongly convex regimes -/

/-- **Discrete EVI relative to a global minimizer `μ_star`**: under `AssumptionA1 L F`,
`AssumptionA2 lam F`, `AssumptionB1 H`, `AssumptionB3 H`, `0 < γ`, `γ * L < 1`,
`μ 0 ∈ P₂ʳ(ℝᵈ)`, and `IsMinOn (compositeObj F H) univ μ_star`, for every `n : ℕ`,
`W₂²(μ_{n+1}, μ_star) ≤ (1 - γ λ) W₂²(μ_n, μ_star) - 2γ (𝒢(μ_{n+1}) - 𝒢(μ_star))` in `ℝ`. -/
theorem thm_evi {d : ℕ} {L lam : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} {μ_star : P2[d]} (hA1 : AssumptionA1 L F) (hA2 : AssumptionA2 lam F)
    (hB1 : AssumptionB1 H) (hB3 : AssumptionB3 H) (hγ : 0 < γ) (hγL : γ * L < 1)
    (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν)
    (hstar : IsMinOn (compositeObj F H) univ μ_star) (n : ℕ) :
    dist (μ (n + 1)) μ_star ^ 2 ≤
      (1 - γ * lam) * dist (μ n) μ_star ^ 2 -
        2 * γ * ((compositeObj F H (μ (n + 1))).toReal - (compositeObj F H μ_star).toReal) := by
  have hevi := prop_evi hA1 hA2 hB1 hB3 hγ hγL hμ₀ hFB n μ_star
  have htop_succ : compositeObj F H (μ (n + 1)) ≠ ⊤ :=
    (compositeObj_ne_top_iff hA1 _).2 (apply_ne_top_mu_succ_of_isFBSequence hB1 hγ hFB n)
  have htop_star : compositeObj F H μ_star ≠ ⊤ := compositeObj_ne_top_of_isMinOn hA1 hB1 hstar
  rw [← EReal.coe_toReal htop_succ (compositeObj_ne_bot hA1 hB1 (μ (n + 1))),
    ← EReal.coe_toReal htop_star (compositeObj_ne_bot hA1 hB1 μ_star),
    ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hevi
  exact hevi

/-- Extended-real formulation of `thm_evi` together with nonnegativity of the objective gap
`compositeObj F H μ_star ≤ compositeObj F H (μ (n + 1))`. -/
theorem thm_evi_ereal {d : ℕ} {L lam : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} {μ_star : P2[d]} (hA1 : AssumptionA1 L F) (hA2 : AssumptionA2 lam F)
    (hB1 : AssumptionB1 H) (hB3 : AssumptionB3 H) (hγ : 0 < γ) (hγL : γ * L < 1)
    (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν)
    (hstar : IsMinOn (compositeObj F H) univ μ_star) (n : ℕ) :
    compositeObj F H μ_star ≤ compositeObj F H (μ (n + 1)) ∧
      ((dist (μ (n + 1)) μ_star ^ 2 : ℝ) : EReal) ≤
        (((1 - γ * lam) * dist (μ n) μ_star ^ 2 : ℝ) : EReal) -
          ((2 * γ : ℝ) : EReal) * (compositeObj F H (μ (n + 1)) - compositeObj F H μ_star) :=
  ⟨hstar (mem_univ (μ (n + 1))), prop_evi hA1 hA2 hB1 hB3 hγ hγL hμ₀ hFB n μ_star⟩

/-- **Lyapunov bound for the convex regime**: under the assumptions of `thm_evi`, the discrete
Lyapunov energy `2 γ n (𝒢(μ_n) - 𝒢(μ_star)) + W₂²(μ_n, μ_star)` is bounded above by
`W₂²(μ_0, μ_star)` for every `n : ℕ`. -/
theorem cor_cvx_lyapunov {d : ℕ} {L lam : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} {μ_star : P2[d]} (hA1 : AssumptionA1 L F) (hA2 : AssumptionA2 lam F)
    (hB1 : AssumptionB1 H) (hB3 : AssumptionB3 H) (hγ : 0 < γ) (hγL : γ * L < 1)
    (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν)
    (hstar : IsMinOn (compositeObj F H) univ μ_star) :
    ∀ n : ℕ,
      2 * γ * (n : ℝ) *
          ((compositeObj F H (μ n)).toReal - (compositeObj F H μ_star).toReal) +
        dist (μ n) μ_star ^ 2 ≤ dist (μ 0) μ_star ^ 2
  | 0 => by simp
  | k + 1 => by
    induction k with
    | zero =>
      have hevi0 := thm_evi hA1 hA2 hB1 hB3 hγ hγL hμ₀ hFB hstar 0
      have hlam_term : 0 ≤ γ * lam * dist (μ 0) μ_star ^ 2 :=
        mul_nonneg (mul_nonneg hγ.le hA2.nonneg) (sq_nonneg _)
      push_cast
      linarith
    | succ m ih =>
      set n' : ℕ := m + 1
      have hevi_m := thm_evi hA1 hA2 hB1 hB3 hγ hγL hμ₀ hFB hstar n'
      have hlam_term : 0 ≤ γ * lam * dist (μ n') μ_star ^ 2 :=
        mul_nonneg (mul_nonneg hγ.le hA2.nonneg) (sq_nonneg _)
      have hdesc_ereal := compositeObj_mu_succ_le hA1 hB1 hB3 hγ hγL hμ₀ hFB n'
      have htop_n' : compositeObj F H (μ n') ≠ ⊤ :=
        (compositeObj_ne_top_iff hA1 _).2 (apply_ne_top_mu_succ_of_isFBSequence hB1 hγ hFB m)
      have hdesc :
          (compositeObj F H (μ (n' + 1))).toReal ≤ (compositeObj F H (μ n')).toReal :=
        EReal.toReal_le_toReal hdesc_ereal (compositeObj_ne_bot hA1 hB1 (μ (n' + 1))) htop_n'
      have hmul_desc :
          2 * γ * (n' : ℝ) *
              ((compositeObj F H (μ (n' + 1))).toReal - (compositeObj F H μ_star).toReal) ≤
            2 * γ * (n' : ℝ) *
              ((compositeObj F H (μ n')).toReal - (compositeObj F H μ_star).toReal) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hdesc _) (by positivity)
      change 2 * γ * ((n' + 1 : ℕ) : ℝ) *
          ((compositeObj F H (μ (n' + 1))).toReal - (compositeObj F H μ_star).toReal) +
        dist (μ (n' + 1)) μ_star ^ 2 ≤ dist (μ 0) μ_star ^ 2
      rw [Nat.cast_add, Nat.cast_one]
      linarith

/-- **Sublinear `O(1 / n)` convergence rate in the convex regime**: under the assumptions of
`thm_evi`, for every step `n > 0`,
`𝒢(μ_n) - 𝒢(μ_star) ≤ W₂²(μ_0, μ_star) / (2 γ n)` in `ℝ`. -/
theorem cor_cvx {d : ℕ} {L lam : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} {μ_star : P2[d]} (hA1 : AssumptionA1 L F) (hA2 : AssumptionA2 lam F)
    (hB1 : AssumptionB1 H) (hB3 : AssumptionB3 H) (hγ : 0 < γ) (hγL : γ * L < 1)
    (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν)
    (hstar : IsMinOn (compositeObj F H) univ μ_star) {n : ℕ} (hn : 0 < n) :
    (compositeObj F H (μ n)).toReal - (compositeObj F H μ_star).toReal ≤
      dist (μ 0) μ_star ^ 2 / (2 * γ * (n : ℝ)) := by
  have hlyap := cor_cvx_lyapunov hA1 hA2 hB1 hB3 hγ hγL hμ₀ hFB hstar n
  have hn_real : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hdenom : 0 < 2 * γ * (n : ℝ) := by positivity
  refine (le_div_iff₀' hdenom).2 ?_
  linarith [sq_nonneg (dist (μ n) μ_star)]

/-- Extended-real formulation of the `O(1 / n)` convex convergence rate for `n > 0`. -/
theorem cor_cvx_ereal {d : ℕ} {L lam : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} {μ_star : P2[d]} (hA1 : AssumptionA1 L F) (hA2 : AssumptionA2 lam F)
    (hB1 : AssumptionB1 H) (hB3 : AssumptionB3 H) (hγ : 0 < γ) (hγL : γ * L < 1)
    (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν)
    (hstar : IsMinOn (compositeObj F H) univ μ_star) {n : ℕ} (hn : 0 < n) :
    compositeObj F H (μ n) - compositeObj F H μ_star ≤
      ((dist (μ 0) μ_star ^ 2 / (2 * γ * (n : ℝ)) : ℝ) : EReal) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have htop_n : compositeObj F H (μ (k + 1)) ≠ ⊤ :=
    (compositeObj_ne_top_iff hA1 _).2 (apply_ne_top_mu_succ_of_isFBSequence hB1 hγ hFB k)
  have htop_star : compositeObj F H μ_star ≠ ⊤ := compositeObj_ne_top_of_isMinOn hA1 hB1 hstar
  rw [← EReal.coe_toReal htop_n (compositeObj_ne_bot hA1 hB1 (μ (k + 1))),
    ← EReal.coe_toReal htop_star (compositeObj_ne_bot hA1 hB1 μ_star),
    ← EReal.coe_sub, EReal.coe_le_coe_iff]
  exact cor_cvx hA1 hA2 hB1 hB3 hγ hγL hμ₀ hFB hstar hn

/-- In dimension `d = 0`, `P₂(ℝ⁰)` has a single element because `ℝ⁰` is a singleton. -/
private theorem subsingleton_wassersteinSpace_zero (μ ν : P2[0]) : μ = ν := by
  apply wassersteinSpace_ext
  refine Measure.ext fun s _ ↦ ?_
  by_cases h0 : (0 : E[0]) ∈ s
  · have hs_univ : s = univ := eq_univ_of_forall fun x ↦ Subsingleton.elim (0 : E[0]) x ▸ h0
    rw [hs_univ, measure_univ, measure_univ]
  · have hs_empty : s = ∅ := eq_empty_of_forall_notMem fun x hx ↦ h0 (Subsingleton.elim x 0 ▸ hx)
    rw [hs_empty, measure_empty, measure_empty]

/-- For `0 < d`, `EuclideanSpace ℝ (Fin d)` is nontrivial. -/
private theorem nontrivial_euclid_of_pos {d : ℕ} (hd : 0 < d) : Nontrivial E[d] := by
  refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), fun h ↦ ?_⟩
  have h0 := congrArg (fun v : E[d] ↦ v ⟨0, hd⟩) h
  simp at h0

/-- Exponential contraction bound `W₂²(μ_n, μ_star) ≤ (1 - γ λ)^n W₂²(μ_0, μ_star)` for all
`n : ℕ` under the assumptions of `thm_evi` (valid for all `0 ≤ lam`, including `lam = 0`). -/
theorem dist_sq_le_pow_mul_of_isFBSequence {d : ℕ} {L lam : ℝ} {F : E[d] → ℝ}
    {H : P2[d] → EReal} {γ : ℝ} {μ ν : ℕ → P2[d]} {μ_star : P2[d]}
    (hA1 : AssumptionA1 L F) (hA2 : AssumptionA2 lam F) (hB1 : AssumptionB1 H)
    (hB3 : AssumptionB3 H) (hγ : 0 < γ) (hγL : γ * L < 1)
    (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν)
    (hstar : IsMinOn (compositeObj F H) univ μ_star) (n : ℕ) :
    dist (μ n) μ_star ^ 2 ≤ (1 - γ * lam) ^ n * dist (μ 0) μ_star ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [subsingleton_wassersteinSpace_zero (μ n) μ_star,
      subsingleton_wassersteinSpace_zero (μ 0) μ_star]
    simp
  have : Nontrivial E[d] := nontrivial_euclid_of_pos hd
  have hlamL : lam ≤ L := hA2.le_of_assumptionA1 hA1
  have hfactor_pos : 0 < 1 - γ * lam := by
    have : γ * lam ≤ γ * L := mul_le_mul_of_nonneg_left hlamL hγ.le
    linarith
  induction n with
  | zero => simp
  | succ k ih =>
    have hevi := thm_evi hA1 hA2 hB1 hB3 hγ hγL hμ₀ hFB hstar k
    have hgap : 0 ≤ (compositeObj F H (μ (k + 1))).toReal - (compositeObj F H μ_star).toReal :=
      toReal_sub_toReal_compositeObj_nonneg_of_isMinOn hA1 hB1 hstar
        (apply_ne_top_mu_succ_of_isFBSequence hB1 hγ hFB k)
    have hstep : dist (μ (k + 1)) μ_star ^ 2 ≤ (1 - γ * lam) * dist (μ k) μ_star ^ 2 := by
      nlinarith
    calc dist (μ (k + 1)) μ_star ^ 2
        ≤ (1 - γ * lam) * dist (μ k) μ_star ^ 2 := hstep
      _ ≤ (1 - γ * lam) * ((1 - γ * lam) ^ k * dist (μ 0) μ_star ^ 2) :=
          mul_le_mul_of_nonneg_left ih hfactor_pos.le
      _ = (1 - γ * lam) ^ (k + 1) * dist (μ 0) μ_star ^ 2 := by ring

/-- **Linear Wasserstein convergence rate in the strongly convex regime**: under the assumptions
of `thm_evi`, if `0 < lam`, then `W₂²(μ_n, μ_star) ≤ (1 - γ λ)^n W₂²(μ_0, μ_star)` for every
`n : ℕ`, the contraction factor satisfies `1 - γ * lam < 1`, and `W₂²(μ_n, μ_star) → 0` as
`n → ∞`. -/
theorem cor_scvx {d : ℕ} {L lam : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} {μ_star : P2[d]} (hA1 : AssumptionA1 L F) (hA2 : AssumptionA2 lam F)
    (hB1 : AssumptionB1 H) (hB3 : AssumptionB3 H) (hγ : 0 < γ) (hγL : γ * L < 1)
    (hμ₀ : IsRegularWasserstein (μ 0)) (hFB : IsFBSequence F H γ μ ν)
    (hstar : IsMinOn (compositeObj F H) univ μ_star) (hlam : 0 < lam) :
    (∀ n : ℕ, dist (μ n) μ_star ^ 2 ≤ (1 - γ * lam) ^ n * dist (μ 0) μ_star ^ 2) ∧
      1 - γ * lam < 1 ∧
      Tendsto (fun n ↦ dist (μ n) μ_star ^ 2) atTop (𝓝 0) := by
  have hpow := dist_sq_le_pow_mul_of_isFBSequence hA1 hA2 hB1 hB3 hγ hγL hμ₀ hFB hstar
  have hlt1 : 1 - γ * lam < 1 := by linarith [mul_pos hγ hlam]
  refine ⟨hpow, hlt1, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : (fun n ↦ dist (μ n) μ_star ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext n
      rw [subsingleton_wassersteinSpace_zero (μ n) μ_star, dist_self, zero_pow two_ne_zero]
    rw [hzero]
    exact tendsto_const_nhds
  have : Nontrivial E[d] := nontrivial_euclid_of_pos hd
  have hfactor_nonneg : 0 ≤ 1 - γ * lam := by
    have hlamL : lam ≤ L := hA2.le_of_assumptionA1 hA1
    have : γ * lam ≤ γ * L := mul_le_mul_of_nonneg_left hlamL hγ.le
    linarith
  have hupper : Tendsto (fun n : ℕ ↦ (1 - γ * lam) ^ n * dist (μ 0) μ_star ^ 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hfactor_nonneg hlt1).mul_const (dist (μ 0) μ_star ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ sq_nonneg _) hpow

end Papers.arxiv_2002_03035
