module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Jiani Wang, Liwei Zhang,
   "Majorized Semi-proximal Alternating Coordinate Method for Nonsmooth Convex-Concave Minimax
   Optimization", arXiv:2012.11502 (v1), https://arxiv.org/abs/2012.11502. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11502.ProblemFormulation
public import Papers.arxiv_2012_11502.ProximalQuadratic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2012_11502.SaddleResidual

/-!
# Majorized Semi-Proximal Alternating Coordinate Method and Step Estimates

Formalization of Algorithm 3.1 (mspACM), its block-diagonal product subproblem reformulation,
subproblem strong quadratic descent inequalities, the predictor-corrector step-difference bound
(Proposition 3.3), and the smooth unconstrained operator update formula (Section 5.1) for
`arXiv:2012.11502v1` under standard Lean axioms.

## Main declarations

* Semi-proximal operator admissibility (`\label{cond-2}`, `\label{Theta}`): `IsSemiProximalPair`,
  `isSemiProximalPair_iff_prodMetricOp`, `IsSemiProximalPair.isPosDefOp_prodMetricOp_add_smul`.
* Coordinatewise and joint mspACM subproblems (`\label{alg-1}`, `\label{key-o}`): `mspACMXObj`,
  `mspACMYObj`, `mspACMXStep`, `mspACMYStep`, `mspACMHalfStep`, `mspACMNextStep`, `mspACMIter`,
  `mspACMHalfIter`, `mspACMJointObj`, `existsUnique_isMinOn_mspACMXObj`,
  `existsUnique_isMinOn_mspACMYObj`, `existsUnique_isMinOn_mspACMJointObj`,
  `eq_mspACMHalfIter_iff_isMinOn_jointObj`, `eq_mspACMIter_succ_iff_isMinOn_jointObj`.
* Effective-domain invariance, subdifferential optimality, and quadratic descent (`\label{a1}`,
  `\label{a2}`): `mspACMIter_mem_effDomProd`, `mspACMHalfIter_mem_effDomProd`,
  `mspACM_nextStep_subdiff_left`, `mspACM_nextStep_subdiff_right`, `mspACM_fullStep_descent`,
  `mspACM_halfStep_descent`.
* Predictor-corrector step-difference bound (`\label{relationB}`, `\label{eq:relation-z}`):
  `metricNorm_mspACMIter_succ_sub_half_le`, `metricNorm_mspACMIter_succ_sub_half_le_one`,
  `not_metricNorm_mspACMIter_succ_sub_half_le_unscaled`.
* Smooth unconstrained operator updates (`\label{key-o1}`): `mspACMHalfStep_zero_eq`,
  `mspACMNextStep_zero_eq`, `mspACMNextStep_zero_eq_one`,
  `not_mspACMNextStep_zero_eq_unscaled`.

## Source correspondence

Anchored to `Majorized-spADM-minmax-Dec22.tex`
(`arXiv:2012.11502v1`):

* `\label{alg-1}`, `\label{cond-2}`, `\label{Theta}`, `\label{key-o}`: `IsSemiProximalPair`,
  `isSemiProximalPair_iff_prodMetricOp`, `mspACMXObj`, `mspACMYObj`, `mspACMXStep`, `mspACMYStep`,
  `mspACMHalfStep`, `mspACMNextStep`, `mspACMIter`, `mspACMHalfIter`, `mspACMJointObj`,
  `eq_mspACMHalfIter_iff_isMinOn_jointObj`, `eq_mspACMIter_succ_iff_isMinOn_jointObj`.
* `\label{a1}`, `\label{a2}`, `\label{relationB}`, `\label{eq:relation-z}`:
  `mspACM_fullStep_descent`, `mspACM_halfStep_descent`,
  `metricNorm_mspACMIter_succ_sub_half_le`, `metricNorm_mspACMIter_succ_sub_half_le_one`,
  `not_metricNorm_mspACMIter_succ_sub_half_le_unscaled`.
* `\label{key-o1}`: `mspACMHalfStep_zero_eq`, `mspACMNextStep_zero_eq`,
  `mspACMNextStep_zero_eq_one`, `not_mspACMNextStep_zero_eq_unscaled`.

## Formalization notes

* Statement notes in Section 3 and Section 5.1: applying `\label{prox-lem2}` to the
  `\sigma`-scaled subproblem `\label{key-o}` yields quadratic descent curvature
  `\Theta + \sigma \widehat{\Sigma}` rather than `\Theta + \widehat{\Sigma}` in `\label{a1}`,
  `\label{a2}`, and `\label{relationB}` (`not_metricNorm_mspACMIter_succ_sub_half_le_unscaled`);
  and the smooth full-step formula `\label{key-o1}` omits `\sigma` before
  `-\widetilde{\mathrm{D}} K(z^{k+1/2})` when `\sigma \ne 1`
  (`not_mspACMNextStep_zero_eq_unscaled`).
-/

public section

noncomputable section

open InnerProductSpace Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2012_11502

/-! ### Semi-Proximal Operator Admissibility -/

section SemiProximalPair
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Admissibility condition `\label{cond-2}` for semi-proximal operators `(S, T)` relative to
majorization operators `(Sf, Sg)`: `S ⪰ 0`, `T ⪰ 0`, `Sf + S ≻ 0`, and `Sg + T ≻ 0`. -/
@[expose]
def IsSemiProximalPair (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) : Prop :=
  S.IsPositive ∧ T.IsPositive ∧ IsPosDefOp (Sf + S) ∧ IsPosDefOp (Sg + T)

theorem isSemiProximalPair_def (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) :
    IsSemiProximalPair Sf Sg S T =
      (S.IsPositive ∧ T.IsPositive ∧ IsPosDefOp (Sf + S) ∧ IsPosDefOp (Sg + T)) := rfl

@[grind =] theorem isSemiProximalPair_iff {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} :
    IsSemiProximalPair Sf Sg S T ↔
      S.IsPositive ∧ T.IsPositive ∧ IsPosDefOp (Sf + S) ∧ IsPosDefOp (Sg + T) := Iff.rfl

theorem IsSemiProximalPair.isPositive_left {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} (h : IsSemiProximalPair Sf Sg S T) : S.IsPositive := h.1

theorem IsSemiProximalPair.isPositive_right {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} (h : IsSemiProximalPair Sf Sg S T) : T.IsPositive := h.2.1

theorem IsSemiProximalPair.isPosDefOp_left {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} (h : IsSemiProximalPair Sf Sg S T) : IsPosDefOp (Sf + S) :=
  h.2.2.1

theorem IsSemiProximalPair.isPosDefOp_right {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} (h : IsSemiProximalPair Sf Sg S T) : IsPosDefOp (Sg + T) :=
  h.2.2.2

/-- Product-operator reformulation of `IsSemiProximalPair`: for symmetric `Sf` and `Sg`,
`IsSemiProximalPair Sf Sg S T` holds if and only if `Θ = prodMetricOp S T ⪰ 0` and
`Θ + prodMetricOp Sf Sg ≻ 0`. -/
theorem isSemiProximalPair_iff_prodMetricOp {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    (hSf : Sf.toLinearMap.IsSymmetric) (hSg : Sg.toLinearMap.IsSymmetric)
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} :
    IsSemiProximalPair Sf Sg S T ↔
      (MonotoneOperator.prodMetricOp S T).IsPositive ∧
        IsPosDefOp (MonotoneOperator.prodMetricOp S T + MonotoneOperator.prodMetricOp Sf Sg) := by
  have hsum : MonotoneOperator.prodMetricOp S T + MonotoneOperator.prodMetricOp Sf Sg =
      MonotoneOperator.prodMetricOp (Sf + S) (Sg + T) := by
    ext z; apply WithLp.ofLp_injective 2
    simp [MonotoneOperator.prodMetricOp_apply, add_comm]
  constructor
  · rintro ⟨hS, hT, hSfS, hSgT⟩
    refine ⟨(ContinuousLinearMap.isPositive_iff _).mpr ⟨fun z w ↦ ?_, fun z ↦ ?_⟩,
      hsum ▸ hSfS.prodMetricOp hSgT⟩
    · change ⟪MonotoneOperator.prodMetricOp S T z, w⟫_ℝ =
        ⟪z, MonotoneOperator.prodMetricOp S T w⟫_ℝ
      simp only [MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply]
      exact congrArg₂ (· + ·) (hS.isSymmetric _ _) (hT.isSymmetric _ _)
    · simp only [MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply]
      exact add_nonneg (hS.inner_nonneg_left _) (hT.inner_nonneg_left _)
  · rintro ⟨hΘ, hpos⟩
    rw [hsum] at hpos
    rw [ContinuousLinearMap.isPositive_iff] at hΘ
    have hS : S.IsPositive := (ContinuousLinearMap.isPositive_iff S).mpr ⟨fun x₁ x₂ ↦ by
        simpa [MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply] using
          hΘ.1 (WithLp.toLp 2 (x₁, (0 : Y))) (WithLp.toLp 2 (x₂, (0 : Y))),
      fun x ↦ by
        simpa [MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply] using
          hΘ.2 (WithLp.toLp 2 (x, (0 : Y)))⟩
    have hT : T.IsPositive := (ContinuousLinearMap.isPositive_iff T).mpr ⟨fun y₁ y₂ ↦ by
        simpa [MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply] using
          hΘ.1 (WithLp.toLp 2 ((0 : X), y₁)) (WithLp.toLp 2 ((0 : X), y₂)),
      fun y ↦ by
        simpa [MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply] using
          hΘ.2 (WithLp.toLp 2 ((0 : X), y))⟩
    refine ⟨hS, hT, ⟨hSf.add hS.isSymmetric, fun x hx ↦ ?_⟩,
      ⟨hSg.add hT.isSymmetric, fun y hy ↦ ?_⟩⟩
    · have hne : WithLp.toLp 2 (x, (0 : Y)) ≠ 0 := fun h0 ↦
        hx (congrArg (fun z : WithLp 2 (X × Y) ↦ z.ofLp.1) h0)
      simpa [MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply] using hpos.2 _ hne
    · have hne : WithLp.toLp 2 ((0 : X), y) ≠ 0 := fun h0 ↦
        hy (congrArg (fun z : WithLp 2 (X × Y) ↦ z.ofLp.2) h0)
      simpa [MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply] using hpos.2 _ hne

/-- Positive definiteness of `σ⁻¹ • S + Sf` for `0 < σ`, `Sf ⪰ 0`, and `IsSemiProximalPair`. -/
theorem IsSemiProximalPair.isPosDefOp_inv_smul_add_left {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} (h : IsSemiProximalPair Sf Sg S T) (hSf : Sf.IsPositive)
    {σ : ℝ} (hσ : 0 < σ) : IsPosDefOp (σ⁻¹ • S + Sf) :=
  IsPosDefOp.smul_add_of_isPositive h.isPositive_left hSf (add_comm Sf S ▸ h.isPosDefOp_left)
    (inv_pos.mpr hσ)

/-- Positive definiteness of `σ⁻¹ • T + Sg` for `0 < σ`, `Sg ⪰ 0`, and `IsSemiProximalPair`. -/
theorem IsSemiProximalPair.isPosDefOp_inv_smul_add_right {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} (h : IsSemiProximalPair Sf Sg S T) (hSg : Sg.IsPositive)
    {σ : ℝ} (hσ : 0 < σ) : IsPosDefOp (σ⁻¹ • T + Sg) :=
  IsPosDefOp.smul_add_of_isPositive h.isPositive_right hSg (add_comm Sg T ▸ h.isPosDefOp_right)
    (inv_pos.mpr hσ)

/-- Positive definiteness of `prodMetricOp S T + σ • prodMetricOp Sf Sg` for `0 < σ`, `Sf ⪰ 0`,
`Sg ⪰ 0`, and `IsSemiProximalPair`. -/
theorem IsSemiProximalPair.isPosDefOp_prodMetricOp_add_smul {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} (h : IsSemiProximalPair Sf Sg S T)
    (hSf : Sf.IsPositive) (hSg : Sg.IsPositive) {σ : ℝ} (hσ : 0 < σ) :
    IsPosDefOp (MonotoneOperator.prodMetricOp S T + σ • MonotoneOperator.prodMetricOp Sf Sg) := by
  have hSσ : IsPosDefOp (S + σ • Sf) :=
    IsPosDefOp.add_smul_of_isPositive hSf h.isPositive_left h.isPosDefOp_left hσ
  have hTσ : IsPosDefOp (T + σ • Sg) :=
    IsPosDefOp.add_smul_of_isPositive hSg h.isPositive_right h.isPosDefOp_right hσ
  have heq : MonotoneOperator.prodMetricOp S T + σ • MonotoneOperator.prodMetricOp Sf Sg =
      MonotoneOperator.prodMetricOp (S + σ • Sf) (T + σ • Sg) := by
    ext z; apply WithLp.ofLp_injective 2; simp [MonotoneOperator.prodMetricOp_apply]
  exact heq ▸ hSσ.prodMetricOp hTσ
end SemiProximalPair

/-! ### Coordinatewise and Product mspACM Subproblems and Iterates -/

section MspACMDefs
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma isProper_of_inGamma0 {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    {φ : E → EReal} (hφ : VariationalAnalysis.InGamma0 φ) : TauCeti.IsProper φ :=
  TauCeti.isProper_iff.mpr ⟨hφ.ne_bot, hφ.exists_ne_top⟩

private lemma ereal_pos_mul_le_iff {σ : ℝ} (hσ : 0 < σ) {a b : EReal} :
    (σ : EReal) * a ≤ (σ : EReal) * b ↔ a ≤ b := by
  have hσ_pos : (0 : EReal) < (σ : EReal) := EReal.coe_pos.mpr hσ
  have hinv_pos : (0 : EReal) < (σ⁻¹ : EReal) := EReal.coe_pos.mpr (inv_pos.mpr hσ)
  have hmul_cancel (u : EReal) : (σ⁻¹ : EReal) * ((σ : EReal) * u) = u := by
    induction u using EReal.rec with
    | bot => rw [EReal.mul_bot_of_pos hσ_pos, EReal.mul_bot_of_pos hinv_pos]
    | top => rw [EReal.mul_top_of_pos hσ_pos, EReal.mul_top_of_pos hinv_pos]
    | coe r =>
      have hcoe : (σ⁻¹ : EReal) = ((σ⁻¹ : ℝ) : EReal) := rfl
      rw [hcoe, ← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hσ.ne']
  refine ⟨fun h ↦ ?_, fun h ↦ mul_le_mul_of_nonneg_left h hσ_pos.le⟩
  simpa only [hmul_cancel] using mul_le_mul_of_nonneg_left h hinv_pos.le

/-- Primal `x`-subproblem objective of Algorithm 3.1:
`x ↦ σ * L̂(x, y'; z') + (1 / 2) ‖x - x^c‖²_S` valued in `EReal`. -/
@[expose]
def mspACMXObj (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ) (S : X →L[ℝ] X)
    (xc : X) (zRef : WithLp 2 (X × Y)) (x : X) : EReal :=
  (σ : EReal) * majorizedL f g K Sf Sg (WithLp.toLp 2 (x, zRef.ofLp.2)) zRef +
    (((1 / 2 : ℝ) * opQuadForm S (x - xc) : ℝ) : EReal)

theorem mspACMXObj_def (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ) (S : X →L[ℝ] X)
    (xc : X) (zRef : WithLp 2 (X × Y)) :
    mspACMXObj f g K Sf Sg σ S xc zRef = fun x ↦
      (σ : EReal) * majorizedL f g K Sf Sg (WithLp.toLp 2 (x, zRef.ofLp.2)) zRef +
        (((1 / 2 : ℝ) * opQuadForm S (x - xc) : ℝ) : EReal) := rfl

@[grind =] theorem mspACMXObj_apply (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ) (S : X →L[ℝ] X)
    (xc : X) (zRef : WithLp 2 (X × Y)) (x : X) :
    mspACMXObj f g K Sf Sg σ S xc zRef x =
      (σ : EReal) * majorizedL f g K Sf Sg (WithLp.toLp 2 (x, zRef.ofLp.2)) zRef +
        (((1 / 2 : ℝ) * opQuadForm S (x - xc) : ℝ) : EReal) := rfl

/-- Dual `y`-subproblem objective of Algorithm 3.1:
`y ↦ σ * (-L̂(x', y; z')) + (1 / 2) ‖y - y^c‖²_T` valued in `EReal`. -/
@[expose]
def mspACMYObj (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ) (T : Y →L[ℝ] Y)
    (yc : Y) (zRef : WithLp 2 (X × Y)) (y : Y) : EReal :=
  (σ : EReal) * (-majorizedL f g K Sf Sg (WithLp.toLp 2 (zRef.ofLp.1, y)) zRef) +
    (((1 / 2 : ℝ) * opQuadForm T (y - yc) : ℝ) : EReal)

theorem mspACMYObj_def (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ) (T : Y →L[ℝ] Y)
    (yc : Y) (zRef : WithLp 2 (X × Y)) :
    mspACMYObj f g K Sf Sg σ T yc zRef = fun y ↦
      (σ : EReal) * (-majorizedL f g K Sf Sg (WithLp.toLp 2 (zRef.ofLp.1, y)) zRef) +
        (((1 / 2 : ℝ) * opQuadForm T (y - yc) : ℝ) : EReal) := rfl

@[grind =] theorem mspACMYObj_apply (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ) (T : Y →L[ℝ] Y)
    (yc : Y) (zRef : WithLp 2 (X × Y)) (y : Y) :
    mspACMYObj f g K Sf Sg σ T yc zRef y =
      (σ : EReal) * (-majorizedL f g K Sf Sg (WithLp.toLp 2 (zRef.ofLp.1, y)) zRef) +
        (((1 / 2 : ℝ) * opQuadForm T (y - yc) : ℝ) : EReal) := rfl

/-- Joint product subproblem objective `\label{key-o}`: sum of `mspACMXObj` and `mspACMYObj` over
`z = (x, y) ∈ WithLp 2 (X × Y)`, agreeing with `(1 / 2) ‖z - zc‖²_Θ + σ Φ̂_L(z, zRef; zRef)` on
`effDomProd f g`. -/
@[expose]
def mspACMJointObj (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y)
    (zc zRef z : WithLp 2 (X × Y)) : EReal :=
  mspACMXObj f g K Sf Sg σ S zc.ofLp.1 zRef z.ofLp.1 +
    mspACMYObj f g K Sf Sg σ T zc.ofLp.2 zRef z.ofLp.2

theorem mspACMJointObj_def (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y)
    (zc zRef : WithLp 2 (X × Y)) :
    mspACMJointObj f g K Sf Sg σ S T zc zRef = fun z ↦
      mspACMXObj f g K Sf Sg σ S zc.ofLp.1 zRef z.ofLp.1 +
        mspACMYObj f g K Sf Sg σ T zc.ofLp.2 zRef z.ofLp.2 := rfl

@[grind =] theorem mspACMJointObj_apply (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ)
    (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (zc zRef z : WithLp 2 (X × Y)) :
    mspACMJointObj f g K Sf Sg σ S T zc zRef z =
      mspACMXObj f g K Sf Sg σ S zc.ofLp.1 zRef z.ofLp.1 +
        mspACMYObj f g K Sf Sg σ T zc.ofLp.2 zRef z.ofLp.2 := rfl

/-- On `effDomProd f g`, `mspACMJointObj` evaluates to the real formula
`(1 / 2) * opQuadForm (prodMetricOp S T) (z - zc) + σ * majorizedDiffL f g K Sf Sg z zRef zRef`
from `\label{key-o}`. -/
theorem mspACMJointObj_eq_coe_of_mem_effDomProd {f : X → EReal} {g : Y → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g) (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y)
    (zc : WithLp 2 (X × Y)) {zRef z : WithLp 2 (X × Y)}
    (hzRef : zRef ∈ effDomProd f g) (hz : z ∈ effDomProd f g) :
    mspACMJointObj f g K Sf Sg σ S T zc zRef z =
      (((1 / 2 : ℝ) * opQuadForm (MonotoneOperator.prodMetricOp S T) (z - zc) +
        σ * majorizedDiffL f g K Sf Sg z zRef zRef : ℝ) : EReal) := by
  have hLx := majorizedL_eq_coe_of_mem_effDomProd hf hg K Sf Sg
    (z := WithLp.toLp 2 (z.ofLp.1, zRef.ofLp.2)) ⟨hz.1, hzRef.2⟩ zRef
  have hLy := majorizedL_eq_coe_of_mem_effDomProd hf hg K Sf Sg
    (z := WithLp.toLp 2 (zRef.ofLp.1, z.ofLp.2)) ⟨hzRef.1, hz.2⟩ zRef
  rw [mspACMJointObj_apply, mspACMXObj_apply, mspACMYObj_apply, hLx, hLy]
  simp only [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  rw [opQuadForm_prodMetricOp, majorizedDiffL_def]
  dsimp only [WithLp.ofLp_toLp, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
  ring

section HilbertSteps

/-- Coordinate `x`-minimizer operator for Algorithm 3.1. -/
@[expose]
def mspACMXStep [CompleteSpace X] (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (σ : ℝ) (S : X →L[ℝ] X) (xc : X) (zRef : WithLp 2 (X × Y)) : X :=
  linearQuadProxMin f (K zRef - (g zRef.ofLp.2).toReal) (pgradX K zRef) Sf zRef.ofLp.1
    (σ⁻¹ • S) xc

theorem mspACMXStep_def [CompleteSpace X] (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (σ : ℝ) (S : X →L[ℝ] X)
    (xc : X) (zRef : WithLp 2 (X × Y)) :
    mspACMXStep f g K Sf σ S xc zRef =
      linearQuadProxMin f (K zRef - (g zRef.ofLp.2).toReal) (pgradX K zRef) Sf zRef.ofLp.1
        (σ⁻¹ • S) xc := rfl

/-- Coordinate `y`-minimizer operator for Algorithm 3.1. -/
@[expose]
def mspACMYStep [CompleteSpace Y] (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (Sg : Y →L[ℝ] Y) (σ : ℝ) (T : Y →L[ℝ] Y) (yc : Y) (zRef : WithLp 2 (X × Y)) : Y :=
  linearQuadProxMin g (-(f zRef.ofLp.1).toReal - K zRef) (-pgradY K zRef) Sg zRef.ofLp.2
    (σ⁻¹ • T) yc

theorem mspACMYStep_def [CompleteSpace Y] (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (Sg : Y →L[ℝ] Y) (σ : ℝ) (T : Y →L[ℝ] Y)
    (yc : Y) (zRef : WithLp 2 (X × Y)) :
    mspACMYStep f g K Sg σ T yc zRef =
      linearQuadProxMin g (-(f zRef.ofLp.1).toReal - K zRef) (-pgradY K zRef) Sg zRef.ofLp.2
        (σ⁻¹ • T) yc := rfl

/-- Predictor half-step `z^{k+1/2} = (x^{k+1/2}, y^{k+1/2})` of Algorithm 3.1 from `zk`. -/
@[expose]
def mspACMHalfStep [CompleteSpace X] [CompleteSpace Y] (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ)
    (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (zk : WithLp 2 (X × Y)) : WithLp 2 (X × Y) :=
  WithLp.toLp 2 (mspACMXStep f g K Sf σ S zk.ofLp.1 zk,
    mspACMYStep f g K Sg σ T zk.ofLp.2 zk)

theorem mspACMHalfStep_def [CompleteSpace X] [CompleteSpace Y] (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ)
    (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (zk : WithLp 2 (X × Y)) :
    mspACMHalfStep f g K Sf Sg σ S T zk =
      WithLp.toLp 2 (mspACMXStep f g K Sf σ S zk.ofLp.1 zk,
        mspACMYStep f g K Sg σ T zk.ofLp.2 zk) := rfl

@[simp, grind =] theorem mspACMHalfStep_fst [CompleteSpace X] [CompleteSpace Y]
    (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X)
    (Sg : Y →L[ℝ] Y) (σ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (zk : WithLp 2 (X × Y)) :
    (mspACMHalfStep f g K Sf Sg σ S T zk).fst = mspACMXStep f g K Sf σ S zk.ofLp.1 zk := rfl

@[simp, grind =] theorem mspACMHalfStep_snd [CompleteSpace X] [CompleteSpace Y]
    (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X)
    (Sg : Y →L[ℝ] Y) (σ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (zk : WithLp 2 (X × Y)) :
    (mspACMHalfStep f g K Sf Sg σ S T zk).snd = mspACMYStep f g K Sg σ T zk.ofLp.2 zk := rfl

/-- Corrector full-step `z^{k+1} = (x^{k+1}, y^{k+1})` of Algorithm 3.1 from `zk`. -/
@[expose]
def mspACMNextStep [CompleteSpace X] [CompleteSpace Y] (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ)
    (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (zk : WithLp 2 (X × Y)) : WithLp 2 (X × Y) :=
  let zh := mspACMHalfStep f g K Sf Sg σ S T zk
  WithLp.toLp 2 (mspACMXStep f g K Sf σ S zk.ofLp.1 zh,
    mspACMYStep f g K Sg σ T zk.ofLp.2 zh)

theorem mspACMNextStep_def [CompleteSpace X] [CompleteSpace Y] (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ)
    (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (zk : WithLp 2 (X × Y)) :
    mspACMNextStep f g K Sf Sg σ S T zk =
      let zh := mspACMHalfStep f g K Sf Sg σ S T zk
      WithLp.toLp 2 (mspACMXStep f g K Sf σ S zk.ofLp.1 zh,
        mspACMYStep f g K Sg σ T zk.ofLp.2 zh) := rfl

@[simp, grind =] theorem mspACMNextStep_fst [CompleteSpace X] [CompleteSpace Y]
    (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X)
    (Sg : Y →L[ℝ] Y) (σ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (zk : WithLp 2 (X × Y)) :
    (mspACMNextStep f g K Sf Sg σ S T zk).fst =
      mspACMXStep f g K Sf σ S zk.ofLp.1 (mspACMHalfStep f g K Sf Sg σ S T zk) := rfl

@[simp, grind =] theorem mspACMNextStep_snd [CompleteSpace X] [CompleteSpace Y]
    (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X)
    (Sg : Y →L[ℝ] Y) (σ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (zk : WithLp 2 (X × Y)) :
    (mspACMNextStep f g K Sf Sg σ S T zk).snd =
      mspACMYStep f g K Sg σ T zk.ofLp.2 (mspACMHalfStep f g K Sf Sg σ S T zk) := rfl

/-- Primary iterate sequence `z^k` generated by Algorithm 3.1 from initial point `z0`. -/
@[expose]
def mspACMIter [CompleteSpace X] [CompleteSpace Y] (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ)
    (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (z0 : WithLp 2 (X × Y)) : ℕ → WithLp 2 (X × Y)
  | 0 => z0
  | k + 1 => mspACMNextStep f g K Sf Sg σ S T (mspACMIter f g K Sf Sg σ S T z0 k)

@[simp, grind =] theorem mspACMIter_zero [CompleteSpace X] [CompleteSpace Y]
    (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X)
    (Sg : Y →L[ℝ] Y) (σ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (z0 : WithLp 2 (X × Y)) :
    mspACMIter f g K Sf Sg σ S T z0 0 = z0 := rfl

@[simp, grind =] theorem mspACMIter_succ [CompleteSpace X] [CompleteSpace Y]
    (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X)
    (Sg : Y →L[ℝ] Y) (σ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (z0 : WithLp 2 (X × Y)) (k : ℕ) :
    mspACMIter f g K Sf Sg σ S T z0 (k + 1) =
      mspACMNextStep f g K Sf Sg σ S T (mspACMIter f g K Sf Sg σ S T z0 k) := rfl

/-- Predictor sequence `z^{k+1/2}` generated by Algorithm 3.1 from initial point `z0`. -/
@[expose]
def mspACMHalfIter [CompleteSpace X] [CompleteSpace Y] (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ)
    (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (z0 : WithLp 2 (X × Y)) (k : ℕ) : WithLp 2 (X × Y) :=
  mspACMHalfStep f g K Sf Sg σ S T (mspACMIter f g K Sf Sg σ S T z0 k)

theorem mspACMHalfIter_def [CompleteSpace X] [CompleteSpace Y] (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (σ : ℝ)
    (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (z0 : WithLp 2 (X × Y)) (k : ℕ) :
    mspACMHalfIter f g K Sf Sg σ S T z0 k =
      mspACMHalfStep f g K Sf Sg σ S T (mspACMIter f g K Sf Sg σ S T z0 k) := rfl

theorem mspACMXObj_eq_mul_compositeProxObj [CompleteSpace X] {f : X → EReal}
    {g : Y → EReal} (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) {σ : ℝ} (hσ : 0 < σ)
    (S : X →L[ℝ] X) (xc : X) {zRef : WithLp 2 (X × Y)} (hzRef : zRef ∈ effDomProd f g) (x : X) :
    mspACMXObj f g K Sf Sg σ S xc zRef x =
      (σ : EReal) * compositeProxObj f
        (linearQuadFun (K zRef - (g zRef.ofLp.2).toReal) (pgradX K zRef) Sf zRef.ofLp.1)
        (σ⁻¹ • S) xc x := by
  have hσ_pos : (0 : EReal) < (σ : EReal) := EReal.coe_pos.mpr hσ
  have hg_coe : g zRef.ofLp.2 = ((g zRef.ofLp.2).toReal : EReal) :=
    (EReal.coe_toReal hzRef.2 (hg.ne_bot _)).symm
  rcases eq_or_ne (f x) ⊤ with hx_top | hx_top
  · rw [mspACMXObj_apply, majorizedL_def]
    dsimp only [WithLp.ofLp_toLp]
    rw [hx_top, hg_coe, EReal.top_add_coe, sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe,
      EReal.mul_top_of_pos hσ_pos, EReal.top_add_coe, compositeProxObj_apply, hx_top,
      EReal.top_add_coe, EReal.mul_top_of_pos hσ_pos]
  · have hf_coe : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hx_top (hf.ne_bot _)).symm
    rw [mspACMXObj_apply, majorizedL_def, compositeProxObj_apply]
    dsimp only [WithLp.ofLp_toLp]
    rw [hf_coe, hg_coe]
    simp only [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_mul, EReal.toReal_coe]
    congr 1
    rw [majorizedK_def, linearQuadFun_apply, inner_pgradX, opQuadForm_smul_left, opQuadForm_apply,
      opQuadForm_apply]
    dsimp only [WithLp.ofLp_toLp]
    rw [sub_self, map_zero, inner_zero_right, mul_zero, add_zero, sub_zero]
    field_simp [hσ.ne']
    ring

theorem mspACMYObj_eq_mul_compositeProxObj [CompleteSpace Y] {f : X → EReal}
    {g : Y → EReal} (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) {σ : ℝ} (hσ : 0 < σ)
    (T : Y →L[ℝ] Y) (yc : Y) {zRef : WithLp 2 (X × Y)} (hzRef : zRef ∈ effDomProd f g) (y : Y) :
    mspACMYObj f g K Sf Sg σ T yc zRef y =
      (σ : EReal) * compositeProxObj g
        (linearQuadFun (-(f zRef.ofLp.1).toReal - K zRef) (-pgradY K zRef) Sg zRef.ofLp.2)
        (σ⁻¹ • T) yc y := by
  have hσ_pos : (0 : EReal) < (σ : EReal) := EReal.coe_pos.mpr hσ
  have hf_coe : f zRef.ofLp.1 = ((f zRef.ofLp.1).toReal : EReal) :=
    (EReal.coe_toReal hzRef.1 (hf.ne_bot _)).symm
  rcases eq_or_ne (g y) ⊤ with hy_top | hy_top
  · rw [mspACMYObj_apply, majorizedL_def]
    dsimp only [WithLp.ofLp_toLp]
    rw [hf_coe, hy_top, ← EReal.coe_add, EReal.sub_top, EReal.neg_bot,
      EReal.mul_top_of_pos hσ_pos, EReal.top_add_coe, compositeProxObj_apply, hy_top,
      EReal.top_add_coe, EReal.mul_top_of_pos hσ_pos]
  · have hg_coe : g y = ((g y).toReal : EReal) := (EReal.coe_toReal hy_top (hg.ne_bot _)).symm
    rw [mspACMYObj_apply, majorizedL_def, compositeProxObj_apply]
    dsimp only [WithLp.ofLp_toLp]
    rw [hf_coe, hg_coe]
    simp only [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_mul,
      EReal.toReal_coe]
    congr 1
    rw [majorizedK_def, linearQuadFun_apply, inner_neg_left, inner_pgradY, opQuadForm_smul_left,
      opQuadForm_apply, opQuadForm_apply]
    dsimp only [WithLp.ofLp_toLp]
    rw [sub_self, map_zero, inner_zero_right, mul_zero, add_zero]
    field_simp [hσ.ne']
    ring
end HilbertSteps
end MspACMDefs

/-! ### Finite-Dimensional Attainment, Optimality, and Descent Inequalities -/

section FiniteDimMspACM
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

section SubproblemProperties
variable {f : X → EReal} {g : Y → EReal} {K : WithLp 2 (X × Y) → ℝ}
  {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y} {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {σ : ℝ}
  (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
  (hSf : Sf.IsPositive) (hSg : Sg.IsPositive)
  (hST : IsSemiProximalPair Sf Sg S T) (hσ : 0 < σ)
include hf hg hSf hSg hST hσ

omit [FiniteDimensional ℝ Y] hSg in
/-- Unique global minimizer existence for the `x`-subproblem of Algorithm 3.1. -/
theorem existsUnique_isMinOn_mspACMXObj (xc : X) {zRef : WithLp 2 (X × Y)}
    (hzRef : zRef ∈ effDomProd f g) :
    ∃! x_plus : X, IsMinOn (mspACMXObj f g K Sf Sg σ S xc zRef) Set.univ x_plus := by
  have hfp := isProper_of_inGamma0 hf; have hgp := isProper_of_inGamma0 hg
  have hiff (x_plus : X) : IsMinOn (mspACMXObj f g K Sf Sg σ S xc zRef) Set.univ x_plus ↔
      IsMinOn (compositeProxObj f
        (linearQuadFun (K zRef - (g zRef.ofLp.2).toReal) (pgradX K zRef) Sf zRef.ofLp.1)
        (σ⁻¹ • S) xc) Set.univ x_plus := by
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, mem_univ, forall_true_left,
      mspACMXObj_eq_mul_compositeProxObj hfp hgp K Sf Sg hσ S xc hzRef, ereal_pos_mul_le_iff hσ]
  simpa only [hiff] using existsUnique_isMinOn_linearQuadProxObj hf hSf.isSymmetric
    (hST.isPositive_left.smul_of_nonneg (inv_nonneg.mpr hσ.le))
    (hST.isPosDefOp_inv_smul_add_left hSf hσ)
    (K zRef - (g zRef.ofLp.2).toReal) (pgradX K zRef) zRef.ofLp.1 xc

omit [FiniteDimensional ℝ X] hSf in
/-- Unique global minimizer existence for the `y`-subproblem of Algorithm 3.1. -/
theorem existsUnique_isMinOn_mspACMYObj (yc : Y) {zRef : WithLp 2 (X × Y)}
    (hzRef : zRef ∈ effDomProd f g) :
    ∃! y_plus : Y, IsMinOn (mspACMYObj f g K Sf Sg σ T yc zRef) Set.univ y_plus := by
  have hfp := isProper_of_inGamma0 hf; have hgp := isProper_of_inGamma0 hg
  have hiff (y_plus : Y) : IsMinOn (mspACMYObj f g K Sf Sg σ T yc zRef) Set.univ y_plus ↔
      IsMinOn (compositeProxObj g
        (linearQuadFun (-(f zRef.ofLp.1).toReal - K zRef) (-pgradY K zRef) Sg zRef.ofLp.2)
        (σ⁻¹ • T) yc) Set.univ y_plus := by
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, mem_univ, forall_true_left,
      mspACMYObj_eq_mul_compositeProxObj hfp hgp K Sf Sg hσ T yc hzRef, ereal_pos_mul_le_iff hσ]
  simpa only [hiff] using existsUnique_isMinOn_linearQuadProxObj hg hSg.isSymmetric
    (hST.isPositive_right.smul_of_nonneg (inv_nonneg.mpr hσ.le))
    (hST.isPosDefOp_inv_smul_add_right hSg hσ)
    (-(f zRef.ofLp.1).toReal - K zRef) (-pgradY K zRef) zRef.ofLp.2 yc

omit [FiniteDimensional ℝ Y] hSg in
/-- `mspACMXStep` characterizes the unique global minimizer of `mspACMXObj`. -/
theorem eq_mspACMXStep_iff_isMinOn {xc x_plus : X} {zRef : WithLp 2 (X × Y)}
    (hzRef : zRef ∈ effDomProd f g) :
    x_plus = mspACMXStep f g K Sf σ S xc zRef ↔
      IsMinOn (mspACMXObj f g K Sf Sg σ S xc zRef) Set.univ x_plus := by
  have hfp := isProper_of_inGamma0 hf; have hgp := isProper_of_inGamma0 hg
  rw [mspACMXStep_def, eq_linearQuadProxMin_iff_isMinOn hf hSf.isSymmetric
    (hST.isPositive_left.smul_of_nonneg (inv_nonneg.mpr hσ.le))
    (hST.isPosDefOp_inv_smul_add_left hSf hσ)]
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, mem_univ, forall_true_left,
    mspACMXObj_eq_mul_compositeProxObj hfp hgp K Sf Sg hσ S xc hzRef, ereal_pos_mul_le_iff hσ]

omit [FiniteDimensional ℝ X] hSf in
/-- `mspACMYStep` characterizes the unique global minimizer of `mspACMYObj`. -/
theorem eq_mspACMYStep_iff_isMinOn {yc y_plus : Y} {zRef : WithLp 2 (X × Y)}
    (hzRef : zRef ∈ effDomProd f g) :
    y_plus = mspACMYStep f g K Sg σ T yc zRef ↔
      IsMinOn (mspACMYObj f g K Sf Sg σ T yc zRef) Set.univ y_plus := by
  have hfp := isProper_of_inGamma0 hf; have hgp := isProper_of_inGamma0 hg
  rw [mspACMYStep_def, eq_linearQuadProxMin_iff_isMinOn hg hSg.isSymmetric
    (hST.isPositive_right.smul_of_nonneg (inv_nonneg.mpr hσ.le))
    (hST.isPosDefOp_inv_smul_add_right hSg hσ)]
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, mem_univ, forall_true_left,
    mspACMYObj_eq_mul_compositeProxObj hfp hgp K Sf Sg hσ T yc hzRef, ereal_pos_mul_le_iff hσ]

omit [FiniteDimensional ℝ Y] hg hSg in
/-- Finiteness of `f` at `mspACMXStep`. -/
theorem mspACMXStep_ne_top (xc : X) (zRef : WithLp 2 (X × Y)) :
    f (mspACMXStep f g K Sf σ S xc zRef) ≠ ⊤ :=
  linearQuadProxMin_ne_top hf hSf.isSymmetric
    (hST.isPositive_left.smul_of_nonneg (inv_nonneg.mpr hσ.le))
    (hST.isPosDefOp_inv_smul_add_left hSf hσ) _ _ _ _

omit [FiniteDimensional ℝ X] hf hSf in
/-- Finiteness of `g` at `mspACMYStep`. -/
theorem mspACMYStep_ne_top (yc : Y) (zRef : WithLp 2 (X × Y)) :
    g (mspACMYStep f g K Sg σ T yc zRef) ≠ ⊤ :=
  linearQuadProxMin_ne_top hg hSg.isSymmetric
    (hST.isPositive_right.smul_of_nonneg (inv_nonneg.mpr hσ.le))
    (hST.isPosDefOp_inv_smul_add_right hSg hσ) _ _ _ _

/-- Every predictor half-step `mspACMHalfStep` lies in `effDomProd f g`. -/
theorem mspACMHalfStep_mem_effDomProd (zk : WithLp 2 (X × Y)) :
    mspACMHalfStep f g K Sf Sg σ S T zk ∈ effDomProd f g :=
  ⟨mspACMXStep_ne_top hf hSf hST hσ _ _, mspACMYStep_ne_top hg hSg hST hσ _ _⟩

/-- Every corrector full-step `mspACMNextStep` lies in `effDomProd f g`. -/
theorem mspACMNextStep_mem_effDomProd (zk : WithLp 2 (X × Y)) :
    mspACMNextStep f g K Sf Sg σ S T zk ∈ effDomProd f g :=
  ⟨mspACMXStep_ne_top hf hSf hST hσ _ _, mspACMYStep_ne_top hg hSg hST hσ _ _⟩

/-- Effective-domain invariance for `mspACMIter`: if `z0 ∈ effDomProd f g`, then every iterate
`z^k` belongs to `effDomProd f g`. -/
theorem mspACMIter_mem_effDomProd {z0 : WithLp 2 (X × Y)} (hz0 : z0 ∈ effDomProd f g) (k : ℕ) :
    mspACMIter f g K Sf Sg σ S T z0 k ∈ effDomProd f g := by
  cases k with
  | zero => exact hz0
  | succ k => exact mspACMNextStep_mem_effDomProd hf hg hSf hSg hST hσ _

/-- Effective-domain invariance for `mspACMHalfIter`: every predictor `z^{k+1/2}` belongs to
`effDomProd f g`. -/
theorem mspACMHalfIter_mem_effDomProd (z0 : WithLp 2 (X × Y)) (k : ℕ) :
    mspACMHalfIter f g K Sf Sg σ S T z0 k ∈ effDomProd f g :=
  mspACMHalfStep_mem_effDomProd hf hg hSf hSg hST hσ _

omit [FiniteDimensional ℝ Y] hg hSg in
/-- Subdifferential optimality characterization for `mspACMXStep`. -/
theorem mem_subdifferential_iff_eq_mspACMXStep {xc x_plus : X} {zRef : WithLp 2 (X × Y)} :
    -(pgradX K zRef + Sf (x_plus - zRef.ofLp.1) + (σ⁻¹ • S) (x_plus - xc)) ∈
        TauCeti.subdifferential (innerₗ X) f x_plus ↔
      x_plus = mspACMXStep f g K Sf σ S xc zRef :=
  neg_add_mem_subdifferential_iff_eq_linearQuadProxMin hf hSf.isSymmetric
    (hST.isPositive_left.smul_of_nonneg (inv_nonneg.mpr hσ.le))
    (hST.isPosDefOp_inv_smul_add_left hSf hσ)

omit [FiniteDimensional ℝ X] hf hSf in
/-- Subdifferential optimality characterization for `mspACMYStep`. -/
theorem mem_subdifferential_iff_eq_mspACMYStep {yc y_plus : Y} {zRef : WithLp 2 (X × Y)} :
    -(-pgradY K zRef + Sg (y_plus - zRef.ofLp.2) + (σ⁻¹ • T) (y_plus - yc)) ∈
        TauCeti.subdifferential (innerₗ Y) g y_plus ↔
      y_plus = mspACMYStep f g K Sg σ T yc zRef :=
  neg_add_mem_subdifferential_iff_eq_linearQuadProxMin hg hSg.isSymmetric
    (hST.isPositive_right.smul_of_nonneg (inv_nonneg.mpr hσ.le))
    (hST.isPosDefOp_inv_smul_add_right hSg hσ)

omit hg hSg in
/-- First-order `x`-subdifferential inclusion at `z^{k+1} = mspACMNextStep ... zk`. -/
theorem mspACM_nextStep_subdiff_left (zk : WithLp 2 (X × Y)) :
    let zh := mspACMHalfStep f g K Sf Sg σ S T zk;
    let zn := mspACMNextStep f g K Sf Sg σ S T zk;
    -(pgradX K zh + Sf (zn.ofLp.1 - zh.ofLp.1) + (σ⁻¹ • S) (zn.ofLp.1 - zk.ofLp.1)) ∈
        TauCeti.subdifferential (innerₗ X) f zn.ofLp.1 :=
  (mem_subdifferential_iff_eq_mspACMXStep hf hSf hST hσ).mpr rfl

omit hf hSf in
/-- First-order `y`-subdifferential inclusion at `z^{k+1} = mspACMNextStep ... zk`. -/
theorem mspACM_nextStep_subdiff_right (zk : WithLp 2 (X × Y)) :
    let zh := mspACMHalfStep f g K Sf Sg σ S T zk;
    let zn := mspACMNextStep f g K Sf Sg σ S T zk;
    -(-pgradY K zh + Sg (zn.ofLp.2 - zh.ofLp.2) + (σ⁻¹ • T) (zn.ofLp.2 - zk.ofLp.2)) ∈
        TauCeti.subdifferential (innerₗ Y) g zn.ofLp.2 :=
  (mem_subdifferential_iff_eq_mspACMYStep hg hSg hST hσ).mpr rfl

/-- Joint product characterization of `(mspACMXStep, mspACMYStep)` as the unique global minimizer
of `mspACMJointObj` (`\label{key-o}`). -/
theorem eq_pair_mspACMStep_iff_isMinOn_jointObj (zc : WithLp 2 (X × Y))
    {zRef : WithLp 2 (X × Y)} (hzRef : zRef ∈ effDomProd f g) (z_plus : WithLp 2 (X × Y)) :
    z_plus = WithLp.toLp 2 (mspACMXStep f g K Sf σ S zc.ofLp.1 zRef,
        mspACMYStep f g K Sg σ T zc.ofLp.2 zRef) ↔
      IsMinOn (mspACMJointObj f g K Sf Sg σ S T zc zRef) Set.univ z_plus := by
  have hfp := isProper_of_inGamma0 hf; have hgp := isProper_of_inGamma0 hg
  have hx_bot (x : X) : mspACMXObj f g K Sf Sg σ S zc.ofLp.1 zRef x ≠ ⊥ := by
    rw [mspACMXObj_eq_mul_compositeProxObj hfp hgp K Sf Sg hσ S zc.ofLp.1 hzRef]
    exact (EReal.mul_ne_bot (σ : EReal) _).2 ⟨.inl (EReal.coe_ne_bot _),
      .inr (EReal.add_ne_bot_iff.2 ⟨hfp.ne_bot x, EReal.coe_ne_bot _⟩),
      .inl (EReal.coe_ne_top _), .inl (EReal.coe_pos.mpr hσ).le⟩
  have hy_bot (y : Y) : mspACMYObj f g K Sf Sg σ T zc.ofLp.2 zRef y ≠ ⊥ := by
    rw [mspACMYObj_eq_mul_compositeProxObj hfp hgp K Sf Sg hσ T zc.ofLp.2 hzRef]
    exact (EReal.mul_ne_bot (σ : EReal) _).2 ⟨.inl (EReal.coe_ne_bot _),
      .inr (EReal.add_ne_bot_iff.2 ⟨hgp.ne_bot y, EReal.coe_ne_bot _⟩),
      .inl (EReal.coe_ne_top _), .inl (EReal.coe_pos.mpr hσ).le⟩
  set xStar := mspACMXStep f g K Sf σ S zc.ofLp.1 zRef
  set yStar := mspACMYStep f g K Sg σ T zc.ofLp.2 zRef
  have hx_min : IsMinOn (mspACMXObj f g K Sf Sg σ S zc.ofLp.1 zRef) Set.univ xStar :=
    (eq_mspACMXStep_iff_isMinOn hf hg hSf hST hσ hzRef).mp rfl
  have hy_min : IsMinOn (mspACMYObj f g K Sf Sg σ T zc.ofLp.2 zRef) Set.univ yStar :=
    (eq_mspACMYStep_iff_isMinOn hf hg hSg hST hσ hzRef).mp rfl
  have hx_top : mspACMXObj f g K Sf Sg σ S zc.ofLp.1 zRef xStar ≠ ⊤ := by
    rw [mspACMXObj_eq_mul_compositeProxObj hfp hgp K Sf Sg hσ S zc.ofLp.1 hzRef]
    exact (EReal.mul_ne_top (σ : EReal) _).2
      ⟨.inl (EReal.coe_ne_bot _),
       .inl (EReal.coe_pos.mpr hσ).le,
       .inl (EReal.coe_ne_top _),
       .inr (EReal.add_ne_top (mspACMXStep_ne_top hf hSf hST hσ _ _) (EReal.coe_ne_top _))⟩
  have hy_top : mspACMYObj f g K Sf Sg σ T zc.ofLp.2 zRef yStar ≠ ⊤ := by
    rw [mspACMYObj_eq_mul_compositeProxObj hfp hgp K Sf Sg hσ T zc.ofLp.2 hzRef]
    exact (EReal.mul_ne_top (σ : EReal) _).2
      ⟨.inl (EReal.coe_ne_bot _),
       .inl (EReal.coe_pos.mpr hσ).le,
       .inl (EReal.coe_ne_top _),
       .inr (EReal.add_ne_top (mspACMYStep_ne_top hg hSg hST hσ _ _) (EReal.coe_ne_top _))⟩
  have hcancel_right : ∀ {a b c : EReal}, c ≠ ⊥ → c ≠ ⊤ → a + c ≤ b + c → a ≤ b := by
    intro a b c hc_bot hc_top hle
    have hc : c = ((c.toReal : ℝ) : EReal) := (EReal.coe_toReal hc_top hc_bot).symm
    rcases eq_or_ne b ⊤ with rfl | hb_top
    · exact le_top
    · rcases eq_or_ne b ⊥ with rfl | hb_bot
      · rw [hc, EReal.bot_add] at hle
        rcases eq_or_ne a ⊥ with rfl | ha_bot
        · exact le_rfl
        · rcases eq_or_ne a ⊤ with rfl | ha_top
          · rw [EReal.top_add_coe] at hle; exact absurd hle (by simp)
          · have ha : a = ((a.toReal : ℝ) : EReal) := (EReal.coe_toReal ha_top ha_bot).symm
            rw [ha, ← EReal.coe_add] at hle
            exact absurd hle (by simp)
      · have hb : b = ((b.toReal : ℝ) : EReal) := (EReal.coe_toReal hb_top hb_bot).symm
        rcases eq_or_ne a ⊥ with rfl | ha_bot
        · exact bot_le
        · rcases eq_or_ne a ⊤ with rfl | ha_top
          · rw [hc, hb, EReal.top_add_coe, ← EReal.coe_add] at hle
            exact absurd hle (by simp)
          · have ha : a = ((a.toReal : ℝ) : EReal) := (EReal.coe_toReal ha_top ha_bot).symm
            rw [ha, hb, hc, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
            rw [ha, hb, EReal.coe_le_coe_iff]
            linarith
  constructor
  · rintro rfl z _
    have hx_le : mspACMXObj f g K Sf Sg σ S zc.ofLp.1 zRef xStar ≤
        mspACMXObj f g K Sf Sg σ S zc.ofLp.1 zRef z.ofLp.1 := hx_min (mem_univ z.ofLp.1)
    have hy_le : mspACMYObj f g K Sf Sg σ T zc.ofLp.2 zRef yStar ≤
        mspACMYObj f g K Sf Sg σ T zc.ofLp.2 zRef z.ofLp.2 := hy_min (mem_univ z.ofLp.2)
    exact add_le_add hx_le hy_le
  · intro hmin
    have h1 : IsMinOn (mspACMXObj f g K Sf Sg σ S zc.ofLp.1 zRef) Set.univ z_plus.ofLp.1 :=
      fun x _ ↦ by
        have hy_le : mspACMYObj f g K Sf Sg σ T zc.ofLp.2 zRef yStar ≤
            mspACMYObj f g K Sf Sg σ T zc.ofLp.2 zRef z_plus.ofLp.2 :=
          hy_min (mem_univ z_plus.ofLp.2)
        have hle := (hmin (mem_univ (WithLp.toLp 2 (x, yStar)))).trans' (add_le_add_right hy_le _)
        dsimp only [mspACMJointObj_apply, WithLp.ofLp_toLp] at hle
        exact hcancel_right (hy_bot yStar) hy_top hle
    have h2 : IsMinOn (mspACMYObj f g K Sf Sg σ T zc.ofLp.2 zRef) Set.univ z_plus.ofLp.2 :=
      fun y _ ↦ by
        have hx_le : mspACMXObj f g K Sf Sg σ S zc.ofLp.1 zRef xStar ≤
            mspACMXObj f g K Sf Sg σ S zc.ofLp.1 zRef z_plus.ofLp.1 :=
          hx_min (mem_univ z_plus.ofLp.1)
        have hle := (hmin (mem_univ (WithLp.toLp 2 (xStar, y)))).trans' (add_le_add_left hx_le _)
        dsimp only [mspACMJointObj_apply, WithLp.ofLp_toLp] at hle
        rw [add_comm (mspACMXObj f g K Sf Sg σ S zc.ofLp.1 zRef xStar) _,
          add_comm (mspACMXObj f g K Sf Sg σ S zc.ofLp.1 zRef xStar) _] at hle
        exact hcancel_right (hx_bot xStar) hx_top hle
    exact WithLp.ofLp_injective 2 <| Prod.ext
      ((eq_mspACMXStep_iff_isMinOn hf hg hSf hST hσ hzRef).mpr h1)
      ((eq_mspACMYStep_iff_isMinOn hf hg hSg hST hσ hzRef).mpr h2)

/-- Unique global minimizer existence for `mspACMJointObj` (`\label{key-o}`). -/
theorem existsUnique_isMinOn_mspACMJointObj (zc : WithLp 2 (X × Y))
    {zRef : WithLp 2 (X × Y)} (hzRef : zRef ∈ effDomProd f g) :
    ∃! z_plus : WithLp 2 (X × Y),
      IsMinOn (mspACMJointObj f g K Sf Sg σ S T zc zRef) Set.univ z_plus := by
  refine ⟨WithLp.toLp 2 (mspACMXStep f g K Sf σ S zc.ofLp.1 zRef,
      mspACMYStep f g K Sg σ T zc.ofLp.2 zRef),
    (eq_pair_mspACMStep_iff_isMinOn_jointObj hf hg hSf hSg hST hσ zc hzRef _).mp rfl,
    fun z hz ↦ (eq_pair_mspACMStep_iff_isMinOn_jointObj hf hg hSf hSg hST hσ zc hzRef z).mpr hz⟩

/-- Joint product characterization `\label{key-o}` for `z^{k+1/2} = mspACMHalfIter ... k`. -/
theorem eq_mspACMHalfIter_iff_isMinOn_jointObj {z0 : WithLp 2 (X × Y)}
    (hz0 : z0 ∈ effDomProd f g) (k : ℕ) (z : WithLp 2 (X × Y)) :
    z = mspACMHalfIter f g K Sf Sg σ S T z0 k ↔
      IsMinOn (mspACMJointObj f g K Sf Sg σ S T
        (mspACMIter f g K Sf Sg σ S T z0 k) (mspACMIter f g K Sf Sg σ S T z0 k)) Set.univ z :=
  eq_pair_mspACMStep_iff_isMinOn_jointObj hf hg hSf hSg hST hσ _
    (mspACMIter_mem_effDomProd hf hg hSf hSg hST hσ hz0 k) z

/-- Joint product characterization `\label{key-o}` for `z^{k+1} = mspACMIter ... (k + 1)`. -/
theorem eq_mspACMIter_succ_iff_isMinOn_jointObj (z0 : WithLp 2 (X × Y)) (k : ℕ)
    (z : WithLp 2 (X × Y)) :
    z = mspACMIter f g K Sf Sg σ S T z0 (k + 1) ↔
      IsMinOn (mspACMJointObj f g K Sf Sg σ S T
        (mspACMIter f g K Sf Sg σ S T z0 k) (mspACMHalfIter f g K Sf Sg σ S T z0 k)) Set.univ z :=
  eq_pair_mspACMStep_iff_isMinOn_jointObj hf hg hSf hSg hST hσ _
    (mspACMHalfIter_mem_effDomProd hf hg hSf hSg hST hσ z0 k) z

/-- General joint strong quadratic descent inequality for the `(mspACMXStep, mspACMYStep)` update:
for any center `zc`, reference `zRef`, and test point `z ∈ effDomProd f g`,
`(1 / 2) ‖z_plus - zc‖²_Θ + σ Φ̂_L(z_plus, zRef; zRef) ≤ (1 / 2) ‖z - zc‖²_Θ +
σ Φ̂_L(z, zRef; zRef) - (1 / 2) ‖z - z_plus‖²_{Θ + σ Σ̂}`. -/
theorem mspACMStep_joint_descent (zc zRef : WithLp 2 (X × Y)) {z : WithLp 2 (X × Y)}
    (hz : z ∈ effDomProd f g) :
    let z_plus := WithLp.toLp 2 (mspACMXStep f g K Sf σ S zc.ofLp.1 zRef,
      mspACMYStep f g K Sg σ T zc.ofLp.2 zRef)
    (1 / 2 : ℝ) * opQuadForm (MonotoneOperator.prodMetricOp S T) (z_plus - zc) +
        σ * majorizedDiffL f g K Sf Sg z_plus zRef zRef ≤
      (1 / 2 : ℝ) * opQuadForm (MonotoneOperator.prodMetricOp S T) (z - zc) +
        σ * majorizedDiffL f g K Sf Sg z zRef zRef -
        (1 / 2 : ℝ) * opQuadForm
          (MonotoneOperator.prodMetricOp S T + σ • MonotoneOperator.prodMetricOp Sf Sg)
          (z - z_plus) := by
  intro z_plus
  have hx := linearQuadProxMin_toReal_ineq hf hSf.isSymmetric
    (hST.isPositive_left.smul_of_nonneg (inv_nonneg.mpr hσ.le))
    (hST.isPosDefOp_inv_smul_add_left hSf hσ)
    (K zRef - (g zRef.ofLp.2).toReal) (pgradX K zRef) zRef.ofLp.1 zc.ofLp.1 hz.1
  have hy := linearQuadProxMin_toReal_ineq hg hSg.isSymmetric
    (hST.isPositive_right.smul_of_nonneg (inv_nonneg.mpr hσ.le))
    (hST.isPosDefOp_inv_smul_add_right hSg hσ)
    (-(f zRef.ofLp.1).toReal - K zRef) (-pgradY K zRef) zRef.ofLp.2 zc.ofLp.2 hz.2
  rw [← mspACMXStep_def] at hx; rw [← mspACMYStep_def] at hy
  have hx' := mul_le_mul_of_nonneg_left hx hσ.le
  have hy' := mul_le_mul_of_nonneg_left hy hσ.le
  have hsum := add_le_add hx' hy'
  have hquad_zp : opQuadForm (MonotoneOperator.prodMetricOp S T) (z_plus - zc) =
      σ * opQuadForm (σ⁻¹ • S) (z_plus.ofLp.1 - zc.ofLp.1) +
        σ * opQuadForm (σ⁻¹ • T) (z_plus.ofLp.2 - zc.ofLp.2) := by
    rw [opQuadForm_prodMetricOp, opQuadForm_smul_left, opQuadForm_smul_left,
      mul_inv_cancel_left₀ hσ.ne', mul_inv_cancel_left₀ hσ.ne']
    rfl
  have hquad_z : opQuadForm (MonotoneOperator.prodMetricOp S T) (z - zc) =
      σ * opQuadForm (σ⁻¹ • S) (z.ofLp.1 - zc.ofLp.1) +
        σ * opQuadForm (σ⁻¹ • T) (z.ofLp.2 - zc.ofLp.2) := by
    rw [opQuadForm_prodMetricOp, opQuadForm_smul_left, opQuadForm_smul_left,
      mul_inv_cancel_left₀ hσ.ne', mul_inv_cancel_left₀ hσ.ne']
    rfl
  have hquad_diff : opQuadForm
        (MonotoneOperator.prodMetricOp S T + σ • MonotoneOperator.prodMetricOp Sf Sg)
        (z - z_plus) =
      σ * opQuadForm (σ⁻¹ • S + Sf) (z.ofLp.1 - z_plus.ofLp.1) +
        σ * opQuadForm (σ⁻¹ • T + Sg) (z.ofLp.2 - z_plus.ofLp.2) := by
    rw [opQuadForm_add_left, opQuadForm_smul_left, opQuadForm_prodMetricOp, opQuadForm_prodMetricOp,
      opQuadForm_add_left, opQuadForm_add_left, opQuadForm_smul_left, opQuadForm_smul_left]
    dsimp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    field_simp [hσ.ne']
    ring
  have hphi (w : WithLp 2 (X × Y)) :
      majorizedDiffL f g K Sf Sg w zRef zRef =
        ((f w.ofLp.1).toReal + linearQuadFun (K zRef - (g zRef.ofLp.2).toReal)
            (pgradX K zRef) Sf zRef.ofLp.1 w.ofLp.1) +
          ((g w.ofLp.2).toReal + linearQuadFun (-(f zRef.ofLp.1).toReal - K zRef)
            (-pgradY K zRef) Sg zRef.ofLp.2 w.ofLp.2) := by
    rw [majorizedDiffL_def, majorizedK_def, majorizedK_def, linearQuadFun_apply,
      linearQuadFun_apply, inner_pgradX, inner_neg_left, inner_pgradY, opQuadForm_apply,
      opQuadForm_apply]
    dsimp only [WithLp.ofLp_toLp]
    simp only [sub_self, map_zero, inner_zero_right]
    ring
  rw [hquad_zp, hquad_z, hquad_diff, hphi z_plus, hphi z]
  dsimp only [z_plus, WithLp.ofLp_toLp] at hsum ⊢
  linarith

/-- Corrector full-step quadratic descent inequality (`\label{a1}`, with curvature
`Θ + σ • Σ̂`). -/
theorem mspACM_fullStep_descent (z0 : WithLp 2 (X × Y)) (k : ℕ) {z : WithLp 2 (X × Y)}
    (hz : z ∈ effDomProd f g) :
    let zk := mspACMIter f g K Sf Sg σ S T z0 k
    let zh := mspACMHalfIter f g K Sf Sg σ S T z0 k
    let zn := mspACMIter f g K Sf Sg σ S T z0 (k + 1)
    (1 / 2 : ℝ) * opQuadForm (MonotoneOperator.prodMetricOp S T) (zn - zk) +
        σ * majorizedDiffL f g K Sf Sg zn zh zh ≤
      (1 / 2 : ℝ) * opQuadForm (MonotoneOperator.prodMetricOp S T) (z - zk) +
        σ * majorizedDiffL f g K Sf Sg z zh zh -
        (1 / 2 : ℝ) * opQuadForm
          (MonotoneOperator.prodMetricOp S T + σ • MonotoneOperator.prodMetricOp Sf Sg)
          (z - zn) :=
  mspACMStep_joint_descent hf hg hSf hSg hST hσ _ _ hz

/-- Predictor half-step quadratic descent inequality (`\label{a2}`, with curvature
`Θ + σ • Σ̂`). -/
theorem mspACM_halfStep_descent (z0 : WithLp 2 (X × Y)) (k : ℕ) {z : WithLp 2 (X × Y)}
    (hz : z ∈ effDomProd f g) :
    let zk := mspACMIter f g K Sf Sg σ S T z0 k
    let zh := mspACMHalfIter f g K Sf Sg σ S T z0 k
    (1 / 2 : ℝ) * opQuadForm (MonotoneOperator.prodMetricOp S T) (zh - zk) +
        σ * majorizedDiffL f g K Sf Sg zh zk zk ≤
      (1 / 2 : ℝ) * opQuadForm (MonotoneOperator.prodMetricOp S T) (z - zk) +
        σ * majorizedDiffL f g K Sf Sg z zk zk -
        (1 / 2 : ℝ) * opQuadForm
          (MonotoneOperator.prodMetricOp S T + σ • MonotoneOperator.prodMetricOp Sf Sg)
          (z - zh) :=
  mspACMStep_joint_descent hf hg hSf hSg hST hσ _ _ hz

/-- Quadratic predictor-corrector step-difference inequality (`\label{a3}`, with curvature
`Θ + σ • Σ̂`). -/
theorem opQuadForm_mspACMIter_succ_sub_half_le {O : Set (WithLp 2 (X × Y))} {η₀ : ℝ}
    (hLip : HasLipschitzFDerivOn f g O K η₀) {z0 : WithLp 2 (X × Y)}
    (hz0 : z0 ∈ effDomProd f g) (k : ℕ) :
    let zk := mspACMIter f g K Sf Sg σ S T z0 k
    let zh := mspACMHalfIter f g K Sf Sg σ S T z0 k
    let zn := mspACMIter f g K Sf Sg σ S T z0 (k + 1)
    opQuadForm (MonotoneOperator.prodMetricOp S T + σ • MonotoneOperator.prodMetricOp Sf Sg)
        (zn - zh) ≤
      σ * majorizedLipConst Sf Sg η₀ * ‖zh - zk‖ * ‖zn - zh‖ := by
  intro zk zh zn
  have h1 := mspACM_fullStep_descent hf hg hSf hSg hST hσ (K := K) z0 k
    (z := mspACMHalfIter f g K Sf Sg σ S T z0 k)
    (mspACMHalfIter_mem_effDomProd hf hg hSf hSg hST hσ z0 k)
  have h2 := mspACM_halfStep_descent hf hg hSf hSg hST hσ (K := K) z0 k
    (z := mspACMIter f g K Sf Sg σ S T z0 (k + 1))
    (mspACMIter_mem_effDomProd hf hg hSf hSg hST hσ hz0 (k + 1))
  dsimp only at h1 h2
  rw [show zh - zn = -(zn - zh) by abel, opQuadForm_neg_right, majorizedDiffL_self, mul_zero,
    add_zero] at h1
  have hsum : opQuadForm
        (MonotoneOperator.prodMetricOp S T + σ • MonotoneOperator.prodMetricOp Sf Sg)
        (zn - zh) ≤
      σ * ((majorizedDiffL f g K Sf Sg zn zk zk - majorizedDiffL f g K Sf Sg zh zk zk) -
        (majorizedDiffL f g K Sf Sg zn zh zh - majorizedDiffL f g K Sf Sg zh zh zh)) := by
    rw [majorizedDiffL_self]; linarith
  have h3 := norm_majorizedDiffL_three_point_le (K := K) hSf.isSymmetric hSg.isSymmetric hLip
    (mspACMIter_mem_effDomProd hf hg hSf hSg hST hσ (K := K) hz0 k)
    (mspACMHalfIter_mem_effDomProd hf hg hSf hSg hST hσ (K := K) z0 k) zn
  rw [Real.norm_eq_abs] at h3
  have h3' := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h3) hσ.le
  linarith

/-- Predictor-corrector weighted-norm step bound (Proposition 3.3, `\label{relationB}`,
`\label{eq:relation-z}`, with subproblem curvature operator `Θ + σ • Σ̂`). -/
theorem metricNorm_mspACMIter_succ_sub_half_le [Nontrivial (WithLp 2 (X × Y))]
    {O : Set (WithLp 2 (X × Y))} {η₀ : ℝ}
    (hLip : HasLipschitzFDerivOn f g O K η₀)
    {z0 : WithLp 2 (X × Y)} (hz0 : z0 ∈ effDomProd f g) (k : ℕ) :
    let M := MonotoneOperator.prodMetricOp S T + σ • MonotoneOperator.prodMetricOp Sf Sg
    let zk := mspACMIter f g K Sf Sg σ S T z0 k
    let zh := mspACMHalfIter f g K Sf Sg σ S T z0 k
    let zn := mspACMIter f g K Sf Sg σ S T z0 (k + 1)
    MonotoneOperator.metricNorm M (zn - zh) ≤
      (σ * majorizedLipConst Sf Sg η₀ / rayleighMin M) *
        MonotoneOperator.metricNorm M (zh - zk) := by
  intro M zk zh zn
  have hM : IsPosDefOp M := hST.isPosDefOp_prodMetricOp_add_smul hSf hSg hσ
  have hray : 0 < rayleighMin M := hM.rayleighMin_pos
  have hη : 0 ≤ σ * majorizedLipConst Sf Sg η₀ :=
    mul_nonneg hσ.le (add_nonneg (norm_nonneg _) hLip.pos.le)
  rcases eq_or_ne (zn - zh) 0 with h0 | hne
  · rw [h0, MonotoneOperator.metricNorm_zero]
    exact mul_nonneg (div_nonneg hη hray.le) (MonotoneOperator.metricNorm_nonneg M _)
  · have hquad := opQuadForm_mspACMIter_succ_sub_half_le hf hg hSf hSg hST hσ hLip hz0 k
    change opQuadForm M (zn - zh) ≤ σ * majorizedLipConst Sf Sg η₀ * ‖zh - zk‖ * ‖zn - zh‖ at hquad
    rw [← metricNorm_sq_eq_opQuadForm hM.isPositive] at hquad
    have hlow₁ := hM.sqrt_rayleighMin_mul_norm_le_metricNorm (zn - zh)
    have hlow₂ := hM.sqrt_rayleighMin_mul_norm_le_metricNorm (zh - zk)
    have hsqrt_pos : 0 < Real.sqrt (rayleighMin M) := Real.sqrt_pos.mpr hray
    have hmn_pos : 0 < MonotoneOperator.metricNorm M (zn - zh) :=
      (mul_pos hsqrt_pos (norm_pos_iff.mpr hne)).trans_le hlow₁
    have hprod_le : Real.sqrt (rayleighMin M) * ‖zh - zk‖ *
        (Real.sqrt (rayleighMin M) * ‖zn - zh‖) ≤
        MonotoneOperator.metricNorm M (zh - zk) * MonotoneOperator.metricNorm M (zn - zh) :=
      mul_le_mul hlow₂ hlow₁ (by positivity) (MonotoneOperator.metricNorm_nonneg M _)
    have hprod_eq : Real.sqrt (rayleighMin M) * ‖zh - zk‖ *
        (Real.sqrt (rayleighMin M) * ‖zn - zh‖) =
        rayleighMin M * (‖zh - zk‖ * ‖zn - zh‖) := by
      calc Real.sqrt (rayleighMin M) * ‖zh - zk‖ * (Real.sqrt (rayleighMin M) * ‖zn - zh‖)
          = (Real.sqrt (rayleighMin M) * Real.sqrt (rayleighMin M)) *
              (‖zh - zk‖ * ‖zn - zh‖) := by ring
        _ = rayleighMin M * (‖zh - zk‖ * ‖zn - zh‖) := by rw [Real.mul_self_sqrt hray.le]
    rw [hprod_eq] at hprod_le
    have hscaled : rayleighMin M * MonotoneOperator.metricNorm M (zn - zh) ^ 2 ≤
        (σ * majorizedLipConst Sf Sg η₀) *
          (MonotoneOperator.metricNorm M (zh - zk) * MonotoneOperator.metricNorm M (zn - zh)) := by
      have hq' := mul_le_mul_of_nonneg_left hquad hray.le
      have hp' := mul_le_mul_of_nonneg_left hprod_le hη
      linarith
    have hdiv : rayleighMin M * MonotoneOperator.metricNorm M (zn - zh) ≤
        (σ * majorizedLipConst Sf Sg η₀) * MonotoneOperator.metricNorm M (zh - zk) := by
      nlinarith
    rwa [div_mul_eq_mul_div, le_div_iff₀' hray]
end SubproblemProperties

/-- Unit-step (`σ = 1`) specialization of Proposition 3.3 matching `\label{eq:relation-z}`
verbatim with `Θ + Σ̂`. -/
theorem metricNorm_mspACMIter_succ_sub_half_le_one [Nontrivial (WithLp 2 (X × Y))]
    {f : X → EReal} {g : Y → EReal} {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ}
    {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y} {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) (hLip : HasLipschitzFDerivOn f g O K η₀)
    (hST : IsSemiProximalPair Sf Sg S T) {z0 : WithLp 2 (X × Y)} (hz0 : z0 ∈ effDomProd f g)
    (k : ℕ) :
    let M := MonotoneOperator.prodMetricOp S T + MonotoneOperator.prodMetricOp Sf Sg
    let zk := mspACMIter f g K Sf Sg 1 S T z0 k
    let zh := mspACMHalfIter f g K Sf Sg 1 S T z0 k
    let zn := mspACMIter f g K Sf Sg 1 S T z0 (k + 1)
    MonotoneOperator.metricNorm M (zn - zh) ≤
      (majorizedLipConst Sf Sg η₀ / rayleighMin M) *
        MonotoneOperator.metricNorm M (zh - zk) := by
  simpa only [one_smul, one_mul] using
    metricNorm_mspACMIter_succ_sub_half_le hf hg hK.isPositive_left hK.isPositive_right hST
      zero_lt_one hLip hz0 k

/-! ### Smooth Unconstrained Update Formulas (`\label{key-o1}`) -/

section SmoothUpdates
private lemma zero_subdifferential_iff_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v x : H) :
    v ∈ TauCeti.subdifferential (innerₗ H) (0 : H → EReal) x ↔ v = 0 := by
  rw [TauCeti.mem_subdifferential_iff]
  simp only [Pi.zero_apply, ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top,
    zero_add, true_and, innerₗ_apply_apply]
  refine ⟨fun h ↦ ?_, fun hv x' ↦ by rw [hv, inner_zero_right]; exact le_rfl⟩
  have h1 := EReal.coe_le_coe_iff.mp (h (x + v))
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg ‖v‖)))

variable {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
  {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {σ : ℝ}
  (hSf : Sf.IsPositive) (hSg : Sg.IsPositive)
  (hST : IsSemiProximalPair Sf Sg S T) (hσ : 0 < σ)
include hSf hSg hST hσ

private lemma mspACMStep_zero_stationarity (zc zRef : WithLp 2 (X × Y)) :
    let zp := WithLp.toLp 2 (mspACMXStep (0 : X → EReal) (0 : Y → EReal) K Sf σ S zc.ofLp.1 zRef,
      mspACMYStep (0 : X → EReal) (0 : Y → EReal) K Sg σ T zc.ofLp.2 zRef)
    (σ • MonotoneOperator.prodMetricOp Sf Sg + MonotoneOperator.prodMetricOp S T) zp =
      -(σ • saddleGrad K zRef) + σ • MonotoneOperator.prodMetricOp Sf Sg zRef +
        MonotoneOperator.prodMetricOp S T zc := by
  intro zp
  have hf0 : VariationalAnalysis.InGamma0 (0 : X → EReal) := by
    simpa [VariationalAnalysis.charIndicator_univ] using
      (inGamma0_charIndicator_pair (X := X) (Y := Y) ⟨0, trivial⟩ isClosed_univ convex_univ
        ⟨0, trivial⟩ isClosed_univ convex_univ).1
  have hg0 : VariationalAnalysis.InGamma0 (0 : Y → EReal) := by
    simpa [VariationalAnalysis.charIndicator_univ] using
      (inGamma0_charIndicator_pair (X := X) (Y := Y) ⟨0, trivial⟩ isClosed_univ convex_univ
        ⟨0, trivial⟩ isClosed_univ convex_univ).2
  have hx := (mem_subdifferential_iff_eq_mspACMXStep hf0 hSf hST hσ (g := (0 : Y → EReal))
    (K := K) (xc := zc.ofLp.1) (zRef := zRef) (x_plus := zp.ofLp.1)).mpr rfl
  have hy := (mem_subdifferential_iff_eq_mspACMYStep hg0 hSg hST hσ (f := (0 : X → EReal))
    (K := K) (yc := zc.ofLp.2) (zRef := zRef) (y_plus := zp.ofLp.2)).mpr rfl
  rw [zero_subdifferential_iff_eq_zero, neg_eq_zero] at hx hy
  have hx' := congrArg (σ • ·) hx
  have hy' := congrArg (σ • ·) hy
  simp only [smul_add, smul_zero, smul_apply, map_sub, smul_sub, smul_smul,
    mul_inv_cancel₀ hσ.ne', one_smul] at hx' hy'
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · simp only [add_apply, smul_apply, MonotoneOperator.prodMetricOp_apply, WithLp.ofLp_add,
      WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.fst_add, Prod.fst_neg, Prod.smul_fst, saddleGrad_def]
    exact eq_of_sub_eq_zero (by rw [← hx']; module)
  · simp only [add_apply, smul_apply, MonotoneOperator.prodMetricOp_apply, WithLp.ofLp_add,
      WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.snd_add, Prod.snd_neg, Prod.smul_snd, saddleGrad_def]
    exact eq_of_sub_eq_zero (by rw [← hy']; module)

/-- Smooth unconstrained predictor half-step formula (`\label{key-o1}` first equation):
`z^{k+1/2} = -(σ • (σ • Σ̂ + Θ)⁻¹ (saddleGrad K zk)) + zk`. -/
theorem mspACMHalfStep_zero_eq (zk : WithLp 2 (X × Y)) :
    let hM : IsPosDefOp
      (σ • MonotoneOperator.prodMetricOp Sf Sg + MonotoneOperator.prodMetricOp S T) :=
      add_comm (MonotoneOperator.prodMetricOp S T) (σ • MonotoneOperator.prodMetricOp Sf Sg) ▸
        hST.isPosDefOp_prodMetricOp_add_smul hSf hSg hσ
    mspACMHalfStep (0 : X → EReal) (0 : Y → EReal) K Sf Sg σ S T zk =
      -(σ • hM.toContinuousLinearEquiv.symm (saddleGrad K zk)) + zk := by
  intro hM
  apply hM.toContinuousLinearEquiv.injective
  rw [map_add, map_neg, map_smul, hM.toContinuousLinearEquiv.apply_symm_apply,
    IsPosDefOp.toContinuousLinearEquiv_apply, IsPosDefOp.toContinuousLinearEquiv_apply,
    mspACMHalfStep_def, mspACMStep_zero_stationarity (K := K) hSf hSg hST hσ zk zk]
  simp only [add_apply, smul_apply]
  abel

/-- Smooth unconstrained corrector full-step formula (`\label{key-o1}` second equation, with exact
`-σ • saddleGrad K z^{k+1/2}` scaling):
`z^{k+1} = (σ • Σ̂ + Θ)⁻¹ (-(σ • saddleGrad K zh) + σ • Σ̂ zh + Θ zk)`. -/
theorem mspACMNextStep_zero_eq (zk : WithLp 2 (X × Y)) :
    let hM : IsPosDefOp
      (σ • MonotoneOperator.prodMetricOp Sf Sg + MonotoneOperator.prodMetricOp S T) :=
      add_comm (MonotoneOperator.prodMetricOp S T) (σ • MonotoneOperator.prodMetricOp Sf Sg) ▸
        hST.isPosDefOp_prodMetricOp_add_smul hSf hSg hσ
    let zh := mspACMHalfStep (0 : X → EReal) (0 : Y → EReal) K Sf Sg σ S T zk
    mspACMNextStep (0 : X → EReal) (0 : Y → EReal) K Sf Sg σ S T zk =
      hM.toContinuousLinearEquiv.symm
        (-(σ • saddleGrad K zh) + σ • MonotoneOperator.prodMetricOp Sf Sg zh +
          MonotoneOperator.prodMetricOp S T zk) := by
  intro hM zh
  apply hM.toContinuousLinearEquiv.injective
  rw [hM.toContinuousLinearEquiv.apply_symm_apply, IsPosDefOp.toContinuousLinearEquiv_apply,
    mspACMNextStep_def, mspACMStep_zero_stationarity (K := K) hSf hSg hST hσ zk zh]
end SmoothUpdates

/-- Unit-step (`σ = 1`) specialization of `mspACMNextStep_zero_eq` matching `\label{key-o1}` and
Section 5.1's choice `σ = 1` verbatim. -/
theorem mspACMNextStep_zero_eq_one {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} (hSf : Sf.IsPositive) (hSg : Sg.IsPositive)
    (hST : IsSemiProximalPair Sf Sg S T) (zk : WithLp 2 (X × Y)) :
    let hM : IsPosDefOp
      (MonotoneOperator.prodMetricOp Sf Sg + MonotoneOperator.prodMetricOp S T) :=
      add_comm (MonotoneOperator.prodMetricOp S T) (MonotoneOperator.prodMetricOp Sf Sg) ▸
        by simpa only [one_smul] using hST.isPosDefOp_prodMetricOp_add_smul hSf hSg zero_lt_one
    let zh := mspACMHalfStep (0 : X → EReal) (0 : Y → EReal) K Sf Sg 1 S T zk
    mspACMNextStep (0 : X → EReal) (0 : Y → EReal) K Sf Sg 1 S T zk =
      hM.toContinuousLinearEquiv.symm
        (-saddleGrad K zh + MonotoneOperator.prodMetricOp Sf Sg zh +
          MonotoneOperator.prodMetricOp S T zk) := by
  intro hM zh
  apply hM.toContinuousLinearEquiv.injective
  rw [hM.toContinuousLinearEquiv.apply_symm_apply, IsPosDefOp.toContinuousLinearEquiv_apply,
    mspACMNextStep_def]
  have h := mspACMStep_zero_stationarity (K := K) hSf hSg hST zero_lt_one zk zh
  simpa only [one_smul] using h

end FiniteDimMspACM

/-! ### Counterexamples to Unscaled `\sigma \ne 1` Formulas -/

section Counterexamples

/-- Counterexample to the unscaled `Θ + Σ̂` bound in Proposition 3.3 (`\label{relationB}`,
`\label{eq:relation-z}`) when `σ ≠ 1`: on `ℝ ×_2 ℝ` with `f = 0`, `g = 0`,
`K(x, y) = (1 / 2) x^2 + x y - (1 / 2) y^2`, `Sf = Sg = id`, `S = T = 0`, `η₀ = 4`, and
`σ = 1 / 10`, all hypotheses of Proposition 3.3 hold while the unscaled `Θ + Σ̂` inequality fails at
`z0 = (1, 0)` (`k = 0`). -/
theorem not_metricNorm_mspACMIter_succ_sub_half_le_unscaled :
    ∃ (K : WithLp 2 (ℝ × ℝ) → ℝ) (Sf Sg S T : ℝ →L[ℝ] ℝ) (η₀ σ : ℝ) (z0 : WithLp 2 (ℝ × ℝ)),
      IsMajorizedConvexConcaveOn (0 : ℝ → EReal) (0 : ℝ → EReal) Set.univ K Sf Sg ∧
      HasLipschitzFDerivOn (0 : ℝ → EReal) (0 : ℝ → EReal) Set.univ K η₀ ∧
      IsSemiProximalPair Sf Sg S T ∧ 0 < σ ∧ z0 ∈ effDomProd (0 : ℝ → EReal) (0 : ℝ → EReal) ∧
      (let M_unscaled := MonotoneOperator.prodMetricOp S T + MonotoneOperator.prodMetricOp Sf Sg
       let zh := mspACMHalfIter (0 : ℝ → EReal) (0 : ℝ → EReal) K Sf Sg σ S T z0 0
       let zn := mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) K Sf Sg σ S T z0 1
       ¬ (MonotoneOperator.metricNorm M_unscaled (zn - zh) ≤
          (σ * majorizedLipConst Sf Sg η₀ / rayleighMin M_unscaled) *
            MonotoneOperator.metricNorm M_unscaled (zh - z0))) := by
  let idR : ℝ →L[ℝ] ℝ := .id ℝ ℝ
  let K : WithLp 2 (ℝ × ℝ) → ℝ := quadBilinearCoupling idR idR idR 0 0
  let z0 : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
  have hid_pd : IsPosDefOp idR := isPosDefOp_id
  have hid_pos : idR.IsPositive := hid_pd.isPositive
  have hK : IsMajorizedConvexConcaveOn (0 : ℝ → EReal) (0 : ℝ → EReal) Set.univ K idR idR :=
    isMajorizedConvexConcaveOn_quadBilinearCoupling 0 0 hid_pos hid_pos idR 0 0
  have hLip : HasLipschitzFDerivOn (0 : ℝ → EReal) (0 : ℝ → EReal) Set.univ K 4 := by
    refine hasLipschitzFDerivOn_quadBilinearCoupling 0 0 hid_pos.isSymmetric hid_pos.isSymmetric
      idR 0 0 (by norm_num) ?_
    have h1 : ‖idR‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  have hST : IsSemiProximalPair idR idR 0 0 :=
    ⟨ContinuousLinearMap.isPositive_zero, ContinuousLinearMap.isPositive_zero,
      by simpa using hid_pd, by simpa using hid_pd⟩
  refine ⟨K, idR, idR, 0, 0, 4, (1 / 10 : ℝ), z0, hK, hLip, hST, by norm_num,
    ⟨EReal.zero_ne_top, EReal.zero_ne_top⟩, ?_⟩
  set M_unscaled := MonotoneOperator.prodMetricOp (0 : ℝ →L[ℝ] ℝ) 0 +
    MonotoneOperator.prodMetricOp idR idR
  have hM_eq : M_unscaled = .id ℝ (WithLp 2 (ℝ × ℝ)) := by
    ext w; apply WithLp.ofLp_injective 2
    simp [M_unscaled, idR, MonotoneOperator.prodMetricOp_apply]; rfl
  let hM : IsPosDefOp
    ((1 / 10 : ℝ) • MonotoneOperator.prodMetricOp idR idR +
      MonotoneOperator.prodMetricOp (0 : ℝ →L[ℝ] ℝ) 0) :=
    add_comm (MonotoneOperator.prodMetricOp (0 : ℝ →L[ℝ] ℝ) 0)
      ((1 / 10 : ℝ) • MonotoneOperator.prodMetricOp idR idR) ▸
      hST.isPosDefOp_prodMetricOp_add_smul hid_pos hid_pos (by norm_num)
  have hzh : mspACMHalfIter (0 : ℝ → EReal) (0 : ℝ → EReal) K idR idR (1 / 10) 0 0 z0 0 =
      WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) := by
    rw [mspACMHalfIter_def, mspACMIter_zero, mspACMHalfStep_zero_eq hid_pos hid_pos hST
      (by norm_num)]
    apply hM.toContinuousLinearEquiv.injective
    rw [map_add, map_neg, map_smul, hM.toContinuousLinearEquiv.apply_symm_apply,
      IsPosDefOp.toContinuousLinearEquiv_apply, IsPosDefOp.toContinuousLinearEquiv_apply]
    apply WithLp.ofLp_injective 2
    rw [saddleGrad_def]
    simp only [K, idR, z0, pgradX_quadBilinearCoupling hid_pos.isSymmetric hid_pos.isSymmetric,
      pgradY_quadBilinearCoupling hid_pos.isSymmetric hid_pos.isSymmetric,
      ContinuousLinearMap.adjoint_id, MonotoneOperator.prodMetricOp_apply,
      add_apply, smul_apply, zero_apply,
      ContinuousLinearMap.id_apply, WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul]
    ext <;> norm_num
  have hzn : mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) K idR idR (1 / 10) 0 0 z0 1 =
      WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ)) := by
    rw [mspACMIter_succ, mspACMIter_zero, mspACMNextStep_zero_eq hid_pos hid_pos hST (by norm_num)]
    apply hM.toContinuousLinearEquiv.injective
    rw [hM.toContinuousLinearEquiv.apply_symm_apply, IsPosDefOp.toContinuousLinearEquiv_apply]
    change _ = (1 / 10 : ℝ) • MonotoneOperator.prodMetricOp idR idR _ + _
    have hzh' : mspACMHalfStep (0 : ℝ → EReal) (0 : ℝ → EReal) K idR idR (1 / 10) 0 0 z0 =
        WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) := hzh
    rw [hzh', saddleGrad_def]
    apply WithLp.ofLp_injective 2
    simp only [K, idR, z0, pgradX_quadBilinearCoupling hid_pos.isSymmetric hid_pos.isSymmetric,
      pgradY_quadBilinearCoupling hid_pos.isSymmetric hid_pos.isSymmetric,
      ContinuousLinearMap.adjoint_id, MonotoneOperator.prodMetricOp_apply,
      zero_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul]
    ext <;> norm_num
  dsimp only
  intro hbad
  rw [hzh, hzn, hM_eq] at hbad
  have hmn1 : MonotoneOperator.metricNorm (.id ℝ (WithLp 2 (ℝ × ℝ)))
      (WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ)) - WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) = Real.sqrt 2 := by
    rw [MonotoneOperator.metricNorm_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
      WithLp.prod_norm_sq_eq_of_L2]
    norm_num
  have hmn2 : MonotoneOperator.metricNorm (.id ℝ (WithLp 2 (ℝ × ℝ)))
      (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) - z0) = Real.sqrt 2 := by
    rw [MonotoneOperator.metricNorm_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [z0]; norm_num
  have hray : 1 ≤ rayleighMin (.id ℝ (WithLp 2 (ℝ × ℝ))) := by
    refine le_csInf ⟨1, z0, ?_, ?_⟩ ?_
    · intro hz0_eq
      have : (1 : ℝ) = 0 := congrArg (fun w : WithLp 2 (ℝ × ℝ) ↦ w.ofLp.1) hz0_eq
      norm_num at this
    · dsimp only
      rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, div_self]
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [z0]
    · rintro _ ⟨w, hw, rfl⟩
      change w ≠ 0 at hw
      dsimp only
      rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
        div_self (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne']
  have hlip_le : majorizedLipConst idR idR 4 ≤ 5 := by
    rw [majorizedLipConst_def]
    have hnorm : ‖MonotoneOperator.prodMetricOp idR idR‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        have hw : MonotoneOperator.prodMetricOp idR idR w = w := by
          apply WithLp.ofLp_injective 2; simp [idR, MonotoneOperator.prodMetricOp_apply]; rfl
        rw [hw, one_mul]
    linarith
  rw [hmn1, hmn2] at hbad
  have hfrac : (1 / 10 : ℝ) * majorizedLipConst idR idR 4 /
      rayleighMin (.id ℝ (WithLp 2 (ℝ × ℝ))) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hfrac hsqrt2_pos.le]

/-- Counterexample to omitting `σ` before `-saddleGrad K zh` in the smooth full-step formula
`\label{key-o1}` when `σ ≠ 1`: for `K(x, y) = x y`, `Sf = Sg = 0`, `S = T = id`, `σ = 1 / 2`, and
`zk = (1, 0)`, the actual `mspACMNextStep` differs from the unscaled expression. -/
theorem not_mspACMNextStep_zero_eq_unscaled :
    ∃ (K : WithLp 2 (ℝ × ℝ) → ℝ) (Sf Sg S T : ℝ →L[ℝ] ℝ) (η₀ σ : ℝ) (zk : WithLp 2 (ℝ × ℝ))
      (hST : IsSemiProximalPair Sf Sg S T) (hSf : Sf.IsPositive) (hSg : Sg.IsPositive)
      (hσ : 0 < σ),
      IsMajorizedConvexConcaveOn (0 : ℝ → EReal) (0 : ℝ → EReal) Set.univ K Sf Sg ∧
      HasLipschitzFDerivOn (0 : ℝ → EReal) (0 : ℝ → EReal) Set.univ K η₀ ∧
      zk ∈ effDomProd (0 : ℝ → EReal) (0 : ℝ → EReal) ∧
      (let hM : IsPosDefOp
        (σ • MonotoneOperator.prodMetricOp Sf Sg + MonotoneOperator.prodMetricOp S T) :=
        add_comm (MonotoneOperator.prodMetricOp S T) (σ • MonotoneOperator.prodMetricOp Sf Sg) ▸
          hST.isPosDefOp_prodMetricOp_add_smul hSf hSg hσ
       let zh := mspACMHalfStep (0 : ℝ → EReal) (0 : ℝ → EReal) K Sf Sg σ S T zk
       mspACMNextStep (0 : ℝ → EReal) (0 : ℝ → EReal) K Sf Sg σ S T zk ≠
         hM.toContinuousLinearEquiv.symm
           (-saddleGrad K zh + σ • MonotoneOperator.prodMetricOp Sf Sg zh +
             MonotoneOperator.prodMetricOp S T zk)) := by
  let idR : ℝ →L[ℝ] ℝ := .id ℝ ℝ
  let K : WithLp 2 (ℝ × ℝ) → ℝ := quadBilinearCoupling 0 0 idR 0 0
  let zk : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
  have hz0 : (0 : ℝ →L[ℝ] ℝ).IsPositive := ContinuousLinearMap.isPositive_zero
  have hid_pd : IsPosDefOp idR := isPosDefOp_id
  have hK_bil : K = bilinearCoupling idR :=
    funext fun w ↦ by simp [K, idR, quadBilinearCoupling_apply, bilinearCoupling_apply]
  have hK : IsMajorizedConvexConcaveOn (0 : ℝ → EReal) (0 : ℝ → EReal) Set.univ K 0 0 :=
    hK_bil ▸ isMajorizedConvexConcaveOn_bilinearCoupling 0 0 idR
  have hLip : HasLipschitzFDerivOn (0 : ℝ → EReal) (0 : ℝ → EReal) Set.univ K 1 :=
    hK_bil ▸ hasLipschitzFDerivOn_bilinearCoupling 0 0 idR zero_lt_one
      ContinuousLinearMap.norm_id_le
  have hST : IsSemiProximalPair (0 : ℝ →L[ℝ] ℝ) 0 idR idR :=
    ⟨hid_pd.isPositive, hid_pd.isPositive, by simpa using hid_pd, by simpa using hid_pd⟩
  refine ⟨K, 0, 0, idR, idR, 1, (1 / 2 : ℝ), zk, hST, hz0, hz0, by norm_num,
    hK, hLip, ⟨EReal.zero_ne_top, EReal.zero_ne_top⟩, ?_⟩
  dsimp only
  intro hEq
  rw [mspACMNextStep_zero_eq hz0 hz0 hST (by norm_num) zk] at hEq
  let hM : IsPosDefOp
    ((1 / 2 : ℝ) • MonotoneOperator.prodMetricOp (0 : ℝ →L[ℝ] ℝ) 0 +
      MonotoneOperator.prodMetricOp idR idR) :=
    add_comm (MonotoneOperator.prodMetricOp idR idR)
      ((1 / 2 : ℝ) • MonotoneOperator.prodMetricOp (0 : ℝ →L[ℝ] ℝ) 0) ▸
      hST.isPosDefOp_prodMetricOp_add_smul hz0 hz0 (by norm_num)
  have hinj := hM.toContinuousLinearEquiv.symm.injective hEq
  set zh := mspACMHalfStep (0 : ℝ → EReal) (0 : ℝ → EReal) K 0 0 (1 / 2) idR idR zk
  have hzh : zh = WithLp.toLp 2 ((1 : ℝ), (1 / 2 : ℝ)) := by
    rw [show zh = mspACMHalfStep (0 : ℝ → EReal) (0 : ℝ → EReal) K 0 0 (1 / 2) idR idR zk from rfl,
      mspACMHalfStep_zero_eq hz0 hz0 hST (by norm_num) zk]
    apply hM.toContinuousLinearEquiv.injective
    rw [map_add, map_neg, map_smul, hM.toContinuousLinearEquiv.apply_symm_apply,
      IsPosDefOp.toContinuousLinearEquiv_apply, IsPosDefOp.toContinuousLinearEquiv_apply,
      saddleGrad_def]
    apply WithLp.ofLp_injective 2
    simp only [K, idR, zk, pgradX_quadBilinearCoupling hz0.isSymmetric hz0.isSymmetric,
      pgradY_quadBilinearCoupling hz0.isSymmetric hz0.isSymmetric, ContinuousLinearMap.adjoint_id,
      MonotoneOperator.prodMetricOp_apply, add_apply,
      smul_apply, zero_apply, ContinuousLinearMap.id_apply,
      WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul]
    ext <;> norm_num
  have hfst := congrArg (fun w : WithLp 2 (ℝ × ℝ) ↦ w.ofLp.1) hinj
  rw [hzh, saddleGrad_def] at hfst
  simp only [K, idR, zk, pgradX_quadBilinearCoupling hz0.isSymmetric hz0.isSymmetric,
    ContinuousLinearMap.adjoint_id, MonotoneOperator.prodMetricOp_apply,
    zero_apply, ContinuousLinearMap.id_apply,
    WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul] at hfst
  norm_num at hfst

end Counterexamples

end Papers.arxiv_2012_11502

end
