module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Pesquet, Audrey Repetti,
   Matthieu Terris, Yves Wiaux, "Learning Maximally Monotone Operators for Image Recovery",
   arXiv:2012.13247v2, https://arxiv.org/abs/2012.13247. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2012_13247.MaximallyMonotoneNN
public import TauCeti.Data.EReal.Operations
public import TauCeti.Topology.Algebra.Module.WeakSpace

import PaperLib.NumericalAnalysis.NeuralNetwork.LipschitzUniversal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2012_13247.StationaryExamples

/-!
# Plug-and-Play Forward-Backward Splitting and Solution Characterization

This module formalizes Section 3.1 of Jean-Christophe Pesquet, Audrey Repetti, Matthieu Terris,
and Yves Wiaux, *Learning Maximally Monotone Operators for Image Recovery*
(`arXiv:2012.13247v2`):

- **PnP Forward-Backward sequence & Baillon–Haddad theorem**: definition of the plug-and-play
  forward-backward iteration `pnpForwardBackwardSeq`, proof of the Baillon–Haddad theorem
  (`isCocoercive_inv_of_convexOn_hasLipschitzGrad`) that the $\mu$-Lipschitz gradient of a convex
  differentiable function is $\mu^{-1}$-cocoercive, and averagedness of the forward gradient step
  $\mathrm{Id} - \gamma \nabla f$ for $\gamma \in (0, 2/\mu)$ (`isAveraged_sub_smul_grad`).
- **Weak convergence of PnP Forward-Backward (`proposition_3_1`)**: when $f$ is convex and
  $\mu$-smooth, $\gamma \in (0, 2/\mu)$, $Q$ is $1$-Lipschitz,
  $\widetilde{J} = \frac{1}{2}(\mathrm{Id} + Q)$, and
  $\mathrm{zer}(\nabla f + \gamma^{-1} \widetilde{A}) \neq \varnothing$, every PnP-FB sequence
  converges weakly in the Hilbert space to a zero $\widehat{x}$ of
  $\nabla f + \gamma^{-1} \widetilde{A}$ (unique as the weak limit of the sequence starting from
  $x_0$).
- **Stepsize dependence, strong monotonicity & non-potential MMOs (`Remark 3.2`)**: dependence of
  the solution set $\mathcal{S}_\gamma$ on $\gamma$ (`remark_3_2_i`), unconditional zero existence
  and uniqueness under general strong monotonicity (`remark_3_2_ii_stronglyMonotone`), strongly
  convex $f$ (`remark_3_2_ii_strongConvex`), and strictly contractive
  $Q = (1 + \delta)^{-1} \widetilde{Q}$ (`remark_3_2_ii_contractiveQ`), together with an explicit
  $2$-dimensional rotation network witness (`remark_3_2_iii_not_subdifferential`) showing that
  $\widetilde{A}$ need not be a subdifferential $\partial \varphi$.
- **Unfolded $N$-step FB network & least-squares data fit**: $1$-Lipschitz stability of the
  $N$-step unfolded network (`unfoldedFB`, `unfoldedFB_lipschitzWith_one`), convexity, smoothness,
  and self-adjointness of least-squares data fidelity (`lsDataFit`, `convexOn_lsDataFit`,
  `hasLipschitzGrad_lsDataFit`, `sub_smul_grad_lsDataFit_eq`), a 2D least-squares + `groupSort2`
  witness (`exists_nontrivial_proposition_3_1_witness`), and a stepsize sharpness witness at
  $\gamma = 2/\mu$ (`exists_stepsize_sharpness_witness`).

## Main declarations

- `Papers.arxiv_2012_13247.pnpForwardBackwardSeq`
- `Papers.arxiv_2012_13247.isCocoercive_inv_of_convexOn_hasLipschitzGrad`,
  `Papers.arxiv_2012_13247.isAveraged_sub_smul_grad`
- `Papers.arxiv_2012_13247.proposition_3_1`,
  `Papers.arxiv_2012_13247.proposition_3_1_feedforwardNet`
- `Papers.arxiv_2012_13247.remark_3_2_i`,
  `Papers.arxiv_2012_13247.remark_3_2_ii_stronglyMonotone`,
  `Papers.arxiv_2012_13247.remark_3_2_ii_strongConvex`,
  `Papers.arxiv_2012_13247.remark_3_2_ii_contractiveQ`,
  `Papers.arxiv_2012_13247.remark_3_2_iii_not_subdifferential`
- `Papers.arxiv_2012_13247.unfoldedFB`,
  `Papers.arxiv_2012_13247.unfoldedFB_lipschitzWith_one`,
  `Papers.arxiv_2012_13247.lsDataFit`,
  `Papers.arxiv_2012_13247.convexOn_lsDataFit`,
  `Papers.arxiv_2012_13247.hasLipschitzGrad_lsDataFit`,
  `Papers.arxiv_2012_13247.sub_smul_grad_lsDataFit_eq`,
  `Papers.arxiv_2012_13247.isSelfAdjoint_id_sub_smul_adjoint_comp`
- `Papers.arxiv_2012_13247.exists_nontrivial_proposition_3_1_witness`,
  `Papers.arxiv_2012_13247.exists_stepsize_sharpness_witness`

## Source correspondence

- Eqs. (3.1)–(3.2): `pnpForwardBackwardSeq`.
- Proposition 3.1 (Eq. (3.3)): `proposition_3_1`, `proposition_3_1_feedforwardNet`.
- Remark 3.2(i)–(iii): `remark_3_2_i`, `remark_3_2_ii_stronglyMonotone`,
  `remark_3_2_ii_strongConvex`, `remark_3_2_ii_contractiveQ`,
  `remark_3_2_iii_not_subdifferential`.
- Eqs. (3.4) and (4.5): `unfoldedFB`, `unfoldedFB_lipschitzWith_one`,
  `lsDataFit`, `convexOn_lsDataFit`, `hasLipschitzGrad_lsDataFit`, `sub_smul_grad_lsDataFit_eq`,
  `isSelfAdjoint_id_sub_smul_adjoint_comp`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_2012_13247

/-! ### PnP Forward-Backward Iteration and Baillon–Haddad Theorem -/

section ForwardBackwardAndBaillonHaddad

/-- The plug-and-play forward-backward sequence generated by
$x_{n+1} = \widetilde{J}(x_n - \gamma \nabla f(x_n))$ starting from $x_0$. -/
def pnpForwardBackwardSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Jtilde : H → H) (gradF : H → H) (γ : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | n + 1 =>
    Jtilde (pnpForwardBackwardSeq Jtilde gradF γ x₀ n -
      γ • gradF (pnpForwardBackwardSeq Jtilde gradF γ x₀ n))

/-- Stepwise definitional equation for `pnpForwardBackwardSeq`. -/
theorem pnpForwardBackwardSeq_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Jtilde : H → H) (gradF : H → H) (γ : ℝ) (x₀ : H) :
    ∀ n : ℕ,
      pnpForwardBackwardSeq Jtilde gradF γ x₀ n =
        match n with
        | 0 => x₀
        | m + 1 =>
          Jtilde (pnpForwardBackwardSeq Jtilde gradF γ x₀ m -
            γ • gradF (pnpForwardBackwardSeq Jtilde gradF γ x₀ m))
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of `pnpForwardBackwardSeq` at index `0`. -/
@[simp, grind =]
theorem pnpForwardBackwardSeq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Jtilde : H → H) (gradF : H → H) (γ : ℝ) (x₀ : H) :
    pnpForwardBackwardSeq Jtilde gradF γ x₀ 0 = x₀ :=
  rfl

/-- Recursive step of `pnpForwardBackwardSeq` at index `n + 1`. -/
@[simp, grind =]
theorem pnpForwardBackwardSeq_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Jtilde : H → H) (gradF : H → H) (γ : ℝ) (x₀ : H) (n : ℕ) :
    pnpForwardBackwardSeq Jtilde gradF γ x₀ (n + 1) =
      Jtilde (pnpForwardBackwardSeq Jtilde gradF γ x₀ n -
        γ • gradF (pnpForwardBackwardSeq Jtilde gradF γ x₀ n)) :=
  rfl

private lemma norm_grad_sub_sq_le_two_mul_bregman {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : ℝ} (hμ : 0 ≤ μ) {f : H → ℝ} {gradF : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad μ f gradF)
    (x y : H) :
    ‖gradF y - gradF x‖ ^ 2 ≤ 2 * μ * (f y - f x - ⟪gradF x, y - x⟫_ℝ) := by
  let φ : H → ℝ := fun z ↦ f z - f x - ⟪gradF x, z - x⟫_ℝ
  have hlin_conv : ConvexOn ℝ Set.univ (fun z : H ↦ -⟪gradF x, z - x⟫_ℝ) := by
    refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
    have hsub : (a • u + b • v) - x = a • (u - x) + b • (v - x) := by
      have hx : x = (a + b) • x := by rw [hab, one_smul]
      calc (a • u + b • v) - x = (a • u + b • v) - (a + b) • x := by rw [← hx]
        _ = a • (u - x) + b • (v - x) := by rw [add_smul, smul_sub, smul_sub]; abel
    simp only [smul_eq_mul]
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hf_ineq := hf_conv.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    have hl_ineq := hlin_conv.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    simp only [smul_eq_mul, φ] at hf_ineq hl_ineq ⊢
    have hfx : f x = a * f x + b * f x := by
      calc f x = (a + b) * f x := by rw [hab, one_mul]
        _ = a * f x + b * f x := add_mul a b (f x)
    linarith
  have hφ_smooth : TauCeti.HasLipschitzGrad μ φ (fun z ↦ gradF z - gradF x) := by
    refine ⟨hμ, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
    · have haff : HasFDerivAt (fun w : H ↦ ⟪gradF x, w - x⟫_ℝ) (innerSL ℝ (gradF x)) z := by
        simpa [Function.comp_def] using
          (innerSL ℝ (gradF x)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
      refine (((hf_smooth.hasFDerivAt z).sub (hasFDerivAt_const _ _)).sub haff).congr_fderiv ?_
      ext v
      simp
    · rw [show (gradF z₁ - gradF x) - (gradF z₂ - gradF x) = gradF z₁ - gradF z₂ by abel]
      exact hf_smooth.lipschitz z₁ z₂
  have hφ_min : IsMinOn φ Set.univ x := by
    intro z _
    have hsupp := hf_conv.add_inner_le_of_hasFDerivAt (hf_smooth.hasFDerivAt x) z
    change φ x ≤ φ z
    dsimp only [φ]
    rw [sub_self, sub_self, inner_zero_right, sub_zero]
    linarith
  have hbound := hφ_smooth.norm_grad_sq_le_two_mul_sub_of_isMin hφ_min y
  have hφx : φ x = 0 := by simp [φ]
  rwa [hφx, sub_zero] at hbound

/-- **Baillon–Haddad theorem**: if $f : H \to \mathbb{R}$ is convex and differentiable with
$\mu$-Lipschitz gradient ($\mu > 0$), then $\nabla f$ is $\mu^{-1}$-cocoercive. -/
theorem isCocoercive_inv_of_convexOn_hasLipschitzGrad {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : ℝ} (hμ : 0 < μ) {f : H → ℝ} {gradF : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad μ f gradF) :
    IsCocoercive μ⁻¹ gradF := by
  intro x y
  have h1 := norm_grad_sub_sq_le_two_mul_bregman hμ.le hf_conv hf_smooth x y
  have h2 := norm_grad_sub_sq_le_two_mul_bregman hμ.le hf_conv hf_smooth y x
  rw [norm_sub_rev] at h1
  have hinner : -⟪gradF x, y - x⟫_ℝ - ⟪gradF y, x - y⟫_ℝ = ⟪gradF x - gradF y, x - y⟫_ℝ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]
    ring
  have hsum : 2 * ‖gradF x - gradF y‖ ^ 2 ≤ 2 * μ * ⟪gradF x - gradF y, x - y⟫_ℝ := by
    have hadd := add_le_add h1 h2
    have hrhs : 2 * μ * (f y - f x - ⟪gradF x, y - x⟫_ℝ) +
        2 * μ * (f x - f y - ⟪gradF y, x - y⟫_ℝ) = 2 * μ * ⟪gradF x - gradF y, x - y⟫_ℝ := by
      calc 2 * μ * (f y - f x - ⟪gradF x, y - x⟫_ℝ) +
            2 * μ * (f x - f y - ⟪gradF y, x - y⟫_ℝ)
          = 2 * μ * (-⟪gradF x, y - x⟫_ℝ - ⟪gradF y, x - y⟫_ℝ) := by ring
        _ = 2 * μ * ⟪gradF x - gradF y, x - y⟫_ℝ := by rw [hinner]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr (by positivity : 0 < 2 * μ)).le
  have hlhs_eq : (2 * μ)⁻¹ * (2 * ‖gradF x - gradF y‖ ^ 2) = μ⁻¹ * ‖gradF x - gradF y‖ ^ 2 := by
    field_simp [hμ.ne']
  have hrhs_eq : (2 * μ)⁻¹ * (2 * μ * ⟪gradF x - gradF y, x - y⟫_ℝ) =
      ⟪gradF x - gradF y, x - y⟫_ℝ := by
    field_simp [hμ.ne']
  rwa [hlhs_eq, hrhs_eq] at hmul

/-- **Gradient step averagedness**: if $f : H \to \mathbb{R}$ is convex and differentiable with
$\mu$-Lipschitz gradient ($\mu > 0$) and $\gamma \in (0, 2/\mu)$, then
$x \mapsto x - \gamma \nabla f(x)$ is $(\gamma \mu / 2)$-averaged. -/
theorem isAveraged_sub_smul_grad {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ γ : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ : γ < 2 / μ)
    {f : H → ℝ} {gradF : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad μ f gradF) :
    IsAveraged (γ * μ / 2) (fun x ↦ x - γ • gradF x) := by
  have hcoco := isCocoercive_inv_of_convexOn_hasLipschitzGrad hμ hf_conv hf_smooth
  let α : ℝ := γ * μ / 2
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by
    dsimp only [α]
    rw [div_lt_one zero_lt_two]
    exact (lt_div_iff₀ hμ).mp hγ
  let N : H → H := fun x ↦ x - (2 / μ) • gradF x
  have hN_lip : LipschitzWith 1 N := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have hsub : N x - N y = (x - y) - (2 / μ) • (gradF x - gradF y) := by
      simp only [N, smul_sub]; abel
    have h2μ_pos : 0 < 2 / μ := div_pos zero_lt_two hμ
    have hexp : ‖(x - y) - (2 / μ) • (gradF x - gradF y)‖ ^ 2 =
        ‖x - y‖ ^ 2 - (4 / μ) *
          (⟪gradF x - gradF y, x - y⟫_ℝ - μ⁻¹ * ‖gradF x - gradF y‖ ^ 2) := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg h2μ_pos.le, real_inner_comm (x - y) (gradF x - gradF y)]
      have hsq : (2 / μ) ^ 2 = (4 / μ) * μ⁻¹ := by field_simp [hμ.ne']; ring
      rw [mul_pow, hsq]
      ring
    rw [hsub, hexp]
    have hrem : 0 ≤ (4 / μ) * (⟪gradF x - gradF y, x - y⟫_ℝ - μ⁻¹ * ‖gradF x - gradF y‖ ^ 2) :=
      mul_nonneg (div_nonneg (by norm_num) hμ.le) (sub_nonneg.mpr (hcoco x y))
    linarith
  refine ⟨⟨hα0, hα1⟩, N, hN_lip, fun x ↦ ?_⟩
  simp only [N, sub_smul, one_smul, smul_sub, smul_smul]
  have hcoeff : α * (2 / μ) = γ := by dsimp only [α]; field_simp [hμ.ne']
  rw [hcoeff]
  abel

end ForwardBackwardAndBaillonHaddad

/-! ### Weak Convergence of Plug-and-Play Forward-Backward -/

section ForwardBackwardConvergence

open MonotoneOperator

private noncomputable def halfAddMap {H : Type*} [AddCommGroup H] [Module ℝ H]
    (Q : H → H) (x : H) : H :=
  (1 / 2 : ℝ) • (x + Q x)

private lemma isFirmlyNonexpansive_halfAddMap {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Q : H → H} (hQ : LipschitzWith 1 Q) :
    IsFirmlyNonexpansive (halfAddMap Q) := by
  rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
  have h2J : (fun x : H ↦ (2 : ℝ) • halfAddMap Q x - x) = Q := by
    funext x
    simp only [halfAddMap, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
      add_sub_cancel_left]
  rwa [h2J]

private lemma fixedPoints_comp_sub_smul_eq_zeroSet {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {γ : ℝ} (hγ0 : 0 < γ) (gradF : H → H) (Q : H → H) :
    Function.fixedPoints (fun x ↦ halfAddMap Q (x - γ • gradF x)) =
      MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun gradF)
          (MonotoneOperator.opSmul γ⁻¹ (opFromNonexpansive Q))) := by
  ext x
  simp only [Function.mem_fixedPoints_iff, halfAddMap, MonotoneOperator.mem_zeroSet_iff,
    MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff,
    MonotoneOperator.mem_opSmul_iff]
  have hmem := mem_opFromNonexpansive_iff (Q := Q) (x := x) (y := -(γ • gradF x))
  rw [show x + -(γ • gradF x) = x - γ • gradF x by abel] at hmem
  constructor
  · intro hx
    refine ⟨gradF x, rfl, γ⁻¹ • (-(γ • gradF x)), ⟨-(γ • gradF x), hmem.mpr hx, rfl⟩, ?_⟩
    rw [smul_neg, smul_smul, inv_mul_cancel₀ hγ0.ne', one_smul, add_neg_cancel]
  · rintro ⟨_, rfl, _, ⟨w, hw, rfl⟩, heq⟩
    have hgw : γ⁻¹ • w = -gradF x := eq_neg_of_add_eq_zero_right heq
    have hw_eq : w = -(γ • gradF x) := by
      calc w = γ • (γ⁻¹ • w) := (smul_inv_smul₀ hγ0.ne' w).symm
        _ = -(γ • gradF x) := by rw [hgw, smul_neg]
    exact hmem.mp (hw_eq ▸ hw)

private lemma pnpForwardBackwardSeq_eq_krasnoselskiiMann {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Jtilde : H → H) (gradF : H → H) (γ : ℝ) (x₀ : H) (n : ℕ) :
    pnpForwardBackwardSeq Jtilde gradF γ x₀ n =
      _root_.krasnoselskiiMann (fun x ↦ Jtilde (x - γ • gradF x)) (fun _ ↦ 1) x₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pnpForwardBackwardSeq_succ, _root_.krasnoselskiiMann_succ, sub_self, zero_smul,
      zero_add, one_smul, ih]

private lemma isStronglyQuasiNonexpansive_comp_firmly_averaged {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α : ℝ} {Jtilde G : H → H}
    (hJ : IsFirmlyNonexpansive Jtilde) (hG : IsAveraged α G) :
    MonotoneOperator.IsStronglyQuasiNonexpansive ((1 - α) / 2) (fun x ↦ Jtilde (G x)) := by
  have hα0 : 0 < α := hG.1.1
  have hα1 : α < 1 := hG.1.2
  intro x y hy
  have hy_eq : Jtilde (G y) = y := Function.mem_fixedPoints_iff.mp hy
  have hJ_ineq := hJ (G x) (G y)
  rw [hy_eq] at hJ_ineq
  have hG_ineq := hG.norm_sub_sq_add_div_le x y
  set a : H := (x - G x) - (y - G y)
  set b : H := (G x - Jtilde (G x)) - (G y - y)
  have hab : a + b = x - Jtilde (G x) := by dsimp only [a, b]; abel
  have hpar : ‖x - Jtilde (G x)‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    rw [← hab]
    linarith [norm_add_sq_real a b, norm_sub_sq_real a b, sq_nonneg ‖a - b‖]
  have h1mα_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have hmul_par : ((1 - α) / 2) * ‖x - Jtilde (G x)‖ ^ 2 ≤
      (1 - α) * ‖a‖ ^ 2 + (1 - α) * ‖b‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hpar (div_nonneg h1mα_nn zero_le_two)]
  have hle_a : (1 - α) * ‖a‖ ^ 2 ≤ ((1 - α) / α) * ‖a‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hα0).mpr (mul_le_of_le_one_right h1mα_nn hα1.le)) (sq_nonneg _)
  have hle_b : (1 - α) * ‖b‖ ^ 2 ≤ ‖b‖ ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith : 1 - α ≤ 1) (sq_nonneg _)
  linarith

private abbrev pnpOpFromHalfAdd {H : Type*} [AddCommGroup H] (Jtilde : H → H) :
    H → Set H :=
  opAdd (opInv (ofFun Jtilde)) (ofFun (-id))

private lemma zeroSet_opAdd_halfAddMap_eq {H : Type*}
    [AddCommGroup H] [Module ℝ H] (gradF : H → H) (Q : H → H) (γ : ℝ) :
    zeroSet
      (opAdd (ofFun gradF)
        (opSmul γ⁻¹ (pnpOpFromHalfAdd (fun x ↦ (1 / 2 : ℝ) • (x + Q x))))) =
    zeroSet (opAdd (ofFun gradF) (opSmul γ⁻¹ (opFromNonexpansive Q))) := by
  simp only [pnpOpFromHalfAdd, opFromNonexpansive_def]

/-- **Weak convergence of Plug-and-Play Forward-Backward**: let $H$ be a real Hilbert space,
$\mu > 0$, $\gamma \in (0, 2/\mu)$, $f : H \to \mathbb{R}$ convex and differentiable with
$\mu$-Lipschitz gradient $\nabla f$, $Q : H \to H$ a $1$-Lipschitz operator,
$\widetilde{J} = \frac{1}{2}(\mathrm{Id} + Q)$, and
$\widetilde{A} = \widetilde{J}^{-1} - \mathrm{Id}$. If
$\mathrm{zer}(\nabla f + \gamma^{-1} \widetilde{A}) \neq \varnothing$, then for every initial
point $x_0 \in H$, the PnP forward-backward sequence converges weakly to a zero $\widehat{x}$ of
$\nabla f + \gamma^{-1} \widetilde{A}$ (unique as the weak limit of the sequence starting from
$x_0$). -/
theorem proposition_3_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ γ : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ : γ < 2 / μ)
    {f : H → ℝ} {gradF : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad μ f gradF)
    {Q : H → H} (hQ : LipschitzWith 1 Q)
    (hzer :
      (zeroSet (opAdd (ofFun gradF) (opSmul γ⁻¹ (opFromNonexpansive Q)))).Nonempty)
    (x₀ : H) :
    let Jtilde : H → H := fun x ↦ (1 / 2 : ℝ) • (x + Q x)
    let Atilde : H → Set H :=
      opAdd (opInv (ofFun Jtilde)) (ofFun (-id))
    ∃! xHat : H,
      xHat ∈ zeroSet (opAdd (ofFun gradF) (opSmul γ⁻¹ Atilde)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (pnpForwardBackwardSeq Jtilde gradF γ x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H xHat)) := by
  dsimp only
  rw [zeroSet_opAdd_halfAddMap_eq]
  let G : H → H := fun x ↦ x - γ • gradF x
  let T : H → H := fun x ↦ halfAddMap Q (G x)
  have hG_avg : IsAveraged (γ * μ / 2) G :=
    isAveraged_sub_smul_grad hμ hγ0 hγ hf_conv hf_smooth
  have hJ_firm : IsFirmlyNonexpansive (halfAddMap Q) := isFirmlyNonexpansive_halfAddMap hQ
  have hT_sqne : IsStronglyQuasiNonexpansive ((1 - γ * μ / 2) / 2) T :=
    isStronglyQuasiNonexpansive_comp_firmly_averaged hJ_firm hG_avg
  have hT_lip : LipschitzWith 1 T := by
    have hc : LipschitzWith (1 * 1) T :=
      hJ_firm.lipschitzWith_one.comp hG_avg.lipschitzWith_one
    simpa only [one_mul] using hc
  have hfix_eq : Function.fixedPoints T =
      zeroSet (opAdd (ofFun gradF) (opSmul γ⁻¹ (opFromNonexpansive Q))) :=
    fixedPoints_comp_sub_smul_eq_zeroSet hγ0 gradF Q
  have hfix_ne : (Function.fixedPoints T).Nonempty := hfix_eq ▸ hzer
  have hκ_pos : 0 < (1 - γ * μ / 2) / 2 := div_pos (sub_pos.mpr hG_avg.1.2) zero_lt_two
  obtain ⟨xHat, ⟨hxHat_fix, hxHat_lim⟩, huniq⟩ :=
    existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isStronglyQuasiNonexpansive
      hT_sqne hfix_ne hT_lip.isWeaklyDemiclosedAtZero (γ := fun _ ↦ (1 : ℝ))
      (fun _ ↦ ⟨zero_le_one, by linarith⟩)
      ⟨(1 - γ * μ / 2) / 2, hκ_pos, fun _ ↦ by
        simp only [sub_self, zero_add, one_mul]; exact le_rfl⟩
      x₀
  have hseq_eq : (fun n ↦ pnpForwardBackwardSeq (halfAddMap Q) gradF γ x₀ n) =
      _root_.krasnoselskiiMann T (fun _ ↦ (1 : ℝ)) x₀ :=
    funext (pnpForwardBackwardSeq_eq_krasnoselskiiMann (halfAddMap Q) gradF γ x₀)
  change ∃! xHat : H,
      xHat ∈ zeroSet (opAdd (ofFun gradF) (opSmul γ⁻¹ (opFromNonexpansive Q))) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (pnpForwardBackwardSeq (halfAddMap Q) gradF γ x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H xHat))
  refine ⟨xHat, ⟨?_, ?_⟩, fun y ⟨hy_mem, hy_lim⟩ ↦ huniq y ⟨?_, ?_⟩⟩
  · simpa only [] using (hfix_eq ▸ hxHat_fix)
  · simpa only [hseq_eq] using hxHat_lim
  · exact hfix_eq ▸ hy_mem
  · simpa only [hseq_eq] using hy_lim

/-- Specialization of `proposition_3_1` to an explicit $M$-layer `FeedforwardNet` $\widetilde{J}$
that is $1/2$-averaged: if $\mathrm{zer}(\nabla f + \gamma^{-1} \widetilde{A}) \neq \varnothing$
for $\widetilde{A} = \widetilde{J}^{-1} - \mathrm{Id}$, then for every $x_0 \in H$, the PnP
forward-backward sequence generated by $\widetilde{J}$ converges weakly to a zero $\widehat{x}$ of
$\nabla f + \gamma^{-1} \widetilde{A}$. -/
theorem proposition_3_1_feedforwardNet {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ γ : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ : γ < 2 / μ)
    {f : H → ℝ} {gradF : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad μ f gradF)
    {M : ℕ} (Jnet : FeedforwardNet H M) (hJ : IsAveraged (1 / 2) Jnet.eval)
    (hzer :
      (zeroSet (opAdd (ofFun gradF)
        (opSmul γ⁻¹ (opAdd (opInv (ofFun Jnet.eval)) (ofFun (-id)))))).Nonempty)
    (x₀ : H) :
    let Atilde : H → Set H := opAdd (opInv (ofFun Jnet.eval)) (ofFun (-id))
    ∃! xHat : H,
      xHat ∈ zeroSet (opAdd (ofFun gradF) (opSmul γ⁻¹ Atilde)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (pnpForwardBackwardSeq Jnet.eval gradF γ x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H xHat)) := by
  obtain ⟨_, Q, hQ_lip, hJ_eq⟩ := hJ
  have hJ_fun : Jnet.eval = fun x ↦ (1 / 2 : ℝ) • (x + Q x) := by
    funext x
    rw [hJ_eq x, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, smul_add]
  have hzer' :
      (zeroSet (opAdd (ofFun gradF) (opSmul γ⁻¹ (opFromNonexpansive Q)))).Nonempty := by
    rwa [hJ_fun, zeroSet_opAdd_halfAddMap_eq] at hzer
  simpa only [hJ_fun] using proposition_3_1 hμ hγ0 hγ hf_conv hf_smooth hQ_lip hzer' x₀

end ForwardBackwardConvergence

/-! ### Stepsize Dependence, Strong Monotonicity, and Non-Potential Operators -/

section Remark32Criteria

/-- **Stepsize dependence of the solution set**: for a fixed maximally monotone operator
$\widetilde{A}$ (here $\widetilde{A} = \mathrm{Id}$, induced by $Q = 0$) and smooth convex
objective $f(x) = \frac{1}{2}(x - 1)^2$ on $\mathbb{R}$, distinct stepsizes
$\gamma_1 \neq \gamma_2$ ($\gamma_1, \gamma_2 > 0$) produce distinct solution sets
$\mathcal{S}_{\gamma_1} \neq \mathcal{S}_{\gamma_2}$ for
$0 \in \nabla f(x) + \gamma^{-1}\widetilde{A}(x)$. -/
theorem remark_3_2_i :
    ∃ (f : ℝ → ℝ) (gradF : ℝ → ℝ) (Q : ℝ → ℝ),
      ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad 1 f gradF ∧
      LipschitzWith 1 Q ∧
      ∀ {γ₁ γ₂ : ℝ}, 0 < γ₁ → 0 < γ₂ → γ₁ ≠ γ₂ →
        MonotoneOperator.zeroSet
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun gradF)
            (MonotoneOperator.opSmul γ₁⁻¹ (opFromNonexpansive Q))) ≠
        MonotoneOperator.zeroSet
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun gradF)
            (MonotoneOperator.opSmul γ₂⁻¹ (opFromNonexpansive Q))) := by
  let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2 / 2
  let gradF : ℝ → ℝ := fun x ↦ x - 1
  let Q : ℝ → ℝ := fun _ ↦ 0
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have ha_eq : a = 1 - b := by linarith
    have h1b : 0 ≤ 1 - b := by linarith
    have hrem : 0 ≤ b * (1 - b) * (x - y) ^ 2 / 2 := by positivity
    rw [ha_eq]
    have hid : (1 - b) * ((x - 1) ^ 2 / 2) + b * ((y - 1) ^ 2 / 2) -
        ((1 - b) * x + b * y - 1) ^ 2 / 2 =
        b * (1 - b) * (x - y) ^ 2 / 2 := by ring
    linarith
  have hf_smooth : TauCeti.HasLipschitzGrad 1 f gradF := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h1 : HasFDerivAt (fun w : ℝ ↦ w - 1) (ContinuousLinearMap.id ℝ ℝ) x :=
        (hasFDerivAt_id x).sub_const 1
      have h2 : HasFDerivAt (fun u : ℝ ↦ u ^ 2 / 2)
          ((2 * (x - 1) / 2) • ContinuousLinearMap.id ℝ ℝ) (x - 1) := by
        have hp : HasFDerivAt (fun u : ℝ ↦ u ^ 2)
            ((2 * (x - 1)) • ContinuousLinearMap.id ℝ ℝ) (x - 1) := by
          simpa using (hasFDerivAt_id (x - 1)).pow 2
        simpa [one_div, smul_smul, mul_comm, mul_assoc, div_eq_mul_inv] using
          hp.mul_const (1 / 2 : ℝ)
      refine (h2.comp x h1).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply,
        conj_trivial, gradF]
      ring
    · simp [gradF]
  have hzero_iff : ∀ {γ : ℝ}, 0 < γ → ∀ x : ℝ,
      x ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun gradF)
          (MonotoneOperator.opSmul γ⁻¹ (opFromNonexpansive Q))) ↔
      x = γ / (1 + γ) := fun {γ} hγ x ↦ by
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    constructor
    · rintro ⟨_, rfl, _, ⟨w, hw, rfl⟩, heq⟩
      rw [mem_opFromNonexpansive_iff_eq] at hw
      simp only [Q, sub_zero, smul_eq_mul, gradF] at hw heq
      rw [hw] at heq
      have h1γ : (1 + γ) ≠ 0 := by linarith
      have hmul : γ * ((x - 1) + γ⁻¹ * x) = 0 := by rw [heq, mul_zero]
      have hexp : γ * ((x - 1) + γ⁻¹ * x) = (1 + γ) * x - γ := by
        field_simp [hγ.ne']
        ring
      have hx_eq : x * (1 + γ) = γ := by linarith
      exact (eq_div_iff h1γ).mpr hx_eq
    · rintro rfl
      refine ⟨gradF (γ / (1 + γ)), rfl, γ⁻¹ • (γ / (1 + γ)),
        ⟨γ / (1 + γ), ?_, rfl⟩, ?_⟩
      · rw [mem_opFromNonexpansive_iff_eq]
        simp [Q]
      · simp only [gradF, smul_eq_mul]
        have h1γ : (1 + γ) ≠ 0 := by linarith
        field_simp [hγ.ne', h1γ]
        ring
  refine ⟨f, gradF, Q, hf_conv, hf_smooth, LipschitzWith.const' 0, fun {γ₁ γ₂} hγ₁ hγ₂ hne hEq ↦ ?_⟩
  have hx1 : γ₁ / (1 + γ₁) ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun gradF)
        (MonotoneOperator.opSmul γ₁⁻¹ (opFromNonexpansive Q))) :=
    (hzero_iff hγ₁ _).mpr rfl
  rw [hEq, hzero_iff hγ₂] at hx1
  have h1γ₁ : (1 + γ₁) ≠ 0 := by linarith
  have h1γ₂ : (1 + γ₂) ≠ 0 := by linarith
  have hcross : γ₁ * (1 + γ₂) = γ₂ * (1 + γ₁) := by
    calc γ₁ * (1 + γ₂) = (γ₁ / (1 + γ₁)) * (1 + γ₁) * (1 + γ₂) := by
          field_simp [h1γ₁]
      _ = (γ₂ / (1 + γ₂)) * (1 + γ₁) * (1 + γ₂) := by rw [hx1]
      _ = γ₂ * (1 + γ₁) := by field_simp [h1γ₂]
  exact hne (by linarith)

/-- **General strongly monotone zero existence and uniqueness**: if $M : H \to \mathcal{P}(H)$ is
maximally monotone and $m$-strongly monotone ($m > 0$) on a real Hilbert space, then $M$ admits a
unique zero $\widehat{x} \in H$ ($0 \in M(\widehat{x})$). -/
theorem remark_3_2_ii_stronglyMonotone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → Set H} (hM : MonotoneOperator.IsMaximalMonotone M)
    {m : ℝ} (hm : 0 < m) (hstrong : MonotoneOperator.IsSetStronglyMonotone m M) :
    ∃! xHat : H, (0 : H) ∈ M xHat := by
  let B : H → Set H := MonotoneOperator.opAdd M (MonotoneOperator.ofFun fun x ↦ -(m • x))
  have hB : MonotoneOperator.IsMaximalMonotone B :=
    hM.sub_smul_id_of_isSetStronglyMonotone hm.le hstrong
  let xHat : H := MonotoneOperator.resolvent B m⁻¹ 0
  have hmemB : (m⁻¹)⁻¹ • ((0 : H) - xHat) ∈ B xHat :=
    hB.sub_resolvent_mem (inv_pos.mpr hm) 0
  rw [inv_inv, zero_sub, smul_neg] at hmemB
  simp only [B, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff] at hmemB
  rcases hmemB with ⟨u, hu, _, rfl, heq⟩
  have hu0 : u = 0 := by
    calc u = (u + -(m • xHat)) + m • xHat := by abel
      _ = -(m • xHat) + m • xHat := by rw [heq]
      _ = 0 := neg_add_cancel _
  rw [hu0] at hu
  refine ⟨xHat, hu, fun y hy ↦ ?_⟩
  have hineq := hstrong (x := y) (y := xHat) hy hu
  rw [sub_self, inner_zero_right] at hineq
  have hsq_le : ‖y - xHat‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hineq hm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (y - xHat)]))

private lemma existsUnique_zero_add_opSmul_of_isSetStronglyMonotone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ γ m : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ : γ < 2 / μ) (hm : 0 < m)
    {f : H → ℝ} {gradF : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad μ f gradF)
    {Q : H → H} (hQ : LipschitzWith 1 Q)
    (hstrong : MonotoneOperator.IsSetStronglyMonotone m
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun gradF)
        (MonotoneOperator.opSmul γ⁻¹ (opFromNonexpansive Q)))) :
    ∃! xHat : H,
      xHat ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun gradF)
          (MonotoneOperator.opSmul γ⁻¹ (opFromNonexpansive Q))) ∧
      ∀ x₀ : H, Tendsto
        (fun n ↦ toWeakSpace ℝ H
          (pnpForwardBackwardSeq (fun x ↦ (1 / 2 : ℝ) • (x + Q x)) gradF γ x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H xHat)) := by
  let M : H → Set H :=
    MonotoneOperator.opAdd (MonotoneOperator.ofFun gradF)
      (MonotoneOperator.opSmul γ⁻¹ (opFromNonexpansive Q))
  have hAtilde_scaled :
      MonotoneOperator.IsMaximalMonotone (MonotoneOperator.opSmul γ⁻¹ (opFromNonexpansive Q)) :=
    (isMaximalMonotone_opFromNonexpansive hQ).opSmul (inv_pos.mpr hγ0)
  have hgrad_mono : IsMonotoneOperator gradF :=
    (isCocoercive_inv_of_convexOn_hasLipschitzGrad hμ hf_conv hf_smooth).isMonotoneOperator
      (inv_nonneg.mpr hμ.le)
  have hgrad_lip : LipschitzWith (Real.toNNReal μ) gradF := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa only [dist_eq_norm, Real.coe_toNNReal μ hμ.le] using hf_smooth.lipschitz x y
  have hM_max : MonotoneOperator.IsMaximalMonotone M := by
    rw [show M = MonotoneOperator.opAdd (MonotoneOperator.opSmul γ⁻¹ (opFromNonexpansive Q))
      (MonotoneOperator.ofFun gradF) from MonotoneOperator.opAdd_comm _ _]
    exact hAtilde_scaled.add_ofFun_of_lipschitzWith hgrad_mono hgrad_lip
  obtain ⟨xHat, hxHat_mem, hxHat_uniq⟩ := remark_3_2_ii_stronglyMonotone hM_max hm hstrong
  have hzer : (MonotoneOperator.zeroSet M).Nonempty := ⟨xHat, hxHat_mem⟩
  refine ⟨xHat, ⟨hxHat_mem, fun x₀ ↦ ?_⟩, fun y ⟨hy_mem, _⟩ ↦ hxHat_uniq y hy_mem⟩
  obtain ⟨zHat, ⟨hzHat_mem, hzHat_lim⟩, _⟩ :=
    proposition_3_1 hμ hγ0 hγ hf_conv hf_smooth hQ hzer x₀
  rw [MonotoneOperator.mem_zeroSet_iff] at hzHat_mem
  have hz_eq : zHat = xHat := hxHat_uniq zHat (by
    simpa only [M, opFromNonexpansive_def] using hzHat_mem)
  simpa only [hz_eq] using hzHat_lim

/-- **Strongly convex data fidelity criterion**: under the assumptions of `proposition_3_1`
without assuming $\mathcal{S}_\gamma \neq \varnothing$, if $f$ is $\tau$-strongly convex with
$\tau > 0$, then $\nabla f + \gamma^{-1} \widetilde{A}$ has a unique zero $\widehat{x}$, and the
PnP forward-backward sequence converges weakly to $\widehat{x}$ for every $x_0 \in H$. -/
theorem remark_3_2_ii_strongConvex {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ γ τ : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ : γ < 2 / μ) (hτ : 0 < τ)
    {f : H → ℝ} {gradF : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_strong : StrongConvexOn Set.univ τ f)
    (hf_smooth : TauCeti.HasLipschitzGrad μ f gradF)
    {Q : H → H} (hQ : LipschitzWith 1 Q) :
    let Jtilde : H → H := fun x ↦ (1 / 2 : ℝ) • (x + Q x)
    let Atilde : H → Set H :=
      MonotoneOperator.opAdd (MonotoneOperator.opInv (MonotoneOperator.ofFun Jtilde))
        (MonotoneOperator.ofFun (-id))
    ∃! xHat : H,
      xHat ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun gradF)
          (MonotoneOperator.opSmul γ⁻¹ Atilde)) ∧
      ∀ x₀ : H, Tendsto (fun n ↦ toWeakSpace ℝ H (pnpForwardBackwardSeq Jtilde gradF γ x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H xHat)) := by
  dsimp only
  rw [zeroSet_opAdd_halfAddMap_eq]
  have hAtilde_scaled := (isMaximalMonotone_opFromNonexpansive hQ).opSmul (inv_pos.mpr hγ0)
  have hstrong : MonotoneOperator.IsSetStronglyMonotone τ
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun gradF)
        (MonotoneOperator.opSmul γ⁻¹ (opFromNonexpansive Q))) := by
    rintro x y _ _ ⟨_, rfl, u, hu, rfl⟩ ⟨_, rfl, v, hv, rfl⟩
    have h1 := hf_strong.add_inner_add_half_le_of_hasFDerivAt (hf_smooth.hasFDerivAt x) y
    have h2 := hf_strong.add_inner_add_half_le_of_hasFDerivAt (hf_smooth.hasFDerivAt y) x
    rw [norm_sub_rev y x] at h1
    have hgrad_ineq : τ * ‖x - y‖ ^ 2 ≤ ⟪x - y, gradF x - gradF y⟫_ℝ := by
      have hinner : ⟪gradF x, y - x⟫_ℝ + ⟪gradF y, x - y⟫_ℝ = -⟪x - y, gradF x - gradF y⟫_ℝ := by
        calc ⟪gradF x, y - x⟫_ℝ + ⟪gradF y, x - y⟫_ℝ
            = -⟪x - y, gradF x⟫_ℝ + ⟪x - y, gradF y⟫_ℝ := by
              rw [show y - x = -(x - y) by abel, inner_neg_right,
                real_inner_comm (gradF x) (x - y), real_inner_comm (gradF y) (x - y)]
          _ = -⟪x - y, gradF x - gradF y⟫_ℝ := by rw [inner_sub_right]; ring
      linarith
    have hAtilde_ineq := hAtilde_scaled.isSetMonotone hu hv
    rw [show (gradF x + u) - (gradF y + v) = (gradF x - gradF y) + (u - v) by abel,
      inner_add_right]
    linarith
  exact existsUnique_zero_add_opSmul_of_isSetStronglyMonotone
    hμ hγ0 hγ hτ hf_conv hf_smooth hQ hstrong

private lemma isMaximalMonotone_contractive_shift {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {δ : ℝ} (hδ : 0 < δ) {Qtilde : H → H} (hQtilde : LipschitzWith 1 Qtilde) :
    let Q : H → H := fun x ↦ (1 + δ)⁻¹ • Qtilde x
    let Atilde : H → Set H := opFromNonexpansive Q
    let B : H → Set H :=
      MonotoneOperator.opAdd Atilde (MonotoneOperator.ofFun fun x ↦ -((δ / (2 + δ)) • x))
    MonotoneOperator.IsMaximalMonotone B := by
  dsimp only
  set σ : ℝ := δ / (2 + δ)
  let Q : H → H := fun x ↦ (1 + δ)⁻¹ • Qtilde x
  let B : H → Set H :=
    MonotoneOperator.opAdd (opFromNonexpansive Q) (MonotoneOperator.ofFun fun x ↦ -(σ • x))
  have h1δ_pos : 0 < 1 + δ := by linarith
  have h2δ_pos : 0 < 2 + δ := by linarith
  have hB_mem : ∀ x v : H, v ∈ B x ↔
      (1 / 2 : ℝ) • (((1 + σ) • x + v) + (1 + δ)⁻¹ • Qtilde ((1 + σ) • x + v)) = x := by
    intro x v
    simp only [B, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff]
    constructor
    · rintro ⟨w, hw, _, rfl, rfl⟩
      rw [mem_opFromNonexpansive_iff] at hw
      have hsum : x + w = (1 + σ) • x + (w + -(σ • x)) := by
        rw [add_smul, one_smul]; abel
      simpa only [Q, ← hsum] using hw
    · intro h
      refine ⟨v + σ • x, ?_, -(σ • x), rfl, by abel⟩
      rw [mem_opFromNonexpansive_iff]
      have hsum : x + (v + σ • x) = (1 + σ) • x + v := by
        rw [add_smul, one_smul]; abel
      simpa only [Q, hsum] using h
  have hB_mono : MonotoneOperator.IsSetMonotone B := by
    intro x₁ x₂ v₁ v₂ hv₁ hv₂
    rw [hB_mem] at hv₁ hv₂
    set u₁ : H := (1 + σ) • x₁ + v₁
    set u₂ : H := (1 + σ) • x₂ + v₂
    have hc1 : 1 - (1 + σ) * (1 / 2 : ℝ) = 1 / (2 + δ) := by
      dsimp only [σ]; field_simp [h2δ_pos.ne']; ring
    have hc2 : (1 + σ) * (1 / 2 : ℝ) * (1 + δ)⁻¹ = 1 / (2 + δ) := by
      dsimp only [σ]; field_simp [h1δ_pos.ne', h2δ_pos.ne']; ring
    have hv_formula : ∀ u x : H,
        (1 / 2 : ℝ) • (u + (1 + δ)⁻¹ • Qtilde u) = x →
        u - (1 + σ) • x = (1 / (2 + δ)) • (u - Qtilde u) := by
      intro u x hx
      have hx' : (1 + σ) • x =
          ((1 + σ) * (1 / 2 : ℝ)) • u + ((1 + σ) * (1 / 2 : ℝ) * (1 + δ)⁻¹) • Qtilde u := by
        rw [← hx]
        simp only [smul_add, smul_smul, ← mul_assoc]
      calc u - (1 + σ) • x
          = u - (((1 + σ) * (1 / 2 : ℝ)) • u + ((1 + σ) * (1 / 2 : ℝ) * (1 + δ)⁻¹) • Qtilde u) := by
            rw [hx']
        _ = (1 - (1 + σ) * (1 / 2 : ℝ)) • u -
              ((1 + σ) * (1 / 2 : ℝ) * (1 + δ)⁻¹) • Qtilde u := by
            rw [sub_smul, one_smul]; abel
        _ = (1 / (2 + δ)) • (u - Qtilde u) := by rw [hc1, hc2, smul_sub]
    have hv₁_eq : v₁ = (1 / (2 + δ)) • (u₁ - Qtilde u₁) :=
      (show v₁ = u₁ - (1 + σ) • x₁ by dsimp only [u₁]; abel).trans (hv_formula u₁ x₁ hv₁)
    have hv₂_eq : v₂ = (1 / (2 + δ)) • (u₂ - Qtilde u₂) :=
      (show v₂ = u₂ - (1 + σ) • x₂ by dsimp only [u₂]; abel).trans (hv_formula u₂ x₂ hv₂)
    set Δu : H := u₁ - u₂
    set ΔQ : H := Qtilde u₁ - Qtilde u₂
    have hx_diff : x₁ - x₂ = (1 / 2 : ℝ) • (Δu + (1 + δ)⁻¹ • ΔQ) := by
      rw [← hv₁, ← hv₂]; simp only [Δu, ΔQ, smul_add, smul_sub]; abel
    have hv_diff : v₁ - v₂ = (1 / (2 + δ)) • (Δu - ΔQ) := by
      rw [hv₁_eq, hv₂_eq]; simp only [Δu, ΔQ, smul_sub]; abel
    have hΔQ_le : ‖ΔQ‖ ≤ ‖Δu‖ := by
      simpa only [ΔQ, Δu, NNReal.coe_one, one_mul, dist_eq_norm] using hQtilde.dist_le_mul u₁ u₂
    have hcs : ⟪Δu, ΔQ⟫_ℝ ≤ ‖Δu‖ ^ 2 := by
      have h1 := (real_inner_le_norm Δu ΔQ).trans
        (mul_le_mul_of_nonneg_left hΔQ_le (norm_nonneg Δu))
      linarith [sq ‖Δu‖]
    have hQsq : ‖ΔQ‖ ^ 2 ≤ ‖Δu‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΔQ_le 2
    have hexp : ⟪Δu + (1 + δ)⁻¹ • ΔQ, Δu - ΔQ⟫_ℝ =
        ‖Δu‖ ^ 2 - (1 - (1 + δ)⁻¹) * ⟪Δu, ΔQ⟫_ℝ - (1 + δ)⁻¹ * ‖ΔQ‖ ^ 2 := by
      calc ⟪Δu + (1 + δ)⁻¹ • ΔQ, Δu - ΔQ⟫_ℝ
          = ⟪Δu, Δu - ΔQ⟫_ℝ + (1 + δ)⁻¹ * ⟪ΔQ, Δu - ΔQ⟫_ℝ := by
            rw [inner_add_left, real_inner_smul_left]
        _ = (‖Δu‖ ^ 2 - ⟪Δu, ΔQ⟫_ℝ) + (1 + δ)⁻¹ * (⟪ΔQ, Δu⟫_ℝ - ‖ΔQ‖ ^ 2) := by
            rw [inner_sub_right Δu Δu ΔQ, inner_sub_right ΔQ Δu ΔQ,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        _ = ‖Δu‖ ^ 2 - (1 - (1 + δ)⁻¹) * ⟪Δu, ΔQ⟫_ℝ - (1 + δ)⁻¹ * ‖ΔQ‖ ^ 2 := by
            rw [real_inner_comm ΔQ Δu]; ring
    have hcoeff1 : 0 ≤ 1 - (1 + δ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
    have hcoeff2 : 0 ≤ (1 + δ)⁻¹ := inv_nonneg.mpr h1δ_pos.le
    have hcore_nn : 0 ≤ ⟪Δu + (1 + δ)⁻¹ • ΔQ, Δu - ΔQ⟫_ℝ := by rw [hexp]; nlinarith
    rw [hx_diff, hv_diff, real_inner_smul_left, real_inner_smul_right]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hcore_nn)
  refine hB_mono.isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
  have h2mσ_pos : 0 < 2 - σ := by dsimp only [σ]; rw [sub_pos, div_lt_iff₀ h2δ_pos]; linarith
  let Φ : H → H := fun x ↦ (2 - σ)⁻¹ • (y + (1 + δ)⁻¹ • Qtilde (σ • x + y))
  have hσ_nn : 0 ≤ σ := div_nonneg hδ.le h2δ_pos.le
  let qReal : ℝ := (2 - σ)⁻¹ * (1 + δ)⁻¹ * σ
  have hq_nn : 0 ≤ qReal := by positivity
  have hq_lt : qReal < 1 := by
    have hq_eq : qReal = δ / ((4 + δ) * (1 + δ)) := by
      dsimp only [qReal, σ]
      have h2mσ_eq : 2 - δ / (2 + δ) = (4 + δ) / (2 + δ) := by
        field_simp [h2δ_pos.ne']; ring
      rw [h2mσ_eq]
      field_simp [h1δ_pos.ne', h2δ_pos.ne', show (4 : ℝ) + δ ≠ 0 by linarith]
    rw [hq_eq, div_lt_one (by positivity)]
    nlinarith
  have hΦ_lip : LipschitzWith ⟨qReal, hq_nn⟩ Φ := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    change ‖Φ x₁ - Φ x₂‖ ≤ qReal * ‖x₁ - x₂‖
    have hsub : Φ x₁ - Φ x₂ =
        ((2 - σ)⁻¹ * (1 + δ)⁻¹) • (Qtilde (σ • x₁ + y) - Qtilde (σ • x₂ + y)) := by
      have hinner : (y + (1 + δ)⁻¹ • Qtilde (σ • x₁ + y)) -
            (y + (1 + δ)⁻¹ • Qtilde (σ • x₂ + y)) =
          (1 + δ)⁻¹ • (Qtilde (σ • x₁ + y) - Qtilde (σ • x₂ + y)) := by
        rw [add_sub_add_left_eq_sub, smul_sub]
      calc Φ x₁ - Φ x₂
          = (2 - σ)⁻¹ • ((y + (1 + δ)⁻¹ • Qtilde (σ • x₁ + y)) -
              (y + (1 + δ)⁻¹ • Qtilde (σ • x₂ + y))) := (smul_sub _ _ _).symm
        _ = (2 - σ)⁻¹ • ((1 + δ)⁻¹ • (Qtilde (σ • x₁ + y) - Qtilde (σ • x₂ + y))) := by
              rw [hinner]
        _ = ((2 - σ)⁻¹ * (1 + δ)⁻¹) • (Qtilde (σ • x₁ + y) - Qtilde (σ • x₂ + y)) :=
              smul_smul _ _ _
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hQ_dist : ‖Qtilde (σ • x₁ + y) - Qtilde (σ • x₂ + y)‖ ≤
        ‖(σ • x₁ + y) - (σ • x₂ + y)‖ := by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
        hQtilde.dist_le_mul (σ • x₁ + y) (σ • x₂ + y)
    have harg : ‖(σ • x₁ + y) - (σ • x₂ + y)‖ = σ * ‖x₁ - x₂‖ := by
      rw [show (σ • x₁ + y) - (σ • x₂ + y) = σ • (x₁ - x₂) by rw [smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg hσ_nn]
    calc (2 - σ)⁻¹ * (1 + δ)⁻¹ * ‖Qtilde (σ • x₁ + y) - Qtilde (σ • x₂ + y)‖
        ≤ (2 - σ)⁻¹ * (1 + δ)⁻¹ * (σ * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (hQ_dist.trans_eq harg) (by positivity)
      _ = qReal * ‖x₁ - x₂‖ := by dsimp only [qReal]; ring
  have hcontr : ContractingWith ⟨qReal, hq_nn⟩ Φ := ⟨hq_lt, hΦ_lip⟩
  let x : H := hcontr.fixedPoint Φ
  refine ⟨x, (hB_mem x (y - x)).mpr ?_⟩
  rw [show (1 + σ) • x + (y - x) = σ • x + y by rw [add_smul, one_smul]; abel]
  have hmul2 : (2 - σ) • x = y + (1 + δ)⁻¹ • Qtilde (σ • x + y) := by
    calc (2 - σ) • x = (2 - σ) • Φ x := by rw [hcontr.fixedPoint_isFixedPt]
      _ = y + (1 + δ)⁻¹ • Qtilde (σ • x + y) := smul_inv_smul₀ h2mσ_pos.ne' _
  have h2x : (2 : ℝ) • x = (σ • x + y) + (1 + δ)⁻¹ • Qtilde (σ • x + y) := by
    rw [sub_smul] at hmul2
    calc (2 : ℝ) • x = ((2 : ℝ) • x - σ • x) + σ • x := by abel
      _ = (σ • x + y) + (1 + δ)⁻¹ • Qtilde (σ • x + y) := by rw [hmul2]; abel
  calc (1 / 2 : ℝ) • ((σ • x + y) + (1 + δ)⁻¹ • Qtilde (σ • x + y))
      = (1 / 2 : ℝ) • ((2 : ℝ) • x) := by rw [← h2x]
    _ = x := by rw [smul_smul]; norm_num

/-- **Strictly contractive $Q$ criterion**: if $\delta > 0$, $\widetilde{Q} : H \to H$ is
$1$-Lipschitz, and $Q = (1 + \delta)^{-1} \widetilde{Q}$, then
$\widetilde{A} = B + \frac{\delta}{2 + \delta} \mathrm{Id}$ for a maximally monotone operator $B$,
so $\widetilde{A}$ is $\frac{\delta}{2 + \delta}$-strongly monotone. Combined with convex
$\mu$-smooth $f$ ($\mu > 0$) and $\gamma \in (0, 2/\mu)$,
$\nabla f + \gamma^{-1} \widetilde{A}$ has a unique zero $\widehat{x}$, and the PnP
forward-backward sequence converges weakly to $\widehat{x}$ for every $x_0 \in H$. -/
theorem remark_3_2_ii_contractiveQ {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ γ δ : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ : γ < 2 / μ) (hδ : 0 < δ)
    {f : H → ℝ} {gradF : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad μ f gradF)
    {Qtilde : H → H} (hQtilde : LipschitzWith 1 Qtilde) :
    let Q : H → H := fun x ↦ (1 + δ)⁻¹ • Qtilde x
    let Jtilde : H → H := fun x ↦ (1 / 2 : ℝ) • (x + Q x)
    let Atilde : H → Set H :=
      MonotoneOperator.opAdd (MonotoneOperator.opInv (MonotoneOperator.ofFun Jtilde))
        (MonotoneOperator.ofFun (-id))
    let B : H → Set H :=
      MonotoneOperator.opAdd Atilde (MonotoneOperator.ofFun fun x ↦ -((δ / (2 + δ)) • x))
    MonotoneOperator.IsMaximalMonotone B ∧
      Atilde = MonotoneOperator.opAdd B (MonotoneOperator.ofFun fun x ↦ (δ / (2 + δ)) • x) ∧
      MonotoneOperator.IsSetStronglyMonotone (δ / (2 + δ)) Atilde ∧
      ∃! xHat : H,
        xHat ∈ MonotoneOperator.zeroSet
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun gradF)
            (MonotoneOperator.opSmul γ⁻¹ Atilde)) ∧
        ∀ x₀ : H, Tendsto (fun n ↦ toWeakSpace ℝ H (pnpForwardBackwardSeq Jtilde gradF γ x₀ n))
          atTop (𝓝 (toWeakSpace ℝ H xHat)) := by
  dsimp only
  let Q : H → H := fun x ↦ (1 + δ)⁻¹ • Qtilde x
  let Atilde : H → Set H := opFromNonexpansive Q
  let B : H → Set H :=
    MonotoneOperator.opAdd Atilde (MonotoneOperator.ofFun fun x ↦ -((δ / (2 + δ)) • x))
  have hB_max : MonotoneOperator.IsMaximalMonotone B :=
    isMaximalMonotone_contractive_shift hδ hQtilde
  have hAtilde_decomp :
      Atilde = MonotoneOperator.opAdd B (MonotoneOperator.ofFun fun x ↦ (δ / (2 + δ)) • x) := by
    funext x; ext v
    simp only [B, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff]
    constructor
    · intro hv
      refine ⟨v + -((δ / (2 + δ)) • x), ⟨v, hv, -((δ / (2 + δ)) • x), rfl, rfl⟩,
        (δ / (2 + δ)) • x, rfl, by abel⟩
    · rintro ⟨_, ⟨w, hw, _, rfl, rfl⟩, _, rfl, rfl⟩
      rwa [show w + -((δ / (2 + δ)) • x) + (δ / (2 + δ)) • x = w by abel]
  have h2δ_pos : 0 < 2 + δ := by linarith
  have hAtilde_strong : MonotoneOperator.IsSetStronglyMonotone (δ / (2 + δ)) Atilde := by
    rw [hAtilde_decomp]
    rintro x y _ _ ⟨u, hu, _, rfl, rfl⟩ ⟨v, hv, _, rfl, rfl⟩
    have hB_ineq := hB_max.isSetMonotone hu hv
    rw [show (u + (δ / (2 + δ)) • x) - (v + (δ / (2 + δ)) • y) =
        (u - v) + (δ / (2 + δ)) • (x - y) by rw [smul_sub]; abel,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hQ_lip : LipschitzWith 1 Q := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Q, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr h1δ_pos.le)]
    have h2 : ‖Qtilde x - Qtilde y‖ ≤ ‖x - y‖ := by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hQtilde.dist_le_mul x y
    calc (1 + δ)⁻¹ * ‖Qtilde x - Qtilde y‖ ≤ 1 * ‖x - y‖ :=
          mul_le_mul (inv_le_one_of_one_le₀ (by linarith)) h2 (norm_nonneg _) zero_le_one
      _ = ‖x - y‖ := one_mul _
  have hgrad_mono : IsMonotoneOperator gradF :=
    (isCocoercive_inv_of_convexOn_hasLipschitzGrad hμ hf_conv hf_smooth).isMonotoneOperator
      (inv_nonneg.mpr hμ.le)
  have hm_pos : 0 < γ⁻¹ * (δ / (2 + δ)) := mul_pos (inv_pos.mpr hγ0) (div_pos hδ h2δ_pos)
  have hM_strong : MonotoneOperator.IsSetStronglyMonotone (γ⁻¹ * (δ / (2 + δ)))
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun gradF)
        (MonotoneOperator.opSmul γ⁻¹ Atilde)) := by
    have hscaled := hAtilde_strong.opSmul (inv_pos.mpr hγ0).le
    rintro x y _ _ ⟨_, rfl, u, hu, rfl⟩ ⟨_, rfl, v, hv, rfl⟩
    have hg : 0 ≤ ⟪x - y, gradF x - gradF y⟫_ℝ := by rw [real_inner_comm]; exact hgrad_mono x y
    have ha := hscaled hu hv
    rw [show (gradF x + u) - (gradF y + v) = (gradF x - gradF y) + (u - v) by abel,
      inner_add_right]
    linarith
  exact ⟨hB_max, hAtilde_decomp, hAtilde_strong,
    existsUnique_zero_add_opSmul_of_isSetStronglyMonotone
      hμ hγ0 hγ hm_pos hf_conv hf_smooth hQ_lip hM_strong⟩

/-- **Non-potential maximally monotone operator**: on $\mathbb{R}^2$, the $90^\circ$ orthogonal
rotation network $Q(x_0, x_1) = (-x_1, x_0)$ is a $1$-Lipschitz linear feedforward network whose
induced operator $\widetilde{A} = \bigl(\frac{\mathrm{Id} + Q}{2}\bigr)^{-1} - \mathrm{Id}$ is a
stationary maximally monotone operator ($x \mapsto \{(x_1, -x_0)\}$), yet $\widetilde{A}$ is not
cyclically monotone and cannot equal the subdifferential $\partial \varphi$ of any function
$\varphi : \mathbb{R}^2 \to \overline{\mathbb{R}}$. -/
theorem remark_3_2_iii_not_subdifferential :
    ∃ Q : FeedforwardNet (EuclideanSpace ℝ (Fin 2)) 1,
      LipschitzWith 1 Q.eval ∧
      let Atilde := opFromNonexpansive Q.eval
      IsStationaryMMO (fun _ : Fin 2 ↦ ℝ) Atilde ∧
      ¬ ∃ φ : EuclideanSpace ℝ (Fin 2) → EReal,
        Atilde = TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) φ := by
  let H₂ := EuclideanSpace ℝ (Fin 2)
  let Rmat : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let W : H₂ →L[ℝ] H₂ := NeuralNetwork.matrixToEuclideanCLM Rmat
  let net : NeuralNetwork.HilbertNN 1 (fun _ ↦ H₂) :=
    ⟨fun _ ↦ { weight := W, bias := 0, activation := id }⟩
  let Q := FeedforwardNet.ofSameSpace H₂ 1 net
  have hQ_eval : ∀ x : H₂, Q.eval x = WithLp.toLp 2 ![-x 1, x 0] := fun x ↦ by
    change W x + 0 = WithLp.toLp 2 ![-x 1, x 0]
    ext i
    fin_cases i
    · change ∑ j : Fin 2, Rmat 0 j * x j + 0 = -x 1
      simp [Rmat, Fin.sum_univ_two]
    · change ∑ j : Fin 2, Rmat 1 j * x j + 0 = x 0
      simp [Rmat, Fin.sum_univ_two]
  have hQ_lip : LipschitzWith 1 Q.eval := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hQ_eval x, hQ_eval y, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change (-x 1 - -y 1) ^ 2 + (x 0 - y 0) ^ 2 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
    have hsq : (-x 1 - -y 1) ^ 2 + (x 0 - y 0) ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      ring
    exact hsq.le
  let Bmat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  let B : H₂ →L[ℝ] H₂ := NeuralNetwork.matrixToEuclideanCLM Bmat
  have hB_eval : ∀ x : H₂, B x = WithLp.toLp 2 ![x 1, -x 0] := fun x ↦ by
    ext i
    fin_cases i
    · change ∑ j : Fin 2, Bmat 0 j * x j = x 1
      simp [Bmat, Fin.sum_univ_two]
    · change ∑ j : Fin 2, Bmat 1 j * x j = -x 0
      simp [Bmat, Fin.sum_univ_two]
  have hAtilde_eq : opFromNonexpansive Q.eval = MonotoneOperator.ofFun B := by
    funext x
    ext y
    rw [mem_opFromNonexpansive_iff_eq, MonotoneOperator.mem_ofFun_iff, hQ_eval, hB_eval]
    constructor
    · intro hy
      have h0 : y 0 = x 0 + (x 1 + y 1) := by
        have h := congrArg (fun v : H₂ ↦ v 0) hy
        change y 0 = x 0 - -(x 1 + y 1) at h
        linarith
      have h1 : y 1 = x 1 - (x 0 + y 0) := by
        have h := congrArg (fun v : H₂ ↦ v 1) hy
        change y 1 = x 1 - (x 0 + y 0) at h
        exact h
      ext i
      fin_cases i
      · change y 0 = x 1
        linarith
      · change y 1 = -x 0
        linarith
    · intro hy
      rw [hy]
      ext i
      fin_cases i
      · change x 1 = x 0 - -(x 1 + -x 0); ring
      · change -x 0 = x 1 - (x 0 + x 1); ring
  have hB_skew : B.adjoint = -B := by
    rw [show B = NeuralNetwork.matrixToEuclideanCLM Bmat from rfl, adjoint_matrixToEuclideanCLM]
    have h00 : Bmat 0 0 = 0 := rfl
    have h01 : Bmat 0 1 = 1 := rfl
    have h10 : Bmat 1 0 = -1 := rfl
    have h11 : Bmat 1 1 = 0 := rfl
    ext x i
    rw [neg_apply, PiLp.neg_apply, NeuralNetwork.matrixToEuclideanCLM_apply,
      NeuralNetwork.matrixToEuclideanCLM_apply]
    fin_cases i
    · rw [Fin.sum_univ_two, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply]
      change Bmat 0 0 * x 0 + Bmat 1 0 * x 1 = -(Bmat 0 0 * x 0 + Bmat 0 1 * x 1)
      rw [h00, h10, h01]
      ring
    · rw [Fin.sum_univ_two, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply]
      change Bmat 0 1 * x 0 + Bmat 1 1 * x 1 = -(Bmat 1 0 * x 0 + Bmat 1 1 * x 1)
      rw [h01, h11, h10]
      ring
  have hstat : IsStationaryMMO (fun _ : Fin 2 ↦ ℝ) (opFromNonexpansive Q.eval) := by
    rw [hAtilde_eq]
    have h := example_2_9 (H := fun _ : Fin 2 ↦ ℝ) B (Or.inr (Or.inl hB_skew)) 0
    simpa only [add_zero] using h
  refine ⟨Q, hQ_lip, hstat, ?_⟩
  rintro ⟨φ, hφ⟩
  let p₀ : H₂ := WithLp.toLp 2 ![0, 0]
  let p₁ : H₂ := WithLp.toLp 2 ![1, 0]
  let p₂ : H₂ := WithLp.toLp 2 ![0, 1]
  have hp₀ : B p₀ ∈ TauCeti.subdifferential (innerₗ H₂) φ p₀ := by
    rw [← hφ, hAtilde_eq, MonotoneOperator.mem_ofFun_iff]
  have hp₁ : B p₁ ∈ TauCeti.subdifferential (innerₗ H₂) φ p₁ := by
    rw [← hφ, hAtilde_eq, MonotoneOperator.mem_ofFun_iff]
  have hp₂ : B p₂ ∈ TauCeti.subdifferential (innerₗ H₂) φ p₂ := by
    rw [← hφ, hAtilde_eq, MonotoneOperator.mem_ofFun_iff]
  have hp₀_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₂) hp₀
  have hp₁_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₂) hp₁
  have hp₂_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₂) hp₂
  have hr02 : (φ p₀).toReal ≤ (φ p₂).toReal := by
    have h := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂) hp₀ hp₂_top
    have hinner : ⟪p₂ - p₀, B p₀⟫_ℝ = 0 := by
      rw [hB_eval, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        p₀, p₂]
      norm_num
    rw [innerₗ_apply_apply, hinner] at h
    linarith
  have hr21 : (φ p₂).toReal + 1 ≤ (φ p₁).toReal := by
    have h := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂) hp₂ hp₁_top
    have hinner : ⟪p₁ - p₂, B p₂⟫_ℝ = 1 := by
      rw [hB_eval, PiLp.inner_apply, Fin.sum_univ_two]
      change (WithLp.toLp 2 ![p₂.ofLp 1, -p₂.ofLp 0]).ofLp 0 * (p₁.ofLp 0 - p₂.ofLp 0) +
        (WithLp.toLp 2 ![p₂.ofLp 1, -p₂.ofLp 0]).ofLp 1 * (p₁.ofLp 1 - p₂.ofLp 1) = 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, p₁, p₂]
      norm_num
    rw [innerₗ_apply_apply, hinner] at h
    linarith
  have hr10 : (φ p₁).toReal ≤ (φ p₀).toReal := by
    have h := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂) hp₁ hp₀_top
    have hinner : ⟪p₀ - p₁, B p₁⟫_ℝ = 0 := by
      rw [hB_eval, PiLp.inner_apply, Fin.sum_univ_two]
      change (WithLp.toLp 2 ![p₁.ofLp 1, -p₁.ofLp 0]).ofLp 0 * (p₀.ofLp 0 - p₁.ofLp 0) +
        (WithLp.toLp 2 ![p₁.ofLp 1, -p₁.ofLp 0]).ofLp 1 * (p₀.ofLp 1 - p₁.ofLp 1) = 0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, p₀, p₁]
      norm_num
    rw [innerₗ_apply_apply, hinner] at h
    linarith
  linarith

/-- Nonexpansive operators satisfy the $0$-demicontractivity inequality
$\|Q x - y\|^2 \le \|x - y\|^2$ at every fixed point $y \in \mathrm{Fix}(Q)$ (connecting
$1/2$-averaged resolvent steps to the RED-PRO framework). -/
theorem demicontractive_zero_of_lipschitzWith_one {H : Type*}
    [NormedAddCommGroup H]
    {Q : H → H} (hQ : LipschitzWith 1 Q) {x y : H} (hy : Q y = y) :
    ‖Q x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have hd : ‖Q x - y‖ ≤ ‖x - y‖ := by
    have h := hQ.dist_le_mul x y
    rw [hy] at h
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using h
  exact pow_le_pow_left₀ (norm_nonneg _) hd 2

end Remark32Criteria

/-! ### Unfolded $N$-Step FB Network and Least-Squares Data Fidelity -/

section UnfoldedAndLeastSquares

/-- Unfolded $N$-step forward-backward operator $x_0 \mapsto x_N$. -/
def unfoldedFB {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Jtilde gradF : H → H) (γ : ℝ) (N : ℕ) (x : H) : H :=
  pnpForwardBackwardSeq Jtilde gradF γ x N

/-- Definitional unfolding of `unfoldedFB`. -/
theorem unfoldedFB_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Jtilde gradF : H → H) (γ : ℝ) (N : ℕ) (x : H) :
    unfoldedFB Jtilde gradF γ N x = pnpForwardBackwardSeq Jtilde gradF γ x N := rfl

/-- Pointwise evaluation formula for `unfoldedFB`. -/
@[simp, grind =]
theorem unfoldedFB_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Jtilde gradF : H → H) (γ : ℝ) (N : ℕ) (x : H) :
    unfoldedFB Jtilde gradF γ N x = pnpForwardBackwardSeq Jtilde gradF γ x N := rfl

/-- Zero-step unfolded forward-backward map equals the identity. -/
@[simp, grind =]
theorem unfoldedFB_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Jtilde gradF : H → H) (γ : ℝ) (x : H) :
    unfoldedFB Jtilde gradF γ 0 x = x := rfl

/-- Recursive step of the unfolded forward-backward map at depth `N + 1`. -/
@[simp, grind =]
theorem unfoldedFB_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Jtilde gradF : H → H) (γ : ℝ) (N : ℕ) (x : H) :
    unfoldedFB Jtilde gradF γ (N + 1) x =
      Jtilde (unfoldedFB Jtilde gradF γ N x - γ • gradF (unfoldedFB Jtilde gradF γ N x)) := rfl

/-- **Global nonexpansiveness of the unfolded $N$-step PnP-FB network**: under the assumptions of
`proposition_3_1` (with $1$-Lipschitz $\widetilde{J}$), `unfoldedFB Jtilde gradF γ N` is
$1$-Lipschitz for every $N \in \mathbb{N}$. -/
theorem unfoldedFB_lipschitzWith_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ γ : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ : γ < 2 / μ) {f : H → ℝ} {gradF : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad μ f gradF)
    {Jtilde : H → H} (hJtilde : LipschitzWith 1 Jtilde) (N : ℕ) :
    LipschitzWith 1 (unfoldedFB Jtilde gradF γ N) := by
  have hG_lip : LipschitzWith 1 (fun x ↦ x - γ • gradF x) :=
    (isAveraged_sub_smul_grad hμ hγ0 hγ hf_conv hf_smooth).lipschitzWith_one
  let T : H → H := fun x ↦ Jtilde (x - γ • gradF x)
  have hT_lip : LipschitzWith 1 T := hJtilde.comp hG_lip |>.weaken (by norm_num)
  induction N with
  | zero =>
    rw [show unfoldedFB Jtilde gradF γ 0 = id from rfl]
    exact LipschitzWith.id
  | succ N ih =>
    have heq : unfoldedFB Jtilde gradF γ (N + 1) = T ∘ unfoldedFB Jtilde gradF γ N := rfl
    rw [heq]
    simpa only [one_mul] using hT_lip.comp ih

/-- Least-squares data-fidelity functional $f(x) = \frac{1}{2}\|A_{\mathrm{obs}} x - z\|^2$. -/
noncomputable def lsDataFit {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (A_obs : H →L[ℝ] G) (z : G) (x : H) : ℝ :=
  (1 / 2 : ℝ) * ‖A_obs x - z‖ ^ 2

/-- Definitional unfolding of `lsDataFit`. -/
theorem lsDataFit_def {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (A_obs : H →L[ℝ] G) (z : G) (x : H) :
    lsDataFit A_obs z x = (1 / 2 : ℝ) * ‖A_obs x - z‖ ^ 2 := rfl

/-- Pointwise evaluation formula for `lsDataFit`. -/
@[simp, grind =]
theorem lsDataFit_apply {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (A_obs : H →L[ℝ] G) (z : G) (x : H) :
    lsDataFit A_obs z x = (1 / 2 : ℝ) * ‖A_obs x - z‖ ^ 2 := rfl

/-- Convexity of the least-squares data-fidelity functional $x \mapsto \frac{1}{2}\|A x - z\|^2$
on $H$. -/
theorem convexOn_lsDataFit {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (A_obs : H →L[ℝ] G) (z : G) :
    ConvexOn ℝ Set.univ (lsDataFit A_obs z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [lsDataFit_apply, smul_eq_mul]
  have ha_eq : a = 1 - b := by linarith
  have hcomb : A_obs (a • x + b • y) - z = (1 - b) • (A_obs x - z) + b • (A_obs y - z) := by
    have hz : z = (1 - b) • z + b • z := by rw [← add_smul, sub_add_cancel, one_smul]
    rw [map_add, map_smul, map_smul, ha_eq]
    calc (1 - b) • A_obs x + b • A_obs y - z
        = (1 - b) • A_obs x + b • A_obs y - ((1 - b) • z + b • z) := by rw [← hz]
      _ = (1 - b) • (A_obs x - z) + b • (A_obs y - z) := by rw [smul_sub, smul_sub]; abel
  rw [hcomb, norm_one_sub_smul_add_smul_sq, ← ha_eq]
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖(A_obs x - z) - (A_obs y - z)‖)]

/-- Smoothness of the least-squares data-fidelity functional:
$x \mapsto \frac{1}{2}\|A_{\mathrm{obs}} x - z\|^2$ has gradient
$x \mapsto A_{\mathrm{obs}}^*(A_{\mathrm{obs}} x - z)$ with Lipschitz constant
$\|A_{\mathrm{obs}}\|^2$. -/
theorem hasLipschitzGrad_lsDataFit {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace H] [CompleteSpace G]
    (A_obs : H →L[ℝ] G) (z : G) :
    TauCeti.HasLipschitzGrad (‖A_obs‖ ^ 2) (lsDataFit A_obs z)
      (fun x ↦ A_obs.adjoint (A_obs x - z)) := by
  refine ⟨sq_nonneg _, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hg : HasFDerivAt (fun w : H ↦ A_obs w - z) A_obs x := A_obs.hasFDerivAt.sub_const z
    have hn : HasFDerivAt (fun u : G ↦ ‖u‖ ^ 2) (2 • innerSL ℝ (A_obs x - z)) (A_obs x - z) :=
      (hasStrictFDerivAt_norm_sq (A_obs x - z)).hasFDerivAt
    refine ((hn.comp x hg).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, Pi.smul_apply,
      nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, smul_eq_mul]
    calc (1 / 2 : ℝ) * (2 * ⟪A_obs x - z, A_obs v⟫_ℝ)
        = ⟪A_obs v, A_obs x - z⟫_ℝ := by rw [real_inner_comm]; ring
      _ = ⟪v, A_obs.adjoint (A_obs x - z)⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right A_obs v (A_obs x - z)).symm
      _ = ⟪A_obs.adjoint (A_obs x - z), v⟫_ℝ := real_inner_comm _ _
  · have hdiff : A_obs.adjoint (A_obs x - z) - A_obs.adjoint (A_obs y - z) =
        A_obs.adjoint (A_obs (x - y)) := by
      rw [← map_sub, show (A_obs x - z) - (A_obs y - z) = A_obs (x - y) by rw [map_sub]; abel]
    rw [hdiff]
    calc ‖A_obs.adjoint (A_obs (x - y))‖
        ≤ ‖A_obs.adjoint‖ * ‖A_obs (x - y)‖ := A_obs.adjoint.le_opNorm _
      _ = ‖A_obs‖ * ‖A_obs (x - y)‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖A_obs‖ * (‖A_obs‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (A_obs.le_opNorm _) (norm_nonneg _)
      _ = ‖A_obs‖ ^ 2 * ‖x - y‖ := by ring

/-- Affine representation of the least-squares gradient step:
$x - \gamma A_{\mathrm{obs}}^*(A_{\mathrm{obs}} x - z) =
(\mathrm{Id} - \gamma A_{\mathrm{obs}}^* A_{\mathrm{obs}}) x + \gamma A_{\mathrm{obs}}^* z$. -/
theorem sub_smul_grad_lsDataFit_eq {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace H] [CompleteSpace G]
    (A_obs : H →L[ℝ] G) (z : G) (γ : ℝ) (x : H) :
    x - γ • A_obs.adjoint (A_obs x - z) =
      (ContinuousLinearMap.id ℝ H - γ • A_obs.adjoint.comp A_obs) x + γ • A_obs.adjoint z := by
  simp only [FunLike.coe_sub, ContinuousLinearMap.id_apply,
    FunLike.coe_smul, ContinuousLinearMap.comp_apply, Pi.sub_apply, Pi.smul_apply,
    map_sub, smul_sub]
  abel

/-- Self-adjointness of the linear operator
$\mathrm{Id} - \gamma A_{\mathrm{obs}}^* A_{\mathrm{obs}}$ appearing in the unfolded least-squares
forward-backward network. -/
theorem isSelfAdjoint_id_sub_smul_adjoint_comp {H G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace H] [CompleteSpace G]
    (A_obs : H →L[ℝ] G) (γ : ℝ) :
    IsSelfAdjoint (ContinuousLinearMap.id ℝ H - γ • A_obs.adjoint.comp A_obs) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪(ContinuousLinearMap.id ℝ H - γ • A_obs.adjoint.comp A_obs) x, y⟫_ℝ =
    ⟪x, (ContinuousLinearMap.id ℝ H - γ • A_obs.adjoint.comp A_obs) y⟫_ℝ
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.comp_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]

end UnfoldedAndLeastSquares

/-! ### Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Intended-domain non-vacuity witness**: on $H = \mathbb{R}^2$, for the quadratic least-squares
objective $f(x) = \frac{1}{2}\|x - z\|^2$ with nonzero observation $z = (2, 0)$ ($\mu = 1$,
$\tau = 1$, $\gamma = 1$) and a nontrivial $2$-layer `groupSort2` feedforward neural network $Q$,
all hypotheses of `proposition_3_1` hold, the zero set $\mathcal{S}_1$ is a nonzero singleton
$\{\widehat{x}\}$, and `pnpForwardBackwardSeq` converges weakly to $\widehat{x}$ from every
$x_0 \in \mathbb{R}^2$. -/
theorem exists_nontrivial_proposition_3_1_witness :
    ∃ (A_obs : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (z : EuclideanSpace ℝ (Fin 2))
      (Q : FeedforwardNet (EuclideanSpace ℝ (Fin 2)) 2),
      A_obs ≠ 0 ∧ z ≠ 0 ∧ Q.eval ≠ 0 ∧
      let f : EuclideanSpace ℝ (Fin 2) → ℝ := lsDataFit A_obs z
      let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun x ↦ A_obs.adjoint (A_obs x - z)
      let Jtilde : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun x ↦ (1 / 2 : ℝ) • (x + Q.eval x)
      let Atilde : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
        MonotoneOperator.opAdd (MonotoneOperator.opInv (MonotoneOperator.ofFun Jtilde))
          (MonotoneOperator.ofFun (-id))
      ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad 1 f gradF ∧
      LipschitzWith 1 Q.eval ∧
      ∃! xHat : EuclideanSpace ℝ (Fin 2),
        xHat ≠ 0 ∧
        xHat ∈ MonotoneOperator.zeroSet
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun gradF)
            (MonotoneOperator.opSmul (1 : ℝ)⁻¹ Atilde)) ∧
        ∀ x₀ : EuclideanSpace ℝ (Fin 2),
          Tendsto (fun n ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))
            (pnpForwardBackwardSeq Jtilde gradF 1 x₀ n))
            atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) xHat)) := by
  let H₂ := EuclideanSpace ℝ (Fin 2)
  let A_obs : H₂ →L[ℝ] H₂ := ContinuousLinearMap.id ℝ H₂
  let z : H₂ := WithLp.toLp 2 ![2, 0]
  have hA_ne : A_obs ≠ 0 := by
    intro h0
    have h1 : A_obs (WithLp.toLp 2 ![1, 0]) = 0 := by rw [h0]; rfl
    have h2 : (A_obs (WithLp.toLp 2 ![1, 0])) 0 = 1 := rfl
    rw [h1] at h2
    norm_num at h2
  have hz_ne : z ≠ 0 := by
    intro h0
    have h2 : z 0 = 2 := rfl
    rw [h0] at h2
    norm_num at h2
  let W₁ : H₂ →L[ℝ] H₂ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H₂
  let W₂ : H₂ →L[ℝ] H₂ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H₂
  let b₁ : H₂ := WithLp.toLp 2 ![1, 0]
  let net : NeuralNetwork.HilbertNN 2 (fun _ ↦ H₂) :=
    ⟨fun m ↦ match m with
      | ⟨0, _⟩ => { weight := W₁, bias := b₁, activation := NeuralNetwork.groupSort2 1 }
      | ⟨1, _⟩ => { weight := W₂, bias := 0, activation := id }⟩
  let Q := FeedforwardNet.ofSameSpace H₂ 2 net
  have hW_norm : ‖W₁‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound W₁ (by norm_num) fun x ↦ ?_
    simp [W₁, norm_smul]
  have hQ_lip : LipschitzWith 1 Q.eval := by
    refine proposition_A_1_i Q (fun m ↦ ?_) ?_
    · fin_cases m
      · exact ⟨1, NeuralNetwork.isNonexpansiveAveraged_one_of_lipschitzWith
          (NeuralNetwork.lipschitzWith_one_groupSort2 1)⟩
      · exact ⟨0, NeuralNetwork.isNonexpansiveAveraged_id ⟨le_rfl, zero_le_one⟩⟩
    · rw [Fin.prod_univ_two]
      exact (mul_le_mul hW_norm hW_norm (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hQ_ne : Q.eval ≠ 0 := by
    intro h0
    have hval0 : (Q.eval 0) 0 = 0 := by rw [h0]; rfl
    have hsort : NeuralNetwork.groupSort2 1 b₁ = b₁ := by
      ext i; fin_cases i
      · simpa [b₁] using NeuralNetwork.groupSort2_even 1 b₁ 0
      · simpa [b₁] using NeuralNetwork.groupSort2_odd 1 b₁ 0
    have hval : (Q.eval 0) 0 = 1 / 2 := by
      change (W₂ (NeuralNetwork.groupSort2 1 (W₁ 0 + b₁)) + 0) 0 = 1 / 2
      rw [map_zero, zero_add, hsort, add_zero]
      change ((1 / 2 : ℝ) • b₁) 0 = 1 / 2
      change (1 / 2 : ℝ) * b₁ 0 = 1 / 2
      have hb1 : b₁ 0 = 1 := rfl
      rw [hb1]
      norm_num
    linarith
  have hf_conv : ConvexOn ℝ Set.univ (lsDataFit A_obs z) := convexOn_lsDataFit A_obs z
  have hf_smooth : TauCeti.HasLipschitzGrad 1 (lsDataFit A_obs z)
      (fun x ↦ A_obs.adjoint (A_obs x - z)) := by
    have hs := hasLipschitzGrad_lsDataFit A_obs z
    rwa [show ‖A_obs‖ ^ 2 = 1 by simp [A_obs]] at hs
  have hf_strong : StrongConvexOn Set.univ 1 (lsDataFit A_obs z) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [lsDataFit_apply, A_obs, ContinuousLinearMap.id_apply, smul_eq_mul]
    have ha_eq : a = 1 - b := by linarith
    have hcomb : (a • x + b • y) - z = (1 - b) • (x - z) + b • (y - z) := by
      have hz : z = (1 - b) • z + b • z := by rw [← add_smul, sub_add_cancel, one_smul]
      rw [ha_eq]
      calc (1 - b) • x + b • y - z = (1 - b) • x + b • y - ((1 - b) • z + b • z) := by rw [← hz]
        _ = (1 - b) • (x - z) + b • (y - z) := by rw [smul_sub, smul_sub]; abel
    have hdiff : (x - z) - (y - z) = x - y := by abel
    rw [hcomb, norm_one_sub_smul_add_smul_sq, hdiff, ← ha_eq]
    ring_nf
    exact le_rfl
  obtain ⟨xHat, ⟨hxHat_mem, hxHat_lim⟩, hxHat_uniq⟩ :=
    remark_3_2_ii_strongConvex one_pos one_pos (by norm_num) one_pos
      hf_conv hf_strong hf_smooth hQ_lip
  have hxHat_ne : xHat ≠ 0 := by
    rintro rfl
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff] at hxHat_mem
    rcases hxHat_mem with ⟨_, rfl, u, hu, heq⟩
    simp only [MonotoneOperator.mem_opSmul_iff, inv_one, one_smul] at hu
    rcases hu with ⟨w, hw, rfl⟩
    have hw_mem : w ∈ opFromNonexpansive Q.eval 0 := by
      simpa only [opFromNonexpansive_def] using hw
    rw [mem_opFromNonexpansive_iff_eq, zero_add] at hw_mem
    have hgrad0 : A_obs.adjoint (A_obs 0 - z) = -z := by
      simp only [A_obs, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, zero_sub]
    dsimp only at heq
    rw [hgrad0] at heq
    have hw_eq : w = z := by calc w = (-z + w) + z := by abel
      _ = z := by rw [heq, zero_add]
    rw [hw_eq] at hw_mem
    have hWz_eq : W₁ z + b₁ = z := by
      ext i
      fin_cases i
      · change ((1 / 2 : ℝ) * (2 : ℝ) + 1) = 2; norm_num
      · change ((1 / 2 : ℝ) * (0 : ℝ) + 0) = 0; norm_num
    have hsort_z : NeuralNetwork.groupSort2 1 z = z := by
      ext i; fin_cases i
      · simpa [z] using NeuralNetwork.groupSort2_even 1 z 0
      · simpa [z] using NeuralNetwork.groupSort2_odd 1 z 0
    have hQz_0 : (Q.eval z) 0 = 1 := by
      change (W₂ (NeuralNetwork.groupSort2 1 (W₁ z + b₁)) + 0) 0 = 1
      rw [hWz_eq, hsort_z, add_zero]
      change ((1 / 2 : ℝ) • z) 0 = 1
      change (1 / 2 : ℝ) * z 0 = 1
      have hz2 : z 0 = 2 := rfl
      rw [hz2]
      norm_num
    have hz_0 : z 0 = -(Q.eval z) 0 := by
      rw [zero_sub] at hw_mem
      exact congrArg (fun v : H₂ ↦ v 0) hw_mem
    have hz2 : z 0 = 2 := rfl
    linarith
  refine ⟨A_obs, z, Q, hA_ne, hz_ne, hQ_ne, hf_conv, hf_smooth, hQ_lip,
    ⟨xHat, ⟨hxHat_ne, hxHat_mem, hxHat_lim⟩, fun y ⟨_, hy_mem, hy_lim⟩ ↦
      hxHat_uniq y ⟨hy_mem, hy_lim⟩⟩⟩

/-- **Stepsize sharpness witness**: on $H = \mathbb{R}$, for $f(x) = \frac{1}{2}x^2$ ($\mu = 1$),
$Q = \mathrm{Id}$ ($\widetilde{J} = \mathrm{Id}$, $\widetilde{A} = \{0\}$), and the critical
boundary stepsize $\gamma = 2 / \mu = 2$, the zero set $\mathcal{S}_2 = \{0\}$ is nonempty, yet
the PnP forward-backward sequence starting from $x_0 = 1$ equals $x_n = (-1)^n$ and fails to
converge weakly. -/
theorem exists_stepsize_sharpness_witness :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let gradF : ℝ → ℝ := id
    let Q : ℝ → ℝ := id
    let Jtilde : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) • (x + Q x)
    let Atilde : ℝ → Set ℝ :=
      MonotoneOperator.opAdd (MonotoneOperator.opInv (MonotoneOperator.ofFun Jtilde))
        (MonotoneOperator.ofFun (-id))
    ConvexOn ℝ Set.univ f ∧
    TauCeti.HasLipschitzGrad 1 f gradF ∧
    LipschitzWith 1 Q ∧
    (0 : ℝ) ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun gradF)
        (MonotoneOperator.opSmul (2 : ℝ)⁻¹ Atilde)) ∧
    (∀ n : ℕ, pnpForwardBackwardSeq Jtilde gradF 2 (1 : ℝ) n = (-1 : ℝ) ^ n) ∧
    ¬ ∃ xHat : ℝ, Tendsto (fun n ↦ toWeakSpace ℝ ℝ
      (pnpForwardBackwardSeq Jtilde gradF 2 (1 : ℝ) n))
      atTop (𝓝 (toWeakSpace ℝ ℝ xHat)) := by
  dsimp only
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  let gradF : ℝ → ℝ := id
  let Q : ℝ → ℝ := id
  let Jtilde : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) • (x + Q x)
  let Atilde : ℝ → Set ℝ :=
    MonotoneOperator.opAdd (MonotoneOperator.opInv (MonotoneOperator.ofFun Jtilde))
      (MonotoneOperator.ofFun (-id))
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    have hdiff : (1 - b) * (x ^ 2 / 2) + b * (y ^ 2 / 2) - ((1 - b) * x + b * y) ^ 2 / 2 =
        b * (1 - b) * (x - y) ^ 2 / 2 := by ring
    linarith [show 0 ≤ b * (1 - b) * (x - y) ^ 2 / 2 by
      have h1b : 0 ≤ 1 - b := by linarith
      positivity]
  have hf_smooth : TauCeti.HasLipschitzGrad 1 f gradF := by
    have hs := TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)
    rwa [show (fun x : ℝ ↦ ‖x‖ ^ 2 / 2) = f from funext fun x ↦ by
      rw [Real.norm_eq_abs, sq_abs]] at hs
  have h0_mem : (0 : ℝ) ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun gradF)
        (MonotoneOperator.opSmul (2 : ℝ)⁻¹ Atilde)) := by
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    refine ⟨0, rfl, 0, ⟨0, ?_, smul_zero _⟩, add_zero 0⟩
    simp only [Atilde, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_opInv_iff,
      MonotoneOperator.mem_ofFun_iff, Jtilde, Q, id_eq, Pi.neg_apply, neg_zero]
    exact ⟨0, by norm_num, 0, rfl, add_zero 0⟩
  have hseq : ∀ n : ℕ, pnpForwardBackwardSeq Jtilde gradF 2 (1 : ℝ) n = (-1 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pnpForwardBackwardSeq_succ, ih]; simp [Jtilde, Q, gradF]; ring
  refine ⟨hf_conv, hf_smooth, LipschitzWith.id, h0_mem, hseq, ?_⟩
  rintro ⟨xHat, hxHat⟩
  have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hxHat) (innerSL ℝ (1 : ℝ))
  have hxHat_eq : innerSL ℝ (1 : ℝ) xHat = xHat := by simp [innerSL_apply_apply]
  rw [hxHat_eq] at heval
  have hlim : Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ n) atTop (𝓝 xHat) :=
    heval.congr fun n ↦ by
      change innerSL ℝ (1 : ℝ) (pnpForwardBackwardSeq Jtilde gradF 2 1 n) = (-1 : ℝ) ^ n
      rw [hseq n]
      simp [innerSL_apply_apply]
  have ht_even : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have ht_odd : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hlim_even : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 xHat) :=
    (hlim.comp ht_even).congr fun k ↦ by
      change (-1 : ℝ) ^ (2 * k) = 1
      rw [pow_mul]
      norm_num
  have hlim_odd : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 xHat) :=
    (hlim.comp ht_odd).congr fun k ↦ by
      change (-1 : ℝ) ^ (2 * k + 1) = -1
      rw [pow_add, pow_one, pow_mul]
      norm_num
  have hc1 : (1 : ℝ) = xHat := tendsto_const_nhds_iff.mp hlim_even
  have hc2 : (-1 : ℝ) = xHat := tendsto_const_nhds_iff.mp hlim_odd
  linarith

end Witnesses

end Papers.arxiv_2012_13247
