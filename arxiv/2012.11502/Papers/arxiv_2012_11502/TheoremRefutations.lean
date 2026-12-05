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

public import PaperLib.Optimization.QuasiFejer.MetricSubregularity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Papers.arxiv_2012_11502.Algorithm
public import Papers.arxiv_2012_11502.ProblemFormulation
public import Papers.arxiv_2012_11502.ProximalQuadratic
public import Papers.arxiv_2012_11502.SaddleResidual
public import Papers.arxiv_2012_11502.TheoremRefutationHyps

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Formal Refutations of Literal Theorems 3.1 and 4.1

Formal refutation of literal Theorem 3.1 (`\label{gconv}`) and literal Theorem 4.1
(`\label{gconR}`) of `arXiv:2012.11502v1`
(`Majorized-spADM-minmax-Dec22.tex`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), together with standing-hypothesis non-vacuity
witnesses. The hypothesis bundles and Remark 3.1 (`\label{rem:3.1}`) parameter feasibility live in
`Papers.«arxiv-2012.11502».TheoremRefutationHyps` and are publicly re-exported here.

## Mathematical summary

For `X = Y = ℝ`, `f = g = 0`, the smooth bilinear coupling `K(x, y) = x * y` (`η₀ = 1`),
over-majorizing operators `Sf = Sg = 1000 • id`, proximal operators `S = T = 101 • id`, step size
`σ = 1 / 10`, and initial point `z0 = (1, 0) ∉ {(0, 0)}`:

1. Every standing and local hypothesis of Theorem 3.1 (`\label{gconv}`, `\label{K-cc}`,
   `\label{assu-K}`, `\label{ass-o}`, `\label{cond-2}`, `\label{eq:par}`, `\label{eq:hatsigma}`),
   Remark 3.1(a)–(c), and Theorem 4.1 (`\label{gconR}`, including local metric subregularity
   `\label{ass-MSR}` and `VariationalAnalysis.IsMetricallySubregularAt`) holds jointly.
2. Exact evaluation of `mspACM` reduces the update to the expanding similarity map
   `z^{k+1} = (a x^k - b y^k, b x^k + a y^k)` with `a = 4040099 / 4040100`, `b = 301 / 404010`, and
   `a ^ 2 + b ^ 2 = 1 + 979901 / 4040100 ^ 2 > 1`, so `‖z^k‖ → ∞`.
3. By equivalence of all norms on `WithLp 2 (ℝ × ℝ)`, `p (z^k - zBar) → ∞` for every vector-space
   norm `p` and every point `zBar`, refuting both monotone convergence in Theorem 3.1
   (`\label{gconv}`) and linear convergence in Theorem 4.1 (`\label{gconR}`).

## Main declarations

* In this module:
  `exists_witness_standing_theorem_3_1`, `exists_witness_standing_theorem_4_1`,
  `not_theorem_3_1_gconv`, `not_forall_theorem_3_1_gconv`, `not_theorem_4_1_gconR`,
  `not_forall_theorem_4_1_gconR`.
* Publicly re-exported from `Papers.«arxiv-2012.11502».TheoremRefutationHyps`:
  `SatisfiesTheorem31Hyps`, `satisfiesTheorem31Hyps_def`, `satisfiesTheorem31Hyps_iff`,
  `SatisfiesTheorem41Hyps`, `satisfiesTheorem41Hyps_def`, `satisfiesTheorem41Hyps_iff`, and
  `exists_sigma_literal_eq_par_and_hatsigma` (Remark 3.1 `\label{rem:3.1}` joint feasibility of
  `\label{cond-2}`, `\label{eq:par}`, and `\label{eq:hatsigma}`).

## Source correspondence

Anchored to `Majorized-spADM-minmax-Dec22.tex`
(`arXiv:2012.11502v1`):

* `\label{rem:3.1}`, `\label{cond-2}`, `\label{eq:par}`, `\label{eq:hatsigma}`:
  `exists_sigma_literal_eq_par_and_hatsigma` lives in
  `Papers.«arxiv-2012.11502».TheoremRefutationHyps` (publicly re-exported here).
* `\label{gconv}`, `\label{eq:par}`, `\label{eq:hatsigma}`: `SatisfiesTheorem31Hyps` lives in
  `Papers.«arxiv-2012.11502».TheoremRefutationHyps` (publicly re-exported here);
  `exists_witness_standing_theorem_3_1`, `not_theorem_3_1_gconv`, and `not_forall_theorem_3_1_gconv`
  live here.
* `\label{gconR}`, `\label{eq:para}`, `\label{eq:hatsigmaa}`, `\label{ass-MSR}`:
  `SatisfiesTheorem41Hyps` lives in `Papers.«arxiv-2012.11502».TheoremRefutationHyps` (publicly
  re-exported here); `exists_witness_standing_theorem_4_1`, `not_theorem_4_1_gconR`, and
  `not_forall_theorem_4_1_gconR` live here.

## Formalization notes

* Exact hypothesis bundles (`SatisfiesTheorem31Hyps`, `SatisfiesTheorem41Hyps`) and Remark 3.1
  parameter feasibility (`exists_sigma_literal_eq_par_and_hatsigma`) live in
  `Papers.«arxiv-2012.11502».TheoremRefutationHyps` and are publicly re-exported here.
* Formal refutations under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
  literal Theorem 3.1 (`\label{gconv}`) and literal Theorem 4.1 (`\label{gconR}`); see
  `Papers/arxiv-2012.11502/README.md`.
-/

public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2012_11502

/-! ### Arbitrary Vector-Space Norm Coercivity on Finite-Dimensional `ℝ ×_2 ℝ` -/

section NormEquivalence

private lemma exists_pos_mul_norm_le_seminorm (p : Seminorm ℝ (WithLp 2 (ℝ × ℝ)))
    (hp : ∀ w, p w = 0 → w = 0) :
    ∃ c > 0, ∀ w : WithLp 2 (ℝ × ℝ), c * ‖w‖ ≤ p w := by
  let e₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
  let e₂ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))
  have hdecomp (w : WithLp 2 (ℝ × ℝ)) : w = w.ofLp.1 • e₁ + w.ofLp.2 • e₂ := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [e₁, e₂]
  have hfst_le (w : WithLp 2 (ℝ × ℝ)) : |w.ofLp.1| ≤ ‖w‖ := by
    refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ (norm_nonneg w))
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hsnd_le (w : WithLp 2 (ℝ × ℝ)) : |w.ofLp.2| ≤ ‖w‖ := by
    refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ (norm_nonneg w))
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hp_bound (w : WithLp 2 (ℝ × ℝ)) : p w ≤ (p e₁ + p e₂) * ‖w‖ := by
    conv_lhs => rw [hdecomp w]
    calc p (w.ofLp.1 • e₁ + w.ofLp.2 • e₂)
        ≤ p (w.ofLp.1 • e₁) + p (w.ofLp.2 • e₂) := map_add_le_add p _ _
      _ = |w.ofLp.1| * p e₁ + |w.ofLp.2| * p e₂ := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖w‖ * p e₁ + ‖w‖ * p e₂ :=
          add_le_add (mul_le_mul_of_nonneg_right (hfst_le w) (apply_nonneg p e₁))
            (mul_le_mul_of_nonneg_right (hsnd_le w) (apply_nonneg p e₂))
      _ = (p e₁ + p e₂) * ‖w‖ := by ring
  have hp_cont : Continuous p := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (p e₁ + p e₂ + 1), div_pos hε (by linarith [apply_nonneg p e₁, apply_nonneg p e₂]),
      fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hy
    have hdiff1 : p y - p x ≤ p (y - x) := by
      have := map_add_le_add p (y - x) x
      rw [sub_add_cancel] at this
      linarith
    have hdiff2 : p x - p y ≤ p (y - x) := by
      have := map_add_le_add p (x - y) y
      rw [sub_add_cancel, ← neg_sub y x, map_neg_eq_map] at this
      linarith
    have hsub_le : p (y - x) < ε :=
      (hp_bound (y - x)).trans_lt <| by
        have h1 : (p e₁ + p e₂) * ‖y - x‖ ≤ (p e₁ + p e₂ + 1) * ‖y - x‖ := by
          nlinarith [norm_nonneg (y - x)]
        have h2 : (p e₁ + p e₂ + 1) * ‖y - x‖ < ε :=
          (lt_div_iff₀' (by linarith [apply_nonneg p e₁, apply_nonneg p e₂])).mp hy
        linarith
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have he₁_sph : e₁ ∈ Metric.sphere (0 : WithLp 2 (ℝ × ℝ)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [e₁]
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere (0 : WithLp 2 (ℝ × ℝ)) 1).exists_isMinOn ⟨e₁, he₁_sph⟩
      hp_cont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_mem
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
  have hc_pos : 0 < p u₀ := lt_of_le_of_ne (apply_nonneg p u₀) fun h0 ↦ hu₀_ne (hp u₀ h0.symm)
  refine ⟨p u₀, hc_pos, fun w ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hunit_mem : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : WithLp 2 (ℝ × ℝ)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_pos_iff.mpr hw).ne']
    have hmin := hu₀_min hunit_mem
    change p u₀ ≤ p (‖w‖⁻¹ • w) at hmin
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      ← mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr hw)] at hmin
    have hcancel : ‖w‖ * (‖w‖⁻¹ * p w) = p w := by
      rw [← mul_assoc, mul_inv_cancel₀ (norm_pos_iff.mpr hw).ne', one_mul]
    linarith

end NormEquivalence

/-! ### Explicit Counterexample and Refutations of Literal Theorems 3.1 and 4.1 -/

section Refutations

private def ceK : WithLp 2 (ℝ × ℝ) → ℝ := bilinearCoupling (.id ℝ ℝ)
private def ceSf : ℝ →L[ℝ] ℝ := (1000 : ℝ) • .id ℝ ℝ
private def ceSg : ℝ →L[ℝ] ℝ := (1000 : ℝ) • .id ℝ ℝ
private def ceS : ℝ →L[ℝ] ℝ := (101 : ℝ) • .id ℝ ℝ
private def ceT : ℝ →L[ℝ] ℝ := (101 : ℝ) • .id ℝ ℝ
private def cez0 : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))

private lemma ceK_eq_quad : ceK = quadBilinearCoupling 0 0 (.id ℝ ℝ) 0 0 :=
  funext fun w ↦ by simp [ceK, bilinearCoupling_apply, quadBilinearCoupling_apply]

private lemma contDiff_ceK : ContDiff ℝ (⊤ : WithTop ℕ∞) ceK := by
  have hbil : ceK = fun w : WithLp 2 (ℝ × ℝ) ↦
      ⟪(WithLp.fstL 2 ℝ ℝ ℝ) w, (WithLp.sndL 2 ℝ ℝ ℝ) w⟫_ℝ := by
    ext w; simp [ceK, bilinearCoupling_apply]
  rw [hbil]
  exact ((WithLp.fstL 2 ℝ ℝ ℝ).contDiff).inner ℝ ((WithLp.sndL 2 ℝ ℝ ℝ).contDiff)

private lemma ceSf_posdef : IsPosDefOp ceSf := isPosDefOp_id.smul_of_pos (by norm_num)
private lemma ceSg_posdef : IsPosDefOp ceSg := isPosDefOp_id.smul_of_pos (by norm_num)
private lemma ceS_posdef : IsPosDefOp ceS := isPosDefOp_id.smul_of_pos (by norm_num)
private lemma ceT_posdef : IsPosDefOp ceT := isPosDefOp_id.smul_of_pos (by norm_num)

private lemma isMajorized_ceK :
    IsMajorizedConvexConcaveOn (0 : ℝ → EReal) (0 : ℝ → EReal) Set.univ ceK ceSf ceSg := by
  have hbase := isMajorizedConvexConcaveOn_bilinearCoupling (0 : ℝ → EReal) (0 : ℝ → EReal)
    (.id ℝ ℝ)
  refine ⟨isOpen_univ, subset_univ _, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    ceSf_posdef.isPositive, ceSg_posdef.isPositive, fun x x' y h1 h2 ↦ ?_,
    fun x y y' h1 h2 ↦ ?_⟩
  · have h0 := hbase.majorized_left h1 h2
    simp only [zero_apply, inner_zero_left, mul_zero, add_zero] at h0
    dsimp only [ceK]
    linarith [ceSf_posdef.isPositive.inner_nonneg_left (x - x')]
  · have h0 := hbase.majorized_right h1 h2
    simp only [zero_apply, inner_zero_left, mul_zero, add_zero] at h0
    dsimp only [ceK]
    linarith [ceSg_posdef.isPositive.inner_nonneg_left (y - y')]

private lemma hasLip_ceK :
    HasLipschitzFDerivOn (0 : ℝ → EReal) (0 : ℝ → EReal) Set.univ ceK 1 :=
  hasLipschitzFDerivOn_bilinearCoupling 0 0 (.id ℝ ℝ) zero_lt_one ContinuousLinearMap.norm_id_le

private lemma prodMetricOp_ceSf_ceSg_eq :
    MonotoneOperator.prodMetricOp ceSf ceSg =
      (1000 : ℝ) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) := by
  ext w; apply WithLp.ofLp_injective 2
  ext <;> simp [ceSf, ceSg, MonotoneOperator.prodMetricOp_apply]

private lemma prodMetricOp_ceS_ceT_eq :
    MonotoneOperator.prodMetricOp ceS ceT =
      (101 : ℝ) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) := by
  ext w; apply WithLp.ofLp_injective 2
  ext <;> simp [ceS, ceT, MonotoneOperator.prodMetricOp_apply]

private lemma majorizedLipConst_ce : majorizedLipConst ceSf ceSg 1 = 1001 := by
  rw [majorizedLipConst_def, prodMetricOp_ceSf_ceSg_eq, norm_smul,
    Real.norm_of_nonneg (by norm_num), ContinuousLinearMap.norm_id]
  norm_num

private lemma clm_add_smul_id (r s : ℝ) :
    r • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) +
      s • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) =
    (r + s) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) := by
  ext w; apply WithLp.ofLp_injective 2
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_add,
    WithLp.ofLp_smul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring

private lemma clm_sub_smul_id (r s : ℝ) :
    r • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) -
      s • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) =
    (r - s) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) := by
  ext w; apply WithLp.ofLp_injective 2
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_sub,
    WithLp.ofLp_smul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; ring
  · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring

private lemma satisfiesTheorem31Hyps_ce :
    SatisfiesTheorem31Hyps (0 : ℝ → EReal) (0 : ℝ → EReal) Set.univ ceK
      ceSf ceSg ceS ceT 1 (1 / 10) cez0 := by
  have hST : IsSemiProximalPair ceSf ceSg ceS ceT :=
    ⟨ceS_posdef.isPositive, ceT_posdef.isPositive,
      ceS_posdef.add_of_isPositive_left ceSf_posdef.isPositive,
      ceT_posdef.add_of_isPositive_left ceSg_posdef.isPositive⟩
  have hΩ : (saddlePointSet (0 : ℝ → EReal) (0 : ℝ → EReal) ceK).Nonempty := by
    rw [ceK, saddlePointSet_zero_bilinearCoupling_id]
    exact ⟨0, rfl⟩
  have hsum_eq : MonotoneOperator.prodMetricOp ceS ceT + MonotoneOperator.prodMetricOp ceSf ceSg =
      (1101 : ℝ) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) := by
    rw [prodMetricOp_ceS_ceT_eq, prodMetricOp_ceSf_ceSg_eq, clm_add_smul_id]
    norm_num
  have hray_ge : 1101 ≤
      rayleighMin (MonotoneOperator.prodMetricOp ceS ceT +
        MonotoneOperator.prodMetricOp ceSf ceSg) := by
    rw [hsum_eq]
    refine le_csInf ⟨1101, cez0, fun h0 ↦ by
      have : (1 : ℝ) = 0 := congrArg (fun w : WithLp 2 (ℝ × ℝ) ↦ w.ofLp.1) h0
      norm_num at this, ?_⟩ ?_
    · dsimp only
      rw [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq, mul_div_cancel_right₀]
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [cez0]
    · rintro _ ⟨w, hw, rfl⟩
      dsimp only
      rw [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne']
  have hpar_Theta : IsPosDefOp (MonotoneOperator.prodMetricOp ceS ceT -
      ((majorizedLipConst ceSf ceSg 1 + 2) * (1 / 10)) •
        ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))) := by
    have heq : MonotoneOperator.prodMetricOp ceS ceT -
        ((majorizedLipConst ceSf ceSg 1 + 2) * (1 / 10)) •
          ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) =
        (7 / 10 : ℝ) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) := by
      rw [prodMetricOp_ceS_ceT_eq, majorizedLipConst_ce, clm_sub_smul_id]
      norm_num
    rw [heq]; exact isPosDefOp_id.smul_of_pos (by norm_num)
  have hpar_Sigma : IsPosDefOp (MonotoneOperator.prodMetricOp ceSf ceSg -
      ((6 : ℝ) * 1 * (1 / 10) / (1 - 2 * (1 / 10))) •
        ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))) := by
    have heq : MonotoneOperator.prodMetricOp ceSf ceSg -
        ((6 : ℝ) * 1 * (1 / 10) / (1 - 2 * (1 / 10))) •
          ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) =
        (3997 / 4 : ℝ) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) := by
      rw [prodMetricOp_ceSf_ceSg_eq, clm_sub_smul_id]
      norm_num
    rw [heq]; exact isPosDefOp_id.smul_of_pos (by norm_num)
  refine ⟨inGamma0_zero, inGamma0_zero, isMajorized_ceK, hasLip_ceK, hΩ,
    ⟨EReal.zero_ne_top, EReal.zero_ne_top⟩, hST, by norm_num, by norm_num, ?_, hpar_Theta,
    hpar_Sigma, contDiff_ceK, ceSf_posdef, ceSg_posdef, ceS_posdef, ceT_posdef⟩
  rw [majorizedLipConst_ce]
  have hsqrt2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num))]
  nlinarith

private lemma satisfiesTheorem41Hyps_ce :
    SatisfiesTheorem41Hyps (0 : ℝ → EReal) (0 : ℝ → EReal) Set.univ ceK
      ceSf ceSg ceS ceT 1 (1 / 10) cez0 := by
  refine ⟨satisfiesTheorem31Hyps_ce, fun zStar hzStar ↦ ?_⟩
  rw [ceK, saddlePointSet_zero_bilinearCoupling_id, mem_singleton_iff] at hzStar
  rw [hzStar]
  exact isLocallyMetricallySubregularAt_zero_bilinearCoupling_id

private lemma ceHalfStep_eq (z : WithLp 2 (ℝ × ℝ)) :
    mspACMHalfStep (0 : ℝ → EReal) (0 : ℝ → EReal) ceK ceSf ceSg (1 / 10) ceS ceT z =
      WithLp.toLp 2 (z.ofLp.1 - (1 / 2010 : ℝ) * z.ofLp.2,
        z.ofLp.2 + (1 / 2010 : ℝ) * z.ofLp.1) := by
  have hST : IsSemiProximalPair ceSf ceSg ceS ceT :=
    ⟨ceS_posdef.isPositive, ceT_posdef.isPositive,
      ceS_posdef.add_of_isPositive_left ceSf_posdef.isPositive,
      ceT_posdef.add_of_isPositive_left ceSg_posdef.isPositive⟩
  let hM : IsPosDefOp
      ((1 / 10 : ℝ) • MonotoneOperator.prodMetricOp ceSf ceSg +
        MonotoneOperator.prodMetricOp ceS ceT) :=
    add_comm (MonotoneOperator.prodMetricOp ceS ceT)
      ((1 / 10 : ℝ) • MonotoneOperator.prodMetricOp ceSf ceSg) ▸
      hST.isPosDefOp_prodMetricOp_add_smul ceSf_posdef.isPositive ceSg_posdef.isPositive
        (by norm_num)
  have hM_op : ((1 / 10 : ℝ) • MonotoneOperator.prodMetricOp ceSf ceSg +
      MonotoneOperator.prodMetricOp ceS ceT) =
      (201 : ℝ) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) := by
    rw [prodMetricOp_ceSf_ceSg_eq, prodMetricOp_ceS_ceT_eq, smul_smul, clm_add_smul_id]
    norm_num
  have hzero : (0 : ℝ →L[ℝ] ℝ).toLinearMap.IsSymmetric := ContinuousLinearMap.isPositive_zero.1
  rw [mspACMHalfStep_zero_eq ceSf_posdef.isPositive ceSg_posdef.isPositive hST (by norm_num)]
  apply hM.toContinuousLinearEquiv.injective
  rw [map_add, map_neg, map_smul, hM.toContinuousLinearEquiv.apply_symm_apply,
    IsPosDefOp.toContinuousLinearEquiv_apply, IsPosDefOp.toContinuousLinearEquiv_apply,
    hM_op, ceK_eq_quad, saddleGrad_def, pgradX_quadBilinearCoupling hzero hzero,
    pgradY_quadBilinearCoupling hzero hzero]
  apply WithLp.ofLp_injective 2
  simp only [smul_apply, ContinuousLinearMap.id_apply, zero_apply,
    ContinuousLinearMap.adjoint_id, zero_add, add_zero, sub_zero, WithLp.ofLp_add,
    WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.smul_mk]
  refine Prod.ext ?_ ?_
  · dsimp only; simp only [Prod.fst_add, Prod.fst_neg, Prod.smul_fst, smul_eq_mul]; ring
  · dsimp only; simp only [Prod.snd_add, Prod.snd_neg, Prod.smul_snd, smul_eq_mul]; ring

private lemma ceNextStep_eq (z : WithLp 2 (ℝ × ℝ)) :
    mspACMNextStep (0 : ℝ → EReal) (0 : ℝ → EReal) ceK ceSf ceSg (1 / 10) ceS ceT z =
      WithLp.toLp 2 ((4040099 / 4040100 : ℝ) * z.ofLp.1 - (301 / 404010 : ℝ) * z.ofLp.2,
        (301 / 404010 : ℝ) * z.ofLp.1 + (4040099 / 4040100 : ℝ) * z.ofLp.2) := by
  have hST : IsSemiProximalPair ceSf ceSg ceS ceT :=
    ⟨ceS_posdef.isPositive, ceT_posdef.isPositive,
      ceS_posdef.add_of_isPositive_left ceSf_posdef.isPositive,
      ceT_posdef.add_of_isPositive_left ceSg_posdef.isPositive⟩
  let hM : IsPosDefOp
      ((1 / 10 : ℝ) • MonotoneOperator.prodMetricOp ceSf ceSg +
        MonotoneOperator.prodMetricOp ceS ceT) :=
    add_comm (MonotoneOperator.prodMetricOp ceS ceT)
      ((1 / 10 : ℝ) • MonotoneOperator.prodMetricOp ceSf ceSg) ▸
      hST.isPosDefOp_prodMetricOp_add_smul ceSf_posdef.isPositive ceSg_posdef.isPositive
        (by norm_num)
  have hM_op : ((1 / 10 : ℝ) • MonotoneOperator.prodMetricOp ceSf ceSg +
      MonotoneOperator.prodMetricOp ceS ceT) =
      (201 : ℝ) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) := by
    rw [prodMetricOp_ceSf_ceSg_eq, prodMetricOp_ceS_ceT_eq, smul_smul, clm_add_smul_id]
    norm_num
  have hzero : (0 : ℝ →L[ℝ] ℝ).toLinearMap.IsSymmetric := ContinuousLinearMap.isPositive_zero.1
  rw [mspACMNextStep_zero_eq ceSf_posdef.isPositive ceSg_posdef.isPositive hST (by norm_num)]
  apply hM.toContinuousLinearEquiv.injective
  rw [hM.toContinuousLinearEquiv.apply_symm_apply, IsPosDefOp.toContinuousLinearEquiv_apply,
    hM_op, ceHalfStep_eq, prodMetricOp_ceSf_ceSg_eq, prodMetricOp_ceS_ceT_eq, ceK_eq_quad,
    saddleGrad_def, pgradX_quadBilinearCoupling hzero hzero,
    pgradY_quadBilinearCoupling hzero hzero]
  apply WithLp.ofLp_injective 2
  simp only [smul_apply, ContinuousLinearMap.id_apply, zero_apply,
    ContinuousLinearMap.adjoint_id, zero_add, add_zero, sub_zero, WithLp.ofLp_add,
    WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.smul_mk]
  refine Prod.ext ?_ ?_
  · dsimp only; simp only [Prod.fst_add, Prod.fst_neg, Prod.smul_fst, smul_eq_mul]; ring
  · dsimp only; simp only [Prod.snd_add, Prod.snd_neg, Prod.smul_snd, smul_eq_mul]; ring

private lemma norm_sq_ceIter (k : ℕ) :
    ‖mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) ceK ceSf ceSg (1 / 10) ceS ceT cez0 k‖ ^ 2 =
      ((4040099 / 4040100 : ℝ) ^ 2 + (301 / 404010 : ℝ) ^ 2) ^ k := by
  induction k with
  | zero =>
    rw [mspACMIter_zero, WithLp.prod_norm_sq_eq_of_L2]
    simp [cez0]
  | succ k ih =>
    set zk := mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) ceK ceSf ceSg (1 / 10) ceS ceT cez0 k
    rw [mspACMIter_succ, ceNextStep_eq, WithLp.prod_norm_sq_eq_of_L2]
    have hnorm := WithLp.prod_norm_sq_eq_of_L2 zk
    simp only [Real.norm_eq_abs, sq_abs] at hnorm ⊢
    change ((4040099 / 4040100 : ℝ) * zk.ofLp.1 - (301 / 404010 : ℝ) * zk.ofLp.2) ^ 2 +
        ((301 / 404010 : ℝ) * zk.ofLp.1 + (4040099 / 4040100 : ℝ) * zk.ofLp.2) ^ 2 =
      ((4040099 / 4040100 : ℝ) ^ 2 + (301 / 404010 : ℝ) ^ 2) ^ (k + 1)
    have hnorm' : zk.ofLp.1 ^ 2 + zk.ofLp.2 ^ 2 = ‖zk‖ ^ 2 := hnorm.symm
    calc ((4040099 / 4040100 : ℝ) * zk.ofLp.1 - (301 / 404010 : ℝ) * zk.ofLp.2) ^ 2 +
          ((301 / 404010 : ℝ) * zk.ofLp.1 + (4040099 / 4040100 : ℝ) * zk.ofLp.2) ^ 2
        = ((4040099 / 4040100 : ℝ) ^ 2 + (301 / 404010 : ℝ) ^ 2) *
            (zk.ofLp.1 ^ 2 + zk.ofLp.2 ^ 2) := by ring
      _ = ((4040099 / 4040100 : ℝ) ^ 2 + (301 / 404010 : ℝ) ^ 2) * ‖zk‖ ^ 2 := by rw [hnorm']
      _ = ((4040099 / 4040100 : ℝ) ^ 2 + (301 / 404010 : ℝ) ^ 2) ^ (k + 1) := by
          rw [ih]; ring

private lemma tendsto_norm_ceIter :
    Tendsto
      (fun k ↦ ‖mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) ceK ceSf ceSg (1 / 10) ceS ceT cez0 k‖)
      atTop atTop := by
  set r : ℝ := (4040099 / 4040100 : ℝ) ^ 2 + (301 / 404010 : ℝ) ^ 2
  have hr : 1 < r := by norm_num [r]
  have hpow : Tendsto (fun k : ℕ ↦ r ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hr
  have hsq : Tendsto (fun k : ℕ ↦
      ‖mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) ceK ceSf ceSg (1 / 10) ceS ceT cez0 k‖ ^ 2)
      atTop atTop := by
    simpa only [norm_sq_ceIter] using hpow
  have hsqrt := Real.tendsto_sqrt_atTop.comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma tendsto_seminorm_sub_ceIter (p : Seminorm ℝ (WithLp 2 (ℝ × ℝ)))
    (hp : ∀ w, p w = 0 → w = 0) (zBar : WithLp 2 (ℝ × ℝ)) :
    Tendsto (fun k ↦
        p (mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) ceK ceSf ceSg (1 / 10) ceS ceT cez0 k -
          zBar))
      atTop atTop := by
  obtain ⟨c, hc, hcoerc⟩ := exists_pos_mul_norm_le_seminorm p hp
  have hmul : Tendsto (fun k ↦ c *
      ‖mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) ceK ceSf ceSg (1 / 10) ceS ceT cez0 k‖ -
        p zBar) atTop atTop :=
    (tendsto_norm_ceIter.const_mul_atTop hc).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun k ↦ ?_) hmul
  set zk := mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) ceK ceSf ceSg (1 / 10) ceS ceT cez0 k
  have htri : p zk ≤ p (zk - zBar) + p zBar := by
    have := map_add_le_add p (zk - zBar) zBar
    rwa [sub_add_cancel] at this
  linarith [hcoerc zk]

private lemma not_tendsto_nhds_ceIter (zBar : WithLp 2 (ℝ × ℝ)) :
    ¬ Tendsto
      (mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) ceK ceSf ceSg (1 / 10) ceS ceT cez0)
      atTop (nhds zBar) := by
  intro hlim
  have hnorm_lim : Tendsto
      (fun k ↦ ‖mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) ceK ceSf ceSg (1 / 10) ceS ceT cez0 k‖)
      atTop (nhds ‖zBar‖) := hlim.norm
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_norm_ceIter ‖zBar‖ hnorm_lim

private lemma not_antitone_seminorm_sub_ceIter (p : Seminorm ℝ (WithLp 2 (ℝ × ℝ)))
    (hp : ∀ w, p w = 0 → w = 0) (zBar : WithLp 2 (ℝ × ℝ)) :
    ¬ Antitone (fun k ↦
      p (mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) ceK ceSf ceSg (1 / 10) ceS ceT cez0 k -
        zBar)) := by
  intro hant
  have htop := tendsto_seminorm_sub_ceIter p hp zBar
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp htop
    (p (mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) ceK ceSf ceSg (1 / 10) ceS ceT cez0 0 -
      zBar) + 1)
  have h1 := hN N le_rfl
  have h2 := hant (Nat.zero_le N)
  linarith

private lemma not_geom_bound_seminorm_sub_ceIter (p : Seminorm ℝ (WithLp 2 (ℝ × ℝ)))
    (hp : ∀ w, p w = 0 → w = 0) (zBar : WithLp 2 (ℝ × ℝ)) (N : ℕ) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (C : ℝ) :
    ¬ ∀ m : ℕ, p (mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) ceK ceSf ceSg (1 / 10) ceS ceT cez0
      (N + m) - zBar) ≤ C * ρ ^ m := by
  intro hle
  have htop : Tendsto (fun m : ℕ ↦ p (mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) ceK ceSf ceSg
      (1 / 10) ceS ceT cez0 (N + m) - zBar)) atTop atTop :=
    (tendsto_seminorm_sub_ceIter p hp zBar).comp
      ((tendsto_add_atTop_nat N).congr (fun m ↦ Nat.add_comm m N))
  obtain ⟨m, hm⟩ := tendsto_atTop_atTop.mp htop (max C 0 + 1)
  have hρm : ρ ^ m ≤ 1 := pow_le_one₀ hρ₀ hρ₁.le
  have hpow_le : C * ρ ^ m ≤ max C 0 := by
    by_cases hC : 0 ≤ C
    · exact (mul_le_of_le_one_right hC hρm).trans (le_max_left C 0)
    · have hneg : C * ρ ^ m ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (pow_nonneg hρ₀ m)
      exact hneg.trans (le_max_right C 0)
  linarith [hm m le_rfl, hle m]

/-- Standing-hypothesis non-vacuity witness for Theorem 3.1 (`\label{gconv}`):
`SatisfiesTheorem31Hyps` holds jointly on `ℝ ×_2 ℝ` with `f = g = 0`, `K(x, y) = x * y`
(`ContDiff ℝ ⊤ K`), positive definite `S, T, Sf, Sg`, and initial point
`z0 = (1, 0) ∉ saddlePointSet f g K`. -/
theorem exists_witness_standing_theorem_3_1 :
    ∃ (f g : ℝ → EReal) (O : Set (WithLp 2 (ℝ × ℝ))) (K : WithLp 2 (ℝ × ℝ) → ℝ)
      (Sf Sg S T : ℝ →L[ℝ] ℝ) (η₀ σ : ℝ) (z0 : WithLp 2 (ℝ × ℝ)),
      SatisfiesTheorem31Hyps f g O K Sf Sg S T η₀ σ z0 ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) K ∧
      IsPosDefOp S ∧ IsPosDefOp T ∧ IsPosDefOp Sf ∧ IsPosDefOp Sg ∧
      z0 ∉ saddlePointSet f g K := by
  refine ⟨0, 0, Set.univ, ceK, ceSf, ceSg, ceS, ceT, 1, (1 / 10 : ℝ), cez0,
    satisfiesTheorem31Hyps_ce, contDiff_ceK, ceS_posdef, ceT_posdef, ceSf_posdef, ceSg_posdef,
    fun hmem ↦ ?_⟩
  rw [ceK, saddlePointSet_zero_bilinearCoupling_id, mem_singleton_iff] at hmem
  have h1 := congrArg (fun w : WithLp 2 (ℝ × ℝ) ↦ w.ofLp.1) hmem
  norm_num [cez0] at h1

/-- Standing-hypothesis non-vacuity witness for Theorem 4.1 (`\label{gconR}`):
`SatisfiesTheorem41Hyps` and `VariationalAnalysis.IsMetricallySubregularAt` hold jointly on
`ℝ ×_2 ℝ` with `f = g = 0`, `K(x, y) = x * y` (`ContDiff ℝ ⊤ K`), positive definite
`S, T, Sf, Sg`, and initial point `z0 = (1, 0) ∉ saddlePointSet f g K`. -/
theorem exists_witness_standing_theorem_4_1 :
    ∃ (f g : ℝ → EReal) (O : Set (WithLp 2 (ℝ × ℝ))) (K : WithLp 2 (ℝ × ℝ) → ℝ)
      (Sf Sg S T : ℝ →L[ℝ] ℝ) (η₀ σ : ℝ) (z0 : WithLp 2 (ℝ × ℝ)),
      SatisfiesTheorem41Hyps f g O K Sf Sg S T η₀ σ z0 ∧
      VariationalAnalysis.IsMetricallySubregularAt (fun z ↦ {saddleResidual f g K z}) 0 0 ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) K ∧
      IsPosDefOp S ∧ IsPosDefOp T ∧ IsPosDefOp Sf ∧ IsPosDefOp Sg ∧
      z0 ∉ saddlePointSet f g K := by
  have hmsr :
      VariationalAnalysis.IsMetricallySubregularAt (fun z ↦ {saddleResidual 0 0 ceK z}) 0 0 := by
    refine (isLocallyMetricallySubregularAt_iff_metricallySubregularAt
      inGamma0_zero inGamma0_zero isMajorized_ceK ?_).mp
        isLocallyMetricallySubregularAt_zero_bilinearCoupling_id
    rw [ceK, saddlePointSet_zero_bilinearCoupling_id]; rfl
  refine ⟨0, 0, Set.univ, ceK, ceSf, ceSg, ceS, ceT, 1, (1 / 10 : ℝ), cez0,
    satisfiesTheorem41Hyps_ce, hmsr, contDiff_ceK, ceS_posdef, ceT_posdef, ceSf_posdef,
    ceSg_posdef, fun hmem ↦ ?_⟩
  rw [ceK, saddlePointSet_zero_bilinearCoupling_id, mem_singleton_iff] at hmem
  have h1 := congrArg (fun w : WithLp 2 (ℝ × ℝ) ↦ w.ofLp.1) hmem
  norm_num [cez0] at h1

/-- Explicit counterexample refuting literal Theorem 3.1 (`\label{gconv}`) under all its
stated hypotheses and standard Lean axioms: `‖z^k‖ → ∞` and for every vector-space norm `p` and
every `zBar`, `p (z^k - zBar) → ∞`, so `z^k` neither converges nor is `p`-distance monotone. -/
theorem not_theorem_3_1_gconv :
    ∃ (f g : ℝ → EReal) (O : Set (WithLp 2 (ℝ × ℝ))) (K : WithLp 2 (ℝ × ℝ) → ℝ)
      (Sf Sg S T : ℝ →L[ℝ] ℝ) (η₀ σ : ℝ) (z0 : WithLp 2 (ℝ × ℝ)),
      SatisfiesTheorem31Hyps f g O K Sf Sg S T η₀ σ z0 ∧
      Tendsto (fun k ↦ ‖mspACMIter f g K Sf Sg σ S T z0 k‖) atTop atTop ∧
      ∀ (p : Seminorm ℝ (WithLp 2 (ℝ × ℝ))), (∀ w, p w = 0 → w = 0) →
        ∀ zBar : WithLp 2 (ℝ × ℝ),
          Tendsto (fun k ↦ p (mspACMIter f g K Sf Sg σ S T z0 k - zBar)) atTop atTop ∧
          ¬ Tendsto (mspACMIter f g K Sf Sg σ S T z0) atTop (nhds zBar) ∧
          ¬ Antitone (fun k ↦ p (mspACMIter f g K Sf Sg σ S T z0 k - zBar)) :=
  ⟨0, 0, Set.univ, ceK, ceSf, ceSg, ceS, ceT, 1, (1 / 10 : ℝ), cez0,
    satisfiesTheorem31Hyps_ce, tendsto_norm_ceIter, fun p hp zBar ↦
      ⟨tendsto_seminorm_sub_ceIter p hp zBar, not_tendsto_nhds_ceIter zBar,
        not_antitone_seminorm_sub_ceIter p hp zBar⟩⟩

/-- Negation of the universal statement of literal Theorem 3.1 (`\label{gconv}`): the hypotheses of
Theorem 3.1 do not imply monotone convergence of `mspACMIter` to any saddle point with respect to
any vector-space norm. -/
theorem not_forall_theorem_3_1_gconv :
    ¬ (∀ {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
        [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
        [Nontrivial (WithLp 2 (X × Y))]
        {f : X → EReal} {g : Y → EReal} {O : Set (WithLp 2 (X × Y))}
        {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
        {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ} {z0 : WithLp 2 (X × Y)},
        SatisfiesTheorem31Hyps f g O K Sf Sg S T η₀ σ z0 →
        ∃ (p : Seminorm ℝ (WithLp 2 (X × Y))) (zBar : WithLp 2 (X × Y)),
          (∀ w, p w = 0 → w = 0) ∧ zBar ∈ saddlePointSet f g K ∧
          Tendsto (mspACMIter f g K Sf Sg σ S T z0) atTop (nhds zBar) ∧
          Antitone (fun k ↦ p (mspACMIter f g K Sf Sg σ S T z0 k - zBar))) := by
  intro hall
  obtain ⟨_, zBar, _, _, hlim, _⟩ := hall satisfiesTheorem31Hyps_ce
  exact not_tendsto_nhds_ceIter zBar hlim

/-- Explicit counterexample refuting literal Theorem 4.1 (`\label{gconR}`) under all its
stated hypotheses (including local metric subregularity `\label{ass-MSR}` and
`VariationalAnalysis.IsMetricallySubregularAt`) and standard Lean axioms: `‖z^k‖ → ∞`, so `z^k`
violates both limit convergence and geometric decay `p (z^{N+m} - zBar) ≤ C ρ^m` for every
vector-space norm `p`, point `zBar`, index `N`, rate `ρ ∈ [0, 1)`, and constant `C`. -/
theorem not_theorem_4_1_gconR :
    ∃ (f g : ℝ → EReal) (O : Set (WithLp 2 (ℝ × ℝ))) (K : WithLp 2 (ℝ × ℝ) → ℝ)
      (Sf Sg S T : ℝ →L[ℝ] ℝ) (η₀ σ : ℝ) (z0 : WithLp 2 (ℝ × ℝ)),
      SatisfiesTheorem41Hyps f g O K Sf Sg S T η₀ σ z0 ∧
      VariationalAnalysis.IsMetricallySubregularAt (fun z ↦ {saddleResidual f g K z}) 0 0 ∧
      Tendsto (fun k ↦ ‖mspACMIter f g K Sf Sg σ S T z0 k‖) atTop atTop ∧
      ∀ (p : Seminorm ℝ (WithLp 2 (ℝ × ℝ))), (∀ w, p w = 0 → w = 0) →
        ∀ zBar : WithLp 2 (ℝ × ℝ),
          ¬ Tendsto (mspACMIter f g K Sf Sg σ S T z0) atTop (nhds zBar) ∧
          ∀ (N : ℕ) {ρ : ℝ}, 0 ≤ ρ → ρ < 1 → ∀ C : ℝ,
            ¬ ∀ m : ℕ, p (mspACMIter f g K Sf Sg σ S T z0 (N + m) - zBar) ≤ C * ρ ^ m := by
  have hmsr :
      VariationalAnalysis.IsMetricallySubregularAt (fun z ↦ {saddleResidual 0 0 ceK z}) 0 0 := by
    refine (isLocallyMetricallySubregularAt_iff_metricallySubregularAt
      inGamma0_zero inGamma0_zero isMajorized_ceK ?_).mp
        isLocallyMetricallySubregularAt_zero_bilinearCoupling_id
    rw [ceK, saddlePointSet_zero_bilinearCoupling_id]; rfl
  exact ⟨0, 0, Set.univ, ceK, ceSf, ceSg, ceS, ceT, 1, (1 / 10 : ℝ), cez0,
    satisfiesTheorem41Hyps_ce, hmsr, tendsto_norm_ceIter, fun p hp zBar ↦
      ⟨not_tendsto_nhds_ceIter zBar,
        fun N {ρ} hρ₀ hρ₁ C ↦ not_geom_bound_seminorm_sub_ceIter p hp zBar N hρ₀ hρ₁ C⟩⟩

/-- Negation of the universal statement of literal Theorem 4.1 (`\label{gconR}`): the hypotheses of
Theorem 4.1 do not imply linear convergence of `mspACMIter` to any saddle point with respect to any
vector-space norm. -/
theorem not_forall_theorem_4_1_gconR :
    ¬ (∀ {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
        [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
        [Nontrivial (WithLp 2 (X × Y))]
        {f : X → EReal} {g : Y → EReal} {O : Set (WithLp 2 (X × Y))}
        {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
        {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ} {z0 : WithLp 2 (X × Y)},
        SatisfiesTheorem41Hyps f g O K Sf Sg S T η₀ σ z0 →
        ∃ (p : Seminorm ℝ (WithLp 2 (X × Y))) (zBar : WithLp 2 (X × Y))
          (N : ℕ) (ρ C : ℝ),
          (∀ w, p w = 0 → w = 0) ∧ zBar ∈ saddlePointSet f g K ∧
          0 ≤ ρ ∧ ρ < 1 ∧
          Tendsto (mspACMIter f g K Sf Sg σ S T z0) atTop (nhds zBar) ∧
          ∀ m : ℕ, p (mspACMIter f g K Sf Sg σ S T z0 (N + m) - zBar) ≤ C * ρ ^ m) := by
  intro hall
  obtain ⟨p, zBar, N, ρ, C, hp, _, hρ₀, hρ₁, _, hrate⟩ := hall satisfiesTheorem41Hyps_ce
  exact not_geom_bound_seminorm_sub_ceIter p hp zBar N hρ₀ hρ₁ C hrate

end Refutations

end Papers.arxiv_2012_11502

end
