module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katerina Papagiannouli, "A Lepskiĭ-type
   stopping rule for the covariance estimation of multi-dimensional Lévy processes",
   arXiv:2011.12697, https://arxiv.org/abs/2011.12697. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12697.Defs
public import Papers.arxiv_2011_12697.Concentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Neumann (1997) Lemma 2.1 and Measurability Helpers (Section 2.1)

Section 2.1 (`L323-333`) foundation for Katerina Papagiannouli, *A Lepskiĭ-type stopping rule
for the covariance estimation of multi-dimensional Lévy processes* (`arXiv:2011.12697`):

* Continuity and measurability of empirical and truncated reciprocal characteristic functions.
* Bernstein tail bound, `2p`-th moment error bound for the empirical characteristic function,
  layer-cake integration, and Gamma integral proof of Neumann (1997) Lemma 2.1
  (`lemma_neumann_2_1`).

## Source correspondence

* `EstimationAdaptiveLep.tex`: Section 2.1, Neumann (1997) Lemma 2.1 (`L326-332`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2011_12697

/-! ### 1. Measurability and Integrability of Truncated Estimators -/

/-- Continuity of `xvec ↦ empiricalCharFun2D xvec u` for fixed `u`. -/
lemma continuous_empCharFun2D_at {n : ℕ} (u : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun xvec : Fin n → EuclideanSpace ℝ (Fin 2) ↦ empiricalCharFun2D xvec u) := by
  simp_rw [empiricalCharFun2D_def]; fun_prop

/-- Measurability of `xvec ↦ neumannTruncInvCharFun xvec u`. -/
lemma measurable_neumannTruncInvCharFun_at {n : ℕ} (u : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun xvec : Fin n → EuclideanSpace ℝ (Fin 2) ↦
      neumannTruncInvCharFun xvec u) := by
  simp_rw [neumannTruncInvCharFun_def]
  have hc := (continuous_empCharFun2D_at (n := n) u).measurable
  exact Measurable.ite (measurableSet_le measurable_const hc.norm) hc.inv measurable_const

/-- Measurability of `xvec ↦ truncatedInvCharFun κ δ xvec u`. -/
lemma measurable_truncatedInvCharFun_at (κ δ : ℝ) {n : ℕ}
    (u : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun xvec : Fin n → EuclideanSpace ℝ (Fin 2) ↦
      truncatedInvCharFun κ δ xvec u) := by
  simp_rw [truncatedInvCharFun_def]
  have hc := (continuous_empCharFun2D_at (n := n) u).measurable
  exact Measurable.ite (measurableSet_le measurable_const hc.norm) hc.inv measurable_const

/-- Joint product law of an i.i.d. sample `Y : Fin n → Ω → ℝ²`. -/
lemma pi_map_iid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)}
    (hY_indep : iIndepFun Y μ) (hY_law : ∀ j, HasLaw (Y j) μ₀ μ) :
    μ.map (fun ω k ↦ Y k ω) = Measure.pi (fun _ : Fin n ↦ μ₀) := by
  rw [hY_indep.map_fun_eq_pi_map (fun j ↦ (hY_law j).aemeasurable),
    show (fun j : Fin n ↦ μ.map (Y j)) = fun _ ↦ μ₀ from funext fun j ↦ (hY_law j).map_eq]

/-- Pointwise bound `‖neumannTruncInvCharFun xvec u‖ ≤ √n`. -/
theorem norm_neumannTruncInvCharFun_le {n : ℕ} (xvec : Fin n → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) :
    ‖neumannTruncInvCharFun xvec u‖ ≤ Real.sqrt n := by
  rw [neumannTruncInvCharFun_def]; split_ifs with h
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [empiricalCharFun2D_zero_sample]
    · have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      rw [norm_inv]
      exact ((inv_le_inv₀ (lt_of_lt_of_le (inv_pos.mpr hsqrt) h) (inv_pos.mpr hsqrt)).mpr h
        ).trans_eq (inv_inv _)
  · simp [Real.sqrt_nonneg n]

/-- Pointwise triangle bound `‖neumannTruncInvCharFun xvec u - z‖ ≤ √n + ‖z‖`. -/
theorem norm_neumannTruncInvCharFun_sub_le {n : ℕ} (xvec : Fin n → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) (z : ℂ) :
    ‖neumannTruncInvCharFun xvec u - z‖ ≤ Real.sqrt n + ‖z‖ :=
  (norm_sub_le _ _).trans (add_le_add (norm_neumannTruncInvCharFun_le xvec u) le_rfl)

/-- `a.e.`-strong measurability of `ω ↦ neumannTruncInvCharFun (fun k ↦ Y k ω) u` when each `Y k`
is `a.e.`-measurable. -/
theorem aestronglyMeasurable_neumannTruncInvCharFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)} (hY : ∀ j, AEMeasurable (Y j) μ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    AEStronglyMeasurable (fun ω ↦ neumannTruncInvCharFun (fun k ↦ Y k ω) u) μ :=
  ((measurable_neumannTruncInvCharFun_at u).comp_aemeasurable
    (aemeasurable_pi_iff.mpr hY)).aestronglyMeasurable

/-- Integrability of `ω ↦ neumannTruncInvCharFun (fun k ↦ Y k ω) u` on any finite measure space. -/
theorem integrable_neumannTruncInvCharFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)}
    (hY : ∀ j, AEMeasurable (Y j) μ) (u : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun ω ↦ neumannTruncInvCharFun (fun k ↦ Y k ω) u) μ :=
  Integrable.of_bound (aestronglyMeasurable_neumannTruncInvCharFun hY u) (Real.sqrt n)
    (ae_of_all _ fun ω ↦ norm_neumannTruncInvCharFun_le (fun k ↦ Y k ω) u)

/-! ### 2. Neumann (1997) Lemma 2.1 -/

private lemma bernstein_empCharFun_tail {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ₀] {n : ℕ} (hn : 1 ≤ n) (u : EuclideanSpace ℝ (Fin 2))
    {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 2) :
    let πμ₀ : Measure (Fin n → EuclideanSpace ℝ (Fin 2)) := Measure.pi (fun _ : Fin n ↦ μ₀)
    πμ₀.real {xvec | t ≤ ‖empiricalCharFun2D xvec u - charFun μ₀ u‖} ≤
      2 * Real.exp (-(n : ℝ) / 32 * t ^ 2) := by
  intro πμ₀
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ Complex.exp ((⟪u, x⟫ : ℂ) * Complex.I)
  let m : ℂ := charFun μ₀ u
  let X : Fin n → (Fin n → EuclideanSpace ℝ (Fin 2)) → ℂ := fun j xvec ↦ f₀ (xvec j) - m
  have hf₀_meas : Measurable f₀ := (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
      continuous_const)).measurable
  have hX_meas : ∀ j, Measurable (X j) :=
    fun j ↦ (hf₀_meas.comp (measurable_pi_apply j)).sub measurable_const
  have hX_indep : iIndepFun X πμ₀ := (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
    (fun _ x ↦ f₀ x - m) (fun _ ↦ hf₀_meas.sub measurable_const)
  have hf₀_int : Integrable f₀ μ₀ := Integrable.of_bound hf₀_meas.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hX_mean : ∀ j, ∫ xvec, X j xvec ∂πμ₀ = 0 := fun j ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ₀) j
    have him := integral_map (μ := πμ₀) (φ := fun xvec : Fin n → _ ↦ xvec j)
      (f := fun x ↦ f₀ x - m) (measurable_pi_apply j).aemeasurable
      (by rw [hmp.map_eq]; exact (hf₀_meas.sub measurable_const).aestronglyMeasurable)
    have hf₀_mean : ∫ x, f₀ x ∂μ₀ = m := by
      dsimp only [f₀, m]; rw [charFun_apply]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_comm])
    rw [← him, hmp.map_eq, integral_sub hf₀_int (integrable_const m), integral_const,
      probReal_univ, one_smul, hf₀_mean, sub_self]
  have hX_pt : ∀ j xvec, ‖X j xvec‖ ≤ 2 := fun j xvec ↦ (norm_sub_le _ _).trans (by
    linarith [Complex.norm_exp_ofReal_mul_I (⟪u, xvec j⟫), norm_charFun_le_one (μ := μ₀) u])
  have hV_le : ∫ xvec, ‖∑ j : Fin n, X j xvec‖ ^ 2 ∂πμ₀ ≤ 4 * n := by
    rw [integral_norm_sum_sq_eq_sum_re_im hX_meas hX_indep hX_mean
      (fun j ↦ MemLp.of_bound (hX_meas j).aestronglyMeasurable 2 (ae_of_all _ (hX_pt j))),
      ← Finset.sum_add_distrib]
    have hL2 : ∀ (L : ℂ →L[ℝ] ℝ) j, (∀ z, |L z| ≤ ‖z‖) →
        Integrable (fun xvec ↦ L (X j xvec) ^ 2) πμ₀ := fun L j hL ↦
      Integrable.of_bound ((L.continuous.measurable.comp
        (hX_meas j)).pow_const 2).aestronglyMeasurable 4 (ae_of_all _ fun xvec ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) ((hL _).trans (hX_pt j xvec)) 2).trans_eq
            (by norm_num))
    refine (Finset.sum_le_sum (g := fun _ ↦ (4 : ℝ)) fun j _ ↦ ?_).trans_eq
      (by simp [mul_comm])
    have hre := hL2 Complex.reCLM j Complex.abs_re_le_norm
    have him := hL2 Complex.imCLM j Complex.abs_im_le_norm
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
    rw [← integral_add hre him]
    refine (integral_mono (hre.add him) (integrable_const 4) fun xvec ↦ ?_).trans (by simp)
    dsimp only [Pi.add_apply]
    rw [show (X j xvec).re ^ 2 + (X j xvec).im ^ 2 = ‖X j xvec‖ ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hX_pt j xvec) 2).trans_eq (by norm_num)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hset : {xvec : Fin n → EuclideanSpace ℝ (Fin 2) |
      t ≤ ‖empiricalCharFun2D xvec u - charFun μ₀ u‖} =
      {xvec | (n : ℝ) * t ≤ ‖∑ j : Fin n, X j xvec‖} := by
    ext xvec; simp only [Set.mem_ofPred_eq]
    have hsum_eq : ∑ j : Fin n, X j xvec =
        (n : ℂ) * (empiricalCharFun2D xvec u - charFun μ₀ u) := by
      dsimp only [X, f₀, m]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, empiricalCharFun2D_def, mul_sub, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
    rw [hsum_eq, norm_mul, Complex.norm_natCast]; exact (mul_le_mul_iff_right₀ hn_pos).symm
  rw [hset]
  refine (lemma_bernstein hX_meas hX_indep hX_mean (R := 2) (by norm_num)
    (fun j ↦ ae_of_all _ (hX_pt j)) (k := (n : ℝ) * t) (mul_pos hn_pos ht_pos)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  rw [show -(n : ℝ) / 32 * t ^ 2 = -(((n : ℝ) * t) ^ 2 / (32 * (n : ℝ))) by
    field_simp [hn_pos.ne']]
  exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [ht_le]))

private lemma integrable_norm_sub_rpow {n : ℕ} (u : EuclideanSpace ℝ (Fin 2)) (z : ℂ) {p : ℝ}
    (hp : 0 ≤ p) (πμ₀ : Measure (Fin n → EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure πμ₀] :
    Integrable (fun xvec ↦ ‖empiricalCharFun2D xvec u - z‖ ^ p) πμ₀ :=
  Integrable.of_bound (((continuous_empCharFun2D_at u).sub continuous_const).norm.rpow_const
    fun _ ↦ Or.inr hp).aestronglyMeasurable ((1 + ‖z‖) ^ p) (ae_of_all _ fun xvec ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (norm_empiricalCharFun2D_le_one xvec u) le_rfl)) hp)

private lemma integral_rpow_empCharFun_sub_le {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ₀] {n : ℕ} (hn : 1 ≤ n) (u : EuclideanSpace ℝ (Fin 2))
    {p : ℝ} (hp : 1 ≤ p) :
    let πμ₀ : Measure (Fin n → EuclideanSpace ℝ (Fin 2)) := Measure.pi (fun _ : Fin n ↦ μ₀)
    ∫ xvec, ‖empiricalCharFun2D xvec u - charFun μ₀ u‖ ^ (2 * p) ∂πμ₀ ≤
      2 * (32 : ℝ) ^ p * Real.Gamma (p + 1) * (n : ℝ) ^ (-p) := by
  intro πμ₀
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h2p_pos : 0 < 2 * p := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let f : (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun xvec ↦ ‖empiricalCharFun2D xvec u - charFun μ₀ u‖ ^ (2 * p)
  have hf_bdd : ∀ xvec, f xvec ≤ (2 : ℝ) ^ (2 * p) := fun xvec ↦ Real.rpow_le_rpow
    (norm_nonneg _) ((norm_sub_le _ _).trans (by
      linarith [norm_empiricalCharFun2D_le_one xvec u, norm_charFun_le_one (μ := μ₀) u])) h2p_pos.le
  have h_layer := (integrable_norm_sub_rpow u (charFun μ₀ u) h2p_pos.le πμ₀
    ).integral_eq_integral_Ioc_meas_le
    (ae_of_all _ fun xvec ↦ Real.rpow_nonneg (norm_nonneg _) _) (ae_of_all _ hf_bdd)
  rw [← intervalIntegral.integral_of_le (by positivity)] at h_layer
  let ψ : ℝ → ℝ := fun t ↦ t ^ (2 * p)
  let ψ' : ℝ → ℝ := fun t ↦ (2 * p) * t ^ (2 * p - 1)
  let tail : ℝ → ℝ := fun s ↦ πμ₀.real {xvec | s ≤ f xvec}
  have h_sub1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := (0 : ℝ)) (b := 2)
    (g := tail) (Real.continuous_rpow_const h2p_pos.le).continuousOn
    (fun t ht ↦ by
      have ht_pos : 0 < t := by simpa using ht.1
      simpa [ψ, ψ'] using Real.hasDerivAt_rpow_const (x := t) (p := 2 * p) (Or.inl ht_pos.ne'))
    (fun t ht ↦ by have ht0 : 0 ≤ t := (by simpa using ht.1 : 0 < t).le; positivity)
  rw [Real.zero_rpow h2p_pos.ne'] at h_sub1
  let r : ℝ := (n : ℝ) / 32
  have hr_pos : 0 < r := by positivity
  let g_u : ℝ → ℝ := fun v ↦ v ^ (p - 1) * Real.exp (-(r * v))
  let maj : ℝ → ℝ := fun t ↦ (2 * p) * (g_u (t ^ 2) * (2 * t))
  have h_maj_le : ∀ t ∈ Ioc (0 : ℝ) 2, (tail ∘ ψ) t * ψ' t ≤ maj t := fun t ht ↦ by
    have ht0 := ht.1.le
    have hset : {xvec | ψ t ≤ f xvec} =
        {xvec | t ≤ ‖empiricalCharFun2D xvec u - charFun μ₀ u‖} := by
      ext xvec; simp only [Set.mem_ofPred_eq, ψ, f]
      exact Real.rpow_le_rpow_iff ht0 (norm_nonneg _) h2p_pos
    have htail : (tail ∘ ψ) t ≤ 2 * Real.exp (-(n : ℝ) / 32 * t ^ 2) := by
      dsimp only [Function.comp_apply, tail]; rw [hset]
      exact bernstein_empCharFun_tail hn u ht.1 ht.2
    have ht_pow : t ^ (2 * p - 1) = (t ^ 2) ^ (p - 1) * t := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0, ← Real.rpow_add_one ht.1.ne']
      congr 1; push_cast; ring
    refine (mul_le_mul_of_nonneg_right htail (by dsimp only [ψ']; positivity)).trans_eq ?_
    dsimp only [maj, g_u, ψ', r]
    rw [ht_pow, show -(n : ℝ) / 32 * t ^ 2 = -((n : ℝ) / 32 * t ^ 2) by ring]
    ring
  have h_tail_int : IntegrableOn (fun t ↦ (tail ∘ ψ) t * ψ' t) (Ioc 0 2) := by
    let ψ_pos : ℝ → ℝ := fun t ↦ (max 0 t) ^ (2 * p)
    have h_anti : Antitone (tail ∘ ψ_pos) := fun t₁ t₂ ht ↦ measureReal_mono fun xvec hx ↦
      le_trans (Real.rpow_le_rpow (le_max_left 0 t₁) (max_le_max le_rfl ht) h2p_pos.le) hx
    have hψ'_cont : Continuous ψ' :=
      continuous_const.mul (Real.continuous_rpow_const (by linarith : 0 ≤ 2 * p - 1))
    refine (IntegrableOn.of_bound measure_Ioc_lt_top
      (h_anti.measurable.mul hψ'_cont.measurable).aestronglyMeasurable
      (2 * p * (2 : ℝ) ^ (2 * p - 1)) (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        have hψ'_nn : 0 ≤ ψ' t := by have ht0 := ht.1.le; dsimp only [ψ']; positivity
        change ‖(tail ∘ ψ_pos) t * ψ' t‖ ≤ _; dsimp only [Function.comp_apply, tail]
        rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg hψ'_nn)]
        exact (mul_le_mul measureReal_le_one (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ht.1.le ht.2 (by linarith)) h2p_pos.le) hψ'_nn
          zero_le_one).trans_eq (one_mul _))).congr_fun (fun t ht ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, ψ_pos, ψ, max_eq_right ht.1.le])
      measurableSet_Ioc
  have hg_u_cont : Continuous g_u := (Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have h_maj_int : IntegrableOn maj (Ioc 0 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      ((continuous_const.mul ((hg_u_cont.comp (continuous_pow 2)).mul
        (continuous_const.mul continuous_id))).intervalIntegrable 0 2)
  have h_comp2 : (∫ t in (0 : ℝ)..2, maj t) = (2 * p) * ∫ v in (0 : ℝ)..4, g_u v := by
    dsimp only [maj]; rw [intervalIntegral.integral_const_mul]; congr 1
    have hc := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 2)
      (f := fun t : ℝ ↦ t ^ 2) (f' := fun t : ℝ ↦ 2 * t) (g := g_u)
      (fun x _ ↦ by simpa using hasDerivAt_pow 2 x)
      (continuous_const.mul continuous_id).continuousOn hg_u_cont
    norm_num at hc; exact hc
  have hg_u_Ioi_eq : ∫ v in Ioi (0 : ℝ), g_u v = (1 / r) ^ p * Real.Gamma p :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi hp_pos hr_pos
  have h_Ioc4_le : ∫ v in (0 : ℝ)..4, g_u v ≤ (1 / r) ^ p * Real.Gamma p := by
    have hg_int : IntegrableOn g_u (Ioi 0) := by
      by_contra hnot; rw [integral_undef hnot] at hg_u_Ioi_eq
      linarith [mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hr_pos) p)
        (Real.Gamma_pos_of_pos hp_pos)]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4), ← hg_u_Ioi_eq]
    exact setIntegral_mono_set hg_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
        mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_pos _).le)
      Ioc_subset_Ioi_self.eventuallySubset
  calc ∫ xvec, f xvec ∂πμ₀ = ∫ t in (0 : ℝ)..2, (tail ∘ ψ) t * ψ' t := h_layer.trans h_sub1.symm
    _ ≤ ∫ t in (0 : ℝ)..2, maj t := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num)]
        exact setIntegral_mono_on h_tail_int h_maj_int measurableSet_Ioc h_maj_le
    _ = (2 * p) * ∫ v in (0 : ℝ)..4, g_u v := h_comp2
    _ ≤ (2 * p) * ((1 / r) ^ p * Real.Gamma p) :=
        mul_le_mul_of_nonneg_left h_Ioc4_le (by positivity)
    _ = 2 * (32 : ℝ) ^ p * Real.Gamma (p + 1) * (n : ℝ) ^ (-p) := by
        rw [show (1 / r) ^ p = (32 : ℝ) ^ p * (n : ℝ) ^ (-p) by
          dsimp only [r]; rw [one_div, inv_div, Real.div_rpow (by norm_num) hn_pos.le,
            div_eq_mul_inv, Real.rpow_neg hn_pos.le], Real.Gamma_add_one hp_pos.ne']; ring

private lemma rpow_mul_exp_neg_le_factorial {p x : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) :
    x ^ (2 * p) * Real.exp (-x) ≤ ((Nat.ceil (2 * p)).factorial : ℝ) := by
  let m : ℕ := Nat.ceil (2 * p)
  have hm_fac_ge1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m)
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (mul_le_mul (Real.rpow_le_one hx hx1 (by linarith))
      (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le zero_le_one).trans (by linarith)
  · have h_pow_le : x ^ (2 * p) ≤ x ^ m := by
      simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hx1.le (Nat.le_ceil _)
    have h_sum : x ^ m / (m.factorial : ℝ) ≤ Real.exp x :=
      (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (Real.sum_le_exp_of_nonneg hx (m + 1))
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right h_pow_le (inv_nonneg.mpr (Real.exp_pos x).le)).trans
      (by rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
          exact ((div_le_iff₀ (by positivity)).mp h_sum).trans_eq (mul_comm _ _))

/-- Neumann (1997) Lemma 2.1 (`L326-332`): for any `p ≥ 1`, there exists `C > 0` depending only on
`p` such that for any i.i.d. sample `Y` with law `μ₀`, `n ≥ 1`, and `u` with `charFun μ₀ u ≠ 0`,
`E[‖neumannTruncInvCharFun Y u - (charFun μ₀ u)⁻¹‖^(2p)] ≤ C (|φ u|^{-2p} ∧ n^{-p} |φ u|^{-4p})`.
Proved from `lemma_bernstein`, layer-cake integration, and the Gamma integral. -/
theorem lemma_neumann_2_1 {p : ℝ} (hp : 1 ≤ p) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀]
      {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
      ∀ {u : EuclideanSpace ℝ (Fin 2)}, charFun μ₀ u ≠ 0 →
        ∫ ω, ‖neumannTruncInvCharFun (fun k ↦ Y k ω) u - (charFun μ₀ u)⁻¹‖ ^ (2 * p) ∂μ ≤
          C * min (‖charFun μ₀ u‖ ^ (-(2 * p))) ((n : ℝ) ^ (-p) * ‖charFun μ₀ u‖ ^ (-(4 * p))) := by
  let C : ℝ := (6 : ℝ) ^ (2 * p) +
    (2 : ℝ) ^ (2 * p) * (2 * (32 : ℝ) ^ p * Real.Gamma (p + 1)) +
    (2 : ℝ) ^ (2 * p + 1) * (128 : ℝ) ^ (2 * p) * ((Nat.ceil (2 * p)).factorial : ℝ)
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hgamma := Real.Gamma_pos_of_pos (by positivity : 0 < p + 1)
  have hfac : 0 < ((Nat.ceil (2 * p)).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨C, by dsimp only [C]; positivity, fun {Ω} _ μ _ μ₀ _ n hn Y hY_indep hY_law u hφ ↦ ?_⟩
  let φ₀ : ℂ := charFun μ₀ u
  have hφ_pos : 0 < ‖φ₀‖ := norm_pos_iff.mpr hφ
  have hφ_le1 : ‖φ₀‖ ≤ 1 := norm_charFun_le_one u
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_rpow : (Real.sqrt n)⁻¹ ^ (2 * p) = (n : ℝ) ^ (-p) := by
    rw [Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le,
      show (1 / 2 : ℝ) * (2 * p) = p by ring, ← Real.rpow_neg hn_pos.le]
  let πμ₀ : Measure (Fin n → EuclideanSpace ℝ (Fin 2)) := Measure.pi (fun _ : Fin n ↦ μ₀)
  let D : (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ := fun xvec ↦
    ‖neumannTruncInvCharFun xvec u - φ₀⁻¹‖ ^ (2 * p)
  have hD_meas : Measurable D :=
    (((measurable_neumannTruncInvCharFun_at u).sub measurable_const).norm).pow_const (2 * p)
  have hD_bdd : ∀ xvec, D xvec ≤ (Real.sqrt n + ‖φ₀‖⁻¹) ^ (2 * p) := fun xvec ↦
    Real.rpow_le_rpow (norm_nonneg _)
      (by simpa [norm_inv] using norm_neumannTruncInvCharFun_sub_le xvec u φ₀⁻¹) (by positivity)
  have hD_int : Integrable D πμ₀ := Integrable.of_bound hD_meas.aestronglyMeasurable
    ((Real.sqrt n + ‖φ₀‖⁻¹) ^ (2 * p)) (ae_of_all _ fun xvec ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hD_bdd xvec)
  rw [show ∫ ω, ‖neumannTruncInvCharFun (fun k ↦ Y k ω) u - φ₀⁻¹‖ ^ (2 * p) ∂μ =
      ∫ xvec, D xvec ∂πμ₀ by
    change ∫ ω, D (fun k ↦ Y k ω) ∂μ = ∫ xvec, D xvec ∂πμ₀; dsimp only [πμ₀]
    rw [← pi_map_iid hY_indep hY_law, integral_map
      (aemeasurable_pi_iff.mpr fun j ↦ (hY_law j).aemeasurable) hD_meas.aestronglyMeasurable]]
  rcases le_or_gt ‖φ₀‖ (2 * (Real.sqrt n)⁻¹) with hsmall | hlarge
  · have h_sqrt_le : Real.sqrt n ≤ 2 * ‖φ₀‖⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_right hsmall hsqrt_pos.le
      rw [mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', mul_one, mul_comm] at h1
      exact ((le_div_iff₀ hφ_pos).mpr h1).trans_eq (div_eq_mul_inv _ _)
    have h_pt1 : ∀ xvec, D xvec ≤ (3 : ℝ) ^ (2 * p) * ‖φ₀‖ ^ (-(2 * p)) := fun xvec ↦
      ((hD_bdd xvec).trans (Real.rpow_le_rpow (by positivity)
        (by linarith : Real.sqrt n + ‖φ₀‖⁻¹ ≤ 3 * ‖φ₀‖⁻¹) (by positivity))).trans_eq (by
          rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr hφ_pos.le), Real.inv_rpow hφ_pos.le,
            ← Real.rpow_neg hφ_pos.le])
    have h_np_4p :
        ‖φ₀‖ ^ (-(2 * p)) ≤ (2 : ℝ) ^ (2 * p) * ((n : ℝ) ^ (-p) * ‖φ₀‖ ^ (-(4 * p))) := by
      have hpow : ‖φ₀‖ ^ (2 * p) ≤ (2 : ℝ) ^ (2 * p) * (n : ℝ) ^ (-p) :=
        (Real.rpow_le_rpow hφ_pos.le hsmall (by positivity)).trans_eq
          (by rw [Real.mul_rpow (by norm_num) (by positivity), hsqrt_rpow])
      calc ‖φ₀‖ ^ (-(2 * p))
          = ‖φ₀‖ ^ (2 * p) * ‖φ₀‖ ^ (-(4 * p)) := by
            rw [← Real.rpow_add hφ_pos]; congr 1; ring
        _ ≤ ((2 : ℝ) ^ (2 * p) * (n : ℝ) ^ (-p)) * ‖φ₀‖ ^ (-(4 * p)) :=
            mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hφ_pos.le _)
        _ = (2 : ℝ) ^ (2 * p) * ((n : ℝ) ^ (-p) * ‖φ₀‖ ^ (-(4 * p))) := by ring
    have hD_pt : ∀ xvec, D xvec ≤ (6 : ℝ) ^ (2 * p) *
        min (‖φ₀‖ ^ (-(2 * p))) ((n : ℝ) ^ (-p) * ‖φ₀‖ ^ (-(4 * p))) := fun xvec ↦ by
      rw [mul_min_of_nonneg _ _ (by positivity)]
      refine le_min ((h_pt1 xvec).trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)) (by positivity)))
        ((h_pt1 xvec).trans ((mul_le_mul_of_nonneg_left h_np_4p (by positivity)).trans_eq (by
          rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num)))
    refine (integral_mono hD_int (integrable_const _) hD_pt).trans ?_
    simp only [integral_const, probReal_univ, one_smul]
    refine mul_le_mul_of_nonneg_right ?_ (le_min (Real.rpow_nonneg hφ_pos.le _) (by positivity))
    dsimp only [C]; rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)
  · have h_min_eq : min (‖φ₀‖ ^ (-(2 * p))) ((n : ℝ) ^ (-p) * ‖φ₀‖ ^ (-(4 * p))) =
        (n : ℝ) ^ (-p) * ‖φ₀‖ ^ (-(4 * p)) := min_eq_right <| by
      have hpow : (n : ℝ) ^ (-p) ≤ ‖φ₀‖ ^ (2 * p) := hsqrt_rpow ▸ Real.rpow_le_rpow
        (by positivity) (by linarith [inv_nonneg.mpr hsqrt_pos.le]) (by positivity)
      exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq
        (by rw [← Real.rpow_add hφ_pos]; congr 2; ring)
    rw [h_min_eq]
    let E₂ : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
      {xvec | ‖φ₀‖ / 2 < ‖empiricalCharFun2D xvec u - charFun μ₀ u‖}
    have hE₂_meas : MeasurableSet E₂ := measurableSet_lt measurable_const
      ((continuous_empCharFun2D_at u).sub continuous_const).norm.measurable
    have h_emp_diff := integrable_norm_sub_rpow u φ₀ (by positivity : 0 ≤ 2 * p) πμ₀
    have hD_split : ∀ xvec, D xvec ≤
        (2 : ℝ) ^ (2 * p) * ‖φ₀‖ ^ (-(4 * p)) * ‖empiricalCharFun2D xvec u - φ₀‖ ^ (2 * p) +
          E₂.indicator (fun _ ↦ (2 : ℝ) ^ (2 * p) * (n : ℝ) ^ p) xvec := fun xvec ↦ by
      by_cases hx : xvec ∈ E₂
      · have h1 := mul_lt_mul_of_pos_right hlarge hsqrt_pos
        rw [mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', mul_one] at h1
        have h_inv_le : ‖φ₀‖⁻¹ ≤ (1 / 2 : ℝ) * Real.sqrt n := by
          rw [inv_le_iff_one_le_mul₀ hφ_pos]; linarith
        have h_eq_2n : (2 * Real.sqrt n) ^ (2 * p) = (2 : ℝ) ^ (2 * p) * (n : ℝ) ^ p := by
          rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
            ← Real.rpow_mul hn_pos.le]; congr 2; ring
        have hD_le2 := (hD_bdd xvec).trans (Real.rpow_le_rpow (by positivity)
          (by linarith : Real.sqrt n + ‖φ₀‖⁻¹ ≤ 2 * Real.sqrt n) (by positivity))
        rw [Set.indicator_of_mem hx, h_eq_2n] at *
        linarith [show 0 ≤ (2 : ℝ) ^ (2 * p) * ‖φ₀‖ ^ (-(4 * p)) *
          ‖empiricalCharFun2D xvec u - φ₀‖ ^ (2 * p) by positivity]
      · have hx_le : ‖empiricalCharFun2D xvec u - φ₀‖ ≤ ‖φ₀‖ / 2 := by simpa [E₂, not_lt] using hx
        have h_emp_ge : (1 / 2 : ℝ) * ‖φ₀‖ ≤ ‖empiricalCharFun2D xvec u‖ := by
          have htri := norm_sub_norm_le φ₀ (empiricalCharFun2D xvec u); rw [norm_sub_rev] at htri
          linarith
        have h_emp_ne : empiricalCharFun2D xvec u ≠ 0 :=
          norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h_emp_ge)
        have h_neu_eq : neumannTruncInvCharFun xvec u = (empiricalCharFun2D xvec u)⁻¹ := by
          rw [neumannTruncInvCharFun_def]
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd (by linarith : (Real.sqrt n)⁻¹ ≤ _) hnot
        have h_diff_le : ‖neumannTruncInvCharFun xvec u - φ₀⁻¹‖ ≤
            (2 : ℝ) * ‖φ₀‖ ^ (-2 : ℤ) * ‖empiricalCharFun2D xvec u - φ₀‖ := by
          rw [h_neu_eq, inv_sub_inv h_emp_ne hφ, norm_div, norm_mul,
            mul_comm ‖empiricalCharFun2D xvec u‖ ‖φ₀‖, norm_sub_rev,
            div_le_iff₀ (mul_pos hφ_pos (norm_pos_iff.mpr h_emp_ne))]
          have h_mul := mul_le_mul_of_nonneg_left h_emp_ge hφ_pos.le
          exact (by rw [zpow_neg, zpow_two]; field_simp [hφ_pos.ne'] :
            ‖empiricalCharFun2D xvec u - φ₀‖ = ((2 : ℝ) * ‖φ₀‖ ^ (-2 : ℤ) *
              ‖empiricalCharFun2D xvec u - φ₀‖) * ((1 / 2 : ℝ) * ‖φ₀‖ ^ 2)).trans_le
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        have hD_le1 : D xvec ≤ (2 : ℝ) ^ (2 * p) * ‖φ₀‖ ^ (-(4 * p)) *
            ‖empiricalCharFun2D xvec u - φ₀‖ ^ (2 * p) := by
          refine (Real.rpow_le_rpow (norm_nonneg _) h_diff_le (by positivity)).trans_eq ?_
          rw [Real.mul_rpow (by positivity) (norm_nonneg _),
            Real.mul_rpow (by norm_num) (by positivity),
            show ‖φ₀‖ ^ (-2 : ℤ) = ‖φ₀‖ ^ (-2 : ℝ) by norm_cast, ← Real.rpow_mul hφ_pos.le,
            show (-2 : ℝ) * (2 * p) = -(4 * p) by ring]
        rw [Set.indicator_of_notMem hx]; linarith
    have h_ind_int : Integrable (E₂.indicator (fun _ ↦ (2 : ℝ) ^ (2 * p) * (n : ℝ) ^ p)) πμ₀ :=
      (integrable_const _).indicator hE₂_meas
    have h_E₂_tail : πμ₀.real E₂ ≤ 2 * Real.exp (-(n : ℝ) * ‖φ₀‖ ^ 2 / 128) :=
      (measureReal_mono fun xvec hx ↦
          le_of_lt (show ‖φ₀‖ / 2 < ‖empiricalCharFun2D xvec u - charFun μ₀ u‖ from hx)).trans
        ((bernstein_empCharFun_tail hn u (half_pos hφ_pos) (by linarith)).trans_eq
          (by congr 1; ring_nf))
    have h_np_exp : (n : ℝ) ^ p * Real.exp (-(n : ℝ) * ‖φ₀‖ ^ 2 / 128) ≤
        (128 : ℝ) ^ (2 * p) * ((Nat.ceil (2 * p)).factorial : ℝ) *
          ((n : ℝ) ^ (-p) * ‖φ₀‖ ^ (-(4 * p))) := by
      let x : ℝ := (n : ℝ) * ‖φ₀‖ ^ 2 / 128
      have hφ_pow : (‖φ₀‖ ^ 2) ^ (2 * p) = ‖φ₀‖ ^ (4 * p) := by
        rw [← Real.rpow_natCast ‖φ₀‖ 2, ← Real.rpow_mul hφ_pos.le]; congr 1; push_cast; ring
      have hx_pow : x ^ (2 * p) * Real.exp (-x) *
          ((128 : ℝ) ^ (2 * p) * (n : ℝ) ^ (-p) * ‖φ₀‖ ^ (-(4 * p))) =
          (n : ℝ) ^ p * Real.exp (-(n : ℝ) * ‖φ₀‖ ^ 2 / 128) := by
        dsimp only [x]
        rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hn_pos.le (sq_nonneg _),
          hφ_pow, show -((n : ℝ) * ‖φ₀‖ ^ 2 / 128) = -(n : ℝ) * ‖φ₀‖ ^ 2 / 128 by ring]
        calc _ = ((128 : ℝ) ^ (2 * p) / (128 : ℝ) ^ (2 * p)) * ((n : ℝ) ^ (2 * p) *
                (n : ℝ) ^ (-p)) * (‖φ₀‖ ^ (4 * p) * ‖φ₀‖ ^ (-(4 * p))) *
                Real.exp (-(n : ℝ) * ‖φ₀‖ ^ 2 / 128) := by ring
          _ = _ := by
              rw [div_self (by positivity), one_mul, ← Real.rpow_add hn_pos,
                show 2 * p + -p = p by ring, ← Real.rpow_add hφ_pos, add_neg_cancel,
                Real.rpow_zero, mul_one]
      rw [← hx_pow]
      exact (mul_le_mul_of_nonneg_right (rpow_mul_exp_neg_le_factorial hp (by positivity))
        (by positivity)).trans_eq (by ring)
    have h_mono := integral_mono hD_int ((h_emp_diff.const_mul _).add h_ind_int) hD_split
    dsimp only [Pi.add_apply] at h_mono
    rw [integral_add (h_emp_diff.const_mul _) h_ind_int, integral_const_mul,
      integral_indicator_const ((2 : ℝ) ^ (2 * p) * (n : ℝ) ^ p) hE₂_meas, smul_eq_mul] at h_mono
    have h_term1 : (2 : ℝ) ^ (2 * p) * ‖φ₀‖ ^ (-(4 * p)) *
          ∫ xvec, ‖empiricalCharFun2D xvec u - φ₀‖ ^ (2 * p) ∂πμ₀ ≤
        (2 : ℝ) ^ (2 * p) * (2 * (32 : ℝ) ^ p * Real.Gamma (p + 1)) *
          ((n : ℝ) ^ (-p) * ‖φ₀‖ ^ (-(4 * p))) :=
      (mul_le_mul_of_nonneg_left (integral_rpow_empCharFun_sub_le hn u hp)
        (by positivity : 0 ≤ (2 : ℝ) ^ (2 * p) * ‖φ₀‖ ^ (-(4 * p)))).trans_eq (by ring)
    have h_term2 : πμ₀.real E₂ * ((2 : ℝ) ^ (2 * p) * (n : ℝ) ^ p) ≤
        (2 : ℝ) ^ (2 * p + 1) * (128 : ℝ) ^ (2 * p) * ((Nat.ceil (2 * p)).factorial : ℝ) *
          ((n : ℝ) ^ (-p) * ‖φ₀‖ ^ (-(4 * p))) :=
      (mul_le_mul_of_nonneg_right h_E₂_tail (by positivity)).trans <|
        ((mul_le_mul_of_nonneg_left h_np_exp (by positivity :
          0 ≤ (2 : ℝ) ^ (2 * p + 1))).trans_eq' (by
          rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0) (2 * p)]; ring)).trans_eq (by ring)
    refine h_mono.trans ((add_le_add h_term1 h_term2).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by dsimp only [C]; linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 6) (2 * p)])
      (by positivity)

end Papers.arxiv_2011_12697
