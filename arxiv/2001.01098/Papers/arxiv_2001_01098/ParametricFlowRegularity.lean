module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2001_01098.ParametricFlow

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Holomorphic Regularity and `L^{2m}` Partial-Sum Convergence of `paramFlow`

Establishes termwise complex differentiability (`hasDerivAt_paramFlow_eps`,
`hasDerivAt_paramFlow_del`), identification with `partialDerivEps` and `partialDerivDel`,
global `P`-almost-sure joint continuity and entire analyticity in `(ε, δ) ∈ ℂ²`
(`ae_summable_and_continuous_paramFlow`), and `L^{2m}` (`1 ≤ m`) uniform partial-sum convergence
(`paramFlow_memLp_partialSum_tendsto`) for `paramFlow` (`arXiv:2001.01098v5`).

## Main declarations

- `Papers.arxiv_2001_01098.hasDerivAt_paramFlow_eps`,
  `Papers.arxiv_2001_01098.hasDerivAt_paramFlow_del`
- `Papers.arxiv_2001_01098.partialDerivEps_paramFlow`,
  `Papers.arxiv_2001_01098.partialDerivDel_paramFlow`
- `Papers.arxiv_2001_01098.ae_summable_and_continuous_paramFlow`
- `Papers.arxiv_2001_01098.paramFlow_memLp_partialSum_tendsto`

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`, Lemma 2.10
  `\label{lem:preliminary}`, items i)–ii), lines 1748–1754).

## Formalization notes

None in this module (see `Papers.arxiv_2001_01098.ParametricFlowEstimates` for the
`\eqref{eq:derestimates_Xepsdel}` origin exponent repair and counterexample).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

private lemma matrixFrobNorm_sum_le {ι 𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) 𝕜) :
    Matrix.matrixFrobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Matrix.matrixFrobNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.matrixFrobNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma matrixFrobNorm_tsum_le {α : Type*} {d : ℕ} {f : α → Matrix (Fin d) (Fin d) ℂ}
    (hf : Summable f) (hfn : Summable (fun a ↦ Matrix.matrixFrobNorm (f a))) :
    Matrix.matrixFrobNorm (∑' a, f a) ≤ ∑' a, Matrix.matrixFrobNorm (f a) :=
  le_of_tendsto_of_tendsto (Matrix.continuous_matrixFrobNorm.continuousAt.tendsto.comp hf.hasSum)
    hfn.hasSum (.of_forall fun F ↦ matrixFrobNorm_sum_le F f)

private lemma norm_withLp_fst_le (z : WithLp 2 (ℂ × ℂ)) : ‖(WithLp.ofLp z).1‖ ≤ ‖z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)

private lemma norm_withLp_snd_le (z : WithLp 2 (ℂ × ℂ)) : ‖(WithLp.ofLp z).2‖ ≤ ‖z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)

private def inlCLM : ℂ →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun ε ↦ WithLp.toLp 2 (ε, 0),
      map_add' := fun _ _ ↦ (WithLp.ext_iff 2).mpr (by simp),
      map_smul' := fun _ _ ↦ (WithLp.ext_iff 2).mpr (by simp) }
    1 fun ε ↦ by
      change ‖WithLp.toLp 2 (ε, (0 : ℂ))‖ ≤ 1 * ‖ε‖
      rw [one_mul, WithLp.norm_toLp_fst]

private def inrCLM : ℂ →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun δ ↦ WithLp.toLp 2 (0, δ),
      map_add' := fun _ _ ↦ (WithLp.ext_iff 2).mpr (by simp),
      map_smul' := fun _ _ ↦ (WithLp.ext_iff 2).mpr (by simp) }
    1 fun δ ↦ by
      change ‖WithLp.toLp 2 ((0 : ℂ), δ)‖ ≤ 1 * ‖δ‖
      rw [one_mul, WithLp.norm_toLp_snd]

private def withLpFin2Equiv : WithLp 2 (ℂ × ℂ) ≃L[ℂ] (Fin 2 → ℂ) where
  toFun z := ![(WithLp.ofLp z).1, (WithLp.ofLp z).2]
  invFun v := WithLp.toLp 2 (v 0, v 1)
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := (WithLp.ext_iff 2).mpr (Prod.ext rfl rfl)
  right_inv _ := by ext i; fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℂ ℂ)
    · exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℂ ℂ)
  continuous_invFun := by
    rw [show (fun v : Fin 2 → ℂ ↦ WithLp.toLp 2 (v 0, v 1)) = fun v ↦
        v 0 • WithLp.toLp 2 ((1 : ℂ), (0 : ℂ)) + v 1 • WithLp.toLp 2 ((0 : ℂ), (1 : ℂ)) by
      funext v; exact (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp))]
    exact ((continuous_apply 0).smul continuous_const).add
      ((continuous_apply 1).smul continuous_const)

private lemma hasDerivAt_bivSeries_fst {d : ℕ} (Zℂ : ℕ → ℕ → Matrix (Fin d) (Fin d) ℂ)
    (S : ℕ → ℕ → ℝ) (hS_nn : ∀ a b, 0 ≤ S a b) (hZ_bd : ∀ a b, ‖Zℂ a b‖ ≤ S a b)
    (hsum : ∀ R : ℝ, 0 ≤ R → Summable (fun p : ℕ × ℕ ↦ R ^ (p.1 + p.2) * S p.1 p.2))
    (ε δ : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ∑' p : ℕ × ℕ, (w ^ p.1 * δ ^ p.2) • Zℂ p.1 p.2)
      (∑' p : ℕ × ℕ, (((p.1 : ℂ) + 1) * ε ^ p.1 * δ ^ p.2) • Zℂ (p.1 + 1) p.2) ε := by
  let R := max (‖ε‖ + 1) (max ‖δ‖ 1)
  have hR1 : 1 ≤ R := (le_max_right ‖δ‖ 1).trans (le_max_right _ _)
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  let g (p : ℕ × ℕ) (w : ℂ) := (w ^ p.1 * δ ^ p.2) • Zℂ p.1 p.2
  let g' (p : ℕ × ℕ) (w : ℂ) : Matrix (Fin d) (Fin d) ℂ := match p.1 with
    | 0 => 0
    | a + 1 => (((a : ℂ) + 1) * w ^ a * δ ^ p.2) • Zℂ (a + 1) p.2
  let u (p : ℕ × ℕ) := (2 * R) ^ (p.1 + p.2) * S p.1 p.2
  have hg : ∀ p (w : ℂ), w ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g p) (g' p w) w := fun ⟨a, b⟩ w _ ↦
    by rcases a with _ | a
       · simpa [g, g'] using hasDerivAt_const w ((δ ^ b) • Zℂ 0 b)
       · simpa [g, g', mul_assoc] using
           (((hasDerivAt_pow (a + 1) w).mul_const (δ ^ b)).smul_const _)
  have hg' : ∀ p (w : ℂ), w ∈ Metric.ball (0 : ℂ) R → ‖g' p w‖ ≤ u p := fun ⟨a, b⟩ w hw ↦ by
    rcases a with _ | a
    · simp only [g', norm_zero, u]; exact mul_nonneg (by positivity) (hS_nn 0 b)
    · have ha_n : ‖((a : ℂ) + 1)‖ = (a : ℝ) + 1 := by
        rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; rfl
      have ha2 : ((a : ℝ) + 1) ≤ (2 : ℝ) ^ (a + 1) := by exact_mod_cast (a + 1).lt_two_pow_self.le
      have hfac : (2 : ℝ) ^ (a + 1) * R ^ (a + 1) * R ^ b ≤ (2 * R) ^ (a + 1 + b) := by
        calc (2 : ℝ) ^ (a + 1) * R ^ (a + 1) * R ^ b
            ≤ (2 : ℝ) ^ (a + 1) * R ^ (a + 1) * ((2 : ℝ) ^ b * R ^ b) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
                (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) (by positivity)
          _ = (2 * R) ^ (a + 1 + b) := by rw [pow_add, mul_pow]; ring
      rw [norm_smul, norm_mul, norm_mul, norm_pow, norm_pow, ha_n]
      calc ((a : ℝ) + 1) * ‖w‖ ^ a * ‖δ‖ ^ b * ‖Zℂ (a + 1) b‖
          ≤ ((a : ℝ) + 1) * R ^ a * R ^ b * S (a + 1) b := mul_le_mul (mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
              (mem_ball_zero_iff.mp hw).le _) (by positivity))
            (pow_le_pow_left₀ (norm_nonneg _) ((le_max_left ‖δ‖ 1).trans (le_max_right _ _)) _)
            (by positivity) (by positivity)) (hZ_bd (a + 1) b) (norm_nonneg _) (by positivity)
        _ ≤ ((2 : ℝ) ^ (a + 1) * R ^ (a + 1) * R ^ b) * S (a + 1) b :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul ha2
              (pow_le_pow_right₀ hR1 (Nat.le_succ a)) (by positivity) (by positivity))
              (by positivity)) (hS_nn _ _)
        _ ≤ u (a + 1, b) := mul_le_mul_of_nonneg_right hfac (hS_nn _ _)
  have hu : Summable u := hsum (2 * R) (by positivity)
  have hg0 : Summable (fun p ↦ g p 0) := Summable.of_norm_bounded hu fun p ↦ by
    rw [norm_smul, norm_mul, norm_pow, norm_pow]
    calc ‖(0 : ℂ)‖ ^ p.1 * ‖δ‖ ^ p.2 * ‖Zℂ p.1 p.2‖
        ≤ R ^ p.1 * R ^ p.2 * S p.1 p.2 := mul_le_mul (mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) (by rw [norm_zero]; exact hR_pos.le) _)
          (pow_le_pow_left₀ (norm_nonneg _) ((le_max_left ‖δ‖ 1).trans (le_max_right _ _)) _)
          (by positivity) (by positivity)) (hZ_bd p.1 p.2) (norm_nonneg _) (by positivity)
      _ ≤ (2 * R) ^ (p.1 + p.2) * S p.1 p.2 := by
          rw [← pow_add]; exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by linarith) _) (hS_nn p.1 p.2)
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hg hg' (Metric.mem_ball_self hR_pos) hg0
    (mem_ball_zero_iff.mpr ((lt_add_one ‖ε‖).trans_le (le_max_left _ _)))
  have hderiv_eq : (∑' p : ℕ × ℕ, g' p ε) =
      ∑' p : ℕ × ℕ, (((p.1 : ℂ) + 1) * ε ^ p.1 * δ ^ p.2) • Zℂ (p.1 + 1) p.2 := by
    let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + 1, p.2)
    have hf : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by simp [f] at h; simp [h]
    have hsupp : Function.support (fun p ↦ g' p ε) ⊆ range f := by
      rintro ⟨a, b⟩ ha; rcases a with _ | a; · simp [g'] at ha
      exact ⟨(a, b), rfl⟩
    simpa only [f, g'] using (hf.tsum_eq hsupp).symm
  simpa only [g, hderiv_eq] using htsum

private lemma bivSeries_term_norm_le {d : ℕ} (Z : ℕ → ℕ → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → ℕ → ℝ) (hS_nn : ∀ a b, 0 ≤ S a b)
    (hZ_bd : ∀ a b r, Matrix.matrixFrobNorm (Z a b r) ≤ S a b)
    (aOff bOff : ℕ) (mFn : ℕ × ℕ → ℂ) (hm_bd : ∀ p, ‖mFn p‖ ≤ 2 * (2 : ℝ) ^ (p.1 + p.2))
    {R : ℝ} (hR : 1 ≤ R) (p : ℕ × ℕ) {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ ≤ R) (hw₂ : ‖w₂‖ ≤ R) (r : ℝ≥0) :
    ‖(mFn p * w₁ ^ p.1 * w₂ ^ p.2) • (Z (p.1 + aOff) (p.2 + bOff) r).map Complex.ofRealHom‖ ≤
      2 * ((2 * R) ^ (p.1 + aOff + (p.2 + bOff)) * S (p.1 + aOff) (p.2 + bOff)) := by
  have hZℂ : ‖(Z (p.1 + aOff) (p.2 + bOff) r).map Complex.ofRealHom‖ ≤
      S (p.1 + aOff) (p.2 + bOff) :=
    (Matrix.l2_opNorm_le_matrixFrobNorm _).trans <|
      (frobNorm_ofReal_matrix _).symm ▸ hZ_bd _ _ r
  have hpow : (2 : ℝ) ^ (p.1 + p.2) * (R ^ p.1 * R ^ p.2) ≤
      (2 * R) ^ (p.1 + aOff + (p.2 + bOff)) := by
    calc (2 : ℝ) ^ (p.1 + p.2) * (R ^ p.1 * R ^ p.2) = (2 * R) ^ (p.1 + p.2) := by
          rw [← pow_add, mul_pow]
      _ ≤ (2 * R) ^ (p.1 + aOff + (p.2 + bOff)) := pow_le_pow_right₀ (by linarith) (by omega)
  rw [norm_smul, norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖mFn p‖ * ‖w₁‖ ^ p.1 * ‖w₂‖ ^ p.2 *
        ‖(Z (p.1 + aOff) (p.2 + bOff) r).map Complex.ofRealHom‖
      ≤ (2 * (2 : ℝ) ^ (p.1 + p.2)) * R ^ p.1 * R ^ p.2 * S (p.1 + aOff) (p.2 + bOff) := by
        gcongr; exact hm_bd p
    _ = 2 * ((2 : ℝ) ^ (p.1 + p.2) * (R ^ p.1 * R ^ p.2) * S (p.1 + aOff) (p.2 + bOff)) := by ring
    _ ≤ 2 * ((2 * R) ^ (p.1 + aOff + (p.2 + bOff)) * S (p.1 + aOff) (p.2 + bOff)) := by
        gcongr; exact hS_nn _ _

private lemma continuous_bivSeries {d : ℕ} (Z : ℕ → ℕ → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → ℕ → ℝ) (hS_nn : ∀ a b, 0 ≤ S a b)
    (hZ_bd : ∀ a b r, Matrix.matrixFrobNorm (Z a b r) ≤ S a b)
    (hsum : ∀ R : ℝ, 0 ≤ R → Summable (fun p : ℕ × ℕ ↦ R ^ (p.1 + p.2) * S p.1 p.2))
    (hcont : ∀ a b : ℕ, Continuous (Z a b))
    (aOff bOff : ℕ) (mFn : ℕ × ℕ → ℂ) (hm_bd : ∀ p, ‖mFn p‖ ≤ 2 * (2 : ℝ) ^ (p.1 + p.2)) :
    Continuous (fun p : ℝ≥0 × WithLp 2 (ℂ × ℂ) ↦ ∑' r : ℕ × ℕ,
      (mFn r * (WithLp.ofLp p.2).1 ^ r.1 * (WithLp.ofLp p.2).2 ^ r.2) •
        (Z (r.1 + aOff) (r.2 + bOff) p.1).map Complex.ofRealHom) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, z₀⟩
  let N := Nat.ceil ‖z₀‖ + 1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hsh : Function.Injective (fun r : ℕ × ℕ ↦ (r.1 + aOff, r.2 + bOff)) :=
    fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by simp at h; simp [h]
  have hmaj : Summable (fun r : ℕ × ℕ ↦ 2 * ((2 * (N : ℝ)) ^ (r.1 + aOff + (r.2 + bOff)) *
      S (r.1 + aOff) (r.2 + bOff))) :=
    ((hsum (2 * N) (by positivity)).comp_injective hsh).mul_left 2
  have hco : ContinuousOn (fun p : ℝ≥0 × WithLp 2 (ℂ × ℂ) ↦ ∑' r : ℕ × ℕ,
      (mFn r * (WithLp.ofLp p.2).1 ^ r.1 * (WithLp.ofLp p.2).2 ^ r.2) •
        (Z (r.1 + aOff) (r.2 + bOff) p.1).map Complex.ofRealHom)
      (Set.univ ×ˢ Metric.ball (0 : WithLp 2 (ℂ × ℂ)) (N : ℝ)) :=
    continuousOn_tsum (fun r ↦ (((continuous_const.mul
      (((continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℂ ℂ)).comp continuous_snd).pow r.1)).mul
      (((continuous_snd.comp
        (WithLp.prod_continuous_ofLp 2 ℂ ℂ)).comp continuous_snd).pow r.2)).smul
      ((continuous_map_ofRealMatrix.comp (hcont (r.1 + aOff) (r.2 + bOff))).comp
        continuous_fst)).continuousOn)
      hmaj fun r ⟨t, z⟩ hz ↦ bivSeries_term_norm_le Z S hS_nn hZ_bd aOff bOff mFn hm_bd hN1 r
        ((norm_withLp_fst_le z).trans (mem_ball_zero_iff.mp hz.2).le)
        ((norm_withLp_snd_le z).trans (mem_ball_zero_iff.mp hz.2).le) t
  exact hco.continuousAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
    ⟨trivial, mem_ball_zero_iff.mpr (lt_of_le_of_lt (Nat.le_ceil ‖z₀‖) (by norm_cast; omega))⟩)

private lemma analyticOnNhd_bivSeries {d : ℕ} (Z : ℕ → ℕ → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → ℕ → ℝ) (hS_nn : ∀ a b, 0 ≤ S a b)
    (hZ_bd : ∀ a b r, Matrix.matrixFrobNorm (Z a b r) ≤ S a b)
    (hsum : ∀ R : ℝ, 0 ≤ R → Summable (fun p : ℕ × ℕ ↦ R ^ (p.1 + p.2) * S p.1 p.2))
    (hcont : ∀ a b : ℕ, Continuous (Z a b))
    (aOff bOff : ℕ) (mFn : ℕ × ℕ → ℂ) (hm_bd : ∀ p, ‖mFn p‖ ≤ 2 * (2 : ℝ) ^ (p.1 + p.2))
    (t : ℝ≥0) :
    AnalyticOnNhd ℂ (fun z : WithLp 2 (ℂ × ℂ) ↦ ∑' r : ℕ × ℕ,
      (mFn r * (WithLp.ofLp z).1 ^ r.1 * (WithLp.ofLp z).2 ^ r.2) •
        (Z (r.1 + aOff) (r.2 + bOff) t).map Complex.ofRealHom) univ := by
  have hC := (continuous_bivSeries Z S hS_nn hZ_bd hsum hcont aOff bOff mFn hm_bd).comp
    ((continuous_const (y := t)).prodMk continuous_id)
  let F : (Fin 2 → ℂ) → Matrix (Fin d) (Fin d) ℂ := fun v ↦ ∑' p : ℕ × ℕ,
    (mFn p * v 0 ^ p.1 * v 1 ^ p.2) • (Z (p.1 + aOff) (p.2 + bOff) t).map Complex.ofRealHom
  have hF_an : AnalyticOnNhd ℂ F univ := by
    refine ContinuousOn.analyticOnNhd_of_differentiableAt_update
      ((hC.comp withLpFin2Equiv.symm.continuous).continuousOn) isOpen_univ fun v _ i ↦ ?_
    let R := max (‖v 0‖ + 1) (max (‖v 1‖ + 1) 1)
    have hR1 : 1 ≤ R := (le_max_right (‖v 1‖ + 1) 1).trans (le_max_right _ _)
    have hsh : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + aOff, p.2 + bOff)) :=
      fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by simp at h; simp [h]
    have hmaj : Summable (fun p : ℕ × ℕ ↦ 2 * ((2 * R) ^ (p.1 + aOff + (p.2 + bOff)) *
        S (p.1 + aOff) (p.2 + bOff))) :=
      ((hsum (2 * R) (by positivity)).comp_injective hsh).mul_left 2
    have hdiff : DifferentiableOn ℂ (fun x : ℂ ↦ F (Function.update v i x)) (Metric.ball 0 R) := by
      refine Complex.differentiableOn_tsum_of_summable_norm hmaj (fun p ↦ ?_)
        Metric.isOpen_ball fun p x hx ↦ ?_
      · fin_cases i <;> dsimp only [Fin.zero_eta, Fin.isValue]
        · exact (((((differentiable_pow (𝕜 := ℂ) p.1).const_mul (mFn p)).mul_const
            (v 1 ^ p.2))).smul_const
            ((Z (p.1 + aOff) (p.2 + bOff) t).map Complex.ofRealHom)).differentiableOn.congr
            fun x _ ↦ by simp
        · exact (((differentiable_const (mFn p * v 0 ^ p.1)).mul
            (differentiable_pow (𝕜 := ℂ) p.2)).smul_const
            ((Z (p.1 + aOff) (p.2 + bOff) t).map Complex.ofRealHom)).differentiableOn.congr
            fun x _ ↦ by simp
      · have hx_lt : ‖x‖ < R := mem_ball_zero_iff.mp hx
        have hv0 : ‖Function.update v i x 0‖ ≤ R := by
          fin_cases i
          · simpa using hx_lt.le
          · simp only [Fin.mk_one, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
              Function.update_of_ne]
            exact (by linarith : ‖v 0‖ ≤ ‖v 0‖ + 1).trans (le_max_left _ _)
        have hv1 : ‖Function.update v i x 1‖ ≤ R := by
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true,
              Function.update_of_ne]
            exact (by linarith : ‖v 1‖ ≤ ‖v 1‖ + 1).trans
              ((le_max_left _ _).trans (le_max_right _ _))
          · simpa using hx_lt.le
        exact bivSeries_term_norm_le Z S hS_nn hZ_bd aOff bOff mFn hm_bd hR1 p hv0 hv1 t
    fin_cases i
    · exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
        ((lt_add_one ‖v 0‖).trans_le (le_max_left _ _))))
    · exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
        ((lt_add_one ‖v 1‖).trans_le ((le_max_left _ _).trans (le_max_right _ _)))))
  intro z _; exact ((hF_an (withLpFin2Equiv z) trivial).comp
    (withLpFin2Equiv.toContinuousLinearMap.analyticAt z)).congr
    (.of_forall fun w ↦ by simp [F, withLpFin2Equiv])

/-- **Termwise `ε`-differentiability of `paramFlow`** at any path `ω` with geometric-factorial
coefficient summability. -/
theorem hasDerivAt_paramFlow_eps {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {T : ℝ≥0}
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {ω : Ω}
    (hsum : ∀ R : ℝ, 0 ≤ R → Summable (fun p : ℕ × ℕ ↦ R ^ (p.1 + p.2) *
      sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 T)))
    (hcont : ∀ a b : ℕ, Continuous (fun r ↦ picardBivCoeff hW T A B a b r ω))
    (ε δ : ℂ) (t : ℝ≥0) :
    HasDerivAt (fun w : ℂ ↦ paramFlow hW T A B w δ t ω)
      (paramFlowEpsDeriv hW T A B ε δ t ω) ε := by
  let S (a b : ℕ) :=
    sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B a b r ω)) '' Icc 0 T)
  let Zℂ (a b : ℕ) := (picardBivCoeff hW T A B a b (min t T) ω).map Complex.ofRealHom
  have hZ_bd (a b : ℕ) : ‖Zℂ a b‖ ≤ S a b := (Matrix.l2_opNorm_le_matrixFrobNorm _).trans <|
    (frobNorm_ofReal_matrix _).symm ▸ le_csSup
      (isCompact_Icc.image (Matrix.continuous_matrixFrobNorm.comp (hcont a b))).bddAbove
      ⟨min t T, ⟨zero_le, min_le_right t T⟩, rfl⟩
  simpa only [paramFlow_def, paramFlowEpsDeriv_def, Zℂ] using
    hasDerivAt_bivSeries_fst Zℂ S (fun a b ↦ sSup_frobNorm_picard_nonneg hW a b T ω) hZ_bd hsum ε δ

/-- **Termwise `δ`-differentiability of `paramFlow`** at any path `ω` with geometric-factorial
coefficient summability. -/
theorem hasDerivAt_paramFlow_del {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {T : ℝ≥0}
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {ω : Ω}
    (hsum : ∀ R : ℝ, 0 ≤ R → Summable (fun p : ℕ × ℕ ↦ R ^ (p.1 + p.2) *
      sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 T)))
    (hcont : ∀ a b : ℕ, Continuous (fun r ↦ picardBivCoeff hW T A B a b r ω))
    (ε δ : ℂ) (t : ℝ≥0) :
    HasDerivAt (fun w : ℂ ↦ paramFlow hW T A B ε w t ω)
      (paramFlowDelDeriv hW T A B ε δ t ω) δ := by
  let S' (a b : ℕ) :=
    sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B b a r ω)) '' Icc 0 T)
  let Zℂ' (a b : ℕ) := (picardBivCoeff hW T A B b a (min t T) ω).map Complex.ofRealHom
  have hZ'_bd (a b : ℕ) : ‖Zℂ' a b‖ ≤ S' a b := (Matrix.l2_opNorm_le_matrixFrobNorm _).trans <|
    (frobNorm_ofReal_matrix _).symm ▸ le_csSup
      (isCompact_Icc.image (Matrix.continuous_matrixFrobNorm.comp (hcont b a))).bddAbove
      ⟨min t T, ⟨zero_le, min_le_right t T⟩, rfl⟩
  have hsum' : ∀ R : ℝ, 0 ≤ R → Summable (fun p : ℕ × ℕ ↦ R ^ (p.1 + p.2) * S' p.1 p.2) :=
    fun R hR ↦ ((Equiv.prodComm ℕ ℕ).summable_iff.mpr (hsum R hR)).congr fun p ↦ by
      simp [S', add_comm p.1 p.2]
  have hd := hasDerivAt_bivSeries_fst Zℂ' S' (fun a b ↦ sSup_frobNorm_picard_nonneg hW b a T ω)
    hZ'_bd hsum' δ ε
  have heq_f : (fun w : ℂ ↦ ∑' p : ℕ × ℕ, (w ^ p.1 * ε ^ p.2) • Zℂ' p.1 p.2) =
      fun w : ℂ ↦ paramFlow hW T A B ε w t ω := funext fun w ↦ by
    rw [paramFlow_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]; congr 1; ext p; simp [Zℂ', mul_comm]
  have heq_d : (∑' p : ℕ × ℕ, (((p.1 : ℂ) + 1) * δ ^ p.1 * ε ^ p.2) • Zℂ' (p.1 + 1) p.2) =
      paramFlowDelDeriv hW T A B ε δ t ω := by
    rw [paramFlowDelDeriv_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
    refine tsum_congr fun p ↦ ?_
    simp only [Zℂ', Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [show ((p.2 : ℂ) + 1) * δ ^ p.2 * ε ^ p.1 = ((p.2 : ℂ) + 1) * ε ^ p.1 * δ ^ p.2 by ring]
  rwa [heq_f, heq_d] at hd

/-- Identification of `partialDerivEps` of `paramFlow` with `paramFlowEpsDeriv`. -/
theorem partialDerivEps_paramFlow {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {T : ℝ≥0}
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {ω : Ω}
    (hsum : ∀ R : ℝ, 0 ≤ R → Summable (fun p : ℕ × ℕ ↦ R ^ (p.1 + p.2) *
      sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 T)))
    (hcont : ∀ a b : ℕ, Continuous (fun r ↦ picardBivCoeff hW T A B a b r ω))
    (ε δ : ℂ) (t : ℝ≥0) :
    partialDerivEps (fun s z ↦ paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 s ω)
        t (WithLp.toLp 2 (ε, δ)) = paramFlowEpsDeriv hW T A B ε δ t ω := by
  rw [partialDerivEps_toLp]; exact (hasDerivAt_paramFlow_eps hW hsum hcont ε δ t).deriv

/-- Identification of `partialDerivDel` of `paramFlow` with `paramFlowDelDeriv`. -/
theorem partialDerivDel_paramFlow {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {T : ℝ≥0}
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {ω : Ω}
    (hsum : ∀ R : ℝ, 0 ≤ R → Summable (fun p : ℕ × ℕ ↦ R ^ (p.1 + p.2) *
      sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 T)))
    (hcont : ∀ a b : ℕ, Continuous (fun r ↦ picardBivCoeff hW T A B a b r ω))
    (ε δ : ℂ) (t : ℝ≥0) :
    partialDerivDel (fun s z ↦ paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 s ω)
        t (WithLp.toLp 2 (ε, δ)) = paramFlowDelDeriv hW T A B ε δ t ω := by
  rw [partialDerivDel_toLp]; exact (hasDerivAt_paramFlow_del hW hsum hcont ε δ t).deriv

/-- **Global `P`-a.s. regularity of `paramFlow`, `paramFlowEpsDeriv`, and `paramFlowDelDeriv`**. -/
theorem ae_summable_and_continuous_paramFlow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) :
    ∀ᵐ ω ∂P,
      (∀ R : ℝ, 0 ≤ R → Summable (fun p : ℕ × ℕ ↦ R ^ (p.1 + p.2) *
        sSup ((fun r ↦ Matrix.matrixFrobNorm
          (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 T))) ∧
      (∀ a b : ℕ, Continuous (fun r ↦ picardBivCoeff hW T A B a b r ω)) ∧
      Continuous (fun p : ℝ≥0 × WithLp 2 (ℂ × ℂ) ↦
        paramFlow hW T A B (WithLp.ofLp p.2).1 (WithLp.ofLp p.2).2 p.1 ω) ∧
      Continuous (fun p : ℝ≥0 × WithLp 2 (ℂ × ℂ) ↦
        paramFlowEpsDeriv hW T A B (WithLp.ofLp p.2).1 (WithLp.ofLp p.2).2 p.1 ω) ∧
      Continuous (fun p : ℝ≥0 × WithLp 2 (ℂ × ℂ) ↦
        paramFlowDelDeriv hW T A B (WithLp.ofLp p.2).1 (WithLp.ofLp p.2).2 p.1 ω) ∧
      (∀ t : ℝ≥0, AnalyticOnNhd ℂ (fun z : WithLp 2 (ℂ × ℂ) ↦
        paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 t ω) univ) ∧
      (∀ t : ℝ≥0, AnalyticOnNhd ℂ (fun z : WithLp 2 (ℂ × ℂ) ↦
        paramFlowEpsDeriv hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 t ω) univ) ∧
      (∀ t : ℝ≥0, AnalyticOnNhd ℂ (fun z : WithLp 2 (ℂ × ℂ) ↦
        paramFlowDelDeriv hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 t ω) univ) ∧
      (∀ t : ℝ≥0, Differentiable ℂ (fun z : WithLp 2 (ℂ × ℂ) ↦
        paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 t ω)) ∧
      (∀ ε δ : ℂ, ∀ t : ℝ≥0,
        HasDerivAt (fun w : ℂ ↦ paramFlow hW T A B w δ t ω)
          (paramFlowEpsDeriv hW T A B ε δ t ω) ε ∧
        HasDerivAt (fun w : ℂ ↦ paramFlow hW T A B ε w t ω)
          (paramFlowDelDeriv hW T A B ε δ t ω) δ ∧
        partialDerivEps (fun s z ↦ paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 s ω)
            t (WithLp.toLp 2 (ε, δ)) = paramFlowEpsDeriv hW T A B ε δ t ω ∧
        partialDerivDel (fun s z ↦ paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 s ω)
            t (WithLp.toLp 2 (ε, δ)) = paramFlowDelDeriv hW T A B ε δ t ω ∧
        fderiv ℂ (fun z : WithLp 2 (ℂ × ℂ) ↦
            paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 t ω)
            (WithLp.toLp 2 (ε, δ)) (WithLp.toLp 2 (1, 0)) =
          paramFlowEpsDeriv hW T A B ε δ t ω ∧
        fderiv ℂ (fun z : WithLp 2 (ℂ × ℂ) ↦
            paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 t ω)
            (WithLp.toLp 2 (ε, δ)) (WithLp.toLp 2 (0, 1)) =
          paramFlowDelDeriv hW T A B ε δ t ω) := by
  have hae_nat : ∀ᵐ ω ∂P, ∀ N : ℕ, Summable (fun p : ℕ × ℕ ↦ (N : ℝ) ^ (p.1 + p.2) *
      sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 T)) :=
    ae_all_iff.mpr fun N ↦ (memLp_tsum_sSup_frobNorm_picardBivCoeff hW hc hA hB (m := 1) le_rfl
      le_rfl (Nat.cast_nonneg N)).1
  have hae_cont : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ,
      Continuous (fun r ↦ picardBivCoeff hW T A B p.1 p.2 r ω) :=
    ae_all_iff.mpr fun p ↦ ae_continuous_picardBivCoeff hW hc hA hB p.1 p.2
  filter_upwards [hae_nat, hae_cont] with ω hsum_nat hcont_p
  have hsum : ∀ R : ℝ, 0 ≤ R → Summable (fun p : ℕ × ℕ ↦ R ^ (p.1 + p.2) *
      sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 T)) :=
    fun R hR ↦ Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg (pow_nonneg hR _) (sSup_frobNorm_picard_nonneg hW p.1 p.2 T ω))
      (fun p ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR (Nat.le_ceil R) _)
        (sSup_frobNorm_picard_nonneg hW p.1 p.2 T ω)) (hsum_nat (Nat.ceil R))
  have hcont (a b : ℕ) := hcont_p (a, b)
  let Z (a b : ℕ) (r : ℝ≥0) := picardBivCoeff hW T A B a b (min r T) ω
  let S (a b : ℕ) :=
    sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B a b r ω)) '' Icc 0 T)
  have hZ_bd (a b : ℕ) (r : ℝ≥0) : Matrix.matrixFrobNorm (Z a b r) ≤ S a b := le_csSup
    (isCompact_Icc.image (Matrix.continuous_matrixFrobNorm.comp (hcont a b))).bddAbove
    ⟨min r T, ⟨zero_le, min_le_right r T⟩, rfl⟩
  have hZ_cont (a b : ℕ) : Continuous (Z a b) :=
    (hcont a b).comp (continuous_id.min continuous_const)
  have hm0 (p : ℕ × ℕ) : ‖(1 : ℂ)‖ ≤ 2 * (2 : ℝ) ^ (p.1 + p.2) := by
    simpa only [norm_one] using
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  have hm_n (k n : ℕ) (hk : k ≤ n) : ‖((k : ℂ) + 1)‖ ≤ 2 * (2 : ℝ) ^ n := by
    rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]
    calc ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast (k + 1).lt_two_pow_self.le
      _ = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
      _ ≤ 2 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk)
          (by positivity)
  have hm1 (p : ℕ × ℕ) := hm_n p.1 (p.1 + p.2) (Nat.le_add_right _ _)
  have hm2 (p : ℕ × ℕ) := hm_n p.2 (p.1 + p.2) (Nat.le_add_left _ _)
  have hS_nn (a b : ℕ) : 0 ≤ S a b := sSup_frobNorm_picard_nonneg hW a b T ω
  have han0 : ∀ t : ℝ≥0, AnalyticOnNhd ℂ (fun z : WithLp 2 (ℂ × ℂ) ↦
      paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 t ω) univ := fun t ↦ by
    simpa only [paramFlow_def, add_zero, one_mul, min_self] using
      analyticOnNhd_bivSeries Z S hS_nn hZ_bd hsum hZ_cont 0 0 (fun _ ↦ 1) hm0 t
  have hdiff (t : ℝ≥0) : Differentiable ℂ (fun z : WithLp 2 (ℂ × ℂ) ↦
      paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 t ω) :=
    fun z ↦ (han0 t z trivial).differentiableAt
  refine ⟨hsum, hcont, ?_, ?_, ?_, han0, ?_, ?_, hdiff, fun ε δ t ↦ ?_⟩
  · simpa only [paramFlow_def, add_zero, one_mul] using
      continuous_bivSeries Z S hS_nn hZ_bd hsum hZ_cont 0 0 (fun _ ↦ 1) hm0
  · simpa only [paramFlowEpsDeriv_def, add_zero] using
      continuous_bivSeries Z S hS_nn hZ_bd hsum hZ_cont 1 0 (fun p ↦ (p.1 : ℂ) + 1) hm1
  · simpa only [paramFlowDelDeriv_def, add_zero] using
      continuous_bivSeries Z S hS_nn hZ_bd hsum hZ_cont 0 1 (fun p ↦ (p.2 : ℂ) + 1) hm2
  · intro t; simpa only [paramFlowEpsDeriv_def, add_zero, min_self] using
      analyticOnNhd_bivSeries Z S hS_nn hZ_bd hsum hZ_cont 1 0 (fun p ↦ (p.1 : ℂ) + 1) hm1 t
  · intro t; simpa only [paramFlowDelDeriv_def, add_zero, min_self] using
      analyticOnNhd_bivSeries Z S hS_nn hZ_bd hsum hZ_cont 0 1 (fun p ↦ (p.2 : ℂ) + 1) hm2 t
  · have hdeps := hasDerivAt_paramFlow_eps hW hsum hcont ε δ t
    have hddel := hasDerivAt_paramFlow_del hW hsum hcont ε δ t
    let G (z : WithLp 2 (ℂ × ℂ)) := paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 t ω
    have h1 : ∀ w b : ℂ, inlCLM w + WithLp.toLp 2 (0, b) = WithLp.toLp 2 (w, b) := fun w b ↦
      (WithLp.ext_iff 2).mpr (Prod.ext (by simp [inlCLM]) (by simp [inlCLM]))
    have h2 : ∀ a w : ℂ, WithLp.toLp 2 (a, 0) + inrCLM w = WithLp.toLp 2 (a, w) := fun a w ↦
      (WithLp.ext_iff 2).mpr (Prod.ext (by simp [inrCLM]) (by simp [inrCLM]))
    have hf_eps : fderiv ℂ G (WithLp.toLp 2 (ε, δ)) (WithLp.toLp 2 (1, 0)) =
        paramFlowEpsDeriv hW T A B ε δ t ω := by
      have hF : HasFDerivAt G (fderiv ℂ G (WithLp.toLp 2 (ε, δ)))
          (inlCLM ε + WithLp.toLp 2 (0, δ)) :=
        (h1 ε δ).symm ▸ (hdiff t (WithLp.toLp 2 (ε, δ))).hasFDerivAt
      have hc1 := hF.comp_hasDerivAt ε ((inlCLM.hasDerivAt.add_const _).congr_deriv rfl)
      rw [show G ∘ (fun x ↦ inlCLM x + WithLp.toLp 2 (0, δ)) =
          fun w ↦ paramFlow hW T A B w δ t ω from funext fun w ↦ by simp [G, h1 w δ]] at hc1
      rw [← show inlCLM 1 = WithLp.toLp 2 (1, 0) from rfl]
      exact hc1.unique hdeps
    have hf_del : fderiv ℂ G (WithLp.toLp 2 (ε, δ)) (WithLp.toLp 2 (0, 1)) =
        paramFlowDelDeriv hW T A B ε δ t ω := by
      have hF : HasFDerivAt G (fderiv ℂ G (WithLp.toLp 2 (ε, δ)))
          (WithLp.toLp 2 (ε, 0) + inrCLM δ) :=
        (h2 ε δ).symm ▸ (hdiff t (WithLp.toLp 2 (ε, δ))).hasFDerivAt
      have hc2 := hF.comp_hasDerivAt δ ((inrCLM.hasDerivAt.const_add _).congr_deriv rfl)
      rw [show G ∘ (fun x ↦ WithLp.toLp 2 (ε, 0) + inrCLM x) =
          fun w ↦ paramFlow hW T A B ε w t ω from funext fun w ↦ by simp [G, h2 ε w]] at hc2
      rw [← show inrCLM 1 = WithLp.toLp 2 (0, 1) from rfl]
      exact hc2.unique hddel
    exact ⟨hdeps, hddel, partialDerivEps_paramFlow hW hsum hcont ε δ t,
      partialDerivDel_paramFlow hW hsum hcont ε δ t, hf_eps, hf_del⟩

private lemma eLpNorm_two_mul_tendsto_zero_of_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m : ℕ} (hm : 1 ≤ m) {D : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hD_aem : ∀ N, AEStronglyMeasurable (D N) P) (hG_lp : MemLp G (2 * m : ℕ) P)
    (hD_bd : ∀ N, ∀ᵐ ω ∂P, 0 ≤ D N ω ∧ ‖D N ω‖ ≤ ‖G ω‖)
    (hD_lim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ D N ω) atTop (𝓝 0)) :
    Tendsto (fun N ↦ eLpNorm (D N) (2 * m : ℕ) P) atTop (𝓝 0) := by
  have hne0 : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
  have hnet : ((2 * m : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (2 * m)
  have hG_pow : Integrable (fun ω ↦ ‖G ω‖ ^ (2 * m)) P := by
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using
      hG_lp.integrable_norm_rpow hne0 hnet
  have hDN_int (N : ℕ) : Integrable (fun ω ↦ D N ω ^ (2 * m)) P :=
    hG_pow.mono' ((hD_aem N).pow (2 * m)) ((hD_bd N).mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg ((even_two_mul m).pow_nonneg _), ← (even_two_mul m).pow_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hω.2) (2 * m))
  have hpow_tendsto : Tendsto (fun N ↦ ∫ ω, D N ω ^ (2 * m) ∂P) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P from by simp]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖G ω‖ ^ (2 * m))
      (fun N ↦ (hD_aem N).pow (2 * m)) hG_pow (fun N ↦ (hD_bd N).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg ((even_two_mul m).pow_nonneg _)]
        have hbd := hω.2; rw [Real.norm_of_nonneg hω.1] at hbd; exact pow_le_pow_left₀ hω.1 hbd _)
      (hD_lim.mono fun ω hω ↦ by simpa [zero_pow (by omega : 2 * m ≠ 0)] using hω.pow (2 * m))
  have h_eq (N : ℕ) : eLpNorm (D N) (2 * m : ℕ) P =
      (ENNReal.ofReal (∫ ω, D N ω ^ (2 * m) ∂P)) ^ (1 / ((2 * m : ℕ) : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne0 hnet (hD_aem N),
      ENNReal.toReal_natCast]; congr 1
    rw [ofReal_integral_eq_lintegral_ofReal (hDN_int N)
      (.of_forall fun _ ↦ (even_two_mul m).pow_nonneg _)]
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _),
        (even_two_mul m).pow_abs]
  simp_rw [h_eq]
  rw [show (0 : ℝ≥0∞) = (ENNReal.ofReal 0) ^ (1 / ((2 * m : ℕ) : ℝ)) by
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by positivity)]]
  exact (ENNReal.continuous_rpow_const.tendsto _).comp
    ((ENNReal.continuous_ofReal.tendsto 0).comp hpow_tendsto)

private lemma tsum_sub_sum_eq {E : Type*} [NormedAddCommGroup E]
    (S : Finset (ℕ × ℕ)) {u : ℕ × ℕ → E} (hu : Summable u) :
    (∑' p, u p) - ∑ p ∈ S, u p = ∑' p, if p ∈ S then 0 else u p := by
  have h1 : ∑ p ∈ S, u p = ∑' p, if p ∈ S then u p else 0 :=
    ((tsum_eq_sum (s := S) (fun _ hp ↦ ite_eq_right hp)).trans
      (Finset.sum_congr rfl fun _ hp ↦ ite_eq_left hp)).symm
  rw [h1, ← hu.tsum_sub (summable_of_ne_finset_zero (s := S) fun _ hp ↦ ite_eq_right hp)]
  exact tsum_congr fun p ↦ by by_cases hp : p ∈ S <;> simp [hp]

private lemma matrixFrobNorm_tsum_sub_sum_le {d : ℕ} (S : Finset (ℕ × ℕ))
    {f : ℕ × ℕ → Matrix (Fin d) (Fin d) ℂ} {g : ℕ × ℕ → ℝ} (hg : Summable g)
    (hfg : ∀ p, Matrix.matrixFrobNorm (f p) ≤ g p) :
    Matrix.matrixFrobNorm ((∑' p, f p) - ∑ p ∈ S, f p) ≤ (∑' p, g p) - ∑ p ∈ S, g p := by
  have hg0 (p : ℕ × ℕ) : 0 ≤ g p := (Matrix.matrixFrobNorm_nonneg _).trans (hfg p)
  have hf_sum : Summable f :=
    Summable.of_norm_bounded hg fun p ↦ (Matrix.l2_opNorm_le_matrixFrobNorm _).trans (hfg p)
  let hft (p : ℕ × ℕ) := if p ∈ S then 0 else f p
  let hgt (p : ℕ × ℕ) := if p ∈ S then 0 else g p
  have hle_t (p : ℕ × ℕ) : Matrix.matrixFrobNorm (hft p) ≤ hgt p := by
    by_cases hp : p ∈ S <;> simp [hft, hgt, hp, hfg p]
  have hft_sum : Summable hft := Summable.of_norm_bounded hg fun p ↦ by
    by_cases hp : p ∈ S
    · simp [hft, hp, hg0 p]
    · simp only [hft, hp, ↓reduceIte]; exact (Matrix.l2_opNorm_le_matrixFrobNorm _).trans (hfg p)
  have htn : Summable (fun p ↦ Matrix.matrixFrobNorm (hft p)) :=
    Summable.of_nonneg_of_le (fun _ ↦ Matrix.matrixFrobNorm_nonneg _)
      (fun p ↦ (hle_t p).trans (by by_cases hp : p ∈ S <;> simp [hgt, hp, hg0 p])) hg
  have hgn : Summable hgt := Summable.of_nonneg_of_le
    (fun p ↦ by by_cases hp : p ∈ S <;> simp [hgt, hp, hg0 p])
    (fun p ↦ by by_cases hp : p ∈ S <;> simp [hgt, hp, hg0 p]) hg
  rw [tsum_sub_sum_eq S hf_sum, tsum_sub_sum_eq S hg]
  exact (matrixFrobNorm_tsum_le hft_sum htn).trans (htn.tsum_le_tsum hle_t hgn)

private lemma paramFlow_sSup_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {T t : ℝ≥0} (ht : t ≤ T)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (ε δ : ℂ) {ω : Ω}
    (hsω : Summable (fun p : ℕ × ℕ ↦ (max ‖ε‖ ‖δ‖) ^ (p.1 + p.2) *
      sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 t)))
    (hcω : ∀ a b, Continuous (fun u ↦ picardBivCoeff hW T A B a b u ω)) (N : ℕ) :
    let G := ∑' p : ℕ × ℕ, (max ‖ε‖ ‖δ‖) ^ (p.1 + p.2) *
      sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 t)
    let SN := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ p.1 + p.2 ≤ N)
    let GN := ∑ p ∈ SN, (max ‖ε‖ ‖δ‖) ^ (p.1 + p.2) *
      sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 t)
    0 ≤ G ∧
    (∀ r ∈ Icc 0 t, Matrix.matrixFrobNorm (paramFlow hW T A B ε δ r ω) ≤ G) ∧
    (∀ r ∈ Icc 0 t, Matrix.matrixFrobNorm (paramFlowPartialSum hW T A B N ε δ r ω) ≤ G) ∧
    (∀ r ∈ Icc 0 t, Matrix.matrixFrobNorm
      (paramFlow hW T A B ε δ r ω - paramFlowPartialSum hW T A B N ε δ r ω) ≤ G - GN) := by
  have hR : 0 ≤ max ‖ε‖ ‖δ‖ := (norm_nonneg ε).trans (le_max_left _ _)
  have hterm (r : ℝ≥0) (hr : r ∈ Icc 0 t) (p : ℕ × ℕ) : Matrix.matrixFrobNorm ((ε ^ p.1 * δ ^ p.2) •
      (picardBivCoeff hW T A B p.1 p.2 (min r T) ω).map Complex.ofRealHom) ≤
      (max ‖ε‖ ‖δ‖) ^ (p.1 + p.2) * sSup ((fun u ↦ Matrix.matrixFrobNorm
        (picardBivCoeff hW T A B p.1 p.2 u ω)) '' Icc 0 t) := by
    rw [Matrix.matrixFrobNorm_smul, norm_mul, norm_pow, norm_pow, frobNorm_ofReal_matrix,
      min_eq_left (hr.2.trans ht), pow_add]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _) (by positivity) (by positivity))
      (le_csSup (isCompact_Icc.image (Matrix.continuous_matrixFrobNorm.comp (hcω p.1 p.2))).bddAbove
        ⟨r, hr, rfl⟩) (Matrix.matrixFrobNorm_nonneg _) (by positivity)
  have hG0 : 0 ≤ ∑' p : ℕ × ℕ, (max ‖ε‖ ‖δ‖) ^ (p.1 + p.2) *
      sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 t) :=
    tsum_nonneg fun p ↦ mul_nonneg (pow_nonneg hR _) (sSup_frobNorm_picard_nonneg hW p.1 p.2 t ω)
  refine ⟨hG0, fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hsum_r := Summable.of_norm_bounded hsω fun p ↦
      (Matrix.l2_opNorm_le_matrixFrobNorm _).trans (hterm r hr p)
    have hsum_rn :=
      Summable.of_nonneg_of_le (fun _ ↦ Matrix.matrixFrobNorm_nonneg _) (hterm r hr) hsω
    rw [paramFlow_def]
    exact (matrixFrobNorm_tsum_le hsum_r hsum_rn).trans (hsum_rn.tsum_le_tsum (hterm r hr) hsω)
  · rw [paramFlowPartialSum_def]
    exact (matrixFrobNorm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ ↦
      hterm r hr p).trans (hsω.sum_le_tsum _ fun p _ ↦
        mul_nonneg (pow_nonneg hR _) (sSup_frobNorm_picard_nonneg hW p.1 p.2 t ω)))
  · rw [paramFlow_def, paramFlowPartialSum_def]
    exact matrixFrobNorm_tsum_sub_sum_le _ hsω (hterm r hr)

private lemma sSup_frob_Icc_norm_le {d : ℕ} (f : ℝ≥0 → Matrix (Fin d) (Fin d) ℂ) {t : ℝ≥0} {C : ℝ}
    (hf : ContinuousOn f (Icc 0 t)) (hbd : ∀ r ∈ Icc 0 t, Matrix.matrixFrobNorm (f r) ≤ C) :
    0 ≤ sSup ((fun r ↦ Matrix.matrixFrobNorm (f r)) '' Icc 0 t) ∧
    sSup ((fun r ↦ Matrix.matrixFrobNorm (f r)) '' Icc 0 t) ≤ C :=
  ⟨(Matrix.matrixFrobNorm_nonneg _).trans (le_csSup (isCompact_Icc.image_of_continuousOn
    (Matrix.continuous_matrixFrobNorm.comp_continuousOn hf)).bddAbove
    ⟨0, left_mem_Icc.mpr zero_le, rfl⟩),
   csSup_le ⟨_, ⟨0, left_mem_Icc.mpr zero_le, rfl⟩⟩ fun _ ⟨r, hr, hy⟩ ↦ hy ▸ hbd r hr⟩

/-- Uniform `L^{2m}` (`1 ≤ m`) boundedness and convergence of total-degree bivariate Picard partial
sums `paramFlowPartialSum hW T A B N ε δ` to `paramFlow hW T A B ε δ` on `[0, t]`. -/
theorem paramFlow_memLp_partialSum_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ≥0} (ht : t ≤ T) (ε δ : ℂ) :
    MemLp (fun ω ↦ sSup ((fun r ↦ Matrix.matrixFrobNorm
      (paramFlow hW T A B ε δ r ω)) '' Icc 0 t)) (2 * m : ℕ) P ∧
    (∀ N : ℕ, MemLp (fun ω ↦ sSup ((fun r ↦ Matrix.matrixFrobNorm
      (paramFlowPartialSum hW T A B N ε δ r ω)) '' Icc 0 t)) (2 * m : ℕ) P) ∧
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ sSup ((fun r ↦ Matrix.matrixFrobNorm
      (paramFlow hW T A B ε δ r ω - paramFlowPartialSum hW T A B N ε δ r ω)) '' Icc 0 t))
      (2 * m : ℕ) P) atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  let R := max ‖ε‖ ‖δ‖
  have hR : 0 ≤ R := (norm_nonneg ε).trans (le_max_left _ _)
  obtain ⟨hae_sum, hG_lp⟩ := memLp_tsum_sSup_frobNorm_picardBivCoeff hW hc hA hB hm ht hR
  have hae_reg := ae_summable_and_continuous_paramFlow hW hc hA hB
  let G (ω : Ω) := ∑' p : ℕ × ℕ, R ^ (p.1 + p.2) *
    sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 t)
  have hX_meas (r : ℝ≥0) : Measurable (fun ω ↦ paramFlow hW T A B ε δ r ω) :=
    (measurable_paramFlow hW hc hA hB ε δ r).mono (ℱ.le r) le_rfl
  have hXN_meas (N : ℕ) (r : ℝ≥0) :
      Measurable (fun ω ↦ paramFlowPartialSum hW T A B N ε δ r ω) := by
    simp_rw [paramFlowPartialSum_def]
    exact Finset.measurable_sum _ fun p _ ↦ (continuous_const_smul _).measurable.comp
      (continuous_map_ofRealMatrix.measurable.comp
        (((isStronglyPredictable_picardBivCoeff hW hc hA hB p.1 p.2).stronglyAdapted (min r T)).mono
          (ℱ.le _) |>.measurable))
  have hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun r ↦ paramFlow hW T A B ε δ r ω) (Icc 0 t) :=
    hae_reg.mono fun ω hω ↦ (hω.2.2.1.comp (continuous_id.prodMk
      (continuous_const (y := WithLp.toLp 2 (ε, δ))))).continuousOn
  have hXN_cont (N : ℕ) : ∀ᵐ ω ∂P,
      ContinuousOn (fun r ↦ paramFlowPartialSum hW T A B N ε δ r ω) (Icc 0 t) := by
    simp_rw [paramFlowPartialSum_def]
    exact hae_reg.mono fun ω hω ↦ (continuous_finsetSum _ fun p _ ↦
      ((continuous_const_smul _).comp continuous_map_ofRealMatrix).comp
        ((hω.2.1 p.1 p.2).comp (continuous_id.min continuous_const))).continuousOn
  have hX_bd : ∀ᵐ ω ∂P, ‖sSup ((fun r ↦ Matrix.matrixFrobNorm
      (paramFlow hW T A B ε δ r ω)) '' Icc 0 t)‖ ≤ ‖G ω‖ := by
    filter_upwards [hae_sum, hae_reg, hX_cont] with ω hsω hreg hxc
    have hb := paramFlow_sSup_bounds hW ht ε δ hsω hreg.2.1 0
    have hs := sSup_frob_Icc_norm_le _ hxc hb.2.1
    rw [Real.norm_of_nonneg hs.1, Real.norm_of_nonneg hb.1]; exact hs.2
  have hXN_bd (N : ℕ) : ∀ᵐ ω ∂P, ‖sSup ((fun r ↦ Matrix.matrixFrobNorm
      (paramFlowPartialSum hW T A B N ε δ r ω)) '' Icc 0 t)‖ ≤ ‖G ω‖ := by
    filter_upwards [hae_sum, hae_reg, hXN_cont N] with ω hsω hreg hxnc
    have hb := paramFlow_sSup_bounds hW ht ε δ hsω hreg.2.1 N
    have hs := sSup_frob_Icc_norm_le _ hxnc hb.2.2.1
    rw [Real.norm_of_nonneg hs.1, Real.norm_of_nonneg hb.1]; exact hs.2
  have hD_bd (N : ℕ) : ∀ᵐ ω ∂P, 0 ≤ sSup ((fun r ↦ Matrix.matrixFrobNorm
      (paramFlow hW T A B ε δ r ω - paramFlowPartialSum hW T A B N ε δ r ω)) '' Icc 0 t) ∧
      ‖sSup ((fun r ↦ Matrix.matrixFrobNorm
        (paramFlow hW T A B ε δ r ω - paramFlowPartialSum hW T A B N ε δ r ω)) '' Icc 0 t)‖ ≤
        ‖G ω‖ := by
    filter_upwards [hae_sum, hae_reg, hX_cont, hXN_cont N] with ω hsω hreg hxc hxnc
    have hb := paramFlow_sSup_bounds hW ht ε δ hsω hreg.2.1 N
    have hs := sSup_frob_Icc_norm_le
      (fun r ↦ paramFlow hW T A B ε δ r ω - paramFlowPartialSum hW T A B N ε δ r ω)
      (hxc.sub hxnc) fun r hr ↦ (hb.2.2.2 r hr).trans (sub_le_self _ (Finset.sum_nonneg fun p _ ↦
        mul_nonneg (pow_nonneg hR _) (sSup_frobNorm_picard_nonneg hW p.1 p.2 t ω)))
    refine ⟨hs.1, ?_⟩
    rw [Real.norm_of_nonneg hs.1, Real.norm_of_nonneg hb.1]; exact hs.2
  have hD_lim : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ sSup ((fun r ↦ Matrix.matrixFrobNorm
      (paramFlow hW T A B ε δ r ω - paramFlowPartialSum hW T A B N ε δ r ω)) '' Icc 0 t))
      atTop (𝓝 0) := by
    filter_upwards [hae_sum, hae_reg, hX_cont, ae_all_iff.mpr hXN_cont] with ω hsω hreg hxc hxnc
    let SN (N : ℕ) : Finset (ℕ × ℕ) :=
      (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ p.1 + p.2 ≤ N)
    have hcof : Tendsto SN atTop atTop := tendsto_atTop_atTop.mpr fun A ↦
      ⟨A.sup (fun p ↦ p.1 + p.2), fun N hN ⟨a, b⟩ hab ↦ by
        have hle := (Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.1 + p.2) hab).trans hN
        dsimp at hle
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hle⟩⟩
    have hnn (N : ℕ) : 0 ≤ sSup ((fun r ↦ Matrix.matrixFrobNorm
        (paramFlow hW T A B ε δ r ω - paramFlowPartialSum hW T A B N ε δ r ω)) '' Icc 0 t) :=
      (Matrix.matrixFrobNorm_nonneg _).trans (le_csSup (isCompact_Icc.image_of_continuousOn
        (Matrix.continuous_matrixFrobNorm.comp_continuousOn (hxc.sub (hxnc N)))).bddAbove
        ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)
    have hsub (N : ℕ) : sSup ((fun r ↦ Matrix.matrixFrobNorm
        (paramFlow hW T A B ε δ r ω - paramFlowPartialSum hW T A B N ε δ r ω)) '' Icc 0 t) ≤
        G ω - ∑ p ∈ SN N, R ^ (p.1 + p.2) * sSup ((fun r ↦
          Matrix.matrixFrobNorm (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 t) :=
      csSup_le ⟨_, ⟨0, left_mem_Icc.mpr zero_le, rfl⟩⟩ fun _ ⟨r, hr, hy⟩ ↦
        hy ▸ (paramFlow_sSup_bounds hW ht ε δ hsω hreg.2.1 N).2.2.2 r hr
    exact squeeze_zero hnn hsub
      (by simpa [G] using (tendsto_const_nhds (x := G ω)).sub (hsω.hasSum.comp hcof))
  refine ⟨hG_lp.mono (aestronglyMeasurable_sSup_frob_Icc (fun q _ ↦ hX_meas q) hX_cont) hX_bd,
    fun N ↦ hG_lp.mono (aestronglyMeasurable_sSup_frob_Icc (fun q _ ↦ hXN_meas N q) (hXN_cont N))
      (hXN_bd N),
    eLpNorm_two_mul_tendsto_zero_of_ae_tendsto hm (fun N ↦ aestronglyMeasurable_sSup_frob_Icc
      (fun q _ ↦ (hX_meas q).sub (hXN_meas N q))
      ((hX_cont.and (hXN_cont N)).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2)) hG_lp hD_bd hD_lim⟩

end Papers.arxiv_2001_01098

end
end
