module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Khatana, Murti V. Salapaka,
   "DC-DistADMM: ADMM Algorithm for Constrained Distributed Optimization over Directed Graphs",
   arXiv:2003.13742 (v7), https://arxiv.org/abs/2003.13742, DOI:
   https://doi.org/10.1109/TAC.2022.3221856. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_13742.LinearRate
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Case-2 Counterexamples to Theorem 5

This module provides three zero-`sorry`, standard-Lean-axiom counterexamples refuting Theorem 5
(`\label{thm:linearrate}`, `Arxiv_after_final_submission.tex:1027-1033`) of Vivek Khatana and
Murti V. Salapaka, *"DC-DistADMM: ADMM Algorithm for Constrained Distributed Optimization over
Directed Graphs"*, `arXiv:2003.13742v7`:
- `Papers.arxiv_2003_13742.thm_linearrate_counterexample`: refutation in the full `m = 0`,
  topological `interior`, `0 < minEigAAT A`, exact consensus (`e_k = 0`), unique saddle-point
  regime (`p = 2, r = 1, ρ = 3/4 ∈ (1/(1+Δ), 1)`).
- `Papers.arxiv_2003_13742.thm_linearrate_slack_m_pos_counterexample`: refutation for `m > 0`
  (`m = 1`) with strictly interior iterates and `0 < minEigAAT A`.
- `Papers.arxiv_2003_13742.thm_linearrate_relint_counterexample`: refutation under the paper's
  literal `relint` hypothesis (`intrinsicInterior ℝ (X i)`) with `m = 0` and `0 < minEigAAT A`.
-/

public section

namespace Papers.arxiv_2003_13742

open Filter Topology Finset
open scoped InnerProductSpace

section Helpers

private def ceVec1 (c : ℝ) : AgentSpace 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ c
private lemma ceVec1_apply (c : ℝ) (j : Fin 1) : (ceVec1 c) j = c := rfl
private lemma ceVec1_of_agent (v : AgentSpace 1) : ceVec1 (v 0) = v := by
  ext j; rw [Fin.eq_zero j, ceVec1_apply]
private lemma ceInner_vec1 (a b : ℝ) : ⟪ceVec1 a, ceVec1 b⟫_ℝ = a * b := by
  rw [PiLp.inner_apply]; simp [ceVec1_apply, mul_comm]
private lemma ceNorm_sq_vec1 (c : ℝ) : ‖ceVec1 c‖ ^ 2 = c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [ceVec1_apply]
private def ceBox1 (R : ℝ) : Set (AgentSpace 1) := {z : AgentSpace 1 | z 0 ∈ Set.Icc (-R) R}

private lemma ceConvexOn_quad1 {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ConvexOn ℝ Set.univ (fun z : AgentSpace 1 ↦ a * (z 0 - b) ^ 2) :=
  ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hid : s * (a * (u 0 - b) ^ 2) + t * (a * (v 0 - b) ^ 2) -
        a * (s * u 0 + t * v 0 - b) ^ 2 = a * (s * t * (u 0 - v 0) ^ 2) := by
      rw [show s = 1 - t by linarith]; ring
    nlinarith [mul_nonneg ha (mul_nonneg (mul_nonneg hs ht) (sq_nonneg (u 0 - v 0)))]⟩

private lemma ceHasLipschitzGrad_quad1 {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    TauCeti.HasLipschitzGrad (2 * a) (fun z : AgentSpace 1 ↦ a * (z 0 - b) ^ 2)
      (fun z ↦ ceVec1 (2 * a * (z 0 - b))) := by
  refine ⟨by positivity, fun x ↦ ?_, fun u v ↦ ?_⟩
  · let proj0 : AgentSpace 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    refine (((proj0.hasFDerivAt.sub_const b).pow 2).const_mul a).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    have h1 : proj0 (ceVec1 (v 0)) = v 0 := rfl; have h2 : proj0 x = x 0 := rfl
    rw [← ceVec1_of_agent v]
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, h1, h2, innerSL_apply_apply, ceInner_vec1]
    ring
  · rw [← ceVec1_of_agent (u - v), ← ceVec1_of_agent (ceVec1 _ - ceVec1 _), PiLp.sub_apply,
      PiLp.sub_apply, ceVec1_apply, ceVec1_apply]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).1
      (by rw [ceNorm_sq_vec1, mul_pow, ceNorm_sq_vec1]; exact le_of_eq (by ring))

private lemma ceIsDcXUpdate_of_kkt {p m r : ℕ} {fTilde : AgentSpace p → ℝ} {Xi : Set (AgentSpace p)}
    {Ai : AgentSpace (p + m) →L[ℝ] AgentSpace r} {bi : AgentSpace r} {γ : ℝ}
    {yi lami xNexti : AgentSpace (p + m)} {mui : AgentSpace r} (g : AgentSpace p → AgentSpace p)
    (hf : ConvexOn ℝ Set.univ fTilde)
    (hd : HasFDerivAt fTilde (innerSL ℝ (g (splitHead p m xNexti))) (splitHead p m xNexti))
    (hγ : 0 ≤ γ) (hmem : xNexti ∈ agentConstraintSet Xi m)
    (hstat : (splitHead p m).adjoint (g (splitHead p m xNexti)) + lami + γ • (xNexti - yi) +
      Ai.adjoint mui + γ • Ai.adjoint (Ai xNexti - bi) = 0) :
    IsDcXUpdate fTilde Xi Ai bi γ yi lami mui xNexti := by
  refine (isDcXUpdate_def _ _ _ _ _ _ _ _ _).mpr ⟨hmem, fun z _ ↦ ?_⟩
  have hconv := hf.add_inner_le_of_hasFDerivAt hd (splitHead p m z)
  rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left] at hconv
  have hny : ‖z - yi‖ ^ 2 =
      ‖xNexti - yi‖ ^ 2 + 2 * ⟪xNexti - yi, z - xNexti⟫_ℝ + ‖z - xNexti‖ ^ 2 := by
    rw [show z - yi = (xNexti - yi) + (z - xNexti) by abel, norm_add_sq_real]
  have hnA : ‖Ai z - bi‖ ^ 2 = ‖Ai xNexti - bi‖ ^ 2 +
      2 * ⟪Ai.adjoint (Ai xNexti - bi), z - xNexti⟫_ℝ + ‖Ai (z - xNexti)‖ ^ 2 := by
    rw [show Ai z - bi = (Ai xNexti - bi) + Ai (z - xNexti) by rw [map_sub]; abel,
      norm_add_sq_real, ContinuousLinearMap.adjoint_inner_left]
  have hlam : ⟪lami, z - yi⟫_ℝ - ⟪lami, xNexti - yi⟫_ℝ = ⟪lami, z - xNexti⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  have hmu : ⟪mui, Ai z - bi⟫_ℝ - ⟪mui, Ai xNexti - bi⟫_ℝ = ⟪Ai.adjoint mui, z - xNexti⟫_ℝ := by
    rw [← inner_sub_right, show (Ai z - bi) - (Ai xNexti - bi) = Ai (z - xNexti) by
      rw [map_sub]; abel, ContinuousLinearMap.adjoint_inner_left]
  have h0 : ⟪(splitHead p m).adjoint (g (splitHead p m xNexti)) + lami + γ • (xNexti - yi) +
      Ai.adjoint mui + γ • Ai.adjoint (Ai xNexti - bi), z - xNexti⟫_ℝ = 0 := by
    rw [hstat, inner_zero_left]
  simp only [inner_add_left, real_inner_smul_left] at h0
  nlinarith [hconv, hny, hnA, hlam, hmu, h0, hγ, sq_nonneg ‖z - xNexti‖,
    sq_nonneg ‖Ai (z - xNexti)‖]

private lemma ceIsEpsConsensusOutput_of_rep {p : ℕ} {γ ε : ℝ} (hε : 0 ≤ ε)
    {xNext lamk : NetworkSpace (Fin 2) p} {z : AgentSpace p}
    (hmean : networkMeanVec (xNext + γ⁻¹ • lamk) = z) :
    IsEpsConsensusOutput γ ε xNext lamk (replicateVec (Fin 2) z) := by
  rw [isEpsConsensusOutput_def]
  exact ⟨fun _ _ ↦ by simpa [replicateVec_apply] using hε,
    fun _ ↦ by simpa [hmean, replicateVec_apply] using hε⟩

private lemma ceStandingBox1 {R : ℝ} (hR : 0 ≤ R) {fTilde : Fin 2 → AgentSpace 1 → ℝ}
    (hf : ∀ i : Fin 2, ConvexOn ℝ Set.univ (fTilde i)) :
    StandingConvexProblem fTilde (fun _ ↦ ceBox1 R) :=
  ⟨fun _ ↦ ⟨0, by simp [ceBox1, hR]⟩,
    fun _ ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0),
    fun _ ↦ Metric.isBounded_iff.mpr ⟨2 * R, fun u hu v hv ↦ by
      rw [dist_eq_norm, ← ceVec1_of_agent (u - v), PiLp.sub_apply,
        ← Real.sqrt_sq (norm_nonneg _), ceNorm_sq_vec1, Real.sqrt_sq_eq_abs, abs_le]
      exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩⟩,
    fun _ _ hx _ hy _ _ ha hb hab ↦ convex_Icc (-R) R hx hy ha hb hab, hf⟩

end Helpers

section Case2Counterexamples

private lemma diverges_against_geom_of_lb {f : ℕ → ℝ} {c r_lb ρ : ℝ}
    (hc : 0 < c) (hρ : 0 < ρ) (hr : ρ < r_lb)
    (h_lb : ∀ k : ℕ, c * r_lb ^ (k + 2) ≤ f (k + 2)) :
    (∀ Υ ≥ 0, ∃ K : ℕ, Υ * ρ ^ K < f K) ∧
      (∀ Υ ≥ 0, ∀ C ≥ 0, ∃ eps > 0, ∃ K : ℕ, Υ * ρ ^ K + C * eps < f K) := by
  have htend : Tendsto (fun k : ℕ ↦ (r_lb / ρ) ^ (k + 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hρ).mpr hr)).comp (tendsto_add_atTop_nat 2)
  have hfixed : ∀ Υ ≥ 0, ∃ K : ℕ, Υ * ρ ^ K < f K := fun Υ _ ↦ by
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp htend (Υ / c + 1)).exists
    have hmul := mul_lt_mul_of_pos_left (by linarith : Υ / c < (r_lb / ρ) ^ (k + 2)) hc
    rw [mul_div_cancel₀ _ hc.ne', div_pow] at hmul
    have hmul2 := mul_lt_mul_of_pos_right hmul (pow_pos hρ (k + 2))
    rw [mul_assoc, div_mul_cancel₀ _ (pow_pos hρ (k + 2)).ne'] at hmul2
    exact ⟨k + 2, hmul2.trans_le (h_lb k)⟩
  refine ⟨hfixed, fun Υ hΥ C hC ↦ ?_⟩
  obtain ⟨K, hK⟩ := hfixed Υ hΥ
  refine ⟨(f K - Υ * ρ ^ K) / (2 * (C + 1)), div_pos (sub_pos.mpr hK) (by positivity), K, ?_⟩
  have hC1 : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have heq : C * ((f K - Υ * ρ ^ K) / (2 * (C + 1))) =
      (C / (C + 1)) * ((f K - Υ * ρ ^ K) / 2) := by
    field_simp [(by linarith : C + 1 ≠ 0)]
  have h1 : C * ((f K - Υ * ρ ^ K) / (2 * (C + 1))) ≤ (f K - Υ * ρ ^ K) / 2 :=
    heq ▸ (mul_le_mul_of_nonneg_right hC1 (div_nonneg (sub_pos.mpr hK).le zero_le_two)).trans_eq
      (one_mul _)
  linarith

private def linVec2 (a b : ℝ) : AgentSpace 2 := WithLp.toLp 2 ![a, b]
@[simp] private lemma linVec2_zero (a b : ℝ) : linVec2 a b 0 = a := rfl
@[simp] private lemma linVec2_one (a b : ℝ) : linVec2 a b 1 = b := rfl
private lemma linVec2_of_agent (v : AgentSpace 2) : linVec2 (v 0) (v 1) = v := by
  ext j; fin_cases j <;> rfl
private lemma linInner_vec2 (a b c d : ℝ) : ⟪linVec2 a b, linVec2 c d⟫_ℝ = a * c + b * d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma linNorm_sq_vec2 (a b : ℝ) : ‖linVec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

private lemma iso_smooth_strong {p : ℕ} {c : ℝ} (hc : 0 < c) (C : Set (AgentSpace p))
    (hC : Convex ℝ C) (h0 : (0 : AgentSpace p) ∈ C) :
    TauCeti.HasLipschitzGrad (2 * c) (fun z : AgentSpace p ↦ c * ‖z‖ ^ 2)
        (fun z ↦ (2 * c) • z) ∧
      IsRestrictedStronglyConvexOn 0 C (2 * c) (fun z : AgentSpace p ↦ c * ‖z‖ ^ 2)
        (fun z ↦ (2 * c) • z) := by
  have hconv : ConvexOn ℝ Set.univ (fun z : AgentSpace p ↦ c * ‖z‖ ^ 2) :=
    ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ by
      have hns := norm_sub_sq_real u v
      simp only [smul_eq_mul]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs,
        Real.norm_of_nonneg ht, real_inner_smul_left, real_inner_smul_right,
        show s = 1 - t by linarith]
      have hid : (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 -
          (((1 - t) * ‖u‖) ^ 2 + 2 * ((1 - t) * (t * ⟪u, v⟫_ℝ)) + (t * ‖v‖) ^ 2) =
          (1 - t) * t * ‖u - v‖ ^ 2 := by rw [hns]; ring
      nlinarith [mul_nonneg hc.le (mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - t) ht)
        (sq_nonneg ‖u - v‖))]⟩
  have hlip : TauCeti.HasLipschitzGrad (2 * c) (fun z : AgentSpace p ↦ c * ‖z‖ ^ 2)
      (fun z ↦ (2 * c) • z) :=
    ⟨by positivity, fun x ↦ by
      convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul c using 1; ext v; simp; ring,
    fun u v ↦ by rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]⟩
  exact ⟨hlip, ⟨hC, h0, hconv, by positivity, hlip.hasFDerivAt, fun z _ ↦ by
    rw [sub_zero, smul_zero, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq]⟩⟩

private def ceProj2LM (k : Fin 2) : AgentSpace 2 →ₗ[ℝ] AgentSpace 1 where
  toFun z := ceVec1 (z k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def ceProj2 (k : Fin 2) : AgentSpace 2 →L[ℝ] AgentSpace 1 :=
  LinearMap.mkContinuous (ceProj2LM k) 1 fun z ↦ by
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg z)]
    refine Real.sqrt_le_sqrt ?_
    change ‖ceVec1 (z k)‖ ^ 2 ≤ ‖z‖ ^ 2
    rw [ceNorm_sq_vec1, ← linVec2_of_agent z, linNorm_sq_vec2]
    fin_cases k
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)

private lemma ceProj2_apply (k : Fin 2) (z : AgentSpace 2) : ceProj2 k z = ceVec1 (z k) := rfl
private lemma ceProj2_adj0 (u : AgentSpace 1) : (ceProj2 0).adjoint u = linVec2 (u 0) 0 :=
  ext_inner_right ℝ fun z ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, ceProj2_apply, ← ceVec1_of_agent u,
      ceInner_vec1, ← linVec2_of_agent z, linInner_vec2]; simp [ceVec1_apply]
private lemma ceProj2_adj1 (u : AgentSpace 1) : (ceProj2 1).adjoint u = linVec2 0 (u 0) :=
  ext_inner_right ℝ fun z ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, ceProj2_apply, ← ceVec1_of_agent u,
      ceInner_vec1, ← linVec2_of_agent z, linInner_vec2]; simp [ceVec1_apply]

private def ceLin11LM : AgentSpace (1 + 1) →ₗ[ℝ] AgentSpace 1 where
  toFun z := ceVec1 (3 * z 0 + z 1)
  map_add' _ _ := by ext j; simp [ceVec1]; ring
  map_smul' _ _ := by ext j; simp [ceVec1]; ring

private noncomputable def ceLin11 : AgentSpace (1 + 1) →L[ℝ] AgentSpace 1 :=
  LinearMap.mkContinuous ceLin11LM 4 fun z ↦ by
    have hz0 : |z 0| ≤ ‖z‖ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1
      (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]
          simp only [Nat.reduceAdd, Fin.isValue, Real.norm_eq_abs, sq_abs,
            le_add_iff_nonneg_right]; positivity)
    have hz1 : |z 1| ≤ ‖z‖ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1
      (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]
          simp only [Nat.reduceAdd, Fin.isValue, Real.norm_eq_abs, sq_abs,
            le_add_iff_nonneg_left]; positivity)
    change ‖ceVec1 (3 * z 0 + z 1)‖ ≤ 4 * ‖z‖
    rw [← Real.sqrt_sq (norm_nonneg _), ceNorm_sq_vec1, Real.sqrt_sq_eq_abs]
    have htr := abs_add_le (3 * z 0) (z 1)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htr; linarith

private lemma ceLin11_apply (z : AgentSpace (1 + 1)) : ceLin11 z = ceVec1 (3 * z 0 + z 1) := rfl
private lemma ceLin11_adj (u : AgentSpace 1) : ceLin11.adjoint u = linVec2 (3 * u 0) (u 0) :=
  ext_inner_right ℝ fun z ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, ceLin11_apply, ← ceVec1_of_agent u,
      ceInner_vec1, ← linVec2_of_agent z, linInner_vec2]; simp [ceVec1_apply]; ring

private def ceProj3LM : AgentSpace (3 + 0) →ₗ[ℝ] AgentSpace 1 where
  toFun z := ceVec1 (z 2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def ceProj3 : AgentSpace (3 + 0) →L[ℝ] AgentSpace 1 :=
  LinearMap.mkContinuous ceProj3LM 1 fun z ↦ by
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg z)]
    refine Real.sqrt_le_sqrt ?_
    change ‖ceVec1 (z 2)‖ ^ 2 ≤ ‖z‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_three]
    simp only [Fin.isValue, Nat.add_zero, ceVec1_apply, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (z 0), sq_nonneg (z 1)]

private lemma ceProj3_apply (z : AgentSpace (3 + 0)) : ceProj3 z = ceVec1 (z 2) := rfl

private lemma ceSaddleZero {p : ℕ} {fTilde : Fin 2 → AgentSpace p → ℝ}
    {X : Fin 2 → Set (AgentSpace p)} {A : Fin 2 → (AgentSpace (p + 0) →L[ℝ] AgentSpace 1)}
    (h0X : ∀ i : Fin 2, (0 : AgentSpace p) ∈ X i)
    (hf0 : ∀ i : Fin 2, fTilde i 0 = 0) (hf_nn : ∀ (i : Fin 2) (z : AgentSpace p), 0 ≤ fTilde i z) :
    IsDcSaddlePoint fTilde X A (fun _ ↦ 0) 0 0 0 0 :=
  isDcSaddlePoint_of_kkt rfl (by ext i j; simp [toNetwork_apply])
    (mem_subdifferential_epsConsensusIndicator_zero_iff.mpr
      ⟨mem_epsConsensusSet_iff.mpr fun _ _ ↦ by simp, by simp⟩) fun i ↦ by
    have h0mem : (0 : AgentSpace (p + 0)) ∈ agentConstraintSet (X i) 0 := by
      rw [mem_agentConstraintSet_iff, splitHead_zero_eq_id]
      exact ⟨h0X i,
        Subsingleton.elim (splitTail p 0 0) (0 : AgentSpace 0) ▸ zero_mem_nonnegOrthant 0⟩
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨agentExtendedObj_ne_bot _ _ _ _, agentExtendedObj_ne_top_iff.mpr (by simpa using h0mem),
      fun z ↦ ?_⟩
    have h0eq : (0 : NetworkSpace (Fin 2) (p + 0)) i = 0 := rfl
    rw [h0eq, agentExtendedObj_of_mem h0mem]
    by_cases hz : z ∈ agentConstraintSet (X i) 0
    · rw [agentExtendedObj_of_mem hz, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp [splitHead_zero_eq_id, hf0, hf_nn]
    · rw [agentExtendedObj_of_notMem hz]; exact le_top

/-- **Case-2 disproof of Theorem 5** in the full `m = 0`, interior,
`0 < minEigAAT A` regime (`V = Fin 2, p = 2, r = 1, fTilde_0(u) = 5‖u‖², fTilde_1(u) = (11/2)‖u‖²,
A_0(u) = u_1, A_1(u) = u_2, b = 0, γ = 5, δ = 123/73, ρ = 3/4, ε k = (3/4)^k`):
`(0, 0, 0, 0)` is the unique saddle point, all iterates stay strictly inside `interior (X i)` with
exact consensus `e_k = 0`, yet `s_K / (3 / 4)^K → +∞`. -/
theorem thm_linearrate_counterexample :
    ∃ (fTilde : Fin 2 → AgentSpace 2 → ℝ) (X : Fin 2 → Set (AgentSpace 2))
      (A : Fin 2 → (AgentSpace (2 + 0) →L[ℝ] AgentSpace 1)) (b : Fin 2 → AgentSpace 1)
      (g : Fin 2 → AgentSpace 2 → AgentSpace 2) (σ_i L_i : Fin 2 → ℝ) (σ L γ δ ρ : ℝ)
      (ε : ℕ → ℝ) (x y lam : ℕ → NetworkSpace (Fin 2) 2) (mu : ℕ → NetworkSpace (Fin 2) 1),
      StandingConvexProblem fTilde X ∧ IsDcSaddlePoint fTilde X A b 0 0 0 0 ∧
      (∀ x' y' lam' mu', IsDcSaddlePoint fTilde X A b x' y' lam' mu' →
        x' = 0 ∧ y' = 0 ∧ lam' = 0 ∧ mu' = 0) ∧
      IsDcDistAdmmRun fTilde X A b γ ε x y lam mu ∧
      (∀ i : Fin 2, IsRestrictedStronglyConvexOn 0 (X i) (σ_i i) (fTilde i) (g i)) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad (L_i i) (fTilde i) (g i)) ∧
      0 < σ ∧ (∀ i : Fin 2, σ ≤ σ_i i) ∧ 0 < L ∧ (∀ i : Fin 2, L_i i ≤ L) ∧
      (∀ i : Fin 2, (0 : AgentSpace 2) ∈ interior (X i)) ∧
      (∀ (k : ℕ) (i : Fin 2), x (k + 1) i ∈ interior (X i)) ∧
      0 < minEigAAT A ∧ δ ∈ Set.Ioc 1 (1 + 2 * σ * γ / (L ^ 2 + γ ^ 2)) ∧
      ρ ∈ Set.Ioo (1 / (1 + linearContractDelta δ (minEigAAT A))) 1 ∧
      (∀ k : ℕ, ε k = ρ ^ k) ∧
      (∀ Υ ≥ 0, ∃ K : ℕ,
        Υ * ρ ^ K < paperLyapunov (p := 2) (m := 0) γ 0 0 0 (x K) (lam K) (mu K)) ∧
      (∀ Υ ≥ 0, ∀ C ≥ 0, ∃ eps > 0, ∃ K : ℕ,
        Υ * ρ ^ K + C * eps < paperLyapunov (p := 2) (m := 0) γ 0 0 0 (x K) (lam K) (mu K)) := by
  let fTilde : Fin 2 → AgentSpace 2 → ℝ := fun i z ↦ (if i = 0 then (5 : ℝ) else 11 / 2) * ‖z‖ ^ 2
  let X : Fin 2 → Set (AgentSpace 2) :=
    fun _ ↦ {z : AgentSpace 2 | z 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ z 1 ∈ Set.Icc (-2 : ℝ) 2}
  let A : Fin 2 → (AgentSpace (2 + 0) →L[ℝ] AgentSpace 1) := fun i ↦ ceProj2 i
  let b : Fin 2 → AgentSpace 1 := fun _ ↦ 0
  let g : Fin 2 → AgentSpace 2 → AgentSpace 2 := fun i z ↦ (if i = 0 then (10 : ℝ) else 11) • z
  let σ_i : Fin 2 → ℝ := fun i ↦ if i = 0 then 10 else 11
  have hminEig : minEigAAT A = 1 := minEigAAT_eq_of_norm_sq one_pos fun mu ↦ by
    rw [network_norm_sq, network_norm_sq, Fin.sum_univ_two, Fin.sum_univ_two,
      blockDiag_adjoint_apply, blockDiag_adjoint_apply]
    simp only [Fin.isValue, A]
    rw [ceProj2_adj0, ceProj2_adj1, linNorm_sq_vec2, linNorm_sq_vec2,
      ← ceVec1_of_agent (mu 0), ← ceVec1_of_agent (mu 1), ceNorm_sq_vec1, ceNorm_sq_vec1]
    simp only [ceVec1_apply]; ring
  have hX_conv : ∀ i : Fin 2, Convex ℝ (X i) := fun _ _ hx _ hy _ _ ha hb hab ↦
    ⟨convex_Icc (-2 : ℝ) 2 hx.1 hy.1 ha hb hab, convex_Icc (-2 : ℝ) 2 hx.2 hy.2 ha hb hab⟩
  have hX_int : ∀ a b : ℝ, -2 < a → a < 2 → -2 < b → b < 2 → linVec2 a b ∈ interior (X 0) :=
    fun a b ha1 ha2 hb1 hb2 ↦ mem_interior.mpr
      ⟨{z : AgentSpace 2 | z 0 ∈ Set.Ioo (-2 : ℝ) 2 ∧ z 1 ∈ Set.Ioo (-2 : ℝ) 2},
        fun _ hz ↦ ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩,
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
          (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)),
        ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩⟩
  have h0 := iso_smooth_strong (c := 5) (by norm_num) (X 0) (hX_conv 0) (by simp [X])
  have h1 := iso_smooth_strong (c := 11 / 2) (by norm_num) (X 1) (hX_conv 1) (by simp [X])
  rw [show (2 : ℝ) * 5 = 10 by norm_num] at h0
  rw [show (2 : ℝ) * (11 / 2) = 11 by norm_num] at h1
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (σ_i i) (fTilde i) (g i) :=
    Fin.forall_fin_two.mpr
      ⟨by simpa [σ_i, fTilde, g] using h0.1, by simpa [σ_i, fTilde, g] using h1.1⟩
  have hstrong : ∀ i : Fin 2, IsRestrictedStronglyConvexOn 0 (X i) (σ_i i) (fTilde i) (g i) :=
    Fin.forall_fin_two.mpr
      ⟨by simpa [σ_i, fTilde, g] using h0.2, by simpa [σ_i, fTilde, g] using h1.2⟩
  have hprob : StandingConvexProblem fTilde X :=
    ⟨fun _ ↦ ⟨0, by simp [X]⟩,
      fun _ ↦ (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)),
      fun _ ↦ Metric.isBounded_iff.mpr ⟨8, fun u hu v hv ↦ by
        rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← linVec2_of_agent (u - v),
          PiLp.sub_apply, PiLp.sub_apply, linNorm_sq_vec2]
        have : (u 0 - v 0) ^ 2 ≤ 16 := by nlinarith [hu.1.1, hu.1.2, hv.1.1, hv.1.2]
        have : (u 1 - v 1) ^ 2 ≤ 16 := by nlinarith [hu.2.1, hu.2.2, hv.2.1, hv.2.2]
        calc Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2)
            ≤ Real.sqrt 64 := Real.sqrt_le_sqrt (by linarith)
          _ = 8 := by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]⟩,
      hX_conv, fun i ↦ (hstrong i).convex_obj⟩
  have hsad0 := ceSaddleZero (fTilde := fTilde) (X := X) (A := A) (fun _ ↦ by simp [X])
    (fun _ ↦ by simp [fTilde]) (fun _ _ ↦ by dsimp [fTilde]; split_ifs <;> positivity)
  have huniq : ∀ x' y' lam' mu', IsDcSaddlePoint fTilde X A b x' y' lam' mu' →
      x' = 0 ∧ y' = 0 ∧ lam' = 0 ∧ mu' = 0 := fun x' y' lam' mu' hsad' ↦ by
    have h0int : ∀ i : Fin 2, (0 : AgentSpace 2) ∈ interior (X i) := fun _ ↦ by
      rw [show (0 : AgentSpace 2) = linVec2 0 0 from (linVec2_of_agent 0).symm]
      simpa [X] using hX_int 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hx' := unique_primal_saddle_of_restricted_strong hsad0 hsad' hstrong h0int
    obtain ⟨hxy', _, _, hsum', _, hxsub', _, _⟩ := isDcSaddlePoint_props hsad'
    have hlam_eq : ∀ i : Fin 2, -(lam' i + (A i).adjoint (mu' i)) = g i 0 := fun i ↦
      grad_eq_of_mem_subdifferential_of_mem_interior ((hsmooth i).hasFDerivAt 0) (h0int i)
        (by simpa [hx'] using hxsub' i)
    have hlam0 : lam' 0 = -linVec2 (mu' 0 0) 0 := eq_neg_of_add_eq_zero_left
      (neg_eq_zero.mp (by simpa [A, ceProj2_adj0, g] using hlam_eq 0))
    have hlam1 : lam' 1 = -linVec2 0 (mu' 1 0) := eq_neg_of_add_eq_zero_left
      (neg_eq_zero.mp (by simpa [A, ceProj2_adj1, g] using hlam_eq 1))
    have hsum0 : lam' 0 + lam' 1 = 0 := by simpa [Fin.sum_univ_two] using hsum'
    have hmu0 : mu' 0 0 = 0 := by
      simpa [hlam0, hlam1] using congrArg (fun v : AgentSpace 2 ↦ v 0) hsum0
    have hmu1 : mu' 1 0 = 0 := by
      simpa [hlam0, hlam1] using congrArg (fun v : AgentSpace 2 ↦ v 1) hsum0
    refine ⟨hx', hxy'.symm.trans hx', ?_, ?_⟩
    · ext i j; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [hlam0]; fin_cases j <;> simp [hmu0]
      · rw [hlam1]; fin_cases j <;> simp [hmu1]
    · ext i j; rw [Fin.eq_zero j]; fin_cases i <;> [exact hmu0; exact hmu1]
  let r : ℝ := 7 / 8; let y1Cons := linVec2 (1 / 10) 0; let lam1Vec := linVec2 (3 / 2) 0
  let x : ℕ → NetworkSpace (Fin 2) 2
    | 0 => 0 | 1 => toNetwork ![linVec2 (2 / 5) 0, linVec2 (-1 / 5) 0]
    | k + 2 => r ^ k • toNetwork ![linVec2 (1 / 20) 0, linVec2 (1 / 8) 0]
  let y : ℕ → NetworkSpace (Fin 2) 2
    | 0 => toNetwork ![linVec2 (4 / 5) 0, linVec2 (-16 / 25) 0]
    | k + 1 => r ^ k • replicateVec (Fin 2) y1Cons
  let lam : ℕ → NetworkSpace (Fin 2) 2
    | 0 => 0 | k + 1 => r ^ k • toNetwork ![lam1Vec, -lam1Vec]
  let mu : ℕ → NetworkSpace (Fin 2) 1
    | 0 => toNetwork ![ceVec1 (-4), 0] | k + 1 => r ^ k • toNetwork ![ceVec1 (-2), 0]
  have hx_mem : ∀ (k : ℕ) (i : Fin 2), x (k + 1) i ∈ interior (X i) := fun k i ↦ by
    rcases k with _ | k
    · fin_cases i <;>
        simpa [x, X] using hX_int _ 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hr0 : 0 ≤ r ^ k := pow_nonneg (by norm_num) k
      have hr1 : r ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      fin_cases i
      · convert hX_int (r ^ k * (1 / 20)) 0 (by nlinarith) (by nlinarith)
          (by norm_num) (by norm_num) using 1; ext j; fin_cases j <;> simp [x, linVec2]
      · convert hX_int (r ^ k * (1 / 8)) 0 (by nlinarith) (by nlinarith)
          (by norm_num) (by norm_num) using 1; ext j; fin_cases j <;> simp [x, linVec2]
  have hrun : IsDcDistAdmmRun fTilde X A b 5 (fun k ↦ (3 / 4 : ℝ) ^ k) x y lam mu := by
    refine ⟨by norm_num, fun k ↦ pow_pos (by norm_num) k, rfl, fun k i ↦ ?_, fun k ↦ ?_,
      fun k ↦ ?_, fun k ↦ ?_⟩
    · refine ceIsDcXUpdate_of_kkt (g i) (hprob.obj_convexOn i)
        (by rw [splitHead_zero_eq_id]; exact (hsmooth i).hasFDerivAt (x (k + 1) i)) (by norm_num)
        (by rw [mem_agentConstraintSet_iff, splitHead_zero_eq_id]; exact
          ⟨interior_subset (hx_mem k i),
           Subsingleton.elim (splitTail 2 0 (x (k + 1) i)) (0 : AgentSpace 0) ▸
             zero_mem_nonnegOrthant 0⟩) ?_
      rw [adjoint_splitHead, joinVec_zero_tail, splitHead_zero_eq_id]
      rcases k with _ | k <;> fin_cases i <;> ext j <;> fin_cases j
      · simp [x, y, lam, mu, A, b, g, ceProj2_adj0, ceProj2_apply, ceVec1_apply]; norm_num
      · simp [x, y, lam, mu, A, b, g, ceProj2_adj0, ceProj2_apply, ceVec1_apply]
      · simp [x, y, lam, mu, A, b, g, ceProj2_adj1, ceProj2_apply, ceVec1_apply]; norm_num
      · simp [x, y, lam, mu, A, b, g, ceProj2_adj1, ceProj2_apply, ceVec1_apply]
      · simp [x, y, lam, mu, A, b, g, ceProj2_adj0, ceProj2_apply, ceVec1_apply, y1Cons, lam1Vec,
          r]; ring
      · simp [x, y, lam, mu, A, b, g, ceProj2_adj0, ceProj2_apply, ceVec1_apply, y1Cons, lam1Vec,
          r]
      · simp [x, y, lam, mu, A, b, g, ceProj2_adj1, ceProj2_apply, ceVec1_apply, y1Cons, lam1Vec,
          r]; ring
      · simp [x, y, lam, mu, A, b, g, ceProj2_adj1, ceProj2_apply, ceVec1_apply, y1Cons, lam1Vec,
          r]
    · rw [show y (k + 1) = replicateVec (Fin 2) (r ^ k • y1Cons) by
        ext i j; simp [y, replicateVec_apply]]
      refine ceIsEpsConsensusOutput_of_rep (pow_nonneg (by norm_num) _) ?_
      rw [networkMeanVec_def, Fin.sum_univ_two]; ext j; rcases k with _ | k <;> fin_cases j
      · simp [x, lam, y1Cons, r]; norm_num
      · simp [x, lam, y1Cons, r]
      · simp [x, lam, y1Cons, lam1Vec, r]; ring
      · simp [x, lam, y1Cons, lam1Vec, r]
    · ext i j; rcases k with _ | k
      · fin_cases i <;> fin_cases j <;>
          simp [dcDualUpdate_apply, x, y, lam, y1Cons, lam1Vec] <;> norm_num
      · fin_cases i <;> fin_cases j <;>
          simp [dcDualUpdate_apply, x, y, lam, y1Cons, lam1Vec, r, pow_succ'] <;> ring
    · ext i j; rw [Fin.eq_zero j]; rcases k with _ | k <;> fin_cases i
      · simp [dcMuUpdateNet_apply, dcMuUpdate_def, x, mu, A, b, ceProj2_apply, ceVec1_apply]
        norm_num
      · simp [dcMuUpdateNet_apply, dcMuUpdate_def, x, mu, A, b, ceProj2_apply, ceVec1_apply]
      · simp [dcMuUpdateNet_apply, dcMuUpdate_def, x, mu, A, b, ceProj2_apply, ceVec1_apply, r,
          pow_succ']; ring
      · simp [dcMuUpdateNet_apply, dcMuUpdate_def, x, mu, A, b, ceProj2_apply, ceVec1_apply, r,
          pow_succ']
  have hs_lb : ∀ k : ℕ, (9 / 20 : ℝ) * (49 / 64 : ℝ) ^ (k + 2) ≤
      paperLyapunov (p := 2) (m := 0) 5 0 0 0 (x (k + 2)) (lam (k + 2)) (mu (k + 2)) := fun k ↦ by
    rw [paperLyapunov_def]
    have hlam_sq : ‖lam (k + 2) - 0‖ ^ 2 = (9 / 2 : ℝ) * (49 / 64 : ℝ) ^ (k + 1) := by
      rw [sub_zero, network_norm_sq, Fin.sum_univ_two]
      simp only [lam, PiLp.smul_apply, toNetwork_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_smul, norm_neg, mul_pow,
        show ‖lam1Vec‖ ^ 2 = 9 / 4 by dsimp [lam1Vec]; rw [linNorm_sq_vec2]; norm_num]
      rw [Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8) (k + 1)),
        show (r ^ (k + 1)) ^ 2 = (49 / 64 : ℝ) ^ (k + 1) by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num [r]]; ring
    have hpow : (49 / 64 : ℝ) ^ (k + 2) ≤ (49 / 64 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (by norm_num)
    nlinarith [sq_nonneg ‖x (k + 2) - 0‖, sq_nonneg ‖mu (k + 2) - 0‖]
  obtain ⟨hdiv1, hdiv2⟩ := diverges_against_geom_of_lb
    (f := fun K ↦ paperLyapunov (p := 2) (m := 0) 5 0 0 0 (x K) (lam K) (mu K))
    (by norm_num : (0 : ℝ) < 9 / 20) (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 49 / 64) hs_lb
  exact ⟨fTilde, X, A, b, g, σ_i, σ_i, 10, 11, 5, 123 / 73, 3 / 4, fun k ↦ (3 / 4 : ℝ) ^ k,
    x, y, lam, mu, hprob, hsad0, huniq, hrun, hstrong, hsmooth, by norm_num,
    Fin.forall_fin_two.mpr (by norm_num [σ_i]), by norm_num,
    Fin.forall_fin_two.mpr (by norm_num [σ_i]),
    fun i ↦ by
      rw [show (0 : AgentSpace 2) = linVec2 0 0 from (linVec2_of_agent 0).symm]
      simpa [X] using hX_int 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hx_mem, by rw [hminEig]; norm_num, by norm_num,
    by rw [hminEig, linearContractDelta_def]; norm_num, fun _ ↦ rfl, hdiv1, hdiv2⟩

/-- **Case-2 disproof of Theorem 5** for `m > 0` with strictly interior
iterates (`V = Fin 2, p = 1, m = 1, r = 1, X_i = [-10, 10], fTilde_i(u) = (811/1476) u²,
A_i(u, s) = 3u + s, b_i = 1, γ = 1, δ = 2399401/1202365, ρ = 3/4, e_k = 0`):
all iterates satisfy `x (k + 1) i ∈ interior (agentConstraintSet (X i) 1)` (`u ∈ (-10, 10), s > 0`),
`0 < minEigAAT A`, and yet `s_K / (3 / 4)^K → +∞` against **every** saddle point. -/
theorem thm_linearrate_slack_m_pos_counterexample :
    ∃ (fTilde : Fin 2 → AgentSpace 1 → ℝ) (X : Fin 2 → Set (AgentSpace 1))
      (A : Fin 2 → (AgentSpace (1 + 1) →L[ℝ] AgentSpace 1)) (b : Fin 2 → AgentSpace 1)
      (g : Fin 2 → AgentSpace 1 → AgentSpace 1) (σ_i L_i : Fin 2 → ℝ) (σ L γ δ ρ : ℝ)
      (ε : ℕ → ℝ) (x y lam : ℕ → NetworkSpace (Fin 2) (1 + 1)) (mu : ℕ → NetworkSpace (Fin 2) 1)
      (xStar : NetworkSpace (Fin 2) (1 + 1)),
      StandingConvexProblem fTilde X ∧ IsDcSaddlePoint fTilde X A b xStar xStar 0 0 ∧
      IsDcDistAdmmRun fTilde X A b γ ε x y lam mu ∧
      (∀ i : Fin 2, IsRestrictedStronglyConvexOn (splitHead 1 1 (xStar i)) (X i) (σ_i i)
        (fTilde i) (g i)) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad (L_i i) (fTilde i) (g i)) ∧
      0 < σ ∧ (∀ i : Fin 2, σ ≤ σ_i i) ∧ 0 < L ∧ (∀ i : Fin 2, L_i i ≤ L) ∧
      (∀ i : Fin 2, xStar i ∈ interior (agentConstraintSet (X i) 1)) ∧
      (∀ (k : ℕ) (i : Fin 2), x (k + 1) i ∈ interior (agentConstraintSet (X i) 1)) ∧
      0 < minEigAAT A ∧ δ ∈ Set.Ioc 1 (1 + 2 * σ * γ / (L ^ 2 + γ ^ 2)) ∧
      ρ ∈ Set.Ioo (1 / (1 + linearContractDelta δ (minEigAAT A))) 1 ∧
      (∀ k : ℕ, ε k = ρ ^ k) ∧
      ∀ yInf lamInf muInf, IsDcSaddlePoint fTilde X A b xStar yInf lamInf muInf →
        (∀ Υ ≥ 0, ∃ K : ℕ,
          Υ * ρ ^ K < paperLyapunov γ xStar lamInf muInf (x K) (lam K) (mu K)) ∧
        (∀ Υ ≥ 0, ∀ C ≥ 0, ∃ eps > 0, ∃ K : ℕ,
          Υ * ρ ^ K + C * eps < paperLyapunov γ xStar lamInf muInf (x K) (lam K) (mu K)) := by
  let h : ℝ := 811 / 738; let fTilde : Fin 2 → AgentSpace 1 → ℝ := fun _ z ↦ (h / 2) * z 0 ^ 2
  let X : Fin 2 → Set (AgentSpace 1) := fun _ ↦ ceBox1 10
  let A : Fin 2 → (AgentSpace (1 + 1) →L[ℝ] AgentSpace 1) := fun _ ↦ ceLin11
  let b : Fin 2 → AgentSpace 1 := fun _ ↦ ceVec1 1
  let g : Fin 2 → AgentSpace 1 → AgentSpace 1 := fun _ z ↦ ceVec1 (h * z 0)
  have hminEig : minEigAAT A = 10 := minEigAAT_eq_of_norm_sq one_pos fun mu ↦ by
    rw [network_norm_sq, network_norm_sq, Fin.sum_univ_two, Fin.sum_univ_two,
      blockDiag_adjoint_apply, blockDiag_adjoint_apply]
    simp only [Fin.isValue, A, ceLin11_adj]
    rw [linNorm_sq_vec2, linNorm_sq_vec2, ← ceVec1_of_agent (mu 0), ← ceVec1_of_agent (mu 1),
      ceNorm_sq_vec1, ceNorm_sq_vec1]
    simp only [ceVec1_apply]; ring
  have hprob := ceStandingBox1 (R := 10) (fTilde := fTilde) (by norm_num) fun _ ↦ by
    have hq := ceConvexOn_quad1 (by norm_num [h] : (0 : ℝ) ≤ h / 2) 0
    simp only [sub_zero] at hq; exact hq
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad h (fTilde i) (g i) := fun _ ↦ by
    have hsl := ceHasLipschitzGrad_quad1 (by norm_num [h] : (0 : ℝ) ≤ h / 2) 0
    simp only [sub_zero, show 2 * (h / 2) = h by ring] at hsl; exact hsl
  let xStar : NetworkSpace (Fin 2) (1 + 1) := replicateVec (Fin 2) (linVec2 0 1)
  have hstrong : ∀ i : Fin 2, IsRestrictedStronglyConvexOn (splitHead 1 1 (xStar i)) (X i) h
      (fTilde i) (g i) := fun i ↦ by
    rw [show splitHead 1 1 (xStar i) = 0 by
      ext j; rw [Fin.eq_zero j, splitHead_apply]; simp [xStar]]
    refine ⟨hprob.constraint_convex i, by simp [X, ceBox1], hprob.obj_convexOn i, by norm_num [h],
      (hsmooth i).hasFDerivAt, fun z _ ↦ ?_⟩
    simp only [g, sub_zero, PiLp.zero_apply, mul_zero,
      show ceVec1 0 = (0 : AgentSpace 1) from rfl]
    rw [← ceVec1_of_agent z, ceInner_vec1, ceNorm_sq_vec1]
    simp only [ceVec1_apply]; ring_nf; exact le_rfl
  have hC_int : ∀ a c : ℝ, -10 < a → a < 10 → 0 < c →
      linVec2 a c ∈ interior (agentConstraintSet (X 0) 1) := fun a c ha1 ha2 hc ↦
    mem_interior.mpr ⟨{z : AgentSpace 2 | z 0 ∈ Set.Ioo (-10 : ℝ) 10 ∧ z 1 ∈ Set.Ioi (0 : ℝ)},
      fun z hz ↦ by
        rw [mem_agentConstraintSet_iff, mem_nonnegOrthant_iff]
        refine ⟨⟨?_, ?_⟩, fun j ↦ by rw [Fin.eq_zero j, splitTail_apply]; exact hz.2.le⟩
        · change -10 ≤ splitHead 1 1 z 0
          rw [splitHead_apply]; exact hz.1.1.le
        · change splitHead 1 1 z 0 ≤ 10
          rw [splitHead_apply]; exact hz.1.2.le,
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
        (isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)), ⟨⟨ha1, ha2⟩, hc⟩⟩
  have hsad0 : IsDcSaddlePoint fTilde X A b xStar xStar 0 0 :=
    isDcSaddlePoint_of_kkt rfl
      (by ext i j; rw [Fin.eq_zero j]; simp [blockDiag_apply, A, ceLin11_apply, xStar, b, ceVec1])
      (mem_subdifferential_epsConsensusIndicator_zero_iff.mpr
        ⟨replicateVec_mem_epsConsensusSet le_rfl _, by simp⟩) fun i ↦ by
      have hmem0 : linVec2 0 1 ∈ agentConstraintSet (X 0) 1 :=
        interior_subset (hC_int 0 1 (by norm_num) (by norm_num) one_pos)
      have hmem : xStar i ∈ agentConstraintSet (X i) 1 := by
        simpa [xStar, replicateVec_apply, X] using hmem0
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨agentExtendedObj_ne_bot _ _ _ _, agentExtendedObj_ne_top_iff.mpr hmem, fun z ↦ ?_⟩
      rw [agentExtendedObj_of_mem hmem]
      by_cases hz : z ∈ agentConstraintSet (X i) 1
      · rw [agentExtendedObj_of_mem hz, ← EReal.coe_add, EReal.coe_le_coe_iff]
        change fTilde i (splitHead 1 1 (xStar i)) +
            ⟪z - xStar i, -(0 + (A i).adjoint (0 : AgentSpace 1))⟫_ℝ ≤
          fTilde i (splitHead 1 1 z)
        dsimp only [fTilde, xStar]
        rw [replicateVec_apply, splitHead_apply,
          show (Fin.castAdd 1 (0 : Fin 1) : Fin 2) = 0 from rfl, linVec2_zero]
        simp only [map_zero, add_zero, neg_zero, inner_zero_right, zero_pow two_ne_zero,
          mul_zero]
        exact mul_nonneg (by norm_num [h]) (sq_nonneg _)
      · rw [agentExtendedObj_of_notMem hz]; exact le_top
  let r : ℝ := 9 / 10; let dx : AgentSpace (1 + 1) := linVec2 (-41 / 1350) (9 / 100)
  let x : ℕ → NetworkSpace (Fin 2) (1 + 1) := fun k ↦ xStar + r ^ k • replicateVec (Fin 2) dx
  let y : ℕ → NetworkSpace (Fin 2) (1 + 1) := x
  let lam : ℕ → NetworkSpace (Fin 2) (1 + 1) := fun _ ↦ 0
  let mu : ℕ → NetworkSpace (Fin 2) 1 := fun k ↦ r ^ k • replicateVec (Fin 2) (ceVec1 (1 / 100))
  have hx_int : ∀ (k : ℕ) (i : Fin 2), x (k + 1) i ∈ interior (agentConstraintSet (X i) 1) :=
    fun k i ↦ by
      have hr0 : 0 ≤ r ^ (k + 1) := pow_nonneg (by norm_num) _
      have hr1 : r ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hmem0 := hC_int (r ^ (k + 1) * (-41 / 1350)) (1 + r ^ (k + 1) * (9 / 100))
        (by nlinarith) (by nlinarith) (by nlinarith)
      have hxeq : x (k + 1) i =
        linVec2 (r ^ (k + 1) * (-41 / 1350)) (1 + r ^ (k + 1) * (9 / 100)) :=
        by ext j; fin_cases j <;> simp [x, xStar, dx, replicateVec_apply]
      rw [hxeq]; exact hmem0
  have hrun : IsDcDistAdmmRun fTilde X A b 1 (fun k ↦ (3 / 4 : ℝ) ^ k) x y lam mu := by
    refine ⟨one_pos, fun k ↦ pow_pos (by norm_num) k, rfl, fun k i ↦ ?_, fun k ↦ ?_,
      fun k ↦ by ext i j; simp [dcDualUpdate_apply, x, y, lam], fun k ↦ ?_⟩
    · refine ceIsDcXUpdate_of_kkt (g i) (hprob.obj_convexOn i)
        ((hsmooth i).hasFDerivAt (splitHead 1 1 (x (k + 1) i))) one_pos.le
        (interior_subset (hx_int k i)) ?_
      rw [show splitHead 1 1 (x (k + 1) i) = ceVec1 (r ^ (k + 1) * (-41 / 1350)) by
        ext j; rw [Fin.eq_zero j, splitHead_apply]; simp [x, xStar, dx, ceVec1_apply]]
      rw [adjoint_splitHead]
      ext j; simp only [g, x, y, lam, mu, A, b, ceLin11_adj, ceLin11_apply, xStar, dx,
        PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, replicateVec_apply, one_smul,
        ceVec1_apply, joinVec_apply]
      fin_cases j <;> simp [linVec2, h, r, pow_succ', ceVec1_apply] <;> ring
    · rw [show y (k + 1) = replicateVec (Fin 2) (x (k + 1) 0) by
        ext i j; simp [y, x, xStar, replicateVec_apply]]
      refine ceIsEpsConsensusOutput_of_rep (pow_nonneg (by norm_num) _) ?_
      rw [networkMeanVec_def, Fin.sum_univ_two]; ext j
      simp [x, lam, xStar, replicateVec_apply]; ring
    · ext i j; rw [Fin.eq_zero j]
      simp [dcMuUpdateNet_apply, dcMuUpdate_def, x, mu, A, b, ceLin11_apply, xStar, dx,
        ceVec1_apply, r, pow_succ']; ring
  refine ⟨fTilde, X, A, b, g, fun _ ↦ h, fun _ ↦ h, h, h, 1, 2399401 / 1202365, 3 / 4,
    fun k ↦ (3 / 4 : ℝ) ^ k, x, y, lam, mu, xStar, hprob, hsad0, hrun, hstrong, hsmooth,
    by norm_num [h], fun _ ↦ le_rfl, by norm_num [h], fun _ ↦ le_rfl,
    fun i ↦ by simpa [xStar, X,
      replicateVec_apply] using hC_int 0 1 (by norm_num) (by norm_num) one_pos,
    hx_int, by rw [hminEig]; norm_num, by norm_num [h],
    by rw [hminEig, linearContractDelta_def]; norm_num, fun _ ↦ rfl,
      fun yInf lamInf muInf hsadInf ↦ ?_⟩
  have hmu_sum : muInf 0 0 + muInf 1 0 = 0 := by
    obtain ⟨_, _, _, hsumI, _, hxsubI, _, _⟩ := isDcSaddlePoint_props hsadInf
    have hlam_i : ∀ i : Fin 2, lamInf i 1 + muInf i 0 = 0 := fun i ↦ by
      have htest : ∀ c : ℝ, 0 < c → -(c - 1) * (lamInf i 1 + muInf i 0) ≤ 0 := fun c hc ↦ by
        have hz : linVec2 0 c ∈ agentConstraintSet (X i) 1 := by
          rw [mem_agentConstraintSet_iff, mem_nonnegOrthant_iff]
          refine ⟨⟨?_, ?_⟩, fun j ↦ by rw [Fin.eq_zero j, splitTail_apply]; exact hc.le⟩
          · change -10 ≤ splitHead 1 1 (linVec2 0 c) 0
            rw [splitHead_apply, show (Fin.castAdd 1 (0 : Fin 1) : Fin 2) = 0 from rfl,
              linVec2_zero]; norm_num
          · change splitHead 1 1 (linVec2 0 c) 0 ≤ 10
            rw [splitHead_apply, show (Fin.castAdd 1 (0 : Fin 1) : Fin 2) = 0 from rfl,
              linVec2_zero]; norm_num
        have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ (AgentSpace (1 + 1)))
          (hxsubI i) (linVec2 0 c)
        rw [agentExtendedObj_of_mem (mem_productConstraintSet_iff.mp hsad0.x_mem i),
          agentExtendedObj_of_mem hz, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
        change fTilde i (splitHead 1 1 (xStar i)) +
            ⟪linVec2 0 c - xStar i, -(lamInf i + (A i).adjoint (muInf i))⟫_ℝ ≤
          fTilde i (splitHead 1 1 (linVec2 0 c)) at hsub
        simp only [fTilde, splitHead_apply, xStar, replicateVec_apply] at hsub
        rw [show A i = ceLin11 from rfl, ceLin11_adj, ← linVec2_of_agent (lamInf i),
          ← linVec2_of_agent (linVec2 0 c - linVec2 0 1), inner_neg_right, inner_add_right] at hsub
        simp only [PiLp.sub_apply, linVec2_zero, linVec2_one] at hsub
        rw [linInner_vec2, linInner_vec2,
          show (Fin.castAdd 1 (0 : Fin 1) : Fin 2) = 0 from rfl] at hsub
        simp only [linVec2_zero] at hsub
        linarith
      linarith [htest (3 / 2) (by norm_num), htest (1 / 2) (by norm_num)]
    have hsum1 : lamInf 0 1 + lamInf 1 1 = 0 := by
      simpa [Fin.sum_univ_two] using congrArg (fun v : AgentSpace 2 ↦ v 1) hsumI
    linarith [hlam_i 0, hlam_i 1]
  have hs_lb : ∀ k : ℕ, (1 / 10000 : ℝ) * (81 / 100 : ℝ) ^ (k + 2) ≤
      paperLyapunov 1 xStar lamInf muInf (x (k + 2)) (lam (k + 2)) (mu (k + 2)) := fun k ↦ by
    rw [paperLyapunov_def]
    have hmu_sq : ‖mu (k + 2) - muInf‖ ^ 2 ≥ (1 / 5000 : ℝ) * (81 / 100 : ℝ) ^ (k + 2) := by
      rw [network_norm_sq, Fin.sum_univ_two]
      have h0 : ‖mu (k + 2) 0 - muInf 0‖ ^ 2 ≥ (mu (k + 2) 0 0 - muInf 0 0) ^ 2 := by
        rw [← ceVec1_of_agent (mu (k + 2) 0 - muInf 0), PiLp.sub_apply, ceNorm_sq_vec1]
      have h1' : ‖mu (k + 2) 1 - muInf 1‖ ^ 2 ≥ (mu (k + 2) 1 0 - muInf 1 0) ^ 2 := by
        rw [← ceVec1_of_agent (mu (k + 2) 1 - muInf 1), PiLp.sub_apply, ceNorm_sq_vec1]
      have hsum_eq : (mu (k + 2) 0 0 - muInf 0 0) + (mu (k + 2) 1 0 - muInf 1 0) =
          (1 / 50 : ℝ) * r ^ (k + 2) := by
        simp only [mu, PiLp.smul_apply, replicateVec_apply, smul_eq_mul, ceVec1_apply]; linarith
      have hr_sq : (r ^ (k + 2)) ^ 2 = (81 / 100 : ℝ) ^ (k + 2) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num [r]
      have hsq_eq : ((mu (k + 2) 0 0 - muInf 0 0) + (mu (k + 2) 1 0 - muInf 1 0)) ^ 2 =
          (1 / 2500 : ℝ) * (81 / 100 : ℝ) ^ (k + 2) := by
        rw [hsum_eq, mul_pow, hr_sq]; ring
      simp only [PiLp.sub_apply]
      linarith [h0, h1', hsq_eq,
        sq_nonneg ((mu (k + 2) 0 0 - muInf 0 0) - (mu (k + 2) 1 0 - muInf 1 0))]
    nlinarith [sq_nonneg ‖x (k + 2) - xStar‖, sq_nonneg ‖lam (k + 2) - lamInf‖]
  exact diverges_against_geom_of_lb
    (f := fun K ↦ paperLyapunov 1 xStar lamInf muInf (x K) (lam K) (mu K))
    (by norm_num : (0 : ℝ) < 1 / 10000) (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 81 / 100) hs_lb

private def linVec3 (a b c : ℝ) : AgentSpace 3 := WithLp.toLp 2 ![a, b, c]
@[simp] private lemma linVec3_zero (a b c : ℝ) : linVec3 a b c 0 = a := rfl
@[simp] private lemma linVec3_one (a b c : ℝ) : linVec3 a b c 1 = b := rfl
@[simp] private lemma linVec3_two (a b c : ℝ) : linVec3 a b c 2 = c := rfl
private lemma linVec3_of_agent (v : AgentSpace 3) : linVec3 (v 0) (v 1) (v 2) = v := by
  ext j; fin_cases j <;> rfl
private lemma linInner_vec3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪linVec3 a₁ b₁ c₁, linVec3 a₂ b₂ c₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
private lemma linNorm_sq_vec3 (a b c : ℝ) : ‖linVec3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
private lemma ceProj3_adj (u : AgentSpace 1) : ceProj3.adjoint u = linVec3 0 0 (u 0) :=
  ext_inner_right ℝ fun z ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, ceProj3_apply, ← ceVec1_of_agent u,
      ceInner_vec1, ← linVec3_of_agent z, linInner_vec3]; simp [ceVec1_apply]

private noncomputable def relintSeq : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 => let d := ((relintSeq k).1 - (relintSeq k).2) / 402; (d, (relintSeq k).2 + d)

private lemma relintSeq_bounds : ∀ k : ℕ,
    0 < (relintSeq (k + 1)).2 ∧ (relintSeq (k + 1)).2 ≤ 1 / 402 ∧
      |(relintSeq k).1| ≤ 1 ∧ (relintSeq k).2 ≤ (101 / 100 : ℝ) * (relintSeq (k + 1)).2 ∧
      (40099 / 40200 : ℝ) ^ k * (1 / 402) ≤ (relintSeq (k + 2)).2 := by
  have hrec : ∀ k : ℕ, (relintSeq (k + 2)).2 = (relintSeq (k + 1)).2 - (relintSeq k).2 / 402 :=
    fun k ↦ by dsimp [relintSeq]; ring
  have hmain : ∀ k : ℕ, 0 ≤ (relintSeq k).2 ∧
      0 < (relintSeq (k + 1)).2 ∧ (relintSeq (k + 1)).2 ≤ 1 / 402 ∧
      |(relintSeq k).1| ≤ 1 ∧ (relintSeq k).2 ≤ (101 / 100 : ℝ) * (relintSeq (k + 1)).2 := by
    intro k; induction k with
    | zero => simp only [relintSeq]; norm_num
    | succ k ih =>
      rcases ih with ⟨hk_nn, hb_pos, hb_le, _, hratio⟩; have hnext := hrec k
      have ha1 : |(relintSeq (k + 1)).1| ≤ 1 := by
        rw [show (relintSeq (k + 1)).1 = (relintSeq (k + 1)).2 - (relintSeq k).2 by
          dsimp [relintSeq]; ring, abs_le]; constructor <;> linarith
      exact ⟨hb_pos.le, by linarith, by linarith, ha1, by linarith⟩
  have hpow : ∀ k : ℕ, (40099 / 40200 : ℝ) ^ k * (1 / 402) ≤ (relintSeq (k + 2)).2 := fun k ↦ by
    induction k with
    | zero => norm_num [relintSeq]
    | succ k ih =>
      have h1 : (40099 / 40200 : ℝ) * (relintSeq (k + 2)).2 ≤ (relintSeq (k + 3)).2 := by
        linarith [hrec (k + 1), (hmain (k + 1)).2.2.2]
      calc (40099 / 40200 : ℝ) ^ (k + 1) * (1 / 402)
          = (40099 / 40200 : ℝ) * ((40099 / 40200 : ℝ) ^ k * (1 / 402)) := by rw [pow_succ']; ring
        _ ≤ (40099 / 40200 : ℝ) * (relintSeq (k + 2)).2 :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ (relintSeq (k + 3)).2 := h1
  exact fun k ↦ ⟨(hmain k).2.1, (hmain k).2.2.1, (hmain k).2.2.2.1, (hmain k).2.2.2.2, hpow k⟩

private lemma relint_coord_zero_box (j₀ j₁ j₂ : Fin 3) {z : AgentSpace 3} (hz0 : z j₀ = 0)
    (hz1 : z j₁ ∈ Set.Ioo (-2 : ℝ) 2) (hz2 : z j₂ ∈ Set.Ioo (-2 : ℝ) 2) :
    z ∈ intrinsicInterior ℝ
      {w : AgentSpace 3 | w j₀ = 0 ∧ w j₁ ∈ Set.Icc (-2 : ℝ) 2 ∧ w j₂ ∈ Set.Icc (-2 : ℝ) 2} := by
  let S : Set (AgentSpace 3) :=
    {w : AgentSpace 3 | w j₀ = 0 ∧ w j₁ ∈ Set.Icc (-2 : ℝ) 2 ∧ w j₂ ∈ Set.Icc (-2 : ℝ) 2}
  rw [mem_intrinsicInterior]
  refine ⟨⟨z, subset_affineSpan ℝ S ⟨hz0, Set.Ioo_subset_Icc_self hz1,
    Set.Ioo_subset_Icc_self hz2⟩⟩,
    mem_interior.mpr ⟨{y : affineSpan ℝ S | (y : AgentSpace 3) j₁ ∈ Set.Ioo (-2 : ℝ) 2 ∧
        (y : AgentSpace 3) j₂ ∈ Set.Ioo (-2 : ℝ) 2}, fun y hy ↦ ?_,
      (isOpen_Ioo.preimage ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j₁).comp
        continuous_subtype_val)).inter (isOpen_Ioo.preimage
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j₂).comp continuous_subtype_val)),
      ⟨hz1, hz2⟩⟩, rfl⟩
  let A₀ : AffineSubspace ℝ (AgentSpace 3) :=
    { carrier := {w : AgentSpace 3 | w j₀ = 0}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hp₁ hp₂ hp₃ ⊢; rw [hp₁, hp₂, hp₃]; ring }
  exact ⟨(affineSpan_le.mpr (show S ⊆ (A₀ : Set _) from fun w hw ↦ hw.1)) y.2,
    Set.Ioo_subset_Icc_self hy.1, Set.Ioo_subset_Icc_self hy.2⟩

/-- **Case-2 disproof of Theorem 5** under the paper's literal
`relint` hypothesis (`x_i^k ∈ intrinsicInterior ℝ (X i)` instead of topological `interior (X i)`):
`V = Fin 2, p = 3, m = 0, r = 1, fTilde_i(u) = 100‖u‖², X_0 = [-2,2]×{0}×[-2,2],
X_1 = {0}×[-2,2]×[-2,2], A_i(u) = u_3, b_i = 0, γ = 1, δ = 40401/40001, ρ = 992/1000, e_k = 0`:
all iterates remain in `intrinsicInterior ℝ (X i)` while `s_K / (992 / 1000)^K → +∞` against
**every** saddle point. -/
theorem thm_linearrate_relint_counterexample :
    ∃ (fTilde : Fin 2 → AgentSpace 3 → ℝ) (X : Fin 2 → Set (AgentSpace 3))
      (A : Fin 2 → (AgentSpace (3 + 0) →L[ℝ] AgentSpace 1)) (b : Fin 2 → AgentSpace 1)
      (g : Fin 2 → AgentSpace 3 → AgentSpace 3) (σ_i L_i : Fin 2 → ℝ) (σ L γ δ ρ : ℝ)
      (ε : ℕ → ℝ) (x y lam : ℕ → NetworkSpace (Fin 2) 3) (mu : ℕ → NetworkSpace (Fin 2) 1),
      StandingConvexProblem fTilde X ∧ IsDcSaddlePoint fTilde X A b 0 0 0 0 ∧
      IsDcDistAdmmRun fTilde X A b γ ε x y lam mu ∧
      (∀ i : Fin 2, IsRestrictedStronglyConvexOn 0 (X i) (σ_i i) (fTilde i) (g i)) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad (L_i i) (fTilde i) (g i)) ∧
      0 < σ ∧ (∀ i : Fin 2, σ ≤ σ_i i) ∧ 0 < L ∧ (∀ i : Fin 2, L_i i ≤ L) ∧
      (∀ i : Fin 2, (0 : AgentSpace 3) ∈ intrinsicInterior ℝ (X i)) ∧
      (∀ (k : ℕ) (i : Fin 2), x (k + 1) i ∈ intrinsicInterior ℝ (X i)) ∧
      0 < minEigAAT A ∧ δ ∈ Set.Ioc 1 (1 + 2 * σ * γ / (L ^ 2 + γ ^ 2)) ∧
      ρ ∈ Set.Ioo (1 / (1 + linearContractDelta δ (minEigAAT A))) 1 ∧
      (∀ k : ℕ, ε k = ρ ^ k) ∧
      ∀ yInf lamInf muInf, IsDcSaddlePoint fTilde X A b 0 yInf lamInf muInf →
        (∀ Υ ≥ 0, ∃ K : ℕ,
          Υ * ρ ^ K < paperLyapunov (p := 3) (m := 0) γ 0 lamInf muInf (x K) (lam K) (mu K)) ∧
        (∀ Υ ≥ 0, ∀ C ≥ 0, ∃ eps > 0, ∃ K : ℕ, Υ * ρ ^ K + C * eps <
          paperLyapunov (p := 3) (m := 0) γ 0 lamInf muInf (x K) (lam K) (mu K)) := by
  let fTilde : Fin 2 → AgentSpace 3 → ℝ := fun _ z ↦ 100 * ‖z‖ ^ 2
  let X0 : Set (AgentSpace 3) :=
    {z | z 1 = 0 ∧ z 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ z 2 ∈ Set.Icc (-2 : ℝ) 2}
  let X1 : Set (AgentSpace 3) :=
    {z | z 0 = 0 ∧ z 1 ∈ Set.Icc (-2 : ℝ) 2 ∧ z 2 ∈ Set.Icc (-2 : ℝ) 2}
  let X : Fin 2 → Set (AgentSpace 3) := fun i ↦ if i = 0 then X0 else X1
  let A : Fin 2 → (AgentSpace (3 + 0) →L[ℝ] AgentSpace 1) := fun _ ↦ ceProj3
  let b : Fin 2 → AgentSpace 1 := fun _ ↦ 0
  let g : Fin 2 → AgentSpace 3 → AgentSpace 3 := fun _ z ↦ (200 : ℝ) • z
  have hminEig : minEigAAT A = 1 := minEigAAT_eq_of_norm_sq one_pos fun mu ↦ by
    rw [network_norm_sq, network_norm_sq, Fin.sum_univ_two, Fin.sum_univ_two,
      blockDiag_adjoint_apply, blockDiag_adjoint_apply]
    simp only [A, ceProj3_adj]
    rw [linNorm_sq_vec3, linNorm_sq_vec3, ← ceVec1_of_agent (mu 0), ← ceVec1_of_agent (mu 1),
      ceNorm_sq_vec1, ceNorm_sq_vec1]
    simp only [ceVec1_apply]; ring
  have hX_conv : ∀ i : Fin 2, Convex ℝ (X i) := fun i _ hx _ hy _ _ ha hb hab ↦ by
    fin_cases i <;> exact ⟨by simp [hx.1, hy.1], convex_Icc (-2 : ℝ) 2 hx.2.1 hy.2.1 ha hb hab,
      convex_Icc (-2 : ℝ) 2 hx.2.2 hy.2.2 ha hb hab⟩
  have hpair : ∀ i : Fin 2, _ := fun i ↦ iso_smooth_strong (c := 100) (by norm_num) (X i)
    (hX_conv i) (by fin_cases i <;> simp [X, X0, X1])
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 200 (fTilde i) (g i) := fun i ↦ by
    have hp := (hpair i).1; rw [show (2 : ℝ) * 100 = 200 by norm_num] at hp; exact hp
  have hstrong : ∀ i : Fin 2, IsRestrictedStronglyConvexOn 0 (X i) 200 (fTilde i) (g i) :=
    fun i ↦ by
      have hp := (hpair i).2; rw [show (2 : ℝ) * 100 = 200 by norm_num] at hp; exact hp
  have hprob : StandingConvexProblem fTilde X := by
    have hc := fun k : Fin 3 ↦ (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k)
    refine ⟨fun i ↦ ⟨0, by fin_cases i <;> simp [X, X0, X1]⟩, fun i ↦ by
      fin_cases i
      · exact (isClosed_singleton.preimage (hc 1)).inter
          ((isClosed_Icc.preimage (hc 0)).inter (isClosed_Icc.preimage (hc 2)))
      · exact (isClosed_singleton.preimage (hc 0)).inter
          ((isClosed_Icc.preimage (hc 1)).inter (isClosed_Icc.preimage (hc 2))),
      fun i ↦ Metric.isBounded_iff.mpr ⟨8, fun u hu v hv ↦ by
        rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← linVec3_of_agent (u - v),
          PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, linNorm_sq_vec3]
        have hsq : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 ≤ 48 := by
          fin_cases i
          · have : (u 0 - v 0) ^ 2 ≤ 16 := by nlinarith [hu.2.1.1, hu.2.1.2, hv.2.1.1, hv.2.1.2]
            have : (u 1 - v 1) ^ 2 = 0 := by rw [hu.1, hv.1]; norm_num
            have : (u 2 - v 2) ^ 2 ≤ 16 := by nlinarith [hu.2.2.1, hu.2.2.2, hv.2.2.1, hv.2.2.2]
            linarith
          · have : (u 0 - v 0) ^ 2 = 0 := by rw [hu.1, hv.1]; norm_num
            have : (u 1 - v 1) ^ 2 ≤ 16 := by nlinarith [hu.2.1.1, hu.2.1.2, hv.2.1.1, hv.2.1.2]
            have : (u 2 - v 2) ^ 2 ≤ 16 := by nlinarith [hu.2.2.1, hu.2.2.2, hv.2.2.1, hv.2.2.2]
            linarith
        calc Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2)
            ≤ Real.sqrt 64 := Real.sqrt_le_sqrt (by linarith)
          _ = 8 := by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]⟩,
      hX_conv, fun i ↦ (hstrong i).convex_obj⟩
  have hsad0 := ceSaddleZero (fTilde := fTilde) (X := X) (A := A)
    (fun i ↦ by fin_cases i <;> simp [X, X0, X1])
    (fun _ ↦ by simp [fTilde]) (fun _ _ ↦ by dsimp [fTilde]; positivity)
  let a : ℕ → ℝ := fun k ↦ (relintSeq k).1; let bk : ℕ → ℝ := fun k ↦ (relintSeq k).2
  let x : ℕ → NetworkSpace (Fin 2) 3
    | 0 => 0 | k + 1 => toNetwork ![linVec3 ((a k - bk k) / 201) 0 0, 0]
  let y : ℕ → NetworkSpace (Fin 2) 3 := fun k ↦ replicateVec (Fin 2) (linVec3 (a k) 0 0)
  let lam : ℕ → NetworkSpace (Fin 2) 3 :=
    fun k ↦ toNetwork ![linVec3 (bk k) 0 0, linVec3 (-bk k) 0 0]
  let mu : ℕ → NetworkSpace (Fin 2) 1 := fun _ ↦ 0
  have hx_relint : ∀ (k : ℕ) (i : Fin 2), x (k + 1) i ∈ intrinsicInterior ℝ (X i) := fun k i ↦ by
    fin_cases i
    · have ha_bd := (relintSeq_bounds k).2.2.1
      have hb_bd : |bk k| ≤ 1 / 402 := by
        cases k with | zero => simp [bk, relintSeq] | succ k' =>
          have h := relintSeq_bounds k'; rw [abs_of_pos h.1]; exact h.2.1
      simpa [x, X, X0] using relint_coord_zero_box 1 0 2 rfl
        ⟨by simp only [linVec3_zero]; linarith [(abs_le.mp ha_bd).1, (abs_le.mp hb_bd).2],
         by simp only [linVec3_zero]; linarith [(abs_le.mp ha_bd).2, (abs_le.mp hb_bd).1]⟩
        ⟨by norm_num, by norm_num⟩
    · simpa [x, X, X1] using
        relint_coord_zero_box 0 1 2 rfl ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hrun : IsDcDistAdmmRun fTilde X A b 1 (fun k ↦ (992 / 1000 : ℝ) ^ k) x y lam mu := by
    refine ⟨one_pos, fun k ↦ pow_pos (by norm_num) k, by ext i j; fin_cases i <;>
      fin_cases j <;> simp [lam, bk, relintSeq], fun k i ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · have hx_mem : x (k + 1) i ∈ agentConstraintSet (X i) 0 := by
        rw [mem_agentConstraintSet_iff, splitHead_zero_eq_id]
        exact ⟨intrinsicInterior_subset (hx_relint k i),
          Subsingleton.elim (splitTail 3 0 (x (k + 1) i)) (0 : AgentSpace 0) ▸
            zero_mem_nonnegOrthant 0⟩
      fin_cases i
      · refine ceIsDcXUpdate_of_kkt (g 0) (hprob.obj_convexOn 0)
          (by rw [splitHead_zero_eq_id]; exact (hsmooth 0).hasFDerivAt (x (k + 1) 0)) one_pos.le
          hx_mem ?_
        rw [adjoint_splitHead, joinVec_zero_tail, splitHead_zero_eq_id]
        ext j; fin_cases j
        · simp [g, x, y, lam, mu, A, b, ceProj3_adj, ceProj3_apply, ceVec1_apply]; ring
        · simp [g, x, y, lam, mu, A, b, ceProj3_adj, ceProj3_apply, ceVec1_apply]
        · simp [g, x, y, lam, mu, A, b, ceProj3_adj, ceProj3_apply, ceVec1_apply]
      · rw [isDcXUpdate_def]; refine ⟨hx_mem, fun z hz ↦ ?_⟩
        rw [mem_agentConstraintSet_iff, splitHead_zero_eq_id] at hz
        have hz0 : z 0 = 0 := by simpa [X] using hz.1.1
        have hx1_eq : x (k + 1) ⟨1, by decide⟩ = 0 := by dsimp [x]; rw [toNetwork_apply]; rfl
        have hlam1_eq : lam k ⟨1, by decide⟩ = linVec3 (-bk k) 0 0 := by
          dsimp [lam]; rw [toNetwork_apply]; rfl
        have hy1_eq : y k ⟨1, by decide⟩ = linVec3 (a k) 0 0 := by
          dsimp [y]; rw [replicateVec_apply]
        have hmu1_eq : mu k ⟨1, by decide⟩ = 0 := rfl
        dsimp only [A, b, fTilde]
        rw [hx1_eq, hlam1_eq, hy1_eq, hmu1_eq]
        simp only [splitHead_zero_eq_id, ceProj3_apply, inner_zero_left, sub_zero, zero_sub,
          norm_neg, map_zero, norm_zero]
        rw [← linVec3_of_agent z, linNorm_sq_vec3, ← linVec3_of_agent (-linVec3 (a k) 0 0),
          PiLp.neg_apply, linInner_vec3, linNorm_sq_vec3,
          ← linVec3_of_agent (linVec3 (z 0) (z 1) (z 2) - linVec3 (a k) 0 0),
          PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, linNorm_sq_vec3, linInner_vec3]
        simp only [linVec3_zero, linVec3_one, linVec3_two, ceNorm_sq_vec1, hz0,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, add_zero, sub_zero,
          mul_zero]
        linarith [sq_nonneg (z 1), sq_nonneg (z 2)]
    · rw [show y (k + 1) = replicateVec (Fin 2) (linVec3 (a (k + 1)) 0 0) by rfl]
      refine ceIsEpsConsensusOutput_of_rep (pow_nonneg (by norm_num) _) ?_
      rw [networkMeanVec_def, Fin.sum_univ_two]; ext j; fin_cases j
      · simp [x, lam, a, bk, relintSeq]; ring
      · simp [x, lam, a, bk, relintSeq]
      · simp [x, lam, a, bk, relintSeq]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [dcDualUpdate_apply, x, y, lam, a, bk, relintSeq] <;> ring
    · ext i j; rw [Fin.eq_zero j]
      fin_cases i <;>
        simp [dcMuUpdateNet_apply, dcMuUpdate_def, x, mu, A, b, ceProj3_apply, ceVec1_apply]
  have hx0_rel : ∀ i : Fin 2, (0 : AgentSpace 3) ∈ intrinsicInterior ℝ (X i) := fun i ↦ by
    fin_cases i
    · simpa [X, X0] using relint_coord_zero_box 1 0 2 rfl
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    · simpa [X, X1] using relint_coord_zero_box 0 1 2 rfl
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  refine ⟨fTilde, X, A, b, g, fun _ ↦ 200, fun _ ↦ 200, 200, 200, 1, 40401 / 40001, 992 / 1000,
    fun k ↦ (992 / 1000 : ℝ) ^ k, x, y, lam, mu, hprob, hsad0, hrun, hstrong, hsmooth, by norm_num,
    fun _ ↦ le_rfl, by norm_num, fun _ ↦ le_rfl, hx0_rel,
    hx_relint, by rw [hminEig]; norm_num, by norm_num,
    by rw [hminEig, linearContractDelta_def]; norm_num, fun _ ↦ rfl,
      fun yInf lamInf muInf hsadInf ↦ ?_⟩
  have hlam00 : lamInf 0 0 = 0 := by
    obtain ⟨_, _, _, _, _, hxsubI, _, _⟩ := isDcSaddlePoint_props hsadInf
    have hx0_mem : (0 : AgentSpace 3) ∈ agentConstraintSet (X 0) 0 := by
      rw [mem_agentConstraintSet_iff, splitHead_zero_eq_id]
      exact ⟨by simp [X, X0], Subsingleton.elim (splitTail 3 0 0) (0 : AgentSpace 0) ▸
        zero_mem_nonnegOrthant 0⟩
    have htest : ∀ t : ℝ, t ∈ Set.Icc (-2 : ℝ) 2 → -t * lamInf 0 0 ≤ 100 * t ^ 2 := fun t ht ↦ by
      have hzt : linVec3 t 0 0 ∈ agentConstraintSet (X 0) 0 := by
        rw [mem_agentConstraintSet_iff, splitHead_zero_eq_id]
        exact ⟨⟨rfl, ht, ⟨by norm_num, by norm_num⟩⟩,
          Subsingleton.elim (splitTail 3 0 (linVec3 t 0 0)) (0 : AgentSpace 0) ▸
            zero_mem_nonnegOrthant 0⟩
      have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ (AgentSpace 3)) (hxsubI 0)
        (linVec3 t 0 0)
      have h0eq : (0 : NetworkSpace (Fin 2) 3) 0 = 0 := rfl
      rw [h0eq, agentExtendedObj_of_mem hx0_mem, agentExtendedObj_of_mem hzt, ← EReal.coe_add,
        EReal.coe_le_coe_iff, splitHead_zero_eq_id, splitHead_zero_eq_id] at hsub
      change fTilde 0 (0 : AgentSpace 3) +
          ⟪linVec3 t 0 0 - 0, -(lamInf 0 + (A 0).adjoint (muInf 0))⟫_ℝ ≤
        fTilde 0 (linVec3 t 0 0) at hsub
      rw [sub_zero, show A 0 = ceProj3 from rfl, ceProj3_adj, ← linVec3_of_agent (lamInf 0)]
        at hsub
      simp only [fTilde, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, linNorm_sq_vec3,
        linVec3_zero, linVec3_one, linVec3_two, PiLp.inner_apply, Fin.sum_univ_three,
        PiLp.neg_apply, PiLp.add_apply, RCLike.inner_apply, conj_trivial] at hsub; linarith
    by_contra hne
    set ε₀ := min 1 (|lamInf 0 0| / 200); have hε₀ : 0 < ε₀ := lt_min one_pos (by positivity)
    have hp := le_of_mul_le_mul_left (by
      linarith [htest ε₀ ⟨by linarith, by linarith [min_le_left 1 (|lamInf 0 0| / 200)]⟩] :
      ε₀ * (-lamInf 0 0) ≤ ε₀ * (100 * ε₀)) hε₀
    have hm := le_of_mul_le_mul_left (by
      linarith [htest (-ε₀) ⟨by linarith [min_le_left 1 (|lamInf 0 0| / 200)], by linarith⟩] :
      ε₀ * lamInf 0 0 ≤ ε₀ * (100 * ε₀)) hε₀
    linarith [min_le_right 1 (|lamInf 0 0| / 200),
      show |lamInf 0 0| ≤ 100 * ε₀ from abs_le.mpr ⟨by linarith, by linarith⟩]
  have hs_lb : ∀ k : ℕ, (1 / (2 * 402 ^ 2) : ℝ) * ((40099 / 40200 : ℝ) ^ 2) ^ (k + 2) ≤
      paperLyapunov (p := 3) (m := 0) 1 0 lamInf muInf (x (k + 2)) (lam (k + 2)) (mu (k + 2)) :=
      fun k ↦ by
    rw [paperLyapunov_def]
    have hlam_sq : ‖lam (k + 2) - lamInf‖ ^ 2 ≥ (relintSeq (k + 2)).2 ^ 2 := by
      rw [network_norm_sq, Fin.sum_univ_two]
      have h0 : ‖lam (k + 2) 0 - lamInf 0‖ ^ 2 ≥ (relintSeq (k + 2)).2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have hcomp : (lam (k + 2) 0 0 - lamInf 0 0) ^ 2 = (relintSeq (k + 2)).2 ^ 2 := by
          simp [lam, bk, hlam00]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg (lam (k + 2) 0 1 - lamInf 0 1),
          sq_nonneg (lam (k + 2) 0 2 - lamInf 0 2)]
      have h0_eq : (lam (k + 2) - lamInf) 0 = lam (k + 2) 0 - lamInf 0 := rfl
      rw [h0_eq]; linarith [sq_nonneg ‖(lam (k + 2) - lamInf) 1‖]
    have hb_lb := (relintSeq_bounds k).2.2.2.2
    have h0_nn : 0 ≤ (40099 / 40200 : ℝ) ^ k * (1 / 402) := by positivity
    have hsq := (sq_le_sq₀ h0_nn (h0_nn.trans hb_lb)).2 hb_lb
    simp only [mul_pow, ← pow_mul] at hsq
    have hpow_le : ((40099 / 40200 : ℝ) ^ 2) ^ (k + 2) ≤ (40099 / 40200 : ℝ) ^ (k * 2) := by
      rw [← pow_mul, mul_comm 2 (k + 2), show (k + 2) * 2 = k * 2 + 4 by ring, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (by norm_num)
    nlinarith [sq_nonneg ‖x (k + 2) - 0‖, sq_nonneg ‖mu (k + 2) - muInf‖]
  exact diverges_against_geom_of_lb
    (f := fun K ↦ paperLyapunov (p := 3) (m := 0) 1 0 lamInf muInf (x K) (lam K) (mu K))
    (by norm_num : (0 : ℝ) < 1 / (2 * 402 ^ 2)) (by norm_num : (0 : ℝ) < 992 / 1000)
    (by norm_num : (992 / 1000 : ℝ) < (40099 / 40200) ^ 2) hs_lb

end Case2Counterexamples

end Papers.arxiv_2003_13742
