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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2012_02522.GlobalConvergence

import PaperLib.Optimization.FirstOrder.DescentRecurrence

/-!
# Hessian Enlargement Bounds and Two-Stage Global Convergence

Hessian enlargement bounds (`additiveEnlargeMetric`, `lemma_Hbound_variant1`,
`lemma_Hbound_variant2`), non-MO subsequence indexing (`nonMOIndex`), and two-stage global
convergence (`pg_step_satisfies_nonMO_spec`, `thm_rate2_part1`, `thm_rate2_part2`,
`thm_rate2_part3`) for `arXiv:2012.02522v5`, under standard Lean axioms.

## Source notes

Anchored to `vmmanifold-arxiv.tex` (`arXiv:2012.02522v5`),  (1589–1621) and
 (1629–1696). Statement repairs: `lemma_Hbound_variant1` and
`lemma_Hbound_variant2` use `Nat.ceil`; `thm_rate2_part3` uses the repaired constant
(, 1283–1296).
-/

public section
noncomputable section
namespace Papers.arxiv_2012_02522
open Filter Set Topology
open scoped InnerProductSpace

/-! ### Section 4: Hessian Enlargement Bounds -/
section HessianEnlargement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {L m₀ M₀ γ β : ℝ}

/-- Additive Hessian enlargement sequence: returns `H₀` at `k = 0` and
`H₀ + (β ^ (k - 1))⁻¹ • I` for `k ≥ 1`. -/
def additiveEnlargeMetric (H₀ : E →L[ℝ] E) (β : ℝ) (k : ℕ) : E →L[ℝ] E :=
  if k = 0 then H₀ else H₀ + (β ^ (k - 1))⁻¹ • ContinuousLinearMap.id ℝ E

/-- Defining formula for `additiveEnlargeMetric`. -/
theorem additiveEnlargeMetric_def (H₀ : E →L[ℝ] E) (β : ℝ) (k : ℕ) :
    additiveEnlargeMetric H₀ β k =
      if k = 0 then H₀ else H₀ + (β ^ (k - 1))⁻¹ • ContinuousLinearMap.id ℝ E := (rfl)

/-- Initial operator `k = 0` in additive Hessian enlargement. -/
@[simp]
theorem additiveEnlargeMetric_zero (H₀ : E →L[ℝ] E) (β : ℝ) :
    additiveEnlargeMetric H₀ β 0 = H₀ := by simp [additiveEnlargeMetric_def]

/-- Enlarged operator at round `k + 1` in additive Hessian enlargement. -/
@[simp]
theorem additiveEnlargeMetric_succ (H₀ : E →L[ℝ] E) (β : ℝ) (k : ℕ) :
    additiveEnlargeMetric H₀ β (k + 1) = H₀ + (β ^ k)⁻¹ • ContinuousLinearMap.id ℝ E := by
  simp [additiveEnlargeMetric_def]

private lemma le_inv_pow_nat_ceil_log {r β : ℝ} (hr : 0 < r) (hβ0 : 0 < β) (hβ1 : β < 1) :
    r ≤ (β ^ Nat.ceil (Real.log r / Real.log β⁻¹))⁻¹ := by
  have hlogβ : 0 < Real.log β⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hβ0, hβ1⟩)
  set n := Nat.ceil (Real.log r / Real.log β⁻¹)
  have hlog_le : Real.log r ≤ Real.log ((β⁻¹) ^ n) := by
    rw [Real.log_pow]; exact (div_le_iff₀ hlogβ).mp (Nat.le_ceil _)
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log hr, Real.exp_log (pow_pos (inv_pos.mpr hβ0) n), inv_pow] at hexp

/-- Finite termination and operator-norm bound for multiplicative Hessian enlargement
`H_k = (β ^ k)⁻¹ • H₀`, using `Nat.ceil` to handle the case `L < β * m₀`. -/
theorem lemma_Hbound_variant1 (hf_smooth : TauCeti.HasLipschitzGrad L f grad) (hL : 0 < L)
    (hψ : IsGammaZero ψ) {x : E} (hx : ψ x ≠ ⊤) (_hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {H₀ : E →L[ℝ] E}
    (hH0 : MonotoneOperator.IsMetricOperator H₀ m₀ M₀) (hm0M0 : m₀ ≤ M₀)
    {p : ℕ → E} (hp_dom : ∀ k, ψ (x + p k) ≠ ⊤)
    (hp_nonpos : ∀ k, quadApproxReal grad ψ ((β ^ k)⁻¹ • H₀) x (p k) ≤ 0) :
    ∃ k : ℕ, SatisfiesArmijo f ψ grad ((β ^ k)⁻¹ • H₀) γ x (p k) 1 ∧
      (∀ j < k, ¬ SatisfiesArmijo f ψ grad ((β ^ j)⁻¹ • H₀) γ x (p j) 1) ∧
      k ≤ Nat.ceil (Real.log (L / m₀) / Real.log β⁻¹) ∧
      ‖(β ^ k)⁻¹ • H₀‖ ≤ M₀ * max 1 (L / (β * m₀)) := by
  classical
  have hm0 : 0 < m₀ := hH0.pos_lower; have hM0 : 0 ≤ M₀ := hm0.le.trans hm0M0
  set k₀ := Nat.ceil (Real.log (L / m₀) / Real.log β⁻¹)
  have hk₀_arm : SatisfiesArmijo f ψ grad ((β ^ k₀)⁻¹ • H₀) γ x (p k₀) 1 :=
    satisfiesArmijo_one_of_le hf_smooth hψ
      (isMetricOperator_smul hH0 (inv_pos.mpr (pow_pos hβ0 k₀))) hγ1.le
      ((div_le_iff₀ hm0).mp (le_inv_pow_nat_ceil_log (div_pos hL hm0) hβ0 hβ1))
      hx (hp_dom k₀) (hp_nonpos k₀)
  have hex : ∃ k : ℕ, SatisfiesArmijo f ψ grad ((β ^ k)⁻¹ • H₀) γ x (p k) 1 := ⟨k₀, hk₀_arm⟩
  set k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj, Nat.find_min' hex hk₀_arm, ?_⟩
  have hscale_le : (β ^ k)⁻¹ ≤ max 1 (L / (β * m₀)) := by
    cases hk_eq : k with
    | zero => simp
    | succ j =>
      have hfail : ¬ SatisfiesArmijo f ψ grad ((β ^ j)⁻¹ • H₀) γ x (p j) 1 :=
        Nat.find_min hex (by omega)
      have hlt : (β ^ j)⁻¹ * m₀ < L := by
        by_contra hge; push Not at hge
        exact hfail (satisfiesArmijo_one_of_le hf_smooth hψ
          (isMetricOperator_smul hH0 (inv_pos.mpr (pow_pos hβ0 j))) hγ1.le hge hx
          (hp_dom j) (hp_nonpos j))
      refine (lt_div_iff₀ (mul_pos hβ0 hm0) |>.mpr ?_).le.trans (le_max_right _ _)
      rw [pow_succ', mul_inv]
      linarith [show β⁻¹ * (β ^ j)⁻¹ * (β * m₀) = (β ^ j)⁻¹ * m₀ by field_simp [hβ0.ne']]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hβ0.le k))]
  exact (mul_le_mul_of_nonneg_left (norm_le_of_isMetricOperator hH0 hM0)
    (inv_nonneg.mpr (pow_nonneg hβ0.le k))).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hscale_le hM0)

/-- Finite termination and operator-norm bound for additive Hessian enlargement
`additiveEnlargeMetric H₀ β k`, using `Nat.ceil` to handle the case `L < β`. -/
theorem lemma_Hbound_variant2 (hf_smooth : TauCeti.HasLipschitzGrad L f grad) (hL : 0 < L)
    (hψ : IsGammaZero ψ) {x : E} (hx : ψ x ≠ ⊤) (_hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {H₀ : E →L[ℝ] E}
    (hsym : H₀.toLinearMap.IsSymmetric) (hpsd : ∀ v : E, 0 ≤ ⟪v, H₀ v⟫_ℝ) (hH0_norm : ‖H₀‖ ≤ M₀)
    {p : ℕ → E} (hp_dom : ∀ k, ψ (x + p k) ≠ ⊤)
    (hp_nonpos : ∀ k, quadApproxReal grad ψ (additiveEnlargeMetric H₀ β k) x (p k) ≤ 0) :
    ∃ k : ℕ, SatisfiesArmijo f ψ grad (additiveEnlargeMetric H₀ β k) γ x (p k) 1 ∧
      (∀ j < k, ¬ SatisfiesArmijo f ψ grad (additiveEnlargeMetric H₀ β j) γ x (p j) 1) ∧
      k ≤ 1 + Nat.ceil (Real.log L / Real.log β⁻¹) ∧
      ‖additiveEnlargeMetric H₀ β k‖ ≤ M₀ + max 1 (L / β) := by
  classical
  set r := Nat.ceil (Real.log L / Real.log β⁻¹); set k₀ := 1 + r
  have hmetric_succ : ∀ j : ℕ, MonotoneOperator.IsMetricOperator
      (additiveEnlargeMetric H₀ β (j + 1)) (β ^ j)⁻¹ (‖H₀‖ + (β ^ j)⁻¹) := fun j ↦ by
    rw [additiveEnlargeMetric_succ]
    exact isMetricOperator_add_smul_id hsym hpsd (inv_pos.mpr (pow_pos hβ0 j))
  have hk₀_arm : SatisfiesArmijo f ψ grad (additiveEnlargeMetric H₀ β k₀) γ x (p k₀) 1 := by
    rw [show k₀ = r + 1 by omega]
    exact satisfiesArmijo_one_of_le hf_smooth hψ (hmetric_succ r) hγ1.le
      (le_inv_pow_nat_ceil_log hL hβ0 hβ1) hx (hp_dom (r + 1)) (hp_nonpos (r + 1))
  have hex : ∃ k : ℕ, SatisfiesArmijo f ψ grad (additiveEnlargeMetric H₀ β k) γ x (p k) 1 :=
    ⟨k₀, hk₀_arm⟩
  set k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj, Nat.find_min' hex hk₀_arm, ?_⟩
  cases hk_eq : k with
  | zero => rw [additiveEnlargeMetric_zero]; linarith [le_max_left (1 : ℝ) (L / β)]
  | succ m =>
    rw [additiveEnlargeMetric_succ]
    have hcoeff_le : (β ^ m)⁻¹ ≤ max 1 (L / β) := by
      cases hm_eq : m with
      | zero => simp
      | succ j =>
        have hfail : ¬ SatisfiesArmijo f ψ grad (additiveEnlargeMetric H₀ β (j + 1)) γ x
            (p (j + 1)) 1 := Nat.find_min hex (by omega)
        have hlt : (β ^ j)⁻¹ < L := by
          by_contra hge; push Not at hge
          exact hfail (satisfiesArmijo_one_of_le hf_smooth hψ (hmetric_succ j) hγ1.le hge hx
            (hp_dom (j + 1)) (hp_nonpos (j + 1)))
        refine (lt_div_iff₀ hβ0 |>.mpr ?_).le.trans (le_max_right _ _)
        rw [pow_succ', mul_inv]
        linarith [show β⁻¹ * (β ^ j)⁻¹ * β = (β ^ j)⁻¹ by field_simp [hβ0.ne']]
    have h1 := norm_add_le H₀ ((β ^ m)⁻¹ • ContinuousLinearMap.id ℝ E)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hβ0.le m))] at h1
    have h2 := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))
      (inv_nonneg.mpr (pow_nonneg hβ0.le m))
    linarith

end HessianEnlargement

/-! ### Section 5: Non-MO Subsequence and Global Convergence of the Two-Stage Algorithm -/

section NonMOIndex

/-- Enumeration `k_t` of iteration indices where no manifold-optimization step is attempted
(`isMO s = false`). -/
def nonMOIndex (isMO : ℕ → Bool) (t : ℕ) : ℕ := Nat.nth (fun s ↦ isMO s = false) t

/-- Defining formula for `nonMOIndex`. -/
theorem nonMOIndex_def (isMO : ℕ → Bool) (t : ℕ) :
    nonMOIndex isMO t = Nat.nth (fun s ↦ isMO s = false) t := (rfl)

private lemma infinite_isMO_false {isMO : ℕ → Bool}
    (hno_consec : ∀ s, isMO s = true → isMO (s + 1) = false) :
    {s : ℕ | isMO s = false}.Infinite := Set.infinite_of_forall_exists_gt fun n ↦ by
  cases h : isMO (n + 1) with
  | false => exact ⟨n + 1, h, Nat.lt_succ_self n⟩
  | true => exact ⟨n + 2, hno_consec (n + 1) h, by omega⟩

/-- If iteration `0` is not an MO step, then `nonMOIndex isMO 0 = 0`. -/
theorem nonMOIndex_zero {isMO : ℕ → Bool} (hisMO0 : isMO 0 = false) :
    nonMOIndex isMO 0 = 0 := Nat.nth_zero_of_zero hisMO0

/-- The non-MO index subsequence is strictly increasing when no two consecutive steps are MO. -/
theorem nonMOIndex_strictMono {isMO : ℕ → Bool}
    (hno_consec : ∀ s, isMO s = true → isMO (s + 1) = false) :
    StrictMono (nonMOIndex isMO) := fun _ _ hab ↦
  Nat.nth_strictMono (infinite_isMO_false hno_consec) hab

/-- Every index in the range of `nonMOIndex` is a non-MO iteration. -/
theorem nonMOIndex_isMO_false {isMO : ℕ → Bool}
    (hno_consec : ∀ s, isMO s = true → isMO (s + 1) = false) (t : ℕ) :
    isMO (nonMOIndex isMO t) = false := Nat.nth_mem_of_infinite (infinite_isMO_false hno_consec) t

private lemma nonMOIndex_succ_le {isMO : ℕ → Bool}
    (hno_consec : ∀ s, isMO s = true → isMO (s + 1) = false) (t : ℕ) :
    nonMOIndex isMO (t + 1) ≤ nonMOIndex isMO t + 2 := by
  classical
  set s := nonMOIndex isMO t
  obtain ⟨u, hu_false, hs_lt, hu_le⟩ : ∃ u, isMO u = false ∧ s < u ∧ u ≤ s + 2 := by
    cases h : isMO (s + 1) with
    | false => exact ⟨s + 1, h, Nat.lt_succ_self s, by omega⟩
    | true => exact ⟨s + 2, hno_consec (s + 1) h, by omega, le_rfl⟩
  have hu_eq : nonMOIndex isMO (Nat.count (fun j ↦ isMO j = false) u) = u := by
    rw [nonMOIndex_def]; exact Nat.nth_count hu_false
  have ht_lt : t < Nat.count (fun j ↦ isMO j = false) u := by
    by_contra hle; push Not at hle
    have := (nonMOIndex_strictMono hno_consec).monotone hle; rw [hu_eq] at this; omega
  exact ((nonMOIndex_strictMono hno_consec).monotone ht_lt).trans (by rw [hu_eq]; exact hu_le)

/-- The `t`-th non-MO iteration occurs at index at most `2 * t`. -/
theorem nonMOIndex_le_two_mul {isMO : ℕ → Bool} (hisMO0 : isMO 0 = false)
    (hno_consec : ∀ s, isMO s = true → isMO (s + 1) = false) (t : ℕ) :
    nonMOIndex isMO t ≤ 2 * t := by
  induction t with
  | zero => simp [nonMOIndex_zero hisMO0]
  | succ t ih => have := nonMOIndex_succ_le hno_consec t; omega

end NonMOIndex

section TwoStageGlobalConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {H : ℕ → E →L[ℝ] E} {x p : ℕ → E}
  {isMO : ℕ → Bool} {L LHat m M_H γ η R₀ ζ ξ θ : ℝ}

/-- A proximal-gradient step with step-size reciprocal `LHat ≥ L` satisfies the non-MO step
specification with metric `LHat • I` (bounded by `min LHat m` and `max LHat M_H`), exact
inexactness parameter `0 ≤ η`, and unit-step Armijo decrease. -/
theorem pg_step_satisfies_nonMO_spec (hf_smooth : TauCeti.HasLipschitzGrad L f grad)
    (hL : 0 < L) (hLHat : L ≤ LHat) (hψ : IsGammaZero ψ) (hm : 0 < m) (hγ1 : γ < 1)
    (hη0 : 0 ≤ η) {z : E} (hz : ψ z ≠ ⊤) :
    let Hpg := LHat • ContinuousLinearMap.id ℝ E
    let xNext := TauCeti.proximalMap ψ ⟨LHat⁻¹, inv_nonneg.mpr (hL.trans_le hLHat).le⟩
      (z - LHat⁻¹ • grad z)
    let pPg := xNext - z
    MonotoneOperator.IsMetricOperator Hpg (min LHat m) (max LHat M_H) ∧
      SatisfiesMultiplicativeInexact grad ψ Hpg z pPg η ∧
      SatisfiesArmijo f ψ grad Hpg γ z pPg 1 ∧ xNext = z + pPg := by
  have hLHat_pos : 0 < LHat := hL.trans_le hLHat
  set Hpg := LHat • ContinuousLinearMap.id ℝ E
  set xNext := TauCeti.proximalMap ψ ⟨LHat⁻¹, inv_nonneg.mpr hLHat_pos.le⟩ (z - LHat⁻¹ • grad z)
  set pPg := xNext - z
  have hHpg_exact := isMetricOperator_smul_id (E := E) hLHat_pos
  have hHpg_bounds : MonotoneOperator.IsMetricOperator Hpg (min LHat m) (max LHat M_H) :=
    ⟨hHpg_exact.isSymmetric, lt_min hLHat_pos hm,
      fun v ↦ (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ‖v‖)).trans
        (hHpg_exact.lower_le v),
      fun v ↦ (hHpg_exact.le_upper v).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖v‖))⟩
  have hp_eq : pPg = quadApproxMinimizer grad ψ Hpg z := by
    have hadd := add_quadApproxMinimizer_smul_id_eq_proximalMap (grad := grad) hψ hLHat_pos z
    dsimp only [pPg, xNext, Hpg]; rw [← hadd, add_sub_cancel_left]
  have hp_dom : ψ (z + pPg) ≠ ⊤ := by rw [hp_eq]; exact quadApproxMinimizer_ne_top hψ hHpg_exact z
  have hQ_eq : quadApproxReal grad ψ Hpg z pPg = quadApproxMinVal grad ψ Hpg z := by
    rw [hp_eq, quadApproxMinVal_def]
  have hQstar_np := quadApproxMinVal_nonpos (grad := grad) hψ hHpg_exact hz
  refine ⟨hHpg_bounds, satisfiesMultiplicativeInexact_iff.mpr ⟨hz, hp_dom, by
      rw [hQ_eq, sub_self]; nlinarith⟩,
    satisfiesArmijo_one_of_le hf_smooth hψ hHpg_exact hγ1.le hLHat hz hp_dom (hQ_eq ▸ hQstar_np),
    by abel⟩

private lemma twoStage_dom_and_antitone (hψ : IsGammaZero ψ) (hγ0 : 0 < γ) (hη1 : η < 1)
    (hisMO0 : isMO 0 = false)
    (hMO : ∀ s, isMO s = true →
      TauCeti.erealCompositeObj f ψ (x (s + 1)) ≤ TauCeti.erealCompositeObj f ψ (x s))
    (hnonMO : ∀ s, isMO s = false →
      MonotoneOperator.IsMetricOperator (H s) (min LHat m) (max LHat M_H) ∧
      SatisfiesMultiplicativeInexact grad ψ (H s) (x s) (p s) η ∧
      SatisfiesArmijo f ψ grad (H s) γ (x s) (p s) 1 ∧ x (s + 1) = x s + p s) :
    (∀ s, ψ (x s) ≠ ⊤) ∧ Antitone (fun s ↦ objGap f ψ (x s)) := by
  have hstep_all : ∀ s, ψ (x s) ≠ ⊤ → ψ (x (s + 1)) ≠ ⊤ ∧
      TauCeti.compositeObj f ψ (x (s + 1)) ≤ TauCeti.compositeObj f ψ (x s) := by
    intro s hs_top
    cases hflag : isMO s with
    | false =>
      obtain ⟨hHs, hinex_s, harm_s, hxnext⟩ := hnonMO s hflag
      have htop_next : ψ (x (s + 1)) ≠ ⊤ := by simpa [hxnext] using harm_s.ne_top_next hψ
      have hcomp := harm_s.compositeObj_le hψ; simp only [one_smul, mul_one, ← hxnext] at hcomp
      have hQ_np : quadApproxReal grad ψ (H s) (x s) (p s) ≤ 0 :=
        hinex_s.quadApproxReal_le.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (quadApproxMinVal_nonpos (grad := grad) hψ hHs
            (satisfiesMultiplicativeInexact_iff.mp hinex_s).1))
      exact ⟨htop_next, by linarith [mul_nonpos_of_nonneg_of_nonpos hγ0.le hQ_np]⟩
    | true =>
      have hle := hMO s hflag
      have htop_next : ψ (x (s + 1)) ≠ ⊤ := fun htop ↦ by
        rw [TauCeti.erealCompositeObj_eq_top_iff.mpr htop, top_le_iff,
          TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot _) hs_top] at hle
        exact EReal.coe_ne_top _ hle
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot _) htop_next,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot _) hs_top,
        EReal.coe_le_coe_iff] at hle
      exact ⟨htop_next, hle⟩
  have hdom : ∀ s, ψ (x s) ≠ ⊤ := fun s ↦ by
    induction s with
    | zero => exact (satisfiesMultiplicativeInexact_iff.mp (hnonMO 0 hisMO0).2.1).1
    | succ s ih => exact (hstep_all s ih).1
  refine ⟨hdom, antitone_nat_of_succ_le fun s ↦ ?_⟩
  rw [objGap_apply, objGap_apply]; linarith [(hstep_all s (hdom s)).2]

omit [CompleteSpace E] in
private lemma twoStage_nonMO_step_objGap (hψ : IsGammaZero ψ) (hγ0 : 0 < γ)
    (hno_consec : ∀ s, isMO s = true → isMO (s + 1) = false)
    (hnonMO : ∀ s, isMO s = false →
      MonotoneOperator.IsMetricOperator (H s) (min LHat m) (max LHat M_H) ∧
      SatisfiesMultiplicativeInexact grad ψ (H s) (x s) (p s) η ∧
      SatisfiesArmijo f ψ grad (H s) γ (x s) (p s) 1 ∧ x (s + 1) = x s + p s) (t : ℕ) :
    objGap f ψ (x (nonMOIndex isMO t + 1)) - objGap f ψ (x (nonMOIndex isMO t)) ≤
      γ * (1 - η) * quadApproxMinVal grad ψ (H (nonMOIndex isMO t)) (x (nonMOIndex isMO t)) := by
  obtain ⟨_, hinex_k, harm_k, hxnext⟩ :=
    hnonMO (nonMOIndex isMO t) (nonMOIndex_isMO_false hno_consec t)
  have hcomp := harm_k.compositeObj_le hψ; simp only [one_smul, mul_one, ← hxnext] at hcomp
  have hmul := mul_le_mul_of_nonneg_left hinex_k.quadApproxReal_le hγ0.le
  rw [objGap_apply, objGap_apply]; linarith

/-- Nonconvex global stationarity and sublinear gradient-mapping complexity along the non-MO
subsequence of the two-stage algorithm: `G(x^{k_t}) → 0`, explicit `O(t⁻¹)` minimum squared-norm
bound, and first-order stationarity of every cluster point of `t ↦ x^{k_t}`. -/
theorem thm_rate2_part1 (hΩ : (solutionSet f ψ).Nonempty)
    (hf_smooth : TauCeti.HasLipschitzGrad L f grad) (hL : 0 < L) (hLHat : L ≤ LHat)
    (hψ : IsGammaZero ψ) (hm : 0 < m) (hγ0 : 0 < γ) (hη1 : η < 1)
    (hisMO0 : isMO 0 = false) (hno_consec : ∀ s, isMO s = true → isMO (s + 1) = false)
    (hMO : ∀ s, isMO s = true →
      TauCeti.erealCompositeObj f ψ (x (s + 1)) ≤ TauCeti.erealCompositeObj f ψ (x s))
    (hnonMO : ∀ s, isMO s = false →
      MonotoneOperator.IsMetricOperator (H s) (min LHat m) (max LHat M_H) ∧
      SatisfiesMultiplicativeInexact grad ψ (H s) (x s) (p s) η ∧
      SatisfiesArmijo f ψ grad (H s) γ (x s) (p s) 1 ∧ x (s + 1) = x s + p s) :
    Tendsto (fun t ↦ unitProxStep grad ψ (x (nonMOIndex isMO t))) atTop (𝓝 0) ∧
    (∀ t : ℕ, ∃ i ≤ t,
      ‖unitProxStep grad ψ (x (nonMOIndex isMO i))‖ ^ 2 ≤
        (objGap f ψ (x 0) / (γ * ((t : ℝ) + 1))) *
          ((max LHat M_H) ^ 2 *
            (1 + (min LHat m)⁻¹ +
              Real.sqrt (1 - 2 * (max LHat M_H)⁻¹ + (min LHat m)⁻¹ ^ 2)) ^ 2 /
            (2 * (1 - η) * min LHat m))) ∧
    ∀ xBar : E, MapClusterPt xBar atTop (fun t ↦ x (nonMOIndex isMO t)) →
      (0 : E) ∈ compositeSubdiff grad ψ xBar := by
  set mTilde := min LHat m; set MTilde := max LHat M_H
  have hLHat_pos : 0 < LHat := hL.trans_le hLHat; have hmT : 0 < mTilde := lt_min hLHat_pos hm
  have hMT : 0 < MTilde := lt_of_lt_of_le hLHat_pos (le_max_left _ _)
  have h1η : 0 < 1 - η := by linarith
  set S := 1 + mTilde⁻¹ + Real.sqrt (1 - 2 * MTilde⁻¹ + mTilde⁻¹ ^ 2)
  have hS : 0 < S := by positivity
  set cG := (2 * mTilde) / (MTilde ^ 2 * S ^ 2); have hcG : 0 < cG := by positivity
  obtain ⟨hdom, hanti⟩ := twoStage_dom_and_antitone hψ hγ0 hη1 hisMO0 hMO hnonMO
  set k := nonMOIndex isMO; have hmono_k := nonMOIndex_strictMono hno_consec
  have hsum_le : ∀ n : ℕ, ∑ i ∈ Finset.range n, ‖unitProxStep grad ψ (x (k i))‖ ^ 2 ≤
      objGap f ψ (x 0) / (γ * (1 - η) * cG) := fun n ↦ by
    have hstep_i : ∀ i : ℕ, γ * (1 - η) * cG * ‖unitProxStep grad ψ (x (k i))‖ ^ 2 ≤
        objGap f ψ (x (k i)) - objGap f ψ (x (k (i + 1))) := fun i ↦ by
      have hdesc := twoStage_nonMO_step_objGap hψ hγ0 hno_consec hnonMO i
      have hmo_le := hanti (hmono_k (Nat.lt_succ_self i))
      have hG_le := unitProxStep_norm_sq_le_neg_quadApproxMinVal (grad := grad) hψ
        (hnonMO (k i) (nonMOIndex_isMO_false hno_consec i)).1 (hdom (k i))
      linarith [mul_le_mul_of_nonneg_left hG_le (mul_nonneg hγ0.le h1η.le)]
    refine (le_div_iff₀' (by positivity)).mpr ?_; rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.range n, γ * (1 - η) * cG * ‖unitProxStep grad ψ (x (k i))‖ ^ 2
        ≤ ∑ i ∈ Finset.range n, (objGap f ψ (x (k i)) - objGap f ψ (x (k (i + 1)))) :=
          Finset.sum_le_sum fun i _ ↦ hstep_i i
      _ = objGap f ψ (x (k 0)) - objGap f ψ (x (k n)) := by
          induction n with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      _ ≤ objGap f ψ (x 0) := by
          rw [show k 0 = 0 from nonMOIndex_zero hisMO0]
          linarith [objGap_nonneg hψ hΩ (hdom (k n))]
  have hsummable : Summable (fun i ↦ ‖unitProxStep grad ψ (x (k i))‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_le
  have hG_tendsto : Tendsto (fun t ↦ unitProxStep grad ψ (x (k t))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcomp : Tendsto (fun t ↦ Real.sqrt (‖unitProxStep grad ψ (x (k t))‖ ^ 2)) atTop (𝓝 0) := by
      rw [← Real.sqrt_zero]
      exact (Real.continuous_sqrt.tendsto 0).comp hsummable.tendsto_atTop_zero
    exact hcomp.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  have hmin_bd : ∀ t : ℕ, ∃ i ≤ t, ‖unitProxStep grad ψ (x (k i))‖ ^ 2 ≤
      (objGap f ψ (x 0) / (γ * ((t : ℝ) + 1))) *
        (MTilde ^ 2 * S ^ 2 / (2 * (1 - η) * mTilde)) := fun t ↦ by
    obtain ⟨i, hi_mem, hi_min⟩ := Finset.exists_min_image (Finset.range (t + 1))
      (fun j ↦ ‖unitProxStep grad ψ (x (k j))‖ ^ 2) ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
    refine ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem), ?_⟩
    have hcard : ((t : ℝ) + 1) * ‖unitProxStep grad ψ (x (k i))‖ ^ 2 ≤
        ∑ j ∈ Finset.range (t + 1), ‖unitProxStep grad ψ (x (k j))‖ ^ 2 := by
      calc ((t : ℝ) + 1) * ‖unitProxStep grad ψ (x (k i))‖ ^ 2
          = ∑ _ ∈ Finset.range (t + 1), ‖unitProxStep grad ψ (x (k i))‖ ^ 2 := by
            simp [Finset.sum_const, Nat.cast_add]
        _ ≤ _ := Finset.sum_le_sum fun j hj ↦ hi_min j hj
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hdiv := (le_div_iff₀' ht1).mpr (hcard.trans (hsum_le (t + 1)))
    have halg : objGap f ψ (x 0) / (γ * (1 - η) * cG) / ((t : ℝ) + 1) =
        (objGap f ψ (x 0) / (γ * ((t : ℝ) + 1))) *
          (MTilde ^ 2 * S ^ 2 / (2 * (1 - η) * mTilde)) := by
      dsimp only [cG]; field_simp [hγ0.ne', h1η.ne', hmT.ne', hMT.ne', hS.ne', ht1.ne']
    linarith
  have hstat : ∀ xBar : E, MapClusterPt xBar atTop (fun t ↦ x (k t)) →
      (0 : E) ∈ compositeSubdiff grad ψ xBar := fun xBar hcl ↦ by
    rw [zero_mem_compositeSubdiff_iff]
    set u : ℕ → E := fun t ↦ x (k t); set F : Filter ℕ := atTop ⊓ comap u (𝓝 xBar)
    have hF_neBot : F.NeBot := Filter.NeBot.of_map <| by
      rw [Filter.push_pull u atTop (𝓝 xBar), inf_comm]; exact hcl.neBot
    have hu_tend : Tendsto u F (𝓝 xBar) := tendsto_comap.mono_left inf_le_right
    have hg_tend : Tendsto (fun t ↦ unitProxStep grad ψ (u t)) F (𝓝 0) :=
      hG_tendsto.mono_left inf_le_left
    have hgrad_cont : Continuous grad :=
      (LipschitzWith.of_dist_le_mul (K := ⟨L, hL.le⟩) fun a b ↦ by
        change dist (grad a) (grad b) ≤ L * dist a b
        rw [dist_eq_norm, dist_eq_norm]; exact hf_smooth.lipschitz a b).continuous
    have hw_tend : Tendsto (fun t ↦ u t + unitProxStep grad ψ (u t)) F (𝓝 xBar) := by
      simpa using hu_tend.add hg_tend
    have hv_tend : Tendsto (fun t ↦ -(grad (u t) + unitProxStep grad ψ (u t))) F
        (𝓝 (-grad xBar)) := by
      simpa using ((hgrad_cont.tendsto xBar).comp hu_tend |>.add hg_tend).neg
    refine (MonotoneOperator.isMaximalMonotone_iff.mp hψ.isMaximalMonotone_subdifferential).2
      xBar (-grad xBar) fun z v hv ↦ ge_of_tendsto'
        ((hw_tend.sub tendsto_const_nhds).inner (hv_tend.sub tendsto_const_nhds)) fun t ↦ ?_
    have hspec : -(grad (u t) + unitProxStep grad ψ (u t)) ∈
        TauCeti.subdifferential (innerₗ E) ψ (u t + unitProxStep grad ψ (u t)) := by
      rw [unitProxStep_def]
      exact quadApproxMinimizer_spec (grad := grad) hψ MonotoneOperator.isMetricOperator_id (u t)
    exact hψ.isMaximalMonotone_subdifferential.isSetMonotone hspec hv
  exact ⟨hG_tendsto, hmin_bd, hstat⟩

/-- Global two-phase convergence rate and overall `O(t⁻¹)` complexity for convex `f` under a
bounded level-set distance `R₀` in the two-stage algorithm. -/
theorem thm_rate2_part2 (hΩ : (solutionSet f ψ).Nonempty) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f grad) (hL : 0 < L) (hLHat : L ≤ LHat)
    (hψ : IsGammaZero ψ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hisMO0 : isMO 0 = false) (hno_consec : ∀ s, isMO s = true → isMO (s + 1) = false)
    (hMO : ∀ s, isMO s = true →
      TauCeti.erealCompositeObj f ψ (x (s + 1)) ≤ TauCeti.erealCompositeObj f ψ (x s))
    (hnonMO : ∀ s, isMO s = false →
      MonotoneOperator.IsMetricOperator (H s) (min LHat m) (max LHat M_H) ∧
      SatisfiesMultiplicativeInexact grad ψ (H s) (x s) (p s) η ∧
      SatisfiesArmijo f ψ grad (H s) γ (x s) (p s) 1 ∧ x (s + 1) = x s + p s)
    (hR0_pos : 0 < R₀)
    (hR0 : ∀ z, ψ z ≠ ⊤ → TauCeti.compositeObj f ψ z ≤ TauCeti.compositeObj f ψ (x 0) →
      Metric.infDist z (solutionSet f ψ) ≤ R₀) :
    let k := nonMOIndex isMO; let MTilde := max LHat M_H
    (∀ t, MTilde * R₀ ^ 2 ≤ objGap f ψ (x (k t)) →
      objGap f ψ (x (k t + 1)) ≤ (1 - γ * (1 - η) / 2) * objGap f ψ (x (k t))) ∧
    (∃ t₀ : ℕ, objGap f ψ (x (k t₀)) < MTilde * R₀ ^ 2 ∧
      (∀ j < t₀, MTilde * R₀ ^ 2 ≤ objGap f ψ (x (k j))) ∧
      (∀ t ≥ t₀, objGap f ψ (x (k t)) ≤
        (2 * MTilde * R₀ ^ 2) / (γ * (1 - η) * ((t - t₀ : ℕ) : ℝ) + 2)) ∧
      (t₀ : ℝ) ≤ max 0 (1 + (2 / (γ * (1 - η))) *
        Real.log (objGap f ψ (x 0) / (MTilde * R₀ ^ 2)))) ∧
    ∃ C > 0, ∀ t ≥ 1, objGap f ψ (x t) ≤ C / (t : ℝ) := by
  classical
  set k := nonMOIndex isMO; set MTilde := max LHat M_H
  have hMT : 0 < MTilde := lt_of_lt_of_le (hL.trans_le hLHat) (le_max_left _ _)
  have h1η : 0 < 1 - η := by linarith
  set U := MTilde * R₀ ^ 2; have hU : 0 < U := by positivity
  obtain ⟨hdom, hanti⟩ := twoStage_dom_and_antitone hψ hγ0 hη1 hisMO0 hMO hnonMO
  have hmono_k := nonMOIndex_strictMono hno_consec
  have hk_step : ∀ t, objGap f ψ (x (k (t + 1))) ≤ objGap f ψ (x (k t + 1)) :=
    fun t ↦ hanti (hmono_k (Nat.lt_succ_self t))
  have himprove : ∀ t, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      objGap f ψ (x (k t + 1)) - objGap f ψ (x (k t)) ≤
        γ * (1 - η) * (-lam * objGap f ψ (x (k t)) + (lam ^ 2 / 2) * U) := fun t lam hlam ↦ by
    have hcomp_le : TauCeti.compositeObj f ψ (x (k t)) ≤ TauCeti.compositeObj f ψ (x 0) := by
      have h1 : objGap f ψ (x (k t)) ≤ objGap f ψ (x 0) := hanti (Nat.zero_le (k t))
      rw [objGap_apply, objGap_apply] at h1; linarith
    have hdist_le := hR0 (x (k t)) (hdom (k t)) hcomp_le
    have hQ := quadApproxMinVal_le_infDist_upper (grad := grad) hf_conv hf_smooth.hasFDerivAt
      hψ (hnonMO (k t) (nonMOIndex_isMO_false hno_consec t)).1 hΩ (hdom (k t)) hlam
    have hdist_sq : Metric.infDist (x (k t)) (solutionSet f ψ) ^ 2 ≤ R₀ ^ 2 := by
      nlinarith [Metric.infDist_nonneg (x := x (k t)) (s := solutionSet f ψ)]
    have hQ_U : quadApproxMinVal grad ψ (H (k t)) (x (k t)) ≤
        -lam * objGap f ψ (x (k t)) + (lam ^ 2 / 2) * U := by
      have := mul_le_mul_of_nonneg_left hdist_sq (show 0 ≤ (lam ^ 2 / 2) * MTilde by positivity)
      dsimp only [U]; linarith
    exact (twoStage_nonMO_step_objGap hψ hγ0 hno_consec hnonMO t).trans
      (mul_le_mul_of_nonneg_left hQ_U (mul_nonneg hγ0.le h1η.le))
  have hpart_a : ∀ t, U ≤ objGap f ψ (x (k t)) →
      objGap f ψ (x (k t + 1)) ≤ (1 - γ * (1 - η) / 2) * objGap f ψ (x (k t)) := fun t hge ↦ by
    have := himprove t 1 ⟨zero_le_one, le_rfl⟩; nlinarith [mul_nonneg hγ0.le h1η.le]
  set ρ := γ * (1 - η) / 2; have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by
    have := mul_le_mul hγ1.le (by linarith : 1 - η ≤ 1) h1η.le zero_le_one; dsimp only [ρ]; linarith
  have hex : ∃ t : ℕ, objGap f ψ (x (k t)) < U := by
    by_contra hall; push Not at hall
    have hlin : ∀ j ≥ 0, ρ * objGap f ψ (x (k j)) ≤
        objGap f ψ (x (k j)) - objGap f ψ (x (k (j + 1))) := fun j _ ↦ by
      have := (hk_step j).trans (hpart_a j (hall j)); linarith
    have htend : Tendsto (fun t ↦ (1 - ρ) ^ t * objGap f ψ (x (k 0))) atTop (𝓝 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - ρ) (by linarith)
      simpa using h0.mul_const (objGap f ψ (x (k 0)))
    obtain ⟨t, ht⟩ := (htend.eventually (Iio_mem_nhds hU)).exists
    have hle : objGap f ψ (x (k t)) ≤ (1 - ρ) ^ t * objGap f ψ (x (k 0)) := by
      simpa using Optimization.linear_descent_le_pow
        (fun j _ ↦ objGap_nonneg hψ hΩ (hdom (k j))) hlin (Nat.zero_le t)
    linarith [hall t]
  set t₀ := Nat.find hex
  have ht₀_lt : objGap f ψ (x (k t₀)) < U := Nat.find_spec hex
  have ht₀_min : ∀ j < t₀, U ≤ objGap f ψ (x (k j)) :=
    fun j hj ↦ le_of_not_gt (Nat.find_min hex hj)
  have hsublin : ∀ t ≥ t₀, objGap f ψ (x (k t)) ≤
      (2 * MTilde * R₀ ^ 2) / (γ * (1 - η) * ((t - t₀ : ℕ) : ℝ) + 2) := by
    set c := γ * (1 - η) / (2 * U); have hc : 0 < c := by positivity
    have hquad_step : ∀ j ≥ t₀, c * (objGap f ψ (x (k j))) ^ 2 ≤
        objGap f ψ (x (k j)) - objGap f ψ (x (k (j + 1))) := fun j hj ↦ by
      have hgap_nn := objGap_nonneg hψ hΩ (hdom (k j))
      have hgap_lt : objGap f ψ (x (k j)) < U := (hanti (hmono_k.monotone hj)).trans_lt ht₀_lt
      set lam := objGap f ψ (x (k j)) / U
      have h1 := (sub_le_sub_right (hk_step j) _).trans
        (himprove j lam ⟨div_nonneg hgap_nn hU.le, (div_le_one hU).mpr hgap_lt.le⟩)
      have halg : γ * (1 - η) * (-lam * objGap f ψ (x (k j)) + (lam ^ 2 / 2) * U) =
          -(c * (objGap f ψ (x (k j))) ^ 2) := by dsimp only [lam, c]; field_simp [hU.ne']; ring
      linarith
    intro t ht
    have hq := Optimization.quad_descent_le_anchored hc.le
      (fun j _ ↦ objGap_nonneg hψ hΩ (hdom (k j))) hquad_step ht
    set u := objGap f ψ (x (k t₀)); set n := ((t - t₀ : ℕ) : ℝ)
    have hu_nn : 0 ≤ u := objGap_nonneg hψ hΩ (hdom (k t₀))
    refine hq.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity),
      show 2 * MTilde * R₀ ^ 2 = 2 * U by dsimp only [U]; ring]
    have hcu : c * U = γ * (1 - η) / 2 := by dsimp only [c]; field_simp [hU.ne']
    nlinarith [show 2 * (c * u * n * U) = γ * (1 - η) * n * u by linear_combination 2 * u * n * hcu]
  have ht₀_bd : (t₀ : ℝ) ≤ max 0 (1 + (2 / (γ * (1 - η))) * Real.log (objGap f ψ (x 0) / U)) := by
    cases ht₀_eq : t₀ with
    | zero => simp
    | succ m =>
      have hpow_exp : ∀ j ≤ m,
          objGap f ψ (x (k j)) ≤ Real.exp (-ρ * (j : ℝ)) * objGap f ψ (x 0) := fun j ↦ by
        induction j with
        | zero => intro _; simp [show k 0 = 0 from nonMOIndex_zero hisMO0]
        | succ j ih =>
          intro hj
          have hstep_j := (hk_step j).trans (hpart_a j (ht₀_min j (by omega)))
          have hexp_le : 1 - ρ ≤ Real.exp (-ρ) := by linarith [Real.add_one_le_exp (-ρ)]
          exact hstep_j.trans <| (mul_le_mul_of_nonneg_right hexp_le
            (objGap_nonneg hψ hΩ (hdom (k j)))).trans <| (mul_le_mul_of_nonneg_left
              (ih (by omega)) (Real.exp_pos _).le).trans_eq <| by
                rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      have hm_ge := (ht₀_min m (by omega)).trans (hpow_exp m le_rfl)
      have hexp_pos : 0 < Real.exp (ρ * (m : ℝ)) := Real.exp_pos _
      have hexp_le_ratio : Real.exp (ρ * (m : ℝ)) ≤ objGap f ψ (x 0) / U := by
        rw [le_div_iff₀ hU]; have hmul := mul_le_mul_of_nonneg_left hm_ge hexp_pos.le
        have hcan : Real.exp (ρ * (m : ℝ)) * (Real.exp (-ρ * (m : ℝ)) * objGap f ψ (x 0)) =
            objGap f ψ (x 0) := by
          rw [← mul_assoc, ← Real.exp_add, show ρ * (m : ℝ) + -ρ * (m : ℝ) = 0 by ring,
            Real.exp_zero, one_mul]
        linarith
      have hlog := Real.log_le_log hexp_pos hexp_le_ratio; rw [Real.log_exp] at hlog
      have h1 := (le_div_iff₀' hρ0).mpr hlog
      have heq : Real.log (objGap f ψ (x 0) / U) / ρ =
          (2 / (γ * (1 - η))) * Real.log (objGap f ψ (x 0) / U) := by
        dsimp only [ρ]; field_simp [hγ0.ne', h1η.ne']
      refine le_trans ?_ (le_max_right 0 _); push_cast; linarith
  have hsummary : ∃ C > 0, ∀ t ≥ 1, objGap f ψ (x t) ≤ C / (t : ℝ) := by
    set c₁ := min (γ * (1 - η)) (2 / ((t₀ : ℝ) + 1))
    have hc₁ : 0 < c₁ := lt_min (by positivity) (by positivity)
    set A := max 1 (max ((t₀ : ℝ) * objGap f ψ (x 0)) (2 * U / c₁))
    have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsub_all : ∀ j : ℕ, objGap f ψ (x (k j)) ≤ A / ((j : ℝ) + 1) := fun j ↦ by
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      by_cases hlt : j < t₀
      · have hj_le : (j : ℝ) + 1 ≤ (t₀ : ℝ) := by exact_mod_cast hlt
        have h0_le := hanti (Nat.zero_le (k j))
        have hA_ge : (t₀ : ℝ) * objGap f ψ (x 0) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
        rw [le_div_iff₀ hj1]; nlinarith [objGap_nonneg hψ hΩ (hdom 0)]
      · push Not at hlt
        have hden_ge : c₁ * ((j : ℝ) + 1) ≤ γ * (1 - η) * ((j - t₀ : ℕ) : ℝ) + 2 := by
          rw [show (j : ℝ) + 1 = ((j - t₀ : ℕ) : ℝ) + ((t₀ : ℝ) + 1) by rw [Nat.cast_sub hlt]; ring,
            mul_add]
          have h1 := mul_le_mul_of_nonneg_right (min_le_left (γ * (1 - η)) (2 / ((t₀ : ℝ) + 1)))
            (Nat.cast_nonneg (j - t₀))
          have h2 : c₁ * ((t₀ : ℝ) + 1) ≤ 2 := by
            have := mul_le_mul_of_nonneg_right (min_le_right (γ * (1 - η)) (2 / ((t₀ : ℝ) + 1)))
              (show (0 : ℝ) ≤ (t₀ : ℝ) + 1 by positivity)
            rwa [div_mul_cancel₀ 2 (by positivity)] at this
          linarith
        refine (show objGap f ψ (x (k j)) ≤ 2 * U / (γ * (1 - η) * ((j - t₀ : ℕ) : ℝ) + 2) by
          simpa [U, mul_assoc] using hsublin j hlt).trans <|
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge).trans <| by
            rw [div_mul_eq_div_div]
            exact div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hj1.le
    refine ⟨2 * A, by positivity, fun t ht ↦ ?_⟩
    have hk_le := (nonMOIndex_le_two_mul hisMO0 hno_consec (t / 2)).trans (Nat.mul_div_le t 2)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have ht_le : (t : ℝ) ≤ 2 * (((t / 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (by omega : t ≤ 2 * (t / 2 + 1))
    exact (hanti hk_le).trans <| (hsub_all (t / 2)).trans <| by
      rw [div_le_div_iff₀ (by positivity) ht_pos]; nlinarith
  exact ⟨hpart_a, ⟨t₀, ht₀_lt, ht₀_min, hsublin, ht₀_bd⟩, hsummary⟩

/-- Sharp convergence rates along the non-MO subsequence of the two-stage algorithm across all
three sharpness regimes `θ ∈ (1/2, 1]`, `θ = 1/2`, and `θ ∈ [0, 1/2)`, with `M` and `‖H_t‖`
replaced by `max LHat M_H` and step size `1`. -/
theorem thm_rate2_part3 (hΩ : (solutionSet f ψ).Nonempty) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f grad) (hL : 0 < L) (hLHat : L ≤ LHat)
    (hψ : IsGammaZero ψ) (hγ0 : 0 < γ) (hη1 : η < 1)
    (hisMO0 : isMO 0 = false) (hno_consec : ∀ s, isMO s = true → isMO (s + 1) = false)
    (hMO : ∀ s, isMO s = true →
      TauCeti.erealCompositeObj f ψ (x (s + 1)) ≤ TauCeti.erealCompositeObj f ψ (x s))
    (hnonMO : ∀ s, isMO s = false →
      MonotoneOperator.IsMetricOperator (H s) (min LHat m) (max LHat M_H) ∧
      SatisfiesMultiplicativeInexact grad ψ (H s) (x s) (p s) η ∧
      SatisfiesArmijo f ψ grad (H s) γ (x s) (p s) 1 ∧ x (s + 1) = x s + p s)
    (hsharp : SatisfiesSharpness f ψ ζ ξ θ) (hx0 : x 0 ∈ levelSet f ψ ξ) :
    let k := nonMOIndex isMO; let MTilde := max LHat M_H
    (θ ∈ Set.Ioc (1 / 2 : ℝ) 1 →
      (∀ t, (ζ ^ 2 / MTilde) ^ (1 / (2 * θ - 1)) < objGap f ψ (x (k t)) →
        objGap f ψ (x (k t + 1)) ≤
          objGap f ψ (x (k t)) *
            (1 - (1 - η) * γ * ζ ^ 2 * ξ ^ (1 - 2 * θ) / (2 * MTilde))) ∧
      ∃ t₀ : ℕ, objGap f ψ (x (k t₀)) ≤ (ζ ^ 2 / MTilde) ^ (1 / (2 * θ - 1)) ∧
        (∀ j < t₀, (ζ ^ 2 / MTilde) ^ (1 / (2 * θ - 1)) < objGap f ψ (x (k j))) ∧
        ∀ t ≥ t₀,
          objGap f ψ (x (k t + 1)) ≤ objGap f ψ (x (k t)) * (1 - (1 - η) * γ / 2)) ∧
    (θ = 1 / 2 →
      (∀ t, objGap f ψ (x (k t + 1)) ≤ objGap f ψ (x (k t)) * (1 - (1 - η) * γ *
        (if ζ ^ 2 ≤ MTilde then ζ ^ 2 / (2 * MTilde) else 1 - MTilde / (2 * ζ ^ 2)))) ∧
      (∀ t, 0 < objGap f ψ (x (k t)) →
        objGap f ψ (x (k t + 1)) / objGap f ψ (x (k t)) ≤ 1 - (1 - η) * γ *
          (if ζ ^ 2 ≤ MTilde then ζ ^ 2 / (2 * MTilde) else 1 - MTilde / (2 * ζ ^ 2)))) ∧
    (θ ∈ Set.Ico (0 : ℝ) (1 / 2) →
      (∀ t, (ζ ^ 2 / MTilde) ^ (1 / (2 * θ - 1)) < objGap f ψ (x (k t)) →
        objGap f ψ (x (k t + 1)) ≤ objGap f ψ (x (k t)) * (1 - (1 - η) * γ / 2)) ∧
      ∃ t₀ : ℕ, objGap f ψ (x (k t₀)) ≤ (ζ ^ 2 / MTilde) ^ (1 / (2 * θ - 1)) ∧
        (∀ j < t₀, (ζ ^ 2 / MTilde) ^ (1 / (2 * θ - 1)) < objGap f ψ (x (k j))) ∧
        (∀ t ≥ t₀, objGap f ψ (x (k t)) ≤ objGap f ψ (x (k t₀)) *
          (1 + (1 - 2 * θ) * ((1 - η) * γ * ζ ^ 2 / (2 * MTilde)) *
            (objGap f ψ (x (k t₀))) ^ (1 - 2 * θ) * ((t - t₀ : ℕ) : ℝ)) ^
            (-(1 / (1 - 2 * θ)))) ∧
        ∀ t > t₀, objGap f ψ (x (k t)) ≤
          ((1 - 2 * θ) * ((1 - η) * γ * ζ ^ 2 / (2 * MTilde)) *
            ((t - t₀ : ℕ) : ℝ)) ^ (-(1 / (1 - 2 * θ)))) := by
  set k := nonMOIndex isMO; set MTilde := max LHat M_H
  have hMT : 0 < MTilde := lt_of_lt_of_le (hL.trans_le hLHat) (le_max_left _ _)
  have h1η : 0 < 1 - η := by linarith
  obtain ⟨hdom, hanti⟩ := twoStage_dom_and_antitone hψ hγ0 hη1 hisMO0 hMO hnonMO
  have hmono_k := nonMOIndex_strictMono hno_consec
  have hanti_sub : Antitone (fun t ↦ objGap f ψ (x (k t))) := fun _ _ hab ↦
    hanti (hmono_k.monotone hab)
  have hlev_sub : ∀ t, x (k t) ∈ levelSet f ψ ξ := fun t ↦
    mem_levelSet_iff.mpr ⟨hdom (k t), (hanti (Nat.zero_le (k t))).trans (mem_levelSet_iff.mp hx0).2⟩
  have hstep_sub : ∀ t, objGap f ψ (x (k (t + 1))) ≤ objGap f ψ (x (k t + 1)) :=
    fun t ↦ hanti (hmono_k (Nat.lt_succ_self t))
  have himprove : ∀ t, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      objGap f ψ (x (k t + 1)) - objGap f ψ (x (k t)) ≤ (1 : ℝ) * γ * (1 - η) *
        (-lam * objGap f ψ (x (k t)) +
          lam ^ 2 * MTilde * (objGap f ψ (x (k t))) ^ (2 * θ) / (2 * ζ ^ 2)) := fun t lam hlam ↦ by
    rw [one_mul]
    exact (twoStage_nonMO_step_objGap hψ hγ0 hno_consec hnonMO t).trans <| mul_le_mul_of_nonneg_left
      (quadApproxMinVal_le_sharpness hΩ hf_conv hf_smooth hψ
        (hnonMO (k t) (nonMOIndex_isMO_false hno_consec t)).1 hMT.le hsharp (hlev_sub t) hlam)
      (mul_nonneg hγ0.le h1η.le)
  refine ⟨fun hθ ↦ ?_, fun hθ ↦ ?_, fun hθ ↦ ?_⟩
  · simpa using abstract_rate_gt_half (satisfiesSharpness_iff.mp hsharp).1
      (satisfiesSharpness_iff.mp hsharp).2.1 hMT hγ0 hη1 zero_lt_one hθ
      (fun t ↦ objGap_nonneg hψ hΩ (hdom (k t))) hstep_sub hanti_sub
      (fun t ↦ (mem_levelSet_iff.mp (hlev_sub t)).2) (fun _ ↦ le_rfl) himprove
  · have himprove_half : ∀ t, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        objGap f ψ (x (k t + 1)) - objGap f ψ (x (k t)) ≤ (1 : ℝ) * γ * (1 - η) *
          (-lam * objGap f ψ (x (k t)) +
            lam ^ 2 * MTilde * objGap f ψ (x (k t)) / (2 * ζ ^ 2)) := fun t lam hlam ↦ by
      simpa [hθ, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using himprove t lam hlam
    simpa using abstract_rate_eq_half (satisfiesSharpness_iff.mp hsharp).1 hγ0 hη1
      (fun t ↦ objGap_nonneg hψ hΩ (hdom (k t))) (fun _ ↦ zero_le_one) (fun _ ↦ hMT.le)
      himprove_half
  · obtain ⟨hlin, t₀, ht₀_le, ht₀_min, hanch, huniv⟩ :=
      abstract_rate_lt_half (satisfiesSharpness_iff.mp hsharp).1 hMT hγ0 hη1 zero_lt_one hθ
        (fun t ↦ objGap_nonneg hψ hΩ (hdom (k t))) hstep_sub hanti_sub (fun _ ↦ le_rfl) himprove
    exact ⟨by simpa using hlin, t₀, ht₀_le, ht₀_min,
      fun t ht ↦ by simpa [Nat.card_Ico] using hanch t ht,
      fun t ht ↦ by simpa [Nat.card_Ico] using (huniv t ht).1⟩

end TwoStageGlobalConvergence

end Papers.arxiv_2012_02522
