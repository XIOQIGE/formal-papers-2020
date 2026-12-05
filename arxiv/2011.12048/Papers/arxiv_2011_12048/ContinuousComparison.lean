module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zuzana Došlá, Serena Matucci, and Pavel Řehák, "Decaying positive global solutions of second order
difference equations with mean curvature operator", arXiv:2011.12048 (v1),
https://arxiv.org/abs/2011.12048, DOI 10.14232/ejqtde.2020.1.72. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2011_12048.ContinuousPrincipal

import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Continuous Comparison: Solvability of the Kneser BVP with Mean Curvature Operator

This module completes the formalization of Section 5 (lines 829–895) of
Došlá–Matucci–Řehák (`arXiv:2011.12048`):

1. **Theorem 4 (citing Došlá–Marini–Matucci 2017 Theorem 3.1)**:
   `Papers.arxiv_2011_12048.exists_isContMeanCurvBVP` proves unconditionally from standard Lean
   axioms that under `(C₁)`, `(C₂)`, `(C₃)` (Eq. (27)), if $\alpha = \inf_{t \ge 1} a(t) A(t) > 1$
   and the linear majorant equation
   $$(a(t) z'(t))' + \frac{\alpha}{\sqrt{\alpha^2 - 1}} L\, b(t) z(t) = 0, \qquad t \ge 1,$$
   admits a positive nonincreasing principal solution $z_0$ on $[1, \infty)$, then the continuous
   Kneser BVP Eq. (P) has at least one solution $x$.
2. **Boundary remark ($a(t) = t^2$, line 892)**: `Papers.arxiv_2011_12048.contTailInt_sq` and
   `Papers.arxiv_2011_12048.contAlpha_sq` verify $A(t) = t^{-1}$ and $\alpha = 1$ for $a(t) = t^2$.
3. **Concrete non-vacuity witness**: `Papers.arxiv_2011_12048.exists_contMeanCurvBVP_witness`
   instantiates all hypotheses of Theorem 4 simultaneously on a genuinely nonlinear, strictly
   positive-potential example ($a(t) = t^{3/2}$, $\alpha = 2 > 1$, strictly positive $b(t) > 0$,
   nonlinear $F(u) = u^3$ with $L = 1$, and explicit principal solution
   $z_0(t) = t^{-1/2} - \frac{1}{4} t^{-3/2}$).

## Main declarations

- `Papers.arxiv_2011_12048.exists_isContMeanCurvBVP`: Theorem 4.
- `Papers.arxiv_2011_12048.contTailInt_sq`, `Papers.arxiv_2011_12048.contAlpha_sq`: $a(t) = t^2$
  gives $A(t) = t^{-1}$ and $\alpha = 1$ (line 892 remark).
- `Papers.arxiv_2011_12048.exists_contMeanCurvBVP_witness`: joint non-vacuity witness for Theorem 4.

## Source correspondence

- `main.tex`, Section 5 (lines 871–895):
  - Theorem 4: `Papers.arxiv_2011_12048.exists_isContMeanCurvBVP`.
  - Line 892 remark ($a(t) = t^2 \implies \alpha = 1$): `Papers.arxiv_2011_12048.contTailInt_sq`,
    `Papers.arxiv_2011_12048.contAlpha_sq`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped intervalIntegral

namespace Papers.arxiv_2011_12048

/-! ### 1. Contractive Modulus Helper and Fréchet Compact-Open Embedding -/

section FixedPointProof

/-- Mean-value Lipschitz bound `|√(1 + x²) - √(1 + y²)| ≤ (K / √(1 + K²)) * |x - y|` for
`|x|, |y| ≤ K`. -/
private lemma abs_sqrt_one_add_sq_sub_le {K x y : ℝ} (hK : 0 ≤ K) (hx : |x| ≤ K) (hy : |y| ≤ K) :
    |Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)| ≤ (K / Real.sqrt (1 + K ^ 2)) * |x - y| := by
  have hf_deriv : ∀ t ∈ Icc (-K) K,
      HasDerivAt (fun s ↦ Real.sqrt (1 + s ^ 2)) (t / Real.sqrt (1 + t ^ 2)) t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    exact (hd1.sqrt (by positivity)).congr_deriv (by field_simp)
  have hf_bound : ∀ t ∈ Icc (-K) K, ‖t / Real.sqrt (1 + t ^ 2)‖ ≤ K / Real.sqrt (1 + K ^ 2) := by
    intro t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))]
    have htabs : |t| ≤ K := abs_le.mpr ht
    have hsq : |t| ^ 2 * (1 + K ^ 2) ≤ K ^ 2 * (1 + t ^ 2) := by
      rw [sq_abs]; nlinarith [sq_le_sq.mpr (by rwa [abs_of_nonneg hK] : |t| ≤ |K|)]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK] at hrt
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ Real.sqrt (1 + s ^ 2)) (f' := fun s ↦ s / Real.sqrt (1 + s ^ 2))
      (s := Icc (-K) K) (C := K / Real.sqrt (1 + K ^ 2))
      (fun t ht ↦ (hf_deriv t ht).hasDerivWithinAt) hf_bound (convex_Icc (-K) K)
      (abs_le.mp hy) (abs_le.mp hx)

/-- Fiber `C_b([1, n + 2], ℝ) × C_b([1, n + 2], ℝ)` of the Fréchet product space modeling
`C¹([1, ∞), ℝ)`. -/
private abbrev JetFiber (n : ℕ) : Type :=
  BoundedContinuousFunction (Icc (1 : ℝ) ((n : ℝ) + 2)) ℝ ×
    BoundedContinuousFunction (Icc (1 : ℝ) ((n : ℝ) + 2)) ℝ

/-- The Fréchet space `Π n : ℕ, JetFiber n`. -/
private abbrev JetSpace : Type := ∀ n : ℕ, JetFiber n

/-- Clamp `τ : ℝ` into `[1, n + 2]`. -/
private noncomputable def clampIccN (n : ℕ) (τ : ℝ) : Icc (1 : ℝ) ((n : ℝ) + 2) :=
  ⟨max 1 (min τ ((n : ℝ) + 2)), le_max_left _ _,
    max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_right _ _)⟩

private lemma clampIccN_of_mem {n : ℕ} {τ : ℝ} (hτ : τ ∈ Icc (1 : ℝ) ((n : ℝ) + 2)) :
    clampIccN n τ = ⟨τ, hτ⟩ :=
  Subtype.ext (by dsimp [clampIccN]; rw [min_eq_left hτ.2, max_eq_right hτ.1])

private lemma continuous_clampIccN (n : ℕ) : Continuous (clampIccN n) :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

/-- Reconstruct `(u, u') : (ℝ → ℝ) × (ℝ → ℝ)` on `[1, ∞)` from `ξ : JetSpace`. -/
private noncomputable def jetEvalU (ξ : JetSpace) (t : ℝ) : ℝ :=
  if ht : 1 ≤ t then
    (ξ ⌊t⌋₊).1 ⟨t, ht, by linarith [Nat.lt_floor_add_one t]⟩
  else 1

private noncomputable def jetEvalD (ξ : JetSpace) (t : ℝ) : ℝ :=
  if ht : 1 ≤ t then
    (ξ ⌊t⌋₊).2 ⟨t, ht, by linarith [Nat.lt_floor_add_one t]⟩
  else 0

/-- Coherent elements of `JetSpace` agree across all interval indices `n` containing `t`. -/
private def IsCoherentJet (ξ : JetSpace) : Prop :=
  ∀ (m n : ℕ) (t : ℝ) (hm : t ∈ Icc (1 : ℝ) ((m : ℝ) + 2))
    (hn : t ∈ Icc (1 : ℝ) ((n : ℝ) + 2)),
    (ξ m).1 ⟨t, hm⟩ = (ξ n).1 ⟨t, hn⟩ ∧ (ξ m).2 ⟨t, hm⟩ = (ξ n).2 ⟨t, hn⟩

private lemma jetEval_eq_of_coherent {ξ : JetSpace} (hcoh : IsCoherentJet ξ)
    {n : ℕ} {t : ℝ} (ht : t ∈ Icc (1 : ℝ) ((n : ℝ) + 2)) :
    jetEvalU ξ t = (ξ n).1 ⟨t, ht⟩ ∧ jetEvalD ξ t = (ξ n).2 ⟨t, ht⟩ := by
  have ht1 : 1 ≤ t := ht.1
  have hmem_fl : t ∈ Icc (1 : ℝ) ((⌊t⌋₊ : ℝ) + 2) :=
    ⟨ht1, by linarith [Nat.lt_floor_add_one t]⟩
  obtain ⟨h1, h2⟩ := hcoh ⌊t⌋₊ n t hmem_fl ht
  simp [jetEvalU, jetEvalD, ht1, h1, h2]

private lemma continuousOn_jetEval_of_coherent {ξ : JetSpace} (hcoh : IsCoherentJet ξ) :
    ContinuousOn (jetEvalU ξ) (Ici (1 : ℝ)) ∧ ContinuousOn (jetEvalD ξ) (Ici (1 : ℝ)) := by
  constructor
  · intro t ht
    set n := ⌊t⌋₊
    have ht_lt : t < (n : ℝ) + 2 := by dsimp [n]; linarith [Nat.lt_floor_add_one t]
    have hnhds : Icc (1 : ℝ) ((n : ℝ) + 2) ∈ 𝓝[Ici 1] t :=
      mem_nhdsWithin.mpr ⟨Iio ((n : ℝ) + 2), isOpen_Iio, ht_lt, fun s ⟨hs₁, hs₂⟩ ↦ ⟨hs₂, hs₁.le⟩⟩
    have hcont_n : ContinuousOn (fun s ↦ (ξ n).1 (clampIccN n s)) (Icc (1 : ℝ) ((n : ℝ) + 2)) :=
      ((ξ n).1.continuous.comp (continuous_clampIccN n)).continuousOn
    have heq : ∀ s ∈ Icc (1 : ℝ) ((n : ℝ) + 2), jetEvalU ξ s = (ξ n).1 (clampIccN n s) :=
      fun s hs ↦ by rw [(jetEval_eq_of_coherent hcoh hs).1, clampIccN_of_mem hs]
    exact ((hcont_n t ⟨ht, ht_lt.le⟩).congr heq (heq t ⟨ht, ht_lt.le⟩)).mono_of_mem_nhdsWithin hnhds
  · intro t ht
    set n := ⌊t⌋₊
    have ht_lt : t < (n : ℝ) + 2 := by dsimp [n]; linarith [Nat.lt_floor_add_one t]
    have hnhds : Icc (1 : ℝ) ((n : ℝ) + 2) ∈ 𝓝[Ici 1] t :=
      mem_nhdsWithin.mpr ⟨Iio ((n : ℝ) + 2), isOpen_Iio, ht_lt, fun s ⟨hs₁, hs₂⟩ ↦ ⟨hs₂, hs₁.le⟩⟩
    have hcont_n : ContinuousOn (fun s ↦ (ξ n).2 (clampIccN n s)) (Icc (1 : ℝ) ((n : ℝ) + 2)) :=
      ((ξ n).2.continuous.comp (continuous_clampIccN n)).continuousOn
    have heq : ∀ s ∈ Icc (1 : ℝ) ((n : ℝ) + 2), jetEvalD ξ s = (ξ n).2 (clampIccN n s) :=
      fun s hs ↦ by rw [(jetEval_eq_of_coherent hcoh hs).2, clampIccN_of_mem hs]
    exact ((hcont_n t ⟨ht, ht_lt.le⟩).congr heq (heq t ⟨ht, ht_lt.le⟩)).mono_of_mem_nhdsWithin hnhds

/-- Pack a pair of continuous functions `(u, u')` on `[1, ∞)` into `JetSpace`. -/
private noncomputable def mkJet (u u' : ℝ → ℝ) (hu : ContinuousOn u (Ici (1 : ℝ)))
    (hu' : ContinuousOn u' (Ici (1 : ℝ))) : JetSpace := fun n ↦
  have hsub : Icc (1 : ℝ) ((n : ℝ) + 2) ⊆ Ici 1 := Icc_subset_Ici_self
  have : CompactSpace (Icc (1 : ℝ) ((n : ℝ) + 2)) := isCompact_iff_compactSpace.mp isCompact_Icc
  (BoundedContinuousFunction.mkOfCompact ⟨fun t ↦ u t.1,
      (hu.mono hsub).comp_continuous continuous_subtype_val fun t ↦ t.2⟩,
   BoundedContinuousFunction.mkOfCompact ⟨fun t ↦ u' t.1,
      (hu'.mono hsub).comp_continuous continuous_subtype_val fun t ↦ t.2⟩)

private lemma isCoherentJet_mkJet {u u' : ℝ → ℝ} (hu : ContinuousOn u (Ici (1 : ℝ)))
    (hu' : ContinuousOn u' (Ici (1 : ℝ))) : IsCoherentJet (mkJet u u' hu hu') :=
  fun _ _ _ _ _ ↦ ⟨rfl, rfl⟩

/-- Continuity of the integral functional `g ↦ ∫ τ in s..t, g (clampIccN n τ)` on
`BoundedContinuousFunction (Icc 1 (n + 2)) ℝ`. -/
private lemma continuous_intervalIntegral_clamp (n : ℕ) (s t : Icc (1 : ℝ) ((n : ℝ) + 2)) :
    Continuous (fun g : BoundedContinuousFunction (Icc (1 : ℝ) ((n : ℝ) + 2)) ℝ ↦
      ∫ τ in s.1..t.1, g (clampIccN n τ)) := by
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  set L := |t.1 - s.1| + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL_pos, fun g hg ↦ ?_⟩
  rw [dist_eq_norm] at hg
  rw [Real.dist_eq]
  have hi_g : IntervalIntegrable (fun τ ↦ g (clampIccN n τ)) volume s.1 t.1 :=
    (g.continuous.comp (continuous_clampIccN n)).intervalIntegrable _ _
  have hi_g₀ : IntervalIntegrable (fun τ ↦ g₀ (clampIccN n τ)) volume s.1 t.1 :=
    (g₀.continuous.comp (continuous_clampIccN n)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hi_g hi_g₀]
  have hbd : ∀ τ ∈ uIoc s.1 t.1, ‖g (clampIccN n τ) - g₀ (clampIccN n τ)‖ ≤ ‖g - g₀‖ :=
    fun τ _ ↦ BoundedContinuousFunction.norm_coe_le_norm (g - g₀) (clampIccN n τ)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs] at hle
  calc |∫ τ in s.1..t.1, (g (clampIccN n τ) - g₀ (clampIccN n τ))|
      ≤ ‖g - g₀‖ * |t.1 - s.1| := hle
    _ ≤ ‖g - g₀‖ * L := mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) (norm_nonneg _)
    _ < (ε / L) * L := mul_lt_mul_of_pos_right hg hL_pos
    _ = ε := div_mul_cancel₀ ε hL_pos.ne'

/-! ### 2. Proof of Theorem 4 (`exists_isContMeanCurvBVP`) -/

/-- **Theorem 4 (citing Došlá–Marini–Matucci 2017 Theorem 3.1).**
Let `(C₁)`, `(C₂)`, `(C₃)` hold, `L = sup_{u ∈ (0, 1]} F(u) / u`, `A(t) = ∫_t^∞ (1 / a(s)) ds`,
and `α = inf_{t ≥ 1} a(t) A(t) > 1`. If the linear equation
`(a(t) z'(t))' + (α / √(α² - 1)) L b(t) z(t) = 0` on `[1, ∞)` admits a principal solution `z₀`
that is positive and nonincreasing on `[1, ∞)`, then the continuous Kneser BVP Eq. (P) has at
least one solution. -/
theorem exists_isContMeanCurvBVP {a b F : ℝ → ℝ}
    (ha : IsContAdmissibleA a) (hb : IsContAdmissibleB a b) (hF : IsContAdmissibleF F)
    (hα : 1 < contAlpha a)
    {z₀ : ℝ → ℝ}
    (hz₀_princ : IsPrincipalSol a
      (fun t ↦ (contAlpha a / Real.sqrt (contAlpha a ^ 2 - 1)) * contSupRatio F * b t) z₀)
    (hz₀_pos : ∀ t ≥ (1 : ℝ), 0 < z₀ t)
    (hz₀_anti : AntitoneOn z₀ (Ici (1 : ℝ))) :
    ∃ x : ℝ → ℝ, IsContMeanCurvBVP a b F x := by
  obtain ⟨ha_cont, ha_pos, ha_int⟩ := isContAdmissibleA_iff.mp ha
  obtain ⟨hb_cont, hb_nn, hb_int⟩ := isContAdmissibleB_iff.mp hb
  obtain ⟨hF_cont, _, _⟩ := isContAdmissibleF_iff.mp hF
  set α := contAlpha a
  set L := contSupRatio F
  have hL_pos : 0 < L := contSupRatio_pos hF
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα2_pos : 0 < α ^ 2 - 1 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (α ^ 2 - 1) := Real.sqrt_pos.mpr hα2_pos
  set K := (Real.sqrt (α ^ 2 - 1))⁻¹
  have hK_pos : 0 < K := inv_pos.mpr hsqrt_pos
  set γ := α / Real.sqrt (α ^ 2 - 1)
  have hγ_gt1 : 1 < γ := by
    rw [lt_div_iff₀ hsqrt_pos, one_mul]
    exact (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq (Real.sqrt_sq hα_pos.le)
  have hγ_ge1 : 1 ≤ γ := hγ_gt1.le
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ_gt1
  have hsqrt_K : Real.sqrt (1 + K ^ 2) = γ := by
    have h1 : 1 + K ^ 2 = α ^ 2 / (α ^ 2 - 1) := by
      dsimp [K]; rw [inv_pow, Real.sq_sqrt hα2_pos.le]
      field_simp [hα2_pos.ne']; ring
    rw [h1, Real.sqrt_div (sq_nonneg α), Real.sqrt_sq hα_pos.le]
  have hK_div_γ : K / Real.sqrt (1 + K ^ 2) = α⁻¹ := by
    rw [hsqrt_K]; dsimp [K, γ]; field_simp [hsqrt_pos.ne', hα_pos.ne']
  have hα_mul_K : α⁻¹ * γ = K := by
    dsimp [K, γ]; field_simp [hα_pos.ne', hsqrt_pos.ne']
  -- Step 1: Normalize `z₀` to `zN(t) = z₀(t) / z₀(1)` solving `((a/γ) zN')' + L b zN = 0`.
  let qMaj : ℝ → ℝ := fun t ↦ γ * L * b t
  have hqMaj_cont : ContinuousOn qMaj (Ici (1 : ℝ)) := hb_cont.const_mul (γ * L)
  obtain ⟨hz₀_sol, _, _⟩ := isPrincipalSol_iff.mp hz₀_princ
  have hz₀_not_int : ¬ IntegrableOn (fun t ↦ (a t * z₀ t ^ 2)⁻¹) (Ici (1 : ℝ)) :=
    (isPrincipalSol_iff_not_integrableOn ha_cont ha_pos hqMaj_cont hz₀_sol le_rfl
      fun t ht ↦ (hz₀_pos t ht).ne').mp hz₀_princ
  obtain ⟨z₀₁_raw, hz₀_raw⟩ := (isContLinearODESol_iff_sturm ha_pos).mp hz₀_sol
  let zN : ℝ → ℝ := fun t ↦ (z₀ 1)⁻¹ * z₀ t
  let zN₁ : ℝ → ℝ := fun t ↦ ((z₀ 1)⁻¹ / γ) * z₀₁_raw t
  have hz₀1_pos : 0 < z₀ 1 := hz₀_pos 1 le_rfl
  have hzN_init : zN 1 = 1 := inv_mul_cancel₀ hz₀1_pos.ne'
  have hzN_pos : ∀ t ≥ (1 : ℝ), 0 < zN t := fun t ht ↦
    mul_pos (inv_pos.mpr hz₀1_pos) (hz₀_pos t ht)
  have hzN_anti : AntitoneOn zN (Ici (1 : ℝ)) := fun s hs t ht hst ↦
    mul_le_mul_of_nonneg_left (hz₀_anti hs ht hst) (inv_nonneg.mpr hz₀1_pos.le)
  have hzN_le1 : ∀ t ≥ (1 : ℝ), zN t ≤ 1 := fun t ht ↦ by
    rw [← hzN_init]; exact hzN_anti le_rfl ht ht
  have hzN_sl : ODE.IsSturmLiouvilleSolOn (fun t ↦ a t / γ) (fun t ↦ L * b t) zN zN₁ (Ici 1) := by
    rw [ODE.isSturmLiouvilleSolOn_iff]
    intro t ht
    refine ⟨div_pos (ha_pos t ht) hγ_pos, ?_, ?_⟩
    · refine ((hz₀_raw.hasDerivWithinAt_left ht).const_mul (z₀ 1)⁻¹).congr_deriv ?_
      dsimp [zN₁]; field_simp [(ha_pos t ht).ne', hγ_pos.ne']
    · refine ((hz₀_raw.hasDerivWithinAt_right ht).const_mul ((z₀ 1)⁻¹ / γ)).congr_deriv ?_
      dsimp [zN, qMaj]; field_simp [hγ_pos.ne']
  have hzN₁_np : ∀ t ≥ (1 : ℝ), zN₁ t ≤ 0 := fun t ht ↦ by
    have hd := hzN_sl.hasDerivWithinAt_left ht
    have hslope_np : ∀ᶠ s in 𝓝[Ioi t] t, slope zN t s ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hzN_anti ht (ht.trans hs.le) hs.le)) (sub_nonneg.mpr hs.le)
    have hneBot : (𝓝[Ioi t] t).NeBot := nhdsGT_neBot t
    have hsub_oi : Ioi t ⊆ Ici 1 := fun s (hs : t < s) ↦ ht.trans hs.le
    have hlim_slope := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp (hd.mono hsub_oi)
    have hderiv_np : zN₁ t / (a t / γ) ≤ 0 := le_of_tendsto hlim_slope hslope_np
    have hRp : 0 < a t / γ := div_pos (ha_pos t ht) hγ_pos
    have hmul := mul_le_mul_of_nonneg_right hderiv_np hRp.le
    rwa [div_mul_cancel₀ _ hRp.ne', zero_mul] at hmul
  have hzN_not_int : ¬ IntegrableOn (fun t ↦ (a t * zN t ^ 2)⁻¹) (Ici (1 : ℝ)) := by
    intro hint
    have hmul : IntegrableOn (fun t ↦ (z₀ 1)⁻¹ ^ 2 * (a t * zN t ^ 2)⁻¹) (Ici 1) :=
      hint.const_mul ((z₀ 1)⁻¹ ^ 2)
    refine hz₀_not_int (hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ici)
    dsimp [zN]; field_simp [hz₀1_pos.ne']
  have hzN_lim : Tendsto zN atTop (𝓝 0) :=
    tendsto_zero_of_not_integrableOn ha hzN_sl.continuousOn_left hzN_pos hzN_anti hzN_not_int
  -- Step 2: Choose `T₀ ≥ 1` so that `γ * L * ∫_{T₀}^∞ b(τ) A(τ) dτ ≤ 1 / 2`.
  obtain ⟨T₀, hT₀, hsmall⟩ : ∃ T₀ ≥ (1 : ℝ),
      γ * L * ∫ τ in Ici T₀, b τ * contTailInt a τ ≤ 1 / 2 := by
    have htend : Tendsto (fun T ↦ γ * L * ∫ τ in Ici T, b τ * contTailInt a τ) atTop (𝓝 0) := by
      simpa using (tendsto_integral_Ici_zero (f := fun τ ↦ b τ * contTailInt a τ)
        tendsto_id).const_mul (γ * L)
    obtain ⟨T₁, hT₁⟩ :=
      (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
    exact ⟨max 1 T₁, le_max_left _ _, (hT₁ (max 1 T₁) (le_max_right _ _)).le⟩
  -- Step 3: Define the modulus `ψ(t, s)` and contraction factor `C_α = γ / (1 - α⁻²)`.
  let ψ : ℝ → ℝ → ℝ := fun t s ↦
    (L * |∫ τ in s..t, b τ| + α⁻¹ * |a t - a s|) / min (a t) (a s)
  set Cα := γ / (1 - α⁻¹ ^ 2)
  have h1_sub_inv : 0 < 1 - α⁻¹ ^ 2 := by
    have : α⁻¹ ^ 2 < 1 := by rw [inv_pow, inv_lt_one_iff₀]; right; nlinarith
    linarith
  have hCα_pos : 0 < Cα := div_pos hγ_pos h1_sub_inv
  have hCα_eq : γ + α⁻¹ ^ 2 * Cα = Cα := by dsimp [Cα]; field_simp [h1_sub_inv.ne']; ring
  have hγ_le_Cα : γ ≤ Cα := le_div_self hγ_pos.le h1_sub_inv (by linarith [sq_nonneg α⁻¹])
  let loBound : ℝ → ℝ := fun t ↦ (contTailInt a t / contTailInt a 1) ^ γ
  let hiBound : ℝ → ℝ := fun t ↦ zN t ^ γ⁻¹
  have hhiBound_le1 : ∀ t ≥ (1 : ℝ), hiBound t ≤ 1 := fun t ht ↦
    Real.rpow_le_one (hzN_pos t ht).le (hzN_le1 t ht) (inv_nonneg.mpr hγ_pos.le)
  have hloBound_pos : ∀ t ≥ (1 : ℝ), 0 < loBound t := fun t ht ↦
    Real.rpow_pos_of_pos (div_pos (contTailInt_pos ha ht) (contTailInt_pos ha le_rfl)) γ
  -- Define the nonempty compact convex subset `Ω ⊆ JetSpace`:
  let Ω : Set JetSpace := {ξ : JetSpace |
    IsCoherentJet ξ ∧
    (ξ 0).1 ⟨1, le_rfl, by norm_num⟩ = 1 ∧
    (∀ (n : ℕ) (t : Icc (1 : ℝ) ((n : ℝ) + 2)),
      loBound t.1 ≤ (ξ n).1 t ∧ (ξ n).1 t ≤ hiBound t.1) ∧
    (∀ (n : ℕ) (t : Icc (1 : ℝ) ((n : ℝ) + 2)),
      -K ≤ (ξ n).2 t ∧ (ξ n).2 t ≤ 0) ∧
    (∀ (n : ℕ) (t s : Icc (1 : ℝ) ((n : ℝ) + 2)),
      (ξ n).1 t - (ξ n).1 s = ∫ τ in s.1..t.1, (ξ n).2 (clampIccN n τ)) ∧
    (∀ (n : ℕ) (t s : Icc (1 : ℝ) ((n : ℝ) + 2)),
      |(ξ n).2 t - (ξ n).2 s| ≤ Cα * ψ t.1 s.1)}
  -- Step 4: Verify key estimates for any `(y, y₁)` solving `(r y')' + p y = 0` with `r = a / ρ`
  -- (`1 ≤ ρ ≤ γ`, `|ρ(t) - ρ(s)| ≤ α⁻¹ |u'(t) - u'(s)|`), so we can reuse it both to show
  -- `zN ∈ Ω` (nonemptiness) and `T(Ω) ⊆ Ω`!
  have hkey_deriv_est : ∀ {r p y y₁ : ℝ → ℝ}
      (hr_le : ∀ t ≥ (1 : ℝ), r t ≤ a t) (hp_nn : ∀ t ≥ (1 : ℝ), 0 ≤ p t)
      (hp_hi : ∀ t ≥ (1 : ℝ), p t ≤ L * b t) (hp_cont : ContinuousOn p (Ici 1))
      (hy : ODE.IsSturmLiouvilleSolOn r p y y₁ (Ici 1)) (hy_init : y 1 = 1)
      (hy_pos : ∀ t ≥ (1 : ℝ), 0 < y t) (hy₁_np : ∀ t ≥ (1 : ℝ), y₁ t ≤ 0)
      (hy_lim : Tendsto y atTop (𝓝 0)),
      (∀ t ≥ (1 : ℝ), |y₁ t / a t| ≤ α⁻¹) ∧
      (∀ t ≥ (1 : ℝ), ∀ s ≥ (1 : ℝ), |y₁ t / a t - y₁ s / a s| ≤ ψ t s) := by
    intro r p y y₁ hr_le hp_nn hp_hi hp_cont hy hy_init hy_pos hy₁_np hy_lim
    have hy_anti : AntitoneOn y (Ici (1 : ℝ)) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1) hy.continuousOn_left
        (fun t ht ↦ (hy.hasDerivWithinAt_left (interior_subset ht)).mono interior_subset)
        (fun t ht ↦ div_nonpos_of_nonpos_of_nonneg (hy₁_np t (interior_subset ht))
          (hy.pos_weight (interior_subset ht)).le)
    have hbd1 : ∀ t ≥ (1 : ℝ), |y₁ t / a t| ≤ α⁻¹ := fun t ht ↦ by
      have hneg := neg_le_quasiDeriv_mul_contTailInt ha hr_le hp_nn hy hy_pos hy₁_np hy_lim ht
      have hat : 0 < a t := ha_pos t ht
      have hAt : 0 < contTailInt a t := contTailInt_pos ha ht
      have hyt_le1 : y t ≤ 1 := by rw [← hy_init]; exact hy_anti le_rfl ht ht
      have hα_le : α ≤ a t * contTailInt a t := contAlpha_le ha ht
      rw [abs_div, abs_of_nonpos (hy₁_np t ht), abs_of_pos hat, div_le_iff₀ hat]
      have h1 : -y₁ t * contTailInt a t ≤ 1 := by linarith
      have h2 : (-y₁ t) * α ≤ (-y₁ t) * (a t * contTailInt a t) :=
        mul_le_mul_of_nonneg_left hα_le (neg_nonneg.mpr (hy₁_np t ht))
      have h3 : (-y₁ t) * α ≤ a t := by
        have := mul_le_mul_of_nonneg_left h1 hat.le
        linarith
      rwa [mul_comm (-y₁ t) α, ← le_inv_mul_iff₀ hα_pos] at h3
    refine ⟨hbd1, ?_⟩
    have hdiff_one : ∀ t ≥ (1 : ℝ), ∀ s ≥ (1 : ℝ),
        |y₁ t / a t - y₁ s / a s| ≤ (L * |∫ τ in s..t, b τ| + α⁻¹ * |a t - a s|) / a t := by
      intro t ht s hs
      have hat : 0 < a t := ha_pos t ht
      have has : 0 < a s := ha_pos s hs
      have hid : y₁ t / a t - y₁ s / a s =
          ((y₁ t - y₁ s) + (y₁ s / a s) * (a s - a t)) / a t := by
        field_simp [hat.ne', has.ne']; ring
      rw [hid, abs_div, abs_of_pos hat, div_le_div_iff_of_pos_right hat]
      -- Compute `y₁ t - y₁ s = -∫ τ in s..t, p τ * y τ`
      have hpy_cont : ContinuousOn (fun τ ↦ -(p τ * y τ)) (Ici 1) :=
        (hp_cont.mul hy.continuousOn_left).neg
      have hftc : y₁ t - y₁ s = ∫ τ in s..t, -(p τ * y τ) := by
        rcases le_total s t with hst | hts
        · have hsub : Icc s t ⊆ Ici 1 := fun τ hτ ↦ hs.trans hτ.1
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
            (hy.continuousOn_right.mono hsub)
            (fun τ hτ ↦ (hy.hasDerivWithinAt_right (hs.trans hτ.1.le)).hasDerivAt
              (Ici_mem_nhds (hs.trans_lt hτ.1)))
            ((hpy_cont.mono hsub).intervalIntegrable_of_Icc hst)).symm
        · have hsub : Icc t s ⊆ Ici 1 := fun τ hτ ↦ ht.trans hτ.1
          have heq := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hts
            (hy.continuousOn_right.mono hsub)
            (fun τ hτ ↦ (hy.hasDerivWithinAt_right (ht.trans hτ.1.le)).hasDerivAt
              (Ici_mem_nhds (ht.trans_lt hτ.1)))
            ((hpy_cont.mono hsub).intervalIntegrable_of_Icc hts)).symm
          rw [intervalIntegral.integral_symm]; linarith
      have hy1_diff : |y₁ t - y₁ s| ≤ L * |∫ τ in s..t, b τ| := by
        rw [hftc, intervalIntegral.integral_neg, abs_neg]
        rcases le_total s t with hst | hts
        · have hsub : Icc s t ⊆ Ici 1 := fun τ hτ ↦ hs.trans hτ.1
          have hi1 : IntervalIntegrable (fun τ ↦ p τ * y τ) volume s t :=
            ((hp_cont.mul hy.continuousOn_left).mono hsub).intervalIntegrable_of_Icc hst
          have hi2 : IntervalIntegrable (fun τ ↦ L * b τ) volume s t :=
            ((hb_cont.const_mul L).mono hsub).intervalIntegrable_of_Icc hst
          have hnn1 : 0 ≤ ∫ τ in s..t, p τ * y τ := intervalIntegral.integral_nonneg hst
            fun τ hτ ↦ mul_nonneg (hp_nn τ (hsub hτ)) (hy_pos τ (hsub hτ)).le
          have hnn2 : 0 ≤ ∫ τ in s..t, b τ := intervalIntegral.integral_nonneg hst
            fun τ hτ ↦ hb_nn τ (hsub hτ)
          rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on hst hi1 hi2 fun τ hτ ↦ by
            have hyt_le1 : y τ ≤ 1 := by rw [← hy_init]; exact hy_anti le_rfl (hsub hτ) (hsub hτ)
            calc p τ * y τ ≤ p τ * 1 := mul_le_mul_of_nonneg_left hyt_le1 (hp_nn τ (hsub hτ))
              _ ≤ L * b τ := by rw [mul_one]; exact hp_hi τ (hsub hτ)
        · rw [intervalIntegral.integral_symm t s, abs_neg,
            intervalIntegral.integral_symm (f := b) t s, abs_neg]
          have hsub : Icc t s ⊆ Ici 1 := fun τ hτ ↦ ht.trans hτ.1
          have hi1 : IntervalIntegrable (fun τ ↦ p τ * y τ) volume t s :=
            ((hp_cont.mul hy.continuousOn_left).mono hsub).intervalIntegrable_of_Icc hts
          have hi2 : IntervalIntegrable (fun τ ↦ L * b τ) volume t s :=
            ((hb_cont.const_mul L).mono hsub).intervalIntegrable_of_Icc hts
          have hnn1 : 0 ≤ ∫ τ in t..s, p τ * y τ := intervalIntegral.integral_nonneg hts
            fun τ hτ ↦ mul_nonneg (hp_nn τ (hsub hτ)) (hy_pos τ (hsub hτ)).le
          have hnn2 : 0 ≤ ∫ τ in t..s, b τ := intervalIntegral.integral_nonneg hts
            fun τ hτ ↦ hb_nn τ (hsub hτ)
          rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on hts hi1 hi2 fun τ hτ ↦ by
            have hyt_le1 : y τ ≤ 1 := by rw [← hy_init]; exact hy_anti le_rfl (hsub hτ) (hsub hτ)
            calc p τ * y τ ≤ p τ * 1 := mul_le_mul_of_nonneg_left hyt_le1 (hp_nn τ (hsub hτ))
              _ ≤ L * b τ := by rw [mul_one]; exact hp_hi τ (hsub hτ)
      calc |(y₁ t - y₁ s) + (y₁ s / a s) * (a s - a t)|
          ≤ |y₁ t - y₁ s| + |(y₁ s / a s) * (a s - a t)| := abs_add_le _ _
        _ ≤ L * |∫ τ in s..t, b τ| + α⁻¹ * |a t - a s| := by
            rw [abs_mul, abs_sub_comm (a s) (a t)]
            exact add_le_add hy1_diff (mul_le_mul_of_nonneg_right (hbd1 s hs) (abs_nonneg _))
    intro t ht s hs
    rcases le_total (a t) (a s) with hle | hle
    · dsimp [ψ]; rw [min_eq_left hle]; exact hdiff_one t ht s hs
    · dsimp [ψ]; rw [min_eq_right hle, abs_sub_comm]
      have hsym := hdiff_one s hs t ht
      rwa [intervalIntegral.integral_symm, abs_neg, abs_sub_comm (a s) (a t)] at hsym
  -- Step 5: Show `Ω` is nonempty (`mkJet zN zN' ∈ Ω`)!
  have hΩ_ne : Ω.Nonempty := by
    let zN' : ℝ → ℝ := fun t ↦ zN₁ t / (a t / γ)
    have hzN'_cont : ContinuousOn zN' (Ici 1) :=
      hzN_sl.continuousOn_right.div (ha_cont.div_const γ)
        fun t ht ↦ (div_pos (ha_pos t ht) hγ_pos).ne'
    obtain ⟨hzN_bd1, hzN_diff⟩ := hkey_deriv_est
      (fun t ht ↦ div_le_self (ha_pos t ht).le hγ_ge1)
      (fun t ht ↦ mul_nonneg hL_pos.le (hb_nn t ht)) (fun _ _ ↦ le_rfl)
      (hb_cont.const_mul L) hzN_sl hzN_init hzN_pos hzN₁_np hzN_lim
    -- Also `zN` is the normalized principal solution of `((a/γ) z')' + L b z = 0`, so it satisfies
    -- `loBound ≤ zN ≤ hiBound`!
    obtain ⟨y0, y0₁, hy0, hy0_init, hy0_pos, _, hy0_not_int, _, _, hy0_two⟩ :=
      exists_normalized_principal_sol ha hb hγ_ge1 hL_pos hT₀ hsmall hzN_sl hzN_init hzN_pos
        hzN₁_np (ha_cont.div_const γ) (fun _ _ ↦ le_rfl)
        (fun t ht ↦ div_le_self (ha_pos t ht).le hγ_ge1) (hb_cont.const_mul L)
        (fun t ht ↦ mul_nonneg hL_pos.le (hb_nn t ht)) (fun _ _ ↦ le_rfl)
    have hzN_not_int_div : ¬ IntegrableOn (fun t ↦ ((a t / γ) * zN t ^ 2)⁻¹) (Ici 1) := by
      intro hint
      have hmul : IntegrableOn (fun t ↦ γ⁻¹ * ((a t / γ) * zN t ^ 2)⁻¹) (Ici 1) :=
        hint.const_mul γ⁻¹
      refine hzN_not_int (hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ici)
      field_simp [hγ_pos.ne']
    have hzN_eq_y0 : ∀ t ≥ (1 : ℝ), zN t = y0 t := fun t ht ↦
      (eq_of_normalized_principal_sol (ha_cont.div_const γ) (hb_cont.const_mul L) hzN_sl hy0
        hzN_init hy0_init hzN_pos hy0_pos hzN_not_int_div hy0_not_int t ht).1
    refine ⟨mkJet zN zN' hzN_sl.continuousOn_left hzN'_cont,
      isCoherentJet_mkJet _ _, hzN_init, ?_, ?_, ?_, ?_⟩
    · intro n t
      rw [show (mkJet zN zN' hzN_sl.continuousOn_left hzN'_cont n).1 t = zN t.1 from rfl,
        hzN_eq_y0 t.1 t.2.1]
      exact hy0_two t.1 t.2.1
    · intro n t
      change -K ≤ zN' t.1 ∧ zN' t.1 ≤ 0
      have hnp : zN' t.1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hzN₁_np t.1 t.2.1)
        (div_pos (ha_pos t.1 t.2.1) hγ_pos).le
      have habs : |zN' t.1| ≤ K := by
        have heq : zN' t.1 = (zN₁ t.1 / a t.1) * γ := by dsimp [zN']; field_simp [hγ_pos.ne']
        rw [heq, abs_mul, abs_of_pos hγ_pos, ← hα_mul_K]
        exact mul_le_mul_of_nonneg_right (hzN_bd1 t.1 t.2.1) hγ_pos.le
      exact ⟨(abs_le.mp habs).1, hnp⟩
    · intro n t s
      change zN t.1 - zN s.1 = ∫ τ in s.1..t.1, zN' (clampIccN n τ).1
      have hcongr : ∫ τ in s.1..t.1, zN' (clampIccN n τ).1 = ∫ τ in s.1..t.1, zN' τ :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [clampIccN_of_mem (ordConnected_Icc.uIcc_subset s.2 t.2 hτ)]
      rw [hcongr]
      rcases le_total s.1 t.1 with hst | hts
      · have hsub : Icc s.1 t.1 ⊆ Ici 1 := fun τ hτ ↦ s.2.1.trans hτ.1
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
          (hzN_sl.continuousOn_left.mono hsub)
          (fun τ hτ ↦ (hzN_sl.hasDerivWithinAt_left (s.2.1.trans hτ.1.le)).hasDerivAt
            (Ici_mem_nhds (s.2.1.trans_lt hτ.1)))
          ((hzN'_cont.mono hsub).intervalIntegrable_of_Icc hst)).symm
      · have hsub : Icc t.1 s.1 ⊆ Ici 1 := fun τ hτ ↦ t.2.1.trans hτ.1
        have heq := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hts
          (hzN_sl.continuousOn_left.mono hsub)
          (fun τ hτ ↦ (hzN_sl.hasDerivWithinAt_left (t.2.1.trans hτ.1.le)).hasDerivAt
            (Ici_mem_nhds (t.2.1.trans_lt hτ.1)))
          ((hzN'_cont.mono hsub).intervalIntegrable_of_Icc hts)).symm
        change zN s.1 - zN t.1 = ∫ τ in t.1..s.1, zN' τ at heq
        rw [intervalIntegral.integral_symm]; linarith
    · intro n t s
      change |zN' t.1 - zN' s.1| ≤ Cα * ψ t.1 s.1
      have heq : zN' t.1 - zN' s.1 = γ * (zN₁ t.1 / a t.1 - zN₁ s.1 / a s.1) := by
        dsimp [zN']; field_simp [hγ_pos.ne']
      rw [heq, abs_mul, abs_of_pos hγ_pos]
      have hψ_nn : 0 ≤ ψ t.1 s.1 := div_nonneg (by positivity)
        (lt_min (ha_pos t.1 t.2.1) (ha_pos s.1 s.2.1)).le
      exact (mul_le_mul_of_nonneg_left (hzN_diff t.1 t.2.1 s.1 s.2.1) hγ_pos.le).trans
        (mul_le_mul_of_nonneg_right hγ_le_Cα hψ_nn)
  -- Step 6: Convexity, closedness, and Arzelà–Ascoli compactness of `Ω` in `JetSpace`!
  have hΩ_conv : Convex ℝ Ω := by
    intro ξ₁ hξ₁ ξ₂ hξ₂ c₁ c₂ hc₁ hc₂ hc12
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m n t hm hn
      obtain ⟨u1, d1⟩ := hξ₁.1 m n t hm hn
      obtain ⟨u2, d2⟩ := hξ₂.1 m n t hm hn
      exact ⟨by simp [u1, u2], by simp [d1, d2]⟩
    · simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst,
        FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hξ₁.2.1, hξ₂.2.1]
      linarith
    · intro n t
      simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst,
        FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have b1 := hξ₁.2.2.1 n t
      have b2 := hξ₂.2.2.1 n t
      constructor
      · calc loBound t.1 = (c₁ + c₂) * loBound t.1 := by rw [hc12, one_mul]
          _ = c₁ * loBound t.1 + c₂ * loBound t.1 := add_mul _ _ _
          _ ≤ c₁ * (ξ₁ n).1 t + c₂ * (ξ₂ n).1 t :=
              add_le_add (mul_le_mul_of_nonneg_left b1.1 hc₁) (mul_le_mul_of_nonneg_left b2.1 hc₂)
      · calc c₁ * (ξ₁ n).1 t + c₂ * (ξ₂ n).1 t
            ≤ c₁ * hiBound t.1 + c₂ * hiBound t.1 :=
              add_le_add (mul_le_mul_of_nonneg_left b1.2 hc₁) (mul_le_mul_of_nonneg_left b2.2 hc₂)
          _ = (c₁ + c₂) * hiBound t.1 := (add_mul _ _ _).symm
          _ = hiBound t.1 := by rw [hc12, one_mul]
    · intro n t
      simp only [Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd,
        FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have b1 := hξ₁.2.2.2.1 n t
      have b2 := hξ₂.2.2.2.1 n t
      constructor
      · calc -K = (c₁ + c₂) * (-K) := by rw [hc12, one_mul]
          _ = c₁ * (-K) + c₂ * (-K) := add_mul _ _ _
          _ ≤ c₁ * (ξ₁ n).2 t + c₂ * (ξ₂ n).2 t :=
              add_le_add (mul_le_mul_of_nonneg_left b1.1 hc₁) (mul_le_mul_of_nonneg_left b2.1 hc₂)
      · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc₁ b1.2)
          (mul_nonpos_of_nonneg_of_nonpos hc₂ b2.2)
    · intro n t s
      have hi1 : IntervalIntegrable (fun τ ↦ (ξ₁ n).2 (clampIccN n τ)) volume s.1 t.1 :=
        ((ξ₁ n).2.continuous.comp (continuous_clampIccN n)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun τ ↦ (ξ₂ n).2 (clampIccN n τ)) volume s.1 t.1 :=
        ((ξ₂ n).2.continuous.comp (continuous_clampIccN n)).intervalIntegrable _ _
      simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
        Prod.smul_snd, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [intervalIntegral.integral_add (hi1.const_mul c₁) (hi2.const_mul c₂),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ← hξ₁.2.2.2.2.1 n t s, ← hξ₂.2.2.2.2.1 n t s]
      ring
    · intro n t s
      simp only [Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd,
        FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have heq : (c₁ * (ξ₁ n).2 t + c₂ * (ξ₂ n).2 t) - (c₁ * (ξ₁ n).2 s + c₂ * (ξ₂ n).2 s) =
          c₁ * ((ξ₁ n).2 t - (ξ₁ n).2 s) + c₂ * ((ξ₂ n).2 t - (ξ₂ n).2 s) := by ring
      rw [heq]
      calc |c₁ * ((ξ₁ n).2 t - (ξ₁ n).2 s) + c₂ * ((ξ₂ n).2 t - (ξ₂ n).2 s)|
          ≤ c₁ * |(ξ₁ n).2 t - (ξ₁ n).2 s| + c₂ * |(ξ₂ n).2 t - (ξ₂ n).2 s| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
        _ ≤ c₁ * (Cα * ψ t.1 s.1) + c₂ * (Cα * ψ t.1 s.1) :=
            add_le_add (mul_le_mul_of_nonneg_left (hξ₁.2.2.2.2.2 n t s) hc₁)
              (mul_le_mul_of_nonneg_left (hξ₂.2.2.2.2.2 n t s) hc₂)
        _ = Cα * ψ t.1 s.1 := by rw [← add_mul, hc12, one_mul]
  have hΩ_closed : IsClosed Ω := by
    have eval1 : ∀ (n : ℕ) (t : Icc (1 : ℝ) ((n : ℝ) + 2)),
        Continuous (fun ξ : JetSpace ↦ (ξ n).1 t) :=
      fun n t ↦ (continuous_eval_const t).comp (continuous_fst.comp (continuous_apply n))
    have eval2 : ∀ (n : ℕ) (t : Icc (1 : ℝ) ((n : ℝ) + 2)),
        Continuous (fun ξ : JetSpace ↦ (ξ n).2 t) :=
      fun n t ↦ (continuous_eval_const t).comp (continuous_snd.comp (continuous_apply n))
    have hcl1 : IsClosed {ξ : JetSpace | IsCoherentJet ξ} := by
      have hEq : {ξ : JetSpace | IsCoherentJet ξ} =
          ⋂ (m : ℕ) (n : ℕ) (t : ℝ) (hm : t ∈ Icc (1 : ℝ) ((m : ℝ) + 2))
            (hn : t ∈ Icc (1 : ℝ) ((n : ℝ) + 2)),
            {ξ | (ξ m).1 ⟨t, hm⟩ = (ξ n).1 ⟨t, hn⟩} ∩
              {ξ | (ξ m).2 ⟨t, hm⟩ = (ξ n).2 ⟨t, hn⟩} := by
        ext ξ; simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff]; rfl
      rw [hEq]
      exact isClosed_iInter fun m ↦ isClosed_iInter fun n ↦ isClosed_iInter fun t ↦
        isClosed_iInter fun hm ↦ isClosed_iInter fun hn ↦
          (isClosed_eq (eval1 m ⟨t, hm⟩) (eval1 n ⟨t, hn⟩)).inter
            (isClosed_eq (eval2 m ⟨t, hm⟩) (eval2 n ⟨t, hn⟩))
    have hcl2 : IsClosed {ξ : JetSpace | (ξ 0).1 ⟨1, le_rfl, by norm_num⟩ = 1} :=
      isClosed_eq (eval1 0 ⟨1, le_rfl, by norm_num⟩) continuous_const
    have hcl3 : IsClosed {ξ : JetSpace | ∀ (n : ℕ) (t : Icc (1 : ℝ) ((n : ℝ) + 2)),
        loBound t.1 ≤ (ξ n).1 t ∧ (ξ n).1 t ≤ hiBound t.1} := by
      have hEq : {ξ : JetSpace | ∀ (n : ℕ) (t : Icc (1 : ℝ) ((n : ℝ) + 2)),
          loBound t.1 ≤ (ξ n).1 t ∧ (ξ n).1 t ≤ hiBound t.1} =
          ⋂ (n : ℕ) (t : Icc (1 : ℝ) ((n : ℝ) + 2)),
            {ξ | loBound t.1 ≤ (ξ n).1 t} ∩ {ξ | (ξ n).1 t ≤ hiBound t.1} := by
        ext ξ; simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff]
      rw [hEq]
      exact isClosed_iInter fun n ↦ isClosed_iInter fun t ↦
        (isClosed_le continuous_const (eval1 n t)).inter (isClosed_le (eval1 n t) continuous_const)
    have hcl4 : IsClosed {ξ : JetSpace | ∀ (n : ℕ) (t : Icc (1 : ℝ) ((n : ℝ) + 2)),
        -K ≤ (ξ n).2 t ∧ (ξ n).2 t ≤ 0} := by
      have hEq : {ξ : JetSpace | ∀ (n : ℕ) (t : Icc (1 : ℝ) ((n : ℝ) + 2)),
          -K ≤ (ξ n).2 t ∧ (ξ n).2 t ≤ 0} =
          ⋂ (n : ℕ) (t : Icc (1 : ℝ) ((n : ℝ) + 2)),
            {ξ | -K ≤ (ξ n).2 t} ∩ {ξ | (ξ n).2 t ≤ 0} := by
        ext ξ; simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff]
      rw [hEq]
      exact isClosed_iInter fun n ↦ isClosed_iInter fun t ↦
        (isClosed_le continuous_const (eval2 n t)).inter (isClosed_le (eval2 n t) continuous_const)
    have hcl5 : IsClosed {ξ : JetSpace | ∀ (n : ℕ) (t s : Icc (1 : ℝ) ((n : ℝ) + 2)),
        (ξ n).1 t - (ξ n).1 s = ∫ τ in s.1..t.1, (ξ n).2 (clampIccN n τ)} := by
      have hEq : {ξ : JetSpace | ∀ (n : ℕ) (t s : Icc (1 : ℝ) ((n : ℝ) + 2)),
          (ξ n).1 t - (ξ n).1 s = ∫ τ in s.1..t.1, (ξ n).2 (clampIccN n τ)} =
          ⋂ (n : ℕ) (t : Icc (1 : ℝ) ((n : ℝ) + 2)) (s : Icc (1 : ℝ) ((n : ℝ) + 2)),
            {ξ | (ξ n).1 t - (ξ n).1 s = ∫ τ in s.1..t.1, (ξ n).2 (clampIccN n τ)} := by
        ext ξ; simp only [mem_ofPred_eq, mem_iInter]
      rw [hEq]
      exact isClosed_iInter fun n ↦ isClosed_iInter fun t ↦ isClosed_iInter fun s ↦
        isClosed_eq ((eval1 n t).sub (eval1 n s))
          ((continuous_intervalIntegral_clamp n s t).comp
            (continuous_snd.comp (continuous_apply n)))
    have hcl6 : IsClosed {ξ : JetSpace | ∀ (n : ℕ) (t s : Icc (1 : ℝ) ((n : ℝ) + 2)),
        |(ξ n).2 t - (ξ n).2 s| ≤ Cα * ψ t.1 s.1} := by
      have hEq : {ξ : JetSpace | ∀ (n : ℕ) (t s : Icc (1 : ℝ) ((n : ℝ) + 2)),
          |(ξ n).2 t - (ξ n).2 s| ≤ Cα * ψ t.1 s.1} =
          ⋂ (n : ℕ) (t : Icc (1 : ℝ) ((n : ℝ) + 2)) (s : Icc (1 : ℝ) ((n : ℝ) + 2)),
            {ξ | |(ξ n).2 t - (ξ n).2 s| ≤ Cα * ψ t.1 s.1} := by
        ext ξ; simp only [mem_ofPred_eq, mem_iInter]
      rw [hEq]
      exact isClosed_iInter fun n ↦ isClosed_iInter fun t ↦ isClosed_iInter fun s ↦
        isClosed_le (((eval2 n t).sub (eval2 n s)).abs) continuous_const
    exact hcl1.inter (hcl2.inter (hcl3.inter (hcl4.inter (hcl5.inter hcl6))))
  have hΩ_compact : IsCompact Ω := by
    let A₁ : ∀ n : ℕ, Set (BoundedContinuousFunction (Icc (1 : ℝ) ((n : ℝ) + 2)) ℝ) := fun n ↦
      {f | (∀ t, f t ∈ Icc (0 : ℝ) 1) ∧ ∀ t s, |f t - f s| ≤ K * |t.1 - s.1|}
    let A₂ : ∀ n : ℕ, Set (BoundedContinuousFunction (Icc (1 : ℝ) ((n : ℝ) + 2)) ℝ) := fun n ↦
      {g | (∀ t, g t ∈ Icc (-K) 0) ∧ ∀ t s, |g t - g s| ≤ Cα * ψ t.1 s.1}
    have hK₁ : ∀ n : ℕ, IsCompact (closure (A₁ n)) := fun n ↦ by
      refine BoundedContinuousFunction.arzela_ascoli (Icc (0 : ℝ) 1) isCompact_Icc (A₁ n)
        (fun f t hf ↦ hf.1 t) ?_
      intro t₀
      rw [Metric.equicontinuousAt_iff_pair]
      intro ε hε
      refine ⟨Metric.ball t₀ (ε / (2 * K)), Metric.ball_mem_nhds t₀ (by positivity),
        fun x hx y hy f ↦ ?_⟩
      rw [Real.dist_eq]
      have hxy : |x.1 - y.1| < ε / K := by
        have h1 : |x.1 - t₀.1| < ε / (2 * K) := by
          simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hx
        have h2 : |y.1 - t₀.1| < ε / (2 * K) := by
          simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hy
        have h3 : |x.1 - y.1| ≤ |x.1 - t₀.1| + |y.1 - t₀.1| := by
          rw [abs_sub_comm y.1 t₀.1]; exact abs_sub_le x.1 t₀.1 y.1
        have h4 : ε / (2 * K) + ε / (2 * K) = ε / K := by field_simp [hK_pos.ne']; ring
        linarith
      calc |f.1 x - f.1 y| ≤ K * |x.1 - y.1| := f.2.2 x y
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hxy hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    have hK₂ : ∀ n : ℕ, IsCompact (closure (A₂ n)) := fun n ↦ by
      refine BoundedContinuousFunction.arzela_ascoli (Icc (-K) 0) isCompact_Icc (A₂ n)
        (fun g t hg ↦ hg.1 t) ?_
      intro t₀
      rw [Metric.equicontinuousAt_iff_pair]
      intro ε hε
      have hsub : Icc (1 : ℝ) ((n : ℝ) + 2) ⊆ Ici 1 := Icc_subset_Ici_self
      have hψ_cont : Continuous (fun t : Icc (1 : ℝ) ((n : ℝ) + 2) ↦ Cα * ψ t.1 t₀.1) := by
        have ha_sub : Continuous (fun t : Icc (1 : ℝ) ((n : ℝ) + 2) ↦ a t.1) :=
          (ha_cont.mono hsub).comp_continuous continuous_subtype_val fun t ↦ t.2
        have hbI_sub : Continuous (fun t : Icc (1 : ℝ) ((n : ℝ) + 2) ↦ ∫ τ in t₀.1..t.1, b τ) := by
          have hd : ContinuousOn (fun s ↦ ∫ τ in t₀.1..s, b τ) (Ici 1) := fun s hs ↦
            (hasDerivWithinAt_integral_Ici hb_cont t₀.2.1 hs).continuousWithinAt
          exact (hd.mono hsub).comp_continuous continuous_subtype_val fun t ↦ t.2
        have hnum : Continuous (fun t : Icc (1 : ℝ) ((n : ℝ) + 2) ↦
            L * |∫ τ in t₀.1..t.1, b τ| + α⁻¹ * |a t.1 - a t₀.1|) :=
          (continuous_const.mul hbI_sub.abs).add
            (continuous_const.mul (ha_sub.sub continuous_const).abs)
        have hden : Continuous (fun t : Icc (1 : ℝ) ((n : ℝ) + 2) ↦ min (a t.1) (a t₀.1)) :=
          ha_sub.min continuous_const
        exact continuous_const.mul (hnum.div hden fun t ↦
          (lt_min (ha_pos t.1 t.2.1) (ha_pos t₀.1 t₀.2.1)).ne')
      have hψ_zero : Cα * ψ t₀.1 t₀.1 = 0 := by
        dsimp [ψ]; simp [intervalIntegral.integral_same]
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.continuousAt_iff.mp (hψ_cont.continuousAt (x := t₀)) (ε / 2) (half_pos hε)
      refine ⟨Metric.ball t₀ δ, Metric.ball_mem_nhds t₀ hδ, fun x hx y hy g ↦ ?_⟩
      rw [Real.dist_eq]
      have hψ_nn : ∀ z : Icc (1 : ℝ) ((n : ℝ) + 2), 0 ≤ Cα * ψ z.1 t₀.1 := fun z ↦
        mul_nonneg hCα_pos.le (div_nonneg (by positivity)
          (lt_min (ha_pos z.1 z.2.1) (ha_pos t₀.1 t₀.2.1)).le)
      have hgx : |g.1 x - g.1 t₀| < ε / 2 := by
        have h1 : |g.1 x - g.1 t₀| ≤ Cα * ψ x.1 t₀.1 := g.2.2 x t₀
        have h2 := hball (Metric.mem_ball.mp hx)
        rw [hψ_zero, Real.dist_eq, sub_zero, abs_of_nonneg (hψ_nn x)] at h2
        exact h1.trans_lt h2
      have hgy : |g.1 y - g.1 t₀| < ε / 2 := by
        have h1 : |g.1 y - g.1 t₀| ≤ Cα * ψ y.1 t₀.1 := g.2.2 y t₀
        have h2 := hball (Metric.mem_ball.mp hy)
        rw [hψ_zero, Real.dist_eq, sub_zero, abs_of_nonneg (hψ_nn y)] at h2
        exact h1.trans_lt h2
      have htri : |g.1 x - g.1 y| ≤ |g.1 x - g.1 t₀| + |g.1 y - g.1 t₀| := by
        rw [abs_sub_comm (g.1 y) (g.1 t₀)]; exact abs_sub_le (g.1 x) (g.1 t₀) (g.1 y)
      linarith
    have hpi_compact : IsCompact (Set.pi Set.univ fun n ↦ closure (A₁ n) ×ˢ closure (A₂ n)) :=
      isCompact_univ_pi fun n ↦ (hK₁ n).prod (hK₂ n)
    refine hpi_compact.of_isClosed_subset hΩ_closed fun ξ hξ n _ ↦
      ⟨subset_closure ?_, subset_closure ?_⟩
    · refine ⟨fun t ↦ ⟨(hloBound_pos t.1 t.2.1).le.trans (hξ.2.2.1 n t).1,
        (hξ.2.2.1 n t).2.trans (hhiBound_le1 t.1 t.2.1)⟩, fun t s ↦ ?_⟩
      rw [hξ.2.2.2.2.1 n t s, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ ?_
      rw [Real.norm_eq_abs, abs_le]
      have hd := hξ.2.2.2.1 n (clampIccN n τ)
      exact ⟨hd.1, hd.2.trans hK_pos.le⟩
    · exact ⟨fun t ↦ hξ.2.2.2.1 n t, fun t s ↦ hξ.2.2.2.2.2 n t s⟩
  -- Step 7: Define the linearized principal-solution operator `T : JetSpace → JetSpace` on `Ω`.
  -- For any `ξ ∈ Ω`, let `u = jetEvalU ξ`, `u' = jetEvalD ξ`, `r_ξ(t) = a(t) / √(1 + u'(t)²)`,
  -- `p_ξ(t) = b(t) * (F(u(t)) / u(t))`.
  have hT_ex : ∀ ξ ∈ Ω, ∃ η ∈ Ω,
      let r : ℝ → ℝ := fun t ↦ a t / Real.sqrt (1 + jetEvalD ξ t ^ 2)
      let p : ℝ → ℝ := fun t ↦ b t * (F (jetEvalU ξ t) / jetEvalU ξ t)
      let y : ℝ → ℝ := jetEvalU η
      let y₁ : ℝ → ℝ := fun t ↦ r t * jetEvalD η t
      ODE.IsSturmLiouvilleSolOn r p y y₁ (Ici 1) ∧
      (∀ t ≥ T₀, y t ≤ (2 * γ / contTailInt a T₀) * contTailInt a t) ∧
      ¬ IntegrableOn (fun t ↦ (r t * y t ^ 2)⁻¹) (Ici 1) ∧
      Tendsto y atTop (𝓝 0) := by
    intro ξ hξ
    obtain ⟨hu_cont, hu'_cont⟩ := continuousOn_jetEval_of_coherent hξ.1
    have hu_bounds : ∀ t ≥ (1 : ℝ), loBound t ≤ jetEvalU ξ t ∧ jetEvalU ξ t ≤ hiBound t := by
      intro t ht
      have hmem : t ∈ Icc (1 : ℝ) ((⌊t⌋₊ : ℝ) + 2) := ⟨ht, by linarith [Nat.lt_floor_add_one t]⟩
      rw [(jetEval_eq_of_coherent hξ.1 hmem).1]; exact hξ.2.2.1 ⌊t⌋₊ ⟨t, hmem⟩
    have hu'_bounds : ∀ t ≥ (1 : ℝ), -K ≤ jetEvalD ξ t ∧ jetEvalD ξ t ≤ 0 := by
      intro t ht
      have hmem : t ∈ Icc (1 : ℝ) ((⌊t⌋₊ : ℝ) + 2) := ⟨ht, by linarith [Nat.lt_floor_add_one t]⟩
      rw [(jetEval_eq_of_coherent hξ.1 hmem).2]; exact hξ.2.2.2.1 ⌊t⌋₊ ⟨t, hmem⟩
    have hu'_mod : ∀ t ≥ (1 : ℝ), ∀ s ≥ (1 : ℝ),
        |jetEvalD ξ t - jetEvalD ξ s| ≤ Cα * ψ t s := by
      intro t ht s hs
      set n := max ⌊t⌋₊ ⌊s⌋₊
      have ht_mem : t ∈ Icc (1 : ℝ) ((n : ℝ) + 2) :=
        ⟨ht, by linarith [Nat.lt_floor_add_one t,
          Nat.cast_le (α := ℝ).mpr (le_max_left ⌊t⌋₊ ⌊s⌋₊)]⟩
      have hs_mem : s ∈ Icc (1 : ℝ) ((n : ℝ) + 2) :=
        ⟨hs, by linarith [Nat.lt_floor_add_one s,
          Nat.cast_le (α := ℝ).mpr (le_max_right ⌊t⌋₊ ⌊s⌋₊)]⟩
      rw [(jetEval_eq_of_coherent hξ.1 ht_mem).2, (jetEval_eq_of_coherent hξ.1 hs_mem).2]
      exact hξ.2.2.2.2.2 n ⟨t, ht_mem⟩ ⟨s, hs_mem⟩
    let ρ : ℝ → ℝ := fun t ↦ Real.sqrt (1 + jetEvalD ξ t ^ 2)
    let r : ℝ → ℝ := fun t ↦ a t / ρ t
    let p : ℝ → ℝ := fun t ↦ b t * (F (jetEvalU ξ t) / jetEvalU ξ t)
    have hρ_lo : ∀ t ≥ (1 : ℝ), 1 ≤ ρ t := fun t _ ↦
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg (jetEvalD ξ t)])
    have hρ_hi : ∀ t ≥ (1 : ℝ), ρ t ≤ γ := fun t ht ↦ by
      rw [← hsqrt_K]
      have habs : |jetEvalD ξ t| ≤ K :=
        abs_le.mpr ⟨(hu'_bounds t ht).1, (hu'_bounds t ht).2.trans hK_pos.le⟩
      have hsq : jetEvalD ξ t ^ 2 ≤ K ^ 2 := by
        simpa [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_nonneg hK_pos.le])
      exact Real.sqrt_le_sqrt (by linarith)
    have hρ_pos : ∀ t ≥ (1 : ℝ), 0 < ρ t := fun t ht ↦ zero_lt_one.trans_le (hρ_lo t ht)
    have hr_cont : ContinuousOn r (Ici 1) :=
      ha_cont.div ((continuousOn_const.add (hu'_cont.pow 2)).sqrt) fun t ht ↦ (hρ_pos t ht).ne'
    have hr_lo : ∀ t ≥ (1 : ℝ), a t / γ ≤ r t := fun t ht ↦
      div_le_div_of_nonneg_left (ha_pos t ht).le (hρ_pos t ht) (hρ_hi t ht)
    have hr_hi : ∀ t ≥ (1 : ℝ), r t ≤ a t := fun t ht ↦
      div_le_self (ha_pos t ht).le (hρ_lo t ht)
    have hu_pos : ∀ t ≥ (1 : ℝ), 0 < jetEvalU ξ t := fun t ht ↦
      (hloBound_pos t ht).trans_le (hu_bounds t ht).1
    have hu_le1 : ∀ t ≥ (1 : ℝ), jetEvalU ξ t ≤ 1 := fun t ht ↦
      (hu_bounds t ht).2.trans (hhiBound_le1 t ht)
    have hp_cont : ContinuousOn p (Ici 1) :=
      hb_cont.mul ((hF_cont.comp_continuousOn hu_cont).div hu_cont fun t ht ↦ (hu_pos t ht).ne')
    have hp_nn : ∀ t ≥ (1 : ℝ), 0 ≤ p t := fun t ht ↦
      mul_nonneg (hb_nn t ht) (div_nonneg (apply_pos_of_pos hF (hu_pos t ht)).le (hu_pos t ht).le)
    have hp_hi : ∀ t ≥ (1 : ℝ), p t ≤ L * b t := fun t ht ↦ by
      rw [mul_comm L]
      exact mul_le_mul_of_nonneg_left (div_le_contSupRatio hF (hu_pos t ht) (hu_le1 t ht))
        (hb_nn t ht)
    obtain ⟨y, y₁, hy, hy_init, hy_pos, hy₁_np, hy_not_int, hy_lim, hy_tail, hy_two⟩ :=
      exists_normalized_principal_sol ha hb hγ_ge1 hL_pos hT₀ hsmall hzN_sl hzN_init hzN_pos
        hzN₁_np hr_cont hr_lo hr_hi hp_cont hp_nn hp_hi
    let y' : ℝ → ℝ := fun t ↦ y₁ t / r t
    have hy'_cont : ContinuousOn y' (Ici 1) :=
      hy.continuousOn_right.div hr_cont fun t ht ↦ (hy.pos_weight ht).ne'
    have hy'_eq : ∀ t ≥ (1 : ℝ), y' t = (y₁ t / a t) * ρ t := fun t ht ↦ by
      dsimp [y', r]; field_simp [(ha_pos t ht).ne', (hρ_pos t ht).ne']
    obtain ⟨hy_bd1, hy_diff⟩ := hkey_deriv_est hr_hi hp_nn hp_hi hp_cont hy hy_init hy_pos hy₁_np
      hy_lim
    let η := mkJet y y' hy.continuousOn_left hy'_cont
    have hη_mem : η ∈ Ω := by
      refine ⟨isCoherentJet_mkJet _ _, hy_init, fun n t ↦ hy_two t.1 t.2.1, ?_, ?_, ?_⟩
      · intro n t
        change -K ≤ y' t.1 ∧ y' t.1 ≤ 0
        have hnp : y' t.1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hy₁_np t.1 t.2.1)
          (hy.pos_weight t.2.1).le
        have habs : |y' t.1| ≤ K := by
          rw [hy'_eq t.1 t.2.1, abs_mul, abs_of_pos (hρ_pos t.1 t.2.1), ← hα_mul_K]
          exact mul_le_mul (hy_bd1 t.1 t.2.1) (hρ_hi t.1 t.2.1) (hρ_pos t.1 t.2.1).le
            (inv_nonneg.mpr hα_pos.le)
        exact ⟨(abs_le.mp habs).1, hnp⟩
      · intro n t s
        change y t.1 - y s.1 = ∫ τ in s.1..t.1, y' (clampIccN n τ).1
        have hcongr : ∫ τ in s.1..t.1, y' (clampIccN n τ).1 = ∫ τ in s.1..t.1, y' τ :=
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [clampIccN_of_mem (ordConnected_Icc.uIcc_subset s.2 t.2 hτ)]
        rw [hcongr]
        rcases le_total s.1 t.1 with hst | hts
        · have hsub : Icc s.1 t.1 ⊆ Ici 1 := fun τ hτ ↦ s.2.1.trans hτ.1
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
            (hy.continuousOn_left.mono hsub)
            (fun τ hτ ↦ (hy.hasDerivWithinAt_left (s.2.1.trans hτ.1.le)).hasDerivAt
              (Ici_mem_nhds (s.2.1.trans_lt hτ.1)))
            ((hy'_cont.mono hsub).intervalIntegrable_of_Icc hst)).symm
        · have hsub : Icc t.1 s.1 ⊆ Ici 1 := fun τ hτ ↦ t.2.1.trans hτ.1
          have heq := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hts
            (hy.continuousOn_left.mono hsub)
            (fun τ hτ ↦ (hy.hasDerivWithinAt_left (t.2.1.trans hτ.1.le)).hasDerivAt
              (Ici_mem_nhds (t.2.1.trans_lt hτ.1)))
            ((hy'_cont.mono hsub).intervalIntegrable_of_Icc hts)).symm
          rw [intervalIntegral.integral_symm]; linarith
      · intro n t s
        change |y' t.1 - y' s.1| ≤ Cα * ψ t.1 s.1
        rw [hy'_eq t.1 t.2.1, hy'_eq s.1 s.2.1]
        have hdecomp : (y₁ t.1 / a t.1) * ρ t.1 - (y₁ s.1 / a s.1) * ρ s.1 =
            (y₁ t.1 / a t.1 - y₁ s.1 / a s.1) * ρ t.1 + (y₁ s.1 / a s.1) * (ρ t.1 - ρ s.1) := by
          ring
        rw [hdecomp]
        have hρ_lip : |ρ t.1 - ρ s.1| ≤ α⁻¹ * |jetEvalD ξ t.1 - jetEvalD ξ s.1| := by
          rw [← hK_div_γ]
          exact abs_sqrt_one_add_sq_sub_le hK_pos.le
            (abs_le.mpr ⟨(hu'_bounds t.1 t.2.1).1, (hu'_bounds t.1 t.2.1).2.trans hK_pos.le⟩)
            (abs_le.mpr ⟨(hu'_bounds s.1 s.2.1).1, (hu'_bounds s.1 s.2.1).2.trans hK_pos.le⟩)
        have h1 : |(y₁ t.1 / a t.1 - y₁ s.1 / a s.1) * ρ t.1| ≤ γ * ψ t.1 s.1 := by
          rw [abs_mul, abs_of_pos (hρ_pos t.1 t.2.1), mul_comm]
          exact mul_le_mul (hρ_hi t.1 t.2.1) (hy_diff t.1 t.2.1 s.1 s.2.1) (abs_nonneg _) hγ_pos.le
        have h2 : |(y₁ s.1 / a s.1) * (ρ t.1 - ρ s.1)| ≤ α⁻¹ ^ 2 * (Cα * ψ t.1 s.1) := by
          rw [abs_mul, sq, mul_assoc]
          exact mul_le_mul (hy_bd1 s.1 s.2.1)
            (hρ_lip.trans (mul_le_mul_of_nonneg_left (hu'_mod t.1 t.2.1 s.1 s.2.1)
              (inv_nonneg.mpr hα_pos.le)))
            (abs_nonneg _) (inv_nonneg.mpr hα_pos.le)
        calc |_| ≤ |_| + |_| := abs_add_le _ _
          _ ≤ γ * ψ t.1 s.1 + α⁻¹ ^ 2 * (Cα * ψ t.1 s.1) := add_le_add h1 h2
          _ = (γ + α⁻¹ ^ 2 * Cα) * ψ t.1 s.1 := by ring
          _ = Cα * ψ t.1 s.1 := by rw [hCα_eq]
    refine ⟨η, hη_mem, ?_, ?_, ?_, ?_⟩
    · rw [ODE.isSturmLiouvilleSolOn_iff]
      intro t ht
      have hη_eq : ∀ s ∈ Ici (1 : ℝ), jetEvalU η s = y s ∧ r s * jetEvalD η s = y₁ s := by
        intro s hs
        have hmem : s ∈ Icc (1 : ℝ) ((⌊s⌋₊ : ℝ) + 2) := ⟨hs, by linarith [Nat.lt_floor_add_one s]⟩
        obtain ⟨h1, h2⟩ :=
          jetEval_eq_of_coherent (isCoherentJet_mkJet hy.continuousOn_left hy'_cont) hmem
        change jetEvalU η s = y s ∧ r s * jetEvalD η s = y₁ s
        rw [h1, h2]
        exact ⟨rfl, mul_div_cancel₀ (y₁ s) (hy.pos_weight hs).ne'⟩
      refine ⟨hy.pos_weight ht, ?_, ?_⟩
      · have hd := (hy.hasDerivWithinAt_left ht).congr (fun s hs ↦ (hη_eq s hs).1) (hη_eq t ht).1
        rwa [(hη_eq t ht).2]
      · have hd := (hy.hasDerivWithinAt_right ht).congr (fun s hs ↦ (hη_eq s hs).2) (hη_eq t ht).2
        rwa [(hη_eq t ht).1]
    · intro t ht
      have hmem : t ∈ Icc (1 : ℝ) ((⌊t⌋₊ : ℝ) + 2) :=
        ⟨hT₀.trans ht, by linarith [Nat.lt_floor_add_one t]⟩
      rw [(jetEval_eq_of_coherent (isCoherentJet_mkJet hy.continuousOn_left hy'_cont) hmem).1]
      exact hy_tail t ht
    · intro hint
      refine hy_not_int (hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ici)
      have hmem : t ∈ Icc (1 : ℝ) ((⌊t⌋₊ : ℝ) + 2) := ⟨ht, by linarith [Nat.lt_floor_add_one t]⟩
      dsimp only [η]
      rw [(jetEval_eq_of_coherent (isCoherentJet_mkJet hy.continuousOn_left hy'_cont) hmem).1]
      rfl
    · refine hy_lim.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
      have hmem : t ∈ Icc (1 : ℝ) ((⌊t⌋₊ : ℝ) + 2) := ⟨ht, by linarith [Nat.lt_floor_add_one t]⟩
      exact ((jetEval_eq_of_coherent
        (isCoherentJet_mkJet hy.continuousOn_left hy'_cont) hmem).1).symm
  classical
  let T : JetSpace → JetSpace := fun ξ ↦
    if hξ : ξ ∈ Ω then Classical.choose (hT_ex ξ hξ) else ξ
  have hT_maps : MapsTo T Ω Ω := fun ξ hξ ↦ by
    dsimp [T]; rw [dite_eq_left hξ]; exact (Classical.choose_spec (hT_ex ξ hξ)).1
  -- Step 8: Closed graph of `T` on `Ω`, hence continuity of `T` on `Ω`!
  have hT_closed : IsClosed (Ω.graphOn T) := by
    -- `JetSpace` is a countable product of metric spaces, hence first countable!
    rw [← isSeqClosed_iff_isClosed]
    intro seq p hseq hlim
    have hlim1 : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 p.1) :=
      (continuous_fst.tendsto p).comp hlim
    have hlim2 : Tendsto (fun k ↦ (seq k).2) atTop (𝓝 p.2) :=
      (continuous_snd.tendsto p).comp hlim
    have hp1_mem : p.1 ∈ Ω := hΩ_closed.mem_of_tendsto hlim1
      (Eventually.of_forall fun k ↦ (mem_graphOn.mp (hseq k)).1)
    have hp2_mem : p.2 ∈ Ω := hΩ_closed.mem_of_tendsto hlim2
      (Eventually.of_forall fun k ↦ by
        obtain ⟨h1, h2⟩ := mem_graphOn.mp (hseq k); rw [← h2]; exact hT_maps h1)
    refine mem_graphOn.mpr ⟨hp1_mem, ?_⟩
    -- Prove `T p.1 = p.2` by showing `p.2` is the normalized principal solution for `p.1`!
    set ξ := p.1
    set η := p.2
    obtain ⟨hu_cont, hu'_cont⟩ := continuousOn_jetEval_of_coherent hp1_mem.1
    obtain ⟨hy_cont, hy'_cont⟩ := continuousOn_jetEval_of_coherent hp2_mem.1
    let r : ℝ → ℝ := fun t ↦ a t / Real.sqrt (1 + jetEvalD ξ t ^ 2)
    let p_coef : ℝ → ℝ := fun t ↦ b t * (F (jetEvalU ξ t) / jetEvalU ξ t)
    have hr_pos : ∀ t ≥ (1 : ℝ), 0 < r t := fun t ht ↦
      div_pos (ha_pos t ht) (Real.sqrt_pos.mpr (by positivity))
    have hr_le : ∀ t ≥ (1 : ℝ), r t ≤ a t := fun t ht ↦
      div_le_self (ha_pos t ht).le (Real.one_le_sqrt.mpr (by linarith [sq_nonneg (jetEvalD ξ t)]))
    have hr_cont : ContinuousOn r (Ici 1) :=
      ha_cont.div ((continuousOn_const.add (hu'_cont.pow 2)).sqrt) fun t _ ↦
        (Real.sqrt_pos.mpr (by positivity)).ne'
    have hu_pos : ∀ t ≥ (1 : ℝ), 0 < jetEvalU ξ t := fun t ht ↦ by
      have hmem : t ∈ Icc (1 : ℝ) ((⌊t⌋₊ : ℝ) + 2) := ⟨ht, by linarith [Nat.lt_floor_add_one t]⟩
      rw [(jetEval_eq_of_coherent hp1_mem.1 hmem).1]
      exact (hloBound_pos t ht).trans_le (hp1_mem.2.2.1 ⌊t⌋₊ ⟨t, hmem⟩).1
    have hp_cont : ContinuousOn p_coef (Ici 1) :=
      hb_cont.mul ((hF_cont.comp_continuousOn hu_cont).div hu_cont fun t ht ↦ (hu_pos t ht).ne')
    -- Pass to the limit in the integral equation for `r_k y_k'`:
    -- For every `t ≥ 1`, `r(t) y'(t) - r(1) y'(1) = -∫_1^t p_coef(s) y(s) ds`.
    have hpt_conv : ∀ t ≥ (1 : ℝ),
        Tendsto (fun k ↦ jetEvalU (seq k).1 t) atTop (𝓝 (jetEvalU ξ t)) ∧
        Tendsto (fun k ↦ jetEvalD (seq k).1 t) atTop (𝓝 (jetEvalD ξ t)) ∧
        Tendsto (fun k ↦ jetEvalU (seq k).2 t) atTop (𝓝 (jetEvalU η t)) ∧
        Tendsto (fun k ↦ jetEvalD (seq k).2 t) atTop (𝓝 (jetEvalD η t)) := fun t ht ↦ by
      set n := ⌊t⌋₊
      have hmem : t ∈ Icc (1 : ℝ) ((n : ℝ) + 2) := ⟨ht, by linarith [Nat.lt_floor_add_one t]⟩
      have h1 := ((continuous_eval_const ⟨t, hmem⟩).comp
        (continuous_fst.comp (continuous_apply n))).continuousAt.tendsto.comp hlim1
      have h2 := ((continuous_eval_const ⟨t, hmem⟩).comp
        (continuous_snd.comp (continuous_apply n))).continuousAt.tendsto.comp hlim1
      have h3 := ((continuous_eval_const ⟨t, hmem⟩).comp
        (continuous_fst.comp (continuous_apply n))).continuousAt.tendsto.comp hlim2
      have h4 := ((continuous_eval_const ⟨t, hmem⟩).comp
        (continuous_snd.comp (continuous_apply n))).continuousAt.tendsto.comp hlim2
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [(jetEval_eq_of_coherent hp1_mem.1 hmem).1] using h1.congr fun k ↦
          ((jetEval_eq_of_coherent (mem_graphOn.mp (hseq k)).1.1 hmem).1).symm
      · simpa [(jetEval_eq_of_coherent hp1_mem.1 hmem).2] using h2.congr fun k ↦
          ((jetEval_eq_of_coherent (mem_graphOn.mp (hseq k)).1.1 hmem).2).symm
      · simpa [(jetEval_eq_of_coherent hp2_mem.1 hmem).1] using h3.congr fun k ↦
          ((jetEval_eq_of_coherent
            (by rw [← (mem_graphOn.mp (hseq k)).2]; exact (hT_maps (mem_graphOn.mp (hseq k)).1).1)
            hmem).1).symm
      · simpa [(jetEval_eq_of_coherent hp2_mem.1 hmem).2] using h4.congr fun k ↦
          ((jetEval_eq_of_coherent
            (by rw [← (mem_graphOn.mp (hseq k)).2]; exact (hT_maps (mem_graphOn.mp (hseq k)).1).1)
            hmem).2).symm
    have hη_sl : ODE.IsSturmLiouvilleSolOn r p_coef (jetEvalU η)
        (fun t ↦ r t * jetEvalD η t) (Ici 1) := by
      rw [ODE.isSturmLiouvilleSolOn_iff]
      intro t ht
      refine ⟨hr_pos t ht, ?_, ?_⟩
      · -- `jetEvalU η` has derivative `jetEvalD η` on `Ici 1` from the integral identity in `Ω`!
        have heq_int : ∀ s ∈ Ici (1 : ℝ),
            jetEvalU η s = jetEvalU η 1 + ∫ τ in (1 : ℝ)..s, jetEvalD η τ := fun s hs ↦ by
          set n := ⌊s⌋₊
          have hs_mem : s ∈ Icc (1 : ℝ) ((n : ℝ) + 2) := ⟨hs, by linarith [Nat.lt_floor_add_one s]⟩
          have h1_mem : (1 : ℝ) ∈ Icc (1 : ℝ) ((n : ℝ) + 2) :=
            ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
          have hrel := hp2_mem.2.2.2.2.1 n ⟨s, hs_mem⟩ ⟨1, h1_mem⟩
          rw [← (jetEval_eq_of_coherent hp2_mem.1 hs_mem).1,
            ← (jetEval_eq_of_coherent hp2_mem.1 h1_mem).1] at hrel
          have hcongr : ∫ τ in (1 : ℝ)..s, (η n).2 (clampIccN n τ) =
              ∫ τ in (1 : ℝ)..s, jetEvalD η τ := intervalIntegral.integral_congr fun τ hτ ↦ by
            have hτm : τ ∈ Icc (1 : ℝ) ((n : ℝ) + 2) :=
              ordConnected_Icc.uIcc_subset h1_mem hs_mem hτ
            rw [clampIccN_of_mem hτm, (jetEval_eq_of_coherent hp2_mem.1 hτm).2]
          rw [hcongr] at hrel; linarith
        have hd := (hasDerivWithinAt_integral_Ici hy'_cont le_rfl ht).const_add (jetEvalU η 1)
        refine (hd.congr heq_int (heq_int t ht)).congr_deriv ?_
        rw [mul_div_cancel_left₀ _ (hr_pos t ht).ne']
      · have heq_qd : ∀ s ∈ Ici (1 : ℝ),
            r s * jetEvalD η s =
              r 1 * jetEvalD η 1 - ∫ τ in (1 : ℝ)..s, p_coef τ * jetEvalU η τ := by
          intro s hs
          have hlim_lhs : Tendsto (fun k ↦ (a s / Real.sqrt (1 + jetEvalD (seq k).1 s ^ 2)) *
              jetEvalD (seq k).2 s) atTop (𝓝 (r s * jetEvalD η s)) :=
            (tendsto_const_nhds.div (((tendsto_const_nhds.add ((hpt_conv s hs).2.1.pow 2)).sqrt))
              (Real.sqrt_pos.mpr (by positivity)).ne').mul (hpt_conv s hs).2.2.2
          have hlim_c : Tendsto (fun k ↦ (a 1 / Real.sqrt (1 + jetEvalD (seq k).1 1 ^ 2)) *
              jetEvalD (seq k).2 1) atTop (𝓝 (r 1 * jetEvalD η 1)) :=
            (tendsto_const_nhds.div ((tendsto_const_nhds.add
              ((hpt_conv 1 le_rfl).2.1.pow 2)).sqrt)
              (Real.sqrt_pos.mpr (by positivity)).ne').mul (hpt_conv 1 le_rfl).2.2.2
          have hlim_int : Tendsto (fun k ↦ ∫ τ in (1 : ℝ)..s,
              (b τ * (F (jetEvalU (seq k).1 τ) / jetEvalU (seq k).1 τ)) * jetEvalU (seq k).2 τ)
              atTop (𝓝 (∫ τ in (1 : ℝ)..s, p_coef τ * jetEvalU η τ)) := by
            rw [intervalIntegral.integral_of_le hs]
            simp_rw [intervalIntegral.integral_of_le hs]
            refine tendsto_integral_of_dominated_convergence (fun τ ↦ L * b τ) ?_ ?_ ?_ ?_
            · intro k
              have hk1 : (seq k).1 ∈ Ω := (mem_graphOn.mp (hseq k)).1
              have hk2 : (seq k).2 ∈ Ω := by
                rw [← (mem_graphOn.mp (hseq k)).2]; exact hT_maps hk1
              obtain ⟨huk_c, _⟩ := continuousOn_jetEval_of_coherent hk1.1
              obtain ⟨hyk_c, _⟩ := continuousOn_jetEval_of_coherent hk2.1
              have huk_pos : ∀ τ ∈ Ioc (1 : ℝ) s, 0 < jetEvalU (seq k).1 τ := fun τ hτ ↦ by
                have hm : τ ∈ Icc (1 : ℝ) ((⌊τ⌋₊ : ℝ) + 2) :=
                  ⟨hτ.1.le, by linarith [Nat.lt_floor_add_one τ]⟩
                rw [(jetEval_eq_of_coherent hk1.1 hm).1]
                exact (hloBound_pos τ hτ.1.le).trans_le (hk1.2.2.1 ⌊τ⌋₊ ⟨τ, hm⟩).1
              have hsub : Ioc (1 : ℝ) s ⊆ Ici 1 := fun τ hτ ↦ hτ.1.le
              exact (((hb_cont.mono hsub).mul
                ((hF_cont.comp_continuousOn (huk_c.mono hsub)).div (huk_c.mono hsub)
                  fun τ hτ ↦ (huk_pos τ hτ).ne')).mul (hyk_c.mono hsub)).aestronglyMeasurable
                measurableSet_Ioc
            · exact ((hb_cont.const_mul L).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
                Ioc_subset_Icc_self
            · intro k
              have hk1 : (seq k).1 ∈ Ω := (mem_graphOn.mp (hseq k)).1
              have hk2 : (seq k).2 ∈ Ω := by
                rw [← (mem_graphOn.mp (hseq k)).2]; exact hT_maps hk1
              refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
              have hτ1 : 1 ≤ τ := hτ.1.le
              have hm : τ ∈ Icc (1 : ℝ) ((⌊τ⌋₊ : ℝ) + 2) :=
                ⟨hτ1, by linarith [Nat.lt_floor_add_one τ]⟩
              have huk_bd := hk1.2.2.1 ⌊τ⌋₊ ⟨τ, hm⟩
              have hyk_bd := hk2.2.2.1 ⌊τ⌋₊ ⟨τ, hm⟩
              rw [← (jetEval_eq_of_coherent hk1.1 hm).1] at huk_bd
              rw [← (jetEval_eq_of_coherent hk2.1 hm).1] at hyk_bd
              have huk_pos : 0 < jetEvalU (seq k).1 τ := (hloBound_pos τ hτ1).trans_le huk_bd.1
              have huk_le1 : jetEvalU (seq k).1 τ ≤ 1 := huk_bd.2.trans (hhiBound_le1 τ hτ1)
              have hyk_pos : 0 < jetEvalU (seq k).2 τ := (hloBound_pos τ hτ1).trans_le hyk_bd.1
              have hyk_le1 : jetEvalU (seq k).2 τ ≤ 1 := hyk_bd.2.trans (hhiBound_le1 τ hτ1)
              have hnn_val : 0 ≤ (b τ * (F (jetEvalU (seq k).1 τ) / jetEvalU (seq k).1 τ)) *
                  jetEvalU (seq k).2 τ :=
                mul_nonneg (mul_nonneg (hb_nn τ hτ1)
                  (div_nonneg (apply_pos_of_pos hF huk_pos).le huk_pos.le)) hyk_pos.le
              rw [Real.norm_of_nonneg hnn_val]
              calc (b τ * (F (jetEvalU (seq k).1 τ) / jetEvalU (seq k).1 τ)) *
                      jetEvalU (seq k).2 τ
                  ≤ (b τ * L) * 1 := mul_le_mul
                    (mul_le_mul_of_nonneg_left
                      (div_le_contSupRatio hF huk_pos huk_le1) (hb_nn τ hτ1))
                    hyk_le1 hyk_pos.le (mul_nonneg (hb_nn τ hτ1) hL_pos.le)
                _ = L * b τ := by ring
            · refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
              have hτ1 : 1 ≤ τ := hτ.1.le
              exact (tendsto_const_nhds.mul (((hF_cont.tendsto _).comp (hpt_conv τ hτ1).1).div
                (hpt_conv τ hτ1).1 (hu_pos τ hτ1).ne')).mul (hpt_conv τ hτ1).2.2.1
          have heq_k : ∀ k : ℕ,
              (a s / Real.sqrt (1 + jetEvalD (seq k).1 s ^ 2)) * jetEvalD (seq k).2 s =
              (a 1 / Real.sqrt (1 + jetEvalD (seq k).1 1 ^ 2)) * jetEvalD (seq k).2 1 -
              ∫ τ in (1 : ℝ)..s,
                (b τ * (F (jetEvalU (seq k).1 τ) / jetEvalU (seq k).1 τ)) *
                  jetEvalU (seq k).2 τ := by
            intro k
            have hk1 : (seq k).1 ∈ Ω := (mem_graphOn.mp (hseq k)).1
            have hspec := Classical.choose_spec (hT_ex (seq k).1 hk1)
            have hk2_eq : (seq k).2 = Classical.choose (hT_ex (seq k).1 hk1) := by
              have := (mem_graphOn.mp (hseq k)).2; dsimp [T] at this; rw [dite_eq_left hk1] at this
              exact this.symm
            rw [hk2_eq]
            have hsl_k := hspec.2.1
            have hcont_rhs : ContinuousOn (fun τ ↦ -((b τ * (F (jetEvalU (seq k).1 τ) /
                jetEvalU (seq k).1 τ)) * jetEvalU (Classical.choose (hT_ex (seq k).1 hk1)) τ))
                (Icc 1 s) := by
              obtain ⟨huk_c, _⟩ := continuousOn_jetEval_of_coherent hk1.1
              have huk_pos : ∀ τ ∈ Icc (1 : ℝ) s, 0 < jetEvalU (seq k).1 τ := fun τ hτ ↦ by
                have hm : τ ∈ Icc (1 : ℝ) ((⌊τ⌋₊ : ℝ) + 2) :=
                  ⟨hτ.1, by linarith [Nat.lt_floor_add_one τ]⟩
                rw [(jetEval_eq_of_coherent hk1.1 hm).1]
                exact (hloBound_pos τ hτ.1).trans_le (hk1.2.2.1 ⌊τ⌋₊ ⟨τ, hm⟩).1
              exact (((hb_cont.mono Icc_subset_Ici_self).mul
                ((hF_cont.comp_continuousOn (huk_c.mono Icc_subset_Ici_self)).div
                  (huk_c.mono Icc_subset_Ici_self) fun τ hτ ↦ (huk_pos τ hτ).ne')).mul
                (hsl_k.continuousOn_left.mono Icc_subset_Ici_self)).neg
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
              (hsl_k.continuousOn_right.mono Icc_subset_Ici_self)
              (fun τ hτ ↦ (hsl_k.hasDerivWithinAt_right hτ.1.le).hasDerivAt (Ici_mem_nhds hτ.1))
              (hcont_rhs.intervalIntegrable_of_Icc hs)
            rw [intervalIntegral.integral_neg] at hftc; linarith
          exact tendsto_nhds_unique hlim_lhs ((hlim_c.sub hlim_int).congr fun k ↦ (heq_k k).symm)
        have hd := ((hasDerivWithinAt_const t (Ici 1) (r 1 * jetEvalD η 1)).sub
          (hasDerivWithinAt_integral_Ici (hp_cont.mul hy_cont) le_rfl ht)).congr_deriv
          (show (0 : ℝ) - (p_coef * jetEvalU η) t = -(p_coef t * jetEvalU η t) by
            simp only [Pi.mul_apply, zero_sub])
        exact hd.congr heq_qd (heq_qd t ht)
    have hη_tail : ∀ t ≥ T₀, jetEvalU η t ≤ (2 * γ / contTailInt a T₀) * contTailInt a t := by
      intro t ht
      refine le_of_tendsto (hpt_conv t (hT₀.trans ht)).2.2.1 (Eventually.of_forall fun k ↦ ?_)
      have hk1 : (seq k).1 ∈ Ω := (mem_graphOn.mp (hseq k)).1
      have hspec := Classical.choose_spec (hT_ex (seq k).1 hk1)
      have hk2_eq : (seq k).2 = Classical.choose (hT_ex (seq k).1 hk1) := by
        have := (mem_graphOn.mp (hseq k)).2; dsimp [T] at this; rw [dite_eq_left hk1] at this
        exact this.symm
      rw [hk2_eq]; exact hspec.2.2.1 t ht
    have hη_pos : ∀ t ≥ (1 : ℝ), 0 < jetEvalU η t := fun t ht ↦ by
      have hm : t ∈ Icc (1 : ℝ) ((⌊t⌋₊ : ℝ) + 2) := ⟨ht, by linarith [Nat.lt_floor_add_one t]⟩
      rw [(jetEval_eq_of_coherent hp2_mem.1 hm).1]
      exact (hloBound_pos t ht).trans_le (hp2_mem.2.2.1 ⌊t⌋₊ ⟨t, hm⟩).1
    have hη_init : jetEvalU η 1 = 1 := by
      have hm : (1 : ℝ) ∈ Icc (1 : ℝ) ((0 : ℕ) + 2) := ⟨le_rfl, by norm_num⟩
      rw [(jetEval_eq_of_coherent hp2_mem.1 hm).1]; exact hp2_mem.2.1
    have hη_not_int : ¬ IntegrableOn (fun t ↦ (r t * jetEvalU η t ^ 2)⁻¹) (Ici 1) := fun hint ↦
      not_integrableOn_of_le_mul_contTailInt ha hT₀
        (div_pos (by positivity) (contTailInt_pos ha hT₀))
        (fun t ht ↦ hr_pos t (hT₀.trans ht)) (fun t ht ↦ hr_le t (hT₀.trans ht))
        (fun t ht ↦ hη_pos t (hT₀.trans ht)) hη_tail
        (hint.mono_set (Ici_subset_Ici.mpr hT₀))
    have hTξ_spec := Classical.choose_spec (hT_ex ξ hp1_mem)
    set ηStar := Classical.choose (hT_ex ξ hp1_mem)
    have hTξ_eq : T ξ = ηStar := by dsimp [T]; rw [dite_eq_left hp1_mem]
    have hηStar_mem : ηStar ∈ Ω := hTξ_spec.1
    have hηStar_init : jetEvalU ηStar 1 = 1 := by
      have hm : (1 : ℝ) ∈ Icc (1 : ℝ) ((0 : ℕ) + 2) := ⟨le_rfl, by norm_num⟩
      rw [(jetEval_eq_of_coherent hηStar_mem.1 hm).1]; exact hηStar_mem.2.1
    have hηStar_pos : ∀ t ≥ (1 : ℝ), 0 < jetEvalU ηStar t := fun t ht ↦ by
      have hm : t ∈ Icc (1 : ℝ) ((⌊t⌋₊ : ℝ) + 2) := ⟨ht, by linarith [Nat.lt_floor_add_one t]⟩
      rw [(jetEval_eq_of_coherent hηStar_mem.1 hm).1]
      exact (hloBound_pos t ht).trans_le (hηStar_mem.2.2.1 ⌊t⌋₊ ⟨t, hm⟩).1
    have huniq := eq_of_normalized_principal_sol hr_cont hp_cont hTξ_spec.2.1 hη_sl
      hηStar_init hη_init hηStar_pos hη_pos hTξ_spec.2.2.2.1 hη_not_int
    rw [hTξ_eq]
    funext n
    ext t
    · rw [← (jetEval_eq_of_coherent hηStar_mem.1 t.2).1, ← (jetEval_eq_of_coherent hp2_mem.1 t.2).1]
      exact (huniq t.1 t.2.1).1
    · have hd := (huniq t.1 t.2.1).2
      have hmul := mul_left_cancel₀ (hr_pos t.1 t.2.1).ne' hd
      rw [← (jetEval_eq_of_coherent hηStar_mem.1 t.2).2, ← (jetEval_eq_of_coherent hp2_mem.1 t.2).2]
      exact hmul
  -- Step 9: Continuous on `Ω` via closed graph + compact target, then apply Tychonoff!
  have hT_cont : ContinuousOn T Ω := by
    have : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_compact
    let f : Ω → Ω := fun ξ ↦ ⟨T ξ.1, hT_maps ξ.2⟩
    have hf_graph : (f.graph : Set (Ω × Ω)) =
        (Prod.map Subtype.val Subtype.val) ⁻¹' (Ω.graphOn T) := by
      ext ⟨u, v⟩
      change f u = v ↔ (u.1, v.1) ∈ Ω.graphOn T
      rw [mem_graphOn, Subtype.ext_iff]
      exact ⟨fun h ↦ ⟨u.2, h⟩, fun h ↦ h.2⟩
    have hf_closed : IsClosed (f.graph : Set (Ω × Ω)) := by
      rw [hf_graph]
      exact hT_closed.preimage (continuous_subtype_val.prodMap continuous_subtype_val)
    exact continuousOn_iff_continuous_domRestrict.mpr
      (continuous_subtype_val.comp (continuous_of_isClosed_graph hf_closed))
  obtain ⟨ξStar, hξStar_mem, hξStar_fix⟩ := exists_isFixedPt_of_locallyConvexSpace
    hΩ_ne hΩ_compact hΩ_conv hT_cont hT_maps
  -- Step 10: Extract the solution `x = jetEvalU ξStar` of Eq. (P)!
  have hspec := Classical.choose_spec (hT_ex ξStar hξStar_mem)
  have hfix_eq : Classical.choose (hT_ex ξStar hξStar_mem) = ξStar := by
    have h1 : T ξStar = ξStar := hξStar_fix
    dsimp [T] at h1; rwa [dite_eq_left hξStar_mem] at h1
  let x : ℝ → ℝ := jetEvalU ξStar
  let x' : ℝ → ℝ := jetEvalD ξStar
  have hsl := hspec.2.1
  rw [hfix_eq] at hsl
  have hx_init : x 1 = 1 := by
    have hm : (1 : ℝ) ∈ Icc (1 : ℝ) ((0 : ℕ) + 2) := ⟨le_rfl, by norm_num⟩
    dsimp [x]; rw [(jetEval_eq_of_coherent hξStar_mem.1 hm).1]; exact hξStar_mem.2.1
  have hx_pos : ∀ t ≥ (1 : ℝ), 0 < x t := fun t ht ↦ by
    have hm : t ∈ Icc (1 : ℝ) ((⌊t⌋₊ : ℝ) + 2) := ⟨ht, by linarith [Nat.lt_floor_add_one t]⟩
    dsimp [x]; rw [(jetEval_eq_of_coherent hξStar_mem.1 hm).1]
    exact (hloBound_pos t ht).trans_le (hξStar_mem.2.2.1 ⌊t⌋₊ ⟨t, hm⟩).1
  have hx'_np : ∀ t ≥ (1 : ℝ), x' t ≤ 0 := fun t ht ↦ by
    have hm : t ∈ Icc (1 : ℝ) ((⌊t⌋₊ : ℝ) + 2) := ⟨ht, by linarith [Nat.lt_floor_add_one t]⟩
    dsimp [x']; rw [(jetEval_eq_of_coherent hξStar_mem.1 hm).2]
    exact (hξStar_mem.2.2.2.1 ⌊t⌋₊ ⟨t, hm⟩).2
  have hx_lim : Tendsto x atTop (𝓝 0) := by
    have hlim := hspec.2.2.2.2; rwa [hfix_eq] at hlim
  refine ⟨x, isContMeanCurvBVP_iff.mpr ⟨⟨x', ?_, ?_, hx'_np⟩, hx_init, hx_pos, hx_lim⟩⟩
  · intro t ht
    have hd := hsl.hasDerivWithinAt_left ht
    rwa [mul_div_cancel_left₀ _ (hsl.ne_zero_weight ht)] at hd
  · intro t ht
    have hd := hsl.hasDerivWithinAt_right ht
    have heq_f : ∀ s ∈ Ici (1 : ℝ),
        a s * (x' s / Real.sqrt (1 + x' s ^ 2)) = a s / Real.sqrt (1 + x' s ^ 2) * x' s :=
      fun s _ ↦ by ring
    have heq_d : -(b t * (F (x t) / x t) * x t) = -(b t * F (x t)) := by
      field_simp [(hx_pos t ht).ne']
    exact (hd.congr heq_f (heq_f t ht)).congr_deriv heq_d

end FixedPointProof

/-! ### 3. Boundary Remark (`a(t) = t²`) and Concrete Nonlinear Witness -/

section RemarksAndWitness

/-- For `a(t) = t ^ 2`, the tail integral equals `A(t) = t⁻¹` for all `t > 0`. -/
theorem contTailInt_sq {t : ℝ} (ht : 0 < t) :
    contTailInt (fun s ↦ s ^ 2) t = t⁻¹ := by
  rw [contTailInt_apply, integral_Ici_eq_integral_Ioi]
  have hcongr : EqOn (fun s : ℝ ↦ (s ^ 2)⁻¹) (fun s : ℝ ↦ s ^ (-2 : ℝ)) (Ioi t) := fun s hs ↦ by
    have hs0 : 0 < s := ht.trans hs
    have hpow : s ^ (-2 : ℝ) = (s ^ ((2 : ℕ) : ℝ))⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le]
    change (s ^ 2)⁻¹ = s ^ (-2 : ℝ)
    rw [hpow, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ht]
  have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
  rw [h1, Real.rpow_neg_one]; ring

/-- **Line 892 remark**: for `a(t) = t ^ 2`, `α = inf_{t ≥ 1} a(t) A(t) = 1`, so Theorem 4
(which requires `α > 1`) does not apply immediately to `a(t) = t ^ 2`. -/
theorem contAlpha_sq : contAlpha (fun t ↦ t ^ 2) = 1 := by
  rw [contAlpha_def]
  have himg : (fun t ↦ t ^ 2 * contTailInt (fun s ↦ s ^ 2) t) '' Ici (1 : ℝ) = Ici (1 : ℝ) := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      have ht0 : 0 < t := zero_lt_one.trans_le ht
      dsimp only; rw [contTailInt_sq ht0, sq, mul_assoc, mul_inv_cancel₀ ht0.ne', mul_one]
      exact ht
    · intro hy
      have hy0 : 0 < y := zero_lt_one.trans_le hy
      refine ⟨y, hy, ?_⟩
      dsimp only; rw [contTailInt_sq hy0, sq, mul_assoc, mul_inv_cancel₀ hy0.ne', mul_one]
  rw [himg, csInf_Ici]

/-- **Non-vacuity witness for Theorem 4 (`exists_isContMeanCurvBVP`)**:
with `a(t) = t ^ (3/2)` (giving `A(t) = 2 t ^ (-1/2)` and `α = 2 > 1`, `γ = 2 / √3`),
nonlinear `F(u) = u ^ 3` (giving `L = 1`), strictly positive potential
`b(t) = ((3/8) / (t ^ (3/2) - (1/4) t ^ (1/2))) / (2 / √3)`, and explicit positive decreasing
principal solution `z₀(t) = t ^ (-1/2) - (1/4) t ^ (-3/2)`, all hypotheses of Theorem 4 hold
simultaneously and the continuous Kneser BVP Eq. (P) admits a solution. -/
theorem exists_contMeanCurvBVP_witness :
    let a : ℝ → ℝ := fun t ↦ t ^ (3 / 2 : ℝ)
    let F : ℝ → ℝ := fun u ↦ u ^ 3
    let γ : ℝ := 2 / Real.sqrt 3
    let b : ℝ → ℝ := fun t ↦ ((3 / 8 : ℝ) / (t ^ (3 / 2 : ℝ) - (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ))) / γ
    IsContAdmissibleA a ∧ IsContAdmissibleB a b ∧ IsContAdmissibleF F ∧
      1 < contAlpha a ∧ (∀ t ≥ (1 : ℝ), 0 < b t) ∧
      ∃ x : ℝ → ℝ, IsContMeanCurvBVP a b F x := by
  intro a F γ b
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have ha_pos : ∀ t ≥ (1 : ℝ), 0 < a t := fun t ht ↦
    Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _
  have ha_cont : ContinuousOn a (Ici (1 : ℝ)) := fun t ht ↦
    (Real.continuousAt_rpow_const t (3 / 2 : ℝ)
      (Or.inl (zero_lt_one.trans_le ht).ne')).continuousWithinAt
  have ha_int : IntegrableOn (fun s ↦ (a s)⁻¹) (Ici (1 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).congr_fun
      (fun s hs ↦ ?_) measurableSet_Ioi
    have hs0 : 0 < s := zero_lt_one.trans hs
    dsimp [a]; rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hs0.le]
  have ha : IsContAdmissibleA a := isContAdmissibleA_iff.mpr ⟨ha_cont, ha_pos, ha_int⟩
  have hA_eq : ∀ t ≥ (1 : ℝ), contTailInt a t = 2 * t ^ (-1 / 2 : ℝ) := fun t ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    rw [contTailInt_apply, integral_Ici_eq_integral_Ioi]
    have hcongr : EqOn (fun s ↦ (a s)⁻¹) (fun s ↦ s ^ (-3 / 2 : ℝ)) (Ioi t) := fun s hs ↦ by
      dsimp [a]; rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (ht0.trans hs).le]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) ht0]
    have h1 : (-3 / 2 : ℝ) + 1 = -1 / 2 := by norm_num
    rw [h1]; ring
  have hα_eq : contAlpha a = 2 := by
    rw [contAlpha_def]
    have himg : (fun t ↦ a t * contTailInt a t) '' Ici (1 : ℝ) = Ici (2 : ℝ) := by
      ext y; constructor
      · rintro ⟨t, (ht : 1 ≤ t), rfl⟩
        have ht0 : 0 < t := zero_lt_one.trans_le ht
        dsimp only; rw [hA_eq t ht]; dsimp [a]
        have hmul : t ^ (3 / 2 : ℝ) * (2 * t ^ (-1 / 2 : ℝ)) = 2 * t := by
          rw [mul_comm 2, ← mul_assoc, ← Real.rpow_add ht0]
          have h1 : (3 / 2 : ℝ) + (-1 / 2 : ℝ) = 1 := by norm_num
          rw [h1, Real.rpow_one]; ring
        rw [hmul]; exact show (2 : ℝ) ≤ 2 * t by linarith
      · intro (hy : 2 ≤ y)
        refine ⟨y / 2, show (1 : ℝ) ≤ y / 2 by linarith, ?_⟩
        have hy0 : 0 < y / 2 := by linarith
        dsimp only; rw [hA_eq (y / 2) (by linarith)]; dsimp [a]
        rw [mul_comm 2, ← mul_assoc, ← Real.rpow_add hy0]
        have h1 : (3 / 2 : ℝ) + (-1 / 2 : ℝ) = 1 := by norm_num
        rw [h1, Real.rpow_one]; ring
    rw [himg, csInf_Ici]
  have hα_gt1 : 1 < contAlpha a := by rw [hα_eq]; norm_num
  have hden_pos : ∀ t ≥ (1 : ℝ), (3 / 4 : ℝ) * t ^ (3 / 2 : ℝ) ≤
      t ^ (3 / 2 : ℝ) - (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ) := fun t ht ↦ by
    have hle : t ^ (1 / 2 : ℝ) ≤ t ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
    linarith
  have hb_pos : ∀ t ≥ (1 : ℝ), 0 < b t := fun t ht ↦ by
    have h1 : 0 < t ^ (3 / 2 : ℝ) - (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ) :=
      lt_of_lt_of_le (mul_pos (by norm_num) (ha_pos t ht)) (hden_pos t ht)
    dsimp [b]; positivity
  have hb_cont : ContinuousOn b (Ici (1 : ℝ)) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (Ici 1) := fun t ht ↦
      (Real.continuousAt_rpow_const t (1 / 2 : ℝ)
        (Or.inl (zero_lt_one.trans_le ht).ne')).continuousWithinAt
    refine (continuousOn_const.div (ha_cont.sub (continuousOn_const.mul h1))
      fun t ht ↦ ?_).div_const γ
    exact (lt_of_lt_of_le (mul_pos (by norm_num) (ha_pos t ht)) (hden_pos t ht)).ne'
  have hb_int : IntegrableOn (fun t ↦ b t * contTailInt a t) (Ici (1 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      (γ⁻¹)).mono' ?_ ?_
    · have hA_cont : ContinuousOn (contTailInt a) (Ici (1 : ℝ)) := fun t ht ↦
        (hasDerivWithinAt_contTailInt ha ht).continuousWithinAt
      exact ((hb_cont.mono Ioi_subset_Ici_self).mul
        (hA_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
      have ht1 : 1 ≤ t := ht.le
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hnn : 0 ≤ b t * contTailInt a t :=
        mul_nonneg (hb_pos t ht1).le (contTailInt_pos ha ht1).le
      rw [Real.norm_of_nonneg hnn, hA_eq t ht1]
      have hden_ge := hden_pos t ht1
      have hden_p : 0 < (3 / 4 : ℝ) * t ^ (3 / 2 : ℝ) := mul_pos (by norm_num) (ha_pos t ht1)
      have hb_le : b t ≤ ((1 / 2 : ℝ) / t ^ (3 / 2 : ℝ)) / γ := by
        dsimp [b]
        refine div_le_div_of_nonneg_right ?_ hγ_pos.le
        calc (3 / 8 : ℝ) / (t ^ (3 / 2 : ℝ) - (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ))
            ≤ (3 / 8 : ℝ) / ((3 / 4 : ℝ) * t ^ (3 / 2 : ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num) hden_p hden_ge
          _ = (1 / 2 : ℝ) / t ^ (3 / 2 : ℝ) := by field_simp [(ha_pos t ht1).ne']; ring
      have hprod : ((1 / 2 : ℝ) / t ^ (3 / 2 : ℝ)) / γ * (2 * t ^ (-1 / 2 : ℝ)) =
          γ⁻¹ * t ^ (-2 : ℝ) := by
        have hpow : t ^ (-1 / 2 : ℝ) / t ^ (3 / 2 : ℝ) = t ^ (-2 : ℝ) := by
          rw [← Real.rpow_sub ht0]; norm_num
        calc ((1 / 2 : ℝ) / t ^ (3 / 2 : ℝ)) / γ * (2 * t ^ (-1 / 2 : ℝ))
            = γ⁻¹ * (t ^ (-1 / 2 : ℝ) / t ^ (3 / 2 : ℝ)) := by
              field_simp [hγ_pos.ne', (ha_pos t ht1).ne']
          _ = γ⁻¹ * t ^ (-2 : ℝ) := by rw [hpow]
      calc b t * (2 * t ^ (-1 / 2 : ℝ))
          ≤ ((1 / 2 : ℝ) / t ^ (3 / 2 : ℝ)) / γ * (2 * t ^ (-1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hb_le (by positivity)
        _ = γ⁻¹ * t ^ (-2 : ℝ) := hprod
  have hb : IsContAdmissibleB a b :=
    isContAdmissibleB_iff.mpr ⟨hb_cont, fun t ht ↦ (hb_pos t ht).le, hb_int⟩
  have hF : IsContAdmissibleF F := by
    rw [isContAdmissibleF_iff]
    refine ⟨by dsimp [F]; fun_prop, fun u hu ↦ ?_, ⟨1, ?_⟩⟩
    · dsimp [F]; have : u ^ 3 * u = (u ^ 2) ^ 2 := by ring
      rw [this]; exact pow_pos (sq_pos_of_ne_zero hu) 2
    · refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [Iio_mem_nhds zero_lt_one] with u (hu1 : u < 1) (hu0 : 0 < u)
      dsimp [F]
      have : u ^ 3 / u = u ^ 2 := by field_simp [hu0.ne']
      rw [this]; nlinarith
  have hL_eq : contSupRatio F = 1 := by
    rw [contSupRatio_def]
    refine le_antisymm (csSup_le ⟨F 1 / 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_)
      (le_csSup (contSupRatio_bddAbove hF) ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [F]⟩)
    rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩
    dsimp [F]
    have : u ^ 3 / u = u ^ 2 := by field_simp [hu0.ne']
    rw [this]; nlinarith
  let z₀ : ℝ → ℝ := fun t ↦ t ^ (-1 / 2 : ℝ) - (1 / 4 : ℝ) * t ^ (-3 / 2 : ℝ)
  have hz₀_pos : ∀ t ≥ (1 : ℝ), 0 < z₀ t := fun t ht ↦ by
    have hle : t ^ (-3 / 2 : ℝ) ≤ t ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
    have hpos : 0 < t ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _
    dsimp [z₀]; linarith
  have hz₀_deriv : ∀ t ≥ (1 : ℝ),
      HasDerivWithinAt z₀ (-(1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ) + (3 / 8 : ℝ) * t ^ (-5 / 2 : ℝ))
        (Ici 1) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
    have h1 := (Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ))
      (Or.inl ht0)).hasDerivWithinAt (s := Ici 1)
    have h2 := ((Real.hasDerivAt_rpow_const (p := (-3 / 2 : ℝ)) (Or.inl ht0)).hasDerivWithinAt
      (s := Ici 1)).const_mul (1 / 4 : ℝ)
    refine (h1.sub h2).congr_deriv ?_
    have e1 : (-1 / 2 : ℝ) - 1 = -3 / 2 := by norm_num
    have e2 : (-3 / 2 : ℝ) - 1 = -5 / 2 := by norm_num
    rw [e1, e2]; ring
  have hz₀_anti : AntitoneOn z₀ (Ici (1 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
      (fun t ht ↦ (hz₀_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hz₀_deriv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
    have ht1 : 1 ≤ t := interior_subset ht
    have hle : t ^ (-5 / 2 : ℝ) ≤ t ^ (-3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    have hpos : 0 < t ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le ht1) _
    linarith
  have hγ_eq : contAlpha a / Real.sqrt (contAlpha a ^ 2 - 1) = γ := by
    rw [hα_eq]; dsimp [γ]; norm_num
  have hz₀_sol : IsContLinearODESol a
      (fun t ↦ (contAlpha a / Real.sqrt (contAlpha a ^ 2 - 1)) * contSupRatio F * b t) z₀ := by
    rw [isContLinearODESol_iff]
    refine ⟨fun t ↦ -(1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ) + (3 / 8 : ℝ) * t ^ (-5 / 2 : ℝ),
      hz₀_deriv, fun t ht ↦ ?_⟩
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have heq_f : ∀ s ∈ Ici (1 : ℝ),
        a s * (-(1 / 2 : ℝ) * s ^ (-3 / 2 : ℝ) + (3 / 8 : ℝ) * s ^ (-5 / 2 : ℝ)) =
        -(1 / 2 : ℝ) + (3 / 8 : ℝ) * s ^ (-1 : ℝ) := fun s hs ↦ by
      have hs0 : 0 < s := zero_lt_one.trans_le hs
      dsimp [a]
      calc s ^ (3 / 2 : ℝ) * (-(1 / 2 : ℝ) * s ^ (-3 / 2 : ℝ) + (3 / 8 : ℝ) * s ^ (-5 / 2 : ℝ))
          = -(1 / 2 : ℝ) * (s ^ (3 / 2 : ℝ) * s ^ (-3 / 2 : ℝ)) +
            (3 / 8 : ℝ) * (s ^ (3 / 2 : ℝ) * s ^ (-5 / 2 : ℝ)) := by ring
        _ = -(1 / 2 : ℝ) * s ^ ((3 / 2 : ℝ) + (-3 / 2 : ℝ)) +
            (3 / 8 : ℝ) * s ^ ((3 / 2 : ℝ) + (-5 / 2 : ℝ)) := by
            rw [Real.rpow_add hs0, Real.rpow_add hs0]
        _ = -(1 / 2 : ℝ) + (3 / 8 : ℝ) * s ^ (-1 : ℝ) := by norm_num
    have hd : HasDerivWithinAt (fun s ↦ -(1 / 2 : ℝ) + (3 / 8 : ℝ) * s ^ (-1 : ℝ))
        (-(3 / 8 : ℝ) * t ^ (-2 : ℝ)) (Ici 1) t := by
      have h1 := ((Real.hasDerivAt_rpow_const (p := (-1 : ℝ)) (Or.inl ht0.ne')).hasDerivWithinAt
        (s := Ici 1)).const_mul (3 / 8 : ℝ) |>.const_add (-(1 / 2 : ℝ))
      refine h1.congr_deriv ?_
      have e1 : (-1 : ℝ) - 1 = -2 := by norm_num
      rw [e1]; ring
    refine (hd.congr heq_f (heq_f t ht)).congr_deriv ?_
    rw [hγ_eq, hL_eq, mul_one]
    dsimp [b, z₀]
    rw [mul_div_cancel₀ _ hγ_pos.ne']
    have hden_ne : t ^ (3 / 2 : ℝ) - (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ) ≠ 0 :=
      (lt_of_lt_of_le (mul_pos (by norm_num) (ha_pos t ht)) (hden_pos t ht)).ne'
    have hfac : (t ^ (3 / 2 : ℝ) - (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ)) * t ^ (-2 : ℝ) =
        t ^ (-1 / 2 : ℝ) - (1 / 4 : ℝ) * t ^ (-3 / 2 : ℝ) := by
      calc (t ^ (3 / 2 : ℝ) - (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ)) * t ^ (-2 : ℝ)
          = t ^ (3 / 2 : ℝ) * t ^ (-2 : ℝ) - (1 / 4 : ℝ) * (t ^ (1 / 2 : ℝ) * t ^ (-2 : ℝ)) := by
            ring
        _ = t ^ ((3 / 2 : ℝ) + (-2 : ℝ)) - (1 / 4 : ℝ) * t ^ ((1 / 2 : ℝ) + (-2 : ℝ)) := by
            rw [Real.rpow_add ht0, Real.rpow_add ht0]
        _ = t ^ (-1 / 2 : ℝ) - (1 / 4 : ℝ) * t ^ (-3 / 2 : ℝ) := by norm_num
    rw [← hfac]
    have hmul_eq : -(3 / 8 : ℝ) * t ^ (-2 : ℝ) =
        -((3 / 8 : ℝ) / (t ^ (3 / 2 : ℝ) - (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ)) *
          ((t ^ (3 / 2 : ℝ) - (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ)) * t ^ (-2 : ℝ))) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hden_ne]; ring
    exact hmul_eq
  have hz₀_princ : IsPrincipalSol a
      (fun t ↦ (contAlpha a / Real.sqrt (contAlpha a ^ 2 - 1)) * contSupRatio F * b t) z₀ := by
    refine (isPrincipalSol_iff_not_integrableOn ha_cont ha_pos
      (hb_cont.const_mul _) hz₀_sol le_rfl fun t ht ↦ (hz₀_pos t ht).ne').mpr ?_
    refine not_integrableOn_of_le_mul_contTailInt (N := 1 / 2) ha le_rfl (by norm_num)
      ha_pos (fun _ _ ↦ le_rfl) hz₀_pos fun t ht ↦ ?_
    rw [hA_eq t ht]; dsimp [z₀]
    have hnn : 0 ≤ (1 / 4 : ℝ) * t ^ (-3 / 2 : ℝ) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_le_one.trans ht) _)
    linarith
  exact ⟨ha, hb, hF, hα_gt1, hb_pos,
    exists_isContMeanCurvBVP ha hb hF hα_gt1 hz₀_princ hz₀_pos hz₀_anti⟩

end RemarksAndWitness

end Papers.arxiv_2011_12048
