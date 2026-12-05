module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Banholzer, Tim Keil, Luca Mechelli,
   Mario Ohlberger, Felix Schindler, Stefan Volkwein, "An adaptive projected Newton
   non-conforming dual approach for trust-region reduced basis approximation of PDE-constrained
   parameter optimization", arXiv:2012.11653v1, https://arxiv.org/abs/2012.11653. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Papers.arxiv_2012_11653.TrustRegionDefs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# AGC Line-Search Bounds and Global Convergence of the TR-RB Method

Formalization of the uniform equicontinuity condition (Assumption VII and Heine–Cantor bridge),
AGC backtracking line-search lower and upper bounds (Theorem 3.6, together with the sharp
nonnegativity-repaired upper bound and genuine-carrier counterexample to the unguarded formula),
and global first-order criticality convergence (Theorem 3.8) from Section 3.2 of Banholzer, Keil,
Mechelli, Ohlberger, Schindler, and Volkwein (`arXiv:2012.11653v1`), under standard Lean axioms.

## Main declarations

- **Uniform equicontinuity (Assumption VII)**: `uniformEquicontinuousOn_iff_metric`,
  `uniformEquicontinuousOn_exists_le_modulus`, `uniformEquicontinuousOn_of_eventually_eq`.
- **AGC line-search bounds (Theorem 3.6)**: `agc_linesearch_sufficient`,
  `agc_index_upper_bound_repaired`, `agc_index_upper_bound_of_le_inv`, `rpow_agcIndex_ge_min`,
  `agc_upper_bound_source_discrepancy_counterexample`.
- **Global convergence (Theorem 3.8)**: `tendsto_focResidual_zero`,
  `focResidual_eq_zero_of_mapClusterPt`, `variational_ineq_of_mapClusterPt`,
  `focResidual_eq_zero_of_subseq`, `exists_clusterPt_critical_of_trrbRun`.
- **Non-vacuity witness**: `trrb_fin2_nondegenerate_witness`.

## Source correspondence

Anchored to Section 3.2 of
`paper_2.tex` (`arXiv:2012.11653v1`):

- Assumption VII (`\label{asmpt:unif_cont_q}`, lines 1068–1075) and Heine–Cantor justification:
  `_root_.UniformEquicontinuousOn`, `uniformEquicontinuousOn_iff_metric`,
  `uniformEquicontinuousOn_of_eventually_eq`.
- Theorem 3.6 (`\label{thm:linesearch-agc}`, lines 1076–1126): `agc_linesearch_sufficient`
  (`(3.13)`, `\eqref{j_low_bound}`), `agc_index_upper_bound_repaired`,
  `agc_index_upper_bound_of_le_inv` (`(3.14)`, `\eqref{j_up_bound}`), `rpow_agcIndex_ge_min`, and
  `agc_upper_bound_source_discrepancy_counterexample`.
- Theorem 3.8 (`\label{Thm:convergence_of_TR}`, lines 1150–1217):
  `tendsto_focResidual_zero`, `focResidual_eq_zero_of_mapClusterPt`,
  `variational_ineq_of_mapClusterPt`, `focResidual_eq_zero_of_subseq`,
  `exists_clusterPt_critical_of_trrbRun` (`(3.17)`, `\eqref{First-order_critical_condition}`).

## Formalization Notes

- Equation `(3.14)` (`\eqref{j_up_bound}`) in Theorem 3.6 of `arXiv:2012.11653v1` states
  $j_c^{(k)} \le \log_\kappa(\theta \kappa)$, where
  $\theta = \min\{2(1 - \kappa_{\mathrm{arm}})/C_L,\, \eta((1 - \beta_3)\tau_{\mathrm{mac}})/C\}$.
  Because $j_c^{(k)} \in \mathbb{N}$ satisfies $j_c^{(k)} \ge 0$ and $\kappa \in (0, 1)$, whenever
  $\theta\kappa > 1$ we have $\log_\kappa(\theta\kappa) < 0 \le j_c^{(k)}$, so the unguarded bound
  fails (`agc_upper_bound_source_discrepancy_counterexample`). The sharp bound valid for all
  positive parameters is $j_c^{(k)} \le \max(0, \log_\kappa(\theta\kappa))$
  (`agc_index_upper_bound_repaired`), which implies $\kappa^{j_c^{(k)}} \ge \min(1, \theta\kappa)$
  (`rpow_agcIndex_ge_min`) as required in the proof of Theorem 3.8.
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace Real Topology

namespace Papers.arxiv_2012_11653

/-! ### Assumption VII and Heine–Cantor Uniform Equicontinuity -/

section UniformEquicontinuity

/-- Metric characterization of Mathlib's `UniformEquicontinuousOn` on parameter sets in
`EuclideanSpace ℝ (Fin P)` with values in `ℝ`. -/
theorem uniformEquicontinuousOn_iff_metric {P : ℕ} {ι : Type*}
    {q : ι → EuclideanSpace ℝ (Fin P) → ℝ} {S : Set (EuclideanSpace ℝ (Fin P))} :
    UniformEquicontinuousOn q S ↔
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ k : ι, ∀ μ ∈ S, ∀ ν ∈ S,
        ‖μ - ν‖ < η → |q k μ - q k ν| < ε := by
  rw [← uniformEquicontinuous_restrict_iff, Metric.uniformEquicontinuous_iff]
  constructor
  · intro h ε hε
    obtain ⟨η, hη, hb⟩ := h ε hε
    refine ⟨η, hη, fun k μ hμ ν hν hdist ↦ ?_⟩
    have h1 := hb ⟨μ, hμ⟩ ⟨ν, hν⟩ (by change dist μ ν < η; rwa [dist_eq_norm]) k
    simpa only [Function.comp_apply, Set.domRestrict_apply, Real.dist_eq] using h1
  · intro h ε hε
    obtain ⟨η, hη, hb⟩ := h ε hε
    refine ⟨η, hη, fun ⟨μ, hμ⟩ ⟨ν, hν⟩ hdist k ↦ ?_⟩
    change dist μ ν < η at hdist
    rw [dist_eq_norm] at hdist
    have h1 := hb k μ hμ ν hν hdist
    simpa only [Function.comp_apply, Set.domRestrict_apply, Real.dist_eq] using h1

/-- Closed-ball modulus extraction from Mathlib's `UniformEquicontinuousOn` (obtained by halving
`η`). -/
theorem uniformEquicontinuousOn_exists_le_modulus {P : ℕ} {ι : Type*}
    {q : ι → EuclideanSpace ℝ (Fin P) → ℝ} {S : Set (EuclideanSpace ℝ (Fin P))}
    (hq : UniformEquicontinuousOn q S) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ k : ι, ∀ μ ∈ S, ∀ ν ∈ S,
      ‖μ - ν‖ ≤ η → |q k μ - q k ν| < ε := by
  obtain ⟨η₀, hη₀, hbound⟩ := uniformEquicontinuousOn_iff_metric.mp hq ε hε
  refine ⟨η₀ / 2, half_pos hη₀, fun k μ hμ ν hν hdist ↦ ?_⟩
  exact hbound k μ hμ ν hν (lt_of_le_of_lt hdist (half_lt_self hη₀))

/-- Heine–Cantor bridge for Assumption VII (`paper_2.tex:1074–1075`): if each `q k` is continuous
on the compact box `trBox μa μb` and the sequence stabilizes after finitely many enrichments
(`∀ k ≥ K, q k = q K`), then `q` satisfies Mathlib's `UniformEquicontinuousOn` on `trBox μa μb`. -/
theorem uniformEquicontinuousOn_of_eventually_eq {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    {q : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    (hCont : ∀ k : ℕ, ContinuousOn (q k) (trBox μa μb))
    {K : ℕ} (hStab : ∀ k : ℕ, K ≤ k → ∀ x ∈ trBox μa μb, q k x = q K x) :
    UniformEquicontinuousOn q (trBox μa μb) := by
  rw [uniformEquicontinuousOn_iff_metric]
  intro ε hε
  have hMod : ∀ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ μ ∈ trBox μa μb, ∀ ν ∈ trBox μa μb,
      ‖μ - ν‖ < η → |q k μ - q k ν| < ε := by
    intro k
    have hUC := (isCompact_trBox μa μb).uniformContinuousOn_of_continuous (hCont k)
    obtain ⟨η, hη, hBound⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
    exact ⟨η, hη, fun μ hμ ν hν hlt ↦ by
      have h := hBound μ hμ ν hν (by rwa [dist_eq_norm])
      rwa [Real.dist_eq] at h⟩
  choose ηf hηf_pos hηf_bound using hMod
  let Sfin : Finset ℕ := Finset.range (K + 1)
  have hSfin_ne : Sfin.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
  let ηMin : ℝ := Sfin.inf' hSfin_ne ηf
  have hηMin_pos : 0 < ηMin := (Finset.lt_inf'_iff hSfin_ne).mpr fun k _ ↦ hηf_pos k
  refine ⟨ηMin, hηMin_pos, fun k μ hμ ν hν hlt ↦ ?_⟩
  by_cases hk : k ≤ K
  · have hmem : k ∈ Sfin := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    exact hηf_bound k μ hμ ν hν (lt_of_lt_of_le hlt (Finset.inf'_le ηf hmem))
  · have hkK : K ≤ k := le_of_not_ge hk
    have hmemK : K ∈ Sfin := Finset.mem_range.mpr (Nat.lt_succ_self K)
    rw [hStab k hkK μ hμ, hStab k hkK ν hν]
    exact hηf_bound K μ hμ ν hν (lt_of_lt_of_le hlt (Finset.inf'_le ηf hmemK))

end UniformEquicontinuity

/-! ### Line-Search Bounds (Theorem 3.6) and Global Convergence (Theorem 3.8) -/

section LineSearchAndConvergence

private lemma continuousOn_gradient_eval {P : ℕ}
    {gradJ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {x y : EuclideanSpace ℝ (Fin P)} {CL : ℝ}
    (hLip : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      ‖gradJ (x - t₁ • y) - gradJ (x - t₂ • y)‖ ≤ CL * ‖(x - t₁ • y) - (x - t₂ • y)‖) :
    ContinuousOn (fun t : ℝ ↦ ⟪gradJ (x - t • y), y⟫_ℝ) (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  by_cases hy : y = 0
  · refine ⟨1, zero_lt_one, fun s _ _ ↦ ?_⟩
    simp [hy, hε]
  · let M : ℝ := max CL 0 * ‖y‖ ^ 2 + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨ε / M, div_pos hε hM_pos, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq, ← inner_sub_left]
    have hcs : |⟪gradJ (x - s • y) - gradJ (x - t • y), y⟫_ℝ| ≤
        ‖gradJ (x - s • y) - gradJ (x - t • y)‖ * ‖y‖ :=
      abs_real_inner_le_norm _ _
    have hlip := hLip s hs t ht
    have hdiff_pt : (x - s • y) - (x - t • y) = (t - s) • y := by
      rw [sub_smul]; abel
    rw [hdiff_pt, norm_smul, Real.norm_eq_abs, abs_sub_comm] at hlip
    have hmul : ‖gradJ (x - s • y) - gradJ (x - t • y)‖ ≤ max CL 0 * (|s - t| * ‖y‖) :=
      hlip.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
    calc |⟪gradJ (x - s • y) - gradJ (x - t • y), y⟫_ℝ|
        ≤ (max CL 0 * (|s - t| * ‖y‖)) * ‖y‖ :=
          hcs.trans (mul_le_mul_of_nonneg_right hmul (norm_nonneg _))
      _ = (max CL 0 * ‖y‖ ^ 2) * |s - t| := by ring
      _ < M * (ε / M) := by
          rw [Real.dist_eq] at hdist
          have hlt1 : max CL 0 * ‖y‖ ^ 2 < M := by dsimp [M]; linarith
          by_cases hst : |s - t| = 0
          · rw [hst, mul_zero]; positivity
          · have hst_pos : 0 < |s - t| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hst)
            have := mul_lt_mul_of_pos_right hlt1 hst_pos
            have := mul_lt_mul_of_pos_left hdist hM_pos
            linarith
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'

private lemma sub_trialStepPoint_armijo_bound {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i) {Jred : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : EuclideanSpace ℝ (Fin P)} (hμ : μ ∈ trBox μa μb)
    (hDiff : ∀ z, HasGradientAt Jred (gradJr z) z) {CL : ℝ}
    (hLip : ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb, ‖gradJr x - gradJr y‖ ≤ CL * ‖x - y‖)
    {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) :
    let μTrial := trialStepPoint μa μb μ κ (-gradJr μ) j
    Jred μTrial - Jred μ ≤ -(1 / κ ^ j - CL / 2) * ‖μTrial - μ‖ ^ 2 := by
  intro μTrial
  let y : EuclideanSpace ℝ (Fin P) := μ - μTrial
  have hμTrial_mem : μTrial ∈ trBox μa μb := by
    dsimp [μTrial]; rw [trialStepPoint_def]; exact boxProj_mem hBox _
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, μ - t • y ∈ trBox μa μb := by
    intro t ht
    have heq : μ - t • y = (1 - t) • μ + t • μTrial := by
      dsimp [y]; rw [smul_sub, sub_smul, one_smul]; abel
    rw [heq]
    exact (convex_trBox μa μb) hμ hμTrial_mem (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hLip_seg : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      ‖gradJr (μ - t₁ • y) - gradJr (μ - t₂ • y)‖ ≤
        CL * ‖(μ - t₁ • y) - (μ - t₂ • y)‖ := fun t₁ ht₁ t₂ ht₂ ↦
    hLip _ (hseg t₁ ht₁) _ (hseg t₂ ht₂)
  have hCont : ContinuousOn (fun t : ℝ ↦ ⟪gradJr (μ - t • y), y⟫_ℝ) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_gradient_eval hLip_seg
  have hDeriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Jred (μ - s • y)) (-⟪gradJr (μ - t • y), y⟫_ℝ) t := by
    intro t _
    have hline0 : HasDerivAt (fun s : ℝ ↦ μ - s • y) (0 - (1 : ℝ) • y) t :=
      (hasDerivAt_const t μ).sub ((hasDerivAt_id' t).smul_const y)
    have hline : HasDerivAt (fun s : ℝ ↦ μ - s • y) (-y) t := by
      simpa only [one_smul, zero_sub] using hline0
    have hgrad := (hDiff (μ - t • y)).hasFDerivAt.comp_hasDerivAt t hline
    refine hgrad.congr_deriv ?_
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P)) (gradJr (μ - t • y))) (-y) =
      -⟪gradJr (μ - t • y), y⟫_ℝ
    simp only [InnerProductSpace.toDual_apply_apply, inner_neg_right]
  have hInt : IntervalIntegrable (fun t : ℝ ↦ ⟪gradJr (μ - t • y), y⟫_ℝ)
      MeasureTheory.volume 0 1 := hCont.intervalIntegrable_of_Icc zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hDeriv t (by simpa [Set.uIcc_of_le zero_le_one] using ht)) hInt.neg
  simp only [zero_smul, sub_zero, one_smul, show μ - y = μTrial by dsimp [y]; abel,
    intervalIntegral.integral_neg] at hFTC
  have hdiff_J : Jred μ - Jred μTrial = ∫ t in (0 : ℝ)..1, ⟪gradJr (μ - t • y), y⟫_ℝ := by
    linarith
  have hSplit : ∫ t in (0 : ℝ)..1, ⟪gradJr (μ - t • y), y⟫_ℝ =
      ⟪gradJr μ, y⟫_ℝ + ∫ t in (0 : ℝ)..1, ⟪gradJr (μ - t • y) - gradJr μ, y⟫_ℝ := by
    have hConst : IntervalIntegrable (fun _ : ℝ ↦ ⟪gradJr μ, y⟫_ℝ)
        MeasureTheory.volume 0 1 := intervalIntegrable_const
    have hSub : IntervalIntegrable (fun t : ℝ ↦ ⟪gradJr (μ - t • y) - gradJr μ, y⟫_ℝ)
        MeasureTheory.volume 0 1 := by
      simpa only [inner_sub_left] using hInt.sub hConst
    have hAdd := intervalIntegral.integral_add hConst hSub
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hAdd
    rw [← hAdd]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [inner_sub_left]; ring
  have hIntEst : |∫ t in (0 : ℝ)..1, ⟪gradJr (μ - t • y) - gradJr μ, y⟫_ℝ| ≤
      (CL / 2) * ‖y‖ ^ 2 := by
    have hBound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        ‖⟪gradJr (μ - t • y) - gradJr μ, y⟫_ℝ‖ ≤ CL * ‖y‖ ^ 2 * t := by
      intro t ht
      have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hcs := abs_real_inner_le_norm (gradJr (μ - t • y) - gradJr μ) y
      have hlip := hLip _ (hseg t ht_cc) _ hμ
      rw [show (μ - t • y) - μ = (-t) • y by rw [neg_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1.le] at hlip
      rw [Real.norm_eq_abs]
      calc |⟪gradJr (μ - t • y) - gradJr μ, y⟫_ℝ|
          ≤ ‖gradJr (μ - t • y) - gradJr μ‖ * ‖y‖ := hcs
        _ ≤ (CL * (t * ‖y‖)) * ‖y‖ :=
            mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = CL * ‖y‖ ^ 2 * t := by ring
    have hMaj : IntervalIntegrable (fun t : ℝ ↦ CL * ‖y‖ ^ 2 * t)
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have hMajEq : ∫ t in (0 : ℝ)..1, CL * ‖y‖ ^ 2 * t = (CL / 2) * ‖y‖ ^ 2 := by
      have hConstMul : ∫ t in (0 : ℝ)..1, CL * ‖y‖ ^ 2 * t =
          (CL * ‖y‖ ^ 2) * ∫ t in (0 : ℝ)..1, t :=
        intervalIntegral.integral_const_mul (CL * ‖y‖ ^ 2) (fun t : ℝ ↦ t)
      rw [hConstMul, integral_id]
      norm_num
      ring
    have hAbs := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall hBound) hMaj
    simpa only [Real.norm_eq_abs, hMajEq] using hAbs
  have hKelley : ‖y‖ ^ 2 ≤ κ ^ j * ⟪gradJr μ, y⟫_ℝ := by
    have h := norm_sub_boxProj_pow_smul_sq_le hBox hμ (gradJr μ) j hκ
    have hTrial : trialStepPoint μa μb μ κ (-gradJr μ) j =
        boxProj μa μb (μ - (κ ^ j) • gradJr μ) := by
      rw [trialStepPoint_def, smul_neg, sub_eq_add_neg]
    simpa only [y, μTrial, hTrial] using h
  have hκ_pos : 0 < κ ^ j := pow_pos hκ.1 j
  have hGradLower : (1 / κ ^ j) * ‖y‖ ^ 2 ≤ ⟪gradJr μ, y⟫_ℝ := by
    rw [one_div, inv_mul_le_iff₀ hκ_pos]
    exact hKelley
  have hEstLower : -(CL / 2) * ‖y‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ⟪gradJr (μ - t • y) - gradJr μ, y⟫_ℝ := by
    have h := (abs_le.mp hIntEst).1
    linarith
  have hy_norm : ‖y‖ = ‖μTrial - μ‖ := norm_sub_rev μ μTrial
  rw [← hy_norm]
  linarith

/-- Sufficient backtracking condition for the AGC line search (Theorem 3.6, `\eqref{j_low_bound}`):
for any `j : ℕ` satisfying `Real.logb κ (min (2 * (1 - κArm) / CL) (η / C)) ≤ j`, the trial step
`trialStepPoint μa μb (μ k) κ (-gradJr k (μ k)) j` satisfies `SatisfiesArmijoAndTR`. -/
theorem agc_linesearch_sufficient {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i)
    {Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : ℕ → EuclideanSpace ℝ (Fin P)} {δ : ℕ → ℝ}
    {κ κArm β₃ τMac CL C η : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hκArm : κArm ∈ Set.Ioo (0 : ℝ) 1)
    (hβ₃ : β₃ ∈ Set.Ioo (0 : ℝ) 1) (hCL : 0 < CL) (hC : 0 < C) (hη : 0 < η)
    (hμ : ∀ k, μ k ∈ trBox μa μb)
    (hDiff : ∀ k z, HasGradientAt (Jred k) (gradJr k z) z)
    (hLip : ∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖gradJr k x - gradJr k y‖ ≤ CL * ‖x - y‖)
    (hGradBound : ∀ k, ‖gradJr k (μ k)‖ ≤ C)
    (hQBound : ∀ k, trErrorRatio (ΔJ k) (Jred k) (μ k) ≤ β₃ * δ k)
    (hδ : ∀ k, τMac < δ k)
    (hMod : ∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖x - y‖ ≤ η → |trErrorRatio (ΔJ k) (Jred k) x - trErrorRatio (ΔJ k) (Jred k) y| <
        (1 - β₃) * τMac)
    (k j : ℕ)
    (hj : Real.logb κ (min (2 * (1 - κArm) / CL) (η / C)) ≤ (j : ℝ)) :
    SatisfiesArmijoAndTR (Jred k) (ΔJ k) μa μb (μ k) κArm κ (δ k) (-gradJr k (μ k)) j := by
  let θ : ℝ := min (2 * (1 - κArm) / CL) (η / C)
  have hθ_pos : 0 < θ := lt_min (div_pos (mul_pos two_pos (sub_pos.mpr hκArm.2)) hCL)
    (div_pos hη hC)
  have hκ_rpow : κ ^ (j : ℝ) ≤ θ := by
    calc κ ^ (j : ℝ) ≤ κ ^ Real.logb κ θ :=
          Real.rpow_le_rpow_of_exponent_ge hκ.1 hκ.2.le hj
      _ = θ := Real.rpow_logb hκ.1 hκ.2.ne hθ_pos
  have hκ_pow : κ ^ j ≤ θ := by
    simpa only [Real.rpow_natCast] using hκ_rpow
  have hκArm_pow : κ ^ j ≤ 2 * (1 - κArm) / CL := hκ_pow.trans (min_le_left _ _)
  have hη_pow : κ ^ j ≤ η / C := hκ_pow.trans (min_le_right _ _)
  have hκj_pos : 0 < κ ^ j := pow_pos hκ.1 j
  rw [satisfiesArmijoAndTR_iff]
  refine ⟨?_, ?_⟩
  · rw [satisfiesArmijo_iff]
    have hEst := sub_trialStepPoint_armijo_bound hBox (hμ k) (hDiff k) (hLip k) hκ j
    have hCoef : CL / 2 ≤ (1 - κArm) / κ ^ j := by
      have h1 : CL * κ ^ j ≤ 2 * (1 - κArm) := by
        rw [le_div_iff₀ hCL] at hκArm_pow; linarith
      rw [le_div_iff₀ hκj_pos]
      linarith
    have hCoef2 : -(1 / κ ^ j - CL / 2) ≤ -(κArm / κ ^ j) := by
      have h1 : 1 / κ ^ j - CL / 2 ≥ 1 / κ ^ j - (1 - κArm) / κ ^ j := by linarith
      have h2 : 1 / κ ^ j - (1 - κArm) / κ ^ j = κArm / κ ^ j := by ring
      linarith
    exact hEst.trans (mul_le_mul_of_nonneg_right hCoef2
      (sq_nonneg ‖trialStepPoint μa μb (μ k) κ (-gradJr k (μ k)) j - μ k‖))
  · let μTrial := trialStepPoint μa μb (μ k) κ (-gradJr k (μ k)) j
    have hTrialEq : μTrial = boxProj μa μb (μ k + (κ ^ j) • (-gradJr k (μ k))) :=
      trialStepPoint_def _ _ _ _ _ _
    have hμTrial_mem : μTrial ∈ trBox μa μb := by rw [hTrialEq]; exact boxProj_mem hBox _
    have hStepNorm : ‖μTrial - μ k‖ ≤ η := by
      have hProj := norm_boxProj_sub_le hBox (μ k + (κ ^ j) • (-gradJr k (μ k))) (μ k)
      rw [boxProj_eq_self_of_mem (hμ k), add_sub_cancel_left, norm_smul, norm_neg,
        Real.norm_of_nonneg hκj_pos.le, ← hTrialEq] at hProj
      calc ‖μTrial - μ k‖ ≤ κ ^ j * ‖gradJr k (μ k)‖ := hProj
        _ ≤ (η / C) * C := mul_le_mul hη_pow (hGradBound k) (norm_nonneg _) (div_pos hη hC).le
        _ = η := div_mul_cancel₀ η hC.ne'
    have hModDiff := hMod k μTrial hμTrial_mem (μ k) (hμ k) hStepNorm
    have hQ := hQBound k
    have hAbs := (abs_lt.mp hModDiff).2
    have hδ_pos : (1 - β₃) * τMac ≤ (1 - β₃) * δ k :=
      mul_le_mul_of_nonneg_left (hδ k).le (sub_pos.mpr hβ₃.2).le
    have hStrict : trErrorRatio (ΔJ k) (Jred k) μTrial < δ k :=
      calc trErrorRatio (ΔJ k) (Jred k) μTrial
          = (trErrorRatio (ΔJ k) (Jred k) μTrial - trErrorRatio (ΔJ k) (Jred k) (μ k)) +
              trErrorRatio (ΔJ k) (Jred k) (μ k) := by ring
        _ ≤ |trErrorRatio (ΔJ k) (Jred k) μTrial - trErrorRatio (ΔJ k) (Jred k) (μ k)| +
              β₃ * δ k := add_le_add (le_abs_self _) hQ
        _ < (1 - β₃) * τMac + β₃ * δ k := by linarith
        _ ≤ δ k := by linarith
    exact hStrict.le

/-- Sharp unconditionally valid upper bound on the AGC backtracking index `j_c^{(k)}`:
`(agcIndex hEx : ℝ) ≤ max 0 (Real.logb κ (min (2 * (1 - κArm) * κ / CL) (η * κ / C)))`. -/
theorem agc_index_upper_bound_repaired {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i)
    {Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : ℕ → EuclideanSpace ℝ (Fin P)} {δ : ℕ → ℝ}
    {κ κArm β₃ τMac CL C η : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hκArm : κArm ∈ Set.Ioo (0 : ℝ) 1)
    (hβ₃ : β₃ ∈ Set.Ioo (0 : ℝ) 1) (hCL : 0 < CL) (hC : 0 < C) (hη : 0 < η)
    (hμ : ∀ k, μ k ∈ trBox μa μb)
    (hDiff : ∀ k z, HasGradientAt (Jred k) (gradJr k z) z)
    (hLip : ∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖gradJr k x - gradJr k y‖ ≤ CL * ‖x - y‖)
    (hGradBound : ∀ k, ‖gradJr k (μ k)‖ ≤ C)
    (hQBound : ∀ k, trErrorRatio (ΔJ k) (Jred k) (μ k) ≤ β₃ * δ k)
    (hδ : ∀ k, τMac < δ k)
    (hMod : ∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖x - y‖ ≤ η → |trErrorRatio (ΔJ k) (Jred k) x - trErrorRatio (ΔJ k) (Jred k) y| <
        (1 - β₃) * τMac)
    (k : ℕ)
    (hEx : ∃ j : ℕ,
      SatisfiesArmijoAndTR (Jred k) (ΔJ k) μa μb (μ k) κArm κ (δ k) (-gradJr k (μ k)) j) :
    (agcIndex hEx : ℝ) ≤ max 0 (Real.logb κ (min (2 * (1 - κArm) * κ / CL) (η * κ / C))) := by
  let θ : ℝ := min (2 * (1 - κArm) / CL) (η / C)
  have hθ_pos : 0 < θ := lt_min (div_pos (mul_pos two_pos (sub_pos.mpr hκArm.2)) hCL)
    (div_pos hη hC)
  have hMinEq : min (2 * (1 - κArm) * κ / CL) (η * κ / C) = θ * κ := by
    have h1 : 2 * (1 - κArm) * κ / CL = (2 * (1 - κArm) / CL) * κ := by ring
    have h2 : η * κ / C = (η / C) * κ := by ring
    rw [h1, h2, ← min_mul_of_nonneg _ _ hκ.1.le]
  rw [hMinEq]
  let N : ℕ := Nat.ceil (Real.logb κ θ)
  have hN_ge : Real.logb κ θ ≤ (N : ℝ) := Nat.le_ceil (Real.logb κ θ)
  have hSatN : SatisfiesArmijoAndTR (Jred k) (ΔJ k) μa μb (μ k) κArm κ (δ k)
      (-gradJr k (μ k)) N :=
    agc_linesearch_sufficient hBox hκ hκArm hβ₃ hCL hC hη hμ hDiff hLip hGradBound
      hQBound hδ hMod k N (by simpa [θ] using hN_ge)
  have hFind_le : (agcIndex hEx : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast agcIndex_le hEx hSatN
  have hLogSelf : Real.logb κ κ = 1 := by
    rw [Real.logb, div_self (Real.log_neg hκ.1 hκ.2).ne]
  have hLogAdd : Real.logb κ (θ * κ) = Real.logb κ θ + 1 := by
    rw [Real.logb_mul hθ_pos.ne' hκ.1.ne', hLogSelf]
  by_cases hNonpos : Real.logb κ θ ≤ 0
  · have hN0 : N = 0 := Nat.ceil_eq_zero.mpr hNonpos
    rw [hN0, Nat.cast_zero] at hFind_le
    exact hFind_le.trans (le_max_left _ _)
  · have hPos : 0 < Real.logb κ θ := lt_of_not_ge hNonpos
    have hCeilLt : (N : ℝ) < Real.logb κ θ + 1 := Nat.ceil_lt_add_one hPos.le
    rw [← hLogAdd] at hCeilLt
    exact (hFind_le.trans hCeilLt.le).trans (le_max_right _ _)

/-- Original upper bound from Theorem 3.6 (`\eqref{j_up_bound}`) holds whenever
`min (2 * (1 - κArm) * κ / CL) (η * κ / C) ≤ 1`. -/
theorem agc_index_upper_bound_of_le_inv {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i)
    {Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : ℕ → EuclideanSpace ℝ (Fin P)} {δ : ℕ → ℝ}
    {κ κArm β₃ τMac CL C η : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hκArm : κArm ∈ Set.Ioo (0 : ℝ) 1)
    (hβ₃ : β₃ ∈ Set.Ioo (0 : ℝ) 1) (hCL : 0 < CL) (hC : 0 < C) (hη : 0 < η)
    (hLeOne : min (2 * (1 - κArm) * κ / CL) (η * κ / C) ≤ 1)
    (hμ : ∀ k, μ k ∈ trBox μa μb)
    (hDiff : ∀ k z, HasGradientAt (Jred k) (gradJr k z) z)
    (hLip : ∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖gradJr k x - gradJr k y‖ ≤ CL * ‖x - y‖)
    (hGradBound : ∀ k, ‖gradJr k (μ k)‖ ≤ C)
    (hQBound : ∀ k, trErrorRatio (ΔJ k) (Jred k) (μ k) ≤ β₃ * δ k)
    (hδ : ∀ k, τMac < δ k)
    (hMod : ∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖x - y‖ ≤ η → |trErrorRatio (ΔJ k) (Jred k) x - trErrorRatio (ΔJ k) (Jred k) y| <
        (1 - β₃) * τMac)
    (k : ℕ)
    (hEx : ∃ j : ℕ,
      SatisfiesArmijoAndTR (Jred k) (ΔJ k) μa μb (μ k) κArm κ (δ k) (-gradJr k (μ k)) j) :
    (agcIndex hEx : ℝ) ≤ Real.logb κ (min (2 * (1 - κArm) * κ / CL) (η * κ / C)) := by
  have hθκ_pos : 0 < min (2 * (1 - κArm) * κ / CL) (η * κ / C) :=
    lt_min (div_pos (mul_pos (mul_pos two_pos (sub_pos.mpr hκArm.2)) hκ.1) hCL)
      (div_pos (mul_pos hη hκ.1) hC)
  have hLogNonneg : 0 ≤ Real.logb κ (min (2 * (1 - κArm) * κ / CL) (η * κ / C)) :=
    Real.logb_nonneg_of_base_lt_one hκ.1 hκ.2 hθκ_pos hLeOne
  simpa only [max_eq_right hLogNonneg] using
    agc_index_upper_bound_repaired hBox hκ hκArm hβ₃ hCL hC hη hμ hDiff hLip hGradBound
      hQBound hδ hMod k hEx

/-- Lower bound on the geometric AGC step size `κ ^ agcIndex hEx`: unconditionally satisfies
`min 1 (min (2 * (1 - κArm) * κ / CL) (η * κ / C)) ≤ κ ^ agcIndex hEx`. -/
theorem rpow_agcIndex_ge_min {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i)
    {Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : ℕ → EuclideanSpace ℝ (Fin P)} {δ : ℕ → ℝ}
    {κ κArm β₃ τMac CL C η : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hκArm : κArm ∈ Set.Ioo (0 : ℝ) 1)
    (hβ₃ : β₃ ∈ Set.Ioo (0 : ℝ) 1) (hCL : 0 < CL) (hC : 0 < C) (hη : 0 < η)
    (hμ : ∀ k, μ k ∈ trBox μa μb)
    (hDiff : ∀ k z, HasGradientAt (Jred k) (gradJr k z) z)
    (hLip : ∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖gradJr k x - gradJr k y‖ ≤ CL * ‖x - y‖)
    (hGradBound : ∀ k, ‖gradJr k (μ k)‖ ≤ C)
    (hQBound : ∀ k, trErrorRatio (ΔJ k) (Jred k) (μ k) ≤ β₃ * δ k)
    (hδ : ∀ k, τMac < δ k)
    (hMod : ∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖x - y‖ ≤ η → |trErrorRatio (ΔJ k) (Jred k) x - trErrorRatio (ΔJ k) (Jred k) y| <
        (1 - β₃) * τMac)
    (k : ℕ)
    (hEx : ∃ j : ℕ,
      SatisfiesArmijoAndTR (Jred k) (ΔJ k) μa μb (μ k) κArm κ (δ k) (-gradJr k (μ k)) j) :
    min 1 (min (2 * (1 - κArm) * κ / CL) (η * κ / C)) ≤ κ ^ (agcIndex hEx) := by
  let θκ : ℝ := min (2 * (1 - κArm) * κ / CL) (η * κ / C)
  have hθκ_pos : 0 < θκ := lt_min
    (div_pos (mul_pos (mul_pos two_pos (sub_pos.mpr hκArm.2)) hκ.1) hCL)
    (div_pos (mul_pos hη hκ.1) hC)
  have hUp := agc_index_upper_bound_repaired hBox hκ hκArm hβ₃ hCL hC hη hμ hDiff hLip
    hGradBound hQBound hδ hMod k hEx
  rw [← Real.rpow_natCast]
  rcases le_or_gt (Real.logb κ θκ) 0 with hNonpos | hPos
  · have hEq : max 0 (Real.logb κ θκ) = 0 := max_eq_left hNonpos
    rw [hEq] at hUp
    have hj0 : (agcIndex hEx : ℝ) = 0 := le_antisymm hUp (Nat.cast_nonneg _)
    rw [hj0, Real.rpow_zero]
    exact min_le_left _ _
  · have hEq : max 0 (Real.logb κ θκ) = Real.logb κ θκ := max_eq_right hPos.le
    rw [hEq] at hUp
    have hGe : θκ ≤ κ ^ (agcIndex hEx : ℝ) := by
      calc θκ = κ ^ Real.logb κ θκ := (Real.rpow_logb hκ.1 hκ.2.ne hθκ_pos).symm
        _ ≤ κ ^ (agcIndex hEx : ℝ) := Real.rpow_le_rpow_of_exponent_ge hκ.1 hκ.2.le hUp
    exact (min_le_right 1 θκ).trans hGe

/-- Vanishing of the full-order first-order criticality residual along any infinite run of
Algorithm 1 satisfying Assumptions IV–VII and continuity of `gradJh` (Theorem 3.8 step 1). -/
theorem tendsto_focResidual_zero {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i)
    {Jh : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : ℕ → EuclideanSpace ℝ (Fin P)} {δ : ℕ → ℝ}
    {κArm κ β₁ β₃ ηRho τg τGrad τMac CL : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hκArm : κArm ∈ Set.Ioo (0 : ℝ) 1)
    (hβ₁ : 0 ≤ β₁) (hβ₃ : β₃ ∈ Set.Ioo (0 : ℝ) 1)
    (hδ0 : 0 ≤ δ 0) (hτg : 0 ≤ τg) (hτMac : 0 < τMac) (hCL : 0 < CL)
    (hRun : IsTRRBRun Jh gradJh μa μb κArm κ β₁ β₃ ηRho τg τGrad Jred ΔJ gradJr μ δ)
    (hJh_cont : ContinuousOn gradJh (trBox μa μb))
    (hJ_pos : ∀ k, ∀ x ∈ trBox μa μb, 0 < Jred k x)
    (hδ : ∀ k, τMac < δ k)
    (hDiff : ∀ k z, HasGradientAt (Jred k) (gradJr k z) z)
    (hLip : ∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖gradJr k x - gradJr k y‖ ≤ CL * ‖x - y‖)
    (hUnif : UniformEquicontinuousOn (fun k x ↦ trErrorRatio (ΔJ k) (Jred k) x) (trBox μa μb)) :
    Tendsto (fun k ↦ focResidual μa μb gradJh (μ k)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hGradBound⟩ := bound_grad_of_trrbRun hRun hJh_cont hLip
  obtain ⟨η, hη, hMod⟩ :=
    uniformEquicontinuousOn_exists_le_modulus hUnif (mul_pos (sub_pos.mpr hβ₃.2) hτMac)
  have hQBound : ∀ k, trErrorRatio (ΔJ k) (Jred k) (μ k) ≤ β₃ * δ k :=
    fun k ↦ (both_rb_errors_smaller hRun hβ₁ hβ₃.1.le hδ0 hτg k).1
  have hResError : ∀ k, |focResidual μa μb gradJh (μ k) - focResidual μa μb (gradJr k) (μ k)| ≤
      τg * focResidual μa μb (gradJr k) (μ k) :=
    fun k ↦ (both_rb_errors_smaller hRun hβ₁ hβ₃.1.le hδ0 hτg k).2
  let tildeκ : ℝ := min 1 (min (2 * (1 - κArm) * κ / CL) (η * κ / C))
  have htilde_pos : 0 < tildeκ := lt_min one_pos (lt_min
    (div_pos (mul_pos (mul_pos two_pos (sub_pos.mpr hκArm.2)) hκ.1) hCL)
    (div_pos (mul_pos hη hκ.1) hC))
  have htilde_le : tildeκ ≤ 1 := min_le_left _ _
  have hKappa_ge : ∀ k, tildeκ ≤ κ ^ (agcIndex (hRun.step k).ex_agc) :=
    fun k ↦ rpow_agcIndex_ge_min hBox hκ hκArm hβ₃ hCL hC hη hRun.mem_trBox
      hDiff hLip hGradBound hQBound hδ hMod k (hRun.step k).ex_agc
  have hKappa_le : ∀ k, κ ^ (agcIndex (hRun.step k).ex_agc) ≤ 1 :=
    fun k ↦ pow_le_one₀ (n := agcIndex (hRun.step k).ex_agc) hκ.1.le hκ.2.le
  have hKappa_pos : ∀ k, 0 < κ ^ (agcIndex (hRun.step k).ex_agc) :=
    fun k ↦ pow_pos hκ.1 (agcIndex (hRun.step k).ex_agc)
  let term : ℕ → ℝ := fun k ↦
    (κArm / (κ ^ agcIndex (hRun.step k).ex_agc)) *
      ‖μ k - boxProj μa μb (μ k - (κ ^ agcIndex (hRun.step k).ex_agc) • gradJr k (μ k))‖ ^ 2
  have hStepDec : ∀ k, term k ≤ Jred k (μ k) - Jred (k + 1) (μ (k + 1)) := by
    intro k
    have hArm := (satisfiesArmijoAndTR_iff.mp (agcIndex_spec (hRun.step k).ex_agc)).1
    have hEasdc := easdc_fulfilled hRun k
    have hTrial : trialStepPoint μa μb (μ k) κ (-gradJr k (μ k)) (agcIndex (hRun.step k).ex_agc) =
        boxProj μa μb (μ k - (κ ^ agcIndex (hRun.step k).ex_agc) • gradJr k (μ k)) := by
      rw [trialStepPoint_def, smul_neg, sub_eq_add_neg]
    rw [satisfiesArmijo_iff, hTrial, norm_sub_rev] at hArm
    rw [agcPoint_def, hTrial] at hEasdc
    dsimp [term]
    linarith
  have hTermNonneg : ∀ k, 0 ≤ term k := fun k ↦
    mul_nonneg (div_nonneg hκArm.1.le (hKappa_pos k).le) (sq_nonneg _)
  have hSumLe : ∀ K : ℕ, ∑ k ∈ Finset.range K, term k ≤ Jred 0 (μ 0) := by
    intro K
    calc ∑ k ∈ Finset.range K, term k
        ≤ ∑ k ∈ Finset.range K, (Jred k (μ k) - Jred (k + 1) (μ (k + 1))) :=
          Finset.sum_le_sum fun k _ ↦ hStepDec k
      _ = Jred 0 (μ 0) - Jred K (μ K) := by
          induction K with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ih]; ring
      _ ≤ Jred 0 (μ 0) := by
          linarith [(hJ_pos K (μ K) (hRun.mem_trBox K)).le]
  have hSummable : Summable term := summable_of_sum_range_le hTermNonneg hSumLe
  have hTermZero : Tendsto term atTop (𝓝 0) := hSummable.tendsto_atTop_zero
  have hScaledSqLe : ∀ k, κArm * (tildeκ * focResidual μa μb (gradJr k) (μ k)) ^ 2 ≤ term k := by
    intro k
    have hRay := norm_sub_boxProj_smul_ge hBox (hRun.mem_trBox k) (gradJr k (μ k))
      ⟨htilde_pos.le, htilde_le⟩
    have hCalamai : ‖μ k - boxProj μa μb (μ k - tildeκ • gradJr k (μ k))‖ ≤
        ‖μ k - boxProj μa μb (μ k - (κ ^ agcIndex (hRun.step k).ex_agc) • gradJr k (μ k))‖ := by
      have hMono := Optimization.norm_metricProj_sub_smul_mono (isClosed_trBox μa μb)
        (convex_trBox μa μb) (hRun.mem_trBox k) (gradJr k (μ k)) htilde_pos (hKappa_ge k)
      rw [← boxProj_eq_metricProj hBox, ← boxProj_eq_metricProj hBox] at hMono
      simpa only [norm_sub_rev] using hMono
    have hComb : tildeκ * focResidual μa μb (gradJr k) (μ k) ≤
        ‖μ k - boxProj μa μb (μ k - (κ ^ agcIndex (hRun.step k).ex_agc) • gradJr k (μ k))‖ := by
      rw [focResidual_apply]
      exact hRay.trans hCalamai
    have hSq : (tildeκ * focResidual μa μb (gradJr k) (μ k)) ^ 2 ≤
        ‖μ k - boxProj μa μb (μ k - (κ ^ agcIndex (hRun.step k).ex_agc) • gradJr k (μ k))‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg htilde_pos.le (focResidual_nonneg _ _ _ _)) hComb 2
    have hDiv : κArm ≤ κArm / κ ^ agcIndex (hRun.step k).ex_agc :=
      (le_div_iff₀ (hKappa_pos k)).mpr (mul_le_of_le_one_right hκArm.1.le (hKappa_le k))
    calc κArm * (tildeκ * focResidual μa μb (gradJr k) (μ k)) ^ 2
        ≤ (κArm / κ ^ agcIndex (hRun.step k).ex_agc) *
            ‖μ k -
              boxProj μa μb (μ k - (κ ^ agcIndex (hRun.step k).ex_agc) • gradJr k (μ k))‖ ^ 2 :=
          mul_le_mul hDiv hSq (sq_nonneg _) (div_nonneg hκArm.1.le (hKappa_pos k).le)
      _ = term k := rfl
  have hJrSqZero : Tendsto (fun k ↦ (tildeκ * focResidual μa μb (gradJr k) (μ k)) ^ 2)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ κArm * (tildeκ * focResidual μa μb (gradJr k) (μ k)) ^ 2)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTermZero
        (fun k ↦ mul_nonneg hκArm.1.le (sq_nonneg _)) hScaledSqLe
    simpa only [inv_mul_cancel_left₀ hκArm.1.ne', mul_zero] using h0.const_mul κArm⁻¹
  have hJrZero : Tendsto (fun k ↦ focResidual μa μb (gradJr k) (μ k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ tildeκ * focResidual μa μb (gradJr k) (μ k)) atTop (𝓝 0) := by
      have hSqRt := hJrSqZero.sqrt
      simpa only [Real.sqrt_sq (mul_nonneg htilde_pos.le (focResidual_nonneg _ _ _ _)),
        Real.sqrt_zero] using hSqRt
    simpa only [inv_mul_cancel_left₀ htilde_pos.ne', mul_zero] using h1.const_mul tildeκ⁻¹
  have hJhBound : ∀ k, focResidual μa μb gradJh (μ k) ≤
      (1 + τg) * focResidual μa μb (gradJr k) (μ k) := fun k ↦ by
    linarith [(abs_le.mp (hResError k)).2]
  have hJhUpper : Tendsto (fun k ↦ (1 + τg) * focResidual μa μb (gradJr k) (μ k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hJrZero.const_mul (1 + τg)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJhUpper
    (fun k ↦ focResidual_nonneg _ _ _ _) hJhBound

/-- Theorem 3.8: every accumulation point `μBar`
(`MapClusterPt μBar atTop μ`) of an Algorithm 1 run lies in `trBox μa μb` and is a first-order
critical point of `Jh` (`focResidual μa μb gradJh μBar = 0`). -/
theorem focResidual_eq_zero_of_mapClusterPt {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i)
    {Jh : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : ℕ → EuclideanSpace ℝ (Fin P)} {δ : ℕ → ℝ}
    {κArm κ β₁ β₃ ηRho τg τGrad τMac CL : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hκArm : κArm ∈ Set.Ioo (0 : ℝ) 1)
    (hβ₁ : 0 ≤ β₁) (hβ₃ : β₃ ∈ Set.Ioo (0 : ℝ) 1)
    (hδ0 : 0 ≤ δ 0) (hτg : 0 ≤ τg) (hτMac : 0 < τMac) (hCL : 0 < CL)
    (hRun : IsTRRBRun Jh gradJh μa μb κArm κ β₁ β₃ ηRho τg τGrad Jred ΔJ gradJr μ δ)
    (hJh_cont : ContinuousOn gradJh (trBox μa μb))
    (hJ_pos : ∀ k, ∀ x ∈ trBox μa μb, 0 < Jred k x)
    (hδ : ∀ k, τMac < δ k)
    (hDiff : ∀ k z, HasGradientAt (Jred k) (gradJr k z) z)
    (hLip : ∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖gradJr k x - gradJr k y‖ ≤ CL * ‖x - y‖)
    (hUnif : UniformEquicontinuousOn (fun k x ↦ trErrorRatio (ΔJ k) (Jred k) x) (trBox μa μb))
    {μBar : EuclideanSpace ℝ (Fin P)} (hCluster : MapClusterPt μBar atTop μ) :
    μBar ∈ trBox μa μb ∧ focResidual μa μb gradJh μBar = 0 := by
  have hEvMem : ∀ᶠ k in atTop, μ k ∈ trBox μa μb :=
    Eventually.of_forall fun k ↦ hRun.mem_trBox k
  have hMem : μBar ∈ trBox μa μb :=
    (isClosed_trBox μa μb).mem_of_mapClusterPt hCluster hEvMem
  refine ⟨hMem, ?_⟩
  have hLimZero : Tendsto (fun k ↦ focResidual μa μb gradJh (μ k)) atTop (𝓝 0) :=
    tendsto_focResidual_zero hBox hκ hκArm hβ₁ hβ₃ hδ0 hτg hτMac hCL hRun hJh_cont hJ_pos
      hδ hDiff hLip hUnif
  have hContRes : ContinuousOn (focResidual μa μb gradJh) (trBox μa μb) := by
    have hSub : ContinuousOn (fun x ↦ x - gradJh x) (trBox μa μb) :=
      continuousOn_id.sub hJh_cont
    have hProj : ContinuousOn (fun x ↦ boxProj μa μb (x - gradJh x)) (trBox μa μb) :=
      (continuous_boxProj hBox).comp_continuousOn hSub
    rw [focResidual_def]
    exact (continuousOn_id.sub hProj).norm
  by_contra hNe
  have hPos : 0 < focResidual μa μb gradJh μBar :=
    lt_of_le_of_ne (focResidual_nonneg μa μb gradJh μBar) (Ne.symm hNe)
  let ε : ℝ := focResidual μa μb gradJh μBar / 2
  have hε : 0 < ε := half_pos hPos
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp (hContRes μBar hMem) ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hLimZero) ε hε)
  have hFreq : ∃ᶠ k in atTop, μ k ∈ Metric.ball μBar r :=
    mapClusterPt_iff_frequently.mp hCluster (Metric.ball μBar r) (Metric.ball_mem_nhds μBar hr_pos)
  obtain ⟨k, hkN, hkBall⟩ := (frequently_atTop.mp hFreq) N
  have hClose := hr (hRun.mem_trBox k) (Metric.mem_ball.mp hkBall)
  have hSmall := hN k hkN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (focResidual_nonneg _ _ _ _)] at hSmall
  rw [Real.dist_eq] at hClose
  have hLo := (abs_lt.mp hClose).1
  dsimp [ε] at hLo hSmall
  linarith

/-- Variational-inequality corollary of Theorem 3.8: every accumulation point `μBar` satisfies
`0 ≤ ⟪gradJh μBar, ν - μBar⟫_ℝ` for all `ν ∈ trBox μa μb`. -/
theorem variational_ineq_of_mapClusterPt {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i)
    {Jh : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : ℕ → EuclideanSpace ℝ (Fin P)} {δ : ℕ → ℝ}
    {κArm κ β₁ β₃ ηRho τg τGrad τMac CL : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hκArm : κArm ∈ Set.Ioo (0 : ℝ) 1)
    (hβ₁ : 0 ≤ β₁) (hβ₃ : β₃ ∈ Set.Ioo (0 : ℝ) 1)
    (hδ0 : 0 ≤ δ 0) (hτg : 0 ≤ τg) (hτMac : 0 < τMac) (hCL : 0 < CL)
    (hRun : IsTRRBRun Jh gradJh μa μb κArm κ β₁ β₃ ηRho τg τGrad Jred ΔJ gradJr μ δ)
    (hJh_cont : ContinuousOn gradJh (trBox μa μb))
    (hJ_pos : ∀ k, ∀ x ∈ trBox μa μb, 0 < Jred k x)
    (hδ : ∀ k, τMac < δ k)
    (hDiff : ∀ k z, HasGradientAt (Jred k) (gradJr k z) z)
    (hLip : ∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖gradJr k x - gradJr k y‖ ≤ CL * ‖x - y‖)
    (hUnif : UniformEquicontinuousOn (fun k x ↦ trErrorRatio (ΔJ k) (Jred k) x) (trBox μa μb))
    {μBar : EuclideanSpace ℝ (Fin P)} (hCluster : MapClusterPt μBar atTop μ) :
    μBar ∈ trBox μa μb ∧ ∀ ν ∈ trBox μa μb, 0 ≤ ⟪gradJh μBar, ν - μBar⟫_ℝ := by
  obtain ⟨hMem, hZero⟩ := focResidual_eq_zero_of_mapClusterPt hBox hκ hκArm hβ₁ hβ₃ hδ0 hτg
    hτMac hCL hRun hJh_cont hJ_pos hδ hDiff hLip hUnif hCluster
  rw [focResidual_apply] at hZero
  exact ⟨hMem, (norm_sub_boxProj_eq_zero_iff hBox hMem (gradJh μBar)).mp hZero⟩

/-- Subsequence formulation of Theorem 3.8: if `μ ∘ φ → μBar` with `Tendsto φ atTop atTop`,
then `μBar ∈ trBox μa μb` and `focResidual μa μb gradJh μBar = 0`. -/
theorem focResidual_eq_zero_of_subseq {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i)
    {Jh : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : ℕ → EuclideanSpace ℝ (Fin P)} {δ : ℕ → ℝ}
    {κArm κ β₁ β₃ ηRho τg τGrad τMac CL : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hκArm : κArm ∈ Set.Ioo (0 : ℝ) 1)
    (hβ₁ : 0 ≤ β₁) (hβ₃ : β₃ ∈ Set.Ioo (0 : ℝ) 1)
    (hδ0 : 0 ≤ δ 0) (hτg : 0 ≤ τg) (hτMac : 0 < τMac) (hCL : 0 < CL)
    (hRun : IsTRRBRun Jh gradJh μa μb κArm κ β₁ β₃ ηRho τg τGrad Jred ΔJ gradJr μ δ)
    (hJh_cont : ContinuousOn gradJh (trBox μa μb))
    (hJ_pos : ∀ k, ∀ x ∈ trBox μa μb, 0 < Jred k x)
    (hδ : ∀ k, τMac < δ k)
    (hDiff : ∀ k z, HasGradientAt (Jred k) (gradJr k z) z)
    (hLip : ∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖gradJr k x - gradJr k y‖ ≤ CL * ‖x - y‖)
    (hUnif : UniformEquicontinuousOn (fun k x ↦ trErrorRatio (ΔJ k) (Jred k) x) (trBox μa μb))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μBar : EuclideanSpace ℝ (Fin P)}
    (hSub : Tendsto (μ ∘ φ) atTop (𝓝 μBar)) :
    μBar ∈ trBox μa μb ∧ focResidual μa μb gradJh μBar = 0 :=
  focResidual_eq_zero_of_mapClusterPt hBox hκ hκArm hβ₁ hβ₃ hδ0 hτg hτMac hCL hRun hJh_cont
    hJ_pos hδ hDiff hLip hUnif (hSub.mapClusterPt.of_comp hφ)

/-- Existence of at least one accumulation point of an Algorithm 1 run (by compactness of
`trBox μa μb`), which is automatically a first-order critical point of `Jh`. -/
theorem exists_clusterPt_critical_of_trrbRun {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i)
    {Jh : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : ℕ → EuclideanSpace ℝ (Fin P)} {δ : ℕ → ℝ}
    {κArm κ β₁ β₃ ηRho τg τGrad τMac CL : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hκArm : κArm ∈ Set.Ioo (0 : ℝ) 1)
    (hβ₁ : 0 ≤ β₁) (hβ₃ : β₃ ∈ Set.Ioo (0 : ℝ) 1)
    (hδ0 : 0 ≤ δ 0) (hτg : 0 ≤ τg) (hτMac : 0 < τMac) (hCL : 0 < CL)
    (hRun : IsTRRBRun Jh gradJh μa μb κArm κ β₁ β₃ ηRho τg τGrad Jred ΔJ gradJr μ δ)
    (hJh_cont : ContinuousOn gradJh (trBox μa μb))
    (hJ_pos : ∀ k, ∀ x ∈ trBox μa μb, 0 < Jred k x)
    (hδ : ∀ k, τMac < δ k)
    (hDiff : ∀ k z, HasGradientAt (Jred k) (gradJr k z) z)
    (hLip : ∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖gradJr k x - gradJr k y‖ ≤ CL * ‖x - y‖)
    (hUnif : UniformEquicontinuousOn (fun k x ↦ trErrorRatio (ΔJ k) (Jred k) x) (trBox μa μb)) :
    ∃ μBar ∈ trBox μa μb, MapClusterPt μBar atTop μ ∧
      focResidual μa μb gradJh μBar = 0 := by
  obtain ⟨μBar, hMem, φ, hφ_mono, hSub⟩ := (isCompact_trBox μa μb).tendsto_subseq hRun.mem_trBox
  have hCluster : MapClusterPt μBar atTop μ :=
    hSub.mapClusterPt.of_comp hφ_mono.tendsto_atTop
  have hCrit := focResidual_eq_zero_of_mapClusterPt hBox hκ hκArm hβ₁ hβ₃ hδ0 hτg hτMac hCL hRun
    hJh_cont hJ_pos hδ hDiff hLip hUnif hCluster
  exact ⟨μBar, hMem, hCluster, hCrit.2⟩

end LineSearchAndConvergence

/-! ### Non-Vacuity Witness and Source Discrepancy Counterexample -/

section WitnessesAndCounterexample

private lemma inner_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫_ℝ = u 0 * v 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]; ring

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

/-- Non-degenerate intended-domain witness on `EuclideanSpace ℝ (Fin 2)`: on the box
`[-1, 2] × [1, 3]` with strictly positive quadratic cost
`Jh x = (3/2) * (x₀ - 1)^2 + (1/2) * x₁^2 + 1`, a concrete Algorithm 1 run starts at the
non-critical point `(0, 1)` and converges to the boundary-active constrained minimizer `(1, 1)`
where every hypothesis of Theorem 3.8 holds simultaneously. -/
theorem trrb_fin2_nondegenerate_witness :
    let μa : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 1]
    let μb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 3]
    let Jh : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (3 / 2 : ℝ) * (x 0 - 1) ^ 2 + (1 / 2 : ℝ) * (x 1) ^ 2 + 1
    let gradJh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![3 * (x 0 - 1), x 1]
    let Jred : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ Jh
    let ΔJ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let gradJr : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ gradJh
    let μ : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ WithLp.toLp 2 ![1 - (1 / 4 : ℝ) ^ k, 1]
    let δ : ℕ → ℝ := fun _ ↦ 1
    let μBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    (∀ i, μa i ≤ μb i) ∧
      focResidual μa μb gradJh (μ 0) ≠ 0 ∧
      IsTRRBRun Jh gradJh μa μb (1 / 4) (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 2) (1 / 2)
        Jred ΔJ gradJr μ δ ∧
      Tendsto μ atTop (𝓝 μBar) ∧
      μBar ∈ trBox μa μb ∧
      focResidual μa μb gradJh μBar = 0 := by
  intro μa μb Jh gradJh Jred ΔJ gradJr μ δ μBar
  have hBox : ∀ i : Fin 2, μa i ≤ μb i := fun i ↦ by fin_cases i <;> norm_num [μa, μb]
  have hμ_mem : ∀ k : ℕ, μ k ∈ trBox μa μb := fun k ↦ by
    rw [mem_trBox_iff]
    intro i
    fin_cases i
    · have hp : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
      have hp1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      change (-1 : ℝ) ≤ 1 - (1 / 4 : ℝ) ^ k ∧ 1 - (1 / 4 : ℝ) ^ k ≤ 2
      constructor <;> linarith
    · change (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 3; norm_num
  have hInitNoncrit : focResidual μa μb gradJh (μ 0) ≠ 0 := by
    intro h0
    rw [focResidual_apply] at h0
    have hzero : μ 0 = boxProj μa μb (μ 0 - gradJh (μ 0)) :=
      sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hzero
    have hLHS : (μ 0) 0 = 0 := by norm_num [μ]
    have hRHS : boxProj μa μb (μ 0 - gradJh (μ 0)) 0 = 2 := by
      rw [boxProj_apply]
      have hsub : (μ 0 - gradJh (μ 0)) 0 = 3 := by norm_num [μ, gradJh]
      rw [hsub]
      norm_num [μa, μb]
    linarith
  have hDiff : ∀ z, HasGradientAt Jh (gradJh z) z := by
    intro z
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
    have hPoly : ∀ w : EuclideanSpace ℝ (Fin 2),
        ‖Jh w - Jh z -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradJh z)) (w - z)‖ ≤
          (3 / 2 : ℝ) * ‖w - z‖ ^ 2 := by
      intro w
      rw [InnerProductSpace.toDual_apply_apply, inner_fin2, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      have hEq : Jh w - Jh z - ((gradJh z) 0 * (w - z) 0 + (gradJh z) 1 * (w - z) 1) =
          (3 / 2 : ℝ) * (w 0 - z 0) ^ 2 + (1 / 2 : ℝ) * (w 1 - z 1) ^ 2 := by
        simp only [Jh, gradJh, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hEq, Real.norm_of_nonneg (by positivity)]
      simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg (w 1 - z 1)]
    have hLim : Tendsto (fun w : EuclideanSpace ℝ (Fin 2) ↦
        (3 / 2 : ℝ) * ‖w - z‖) (𝓝 z) (𝓝 ((3 / 2 : ℝ) * ‖z - z‖)) :=
      (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousAt
    rw [sub_self, norm_zero, mul_zero] at hLim
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp hLim ε hε] with w hw
    by_cases hwz : w = z
    · simp [hwz, hε]
    · have hpos : 0 < ‖w - z‖ := norm_sub_pos_iff.mpr hwz
      have hLe : ‖w - z‖⁻¹ * ‖Jh w - Jh z -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradJh z)) (w - z)‖ ≤
          (3 / 2 : ℝ) * ‖w - z‖ := by
        calc ‖w - z‖⁻¹ * ‖Jh w - Jh z -
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradJh z)) (w - z)‖
            ≤ ‖w - z‖⁻¹ * ((3 / 2 : ℝ) * ‖w - z‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hPoly w) (inv_nonneg.mpr hpos.le)
          _ = (3 / 2 : ℝ) * ‖w - z‖ := by field_simp [hpos.ne']
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hw
      exact lt_of_le_of_lt hLe hw
  have hLip : ∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖gradJr k x - gradJr k y‖ ≤ (3 : ℝ) * ‖x - y‖ := fun k x _ y _ ↦ by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg _))
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [gradJr, gradJh, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 1 - y 1)]
  have hRun : IsTRRBRun Jh gradJh μa μb (1 / 4) (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 2) (1 / 2)
      Jred ΔJ gradJr μ δ := by
    refine ⟨hμ_mem 0, isExactModelAt_iff.mpr ⟨rfl, rfl, rfl⟩, fun k ↦ ?_⟩
    have hTrial1 : trialStepPoint μa μb (μ k) (1 / 2) (-gradJr k (μ k)) 1 =
        WithLp.toLp 2 ![1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k, 1] := by
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, trialStepPoint_apply, pow_one,
        boxProj_apply]
      · have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
        have hp1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have harg : (μ k + (1 / 2 : ℝ) • -gradJr k (μ k)) 0 =
            1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
          simp only [μ, gradJr, gradJh, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
            smul_eq_mul, Matrix.cons_val_zero]
          ring
        rw [harg]
        have ha : μa 0 = -1 := rfl
        have hb : μb 0 = 2 := rfl
        rw [ha, hb, ite_eq_right (by linarith), ite_eq_right (by linarith)]
        rfl
      · have harg : (μ k + (1 / 2 : ℝ) • -gradJr k (μ k)) 1 = 1 / 2 := by
          simp only [μ, gradJr, gradJh, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
            smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
          ring
        rw [harg]
        have ha : μa 1 = 1 := rfl
        rw [ha, ite_eq_left (by norm_num)]
        rfl
    have hArm1 : SatisfiesArmijo (Jred k) (μ k) (1 / 4) (1 / 2)
        (trialStepPoint μa μb (μ k) (1 / 2) (-gradJr k (μ k)) 1) 1 := by
      rw [satisfiesArmijo_iff, hTrial1, pow_one]
      have hNorm : ‖WithLp.toLp 2 ![1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k, 1] - μ k‖ ^ 2 =
          (9 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [μ, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hDiffJ : Jred k (WithLp.toLp 2 ![1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k, 1]) -
          Jred k (μ k) = -(9 / 8 : ℝ) * ((1 / 4 : ℝ) ^ k) ^ 2 := by
        simp only [Jred, Jh, μ, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hNorm, hDiffJ]
      linarith [sq_nonneg ((1 / 4 : ℝ) ^ k)]
    have hEx : ∃ j : ℕ, SatisfiesArmijoAndTR (Jred k) (ΔJ k) μa μb (μ k)
        (1 / 4) (1 / 2) (δ k) (-gradJr k (μ k)) j :=
      ⟨1, satisfiesArmijoAndTR_iff.mpr ⟨hArm1, by simp [ΔJ, δ]⟩⟩
    have hPt0 : trialStepPoint μa μb (μ k) (1 / 2) (-gradJr k (μ k)) 0 =
        WithLp.toLp 2 ![min 2 (1 + 2 * (1 / 4 : ℝ) ^ k), (1 : ℝ)] := by
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, trialStepPoint_apply, pow_zero,
        one_smul, boxProj_apply]
      · have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
        have harg : (μ k + -gradJr k (μ k)) 0 = 1 + 2 * (1 / 4 : ℝ) ^ k := by
          simp only [μ, gradJr, gradJh, PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_zero]
          ring
        rw [harg]
        have ha : μa 0 = -1 := rfl
        have hb : μb 0 = 2 := rfl
        rw [ha, hb, ite_eq_right (by linarith)]
        split_ifs with h2
        · exact (min_eq_left h2).symm
        · exact (min_eq_right (lt_of_not_ge h2).le).symm
      · have harg : (μ k + -gradJr k (μ k)) 1 = 0 := by
          simp only [μ, gradJr, gradJh, PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_one,
            Matrix.cons_val_zero]
          ring
        rw [harg]
        have ha : μa 1 = 1 := rfl
        rw [ha, ite_eq_left (by norm_num)]
        rfl
    have hArm0 : ¬ SatisfiesArmijo (Jred k) (μ k) (1 / 4) (1 / 2)
        (trialStepPoint μa μb (μ k) (1 / 2) (-gradJr k (μ k)) 0) 0 := by
      rw [satisfiesArmijo_iff, hPt0, pow_zero, div_one]
      have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
      have hp1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hMinGe0 : 1 + (1 / 4 : ℝ) ^ k ≤ min 2 (1 + 2 * (1 / 4 : ℝ) ^ k) :=
        le_min (by linarith) (by linarith)
      have hMinGe : (1 / 4 : ℝ) ^ k ≤ min 2 (1 + 2 * (1 / 4 : ℝ) ^ k) - 1 := by linarith
      have hSqGe : ((1 / 4 : ℝ) ^ k) ^ 2 ≤ (min 2 (1 + 2 * (1 / 4 : ℝ) ^ k) - 1) ^ 2 :=
        pow_le_pow_left₀ hp.le hMinGe 2
      have hJ_ge : Jred k (μ k) ≤
          Jred k (WithLp.toLp 2 ![min 2 (1 + 2 * (1 / 4 : ℝ) ^ k), (1 : ℝ)]) := by
        simp only [Jred, Jh, μ, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith
      have hDiffPos :
          0 < ‖WithLp.toLp 2 ![min 2 (1 + 2 * (1 / 4 : ℝ) ^ k), (1 : ℝ)] - μ k‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [μ, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hSub : (1 / 4 : ℝ) ^ k ≤
            min 2 (1 + 2 * (1 / 4 : ℝ) ^ k) - (1 - (1 / 4 : ℝ) ^ k) := by linarith
        nlinarith [sq_pos_iff.mpr hp.ne']
      linarith
    have hAgc1 : agcIndex hEx = 1 := by
      have hLe : agcIndex hEx ≤ 1 := agcIndex_le hEx (satisfiesArmijoAndTR_iff.mpr
        ⟨hArm1, by simp [ΔJ, δ]⟩)
      have hNe0 : agcIndex hEx ≠ 0 := by
        intro h0
        have hSpec := (satisfiesArmijoAndTR_iff.mp (agcIndex_spec hEx)).1
        rw [h0] at hSpec
        exact hArm0 hSpec
      omega
    have hAgcPt : agcPoint hEx = WithLp.toLp 2 ![1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k, 1] := by
      rw [agcPoint_def, hAgc1]; exact hTrial1
    have hStrict : Jred k (μ (k + 1)) + ΔJ k (μ (k + 1)) < Jred k (agcPoint hEx) := by
      rw [hAgcPt]
      simp only [Jred, ΔJ, Jh, μ, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hp : 0 < ((1 / 4 : ℝ) ^ k) ^ 2 := sq_pos_iff.mpr (by positivity)
      have hpow : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
      rw [hpow]
      nlinarith
    refine ⟨hμ_mem (k + 1), le_rfl, by simp [Jred, ΔJ], hEx, Or.inl ⟨hStrict, Or.inr rfl, ?_⟩⟩
    exact enrichmentOrReuse_iff.mpr (Or.inr (isExactModelAt_iff.mpr ⟨rfl, rfl, rfl⟩))
  have hTendsto : Tendsto μ atTop (𝓝 μBar) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 4 : ℝ) < 1)
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hNorm : ‖μ k - μBar‖ = (1 / 4 : ℝ) ^ k := by
      have hsq : ‖μ k - μBar‖ ^ 2 = ((1 / 4 : ℝ) ^ k) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [μ, μBar, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have h1 : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
      nlinarith [norm_nonneg (μ k - μBar)]
    rw [hNorm]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) hN
  have hContJh : ContinuousOn gradJh (trBox μa μb) := by
    have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ 3 * (y 0 - 1)) :=
      continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub continuous_const)
    have h2 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hComp : Continuous gradJh := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · exact h1
      · exact h2
    exact hComp.continuousOn
  have hJ_pos : ∀ k, ∀ x ∈ trBox μa μb, 0 < Jred k x := fun _ x _ ↦ by
    simp only [Jred, Jh]
    have h1 : 0 ≤ (3 / 2 : ℝ) * (x 0 - 1) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * (x 1) ^ 2 := by positivity
    linarith
  have hUnif : UniformEquicontinuousOn (fun k x ↦ trErrorRatio (ΔJ k) (Jred k) x) (trBox μa μb) :=
    uniformEquicontinuousOn_iff_metric.mpr
      fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ by simpa [ΔJ] using hε⟩
  have hBar := focResidual_eq_zero_of_mapClusterPt (τMac := (1 / 10 : ℝ)) hBox
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) (by norm_num [δ]) (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 3) hRun hContJh hJ_pos (fun _ ↦ by norm_num [δ])
    (fun _ z ↦ hDiff z) hLip hUnif hTendsto.mapClusterPt
  exact ⟨hBox, hInitNoncrit, hRun, hTendsto, hBar.1, hBar.2⟩

/-- Counterexample to the unguarded statement of Equation (3.14) in
Theorem 3.6: on the 1D box `[0, 1]` with `J(μ) = (1/10) μ^2 + 1` (so `C_L = 1/5`, `C = 1/2`,
`η = 10`, `κ = 1/2`, `κArm = 10^{-4}`, `β₃ = 1/2`, `τMac = 1/10`, `δ = 1`) and
`μ k = (4/5)^k`, all standing hypotheses of Theorem 3.6, `IsTRRBRun`, and Assumptions IV–VII hold,
yet `agcIndex hEx = 0` while `Real.logb κ (min (2 * (1 - κArm) * κ / CL) (η * κ / C)) < 0`, so
the stated upper bound fails. -/
theorem agc_upper_bound_source_discrepancy_counterexample :
    ∃ (μa μb : EuclideanSpace ℝ (Fin 1))
      (Jh : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradJh : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradJr : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (μ : ℕ → EuclideanSpace ℝ (Fin 1)) (δ : ℕ → ℝ)
      (κ κArm β₁ β₃ ηRho τg τGrad τMac CL C η : ℝ)
      (hEx : ∃ j : ℕ, SatisfiesArmijoAndTR (Jred 0) (ΔJ 0) μa μb (μ 0)
        κArm κ (δ 0) (-gradJr 0 (μ 0)) j),
      (∀ i, μa i ≤ μb i) ∧
      κ ∈ Set.Ioo (0 : ℝ) 1 ∧
      κArm ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < β₁ ∧ β₃ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 ≤ δ 0 ∧ 0 ≤ τg ∧ 0 ≤ τGrad ∧
      0 < τMac ∧ 0 < CL ∧ 0 < C ∧ 0 < η ∧
      IsTRRBRun Jh gradJh μa μb κArm κ β₁ β₃ ηRho τg τGrad Jred ΔJ gradJr μ δ ∧
      ContinuousOn gradJh (trBox μa μb) ∧
      (∀ k, ∀ x ∈ trBox μa μb, 0 < Jred k x) ∧
      (∀ k, μ k ∈ trBox μa μb) ∧
      (∀ k z, HasGradientAt (Jred k) (gradJr k z) z) ∧
      (∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
        ‖gradJr k x - gradJr k y‖ ≤ CL * ‖x - y‖) ∧
      (∀ k, ‖gradJr k (μ k)‖ ≤ C) ∧
      (∀ k, trErrorRatio (ΔJ k) (Jred k) (μ k) ≤ β₃ * δ k) ∧
      (∀ k, τMac < δ k) ∧
      UniformEquicontinuousOn (fun k x ↦ trErrorRatio (ΔJ k) (Jred k) x) (trBox μa μb) ∧
      (∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
        ‖x - y‖ ≤ η → |trErrorRatio (ΔJ k) (Jred k) x - trErrorRatio (ΔJ k) (Jred k) y| <
          (1 - β₃) * τMac) ∧
      Real.logb κ (min (2 * (1 - κArm) * κ / CL) (η * κ / C)) < (agcIndex hEx : ℝ) := by
  let μa : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(0 : ℝ)]
  let μb : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
  let Jh : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 10 : ℝ) * (x 0) ^ 2 + 1
  let gradJh : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 ![(1 / 5 : ℝ) * x 0]
  let Jred : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ Jh
  let ΔJ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let gradJr : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ gradJh
  let μ : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 ![(4 / 5 : ℝ) ^ k]
  let δ : ℕ → ℝ := fun _ ↦ 1
  let κ : ℝ := 1 / 2
  let κArm : ℝ := 1 / 10000
  let β₁ : ℝ := 1 / 2
  let β₃ : ℝ := 1 / 2
  let ηRho : ℝ := 3 / 4
  let τg : ℝ := 1 / 2
  let τGrad : ℝ := 1 / 2
  let τMac : ℝ := 1 / 10
  let CL : ℝ := 1 / 5
  let C : ℝ := 1 / 2
  let η : ℝ := 10
  have hBox : ∀ i : Fin 1, μa i ≤ μb i := fun i ↦ by fin_cases i; norm_num [μa, μb]
  have hμ : ∀ k : ℕ, μ k ∈ trBox μa μb := fun k ↦ by
    rw [mem_trBox_iff]
    intro i
    fin_cases i
    have hp : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ k := by positivity
    have hp1 : (4 / 5 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨hp, hp1⟩
  have hDiff : ∀ k z, HasGradientAt (Jred k) (gradJr k z) z := by
    intro k z
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
    have hPoly : ∀ w : EuclideanSpace ℝ (Fin 1),
        Jred k w - Jred k z -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (gradJr k z)) (w - z) =
          (1 / 10 : ℝ) * ‖w - z‖ ^ 2 := by
      intro w
      rw [InnerProductSpace.toDual_apply_apply, inner_fin1, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_one]
      simp only [Jred, Jh, gradJr, gradJh, PiLp.sub_apply, Matrix.cons_val_zero]
      ring
    have hLim : Tendsto (fun w : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 10 : ℝ) * ‖w - z‖) (𝓝 z) (𝓝 ((1 / 10 : ℝ) * ‖z - z‖)) :=
      (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousAt
    rw [sub_self, norm_zero, mul_zero] at hLim
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp hLim ε hε] with w hw
    rw [hPoly w, Real.norm_of_nonneg (by positivity)]
    by_cases hwz : w = z
    · simp [hwz, hε]
    · have hpos : 0 < ‖w - z‖ := norm_sub_pos_iff.mpr hwz
      have hEq : ‖w - z‖⁻¹ * ((1 / 10 : ℝ) * ‖w - z‖ ^ 2) = (1 / 10 : ℝ) * ‖w - z‖ := by
        field_simp [hpos.ne']
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), hEq]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hw
      exact hw
  have hLip : ∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖gradJr k x - gradJr k y‖ ≤ CL * ‖x - y‖ := fun k x _ y _ ↦ by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num [CL]) (norm_nonneg _))
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
      Fin.sum_univ_one]
    simp only [gradJr, gradJh, CL, PiLp.sub_apply, Matrix.cons_val_zero]
    ring_nf
    exact le_rfl
  have hGradBound : ∀ k, ‖gradJr k (μ k)‖ ≤ C := fun k ↦ by
    have hp : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ k := by positivity
    have hp1 : (4 / 5 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsq : ((4 / 5 : ℝ) ^ k) ^ 2 ≤ 1 := by nlinarith
    refine le_of_sq_le_sq ?_ (by norm_num [C])
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp only [gradJr, gradJh, μ, C, Matrix.cons_val_zero]
    nlinarith
  have hQBound : ∀ k, trErrorRatio (ΔJ k) (Jred k) (μ k) ≤ β₃ * δ k := fun k ↦ by
    simp [ΔJ, β₃, δ]
  have hδ : ∀ k, τMac < δ k := fun k ↦ by norm_num [τMac, δ]
  have hMod : ∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖x - y‖ ≤ η → |trErrorRatio (ΔJ k) (Jred k) x - trErrorRatio (ΔJ k) (Jred k) y| <
        (1 - β₃) * τMac := fun k x _ y _ _ ↦ by
    simp [ΔJ, β₃, τMac]; norm_num
  have hκ_mem : κ ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [κ]
  have hκArm_mem : κArm ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [κArm]
  have hβ₃_mem : β₃ ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [β₃]
  have hSat0 : ∀ k, SatisfiesArmijoAndTR (Jred k) (ΔJ k) μa μb (μ k)
      κArm κ (δ k) (-gradJr k (μ k)) 0 := fun k ↦
    agc_linesearch_sufficient hBox hκ_mem hκArm_mem hβ₃_mem
      (by norm_num [CL]) (by norm_num [C]) (by norm_num [η]) hμ hDiff hLip hGradBound hQBound
      hδ hMod k 0 (by
        have hMinGt : (1 : ℝ) < min (2 * (1 - κArm) / CL) (η / C) := by
          norm_num [κArm, CL, η, C]
        push_cast
        exact (Real.logb_neg_of_base_lt_one hκ_mem.1 hκ_mem.2 hMinGt).le)
  have hEx_k : ∀ k, ∃ j : ℕ, SatisfiesArmijoAndTR (Jred k) (ΔJ k) μa μb (μ k)
      κArm κ (δ k) (-gradJr k (μ k)) j := fun k ↦ ⟨0, hSat0 k⟩
  have hTrial0 : ∀ k, trialStepPoint μa μb (μ k) κ (-gradJr k (μ k)) 0 = μ (k + 1) := by
    intro k
    have hVec : μ k + (κ ^ 0) • (-gradJr k (μ k)) = μ (k + 1) := by
      ext i
      fin_cases i
      simp only [Fin.zero_eta, pow_zero, one_smul, μ, gradJr, gradJh, PiLp.add_apply,
        PiLp.neg_apply, Matrix.cons_val_zero]
      ring
    rw [trialStepPoint_def, hVec, boxProj_eq_self_of_mem (hμ (k + 1))]
  have hRun : IsTRRBRun Jh gradJh μa μb κArm κ β₁ β₃ ηRho τg τGrad Jred ΔJ gradJr μ δ := by
    refine ⟨hμ 0, isExactModelAt_iff.mpr ⟨rfl, rfl, rfl⟩, fun k ↦ ?_⟩
    have hIdx0 : agcIndex (hEx_k k) = 0 :=
      Nat.eq_zero_of_le_zero (agcIndex_le (hEx_k k) (hSat0 k))
    have hAgc : agcPoint (hEx_k k) = μ (k + 1) := by
      rw [agcPoint_def, hIdx0, hTrial0 k]
    refine ⟨hμ (k + 1), le_rfl, by simp [Jred, ΔJ, Jh], hEx_k k,
      Or.inr (Or.inr ⟨?_, Or.inr rfl, ?_⟩)⟩
    · rw [hAgc]
    · exact isExactModelAt_iff.mpr ⟨rfl, rfl, rfl⟩
  have hContJh : ContinuousOn gradJh (trBox μa μb) := by
    have hComp : Continuous gradJh := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp ?_
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
    exact hComp.continuousOn
  have hJ_pos : ∀ k, ∀ x ∈ trBox μa μb, 0 < Jred k x := fun _ x _ ↦ by
    simp only [Jred, Jh]
    positivity
  have hUnif : UniformEquicontinuousOn (fun k x ↦ trErrorRatio (ΔJ k) (Jred k) x) (trBox μa μb) :=
    uniformEquicontinuousOn_iff_metric.mpr
      fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ by simpa [ΔJ] using hε⟩
  refine ⟨μa, μb, Jh, gradJh, Jred, ΔJ, gradJr, μ, δ, κ, κArm, β₁, β₃, ηRho, τg, τGrad,
    τMac, CL, C, η, hEx_k 0, hBox, hκ_mem, hκArm_mem, by norm_num [β₁], hβ₃_mem,
    by norm_num [δ], by norm_num [τg], by norm_num [τGrad], by norm_num [τMac], by norm_num [CL],
    by norm_num [C], by norm_num [η], hRun, hContJh, hJ_pos, hμ, hDiff, hLip, hGradBound, hQBound,
    hδ, hUnif, hMod, ?_⟩
  have hGtOne : 1 < min (2 * (1 - κArm) * κ / CL) (η * κ / C) := by
    norm_num [κArm, κ, CL, η, C]
  have hNeg : Real.logb κ (min (2 * (1 - κArm) * κ / CL) (η * κ / C)) < 0 :=
    Real.logb_neg_of_base_lt_one hκ_mem.1 hκ_mem.2 hGtOne
  exact lt_of_lt_of_le hNeg (Nat.cast_nonneg _)

end WitnessesAndCounterexample

end Papers.arxiv_2012_11653
