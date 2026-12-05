module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Yi-yan Yao, "Primal-dual
   path-following methods and the trust-region updating strategy for linear programming with
   noisy data", arXiv:2006.07568, https://arxiv.org/abs/2006.07568. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import PaperLib.Optimization.InteriorPoint.StandardFormQP
public import Papers.arxiv_2006_07568.ContinuousNewtonFlow
public import Papers.arxiv_2006_07568.RankDeficientQR
public import Papers.arxiv_2006_07568.AlgorithmAndStep
public import Papers.arxiv_2006_07568.NeighborhoodBounds

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Global Convergence and Rank-Deficient / Noisy LP Pipeline

This module formalizes Section 3 (`Lemma 3.4` and `Theorem 3.1`) of Xin-long Luo and Yi-yan Yao,
*"Primal-dual path-following methods and the trust-region updating strategy for linear programming
with noisy data"* (`arXiv:2006.07568`), together with the end-to-end rank-deficient and noisy
linear programming convergence theorem, a single-step contraction counterexample, and a concrete
joint intended-domain witness, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2006_07568.exists_timeStep_lower_bound`:
  uniform positive lower bound `C_dt > 0` on the continuation time step `Δt_k` whenever iterates
  remain in `OneSidedNbhd A b c γ` and `compMeasure` stays bounded below by `C_μ > 0`.
- `Papers.arxiv_2006_07568.tendsto_compMeasure_zero`,
  `Papers.arxiv_2006_07568.tendsto_compVecNorm_zero`,
  `Papers.arxiv_2006_07568.tendsto_kktResidual_zero_of_oneSidedNbhd`:
  global convergence of the complementarity measure `μ_k`, complementarity product Euclidean norm
  `‖X_k s_k‖₂`, and unperturbed KKT residual `F(z_k)` to `0` as `k → ∞`.
- `Papers.arxiv_2006_07568.theorem_3_1_single_step_contraction_counterexample`:
  explicit `1 × 3` counterexample showing that rejected trial steps leave the primal-dual
  iterate unchanged so single-step contraction of `μ_k` need not hold on every iteration `k`.
- `Papers.arxiv_2006_07568.rankDeficientNoisyLP_pfmtrlp_convergence`:
  end-to-end convergence of the column-pivoted QR + PFMTRLP pipeline for general rank-deficient
  and possibly inconsistent noisy linear programs, yielding strict positivity of recovered primal
  and slack iterates, exact dual feasibility, global least-squares primal optimality, vanishing
  complementarity, and exact primal feasibility and zero duality gap in the consistent case.
- `Papers.arxiv_2006_07568.intended_domain_rankDeficient_noisy_witness`:
  unconditional concrete `2 × 2` rank-1 inconsistent noisy LP witness verifying all hypotheses
  and convergence conclusions without any unproved assumptions.

## Source correspondence

Corresponds to `ptctrlp_jcm.tex` (Section 3, equations (70)–(76), combined with Subsection 2.4
and Algorithm 1):
- Lemma 3.4 (equations (70)–(73)): `exists_timeStep_lower_bound`.
- Theorem 3.1 (equations (74)–(76)): `tendsto_compMeasure_zero`, `tendsto_compVecNorm_zero`,
  `tendsto_kktResidual_zero_of_oneSidedNbhd`.
- End-to-end QR + PFMTRLP pipeline (Subsection 2.4, Algorithm 1, and Section 3):
  `rankDeficientNoisyLP_pfmtrlp_convergence` and `intended_domain_rankDeficient_noisy_witness`.

## Formalization notes

1. In `ptctrlp_jcm.tex` (Section 3, proof of Lemma 3.4, equation (73)), the time-step threshold
   `Δt_k ≤ 0.95 C_μ η₁ / (C_{Δx} C_{Δs})` only guarantees `|ρ_k - 1| ≤ η₁ = 0.25`, overlooking
   that the time-stepping update in equation (32) also requires strict positivity
   `(x_{k+1}^{trial}, s_{k+1}^{trial}) > 0` in order to double `Δt_k`. Including
   `C_min / max C_{Δx} C_{Δs}` in the threshold `C_thr` ensures both `|ρ_k - 1| ≤ 0.25` and
   strict positivity of the trial iterate whenever `Δt_k < C_thr`.
2. In `ptctrlp_jcm.tex` (Section 3, proof of Theorem 3.1, equation (76)), the intermediate
   inequality writes single-step contraction `μ_{k+1} ≤ (1 - 0.95 C_{Δt} / (1 + C_{Δt})) μ_k` on
   every iteration `k`. Because rejected trial steps in Algorithm 1 (equation (34)) keep
   `(x_{k+1}, y_{k+1}, s_{k+1}) = (x_k, y_k, s_k)`, `μ_{k+1} = μ_k` on rejected steps (see
   `theorem_3_1_single_step_contraction_counterexample`). Global convergence still holds because
   every rejected step halves `Δt_k`, so the lower bound `Δt_k ≥ C_{Δt} > 0` forces infinitely
   many accepted steps, each contracting `μ_k` by at least
   `1 - 0.95 C_{Δt} / (1 + C_{Δt})`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2006_07568

/-! ### 1. Uniform Positive Lower Bound on Continuation Time Steps -/

section TimeStepLowerBound

private lemma abs_coord_le_vecNorm {n : ℕ} (v : Fin n → ℝ) (j : Fin n) :
    |v j| ≤ Optimization.InteriorPoint.vecNorm v := by
  rw [Optimization.InteriorPoint.vecNorm_def, ← Real.sqrt_mul_self_eq_abs (v j)]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ j))

private lemma vecNorm_le_sum_of_nonneg {n : ℕ} {v : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j) :
    Optimization.InteriorPoint.vecNorm v ≤ ∑ j : Fin n, v j := by
  rw [Optimization.InteriorPoint.vecNorm_def, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun j _ ↦ hv j, ?_⟩
  simpa only [dotProduct, sq] using Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hv j

private lemma vecNorm_mul_le_mul_vecNorm {n : ℕ} (u v : Fin n → ℝ) :
    Optimization.InteriorPoint.vecNorm (fun j ↦ u j * v j) ≤
      Optimization.InteriorPoint.vecNorm u * Optimization.InteriorPoint.vecNorm v := by
  have hnorm_uv : Optimization.InteriorPoint.vecNorm (fun j ↦ u j * v j) =
      Optimization.InteriorPoint.vecNorm (fun j ↦ |u j| * |v j|) := by
    simp only [Optimization.InteriorPoint.vecNorm_def, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      (u j * v j) * (u j * v j) = (u j * u j) * (v j * v j) := by ring
      _ = (|u j| * |u j|) * (|v j| * |v j|) := by rw [abs_mul_abs_self, abs_mul_abs_self]
      _ = (|u j| * |v j|) * (|u j| * |v j|) := by ring
  have hnorm_u : Optimization.InteriorPoint.vecNorm (fun j ↦ |u j|) =
      Optimization.InteriorPoint.vecNorm u := by
    simp only [Optimization.InteriorPoint.vecNorm_def, dotProduct, abs_mul_abs_self]
  have hnorm_v : Optimization.InteriorPoint.vecNorm (fun j ↦ |v j|) =
      Optimization.InteriorPoint.vecNorm v := by
    simp only [Optimization.InteriorPoint.vecNorm_def, dotProduct, abs_mul_abs_self]
  rw [hnorm_uv, ← hnorm_u, ← hnorm_v]
  refine (vecNorm_le_sum_of_nonneg fun j ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans ?_
  simpa only [Optimization.InteriorPoint.vecNorm_def, dotProduct, sq] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ |u j|) (fun j ↦ |v j|)

/-- Uniform positive lower bound on the continuation time-stepping size `Δt_k` along `pfmtrlpSeq`
whenever all iterates remain in `OneSidedNbhd A b c γ` and `compMeasure` stays bounded below by
`C_μ > 0`. -/
theorem exists_timeStep_lower_bound {m n : ℕ} {γ C_μ : ℝ}
    (hγ : 0 < γ) (hn : 0 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    (b : Fin m → ℝ) (c : Fin n → ℝ) {z₀ : PrimalDualPoint m n}
    (hz₀ : StrictlyFeasiblePoint A b c z₀) {dt₀ : ℝ} (hdt : 0 < dt₀) (hCμ : 0 < C_μ)
    (hk : ∀ k : ℕ,
      (pfmtrlpSeq A b c z₀ dt₀ k).point ∈ OneSidedNbhd A b c γ ∧
        C_μ ≤ Optimization.InteriorPoint.compMeasure
          (pfmtrlpSeq A b c z₀ dt₀ k).point.x (pfmtrlpSeq A b c z₀ dt₀ k).point.s) :
    ∃ C_dt > 0, ∀ k : ℕ, C_dt ≤ (pfmtrlpSeq A b c z₀ dt₀ k).dt := by
  obtain ⟨C_min, hCmin, C_max, _, hxs_bound⟩ :=
    exists_coord_bounds_of_oneSidedNbhd hγ hn hA b c hz₀ hdt hCμ hk
  obtain ⟨C_dx, hCdx, C_ds, hCds, hdz_bound⟩ :=
    exists_newtonDir_norm_bounds hγ hn hA b c hz₀ hdt hCμ hk
  dsimp only at hdz_bound
  set M := max C_dx C_ds
  have hM : 0 < M := lt_max_of_lt_left hCdx
  set C_thr := min ((0.95 * C_μ * 0.25) / (C_dx * C_ds)) (C_min / M)
  have hCthr : 0 < C_thr := lt_min (by positivity) (div_pos hCmin hM)
  set C_dt := min dt₀ (0.5 * C_thr)
  have hCdt : 0 < C_dt := lt_min hdt (by positivity)
  refine ⟨C_dt, hCdt, fun k ↦ ?_⟩
  induction k with
  | zero =>
    rw [pfmtrlpSeq_zero]
    exact min_le_left _ _
  | succ k ih =>
    set st := pfmtrlpSeq A b c z₀ dt₀ k
    have hdt_k : 0 < st.dt := pfmtrlpSeq_dt_pos A b c z₀ hdt k
    rw [pfmtrlpSeq_succ, pfmtrlpNext_def]
    dsimp only
    rcases lt_or_ge st.dt C_thr with hlt | hge
    · set z_k := st.point
      set μ_k := avgResidualMu A b c z_k
      set σ_k := centeringSigma μ_k
      set dz_k := continuationNewtonDir A b c z_k σ_k μ_k
      set α_k := st.dt / (1 + st.dt)
      set trial := z_k + α_k • dz_k
      set rho := trustRegionRatio A b c z_k dz_k st.dt
      have hz_k : StrictlyFeasiblePoint A b c z_k := OneSidedNbhd.strictlyFeasible (hk k).1
      have hxs_k : ∀ j, 0 < z_k.x j ∧ 0 < z_k.s j := fun j ↦ ⟨hz_k.x_pos j, hz_k.s_pos j⟩
      have hdz_k : IsContinuationNewtonStep A b c z_k σ_k μ_k dz_k :=
        continuationNewtonDir_spec hA b c hxs_k σ_k μ_k
      have hμ_eq : μ_k = Optimization.InteriorPoint.compMeasure z_k.x z_k.s :=
        avgResidualMu_eq_compMeasure_of_strictlyFeasible hz_k
      have hμ_ge : C_μ ≤ μ_k := hμ_eq ▸ (hk k).2
      have hσ_le : σ_k ≤ 0.05 := centeringSigma_le μ_k
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hres_low : 0.95 * C_μ ≤ perturbedResidualNorm A b c (σ_k * μ_k) z_k := by
        have hdot_mu : z_k.x ⬝ᵥ z_k.s = (n : ℝ) * μ_k := by
          rw [hμ_eq, Optimization.InteriorPoint.compMeasure_def, Fintype.card_fin,
            ite_eq_right hn.ne']
          field_simp
        have hsum_eq :
            ∑ j : Fin n, (z_k.x j * z_k.s j - σ_k * μ_k) = (n : ℝ) * ((1 - σ_k) * μ_k) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          change z_k.x ⬝ᵥ z_k.s - (n : ℝ) * (σ_k * μ_k) = _
          rw [hdot_mu]
          ring
        have hsq_eq : perturbedResidualNorm A b c (σ_k * μ_k) z_k ^ 2 =
            ∑ j : Fin n, (z_k.x j * z_k.s j - σ_k * μ_k) ^ 2 := by
          rw [perturbedResidualNorm_sq, hz_k.primal_eq, hz_k.dual_eq]
          simp
        have hcs_raw :
            (n : ℝ) * ((1 - σ_k) * μ_k) ≤
              Real.sqrt (n : ℝ) *
                Real.sqrt (∑ j : Fin n, (z_k.x j * z_k.s j - σ_k * μ_k) ^ 2) := by
          have h1 : (n : ℝ) * ((1 - σ_k) * μ_k) =
              ∑ j ∈ (Finset.univ : Finset (Fin n)),
                (1 : ℝ) * (z_k.x j * z_k.s j - σ_k * μ_k) := by
            simp only [one_mul, hsum_eq]
          have h2 : Real.sqrt (n : ℝ) =
              Real.sqrt (∑ j ∈ (Finset.univ : Finset (Fin n)), (1 : ℝ) ^ 2) := by
            simp
          rw [h1, h2]
          exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ ↦ (1 : ℝ))
            (fun j ↦ z_k.x j * z_k.s j - σ_k * μ_k)
        have h1σ_mu : 0.95 * C_μ ≤ (1 - σ_k) * μ_k :=
          mul_le_mul (by linarith) hμ_ge hCμ.le (by linarith)
        have hcs_sq : ((n : ℝ) * ((1 - σ_k) * μ_k)) ^ 2 ≤
            (n : ℝ) * perturbedResidualNorm A b c (σ_k * μ_k) z_k ^ 2 := by
          have hsq := pow_le_pow_left₀ (mul_nonneg hn_pos.le (by linarith)) hcs_raw 2
          nth_rw 2 [mul_pow] at hsq
          rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt
            (Finset.sum_nonneg fun j _ ↦ sq_nonneg _), ← hsq_eq] at hsq
          exact hsq
        have hcs_eq : ((n : ℝ) * ((1 - σ_k) * μ_k)) ^ 2 =
            (n : ℝ) * ((n : ℝ) * ((1 - σ_k) * μ_k) ^ 2) := by ring
        rw [hcs_eq] at hcs_sq
        have hmul_sq : (n : ℝ) * ((1 - σ_k) * μ_k) ^ 2 ≤
            perturbedResidualNorm A b c (σ_k * μ_k) z_k ^ 2 :=
          le_of_mul_le_mul_left hcs_sq hn_pos
        have hsq_le : ((1 - σ_k) * μ_k) ^ 2 ≤
            perturbedResidualNorm A b c (σ_k * μ_k) z_k ^ 2 :=
          (le_mul_of_one_le_left (sq_nonneg _) hn_ge_one).trans hmul_sq
        have hsq_final : (0.95 * C_μ) ^ 2 ≤
            perturbedResidualNorm A b c (σ_k * μ_k) z_k ^ 2 :=
          (pow_le_pow_left₀ (by positivity) h1σ_mu 2).trans hsq_le
        exact le_of_sq_le_sq hsq_final (perturbedResidualNorm_nonneg _ _ _ _ _)
      have hres_pos : 0 < perturbedResidualNorm A b c (σ_k * μ_k) z_k :=
        lt_of_lt_of_le (by positivity) hres_low
      have hprod_norm :
          Optimization.InteriorPoint.vecNorm (fun j ↦ dz_k.x j * dz_k.s j) ≤ C_dx * C_ds := by
        refine (vecNorm_mul_le_mul_vecNorm dz_k.x dz_k.s).trans ?_
        exact mul_le_mul (hdz_bound k).1 (hdz_bound k).2
          (Optimization.InteriorPoint.vecNorm_nonneg _) hCdx.le
      have hα_lt : α_k < st.dt := by
        have h1dt : 1 < 1 + st.dt := by linarith
        exact div_lt_self hdt_k h1dt
      have hα_pos : 0 < α_k := div_pos hdt_k (by linarith)
      have hrho : |rho - 1| ≤ 0.25 := by
        have hbound := abs_trustRegionRatio_sub_one_le hdz_k hdt_k hres_pos.ne'
        have hnum_le :
            Optimization.InteriorPoint.vecNorm (fun j ↦ dz_k.x j * dz_k.s j) /
              perturbedResidualNorm A b c (σ_k * μ_k) z_k ≤
            (C_dx * C_ds) / (0.95 * C_μ) :=
          div_le_div₀ (mul_nonneg hCdx.le hCds.le) hprod_norm (by positivity) hres_low
        have hdt_thr : st.dt ≤ (0.95 * C_μ * 0.25) / (C_dx * C_ds) :=
          hlt.le.trans (min_le_left _ _)
        calc
          |rho - 1|
              ≤ α_k * (Optimization.InteriorPoint.vecNorm (fun j ↦ dz_k.x j * dz_k.s j) /
                  perturbedResidualNorm A b c (σ_k * μ_k) z_k) := hbound
          _ ≤ st.dt * ((C_dx * C_ds) / (0.95 * C_μ)) :=
                mul_le_mul hα_lt.le hnum_le
                  (div_nonneg (Optimization.InteriorPoint.vecNorm_nonneg _) hres_pos.le)
                  hdt_k.le
          _ ≤ ((0.95 * C_μ * 0.25) / (C_dx * C_ds)) * ((C_dx * C_ds) / (0.95 * C_μ)) :=
                mul_le_mul_of_nonneg_right hdt_thr (by positivity)
          _ = 0.25 := by field_simp
      have htrialPos : (∀ j, 0 < trial.x j) ∧ (∀ j, 0 < trial.s j) := by
        have hα_M : α_k * M < C_min := by
          have h1 : α_k * M < C_thr * M := mul_lt_mul_of_pos_right (hα_lt.trans hlt) hM
          have h2 : C_thr * M ≤ (C_min / M) * M :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
          have h3 : (C_min / M) * M = C_min := div_mul_cancel₀ C_min hM.ne'
          linarith
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · have hdx_le : |dz_k.x j| ≤ M :=
            (abs_coord_le_vecNorm dz_k.x j).trans ((hdz_bound k).1.trans (le_max_left _ _))
          have hmul_le : α_k * |dz_k.x j| ≤ α_k * M :=
            mul_le_mul_of_nonneg_left hdx_le hα_pos.le
          have hneg : -dz_k.x j ≤ |dz_k.x j| := neg_le_abs (dz_k.x j)
          have hmul_neg : -(α_k * |dz_k.x j|) ≤ α_k * dz_k.x j := by nlinarith
          have hx_ge : C_min ≤ z_k.x j := (hxs_bound k j).1
          rw [PrimalDualPoint.add_x, PrimalDualPoint.smul_x, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          linarith
        · have hds_le : |dz_k.s j| ≤ M :=
            (abs_coord_le_vecNorm dz_k.s j).trans ((hdz_bound k).2.trans (le_max_right _ _))
          have hmul_le : α_k * |dz_k.s j| ≤ α_k * M :=
            mul_le_mul_of_nonneg_left hds_le hα_pos.le
          have hneg : -dz_k.s j ≤ |dz_k.s j| := neg_le_abs (dz_k.s j)
          have hmul_neg : -(α_k * |dz_k.s j|) ≤ α_k * dz_k.s j := by nlinarith
          have hs_ge : C_min ≤ z_k.s j := (hxs_bound k j).2.2.1
          rw [PrimalDualPoint.add_s, PrimalDualPoint.smul_s, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          linarith
      rw [nextTimeStep_double st.dt hrho htrialPos]
      linarith
    · have hhalf := half_dt_le_nextTimeStep
        (trustRegionRatio A b c st.point
          (continuationNewtonDir A b c st.point
            (centeringSigma (avgResidualMu A b c st.point)) (avgResidualMu A b c st.point))
          st.dt)
        ((∀ j, 0 < (st.point + (st.dt / (1 + st.dt)) •
          continuationNewtonDir A b c st.point
            (centeringSigma (avgResidualMu A b c st.point)) (avgResidualMu A b c st.point)).x j) ∧
         (∀ j, 0 < (st.point + (st.dt / (1 + st.dt)) •
          continuationNewtonDir A b c st.point
            (centeringSigma (avgResidualMu A b c st.point)) (avgResidualMu A b c st.point)).s j))
        hdt_k.le
      have h1 : C_dt ≤ 0.5 * C_thr := min_le_right _ _
      have h2 : 0.5 * C_thr ≤ 0.5 * st.dt := by linarith
      exact h1.trans (h2.trans hhalf)

end TimeStepLowerBound

/-! ### 2. Global Convergence of Complementarity and KKT Residuals -/

section GlobalConvergenceTheorems

private lemma dt_succ_eq_half_of_not_accepted {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {st : PfmtrlpIterate m n}
    (hnot : ¬ (
      let μ := avgResidualMu A b c st.point
      let σ := centeringSigma μ
      let dz := continuationNewtonDir A b c st.point σ μ
      let α := st.dt / (1 + st.dt)
      let trial := st.point + α • dz
      trustRegionRatio A b c st.point dz st.dt ≥ 1e-6 ∧
        (∀ j, 0 < trial.x j) ∧ (∀ j, 0 < trial.s j))) :
    (pfmtrlpNext A b c st).dt = 0.5 * st.dt := by
  rw [pfmtrlpNext_def]
  dsimp only
  refine nextTimeStep_half st.dt ?_
  by_cases hpos :
      (∀ j, 0 < (st.point + (st.dt / (1 + st.dt)) •
        continuationNewtonDir A b c st.point
          (centeringSigma (avgResidualMu A b c st.point)) (avgResidualMu A b c st.point)).x j) ∧
      (∀ j, 0 < (st.point + (st.dt / (1 + st.dt)) •
        continuationNewtonDir A b c st.point
          (centeringSigma (avgResidualMu A b c st.point)) (avgResidualMu A b c st.point)).s j)
  · left
    have hrho_lt :
        trustRegionRatio A b c st.point
          (continuationNewtonDir A b c st.point
            (centeringSigma (avgResidualMu A b c st.point)) (avgResidualMu A b c st.point))
          st.dt < 1e-6 := by
      by_contra hge
      exact hnot ⟨not_lt.mp hge, hpos⟩
    exact lt_abs.mpr (Or.inr (by linarith))
  · exact Or.inr hpos

private lemma compMeasure_succ_le_of_accepted {m n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    (b : Fin m → ℝ) (c : Fin n → ℝ)
    {st : PfmtrlpIterate m n} (hz : StrictlyFeasiblePoint A b c st.point)
    {C_dt : ℝ} (hCdt : 0 < C_dt) (hdt : C_dt ≤ st.dt)
    (hacc :
      let μ := avgResidualMu A b c st.point
      let σ := centeringSigma μ
      let dz := continuationNewtonDir A b c st.point σ μ
      let α := st.dt / (1 + st.dt)
      let trial := st.point + α • dz
      trustRegionRatio A b c st.point dz st.dt ≥ 1e-6 ∧
        (∀ j, 0 < trial.x j) ∧ (∀ j, 0 < trial.s j)) :
    Optimization.InteriorPoint.compMeasure
        (pfmtrlpNext A b c st).point.x (pfmtrlpNext A b c st).point.s ≤
      (1 - 0.95 * (C_dt / (1 + C_dt))) *
        Optimization.InteriorPoint.compMeasure st.point.x st.point.s := by
  rw [pfmtrlpNext_def]
  dsimp only
  rw [ite_eq_left hacc]
  set μ := avgResidualMu A b c st.point
  set σ := centeringSigma μ
  set dz := continuationNewtonDir A b c st.point σ μ
  set α := st.dt / (1 + st.dt)
  have hxs : ∀ j, 0 < st.point.x j ∧ 0 < st.point.s j := fun j ↦ ⟨hz.x_pos j, hz.s_pos j⟩
  have hdz : IsContinuationNewtonStep A b c st.point σ μ dz :=
    continuationNewtonDir_spec hA b c hxs σ μ
  have hμ_eq : μ = Optimization.InteriorPoint.compMeasure st.point.x st.point.s :=
    avgResidualMu_eq_compMeasure_of_strictlyFeasible hz
  rw [PrimalDualPoint.add_x, PrimalDualPoint.smul_x, PrimalDualPoint.add_s,
    PrimalDualPoint.smul_s,
    compMeasure_add_smul_eq_of_isContinuationNewtonStep hn hz (hμ_eq ▸ hdz) α]
  have h1σ : 0.95 ≤ 1 - σ := by linarith [centeringSigma_le μ]
  have hα_ge : C_dt / (1 + C_dt) ≤ α :=
    (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
  have hprod_ge : 0.95 * (C_dt / (1 + C_dt)) ≤ (1 - σ) * α :=
    mul_le_mul h1σ hα_ge (div_nonneg hCdt.le (by linarith)) (by linarith)
  have hfactor : 1 - (1 - σ) * α ≤ 1 - 0.95 * (C_dt / (1 + C_dt)) := by linarith
  have hcomp_nonneg : 0 ≤ Optimization.InteriorPoint.compMeasure st.point.x st.point.s :=
    Optimization.InteriorPoint.compMeasure_nonneg (fun j ↦ (hz.x_pos j).le)
      (fun j ↦ (hz.s_pos j).le)
  exact mul_le_mul_of_nonneg_right hfactor hcomp_nonneg

/-- Global convergence of the complementarity measure `compMeasure` along `pfmtrlpSeq` to `0`
whenever all iterates remain inside `OneSidedNbhd A b c γ`. -/
theorem tendsto_compMeasure_zero {m n : ℕ} {γ : ℝ}
    (hγ : 0 < γ) (hn : 0 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    (b : Fin m → ℝ) (c : Fin n → ℝ) {z₀ : PrimalDualPoint m n}
    (hz₀ : StrictlyFeasiblePoint A b c z₀) {dt₀ : ℝ} (hdt : 0 < dt₀)
    (hnbhd : ∀ k : ℕ, (pfmtrlpSeq A b c z₀ dt₀ k).point ∈ OneSidedNbhd A b c γ) :
    Filter.Tendsto
      (fun k ↦ Optimization.InteriorPoint.compMeasure
        (pfmtrlpSeq A b c z₀ dt₀ k).point.x (pfmtrlpSeq A b c z₀ dt₀ k).point.s)
      Filter.atTop (nhds 0) := by
  set μSeq : ℕ → ℝ := fun k ↦ Optimization.InteriorPoint.compMeasure
    (pfmtrlpSeq A b c z₀ dt₀ k).point.x (pfmtrlpSeq A b c z₀ dt₀ k).point.s
  have hnonneg : ∀ k : ℕ, 0 ≤ μSeq k := fun k ↦ by
    have hsf := OneSidedNbhd.strictlyFeasible (hnbhd k)
    exact Optimization.InteriorPoint.compMeasure_nonneg (fun j ↦ (hsf.x_pos j).le)
      (fun j ↦ (hsf.s_pos j).le)
  have hanti : Antitone μSeq := compMeasure_pfmtrlpSeq_antitone hn hA b c hz₀ hdt
  have hbdd : BddBelow (Set.range μSeq) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hnonneg k⟩
  set L := ⨅ k, μSeq k
  have hL_tend : Filter.Tendsto μSeq Filter.atTop (nhds L) := tendsto_atTop_ciInf hanti hbdd
  have hL_nonneg : 0 ≤ L := le_ciInf hnonneg
  by_cases hL0 : L = 0
  · exact hL0 ▸ hL_tend
  · exfalso
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
    have hk : ∀ k : ℕ, (pfmtrlpSeq A b c z₀ dt₀ k).point ∈ OneSidedNbhd A b c γ ∧
        L ≤ μSeq k := fun k ↦ ⟨hnbhd k, ciInf_le hbdd k⟩
    obtain ⟨C_dt, hCdt, hdt_lb⟩ :=
      exists_timeStep_lower_bound hγ hn hA b c hz₀ hdt hL_pos hk
    let Accepted : ℕ → Prop := fun k ↦
      let st := pfmtrlpSeq A b c z₀ dt₀ k
      let μ := avgResidualMu A b c st.point
      let σ := centeringSigma μ
      let dz := continuationNewtonDir A b c st.point σ μ
      let α := st.dt / (1 + st.dt)
      let trial := st.point + α • dz
      trustRegionRatio A b c st.point dz st.dt ≥ 1e-6 ∧
        (∀ j, 0 < trial.x j) ∧ (∀ j, 0 < trial.s j)
    have hex_acc : ∀ K : ℕ, ∃ k ≥ K, Accepted k := by
      intro K
      by_contra hno
      have hrej : ∀ k ≥ K, ¬ Accepted k := fun k hkK hacc ↦ hno ⟨k, hkK, hacc⟩
      have hdt_pow : ∀ r : ℕ,
          (pfmtrlpSeq A b c z₀ dt₀ (K + r)).dt =
            (0.5 : ℝ) ^ r * (pfmtrlpSeq A b c z₀ dt₀ K).dt := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [show K + (r + 1) = (K + r) + 1 by omega, pfmtrlpSeq_succ,
            dt_succ_eq_half_of_not_accepted (hrej (K + r) (by omega)), ihr]
          ring
      have hpow_tend : Filter.Tendsto
          (fun r : ℕ ↦ (0.5 : ℝ) ^ r * (pfmtrlpSeq A b c z₀ dt₀ K).dt)
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
          (pfmtrlpSeq A b c z₀ dt₀ K).dt
      obtain ⟨r, hr⟩ := ((tendsto_order.mp hpow_tend).2 C_dt hCdt).exists
      have hle := hdt_lb (K + r)
      rw [hdt_pow r] at hle
      linarith
    let q := 1 - 0.95 * (C_dt / (1 + C_dt))
    have hq_pos : 0 < q := by
      have hfrac_lt : C_dt / (1 + C_dt) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      dsimp only [q]
      linarith
    have hq_lt : q < 1 := by
      have hfrac_pos : 0 < C_dt / (1 + C_dt) := div_pos hCdt (by linarith)
      dsimp only [q]
      linarith
    let ε := L * (1 - q) / 2
    have hε : 0 < ε := by positivity
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hL_tend ε hε
    obtain ⟨k, hkK, hacc⟩ := hex_acc K
    have hμk_lt : μSeq k < L + ε := by
      have hdist := hK k hkK
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    have hstep : μSeq (k + 1) ≤ q * μSeq k := by
      dsimp only [μSeq]
      rw [pfmtrlpSeq_succ]
      exact compMeasure_succ_le_of_accepted hn hA b c
        (OneSidedNbhd.strictlyFeasible (hnbhd k)) hCdt (hdt_lb k) hacc
    have hL_le_succ : L ≤ μSeq (k + 1) := ciInf_le hbdd (k + 1)
    have hq_mul_lt : q * (L + ε) < L := by
      have hdiff : L - q * (L + ε) = L * (1 - q) * (1 - q / 2) := by
        simp only [ε]
        ring
      have h1q2 : 0 < 1 - q / 2 := by linarith
      have hpos_diff : 0 < L * (1 - q) * (1 - q / 2) :=
        mul_pos (mul_pos hL_pos (sub_pos.mpr hq_lt)) h1q2
      linarith
    have hmul_lt : q * μSeq k < q * (L + ε) := mul_lt_mul_of_pos_left hμk_lt hq_pos
    linarith

/-- Global convergence of the complementarity product Euclidean norm
`vecNorm (fun j ↦ x_k j * s_k j)` along `pfmtrlpSeq` to `0`. -/
theorem tendsto_compVecNorm_zero {m n : ℕ} {γ : ℝ}
    (hγ : 0 < γ) (hn : 0 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    (b : Fin m → ℝ) (c : Fin n → ℝ) {z₀ : PrimalDualPoint m n}
    (hz₀ : StrictlyFeasiblePoint A b c z₀) {dt₀ : ℝ} (hdt : 0 < dt₀)
    (hnbhd : ∀ k : ℕ, (pfmtrlpSeq A b c z₀ dt₀ k).point ∈ OneSidedNbhd A b c γ) :
    Filter.Tendsto
      (fun k ↦ Optimization.InteriorPoint.vecNorm
        (fun j ↦ (pfmtrlpSeq A b c z₀ dt₀ k).point.x j *
          (pfmtrlpSeq A b c z₀ dt₀ k).point.s j))
      Filter.atTop (nhds 0) := by
  have hcomp := tendsto_compMeasure_zero hγ hn hA b c hz₀ hdt hnbhd
  have hmul : Filter.Tendsto
      (fun k ↦ (n : ℝ) * Optimization.InteriorPoint.compMeasure
        (pfmtrlpSeq A b c z₀ dt₀ k).point.x (pfmtrlpSeq A b c z₀ dt₀ k).point.s)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hcomp.const_mul (n : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun k ↦ ?_) (fun k ↦ ?_)
  · exact Optimization.InteriorPoint.vecNorm_nonneg _
  · set z_k := (pfmtrlpSeq A b c z₀ dt₀ k).point
    have hz_k : StrictlyFeasiblePoint A b c z_k := OneSidedNbhd.strictlyFeasible (hnbhd k)
    have hle := vecNorm_le_sum_of_nonneg
      (fun j ↦ mul_nonneg (hz_k.x_pos j).le (hz_k.s_pos j).le)
    have hsum : ∑ j : Fin n, z_k.x j * z_k.s j =
        (n : ℝ) * Optimization.InteriorPoint.compMeasure z_k.x z_k.s := by
      rw [Optimization.InteriorPoint.compMeasure_def, Fintype.card_fin, ite_eq_right hn.ne']
      change z_k.x ⬝ᵥ z_k.s = _
      field_simp
    exact hsum ▸ hle

private lemma norm_zero_zero_toLp {m n : ℕ} (v : Fin n → ℝ) :
    ‖((0 : EuclideanSpace ℝ (Fin m)), (0 : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 v)‖ =
      Optimization.InteriorPoint.vecNorm v := by
  rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_eq_right (norm_nonneg _),
    max_eq_right (norm_nonneg _)]
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = Optimization.InteriorPoint.vecNorm v ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Optimization.InteriorPoint.vecNorm_sq]
    simp only [Real.norm_eq_abs, abs_mul_abs_self, dotProduct, sq]
  exact le_antisymm
    (le_of_sq_le_sq hsq.le (Optimization.InteriorPoint.vecNorm_nonneg v))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

private lemma euclidNormSq_zero_zero_toLp {m n : ℕ} (v : Fin n → ℝ) :
    euclidNormSq
        ((0 : EuclideanSpace ℝ (Fin m)), (0 : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 v) =
      Optimization.InteriorPoint.vecNorm v ^ 2 := by
  rw [euclidNormSq_def, norm_zero, norm_zero, zero_pow two_ne_zero, zero_add, zero_add,
    EuclideanSpace.norm_sq_eq, Optimization.InteriorPoint.vecNorm_sq]
  simp only [Real.norm_eq_abs, abs_mul_abs_self, dotProduct, sq]

/-- Global convergence of the unperturbed KKT residual norm and squared Euclidean residual norm
along `pfmtrlpSeq` to `0`. -/
theorem tendsto_kktResidual_zero_of_oneSidedNbhd {m n : ℕ} {γ : ℝ}
    (hγ : 0 < γ) (hn : 0 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    (b : Fin m → ℝ) (c : Fin n → ℝ) {z₀ : PrimalDualPoint m n}
    (hz₀ : StrictlyFeasiblePoint A b c z₀) {dt₀ : ℝ} (hdt : 0 < dt₀)
    (hnbhd : ∀ k : ℕ, (pfmtrlpSeq A b c z₀ dt₀ k).point ∈ OneSidedNbhd A b c γ) :
    Filter.Tendsto
      (fun k ↦ ‖kktResidual A b c
        (WithLp.toLp 2 (pfmtrlpSeq A b c z₀ dt₀ k).point.x,
          WithLp.toLp 2 (pfmtrlpSeq A b c z₀ dt₀ k).point.y,
          WithLp.toLp 2 (pfmtrlpSeq A b c z₀ dt₀ k).point.s)‖)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun k ↦ euclidNormSq (kktResidual A b c
        (WithLp.toLp 2 (pfmtrlpSeq A b c z₀ dt₀ k).point.x,
          WithLp.toLp 2 (pfmtrlpSeq A b c z₀ dt₀ k).point.y,
          WithLp.toLp 2 (pfmtrlpSeq A b c z₀ dt₀ k).point.s)))
      Filter.atTop (nhds 0) := by
  have hvec := tendsto_compVecNorm_zero hγ hn hA b c hz₀ hdt hnbhd
  have hkkt_eq : ∀ k : ℕ,
      let z_k := (pfmtrlpSeq A b c z₀ dt₀ k).point
      kktResidual A b c
          (WithLp.toLp 2 z_k.x, WithLp.toLp 2 z_k.y, WithLp.toLp 2 z_k.s) =
        ((0 : EuclideanSpace ℝ (Fin m)), (0 : EuclideanSpace ℝ (Fin n)),
          WithLp.toLp 2 (fun j ↦ z_k.x j * z_k.s j)) := by
    intro k
    dsimp only
    set z_k := (pfmtrlpSeq A b c z₀ dt₀ k).point
    have hz_k : StrictlyFeasiblePoint A b c z_k := OneSidedNbhd.strictlyFeasible (hnbhd k)
    rw [kktResidual_def]
    simp only [hz_k.primal_eq, hz_k.dual_eq, sub_self, WithLp.toLp_zero]
    rfl
  constructor
  · refine hvec.congr fun k ↦ ?_
    dsimp only
    rw [hkkt_eq k, norm_zero_zero_toLp]
  · have hvec_sq : Filter.Tendsto
        (fun k ↦ Optimization.InteriorPoint.vecNorm
          (fun j ↦ (pfmtrlpSeq A b c z₀ dt₀ k).point.x j *
            (pfmtrlpSeq A b c z₀ dt₀ k).point.s j) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using hvec.pow 2
    refine hvec_sq.congr fun k ↦ ?_
    dsimp only
    rw [hkkt_eq k, euclidNormSq_zero_zero_toLp]

end GlobalConvergenceTheorems

/-! ### 3. Single-Step Contraction Counterexample -/

section Counterexample

/-- Explicit `1 × 3` counterexample showing that rejected trial steps leave the iterate unchanged,
so single-step contraction of `compMeasure` does not hold at every iteration `k`. -/
theorem theorem_3_1_single_step_contraction_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 3) ℝ) (b : Fin 1 → ℝ) (c : Fin 3 → ℝ)
      (γ : ℝ) (z₀ : PrimalDualPoint 1 3) (dt₀ : ℝ),
      A.HasFullRowRank ∧ 0 < γ ∧ γ < 1 ∧ 0 < dt₀ ∧
      z₀ ∈ OneSidedNbhd A b c γ ∧
      (let μ₀ := avgResidualMu A b c z₀
       let dz₀ := continuationNewtonDir A b c z₀ (centeringSigma μ₀) μ₀
       (z₀ + (dt₀ / (1 + dt₀)) • dz₀).s 0 = -7 / 380 ∧
       (z₀ + (dt₀ / (1 + dt₀)) • dz₀).s 0 < 0) ∧
      (pfmtrlpSeq A b c z₀ dt₀ 1).point = z₀ ∧
      ∀ C_dt > 0,
        ¬ (Optimization.InteriorPoint.compMeasure
            (pfmtrlpSeq A b c z₀ dt₀ 1).point.x
            (pfmtrlpSeq A b c z₀ dt₀ 1).point.s ≤
          (1 - 0.95 * (C_dt / (1 + C_dt))) *
            Optimization.InteriorPoint.compMeasure z₀.x z₀.s) := by
  set A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 1]]
  set b : Fin 1 → ℝ := ![3]
  set c : Fin 3 → ℝ := ![1, 10, 10]
  set γ : ℝ := 1 / 1000
  set z₀ : PrimalDualPoint 1 3 := ⟨![1, 1, 1], ![0], ![1, 10, 10]⟩
  set dt₀ : ℝ := 9 / 10
  have hA : A.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨![y 0, 0, 0], ?_⟩
    ext i
    fin_cases i
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hxs : ∀ j : Fin 3, 0 < z₀.x j ∧ 0 < z₀.s j := by
    intro j
    fin_cases j <;> simp [z₀]
  have hcomp_z₀ : Optimization.InteriorPoint.compMeasure z₀.x z₀.s = 7 := by
    rw [Optimization.InteriorPoint.compMeasure_def, Fintype.card_fin, ite_eq_right (by decide)]
    simp only [dotProduct, Fin.sum_univ_three, z₀]
    norm_num
  have hz₀ : z₀ ∈ OneSidedNbhd A b c γ := by
    rw [mem_oneSidedNbhd_iff, strictlyFeasiblePoint_iff]
    refine ⟨⟨?_, ?_, fun j ↦ (hxs j).1, fun j ↦ (hxs j).2⟩, ?_⟩
    · ext i
      fin_cases i
      simp [A, b, z₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    · ext j
      fin_cases j <;> simp [A, c, z₀]
    · intro j
      rw [hcomp_z₀]
      fin_cases j <;> simp [γ, z₀] <;> norm_num
  have hμ₀ : avgResidualMu A b c z₀ = 7 := by
    rw [avgResidualMu_eq_compMeasure_of_strictlyFeasible (OneSidedNbhd.strictlyFeasible hz₀),
      hcomp_z₀]
  have hσ₀ : centeringSigma (avgResidualMu A b c z₀) = 1 / 20 := by
    rw [hμ₀, centeringSigma_def]
    norm_num
  set dzExact : PrimalDualPoint 1 3 :=
    ⟨![3 / 2, -(3 / 4), -(3 / 4)], ![43 / 20], ![-(43 / 20), -(43 / 20), -(43 / 20)]⟩
  have hstep : IsContinuationNewtonStep A b c z₀ (1 / 20) 7 dzExact := by
    have hsf := OneSidedNbhd.strictlyFeasible hz₀
    rw [isContinuationNewtonStep_iff, hsf.primal_eq, hsf.dual_eq, sub_self, sub_self, neg_zero]
    refine ⟨?_, ?_, ?_⟩
    · ext i
      fin_cases i
      simp [A, dzExact, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    · ext j
      fin_cases j <;> simp [A, dzExact]
    · ext j
      fin_cases j <;> simp [z₀, dzExact] <;> norm_num
  have hdz_eq : continuationNewtonDir A b c z₀
      (centeringSigma (avgResidualMu A b c z₀)) (avgResidualMu A b c z₀) = dzExact := by
    rw [hσ₀, hμ₀]
    exact (continuationNewtonDir_eq hA hxs hstep).symm
  have hs0_eq : (z₀ + (dt₀ / (1 + dt₀)) • dzExact).s 0 = -7 / 380 := by
    simp only [PrimalDualPoint.add_s, PrimalDualPoint.smul_s, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, z₀, dzExact, dt₀, Matrix.cons_val_zero]
    norm_num
  have hs0_neg : (z₀ + (dt₀ / (1 + dt₀)) • dzExact).s 0 < 0 := by
    rw [hs0_eq]
    norm_num
  have hp1_eq : (pfmtrlpSeq A b c z₀ dt₀ 1).point = z₀ := by
    change (pfmtrlpSeq A b c z₀ dt₀ (0 + 1)).point = z₀
    rw [pfmtrlpSeq_succ, pfmtrlpSeq_zero, pfmtrlpNext_def]
    dsimp only
    rw [hdz_eq]
    have hnot_pos : ¬ ((∀ j : Fin 3, 0 < (z₀ + (dt₀ / (1 + dt₀)) • dzExact).x j) ∧
        ∀ j : Fin 3, 0 < (z₀ + (dt₀ / (1 + dt₀)) • dzExact).s j) := by
      rintro ⟨_, hs_pos⟩
      exact absurd (hs_pos 0) (not_lt.mpr hs0_neg.le)
    have hnot_acc : ¬ (trustRegionRatio A b c z₀ dzExact dt₀ ≥ 1e-6 ∧
        (∀ j : Fin 3, 0 < (z₀ + (dt₀ / (1 + dt₀)) • dzExact).x j) ∧
        ∀ j : Fin 3, 0 < (z₀ + (dt₀ / (1 + dt₀)) • dzExact).s j) :=
      fun h ↦ hnot_pos ⟨h.2.1, h.2.2⟩
    rw [ite_eq_right hnot_acc]
  refine ⟨A, b, c, γ, z₀, dt₀, hA, by norm_num, by norm_num, by norm_num, hz₀,
    ?_, hp1_eq, fun C_dt hCdt hle ↦ ?_⟩
  · dsimp only
    rw [hdz_eq]
    exact ⟨hs0_eq, hs0_neg⟩
  · rw [hp1_eq, hcomp_z₀] at hle
    have hfrac_pos : 0 < C_dt / (1 + C_dt) := div_pos hCdt (by linarith)
    nlinarith

end Counterexample

/-! ### 4. End-to-End Rank-Deficient / Noisy LP Convergence and Witness -/

section RankDeficientNoisyConvergence

private lemma permMatrix_transpose_mul_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.permMatrix ℝ)ᵀ * σ.permMatrix ℝ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

private lemma permMatrix_mul_transpose_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℝ * (σ.permMatrix ℝ)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

private lemma permMatrix_mulVec_dotProduct {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u v : Fin n → ℝ) :
    (σ.permMatrix ℝ *ᵥ u) ⬝ᵥ (σ.permMatrix ℝ *ᵥ v) = u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    permMatrix_transpose_mul_self, Matrix.one_mulVec]

private lemma vecNorm_permMatrix_mulVec_mul {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u v : Fin n → ℝ) :
    Optimization.InteriorPoint.vecNorm
        (fun j ↦ (σ.permMatrix ℝ *ᵥ u) j * (σ.permMatrix ℝ *ᵥ v) j) =
      Optimization.InteriorPoint.vecNorm (fun j ↦ u j * v j) := by
  simp only [Optimization.InteriorPoint.vecNorm_def, dotProduct, Matrix.permMatrix_mulVec,
    Function.comp_apply]
  congr 1
  exact Fintype.sum_equiv σ
    (fun j ↦ (u (σ j) * v (σ j)) * (u (σ j) * v (σ j)))
    (fun j ↦ (u j * v j) * (u j * v j))
    (fun _ ↦ rfl)

/-- End-to-end convergence of the rank-revealing column-pivoted QR + PFMTRLP pipeline on
general rank-deficient and possibly inconsistent noisy linear programs:
- Recovered iterates `(x_k, y_k, s_k) = (P x̃_k, Q₁ ỹ_k, P s̃_k)` satisfy strict positivity
  `(x_k, s_k) > 0`, exact dual feasibility `Aᵀ y_k + s_k = c`, and global least-squares primal
  optimality `min ‖A x - b‖₂²` at every iteration `k`;
- Both the recovered complementarity gap `x_k ⬝ᵥ s_k` and complementarity product norm
  `‖X_k s_k‖₂` converge to `0` as `k → ∞`;
- Whenever the original system `A x₀ = b` is consistent, `A x_k = b` for all `k` and the duality
  gap `c ⬝ᵥ x_k - b ⬝ᵥ y_k` converges to `0`. -/
theorem rankDeficientNoisyLP_pfmtrlp_convergence {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (F : QRColumnPivot A)
    (b : Fin m → ℝ) (c : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) (hn : 0 < n)
    {z₀ : PrimalDualPoint A.rank n} {dt₀ : ℝ} (hdt : 0 < dt₀)
    (hnbhd : ∀ k : ℕ,
      (pfmtrlpSeq F.r₁ (F.q₁ᵀ *ᵥ b) ((F.perm.permMatrix ℝ)ᵀ *ᵥ c) z₀ dt₀ k).point ∈
        OneSidedNbhd F.r₁ (F.q₁ᵀ *ᵥ b) ((F.perm.permMatrix ℝ)ᵀ *ᵥ c) γ) :
    let P := F.perm.permMatrix ℝ
    let zSeq := fun k ↦
      (pfmtrlpSeq F.r₁ (F.q₁ᵀ *ᵥ b) (Pᵀ *ᵥ c) z₀ dt₀ k).point
    let xSeq := fun k ↦ P *ᵥ (zSeq k).x
    let ySeq := fun k ↦ F.q₁ *ᵥ (zSeq k).y
    let sSeq := fun k ↦ P *ᵥ (zSeq k).s
    (∀ k : ℕ,
      (∀ j : Fin n, 0 < xSeq k j) ∧
      (∀ j : Fin n, 0 < sSeq k j) ∧
      Aᵀ *ᵥ ySeq k + sSeq k = c ∧
      (∀ x' : Fin n → ℝ,
        ‖WithLp.toLp 2 (A *ᵥ xSeq k - b)‖ ^ 2 ≤
          ‖WithLp.toLp 2 (A *ᵥ x' - b)‖ ^ 2)) ∧
    Filter.Tendsto (fun k ↦ xSeq k ⬝ᵥ sSeq k) Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun k ↦ Optimization.InteriorPoint.vecNorm (fun j ↦ xSeq k j * sSeq k j))
      Filter.atTop (nhds 0) ∧
    ((∃ x₀ : Fin n → ℝ, A *ᵥ x₀ = b) →
      (∀ k : ℕ, A *ᵥ xSeq k = b) ∧
      Filter.Tendsto (fun k ↦ c ⬝ᵥ xSeq k - b ⬝ᵥ ySeq k) Filter.atTop (nhds 0)) := by
  dsimp only
  set P := F.perm.permMatrix ℝ
  set b_r := F.q₁ᵀ *ᵥ b
  set c_r := Pᵀ *ᵥ c
  set zSeq : ℕ → PrimalDualPoint A.rank n :=
    fun k ↦ (pfmtrlpSeq F.r₁ b_r c_r z₀ dt₀ k).point
  set xSeq : ℕ → Fin n → ℝ := fun k ↦ P *ᵥ (zSeq k).x
  set ySeq : ℕ → Fin m → ℝ := fun k ↦ F.q₁ *ᵥ (zSeq k).y
  set sSeq : ℕ → Fin n → ℝ := fun k ↦ P *ᵥ (zSeq k).s
  have hz₀ : StrictlyFeasiblePoint F.r₁ b_r c_r z₀ := by
    simpa only [zSeq, pfmtrlpSeq_zero] using OneSidedNbhd.strictlyFeasible (hnbhd 0)
  have hpointwise : ∀ k : ℕ,
      (∀ j : Fin n, 0 < xSeq k j) ∧
      (∀ j : Fin n, 0 < sSeq k j) ∧
      Aᵀ *ᵥ ySeq k + sSeq k = c ∧
      (∀ x' : Fin n → ℝ,
        ‖WithLp.toLp 2 (A *ᵥ xSeq k - b)‖ ^ 2 ≤
          ‖WithLp.toLp 2 (A *ᵥ x' - b)‖ ^ 2) := by
    intro k
    have hz_k : StrictlyFeasiblePoint F.r₁ b_r c_r (zSeq k) :=
      OneSidedNbhd.strictlyFeasible (hnbhd k)
    have hx_pos : ∀ j : Fin n, 0 < xSeq k j := fun j ↦ by
      simpa only [xSeq, P, Matrix.permMatrix_mulVec, Function.comp_apply] using
        hz_k.x_pos (F.perm j)
    have hs_pos : ∀ j : Fin n, 0 < sSeq k j := fun j ↦ by
      simpa only [sSeq, P, Matrix.permMatrix_mulVec, Function.comp_apply] using
        hz_k.s_pos (F.perm j)
    have hdual : Aᵀ *ᵥ ySeq k + sSeq k = c := by
      calc
        Aᵀ *ᵥ ySeq k + sSeq k
            = (P * F.r₁ᵀ * F.q₁ᵀ) *ᵥ (F.q₁ *ᵥ (zSeq k).y) + P *ᵥ (zSeq k).s := by
              rw [F.transpose_factor_eq]
        _ = P *ᵥ (F.r₁ᵀ *ᵥ ((F.q₁ᵀ * F.q₁) *ᵥ (zSeq k).y)) + P *ᵥ (zSeq k).s := by
              simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = P *ᵥ (F.r₁ᵀ *ᵥ (zSeq k).y) + P *ᵥ (zSeq k).s := by
              rw [F.q₁_ortho, Matrix.one_mulVec]
        _ = P *ᵥ (F.r₁ᵀ *ᵥ (zSeq k).y + (zSeq k).s) := (Matrix.mulVec_add _ _ _).symm
        _ = P *ᵥ (Pᵀ *ᵥ c) := by rw [hz_k.dual_eq]
        _ = c := by
              rw [Matrix.mulVec_mulVec, permMatrix_mul_transpose_self, Matrix.one_mulVec]
    have hls : ∀ x' : Fin n → ℝ,
        ‖WithLp.toLp 2 (A *ᵥ xSeq k - b)‖ ^ 2 ≤
          ‖WithLp.toLp 2 (A *ᵥ x' - b)‖ ^ 2 :=
      (isLeastSquares_iff_exists_reduced_sol F b (xSeq k)).mpr
        ⟨(zSeq k).x, hz_k.primal_eq, rfl⟩
    exact ⟨hx_pos, hs_pos, hdual, hls⟩
  have hcomp_tend : Filter.Tendsto (fun k ↦ xSeq k ⬝ᵥ sSeq k) Filter.atTop (nhds 0) := by
    have hmu := tendsto_compMeasure_zero hγ hn F.r₁_fullRowRank b_r c_r hz₀ hdt hnbhd
    have hmul : Filter.Tendsto
        (fun k ↦ (n : ℝ) * Optimization.InteriorPoint.compMeasure (zSeq k).x (zSeq k).s)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hmu.const_mul (n : ℝ)
    refine hmul.congr fun k ↦ ?_
    rw [Optimization.InteriorPoint.compMeasure_def, Fintype.card_fin, ite_eq_right hn.ne',
      permMatrix_mulVec_dotProduct F.perm (zSeq k).x (zSeq k).s]
    field_simp
  have hvec_tend : Filter.Tendsto
      (fun k ↦ Optimization.InteriorPoint.vecNorm (fun j ↦ xSeq k j * sSeq k j))
      Filter.atTop (nhds 0) := by
    have hvec := tendsto_compVecNorm_zero hγ hn F.r₁_fullRowRank b_r c_r hz₀ hdt hnbhd
    refine hvec.congr fun k ↦ ?_
    exact (vecNorm_permMatrix_mulVec_mul F.perm (zSeq k).x (zSeq k).s).symm
  refine ⟨hpointwise, hcomp_tend, hvec_tend, fun hcons ↦ ?_⟩
  have hprim_eq : ∀ k : ℕ, A *ᵥ xSeq k = b := fun k ↦ by
    have hz_k : StrictlyFeasiblePoint F.r₁ b_r c_r (zSeq k) :=
      OneSidedNbhd.strictlyFeasible (hnbhd k)
    rw [mulVec_eq_iff_reduced_of_consistent F hcons (xSeq k)]
    dsimp only [xSeq, P]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      permMatrix_transpose_mul_self, Matrix.mul_one, hz_k.primal_eq]
  have hgap_tend : Filter.Tendsto (fun k ↦ c ⬝ᵥ xSeq k - b ⬝ᵥ ySeq k)
      Filter.atTop (nhds 0) := by
    refine hcomp_tend.congr fun k ↦ ?_
    have hdual : Aᵀ *ᵥ ySeq k + sSeq k = c := (hpointwise k).2.2.1
    have hprim : A *ᵥ xSeq k = b := hprim_eq k
    calc
      xSeq k ⬝ᵥ sSeq k
          = (Aᵀ *ᵥ ySeq k) ⬝ᵥ xSeq k + sSeq k ⬝ᵥ xSeq k - (Aᵀ *ᵥ ySeq k) ⬝ᵥ xSeq k := by
            rw [dotProduct_comm (xSeq k) (sSeq k)]
            ring
      _ = (Aᵀ *ᵥ ySeq k + sSeq k) ⬝ᵥ xSeq k - (ySeq k ᵥ* A) ⬝ᵥ xSeq k := by
            rw [add_dotProduct, Matrix.mulVec_transpose]
      _ = c ⬝ᵥ xSeq k - ySeq k ⬝ᵥ (A *ᵥ xSeq k) := by
            rw [hdual, Matrix.dotProduct_mulVec (ySeq k) A (xSeq k)]
      _ = c ⬝ᵥ xSeq k - b ⬝ᵥ ySeq k := by
            rw [hprim, dotProduct_comm (ySeq k) b]
  exact ⟨hprim_eq, hgap_tend⟩

private lemma rank_deficient_witness_step {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hrank : A.rank = 1) (F : QRColumnPivot A)
    (hr₁ : F.r₁ = Matrix.of fun i j ↦
      (![![5, 0]] : Matrix (Fin 1) (Fin 2) ℝ) (finCongr hrank i) j)
    (hb_r : F.q₁ᵀ *ᵥ (![71 / 25, 103 / 25] : Fin 2 → ℝ) = fun _ ↦ 5)
    (hc_r : (F.perm.permMatrix ℝ)ᵀ *ᵥ (![1, 1] : Fin 2 → ℝ) = ![1, 1])
    {u dt : ℝ} (hu : 0 < u) (hdt : 0 < dt) :
    let b_r := F.q₁ᵀ *ᵥ (![71 / 25, 103 / 25] : Fin 2 → ℝ)
    let c_r := (F.perm.permMatrix ℝ)ᵀ *ᵥ (![1, 1] : Fin 2 → ℝ)
    let z : PrimalDualPoint A.rank 2 :=
      ⟨![1, u], fun _ ↦ (1 - u) / 5, ![u, 1]⟩
    let μ := avgResidualMu F.r₁ b_r c_r z
    let σ := centeringSigma μ
    let α := dt / (1 + dt)
    let u' := (1 - (1 - σ) * α) * u
    0 < u' ∧
      z ∈ OneSidedNbhd F.r₁ b_r c_r (1 / 1000) ∧
      (pfmtrlpNext F.r₁ b_r c_r ⟨z, dt⟩).point =
        ⟨![1, u'], fun _ ↦ (1 - u') / 5, ![u', 1]⟩ := by
  dsimp only
  set b_r := F.q₁ᵀ *ᵥ (![71 / 25, 103 / 25] : Fin 2 → ℝ)
  set c_r := (F.perm.permMatrix ℝ)ᵀ *ᵥ (![1, 1] : Fin 2 → ℝ)
  set z : PrimalDualPoint A.rank 2 := ⟨![1, u], fun _ ↦ (1 - u) / 5, ![u, 1]⟩
  set e₁ : Fin A.rank ≃ Fin 1 := finCongr hrank
  have hxs : ∀ j : Fin 2, 0 < z.x j ∧ 0 < z.s j := by
    intro j
    fin_cases j <;> simp [z, hu]
  have hcomp_z : Optimization.InteriorPoint.compMeasure z.x z.s = u := by
    rw [Optimization.InteriorPoint.compMeasure_eq_div, Fintype.card_fin]
    simp only [dotProduct, Fin.sum_univ_two, z, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hz_nbhd : z ∈ OneSidedNbhd F.r₁ b_r c_r (1 / 1000) := by
    rw [mem_oneSidedNbhd_iff, strictlyFeasiblePoint_iff]
    refine ⟨⟨?_, ?_, fun j ↦ (hxs j).1, fun j ↦ (hxs j).2⟩, ?_⟩
    · rw [hb_r, hr₁]
      ext i
      have hi : i = e₁.symm 0 := e₁.injective (Subsingleton.elim _ _)
      subst hi
      simp [e₁, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [hc_r, hr₁]
      ext j
      fin_cases j
      · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [Fintype.sum_equiv e₁ _
          (fun k ↦ (![![5, 0]] : Matrix (Fin 1) (Fin 2) ℝ) k 0 * ((1 - u) / 5))
          (fun k ↦ by simp [e₁, z])]
        simp [z]
        ring
      · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [Fintype.sum_equiv e₁ _
          (fun k ↦ (![![5, 0]] : Matrix (Fin 1) (Fin 2) ℝ) k 1 * ((1 - u) / 5))
          (fun k ↦ by simp [e₁, z])]
        simp [z]
    · intro j
      rw [hcomp_z]
      fin_cases j <;> simp [z] <;> linarith
  have hsf : StrictlyFeasiblePoint F.r₁ b_r c_r z := OneSidedNbhd.strictlyFeasible hz_nbhd
  have hμ : avgResidualMu F.r₁ b_r c_r z = u := by
    rw [avgResidualMu_eq_compMeasure_of_strictlyFeasible hsf, hcomp_z]
  set σ := centeringSigma (avgResidualMu F.r₁ b_r c_r z)
  have hσ_pos : 0 < σ := centeringSigma_pos (hμ ▸ hu)
  have hσ_le : σ ≤ 0.05 := centeringSigma_le _
  set dzExact : PrimalDualPoint A.rank 2 :=
    ⟨![0, -(1 - σ) * u], fun _ ↦ (1 - σ) * u / 5, ![-(1 - σ) * u, 0]⟩
  have hstep : IsContinuationNewtonStep F.r₁ b_r c_r z σ (avgResidualMu F.r₁ b_r c_r z)
      dzExact := by
    rw [isContinuationNewtonStep_iff, hsf.primal_eq, hsf.dual_eq, sub_self, sub_self, neg_zero,
      hμ]
    refine ⟨?_, ?_, ?_⟩
    · rw [hr₁]
      ext i
      have hi : i = e₁.symm 0 := e₁.injective (Subsingleton.elim _ _)
      subst hi
      simp [e₁, dzExact, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [hr₁]
      ext j
      fin_cases j
      · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [Fintype.sum_equiv e₁ _
          (fun k ↦ (![![5, 0]] : Matrix (Fin 1) (Fin 2) ℝ) k 0 * ((1 - σ) * u / 5))
          (fun k ↦ by simp [e₁, dzExact])]
        simp [dzExact]
        ring
      · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [Fintype.sum_equiv e₁ _
          (fun k ↦ (![![5, 0]] : Matrix (Fin 1) (Fin 2) ℝ) k 1 * ((1 - σ) * u / 5))
          (fun k ↦ by simp [e₁, dzExact])]
        simp [dzExact]
    · ext j
      fin_cases j <;> simp [z, dzExact] <;> ring
  have hdz_eq : continuationNewtonDir F.r₁ b_r c_r z σ (avgResidualMu F.r₁ b_r c_r z) =
      dzExact :=
    (continuationNewtonDir_eq F.r₁_fullRowRank hxs hstep).symm
  set α := dt / (1 + dt)
  set u' := (1 - (1 - σ) * α) * u
  have hα_pos : 0 < α := div_pos hdt (by linarith)
  have hα_lt : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1σ_pos : 0 < 1 - σ := by linarith
  have h1σ_lt : 1 - σ < 1 := by linarith
  have h1σα_lt : (1 - σ) * α < 1 := by
    have h1 : (1 - σ) * α < 1 * 1 := mul_lt_mul' h1σ_lt.le hα_lt hα_pos.le zero_lt_one
    linarith
  have hu' : 0 < u' := mul_pos (sub_pos.mpr h1σα_lt) hu
  have htrial_eq : z + α • dzExact = ⟨![1, u'], fun _ ↦ (1 - u') / 5, ![u', 1]⟩ := by
    ext j
    · (fin_cases j <;> simp [z, dzExact, u']); ring
    · simp only [PrimalDualPoint.add_y, PrimalDualPoint.smul_y, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, z, dzExact, u']
      ring
    · (fin_cases j <;> simp [z, dzExact, u']); ring
  have hprod_zero : (fun j : Fin 2 ↦ dzExact.x j * dzExact.s j) = 0 := by
    ext j
    fin_cases j <;> simp [dzExact]
  have hF_ne : perturbedResidualNorm F.r₁ b_r c_r
      (σ * avgResidualMu F.r₁ b_r c_r z) z ≠ 0 := by
    intro h0
    have hsq0 : perturbedResidualNorm F.r₁ b_r c_r
        (σ * avgResidualMu F.r₁ b_r c_r z) z ^ 2 = 0 := by
      rw [h0, zero_pow two_ne_zero]
    rw [perturbedResidualNorm_sq] at hsq0
    have hterm_le : (z.x 0 * z.s 0 - σ * avgResidualMu F.r₁ b_r c_r z) ^ 2 ≤
        ∑ j : Fin 2, (z.x j * z.s j - σ * avgResidualMu F.r₁ b_r c_r z) ^ 2 :=
      Finset.single_le_sum
        (f := fun j : Fin 2 ↦ (z.x j * z.s j - σ * avgResidualMu F.r₁ b_r c_r z) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ 0)
    have hsum_nonneg : 0 ≤ (∑ i : Fin A.rank, (F.r₁ *ᵥ z.x - b_r) i ^ 2) +
        (∑ j : Fin 2, (F.r₁ᵀ *ᵥ z.y + z.s - c_r) j ^ 2) :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hterm0 : (z.x 0 * z.s 0 - σ * avgResidualMu F.r₁ b_r c_r z) ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    have hdiff0 : z.x 0 * z.s 0 - σ * avgResidualMu F.r₁ b_r c_r z = 0 :=
      sq_eq_zero_iff.mp hterm0
    rw [hμ] at hdiff0
    simp only [z, Matrix.cons_val_zero] at hdiff0
    have hpos_diff : 0 < (1 - σ) * u := mul_pos h1σ_pos hu
    linarith
  have hrho_eq : trustRegionRatio F.r₁ b_r c_r z dzExact dt = 1 := by
    have hbound := abs_trustRegionRatio_sub_one_le hstep hdt hF_ne
    rw [hprod_zero, Optimization.InteriorPoint.vecNorm_zero, zero_div, mul_zero] at hbound
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hbound)
  have htrialPos : (∀ j : Fin 2, 0 < (z + α • dzExact).x j) ∧
      ∀ j : Fin 2, 0 < (z + α • dzExact).s j := by
    rw [htrial_eq]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> simp [hu']
  refine ⟨hu', hz_nbhd, ?_⟩
  rw [pfmtrlpNext_def]
  dsimp only
  rw [hdz_eq]
  have hacc : trustRegionRatio F.r₁ b_r c_r z dzExact dt ≥ 1e-6 ∧
      (∀ j : Fin 2, 0 < (z + α • dzExact).x j) ∧
      ∀ j : Fin 2, 0 < (z + α • dzExact).s j := ⟨by rw [hrho_eq]; norm_num, htrialPos⟩
  rw [ite_eq_left hacc, htrial_eq]

/-- Unconditional joint intended-domain witness on a concrete `2 × 2` rank-1 inconsistent noisy
linear program `A = [[0, 3], [0, 4]]`, `b = [71 / 25, 103 / 25]`, `c = [1, 1]`, verifying
unconditionally that every PFMTRLP iterate stays in `OneSidedNbhd` and converges to the exact
global least-squares minimizer and dual-feasible solution. -/
theorem intended_domain_rankDeficient_noisy_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c : Fin 2 → ℝ) (F : QRColumnPivot A)
      (γ dt₀ : ℝ) (z₀ : PrimalDualPoint A.rank 2),
      A.rank = 1 ∧
      (¬ ∃ x₀ : Fin 2 → ℝ, A *ᵥ x₀ = b) ∧
      F.perm = Equiv.swap 0 1 ∧
      0 < γ ∧ γ < 1 ∧ 0 < dt₀ ∧
      (∀ k : ℕ,
        (pfmtrlpSeq F.r₁ (F.q₁ᵀ *ᵥ b) ((F.perm.permMatrix ℝ)ᵀ *ᵥ c) z₀ dt₀ k).point ∈
          OneSidedNbhd F.r₁ (F.q₁ᵀ *ᵥ b) ((F.perm.permMatrix ℝ)ᵀ *ᵥ c) γ) ∧
      (let P := F.perm.permMatrix ℝ
       let zSeq := fun k ↦
         (pfmtrlpSeq F.r₁ (F.q₁ᵀ *ᵥ b) (Pᵀ *ᵥ c) z₀ dt₀ k).point
       let xSeq := fun k ↦ P *ᵥ (zSeq k).x
       let ySeq := fun k ↦ F.q₁ *ᵥ (zSeq k).y
       let sSeq := fun k ↦ P *ᵥ (zSeq k).s
       (∀ k : ℕ,
         (∀ j : Fin 2, 0 < xSeq k j) ∧
         (∀ j : Fin 2, 0 < sSeq k j) ∧
         Aᵀ *ᵥ ySeq k + sSeq k = c ∧
         (∀ x' : Fin 2 → ℝ,
           ‖WithLp.toLp 2 (A *ᵥ xSeq k - b)‖ ^ 2 ≤
             ‖WithLp.toLp 2 (A *ᵥ x' - b)‖ ^ 2)) ∧
       Filter.Tendsto (fun k ↦ xSeq k ⬝ᵥ sSeq k) Filter.atTop (nhds 0) ∧
       Filter.Tendsto
         (fun k ↦ Optimization.InteriorPoint.vecNorm (fun j ↦ xSeq k j * sSeq k j))
         Filter.atTop (nhds 0)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3], ![0, 4]]
  let b : Fin 2 → ℝ := ![71 / 25, 103 / 25]
  let c : Fin 2 → ℝ := ![1, 1]
  have hrank : A.rank = 1 := by
    have hvec : A = Matrix.vecMulVec ![3, 4] ![0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.vecMulVec_apply]
    have hle : A.rank ≤ 1 := hvec ▸ Matrix.rank_vecMulVec_le _ _
    have hpos : 0 < A.rank := by
      by_contra h0
      have hrank0 : A.rank = 0 := by omega
      have hrange : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hrank0
      have hmem : A *ᵥ Pi.single 1 1 ∈ LinearMap.range A.mulVecLin := ⟨Pi.single 1 1, rfl⟩
      rw [hrange, Submodule.mem_bot] at hmem
      have h01 := congrFun hmem 0
      simp [A, Matrix.mulVec, dotProduct] at h01
    omega
  have hmrank : 2 - A.rank = 1 := by omega
  let e₁ : Fin A.rank ≃ Fin 1 := finCongr hrank
  let e₂ : Fin (2 - A.rank) ≃ Fin 1 := finCongr hmrank
  let q₁ : Matrix (Fin 2) (Fin A.rank) ℝ :=
    Matrix.of fun i j ↦ (![![3 / 5], ![4 / 5]] : Matrix (Fin 2) (Fin 1) ℝ) i (e₁ j)
  let q₂ : Matrix (Fin 2) (Fin (2 - A.rank)) ℝ :=
    Matrix.of fun i j ↦ (![![-(4 / 5)], ![3 / 5]] : Matrix (Fin 2) (Fin 1) ℝ) i (e₂ j)
  let perm : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let r₁ : Matrix (Fin A.rank) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ (![![5, 0]] : Matrix (Fin 1) (Fin 2) ℝ) (e₁ i) j
  have hq₁ : q₁ᵀ * q₁ = 1 := by
    ext i j
    have hij : i = j := e₁.injective (Subsingleton.elim _ _)
    subst hij
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two]
    simp [q₁]
    norm_num
  have hq₂ : q₂ᵀ * q₂ = 1 := by
    ext i j
    have hij : i = j := e₂.injective (Subsingleton.elim _ _)
    subst hij
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two]
    simp [q₂]
    norm_num
  have hq₁q₂ : q₁ᵀ * q₂ = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]
    simp [q₁, q₂]
    norm_num
  have hproj : q₁ * q₁ᵀ + q₂ * q₂ᵀ = 1 := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_equiv e₁ _ (fun k ↦ q₁ i (e₁.symm k) * q₁ j (e₁.symm k)) (fun k ↦ by simp),
      Fintype.sum_equiv e₂ _ (fun k ↦ q₂ i (e₂.symm k) * q₂ j (e₂.symm k)) (fun k ↦ by simp)]
    fin_cases i <;> fin_cases j <;> simp [q₁, q₂] <;> norm_num
  have hr₁_upper : ∀ (i : Fin A.rank) (j : Fin 2), (j : ℕ) < (i : ℕ) → r₁ i j = 0 := by
    intro i j hij
    have hi : (i : ℕ) = 0 := by omega
    omega
  have hr₁_full : r₁.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨![y (e₁.symm 0) / 5, 0], ?_⟩
    ext i
    have hi : i = e₁.symm 0 := e₁.injective (Subsingleton.elim _ _)
    subst hi
    simp [r₁, Matrix.mulVec, dotProduct]
    ring
  have hfac : A * perm.permMatrix ℝ = q₁ * r₁ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_equiv e₁ _ (fun k ↦ q₁ i (e₁.symm k) * r₁ (e₁.symm k) j) (fun k ↦ by simp)]
    fin_cases i <;> fin_cases j <;>
      simp [A, perm, q₁, r₁, Equiv.Perm.permMatrix, Equiv.swap_apply_def]
  let F : QRColumnPivot A :=
    ⟨q₁, q₂, perm, r₁, hq₁, hq₂, hq₁q₂, hproj, hr₁_upper, hr₁_full, hfac⟩
  have hincons : ¬ ∃ x₀ : Fin 2 → ℝ, A *ᵥ x₀ = b := by
    rintro ⟨x₀, hx₀⟩
    have h0 := congrFun hx₀ 0
    have h1 := congrFun hx₀ 1
    simp [A, b, Matrix.mulVec, dotProduct] at h0 h1
    linarith
  have hb_r : F.q₁ᵀ *ᵥ b = fun _ ↦ 5 := by
    ext i
    have hi : i = e₁.symm 0 := e₁.injective (Subsingleton.elim _ _)
    subst hi
    simp [F, q₁, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hc_r : (F.perm.permMatrix ℝ)ᵀ *ᵥ c = ![1, 1] := by
    ext j
    fin_cases j <;>
      simp [F, perm, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Equiv.Perm.permMatrix, Equiv.swap_apply_def]
  let γ : ℝ := 1 / 1000
  let dt₀ : ℝ := 9 / 10
  let z₀ : PrimalDualPoint A.rank 2 := ⟨![1, 1], fun _ ↦ 0, ![1, 1]⟩
  have hseq_form : ∀ k : ℕ, ∃ u : ℝ, 0 < u ∧
      (pfmtrlpSeq F.r₁ (F.q₁ᵀ *ᵥ b) ((F.perm.permMatrix ℝ)ᵀ *ᵥ c) z₀ dt₀ k).point =
        ⟨![1, u], fun _ ↦ (1 - u) / 5, ![u, 1]⟩ := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, zero_lt_one, ?_⟩
      rw [pfmtrlpSeq_zero]
      ext j
      · rfl
      · simp [z₀]
      · rfl
    | succ k ih =>
      obtain ⟨u, hu, hzk⟩ := ih
      have hdt_k : 0 < (pfmtrlpSeq F.r₁ (F.q₁ᵀ *ᵥ b)
          ((F.perm.permMatrix ℝ)ᵀ *ᵥ c) z₀ dt₀ k).dt :=
        pfmtrlpSeq_dt_pos _ _ _ _ (by norm_num) k
      have hstep := rank_deficient_witness_step hrank F rfl hb_r hc_r hu hdt_k
      refine ⟨_, hstep.1, ?_⟩
      rw [pfmtrlpSeq_succ]
      have hst_eq : pfmtrlpSeq F.r₁ (F.q₁ᵀ *ᵥ b) ((F.perm.permMatrix ℝ)ᵀ *ᵥ c) z₀ dt₀ k =
          ⟨⟨![1, u], fun _ ↦ (1 - u) / 5, ![u, 1]⟩,
            (pfmtrlpSeq F.r₁ (F.q₁ᵀ *ᵥ b) ((F.perm.permMatrix ℝ)ᵀ *ᵥ c) z₀ dt₀ k).dt⟩ :=
        PfmtrlpIterate.ext hzk rfl
      rw [hst_eq]
      exact hstep.2.2
  have hnbhd : ∀ k : ℕ,
      (pfmtrlpSeq F.r₁ (F.q₁ᵀ *ᵥ b) ((F.perm.permMatrix ℝ)ᵀ *ᵥ c) z₀ dt₀ k).point ∈
        OneSidedNbhd F.r₁ (F.q₁ᵀ *ᵥ b) ((F.perm.permMatrix ℝ)ᵀ *ᵥ c) γ := by
    intro k
    obtain ⟨u, hu, hzk⟩ := hseq_form k
    have hstep := rank_deficient_witness_step hrank F rfl hb_r hc_r hu zero_lt_one
    rw [hzk]
    exact hstep.2.1
  have hconv := rankDeficientNoisyLP_pfmtrlp_convergence F b c
    (by norm_num : (0 : ℝ) < γ) (by decide : 0 < 2) (by norm_num : (0 : ℝ) < dt₀) hnbhd
  exact ⟨A, b, c, F, γ, dt₀, z₀, hrank, hincons, rfl, by norm_num, by norm_num, by norm_num,
    hnbhd, hconv.1, hconv.2.1, hconv.2.2.1⟩

end RankDeficientNoisyConvergence

end Papers.arxiv_2006_07568
