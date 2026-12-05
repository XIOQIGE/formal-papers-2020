module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anushri Dixit, Mohamadreza Ahmadi, Joel W.
   Burdick, "Risk-Sensitive Motion Planning using Entropic Value-at-Risk", arXiv:2011.11211
   (v1), https://arxiv.org/abs/2011.11211. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Papers.arxiv_2011_11211.ConicReformulation
public import Papers.arxiv_2011_11211.MixedIntegerMPC

/-!
# Section VI Numerical Case Studies: 2D LTI Risk Sensitivity and 3D Quadcopter

Formalizes Section VI of Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick, *Risk-Sensitive
Motion Planning using Entropic Value-at-Risk*, ECC 2021 (`arXiv:2011.11211v1`):

1. **Subsection VI-A (`root.tex:775–826`)**: 2D LTI system `monteCarlo2DSystem`, input/initial
   boxes `monteCarloControlSet` and `monteCarloInitSet`, determinant expansion and open-loop Schur
   instability (`det_monteCarlo2D_A`, `one_lt_det_monteCarlo2D_A`,
   `not_isSchurStable_monteCarlo2D_A`), controllability (`isControllable_monteCarlo2DSystem`),
   strict EVaR conservatism over CVaR on binary priors (`finCVaR_lt_finEVaR_binaryPrior`,
   `finCVaR_binaryPrior_three_fourths_half`, `finCVaR_lt_finEVaR_monteCarlo_half`), and joint
   conic MPC non-vacuity (`monteCarlo_conflictPoint_cvar_lt_evar_and_isLeast`,
   `monteCarloMPCProblem_feasible_and_conicFeasible`).
2. **Subsection VI-B (`root.tex:828–884`)**: 12-state linearized quadcopter continuous-time and
   forward-Euler dynamics (`quadcopterPaperContRHS`, `quadcopterContRHS`, `quadcopterEulerSystem`,
   `quadcopterBenchmarkSystem`), 6-face `2 × 1 × 4` cuboid `quadcopterBoxObstacle`, `π / 2` yaw
   rotation `rotZPiDivTwo` in `SO(3)` (`rotZPiDivTwo_mem_specialOrthogonalGroup`), rotated
   `1 × 2 × 4` image (`movedObstacle_quadcopterBoxObstacle_eq`), and exact safe-set penetration
   distance (`safeSetDist_quadcopterMovedSafeSet_center`).

## Main declarations

* `Papers.arxiv_2011_11211.monteCarlo2DSystem`, `Papers.arxiv_2011_11211.monteCarloControlSet`
* `Papers.arxiv_2011_11211.det_monteCarlo2D_A`,
  `Papers.arxiv_2011_11211.not_isSchurStable_monteCarlo2D_A`,
  `Papers.arxiv_2011_11211.isControllable_monteCarlo2DSystem`
* `Papers.arxiv_2011_11211.finCVaR_lt_finEVaR_binaryPrior`,
  `Papers.arxiv_2011_11211.finCVaR_lt_finEVaR_monteCarlo_half`
* `Papers.arxiv_2011_11211.monteCarloScenarioDist`,
  `Papers.arxiv_2011_11211.monteCarloMPCProblem`,
  `Papers.arxiv_2011_11211.monteCarloMPCProblem_feasible_and_conicFeasible`
* `Papers.arxiv_2011_11211.quadcopterContRHS`, `Papers.arxiv_2011_11211.quadcopterEulerSystem`,
  `Papers.arxiv_2011_11211.quadcopterBenchmarkSystem`
* `Papers.arxiv_2011_11211.quadcopterBoxObstacle`, `Papers.arxiv_2011_11211.rotZPiDivTwo`,
  `Papers.arxiv_2011_11211.rotZPiDivTwo_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2011_11211.movedObstacle_quadcopterBoxObstacle_eq`,
  `Papers.arxiv_2011_11211.safeSetDist_quadcopterMovedSafeSet_center`

## Formalization Notes

* `root.tex` (`arXiv:2011.11211v1`), lines 771–885 (Table I, Figure 3, Figure 4).
* In `root.tex:832`, `\ddot{y} = g\theta` is printed in place of the roll-coupled equation
  `\ddot{y} = g\phi` of Hakobyan et al. 2019; both `quadcopterPaperContRHS` and
  `quadcopterContRHS` around hover thrust `u₁ = -m g` are formalized (see `README.md`).
-/

public section

namespace Papers.arxiv_2011_11211

open Filter Metric Matrix ProbabilityTheory PaperLib.ProbabilityTheory.RiskEnvelope Set
open scoped BigOperators Topology

/-! ### 2D LTI Monte-Carlo system, Schur instability, and Kalman controllability -/

/-- Two-dimensional discrete-time linear output system with state matrix
`[[1.0475, -0.0463], [0.0463, 0.9690]]`, input matrix `[[0.028], [-0.0195]]`, and `y = x`. -/
noncomputable def monteCarlo2DSystem : LinearOutputSystem 2 1 2 where
  A := Matrix.of ![![(10475 : ℝ) / 10000, -463 / 10000], ![463 / 10000, 9690 / 10000]]
  B := Matrix.of ![![(28 : ℝ) / 1000], ![-195 / 10000]]
  C := 1
  D := 0
/-- Definitional unfolding of `monteCarlo2DSystem`. -/
theorem monteCarlo2DSystem_def : monteCarlo2DSystem =
    { A := Matrix.of ![![(10475 : ℝ) / 10000, -463 / 10000], ![463 / 10000, 9690 / 10000]]
      B := Matrix.of ![![(28 : ℝ) / 1000], ![-195 / 10000]], C := 1, D := 0 } := by rfl

/-- Admissible scalar control constraint interval `[-100, 100]` in `Fin 1 → ℝ`. -/
def monteCarloControlSet : Set (Fin 1 → ℝ) := {u | -100 ≤ u 0 ∧ u 0 ≤ 100}
/-- Definitional unfolding of `monteCarloControlSet`. -/
theorem monteCarloControlSet_def :
    monteCarloControlSet = {u : Fin 1 → ℝ | -100 ≤ u 0 ∧ u 0 ≤ 100} := by rfl
@[simp, grind =] lemma mem_monteCarloControlSet_iff {u : Fin 1 → ℝ} :
    u ∈ monteCarloControlSet ↔ -100 ≤ u 0 ∧ u 0 ≤ 100 := by rfl

/-- Convexity of the box control constraint set `monteCarloControlSet`. -/
theorem convex_monteCarloControlSet : Convex ℝ monteCarloControlSet := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab; rw [mem_monteCarloControlSet_iff] at hu₁ hu₂ ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact ⟨by nlinarith, by nlinarith⟩

/-- Initial-state sampling box `[3.1, 4.1] × [0.5, 1.5]` in `Fin 2 → ℝ`. -/
def monteCarloInitSet : Set (Fin 2 → ℝ) :=
  {x | (31 : ℝ) / 10 ≤ x 0 ∧ x 0 ≤ 41 / 10 ∧ 1 / 2 ≤ x 1 ∧ x 1 ≤ 3 / 2}
/-- Definitional unfolding of `monteCarloInitSet`. -/
theorem monteCarloInitSet_def : monteCarloInitSet =
    {x : Fin 2 → ℝ | (31 : ℝ) / 10 ≤ x 0 ∧ x 0 ≤ 41 / 10 ∧ 1 / 2 ≤ x 1 ∧ x 1 ≤ 3 / 2} := by rfl
@[simp, grind =] lemma mem_monteCarloInitSet_iff {x : Fin 2 → ℝ} : x ∈ monteCarloInitSet ↔
    (31 : ℝ) / 10 ≤ x 0 ∧ x 0 ≤ 41 / 10 ∧ 1 / 2 ≤ x 1 ∧ x 1 ≤ 3 / 2 := by rfl

/-- Exact rational determinant `101717119 / 100000000` of `monteCarlo2DSystem.A`. -/
theorem det_monteCarlo2D_A : monteCarlo2DSystem.A.det = 101717119 / 100000000 := by
  rw [Matrix.det_fin_two]; norm_num [monteCarlo2DSystem_def]

/-- Strict determinant expansion `1 < monteCarlo2DSystem.A.det`. -/
theorem one_lt_det_monteCarlo2D_A : 1 < monteCarlo2DSystem.A.det := by
  rw [det_monteCarlo2D_A]; norm_num

/-- Open-loop discrete-time Schur instability of `monteCarlo2DSystem.A`. -/
theorem not_isSchurStable_monteCarlo2D_A : ¬ monteCarlo2DSystem.A.IsSchurStable := by
  intro hS; rw [Matrix.isSchurStable_iff] at hS
  have hent : ∀ i j : Fin 2, Tendsto (fun k : ℕ ↦ (monteCarlo2DSystem.A ^ k) i j) atTop (𝓝 0) :=
    fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hS i) j
  have hdet0 : Tendsto (fun k : ℕ ↦ (monteCarlo2DSystem.A ^ k).det) atTop (𝓝 0) := by
    simpa only [Matrix.det_fin_two, mul_zero, sub_zero] using
      ((hent 0 0).mul (hent 1 1)).sub ((hent 0 1).mul (hent 1 0))
  have hge1 : ∀ k : ℕ, 1 ≤ (monteCarlo2DSystem.A ^ k).det := fun k ↦ by
    rw [Matrix.det_pow]; exact one_le_pow₀ one_lt_det_monteCarlo2D_A.le
  linarith [ge_of_tendsto' hdet0 hge1]

/-- Full 2-step Kalman controllability of `(monteCarlo2DSystem.A, monteCarlo2DSystem.B)`. -/
theorem isControllable_monteCarlo2DSystem :
    Matrix.IsControllable monteCarlo2DSystem.A monteCarlo2DSystem.B := by
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Fintype.card_fin,
    Submodule.eq_top_iff']
  intro x
  let v₀ : Fin 2 → ℝ := (monteCarlo2DSystem.A ^ 0 * monteCarlo2DSystem.B) *ᵥ ![1]
  let v₁ : Fin 2 → ℝ := (monteCarlo2DSystem.A ^ 1 * monteCarlo2DSystem.B) *ᵥ ![1]
  have hv₀ := Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := monteCarlo2DSystem.A)
    (B := monteCarlo2DSystem.B) (by decide : 0 < 2) ![1]
  have hv₁ := Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := monteCarlo2DSystem.A)
    (B := monteCarlo2DSystem.B) (by decide : 1 < 2) ![1]
  have hv : v₀ 0 = 28 / 1000 ∧ v₀ 1 = -195 / 10000 ∧
      v₁ 0 = 3023285 / 100000000 ∧ v₁ 1 = -1759910 / 100000000 := by
    simp only [v₀, v₁, pow_zero, pow_one, Matrix.one_mul, monteCarlo2DSystem_def, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply]; norm_num
  rcases hv with ⟨hv00, hv01, hv10, hv11⟩
  let d : ℝ := v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0
  have hd : d ≠ 0 := by dsimp [d]; norm_num [hv00, hv01, hv10, hv11]
  let c₀ : ℝ := (x 0 * v₁ 1 - x 1 * v₁ 0) / d
  let c₁ : ℝ := (v₀ 0 * x 1 - v₀ 1 * x 0) / d
  have hx : x = c₀ • v₀ + c₁ • v₁ := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c₀, c₁] <;>
      field_simp [hd] <;> dsimp [d] <;> ring
  rw [hx]; exact add_mem (Submodule.smul_mem _ c₀ hv₀) (Submodule.smul_mem _ c₁ hv₁)

/-! ### Strict EVaR conservatism over CVaR on binary scenario distributions -/

/-- Whenever `finCVaR (binaryPrior p) α X` lies strictly below `max (X 0) (X 1)` for
`p, α ∈ (0, 1)`, `finEVaR (binaryPrior p) α X` strictly exceeds `finCVaR (binaryPrior p) α X`. -/
theorem finCVaR_lt_finEVaR_binaryPrior {p α : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {X : Fin 2 → ℝ}
    (hcvar : finCVaR (binaryPrior p) α X < max (X 0) (X 1)) :
    finCVaR (binaryPrior p) α X < finEVaR (binaryPrior p) α X := by
  let μ : Fin 2 → ℝ := binaryPrior p
  have hμ_prob : IsProbDist μ := isProbDist_binaryPrior hp.1.le hp.2.le
  have hμ_pos : ∀ j : Fin 2, 0 < μ j := fun j ↦ by
    fin_cases j <;> simp only [μ, Fin.zero_eta, Fin.mk_one, binaryPrior_zero, binaryPrior_one] <;>
      linarith [hp.1, hp.2]
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hexp_le : p * X 0 + (1 - p) * X 1 ≤ finCVaR μ α X := by
    simpa [μ, Fin.sum_univ_two] using (finVaR_le_finCVaR_le_finEVaR hμ_prob hμ_pos hα X).2.1
  have hX_ne : X 0 ≠ X 1 := fun heq ↦ by
    rw [heq, max_self] at hcvar; have hc : p * X 0 + (1 - p) * X 1 = X 1 := by rw [heq]; ring
    linarith
  obtain ⟨⟨q, hq_mem, hq_obj⟩, _⟩ :=
    isGreatest_sum_mul_ambiguitySet_cvarGenerator hμ_prob hμ_pos hα X
  rw [mem_ambiguitySet_cvarGenerator_iff hμ_pos hα] at hq_mem
  rcases hq_mem with ⟨hq_prob, hq_le⟩
  have hq_sum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq_prob.sum_eq_one
  have hq_val : q 0 * X 0 + q 1 * X 1 = finCVaR μ α X := by
    dsimp only at hq_obj; simpa [Fin.sum_univ_two] using hq_obj
  have hq0_pos : 0 < q 0 := (hq_prob.nonneg 0).eq_or_lt.resolve_left fun h0 ↦ by
    have hq1 : q 1 = 1 := by linarith
    have hval1 : q 0 * X 0 + q 1 * X 1 = X 1 := by rw [← h0, hq1]; ring
    rcases lt_or_gt_of_ne hX_ne with hlt | hgt
    · linarith [max_eq_right hlt.le]
    · nlinarith [hp.1]
  have hq1_pos : 0 < q 1 := (hq_prob.nonneg 1).eq_or_lt.resolve_left fun h0 ↦ by
    have hq0 : q 0 = 1 := by linarith
    have hval0 : q 0 * X 0 + q 1 * X 1 = X 0 := by rw [← h0, hq0]; ring
    rcases lt_or_gt_of_ne hX_ne with hlt | hgt
    · nlinarith [hp.2]
    · linarith [max_eq_left hgt.le]
  have hq_pos : ∀ j : Fin 2, 0 < q j := fun j ↦ by fin_cases j <;> [exact hq0_pos; exact hq1_pos]
  have hkl_le : ∀ j : Fin 2, klTerm (q j) (μ j) ≤ q j * (-Real.log (1 - α)) := fun j ↦ by
    rw [klTerm_of_pos (hq_pos j), ← Real.log_inv]
    have hrat : q j / μ j ≤ (1 - α)⁻¹ := by
      rw [div_le_iff₀ (hμ_pos j), ← div_eq_inv_mul]; exact hq_le j
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hq_pos j) (hμ_pos j)) hrat)
      (hq_pos j).le
  have hstrict_cap : q 0 < μ 0 / (1 - α) ∨ q 1 < μ 1 / (1 - α) := by
    by_contra! hboth
    have heq0 : q 0 = μ 0 / (1 - α) := le_antisymm (hq_le 0) hboth.1
    have heq1 : q 1 = μ 1 / (1 - α) := le_antisymm (hq_le 1) hboth.2
    have hcap : μ 0 / (1 - α) + μ 1 / (1 - α) = (1 - α)⁻¹ := by
      simp only [μ, binaryPrior_zero, binaryPrior_one]; ring
    linarith [(one_lt_inv₀ h1α).mpr (by linarith [hα.1])]
  have hkl_sum_lt : klTerm (q 0) (μ 0) + klTerm (q 1) (μ 1) < -Real.log (1 - α) := by
    have hst : ∀ j : Fin 2, q j < μ j / (1 - α) →
        klTerm (q j) (μ j) < q j * (-Real.log (1 - α)) := fun j hlt ↦ by
      rw [klTerm_of_pos (hq_pos j), ← Real.log_inv]
      have hrat : q j / μ j < (1 - α)⁻¹ := by
        rw [div_lt_iff₀ (hμ_pos j), ← div_eq_inv_mul]; exact hlt
      exact mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos (hq_pos j) (hμ_pos j)) hrat) (hq_pos j)
    have hlin : q 0 * (-Real.log (1 - α)) + q 1 * (-Real.log (1 - α)) = -Real.log (1 - α) := by
      rw [← add_mul, hq_sum, one_mul]
    rcases hstrict_cap with h0 | h1
    · linarith [hst 0 h0, hkl_le 1]
    · linarith [hkl_le 0, hst 1 h1]
  let s : ℝ := if X 0 < X 1 then -1 else 1
  let g : ℝ → ℝ := fun δ ↦ (q 0 + δ * s) * Real.log ((q 0 + δ * s) / μ 0) +
    (q 1 - δ * s) * Real.log ((q 1 - δ * s) / μ 1)
  have hg0 : g 0 = klTerm (q 0) (μ 0) + klTerm (q 1) (μ 1) := by
    simp [g, klTerm_of_pos hq0_pos, klTerm_of_pos hq1_pos]
  have hg_cont : ContinuousAt g 0 := by
    have hf0 : ContinuousAt (fun δ : ℝ ↦ q 0 + δ * s) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have hf1 : ContinuousAt (fun δ : ℝ ↦ q 1 - δ * s) 0 :=
      continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
    have hl0 : ContinuousAt (fun δ : ℝ ↦ Real.log ((q 0 + δ * s) / μ 0)) 0 :=
      (Real.continuousAt_log (by simp [hq0_pos.ne', (hμ_pos 0).ne'])).comp (hf0.div_const (μ 0))
    have hl1 : ContinuousAt (fun δ : ℝ ↦ Real.log ((q 1 - δ * s) / μ 1)) 0 :=
      (Real.continuousAt_log (by simp [hq1_pos.ne', (hμ_pos 1).ne'])).comp (hf1.div_const (μ 1))
    exact (hf0.mul hl0).add (hf1.mul hl1)
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.continuousAt_iff.mp hg_cont (-Real.log (1 - α) - g 0) (by linarith)
  let δ : ℝ := min (r / 2) (min (q 0) (q 1) / 2)
  have hq_min : 0 < min (q 0) (q 1) := lt_min hq0_pos hq1_pos
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos hq_min)
  have hδ_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hδ_q0 : δ < q 0 :=
    (min_le_right _ _).trans_lt ((half_lt_self hq_min).trans_le (min_le_left _ _))
  have hδ_q1 : δ < q 1 :=
    (min_le_right _ _).trans_lt ((half_lt_self hq_min).trans_le (min_le_right _ _))
  have hs_abs : |δ * s| = δ := by dsimp [s]; split_ifs <;> simp [abs_of_pos hδ_pos]
  have hq'0_pos : 0 < q 0 + δ * s := by linarith [neg_abs_le (δ * s), hs_abs]
  have hq'1_pos : 0 < q 1 - δ * s := by linarith [le_abs_self (δ * s), hs_abs]
  have hgδ_lt : g δ < -Real.log (1 - α) := by
    have hdist : dist δ 0 < r := by simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_r
    have hb := hr_ball hdist; rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).2]
  let q' : Fin 2 → ℝ := fun j ↦ if j = 0 then q 0 + δ * s else q 1 - δ * s
  have hq'_prob : IsProbDist q' := ⟨fun j ↦ by fin_cases j <;> simp [q', hq'0_pos.le, hq'1_pos.le],
    by simp only [Fin.sum_univ_two, q', ↓reduceIte, one_ne_zero]; linarith⟩
  have hq'_mem : q' ∈ klConeEnvelope μ α := by
    rw [klConeEnvelope_eq_ambiguitySet hμ_pos α, mem_ambiguitySet_evarGenerator_iff]
    refine ⟨hq'_prob, ?_⟩
    have hkl_q' : ∑ j : Fin 2, klTerm (q' j) (μ j) = g δ := by
      simp [Fin.sum_univ_two, q', g, klTerm_of_pos hq'0_pos, klTerm_of_pos hq'1_pos]
    linarith
  have hle_evar : ∑ j : Fin 2, q' j * X j ≤ finEVaR μ α X :=
    (isGreatest_klConeEnvelope_finEVaR hμ_prob hμ_pos hα X).2 ⟨q', hq'_mem, rfl⟩
  have hexp_q' : ∑ j : Fin 2, q' j * X j = (q 0 * X 0 + q 1 * X 1) + δ * (s * (X 0 - X 1)) := by
    simp only [Fin.sum_univ_two, q', ↓reduceIte, one_ne_zero]; ring
  have hsX_pos : 0 < s * (X 0 - X 1) := by
    dsimp [s]; split_ifs with hlt
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hlt) hX_ne.symm]
  linarith [mul_pos hδ_pos hsX_pos]

/-- Closed-form CVaR formula `(X 0 + X 1) / 2` under `binaryPrior (3 / 4)` at confidence `α = 1 / 2`
whenever `X 0 ≤ X 1`. -/
theorem finCVaR_binaryPrior_three_fourths_half {X : Fin 2 → ℝ} (hX : X 0 ≤ X 1) :
    finCVaR (binaryPrior (3 / 4)) (1 / 2) X = (X 0 + X 1) / 2 := by
  have hp_prob : IsProbDist (binaryPrior (3 / 4)) :=
    isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hp_pos : ∀ j : Fin 2, 0 < binaryPrior (3 / 4) j := fun j ↦ by
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, binaryPrior_zero, binaryPrior_one] <;>
      norm_num
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨⟨q, hq, hq_eq⟩, hmax⟩ :=
    isGreatest_sum_mul_ambiguitySet_cvarGenerator hp_prob hp_pos hα X
  refine le_antisymm ?_ ?_
  · dsimp only at hq_eq; rw [← hq_eq, Fin.sum_univ_two]
    rw [mem_ambiguitySet_cvarGenerator_iff hp_pos hα] at hq
    have hq0 : q 0 = 1 - q 1 := by
      have hs : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.1.sum_eq_one
      linarith
    have h1 : q 1 ≤ 1 / 2 := by have h := hq.2 1; rw [binaryPrior_one] at h; norm_num at h; exact h
    rw [hq0]; linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hX)]
  · have hunif : binaryPrior (1 / 2) ∈
        ambiguitySet (cvarGenerator (binaryPrior (3 / 4)) (1 / 2)) := by
      rw [mem_ambiguitySet_cvarGenerator_iff hp_pos hα]
      refine ⟨isProbDist_binaryPrior (by norm_num) (by norm_num), fun j ↦ ?_⟩
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, binaryPrior_zero, binaryPrior_one] <;>
        norm_num
    have hle := hmax ⟨binaryPrior (1 / 2), hunif, rfl⟩
    dsimp only at hle; rw [Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one] at hle
    norm_num at hle; linarith

/-- Strict separation `(X 0 + X 1) / 2 = finCVaR < finEVaR` under `binaryPrior (3 / 4)` at
confidence `α = 1 / 2` whenever `X 0 < X 1`. -/
theorem finCVaR_lt_finEVaR_monteCarlo_half {X : Fin 2 → ℝ} (hX : X 0 < X 1) :
    finCVaR (binaryPrior (3 / 4)) (1 / 2) X = (X 0 + X 1) / 2 ∧
      finCVaR (binaryPrior (3 / 4)) (1 / 2) X < finEVaR (binaryPrior (3 / 4)) (1 / 2) X := by
  have hcvar := finCVaR_binaryPrior_three_fourths_half hX.le
  refine ⟨hcvar, finCVaR_lt_finEVaR_binaryPrior (by constructor <;> norm_num)
    (by constructor <;> norm_num) ?_⟩
  rw [hcvar, max_eq_right hX.le]; linarith

/-! ### Two-location obstacle scenario distribution and conic MPC non-vacuity -/

/-- Two-location uncertain obstacle scenario distribution in `ℝ²` placing translations
`(-1, 9/2)` with probability `3/4` and `(5/2, 7/2)` with probability `1/4`. -/
noncomputable def monteCarloScenarioDist : ObstacleScenarioDist (Fin 2) 2 where
  rot := fun _ ↦ 1
  trans := fun j ↦ if j = 0 then WithLp.toLp 2 ![-1, 9 / 2] else WithLp.toLp 2 ![5 / 2, 7 / 2]
  pmf := binaryPrior (3 / 4)
  isProbDist_pmf := isProbDist_binaryPrior (by norm_num) (by norm_num)
/-- Definitional unfolding of `monteCarloScenarioDist`. -/
theorem monteCarloScenarioDist_def : monteCarloScenarioDist =
    { rot := fun _ ↦ 1
      trans := fun j ↦ if j = 0 then WithLp.toLp 2 ![-1, 9 / 2] else WithLp.toLp 2 ![5 / 2, 7 / 2]
      pmf := binaryPrior (3 / 4)
      isProbDist_pmf := isProbDist_binaryPrior (by norm_num) (by norm_num) } := by rfl

/-- Five benchmark confidence levels `(0.9, 0.7, 0.5, 0.3, 0.1)` in `(0, 1)`. -/
noncomputable def monteCarloAlphaLevels : Fin 5 → ℝ := ![9 / 10, 7 / 10, 1 / 2, 3 / 10, 1 / 10]
/-- Definitional unfolding of `monteCarloAlphaLevels`. -/
theorem monteCarloAlphaLevels_def :
    monteCarloAlphaLevels = ![9 / 10, 7 / 10, 1 / 2, 3 / 10, 1 / 10] := by rfl
/-- Every benchmark confidence level in `monteCarloAlphaLevels` belongs to `(0, 1)`. -/
theorem monteCarloAlphaLevels_mem_Ioo (i : Fin 5) :
    monteCarloAlphaLevels i ∈ Set.Ioo (0 : ℝ) 1 := by
  fin_cases i <;> (rw [monteCarloAlphaLevels_def]; constructor <;> norm_num)

/-- Benchmark EVaR risk tolerance `ε = 4 / 100`. -/
noncomputable def monteCarloEps : ℝ := 4 / 100
/-- Definitional unfolding of `monteCarloEps`. -/
theorem monteCarloEps_def : monteCarloEps = 4 / 100 := by rfl

/-- Four-face axis-aligned square obstacle `[-1/2, 1/2] × [-1/2, 1/2]` centered at `0 ∈ ℝ²`. -/
noncomputable def monteCarloRectObstacle : PolytopicObstacle 4 2 where
  center := 0
  normal := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]]
  offset := fun _ ↦ 1 / 2
/-- Definitional unfolding of `monteCarloRectObstacle`. -/
theorem monteCarloRectObstacle_def : monteCarloRectObstacle =
    { center := 0, offset := fun _ ↦ 1 / 2
      normal := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
        WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]] } := by rfl

/-- All four face normals of `monteCarloRectObstacle` are unit vectors in `ℝ²`. -/
theorem norm_monteCarloRectObstacle_normal (i : Fin 4) :
    ‖monteCarloRectObstacle.normal i‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; fin_cases i <;> simp [monteCarloRectObstacle_def, Fin.sum_univ_two]

/-- All four face normals of `monteCarloRectObstacle` are nonzero. -/
theorem monteCarloRectObstacle_normal_ne_zero (i : Fin 4) :
    monteCarloRectObstacle.normal i ≠ 0 := by
  intro h0; have hn := norm_monteCarloRectObstacle_normal i; rw [h0, norm_zero] at hn
  norm_num at hn

/-- Complete receding-horizon EVaR motion-planning instance on `monteCarlo2DSystem` with horizon
`K = 2`, confidence `α = 1 / 2`, risk tolerance `ε = 4 / 100`, and 4-face rectangular obstacle. -/
noncomputable def monteCarloMPCProblem : MPCProblem1 2 1 2 Unit (Fin 2) (fun _ ↦ 4) where
  sys := monteCarlo2DSystem
  obstacle := fun _ ↦ monteCarloRectObstacle
  scen := fun _ _ ↦ monteCarloScenarioDist
  stateSet := Set.univ
  controlSet := monteCarloControlSet
  terminalSet := {x | 3 ≤ x 0}
  stageCost := fun x u ↦ x 0 ^ 2 + x 1 ^ 2 + u 0 ^ 2
  horizon := 2
  alpha := 1 / 2
  eps := fun _ ↦ monteCarloEps
/-- Definitional unfolding of `monteCarloMPCProblem`. -/
theorem monteCarloMPCProblem_def : monteCarloMPCProblem =
    { sys := monteCarlo2DSystem, obstacle := fun _ ↦ monteCarloRectObstacle
      scen := fun _ _ ↦ monteCarloScenarioDist, stateSet := Set.univ
      controlSet := monteCarloControlSet, terminalSet := {x | 3 ≤ x 0}
      stageCost := fun x u ↦ x 0 ^ 2 + x 1 ^ 2 + u 0 ^ 2
      horizon := 2, alpha := 1 / 2, eps := fun _ ↦ monteCarloEps } := by rfl

private lemma toEuclideanLin_one_transpose {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (1 : Matrix.orthogonalGroup (Fin n) ℝ).1ᵀ v = v := by
  change Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ v = v; simp [Matrix.toEuclideanLin]

/-- At the second obstacle center `y = (5/2, 7/2)`, the scenario safe-set distances equal `(0, 1/2)`
and satisfy `1 / 4 = finCVaR < finEVaR` together with exact conic dual-ray attainment. -/
theorem monteCarlo_conflictPoint_cvar_lt_evar_and_isLeast :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 2, 7 / 2]
    let d : Fin 2 → ℝ := fun j ↦ safeSetDist y
      (monteCarloRectObstacle.movedSafeSet (monteCarloScenarioDist.rot j)
        (monteCarloScenarioDist.trans j))
    d 0 = 0 ∧ d 1 = 1 / 2 ∧ finCVaR monteCarloScenarioDist.pmf (1 / 2) d = 1 / 4 ∧
      1 / 4 < finEVaR monteCarloScenarioDist.pmf (1 / 2) d ∧
      IsLeast {v : ℝ | ∃ (cert : EvarDualCert (Fin 2)) (h : Fin 2 → ℝ),
        EvarObstacleCertFeasible monteCarloRectObstacle monteCarloScenarioDist y cert h ∧
          v = cert.obj monteCarloScenarioDist.pmf (1 / 2)}
        (finEVaR monteCarloScenarioDist.pmf (1 / 2) d) := by
  intro y d
  have hp_pos : ∀ j : Fin 2, 0 < monteCarloScenarioDist.pmf j := fun j ↦ by
    fin_cases j <;>
      simp only [monteCarloScenarioDist_def, Fin.zero_eta, Fin.mk_one, binaryPrior_zero,
        binaryPrior_one] <;> norm_num
  have hd0 : d 0 = 0 := by
    dsimp [d]
    rw [monteCarloRectObstacle.safeSetDist_movedSafeSet_eq_inf' (by decide)
      monteCarloRectObstacle_normal_ne_zero]
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 4))).trans ?_)
      (Finset.le_inf' _ _ fun _ _ ↦ le_max_left 0 _)
    rw [norm_monteCarloRectObstacle_normal 0]
    simp only [rigidMoveInv_apply, monteCarloScenarioDist_def, monteCarloRectObstacle_def, y,
      ↓reduceIte, toEuclideanLin_one_transpose, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, sub_zero, add_zero]; norm_num
  have hd1 : d 1 = 1 / 2 := by
    dsimp [d]
    rw [monteCarloRectObstacle.safeSetDist_movedSafeSet_eq_inf' (by decide)
      monteCarloRectObstacle_normal_ne_zero]
    have hzero : rigidMoveInv (monteCarloScenarioDist.rot 1) monteCarloRectObstacle.center
        (monteCarloScenarioDist.trans 1) y = 0 := by
      simp [rigidMoveInv_apply, monteCarloScenarioDist_def, monteCarloRectObstacle_def, y]
    rw [hzero]
    have hconst : ∀ i : Fin 4, max 0
        ((monteCarloRectObstacle.offset i - inner ℝ (monteCarloRectObstacle.normal i) 0) /
          ‖monteCarloRectObstacle.normal i‖) = 1 / 2 := fun i ↦ by
      rw [inner_zero_right, sub_zero, norm_monteCarloRectObstacle_normal i]
      norm_num [monteCarloRectObstacle_def]
    simp_rw [hconst]; simp
  have hd_lt : d 0 < d 1 := by rw [hd0, hd1]; norm_num
  have hsep := finCVaR_lt_finEVaR_monteCarlo_half hd_lt
  have hcvar : finCVaR monteCarloScenarioDist.pmf (1 / 2) d = 1 / 4 := by
    change finCVaR (binaryPrior (3 / 4)) (1 / 2) d = 1 / 4; rw [hsep.1, hd0, hd1]; norm_num
  have hevar : 1 / 4 < finEVaR monteCarloScenarioDist.pmf (1 / 2) d := by
    change 1 / 4 < finEVaR (binaryPrior (3 / 4)) (1 / 2) d; linarith [hsep.1, hsep.2, hd0, hd1]
  exact ⟨hd0, hd1, hcvar, hevar,
    isLeast_lemma1_evar_reformulation monteCarloRectObstacle monteCarloScenarioDist hp_pos
      (by constructor <;> norm_num) (by decide) monteCarloRectObstacle_normal_ne_zero y⟩

/-- Joint intended-domain non-vacuity of `monteCarloMPCProblem.Feasible` and
`monteCarloMPCProblem.ConicFeasible` from initial state `x₀ = (7/2, 1) ∈ monteCarloInitSet`. -/
theorem monteCarloMPCProblem_feasible_and_conicFeasible :
    let x₀ : Fin 2 → ℝ := ![7 / 2, 1]
    x₀ ∈ monteCarloInitSet ∧ monteCarloMPCProblem.Feasible 0 x₀ 0 ∧
      ∃ cert : MPC2Cert Unit (Fin 2), monteCarloMPCProblem.ConicFeasible 0 x₀ 0 cert := by
  intro x₀
  have hx₀ : x₀ ∈ monteCarloInitSet := by rw [mem_monteCarloInitSet_iff]; norm_num [x₀]
  have hp_pos : ∀ k < monteCarloMPCProblem.horizon, ∀ (l : Unit) (j : Fin 2),
      0 < (monteCarloMPCProblem.scen l (0 + k)).pmf j := fun _ _ _ j ↦ by
    fin_cases j <;>
      simp only [monteCarloMPCProblem_def, monteCarloScenarioDist_def, Fin.zero_eta, Fin.mk_one,
        binaryPrior_zero, binaryPrior_one] <;> norm_num
  have hα : monteCarloMPCProblem.alpha ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [monteCarloMPCProblem_def]; constructor <;> norm_num
  have hm : ∀ _ : Unit, 0 < 4 := fun _ ↦ by decide
  have hc : ∀ (l : Unit) (i : Fin 4), (monteCarloMPCProblem.obstacle l).normal i ≠ 0 :=
    fun _ i ↦ monteCarloRectObstacle_normal_ne_zero i
  have htraj1 : monteCarlo2DSystem.stateTraj x₀ 0 1 = ![72399 / 20000, 22621 / 20000] := by
    ext i; fin_cases i <;> simp [LinearOutputSystem.stateTraj_succ, monteCarlo2DSystem_def, x₀] <;>
      norm_num
  have htraj2_0 : 3 ≤ (monteCarlo2DSystem.stateTraj x₀ 0 2) 0 := by
    rw [LinearOutputSystem.stateTraj_succ, htraj1]; simp [monteCarlo2DSystem_def]; norm_num
  have hfeas : monteCarloMPCProblem.Feasible 0 x₀ 0 := by
    rw [monteCarloMPCProblem.feasible_iff]
    refine ⟨fun k hk ↦ ⟨trivial, ?_, fun _ ↦ ?_⟩, ?_⟩
    · simp [monteCarloMPCProblem_def, mem_monteCarloControlSet_iff]
    · have hk2 : k = 0 ∨ k = 1 := by simp [monteCarloMPCProblem_def] at hk; omega
      have hy_ge : 3 < (monteCarloMPCProblem.sys.outputTraj x₀ 0 k) 0 := by
        rcases hk2 with rfl | rfl
        · simp [monteCarloMPCProblem_def, LinearOutputSystem.outputTraj_apply,
            LinearOutputSystem.outputVec_apply, monteCarlo2DSystem_def, x₀]; norm_num
        · rw [monteCarloMPCProblem_def]; dsimp only
          rw [LinearOutputSystem.outputTraj_apply, htraj1]
          simp [LinearOutputSystem.outputVec_apply, monteCarlo2DSystem_def]; norm_num
      have hd_zero : monteCarloMPCProblem.scenarioSafeDist () (0 + k)
          (monteCarloMPCProblem.sys.outputTraj x₀ 0 k) = 0 := by
        ext j; rw [Pi.zero_apply, MPCProblem1.scenarioSafeDist_apply, safeSetDist_apply]
        refine le_antisymm ((Metric.infDist_le_dist_of_mem ?_).trans_eq (dist_self _))
          Metric.infDist_nonneg
        rw [PolytopicObstacle.mem_movedSafeSet_iff]; refine ⟨0, ?_⟩
        simp only [monteCarloMPCProblem_def, monteCarloRectObstacle_def, monteCarloScenarioDist_def,
          rigidMoveInv_apply, toEuclideanLin_one_transpose, sub_zero, add_zero,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero]
        fin_cases j <;> simp [monteCarloMPCProblem_def] at hy_ge ⊢ <;> linarith
      rw [hd_zero]
      have hev0 : finEVaR (monteCarloMPCProblem.scen () (0 + k)).pmf monteCarloMPCProblem.alpha
          (0 : Fin 2 → ℝ) ≤ 0 := by
        simpa [monteCarloMPCProblem_def] using (finVaR_le_finCVaR_le_finEVaR
          monteCarloScenarioDist.isProbDist_pmf (hp_pos k hk ()) (by constructor <;> norm_num)
          (0 : Fin 2 → ℝ)).2.2.2
      exact hev0.trans (by norm_num [monteCarloMPCProblem_def, monteCarloEps_def])
    · simpa [monteCarloMPCProblem_def] using htraj2_0
  exact ⟨hx₀, hfeas,
    (mpc1_feasible_iff_exists_conicFeasible monteCarloMPCProblem 0 hp_pos hα hm hc x₀ 0).mp hfeas⟩

/-! ### 12-state 3D linearized quadcopter dynamics and rotating `2 × 1 × 4` cuboid -/

/-- Literal 12-state continuous-time quadcopter vector field with states `(x, y, z, φ, θ, ψ_yaw)`
and their derivatives under `d²x/dt² = -g θ`, `d²y/dt² = g θ`, `d²z/dt² = -u₁ / m - g`. -/
noncomputable def quadcopterPaperContRHS (m I_xx I_yy I_zz g : ℝ) (x : Fin 12 → ℝ)
    (u : Fin 4 → ℝ) : Fin 12 → ℝ :=
  ![x 6, x 7, x 8, x 9, x 10, x 11,
    -g * x 4, g * x 4, -u 0 / m - g, u 1 / I_xx, u 2 / I_yy, u 3 / I_zz]
/-- Definitional unfolding of `quadcopterPaperContRHS`. -/
theorem quadcopterPaperContRHS_def (m I_xx I_yy I_zz g : ℝ) (x : Fin 12 → ℝ) (u : Fin 4 → ℝ) :
    quadcopterPaperContRHS m I_xx I_yy I_zz g x u = ![x 6, x 7, x 8, x 9, x 10, x 11,
      -g * x 4, g * x 4, -u 0 / m - g, u 1 / I_xx, u 2 / I_yy, u 3 / I_zz] := by rfl

/-- Under `quadcopterPaperContRHS`, the horizontal accelerations sum identically to zero. -/
theorem quadcopterPaperContRHS_xy_accel_sum_eq_zero (m I_xx I_yy I_zz g : ℝ) (x : Fin 12 → ℝ)
    (u : Fin 4 → ℝ) : quadcopterPaperContRHS m I_xx I_yy I_zz g x u 6 +
      quadcopterPaperContRHS m I_xx I_yy I_zz g x u 7 = 0 := by
  simp [quadcopterPaperContRHS_def]

/-- Roll-pitch coupled 12-state continuous-time linearized quadcopter vector field with
`d²x/dt² = -g θ`, `d²y/dt² = g φ`, `d²z/dt² = -u₁ / m - g`, and angular accelerations
`(u₂ / I_xx, u₃ / I_yy, u₄ / I_zz)`. -/
noncomputable def quadcopterContRHS (m I_xx I_yy I_zz g : ℝ) (x : Fin 12 → ℝ)
    (u : Fin 4 → ℝ) : Fin 12 → ℝ :=
  ![x 6, x 7, x 8, x 9, x 10, x 11,
    -g * x 4, g * x 3, -u 0 / m - g, u 1 / I_xx, u 2 / I_yy, u 3 / I_zz]
/-- Definitional unfolding of `quadcopterContRHS`. -/
theorem quadcopterContRHS_def (m I_xx I_yy I_zz g : ℝ) (x : Fin 12 → ℝ) (u : Fin 4 → ℝ) :
    quadcopterContRHS m I_xx I_yy I_zz g x u = ![x 6, x 7, x 8, x 9, x 10, x 11,
      -g * x 4, g * x 3, -u 0 / m - g, u 1 / I_xx, u 2 / I_yy, u 3 / I_zz] := by rfl

/-- Continuous-time `12 × 12` quadcopter drift matrix `A_c(g)`. -/
def quadcopterContA (g : ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of fun i j ↦
    if h : i.1 < 6 then (if j = ⟨i.1 + 6, by omega⟩ then 1 else 0)
    else if i = 6 then (if j = 4 then -g else 0)
    else if i = 7 then (if j = 3 then g else 0) else 0
/-- Definitional unfolding of `quadcopterContA`. -/
theorem quadcopterContA_def (g : ℝ) : quadcopterContA g = Matrix.of fun i j ↦
    if h : i.1 < 6 then (if j = ⟨i.1 + 6, by omega⟩ then 1 else 0)
    else if i = 6 then (if j = 4 then -g else 0)
    else if i = 7 then (if j = 3 then g else 0) else 0 := by rfl

/-- Continuous-time `12 × 4` quadcopter input matrix `B_c(m, I_xx, I_yy, I_zz)`. -/
noncomputable def quadcopterContB (m I_xx I_yy I_zz : ℝ) : Matrix (Fin 12) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 8 then (if j = 0 then -1 / m else 0)
    else if i = 9 then (if j = 1 then 1 / I_xx else 0)
    else if i = 10 then (if j = 2 then 1 / I_yy else 0)
    else if i = 11 then (if j = 3 then 1 / I_zz else 0) else 0
/-- Definitional unfolding of `quadcopterContB`. -/
theorem quadcopterContB_def (m I_xx I_yy I_zz : ℝ) : quadcopterContB m I_xx I_yy I_zz =
    Matrix.of fun i j ↦
      if i = 8 then (if j = 0 then -1 / m else 0)
      else if i = 9 then (if j = 1 then 1 / I_xx else 0)
      else if i = 10 then (if j = 2 then 1 / I_yy else 0)
      else if i = 11 then (if j = 3 then 1 / I_zz else 0) else 0 := by rfl

/-- Around hover thrust `u_hover = (-m g, 0, 0, 0)` for `m ≠ 0`, `quadcopterContRHS` equals the
linear state-space form `quadcopterContA g *ᵥ x + quadcopterContB m I_xx I_yy I_zz *ᵥ Δu`. -/
theorem quadcopterContRHS_hover_eq_mulVec {m : ℝ} (hm : m ≠ 0) (I_xx I_yy I_zz g : ℝ)
    (x : Fin 12 → ℝ) (Δu : Fin 4 → ℝ) :
    quadcopterContRHS m I_xx I_yy I_zz g x (Δu + ![-m * g, 0, 0, 0]) =
      quadcopterContA g *ᵥ x + quadcopterContB m I_xx I_yy I_zz *ᵥ Δu := by
  ext i
  rw [Pi.add_apply, Matrix.mulVec, Matrix.mulVec]
  have hAx (k : Fin 12) : quadcopterContA g k ⬝ᵥ x =
      if h : k.1 < 6 then x ⟨k.1 + 6, by omega⟩
      else if k = 6 then -g * x 4
      else if k = 7 then g * x 3 else 0 := by
    rw [dotProduct]
    split_ifs with hk6 hk6' hk7
    · rw [Finset.sum_eq_single ⟨k.1 + 6, by omega⟩]
      · simp [quadcopterContA_def, hk6]
      · intro j _ hne; simp [quadcopterContA_def, hk6, hne]
      · simp
    · subst hk6'
      rw [Finset.sum_eq_single 4]
      · simp [quadcopterContA_def]
      · intro j _ hne; simp [quadcopterContA_def, hne]
      · simp
    · subst hk7
      rw [Finset.sum_eq_single 3]
      · simp [quadcopterContA_def]
      · intro j _ hne; simp [quadcopterContA_def, hne]
      · simp
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [quadcopterContA_def, hk6, hk6', hk7]
  have hBu (k : Fin 12) : quadcopterContB m I_xx I_yy I_zz k ⬝ᵥ Δu =
      if k = 8 then -Δu 0 / m
      else if k = 9 then Δu 1 / I_xx
      else if k = 10 then Δu 2 / I_yy
      else if k = 11 then Δu 3 / I_zz else 0 := by
    rw [dotProduct]
    split_ifs with h8 h9 h10 h11
    · subst h8; rw [Finset.sum_eq_single 0]
      · simp [quadcopterContB_def, div_eq_inv_mul]
      · intro j _ hj; simp [quadcopterContB_def, hj]
      · simp
    · subst h9; rw [Finset.sum_eq_single 1]
      · simp [quadcopterContB_def, div_eq_inv_mul]
      · intro j _ hj; simp [quadcopterContB_def, hj]
      · simp
    · subst h10; rw [Finset.sum_eq_single 2]
      · simp [quadcopterContB_def, div_eq_inv_mul]
      · intro j _ hj; simp [quadcopterContB_def, hj]
      · simp
    · subst h11; rw [Finset.sum_eq_single 3]
      · simp [quadcopterContB_def, div_eq_inv_mul]
      · intro j _ hj; simp [quadcopterContB_def, hj]
      · simp
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [quadcopterContB_def, h8, h9, h10, h11]
  rw [hAx i, hBu i]
  fin_cases i
  · exact (add_zero (x 6)).symm
  · exact (add_zero (x 7)).symm
  · exact (add_zero (x 8)).symm
  · exact (add_zero (x 9)).symm
  · exact (add_zero (x 10)).symm
  · exact (add_zero (x 11)).symm
  · exact (add_zero (-g * x 4)).symm
  · exact (add_zero (g * x 3)).symm
  · change -(Δu 0 + -m * g) / m - g = 0 + -Δu 0 / m; field_simp [hm]; ring
  · change (Δu 1 + 0) / I_xx = 0 + Δu 1 / I_xx; ring
  · change (Δu 2 + 0) / I_yy = 0 + Δu 2 / I_yy; ring
  · change (Δu 3 + 0) / I_zz = 0 + Δu 3 / I_zz; ring

/-- Forward-Euler discretized 12-state, 4-input, 3-output linear quadcopter system with step size
`dt`, projecting position `(x, y, z) ∈ ℝ³`. -/
noncomputable def quadcopterEulerSystem (dt m I_xx I_yy I_zz g : ℝ) :
    LinearOutputSystem 12 4 3 where
  A := 1 + dt • quadcopterContA g
  B := dt • quadcopterContB m I_xx I_yy I_zz
  C := Matrix.of fun i j ↦ if j = ⟨i.1, by omega⟩ then 1 else 0
  D := 0
/-- Definitional unfolding of `quadcopterEulerSystem`. -/
theorem quadcopterEulerSystem_def (dt m I_xx I_yy I_zz g : ℝ) :
    quadcopterEulerSystem dt m I_xx I_yy I_zz g =
      { A := 1 + dt • quadcopterContA g, B := dt • quadcopterContB m I_xx I_yy I_zz
        C := Matrix.of fun i j ↦ if j = ⟨i.1, by omega⟩ then 1 else 0, D := 0 } := by rfl

/-- Benchmark forward-Euler 12-state quadcopter system instantiated at `m = 0.65`,
`I_xx = 0.0075`, `I_yy = 0.0075`, `I_zz = 0.0013`, and `g = 9.81`. -/
noncomputable def quadcopterBenchmarkSystem (dt : ℝ) : LinearOutputSystem 12 4 3 :=
  quadcopterEulerSystem dt (65 / 100) (75 / 10000) (75 / 10000) (13 / 10000) (981 / 100)
/-- Definitional unfolding of `quadcopterBenchmarkSystem`. -/
theorem quadcopterBenchmarkSystem_def (dt : ℝ) : quadcopterBenchmarkSystem dt =
    quadcopterEulerSystem dt (65 / 100) (75 / 10000) (75 / 10000) (13 / 10000) (981 / 100) := by
  rfl

/-- Output projection of `quadcopterEulerSystem` extracts the 3D position `(x₀, x₁, x₂) ∈ ℝ³`. -/
@[simp, grind =]
theorem quadcopterEulerSystem_outputVec (dt m I_xx I_yy I_zz g : ℝ) (x : Fin 12 → ℝ)
    (u : Fin 4 → ℝ) : (quadcopterEulerSystem dt m I_xx I_yy I_zz g).outputVec x u =
      WithLp.toLp 2 ![x 0, x 1, x 2] := by
  ext i; fin_cases i <;>
    simp [LinearOutputSystem.outputVec_apply, quadcopterEulerSystem_def, Matrix.mulVec, dotProduct,
      ite_mul]

/-- One-step discrete transition of `quadcopterEulerSystem` equals the forward-Euler step of
`quadcopterContRHS` around hover thrust `(-m g, 0, 0, 0)` when `m ≠ 0`. -/
theorem quadcopterEulerSystem_step_eq {m : ℝ} (hm : m ≠ 0) (dt I_xx I_yy I_zz g : ℝ)
    (x : Fin 12 → ℝ) (Δu : Fin 4 → ℝ) :
    (quadcopterEulerSystem dt m I_xx I_yy I_zz g).A *ᵥ x +
        (quadcopterEulerSystem dt m I_xx I_yy I_zz g).B *ᵥ Δu =
      x + dt • quadcopterContRHS m I_xx I_yy I_zz g x (Δu + ![-m * g, 0, 0, 0]) := by
  rw [quadcopterContRHS_hover_eq_mulVec hm, quadcopterEulerSystem_def]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, smul_add, add_assoc]

/-- Six-face `2 × 1 × 4` rectangular cuboid obstacle `[-1, 1] × [-1/2, 1/2] × [-2, 2]` in `ℝ³`. -/
noncomputable def quadcopterBoxObstacle : PolytopicObstacle 6 3 where
  center := 0
  normal := ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![-1, 0, 0],
    WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, -1, 0],
    WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![0, 0, -1]]
  offset := ![1, 1, 1 / 2, 1 / 2, 2, 2]
/-- Definitional unfolding of `quadcopterBoxObstacle`. -/
theorem quadcopterBoxObstacle_def : quadcopterBoxObstacle =
    { center := 0, offset := ![1, 1, 1 / 2, 1 / 2, 2, 2]
      normal := ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![-1, 0, 0],
        WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, -1, 0],
        WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![0, 0, -1]] } := by rfl

/-- All six face normals of `quadcopterBoxObstacle` have unit Euclidean norm. -/
theorem norm_quadcopterBoxObstacle_normal (i : Fin 6) : ‖quadcopterBoxObstacle.normal i‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; fin_cases i <;> simp [quadcopterBoxObstacle_def, Fin.sum_univ_three]

/-- All six face normals of `quadcopterBoxObstacle` are nonzero. -/
theorem quadcopterBoxObstacle_normal_ne_zero (i : Fin 6) : quadcopterBoxObstacle.normal i ≠ 0 := by
  intro h0; have hn := norm_quadcopterBoxObstacle_normal i; rw [h0, norm_zero] at hn; norm_num at hn

/-- Exact coordinate characterization `[-1, 1] × [-1/2, 1/2] × [-2, 2]` of
`quadcopterBoxObstacle.obstacleSet`. -/
theorem mem_quadcopterBoxObstacle_iff (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ quadcopterBoxObstacle.obstacleSet ↔
      y 0 ∈ Set.Icc (-1) 1 ∧ y 1 ∈ Set.Icc (-1 / 2) (1 / 2) ∧ y 2 ∈ Set.Icc (-2) 2 := by
  rw [PolytopicObstacle.mem_obstacleSet_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [IsEmpty.forall_iff, and_true, quadcopterBoxObstacle_def,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    Set.mem_Icc]
  norm_num
  exact ⟨fun ⟨h0, h1, h2, h3, h4, h5⟩ ↦ ⟨⟨by linarith, h0⟩, ⟨by linarith, h2⟩, ⟨by linarith, h4⟩⟩,
    fun ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ ↦
      ⟨h0b, by linarith, h1b, by linarith, h2b, by linarith⟩⟩

/-- Orthogonal `π / 2` yaw rotation matrix `[[0, -1, 0], [1, 0, 0], [0, 0, 1]]` in `O(3)`. -/
def rotZPiDivTwo : Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩
/-- Definitional matrix entries of `rotZPiDivTwo`. -/
theorem rotZPiDivTwo_val : rotZPiDivTwo.1 = Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] := by
  rfl

/-- Proper rotation membership `rotZPiDivTwo.1 ∈ SO(3)` (`det = 1`). -/
theorem rotZPiDivTwo_mem_specialOrthogonalGroup :
    rotZPiDivTwo.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨rotZPiDivTwo.2, by rw [rotZPiDivTwo_val, Matrix.det_fin_three]; norm_num⟩

/-- Cuboid translation vector `(0, 4, 1) ∈ ℝ³` (`4` m along `y` and `1` m along `z`). -/
noncomputable def quadcopterTranslation : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 4, 1]
/-- Definitional unfolding of `quadcopterTranslation`. -/
theorem quadcopterTranslation_def : quadcopterTranslation = WithLp.toLp 2 ![0, 4, 1] := by rfl

/-- Rotating the `2 × 1 × 4` cuboid `quadcopterBoxObstacle` by `rotZPiDivTwo` and translating by
`(0, 4, 1)` yields the `1 × 2 × 4` cuboid `[-1/2, 1/2] × [3, 5] × [-1, 3]`. -/
theorem movedObstacle_quadcopterBoxObstacle_eq :
    quadcopterBoxObstacle.movedObstacle rotZPiDivTwo quadcopterTranslation =
      {y : EuclideanSpace ℝ (Fin 3) |
        y 0 ∈ Set.Icc (-1 / 2) (1 / 2) ∧ y 1 ∈ Set.Icc 3 5 ∧ y 2 ∈ Set.Icc (-1) 3} := by
  ext y
  have hinv : rigidMoveInv rotZPiDivTwo quadcopterBoxObstacle.center quadcopterTranslation y =
      WithLp.toLp 2 ![y 1 - 4, -y 0, y 2 - 1] := by
    ext i; fin_cases i <;>
      simp [rigidMoveInv_apply, quadcopterBoxObstacle_def, quadcopterTranslation_def,
        rotZPiDivTwo_val, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hmem : y ∈ quadcopterBoxObstacle.movedObstacle rotZPiDivTwo quadcopterTranslation ↔
      rigidMoveInv rotZPiDivTwo quadcopterBoxObstacle.center quadcopterTranslation y ∈
        quadcopterBoxObstacle.obstacleSet := by
    rw [PolytopicObstacle.mem_movedObstacle_iff, PolytopicObstacle.mem_obstacleSet_iff]
  rw [hmem, hinv, mem_quadcopterBoxObstacle_iff]
  have e0 : (WithLp.toLp 2 ![y 1 - 4, -y 0, y 2 - 1] : EuclideanSpace ℝ (Fin 3)) 0 = y 1 - 4 := by
    rfl
  have e1 : (WithLp.toLp 2 ![y 1 - 4, -y 0, y 2 - 1] : EuclideanSpace ℝ (Fin 3)) 1 = -y 0 := by rfl
  have e2 : (WithLp.toLp 2 ![y 1 - 4, -y 0, y 2 - 1] : EuclideanSpace ℝ (Fin 3)) 2 = y 2 - 1 := by
    rfl
  rw [e0, e1, e2]; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  exact ⟨fun ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ ↦
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ ↦
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- At the center `quadcopterTranslation = (0, 4, 1)` of the rotated `1 × 2 × 4` cuboid, the
Euclidean distance to both the moved closed safe set and `(movedObstacle)ᶜ` equals `1 / 2`. -/
theorem safeSetDist_quadcopterMovedSafeSet_center :
    safeSetDist quadcopterTranslation
        (quadcopterBoxObstacle.movedSafeSet rotZPiDivTwo quadcopterTranslation) = 1 / 2 ∧
      safeSetDist quadcopterTranslation
        (quadcopterBoxObstacle.movedObstacle rotZPiDivTwo quadcopterTranslation)ᶜ = 1 / 2 := by
  have hclosed : safeSetDist quadcopterTranslation
      (quadcopterBoxObstacle.movedSafeSet rotZPiDivTwo quadcopterTranslation) = 1 / 2 := by
    rw [quadcopterBoxObstacle.safeSetDist_movedSafeSet_eq_inf' (by decide)
      quadcopterBoxObstacle_normal_ne_zero]
    have hzero : rigidMoveInv rotZPiDivTwo quadcopterBoxObstacle.center quadcopterTranslation
        quadcopterTranslation = 0 := by
      simp [rigidMoveInv_apply, quadcopterBoxObstacle_def]
    rw [hzero]
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (2 : Fin 6))).trans ?_)
      (Finset.le_inf' _ _ fun i _ ↦ ?_)
    · rw [inner_zero_right, sub_zero, norm_quadcopterBoxObstacle_normal 2]
      norm_num [quadcopterBoxObstacle_def]
    · rw [inner_zero_right, sub_zero, norm_quadcopterBoxObstacle_normal i]
      fin_cases i <;> norm_num [quadcopterBoxObstacle_def]
  exact ⟨hclosed, by
    rw [quadcopterBoxObstacle.safeSetDist_movedObstacle_compl_eq
      quadcopterBoxObstacle_normal_ne_zero, hclosed]⟩

end Papers.arxiv_2011_11211
