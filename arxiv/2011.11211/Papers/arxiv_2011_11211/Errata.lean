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

public import Papers.arxiv_2011_11211.ConicReformulation
public import Papers.arxiv_2011_11211.MixedIntegerMPC

/-!
# Compiled-Source Statement Discrepancy Counterexamples (`arXiv:2011.11211v1`)

Formalizes concrete counterexamples on canonical shared carriers under all standing and local
assumptions of Dixit, Ahmadi, and Burdick, *Risk-Sensitive Motion Planning using Entropic
Value-at-Risk*, ECC 2021 (`arXiv:2011.11211v1`), for all six compiled-source statement and sign
discrepancies (`root.tex:193, 289, 418-425, 443-457, 491-504, 515-542, 600-615, 630-635, 661,
695-704, 778-780`; see `README.md`, `## Formalization Notes`).

## Main declarations

* `Papers.arxiv_2011_11211.EvarDualCert.literalLnAlphaObj`,
  `Papers.arxiv_2011_11211.erratum_literal_ln_alpha_dual_ne_finEVaR`
* `Papers.arxiv_2011_11211.erratum_slater_negative_delta_not_mem_paperExpCone`
* `Papers.arxiv_2011_11211.erratum_scalar_h_eq_worstCase_gt_finEVaR`,
  `Papers.arxiv_2011_11211.erratum_unrotated_normal_disjunction_infeasible`,
  `Papers.arxiv_2011_11211.erratum_stage_unindexed_mpc2_strictly_stronger`
* `Papers.arxiv_2011_11211.LiteralTerminalState`,
  `Papers.arxiv_2011_11211.erratum_literal_terminalState_forces_shifted_point`
* `Papers.arxiv_2011_11211.erratum_fixed_bigM_not_recursively_feasible`,
  `Papers.arxiv_2011_11211.erratum_section6_matrix_zero_tail_unbounded`
* `Papers.arxiv_2011_11211.erratum_mean_not_le_finVaR`

## Formalization Notes

* `root.tex` (`arXiv:2011.11211v1`), Sections II, III, IV, and VI-A; documents statement and sign
  discrepancies repaired in `RiskPreliminaries`, `ConicReformulation`, and `MixedIntegerMPC` (see
  `README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2011_11211

open Metric Matrix ProbabilityTheory PaperLib.ProbabilityTheory.RiskEnvelope Set
open scoped BigOperators

/-! ### Shared 2D polytopic obstacle and two-scenario distribution carriers -/

/-- Axis-aligned 4-face square obstacle `[-r, r]² ⊂ ℝ²` centered at the origin. -/
noncomputable def boxObstacle2D (r : ℝ) : PolytopicObstacle 4 2 :=
  ⟨0, ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]], fun _ ↦ r⟩
/-- Definitional unfolding of `boxObstacle2D`. -/
theorem boxObstacle2D_def (r : ℝ) : boxObstacle2D r =
    ⟨0, ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
      WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]], fun _ ↦ r⟩ := by rfl

/-- Every face normal of `boxObstacle2D r` has unit Euclidean norm and is nonzero. -/
theorem boxObstacle2D_normal_norm_and_ne_zero (r : ℝ) (i : Fin 4) :
    ‖(boxObstacle2D r).normal i‖ = 1 ∧ (boxObstacle2D r).normal i ≠ 0 := by
  have hnorm : ‖(boxObstacle2D r).normal i‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> simp [boxObstacle2D_def, Fin.sum_univ_two, dotProduct]
  exact ⟨hnorm, fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm⟩

/-- Two-scenario 2D obstacle distribution with identity proper rotations, translations `(w₀, 0)`
and `(w₁, 0)`, and uniform positive PMF `(1/2, 1/2)`. -/
noncomputable def twoScenarioBoxDist (w₀ w₁ : ℝ) : ObstacleScenarioDist (Fin 2) 2 :=
  ⟨fun _ ↦ 1, ![WithLp.toLp 2 ![w₀, 0], WithLp.toLp 2 ![w₁, 0]], fun _ ↦ 1 / 2,
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩⟩
/-- Definitional unfolding of `twoScenarioBoxDist`. -/
theorem twoScenarioBoxDist_def (w₀ w₁ : ℝ) : twoScenarioBoxDist w₀ w₁ =
    ⟨fun _ ↦ 1, ![WithLp.toLp 2 ![w₀, 0], WithLp.toLp 2 ![w₁, 0]], fun _ ↦ 1 / 2,
      isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩⟩ := by rfl

/-- `twoScenarioBoxDist w₀ w₁` has positive scenario weights and proper `SO(2)` rotations. -/
theorem twoScenarioBoxDist_pos_and_so2 (w₀ w₁ : ℝ) (j : Fin 2) :
    0 < (twoScenarioBoxDist w₀ w₁).pmf j ∧
      ((twoScenarioBoxDist w₀ w₁).rot j).1 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨by simp [twoScenarioBoxDist_def], Submonoid.one_mem _⟩

private lemma safeSetDist_zero_boxObstacle2D_zero {r : ℝ} (hr : 0 ≤ r)
    (R : Matrix.orthogonalGroup (Fin 2) ℝ) :
    safeSetDist 0 ((boxObstacle2D r).movedSafeSet R 0) = r := by
  rw [(boxObstacle2D r).safeSetDist_movedSafeSet_eq_inf' (Nat.zero_lt_succ 3)
    (fun i ↦ (boxObstacle2D_normal_norm_and_ne_zero r i).2) R 0 0]
  have hinv : rigidMoveInv R (boxObstacle2D r).center 0 0 = 0 := by
    rw [rigidMoveInv_apply, boxObstacle2D_def]; simp
  have hterm : ∀ i : Fin 4, max 0 (((boxObstacle2D r).offset i -
      inner ℝ ((boxObstacle2D r).normal i) (rigidMoveInv R (boxObstacle2D r).center 0 0)) /
        ‖(boxObstacle2D r).normal i‖) = r := fun i ↦ by
    rw [hinv, inner_zero_right, (boxObstacle2D_normal_norm_and_ne_zero r i).1, sub_zero, div_one]
    exact max_eq_right hr
  simp [hterm]

private lemma safeSetDist_zero_boxObstacle2D_shift {r w₁ : ℝ} (hrw : r ≤ w₁) :
    safeSetDist 0 ((boxObstacle2D r).movedSafeSet 1 (WithLp.toLp 2 ![w₁, 0])) = 0 := by
  rw [safeSetDist_apply]
  refine Metric.infDist_zero_of_mem ((boxObstacle2D r).mem_movedSafeSet_iff 1 _ 0 |>.mpr ⟨1, ?_⟩)
  rw [rigidMoveInv_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [boxObstacle2D_def, Fin.sum_univ_two, dotProduct, hrw]

private lemma zero_vec2_eq : WithLp.toLp 2 ![(0 : ℝ), 0] = 0 := by
  ext i; fin_cases i <;> rfl

private lemma two_le_obj_of_feasible_two {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {d : EvarDualCert (Fin 2)} (hd : d.Feasible (fun _ ↦ 2)) :
    2 ≤ d.obj (fun _ ↦ 1 / 2) α := by
  have hp : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := (twoScenarioBoxDist 0 0).isProbDist_pmf
  have hlog : 0 ≤ -Real.log (1 - α) :=
    neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr hα.2.le) (by linarith [hα.1]))
  have hprim : EvarPrimalFeasible (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) α (fun _ ↦ 1 / 2) 0 :=
    evarPrimalFeasible_iff.mpr ⟨hp.nonneg, hp.sum_eq_one, by simpa using hlog, fun _ ↦
      expTriple_mem_paperExpCone_explicit_iff.mpr (Or.inl ⟨by norm_num, by simp⟩)⟩
  have hwd := evarPrimal_le_evarDualCert_obj hprim hd
  have hsum : (∑ _ : Fin 2, (2 : ℝ) * (1 / 2)) = 2 := by rw [Fin.sum_univ_two]; norm_num
  rw [hsum] at hwd; exact hwd

private lemma convexOn_sq_coord {n : ℕ} (r : Fin n) :
    ConvexOn ℝ Set.univ (fun v : Fin n → ℝ ↦ (v r) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hdiff : a * (x r) ^ 2 + b * (y r) ^ 2 - (a * x r + b * y r) ^ 2 =
      a * b * (x r - y r) ^ 2 := by
    calc a * (x r) ^ 2 + b * (y r) ^ 2 - (a * x r + b * y r) ^ 2
        = a * (a + b) * (x r) ^ 2 + b * (a + b) * (y r) ^ 2 - (a * x r + b * y r) ^ 2 := by
          rw [hab, mul_one, mul_one]
      _ = a * b * (x r - y r) ^ 2 := by ring
  nlinarith [sq_nonneg (x r - y r), mul_nonneg ha hb]

/-! ### Discrepancy 1: `-\ln \alpha` vs. `-\ln(1 - \alpha)` in the conic EVaR dual -/

/-- Literal conic dual objective `\eta - \beta \ln \alpha + \sum_{j \in J} p(j) s(j)` as printed
in Eqs. (12), (16), (17b), and (27b) (`root.tex:418, 491, 521, 661`). -/
noncomputable def EvarDualCert.literalLnAlphaObj {J : Type*} [Fintype J] (d : EvarDualCert J)
    (p : J → ℝ) (α : ℝ) : ℝ :=
  d.eta - d.beta * Real.log α + ∑ j, p j * d.s j
/-- Definitional unfolding of `EvarDualCert.literalLnAlphaObj`. -/
theorem EvarDualCert.literalLnAlphaObj_def {J : Type*} [Fintype J] (d : EvarDualCert J)
    (p : J → ℝ) (α : ℝ) :
    d.literalLnAlphaObj p α = d.eta - d.beta * Real.log α + ∑ j, p j * d.s j := by rfl
@[simp, grind =] lemma EvarDualCert.literalLnAlphaObj_apply {J : Type*} [Fintype J]
    (d : EvarDualCert J) (p : J → ℝ) (α : ℝ) :
    d.literalLnAlphaObj p α = d.eta - d.beta * Real.log α + ∑ j, p j * d.s j := by rfl

/-- Discrepancy 1 (`root.tex:193, 418, 453, 491, 521, 661`): on `[-1, 1]² ⊂ ℝ²` with uniform
positive PMF `p = (1/2, 1/2)`, translations `(0, 0)` and `(2, 0)`, query output `y = 0`, and
`α = 7 / 8 ∈ (0, 1)`, true `finEVaR` equals `1`, whereas a feasible conic dual-ray certificate
achieves `d.literalLnAlphaObj p (7 / 8) < 1`. -/
theorem erratum_literal_ln_alpha_dual_ne_finEVaR :
    let O : PolytopicObstacle 4 2 := boxObstacle2D 1
    let dist : ObstacleScenarioDist (Fin 2) 2 := twoScenarioBoxDist 0 2
    let y : EuclideanSpace ℝ (Fin 2) := 0
    let α : ℝ := 7 / 8
    let h : Fin 2 → ℝ := fun j ↦ safeSetDist y (O.movedSafeSet (dist.rot j) (dist.trans j))
    α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ j, 0 < dist.pmf j ∧ (dist.rot j).1 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
      (∀ i, O.normal i ≠ 0) ∧ finEVaR dist.pmf α h = 1 ∧
      ∃ d : EvarDualCert (Fin 2), d.Feasible h ∧ EvarObstacleCertFeasible O dist y d h ∧
        d.literalLnAlphaObj dist.pmf α < finEVaR dist.pmf α h := by
  intro O dist y α h
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := by simp [α]; norm_num
  have hp_pos : ∀ j : Fin 2, 0 < dist.pmf j := fun j ↦ (twoScenarioBoxDist_pos_and_so2 0 2 j).1
  have hc : ∀ i : Fin 4, O.normal i ≠ 0 := fun i ↦ (boxObstacle2D_normal_norm_and_ne_zero 1 i).2
  have hpmf : dist.pmf = fun _ ↦ 1 / 2 := rfl
  have hh_eq : h = ![1, 0] := by
    ext j; fin_cases j
    · simpa [h, O, dist, y, twoScenarioBoxDist_def, zero_vec2_eq] using
        safeSetDist_zero_boxObstacle2D_zero zero_le_one 1
    · simpa [h, O, dist, y, twoScenarioBoxDist_def] using
        safeSetDist_zero_boxObstacle2D_shift (by norm_num)
  have hevar : finEVaR dist.pmf α h = 1 := by
    refine le_antisymm ((finVaR_le_finCVaR_le_finEVaR dist.isProbDist_pmf hp_pos hα h).2.2.2.trans
      (by rw [hh_eq, Finset.sup'_le_iff]; intro j _; fin_cases j <;> norm_num)) ?_
    obtain ⟨_, hmax⟩ := isGreatest_klConeEnvelope_finEVaR dist.isProbDist_pmf hp_pos hα h
    let q : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
    have hq : q ∈ klConeEnvelope dist.pmf α := by
      rw [klConeEnvelope_eq_ambiguitySet hp_pos α, mem_ambiguitySet_evarGenerator_iff]
      refine ⟨isProbDist_ite_eq 0, ?_⟩
      rw [Fin.sum_univ_two, hpmf]
      have hq0 : klTerm (q 0) (1 / 2) = Real.log 2 := by
        dsimp [q]; rw [klTerm_of_pos zero_lt_one]; norm_num
      have hq1 : klTerm (q 1) (1 / 2) = 0 := klTerm_zero (1 / 2)
      rw [hq0, hq1, add_zero, show -Real.log (1 - α) = Real.log 8 by
        rw [show 1 - α = (8 : ℝ)⁻¹ by dsimp [α]; norm_num, Real.log_inv, neg_neg]]
      exact Real.log_le_log (by positivity) (by norm_num)
    exact (show ∑ j : Fin 2, q j * h j = 1 by rw [hh_eq, Fin.sum_univ_two]; simp [q]) ▸
      hmax ⟨q, hq, rfl⟩
  let Z : ℝ := (1 + Real.exp 1) / 2
  have hZ_pos : 0 < Z := by dsimp [Z]; positivity
  let η₀ : ℝ := Real.log Z - 1
  let d : EvarDualCert (Fin 2) :=
    ⟨η₀, 1, fun j ↦ Real.exp ((h j - η₀) - 1), fun j ↦ η₀ - h j, fun _ ↦ -1⟩
  have hd_feas : d.Feasible h := by
    rw [EvarDualCert.feasible_iff]
    refine ⟨zero_le_one, fun j ↦ by dsimp [d]; linarith, fun _ ↦ by dsimp [d]; norm_num,
      fun j ↦ expTriple_mem_paperDualExpCone_explicit_iff.mpr
        (Or.inl ⟨by dsimp [d]; norm_num, (Real.exp_pos _).le, ?_⟩)⟩
    dsimp [d]; rw [neg_neg, one_mul, show (η₀ - h j) / (-1) - 1 = (h j - η₀) - 1 by ring]
  have hray := fun j ↦ (O.safeSetDist_movedSafeSet_le_iff_exists_ray (Nat.zero_lt_succ 3) hc
    (dist.rot j) (dist.trans j) y (h j)).mpr le_rfl
  have hs_eq : ∀ j : Fin 2, d.s j = Real.exp (h j) / Z := fun j ↦ by
    dsimp [d, η₀]
    rw [show (h j - (Real.log Z - 1)) - 1 = h j - Real.log Z by ring,
      Real.exp_sub, Real.exp_log hZ_pos]
  have hsum_s : ∑ j : Fin 2, dist.pmf j * d.s j = 1 := by
    rw [Fin.sum_univ_two, hpmf, hs_eq 0, hs_eq 1, hh_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.exp_zero]
    rw [show (1 / 2) * (Real.exp 1 / Z) + (1 / 2) * (1 / Z) = Z / Z by dsimp [Z]; ring,
      div_self hZ_pos.ne']
  refine ⟨hα, twoScenarioBoxDist_pos_and_so2 0 2, hc, hevar, d, hd_feas,
    evarObstacleCertFeasible_iff.mpr ⟨hd_feas, fun j ↦ (hray j).1, fun j ↦ (hray j).2⟩, ?_⟩
  rw [hevar, EvarDualCert.literalLnAlphaObj_apply, hsum_s]; dsimp [d, η₀]
  rw [show Real.log Z - 1 - 1 * Real.log α + 1 = Real.log (Z / α) by
    rw [Real.log_div hZ_pos.ne' hα.1.ne']; ring, Real.log_lt_iff_lt_exp (div_pos hZ_pos hα.1)]
  dsimp [Z, α]; linarith [Real.add_one_le_exp 1]

/-! ### Discrepancy 2: Sign of `\delta(j)` in the Slater strict-feasibility witness -/

/-- Discrepancy 2 (`root.tex:503`): for every finite nonempty scenario set `J`, positive PMF `p`,
and strictly negative vector `δ < 0`, setting `q = p` yields `(p(j), q(j), -δ(j)) ∉ paperExpCone`
for all `j`, so `(p, δ)` is neither strictly feasible nor feasible for Eq. (15). -/
theorem erratum_slater_negative_delta_not_mem_paperExpCone {J : Type*} [Fintype J] [Nonempty J]
    {p : J → ℝ} (hp_pos : ∀ j, 0 < p j) {δ : J → ℝ} (hδ : ∀ j, δ j < 0) :
    (∀ j, ProperCone.expTriple (p j) (p j) (-δ j) ∉ paperExpCone) ∧
      (∀ j, ProperCone.expTriple (p j) (p j) (-δ j) ∉
        interior (paperExpCone : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      ∀ α : ℝ, ¬ EvarPrimalFeasible p α p δ := by
  have hnot_cone : ∀ j : J, ProperCone.expTriple (p j) (p j) (-δ j) ∉ paperExpCone := by
    intro j hmem
    rcases expTriple_mem_paperExpCone_explicit_iff.mp hmem with ⟨_, hle⟩ | ⟨_, hp0, _⟩
    · linarith [lt_mul_of_one_lt_right (hp_pos j)
        (Real.one_lt_exp_iff.mpr (div_pos (neg_pos.mpr (hδ j)) (hp_pos j)))]
    · linarith [hp_pos j]
  refine ⟨hnot_cone, fun j hint ↦ hnot_cone j (interior_subset hint), fun α hfeas ↦ ?_⟩
  obtain ⟨j₀⟩ := ‹Nonempty J›
  exact hnot_cone j₀ ((evarPrimalFeasible_iff.mp hfeas).2.2.2 j₀)

/-! ### Discrepancy 3: Scenario-unindexed `h`, unrotated normal, and stage-unindexed duals -/

private lemma finEVaR_two_zero_le_log :
    finEVaR (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4) ![2, 0] ≤
        Real.log (2 * (Real.exp 2 + 1) / 3) ∧
      finEVaR (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4) ![0, 2] ≤
        Real.log (2 * (Real.exp 2 + 1) / 3) ∧
      Real.log (2 * (Real.exp 2 + 1) / 3) < 2 := by
  have hα : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hp : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := (twoScenarioBoxDist 0 0).isProbDist_pmf
  have hp_pos : ∀ _ : Fin 2, 0 < (1 / 2 : ℝ) := fun _ ↦ by norm_num
  have hbound : ∀ X : Fin 2 → ℝ,
      ∑ j : Fin 2, (1 / 2 : ℝ) * Real.exp (X j * 1) = (Real.exp 2 + 1) / 2 →
      finEVaR (fun _ ↦ 1 / 2) (1 / 4) X ≤ Real.log (2 * (Real.exp 2 + 1) / 3) := fun X hsum ↦ by
    have hle : ((finEVaR (fun _ ↦ 1 / 2) (1 / 4) X : ℝ) : EReal) ≤
        (((1 : ℝ)⁻¹ * Real.log ((∑ j, (1 / 2 : ℝ) * Real.exp (X j * 1)) /
          (1 - 1 / 4)) : ℝ) : EReal) := by
      rw [finEVaR_eq_iInf_chernoff hp hp_pos hα X]
      exact iInf_le _ (⟨1, zero_lt_one⟩ : {z : ℝ // 0 < z})
    rw [EReal.coe_le_coe_iff, hsum] at hle
    exact hle.trans_eq (by rw [inv_one, one_mul, show (Real.exp 2 + 1) / 2 / (1 - 1 / 4) =
      2 * (Real.exp 2 + 1) / 3 by ring])
  exact ⟨hbound ![2, 0] (by rw [Fin.sum_univ_two]; simp; ring),
    hbound ![0, 2] (by rw [Fin.sum_univ_two]; simp; ring),
    by rw [Real.log_lt_iff_lt_exp (by positivity)]; linarith [Real.add_one_le_exp 2]⟩

/-- Discrepancy 3a (`root.tex:418-425, 443-445`): on `[-2, 2]² ⊂ ℝ²` with `p = (1/2, 1/2)`,
translations `(0, 0)` and `(2, 0)`, query output `y = 0`, and `α = 1 / 4 ∈ (0, 1)`, the scenario
safe-set distances are `![2, 0]` with `finEVaR p (1 / 4) ![2, 0] < 2`, whereas enforcing a single
scenario-unindexed scalar `h_scalar` forces every feasible dual objective to be at least `2`. -/
theorem erratum_scalar_h_eq_worstCase_gt_finEVaR :
    let O : PolytopicObstacle 4 2 := boxObstacle2D 2
    let dist : ObstacleScenarioDist (Fin 2) 2 := twoScenarioBoxDist 0 2
    let y : EuclideanSpace ℝ (Fin 2) := 0
    let α : ℝ := 1 / 4
    let hStar : Fin 2 → ℝ := fun j ↦ safeSetDist y (O.movedSafeSet (dist.rot j) (dist.trans j))
    α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ j, 0 < dist.pmf j ∧ (dist.rot j).1 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
      (∀ i, O.normal i ≠ 0) ∧ hStar = ![2, 0] ∧ finEVaR dist.pmf α ![2, 0] < 2 ∧
      ∀ (d : EvarDualCert (Fin 2)) (h_scalar : ℝ),
        EvarObstacleCertFeasible O dist y d (fun _ ↦ h_scalar) → 2 ≤ d.obj dist.pmf α := by
  intro O dist y α hStar
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := by simp [α]; norm_num
  have hc : ∀ i : Fin 4, O.normal i ≠ 0 := fun i ↦ (boxObstacle2D_normal_norm_and_ne_zero 2 i).2
  have hhStar : hStar = ![2, 0] := by
    ext j; fin_cases j
    · simpa [hStar, O, dist, y, twoScenarioBoxDist_def, zero_vec2_eq] using
        safeSetDist_zero_boxObstacle2D_zero (by norm_num : (0 : ℝ) ≤ 2) 1
    · simpa [hStar, O, dist, y, twoScenarioBoxDist_def] using
        safeSetDist_zero_boxObstacle2D_shift (le_rfl : (2 : ℝ) ≤ 2)
  refine ⟨hα, twoScenarioBoxDist_pos_and_so2 0 2, hc, hhStar,
    finEVaR_two_zero_le_log.1.trans_lt finEVaR_two_zero_le_log.2.2, fun d h_scalar hfeas ↦ ?_⟩
  rcases evarObstacleCertFeasible_iff.mp hfeas with ⟨hd, hh_nn, hray⟩
  have h2_le : 2 ≤ h_scalar := (show hStar 0 = 2 by rw [hhStar]; rfl) ▸
    (O.safeSetDist_movedSafeSet_le_iff_exists_ray (Nat.zero_lt_succ 3) hc
      (dist.rot 0) (dist.trans 0) y h_scalar).mp ⟨hh_nn 0, hray 0⟩
  exact two_le_obj_of_feasible_two hα (hd.of_le fun _ ↦ h2_le)

/-- Proper `180°` planar rotation `-1 ∈ SO(2)` viewed in `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
def rot180Orthogonal : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨-1, by rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_neg, Matrix.transpose_one,
    neg_mul_neg, mul_one]⟩
/-- Definitional unfolding of `rot180Orthogonal`. -/
theorem rot180Orthogonal_def : rot180Orthogonal.1 = (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Discrepancy 3b (`root.tex:601`): on `[-1, 1]² ⊂ ℝ²` (`center = 0, w = 0`) under the proper
`180°` rotation `R = -1 ∈ SO(2)` at `y = 0`, `safeSetDist 0 (O.movedSafeSet R 0) = 1`, yet the
literal unrotated ray expression in Eq. (20) equals `-h ≤ 0 < 1 = O.offset i` for every `h ≥ 0`
and every face `i : Fin 4`. -/
theorem erratum_unrotated_normal_disjunction_infeasible :
    let O : PolytopicObstacle 4 2 := boxObstacle2D 1
    let R : Matrix.orthogonalGroup (Fin 2) ℝ := rot180Orthogonal
    R.1 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧ (∀ i : Fin 4, O.normal i ≠ 0) ∧
      safeSetDist 0 (O.movedSafeSet R 0) = 1 ∧
      (∀ (h : ℝ) (i : Fin 4), inner ℝ (O.normal i)
        (rigidMoveInv R O.center 0 (0 + h • (‖O.normal i‖⁻¹ • O.normal i))) = -h) ∧
      ∀ h : ℝ, 0 ≤ h → ¬ ∃ i : Fin 4, O.offset i ≤ inner ℝ (O.normal i)
        (rigidMoveInv R O.center 0 (0 + h • (‖O.normal i‖⁻¹ • O.normal i))) := by
  intro O R
  have hSO : R.1 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨R.2, by
      rw [rot180Orthogonal_def, Matrix.det_neg, Fintype.card_fin, Matrix.det_one]; norm_num⟩
  have heval : ∀ (h : ℝ) (i : Fin 4), inner ℝ (O.normal i)
      (rigidMoveInv R O.center 0 (0 + h • (‖O.normal i‖⁻¹ • O.normal i))) = -h := fun h i ↦ by
    have hnorm1 : ‖O.normal i‖ = 1 := (boxObstacle2D_normal_norm_and_ne_zero 1 i).1
    have hinv_vec : rigidMoveInv R O.center 0 (0 + h • (‖O.normal i‖⁻¹ • O.normal i)) =
        -(h • O.normal i) := by
      rw [rigidMoveInv_apply, hnorm1, inv_one, one_smul, zero_add]
      ext k; simp [O, R, boxObstacle2D_def, rot180Orthogonal_def]
    rw [hinv_vec, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm1]
    ring
  refine ⟨hSO, fun i ↦ (boxObstacle2D_normal_norm_and_ne_zero 1 i).2,
    safeSetDist_zero_boxObstacle2D_zero zero_le_one R, heval, fun h hh ⟨i, hi⟩ ↦ ?_⟩
  rw [heval h i] at hi; linarith [show O.offset i = 1 from rfl]

/-- Two-stage (`K = 2`) `MPCProblem1` instance separating stage-indexed Eq. (17) from
stage-unindexed dual variables `(η_l, β_l, s_l, v_l, z_l)` (`root.tex:520-537`). -/
noncomputable def stageCoupledMPC1 : MPCProblem1 2 2 2 Unit (Fin 2) (fun _ ↦ 4) :=
  ⟨⟨1, 1, 1, 0⟩, fun _ ↦ boxObstacle2D 2,
    fun _ τ ↦ if τ = 0 then twoScenarioBoxDist 0 2 else twoScenarioBoxDist 2 0,
    Set.univ, Set.univ, {0}, fun _ v ↦ (v 0) ^ 2 + (v 1) ^ 2, 2, 1 / 4,
    fun _ ↦ Real.log (2 * (Real.exp 2 + 1) / 3)⟩
/-- Definitional unfolding of `stageCoupledMPC1`. -/
theorem stageCoupledMPC1_def : stageCoupledMPC1 =
    ⟨⟨1, 1, 1, 0⟩, fun _ ↦ boxObstacle2D 2,
      fun _ τ ↦ if τ = 0 then twoScenarioBoxDist 0 2 else twoScenarioBoxDist 2 0,
      Set.univ, Set.univ, {0}, fun _ v ↦ (v 0) ^ 2 + (v 1) ^ 2, 2, 1 / 4,
      fun _ ↦ Real.log (2 * (Real.exp 2 + 1) / 3)⟩ := by rfl

/-- `stageCoupledMPC1` satisfies all standing assumptions of Section III (Problem 1, Eq. (11)). -/
theorem stageCoupledMPC1_standing :
    stageCoupledMPC1.alpha ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ τ j, 0 < (stageCoupledMPC1.scen () τ).pmf j ∧
        ((stageCoupledMPC1.scen () τ).rot j).1 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
      (∀ i, (stageCoupledMPC1.obstacle ()).normal i ≠ 0) ∧
      Convex ℝ stageCoupledMPC1.stateSet ∧ Convex ℝ stageCoupledMPC1.controlSet ∧
      Convex ℝ stageCoupledMPC1.terminalSet ∧
      ∀ x, ConvexOn ℝ stageCoupledMPC1.controlSet (stageCoupledMPC1.stageCost x) ∧
        (∀ v, 0 ≤ stageCoupledMPC1.stageCost x v) ∧ stageCoupledMPC1.stageCost x 0 = 0 :=
  ⟨by simp [stageCoupledMPC1_def]; norm_num,
    fun τ j ↦ by
      simp only [stageCoupledMPC1_def]
      split_ifs <;> exact twoScenarioBoxDist_pos_and_so2 _ _ j,
    fun i ↦ (boxObstacle2D_normal_norm_and_ne_zero 2 i).2, convex_univ, convex_univ,
    convex_singleton _, fun _ ↦ ⟨(convexOn_sq_coord 0).add (convexOn_sq_coord 1),
      fun v ↦ add_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1)), by simp [stageCoupledMPC1_def]⟩⟩

/-- Discrepancy 3c (`root.tex:520-537`): on `stageCoupledMPC1` (`K = 2`) from `x₀ = 0` under
`u = 0`, `stageCoupledMPC1.Feasible 0 0 0` holds under all standing assumptions, yet no single
stage-independent `d : EvarDualCert (Fin 2)` satisfies `(∀ k < 2, d.Feasible (hStar k)) ∧
d.obj p α ≤ ε` (nor across any stage-indexed ray distances `h k`). -/
theorem erratum_stage_unindexed_mpc2_strictly_stronger :
    let prob := stageCoupledMPC1
    let hStar : ℕ → Fin 2 → ℝ := fun k ↦ prob.scenarioSafeDist () k (prob.sys.outputTraj 0 0 k)
    prob.Feasible 0 0 0 ∧
      (¬ ∃ d : EvarDualCert (Fin 2),
        (∀ k < prob.horizon, d.Feasible (hStar k)) ∧
          d.obj (prob.scen () 0).pmf prob.alpha ≤ prob.eps ()) ∧
      ¬ ∃ (d : EvarDualCert (Fin 2)) (h : ℕ → Fin 2 → ℝ),
        (∀ k < prob.horizon, EvarObstacleCertFeasible (prob.obstacle ()) (prob.scen () k)
          (prob.sys.outputTraj 0 0 k) d (h k)) ∧
          d.obj (prob.scen () 0).pmf prob.alpha ≤ prob.eps () := by
  intro prob hStar
  have hx_zero : ∀ k : ℕ, prob.sys.stateTraj 0 0 k = 0 := fun k ↦ by
    rw [prob.sys.stateTraj_def]
    exact Matrix.controlTrajectory_zero_init_zero_control _ _ k
  have hy_zero : ∀ k : ℕ, prob.sys.outputTraj 0 0 k = 0 := fun k ↦ by
    ext r; simp [hx_zero k]
  have hh0 : hStar 0 = ![2, 0] := by
    ext j; simp only [hStar, prob.scenarioSafeDist_apply, hy_zero 0]; fin_cases j
    · simpa [prob, stageCoupledMPC1_def, twoScenarioBoxDist_def, zero_vec2_eq] using
        safeSetDist_zero_boxObstacle2D_zero (by norm_num : (0 : ℝ) ≤ 2) 1
    · simpa [prob, stageCoupledMPC1_def, twoScenarioBoxDist_def] using
        safeSetDist_zero_boxObstacle2D_shift (le_rfl : (2 : ℝ) ≤ 2)
  have hh1 : hStar 1 = ![0, 2] := by
    ext j; simp only [hStar, prob.scenarioSafeDist_apply, hy_zero 1]; fin_cases j
    · simpa [prob, stageCoupledMPC1_def, twoScenarioBoxDist_def] using
        safeSetDist_zero_boxObstacle2D_shift (le_rfl : (2 : ℝ) ≤ 2)
    · simpa [prob, stageCoupledMPC1_def, twoScenarioBoxDist_def, zero_vec2_eq] using
        safeSetDist_zero_boxObstacle2D_zero (by norm_num : (0 : ℝ) ≤ 2) 1
  have hfeas : prob.Feasible 0 0 0 := by
    rw [prob.feasible_iff]
    refine ⟨fun k hk ↦ ⟨Set.mem_univ _, Set.mem_univ _, fun l ↦ ?_⟩,
      Set.mem_singleton_iff.mpr (hx_zero 2)⟩
    cases l
    have hk01 : k = 0 ∨ k = 1 := by simp [prob, stageCoupledMPC1_def] at hk; omega
    rcases hk01 with rfl | rfl
    · change finEVaR (fun _ ↦ 1 / 2) (1 / 4) (hStar 0) ≤ Real.log (2 * (Real.exp 2 + 1) / 3)
      rw [hh0]; exact finEVaR_two_zero_le_log.1
    · change finEVaR (fun _ ↦ 1 / 2) (1 / 4) (hStar 1) ≤ Real.log (2 * (Real.exp 2 + 1) / 3)
      rw [hh1]; exact finEVaR_two_zero_le_log.2.1
  have hno_single : ¬ ∃ d : EvarDualCert (Fin 2),
      (∀ k < prob.horizon, d.Feasible (hStar k)) ∧
        d.obj (prob.scen () 0).pmf prob.alpha ≤ prob.eps () := by
    rintro ⟨d, hd_all, hobj_le⟩
    have h0_lt : 0 < prob.horizon := by simp [prob, stageCoupledMPC1_def]
    have h1_lt : 1 < prob.horizon := by simp [prob, stageCoupledMPC1_def]
    have hd0 := (EvarDualCert.feasible_iff d _).mp (hd_all 0 h0_lt)
    have hd1 := (EvarDualCert.feasible_iff d _).mp (hd_all 1 h1_lt)
    have hd2 : d.Feasible (fun _ ↦ 2) := by
      rw [EvarDualCert.feasible_iff]
      refine ⟨hd0.1, fun j ↦ ?_, hd0.2.2⟩
      fin_cases j
      · have h0 := hd0.2.1 0; rw [hh0] at h0; simpa using h0
      · have h1 := hd1.2.1 1; rw [hh1] at h1; simpa using h1
    have h2_le := two_le_obj_of_feasible_two stageCoupledMPC1_standing.1 hd2
    linarith [show prob.eps () < 2 from finEVaR_two_zero_le_log.2.2,
      show d.obj (fun _ ↦ 1 / 2) prob.alpha = d.obj (prob.scen () 0).pmf prob.alpha from rfl]
  refine ⟨hfeas, hno_single, fun ⟨d, h, hcert_all, hobj_le⟩ ↦ hno_single ⟨d, fun k hk ↦ ?_,
    hobj_le⟩⟩
  rcases evarObstacleCertFeasible_iff.mp (hcert_all k hk) with ⟨hd_k, hh_nn, hray⟩
  refine hd_k.of_le fun j ↦ ?_
  dsimp only [hStar]; rw [prob.scenarioSafeDist_apply]
  exact ((prob.obstacle ()).safeSetDist_movedSafeSet_le_iff_exists_ray (Nat.zero_lt_succ 3)
    stageCoupledMPC1_standing.2.2.1 ((prob.scen () k).rot j) ((prob.scen () k).trans j)
    (prob.sys.outputTraj 0 0 k) (h k j)).mp ⟨hh_nn j, hray j⟩

/-! ### Discrepancy 4: Right-hand-side sign discrepancy in Eq. (23) -/

/-- Literal terminal state constraint pair as printed in Eq. (23)
(`root.tex:632-633`), with `-M * (1 - μ_k)` on the second inequality's right-hand side. -/
def LiteralTerminalState {nx : ℕ} (x_next x_des : Fin nx → ℝ) (M μ_k : ℝ) : Prop :=
  (∀ r : Fin nx, x_next r - x_des r ≤ M * (1 - μ_k)) ∧
    ∀ r : Fin nx, -(x_next r - x_des r) ≤ -M * (1 - μ_k)
/-- Definitional unfolding of `LiteralTerminalState`. -/
theorem literalTerminalState_def {nx : ℕ} (x_next x_des : Fin nx → ℝ) (M μ_k : ℝ) :
    LiteralTerminalState x_next x_des M μ_k =
      ((∀ r : Fin nx, x_next r - x_des r ≤ M * (1 - μ_k)) ∧
        ∀ r : Fin nx, -(x_next r - x_des r) ≤ -M * (1 - μ_k)) := by rfl
@[simp, grind =] lemma literalTerminalState_iff {nx : ℕ} {x_next x_des : Fin nx → ℝ} {M μ_k : ℝ} :
    LiteralTerminalState x_next x_des M μ_k ↔
      (∀ r : Fin nx, x_next r - x_des r ≤ M * (1 - μ_k)) ∧
        ∀ r : Fin nx, -(x_next r - x_des r) ≤ -M * (1 - μ_k) := by rfl

/-- Discrepancy 4 (`root.tex:633`): when `μ_k = 0`, `LiteralTerminalState x_next x_des M 0` holds
iff `x_next = x_des + M • 1` coordinatewise, excluding `x_next = x_des` whenever `0 < nx` and
`0 < M`. -/
theorem erratum_literal_terminalState_forces_shifted_point {nx : ℕ}
    (x_next x_des : Fin nx → ℝ) (M : ℝ) :
    (LiteralTerminalState x_next x_des M 0 ↔ ∀ r : Fin nx, x_next r = x_des r + M) ∧
      (0 < nx → 0 < M → ¬ LiteralTerminalState x_des x_des M 0) := by
  refine ⟨?_, fun hnx hM hdes ↦ ?_⟩
  · rw [literalTerminalState_iff, sub_zero, mul_one]
    exact ⟨fun ⟨h1, h2⟩ r ↦ by linarith [h1 r, h2 r],
      fun h ↦ ⟨fun r ↦ by linarith [h r], fun r ↦ by linarith [h r]⟩⟩
  · rw [literalTerminalState_iff, sub_zero, mul_one] at hdes; linarith [hdes.2 ⟨0, hnx⟩]

/-! ### Discrepancy 5: Fixed finite Big-M non-invariance on unstable dynamics -/

/-- Horizon-1 `TaskMPCProblem` with `A = diag(2, 1)`, `B = [0; 1]`, convex state/control sets,
convex quadratic control cost `r(u) = (u 0)^2`, and nonempty half-space obstacle `{y_0 ≤ 0}`. -/
noncomputable def unstableTaskMPC (M : ℝ) : TaskMPCProblem 2 1 2 Unit (Fin 2) (fun _ ↦ 1) :=
  ⟨⟨Matrix.diagonal ![2, 1], Matrix.of ![![0], ![1]], 1, 0⟩,
    fun _ ↦ ⟨0, fun _ ↦ WithLp.toLp 2 ![1, 0], fun _ ↦ 0⟩, fun _ _ ↦ twoScenarioBoxDist 0 0,
    Set.univ, Set.univ, fun v ↦ (v 0) ^ 2, 1, 1 / 2, fun _ ↦ 0, M⟩
/-- Definitional unfolding of `unstableTaskMPC`. -/
theorem unstableTaskMPC_def (M : ℝ) : unstableTaskMPC M =
    ⟨⟨Matrix.diagonal ![2, 1], Matrix.of ![![0], ![1]], 1, 0⟩,
      fun _ ↦ ⟨0, fun _ ↦ WithLp.toLp 2 ![1, 0], fun _ ↦ 0⟩, fun _ _ ↦ twoScenarioBoxDist 0 0,
      Set.univ, Set.univ, fun v ↦ (v 0) ^ 2, 1, 1 / 2, fun _ ↦ 0, M⟩ := by rfl

/-- `unstableTaskMPC M` satisfies all standing assumptions of Subsection IV-C (Eq. (27)). -/
theorem unstableTaskMPC_standing (M : ℝ) :
    (unstableTaskMPC M).alpha ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ τ j, 0 < ((unstableTaskMPC M).scen () τ).pmf j ∧
        (((unstableTaskMPC M).scen () τ).rot j).1 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
      (∀ i, ((unstableTaskMPC M).obstacle ()).normal i ≠ 0) ∧
      Convex ℝ (unstableTaskMPC M).stateSet ∧ Convex ℝ (unstableTaskMPC M).controlSet ∧
      ConvexOn ℝ (unstableTaskMPC M).controlSet (unstableTaskMPC M).controlCost ∧
      ((∀ v, 0 ≤ (unstableTaskMPC M).controlCost v) ∧ (unstableTaskMPC M).controlCost 0 = 0) :=
  ⟨by simp [unstableTaskMPC_def]; norm_num, fun _ ↦ twoScenarioBoxDist_pos_and_so2 0 0,
    fun _ h0 ↦ by
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
      norm_num [unstableTaskMPC_def] at h1,
    convex_univ, convex_univ, convexOn_sq_coord 0,
    ⟨fun v ↦ sq_nonneg (v 0), by simp [unstableTaskMPC_def]⟩⟩

private lemma unstableTaskMPC_stateTraj_coord0 (M : ℝ) (u : ℕ → Fin 1 → ℝ) (t : ℕ) :
    ((unstableTaskMPC M).sys.stateTraj ![1, 0] u t) 0 = (2 : ℝ) ^ t := by
  induction t with
  | zero => simp [unstableTaskMPC_def]
  | succ t ih =>
    rw [(unstableTaskMPC M).sys.stateTraj_succ, Pi.add_apply,
      show (unstableTaskMPC M).sys.A = Matrix.diagonal ![2, 1] from rfl,
      show (unstableTaskMPC M).sys.B = Matrix.of ![![(0 : ℝ)], ![1]] from rfl,
      Matrix.mulVec_diagonal, Matrix.cons_val_zero, ih]
    have hb : (Matrix.of ![![(0 : ℝ)], ![1]] *ᵥ u t) 0 = 0 := by simp [Matrix.mulVec, dotProduct]
    rw [hb]; ring

/-- Discrepancy 5a (`root.tex:695-704`): for every fixed `M > 0`, `unstableTaskMPC M` is
`BigMMPCFeasible` at `t = 0` from `(x₀ = ![1, 0], ψ₀ = 1)` to `(x_1 = ![2, 1], ψ_1 = 0)`, yet
along every closed-loop control sequence `u_cl` there exists a future step `t ≥ 1` at which
`BigMMPCFeasible` admits no solution certificate at all. -/
theorem erratum_fixed_bigM_not_recursively_feasible {M : ℝ} (hM : 0 < M) :
    let P := unstableTaskMPC M
    let x₀ : Fin 2 → ℝ := ![1, 0]
    let x_des : Fin 2 → ℝ := ![2, 1]
    (∃ c₀ : TaskMPCCert 1 Unit (Fin 2) (fun _ ↦ 1),
      P.BigMMPCFeasible 0 x₀ 1 x_des c₀ ∧
      P.sys.stateTraj x₀ c₀.u 1 = x_des ∧ psiTraj 1 c₀.μ 1 = 0) ∧
      ∀ u_cl : ℕ → Fin 1 → ℝ, ∃ t ≥ 1,
        ∀ (ψ_t : ℝ) (c : TaskMPCCert 1 Unit (Fin 2) (fun _ ↦ 1)),
          ¬ P.BigMMPCFeasible t (P.sys.stateTraj x₀ u_cl t) ψ_t x_des c := by
  intro P x₀ x_des
  let c₀ : TaskMPCCert 1 Unit (Fin 2) (fun _ ↦ 1) :=
    ⟨fun _ ↦ ![1], fun _ ↦ 1, fun _ _ ↦ ⟨0, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩,
      fun _ _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩
  have hx1_eq : P.sys.stateTraj x₀ c₀.u 1 = x_des := by
    rw [P.sys.stateTraj_succ, P.sys.stateTraj_zero]
    ext r; fin_cases r <;> simp [P, unstableTaskMPC_def, x₀, x_des, c₀, Matrix.mulVec, dotProduct]
  have hfeas₀ : P.BigMMPCFeasible 0 x₀ 1 x_des c₀ := by
    rw [P.bigMMPCFeasible_def]
    refine ⟨Optimization.isBinary_one, fun _ _ ↦ Optimization.isBinary_one, fun k hk ↦ ?_,
      by simp [P, unstableTaskMPC_def, c₀], fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk l ↦ ?_⟩
    · have hk01 : k = 0 ∨ k = 1 := by simp [P, unstableTaskMPC_def] at hk; omega
      rcases hk01 with rfl | rfl <;> simp [c₀]
    · obtain rfl : k = 0 := by simp [P, unstableTaskMPC_def] at hk; omega
      simpa [c₀] using (satisfiesTerminalBigM_one_iff _ _ P.bigM).mpr hx1_eq
    · obtain rfl : k = 0 := by simp [P, unstableTaskMPC_def] at hk; omega
      exact Or.inl ⟨Set.mem_univ _, Set.mem_univ _, psiTraj_zero 1 c₀.μ⟩
    · obtain rfl : k = 0 := by simp [P, unstableTaskMPC_def] at hk; omega
      cases l; rw [P.stageBigMConic_def]
      simp only [psiTraj_zero, sub_self, mul_zero, add_zero, c₀, EvarDualCert.obj_apply,
        zero_mul, Finset.sum_const_zero]
      refine ⟨by simp [P, unstableTaskMPC_def], le_rfl, fun j ↦
        ⟨le_rfl, by simp, by norm_num, le_rfl, le_rfl,
          expTriple_mem_paperDualExpCone_explicit_iff.mpr (Or.inr ⟨rfl, le_rfl, le_rfl⟩),
          fun i ↦ ⟨Optimization.isBinary_zero, ?_⟩⟩⟩
      rw [sub_zero, faceRayLHS_eq, P.sys.outputTraj_apply, P.sys.stateTraj_zero,
        rigidMoveInv_apply, EuclideanSpace.inner_eq_star_dotProduct]
      fin_cases j <;>
        simp [P, unstableTaskMPC_def, twoScenarioBoxDist_def, x₀, Fin.sum_univ_two, dotProduct]
  refine ⟨⟨c₀, hfeas₀, hx1_eq, by simp [c₀]⟩, fun u_cl ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (M + 2)
  refine ⟨n + 1, Nat.le_add_left 1 n, fun ψ_t c hc_feas ↦ ?_⟩
  rcases (P.bigMMPCFeasible_def _ _ _ _ _).mp hc_feas with ⟨_, hμ, _, _, hterm, _, _⟩
  have h0_lt : 0 < P.horizon := by simp [P, unstableTaskMPC_def]
  have hnext0 : (P.sys.stateTraj (P.sys.stateTraj x₀ u_cl (n + 1)) c.u 1) 0 =
      (2 : ℝ) ^ (n + 2) := by
    rw [P.sys.stateTraj_succ, P.sys.stateTraj_zero, Pi.add_apply,
      show P.sys.A = Matrix.diagonal ![2, 1] from rfl,
      show P.sys.B = Matrix.of ![![(0 : ℝ)], ![1]] from rfl,
      Matrix.mulVec_diagonal, Matrix.cons_val_zero,
      show (P.sys.stateTraj x₀ u_cl (n + 1)) 0 = (2 : ℝ) ^ (n + 1) from
        unstableTaskMPC_stateTraj_coord0 M u_cl (n + 1)]
    have hb : (Matrix.of ![![(0 : ℝ)], ![1]] *ᵥ c.u 0) 0 = 0 := by
      simp [Matrix.mulVec, dotProduct]
    rw [hb]; ring
  have ht0 := hterm 0 h0_lt
  have hpow_gt : M + 2 < (2 : ℝ) ^ (n + 2) := by
    have hlt_pow : ((n + 2 : ℕ) : ℝ) < (2 : ℝ) ^ (n + 2) := by exact_mod_cast Nat.lt_two_pow_self
    push_cast at hlt_pow; linarith
  rcases hμ 0 h0_lt with hμ0 | hμ1
  · rw [hμ0, satisfiesTerminalBigM_zero_iff] at ht0
    have habs := (abs_le.mp (ht0 0)).2; rw [hnext0] at habs
    linarith [show x_des 0 = 2 from rfl, show P.bigM = M from rfl]
  · rw [hμ1, satisfiesTerminalBigM_one_iff] at ht0
    have heq0 := congrFun ht0 0; rw [hnext0] at heq0
    linarith [show x_des 0 = 2 from rfl]

/-- Exact 2D state matrix `A` from Subsection VI-A (`root.tex:779`). -/
noncomputable def section6MatrixA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(10475 : ℝ) / 10000, -463 / 10000], ![463 / 10000, 9690 / 10000]]
/-- Definitional unfolding of `section6MatrixA`. -/
theorem section6MatrixA_def : section6MatrixA =
    Matrix.of ![![(10475 : ℝ) / 10000, -463 / 10000], ![463 / 10000, 9690 / 10000]] := by rfl

/-- Exact 2D input matrix `B` from Subsection VI-A (`root.tex:779`). -/
noncomputable def section6MatrixB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![(28 : ℝ) / 1000], ![-195 / 10000]]
/-- Definitional unfolding of `section6MatrixB`. -/
theorem section6MatrixB_def :
    section6MatrixB = Matrix.of ![![(28 : ℝ) / 1000], ![-195 / 10000]] := by rfl

private noncomputable def section6Lyap (x : Fin 2 → ℝ) : ℝ :=
  (463 / 10000) * (x 0) ^ 2 - (785 / 10000) * (x 0) * (x 1) + (463 / 10000) * (x 1) ^ 2

private lemma section6Lyap_mulVec_pow (x : Fin 2 → ℝ) (t : ℕ) :
    section6Lyap ((section6MatrixA ^ t) *ᵥ x) =
      ((101717119 : ℝ) / 100000000) ^ t * section6Lyap x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    set y : Fin 2 → ℝ := (section6MatrixA ^ t) *ᵥ x
    have hy0 : (section6MatrixA *ᵥ y) 0 = (10475 / 10000) * y 0 - (463 / 10000) * y 1 := by
      simp [section6MatrixA_def, Matrix.mulVec, Fin.sum_univ_two, dotProduct]; ring
    have hy1 : (section6MatrixA *ᵥ y) 1 = (463 / 10000) * y 0 + (9690 / 10000) * y 1 := by
      simp [section6MatrixA_def, Matrix.mulVec, Fin.sum_univ_two, dotProduct]
    have hstep : section6Lyap (section6MatrixA *ᵥ y) =
        ((101717119 : ℝ) / 100000000) * section6Lyap y := by
      dsimp [section6Lyap]; rw [hy0, hy1]; ring
    rw [hstep, ih, pow_succ']; ring

private lemma section6Lyap_pos {x : Fin 2 → ℝ} (hx : x ≠ 0) : 0 < section6Lyap x := by
  have hsq : (1852 / 10000) * section6Lyap x =
      ((926 / 10000) * x 0 - (785 / 10000) * x 1) ^ 2 + (241251 / 100000000) * (x 1) ^ 2 := by
    dsimp [section6Lyap]; ring
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (by ext i; fin_cases i <;> assumption)
    dsimp [section6Lyap]; rw [hx1]; linarith [sq_pos_of_ne_zero hx0]
  · nlinarith [sq_pos_of_ne_zero hx1, sq_nonneg ((926 / 10000) * x 0 - (785 / 10000) * x 1)]

private lemma section6Lyap_le_norm_sq (y : Fin 2 → ℝ) :
    section6Lyap y ≤ ‖WithLp.toLp 2 y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two]; dsimp [section6Lyap]
  nlinarith [sq_nonneg (y 0 + y 1)]

private lemma bernoulli_pow_ge (δ : ℝ) (hδ : 0 ≤ δ) (t : ℕ) : 1 + (t : ℝ) * δ ≤ (1 + δ) ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    push_cast; nlinarith [sq_nonneg δ,
      show (1 + (t : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ (t + 1) by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)]

/-- Discrepancy 5b (`root.tex:703-704, 779`): for the 2D matrix `section6MatrixA` of Subsection
VI-A, every `M > 0`, every target `x_des`, and every nonzero terminal state `x_K ≠ 0`, repeated
zero-input rollout `u = 0` (`(A ^ t) *ᵥ x_K`) eventually exceeds Euclidean distance `M` from
`x_des` and violates `SatisfiesTerminalBigM _ x_des M 0`. -/
theorem erratum_section6_matrix_zero_tail_unbounded {M : ℝ} (hM : 0 < M) (x_des : Fin 2 → ℝ)
    {x_K : Fin 2 → ℝ} (hx_K : x_K ≠ 0) :
    ∃ t : ℕ, M < ‖WithLp.toLp 2 ((section6MatrixA ^ t) *ᵥ x_K - x_des)‖ ∧
      ¬ SatisfiesTerminalBigM
        (Matrix.controlTrajectory section6MatrixA section6MatrixB x_K 0 t) x_des M 0 := by
  have hV_pos : 0 < section6Lyap x_K := section6Lyap_pos hx_K
  let δ : ℝ := 1717119 / 100000000
  have hδ_pos : 0 < δ := by dsimp [δ]; norm_num
  let R : ℝ := 2 * M + ‖WithLp.toLp 2 x_des‖
  obtain ⟨t, ht⟩ := exists_nat_gt ((R ^ 2 / section6Lyap x_K) / δ)
  have hgt_div : R ^ 2 / section6Lyap x_K < (1 + δ) ^ t :=
    calc R ^ 2 / section6Lyap x_K < (t : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp ht
      _ < 1 + (t : ℝ) * δ := lt_one_add _
      _ ≤ (1 + δ) ^ t := bernoulli_pow_ge δ hδ_pos.le t
  have hV_gt : R ^ 2 < section6Lyap ((section6MatrixA ^ t) *ᵥ x_K) := by
    rw [section6Lyap_mulVec_pow, show (101717119 : ℝ) / 100000000 = 1 + δ by dsimp [δ]; norm_num]
    exact (div_lt_iff₀ hV_pos).mp hgt_div
  have hnorm_sq : R ^ 2 < ‖WithLp.toLp 2 ((section6MatrixA ^ t) *ᵥ x_K)‖ ^ 2 :=
    hV_gt.trans_le (section6Lyap_le_norm_sq _)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hnorm_gt : R < ‖WithLp.toLp 2 ((section6MatrixA ^ t) *ᵥ x_K)‖ := by
    nlinarith [norm_nonneg (WithLp.toLp 2 ((section6MatrixA ^ t) *ᵥ x_K))]
  have htri := norm_le_norm_add_norm_sub'
    (WithLp.toLp 2 ((section6MatrixA ^ t) *ᵥ x_K)) (WithLp.toLp 2 x_des)
  rw [show WithLp.toLp 2 ((section6MatrixA ^ t) *ᵥ x_K) - WithLp.toLp 2 x_des =
    WithLp.toLp 2 ((section6MatrixA ^ t) *ᵥ x_K - x_des) from rfl] at htri
  have h2M_lt : 2 * M < ‖WithLp.toLp 2 ((section6MatrixA ^ t) *ᵥ x_K - x_des)‖ := by
    dsimp [R] at hnorm_gt; linarith
  refine ⟨t, by linarith, fun hterm ↦ ?_⟩
  rw [Matrix.controlTrajectory_zero_control, satisfiesTerminalBigM_zero_iff] at hterm
  have hsq0 : (((section6MatrixA ^ t) *ᵥ x_K - x_des) 0) ^ 2 ≤ M ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_pos hM] using hterm 0)
  have hsq1 : (((section6MatrixA ^ t) *ᵥ x_K - x_des) 1) ^ 2 ≤ M ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_pos hM] using hterm 1)
  have hnorm_le : ‖WithLp.toLp 2 ((section6MatrixA ^ t) *ᵥ x_K - x_des)‖ ^ 2 ≤ 2 * M ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two]; linarith
  nlinarith

/-! ### Discrepancy 6: Expectation vs. Value-at-Risk in Figure 2 -/

/-- Discrepancy 6 (`root.tex:289`): the Figure 2 caption asserts
`\mathbb{E}(\zeta) \le \mathrm{VaR}_{1-\alpha}(\zeta)` for `\alpha \in (0, 1)`. For the binary
distribution `p = binaryPrior (3 / 4)` with confidence `α = 1 / 2` (so `1 - α = 1 / 2`) and loss
vector `X = ![0, 2]`, `finVaR p α X = 0 < 1 / 2 = ∑ j, p j * X j`, while
`∑ j, p j * X j ≤ finCVaR p α X` holds. -/
theorem erratum_mean_not_le_finVaR :
    let p : Fin 2 → ℝ := binaryPrior (3 / 4)
    let α : ℝ := 1 / 2
    let X : Fin 2 → ℝ := ![0, 2]
    IsProbDist p ∧ (∀ j, 0 < p j) ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
      finVaR p α X = 0 ∧ (∑ j, p j * X j) = 1 / 2 ∧
      finVaR p α X < ∑ j, p j * X j ∧ (∑ j, p j * X j) ≤ finCVaR p α X := by
  intro p α X
  have hp_prob : IsProbDist p := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hp_pos : ∀ j : Fin 2, 0 < p j := fun j ↦ by
    fin_cases j <;> simp [p, binaryPrior_zero, binaryPrior_one]; norm_num
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα_ioc : α ∈ Set.Ioc (0 : ℝ) 1 := ⟨hα_mem.1, hα_mem.2.le⟩
  have hva : finVaR p α X = 0 := by
    obtain ⟨j₀, _, hj₀⟩ := exists_pos_eq_finVaR hp_prob hα_ioc X
    fin_cases j₀
    · exact hj₀.symm
    · have hlt := sum_lt_finVaR_lt hp_prob hα_ioc X
      rw [← hj₀] at hlt
      simp only [X] at hlt
      have h0 : ({ω : Fin 2 | (![0, 2] : Fin 2 → ℝ) ω < 2}.indicator p) 0 = 3 / 4 := by
        rw [Set.indicator_of_mem (by simp)]; exact binaryPrior_zero (3 / 4)
      have h1 : ({ω : Fin 2 | (![0, 2] : Fin 2 → ℝ) ω < 2}.indicator p) 1 = 0 := by
        rw [Set.indicator_of_notMem (by simp)]
      have hlt' : (3 / 4 : ℝ) < 1 / 2 := by
        simpa [p, α, Fin.sum_univ_two, h0, h1] using hlt
      norm_num at hlt'
  have hmean : (∑ j, p j * X j) = 1 / 2 := by
    simp [p, X, Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one]; norm_num
  have hcvar : (∑ j, p j * X j) ≤ finCVaR p α X :=
    (finVaR_le_finCVaR_le_finEVaR hp_prob hp_pos hα_mem X).2.1
  refine ⟨hp_prob, hp_pos, hα_mem, hva, hmean, by linarith, hcvar⟩

end Papers.arxiv_2011_11211
