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

public import Papers.arxiv_2011_11211.ProblemSetup

/-!
# Section IV-A: Conic Reformulation of the EVaR Obstacle-Avoidance MPC

This module formalizes Subsection IV-A of Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick,
*Risk-Sensitive Motion Planning using Entropic Value-at-Risk*, European Control Conference
(ECC) 2021 (`arXiv:2011.11211v1`), under standard Lean axioms:

1. **Euclidean safe-set distance and ray characterizations (Eqs. (13)–(14), (20))**:
   closed-half-space distance (`infDist_halfSpace_eq`), closed-form minimum over faces
   (`safeSetDist_movedSafeSet_eq_inf'`), safe-set ray and face-disjunction characterizations, and
   exact distance attainment (`isLeast_movedSafeSet_ray`).
2. **Primal/dual exponential-cone EVaR duality and Slater condition (Eqs. (15)–(16))**:
   primal attainment (`isGreatest_evarPrimal_finEVaR`), repaired Slater strict feasibility
   (`slater_evarPrimalFeasible_self`, `exists_slater_evarPrimalFeasible`), weak duality
   (`evarPrimal_le_evarDualCert_obj`), and conic strong duality across `β > 0` and `β = 0`
   (`isLeast_evarDualCert_finEVaR`, `finEVaR_le_iff_exists_evarDualCert`).
3. **Conic EVaR obstacle reformulation (Lemma 1) and one-layer conic MPC (Theorem 1)**:
   `EvarObstacleCertFeasible`, `isLeast_lemma1_evar_reformulation`,
   `finEVaR_safeSetDist_le_iff_exists_cert`, `MPC2Cert`, `MPCProblem1.ConicFeasible`,
   `mpc1_feasible_iff_exists_conicFeasible`, `isLeast_cost_mpc1_iff_conicFeasible`,
   `conicFeasible_minimizer_iff`, and `sInf_cost_mpc1_eq_conicFeasible`.

## Main declarations

* `Papers.arxiv_2011_11211.infDist_halfSpace_eq`
* `Papers.arxiv_2011_11211.PolytopicObstacle.safeSetDist_movedSafeSet_eq_inf'`,
  `Papers.arxiv_2011_11211.PolytopicObstacle.safeSetDist_movedSafeSet_le_iff_exists_ray`,
  `Papers.arxiv_2011_11211.PolytopicObstacle.safeSetDist_movedSafeSet_le_iff_exists_face_ray`,
  `Papers.arxiv_2011_11211.PolytopicObstacle.isLeast_movedSafeSet_ray`
* `Papers.arxiv_2011_11211.EvarPrimalFeasible`,
  `Papers.arxiv_2011_11211.isGreatest_evarPrimal_finEVaR`,
  `Papers.arxiv_2011_11211.exists_slater_evarPrimalFeasible`
* `Papers.arxiv_2011_11211.isLeast_evarDualCert_finEVaR`,
  `Papers.arxiv_2011_11211.finEVaR_le_iff_exists_evarDualCert`
* `Papers.arxiv_2011_11211.EvarObstacleCertFeasible`,
  `Papers.arxiv_2011_11211.isLeast_lemma1_evar_reformulation`,
  `Papers.arxiv_2011_11211.finEVaR_safeSetDist_le_iff_exists_cert`
* `Papers.arxiv_2011_11211.MPC2Cert`, `Papers.arxiv_2011_11211.MPCProblem1.ConicFeasible`,
  `Papers.arxiv_2011_11211.mpc1_feasible_iff_exists_conicFeasible`,
  `Papers.arxiv_2011_11211.conicFeasible_minimizer_iff`,
  `Papers.arxiv_2011_11211.sInf_cost_mpc1_eq_conicFeasible`

## Formalization Notes

* `root.tex` (`arXiv:2011.11211v1`), Subsection IV-A (lines 382–562) and Subsection IV-B
  (Eq. (20), lines 585–602): Lemma 1 (Eq. (12)), Eqs. (13)–(16), and Theorem 1 (Eqs. (17)–(18)).
* Inherited from Eq. (4), the log factor in Eqs. (12), (15), (16), and (17b) is written
  `-\ln \alpha` rather than `-\ln(1 - \alpha)`.
* In Eqs. (12), (13)–(14), and (17d), the safe-set ray uses unrotated normal `c_{i,l} / ‖c_{i,l}‖`
  and scenario-independent `h_{l,k}`; rotating by `R_l^j(t + k)` requires
  `O.rotatedUnitNormal (dist.rot j) i` and scenario-indexed `h_{l,k}(j)` (consistent with
  `\sum_{j=1}^J h_{l,k}^* q(j)` in Eq. (15)), and Theorem 1 (Eq. (17)) restores stage indexing on
  dual variables and Problem 1's terminal constraint `x_K ∈ X_F` (Eq. (11f)) omitted in Eq. (17h).
* In the Slater argument (`root.tex:503`), strict interior membership `(p(j), p(j), -\delta(j)) ∈
  \mathrm{int}(K_{\mathrm{exp}})` requires `0 < \delta(j)` with
  `\sum_j \delta(j) < -\ln(1 - \alpha)` rather than `\delta(j) < 0`; see `README.md`
  (`## Formalization Notes`) and `Papers/arxiv_2011_11211/Errata.lean`.
-/

public section

namespace Papers.arxiv_2011_11211

open Metric Matrix ProbabilityTheory PaperLib.ProbabilityTheory.RiskEnvelope Set
open scoped BigOperators

/-! ### Euclidean distance to half-spaces and rotated polytopic safe sets -/

/-- Exact Euclidean distance from `y` to the closed half-space `{z | d ≤ ⟪c, z⟫}` for `c ≠ 0`. -/
theorem infDist_halfSpace_eq {ny : ℕ} {c : EuclideanSpace ℝ (Fin ny)} (hc : c ≠ 0) (d : ℝ)
    (y : EuclideanSpace ℝ (Fin ny)) :
    Metric.infDist y {z : EuclideanSpace ℝ (Fin ny) | d ≤ inner ℝ c z} =
      max 0 ((d - inner ℝ c y) / ‖c‖) := by
  have hnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  set t : ℝ := max 0 ((d - inner ℝ c y) / ‖c‖)
  have ht_nn : 0 ≤ t := le_max_left 0 _
  let z₀ : EuclideanSpace ℝ (Fin ny) := y + t • (‖c‖⁻¹ • c)
  have hz₀ : z₀ ∈ {z : EuclideanSpace ℝ (Fin ny) | d ≤ inner ℝ c z} := by
    simp only [Set.mem_ofPred_eq, z₀, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hmul : ‖c‖⁻¹ * ‖c‖ ^ 2 = ‖c‖ := by field_simp [hnorm.ne']
    have hdt : d - inner ℝ c y ≤ t * ‖c‖ := by
      have hle : (d - inner ℝ c y) / ‖c‖ ≤ t := le_max_right 0 _
      rwa [div_le_iff₀ hnorm] at hle
    linarith [show t * (‖c‖⁻¹ * ‖c‖ ^ 2) = t * ‖c‖ by rw [hmul]]
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem hz₀).trans_eq ?_
    rw [dist_eq_norm, show y - z₀ = -(t • (‖c‖⁻¹ • c)) by simp [z₀], norm_neg, norm_smul,
      norm_smul, Real.norm_of_nonneg ht_nn, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
      inv_mul_cancel₀ hnorm.ne', mul_one]
  · refine (Metric.le_infDist ⟨z₀, hz₀⟩).mpr fun z hz ↦ max_le dist_nonneg ?_
    rw [div_le_iff₀ hnorm]
    have hcs := real_inner_le_norm c (z - y)
    rw [inner_sub_right, ← dist_eq_norm, dist_comm] at hcs
    linarith [Set.mem_ofPred_eq.mp hz]

/-- Additive shift rule for the inverse rigid motion `rigidMoveInv`. -/
lemma rigidMoveInv_add {ny : ℕ} (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (a w y v : EuclideanSpace ℝ (Fin ny)) :
    rigidMoveInv R a w (y + v) = rigidMoveInv R a w y + Matrix.toEuclideanLin R.1ᵀ v := by
  rw [rigidMoveInv_apply, rigidMoveInv_apply]
  have hsub : y + v - a - w = (y - a - w) + v := by abel
  rw [hsub, map_add]; abel

/-- Pullback dot-product identity along the rotated unit face normal `O.rotatedUnitNormal R i`. -/
theorem PolytopicObstacle.inner_normal_rigidMoveInv_add_smul_rotatedUnitNormal {m ny : ℕ}
    (O : PolytopicObstacle m ny) (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (w y : EuclideanSpace ℝ (Fin ny)) (h : ℝ) (i : Fin m) :
    inner ℝ (O.normal i) (rigidMoveInv R O.center w (y + h • O.rotatedUnitNormal R i)) =
      inner ℝ (O.normal i) (rigidMoveInv R O.center w y) + h * ‖O.normal i‖ := by
  rw [rigidMoveInv_add, rotatedUnitNormal_apply, map_smul, map_smul,
    toEuclideanLin_transpose_mul_self_orthogonal, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  by_cases hc : ‖O.normal i‖ = 0
  · simp [hc]
  · congr 1; field_simp [hc]

/-- Face-threshold characterization along `O.rotatedUnitNormal R i` when `O.normal i ≠ 0`
(Eq. (20)). -/
theorem PolytopicObstacle.offset_le_inner_rigidMoveInv_add_smul_iff {m ny : ℕ}
    (O : PolytopicObstacle m ny) (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (w y : EuclideanSpace ℝ (Fin ny)) (h : ℝ) {i : Fin m} (hc : O.normal i ≠ 0) :
    O.offset i ≤
        inner ℝ (O.normal i) (rigidMoveInv R O.center w (y + h • O.rotatedUnitNormal R i)) ↔
      (O.offset i - inner ℝ (O.normal i) (rigidMoveInv R O.center w y)) / ‖O.normal i‖ ≤ h := by
  have hnorm : 0 < ‖O.normal i‖ := norm_pos_iff.mpr hc
  rw [O.inner_normal_rigidMoveInv_add_smul_rotatedUnitNormal, div_le_iff₀ hnorm]
  constructor <;> intro hle <;> linarith

/-- Closed-form Euclidean distance from `y` to the moved safe set `O.movedSafeSet R w` as the
minimum of nonnegative face half-space distances over `i : Fin m`. -/
theorem PolytopicObstacle.safeSetDist_movedSafeSet_eq_inf' {m ny : ℕ}
    (O : PolytopicObstacle m ny) (hm : 0 < m) (hc : ∀ i : Fin m, O.normal i ≠ 0)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w y : EuclideanSpace ℝ (Fin ny)) :
    safeSetDist y (O.movedSafeSet R w) =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun i : Fin m ↦
        max 0 ((O.offset i - inner ℝ (O.normal i) (rigidMoveInv R O.center w y)) /
          ‖O.normal i‖) := by
  rw [movedSafeSet_def, safeSetDist_rigidMove_image, safeSetDist_apply]
  set y' : EuclideanSpace ℝ (Fin ny) := rigidMoveInv R O.center w y
  let S : Fin m → Set (EuclideanSpace ℝ (Fin ny)) :=
    fun i ↦ {z | O.offset i ≤ inner ℝ (O.normal i) z}
  have hS_ne : ∀ i : Fin m, (S i).Nonempty := fun i ↦ by
    have hnorm : 0 < ‖O.normal i‖ := norm_pos_iff.mpr (hc i)
    refine ⟨(O.offset i / ‖O.normal i‖ ^ 2) • O.normal i, ?_⟩
    simp only [S, Set.mem_ofPred_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact le_of_eq (div_mul_cancel₀ (O.offset i) (pow_ne_zero 2 hnorm.ne')).symm
  have hsafe_ne : O.safeSet.Nonempty := by
    obtain ⟨z, hz⟩ := hS_ne ⟨0, hm⟩
    exact ⟨z, O.mem_safeSet_iff.mpr ⟨⟨0, hm⟩, hz⟩⟩
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  have hdist_i : ∀ i : Fin m, Metric.infDist y' (S i) =
      max 0 ((O.offset i - inner ℝ (O.normal i) y') / ‖O.normal i‖) :=
    fun i ↦ infDist_halfSpace_eq (hc i) (O.offset i) y'
  simp_rw [← hdist_i]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hne _ fun i _ ↦ ?_
    exact (Metric.le_infDist (hS_ne i)).mpr fun z hz ↦
      Metric.infDist_le_dist_of_mem (O.mem_safeSet_iff.mpr ⟨i, hz⟩)
  · refine (Metric.le_infDist hsafe_ne).mpr fun z hz ↦ ?_
    obtain ⟨i, hi⟩ := O.mem_safeSet_iff.mp hz
    exact (Finset.inf'_le (fun j ↦ Metric.infDist y' (S j)) (Finset.mem_univ i)).trans
      (Metric.infDist_le_dist_of_mem hi)

/-- Face-matched disjunctive ray characterization of `safeSetDist y (O.movedSafeSet R w) ≤ h`
(Eq. (20), `root.tex:600-602`). -/
theorem PolytopicObstacle.safeSetDist_movedSafeSet_le_iff_exists_face_ray {m ny : ℕ}
    (O : PolytopicObstacle m ny) (hm : 0 < m) (hc : ∀ i : Fin m, O.normal i ≠ 0)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w y : EuclideanSpace ℝ (Fin ny)) (h : ℝ) :
    (0 ≤ h ∧ ∃ i : Fin m, O.offset i ≤
        inner ℝ (O.normal i) (rigidMoveInv R O.center w (y + h • O.rotatedUnitNormal R i))) ↔
      safeSetDist y (O.movedSafeSet R w) ≤ h := by
  let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  rw [O.safeSetDist_movedSafeSet_eq_inf' hm hc R w y]
  constructor
  · rintro ⟨hh, i, hi⟩
    rw [O.offset_le_inner_rigidMoveInv_add_smul_iff R w y h (hc i)] at hi
    exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (max_le hh hi)
  · intro hle
    obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_inf' hne fun i : Fin m ↦
      max 0 ((O.offset i - inner ℝ (O.normal i) (rigidMoveInv R O.center w y)) / ‖O.normal i‖)
    have hmax : max 0 ((O.offset i - inner ℝ (O.normal i) (rigidMoveInv R O.center w y)) /
        ‖O.normal i‖) ≤ h := hi_eq ▸ hle
    refine ⟨(le_max_left 0 _).trans hmax, i, ?_⟩
    rw [O.offset_le_inner_rigidMoveInv_add_smul_iff R w y h (hc i)]
    exact (le_max_right 0 _).trans hmax

/-- Ray-membership characterization of `safeSetDist y (O.movedSafeSet R w) ≤ h`
(Eqs. (13)–(14), `root.tex:435-445`). -/
theorem PolytopicObstacle.safeSetDist_movedSafeSet_le_iff_exists_ray {m ny : ℕ}
    (O : PolytopicObstacle m ny) (hm : 0 < m) (hc : ∀ i : Fin m, O.normal i ≠ 0)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w y : EuclideanSpace ℝ (Fin ny)) (h : ℝ) :
    (0 ≤ h ∧ ∃ i : Fin m, y + h • O.rotatedUnitNormal R i ∈ O.movedSafeSet R w) ↔
      safeSetDist y (O.movedSafeSet R w) ≤ h := by
  constructor
  · rintro ⟨hh, i, hi⟩
    rw [safeSetDist_apply]
    refine (Metric.infDist_le_dist_of_mem hi).trans_eq ?_
    rw [dist_eq_norm, show y - (y + h • O.rotatedUnitNormal R i) =
      -(h • O.rotatedUnitNormal R i) by abel, norm_neg, norm_smul, Real.norm_of_nonneg hh,
      O.norm_rotatedUnitNormal R (hc i), mul_one]
  · intro hle
    obtain ⟨hh, i, hi⟩ :=
      (O.safeSetDist_movedSafeSet_le_iff_exists_face_ray hm hc R w y h).mpr hle
    exact ⟨hh, i, (O.mem_movedSafeSet_iff R w _).mpr ⟨i, hi⟩⟩

/-- Equivalence of safe-set ray membership and face-matched half-space threshold for `0 ≤ h`
(Eqs. (13)–(14), (20)). -/
theorem PolytopicObstacle.exists_movedSafeSet_ray_iff_exists_face_ray {m ny : ℕ}
    (O : PolytopicObstacle m ny) (hm : 0 < m) (hc : ∀ i : Fin m, O.normal i ≠ 0)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w y : EuclideanSpace ℝ (Fin ny))
    {h : ℝ} (hh : 0 ≤ h) :
    (∃ i : Fin m, y + h • O.rotatedUnitNormal R i ∈ O.movedSafeSet R w) ↔
      ∃ i : Fin m, O.offset i ≤
        inner ℝ (O.normal i) (rigidMoveInv R O.center w (y + h • O.rotatedUnitNormal R i)) := by
  have h1 := O.safeSetDist_movedSafeSet_le_iff_exists_ray hm hc R w y h
  have h2 := O.safeSetDist_movedSafeSet_le_iff_exists_face_ray hm hc R w y h
  exact ⟨fun hray ↦ (h2.mpr (h1.mp ⟨hh, hray⟩)).2,
    fun hface ↦ (h1.mpr (h2.mp ⟨hh, hface⟩)).2⟩

/-- Exact minimum attainment (`IsLeast`) of the safe-set ray-distance program
(Eq. (14), `root.tex:443-446`). -/
theorem PolytopicObstacle.isLeast_movedSafeSet_ray {m ny : ℕ}
    (O : PolytopicObstacle m ny) (hm : 0 < m) (hc : ∀ i : Fin m, O.normal i ≠ 0)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w y : EuclideanSpace ℝ (Fin ny)) :
    IsLeast {h : ℝ | 0 ≤ h ∧ ∃ i : Fin m, y + h • O.rotatedUnitNormal R i ∈ O.movedSafeSet R w}
      (safeSetDist y (O.movedSafeSet R w)) :=
  ⟨(O.safeSetDist_movedSafeSet_le_iff_exists_ray hm hc R w y _).mpr le_rfl,
    fun _ hh ↦ (O.safeSetDist_movedSafeSet_le_iff_exists_ray hm hc R w y _).mp hh⟩

/-! ### Primal exponential-cone EVaR program and Slater strict feasibility -/

/-- Primal exponential-cone feasibility predicate for discrete EVaR maximization
(Eq. (15), `root.tex:449-457` with repaired KL radius `-Real.log (1 - α)`). -/
def EvarPrimalFeasible {J : Type*} [Fintype J] (p : J → ℝ) (α : ℝ) (q δ : J → ℝ) : Prop :=
  (∀ j, 0 ≤ q j) ∧ (∑ j, q j = 1) ∧ (∑ j, δ j ≤ -Real.log (1 - α)) ∧
    ∀ j, ProperCone.expTriple (p j) (q j) (-δ j) ∈ paperExpCone

/-- Definitional unfolding of `EvarPrimalFeasible`. -/
theorem evarPrimalFeasible_def {J : Type*} [Fintype J] (p : J → ℝ) (α : ℝ) (q δ : J → ℝ) :
    EvarPrimalFeasible p α q δ =
      ((∀ j, 0 ≤ q j) ∧ (∑ j, q j = 1) ∧ (∑ j, δ j ≤ -Real.log (1 - α)) ∧
        ∀ j, ProperCone.expTriple (p j) (q j) (-δ j) ∈ paperExpCone) := by
  rfl

@[simp, grind =]
lemma evarPrimalFeasible_iff {J : Type*} [Fintype J] {p : J → ℝ} {α : ℝ} {q δ : J → ℝ} :
    EvarPrimalFeasible p α q δ ↔
      (∀ j, 0 ≤ q j) ∧ (∑ j, q j = 1) ∧ (∑ j, δ j ≤ -Real.log (1 - α)) ∧
        ∀ j, ProperCone.expTriple (p j) (q j) (-δ j) ∈ paperExpCone := by
  rfl

/-- Projection equivalence between `klConeEnvelope p α` and `EvarPrimalFeasible p α q δ`. -/
theorem mem_klConeEnvelope_iff_exists_evarPrimalFeasible {J : Type*} [Fintype J]
    {p : J → ℝ} {α : ℝ} {q : J → ℝ} :
    q ∈ klConeEnvelope p α ↔ ∃ δ : J → ℝ, EvarPrimalFeasible p α q δ := by
  rw [mem_klConeEnvelope_iff, isProbDist_iff]
  exact ⟨fun ⟨⟨hnn, hsum⟩, δ, hδ, hcone⟩ ↦ ⟨δ, hnn, hsum, hδ, hcone⟩,
    fun ⟨δ, hnn, hsum, hδ, hcone⟩ ↦ ⟨⟨hnn, hsum⟩, δ, hδ, hcone⟩⟩

/-- Primal exponential-cone attainment (`IsGreatest`) of `finEVaR p α h` (Eq. (15),
`root.tex:449-457`). -/
theorem isGreatest_evarPrimal_finEVaR {J : Type*} [Fintype J] {p : J → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ j, 0 < p j) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (h : J → ℝ) :
    IsGreatest {v : ℝ | ∃ q δ : J → ℝ, EvarPrimalFeasible p α q δ ∧ v = ∑ j, h j * q j}
      (finEVaR p α h) := by
  have hset : {v : ℝ | ∃ q δ : J → ℝ, EvarPrimalFeasible p α q δ ∧ v = ∑ j, h j * q j} =
      (fun q : J → ℝ ↦ ∑ j, q j * h j) '' klConeEnvelope p α := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_klConeEnvelope_iff_exists_evarPrimalFeasible]
    refine ⟨fun ⟨q, δ, hfeas, hv⟩ ↦ ⟨q, ⟨δ, hfeas⟩, ?_⟩,
      fun ⟨q, ⟨δ, hfeas⟩, hv⟩ ↦ ⟨q, δ, hfeas, ?_⟩⟩
    · rw [hv]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm (q j) (h j)
    · rw [← hv]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm (q j) (h j)
  rw [hset]
  exact isGreatest_klConeEnvelope_finEVaR hp hp_pos hα h

/-- Repaired Slater strict feasibility for the primal exponential-cone EVaR program
(`root.tex:503`): setting `q = p` and `δ_j = -Real.log (1 - α) / (2 * Fintype.card J) > 0` yields
strict KL-budget slack and coordinatewise membership in `interior paperExpCone`. -/
theorem slater_evarPrimalFeasible_self {J : Type*} [Fintype J] {p : J → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ j, 0 < p j) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let δ : J → ℝ := fun _ ↦ -Real.log (1 - α) / (2 * (Fintype.card J : ℝ))
    EvarPrimalFeasible p α p δ ∧
      (∀ j, 0 < δ j) ∧
      (∑ j, δ j < -Real.log (1 - α)) ∧
      ∀ j, ProperCone.expTriple (p j) (p j) (-δ j) ∈
        interior (paperExpCone : Set (EuclideanSpace ℝ (Fin 3))) := by
  have : Nonempty J := hp.nonempty
  intro δ
  have hcard_pos : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_pos : 0 < -Real.log (1 - α) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hα.2) (by linarith [hα.1]))
  have hδ_pos : ∀ j : J, 0 < δ j := fun _ ↦ div_pos hlog_pos (by positivity)
  have hsum_lt : ∑ j : J, δ j < -Real.log (1 - α) := by
    have hsum_eq : ∑ j : J, δ j = -Real.log (1 - α) / 2 := by
      simp only [δ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard_pos.ne']
    linarith
  have hint : ∀ j : J, ProperCone.expTriple (p j) (p j) (-δ j) ∈
      interior (paperExpCone : Set (EuclideanSpace ℝ (Fin 3))) := fun j ↦ by
    rw [expTriple_mem_interior_paperExpCone_iff]
    refine ⟨hp_pos j, ?_⟩
    have hneg : -δ j / p j < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (hδ_pos j)) (hp_pos j)
    exact mul_lt_of_lt_one_right (hp_pos j) (Real.exp_lt_one_iff.mpr hneg)
  exact ⟨⟨hp.nonneg, hp.sum_eq_one, hsum_lt.le, fun j ↦ interior_subset (hint j)⟩,
    hδ_pos, hsum_lt, hint⟩

/-- Existential form of repaired Slater strict feasibility for `EvarPrimalFeasible`
(`root.tex:503`). -/
theorem exists_slater_evarPrimalFeasible {J : Type*} [Fintype J] {p : J → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ j, 0 < p j) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ q δ : J → ℝ, EvarPrimalFeasible p α q δ ∧
      (∀ j, 0 < q j) ∧ (∀ j, 0 < δ j) ∧ (∑ j, δ j < -Real.log (1 - α)) ∧
      ∀ j, ProperCone.expTriple (p j) (q j) (-δ j) ∈
        interior (paperExpCone : Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨hfeas, hδ_pos, hsum_lt, hint⟩ := slater_evarPrimalFeasible_self hp hp_pos hα
  exact ⟨p, _, hfeas, hp_pos, hδ_pos, hsum_lt, hint⟩

/-! ### Dual exponential-cone program and strong duality (Eq. (16)) -/

/-- Antitone monotonicity of `EvarDualCert.Feasible` in the scenario loss vector `h`. -/
theorem EvarDualCert.Feasible.of_le {J : Type*} {d : EvarDualCert J} {h₁ h₂ : J → ℝ}
    (hle : ∀ j, h₁ j ≤ h₂ j) (hd : d.Feasible h₂) :
    d.Feasible h₁ := by
  rw [EvarDualCert.feasible_iff] at hd ⊢
  exact ⟨hd.1, fun j ↦ (hle j).trans (hd.2.1 j), hd.2.2⟩

/-- Conic weak duality between `EvarPrimalFeasible` (Eq. (15)) and
`EvarDualCert.Feasible` (Eq. (16)). -/
theorem evarPrimal_le_evarDualCert_obj {J : Type*} [Fintype J] {p : J → ℝ} {α : ℝ}
    {q δ h : J → ℝ} {d : EvarDualCert J} (hprim : EvarPrimalFeasible p α q δ)
    (hdual : d.Feasible h) :
    ∑ j, h j * q j ≤ d.obj p α := by
  rw [EvarDualCert.feasible_iff] at hdual
  rcases hprim with ⟨hq_nn, hq_sum, hδ_sum, hp_cone⟩
  rcases hdual with ⟨hβ_nn, hv, hz, hd_cone⟩
  have hpt : ∀ j : J, h j * q j ≤ d.eta * q j + δ j * d.beta + p j * d.s j := fun j ↦ by
    have hpair := inner_nonneg_of_mem_paperExpCone_of_mem_paperDualExpCone (hp_cone j) (hd_cone j)
    have hzj : d.z j = -d.beta := by linarith [hz j]
    rw [hzj] at hpair
    have hmul : h j * q j ≤ (d.eta - d.v j) * q j := mul_le_mul_of_nonneg_right (hv j) (hq_nn j)
    linarith
  calc ∑ j, h j * q j
      ≤ ∑ j, (d.eta * q j + δ j * d.beta + p j * d.s j) := Finset.sum_le_sum fun j _ ↦ hpt j
    _ = d.eta * (∑ j, q j) + (∑ j, δ j) * d.beta + ∑ j, p j * d.s j := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = d.eta + (∑ j, δ j) * d.beta + ∑ j, p j * d.s j := by rw [hq_sum, mul_one]
    _ ≤ d.eta + (-Real.log (1 - α)) * d.beta + ∑ j, p j * d.s j := by
        linarith [mul_le_mul_of_nonneg_right hδ_sum hβ_nn]
    _ = d.obj p α := by rw [EvarDualCert.obj_apply]; ring

/-- Every feasible conic dual certificate `d : EvarDualCert J` upper-bounds `finEVaR p α h`
(Eq. (16)). -/
theorem finEVaR_le_evarDualCert_obj {J : Type*} [Fintype J] {p : J → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ j, 0 < p j) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {h : J → ℝ}
    {d : EvarDualCert J} (hdual : d.Feasible h) :
    finEVaR p α h ≤ d.obj p α := by
  obtain ⟨⟨q, δ, hprim, hval⟩, _⟩ := isGreatest_evarPrimal_finEVaR hp hp_pos hα h
  exact hval ▸ evarPrimal_le_evarDualCert_obj hprim hdual

/-- Conic strong duality and exact minimum attainment (`IsLeast`) for the dual exponential-cone
program Eq. (16) (`root.tex:489-505`). -/
theorem isLeast_evarDualCert_finEVaR {J : Type*} [Fintype J] {p : J → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ j, 0 < p j) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (h : J → ℝ) :
    IsLeast {v : ℝ | ∃ d : EvarDualCert J, d.Feasible h ∧ v = d.obj p α} (finEVaR p α h) := by
  have : Nonempty J := hp.nonempty
  refine ⟨?_, fun _ ⟨d, hd, hv⟩ ↦ hv ▸ finEVaR_le_evarDualCert_obj hp hp_pos hα hd⟩
  obtain ⟨β, hβ_nn, hatt⟩ := exists_closedPerspective_attainment_evarGenerator hp hp_pos hα h
  rw [← finEVaR_apply] at hatt
  rcases hβ_nn.eq_or_lt with rfl | hβ_pos
  · rw [closedPerspective_zero,
      recessionFun_fenchelConjugate_evarGenerator hp hp_pos hα h, EReal.coe_eq_coe_iff] at hatt
    let d : EvarDualCert J :=
      { eta := Finset.univ.sup' Finset.univ_nonempty h, beta := 0, s := 0, v := 0, z := 0 }
    refine ⟨d, ?_, ?_⟩
    · rw [EvarDualCert.feasible_iff]
      refine ⟨le_rfl, fun j ↦ ?_, fun _ ↦ by simp [d], fun _ ↦ ?_⟩
      · dsimp [d]; rw [sub_zero]; exact Finset.le_sup' h (Finset.mem_univ j)
      · rw [expTriple_mem_paperDualExpCone_explicit_iff]
        exact Or.inr ⟨rfl, le_rfl, le_rfl⟩
    · rw [hatt, EvarDualCert.obj_apply]; simp [d]
  · rw [closedPerspective_of_pos _ h hβ_pos,
      fenchelConjugate_evarGenerator hp hp_pos hα (dotPairing_apply J) (β⁻¹ • h),
      ← EReal.coe_mul, EReal.coe_eq_coe_iff] at hatt
    have hsmul : (fun j ↦ p j * Real.exp ((β⁻¹ • h) j)) =
        fun j ↦ p j * Real.exp (h j / β) :=
      funext fun j ↦ by simp [Pi.smul_apply, div_eq_inv_mul]
    rw [hsmul] at hatt
    set Z : ℝ := ∑ j, p j * Real.exp (h j / β)
    have hZ_pos : 0 < Z := by
      obtain ⟨j₀⟩ := ‹Nonempty J›
      exact lt_of_lt_of_le (mul_pos (hp_pos j₀) (Real.exp_pos (h j₀ / β)))
        (Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (hp_pos j).le (Real.exp_pos (h j / β)).le)
          (Finset.mem_univ j₀))
    let η₀ : ℝ := β * Real.log Z - β
    let d : EvarDualCert J :=
      { eta := η₀
        beta := β
        s := fun j ↦ β * Real.exp ((h j - η₀) / β - 1)
        v := fun j ↦ η₀ - h j
        z := fun _ ↦ -β }
    refine ⟨d, ?_, ?_⟩
    · rw [EvarDualCert.feasible_iff]
      refine ⟨hβ_pos.le, fun j ↦ by dsimp [d]; linarith, fun _ ↦ add_neg_cancel β, fun j ↦ ?_⟩
      rw [expTriple_mem_paperDualExpCone_explicit_iff]
      refine Or.inl ⟨neg_lt_zero.mpr hβ_pos, mul_nonneg hβ_pos.le (Real.exp_pos _).le, ?_⟩
      dsimp [d]
      have harg : (η₀ - h j) / (-β) - 1 = (h j - η₀) / β - 1 := by
        field_simp [hβ_pos.ne']; ring
      rw [neg_neg, harg]
    · have hexp_eq : ∀ j : J, d.s j = β * Real.exp (h j / β) / Z := fun j ↦ by
        dsimp [d, η₀]
        have harg : (h j - (β * Real.log Z - β)) / β - 1 = h j / β - Real.log Z := by
          field_simp [hβ_pos.ne']; ring
        rw [harg, Real.exp_sub, Real.exp_log hZ_pos, mul_div_assoc]
      have hsum_s : ∑ j, p j * d.s j = β := by
        have hpt : ∀ j : J, p j * d.s j = (β / Z) * (p j * Real.exp (h j / β)) := fun j ↦ by
          rw [hexp_eq j]; ring
        simp_rw [hpt, ← Finset.mul_sum]
        exact div_mul_cancel₀ β hZ_pos.ne'
      have h1α : 0 < 1 - α := sub_pos.mpr hα.2
      rw [hatt, EvarDualCert.obj_apply, hsum_s,
        Real.log_mul (inv_ne_zero h1α.ne') hZ_pos.ne', Real.log_inv]
      dsimp [d, η₀]; ring

/-- Epigraph characterization of `finEVaR p α h ≤ ε` via `EvarDualCert` (Eq. (16)). -/
theorem finEVaR_le_iff_exists_evarDualCert {J : Type*} [Fintype J] {p : J → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ j, 0 < p j) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (h : J → ℝ) (ε : ℝ) :
    finEVaR p α h ≤ ε ↔ ∃ d : EvarDualCert J, d.Feasible h ∧ d.obj p α ≤ ε := by
  refine ⟨fun hle ↦ ?_,
    fun ⟨d, hd, hle⟩ ↦ (finEVaR_le_evarDualCert_obj hp hp_pos hα hd).trans hle⟩
  obtain ⟨d, hd, heq⟩ := (isLeast_evarDualCert_finEVaR hp hp_pos hα h).1
  exact ⟨d, hd, heq ▸ hle⟩

/-! ### Conic reformulation of the EVaR obstacle-avoidance constraint -/

/-- Joint conic dual and safe-set ray feasibility predicate for a single polytopic obstacle `O`
under discrete scenario distribution `dist` at output `y` (Eq. (12), `root.tex:416-425`). -/
def EvarObstacleCertFeasible {m ny : ℕ} {J : Type*} [Fintype J] (O : PolytopicObstacle m ny)
    (dist : ObstacleScenarioDist J ny) (y : EuclideanSpace ℝ (Fin ny))
    (d : EvarDualCert J) (h : J → ℝ) : Prop :=
  d.Feasible h ∧ (∀ j, 0 ≤ h j) ∧
    ∀ j, ∃ i : Fin m,
      y + h j • O.rotatedUnitNormal (dist.rot j) i ∈ O.movedSafeSet (dist.rot j) (dist.trans j)

/-- Definitional unfolding of `EvarObstacleCertFeasible`. -/
theorem evarObstacleCertFeasible_def {m ny : ℕ} {J : Type*} [Fintype J]
    (O : PolytopicObstacle m ny) (dist : ObstacleScenarioDist J ny)
    (y : EuclideanSpace ℝ (Fin ny)) (d : EvarDualCert J) (h : J → ℝ) :
    EvarObstacleCertFeasible O dist y d h =
      (d.Feasible h ∧ (∀ j, 0 ≤ h j) ∧
        ∀ j, ∃ i : Fin m,
          y + h j • O.rotatedUnitNormal (dist.rot j) i ∈
            O.movedSafeSet (dist.rot j) (dist.trans j)) := by
  rfl

@[simp, grind =]
lemma evarObstacleCertFeasible_iff {m ny : ℕ} {J : Type*} [Fintype J]
    {O : PolytopicObstacle m ny} {dist : ObstacleScenarioDist J ny}
    {y : EuclideanSpace ℝ (Fin ny)} {d : EvarDualCert J} {h : J → ℝ} :
    EvarObstacleCertFeasible O dist y d h ↔
      d.Feasible h ∧ (∀ j, 0 ≤ h j) ∧
        ∀ j, ∃ i : Fin m,
          y + h j • O.rotatedUnitNormal (dist.rot j) i ∈
            O.movedSafeSet (dist.rot j) (dist.trans j) := by
  rfl

/-- Equivalence of `EvarObstacleCertFeasible` with the face-matched disjunctive half-space
constraints (Eq. (20), `root.tex:600-602`). -/
theorem evarObstacleCertFeasible_iff_face_disjunction {m ny : ℕ} {J : Type*} [Fintype J]
    (O : PolytopicObstacle m ny) (hm : 0 < m) (hc : ∀ i : Fin m, O.normal i ≠ 0)
    (dist : ObstacleScenarioDist J ny) (y : EuclideanSpace ℝ (Fin ny))
    (d : EvarDualCert J) (h : J → ℝ) :
    EvarObstacleCertFeasible O dist y d h ↔
      d.Feasible h ∧ (∀ j, 0 ≤ h j) ∧
        ∀ j, ∃ i : Fin m, O.offset i ≤
          inner ℝ (O.normal i)
            (rigidMoveInv (dist.rot j) O.center (dist.trans j)
              (y + h j • O.rotatedUnitNormal (dist.rot j) i)) := by
  rw [evarObstacleCertFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hh ↦ forall_congr' fun j ↦
    O.exists_movedSafeSet_ray_iff_exists_face_ray hm hc (dist.rot j) (dist.trans j) y (hh j)

/-- Exact minimum attainment (`IsLeast`) for the conic EVaR safe-set distance reformulation
(Lemma 1, Eq. (12), `root.tex:391-508`). -/
theorem isLeast_lemma1_evar_reformulation {m ny : ℕ} {J : Type*} [Fintype J]
    (O : PolytopicObstacle m ny) (dist : ObstacleScenarioDist J ny)
    (hp_pos : ∀ j, 0 < dist.pmf j) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hm : 0 < m) (hc : ∀ i : Fin m, O.normal i ≠ 0) (y : EuclideanSpace ℝ (Fin ny)) :
    IsLeast {v : ℝ | ∃ (d : EvarDualCert J) (h : J → ℝ),
        EvarObstacleCertFeasible O dist y d h ∧ v = d.obj dist.pmf α}
      (finEVaR dist.pmf α
        fun j ↦ safeSetDist y (O.movedSafeSet (dist.rot j) (dist.trans j))) := by
  let hStar : J → ℝ := fun j ↦ safeSetDist y (O.movedSafeSet (dist.rot j) (dist.trans j))
  refine ⟨?_, ?_⟩
  · obtain ⟨d, hd, heq⟩ :=
      (isLeast_evarDualCert_finEVaR dist.isProbDist_pmf hp_pos hα hStar).1
    have hray : ∀ j : J, 0 ≤ hStar j ∧ ∃ i : Fin m,
        y + hStar j • O.rotatedUnitNormal (dist.rot j) i ∈
          O.movedSafeSet (dist.rot j) (dist.trans j) := fun j ↦
      (O.safeSetDist_movedSafeSet_le_iff_exists_ray hm hc (dist.rot j) (dist.trans j) y
        (hStar j)).mpr le_rfl
    exact ⟨d, hStar, ⟨hd, fun j ↦ (hray j).1, fun j ↦ (hray j).2⟩, heq⟩
  · rintro _ ⟨d, h, ⟨hd, hh_nn, hray⟩, rfl⟩
    have hle : ∀ j : J, hStar j ≤ h j := fun j ↦
      (O.safeSetDist_movedSafeSet_le_iff_exists_ray hm hc (dist.rot j) (dist.trans j) y
        (h j)).mp ⟨hh_nn j, hray j⟩
    exact finEVaR_le_evarDualCert_obj dist.isProbDist_pmf hp_pos hα (hd.of_le hle)

/-- Sublevel-set equivalence between the EVaR safe-set distance constraint and existence of a
feasible conic dual-ray certificate (Lemma 1, Eq. (12)). -/
theorem finEVaR_safeSetDist_le_iff_exists_cert {m ny : ℕ} {J : Type*} [Fintype J]
    (O : PolytopicObstacle m ny) (dist : ObstacleScenarioDist J ny)
    (hp_pos : ∀ j, 0 < dist.pmf j) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hm : 0 < m) (hc : ∀ i : Fin m, O.normal i ≠ 0) (y : EuclideanSpace ℝ (Fin ny))
    (ε : ℝ) :
    finEVaR dist.pmf α
        (fun j ↦ safeSetDist y (O.movedSafeSet (dist.rot j) (dist.trans j))) ≤ ε ↔
      ∃ (d : EvarDualCert J) (h : J → ℝ),
        EvarObstacleCertFeasible O dist y d h ∧ d.obj dist.pmf α ≤ ε := by
  have hleast := isLeast_lemma1_evar_reformulation O dist hp_pos hα hm hc y
  refine ⟨fun hle ↦ ?_, fun ⟨d, h, hfeas, hle⟩ ↦ (hleast.2 ⟨d, h, hfeas, rfl⟩).trans hle⟩
  obtain ⟨d, h, hfeas, heq⟩ := hleast.1
  exact ⟨d, h, hfeas, heq ▸ hle⟩

/-! ### One-layer conic MPC reformulation (Theorem 1, Eq. (17)) -/

/-- Horizon-indexed conic dual and safe-set ray certificate variables
`\mathcal{V} \setminus \{u\}` for the one-layer conic MPC program (Eq. (17),
`root.tex:514-542`). -/
@[ext]
structure MPC2Cert (L J : Type*) where
  /-- Stage- and obstacle-indexed conic dual variables
  `(η_{l,k}, β_{l,k}, s_{l,k}, v_{l,k}, z_{l,k})`. -/
  dual : ℕ → L → EvarDualCert J
  /-- Stage-, obstacle-, and scenario-indexed safe-set ray distances `h_{l,k}(j)`. -/
  h : ℕ → L → J → ℝ

/-- Feasibility of `(u, cert)` in the one-layer conic MPC program (Eq. (17),
`root.tex:515-542`, restoring Problem 1's terminal constraint Eq. (11f)). -/
def MPCProblem1.ConicFeasible {nx nu ny : ℕ} {L J : Type*} [Fintype L] [Fintype J]
    {m : L → ℕ} (prob : MPCProblem1 nx nu ny L J m) (t : ℕ) (x_t : Fin nx → ℝ)
    (u : ℕ → Fin nu → ℝ) (cert : MPC2Cert L J) : Prop :=
  (∀ k < prob.horizon,
    prob.sys.stateTraj x_t u k ∈ prob.stateSet ∧
    u k ∈ prob.controlSet ∧
    ∀ l : L,
      EvarObstacleCertFeasible (prob.obstacle l) (prob.scen l (t + k))
        (prob.sys.outputTraj x_t u k) (cert.dual k l) (cert.h k l) ∧
      (cert.dual k l).obj (prob.scen l (t + k)).pmf prob.alpha ≤ prob.eps l) ∧
  prob.sys.stateTraj x_t u prob.horizon ∈ prob.terminalSet

/-- Definitional unfolding of `MPCProblem1.ConicFeasible`. -/
theorem MPCProblem1.conicFeasible_def {nx nu ny : ℕ} {L J : Type*} [Fintype L] [Fintype J]
    {m : L → ℕ} (prob : MPCProblem1 nx nu ny L J m) (t : ℕ) (x_t : Fin nx → ℝ)
    (u : ℕ → Fin nu → ℝ) (cert : MPC2Cert L J) :
    prob.ConicFeasible t x_t u cert =
      ((∀ k < prob.horizon,
        prob.sys.stateTraj x_t u k ∈ prob.stateSet ∧
        u k ∈ prob.controlSet ∧
        ∀ l : L,
          EvarObstacleCertFeasible (prob.obstacle l) (prob.scen l (t + k))
            (prob.sys.outputTraj x_t u k) (cert.dual k l) (cert.h k l) ∧
          (cert.dual k l).obj (prob.scen l (t + k)).pmf prob.alpha ≤ prob.eps l) ∧
      prob.sys.stateTraj x_t u prob.horizon ∈ prob.terminalSet) := by
  rfl

@[simp, grind =]
lemma MPCProblem1.conicFeasible_iff {nx nu ny : ℕ} {L J : Type*} [Fintype L] [Fintype J]
    {m : L → ℕ} (prob : MPCProblem1 nx nu ny L J m) (t : ℕ) (x_t : Fin nx → ℝ)
    (u : ℕ → Fin nu → ℝ) (cert : MPC2Cert L J) :
    prob.ConicFeasible t x_t u cert ↔
      (∀ k < prob.horizon,
        prob.sys.stateTraj x_t u k ∈ prob.stateSet ∧
        u k ∈ prob.controlSet ∧
        ∀ l : L,
          EvarObstacleCertFeasible (prob.obstacle l) (prob.scen l (t + k))
            (prob.sys.outputTraj x_t u k) (cert.dual k l) (cert.h k l) ∧
          (cert.dual k l).obj (prob.scen l (t + k)).pmf prob.alpha ≤ prob.eps l) ∧
      prob.sys.stateTraj x_t u prob.horizon ∈ prob.terminalSet := by
  rfl

/-- Exact feasibility projection equivalence between the EVaR-constrained MPC (Problem 1, Eq. (11))
and the one-layer conic MPC (Theorem 1, Eq. (17), `root.tex:513-561`). -/
theorem mpc1_feasible_iff_exists_conicFeasible {nx nu ny : ℕ} {L J : Type*} [Fintype L]
    [Fintype J] {m : L → ℕ} (prob : MPCProblem1 nx nu ny L J m) (t : ℕ)
    (hp_pos : ∀ k < prob.horizon, ∀ (l : L) (j : J), 0 < (prob.scen l (t + k)).pmf j)
    (hα : prob.alpha ∈ Set.Ioo (0 : ℝ) 1) (hm : ∀ l : L, 0 < m l)
    (hc : ∀ (l : L) (i : Fin (m l)), (prob.obstacle l).normal i ≠ 0)
    (x_t : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    prob.Feasible t x_t u ↔ ∃ cert : MPC2Cert L J, prob.ConicFeasible t x_t u cert := by
  classical
  rw [prob.feasible_iff]
  constructor
  · rintro ⟨hstage, hterm⟩
    have hex : ∀ k (hk : k < prob.horizon) (l : L), ∃ dh : EvarDualCert J × (J → ℝ),
        EvarObstacleCertFeasible (prob.obstacle l) (prob.scen l (t + k))
          (prob.sys.outputTraj x_t u k) dh.1 dh.2 ∧
        dh.1.obj (prob.scen l (t + k)).pmf prob.alpha ≤ prob.eps l := fun k hk l ↦ by
      have hev := (hstage k hk).2.2 l
      rw [prob.scenarioSafeDist_def,
        finEVaR_safeSetDist_le_iff_exists_cert (prob.obstacle l) (prob.scen l (t + k))
          (hp_pos k hk l) hα (hm l) (hc l)] at hev
      obtain ⟨d, h, hfeas, hobj⟩ := hev
      exact ⟨(d, h), hfeas, hobj⟩
    let pick : ℕ → L → EvarDualCert J × (J → ℝ) := fun k l ↦
      if hk : k < prob.horizon then Classical.choose (hex k hk l)
      else (⟨0, 0, 0, 0, 0⟩, 0)
    refine ⟨⟨fun k l ↦ (pick k l).1, fun k l ↦ (pick k l).2⟩,
      ⟨fun k hk ↦ ⟨(hstage k hk).1, (hstage k hk).2.1, fun l ↦ ?_⟩, hterm⟩⟩
    dsimp [pick]
    rw [dite_eq_left hk]
    exact Classical.choose_spec (hex k hk l)
  · rintro ⟨cert, hstage, hterm⟩
    refine ⟨fun k hk ↦ ⟨(hstage k hk).1, (hstage k hk).2.1, fun l ↦ ?_⟩, hterm⟩
    rw [prob.scenarioSafeDist_def,
      finEVaR_safeSetDist_le_iff_exists_cert (prob.obstacle l) (prob.scen l (t + k))
        (hp_pos k hk l) hα (hm l) (hc l)]
    exact ⟨cert.dual k l, cert.h k l, (hstage k hk).2.2 l⟩

/-- Equality of attainable objective-value sets between Eq. (11) and Eq. (17). -/
theorem setOf_cost_mpc1_eq_conicFeasible {nx nu ny : ℕ} {L J : Type*} [Fintype L]
    [Fintype J] {m : L → ℕ} (prob : MPCProblem1 nx nu ny L J m) (t : ℕ)
    (hp_pos : ∀ k < prob.horizon, ∀ (l : L) (j : J), 0 < (prob.scen l (t + k)).pmf j)
    (hα : prob.alpha ∈ Set.Ioo (0 : ℝ) 1) (hm : ∀ l : L, 0 < m l)
    (hc : ∀ (l : L) (i : Fin (m l)), (prob.obstacle l).normal i ≠ 0)
    (x_t : Fin nx → ℝ) :
    {v : ℝ | ∃ u, prob.Feasible t x_t u ∧ v = prob.cost x_t u} =
      {v : ℝ | ∃ (u : ℕ → Fin nu → ℝ) (cert : MPC2Cert L J),
        prob.ConicFeasible t x_t u cert ∧ v = prob.cost x_t u} := by
  ext v
  simp only [Set.mem_ofPred_eq,
    mpc1_feasible_iff_exists_conicFeasible prob t hp_pos hα hm hc x_t]
  exact ⟨fun ⟨u, ⟨cert, hcert⟩, hv⟩ ↦ ⟨u, cert, hcert, hv⟩,
    fun ⟨u, cert, hcert, hv⟩ ↦ ⟨u, ⟨cert, hcert⟩, hv⟩⟩

/-- Optimal-value (`IsLeast`) equivalence between Eq. (11) and Eq. (17)
(`root.tex:513-561`). -/
theorem isLeast_cost_mpc1_iff_conicFeasible {nx nu ny : ℕ} {L J : Type*} [Fintype L]
    [Fintype J] {m : L → ℕ} (prob : MPCProblem1 nx nu ny L J m) (t : ℕ)
    (hp_pos : ∀ k < prob.horizon, ∀ (l : L) (j : J), 0 < (prob.scen l (t + k)).pmf j)
    (hα : prob.alpha ∈ Set.Ioo (0 : ℝ) 1) (hm : ∀ l : L, 0 < m l)
    (hc : ∀ (l : L) (i : Fin (m l)), (prob.obstacle l).normal i ≠ 0)
    (x_t : Fin nx → ℝ) (vStar : ℝ) :
    IsLeast {v : ℝ | ∃ u, prob.Feasible t x_t u ∧ v = prob.cost x_t u} vStar ↔
      IsLeast {v : ℝ | ∃ (u : ℕ → Fin nu → ℝ) (cert : MPC2Cert L J),
        prob.ConicFeasible t x_t u cert ∧ v = prob.cost x_t u} vStar := by
  rw [setOf_cost_mpc1_eq_conicFeasible prob t hp_pos hα hm hc x_t]

/-- Minimizer equivalence for a lifted solution `(u, cert)` of Eq. (17) (`root.tex:560`). -/
theorem conicFeasible_minimizer_iff {nx nu ny : ℕ} {L J : Type*} [Fintype L]
    [Fintype J] {m : L → ℕ} (prob : MPCProblem1 nx nu ny L J m) (t : ℕ)
    (hp_pos : ∀ k < prob.horizon, ∀ (l : L) (j : J), 0 < (prob.scen l (t + k)).pmf j)
    (hα : prob.alpha ∈ Set.Ioo (0 : ℝ) 1) (hm : ∀ l : L, 0 < m l)
    (hc : ∀ (l : L) (i : Fin (m l)), (prob.obstacle l).normal i ≠ 0)
    (x_t : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (cert : MPC2Cert L J) :
    (prob.ConicFeasible t x_t u cert ∧
        ∀ u' cert', prob.ConicFeasible t x_t u' cert' → prob.cost x_t u ≤ prob.cost x_t u') ↔
      prob.ConicFeasible t x_t u cert ∧
        ∀ u', prob.Feasible t x_t u' → prob.cost x_t u ≤ prob.cost x_t u' := by
  refine and_congr_right fun _ ↦ ⟨fun hmin u' hu' ↦ ?_, fun hmin u' cert' hu' ↦ ?_⟩
  · obtain ⟨cert', hcert'⟩ :=
      (mpc1_feasible_iff_exists_conicFeasible prob t hp_pos hα hm hc x_t u').mp hu'
    exact hmin u' cert' hcert'
  · exact hmin u' ((mpc1_feasible_iff_exists_conicFeasible prob t hp_pos hα hm hc x_t u').mpr
      ⟨cert', hu'⟩)

/-- Primal minimizer equivalence: `u` minimizes `prob.cost x_t` over Eq. (11) iff `u` extends to
a joint minimizer `(u, cert)` of Eq. (17) (`root.tex:560`). -/
theorem mpc1_minimizer_iff_exists_conicFeasible_minimizer {nx nu ny : ℕ} {L J : Type*}
    [Fintype L] [Fintype J] {m : L → ℕ} (prob : MPCProblem1 nx nu ny L J m) (t : ℕ)
    (hp_pos : ∀ k < prob.horizon, ∀ (l : L) (j : J), 0 < (prob.scen l (t + k)).pmf j)
    (hα : prob.alpha ∈ Set.Ioo (0 : ℝ) 1) (hm : ∀ l : L, 0 < m l)
    (hc : ∀ (l : L) (i : Fin (m l)), (prob.obstacle l).normal i ≠ 0)
    (x_t : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    (prob.Feasible t x_t u ∧
        ∀ u', prob.Feasible t x_t u' → prob.cost x_t u ≤ prob.cost x_t u') ↔
      ∃ cert : MPC2Cert L J, prob.ConicFeasible t x_t u cert ∧
        ∀ u' cert', prob.ConicFeasible t x_t u' cert' → prob.cost x_t u ≤ prob.cost x_t u' := by
  simp_rw [conicFeasible_minimizer_iff prob t hp_pos hα hm hc x_t u,
    mpc1_feasible_iff_exists_conicFeasible prob t hp_pos hα hm hc x_t u]
  exact ⟨fun ⟨⟨cert, hcert⟩, hmin⟩ ↦ ⟨cert, hcert, hmin⟩,
    fun ⟨cert, hcert, hmin⟩ ↦ ⟨⟨cert, hcert⟩, hmin⟩⟩

/-- Infimum optimal-value equality (`sInf`) between Eq. (11) and Eq. (17) on nonempty
bounded-below instances (`root.tex:513-561`). -/
theorem sInf_cost_mpc1_eq_conicFeasible {nx nu ny : ℕ} {L J : Type*} [Fintype L]
    [Fintype J] {m : L → ℕ} (prob : MPCProblem1 nx nu ny L J m) (t : ℕ)
    (hp_pos : ∀ k < prob.horizon, ∀ (l : L) (j : J), 0 < (prob.scen l (t + k)).pmf j)
    (hα : prob.alpha ∈ Set.Ioo (0 : ℝ) 1) (hm : ∀ l : L, 0 < m l)
    (hc : ∀ (l : L) (i : Fin (m l)), (prob.obstacle l).normal i ≠ 0)
    (x_t : Fin nx → ℝ) (hne : ∃ u, prob.Feasible t x_t u)
    (hbdd : BddBelow {v : ℝ | ∃ u, prob.Feasible t x_t u ∧ v = prob.cost x_t u}) :
    (∃ (u : ℕ → Fin nu → ℝ) (cert : MPC2Cert L J), prob.ConicFeasible t x_t u cert) ∧
      BddBelow {v : ℝ | ∃ (u : ℕ → Fin nu → ℝ) (cert : MPC2Cert L J),
        prob.ConicFeasible t x_t u cert ∧ v = prob.cost x_t u} ∧
      sInf {v : ℝ | ∃ u, prob.Feasible t x_t u ∧ v = prob.cost x_t u} =
        sInf {v : ℝ | ∃ (u : ℕ → Fin nu → ℝ) (cert : MPC2Cert L J),
          prob.ConicFeasible t x_t u cert ∧ v = prob.cost x_t u} := by
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨cert₀, hcert₀⟩ :=
    (mpc1_feasible_iff_exists_conicFeasible prob t hp_pos hα hm hc x_t u₀).mp hu₀
  have hset := setOf_cost_mpc1_eq_conicFeasible prob t hp_pos hα hm hc x_t
  exact ⟨⟨u₀, cert₀, hcert₀⟩, hset ▸ hbdd, congrArg sInf hset⟩

end Papers.arxiv_2011_11211
