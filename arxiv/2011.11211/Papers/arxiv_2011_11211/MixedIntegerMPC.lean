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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2011_11211.ProblemSetup

/-!
# Mixed-Integer Disjunctive Safe Sets, Task-Completion MPC, and Recursive Feasibility

Formalizes Subsections IV-B and IV-C (including Proposition 1) of Dixit, Ahmadi, and Burdick,
*Risk-Sensitive Motion Planning using Entropic Value-at-Risk*, ECC 2021 (`arXiv:2011.11211v1`):
1. **Subsection IV-B (Eqs. (20), (21))**: `faceRayLHS`, `SatisfiesSafeDisjunction`,
   `SatisfiesObstacleBigM`, soundness, exactness, and `M` bounds.
2. **Subsection IV-C (Eqs. (22)–(27))**: `psiTraj`, `SatisfiesTerminalBigM`, `TaskMPCProblem`,
   `TaskMPCCert`, `BigMMPCFeasible`, `TaskRelaxedMPCFeasible`, binary integrality, and true
   `finEVaR` safety soundness.
3. **Proposition 1**: `TaskMPCCert.shift`, `TaskMPCProblem.cost_shift`,
   `taskRelaxedMPCFeasible_shift`, `taskRelaxedMPCFeasible_future_of_zero`,
   `bigMMPCFeasible_shift`, and `bigMMPCFeasible_future_of_equilibrium`.

## Formalization Notes

* `root.tex` (`arXiv:2011.11211v1`), lines 581–704.
* Eq. (20) uses `O.rotatedUnitNormal R i`; Eq. (23) uses `+M (1 - \mu_k)`; Eq. (27) uses
  `-\ln(1 - \alpha)` and scenario-indexed `h_{l,k}(j)`; Proposition 1 holds unconditionally for
  `TaskRelaxedMPCFeasible` and within the `M`-envelope for `BigMMPCFeasible` (see `README.md`,
  `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2011_11211

open Metric Matrix ProbabilityTheory PaperLib.ProbabilityTheory.RiskEnvelope Set
open scoped BigOperators

/-! ### Disjunctive safe-set ray inequalities and Big-M reformulation -/

section DisjunctionBigM
variable {m ny : ℕ}

/-- Pullback half-space evaluation along the `i`-th rotated unit normal ray from `y`. -/
noncomputable def faceRayLHS (O : PolytopicObstacle m ny) (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (w y : EuclideanSpace ℝ (Fin ny)) (h : ℝ) (i : Fin m) : ℝ :=
  inner ℝ (O.normal i) (rigidMoveInv R O.center w (y + h • O.rotatedUnitNormal R i))
/-- Definitional unfolding of `faceRayLHS`. -/
theorem faceRayLHS_def (O : PolytopicObstacle m ny) (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (w y : EuclideanSpace ℝ (Fin ny)) (h : ℝ) : faceRayLHS O R w y h = fun i ↦
      inner ℝ (O.normal i) (rigidMoveInv R O.center w (y + h • O.rotatedUnitNormal R i)) := by rfl
/-- Pointwise evaluation of `faceRayLHS`. -/
@[simp, grind =] lemma faceRayLHS_apply (O : PolytopicObstacle m ny)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w y : EuclideanSpace ℝ (Fin ny)) (h : ℝ)
    (i : Fin m) : faceRayLHS O R w y h i =
      inner ℝ (O.normal i) (rigidMoveInv R O.center w (y + h • O.rotatedUnitNormal R i)) := by rfl

/-- Orthogonal pullback along `O.rotatedUnitNormal R i` adds `h * ‖O.normal i‖`. -/
theorem faceRayLHS_eq (O : PolytopicObstacle m ny) (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (w y : EuclideanSpace ℝ (Fin ny)) (h : ℝ) (i : Fin m) :
    faceRayLHS O R w y h i =
      inner ℝ (O.normal i) (rigidMoveInv R O.center w y) + h * ‖O.normal i‖ := by
  rw [faceRayLHS_apply, rigidMoveInv_apply, rigidMoveInv_apply, O.rotatedUnitNormal_apply]
  have hsplit : y + h • (‖O.normal i‖⁻¹ • Matrix.toEuclideanLin R.1 (O.normal i)) - O.center - w =
      (y - O.center - w) + (h * ‖O.normal i‖⁻¹) • Matrix.toEuclideanLin R.1 (O.normal i) := by
    rw [smul_smul]; abel
  rw [hsplit, map_add, map_smul, toEuclideanLin_transpose_mul_self_orthogonal,
    show Matrix.toEuclideanLin R.1ᵀ (y - O.center - w) + (h * ‖O.normal i‖⁻¹) • O.normal i +
      O.center = (Matrix.toEuclideanLin R.1ᵀ (y - O.center - w) + O.center) +
        (h * ‖O.normal i‖⁻¹) • O.normal i by abel,
    inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rcases eq_or_ne ‖O.normal i‖ 0 with h0 | hne <;> [simp [h0]; (congr 1; field_simp [hne])]

/-- Disjunctive safe-set ray predicate `∃ i, O.offset i ≤ faceRayLHS O R w y h i`. -/
def SatisfiesSafeDisjunction (O : PolytopicObstacle m ny)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w y : EuclideanSpace ℝ (Fin ny)) (h : ℝ) : Prop :=
  ∃ i : Fin m, O.offset i ≤ faceRayLHS O R w y h i
/-- Definitional unfolding of `SatisfiesSafeDisjunction`. -/
theorem satisfiesSafeDisjunction_def (O : PolytopicObstacle m ny)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w y : EuclideanSpace ℝ (Fin ny)) (h : ℝ) :
    SatisfiesSafeDisjunction O R w y h =
      ∃ i : Fin m, O.offset i ≤ faceRayLHS O R w y h i := by rfl
/-- Equivalence characterization of `SatisfiesSafeDisjunction`. -/
@[simp, grind =] lemma satisfiesSafeDisjunction_iff {O : PolytopicObstacle m ny}
    {R : Matrix.orthogonalGroup (Fin ny) ℝ} {w y : EuclideanSpace ℝ (Fin ny)} {h : ℝ} :
    SatisfiesSafeDisjunction O R w y h ↔
      ∃ i : Fin m, O.offset i ≤ faceRayLHS O R w y h i := by rfl

/-- Nonnegative ray length `h` satisfying `SatisfiesSafeDisjunction` bounds `safeSetDist`. -/
theorem safeSetDist_movedSafeSet_le_of_satisfiesSafeDisjunction {O : PolytopicObstacle m ny}
    {R : Matrix.orthogonalGroup (Fin ny) ℝ} {w y : EuclideanSpace ℝ (Fin ny)} {h : ℝ}
    (hdisj : SatisfiesSafeDisjunction O R w y h) (hh : 0 ≤ h) (hc : ∀ i : Fin m, O.normal i ≠ 0) :
    safeSetDist y (O.movedSafeSet R w) ≤ h := by
  obtain ⟨i, hi⟩ := satisfiesSafeDisjunction_iff.mp hdisj
  let z : EuclideanSpace ℝ (Fin ny) := y + h • O.rotatedUnitNormal R i
  have hz : z ∈ O.movedSafeSet R w :=
    (O.mem_movedSafeSet_iff R w z).mpr ⟨i, by simpa [z, faceRayLHS_apply] using hi⟩
  have hdist : dist y z = h := by
    rw [dist_eq_norm, show y - z = -(h • O.rotatedUnitNormal R i) by dsimp [z]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hh, O.norm_rotatedUnitNormal R (hc i), mul_one]
  rw [safeSetDist_apply, ← hdist]
  exact Metric.infDist_le_dist_of_mem hz

/-- Binary Big-M reformulation of `SatisfiesSafeDisjunction` over `γ : Fin m → ℝ`. -/
def SatisfiesObstacleBigM (O : PolytopicObstacle m ny) (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (w y : EuclideanSpace ℝ (Fin ny)) (h M : ℝ) (γ : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, Optimization.IsBinary (γ i)) ∧
    (∀ i : Fin m, O.offset i - M * γ i ≤ faceRayLHS O R w y h i) ∧ ∑ i : Fin m, γ i ≤ (m : ℝ) - 1
/-- Definitional unfolding of `SatisfiesObstacleBigM`. -/
theorem satisfiesObstacleBigM_def (O : PolytopicObstacle m ny)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w y : EuclideanSpace ℝ (Fin ny)) (h M : ℝ)
    (γ : Fin m → ℝ) : SatisfiesObstacleBigM O R w y h M γ =
      ((∀ i : Fin m, Optimization.IsBinary (γ i)) ∧
        (∀ i : Fin m, O.offset i - M * γ i ≤ faceRayLHS O R w y h i) ∧
        ∑ i : Fin m, γ i ≤ (m : ℝ) - 1) := by rfl
/-- Equivalence characterization of `SatisfiesObstacleBigM`. -/
@[simp, grind =] lemma satisfiesObstacleBigM_iff {O : PolytopicObstacle m ny}
    {R : Matrix.orthogonalGroup (Fin ny) ℝ} {w y : EuclideanSpace ℝ (Fin ny)}
    {h M : ℝ} {γ : Fin m → ℝ} : SatisfiesObstacleBigM O R w y h M γ ↔
      (∀ i : Fin m, Optimization.IsBinary (γ i)) ∧
        (∀ i : Fin m, O.offset i - M * γ i ≤ faceRayLHS O R w y h i) ∧
        ∑ i : Fin m, γ i ≤ (m : ℝ) - 1 := by rfl

/-- Every `SatisfiesObstacleBigM` certificate activates at least one face with `γ i = 0`. -/
theorem exists_eq_zero_of_satisfiesObstacleBigM {O : PolytopicObstacle m ny}
    {R : Matrix.orthogonalGroup (Fin ny) ℝ} {w y : EuclideanSpace ℝ (Fin ny)}
    {h M : ℝ} {γ : Fin m → ℝ} (hBM : SatisfiesObstacleBigM O R w y h M γ) :
    ∃ i : Fin m, γ i = 0 := by
  rcases satisfiesObstacleBigM_iff.mp hBM with ⟨hbin, _, hsum⟩
  by_contra hno; push Not at hno
  linarith [show ∑ i : Fin m, γ i = (m : ℝ) by
    simp [fun i ↦ (hbin i).eq_one_of_ne_zero (hno i)]]

/-- Unconditional soundness of `SatisfiesObstacleBigM` for every `M : ℝ`. -/
theorem satisfiesObstacleBigM_imp_disjunction {O : PolytopicObstacle m ny}
    {R : Matrix.orthogonalGroup (Fin ny) ℝ} {w y : EuclideanSpace ℝ (Fin ny)}
    {h M : ℝ} {γ : Fin m → ℝ} (hBM : SatisfiesObstacleBigM O R w y h M γ) :
    SatisfiesSafeDisjunction O R w y h := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_zero_of_satisfiesObstacleBigM hBM
  exact satisfiesSafeDisjunction_iff.mpr ⟨i₀, by simpa [hi₀] using hBM.2.1 i₀⟩

/-- Completeness of `SatisfiesObstacleBigM` when `M` upper-bounds every face violation. -/
theorem exists_satisfiesObstacleBigM_of_disjunction {O : PolytopicObstacle m ny}
    {R : Matrix.orthogonalGroup (Fin ny) ℝ} {w y : EuclideanSpace ℝ (Fin ny)} {h M : ℝ}
    (hdisj : SatisfiesSafeDisjunction O R w y h)
    (hM : ∀ i : Fin m, O.offset i - faceRayLHS O R w y h i ≤ M) :
    ∃ γ : Fin m → ℝ, SatisfiesObstacleBigM O R w y h M γ := by
  obtain ⟨i₀, hi₀⟩ := satisfiesSafeDisjunction_iff.mp hdisj
  refine ⟨fun i ↦ if i = i₀ then 0 else 1,
    satisfiesObstacleBigM_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩⟩
  · split_ifs <;> [exact Optimization.isBinary_zero; exact Optimization.isBinary_one]
  · split_ifs with h_eq <;> [(subst h_eq; linarith); linarith [hM i]]
  · have hpart : (∑ i : Fin m, if i = i₀ then (0 : ℝ) else 1) +
        (∑ i : Fin m, if i = i₀ then (1 : ℝ) else 0) = (m : ℝ) := by
      rw [← Finset.sum_add_distrib]
      simp [show ∀ i : Fin m, (if i = i₀ then (0 : ℝ) else 1) + (if i = i₀ then 1 else 0) = 1
        from fun _ ↦ by split_ifs <;> ring]
    linarith [show (∑ i : Fin m, if i = i₀ then (1 : ℝ) else 0) = 1 by simp]

/-- Exactness of `SatisfiesObstacleBigM` when `M` upper-bounds all face violations. -/
theorem exists_satisfiesObstacleBigM_iff {O : PolytopicObstacle m ny}
    {R : Matrix.orthogonalGroup (Fin ny) ℝ} {w y : EuclideanSpace ℝ (Fin ny)} {h M : ℝ}
    (hM : ∀ i : Fin m, O.offset i - faceRayLHS O R w y h i ≤ M) :
    (∃ γ : Fin m → ℝ, SatisfiesObstacleBigM O R w y h M γ) ↔ SatisfiesSafeDisjunction O R w y h :=
  ⟨fun ⟨_, hγ⟩ ↦ satisfiesObstacleBigM_imp_disjunction hγ,
    fun hdisj ↦ exists_satisfiesObstacleBigM_of_disjunction hdisj hM⟩

/-- Explicit norm bound on face violations from `‖y‖ ≤ B_y` and `0 ≤ h`. -/
theorem sub_faceRayLHS_le_of_norm_le (O : PolytopicObstacle m ny)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w y : EuclideanSpace ℝ (Fin ny))
    {B_y h : ℝ} (hy : ‖y‖ ≤ B_y) (hh : 0 ≤ h) (i : Fin m) :
    O.offset i - faceRayLHS O R w y h i ≤
      O.offset i + ‖O.normal i‖ * (B_y + 2 * ‖O.center‖ + ‖w‖) := by
  rw [faceRayLHS_eq]
  have htr : ‖Matrix.toEuclideanLin R.1ᵀ (y - O.center - w)‖ = ‖y - O.center - w‖ := by
    simpa only [norm_toEuclideanLin_orthogonal] using
      congrArg norm (toEuclideanLin_self_mul_transpose_orthogonal R (y - O.center - w))
  have hinv : ‖rigidMoveInv R O.center w y‖ ≤ B_y + 2 * ‖O.center‖ + ‖w‖ := by
    rw [rigidMoveInv_apply]
    linarith [norm_add_le (Matrix.toEuclideanLin R.1ᵀ (y - O.center - w)) O.center,
      norm_sub_le (y - O.center) w, norm_sub_le y O.center]
  have hcs : -inner ℝ (O.normal i) (rigidMoveInv R O.center w y) ≤
      ‖O.normal i‖ * (B_y + 2 * ‖O.center‖ + ‖w‖) := by
    rw [← inner_neg_left]
    exact (real_inner_le_norm _ _).trans (by
      rw [norm_neg]; exact mul_le_mul_of_nonneg_left hinv (norm_nonneg _))
  linarith [mul_nonneg hh (norm_nonneg (O.normal i))]

end DisjunctionBigM

/-! ### Discrete task-completion rollout and terminal Big-M box constraint -/

/-- Discrete task-completion state trajectory rolled out via `\psi_{k+1} = \psi_k - \mu_k`. -/
def psiTraj (ψ₀ : ℝ) (μ : ℕ → ℝ) : ℕ → ℝ := Nat.rec ψ₀ (fun k ψk ↦ ψk - μ k)
/-- Definitional unfolding of `psiTraj`. -/
theorem psiTraj_def (ψ₀ : ℝ) (μ : ℕ → ℝ) : psiTraj ψ₀ μ = Nat.rec ψ₀ fun k ψk ↦ ψk - μ k := by rfl
/-- Initial value `psiTraj ψ₀ μ 0 = ψ₀`. -/
@[simp, grind =] lemma psiTraj_zero (ψ₀ : ℝ) (μ : ℕ → ℝ) : psiTraj ψ₀ μ 0 = ψ₀ := by rfl
/-- One-step update `psiTraj ψ₀ μ (k + 1) = psiTraj ψ₀ μ k - μ k`. -/
@[simp, grind =] lemma psiTraj_succ (ψ₀ : ℝ) (μ : ℕ → ℝ) (k : ℕ) :
    psiTraj ψ₀ μ (k + 1) = psiTraj ψ₀ μ k - μ k := by rfl

/-- Telescoping sum formula `psiTraj ψ₀ μ k = ψ₀ - ∑ t ∈ range k, μ t`. -/
theorem psiTraj_eq_sub_sum (ψ₀ : ℝ) (μ : ℕ → ℝ) (k : ℕ) :
    psiTraj ψ₀ μ k = ψ₀ - ∑ t ∈ Finset.range k, μ t := by
  induction k with
  | zero => simp
  | succ k ih => rw [psiTraj_succ, ih, Finset.sum_range_succ]; ring

/-- Automatic binary integrality of `psiTraj ψ₀ μ k` under `[0, 1]` bounds and binary inputs. -/
theorem isBinary_psiTraj {ψ₀ : ℝ} {μ : ℕ → ℝ} {K : ℕ} (hψ₀ : Optimization.IsBinary ψ₀)
    (hμ : ∀ k < K, Optimization.IsBinary (μ k))
    (hbound : ∀ k ≤ K, 0 ≤ psiTraj ψ₀ μ k ∧ psiTraj ψ₀ μ k ≤ 1) :
    ∀ k ≤ K, Optimization.IsBinary (psiTraj ψ₀ μ k) := by
  intro k hk
  induction k with
  | zero => simpa using hψ₀
  | succ k ih =>
    have hnn : 0 ≤ psiTraj ψ₀ μ (k + 1) := (hbound (k + 1) hk).1
    rw [psiTraj_succ] at hnn ⊢
    rcases ih (Nat.le_of_succ_le hk) with h0 | h1 <;>
      rcases hμ k (Nat.lt_of_succ_le hk) with hm0 | hm1
    · rw [h0, hm0, sub_zero]; exact Optimization.isBinary_zero
    · exfalso; linarith
    · rw [h1, hm0, sub_zero]; exact Optimization.isBinary_one
    · rw [h1, hm1, sub_self]; exact Optimization.isBinary_zero

/-- Post-completion invariance when `ψ₀ = 0`: all `μ k` (`k < K`) and `psiTraj ψ₀ μ k` vanish. -/
theorem psiTraj_eq_zero_of_init_zero {ψ₀ : ℝ} {μ : ℕ → ℝ} {K : ℕ} (hψ₀ : ψ₀ = 0)
    (hμ : ∀ k < K, Optimization.IsBinary (μ k))
    (hbound : ∀ k ≤ K, 0 ≤ psiTraj ψ₀ μ k ∧ psiTraj ψ₀ μ k ≤ 1) :
    (∀ k < K, μ k = 0) ∧ ∀ k ≤ K, psiTraj ψ₀ μ k = 0 := by
  have hK_nn : 0 ≤ psiTraj ψ₀ μ K := (hbound K le_rfl).1
  rw [psiTraj_eq_sub_sum, hψ₀, zero_sub, neg_nonneg] at hK_nn
  have hnn : ∀ t ∈ Finset.range K, 0 ≤ μ t := fun t ht ↦ (hμ t (Finset.mem_range.mp ht)).nonneg
  have hμ0 : ∀ k < K, μ k = 0 := fun k hk ↦ (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm hK_nn (Finset.sum_nonneg hnn)) k (Finset.mem_range.mpr hk)
  refine ⟨hμ0, fun k hk ↦ ?_⟩
  rw [psiTraj_eq_sub_sum, hψ₀, Finset.sum_eq_zero fun t ht ↦
    hμ0 t (lt_of_lt_of_le (Finset.mem_range.mp ht) hk), sub_zero]

/-- Unique completion step `k₀ : Fin K` (`μ k₀.1 = 1`) when `ψ₀ = 1` and `psiTraj 1 μ K = 0`. -/
theorem pos_and_existsUnique_mu_eq_one_of_init_one {ψ₀ : ℝ} {μ : ℕ → ℝ} {K : ℕ}
    (hψ₀ : ψ₀ = 1) (hK0 : psiTraj ψ₀ μ K = 0) (hμ : ∀ k < K, Optimization.IsBinary (μ k)) :
    0 < K ∧ ∃! k₀ : Fin K, μ k₀.1 = 1 := by
  have hK_pos : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; norm_num [hψ₀] at hK0
  have hsum : ∑ k : Fin K, μ k.1 = 1 := by
    rw [Fin.sum_univ_eq_sum_range]; have h := hK0; rw [psiTraj_eq_sub_sum, hψ₀] at h; linarith
  have hex : ∃ k₀ : Fin K, μ k₀.1 = 1 := by
    by_contra hno; push Not at hno
    linarith [show ∑ k : Fin K, μ k.1 = 0 by
      simp [fun k : Fin K ↦ (hμ k.1 k.2).eq_zero_of_ne_one (hno k)]]
  obtain ⟨k₀, hk₀⟩ := hex
  refine ⟨hK_pos, k₀, hk₀, fun k₁ hk₁ ↦ ?_⟩
  by_contra hne
  linarith [Finset.add_le_sum (fun k _ ↦ (hμ k.1 k.2).nonneg)
    (Finset.mem_univ k₁) (Finset.mem_univ k₀) hne]

/-- Step-function profile of `psiTraj` around the unique completion step when `ψ₀ = 1`. -/
theorem exists_completion_step_profile_of_init_one {ψ₀ : ℝ} {μ : ℕ → ℝ} {K : ℕ}
    (hψ₀ : ψ₀ = 1) (hK0 : psiTraj ψ₀ μ K = 0) (hμ : ∀ k < K, Optimization.IsBinary (μ k)) :
    ∃ k₀ : Fin K, μ k₀.1 = 1 ∧ (∀ k : Fin K, k ≠ k₀ → μ k.1 = 0) ∧
      (∀ k ≤ k₀.1, psiTraj ψ₀ μ k = 1) ∧ ∀ k, k₀.1 < k → k ≤ K → psiTraj ψ₀ μ k = 0 := by
  obtain ⟨_, k₀, hk₀, huniq⟩ := pos_and_existsUnique_mu_eq_one_of_init_one hψ₀ hK0 hμ
  have hother : ∀ k : Fin K, k ≠ k₀ → μ k.1 = 0 := fun k hne ↦
    (hμ k.1 k.2).eq_zero_of_ne_one fun h1 ↦ hne (huniq k h1)
  refine ⟨k₀, hk₀, hother, fun k hk ↦ ?_, fun k hgt hle ↦ ?_⟩
  · rw [psiTraj_eq_sub_sum, hψ₀, Finset.sum_eq_zero, sub_zero]
    intro t ht
    have ht_lt : t < k₀.1 := lt_of_lt_of_le (Finset.mem_range.mp ht) hk
    exact hother ⟨t, lt_trans ht_lt k₀.2⟩ (Fin.ne_of_val_ne ht_lt.ne)
  · rw [psiTraj_eq_sub_sum, hψ₀, Finset.sum_eq_single k₀.1, hk₀, sub_self]
    · exact fun t ht hne ↦ hother ⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) hle⟩
        (Fin.ne_of_val_ne hne)
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr hgt))

/-- Terminal Big-M box constraint enforcing `x_next = x_des` at `μ_k = 1` and `[-M, M]` at `0`. -/
def SatisfiesTerminalBigM {nx : ℕ} (x_next x_des : Fin nx → ℝ) (M μ_k : ℝ) : Prop :=
  (∀ r : Fin nx, x_next r - x_des r ≤ M * (1 - μ_k)) ∧
    ∀ r : Fin nx, -(x_next r - x_des r) ≤ M * (1 - μ_k)
/-- Definitional unfolding of `SatisfiesTerminalBigM`. -/
theorem satisfiesTerminalBigM_def {nx : ℕ} (x_next x_des : Fin nx → ℝ) (M μ_k : ℝ) :
    SatisfiesTerminalBigM x_next x_des M μ_k =
      ((∀ r : Fin nx, x_next r - x_des r ≤ M * (1 - μ_k)) ∧
        ∀ r : Fin nx, -(x_next r - x_des r) ≤ M * (1 - μ_k)) := by rfl
/-- Equivalence characterization of `SatisfiesTerminalBigM`. -/
@[simp, grind =] lemma satisfiesTerminalBigM_iff {nx : ℕ} {x_next x_des : Fin nx → ℝ}
    {M μ_k : ℝ} : SatisfiesTerminalBigM x_next x_des M μ_k ↔
      (∀ r : Fin nx, x_next r - x_des r ≤ M * (1 - μ_k)) ∧
        ∀ r : Fin nx, -(x_next r - x_des r) ≤ M * (1 - μ_k) := by rfl

/-- At `μ_k = 1`, `SatisfiesTerminalBigM x_next x_des M 1` holds iff `x_next = x_des`. -/
theorem satisfiesTerminalBigM_one_iff {nx : ℕ} (x_next x_des : Fin nx → ℝ) (M : ℝ) :
    SatisfiesTerminalBigM x_next x_des M 1 ↔ x_next = x_des := by
  rw [satisfiesTerminalBigM_iff, sub_self, mul_zero, funext_iff]
  exact ⟨fun ⟨h1, h2⟩ r ↦ by linarith [h1 r, h2 r],
    fun h ↦ ⟨fun r ↦ by linarith [h r], fun r ↦ by linarith [h r]⟩⟩

/-- At `μ_k = 0`, `SatisfiesTerminalBigM` holds iff all coordinates lie within `M` of `x_des`. -/
theorem satisfiesTerminalBigM_zero_iff {nx : ℕ} (x_next x_des : Fin nx → ℝ) (M : ℝ) :
    SatisfiesTerminalBigM x_next x_des M 0 ↔ ∀ r : Fin nx, |x_next r - x_des r| ≤ M := by
  rw [satisfiesTerminalBigM_iff, sub_zero, mul_one, ← forall_and]
  exact forall_congr' fun r ↦ by
    rw [abs_le]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩

/-! ### Mixed-integer conic task-completion MPC program and EVaR soundness -/

/-- Mixed-integer conic receding-horizon motion-planning problem with discrete task completion. -/
structure TaskMPCProblem (nx nu ny : ℕ) (L J : Type*) [Fintype L] [Fintype J] (m : L → ℕ) where
  /-- Discrete-time LTI system `(A, B, C, D)`. -/
  sys : LinearOutputSystem nx nu ny
  /-- Reference polytopic obstacles indexed by `l : L`. -/
  obstacle : ∀ l : L, PolytopicObstacle (m l) ny
  /-- Time-indexed obstacle rotation-translation scenario distributions. -/
  scen : L → ℕ → ObstacleScenarioDist J ny
  /-- Admissible state constraint set in `ℝ^{nx}`. -/
  stateSet : Set (Fin nx → ℝ)
  /-- Admissible control constraint set in `ℝ^{nu}`. -/
  controlSet : Set (Fin nu → ℝ)
  /-- Stage control cost `r : ℝ^{nu} → ℝ`. -/
  controlCost : (Fin nu → ℝ) → ℝ
  /-- Prediction horizon `K ∈ ℕ`. -/
  horizon : ℕ
  /-- EVaR confidence parameter `α ∈ (0, 1)`. -/
  alpha : ℝ
  /-- Per-obstacle EVaR risk budget `ε_l`. -/
  eps : L → ℝ
  /-- Big-M relaxation constant `M`. -/
  bigM : ℝ

/-- Decision variable certificate `(u, μ, dual, h, γ)` for `TaskMPCProblem`. -/
@[ext]
structure TaskMPCCert (nu : ℕ) (L J : Type*) (m : L → ℕ) where
  /-- Open-loop control input sequence `u_k ∈ ℝ^{nu}`. -/
  u : ℕ → Fin nu → ℝ
  /-- Discrete task-completion input sequence `μ_k ∈ {0, 1}`. -/
  μ : ℕ → ℝ
  /-- Stage- and obstacle-indexed conic EVaR dual variables `(η, β, s, v, z)`. -/
  dual : ℕ → L → EvarDualCert J
  /-- Stage-, obstacle-, and scenario-indexed ray distance bounds `h_{l, k}(j)`. -/
  h : ℕ → L → J → ℝ
  /-- Stage-, obstacle-, scenario-, and face-indexed binary Big-M variables `γ_{i, l, k}(j)`. -/
  γ : ℕ → ∀ l : L, J → Fin (m l) → ℝ

/-- Shifted MPC certificate appending zero control, zero `μ`, and zero dual/slack variables. -/
def TaskMPCCert.shift {nu : ℕ} {L J : Type*} {m : L → ℕ}
    (c : TaskMPCCert nu L J m) (K : ℕ) : TaskMPCCert nu L J m where
  u k := if k + 1 < K then c.u (k + 1) else 0
  μ k := if k + 1 < K then c.μ (k + 1) else 0
  dual k l := if k + 1 < K then c.dual (k + 1) l else ⟨0, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
  h k l j := if k + 1 < K then c.h (k + 1) l j else 0
  γ k l j i := if k + 1 < K then c.γ (k + 1) l j i else 0
/-- Definitional unfolding of `TaskMPCCert.shift`. -/
theorem TaskMPCCert.shift_def {nu : ℕ} {L J : Type*} {m : L → ℕ}
    (c : TaskMPCCert nu L J m) (K : ℕ) : c.shift K =
      ⟨fun k ↦ if k + 1 < K then c.u (k + 1) else 0,
       fun k ↦ if k + 1 < K then c.μ (k + 1) else 0,
       fun k l ↦ if k + 1 < K then c.dual (k + 1) l else ⟨0, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩,
       fun k l j ↦ if k + 1 < K then c.h (k + 1) l j else 0,
       fun k l j i ↦ if k + 1 < K then c.γ (k + 1) l j i else 0⟩ := by rfl
/-- Shifted control input `(c.shift K).u k`. -/
@[simp, grind =] lemma TaskMPCCert.shift_u {nu : ℕ} {L J : Type*} {m : L → ℕ}
    (c : TaskMPCCert nu L J m) (K k : ℕ) :
    (c.shift K).u k = if k + 1 < K then c.u (k + 1) else 0 := by rfl
/-- Shifted discrete completion input `(c.shift K).μ k`. -/
@[simp, grind =] lemma TaskMPCCert.shift_μ {nu : ℕ} {L J : Type*} {m : L → ℕ}
    (c : TaskMPCCert nu L J m) (K k : ℕ) :
    (c.shift K).μ k = if k + 1 < K then c.μ (k + 1) else 0 := by rfl

/-- State trajectory alignment under `c.shift K` for `k ≤ K - 1`. -/
theorem stateTraj_shift_eq {nx nu ny : ℕ} {L J : Type*} {m : L → ℕ}
    (sys : LinearOutputSystem nx nu ny) (x_t : Fin nx → ℝ) (c : TaskMPCCert nu L J m)
    (K k : ℕ) (hk : k ≤ K - 1) : sys.stateTraj (sys.A *ᵥ x_t + sys.B *ᵥ c.u 0) (c.shift K).u k =
      sys.stateTraj x_t c.u (k + 1) := by
  induction k with
  | zero => rw [sys.stateTraj_zero, sys.stateTraj_succ, sys.stateTraj_zero]
  | succ k ih =>
    rw [sys.stateTraj_succ, ih (by omega), sys.stateTraj_succ]; simp [show k + 1 < K by omega]

/-- Discrete completion trajectory alignment under `c.shift K` for `k ≤ K - 1`. -/
theorem psiTraj_shift_eq {nu : ℕ} {L J : Type*} {m : L → ℕ} (ψ₀ : ℝ) (c : TaskMPCCert nu L J m)
    (K k : ℕ) (hk : k ≤ K - 1) :
    psiTraj (psiTraj ψ₀ c.μ 1) (c.shift K).μ k = psiTraj ψ₀ c.μ (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [psiTraj_succ, ih (by omega), psiTraj_succ]; simp [show k + 1 < K by omega]

private lemma outputTraj_shift_eq {nx nu ny : ℕ} {L J : Type*} {m : L → ℕ}
    (sys : LinearOutputSystem nx nu ny) (x_t : Fin nx → ℝ) (c : TaskMPCCert nu L J m)
    {K k : ℕ} (hk1 : k + 1 < K) : sys.outputTraj (sys.A *ᵥ x_t + sys.B *ᵥ c.u 0) (c.shift K).u k =
      sys.outputTraj x_t c.u (k + 1) := by
  rw [sys.outputTraj_apply, sys.outputTraj_apply, stateTraj_shift_eq sys x_t c K k (by omega)]
  simp [hk1]

private lemma shift_discrete_invariants {nu : ℕ} {L J : Type*} {m : L → ℕ} {ψ₀ : ℝ}
    {c : TaskMPCCert nu L J m} {K : ℕ} (hK : 0 < K) (hψ₀ : Optimization.IsBinary ψ₀)
    (hμ : ∀ k < K, Optimization.IsBinary (c.μ k))
    (hbound : ∀ k ≤ K, 0 ≤ psiTraj ψ₀ c.μ k ∧ psiTraj ψ₀ c.μ k ≤ 1)
    (hK0 : psiTraj ψ₀ c.μ K = 0) :
    psiTraj (psiTraj ψ₀ c.μ 1) (c.shift K).μ (K - 1) = 0 ∧
      Optimization.IsBinary (psiTraj ψ₀ c.μ 1) ∧
      (∀ k < K, Optimization.IsBinary ((c.shift K).μ k)) ∧
      (∀ k ≤ K, 0 ≤ psiTraj (psiTraj ψ₀ c.μ 1) (c.shift K).μ k ∧
        psiTraj (psiTraj ψ₀ c.μ 1) (c.shift K).μ k ≤ 1) ∧
      psiTraj (psiTraj ψ₀ c.μ 1) (c.shift K).μ K = 0 := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_one.mpr hK
  have htail : psiTraj (psiTraj ψ₀ c.μ 1) (c.shift (K' + 1)).μ K' = 0 := by
    rw [psiTraj_shift_eq ψ₀ c (K' + 1) K' le_rfl, hK0]
  have hK_psi : psiTraj (psiTraj ψ₀ c.μ 1) (c.shift (K' + 1)).μ (K' + 1) = 0 := by
    rw [psiTraj_succ, htail]; simp
  refine ⟨htail, isBinary_psiTraj hψ₀ hμ hbound 1 hK, fun k _ ↦ ?_, fun k hk ↦ ?_, hK_psi⟩
  · simp only [TaskMPCCert.shift_μ]
    split_ifs with hk1 <;> [exact hμ (k + 1) hk1; exact Optimization.isBinary_zero]
  · rcases lt_or_eq_of_le hk with hk_lt | rfl
    · rw [psiTraj_shift_eq ψ₀ c (K' + 1) k (by omega)]; exact hbound (k + 1) (by omega)
    · rw [hK_psi]; exact ⟨le_rfl, zero_le_one⟩

section TaskMPC
variable {nx nu ny : ℕ} {L J : Type*} [Fintype L] [Fintype J] {m : L → ℕ}

/-- Task-completion MPC objective `∑_{k=0}^{K-1} (r(u_k) + ψ_k)`. -/
def TaskMPCProblem.cost (P : TaskMPCProblem nx nu ny L J m) (ψ₀ : ℝ) (c : TaskMPCCert nu L J m) :
    ℝ := ∑ k ∈ Finset.range P.horizon, (P.controlCost (c.u k) + psiTraj ψ₀ c.μ k)
/-- Definitional unfolding of `TaskMPCProblem.cost`. -/
theorem TaskMPCProblem.cost_def (P : TaskMPCProblem nx nu ny L J m) (ψ₀ : ℝ)
    (c : TaskMPCCert nu L J m) : P.cost ψ₀ c =
      ∑ k ∈ Finset.range P.horizon, (P.controlCost (c.u k) + psiTraj ψ₀ c.μ k) := by rfl
/-- Pointwise evaluation of `TaskMPCProblem.cost`. -/
@[simp, grind =] lemma TaskMPCProblem.cost_apply (P : TaskMPCProblem nx nu ny L J m) (ψ₀ : ℝ)
    (c : TaskMPCCert nu L J m) : P.cost ψ₀ c =
      ∑ k ∈ Finset.range P.horizon, (P.controlCost (c.u k) + psiTraj ψ₀ c.μ k) := by rfl

/-- Per-stage, per-obstacle Big-M conic and disjunctive constraint block with slack `M_k`. -/
def TaskMPCProblem.StageBigMConic (P : TaskMPCProblem nx nu ny L J m) (τ : ℕ)
    (y : EuclideanSpace ℝ (Fin ny)) (M_k : ℝ) (l : L) (d : EvarDualCert J) (h : J → ℝ)
    (γ : J → Fin (m l) → ℝ) : Prop :=
  d.obj (P.scen l τ).pmf P.alpha ≤ P.eps l + M_k ∧ 0 ≤ d.beta + M_k ∧
    ∀ j : J, h j ≤ d.eta - d.v j + M_k ∧ (∑ i' : Fin (m l), γ j i') ≤ (m l : ℝ) - 1 + M_k ∧
      -M_k ≤ d.beta + d.z j ∧ d.beta + d.z j ≤ M_k ∧ 0 ≤ h j + M_k ∧
      ProperCone.expTriple (d.s j + M_k) (d.v j) (d.z j) ∈ paperDualExpCone ∧
      ∀ i : Fin (m l), Optimization.IsBinary (γ j i) ∧ (P.obstacle l).offset i - P.bigM * γ j i ≤
        faceRayLHS (P.obstacle l) ((P.scen l τ).rot j) ((P.scen l τ).trans j) y (h j) i + M_k
/-- Definitional unfolding of `TaskMPCProblem.StageBigMConic`. -/
theorem TaskMPCProblem.stageBigMConic_def (P : TaskMPCProblem nx nu ny L J m) (τ : ℕ)
    (y : EuclideanSpace ℝ (Fin ny)) (M_k : ℝ) (l : L) (d : EvarDualCert J) (h : J → ℝ)
    (γ : J → Fin (m l) → ℝ) : P.StageBigMConic τ y M_k l d h γ =
      (d.obj (P.scen l τ).pmf P.alpha ≤ P.eps l + M_k ∧ 0 ≤ d.beta + M_k ∧
        ∀ j : J, h j ≤ d.eta - d.v j + M_k ∧ (∑ i' : Fin (m l), γ j i') ≤ (m l : ℝ) - 1 + M_k ∧
          -M_k ≤ d.beta + d.z j ∧ d.beta + d.z j ≤ M_k ∧ 0 ≤ h j + M_k ∧
          ProperCone.expTriple (d.s j + M_k) (d.v j) (d.z j) ∈ paperDualExpCone ∧
          ∀ i : Fin (m l), Optimization.IsBinary (γ j i) ∧
            (P.obstacle l).offset i - P.bigM * γ j i ≤ faceRayLHS (P.obstacle l)
              ((P.scen l τ).rot j) ((P.scen l τ).trans j) y (h j) i + M_k) := by rfl

/-- Finite Big-M feasibility predicate for `TaskMPCProblem` with stage slack
`M_k = P.bigM * (1 - psiTraj ψ₀ c.μ k)`. -/
def TaskMPCProblem.BigMMPCFeasible (P : TaskMPCProblem nx nu ny L J m) (t : ℕ)
    (x_t : Fin nx → ℝ) (ψ₀ : ℝ) (x_des : Fin nx → ℝ) (c : TaskMPCCert nu L J m) : Prop :=
  Optimization.IsBinary ψ₀ ∧ (∀ k < P.horizon, Optimization.IsBinary (c.μ k)) ∧
    (∀ k ≤ P.horizon, 0 ≤ psiTraj ψ₀ c.μ k ∧ psiTraj ψ₀ c.μ k ≤ 1) ∧
    psiTraj ψ₀ c.μ P.horizon = 0 ∧
    (∀ k < P.horizon,
      SatisfiesTerminalBigM (P.sys.stateTraj x_t c.u (k + 1)) x_des P.bigM (c.μ k)) ∧
    (∀ k < P.horizon,
      (P.sys.stateTraj x_t c.u k ∈ P.stateSet ∧ c.u k ∈ P.controlSet ∧ psiTraj ψ₀ c.μ k = 1) ∨
        psiTraj ψ₀ c.μ k = 0) ∧
    ∀ k < P.horizon, ∀ l : L, P.StageBigMConic (t + k) (P.sys.outputTraj x_t c.u k)
      (P.bigM * (1 - psiTraj ψ₀ c.μ k)) l (c.dual k l) (c.h k l) (c.γ k l)
/-- Definitional unfolding of `TaskMPCProblem.BigMMPCFeasible`. -/
theorem TaskMPCProblem.bigMMPCFeasible_def (P : TaskMPCProblem nx nu ny L J m) (t : ℕ)
    (x_t : Fin nx → ℝ) (ψ₀ : ℝ) (x_des : Fin nx → ℝ) (c : TaskMPCCert nu L J m) :
    P.BigMMPCFeasible t x_t ψ₀ x_des c =
      (Optimization.IsBinary ψ₀ ∧ (∀ k < P.horizon, Optimization.IsBinary (c.μ k)) ∧
        (∀ k ≤ P.horizon, 0 ≤ psiTraj ψ₀ c.μ k ∧ psiTraj ψ₀ c.μ k ≤ 1) ∧
        psiTraj ψ₀ c.μ P.horizon = 0 ∧
        (∀ k < P.horizon,
          SatisfiesTerminalBigM (P.sys.stateTraj x_t c.u (k + 1)) x_des P.bigM (c.μ k)) ∧
        (∀ k < P.horizon,
          (P.sys.stateTraj x_t c.u k ∈ P.stateSet ∧ c.u k ∈ P.controlSet ∧ psiTraj ψ₀ c.μ k = 1) ∨
            psiTraj ψ₀ c.μ k = 0) ∧
        ∀ k < P.horizon, ∀ l : L, P.StageBigMConic (t + k) (P.sys.outputTraj x_t c.u k)
          (P.bigM * (1 - psiTraj ψ₀ c.μ k)) l (c.dual k l) (c.h k l) (c.γ k l)) := by rfl

/-- Indicator-relaxed task-completion feasibility predicate for `TaskMPCProblem`. -/
def TaskMPCProblem.TaskRelaxedMPCFeasible (P : TaskMPCProblem nx nu ny L J m) (t : ℕ)
    (x_t : Fin nx → ℝ) (ψ₀ : ℝ) (x_des : Fin nx → ℝ) (c : TaskMPCCert nu L J m) : Prop :=
  Optimization.IsBinary ψ₀ ∧ (∀ k < P.horizon, Optimization.IsBinary (c.μ k)) ∧
    (∀ k ≤ P.horizon, 0 ≤ psiTraj ψ₀ c.μ k ∧ psiTraj ψ₀ c.μ k ≤ 1) ∧
    psiTraj ψ₀ c.μ P.horizon = 0 ∧
    (∀ k < P.horizon, c.μ k = 1 → P.sys.stateTraj x_t c.u (k + 1) = x_des) ∧
    ∀ k < P.horizon, psiTraj ψ₀ c.μ k = 1 →
      P.sys.stateTraj x_t c.u k ∈ P.stateSet ∧ c.u k ∈ P.controlSet ∧
      ∀ l : L, (c.dual k l).Feasible (c.h k l) ∧
        (c.dual k l).obj (P.scen l (t + k)).pmf P.alpha ≤ P.eps l ∧
        ∀ j : J, 0 ≤ c.h k l j ∧ SatisfiesObstacleBigM (P.obstacle l) ((P.scen l (t + k)).rot j)
          ((P.scen l (t + k)).trans j) (P.sys.outputTraj x_t c.u k) (c.h k l j) P.bigM (c.γ k l j)
/-- Definitional unfolding of `TaskMPCProblem.TaskRelaxedMPCFeasible`. -/
theorem TaskMPCProblem.taskRelaxedMPCFeasible_def (P : TaskMPCProblem nx nu ny L J m) (t : ℕ)
    (x_t : Fin nx → ℝ) (ψ₀ : ℝ) (x_des : Fin nx → ℝ) (c : TaskMPCCert nu L J m) :
    P.TaskRelaxedMPCFeasible t x_t ψ₀ x_des c =
      (Optimization.IsBinary ψ₀ ∧ (∀ k < P.horizon, Optimization.IsBinary (c.μ k)) ∧
        (∀ k ≤ P.horizon, 0 ≤ psiTraj ψ₀ c.μ k ∧ psiTraj ψ₀ c.μ k ≤ 1) ∧
        psiTraj ψ₀ c.μ P.horizon = 0 ∧
        (∀ k < P.horizon, c.μ k = 1 → P.sys.stateTraj x_t c.u (k + 1) = x_des) ∧
        ∀ k < P.horizon, psiTraj ψ₀ c.μ k = 1 →
          P.sys.stateTraj x_t c.u k ∈ P.stateSet ∧ c.u k ∈ P.controlSet ∧
          ∀ l : L, (c.dual k l).Feasible (c.h k l) ∧
            (c.dual k l).obj (P.scen l (t + k)).pmf P.alpha ≤ P.eps l ∧
            ∀ j : J, 0 ≤ c.h k l j ∧ SatisfiesObstacleBigM (P.obstacle l)
              ((P.scen l (t + k)).rot j) ((P.scen l (t + k)).trans j)
              (P.sys.outputTraj x_t c.u k) (c.h k l j) P.bigM (c.γ k l j)) := by rfl
/-- Every `BigMMPCFeasible` certificate satisfies `TaskRelaxedMPCFeasible`. -/
theorem TaskMPCProblem.BigMMPCFeasible.taskRelaxedMPCFeasible {P : TaskMPCProblem nx nu ny L J m}
    {t : ℕ} {x_t : Fin nx → ℝ} {ψ₀ : ℝ} {x_des : Fin nx → ℝ} {c : TaskMPCCert nu L J m}
    (hfeas : P.BigMMPCFeasible t x_t ψ₀ x_des c) : P.TaskRelaxedMPCFeasible t x_t ψ₀ x_des c := by
  rcases hfeas with ⟨hψ₀, hμ, hbound, hK0, hterm, hdom, hconic⟩
  refine ⟨hψ₀, hμ, hbound, hK0, fun k hk hμ1 ↦ ?_, fun k hk hψ1 ↦ ?_⟩
  · have ht := hterm k hk; rw [hμ1] at ht; exact (satisfiesTerminalBigM_one_iff _ _ _).mp ht
  · rcases hdom k hk with ⟨hx, hu, _⟩ | h0
    · refine ⟨hx, hu, fun l ↦ ?_⟩
      have hc_l := hconic k hk l
      rw [P.stageBigMConic_def, hψ1, sub_self, mul_zero] at hc_l
      rcases hc_l with ⟨hobj, hβ, hj_all⟩
      refine ⟨((c.dual k l).feasible_iff (c.h k l)).mpr ⟨by linarith, fun j ↦ by
        linarith [(hj_all j).1], fun j ↦ by
        linarith [(hj_all j).2.2.1, (hj_all j).2.2.2.1], fun j ↦ ?_⟩, by linarith, fun j ↦ ?_⟩
      · simpa only [add_zero] using (hj_all j).2.2.2.2.2.1
      · obtain ⟨_, hsum, _, _, hh_nn, _, hi_all⟩ := hj_all j
        exact ⟨by linarith, satisfiesObstacleBigM_iff.mpr ⟨fun i ↦ (hi_all i).1,
          fun i ↦ by linarith [(hi_all i).2], by linarith⟩⟩
    · exfalso; linarith

private lemma finEVaR_le_dualObj_of_feasible {p : J → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ j : J, 0 < p j) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {X h : J → ℝ}
    (hXh : ∀ j : J, X j ≤ h j) {d : EvarDualCert J} (hd : d.Feasible h) :
    finEVaR p α X ≤ d.obj p α := by
  obtain ⟨⟨q, hq, hq_eq⟩, _⟩ := isGreatest_klConeEnvelope_finEVaR hp hp_pos hα X
  rcases mem_klConeEnvelope_iff.mp hq with ⟨hq_prob, δ, hδ_sum, hcone⟩
  rcases (d.feasible_iff h).mp hd with ⟨hβ, hhv, hβz, hdcone⟩
  have hpt : ∀ j : J, q j * X j ≤ q j * d.eta + δ j * d.beta + p j * d.s j := fun j ↦ by
    have hpair := inner_nonneg_of_mem_paperExpCone_of_mem_paperDualExpCone (hcone j) (hdcone j)
    rw [show d.z j = -d.beta by linarith [hβz j]] at hpair
    linarith [mul_le_mul_of_nonneg_left ((hXh j).trans (hhv j)) (hq_prob.nonneg j)]
  have hsum_le : ∑ j : J, q j * X j ≤
      (∑ j : J, q j) * d.eta + (∑ j : J, δ j) * d.beta + ∑ j : J, p j * d.s j :=
    (Finset.sum_le_sum fun j _ ↦ hpt j).trans_eq
      (by simp [Finset.sum_add_distrib, ← Finset.sum_mul])
  rw [← hq_eq, EvarDualCert.obj_apply]; rw [hq_prob.sum_eq_one, one_mul] at hsum_le
  linarith [mul_le_mul_of_nonneg_right hδ_sum hβ]

/-- Active-stage state, control, and `finEVaR` safety soundness of `TaskRelaxedMPCFeasible`. -/
theorem TaskMPCProblem.TaskRelaxedMPCFeasible.state_control_and_evar_le
    {P : TaskMPCProblem nx nu ny L J m} {t : ℕ} {x_t x_des : Fin nx → ℝ} {ψ₀ : ℝ}
    {c : TaskMPCCert nu L J m} (hfeas : P.TaskRelaxedMPCFeasible t x_t ψ₀ x_des c)
    (hα : P.alpha ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ l : L, ∀ i : Fin (m l), (P.obstacle l).normal i ≠ 0) {k : ℕ} (hk : k < P.horizon)
    (hp_pos : ∀ l : L, ∀ j : J, 0 < (P.scen l (t + k)).pmf j) (hψ : psiTraj ψ₀ c.μ k = 1) :
    P.sys.stateTraj x_t c.u k ∈ P.stateSet ∧ c.u k ∈ P.controlSet ∧
      ∀ l : L, finEVaR (P.scen l (t + k)).pmf P.alpha (fun j ↦ safeSetDist
        (P.sys.outputTraj x_t c.u k) ((P.obstacle l).movedSafeSet
          ((P.scen l (t + k)).rot j) ((P.scen l (t + k)).trans j))) ≤ P.eps l := by
  obtain ⟨hx, hu, hall⟩ := hfeas.2.2.2.2.2 k hk hψ
  refine ⟨hx, hu, fun l ↦ ?_⟩
  obtain ⟨hd, hobj, hj_all⟩ := hall l
  refine (finEVaR_le_dualObj_of_feasible (P.scen l (t + k)).isProbDist_pmf (hp_pos l) hα
    (fun j ↦ ?_) hd).trans hobj
  exact safeSetDist_movedSafeSet_le_of_satisfiesSafeDisjunction
    (satisfiesObstacleBigM_imp_disjunction (hj_all j).2) (hj_all j).1 (hc l)

/-- Finite-horizon target attainment `x_{k₀ + 1} = x_des` when `ψ₀ = 1`. -/
theorem TaskMPCProblem.TaskRelaxedMPCFeasible.exists_stateTraj_eq_des
    {P : TaskMPCProblem nx nu ny L J m} {t : ℕ} {x_t x_des : Fin nx → ℝ}
    {c : TaskMPCCert nu L J m} (hfeas : P.TaskRelaxedMPCFeasible t x_t 1 x_des c) :
    ∃ k₀ < P.horizon, P.sys.stateTraj x_t c.u (k₀ + 1) = x_des ∧
      ∀ k ≤ k₀, psiTraj 1 c.μ k = 1 := by
  rcases hfeas with ⟨_, hμ, _, hK0, hterm, _⟩
  obtain ⟨k₀, hk₀, _, hpre, _⟩ := exists_completion_step_profile_of_init_one rfl hK0 hμ
  exact ⟨k₀.1, k₀.2, hterm k₀.1 k₀.2 hk₀, hpre⟩

/-- Active-stage state, control, and `finEVaR` obstacle-safety soundness of `BigMMPCFeasible`. -/
theorem TaskMPCProblem.BigMMPCFeasible.state_control_and_evar_le
    {P : TaskMPCProblem nx nu ny L J m} {t : ℕ} {x_t x_des : Fin nx → ℝ} {ψ₀ : ℝ}
    {c : TaskMPCCert nu L J m} (hfeas : P.BigMMPCFeasible t x_t ψ₀ x_des c)
    (hα : P.alpha ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ l : L, ∀ i : Fin (m l), (P.obstacle l).normal i ≠ 0) {k : ℕ} (hk : k < P.horizon)
    (hp_pos : ∀ l : L, ∀ j : J, 0 < (P.scen l (t + k)).pmf j) (hψ : psiTraj ψ₀ c.μ k = 1) :
    P.sys.stateTraj x_t c.u k ∈ P.stateSet ∧ c.u k ∈ P.controlSet ∧
      ∀ l : L, finEVaR (P.scen l (t + k)).pmf P.alpha (fun j ↦ safeSetDist
        (P.sys.outputTraj x_t c.u k) ((P.obstacle l).movedSafeSet
          ((P.scen l (t + k)).rot j) ((P.scen l (t + k)).trans j))) ≤ P.eps l :=
  hfeas.taskRelaxedMPCFeasible.state_control_and_evar_le hα hc hk hp_pos hψ

/-! ### Shifted zero-tail rollout and recursive feasibility -/

/-- Horizon cost-shift identity decreasing `P.cost` by `P.controlCost (c.u 0) + ψ₀`. -/
theorem TaskMPCProblem.cost_shift (P : TaskMPCProblem nx nu ny L J m) {ψ₀ : ℝ}
    {c : TaskMPCCert nu L J m} (hK : 0 < P.horizon) (hK0 : psiTraj ψ₀ c.μ P.horizon = 0)
    (hcost0 : P.controlCost 0 = 0) :
    P.cost (psiTraj ψ₀ c.μ 1) (c.shift P.horizon) = P.cost ψ₀ c - P.controlCost (c.u 0) - ψ₀ := by
  obtain ⟨K', hK'⟩ := Nat.exists_eq_add_one.mpr hK
  rw [P.cost_apply, P.cost_apply, hK', Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∑ k ∈ Finset.range K', (P.controlCost ((c.shift (K' + 1)).u k) +
        psiTraj (psiTraj ψ₀ c.μ 1) (c.shift (K' + 1)).μ k) =
      ∑ k ∈ Finset.range K', (P.controlCost (c.u (k + 1)) + psiTraj ψ₀ c.μ (k + 1)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk' : k < K' := Finset.mem_range.mp hk
      rw [psiTraj_shift_eq ψ₀ c (K' + 1) k (by omega)]; simp [Nat.succ_lt_succ hk']
  have htail_u : (c.shift (K' + 1)).u K' = 0 := by simp
  have htail_psi : psiTraj (psiTraj ψ₀ c.μ 1) (c.shift (K' + 1)).μ K' = 0 := by
    rw [psiTraj_shift_eq ψ₀ c (K' + 1) K' le_rfl, ← hK', hK0]
  rw [hmid, htail_u, hcost0, htail_psi, psiTraj_zero]
  ring

/-- One-step recursive feasibility for `TaskRelaxedMPCFeasible` via `c.shift P.horizon`. -/
theorem taskRelaxedMPCFeasible_shift {P : TaskMPCProblem nx nu ny L J m} {t : ℕ}
    {x_t x_des : Fin nx → ℝ} {ψ₀ : ℝ} {c : TaskMPCCert nu L J m}
    (hK : 0 < P.horizon) (hfeas : P.TaskRelaxedMPCFeasible t x_t ψ₀ x_des c) :
    P.TaskRelaxedMPCFeasible (t + 1) (P.sys.A *ᵥ x_t + P.sys.B *ᵥ c.u 0)
      (psiTraj ψ₀ c.μ 1) x_des (c.shift P.horizon) := by
  rcases hfeas with ⟨hψ₀, hμ, hbound, hK0, hterm, hactive⟩
  obtain ⟨htail, hψ₁, hμ', hbound', hK_psi⟩ := shift_discrete_invariants hK hψ₀ hμ hbound hK0
  refine ⟨hψ₁, hμ', hbound', hK_psi, fun k _ hμ1 ↦ ?_, fun k _ hψ1 ↦ ?_⟩
  · have hk1 : k + 1 < P.horizon := by by_contra hge; simp [hge] at hμ1
    simp only [TaskMPCCert.shift_μ, hk1, ↓reduceIte] at hμ1
    rw [stateTraj_shift_eq P.sys x_t c P.horizon (k + 1) (by omega)]
    exact hterm (k + 1) hk1 hμ1
  · have hk1 : k + 1 < P.horizon := by
      by_contra hge; rw [show k = P.horizon - 1 by omega, htail] at hψ1; norm_num at hψ1
    rw [psiTraj_shift_eq ψ₀ c P.horizon k (by omega)] at hψ1
    obtain ⟨hx, hu, hall⟩ := hactive (k + 1) hk1 hψ1
    rw [stateTraj_shift_eq P.sys x_t c P.horizon k (by omega),
      outputTraj_shift_eq P.sys x_t c hk1, show t + 1 + k = t + (k + 1) by omega]
    exact ⟨hx, by simpa [hk1] using hu,
      fun l ↦ by simpa only [TaskMPCCert.shift_def, hk1, ↓reduceIte] using hall l⟩

/-- Closed-loop recursive feasibility of `TaskRelaxedMPCFeasible` for all future steps `t : ℕ`. -/
theorem taskRelaxedMPCFeasible_future_of_zero {P : TaskMPCProblem nx nu ny L J m}
    {x₀ x_des : Fin nx → ℝ} {ψ₀ : ℝ} {c₀ : TaskMPCCert nu L J m}
    (hK : 0 < P.horizon) (hfeas₀ : P.TaskRelaxedMPCFeasible 0 x₀ ψ₀ x_des c₀) :
    let certSeq : ℕ → TaskMPCCert nu L J m := fun t ↦ (fun c ↦ c.shift P.horizon)^[t] c₀
    let u_cl : ℕ → Fin nu → ℝ := fun t ↦ (certSeq t).u 0
    let μ_cl : ℕ → ℝ := fun t ↦ (certSeq t).μ 0
    ∀ t : ℕ, P.TaskRelaxedMPCFeasible t (P.sys.stateTraj x₀ u_cl t)
      (psiTraj ψ₀ μ_cl t) x_des (certSeq t) := by
  intro certSeq u_cl μ_cl t
  induction t with
  | zero => simpa [certSeq, u_cl, μ_cl] using hfeas₀
  | succ t ih =>
    rw [P.sys.stateTraj_succ, show psiTraj ψ₀ μ_cl (t + 1) =
      psiTraj (psiTraj ψ₀ μ_cl t) (certSeq t).μ 1 by
        rw [psiTraj_succ, psiTraj_succ, psiTraj_zero]]
    simpa only [certSeq, Function.iterate_succ_apply'] using taskRelaxedMPCFeasible_shift hK ih

/-- One-step recursive feasibility for `BigMMPCFeasible` under a `P.bigM` envelope at `x_K`. -/
theorem bigMMPCFeasible_shift {P : TaskMPCProblem nx nu ny L J m} {t : ℕ}
    {x_t x_des : Fin nx → ℝ} {ψ₀ : ℝ} {c : TaskMPCCert nu L J m}
    (hK : 0 < P.horizon) (hM : 0 ≤ P.bigM) (heps : ∀ l : L, 0 ≤ P.eps l)
    (hm : ∀ l : L, 0 < m l) (hfeas : P.BigMMPCFeasible t x_t ψ₀ x_des c)
    (hx_box : ∀ r : Fin nx,
      |(P.sys.A *ᵥ P.sys.stateTraj x_t c.u P.horizon) r - x_des r| ≤ P.bigM)
    (hobs : ∀ l : L, ∀ j : J, ∀ i : Fin (m l), (P.obstacle l).offset i -
      faceRayLHS (P.obstacle l) ((P.scen l (t + P.horizon)).rot j)
        ((P.scen l (t + P.horizon)).trans j)
        (P.sys.outputVec (P.sys.stateTraj x_t c.u P.horizon) 0) 0 i ≤ P.bigM) :
    P.BigMMPCFeasible (t + 1) (P.sys.A *ᵥ x_t + P.sys.B *ᵥ c.u 0)
      (psiTraj ψ₀ c.μ 1) x_des (c.shift P.horizon) := by
  rcases hfeas with ⟨hψ₀, hμ, hbound, hK0, hterm, hdom, hconic⟩
  obtain ⟨htail, hψ₁, hμ', hbound', hK_psi⟩ := shift_discrete_invariants hK hψ₀ hμ hbound hK0
  refine ⟨hψ₁, hμ', hbound', hK_psi, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk l ↦ ?_⟩
  · by_cases hk1 : k + 1 < P.horizon
    · rw [stateTraj_shift_eq P.sys x_t c P.horizon (k + 1) (by omega)]
      simpa only [TaskMPCCert.shift_μ, hk1, ↓reduceIte] using hterm (k + 1) hk1
    · obtain rfl : k = P.horizon - 1 := by omega
      have hst_K : P.sys.stateTraj (P.sys.A *ᵥ x_t + P.sys.B *ᵥ c.u 0) (c.shift P.horizon).u
          (P.horizon - 1 + 1) = P.sys.A *ᵥ P.sys.stateTraj x_t c.u P.horizon := by
        rw [P.sys.stateTraj_succ, stateTraj_shift_eq P.sys x_t c P.horizon (P.horizon - 1) le_rfl,
          Nat.sub_add_cancel hK]; simp [hk1]
      rw [hst_K, show (c.shift P.horizon).μ (P.horizon - 1) = 0 by simp [hk1],
        satisfiesTerminalBigM_zero_iff]
      exact hx_box
  · by_cases hk1 : k + 1 < P.horizon
    · rw [stateTraj_shift_eq P.sys x_t c P.horizon k (by omega),
        psiTraj_shift_eq ψ₀ c P.horizon k (by omega)]
      simpa only [TaskMPCCert.shift_u, hk1, ↓reduceIte] using hdom (k + 1) hk1
    · right; rwa [show k = P.horizon - 1 by omega]
  · by_cases hk1 : k + 1 < P.horizon
    · rw [psiTraj_shift_eq ψ₀ c P.horizon k (by omega), outputTraj_shift_eq P.sys x_t c hk1,
        show t + 1 + k = t + (k + 1) by omega]
      simpa only [TaskMPCCert.shift_def, hk1, ↓reduceIte] using hconic (k + 1) hk1 l
    · obtain rfl : k = P.horizon - 1 := by omega
      have hout : P.sys.outputTraj (P.sys.A *ᵥ x_t + P.sys.B *ᵥ c.u 0) (c.shift P.horizon).u
          (P.horizon - 1) = P.sys.outputVec (P.sys.stateTraj x_t c.u P.horizon) 0 := by
        rw [P.sys.outputTraj_apply,
          stateTraj_shift_eq P.sys x_t c P.horizon (P.horizon - 1) le_rfl, Nat.sub_add_cancel hK]
        simp [hk1]
      rw [P.stageBigMConic_def, htail, sub_zero, mul_one,
        show t + 1 + (P.horizon - 1) = t + P.horizon by omega, hout]
      simp only [TaskMPCCert.shift_def, hk1, ↓reduceIte, EvarDualCert.obj_apply, zero_mul,
        mul_zero, sub_zero, Finset.sum_const_zero, add_zero, zero_add]
      refine ⟨add_nonneg (heps l) hM, hM, fun j ↦ ⟨hM, ?_, by linarith, hM, hM,
        expTriple_mem_paperDualExpCone_explicit_iff.mpr (Or.inr ⟨rfl, le_rfl, hM⟩), fun i ↦
          ⟨Optimization.isBinary_zero, by linarith [hobs l j i]⟩⟩⟩
      linarith [show (1 : ℝ) ≤ (m l : ℝ) by exact_mod_cast hm l]

/-- All-future-steps recursive feasibility of `BigMMPCFeasible` at an unforced equilibrium
`A x_des = x_des` with bounded obstacles. -/
theorem bigMMPCFeasible_future_of_equilibrium {P : TaskMPCProblem nx nu ny L J m}
    {x₀ x_des : Fin nx → ℝ} {ψ₀ : ℝ} {c₀ : TaskMPCCert nu L J m}
    (hK : 0 < P.horizon) (hM : 0 ≤ P.bigM) (heps : ∀ l : L, 0 ≤ P.eps l)
    (hm : ∀ l : L, 0 < m l) (heq : P.sys.A *ᵥ x_des = x_des)
    (hobs : ∀ τ : ℕ, ∀ l : L, ∀ j : J, ∀ i : Fin (m l), (P.obstacle l).offset i -
      faceRayLHS (P.obstacle l) ((P.scen l τ).rot j) ((P.scen l τ).trans j)
        (P.sys.outputVec x_des 0) 0 i ≤ P.bigM)
    (hfeas₀ : P.BigMMPCFeasible 0 x₀ ψ₀ x_des c₀)
    (hxK₀ : P.sys.stateTraj x₀ c₀.u P.horizon = x_des) :
    let certSeq : ℕ → TaskMPCCert nu L J m := fun t ↦ (fun c ↦ c.shift P.horizon)^[t] c₀
    let u_cl : ℕ → Fin nu → ℝ := fun t ↦ (certSeq t).u 0
    let μ_cl : ℕ → ℝ := fun t ↦ (certSeq t).μ 0
    ∀ t : ℕ, P.BigMMPCFeasible t (P.sys.stateTraj x₀ u_cl t)
      (psiTraj ψ₀ μ_cl t) x_des (certSeq t) ∧
      P.sys.stateTraj (P.sys.stateTraj x₀ u_cl t) (certSeq t).u P.horizon = x_des := by
  intro certSeq u_cl μ_cl t
  induction t with
  | zero => exact ⟨by simpa [certSeq, u_cl, μ_cl] using hfeas₀, by simpa [certSeq] using hxK₀⟩
  | succ t ih =>
    obtain ⟨hfeas_t, hxK_t⟩ := ih
    have hcert : certSeq (t + 1) = (certSeq t).shift P.horizon :=
      Function.iterate_succ_apply' (fun c ↦ c.shift P.horizon) t c₀
    refine ⟨?_, ?_⟩
    · rw [P.sys.stateTraj_succ, show psiTraj ψ₀ μ_cl (t + 1) =
        psiTraj (psiTraj ψ₀ μ_cl t) (certSeq t).μ 1 by
          rw [psiTraj_succ, psiTraj_succ, psiTraj_zero], hcert]
      refine bigMMPCFeasible_shift hK hM heps hm hfeas_t (fun r ↦ ?_) (fun l j i ↦ ?_)
      · rw [hxK_t, heq, sub_self, abs_zero]; exact hM
      · rw [hxK_t]; exact hobs (t + P.horizon) l j i
    · obtain ⟨K', hK'⟩ := Nat.exists_eq_add_one.mpr hK
      rw [P.sys.stateTraj_succ, hcert, hK', P.sys.stateTraj_succ,
        stateTraj_shift_eq P.sys _ (certSeq t) (K' + 1) K' le_rfl, ← hK', hxK_t, heq]
      simp [hK']

end TaskMPC

end Papers.arxiv_2011_11211
