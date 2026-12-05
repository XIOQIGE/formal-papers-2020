module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Hruška, "A note on directional Lipschitz continuity in the Euclidean plane",
arXiv:2012.00162 (v1), https://arxiv.org/abs/2012.00162 (Real Anal. Exchange 46(2): 441-450, 2021,
DOI 10.14321/realanalexch.46.2.0441). Original paper copyright (c) 2020 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2012_00162.Defs
public import Papers.arxiv_2012_00162.DiscPacking
public import Papers.arxiv_2012_00162.SubtendedAngle

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Negative Result: Almost Everywhere Directionally Differentiable Characteristic Function

This module formalizes Steps 1–3 and the main statement of Theorem 2 (`\label{thm2}`) of Hruška's
note (`arXiv:2012.00162v1`): iterating the dense non-touching disc packings from
`Papers.arxiv_2012_00162.DiscPacking` yields subsets $Z, E \subseteq \mathbb{R}^2$ such that
$|\mathbb{R}^2 \setminus E| = 0$, the characteristic function $\chi_Z$ is differentiable in
$\mathcal{H}^1$-almost every direction at every point of $E$, and $\chi_Z$ is nowhere Lipschitz
(in fact nowhere continuous) relative to $E$.

## Main declarations

- `exists_charFun_ae_dirDiff_nowhere_lipschitzRel`: Theorem 2 (`\label{thm2}`) of
  `arXiv:2012.00162v1`, together with the stronger conclusion that $\chi_Z$ is nowhere continuous
  relative to $E$.

## Source correspondence

- Source file: `main.tex` (`arXiv:2012.00162v1`):
  - Theorem `\label{thm2}`: `exists_charFun_ae_dirDiff_nowhere_lipschitzRel`.
-/

public section

noncomputable section

open Filter Metric Set Topology MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2012_00162

section IteratedTower

/-- Canonical choice of `DiscSystem G` for a nonempty open set `G ⊆ ℝ²`. -/
private def chooseDiscSystem (G : Set (EuclideanSpace ℝ (Fin 2)))
    (hG_open : IsOpen G) (hG_ne : G.Nonempty) : DiscSystem G :=
  Classical.choice (exists_discSystem hG_open hG_ne)

/-- Index type for level `k` (`k : ℕ`, representing generation `k + 1`) of the iterated disc
tower `𝒟_{k+1}`: `TowerIdx 0 = ℕ` and `TowerIdx (k + 1) = TowerIdx k × ℕ`. -/
private def TowerIdx : ℕ → Type
  | 0 => ℕ
  | k + 1 => TowerIdx k × ℕ

private instance towerIdx_countable : ∀ k : ℕ, Countable (TowerIdx k)
  | 0 => inferInstanceAs (Countable ℕ)
  | k + 1 =>
    have := towerIdx_countable k
    inferInstanceAs (Countable (TowerIdx k × ℕ))

/-- Recursive definition of the open disc `(center, radius)` at branch `α : TowerIdx k`, together
with `radius > 0`. Level `0` corresponds to `𝒟₁ = 𝒮(ℝ²)` and level `k + 1` applies `𝒮(B)` to each
disc `B ∈ 𝒟_{k+1}`. -/
private def towerDisc : (k : ℕ) → TowerIdx k →
    {p : EuclideanSpace ℝ (Fin 2) × ℝ // 0 < p.2}
  | 0, n =>
    let S := chooseDiscSystem univ isOpen_univ univ_nonempty
    ⟨(S.center n, S.radius n), S.radius_pos n⟩
  | k + 1, (α, n) =>
    let parent := towerDisc k α
    let S := chooseDiscSystem (ball parent.val.1 parent.val.2) isOpen_ball
      ⟨parent.val.1, mem_ball_self parent.property⟩
    ⟨(S.center n, S.radius n), S.radius_pos n⟩

private def towerCenter {k : ℕ} (α : TowerIdx k) : EuclideanSpace ℝ (Fin 2) :=
  (towerDisc k α).val.1

private def towerRadius {k : ℕ} (α : TowerIdx k) : ℝ :=
  (towerDisc k α).val.2

private lemma towerRadius_pos {k : ℕ} (α : TowerIdx k) : 0 < towerRadius α :=
  (towerDisc k α).property

private def towerBall {k : ℕ} (α : TowerIdx k) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ball (towerCenter α) (towerRadius α)

private def towerClosedBall {k : ℕ} (α : TowerIdx k) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall (towerCenter α) (towerRadius α)

private def towerSystem0 : DiscSystem (univ : Set (EuclideanSpace ℝ (Fin 2))) :=
  chooseDiscSystem univ isOpen_univ univ_nonempty

private def towerChildSystem {k : ℕ} (α : TowerIdx k) : DiscSystem (towerBall α) :=
  chooseDiscSystem (ball (towerCenter α) (towerRadius α)) isOpen_ball
    ⟨towerCenter α, mem_ball_self (towerRadius_pos α)⟩

private lemma towerCenter_zero (n : ℕ) :
    towerCenter (k := 0) n = towerSystem0.center n := rfl

private lemma towerRadius_zero (n : ℕ) :
    towerRadius (k := 0) n = towerSystem0.radius n := rfl

private lemma towerBall_zero (n : ℕ) :
    towerBall (k := 0) n = ball (towerSystem0.center n) (towerSystem0.radius n) := rfl

private lemma towerCenter_succ {k : ℕ} (α : TowerIdx k) (n : ℕ) :
    towerCenter (k := k + 1) (α, n) = (towerChildSystem α).center n := rfl

private lemma towerRadius_succ {k : ℕ} (α : TowerIdx k) (n : ℕ) :
    towerRadius (k := k + 1) (α, n) = (towerChildSystem α).radius n := rfl

private lemma towerBall_succ {k : ℕ} (α : TowerIdx k) (n : ℕ) :
    towerBall (k := k + 1) (α, n) =
      ball ((towerChildSystem α).center n) ((towerChildSystem α).radius n) := rfl

private lemma towerClosedBall_succ {k : ℕ} (α : TowerIdx k) (n : ℕ) :
    towerClosedBall (k := k + 1) (α, n) =
      closedBall ((towerChildSystem α).center n) ((towerChildSystem α).radius n) := rfl

private lemma towerClosedBall_succ_subset_parent {k : ℕ} (α : TowerIdx k) (n : ℕ) :
    towerClosedBall (k := k + 1) (α, n) ⊆ towerBall α :=
  (towerChildSystem α).closedBall_subset n

private lemma towerBall_succ_subset_parent {k : ℕ} (α : TowerIdx k) (n : ℕ) :
    towerBall (k := k + 1) (α, n) ⊆ towerBall α :=
  ball_subset_closedBall.trans (towerClosedBall_succ_subset_parent α n)

/-- Pairwise disjointness of closed discs within each generation `𝒟_{k+1}`. -/
private lemma towerClosedBall_pairwise_disjoint (k : ℕ) :
    Pairwise fun (α β : TowerIdx k) ↦ Disjoint (towerClosedBall α) (towerClosedBall β) := by
  induction k with
  | zero =>
    intro m n hne
    exact towerSystem0.pairwise_disjoint_closed hne
  | succ k ih =>
    rintro ⟨α, m⟩ ⟨β, n⟩ hne
    by_cases hαβ : α = β
    · subst hαβ
      have hmn : m ≠ n := fun h ↦ hne (congrArg (Prod.mk α) h)
      exact (towerChildSystem α).pairwise_disjoint_closed hmn
    · exact (ih hαβ).mono
        ((towerClosedBall_succ_subset_parent α m).trans ball_subset_closedBall)
        ((towerClosedBall_succ_subset_parent β n).trans ball_subset_closedBall)

/-- Union of all open discs in generation `k` (`⋃ 𝒟_{k+1}`). -/
private def levelUnion (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ α : TowerIdx k, towerBall α

private lemma levelUnion_antitone : Antitone levelUnion := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  intro x hx
  rcases mem_iUnion.1 hx with ⟨⟨α, n⟩, hα⟩
  exact mem_iUnion.2 ⟨α, towerBall_succ_subset_parent α n hα⟩

/-- Radii decay exponentially with generation: `towerRadius α ≤ 1 / 4 ^ (k + 1)`. -/
private lemma towerRadius_le_pow (k : ℕ) (α : TowerIdx k) :
    towerRadius α ≤ (1 : ℝ) / 4 ^ (k + 1) := by
  induction k with
  | zero =>
    let n : ℕ := α
    have h1 : towerRadius (k := 0) n ≤ (1 : ℝ) / 4 ^ (n + 1) := towerSystem0.radius_le_pow n
    have h2 : (1 : ℝ) / 4 ^ (n + 1) ≤ (1 : ℝ) / 4 ^ 1 := by
      gcongr
      · norm_num
      · exact Nat.succ_le_succ (Nat.zero_le n)
    exact h1.trans h2
  | succ k ih =>
    rcases α with ⟨α, n⟩
    have hpar := ih α
    have h1 := (towerChildSystem α).radius_le_of_subset_ball
      (towerCenter α) (towerRadius α) (towerRadius_pos α) subset_rfl n
    have h2 : towerRadius α / 4 ^ (n + 1) ≤ towerRadius α / 4 := by
      have hpow : (4 : ℝ) ≤ 4 ^ (n + 1) := by
        simpa using
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_le_succ (Nat.zero_le n))
      exact div_le_div_of_nonneg_left (towerRadius_pos α).le (by norm_num) hpow
    calc
      towerRadius (k := k + 1) (α, n) ≤ towerRadius α / 4 := h1.trans h2
      _ ≤ ((1 : ℝ) / 4 ^ (k + 1)) / 4 := div_le_div_of_nonneg_right hpar (by norm_num)
      _ = (1 : ℝ) / 4 ^ (k + 1 + 1) := by rw [pow_succ]; ring

/-- The measure of `levelUnion (k + 1)` is at most half that of `levelUnion k`. -/
private lemma volume_levelUnion_succ_le (k : ℕ) :
    volume (levelUnion (k + 1)) ≤ (1 / 2 : ℝ≥0∞) * volume (levelUnion k) := by
  have hEq : levelUnion (k + 1) =
      ⋃ α : TowerIdx k, ⋃ n : ℕ,
        ball ((towerChildSystem α).center n) ((towerChildSystem α).radius n) := by
    ext x
    simp only [levelUnion, mem_iUnion]
    exact ⟨fun ⟨⟨α, n⟩, h⟩ ↦ ⟨α, n, h⟩, fun ⟨α, n, h⟩ ↦ ⟨(α, n), h⟩⟩
  have hdisj : Pairwise fun (α β : TowerIdx k) ↦ Disjoint (towerBall α) (towerBall β) :=
    fun α β h ↦
      (towerClosedBall_pairwise_disjoint k h).mono ball_subset_closedBall ball_subset_closedBall
  have hvol_k : volume (levelUnion k) = ∑' α : TowerIdx k, volume (towerBall α) :=
    measure_iUnion hdisj fun _ ↦ measurableSet_ball
  rw [hEq, hvol_k]
  calc
    volume (⋃ α : TowerIdx k, ⋃ n : ℕ,
        ball ((towerChildSystem α).center n) ((towerChildSystem α).radius n))
      ≤ ∑' α : TowerIdx k, volume (⋃ n : ℕ,
          ball ((towerChildSystem α).center n) ((towerChildSystem α).radius n)) :=
        measure_iUnion_le _
    _ ≤ ∑' α : TowerIdx k, ((1 / 2 : ℝ≥0∞) * volume (towerBall α)) :=
        tsum_le_tsum fun α ↦
          (towerChildSystem α).volume_iUnion_ball_le_half (towerRadius_pos α)
    _ = (1 / 2 : ℝ≥0∞) * ∑' α : TowerIdx k, volume (towerBall α) :=
        ENNReal.tsum_mul_left

private lemma volume_levelUnion_zero_lt_top : volume (levelUnion 0) < ∞ := by
  have hEq : levelUnion 0 = ⋃ n : ℕ, ball (towerSystem0.center n) (towerSystem0.radius n) := rfl
  rw [hEq]
  have hle : volume (⋃ n : ℕ, ball (towerSystem0.center n) (towerSystem0.radius n)) ≤
      ∑' n : ℕ, volume (towerSystem0.enlargedBall n) := by
    calc
      volume (⋃ n : ℕ, ball (towerSystem0.center n) (towerSystem0.radius n))
        ≤ ∑' n : ℕ, volume (ball (towerSystem0.center n) (towerSystem0.radius n)) :=
          measure_iUnion_le _
      _ ≤ ∑' n : ℕ, volume (towerSystem0.enlargedBall n) := by
          refine tsum_le_tsum fun n ↦ measure_mono ?_
          rw [DiscSystem.enlargedBall_def]
          refine ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)
          have h1 : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
          nlinarith [towerSystem0.radius_pos n]
  exact hle.trans_lt towerSystem0.tsum_volume_enlargedBall_lt_top

/-- The intersection `⋂ k, levelUnion k` has Lebesgue measure zero. -/
private lemma volume_iInter_levelUnion_eq_zero :
    volume (⋂ k : ℕ, levelUnion k) = 0 := by
  have hpow : ∀ k : ℕ, volume (levelUnion k) ≤ (1 / 2 : ℝ≥0∞) ^ k * volume (levelUnion 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        volume (levelUnion (k + 1)) ≤ (1 / 2 : ℝ≥0∞) * volume (levelUnion k) :=
          volume_levelUnion_succ_le k
        _ ≤ (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) ^ k * volume (levelUnion 0)) :=
          mul_le_mul_of_nonneg_left ih zero_le
        _ = (1 / 2 : ℝ≥0∞) ^ (k + 1) * volume (levelUnion 0) := by rw [pow_succ', mul_assoc]
  have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ k * volume (levelUnion 0)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (by rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num)
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr volume_levelUnion_zero_lt_top.ne)
  have hle_zero : volume (⋂ k : ℕ, levelUnion k) ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall fun k ↦
      (measure_mono (iInter_subset levelUnion k)).trans (hpow k))
  exact nonpos_iff_eq_zero.1 hle_zero

/-- The target set `Z = ⋃ m, (levelUnion (2 * m) \ levelUnion (2 * m + 1))`. -/
private def targetSetZ : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ m : ℕ, levelUnion (2 * m) \ levelUnion (2 * m + 1)

/-- Characteristic function `χ_Z` of `targetSetZ` (values `1` on `Z`, `0` off `Z`). -/
private def charFunZ : EuclideanSpace ℝ (Fin 2) → ℝ :=
  Set.indicator targetSetZ (fun _ ↦ (1 : ℝ))

private lemma notMem_targetSetZ_of_notMem_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ levelUnion 0) : x ∉ targetSetZ := by
  intro hmem
  rcases mem_iUnion.1 hmem with ⟨m, hm, _⟩
  exact hx (levelUnion_antitone (Nat.zero_le (2 * m)) hm)

private lemma mem_targetSetZ_of_even {x : EuclideanSpace ℝ (Fin 2)} {m : ℕ}
    (h1 : x ∈ levelUnion (2 * m)) (h2 : x ∉ levelUnion (2 * m + 1)) : x ∈ targetSetZ :=
  mem_iUnion.2 ⟨m, h1, h2⟩

private lemma notMem_targetSetZ_of_odd {x : EuclideanSpace ℝ (Fin 2)} {m : ℕ}
    (h1 : x ∈ levelUnion (2 * m + 1)) (h2 : x ∉ levelUnion (2 * m + 2)) : x ∉ targetSetZ := by
  intro hmem
  rcases mem_iUnion.1 hmem with ⟨j, hj1, hj2⟩
  by_cases hjm : j ≤ m
  · exact hj2 (levelUnion_antitone (by omega : 2 * j + 1 ≤ 2 * m + 1) h1)
  · exact h2 (levelUnion_antitone (by omega : 2 * m + 2 ≤ 2 * j) hj1)

private lemma notMem_targetSetZ_of_mem_iInter {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ⋂ k : ℕ, levelUnion k) : x ∉ targetSetZ := by
  intro hmem
  rcases mem_iUnion.1 hmem with ⟨m, _, hm2⟩
  exact hm2 (mem_iInter.1 hx (2 * m + 1))

/-- Geometric ray lemma: if `y` lies outside every closed disc of `S` and outside
`limsup S.enlargedBall atTop`, then the set of unit directions `u ∈ 𝕊¹` whose positive ray from
`y` intersects infinitely many discs of `S` has 1-dimensional Hausdorff measure `0`. -/
private lemma hausdorffMeasure_ray_hits_infinitely_many_eq_zero
    {G : Set (EuclideanSpace ℝ (Fin 2))} (S : DiscSystem G)
    {y : EuclideanSpace ℝ (Fin 2)}
    (hy_not_cb : ∀ i : ℕ, y ∉ closedBall (S.center i) (S.radius i))
    (hy_not_limsup : y ∉ limsup S.enlargedBall atTop) :
    Measure.hausdorffMeasure 1
      (limsup (fun i : ℕ ↦ subtendedDirections y (S.center i) (S.radius i)) atTop) = 0 := by
  rw [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter] at hy_not_limsup
  simp only [iSup_eq_iUnion, mem_iInter, mem_iUnion, not_forall, not_exists] at hy_not_limsup
  rcases hy_not_limsup with ⟨N, hN⟩
  let A : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ subtendedDirections y (S.center (i + N)) (S.radius (i + N))
  have hlimsup_eq : limsup (fun i : ℕ ↦ subtendedDirections y (S.center i) (S.radius i)) atTop =
      limsup A atTop := by
    ext u
    simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion,
      mem_iInter, mem_iUnion, A]
    constructor
    · intro h n
      obtain ⟨j, hj, hju⟩ := h (n + N)
      refine ⟨j - N, by omega, ?_⟩
      simpa [Nat.sub_add_cancel (show N ≤ j by omega)] using hju
    · intro h n
      obtain ⟨j, hj, hju⟩ := h n
      exact ⟨j + N, by omega, hju⟩
  rw [hlimsup_eq]
  apply measure_limsup_atTop_eq_zero_of_tsum_lt_top
  have hbound : ∀ i : ℕ, Measure.hausdorffMeasure 1 (A i) ≤
      ENNReal.ofReal Real.pi * (1 / 2 : ℝ≥0∞) ^ (i + 1) := by
    intro i
    have hnot_enl : y ∉ S.enlargedBall (i + N) := hN (i + N) (by omega)
    rw [DiscSystem.enlargedBall_def, mem_closedBall, dist_eq_norm, not_le] at hnot_enl
    have hr_pos : 0 < S.radius (i + N) := S.radius_pos (i + N)
    have hd_pos : 0 < ‖y - S.center (i + N)‖ :=
      lt_trans (by positivity) hnot_enl
    have hratio : S.radius (i + N) / ‖y - S.center (i + N)‖ < (1 / 2 : ℝ) ^ (i + 1) := by
      have hpow_ge : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (i + N + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : (2 : ℝ) ^ (i + 1) * S.radius (i + N) < ‖y - S.center (i + N)‖ :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow_ge hr_pos.le) hnot_enl
      rw [div_lt_iff₀ hd_pos, one_div, inv_pow]
      have h2 := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < ((2 : ℝ) ^ (i + 1))⁻¹ by positivity)
      have hcancel : ((2 : ℝ) ^ (i + 1))⁻¹ * ((2 : ℝ) ^ (i + 1) * S.radius (i + N)) =
          S.radius (i + N) := by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      linarith
    have hmeas_le := hausdorffMeasure_one_subtendedDirections_le hr_pos (hy_not_cb (i + N))
    have hlt_pi := subtendedAngle_lt_pi_mul_div hr_pos (hy_not_cb (i + N))
    have hfin : Measure.hausdorffMeasure 1 (A i) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmeas_le
    have hle_real : Measure.hausdorffMeasure 1 (A i) ≤
        ENNReal.ofReal (Real.pi * (1 / 2 : ℝ) ^ (i + 1)) := by
      rw [← ENNReal.ofReal_toReal hfin]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (Measure.hausdorffMeasure 1 (A i)).toReal <
          Real.pi * (S.radius (i + N) / ‖y - S.center (i + N)‖) := by
        simpa [subtendedAngle_def] using hlt_pi
      have h2 : Real.pi * (S.radius (i + N) / ‖y - S.center (i + N)‖) <
          Real.pi * (1 / 2 : ℝ) ^ (i + 1) :=
        mul_lt_mul_of_pos_left hratio Real.pi_pos
      linarith
    have h12_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
    calc
      Measure.hausdorffMeasure 1 (A i)
        ≤ ENNReal.ofReal (Real.pi * (1 / 2 : ℝ) ^ (i + 1)) := hle_real
      _ = ENNReal.ofReal Real.pi * ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1)) :=
          ENNReal.ofReal_mul Real.pi_pos.le
      _ = ENNReal.ofReal Real.pi * (1 / 2 : ℝ≥0∞) ^ (i + 1) := by
          rw [ENNReal.ofReal_pow h12_nn (i + 1), ENNReal.ofReal_div_of_pos (by norm_num)]
          simp
  have h12_lt1 : (1 / 2 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hsum_le : ∑' i : ℕ, Measure.hausdorffMeasure 1 (A i) ≤
      ENNReal.ofReal Real.pi * ∑' i : ℕ, (1 / 2 : ℝ≥0∞) ^ i := by
    calc
      ∑' i : ℕ, Measure.hausdorffMeasure 1 (A i)
        ≤ ∑' i : ℕ, (ENNReal.ofReal Real.pi * (1 / 2 : ℝ≥0∞) ^ (i + 1)) :=
          tsum_le_tsum hbound
      _ = ENNReal.ofReal Real.pi * ∑' i : ℕ, (1 / 2 : ℝ≥0∞) ^ (i + 1) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal Real.pi * ∑' i : ℕ, (1 / 2 : ℝ≥0∞) ^ i := by
          refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun i ↦ ?_) zero_le
          exact pow_le_pow_right_of_le_one' h12_lt1.le (Nat.le_succ i)
  have hgeom : ∑' i : ℕ, (1 / 2 : ℝ≥0∞) ^ i < ∞ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.2 (tsub_pos_of_lt h12_lt1)
  exact hsum_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgeom)

/-- If a ray `{y + t • u | t > 0}` meets only finitely many discs of `S` and `y` is outside every
closed disc of `S`, then there exists `δ > 0` such that `{y + t • u | 0 < t < δ}` is disjoint from
all discs `B(S.center i, S.radius i)`. -/
private lemma exists_pos_ray_disjoint_of_notMem_limsup
    {G : Set (EuclideanSpace ℝ (Fin 2))} (S : DiscSystem G)
    {y u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hy_not_cb : ∀ i : ℕ, y ∉ closedBall (S.center i) (S.radius i))
    (hu_not : u ∉ limsup (fun i : ℕ ↦ subtendedDirections y (S.center i) (S.radius i)) atTop) :
    ∃ δ > (0 : ℝ), ∀ t : ℝ, 0 < t → t < δ →
      ∀ i : ℕ, y + t • u ∉ ball (S.center i) (S.radius i) := by
  rw [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter] at hu_not
  simp only [iSup_eq_iUnion, mem_iInter, mem_iUnion, not_forall, not_exists] at hu_not
  rcases hu_not with ⟨N, hN⟩
  have hgap : ∀ i : Fin N, 0 < ‖y - S.center i‖ - S.radius i := by
    intro i
    have h1 := hy_not_cb i
    rw [mem_closedBall, dist_eq_norm, not_le] at h1
    linarith
  have hδ_ex : ∃ δ > (0 : ℝ), ∀ i : Fin N, δ ≤ ‖y - S.center i‖ - S.radius i := by
    by_cases hN0 : N = 0
    · subst hN0
      exact ⟨1, zero_lt_one, fun i ↦ i.elim0⟩
    · have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
      let m := Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin N ↦ ‖y - S.center i‖ - S.radius i)
      have hm_pos : 0 < m := (Finset.lt_inf'_iff _).2 fun i _ ↦ hgap i
      exact ⟨m, hm_pos, fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)⟩
  rcases hδ_ex with ⟨δ, hδ, hδ_le⟩
  refine ⟨δ, hδ, fun t ht0 htδ i hmem ↦ ?_⟩
  by_cases hiN : i < N
  · have hdist : ‖y + t • u - S.center i‖ < S.radius i := by
      simpa [mem_ball, dist_eq_norm] using hmem
    have htri : ‖y - S.center i‖ ≤ ‖y + t • u - S.center i‖ + t := by
      have h1 : y - S.center i = (y + t • u - S.center i) - t • u := by abel
      rw [h1]
      calc
        ‖(y + t • u - S.center i) - t • u‖
          ≤ ‖y + t • u - S.center i‖ + ‖t • u‖ := norm_sub_le _ _
        _ = ‖y + t • u - S.center i‖ + t := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hu, mul_one]
    have hle := hδ_le ⟨i, hiN⟩
    linarith
  · apply hN i (by omega)
    exact mem_subtendedDirections_iff.2 ⟨hu, t, ht0, hmem⟩

/-- The set `E` of points in `ℝ²` at which `charFunZ` is differentiable in almost every direction
has full Lebesgue measure: `volume Eᶜ = 0`. -/
private lemma volume_compl_goodSetE_eq_zero :
    volume ({x : EuclideanSpace ℝ (Fin 2) | IsAEDirectionalDifferentiableAt charFunZ x}ᶜ) = 0 := by
  set E := {x : EuclideanSpace ℝ (Fin 2) | IsAEDirectionalDifferentiableAt charFunZ x}
  let C : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ (k : ℕ) (α : TowerIdx k), sphere (towerCenter α) (towerRadius α)
  have hC_null : volume C = 0 := by
    refine measure_iUnion_null fun k ↦ measure_iUnion_null fun α ↦ ?_
    exact Measure.addHaar_sphere volume (towerCenter α) (towerRadius α)
  let N0 : Set (EuclideanSpace ℝ (Fin 2)) := C ∪ limsup towerSystem0.enlargedBall atTop
  have hN0_null : volume N0 = 0 :=
    measure_union_null hC_null
      (measure_limsup_atTop_eq_zero_of_tsum_lt_top towerSystem0.tsum_volume_enlargedBall_lt_top)
  let Nm : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    C ∪ ⋃ α : TowerIdx k, towerBall α ∩ limsup (towerChildSystem α).enlargedBall atTop
  have hNm_null : ∀ k : ℕ, volume (Nm k) = 0 := fun k ↦
    measure_union_null hC_null <| measure_iUnion_null fun α ↦
      measure_mono_null inter_subset_right
        (measure_limsup_atTop_eq_zero_of_tsum_lt_top
          (towerChildSystem α).tsum_volume_enlargedBall_lt_top)
  -- Step 2a: `univ \ (levelUnion 0 ∪ N0) ⊆ E`.
  have hstep0 : ∀ y : EuclideanSpace ℝ (Fin 2), y ∉ levelUnion 0 → y ∉ N0 → y ∈ E := by
    intro y hy_not_U0 hy_not_N0
    have hy_not_C : y ∉ C := fun h ↦ hy_not_N0 (Or.inl h)
    have hy_not_ls : y ∉ limsup towerSystem0.enlargedBall atTop := fun h ↦ hy_not_N0 (Or.inr h)
    have hy_not_cb : ∀ i : ℕ, y ∉ closedBall (towerSystem0.center i) (towerSystem0.radius i) := by
      intro i hcb
      rcases lt_or_eq_of_le (mem_closedBall.1 hcb) with hlt | heq
      · exact hy_not_U0 (mem_iUnion.2 ⟨i, hlt⟩)
      · exact hy_not_C (mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨i, heq⟩⟩)
    rw [mem_ofPred_eq, isAEDirectionalDifferentiableAt_def]
    have hcast1 : ((2 - 1 : ℕ) : ℝ) = (1 : ℝ) := by norm_num
    rw [hcast1]
    refine measure_mono_null ?_
      (hausdorffMeasure_ray_hits_infinitely_many_eq_zero towerSystem0 hy_not_cb hy_not_ls)
    rintro _ ⟨u, hu_not_diff, rfl⟩
    by_contra hu_not_ls
    have hu_norm : ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.1 u.property
    obtain ⟨δ, hδ, hray⟩ := exists_pos_ray_disjoint_of_notMem_limsup towerSystem0 hu_norm
      hy_not_cb hu_not_ls
    apply hu_not_diff
    refine isDirectionalDifferentiableAt_of_eventually_eq hδ fun t ht0 htδ ↦ ?_
    have hy_notZ : y ∉ targetSetZ := notMem_targetSetZ_of_notMem_zero hy_not_U0
    have hyt_notU0 : y + t • (u : EuclideanSpace ℝ (Fin 2)) ∉ levelUnion 0 := by
      intro hmem
      rcases mem_iUnion.1 hmem with ⟨i, hi⟩
      exact hray t ht0 htδ i hi
    have hyt_notZ : y + t • (u : EuclideanSpace ℝ (Fin 2)) ∉ targetSetZ :=
      notMem_targetSetZ_of_notMem_zero hyt_notU0
    simp [charFunZ, hy_notZ, hyt_notZ]
  -- Step 2b: `levelUnion k \ (levelUnion (k + 1) ∪ Nm k) ⊆ E` for every `k : ℕ`.
  have hstepk : ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin 2)),
      y ∈ levelUnion k → y ∉ levelUnion (k + 1) → y ∉ Nm k → y ∈ E := by
    intro k y hy_Uk hy_not_Uk1 hy_not_Nmk
    rcases mem_iUnion.1 hy_Uk with ⟨α, hy_ballα⟩
    have hy_not_C : y ∉ C := fun h ↦ hy_not_Nmk (Or.inl h)
    have hy_not_ls : y ∉ limsup (towerChildSystem α).enlargedBall atTop := fun h ↦
      hy_not_Nmk (Or.inr (mem_iUnion.2 ⟨α, hy_ballα, h⟩))
    have hy_not_cb : ∀ i : ℕ,
        y ∉ closedBall ((towerChildSystem α).center i) ((towerChildSystem α).radius i) := by
      intro i hcb
      rcases lt_or_eq_of_le (mem_closedBall.1 hcb) with hlt | heq
      · exact hy_not_Uk1 (mem_iUnion.2 ⟨(α, i), hlt⟩)
      · exact hy_not_C (mem_iUnion.2 ⟨k + 1, mem_iUnion.2 ⟨(α, i), heq⟩⟩)
    rcases Metric.isOpen_iff.1 isOpen_ball y hy_ballα with ⟨ρ, hρ, hρ_sub⟩
    rw [mem_ofPred_eq, isAEDirectionalDifferentiableAt_def]
    have hcast1 : ((2 - 1 : ℕ) : ℝ) = (1 : ℝ) := by norm_num
    rw [hcast1]
    refine measure_mono_null ?_
      (hausdorffMeasure_ray_hits_infinitely_many_eq_zero (towerChildSystem α) hy_not_cb hy_not_ls)
    rintro _ ⟨u, hu_not_diff, rfl⟩
    by_contra hu_not_ls
    have hu_norm : ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.1 u.property
    obtain ⟨δ, hδ, hray⟩ := exists_pos_ray_disjoint_of_notMem_limsup (towerChildSystem α) hu_norm
      hy_not_cb hu_not_ls
    apply hu_not_diff
    refine isDirectionalDifferentiableAt_of_eventually_eq (lt_min hδ hρ) fun t ht0 htm ↦ ?_
    have htδ : t < δ := lt_of_lt_of_le htm (min_le_left _ _)
    have htρ : t < ρ := lt_of_lt_of_le htm (min_le_right _ _)
    have hyt_ballα : y + t • (u : EuclideanSpace ℝ (Fin 2)) ∈ towerBall α := by
      apply hρ_sub
      rw [mem_ball, dist_eq_norm]
      have hsub_y : y + t • (u : EuclideanSpace ℝ (Fin 2)) - y =
          t • (u : EuclideanSpace ℝ (Fin 2)) := by abel
      rw [hsub_y, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hu_norm, mul_one]
      exact htρ
    have hyt_Uk : y + t • (u : EuclideanSpace ℝ (Fin 2)) ∈ levelUnion k :=
      mem_iUnion.2 ⟨α, hyt_ballα⟩
    have hyt_not_Uk1 : y + t • (u : EuclideanSpace ℝ (Fin 2)) ∉ levelUnion (k + 1) := by
      intro hmem
      rcases mem_iUnion.1 hmem with ⟨⟨β, n⟩, hβ⟩
      have hβ_parent : y + t • (u : EuclideanSpace ℝ (Fin 2)) ∈ towerBall β :=
        towerBall_succ_subset_parent β n hβ
      have hβα : β = α := by
        by_contra hne
        have hd := (towerClosedBall_pairwise_disjoint k hne).mono
          ball_subset_closedBall ball_subset_closedBall
        exact Set.disjoint_left.1 hd hβ_parent hyt_ballα
      subst hβα
      exact hray t ht0 htδ n hβ
    rcases Nat.even_or_odd k with ⟨m, hk_eq⟩ | ⟨m, hk_eq⟩
    · have hm2 : k = 2 * m := by omega
      rw [hm2] at hy_Uk hy_not_Uk1 hyt_Uk hyt_not_Uk1
      have hyZ : y ∈ targetSetZ := mem_targetSetZ_of_even hy_Uk hy_not_Uk1
      have hytZ : y + t • (u : EuclideanSpace ℝ (Fin 2)) ∈ targetSetZ :=
        mem_targetSetZ_of_even hyt_Uk hyt_not_Uk1
      simp [charFunZ, hyZ, hytZ]
    · rw [hk_eq] at hy_Uk hy_not_Uk1 hyt_Uk hyt_not_Uk1
      have hyZ : y ∉ targetSetZ := notMem_targetSetZ_of_odd hy_Uk hy_not_Uk1
      have hytZ : y + t • (u : EuclideanSpace ℝ (Fin 2)) ∉ targetSetZ :=
        notMem_targetSetZ_of_odd hyt_Uk hyt_not_Uk1
      simp [charFunZ, hyZ, hytZ]
  have hcompl_sub : Eᶜ ⊆ N0 ∪ (⋃ k : ℕ, Nm k) ∪ (⋂ k : ℕ, levelUnion k) := by
    intro y hy_notE
    by_cases h0 : y ∈ levelUnion 0
    · by_cases hall : ∀ k : ℕ, y ∈ levelUnion k
      · exact Or.inr (mem_iInter.2 hall)
      · push Not at hall
        classical
        let k₁ : ℕ := Nat.find hall
        have hk₁_not : y ∉ levelUnion k₁ := Nat.find_spec hall
        have hk₁_pos : 0 < k₁ := by
          by_contra hle
          have hk0 : k₁ = 0 := by omega
          rw [hk0] at hk₁_not
          exact hk₁_not h0
        have hk_mem : y ∈ levelUnion (k₁ - 1) := by
          by_contra hnot
          exact Nat.find_min hall (by omega : k₁ - 1 < k₁) hnot
        have hk_eq : k₁ - 1 + 1 = k₁ := by omega
        rw [← hk_eq] at hk₁_not
        left
        right
        refine mem_iUnion.2 ⟨k₁ - 1, ?_⟩
        by_contra hy_not_Nm
        exact hy_notE (hstepk (k₁ - 1) y hk_mem hk₁_not hy_not_Nm)
    · left
      left
      by_contra hy_not_N0
      exact hy_notE (hstep0 y h0 hy_not_N0)
  have hbad_null : volume (N0 ∪ (⋃ k : ℕ, Nm k) ∪ (⋂ k : ℕ, levelUnion k)) = 0 :=
    measure_union_null (measure_union_null hN0_null (measure_iUnion_null hNm_null))
      volume_iInter_levelUnion_eq_zero
  exact measure_mono_null hcompl_sub hbad_null

/-- For every generation `k` and every `α : TowerIdx k`, the set
`(towerBall α \ levelUnion (k + 1)) ∩ E` is nonempty. -/
private lemma exists_mem_goodSetE_in_diff (k : ℕ) (α : TowerIdx k) :
    ∃ y ∈ towerBall α, y ∉ levelUnion (k + 1) ∧ IsAEDirectionalDifferentiableAt charFunZ y := by
  set E := {x : EuclideanSpace ℝ (Fin 2) | IsAEDirectionalDifferentiableAt charFunZ x}
  set S_diff := towerBall α \ ⋃ n : ℕ,
    ball ((towerChildSystem α).center n) ((towerChildSystem α).radius n)
  have hpos : 0 < volume S_diff :=
    (towerChildSystem α).volume_diff_iUnion_pos (towerRadius_pos α)
  have hne : (S_diff ∩ E).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : S_diff ⊆ Eᶜ := fun y hy hyE ↦ by
      have : y ∈ S_diff ∩ E := ⟨hy, hyE⟩
      rw [hemp] at this
      exact this
    have h0 : volume S_diff = 0 := measure_mono_null hsub volume_compl_goodSetE_eq_zero
    rw [h0] at hpos
    exact lt_irrefl 0 hpos
  rcases hne with ⟨y, ⟨hy_ballα, hy_not_child⟩, hyE⟩
  refine ⟨y, hy_ballα, ?_, hyE⟩
  intro hy_Uk1
  rcases mem_iUnion.1 hy_Uk1 with ⟨⟨β, n⟩, hβ⟩
  have hβ_parent : y ∈ towerBall β := towerBall_succ_subset_parent β n hβ
  have hβα : β = α := by
    by_contra hne
    have hd := (towerClosedBall_pairwise_disjoint k hne).mono
      ball_subset_closedBall ball_subset_closedBall
    exact Set.disjoint_left.1 hd hβ_parent hy_ballα
  subst hβα
  exact hy_not_child (mem_iUnion.2 ⟨n, hβ⟩)

/-- The characteristic function `charFunZ` is nowhere continuous relative to `E`. -/
private lemma not_continuousWithinAt_charFunZ_goodSetE (x : EuclideanSpace ℝ (Fin 2)) :
    ¬ ContinuousWithinAt charFunZ
        {y : EuclideanSpace ℝ (Fin 2) | IsAEDirectionalDifferentiableAt charFunZ y} x := by
  set E := {y : EuclideanSpace ℝ (Fin 2) | IsAEDirectionalDifferentiableAt charFunZ y}
  intro hcont
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨ε, hε, hclose⟩ := hcont (1 / 2) (by norm_num)
  suffices hex : ∃ y ∈ E, y ∈ ball x ε ∧ charFunZ y ≠ charFunZ x by
    rcases hex with ⟨y, hyE, hyb, hne⟩
    have hdist : |charFunZ y - charFunZ x| < 1 / 2 := by
      simpa [Real.dist_eq] using hclose hyE hyb
    have hval : ∀ z, charFunZ z = 0 ∨ charFunZ z = 1 := fun z ↦ by
      by_cases hz : z ∈ targetSetZ
      · exact Or.inr (by simp [charFunZ, hz])
      · exact Or.inl (by simp [charFunZ, hz])
    rcases hval y with hy0 | hy1 <;> rcases hval x with hx0 | hx1
    · exact hne (hy0.trans hx0.symm)
    · rw [hy0, hx1] at hdist; norm_num at hdist
    · rw [hy1, hx0] at hdist; norm_num at hdist
    · exact hne (hy1.trans hx1.symm)
  by_cases h0 : x ∈ levelUnion 0
  · by_cases hall : ∀ k : ℕ, x ∈ levelUnion k
    · have hx_notZ : x ∉ targetSetZ := notMem_targetSetZ_of_mem_iInter (mem_iInter.2 hall)
      have hx_val : charFunZ x = 0 := by simp [charFunZ, hx_notZ]
      have htend : Tendsto (fun m : ℕ ↦ (1 : ℝ) / 4 ^ (2 * m + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ ((1 / 16 : ℝ) ^ m)) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h2 : (fun m : ℕ ↦ (1 : ℝ) / 4 ^ (2 * m + 1)) =
            fun m ↦ (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ m := by
          ext m
          rw [pow_succ, pow_mul, div_pow, one_pow]
          norm_num
        rw [h2]
        simpa using h1.const_mul (1 / 4 : ℝ)
      rw [Metric.tendsto_atTop] at htend
      obtain ⟨m, hm⟩ := htend (ε / 2) (half_pos hε)
      have hrad_lt : 2 * ((1 : ℝ) / 4 ^ (2 * m + 1)) < ε := by
        have h1 := hm m le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
        linarith
      rcases mem_iUnion.1 (hall (2 * m)) with ⟨α, hxα⟩
      obtain ⟨y, hyα, hy_not_next, hyE⟩ := exists_mem_goodSetE_in_diff (2 * m) α
      have hy_ball : y ∈ ball x ε := by
        have hxα' : ‖x - towerCenter α‖ < towerRadius α := by
          simpa [towerBall, mem_ball, dist_eq_norm] using hxα
        have hyα' : ‖y - towerCenter α‖ < towerRadius α := by
          simpa [towerBall, mem_ball, dist_eq_norm] using hyα
        rw [mem_ball, dist_eq_norm]
        have htri : ‖y - x‖ ≤ ‖y - towerCenter α‖ + ‖x - towerCenter α‖ := by
          have h1 : y - x = (y - towerCenter α) + (towerCenter α - x) := by abel
          rw [h1]
          calc
            ‖(y - towerCenter α) + (towerCenter α - x)‖
              ≤ ‖y - towerCenter α‖ + ‖towerCenter α - x‖ := norm_add_le _ _
            _ = ‖y - towerCenter α‖ + ‖x - towerCenter α‖ := by
                rw [norm_sub_rev (towerCenter α) x]
        have hr_le := towerRadius_le_pow (2 * m) α
        linarith
      have hyZ : y ∈ targetSetZ := mem_targetSetZ_of_even (mem_iUnion.2 ⟨α, hyα⟩) hy_not_next
      have hy_val : charFunZ y = 1 := by simp [charFunZ, hyZ]
      exact ⟨y, hyE, hy_ball, by rw [hy_val, hx_val]; norm_num⟩
    · push Not at hall
      classical
      let k₁ : ℕ := Nat.find hall
      have hk₁_not : x ∉ levelUnion k₁ := Nat.find_spec hall
      have hk₁_pos : 0 < k₁ := by
        by_contra hle
        have hk0 : k₁ = 0 := by omega
        rw [hk0] at hk₁_not
        exact hk₁_not h0
      have hk_mem : x ∈ levelUnion (k₁ - 1) := by
        by_contra hnot
        exact Nat.find_min hall (by omega : k₁ - 1 < k₁) hnot
      set k : ℕ := k₁ - 1
      have hk_eq : k + 1 = k₁ := by omega
      rw [← hk_eq] at hk₁_not
      rcases mem_iUnion.1 hk_mem with ⟨α, hx_ballα⟩
      have hx_not_child : x ∉ ⋃ n : ℕ,
          ball ((towerChildSystem α).center n) ((towerChildSystem α).radius n) := by
        intro hmem
        rcases mem_iUnion.1 hmem with ⟨n, hn⟩
        exact hk₁_not (mem_iUnion.2 ⟨(α, n), hn⟩)
      obtain ⟨n, hball_sub⟩ :=
        (towerChildSystem α).exists_ball_subset_ball isOpen_ball hx_ballα hx_not_child hε
      obtain ⟨y, hyβ, hy_not_k2, hyE⟩ := exists_mem_goodSetE_in_diff (k + 1) (α, n)
      have hy_in_eps : y ∈ ball x ε := hball_sub hyβ
      have hy_Uk1 : y ∈ levelUnion (k + 1) := mem_iUnion.2 ⟨(α, n), hyβ⟩
      rcases Nat.even_or_odd k with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
      · have hk2m : k = 2 * m := by omega
        rw [hk2m] at hk_mem hk₁_not hy_Uk1 hy_not_k2
        have hxZ : x ∈ targetSetZ := mem_targetSetZ_of_even hk_mem hk₁_not
        have hy_notZ : y ∉ targetSetZ := notMem_targetSetZ_of_odd hy_Uk1 hy_not_k2
        refine ⟨y, hyE, hy_in_eps, ?_⟩
        simp [charFunZ, hxZ, hy_notZ]
      · rw [hm_eq] at hk_mem hk₁_not hy_Uk1 hy_not_k2
        have hx_notZ : x ∉ targetSetZ := notMem_targetSetZ_of_odd hk_mem hk₁_not
        have hm2 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
        rw [hm2] at hy_Uk1 hy_not_k2
        have hyZ : y ∈ targetSetZ := mem_targetSetZ_of_even hy_Uk1 hy_not_k2
        refine ⟨y, hyE, hy_in_eps, ?_⟩
        simp [charFunZ, hx_notZ, hyZ]
  · have hx_notZ : x ∉ targetSetZ := notMem_targetSetZ_of_notMem_zero h0
    have hx_not_S0 : x ∉ ⋃ n : ℕ, ball (towerSystem0.center n) (towerSystem0.radius n) := h0
    obtain ⟨n, hball_sub⟩ :=
      towerSystem0.exists_ball_subset_ball isOpen_univ (mem_univ x) hx_not_S0 hε
    obtain ⟨y, hyα, hy_not_1, hyE⟩ := exists_mem_goodSetE_in_diff 0 n
    have hy_in_eps : y ∈ ball x ε := hball_sub hyα
    have hyZ : y ∈ targetSetZ :=
      mem_targetSetZ_of_even (m := 0) (mem_iUnion.2 ⟨n, hyα⟩) hy_not_1
    refine ⟨y, hyE, hy_in_eps, ?_⟩
    simp [charFunZ, hx_notZ, hyZ]

end IteratedTower

/-- Nowhere-relative-Lipschitz a.e.-directionally-differentiable characteristic function:
there exist sets $Z, E \subseteq \mathbb{R}^2$ such that $|\mathbb{R}^2 \setminus E| = 0$, the
characteristic function $\chi_Z$ is differentiable in $\mathcal{H}^1$-almost every direction at
every point of $E$, and $\chi_Z$ is nowhere Lipschitz (in fact nowhere continuous) relative to
$E$. -/
theorem exists_charFun_ae_dirDiff_nowhere_lipschitzRel :
    ∃ (Z E : Set (EuclideanSpace ℝ (Fin 2))),
      volume (Eᶜ) = 0 ∧
      (∀ x ∈ E, IsAEDirectionalDifferentiableAt (Set.indicator Z (fun _ ↦ (1 : ℝ))) x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        ¬ IsLipschitzAtRel (Set.indicator Z (fun _ ↦ (1 : ℝ))) E x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        ¬ ContinuousWithinAt (Set.indicator Z (fun _ ↦ (1 : ℝ))) E x) := by
  refine ⟨targetSetZ, {x | IsAEDirectionalDifferentiableAt charFunZ x},
    volume_compl_goodSetE_eq_zero,
    fun _ hx ↦ hx,
    fun x ↦ not_isLipschitzAtRel_of_not_continuousWithinAt
      (not_continuousWithinAt_charFunZ_goodSetE x),
    not_continuousWithinAt_charFunZ_goodSetE⟩

end Papers.arxiv_2012_00162

end
end
