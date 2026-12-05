module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. B. Paris, "On some F\'ejer-type
   trigonometric sums", arXiv:2012.01423, https://arxiv.org/abs/2012.01423. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01423.TailBounds

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fejér Tail Endpoint Roots, Overlap Inequalities, and Asymptotics

Endpoint roots $x_m^-$ and $x_m^+$ of $J_1(1)\sin x(1 + \cos x) = B_m$, interval membership,
superlevel-set characterizations, monotonicity, reflection bounds, asymptotics, Lemma 3
step-overlap inequalities, and Table 1 decimal enclosures ($m = 1, 2, 10$) for R. B. Paris,
*On some F\'ejer-type trigonometric sums* (`arXiv:2012.01423v1`). All declarations live strictly
in `namespace Papers.arxiv_2012_01423`.

## Main declarations

* **Endpoint roots and superlevel sets**: `fejerLowerRoot`, `fejerUpperRoot`,
  `fejerLowerRoot_def`, `fejerUpperRoot_def`, `fejerLowerRoot_spec`, `fejerUpperRoot_spec`,
  `fejerLowerRoot_mem_Ioo`, `fejerUpperRoot_mem_Ioo`, `fejerLowerRoot_eq_iff`,
  `fejerUpperRoot_eq_iff`, `fejerLowerRoot_lt_iff`, `lt_fejerLowerRoot_iff`,
  `lt_fejerUpperRoot_iff`, `fejerUpperRoot_lt_iff`, `fejerTailBound_le_iff_mem_Icc`,
  `fejerTailBound_lt_iff_mem_Ioo`, `strictAnti_fejerLowerRoot`, `strictMono_fejerUpperRoot`.
* **Reflection bounds and asymptotics**: `two_pi_div_three_lt_fejerUpperRoot`,
  `two_pi_div_three_lt_fejerUpperRoot_one`, `pi_sub_fejerUpperRoot_mem_Ioo`,
  `two_mul_fejerTailBound_div_lt_sin_pi_sub_fejerUpperRoot`,
  `isEquivalent_fejerLowerRoot_atTop`, `tendsto_fejerLowerRoot_atTop`,
  `isEquivalent_pi_sub_fejerUpperRoot_atTop`, `tendsto_fejerUpperRoot_atTop`.
* **Lemma 3 step-overlap inequalities**: `fejerLowerRoot_lt_pred_and_lt_div`,
  `div_lt_fejerUpperRoot_pred_and_lt`.
* **Table 1 numerical enclosures**: `fejerLowerRoot_one_div_pi_bounds`,
  `fejerUpperRoot_one_div_pi_bounds`, `fejerLowerRoot_two_div_pi_bounds`,
  `fejerUpperRoot_two_div_pi_bounds`, `fejerLowerRoot_one_lt`,
  `fejerLowerRoot_ten_div_pi_bounds`, `fejerUpperRoot_ten_div_pi_bounds`.

## Source correspondence

From `FejerSums.tex` (`arXiv:2012.01423v1`):
* §4, Table 1, Lemma 3 `\label{eLem2}`, and lines 557–558 (lines 439–558): `fejerLowerRoot`,
  `fejerUpperRoot`, `isEquivalent_fejerLowerRoot_atTop`,
  `isEquivalent_pi_sub_fejerUpperRoot_atTop`, `fejerLowerRoot_lt_pred_and_lt_div`,
  `div_lt_fejerUpperRoot_pred_and_lt`, `fejerLowerRoot_one_div_pi_bounds`,
  `fejerUpperRoot_one_div_pi_bounds`, `fejerLowerRoot_two_div_pi_bounds`,
  `fejerUpperRoot_two_div_pi_bounds`, `fejerLowerRoot_one_lt`, `fejerLowerRoot_ten_div_pi_bounds`,
  `fejerUpperRoot_ten_div_pi_bounds`.

## Formalization Notes

* §4 (`FejerSums.tex` lines 515–518, `arXiv:2012.01423v1`): for
  $\hat x_m^+ = \pi - x_m^+ \in (0, \pi/3)$ one has $1 - \cos \hat x_m^+ \in (0, 1/2)$, whence
  $\sin \hat x_m^+ > 2 B_m / J_1(1)$ (`two_mul_fejerTailBound_div_lt_sin_pi_sub_fejerUpperRoot`);
  `\label{eLem2}` holds unconditionally for $m \ge 2$ (`div_lt_fejerUpperRoot_pred_and_lt`).
-/

public section

noncomputable section

namespace Papers.arxiv_2012_01423

open Filter Set Asymptotics Real
open scoped Nat Topology Real

/-! ### Endpoint roots $x_m^-$ and $x_m^+$ and superlevel sets -/

private def fejerArch (x : ℝ) : ℝ := besselJ 1 1 * sin x * (1 + cos x)

private lemma fejerArch_def (x : ℝ) : fejerArch x = besselJ 1 1 * sin x * (1 + cos x) := rfl

private lemma continuous_fejerArch : Continuous fejerArch := by
  change Continuous fun x ↦ besselJ 1 1 * sin x * (1 + cos x)
  fun_prop

private lemma hasDerivAt_fejerArch (x : ℝ) :
    HasDerivAt fejerArch (besselJ 1 1 * ((2 * cos x - 1) * (cos x + 1))) x := by
  have hd : HasDerivAt (fun y ↦ besselJ 1 1 * (sin y * (1 + cos y)))
      (besselJ 1 1 * (cos x * (1 + cos x) + sin x * (-sin x))) x :=
    ((hasDerivAt_sin x).mul ((hasDerivAt_cos x).const_add 1)).const_mul (besselJ 1 1)
  rw [show (fun y ↦ besselJ 1 1 * (sin y * (1 + cos y))) = fejerArch from
    funext fun _ ↦ by rw [fejerArch_def]; ring] at hd
  exact hd.congr_deriv (by linear_combination -besselJ 1 1 * sin_sq x)

private lemma strictMonoOn_fejerArch : StrictMonoOn fejerArch (Icc 0 (π / 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 3)) continuous_fejerArch.continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx; rcases hx with ⟨hx1, hx2⟩; rw [(hasDerivAt_fejerArch x).deriv]
  have hcos : 1 / 2 < cos x := cos_pi_div_three ▸ strictAntiOn_cos ⟨hx1.le, by linarith [pi_pos]⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hx2
  exact mul_pos (besselJ_one_pos zero_le_one) (mul_pos (by linarith) (by linarith))

private lemma strictAntiOn_fejerArch : StrictAntiOn fejerArch (Icc (π / 3) π) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (π / 3) π) continuous_fejerArch.continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx; rcases hx with ⟨hx1, hx2⟩; rw [(hasDerivAt_fejerArch x).deriv]
  have hcos_hi : cos x < 1 / 2 := cos_pi_div_three ▸
    strictAntiOn_cos ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨by linarith [pi_pos], hx2.le⟩ hx1
  have hcos_lo : -1 < cos x := cos_pi ▸
    strictAntiOn_cos ⟨by linarith [pi_pos], hx2.le⟩ ⟨pi_pos.le, le_rfl⟩ hx2
  exact mul_neg_of_pos_of_neg (besselJ_one_pos zero_le_one)
    (mul_neg_of_neg_of_pos (by linarith) (by linarith))

private lemma fejerTailBound_lt_fejerArch_two_pi_div_three (m : ℕ) :
    fejerTailBound m < fejerArch (2 * π / 3) := by
  have hb0 : fejerTailBound m ≤ fejerTailBound 0 :=
    fejerTailBound_le_fejerTailBound_iff.mpr (Nat.zero_le m)
  have hb_hi : fejerTailBound 0 < 2 / 45 :=
    (fejerTailBound_sub_one_lt_of_one_le (m := 1) le_rfl).trans_eq
      (by norm_num [fejerTailMajorant_def, Nat.factorial])
  have hs3 : (1.7 : ℝ) < √3 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  rw [fejerArch_def, show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, cos_pi_sub,
    sin_pi_div_three, cos_pi_div_three]
  nlinarith [besselJ_one_one_bounds.1]

private lemma fejerTailBound_lt_fejerArch_pi_div_three (m : ℕ) :
    fejerTailBound m < fejerArch (π / 3) :=
  (fejerTailBound_lt_fejerArch_two_pi_div_three m).trans <|
    strictAntiOn_fejerArch ⟨le_rfl, by linarith [pi_pos]⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by linarith [pi_pos])

/-- Lower root $x_m^- \in (0, \pi / 3)$ solving $J_1(1)\sin x(1 + \cos x) = B_m$. -/
def fejerLowerRoot (m : ℕ) : ℝ :=
  sInf {x ∈ Icc 0 (π / 3) | fejerTailBound m ≤ besselJ 1 1 * sin x * (1 + cos x)}

/-- Upper root $x_m^+ \in (\pi / 3, \pi)$ solving $J_1(1)\sin x(1 + \cos x) = B_m$. -/
def fejerUpperRoot (m : ℕ) : ℝ :=
  sSup {x ∈ Icc (π / 3) π | fejerTailBound m ≤ besselJ 1 1 * sin x * (1 + cos x)}

/-- Unfolds `fejerLowerRoot` to its compact superlevel-infimum definition. -/
theorem fejerLowerRoot_def (m : ℕ) :
    fejerLowerRoot m =
      sInf {x ∈ Icc 0 (π / 3) | fejerTailBound m ≤ besselJ 1 1 * sin x * (1 + cos x)} := by rfl

/-- Unfolds `fejerUpperRoot` to its compact superlevel-supremum definition. -/
theorem fejerUpperRoot_def (m : ℕ) :
    fejerUpperRoot m =
      sSup {x ∈ Icc (π / 3) π | fejerTailBound m ≤ besselJ 1 1 * sin x * (1 + cos x)} := by rfl

private lemma exists_fejerLowerRoot_aux (m : ℕ) :
    fejerLowerRoot m ∈ Icc 0 (π / 3) ∧ fejerArch (fejerLowerRoot m) = fejerTailBound m := by
  have hf0 : fejerArch 0 = 0 := by simp [fejerArch_def]
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc (by positivity)
    continuous_fejerArch.continuousOn
    ⟨hf0.trans_le (fejerTailBound_pos m).le, (fejerTailBound_lt_fejerArch_pi_div_three m).le⟩
  have hset : {x ∈ Icc 0 (π / 3) | fejerTailBound m ≤ fejerArch x} = Icc x₀ (π / 3) := by
    ext x; simp only [mem_ofPred_eq, mem_Icc, ← hx₀_eq]
    exact ⟨fun ⟨hx, hle⟩ ↦ ⟨(strictMonoOn_fejerArch.le_iff_le hx₀_mem hx).mp hle, hx.2⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨⟨hx₀_mem.1.trans hx1, hx2⟩,
        (strictMonoOn_fejerArch.le_iff_le hx₀_mem ⟨hx₀_mem.1.trans hx1, hx2⟩).mpr hx1⟩⟩
  have heq : fejerLowerRoot m = x₀ := by
    change sInf {x ∈ Icc 0 (π / 3) | fejerTailBound m ≤ fejerArch x} = x₀
    rw [hset, csInf_Icc hx₀_mem.2]
  exact heq ▸ ⟨hx₀_mem, hx₀_eq⟩

private lemma exists_fejerUpperRoot_aux (m : ℕ) :
    fejerUpperRoot m ∈ Icc (π / 3) π ∧ fejerArch (fejerUpperRoot m) = fejerTailBound m := by
  have hfpi : fejerArch π = 0 := by simp [fejerArch_def]
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc' (by linarith [pi_pos])
    continuous_fejerArch.continuousOn
    ⟨hfpi.trans_le (fejerTailBound_pos m).le, (fejerTailBound_lt_fejerArch_pi_div_three m).le⟩
  have hset : {x ∈ Icc (π / 3) π | fejerTailBound m ≤ fejerArch x} = Icc (π / 3) x₁ := by
    ext x; simp only [mem_ofPred_eq, mem_Icc, ← hx₁_eq]
    exact ⟨fun ⟨hx, hle⟩ ↦ ⟨hx.1, (strictAntiOn_fejerArch.le_iff_ge hx₁_mem hx).mp hle⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨⟨hx1, hx2.trans hx₁_mem.2⟩,
        (strictAntiOn_fejerArch.le_iff_ge hx₁_mem ⟨hx1, hx2.trans hx₁_mem.2⟩).mpr hx2⟩⟩
  have heq : fejerUpperRoot m = x₁ := by
    change sSup {x ∈ Icc (π / 3) π | fejerTailBound m ≤ fejerArch x} = x₁
    rw [hset, csSup_Icc hx₁_mem.1]
  exact heq ▸ ⟨hx₁_mem, hx₁_eq⟩

/-- Defining root identity $J_1(1)\sin(x_m^-)(1 + \cos(x_m^-)) = B_m$. -/
@[simp, grind =]
theorem fejerLowerRoot_spec (m : ℕ) :
    besselJ 1 1 * sin (fejerLowerRoot m) * (1 + cos (fejerLowerRoot m)) = fejerTailBound m :=
  (exists_fejerLowerRoot_aux m).2

/-- Defining root identity $J_1(1)\sin(x_m^+)(1 + \cos(x_m^+)) = B_m$. -/
@[simp, grind =]
theorem fejerUpperRoot_spec (m : ℕ) :
    besselJ 1 1 * sin (fejerUpperRoot m) * (1 + cos (fejerUpperRoot m)) = fejerTailBound m :=
  (exists_fejerUpperRoot_aux m).2

/-- Open-interval membership $x_m^- \in (0, \pi / 3)$. -/
theorem fejerLowerRoot_mem_Ioo (m : ℕ) : fejerLowerRoot m ∈ Ioo 0 (π / 3) := by
  obtain ⟨hmem, hspec⟩ := exists_fejerLowerRoot_aux m
  refine ⟨lt_of_le_of_ne hmem.1 fun h0 ↦ ?_, lt_of_le_of_ne hmem.2 fun h1 ↦ ?_⟩
  · rw [← h0, show fejerArch 0 = 0 by simp [fejerArch_def]] at hspec
    exact (fejerTailBound_pos m).ne hspec
  · rw [h1] at hspec; exact (fejerTailBound_lt_fejerArch_pi_div_three m).ne hspec.symm

/-- Open-interval membership $x_m^+ \in (\pi / 3, \pi)$. -/
theorem fejerUpperRoot_mem_Ioo (m : ℕ) : fejerUpperRoot m ∈ Ioo (π / 3) π := by
  obtain ⟨hmem, hspec⟩ := exists_fejerUpperRoot_aux m
  refine ⟨lt_of_le_of_ne hmem.1 fun h0 ↦ ?_, lt_of_le_of_ne hmem.2 fun h1 ↦ ?_⟩
  · rw [← h0] at hspec; exact (fejerTailBound_lt_fejerArch_pi_div_three m).ne hspec.symm
  · rw [h1, show fejerArch π = 0 by simp [fejerArch_def]] at hspec
    exact (fejerTailBound_pos m).ne hspec

/-- Uniqueness of $x_m^-$ on $[0, \pi / 3]$. -/
theorem fejerLowerRoot_eq_iff {m : ℕ} {x : ℝ} (hx : x ∈ Icc 0 (π / 3)) :
    fejerLowerRoot m = x ↔ besselJ 1 1 * sin x * (1 + cos x) = fejerTailBound m :=
  ⟨fun h ↦ h ▸ fejerLowerRoot_spec m, fun h ↦
    strictMonoOn_fejerArch.injOn (Ioo_subset_Icc_self (fejerLowerRoot_mem_Ioo m)) hx
      ((fejerLowerRoot_spec m).trans h.symm)⟩

/-- Uniqueness of $x_m^+$ on $[\pi / 3, \pi]$. -/
theorem fejerUpperRoot_eq_iff {m : ℕ} {x : ℝ} (hx : x ∈ Icc (π / 3) π) :
    fejerUpperRoot m = x ↔ besselJ 1 1 * sin x * (1 + cos x) = fejerTailBound m :=
  ⟨fun h ↦ h ▸ fejerUpperRoot_spec m, fun h ↦
    strictAntiOn_fejerArch.injOn (Ioo_subset_Icc_self (fejerUpperRoot_mem_Ioo m)) hx
      ((fejerUpperRoot_spec m).trans h.symm)⟩

/-- Order comparison $x_m^- < x$ on $[0, \pi / 3]$. -/
theorem fejerLowerRoot_lt_iff {m : ℕ} {x : ℝ} (hx : x ∈ Icc 0 (π / 3)) :
    fejerLowerRoot m < x ↔ fejerTailBound m < besselJ 1 1 * sin x * (1 + cos x) :=
  (strictMonoOn_fejerArch.lt_iff_lt
      (Ioo_subset_Icc_self (fejerLowerRoot_mem_Ioo m)) hx).symm.trans
    (Iff.of_eq (congrArg (· < _) (fejerLowerRoot_spec m)))

/-- Order comparison $x < x_m^-$ on $[0, \pi / 3]$. -/
theorem lt_fejerLowerRoot_iff {m : ℕ} {x : ℝ} (hx : x ∈ Icc 0 (π / 3)) :
    x < fejerLowerRoot m ↔ besselJ 1 1 * sin x * (1 + cos x) < fejerTailBound m :=
  (strictMonoOn_fejerArch.lt_iff_lt hx
      (Ioo_subset_Icc_self (fejerLowerRoot_mem_Ioo m))).symm.trans
    (Iff.of_eq (congrArg (_ < ·) (fejerLowerRoot_spec m)))

/-- Order comparison $x < x_m^+$ on $[\pi / 3, \pi]$. -/
theorem lt_fejerUpperRoot_iff {m : ℕ} {x : ℝ} (hx : x ∈ Icc (π / 3) π) :
    x < fejerUpperRoot m ↔ fejerTailBound m < besselJ 1 1 * sin x * (1 + cos x) :=
  (strictAntiOn_fejerArch.lt_iff_gt
      (Ioo_subset_Icc_self (fejerUpperRoot_mem_Ioo m)) hx).symm.trans
    (Iff.of_eq (congrArg (· < _) (fejerUpperRoot_spec m)))

/-- Order comparison $x_m^+ < x$ on $[\pi / 3, \pi]$. -/
theorem fejerUpperRoot_lt_iff {m : ℕ} {x : ℝ} (hx : x ∈ Icc (π / 3) π) :
    fejerUpperRoot m < x ↔ besselJ 1 1 * sin x * (1 + cos x) < fejerTailBound m :=
  (strictAntiOn_fejerArch.lt_iff_gt hx
      (Ioo_subset_Icc_self (fejerUpperRoot_mem_Ioo m))).symm.trans
    (Iff.of_eq (congrArg (_ < ·) (fejerUpperRoot_spec m)))

/-- Closed superlevel-set characterization on $(0, \pi)$:
$B_m \le J_1(1)\sin x(1 + \cos x) \iff x \in [x_m^-, x_m^+]$. -/
theorem fejerTailBound_le_iff_mem_Icc {m : ℕ} {x : ℝ} (hx : x ∈ Ioo 0 π) :
    fejerTailBound m ≤ besselJ 1 1 * sin x * (1 + cos x) ↔
      x ∈ Icc (fejerLowerRoot m) (fejerUpperRoot m) := by
  rcases le_total x (π / 3) with hx1 | hx1
  · rw [← not_lt, ← lt_fejerLowerRoot_iff ⟨hx.1.le, hx1⟩, not_lt, mem_Icc]
    exact ⟨fun h ↦ ⟨h, hx1.trans (fejerUpperRoot_mem_Ioo m).1.le⟩, And.left⟩
  · rw [← not_lt, ← fejerUpperRoot_lt_iff ⟨hx1, hx.2.le⟩, not_lt, mem_Icc]
    exact ⟨fun h ↦ ⟨(fejerLowerRoot_mem_Ioo m).2.le.trans hx1, h⟩, And.right⟩

/-- Strict superlevel-set characterization on $(0, \pi)$:
$B_m < J_1(1)\sin x(1 + \cos x) \iff x \in (x_m^-, x_m^+)$. -/
theorem fejerTailBound_lt_iff_mem_Ioo {m : ℕ} {x : ℝ} (hx : x ∈ Ioo 0 π) :
    fejerTailBound m < besselJ 1 1 * sin x * (1 + cos x) ↔
      x ∈ Ioo (fejerLowerRoot m) (fejerUpperRoot m) := by
  rcases le_total x (π / 3) with hx1 | hx1
  · rw [← fejerLowerRoot_lt_iff ⟨hx.1.le, hx1⟩, mem_Ioo]
    exact ⟨fun h ↦ ⟨h, hx1.trans_lt (fejerUpperRoot_mem_Ioo m).1⟩, And.left⟩
  · rw [← lt_fejerUpperRoot_iff ⟨hx1, hx.2.le⟩, mem_Ioo]
    exact ⟨fun h ↦ ⟨(fejerLowerRoot_mem_Ioo m).2.trans_le hx1, h⟩, And.right⟩

/-- Strict decrease of the lower root sequence $m \mapsto x_m^-$. -/
theorem strictAnti_fejerLowerRoot : StrictAnti fejerLowerRoot := fun _ _ hmn ↦ by
  rw [fejerLowerRoot_lt_iff (Ioo_subset_Icc_self (fejerLowerRoot_mem_Ioo _)), fejerLowerRoot_spec]
  exact strictAnti_fejerTailBound hmn

/-- Strict increase of the upper root sequence $m \mapsto x_m^+$. -/
theorem strictMono_fejerUpperRoot : StrictMono fejerUpperRoot := fun _ _ hmn ↦ by
  rw [lt_fejerUpperRoot_iff (Ioo_subset_Icc_self (fejerUpperRoot_mem_Ioo _)), fejerUpperRoot_spec]
  exact strictAnti_fejerTailBound hmn

@[simp, grind =]
theorem fejerLowerRoot_lt_fejerLowerRoot_iff {m n : ℕ} :
    fejerLowerRoot m < fejerLowerRoot n ↔ n < m := strictAnti_fejerLowerRoot.lt_iff_gt

@[simp, grind =]
theorem fejerLowerRoot_le_fejerLowerRoot_iff {m n : ℕ} :
    fejerLowerRoot m ≤ fejerLowerRoot n ↔ n ≤ m := strictAnti_fejerLowerRoot.le_iff_ge

@[simp, grind =]
theorem fejerLowerRoot_inj {m n : ℕ} : fejerLowerRoot m = fejerLowerRoot n ↔ m = n :=
  strictAnti_fejerLowerRoot.injective.eq_iff

@[simp, grind =]
theorem fejerUpperRoot_lt_fejerUpperRoot_iff {m n : ℕ} :
    fejerUpperRoot m < fejerUpperRoot n ↔ m < n := strictMono_fejerUpperRoot.lt_iff_lt

@[simp, grind =]
theorem fejerUpperRoot_le_fejerUpperRoot_iff {m n : ℕ} :
    fejerUpperRoot m ≤ fejerUpperRoot n ↔ m ≤ n := strictMono_fejerUpperRoot.le_iff_le

@[simp, grind =]
theorem fejerUpperRoot_inj {m n : ℕ} : fejerUpperRoot m = fejerUpperRoot n ↔ m = n :=
  strictMono_fejerUpperRoot.injective.eq_iff

/-! ### Reflection bounds, asymptotics, and Lemma 3 step-overlap inequalities -/

/-- Every upper root satisfies $2\pi / 3 < x_m^+$. -/
theorem two_pi_div_three_lt_fejerUpperRoot (m : ℕ) : 2 * π / 3 < fejerUpperRoot m :=
  (lt_fejerUpperRoot_iff ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).mpr
    (fejerTailBound_lt_fejerArch_two_pi_div_three m)

/-- In particular, $2\pi / 3 < x_1^+$. -/
theorem two_pi_div_three_lt_fejerUpperRoot_one : 2 * π / 3 < fejerUpperRoot 1 :=
  two_pi_div_three_lt_fejerUpperRoot 1

/-- Reflected upper root $\hat x_m^+ = \pi - x_m^+$ lies in $(0, \pi / 3)$ for every $m$. -/
theorem pi_sub_fejerUpperRoot_mem_Ioo (m : ℕ) : π - fejerUpperRoot m ∈ Ioo 0 (π / 3) :=
  ⟨by linarith [(fejerUpperRoot_mem_Ioo m).2], by linarith [two_pi_div_three_lt_fejerUpperRoot m]⟩

/-- For every $m \in \mathbb{N}$, $\frac{2 B_m}{J_1(1)} < \sin(\pi - x_m^+)$, since
$\pi - x_m^+ \in (0, \pi / 3)$ implies $1 - \cos(\pi - x_m^+) < 1 / 2$. -/
theorem two_mul_fejerTailBound_div_lt_sin_pi_sub_fejerUpperRoot (m : ℕ) :
    2 * fejerTailBound m / besselJ 1 1 < sin (π - fejerUpperRoot m) := by
  set u := π - fejerUpperRoot m
  rcases pi_sub_fejerUpperRoot_mem_Ioo m with ⟨hu1, hu2⟩
  have hspec : (besselJ 1 1 * sin u) * (1 - cos u) = fejerTailBound m := by
    have hs := fejerUpperRoot_spec m
    rw [show fejerUpperRoot m = π - u by dsimp [u]; ring, sin_pi_sub, cos_pi_sub] at hs; linarith
  have hcos : 1 / 2 < cos u := cos_pi_div_three ▸
    strictAntiOn_cos ⟨hu1.le, by linarith [pi_pos]⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hu2
  have hJ : 0 < besselJ 1 1 := besselJ_one_pos zero_le_one
  have hJs : 0 < besselJ 1 1 * sin u :=
    mul_pos hJ (sin_pos_of_pos_of_lt_pi hu1 (by linarith [pi_pos]))
  rw [div_lt_iff₀ hJ, ← hspec]; nlinarith

private lemma one_sub_cos_eq_two_mul_sin_half_sq (u : ℝ) : 1 - cos u = 2 * sin (u / 2) ^ 2 := by
  have hc := cos_two_mul' (u / 2); rw [show 2 * (u / 2) = u by ring] at hc
  linarith [sin_sq_add_cos_sq (u / 2)]

private lemma one_add_cos_eq_two_sub_two_mul_sin_half_sq (u : ℝ) :
    1 + cos u = 2 - 2 * sin (u / 2) ^ 2 := by
  linarith [one_sub_cos_eq_two_mul_sin_half_sq u]

/-- Asymptotic equivalence $x_m^- \sim \frac{B_m}{2 J_1(1)}$ as $m \to \infty$. -/
theorem isEquivalent_fejerLowerRoot_atTop :
    IsEquivalent atTop fejerLowerRoot (fun m ↦ fejerTailBound m / (2 * besselJ 1 1)) := by
  have hJ : 0 < besselJ 1 1 := besselJ_one_pos zero_le_one
  have hx_lim : Tendsto fejerLowerRoot atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ (fejerLowerRoot_mem_Ioo m).1.le) (fun m ↦ ?_)
      (by simpa using (tendsto_fejerTailBound_atTop.const_mul π).div_const (3 * besselJ 1 1))
    rcases fejerLowerRoot_mem_Ioo m with ⟨hx1, hx2⟩
    have hsin : 2 / π * fejerLowerRoot m ≤ sin (fejerLowerRoot m) :=
      mul_le_sin hx1.le (by linarith [pi_pos])
    have hcos : 1 / 2 < cos (fejerLowerRoot m) := cos_pi_div_three ▸
      strictAntiOn_cos ⟨hx1.le, by linarith [pi_pos]⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        hx2
    have hprod : besselJ 1 1 * (2 / π * fejerLowerRoot m) * (3 / 2) ≤ fejerTailBound m := by
      rw [← fejerLowerRoot_spec m]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsin hJ.le) (by linarith) (by positivity)
        (mul_nonneg hJ.le ((mul_nonneg (div_nonneg zero_le_two pi_pos.le) hx1.le).trans hsin))
    rw [le_div_iff₀ (by positivity)]
    have heq : fejerLowerRoot m * (3 * besselJ 1 1) =
        π * (besselJ 1 1 * (2 / π * fejerLowerRoot m) * (3 / 2)) := by field_simp [pi_pos.ne']
    nlinarith [pi_pos]
  refine (isEquivalent_of_tendsto_one ?_).symm
  have hne : Tendsto fejerLowerRoot atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within fejerLowerRoot
      hx_lim (Eventually.of_forall fun m ↦ (fejerLowerRoot_mem_Ioo m).1.ne')
  have hcos : Tendsto (fun m : ℕ ↦ (1 + cos (fejerLowerRoot m)) / 2) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (((continuous_cos.tendsto 0).comp hx_lim).const_add 1).div_const 2
  have hprod : Tendsto (fun m : ℕ ↦ (sin (fejerLowerRoot m) / fejerLowerRoot m) *
      ((1 + cos (fejerLowerRoot m)) / 2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (tendsto_sin_div_nhdsNE_zero.comp hne).mul hcos
  refine hprod.congr fun m ↦ ?_
  dsimp only [Pi.div_apply]; rw [← fejerLowerRoot_spec m]
  have hx : fejerLowerRoot m ≠ 0 := (fejerLowerRoot_mem_Ioo m).1.ne'
  field_simp [hJ.ne', hx]

/-- Convergence $x_m^- \to 0$ as $m \to \infty$. -/
theorem tendsto_fejerLowerRoot_atTop : Tendsto fejerLowerRoot atTop (𝓝 0) :=
  isEquivalent_fejerLowerRoot_atTop.symm.tendsto_nhds
    (by simpa using tendsto_fejerTailBound_atTop.div_const (2 * besselJ 1 1))

/-- Asymptotic equivalence $\pi - x_m^+ \sim \left(\frac{2 B_m}{J_1(1)}\right)^{1/3}$ as
$m \to \infty$. -/
theorem isEquivalent_pi_sub_fejerUpperRoot_atTop :
    IsEquivalent atTop (fun m ↦ π - fejerUpperRoot m)
      (fun m ↦ (2 * fejerTailBound m / besselJ 1 1) ^ (1 / 3 : ℝ)) := by
  have hJ : 0 < besselJ 1 1 := besselJ_one_pos zero_le_one
  let u : ℕ → ℝ := fun m ↦ π - fejerUpperRoot m
  have hrpow : Continuous fun t : ℝ ↦ t ^ (1 / 3 : ℝ) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)
  have hu3 : Tendsto (fun m : ℕ ↦ u m ^ 3) atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ pow_nonneg (pi_sub_fejerUpperRoot_mem_Ioo m).1.le 3) (fun m ↦ ?_)
      (by simpa using
        (tendsto_fejerTailBound_atTop.const_mul (π ^ 3)).div_const (4 * besselJ 1 1))
    rcases pi_sub_fejerUpperRoot_mem_Ioo m with ⟨hu1, hu2⟩
    have hspec : 2 * besselJ 1 1 * sin (u m) * sin (u m / 2) ^ 2 = fejerTailBound m := by
      have hs := fejerUpperRoot_spec m
      rw [show fejerUpperRoot m = π - u m by dsimp [u]; ring, sin_pi_sub, cos_pi_sub,
        ← sub_eq_add_neg, one_sub_cos_eq_two_mul_sin_half_sq] at hs; linarith
    have hs1 : 2 / π * u m ≤ sin (u m) := mul_le_sin hu1.le (by linarith [pi_pos])
    have hs2 : u m / π ≤ sin (u m / 2) := by
      simpa [show 2 / π * (u m / 2) = u m / π by ring] using
        mul_le_sin (half_pos hu1).le (by linarith [pi_pos])
    have hle : 2 * besselJ 1 1 * (2 / π * u m) * (u m / π) ^ 2 ≤ fejerTailBound m := by
      rw [← hspec]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by positivity))
        (pow_le_pow_left₀ (div_nonneg hu1.le pi_pos.le) hs2 2) (by positivity)
        (mul_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi hu1.le (by linarith [pi_pos])))
    rw [le_div_iff₀ (by positivity), show u m ^ 3 * (4 * besselJ 1 1) =
      π ^ 3 * (2 * besselJ 1 1 * (2 / π * u m) * (u m / π) ^ 2) by field_simp [pi_pos.ne']; ring]
    exact mul_le_mul_of_nonneg_left hle (pow_nonneg pi_pos.le 3)
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    have hpow := (hrpow.tendsto 0).comp hu3; rw [zero_rpow (by norm_num)] at hpow
    refine hpow.congr fun m ↦ ?_; dsimp only [Function.comp_apply]
    rw [← rpow_natCast, ← rpow_mul (pi_sub_fejerUpperRoot_mem_Ioo m).1.le,
      show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, rpow_one]
  refine (isEquivalent_of_tendsto_one ?_).symm
  have hu_ne : Tendsto u atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
      (Eventually.of_forall fun m ↦ (pi_sub_fejerUpperRoot_mem_Ioo m).1.ne')
  have hu2_ne : Tendsto (fun m ↦ u m / 2) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hu_lim.div_const 2)
      (Eventually.of_forall fun m ↦ (half_pos (pi_sub_fejerUpperRoot_mem_Ioo m).1).ne')
  have hcube : Tendsto (fun m : ℕ ↦ (2 * fejerTailBound m / besselJ 1 1) / u m ^ 3) atTop
      (𝓝 1) := by
    have hp : Tendsto (fun m : ℕ ↦ (sin (u m) / u m) * (sin (u m / 2) / (u m / 2)) ^ 2) atTop
        (𝓝 1) := by
      simpa [Function.comp_def] using (tendsto_sin_div_nhdsNE_zero.comp hu_ne).mul
        ((tendsto_sin_div_nhdsNE_zero.comp hu2_ne).pow 2)
    refine hp.congr fun m ↦ ?_
    have hspec : fejerTailBound m = 2 * besselJ 1 1 * sin (u m) * sin (u m / 2) ^ 2 := by
      have hs := fejerUpperRoot_spec m
      rw [show fejerUpperRoot m = π - u m by dsimp [u]; ring, sin_pi_sub, cos_pi_sub,
        ← sub_eq_add_neg, one_sub_cos_eq_two_mul_sin_half_sq] at hs; linarith
    have hum : u m ≠ 0 := (pi_sub_fejerUpperRoot_mem_Ioo m).1.ne'
    rw [hspec]; field_simp [hJ.ne', hum]
  have hlim := (hrpow.tendsto 1).comp hcube; rw [one_rpow (1 / 3 : ℝ)] at hlim
  refine hlim.congr fun m ↦ ?_; dsimp only [Function.comp_apply, Pi.div_apply, u]
  have hnum : 0 ≤ 2 * fejerTailBound m / besselJ 1 1 :=
    div_nonneg (by linarith [fejerTailBound_pos m]) hJ.le
  have hden : 0 < π - fejerUpperRoot m := (pi_sub_fejerUpperRoot_mem_Ioo m).1
  rw [div_rpow hnum (pow_nonneg hden.le 3), ← rpow_natCast (π - fejerUpperRoot m),
    ← rpow_mul hden.le, show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, rpow_one]

/-- Convergence $x_m^+ \to \pi$ as $m \to \infty$. -/
theorem tendsto_fejerUpperRoot_atTop : Tendsto fejerUpperRoot atTop (𝓝 π) := by
  have hrpow : Continuous fun t : ℝ ↦ t ^ (1 / 3 : ℝ) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)
  have hrhs : Tendsto (fun m : ℕ ↦ (2 * fejerTailBound m / besselJ 1 1) ^ (1 / 3 : ℝ))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ 2 * fejerTailBound m / besselJ 1 1) atTop (𝓝 0) := by
      simpa using (tendsto_fejerTailBound_atTop.const_mul 2).div_const (besselJ 1 1)
    simpa [Function.comp_def, zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
      (hrpow.tendsto 0).comp h0
  have hu := isEquivalent_pi_sub_fejerUpperRoot_atTop.symm.tendsto_nhds hrhs
  simpa using (tendsto_const_nhds (x := π)).sub hu

/-- Step-overlap ordering for lower roots:
$x_m^- < x_{m-1}^- < \frac{\pi}{2m + 1}$ for every $m \ge 2$. -/
theorem fejerLowerRoot_lt_pred_and_lt_div {m : ℕ} (hm : 2 ≤ m) :
    fejerLowerRoot m < fejerLowerRoot (m - 1) ∧ fejerLowerRoot (m - 1) < π / (2 * m + 1) := by
  refine ⟨strictAnti_fejerLowerRoot (by omega), ?_⟩
  set θ := π / (2 * (m : ℝ) + 1)
  have hm_real : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hden : 0 < 2 * (m : ℝ) + 1 := by positivity
  have hθ_lt : θ < π / 3 := div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)
  have hθ_pos : 0 < θ := div_pos pi_pos hden
  rw [fejerLowerRoot_lt_iff ⟨hθ_pos.le, hθ_lt.le⟩]
  have hcos : 1 / 2 < cos θ := cos_pi_div_three ▸
    strictAntiOn_cos ⟨hθ_pos.le, by linarith [pi_pos]⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hθ_lt
  have hsin_pos : 0 < besselJ 1 1 * sin θ :=
    mul_pos (besselJ_one_pos zero_le_one) (sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [pi_pos]))
  nlinarith [two_mul_fejerTailBound_sub_one_lt_besselJ_one_mul_sin hm]

private lemma sq_two_mul_add_one_le_two_mul_factorial {m : ℕ} (hm : 2 ≤ m) :
    (2 * m + 1) ^ 2 ≤ 2 * (2 * m).factorial := by
  refine Nat.le_induction (by decide) (fun k hk ih ↦ ?_) m hm
  have hstep : (2 * (k + 1)).factorial =
      (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  nlinarith

/-- Step-overlap ordering for upper roots:
$\frac{2m\pi}{2m + 1} < x_{m-1}^+ < x_m^+$ for every $m \ge 2$. -/
theorem div_lt_fejerUpperRoot_pred_and_lt {m : ℕ} (hm : 2 ≤ m) :
    2 * m * π / (2 * m + 1) < fejerUpperRoot (m - 1) ∧
      fejerUpperRoot (m - 1) < fejerUpperRoot m := by
  refine ⟨?_, strictMono_fejerUpperRoot (by omega)⟩
  set θ := π / (2 * (m : ℝ) + 1)
  have hm_real : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hden : 0 < 2 * (m : ℝ) + 1 := by positivity
  have hθ_pos : 0 < θ := div_pos pi_pos hden
  have hθ_lt : θ < π / 3 := div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)
  have hx_eq : 2 * (m : ℝ) * π / (2 * (m : ℝ) + 1) = π - θ := by
    dsimp [θ]; field_simp [hden.ne']; ring
  rw [lt_fejerUpperRoot_iff ⟨by linarith, by linarith⟩, hx_eq,
    sin_pi_sub, cos_pi_sub, ← sub_eq_add_neg, one_sub_cos_eq_two_mul_sin_half_sq]
  have hs1 : 2 / (2 * (m : ℝ) + 1) ≤ sin θ := by
    simpa [θ, show 2 / π * (π / (2 * (m : ℝ) + 1)) = 2 / (2 * (m : ℝ) + 1) by
      field_simp [pi_pos.ne', hden.ne']] using mul_le_sin hθ_pos.le (by linarith [pi_pos])
  have hs2 : 1 / (2 * (m : ℝ) + 1) ≤ sin (θ / 2) := by
    simpa [θ, show 2 / π * (π / (2 * (m : ℝ) + 1) / 2) = 1 / (2 * (m : ℝ) + 1) by
      field_simp [pi_pos.ne', hden.ne']] using
      mul_le_sin (half_pos hθ_pos).le (by linarith [pi_pos])
  have hJ : 0 < besselJ 1 1 := besselJ_one_pos zero_le_one
  have harch_lo : 4 * besselJ 1 1 / (2 * (m : ℝ) + 1) ^ 3 ≤
      besselJ 1 1 * sin θ * (2 * sin (θ / 2) ^ 2) := by
    calc 4 * besselJ 1 1 / (2 * (m : ℝ) + 1) ^ 3
        = besselJ 1 1 * (2 / (2 * (m : ℝ) + 1)) * (2 * (1 / (2 * (m : ℝ) + 1)) ^ 2) := by
          field_simp [hden.ne']; ring
      _ ≤ besselJ 1 1 * sin θ * (2 * sin (θ / 2) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs1 hJ.le)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs2 2) zero_le_two)
            (by positivity) (mul_nonneg hJ.le ((div_nonneg zero_le_two hden.le).trans hs1))
  have hfac_sq : (2 * (m : ℝ) + 1) ^ 2 ≤ 2 * ((2 * m).factorial : ℝ) := by
    exact_mod_cast sq_two_mul_add_one_le_two_mul_factorial hm
  have hmaj_le : fejerTailMajorant m * (2 * (m : ℝ) + 1) ^ 2 ≤ 8 / 63 := by
    rw [fejerTailMajorant_def]
    have hpow : (4 : ℝ)⁻¹ ^ m ≤ 1 / 16 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans_eq (by norm_num)
    have hdiv : (2 * (m : ℝ) + 1) ^ 2 / ((2 * m).factorial : ℝ) ≤ 2 :=
      (div_le_iff₀ (by positivity)).mpr hfac_sq
    have hrat : 16 * (m : ℝ) ^ 2 / (16 * (m : ℝ) ^ 2 - 1) ≤ 64 / 63 := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
    calc (4 : ℝ)⁻¹ ^ m / (2 * m).factorial *
          (16 * (m : ℝ) ^ 2 / (16 * (m : ℝ) ^ 2 - 1)) * (2 * (m : ℝ) + 1) ^ 2
        = (4 : ℝ)⁻¹ ^ m * ((2 * (m : ℝ) + 1) ^ 2 / (2 * m).factorial) *
            (16 * (m : ℝ) ^ 2 / (16 * (m : ℝ) ^ 2 - 1)) := by ring
      _ ≤ (1 / 16 : ℝ) * 2 * (64 / 63) :=
          mul_le_mul (mul_le_mul hpow hdiv (by positivity) (by norm_num)) hrat
            (div_nonneg (by positivity) (by nlinarith)) (by norm_num)
      _ = 8 / 63 := by norm_num
  refine lt_of_lt_of_le ?_ harch_lo
  calc fejerTailBound (m - 1)
      < fejerTailMajorant m / (2 * (m : ℝ) + 1) := fejerTailBound_sub_one_lt hm
    _ = (fejerTailMajorant m * (2 * (m : ℝ) + 1) ^ 2) / (2 * (m : ℝ) + 1) ^ 3 := by
        field_simp [hden.ne']
    _ ≤ (8 / 63 : ℝ) / (2 * (m : ℝ) + 1) ^ 3 := by gcongr
    _ < 4 * besselJ 1 1 / (2 * (m : ℝ) + 1) ^ 3 :=
        div_lt_div_of_pos_right (by linarith [besselJ_one_one_bounds.1]) (by positivity)

/-! ### Numerical enclosures for $x_1^\pm / \pi$, $x_2^\pm / \pi$, and $x_{10}^\pm / \pi$ -/

private lemma sub_cube_div_six_pos_and_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1.1) :
    0 < a - a ^ 3 / 6 ∧ a - a ^ 3 / 6 < b - b ^ 3 / 6 := by
  have ha2 : a ^ 2 < 1.22 := by nlinarith
  have hb2 : b ^ 2 < 1.22 := by nlinarith
  have hab_prod : a * b < 1.22 := by nlinarith
  have h1 : 0 < a * (1 - a ^ 2 / 6) := mul_pos ha (by linarith)
  have h2 : 0 < (b - a) * (1 - (b ^ 2 + b * a + a ^ 2) / 6) := mul_pos (by linarith) (by linarith)
  exact ⟨by linarith [show a - a ^ 3 / 6 = a * (1 - a ^ 2 / 6) by ring],
    by linarith [show (b - b ^ 3 / 6) - (a - a ^ 3 / 6) =
      (b - a) * (1 - (b ^ 2 + b * a + a ^ 2) / 6) by ring]⟩

private lemma fejerLowerRoot_div_pi_enclosure (m : ℕ) (rLo rHi bLo bHi : ℝ)
    (hr : 0 < rLo ∧ rLo < rHi ∧ rHi < 1 / 3)
    (hb : bLo < fejerTailBound m ∧ fejerTailBound m < bHi)
    (hA : 0.4400506 * (rLo * 3.141593) * 2 ≤ bLo)
    (hB : bHi ≤ 0.44005058 * (rHi * 3.141592 - (rHi * 3.141592) ^ 3 / 6) *
      (2 - (rHi * 3.141593) ^ 2 / 2)) :
    rLo < fejerLowerRoot m / π ∧ fejerLowerRoot m / π < rHi := by
  have hJ := besselJ_one_one_tight
  refine ⟨(lt_div_iff₀ pi_pos).mpr ?_, (div_lt_iff₀ pi_pos).mpr ?_⟩
  · set x := rLo * π
    have hx_pos : 0 < x := mul_pos hr.1 pi_pos
    rw [lt_fejerLowerRoot_iff ⟨hx_pos.le, by dsimp [x]; nlinarith [pi_pos]⟩]
    have hx_hi : x < rLo * 3.141593 := mul_lt_mul_of_pos_left pi_lt_d6 hr.1
    have hsin_nn : 0 ≤ sin x :=
      sin_nonneg_of_nonneg_of_le_pi hx_pos.le (by dsimp [x]; nlinarith [pi_pos])
    calc besselJ 1 1 * sin x * (1 + cos x)
        ≤ 0.4400506 * x * 2 :=
          mul_le_mul (mul_le_mul hJ.2.le (sin_lt hx_pos).le hsin_nn (by norm_num))
            (by linarith [cos_le_one x]) (by linarith [neg_one_le_cos x]) (by positivity)
      _ < 0.4400506 * (rLo * 3.141593) * 2 := by linarith
      _ < fejerTailBound m := hA.trans_lt hb.1
  · set x := rHi * π
    have hrHi : 0 < rHi := hr.1.trans hr.2.1
    have hx_pos : 0 < x := mul_pos hrHi pi_pos
    rw [fejerLowerRoot_lt_iff ⟨hx_pos.le, by dsimp [x]; nlinarith [pi_pos]⟩]
    set xL := rHi * 3.141592; set xU := rHi * 3.141593
    have hxU : x < xU := mul_lt_mul_of_pos_left pi_lt_d6 hrHi
    have hxU_lt : xU < 1.1 := by dsimp [xU]; nlinarith
    obtain ⟨hc1_pos, hcub⟩ := sub_cube_div_six_pos_and_lt (mul_pos hrHi (by norm_num))
      (mul_lt_mul_of_pos_left pi_gt_d6 hrHi) (hxU.trans hxU_lt).le
    have hcos_lo : 2 - xU ^ 2 / 2 < 1 + cos x := by
      rw [one_add_cos_eq_two_sub_two_mul_sin_half_sq]
      have hsq : sin (x / 2) ^ 2 < (xU / 2) ^ 2 :=
        pow_lt_pow_left₀ ((sin_lt (half_pos hx_pos)).trans (by linarith))
          (sin_nonneg_of_nonneg_of_le_pi (half_pos hx_pos).le (by dsimp [x]; nlinarith [pi_pos]))
          (by omega)
      linarith
    calc fejerTailBound m
        < 0.44005058 * (xL - xL ^ 3 / 6) * (2 - xU ^ 2 / 2) := hb.2.trans_le hB
      _ < besselJ 1 1 * sin x * (1 + cos x) :=
          mul_lt_mul'' (mul_lt_mul'' hJ.1 (hcub.trans (sin_gt_sub_cube hx_pos))
            (by norm_num) hc1_pos.le) hcos_lo (by positivity) (by nlinarith)

private lemma fejerUpperRoot_div_pi_enclosure (m : ℕ) (cLo cHi bLo bHi : ℝ)
    (hc : 2 / 3 < cLo ∧ cLo < cHi ∧ cHi < 1)
    (hb : bLo < fejerTailBound m ∧ fejerTailBound m < bHi)
    (hA : bHi ≤ 0.44005058 * ((1 - cLo) * 3.141592 - ((1 - cLo) * 3.141592) ^ 3 / 6) *
      (2 * (((1 - cLo) * 3.141592) / 2 - (((1 - cLo) * 3.141592) / 2) ^ 3 / 6) ^ 2))
    (hB : 0.4400506 * ((1 - cHi) * 3.141593) * (((1 - cHi) * 3.141593) ^ 2 / 2) ≤ bLo) :
    cLo < fejerUpperRoot m / π ∧ fejerUpperRoot m / π < cHi := by
  have hJ := besselJ_one_one_tight
  refine ⟨(lt_div_iff₀ pi_pos).mpr ?_, (div_lt_iff₀ pi_pos).mpr ?_⟩
  · set u := (1 - cLo) * π
    have hu_pos : 0 < u := mul_pos (by linarith) pi_pos
    rw [lt_fejerUpperRoot_iff ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩,
      show cLo * π = π - u by dsimp [u]; ring, sin_pi_sub, cos_pi_sub, ← sub_eq_add_neg,
      one_sub_cos_eq_two_mul_sin_half_sq]
    set uL := (1 - cLo) * 3.141592
    have huL_pos : 0 < uL := mul_pos (by linarith) (by norm_num)
    have huL_lt : uL < u := mul_lt_mul_of_pos_left pi_gt_d6 (by linarith)
    have hu_lt11 : u ≤ 1.1 := by dsimp [u]; nlinarith [pi_lt_d6]
    obtain ⟨hc1_pos, hcub1⟩ := sub_cube_div_six_pos_and_lt huL_pos huL_lt hu_lt11
    obtain ⟨hc2_pos, hcub2⟩ := sub_cube_div_six_pos_and_lt (half_pos huL_pos)
      (by linarith : uL / 2 < u / 2) (by linarith)
    have hsq : 2 * (uL / 2 - (uL / 2) ^ 3 / 6) ^ 2 < 2 * sin (u / 2) ^ 2 :=
      mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ (hcub2.trans (sin_gt_sub_cube (half_pos hu_pos))) hc2_pos.le (by omega))
        two_pos
    calc fejerTailBound m
        < 0.44005058 * (uL - uL ^ 3 / 6) * (2 * (uL / 2 - (uL / 2) ^ 3 / 6) ^ 2) :=
          hb.2.trans_le hA
      _ < besselJ 1 1 * sin u * (2 * sin (u / 2) ^ 2) :=
          mul_lt_mul'' (mul_lt_mul'' hJ.1 (hcub1.trans (sin_gt_sub_cube hu_pos))
            (by norm_num) hc1_pos.le) hsq (by positivity) (by positivity)
  · set u := (1 - cHi) * π
    have hu_pos : 0 < u := mul_pos (by linarith) pi_pos
    rw [fejerUpperRoot_lt_iff ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩,
      show cHi * π = π - u by dsimp [u]; ring, sin_pi_sub, cos_pi_sub, ← sub_eq_add_neg,
      one_sub_cos_eq_two_mul_sin_half_sq]
    set uU := (1 - cHi) * 3.141593
    have huU : u < uU := mul_lt_mul_of_pos_left pi_lt_d6 (by linarith)
    have hsin_u_nn : 0 ≤ sin u :=
      sin_nonneg_of_nonneg_of_le_pi hu_pos.le (by dsimp [u]; nlinarith [pi_pos])
    have hsq : 2 * sin (u / 2) ^ 2 < uU ^ 2 / 2 := by
      have hp : sin (u / 2) ^ 2 < (uU / 2) ^ 2 :=
        pow_lt_pow_left₀ ((sin_lt (half_pos hu_pos)).trans (by linarith))
          (sin_nonneg_of_nonneg_of_le_pi (half_pos hu_pos).le (by dsimp [u]; nlinarith [pi_pos]))
          (by omega)
      linarith
    calc besselJ 1 1 * sin u * (2 * sin (u / 2) ^ 2)
        < 0.4400506 * uU * (uU ^ 2 / 2) :=
          mul_lt_mul'' (mul_lt_mul'' hJ.2 ((sin_lt hu_pos).trans huU)
            (besselJ_one_pos zero_le_one).le hsin_u_nn) hsq
            (mul_nonneg (besselJ_one_pos zero_le_one).le hsin_u_nn) (by positivity)
      _ < fejerTailBound m := hB.trans_lt hb.1

/-- Tight enclosure $1.8949 \times 10^{-4} < x_1^- / \pi < 1.8950 \times 10^{-4}$. -/
theorem fejerLowerRoot_one_div_pi_bounds :
    1.8949e-4 < fejerLowerRoot 1 / π ∧ fejerLowerRoot 1 / π < 1.8950e-4 := by
  have hb := fejerTailBound_enclosure 1 5.2394429e-4 5.2394433e-4
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, fejerTailMajorant_def, Nat.factorial])
  exact fejerLowerRoot_div_pi_enclosure 1 1.8949e-4 1.8950e-4 5.2394429e-4 5.2394433e-4
    (by norm_num) hb (by norm_num) (by norm_num)

/-- Tight enclosure $0.9574 < x_1^+ / \pi < 0.9575$. -/
theorem fejerUpperRoot_one_div_pi_bounds :
    0.9574 < fejerUpperRoot 1 / π ∧ fejerUpperRoot 1 / π < 0.9575 :=
  fejerUpperRoot_div_pi_enclosure 1 0.9574 0.9575 5.23944e-4 5.23945e-4
    (by norm_num) fejerTailBound_one_bounds (by norm_num) (by norm_num)

/-- Tight enclosure $1.1251 \times 10^{-6} < x_2^- / \pi < 1.1252 \times 10^{-6}$. -/
theorem fejerLowerRoot_two_div_pi_bounds :
    1.1251e-6 < fejerLowerRoot 2 / π ∧ fejerLowerRoot 2 / π < 1.1252e-6 :=
  fejerLowerRoot_div_pi_enclosure 2 1.1251e-6 1.1252e-6 3.11098e-6 3.11099e-6
    (by norm_num) fejerTailBound_two_bounds (by norm_num) (by norm_num)

/-- Tight enclosure $0.99230 < x_2^+ / \pi < 0.99231$. -/
theorem fejerUpperRoot_two_div_pi_bounds :
    0.99230 < fejerUpperRoot 2 / π ∧ fejerUpperRoot 2 / π < 0.99231 :=
  fejerUpperRoot_div_pi_enclosure 2 0.99230 0.99231 3.11098e-6 3.11099e-6
    (by norm_num) fejerTailBound_two_bounds (by norm_num) (by norm_num)

/-- Base-step lower-root bound $x_1^- < 0.207 \pi$. -/
theorem fejerLowerRoot_one_lt : fejerLowerRoot 1 < 0.207 * π := by
  linarith [(div_lt_iff₀ pi_pos).mp fejerLowerRoot_one_div_pi_bounds.2, pi_pos]

/-- Tight decimal enclosure $3.3369 \times 10^{-30} < x_{10}^- / \pi < 3.3370 \times 10^{-30}$. -/
theorem fejerLowerRoot_ten_div_pi_bounds :
    3.3369e-30 < fejerLowerRoot 10 / π ∧ fejerLowerRoot 10 / π < 3.3370e-30 :=
  fejerLowerRoot_div_pi_enclosure 10 3.3369e-30 3.3370e-30 9.22628e-30 9.22629e-30
    (by norm_num) fejerTailBound_ten_bounds (by norm_num) (by norm_num)

/-- Tight decimal enclosure $0.9999999998 < x_{10}^+ / \pi < 0.99999999995$. -/
theorem fejerUpperRoot_ten_div_pi_bounds :
    0.9999999998 < fejerUpperRoot 10 / π ∧ fejerUpperRoot 10 / π < 0.99999999995 :=
  fejerUpperRoot_div_pi_enclosure 10 0.9999999998 0.99999999995 9.22628e-30 9.22629e-30
    (by norm_num) fejerTailBound_ten_bounds (by norm_num) (by norm_num)

end Papers.arxiv_2012_01423

end
