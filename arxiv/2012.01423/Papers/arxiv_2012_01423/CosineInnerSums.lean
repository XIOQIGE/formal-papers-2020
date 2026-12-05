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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2012_01423.CosineDigamma

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Fejér-Type Sum `S_n^{(1)}`: Lower Bounds, Critical Points, and Spike Analysis

Analysis of $S_n^{(1)}(x) = \sum_{k=1}^n \frac{\cos(\cos(kx))}{k}$ from Section 3.1 of
R. B. Paris, *On some F\'ejer-type trigonometric sums* (`arXiv:2012.01423v1`), including the
global lower bound $H_n \cos 1 \le S_n^{(1)}(x)$, strictness on $(0, \pi)$, critical points at
$\frac{1}{2}\pi$ and $\frac{1}{2}\pi \pm \frac{\pi}{2n+2}$, second-derivative classification and
numerical comparisons for $n \le 18$, exact digamma evaluations at $\frac{1}{2}\pi$, and
unboundedness of $S_n^{(1)}$.
All declarations live strictly in `namespace Papers.arxiv_2012_01423`.

## Source correspondence

* `FejerSums.tex` (`arXiv:2012.01423v1`):
  - §3.1 (`\label{e21}`, lines 253–280): `harmonic_mul_cos_one_le_fejerCosCosSum`,
    `harmonic_mul_cos_one_lt_fejerCosCosSum`, `deriv_fejerCosCosSum_pi_div_two`,
    `deriv_fejerCosCosSum_even_critical_add`, `deriv_fejerCosCosSum_even_critical_sub`,
    `deriv_deriv_fejerCosCosSum_pi_div_two_even`, `deriv_deriv_fejerCosCosSum_pi_div_two_odd`,
    `isLocalMin_fejerCosCosSum_pi_div_two_even`, `isLocalMax_fejerCosCosSum_pi_div_two_even`,
    `isLocalMax_fejerCosCosSum_pi_div_two_odd`, `fejerCosCosSum_pi_div_two_lt_critical`,
    `fejerCosCosSum_eighteen_critical_lt_pi_div_two`, `fejerCosCosSum_pi_div_two_even`,
    `fejerCosCosSum_pi_div_two_odd`, `isEquivalent_fejerCosCosSum_pi_div_two_atTop`,
    `tendsto_fejerCosCosSum_pi_div_two_atTop`, `not_bddAbove_range_fejerCosCosSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_01423

open Filter Set Real Asymptotics
open scoped Topology Real

/-! ### Private Taylor bounds and fixed-point integer arithmetic (`S = 1000000`) -/

private def S : ℤ := 1000000
private def piLoZ : ℤ := 3141592
private def piHiZ : ℤ := 3141593
private def fdn (a b : ℤ) : ℤ := a / b
private def fup (a b : ℤ) : ℤ := (a + b - 1) / b
private def powDn (x : ℤ) : ℕ → ℤ | 0 => S | k + 1 => (powDn x k * x) / S
private def powUp (x : ℤ) : ℕ → ℤ | 0 => S | k + 1 => (powUp x k * x + S - 1) / S

private def cosIvZ (lo hi : ℤ) : ℤ × ℤ :=
  (S - fup (powUp hi 2) 2 + fdn (powDn hi 4) 24 - fup (powUp hi 6) 720,
   S - fdn (powDn lo 2) 2 + fup (powUp lo 4) 24 - fdn (powDn lo 6) 720 +
     fup (powUp lo 8) 40320)

private def innerIvZ (m k : ℕ) : ℤ × ℤ :=
  let r : ℕ := if k % 2 = 0 then k / 2 else m - k / 2
  cosIvZ (fdn ((r : ℤ) * piLoZ) (2 * m + 1)) (fup ((r : ℤ) * piHiZ) (2 * m + 1))

private def sumRangeZ (n : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range n).map fun i ↦ f (i + 1)).sum
private def s0TermIv (k : ℕ) : ℤ × ℤ := if k % 2 = 1 then (S, S) else cosIvZ S S
private def s1TermIv (m k : ℕ) : ℤ × ℤ := let u := innerIvZ m k; cosIvZ u.1 u.2
private def s0LoZ (m : ℕ) : ℤ := sumRangeZ (2 * m) fun k ↦ fdn (s0TermIv k).1 k
private def s0HiZ (m : ℕ) : ℤ := sumRangeZ (2 * m) fun k ↦ fup (s0TermIv k).2 k
private def s1LoZ (m : ℕ) : ℤ := sumRangeZ (2 * m) fun k ↦ fdn (s1TermIv m k).1 k
private def s1HiZ (m : ℕ) : ℤ := sumRangeZ (2 * m) fun k ↦ fup (s1TermIv m k).2 k
private def okInner (m : ℕ) : Bool :=
  (List.range (2 * m)).all fun i ↦
    let u := innerIvZ m (i + 1); decide (0 ≤ u.1) && decide (u.2 ≤ 1500000)
private def okCritPos (m : ℕ) : Bool := okInner m && decide (0 < s1LoZ m - s0HiZ m)
private def okCritNine : Bool := okInner 9 && decide (s1HiZ 9 - s0LoZ 9 < 0)

noncomputable section

private lemma pos_of_deriv_nn (f : ℝ → ℝ) (h0 : f 0 = 0) (hd : Differentiable ℝ f)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ deriv f t) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f u :=
  h0 ▸ monotoneOn_of_deriv_nonneg (convex_Ici 0) hd.continuous.continuousOn
    hd.differentiableOn (fun t ht ↦ hnn t (interior_subset ht)) (by simp) hu hu

private lemma cos_le_taylor4 {u : ℝ} (hu : 0 ≤ u) : cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  have := pos_of_deriv_nn (fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) (by simp) (by fun_prop)
    (fun t ht ↦ by simp (disch := fun_prop); linarith [sin_ge_sub_cube ht]) hu
  linarith

private lemma sin_le_taylor5 {u : ℝ} (hu : 0 ≤ u) : sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
  have := pos_of_deriv_nn (fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - sin t) (by simp) (by fun_prop)
    (fun t ht ↦ by simp (disch := fun_prop); linarith [cos_le_taylor4 ht]) hu
  linarith

private lemma taylor6_le_cos {u : ℝ} (hu : 0 ≤ u) :
    1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 ≤ cos u := by
  have := pos_of_deriv_nn (fun t ↦ cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (by simp) (by fun_prop)
    (fun t ht ↦ by simp (disch := fun_prop); linarith [sin_le_taylor5 ht]) hu
  linarith

private lemma taylor7_le_sin {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 ≤ sin u := by
  have := pos_of_deriv_nn (fun t ↦ sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (by simp) (by fun_prop)
    (fun t ht ↦ by simp (disch := fun_prop); linarith [taylor6_le_cos ht]) hu
  linarith

private lemma cos_le_taylor8 {u : ℝ} (hu : 0 ≤ u) :
    cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 := by
  have := pos_of_deriv_nn
    (fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - cos t)
    (by simp) (by fun_prop)
    (fun t ht ↦ by simp (disch := fun_prop); linarith [taylor7_le_sin ht]) hu
  linarith

private lemma sin_one_bounds : 0.8414 < sin 1 ∧ sin 1 < 0.8417 :=
  ⟨by linarith [taylor7_le_sin (u := 1) zero_le_one],
    by linarith [sin_le_taylor5 (u := 1) zero_le_one]⟩

private lemma sumRangeZ_eq_sum_Icc (n : ℕ) (f : ℕ → ℤ) :
    (sumRangeZ n f : ℝ) = ∑ k ∈ Finset.Icc 1 n, (f k : ℝ) := by
  induction n with
  | zero => simp [sumRangeZ]
  | succ n ih =>
    rw [sumRangeZ, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Int.cast_add, ← sumRangeZ, ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

private lemma fdn_le {a b : ℤ} (hb : 0 < b) : ((fdn a b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]; exact_mod_cast Int.ediv_mul_le a hb.ne'

private lemma le_fup {a b : ℤ} (hb : 0 < b) : (a : ℝ) / b ≤ ((fup a b : ℤ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h1 := Int.mul_ediv_add_emod (a + b - 1) b
  have h2 := Int.emod_lt_of_pos (a + b - 1) hb
  exact_mod_cast (by nlinarith : a ≤ (a + b - 1) / b * b)

private lemma tDn_le {x : ℤ} (hx : 0 ≤ x) (k : ℕ) (c : ℤ) (hc : 0 < c) :
    ((fdn (powDn x k) c : ℤ) : ℝ) / S ≤ ((x : ℝ) / S) ^ k / c := by
  have hS : (0 : ℝ) < S := by dsimp [S]; norm_num
  have hp : ((powDn x k : ℤ) : ℝ) / S ≤ ((x : ℝ) / S) ^ k := by
    induction k with
    | zero => simp [powDn, S]
    | succ k ih =>
      rw [powDn, pow_succ]
      calc (((powDn x k * x) / S : ℤ) : ℝ) / S ≤ (((powDn x k * x : ℤ) : ℝ) / S) / S :=
            div_le_div_of_nonneg_right (fdn_le (by decide : 0 < S)) hS.le
        _ = ((powDn x k : ℝ) / S) * ((x : ℝ) / S) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (div_nonneg (by exact_mod_cast hx) hS.le)
  refine (div_le_div_of_nonneg_right (fdn_le hc) hS.le).trans ?_
  rw [div_right_comm]; exact div_le_div_of_nonneg_right hp (by exact_mod_cast hc.le)

private lemma le_tUp {x : ℤ} (hx : 0 ≤ x) (k : ℕ) (c : ℤ) (hc : 0 < c) :
    ((x : ℝ) / S) ^ k / c ≤ ((fup (powUp x k) c : ℤ) : ℝ) / S := by
  have hS : (0 : ℝ) < S := by dsimp [S]; norm_num
  have hp : ((x : ℝ) / S) ^ k ≤ ((powUp x k : ℤ) : ℝ) / S := by
    induction k with
    | zero => simp [powUp, S]
    | succ k ih =>
      rw [powUp, pow_succ]
      calc ((x : ℝ) / S) ^ k * ((x : ℝ) / S) ≤ ((powUp x k : ℝ) / S) * ((x : ℝ) / S) :=
            mul_le_mul_of_nonneg_right ih (div_nonneg (by exact_mod_cast hx) hS.le)
        _ = (((powUp x k * x : ℤ) : ℝ) / S) / S := by push_cast; ring
        _ ≤ _ := div_le_div_of_nonneg_right (le_fup (by decide : 0 < S)) hS.le
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_fup hc) hS.le)
  rw [div_right_comm]; exact div_le_div_of_nonneg_right hp (by exact_mod_cast hc.le)

private lemma cosIvZ_sound {lo hi : ℤ} {x : ℝ} (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) / S ≤ x)
    (hhi : x ≤ (hi : ℝ) / S) (hpi : (hi : ℝ) / S ≤ π) :
    ((cosIvZ lo hi).1 : ℝ) / S ≤ cos x ∧ cos x ≤ ((cosIvZ lo hi).2 : ℝ) / S := by
  have hS : (0 : ℝ) < S := by dsimp [S]; norm_num
  have hL0 : 0 ≤ (lo : ℝ) / S := div_nonneg (by exact_mod_cast hlo0) hS.le
  have hH0 : 0 ≤ (hi : ℝ) / S := (hL0.trans hlo).trans hhi
  have hhi0 : 0 ≤ hi := by
    exact_mod_cast (mul_nonneg hH0 hS.le).trans_eq (div_mul_cancel₀ _ hS.ne')
  have hcos_hi := antitoneOn_cos ⟨hL0.trans hlo, hhi.trans hpi⟩ ⟨hH0, hpi⟩ hhi
  have hcos_lo := antitoneOn_cos ⟨hL0, (hlo.trans hhi).trans hpi⟩ ⟨hL0.trans hlo, hhi.trans hpi⟩ hlo
  dsimp [cosIvZ]; push_cast; simp only [add_div, sub_div, div_self hS.ne']
  exact ⟨by linarith [taylor6_le_cos hH0, le_tUp hhi0 2 2 (by decide),
      tDn_le hhi0 4 24 (by decide), le_tUp hhi0 6 720 (by decide)],
    by linarith [cos_le_taylor8 hL0, tDn_le hlo0 2 2 (by decide), le_tUp hlo0 4 24 (by decide),
      tDn_le hlo0 6 720 (by decide), le_tUp hlo0 8 40320 (by decide)]⟩

/-! ### Private calculus, odd-reciprocal, and asymptotic helpers -/

private lemma cos_neg_one_pow_mul (k : ℕ) (u : ℝ) : Real.cos ((-1 : ℝ) ^ k * u) = Real.cos u := by
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · simp [← two_mul, pow_mul]
  · simp [pow_add, pow_mul]

private lemma isLocalMin_of_hasDerivAt_eq_zero_pos {f f' : ℝ → ℝ} {a d2 : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf'0 : f' a = 0) (hf'' : HasDerivAt f' d2 a)
    (hd2 : 0 < d2) : IsLocalMin f a := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((hasDerivAt_iff_tendsto_slope.mp hf'').eventually
      (lt_mem_nhds hd2)))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hcont : Continuous f := Differentiable.continuous fun t ↦ (hf t).differentiableAt
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · obtain ⟨y, hy, hfy⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont.continuousOn fun z _ ↦ hf z
    have hsy := hball (by rw [Real.dist_eq, abs_lt] at hx ⊢; constructor <;> linarith [hy.1, hy.2])
      hy.2.ne
    rw [slope_def_field, hf'0, sub_zero] at hsy
    have hfyn : f' y < 0 := by
      have h1 := mul_neg_of_pos_of_neg hsy (sub_neg.mpr hy.2)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hy.2.ne)] at h1
    nlinarith [show f a - f x = f' y * (a - x) by
      rw [hfy, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]]
  · exact le_rfl
  · obtain ⟨y, hy, hfy⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont.continuousOn fun z _ ↦ hf z
    have hsy := hball (by rw [Real.dist_eq, abs_lt] at hx ⊢; constructor <;> linarith [hy.1, hy.2])
      hy.1.ne'
    rw [slope_def_field, hf'0, sub_zero] at hsy
    have hfyp : 0 < f' y := by
      have h1 := mul_pos hsy (sub_pos.mpr hy.1)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hy.1.ne')] at h1
    nlinarith [show f x - f a = f' y * (x - a) by
      rw [hfy, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]]

private lemma isLocalMax_of_hasDerivAt_eq_zero_neg {f f' : ℝ → ℝ} {a d2 : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf'0 : f' a = 0) (hf'' : HasDerivAt f' d2 a)
    (hd2 : d2 < 0) : IsLocalMax f a :=
  (isLocalMin_of_hasDerivAt_eq_zero_pos (fun x ↦ (hf x).neg) (by simp [hf'0]) hf''.neg
    (neg_pos.mpr hd2)).mono fun _ hx ↦ by dsimp only [Pi.neg_apply] at hx; linarith

private lemma sum_odd_recip_eq_digamma (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (2 * j - 1)) =
      (1 / 2 : ℝ) * Real.digamma ((m : ℝ) + 1 / 2) +
        (1 / 2 : ℝ) * Real.eulerMascheroniConstant + Real.log 2 := by
  induction m with
  | zero => simp only [Finset.Icc_eq_empty_of_lt one_pos, Finset.sum_empty, Nat.cast_zero,
      zero_add]; rw [real_digamma_half]; ring
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    have hreg : ∀ k : ℕ, ((m : ℝ) + 1 / 2) ≠ -(k : ℝ) := fun k hk ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
    rw [show ((m + 1 : ℕ) : ℝ) + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by push_cast; ring,
      Real.digamma_apply_add_one hreg]
    push_cast; field_simp [(by linarith [Nat.cast_nonneg (α := ℝ) m] : 2 * ((m : ℝ) + 1) - 1 ≠ 0)]
    ring

private lemma sum_odd_recip_two_mul_eq_harmonic (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (2 * j - 1)) =
      (harmonic (2 * m) : ℝ) - (1 / 2 : ℝ) * (harmonic m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih,
      show 2 * (m + 1) = 2 * m + 1 + 1 by ring, harmonic_succ (2 * m + 1), harmonic_succ (2 * m),
      harmonic_succ m]
    push_cast
    field_simp [(by linarith [Nat.cast_nonneg (α := ℝ) m] : 2 * ((m : ℝ) + 1) - 1 ≠ 0),
      (by positivity : (m : ℝ) + 1 ≠ 0)]
    ring

private lemma tendsto_log_div_two_atTop :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / 2)) atTop atTop :=
  Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const zero_lt_two)

private lemma cos_one_le_cos_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) : Real.cos 1 ≤ Real.cos u :=
  Real.cos_abs u ▸ Real.antitoneOn_cos ⟨abs_nonneg _, hu.trans (by linarith [two_le_pi])⟩
    ⟨zero_le_one, by linarith [two_le_pi]⟩ hu

private lemma cos_one_lt_cos_of_abs_lt_one {u : ℝ} (hu : |u| < 1) : Real.cos 1 < Real.cos u :=
  Real.cos_abs u ▸ Real.strictAntiOn_cos ⟨abs_nonneg _, hu.le.trans (by linarith [two_le_pi])⟩
    ⟨zero_le_one, by linarith [two_le_pi]⟩ hu

/-! ### Section 3.1: Properties of `S_n^{(1)}(x)` (`fejerCosCosSum`) -/

/-- Global lower bound $H_n \cos(1) \le S_n^{(1)}(x)$. -/
theorem harmonic_mul_cos_one_le_fejerCosCosSum (n : ℕ) (x : ℝ) :
    (harmonic n : ℝ) * Real.cos 1 ≤ fejerCosCosSum n x := by
  rw [fejerCosCosSum_def, harmonic_eq_sum_Icc, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Rat.cast_inv, Rat.cast_natCast, mul_comm, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (cos_one_le_cos_of_abs_le_one (abs_cos_le_one _)) (by positivity)

/-- Strict lower bound $H_n \cos(1) < S_n^{(1)}(x)$ for $n \ge 1$ and $x \in (0, \pi)$. -/
theorem harmonic_mul_cos_one_lt_fejerCosCosSum {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 π) : (harmonic n : ℝ) * Real.cos 1 < fejerCosCosSum n x := by
  rw [fejerCosCosSum_def, harmonic_eq_sum_Icc, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨1, Finset.left_mem_Icc.mpr hn, ?_⟩
  · rw [Rat.cast_inv, Rat.cast_natCast, mul_comm, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (cos_one_le_cos_of_abs_le_one (abs_cos_le_one _)) (by positivity)
  · simp only [Nat.cast_one, one_mul, Rat.cast_one, inv_one, div_one]
    exact cos_one_lt_cos_of_abs_lt_one <| abs_lt.mpr
      ⟨by simpa only [Real.cos_pi] using
        Real.strictAntiOn_cos ⟨hx.1.le, hx.2.le⟩ ⟨pi_pos.le, le_rfl⟩ hx.2,
       by simpa only [Real.cos_zero] using
        Real.strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1⟩

private lemma deriv_fejerCosCosSum_pi_sub (n : ℕ) (x : ℝ) :
    deriv (fejerCosCosSum n) (π - x) = -deriv (fejerCosCosSum n) x := by
  have h1 : HasDerivAt (fun y ↦ fejerCosCosSum n (π - y))
      (-deriv (fejerCosCosSum n) (π - x)) x := by
    have hd := (hasDerivAt_fejerCosCosSum n (π - x)).comp x
      ((hasDerivAt_const x π).sub (hasDerivAt_id' x))
    rw [(hasDerivAt_fejerCosCosSum n (π - x)).deriv]
    simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using hd
  have heq : (fun y ↦ fejerCosCosSum n (π - y)) = fejerCosCosSum n := by
    ext y; exact fejerCosCosSum_pi_sub n y
  rw [heq] at h1; linarith [h1.unique (differentiable_fejerCosCosSum n x).hasDerivAt]

/-- Critical point at the midpoint: $\frac{d}{dx} S_n^{(1)}(\frac{1}{2}\pi) = 0$ for all $n$. -/
theorem deriv_fejerCosCosSum_pi_div_two (n : ℕ) :
    deriv (fejerCosCosSum n) (π / 2) = 0 := by
  have h := deriv_fejerCosCosSum_pi_sub n (π / 2)
  rw [show π - π / 2 = π / 2 by ring] at h; linarith

/-- Neighbouring critical point $\frac{1}{2}\pi + \frac{\pi}{2n+2}$ for even $n = 2m$. -/
theorem deriv_fejerCosCosSum_even_critical_add (m : ℕ) :
    deriv (fejerCosCosSum (2 * m)) (π / 2 + π / (2 * (2 * m : ℝ) + 2)) = 0 := by
  set x : ℝ := π / 2 + π / (2 * (2 * m : ℝ) + 2)
  have hx_mul : (2 * (m : ℝ) + 1) * x = ((m : ℝ) + 1) * π := by
    dsimp [x]; field_simp [(by positivity : (2 * (m : ℝ) + 1) ≠ 0)]; ring
  rw [deriv_fejerCosCosSum]
  set S' : ℝ := ∑ k ∈ Finset.Icc 1 (2 * m), Real.sin (Real.cos (k * x)) * Real.sin (k * x)
  have hS : S' = -S' := by
    dsimp only [S']; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ ↦ 2 * m + 1 - k)
      (fun _ hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hk; omega,
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ ha _ hb hab ↦ by
        have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun b hb ↦ ⟨2 * m + 1 - b, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hb; omega,
        by have := Finset.mem_Icc.mp hb; omega⟩,
        by have := Finset.mem_Icc.mp hb; omega⟩) fun k hk ↦ ?_
    have hk_le : k ≤ 2 * m + 1 := by have := Finset.mem_Icc.mp hk; omega
    have harg : ((2 * m + 1 - k : ℕ) : ℝ) * x = ((m + 1 : ℕ) : ℝ) * π - k * x := by
      rw [Nat.cast_sub hk_le]; push_cast; linear_combination hx_mul
    rw [harg, Real.cos_nat_mul_pi_sub, Real.sin_nat_mul_pi_sub]
    rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
    · simp [hr, ← two_mul, pow_mul]
    · simp [hr, pow_add, pow_mul]
  linarith

/-- Symmetric neighbouring critical point $\frac{1}{2}\pi - \frac{\pi}{2n+2}$ for even $n = 2m$. -/
theorem deriv_fejerCosCosSum_even_critical_sub (m : ℕ) :
    deriv (fejerCosCosSum (2 * m)) (π / 2 - π / (2 * (2 * m : ℝ) + 2)) = 0 := by
  have h := deriv_fejerCosCosSum_pi_sub (2 * m) (π / 2 + π / (2 * (2 * m : ℝ) + 2))
  rw [show π - (π / 2 + π / (2 * (2 * m : ℝ) + 2)) = π / 2 - π / (2 * (2 * m : ℝ) + 2) by ring,
    deriv_fejerCosCosSum_even_critical_add] at h
  linarith

/-- Second derivative pointwise differentiability of `fejerCosCosSum n`. -/
theorem hasDerivAt_deriv_fejerCosCosSum (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (fejerCosCosSum n))
      (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (Real.sin (Real.cos (k * x)) * Real.cos (k * x) -
        Real.cos (Real.cos (k * x)) * Real.sin (k * x) ^ 2)) x := by
  have hfun : deriv (fejerCosCosSum n) =
      fun y ↦ ∑ k ∈ Finset.Icc 1 n, Real.sin (Real.cos (k * y)) * Real.sin (k * y) :=
    funext (deriv_fejerCosCosSum n)
  rw [hfun]
  have hsum : HasDerivAt
      (fun y ↦ ∑ k ∈ Finset.Icc 1 n, Real.sin (Real.cos (k * y)) * Real.sin (k * y))
      (∑ k ∈ Finset.Icc 1 n, (Real.cos (Real.cos (k * x)) * (-Real.sin (k * x) * k) *
        Real.sin (k * x) + Real.sin (Real.cos (k * x)) * (Real.cos (k * x) * k))) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hinner : HasDerivAt (fun y : ℝ ↦ (k : ℝ) * y) (k : ℝ) x := by
      simpa using (hasDerivAt_id' x).const_mul (k : ℝ)
    have hA : HasDerivAt (fun y ↦ Real.sin (Real.cos ((k : ℝ) * y)))
        (Real.cos (Real.cos (k * x)) * (-Real.sin (k * x) * k)) x := by
      simpa only [Function.comp_def, mul_assoc] using (Real.hasDerivAt_sin (Real.cos (k * x))).comp
        x ((Real.hasDerivAt_cos (k * x)).comp x hinner)
    exact hA.mul
      (by simpa only [Function.comp_def] using (Real.hasDerivAt_sin (k * x)).comp x hinner)
  exact hsum.congr_deriv (Finset.sum_congr rfl fun k _ ↦ by ring)

/-- Second derivative formula for $S_n^{(1)}(x)$. -/
theorem deriv_deriv_fejerCosCosSum (n : ℕ) (x : ℝ) :
    deriv (deriv (fejerCosCosSum n)) x =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (Real.sin (Real.cos (k * x)) * Real.cos (k * x) -
        Real.cos (Real.cos (k * x)) * Real.sin (k * x) ^ 2) :=
  (hasDerivAt_deriv_fejerCosCosSum n x).deriv

private lemma deriv2_term_odd_pi_div_two (j : ℕ) :
    ((2 * j + 1 : ℕ) : ℝ) * (Real.sin (Real.cos (((2 * j + 1 : ℕ) : ℝ) * (π / 2))) *
      Real.cos (((2 * j + 1 : ℕ) : ℝ) * (π / 2)) -
      Real.cos (Real.cos (((2 * j + 1 : ℕ) : ℝ) * (π / 2))) *
      Real.sin (((2 * j + 1 : ℕ) : ℝ) * (π / 2)) ^ 2) = -((2 * j + 1 : ℕ) : ℝ) := by
  rw [show (((2 * j + 1 : ℕ) : ℝ) * (π / 2)) = (j : ℝ) * π + π / 2 by push_cast; ring,
    Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_nat_mul_pi,
    Real.cos_nat_mul_pi]
  have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  simp [hsq]

/-- $(S_{2m}^{(1)})''(\frac{1}{2}\pi) = m((m + 1)\sin 1 - m)$. -/
theorem deriv_deriv_fejerCosCosSum_pi_div_two_even (m : ℕ) :
    deriv (deriv (fejerCosCosSum (2 * m))) (π / 2) =
      (m : ℝ) * (((m : ℝ) + 1) * Real.sin 1 - m) := by
  rw [deriv_deriv_fejerCosCosSum]
  induction m with
  | zero => simp
  | succ m ih =>
    have heven : ((2 * (m + 1) : ℕ) : ℝ) *
        (Real.sin (Real.cos (((2 * (m + 1) : ℕ) : ℝ) * (π / 2))) *
          Real.cos (((2 * (m + 1) : ℕ) : ℝ) * (π / 2)) -
          Real.cos (Real.cos (((2 * (m + 1) : ℕ) : ℝ) * (π / 2))) *
          Real.sin (((2 * (m + 1) : ℕ) : ℝ) * (π / 2)) ^ 2) =
        ((2 * (m + 1) : ℕ) : ℝ) * Real.sin 1 := by
      rw [show (((2 * (m + 1) : ℕ) : ℝ) * (π / 2)) = ((m + 1 : ℕ) : ℝ) * π by push_cast; ring,
        Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
        simp [hr, ← two_mul, pow_add, pow_mul]
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 (2 * m + 1)),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 (2 * m)), ih,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, heven, deriv2_term_odd_pi_div_two m]
    push_cast; ring

/-- $(S_{2m+1}^{(1)})''(\frac{1}{2}\pi) = m((m + 1)\sin 1 - m) - (2m + 1)$. -/
theorem deriv_deriv_fejerCosCosSum_pi_div_two_odd (m : ℕ) :
    deriv (deriv (fejerCosCosSum (2 * m + 1))) (π / 2) =
      (m : ℝ) * (((m : ℝ) + 1) * Real.sin 1 - m) - (2 * (m : ℝ) + 1) := by
  rw [deriv_deriv_fejerCosCosSum, Finset.sum_Icc_succ_top (Nat.le_add_left 1 (2 * m)),
    ← deriv_deriv_fejerCosCosSum, deriv_deriv_fejerCosCosSum_pi_div_two_even,
    deriv2_term_odd_pi_div_two m]
  push_cast; ring

/-- For even $2 \le n = 2m \le 10$ ($1 \le m \le 5$), $(S_{2m}^{(1)})''(\frac{1}{2}\pi) > 0$. -/
theorem deriv_deriv_fejerCosCosSum_pi_div_two_even_pos {m : ℕ} (hm1 : 1 ≤ m) (hm5 : m ≤ 5) :
    0 < deriv (deriv (fejerCosCosSum (2 * m))) (π / 2) := by
  rw [deriv_deriv_fejerCosCosSum_pi_div_two_even]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_le : (m : ℝ) ≤ 5 := by exact_mod_cast hm5
  exact mul_pos hm_pos (by nlinarith [sin_one_bounds.1])

/-- For even $n = 2m \ge 12$ ($m \ge 6$), $(S_{2m}^{(1)})''(\frac{1}{2}\pi) < 0$. -/
theorem deriv_deriv_fejerCosCosSum_pi_div_two_even_neg {m : ℕ} (hm6 : 6 ≤ m) :
    deriv (deriv (fejerCosCosSum (2 * m))) (π / 2) < 0 := by
  rw [deriv_deriv_fejerCosCosSum_pi_div_two_even]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge : (6 : ℝ) ≤ m := by exact_mod_cast hm6
  exact mul_neg_of_pos_of_neg hm_pos (by nlinarith [sin_one_bounds.2])

/-- For all odd $n = 2m + 1$, $(S_{2m+1}^{(1)})''(\frac{1}{2}\pi) < 0$. -/
theorem deriv_deriv_fejerCosCosSum_pi_div_two_odd_neg (m : ℕ) :
    deriv (deriv (fejerCosCosSum (2 * m + 1))) (π / 2) < 0 := by
  rw [deriv_deriv_fejerCosCosSum_pi_div_two_odd,
    show (m : ℝ) * (((m : ℝ) + 1) * Real.sin 1 - m) - (2 * (m : ℝ) + 1) =
      ((m : ℝ) + 1) * ((m : ℝ) * Real.sin 1 - ((m : ℝ) + 1)) by ring]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith [Real.sin_le_one 1])

private lemma hasDerivAt_deriv_fejerCosCosSum_pi_div_two (n : ℕ) :
    HasDerivAt (deriv (fejerCosCosSum n)) (deriv (deriv (fejerCosCosSum n)) (π / 2)) (π / 2) :=
  (hasDerivAt_deriv_fejerCosCosSum n (π / 2)).congr_deriv
    (deriv_deriv_fejerCosCosSum n (π / 2)).symm

/-- For $1 \le m \le 5$, $S_{2m}^{(1)}$ has a local minimum at $\frac{1}{2}\pi$. -/
theorem isLocalMin_fejerCosCosSum_pi_div_two_even {m : ℕ} (hm1 : 1 ≤ m) (hm5 : m ≤ 5) :
    IsLocalMin (fejerCosCosSum (2 * m)) (π / 2) :=
  isLocalMin_of_hasDerivAt_eq_zero_pos (fun x ↦ (differentiable_fejerCosCosSum _ x).hasDerivAt)
    (deriv_fejerCosCosSum_pi_div_two _) (hasDerivAt_deriv_fejerCosCosSum_pi_div_two _)
    (deriv_deriv_fejerCosCosSum_pi_div_two_even_pos hm1 hm5)

/-- For $m \ge 6$, $S_{2m}^{(1)}$ has a local maximum at $\frac{1}{2}\pi$. -/
theorem isLocalMax_fejerCosCosSum_pi_div_two_even {m : ℕ} (hm6 : 6 ≤ m) :
    IsLocalMax (fejerCosCosSum (2 * m)) (π / 2) :=
  isLocalMax_of_hasDerivAt_eq_zero_neg (fun x ↦ (differentiable_fejerCosCosSum _ x).hasDerivAt)
    (deriv_fejerCosCosSum_pi_div_two _) (hasDerivAt_deriv_fejerCosCosSum_pi_div_two _)
    (deriv_deriv_fejerCosCosSum_pi_div_two_even_neg hm6)

/-- For every odd $n = 2m + 1$, $S_{2m+1}^{(1)}$ has a local maximum at $\frac{1}{2}\pi$. -/
theorem isLocalMax_fejerCosCosSum_pi_div_two_odd (m : ℕ) :
    IsLocalMax (fejerCosCosSum (2 * m + 1)) (π / 2) :=
  isLocalMax_of_hasDerivAt_eq_zero_neg (fun x ↦ (differentiable_fejerCosCosSum _ x).hasDerivAt)
    (deriv_fejerCosCosSum_pi_div_two _) (hasDerivAt_deriv_fejerCosCosSum_pi_div_two _)
    (deriv_deriv_fejerCosCosSum_pi_div_two_odd_neg m)

/-- $S_n^{(1)}(\frac{1}{2}\pi) = H_n + \frac{\cos 1 - 1}{2} H_{\lfloor n/2 \rfloor}$. -/
theorem fejerCosCosSum_pi_div_two_eq_harmonic (n : ℕ) :
    fejerCosCosSum n (π / 2) =
      (harmonic n : ℝ) + ((Real.cos 1 - 1) / 2) * (harmonic (n / 2) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fejerCosCosSum_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show (m + m) / 2 = m by omega, show (m + m + 1) / 2 = m by omega,
        show (((m + m : ℕ) : ℝ) + 1) * (π / 2) = (m : ℝ) * π + π / 2 by push_cast; ring,
        Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_nat_mul_pi]
      simp; ring
    · rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        harmonic_succ m, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
        show (((2 * m + 1 : ℕ) : ℝ) + 1) * (π / 2) = ((m + 1 : ℕ) : ℝ) * π by push_cast; ring,
        Real.cos_nat_mul_pi,
        show Real.cos ((-1 : ℝ) ^ (m + 1)) = Real.cos 1 by
          simpa using cos_neg_one_pow_mul (m + 1) 1]
      push_cast; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring

private lemma cos_cos_even_critical_eq (m : ℕ) {k : ℕ} (hk2m : k ≤ 2 * m) :
    let r := if k % 2 = 0 then k / 2 else m - k / 2
    Real.cos (Real.cos ((k : ℝ) * (π / 2 + π / (2 * (2 * m : ℝ) + 2)))) =
      Real.cos (Real.cos ((r : ℝ) * π / (2 * m + 1))) := by
  set x : ℝ := π / 2 + π / (2 * (2 * m : ℝ) + 2)
  set j : ℕ := k / 2
  by_cases hev : k % 2 = 0
  · simp only [hev, ↓reduceIte, j]
    have harg : (k : ℝ) * x = (j : ℝ) * π + (j : ℝ) * π / (2 * (m : ℝ) + 1) := by
      dsimp [x]; rw [show k = 2 * j by omega]; push_cast
      field_simp [(by positivity : 2 * (m : ℝ) + 1 ≠ 0)]
    rw [harg, Real.cos_add, Real.sin_nat_mul_pi, zero_mul, sub_zero, Real.cos_nat_mul_pi,
      cos_neg_one_pow_mul]
  · simp only [hev, ↓reduceIte]
    have hjk : k = 2 * j + 1 := by omega
    have hjm : j < m := by omega
    have harg : (k : ℝ) * x =
        ((j + 1 : ℕ) : ℝ) * π - ((m - j : ℕ) : ℝ) * π / (2 * (m : ℝ) + 1) := by
      dsimp [x]; rw [hjk, Nat.cast_sub hjm.le]; push_cast
      field_simp [(by positivity : 2 * (m : ℝ) + 1 ≠ 0)]; ring
    rw [harg, Real.cos_nat_mul_pi_sub, cos_neg_one_pow_mul]

private lemma s1TermIv_sound (m : ℕ) {k : ℕ} (hk2m : k ≤ 2 * m)
    (hok : 0 ≤ (innerIvZ m k).1 ∧ (innerIvZ m k).2 ≤ 1500000) :
    ((s1TermIv m k).1 : ℝ) / S ≤
        Real.cos (Real.cos ((k : ℝ) * (π / 2 + π / (2 * (2 * m : ℝ) + 2)))) ∧
      Real.cos (Real.cos ((k : ℝ) * (π / 2 + π / (2 * (2 * m : ℝ) + 2)))) ≤
        ((s1TermIv m k).2 : ℝ) / S := by
  have hS : (0 : ℝ) < S := by dsimp [S]; norm_num
  set r : ℕ := if k % 2 = 0 then k / 2 else m - k / 2
  have hrm : r ≤ m := by dsimp [r]; split_ifs <;> omega
  have hpiL : (piLoZ : ℝ) / S < π := by
    have : (piLoZ : ℝ) / S = 3.141592 := by dsimp [piLoZ, S]; norm_num
    linarith [pi_gt_d6]
  have hpiH : π < (piHiZ : ℝ) / S := by
    have : (piHiZ : ℝ) / S = 3.141593 := by dsimp [piHiZ, S]; norm_num
    linarith [pi_lt_d6]
  set q : ℤ := 2 * m + 1
  have hq0 : (0 : ℤ) < q := by omega
  set a : ℤ := (r : ℤ) * piLoZ; set b : ℤ := (r : ℤ) * piHiZ
  have h0 : 0 ≤ fdn a q := Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg r) (by decide)) hq0.le
  have hl : ((fdn a q : ℤ) : ℝ) / S ≤ (r : ℝ) * π / (2 * m + 1) := by
    refine (div_le_div_of_nonneg_right (fdn_le hq0) hS.le).trans ?_
    rw [show (a : ℝ) / (q : ℤ) / S = (r : ℝ) * ((piLoZ : ℝ) / S) / (2 * m + 1) by
      dsimp [a, q]; push_cast; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpiL.le (Nat.cast_nonneg r))
      (by positivity)
  have hh : (r : ℝ) * π / (2 * m + 1) ≤ ((fup b q : ℤ) : ℝ) / S := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_fup hq0) hS.le)
    rw [show (b : ℝ) / (q : ℤ) / S = (r : ℝ) * ((piHiZ : ℝ) / S) / (2 * m + 1) by
      dsimp [b, q]; push_cast; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpiH.le (Nat.cast_nonneg r))
      (by positivity)
  have hpi : ((fup b q : ℤ) : ℝ) / S ≤ π := by
    have hZ : fup b q ≤ 2 * S := Int.ediv_le_of_le_mul hq0 (by
      have : (r : ℤ) ≤ m := by exact_mod_cast hrm
      dsimp [b, q, piHiZ, S]; nlinarith)
    exact ((div_le_iff₀ hS).mpr (by exact_mod_cast hZ)).trans two_le_pi
  have hinner := cosIvZ_sound h0 hl hh hpi
  have houter_pi : ((innerIvZ m k).2 : ℝ) / S ≤ π := by
    have : ((innerIvZ m k).2 : ℝ) ≤ 1500000 := by exact_mod_cast hok.2
    have hS_val : (S : ℝ) = 1000000 := by norm_num [S]
    rw [hS_val]; linarith [pi_gt_three]
  rw [cos_cos_even_critical_eq m hk2m]
  exact cosIvZ_sound hok.1 hinner.1 hinner.2 houter_pi

private lemma s0TermIv_sound (k : ℕ) :
    ((s0TermIv k).1 : ℝ) / S ≤ Real.cos (Real.cos ((k : ℝ) * (π / 2))) ∧
      Real.cos (Real.cos ((k : ℝ) * (π / 2))) ≤ ((s0TermIv k).2 : ℝ) / S := by
  by_cases hk : k % 2 = 1
  · obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    rw [show (k : ℝ) * (π / 2) = (j : ℝ) * π + π / 2 by rw [hj]; push_cast; ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_nat_mul_pi]
    simp [s0TermIv, hk, S]
  · obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    have hcos : Real.cos (Real.cos ((k : ℝ) * (π / 2))) = Real.cos 1 := by
      rw [show (k : ℝ) * (π / 2) = (j : ℝ) * π by rw [hj]; push_cast; ring,
        Real.cos_nat_mul_pi, ← mul_one ((-1 : ℝ) ^ j), cos_neg_one_pow_mul]
    rw [hcos]; simp only [s0TermIv, hk, ↓reduceIte]
    exact cosIvZ_sound (lo := S) (hi := S) (by decide) (by dsimp [S]; norm_num)
      (by dsimp [S]; norm_num) (by dsimp [S]; norm_num; linarith [pi_gt_three])

private lemma s0_s1_bounds (m : ℕ) (hall : okInner m = true) :
    ((s0LoZ m : ℝ) / S ≤ fejerCosCosSum (2 * m) (π / 2) ∧
        fejerCosCosSum (2 * m) (π / 2) ≤ (s0HiZ m : ℝ) / S) ∧
      ((s1LoZ m : ℝ) / S ≤ fejerCosCosSum (2 * m) (π / 2 + π / (2 * (2 * m : ℝ) + 2)) ∧
        fejerCosCosSum (2 * m) (π / 2 + π / (2 * (2 * m : ℝ) + 2)) ≤ (s1HiZ m : ℝ) / S) := by
  have hS : (0 : ℝ) < S := by dsimp [S]; norm_num
  have aux (iv : ℕ → ℤ × ℤ) (g : ℕ → ℝ)
      (hg : ∀ k ∈ Finset.Icc 1 (2 * m), ((iv k).1 : ℝ) / S ≤ g k ∧ g k ≤ ((iv k).2 : ℝ) / S) :
      (sumRangeZ (2 * m) (fun k ↦ fdn (iv k).1 k) : ℝ) / S ≤ ∑ k ∈ Finset.Icc 1 (2 * m), g k / k ∧
        ∑ k ∈ Finset.Icc 1 (2 * m), g k / k ≤
          (sumRangeZ (2 * m) (fun k ↦ fup (iv k).2 k) : ℝ) / S := by
    rw [sumRangeZ_eq_sum_Icc, sumRangeZ_eq_sum_Icc, Finset.sum_div, Finset.sum_div]
    refine ⟨Finset.sum_le_sum fun k hk ↦ ?_, Finset.sum_le_sum fun k hk ↦ ?_⟩
    · have hk0 : (0 : ℤ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hd := div_le_div_of_nonneg_right (fdn_le (a := (iv k).1) (b := k) hk0) hS.le
      push_cast at hd; rw [div_div, mul_comm (k : ℝ), ← div_div] at hd
      exact hd.trans (div_le_div_of_nonneg_right (hg k hk).1 (Nat.cast_nonneg k))
    · have hk0 : (0 : ℤ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hu := div_le_div_of_nonneg_right (le_fup (a := (iv k).2) (b := k) hk0) hS.le
      push_cast at hu; rw [div_div, mul_comm (k : ℝ), ← div_div] at hu
      exact (div_le_div_of_nonneg_right (hg k hk).2 (Nat.cast_nonneg k)).trans hu
  have h0 := aux s0TermIv (fun k ↦ Real.cos (Real.cos (k * (π / 2)))) fun k _ ↦ s0TermIv_sound k
  have h1 := aux (s1TermIv m)
    (fun k ↦ Real.cos (Real.cos ((k : ℝ) * (π / 2 + π / (2 * (2 * m : ℝ) + 2)))))
    fun k hk ↦ by
      have hk_mem := Finset.mem_Icc.mp hk
      have hmem := (List.all_eq_true.mp hall) (k - 1) (List.mem_range.mpr (by omega))
      rw [show k - 1 + 1 = k by omega, Bool.and_eq_true] at hmem
      exact s1TermIv_sound m hk_mem.2 ⟨of_decide_eq_true hmem.1, of_decide_eq_true hmem.2⟩
  rw [← fejerCosCosSum_def] at h0 h1; exact ⟨h0, h1⟩

/-- For $1 \le m \le 8$ ($n \le 16$), $S_{2m}^{(1)}(\frac{1}{2}\pi) <
S_{2m}^{(1)}(\frac{1}{2}\pi + \frac{\pi}{2n+2})$. -/
theorem fejerCosCosSum_pi_div_two_lt_critical {m : ℕ} (hm1 : 1 ≤ m) (hm8 : m ≤ 8) :
    fejerCosCosSum (2 * m) (π / 2) <
      fejerCosCosSum (2 * m) (π / 2 + π / (2 * (2 * m : ℝ) + 2)) := by
  have aux : okCritPos m = true →
      fejerCosCosSum (2 * m) (π / 2) <
        fejerCosCosSum (2 * m) (π / 2 + π / (2 * (2 * m : ℝ) + 2)) := by
    intro hok; dsimp [okCritPos] at hok; rw [Bool.and_eq_true] at hok
    have hS : (0 : ℝ) < S := by dsimp [S]; norm_num
    have hpos : (0 : ℝ) < ((s1LoZ m - s0HiZ m : ℤ) : ℝ) / S :=
      div_pos (by exact_mod_cast of_decide_eq_true hok.2) hS
    push_cast at hpos; rw [sub_div] at hpos
    linarith [(s0_s1_bounds m hok.1).1.2, (s0_s1_bounds m hok.1).2.1]
  interval_cases m <;> exact aux (by decide)

/-- At $n = 18$, $S_{18}^{(1)}(\frac{1}{2}\pi + \frac{\pi}{38}) < S_{18}^{(1)}(\frac{1}{2}\pi)$. -/
theorem fejerCosCosSum_eighteen_critical_lt_pi_div_two :
    fejerCosCosSum 18 (π / 2 + π / 38) < fejerCosCosSum 18 (π / 2) := by
  have hok : okCritNine = true := by decide
  dsimp [okCritNine] at hok; rw [Bool.and_eq_true] at hok
  have hS : (0 : ℝ) < S := by dsimp [S]; norm_num
  have hneg : ((s1HiZ 9 - s0LoZ 9 : ℤ) : ℝ) / S < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast of_decide_eq_true hok.2) hS
  rw [show (18 : ℕ) = 2 * 9 by rfl, show (38 : ℝ) = 2 * (2 * (9 : ℕ) : ℝ) + 2 by norm_num]
  push_cast at hneg; rw [sub_div] at hneg
  linarith [(s0_s1_bounds 9 hok.1).1.1, (s0_s1_bounds 9 hok.1).2.2]

/-- Exact digamma evaluation of $S_n^{(1)}(\frac{1}{2}\pi)$ for even $n$. -/
theorem fejerCosCosSum_pi_div_two_even {n : ℕ} (hn : Even n) :
    fejerCosCosSum n (π / 2) =
      (1 / 2 : ℝ) * Real.digamma ((n : ℝ) / 2 + 1 / 2) +
        (1 / 2 : ℝ) * Real.eulerMascheroniConstant + Real.log 2 +
        (Real.cos 1 / 2) * (Real.digamma ((n : ℝ) / 2 + 1) +
          Real.eulerMascheroniConstant) := by
  rcases hn with ⟨m, rfl⟩
  rw [← two_mul, fejerCosCosSum_pi_div_two_eq_harmonic, show 2 * m / 2 = m by omega,
    show (harmonic (2 * m) : ℝ) + ((Real.cos 1 - 1) / 2) * (harmonic m : ℝ) =
      ((harmonic (2 * m) : ℝ) - (1 / 2 : ℝ) * (harmonic m : ℝ)) +
        (Real.cos 1 / 2) * (harmonic m : ℝ) by ring,
    ← sum_odd_recip_two_mul_eq_harmonic, sum_odd_recip_eq_digamma,
    harmonic_eq_digamma_add_eulerMascheroni,
    show ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring]

/-- Exact digamma evaluation of $S_n^{(1)}(\frac{1}{2}\pi)$ for odd $n$. -/
theorem fejerCosCosSum_pi_div_two_odd {n : ℕ} (hn : Odd n) :
    fejerCosCosSum n (π / 2) =
      (1 / 2 : ℝ) * Real.digamma ((n : ℝ) / 2 + 1) +
        (1 / 2 : ℝ) * Real.eulerMascheroniConstant + Real.log 2 +
        (Real.cos 1 / 2) * (Real.digamma ((n : ℝ) / 2 + 1 / 2) +
          Real.eulerMascheroniConstant) := by
  rcases hn with ⟨m, rfl⟩
  have hodd : (harmonic (2 * m + 1) : ℝ) - (1 / 2 : ℝ) * (harmonic m : ℝ) =
      ∑ j ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (2 * j - 1) := by
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), sum_odd_recip_two_mul_eq_harmonic,
      harmonic_succ (2 * m)]
    push_cast
    field_simp [(by linarith [Nat.cast_nonneg (α := ℝ) m] : 2 * ((m : ℝ) + 1) - 1 ≠ 0)]
    ring
  rw [fejerCosCosSum_pi_div_two_eq_harmonic, show (2 * m + 1) / 2 = m by omega,
    show (harmonic (2 * m + 1) : ℝ) + ((Real.cos 1 - 1) / 2) * (harmonic m : ℝ) =
      ((harmonic (2 * m + 1) : ℝ) - (1 / 2 : ℝ) * (harmonic m : ℝ)) +
        (Real.cos 1 / 2) * (harmonic m : ℝ) by ring,
    hodd, sum_odd_recip_eq_digamma (m + 1), harmonic_eq_digamma_add_eulerMascheroni m,
    show ((2 * m + 1 : ℕ) : ℝ) / 2 + 1 = ((m + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
    show ((2 * m + 1 : ℕ) : ℝ) / 2 + 1 / 2 = (m : ℝ) + 1 by push_cast; ring]

/-- $S_n^{(1)}(\frac{1}{2}\pi) \sim \frac{1 + \cos 1}{2} \log(\frac{1}{2}n)$ as $n \to \infty$. -/
theorem isEquivalent_fejerCosCosSum_pi_div_two_atTop :
    (fun n : ℕ ↦ fejerCosCosSum n (π / 2)) ~[atTop]
      fun n : ℕ ↦ ((1 + Real.cos 1) / 2) * Real.log ((n : ℝ) / 2) := by
  have hinv : (fun n : ℕ ↦ (n : ℝ)⁻¹) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    IsBigO.of_bound 1 (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)] using
        inv_le_one_of_one_le₀ (by exact_mod_cast hn))
  have hc (c : ℝ) : (fun _ : ℕ ↦ c) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    IsBigO.of_bound |c| (Eventually.of_forall fun _ ↦ by simp)
  have hH : (fun n : ℕ ↦ (harmonic n : ℝ) - Real.log ((n : ℝ) / 2)) =O[atTop]
      fun _ : ℕ ↦ (1 : ℝ) := by
    refine ((isBigO_harmonic_sub_log_add_eulerMascheroni.trans hinv).add
      (hc (eulerMascheroniConstant + log 2))).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.log_div (Nat.cast_pos.mpr hn).ne' two_ne_zero]; ring
  have hpi : (fun n : ℕ ↦ fejerCosineSum n π) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    ((isBigO_fejerCosineSum_pi_sub.trans hinv).add (hc (-log 2))).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have hbigO : (fun n : ℕ ↦ fejerCosCosSum n (π / 2) -
      ((1 + Real.cos 1) / 2) * Real.log ((n : ℝ) / 2)) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine ((hH.const_mul_left ((1 + Real.cos 1) / 2)).add
      (hpi.const_mul_left ((Real.cos 1 - 1) / 2))).congr' (Eventually.of_forall fun n ↦ ?_)
      EventuallyEq.rfl
    dsimp only; rw [fejerCosCosSum_pi_div_two_eq_harmonic, fejerCosineSum_pi_eq_harmonic_sub]; ring
  have hnorm : Tendsto (fun n : ℕ ↦ ‖((1 + Real.cos 1) / 2) * Real.log ((n : ℝ) / 2)‖)
      atTop atTop := by
    refine (tendsto_log_div_two_atTop.const_mul_atTop
      (abs_pos.mpr (by linarith [cos_one_pos] : (1 + Real.cos 1) / 2 ≠ 0))).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg (by linarith))]
  exact (hbigO.trans_isLittleO (isLittleO_const_left.mpr (Or.inr hnorm))).isEquivalent

/-- Divergence of the midpoint spike: $S_n^{(1)}(\frac{1}{2}\pi) \to +\infty$ as $n \to \infty$. -/
theorem tendsto_fejerCosCosSum_pi_div_two_atTop :
    Tendsto (fun n : ℕ ↦ fejerCosCosSum n (π / 2)) atTop atTop :=
  isEquivalent_fejerCosCosSum_pi_div_two_atTop.symm.tendsto_atTop
    (tendsto_log_div_two_atTop.const_mul_atTop (by linarith [cos_one_pos]))

/-- Unboundedness of $S_n^{(1)}(x)$: its range is not bounded above. -/
theorem not_bddAbove_range_fejerCosCosSum :
    ¬ BddAbove (Set.range fun p : ℕ × ℝ ↦ fejerCosCosSum p.1 p.2) := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp tendsto_fejerCosCosSum_pi_div_two_atTop (C + 1)).exists
  exact absurd (hC ⟨(n, π / 2), rfl⟩) (by linarith)

end

end Papers.arxiv_2012_01423

end
