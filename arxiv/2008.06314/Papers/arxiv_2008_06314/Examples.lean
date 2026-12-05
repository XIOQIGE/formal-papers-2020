module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoa T. Bui, Ryan Loxton, Asghar Moeini, "A
   Note on the Finite Convergence of Alternating Projections", arXiv:2008.06314 (v1),
   https://arxiv.org/abs/2008.06314. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_06314.DecreaseAndConvex
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Examples of Condition 1, One-Step Finite Convergence, and Non-Transversality

Formalization of Examples 9, 10, 11, and 12 from Section 3 of Hoa T. Bui, Ryan Loxton, and
Asghar Moeini, *A Note on the Finite Convergence of Alternating Projections*
(`arXiv:2008.06314v1`, `APM_Hv9.tex:477-592`) on `EuclideanSpace ℝ (Fin 2)`:

1. **Example 9** (eq. (12), `APM_Hv9.tex:477-532`): `A = {(u, v) | v ≤ 0}` and
   `B = {(u, v) | |u| ≤ v}` intersect at `(0, 0)`, satisfy Condition 1 with
   `α = 1 / (2 * √2)` (`example9_satisfiesCondition1`), and yield linear convergence rate `7 / 8`.
2. **Example 10** (`APM_Hv9.tex:533-548`): shifting `B` by `(0, k)` (`k > 0`)
   gives `d(A, B + (0, k)) = k` (`setDist_ex1SetA_ex1SetBShift`), preserves Condition 1 with
   `α = 1 / (2 * √2)` (`example10_satisfiesCondition1`), and yields 1-step convergence from
   `(x₀, 0)` when `k > 7 * |x₀| / √15` (`example10_one_step_convergence`).
3. **Example 11** (`APM_Hv9.tex:564-583`): `A = {(x, y) | y ≤ 0}` and
   `B = {(x, y) | x² ≤ y}` have vanishing normal angle along `a_n = (1/(n+1), 0)` and
   `b_n = (1/(n+1), 1/(n+1)²)` (`example11_angle_bound`), so neither intrinsic transversality at
   `0` nor Condition 1 holds (`example11_not_satisfiesCondition1`).
4. **Example 12** (`APM_Hv9.tex:584-592`): shifting the parabolic epigraph by
   `(0, k)` (`k > 0`) gives `d(A, B + (0, k)) = k`, yet alternating projections starting at
   `(v₁, 0)` with `v₁ ≠ 0` never attain `d(A, B + (0, k))` in finitely many steps
   (`example12_no_finite_convergence`).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2008_06314

/-! ### Coordinate, Norm, and Epigraph Helpers on `EuclideanSpace ℝ (Fin 2)` -/

section Helpers

@[simp] private lemma vec2_zero (x y : ℝ) : (![x, y] : Fin 2 → ℝ) 0 = x := rfl
@[simp] private lemma vec2_one (x y : ℝ) : (![x, y] : Fin 2 → ℝ) 1 = y := rfl
@[simp] private lemma toLp2_zero (x y : ℝ) :
    (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) 0 = x := rfl
@[simp] private lemma toLp2_one (x y : ℝ) :
    (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) 1 = y := rfl

private lemma continuous_coord0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0

private lemma continuous_coord1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1

private lemma ext_fin2 {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by ext i; fin_cases i <;> assumption

private lemma inner_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_fin2 (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

private lemma dist_sq_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_fin2]; simp

private lemma dist_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_fin2]

private lemma toLp2_ne_zero_of_one_ne {x y : ℝ} (hy : y ≠ 0) :
    (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦
  hy (by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h)

private lemma sub_ne_zero_of_one_ne {p q : EuclideanSpace ℝ (Fin 2)} (h : p 1 ≠ q 1) :
    p - q ≠ 0 := fun hpq ↦
  h (sub_eq_zero.1 (by simpa using congrArg (fun r : EuclideanSpace ℝ (Fin 2) ↦ r 1) hpq))

private lemma proximalNormalCone_image_add_right
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (S : Set X) (c a : X) :
    proximalNormalCone ((fun p ↦ p + c) '' S) (a + c) = proximalNormalCone S a := by
  ext v
  simp only [mem_proximalNormalCone_iff, VariationalAnalysis.mem_nearestPts_iff, Set.mem_image]
  refine ⟨fun ⟨t, y, ht, ⟨⟨a', ha', ha'c⟩, hmin⟩, hv⟩ ↦ ?_,
    fun ⟨t, x, ht, ⟨ha, hmin⟩, hv⟩ ↦ ?_⟩
  · obtain rfl := add_right_cancel ha'c
    refine ⟨t, y - c, ht, ⟨ha', fun z hz ↦ ?_⟩, ?_⟩
    · have h1 := hmin (z + c) ⟨z, hz, rfl⟩
      rw [dist_eq_norm, dist_eq_norm] at h1 ⊢
      have hrew1 : y - c - a' = y - (a' + c) := by abel
      have hrew2 : y - c - z = y - (z + c) := by abel
      rwa [hrew1, hrew2]
    · rw [hv]; congr 1; abel
  · refine ⟨t, x + c, ht, ⟨⟨a, ha, rfl⟩, fun z ⟨z', hz', hzc⟩ ↦ ?_⟩, ?_⟩
    · subst hzc; simpa [dist_eq_norm] using hmin z' hz'
    · simpa [add_sub_add_right_eq_sub] using hv

private lemma epigraphShift_eq_image (f : ℝ → ℝ) (k : ℝ) :
    {p : EuclideanSpace ℝ (Fin 2) | f (p 0) + k ≤ p 1} =
      (fun p ↦ p + WithLp.toLp 2 ![0, k]) '' {p : EuclideanSpace ℝ (Fin 2) | f (p 0) ≤ p 1} := by
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun hp ↦ ⟨p - WithLp.toLp 2 ![0, k], ?_, sub_add_cancel p _⟩, fun ⟨q, hq, hqp⟩ ↦ ?_⟩
  · simp only [PiLp.sub_apply, vec2_zero, vec2_one, sub_zero]; linarith
  · rw [← hqp]; simp only [PiLp.add_apply, vec2_zero, vec2_one, add_zero]; linarith

private lemma setDist_lowerHalfPlane_epigraphShift {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_nn : ∀ x, 0 ≤ f x) {k : ℝ} (hk : 0 < k) :
    setDist {p : EuclideanSpace ℝ (Fin 2) | p 1 ≤ 0}
      {p : EuclideanSpace ℝ (Fin 2) | f (p 0) + k ≤ p 1} = k := by
  have h0A : (0 : EuclideanSpace ℝ (Fin 2)) ∈ {p : EuclideanSpace ℝ (Fin 2) | p 1 ≤ 0} := by simp
  have h0B : WithLp.toLp 2 ![0, k] ∈ {p : EuclideanSpace ℝ (Fin 2) | f (p 0) + k ≤ p 1} := by
    simp [hf0]
  refine le_antisymm ?_ ?_
  · have hle := setDist_le_dist h0A h0B
    have hdist : dist (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![0, k]) = k := by
      rw [dist_fin2]; simp [Real.sqrt_sq hk.le]
    rwa [hdist] at hle
  · rw [le_setDist_iff ⟨0, h0A⟩ ⟨WithLp.toLp 2 ![0, k], h0B⟩]
    intro a ha b hb; rw [dist_fin2]
    have ha1 : a 1 ≤ 0 := ha
    have hb1 : k ≤ b 1 := by have : f (b 0) + k ≤ b 1 := hb; linarith [hf_nn (b 0)]
    have hsq : k ^ 2 ≤ (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by nlinarith [sq_nonneg (a 0 - b 0)]
    calc k = Real.sqrt (k ^ 2) := (Real.sqrt_sq hk.le).symm
      _ ≤ Real.sqrt ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) := Real.sqrt_le_sqrt hsq

end Helpers

/-! ### Example 9: Half-Plane and Epigraph of `|·|` (`APM_Hv9.tex:477-532`) -/

section Example9

/-- The closed lower half-plane `A = {(u, v) ∈ ℝ² | v ≤ 0}` (`APM_Hv9.tex:480`). -/
def ex1SetA : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 ≤ 0}

/-- Definitional unfolding of `ex1SetA`. -/
theorem ex1SetA_def : ex1SetA = {p : EuclideanSpace ℝ (Fin 2) | p 1 ≤ 0} := rfl

/-- Membership characterization for `ex1SetA`. -/
@[simp, grind =]
theorem mem_ex1SetA_iff {p : EuclideanSpace ℝ (Fin 2)} : p ∈ ex1SetA ↔ p 1 ≤ 0 := Iff.rfl

/-- The closed epigraph `B = {(u, v) ∈ ℝ² | |u| ≤ v}` (`APM_Hv9.tex:480`). -/
def ex1SetB : Set (EuclideanSpace ℝ (Fin 2)) := {p | |p 0| ≤ p 1}

/-- Definitional unfolding of `ex1SetB`. -/
theorem ex1SetB_def : ex1SetB = {p : EuclideanSpace ℝ (Fin 2) | |p 0| ≤ p 1} := rfl

/-- Membership characterization for `ex1SetB`. -/
@[simp, grind =]
theorem mem_ex1SetB_iff {p : EuclideanSpace ℝ (Fin 2)} : p ∈ ex1SetB ↔ |p 0| ≤ p 1 := Iff.rfl

/-- `ex1SetA` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_ex1SetA : IsClosed ex1SetA := isClosed_le continuous_coord1 continuous_const

/-- `ex1SetB` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_ex1SetB : IsClosed ex1SetB :=
  isClosed_le (continuous_abs.comp continuous_coord0) continuous_coord1

/-- `ex1SetA` is convex over `ℝ`. -/
theorem convex_ex1SetA : Convex ℝ ex1SetA := by
  intro p hp q hq a b ha hb _
  simp only [mem_ex1SetA_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢; nlinarith

/-- `ex1SetB` is convex over `ℝ`. -/
theorem convex_ex1SetB : Convex ℝ ex1SetB := by
  intro p hp q hq a b ha hb _
  simp only [mem_ex1SetB_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  calc |a * p 0 + b * q 0| ≤ |a * p 0| + |b * q 0| := abs_add_le _ _
    _ = a * |p 0| + b * |q 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * p 1 + b * q 1 := by nlinarith

/-- The origin belongs to `ex1SetA`. -/
theorem zero_mem_ex1SetA : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ex1SetA := by simp

/-- The origin belongs to `ex1SetB`. -/
theorem zero_mem_ex1SetB : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ex1SetB := by simp

/-- `setDist ex1SetA ex1SetB = 0` since `(0, 0) ∈ ex1SetA ∩ ex1SetB`. -/
theorem setDist_ex1SetA_ex1SetB : setDist ex1SetA ex1SetB = 0 :=
  setDist_eq_zero_of_inter_nonempty ⟨0, zero_mem_ex1SetA, zero_mem_ex1SetB⟩

/-- At any interior point `x` of `ex1SetA` (`x 1 < 0`), `proximalNormalCone ex1SetA x = {0}`
(`APM_Hv9.tex:482`). -/
theorem proximalNormalCone_ex1SetA_of_snd_lt_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 < 0) :
    proximalNormalCone ex1SetA x = {0} :=
  proximalNormalCone_eq_singleton_zero_of_mem_nhds
    (Filter.mem_of_superset ((isOpen_lt continuous_coord1 continuous_const).mem_nhds hx)
      fun _ hp ↦ le_of_lt hp)

/-- At any boundary point `x` of `ex1SetA` (`x 1 = 0`),
`proximalNormalCone ex1SetA x = ℝ₊(0, 1)` (`APM_Hv9.tex:485`). -/
theorem proximalNormalCone_ex1SetA_of_snd_eq_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) :
    proximalNormalCone ex1SetA x = rayCone (WithLp.toLp 2 ![0, 1]) := by
  rw [proximalNormalCone_eq_convexNormalCone_of_convex convex_ex1SetA x]
  ext v
  simp only [Set.mem_ofPred_eq, mem_ex1SetA_iff, hx, le_rfl, true_and, inner_fin2,
    mem_rayCone_iff]
  refine ⟨fun hv ↦ ?_, fun ⟨t, ht, hv⟩ u hu ↦ ?_⟩
  · have h1 := hv (WithLp.toLp 2 ![x 0 + 1, 0]) (by simp)
    have h2 := hv (WithLp.toLp 2 ![x 0 - 1, 0]) (by simp)
    have h3 := hv (WithLp.toLp 2 ![x 0, -1]) (by norm_num)
    simp only [PiLp.sub_apply, vec2_zero, vec2_one, hx] at h1 h2 h3
    refine ⟨v 1, by linarith, ext_fin2 ?_ ?_⟩ <;> simp [show v 0 = 0 by linarith]
  · rw [hv]; simp only [PiLp.smul_apply, PiLp.sub_apply, vec2_zero, vec2_one, smul_eq_mul, hx]
    nlinarith

/-- At any interior point `y` of `ex1SetB` (`|y 0| < y 1`), `proximalNormalCone ex1SetB y = {0}`
(`APM_Hv9.tex:482`). -/
theorem proximalNormalCone_ex1SetB_of_abs_lt_snd
    {y : EuclideanSpace ℝ (Fin 2)} (hy : |y 0| < y 1) :
    proximalNormalCone ex1SetB y = {0} :=
  proximalNormalCone_eq_singleton_zero_of_mem_nhds
    (Filter.mem_of_superset
      ((isOpen_lt (continuous_abs.comp continuous_coord0) continuous_coord1).mem_nhds hy)
      fun _ hp ↦ le_of_lt hp)

/-- At any nonzero boundary point `y` of `ex1SetB` (`y 0 ≠ 0`, `y 1 = |y 0|`),
`proximalNormalCone ex1SetB y` is `ℝ₊(1, -1)` if `y 0 > 0` and `ℝ₊(-1, -1)` if `y 0 < 0`
(`APM_Hv9.tex:486-489`). -/
theorem proximalNormalCone_ex1SetB_of_snd_eq_abs {y : EuclideanSpace ℝ (Fin 2)}
    (hy0 : y 0 ≠ 0) (hy1 : y 1 = |y 0|) :
    proximalNormalCone ex1SetB y =
      if 0 < y 0 then rayCone (WithLp.toLp 2 ![1, -1])
      else rayCone (WithLp.toLp 2 ![-1, -1]) := by
  rw [proximalNormalCone_eq_convexNormalCone_of_convex convex_ex1SetB y]
  split_ifs with hpos
  · have hy1' : y 1 = y 0 := hy1.trans (abs_of_pos hpos)
    ext v
    simp only [Set.mem_ofPred_eq, mem_ex1SetB_iff, hy1, le_rfl, true_and, inner_fin2,
      mem_rayCone_iff]
    refine ⟨fun hv ↦ ?_, fun ⟨t, ht, hv⟩ u hu ↦ ?_⟩
    · have h1 := hv (WithLp.toLp 2 ![2 * y 0, 2 * y 0]) (by simp [abs_of_pos hpos])
      have h2 := hv 0 (by simp)
      have h3 := hv (WithLp.toLp 2 ![y 0, y 0 + 1]) (by simp [abs_of_pos hpos])
      simp only [PiLp.sub_apply, PiLp.zero_apply, vec2_zero, vec2_one, hy1'] at h1 h2 h3
      have hsum : v 0 + v 1 = 0 := by nlinarith
      refine ⟨v 0, by linarith, ext_fin2 ?_ ?_⟩ <;> simp [show v 1 = -v 0 by linarith]
    · rw [hv]; simp only [PiLp.smul_apply, PiLp.sub_apply, vec2_zero, vec2_one, smul_eq_mul, hy1']
      have hu0 : u 0 ≤ u 1 := (le_abs_self (u 0)).trans hu; nlinarith
  · have hneg : y 0 < 0 := lt_of_le_of_ne (not_lt.1 hpos) hy0
    have hy1' : y 1 = -y 0 := hy1.trans (abs_of_neg hneg)
    ext v
    simp only [Set.mem_ofPred_eq, mem_ex1SetB_iff, hy1, le_rfl, true_and, inner_fin2,
      mem_rayCone_iff]
    refine ⟨fun hv ↦ ?_, fun ⟨t, ht, hv⟩ u hu ↦ ?_⟩
    · have h1 := hv (WithLp.toLp 2 ![2 * y 0, -2 * y 0]) (by simp [abs_of_neg hneg])
      have h2 := hv 0 (by simp)
      have h3 := hv (WithLp.toLp 2 ![y 0, -y 0 + 1]) (by simp [abs_of_neg hneg])
      simp only [PiLp.sub_apply, PiLp.zero_apply, vec2_zero, vec2_one, hy1'] at h1 h2 h3
      have hdiff : v 0 - v 1 = 0 := by nlinarith
      refine ⟨-v 0, by linarith, ext_fin2 ?_ ?_⟩ <;> simp [show v 1 = v 0 by linarith]
    · rw [hv]; simp only [PiLp.smul_apply, PiLp.sub_apply, vec2_zero, vec2_one, smul_eq_mul, hy1']
      have hu0 : -u 0 ≤ u 1 := (neg_le_abs (u 0)).trans hu; nlinarith

private lemma ex1SetB_rayCone_dist_sq {x y : EuclideanSpace ℝ (Fin 2)} {x₁ x₂ s : ℝ}
    (hs : s = 1 ∨ s = -1) (hx0 : x 0 = x₁) (hx1 : x 1 = 0) (hy0 : y 0 = x₂) (hy1 : y 1 = |x₂|)
    (hx₂ : x₂ ≠ 0) (hsx : 0 < s * x₂) :
    (x₁ - 2 * x₂) ^ 2 / (2 * ((x₁ - x₂) ^ 2 + x₂ ^ 2)) ≤
      Metric.infDist (‖x - y‖⁻¹ • (x - y)) (rayCone (WithLp.toLp 2 ![s, -1])) ^ 2 := by
  set D : ℝ := (x₁ - x₂) ^ 2 + x₂ ^ 2
  have hD_pos : 0 < D := by dsimp [D]; linarith [sq_pos_of_ne_zero hx₂, sq_nonneg (x₁ - x₂)]
  have hxy_ne : x - y ≠ 0 :=
    sub_ne_zero_of_one_ne (fun h0 ↦ hx₂ (abs_eq_zero.1 (by linarith [hx1, hy1])))
  have hnorm_xy_sq : ‖x - y‖ ^ 2 = D := by
    rw [norm_sq_fin2]; simp only [PiLp.sub_apply, hx0, hx1, hy0, hy1, D, zero_sub,
      even_two, Even.neg_pow, sq_abs]
  have huB_ne : (WithLp.toLp 2 ![s, -1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    toLp2_ne_zero_of_one_ne (by norm_num)
  have hinner_and_norm : inner ℝ (WithLp.toLp 2 ![s, -1]) (x - y) = s * x₁ ∧
      ‖(WithLp.toLp 2 ![s, -1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 ∧
      (s * x₁) ^ 2 = x₁ ^ 2 := by
    rcases hs with rfl | rfl
    · have hx₂_pos : 0 < x₂ := by linarith
      refine ⟨?_, ?_, by ring⟩
      · rw [inner_fin2]; simp only [PiLp.sub_apply, vec2_zero, vec2_one, hx0, hx1, hy0, hy1,
          abs_of_pos hx₂_pos]; ring
      · rw [norm_sq_fin2]; simp only [vec2_zero, vec2_one]; norm_num
    · have hx₂_neg : x₂ < 0 := by linarith
      refine ⟨?_, ?_, by ring⟩
      · rw [inner_fin2]; simp only [PiLp.sub_apply, vec2_zero, vec2_one, hx0, hx1, hy0, hy1,
          abs_of_neg hx₂_neg]; ring
      · rw [norm_sq_fin2]; simp only [vec2_zero, vec2_one]; norm_num
  rcases hinner_and_norm with ⟨hinnerB, huB_norm_sq, hsq1⟩
  rw [infDist_unit_rayCone_sq huB_ne hxy_ne, hinnerB]
  split_ifs with hsx₁
  · rw [real_inner_comm, hinnerB, huB_norm_sq, hnorm_xy_sq, hsq1]
    have hident : 1 - x₁ ^ 2 / (2 * D) = (x₁ - 2 * x₂) ^ 2 / (2 * D) := by
      dsimp [D]; field_simp [hD_pos.ne']; ring
    linarith
  · have hnum : (x₁ - 2 * x₂) ^ 2 ≤ 2 * D := by dsimp [D]; nlinarith [sq_nonneg x₁]
    rw [div_le_one (by positivity)]; exact hnum

private lemma example9_boundary_angle_bound {x₁ x₂ : ℝ} (hx₂ : x₂ ≠ 0) :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₂, |x₂|]
    1 / (2 * Real.sqrt 2) ≤
      max
        (Metric.infDist (‖x - y‖⁻¹ • (x - y)) (proximalNormalCone ex1SetB y))
        (Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone ex1SetA x)) := by
  intro x y
  have hyx_ne : y - x ≠ 0 := sub_ne_zero_of_one_ne (fun h0 ↦ hx₂ (abs_eq_zero.1 h0))
  set D : ℝ := (x₁ - x₂) ^ 2 + x₂ ^ 2
  have hD_pos : 0 < D := by dsimp [D]; linarith [sq_pos_of_ne_zero hx₂, sq_nonneg (x₁ - x₂)]
  have hnorm_yx_sq : ‖y - x‖ ^ 2 = D := by
    rw [norm_sq_fin2]; simp only [x, y, D, PiLp.sub_apply, vec2_zero, vec2_one, sub_zero, sq_abs]
    ring
  have huA_ne : (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    toLp2_ne_zero_of_one_ne one_ne_zero
  have huA_norm_sq : ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [norm_sq_fin2]; simp
  have hinnerA : inner ℝ (WithLp.toLp 2 ![0, 1]) (y - x) = |x₂| := by
    rw [inner_fin2]; simp [x, y]
  set dA : ℝ := Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone ex1SetA x)
  set dB : ℝ := Metric.infDist (‖x - y‖⁻¹ • (x - y)) (proximalNormalCone ex1SetB y)
  have hdA_sq : dA ^ 2 = (x₁ - x₂) ^ 2 / D := by
    dsimp [dA]
    rw [proximalNormalCone_ex1SetA_of_snd_eq_zero rfl, infDist_unit_rayCone_sq huA_ne hyx_ne,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd (hinnerA ▸ abs_pos.2 hx₂) hnot),
      real_inner_comm, hinnerA, huA_norm_sq, hnorm_yx_sq, one_mul, sq_abs]
    dsimp [D]; field_simp [hD_pos.ne']; ring
  have hdB_sq : (x₁ - 2 * x₂) ^ 2 / (2 * D) ≤ dB ^ 2 := by
    have hy0 : y 0 = x₂ := rfl
    have hy1 : y 1 = |x₂| := rfl
    dsimp only [dB, D]
    rw [proximalNormalCone_ex1SetB_of_snd_eq_abs (hy0 ▸ hx₂) hy1, hy0]
    split_ifs with hx₂_pos
    · exact ex1SetB_rayCone_dist_sq (Or.inl rfl) rfl rfl hy0 hy1 hx₂ (by linarith)
    · have hx₂_neg : x₂ < 0 := lt_of_le_of_ne (not_lt.1 hx₂_pos) hx₂
      exact ex1SetB_rayCone_dist_sq (Or.inr rfl) rfl rfl hy0 hy1 hx₂ (by linarith)
  have hsum_sq : (1 : ℝ) / 4 ≤ dA ^ 2 + dB ^ 2 := by
    have hnum_ge : (1 / 2 : ℝ) * D ≤ 2 * (x₁ - x₂) ^ 2 + (x₁ - 2 * x₂) ^ 2 := by
      dsimp [D]; nlinarith [sq_nonneg (2 * x₁ - 3 * x₂)]
    have hdiv_ge : (1 : ℝ) / 4 ≤ (2 * (x₁ - x₂) ^ 2 + (x₁ - 2 * x₂) ^ 2) / (2 * D) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hcomb : (2 * (x₁ - x₂) ^ 2 + (x₁ - 2 * x₂) ^ 2) / (2 * D) =
        (x₁ - x₂) ^ 2 / D + (x₁ - 2 * x₂) ^ 2 / (2 * D) := by field_simp [hD_pos.ne']
    linarith
  have hc_sq : (1 / (2 * Real.sqrt 2)) ^ 2 = (1 : ℝ) / 8 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / (4 * Real.sqrt 2 ^ 2) := by ring
      _ = 1 / 8 := by rw [hsq2]; norm_num
  have hmax_sq : (1 / (2 * Real.sqrt 2)) ^ 2 ≤ (max dB dA) ^ 2 := by
    have hA_nn : 0 ≤ dA := Metric.infDist_nonneg
    have hB_nn : 0 ≤ dB := Metric.infDist_nonneg
    nlinarith [le_max_right dB dA, le_max_left dB dA]
  nlinarith [show (0 : ℝ) ≤ 1 / (2 * Real.sqrt 2) by positivity,
    le_max_of_le_right (b := dB) (Metric.infDist_nonneg (x := ‖y - x‖⁻¹ • (y - x))
      (s := proximalNormalCone ex1SetA x))]

/-- **Example 9** (eq. (12), `APM_Hv9.tex:477-532`): the half-plane `ex1SetA` and
epigraph `ex1SetB` satisfy Condition 1 with parameter `α = 1 / (2 * √2)`. -/
theorem example9_satisfiesCondition1 :
    SatisfiesCondition1 ex1SetA ex1SetB (1 / (2 * Real.sqrt 2)) := by
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hle1 : 1 / (2 * Real.sqrt 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩, fun x hx y hyB hyA ↦ ?_⟩
  rw [setDist_ex1SetA_ex1SetB] at hyA
  have hy_notA : y ∉ ex1SetA := fun hmem ↦ by
    rw [Metric.infDist_zero_of_mem hmem] at hyA; exact lt_irrefl 0 hyA
  rw [mem_ex1SetA_iff, not_le] at hy_notA
  have hxA : x 1 ≤ 0 := hx.1
  by_cases hx_int : x 1 < 0
  · have hxy : y - x ≠ 0 := sub_ne_zero_of_one_ne (by linarith)
    have hdist : Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone ex1SetA x) = 1 := by
      rw [proximalNormalCone_ex1SetA_of_snd_lt_zero hx_int, Metric.infDist_singleton,
        dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hxy)]
    exact le_max_of_le_right (hdist ▸ hle1)
  · by_cases hy_int : |y 0| < y 1
    · have hxy : x - y ≠ 0 := sub_ne_zero_of_one_ne (by linarith)
      have hdist : Metric.infDist (‖x - y‖⁻¹ • (x - y)) (proximalNormalCone ex1SetB y) = 1 := by
        rw [proximalNormalCone_ex1SetB_of_abs_lt_snd hy_int, Metric.infDist_singleton,
          dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hxy)]
      exact le_max_of_le_left (hdist ▸ hle1)
    · have hx1_eq : x 1 = 0 := le_antisymm hxA (not_lt.1 hx_int)
      have hy1_eq : y 1 = |y 0| := le_antisymm (not_lt.1 hy_int) hyB
      have hy0_ne : y 0 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hy1_eq; linarith
      rw [ext_fin2 (p := x) (q := WithLp.toLp 2 ![x 0, 0]) rfl hx1_eq,
        ext_fin2 (p := y) (q := WithLp.toLp 2 ![y 0, |y 0|]) rfl hy1_eq]
      exact example9_boundary_angle_bound hy0_ne

/-- The linear convergence rate parameter in Example 9 (`APM_Hv9.tex:530`):
`1 - (1 / (2 * √2)) ^ 2 = 7 / 8`. -/
theorem example9_rate : 1 - (1 / (2 * Real.sqrt 2)) ^ 2 = 7 / 8 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc 1 - (1 / (2 * Real.sqrt 2)) ^ 2 = 1 - 1 / (4 * Real.sqrt 2 ^ 2) := by ring
    _ = 7 / 8 := by rw [hsq2]; norm_num

end Example9

/-! ### Example 10: Shifted Epigraph of `|·|` and One-Step Convergence (`APM_Hv9.tex:533-548`) -/

section Example10

/-- The shifted epigraph `B + (0, k) = {(u, v) ∈ ℝ² | |u| + k ≤ v}` (`APM_Hv9.tex:535`). -/
def ex1SetBShift (k : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | |p 0| + k ≤ p 1}

/-- Definitional unfolding of `ex1SetBShift`. -/
theorem ex1SetBShift_def (k : ℝ) :
    ex1SetBShift k = {p : EuclideanSpace ℝ (Fin 2) | |p 0| + k ≤ p 1} := rfl

/-- Membership characterization for `ex1SetBShift`. -/
@[simp, grind =]
theorem mem_ex1SetBShift_iff {k : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ ex1SetBShift k ↔ |p 0| + k ≤ p 1 := Iff.rfl

/-- `ex1SetBShift k` is the vertical translate of `ex1SetB` by `(0, k)`. -/
theorem ex1SetBShift_eq_image (k : ℝ) :
    ex1SetBShift k = (fun p ↦ p + WithLp.toLp 2 ![0, k]) '' ex1SetB :=
  epigraphShift_eq_image abs k

/-- `ex1SetBShift k` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_ex1SetBShift (k : ℝ) : IsClosed (ex1SetBShift k) :=
  isClosed_le ((continuous_abs.comp continuous_coord0).add (continuous_const (y := k)))
    continuous_coord1

/-- `ex1SetBShift k` is convex over `ℝ`. -/
theorem convex_ex1SetBShift (k : ℝ) : Convex ℝ (ex1SetBShift k) := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ex1SetBShift_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  calc |a * p 0 + b * q 0| + k
      ≤ (|a * p 0| + |b * q 0|) + (a + b) * k := by
        rw [hab, one_mul]; linarith [abs_add_le (a * p 0) (b * q 0)]
    _ = a * (|p 0| + k) + b * (|q 0| + k) := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
    _ ≤ a * p 1 + b * q 1 := by nlinarith

/-- `(0, k)` belongs to `ex1SetBShift k`. -/
theorem zero_k_mem_ex1SetBShift (k : ℝ) : WithLp.toLp 2 ![0, k] ∈ ex1SetBShift k := by simp

/-- For `k > 0`, `setDist ex1SetA (ex1SetBShift k) = k` (`APM_Hv9.tex:535`). -/
theorem setDist_ex1SetA_ex1SetBShift {k : ℝ} (hk : 0 < k) :
    setDist ex1SetA (ex1SetBShift k) = k := by
  rw [ex1SetA_def, ex1SetBShift_def]
  exact setDist_lowerHalfPlane_epigraphShift abs_zero abs_nonneg hk

/-- **Example 10 (Condition 1 under vertical shift)** (`APM_Hv9.tex:533-545`):
for every `k > 0`, `ex1SetA` and `ex1SetBShift k` satisfy Condition 1 with parameter
`α = 1 / (2 * √2)`. -/
theorem example10_satisfiesCondition1 {k : ℝ} (hk : 0 < k) :
    SatisfiesCondition1 ex1SetA (ex1SetBShift k) (1 / (2 * Real.sqrt 2)) := by
  have h1 := example9_satisfiesCondition1
  refine ⟨h1.1, fun x hx y hyB hyA ↦ ?_⟩
  rw [setDist_ex1SetA_ex1SetBShift hk] at hyA
  have hxA : x 1 ≤ 0 := hx.1
  have hy1 : k ≤ y 1 := by have : |y 0| + k ≤ y 1 := hyB; linarith [abs_nonneg (y 0)]
  by_cases hx_int : x 1 < 0
  · have hxy : y - x ≠ 0 := sub_ne_zero_of_one_ne (by linarith)
    have hdist : Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone ex1SetA x) = 1 := by
      rw [proximalNormalCone_ex1SetA_of_snd_lt_zero hx_int, Metric.infDist_singleton,
        dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hxy)]
    exact le_max_of_le_right (hdist ▸ h1.1.2.le)
  · by_cases hy_int : |y 0| + k < y 1
    · have hopen := isOpen_lt
        ((continuous_abs.comp continuous_coord0).add (continuous_const (y := k)))
        continuous_coord1
      have hcone : proximalNormalCone (ex1SetBShift k) y = {0} :=
        proximalNormalCone_eq_singleton_zero_of_mem_nhds
          (Filter.mem_of_superset (hopen.mem_nhds hy_int) fun _ hp ↦ le_of_lt hp)
      have hxy : x - y ≠ 0 := sub_ne_zero_of_one_ne (by linarith)
      have hdist : Metric.infDist (‖x - y‖⁻¹ • (x - y))
          (proximalNormalCone (ex1SetBShift k) y) = 1 := by
        rw [hcone, Metric.infDist_singleton, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hxy)]
      exact le_max_of_le_left (hdist ▸ h1.1.2.le)
    · have hx1_eq : x 1 = 0 := le_antisymm hxA (not_lt.1 hx_int)
      have hy1_eq : y 1 = |y 0| + k := le_antisymm (not_lt.1 hy_int) hyB
      have hy0_ne : y 0 ≠ 0 := fun h0 ↦ by
        have hy_pt : y = WithLp.toLp 2 ![0, k] :=
          ext_fin2 (by simp [h0]) (by simp [hy1_eq, h0])
        have hinf_le : Metric.infDist y ex1SetA ≤ k := by
          have hle := Metric.infDist_le_dist_of_mem zero_mem_ex1SetA (x := y)
          have hd : dist y 0 = k := by rw [hy_pt, dist_fin2]; simp [Real.sqrt_sq hk.le]
          rwa [hd] at hle
        linarith
      set x₁ : ℝ := x 0
      set x₂ : ℝ := y 0
      set s : ℝ := if 0 < x₂ then k else -k
      have hx_eq : x = WithLp.toLp 2 ![x₁, 0] := ext_fin2 rfl hx1_eq
      have hy_eq : y = WithLp.toLp 2 ![x₂, |x₂| + k] := ext_fin2 rfl hy1_eq
      have hs_abs : |x₂ + s| = |x₂| + k := by
        dsimp [s]; split_ifs with hp
        · rw [abs_of_pos hp, abs_of_pos (by linarith)]
        · have hn : x₂ < 0 := lt_of_le_of_ne (not_lt.1 hp) hy0_ne
          rw [abs_of_neg hn, abs_of_neg (by linarith)]; ring
      have hs_sign : 0 < x₂ + s ↔ 0 < x₂ := by
        dsimp [s]; split_ifs with hp
        · exact iff_of_true (by linarith) hp
        · have hn : x₂ < 0 := lt_of_le_of_ne (not_lt.1 hp) hy0_ne
          exact iff_of_false (by linarith) hp
      have hx₂s_ne : x₂ + s ≠ 0 := fun h0 ↦ by
        rw [h0, abs_zero] at hs_abs; linarith [abs_nonneg x₂]
      set x' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁ + s, 0]
      set y' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₂ + s, |x₂ + s|]
      have hdiff : x - y = x' - y' :=
        ext_fin2 (by simp [hx_eq, hy_eq, x', y']) (by simp [hx_eq, hy_eq, hs_abs, x', y'])
      have hdiff' : y - x = y' - x' := by
        have h1' : y - x = -(x - y) := by abel
        have h2' : y' - x' = -(x' - y') := by abel
        rw [h1', hdiff, h2']
      have hcA' : proximalNormalCone ex1SetA x' = proximalNormalCone ex1SetA x := by
        rw [proximalNormalCone_ex1SetA_of_snd_eq_zero hx1_eq]
        exact proximalNormalCone_ex1SetA_of_snd_eq_zero rfl
      have hcB' : proximalNormalCone ex1SetB y' = proximalNormalCone (ex1SetBShift k) y := by
        have hy_shift : y = WithLp.toLp 2 ![x₂, |x₂|] + WithLp.toLp 2 ![0, k] :=
          ext_fin2 (by simp [hy_eq]) (by simp [hy_eq])
        rw [ex1SetBShift_eq_image, hy_shift, proximalNormalCone_image_add_right,
          proximalNormalCone_ex1SetB_of_snd_eq_abs (y := y') (by simpa [y'] using hx₂s_ne)
            (by simp [y']),
          proximalNormalCone_ex1SetB_of_snd_eq_abs (y := WithLp.toLp 2 ![x₂, |x₂|]) hy0_ne
            (by simp)]
        dsimp only [y', toLp2_zero]; simp only [hs_sign]; rfl
      have hres := example9_boundary_angle_bound (x₁ := x₁ + s) (x₂ := x₂ + s) hx₂s_ne
      dsimp only at hres
      rwa [← hdiff, ← hdiff', hcA', hcB'] at hres

/-- In Example 10 (`APM_Hv9.tex:547`), when `|x₀_coord| ≤ k`, the unique nearest point in
`ex1SetBShift k` to `(x₀_coord, 0)` is `(0, k)`. -/
theorem nearestPts_ex1SetBShift_of_le {x₀_coord k : ℝ} (hk : |x₀_coord| ≤ k) :
    VariationalAnalysis.nearestPts (ex1SetBShift k) (WithLp.toLp 2 ![x₀_coord, 0]) =
      {WithLp.toLp 2 ![0, k]} := by
  have hmem : WithLp.toLp 2 ![0, k] ∈
      VariationalAnalysis.nearestPts (ex1SetBShift k) (WithLp.toLp 2 ![x₀_coord, 0]) := by
    rw [VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex (convex_ex1SetBShift k)]
    refine ⟨zero_k_mem_ex1SetBShift k, fun z hz ↦ ?_⟩
    rw [inner_fin2]; simp only [PiLp.sub_apply, vec2_zero, vec2_one, sub_zero, zero_sub]
    have hz1 : |z 0| + k ≤ z 1 := hz
    have hprod : x₀_coord * z 0 ≤ k * |z 0| :=
      (le_abs_self _).trans ((abs_mul x₀_coord (z 0)).le.trans
        (mul_le_mul_of_nonneg_right hk (abs_nonneg _)))
    have hk_nn : 0 ≤ k := (abs_nonneg x₀_coord).trans hk
    nlinarith
  exact (VariationalAnalysis.subsingleton_nearestPts_of_convex
    (convex_ex1SetBShift k) _).eq_singleton_of_mem hmem

/-- In Example 10 (`APM_Hv9.tex:547`), when `|x₀_coord| ≤ k`,
`d((x₀_coord, 0), B + (0, k)) = √(x₀_coord² + k²)`. -/
theorem infDist_ex1SetBShift_of_le {x₀_coord k : ℝ} (hk : |x₀_coord| ≤ k) :
    Metric.infDist (WithLp.toLp 2 ![x₀_coord, 0]) (ex1SetBShift k) =
      Real.sqrt (x₀_coord ^ 2 + k ^ 2) := by
  have hmem : WithLp.toLp 2 ![0, k] ∈
      VariationalAnalysis.nearestPts (ex1SetBShift k) (WithLp.toLp 2 ![x₀_coord, 0]) := by
    rw [nearestPts_ex1SetBShift_of_le hk]; exact Set.mem_singleton _
  rw [← (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hmem).2, dist_fin2]; simp

/-- **Example 10 (One-step convergence threshold)** (`APM_Hv9.tex:546-548`):
for `x₀ = (x₀_coord, 0)` and shift `k > 7 * |x₀_coord| / √15`, `nearestPts (ex1SetBShift k) x₀`
equals `{(0, k)}`, `Metric.infDist x₀ (ex1SetBShift k) < k / (7 / 8)`, and the step-bound floor
`⌊log(k / d(x₀, B + (0, k))) / log(7 / 8)⌋₊` vanishes (so 1 step suffices). -/
theorem example10_one_step_convergence {x₀_coord k : ℝ}
    (hk : 7 * |x₀_coord| / Real.sqrt 15 < k) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀_coord, 0]
    VariationalAnalysis.nearestPts (ex1SetBShift k) x₀ = {WithLp.toLp 2 ![0, k]} ∧
      Metric.infDist x₀ (ex1SetBShift k) < k / (7 / 8) ∧
      ⌊Real.log (k / Metric.infDist x₀ (ex1SetBShift k)) / Real.log (7 / 8)⌋₊ = 0 := by
  intro x₀
  have hsqrt15_pos : 0 < Real.sqrt 15 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt15_lt : Real.sqrt 15 < 7 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  have hk_abs : |x₀_coord| ≤ k := by
    have h1 : |x₀_coord| ≤ 7 * |x₀_coord| / Real.sqrt 15 := by
      rw [le_div_iff₀ hsqrt15_pos]; nlinarith [abs_nonneg x₀_coord]
    linarith
  have hk_pos : 0 < k := by
    by_cases hx0 : x₀_coord = 0
    · simpa [hx0] using hk
    · have hlt : |x₀_coord| < 7 * |x₀_coord| / Real.sqrt 15 := by
        rw [lt_div_iff₀ hsqrt15_pos]; nlinarith [abs_pos.2 hx0]
      exact (abs_nonneg x₀_coord).trans_lt (hlt.trans hk)
  have hinf_lt : Metric.infDist x₀ (ex1SetBShift k) < k / (7 / 8) := by
    rw [infDist_ex1SetBShift_of_le hk_abs]
    have h7abs : 7 * |x₀_coord| < k * Real.sqrt 15 := (div_lt_iff₀ hsqrt15_pos).1 hk
    have hsq_abs : (7 * |x₀_coord|) ^ 2 < (k * Real.sqrt 15) ^ 2 :=
      pow_lt_pow_left₀ h7abs (by positivity) two_ne_zero
    have hsq15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    have h49 : 49 * x₀_coord ^ 2 < 15 * k ^ 2 := by
      have h1 : (7 * |x₀_coord|) ^ 2 = 49 * x₀_coord ^ 2 := by
        calc (7 * |x₀_coord|) ^ 2 = 49 * |x₀_coord| ^ 2 := by ring
          _ = 49 * x₀_coord ^ 2 := by rw [sq_abs]
      have h2 : (k * Real.sqrt 15) ^ 2 = 15 * k ^ 2 := by
        calc (k * Real.sqrt 15) ^ 2 = k ^ 2 * Real.sqrt 15 ^ 2 := by ring
          _ = 15 * k ^ 2 := by rw [hsq15]; ring
      linarith
    have hsq_goal : x₀_coord ^ 2 + k ^ 2 < (k / (7 / 8)) ^ 2 := by nlinarith
    calc Real.sqrt (x₀_coord ^ 2 + k ^ 2)
        < Real.sqrt ((k / (7 / 8)) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq_goal
      _ = k / (7 / 8) := Real.sqrt_sq (by positivity)
  refine ⟨nearestPts_ex1SetBShift_of_le hk_abs, hinf_lt, ?_⟩
  set d : ℝ := Metric.infDist x₀ (ex1SetBShift k)
  have hd_ge : k ≤ d := by
    rw [← setDist_ex1SetA_ex1SetBShift hk_pos]
    exact setDist_le_infDist_right (by simp [x₀])
      ⟨WithLp.toLp 2 ![0, k], zero_k_mem_ex1SetBShift k⟩
  have hd_pos : 0 < d := hk_pos.trans_le hd_ge
  have hlog_neg : Real.log (7 / 8) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hratio_gt : 7 / 8 < k / d := by
    rw [lt_div_iff₀ hd_pos]
    have hmul : d * (7 / 8) < k := (lt_div_iff₀ (by norm_num)).1 hinf_lt
    linarith
  have hnum_gt : Real.log (7 / 8) < Real.log (k / d) := Real.log_lt_log (by norm_num) hratio_gt
  exact Nat.floor_eq_zero.2 ((div_lt_one_of_neg hlog_neg).2 hnum_gt)

end Example10

/-! ### Example 11: Half-Plane and Parabolic Epigraph (`APM_Hv9.tex:564-583`) -/

section Example11

/-- The closed lower half-plane `A = {(x, y) ∈ ℝ² | y ≤ 0}` (`APM_Hv9.tex:566`). -/
def ex2SetA : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 ≤ 0}

/-- Definitional unfolding of `ex2SetA`. -/
theorem ex2SetA_def : ex2SetA = {p : EuclideanSpace ℝ (Fin 2) | p 1 ≤ 0} := rfl

/-- Membership characterization for `ex2SetA`. -/
@[simp, grind =]
theorem mem_ex2SetA_iff {p : EuclideanSpace ℝ (Fin 2)} : p ∈ ex2SetA ↔ p 1 ≤ 0 := Iff.rfl

/-- The closed parabolic epigraph `B = {(x, y) ∈ ℝ² | x² ≤ y}` (`APM_Hv9.tex:566`). -/
def ex2SetB : Set (EuclideanSpace ℝ (Fin 2)) := {p | (p 0) ^ 2 ≤ p 1}

/-- Definitional unfolding of `ex2SetB`. -/
theorem ex2SetB_def : ex2SetB = {p : EuclideanSpace ℝ (Fin 2) | (p 0) ^ 2 ≤ p 1} := rfl

/-- Membership characterization for `ex2SetB`. -/
@[simp, grind =]
theorem mem_ex2SetB_iff {p : EuclideanSpace ℝ (Fin 2)} : p ∈ ex2SetB ↔ (p 0) ^ 2 ≤ p 1 := Iff.rfl

/-- `ex2SetA` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_ex2SetA : IsClosed ex2SetA := isClosed_ex1SetA

/-- `ex2SetB` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_ex2SetB : IsClosed ex2SetB :=
  isClosed_le (continuous_coord0.pow 2) continuous_coord1

/-- `ex2SetA` is convex over `ℝ`. -/
theorem convex_ex2SetA : Convex ℝ ex2SetA := convex_ex1SetA

/-- `ex2SetB` is convex over `ℝ`. -/
theorem convex_ex2SetB : Convex ℝ ex2SetB := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ex2SetB_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  have hnonneg : 0 ≤ a * b * (p 0 - q 0) ^ 2 := by positivity
  have hid : (a + b) * (a * (p 0) ^ 2 + b * (q 0) ^ 2) - (a * p 0 + b * q 0) ^ 2 =
      a * b * (p 0 - q 0) ^ 2 := by ring
  rw [hab, one_mul] at hid; nlinarith

/-- The origin belongs to `ex2SetA`. -/
theorem zero_mem_ex2SetA : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ex2SetA := by simp

/-- The origin belongs to `ex2SetB`. -/
theorem zero_mem_ex2SetB : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ex2SetB := by simp

/-- `setDist ex2SetA ex2SetB = 0` since `(0, 0) ∈ ex2SetA ∩ ex2SetB`. -/
theorem setDist_ex2SetA_ex2SetB : setDist ex2SetA ex2SetB = 0 :=
  setDist_eq_zero_of_inter_nonempty ⟨0, zero_mem_ex2SetA, zero_mem_ex2SetB⟩

/-- At any point `(x₀, x₀²)` on the parabola, `proximalNormalCone ex2SetB (x₀, x₀²) = ℝ₊(2x₀, -1)`
(`APM_Hv9.tex:569`). -/
theorem proximalNormalCone_ex2SetB_parabola (x₀ : ℝ) :
    proximalNormalCone ex2SetB (WithLp.toLp 2 ![x₀, x₀ ^ 2]) =
      rayCone (WithLp.toLp 2 ![2 * x₀, -1]) := by
  rw [proximalNormalCone_eq_convexNormalCone_of_convex convex_ex2SetB _]
  ext v
  simp only [Set.mem_ofPred_eq, mem_ex2SetB_iff, vec2_zero, vec2_one,
    le_rfl, true_and, inner_fin2, mem_rayCone_iff]
  refine ⟨fun hv ↦ ?_, fun ⟨t, ht, hv⟩ u hu ↦ ?_⟩
  · have hup := hv (WithLp.toLp 2 ![x₀, x₀ ^ 2 + 1]) (by simp)
    simp only [PiLp.sub_apply, vec2_zero, vec2_one] at hup
    have hv1 : v 1 ≤ 0 := by linarith
    by_cases hv1_zero : v 1 = 0
    · have hpos1 := hv (WithLp.toLp 2 ![x₀ + 1, (x₀ + 1) ^ 2]) (by simp)
      have hneg1 := hv (WithLp.toLp 2 ![x₀ - 1, (x₀ - 1) ^ 2]) (by simp)
      simp only [PiLp.sub_apply, vec2_zero, vec2_one, hv1_zero] at hpos1 hneg1
      refine ⟨0, le_rfl, ext_fin2 ?_ ?_⟩ <;> simp [show v 0 = 0 by linarith, hv1_zero]
    · have hv1_neg : v 1 < 0 := lt_of_le_of_ne hv1 hv1_zero
      set c : ℝ := v 0 + 2 * x₀ * v 1
      set h : ℝ := -c / (2 * v 1)
      have hpar := hv (WithLp.toLp 2 ![x₀ + h, (x₀ + h) ^ 2]) (by simp)
      simp only [PiLp.sub_apply, vec2_zero, vec2_one] at hpar
      have hquad : h * c + v 1 * h ^ 2 ≤ 0 := by dsimp [c]; linarith
      have hc_sq : c ^ 2 ≤ 0 := by
        have hid : h * c + v 1 * h ^ 2 = c ^ 2 / (4 * (-v 1)) := by
          dsimp [h]; field_simp [hv1_zero]; ring
        rw [hid, div_le_iff₀ (by linarith : 0 < 4 * (-v 1))] at hquad; linarith
      have hc0 : c = 0 := sq_eq_zero_iff.1 (le_antisymm hc_sq (sq_nonneg c))
      refine ⟨-v 1, by linarith, ext_fin2 ?_ ?_⟩ <;>
        simp [show v 0 = (-v 1) * (2 * x₀) by dsimp [c] at hc0; linarith]
  · rw [hv]; simp only [PiLp.smul_apply, PiLp.sub_apply, vec2_zero, vec2_one, smul_eq_mul]
    have hid : 2 * x₀ * (u 0 - x₀) - (u 1 - x₀ ^ 2) = -((u 0 - x₀) ^ 2 + (u 1 - (u 0) ^ 2)) := by
      ring
    have hnonpos : 2 * x₀ * (u 0 - x₀) - (u 1 - x₀ ^ 2) ≤ 0 := by
      rw [hid]; nlinarith [sq_nonneg (u 0 - x₀)]
    nlinarith

/-- **Example 11 (Quantitative normal-angle bound)** (`APM_Hv9.tex:573-581`):
along `a_n = (1/(n+1), 0)` and `b_n = (1/(n+1), 1/(n+1)²)`, the maximum unit-normal distance to
`N_A(a_n)` and `N_B(b_n)` is at most `2 / (n + 1)`. -/
theorem example11_angle_bound (n : ℕ) :
    let a_n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / ((n : ℝ) + 1), 0]
    let b_n : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1) ^ 2]
    max
      (Metric.infDist (‖a_n - b_n‖⁻¹ • (a_n - b_n)) (proximalNormalCone ex2SetB b_n))
      (Metric.infDist (‖b_n - a_n‖⁻¹ • (b_n - a_n)) (proximalNormalCone ex2SetA a_n)) ≤
        2 / ((n : ℝ) + 1) := by
  intro a_n b_n
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnorm_ba : ‖b_n - a_n‖ = 1 / ((n : ℝ) + 1) ^ 2 := by
    rw [← dist_eq_norm, dist_fin2]
    simp only [a_n, b_n, vec2_zero, vec2_one, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_add]
    exact Real.sqrt_sq (by positivity)
  have hnorm_ab : ‖a_n - b_n‖ = 1 / ((n : ℝ) + 1) ^ 2 := by rw [norm_sub_rev, hnorm_ba]
  have hunit_ba : ‖b_n - a_n‖⁻¹ • (b_n - a_n) = WithLp.toLp 2 ![0, 1] := by
    rw [hnorm_ba]; refine ext_fin2 ?_ ?_ <;> simp [a_n, b_n]; field_simp [hn_pos.ne']
  have hunit_ab : ‖a_n - b_n‖⁻¹ • (a_n - b_n) = WithLp.toLp 2 ![0, -1] := by
    rw [hnorm_ab]; refine ext_fin2 ?_ ?_ <;> simp [a_n, b_n]; field_simp [hn_pos.ne']
  have hdA :
      Metric.infDist (‖b_n - a_n‖⁻¹ • (b_n - a_n)) (proximalNormalCone ex2SetA a_n) = 0 := by
    change Metric.infDist (‖b_n - a_n‖⁻¹ • (b_n - a_n)) (proximalNormalCone ex1SetA a_n) = 0
    rw [hunit_ba, proximalNormalCone_ex1SetA_of_snd_eq_zero rfl]
    exact Metric.infDist_zero_of_mem (self_mem_rayCone _)
  have hdB : Metric.infDist (‖a_n - b_n‖⁻¹ • (a_n - b_n)) (proximalNormalCone ex2SetB b_n) ≤
      2 / ((n : ℝ) + 1) := by
    have hb_eq : b_n = WithLp.toLp 2 ![1 / ((n : ℝ) + 1), (1 / ((n : ℝ) + 1)) ^ 2] :=
      ext_fin2 rfl (by simp [b_n])
    rw [hunit_ab, hb_eq, proximalNormalCone_ex2SetB_parabola]
    have hle := Metric.infDist_le_dist_of_mem
      (self_mem_rayCone (WithLp.toLp 2 ![2 * (1 / ((n : ℝ) + 1)), -1]))
      (x := WithLp.toLp 2 ![0, -1])
    have hdist : dist (WithLp.toLp 2 ![0, -1])
        (WithLp.toLp 2 ![2 * (1 / ((n : ℝ) + 1)), -1]) = 2 / ((n : ℝ) + 1) := by
      rw [dist_fin2]
      simp only [vec2_zero, vec2_one, zero_sub, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, even_two, Even.neg_pow]
      have hrew : 2 * (1 / ((n : ℝ) + 1)) = 2 / ((n : ℝ) + 1) := by ring
      rw [hrew]; exact Real.sqrt_sq (by positivity)
    rw [hdist] at hle; exact hle
  rw [hdA, max_eq_left Metric.infDist_nonneg]; exact hdB

/-- **Example 11 (Failure of intrinsic transversality at `0`)** (`APM_Hv9.tex:582`):
`{ex2SetA, ex2SetB}` is not intrinsically transversal at `0` for any `α`. -/
theorem example11_not_isIntrinsicallyTransversalAt_zero (α : ℝ) :
    ¬ IsIntrinsicallyTransversalAt ex2SetA ex2SetB 0 α := by
  rintro ⟨_, ⟨hα_pos, _⟩, ρ, hρ_pos, htr⟩
  set ε : ℝ := min (α / 2) (ρ / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hα_pos) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2n : 2 / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hn_pos]; have h1 : 2 < (n : ℝ) * ε := (div_lt_iff₀ hε_pos).1 hn; nlinarith
  set a_n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / ((n : ℝ) + 1), 0]
  set b_n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1) ^ 2]
  have ha_mem : a_n ∈ (ex2SetA \ ex2SetB) ∩ Metric.ball 0 ρ := by
    refine ⟨⟨by simp [a_n], ?_⟩, ?_⟩
    · simp only [mem_ex2SetB_iff, a_n, vec2_zero, vec2_one, not_le]; positivity
    · rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hρ_pos.le, norm_sq_fin2]
      simp only [a_n, vec2_zero, vec2_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      have h1 : 1 / ((n : ℝ) + 1) < ρ := by
        have hpos1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have h2 : 2 / ((n : ℝ) + 1) < ρ / 4 := lt_of_lt_of_le h2n (min_le_right _ _)
        have h2_eq : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
        linarith
      exact pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
  have hb_mem : b_n ∈ (ex2SetB \ ex2SetA) ∩ Metric.ball 0 ρ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [mem_ex2SetB_iff, b_n, vec2_zero, vec2_one]; rw [one_div_pow]
    · simp only [mem_ex2SetA_iff, b_n, vec2_one, not_le]; positivity
    · rw [Metric.mem_ball, dist_zero_right]
      have hnorm_le : ‖b_n‖ ≤ 2 / ((n : ℝ) + 1) := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_fin2]
        simp only [b_n, vec2_zero, vec2_one]
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
          (div_le_one hn_pos).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have h2 : (1 / ((n : ℝ) + 1) ^ 2) ^ 2 ≤ (1 / ((n : ℝ) + 1)) ^ 2 := by
          have : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          exact pow_le_pow_left₀ (by positivity) this 2
        have h3 : (2 / ((n : ℝ) + 1)) ^ 2 = 4 * (1 / ((n : ℝ) + 1)) ^ 2 := by ring
        linarith [sq_nonneg (1 / ((n : ℝ) + 1))]
      linarith [min_le_right (α / 2) (ρ / 4)]
  have hle := htr a_n ha_mem b_n hb_mem
  have hbound := example11_angle_bound n
  linarith [min_le_left (α / 2) (ρ / 4)]

/-- **Example 11 (Failure of Condition 1)** (`APM_Hv9.tex:582`):
`ex2SetA` and `ex2SetB` do not satisfy Condition 1 for any `α : ℝ`. -/
theorem example11_not_satisfiesCondition1 (α : ℝ) :
    ¬ SatisfiesCondition1 ex2SetA ex2SetB α := by
  intro h1
  have h1'' : SatisfiesCondition1'' ex2SetA ex2SetB α :=
    (satisfiesCondition1_iff_satisfiesCondition1''_of_inter_nonempty isClosed_ex2SetA
      ⟨0, zero_mem_ex2SetA, zero_mem_ex2SetB⟩ α).1 h1
  exact example11_not_isIntrinsicallyTransversalAt_zero α
    (isIntrinsicallyTransversalAt_of_satisfiesCondition1''
      ⟨zero_mem_ex2SetA, zero_mem_ex2SetB⟩ h1'')

end Example11

/-! ### Example 12: Shifted Parabolic Epigraph and No Finite Convergence -/

section Example12

/-- The shifted parabolic epigraph `B + (0, k) = {(x, y) ∈ ℝ² | x² + k ≤ y}` (`APM_Hv9.tex:586`). -/
def ex2SetBShift (k : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | (p 0) ^ 2 + k ≤ p 1}

/-- Definitional unfolding of `ex2SetBShift`. -/
theorem ex2SetBShift_def (k : ℝ) :
    ex2SetBShift k = {p : EuclideanSpace ℝ (Fin 2) | (p 0) ^ 2 + k ≤ p 1} := rfl

/-- Membership characterization for `ex2SetBShift`. -/
@[simp, grind =]
theorem mem_ex2SetBShift_iff {k : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ ex2SetBShift k ↔ (p 0) ^ 2 + k ≤ p 1 := Iff.rfl

/-- `ex2SetBShift k` is the vertical translate of `ex2SetB` by `(0, k)`. -/
theorem ex2SetBShift_eq_image (k : ℝ) :
    ex2SetBShift k = (fun p ↦ p + WithLp.toLp 2 ![0, k]) '' ex2SetB :=
  epigraphShift_eq_image (· ^ 2) k

/-- `ex2SetBShift k` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_ex2SetBShift (k : ℝ) : IsClosed (ex2SetBShift k) :=
  isClosed_le ((continuous_coord0.pow 2).add (continuous_const (y := k))) continuous_coord1

/-- `ex2SetBShift k` is convex over `ℝ`. -/
theorem convex_ex2SetBShift (k : ℝ) : Convex ℝ (ex2SetBShift k) := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ex2SetBShift_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  have hnonneg : 0 ≤ a * b * (p 0 - q 0) ^ 2 := by positivity
  have hid : (a + b) * (a * (p 0) ^ 2 + b * (q 0) ^ 2) - (a * p 0 + b * q 0) ^ 2 =
      a * b * (p 0 - q 0) ^ 2 := by ring
  rw [hab, one_mul] at hid
  have hk_eq : k = a * k + b * k := by
    calc k = (a + b) * k := by rw [hab, one_mul]
      _ = a * k + b * k := by ring
  nlinarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

/-- `(0, k)` belongs to `ex2SetBShift k`. -/
theorem zero_k_mem_ex2SetBShift (k : ℝ) : WithLp.toLp 2 ![0, k] ∈ ex2SetBShift k := by simp

/-- For `k > 0`, `setDist ex2SetA (ex2SetBShift k) = k` (`APM_Hv9.tex:586`). -/
theorem setDist_ex2SetA_ex2SetBShift {k : ℝ} (hk : 0 < k) :
    setDist ex2SetA (ex2SetBShift k) = k := by
  rw [ex2SetA_def, ex2SetBShift_def]
  exact setDist_lowerHalfPlane_epigraphShift (f := fun x ↦ x ^ 2) (by norm_num)
    (fun _ ↦ sq_nonneg _) hk

private lemma nearestPts_ex2SetA_of_snd_nonneg {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 ≤ y 1) :
    VariationalAnalysis.nearestPts ex2SetA y = {WithLp.toLp 2 ![y 0, 0]} := by
  have hmem : WithLp.toLp 2 ![y 0, 0] ∈ VariationalAnalysis.nearestPts ex2SetA y := by
    rw [VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex convex_ex2SetA]
    refine ⟨by simp, fun z hz ↦ ?_⟩
    rw [inner_fin2]
    simp only [PiLp.sub_apply, vec2_zero, vec2_one, sub_self, zero_mul, sub_zero, zero_add]
    have hz1 : z 1 ≤ 0 := hz; nlinarith
  exact (VariationalAnalysis.subsingleton_nearestPts_of_convex
    convex_ex2SetA y).eq_singleton_of_mem hmem

private lemma nearestPts_ex2SetBShift_fst_ne_zero {k : ℝ} (hk : 0 < k)
    {w y : EuclideanSpace ℝ (Fin 2)} (hw0 : w 0 ≠ 0) (hw1 : w 1 = 0)
    (hy : y ∈ VariationalAnalysis.nearestPts (ex2SetBShift k) w) :
    y 0 ≠ 0 := by
  intro hy0
  have hy1_ge : k ≤ y 1 := by
    have : (y 0) ^ 2 + k ≤ y 1 := hy.1; rw [hy0] at this; linarith
  have hy1_eq : y 1 = k := by
    by_contra hne
    have hy1_gt : k < y 1 := lt_of_le_of_ne hy1_ge (Ne.symm hne)
    have hdist_le := hy.2 (WithLp.toLp 2 ![0, k]) (zero_k_mem_ex2SetBShift k)
    have hsq_le : dist w y ^ 2 ≤ dist w (WithLp.toLp 2 ![0, k]) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hdist_le 2
    rw [dist_sq_fin2, dist_sq_fin2] at hsq_le
    simp only [vec2_zero, vec2_one, hy0, hw1] at hsq_le; nlinarith
  have hy_eq : y = WithLp.toLp 2 ![0, k] := ext_fin2 hy0 hy1_eq
  have hcone : w - y ∈ proximalNormalCone (ex2SetBShift k) y :=
    sub_mem_proximalNormalCone_of_mem_nearestPts hy
  have hcone_eq : proximalNormalCone (ex2SetBShift k) (WithLp.toLp 2 ![0, k]) =
      rayCone (WithLp.toLp 2 ![0, -1]) := by
    have hk_add : (WithLp.toLp 2 ![0, k] : EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![0, 0] + WithLp.toLp 2 ![0, k] := ext_fin2 (by simp) (by simp)
    have hzero : (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![0, (0 : ℝ) ^ 2] := ext_fin2 rfl (by simp)
    rw [ex2SetBShift_eq_image]
    have hpt : proximalNormalCone ((fun p ↦ p + WithLp.toLp 2 ![0, k]) '' ex2SetB)
        (WithLp.toLp 2 ![0, k]) =
        proximalNormalCone ((fun p ↦ p + WithLp.toLp 2 ![0, k]) '' ex2SetB)
          (WithLp.toLp 2 ![0, 0] + WithLp.toLp 2 ![0, k]) := by rw [← hk_add]
    rw [hpt, proximalNormalCone_image_add_right, hzero, proximalNormalCone_ex2SetB_parabola 0]
    rw [ext_fin2 (p := WithLp.toLp 2 ![2 * (0 : ℝ), -1])
      (q := WithLp.toLp 2 ![0, -1]) (by simp) rfl]
  rw [hy_eq, hcone_eq, mem_rayCone_iff] at hcone
  rcases hcone with ⟨t, _, ht⟩
  have h0 : (w - WithLp.toLp 2 ![0, k]) 0 =
      (t • (WithLp.toLp 2 ![0, -1] : EuclideanSpace ℝ (Fin 2))) 0 :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ht
  simp only [PiLp.sub_apply, PiLp.smul_apply, vec2_zero, sub_zero, smul_eq_mul, mul_zero] at h0
  exact hw0 h0

/-- **Example 12 (Invariance of nonzero first coordinate)** (`APM_Hv9.tex:587-588`):
for any alternating projection sequence `x` for `(ex2SetA, ex2SetBShift k)` (`k > 0`) starting at
`x 0 = (v₁, 0)` with `v₁ ≠ 0`, every iterate satisfies `(x n) 0 ≠ 0`. -/
theorem example12_coord_zero_ne_zero {k v₁ : ℝ} (hk : 0 < k) (hv₁ : v₁ ≠ 0)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsAlternatingProjSeq ex2SetA (ex2SetBShift k) x)
    (hx0 : x 0 = WithLp.toLp 2 ![v₁, 0]) (n : ℕ) :
    (x n) 0 ≠ 0 := by
  have hpair : ∀ m : ℕ, ((x (2 * m)) 0 ≠ 0 ∧ (x (2 * m)) 1 = 0) ∧ (x (2 * m + 1)) 0 ≠ 0 := by
    intro m
    induction m with
    | zero =>
      have h0_zero : (x 0) 0 ≠ 0 := by simp [hx0, hv₁]
      have h0_one : (x 0) 1 = 0 := by simp [hx0]
      exact ⟨⟨h0_zero, h0_one⟩,
        nearestPts_ex2SetBShift_fst_ne_zero hk h0_zero h0_one (hx.2 0).1⟩
    | succ m ih =>
      have hm1_snd : 0 ≤ (x (2 * m + 1)) 1 := by
        have : (x (2 * m + 1) 0) ^ 2 + k ≤ (x (2 * m + 1)) 1 := hx.odd_mem m
        linarith [sq_nonneg ((x (2 * m + 1)) 0)]
      have hm2_eq : x (2 * (m + 1)) = WithLp.toLp 2 ![(x (2 * m + 1)) 0, 0] := by
        have hstep := (hx.2 m).2
        rw [show 2 * m + 2 = 2 * (m + 1) by ring] at hstep
        rw [nearestPts_ex2SetA_of_snd_nonneg hm1_snd, Set.mem_singleton_iff] at hstep
        exact hstep
      have hm2_zero : (x (2 * (m + 1))) 0 ≠ 0 := by simp [hm2_eq, ih.2]
      have hm2_one : (x (2 * (m + 1))) 1 = 0 := by simp [hm2_eq]
      exact ⟨⟨hm2_zero, hm2_one⟩,
        nearestPts_ex2SetBShift_fst_ne_zero hk hm2_zero hm2_one (hx.2 (m + 1)).1⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact (hpair m).1.1
  · exact (hpair m).2

/-- **Example 12 (No finite convergence)** (`APM_Hv9.tex:584-592`):
for `k > 0`, any alternating projection sequence `x` for `(ex2SetA, ex2SetBShift k)` starting at
`x 0 = (v₁, 0)` with `v₁ ≠ 0` strictly fails to attain `setDist ex2SetA (ex2SetBShift k)` at
every step `n : ℕ`. -/
theorem example12_no_finite_convergence {k v₁ : ℝ} (hk : 0 < k) (hv₁ : v₁ ≠ 0)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsAlternatingProjSeq ex2SetA (ex2SetBShift k) x)
    (hx0 : x 0 = WithLp.toLp 2 ![v₁, 0]) (n : ℕ) :
    setDist ex2SetA (ex2SetBShift k) < ‖x (n + 1) - x n‖ := by
  rw [setDist_ex2SetA_ex2SetBShift hk]
  have hstep : ∀ m : ℕ, k < ‖x (2 * m + 1) - x (2 * m)‖ ∧
      k < ‖x (2 * (m + 1)) - x (2 * m + 1)‖ := by
    intro m
    have ha1 : (x (2 * m)) 1 ≤ 0 := hx.even_mem m
    have ha2 : (x (2 * (m + 1))) 1 ≤ 0 := hx.even_mem (m + 1)
    have hb : (x (2 * m + 1) 0) ^ 2 + k ≤ (x (2 * m + 1)) 1 := hx.odd_mem m
    have hb0 : (x (2 * m + 1)) 0 ≠ 0 := example12_coord_zero_ne_zero hk hv₁ hx hx0 (2 * m + 1)
    have hgt1 : k < (x (2 * m + 1)) 1 - (x (2 * m)) 1 := by linarith [sq_pos_of_ne_zero hb0]
    have hgt2 : k < (x (2 * m + 1)) 1 - (x (2 * (m + 1))) 1 := by linarith [sq_pos_of_ne_zero hb0]
    have hsq1 : k ^ 2 < ‖x (2 * m + 1) - x (2 * m)‖ ^ 2 := by
      rw [norm_sq_fin2]; simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg ((x (2 * m + 1)) 0 - (x (2 * m)) 0)]
    have hsq2 : k ^ 2 < ‖x (2 * (m + 1)) - x (2 * m + 1)‖ ^ 2 := by
      rw [norm_sq_fin2]; simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg ((x (2 * (m + 1))) 0 - (x (2 * m + 1)) 0)]
    exact ⟨by nlinarith [norm_nonneg (x (2 * m + 1) - x (2 * m))],
      by nlinarith [norm_nonneg (x (2 * (m + 1)) - x (2 * m + 1))]⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact (hstep m).1
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]; exact (hstep m).2

end Example12

end Papers.arxiv_2008_06314
