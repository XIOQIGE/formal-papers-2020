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

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2012_01423.Defs

/-!
# Jacobi–Anger Expansions, Bessel Series, and Endpoint Taylor Asymptotics

Jacobi–Anger trigonometric expansions, infinite Bessel series representations for $S_n^{(1)}(x)$,
$S_n^{(3)}(x)$, and $S_n^{(4)}(x)$, and fifth-order endpoint Taylor expansions at $x = 0$ and
$x = \pi$ for R. B. Paris, *On some F\'ejer-type trigonometric sums* (`arXiv:2012.01423v1`). All
declarations live strictly in `namespace Papers.arxiv_2012_01423`.

## Main declarations

* **Fifth-order endpoint Taylor asymptotics**: `isBigO_sin_sin_sub_nhds_zero`,
  `isBigO_sin_sin_mul_sub_nhds_pi`, `isBigO_fejerSinSinSum_sub_nhds_zero`,
  `isBigO_fejerSinSinSum_sub_nhds_pi`.
* **Jacobi–Anger identities**: `hasSum_besselJ_odd_sin_complex`,
  `hasSum_besselJ_odd_cos_complex`, `hasSum_besselJ_even_cos_complex`,
  `hasSum_besselJ_odd_sin`, `hasSum_besselJ_odd_cos`, `hasSum_besselJ_even_cos`.
* **Bessel series representations**: `hasSum_fejerSinCosSum_besselJ`,
  `hasSum_fejerSinSinSum_besselJ`, `hasSum_fejerCosCosSum_besselJ`.

## Source correspondence

* `FejerSums.tex` (`arXiv:2012.01423v1`):
  - `\label{e15}`: `hasSum_besselJ_odd_cos_complex`, `hasSum_besselJ_odd_sin_complex`,
    `hasSum_besselJ_odd_cos`, `hasSum_besselJ_odd_sin`, `hasSum_besselJ_even_cos`.
  - `\label{e3B}`, `\label{e41}`: `hasSum_fejerSinCosSum_besselJ`,
    `hasSum_fejerSinSinSum_besselJ`, `hasSum_fejerCosCosSum_besselJ`.
  - Section 5 endpoint Taylor expansions (lines 581–590): `isBigO_sin_sin_sub_nhds_zero`,
    `isBigO_sin_sin_mul_sub_nhds_pi`, `isBigO_fejerSinSinSum_sub_nhds_zero`,
    `isBigO_fejerSinSinSum_sub_nhds_pi`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_01423

open Filter Set Asymptotics Real
open scoped Topology Real

/-! ### Endpoint Taylor expansions for `sin (sin u)` and `fejerSinSinSum` -/

private lemma sin_neg_one_pow_mul' (k : ℕ) (u : ℝ) :
    sin ((-1 : ℝ) ^ k * u) = (-1 : ℝ) ^ k * sin u := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by ring, pow_mul]; norm_num
  · have ho : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [ho, neg_one_mul, sin_neg, neg_one_mul]

private lemma nonneg_of_hasDerivAt_nonneg (f f' : ℝ → ℝ) (hf0 : f 0 = 0)
    (hfd : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ f' t)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f u := by
  have hdiff : Differentiable ℝ f := fun t ↦ (hfd t).differentiableAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun t ht ↦ (hfd t).deriv ▸ hnn t (interior_subset ht)
  exact hf0 ▸ hmono (by simp : (0 : ℝ) ∈ Ici 0) hu hu

private lemma cos_le_taylor4 {u : ℝ} (hu : 0 ≤ u) : cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  suffices 0 ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - cos u by linarith
  refine nonneg_of_hasDerivAt_nonneg (fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t)
    (fun t ↦ sin t - (t - t ^ 3 / 6)) (by simp) (fun t ↦ ?_)
    (fun t ht ↦ by linarith [sin_ge_sub_cube ht]) hu
  exact ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
    ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_cos t)).congr_deriv (by ring)

private lemma sin_le_taylor5 {u : ℝ} (hu : 0 ≤ u) : sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
  suffices 0 ≤ u - u ^ 3 / 6 + u ^ 5 / 120 - sin u by linarith
  refine nonneg_of_hasDerivAt_nonneg (fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - sin t)
    (fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) (by simp) (fun t ↦ ?_)
    (fun t ht ↦ by linarith [cos_le_taylor4 ht]) hu
  exact ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
    ((hasDerivAt_pow 5 t).div_const 120)).sub (hasDerivAt_sin t)).congr_deriv (by ring)

private lemma taylor6_le_cos {u : ℝ} (hu : 0 ≤ u) :
    1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 ≤ cos u := by
  suffices 0 ≤ cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) by linarith
  refine nonneg_of_hasDerivAt_nonneg (fun t ↦ cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - sin t) (by simp) (fun t ↦ ?_)
    (fun t ht ↦ by linarith [sin_le_taylor5 ht]) hu
  exact ((hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
    ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
    ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by ring)

private lemma taylor7_le_sin {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 ≤ sin u := by
  suffices 0 ≤ sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040) by linarith
  refine nonneg_of_hasDerivAt_nonneg
    (fun t ↦ sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (fun t ↦ cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (by simp) (fun t ↦ ?_)
    (fun t ht ↦ by linarith [taylor6_le_cos ht]) hu
  exact ((hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
    ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
    ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv (by ring)

private lemma abs_sin_sub_taylor5_le (u : ℝ) :
    |sin u - (u - u ^ 3 / 6 + u ^ 5 / 120)| ≤ |u| ^ 7 / 5040 := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_le]
    exact ⟨by linarith [taylor7_le_sin hu], by linarith [sin_le_taylor5 hu, pow_nonneg hu 7]⟩
  · have hnu : 0 ≤ -u := neg_nonneg.mpr hu
    have h1 := taylor7_le_sin hnu; have h2 := sin_le_taylor5 hnu
    rw [sin_neg] at h1 h2; rw [abs_of_nonpos hu, abs_le]
    refine ⟨?_, ?_⟩ <;> linarith [pow_nonneg hnu 7, show (-u) ^ 3 = -(u ^ 3) by ring,
      show (-u) ^ 5 = -(u ^ 5) by ring, show (-u) ^ 7 = -(u ^ 7) by ring]

/-- Fifth-order Taylor expansion $\sin(\sin u) = u - \frac{u^3}{3} + \frac{u^5}{10} + O(u^7)$ as
$u \to 0$. -/
theorem isBigO_sin_sin_sub_nhds_zero :
    (fun u : ℝ ↦ sin (sin u) - (u - u ^ 3 / 3 + u ^ 5 / 10)) =O[𝓝 0] (fun u : ℝ ↦ u ^ 7) := by
  let P : ℝ → ℝ := fun v ↦ v - v ^ 3 / 6 + v ^ 5 / 120
  let Q : ℝ → ℝ := fun u ↦
    -1 / 40 + 25 * u ^ 2 / 5184 - 199 * u ^ 4 / 259200 + 79 * u ^ 6 / 777600 -
      979 * u ^ 8 / 93312000 + 149 * u ^ 10 / 186624000 - u ^ 12 / 23328000 +
      23 * u ^ 14 / 14929920000 - u ^ 16 / 29859840000 + u ^ 18 / 2985984000000
  have hPP (u : ℝ) : P (P u) - (u - u ^ 3 / 3 + u ^ 5 / 10) = u ^ 7 * Q u := by dsimp [P, Q]; ring
  have hdiffP {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) : |P a - P b| ≤ 5 * |a - b| := by
    have hfac : P a - P b = (a - b) * (1 - (a ^ 2 + a * b + b ^ 2) / 6 +
        (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) / 120) := by dsimp [P]; ring
    rw [hfac, abs_mul, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have ha2 : a ^ 2 ≤ 4 := by nlinarith [abs_le.mp ha]
    have hb2 : b ^ 2 ≤ 4 := by nlinarith [abs_le.mp hb]
    have hab : |a * b| ≤ 4 := by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
    rw [abs_le]; constructor <;> nlinarith [abs_le.mp hab, sq_nonneg a, sq_nonneg b]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) (by dsimp [Q]; fun_prop : Continuous Q).continuousOn
  rw [Asymptotics.isBigO_iff]; refine ⟨1 + M, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with u hu
  have hu1 : |u| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using hu : |u| < 1).le
  have hPu_le : |P u| ≤ 2 := by
    have hu3 : |u ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu1
    have hu5 : |u ^ 5| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu1
    dsimp [P]; rw [abs_le]; constructor <;> linarith [abs_le.mp hu1, abs_le.mp hu3, abs_le.mp hu5]
  have h1 : |sin (sin u) - P (sin u)| ≤ |u| ^ 7 / 5040 := (abs_sin_sub_taylor5_le (sin u)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) abs_sin_le_abs 7) (by norm_num))
  have h2 : |P (sin u) - P (P u)| ≤ 5 * (|u| ^ 7 / 5040) :=
    (hdiffP ((abs_sin_le_one u).trans (by norm_num)) hPu_le).trans
      (mul_le_mul_of_nonneg_left (abs_sin_sub_taylor5_le u) (by norm_num))
  have h3 : |P (P u) - (u - u ^ 3 / 3 + u ^ 5 / 10)| ≤ M * |u| ^ 7 := by
    rw [hPP u, abs_mul, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using hM u (abs_le.mp hu1)) (by positivity)
  have hsplit : sin (sin u) - (u - u ^ 3 / 3 + u ^ 5 / 10) =
      (sin (sin u) - P (sin u)) + (P (sin u) - P (P u)) +
        (P (P u) - (u - u ^ 3 / 3 + u ^ 5 / 10)) := by ring
  have htri1 := abs_add_le ((sin (sin u) - P (sin u)) + (P (sin u) - P (P u)))
    (P (P u) - (u - u ^ 3 / 3 + u ^ 5 / 10))
  have htri2 := abs_add_le (sin (sin u) - P (sin u)) (P (sin u) - P (P u))
  simp only [Real.norm_eq_abs, abs_pow]; rw [hsplit]; nlinarith [pow_nonneg (abs_nonneg u) 7]

private lemma isBigO_sin_sin_comp_mul (c : ℝ) {g : ℝ → ℝ} (hg : Tendsto g (𝓝 c) (𝓝 0)) (k : ℕ) :
    (fun x : ℝ ↦ sin (sin (k * g x)) -
      ((k * g x) - (k * g x) ^ 3 / 3 + (k * g x) ^ 5 / 10)) =O[𝓝 c] (fun x : ℝ ↦ g x ^ 7) := by
  have hcomp := isBigO_sin_sin_sub_nhds_zero.comp_tendsto (by simpa using hg.const_mul (k : ℝ))
  refine hcomp.trans ?_
  change (fun x : ℝ ↦ ((k : ℝ) * g x) ^ 7) =O[𝓝 c] fun x : ℝ ↦ g x ^ 7
  rw [show (fun x : ℝ ↦ ((k : ℝ) * g x) ^ 7) = fun x : ℝ ↦ (k : ℝ) ^ 7 * g x ^ 7 by ext x; ring]
  exact (isBigO_refl (fun x : ℝ ↦ g x ^ 7) (𝓝 c)).const_mul_left ((k : ℝ) ^ 7)

/-- Fifth-order Taylor expansion of $\sin(\sin(kx))$ as $x \to \pi$ for $1 \le k$. -/
theorem isBigO_sin_sin_mul_sub_nhds_pi {k : ℕ} (hk : 1 ≤ k) :
    (fun x : ℝ ↦ sin (sin (k * x)) -
      (-1 : ℝ) ^ (k - 1) * ((k * (π - x)) - (k * (π - x)) ^ 3 / 3 + (k * (π - x)) ^ 5 / 10))
      =O[𝓝 π] (fun x : ℝ ↦ (π - x) ^ 7) := by
  have hsign (x : ℝ) : sin (sin (k * x)) = (-1 : ℝ) ^ (k - 1) * sin (sin (k * (π - x))) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, show ((m + 1 : ℕ) : ℝ) * x = (m + 1 : ℕ) * π - (m + 1 : ℕ) * (π - x)
      by push_cast; ring, sin_nat_mul_pi_sub, pow_succ, mul_neg_one, neg_mul, neg_neg,
      sin_neg_one_pow_mul']
  have htend : Tendsto (fun x : ℝ ↦ π - x) (𝓝 π) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun x : ℝ ↦ π - x).tendsto π
  exact ((isBigO_sin_sin_comp_mul π htend k).const_mul_left ((-1 : ℝ) ^ (k - 1))).congr'
    (Eventually.of_forall fun x ↦ by dsimp only; rw [hsign x]; ring) EventuallyEq.rfl

private lemma sum_Icc_weighted_poly (w : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    (∑ k ∈ Finset.Icc 1 n, w k * ((k * u) - (k * u) ^ 3 / 3 + (k * u) ^ 5 / 10) / (k : ℝ)) =
      (∑ k ∈ Finset.Icc 1 n, w k) * u -
        (∑ k ∈ Finset.Icc 1 n, w k * (k : ℝ) ^ 2) * (u ^ 3 / 3) +
        (∑ k ∈ Finset.Icc 1 n, w k * (k : ℝ) ^ 4) * (u ^ 5 / 10) := by
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by grind)
  field_simp [hk0]

private lemma sum_Icc_sq_real (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2) = (1 / 6 : ℝ) * n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]; push_cast; ring

private lemma sum_Icc_pow_four_real (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 4) =
      (1 / 30 : ℝ) * n * (n + 1) * (2 * n + 1) * (3 * (n : ℝ) ^ 2 + 3 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]; push_cast; ring

/-- Fifth-order Taylor expansion of `fejerSinSinSum n` at $x = 0$ with $O(x^7)$ remainder. -/
theorem isBigO_fejerSinSinSum_sub_nhds_zero (n : ℕ) :
    (fun x : ℝ ↦ fejerSinSinSum n x -
      ((n : ℝ) * x - (1 / 6 : ℝ) * n * (n + 1) * (2 * n + 1) *
        ((1 / 3 : ℝ) * x ^ 3 - (1 / 50 : ℝ) * (3 * (n : ℝ) ^ 2 + 3 * n - 1) * x ^ 5)))
      =O[𝓝 0] (fun x : ℝ ↦ x ^ 7) := by
  have hpoly (x : ℝ) :
      (∑ k ∈ Finset.Icc 1 n, ((k * x) - (k * x) ^ 3 / 3 + (k * x) ^ 5 / 10) / (k : ℝ)) =
        (n : ℝ) * x - (1 / 6 : ℝ) * n * (n + 1) * (2 * n + 1) *
          ((1 / 3 : ℝ) * x ^ 3 - (1 / 50 : ℝ) * (3 * (n : ℝ) ^ 2 + 3 * n - 1) * x ^ 5) := by
    simpa [one_mul, sum_Icc_sq_real, sum_Icc_pow_four_real, sub_eq_add_neg, mul_add, mul_assoc,
      mul_left_comm, mul_comm] using
      (sum_Icc_weighted_poly (fun _ ↦ 1) n x).trans (by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        simp only [one_mul, sum_Icc_sq_real, sum_Icc_pow_four_real]; ring)
  have hterm (k : ℕ) :
      (fun x : ℝ ↦ (sin (sin (k * x)) - ((k * x) - (k * x) ^ 3 / 3 + (k * x) ^ 5 / 10)) / k)
        =O[𝓝 0] (fun x : ℝ ↦ x ^ 7) :=
    ((isBigO_sin_sin_comp_mul 0 (continuous_id'.tendsto 0) k).const_mul_left (k : ℝ)⁻¹).congr'
      (Eventually.of_forall fun x ↦ by dsimp only; ring) EventuallyEq.rfl
  refine (Asymptotics.IsBigO.sum (s := Finset.Icc 1 n) fun k _ ↦ hterm k).congr'
    (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [Finset.sum_apply, ← hpoly x, fejerSinSinSum_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ sub_div _ _ _

private lemma sum_Icc_neg_one_pow' (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k) = if Even n then 0 else -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hp : (-1 : ℝ) ^ (m + m + 1) = -1 := by rw [← two_mul, pow_add, pow_mul]; norm_num
      simp [show Even (m + m) from ⟨m, rfl⟩, show ¬Even (m + m + 1) by simp [← two_mul], hp]
    · have hp : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; norm_num
      simp [show ¬Even (2 * m + 1) by simp, show Even (2 * m + 1 + 1) from ⟨m + 1, by ring⟩, hp]

private lemma sum_Icc_alt_one (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1)) = if Even n then 0 else 1 := by
  have heq : (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1)) = -∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
    rw [Nat.add_sub_cancel, pow_succ]; ring
  rw [heq, sum_Icc_neg_one_pow']; split_ifs <;> ring

private lemma sum_Icc_alt_sq (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (k : ℝ) ^ 2) =
      -(-1 : ℝ) ^ n * n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, Nat.add_sub_cancel, pow_succ]
    push_cast; ring

private lemma sum_Icc_alt_pow_four (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (k : ℝ) ^ 4) =
      -(-1 : ℝ) ^ n * n * (n + 1) * ((n : ℝ) ^ 2 + n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, Nat.add_sub_cancel, pow_succ]
    push_cast; ring

/-- Fifth-order Taylor expansion of `fejerSinSinSum n` at $x = \pi$ with $O((\pi - x)^7)$
remainder. -/
theorem isBigO_fejerSinSinSum_sub_nhds_pi (n : ℕ) :
    (fun x : ℝ ↦ fejerSinSinSum n x -
      ((if Even n then 0 else π - x) + (-1 : ℝ) ^ n * n * (n + 1) *
        ((1 / 6 : ℝ) * (π - x) ^ 3 - (1 / 20 : ℝ) * ((n : ℝ) ^ 2 + n - 1) * (π - x) ^ 5)))
      =O[𝓝 π] (fun x : ℝ ↦ (π - x) ^ 7) := by
  have hpoly (x : ℝ) :
      (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) *
          ((k * (π - x)) - (k * (π - x)) ^ 3 / 3 + (k * (π - x)) ^ 5 / 10) / (k : ℝ)) =
        (if Even n then 0 else π - x) + (-1 : ℝ) ^ n * n * (n + 1) *
          ((1 / 6 : ℝ) * (π - x) ^ 3 - (1 / 20 : ℝ) * ((n : ℝ) ^ 2 + n - 1) * (π - x) ^ 5) := by
    rw [sum_Icc_weighted_poly (fun k ↦ (-1 : ℝ) ^ (k - 1)) n (π - x), sum_Icc_alt_one,
      sum_Icc_alt_sq, sum_Icc_alt_pow_four]; split_ifs <;> ring
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      (fun x : ℝ ↦ (sin (sin (k * x)) - (-1 : ℝ) ^ (k - 1) *
          ((k * (π - x)) - (k * (π - x)) ^ 3 / 3 + (k * (π - x)) ^ 5 / 10)) / k)
        =O[𝓝 π] (fun x : ℝ ↦ (π - x) ^ 7) :=
    ((isBigO_sin_sin_mul_sub_nhds_pi (Finset.mem_Icc.mp hk).1).const_mul_left (k : ℝ)⁻¹).congr'
      (Eventually.of_forall fun x ↦ by ring) EventuallyEq.rfl
  refine (Asymptotics.IsBigO.sum (s := Finset.Icc 1 n) hterm).congr'
    (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [Finset.sum_apply, ← hpoly x, fejerSinSinSum_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ sub_div _ _ _

/-! ### Complex Jacobi–Anger trigonometric series -/

private lemma hasSum_jacobiAnger_complex (z θ : ℂ) :
    HasSum (fun n : ℤ ↦ Complex.besselJ n z * Complex.exp (Complex.I * n * θ))
      (Complex.exp (Complex.I * z * Complex.sin θ)) := by
  have h := Complex.hasSum_besselJ_mul_zpow z (Complex.exp_ne_zero (Complex.I * θ))
  have hexp : z / 2 * (Complex.exp (Complex.I * θ) - (Complex.exp (Complex.I * θ))⁻¹) =
      Complex.I * z * Complex.sin θ := by
    rw [← Complex.exp_neg, Complex.sin, show -θ * Complex.I = -(Complex.I * θ) by ring,
      show θ * Complex.I = Complex.I * θ by ring]
    linear_combination z * (Complex.exp (Complex.I * θ) -
      Complex.exp (-(Complex.I * θ))) / 2 * Complex.I_sq
  rw [hexp] at h
  exact h.congr_fun fun n ↦ by rw [← Complex.exp_int_mul]; congr 2; ring

private lemma exp_sub_exp_mul_neg_I_div_two (w : ℂ) :
    (Complex.exp (Complex.I * w) - Complex.exp (-(Complex.I * w))) * (-Complex.I / 2) =
      Complex.sin w := by
  rw [Complex.sin, show -w * Complex.I = -(Complex.I * w) by ring,
    show w * Complex.I = Complex.I * w by ring]; ring

private lemma exp_add_exp_div_two (w : ℂ) :
    (Complex.exp (Complex.I * w) + Complex.exp (-(Complex.I * w))) / 2 = Complex.cos w := by
  rw [Complex.cos, show w * Complex.I = Complex.I * w by ring,
    show -w * Complex.I = -(Complex.I * w) by ring]

private lemma sin_add_nat_mul_pi_complex (w : ℂ) (r : ℕ) :
    Complex.sin (w + r * π) = (-1 : ℂ) ^ r * Complex.sin w := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_add_one,
      show w + ((r : ℂ) + 1) * π = (w + r * π) + π by ring,
      Complex.sin_add_pi, ih, pow_succ]; ring

private lemma cos_add_nat_mul_pi_complex (w : ℂ) (r : ℕ) :
    Complex.cos (w + r * π) = (-1 : ℂ) ^ r * Complex.cos w := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_add_one,
      show w + ((r : ℂ) + 1) * π = (w + r * π) + π by ring,
      Complex.cos_add_pi, ih, pow_succ]; ring

private lemma hasSum_odd_index {f : ℕ → ℂ} {s : ℂ} (hf : HasSum f s)
    (heven : ∀ r : ℕ, f (2 * r) = 0) : HasSum (fun r : ℕ ↦ f (2 * r + 1)) s := by
  have hinj : Function.Injective (fun r : ℕ ↦ 2 * r + 1) :=
    fun (a b : ℕ) (hab : 2 * a + 1 = 2 * b + 1) ↦ by omega
  refine (hinj.hasSum_iff fun n hn ↦ ?_).mpr hf
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · simpa [two_mul] using heven r
  · exact absurd ⟨r, rfl⟩ hn

/-- Complex Jacobi–Anger expansion $\sin(z \sin \theta) = 2 \sum_{r=0}^\infty J_{2r+1}(z)
\sin((2r + 1) \theta)$ for all $z, \theta \in \mathbb{C}$. -/
theorem hasSum_besselJ_odd_sin_complex (z θ : ℂ) :
    HasSum (fun r : ℕ ↦ 2 * Complex.besselJ (2 * r + 1) z * Complex.sin ((2 * r + 1) * θ))
      (Complex.sin (z * Complex.sin θ)) := by
  have hdiff := ((hasSum_jacobiAnger_complex z θ).sub
    (hasSum_jacobiAnger_complex z (-θ))).mul_right (-Complex.I / 2)
  rw [Complex.sin_neg, mul_neg, show Complex.I * z * Complex.sin θ =
      Complex.I * (z * Complex.sin θ) by ring, exp_sub_exp_mul_neg_I_div_two] at hdiff
  have hint : HasSum (fun n : ℤ ↦ Complex.besselJ n z * Complex.sin (n * θ))
      (Complex.sin (z * Complex.sin θ)) :=
    hdiff.congr_fun fun n ↦ by
      rw [show Complex.I * (n : ℂ) * -θ = -(Complex.I * (n * θ)) by ring,
        show Complex.I * (n : ℂ) * θ = Complex.I * (n * θ) by ring, ← mul_sub, mul_assoc,
        exp_sub_exp_mul_neg_I_div_two]
  have hfold := hint.nat_add_neg
  simp only [Int.cast_zero, zero_mul, Complex.sin_zero, mul_zero, add_zero] at hfold
  have hfold' : HasSum
      (fun n : ℕ ↦ (1 - (-1 : ℂ) ^ n) * Complex.besselJ n z * Complex.sin (n * θ))
      (Complex.sin (z * Complex.sin θ)) := hfold.congr_fun fun n ↦ by
    rw [Int.cast_neg, Complex.besselJ_neg_int (n : ℤ) z, zpow_natCast, Int.cast_natCast, neg_mul,
      Complex.sin_neg]
    ring
  refine (hasSum_odd_index hfold' fun r ↦ by rw [pow_mul]; norm_num).congr_fun fun r ↦ ?_
  have ho : (-1 : ℂ) ^ (2 * r + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  rw [ho]; push_cast; ring

/-- Complex Jacobi–Anger expansion $\sin(z \cos \theta) = 2 \sum_{r=0}^\infty (-1)^r J_{2r+1}(z)
\cos((2r + 1) \theta)$ for all $z, \theta \in \mathbb{C}$. -/
theorem hasSum_besselJ_odd_cos_complex (z θ : ℂ) :
    HasSum (fun r : ℕ ↦
        2 * (-1 : ℂ) ^ r * Complex.besselJ (2 * r + 1) z * Complex.cos ((2 * r + 1) * θ))
      (Complex.sin (z * Complex.cos θ)) := by
  have h := hasSum_besselJ_odd_sin_complex z (π / 2 - θ)
  rw [Complex.sin_pi_div_two_sub] at h
  refine h.congr_fun fun r ↦ ?_
  rw [show (2 * (r : ℂ) + 1) * ((π : ℂ) / 2 - θ) =
      ((π : ℂ) / 2 - (2 * r + 1) * θ) + r * π by ring,
    sin_add_nat_mul_pi_complex, Complex.sin_pi_div_two_sub]; ring

/-- Complex Jacobi–Anger expansion $\cos(z \cos \theta) - J_0(z) =
2 \sum_{r=0}^\infty (-1)^{r+1} J_{2(r+1)}(z) \cos(2(r + 1) \theta)$ ($z, \theta \in \mathbb{C}$). -/
theorem hasSum_besselJ_even_cos_complex (z θ : ℂ) :
    HasSum (fun r : ℕ ↦
        2 * (-1 : ℂ) ^ (r + 1) * Complex.besselJ (2 * (r + 1)) z *
          Complex.cos (2 * (r + 1) * θ))
      (Complex.cos (z * Complex.cos θ) - Complex.besselJ 0 z) := by
  let ψ : ℂ := π / 2 - θ
  have hsum := ((hasSum_jacobiAnger_complex z ψ).add
    (hasSum_jacobiAnger_complex z (-ψ))).div_const 2
  rw [Complex.sin_neg, mul_neg, show Complex.sin ψ = Complex.cos θ from
      Complex.sin_pi_div_two_sub θ,
    show Complex.I * z * Complex.cos θ = Complex.I * (z * Complex.cos θ) by ring,
    exp_add_exp_div_two] at hsum
  have hint : HasSum (fun n : ℤ ↦ Complex.besselJ n z * Complex.cos (n * ψ))
      (Complex.cos (z * Complex.cos θ)) :=
    hsum.congr_fun fun n ↦ by
      rw [show Complex.I * (n : ℂ) * -ψ = -(Complex.I * (n * ψ)) by ring,
        show Complex.I * (n : ℂ) * ψ = Complex.I * (n * ψ) by ring, ← mul_add, mul_div_assoc,
        exp_add_exp_div_two]
  have hfold := hint.nat_add_neg
  simp only [Int.cast_zero, zero_mul, Complex.cos_zero, mul_one] at hfold
  have hfold' : HasSum
      (fun n : ℕ ↦ (1 + (-1 : ℂ) ^ n) * Complex.besselJ n z * Complex.cos (n * ψ))
      (Complex.cos (z * Complex.cos θ) + Complex.besselJ 0 z) := hfold.congr_fun fun n ↦ by
    rw [Int.cast_neg, Complex.besselJ_neg_int (n : ℤ) z, zpow_natCast, Int.cast_natCast, neg_mul,
      Complex.cos_neg]
    ring
  have hshift := (hasSum_nat_add_iff' 1).mpr hfold'
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, zero_mul, Complex.cos_zero,
    mul_one] at hshift
  rw [show Complex.cos (z * Complex.cos θ) + Complex.besselJ 0 z - (1 + 1) * Complex.besselJ 0 z =
    Complex.cos (z * Complex.cos θ) - Complex.besselJ 0 z by ring] at hshift
  refine (hasSum_odd_index hshift fun r ↦ by
    rw [pow_add, pow_mul]; norm_num).congr_fun fun r ↦ ?_
  have he : (-1 : ℂ) ^ (2 * r + 1 + 1) = 1 := by
    rw [show 2 * r + 1 + 1 = 2 * (r + 1) by ring, pow_mul]; norm_num
  have hcos : Complex.cos (((2 * r + 1 + 1 : ℕ) : ℂ) * ψ) =
      (-1 : ℂ) ^ (r + 1) * Complex.cos (2 * ((r : ℂ) + 1) * θ) := by
    dsimp [ψ]
    rw [show ((2 * r + 1 + 1 : ℕ) : ℂ) * ((π : ℂ) / 2 - θ) =
        -(2 * ((r : ℂ) + 1) * θ) + ((r + 1 : ℕ) : ℂ) * π by push_cast; ring,
      cos_add_nat_mul_pi_complex, Complex.cos_neg]
  rw [he, hcos, show ((2 * r + 1 + 1 : ℕ) : ℂ) = 2 * ((r : ℂ) + 1) by push_cast; ring]; ring

/-! ### Real Jacobi–Anger series and Bessel expansions of Fejér-type sums -/

private lemma complex_besselJ_natCast (m : ℕ) (z : ℝ) :
    Complex.besselJ (m : ℂ) (z : ℂ) = (besselJ m z : ℂ) := by
  simpa using (ofReal_besselJ_intCast (m : ℤ) z).symm

/-- Real Jacobi–Anger sine expansion
$\sin(z \sin \theta) = 2 \sum_{r=0}^\infty J_{2r+1}(z) \sin((2r + 1) \theta)$. -/
theorem hasSum_besselJ_odd_sin (z θ : ℝ) :
    HasSum (fun r : ℕ ↦ 2 * besselJ (2 * r + 1) z * sin ((2 * r + 1) * θ)) (sin (z * sin θ)) := by
  have hc := Complex.hasSum_re (hasSum_besselJ_odd_sin_complex (z : ℂ) (θ : ℂ))
  rw [← Complex.ofReal_sin, ← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_re] at hc
  refine hc.congr_fun fun r ↦ ?_
  have hJ := complex_besselJ_natCast (2 * r + 1) z; push_cast at hJ
  rw [show 2 * Complex.besselJ (2 * (r : ℂ) + 1) (z : ℂ) * Complex.sin ((2 * (r : ℂ) + 1) * θ) =
    ((2 * besselJ (2 * r + 1) z * sin ((2 * r + 1) * θ) : ℝ) : ℂ) by rw [hJ]; push_cast; rfl,
    Complex.ofReal_re]

/-- Real Jacobi–Anger cosine expansion
$\sin(z \cos \theta) = 2 \sum_{r=0}^\infty (-1)^r J_{2r+1}(z) \cos((2r + 1) \theta)$. -/
theorem hasSum_besselJ_odd_cos (z θ : ℝ) :
    HasSum (fun r : ℕ ↦ 2 * (-1 : ℝ) ^ r * besselJ (2 * r + 1) z * cos ((2 * r + 1) * θ))
      (sin (z * cos θ)) := by
  have hc := Complex.hasSum_re (hasSum_besselJ_odd_cos_complex (z : ℂ) (θ : ℂ))
  rw [← Complex.ofReal_cos, ← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_re] at hc
  refine hc.congr_fun fun r ↦ ?_
  have hJ := complex_besselJ_natCast (2 * r + 1) z; push_cast at hJ
  rw [show 2 * (-1 : ℂ) ^ r * Complex.besselJ (2 * (r : ℂ) + 1) z *
      Complex.cos ((2 * (r : ℂ) + 1) * θ) =
    ((2 * (-1 : ℝ) ^ r * besselJ (2 * r + 1) z * cos ((2 * r + 1) * θ) : ℝ) : ℂ)
      by rw [hJ]; push_cast; rfl, Complex.ofReal_re]

/-- Even-order real Jacobi–Anger cosine expansion $\cos(z \cos \theta) - J_0(z) =
2 \sum_{r=0}^\infty (-1)^{r+1} J_{2(r+1)}(z) \cos(2(r + 1) \theta)$. -/
theorem hasSum_besselJ_even_cos (z θ : ℝ) :
    HasSum (fun r : ℕ ↦ 2 * (-1 : ℝ) ^ (r + 1) * besselJ (2 * (r + 1)) z * cos (2 * (r + 1) * θ))
      (cos (z * cos θ) - besselJ 0 z) := by
  have hc := Complex.hasSum_re (hasSum_besselJ_even_cos_complex (z : ℂ) (θ : ℂ))
  have hJ0 : Complex.besselJ 0 (z : ℂ) = (besselJ 0 z : ℂ) := by
    simpa using complex_besselJ_natCast 0 z
  rw [hJ0, ← Complex.ofReal_cos, ← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sub,
    Complex.ofReal_re] at hc
  refine hc.congr_fun fun r ↦ ?_
  have hJ := complex_besselJ_natCast (2 * (r + 1)) z; push_cast at hJ
  rw [show 2 * (-1 : ℂ) ^ (r + 1) * Complex.besselJ (2 * ((r : ℂ) + 1)) z *
      Complex.cos (2 * ((r : ℂ) + 1) * θ) =
    ((2 * (-1 : ℝ) ^ (r + 1) * besselJ (2 * (r + 1)) z * cos (2 * (r + 1) * θ) : ℝ) : ℂ)
      by rw [hJ]; push_cast; rfl, Complex.ofReal_re]

/-- Bessel series $S_n^{(3)}(x) = 2 \sum_{r=0}^\infty (-1)^r J_{2r+1}(1) c_n((2r + 1) x)$. -/
theorem hasSum_fejerSinCosSum_besselJ (n : ℕ) (x : ℝ) :
    HasSum (fun r : ℕ ↦
      2 * (-1 : ℝ) ^ r * besselJ (2 * r + 1) 1 * fejerCosineSum n ((2 * r + 1) * x))
      (fejerSinCosSum n x) := by
  rw [fejerSinCosSum_def]
  refine (hasSum_sum fun k _ ↦ by
    simpa [one_mul] using (hasSum_besselJ_odd_cos 1 (k * x)).div_const (k : ℝ)).congr_fun fun r ↦ ?_
  rw [fejerCosineSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show (k : ℝ) * ((2 * (r : ℝ) + 1) * x) = (2 * r + 1) * (k * x) by ring, mul_div_assoc]

/-- Bessel series $S_n^{(4)}(x) = 2 \sum_{r=0}^\infty J_{2r+1}(1) s_n((2r + 1) x)$. -/
theorem hasSum_fejerSinSinSum_besselJ (n : ℕ) (x : ℝ) :
    HasSum (fun r : ℕ ↦ 2 * besselJ (2 * r + 1) 1 * fejerSineSum n ((2 * r + 1) * x))
      (fejerSinSinSum n x) := by
  rw [fejerSinSinSum_def]
  refine (hasSum_sum fun k _ ↦ by
    simpa [one_mul] using (hasSum_besselJ_odd_sin 1 (k * x)).div_const (k : ℝ)).congr_fun fun r ↦ ?_
  rw [fejerSineSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show (k : ℝ) * ((2 * (r : ℝ) + 1) * x) = (2 * r + 1) * (k * x) by ring, mul_div_assoc]

/-- Bessel series $S_n^{(1)}(x) - J_0(1) H_n =
2 \sum_{r=0}^\infty (-1)^{r+1} J_{2(r+1)}(1) c_n(2(r + 1) x)$. -/
theorem hasSum_fejerCosCosSum_besselJ (n : ℕ) (x : ℝ) :
    HasSum (fun r : ℕ ↦
      2 * (-1 : ℝ) ^ (r + 1) * besselJ (2 * (r + 1)) 1 * fejerCosineSum n (2 * (r + 1) * x))
      (fejerCosCosSum n x - besselJ 0 1 * (harmonic n : ℝ)) := by
  have hhar : (∑ k ∈ Finset.Icc 1 n, besselJ 0 1 / (k : ℝ)) = besselJ 0 1 * (harmonic n : ℝ) := by
    have h0 := fejerCosineSum_apply_zero n
    rw [fejerCosineSum_def] at h0
    have h1 : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) = (harmonic n : ℝ) := by
      simpa using h0
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hrhs : (∑ k ∈ Finset.Icc 1 n, (cos (cos (k * x)) - besselJ 0 1) / (k : ℝ)) =
      fejerCosCosSum n x - besselJ 0 1 * (harmonic n : ℝ) := by
    simp_rw [sub_div]
    rw [Finset.sum_sub_distrib, fejerCosCosSum_def, hhar]
  rw [← hrhs]
  refine (hasSum_sum fun k _ ↦ by
    simpa [one_mul] using (hasSum_besselJ_even_cos 1 (k * x)).div_const (k : ℝ)).congr_fun
      fun r ↦ ?_
  rw [fejerCosineSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show (k : ℝ) * (2 * ((r : ℝ) + 1) * x) = 2 * (r + 1) * (k * x) by ring, mul_div_assoc]

end Papers.arxiv_2012_01423

end
