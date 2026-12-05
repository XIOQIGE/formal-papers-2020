module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideto Nakashima, Piotr Graczyk, "Analysis
   on Lambert-Tsallis functions", arXiv:2011.06199 (v1), https://arxiv.org/abs/2011.06199. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06199.AuxPolarSignB
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Derivative Identities and Sign/Root Tables of $b'(\theta)$

Explicit derivative formulas for $b'(\theta)$ and $B'(\theta)$, parameter equivalences for
$G(\kappa)$, and the complete sign and root tables of $b'(\theta)$ on
$I_0 = (0, \min(\pi, \pi/\kappa))$ for Hideto Nakashima and Piotr Graczyk, *Analysis on
Lambert-Tsallis functions* (`arXiv:2011.06199v1`), formalized under standard Lean axioms.

## Main declarations

* `deriv_polarB_half`, `deriv_polarB_one`, `hasDerivAt_funcB`, `deriv_funcB_of_ell_ne_zero`,
  `deriv_funcB_of_ell_eq_zero`, `funcG_gt_threshold`: derivative formulas for $b(\theta)$ and
  $B(\theta)$ (equations (14), (17), (18)) and threshold identity
  $1/\kappa + J_\kappa(G(\kappa)) = 0$.
* `lemma_table_b_prime_conditions_lt_half`, `lemma_table_b_prime_half`,
  `lemma_table_b_prime_conditions_lt_one`, `lemma_table_b_prime_conditions_gt_one`: Appendix
  Lemma 6.2.
* `lemma_func_b_prime_neg`, `lemma_func_b_prime_pos`, `lemma_func_b_prime_pos_neg`,
  `lemma_func_b_prime_neg_pos`: Lemma 1.9.
* `lemma_func_b_prime_gt_one_interval_counterexample`,
  `lemma_func_b_prime_lt_one_typo_counterexample`: witnesses for the two statement typos in
  Lemma 1.9.

## Source correspondence

* Section 1.3 (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 752–968): equations (14), (17),
  (18), and Lemma 1.9.
* Appendix Section 6.1 (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 2662–2772): Lemma 6.2.

## Formalization notes

* Lemma 1.9(1) (lines 858–860 of `arXiv:2011.06199v1`): when $\kappa > 1$ and $a > G(\kappa)$,
  the right sub-interval of $I_0$ on which $b'(\theta) < 0$ is $(\varphi_*, \pi/\kappa)$ (matching
  Appendix Lemma 6.2, line 2746), not $(\varphi_*, \pi)$, and the $a \le G(\kappa)$ clause on
  line 860 omits `< 0` (`lemma_func_b_prime_gt_one_interval_counterexample`,
  `lemma_func_b_prime_pos_neg`, `lemma_func_b_prime_neg`).
* Lemma 1.9(2) (line 864 of `arXiv:2011.06199v1`): the second clause repeats $a < G(\kappa)$
  (duplicating line 862) instead of $a \ge G(\kappa)$ (matching Appendix Lemma 6.2, line 2732)
  (`lemma_func_b_prime_lt_one_typo_counterexample`, `lemma_func_b_prime_pos`).
-/

@[expose] public section

namespace Papers.arxiv_2011_06199

open Filter Set
open scoped Topology

private lemma sin_pos_of_mem_I0 {k θ : ℝ} (hk : 0 < k)
    (hθ : θ ∈ Ioo 0 (min Real.pi (Real.pi / k))) : 0 < Real.sin θ ∧ 0 < Real.sin (k * θ) :=
  ⟨Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩, Real.sin_pos_of_mem_Ioo
    ⟨mul_pos hk hθ.1, mul_comm θ k ▸ (lt_div_iff₀ hk).mp (hθ.2.trans_le (min_le_right _ _))⟩⟩

private lemma unique_zero_of_signs {f : ℝ → ℝ} {R φ : ℝ} (s : ℝ) (hφ : φ ∈ Ioo 0 R) (h0 : f φ = 0)
    (hp : ∀ θ ∈ Ioo 0 φ, 0 < s * f θ) (hn : ∀ θ ∈ Ioo φ R, s * f θ < 0) :
    ∃! θ, θ ∈ Ioo 0 R ∧ f θ = 0 := ⟨φ, ⟨hφ, h0⟩, fun θ ⟨hθ, hz⟩ ↦ le_antisymm
  (not_lt.mp fun h ↦ (hn θ ⟨h, hθ.2⟩).ne (by simp [hz]))
  (not_lt.mp fun h ↦ (hp θ ⟨hθ.1, h⟩).ne' (by simp [hz]))⟩

/-! ### Auxiliary Derivatives for $b'(\theta)$ and $B(\theta)$ -/

/-- At $\kappa = 1/2$, $b'(\theta) = 2(a - 1)\sin\theta$ on $(0, \pi)$. -/
theorem deriv_polarB_half {a θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    deriv (polarB (1 / 2) a) θ = 2 * (a - 1) * Real.sin θ := by
  have hs : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩).ne'
  rw [deriv_polarB (by rwa [show (1 / 2 : ℝ) * θ = θ / 2 by ring]), funcB_def, funcH_def,
    show (2 * (1 / 2 : ℝ) + 1) * θ = 2 * θ by ring, show 2 * (1 / 2 : ℝ) + 1 = 2 by ring,
    show (1 / 2 : ℝ) * θ = θ / 2 by ring, Real.sin_two_mul,
    show Real.cos θ = Real.cos (2 * (θ / 2)) from congrArg Real.cos (by ring), Real.cos_two_mul']
  field_simp [hs]; linear_combination 2 * Real.sin θ * Real.cos_sq_add_sin_sq (θ / 2)

/-- At $\kappa = 1$, $b'(\theta) = 2(a - 1)\sin\theta$ on $(0, \pi)$. -/
theorem deriv_polarB_one (a : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    deriv (polarB 1 a) θ = 2 * (a - 1) * Real.sin θ := by
  have hev : polarB 1 a =ᶠ[𝓝 θ] fun t ↦ 2 * (1 - a) * Real.cos t := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with _ ht using polarB_one ht
  rw [hev.deriv_eq, ((Real.hasDerivAt_cos θ).const_mul (2 * (1 - a))).deriv]; ring

private lemma continuous_signed_funcB (s k a : ℝ) : Continuous (fun θ ↦ s * funcB k a θ) := by
  rw [show (fun θ ↦ s * funcB k a θ) = fun θ ↦ s * ((Real.sin ((2 * k + 1) * θ) -
    (2 * k + 1) * Real.sin θ) + 4 * a * Real.sin θ * Real.sin (k * θ) ^ 2) from
    funext fun θ ↦ by rw [funcB_def, funcH_def]]; fun_prop

private lemma hasDerivAt_funcB_raw (k a θ : ℝ) :
    HasDerivAt (funcB k a) (2 * (2 * a - 2 * k - 1) * Real.cos θ * Real.sin (k * θ) ^ 2 +
      2 * ellParam k a * Real.sin θ * Real.sin (k * θ) * Real.cos (k * θ)) θ := by
  rw [show funcB k a = fun t ↦ funcH (2 * k + 1) t + (4 * a * Real.sin t) *
    (Real.sin (k * t) * Real.sin (k * t)) from funext fun t ↦ by rw [funcB_def, sq, mul_assoc]]
  have hs : HasDerivAt (fun t ↦ Real.sin (k * t)) (Real.cos (k * θ) * k) θ :=
    (Real.hasDerivAt_sin (k * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul k)
  refine ((hasDerivAt_funcH (2 * k + 1) θ).add
    (((Real.hasDerivAt_sin θ).const_mul (4 * a)).mul (hs.mul hs))).congr_deriv ?_
  rw [Pi.mul_apply, show (2 * k + 1) * θ = θ + 2 * (k * θ) by ring, Real.cos_add,
    Real.cos_two_mul', Real.sin_two_mul, ellParam_def]
  linear_combination (2 * k + 1) * Real.cos θ * Real.cos_sq_add_sin_sq (k * θ)

/-- Factored `HasDerivAt` for $B(\theta)$ away from poles when $\ell(\kappa, a) \neq 0$. -/
theorem hasDerivAt_funcB {k a θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin (k * θ) ≠ 0)
    (hell : ellParam k a ≠ 0) : HasDerivAt (funcB k a)
      (2 * ellParam k a * Real.cos θ * Real.sin (k * θ) ^ 2 * (funcF k θ + funcJ k a)) θ :=
  (hasDerivAt_funcB_raw k a θ).congr_deriv (by
    rw [funcF_def, Real.tan_eq_sin_div_cos, funcJ_def,
      show 4 * k * a - 2 * k - 1 = ellParam k a by rw [ellParam_def]; ring]
    field_simp [hcos, hsin, hell]; ring)

/-- Explicit value of `deriv (funcB k a) θ` away from poles when $\ell(\kappa, a) \neq 0$. -/
theorem deriv_funcB_of_ell_ne_zero {k a θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin (k * θ) ≠ 0) (hell : ellParam k a ≠ 0) : deriv (funcB k a) θ =
      2 * ellParam k a * Real.cos θ * Real.sin (k * θ) ^ 2 * (funcF k θ + funcJ k a) :=
  (hasDerivAt_funcB hcos hsin hell).deriv

/-- Degenerate formula for $B'(\theta)$ when $\kappa \neq 0$ and $\ell(\kappa, a) = 0$. -/
theorem deriv_funcB_of_ell_eq_zero {k a : ℝ} (hk : k ≠ 0) (hell : ellParam k a = 0) (θ : ℝ) :
    deriv (funcB k a) θ = (1 - 4 * k ^ 2) / k * Real.cos θ * Real.sin (k * θ) ^ 2 := by
  rw [(hasDerivAt_funcB_raw k a θ).deriv, hell, mul_zero, zero_mul, zero_mul, zero_mul, add_zero,
    show 2 * (2 * a - 2 * k - 1) = (1 - 4 * k ^ 2) / k by
      rw [ellParam_def] at hell; field_simp [hk]; linarith]

private lemma ellParam_funcG {k : ℝ} (hk : k ≠ 0) :
    ellParam k (funcG k) = (4 * k ^ 2 - 1) / 3 := by
  rw [ellParam_def, funcG_def]; field_simp [mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) hk]; ring

/-- Threshold identity $1/\kappa + J_\kappa(G(\kappa)) = 0$ for $\kappa > 0$, $\kappa \neq 1/2$. -/
theorem funcG_gt_threshold {k : ℝ} (hk : 0 < k) (hk2 : k ≠ 1 / 2) :
    1 / k + funcJ k (funcG k) = 0 := by
  have hell : ellParam k (funcG k) ≠ 0 := by
    rw [ellParam_funcG hk.ne']; exact div_ne_zero (fun h ↦ hk2 (by nlinarith)) (by norm_num)
  rw [inv_add_funcJ_eq hk.ne' hell, sub_self, mul_zero, zero_div]

/-! ### Parameter Equivalences and Sign/Root Tables of $b'(\theta)$ on $I_0$ -/

private lemma ellParam_sub_funcG {k : ℝ} (hk : k ≠ 0) (a : ℝ) :
    ellParam k a - (4 * k ^ 2 - 1) / 3 = 4 * k * (a - funcG k) := by
  rw [← ellParam_funcG hk, ellParam_def, ellParam_def]; ring

private lemma ellParam_mul_inv_add_funcJ {k a : ℝ} (hk : k ≠ 0) (hell : ellParam k a ≠ 0) :
    ellParam k a * (1 / k + funcJ k a) = 6 * (a - funcG k) := by
  rw [inv_add_funcJ_eq hk hell, mul_div_cancel₀ _ hell]

/-- Parameter equivalences between $a \gtrless G(\kappa)$ and $(\ell, J_\kappa)$ on $(0, 1/2)$. -/
theorem lemma_table_b_prime_conditions_lt_half {k : ℝ} (hk0 : 0 < k) (hk : k < 1 / 2) (a : ℝ) :
    (funcG k < a ↔ 0 ≤ ellParam k a ∨ (ellParam k a < 0 ∧ 1 / k < -funcJ k a)) ∧
      (a ≤ funcG k ↔ ellParam k a < 0 ∧ -funcJ k a ≤ 1 / k) := by
  have hle : a ≤ funcG k ↔ ellParam k a < 0 ∧ -funcJ k a ≤ 1 / k :=
    ⟨fun ha ↦ by
      have hell : ellParam k a < 0 := by nlinarith [ellParam_sub_funcG hk0.ne' a]
      exact ⟨hell, by nlinarith [ellParam_mul_inv_add_funcJ hk0.ne' hell.ne]⟩,
     fun ⟨hell, _⟩ ↦ by nlinarith [ellParam_mul_inv_add_funcJ hk0.ne' hell.ne]⟩
  refine ⟨⟨fun hgt ↦ (le_or_gt 0 (ellParam k a)).elim Or.inl fun hn ↦
    Or.inr ⟨hn, by nlinarith [ellParam_mul_inv_add_funcJ hk0.ne' hn.ne]⟩,
    fun h ↦ lt_of_not_ge fun ha ↦ ?_⟩, hle⟩
  obtain ⟨hell, hj⟩ := hle.mp ha; rcases h with h0 | ⟨_, hj'⟩ <;> linarith

/-- Complete sign trichotomy and $\ell(1/2, a)$ equivalences for $b'(\theta)$ at $\kappa = 1/2$. -/
theorem lemma_table_b_prime_half (a : ℝ) :
    (ellParam (1 / 2) a = 0 ↔ a = 1) ∧ (0 < ellParam (1 / 2) a ↔ 1 < a) ∧
      (ellParam (1 / 2) a < 0 ↔ a < 1) ∧
      (a = 1 → ∀ θ ∈ Ioo 0 Real.pi, deriv (polarB (1 / 2) a) θ = 0) ∧
      (1 < a → ∀ θ ∈ Ioo 0 Real.pi, 0 < deriv (polarB (1 / 2) a) θ) ∧
      (a < 1 → ∀ θ ∈ Ioo 0 Real.pi, deriv (polarB (1 / 2) a) θ < 0) := by
  have hell : ellParam (1 / 2) a = 2 * (a - 1) := by rw [ellParam_def]; ring
  refine ⟨by constructor <;> intro <;> linarith, by constructor <;> intro <;> linarith,
    by constructor <;> intro <;> linarith, fun ha θ hθ ↦ by rw [deriv_polarB_half hθ, ha]; ring,
    fun ha θ hθ ↦ ?_, fun ha θ hθ ↦ ?_⟩
  · rw [deriv_polarB_half hθ]; exact mul_pos (by linarith) (Real.sin_pos_of_mem_Ioo hθ)
  · rw [deriv_polarB_half hθ]; exact mul_neg_of_neg_of_pos (by linarith)
      (Real.sin_pos_of_mem_Ioo hθ)

private lemma conditions_gt_half_aux {k : ℝ} (hk : 1 / 2 < k) (a : ℝ) :
    (funcG k ≤ a ↔ 0 < ellParam k a ∧ -funcJ k a ≤ 1 / k) ∧
      (funcG k < a ↔ 0 < ellParam k a ∧ -funcJ k a < 1 / k) := by
  have hk0 : 0 < k := by linarith
  have hp : funcG k ≤ a → 0 < ellParam k a := fun _ ↦ by
    nlinarith [ellParam_sub_funcG hk0.ne' a, show 0 < 4 * k ^ 2 - 1 by nlinarith]
  exact ⟨⟨fun ha ↦ ⟨hp ha, by nlinarith [ellParam_mul_inv_add_funcJ hk0.ne' (hp ha).ne', hp ha]⟩,
    fun ⟨hell, hj⟩ ↦ by nlinarith [ellParam_mul_inv_add_funcJ hk0.ne' hell.ne']⟩,
   ⟨fun ha ↦ ⟨hp ha.le, by nlinarith [ellParam_mul_inv_add_funcJ hk0.ne' (hp ha.le).ne', hp ha.le]⟩,
    fun ⟨hell, hj⟩ ↦ by nlinarith [ellParam_mul_inv_add_funcJ hk0.ne' hell.ne']⟩⟩

/-- Parameter equivalences between $a \lessgtr G(\kappa)$ and $(\ell, J_\kappa)$ for
$\kappa > 1/2$. -/
theorem lemma_table_b_prime_conditions_lt_one {k : ℝ} (hk1 : 1 / 2 < k) (a : ℝ) :
    (a < funcG k ↔ ellParam k a < 0 ∨ ellParam k a = 0 ∨
        (0 < ellParam k a ∧ 1 / k < -funcJ k a)) ∧
      (funcG k ≤ a ↔ 0 < ellParam k a ∧ -funcJ k a ≤ 1 / k) := by
  obtain ⟨hle, _⟩ := conditions_gt_half_aux hk1 a
  refine ⟨not_le.symm.trans (hle.not.trans ⟨fun h ↦ ?_, fun h ⟨hp, hj⟩ ↦ ?_⟩), hle⟩
  · rcases lt_trichotomy (ellParam k a) 0 with hn | hz | hp
    · exact Or.inl hn
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr ⟨hp, not_le.mp fun hj ↦ h ⟨hp, hj⟩⟩)
  · rcases h with hn | hz | ⟨_, hj'⟩ <;> linarith

/-- Equivalences between $a \gtrless G(\kappa)$ and $(\ell, J_\kappa)$ for $\kappa > 1$. -/
theorem lemma_table_b_prime_conditions_gt_one {k : ℝ} (hk : 1 < k) (a : ℝ) :
    (funcG k < a ↔ 0 < ellParam k a ∧ -funcJ k a < 1 / k) ∧
      (a ≤ funcG k ↔ ellParam k a < 0 ∨ ellParam k a = 0 ∨
        (0 < ellParam k a ∧ 1 / k ≤ -funcJ k a)) := by
  obtain ⟨_, hlt⟩ := conditions_gt_half_aux (k := k) (by linarith) a
  refine ⟨hlt, not_lt.symm.trans (hlt.not.trans ⟨fun h ↦ ?_, fun h ⟨hp, hj⟩ ↦ ?_⟩)⟩
  · rcases lt_trichotomy (ellParam k a) 0 with hn | hz | hp
    · exact Or.inl hn
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr ⟨hp, not_lt.mp fun hj ↦ h ⟨hp, hj⟩⟩)
  · rcases h with hn | hz | ⟨_, hj'⟩ <;> linarith

private def IsUnimodalSigned (s k a R : ℝ) : Prop :=
  ∃ ψ ∈ Ioo 0 R, StrictMonoOn (fun θ ↦ s * funcB k a θ) (Icc 0 ψ) ∧
    StrictMonoOn (fun θ ↦ -s * funcB k a θ) (Icc ψ R)

private lemma mono_signed_funcB {k a u v s : ℝ} (hd : ∀ θ ∈ Ioo u v, 0 < s * deriv (funcB k a) θ) :
    StrictMonoOn (fun θ ↦ s * funcB k a θ) (Icc u v) :=
  strictMonoOn_of_deriv_pos (convex_Icc u v) (continuous_signed_funcB s k a).continuousOn fun θ hθ ↦
    by rw [interior_Icc] at hθ; rw [deriv_const_mul _ (hasDerivAt_funcB_raw k a θ).differentiableAt]
       exact hd θ hθ

private lemma strictMonoOn_signed_funcB {k a u v s : ℝ} (hk : 0 < k) (hu : 0 ≤ u)
    (hv : v ≤ min Real.pi (Real.pi / k)) (hell : ellParam k a ≠ 0)
    (hsign : ∀ θ ∈ Ioo u v, 0 < s * ellParam k a * polarB k ((1 - funcJ k a) / 2) θ) :
    StrictMonoOn (fun θ ↦ s * funcB k a θ) (Icc u v) := mono_signed_funcB fun θ hθ ↦ by
  have hsin := (sin_pos_of_mem_I0 hk ⟨hu.trans_lt hθ.1, hθ.2.trans_le hv⟩).2
  rw [show s * deriv (funcB k a) θ =
      2 * Real.sin (k * θ) ^ 2 * (s * ellParam k a * polarB k ((1 - funcJ k a) / 2) θ) by
    rw [(hasDerivAt_funcB_raw k a θ).deriv, polarB_of_ne_zero (fun h ↦ hsin.ne' (by simp [h])),
      funcJ_def, show 4 * k * a - 2 * k - 1 = ellParam k a by rw [ellParam_def]; ring]
    field_simp [hsin.ne', hell]; ring]
  exact mul_pos (by positivity) (hsign θ hθ)

private lemma unimodal_pos_neg {k a R s : ℝ} {P Q : ℝ → Prop} (hk : 0 < k)
    (hR : R ≤ min Real.pi (Real.pi / k)) (hell : ellParam k a ≠ 0) (hs : 0 < s * ellParam k a)
    (hb : ∃ ψ ∈ Ioo 0 R, P ψ ∧ Q ψ ∧ (∀ θ ∈ Ioo 0 ψ, 0 < polarB k ((1 - funcJ k a) / 2) θ) ∧
      ∀ θ ∈ Ioo ψ R, polarB k ((1 - funcJ k a) / 2) θ < 0) : IsUnimodalSigned s k a R :=
  let ⟨ψ, hψ, _, _, hp, hn⟩ := hb; ⟨ψ, hψ, strictMonoOn_signed_funcB hk le_rfl (hψ.2.le.trans hR)
    hell (fun θ hθ ↦ mul_pos hs (hp θ hθ)), strictMonoOn_signed_funcB hk hψ.1.le hR hell
    fun θ hθ ↦ by nlinarith [mul_neg_of_pos_of_neg hs (hn θ hθ)]⟩

private lemma unimodal_neg_pos {k a R s : ℝ} {P Q : ℝ → Prop} (hk : 0 < k)
    (hR : R ≤ min Real.pi (Real.pi / k)) (hell : ellParam k a ≠ 0) (hs : s * ellParam k a < 0)
    (hb : ∃ ψ ∈ Ioo 0 R, P ψ ∧ Q ψ ∧ (∀ θ ∈ Ioo 0 ψ, polarB k ((1 - funcJ k a) / 2) θ < 0) ∧
      ∀ θ ∈ Ioo ψ R, 0 < polarB k ((1 - funcJ k a) / 2) θ) : IsUnimodalSigned s k a R :=
  let ⟨ψ, hψ, _, _, hn, hp⟩ := hb; ⟨ψ, hψ, strictMonoOn_signed_funcB hk le_rfl (hψ.2.le.trans hR)
    hell (fun θ hθ ↦ mul_pos_of_neg_of_neg hs (hn θ hθ)), strictMonoOn_signed_funcB hk hψ.1.le hR
    hell fun θ hθ ↦ by nlinarith [mul_neg_of_neg_of_pos hs (hp θ hθ)]⟩

private lemma deriv_polarB_sign_of_funcG {k a R s : ℝ} (hk0 : 0 < k) (hk2 : k ≠ 1 / 2)
    (hR : R ≤ min Real.pi (Real.pi / k)) (hsa : 0 ≤ s * (a - funcG k))
    (hpb : ∀ θ ∈ Ioo 0 R, 0 < s * (4 * k ^ 2 - 1) * polarB k ((1 + 1 / k) / 2) θ) :
    ∀ θ ∈ Ioo 0 R, 0 < s * deriv (polarB k a) θ := fun θ hθ ↦ by
  have hBG : 0 < s * funcB k (funcG k) θ := by
    simpa [funcB_def] using strictMonoOn_signed_funcB hk0 le_rfl hR
      (by rw [ellParam_funcG hk0.ne']; exact div_ne_zero (fun h ↦ hk2 (by nlinarith)) (by norm_num))
      (fun t ht ↦ by
        rw [ellParam_funcG hk0.ne', show (1 - funcJ k (funcG k)) / 2 = (1 + 1 / k) / 2 by
          linarith [funcG_gt_threshold hk0 hk2]]; linarith [hpb t ht])
      ⟨le_rfl, (hθ.1.trans hθ.2).le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  obtain ⟨hs1, hs2⟩ := sin_pos_of_mem_I0 hk0 ⟨hθ.1, hθ.2.trans_le hR⟩
  have hnn : 0 ≤ s * funcB k a θ - s * funcB k (funcG k) θ := by
    rw [show s * funcB k a θ - s * funcB k (funcG k) θ =
      4 * (s * (a - funcG k)) * Real.sin θ * Real.sin (k * θ) ^ 2 by
        rw [funcB_def, funcB_def]; ring]
    positivity
  rw [deriv_polarB hs2.ne', mul_div_assoc']; exact div_pos (by linarith) (by positivity)

/-- For $(0 < \kappa < 1/2 \lor \kappa > 1)$ and $a \le G(\kappa)$, $b'(\theta) < 0$ on $I_0$. -/
theorem lemma_func_b_prime_neg {k a : ℝ} (hk : (0 < k ∧ k < 1 / 2) ∨ 1 < k) (ha : a ≤ funcG k) :
    ∀ θ ∈ Ioo 0 (min Real.pi (Real.pi / k)), deriv (polarB k a) θ < 0 := fun θ hθ ↦ by
  have hk0 : 0 < k := by rcases hk with ⟨h, _⟩ | h <;> linarith
  have ha' : 2 * ((1 + 1 / k) / 2) - 1 = 1 / k := by ring
  simpa using deriv_polarB_sign_of_funcG (s := -1) hk0 (by rcases hk with ⟨_, h⟩ | h <;> linarith)
    le_rfl (by linarith) (fun t ht ↦ by
      rcases hk with ⟨_, hlt⟩ | hgt
      · nlinarith [mul_pos (by nlinarith : 0 < -(4 * k ^ 2 - 1)) (lemma_signature_b_le_half_mid
          hk0 hlt.le (ha'.symm ▸ (div_pos zero_lt_one hk0).le) ha'.le t
          ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)]
      · have ht' : t ∈ Ioo 0 (Real.pi / k) := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
        have hb : polarB k ((1 + 1 / k) / 2) t < 0 := (lt_or_ge k 2).elim
          (fun h2 ↦ lemma_signature_b_gt_one_mid hgt h2 ha'.ge (ha'.trans_lt
            (((div_lt_one hk0).mpr hgt).trans (one_lt_funcF_funcFCritPt hgt h2))) t ht')
          fun h2 ↦ lemma_signature_b_two_le_ge h2 ha'.ge t ht'
        nlinarith [mul_pos_of_neg_of_neg (by nlinarith : -(4 * k ^ 2 - 1) < 0) hb]) θ hθ

/-- For $1/2 < \kappa < 1$ and $a \ge G(\kappa)$, $b'(\theta) > 0$ on $(0, \pi)$. -/
theorem lemma_func_b_prime_pos {k a : ℝ} (hk1 : 1 / 2 < k) (hk2 : k < 1) (ha : funcG k ≤ a) :
    ∀ θ ∈ Ioo 0 Real.pi, 0 < deriv (polarB k a) θ := fun θ hθ ↦ by
  have hk0 : 0 < k := by linarith
  have ha' : 2 * ((1 + 1 / k) / 2) - 1 = 1 / k := by ring
  simpa using deriv_polarB_sign_of_funcG (s := 1) hk0 (by linarith)
    (le_min le_rfl ((le_div_iff₀ hk0).mpr (by nlinarith [Real.pi_pos]))) (by linarith)
    (fun t ht ↦ mul_pos (by nlinarith) (lemma_signature_b_lt_one_above_crit hk1 hk2
      ((funcF_funcFCritPt_pos_and_lt_one hk1 hk2).2.trans
        (((one_lt_div hk0).mpr hk2).trans_eq ha'.symm)) ha'.le t ht)) θ hθ

private lemma unique_zero_of_unimodal_signed {k a R s : ℝ} (hk : 0 < k)
    (hR : R = min Real.pi (Real.pi / k)) (hgR : s * funcB k a R < 0)
    (hunim : IsUnimodalSigned s k a R) :
    (∃! φ, φ ∈ Ioo 0 R ∧ deriv (polarB k a) φ = 0) ∧
      ∃ φ ∈ Ioo 0 R, deriv (polarB k a) φ = 0 ∧ (∀ θ ∈ Ioo 0 φ, 0 < s * deriv (polarB k a) θ) ∧
        ∀ θ ∈ Ioo φ R, s * deriv (polarB k a) θ < 0 := by
  obtain ⟨ψ, hψ, hm, ha⟩ := hunim
  have hg0 : s * funcB k a 0 = 0 := by simp [funcB_def]
  obtain ⟨φ, hφs, hφ0⟩ := intermediate_value_Ioo' hψ.2.le
    ((continuous_signed_funcB s k a).continuousOn.mono (Icc_subset_Icc_left hψ.1.le))
    ⟨hgR, hg0 ▸ hm ⟨le_rfl, hψ.1.le⟩ ⟨hψ.1.le, le_rfl⟩ hψ.1⟩
  have hφ : φ ∈ Ioo 0 R := ⟨hψ.1.trans hφs.1, hφs.2⟩
  have hB0 : funcB k a φ = 0 := (mul_eq_zero.mp hφ0).resolve_left fun hs0 ↦ by simp [hs0] at hgR
  have hdp {t θ} (hθ : θ ∈ Ioo 0 R) (ht : 0 < t * funcB k a θ) : 0 < t * deriv (polarB k a) θ := by
    have hs2 := (sin_pos_of_mem_I0 hk (hR ▸ hθ)).2
    rw [deriv_polarB hs2.ne', mul_div_assoc']; exact div_pos ht (by positivity)
  have hd0 : deriv (polarB k a) φ = 0 := by
    rw [deriv_polarB (sin_pos_of_mem_I0 hk (hR ▸ hφ)).2.ne', hB0, zero_div]
  have hp : ∀ θ ∈ Ioo 0 φ, 0 < s * deriv (polarB k a) θ := fun θ hθ ↦
    hdp ⟨hθ.1, hθ.2.trans hφ.2⟩ ((le_or_gt θ ψ).elim
      (fun hle ↦ hg0 ▸ hm ⟨le_rfl, hψ.1.le⟩ ⟨hθ.1.le, hle⟩ hθ.1) fun hgt ↦ by
        have := ha ⟨hgt.le, (hθ.2.trans hφs.2).le⟩ ⟨hφs.1.le, hφs.2.le⟩ hθ.2
        dsimp only at this; linarith)
  have hn : ∀ θ ∈ Ioo φ R, s * deriv (polarB k a) θ < 0 := fun θ hθ ↦ by
    have := hdp (t := -s) ⟨hφ.1.trans hθ.1, hθ.2⟩ (by
      have := ha ⟨hφs.1.le, hφs.2.le⟩ ⟨(hφs.1.trans hθ.1).le, hθ.2.le⟩ hθ.1
      dsimp only at this ⊢; linarith)
    linarith
  exact ⟨unique_zero_of_signs s hφ hd0 hp hn, φ, hφ, hd0, hp, hn⟩

private lemma funcB_ell_zero_unimodal {k a s : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hell0 : ellParam k a = 0) (hs : 0 < s * (1 - 4 * k ^ 2)) : IsUnimodalSigned s k a Real.pi :=
  ⟨Real.pi / 2, ⟨Real.pi_div_two_pos, by linarith [Real.pi_pos]⟩,
    mono_signed_funcB fun θ hθ ↦ by
      have hs_k := Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 hθ.1, by nlinarith [hθ.2, Real.pi_pos]⟩
      rw [deriv_funcB_of_ell_eq_zero hk0.ne' hell0, show s * ((1 - 4 * k ^ 2) / k * Real.cos θ *
        Real.sin (k * θ) ^ 2) = s * (1 - 4 * k ^ 2) / k * Real.cos θ * Real.sin (k * θ) ^ 2 by ring]
      exact mul_pos (mul_pos (div_pos hs hk0)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)) (sq_pos_of_pos hs_k),
    mono_signed_funcB fun θ hθ ↦ by
      have hs_k := Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 (Real.pi_div_two_pos.trans hθ.1),
        (mul_lt_mul_of_pos_left hθ.2 hk0).trans (by nlinarith [Real.pi_pos])⟩
      rw [deriv_funcB_of_ell_eq_zero hk0.ne' hell0, show -s * ((1 - 4 * k ^ 2) / k * Real.cos θ *
        Real.sin (k * θ) ^ 2) =
          s * (1 - 4 * k ^ 2) / k * (-Real.cos θ) * Real.sin (k * θ) ^ 2 by ring]
      exact mul_pos (mul_pos (div_pos hs hk0) (neg_pos.mpr
        (Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2, Real.pi_pos]))))
        (sq_pos_of_pos hs_k)⟩

private lemma funcB_pi_eq (k a : ℝ) : funcB k a Real.pi = -Real.sin (2 * k * Real.pi) := by
  rw [funcB_def, funcH_def, Real.sin_pi, mul_zero, mul_zero, zero_mul, add_zero, sub_zero,
    show (2 * k + 1) * Real.pi = 2 * k * Real.pi + Real.pi by ring, Real.sin_add_pi]

private lemma neg_funcJ_neg_of_ell {k a : ℝ} (hk0 : 0 < k) (h : (2 * k - 1) * ellParam k a < 0) :
    -funcJ k a < 0 := by
  have hp : 0 < (2 * a - 2 * k - 1) * ellParam k a := by
    nlinarith [sq_nonneg (ellParam k a), show 2 * k * (2 * a - 2 * k - 1) * ellParam k a =
      ellParam k a ^ 2 - (2 * k - 1) * ellParam k a * (2 * k + 1) by rw [ellParam_def]; ring]
  rw [funcJ_def, show 4 * k * a - 2 * k - 1 = ellParam k a by rw [ellParam_def]; ring, neg_lt_zero]
  exact (le_or_gt (ellParam k a) 0).elim (fun hle ↦ div_pos_of_neg_of_neg (by nlinarith)
    (hle.lt_of_ne (by intro h0; simp [h0] at hp))) fun hgt ↦ div_pos (by nlinarith) hgt

/-- Unique zero $\varphi_* \in I_0$ (`+ 0 -`) of $b'$ for $(0 < \kappa < 1/2 \lor \kappa > 1)$ and
$a > G(\kappa)$. -/
theorem lemma_func_b_prime_pos_neg {k a : ℝ} (hk : (0 < k ∧ k < 1 / 2) ∨ 1 < k)
    (ha : funcG k < a) :
    (∃! φ, φ ∈ Ioo 0 (min Real.pi (Real.pi / k)) ∧ deriv (polarB k a) φ = 0) ∧
      ∃ φ ∈ Ioo 0 (min Real.pi (Real.pi / k)), deriv (polarB k a) φ = 0 ∧
        (∀ θ ∈ Ioo 0 φ, 0 < deriv (polarB k a) θ) ∧
        ∀ θ ∈ Ioo φ (min Real.pi (Real.pi / k)), deriv (polarB k a) θ < 0 := by
  have hk0 : 0 < k := by rcases hk with ⟨h, _⟩ | h <;> linarith
  have hunim : 1 * funcB k a (min Real.pi (Real.pi / k)) < 0 ∧
      IsUnimodalSigned 1 k a (min Real.pi (Real.pi / k)) := by
    rcases hk with ⟨_, hk_half⟩ | hk_gt1
    · have hpi_le : Real.pi ≤ Real.pi / k := (le_div_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
      rw [min_eq_left hpi_le]
      refine ⟨by rw [one_mul, funcB_pi_eq, neg_lt_zero]; exact
        Real.sin_pos_of_mem_Ioo ⟨by positivity, by nlinarith [Real.pi_pos]⟩, ?_⟩
      rcases ((lemma_table_b_prime_conditions_lt_half hk0 hk_half a).1.mp ha) with h0 | ⟨hn, hj⟩
      · rcases eq_or_lt_of_le h0 with hell0 | hp_ell
        · exact funcB_ell_zero_unimodal hk0 (by linarith) hell0.symm (by nlinarith)
        · have hj_neg := neg_funcJ_neg_of_ell hk0 (mul_neg_of_neg_of_pos (by linarith) hp_ell)
          exact unimodal_pos_neg hk0 (le_min le_rfl hpi_le) hp_ell.ne' (by linarith)
            (lemma_signature_b_le_half_lt hk0 hk_half.le (a := (1 - funcJ k a) / 2) (by linarith)).2
      · exact unimodal_neg_pos hk0 (le_min le_rfl hpi_le) hn.ne (by linarith)
          (lemma_signature_b_le_half_gt hk0 hk_half.le (a := (1 - funcJ k a) / 2) (by linarith)).2
    · have hpi : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
      rw [min_eq_right hpi.le]
      have hB_end : 1 * funcB k a (Real.pi / k) < 0 := by
        rw [one_mul, funcB_def, funcH_def, mul_div_cancel₀ _ hk0.ne', Real.sin_pi,
          show (2 * k + 1) * (Real.pi / k) = Real.pi / k + 2 * Real.pi by
            field_simp [hk0.ne']; ring, Real.sin_add_two_pi]
        nlinarith [Real.sin_pos_of_mem_Ioo ⟨div_pos Real.pi_pos hk0, hpi⟩]
      obtain ⟨hell_pos, hj_lt⟩ := (lemma_table_b_prime_conditions_gt_one hk_gt1 a).1.mp ha
      exact ⟨hB_end, unimodal_pos_neg hk0 (le_min hpi.le le_rfl) hell_pos.ne' (by linarith)
        (lemma_signature_b_gt_one_lt_any hk_gt1 (a := (1 - funcJ k a) / 2) (by linarith)).2⟩
  simpa using unique_zero_of_unimodal_signed hk0 rfl hunim.1 hunim.2

/-- Unique zero $\varphi_* \in (0, \pi)$ (`- 0 +`) of $b'$ for $1/2 < \kappa < 1, a < G(\kappa)$. -/
theorem lemma_func_b_prime_neg_pos {k a : ℝ} (hk1 : 1 / 2 < k) (hk2 : k < 1) (ha : a < funcG k) :
    (∃! φ, φ ∈ Ioo 0 Real.pi ∧ deriv (polarB k a) φ = 0) ∧
      ∃ φ ∈ Ioo 0 Real.pi, deriv (polarB k a) φ = 0 ∧
        (∀ θ ∈ Ioo 0 φ, deriv (polarB k a) θ < 0) ∧
        ∀ θ ∈ Ioo φ Real.pi, 0 < deriv (polarB k a) θ := by
  have hk0 : 0 < k := by linarith
  have hpi_le : Real.pi ≤ Real.pi / k := (le_div_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  have hB_pi : (-1 : ℝ) * funcB k a Real.pi < 0 := by
    rw [neg_one_mul, funcB_pi_eq, neg_neg, ← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hunim : IsUnimodalSigned (-1) k a Real.pi := by
    rcases ((lemma_table_b_prime_conditions_lt_one hk1 a).1.mp ha) with hn | hz | ⟨hp, hj⟩
    · have hj_neg := neg_funcJ_neg_of_ell hk0 (mul_neg_of_pos_of_neg (by linarith) hn)
      exact unimodal_pos_neg hk0 (le_min le_rfl hpi_le) hn.ne (by linarith)
        (lemma_signature_b_lt_one_le_zero hk1 hk2 (a := (1 - funcJ k a) / 2) (by linarith)).2
    · exact funcB_ell_zero_unimodal hk0 hk2 hz (by nlinarith)
    · exact unimodal_neg_pos hk0 (le_min le_rfl hpi_le) hp.ne' (by linarith)
        (lemma_signature_b_lt_one_gt hk1 hk2 (a := (1 - funcJ k a) / 2) (by linarith)).2
  simpa using unique_zero_of_unimodal_signed hk0 (min_eq_left hpi_le).symm hB_pi hunim

/-- Counterexample at $\kappa = 2, a = 2 > G(2)$: $b'(3\pi/4) > 0$ on $(\varphi_*, \pi)$. -/
theorem lemma_func_b_prime_gt_one_interval_counterexample :
    (1 : ℝ) < 2 ∧ funcG 2 < 2 ∧ 0 < deriv (polarB 2 2) (3 * Real.pi / 4) ∧
      ∀ φ ∈ Ioo 0 (min Real.pi (Real.pi / 2)), deriv (polarB 2 2) φ = 0 →
        3 * Real.pi / 4 ∈ Ioo φ Real.pi ∧ ¬ deriv (polarB 2 2) (3 * Real.pi / 4) < 0 := by
  have hs_k : Real.sin (2 * (3 * Real.pi / 4)) = -1 := by
    rw [show 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hd_pos : 0 < deriv (polarB 2 2) (3 * Real.pi / 4) := by
    rw [deriv_polarB (by rw [hs_k]; norm_num), funcB_def, funcH_def, hs_k,
      show (2 * (2 : ℝ) + 1) * (3 * Real.pi / 4) = (-(Real.pi / 4) + 2 * Real.pi) + 2 * Real.pi
        by ring, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_neg,
      show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub]
    linarith [Real.sin_pos_of_mem_Ioo (x := Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩]
  exact ⟨by norm_num, by norm_num [funcG_def], hd_pos, fun φ hφ _ ↦
    ⟨⟨by linarith [hφ.2.trans_le (min_le_right _ _), Real.pi_pos], by linarith [Real.pi_pos]⟩,
      hd_pos.not_gt⟩⟩

/-- Counterexample at $\kappa = 3/4, a = 0 < G(3/4)$: $b'(\theta) < 0$ at some $\theta \in I_0$. -/
theorem lemma_func_b_prime_lt_one_typo_counterexample :
    (1 / 2 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧ (0 : ℝ) < funcG (3 / 4) ∧
      ∃ θ ∈ Ioo 0 Real.pi, deriv (polarB (3 / 4) 0) θ < 0 := by
  have hG : (0 : ℝ) < funcG (3 / 4) := by norm_num [funcG_def]
  obtain ⟨_, φ, hφ, _, hn, _⟩ :=
    lemma_func_b_prime_neg_pos (k := 3 / 4) (a := 0) (by norm_num) (by norm_num) hG
  exact ⟨by norm_num, by norm_num, hG, φ / 2, ⟨by linarith [hφ.1], by linarith [hφ.1, hφ.2]⟩,
    hn (φ / 2) ⟨by linarith [hφ.1], by linarith [hφ.1]⟩⟩

end Papers.arxiv_2011_06199
