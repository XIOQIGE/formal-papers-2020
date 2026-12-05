module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Chinot, Matthias Löffler, Sara van
   de Geer, "On the robustness of minimum norm interpolators and regularized empirical risk
   minimizers", arXiv:2012.00807, https://arxiv.org/abs/2012.00807, DOI:
   https://doi.org/10.1214/22-aos2190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2012_00807.GroupLassoDefs
public import Papers.arxiv_2012_00807.GroupLassoNoise

import Papers.arxiv_2012_00807.DualityAndLowerBound
import Papers.arxiv_2012_00807.GaussianMoments
import Papers.arxiv_2012_00807.GeneralTheory

/-!
# Group Sparse Linear Model with the Group Lasso Norm (Theorems 3.3 and 3.4)

Formalizes Theorems 3.3 and 3.4 of Chinot, Löffler, and van de Geer (`arXiv:2012.00807`) under
standard Lean axioms:

- Non-asymptotic Euclidean estimation error bounds for minimum group Lasso norm interpolators
  (`groupLasso_interpolator_error_bound`, Theorem 3.3), both without sparsity and in the `s`-group
  sparse regime.
- Non-asymptotic Euclidean estimation error bounds for regularized group Lasso empirical risk
  minimizers (`groupLasso_rerm_error_bound`, Theorem 3.4), both without sparsity and in the
  `s`-group sparse regime.

## Main declarations

- `Papers.arxiv_2012_00807.groupLasso_interpolator_error_bound`
- `Papers.arxiv_2012_00807.groupLasso_rerm_error_bound`

## Source correspondence

Corresponds to `L1Interpolation.tex` (`arXiv:2012.00807`):
- Section 3.2 (`lines 516–546`): `groupLasso_interpolator_error_bound`,
  `groupLasso_rerm_error_bound`.
- Section 5.5 (`lines 977–1058`): assembly of Theorems 3.3 and 3.4 from the general theory
  (Theorems 2.1 and 2.2), Lemma 5.4, and subdifferential bounds `Δ` and `Δ̄`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2012_00807

/-! ### 1. Deterministic and Probability Helpers for Theorems 3.3 and 3.4 -/
section GroupLassoHelpers

private lemma linearIndependent_of_dualNorm_inf_pos {n p : ℕ}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {X : Fin n → EuclideanSpace ℝ (Fin p)}
    {m : ℝ} (hm : 0 < m)
    (hinf : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → m ≤ dualNorm N (∑ i : Fin n, v i • X i)) :
    LinearIndependent ℝ X := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 c
  by_contra hci
  have hv0 : v ≠ 0 := fun h ↦ hci (congrFun (congrArg WithLp.ofLp h) i)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  have hu_sum : ∑ k : Fin n, u k • X k = 0 := by
    calc ∑ k : Fin n, u k • X k
        = ∑ k : Fin n, (‖v‖⁻¹ * c k) • X k := rfl
      _ = ‖v‖⁻¹ • ∑ k : Fin n, c k • X k := by
          simp_rw [mul_smul, ← Finset.smul_sum]
      _ = 0 := by rw [hc, smul_zero]
  have hge := hinf u hu_norm
  rw [hu_sum, dualNorm_zero] at hge
  linarith

private lemma exists_noiseInterpolator_of_linearIndependent {n p : ℕ}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN_cont : Continuous N)
    (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin p), c * ‖x‖ ≤ N x)
    {X : Fin n → EuclideanSpace ℝ (Fin p)} (hX : LinearIndependent ℝ X) (ξ : Fin n → ℝ) :
    ∃ νHat : EuclideanSpace ℝ (Fin p), IsNoiseInterpolator N X ξ νHat := by
  let A : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun h ↦ WithLp.toLp 2 fun i ↦ ⟪X i, h⟫_ℝ
      map_add' := fun h₁ h₂ ↦ by ext i; simp [inner_add_right]
      map_smul' := fun c h ↦ by ext i; simp [real_inner_smul_right] }
  have hA_surj : Function.Surjective A := by
    have hrange : LinearMap.range A = ⊤ := by
      by_contra hne
      have : (LinearMap.range A).HasOrthogonalProjection := inferInstance
      obtain ⟨y, hy_notMem⟩ := SetLike.exists_notMem_of_ne_top (LinearMap.range A) hne
      obtain ⟨w, hw_mem, hyw_orth⟩ :=
        Submodule.HasOrthogonalProjection.exists_orthogonal (K := LinearMap.range A) y
      let v := y - w
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr fun heq ↦ hy_notMem (heq ▸ hw_mem)
      have hv_orth : ∀ h : EuclideanSpace ℝ (Fin p), ⟪A h, v⟫_ℝ = 0 := fun h ↦
        (Submodule.mem_orthogonal _ v).mp hyw_orth (A h) ⟨h, rfl⟩
      have hv_zero : ∀ h : EuclideanSpace ℝ (Fin p), ⟪∑ i, v i • X i, h⟫_ℝ = 0 := by
        intro h
        have hinner : ⟪A h, v⟫_ℝ = 0 := hv_orth h
        have hsum : ⟪A h, v⟫_ℝ = ∑ i, v i * ⟪X i, h⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, A]
        rw [sum_inner]; simp_rw [real_inner_smul_left]; linarith
      have hlin : ∑ i, v i • X i = 0 := inner_self_eq_zero.mp (hv_zero _)
      apply hv_ne; ext i
      exact Fintype.linearIndependent_iff.mp hX v hlin i
    intro y
    have hy : y ∈ LinearMap.range A := by rw [hrange]; trivial
    exact hy
  obtain ⟨h₀, hh₀⟩ := hA_surj (WithLp.toLp 2 ξ)
  have hh₀_interp : ∀ i : Fin n, ⟪X i, h₀⟫_ℝ = ξ i := fun i ↦
    congrFun (congrArg WithLp.ofLp hh₀) i
  let K : Set (EuclideanSpace ℝ (Fin p)) :=
    {h | (∀ i : Fin n, ⟪X i, h⟫_ℝ = ξ i) ∧ N h ≤ N h₀}
  have hK_ne : K.Nonempty := ⟨h₀, hh₀_interp, le_rfl⟩
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {h : EuclideanSpace ℝ (Fin p) | ∀ i : Fin n, ⟪X i, h⟫_ℝ = ξ i} := by
      have heq : {h : EuclideanSpace ℝ (Fin p) | ∀ i : Fin n, ⟪X i, h⟫_ℝ = ξ i} =
          ⋂ i : Fin n, {h | ⟪X i, h⟫_ℝ = ξ i} := by ext h; simp
      rw [heq]
      exact isClosed_iInter fun i ↦
        isClosed_eq (continuous_const.inner continuous_id) continuous_const
    exact h1.inter (isClosed_le hN_cont continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    obtain ⟨c, hc, hN_coerc⟩ := hcoerc
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨N h₀ / c, fun h hh ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    rw [le_div_iff₀ hc, mul_comm]
    exact (hN_coerc h).trans hh.2
  have hK_cpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨νHat, hν_mem, hν_min⟩ := hK_cpt.exists_isMinOn hK_ne hN_cont.continuousOn
  refine ⟨νHat, (isNoiseInterpolator_iff ..).mpr ((isMinNormInterpolator_iff ..).mpr
    ⟨hν_mem.1, fun h hh ↦ ?_⟩)⟩
  by_cases hle : N h ≤ N h₀
  · exact hν_min ⟨hh, hle⟩
  · push Not at hle
    exact (hν_min ⟨hh₀_interp, le_rfl⟩).trans hle.le

private lemma log_two_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 := Real.log_le_sub_one_of_pos (x := (1 / 2 : ℝ)) (by norm_num)
  rw [one_div, Real.log_inv] at h1
  linarith

private lemma p_ge_96_mul_n_of_cond {n p M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {G : Fin M → Finset (Fin p)} (hG : IsGroupPartition G)
    (hp : 192 * (n : ℝ) * Real.log ((n : ℝ) + groupImbalance hM G) ≤ p) :
    96 * (n : ℝ) ≤ (p : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hW1 : 1 ≤ groupImbalance hM G := one_le_groupImbalance hM hG
  have hlog : (1 : ℝ) / 2 ≤ Real.log ((n : ℝ) + groupImbalance hM G) :=
    log_two_ge_half.trans (Real.log_le_log (by norm_num) (by linarith))
  nlinarith [show (0 : ℝ) ≤ 192 * (n : ℝ) by positivity]

private lemma cond_lemma54_of_cond {n p M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {G : Fin M → Finset (Fin p)} (hG : IsGroupPartition G)
    (hp : 192 * (n : ℝ) * Real.log ((n : ℝ) + groupImbalance hM G) ≤ p) :
    32 * (n : ℝ) * Real.log (6 * Real.sqrt 2 *
      (2 * Real.sqrt n + Real.sqrt (groupImbalance hM G))) ≤ p := by
  set W := groupImbalance hM G
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hW1 : 1 ≤ W := one_le_groupImbalance hM hG
  have hsqrt_n : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  have hsqrt_W : Real.sqrt W ≤ W := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  have h6sqrt2 : 6 * Real.sqrt 2 ≤ 9 := by
    have : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h25 : (18 : ℝ) ≤ ((n : ℝ) + W) ^ 5 := by
    have h2le : (2 : ℝ) ≤ (n : ℝ) + W := by linarith
    calc (18 : ℝ) ≤ 2 ^ 5 := by norm_num
      _ ≤ ((n : ℝ) + W) ^ 5 := pow_le_pow_left₀ (by norm_num) h2le 5
  have hinside : 6 * Real.sqrt 2 * (2 * Real.sqrt n + Real.sqrt W) ≤ ((n : ℝ) + W) ^ 6 := by
    calc 6 * Real.sqrt 2 * (2 * Real.sqrt n + Real.sqrt W)
        ≤ 9 * (2 * (n : ℝ) + 2 * W) := by
          refine mul_le_mul h6sqrt2 (by linarith) (by positivity) (by norm_num)
      _ = 18 * ((n : ℝ) + W) := by ring
      _ ≤ ((n : ℝ) + W) ^ 5 * ((n : ℝ) + W) := by gcongr
      _ = ((n : ℝ) + W) ^ 6 := by ring
  have hpos_l : 0 < 6 * Real.sqrt 2 * (2 * Real.sqrt n + Real.sqrt W) := by positivity
  have hlog_le : Real.log (6 * Real.sqrt 2 * (2 * Real.sqrt n + Real.sqrt W)) ≤
      6 * Real.log ((n : ℝ) + W) := by
    calc Real.log (6 * Real.sqrt 2 * (2 * Real.sqrt n + Real.sqrt W))
        ≤ Real.log (((n : ℝ) + W) ^ 6) := Real.log_le_log hpos_l hinside
      _ = 6 * Real.log ((n : ℝ) + W) := Real.log_pow _ _
  have h32n : 0 ≤ 32 * (n : ℝ) := by positivity
  calc 32 * (n : ℝ) * Real.log (6 * Real.sqrt 2 * (2 * Real.sqrt n + Real.sqrt W))
      ≤ 32 * (n : ℝ) * (6 * Real.log ((n : ℝ) + W)) := mul_le_mul_of_nonneg_left hlog_le h32n
    _ = 192 * (n : ℝ) * Real.log ((n : ℝ) + W) := by ring
    _ ≤ p := hp

private lemma M_one_groupLasso_eq_norm {p : ℕ} {G : Fin 1 → Finset (Fin p)}
    (hG : IsGroupPartition G) :
    (∀ h : EuclideanSpace ℝ (Fin p), groupLassoSeminorm G h = ‖h‖) ∧
      groupMaxSize Nat.one_pos G = p ∧ groupMinSize Nat.one_pos G = p ∧
      groupImbalance Nat.one_pos G = 1 := by
  have hG0 : G 0 = Finset.univ := by
    have hu := hG.biUnion_eq_univ
    rw [Finset.univ_unique, Finset.singleton_biUnion] at hu
    exact hu
  have hmax : groupMaxSize Nat.one_pos G = p := by
    simp [groupMaxSize_def, Finset.univ_unique, hG0]
  have hmin : groupMinSize Nat.one_pos G = p := by
    simp [groupMinSize_def, Finset.univ_unique, hG0]
  have hp_pos : 0 < p := pos_p_of_isGroupPartition Nat.one_pos hG
  have hW : groupImbalance Nat.one_pos G = 1 := by
    rw [groupImbalance_def, hmax, hmin, div_self (Nat.cast_pos.mpr hp_pos).ne']
  have hnorm : ∀ h : EuclideanSpace ℝ (Fin p), groupLassoSeminorm G h = ‖h‖ := by
    intro h
    rw [groupLassoSeminorm_apply, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
      groupBlockNorm_def, hG0, ← Real.sqrt_sq (norm_nonneg h), EuclideanSpace.norm_sq_eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  exact ⟨hnorm, hmax, hmin, hW⟩

private lemma exp_tail_M_one_le {n p : ℕ} (hn : 0 < n) (hp : 96 * (n : ℝ) ≤ (p : ℝ)) :
    Real.exp (-(p : ℝ) / 32) + Real.exp (-(n : ℝ) / 2) ≤
      1 * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h14 : Real.exp (-(n : ℝ) / 4) ≤ 4 / 5 := by
    have hexp : 5 / 4 ≤ Real.exp (1 / 4 : ℝ) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have hle : -(n : ℝ) / 4 ≤ -(1 / 4 : ℝ) := by linarith
    calc Real.exp (-(n : ℝ) / 4) ≤ Real.exp (-(1 / 4 : ℝ)) := Real.exp_le_exp.mpr hle
      _ = (Real.exp (1 / 4 : ℝ))⁻¹ := Real.exp_neg _
      _ ≤ (5 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp
      _ = 4 / 5 := by norm_num
  have h114 : Real.exp (-11 * (n : ℝ) / 4) ≤ 1 / 7 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have h34 : 7 / 4 ≤ Real.exp (3 / 4 : ℝ) := by linarith [Real.add_one_le_exp (3 / 4 : ℝ)]
    have h11 : (7 : ℝ) ≤ Real.exp (11 / 4 : ℝ) := by
      have : Real.exp (11 / 4 : ℝ) = Real.exp 2 * Real.exp (3 / 4 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hle : -11 * (n : ℝ) / 4 ≤ -(11 / 4 : ℝ) := by linarith
    calc Real.exp (-11 * (n : ℝ) / 4) ≤ Real.exp (-(11 / 4 : ℝ)) := Real.exp_le_exp.mpr hle
      _ = (Real.exp (11 / 4 : ℝ))⁻¹ := Real.exp_neg _
      _ ≤ (7 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h11
      _ = 1 / 7 := by norm_num
  have hp3 : Real.exp (-(p : ℝ) / 32) ≤ Real.exp (-3 * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hfac : Real.exp (-3 * (n : ℝ)) + Real.exp (-(n : ℝ) / 2) =
      Real.exp (-(n : ℝ) / 4) * (Real.exp (-11 * (n : ℝ) / 4) + Real.exp (-(n : ℝ) / 4)) := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    congr 1 <;> congr 1 <;> ring
  have h4000 : Real.exp (-(n : ℝ) / 4) ≤ Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  calc Real.exp (-(p : ℝ) / 32) + Real.exp (-(n : ℝ) / 2)
      ≤ Real.exp (-3 * (n : ℝ)) + Real.exp (-(n : ℝ) / 2) := by linarith
    _ = Real.exp (-(n : ℝ) / 4) *
          (Real.exp (-11 * (n : ℝ) / 4) + Real.exp (-(n : ℝ) / 4)) := hfac
    _ ≤ Real.exp (-(n : ℝ) / 4) * (1 / 7 + 4 / 5) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (-(n : ℝ) / 4) * 1 := by
        refine mul_le_mul_of_nonneg_left (by norm_num) (Real.exp_pos _).le
    _ = Real.exp (-(n : ℝ) / 4) := mul_one _
    _ ≤ 1 * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := by rw [one_mul]; exact h4000

private lemma exp_tail_M_ge_two_le {n p M : ℕ} (hn_ge : 2000 ≤ n) (hM_ge : 2 ≤ M)
    (hp : 96 * (n : ℝ) ≤ (p : ℝ)) :
    Real.exp (-((4 / 27 : ℝ) ^ 2 * (n : ℝ) / 8)) +
        Real.exp (-(p : ℝ) / 32) + Real.exp (-(n : ℝ) / 2 + Real.log M) ≤
      (M : ℝ) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := by
  have hn_real : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hhalf : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp1
  have ht1 : Real.exp (-((4 / 27 : ℝ) ^ 2 * (n : ℝ) / 8)) ≤
      (1 / 2) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := by
    have hdiff : -((4 / 27 : ℝ) ^ 2 * (n : ℝ) / 8) ≤
        -(1 : ℝ) + -(1 / 4000 : ℝ) * (n : ℝ) := by nlinarith
    calc Real.exp (-((4 / 27 : ℝ) ^ 2 * (n : ℝ) / 8))
        ≤ Real.exp (-(1 : ℝ) + -(1 / 4000 : ℝ) * (n : ℝ)) := Real.exp_le_exp.mpr hdiff
      _ = Real.exp (-1 : ℝ) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := Real.exp_add _ _
      _ ≤ (1 / 2) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
  have ht2 : Real.exp (-(p : ℝ) / 32) ≤ (1 / 2) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := by
    have hdiff : -(p : ℝ) / 32 ≤ -(1 : ℝ) + -(1 / 4000 : ℝ) * (n : ℝ) := by linarith
    calc Real.exp (-(p : ℝ) / 32)
        ≤ Real.exp (-(1 : ℝ) + -(1 / 4000 : ℝ) * (n : ℝ)) := Real.exp_le_exp.mpr hdiff
      _ = Real.exp (-1 : ℝ) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := Real.exp_add _ _
      _ ≤ (1 / 2) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
  have ht3 : Real.exp (-(n : ℝ) / 2 + Real.log M) ≤
      ((M : ℝ) / 2) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := by
    have heq : Real.exp (-(n : ℝ) / 2 + Real.log M) = (M : ℝ) * Real.exp (-(n : ℝ) / 2) := by
      rw [add_comm, Real.exp_add, Real.exp_log (by linarith)]
    have hdiff : -(n : ℝ) / 2 ≤ -(1 : ℝ) + -(1 / 4000 : ℝ) * (n : ℝ) := by linarith
    have hhalf_n : Real.exp (-(n : ℝ) / 2) ≤ (1 / 2) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := by
      calc Real.exp (-(n : ℝ) / 2)
          ≤ Real.exp (-(1 : ℝ) + -(1 / 4000 : ℝ) * (n : ℝ)) := Real.exp_le_exp.mpr hdiff
        _ = Real.exp (-1 : ℝ) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := Real.exp_add _ _
        _ ≤ (1 / 2) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
    rw [heq]
    calc (M : ℝ) * Real.exp (-(n : ℝ) / 2)
        ≤ (M : ℝ) * ((1 / 2) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hhalf_n (by positivity)
      _ = ((M : ℝ) / 2) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := by ring
  calc Real.exp (-((4 / 27 : ℝ) ^ 2 * (n : ℝ) / 8)) +
        Real.exp (-(p : ℝ) / 32) + Real.exp (-(n : ℝ) / 2 + Real.log M)
      ≤ ((1 / 2) + (1 / 2) + (M : ℝ) / 2) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := by
        linarith
    _ = (1 + (M : ℝ) / 2) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := by ring
    _ ≤ (M : ℝ) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma one_sub_M_exp_le_zero_of_lt {n M : ℕ} (hn_lt : n < 2000) (hM_ge : 2 ≤ M) :
    1 - (M : ℝ) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) ≤ 0 := by
  have hn_real : (n : ℝ) ≤ 2000 := by exact_mod_cast hn_lt.le
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
  have hexp_ge : 1 / 2 ≤ Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := by
    have hlog2 := log_two_ge_half
    have hle : -Real.log 2 ≤ -(1 / 4000 : ℝ) * (n : ℝ) := by linarith
    calc (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      _ ≤ Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) := Real.exp_le_exp.mpr hle
  nlinarith

/-- Joint high-probability event for the group Lasso: simultaneous small-ball quadratic lower bound
and uniform dual-norm lower bound (Lemma 5.4) for `M ≥ 2` and `n ≥ 2000`. -/
private lemma groupLasso_joint_event_prob {n p M : ℕ} (hn_ge : 2000 ≤ n) (hM_ge : 2 ≤ M)
    {G : Fin M → Finset (Fin p)} (hG : IsGroupPartition G)
    (hp_cond : 192 * (n : ℝ) * Real.log ((n : ℝ) + groupImbalance (by omega) G) ≤ (p : ℝ)) :
    let κ : ℝ := 1 / Real.sqrt 3
    let δ : ℝ := (1 - κ ^ 2) ^ 2 / 3
    let γ : ℝ := κ * δ / 32
    let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
    let N := groupLassoSeminorm G
    1 - (M : ℝ) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ)) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real
        ({X : Fin n → EuclideanSpace ℝ (Fin p) |
            ∀ h ∈ smallBallCone N μ (localRadFixedPoint N μ n γ),
              predNormSq μ h ≤
                (8 / (δ * κ ^ 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2)} ∩
          {X : Fin n → EuclideanSpace ℝ (Fin p) |
            ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
              Real.sqrt (groupMinSize (by omega) G : ℝ) / (2 * Real.sqrt 2) ≤
                dualNorm N (∑ i : Fin n, v i • X i)}) := by
  intro κ δ γ μ N
  have hn : 0 < n := by omega
  have hM : 0 < M := by omega
  let P := Measure.pi fun _ : Fin n ↦ μ
  have hκ_mem : κ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.one_le_sqrt.mpr (by norm_num)
  have hκ_pos : 0 < κ := by positivity
  have hδ_eq : δ = 4 / 27 := by
    dsimp [δ, κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hδ_pos : 0 < δ := by rw [hδ_eq]; norm_num
  have hγ_pos : 0 < γ := by positivity
  have hsb : HasSmallBall μ κ δ := hasSmallBall_stdGaussian hκ_mem
  have hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin p), c * ‖x‖ ≤ N x :=
    ⟨1, one_pos, fun x ↦ by rw [one_mul]; exact groupLassoSeminorm_coercive hG x⟩
  have hne := localRadFixedPoint_nonempty_groupLasso hn hM hG hγ_pos
  have hint : ∀ s > 0, Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s)) P :=
    fun s hs ↦ integrable_rademacher_groupLasso hG s hs
  let E1 : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    {X | ∀ h ∈ smallBallCone N μ (localRadFixedPoint N μ n γ),
      predNormSq μ h ≤ (8 / (δ * κ ^ 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2)}
  let E2 : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    {X | ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      Real.sqrt (groupMinSize hM G : ℝ) / (2 * Real.sqrt 2) ≤
        dualNorm N (∑ i : Fin n, v i • X i)}
  have hE1_prob : 1 - Real.exp (-δ ^ 2 * (n : ℝ) / 8) ≤ P.real E1 :=
    smallBall_quadratic_process_lower_bound_sharp hcoerc hn hκ_pos hδ_pos hsb hne hint
  have hE2_prob : 1 - Real.exp (-(p : ℝ) / 32) - Real.exp (-(n : ℝ) / 2 + Real.log M) ≤
      P.real E2 :=
    groupLasso_dual_inf_lower_bound hn hM hG (cond_lemma54_of_cond hn hM hG hp_cond)
  have hE1_meas : MeasurableSet E1 := by
    have heq : E1 = ⋂ h : {h : EuclideanSpace ℝ (Fin p) //
          h ∈ smallBallCone N μ (localRadFixedPoint N μ n γ)},
        {X : Fin n → EuclideanSpace ℝ (Fin p) |
          predNormSq μ h.1 ≤
            (8 / (δ * κ ^ 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h.1⟫_ℝ ^ 2)} := by
      ext X; simp [E1]
    rw [heq]
    refine (isClosed_iInter fun h ↦ isClosed_le continuous_const ?_).measurableSet
    fun_prop
  have hE2_meas : MeasurableSet E2 := by
    have heq : E2 = ⋂ v : {v : EuclideanSpace ℝ (Fin n) // ‖v‖ = 1},
        {X : Fin n → EuclideanSpace ℝ (Fin p) |
          Real.sqrt (groupMinSize hM G : ℝ) / (2 * Real.sqrt 2) ≤
            dualNorm N (∑ i : Fin n, v.1 i • X i)} := by
      ext X; simp [E2]
    rw [heq]
    refine (isClosed_iInter fun v ↦ isClosed_le continuous_const ?_).measurableSet
    exact (continuous_dualNorm_groupLassoSeminorm hM hG).comp (by fun_prop)
  have hfail1 : P.real E1ᶜ ≤ Real.exp (-δ ^ 2 * (n : ℝ) / 8) := by
    rw [probReal_compl_eq_one_sub hE1_meas]; linarith
  have hfail2 : P.real E2ᶜ ≤ Real.exp (-(p : ℝ) / 32) + Real.exp (-(n : ℝ) / 2 + Real.log M) := by
    rw [probReal_compl_eq_one_sub hE2_meas]; linarith
  have hinter : 1 - (P.real E1ᶜ + P.real E2ᶜ) ≤ P.real (E1 ∩ E2) := by
    have hmeas_inter : MeasurableSet (E1 ∩ E2) := hE1_meas.inter hE2_meas
    have h1 := probReal_compl_eq_one_sub (μ := P) hmeas_inter
    rw [Set.compl_inter] at h1
    have h2 := measureReal_union_le (μ := P) E1ᶜ E2ᶜ
    linarith
  have hp96 : 96 * (n : ℝ) ≤ (p : ℝ) := p_ge_96_mul_n_of_cond hn hM hG hp_cond
  have htail := exp_tail_M_ge_two_le hn_ge hM_ge hp96
  have hδ_arg : -δ ^ 2 * (n : ℝ) / 8 = -((4 / 27 : ℝ) ^ 2 * (n : ℝ) / 8) := by
    rw [hδ_eq]; ring
  rw [hδ_arg] at hfail1
  linarith

private lemma rStar_bounds_groupLasso {n p M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {G : Fin M → Finset (Fin p)} (hG : IsGroupPartition G)
    (hp96 : 96 * (n : ℝ) ≤ (p : ℝ)) (hM_cond : Real.log (M : ℝ) ≤ 1 * (groupMinSize hM G : ℝ)) :
    let κ : ℝ := 1 / Real.sqrt 3
    let δ : ℝ := (1 - κ ^ 2) ^ 2 / 3
    let γ : ℝ := κ * δ / 32
    let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
    let N := groupLassoSeminorm G
    localRadFixedPoint N μ n γ ≤
        (216 * Real.sqrt 15) * Real.sqrt ((groupMaxSize hM G : ℝ) / (n : ℝ)) ∧
      1 / Real.sqrt M ≤ localRadFixedPoint N μ n γ := by
  intro κ δ γ μ N
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ_eq : δ = 4 / 27 := by
    dsimp [δ, κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hγ_eq : γ = 1 / (216 * Real.sqrt 3) := by
    dsimp [γ]; rw [hδ_eq]; dsimp [κ]; ring
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  refine ⟨?_, ?_⟩
  · have hlogM : Real.log M ≤ (groupMaxSize hM G : ℝ) := by
      have hd_le : (groupMinSize hM G : ℝ) ≤ (groupMaxSize hM G : ℝ) := by
        exact_mod_cast (groupMinSize_le_card hM G ⟨0, hM⟩).trans
          (card_le_groupMaxSize hM G ⟨0, hM⟩)
      linarith
    have hup := localRadFixedPoint_groupLasso_le hn hM hG hγ_pos hlogM
    have hconst : Real.sqrt 5 / γ = 216 * Real.sqrt 15 := by
      calc Real.sqrt 5 / γ
          = 216 * (Real.sqrt 3 * Real.sqrt 5) := by
            rw [hγ_eq, div_div_eq_mul_div, div_one]; ring
        _ = 216 * Real.sqrt (3 * 5) := by rw [← Real.sqrt_mul (by norm_num)]
        _ = 216 * Real.sqrt 15 := by norm_num
    rwa [hconst] at hup
  · have hp16 : 16 ≤ p := by
      have : (16 : ℝ) ≤ (p : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact_mod_cast this
    have hγp : γ * Real.sqrt n < Real.sqrt ((p : ℝ) / 2) / 2 := by
      have hγ_lt : γ < 1 := by
        rw [hγ_eq, div_lt_one (by positivity)]
        have : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
        linarith
      have hsqrt_n_lt : Real.sqrt n < Real.sqrt ((p : ℝ) / 2) / 2 := by
        have h1 : (4 : ℝ) * (n : ℝ) < (p : ℝ) / 2 := by linarith
        have h2 : Real.sqrt (4 * (n : ℝ)) < Real.sqrt ((p : ℝ) / 2) :=
          Real.sqrt_lt_sqrt (by positivity) h1
        have h3 : Real.sqrt (4 * (n : ℝ)) = 2 * Real.sqrt n := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        linarith
      nlinarith [Real.sqrt_pos.mpr hn_pos]
    exact inv_sqrt_le_localRadFixedPoint_groupLasso hn hM hG hγ_pos hp16 hγp

private lemma max_sq_le_max_sq {a b : ℝ} :
    (max a b) ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_max_right _ _
  · rw [max_eq_left h]; exact le_max_left _ _

private lemma add_sq_le_two_mul_sq {a b : ℝ} :
    (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma noiseInterpolator_bound_of_dualInf {n p M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {G : Fin M → Finset (Fin p)} (hG : IsGroupPartition G)
    {X : Fin n → EuclideanSpace ℝ (Fin p)}
    (hX : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      Real.sqrt (groupMinSize hM G : ℝ) / (2 * Real.sqrt 2) ≤
        dualNorm (groupLassoSeminorm G) (∑ i : Fin n, v i • X i))
    (ξ : Fin n → ℝ) :
    ∃ νHat : EuclideanSpace ℝ (Fin p),
      IsNoiseInterpolator (groupLassoSeminorm G) X ξ νHat ∧
        groupLassoSeminorm G νHat ≤
          2 * Real.sqrt 2 * ‖WithLp.toLp 2 ξ‖ / Real.sqrt (groupMinSize hM G : ℝ) := by
  let N := groupLassoSeminorm G
  let dMin := groupMinSize hM G
  have hdMin_pos : (0 : ℝ) < (dMin : ℝ) := Nat.cast_pos.mpr (groupMinSize_pos hM hG)
  have hm_pos : 0 < Real.sqrt (dMin : ℝ) / (2 * Real.sqrt 2) := by positivity
  have hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin p), c * ‖x‖ ≤ N x :=
    ⟨1, one_pos, fun x ↦ by rw [one_mul]; exact groupLassoSeminorm_coercive hG x⟩
  have hN_cont : Continuous N := continuous_groupLassoSeminorm G
  have hlin := linearIndependent_of_dualNorm_inf_pos hm_pos hX
  obtain ⟨νHat, hνHat⟩ := exists_noiseInterpolator_of_linearIndependent hN_cont hcoerc hlin ξ
  have hν_bdd := (noiseInterpolator_norm_bounds hN_cont hcoerc hlin hνHat).2
  have hinf_ge : Real.sqrt (dMin : ℝ) / (2 * Real.sqrt 2) ≤
      sInf {t : ℝ | ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
        t = dualNorm N (∑ i, v i • X i)} :=
    le_csInf ⟨_, ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp, rfl⟩⟩
      fun _ ⟨v, hv, ht⟩ ↦ ht ▸ hX v hv
  refine ⟨νHat, hνHat, ?_⟩
  have h1 := hν_bdd (lt_of_lt_of_le hm_pos hinf_ge)
  have h2 : ‖WithLp.toLp 2 ξ‖ /
      sInf {t : ℝ | ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
        t = dualNorm N (∑ i, v i • X i)} ≤
      ‖WithLp.toLp 2 ξ‖ / (Real.sqrt (dMin : ℝ) / (2 * Real.sqrt 2)) :=
    div_le_div_of_nonneg_left (norm_nonneg _) hm_pos hinf_ge
  calc N νHat ≤ ‖WithLp.toLp 2 ξ‖ / (Real.sqrt (dMin : ℝ) / (2 * Real.sqrt 2)) := h1.trans h2
    _ = 2 * Real.sqrt 2 * ‖WithLp.toLp 2 ξ‖ / Real.sqrt (dMin : ℝ) := by
        rw [div_div_eq_mul_div]; ring

end GroupLassoHelpers

/-! ### 2. Theorems 3.3 and 3.4 — Group Lasso Interpolator and RERM Error Bounds -/
section GroupLassoTheorems

/-- **Theorem 3.3** (`L1Interpolation.tex`, `Theorem \ref{thm groupLasso}`):
non-asymptotic Euclidean estimation error bounds for minimum group Lasso norm interpolators under
isotropic Gaussian design, both without sparsity and in the `s`-group sparse regime. -/
theorem groupLasso_interpolator_error_bound :
    ∃ C > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ), ∃ c₄ > (0 : ℝ),
      ∀ {n p M : ℕ}, 0 < n → ∀ (hM : 0 < M) (G : Fin M → Finset (Fin p)),
        IsGroupPartition G →
        c₁ * (n : ℝ) * Real.log ((n : ℝ) + groupImbalance hM G) ≤ (p : ℝ) →
        Real.log (M : ℝ) ≤ c₂ * (groupMinSize hM G : ℝ) →
        1 - (M : ℝ) * Real.exp (-c₃ * (n : ℝ)) ≤
          (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p))).real
            {X : Fin n → EuclideanSpace ℝ (Fin p) |
              ∀ (hStar : EuclideanSpace ℝ (Fin p)) (ξ : Fin n → ℝ)
                (hHat : EuclideanSpace ℝ (Fin p)),
                IsMinNormInterpolator (groupLassoSeminorm G) X
                  (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) hHat →
                ‖hHat - hStar‖ ^ 2 ≤ C * (groupImbalance hM G *
                  (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) +
                  groupLassoSeminorm G hStar ^ 2 * (groupMaxSize hM G : ℝ) / (n : ℝ)) ∧
                ∀ {s : ℕ}, IsGroupSparse G s hStar →
                  (s : ℝ) * (groupMaxSize hM G : ℝ) ≤ c₄ * (n : ℝ) →
                  ‖hHat - hStar‖ ^ 2 ≤ C * (groupImbalance hM G *
                    (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)))} := by
  refine ⟨22394880, by norm_num, 192, by norm_num, 1, by norm_num,
    1 / 4000, by norm_num, 1 / 11197440, by norm_num, ?_⟩
  intro n p M hn hM G hG hp_cond hM_cond
  let P := Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p))
  let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
  let N := groupLassoSeminorm G
  let dMin := groupMinSize hM G
  let dMax := groupMaxSize hM G
  let W := groupImbalance hM G
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdMin_pos : (0 : ℝ) < (dMin : ℝ) := Nat.cast_pos.mpr (groupMinSize_pos hM hG)
  have hdMax_pos : (0 : ℝ) < (dMax : ℝ) := Nat.cast_pos.mpr (groupMaxSize_pos hM hG)
  have hW_ge1 : 1 ≤ W := one_le_groupImbalance hM hG
  have hp96 : 96 * (n : ℝ) ≤ (p : ℝ) := p_ge_96_mul_n_of_cond hn hM hG hp_cond
  have hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin p), c * ‖x‖ ≤ N x :=
    ⟨1, one_pos, fun x ↦ by rw [one_mul]; exact groupLassoSeminorm_coercive hG x⟩
  have hN_cont : Continuous N := continuous_groupLassoSeminorm G
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hM) with hM1 | hM2
  · have hM_eq : M = 1 := hM1.symm
    subst hM_eq
    have hlem54 := groupLasso_dual_inf_lower_bound hn hM hG (cond_lemma54_of_cond hn hM hG hp_cond)
    obtain ⟨hN_eq, hdMax_eq, hdMin_eq, hW_eq⟩ := M_one_groupLasso_eq_norm hG
    have hprob_tail := exp_tail_M_one_le hn hp96
    have hsub_ev : {X : Fin n → EuclideanSpace ℝ (Fin p) |
        ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
          Real.sqrt (dMin : ℝ) / (2 * Real.sqrt 2) ≤ dualNorm N (∑ i, v i • X i)} ⊆
        {X : Fin n → EuclideanSpace ℝ (Fin p) |
          ∀ (hStar : EuclideanSpace ℝ (Fin p)) (ξ : Fin n → ℝ)
            (hHat : EuclideanSpace ℝ (Fin p)),
            IsMinNormInterpolator N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) hHat →
            ‖hHat - hStar‖ ^ 2 ≤ 22394880 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) +
              N hStar ^ 2 * (dMax : ℝ) / (n : ℝ)) ∧
            ∀ {s : ℕ}, IsGroupSparse G s hStar →
              (s : ℝ) * (dMax : ℝ) ≤ (1 / 11197440 : ℝ) * (n : ℝ) →
              ‖hHat - hStar‖ ^ 2 ≤ 22394880 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)))} := by
      intro X hX hStar ξ hHat hhHat
      obtain ⟨νHat, hνHat, hν_le_raw⟩ := noiseInterpolator_bound_of_dualInf hn hM hG hX ξ
      have hν_le : N νHat ≤ 2 * Real.sqrt 2 * ‖WithLp.toLp 2 ξ‖ / Real.sqrt (p : ℝ) := by
        rwa [hdMin_eq] at hν_le_raw
      have hνHat' := (isMinNormInterpolator_iff ..).mp ((isNoiseInterpolator_iff ..).mp hνHat)
      have hhHat' := (isMinNormInterpolator_iff ..).mp hhHat
      have hfeas : ∀ i : Fin n, ⟪X i, hStar + νHat⟫_ℝ = ⟪X i, hStar⟫_ℝ + ξ i := fun i ↦ by
        rw [inner_add_right, hνHat'.1 i]
      have hN_hHat : N hHat ≤ N hStar + N νHat :=
        (hhHat'.2 (hStar + νHat) hfeas).trans (map_add_le_add N hStar νHat)
      have hnorm_diff : ‖hHat - hStar‖ ≤ 2 * N hStar + N νHat := by
        rw [← hN_eq (hHat - hStar)]
        calc N (hHat - hStar) ≤ N hHat + N hStar := map_sub_le_add N hHat hStar
          _ ≤ 2 * N hStar + N νHat := by linarith
      have hsq_bound : ‖hHat - hStar‖ ^ 2 ≤ 16 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) +
          N hStar ^ 2 * (dMax : ℝ) / (n : ℝ)) := by
        have hsq1 : ‖hHat - hStar‖ ^ 2 ≤ 8 * N hStar ^ 2 + 2 * (N νHat) ^ 2 := by
          have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm_diff 2
          nlinarith [sq_nonneg (2 * N hStar - N νHat)]
        have hν_sq : (N νHat) ^ 2 ≤ 8 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (p : ℝ)) := by
          have hpow := pow_le_pow_left₀ (apply_nonneg N νHat) hν_le 2
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            Real.sq_sqrt (Nat.cast_nonneg p)] at hpow
          linarith [show (2 ^ 2 * 2 * ‖WithLp.toLp 2 ξ‖ ^ 2 / (p : ℝ)) =
            8 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (p : ℝ)) by ring]
        have hp_ge_n : (n : ℝ) ≤ (p : ℝ) := by linarith
        have hxi_n : ‖WithLp.toLp 2 ξ‖ ^ 2 / (p : ℝ) ≤ W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by
          rw [show W = 1 from hW_eq, one_mul]
          exact div_le_div_of_nonneg_left (sq_nonneg _) hn_pos hp_ge_n
        have hstar_n : N hStar ^ 2 ≤ N hStar ^ 2 * (dMax : ℝ) / (n : ℝ) := by
          rw [show dMax = p from hdMax_eq, le_div_iff₀ hn_pos]
          nlinarith [sq_nonneg (N hStar)]
        have hstar_nonneg : 0 ≤ N hStar ^ 2 * (dMax : ℝ) / (n : ℝ) := by positivity
        linarith only [hsq1, hν_sq, hxi_n, hstar_n, hstar_nonneg]
      refine ⟨?_, ?_⟩
      · have hpos_rhs : 0 ≤ W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) +
            N hStar ^ 2 * (dMax : ℝ) / (n : ℝ) := by positivity
        linarith only [hsq_bound, hpos_rhs]
      · intro s hsp hsd
        have hs0 : s = 0 := by
          by_contra hs_ne
          have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs_ne
          have hdn : (n : ℝ) ≤ (dMax : ℝ) := by rw [show dMax = p from hdMax_eq]; linarith
          nlinarith only [hs1, hdn, hsd, hn_pos]
        subst hs0
        have hstar0 : N hStar = 0 := sparse_zero_groupLassoSeminorm_eq_zero hsp
        rw [hstar0, zero_pow two_ne_zero, zero_mul, zero_div, add_zero] at hsq_bound
        have hpos_xi : 0 ≤ W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by positivity
        linarith only [hsq_bound, hpos_xi]
    have hlog1 : Real.log (1 : ℕ) = 0 := by simp
    rw [hlog1, add_zero] at hlem54
    calc 1 - ((1 : ℕ) : ℝ) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ))
        ≤ 1 - Real.exp (-(p : ℝ) / 32) - Real.exp (-(n : ℝ) / 2) := by linarith [hprob_tail]
      _ ≤ P.real {X | ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
            Real.sqrt (dMin : ℝ) / (2 * Real.sqrt 2) ≤ dualNorm N (∑ i, v i • X i)} := hlem54
      _ ≤ P.real {X | ∀ (hStar : EuclideanSpace ℝ (Fin p)) (ξ : Fin n → ℝ)
            (hHat : EuclideanSpace ℝ (Fin p)),
            IsMinNormInterpolator N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) hHat → _} :=
          measureReal_mono hsub_ev
  · have hM_ge2 : 2 ≤ M := hM2
    by_cases hn_lt : n < 2000
    · exact (one_sub_M_exp_le_zero_of_lt hn_lt hM_ge2).trans measureReal_nonneg
    · push Not at hn_lt
      let κ : ℝ := 1 / Real.sqrt 3
      let δ : ℝ := (1 - κ ^ 2) ^ 2 / 3
      let γ : ℝ := κ * δ / 32
      have hκ_pos : 0 < κ := by positivity
      have hδ_eq : δ = 4 / 27 := by
        dsimp [δ, κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hδ_pos : 0 < δ := by rw [hδ_eq]; norm_num
      obtain ⟨hr_le, hr_lb⟩ := rStar_bounds_groupLasso hn hM hG hp96 hM_cond
      have hjoint := groupLasso_joint_event_prob hn_lt hM_ge2 hG hp_cond
      refine hjoint.trans (measureReal_mono ?_)
      rintro X ⟨hX1, hX2⟩ hStar ξ hHat hhHat
      obtain ⟨νHat, hνHat, hν_le⟩ := noiseInterpolator_bound_of_dualInf hn hM hG hX2 ξ
      have hrν_le : localRadFixedPoint N μ n γ * N νHat ≤
          432 * Real.sqrt 30 * Real.sqrt W * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) := by
        have hW_sqrt : Real.sqrt ((dMax : ℝ) / (n : ℝ)) / Real.sqrt (dMin : ℝ) =
            Real.sqrt W / Real.sqrt (n : ℝ) := by
          dsimp only [W]
          rw [groupImbalance_def, Real.sqrt_div hdMax_pos.le, Real.sqrt_div hdMax_pos.le]; ring
        calc localRadFixedPoint N μ n γ * N νHat
            ≤ ((216 * Real.sqrt 15) * Real.sqrt ((dMax : ℝ) / (n : ℝ))) *
                (2 * Real.sqrt 2 * ‖WithLp.toLp 2 ξ‖ / Real.sqrt (dMin : ℝ)) :=
              mul_le_mul hr_le hν_le (apply_nonneg N νHat) (by positivity)
          _ = 432 * (Real.sqrt 15 * Real.sqrt 2) *
                (Real.sqrt ((dMax : ℝ) / (n : ℝ)) / Real.sqrt (dMin : ℝ)) *
                ‖WithLp.toLp 2 ξ‖ := by ring
          _ = 432 * Real.sqrt 30 * Real.sqrt W * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) := by
              rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 15), hW_sqrt]
              norm_num; ring
      have hrν_sq : (localRadFixedPoint N μ n γ * N νHat) ^ 2 ≤
          5598720 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ))) := by
        have hpow := pow_le_pow_left₀
          (mul_nonneg (localRadFixedPoint_nonneg _ _ _ _) (apply_nonneg _ _)) hrν_le 2
        have hrhs : (432 * Real.sqrt 30 * Real.sqrt W *
              (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 =
            5598720 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ))) := by
          rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 30),
            Real.sq_sqrt (by positivity : 0 ≤ W), Real.sq_sqrt hn_pos.le]
          ring
        linarith only [hpow, hrhs]
      have hsb_const_sq : (Real.sqrt 8 / (κ * Real.sqrt δ)) ^ 2 = 162 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
          Real.sq_sqrt hδ_pos.le, hδ_eq]
        dsimp [κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      have hsb_term_sq : (Real.sqrt 8 / (κ * Real.sqrt δ) *
          (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 ≤
          162 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ))) := by
        rw [mul_pow, hsb_const_sq, div_pow, Real.sq_sqrt hn_pos.le]
        have h1 : ‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) ≤ W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) :=
          le_mul_of_one_le_left (by positivity) hW_ge1
        linarith only [h1]
      have hpos_xi : 0 ≤ W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by positivity
      obtain ⟨hp1, hp2⟩ := minNormInterpolator_error_bound_of_smallBall_event hn hκ_pos hδ_pos
        hcoerc hX1 hStar ξ hHat νHat hhHat hνHat
      refine ⟨?_, ?_⟩
      · rw [predNorm_stdGaussian] at hp1
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hp1 2
        have hmax_sq := max_sq_le_max_sq
          (a := Real.sqrt 8 / (κ * Real.sqrt δ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)))
          (b := localRadFixedPoint N μ n γ * (2 * N hStar + N νHat))
        have hr_star_sq : (2 * (localRadFixedPoint N μ n γ * N hStar)) ^ 2 ≤
            2799360 * (N hStar ^ 2 * (dMax : ℝ) / (n : ℝ)) := by
          have h1 : localRadFixedPoint N μ n γ * N hStar ≤
              216 * Real.sqrt 15 * Real.sqrt ((dMax : ℝ) / (n : ℝ)) * N hStar :=
            mul_le_mul_of_nonneg_right hr_le (apply_nonneg N hStar)
          have hpow2 := pow_le_pow_left₀
            (mul_nonneg zero_le_two (mul_nonneg (localRadFixedPoint_nonneg _ _ _ _)
              (apply_nonneg _ _))) (by linarith only [h1] :
                2 * (localRadFixedPoint N μ n γ * N hStar) ≤
                432 * Real.sqrt 15 * Real.sqrt ((dMax : ℝ) / (n : ℝ)) * N hStar) 2
          have hrhs2 : (432 * Real.sqrt 15 * Real.sqrt ((dMax : ℝ) / (n : ℝ)) * N hStar) ^ 2 =
              2799360 * (N hStar ^ 2 * (dMax : ℝ) / (n : ℝ)) := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15),
              Real.sq_sqrt (by positivity)]
            ring
          linarith only [hpow2, hrhs2]
        have hbranch2 : (localRadFixedPoint N μ n γ * (2 * N hStar + N νHat)) ^ 2 ≤
            2 * (2 * (localRadFixedPoint N μ n γ * N hStar)) ^ 2 +
              2 * (localRadFixedPoint N μ n γ * N νHat) ^ 2 := by
          have heq : localRadFixedPoint N μ n γ * (2 * N hStar + N νHat) =
              2 * (localRadFixedPoint N μ n γ * N hStar) +
                localRadFixedPoint N μ n γ * N νHat := by ring
          rw [heq]
          exact add_sq_le_two_mul_sq
        have hpos_star : 0 ≤ N hStar ^ 2 * (dMax : ℝ) / (n : ℝ) := by positivity
        have hmax_le : max ((Real.sqrt 8 / (κ * Real.sqrt δ) *
              (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2)
              ((localRadFixedPoint N μ n γ * (2 * N hStar + N νHat)) ^ 2) ≤
            22394880 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) +
              N hStar ^ 2 * (dMax : ℝ) / (n : ℝ)) := by
          refine max_le (by linarith only [hsb_term_sq, hpos_xi, hpos_star])
            (by linarith only [hbranch2, hr_star_sq, hrν_sq, hpos_xi, hpos_star])
        exact hpow.trans (hmax_sq.trans hmax_le)
      · intro s hsp hsd
        have h2sr : 2 * Real.sqrt s * localRadFixedPoint N μ n γ ≤ 1 / 2 := by
          have hs_d : Real.sqrt s * Real.sqrt ((dMax : ℝ) / (n : ℝ)) ≤
              Real.sqrt (1 / 11197440 : ℝ) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg s)]
            refine Real.sqrt_le_sqrt ?_
            rw [mul_div_assoc', div_le_iff₀ hn_pos]
            exact hsd
          have hconst_sqrt : 432 * Real.sqrt 15 * Real.sqrt (1 / 11197440 : ℝ) = 1 / 2 := by
            calc 432 * Real.sqrt 15 * Real.sqrt (1 / 11197440 : ℝ)
                = 432 * (Real.sqrt 15 * Real.sqrt (1 / 11197440 : ℝ)) := by ring
              _ = 432 * Real.sqrt ((15 : ℝ) * (1 / 11197440 : ℝ)) := by
                  rw [← Real.sqrt_mul (by norm_num)]
              _ = 432 * Real.sqrt ((1 / 864 : ℝ) ^ 2) := by norm_num
              _ = 1 / 2 := by rw [Real.sqrt_sq (by norm_num)]; norm_num
          calc 2 * Real.sqrt s * localRadFixedPoint N μ n γ
              ≤ 2 * Real.sqrt s * ((216 * Real.sqrt 15) * Real.sqrt ((dMax : ℝ) / (n : ℝ))) :=
                mul_le_mul_of_nonneg_left hr_le (by positivity)
            _ = 432 * Real.sqrt 15 * (Real.sqrt s * Real.sqrt ((dMax : ℝ) / (n : ℝ))) := by ring
            _ ≤ 432 * Real.sqrt 15 * Real.sqrt (1 / 11197440 : ℝ) :=
                mul_le_mul_of_nonneg_left hs_d (by positivity)
            _ = 1 / 2 := hconst_sqrt
        have hsub_low := groupLasso_subdiffLower_ge_half hM hG hr_lb hsp h2sr
        have hsub_ne := normSubdiff_nonempty_of_continuous hN_cont hStar
        have hp2' := hp2 (ζ := 1 / 2) (by norm_num) hsub_ne hsub_low
        rw [predNorm_stdGaussian] at hp2'
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hp2' 2
        have hmax_sq := max_sq_le_max_sq
          (a := Real.sqrt 8 / (κ * Real.sqrt δ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)))
          (b := localRadFixedPoint N μ n γ * N νHat / (1 / 2))
        have hbranch2 : (localRadFixedPoint N μ n γ * N νHat / (1 / 2)) ^ 2 =
            4 * (localRadFixedPoint N μ n γ * N νHat) ^ 2 := by ring
        have hmax_le : max ((Real.sqrt 8 / (κ * Real.sqrt δ) *
              (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2)
              ((localRadFixedPoint N μ n γ * N νHat / (1 / 2)) ^ 2) ≤
            22394880 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ))) := by
          rw [hbranch2]
          refine max_le (by linarith only [hsb_term_sq, hpos_xi])
            (by linarith only [hrν_sq, hpos_xi])
        exact hpow.trans (hmax_sq.trans hmax_le)

/-- **Theorem 3.4** (`L1Interpolation.tex`, `Theorem \ref{Erm groupLasso}`):
non-asymptotic Euclidean estimation error bounds for the regularized group Lasso empirical risk
minimizer (`lam > 0`) under isotropic Gaussian design, both without sparsity and in the `s`-group
sparse regime. -/
theorem groupLasso_rerm_error_bound :
    ∃ C > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ), ∃ c₄ > (0 : ℝ),
      ∀ {n p M : ℕ}, 0 < n → ∀ (hM : 0 < M) (G : Fin M → Finset (Fin p)),
        IsGroupPartition G →
        c₁ * (n : ℝ) * Real.log ((n : ℝ) + groupImbalance hM G) ≤ (p : ℝ) →
        Real.log (M : ℝ) ≤ c₂ * (groupMinSize hM G : ℝ) →
        1 - (M : ℝ) * Real.exp (-c₃ * (n : ℝ)) ≤
          (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p))).real
            {X : Fin n → EuclideanSpace ℝ (Fin p) |
              ∀ (lam : ℝ) (hStar : EuclideanSpace ℝ (Fin p)) (ξ : Fin n → ℝ)
                (hLam : EuclideanSpace ℝ (Fin p)),
                0 < lam →
                IsRERM (groupLassoSeminorm G) X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) lam hLam →
                ‖hLam - hStar‖ ^ 2 ≤ C * (groupImbalance hM G *
                  (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) +
                  groupLassoSeminorm G hStar ^ 2 * (groupMaxSize hM G : ℝ) / (n : ℝ) +
                  lam * groupLassoSeminorm G hStar) ∧
                ∀ {s : ℕ}, IsGroupSparse G s hStar →
                  (s : ℝ) * (groupMaxSize hM G : ℝ) ≤ c₄ * (n : ℝ) →
                  ‖hLam - hStar‖ ^ 2 ≤ C * (groupImbalance hM G *
                    (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) + (s : ℝ) * lam ^ 2)} := by
  refine ⟨22394880, by norm_num, 192, by norm_num, 1, by norm_num,
    1 / 4000, by norm_num, 1 / 11197440, by norm_num, ?_⟩
  intro n p M hn hM G hG hp_cond hM_cond
  let P := Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p))
  let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
  let N := groupLassoSeminorm G
  let dMin := groupMinSize hM G
  let dMax := groupMaxSize hM G
  let W := groupImbalance hM G
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdMin_pos : (0 : ℝ) < (dMin : ℝ) := Nat.cast_pos.mpr (groupMinSize_pos hM hG)
  have hdMax_pos : (0 : ℝ) < (dMax : ℝ) := Nat.cast_pos.mpr (groupMaxSize_pos hM hG)
  have hW_ge1 : 1 ≤ W := one_le_groupImbalance hM hG
  have hp96 : 96 * (n : ℝ) ≤ (p : ℝ) := p_ge_96_mul_n_of_cond hn hM hG hp_cond
  have hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin p), c * ‖x‖ ≤ N x :=
    ⟨1, one_pos, fun x ↦ by rw [one_mul]; exact groupLassoSeminorm_coercive hG x⟩
  have hN_cont : Continuous N := continuous_groupLassoSeminorm G
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hM) with hM1 | hM2
  · have hM_eq : M = 1 := hM1.symm
    subst hM_eq
    have hlem54 := groupLasso_dual_inf_lower_bound hn hM hG (cond_lemma54_of_cond hn hM hG hp_cond)
    obtain ⟨hN_eq, hdMax_eq, hdMin_eq, hW_eq⟩ := M_one_groupLasso_eq_norm hG
    have hprob_tail := exp_tail_M_one_le hn hp96
    have hsub_ev : {X : Fin n → EuclideanSpace ℝ (Fin p) |
        ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
          Real.sqrt (dMin : ℝ) / (2 * Real.sqrt 2) ≤ dualNorm N (∑ i, v i • X i)} ⊆
        {X : Fin n → EuclideanSpace ℝ (Fin p) |
          ∀ (lam : ℝ) (hStar : EuclideanSpace ℝ (Fin p)) (ξ : Fin n → ℝ)
            (hLam : EuclideanSpace ℝ (Fin p)),
            0 < lam →
            IsRERM N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) lam hLam →
            ‖hLam - hStar‖ ^ 2 ≤ 22394880 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) +
              N hStar ^ 2 * (dMax : ℝ) / (n : ℝ) + lam * N hStar) ∧
            ∀ {s : ℕ}, IsGroupSparse G s hStar →
              (s : ℝ) * (dMax : ℝ) ≤ (1 / 11197440 : ℝ) * (n : ℝ) →
              ‖hLam - hStar‖ ^ 2 ≤ 22394880 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) +
                (s : ℝ) * lam ^ 2)} := by
      intro X hX lam hStar ξ hLam hlam hRERM
      obtain ⟨νHat, hνHat, hν_le_raw⟩ := noiseInterpolator_bound_of_dualInf hn hM hG hX ξ
      have hν_le : N νHat ≤ 2 * Real.sqrt 2 * ‖WithLp.toLp 2 ξ‖ / Real.sqrt (p : ℝ) := by
        rwa [hdMin_eq] at hν_le_raw
      have hN_hLam : N hLam ≤ N hStar + N νHat := rerm_norm_le hlam hRERM hνHat
      have hnorm_diff : ‖hLam - hStar‖ ≤ 2 * N hStar + N νHat := by
        rw [← hN_eq (hLam - hStar)]
        calc N (hLam - hStar) ≤ N hLam + N hStar := map_sub_le_add N hLam hStar
          _ ≤ 2 * N hStar + N νHat := by linarith only [hN_hLam]
      have hsq_bound : ‖hLam - hStar‖ ^ 2 ≤ 16 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) +
          N hStar ^ 2 * (dMax : ℝ) / (n : ℝ)) := by
        have hsq1 : ‖hLam - hStar‖ ^ 2 ≤ 8 * N hStar ^ 2 + 2 * (N νHat) ^ 2 := by
          have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm_diff 2
          have hadd : (2 * N hStar + N νHat) ^ 2 ≤ 2 * (2 * N hStar) ^ 2 + 2 * (N νHat) ^ 2 :=
            add_sq_le_two_mul_sq
          linarith only [hpow, hadd]
        have hν_sq : (N νHat) ^ 2 ≤ 8 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (p : ℝ)) := by
          have hpow := pow_le_pow_left₀ (apply_nonneg N νHat) hν_le 2
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            Real.sq_sqrt (Nat.cast_nonneg p)] at hpow
          linarith only [hpow, show (2 ^ 2 * 2 * ‖WithLp.toLp 2 ξ‖ ^ 2 / (p : ℝ)) =
            8 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (p : ℝ)) by ring]
        have hp_ge_n : (n : ℝ) ≤ (p : ℝ) := by linarith only [hp96, hn_pos]
        have hxi_n : ‖WithLp.toLp 2 ξ‖ ^ 2 / (p : ℝ) ≤ W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by
          rw [show W = 1 from hW_eq, one_mul]
          exact div_le_div_of_nonneg_left (sq_nonneg _) hn_pos hp_ge_n
        have hstar_n : N hStar ^ 2 ≤ N hStar ^ 2 * (dMax : ℝ) / (n : ℝ) := by
          rw [show dMax = p from hdMax_eq, le_div_iff₀ hn_pos]
          nlinarith [sq_nonneg (N hStar)]
        have hstar_nonneg : 0 ≤ N hStar ^ 2 * (dMax : ℝ) / (n : ℝ) := by positivity
        linarith only [hsq1, hν_sq, hxi_n, hstar_n, hstar_nonneg]
      refine ⟨?_, ?_⟩
      · have hpos_rhs : 0 ≤ W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) +
            N hStar ^ 2 * (dMax : ℝ) / (n : ℝ) := by positivity
        have hpos_lam : 0 ≤ lam * N hStar := mul_nonneg hlam.le (apply_nonneg N hStar)
        linarith only [hsq_bound, hpos_rhs, hpos_lam]
      · intro s hsp hsd
        have hs0 : s = 0 := by
          by_contra hs_ne
          have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs_ne
          have hdn : (n : ℝ) ≤ (dMax : ℝ) := by rw [show dMax = p from hdMax_eq]; linarith
          nlinarith only [hs1, hdn, hsd, hn_pos]
        subst hs0
        have hstar0 : N hStar = 0 := sparse_zero_groupLassoSeminorm_eq_zero hsp
        rw [hstar0, zero_pow two_ne_zero, zero_mul, zero_div, add_zero] at hsq_bound
        have hpos_xi : 0 ≤ W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by positivity
        simp only [Nat.cast_zero, zero_mul, add_zero]
        linarith only [hsq_bound, hpos_xi]
    have hlog1 : Real.log (1 : ℕ) = 0 := by simp
    rw [hlog1, add_zero] at hlem54
    calc 1 - ((1 : ℕ) : ℝ) * Real.exp (-(1 / 4000 : ℝ) * (n : ℝ))
        ≤ 1 - Real.exp (-(p : ℝ) / 32) - Real.exp (-(n : ℝ) / 2) := by linarith [hprob_tail]
      _ ≤ P.real {X | ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
            Real.sqrt (dMin : ℝ) / (2 * Real.sqrt 2) ≤ dualNorm N (∑ i, v i • X i)} := hlem54
      _ ≤ P.real {X | ∀ (lam : ℝ) (hStar : EuclideanSpace ℝ (Fin p)) (ξ : Fin n → ℝ)
            (hLam : EuclideanSpace ℝ (Fin p)), 0 < lam →
            IsRERM N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) lam hLam → _} :=
          measureReal_mono hsub_ev
  · have hM_ge2 : 2 ≤ M := hM2
    by_cases hn_lt : n < 2000
    · exact (one_sub_M_exp_le_zero_of_lt hn_lt hM_ge2).trans measureReal_nonneg
    · push Not at hn_lt
      let κ : ℝ := 1 / Real.sqrt 3
      let δ : ℝ := (1 - κ ^ 2) ^ 2 / 3
      let γ : ℝ := κ * δ / 32
      have hκ_pos : 0 < κ := by positivity
      have hδ_eq : δ = 4 / 27 := by
        dsimp [δ, κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hδ_pos : 0 < δ := by rw [hδ_eq]; norm_num
      obtain ⟨hr_le, hr_lb⟩ := rStar_bounds_groupLasso hn hM hG hp96 hM_cond
      have hr_pos : 0 < localRadFixedPoint N μ n γ :=
        lt_of_lt_of_le (one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM))) hr_lb
      have hjoint := groupLasso_joint_event_prob hn_lt hM_ge2 hG hp_cond
      refine hjoint.trans (measureReal_mono ?_)
      rintro X ⟨hX1, hX2⟩ lam hStar ξ hLam hlam hRERM
      obtain ⟨νHat, hνHat, hν_le⟩ := noiseInterpolator_bound_of_dualInf hn hM hG hX2 ξ
      have hrν_le : localRadFixedPoint N μ n γ * N νHat ≤
          432 * Real.sqrt 30 * Real.sqrt W * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) := by
        have hW_sqrt : Real.sqrt ((dMax : ℝ) / (n : ℝ)) / Real.sqrt (dMin : ℝ) =
            Real.sqrt W / Real.sqrt (n : ℝ) := by
          dsimp only [W]
          rw [groupImbalance_def, Real.sqrt_div hdMax_pos.le, Real.sqrt_div hdMax_pos.le]; ring
        calc localRadFixedPoint N μ n γ * N νHat
            ≤ ((216 * Real.sqrt 15) * Real.sqrt ((dMax : ℝ) / (n : ℝ))) *
                (2 * Real.sqrt 2 * ‖WithLp.toLp 2 ξ‖ / Real.sqrt (dMin : ℝ)) :=
              mul_le_mul hr_le hν_le (apply_nonneg N νHat) (by positivity)
          _ = 432 * (Real.sqrt 15 * Real.sqrt 2) *
                (Real.sqrt ((dMax : ℝ) / (n : ℝ)) / Real.sqrt (dMin : ℝ)) *
                ‖WithLp.toLp 2 ξ‖ := by ring
          _ = 432 * Real.sqrt 30 * Real.sqrt W * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) := by
              rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 15), hW_sqrt]
              norm_num; ring
      have hrν_sq : (localRadFixedPoint N μ n γ * N νHat) ^ 2 ≤
          5598720 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ))) := by
        have hpow := pow_le_pow_left₀
          (mul_nonneg (localRadFixedPoint_nonneg _ _ _ _) (apply_nonneg _ _)) hrν_le 2
        have hrhs : (432 * Real.sqrt 30 * Real.sqrt W *
              (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 =
            5598720 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ))) := by
          rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 30),
            Real.sq_sqrt (by positivity : 0 ≤ W), Real.sq_sqrt hn_pos.le]
          ring
        linarith only [hpow, hrhs]
      have hδκ_val : δ * κ ^ 2 = 4 / 81 := by
        rw [hδ_eq]; dsimp [κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h2sqrt8_sq : (2 * Real.sqrt 8 / (Real.sqrt δ * κ)) ^ 2 = 648 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
          Real.sq_sqrt hδ_pos.le, hδκ_val]
        norm_num
      have h4sqrt8_sq : (4 * Real.sqrt 8 / (Real.sqrt δ * κ)) ^ 2 = 2592 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
          Real.sq_sqrt hδ_pos.le, hδκ_val]
        norm_num
      have h32_val : 32 / (δ * κ ^ 2) = 648 := by rw [hδκ_val]; norm_num
      have hxi_W : ‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) ≤ W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) :=
        le_mul_of_one_le_left (by positivity) hW_ge1
      have hpos1 : 0 ≤ W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by positivity
      obtain ⟨hp1, hp2⟩ := rerm_error_bound_of_smallBall_event hn hκ_pos hδ_pos
        hcoerc hX1 hlam hStar ξ hLam νHat hRERM hνHat
      refine ⟨?_, ?_⟩
      · rw [predNorm_stdGaussian] at hp1
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hp1 2
        have hmax_sq := max_sq_le_max_sq
          (a := 2 * Real.sqrt 8 / (Real.sqrt δ * κ) *
            (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ) + Real.sqrt (lam * N hStar)))
          (b := localRadFixedPoint N μ n γ * (2 * N hStar + N νHat))
        have hbranch1 : (2 * Real.sqrt 8 / (Real.sqrt δ * κ) *
            (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ) + Real.sqrt (lam * N hStar))) ^ 2 ≤
            1296 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) + lam * N hStar) := by
          rw [mul_pow, h2sqrt8_sq]
          have hadd : (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ) + Real.sqrt (lam * N hStar)) ^ 2 ≤
              2 * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) ^ 2 +
                2 * (Real.sqrt (lam * N hStar)) ^ 2 := add_sq_le_two_mul_sq
          rw [div_pow, Real.sq_sqrt hn_pos.le,
            Real.sq_sqrt (mul_nonneg hlam.le (apply_nonneg N hStar))] at hadd
          linarith only [hadd, hxi_W]
        have hr_star_sq : (2 * (localRadFixedPoint N μ n γ * N hStar)) ^ 2 ≤
            2799360 * (N hStar ^ 2 * (dMax : ℝ) / (n : ℝ)) := by
          have h1 : localRadFixedPoint N μ n γ * N hStar ≤
              216 * Real.sqrt 15 * Real.sqrt ((dMax : ℝ) / (n : ℝ)) * N hStar :=
            mul_le_mul_of_nonneg_right hr_le (apply_nonneg N hStar)
          have hpow2 := pow_le_pow_left₀
            (mul_nonneg zero_le_two (mul_nonneg (localRadFixedPoint_nonneg _ _ _ _)
              (apply_nonneg _ _))) (by linarith only [h1] :
                2 * (localRadFixedPoint N μ n γ * N hStar) ≤
                432 * Real.sqrt 15 * Real.sqrt ((dMax : ℝ) / (n : ℝ)) * N hStar) 2
          have hrhs2 : (432 * Real.sqrt 15 * Real.sqrt ((dMax : ℝ) / (n : ℝ)) * N hStar) ^ 2 =
              2799360 * (N hStar ^ 2 * (dMax : ℝ) / (n : ℝ)) := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15),
              Real.sq_sqrt (by positivity)]
            ring
          linarith only [hpow2, hrhs2]
        have hbranch2 : (localRadFixedPoint N μ n γ * (2 * N hStar + N νHat)) ^ 2 ≤
            2 * (2 * (localRadFixedPoint N μ n γ * N hStar)) ^ 2 +
              2 * (localRadFixedPoint N μ n γ * N νHat) ^ 2 := by
          have heq : localRadFixedPoint N μ n γ * (2 * N hStar + N νHat) =
              2 * (localRadFixedPoint N μ n γ * N hStar) +
                localRadFixedPoint N μ n γ * N νHat := by ring
          rw [heq]
          exact add_sq_le_two_mul_sq
        have hpos2 : 0 ≤ N hStar ^ 2 * (dMax : ℝ) / (n : ℝ) := by positivity
        have hpos3 : 0 ≤ lam * N hStar := mul_nonneg hlam.le (apply_nonneg N hStar)
        have hmax_le : max ((2 * Real.sqrt 8 / (Real.sqrt δ * κ) *
              (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ) + Real.sqrt (lam * N hStar))) ^ 2)
              ((localRadFixedPoint N μ n γ * (2 * N hStar + N νHat)) ^ 2) ≤
            22394880 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) +
              N hStar ^ 2 * (dMax : ℝ) / (n : ℝ) + lam * N hStar) := by
          refine max_le (by linarith only [hbranch1, hpos1, hpos2, hpos3])
            (by linarith only [hbranch2, hr_star_sq, hrν_sq, hpos1, hpos2, hpos3])
        exact hpow.trans (hmax_sq.trans hmax_le)
      · intro s hsp hsd
        rcases Nat.eq_zero_or_pos s with rfl | hs_pos
        · have hstar0 : N hStar = 0 := sparse_zero_groupLassoSeminorm_eq_zero hsp
          rw [predNorm_stdGaussian] at hp1
          rw [hstar0, mul_zero, Real.sqrt_zero, add_zero, mul_zero, zero_add] at hp1
          have hpow := pow_le_pow_left₀ (norm_nonneg _) hp1 2
          have hmax_sq := max_sq_le_max_sq
            (a := 2 * Real.sqrt 8 / (Real.sqrt δ * κ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)))
            (b := localRadFixedPoint N μ n γ * N νHat)
          have hbranch1 : (2 * Real.sqrt 8 / (Real.sqrt δ * κ) *
              (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 ≤
              648 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ))) := by
            rw [mul_pow, h2sqrt8_sq, div_pow, Real.sq_sqrt hn_pos.le]
            linarith only [hxi_W]
          simp only [Nat.cast_zero, zero_mul, add_zero]
          exact hpow.trans (hmax_sq.trans (max_le
            (by linarith only [hbranch1, hpos1]) (by linarith only [hrν_sq, hpos1])))
        · have h2sr : 2 * Real.sqrt s * localRadFixedPoint N μ n γ ≤ 1 / 2 := by
            have hs_d : Real.sqrt s * Real.sqrt ((dMax : ℝ) / (n : ℝ)) ≤
                Real.sqrt (1 / 11197440 : ℝ) := by
              rw [← Real.sqrt_mul (Nat.cast_nonneg s)]
              refine Real.sqrt_le_sqrt ?_
              rw [mul_div_assoc', div_le_iff₀ hn_pos]
              exact hsd
            have hconst_sqrt : 432 * Real.sqrt 15 * Real.sqrt (1 / 11197440 : ℝ) = 1 / 2 := by
              calc 432 * Real.sqrt 15 * Real.sqrt (1 / 11197440 : ℝ)
                  = 432 * (Real.sqrt 15 * Real.sqrt (1 / 11197440 : ℝ)) := by ring
                _ = 432 * Real.sqrt ((15 : ℝ) * (1 / 11197440 : ℝ)) := by
                    rw [← Real.sqrt_mul (by norm_num)]
                _ = 432 * Real.sqrt ((1 / 864 : ℝ) ^ 2) := by norm_num
                _ = 1 / 2 := by rw [Real.sqrt_sq (by norm_num)]; norm_num
            calc 2 * Real.sqrt s * localRadFixedPoint N μ n γ
                ≤ 2 * Real.sqrt s * ((216 * Real.sqrt 15) * Real.sqrt ((dMax : ℝ) / (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left hr_le (by positivity)
              _ = 432 * Real.sqrt 15 * (Real.sqrt s * Real.sqrt ((dMax : ℝ) / (n : ℝ))) := by ring
              _ ≤ 432 * Real.sqrt 15 * Real.sqrt (1 / 11197440 : ℝ) :=
                  mul_le_mul_of_nonneg_left hs_d (by positivity)
              _ = 1 / 2 := hconst_sqrt
          have hsub_low := groupLasso_subdiffLower_ge_half hM hG hr_lb hsp h2sr
          have hsub_up := groupLasso_subdiffUpper_le hG hr_pos.le hsp
          have hsub_ne := normSubdiff_nonempty_of_continuous hN_cont hStar
          have hζBar_pos : 0 < Real.sqrt s * localRadFixedPoint N μ n γ :=
            mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs_pos)) hr_pos
          have hp2' := hp2 (ζ := 1 / 2) (ζBar := Real.sqrt s * localRadFixedPoint N μ n γ)
            hr_pos (by norm_num) hζBar_pos hsub_ne hsub_low hsub_up
          rw [predNorm_stdGaussian] at hp2'
          have hcancel : lam * (Real.sqrt s * localRadFixedPoint N μ n γ) /
              localRadFixedPoint N μ n γ = Real.sqrt s * lam := by
            field_simp [hr_pos.ne']
          rw [hcancel, h32_val] at hp2'
          have hpow := pow_le_pow_left₀ (norm_nonneg _) hp2' 2
          have hmax_sq := max_sq_le_max_sq
            (a := 4 * Real.sqrt 8 / (Real.sqrt δ * κ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) +
              648 * (Real.sqrt s * lam))
            (b := localRadFixedPoint N μ n γ * N νHat / (1 / 2))
          have hbranch1 : (4 * Real.sqrt 8 / (Real.sqrt δ * κ) *
              (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) + 648 * (Real.sqrt s * lam)) ^ 2 ≤
              5184 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ))) + 839808 * ((s : ℝ) * lam ^ 2) := by
            have hadd : (4 * Real.sqrt 8 / (Real.sqrt δ * κ) *
                  (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) + 648 * (Real.sqrt s * lam)) ^ 2 ≤
                2 * (4 * Real.sqrt 8 / (Real.sqrt δ * κ) *
                  (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 +
                2 * (648 * (Real.sqrt s * lam)) ^ 2 := add_sq_le_two_mul_sq
            have ht1 : (4 * Real.sqrt 8 / (Real.sqrt δ * κ) *
                (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 ≤
                2592 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ))) := by
              rw [mul_pow, h4sqrt8_sq, div_pow, Real.sq_sqrt hn_pos.le]
              linarith only [hxi_W]
            have ht2 : (648 * (Real.sqrt s * lam)) ^ 2 = 419904 * ((s : ℝ) * lam ^ 2) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
              ring
            linarith only [hadd, ht1, ht2]
          have hbranch2 : (localRadFixedPoint N μ n γ * N νHat / (1 / 2)) ^ 2 =
              4 * (localRadFixedPoint N μ n γ * N νHat) ^ 2 := by ring
          have hpos_slam : 0 ≤ (s : ℝ) * lam ^ 2 := by positivity
          have hmax_le : max ((4 * Real.sqrt 8 / (Real.sqrt δ * κ) *
                (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) + 648 * (Real.sqrt s * lam)) ^ 2)
                ((localRadFixedPoint N μ n γ * N νHat / (1 / 2)) ^ 2) ≤
              22394880 * (W * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) + (s : ℝ) * lam ^ 2) := by
            rw [hbranch2]
            refine max_le (by linarith only [hbranch1, hpos1, hpos_slam])
              (by linarith only [hrν_sq, hpos1, hpos_slam])
          exact hpow.trans (hmax_sq.trans hmax_le)

end GroupLassoTheorems

end Papers.arxiv_2012_00807
