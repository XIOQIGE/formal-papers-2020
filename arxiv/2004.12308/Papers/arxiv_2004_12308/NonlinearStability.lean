module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenzhen Lu, Yongguang Yu, YangQuan Chen,
   Guojian Ren, Conghui Xu, Shuhui Wang, Zhe Yin, "A fractional-order SEIHDR model for COVID-19
   with inter-city networked coupling effects", arXiv:2004.12308 (v1),
   https://arxiv.org/abs/2004.12308. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Papers.arxiv_2004_12308.Model
public import Papers.arxiv_2004_12308.NGMStability
public import Papers.arxiv_2004_12308.Stability
public import Papers.arxiv_2004_12308.WellPosedness

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import PaperLib.Probability.Queueing.HypoexponentialRate
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2004_12308.VolterraComparison

/-!
# Nonlinear Trajectory Stability of the Infected Subsystems (`0 < α ≤ 1`)

Formalizes nonlinear Lyapunov stability and asymptotic convergence $(E_k(t), I_k(t), H_k(t))
\to (0, 0, 0)$ directly along genuine global SEIHDR Volterra solutions `IsSEIHDRVolterraSolOn`
for all fractional orders $0 < \alpha \le 1$, covering both the inter-city coupled network
(Theorem 3.3) and isolated / decoupled cities (Remark 3.1).

## Main declarations

- `Papers.arxiv_2004_12308.seihdr_nonneg_of_isSEIHDRVolterraSolOn`,
  `Papers.arxiv_2004_12308.seihdr_S_le_init_of_isSEIHDRVolterraSolOn`: global nonnegativity,
  conservation, boundedness, and monotonicity $S_k(t) \le S_k(0)$ along every Volterra solution
  starting in the nonnegative orthant.
- `Papers.arxiv_2004_12308.exists_pos_basicReproductionNumber_add_lt_one`: spectral stability
  persistence $R_0(S_0 + \delta) < 1$ for small $\delta > 0$ when $R_0(S_0) < 1$.
- `Papers.arxiv_2004_12308.seihdr_infectedEIH_tendsto_zero_of_S_le`,
  `Papers.arxiv_2004_12308.seihdr_dfe_neighborhood_infectedEIH_stability`: coupled nonlinear
  Lyapunov stability and Mittag-Leffler / Volterra asymptotic convergence $(E, I, H) \to 0$ on
  actual SEIHDR trajectories for $0 < \alpha \le 1$.
- `Papers.arxiv_2004_12308.seihdr_isolatedCity_infectedEIH_stability`,
  `Papers.arxiv_2004_12308.seihdr_isolatedCity_neighborhood_infectedEIH_stability`,
  `Papers.arxiv_2004_12308.seihdr_decoupled_infectedEIH_stability`: Remark 3.1 isolated-city
  and decoupled-network nonlinear trajectory stability for $0 < \alpha \le 1$.
- `Papers.arxiv_2004_12308.sampleSEIHDR_dfe_nonlinear_decay`: concrete $2$-city witness
  ($\alpha = 1/2$, $S_0 \equiv 300$, $R_0 = 47/63 < 1$) exhibiting $(E, I, H) \to 0$.

## Source correspondence

* `ND_luzhenzhen-submitted_version.tex` (`arXiv:2004.12308v1`):
  - Section 3.2, Theorem 3.3 (lines 271–295): `seihdr_infectedEIH_tendsto_zero_of_S_le`,
    `seihdr_dfe_neighborhood_infectedEIH_stability`.
  - Section 3.2, Remark 3.1 (lines 296–298): `seihdr_isolatedCity_infectedEIH_stability`,
    `seihdr_isolatedCity_neighborhood_infectedEIH_stability`,
    `seihdr_decoupled_infectedEIH_stability`.
-/

public section

namespace Papers.arxiv_2004_12308

open Filter Function MeasureTheory Metric Set
open scoped BigOperators Matrix NNReal Topology

noncomputable section

section TrajectoryMonotonicity

/-- Every SEIHDR Volterra solution on $[0, \infty)$ starting at a nonnegative initial state
remains nonnegative, preserves per-city total population, and stays componentwise bounded. -/
theorem seihdr_nonneg_of_isSEIHDRVolterraSolOn {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {x₀ : Fin n → CityState} (hx₀ : ∀ k, (x₀ k).Nonneg)
    {x : ℝ → Fin n → CityState} (hx : IsSEIHDRVolterraSolOn p (Ici 0) x₀ x) :
    ∀ t ≥ (0 : ℝ), ∀ k : Fin n,
      (x t k).Nonneg ∧ (x t k).total = (x₀ k).total ∧ (x t k).BoundedBy (x₀ k).total := by
  obtain ⟨y, _, hy_bd, hy_uniq⟩ := existsUnique_seihdrVolterraSolOn_Ici hp hx₀
  intro t ht k
  have hxy : x t = y t := hy_uniq x hx ht
  rw [hxy]
  exact hy_bd t ht k

/-- Monotonicity of susceptible compartments along genuine SEIHDR Volterra trajectories:
$S_k(t) \le S_k(0)$ for all $t \ge 0$ whenever $x_0$ is componentwise nonnegative. -/
theorem seihdr_S_le_init_of_isSEIHDRVolterraSolOn {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {x₀ : Fin n → CityState} (hx₀ : ∀ k, (x₀ k).Nonneg)
    {x : ℝ → Fin n → CityState} (hx : IsSEIHDRVolterraSolOn p (Ici 0) x₀ x) :
    ∀ t ≥ (0 : ℝ), ∀ k : Fin n, (x t k).S ≤ (x₀ k).S := by
  have hnn := seihdr_nonneg_of_isSEIHDRVolterraSolOn hp hx₀ hx
  intro t ht k
  have hS := isSEIHDRVolterraSolOn_S_eq hp le_rfl hx ht ht k
  have hneg_nn : 0 ≤ riemannLiouvilleIntegral p.α 0
      (fun s ↦ -(seihdrRhs p s (x s) k).S) t := by
    refine riemannLiouvilleIntegral_nonneg hp.hα_pos fun s hs ↦ ?_
    rw [seihdrRhs_S, neg_neg, forceOfInfection_def]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp.hβ_nonneg k j) ?_
    have hk_nn := (CityState.nonneg_iff _).mp (hnn s hs.1.le k).1
    have hj_nn := (CityState.nonneg_iff _).mp (hnn s hs.1.le j).1
    exact add_nonneg
      (div_nonneg (mul_nonneg hk_nn.1 hj_nn.2.2.1) (hp.hN_pos k).le)
      (div_nonneg (mul_nonneg hk_nn.1 hj_nn.2.1) (hp.hN_pos k).le)
  have hrl_nonpos : riemannLiouvilleIntegral p.α 0
      (fun s ↦ (seihdrRhs p s (x s) k).S) t ≤ 0 := by
    have hneg_eq : (fun s ↦ -(seihdrRhs p s (x s) k).S) =
        -(fun s ↦ (seihdrRhs p s (x s) k).S) := rfl
    rw [hneg_eq, riemannLiouvilleIntegral_neg] at hneg_nn
    linarith
  linarith

end TrajectoryMonotonicity

section MatrixNeumannHelpers

private lemma continuousOn_city_S {n : ℕ} {p : SEIHDRParams n} {x₀ : Fin n → CityState}
    {x : ℝ → Fin n → CityState} (hx : IsSEIHDRVolterraSolOn p (Ici 0) x₀ x) (k : Fin n) :
    ContinuousOn (fun t ↦ (x t k).S) (Ici 0) :=
  (continuousOn_pi.mp ((continuousOn_pi.mp (isSEIHDRVolterraSolOn_iff.mp hx).1) k)) 0

private lemma continuousOn_city_E {n : ℕ} {p : SEIHDRParams n} {x₀ : Fin n → CityState}
    {x : ℝ → Fin n → CityState} (hx : IsSEIHDRVolterraSolOn p (Ici 0) x₀ x) (k : Fin n) :
    ContinuousOn (fun t ↦ (x t k).E) (Ici 0) :=
  (continuousOn_pi.mp ((continuousOn_pi.mp (isSEIHDRVolterraSolOn_iff.mp hx).1) k)) 1

private lemma continuousOn_city_I {n : ℕ} {p : SEIHDRParams n} {x₀ : Fin n → CityState}
    {x : ℝ → Fin n → CityState} (hx : IsSEIHDRVolterraSolOn p (Ici 0) x₀ x) (k : Fin n) :
    ContinuousOn (fun t ↦ (x t k).I) (Ici 0) :=
  (continuousOn_pi.mp ((continuousOn_pi.mp (isSEIHDRVolterraSolOn_iff.mp hx).1) k)) 2

private lemma continuousOn_city_H {n : ℕ} {p : SEIHDRParams n} {x₀ : Fin n → CityState}
    {x : ℝ → Fin n → CityState} (hx : IsSEIHDRVolterraSolOn p (Ici 0) x₀ x) (k : Fin n) :
    ContinuousOn (fun t ↦ (x t k).H) (Ici 0) :=
  (continuousOn_pi.mp ((continuousOn_pi.mp (isSEIHDRVolterraSolOn_iff.mp hx).1) k)) 3

private lemma continuousOn_city_rhsE {n : ℕ} {p : SEIHDRParams n} {x₀ : Fin n → CityState}
    {x : ℝ → Fin n → CityState} (hx : IsSEIHDRVolterraSolOn p (Ici 0) x₀ x) (k : Fin n) :
    ContinuousOn (fun t ↦ (seihdrRhs p t (x t) k).E) (Ici 0) := by
  have hS := continuousOn_city_S hx k
  have hE := continuousOn_city_E hx k
  have hsum : ContinuousOn (fun t ↦ forceOfInfection p (x t) k) (Ici 0) := by
    simp only [forceOfInfection_def]
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    exact continuousOn_const.fun_mul
      (((hS.fun_mul (continuousOn_city_I hx j)).div_const _).fun_add
        ((hS.fun_mul (continuousOn_city_E hx j)).div_const _))
  simp only [seihdrRhs_E]
  exact (hsum.fun_sub (continuousOn_const.fun_mul hE)).fun_sub (continuousOn_const.fun_mul hE)

private lemma continuousOn_city_rhsI {n : ℕ} {p : SEIHDRParams n} {x₀ : Fin n → CityState}
    {x : ℝ → Fin n → CityState} (hx : IsSEIHDRVolterraSolOn p (Ici 0) x₀ x) (k : Fin n) :
    ContinuousOn (fun t ↦ (seihdrRhs p t (x t) k).I) (Ici 0) := by
  have hE := continuousOn_city_E hx k
  have hI := continuousOn_city_I hx k
  simp only [seihdrRhs_I]
  exact ((continuousOn_const.fun_mul hE).fun_sub (continuousOn_const.fun_mul hI)).fun_sub
    (continuousOn_const.fun_mul hI)

private lemma continuousOn_city_rhsH {n : ℕ} {p : SEIHDRParams n} (hp : IsValidSEIHDRParams p)
    {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState}
    (hx : IsSEIHDRVolterraSolOn p (Ici 0) x₀ x) (k : Fin n) :
    ContinuousOn (fun t ↦ (seihdrRhs p t (x t) k).H) (Ici 0) := by
  have hI := continuousOn_city_I hx k
  have hH := continuousOn_city_H hx k
  simp only [seihdrRhs_H]
  exact ((continuousOn_const.fun_mul hI).fun_sub
    ((hp.hlam_cont k).continuousOn.fun_mul hH)).fun_sub
    ((hp.hκ_cont k).continuousOn.fun_mul hH)

private lemma riemannLiouvilleIntegral_finset_sum {ι : Type*} {α t : ℝ} (hα : 0 < α)
    (s : Finset ι) {F : ι → ℝ → ℝ} (hF : ∀ i ∈ s, ContinuousOn (F i) (Ici 0)) :
    ∑ i ∈ s, riemannLiouvilleIntegral α 0 (F i) t =
      riemannLiouvilleIntegral α 0 (fun u ↦ ∑ i ∈ s, F i u) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change 0 = riemannLiouvilleIntegral α 0 0 t
    rw [riemannLiouvilleIntegral_zero]
  | insert a s ha ih =>
    have ha_cont : ContinuousOn (F a) (Icc 0 t) :=
      (hF a (Finset.mem_insert_self a s)).mono Icc_subset_Ici_self
    have hs_cont : ContinuousOn (fun u ↦ ∑ i ∈ s, F i u) (Icc 0 t) :=
      continuousOn_finsetSum s fun i hi ↦
        (hF i (Finset.mem_insert_of_mem hi)).mono Icc_subset_Ici_self
    have hadd := riemannLiouvilleIntegral_add (ha_cont.riemannLiouvilleIntegrable hα)
      (hs_cont.riemannLiouvilleIntegrable hα)
    rw [Finset.sum_insert ha, ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)), ← hadd]
    refine riemannLiouvilleIntegral_congr fun u _ ↦ ?_
    simp [Finset.sum_insert ha]

private lemma riemannLiouvilleIntegral_mul_const {α c t : ℝ} (f : ℝ → ℝ) :
    c * riemannLiouvilleIntegral α 0 f t =
      riemannLiouvilleIntegral α 0 (fun u ↦ c * f u) t := by
  rw [← smul_eq_mul, ← riemannLiouvilleIntegral_const_smul]
  rfl

private lemma hasSum_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, HasSum (f i) (g i)) :
    HasSum (fun m ↦ ∑ i ∈ s, f i m) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using h1.add h2

private lemma tendsto_finset_sum_nhds {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using h1.add h2

private lemma matrix_pow_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : ∀ m i j, 0 ≤ (A ^ m) i j
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | m + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (matrix_pow_nonneg hA m i k) (hA k j)

private lemma abs_matrix_apply_le_l1OpNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : |M i j| ≤ M.l1OpNorm := by
  rw [Matrix.l1OpNorm_def]
  exact (Real.norm_eq_abs (Mᵀ j i)).symm.trans_le (Matrix.norm_apply_le_linfty_opNorm Mᵀ j i)

private lemma l1OpNorm_matrix_pow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    (A ^ m).l1OpNorm ≤ A.l1OpNorm ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.l1OpNorm_eq_sup_sum]
    refine mod_cast (Finset.sup_le fun j _ ↦ ?_ :
      (Finset.univ.sup fun j : Fin n ↦ ∑ i : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℝ) i j‖₊) ≤ 1)
    have hsum : (∑ i : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℝ) i j‖₊) =
        ∑ i : Fin n, if i = j then (1 : ℝ≥0) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hsum, Finset.sum_ite_eq']
    simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.l1OpNorm_mul_le (A ^ m) A).trans
      (mul_le_mul_of_nonneg_right ih (Matrix.l1OpNorm_nonneg A))

private lemma exists_matrix_inv_sub_of_l1OpNorm_pow_lt_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) {N : ℕ} (hN : 1 ≤ N)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hbd : (A ^ N).l1OpNorm ≤ θ) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ U i j) ∧ (1 - A) * U = 1 ∧ U * (1 - A) = 1 ∧ A.realSpectralRadius < 1 := by
  let h0mem : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
  let C : ℝ := (Finset.range N).sup' ⟨0, h0mem⟩ fun r ↦ (A ^ r).l1OpNorm
  have hC_nn : 0 ≤ C := (Matrix.l1OpNorm_nonneg _).trans
    (Finset.le_sup' (f := fun r ↦ (A ^ r).l1OpNorm) h0mem)
  let ρ : ℝ := θ ^ (1 / (N : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hθ0 _
  have hρ_lt : ρ < 1 := Real.rpow_lt_one hθ0.le hθ1 (one_div_pos.mpr hN_pos)
  have hρ_pow : ρ ^ N = θ := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le, one_div_mul_cancel hN_pos.ne',
      Real.rpow_one]
  have hpow_bd : ∀ m : ℕ, (A ^ m).l1OpNorm ≤ (C / θ) * ρ ^ m := fun m ↦ by
    let q : ℕ := m / N
    let rem : ℕ := m % N
    have hdiv : N * q + rem = m := Nat.div_add_mod m N
    have hrem_lt : rem < N := Nat.mod_lt m hN
    have hpow_eq : A ^ m = (A ^ N) ^ q * A ^ rem := by
      conv_lhs => rw [← hdiv, pow_add, pow_mul]
    have h1 : (A ^ m).l1OpNorm ≤ (A ^ N).l1OpNorm ^ q * (A ^ rem).l1OpNorm := by
      rw [hpow_eq]
      exact (Matrix.l1OpNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (l1OpNorm_matrix_pow_le _ q) (Matrix.l1OpNorm_nonneg _))
    have hrem_le : (A ^ rem).l1OpNorm ≤ C :=
      Finset.le_sup' (f := fun r ↦ (A ^ r).l1OpNorm) (Finset.mem_range.mpr hrem_lt)
    have hq_le : (A ^ N).l1OpNorm ^ q ≤ θ ^ q := pow_le_pow_left₀ (Matrix.l1OpNorm_nonneg _) hbd q
    have hm_le : m ≤ N * q + N := by linarith [hdiv, hrem_lt]
    have hρ_le : ρ ^ (N * q + N) ≤ ρ ^ m :=
      pow_le_pow_of_le_one hρ_pos.le hρ_lt.le hm_le
    have hθq_eq : θ ^ q = ρ ^ (N * q) := by rw [pow_mul, hρ_pow]
    have hθ_inv : θ ^ q ≤ ρ ^ m / θ := by
      rw [hθq_eq, le_div_iff₀ hθ0, ← hρ_pow, ← pow_add]
      exact hρ_le
    calc (A ^ m).l1OpNorm ≤ θ ^ q * C :=
          h1.trans (mul_le_mul hq_le hrem_le (Matrix.l1OpNorm_nonneg _) (pow_nonneg hθ0.le q))
      _ ≤ (ρ ^ m / θ) * C := mul_le_mul_of_nonneg_right hθ_inv hC_nn
      _ = (C / θ) * ρ ^ m := by ring
  have hsumm : ∀ i j : Fin n, Summable (fun m : ℕ ↦ (A ^ m) i j) := fun i j ↦ by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ_pos.le hρ_lt).mul_left
      (C / θ)) fun m ↦ ?_
    rw [Real.norm_eq_abs]
    exact (abs_matrix_apply_le_l1OpNorm (A ^ m) i j).trans (hpow_bd m)
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∑' m : ℕ, (A ^ m) i j
  have hU_nn : ∀ i j, 0 ≤ U i j := fun i j ↦ tsum_nonneg fun m ↦ matrix_pow_nonneg hA m i j
  have hAU : A * U = U - 1 := by
    ext i j
    have hrow : ∀ k : Fin n, HasSum (fun m : ℕ ↦ A i k * (A ^ m) k j) (A i k * U k j) :=
      fun k ↦ (hsumm k j).hasSum.mul_left (A i k)
    have hsum1 : HasSum (fun m : ℕ ↦ (A ^ (m + 1)) i j) ((A * U) i j) := by
      simpa only [pow_succ', Matrix.mul_apply] using hasSum_finset_sum Finset.univ fun k _ ↦ hrow k
    have hsum2 : HasSum (fun m : ℕ ↦ (A ^ (m + 1)) i j)
        (U i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
      have hUij : ∑' m : ℕ, (A ^ m) i j = U i j := rfl
      have htail := (hasSum_nat_add_iff' (f := fun m : ℕ ↦ (A ^ m) i j) 1).mpr
        (hsumm i j).hasSum
      simpa only [Finset.sum_range_one, pow_zero, hUij] using htail
    simpa only [Matrix.sub_apply] using hsum1.unique hsum2
  have hUA : U * A = U - 1 := by
    ext i j
    have hcol : ∀ k : Fin n, HasSum (fun m : ℕ ↦ (A ^ m) i k * A k j) (U i k * A k j) :=
      fun k ↦ (hsumm i k).hasSum.mul_right (A k j)
    have hsum1 : HasSum (fun m : ℕ ↦ (A ^ (m + 1)) i j) ((U * A) i j) := by
      simpa only [pow_succ, Matrix.mul_apply] using hasSum_finset_sum Finset.univ fun k _ ↦ hcol k
    have hsum2 : HasSum (fun m : ℕ ↦ (A ^ (m + 1)) i j)
        (U i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
      have hUij : ∑' m : ℕ, (A ^ m) i j = U i j := rfl
      have htail := (hasSum_nat_add_iff' (f := fun m : ℕ ↦ (A ^ m) i j) 1).mpr
        (hsumm i j).hasSum
      simpa only [Finset.sum_range_one, pow_zero, hUij] using htail
    simpa only [Matrix.sub_apply] using hsum1.unique hsum2
  have h1AU : (1 - A) * U = 1 := by rw [sub_mul, one_mul, hAU, sub_sub_cancel]
  have hU1A : U * (1 - A) = 1 := by rw [mul_sub, mul_one, hUA, sub_sub_cancel]
  exact ⟨U, hU_nn, h1AU, hU1A,
    Matrix.realSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg hA h1AU hU_nn⟩

private lemma tendsto_ngmMatrix_pow_at_zero {n : ℕ} (p : SEIHDRParams n) (S₀ : Fin n → ℝ) :
    ∀ m : ℕ, ∀ i j : Fin n,
      Tendsto (fun δ : ℝ ↦ (ngmMatrix p (fun k ↦ S₀ k + δ) ^ m) i j) (𝓝 0)
        (𝓝 ((ngmMatrix p S₀ ^ m) i j))
  | 0, i, j => by simp [pow_zero]
  | m + 1, i, j => by
    simp only [pow_succ, Matrix.mul_apply]
    refine tendsto_finset_sum_nhds Finset.univ fun k _ ↦ ?_
    refine (tendsto_ngmMatrix_pow_at_zero p S₀ m i k).mul ?_
    simp only [ngmMatrix_apply]
    have heq : (p.β k j * S₀ k / p.N k) * (p.δ j + p.μ₂ j + p.r j) /
        ((p.δ j + p.μ₂ j) * (p.μ₁ j + p.r j)) =
        (p.β k j * (S₀ k + 0) / p.N k) * (p.δ j + p.μ₂ j + p.r j) /
          ((p.δ j + p.μ₂ j) * (p.μ₁ j + p.r j)) := by simp only [add_zero]
    rw [heq]
    exact ((((continuous_const.mul (continuous_const.add continuous_id)).div_const _).mul
      continuous_const).div_const _).continuousAt.tendsto

/-- Spectral persistence of $R_0(S_0) < 1$ under small positive perturbations of susceptible
counts: if $S_0 \ge 0$ and `basicReproductionNumber p S₀ < 1`, there exists $\delta > 0$ such
that `basicReproductionNumber p (fun k ↦ S₀ k + δ) < 1`. -/
theorem exists_pos_basicReproductionNumber_add_lt_one {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {S₀ : Fin n → ℝ} (hS₀ : ∀ k, 0 ≤ S₀ k)
    (hR0 : basicReproductionNumber p S₀ < 1) :
    ∃ δ > (0 : ℝ), basicReproductionNumber p (fun k ↦ S₀ k + δ) < 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [basicReproductionNumber_def, Matrix.realSpectralRadius_def,
      spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero]
    exact zero_lt_one
  · have : NeZero n := ⟨hn.ne'⟩
    let K₀ := ngmMatrix p S₀
    let r : ℝ := (1 + K₀.realSpectralRadius) / 2
    have hr0 : 0 < r := by dsimp [r]; linarith [K₀.realSpectralRadius_nonneg]
    have hr1 : r < 1 := by dsimp [r]; linarith [basicReproductionNumber_def p S₀ ▸ hR0]
    obtain ⟨N, hN, hN_le⟩ := K₀.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt
      (p := r) (by dsimp [r]; linarith [basicReproductionNumber_def p S₀ ▸ hR0])
    have hrN_pos : 0 < r ^ N := pow_pos hr0 N
    have hrN_lt : r ^ N < 1 := pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt hN)
    let θ : ℝ := (1 + r ^ N) / 2
    have hθ0 : 0 < θ := by dsimp [θ]; linarith
    have hθ_gt : r ^ N < θ := by dsimp [θ]; linarith
    have hθ1 : θ < 1 := by dsimp [θ]; linarith
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ),
        ∀ j : Fin n, ∑ i : Fin n, |(ngmMatrix p (fun k ↦ S₀ k + δ) ^ N) i j| < θ := by
      refine Filter.eventually_all.mpr fun j ↦ ?_
      have hcol_tend : Tendsto
          (fun δ ↦ ∑ i : Fin n, |(ngmMatrix p (fun k ↦ S₀ k + δ) ^ N) i j|) (𝓝 0)
          (𝓝 (∑ i : Fin n, |(K₀ ^ N) i j|)) :=
        tendsto_finset_sum_nhds Finset.univ fun i _ ↦ (tendsto_ngmMatrix_pow_at_zero p S₀ N i j).abs
      have hcol_lt : ∑ i : Fin n, |(K₀ ^ N) i j| < θ := by
        have hsum_le : ∑ i : Fin n, |(K₀ ^ N) i j| ≤ (K₀ ^ N).l1OpNorm := by
          rw [Matrix.l1OpNorm_eq_sup_sum]
          have hnn : (∑ i : Fin n, |(K₀ ^ N) i j|) =
              ↑(∑ i : Fin n, ‖(K₀ ^ N) i j‖₊) := by
            simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
          rw [hnn]
          exact NNReal.coe_le_coe.mpr
            (Finset.le_sup (f := fun c : Fin n ↦ ∑ i : Fin n, ‖(K₀ ^ N) i c‖₊)
              (Finset.mem_univ j))
        exact hsum_le.trans_lt ((hN_le N le_rfl).trans_lt hθ_gt)
      exact hcol_tend.eventually (gt_mem_nhds hcol_lt)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨ε / 2, half_pos hε, ?_⟩
    have hδ_pos : 0 < ε / 2 := half_pos hε
    have hδ_mem : dist (ε / 2) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; linarith
    have hS_nn : ∀ k, 0 ≤ S₀ k + ε / 2 := fun k ↦ add_nonneg (hS₀ k) hδ_pos.le
    have hnorm_bd : (ngmMatrix p (fun k ↦ S₀ k + ε / 2) ^ N).l1OpNorm ≤ θ := by
      rw [Matrix.l1OpNorm_eq_sup_sum]
      refine (NNReal.coe_le_coe.mpr (Finset.sup_le fun j _ ↦ ?_)).trans_eq
        (rfl : ((⟨θ, hθ0.le⟩ : ℝ≥0) : ℝ) = θ)
      refine NNReal.coe_le_coe.mp ?_
      simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
      exact (hball hδ_mem j).le
    obtain ⟨_, _, _, _, hspec⟩ := exists_matrix_inv_sub_of_l1OpNorm_pow_lt_one
      (ngmMatrix_nonneg hp hS_nn) hN hθ0 hθ1 hnorm_bd
    rwa [basicReproductionNumber_def]

private lemma exists_lyapunov_weights_of_R0_lt_one {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {S_hi : Fin n → ℝ} (hS_hi : ∀ k, 0 ≤ S_hi k)
    (hR0 : basicReproductionNumber p S_hi < 1) :
    ∃ a : Fin n → ℝ, (∀ j, 1 ≤ a j) ∧
      ∀ j, ∑ k : Fin n, a k * ngmMatrix p S_hi k j = a j - 1 := by
  let K := ngmMatrix p S_hi
  let r : ℝ := (1 + K.realSpectralRadius) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [K.realSpectralRadius_nonneg]
  have hr1 : r < 1 := by dsimp [r]; linarith [basicReproductionNumber_def p S_hi ▸ hR0]
  obtain ⟨N, hN, hN_le⟩ := K.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt
    (p := r) (by dsimp [r]; linarith [basicReproductionNumber_def p S_hi ▸ hR0])
  have hrN0 : 0 < r ^ N := pow_pos hr0 N
  have hrN1 : r ^ N < 1 := pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt hN)
  obtain ⟨U, hU_nn, _, hU1K, _⟩ := exists_matrix_inv_sub_of_l1OpNorm_pow_lt_one
    (ngmMatrix_nonneg hp hS_hi) hN hrN0 hrN1 (hN_le N le_rfl)
  let a : Fin n → ℝ := fun j ↦ ∑ l : Fin n, U l j
  have hUK_eq : U * K = U - 1 := by
    have hsub : U - U * K = 1 := by simpa only [mul_sub, mul_one] using hU1K
    ext l j; have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M l j) hsub
    simp only [Matrix.sub_apply] at h ⊢; linarith
  have ha_ge : ∀ j, 1 ≤ a j := fun j ↦ by
    have hdiag : 1 ≤ U j j := by
      have hUk_nn : 0 ≤ (U * K) j j := by
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hU_nn j m) (ngmMatrix_nonneg hp hS_hi m j)
      have hj := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j j) hUK_eq
      simp only [Matrix.sub_apply, Matrix.one_apply_eq] at hj
      linarith
    exact hdiag.trans (Finset.single_le_sum (fun l _ ↦ hU_nn l j) (Finset.mem_univ j))
  refine ⟨a, ha_ge, fun j ↦ ?_⟩
  calc ∑ k : Fin n, a k * K k j
      = ∑ k : Fin n, ∑ l : Fin n, U l k * K k j := by
          refine Finset.sum_congr rfl fun k _ ↦ by dsimp [a]; rw [Finset.sum_mul]
    _ = ∑ l : Fin n, (U * K) l j := by rw [Finset.sum_comm]; simp [Matrix.mul_apply]
    _ = ∑ l : Fin n, (U l j - (1 : Matrix (Fin n) (Fin n) ℝ) l j) := by
          simp only [hUK_eq, Matrix.sub_apply]
    _ = a j - 1 := by
          rw [Finset.sum_sub_distrib]
          simp [a, Matrix.one_apply]

end MatrixNeumannHelpers

section CoupledNonlinearStability

/-- **Theorem 3.3 (Nonlinear stability along genuine coupled SEIHDR trajectories,
$0 < \alpha \le 1$)**: when $R_0(S_{\mathrm{hi}}) < 1$ and the hospitalization exit rate satisfies
$\lambda_k(t) + \kappa_k(t) \ge c_H > 0$ for all $t \ge 0$, there exist strictly positive Lyapunov
weights $(w_E, w_I)$ and rate $c > 0$ such that every nonnegative global Volterra solution with
$S_k(0) \le S_{\mathrm{hi},k}$ obeys the Mittag-Leffler decay bound
$W(t) \le W(0) E_\alpha(-c\,t^\alpha) \le W(0)$, the uniform hospitalization bound
$H_k(t) \le H_k(0) + \frac{\delta_k}{c_H w_{I,k}} W(0)$, and asymptotic eradication
$(E_k(t), I_k(t), H_k(t)) \to (0, 0, 0)$ as $t \to \infty$ in every city $k$. -/
theorem seihdr_infectedEIH_tendsto_zero_of_S_le {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {S_hi : Fin n → ℝ} (hS_hi : ∀ k, 0 ≤ S_hi k)
    (hR0 : basicReproductionNumber p S_hi < 1) {cH : ℝ} (hcH : 0 < cH)
    (hH_rate : ∀ t ≥ (0 : ℝ), ∀ k : Fin n, cH ≤ p.lam k t + p.κ k t) :
    ∃ (wE wI : Fin n → ℝ) (c : ℝ), (∀ k, 0 < wE k) ∧ (∀ k, 0 < wI k) ∧ 0 < c ∧
      ∀ {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState},
        (∀ k, (x₀ k).Nonneg) → (∀ k, (x₀ k).S ≤ S_hi k) →
        IsSEIHDRVolterraSolOn p (Ici 0) x₀ x →
        let W : (Fin n → CityState) → ℝ := fun z ↦ ∑ k, (wE k * (z k).E + wI k * (z k).I)
        (∀ t ≥ 0, W (x t) ≤ W x₀ * Real.mittagLefflerOne p.α (-c * t ^ p.α)) ∧
        (∀ t ≥ 0, W (x t) ≤ W x₀) ∧
        (∀ t ≥ 0, ∀ k, (x t k).H ≤ (x₀ k).H + (p.δ k / (cH * wI k)) * W x₀) ∧
        (∀ k, Tendsto (fun t ↦ (x t k).E) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ (x t k).I) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ (x t k).H) atTop (𝓝 0)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ ↦ 1, fun _ ↦ 1, 1, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, zero_lt_one,
      fun _ _ _ ↦ ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ k ↦ Fin.elim0 k,
        fun k ↦ Fin.elim0 k⟩⟩
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨a, ha_ge, ha_eq⟩ := exists_lyapunov_weights_of_R0_lt_one hp hS_hi hR0
    let wE : Fin n → ℝ := a
    let B : Fin n → ℝ := fun j ↦ ∑ k : Fin n, a k * dfeInfectionMatrix p S_hi k j
    let wI : Fin n → ℝ := fun j ↦
      B j / (p.δ j + p.μ₂ j) + (p.μ₁ j + p.r j) / (2 * p.r j)
    have hwE_pos : ∀ k, 0 < wE k := fun k ↦ zero_lt_one.trans_le (ha_ge k)
    have hB_nn : ∀ j, 0 ≤ B j := fun j ↦ Finset.sum_nonneg fun k _ ↦ by
      refine mul_nonneg (hwE_pos k).le ?_
      rw [dfeInfectionMatrix_apply]
      exact div_nonneg (mul_nonneg (hp.hβ_nonneg k j) (hS_hi k)) (hp.hN_pos k).le
    have hwI_pos : ∀ j, 0 < wI j := fun j ↦ add_pos_of_nonneg_of_pos
      (div_nonneg (hB_nn j) (add_pos (hp.hδ_pos j) (hp.hμ₂_pos j)).le)
      (div_pos (add_pos (hp.hμ₁_pos j) (hp.hr_pos j)) (mul_pos two_pos (hp.hr_pos j)))
    let cE : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦
      ((p.μ₁ j + p.r j) / 2) / wE j
    let cI : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦
      ((p.δ j + p.μ₂ j) * (p.μ₁ j + p.r j) / (2 * p.r j)) / wI j
    let c : ℝ := min cE cI
    have hcE_pos : 0 < cE := by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j ↦ ((p.μ₁ j + p.r j) / 2) / wE j)
      dsimp only [cE]; rw [hj]
      exact div_pos (half_pos (add_pos (hp.hμ₁_pos j) (hp.hr_pos j))) (hwE_pos j)
    have hcI_pos : 0 < cI := by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j ↦ ((p.δ j + p.μ₂ j) * (p.μ₁ j + p.r j) / (2 * p.r j)) / wI j)
      dsimp only [cI]; rw [hj]
      exact div_pos (div_pos (mul_pos (add_pos (hp.hδ_pos j) (hp.hμ₂_pos j))
        (add_pos (hp.hμ₁_pos j) (hp.hr_pos j))) (mul_pos two_pos (hp.hr_pos j))) (hwI_pos j)
    have hc_pos : 0 < c := lt_min hcE_pos hcI_pos
    have hcoeff_E : ∀ j, B j - wE j * (p.μ₁ j + p.r j) + wI j * p.r j =
        -((p.μ₁ j + p.r j) / 2) := fun j ↦ by
      have h1 : B j * (p.δ j + p.μ₂ j + p.r j) /
          ((p.δ j + p.μ₂ j) * (p.μ₁ j + p.r j)) = a j - 1 := by
        rw [← ha_eq j]
        dsimp only [B]
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ngmMatrix_apply, dfeInfectionMatrix_apply]
        ring
      have hδμ₂ : p.δ j + p.μ₂ j ≠ 0 := (add_pos (hp.hδ_pos j) (hp.hμ₂_pos j)).ne'
      have hμ₁r : p.μ₁ j + p.r j ≠ 0 := (add_pos (hp.hμ₁_pos j) (hp.hr_pos j)).ne'
      have hr : p.r j ≠ 0 := (hp.hr_pos j).ne'
      have hB_eq : B j * (p.δ j + p.μ₂ j + p.r j) =
          (a j - 1) * ((p.δ j + p.μ₂ j) * (p.μ₁ j + p.r j)) :=
        (div_eq_iff (mul_ne_zero hδμ₂ hμ₁r)).mp h1
      have hsplit : B j - wE j * (p.μ₁ j + p.r j) + wI j * p.r j =
          (B j * (p.δ j + p.μ₂ j + p.r j) - a j * ((p.δ j + p.μ₂ j) * (p.μ₁ j + p.r j))) /
            (p.δ j + p.μ₂ j) + (p.μ₁ j + p.r j) / 2 := by
        dsimp only [wE, wI]
        field_simp [hδμ₂, hr]; ring
      rw [hsplit, hB_eq]
      field_simp [hδμ₂]; ring
    have hcE_bd : ∀ j, c * wE j ≤ (p.μ₁ j + p.r j) / 2 := fun j ↦ by
      have hle := min_le_left cE cI |>.trans
        (Finset.inf'_le (f := fun m ↦ ((p.μ₁ m + p.r m) / 2) / wE m) (Finset.mem_univ j))
      exact (le_div_iff₀ (hwE_pos j)).mp hle
    have hcI_bd : ∀ j, c * wI j ≤ (p.δ j + p.μ₂ j) * (p.μ₁ j + p.r j) / (2 * p.r j) := fun j ↦ by
      have hle := min_le_right cE cI |>.trans
        (Finset.inf'_le (f := fun m ↦
          ((p.δ m + p.μ₂ m) * (p.μ₁ m + p.r m) / (2 * p.r m)) / wI m) (Finset.mem_univ j))
      exact (le_div_iff₀ (hwI_pos j)).mp hle
    refine ⟨wE, wI, c, hwE_pos, hwI_pos, hc_pos, fun {x₀ x} hx₀ hx₀_S hx_sol ↦ ?_⟩
    dsimp only
    have hnn := seihdr_nonneg_of_isSEIHDRVolterraSolOn hp hx₀ hx_sol
    have hS_le := seihdr_S_le_init_of_isSEIHDRVolterraSolOn hp hx₀ hx_sol
    let W : (Fin n → CityState) → ℝ := fun z ↦ ∑ k, (wE k * (z k).E + wI k * (z k).I)
    let u : ℝ → ℝ := fun t ↦ W (x t)
    let h : ℝ → ℝ := fun t ↦ ∑ k, (wE k * (seihdrRhs p t (x t) k).E +
      wI k * (seihdrRhs p t (x t) k).I)
    have hu_cont : ContinuousOn u (Ici 0) := continuousOn_finsetSum Finset.univ fun k _ ↦
      (continuousOn_const.fun_mul (continuousOn_city_E hx_sol k)).fun_add
        (continuousOn_const.fun_mul (continuousOn_city_I hx_sol k))
    have hh_cont : ContinuousOn h (Ici 0) := continuousOn_finsetSum Finset.univ fun k _ ↦
      (continuousOn_const.fun_mul (continuousOn_city_rhsE hx_sol k)).fun_add
        (continuousOn_const.fun_mul (continuousOn_city_rhsI hx_sol k))
    have hu_nn : ∀ t ≥ 0, 0 ≤ u t := fun t ht ↦ Finset.sum_nonneg fun k _ ↦ by
      have hknn := (CityState.nonneg_iff _).mp (hnn t ht k).1
      exact add_nonneg (mul_nonneg (hwE_pos k).le hknn.2.1)
        (mul_nonneg (hwI_pos k).le hknn.2.2.1)
    have hvol : ∀ t ≥ 0, u t = u 0 + riemannLiouvilleIntegral p.α 0 h t := fun t ht ↦ by
      have hterm : ∀ k : Fin n, wE k * (x t k).E + wI k * (x t k).I =
          (wE k * (x₀ k).E + wI k * (x₀ k).I) +
          riemannLiouvilleIntegral p.α 0 (fun s ↦
            wE k * (seihdrRhs p s (x s) k).E + wI k * (seihdrRhs p s (x s) k).I) t := fun k ↦ by
        have hE := isSEIHDRVolterraSolOn_E_eq hp le_rfl hx_sol ht ht k
        have hI := isSEIHDRVolterraSolOn_I_eq hp le_rfl hx_sol ht ht k
        let FE : ℝ → ℝ := fun s ↦ wE k * (seihdrRhs p s (x s) k).E
        let FI : ℝ → ℝ := fun s ↦ wI k * (seihdrRhs p s (x s) k).I
        have hE_cont : ContinuousOn FE (Icc 0 t) :=
          (continuousOn_const.fun_mul (continuousOn_city_rhsE hx_sol k)).mono Icc_subset_Ici_self
        have hI_cont : ContinuousOn FI (Icc 0 t) :=
          (continuousOn_const.fun_mul (continuousOn_city_rhsI hx_sol k)).mono Icc_subset_Ici_self
        have hadd := riemannLiouvilleIntegral_add (hE_cont.riemannLiouvilleIntegrable hp.hα_pos)
          (hI_cont.riemannLiouvilleIntegrable hp.hα_pos)
        change riemannLiouvilleIntegral p.α 0 (fun s ↦ FE s + FI s) t =
          riemannLiouvilleIntegral p.α 0 FE t + riemannLiouvilleIntegral p.α 0 FI t at hadd
        rw [hE, hI, mul_add, mul_add, riemannLiouvilleIntegral_mul_const,
          riemannLiouvilleIntegral_mul_const]
        change (wE k * (x₀ k).E + riemannLiouvilleIntegral p.α 0 FE t) +
            (wI k * (x₀ k).I + riemannLiouvilleIntegral p.α 0 FI t) =
          (wE k * (x₀ k).E + wI k * (x₀ k).I) +
            riemannLiouvilleIntegral p.α 0 (fun s ↦ FE s + FI s) t
        linarith [hadd]
      have hx_init0 : x 0 = x₀ := (isSEIHDRVolterraSolOn_iff.mp hx_sol).2.1
      have hu0_eq : u 0 = ∑ k, (wE k * (x₀ k).E + wI k * (x₀ k).I) := by simp [u, W, hx_init0]
      have hsum_cont : ∀ k ∈ (Finset.univ : Finset (Fin n)), ContinuousOn
          (fun s ↦ wE k * (seihdrRhs p s (x s) k).E + wI k * (seihdrRhs p s (x s) k).I)
          (Ici 0) := fun k _ ↦
        (continuousOn_const.fun_mul (continuousOn_city_rhsE hx_sol k)).fun_add
          (continuousOn_const.fun_mul (continuousOn_city_rhsI hx_sol k))
      calc u t = ∑ k, (wE k * (x t k).E + wI k * (x t k).I) := rfl
        _ = ∑ k, ((wE k * (x₀ k).E + wI k * (x₀ k).I) +
            riemannLiouvilleIntegral p.α 0 (fun s ↦
              wE k * (seihdrRhs p s (x s) k).E + wI k * (seihdrRhs p s (x s) k).I) t) :=
            Finset.sum_congr rfl fun k _ ↦ hterm k
        _ = u 0 + riemannLiouvilleIntegral p.α 0 h t := by
            rw [Finset.sum_add_distrib, hu0_eq,
              riemannLiouvilleIntegral_finset_sum hp.hα_pos Finset.univ hsum_cont]
    have hle : ∀ t ≥ 0, h t ≤ -c * u t := fun t ht ↦ by
      have hfoi_le : ∀ k : Fin n, forceOfInfection p (x t) k ≤
          ∑ j : Fin n, dfeInfectionMatrix p S_hi k j * ((x t j).E + (x t j).I) := fun k ↦ by
        rw [forceOfInfection_def]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hSk : (x t k).S ≤ S_hi k := (hS_le t ht k).trans (hx₀_S k)
        have hEj_nn := ((CityState.nonneg_iff _).mp (hnn t ht j).1).2.1
        have hIj_nn := ((CityState.nonneg_iff _).mp (hnn t ht j).1).2.2.1
        have hfrac : p.β k j * ((x t k).S * (x t j).I / p.N k +
            (x t k).S * (x t j).E / p.N k) =
            (p.β k j * (x t k).S / p.N k) * ((x t j).E + (x t j).I) := by ring
        rw [dfeInfectionMatrix_apply, hfrac]
        refine mul_le_mul_of_nonneg_right ?_ (add_nonneg hEj_nn hIj_nn)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hSk (hp.hβ_nonneg k j)) (hp.hN_pos k).le
      have hsum_le : h t ≤ ∑ k : Fin n,
          (wE k * (∑ j : Fin n, dfeInfectionMatrix p S_hi k j * ((x t j).E + (x t j).I) -
            p.μ₁ k * (x t k).E - p.r k * (x t k).E) +
           wI k * (p.r k * (x t k).E - p.δ k * (x t k).I - p.μ₂ k * (x t k).I)) :=
        Finset.sum_le_sum fun k _ ↦ by
          simp only [seihdrRhs_E, seihdrRhs_I]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (by linarith [hfoi_le k]) (hwE_pos k).le) le_rfl
      have hswap : (∑ k : Fin n,
          wE k * ∑ j : Fin n, dfeInfectionMatrix p S_hi k j * ((x t j).E + (x t j).I)) =
          ∑ j : Fin n, B j * ((x t j).E + (x t j).I) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [B]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hrearr : (∑ k : Fin n,
          (wE k * (∑ j : Fin n, dfeInfectionMatrix p S_hi k j * ((x t j).E + (x t j).I) -
            p.μ₁ k * (x t k).E - p.r k * (x t k).E) +
           wI k * (p.r k * (x t k).E - p.δ k * (x t k).I - p.μ₂ k * (x t k).I))) =
          ∑ j : Fin n,
            (-((p.μ₁ j + p.r j) / 2) * (x t j).E -
             ((p.δ j + p.μ₂ j) * (p.μ₁ j + p.r j) / (2 * p.r j)) * (x t j).I) := by
        simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hswap]
        simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcE := hcoeff_E j
        have hI_coeff : B j - wI j * (p.δ j + p.μ₂ j) =
            -((p.δ j + p.μ₂ j) * (p.μ₁ j + p.r j) / (2 * p.r j)) := by
          dsimp only [wI]
          have hδμ₂ : p.δ j + p.μ₂ j ≠ 0 := (add_pos (hp.hδ_pos j) (hp.hμ₂_pos j)).ne'
          field_simp [hδμ₂]; ring
        linear_combination (x t j).E * hcE + (x t j).I * hI_coeff
      have hfin : (∑ j : Fin n,
          (-((p.μ₁ j + p.r j) / 2) * (x t j).E -
           ((p.δ j + p.μ₂ j) * (p.μ₁ j + p.r j) / (2 * p.r j)) * (x t j).I)) ≤ -c * u t := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hEj_nn := ((CityState.nonneg_iff _).mp (hnn t ht j).1).2.1
        have hIj_nn := ((CityState.nonneg_iff _).mp (hnn t ht j).1).2.2.1
        nlinarith [hcE_bd j, hcI_bd j]
      exact hsum_le.trans (hrearr ▸ hfin)
    have hML_bd : ∀ t ≥ 0, u t ≤ u 0 * Real.mittagLefflerOne p.α (-c * t ^ p.α) :=
      volterra_le_mittagLefflerOne hp.hα_pos hp.hα_le hc_pos.le hu_cont hh_cont hvol hle
    have hu0_eq : u 0 = W x₀ := by simp [u, W, (isSEIHDRVolterraSolOn_iff.mp hx_sol).2.1]
    have hW_bd : ∀ t ≥ 0, W (x t) ≤ W x₀ := fun t ht ↦ by
      have hml_le : Real.mittagLefflerOne p.α (-c * t ^ p.α) ≤ 1 := by
        rw [show -c * t ^ p.α = -(c * t ^ p.α) by ring]
        exact mittagLefflerOne_neg_le_one hp.hα_pos hp.hα_le
          (mul_nonneg hc_pos.le (Real.rpow_nonneg ht _))
      have hW0_nn : 0 ≤ W x₀ := hu0_eq ▸ hu_nn 0 le_rfl
      calc W (x t) = u t := rfl
        _ ≤ u 0 * Real.mittagLefflerOne p.α (-c * t ^ p.α) := hML_bd t ht
        _ ≤ W x₀ * 1 := by rw [hu0_eq]; exact mul_le_mul_of_nonneg_left hml_le hW0_nn
        _ = W x₀ := mul_one _
    have hW_tend : Tendsto u atTop (𝓝 0) := by
      have hlim : Tendsto (fun t ↦ u 0 * Real.mittagLefflerOne p.α (-c * t ^ p.α))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_mittagLefflerOne_neg_atTop_zero hp.hα_pos hp.hα_le hc_pos).const_mul (u 0)
      refine squeeze_zero' ?_ ?_ hlim
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hu_nn t ht
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hML_bd t ht
    have hEI_tend : ∀ k : Fin n, Tendsto (fun t ↦ (x t k).E) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ (x t k).I) atTop (𝓝 0) := fun k ↦ by
      have hE : Tendsto (fun t ↦ (x t k).E) atTop (𝓝 0) := by
        have hlim : Tendsto (fun t ↦ u t / wE k) atTop (𝓝 0) := by
          simpa only [zero_div] using hW_tend.div_const (wE k)
        refine squeeze_zero' ?_ ?_ hlim
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using
            ((CityState.nonneg_iff _).mp (hnn t ht k).1).2.1
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          refine (le_div_iff₀ (hwE_pos k)).mpr ?_
          rw [mul_comm]
          have hterm : wE k * (x t k).E ≤ wE k * (x t k).E + wI k * (x t k).I :=
            le_add_of_nonneg_right (mul_nonneg (hwI_pos k).le
              ((CityState.nonneg_iff _).mp (hnn t ht k).1).2.2.1)
          have hsingle : wE k * (x t k).E + wI k * (x t k).I ≤ u t :=
            Finset.single_le_sum (f := fun j : Fin n ↦ wE j * (x t j).E + wI j * (x t j).I)
              (fun j _ ↦ by
                have hj := (CityState.nonneg_iff _).mp (hnn t ht j).1
                exact add_nonneg (mul_nonneg (hwE_pos j).le hj.2.1)
                  (mul_nonneg (hwI_pos j).le hj.2.2.1))
              (Finset.mem_univ k)
          exact hterm.trans hsingle
      have hI : Tendsto (fun t ↦ (x t k).I) atTop (𝓝 0) := by
        have hlim : Tendsto (fun t ↦ u t / wI k) atTop (𝓝 0) := by
          simpa only [zero_div] using hW_tend.div_const (wI k)
        refine squeeze_zero' ?_ ?_ hlim
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using
            ((CityState.nonneg_iff _).mp (hnn t ht k).1).2.2.1
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          refine (le_div_iff₀ (hwI_pos k)).mpr ?_
          rw [mul_comm]
          have hterm : wI k * (x t k).I ≤ wE k * (x t k).E + wI k * (x t k).I :=
            le_add_of_nonneg_left (mul_nonneg (hwE_pos k).le
              ((CityState.nonneg_iff _).mp (hnn t ht k).1).2.1)
          have hsingle : wE k * (x t k).E + wI k * (x t k).I ≤ u t :=
            Finset.single_le_sum (f := fun j : Fin n ↦ wE j * (x t j).E + wI j * (x t j).I)
              (fun j _ ↦ by
                have hj := (CityState.nonneg_iff _).mp (hnn t ht j).1
                exact add_nonneg (mul_nonneg (hwE_pos j).le hj.2.1)
                  (mul_nonneg (hwI_pos j).le hj.2.2.1))
              (Finset.mem_univ k)
          exact hterm.trans hsingle
      exact ⟨hE, hI⟩
    have hH_data : ∀ k : Fin n,
        (∀ t ≥ 0, (x t k).H ≤ (x₀ k).H + (p.δ k / (cH * wI k)) * W x₀) ∧
        Tendsto (fun t ↦ (x t k).H) atTop (𝓝 0) := fun k ↦ by
      let uH : ℝ → ℝ := fun t ↦ (x t k).H
      let hH : ℝ → ℝ := fun t ↦ (seihdrRhs p t (x t) k).H
      let gH : ℝ → ℝ := fun t ↦ p.δ k * (x t k).I
      have huH_cont : ContinuousOn uH (Ici 0) := continuousOn_city_H hx_sol k
      have hhH_cont : ContinuousOn hH (Ici 0) := continuousOn_city_rhsH hp hx_sol k
      have hgH_cont : ContinuousOn gH (Ici 0) :=
        continuousOn_const.fun_mul (continuousOn_city_I hx_sol k)
      have huH_nn : ∀ t ≥ 0, 0 ≤ uH t := fun t ht ↦
        ((CityState.nonneg_iff _).mp (hnn t ht k).1).2.2.2.1
      have hgH_nn : ∀ t ≥ 0, 0 ≤ gH t := fun t ht ↦
        mul_nonneg (hp.hδ_pos k).le ((CityState.nonneg_iff _).mp (hnn t ht k).1).2.2.1
      have hgH_bd_W : ∀ t ≥ 0, gH t ≤ p.δ k / wI k * W x₀ := fun t ht ↦ by
        have hI_le : (x t k).I ≤ W x₀ / wI k := (le_div_iff₀ (hwI_pos k)).mpr (by
          rw [mul_comm]
          have hterm : wI k * (x t k).I ≤ wE k * (x t k).E + wI k * (x t k).I :=
            le_add_of_nonneg_left (mul_nonneg (hwE_pos k).le
              ((CityState.nonneg_iff _).mp (hnn t ht k).1).2.1)
          have hsingle : wE k * (x t k).E + wI k * (x t k).I ≤ W (x t) :=
            Finset.single_le_sum (f := fun j : Fin n ↦ wE j * (x t j).E + wI j * (x t j).I)
              (fun j _ ↦ by
                have hj := (CityState.nonneg_iff _).mp (hnn t ht j).1
                exact add_nonneg (mul_nonneg (hwE_pos j).le hj.2.1)
                  (mul_nonneg (hwI_pos j).le hj.2.2.1))
              (Finset.mem_univ k)
          exact (hterm.trans hsingle).trans (hW_bd t ht))
        calc gH t = p.δ k * (x t k).I := rfl
          _ ≤ p.δ k * (W x₀ / wI k) := mul_le_mul_of_nonneg_left hI_le (hp.hδ_pos k).le
          _ = p.δ k / wI k * W x₀ := by ring
      have hgH_tend : Tendsto gH atTop (𝓝 0) := by
        simpa only [mul_zero] using (hEI_tend k).2.const_mul (p.δ k)
      have hH_vol : ∀ t ≥ 0, uH t = uH 0 + riemannLiouvilleIntegral p.α 0 hH t := fun t ht ↦ by
        have hx0_H : uH 0 = (x₀ k).H := by
          dsimp [uH]; rw [(isSEIHDRVolterraSolOn_iff.mp hx_sol).2.1]
        rw [hx0_H]
        exact isSEIHDRVolterraSolOn_H_eq hp le_rfl hx_sol ht ht k
      have hH_le : ∀ t ≥ 0, hH t ≤ -cH * uH t + gH t := fun t ht ↦ by
        dsimp only [hH, uH, gH]; rw [seihdrRhs_H]
        have hle_rate := mul_le_mul_of_nonneg_right (hH_rate t ht k) (huH_nn t ht)
        linarith
      have hM_nn : 0 ≤ p.δ k / wI k * W x₀ :=
        mul_nonneg (div_nonneg (hp.hδ_pos k).le (hwI_pos k).le) (hu0_eq ▸ hu_nn 0 le_rfl)
      have hH_lyap := volterra_le_init_add_div_of_sub_le hp.hα_pos hp.hα_le hcH hM_nn huH_cont
        hhH_cont hgH_cont (huH_nn 0 le_rfl) hgH_bd_W hH_vol hH_le
      have hH_tend := volterra_tendsto_zero_of_sub_le hp.hα_pos hp.hα_le hcH huH_cont hhH_cont
        hgH_cont huH_nn hgH_nn hgH_bd_W hgH_tend hH_vol hH_le
      refine ⟨fun t ht ↦ ?_, hH_tend⟩
      have hx0_H : uH 0 = (x₀ k).H := by
        dsimp [uH]; rw [(isSEIHDRVolterraSolOn_iff.mp hx_sol).2.1]
      have hdiv_eq : (p.δ k / wI k * W x₀) / cH = (p.δ k / (cH * wI k)) * W x₀ := by
        field_simp [hcH.ne', (hwI_pos k).ne']
      simpa only [uH, hx0_H, hdiv_eq] using hH_lyap t ht
    refine ⟨fun t ht ↦ by simpa only [hu0_eq] using hML_bd t ht, hW_bd,
      fun t ht k ↦ (hH_data k).1 t ht,
      fun k ↦ ⟨(hEI_tend k).1, (hEI_tend k).2, (hH_data k).2⟩⟩

/-- **Theorem 3.3 (Local neighborhood nonlinear stability around $E^0$, $0 < \alpha \le 1$)**:
given $S_0 \ge 0$ with $R_0(S_0) < 1$ and $\lambda_k(t) + \kappa_k(t) \ge c_H > 0$, there exists
$\delta > 0$ such that $R_0(S_0 + \delta) < 1$ and for all nonnegative initial states with
$S_k(0) \le S_{0,k} + \delta$ (including $S_k(0) > S_{0,k}$ near $E^0$), the infected
compartments $(E_k(t), I_k(t), H_k(t))$ along every global SEIHDR Volterra trajectory are both
Lyapunov stable around $(0, 0, 0)$ and converge to $(0, 0, 0)$ as $t \to \infty$. -/
theorem seihdr_dfe_neighborhood_infectedEIH_stability {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {S₀ : Fin n → ℝ} (hS₀ : ∀ k, 0 ≤ S₀ k)
    (hR0 : basicReproductionNumber p S₀ < 1) {cH : ℝ} (hcH : 0 < cH)
    (hH_rate : ∀ t ≥ (0 : ℝ), ∀ k : Fin n, cH ≤ p.lam k t + p.κ k t) :
    ∃ δ > (0 : ℝ), basicReproductionNumber p (fun k ↦ S₀ k + δ) < 1 ∧
      ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ),
        ∀ {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState},
          (∀ k, (x₀ k).Nonneg) → (∀ k, (x₀ k).S ≤ S₀ k + δ) →
          (∀ k, (x₀ k).E < η ∧ (x₀ k).I < η ∧ (x₀ k).H < η) →
          IsSEIHDRVolterraSolOn p (Ici 0) x₀ x →
          ∀ k : Fin n,
            (∀ t ≥ (0 : ℝ), (x t k).E < ε ∧ (x t k).I < ε ∧ (x t k).H < ε) ∧
            Tendsto (fun t ↦ (x t k).E) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ (x t k).I) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ (x t k).H) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hR0_δ⟩ := exists_pos_basicReproductionNumber_add_lt_one hp hS₀ hR0
  have hS_hi : ∀ k, 0 ≤ S₀ k + δ := fun k ↦ add_nonneg (hS₀ k) hδ.le
  obtain ⟨wE, wI, c, hwE_pos, hwI_pos, _, hmain⟩ :=
    seihdr_infectedEIH_tendsto_zero_of_S_le hp hS_hi hR0_δ hcH hH_rate
  refine ⟨δ, hδ, hR0_δ, fun ε hε ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨ε, hε, fun {x₀ x} _ _ _ _ k ↦ Fin.elim0 k⟩
  · have : NeZero n := ⟨hn.ne'⟩
    let w_sum : ℝ := ∑ j : Fin n, (wE j + wI j)
    have hw_sum_pos : 0 < w_sum := Finset.sum_pos
      (fun j _ ↦ add_pos (hwE_pos j) (hwI_pos j)) Finset.univ_nonempty
    let K_E : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ w_sum / wE k
    let K_I : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ w_sum / wI k
    let K_H : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ 1 + (p.δ k / (cH * wI k)) * w_sum
    have hKE_pos : 0 < K_E :=
      (div_pos hw_sum_pos (hwE_pos ⟨0, hn⟩)).trans_le
        (Finset.le_sup' (f := fun j ↦ w_sum / wE j) (Finset.mem_univ ⟨0, hn⟩))
    have hKI_pos : 0 < K_I :=
      (div_pos hw_sum_pos (hwI_pos ⟨0, hn⟩)).trans_le
        (Finset.le_sup' (f := fun j ↦ w_sum / wI j) (Finset.mem_univ ⟨0, hn⟩))
    have hKH_pos : 0 < K_H := by
      have hterm : 0 < 1 + (p.δ ⟨0, hn⟩ / (cH * wI ⟨0, hn⟩)) * w_sum :=
        add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (div_nonneg (hp.hδ_pos ⟨0, hn⟩).le (mul_pos hcH (hwI_pos ⟨0, hn⟩)).le)
            hw_sum_pos.le)
      exact hterm.trans_le
        (Finset.le_sup' (f := fun j ↦ 1 + (p.δ j / (cH * wI j)) * w_sum)
          (Finset.mem_univ ⟨0, hn⟩))
    let K : ℝ := max K_E (max K_I K_H)
    have hK_pos : 0 < K := lt_max_iff.mpr (Or.inl hKE_pos)
    refine ⟨ε / K, div_pos hε hK_pos, fun {x₀ x} hx₀ hx₀_S hx₀_lt hx_sol k ↦ ?_⟩
    obtain ⟨_, hW_bd, hH_bd, htend⟩ := hmain hx₀ hx₀_S hx_sol
    have hnn := seihdr_nonneg_of_isSEIHDRVolterraSolOn hp hx₀ hx_sol
    have hW_lt : (∑ j : Fin n, (wE j * (x₀ j).E + wI j * (x₀ j).I)) < w_sum * (ε / K) := by
      dsimp only [w_sum]; rw [Finset.sum_mul]
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
      have hEj_lt := (hx₀_lt j).1; have hIj_lt := (hx₀_lt j).2.1
      rw [add_mul]
      exact add_lt_add (mul_lt_mul_of_pos_left hEj_lt (hwE_pos j))
        (mul_lt_mul_of_pos_left hIj_lt (hwI_pos j))
    refine ⟨fun t ht ↦ ?_, (htend k).1, (htend k).2.1, (htend k).2.2⟩
    have hsingle : wE k * (x t k).E + wI k * (x t k).I ≤
        ∑ j : Fin n, (wE j * (x t j).E + wI j * (x t j).I) :=
      Finset.single_le_sum (f := fun j : Fin n ↦ wE j * (x t j).E + wI j * (x t j).I)
        (fun j _ ↦ by
          have hj := (CityState.nonneg_iff _).mp (hnn t ht j).1
          exact add_nonneg (mul_nonneg (hwE_pos j).le hj.2.1)
            (mul_nonneg (hwI_pos j).le hj.2.2.1))
        (Finset.mem_univ k)
    have hEk_le : (x t k).E ≤ (∑ j, (wE j * (x₀ j).E + wI j * (x₀ j).I)) / wE k := by
      refine (le_div_iff₀ (hwE_pos k)).mpr ?_
      rw [mul_comm]
      have hterm : wE k * (x t k).E ≤ wE k * (x t k).E + wI k * (x t k).I :=
        le_add_of_nonneg_right (mul_nonneg (hwI_pos k).le
          ((CityState.nonneg_iff _).mp (hnn t ht k).1).2.2.1)
      exact (hterm.trans hsingle).trans (hW_bd t ht)
    have hIk_le : (x t k).I ≤ (∑ j, (wE j * (x₀ j).E + wI j * (x₀ j).I)) / wI k := by
      refine (le_div_iff₀ (hwI_pos k)).mpr ?_
      rw [mul_comm]
      have hterm : wI k * (x t k).I ≤ wE k * (x t k).E + wI k * (x t k).I :=
        le_add_of_nonneg_left (mul_nonneg (hwE_pos k).le
          ((CityState.nonneg_iff _).mp (hnn t ht k).1).2.1)
      exact (hterm.trans hsingle).trans (hW_bd t ht)
    have hKE_le : w_sum / wE k ≤ K :=
      (Finset.le_sup' (f := fun j ↦ w_sum / wE j) (Finset.mem_univ k)).trans (le_max_left _ _)
    have hKI_le : w_sum / wI k ≤ K :=
      (Finset.le_sup' (f := fun j ↦ w_sum / wI j) (Finset.mem_univ k)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hKH_le : 1 + (p.δ k / (cH * wI k)) * w_sum ≤ K :=
      (Finset.le_sup' (f := fun j ↦ 1 + (p.δ j / (cH * wI j)) * w_sum)
        (Finset.mem_univ k)).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hE_lt : (x t k).E < ε := by
      calc (x t k).E ≤ (∑ j, (wE j * (x₀ j).E + wI j * (x₀ j).I)) / wE k := hEk_le
        _ < (w_sum * (ε / K)) / wE k := div_lt_div_of_pos_right hW_lt (hwE_pos k)
        _ = (w_sum / wE k) * (ε / K) := by ring
        _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_right hKE_le (div_pos hε hK_pos).le
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    have hI_lt : (x t k).I < ε := by
      calc (x t k).I ≤ (∑ j, (wE j * (x₀ j).E + wI j * (x₀ j).I)) / wI k := hIk_le
        _ < (w_sum * (ε / K)) / wI k := div_lt_div_of_pos_right hW_lt (hwI_pos k)
        _ = (w_sum / wI k) * (ε / K) := by ring
        _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_right hKI_le (div_pos hε hK_pos).le
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    have hH_lt : (x t k).H < ε := by
      have hfac_nn : 0 ≤ p.δ k / (cH * wI k) :=
        div_nonneg (hp.hδ_pos k).le (mul_pos hcH (hwI_pos k)).le
      calc (x t k).H ≤ (x₀ k).H + (p.δ k / (cH * wI k)) *
            ∑ j, (wE j * (x₀ j).E + wI j * (x₀ j).I) := hH_bd t ht k
        _ < ε / K + (p.δ k / (cH * wI k)) * (w_sum * (ε / K)) := by
            refine add_lt_add_of_lt_of_le (hx₀_lt k).2.2 ?_
            exact mul_le_mul_of_nonneg_left hW_lt.le hfac_nn
        _ = (1 + (p.δ k / (cH * wI k)) * w_sum) * (ε / K) := by ring
        _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_right hKH_le (div_pos hε hK_pos).le
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    exact ⟨hE_lt, hI_lt, hH_lt⟩

end CoupledNonlinearStability

section IsolatedCityNonlinearStability

/-- **Remark 3.1 (Nonlinear stability of an isolated city $k_0$, $0 < \alpha \le 1$)**:
if city $k_0$ receives zero cross-city transmission ($\beta_{k_0 j} = 0$ for $j \ne k_0$), its
reproduction number at $S_{\mathrm{hi}}$ is strictly below $1$, and
$\lambda_{k_0}(t) + \kappa_{k_0}(t) \ge c_H > 0$, then along every genuine global SEIHDR
Volterra solution with $S_{k_0}(0) \le S_{\mathrm{hi}}$, $(E_{k_0}(t), I_{k_0}(t), H_{k_0}(t))$
obeys Mittag-Leffler decay, uniform Lyapunov bounds, and $(E_{k_0}(t), I_{k_0}(t), H_{k_0}(t)) \to
(0, 0, 0)$ (regardless of coupling among other cities). -/
theorem seihdr_isolatedCity_infectedEIH_stability {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) (k₀ : Fin n) (hiso : ∀ j : Fin n, j ≠ k₀ → p.β k₀ j = 0)
    {S_hi : ℝ} (hS_hi : 0 ≤ S_hi) (hR0 : isolatedCityR0 p (fun _ ↦ S_hi) k₀ < 1)
    {cH : ℝ} (hcH : 0 < cH) (hH_rate : ∀ t ≥ (0 : ℝ), cH ≤ p.lam k₀ t + p.κ k₀ t) :
    ∃ (wI c : ℝ), 0 < wI ∧ 0 < c ∧
      ∀ {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState},
        (∀ k, (x₀ k).Nonneg) → (x₀ k₀).S ≤ S_hi →
        IsSEIHDRVolterraSolOn p (Ici 0) x₀ x →
        let W : CityState → ℝ := fun z ↦ z.E + wI * z.I
        (∀ t ≥ 0, W (x t k₀) ≤ W (x₀ k₀) * Real.mittagLefflerOne p.α (-c * t ^ p.α)) ∧
        (∀ t ≥ 0, W (x t k₀) ≤ W (x₀ k₀)) ∧
        (∀ t ≥ 0, (x t k₀).H ≤ (x₀ k₀).H + (p.δ k₀ / (cH * wI)) * W (x₀ k₀)) ∧
        (Tendsto (fun t ↦ (x t k₀).E) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ (x t k₀).I) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ (x t k₀).H) atTop (𝓝 0)) := by
  let B₀ : ℝ := p.β k₀ k₀ * S_hi / p.N k₀
  have hB₀_nn : 0 ≤ B₀ := div_nonneg (mul_nonneg (hp.hβ_nonneg k₀ k₀) hS_hi) (hp.hN_pos k₀).le
  have hδμ₂ : 0 < p.δ k₀ + p.μ₂ k₀ := add_pos (hp.hδ_pos k₀) (hp.hμ₂_pos k₀)
  have hr : 0 < p.r k₀ := hp.hr_pos k₀
  have hB₀_lt : B₀ * (p.δ k₀ + p.μ₂ k₀ + p.r k₀) <
      (p.δ k₀ + p.μ₂ k₀) * (p.μ₁ k₀ + p.r k₀) := by
    rw [isolatedCityR0_apply] at hR0
    have hden : 0 < (p.δ k₀ + p.μ₂ k₀) * (p.μ₁ k₀ + p.r k₀) * p.N k₀ :=
      mul_pos (mul_pos hδμ₂ (add_pos (hp.hμ₁_pos k₀) hr)) (hp.hN_pos k₀)
    have h1 := (div_lt_one hden).mp hR0
    calc B₀ * (p.δ k₀ + p.μ₂ k₀ + p.r k₀)
        = (p.β k₀ k₀ * S_hi * (p.δ k₀ + p.μ₂ k₀ + p.r k₀)) / p.N k₀ := by dsimp [B₀]; ring
      _ < ((p.δ k₀ + p.μ₂ k₀) * (p.μ₁ k₀ + p.r k₀) * p.N k₀) / p.N k₀ :=
          div_lt_div_of_pos_right h1 (hp.hN_pos k₀)
      _ = (p.δ k₀ + p.μ₂ k₀) * (p.μ₁ k₀ + p.r k₀) := by field_simp [(hp.hN_pos k₀).ne']
  let lo : ℝ := B₀ / (p.δ k₀ + p.μ₂ k₀)
  let hi : ℝ := ((p.μ₁ k₀ + p.r k₀) - B₀) / p.r k₀
  have hlo_nn : 0 ≤ lo := div_nonneg hB₀_nn hδμ₂.le
  have hlo_lt_hi : lo < hi := by
    rw [← sub_pos]
    have hgap : hi - lo =
        ((p.δ k₀ + p.μ₂ k₀) * (p.μ₁ k₀ + p.r k₀) - B₀ * (p.δ k₀ + p.μ₂ k₀ + p.r k₀)) /
          (p.r k₀ * (p.δ k₀ + p.μ₂ k₀)) := by
      dsimp only [lo, hi]; field_simp [hr.ne', hδμ₂.ne']; ring
    rw [hgap]
    exact div_pos (sub_pos.mpr hB₀_lt) (mul_pos hr hδμ₂)
  let wI : ℝ := (lo + hi) / 2
  have hwI_pos : 0 < wI := by dsimp only [wI]; linarith
  let cE : ℝ := ((hi - lo) / 2) * p.r k₀
  let cI_raw : ℝ := ((hi - lo) / 2) * (p.δ k₀ + p.μ₂ k₀)
  let cI : ℝ := cI_raw / wI
  let c : ℝ := min cE cI
  have hcE_pos : 0 < cE := mul_pos (half_pos (sub_pos.mpr hlo_lt_hi)) hr
  have hcI_raw_pos : 0 < cI_raw := mul_pos (half_pos (sub_pos.mpr hlo_lt_hi)) hδμ₂
  have hcI_pos : 0 < cI := div_pos hcI_raw_pos hwI_pos
  have hc_pos : 0 < c := lt_min hcE_pos hcI_pos
  have hcoeff_E : B₀ - (p.μ₁ k₀ + p.r k₀) + wI * p.r k₀ = -cE := by
    dsimp only [wI, cE, hi]; field_simp [hr.ne']; ring
  have hcoeff_I : B₀ - wI * (p.δ k₀ + p.μ₂ k₀) = -cI_raw := by
    dsimp only [wI, cI_raw, lo]; field_simp [hδμ₂.ne']; ring
  refine ⟨wI, c, hwI_pos, hc_pos, fun {x₀ x} hx₀ hx₀_S hx_sol ↦ ?_⟩
  dsimp only
  have hnn := seihdr_nonneg_of_isSEIHDRVolterraSolOn hp hx₀ hx_sol
  have hS_le := seihdr_S_le_init_of_isSEIHDRVolterraSolOn hp hx₀ hx_sol
  let W : CityState → ℝ := fun z ↦ z.E + wI * z.I
  let u : ℝ → ℝ := fun t ↦ W (x t k₀)
  let h : ℝ → ℝ := fun t ↦ (seihdrRhs p t (x t) k₀).E + wI * (seihdrRhs p t (x t) k₀).I
  have hu_cont : ContinuousOn u (Ici 0) :=
    (continuousOn_city_E hx_sol k₀).fun_add
      (continuousOn_const.fun_mul (continuousOn_city_I hx_sol k₀))
  have hh_cont : ContinuousOn h (Ici 0) :=
    (continuousOn_city_rhsE hx_sol k₀).fun_add
      (continuousOn_const.fun_mul (continuousOn_city_rhsI hx_sol k₀))
  have hu_nn : ∀ t ≥ 0, 0 ≤ u t := fun t ht ↦ by
    have hknn := (CityState.nonneg_iff _).mp (hnn t ht k₀).1
    exact add_nonneg hknn.2.1 (mul_nonneg hwI_pos.le hknn.2.2.1)
  have hvol : ∀ t ≥ 0, u t = u 0 + riemannLiouvilleIntegral p.α 0 h t := fun t ht ↦ by
    have hE := isSEIHDRVolterraSolOn_E_eq hp le_rfl hx_sol ht ht k₀
    have hI := isSEIHDRVolterraSolOn_I_eq hp le_rfl hx_sol ht ht k₀
    let FE : ℝ → ℝ := fun s ↦ (seihdrRhs p s (x s) k₀).E
    let FI : ℝ → ℝ := fun s ↦ wI * (seihdrRhs p s (x s) k₀).I
    have hE_cont : ContinuousOn FE (Icc 0 t) :=
      (continuousOn_city_rhsE hx_sol k₀).mono Icc_subset_Ici_self
    have hI_cont : ContinuousOn FI (Icc 0 t) :=
      (continuousOn_const.fun_mul (continuousOn_city_rhsI hx_sol k₀)).mono Icc_subset_Ici_self
    have hadd := riemannLiouvilleIntegral_add (hE_cont.riemannLiouvilleIntegrable hp.hα_pos)
      (hI_cont.riemannLiouvilleIntegrable hp.hα_pos)
    change riemannLiouvilleIntegral p.α 0 h t =
      riemannLiouvilleIntegral p.α 0 FE t + riemannLiouvilleIntegral p.α 0 FI t at hadd
    have hx0_eq : u 0 = (x₀ k₀).E + wI * (x₀ k₀).I := by
      dsimp [u, W]; rw [(isSEIHDRVolterraSolOn_iff.mp hx_sol).2.1]
    rw [hx0_eq]; dsimp only [u, W]
    rw [hE, hI, mul_add, riemannLiouvilleIntegral_mul_const]
    change (x₀ k₀).E + riemannLiouvilleIntegral p.α 0 FE t +
        (wI * (x₀ k₀).I + riemannLiouvilleIntegral p.α 0 FI t) =
      (x₀ k₀).E + wI * (x₀ k₀).I + riemannLiouvilleIntegral p.α 0 h t
    linarith [hadd]
  have hle : ∀ t ≥ 0, h t ≤ -c * u t := fun t ht ↦ by
    have hfoi : forceOfInfection p (x t) k₀ ≤ B₀ * ((x t k₀).E + (x t k₀).I) := by
      rw [forceOfInfection_def, Finset.sum_eq_single k₀
        (fun j _ hj ↦ by simp [hiso j hj]) (fun hk₀ ↦ (hk₀ (Finset.mem_univ k₀)).elim)]
      have hSk₀ : (x t k₀).S ≤ S_hi := (hS_le t ht k₀).trans hx₀_S
      have hEk₀_nn := ((CityState.nonneg_iff _).mp (hnn t ht k₀).1).2.1
      have hIk₀_nn := ((CityState.nonneg_iff _).mp (hnn t ht k₀).1).2.2.1
      have hfrac : p.β k₀ k₀ * ((x t k₀).S * (x t k₀).I / p.N k₀ +
          (x t k₀).S * (x t k₀).E / p.N k₀) =
          (p.β k₀ k₀ * (x t k₀).S / p.N k₀) * ((x t k₀).E + (x t k₀).I) := by ring
      rw [hfrac]
      refine mul_le_mul_of_nonneg_right ?_ (add_nonneg hEk₀_nn hIk₀_nn)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSk₀ (hp.hβ_nonneg k₀ k₀)) (hp.hN_pos k₀).le
    have hEk₀_nn := ((CityState.nonneg_iff _).mp (hnn t ht k₀).1).2.1
    have hIk₀_nn := ((CityState.nonneg_iff _).mp (hnn t ht k₀).1).2.2.1
    have hcE_bd : c ≤ cE := min_le_left cE cI
    have hcI_bd : c * wI ≤ cI_raw := (le_div_iff₀ hwI_pos).mp (min_le_right cE cI)
    have hrhs_le : h t ≤ (B₀ - (p.μ₁ k₀ + p.r k₀) + wI * p.r k₀) * (x t k₀).E +
        (B₀ - wI * (p.δ k₀ + p.μ₂ k₀)) * (x t k₀).I := by
      dsimp only [h]; simp only [seihdrRhs_E, seihdrRhs_I]; linarith [hfoi]
    rw [hcoeff_E, hcoeff_I] at hrhs_le
    have hstep3 : -cE * (x t k₀).E + -cI_raw * (x t k₀).I ≤ -c * u t := by
      dsimp only [u, W]
      nlinarith [hcE_bd, hcI_bd]
    exact hrhs_le.trans hstep3
  have hML_bd := volterra_le_mittagLefflerOne hp.hα_pos hp.hα_le hc_pos.le hu_cont hh_cont hvol hle
  have hu0_eq : u 0 = W (x₀ k₀) := by dsimp [u, W]; rw [(isSEIHDRVolterraSolOn_iff.mp hx_sol).2.1]
  have hW_bd : ∀ t ≥ 0, W (x t k₀) ≤ W (x₀ k₀) := fun t ht ↦ by
    have hml_le : Real.mittagLefflerOne p.α (-c * t ^ p.α) ≤ 1 := by
      rw [show -c * t ^ p.α = -(c * t ^ p.α) by ring]
      exact mittagLefflerOne_neg_le_one hp.hα_pos hp.hα_le
        (mul_nonneg hc_pos.le (Real.rpow_nonneg ht _))
    have hW0_nn : 0 ≤ W (x₀ k₀) := hu0_eq ▸ hu_nn 0 le_rfl
    calc W (x t k₀) = u t := rfl
      _ ≤ u 0 * Real.mittagLefflerOne p.α (-c * t ^ p.α) := hML_bd t ht
      _ ≤ W (x₀ k₀) * 1 := by rw [hu0_eq]; exact mul_le_mul_of_nonneg_left hml_le hW0_nn
      _ = W (x₀ k₀) := mul_one _
  have hW_tend : Tendsto u atTop (𝓝 0) := by
    have hlim : Tendsto (fun t ↦ u 0 * Real.mittagLefflerOne p.α (-c * t ^ p.α))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_mittagLefflerOne_neg_atTop_zero hp.hα_pos hp.hα_le hc_pos).const_mul (u 0)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hu_nn t ht
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hML_bd t ht
  have hE_tend : Tendsto (fun t ↦ (x t k₀).E) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hW_tend
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using
        ((CityState.nonneg_iff _).mp (hnn t ht k₀).1).2.1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using
        le_add_of_nonneg_right (mul_nonneg hwI_pos.le
          ((CityState.nonneg_iff _).mp (hnn t ht k₀).1).2.2.1)
  have hI_tend : Tendsto (fun t ↦ (x t k₀).I) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t ↦ u t / wI) atTop (𝓝 0) := by
      simpa only [zero_div] using hW_tend.div_const wI
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using
        ((CityState.nonneg_iff _).mp (hnn t ht k₀).1).2.2.1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      refine (le_div_iff₀ hwI_pos).mpr ?_
      rw [mul_comm]
      exact le_add_of_nonneg_left ((CityState.nonneg_iff _).mp (hnn t ht k₀).1).2.1
  let uH : ℝ → ℝ := fun t ↦ (x t k₀).H
  let hH : ℝ → ℝ := fun t ↦ (seihdrRhs p t (x t) k₀).H
  let gH : ℝ → ℝ := fun t ↦ p.δ k₀ * (x t k₀).I
  have huH_cont : ContinuousOn uH (Ici 0) := continuousOn_city_H hx_sol k₀
  have hhH_cont : ContinuousOn hH (Ici 0) := continuousOn_city_rhsH hp hx_sol k₀
  have hgH_cont : ContinuousOn gH (Ici 0) :=
    continuousOn_const.fun_mul (continuousOn_city_I hx_sol k₀)
  have huH_nn : ∀ t ≥ 0, 0 ≤ uH t := fun t ht ↦
    ((CityState.nonneg_iff _).mp (hnn t ht k₀).1).2.2.2.1
  have hgH_nn : ∀ t ≥ 0, 0 ≤ gH t := fun t ht ↦
    mul_nonneg (hp.hδ_pos k₀).le ((CityState.nonneg_iff _).mp (hnn t ht k₀).1).2.2.1
  have hgH_bd : ∀ t ≥ 0, gH t ≤ p.δ k₀ / wI * W (x₀ k₀) := fun t ht ↦ by
    have hI_le : (x t k₀).I ≤ W (x₀ k₀) / wI := (le_div_iff₀ hwI_pos).mpr (by
      rw [mul_comm]
      exact (le_add_of_nonneg_left ((CityState.nonneg_iff _).mp (hnn t ht k₀).1).2.1).trans
        (hW_bd t ht))
    calc gH t = p.δ k₀ * (x t k₀).I := rfl
      _ ≤ p.δ k₀ * (W (x₀ k₀) / wI) := mul_le_mul_of_nonneg_left hI_le (hp.hδ_pos k₀).le
      _ = p.δ k₀ / wI * W (x₀ k₀) := by ring
  have hgH_tend : Tendsto gH atTop (𝓝 0) := by
    simpa only [mul_zero] using hI_tend.const_mul (p.δ k₀)
  have hH_vol : ∀ t ≥ 0, uH t = uH 0 + riemannLiouvilleIntegral p.α 0 hH t := fun t ht ↦ by
    have hx0_H : uH 0 = (x₀ k₀).H := by dsimp [uH]; rw [(isSEIHDRVolterraSolOn_iff.mp hx_sol).2.1]
    rw [hx0_H]
    exact isSEIHDRVolterraSolOn_H_eq hp le_rfl hx_sol ht ht k₀
  have hH_le : ∀ t ≥ 0, hH t ≤ -cH * uH t + gH t := fun t ht ↦ by
    dsimp only [hH, uH, gH]; rw [seihdrRhs_H]
    linarith [mul_le_mul_of_nonneg_right (hH_rate t ht) (huH_nn t ht)]
  have hM_nn : 0 ≤ p.δ k₀ / wI * W (x₀ k₀) :=
    mul_nonneg (div_nonneg (hp.hδ_pos k₀).le hwI_pos.le) (hu0_eq ▸ hu_nn 0 le_rfl)
  have hH_lyap := volterra_le_init_add_div_of_sub_le hp.hα_pos hp.hα_le hcH hM_nn huH_cont
    hhH_cont hgH_cont (huH_nn 0 le_rfl) hgH_bd hH_vol hH_le
  have hH_tend := volterra_tendsto_zero_of_sub_le hp.hα_pos hp.hα_le hcH huH_cont hhH_cont
    hgH_cont huH_nn hgH_nn hgH_bd hgH_tend hH_vol hH_le
  refine ⟨fun t ht ↦ by simpa only [hu0_eq] using hML_bd t ht, hW_bd, fun t ht ↦ ?_,
    hE_tend, hI_tend, hH_tend⟩
  have hx0_H : uH 0 = (x₀ k₀).H := by dsimp [uH]; rw [(isSEIHDRVolterraSolOn_iff.mp hx_sol).2.1]
  have hdiv_eq : (p.δ k₀ / wI * W (x₀ k₀)) / cH = (p.δ k₀ / (cH * wI)) * W (x₀ k₀) := by
    field_simp [hcH.ne', hwI_pos.ne']
  simpa only [uH, hx0_H, hdiv_eq] using hH_lyap t ht

/-- **Remark 3.1 (Local neighborhood nonlinear stability for an isolated city,
$0 < \alpha \le 1$)**: when $\beta_{k_0 j} = 0$ ($j \ne k_0$) and $R_0^{k_0}(S_{0,k_0}) < 1$,
there exists $\delta > 0$ such that $R_0^{k_0}(S_{0,k_0} + \delta) < 1$ and every nonnegative
SEIHDR solution with $S_{k_0}(0) \le S_{0,k_0} + \delta$ exhibits Lyapunov stability and
convergence $(E_{k_0}(t), I_{k_0}(t), H_{k_0}(t)) \to (0, 0, 0)$. -/
theorem seihdr_isolatedCity_neighborhood_infectedEIH_stability {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) (k₀ : Fin n) (hiso : ∀ j : Fin n, j ≠ k₀ → p.β k₀ j = 0)
    {S₀ : Fin n → ℝ} (hS₀ : 0 ≤ S₀ k₀) (hR0 : isolatedCityR0 p S₀ k₀ < 1)
    {cH : ℝ} (hcH : 0 < cH) (hH_rate : ∀ t ≥ (0 : ℝ), cH ≤ p.lam k₀ t + p.κ k₀ t) :
    ∃ δ > (0 : ℝ), isolatedCityR0 p (fun _ ↦ S₀ k₀ + δ) k₀ < 1 ∧
      ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ),
        ∀ {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState},
          (∀ k, (x₀ k).Nonneg) → (x₀ k₀).S ≤ S₀ k₀ + δ →
          (x₀ k₀).E < η ∧ (x₀ k₀).I < η ∧ (x₀ k₀).H < η →
          IsSEIHDRVolterraSolOn p (Ici 0) x₀ x →
          (∀ t ≥ (0 : ℝ), (x t k₀).E < ε ∧ (x t k₀).I < ε ∧ (x t k₀).H < ε) ∧
          Tendsto (fun t ↦ (x t k₀).E) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ (x t k₀).I) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ (x t k₀).H) atTop (𝓝 0) := by
  let p1 : ℝ := p.β k₀ k₀ * (p.δ k₀ + p.μ₂ k₀ + p.r k₀) /
    ((p.δ k₀ + p.μ₂ k₀) * (p.μ₁ k₀ + p.r k₀) * p.N k₀)
  have hp1_nn : 0 ≤ p1 := by
    have hsum_pos : 0 < p.δ k₀ + p.μ₂ k₀ + p.r k₀ :=
      add_pos (add_pos (hp.hδ_pos k₀) (hp.hμ₂_pos k₀)) (hp.hr_pos k₀)
    have hnum := mul_nonneg (hp.hβ_nonneg k₀ k₀) hsum_pos.le
    have hden := mul_pos (mul_pos (add_pos (hp.hδ_pos k₀) (hp.hμ₂_pos k₀))
      (add_pos (hp.hμ₁_pos k₀) (hp.hr_pos k₀))) (hp.hN_pos k₀)
    exact div_nonneg hnum hden.le
  have hR0_eq : ∀ s : ℝ, isolatedCityR0 p (fun _ ↦ s) k₀ = p1 * s := fun s ↦ by
    rw [isolatedCityR0_apply]; dsimp [p1]; ring
  have hR0_val : p1 * S₀ k₀ < 1 := by
    have h := hR0; rw [isolatedCityR0_apply] at h
    simpa [p1, mul_div_assoc', mul_assoc, mul_comm, mul_left_comm] using h
  let δ : ℝ := (1 - p1 * S₀ k₀) / (2 * (p1 + 1))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hR0_val) (by linarith)
  have hR0_δ : isolatedCityR0 p (fun _ ↦ S₀ k₀ + δ) k₀ < 1 := by
    rw [hR0_eq, mul_add]
    have hp1δ : p1 * δ ≤ (1 - p1 * S₀ k₀) / 2 := by
      dsimp only [δ]
      have hmul : p1 * ((1 - p1 * S₀ k₀) / (2 * (p1 + 1))) =
          (p1 / (p1 + 1)) * ((1 - p1 * S₀ k₀) / 2) := by
        field_simp [(by linarith : p1 + 1 ≠ 0)]
      rw [hmul]
      exact mul_le_of_le_one_left (div_nonneg (sub_pos.mpr hR0_val).le zero_le_two)
        ((div_le_one (by linarith)).mpr (by linarith))
    linarith
  obtain ⟨wI, c, hwI_pos, _, hmain⟩ := seihdr_isolatedCity_infectedEIH_stability hp k₀ hiso
    (add_nonneg hS₀ hδ.le) hR0_δ hcH hH_rate
  refine ⟨δ, hδ, hR0_δ, fun ε hε ↦ ?_⟩
  let K : ℝ := max (1 + wI) (max ((1 + wI) / wI) (1 + (p.δ k₀ / (cH * wI)) * (1 + wI)))
  have hK_pos : 0 < K := lt_max_iff.mpr (Or.inl (by linarith))
  refine ⟨ε / K, div_pos hε hK_pos, fun {x₀ x} hx₀ hx₀_S hx₀_lt hx_sol ↦ ?_⟩
  obtain ⟨_, hW_bd, hH_bd, hE_t, hI_t, hH_t⟩ := hmain hx₀ hx₀_S hx_sol
  have hnn := seihdr_nonneg_of_isSEIHDRVolterraSolOn hp hx₀ hx_sol
  have hW_lt : (x₀ k₀).E + wI * (x₀ k₀).I < (1 + wI) * (ε / K) := by
    nlinarith [hx₀_lt.1, hx₀_lt.2.1]
  refine ⟨fun t ht ↦ ?_, hE_t, hI_t, hH_t⟩
  have hEk₀_nn := ((CityState.nonneg_iff _).mp (hnn t ht k₀).1).2.1
  have hIk₀_nn := ((CityState.nonneg_iff _).mp (hnn t ht k₀).1).2.2.1
  have hE_lt : (x t k₀).E < ε := by
    have h1 : (x t k₀).E ≤ (x₀ k₀).E + wI * (x₀ k₀).I :=
      (le_add_of_nonneg_right (mul_nonneg hwI_pos.le hIk₀_nn)).trans (hW_bd t ht)
    have hK1 : 1 + wI ≤ K := le_max_left _ _
    calc (x t k₀).E < (1 + wI) * (ε / K) := h1.trans_lt hW_lt
      _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_right hK1 (div_pos hε hK_pos).le
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  have hI_lt : (x t k₀).I < ε := by
    have h1 : (x t k₀).I ≤ ((x₀ k₀).E + wI * (x₀ k₀).I) / wI :=
      (le_div_iff₀ hwI_pos).mpr (by rw [mul_comm]; exact
        (le_add_of_nonneg_left hEk₀_nn).trans (hW_bd t ht))
    have hK2 : (1 + wI) / wI ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    calc (x t k₀).I < ((1 + wI) * (ε / K)) / wI :=
          h1.trans_lt (div_lt_div_of_pos_right hW_lt hwI_pos)
      _ = ((1 + wI) / wI) * (ε / K) := by ring
      _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_right hK2 (div_pos hε hK_pos).le
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  have hH_lt : (x t k₀).H < ε := by
    have hfac_nn : 0 ≤ p.δ k₀ / (cH * wI) := div_nonneg (hp.hδ_pos k₀).le (mul_pos hcH hwI_pos).le
    have hK3 : 1 + (p.δ k₀ / (cH * wI)) * (1 + wI) ≤ K :=
      (le_max_right _ _).trans (le_max_right _ _)
    calc (x t k₀).H ≤ (x₀ k₀).H + (p.δ k₀ / (cH * wI)) * ((x₀ k₀).E + wI * (x₀ k₀).I) :=
          hH_bd t ht
      _ < ε / K + (p.δ k₀ / (cH * wI)) * ((1 + wI) * (ε / K)) :=
          add_lt_add_of_lt_of_le hx₀_lt.2.2 (mul_le_mul_of_nonneg_left hW_lt.le hfac_nn)
      _ = (1 + (p.δ k₀ / (cH * wI)) * (1 + wI)) * (ε / K) := by ring
      _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_right hK3 (div_pos hε hK_pos).le
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  exact ⟨hE_lt, hI_lt, hH_lt⟩

/-- **Remark 3.1 (Decoupled-network nonlinear trajectory stability, $0 < \alpha \le 1$)**:
for a fully decoupled network ($\beta_{kj} = 0$ for $k \ne j$, $n \ge 1$) with $R_0(S_0) =
\max_k R_0^k < 1$ and uniform hospitalization exit lower bound $c_H > 0$, there exists
$\delta > 0$ such that every nonnegative SEIHDR solution with $S_k(0) \le S_{0,k} + \delta$
has Lyapunov stability and $(E_k(t), I_k(t), H_k(t)) \to (0, 0, 0)$ in every city $k$. -/
theorem seihdr_decoupled_infectedEIH_stability {n : ℕ} [NeZero n] {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) (hdec : ∀ k j : Fin n, k ≠ j → p.β k j = 0)
    {S₀ : Fin n → ℝ} (hS₀ : ∀ k, 0 ≤ S₀ k)
    (hR0 : basicReproductionNumber p S₀ < 1) {cH : ℝ} (hcH : 0 < cH)
    (hH_rate : ∀ t ≥ (0 : ℝ), ∀ k : Fin n, cH ≤ p.lam k t + p.κ k t) :
    ∃ δ > (0 : ℝ), (∀ k, isolatedCityR0 p (fun _ ↦ S₀ k + δ) k < 1) ∧
      ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ),
        ∀ {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState},
          (∀ k, (x₀ k).Nonneg) → (∀ k, (x₀ k).S ≤ S₀ k + δ) →
          (∀ k, (x₀ k).E < η ∧ (x₀ k).I < η ∧ (x₀ k).H < η) →
          IsSEIHDRVolterraSolOn p (Ici 0) x₀ x →
          ∀ k : Fin n,
            (∀ t ≥ (0 : ℝ), (x t k).E < ε ∧ (x t k).I < ε ∧ (x t k).H < ε) ∧
            Tendsto (fun t ↦ (x t k).E) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ (x t k).I) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ (x t k).H) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hR0_δ, hstab⟩ :=
    seihdr_dfe_neighborhood_infectedEIH_stability hp hS₀ hR0 hcH hH_rate
  refine ⟨δ, hδ, fun k ↦ ?_, hstab⟩
  have hS_δ : ∀ j, 0 ≤ S₀ j + δ := fun j ↦ add_nonneg (hS₀ j) hδ.le
  rw [basicReproductionNumber_of_decoupled hp hS_δ hdec] at hR0_δ
  have hk_lt := (Finset.le_sup' (isolatedCityR0 p (fun j ↦ S₀ j + δ))
    (Finset.mem_univ k)).trans_lt hR0_δ
  simpa only [isolatedCityR0_apply] using hk_lt

end IsolatedCityNonlinearStability

section ConcreteWitness

/-- Non-vacuous nonlinear trajectory stability witness on `sampleSEIHDRParams` ($\alpha = 1/2$,
$S_0 \equiv 300$, $R_0 = 47 / 63 < 1$): starting from the nontrivial infected initial state
$x_0 \equiv (300, 10, 5, 2, 683, 0)$ of total population $1000 = N_k$, the unique global
nonnegative SEIHDR Volterra trajectory `x` satisfies $(E_k(t), I_k(t), H_k(t)) \to (0, 0, 0)$
as $t \to \infty$ in both coupled cities. -/
theorem sampleSEIHDR_dfe_nonlinear_decay :
    let x₀ : Fin 2 → CityState := fun _ ↦ ⟨300, 10, 5, 2, 683, 0⟩
    ∃ x : ℝ → Fin 2 → CityState,
      IsSEIHDRVolterraSolOn sampleSEIHDRParams (Ici 0) x₀ x ∧
      (∀ t ≥ (0 : ℝ), ∀ k : Fin 2,
        (x t k).Nonneg ∧ (x t k).total = sampleSEIHDRParams.N k ∧
          (x t k).BoundedBy (sampleSEIHDRParams.N k)) ∧
      (∀ k : Fin 2,
        Tendsto (fun t ↦ (x t k).E) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ (x t k).I) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ (x t k).H) atTop (𝓝 0)) := by
  let S₀ : Fin 2 → ℝ := fun _ ↦ 300
  let x₀ : Fin 2 → CityState := fun _ ↦ ⟨300, 10, 5, 2, 683, 0⟩
  have hS₀ : ∀ k : Fin 2, 0 ≤ S₀ k := fun _ ↦ by norm_num [S₀]
  have hR0 : basicReproductionNumber sampleSEIHDRParams S₀ < 1 :=
    sampleSEIHDR_dfe_stable.2.1
  have hcH : (0 : ℝ) < 1 / 50 := by norm_num
  have hH_rate : ∀ t ≥ (0 : ℝ), ∀ k : Fin 2,
      1 / 50 ≤ sampleSEIHDRParams.lam k t + sampleSEIHDRParams.κ k t := fun t ht k ↦ by
    have hexp_le : Real.exp (-(1 / 10 : ℝ) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have hlam_eq : sampleSEIHDRParams.lam k t =
        (1 / 10 : ℝ) * (1 - Real.exp ((-1 / 10 : ℝ) * t)) := rfl
    have hexp_eq : Real.exp ((-1 / 10 : ℝ) * t) = Real.exp (-(1 / 10 : ℝ) * t) := by ring_nf
    have hκ_eq : sampleSEIHDRParams.κ k t =
        (1 / 50 : ℝ) * Real.exp (-(1 / 10 : ℝ) * t) := rfl
    rw [hlam_eq, hexp_eq, hκ_eq]
    linarith
  obtain ⟨_, _, _, _, _, _, hmain⟩ :=
    seihdr_infectedEIH_tendsto_zero_of_S_le sampleValidSEIHDRParams hS₀ hR0 hcH hH_rate
  have hx₀_nn : ∀ k : Fin 2, (x₀ k).Nonneg ∧ x₀ k ≠ 0 := fun _ ↦
    ⟨by simp [x₀], fun h ↦ by have := congrArg CityState.E h; norm_num [x₀] at this⟩
  have hN : ∀ k : Fin 2, sampleSEIHDRParams.N k = (x₀ k).total := fun _ ↦ by
    rw [CityState.total_def]; change (1000 : ℝ) = 300 + 10 + 5 + 2 + 683 + 0; norm_num
  obtain ⟨x, hx_sol, hx_bd, _⟩ :=
    existsUnique_seihdrVolterraSolOn_Ici_of_nontrivial sampleValidSEIHDRParams hx₀_nn hN
  have hx₀_S : ∀ k : Fin 2, (x₀ k).S ≤ S₀ k := fun _ ↦ by norm_num [x₀, S₀]
  obtain ⟨_, _, _, htend⟩ := hmain (fun k ↦ (hx₀_nn k).1) hx₀_S hx_sol
  exact ⟨x, hx_sol, fun t ht k ↦ ⟨(hx_bd t ht k).1, (hx_bd t ht k).2.2.1, (hx_bd t ht k).2.2.2⟩,
    htend⟩

end ConcreteWitness

end

end Papers.arxiv_2004_12308

end
