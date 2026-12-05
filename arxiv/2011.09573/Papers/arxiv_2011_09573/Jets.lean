module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Hanson, Maxim Raginsky, Eduardo
   Sontag, "Learning Recurrent Neural Net Models of Nonlinear Systems", arXiv:2011.09573 (v4),
   https://arxiv.org/abs/2011.09573. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09573.Bernstein
public import Papers.arxiv_2011_09573.ODEFlow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Smoothness of RNN Flows, $k$-Jet Commutation, and Taylor Jet Remainder Bounds

This module proves that the $k$-jet polynomial operator `jetPolyIcc` vanishes at $0$, establishes
the commutation identity $\mathsf{S}^*_{k+1} \circ Y_{k,\Sigma,\xi} \circ \mathsf{S}_k =
J^k_0 \circ \mathsf{F}_{\Sigma,\xi} \circ B_{k-1}$ for arbitrary continuous-time RNNs, and
proves a quantitative Taylor $k$-jet remainder bound for $1$-neuron zero-input RNN trajectories
from Hanson, Raginsky, and Sontag (`arXiv:2011.09573v4`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2011_09573

open Finset Filter Set Topology
open scoped ContDiff NNReal

/-! ### Part 1: Vanishing of `jetPolyIcc` at Zero -/

private lemma iteratedDerivWithin_zero_fun (m : ℕ) (s : Set ℝ) (x : ℝ) :
    iteratedDerivWithin m (fun _ : ℝ ↦ (0 : ℝ)) s x = 0 := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDerivWithin_succ]
    have hfun : iteratedDerivWithin m (fun _ : ℝ ↦ (0 : ℝ)) s = Function.const ℝ (0 : ℝ) :=
      funext ih
    rw [hfun]
    exact congrFun (derivWithin_const s (0 : ℝ)) x

/-- The $k$-jet polynomial of the zero function on $[0, T]$ is zero. -/
theorem jetPolyIcc_zero {T : ℝ} (hT : 0 < T) (k : ℕ) : jetPolyIcc hT k 0 = 0 := by
  ext t
  rw [jetPolyIcc_apply, ContinuousMap.zero_apply]
  have hzero : (fun s ↦ if hs : s ∈ Icc (0 : ℝ) T then (0 : C(Icc (0 : ℝ) T, ℝ)) ⟨s, hs⟩ else 0) =
      fun _ ↦ (0 : ℝ) := by
    ext s
    split_ifs <;> rfl
  simp_rw [hzero, iteratedDerivWithin_zero_fun, zero_mul, zero_div, sum_const_zero]

/-! ### Part 2: Smoothness of Open-Interval ODE Solutions and Jet Commutation -/

private lemma contDiffOn_nat_of_hasDerivAt_open_ode
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {x : ℝ → E} {a b : ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (hx : ∀ t ∈ Ioo a b, HasDerivAt x (F t (x t)) t) :
    ∀ m : ℕ, ContDiffOn ℝ (m : ℕ) x (Ioo a b) := by
  have hdiff : DifferentiableOn ℝ x (Ioo a b) :=
    fun t ht ↦ (hx t ht).differentiableAt.differentiableWithinAt
  intro m
  induction m with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hdiff.continuousOn
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioo a b)]
    refine ⟨hdiff, fun h ↦ by simp at h, ?_⟩
    have hcomp : ContDiffOn ℝ (m : ℕ) (fun t ↦ F t (x t)) (Ioo a b) := by
      have hF' : ContDiff ℝ (m : ℕ) (Function.uncurry F) := hF.of_le (by simp)
      exact hF'.comp_contDiffOn (contDiffOn_id.prodMk ih)
    refine hcomp.congr fun t ht ↦ ?_
    exact (hx t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioo a b t ht)

private lemma contDiffOn_infty_of_hasDerivAt_open_ode
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {x : ℝ → E} {a b : ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (hx : ∀ t ∈ Ioo a b, HasDerivAt x (F t (x t)) t) :
    ContDiffOn ℝ ∞ x (Ioo a b) :=
  contDiffOn_infty.mpr (contDiffOn_nat_of_hasDerivAt_open_ode hF hx)

private lemma contDiff_tanhVec {n : ℕ} : ContDiff ℝ ∞ (tanhVec (n := n)) := by
  have hpi : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ fun i ↦ Real.tanh (x i)) :=
    contDiff_pi.mpr fun i ↦ Real.contDiff_tanh.comp
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).contDiff
  have hsymm : ContDiff ℝ ∞ (EuclideanSpace.equiv (Fin n) ℝ).symm :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff
  have heq : (tanhVec (n := n)) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm ∘ (fun x i ↦ Real.tanh (x i)) := by
    ext x i; simp [tanhVec_apply]
  rw [heq]
  exact hsymm.comp hpi

private lemma contDiff_bernsteinPolyFun {T : ℝ} (hT : 0 < T) (m : ℕ)
    (u : C(Icc (0 : ℝ) T, ℝ)) :
    ContDiff ℝ ∞ (bernsteinPolyFun hT m u) := by
  rw [show bernsteinPolyFun hT m u = fun t ↦
      ∑ i : Fin (m + 1), u (bernsteinNode hT m i) *
        (m.choose (i : ℕ) : ℝ) * (t / T) ^ (i : ℕ) * (1 - t / T) ^ (m - (i : ℕ)) from
    funext fun t ↦ bernsteinPolyFun_def hT m u t]
  refine ContDiff.sum fun i _ ↦ ?_
  have hdiv : ContDiff ℝ ∞ (fun t : ℝ ↦ t / T) := contDiff_id.div_const T
  exact ((contDiff_const.mul (hdiv.pow (i : ℕ))).mul
    ((contDiff_const.sub hdiv).pow (m - (i : ℕ))))

private lemma contDiff_rnnField_uncurry {n : ℕ} (p : RNNParams n) {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (Function.uncurry fun t x ↦ rnnField p x (v t)) := by
  have hlin : ContDiff ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) p.A q.2 + v q.1 • p.b) :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) p.A).contDiff.comp contDiff_snd).add
      ((hv.comp contDiff_fst).smul contDiff_const)
  have heq : (Function.uncurry fun t x ↦ rnnField p x (v t)) =
      fun q ↦ tanhVec (Matrix.toEuclideanCLM (𝕜 := ℝ) p.A q.2 + v q.1 • p.b) := by
    ext ⟨t, x⟩ i
    simp [Function.uncurry, rnnField_apply]
  rw [heq]
  exact contDiff_tanhVec.comp hlin

private lemma iteratedDerivWithin_eqOn_Ico {r T : ℝ}
    {g₁ g₂ : ℝ → ℝ} (heq : EqOn g₁ g₂ (Ico 0 r)) :
    ∀ ℓ : ℕ, EqOn (iteratedDerivWithin ℓ g₁ (Icc 0 T)) (iteratedDerivWithin ℓ g₂ (Icc 0 T))
      (Ico 0 r) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro t ht
    simpa [iteratedDerivWithin_zero] using heq ht
  | succ ℓ ih =>
    intro t ht
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    have hnhds : Ico 0 r ∈ 𝓝[Icc 0 T] t := by
      have hsub : Icc 0 T ∩ Iio r ⊆ Ico 0 r := fun s hs ↦ ⟨hs.1.1, hs.2⟩
      exact Filter.mem_of_superset (inter_mem_nhdsWithin (Icc 0 T) (Iio_mem_nhds ht.2)) hsub
    have hev : iteratedDerivWithin ℓ g₁ (Icc 0 T) =ᶠ[𝓝[Icc 0 T] t]
        iteratedDerivWithin ℓ g₂ (Icc 0 T) :=
      Filter.eventuallyEq_of_mem hnhds ih
    exact hev.derivWithin_eq (ih ht)

/-- For every $k \ge 1$ and every continuous input $u \in C([0, T])$, reconstructing the
$k$-jet map of $\mathsf{S}_k u$ via $\mathsf{S}^*_{k+1}$ coincides with the $k$-jet polynomial
of the RNN output driven by the Bernstein approximant $B_{k-1} u$. -/
theorem SStarMap_jetMap_SMap_eq_jetPolyIcc {n : ℕ} {T : ℝ} (hT : 0 < T) (p : RNNParams n)
    {k : ℕ} (hk : 1 ≤ k) (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    SStarMap T (k + 1) (jetMap k p (SMap hT k u)) =
      jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) := by
  let v : ℝ → ℝ := bernsteinPolyFun hT (k - 1) u
  let w : C(Icc (0 : ℝ) T, ℝ) := bernsteinOp hT (k - 1) u
  have hv_cd : ContDiff ℝ ∞ v := contDiff_bernsteinPolyFun hT (k - 1) u
  have hv_cont : Continuous v := hv_cd.continuous
  have hSStar_v : SStarPolyFun k (SMap hT k u) = v :=
    funext (SStarPolyFun_SMap_eq_bernsteinPolyFun hT hk u)
  let r : ℝ := min (1 : ℝ) T
  have hr_pos : 0 < r := lt_min zero_lt_one hT
  have hr_le_one : r ≤ 1 := min_le_left 1 T
  have hr_le_T : r ≤ T := min_le_right 1 T
  let u_r : C(Icc (0 : ℝ) r, ℝ) := ⟨fun t ↦ v t.1, hv_cont.comp continuous_subtype_val⟩
  have hsol_flow := odeFlow_isODESolOn (spectralNorm_nonneg p.A) (norm_nonneg p.b)
    (rnnField_lipschitz p) w le_rfl hT.le p.ξ
  rw [isODESolOn_def] at hsol_flow
  have hsol_full := rnnFullSol_isRNNFullSol p hv_cont
  rw [isRNNFullSol_def] at hsol_full
  have hx1_r : IsODESolOn (rnnField p) u_r 0 p.ξ (odeFlow (rnnField p) w 0 p.ξ) := by
    rw [isODESolOn_def]
    refine ⟨hsol_flow.1.mono (Icc_subset_Icc_right hr_le_T), hsol_flow.2.1, fun t ht _ ↦ ?_⟩
    have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans hr_le_T⟩
    simpa [u_r, w, v] using (hsol_flow.2.2 t htT htT).mono (Icc_subset_Icc_right hr_le_T)
  have hx2_r : IsODESolOn (rnnField p) u_r 0 p.ξ (rnnFullSol p v) := by
    rw [isODESolOn_def]
    refine ⟨hsol_full.1.mono (Icc_subset_Icc (by norm_num) hr_le_one), hsol_full.2.1,
      fun t ht _ ↦ ?_⟩
    have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.trans hr_le_one⟩
    simpa [u_r] using (hsol_full.2.2 t ht1).mono (Icc_subset_Icc (by norm_num) hr_le_one)
  have hflow_eq : ∀ t ∈ Icc (0 : ℝ) r, odeFlow (rnnField p) w 0 p.ξ t = rnnFullSol p v t :=
    odeFlow_unique (rnnField_lipschitz p) le_rfl hx1_r hx2_r
  have hfull_cd : ContDiffOn ℝ ∞ (rnnFullSol p v) (Ioo (-1 : ℝ) 1) :=
    contDiffOn_infty_of_hasDerivAt_open_ode (contDiff_rnnField_uncurry p hv_cd)
      (fun t ht ↦ rnnFullSol_hasDerivAt p hv_cont ht)
  let g_full : ℝ → ℝ := fun s ↦ inner ℝ p.c (rnnFullSol p v s)
  let g : ℝ → ℝ := fun s ↦ if hs : s ∈ Icc (0 : ℝ) T then rnnIOMap hT p w ⟨s, hs⟩ else 0
  have hg_full_cd : ContDiffOn ℝ ∞ g_full (Ioo (-1 : ℝ) 1) :=
    (innerSL ℝ p.c).contDiff.comp_contDiffOn hfull_cd
  have hg_eqOn : EqOn g g_full (Ico 0 r) := by
    intro s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans hr_le_T⟩
    have hsr : s ∈ Icc (0 : ℝ) r := ⟨hs.1, hs.2.le⟩
    simp only [g, g_full, hsT, ↓reduceDIte, rnnIOMap_apply]
    rw [hflow_eq s hsr]
  have hderiv_eq : ∀ ℓ : ℕ, iteratedDerivWithin ℓ g (Icc 0 T) 0 = iteratedDeriv ℓ g_full 0 := by
    intro ℓ
    rw [iteratedDerivWithin_eqOn_Ico hg_eqOn ℓ ⟨le_rfl, hr_pos⟩]
    have hcd_at : ContDiffAt ℝ (ℓ : ℕ) g_full 0 :=
      (hg_full_cd.of_le (by simp)).contDiffAt (Ioo_mem_nhds (by norm_num) (by norm_num))
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT) hcd_at ⟨le_rfl, hT.le⟩
  ext t
  rw [SStarMap_apply, SStarPolyFun_def, jetPolyIcc_apply]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  rw [jetMap_apply, hSStar_v, ← hderiv_eq (ℓ : ℕ)]

/-! ### Part 3: Taylor Jet Remainder Bound for 1-Neuron Zero-Input RNNs -/

private lemma abs_tanh_le_one' (s : ℝ) : |Real.tanh s| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  linarith [Real.one_sub_tanh_sq s, show 0 ≤ 1 / Real.cosh s ^ 2 by positivity]

private lemma abs_tanh_sub_le' (s₁ s₂ : ℝ) : |Real.tanh s₁ - Real.tanh s₂| ≤ |s₁ - s₂| := by
  have hnorm : ∀ x ∈ (univ : Set ℝ), ‖1 / Real.cosh x ^ 2‖ ≤ (1 : ℝ) := fun x _ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [Real.one_le_cosh x]) (by positivity)
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (Real.hasDerivAt_tanh x).hasDerivWithinAt) hnorm (mem_univ s₂) (mem_univ s₁)

private lemma sum_inv_sq_le_two_sub {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ range m, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp; norm_num
    · rw [sum_range_succ]
      have hih := ih (by omega)
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hstep : 1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
          1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ hm1.ne' hm2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

private lemma sum_inv_sq_le_two (m : ℕ) :
    ∑ i ∈ range m, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 := by
  rcases m with _ | m
  · simp
  · have h := sum_inv_sq_le_two_sub (m := m + 1) (by omega)
    have hpos : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma sum_double_inv_sq_le_four (m : ℕ) :
    ∑ p ∈ range (m + 1) ×ˢ range (m + 1),
      (1 : ℝ) / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2) ≤ 4 := by
  have hprod : ∑ p ∈ range (m + 1) ×ˢ range (m + 1),
      (1 : ℝ) / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2) =
      (∑ i ∈ range (m + 1), (1 : ℝ) / ((i : ℝ) + 1) ^ 2) *
      (∑ j ∈ range (m + 1), (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
    rw [sum_product, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ by rw [one_div_mul_one_div]
  rw [hprod]
  have h1 := sum_inv_sq_le_two (m + 1)
  have h0 : 0 ≤ ∑ i ∈ range (m + 1), (1 : ℝ) / ((i : ℝ) + 1) ^ 2 :=
    sum_nonneg fun _ _ ↦ by positivity
  nlinarith

private lemma sum_sigma_inv_sq_le_four (m : ℕ) (φ : ℕ × ℕ → ℕ × ℕ)
    (hmem : ∀ i ∈ range (m + 1), ∀ j ∈ range (m - i + 1),
      φ (i, j) ∈ range (m + 1) ×ˢ range (m + 1))
    (hinj : ∀ i₁ ∈ range (m + 1), ∀ j₁ ∈ range (m - i₁ + 1),
      ∀ i₂ ∈ range (m + 1), ∀ j₂ ∈ range (m - i₂ + 1),
      φ (i₁, j₁) = φ (i₂, j₂) → i₁ = i₂ ∧ j₁ = j₂) :
    ∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1),
      (1 : ℝ) / ((((φ (i, j)).1 : ℝ) + 1) ^ 2 * (((φ (i, j)).2 : ℝ) + 1) ^ 2) ≤ 4 := by
  rw [sum_sigma']
  let S := (range (m + 1)).sigma fun i ↦ range (m - i + 1)
  let f : ℕ × ℕ → ℝ := fun p ↦ (1 : ℝ) / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2)
  have hle : ∑ x ∈ S, f (φ (x.1, x.2)) ≤ ∑ p ∈ range (m + 1) ×ˢ range (m + 1), f p := by
    rw [← sum_image (f := f) (g := fun x : Σ _ : ℕ, ℕ ↦ φ (x.1, x.2))]
    · refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ by dsimp [f]; positivity)
      intro p hp
      rcases mem_image.mp hp with ⟨⟨i, j⟩, hij, rfl⟩
      rw [mem_sigma] at hij
      exact hmem i hij.1 j hij.2
    · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
      rw [Finset.mem_coe, mem_sigma] at h₁ h₂
      obtain ⟨hi, hj⟩ := hinj i₁ h₁.1 j₁ h₁.2 i₂ h₂.1 j₂ h₂.2 heq
      subst hi; subst hj; rfl
  exact hle.trans (sum_double_inv_sq_le_four m)

private lemma sum_triple_inv_sq_le (m : ℕ) :
    ∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1),
      (1 : ℝ) / (((i : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2) ≤
      108 / ((m : ℝ) + 2) ^ 2 := by
  have h1 : ∀ r : ℕ, m ≤ 3 * r → (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤ 9 / ((m : ℝ) + 2) ^ 2 := by
    intro r hr
    have hrm : (m : ℝ) + 2 ≤ 3 * ((r : ℝ) + 1) := by
      have : (m : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hr
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hpt : ∀ i ∈ range (m + 1), ∀ j ∈ range (m - i + 1),
      (1 : ℝ) / (((i : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2) ≤
      (9 / ((m : ℝ) + 2) ^ 2) *
        ((1 : ℝ) / (((j : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2) +
         (1 : ℝ) / (((i : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2) +
         (1 : ℝ) / (((i : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2)) := by
    intro i hi j hj
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ m - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcases : m ≤ 3 * i ∨ m ≤ 3 * j ∨ m ≤ 3 * (m - i - j) := by omega
    have hpos1 : 0 ≤ (1 : ℝ) / (((j : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2) := by
      positivity
    have hpos2 : 0 ≤ (1 : ℝ) / (((i : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2) := by
      positivity
    have hpos3 : 0 ≤ (1 : ℝ) / (((i : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2) := by positivity
    have h9 : 0 ≤ (9 : ℝ) / ((m : ℝ) + 2) ^ 2 := by positivity
    rcases hcases with hci | hcj | hcl
    · have := mul_le_mul_of_nonneg_right (h1 i hci) hpos1
      have heq : (1 : ℝ) / ((i : ℝ) + 1) ^ 2 *
          (1 / (((j : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2)) =
          1 / (((i : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2) := by
        rw [one_div_mul_one_div, mul_assoc]
      nlinarith
    · have := mul_le_mul_of_nonneg_right (h1 j hcj) hpos2
      have heq : (1 : ℝ) / ((j : ℝ) + 1) ^ 2 *
          (1 / (((i : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2)) =
          1 / (((i : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2) := by
        rw [one_div_mul_one_div]; congr 1; ring
      nlinarith
    · have := mul_le_mul_of_nonneg_right (h1 (m - i - j) hcl) hpos3
      have heq : (1 : ℝ) / (((m - i - j : ℕ) : ℝ) + 1) ^ 2 *
          (1 / (((i : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2)) =
          1 / (((i : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2) := by
        rw [one_div_mul_one_div]; congr 1; ring
      nlinarith
  have hS1 : ∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1),
      (1 : ℝ) / (((j : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2) ≤ 4 :=
    sum_sigma_inv_sq_le_four m (fun p ↦ (p.2, m - p.1 - p.2))
      (fun i hi j hj ↦ by
        simp only [mem_product, Finset.mem_range] at hi hj ⊢; omega)
      (fun i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq ↦ by
        simp only [Finset.mem_range] at hi₁ hj₁ hi₂ hj₂
        simp only [Prod.mk.injEq] at heq; omega)
  have hS2 : ∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1),
      (1 : ℝ) / (((i : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2) ≤ 4 :=
    sum_sigma_inv_sq_le_four m (fun p ↦ (p.1, m - p.1 - p.2))
      (fun i hi j hj ↦ by
        simp only [mem_product, Finset.mem_range] at hi hj ⊢; omega)
      (fun i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq ↦ by
        simp only [Finset.mem_range] at hi₁ hj₁ hi₂ hj₂
        simp only [Prod.mk.injEq] at heq; omega)
  have hS3 : ∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1),
      (1 : ℝ) / (((i : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2) ≤ 4 :=
    sum_sigma_inv_sq_le_four m (fun p ↦ (p.1, p.2))
      (fun i hi j hj ↦ by
        simp only [mem_product, Finset.mem_range] at hi hj ⊢; omega)
      (fun _ _ _ _ _ _ _ _ heq ↦ Prod.mk.inj heq)
  calc
    ∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1),
        (1 : ℝ) / (((i : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2)
      ≤ ∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1),
          (9 / ((m : ℝ) + 2) ^ 2) *
            ((1 : ℝ) / (((j : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2) +
             (1 : ℝ) / (((i : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2) +
             (1 : ℝ) / (((i : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2)) :=
        sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ hpt i hi j hj
    _ = (9 / ((m : ℝ) + 2) ^ 2) *
          ((∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1),
              (1 : ℝ) / (((j : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2)) +
           (∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1),
              (1 : ℝ) / (((i : ℝ) + 1) ^ 2 * (((m - i - j : ℕ) : ℝ) + 1) ^ 2)) +
           (∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1),
              (1 : ℝ) / (((i : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2))) := by
        simp_rw [← mul_sum, sum_add_distrib]
    _ ≤ (9 / ((m : ℝ) + 2) ^ 2) * (4 + 4 + 4) := by
        gcongr
    _ = 108 / ((m : ℝ) + 2) ^ 2 := by ring

private lemma iteratedDeriv_tanh_ode_bound {a M T : ℝ} (hM : 0 < M) (ha : |a| ≤ M)
    {z : ℝ → ℝ} (hz_cd : ContDiffOn ℝ ∞ z (Ioo (-1 : ℝ) (T + 1)))
    (hz_bdd : ∀ τ ∈ Ioo (-1 : ℝ) (T + 1), |z τ| ≤ 1)
    (hz_deriv : ∀ τ ∈ Ioo (-1 : ℝ) (T + 1), HasDerivAt z (a * (z τ - z τ ^ 3)) τ) :
    ∀ m : ℕ, ∀ τ ∈ Ioo (-1 : ℝ) (T + 1),
      |iteratedDeriv m z τ| / (m.factorial : ℝ) ≤ (200 * M) ^ m / ((m : ℝ) + 1) ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro τ hτ
    cases m with
    | zero =>
      simpa [iteratedDeriv_zero] using hz_bdd τ hτ
    | succ m =>
      have hnhds : Ioo (-1 : ℝ) (T + 1) ∈ 𝓝 τ := Ioo_mem_nhds hτ.1 hτ.2
      have hcd_m : ContDiffAt ℝ (m : ℕ) z τ := (hz_cd.of_le (by simp)).contDiffAt hnhds
      have hcd_zz : ContDiffAt ℝ (m : ℕ) (z * z) τ := hcd_m.mul hcd_m
      have hcd_zzz : ContDiffAt ℝ (m : ℕ) (z * (z * z)) τ := hcd_m.mul hcd_zz
      have hderiv_ev : deriv z =ᶠ[𝓝 τ] fun t ↦ a * (z t - (z * (z * z)) t) := by
        filter_upwards [hnhds] with t ht
        rw [(hz_deriv t ht).deriv]
        simp only [Pi.mul_apply]; ring
      have hsucc : iteratedDeriv (m + 1) z τ =
          a * (iteratedDeriv m z τ - iteratedDeriv m (z * (z * z)) τ) := by
        rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq m,
          iteratedDeriv_const_mul_field (n := m) (x := τ) a (fun t ↦ z t - (z * (z * z)) t),
          iteratedDeriv_fun_sub hcd_m hcd_zzz]
      have hcube : iteratedDeriv m (z * (z * z)) τ =
          ∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1),
            (m.choose i : ℝ) * ((m - i).choose j : ℝ) *
              iteratedDeriv i z τ * iteratedDeriv j z τ * iteratedDeriv (m - i - j) z τ := by
        rw [iteratedDeriv_mul hcd_m hcd_zz]
        refine sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hcd_mi : ContDiffAt ℝ (m - i : ℕ) z τ :=
          hcd_m.of_le (Nat.cast_le.mpr (Nat.sub_le m i))
        rw [iteratedDeriv_mul hcd_mi hcd_mi, mul_sum]
        refine sum_congr rfl fun j _ ↦ by ring
      let u : ℕ → ℝ := fun r ↦ |iteratedDeriv r z τ| / (r.factorial : ℝ)
      have hu_le : ∀ r ≤ m, u r ≤ (200 * M) ^ r / ((r : ℝ) + 1) ^ 2 :=
        fun r hr ↦ ih r (Nat.lt_succ_of_le hr) τ hτ
      have hcube_abs : |iteratedDeriv m (z * (z * z)) τ| / (m.factorial : ℝ) ≤
          ∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1), u i * u j * u (m - i - j) := by
        rw [hcube]
        have hmfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
        rw [div_le_iff₀ hmfac]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun i hi ↦ (abs_sum_le_sum_abs _ _).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun j hj ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hjm : j ≤ m - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hch1 : m.choose i * i.factorial * (m - i).factorial = m.factorial :=
          Nat.choose_mul_factorial_mul_factorial him
        have hch2 : (m - i).choose j * j.factorial * (m - i - j).factorial = (m - i).factorial :=
          Nat.choose_mul_factorial_mul_factorial hjm
        have hfac_eq : (m.choose i : ℝ) * ((m - i).choose j : ℝ) *
            (i.factorial : ℝ) * (j.factorial : ℝ) * ((m - i - j).factorial : ℝ) =
            (m.factorial : ℝ) := by
          have hnat : m.choose i * (m - i).choose j * i.factorial * j.factorial *
              (m - i - j).factorial = m.factorial := by
            calc m.choose i * (m - i).choose j * i.factorial * j.factorial * (m - i - j).factorial
                = m.choose i * i.factorial *
                    ((m - i).choose j * j.factorial * (m - i - j).factorial) := by ring
              _ = m.choose i * i.factorial * (m - i).factorial := by rw [hch2]
              _ = m.factorial := hch1
          exact_mod_cast hnat
        have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hlf : ((m - i - j).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        simp only [u, abs_mul, Nat.abs_cast]
        apply le_of_eq
        field_simp [hif, hjf, hlf]
        rw [← hfac_eq]
        ring
      have hcube_bound :
          ∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1), u i * u j * u (m - i - j) ≤
          (200 * M) ^ m * (108 / ((m : ℝ) + 2) ^ 2) := by
        calc
          ∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1), u i * u j * u (m - i - j)
            ≤ ∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1),
                (200 * M) ^ m * ((1 : ℝ) / (((i : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2 *
                  (((m - i - j : ℕ) : ℝ) + 1) ^ 2)) := by
              refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
              have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hjm : j ≤ m - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hlm : m - i - j ≤ m := by omega
              have hsum_idx : i + j + (m - i - j) = m := by omega
              have hu1 := hu_le i him
              have hu2 := hu_le j (hjm.trans (Nat.sub_le m i))
              have hu3 := hu_le (m - i - j) hlm
              have hu_nn : ∀ r, 0 ≤ u r := fun r ↦ by dsimp [u]; positivity
              calc
                u i * u j * u (m - i - j)
                  ≤ ((200 * M) ^ i / ((i : ℝ) + 1) ^ 2) *
                    ((200 * M) ^ j / ((j : ℝ) + 1) ^ 2) *
                    ((200 * M) ^ (m - i - j) / (((m - i - j : ℕ) : ℝ) + 1) ^ 2) :=
                      mul_le_mul (mul_le_mul hu1 hu2 (hu_nn j) (by positivity)) hu3
                        (hu_nn _) (by positivity)
                _ = (200 * M) ^ (i + j + (m - i - j)) *
                    ((1 : ℝ) / (((i : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2 *
                      (((m - i - j : ℕ) : ℝ) + 1) ^ 2)) := by
                      rw [pow_add, pow_add, div_mul_div_comm, div_mul_div_comm, mul_one_div]
                _ = (200 * M) ^ m * ((1 : ℝ) / (((i : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2 *
                      (((m - i - j : ℕ) : ℝ) + 1) ^ 2)) := by rw [hsum_idx]
          _ = (200 * M) ^ m * ∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1),
                (1 : ℝ) / (((i : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2 *
                  (((m - i - j : ℕ) : ℝ) + 1) ^ 2) := by
              simp_rw [← mul_sum]
          _ ≤ (200 * M) ^ m * (108 / ((m : ℝ) + 2) ^ 2) := by
              gcongr; exact sum_triple_inv_sq_le m
      have hum_bound : u m ≤ (200 * M) ^ m * (4 / ((m : ℝ) + 2) ^ 2) := by
        refine (hu_le m le_rfl).trans ?_
        have hfrac : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 4 / ((m : ℝ) + 2) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        calc (200 * M) ^ m / ((m : ℝ) + 1) ^ 2
            = (200 * M) ^ m * (1 / ((m : ℝ) + 1) ^ 2) := by ring
          _ ≤ (200 * M) ^ m * (4 / ((m : ℝ) + 2) ^ 2) := by gcongr
      have hfac_succ : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hstep : |iteratedDeriv (m + 1) z τ| / ((m + 1).factorial : ℝ) ≤
          (|a| / ((m : ℝ) + 1)) * (u m +
            |iteratedDeriv m (z * (z * z)) τ| / (m.factorial : ℝ)) := by
        rw [hsucc, hfac_succ, abs_mul]
        have htri : |iteratedDeriv m z τ - iteratedDeriv m (z * (z * z)) τ| ≤
            |iteratedDeriv m z τ| + |iteratedDeriv m (z * (z * z)) τ| := abs_sub _ _
        have hmfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        calc |a| * |iteratedDeriv m z τ - iteratedDeriv m (z * (z * z)) τ| /
              (((m : ℝ) + 1) * (m.factorial : ℝ))
            ≤ |a| * (|iteratedDeriv m z τ| + |iteratedDeriv m (z * (z * z)) τ|) /
                (((m : ℝ) + 1) * (m.factorial : ℝ)) := by gcongr
          _ = (|a| / ((m : ℝ) + 1)) *
                (u m + |iteratedDeriv m (z * (z * z)) τ| / (m.factorial : ℝ)) := by
              dsimp [u]; field_simp [hm1.ne', hmfac.ne']
      have ha_div : |a| / ((m : ℝ) + 1) ≤ M := by
        refine (div_le_iff₀ (by positivity)).mpr ?_
        have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
        nlinarith
      calc |iteratedDeriv (m + 1) z τ| / ((m + 1).factorial : ℝ)
          ≤ (|a| / ((m : ℝ) + 1)) *
              (u m + |iteratedDeriv m (z * (z * z)) τ| / (m.factorial : ℝ)) := hstep
        _ ≤ M * ((200 * M) ^ m * (4 / ((m : ℝ) + 2) ^ 2) +
              (200 * M) ^ m * (108 / ((m : ℝ) + 2) ^ 2)) := by
            have hsum_le : u m + |iteratedDeriv m (z * (z * z)) τ| / (m.factorial : ℝ) ≤
                (200 * M) ^ m * (4 / ((m : ℝ) + 2) ^ 2) +
                (200 * M) ^ m * (108 / ((m : ℝ) + 2) ^ 2) :=
              add_le_add hum_bound (hcube_abs.trans hcube_bound)
            exact mul_le_mul ha_div hsum_le (by dsimp [u]; positivity) hM.le
        _ = 112 * M * (200 * M) ^ m / ((m : ℝ) + 2) ^ 2 := by ring
        _ ≤ 200 * M * (200 * M) ^ m / ((m : ℝ) + 2) ^ 2 := by gcongr; norm_num
        _ = (200 * M) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
            rw [pow_succ']; push_cast; ring

/-- Quantitative $k$-jet approximation bound for $1$-neuron zero-input RNNs in $\mathcal{F}(M)$:
$\|J^k_0(\mathsf{F}_{\Sigma,\xi}(0)) - \mathsf{F}_{\Sigma,\xi}(0)\|_\infty \le
M T (200 M T)^k / (k + 1)^3$. -/
theorem jetPolyIcc_rnnIOMap_zero_sub_le {T M : ℝ} (hT : 0 < T) (hM : 0 < M)
    {p : RNNParams 1} (hp : p ∈ rnnModelClass 1 M) (k : ℕ) :
    ‖jetPolyIcc hT k (rnnIOMap hT p 0) - rnnIOMap hT p 0‖ ≤
      M * T * (200 * M * T) ^ k / ((k : ℝ) + 1) ^ 3 := by
  rw [mem_rnnModelClass_iff] at hp
  let a : ℝ := p.A 0 0
  let c₀ : ℝ := p.c 0
  let ξ₀ : ℝ := p.ξ 0
  have hc₀ : |c₀| ≤ M := by
    have h1 : ‖p.c 0‖ ≤ ‖p.c‖ := PiLp.norm_apply_le p.c 0
    rw [Real.norm_eq_abs] at h1
    exact h1.trans hp.2.2.1
  have ha : |a| ≤ M := by
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have he_norm : ‖e‖ = 1 := by
      have hsq : ‖e‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp [e]
      nlinarith [norm_nonneg e]
    have hAe0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) p.A e) 0 = a := by
      rw [Matrix.ofLp_toEuclideanCLM]
      simp [Matrix.mulVec, dotProduct, e, a]
    have h1 : |a| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) p.A e‖ := by
      rw [← hAe0, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le _ 0
    have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) p.A e‖ ≤ spectralNorm p.A := by
      rw [spectralNorm_def]
      simpa [he_norm] using ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) p.A) e
    exact (h1.trans h2).trans hp.1
  -- Construct scalar ODE solution x' = tanh(a * x), x(0) = ξ₀ on [-1, T + 1]
  let g_ode : ℝ → ℝ → ℝ := fun _ s ↦ Real.tanh (a * s)
  have hg_cont : ContinuousOn (Function.uncurry g_ode) (Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) :=
    (Real.continuous_tanh.comp (continuous_const.mul continuous_snd)).continuousOn
  have hg_lip : ∀ t ∈ Icc (-1 : ℝ) (T + 1), LipschitzWith (Real.toNNReal |a|) (g_ode t) := by
    intro t _
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg a)]
    calc |Real.tanh (a * s₁) - Real.tanh (a * s₂)|
        ≤ |a * s₁ - a * s₂| := abs_tanh_sub_le' _ _
      _ = |a| * |s₁ - s₂| := by rw [← mul_sub, abs_mul]
  obtain ⟨x, hx_cont, hx_zero, hx_deriv⟩ := exists_global_ode_sol (tmin := -1) (tmax := T + 1)
    (t₀ := 0) ⟨by norm_num, by linarith⟩ ξ₀ hg_cont hg_lip
  -- Identify odeFlow with x on [0, T]
  let lift : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  let X : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ lift (x t)
  have hX_sol : IsODESolOn (rnnField p) (0 : C(Icc (0 : ℝ) T, ℝ)) 0 p.ξ X := by
    rw [isODESolOn_def]
    have hsub : Icc (0 : ℝ) T ⊆ Icc (-1 : ℝ) (T + 1) := Icc_subset_Icc (by norm_num) (by linarith)
    refine ⟨lift.continuous.comp_continuousOn (hx_cont.mono hsub), ?_, fun t ht _ ↦ ?_⟩
    · ext i; fin_cases i; exact hx_zero
    · have hxd : HasDerivWithinAt x (Real.tanh (a * x t)) (Icc (0 : ℝ) T) t :=
        (hx_deriv t (hsub ht)).mono hsub
      have hXd : HasDerivWithinAt X (lift (Real.tanh (a * x t))) (Icc (0 : ℝ) T) t :=
        lift.hasFDerivAt.comp_hasDerivWithinAt t hxd
      convert hXd using 1
      ext i; fin_cases i
      rw [rnnField_apply, tanhVec_apply]
      change Real.tanh (((Matrix.toEuclideanCLM (𝕜 := ℝ) p.A (X t)).ofLp) 0 +
        ((0 : C(Icc (0 : ℝ) T, ℝ)) ⟨t, ht⟩ • p.b).ofLp 0) = Real.tanh (a * x t)
      rw [Matrix.ofLp_toEuclideanCLM]
      simp [Matrix.mulVec, dotProduct, X, lift, a]
  have hflow_eq : ∀ t ∈ Icc (0 : ℝ) T, odeFlow (rnnField p) 0 0 p.ξ t = X t := fun t ht ↦
    (eq_odeFlow_of_isODESolOn (spectralNorm_nonneg p.A) (norm_nonneg p.b) (rnnField_lipschitz p)
      le_rfl hT.le hX_sol t ht).symm
  let y : ℝ → ℝ := fun t ↦ c₀ * x t
  have hy_eq : ∀ t : Icc (0 : ℝ) T, rnnIOMap hT p 0 t = y t.1 := by
    intro t
    rw [rnnIOMap_apply, hflow_eq t.1 t.2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_one]
    simp [X, lift, c₀, y, mul_comm]
  -- Smoothness of x and z on (-1, T + 1)
  have hx_open : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), HasDerivAt x (Real.tanh (a * x t)) t := fun t ht ↦
    (hx_deriv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hF_cd : ContDiff ℝ ∞ (Function.uncurry g_ode) :=
    Real.contDiff_tanh.comp (contDiff_const.mul contDiff_snd)
  have hx_cd : ContDiffOn ℝ ∞ x (Ioo (-1 : ℝ) (T + 1)) :=
    contDiffOn_infty_of_hasDerivAt_open_ode hF_cd hx_open
  let z : ℝ → ℝ := fun t ↦ Real.tanh (a * x t)
  have hz_cd : ContDiffOn ℝ ∞ z (Ioo (-1 : ℝ) (T + 1)) :=
    Real.contDiff_tanh.comp_contDiffOn (contDiffOn_const.mul hx_cd)
  have hz_deriv : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), HasDerivAt z (a * (z t - z t ^ 3)) t := by
    intro t ht
    have hax : HasDerivAt (fun τ ↦ a * x τ) (a * z t) t := (hx_open t ht).const_mul a
    have hz' : HasDerivAt (Real.tanh ∘ fun τ ↦ a * x τ)
        (1 / Real.cosh (a * x t) ^ 2 * (a * z t)) t :=
      (Real.hasDerivAt_tanh (a * x t)).comp t hax
    have halg : 1 / Real.cosh (a * x t) ^ 2 * (a * z t) = a * (z t - z t ^ 3) := by
      rw [← Real.one_sub_tanh_sq (a * x t)]; dsimp [z]; ring
    rw [halg] at hz'
    exact hz'
  have hz_bound := iteratedDeriv_tanh_ode_bound hM ha hz_cd
    (fun τ _ ↦ abs_tanh_le_one' (a * x τ)) hz_deriv k
  -- Apply Lagrange Taylor remainder formula to y on [0, t] for each t ∈ [0, T]
  have hsub_open : Icc (0 : ℝ) T ⊆ Ioo (-1 : ℝ) (T + 1) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hy_cd_open : ContDiffOn ℝ ∞ y (Ioo (-1 : ℝ) (T + 1)) :=
    contDiffOn_const.mul hx_cd
  let C : ℝ := M * ((k.factorial : ℝ) * (200 * M) ^ k / ((k : ℝ) + 1) ^ 2)
  have hC_bound : ∀ τ ∈ Ioo (-1 : ℝ) (T + 1), |iteratedDeriv (k + 1) y τ| ≤ C := by
    intro τ hτ_open
    have hnhds : Ioo (-1 : ℝ) (T + 1) ∈ 𝓝 τ := Ioo_mem_nhds hτ_open.1 hτ_open.2
    have hdy : deriv y =ᶠ[𝓝 τ] fun s ↦ c₀ * z s := by
      filter_upwards [hnhds] with s hs
      exact ((hx_open s hs).const_mul c₀).deriv
    rw [iteratedDeriv_succ', hdy.iteratedDeriv_eq k,
      iteratedDeriv_const_mul_field (n := k) (x := τ) c₀ z, abs_mul]
    have hzk : |iteratedDeriv k z τ| ≤
        (k.factorial : ℝ) * (200 * M) ^ k / ((k : ℝ) + 1) ^ 2 := by
      have hkfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have h1 := (div_le_iff₀ hkfac).mp (hz_bound τ hτ_open)
      linarith [show (200 * M) ^ k / ((k : ℝ) + 1) ^ 2 * (k.factorial : ℝ) =
        (k.factorial : ℝ) * (200 * M) ^ k / ((k : ℝ) + 1) ^ 2 by ring]
    exact mul_le_mul hc₀ hzk (abs_nonneg _) hM.le
  -- Identify jetPolyIcc with taylorWithinEval y k (uIcc 0 t) 0
  let g_ext : ℝ → ℝ := fun s ↦ if hs : s ∈ Icc (0 : ℝ) T then rnnIOMap hT p 0 ⟨s, hs⟩ else 0
  have hg_eqOn : EqOn g_ext y (Icc (0 : ℝ) T) := fun s hs ↦ by
    simp only [g_ext, hs, ↓reduceDIte, hy_eq ⟨s, hs⟩]
  have hg_deriv0 : ∀ ℓ : ℕ, iteratedDerivWithin ℓ g_ext (Icc 0 T) 0 = iteratedDeriv ℓ y 0 := by
    intro ℓ
    rw [iteratedDerivWithin_congr hg_eqOn ⟨le_rfl, hT.le⟩]
    have hy0 : ContDiffAt ℝ (ℓ : ℕ) y 0 :=
      (hy_cd_open.of_le (by simp)).contDiffAt (Ioo_mem_nhds (by norm_num) (by linarith))
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT) hy0 ⟨le_rfl, hT.le⟩
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [ContinuousMap.sub_apply, hy_eq t, norm_sub_rev, Real.norm_eq_abs]
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
  · have hjet0 : jetPolyIcc hT k (rnnIOMap hT p 0) t = y 0 := by
      rw [jetPolyIcc_apply, ← ht0,
        Fin.sum_univ_eq_sum_range (fun ℓ ↦
          iteratedDerivWithin ℓ g_ext (Icc 0 T) 0 * (0 : ℝ) ^ ℓ / (ℓ.factorial : ℝ)),
        sum_range_succ']
      simp [hg_deriv0 0]
    rw [← ht0, hjet0, sub_self, abs_zero]
    positivity
  · have huIcc_eq : uIcc (0 : ℝ) t.1 = Icc 0 t.1 := uIcc_of_le t.2.1
    have htaylor_eq : jetPolyIcc hT k (rnnIOMap hT p 0) t =
        taylorWithinEval y k (uIcc 0 t.1) 0 t.1 := by
      rw [jetPolyIcc_apply, taylor_within_apply,
        Fin.sum_univ_eq_sum_range (fun ℓ ↦
          iteratedDerivWithin ℓ g_ext (Icc 0 T) 0 * (t : ℝ) ^ ℓ / (ℓ.factorial : ℝ))]
      refine sum_congr rfl fun ℓ _ ↦ ?_
      have hy0 : ContDiffAt ℝ (ℓ : ℕ) y 0 :=
        (hy_cd_open.of_le (by simp)).contDiffAt (Ioo_mem_nhds (by norm_num) (by linarith))
      rw [hg_deriv0 ℓ, huIcc_eq,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht_pos) hy0 ⟨le_rfl, t.2.1⟩]
      simp only [sub_zero, smul_eq_mul]
      ring
    have hy_cd_uIcc : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) y (uIcc 0 t.1) :=
      (hy_cd_open.of_le (by simp)).mono
        (huIcc_eq ▸ (Icc_subset_Icc_right t.2.2).trans hsub_open)
    obtain ⟨ξ, hξ, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (ne_of_lt ht_pos) hy_cd_uIcc
    have hξ_open : ξ ∈ Ioo (-1 : ℝ) (T + 1) := by
      rw [uIoo_of_le t.2.1] at hξ
      exact ⟨by linarith [hξ.1], by linarith [hξ.2, t.2.2]⟩
    rw [htaylor_eq, hrem, sub_zero, abs_div, abs_mul, abs_pow, abs_of_nonneg t.2.1,
      Nat.abs_cast]
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have ht_pow : t.1 ^ (k + 1) ≤ T ^ (k + 1) := pow_le_pow_left₀ t.2.1 t.2.2 (k + 1)
    calc |iteratedDeriv (k + 1) y ξ| * t.1 ^ (k + 1) / ((k + 1).factorial : ℝ)
        ≤ C * T ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          gcongr
          exact hC_bound ξ hξ_open
      _ = M * T * (200 * M * T) ^ k / ((k : ℝ) + 1) ^ 3 := by
          dsimp [C]
          have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
          rw [Nat.factorial_succ, pow_succ']
          push_cast
          field_simp [hkfac, hk1]
          ring

end Papers.arxiv_2011_09573

end
