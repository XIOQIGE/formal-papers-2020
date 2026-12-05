module

/- Source paper attribution (adapted work):
   Adapted from: Jin Zhang and Yanhui Lv, "Finite element method for singularly perturbed
   problems with two parameters on a Bakhvalov-type mesh in 2D", arXiv:2011.12718 (v1),
   https://arxiv.org/abs/2011.12718. Copyright (c) 2020 Jin Zhang and Yanhui Lv, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2011_12718.BakhvalovMesh
public import Papers.arxiv_2011_12718.FiniteElement

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Modified Interpolant Projection Bounds (`arXiv:2011.12718v1`, §4)

Formalizes the energy-norm and $L^2$-norm bounds for the Zhang–Lv strip-correction operators
`projP` and `projTheta` from Lemmas 7–8 (`\label{eq:Interpolation-E-energy}`, lines 869–870;
`\label{eq:Interpolation-E-2}`, lines 1170–1171) and Theorem 1 (line 1750), proved under standard
Lean axioms.

## Main declarations
- Individual projection energy bounds (Lemmas 7–8):
  `exists_projP_e11_energy_bound`, `exists_projP_e32_energy_bound`,
  `exists_projP_e33_energy_bound`, `exists_projTheta_e11_energy_bound`,
  `exists_projTheta_e32_energy_bound`, `exists_projTheta_e33_energy_bound`.
- Combined energy and $L^2$ projection bounds (Lemmas 7–8 and Theorem 1):
  `lemma7_8_proj_bounds`.

## Source correspondence
- `V6-11-20.tex`: §4, Lemma 7 (`\label{eq:Interpolation-E-energy}`,
  lines 869–870), Lemma 8 (`\label{eq:Interpolation-E-2}`, lines 1170–1171), and Theorem 1
  (line 1750).

## Formalization notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange MeasureTheory Set

/-! ### 1. Scaling, Algebraic Helpers, and Cellwise Basis Localization -/

section ScalingAndHelpers

private def eps1Mu1Const (bStar lam beta : ℝ) : ℝ :=
  (max (bStar / beta) lam + max (Real.sqrt beta)⁻¹ (Real.sqrt beta)) *
    (beta / bStar + Real.sqrt beta)

private lemma eps1Mu1Const_pos {bStar lam beta : ℝ} (hlam : 0 < lam) (hlb : lam ≤ bStar)
    (hbeta : 0 < beta) : 0 < eps1Mu1Const bStar lam beta := by
  have hb : 0 < bStar := hlam.trans_le hlb
  have h1 : 0 < max (bStar / beta) lam + max (Real.sqrt beta)⁻¹ (Real.sqrt beta) := by
    have := div_pos hb hbeta; have := Real.sqrt_pos.mpr hbeta
    linarith [le_max_left (bStar / beta) lam, le_max_right (Real.sqrt beta)⁻¹ (Real.sqrt beta)]
  have h2 : 0 < beta / bStar + Real.sqrt beta := by positivity
  exact mul_pos h1 h2

private lemma eps1_mul_mu1_le_const {bStar lam beta ε₁ ε₂ : ℝ} {N : ℕ}
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hN : 0 < N) (hmu : (mu0 bStar beta ε₁ ε₂)⁻¹ ≤ (N : ℝ)⁻¹) :
    ε₁ * mu1 lam beta ε₁ ε₂ ≤ eps1Mu1Const bStar lam beta * (N : ℝ)⁻¹ := by
  have hb : 0 < bStar := hlam.trans_le hlb
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 := (le_max_right _ _).trans (max_inv_mu0_eps1_mu1_le hb hlam hbeta hε₁ hε₂)
  rcases eps1_and_eps2_le_of_inv_mu0_le hb hbeta hε₁ hε₂ hN hmu with ⟨hε1N, hε2N⟩
  have hε2' : ε₂ ≤ (beta / bStar) * (N : ℝ)⁻¹ := by simpa [zpow_neg_one] using hε2N
  have hsε1 : Real.sqrt ε₁ ≤ Real.sqrt beta * (N : ℝ)⁻¹ := by
    have hsq : ε₁ ≤ (Real.sqrt beta * (N : ℝ)⁻¹) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hbeta.le, inv_pow]
      simpa [zpow_neg, zpow_two, div_eq_mul_inv] using hε1N
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hC0 : 0 ≤ max (bStar / beta) lam + max (Real.sqrt beta)⁻¹ (Real.sqrt beta) := by
    have := div_pos hb hbeta; have := Real.sqrt_pos.mpr hbeta
    linarith [le_max_left (bStar / beta) lam, le_max_right (Real.sqrt beta)⁻¹ (Real.sqrt beta)]
  have hsum : ε₂ + Real.sqrt ε₁ ≤ (beta / bStar + Real.sqrt beta) * (N : ℝ)⁻¹ := by
    nlinarith [hε2', hsε1]
  exact h1.trans ((mul_le_mul_of_nonneg_left hsum hC0).trans_eq (by dsimp [eps1Mu1Const]; ring))

private lemma rpow_neg_le_of_le {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b) :
    (N : ℝ) ^ (-b) ≤ (N : ℝ) ^ (-a) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (neg_le_neg hab)

private lemma l2Norm_le_energyNorm {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (u : ℝ × ℝ → ℝ) :
    l2Norm u ≤ energyNorm ε₁ u := l2NormOn_le_energyNormOn hε₁ unitSquareOpen u

private lemma energyNorm_finset_sum_le {ι : Type*} (S : Finset ι) {T : TensorMesh}
    (hT : T.IsRegular) {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ i ∈ S, T.IsPiecewiseC1 (f i)) :
    energyNorm ε₁ (fun p ↦ ∑ i ∈ S, f i p) ≤ ∑ i ∈ S, energyNorm ε₁ (f i) := by
  classical
  suffices T.IsPiecewiseC1 (fun p ↦ ∑ i ∈ S, f i p) ∧
      energyNorm ε₁ (fun p ↦ ∑ i ∈ S, f i p) ≤ ∑ i ∈ S, energyNorm ε₁ (f i) from this.2
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simpa only [Finset.sum_empty] using
        (TensorMesh.IsPiecewiseC1.of_contDiff (contDiff_const (c := (0 : ℝ)))), ?_⟩
    rw [show (fun _ : ℝ × ℝ ↦ ∑ i ∈ (∅ : Finset ι), f i _) = 0 from funext fun _ ↦ by simp,
      energyNorm_def, energyNormOn_zero, Finset.sum_empty]
  | @insert a S ha ih =>
    obtain ⟨hc1, hle⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a S)
    rw [show (fun p ↦ ∑ i ∈ insert a S, f i p) = f a + fun p ↦ ∑ i ∈ S, f i p from
      funext fun _ ↦ Finset.sum_insert ha]
    exact ⟨hfa.add hc1, (TensorMesh.energyNorm_add_le_of_isPiecewiseC1 hT hε₁ hfa hc1).trans
      (by rw [Finset.sum_insert ha]; linarith)⟩

private lemma openRect_subset_rect (T : TensorMesh) (m n : ℕ) :
    T.openRect m n ⊆ T.rect m n := by
  rw [T.openRect_eq_openRectSet, T.rect_eq_rectSet]
  exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

private lemma partialDerivX_eq_of_eqOn_openRect {T : TensorMesh} {m n : ℕ} {u g : ℝ × ℝ → ℝ}
    (hEq : Set.EqOn u g (T.openRect m n)) {p : ℝ × ℝ} (hp : p ∈ T.openRect m n) :
    partialDerivX u p = partialDerivX g p := by
  rw [T.openRect_eq_openRectSet, mem_openRectSet_iff] at hp
  refine Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds hp.1 hp.2.1)
    fun _ hs ↦ hEq (by
      rw [T.openRect_eq_openRectSet, mem_openRectSet_iff]; exact ⟨hs.1, hs.2, hp.2.2⟩))

private lemma partialDerivY_eq_of_eqOn_openRect {T : TensorMesh} {m n : ℕ} {u g : ℝ × ℝ → ℝ}
    (hEq : Set.EqOn u g (T.openRect m n)) {p : ℝ × ℝ} (hp : p ∈ T.openRect m n) :
    partialDerivY u p = partialDerivY g p := by
  rw [T.openRect_eq_openRectSet, mem_openRectSet_iff] at hp
  refine Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds hp.2.2.1 hp.2.2.2)
    fun _ ht ↦ hEq (by
      rw [T.openRect_eq_openRectSet, mem_openRectSet_iff]; exact ⟨hp.1, hp.2.1, ht.1, ht.2⟩))

private lemma l2NormSqOn_rect_eq_of_eqOn_openRect (T : TensorMesh) (m n : ℕ)
    {u g : ℝ × ℝ → ℝ} (hEq : Set.EqOn u g (T.openRect m n)) :
    l2NormSqOn (T.rect m n) u = l2NormSqOn (T.rect m n) g ∧
    l2NormSqOn (T.rect m n) (partialDerivX u) = l2NormSqOn (T.rect m n) (partialDerivX g) ∧
    l2NormSqOn (T.rect m n) (partialDerivY u) = l2NormSqOn (T.rect m n) (partialDerivY g) := by
  have hm : MeasurableSet (T.openRect m n) := by
    rw [T.openRect_eq_openRectSet]; exact measurableSet_openRectSet _ _ _ _
  have hc := T.rect_ae_eq_openRect m n
  refine ⟨?_, ?_, ?_⟩
  · rw [l2NormSqOn_congr_set hc, l2NormSqOn_congr_set hc]; exact l2NormSqOn_congr hm hEq
  · rw [l2NormSqOn_congr_set hc, l2NormSqOn_congr_set hc]
    exact l2NormSqOn_congr hm fun _ hp ↦ partialDerivX_eq_of_eqOn_openRect hEq hp
  · rw [l2NormSqOn_congr_set hc, l2NormSqOn_congr_set hc]
    exact l2NormSqOn_congr hm fun _ hp ↦ partialDerivY_eq_of_eqOn_openRect hEq hp

private lemma energyNormSqOn_rect_eq_zero_of_eqOn_openRect (T : TensorMesh) (ε₁ : ℝ) (m n : ℕ)
    {u : ℝ × ℝ → ℝ} (h0 : Set.EqOn u 0 (T.openRect m n)) :
    energyNormSqOn ε₁ (T.rect m n) u = 0 := by
  obtain ⟨hu, hx, hy⟩ := l2NormSqOn_rect_eq_of_eqOn_openRect T m n h0
  rw [energyNormSqOn_def, h1SeminormSqOn_def, hu, hx, hy,
    (funext partialDerivX_zero : partialDerivX 0 = 0),
    (funext partialDerivY_zero : partialDerivY 0 = 0), l2NormSqOn_zero]
  ring

private lemma energyNormSqOn_rect_eq_zero_of_eqOn_rect (T : TensorMesh) (ε₁ : ℝ) (m n : ℕ)
    {u : ℝ × ℝ → ℝ} (h0 : Set.EqOn u 0 (T.rect m n)) :
    energyNormSqOn ε₁ (T.rect m n) u = 0 :=
  energyNormSqOn_rect_eq_zero_of_eqOn_openRect T ε₁ m n (h0.mono (openRect_subset_rect T m n))

private def cellIdx (k m : ℕ) (r : Fin (k + 1)) : ℕ × ℕ :=
  if (r : ℕ) < k then (m, (r : ℕ)) else (m + 1, 0)

private lemma cellIdx_mem {N k m : ℕ} (hk : 1 ≤ k) (hm : m < N) (r : Fin (k + 1)) :
    cellIdx k m r ∈ nodeFinset N k := by
  unfold cellIdx; split_ifs with hr
  · exact mem_nodeFinset_iff.mpr (Or.inl ⟨hm, hr⟩)
  · exact (eq_or_lt_of_le (Nat.succ_le_of_lt hm)).elim
      (fun hEq ↦ mem_nodeFinset_iff.mpr (Or.inr ⟨hEq, rfl⟩))
      (fun hlt ↦ mem_nodeFinset_iff.mpr (Or.inl ⟨hlt, hk⟩))

private lemma cellIdx_injective (k m : ℕ) : Function.Injective (cellIdx k m) := fun r₁ r₂ h ↦ by
  unfold cellIdx at h
  by_cases h1 : (r₁ : ℕ) < k <;> by_cases h2 : (r₂ : ℕ) < k <;>
    simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at h <;> (ext; omega)

private lemma subnodeX_cellIdx (T : TensorMesh) {k m : ℕ} (hk : 1 ≤ k) (r : Fin (k + 1)) :
    T.subnodeX k (cellIdx k m r).1 (cellIdx k m r).2 = localNode k (T.x m) (T.x (m + 1)) r := by
  unfold cellIdx; split_ifs with hr
  · simp [TensorMesh.subnodeX_def, TensorMesh.hx_def, localNode_def, refNode_def]
  · have hlast : r = Fin.last k := by ext; simp; omega
    rw [hlast, TensorMesh.subnodeX_zero, localNode_last hk]

private lemma subnodeX_injOn {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    {q₁ q₂ : ℕ × ℕ} (hq₁ : q₁ ∈ nodeFinset T.N k) (hq₂ : q₂ ∈ nodeFinset T.N k)
    (heq : T.subnodeX k q₁.1 q₁.2 = T.subnodeX k q₂.1 q₂.2) : q₁ = q₂ := by
  have hbnd : ∀ {q : ℕ × ℕ}, q ∈ nodeFinset T.N k →
      T.x q.1 ≤ T.subnodeX k q.1 q.2 ∧ (q.1 < T.N → T.subnodeX k q.1 q.2 < T.x (q.1 + 1)) := by
    intro q hq; rcases mem_nodeFinset_iff.mp hq with ⟨hi, hs⟩ | ⟨hN, hs⟩
    · have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hxp := hT.hx_pos hi
      rw [TensorMesh.subnodeX_def]
      refine ⟨by linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg q.2) hkr.le) hxp.le], fun _ ↦ ?_⟩
      have hlt := mul_lt_of_lt_one_left hxp ((div_lt_one hkr).mpr (Nat.cast_lt.mpr hs))
      rw [TensorMesh.hx_def] at hlt ⊢; linarith
    · rw [hs, TensorMesh.subnodeX_zero]; exact ⟨le_rfl, fun h ↦ by omega⟩
  have hleN : ∀ {q : ℕ × ℕ}, q ∈ nodeFinset T.N k → q.1 ≤ T.N := fun hq ↦
    (mem_nodeFinset_iff.mp hq).elim (fun h ↦ h.1.le) (fun h ↦ h.1.le)
  have hnot_lt : ∀ {a b : ℕ × ℕ}, a ∈ nodeFinset T.N k → b ∈ nodeFinset T.N k →
      T.subnodeX k a.1 a.2 = T.subnodeX k b.1 b.2 → ¬ a.1 < b.1 := fun ha hb hab hlt ↦ by
    have h1 := (hbnd ha).2 (hlt.trans_le (hleN hb))
    have h2 := hT.x_le_x (Nat.succ_le_of_lt hlt) (hleN hb)
    linarith [(hbnd hb).1]
  have h1 : q₁.1 = q₂.1 :=
    le_antisymm (not_lt.mp (hnot_lt hq₂ hq₁ heq.symm)) (not_lt.mp (hnot_lt hq₁ hq₂ heq))
  rcases mem_nodeFinset_iff.mp hq₁ with ⟨hi₁, _⟩ | ⟨hiN₁, hs₁⟩
  · rw [h1, TensorMesh.subnodeX_def, TensorMesh.subnodeX_def] at heq
    have hdiv : (q₁.2 : ℝ) / k = (q₂.2 : ℝ) / k :=
      mul_right_cancel₀ (hT.hx_pos (h1 ▸ hi₁)).ne' (add_left_cancel heq)
    exact Prod.ext h1 (Nat.cast_inj.mp ((div_left_inj₀ (Nat.cast_ne_zero.mpr (by omega))).mp hdiv))
  · rcases mem_nodeFinset_iff.mp hq₂ with ⟨hi₂, _⟩ | ⟨_, hs₂⟩
    · exact absurd (h1 ▸ hiN₁) hi₂.ne
    · exact Prod.ext h1 (hs₁.trans hs₂.symm)

private lemma hat2D_eq_local_on_rect {T : TensorMesh} (hT : T.IsRegular) {k i s j t m n : ℕ}
    (hk : 1 ≤ k) (hix : (i, s) ∈ nodeFinset T.N k) (hjy : (j, t) ∈ nodeFinset T.N k)
    (hm : m < T.N) (hn : n < T.N) {p : ℝ × ℝ} (hp : p ∈ T.rect m n) :
    T.hat2D k i s j t p = ∑ r₁ : Fin (k + 1), ∑ r₂ : Fin (k + 1),
      (if cellIdx k m r₁ = (i, s) ∧ cellIdx k n r₂ = (j, t) then 1 else 0) *
        scaledBasis k (T.x m) (T.x (m + 1)) r₁ p.1 *
        scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2 := by
  let δ : ℝ × ℝ → ℝ := fun q ↦ if q = (T.subnodeX k i s, T.subnodeY k j t) then 1 else 0
  have hL : T.lagrangeInterp k δ p = T.hat2D k i s j t p := by
    rw [TensorMesh.lagrangeInterp_def, Finset.sum_eq_single (i, s)
      (fun q₁ hq₁ hne ↦ Finset.sum_eq_zero fun q₂ _ ↦ by
        have hne_pt : (T.subnodeX k q₁.1 q₁.2, T.subnodeY k q₂.1 q₂.2) ≠
            (T.subnodeX k i s, T.subnodeY k j t) :=
          fun h ↦ hne (subnodeX_injOn hT hk hq₁ hix (Prod.mk.inj h).1)
        dsimp [δ]; rw [ite_eq_right (fun h ↦ hne_pt h), zero_mul])
      (fun h ↦ absurd hix h), Finset.sum_eq_single (j, t)
      (fun q₂ hq₂ hne ↦ by
        have hne_pt : (T.subnodeX k i s, T.subnodeY k q₂.1 q₂.2) ≠
            (T.subnodeX k i s, T.subnodeY k j t) :=
          fun h ↦ hne (subnodeX_injOn (T.isRegular_swap_iff.mpr hT) hk hq₂ hjy (Prod.mk.inj h).2)
        dsimp [δ]; rw [ite_eq_right (fun h ↦ hne_pt h), zero_mul])
      (fun h ↦ absurd hjy h)]
    dsimp [δ]; rw [ite_eq_left rfl, one_mul]
  rw [← hL, hT.lagrangeInterp_eq_on_rect hk δ hm hn hp]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have hx_iff : localNode k (T.x m) (T.x (m + 1)) r₁ = T.subnodeX k i s ↔
      cellIdx k m r₁ = (i, s) := by
    rw [← subnodeX_cellIdx T hk r₁]
    exact ⟨fun h ↦ subnodeX_injOn hT hk (cellIdx_mem hk hm r₁) hix h, fun h ↦ by rw [h]⟩
  have hy_iff : localNode k (T.y n) (T.y (n + 1)) r₂ = T.subnodeY k j t ↔
      cellIdx k n r₂ = (j, t) := by
    change localNode k (T.swap.x n) (T.swap.x (n + 1)) r₂ = T.swap.subnodeX k j t ↔
      cellIdx k n r₂ = (j, t)
    rw [← subnodeX_cellIdx T.swap hk r₂]
    exact ⟨fun h ↦ subnodeX_injOn (T.isRegular_swap_iff.mpr hT) hk (cellIdx_mem hk hn r₂) hjy h,
      fun h ↦ by rw [h]⟩
  simp only [δ, Prod.mk.injEq, hx_iff, hy_iff]

private lemma hat2D_eq_zero_on_rect_of_miss {T : TensorMesh} (hT : T.IsRegular)
    {k i s j t m n : ℕ} (hk : 1 ≤ k) (hix : (i, s) ∈ nodeFinset T.N k)
    (hjy : (j, t) ∈ nodeFinset T.N k) (hm : m < T.N) (hn : n < T.N)
    (hmiss : (∀ r₁ : Fin (k + 1), cellIdx k m r₁ ≠ (i, s)) ∨
      (∀ r₂ : Fin (k + 1), cellIdx k n r₂ ≠ (j, t))) :
    Set.EqOn (T.hat2D k i s j t) 0 (T.rect m n) := fun p hp ↦ by
  rw [hat2D_eq_local_on_rect hT hk hix hjy hm hn hp]
  exact Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦ by
    rcases hmiss with hx | hy
    · simp [hx r₁]
    · simp [hy r₂]

private lemma hat2D_col_normalize (T : TensorMesh) {k i s : ℕ} (hk : 1 ≤ k) (hi : i + 1 < T.N)
    (hs : s ∈ Finset.Icc 1 k) :
    ∃ i' s', (i', s') ∈ nodeFinset T.N k ∧
      (∀ j t p, T.hat2D k i s j t p = T.hat2D k i' s' j t p) ∧
      ((i' = i ∧ 1 ≤ s' ∧ s' < k) ∨ (i' = i + 1 ∧ s' = 0)) := by
  have hs' := Finset.mem_Icc.mp hs
  rcases eq_or_lt_of_le hs'.2 with rfl | hsk
  · refine ⟨i + 1, 0, mem_nodeFinset_iff.mpr (Or.inl ⟨hi, hk⟩), fun j t p ↦ ?_, Or.inr ⟨rfl, rfl⟩⟩
    rw [TensorMesh.hat2D_def, TensorMesh.hat2D_def, TensorMesh.hatX_def, TensorMesh.hatX_def,
      hat1D_last_eq_succ_zero hk (by omega)]
  · exact ⟨i, s, mem_nodeFinset_iff.mpr (Or.inl ⟨by omega, hsk⟩), fun _ _ _ ↦ rfl,
      Or.inl ⟨rfl, hs'.1, hsk⟩⟩

end ScalingAndHelpers

/-! ### 2. Energy and $L^2$ Bounds for `projP` and `projTheta` (Lemmas 7–8) -/

section ProjPAndProjTheta

private lemma subnodeX_right_trans_le {N k s : ℕ} {tau p delta mu0Val mu1Val ε₁ : ℝ}
    (hpar : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) (hs : s ≤ k) :
    let T := bakhvalovMesh N tau p delta mu0Val mu1Val ε₁
    T.subnodeX k (3 * N / 4) s ∈ Set.Icc (0 : ℝ) 1 ∧
      T.subnodeX k (3 * N / 4) s ≤ T.x (3 * N / 4 + 1) := by
  intro T
  have hT := isRegular_bakhvalovMesh hpar
  have hN8 := hpar.N_ge_eight; have hN4 := hpar.four_dvd; have hk := hpar.k_ge_one
  refine ⟨hT.subnodeX_mem_Icc (by simp only [bakhvalovMesh_N]; omega) hs, ?_⟩
  rw [TensorMesh.subnodeX_def]
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hq : (s : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkr).mpr (Nat.cast_le.mpr hs)
  have hxp : 0 < T.hx (3 * N / 4) := hT.hx_pos (by simp only [bakhvalovMesh_N]; omega)
  have hle : ((s : ℝ) / (k : ℝ)) * T.hx (3 * N / 4) ≤ T.hx (3 * N / 4) :=
    mul_le_of_le_one_left hxp.le hq
  rw [TensorMesh.hx_def] at hle ⊢; linarith

private lemma exp_subnodeX_right_trans_le {N k s : ℕ} {tau p delta mu0Val mu1Val ε₁ : ℝ}
    (hpar : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) (hs : s ≤ k) :
    let T := bakhvalovMesh N tau p delta mu0Val mu1Val ε₁
    Real.exp (-p * mu1Val * (1 - T.subnodeX k (3 * N / 4) s)) ≤
      (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau) := by
  intro T
  have hle := (subnodeX_right_trans_le hpar hs).2
  have hpm : 0 ≤ p * mu1Val := mul_nonneg hpar.p_pos.le hpar.mu1_pos.le
  exact (Real.exp_le_exp.mpr (by nlinarith)).trans (exp_one_sub_x_right_trans_le hpar)

private lemma hx_right_strip_bounds {N k m : ℕ} {tau p delta mu0Val mu1Val ε₁ : ℝ}
    (hpar : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hm : m = 3 * N / 4 ∨ m = 3 * N / 4 + 1) :
    let T := bakhvalovMesh N tau p delta mu0Val mu1Val ε₁
    (tau / (4 * p)) * mu1Val⁻¹ ≤ T.hx m ∧ T.hx m ≤ (4 * tau / p) * (N : ℝ)⁻¹ := by
  intro T
  have htau := hpar.tau_pos; have hp := hpar.p_pos; have hm1 := hpar.mu1_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hpar.N_pos
  rcases hm with rfl | rfl
  · rcases hx_right_trans_bounds hpar with ⟨hl, hu⟩
    refine ⟨(by field_simp [hp.ne', hm1.ne']; linarith :
      (tau / (4 * p)) * mu1Val⁻¹ ≤ (tau / (2 * p)) * mu1Val⁻¹).trans hl, hu⟩
  · rcases hx_right_penult_bounds hpar with ⟨hl, hu⟩
    have hm1N : mu1Val⁻¹ ≤ (N : ℝ)⁻¹ := hpar.inv_mu1_le_inv_mu0.trans hpar.inv_mu0_le_inv_N
    refine ⟨hl, hu.trans ?_⟩
    calc (tau / p) * mu1Val⁻¹ ≤ (tau / p) * (N : ℝ)⁻¹ := by gcongr
      _ ≤ (4 * tau / p) * (N : ℝ)⁻¹ := by
          have : 0 ≤ (tau / p) * (N : ℝ)⁻¹ := by positivity
          linarith [show (4 * tau / p) * (N : ℝ)⁻¹ = 4 * ((tau / p) * (N : ℝ)⁻¹) by ring]

private lemma hy_boundary_cell_bounds {N k n₀ : ℕ} {tau p delta bStar lam beta ε₁ ε₂ : ℝ}
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hε₂ : 0 < ε₂)
    (hpar : IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁)
    (hn : n₀ = 0 ∨ n₀ = N - 1) :
    let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
    (tau / delta) * Real.sqrt ε₁ * (N : ℝ)⁻¹ ≤ T.hy n₀ ∧
      T.hy n₀ ≤ (tau / delta) * Real.sqrt ε₁ := by
  intro T
  have heq : T.hy n₀ = T.hy 0 := by
    rcases hn with rfl | rfl
    · rfl
    · simpa using hy_bakhvalovMesh_sub hpar.four_dvd hpar.N_pos tau p delta
        (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ (j := 0) hpar.N_pos
  rw [heq]
  have hε1N := (eps1_and_eps2_le_of_inv_mu0_le (hlam.trans_le hlb) hbeta hpar.eps1_pos hε₂
    hpar.N_pos hpar.inv_mu0_le_inv_N).1
  exact ⟨hy_zero_ge hpar,
    (hy_mono_left hpar (Nat.zero_le _) le_rfl).trans (hy_left_penult_bounds hpar hbeta hε1N).2⟩

private def thetaCellConst (k : ℕ) (tau p delta bStar lam beta : ℝ) : ℝ :=
  (refBasisDerivLinfConst k) ^ 2 * (refBasisLinfConst k) ^ 2 *
      ((4 * p / delta) * eps1Mu1Const bStar lam beta + 4 * delta / p) +
    (refBasisLinfConst k) ^ 4 * (4 * tau ^ 2 / (p * delta))

private lemma energyNorm_hat2D_theta_le {N k s j_end : ℕ}
    {tau p delta bStar lam beta ε₁ ε₂ : ℝ}
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hε₂ : 0 < ε₂)
    (hpar : IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁)
    (hs : s ∈ Finset.Icc 1 k) (hj : j_end = 0 ∨ j_end = N) :
    let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
    energyNorm ε₁ (T.hat2D k (3 * N / 4) s j_end 0) ≤
      Real.sqrt (2 * thetaCellConst k tau p delta bStar lam beta) * ε₁ ^ (1 / 4 : ℝ) := by
  intro T
  have hT := isRegular_bakhvalovMesh hpar
  have hN8 := hpar.N_ge_eight; have hN4 := hpar.four_dvd; have hk := hpar.k_ge_one
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hpar.N_pos
  have htau := hpar.tau_pos; have hp := hpar.p_pos; have hd := hpar.delta_pos
  have hε₁ := hpar.eps1_pos; have hsε := Real.sqrt_pos.mpr hε₁
  have hmu1 := hpar.mu1_pos
  have hCmu_pos := eps1Mu1Const_pos hlam hlb hbeta
  have hε1mu1 := eps1_mul_mu1_le_const hlam hlb hbeta hε₁ hε₂ hpar.N_pos hpar.inv_mu0_le_inv_N
  have hNinv_le1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
  have hCcell_nn : 0 ≤ thetaCellConst k tau p delta bStar lam beta := by
    have := refBasisLinfConst_pos k; have := refBasisDerivLinfConst_pos k
    dsimp [thetaCellConst]; positivity
  set n₀ : ℕ := if j_end = 0 then 0 else N - 1
  have hn₀_lt : n₀ < N := by dsimp [n₀]; split_ifs <;> omega
  have hn₀_or : n₀ = 0 ∨ n₀ = N - 1 := by
    dsimp [n₀]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hTN : T.N = N := bakhvalovMesh_N N tau p delta _ _ ε₁
  obtain ⟨i', s', hix', h2d_eq, hi'cases⟩ :=
    hat2D_col_normalize T hk (i := 3 * N / 4) (by rw [hTN]; omega) hs
  have hjy : (j_end, 0) ∈ nodeFinset T.N k := by
    rw [hTN]; rcases hj with rfl | rfl
    · exact mem_nodeFinset_iff.mpr (Or.inl ⟨hpar.N_pos, hk⟩)
    · exact mem_nodeFinset_iff.mpr (Or.inr ⟨rfl, rfl⟩)
  have hc1 := (hT.hat2D_isPiecewiseQk hk (3 * N / 4) s j_end 0).isPiecewiseC1
  have hsplit := hT.energyNormSq_eq_sum_cells ε₁
    (fun m hm n hn ↦ hc1.integrableOn_sq_rect hT hm hn)
    (fun m hm n hn ↦ hc1.integrableOn_partialDerivX_sq_rect hm hn)
    (fun m hm n hn ↦ hc1.integrableOn_partialDerivY_sq_rect hm hn)
  have hzero_cell : ∀ m < N, ∀ n < N,
      ¬ ((m = 3 * N / 4 ∨ m = 3 * N / 4 + 1) ∧ n = n₀) →
      energyNormSqOn ε₁ (T.rect m n) (T.hat2D k (3 * N / 4) s j_end 0) = 0 := by
    intro m hm n hn hnot
    have hEq0 : Set.EqOn (T.hat2D k (3 * N / 4) s j_end 0) 0 (T.rect m n) := by
      have hmiss : (∀ r₁ : Fin (k + 1), cellIdx k m r₁ ≠ (i', s')) ∨
          (∀ r₂ : Fin (k + 1), cellIdx k n r₂ ≠ (j_end, 0)) := by
        by_cases hm_ok : m = 3 * N / 4 ∨ m = 3 * N / 4 + 1
        · refine Or.inr fun r₂ h ↦ hnot ⟨hm_ok, ?_⟩
          unfold cellIdx at h; split_ifs at h with hr₂
          · rcases Prod.mk.inj h with ⟨h1, _⟩
            rcases hj with hj0 | hjN
            · simp [n₀, hj0, h1]
            · omega
          · rcases Prod.mk.inj h with ⟨h1, _⟩
            rcases hj with hj0 | hjN
            · omega
            · have hne0 : j_end ≠ 0 := by omega
              dsimp [n₀]; rw [ite_eq_right hne0]; omega
        · refine Or.inl fun r₁ h ↦ hm_ok ?_
          unfold cellIdx at h; split_ifs at h with hr₁
          · rcases Prod.mk.inj h with ⟨h1, _⟩
            exact hi'cases.elim (fun h' ↦ Or.inl (h1.trans h'.1)) (fun h' ↦ Or.inr (h1.trans h'.1))
          · rcases Prod.mk.inj h with ⟨h1, h2⟩
            rcases hi'cases with ⟨_, hs1, _⟩ | ⟨hi', _⟩
            · omega
            · exact Or.inl (by omega)
      intro q hq; rw [h2d_eq j_end 0 q]
      exact hat2D_eq_zero_on_rect_of_miss hT hk hix' hjy (hTN ▸ hm) (hTN ▸ hn) hmiss hq
    exact energyNormSqOn_rect_eq_zero_of_eqOn_rect T ε₁ m n hEq0
  have hcell_bd : ∀ m : ℕ, (m = 3 * N / 4 ∨ m = 3 * N / 4 + 1) →
      energyNormSqOn ε₁ (T.rect m n₀) (T.hat2D k (3 * N / 4) s j_end 0) ≤
        thetaCellConst k tau p delta bStar lam beta * Real.sqrt ε₁ := by
    intro m hm_or
    have hm_lt : m < T.N := by rw [hTN]; rcases hm_or with rfl | rfl <;> omega
    have hn₀T : n₀ < T.N := by rw [hTN]; exact hn₀_lt
    have hi_mem : (3 * N / 4, s) ∈ nodeFinset T.N k ∨ (s = k ∧ 3 * N / 4 < T.N) := by
      have hs' := Finset.mem_Icc.mp hs
      rcases eq_or_lt_of_le hs'.2 with rfl | hsk
      · exact Or.inr ⟨rfl, by rw [hTN]; omega⟩
      · exact Or.inl (mem_nodeFinset_iff.mpr (Or.inl ⟨by rw [hTN]; omega, hsk⟩))
    have hhat := energyNormSqOn_hat2D_rect_le hT hk hε₁.le hi_mem (Or.inl hjy) hm_lt hn₀T
    rcases hx_right_strip_bounds hpar hm_or with ⟨hhx_lo, hhx_hi⟩
    rcases hy_boundary_cell_bounds hlam hlb hbeta hε₂ hpar hn₀_or with ⟨hhy_lo, hhy_hi⟩
    have hhx_inv : (T.hx m)⁻¹ ≤ (4 * p / tau) * mu1 lam beta ε₁ ε₂ :=
      (inv_anti₀ (by positivity : 0 < (tau / (4 * p)) * (mu1 lam beta ε₁ ε₂)⁻¹) hhx_lo).trans_eq
        (by field_simp [htau.ne', hp.ne', hmu1.ne'])
    have hhy_inv : (T.hy n₀)⁻¹ ≤ (delta / tau) * (Real.sqrt ε₁)⁻¹ * (N : ℝ) :=
      (inv_anti₀ (by positivity : 0 < (tau / delta) * Real.sqrt ε₁ * (N : ℝ)⁻¹) hhy_lo).trans_eq
        (by field_simp [htau.ne', hd.ne', hsε.ne', hNpos.ne'])
    have hxp := hT.hx_pos hm_lt; have hyp := hT.hy_pos hn₀T
    have ht1 : ε₁ * ((T.hx m)⁻¹ * T.hy n₀) ≤
        (4 * p / delta) * eps1Mu1Const bStar lam beta * Real.sqrt ε₁ := by
      calc ε₁ * ((T.hx m)⁻¹ * T.hy n₀)
          ≤ ε₁ * (((4 * p / tau) * mu1 lam beta ε₁ ε₂) * ((tau / delta) * Real.sqrt ε₁)) := by
            gcongr
        _ = (4 * p / delta) * (ε₁ * mu1 lam beta ε₁ ε₂) * Real.sqrt ε₁ := by
            field_simp [htau.ne', hd.ne']
        _ ≤ (4 * p / delta) * (eps1Mu1Const bStar lam beta * (N : ℝ)⁻¹) * Real.sqrt ε₁ := by gcongr
        _ ≤ (4 * p / delta) * (eps1Mu1Const bStar lam beta * 1) * Real.sqrt ε₁ := by gcongr
        _ = _ := by ring
    have hsqrt_div : ε₁ * (Real.sqrt ε₁)⁻¹ = Real.sqrt ε₁ := by
      calc ε₁ * (Real.sqrt ε₁)⁻¹
          = (Real.sqrt ε₁ * Real.sqrt ε₁) * (Real.sqrt ε₁)⁻¹ := by
            rw [Real.mul_self_sqrt hε₁.le]
        _ = Real.sqrt ε₁ := by rw [mul_assoc, mul_inv_cancel₀ hsε.ne', mul_one]
    have ht2 : ε₁ * (T.hx m * (T.hy n₀)⁻¹) ≤ (4 * delta / p) * Real.sqrt ε₁ := by
      calc ε₁ * (T.hx m * (T.hy n₀)⁻¹)
          ≤ ε₁ * (((4 * tau / p) * (N : ℝ)⁻¹) *
              ((delta / tau) * (Real.sqrt ε₁)⁻¹ * (N : ℝ))) := by gcongr
        _ = (4 * delta / p) * (ε₁ * (Real.sqrt ε₁)⁻¹) * ((N : ℝ)⁻¹ * (N : ℝ)) := by
            field_simp [htau.ne', hp.ne']
        _ = (4 * delta / p) * Real.sqrt ε₁ := by
            rw [hsqrt_div, inv_mul_cancel₀ hNpos.ne', mul_one]
    have ht3 : T.hx m * T.hy n₀ ≤ (4 * tau ^ 2 / (p * delta)) * Real.sqrt ε₁ := by
      calc T.hx m * T.hy n₀
          ≤ ((4 * tau / p) * (N : ℝ)⁻¹) * ((tau / delta) * Real.sqrt ε₁) := by gcongr
        _ = (4 * tau ^ 2 / (p * delta)) * (N : ℝ)⁻¹ * Real.sqrt ε₁ := by ring
        _ ≤ (4 * tau ^ 2 / (p * delta)) * 1 * Real.sqrt ε₁ := by gcongr
        _ = _ := by ring
    refine hhat.trans ?_
    have hL := refBasisLinfConst_pos k; have hD := refBasisDerivLinfConst_pos k
    have hsum12 : ε₁ * ((refBasisDerivLinfConst k) ^ 2 * (refBasisLinfConst k) ^ 2 *
          ((T.hx m)⁻¹ * T.hy n₀ + T.hx m * (T.hy n₀)⁻¹)) ≤
        (refBasisDerivLinfConst k) ^ 2 * (refBasisLinfConst k) ^ 2 *
          ((4 * p / delta) * eps1Mu1Const bStar lam beta + 4 * delta / p) * Real.sqrt ε₁ := by
      have hr1 : ε₁ * ((refBasisDerivLinfConst k) ^ 2 * (refBasisLinfConst k) ^ 2 *
            ((T.hx m)⁻¹ * T.hy n₀ + T.hx m * (T.hy n₀)⁻¹)) =
          (refBasisDerivLinfConst k) ^ 2 * (refBasisLinfConst k) ^ 2 *
            (ε₁ * ((T.hx m)⁻¹ * T.hy n₀) + ε₁ * (T.hx m * (T.hy n₀)⁻¹)) := by ring
      rw [hr1]
      exact (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)).trans_eq (by ring)
    have hsum3 : (refBasisLinfConst k) ^ 4 * T.hx m * T.hy n₀ ≤
        (refBasisLinfConst k) ^ 4 * (4 * tau ^ 2 / (p * delta)) * Real.sqrt ε₁ := by
      rw [mul_assoc ((refBasisLinfConst k) ^ 4) (T.hx m) (T.hy n₀)]
      exact (mul_le_mul_of_nonneg_left ht3 (by positivity)).trans_eq (by ring)
    dsimp [thetaCellConst]; linarith
  have hsq : energyNormSq ε₁ (T.hat2D k (3 * N / 4) s j_end 0) ≤
      2 * thetaCellConst k tau p delta bStar lam beta * Real.sqrt ε₁ := by
    rw [hsplit, hTN]
    have hsub_m : ({3 * N / 4, 3 * N / 4 + 1} : Finset ℕ) ⊆ Finset.range N := by
      intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rw [Finset.mem_range]; rcases hm with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub_m]
    · rw [Finset.sum_pair (by omega : 3 * N / 4 ≠ 3 * N / 4 + 1)]
      have hinner : ∀ m, (m = 3 * N / 4 ∨ m = 3 * N / 4 + 1) →
          ∑ n ∈ Finset.range N, energyNormSqOn ε₁ (T.rect m n) (T.hat2D k (3 * N / 4) s j_end 0) =
            energyNormSqOn ε₁ (T.rect m n₀) (T.hat2D k (3 * N / 4) s j_end 0) := fun m hm_or ↦
        Finset.sum_eq_single n₀ (fun n hn hne ↦ hzero_cell m
          (by rcases hm_or with rfl | rfl <;> omega) n (Finset.mem_range.mp hn) (fun h ↦ hne h.2))
          (fun h ↦ absurd (Finset.mem_range.mpr hn₀_lt) h)
      rw [hinner _ (Or.inl rfl), hinner _ (Or.inr rfl)]
      linarith [hcell_bd _ (Or.inl rfl), hcell_bd _ (Or.inr rfl)]
    · intro m hm hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact Finset.sum_eq_zero fun n hn ↦
        hzero_cell m (Finset.mem_range.mp hm) n (Finset.mem_range.mp hn) (fun h ↦
          h.1.elim hnot.1 hnot.2)
  have hsqrt4 : Real.sqrt (Real.sqrt ε₁) = ε₁ ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hε₁.le]; norm_num
  have hC2_nn : 0 ≤ 2 * thetaCellConst k tau p delta bStar lam beta := by positivity
  rw [energyNorm_def, energyNormOn_def, ← energyNormSq_def]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul hC2_nn, hsqrt4])

private lemma projTheta_energy_bound_of_nodal {N k : ℕ}
    {tau p delta bStar lam beta ε₁ ε₂ M : ℝ}
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hε₂ : 0 < ε₂) (hM : 0 ≤ M)
    (hpar : IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁)
    {E : ℝ × ℝ → ℝ}
    (hb0 : ∀ s ∈ Finset.Icc 1 k,
      |E ((bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁).subnodeX k
        (3 * N / 4) s, 0)| ≤ M * (N : ℝ) ^ (-tau))
    (hb1 : ∀ s ∈ Finset.Icc 1 k,
      |E ((bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁).subnodeX k
        (3 * N / 4) s, 1)| ≤ M * (N : ℝ) ^ (-tau)) :
    let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
    energyNorm ε₁ (projTheta T k E) ≤
      (2 * (k : ℝ) * M * Real.sqrt (2 * thetaCellConst k tau p delta bStar lam beta)) *
        ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) := by
  intro T
  have hT := isRegular_bakhvalovMesh hpar
  have hk := hpar.k_ge_one; have hε₁ := hpar.eps1_pos
  set B : ℝ := Real.sqrt (2 * thetaCellConst k tau p delta bStar lam beta) * ε₁ ^ (1 / 4 : ℝ)
  have hNpow0 : 0 ≤ (N : ℝ) ^ (-tau) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  let f0 : ℕ → ℝ × ℝ → ℝ := fun s q ↦
    E (T.subnodeX k (3 * N / 4) s, T.subnodeY k 0 0) * T.hat2D k (3 * N / 4) s 0 0 q
  let f1 : ℕ → ℝ × ℝ → ℝ := fun s q ↦
    E (T.subnodeX k (3 * N / 4) s, T.subnodeY k N 0) * T.hat2D k (3 * N / 4) s N 0 q
  have hterm0 : ∀ s ∈ Finset.Icc 1 k,
      energyNorm ε₁ (f0 s) ≤ M * (N : ℝ) ^ (-tau) * B := fun s hs ↦ by
    dsimp [f0]
    rw [energyNorm_def, energyNormOn_const_mul, ← energyNorm_def, TensorMesh.subnodeY_zero,
      hT.2.2.2.2.2.1]
    exact mul_le_mul (hb0 s hs)
      (energyNorm_hat2D_theta_le hlam hlb hbeta hε₂ hpar hs (Or.inl rfl))
      (energyNormOn_nonneg _ _ _) (mul_nonneg hM hNpow0)
  have hterm1 : ∀ s ∈ Finset.Icc 1 k,
      energyNorm ε₁ (f1 s) ≤ M * (N : ℝ) ^ (-tau) * B := fun s hs ↦ by
    dsimp [f1]
    rw [energyNorm_def, energyNormOn_const_mul, ← energyNorm_def, TensorMesh.subnodeY_zero,
      show T.y N = 1 from hT.2.2.2.2.2.2]
    exact mul_le_mul (hb1 s hs)
      (energyNorm_hat2D_theta_le hlam hlb hbeta hε₂ hpar hs (Or.inr rfl))
      (energyNormOn_nonneg _ _ _) (mul_nonneg hM hNpow0)
  have hfun : projTheta T k E = (fun q ↦ ∑ s ∈ Finset.Icc 1 k, f0 s q) +
      (fun q ↦ ∑ s ∈ Finset.Icc 1 k, f1 s q) := by
    ext q; exact projTheta_def T k E q
  have hf0 : ∀ s ∈ Finset.Icc 1 k, T.IsPiecewiseC1 (f0 s) := fun s _ ↦
    ((hT.hat2D_isPiecewiseQk hk (3 * N / 4) s 0 0).const_mul _).isPiecewiseC1
  have hf1 : ∀ s ∈ Finset.Icc 1 k, T.IsPiecewiseC1 (f1 s) := fun s _ ↦
    ((hT.hat2D_isPiecewiseQk hk (3 * N / 4) s N 0).const_mul _).isPiecewiseC1
  have hc1_0 : T.IsPiecewiseC1 (fun q ↦ ∑ s ∈ Finset.Icc 1 k, f0 s q) :=
    (TensorMesh.IsPiecewiseQk.finset_sum _ fun s _ ↦
      (hT.hat2D_isPiecewiseQk hk (3 * N / 4) s 0 0).const_mul _).isPiecewiseC1
  have hc1_1 : T.IsPiecewiseC1 (fun q ↦ ∑ s ∈ Finset.Icc 1 k, f1 s q) :=
    (TensorMesh.IsPiecewiseQk.finset_sum _ fun s _ ↦
      (hT.hat2D_isPiecewiseQk hk (3 * N / 4) s N 0).const_mul _).isPiecewiseC1
  have hcard : ((Finset.Icc 1 k).card : ℝ) = (k : ℝ) := by simp
  have hle0 := (energyNorm_finset_sum_le (Finset.Icc 1 k) hT hε₁.le hf0).trans
    ((Finset.sum_le_sum hterm0).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard]))
  have hle1 := (energyNorm_finset_sum_le (Finset.Icc 1 k) hT hε₁.le hf1).trans
    ((Finset.sum_le_sum hterm1).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard]))
  rw [hfun]
  calc energyNorm ε₁ _
      ≤ energyNorm ε₁ (fun q ↦ ∑ s ∈ Finset.Icc 1 k, f0 s q) +
          energyNorm ε₁ (fun q ↦ ∑ s ∈ Finset.Icc 1 k, f1 s q) :=
        TensorMesh.energyNorm_add_le_of_isPiecewiseC1 hT hε₁.le hc1_0 hc1_1
    _ ≤ (k : ℝ) * (M * (N : ℝ) ^ (-tau) * B) + (k : ℝ) * (M * (N : ℝ) ^ (-tau) * B) :=
        add_le_add hle0 hle1
    _ = (2 * (k : ℝ) * M * Real.sqrt (2 * thetaCellConst k tau p delta bStar lam beta)) *
          ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) := by dsimp [B]; ring

private def projPTerm (T : TensorMesh) (k s : ℕ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (∑ j ∈ Finset.range T.N, ∑ t ∈ Finset.range k,
      v (T.subnodeX k (3 * T.N / 4) s, T.subnodeY k j t) * T.hat2D k (3 * T.N / 4) s j t p) +
    v (T.subnodeX k (3 * T.N / 4) s, T.subnodeY k T.N 0) * T.hat2D k (3 * T.N / 4) s T.N 0 p

private lemma projPTerm_isPiecewiseC1 {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (s : ℕ) (v : ℝ × ℝ → ℝ) : T.IsPiecewiseC1 (projPTerm T k s v) :=
  (TensorMesh.IsPiecewiseQk.add
    (TensorMesh.IsPiecewiseQk.finset_sum _ fun _ _ ↦ TensorMesh.IsPiecewiseQk.finset_sum _ fun _ _ ↦
      (hT.hat2D_isPiecewiseQk hk _ _ _ _).const_mul _)
    ((hT.hat2D_isPiecewiseQk hk _ _ _ _).const_mul _)).isPiecewiseC1

private lemma projPTerm_eq_on_rect {T : TensorMesh} (hT : T.IsRegular) (hN : 8 ≤ T.N)
    {k s m n : ℕ} (hk : 1 ≤ k) (hs : s ∈ Finset.Icc 1 k) (hm : m < T.N) (hn : n < T.N)
    (v : ℝ × ℝ → ℝ) :
    Set.EqOn (projPTerm T k s v) 0 (T.rect m n) ∨
      ((m = 3 * T.N / 4 ∨ m = 3 * T.N / 4 + 1) ∧
        ∃ r : Fin (k + 1), Set.EqOn (projPTerm T k s v)
          (fun q ↦ scaledBasis k (T.x m) (T.x (m + 1)) r q.1 *
            lagrangeInterp1D k (T.y n) (T.y (n + 1))
              (fun η ↦ v (T.subnodeX k (3 * T.N / 4) s, η)) q.2) (T.rect m n)) := by
  obtain ⟨i', s', hix', h2d_eq, hi'cases⟩ :=
    hat2D_col_normalize T hk (i := 3 * T.N / 4) (by omega) hs
  let g : ℝ → ℝ := fun η ↦ v (T.subnodeX k (3 * T.N / 4) s, η)
  let w : ℝ × ℝ → ℝ := fun q ↦ if q.1 = T.subnodeX k i' s' then g q.2 else 0
  have hw_eq : ∀ p, projPTerm T k s v p = T.lagrangeInterp k w p := fun p ↦ by
    rw [TensorMesh.lagrangeInterp_def, Finset.sum_eq_single (i', s')
      (fun q₁ hq₁ hne ↦ Finset.sum_eq_zero fun q₂ _ ↦ by
        have hw0 : w (T.subnodeX k q₁.1 q₁.2, T.subnodeY k q₂.1 q₂.2) = 0 := by
          dsimp [w]; exact ite_eq_right (fun h ↦ hne (subnodeX_injOn hT hk hq₁ hix' h))
        rw [hw0, zero_mul])
      (fun h ↦ absurd hix' h)]
    have h1 : ∀ q₂ : ℕ × ℕ,
        w (T.subnodeX k i' s', T.subnodeY k q₂.1 q₂.2) = g (T.subnodeY k q₂.1 q₂.2) := by
      intro q₂; dsimp [w]; exact ite_eq_left rfl
    simp_rw [h1, ← h2d_eq]
    rw [nodeFinset_def, Finset.sum_insert (by simp), Finset.sum_product, add_comm]
    rfl
  have hcell : ∀ p ∈ T.rect m n, projPTerm T k s v p =
      ∑ r₁ : Fin (k + 1), (if cellIdx k m r₁ = (i', s') then 1 else 0) *
        scaledBasis k (T.x m) (T.x (m + 1)) r₁ p.1 *
        lagrangeInterp1D k (T.y n) (T.y (n + 1)) g p.2 := fun p hp ↦ by
    rw [hw_eq p, hT.lagrangeInterp_eq_on_rect hk w hm hn hp, lagrangeInterp1D_def]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    have hx_iff : localNode k (T.x m) (T.x (m + 1)) r₁ = T.subnodeX k i' s' ↔
        cellIdx k m r₁ = (i', s') := by
      rw [← subnodeX_cellIdx T hk r₁]
      exact ⟨fun h ↦ subnodeX_injOn hT hk (cellIdx_mem hk hm r₁) hix' h, fun h ↦ by rw [h]⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    dsimp [w]; simp only [hx_iff]; split_ifs <;> ring
  by_cases hex : ∃ r : Fin (k + 1), cellIdx k m r = (i', s')
  · obtain ⟨r, hr⟩ := hex
    have hm_or : m = 3 * T.N / 4 ∨ m = 3 * T.N / 4 + 1 := by
      unfold cellIdx at hr; split_ifs at hr with hlt
      · rcases Prod.mk.inj hr with ⟨h1, _⟩
        exact hi'cases.elim (fun h ↦ Or.inl (h1.trans h.1)) (fun h ↦ Or.inr (h1.trans h.1))
      · rcases Prod.mk.inj hr with ⟨h1, h2⟩
        rcases hi'cases with ⟨_, hs1, _⟩ | ⟨hi', _⟩
        · omega
        · exact Or.inl (by omega)
    refine Or.inr ⟨hm_or, r, fun p hp ↦ ?_⟩
    rw [hcell p hp, Finset.sum_eq_single r
      (fun u _ hu ↦ by
        rw [ite_eq_right (fun h ↦ hu (cellIdx_injective k m (h.trans hr.symm)))]; ring)
      (fun h ↦ absurd (Finset.mem_univ r) h), ite_eq_left hr, one_mul]
  · refine Or.inl fun p hp ↦ ?_
    rw [hcell p hp]
    exact Finset.sum_eq_zero fun r₁ _ ↦ by rw [ite_eq_right (fun h ↦ hex ⟨r₁, h⟩)]; ring

private def sepBasisConst (k : ℕ) : ℝ :=
  ((k + 1 : ℝ) * refBasisLinfConst k) ^ 2 *
    ((refBasisDerivLinfConst k) ^ 2 + (refBasisLinfConst k) ^ 2)

private lemma energyNormSqOn_sep_scaledBasis_lagrange1D_le {T : TensorMesh} (hT : T.IsRegular)
    {k m n : ℕ} {ε₁ M0 M1 : ℝ} (hε₁ : 0 ≤ ε₁) (hm : m < T.N) (hn : n < T.N) (r : Fin (k + 1))
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hg0 : ∀ η ∈ Set.Icc (0 : ℝ) 1, |g η| ≤ M0)
    (hg1 : ∀ η ∈ Set.Icc (0 : ℝ) 1, |deriv g η| ≤ M1) :
    energyNormSqOn ε₁ (T.rect m n)
        (fun q ↦ scaledBasis k (T.x m) (T.x (m + 1)) r q.1 *
          lagrangeInterp1D k (T.y n) (T.y (n + 1)) g q.2) ≤
      sepBasisConst k * (ε₁ * (T.hx m)⁻¹ * M0 ^ 2 + (ε₁ * M1 ^ 2 + M0 ^ 2) * T.hx m) * T.hy n := by
  let Φ : ℝ × ℝ → ℝ := fun q ↦
    scaledBasis k (T.x m) (T.x (m + 1)) r q.1 * lagrangeInterp1D k (T.y n) (T.y (n + 1)) g q.2
  have hx_lt := hT.x_lt_x (lt_add_one m) hm; have hy_lt := hT.y_lt_y (lt_add_one n) hn
  have hxp := hT.hx_pos hm; have hyp := hT.hy_pos hn
  have hL := refBasisLinfConst_pos k; have hD := refBasisDerivLinfConst_pos k
  have hy_sub : Set.Icc (T.y n) (T.y (n + 1)) ⊆ Set.Icc (0 : ℝ) 1 := fun η hη ↦
    ⟨(hT.y_mem_Icc hn.le).1.trans hη.1, hη.2.trans (hT.y_mem_Icc hn).2⟩
  have hM0 : 0 ≤ M0 := (abs_nonneg _).trans (hg0 0 ⟨le_rfl, zero_le_one⟩)
  have hM1 : 0 ≤ M1 := (abs_nonneg _).trans (hg1 0 ⟨le_rfl, zero_le_one⟩)
  have hIg_bd : ∀ η ∈ Set.Icc (T.y n) (T.y (n + 1)),
      |lagrangeInterp1D k (T.y n) (T.y (n + 1)) g η| ≤ (k + 1 : ℝ) * refBasisLinfConst k * M0 :=
    fun η hη ↦ abs_lagrangeInterp1D_le hy_lt
      (fun t ↦ hg0 _ (hy_sub (localNode_mem_Icc k hy_lt.le t))) hη
  have hdIg_bd : ∀ η ∈ Set.Icc (T.y n) (T.y (n + 1)),
      |deriv (lagrangeInterp1D k (T.y n) (T.y (n + 1)) g) η| ≤
        (k + 1 : ℝ) * refBasisDerivLinfConst k * M1 :=
    fun η hη ↦ abs_deriv_lagrangeInterp1D_le_of_deriv_le k hy_lt hg
      (fun y hy ↦ hg1 y (hy_sub hy)) hη
  have hl2 : l2NormSqOn (T.rect m n) Φ ≤
      ((k + 1 : ℝ) * (refBasisLinfConst k) ^ 2) ^ 2 * M0 ^ 2 * T.hx m * T.hy n := by
    rw [T.rect_eq_rectSet]
    refine (l2NormSqOn_rectSet_le_of_forall_abs_le
      (M := (k + 1 : ℝ) * (refBasisLinfConst k) ^ 2 * M0) hx_lt.le hy_lt.le fun q hq ↦ ?_).trans_eq
      (by rw [TensorMesh.hx_def, TensorMesh.hy_def]; ring)
    rw [mem_rectSet_iff] at hq
    dsimp only [Φ]; rw [abs_mul]
    exact (mul_le_mul (abs_scaledBasis_le hx_lt r ⟨hq.1, hq.2.1⟩)
      (hIg_bd q.2 ⟨hq.2.2.1, hq.2.2.2⟩) (abs_nonneg _) hL.le).trans_eq (by ring)
  have hdx : l2NormSqOn (T.rect m n) (partialDerivX Φ) ≤
      ((k + 1 : ℝ) * refBasisLinfConst k * refBasisDerivLinfConst k) ^ 2 *
        M0 ^ 2 * (T.hx m)⁻¹ * T.hy n := by
    rw [T.rect_eq_rectSet]
    refine (l2NormSqOn_rectSet_le_of_forall_abs_le
      (M := (k + 1 : ℝ) * refBasisLinfConst k * refBasisDerivLinfConst k * M0 * (T.hx m)⁻¹)
      hx_lt.le hy_lt.le fun q hq ↦ ?_).trans_eq ?_
    · rw [mem_rectSet_iff] at hq
      have hd : partialDerivX Φ q = deriv (scaledBasis k (T.x m) (T.x (m + 1)) r) q.1 *
          lagrangeInterp1D k (T.y n) (T.y (n + 1)) g q.2 := by
        rw [partialDerivX_def]; dsimp only [Φ]; rw [deriv_mul_const_field]
      rw [hd, abs_mul]
      exact (mul_le_mul (abs_deriv_scaledBasis_le hx_lt r ⟨hq.1, hq.2.1⟩)
        (hIg_bd q.2 ⟨hq.2.2.1, hq.2.2.2⟩) (abs_nonneg _)
        (mul_nonneg hD.le (inv_nonneg.mpr (sub_pos.mpr hx_lt).le))).trans_eq
        (by rw [← TensorMesh.hx_def]; ring)
    · rw [← TensorMesh.hx_def, ← TensorMesh.hy_def]; field_simp [hxp.ne']
  have hdy : l2NormSqOn (T.rect m n) (partialDerivY Φ) ≤
      ((k + 1 : ℝ) * refBasisLinfConst k * refBasisDerivLinfConst k) ^ 2 *
        M1 ^ 2 * T.hx m * T.hy n := by
    rw [T.rect_eq_rectSet]
    refine (l2NormSqOn_rectSet_le_of_forall_abs_le
      (M := (k + 1 : ℝ) * refBasisLinfConst k * refBasisDerivLinfConst k * M1)
      hx_lt.le hy_lt.le fun q hq ↦ ?_).trans_eq (by rw [TensorMesh.hx_def, TensorMesh.hy_def]; ring)
    rw [mem_rectSet_iff] at hq
    have hd : partialDerivY Φ q = scaledBasis k (T.x m) (T.x (m + 1)) r q.1 *
        deriv (lagrangeInterp1D k (T.y n) (T.y (n + 1)) g) q.2 := by
      rw [partialDerivY_def]; dsimp only [Φ]; rw [deriv_const_mul_field]
    rw [hd, abs_mul]
    exact (mul_le_mul (abs_scaledBasis_le hx_lt r ⟨hq.1, hq.2.1⟩)
      (hdIg_bd q.2 ⟨hq.2.2.1, hq.2.2.2⟩) (abs_nonneg _) hL.le).trans_eq (by ring)
  change energyNormSqOn ε₁ (T.rect m n) Φ ≤ _
  rw [energyNormSqOn_def, h1SeminormSqOn_def]
  have hD_le : ((k + 1 : ℝ) * refBasisLinfConst k * refBasisDerivLinfConst k) ^ 2 ≤
      sepBasisConst k := by
    dsimp [sepBasisConst]
    nlinarith [sq_nonneg ((k + 1 : ℝ) * refBasisLinfConst k), sq_nonneg (refBasisLinfConst k)]
  have hL_le : ((k + 1 : ℝ) * (refBasisLinfConst k) ^ 2) ^ 2 ≤ sepBasisConst k := by
    dsimp [sepBasisConst]
    rw [show ((k + 1 : ℝ) * (refBasisLinfConst k) ^ 2) ^ 2 =
      ((k + 1 : ℝ) * refBasisLinfConst k) ^ 2 * (refBasisLinfConst k) ^ 2 by ring]
    nlinarith [sq_nonneg ((k + 1 : ℝ) * refBasisLinfConst k), sq_nonneg (refBasisDerivLinfConst k)]
  have h1 : 0 ≤ ε₁ * (T.hx m)⁻¹ * M0 ^ 2 * T.hy n := by positivity
  have h2 : 0 ≤ ε₁ * M1 ^ 2 * T.hx m * T.hy n := by positivity
  have h3 : 0 ≤ M0 ^ 2 * T.hx m * T.hy n := by positivity
  nlinarith

private def projPStripConst (k : ℕ) (tau p bStar lam beta : ℝ) : ℝ :=
  2 * sepBasisConst k * ((4 * p / tau) * eps1Mu1Const bStar lam beta + 8 * tau / p)

private lemma projP_energy_bound_of_strip {N k : ℕ}
    {tau p delta bStar lam beta ε₁ ε₂ M : ℝ}
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hε₂ : 0 < ε₂) (hM : 0 ≤ M)
    (hpar : IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁)
    {E : ℝ × ℝ → ℝ} (hE : ContDiff ℝ 1 E)
    (hb0 : ∀ s ∈ Finset.Icc 1 k, ∀ η ∈ Set.Icc (0 : ℝ) 1,
      |E ((bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁).subnodeX k
        (3 * N / 4) s, η)| ≤ M * (N : ℝ) ^ (-tau))
    (hb1 : ∀ s ∈ Finset.Icc 1 k, ∀ η ∈ Set.Icc (0 : ℝ) 1,
      |partialDerivY E ((bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂)
        (mu1 lam beta ε₁ ε₂) ε₁).subnodeX k (3 * N / 4) s, η)| ≤
          M * (Real.sqrt ε₁)⁻¹ * (N : ℝ) ^ (-tau)) :
    let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
    energyNorm ε₁ (projP T k E) ≤
      ((k : ℝ) * M * Real.sqrt (projPStripConst k tau p bStar lam beta)) *
        (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) := by
  intro T
  have hT := isRegular_bakhvalovMesh hpar
  have hN8 := hpar.N_ge_eight; have hN4 := hpar.four_dvd; have hk := hpar.k_ge_one
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hpar.N_pos
  have htau := hpar.tau_pos; have hp := hpar.p_pos; have hε₁ := hpar.eps1_pos
  have hmu1 := hpar.mu1_pos; have hsε := Real.sqrt_pos.mpr hε₁
  have hCmu_pos := eps1Mu1Const_pos hlam hlb hbeta
  have hε1mu1 := eps1_mul_mu1_le_const hlam hlb hbeta hε₁ hε₂ hpar.N_pos hpar.inv_mu0_le_inv_N
  have hAk_pos : 0 < sepBasisConst k := by
    have := refBasisLinfConst_pos k; have := refBasisDerivLinfConst_pos k
    dsimp [sepBasisConst]; positivity
  have hCs_nn : 0 ≤ projPStripConst k tau p bStar lam beta := by
    dsimp [projPStripConst]; positivity
  have hTN : T.N = N := bakhvalovMesh_N N tau p delta _ _ ε₁
  have hterm_le : ∀ s ∈ Finset.Icc 1 k,
      energyNorm ε₁ (projPTerm T k s E) ≤
        M * Real.sqrt (projPStripConst k tau p bStar lam beta) *
          (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) := by
    intro s hs
    have hc1 := projPTerm_isPiecewiseC1 hT hk s E
    have hsplit := hT.energyNormSq_eq_sum_cells ε₁
      (fun m hm n hn ↦ hc1.integrableOn_sq_rect hT hm hn)
      (fun m hm n hn ↦ hc1.integrableOn_partialDerivX_sq_rect hm hn)
      (fun m hm n hn ↦ hc1.integrableOn_partialDerivY_sq_rect hm hn)
    set g : ℝ → ℝ := fun η ↦ E (T.subnodeX k (3 * N / 4) s, η)
    have hg_cd : ContDiff ℝ 1 g := hE.comp (contDiff_const.prodMk contDiff_id)
    have hcell_zero : ∀ m < N, m ≠ 3 * N / 4 → m ≠ 3 * N / 4 + 1 → ∀ n < N,
        energyNormSqOn ε₁ (T.rect m n) (projPTerm T k s E) = 0 := fun m hm hne0 hne1 n hn ↦ by
      rcases projPTerm_eq_on_rect hT (by rw [hTN]; omega) hk hs
        (hTN ▸ hm) (hTN ▸ hn) E with h0 | ⟨hm_or, _⟩
      · exact energyNormSqOn_rect_eq_zero_of_eqOn_rect T ε₁ m n h0
      · rw [hTN] at hm_or; exact absurd hm_or (by tauto)
    have hcell_strip : ∀ m : ℕ, (m = 3 * N / 4 ∨ m = 3 * N / 4 + 1) → ∀ n < N,
        energyNormSqOn ε₁ (T.rect m n) (projPTerm T k s E) ≤
          (sepBasisConst k * ((4 * p / tau) * eps1Mu1Const bStar lam beta + 8 * tau / p) *
            (M * (N : ℝ) ^ (-tau)) ^ 2 * (N : ℝ)⁻¹) * T.hy n := by
      intro m hm_or n hn
      have hm_lt : m < T.N := by rw [hTN]; rcases hm_or with rfl | rfl <;> omega
      have hn_lt : n < T.N := by rw [hTN]; exact hn
      have hhyp := hT.hy_pos hn_lt
      rcases projPTerm_eq_on_rect hT (by rw [hTN]; omega) hk hs hm_lt hn_lt E
        with h0 | ⟨_, r, hEq⟩
      · rw [energyNormSqOn_rect_eq_zero_of_eqOn_rect T ε₁ m n h0]
        positivity
      · have hEq_open : Set.EqOn (projPTerm T k s E)
            (fun q ↦ scaledBasis k (T.x m) (T.x (m + 1)) r q.1 *
              lagrangeInterp1D k (T.y n) (T.y (n + 1)) g q.2) (T.openRect m n) := fun q hq ↦
          (hEq (openRect_subset_rect T m n hq)).trans (by simp [T, g])
        obtain ⟨hu, hdx, hdy⟩ := l2NormSqOn_rect_eq_of_eqOn_openRect T m n hEq_open
        rw [energyNormSqOn_def, h1SeminormSqOn_def, hu, hdx, hdy, ← h1SeminormSqOn_def,
          ← energyNormSqOn_def]
        have hsep := energyNormSqOn_sep_scaledBasis_lagrange1D_le hT hε₁.le hm_lt hn_lt r hg_cd
          (hb0 s hs) (fun η hη ↦ by simpa [g, partialDerivY_def] using hb1 s hs η hη)
        rcases hx_right_strip_bounds hpar hm_or with ⟨hhx_lo, hhx_hi⟩
        have hhx_inv : (T.hx m)⁻¹ ≤ (4 * p / tau) * mu1 lam beta ε₁ ε₂ :=
          (inv_anti₀ (by positivity : 0 < (tau / (4 * p)) * (mu1 lam beta ε₁ ε₂)⁻¹) hhx_lo).trans_eq
            (by field_simp [htau.ne', hp.ne', hmu1.ne'])
        have hcancel : ε₁ * (M * (Real.sqrt ε₁)⁻¹ * (N : ℝ) ^ (-tau)) ^ 2 =
            (M * (N : ℝ) ^ (-tau)) ^ 2 := by
          rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hε₁.le]; field_simp [hε₁.ne']
        have hpart1 : ε₁ * (T.hx m)⁻¹ * (M * (N : ℝ) ^ (-tau)) ^ 2 ≤
            (4 * p / tau) * eps1Mu1Const bStar lam beta * (N : ℝ)⁻¹ *
              (M * (N : ℝ) ^ (-tau)) ^ 2 := by
          calc ε₁ * (T.hx m)⁻¹ * (M * (N : ℝ) ^ (-tau)) ^ 2
              ≤ ε₁ * ((4 * p / tau) * mu1 lam beta ε₁ ε₂) * (M * (N : ℝ) ^ (-tau)) ^ 2 := by gcongr
            _ = (4 * p / tau) * (ε₁ * mu1 lam beta ε₁ ε₂) * (M * (N : ℝ) ^ (-tau)) ^ 2 := by ring
            _ ≤ (4 * p / tau) * (eps1Mu1Const bStar lam beta * (N : ℝ)⁻¹) *
                  (M * (N : ℝ) ^ (-tau)) ^ 2 := by gcongr
            _ = _ := by ring
        have hpart2 : (ε₁ * (M * (Real.sqrt ε₁)⁻¹ * (N : ℝ) ^ (-tau)) ^ 2 +
              (M * (N : ℝ) ^ (-tau)) ^ 2) * T.hx m ≤
            (8 * tau / p) * (N : ℝ)⁻¹ * (M * (N : ℝ) ^ (-tau)) ^ 2 := by
          rw [hcancel]
          calc ((M * (N : ℝ) ^ (-tau)) ^ 2 + (M * (N : ℝ) ^ (-tau)) ^ 2) * T.hx m
              ≤ (2 * (M * (N : ℝ) ^ (-tau)) ^ 2) * ((4 * tau / p) * (N : ℝ)⁻¹) := by
                nlinarith [sq_nonneg (M * (N : ℝ) ^ (-tau)), hhx_hi]
            _ = _ := by ring
        refine hsep.trans ?_
        have hbr : ε₁ * (T.hx m)⁻¹ * (M * (N : ℝ) ^ (-tau)) ^ 2 +
              (ε₁ * (M * (Real.sqrt ε₁)⁻¹ * (N : ℝ) ^ (-tau)) ^ 2 +
                (M * (N : ℝ) ^ (-tau)) ^ 2) * T.hx m ≤
            ((4 * p / tau) * eps1Mu1Const bStar lam beta + 8 * tau / p) *
              (M * (N : ℝ) ^ (-tau)) ^ 2 * (N : ℝ)⁻¹ := by linarith
        calc sepBasisConst k * _ * T.hy n
            ≤ sepBasisConst k * (((4 * p / tau) * eps1Mu1Const bStar lam beta + 8 * tau / p) *
                (M * (N : ℝ) ^ (-tau)) ^ 2 * (N : ℝ)⁻¹) * T.hy n := by gcongr
          _ = _ := by ring
    have hsq : energyNormSq ε₁ (projPTerm T k s E) ≤
        projPStripConst k tau p bStar lam beta * M ^ 2 * ((N : ℝ) ^ (-tau - (1 / 2 : ℝ))) ^ 2 := by
      rw [hsplit, hTN]
      have hsub_m : ({3 * N / 4, 3 * N / 4 + 1} : Finset ℕ) ⊆ Finset.range N := by
        intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rw [Finset.mem_range]; rcases hm with rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub_m]
      · rw [Finset.sum_pair (by omega : 3 * N / 4 ≠ 3 * N / 4 + 1)]
        have hcol : ∀ m, (m = 3 * N / 4 ∨ m = 3 * N / 4 + 1) →
            ∑ n ∈ Finset.range N, energyNormSqOn ε₁ (T.rect m n) (projPTerm T k s E) ≤
              sepBasisConst k * ((4 * p / tau) * eps1Mu1Const bStar lam beta + 8 * tau / p) *
                (M * (N : ℝ) ^ (-tau)) ^ 2 * (N : ℝ)⁻¹ := fun m hm_or ↦ by
          refine (Finset.sum_le_sum fun n hn ↦
            hcell_strip m hm_or n (Finset.mem_range.mp hn)).trans_eq ?_
          rw [← Finset.mul_sum, show ∑ n ∈ Finset.range N, T.hy n = 1 from hT.sum_hy_eq_one,
            mul_one]
        refine (add_le_add (hcol _ (Or.inl rfl)) (hcol _ (Or.inr rfl))).trans_eq ?_
        have hrpow : ((N : ℝ) ^ (-tau)) ^ 2 * (N : ℝ)⁻¹ =
            ((N : ℝ) ^ (-tau - (1 / 2 : ℝ))) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_natCast,
            ← Real.rpow_mul hNpos.le, show (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
            ← Real.rpow_add hNpos]
          congr 1; push_cast; ring
        dsimp [projPStripConst]; rw [mul_pow]
        linear_combination 2 * sepBasisConst k *
          ((4 * p / tau) * eps1Mu1Const bStar lam beta + 8 * tau / p) * M ^ 2 * hrpow
      · intro m hm hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact Finset.sum_eq_zero fun n hn ↦
          hcell_zero m (Finset.mem_range.mp hm) hnot.1 hnot.2 n (Finset.mem_range.mp hn)
    rw [energyNorm_def, energyNormOn_def, ← energyNormSq_def]
    refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCs_nn, Real.sqrt_sq hM,
      Real.sqrt_sq (Real.rpow_nonneg hNpos.le _)]; ring
  have hfun : projP T k E = fun q ↦ ∑ s ∈ Finset.Icc 1 k, projPTerm T k s E q := by
    ext q; exact projP_def T k E q
  rw [hfun]
  refine (energyNorm_finset_sum_le (Finset.Icc 1 k) hT hε₁.le
    fun s _ ↦ projPTerm_isPiecewiseC1 hT hk s E).trans ?_
  refine (Finset.sum_le_sum hterm_le).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, show ((Finset.Icc 1 k).card : ℝ) = (k : ℝ) by simp]; ring

private def projPFinalConst (k : ℕ) (tau p bStar lam beta C_u : ℝ) : ℝ :=
  (k : ℝ) * (C_u + 1) * Real.sqrt (projPStripConst k tau p bStar lam beta)

private lemma projPFinalConst_pos {k : ℕ} {tau p bStar lam beta C_u : ℝ}
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    0 < projPFinalConst k tau p bStar lam beta C_u := by
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have := refBasisLinfConst_pos k; have := refBasisDerivLinfConst_pos k
  have := eps1Mu1Const_pos hlam hlb hbeta
  have hstrip : 0 < projPStripConst k tau p bStar lam beta := by
    dsimp [projPStripConst, sepBasisConst]; positivity
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  dsimp [projPFinalConst]; positivity

private def projThetaFinalConst (k : ℕ) (tau p delta bStar lam beta C_u : ℝ) : ℝ :=
  2 * (k : ℝ) * (C_u + 1) * Real.sqrt (2 * thetaCellConst k tau p delta bStar lam beta)

private lemma projThetaFinalConst_pos {k : ℕ} {tau p delta bStar lam beta C_u : ℝ}
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    0 < projThetaFinalConst k tau p delta bStar lam beta C_u := by
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have := refBasisLinfConst_pos k; have := refBasisDerivLinfConst_pos k
  have := eps1Mu1Const_pos hlam hlb hbeta
  have hcell : 0 < thetaCellConst k tau p delta bStar lam beta := by
    dsimp [thetaCellConst]; positivity
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  dsimp [projThetaFinalConst]; positivity

private abbrev HasRightTransStripBounds (N k : ℕ) (tau p delta mu0Val mu1Val ε₁ C_u : ℝ)
    (E : ℝ × ℝ → ℝ) : Prop :=
  let T := bakhvalovMesh N tau p delta mu0Val mu1Val ε₁
  (∀ s ∈ Finset.Icc 1 k, ∀ η ∈ Set.Icc (0 : ℝ) 1,
    |E (T.subnodeX k (3 * N / 4) s, η)| ≤ C_u * (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau)) ∧
  (∀ s ∈ Finset.Icc 1 k, ∀ η ∈ Set.Icc (0 : ℝ) 1,
    |partialDerivY E (T.subnodeX k (3 * N / 4) s, η)| ≤
      C_u * (5 : ℝ) ^ tau * (Real.sqrt ε₁)⁻¹ * (N : ℝ) ^ (-tau))

private lemma corner_strip_bounds {N k : ℕ} {tau p delta mu0Val mu1Val ε₁ C_u : ℝ}
    (hCu : 0 ≤ C_u) (hpar : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    {E : ℝ × ℝ → ℝ}
    (hbd : ∀ q ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 →
      |iteratedPartialDeriv i j E q| ≤ C_u * ε₁ ^ (-(j : ℝ) / 2) * mu1Val ^ i *
        Real.exp (-p * mu1Val * (1 - q.1))) :
    HasRightTransStripBounds N k tau p delta mu0Val mu1Val ε₁ C_u E := by
  have hk := hpar.k_ge_one
  refine ⟨fun s hs η hη ↦ ?_, fun s hs η hη ↦ ?_⟩
  · have hx := (subnodeX_right_trans_le hpar (Finset.mem_Icc.mp hs).2).1
    have h0 := hbd (_, η) (mem_unitSquareClosed_iff.mpr ⟨hx.1, hx.2, hη.1, hη.2⟩) 0 0
      (Nat.zero_le _)
    simp only [iteratedPartialDeriv_zero_zero, Nat.cast_zero, neg_zero, zero_div,
      Real.rpow_zero, pow_zero, mul_one] at h0
    exact h0.trans ((mul_le_mul_of_nonneg_left
      (exp_subnodeX_right_trans_le hpar (Finset.mem_Icc.mp hs).2) hCu).trans_eq (by ring))
  · have hx := (subnodeX_right_trans_le hpar (Finset.mem_Icc.mp hs).2).1
    have h1 := hbd (_, η) (mem_unitSquareClosed_iff.mpr ⟨hx.1, hx.2, hη.1, hη.2⟩) 0 1 (by omega)
    simp only [iteratedPartialDeriv_zero_one, Nat.cast_one, pow_zero, mul_one] at h1
    have hrp : ε₁ ^ (-(1 : ℝ) / 2) = (Real.sqrt ε₁)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpar.eps1_pos.le]; congr 1; ring
    rw [hrp] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left
      (exp_subnodeX_right_trans_le hpar (Finset.mem_Icc.mp hs).2)
      (by positivity : 0 ≤ C_u * (Real.sqrt ε₁)⁻¹)).trans_eq (by ring))

private lemma e11_strip_bounds {N k : ℕ} {tau p delta mu0Val mu1Val ε₁ C_u : ℝ}
    (hCu : 0 ≤ C_u) (hpar : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    {E11 : ℝ × ℝ → ℝ} (hbd : IsExpRightBounded E11 k p mu1Val C_u) :
    HasRightTransStripBounds N k tau p delta mu0Val mu1Val ε₁ C_u E11 := by
  refine corner_strip_bounds hCu hpar fun q hq i j hij ↦ ?_
  have h1 : (1 : ℝ) ≤ ε₁ ^ (-(j : ℝ) / 2) := by
    have hε1_le1 : ε₁ ≤ 1 := by
      have := hpar.sqrt_eps1_le; have := Real.sq_sqrt hpar.eps1_pos.le
      nlinarith [Real.sqrt_nonneg ε₁]
    rw [show -(j : ℝ) / 2 = -((j : ℝ) / 2) by ring, Real.rpow_neg hpar.eps1_pos.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hpar.eps1_pos _)).mpr
      (Real.rpow_le_one hpar.eps1_pos.le hε1_le1 (by positivity))
  have hm_nn : 0 ≤ C_u * mu1Val ^ i * Real.exp (-p * mu1Val * (1 - q.1)) :=
    mul_nonneg (mul_nonneg hCu (pow_nonneg hpar.mu1_pos.le _)) (Real.exp_pos _).le
  refine (hbd q hq i j hij).trans ?_
  calc C_u * mu1Val ^ i * Real.exp (-p * mu1Val * (1 - q.1))
      = 1 * (C_u * mu1Val ^ i * Real.exp (-p * mu1Val * (1 - q.1))) := (one_mul _).symm
    _ ≤ ε₁ ^ (-(j : ℝ) / 2) * (C_u * mu1Val ^ i * Real.exp (-p * mu1Val * (1 - q.1))) := by gcongr
    _ = _ := by ring

private lemma e32_strip_bounds {N k : ℕ} {tau p delta mu0Val mu1Val ε₁ C_u : ℝ}
    (hCu : 0 ≤ C_u) (hpar : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    {E32 : ℝ × ℝ → ℝ} (hbd : IsCorner32Bounded E32 k p mu1Val ε₁ delta C_u) :
    HasRightTransStripBounds N k tau p delta mu0Val mu1Val ε₁ C_u E32 := by
  refine corner_strip_bounds hCu hpar fun q hq i j hij ↦ ?_
  have hd := hpar.delta_pos
  have hey : Real.exp (-delta * q.2 / Real.sqrt ε₁) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [(mem_unitSquareClosed_iff.mp hq).2.2.1])
      (Real.sqrt_nonneg _))
  exact (hbd q hq i j hij).trans (mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (mul_nonneg hCu (Real.rpow_nonneg hpar.eps1_pos.le _))
      (pow_nonneg hpar.mu1_pos.le _)) (Real.exp_pos _).le) hey)

private lemma e33_strip_bounds {N k : ℕ} {tau p delta mu0Val mu1Val ε₁ C_u : ℝ}
    (hCu : 0 ≤ C_u) (hpar : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    {E33 : ℝ × ℝ → ℝ} (hbd : IsCorner33Bounded E33 k p mu1Val ε₁ delta C_u) :
    HasRightTransStripBounds N k tau p delta mu0Val mu1Val ε₁ C_u E33 := by
  refine corner_strip_bounds hCu hpar fun q hq i j hij ↦ ?_
  have hd := hpar.delta_pos
  have hey : Real.exp (-delta * (1 - q.2) / Real.sqrt ε₁) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [(mem_unitSquareClosed_iff.mp hq).2.2.2])
      (Real.sqrt_nonneg _))
  exact (hbd q hq i j hij).trans (mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (mul_nonneg hCu (Real.rpow_nonneg hpar.eps1_pos.le _))
      (pow_nonneg hpar.mu1_pos.le _)) (Real.exp_pos _).le) hey)

private lemma projP_final_le_const {k N : ℕ} {tau p delta bStar lam beta C_u ε₁ ε₂ : ℝ}
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hε₂ : 0 < ε₂) (hCu : 0 ≤ C_u)
    (hpar : IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁)
    {E : ℝ × ℝ → ℝ} (hcd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E)
    (hb : HasRightTransStripBounds N k tau p delta (mu0 bStar beta ε₁ ε₂)
      (mu1 lam beta ε₁ ε₂) ε₁ C_u E) :
    let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
    energyNorm ε₁ (projP T k E) ≤
      (projPFinalConst k tau p bStar lam beta C_u * (5 : ℝ) ^ tau) *
        (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) := by
  have hk := hpar.k_ge_one
  have h1 := projP_energy_bound_of_strip hlam hlb hbeta hε₂ (by positivity) hpar
    (hcd.of_le (by norm_cast; omega)) hb.1 hb.2
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  have hstrip0 : 0 ≤ Real.sqrt (projPStripConst k tau p bStar lam beta) := Real.sqrt_nonneg _
  dsimp [projPFinalConst]
  calc (k : ℝ) * (C_u * (5 : ℝ) ^ tau) * Real.sqrt (projPStripConst k tau p bStar lam beta)
      = ((k : ℝ) * C_u * Real.sqrt (projPStripConst k tau p bStar lam beta)) * (5 : ℝ) ^ tau := by
        ring
    _ ≤ ((k : ℝ) * (C_u + 1) * Real.sqrt (projPStripConst k tau p bStar lam beta)) *
          (5 : ℝ) ^ tau := by
        gcongr; linarith

private lemma projTheta_final_le_const {k N : ℕ} {tau p delta bStar lam beta C_u ε₁ ε₂ : ℝ}
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hε₂ : 0 < ε₂) (hCu : 0 ≤ C_u)
    (hpar : IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁)
    {E : ℝ × ℝ → ℝ}
    (hb0 : ∀ s ∈ Finset.Icc 1 k, ∀ η ∈ Set.Icc (0 : ℝ) 1,
      |E ((bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁).subnodeX k
        (3 * N / 4) s, η)| ≤ C_u * (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau)) :
    let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
    energyNorm ε₁ (projTheta T k E) ≤
      (projThetaFinalConst k tau p delta bStar lam beta C_u * (5 : ℝ) ^ tau) *
        ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) := by
  have h1 := projTheta_energy_bound_of_nodal hlam hlb hbeta hε₂ (by positivity) hpar
    (fun s hs ↦ hb0 s hs 0 ⟨le_rfl, zero_le_one⟩)
    (fun s hs ↦ hb0 s hs 1 ⟨zero_le_one, le_rfl⟩)
  refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg hpar.eps1_pos.le _)) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  dsimp [projThetaFinalConst]
  have hcell0 : 0 ≤ Real.sqrt (2 * thetaCellConst k tau p delta bStar lam beta) :=
    Real.sqrt_nonneg _
  calc 2 * (k : ℝ) * (C_u * (5 : ℝ) ^ tau) *
          Real.sqrt (2 * thetaCellConst k tau p delta bStar lam beta)
      = (2 * (k : ℝ) * C_u * Real.sqrt (2 * thetaCellConst k tau p delta bStar lam beta)) *
          (5 : ℝ) ^ tau := by ring
    _ ≤ (2 * (k : ℝ) * (C_u + 1) * Real.sqrt (2 * thetaCellConst k tau p delta bStar lam beta)) *
          (5 : ℝ) ^ tau := by gcongr; linarith

/-- Energy-norm bound `‖P E₁₁‖_E ≤ C N^(-τ - 1/2)` for the strip projection of `E₁₁`. -/
theorem exists_projP_e11_energy_bound (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (_hp1 : p < 1)
    (_hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E11 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E11 →
      IsExpRightBounded E11 k p (mu1 lam beta ε₁ ε₂) C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      energyNorm ε₁ (projP T k E11) ≤ C * (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) := by
  have hpos := projPFinalConst_pos hk htau hp0 hlam hlb hbeta hCu
  have h5 : (0 : ℝ) < (5 : ℝ) ^ tau := Real.rpow_pos_of_pos (by norm_num) _
  exact ⟨projPFinalConst k tau p bStar lam beta C_u * (5 : ℝ) ^ tau, mul_pos hpos h5,
    fun hε₂ hpar hcd hbd ↦
      projP_final_le_const hlam hlb hbeta hε₂ hCu hpar hcd (e11_strip_bounds hCu hpar hbd)⟩

/-- Energy-norm bound `‖P E₃₂‖_E ≤ C N^(-τ - 1/2)` for the strip projection of `E₃₂`. -/
theorem exists_projP_e32_energy_bound (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (_hp1 : p < 1)
    (_hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E32 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E32 →
      IsCorner32Bounded E32 k p (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      energyNorm ε₁ (projP T k E32) ≤ C * (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) := by
  have hpos := projPFinalConst_pos hk htau hp0 hlam hlb hbeta hCu
  have h5 : (0 : ℝ) < (5 : ℝ) ^ tau := Real.rpow_pos_of_pos (by norm_num) _
  exact ⟨projPFinalConst k tau p bStar lam beta C_u * (5 : ℝ) ^ tau, mul_pos hpos h5,
    fun hε₂ hpar hcd hbd ↦
      projP_final_le_const hlam hlb hbeta hε₂ hCu hpar hcd (e32_strip_bounds hCu hpar hbd)⟩

/-- Energy-norm bound `‖P E₃₃‖_E ≤ C N^(-τ - 1/2)` for the strip projection of `E₃₃`. -/
theorem exists_projP_e33_energy_bound (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (_hp1 : p < 1)
    (_hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E33 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E33 →
      IsCorner33Bounded E33 k p (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      energyNorm ε₁ (projP T k E33) ≤ C * (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) := by
  have hpos := projPFinalConst_pos hk htau hp0 hlam hlb hbeta hCu
  have h5 : (0 : ℝ) < (5 : ℝ) ^ tau := Real.rpow_pos_of_pos (by norm_num) _
  exact ⟨projPFinalConst k tau p bStar lam beta C_u * (5 : ℝ) ^ tau, mul_pos hpos h5,
    fun hε₂ hpar hcd hbd ↦
      projP_final_le_const hlam hlb hbeta hε₂ hCu hpar hcd (e33_strip_bounds hCu hpar hbd)⟩

/-- Energy-norm bound `‖Θ E₁₁‖_E ≤ C ε₁^(1/4) N^(-τ)` for the corner-strip projection of `E₁₁`. -/
theorem exists_projTheta_e11_energy_bound (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (_hp1 : p < 1)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E11 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E11 →
      IsExpRightBounded E11 k p (mu1 lam beta ε₁ ε₂) C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      energyNorm ε₁ (projTheta T k E11) ≤ C * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) := by
  have hpos := projThetaFinalConst_pos hk htau hp0 hdelta hlam hlb hbeta hCu
  have h5 : (0 : ℝ) < (5 : ℝ) ^ tau := Real.rpow_pos_of_pos (by norm_num) _
  exact ⟨projThetaFinalConst k tau p delta bStar lam beta C_u * (5 : ℝ) ^ tau, mul_pos hpos h5,
    fun hε₂ hpar _ hbd ↦
      projTheta_final_le_const hlam hlb hbeta hε₂ hCu hpar (e11_strip_bounds hCu hpar hbd).1⟩

/-- Energy-norm bound `‖Θ E₃₂‖_E ≤ C ε₁^(1/4) N^(-τ)` for the corner-strip projection of `E₃₂`. -/
theorem exists_projTheta_e32_energy_bound (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (_hp1 : p < 1)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E32 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E32 →
      IsCorner32Bounded E32 k p (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      energyNorm ε₁ (projTheta T k E32) ≤ C * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) := by
  have hpos := projThetaFinalConst_pos hk htau hp0 hdelta hlam hlb hbeta hCu
  have h5 : (0 : ℝ) < (5 : ℝ) ^ tau := Real.rpow_pos_of_pos (by norm_num) _
  exact ⟨projThetaFinalConst k tau p delta bStar lam beta C_u * (5 : ℝ) ^ tau, mul_pos hpos h5,
    fun hε₂ hpar _ hbd ↦
      projTheta_final_le_const hlam hlb hbeta hε₂ hCu hpar (e32_strip_bounds hCu hpar hbd).1⟩

/-- Energy-norm bound `‖Θ E₃₃‖_E ≤ C ε₁^(1/4) N^(-τ)` for the corner-strip projection of `E₃₃`. -/
theorem exists_projTheta_e33_energy_bound (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (_hp1 : p < 1)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E33 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E33 →
      IsCorner33Bounded E33 k p (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      energyNorm ε₁ (projTheta T k E33) ≤ C * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) := by
  have hpos := projThetaFinalConst_pos hk htau hp0 hdelta hlam hlb hbeta hCu
  have h5 : (0 : ℝ) < (5 : ℝ) ^ tau := Real.rpow_pos_of_pos (by norm_num) _
  exact ⟨projThetaFinalConst k tau p delta bStar lam beta C_u * (5 : ℝ) ^ tau, mul_pos hpos h5,
    fun hε₂ hpar _ hbd ↦
      projTheta_final_le_const hlam hlb hbeta hε₂ hCu hpar (e33_strip_bounds hCu hpar hbd).1⟩

/-- Combined energy-norm and $L^2$-norm bounds for `projP` and `projTheta` on the right-layer and
right-corner components `d.E11`, `d.E32`, and `d.E33`. -/
theorem lemma7_8_proj_bounds (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hp1 : p < 1) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {d : NineTermDecomp}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      d.SmoothComponents k →
      d.HasComponentBounds k p (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      (energyNorm ε₁ (projP T k d.E11) ≤ C * (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) ∧
       energyNorm ε₁ (projP T k d.E32) ≤ C * (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) ∧
       energyNorm ε₁ (projP T k d.E33) ≤ C * (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) ∧
       energyNorm ε₁ (projTheta T k d.E11) ≤ C * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) ∧
       energyNorm ε₁ (projTheta T k d.E32) ≤ C * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) ∧
       energyNorm ε₁ (projTheta T k d.E33) ≤ C * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau)) ∧
      (l2Norm (projP T k d.E11) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
       l2Norm (projP T k d.E32) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
       l2Norm (projP T k d.E33) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
       l2Norm (projTheta T k d.E11) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
       l2Norm (projTheta T k d.E32) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
       l2Norm (projTheta T k d.E33) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
  obtain ⟨Cp1, hCp1, hp1_bd⟩ := exists_projP_e11_energy_bound k tau p delta bStar lam beta C_u
    hk htau hp0 hp1 hdelta hlam hlb hbeta hCu
  obtain ⟨Cp2, _, hp2_bd⟩ := exists_projP_e32_energy_bound k tau p delta bStar lam beta C_u
    hk htau hp0 hp1 hdelta hlam hlb hbeta hCu
  obtain ⟨Cp3, _, hp3_bd⟩ := exists_projP_e33_energy_bound k tau p delta bStar lam beta C_u
    hk htau hp0 hp1 hdelta hlam hlb hbeta hCu
  obtain ⟨Ct1, _, ht1_bd⟩ := exists_projTheta_e11_energy_bound k tau p delta bStar lam beta C_u
    hk htau hp0 hp1 hdelta hlam hlb hbeta hCu
  obtain ⟨Ct2, _, ht2_bd⟩ := exists_projTheta_e32_energy_bound k tau p delta bStar lam beta C_u
    hk htau hp0 hp1 hdelta hlam hlb hbeta hCu
  obtain ⟨Ct3, _, ht3_bd⟩ := exists_projTheta_e33_energy_bound k tau p delta bStar lam beta C_u
    hk htau hp0 hp1 hdelta hlam hlb hbeta hCu
  let C := max (max Cp1 (max Cp2 Cp3)) (max Ct1 (max Ct2 Ct3))
  have hC : 0 < C := lt_of_lt_of_le hCp1 ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C, hC, fun {N ε₁ ε₂ d} hε₂ hpar hsm hbd ↦ ?_⟩
  have hNp0 := Real.rpow_nonneg (Nat.cast_nonneg N) (-tau - (1 / 2 : ℝ))
  have hNp1 := Real.rpow_nonneg (Nat.cast_nonneg N) (-tau)
  have hεp := Real.rpow_nonneg hpar.eps1_pos.le (1 / 4 : ℝ)
  have hP1 : energyNorm ε₁ (projP _ k d.E11) ≤ C * (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) :=
    (hp1_bd hε₂ hpar hsm.2.2.1 hbd.2.2.1).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hNp0)
  have hP2 : energyNorm ε₁ (projP _ k d.E32) ≤ C * (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) :=
    (hp2_bd hε₂ hpar hsm.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.1).trans
      (mul_le_mul_of_nonneg_right
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hNp0)
  have hP3 : energyNorm ε₁ (projP _ k d.E33) ≤ C * (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) :=
    (hp3_bd hε₂ hpar hsm.2.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.2.1).trans
      (mul_le_mul_of_nonneg_right
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hNp0)
  have hT1 : energyNorm ε₁ (projTheta _ k d.E11) ≤ C * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) :=
    (ht1_bd hε₂ hpar hsm.2.2.1 hbd.2.2.1).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hεp) hNp1)
  have hT2 : energyNorm ε₁ (projTheta _ k d.E32) ≤ C * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) :=
    (ht2_bd hε₂ hpar hsm.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hεp) hNp1)
  have hT3 : energyNorm ε₁ (projTheta _ k d.E33) ≤ C * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) :=
    (ht3_bd hε₂ hpar hsm.2.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.2.1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hεp) hNp1)
  have hN1 : 1 ≤ N := by have := hpar.N_ge_eight; omega
  have hP_rpow : (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) ≤ (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
    rw [show -tau - (1 / 2 : ℝ) = -(tau + 1 / 2) by ring]
    exact rpow_neg_le_of_le hN1 (by linarith)
  have hT_rpow : ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) ≤ (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
    have hε1_le1 : ε₁ ≤ 1 := by
      have := hpar.sqrt_eps1_le; have := Real.sq_sqrt hpar.eps1_pos.le
      nlinarith [Real.sqrt_nonneg ε₁]
    have hε14 : ε₁ ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hpar.eps1_pos.le hε1_le1 (by norm_num)
    exact (mul_le_of_le_one_left hNp1 hε14).trans (rpow_neg_le_of_le hN1 htau)
  have hl2P : ∀ {f : ℝ × ℝ → ℝ}, energyNorm ε₁ f ≤ C * (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) →
      l2Norm f ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := fun hf ↦
    (l2Norm_le_energyNorm hpar.eps1_pos.le _).trans
      (hf.trans (mul_le_mul_of_nonneg_left hP_rpow hC.le))
  have hl2T : ∀ {f : ℝ × ℝ → ℝ}, energyNorm ε₁ f ≤ C * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) →
      l2Norm f ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := fun hf ↦
    (l2Norm_le_energyNorm hpar.eps1_pos.le _).trans
      (hf.trans ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hT_rpow hC.le)))
  exact ⟨⟨hP1, hP2, hP3, hT1, hT2, hT3⟩,
    hl2P hP1, hl2P hP2, hl2P hP3, hl2T hT1, hl2T hT2, hl2T hT3⟩

end ProjPAndProjTheta

end Papers.arxiv_2011_12718
end
