module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-hua Weng, Tao Chen, Nan-jing Huang,
   Donal O'Regan, "A new class of fractional impulsive differential hemivariational inequalities
   with an application", arXiv:2011.07789v1, https://arxiv.org/abs/2011.07789. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.ImpulsiveFractional.Gronwall
public import PaperLib.Analysis.Variational.Pseudomonotone

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Problem Formulation, Preliminary Bridges, and Standing Hypotheses for FIDHVI

This module formalizes Section 2 (`\label{p1}`, `\label{l2wj1}`, `\label{sjxr}`, `\label{l2.06}`,
`\label{l2.07,e2.05}`, `\label{sdf123,bh2.2,bh2.3-,bh2.c4-}`, `\label{la2.77aa}`), the standing
assumptions `(Hf)`, `(HI)`, `(HA)`, `(HN)`, `(HJ)`, `(Hg)`, `(HO)` of Section 3 (`\label{sec.3}`),
and the perturbation hypotheses `(HJ^*)`, `(HO^*)` of Section 4 (`\label{sec.4}`) of
Weng–Chen–Huang–O'Regan (`arXiv:2011.07789v1`).

## Main declarations

* Solution predicates and equivalence (`\label{p1}`, `\label{sdf123,bh2.2,bh2.3-,bh2.c4-}`):
  `Papers.«arxiv-2011.07789».IsFIDHVIDiffSolution`,
  `Papers.«arxiv-2011.07789».IsFIDHVIClassicalSolution`,
  `Papers.«arxiv-2011.07789».IsFIDHVIMildSolution`,
  `Papers.«arxiv-2011.07789».isFIDHVIDiffSolution_iff_isFIDHVIMildSolution`.
* Instantiations of Section 2 background lemmas:
  `Papers.«arxiv-2011.07789».clarkeComposition_pseudomonotone`,
  `Papers.«arxiv-2011.07789».browderHess_surjective`,
  `Papers.«arxiv-2011.07789».caputoCauchy_iff_integral`,
  `Papers.«arxiv-2011.07789».impulsiveCaputoCauchy_iff_integral`,
  `Papers.«arxiv-2011.07789».impulsiveGronwall_bound`.
* Section 3 hypotheses: `Papers.«arxiv-2011.07789».Hypf`, `Papers.«arxiv-2011.07789».HypI`,
  `Papers.«arxiv-2011.07789».HypA`, `Papers.«arxiv-2011.07789».HypN`,
  `Papers.«arxiv-2011.07789».HypNStrong`, `Papers.«arxiv-2011.07789».HypJ`,
  `Papers.«arxiv-2011.07789».Hypg`, `Papers.«arxiv-2011.07789».HypO`.
* Section 4 perturbation hypotheses: `Papers.«arxiv-2011.07789».HypJStar`,
  `Papers.«arxiv-2011.07789».HypOStar`.

## Source correspondence

* `main.tex` (`arXiv:2011.07789v1`):
  - Problem 2.1 (`\label{p1}`): `IsFIDHVIDiffSolution`, `IsFIDHVIClassicalSolution`.
  - Lemma 2.1 (`\label{l2wj1}`): `clarkeComposition_pseudomonotone`.
  - Lemma 2.2 (`\label{sjxr}`): `browderHess_surjective`.
  - Lemma 2.3 (`\label{l2.06}`): `caputoCauchy_iff_integral`.
  - Lemma 2.4 (`\label{l2.07,e2.05}`): `impulsiveCaputoCauchy_iff_integral`.
  - Definition 2.6 (`\label{sdf123,bh2.2,bh2.3-,bh2.c4-}`): `IsFIDHVIMildSolution`,
    `isFIDHVIDiffSolution_iff_isFIDHVIMildSolution`.
  - Lemma 2.5 (`\label{la2.77aa}`): `impulsiveGronwall_bound`.
  - Section 3 assumptions (`\label{sec.3}`): `Hypf`, `HypI`, `HypA`, `HypN`, `HypNStrong`,
    `HypJ`, `Hypg`, `HypO`.
  - Section 4 assumptions (`\label{sec.4}`): `HypJStar`, `HypOStar`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti Topology VariationalAnalysis
open scoped ENNReal NNReal

namespace Papers.arxiv_2011_07789

/-! ### 1. Fractional Impulsive Differential Hemivariational Inequality (Problem 2.1) -/

section ProblemFormulations

variable {m : ℕ} {g : ImpulseGrid m}
variable {Z₁ Z₂ Y : Type*} [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
variable [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Problem 2.1 (`\label{p1}`) in regularized Caputo differential form**: a pair
`(z, y) : ImpulsiveCont g Z₁ × ImpulsiveCont g Z₂` solves the fractional impulsive differential
hemivariational inequality of order `κ` with initial state `z₀ : Z₁` and impulse maps
`Θ : Fin m → Z₁ → Z₁` if its jump-subtracted continuous part
`z_cont(t) := z(t) - ∑_{\tau_j < t} Δz(\tau_j)` satisfies
`(I_{0^+}^{1 - κ}(z_cont - z_cont(0)))'(t) = f(t, z(t), y(t))` on `(0, T) \ {τ_1, ..., τ_m}`,
`Δz(\tau_j) = Θ_j(z(\tau_j))` for every `j : Fin m`, `z(0) = z₀`, and
`⟨A(t, y(t)), x⟩ + J⁰(t, N(y(t)); N x) ≥ ⟨gOp(t, z(t)), x⟩` for all `(t, x) ∈ [0, T] × Z₂`. -/
def IsFIDHVIDiffSolution (κ : ℝ) (z₀ : Z₁) (Θ : Fin m → Z₁ → Z₁)
    (f : ℝ → Z₁ → Z₂ → Z₁) (A : ℝ → Z₂ → StrongDual ℝ Z₂)
    (N : Z₂ →L[ℝ] Y) (J : ℝ → Y → ℝ) (gOp : ℝ → Z₁ → StrongDual ℝ Z₂)
    (z : ImpulsiveCont g Z₁) (y : ImpulsiveCont g Z₂) : Prop :=
  let z_cont : ℝ → Z₁ :=
    fun t ↦ z t - ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ g.node j < t), z.jump i
  (∀ t ∈ Ioo 0 g.T, (∀ j : Fin m, t ≠ g.node j) →
    HasDerivAt (riemannLiouvilleIntegral (1 - κ) 0 (fun s ↦ z_cont s - z_cont 0))
      (f t (z t) (y t)) t) ∧
  (∀ j : Fin m, z.jump j = Θ j (z (g.node j))) ∧
  z 0 = z₀ ∧
  ∀ t ∈ Icc 0 g.T, ∀ x : Z₂,
    gOp t (z t) x ≤ A t (y t) x + clarkeDirDeriv (J t) (N (y t)) (N x)

/-- Definitional unfolding of `IsFIDHVIDiffSolution`. -/
theorem isFIDHVIDiffSolution_iff (κ : ℝ) (z₀ : Z₁) (Θ : Fin m → Z₁ → Z₁)
    (f : ℝ → Z₁ → Z₂ → Z₁) (A : ℝ → Z₂ → StrongDual ℝ Z₂)
    (N : Z₂ →L[ℝ] Y) (J : ℝ → Y → ℝ) (gOp : ℝ → Z₁ → StrongDual ℝ Z₂)
    (z : ImpulsiveCont g Z₁) (y : ImpulsiveCont g Z₂) :
    IsFIDHVIDiffSolution κ z₀ Θ f A N J gOp z y ↔
      (∀ t ∈ Ioo 0 g.T, (∀ j : Fin m, t ≠ g.node j) →
        HasDerivAt
          (riemannLiouvilleIntegral (1 - κ) 0
            (fun s ↦ (z s - ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ g.node j < s), z.jump i) -
              (z 0 - ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ g.node j < 0), z.jump i)))
          (f t (z t) (y t)) t) ∧
      (∀ j : Fin m, z.jump j = Θ j (z (g.node j))) ∧
      z 0 = z₀ ∧
      ∀ t ∈ Icc 0 g.T, ∀ x : Z₂,
        gOp t (z t) x ≤ A t (y t) x + clarkeDirDeriv (J t) (N (y t)) (N x) :=
  Iff.rfl

/-- **Problem 2.1 (`\label{p1}`) in classical `C¹` Caputo form** (Definition `\ref{d2.5}`):
the jump-subtracted continuous part `z_cont` is continuously differentiable on `[0, T]` and
satisfies `{}^C D_{0^+}^κ z(t) = f(t, z(t), y(t))` away from the impulse nodes, together with the
impulse conditions, initial condition, and hemivariational inequality. -/
def IsFIDHVIClassicalSolution (κ : ℝ) (z₀ : Z₁) (Θ : Fin m → Z₁ → Z₁)
    (f : ℝ → Z₁ → Z₂ → Z₁) (A : ℝ → Z₂ → StrongDual ℝ Z₂)
    (N : Z₂ →L[ℝ] Y) (J : ℝ → Y → ℝ) (gOp : ℝ → Z₁ → StrongDual ℝ Z₂)
    (z : ImpulsiveCont g Z₁) (y : ImpulsiveCont g Z₂) : Prop :=
  let z_cont : ℝ → Z₁ :=
    fun t ↦ z t - ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ g.node j < t), z.jump i
  ContDiffOn ℝ 1 z_cont (Icc 0 g.T) ∧
  (∀ t ∈ Ioo 0 g.T, (∀ j : Fin m, t ≠ g.node j) → caputoDeriv κ 0 z t = f t (z t) (y t)) ∧
  (∀ j : Fin m, z.jump j = Θ j (z (g.node j))) ∧
  z 0 = z₀ ∧
  ∀ t ∈ Icc 0 g.T, ∀ x : Z₂,
    gOp t (z t) x ≤ A t (y t) x + clarkeDirDeriv (J t) (N (y t)) (N x)

/-- **Definition 2.6 (`\label{sdf123,bh2.2,bh2.3-,bh2.c4-}`)**: a pair
`(z, y) : ImpulsiveCont g Z₁ × ImpulsiveCont g Z₂` is a mild (integral-inclusion) solution of
Problem 2.1 if for all `t ∈ [0, T]`:
1. `z(t) = z₀ + ∑_{\tau_j < t} Θ_j(z(\tau_j)) + (I_{0^+}^κ f(·, z(·), y(·)))(t)`, and
2. `A(t, y(t)) + N^* θ(t) = gOp(t, z(t))` for some `θ(t) ∈ ∂_C J(t, N(y(t)))`. -/
def IsFIDHVIMildSolution (κ : ℝ) (z₀ : Z₁) (Θ : Fin m → Z₁ → Z₁)
    (f : ℝ → Z₁ → Z₂ → Z₁) (A : ℝ → Z₂ → StrongDual ℝ Z₂)
    (N : Z₂ →L[ℝ] Y) (J : ℝ → Y → ℝ) (gOp : ℝ → Z₁ → StrongDual ℝ Z₂)
    (z : ImpulsiveCont g Z₁) (y : ImpulsiveCont g Z₂) : Prop :=
  (∀ t ∈ Icc 0 g.T,
    z t = z₀ + ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ g.node j < t), Θ i (z (g.node i)) +
      riemannLiouvilleIntegral κ 0 (fun s ↦ f s (z s) (y s)) t) ∧
  ∀ t ∈ Icc 0 g.T,
    ∃ η ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N (y t)),
      A t (y t) + η = gOp t (z t)

/-- Definitional unfolding of `IsFIDHVIMildSolution`. -/
theorem isFIDHVIMildSolution_iff (κ : ℝ) (z₀ : Z₁) (Θ : Fin m → Z₁ → Z₁)
    (f : ℝ → Z₁ → Z₂ → Z₁) (A : ℝ → Z₂ → StrongDual ℝ Z₂)
    (N : Z₂ →L[ℝ] Y) (J : ℝ → Y → ℝ) (gOp : ℝ → Z₁ → StrongDual ℝ Z₂)
    (z : ImpulsiveCont g Z₁) (y : ImpulsiveCont g Z₂) :
    IsFIDHVIMildSolution κ z₀ Θ f A N J gOp z y ↔
      (∀ t ∈ Icc 0 g.T,
        z t = z₀ + ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ g.node j < t), Θ i (z (g.node i)) +
          riemannLiouvilleIntegral κ 0 (fun s ↦ f s (z s) (y s)) t) ∧
      ∀ t ∈ Icc 0 g.T,
        ∃ η ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N (y t)),
          A t (y t) + η = gOp t (z t) :=
  Iff.rfl

private lemma continuousOn_riemannLiouvilleIntegral_impulsiveCont
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (u : ImpulsiveCont g Z₁) :
    ContinuousOn (riemannLiouvilleIntegral α 0 u) (Icc 0 g.T) := by
  have hp : 0 < α / 2 := half_pos hα0
  have hpα : α / 2 < α := half_lt_self hα0
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 g.T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  exact continuousOn_riemannLiouvilleIntegral_of_memLp hp hpα hα1 g.pos_T
    (memLp_const ‖u‖) (fun _ _ ↦ norm_nonneg u) u.aestronglyMeasurable_Icc
    (fun t _ ↦ u.norm_eval_le t)

private lemma integrableOn_sub_rpow_Ioo_zero {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    IntegrableOn (fun s : ℝ ↦ (x - s) ^ (α - 1)) (Ioo 0 x) volume := by
  have h0 : IntervalIntegrable (fun s : ℝ ↦ s ^ (α - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hx).mp
    (by simpa [sub_self] using (h0.comp_sub_left x).symm)

private lemma integral_sub_rpow_Ioo_zero {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (∫ s in Ioo 0 x, (x - s) ^ (α - 1)) = x ^ α / α := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ (α - 1)) x, sub_self, sub_zero,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

private lemma riemannLiouvilleIntegrable_impulsiveCont
    {α x : ℝ} (hα : 0 < α) (u : ImpulsiveCont g Z₁) :
    RiemannLiouvilleIntegrable α 0 u x := by
  rcases le_or_gt x 0 with hle | hlt
  · exact riemannLiouvilleIntegrable_of_le hle u
  · rw [riemannLiouvilleIntegrable_iff]
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hdom : IntegrableOn (fun s : ℝ ↦ (‖u‖ / Real.Gamma α) * (x - s) ^ (α - 1)) (Ioo 0 x) :=
      (integrableOn_sub_rpow_Ioo_zero hα hlt.le).const_mul _
    have hker : Measurable (fun s : ℝ ↦ (x - s) ^ (α - 1) / Real.Gamma α) :=
      (((measurable_const (a := x)).sub measurable_id).pow_const (α - 1)).div_const _
    refine hdom.mono' (hker.aestronglyMeasurable.smul u.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hxs : 0 < x - s := sub_pos.mpr hs.2
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hxs _),
      abs_of_pos hG]
    calc (x - s) ^ (α - 1) / Real.Gamma α * ‖u s‖
        ≤ (x - s) ^ (α - 1) / Real.Gamma α * ‖u‖ :=
          mul_le_mul_of_nonneg_left (u.norm_eval_le s) (by positivity)
      _ = ‖u‖ / Real.Gamma α * (x - s) ^ (α - 1) := by ring

private lemma riemannLiouvilleIntegral_semigroup_impulsiveCont [CompleteSpace Z₁]
    {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (u : ImpulsiveCont g Z₁) (hx : 0 ≤ x) :
    riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral β 0 u) x =
      riemannLiouvilleIntegral (α + β) 0 u x := by
  rcases eq_or_lt_of_le hx with rfl | h0x
  · simp
  · let μ : Measure ℝ := volume.restrict (Ioo 0 x)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let K : ℝ × ℝ → Z₁ := S.indicator fun p ↦
      (((x - p.1) ^ (α - 1) / Real.Gamma α) * ((p.1 - p.2) ^ (β - 1) / Real.Gamma β)) • u p.2
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    have hu_snd : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.2) (μ.prod μ) := by
      let f_piece : Fin (m + 1) → ℝ → Z₁ := fun j s ↦
        u.pieces j ⟨max (g.τ j.castSucc) (min (g.τ j.succ) s),
          ⟨le_max_left _ _, max_le (g.castSucc_lt_succ j).le (min_le_left _ _)⟩⟩
      have hf_cont : ∀ j : Fin (m + 1), Continuous (f_piece j) := fun j ↦
        (u.pieces j).continuous.comp
          (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)
      have hu_decomp : (fun p : ℝ × ℝ ↦ u p.2) = fun p ↦
          ∑ j : Fin (m + 1),
            (Prod.snd ⁻¹' g.subinterval j).indicator (fun q : ℝ × ℝ ↦ f_piece j q.2) p := by
        ext p
        by_cases hp : p.2 ∈ Icc 0 g.T
        · have hmem := g.mem_subinterval_pieceIndex hp
          rw [Finset.sum_eq_single (g.pieceIndex p.2)]
          · have hcl := g.subinterval_subset_closedPiece _ hmem
            rw [indicator_of_mem (mem_preimage.mpr hmem), u.eval_eq_piece_of_mem_subinterval hmem]
            congr 1; ext; dsimp only; rw [min_eq_right hcl.2, max_eq_right hcl.1]
          · intro j _ hjne
            exact indicator_of_notMem (fun hj ↦
              Set.disjoint_left.mp (g.pairwise_disjoint_subinterval hjne) hj hmem) _
          · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
        · rw [u.eval_of_not_mem_Icc hp, Finset.sum_eq_zero]
          intro j _
          exact indicator_of_notMem (fun hj ↦ hp (g.subinterval_subset_Icc j hj)) _
      rw [hu_decomp]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        AEStronglyMeasurable.indicator
          (((hf_cont j).comp continuous_snd).aestronglyMeasurable)
          ((g.measurableSet_subinterval j).preimage measurable_snd)
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
      refine AEStronglyMeasurable.indicator ?_ hS
      have hm1 : Measurable fun p : ℝ × ℝ ↦ (x - p.1) ^ (α - 1) / Real.Gamma α :=
        ((measurable_const.sub measurable_fst).pow_const _).div_const _
      have hm2 : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (β - 1) / Real.Gamma β :=
        ((measurable_fst.sub measurable_snd).pow_const _).div_const _
      exact (hm1.mul hm2).aestronglyMeasurable.smul hu_snd
    have hK_slice_t : ∀ t ∈ Ioo 0 x, ∀ s ∈ Ioo 0 x, K (t, s) = (Ioo 0 t).indicator
        (fun s ↦ ((x - t) ^ (α - 1) / Real.Gamma α) •
          (((t - s) ^ (β - 1) / Real.Gamma β) • u s)) s := by
      intro t _ s hs
      by_cases hst : s < t
      · have hmem : s ∈ Ioo 0 t := ⟨hs.1, hst⟩
        simp [K, S, hst, indicator_of_mem hmem, smul_smul]
      · simp [K, S, hst]
    have hK_int : IntegrableOn K (Ioo 0 x ×ˢ Ioo 0 x) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hK_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hsub : Ioo 0 t ⊆ Ioo 0 x := Ioo_subset_Ioo_right ht.2.le
        have hint : Integrable
            ((Ioo 0 t).indicator fun s ↦ ((x - t) ^ (α - 1) / Real.Gamma α) •
              (((t - s) ^ (β - 1) / Real.Gamma β) • u s)) μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset hsub]
          exact Integrable.smul ((x - t) ^ (α - 1) / Real.Gamma α)
            (riemannLiouvilleIntegrable_iff.mp (riemannLiouvilleIntegrable_impulsiveCont hβ u))
        exact hint.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact (hK_slice_t t ht s hs).symm)
      · have hdom : Integrable
            (fun t : ℝ ↦ (‖u‖ * x ^ β / (Real.Gamma α * Real.Gamma (β + 1))) *
              (x - t) ^ (α - 1)) μ :=
          (integrableOn_sub_rpow_Ioo_zero hα h0x.le).const_mul _
        refine hdom.mono' hK_meas.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hsub : Ioo 0 t ⊆ Ioo 0 x := Ioo_subset_Ioo_right ht.2.le
        have hnn : 0 ≤ ∫ s, ‖K (t, s)‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have heq_norm : ∫ s, ‖K (t, s)‖ ∂μ = ∫ s in Ioo 0 t,
            ((x - t) ^ (α - 1) / Real.Gamma α) *
              (((t - s) ^ (β - 1) / Real.Gamma β) * ‖u s‖) := by
          calc ∫ s, ‖K (t, s)‖ ∂μ
              = ∫ s, (Ioo 0 t).indicator (fun s ↦ ((x - t) ^ (α - 1) / Real.Gamma α) *
                  (((t - s) ^ (β - 1) / Real.Gamma β) * ‖u s‖)) s ∂μ := by
                refine integral_congr_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                rw [hK_slice_t t ht s hs, norm_indicator_eq_indicator_norm]
                by_cases hst : s ∈ Ioo 0 t
                · have hxt : 0 < x - t := sub_pos.mpr ht.2
                  have hts : 0 < t - s := sub_pos.mpr hst.2
                  simp [indicator_of_mem hst, norm_smul,
                    abs_of_pos (Real.rpow_pos_of_pos hxt _),
                    abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hGα, abs_of_pos hGβ]
                · simp [indicator_of_notMem hst]
            _ = _ := by
              rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
        rw [heq_norm, integral_const_mul]
        have hinner : ∫ s in Ioo 0 t, ((t - s) ^ (β - 1) / Real.Gamma β) * ‖u s‖ ≤
            ‖u‖ * x ^ β / Real.Gamma (β + 1) := by
          have hdom_s : IntegrableOn
              (fun s : ℝ ↦ (‖u‖ / Real.Gamma β) * (t - s) ^ (β - 1)) (Ioo 0 t) :=
            (integrableOn_sub_rpow_Ioo_zero hβ ht.1.le).const_mul _
          have hu_int : IntegrableOn
              (fun s : ℝ ↦ ((t - s) ^ (β - 1) / Real.Gamma β) * ‖u s‖) (Ioo 0 t) := by
            have hker : Measurable (fun s : ℝ ↦ (t - s) ^ (β - 1) / Real.Gamma β) :=
              (((measurable_const (a := t)).sub measurable_id).pow_const (β - 1)).div_const _
            refine hdom_s.mono' (hker.aestronglyMeasurable.mul u.aestronglyMeasurable.norm) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hts : 0 < t - s := sub_pos.mpr hs.2
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hts _),
              abs_of_pos hGβ, abs_norm]
            calc (t - s) ^ (β - 1) / Real.Gamma β * ‖u s‖
                ≤ (t - s) ^ (β - 1) / Real.Gamma β * ‖u‖ :=
                  mul_le_mul_of_nonneg_left (u.norm_eval_le s) (by positivity)
              _ = ‖u‖ / Real.Gamma β * (t - s) ^ (β - 1) := by ring
          have h1 : ∫ s in Ioo 0 t, ((t - s) ^ (β - 1) / Real.Gamma β) * ‖u s‖ ≤
              ∫ s in Ioo 0 t, (‖u‖ / Real.Gamma β) * (t - s) ^ (β - 1) :=
            setIntegral_mono_on hu_int hdom_s measurableSet_Ioo fun s hs ↦ by
              have hts : 0 < t - s := sub_pos.mpr hs.2
              calc (t - s) ^ (β - 1) / Real.Gamma β * ‖u s‖
                  ≤ (t - s) ^ (β - 1) / Real.Gamma β * ‖u‖ :=
                    mul_le_mul_of_nonneg_left (u.norm_eval_le s) (by positivity)
                _ = ‖u‖ / Real.Gamma β * (t - s) ^ (β - 1) := by ring
          have h2 : ∫ s in Ioo 0 t, (‖u‖ / Real.Gamma β) * (t - s) ^ (β - 1) =
              ‖u‖ * t ^ β / Real.Gamma (β + 1) := by
            rw [integral_const_mul, integral_sub_rpow_Ioo_zero hβ ht.1.le,
              Real.Gamma_add_one hβ.ne']
            field_simp [hβ.ne', hGβ.ne']
          refine h1.trans (h2.trans_le ?_)
          have hGβ1 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
          have ht0 : 0 ≤ t := ht.1.le
          gcongr
          exact ht.2.le
        have hxt : 0 < x - t := sub_pos.mpr ht.2
        calc (x - t) ^ (α - 1) / Real.Gamma α *
              ∫ s in Ioo 0 t, ((t - s) ^ (β - 1) / Real.Gamma β) * ‖u s‖
            ≤ (x - t) ^ (α - 1) / Real.Gamma α * (‖u‖ * x ^ β / Real.Gamma (β + 1)) :=
              mul_le_mul_of_nonneg_left hinner (by positivity)
          _ = ‖u‖ * x ^ β / (Real.Gamma α * Real.Gamma (β + 1)) * (x - t) ^ (α - 1) := by ring
    have hlhs : riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral β 0 u) x =
        ∫ t in Ioo 0 x, ∫ s in Ioo 0 x, K (t, s) := by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hsub : Ioo 0 t ⊆ Ioo 0 x := Ioo_subset_Ioo_right ht.2.le
      have hslice : ∫ s in Ioo 0 x, K (t, s) = ∫ s in Ioo 0 x, (Ioo 0 t).indicator
          (fun s ↦ ((x - t) ^ (α - 1) / Real.Gamma α) •
            (((t - s) ^ (β - 1) / Real.Gamma β) • u s)) s :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hK_slice_t t ht s hs
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_smul, riemannLiouvilleIntegral_def]
    have hrhs : ∫ s in Ioo 0 x, ∫ t in Ioo 0 x, K (t, s) =
        riemannLiouvilleIntegral (α + β) 0 u x := by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsub : Ioo s x ⊆ Ioo 0 x := Ioo_subset_Ioo_left hs.1.le
      have hslice : ∫ t in Ioo 0 x, K (t, s) = ∫ t in Ioo 0 x, (Ioo s x).indicator
          (fun t ↦ (((x - t) ^ (α - 1) / Real.Gamma α) *
            ((t - s) ^ (β - 1) / Real.Gamma β)) • u s) t := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        by_cases hst : s < t
        · have hmem : t ∈ Ioo s x := ⟨hst, ht.2⟩
          simp [K, S, hst, indicator_of_mem hmem]
        · simp [K, S, hst]
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_smul_const]
      congr 1
      have hpull : ∫ t in Ioo s x,
          ((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (β - 1) / Real.Gamma β) =
          (Real.Gamma β)⁻¹ * riemannLiouvilleIntegral α s (fun t ↦ (t - s) ^ (β - 1)) x := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [smul_eq_mul]; ring
      rw [hpull, riemannLiouvilleIntegral_sub_rpow hα (by linarith) hs.2,
        show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
        show α + (β - 1) = α + β - 1 by ring]
      field_simp [hGβ.ne']
    rw [hlhs, ← setIntegral_prod K hK_int, ← setIntegral_prod_swap,
      setIntegral_prod (fun p : ℝ × ℝ ↦ K p.swap) hK_int.swap]
    exact hrhs

omit [NormedSpace ℝ Z₁] in
private lemma continuousAt_impulsiveCont_of_ne_node
    (u : ImpulsiveCont g Z₁) {t : ℝ} (ht : t ∈ Ioo 0 g.T)
    (hne : ∀ j : Fin m, t ≠ g.node j) :
    ContinuousAt u t := by
  let k := g.pieceIndex t
  have hmem : t ∈ g.subinterval k := g.mem_subinterval_pieceIndex ⟨ht.1.le, ht.2.le⟩
  have ht_le : t ≤ g.τ k.succ := (g.subinterval_subset_closedPiece k hmem).2
  have ht_lt : t < g.τ k.succ := by
    refine lt_of_le_of_ne ht_le fun heq ↦ ?_
    by_cases hk : k.val < m
    · let j : Fin m := ⟨k.val, hk⟩
      have hnode_eq : g.node j = g.τ k.succ := by
        rw [ImpulseGrid.node_def]
        exact congrArg g.τ (Fin.ext (by simp [j]))
      exact hne j (heq.trans hnode_eq.symm)
    · have hklast : k.succ = Fin.last (m + 1) := by ext; simp; omega
      rw [hklast, g.last_eq] at heq
      exact ht.2.ne heq
  have hnhds : g.subinterval k ∈ 𝓝 t := by
    by_cases hk0 : k.val = 0
    · have hk_eq : k = 0 := Fin.ext hk0
      rw [hk_eq, g.subinterval_zero, g.zero_eq]
      exact Icc_mem_nhds ht.1 (by simpa [hk_eq] using ht_lt)
    · rw [g.subinterval_of_ne_zero (fun h ↦ hk0 (by simp [h]))] at hmem ⊢
      exact Ioc_mem_nhds hmem.1 ht_lt
  exact (u.continuousOn_subinterval k).continuousAt hnhds

private lemma hasDerivAt_rl_comp_impulsiveCont [CompleteSpace Z₁]
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (u : ImpulsiveCont g Z₁)
    {t : ℝ} (ht : t ∈ Ioo 0 g.T) (hne : ∀ j : Fin m, t ≠ g.node j) :
    HasDerivAt (riemannLiouvilleIntegral (1 - κ) 0 (riemannLiouvilleIntegral κ 0 u)) (u t) t := by
  have hderiv : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, u s) (u t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (u.intervalIntegrable.mono_set (by rw [uIcc_of_le ht.1.le, uIcc_of_le g.pos_T.le]
                                         exact Icc_subset_Icc_right ht.2.le))
      u.aestronglyMeasurable.stronglyMeasurableAtFilter
      (continuousAt_impulsiveCont_of_ne_node u ht hne)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
  rw [riemannLiouvilleIntegral_semigroup_impulsiveCont (by linarith) hκ0 u hy.1.le,
    sub_add_cancel, riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hy.1.le,
    integral_Ioc_eq_integral_Ioo]

private lemma eq_zero_on_Icc_of_continuousOn_of_hasDerivAt_zero_off_nodes
    {h : ℝ → Z₁} (hh_cont : ContinuousOn h (Icc 0 g.T)) (hh0 : h 0 = 0)
    (hh_deriv : ∀ t ∈ Ioo 0 g.T, (∀ j : Fin m, t ≠ g.node j) → HasDerivAt h 0 t) :
    ∀ t ∈ Icc 0 g.T, h t = 0 := by
  have hpiece_const : ∀ (k : Fin (m + 1)), ∀ t ∈ g.closedPiece k, h t = h (g.τ k.castSucc) := by
    intro k
    let a := g.τ k.castSucc
    let b := g.τ k.succ
    have hab : a < b := g.castSucc_lt_succ k
    have hIoo_sub : Ioo a b ⊆ Ioo 0 g.T := fun s hs ↦
      ⟨lt_of_le_of_lt (g.grid_mem_Icc k.castSucc).1 hs.1,
        lt_of_lt_of_le hs.2 (g.grid_mem_Icc k.succ).2⟩
    have hIoo_ne : ∀ s ∈ Ioo a b, ∀ j : Fin m, s ≠ g.node j := by
      intro s hs j hEq
      rw [hEq, ImpulseGrid.node_def] at hs
      have h1 : k.castSucc < j.succ.castSucc := g.strictMono.lt_iff_lt.mp hs.1
      have h2 : j.succ.castSucc < k.succ := g.strictMono.lt_iff_lt.mp hs.2
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
    have hconst_Ioo : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, h x = h y := fun x hx y hy ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs ↦
          (hh_deriv s (hIoo_sub hs) (hIoo_ne s hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hh_deriv s (hIoo_sub hs) (hIoo_ne s hs)).deriv) hx hy
    let mid : ℝ := (a + b) / 2
    have hmid : mid ∈ Ioo a b := ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
    have hcont_ab : ContinuousOn h (Icc a b) := hh_cont.mono (g.closedPiece_subset_Icc k)
    have hmid_eq : h mid = h a := by
      have hseq : Tendsto (fun n : ℕ ↦ a + (mid - a) / ((n : ℝ) + 2)) atTop (𝓝[Icc a b] a) := by
        have h0 : Tendsto (fun n : ℕ ↦ (mid - a) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
            (tendsto_const_div_atTop_nhds_zero_nat (mid - a)).comp (tendsto_add_atTop_nat 2)
        have h1 := (tendsto_const_nhds (x := a)).add h0
        rw [add_zero] at h1
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
          (Eventually.of_forall fun n ↦ ?_)
        have hpos : 0 < (mid - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hmid.1) (by positivity)
        have hle : (mid - a) / ((n : ℝ) + 2) ≤ mid - a :=
          div_le_self (sub_pos.mpr hmid.1).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact ⟨by linarith, by linarith [hmid.2]⟩
      have htend := (hcont_ab a ⟨le_rfl, hab.le⟩).tendsto.comp hseq
      have hev : ∀ᶠ n : ℕ in atTop, h (a + (mid - a) / ((n : ℝ) + 2)) = h mid :=
        Eventually.of_forall fun n ↦ by
          have hpos : 0 < (mid - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hmid.1) (by positivity)
          have hlt : (mid - a) / ((n : ℝ) + 2) < mid - a :=
            div_lt_self (sub_pos.mpr hmid.1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact hconst_Ioo _ ⟨by linarith, by linarith [hmid.2]⟩ mid hmid
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h' ↦ h'.symm)) htend
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hta
    · rfl
    · rcases eq_or_lt_of_le ht.2 with rfl | htb
      · have hseq_b : Tendsto (fun n : ℕ ↦ b - (b - mid) / ((n : ℝ) + 2)) atTop
            (𝓝[Icc a b] b) := by
          have h0 : Tendsto (fun n : ℕ ↦ (b - mid) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
              (tendsto_const_div_atTop_nhds_zero_nat (b - mid)).comp (tendsto_add_atTop_nat 2)
          have h1 := (tendsto_const_nhds (x := b)).sub h0
          rw [sub_zero] at h1
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
            (Eventually.of_forall fun n ↦ ?_)
          have hpos : 0 < (b - mid) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hmid.2) (by positivity)
          have hle : (b - mid) / ((n : ℝ) + 2) ≤ b - mid :=
            div_le_self (sub_pos.mpr hmid.2).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact ⟨by linarith [hmid.1], by linarith⟩
        have htend_b := (hcont_ab b ⟨hab.le, le_rfl⟩).tendsto.comp hseq_b
        have hev_b : ∀ᶠ n : ℕ in atTop, h (b - (b - mid) / ((n : ℝ) + 2)) = h a :=
          Eventually.of_forall fun n ↦ by
            have hpos : 0 < (b - mid) / ((n : ℝ) + 2) :=
              div_pos (sub_pos.mpr hmid.2) (by positivity)
            have hlt : (b - mid) / ((n : ℝ) + 2) < b - mid :=
              div_lt_self (sub_pos.mpr hmid.2) (by linarith [Nat.cast_nonneg (α := ℝ) n])
            exact (hconst_Ioo _ ⟨by linarith [hmid.1], by linarith⟩ mid hmid).trans hmid_eq
        exact tendsto_nhds_unique htend_b
          (tendsto_const_nhds.congr' (hev_b.mono fun _ h' ↦ h'.symm))
      · exact (hconst_Ioo t ⟨hta, htb⟩ mid hmid).trans hmid_eq
  have hgrid_zero : ∀ n : ℕ, (hn : n ≤ m + 1) → h (g.τ ⟨n, by omega⟩) = 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      have h0_eq : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := rfl
      rw [h0_eq, g.zero_eq, hh0]
    | succ n ih =>
      intro hn
      let k : Fin (m + 1) := ⟨n, hn⟩
      have hstep := hpiece_const k (g.τ k.succ)
        (by rw [ImpulseGrid.closedPiece_def]; exact ⟨(g.castSucc_lt_succ k).le, le_rfl⟩)
      have hsucc_eq : (⟨n + 1, by omega⟩ : Fin (m + 2)) = k.succ := rfl
      have hcast_eq : k.castSucc = ⟨n, by omega⟩ := rfl
      rw [hsucc_eq, hstep, hcast_eq]
      exact ih (Nat.le_of_succ_le hn)
  intro t ht
  have hmem := g.mem_closedPiece_pieceIndex ht
  rw [hpiece_const (g.pieceIndex t) t hmem]
  exact hgrid_zero (g.pieceIndex t).val (g.pieceIndex t).isLt.le

omit [NormedSpace ℝ Z₁] in
private lemma jump_and_zero_of_impulsive_integral_contPart
    {F_rl : ℝ → Z₁} {Θ : Fin m → Z₁ → Z₁} {z₀ : Z₁} {z : ImpulsiveCont g Z₁}
    (hF0 : F_rl 0 = 0) (hF_cont : ContinuousOn F_rl (Icc 0 g.T))
    (hint : ∀ t ∈ Icc 0 g.T,
      z t = z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i)) +
        F_rl t) :
    (∀ j : Fin m, z.jump j = Θ j (z (g.node j))) ∧ z 0 = z₀ := by
  have hz0 : z 0 = z₀ := by
    have h0 := hint 0 ⟨le_rfl, g.pos_T.le⟩
    have hempty : Finset.univ.filter (fun i : Fin m ↦ g.node i < 0) = ∅ := by
      ext i; simp [not_lt.mpr (g.node_mem_Ioo i).1.le]
    simpa [hempty, hF0] using h0
  refine ⟨fun j ↦ ?_, hz0⟩
  have hnode := hint (g.node j) (Ioo_subset_Icc_self (g.node_mem_Ioo j))
  have hrl_tend : Tendsto F_rl (𝓝[>] (g.node j)) (𝓝 (F_rl (g.node j))) :=
    (hF_cont.continuousAt
      (Icc_mem_nhds (g.node_mem_Ioo j).1 (g.node_mem_Ioo j).2)).tendsto.mono_left
      nhdsWithin_le_nhds
  let S_after : Z₁ := ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i ≤ g.node j),
    Θ i (z (g.node i))
  have hsum_ev : ∀ᶠ t in 𝓝[>] (g.node j),
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i))) = S_after := by
    filter_upwards [Ioo_mem_nhdsGT (g.castSucc_lt_succ j.succ)] with t ht
    dsimp only [S_after]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hilt; by_contra hgt; push Not at hgt
      have hij : j < i := g.strictMono_node.lt_iff_lt.mp hgt
      have hle : g.τ j.succ.succ ≤ g.node i := by
        rw [ImpulseGrid.node_def]
        exact g.strictMono.monotone (by simp [Fin.le_iff_val_le_val]; omega)
      linarith [ht.2]
    · intro hle; exact lt_of_le_of_lt hle ht.1
  have hmem_Icc : ∀ᶠ t in 𝓝[>] (g.node j), t ∈ Icc 0 g.T := by
    filter_upwards [Ioo_mem_nhdsGT (g.node_mem_Ioo j).2] with t ht
    exact ⟨(g.node_mem_Ioo j).1.le.trans ht.1.le, ht.2.le⟩
  have htend_rhs : Tendsto z (𝓝[>] (g.node j))
      (𝓝 (z₀ + S_after + F_rl (g.node j))) := by
    have h1 : Tendsto (fun t ↦ z₀ +
          (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i))) +
          F_rl t)
        (𝓝[>] (g.node j)) (𝓝 (z₀ + S_after + F_rl (g.node j))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.congr' (hsum_ev.mono fun _ h ↦ h.symm))).add
        hrl_tend
    exact h1.congr' (hmem_Icc.mono fun t ht ↦ (hint t ht).symm)
  have hright_eq := tendsto_nhds_unique (z.tendsto_rightLim j) htend_rhs
  have hset : Finset.univ.filter (fun i : Fin m ↦ g.node i ≤ g.node j) =
      insert j (Finset.univ.filter (fun i : Fin m ↦ g.node i < g.node j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hle ↦ (eq_or_lt_of_le hle).imp (fun h ↦ g.strictMono_node.injective h) id,
      fun h ↦ h.elim (fun heq ↦ heq ▸ le_rfl) le_of_lt⟩
  have hnotmem : j ∉ Finset.univ.filter (fun i : Fin m ↦ g.node i < g.node j) := by simp
  rw [ImpulsiveCont.jump_def, hright_eq]
  dsimp only [S_after]
  rw [hset, Finset.sum_insert hnotmem]
  nth_rw 2 [hnode]; abel

/-- **Piecewise-continuous impulsive regularized Caputo Cauchy–Volterra equivalence**:
for `0 < κ < 1`, `Z₁` complete, any piecewise-continuous right-hand side `u : ℝ → Z₁`
(`IsImpulsiveCont g u`), initial state `z₀ : Z₁`, impulse maps `Θ : Fin m → Z₁ → Z₁`, and
`z : ImpulsiveCont g Z₁`, the node-guarded regularized Caputo impulsive Cauchy problem holds if
and only if `z` satisfies the fractional impulsive Volterra equation on `[0, T]`. -/
theorem impulsiveRegCaputo_iff_integral_of_isImpulsiveCont [CompleteSpace Z₁]
    {κ : ℝ} {u : ℝ → Z₁} {Θ : Fin m → Z₁ → Z₁} {z₀ : Z₁} {z : ImpulsiveCont g Z₁}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hu : IsImpulsiveCont g u) :
    let z_cont : ℝ → Z₁ :=
      fun t ↦ z t - ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), z.jump i
    ((∀ t ∈ Ioo 0 g.T, (∀ j : Fin m, t ≠ g.node j) →
        HasDerivAt (riemannLiouvilleIntegral (1 - κ) 0 (fun s ↦ z_cont s - z_cont 0)) (u t) t) ∧
      (∀ j : Fin m, z.jump j = Θ j (z (g.node j))) ∧ z 0 = z₀) ↔
      ∀ t ∈ Icc 0 g.T,
        z t = z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i)) +
          riemannLiouvilleIntegral κ 0 u t := by
  intro z_cont
  let u_ic : ImpulsiveCont g Z₁ := ImpulsiveCont.ofRaw hu
  have hu_eq : ∀ t ∈ Icc 0 g.T, u_ic t = u t := fun _ ht ↦ ImpulsiveCont.ofRaw_apply hu ht
  have hrl_eq : ∀ t ∈ Icc 0 g.T,
      riemannLiouvilleIntegral κ 0 u_ic t = riemannLiouvilleIntegral κ 0 u t := fun t ht ↦
    riemannLiouvilleIntegral_congr fun s hs ↦ hu_eq s ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hrl_cont : ContinuousOn (riemannLiouvilleIntegral κ 0 u_ic) (Icc 0 g.T) :=
    continuousOn_riemannLiouvilleIntegral_impulsiveCont hκ0 hκ1 u_ic
  have hzc_cont : ContinuousOn z_cont (Icc 0 g.T) := z.continuousOn_sub_sum_jump
  have hzc_zero : z_cont 0 = z 0 := by
    dsimp only [z_cont]
    have hempty : Finset.univ.filter (fun i : Fin m ↦ g.node i < 0) = ∅ := by
      ext i; simp [not_lt.mpr (g.node_mem_Ioo i).1.le]
    rw [hempty, Finset.sum_empty, sub_zero]
  let w : ℝ → Z₁ := fun s ↦ z_cont s - z_cont 0
  have hw_cont : ContinuousOn w (Icc 0 g.T) := hzc_cont.sub continuousOn_const
  constructor
  · rintro ⟨hderiv, hjump, hz0⟩
    let F : ℝ → Z₁ := riemannLiouvilleIntegral (1 - κ) 0 w
    let G : ℝ → Z₁ := riemannLiouvilleIntegral (1 - κ) 0 (riemannLiouvilleIntegral κ 0 u_ic)
    have hF_cont : ContinuousOn F (Icc 0 g.T) :=
      continuousOn_riemannLiouvilleIntegral (by linarith) g.pos_T.le hw_cont
    have hG_cont : ContinuousOn G (Icc 0 g.T) :=
      continuousOn_riemannLiouvilleIntegral (by linarith) g.pos_T.le hrl_cont
    have hFG_zero : ∀ y ∈ Icc 0 g.T, F y - G y = 0 :=
      eq_zero_on_Icc_of_continuousOn_of_hasDerivAt_zero_off_nodes (hF_cont.sub hG_cont)
        (by simp [F, G]) fun t ht hne ↦ by
          have hd1 : HasDerivAt F (u_ic t) t := by
            rw [hu_eq t ⟨ht.1.le, ht.2.le⟩]; exact hderiv t ht hne
          simpa using hd1.fun_sub (hasDerivAt_rl_comp_impulsiveCont hκ0 hκ1 u_ic ht hne)
    have hFG_eq : ∀ y ∈ Icc 0 g.T, F y = G y := fun y hy ↦ sub_eq_zero.mp (hFG_zero y hy)
    have hint_eq : ∀ x ∈ Icc 0 g.T,
        ∫ s in Ioo 0 x, w s = ∫ s in Ioo 0 x, riemannLiouvilleIntegral κ 0 u_ic s := by
      intro x hx
      have hcongr : riemannLiouvilleIntegral κ 0 F x = riemannLiouvilleIntegral κ 0 G x :=
        riemannLiouvilleIntegral_congr fun y hy ↦ hFG_eq y ⟨hy.1.le, hy.2.le.trans hx.2⟩
      have hlhs : riemannLiouvilleIntegral κ 0 F x = ∫ s in Ioo 0 x, w s := by
        dsimp only [F]
        rw [riemannLiouvilleIntegral_riemannLiouvilleIntegral hκ0 (by linarith) hw_cont hx,
          add_sub_cancel, riemannLiouvilleIntegral_one]
      have hrhs : riemannLiouvilleIntegral κ 0 G x =
          ∫ s in Ioo 0 x, riemannLiouvilleIntegral κ 0 u_ic s := by
        dsimp only [G]
        rw [riemannLiouvilleIntegral_riemannLiouvilleIntegral hκ0 (by linarith) hrl_cont hx,
          add_sub_cancel, riemannLiouvilleIntegral_one]
      rw [← hlhs, ← hrhs, hcongr]
    have hw_Ioo : ∀ t ∈ Ioo 0 g.T, w t = riemannLiouvilleIntegral κ 0 u_ic t := by
      intro t ht
      let clamp : ℝ → ℝ := fun s ↦ max 0 (min g.T s)
      have hclamp_mem : ∀ s, clamp s ∈ Icc 0 g.T := fun _ ↦
        ⟨le_max_left _ _, max_le g.pos_T.le (min_le_left _ _)⟩
      have hclamp_eq : ∀ s ∈ Icc 0 g.T, clamp s = s := fun s hs ↦ by
        simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
      have hw_cl : Continuous (fun s ↦ w (clamp s)) :=
        hw_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
          hclamp_mem
      have hrl_cl : Continuous (fun s ↦ riemannLiouvilleIntegral κ 0 u_ic (clamp s)) :=
        hrl_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
          hclamp_mem
      have hd1 : HasDerivAt (fun y ↦ ∫ s in Ioo 0 y, w s) (w t) t := by
        have h0 := intervalIntegral.integral_hasDerivAt_right (hw_cl.intervalIntegrable 0 t)
          hw_cl.aestronglyMeasurable.stronglyMeasurableAtFilter hw_cl.continuousAt
        rw [hclamp_eq t ⟨ht.1.le, ht.2.le⟩] at h0
        refine h0.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
        rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          congrArg w (hclamp_eq s ⟨hs.1.le, hs.2.le.trans hy.2.le⟩).symm
      have hd2 : HasDerivAt (fun y ↦ ∫ s in Ioo 0 y, w s)
          (riemannLiouvilleIntegral κ 0 u_ic t) t := by
        have h0 := intervalIntegral.integral_hasDerivAt_right (hrl_cl.intervalIntegrable 0 t)
          hrl_cl.aestronglyMeasurable.stronglyMeasurableAtFilter hrl_cl.continuousAt
        rw [hclamp_eq t ⟨ht.1.le, ht.2.le⟩] at h0
        refine h0.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
        rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo,
          hint_eq y (Ioo_subset_Icc_self hy)]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          congrArg (riemannLiouvilleIntegral κ 0 u_ic)
            (hclamp_eq s ⟨hs.1.le, hs.2.le.trans hy.2.le⟩).symm
      exact hd1.unique hd2
    have hw_all : ∀ t ∈ Icc 0 g.T, w t = riemannLiouvilleIntegral κ 0 u_ic t := fun t ht ↦
      sub_eq_zero.mp <| eq_zero_on_Icc_of_continuousOn_of_hasDerivAt_zero_off_nodes
        (hw_cont.sub hrl_cont) (by simp [w])
        (fun s hs _ ↦ (hasDerivAt_const s (0 : Z₁)).congr_of_eventuallyEq <| by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          exact sub_eq_zero.mpr (hw_Ioo r hr)) t ht
    intro t ht
    have hwt := hw_all t ht
    dsimp only [w] at hwt
    rw [hzc_zero, hz0] at hwt
    have hz_t : z t =
        z_cont t + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), z.jump i :=
      (sub_add_cancel _ _).symm
    rw [hz_t, eq_add_of_sub_eq hwt, hrl_eq t ht, Finset.sum_congr rfl fun i _ ↦ hjump i]
    abel
  · intro hint
    have hint_ic : ∀ t ∈ Icc 0 g.T,
        z t = z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i)) +
          riemannLiouvilleIntegral κ 0 u_ic t := fun t ht ↦ by
      rw [hrl_eq t ht]; exact hint t ht
    obtain ⟨hjump, hz0⟩ := jump_and_zero_of_impulsive_integral_contPart
      (riemannLiouvilleIntegral_same κ 0 u_ic) hrl_cont hint_ic
    refine ⟨fun t ht hne ↦ ?_, hjump, hz0⟩
    have hw_eq : ∀ s ∈ Icc 0 g.T, w s = riemannLiouvilleIntegral κ 0 u_ic s := by
      intro s hs
      dsimp only [w]
      rw [hzc_zero, hz0]
      dsimp only [z_cont]
      rw [hint_ic s hs, Finset.sum_congr rfl fun i _ ↦ hjump i]
      abel
    have hev : riemannLiouvilleIntegral (1 - κ) 0 w =ᶠ[𝓝 t]
        riemannLiouvilleIntegral (1 - κ) 0 (riemannLiouvilleIntegral κ 0 u_ic) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      exact riemannLiouvilleIntegral_congr fun s hs ↦ hw_eq s ⟨hs.1.le, hs.2.le.trans hy.2.le⟩
    rw [← hu_eq t ⟨ht.1.le, ht.2.le⟩]
    exact (hasDerivAt_rl_comp_impulsiveCont hκ0 hκ1 u_ic ht hne).congr_of_eventuallyEq hev

/-- **Equivalence between Problem 2.1 (`\label{p1}`) and Definition 2.6
(`\label{sdf123,bh2.2,bh2.3-,bh2.c4-}`)**: when `0 < κ < 1`, `Z₁` is complete,
`s ↦ f(s, z(s), y(s))` is piecewise continuous on `[0, T]` (`IsImpulsiveCont g`), and `J(t, ·)` is
locally Lipschitz on `Y` for every `t ∈ [0, T]`, regularized Caputo differential-hemivariational
solutions coincide with mild integral-inclusion solutions. -/
theorem isFIDHVIDiffSolution_iff_isFIDHVIMildSolution [CompleteSpace Z₁]
    {κ : ℝ} {z₀ : Z₁} {Θ : Fin m → Z₁ → Z₁}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    {z : ImpulsiveCont g Z₁} {y : ImpulsiveCont g Z₂}
    (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hf_ic : IsImpulsiveCont g (fun s ↦ f s (z s) (y s)))
    (hJ_lip : ∀ t ∈ Icc 0 g.T, LocallyLipschitzOn Set.univ (J t)) :
    IsFIDHVIDiffSolution κ z₀ Θ f A N J gOp z y ↔
      IsFIDHVIMildSolution κ z₀ Θ f A N J gOp z y := by
  rw [isFIDHVIDiffSolution_iff, isFIDHVIMildSolution_iff]
  have hcap := impulsiveRegCaputo_iff_integral_of_isImpulsiveCont (g := g) (Θ := Θ) (z₀ := z₀)
    (z := z) hκ0 hκ1 hf_ic
  dsimp only at hcap
  constructor
  · rintro ⟨hd, hj, hz0, hhvi⟩
    refine ⟨hcap.mp ⟨hd, hj, hz0⟩, fun t ht ↦ ?_⟩
    exact (exists_mem_precomp_clarkeSubdiff_eq_iff N (hJ_lip t ht) (y t) (A t (y t))
      (gOp t (z t))).mpr (hhvi t ht)
  · rintro ⟨hint, hincl⟩
    obtain ⟨hd, hj, hz0⟩ := hcap.mpr hint
    refine ⟨hd, hj, hz0, fun t ht ↦ ?_⟩
    exact (exists_mem_precomp_clarkeSubdiff_eq_iff N (hJ_lip t ht) (y t) (A t (y t))
      (gOp t (z t))).mp (hincl t ht)

/-- Classical `C¹` Caputo solutions of Problem 2.1 (`\label{p1}`) satisfy the mild
integral-inclusion formulation of Definition 2.6 (`\label{sdf123,bh2.2,bh2.3-,bh2.c4-}`). -/
theorem isFIDHVIClassicalSolution_to_mild [CompleteSpace Z₁]
    {κ : ℝ} {z₀ : Z₁} {Θ : Fin m → Z₁ → Z₁}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    {z : ImpulsiveCont g Z₁} {y : ImpulsiveCont g Z₂}
    (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hf_cont : ContinuousOn (fun s ↦ f s (z s) (y s)) (Icc 0 g.T))
    (hJ_lip : ∀ t ∈ Icc 0 g.T, LocallyLipschitzOn Set.univ (J t))
    (hsol : IsFIDHVIClassicalSolution κ z₀ Θ f A N J gOp z y) :
    IsFIDHVIMildSolution κ z₀ Θ f A N J gOp z y := by
  obtain ⟨hc1, hcap, hj, hz0, hhvi⟩ := hsol
  have hint := (impulsiveCaputo_iff_integral (g := g) (Θ := Θ) (z₀ := z₀) (z := z)
    hκ0 hκ1 hf_cont hc1).mp ⟨hcap, hj, hz0⟩
  refine ⟨hint, fun t ht ↦ ?_⟩
  exact (exists_mem_precomp_clarkeSubdiff_eq_iff N (hJ_lip t ht) (y t) (A t (y t))
    (gOp t (z t))).mpr (hhvi t ht)

end ProblemFormulations

/-! ### 2. Preliminary Lemmas from Section 2 -/

section PreliminaryLemmas

/-- **Lemma 2.1 (`\label{l2wj1}`, Han–Migórski–Sofonea Proposition 5.6)**: if `ψ : U₁ →L[ℝ] U₂` is
a compact continuous linear operator from a real normed space `U₁` into a reflexive real Banach
space `U₂` and `φ : U₂ → ℝ` is locally Lipschitz with linear Clarke subgradient growth
`‖ζ‖ ≤ c_φ (1 + ‖w‖)`, then `W(u) = ψ^* ∂_C φ(ψ(u))` is a set-valued pseudomonotone operator. -/
theorem clarkeComposition_pseudomonotone {U₁ U₂ : Type*}
    [NormedAddCommGroup U₁] [NormedSpace ℝ U₁]
    [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ U₂))
    {ψ : U₁ →L[ℝ] U₂} {φ : U₂ → ℝ} {c_φ : ℝ}
    (hψ : IsCompactOperator ψ) (hφ : LocallyLipschitzOn Set.univ φ)
    (hc_φ : 0 ≤ c_φ) (hgrowth : ∀ w : U₂, ∀ ζ ∈ clarkeSubdiff φ w, ‖ζ‖ ≤ c_φ * (1 + ‖w‖)) :
    IsSetPseudomonotoneDual
      (fun u : U₁ ↦ (ContinuousLinearMap.precomp ℝ ψ) '' clarkeSubdiff φ (ψ u)) :=
  isSetPseudomonotoneDual_comp_clarkeSubdiff hrefl₂ hψ hφ hc_φ hgrowth

/-- **Lemma 2.2 (`\label{sjxr}`, Zeng–Liu–Migórski Corollary 7)**: if `U₀` is a separable reflexive
real Banach space, `T : U₀ → U₀^*` is pseudomonotone and strongly monotone with modulus `c_T > 0`,
`G : U₀ → Set U₀^*` is set-valued pseudomonotone with linear growth `‖η‖ ≤ c_G ‖u‖ + c^*`, and
`c_G < c_T`, then `T + G` is surjective onto `U₀^*`. -/
theorem browderHess_surjective {U₀ : Type*}
    [NormedAddCommGroup U₀] [NormedSpace ℝ U₀] [TopologicalSpace.SeparableSpace U₀]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ U₀))
    {T : U₀ → StrongDual ℝ U₀} {G : U₀ → Set (StrongDual ℝ U₀)}
    {c_T c_G c_star : ℝ}
    (hcG : 0 ≤ c_G) (hcstar : 0 ≤ c_star)
    (hT_pseudo : IsPseudomonotoneDual T) (hT_strong : IsStronglyMonotoneDual T c_T)
    (hG_pseudo : IsSetPseudomonotoneDual G)
    (hG_growth : ∀ u : U₀, ∀ η ∈ G u, ‖η‖ ≤ c_G * ‖u‖ + c_star)
    (hsmall : c_G < c_T) (g : StrongDual ℝ U₀) :
    ∃ v : U₀, ∃ η ∈ G v, T v + η = g :=
  exists_mem_add_of_isPseudomonotoneDual hrefl hT_pseudo hT_strong hG_pseudo hcG hcstar
    hG_growth hsmall g

/-- **Lemma 2.3 (`\label{l2.06}`)**: interior-anchored Caputo Cauchy problem equivalence on `[0, T]`
for `0 < κ < 1`, `u ∈ C([0, T]; Z₁)`, and `z ∈ C¹([0, T]; Z₁)`. -/
theorem caputoCauchy_iff_integral {Z₁ : Type*}
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁]
    {κ a T : ℝ} {u z : ℝ → Z₁} {z₀ : Z₁}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (ha0 : 0 < a) (haT : a ≤ T)
    (hu : ContinuousOn u (Icc 0 T)) (hz : ContDiffOn ℝ 1 z (Icc 0 T)) :
    ((∀ t ∈ Ioo 0 T, caputoDeriv κ 0 z t = u t) ∧ z a = z₀) ↔
      ∀ t ∈ Icc 0 T,
        z t = z₀ - riemannLiouvilleIntegral κ 0 u a + riemannLiouvilleIntegral κ 0 u t :=
  caputoDeriv_eq_iff_integral_eq hκ0 hκ1 ha0 haT hu hz

/-- **Lemma 2.4 (`\label{l2.07,e2.05}`)**: impulsive Caputo Cauchy problem equivalence on
`ImpulsiveCont g Z₁` for `0 < κ < 1` and `u ∈ C([0, T]; Z₁)`. -/
theorem impulsiveCaputoCauchy_iff_integral {m : ℕ} {g : ImpulseGrid m} {Z₁ : Type*}
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁]
    {κ : ℝ} {u : ℝ → Z₁} {Θ : Fin m → Z₁ → Z₁} {z₀ : Z₁} {z : ImpulsiveCont g Z₁}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hu : ContinuousOn u (Icc 0 g.T))
    (hzc1 : ContDiffOn ℝ 1
      (fun t ↦ z t - ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ g.node j < t), z.jump i)
      (Icc 0 g.T)) :
    ((∀ t ∈ Ioo 0 g.T, (∀ j : Fin m, t ≠ g.node j) → caputoDeriv κ 0 z t = u t) ∧
      (∀ j : Fin m, z.jump j = Θ j (z (g.node j))) ∧ z 0 = z₀) ↔
      ∀ t ∈ Icc 0 g.T,
        z t = z₀ + ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ g.node j < t), Θ i (z (g.node i)) +
          riemannLiouvilleIntegral κ 0 u t :=
  impulsiveCaputo_iff_integral hκ0 hκ1 hu hzc1

/-- **Lemma 2.5 (`\label{la2.77aa}`, Wang–Fečkan–Zhou Lemma 3.4)**: nonlinear impulsive weakly
singular fractional Gronwall inequality for `z ∈ ImpulsiveCont g Z₁`. -/
theorem impulsiveGronwall_bound {m : ℕ} {g : ImpulseGrid m} {Z₁ : Type*}
    [NormedAddCommGroup Z₁]
    {κ k₁ k₂ Dstar : ℝ} {d : Fin m → ℝ} {z : ImpulsiveCont g Z₁}
    (hκ : 0 < κ) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hd_nn : ∀ j : Fin m, 0 ≤ d j) (hDstar : 0 ≤ Dstar) (hd_le : ∀ j : Fin m, d j ≤ Dstar)
    (hstep : ∀ t ∈ Icc 0 g.T,
      ‖z t‖ ≤ k₁ + k₂ * (∫ s in (0 : ℝ)..t, (t - s) ^ (κ - 1) * ‖z s‖) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), d i * ‖z (g.node i)‖) :
    ∀ j : Fin (m + 1), ∀ t ∈ g.subinterval j,
      ‖z t‖ ≤ k₁ * (1 + Dstar * Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * t ^ κ)) ^ j.val *
        Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * t ^ κ) :=
  impulsive_fractional_gronwall_norm hκ hk₁ hk₂ hd_nn hDstar hd_le hstep

end PreliminaryLemmas

/-! ### 3. Standing Hypotheses for Section 3 and Section 4 -/

section StandingHypotheses

variable {m : ℕ} (g : ImpulseGrid m)

/-- **Hypothesis `(Hf)` (Section 3, lines 369–376)**: `f : ℝ → Z₁ → Z₂ → Z₁` is continuous in `t`
on `[0, T]` for fixed `(z, y)`, globally Lipschitz in `(z, y)` with constant `M₁ > 0`, and
dominated in norm on `[0, T]` by a nonnegative `φ ∈ L^{1/p}([0, T])` with `0 < p < κ < 1`. -/
def Hypf {Z₁ Z₂ : Type*} [NormedAddCommGroup Z₁] [NormedAddCommGroup Z₂]
    (κ p M₁ : ℝ) (φ : ℝ → ℝ) (f : ℝ → Z₁ → Z₂ → Z₁) : Prop :=
  0 < p ∧ p < κ ∧ κ < 1 ∧ 0 < M₁ ∧
  (∀ z : Z₁, ∀ y : Z₂, ContinuousOn (fun t ↦ f t z y) (Icc 0 g.T)) ∧
  (∀ t ∈ Icc 0 g.T, ∀ z₁ z₂ : Z₁, ∀ y₁ y₂ : Z₂,
    ‖f t z₁ y₁ - f t z₂ y₂‖ ≤ M₁ * (‖z₁ - z₂‖ + ‖y₁ - y₂‖)) ∧
  MemLp φ (ENNReal.ofReal (1 / p)) (volume.restrict (Icc 0 g.T)) ∧
  (∀ t ∈ Icc 0 g.T, 0 ≤ φ t) ∧
  (∀ t ∈ Icc 0 g.T, ∀ z : Z₁, ∀ y : Z₂, ‖f t z y‖ ≤ φ t)

/-- Definitional unfolding of `Hypf`. -/
@[simp] theorem hypf_iff {Z₁ Z₂ : Type*} [NormedAddCommGroup Z₁] [NormedAddCommGroup Z₂]
    {κ p M₁ : ℝ} {φ : ℝ → ℝ} {f : ℝ → Z₁ → Z₂ → Z₁} :
    Hypf g κ p M₁ φ f ↔
      0 < p ∧ p < κ ∧ κ < 1 ∧ 0 < M₁ ∧
      (∀ z : Z₁, ∀ y : Z₂, ContinuousOn (fun t ↦ f t z y) (Icc 0 g.T)) ∧
      (∀ t ∈ Icc 0 g.T, ∀ z₁ z₂ : Z₁, ∀ y₁ y₂ : Z₂,
        ‖f t z₁ y₁ - f t z₂ y₂‖ ≤ M₁ * (‖z₁ - z₂‖ + ‖y₁ - y₂‖)) ∧
      MemLp φ (ENNReal.ofReal (1 / p)) (volume.restrict (Icc 0 g.T)) ∧
      (∀ t ∈ Icc 0 g.T, 0 ≤ φ t) ∧
      (∀ t ∈ Icc 0 g.T, ∀ z : Z₁, ∀ y : Z₂, ‖f t z y‖ ≤ φ t) :=
  Iff.rfl

/-- Under `Hypf`, composing `f` with any impulsive-continuous trajectories
`z : ImpulsiveCont g Z₁` and `y : ImpulsiveCont g Z₂` produces a piecewise-continuous function
satisfying `IsImpulsiveCont g`. -/
theorem Hypf.isImpulsiveCont_comp {g : ImpulseGrid m} {Z₁ Z₂ : Type*}
    [NormedAddCommGroup Z₁] [NormedAddCommGroup Z₂]
    {κ p M₁ : ℝ} {φ : ℝ → ℝ} {f : ℝ → Z₁ → Z₂ → Z₁}
    (hf : Hypf g κ p M₁ φ f) (z : ImpulsiveCont g Z₁) (y : ImpulsiveCont g Z₂) :
    IsImpulsiveCont g (fun s ↦ f s (z s) (y s)) := by
  obtain ⟨_, _, _, hm1, hf_t, hf_lip, _, _, _⟩ := (hypf_iff g).mp hf
  let fzy : ImpulsiveCont g Z₁ := ImpulsiveCont.compOfLipschitz₂ f hm1.le hm1.le hf_t
    (fun t ht x₁ x₂ y₁ y₂ ↦ by linarith [hf_lip t ht x₁ x₂ y₁ y₂]) z y
  have heq : ∀ s ∈ Icc 0 g.T, fzy s = f s (z s) (y s) := fun s hs ↦
    ImpulsiveCont.compOfLipschitz₂_apply f hm1.le hm1.le hf_t _ z y hs
  rw [isImpulsiveCont_iff]
  refine ⟨fun j ↦ (fzy.continuousOn_subinterval j).congr
      (fun s hs ↦ (heq s (g.subinterval_subset_Icc j hs)).symm),
    fun j ↦ ⟨fzy.rightLim j, (fzy.tendsto_rightLim j).congr' ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT (g.node_mem_Ioo j).2] with s hs
  exact heq s ⟨(g.node_mem_Ioo j).1.le.trans hs.1.le, hs.2.le⟩

/-- **Hypothesis `(HI)` (Section 3, lines 378–379)**: each impulse operator `Θ_j : Z₁ → Z₁`
(`j : Fin m`) is bounded on bounded sets and globally Lipschitz with constant `d_j > 0`. -/
def HypI {Z₁ : Type*} [NormedAddCommGroup Z₁] (d : Fin m → ℝ) (Θ : Fin m → Z₁ → Z₁) : Prop :=
  ∀ j : Fin m, 0 < d j ∧
    (∀ s : Set Z₁, Bornology.IsBounded s → Bornology.IsBounded (Θ j '' s)) ∧
    ∀ z₁ z₂ : Z₁, ‖Θ j z₁ - Θ j z₂‖ ≤ d j * ‖z₁ - z₂‖

/-- Definitional unfolding of `HypI`. -/
@[simp] theorem hypI_iff {Z₁ : Type*} [NormedAddCommGroup Z₁]
    {d : Fin m → ℝ} {Θ : Fin m → Z₁ → Z₁} :
    HypI d Θ ↔
      ∀ j : Fin m, 0 < d j ∧
        (∀ s : Set Z₁, Bornology.IsBounded s → Bornology.IsBounded (Θ j '' s)) ∧
        ∀ z₁ z₂ : Z₁, ‖Θ j z₁ - Θ j z₂‖ ≤ d j * ‖z₁ - z₂‖ :=
  Iff.rfl

/-- **Hypothesis `(HA)` (Section 3, lines 381–385)**: `A : ℝ → Z₂ → StrongDual ℝ Z₂` is
continuous in `t ∈ [0, T]` for every `y ∈ Z₂`, and for every `t ∈ [0, T]`, `A(t, ·)` is bounded,
demicontinuous, and strongly monotone with modulus `m_A > 0`. -/
def HypA {Z₂ : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (m_A : ℝ) (A : ℝ → Z₂ → StrongDual ℝ Z₂) : Prop :=
  0 < m_A ∧
  (∀ y : Z₂, ContinuousOn (fun t ↦ A t y) (Icc 0 g.T)) ∧
  ∀ t ∈ Icc 0 g.T,
    IsBoundedOperator (A t) ∧ IsDemicontinuous (A t) ∧ IsStronglyMonotoneDual (A t) m_A

/-- Definitional unfolding of `HypA`. -/
@[simp] theorem hypA_iff {Z₂ : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    {m_A : ℝ} {A : ℝ → Z₂ → StrongDual ℝ Z₂} :
    HypA g m_A A ↔
      0 < m_A ∧
      (∀ y : Z₂, ContinuousOn (fun t ↦ A t y) (Icc 0 g.T)) ∧
      ∀ t ∈ Icc 0 g.T,
        IsBoundedOperator (A t) ∧ IsDemicontinuous (A t) ∧ IsStronglyMonotoneDual (A t) m_A :=
  Iff.rfl

/-- **Hypothesis `(HN)` (Section 3, line 387, sharp form)**: `N : Z₂ →L[ℝ] Y` is a compact
continuous linear operator. -/
def HypN {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (N : Z₂ →L[ℝ] Y) : Prop :=
  IsCompactOperator N

/-- Definitional unfolding of `HypN`. -/
@[simp] theorem hypN_iff {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {N : Z₂ →L[ℝ] Y} :
    HypN N ↔ IsCompactOperator N :=
  Iff.rfl

/-- **Literal printed Hypothesis `(HN)` (Section 3, line 387)**: `N : Z₂ →L[ℝ] Y` is compact and
surjective (see `README.md#formalization-notes` for why surjectivity fails in Section 5 and is
unneeded). -/
def HypNStrong {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (N : Z₂ →L[ℝ] Y) : Prop :=
  IsCompactOperator N ∧ Function.Surjective N

/-- Definitional unfolding of `HypNStrong`. -/
@[simp] theorem hypNStrong_iff {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {N : Z₂ →L[ℝ] Y} :
    HypNStrong N ↔ IsCompactOperator N ∧ Function.Surjective N :=
  Iff.rfl

/-- **Hypothesis `(HJ)` (Section 3, lines 389–397)**: `J : ℝ → Y → ℝ` is continuous in
`t ∈ [0, T]` for each `x ∈ Y`, locally Lipschitz in `x ∈ Y` for each `t ∈ [0, T]`, has linear
Clarke subgradient growth `‖θ‖ ≤ m_J (‖x‖ + 1)` with `m_J > 0`, and satisfies relaxed
monotonicity `⟨θ₁ - θ₂, y₁ - y₂⟩ ≥ -c_J ‖y₁ - y₂‖²` with `c_J > 0`. -/
def HypJ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m_J c_J : ℝ) (J : ℝ → Y → ℝ) : Prop :=
  0 < m_J ∧ 0 < c_J ∧
  (∀ x : Y, ContinuousOn (fun t ↦ J t x) (Icc 0 g.T)) ∧
  (∀ t ∈ Icc 0 g.T, LocallyLipschitzOn Set.univ (J t)) ∧
  (∀ t ∈ Icc 0 g.T, ∀ x : Y, ∀ θ ∈ clarkeSubdiff (J t) x, ‖θ‖ ≤ m_J * (‖x‖ + 1)) ∧
  ∀ t ∈ Icc 0 g.T, ∀ y₁ y₂ : Y,
    ∀ θ₁ ∈ clarkeSubdiff (J t) y₁, ∀ θ₂ ∈ clarkeSubdiff (J t) y₂,
      -c_J * ‖y₁ - y₂‖ ^ 2 ≤ (θ₁ - θ₂) (y₁ - y₂)

/-- Definitional unfolding of `HypJ`. -/
@[simp] theorem hypJ_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {m_J c_J : ℝ} {J : ℝ → Y → ℝ} :
    HypJ g m_J c_J J ↔
      0 < m_J ∧ 0 < c_J ∧
      (∀ x : Y, ContinuousOn (fun t ↦ J t x) (Icc 0 g.T)) ∧
      (∀ t ∈ Icc 0 g.T, LocallyLipschitzOn Set.univ (J t)) ∧
      (∀ t ∈ Icc 0 g.T, ∀ x : Y, ∀ θ ∈ clarkeSubdiff (J t) x, ‖θ‖ ≤ m_J * (‖x‖ + 1)) ∧
      ∀ t ∈ Icc 0 g.T, ∀ y₁ y₂ : Y,
        ∀ θ₁ ∈ clarkeSubdiff (J t) y₁, ∀ θ₂ ∈ clarkeSubdiff (J t) y₂,
          -c_J * ‖y₁ - y₂‖ ^ 2 ≤ (θ₁ - θ₂) (y₁ - y₂) :=
  Iff.rfl

/-- **Hypothesis `(Hg)` (Section 3, lines 399–404)**: `gOp : ℝ → Z₁ → StrongDual ℝ Z₂` is
continuous in `t ∈ [0, T]` for each `z ∈ Z₁` and globally Lipschitz in `z` with constant
`m_g > 0`. -/
def Hypg {Z₁ Z₂ : Type*} [NormedAddCommGroup Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (m_g : ℝ) (gOp : ℝ → Z₁ → StrongDual ℝ Z₂) : Prop :=
  0 < m_g ∧
  (∀ z : Z₁, ContinuousOn (fun t ↦ gOp t z) (Icc 0 g.T)) ∧
  ∀ t ∈ Icc 0 g.T, ∀ z₁ z₂ : Z₁, ‖gOp t z₁ - gOp t z₂‖ ≤ m_g * ‖z₁ - z₂‖

/-- Definitional unfolding of `Hypg`. -/
@[simp] theorem hypg_iff {Z₁ Z₂ : Type*} [NormedAddCommGroup Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    {m_g : ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂} :
    Hypg g m_g gOp ↔
      0 < m_g ∧
      (∀ z : Z₁, ContinuousOn (fun t ↦ gOp t z) (Icc 0 g.T)) ∧
      ∀ t ∈ Icc 0 g.T, ∀ z₁ z₂ : Z₁, ‖gOp t z₁ - gOp t z₂‖ ≤ m_g * ‖z₁ - z₂‖ :=
  Iff.rfl

/-- **Hypothesis `(HO)` (Section 3, lines 406–410)**: coercive dominance `m_A > c_J ‖N‖²` and
smallness parameter bound `T^κ M₁ m_g / (κ (m_A - c_J ‖N‖²) Γ(κ)) < 1`. -/
def HypO {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (κ M₁ m_A c_J m_g : ℝ) (N : Z₂ →L[ℝ] Y) : Prop :=
  c_J * ‖N‖ ^ 2 < m_A ∧
  g.T ^ κ * M₁ * m_g / (κ * (m_A - c_J * ‖N‖ ^ 2) * Real.Gamma κ) < 1

/-- Definitional unfolding of `HypO`. -/
@[simp] theorem hypO_iff {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {κ M₁ m_A c_J m_g : ℝ} {N : Z₂ →L[ℝ] Y} :
    HypO g κ M₁ m_A c_J m_g N ↔
      c_J * ‖N‖ ^ 2 < m_A ∧
      g.T ^ κ * M₁ * m_g / (κ * (m_A - c_J * ‖N‖ ^ 2) * Real.Gamma κ) < 1 :=
  Iff.rfl

/-- **Hypothesis `(HJ^*)` (Section 4, lines 541–546)**: there exists `V : ℝ → ℝ` with `V(δ) ≥ 0`
for `δ > 0`, `lim_{δ → 0^+} V(δ) = 0`, and
`‖N^* θ - N^* θ_δ‖ ≤ V(δ)` for all `t ∈ [0, T]`, `y ∈ Z₂`, `θ ∈ ∂_C J(t, Ny)`, and
`θ_δ ∈ ∂_C J_δ(t, Ny)`. -/
def HypJStar {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (N : Z₂ →L[ℝ] Y) (J : ℝ → Y → ℝ) (Jδ : ℝ → ℝ → Y → ℝ) : Prop :=
  ∃ V : ℝ → ℝ,
    (∀ δ > 0, 0 ≤ V δ) ∧
    (∀ δ > 0, ∀ t ∈ Icc 0 g.T, ∀ y : Z₂,
      ∀ θ ∈ clarkeSubdiff (J t) (N y), ∀ θδ ∈ clarkeSubdiff (Jδ δ t) (N y),
        ‖ContinuousLinearMap.precomp ℝ N θ - ContinuousLinearMap.precomp ℝ N θδ‖ ≤ V δ) ∧
    Tendsto V (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `HypJStar`. -/
@[simp] theorem hypJStar_iff {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ} {Jδ : ℝ → ℝ → Y → ℝ} :
    HypJStar g N J Jδ ↔
      ∃ V : ℝ → ℝ,
        (∀ δ > 0, 0 ≤ V δ) ∧
        (∀ δ > 0, ∀ t ∈ Icc 0 g.T, ∀ y : Z₂,
          ∀ θ ∈ clarkeSubdiff (J t) (N y), ∀ θδ ∈ clarkeSubdiff (Jδ δ t) (N y),
            ‖ContinuousLinearMap.precomp ℝ N θ - ContinuousLinearMap.precomp ℝ N θδ‖ ≤ V δ) ∧
        Tendsto V (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- **Hypothesis `(HO^*)` (Section 4, lines 548–552)**: uniform coercivity margin `m_{A0} > 0`
such that `m_A > m_{A0} > c_{Jδ} ‖N‖²` and
`T^κ M₁ m_g / (κ (m_A - c_{Jδ} ‖N‖²) Γ(κ)) < 1` for all `δ > 0`. -/
def HypOStar {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (κ M₁ m_A m_g : ℝ) (c_Jδ : ℝ → ℝ) (N : Z₂ →L[ℝ] Y) : Prop :=
  ∃ m_A0 : ℝ, 0 < m_A0 ∧ m_A0 < m_A ∧
    ∀ δ > 0,
      c_Jδ δ * ‖N‖ ^ 2 < m_A0 ∧
      g.T ^ κ * M₁ * m_g / (κ * (m_A - c_Jδ δ * ‖N‖ ^ 2) * Real.Gamma κ) < 1

/-- Definitional unfolding of `HypOStar`. -/
@[simp] theorem hypOStar_iff {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {κ M₁ m_A m_g : ℝ} {c_Jδ : ℝ → ℝ} {N : Z₂ →L[ℝ] Y} :
    HypOStar g κ M₁ m_A m_g c_Jδ N ↔
      ∃ m_A0 : ℝ, 0 < m_A0 ∧ m_A0 < m_A ∧
        ∀ δ > 0,
          c_Jδ δ * ‖N‖ ^ 2 < m_A0 ∧
          g.T ^ κ * M₁ * m_g / (κ * (m_A - c_Jδ δ * ‖N‖ ^ 2) * Real.Gamma κ) < 1 :=
  Iff.rfl

end StandingHypotheses

end Papers.arxiv_2011_07789
