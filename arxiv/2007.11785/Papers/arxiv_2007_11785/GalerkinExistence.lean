module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, "Optimal
   management of harvested population at the edge of extinction", arXiv:2007.11785v1,
   https://arxiv.org/abs/2007.11785v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2007_11785.OptimalControlCompactness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Sequences
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Galerkin Weak-to-Strong Continuity and Existence of Galerkin Optimal Controls

Establishes weak-to-strong uniform continuity of the `N`-mode spectral Galerkin mild solution map
and existence of Galerkin optimal controls (eq. (3.12) in `arXiv:2007.11785v1`),
completely under standard Lean axioms:

- Proves finite-dimensional subspace invariance `mem_galerkinSubspace_of_isGalerkinMildSolution` and
  a.e.-control congruence `isGalerkinMildSolution_congr_control_ae`.
- Establishes uniform-in-time boundedness and Lipschitz equicontinuity of Galerkin trajectories
  along weakly convergent control sequences in `admissibleCoeffControls τ T C`, applies
  Arzelà–Ascoli to prove `tendsto_uniform_galerkin_of_weak_tendsto`.
- Deduces existence of optimal `N`-mode Galerkin controls `exists_optimalControl_galerkin`
  simultaneously minimizing both the projected-target cost (eq. (3.12)) and the
  unprojected-target cost (`kpphCost_eq_kpphCost_galerkinProj_add`).

## Main declarations

- `mem_galerkinSubspace_of_isGalerkinMildSolution`,
  `isGalerkinMildSolution_congr_control_ae`,
  `tendsto_uniform_galerkin_of_weak_tendsto`,
  `kpphCost_eq_kpphCost_galerkinProj_add`,
  `exists_optimalControl_galerkin`.

## Source correspondence

`arXiv:2007.11785v1` (`KPP_optimal_control_arXiv.tex`):

- Section 3.1, eq. (3.12), eq. (3.7), eq. (3.9)
  (lines 552–577): `kpphCost_eq_kpphCost_galerkinProj_add`, `exists_optimalControl_galerkin`.

-/

public section

noncomputable section

namespace Papers.arxiv_2007_11785

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

private lemma isFiniteMeasure_restrict_Icc_gal (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Icc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

private lemma measurePreserving_shift_Icc_gal (τ T : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ s + τ)
      (volume.restrict (Icc 0 (T - τ))) (volume.restrict (Icc τ T)) := by
  have hpre : (fun s : ℝ ↦ s + τ) ⁻¹' Icc τ T = Icc 0 (T - τ) := by
    ext s; simp only [mem_preimage, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hrest := (MeasureTheory.measurePreserving_add_right volume τ).restrict_preimage_emb
    (measurableEmbedding_addRight τ) (Icc τ T)
  rwa [hpre] at hrest

private lemma galerkinFlow_mem_galerkinSubspace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) (t : ℝ) (x : H) :
    OptimalControl.galerkinFlow e β N t x ∈ OptimalControl.galerkinSubspace e N := by
  rw [OptimalControl.galerkinFlow_apply]
  exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
    (OptimalControl.eigenvec_mem_galerkinSubspace e (Finset.mem_range.mp hk))

private lemma galerkinProjPerp_galerkinFlow {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) (t : ℝ) (x : H) :
    OptimalControl.galerkinProjPerp e N (OptimalControl.galerkinFlow e β N t x) = 0 := by
  rw [OptimalControl.galerkinProjPerp_apply,
    OptimalControl.galerkinProj_eq_self_of_mem e (galerkinFlow_mem_galerkinSubspace e β N t x),
    sub_self]

/-- Every Galerkin mild trajectory `y` stays in the finite-dimensional subspace
`galerkinSubspace e N` on `[0, T']`. -/
theorem mem_galerkinSubspace_of_isGalerkinMildSolution {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) {F : H → H} {C : V → H}
    {T' : ℝ} {y₀ : H} {u : ℝ → V} {y : ℝ → H}
    (hy : OptimalControl.IsGalerkinMildSolution e β N F C T' y₀ u y)
    {t : ℝ} (ht : t ∈ Icc 0 T') :
    y t ∈ OptimalControl.galerkinSubspace e N := by
  obtain ⟨hF_int, hu_int, hy_eq⟩ := hy.2.2 t ht
  have hperp_zero : OptimalControl.galerkinProjPerp e N (y t) = 0 := by
    rw [hy_eq, map_add, map_add, galerkinProjPerp_galerkinFlow,
      ← (OptimalControl.galerkinProjPerp e N).intervalIntegral_comp_comm hF_int,
      ← (OptimalControl.galerkinProjPerp e N).intervalIntegral_comp_comm hu_int]
    simp [galerkinProjPerp_galerkinFlow]
  have hproj_eq : OptimalControl.galerkinProj e N (y t) = y t := by
    rw [OptimalControl.galerkinProjPerp_apply] at hperp_zero
    exact (sub_eq_zero.mp hperp_zero).symm
  rw [← hproj_eq]
  exact OptimalControl.galerkinProj_mem_galerkinSubspace e N (y t)

/-- Almost-everywhere equality of controls on `[0, T']` preserves `IsGalerkinMildSolution`. -/
theorem isGalerkinMildSolution_congr_control_ae {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : HilbertBasis ℕ ℝ H} {β : ℕ → ℝ} {N : ℕ} {F : H → H} {C : V → H}
    {T' : ℝ} {y₀ : H} {u₁ u₂ : ℝ → V} {y : ℝ → H}
    (hu : u₁ =ᵐ[volume.restrict (Icc 0 T')] u₂)
    (hy : OptimalControl.IsGalerkinMildSolution e β N F C T' y₀ u₁ y) :
    OptimalControl.IsGalerkinMildSolution e β N F C T' y₀ u₂ y := by
  refine ⟨hy.1, hy.2.1, fun t ht ↦ ?_⟩
  obtain ⟨hF, hu1, heq⟩ := hy.2.2 t ht
  have hu_t : u₁ =ᵐ[volume.restrict (Icc 0 t)] u₂ :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hu
  have hflow_ae : (fun s ↦ OptimalControl.galerkinFlow e β N (t - s) (C (u₁ s)))
      =ᵐ[volume.restrict (Icc 0 t)]
      fun s ↦ OptimalControl.galerkinFlow e β N (t - s) (C (u₂ s)) :=
    hu_t.mono fun _ h ↦ by dsimp only; rw [h]
  refine ⟨hF, intervalIntegrable_congr_ae_of_le ht.1 hu1 hflow_ae, ?_⟩
  rw [heq]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hIoc := (ae_restrict_iff' measurableSet_Ioc).mp
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hflow_ae)
  simpa only [uIoc_of_le ht.1] using hIoc

private lemma intervalIntegral_galerkinFlow_split {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t)
    {g : ℝ → H}
    (hs_int : IntervalIntegrable (fun r ↦ OptimalControl.galerkinFlow e β N (s - r) (g r))
      volume 0 s)
    (ht_int : IntervalIntegrable (fun r ↦ OptimalControl.galerkinFlow e β N (t - r) (g r))
      volume 0 t) :
    (∫ r in (0 : ℝ)..t, OptimalControl.galerkinFlow e β N (t - r) (g r)) =
      OptimalControl.galerkinFlow e β N (t - s)
          (∫ r in (0 : ℝ)..s, OptimalControl.galerkinFlow e β N (s - r) (g r)) +
        ∫ r in s..t, OptimalControl.galerkinFlow e β N (t - r) (g r) := by
  have h0s : IntervalIntegrable (fun r ↦ OptimalControl.galerkinFlow e β N (t - r) (g r))
      volume 0 s :=
    ht_int.mono_set (by rw [uIcc_of_le (hs0.trans hst), uIcc_of_le hs0]
                        exact Icc_subset_Icc_right hst)
  have hst_int : IntervalIntegrable (fun r ↦ OptimalControl.galerkinFlow e β N (t - r) (g r))
      volume s t :=
    ht_int.mono_set (by rw [uIcc_of_le (hs0.trans hst), uIcc_of_le hst]
                        exact Icc_subset_Icc_left hs0)
  rw [← intervalIntegral.integral_add_adjacent_intervals h0s hst_int]
  congr 1
  rw [← (OptimalControl.galerkinFlow e β N (t - s)).intervalIntegral_comp_comm hs_int]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [← OptimalControl.galerkinFlow_add]
  congr 2; ring

private lemma isGalerkinMildSolution_sub_eq {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {e : HilbertBasis ℕ ℝ H} {β : ℕ → ℝ} {N : ℕ} {F : H → H} {C : V → H}
    {T' : ℝ} {y₀ : H} {u : ℝ → V} {y : ℝ → H}
    (hy : OptimalControl.IsGalerkinMildSolution e β N F C T' y₀ u y)
    {s t : ℝ} (hs : s ∈ Icc 0 T') (ht : t ∈ Icc 0 T') (hst : s ≤ t) :
    y t - y s =
      (OptimalControl.galerkinFlow e β N (t - s) (y s) -
          OptimalControl.galerkinFlow e β N 0 (y s)) +
        (∫ r in s..t, OptimalControl.galerkinFlow e β N (t - r) (F (y r))) +
        (∫ r in s..t, OptimalControl.galerkinFlow e β N (t - r) (C (u r))) := by
  obtain ⟨hFs, hus, heqs⟩ := hy.2.2 s hs
  obtain ⟨hFt, hut, heqt⟩ := hy.2.2 t ht
  have hmem_s := mem_galerkinSubspace_of_isGalerkinMildSolution e β N hy hs
  have h0_eq : OptimalControl.galerkinFlow e β N 0 (y s) = y s := by
    rw [OptimalControl.galerkinFlow_zero, OptimalControl.galerkinProj_eq_self_of_mem e hmem_s]
  have hF_split := intervalIntegral_galerkinFlow_split e β N hs.1 hst hFs hFt
  have hu_split := intervalIntegral_galerkinFlow_split e β N hs.1 hst hus hut
  have hflow0 : OptimalControl.galerkinFlow e β N t y₀ =
      OptimalControl.galerkinFlow e β N (t - s) (OptimalControl.galerkinFlow e β N s y₀) := by
    rw [← OptimalControl.galerkinFlow_add, sub_add_cancel]
  have hflow_ys : OptimalControl.galerkinFlow e β N (t - s) (y s) =
      OptimalControl.galerkinFlow e β N t y₀ +
        OptimalControl.galerkinFlow e β N (t - s)
          (∫ r in (0 : ℝ)..s, OptimalControl.galerkinFlow e β N (s - r) (F (y r))) +
        OptimalControl.galerkinFlow e β N (t - s)
          (∫ r in (0 : ℝ)..s, OptimalControl.galerkinFlow e β N (s - r) (C (u r))) := by
    rw [heqs, map_add, map_add, hflow0]
  rw [heqt, hF_split, hu_split, h0_eq, hflow_ys]
  abel

private lemma intervalIntegral_galerkinFlow_ctrl_tendsto {K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ)
    (C_ctrl : EuclideanSpace ℝ (Fin K) →L[ℝ] H) {τ T : ℝ}
    {Γ : ℕ → ℝ → EuclideanSpace ℝ (Fin K)} {ΓStar : ℝ → EuclideanSpace ℝ (Fin K)}
    (hΓ : ∀ n, MemLp (Γ n) 2 (volume.restrict (Icc τ T)))
    (hΓStar : MemLp ΓStar 2 (volume.restrict (Icc τ T)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ ((hΓ n).toLp (Γ n))) atTop
      (𝓝 (toWeakSpace ℝ _ (hΓStar.toLp ΓStar))))
    {t : ℝ} (ht : t ∈ Icc 0 (T - τ)) :
    Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t,
        OptimalControl.galerkinFlow e β N (t - s) (C_ctrl (shiftControl τ (Γ n) s)))
      atTop
      (𝓝 (∫ s in (0 : ℝ)..t,
        OptimalControl.galerkinFlow e β N (t - s) (C_ctrl (shiftControl τ ΓStar s)))) := by
  have := isFiniteMeasure_restrict_Icc_gal τ T
  have := isFiniteMeasure_restrict_Icc_gal 0 (T - τ)
  let hmp := measurePreserving_shift_Icc_gal τ T
  have hdecomp : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin K)),
      MemLp γ 2 (volume.restrict (Icc τ T)) →
      (∫ s in (0 : ℝ)..t,
          OptimalControl.galerkinFlow e β N (t - s) (C_ctrl (shiftControl τ γ s))) =
        ∑ j ∈ Finset.range N, ∑ i : Fin K,
          (∫ r in τ..(t + τ), Real.exp (β j * (τ + t - r)) * γ r i) •
            (⟪e j, C_ctrl (EuclideanSpace.single i 1)⟫_ℝ • e j) := by
    intro γ hγ
    have hγ_sh : MemLp (shiftControl τ γ) 2 (volume.restrict (Icc 0 (T - τ))) :=
      hγ.comp_measurePreserving hmp
    have hi_int : ∀ (j : ℕ) (i : Fin K), IntervalIntegrable
        (fun s ↦ Real.exp (β j * (t - s)) * shiftControl τ γ s i) volume 0 t := by
      intro j i
      have hcoord : IntegrableOn (fun s ↦ shiftControl τ γ s i) (Icc 0 (T - τ)) volume :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hγ_sh).integrable one_le_two
      have hbase : IntervalIntegrable (fun s ↦ shiftControl τ γ s i) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hcoord.mono_set (Icc_subset_Icc_right ht.2))
      have hcont : ContinuousOn (fun s ↦ Real.exp (β j * (t - s))) (Set.uIcc 0 t) := by
        fun_prop
      exact hbase.continuousOn_mul hcont
    have hpt : ∀ s, OptimalControl.galerkinFlow e β N (t - s) (C_ctrl (shiftControl τ γ s)) =
        ∑ j ∈ Finset.range N, ∑ i : Fin K,
          (Real.exp (β j * (t - s)) * shiftControl τ γ s i) •
            (⟪e j, C_ctrl (EuclideanSpace.single i 1)⟫_ℝ • e j) := by
      intro s
      rw [OptimalControl.galerkinFlow_apply]
      have hvec : shiftControl τ γ s =
          ∑ i : Fin K, shiftControl τ γ s i • EuclideanSpace.single i (1 : ℝ) := by
        ext l
        simp [Pi.single_apply]
      have hinner : ∀ j : ℕ, ⟪e j, C_ctrl (shiftControl τ γ s)⟫_ℝ =
          ∑ i : Fin K, shiftControl τ γ s i * ⟪e j, C_ctrl (EuclideanSpace.single i 1)⟫_ℝ := by
        intro j
        conv_lhs => rw [hvec]
        rw [map_sum, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, real_inner_smul_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hinner j, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]; congr 1; ring
    have hi_smul : ∀ (j : ℕ) (i : Fin K), IntervalIntegrable
        (fun s ↦ (Real.exp (β j * (t - s)) * shiftControl τ γ s i) •
          (⟪e j, C_ctrl (EuclideanSpace.single i 1)⟫_ℝ • e j)) volume 0 t :=
      fun j i ↦ (hi_int j i).smul_continuousOn continuousOn_const
    have hj_int : ∀ j ∈ Finset.range N, IntervalIntegrable
        (fun s ↦ ∑ i : Fin K,
          (Real.exp (β j * (t - s)) * shiftControl τ γ s i) •
            (⟪e j, C_ctrl (EuclideanSpace.single i 1)⟫_ℝ • e j)) volume 0 t := fun j _ ↦ by
      have hfn : (fun s ↦ ∑ i : Fin K,
            (Real.exp (β j * (t - s)) * shiftControl τ γ s i) •
              (⟪e j, C_ctrl (EuclideanSpace.single i 1)⟫_ℝ • e j)) =
          ∑ i : Fin K, fun s ↦
            (Real.exp (β j * (t - s)) * shiftControl τ γ s i) •
              (⟪e j, C_ctrl (EuclideanSpace.single i 1)⟫_ℝ • e j) := by
        funext s; simp only [Finset.sum_apply]
      rw [hfn]
      exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hi_smul j i
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum hj_int]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ hi_smul j i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_smul_const]
    congr 1
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun r ↦ Real.exp (β j * (τ + t - r)) * γ r i) τ (a := (0 : ℝ)) (b := t)
    rw [zero_add] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [shiftControl_apply]; congr 2; ring
  have hsum : Tendsto
      (fun n ↦ ∑ j ∈ Finset.range N, ∑ i : Fin K,
        (∫ r in τ..(t + τ), Real.exp (β j * (τ + t - r)) * Γ n r i) •
          (⟪e j, C_ctrl (EuclideanSpace.single i 1)⟫_ℝ • e j))
      atTop
      (𝓝 (∑ j ∈ Finset.range N, ∑ i : Fin K,
        (∫ r in τ..(t + τ), Real.exp (β j * (τ + t - r)) * ΓStar r i) •
          (⟪e j, C_ctrl (EuclideanSpace.single i 1)⟫_ℝ • e j))) := by
    refine tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun i _ ↦ ?_
    refine (tendsto_integral_mul_coord_of_weak_tendsto hΓ hΓStar hweak
      (left_mem_Icc.mpr (by linarith [ht.1, ht.2]))
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith [ht.1]) i
      (by fun_prop)).smul_const _
  rw [hdecomp ΓStar hΓStar]
  exact hsum.congr' (Eventually.of_forall fun n ↦ (hdecomp (Γ n) (hΓ n)).symm)

section GalerkinExistence

variable {d K : ℕ}

/-- **Weak-to-strong uniform continuity of the Galerkin solution map:** if `Γ n → Γ*` weakly
in `L²(τ, T; ℝ^K)` within `admissibleCoeffControls τ T C`, then the corresponding `N`-mode
Galerkin trajectories `z n` converge uniformly on `[τ, T]` to `z*`. -/
theorem tendsto_uniform_galerkin_of_weak_tendsto {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) {β : ℕ → ℝ} (hβ : Antitone β) (N : ℕ)
    {F : H → H} {L_F : ℝ≥0} (hLip : LipschitzWith L_F F)
    (C_ctrl : EuclideanSpace ℝ (Fin K) →L[ℝ] H)
    {τ T : ℝ} (hτT : τ ≤ T) {C : Fin K → ℝ} {y₀ : H}
    {Γ : ℕ → ℝ → EuclideanSpace ℝ (Fin K)} {ΓStar : ℝ → EuclideanSpace ℝ (Fin K)}
    (hΓ : ∀ n, Γ n ∈ admissibleCoeffControls τ T C)
    (hΓStar : ΓStar ∈ admissibleCoeffControls τ T C)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ ((hΓ n).1.toLp (Γ n))) atTop
      (𝓝 (toWeakSpace ℝ _ (hΓStar.1.toLp ΓStar))))
    {z : ℕ → ℝ → H} {zStar : ℝ → H}
    (hz : ∀ n, OptimalControl.IsGalerkinMildSolution e β N F C_ctrl (T - τ) y₀
      (shiftControl τ (Γ n)) (shiftControl τ (z n)))
    (hzStar : OptimalControl.IsGalerkinMildSolution e β N F C_ctrl (T - τ) y₀
      (shiftControl τ ΓStar) (shiftControl τ zStar)) :
    Tendsto (fun n ↦ ⨆ t : Icc τ T, ‖z n t.1 - zStar t.1‖) atTop (𝓝 0) := by
  let T' : ℝ := T - τ
  have hT' : 0 ≤ T' := sub_nonneg.mpr hτT
  have := isFiniteMeasure_restrict_Icc_gal 0 T'
  let M_C : ℝ := Real.sqrt (∑ j : Fin K, (C j) ^ 2)
  let M_Cu : ℝ := ‖C_ctrl‖ * M_C
  have hM_Cu : 0 ≤ M_Cu := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hCu_ae : ∀ n, ∀ᵐ s ∂volume.restrict (Icc 0 T'),
      ‖C_ctrl (shiftControl τ (Γ n) s)‖ ≤ M_Cu := fun n ↦ by
    have hsh := (shiftControl_mem_admissibleCoeffControls_iff.mp (hΓ n)).2
    filter_upwards [hsh] with s hs
    have hsq : ‖shiftControl τ (Γ n) s‖ ^ 2 ≤ ∑ j : Fin K, (C j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      exact pow_le_pow_left₀ (hs j).1 (hs j).2 2
    exact (C_ctrl.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) (norm_nonneg _))
  let M_T : ℝ := Real.exp (max (β 0) 0 * T')
  have hM_T : 0 ≤ M_T := Real.exp_nonneg _
  have hflow_le : ∀ r, 0 ≤ r → r ≤ T' → ‖OptimalControl.galerkinFlow e β N r‖ ≤ M_T :=
    fun r hr0 hrT ↦ (OptimalControl.norm_galerkinFlow_le e hβ N hr0).trans <|
      Real.exp_le_exp.mpr <| calc β 0 * r ≤ max (β 0) 0 * r :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hr0
        _ ≤ max (β 0) 0 * T' := mul_le_mul_of_nonneg_left hrT (le_max_right _ _)
  let zn : ℕ → ℝ → H := fun n ↦ shiftControl τ (z n)
  let znStar : ℝ → H := shiftControl τ zStar
  let C₀ : ℝ := M_T * ‖y₀‖ + M_T * T' * (‖F 0‖ + M_Cu)
  let R_N : ℝ := C₀ * Real.exp (M_T * (L_F : ℝ) * T')
  have hC₀ : 0 ≤ C₀ := by positivity
  have hR_N : 0 ≤ R_N := by positivity
  have hzn_bd : ∀ n, ∀ t ∈ Icc 0 T', ‖zn n t‖ ≤ R_N := fun n t ht ↦ by
    have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (u := fun s ↦ ‖zn n s‖) (k := fun _ ↦ M_T * (L_F : ℝ)) (C := C₀)
      (hz n).2.1.norm (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (.of_forall fun _ ↦ by positivity) (fun r hr ↦ ?_) t ht
    · refine hgron.trans (mul_le_mul_of_nonneg_left ?_ hC₀)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      exact Real.exp_le_exp.mpr
        (by rw [mul_comm t]; exact mul_le_mul_of_nonneg_left ht.2 (by positivity))
    · obtain ⟨hFt, hut, heqt⟩ := (hz n).2.2 r hr
      have h0 : ‖OptimalControl.galerkinFlow e β N r y₀‖ ≤ M_T * ‖y₀‖ :=
        ((OptimalControl.galerkinFlow e β N r).le_opNorm y₀).trans
          (mul_le_mul_of_nonneg_right (hflow_le r hr.1 hr.2) (norm_nonneg _))
      have hF_le : ‖∫ s in (0 : ℝ)..r, OptimalControl.galerkinFlow e β N (r - s) (F (zn n s))‖ ≤
          M_T * r * ‖F 0‖ + ∫ s in (0 : ℝ)..r, M_T * (L_F : ℝ) * ‖zn n s‖ := by
        have hF_dom : IntervalIntegrable (fun s ↦ M_T * ‖F 0‖ + M_T * (L_F : ℝ) * ‖zn n s‖)
            volume 0 r :=
          ((continuousOn_const.add (continuousOn_const.mul
            ((hz n).2.1.mono (Icc_subset_Icc_right hr.2)).norm))).intervalIntegrable_of_Icc hr.1
        refine (intervalIntegral.norm_integral_le_integral_norm hr.1).trans ?_
        have hmono : ∫ s in (0 : ℝ)..r, ‖OptimalControl.galerkinFlow e β N (r - s) (F (zn n s))‖ ≤
            ∫ s in (0 : ℝ)..r, (M_T * ‖F 0‖ + M_T * (L_F : ℝ) * ‖zn n s‖) := by
          refine intervalIntegral.integral_mono_on hr.1 hFt.norm hF_dom fun s hs ↦ ?_
          have hfl : ‖F (zn n s)‖ ≤ ‖F 0‖ + (L_F : ℝ) * ‖zn n s‖ := by
            have hlip0 : ‖F (zn n s) - F 0‖ ≤ (L_F : ℝ) * ‖zn n s - 0‖ := by
              simpa only [dist_eq_norm] using hLip.dist_le_mul (zn n s) 0
            rw [sub_zero] at hlip0
            calc ‖F (zn n s)‖ = ‖F 0 + (F (zn n s) - F 0)‖ := by congr 1; abel
              _ ≤ ‖F 0‖ + ‖F (zn n s) - F 0‖ := norm_add_le _ _
              _ ≤ ‖F 0‖ + (L_F : ℝ) * ‖zn n s‖ := add_le_add le_rfl hlip0
          calc ‖OptimalControl.galerkinFlow e β N (r - s) (F (zn n s))‖
              ≤ ‖OptimalControl.galerkinFlow e β N (r - s)‖ * ‖F (zn n s)‖ :=
                (OptimalControl.galerkinFlow e β N (r - s)).le_opNorm _
            _ ≤ M_T * (‖F 0‖ + (L_F : ℝ) * ‖zn n s‖) :=
                mul_le_mul (hflow_le (r - s) (sub_nonneg.mpr hs.2) (by linarith [hs.1, hr.2]))
                  hfl (norm_nonneg _) hM_T
            _ = M_T * ‖F 0‖ + M_T * (L_F : ℝ) * ‖zn n s‖ := by ring
        refine hmono.trans_eq ?_
        rw [intervalIntegral.integral_add intervalIntegrable_const
            ((((hz n).2.1.mono (Icc_subset_Icc_right hr.2)).norm.const_mul
              (M_T * (L_F : ℝ))).intervalIntegrable_of_Icc hr.1),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        ring
      have hu_le : ‖∫ s in (0 : ℝ)..r,
            OptimalControl.galerkinFlow e β N (r - s) (C_ctrl (shiftControl τ (Γ n) s))‖ ≤
          M_T * r * M_Cu := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := M_T * M_Cu) ?_).trans
          (by rw [sub_zero, abs_of_nonneg hr.1]; exact le_of_eq (by ring))
        have hae_sub := ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2)) (hCu_ae n)
        rw [uIoc_of_le hr.1]
        rw [ae_restrict_iff' measurableSet_Ioc] at hae_sub
        filter_upwards [hae_sub] with s hs_bd hs_mem
        have hfl := hflow_le (r - s) (sub_nonneg.mpr hs_mem.2) (by linarith [hs_mem.1, hr.2])
        calc ‖OptimalControl.galerkinFlow e β N (r - s) (C_ctrl (shiftControl τ (Γ n) s))‖
            ≤ ‖OptimalControl.galerkinFlow e β N (r - s)‖ *
                ‖C_ctrl (shiftControl τ (Γ n) s)‖ :=
              (OptimalControl.galerkinFlow e β N (r - s)).le_opNorm _
          _ ≤ M_T * M_Cu := mul_le_mul hfl (hs_bd hs_mem) (norm_nonneg _) hM_T
      have hrt : M_T * r * ‖F 0‖ + M_T * r * M_Cu ≤ M_T * T' * (‖F 0‖ + M_Cu) := by
        have h1 : M_T * r * (‖F 0‖ + M_Cu) ≤ M_T * T' * (‖F 0‖ + M_Cu) := by
          gcongr; exact hr.2
        linarith
      have hnorm_sum : ‖zn n r‖ ≤ ‖OptimalControl.galerkinFlow e β N r y₀‖ +
          ‖∫ s in (0 : ℝ)..r, OptimalControl.galerkinFlow e β N (r - s) (F (zn n s))‖ +
          ‖∫ s in (0 : ℝ)..r,
            OptimalControl.galerkinFlow e β N (r - s) (C_ctrl (shiftControl τ (Γ n) s))‖ := by
        dsimp only [zn]
        rw [heqt]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      dsimp only [C₀]
      linarith
  let M_F : ℝ := ‖F 0‖ + (L_F : ℝ) * R_N
  let K_eq : ℝ := ‖OptimalControl.galerkinGen e β N‖ * M_T * R_N + M_T * M_F + M_T * M_Cu
  have hM_F : 0 ≤ M_F := by positivity
  have hK_eq : 0 ≤ K_eq := by positivity
  have hzn_lip : ∀ n, ∀ s ∈ Icc 0 T', ∀ t ∈ Icc 0 T', ‖zn n t - zn n s‖ ≤ K_eq * |t - s| := by
    have hordered : ∀ n, ∀ s ∈ Icc 0 T', ∀ t ∈ Icc 0 T', s ≤ t →
        ‖zn n t - zn n s‖ ≤ K_eq * (t - s) := by
      intro n s hs t ht hst
      rw [isGalerkinMildSolution_sub_eq (hz n) hs ht hst]
      have h1 : ‖OptimalControl.galerkinFlow e β N (t - s) (zn n s) -
            OptimalControl.galerkinFlow e β N 0 (zn n s)‖ ≤
          ‖OptimalControl.galerkinGen e β N‖ * M_T * R_N * (t - s) := by
        let γ : ℝ → H := fun r ↦ OptimalControl.galerkinFlow e β N r (zn n s)
        have hder : ∀ r ∈ Icc 0 (t - s),
            HasDerivWithinAt γ (OptimalControl.galerkinGen e β N (γ r)) (Icc 0 (t - s)) r :=
          fun r _ ↦ (OptimalControl.hasDerivAt_galerkinFlow e β N r (zn n s)).hasDerivWithinAt
        have hbd : ∀ r ∈ Ico 0 (t - s),
            ‖OptimalControl.galerkinGen e β N (γ r)‖ ≤
              ‖OptimalControl.galerkinGen e β N‖ * M_T * R_N := by
          intro r hr
          have hrT : r ≤ T' := by linarith [hr.2, ht.2, hs.1]
          calc ‖OptimalControl.galerkinGen e β N (OptimalControl.galerkinFlow e β N r (zn n s))‖
              ≤ ‖OptimalControl.galerkinGen e β N‖ *
                  ‖OptimalControl.galerkinFlow e β N r (zn n s)‖ :=
                (OptimalControl.galerkinGen e β N).le_opNorm _
            _ ≤ ‖OptimalControl.galerkinGen e β N‖ *
                  (‖OptimalControl.galerkinFlow e β N r‖ * ‖zn n s‖) :=
                mul_le_mul_of_nonneg_left ((OptimalControl.galerkinFlow e β N r).le_opNorm _)
                  (norm_nonneg _)
            _ ≤ ‖OptimalControl.galerkinGen e β N‖ * (M_T * R_N) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (hflow_le r hr.1 hrT) (hzn_bd n s hs) (norm_nonneg _) hM_T)
                  (norm_nonneg _)
            _ = ‖OptimalControl.galerkinGen e β N‖ * M_T * R_N := by ring
        simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment' hder hbd (t - s)
          (right_mem_Icc.mpr (sub_nonneg.mpr hst))
      have h2 : ‖∫ r in s..t, OptimalControl.galerkinFlow e β N (t - r) (F (zn n r))‖ ≤
          M_T * M_F * (t - s) := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_T * M_F)
          fun r hr ↦ ?_).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hst)])
        rw [uIoc_of_le hst] at hr
        have hrT' : r ∈ Icc 0 T' := ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
        have hfl : ‖F (zn n r)‖ ≤ M_F := by
          have hlip0 : ‖F (zn n r) - F 0‖ ≤ (L_F : ℝ) * ‖zn n r - 0‖ := by
            simpa only [dist_eq_norm] using hLip.dist_le_mul (zn n r) 0
          rw [sub_zero] at hlip0
          calc ‖F (zn n r)‖ = ‖F 0 + (F (zn n r) - F 0)‖ := by congr 1; abel
            _ ≤ ‖F 0‖ + ‖F (zn n r) - F 0‖ := norm_add_le _ _
            _ ≤ ‖F 0‖ + (L_F : ℝ) * R_N :=
                add_le_add le_rfl (hlip0.trans (mul_le_mul_of_nonneg_left (hzn_bd n r hrT')
                  L_F.coe_nonneg))
        calc ‖OptimalControl.galerkinFlow e β N (t - r) (F (zn n r))‖
            ≤ ‖OptimalControl.galerkinFlow e β N (t - r)‖ * ‖F (zn n r)‖ :=
              (OptimalControl.galerkinFlow e β N (t - r)).le_opNorm _
          _ ≤ M_T * M_F := mul_le_mul
              (hflow_le (t - r) (sub_nonneg.mpr hr.2) (by linarith [hs.1, hr.1, ht.2]))
              hfl (norm_nonneg _) hM_T
      have h3 : ‖∫ r in s..t,
            OptimalControl.galerkinFlow e β N (t - r) (C_ctrl (shiftControl τ (Γ n) r))‖ ≤
          M_T * M_Cu * (t - s) := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := M_T * M_Cu) ?_).trans
          (by rw [abs_of_nonneg (sub_nonneg.mpr hst)])
        have hae_sub := ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)) (hCu_ae n)
        rw [uIoc_of_le hst]
        rw [ae_restrict_iff' measurableSet_Ioc] at hae_sub
        filter_upwards [hae_sub] with r hr_bd hr_mem
        calc ‖OptimalControl.galerkinFlow e β N (t - r) (C_ctrl (shiftControl τ (Γ n) r))‖
            ≤ ‖OptimalControl.galerkinFlow e β N (t - r)‖ *
                ‖C_ctrl (shiftControl τ (Γ n) r)‖ :=
              (OptimalControl.galerkinFlow e β N (t - r)).le_opNorm _
          _ ≤ M_T * M_Cu := mul_le_mul
              (hflow_le (t - r) (sub_nonneg.mpr hr_mem.2) (by linarith [hs.1, hr_mem.1, ht.2]))
              (hr_bd hr_mem) (norm_nonneg _) hM_T
      have htri : ‖(OptimalControl.galerkinFlow e β N (t - s) (zn n s) -
              OptimalControl.galerkinFlow e β N 0 (zn n s)) +
            (∫ r in s..t, OptimalControl.galerkinFlow e β N (t - r) (F (zn n r))) +
            ∫ r in s..t,
              OptimalControl.galerkinFlow e β N (t - r) (C_ctrl (shiftControl τ (Γ n) r))‖ ≤
          ‖OptimalControl.galerkinFlow e β N (t - s) (zn n s) -
              OptimalControl.galerkinFlow e β N 0 (zn n s)‖ +
            ‖∫ r in s..t, OptimalControl.galerkinFlow e β N (t - r) (F (zn n r))‖ +
            ‖∫ r in s..t,
              OptimalControl.galerkinFlow e β N (t - r) (C_ctrl (shiftControl τ (Γ n) r))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      refine htri.trans (by dsimp only [K_eq]; nlinarith)
    intro n s hs t ht
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hordered n s hs t ht hst
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hordered n t ht s hs hts
  have : CompactSpace (Icc 0 T') := isCompact_iff_compactSpace.mp isCompact_Icc
  let g : ℕ → BoundedContinuousFunction (Icc 0 T') H := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ zn n t.1, (hz n).2.1.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  let gStar : BoundedContinuousFunction (Icc 0 T') H :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ znStar t.1, hzStar.2.1.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  let S_comp : Set H :=
    Subtype.val '' Metric.closedBall (0 : OptimalControl.galerkinSubspace e N) R_N
  have : FiniteDimensional ℝ (OptimalControl.galerkinSubspace e N) :=
    OptimalControl.finiteDimensional_galerkinSubspace e N
  have hS_comp : IsCompact S_comp :=
    (isCompact_closedBall (0 : OptimalControl.galerkinSubspace e N) R_N).image
      continuous_subtype_val
  have hg_in_S : ∀ f : BoundedContinuousFunction (Icc 0 T') H, ∀ t : Icc 0 T',
      f ∈ Set.range g → f t ∈ S_comp := by
    rintro f t ⟨n, rfl⟩
    exact ⟨⟨zn n t.1, mem_galerkinSubspace_of_isGalerkinMildSolution e β N (hz n) t.2⟩,
      by simp only [Metric.mem_closedBall, dist_zero_right]; exact hzn_bd n t.1 t.2, rfl⟩
  have hg_equi : Equicontinuous ((↑) : Set.range g → Icc 0 T' → H) := by
    have hω : Tendsto (fun r : ℝ ↦ K_eq * r) (𝓝 0) (𝓝 0) := by
      have h : Continuous (fun r : ℝ ↦ K_eq * r) := by fun_prop
      simpa only [mul_zero] using h.tendsto 0
    refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ K_eq * r) hω
      ((↑) : Set.range g → Icc 0 T' → H) fun t₁ t₂ f ↦ ?_
    obtain ⟨n, hn⟩ := f.2
    rw [← hn]
    change dist (zn n t₁.1) (zn n t₂.1) ≤ K_eq * dist t₁ t₂
    rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
    exact hzn_lip n t₂.1 t₂.2 t₁.1 t₁.2
  have hA_comp : IsCompact (closure (Set.range g)) :=
    BoundedContinuousFunction.arzela_ascoli S_comp hS_comp (Set.range g) hg_in_S hg_equi
  have hsubseq : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun k ↦ g (φ (ψ k))) atTop (𝓝 gStar) := by
    intro φ hφ
    obtain ⟨w_lim, _, ψ, hψ_mono, hw_lim⟩ :=
      hA_comp.tendsto_subseq (fun k ↦ subset_closure ⟨φ k, rfl⟩)
    let y_lim : ℝ → H := fun s ↦ if hs : s ∈ Icc 0 T' then w_lim ⟨s, hs⟩ else 0
    have hy_cont : ContinuousOn y_lim (Icc 0 T') := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hres : (Icc 0 T').domRestrict y_lim = fun t : Icc 0 T' ↦ w_lim t := by
        funext t
        dsimp only [Set.domRestrict_apply, y_lim]
        split_ifs with h
        · rfl
        · exact absurd t.2 h
      rw [hres]
      exact w_lim.continuous
    have hy_mild : OptimalControl.IsGalerkinMildSolution e β N F C_ctrl T' y₀
        (shiftControl τ ΓStar) y_lim := by
      refine ⟨hT', hy_cont, fun t ht ↦ ?_⟩
      have hF_cont_t : ContinuousOn
          (fun s ↦ OptimalControl.galerkinFlow e β N (t - s) (F (y_lim s))) (Icc 0 t) := by
        have hflow_fun : (fun s ↦ OptimalControl.galerkinFlow e β N (t - s) (F (y_lim s))) =
            fun s ↦ ∑ j ∈ Finset.range N,
              (Real.exp (β j * (t - s)) * ⟪e j, F (y_lim s)⟫_ℝ) • e j := by
          funext s; exact OptimalControl.galerkinFlow_apply e β N (t - s) (F (y_lim s))
        rw [hflow_fun]
        refine continuousOn_finsetSum (Finset.range N) fun j _ ↦ ?_
        have h1 : ContinuousOn (fun s ↦ Real.exp (β j * (t - s))) (Icc 0 t) := by fun_prop
        have h2 : ContinuousOn (fun s ↦ ⟪e j, F (y_lim s)⟫_ℝ) (Icc 0 t) :=
          (innerSL ℝ (e j)).continuous.comp_continuousOn
            (hLip.continuous.comp_continuousOn (hy_cont.mono (Icc_subset_Icc_right ht.2)))
        exact (h1.mul h2).smul continuousOn_const
      have hF_int_t : IntervalIntegrable
          (fun s ↦ OptimalControl.galerkinFlow e β N (t - s) (F (y_lim s))) volume 0 t :=
        hF_cont_t.intervalIntegrable_of_Icc ht.1
      have hu_int_t : IntervalIntegrable
          (fun s ↦ OptimalControl.galerkinFlow e β N (t - s) (C_ctrl (shiftControl τ ΓStar s)))
          volume 0 t := by
        have hΓ_sh : MemLp (shiftControl τ ΓStar) 2 (volume.restrict (Icc 0 T')) :=
          (shiftControl_mem_admissibleCoeffControls_iff.mp hΓStar).1
        have hC_int : IntegrableOn (fun s ↦ C_ctrl (shiftControl τ ΓStar s)) (Icc 0 T') volume :=
          C_ctrl.integrable_comp (hΓ_sh.integrable one_le_two)
        have hflow_fun : (fun s ↦ OptimalControl.galerkinFlow e β N (t - s)
              (C_ctrl (shiftControl τ ΓStar s))) =
            ∑ j ∈ Finset.range N, fun s ↦
              (Real.exp (β j * (t - s)) * ⟪e j, C_ctrl (shiftControl τ ΓStar s)⟫_ℝ) • e j := by
          funext s
          rw [Finset.sum_apply, OptimalControl.galerkinFlow_apply]
        rw [hflow_fun]
        exact IntervalIntegrable.sum (Finset.range N) fun j _ ↦ by
          have hj_int : IntervalIntegrable (fun s ↦ ⟪e j, C_ctrl (shiftControl τ ΓStar s)⟫_ℝ)
              volume 0 t :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              (((innerSL ℝ (e j)).integrable_comp hC_int).mono_measure
                (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl))
          have hcont_e : ContinuousOn (fun s ↦ Real.exp (β j * (t - s))) (Set.uIcc 0 t) := by
            fun_prop
          exact (hj_int.continuousOn_mul hcont_e).smul_continuousOn continuousOn_const
      refine ⟨hF_int_t, hu_int_t, ?_⟩
      let nk := fun k ↦ φ (ψ k)
      have hlim_lhs : Tendsto (fun k ↦ zn (nk k) t) atTop (𝓝 (y_lim t)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [(Metric.tendsto_nhds.mp hw_lim) ε hε] with k hk
        have hcoe : dist ((g (nk k)) (⟨t, ht⟩ : Icc 0 T')) (w_lim (⟨t, ht⟩ : Icc 0 T')) ≤
            dist (g (nk k)) w_lim :=
          BoundedContinuousFunction.dist_coe_le_dist (⟨t, ht⟩ : Icc 0 T')
        simpa only [g, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
          y_lim, ht, ↓reduceDIte] using hcoe.trans_lt hk
      have hlim_F : Tendsto
          (fun k ↦ ∫ s in (0 : ℝ)..t, OptimalControl.galerkinFlow e β N (t - s) (F (zn (nk k) s)))
          atTop
          (𝓝 (∫ s in (0 : ℝ)..t, OptimalControl.galerkinFlow e β N (t - s) (F (y_lim s)))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hw_dist : Tendsto (fun k ↦ dist (g (nk k)) w_lim) atTop (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.mp hw_lim
        have hdist_zero : Tendsto (fun k ↦ (M_T * (L_F : ℝ) * t) * dist (g (nk k)) w_lim)
            atTop (𝓝 0) := by
          simpa only [mul_zero] using hw_dist.const_mul (M_T * (L_F : ℝ) * t)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdist_zero
        obtain ⟨hF_nk, _, _⟩ := (hz (nk k)).2.2 t ht
        rw [← intervalIntegral.integral_sub hF_nk hF_int_t]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_T * (L_F : ℝ) *
            dist (g (nk k)) w_lim) fun s hs ↦ ?_).trans
          (by rw [sub_zero, abs_of_nonneg ht.1]; exact le_of_eq (by ring))
        rw [uIoc_of_le ht.1] at hs
        have hs_Icc : s ∈ Icc 0 T' := ⟨hs.1.le, hs.2.trans ht.2⟩
        rw [← map_sub]
        have hfl := hflow_le (t - s) (sub_nonneg.mpr hs.2) (by linarith [hs.1, ht.2])
        have hlip_s : ‖F (zn (nk k) s) - F (y_lim s)‖ ≤
            (L_F : ℝ) * dist (g (nk k)) w_lim := by
          have h1 : ‖F (zn (nk k) s) - F (y_lim s)‖ ≤ (L_F : ℝ) * ‖zn (nk k) s - y_lim s‖ := by
            simpa only [dist_eq_norm] using hLip.dist_le_mul (zn (nk k) s) (y_lim s)
          have h2 : ‖zn (nk k) s - y_lim s‖ ≤ dist (g (nk k)) w_lim := by
            have hcoe : dist ((g (nk k)) (⟨s, hs_Icc⟩ : Icc 0 T'))
                  (w_lim (⟨s, hs_Icc⟩ : Icc 0 T')) ≤ dist (g (nk k)) w_lim :=
              BoundedContinuousFunction.dist_coe_le_dist (⟨s, hs_Icc⟩ : Icc 0 T')
            simpa only [dist_eq_norm, g, BoundedContinuousFunction.mkOfCompact_apply,
              ContinuousMap.coe_mk, y_lim, hs_Icc, ↓reduceDIte] using hcoe
          exact h1.trans (mul_le_mul_of_nonneg_left h2 L_F.coe_nonneg)
        calc ‖OptimalControl.galerkinFlow e β N (t - s) (F (zn (nk k) s) - F (y_lim s))‖
            ≤ ‖OptimalControl.galerkinFlow e β N (t - s)‖ * ‖F (zn (nk k) s) - F (y_lim s)‖ :=
              (OptimalControl.galerkinFlow e β N (t - s)).le_opNorm _
          _ ≤ M_T * ((L_F : ℝ) * dist (g (nk k)) w_lim) :=
              mul_le_mul hfl hlip_s (norm_nonneg _) hM_T
          _ = M_T * (L_F : ℝ) * dist (g (nk k)) w_lim := by ring
      have hlim_u : Tendsto
          (fun k ↦ ∫ s in (0 : ℝ)..t,
            OptimalControl.galerkinFlow e β N (t - s) (C_ctrl (shiftControl τ (Γ (nk k)) s)))
          atTop
          (𝓝 (∫ s in (0 : ℝ)..t,
            OptimalControl.galerkinFlow e β N (t - s) (C_ctrl (shiftControl τ ΓStar s)))) :=
        intervalIntegral_galerkinFlow_ctrl_tendsto e β N C_ctrl (fun k ↦ (hΓ (nk k)).1)
          hΓStar.1 (hweak.comp (hφ.comp hψ_mono).tendsto_atTop) ht
      have hlim_rhs : Tendsto (fun k ↦ zn (nk k) t) atTop
          (𝓝 (OptimalControl.galerkinFlow e β N t y₀ +
            (∫ s in (0 : ℝ)..t, OptimalControl.galerkinFlow e β N (t - s) (F (y_lim s))) +
            ∫ s in (0 : ℝ)..t,
              OptimalControl.galerkinFlow e β N (t - s) (C_ctrl (shiftControl τ ΓStar s)))) := by
        have hrhs :=
          (((tendsto_const_nhds (x := OptimalControl.galerkinFlow e β N t y₀)).add hlim_F).add
            hlim_u)
        refine hrhs.congr fun k ↦ ((hz (nk k)).2.2 t ht).2.2.symm
      exact tendsto_nhds_unique hlim_lhs hlim_rhs
    have heq_star := eqOn_isGalerkinMildSolution_of_lipschitz e hβ N hLip hy_mild hzStar
    have hw_eq : w_lim = gStar := by
      ext s
      have hs := heq_star s.2
      simpa only [y_lim, s.2, ↓reduceDIte, gStar, BoundedContinuousFunction.mkOfCompact_apply,
        ContinuousMap.coe_mk] using hs
    rw [hw_eq] at hw_lim
    exact ⟨ψ, hψ_mono, hw_lim⟩
  have hg_tend : Tendsto g atTop (𝓝 gStar) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨η, hη, hfreq⟩ := hnot
    have hex_next : ∀ m : ℕ, ∃ n, m < n ∧ η ≤ dist (g n) gStar := fun m ↦ by
      obtain ⟨n, hn1, hn2⟩ := hfreq (m + 1)
      exact ⟨n, Nat.lt_of_succ_le hn1, hn2⟩
    let step : ℕ → ℕ := fun m ↦ (hex_next m).choose
    have hstep_gt : ∀ m, m < step m := fun m ↦ (hex_next m).choose_spec.1
    have hstep_dist : ∀ m, η ≤ dist (g (step m)) gStar := fun m ↦ (hex_next m).choose_spec.2
    let φ : ℕ → ℕ := Nat.rec (step 0) (fun _ prev ↦ step prev)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hstep_gt (φ k)
    have hφ_dist : ∀ k, η ≤ dist (g (φ k)) gStar := fun k ↦ by
      induction k with
      | zero => exact hstep_dist 0
      | succ k _ => exact hstep_dist (φ k)
    obtain ⟨ψ, _, hψ_tend⟩ := hsubseq φ hφ_mono
    obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp hψ_tend) η hη
    linarith [hφ_dist (ψ k₀), hk₀ k₀ le_rfl]
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp hg_tend) η hη
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hsup_nn : 0 ≤ ⨆ t : Icc τ T, ‖z n t.1 - zStar t.1‖ :=
    Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hsup_le : (⨆ t : Icc τ T, ‖z n t.1 - zStar t.1‖) ≤ dist (g n) gStar := by
    refine Real.iSup_le (fun t ↦ ?_) dist_nonneg
    have hs : t.1 - τ ∈ Icc 0 T' := ⟨sub_nonneg.mpr t.2.1, sub_le_sub_right t.2.2 τ⟩
    have hcoe : dist ((g n) (⟨t.1 - τ, hs⟩ : Icc 0 T')) (gStar (⟨t.1 - τ, hs⟩ : Icc 0 T')) ≤
        dist (g n) gStar :=
      BoundedContinuousFunction.dist_coe_le_dist (⟨t.1 - τ, hs⟩ : Icc 0 T')
    simpa only [dist_eq_norm, g, gStar, zn, znStar, shiftControl_apply, sub_add_cancel,
      BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using hcoe
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  exact hsup_le.trans_lt (hn₀ n hn)

/-- Exact Pythagorean identity relating the full-target Galerkin cost and the projected-target
Galerkin cost (`kpphCost_eq_proj_add_perp`). -/
theorem kpphCost_eq_kpphCost_galerkinProj_add {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (N : ℕ) {τ T : ℝ} (hτT : τ ≤ T) (κ : ℝ)
    (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {yN u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hmem : ∀ t ∈ Icc τ T, yN t ∈ OptimalControl.galerkinSubspace e N)
    (hcont : ContinuousOn yN (Icc τ T)) :
    kpphCost τ T κ pTarget yN u =
      kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) yN u +
        ((T - τ) / 2) * ‖OptimalControl.galerkinProjPerp e N pTarget‖ ^ 2 :=
  kpphCost_eq_proj_add_perp e N hτT κ pTarget hmem hcont

/-- **Existence of an `N`-mode Galerkin optimal control** (eq. (3.12)):
for any `τ ≤ T`, `κ ≥ 0`, nonnegative box bounds `C j ≥ 0`, and Lipschitz nonlinearity `F`,
there exists `uNStar ∈ U_ad` minimizing both Section 3.1's projected Galerkin cost
(`target = Π_N pTarget`) and Appendix A's unprojected Galerkin cost (`target = pTarget`). -/
theorem exists_optimalControl_galerkin {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))} {hmeas : ∀ j, MeasurableSet (Λ j)}
    {hfin : ∀ j, volume (Λ j) ≠ ⊤} (hsub : ∀ j, Λ j ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hpos : ∀ j, 0 < volume.real (Λ j)) (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {β : ℕ → ℝ} (hβ : Antitone β) (N : ℕ)
    {F : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {L_F : ℝ≥0} (hLip : LipschitzWith L_F F)
    {τ T κ : ℝ} (hτT : τ ≤ T) (hκ : 0 ≤ κ) {C : Fin K → ℝ} (hC : ∀ j, 0 ≤ C j)
    (y₀ pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (yN_sol : (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hyN_mild : ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C,
      OptimalControl.IsGalerkinMildSolution e β N F (ContinuousLinearMap.id ℝ _) (T - τ) y₀
        (shiftControl τ u) (shiftControl τ (yN_sol u))) :
    let U_ad := admissibleControls Ω Λ hmeas hfin τ T C
    ∃ uNStar ∈ U_ad,
      (∀ v ∈ U_ad,
        kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) (yN_sol uNStar) uNStar ≤
          kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) (yN_sol v) v) ∧
      (∀ v ∈ U_ad,
        kpphCost τ T κ pTarget (yN_sol uNStar) uNStar ≤ kpphCost τ T κ pTarget (yN_sol v) v) := by
  intro U_ad
  let H := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  let synthCLM : EuclideanSpace ℝ (Fin K) →L[ℝ] H :=
    (controlSynthesisMap Ω Λ hmeas hfin).comp
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin K ↦ ℝ).toContinuousLinearMap
  have hcont : ∀ u ∈ U_ad, ContinuousOn (yN_sol u) (Icc τ T) := fun u hu ↦ by
    have hsh : ContinuousOn (shiftControl τ (yN_sol u)) (Icc 0 (T - τ)) := (hyN_mild u hu).2.1
    have hcomp : ContinuousOn (fun t ↦ shiftControl τ (yN_sol u) (t - τ)) (Icc τ T) :=
      hsh.comp (continuousOn_id.sub continuousOn_const) fun t ht ↦
        ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 τ⟩
    exact hcomp.congr fun t _ ↦ by simp [shiftControl_apply]
  have hcongr : ∀ {u₁ u₂}, u₁ ∈ U_ad → u₂ ∈ U_ad →
      u₁ =ᵐ[volume.restrict (Icc τ T)] u₂ → EqOn (yN_sol u₁) (yN_sol u₂) (Icc τ T) := by
    intro u₁ u₂ hu₁ hu₂ hae t ht
    have hm1 := isGalerkinMildSolution_congr_control_ae (shiftControl_ae_eq hae) (hyN_mild u₁ hu₁)
    have heq := eqOn_isGalerkinMildSolution_of_lipschitz e hβ N hLip hm1 (hyN_mild u₂ hu₂)
    have ht' : t - τ ∈ Icc 0 (T - τ) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 τ⟩
    simpa only [shiftControl_apply, sub_add_cancel] using heq ht'
  have hweak_to_strong : ∀ (Γ : ℕ → ℝ → EuclideanSpace ℝ (Fin K))
      (ΓStar : ℝ → EuclideanSpace ℝ (Fin K)) (hΓ : ∀ n, Γ n ∈ admissibleCoeffControls τ T C)
      (hΓStar : ΓStar ∈ admissibleCoeffControls τ T C),
      Tendsto (fun n ↦ toWeakSpace ℝ _ ((hΓ n).1.toLp (Γ n))) atTop
        (𝓝 (toWeakSpace ℝ _ (hΓStar.1.toLp ΓStar))) →
      Tendsto (fun n ↦
        ⨆ t : Icc τ T,
          ‖yN_sol (fun s ↦ controlSynthesisMap Ω Λ hmeas hfin (WithLp.ofLp (Γ n s))) t.1 -
            yN_sol (fun s ↦ controlSynthesisMap Ω Λ hmeas hfin (WithLp.ofLp (ΓStar s))) t.1‖)
        atTop (𝓝 0) := by
    intro Γ ΓStar hΓ hΓStar hweak
    exact tendsto_uniform_galerkin_of_weak_tendsto e hβ N hLip synthCLM hτT hΓ hΓStar hweak
      (fun n ↦ hyN_mild _ (controlSynthesisMap_comp_mem_admissibleControls hmeas hfin (hΓ n)))
      (hyN_mild _ (controlSynthesisMap_comp_mem_admissibleControls hmeas hfin hΓStar))
  obtain ⟨ΓStar, _, huStar, hopt_full⟩ := exists_min_kpphCost_of_weak_to_strong hsub hpos hdisj
    hτT hκ hC pTarget yN_sol hcont hcongr hweak_to_strong
  have hmem : ∀ u ∈ U_ad, ∀ t ∈ Icc τ T, yN_sol u t ∈ OptimalControl.galerkinSubspace e N := by
    intro u hu t ht
    have hm := mem_galerkinSubspace_of_isGalerkinMildSolution e β N (hyN_mild u hu)
      ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 τ⟩
    simpa only [shiftControl_apply, sub_add_cancel] using hm
  have hopt_proj := (isMinOn_kpphCost_proj_iff e N hτT κ pTarget hmem hcont huStar).mpr hopt_full
  exact ⟨_, huStar, hopt_proj, hopt_full⟩

end GalerkinExistence

end Papers.arxiv_2007_11785
