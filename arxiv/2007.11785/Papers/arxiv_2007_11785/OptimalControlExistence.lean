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

public import Papers.arxiv_2007_11785.GalerkinExistence

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Existence of Optimal Controls for the Controlled KPPH Equation

Establishes weak-to-strong uniform continuity of the controlled KPPH mild solution map and proves
the existence of an optimal control-state pair for the infinite-dimensional KPPH optimal control
problem (Remark 2.1 in `arXiv:2007.11785v1`), together with optimal `N`-mode
Galerkin controls (eq. (3.12)), completely under standard Lean axioms.

Building on weak sequential compactness (`OptimalControlCompactness.lean`) and weak-to-strong
uniform continuity of the `N`-mode Galerkin trajectories (`GalerkinExistence.lean`):

- Proves a.e.-control congruence `isAbstractMildSolution_congr_control_ae`.
- Combines uniform-in-control `N → ∞` Galerkin convergence (`thm_cve_KPP_uniform_state_conv`)
  with fixed-`N` weak-to-strong continuity (`tendsto_uniform_galerkin_of_weak_tendsto`) by a
  `3ε`-argument to establish `tendsto_uniform_kpphMild_of_weak_tendsto`.
- Deduces existence of optimal controls for any KPPH mild solution map
  (`exists_optimalControl_kpph_of_solutionMap`) and instantiates the full PDE + Galerkin existence
  package (`exists_optimalControl_kpph`, Remark 2.1).

## Main declarations

- `isAbstractMildSolution_congr_control_ae`
- `tendsto_uniform_kpphMild_of_weak_tendsto`
- `exists_optimalControl_kpph_of_solutionMap`
- `exists_optimalControl_kpph`

## Source correspondence

`arXiv:2007.11785v1` (`KPP_optimal_control_arXiv.tex`):

- Remark 2.1 ( lines 451–457): `exists_optimalControl_kpph`,
  `exists_optimalControl_kpph_of_solutionMap`.
- eq. (3.12) (Section 3.1, lines 574–577): `exists_optimalControl_kpph`.

-/

public section

noncomputable section

namespace Papers.arxiv_2007_11785

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.Semigroups
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### KPPH Weak-to-Strong Continuity and Remark 2.1 -/

section KPPHExistence

variable {d K : ℕ}

/-- Almost-everywhere equality of controls on `[0, T']` preserves `IsAbstractMildSolution`. -/
theorem isAbstractMildSolution_congr_control_ae {H V : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {S : StronglyContinuousSemigroup H} {F : H → H} {C : V → H}
    {T' : ℝ} {y₀ : H} {u₁ u₂ : ℝ → V} {y : ℝ → H}
    (hu : u₁ =ᵐ[volume.restrict (Icc 0 T')] u₂)
    (hy : OptimalControl.IsAbstractMildSolution S F C T' y₀ u₁ y) :
    OptimalControl.IsAbstractMildSolution S F C T' y₀ u₂ y := by
  refine ⟨hy.1, hy.2.1, fun t ht ↦ ?_⟩
  obtain ⟨hF, hu1, heq⟩ := hy.2.2 t ht
  have hu_t : u₁ =ᵐ[volume.restrict (Icc 0 t)] u₂ :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hu
  have hS_ae : (fun s ↦ S.realOperator (t - s) (C (u₁ s)))
      =ᵐ[volume.restrict (Icc 0 t)]
      fun s ↦ S.realOperator (t - s) (C (u₂ s)) :=
    hu_t.mono fun _ h ↦ by dsimp only; rw [h]
  refine ⟨hF, intervalIntegrable_congr_ae_of_le ht.1 hu1 hS_ae, ?_⟩
  rw [heq]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hIoc := (ae_restrict_iff' measurableSet_Ioc).mp
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hS_ae)
  simpa only [uIoc_of_le ht.1] using hIoc

/-- **Weak-to-strong uniform continuity of the controlled KPPH mild solution map:** if `Γ n → Γ*`
weakly in `L²(τ, T; ℝ^K)` within `admissibleCoeffControls τ T C`, then the exact KPPH mild
trajectories `y_sol (synth (Γ n))` converge uniformly on `[τ, T]` in `L²(Ω)` to
`y_sol (synth Γ*)`. -/
theorem tendsto_uniform_kpphMild_of_weak_tendsto {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {τ T M νMax δ R : ℝ} (hτT : τ ≤ T) (hM : 0 ≤ M) (hνMax : 0 ≤ νMax) (hR : 0 ≤ R)
    {ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ} {Kρ : ℝ≥0}
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hν_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ν x‖ ≤ νMax)
    (hρ_lip : LipschitzWith Kρ ρ) (hρ0 : ρ 0 = 0)
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ j, MeasurableSet (Λ j)) (hsub : ∀ j, Λ j ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ j, volume (Λ j) ≠ ⊤) (hpos : ∀ j, 0 < volume.real (Λ j))
    (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    {C : Fin K → ℝ}
    (S_L : StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {β : ℕ → ℝ} (hβ_anti : Antitone β) (hβ_lim : Tendsto β atTop atBot)
    (heig : ∀ k, ∃ hk : e k ∈ S_L.domain,
      S_L.generator ⟨e k, by rw [S_L.generator_domain]; exact hk⟩ = β k • e k)
    {y₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {y_sol : (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {yN_sol : ℕ → (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hy_mild : ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C,
      OptimalControl.IsAbstractMildSolution S_L
        (kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM)
        (ContinuousLinearMap.id ℝ _) (T - τ) y₀ (shiftControl τ u) (shiftControl τ (y_sol u)))
    (hyN_mild : ∀ N, ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C,
      OptimalControl.IsGalerkinMildSolution e β N
        (kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM)
        (ContinuousLinearMap.id ℝ _) (T - τ) y₀ (shiftControl τ u) (shiftControl τ (yN_sol N u)))
    (hyR : ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C, ∀ t ∈ Icc τ T, ‖y_sol u t‖ ≤ R)
    (hyNR : ∀ N, ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C, ∀ t ∈ Icc τ T,
      ‖yN_sol N u t‖ ≤ R)
    {Γ : ℕ → ℝ → EuclideanSpace ℝ (Fin K)} {ΓStar : ℝ → EuclideanSpace ℝ (Fin K)}
    (hΓ : ∀ n, Γ n ∈ admissibleCoeffControls τ T C)
    (hΓStar : ΓStar ∈ admissibleCoeffControls τ T C)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ ((hΓ n).1.toLp (Γ n))) atTop
      (𝓝 (toWeakSpace ℝ _ (hΓStar.1.toLp ΓStar)))) :
    Tendsto (fun n ↦
        ⨆ t : Icc τ T,
          ‖y_sol (fun s ↦ controlSynthesisMap Ω Λ hmeas hfin (WithLp.ofLp (Γ n s))) t.1 -
            y_sol (fun s ↦ controlSynthesisMap Ω Λ hmeas hfin (WithLp.ofLp (ΓStar s))) t.1‖)
      atTop (𝓝 0) := by
  let H := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  let synthCLM : EuclideanSpace ℝ (Fin K) →L[ℝ] H :=
    (controlSynthesisMap Ω Λ hmeas hfin).comp
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin K ↦ ℝ).toContinuousLinearMap
  let u_seq : ℕ → ℝ → H := fun n s ↦ synthCLM (Γ n s)
  let uStar : ℝ → H := fun s ↦ synthCLM (ΓStar s)
  have hu_mem : ∀ n, u_seq n ∈ admissibleControls Ω Λ hmeas hfin τ T C := fun n ↦
    controlSynthesisMap_comp_mem_admissibleControls hmeas hfin (hΓ n)
  have huStar_mem : uStar ∈ admissibleControls Ω Λ hmeas hfin τ T C :=
    controlSynthesisMap_comp_mem_admissibleControls hmeas hfin hΓStar
  have hunif_N := (thm_cve_KPP_uniform_state_conv hτT hM hνMax hR hν_meas hν_bound hρ_lip hρ0
    hmeas hsub hfin hpos hdisj S_L e hβ_anti hβ_lim heig hy_mild hyN_mild hyR hyNR).1
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N₀, hN₀⟩ := hunif_N (η / 4) (by positivity)
  have hgal_conv := tendsto_uniform_galerkin_of_weak_tendsto e hβ_anti N₀
    (lipschitzWith_kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM) synthCLM hτT
    hΓ hΓStar hweak (fun n ↦ hyN_mild N₀ (u_seq n) (hu_mem n)) (hyN_mild N₀ uStar huStar_mem)
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp hgal_conv) (η / 4) (by positivity)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hgal_n : (⨆ t : Icc τ T, ‖yN_sol N₀ (u_seq n) t.1 - yN_sol N₀ uStar t.1‖) < η / 4 := by
    have hdist := hn₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)] at hdist
    exact hdist
  have hbdd_gal : BddAbove (range fun t : Icc τ T ↦
      ‖yN_sol N₀ (u_seq n) t.1 - yN_sol N₀ uStar t.1‖) := by
    have : CompactSpace (Icc τ T) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hcont : Continuous fun t : Icc τ T ↦
        ‖yN_sol N₀ (u_seq n) t.1 - yN_sol N₀ uStar t.1‖ := by
      have hc1 : ContinuousOn (yN_sol N₀ (u_seq n)) (Icc τ T) := by
        have hcomp : ContinuousOn (fun t ↦ shiftControl τ (yN_sol N₀ (u_seq n)) (t - τ))
            (Icc τ T) :=
          (hyN_mild N₀ (u_seq n) (hu_mem n)).2.1.comp (continuousOn_id.sub continuousOn_const)
            fun t ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 τ⟩
        exact hcomp.congr fun t _ ↦ by simp [shiftControl_apply]
      have hc2 : ContinuousOn (yN_sol N₀ uStar) (Icc τ T) := by
        have hcomp : ContinuousOn (fun t ↦ shiftControl τ (yN_sol N₀ uStar) (t - τ)) (Icc τ T) :=
          (hyN_mild N₀ uStar huStar_mem).2.1.comp (continuousOn_id.sub continuousOn_const)
            fun t ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 τ⟩
        exact hcomp.congr fun t _ ↦ by simp [shiftControl_apply]
      exact ((hc1.sub hc2).norm).comp_continuous continuous_subtype_val fun t ↦ t.2
    exact (isCompact_range hcont).bddAbove
  have hsup_le : (⨆ t : Icc τ T, ‖y_sol (u_seq n) t.1 - y_sol uStar t.1‖) ≤ 3 * (η / 4) := by
    refine Real.iSup_le (fun t ↦ ?_) (by positivity)
    have h1 : ‖y_sol (u_seq n) t.1 - yN_sol N₀ (u_seq n) t.1‖ < η / 4 := by
      rw [norm_sub_rev]
      exact hN₀ N₀ le_rfl (u_seq n) (hu_mem n) t.1 t.2
    have h2 : ‖yN_sol N₀ (u_seq n) t.1 - yN_sol N₀ uStar t.1‖ ≤ η / 4 :=
      (le_ciSup hbdd_gal t).trans hgal_n.le
    have h3 : ‖yN_sol N₀ uStar t.1 - y_sol uStar t.1‖ < η / 4 :=
      hN₀ N₀ le_rfl uStar huStar_mem t.1 t.2
    have htri : ‖y_sol (u_seq n) t.1 - y_sol uStar t.1‖ ≤
        ‖y_sol (u_seq n) t.1 - yN_sol N₀ (u_seq n) t.1‖ +
          ‖yN_sol N₀ (u_seq n) t.1 - yN_sol N₀ uStar t.1‖ +
          ‖yN_sol N₀ uStar t.1 - y_sol uStar t.1‖ := by
      calc ‖y_sol (u_seq n) t.1 - y_sol uStar t.1‖
          = ‖(y_sol (u_seq n) t.1 - yN_sol N₀ (u_seq n) t.1) +
              (yN_sol N₀ (u_seq n) t.1 - yN_sol N₀ uStar t.1) +
              (yN_sol N₀ uStar t.1 - y_sol uStar t.1)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
  exact hsup_le.trans_lt (by linarith)

/-- Existence of an optimal control for any KPPH mild solution map satisfying the hypotheses of
`thm_cve_KPP_uniform_state_conv`. -/
theorem exists_optimalControl_kpph_of_solutionMap {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {τ T M νMax δ R κ : ℝ} (hτT : τ ≤ T) (hM : 0 ≤ M) (hνMax : 0 ≤ νMax) (hR : 0 ≤ R)
    (hκ : 0 ≤ κ)
    {ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ} {Kρ : ℝ≥0}
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hν_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ν x‖ ≤ νMax)
    (hρ_lip : LipschitzWith Kρ ρ) (hρ0 : ρ 0 = 0)
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ j, MeasurableSet (Λ j)) (hsub : ∀ j, Λ j ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ j, volume (Λ j) ≠ ⊤) (hpos : ∀ j, 0 < volume.real (Λ j))
    (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    {C : Fin K → ℝ} (hC : ∀ j, 0 ≤ C j)
    (S_L : StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {β : ℕ → ℝ} (hβ_anti : Antitone β) (hβ_lim : Tendsto β atTop atBot)
    (heig : ∀ k, ∃ hk : e k ∈ S_L.domain,
      S_L.generator ⟨e k, by rw [S_L.generator_domain]; exact hk⟩ = β k • e k)
    {y₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (y_sol : (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (yN_sol : ℕ → (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hy_mild : ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C,
      OptimalControl.IsAbstractMildSolution S_L
        (kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM)
        (ContinuousLinearMap.id ℝ _) (T - τ) y₀ (shiftControl τ u) (shiftControl τ (y_sol u)))
    (hyN_mild : ∀ N, ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C,
      OptimalControl.IsGalerkinMildSolution e β N
        (kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM)
        (ContinuousLinearMap.id ℝ _) (T - τ) y₀ (shiftControl τ u) (shiftControl τ (yN_sol N u)))
    (hyR : ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C, ∀ t ∈ Icc τ T, ‖y_sol u t‖ ≤ R)
    (hyNR : ∀ N, ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C, ∀ t ∈ Icc τ T,
      ‖yN_sol N u t‖ ≤ R) :
    let U_ad := admissibleControls Ω Λ hmeas hfin τ T C
    ∃ uStar ∈ U_ad,
      ∀ v ∈ U_ad,
        kpphCost τ T κ pTarget (y_sol uStar) uStar ≤ kpphCost τ T κ pTarget (y_sol v) v := by
  intro U_ad
  have hLip := lipschitzWith_kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM
  have hcont : ∀ u ∈ U_ad, ContinuousOn (y_sol u) (Icc τ T) := fun u hu ↦ by
    have hsh : ContinuousOn (shiftControl τ (y_sol u)) (Icc 0 (T - τ)) := (hy_mild u hu).2.1
    have hcomp : ContinuousOn (fun t ↦ shiftControl τ (y_sol u) (t - τ)) (Icc τ T) :=
      hsh.comp (continuousOn_id.sub continuousOn_const) fun t ht ↦
        ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 τ⟩
    exact hcomp.congr fun t _ ↦ by simp [shiftControl_apply]
  have hcongr : ∀ {u₁ u₂}, u₁ ∈ U_ad → u₂ ∈ U_ad →
      u₁ =ᵐ[volume.restrict (Icc τ T)] u₂ → EqOn (y_sol u₁) (y_sol u₂) (Icc τ T) := by
    intro u₁ u₂ hu₁ hu₂ hae t ht
    have hm1 := isAbstractMildSolution_congr_control_ae (shiftControl_ae_eq hae) (hy_mild u₁ hu₁)
    have heq := eqOn_isAbstractMildSolution_of_lipschitz hLip hm1 (hy_mild u₂ hu₂)
    have ht' : t - τ ∈ Icc 0 (T - τ) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 τ⟩
    simpa only [shiftControl_apply, sub_add_cancel] using heq ht'
  obtain ⟨_, _, huStar, hopt⟩ := exists_min_kpphCost_of_weak_to_strong hsub hpos hdisj hτT hκ hC
    pTarget y_sol hcont hcongr fun Γ ΓStar hΓ hΓStar hweak ↦
      tendsto_uniform_kpphMild_of_weak_tendsto hτT hM hνMax hR hν_meas hν_bound hρ_lip hρ0 hmeas
        hsub hfin hpos hdisj S_L e hβ_anti hβ_lim heig hy_mild hyN_mild hyR hyNR hΓ hΓStar hweak
  exact ⟨_, huStar, hopt⟩

/-- **Remark 2.1: Existence of optimal controls for eq. (2.19)
and eq. (3.12).**
Under the standing PDE, domain, harvesting, and control-box hypotheses (`τ < T`, `κ ≥ 0`,
`C j ≥ 0`, nonnegative bounded `y₀ ∈ W^{1,2}(Ω)`), constructs the spectral semigroup eigenbasis
`(S_L, e, φ, β)` and exact/Galerkin solution maps `(y_sol, yN_sol)` via
`existsUnique_kpph_on_Icc`, and proves the existence of:
1. an optimal control `uStar ∈ U_ad` and nonnegative weak KPPH trajectory `(ywStar, ywStar')`
   minimizing `kpphCost τ T κ pTarget` both over `U_ad` and over all weak KPPH solutions, and
2. an optimal `N`-mode Galerkin control `uNStar N ∈ U_ad` for every `N : ℕ` minimizing both
   the projected-target cost (eq. (3.12)) and the unprojected-target cost. -/
theorem exists_optimalControl_kpph (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {τ T D M Mμ νMin νMax δ ε : ℝ} (hτT : τ < T) (hD : 0 < D) (hM1 : 1 ≤ M)
    (hMμ : 0 ≤ Mμ) (hνMin : 0 < νMin) (hνMax : 0 ≤ νMax) (hδ : 0 ≤ δ)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμ_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖μ x‖ ≤ Mμ)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hν_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ν x‖ ≤ νMax)
    (hν_lower : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), νMin ≤ ν x)
    (hρ : IsHarvestingFunc ε ρ)
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ j, MeasurableSet (Λ j)) (hsub : ∀ j, Λ j ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ j, volume (Λ j) ≠ ⊤) (hpos : ∀ j, 0 < volume.real (Λ j))
    (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    {C : Fin K → ℝ} (hC : ∀ j, 0 ≤ C j) (hMbar : Mμ + controlLinfBound Λ C ≤ νMin * M)
    (y₀ : W1p volume Ω 2)
    (hy₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value y₀ : _ → ℝ) x ∧ (W1p.value y₀ : _ → ℝ) x ≤ M)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    have hM0 : 0 ≤ M := by linarith
    let H := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
    let hKρ := hρ.exists_lipschitzWith hρ.eps_pos.le
    let F_M := kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hKρ.choose_spec (hρ.2.2.1 0 le_rfl) hM0
    let U_ad := admissibleControls Ω Λ hmeas hfin τ T C
    let R := kpphGalerkinEnergyBound Ω Mμ δ (controlLinfBound Λ C) (T - τ) (W1p.value y₀)
    ∃ (S_L : StronglyContinuousSemigroup H) (e : HilbertBasis ℕ ℝ H)
      (φ : ℕ → W1p volume Ω 2) (β : ℕ → ℝ)
      (y_sol : (ℝ → H) → ℝ → H) (yN_sol : ℕ → (ℝ → H) → ℝ → H),
      (∀ u ∈ U_ad,
        OptimalControl.IsAbstractMildSolution S_L F_M (ContinuousLinearMap.id ℝ _) (T - τ)
          (W1p.value y₀) (shiftControl τ u) (shiftControl τ (y_sol u)) ∧
        (∀ t ∈ Icc τ T, ‖y_sol u t‖ ≤ R)) ∧
      (∀ N, ∀ u ∈ U_ad,
        OptimalControl.IsGalerkinMildSolution e β N F_M (ContinuousLinearMap.id ℝ _) (T - τ)
          (W1p.value y₀) (shiftControl τ u) (shiftControl τ (yN_sol N u)) ∧
        (∀ t ∈ Icc τ T, yN_sol N u t ∈ OptimalControl.galerkinSubspace e N) ∧
        (∀ t ∈ Icc τ T, ‖yN_sol N u t‖ ≤ R)) ∧
      (∃ (uStar : ℝ → H) (ywStar : ℝ → W1p volume Ω 2) (ywStar' : ℝ → H),
        uStar ∈ U_ad ∧
        IsControlledWeakKPPH Ω (T - τ) D μ ν δ ρ y₀ (shiftControl τ uStar) ywStar ywStar' ∧
        (∀ t ∈ Icc τ T, W1p.value (ywStar (t - τ)) = y_sol uStar t) ∧
        (∀ t ∈ Icc τ T, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          0 ≤ (y_sol uStar t : _ → ℝ) x ∧ (y_sol uStar t : _ → ℝ) x ≤ M) ∧
        (∀ v ∈ U_ad,
          kpphCost τ T κ pTarget (y_sol uStar) uStar ≤ kpphCost τ T κ pTarget (y_sol v) v) ∧
        (∀ (v : ℝ → W1p volume Ω 2) (v' : ℝ → H) (u : ℝ → H), u ∈ U_ad →
          IsControlledWeakKPPH Ω (T - τ) D μ ν δ ρ y₀ (shiftControl τ u) v v' →
          (∀ s ∈ Icc 0 (T - τ), ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
            0 ≤ (W1p.value (v s) : _ → ℝ) x) →
          kpphCost τ T κ pTarget (fun t ↦ W1p.value (ywStar (t - τ))) uStar ≤
            kpphCost τ T κ pTarget (fun t ↦ W1p.value (v (t - τ))) u)) ∧
      (∃ uNStar : ℕ → ℝ → H,
        (∀ N, uNStar N ∈ U_ad) ∧
        (∀ N, ∀ v ∈ U_ad,
          kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) (yN_sol N (uNStar N))
              (uNStar N) ≤
            kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) (yN_sol N v) v) ∧
        (∀ N, ∀ v ∈ U_ad,
          kpphCost τ T κ pTarget (yN_sol N (uNStar N)) (uNStar N) ≤
            kpphCost τ T κ pTarget (yN_sol N v) v)) := by
  intro hM0 H hKρ F_M U_ad R
  obtain ⟨S_L, e, φ, β, y_sol, yN_sol, _, _, hanti, hlim, _, _, _, heig, hy_all, hyN_all⟩ :=
    existsUnique_kpph_on_Icc hd hΩ hΩ_ne hτT hD hM1 hMμ hνMin hνMax hδ
      hμ_meas hμ_bound hν_meas hν_bound hν_lower hρ hmeas hfin hdisj hMbar y₀ hy₀
  have hR_nn : 0 ≤ R := kpphGalerkinEnergyBound_nonneg Ω Mμ δ (controlLinfBound Λ C) (T - τ) _
  obtain ⟨uStar, huStar, hopt_u⟩ := exists_optimalControl_kpph_of_solutionMap hτT.le hM0 hνMax hR_nn
    hκ hν_meas hν_bound hKρ.choose_spec (hρ.2.2.1 0 le_rfl) hmeas hsub hfin hpos hdisj hC S_L e
    hanti hlim heig pTarget y_sol yN_sol (fun u hu ↦ (hy_all u hu).1)
    (fun N u hu ↦ (hyN_all N u hu).1) (fun u hu ↦ (hy_all u hu).2.2.2)
    (fun N u hu ↦ (hyN_all N u hu).2.2.2)
  obtain ⟨ywStar, ywStar', hyw_ex, hyw_eq, hyw_box, _, hyw_uniq⟩ := (hy_all uStar huStar).2.2.1
  have hgal_ex : ∀ N : ℕ, ∃ uN ∈ U_ad,
      (∀ v ∈ U_ad,
        kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) (yN_sol N uN) uN ≤
          kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) (yN_sol N v) v) ∧
      (∀ v ∈ U_ad,
        kpphCost τ T κ pTarget (yN_sol N uN) uN ≤ kpphCost τ T κ pTarget (yN_sol N v) v) :=
    fun N ↦ exists_optimalControl_galerkin hsub hpos hdisj e hanti N
      (lipschitzWith_kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hKρ.choose_spec
        (hρ.2.2.1 0 le_rfl) hM0)
      hτT.le hκ hC (W1p.value y₀) pTarget (yN_sol N) (fun u hu ↦ (hyN_all N u hu).1)
  choose uNStar huN_mem hoptN_proj hoptN_full using hgal_ex
  refine ⟨S_L, e, φ, β, y_sol, yN_sol,
    fun u hu ↦ ⟨(hy_all u hu).1, (hy_all u hu).2.2.2⟩,
    fun N u hu ↦ ⟨(hyN_all N u hu).1, (hyN_all N u hu).2.1, (hyN_all N u hu).2.2.2⟩,
    ⟨uStar, ywStar, ywStar', huStar, hyw_ex, hyw_eq, hyw_box, hopt_u, ?_⟩,
    ⟨uNStar, huN_mem, hoptN_proj, hoptN_full⟩⟩
  intro v v' u hu hv_sol hv_nn
  obtain ⟨ywu, ywu', _, hywu_eq, _, _, hywu_uniq⟩ := (hy_all u hu).2.2.1
  have hv_eq := (hywu_uniq v v' hv_sol hv_nn).1
  have hcost_star : kpphCost τ T κ pTarget (fun t ↦ W1p.value (ywStar (t - τ))) uStar =
      kpphCost τ T κ pTarget (y_sol uStar) uStar := by
    rw [kpphCost_def, kpphCost_def]
    congr 2
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hτT.le] at ht; rw [hyw_eq t ht]
  have hcost_u : kpphCost τ T κ pTarget (fun t ↦ W1p.value (v (t - τ))) u =
      kpphCost τ T κ pTarget (y_sol u) u := by
    rw [kpphCost_def, kpphCost_def]
    congr 2
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hτT.le] at ht
    have hts : t - τ ∈ Icc 0 (T - τ) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 τ⟩
    rw [hv_eq hts, hywu_eq t ht]
  rw [hcost_star, hcost_u]
  exact hopt_u u hu

end KPPHExistence

end Papers.arxiv_2007_11785
