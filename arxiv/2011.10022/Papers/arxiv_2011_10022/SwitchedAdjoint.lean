module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahya Aghaee, William W. Hager, "The Switch
   Point Algorithm", arXiv:2011.10022 (2021 revision), https://arxiv.org/abs/2011.10022, DOI:
   https://doi.org/10.1137/21M1393315. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10022.SwitchedODE

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.MetricDerivative.Reparameterization
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Switched Linear Forward IVPs, Backward Dual Costate ODEs, and Adjoint Pairing

Global existence, uniqueness, homogeneous vanishing, and bilinear integration-by-parts identities
for switched linear forward ODEs and switched backward dual costate ODEs on real Banach spaces
(`arXiv:2011.10022`, Sections 2–4) under standard Lean axioms.

## Main declarations

* `IsSwitchedLinearIVPSol`, `exists_switchedLinearIVPSol`,
  `exists_switchedLinearIVPSol_of_continuousOn`.
* `IsSwitchedDualCostateSol`, `exists_switchedDualCostateSol`,
  `exists_switchedDualCostateSol_of_continuousOn`, `eq_zero_of_isSwitchedDualCostateSol_zero`.
* `dual_pairing_sub_eq_integral`, `switched_dual_pairing_sub_eq_sum_integral`,
  `switched_dual_pairing_sub_eq_zero`.

## Source correspondence

* `paper.tex` (`arXiv:2011.10022`): Section 2 (`\label{p-case1}`,
  `\label{z-def}`, `\label{BC}`, lines 719–725, 803–806, 886–901) and Section 3 (`\label{nop}`,
  lines 1091–1101).
-/

public section

namespace Papers.arxiv_2011_10022

open Filter Function MeasureTheory Set
open scoped NNReal Topology

/-! ### Switched linear forward ODEs, backward dual costate ODEs, and adjoint pairing -/

section SwitchedLinearAndCostate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `z : ℝ → E` solves the switched forward linear inhomogeneous IVP on schedule `s`. -/
def IsSwitchedLinearIVPSol {k : ℕ} (s : Fin (k + 2) → ℝ)
    (A : Fin (k + 1) → ℝ → E →L[ℝ] E) (g : Fin (k + 1) → ℝ → E) (z₀ : E) (z : ℝ → E) : Prop :=
  AbsolutelyContinuousOnInterval z (s 0) (s (Fin.last (k + 1))) ∧ z (s 0) = z₀ ∧
    ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      HasDerivAt z (A j t (z t) + g j t) t

/-- Definitional unfolding of `IsSwitchedLinearIVPSol`. -/
theorem isSwitchedLinearIVPSol_def {k : ℕ} (s : Fin (k + 2) → ℝ)
    (A : Fin (k + 1) → ℝ → E →L[ℝ] E) (g : Fin (k + 1) → ℝ → E) (z₀ : E) (z : ℝ → E) :
    IsSwitchedLinearIVPSol s A g z₀ z =
      (AbsolutelyContinuousOnInterval z (s 0) (s (Fin.last (k + 1))) ∧ z (s 0) = z₀ ∧
        ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
          HasDerivAt z (A j t (z t) + g j t) t) := by rfl
@[simp, grind =] theorem isSwitchedLinearIVPSol_iff {k : ℕ} {s : Fin (k + 2) → ℝ}
    {A : Fin (k + 1) → ℝ → E →L[ℝ] E} {g : Fin (k + 1) → ℝ → E} {z₀ : E} {z : ℝ → E} :
    IsSwitchedLinearIVPSol s A g z₀ z ↔
      AbsolutelyContinuousOnInterval z (s 0) (s (Fin.last (k + 1))) ∧ z (s 0) = z₀ ∧
        ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
          HasDerivAt z (A j t (z t) + g j t) t := Iff.rfl

/-- **Global existence and uniqueness for switched linear forward Carathéodory IVPs.** -/
theorem exists_switchedLinearIVPSol [CompleteSpace E] {k : ℕ} {a b : ℝ}
    {s : Fin (k + 2) → ℝ} {A : Fin (k + 1) → ℝ → E →L[ℝ] E} {g : Fin (k + 1) → ℝ → E}
    (hs : IsOrderedPartition a b s)
    (hA_meas : ∀ j : Fin (k + 1),
      AEStronglyMeasurable (A j) (volume.restrict (Icc (s j.castSucc) (s j.succ))))
    (hA_int : ∀ j : Fin (k + 1), IntegrableOn (fun t ↦ ‖A j t‖) (Icc (s j.castSucc) (s j.succ)))
    (hg_int : ∀ j : Fin (k + 1), IntegrableOn (g j) (Icc (s j.castSucc) (s j.succ))) (z₀ : E) :
    ∃ z : ℝ → E, IsSwitchedLinearIVPSol s A g z₀ z ∧
      ∀ w : ℝ → E, IsSwitchedLinearIVPSol s A g z₀ w → EqOn w z (Icc a b) := by
  simpa only [isSwitchedLinearIVPSol_iff, isSwitchedIVPSol_iff] using
    existsUnique_switchedCaratheodory_forward hs
      (fun j ↦ ODE.isCaratheodoryLipschitzOn_linear (hs.castSucc_le_succ j)
        (hA_meas j) (hA_int j) (hg_int j)) z₀

/-- Existence and uniqueness for switched linear forward IVPs under subinterval continuity. -/
theorem exists_switchedLinearIVPSol_of_continuousOn [CompleteSpace E] {k : ℕ} {a b : ℝ}
    {s : Fin (k + 2) → ℝ} {A : Fin (k + 1) → ℝ → E →L[ℝ] E} {g : Fin (k + 1) → ℝ → E}
    (hs : IsOrderedPartition a b s)
    (hA_cont : ∀ j : Fin (k + 1), ContinuousOn (A j) (Icc (s j.castSucc) (s j.succ)))
    (hg_cont : ∀ j : Fin (k + 1), ContinuousOn (g j) (Icc (s j.castSucc) (s j.succ))) (z₀ : E) :
    ∃ z : ℝ → E, IsSwitchedLinearIVPSol s A g z₀ z ∧
      ∀ w : ℝ → E, IsSwitchedLinearIVPSol s A g z₀ w → EqOn w z (Icc a b) :=
  exists_switchedLinearIVPSol hs
    (fun j ↦ (hA_cont j).aestronglyMeasurable measurableSet_Icc)
    (fun j ↦ (hA_cont j).norm.integrableOn_Icc) (fun j ↦ (hg_cont j).integrableOn_Icc) z₀

/-- A dual costate curve `p : ℝ → (E →L[ℝ] ℝ)` solves the switched backward linear dual ODE on `s`
with terminal value `p_T`. -/
def IsSwitchedDualCostateSol {k : ℕ} (s : Fin (k + 2) → ℝ)
    (A : Fin (k + 1) → ℝ → E →L[ℝ] E) (p_T : E →L[ℝ] ℝ) (p : ℝ → (E →L[ℝ] ℝ)) : Prop :=
  AbsolutelyContinuousOnInterval p (s 0) (s (Fin.last (k + 1))) ∧
    p (s (Fin.last (k + 1))) = p_T ∧
    ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      HasDerivAt p (-(p t).comp (A j t)) t

/-- Definitional unfolding of `IsSwitchedDualCostateSol`. -/
theorem isSwitchedDualCostateSol_def {k : ℕ} (s : Fin (k + 2) → ℝ)
    (A : Fin (k + 1) → ℝ → E →L[ℝ] E) (p_T : E →L[ℝ] ℝ) (p : ℝ → (E →L[ℝ] ℝ)) :
    IsSwitchedDualCostateSol s A p_T p =
      (AbsolutelyContinuousOnInterval p (s 0) (s (Fin.last (k + 1))) ∧
        p (s (Fin.last (k + 1))) = p_T ∧
        ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
          HasDerivAt p (-(p t).comp (A j t)) t) := by rfl
@[simp, grind =] theorem isSwitchedDualCostateSol_iff {k : ℕ} {s : Fin (k + 2) → ℝ}
    {A : Fin (k + 1) → ℝ → E →L[ℝ] E} {p_T : E →L[ℝ] ℝ} {p : ℝ → (E →L[ℝ] ℝ)} :
    IsSwitchedDualCostateSol s A p_T p ↔
      AbsolutelyContinuousOnInterval p (s 0) (s (Fin.last (k + 1))) ∧
        p (s (Fin.last (k + 1))) = p_T ∧
        ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
          HasDerivAt p (-(p t).comp (A j t)) t := Iff.rfl

private lemma existsUnique_switchedBackwardCostate {k : ℕ} {a b : ℝ}
    {s : Fin (k + 2) → ℝ} {A : Fin (k + 1) → ℝ → E →L[ℝ] E} (hs : IsOrderedPartition a b s)
    (hA_meas : ∀ j : Fin (k + 1),
      AEStronglyMeasurable (A j) (volume.restrict (Icc (s j.castSucc) (s j.succ))))
    (hA_int : ∀ j : Fin (k + 1), IntegrableOn (fun t ↦ ‖A j t‖) (Icc (s j.castSucc) (s j.succ)))
    (p_T : E →L[ℝ] ℝ) :
    ∃ p : ℝ → (E →L[ℝ] ℝ), IsSwitchedDualCostateSol s A p_T p ∧
      ∀ q : ℝ → (E →L[ℝ] ℝ), IsSwitchedDualCostateSol s A p_T q → EqOn q p (Icc a b) := by
  let s_rev : Fin (k + 2) → ℝ := fun i ↦ -s i.rev
  let f_rev : Fin (k + 1) → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] ℝ) :=
    fun j q τ ↦ q.comp (A j.rev (-τ))
  have hs_rev : IsOrderedPartition (-b) (-a) s_rev := isOrderedPartition_iff.mpr
    ⟨by simp [s_rev, hs.last_eq], by simp [s_rev, hs.zero_eq],
     fun _ _ hle ↦ neg_le_neg (hs.monotone (Fin.rev_le_rev.mpr hle))⟩
  have hrev_idx (j : Fin (k + 1)) :
      s_rev j.castSucc = -s j.rev.succ ∧ s_rev j.succ = -s j.rev.castSucc := by
    simp [s_rev, Fin.rev_castSucc, Fin.rev_succ]
  have hmp_neg (j : Fin (k + 1)) :
      MeasurePreserving (fun τ : ℝ ↦ -τ)
        (volume.restrict (Icc (s_rev j.castSucc) (s_rev j.succ)))
        (volume.restrict (Icc (s j.rev.castSucc) (s j.rev.succ))) := by
    have hpre : (fun τ : ℝ ↦ -τ) ⁻¹' Icc (s j.rev.castSucc) (s j.rev.succ) =
        Icc (s_rev j.castSucc) (s_rev j.succ) := by
      ext τ; rw [(hrev_idx j).1, (hrev_idx j).2]; simp [neg_le, le_neg]
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Icc (s j.rev.castSucc) (s j.rev.succ)) measurableSet_Icc
    rwa [hpre] at hmp
  have hmp_neg' (j : Fin (k + 1)) :
      MeasurePreserving (fun t : ℝ ↦ -t)
        (volume.restrict (Icc (s j.rev.castSucc) (s j.rev.succ)))
        (volume.restrict (Icc (s_rev j.castSucc) (s_rev j.succ))) := by
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Icc (s_rev j.castSucc) (s_rev j.succ) =
        Icc (s j.rev.castSucc) (s j.rev.succ) := by
      ext t; rw [(hrev_idx j).1, (hrev_idx j).2]; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Icc (s_rev j.castSucc) (s_rev j.succ)) measurableSet_Icc
    rwa [hpre] at hmp
  have hf_rev (j : Fin (k + 1)) : ODE.IsCaratheodoryLipschitzOn
      (fun τ (q : E →L[ℝ] ℝ) ↦ f_rev j q τ) (s_rev j.castSucc) (s_rev j.succ)
      (fun τ ↦ ‖A j.rev (-τ)‖) := by
    have hA_rev_meas : AEStronglyMeasurable (fun τ ↦ A j.rev (-τ))
        (volume.restrict (Icc (s_rev j.castSucc) (s_rev j.succ))) :=
      (hA_meas j.rev).comp_quasiMeasurePreserving (hmp_neg j).quasiMeasurePreserving
    have hA_rev_int : IntegrableOn (fun τ ↦ ‖A j.rev (-τ)‖)
        (Icc (s_rev j.castSucc) (s_rev j.succ)) :=
      (hmp_neg j).integrable_comp_of_integrable (hA_int j.rev)
    refine ⟨hs_rev.castSucc_le_succ j, hA_rev_int, Eventually.of_forall fun _ ↦ norm_nonneg _,
      fun q ↦ (ContinuousLinearMap.compL ℝ E E ℝ q).continuous.comp_aestronglyMeasurable
        hA_rev_meas,
      by simp only [f_rev, ContinuousLinearMap.zero_comp]; exact integrableOn_zero,
      Eventually.of_forall fun τ q₁ q₂ ↦ ?_⟩
    simpa only [f_rev, ← ContinuousLinearMap.sub_comp] using
      (ContinuousLinearMap.opNorm_comp_le (q₁ - q₂) (A j.rev (-τ))).trans_eq (mul_comm _ _)
  have hequiv (w : ℝ → (E →L[ℝ] ℝ)) :
      IsSwitchedDualCostateSol s A p_T w ↔
        IsSwitchedIVPSol s_rev f_rev p_T (fun τ ↦ w (-τ)) := by
    have hrev_ac : AbsolutelyContinuousOnInterval (fun τ ↦ w (-τ)) (-b) (-a) ↔
        AbsolutelyContinuousOnInterval w a b := by
      have h := TauCeti.absolutelyContinuousOnInterval_comp_mul_add_iff w (-1 : ℝ) 0 (-b) (-a)
      simp only [neg_one_mul, add_zero, neg_neg] at h
      exact h.trans ⟨fun hba ↦ hba.symm, fun hab ↦ hab.symm⟩
    have hsub (j : Fin (k + 1)) :
        (∀ᵐ τ ∂volume.restrict (Icc (s_rev j.castSucc) (s_rev j.succ)),
          HasDerivAt (fun r ↦ w (-r)) (f_rev j (w (-τ)) τ) τ) ↔
          ∀ᵐ t ∂volume.restrict (Icc (s (Fin.revPerm j).castSucc) (s (Fin.revPerm j).succ)),
            HasDerivAt w (-(w t).comp (A (Fin.revPerm j) t)) t := by
      simp only [Fin.revPerm_apply]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · filter_upwards [(hmp_neg' j).quasiMeasurePreserving.ae h] with t ht
        simpa [f_rev, Function.comp_def, neg_neg] using ht.scomp t (hasDerivAt_id' t).neg
      · filter_upwards [(hmp_neg j).quasiMeasurePreserving.ae h] with τ hτ
        simpa [f_rev, Function.comp_def] using hτ.scomp τ (hasDerivAt_id' τ).neg
    simp only [isSwitchedDualCostateSol_iff, isSwitchedIVPSol_iff, hs.zero_eq, hs.last_eq,
      hs_rev.zero_eq, hs_rev.last_eq, neg_neg, hrev_ac]
    exact (and_congr_right fun _ ↦ and_congr_right fun _ ↦ Equiv.forall_congr Fin.revPerm hsub).symm
  obtain ⟨y, hy, hy_uniq⟩ := existsUnique_switchedCaratheodory_forward hs_rev hf_rev p_T
  refine ⟨fun t ↦ y (-t), (hequiv (fun t ↦ y (-t))).mpr (by simpa only [neg_neg] using hy),
    fun q hq t ht ↦ ?_⟩
  exact (hy_uniq (fun τ ↦ q (-τ)) ((hequiv q).mp hq) (x := -t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩)
    |> fun h ↦ by simpa only [neg_neg] using h

/-- **Global existence and uniqueness for switched backward linear dual costate ODEs.** -/
theorem exists_switchedDualCostateSol {k : ℕ} {a b : ℝ}
    {s : Fin (k + 2) → ℝ} {A : Fin (k + 1) → ℝ → E →L[ℝ] E} (hs : IsOrderedPartition a b s)
    (hA_meas : ∀ j : Fin (k + 1),
      AEStronglyMeasurable (A j) (volume.restrict (Icc (s j.castSucc) (s j.succ))))
    (hA_int : ∀ j : Fin (k + 1), IntegrableOn (fun t ↦ ‖A j t‖) (Icc (s j.castSucc) (s j.succ)))
    (p_T : E →L[ℝ] ℝ) :
    ∃ p : ℝ → (E →L[ℝ] ℝ), IsSwitchedDualCostateSol s A p_T p ∧
      ∀ q : ℝ → (E →L[ℝ] ℝ), IsSwitchedDualCostateSol s A p_T q → EqOn q p (Icc a b) :=
  existsUnique_switchedBackwardCostate hs hA_meas hA_int p_T

/-- Global existence and uniqueness for switched backward linear dual costate ODEs under
subinterval continuity. -/
theorem exists_switchedDualCostateSol_of_continuousOn {k : ℕ} {a b : ℝ}
    {s : Fin (k + 2) → ℝ} {A : Fin (k + 1) → ℝ → E →L[ℝ] E} (hs : IsOrderedPartition a b s)
    (hA_cont : ∀ j : Fin (k + 1), ContinuousOn (A j) (Icc (s j.castSucc) (s j.succ)))
    (p_T : E →L[ℝ] ℝ) :
    ∃ p : ℝ → (E →L[ℝ] ℝ), IsSwitchedDualCostateSol s A p_T p ∧
      ∀ q : ℝ → (E →L[ℝ] ℝ), IsSwitchedDualCostateSol s A p_T q → EqOn q p (Icc a b) :=
  exists_switchedDualCostateSol hs
    (fun j ↦ (hA_cont j).aestronglyMeasurable measurableSet_Icc)
    (fun j ↦ (hA_cont j).norm.integrableOn_Icc) p_T

/-- Restricting a switched backward dual costate solution to `[t₀, b]` via `clampSchedule t₀ s`. -/
theorem IsSwitchedDualCostateSol.clampSchedule {k : ℕ} {a b t₀ : ℝ} {s : Fin (k + 2) → ℝ}
    {A : Fin (k + 1) → ℝ → E →L[ℝ] E} {p_T : E →L[ℝ] ℝ} {p : ℝ → (E →L[ℝ] ℝ)}
    (hp : IsSwitchedDualCostateSol s A p_T p) (hs : IsOrderedPartition a b s) (ht₀ : t₀ ∈ Icc a b) :
    IsSwitchedDualCostateSol (Papers.arxiv_2011_10022.clampSchedule t₀ s) A p_T p := by
  have hs' := hs.clampSchedule ht₀; rw [isSwitchedDualCostateSol_iff] at hp ⊢
  refine ⟨?_, by rw [hs'.last_eq, ← hs.last_eq]; exact hp.2.1, fun j ↦ ?_⟩
  · rw [hs'.zero_eq, hs'.last_eq]
    exact (by simpa only [hs.zero_eq, hs.last_eq] using hp.1 :
      AbsolutelyContinuousOnInterval p a b).mono
      (by rw [uIcc_of_le ht₀.2, uIcc_of_le hs.le_horizon]; exact Icc_subset_Icc_left ht₀.1)
  · simp only [clampSchedule_apply]; by_cases hdeg : s j.succ ≤ t₀
    · rw [max_eq_left ((hs.castSucc_le_succ j).trans hdeg), max_eq_left hdeg, Icc_self,
        Measure.restrict_eq_zero.mpr (measure_singleton t₀)]; simp
    · rw [max_eq_right (le_of_not_ge hdeg)]
      exact ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc_left (le_max_right t₀ _)) (hp.2.2 j)

/-- **Homogeneous vanishing for switched backward dual costates.** -/
theorem eq_zero_of_isSwitchedDualCostateSol_zero {k : ℕ} {a b : ℝ}
    {s : Fin (k + 2) → ℝ} {A : Fin (k + 1) → ℝ → E →L[ℝ] E} {p_T : E →L[ℝ] ℝ}
    {p : ℝ → (E →L[ℝ] ℝ)} (hs : IsOrderedPartition a b s)
    (hA_meas : ∀ j : Fin (k + 1),
      AEStronglyMeasurable (A j) (volume.restrict (Icc (s j.castSucc) (s j.succ))))
    (hA_int : ∀ j : Fin (k + 1), IntegrableOn (fun t ↦ ‖A j t‖) (Icc (s j.castSucc) (s j.succ)))
    (hp : IsSwitchedDualCostateSol s A p_T p) (hp_T : p_T = 0) :
    ∀ t ∈ Icc a b, p t = 0 := by
  subst hp_T; obtain ⟨p₀, _, huniq⟩ := exists_switchedDualCostateSol hs hA_meas hA_int 0
  have hzero_sol : IsSwitchedDualCostateSol s A 0 (fun _ ↦ (0 : E →L[ℝ] ℝ)) :=
    ⟨(LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval, rfl,
      fun _ ↦ Eventually.of_forall fun t ↦ by
        simpa only [ContinuousLinearMap.zero_comp, neg_zero] using
          hasDerivAt_const t (0 : E →L[ℝ] ℝ)⟩
  exact fun t ht ↦ (huniq p hp ht).trans (huniq _ hzero_sol ht).symm

/-- **Bilinear dual-pairing integration by parts.** -/
theorem dual_pairing_sub_eq_integral {a b : ℝ}
    {p p' : ℝ → (E →L[ℝ] ℝ)} {z z' : ℝ → E}
    (hp : AbsolutelyContinuousOnInterval p a b) (hz : AbsolutelyContinuousOnInterval z a b)
    (hp' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt p (p' t) t)
    (hz' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt z (z' t) t) :
    p b (z b) - p a (z a) = ∫ t in a..b, (p' t (z t) + p t (z' t)) := by
  have hpair_ac : AbsolutelyContinuousOnInterval (fun t ↦ p t (z t)) a b :=
    (hp.prodMk hz).comp_of_contDiffAt (φ := fun q : (E →L[ℝ] ℝ) × E ↦ q.1 q.2)
      fun _ _ ↦ isBoundedBilinearMap_apply.contDiff.contDiffAt
  rw [← hpair_ac.integral_deriv_eq_sub]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hp', hz'] with t hpt hzt hmem; rw [((hpt hmem).clm_apply (hzt hmem)).deriv]
private lemma sum_subinterval_sub_eq {k : ℕ} (ψ : ℝ → ℝ) (s : Fin (k + 2) → ℝ) :
    (∑ j : Fin (k + 1), (ψ (s j.succ) - ψ (s j.castSucc))) =
      ψ (s (Fin.last (k + 1))) - ψ (s 0) := by
  induction k with
  | zero => rw [Fin.sum_univ_one]; rfl
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; have hprev := ih (fun i : Fin (k + 2) ↦ s i.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at hprev ⊢; rw [hprev, Fin.succ_last]; ring
/-- **Switched-partition adjoint identity.** -/
theorem switched_dual_pairing_sub_eq_sum_integral {k : ℕ} {a b : ℝ}
    {s : Fin (k + 2) → ℝ} {A : Fin (k + 1) → ℝ → E →L[ℝ] E} {g : Fin (k + 1) → ℝ → E}
    {z₀ : E} {z : ℝ → E} {p_T : E →L[ℝ] ℝ} {p : ℝ → (E →L[ℝ] ℝ)}
    (hs : IsOrderedPartition a b s)
    (hz : IsSwitchedLinearIVPSol s A g z₀ z) (hp : IsSwitchedDualCostateSol s A p_T p) :
    p b (z b) - p a (z a) =
      ∑ j : Fin (k + 1), ∫ t in (s j.castSucc)..(s j.succ), p t (g j t) := by
  have hp_ab : AbsolutelyContinuousOnInterval p a b := by
    simpa only [hs.zero_eq, hs.last_eq] using hp.1
  have hz_ab : AbsolutelyContinuousOnInterval z a b := by
    simpa only [hs.zero_eq, hs.last_eq] using hz.1
  have hcell (j : Fin (k + 1)) :
      p (s j.succ) (z (s j.succ)) - p (s j.castSucc) (z (s j.castSucc)) =
        ∫ t in (s j.castSucc)..(s j.succ), p t (g j t) := by
    have hle := hs.castSucc_le_succ j
    have hsub : uIcc (s j.castSucc) (s j.succ) ⊆ uIcc a b := by
      rw [uIcc_of_le hle, uIcc_of_le hs.le_horizon]
      exact Icc_subset_Icc (hs.mem_Icc _).1 (hs.mem_Icc _).2
    have hp_j : ∀ᵐ t, t ∈ uIoc (s j.castSucc) (s j.succ) →
        HasDerivAt p (-(p t).comp (A j t)) t := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hp.2.2 j)] with t ht hmem
      exact ht (Ioc_subset_Icc_self (uIoc_of_le hle ▸ hmem))
    have hz_j : ∀ᵐ t, t ∈ uIoc (s j.castSucc) (s j.succ) →
        HasDerivAt z (A j t (z t) + g j t) t := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hz.2.2 j)] with t ht hmem
      exact ht (Ioc_subset_Icc_self (uIoc_of_le hle ▸ hmem))
    rw [dual_pairing_sub_eq_integral (hp_ab.mono hsub) (hz_ab.mono hsub) hp_j hz_j]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      simp only [neg_apply, ContinuousLinearMap.comp_apply, map_add]; ring
  rw [← hs.zero_eq, ← hs.last_eq, ← sum_subinterval_sub_eq (fun t ↦ p t (z t)) s]
  exact Finset.sum_congr rfl fun j _ ↦ hcell j
/-- **Homogeneous switched adjoint conservation (`p(b) z(b) = p(a) z(a)`).** -/
theorem switched_dual_pairing_sub_eq_zero {k : ℕ} {a b : ℝ}
    {s : Fin (k + 2) → ℝ} {A : Fin (k + 1) → ℝ → E →L[ℝ] E}
    {z₀ : E} {z : ℝ → E} {p_T : E →L[ℝ] ℝ} {p : ℝ → (E →L[ℝ] ℝ)}
    (hs : IsOrderedPartition a b s)
    (hz : IsSwitchedLinearIVPSol s A (fun _ _ ↦ 0) z₀ z)
    (hp : IsSwitchedDualCostateSol s A p_T p) :
    p b (z b) - p a (z a) = 0 := by
  rw [switched_dual_pairing_sub_eq_sum_integral hs hz hp]; simp
end SwitchedLinearAndCostate

section Witnesses
/-- Positive witness for `IsSwitchedLinearIVPSol` on `ℝ`. -/
theorem witness_isSwitchedLinearIVPSol_id :
    IsSwitchedLinearIVPSol (uniformSwitchSchedule 0 1)
      (fun _ _ ↦ (0 : ℝ →L[ℝ] ℝ)) (fun _ _ ↦ (1 : ℝ)) (0 : ℝ) (fun t : ℝ ↦ t) :=
  ⟨LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval,
   by simp, fun _ ↦ Eventually.of_forall fun t ↦ by simpa using hasDerivAt_id' t⟩
/-- Negative witness for `IsSwitchedLinearIVPSol` on `ℝ`. -/
theorem witness_not_isSwitchedLinearIVPSol_const_one :
    ¬ IsSwitchedLinearIVPSol (uniformSwitchSchedule 0 1)
      (fun _ _ ↦ (0 : ℝ →L[ℝ] ℝ)) (fun _ _ ↦ (1 : ℝ)) (0 : ℝ) (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro h; have h0 := h.2.1; norm_num at h0
/-- Positive witness for `IsSwitchedDualCostateSol` on `ℝ`. -/
theorem witness_isSwitchedDualCostateSol_const :
    IsSwitchedDualCostateSol (uniformSwitchSchedule 0 1)
      (fun _ _ ↦ (0 : ℝ →L[ℝ] ℝ)) (ContinuousLinearMap.id ℝ ℝ)
      (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ) :=
  ⟨(LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval, rfl,
   fun _ ↦ Eventually.of_forall fun t ↦ by
    simpa only [ContinuousLinearMap.comp_zero, neg_zero] using
      hasDerivAt_const t (ContinuousLinearMap.id ℝ ℝ)⟩
/-- Negative witness for `IsSwitchedDualCostateSol` on `ℝ`. -/
theorem witness_not_isSwitchedDualCostateSol_zero :
    ¬ IsSwitchedDualCostateSol (uniformSwitchSchedule 0 1)
      (fun _ _ ↦ (0 : ℝ →L[ℝ] ℝ)) (ContinuousLinearMap.id ℝ ℝ)
      (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) := by
  intro h; have hterm := DFunLike.congr_fun h.2.1 (1 : ℝ); norm_num at hterm
end Witnesses

end Papers.arxiv_2011_10022
