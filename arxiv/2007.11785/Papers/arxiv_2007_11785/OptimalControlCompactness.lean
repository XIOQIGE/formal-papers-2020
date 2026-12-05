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

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Papers.arxiv_2007_11785.KPPHConvergence

import Mathlib.Analysis.Convex.Uniform
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Sequential Compactness and Direct Method for KPPH Controls

Establishes the Hilbert-space weak sequential compactness, weak lower semicontinuity, and direct
minimization framework used in `arXiv:2007.11785v1` for both the `N`-mode spectral Galerkin optimal
control problem (eq. (3.12)) and the full controlled KPPH optimal control problem
(Remark 2.1):

1. **Orthonormal coordinate extraction & weak sequential compactness**: extracts `V_ad`
   coordinates from admissible spatial controls in `U_ad`, proves weak sequential compactness of
   `admissibleCoeffControls τ T C` in `L²(Icc τ T; ℝ^K)` via reflexivity and Eberlein–Šmulian
   sequential compactness, establishes convergence of weighted interval integrals, and proves
   weak lower semicontinuity of the quadratic control effort.
2. **Direct-method minimization schema**: given any solution map `u ↦ sol u` satisfying continuity
   on `[τ, T]`, a.e.-control congruence, and weak-to-strong uniform convergence along weakly
   convergent sequences in `V_ad`, produces a minimizer `u* ∈ U_ad` of `kpphCost τ T κ pTarget`.

## Main declarations

- **Weak compactness & effort LSC**: `zero_mem_admissibleValueSet`, `zero_mem_admissibleControls`,
  `zero_mem_admissibleCoeffControls`, `shiftControl_mem_admissibleCoeffControls_iff`,
  `exists_admissibleCoeffControls_ae_eq_controlSynthesisMap`,
  `tendsto_integral_mul_coord_of_weak_tendsto`,
  `eventually_integral_norm_sq_sub_le_of_weak_tendsto`,
  `exists_weak_subseq_admissibleCoeffControls`.
- **Direct minimization & time-shift helpers**: `shiftControl_ae_eq`,
  `intervalIntegrable_congr_ae_of_le`, `exists_min_kpphCost_of_weak_to_strong`.

## Source correspondence

`arXiv:2007.11785v1` (`KPP_optimal_control_arXiv.tex`):

- Section 2.3, eq. (2.18), Remark 2.1 (lines 438–457).
- Section 3.1, eq. (3.11), eq. (3.12) (lines 570–577).

-/

public section

noncomputable section

namespace Papers.arxiv_2007_11785

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

private lemma isFiniteMeasure_restrict_Icc_opt (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Icc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

private lemma measurePreserving_shift_Icc_Icc (τ T : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ s + τ)
      (volume.restrict (Icc 0 (T - τ))) (volume.restrict (Icc τ T)) := by
  have hpre : (fun s : ℝ ↦ s + τ) ⁻¹' Icc τ T = Icc 0 (T - τ) := by
    ext s; simp only [mem_preimage, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hrest := (MeasureTheory.measurePreserving_add_right volume τ).restrict_preimage_emb
    (measurableEmbedding_addRight τ) (Icc τ T)
  rwa [hpre] at hrest

private lemma measurePreserving_shift_Icc_Icc_inv (τ T : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ t + (-τ))
      (volume.restrict (Icc τ T)) (volume.restrict (Icc 0 (T - τ))) := by
  have hpre : (fun t : ℝ ↦ t + (-τ)) ⁻¹' Icc 0 (T - τ) = Icc τ T := by
    ext t; simp only [mem_preimage, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hrest := (MeasureTheory.measurePreserving_add_right volume (-τ)).restrict_preimage_emb
    (measurableEmbedding_addRight (-τ)) (Icc 0 (T - τ))
  rwa [hpre] at hrest

/-- Congruence of `IntervalIntegrable` on `[a, b]` (`a ≤ b`) under `Icc a b`-a.e. equality. -/
theorem intervalIntegrable_congr_ae_of_le {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → E} (hf : IntervalIntegrable f volume a b)
    (heq : f =ᵐ[volume.restrict (Icc a b)] g) : IntervalIntegrable g volume a b := by
  refine ⟨hf.1.congr_fun_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self heq), ?_⟩
  rw [Ioc_eq_empty (not_lt.mpr hab)]
  exact integrableOn_empty

/-- Almost-everywhere equality on `Icc τ T` is preserved by `shiftControl τ` onto
`Icc 0 (T - τ)`. -/
theorem shiftControl_ae_eq {V : Type*} {τ T : ℝ} {u₁ u₂ : ℝ → V}
    (hu : u₁ =ᵐ[volume.restrict (Icc τ T)] u₂) :
    shiftControl τ u₁ =ᵐ[volume.restrict (Icc 0 (T - τ))] shiftControl τ u₂ := by
  have ha := (measurePreserving_shift_Icc_Icc τ T).quasiMeasurePreserving.ae hu
  filter_upwards [ha] with s hs
  exact hs

/-! ### Section 1: Coordinate Extraction, Weak Sequential Compactness, and Weak LSC -/

section WeakCompactness

variable {d K : ℕ}

/-- The zero vector belongs to `admissibleValueSet` whenever all control bounds `C j` are
nonnegative. -/
theorem zero_mem_admissibleValueSet {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))} {hmeas : ∀ j, MeasurableSet (Λ j)}
    {hfin : ∀ j, volume (Λ j) ≠ ⊤} {C : Fin K → ℝ} (hC : ∀ j, 0 ≤ C j) :
    (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∈
      admissibleValueSet Ω Λ hmeas hfin C :=
  mem_admissibleValueSet_iff.mpr ⟨0, fun j ↦ ⟨le_rfl, hC j⟩, by simp⟩

/-- The identically zero control belongs to `admissibleControls` whenever all bounds `C j` are
nonnegative. -/
theorem zero_mem_admissibleControls {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))} {hmeas : ∀ j, MeasurableSet (Λ j)}
    {hfin : ∀ j, volume (Λ j) ≠ ⊤} {τ T : ℝ} {C : Fin K → ℝ} (hC : ∀ j, 0 ≤ C j) :
    (fun _ : ℝ ↦ (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) ∈
      admissibleControls Ω Λ hmeas hfin τ T C :=
  ⟨MemLp.zero, Filter.Eventually.of_forall fun _ ↦ zero_mem_admissibleValueSet hC⟩

/-- The identically zero coefficient curve belongs to `admissibleCoeffControls` whenever all bounds
`C j` are nonnegative. -/
theorem zero_mem_admissibleCoeffControls {τ T : ℝ} {C : Fin K → ℝ} (hC : ∀ j, 0 ≤ C j) :
    (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin K))) ∈ admissibleCoeffControls τ T C :=
  ⟨MemLp.zero, Filter.Eventually.of_forall fun _ j ↦ ⟨le_rfl, hC j⟩⟩

/-- Time-shift equivalence for `admissibleCoeffControls` between `[τ, T]` and `[0, T - τ]`. -/
theorem shiftControl_mem_admissibleCoeffControls_iff {τ T : ℝ} {C : Fin K → ℝ}
    {Γ : ℝ → EuclideanSpace ℝ (Fin K)} :
    Γ ∈ admissibleCoeffControls τ T C ↔
      shiftControl τ Γ ∈ admissibleCoeffControls 0 (T - τ) C := by
  have hmp := measurePreserving_shift_Icc_Icc τ T
  have hmp_inv := measurePreserving_shift_Icc_Icc_inv τ T
  rw [mem_admissibleCoeffControls_iff, mem_admissibleCoeffControls_iff]
  constructor
  · rintro ⟨hmem, hae⟩
    exact ⟨hmem.comp_measurePreserving hmp, hmp.quasiMeasurePreserving.ae hae⟩
  · rintro ⟨hmem, hae⟩
    have hcomp_eq : (shiftControl τ Γ) ∘ (fun t : ℝ ↦ t + (-τ)) = Γ := by
      funext t; simp [shiftControl_apply]
    refine ⟨by simpa only [hcomp_eq] using hmem.comp_measurePreserving hmp_inv, ?_⟩
    filter_upwards [hmp_inv.quasiMeasurePreserving.ae hae] with t ht
    simpa [shiftControl_apply] using ht

/-- Orthonormal coordinate extraction: every admissible spatial control `u ∈ U_ad` on pairwise
disjoint positive-measure measurable subdomains `Λ_j ⊆ Ω` admits a coefficient curve `Γ ∈ V_ad`
whose synthesis equals `u` a.e. on `[τ, T]` with identical pointwise squared norm. -/
theorem exists_admissibleCoeffControls_ae_eq_controlSynthesisMap
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))} {hmeas : ∀ j, MeasurableSet (Λ j)}
    {hfin : ∀ j, volume (Λ j) ≠ ⊤} (hsub : ∀ j, Λ j ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hpos : ∀ j, 0 < volume.real (Λ j)) (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    {τ T : ℝ} {C : Fin K → ℝ}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : u ∈ admissibleControls Ω Λ hmeas hfin τ T C) :
    ∃ Γ ∈ admissibleCoeffControls τ T C,
      (∀ᵐ t ∂volume.restrict (Icc τ T),
        controlSynthesisMap Ω Λ hmeas hfin (WithLp.ofLp (Γ t)) = u t) ∧
      (∀ᵐ t ∂volume.restrict (Icc τ T), ‖u t‖ ^ 2 = ‖Γ t‖ ^ 2) := by
  let φ : Fin K → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun j ↦ controlBasisLp Ω (Λ j) (hmeas j) (hfin j)
  have horth : Orthonormal ℝ φ := orthonormal_controlBasisLp hmeas hsub hfin hpos hdisj
  let L : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      EuclideanSpace ℝ (Fin K) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin K ↦ ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin K ↦ innerSL ℝ (φ j))
  let Γ : ℝ → EuclideanSpace ℝ (Fin K) := fun t ↦ L (u t)
  have hΓ_mem : MemLp Γ 2 (volume.restrict (Icc τ T)) := L.comp_memLp' hu.1
  have hcoord : ∀ ψ ∈ admissibleValueSet Ω Λ hmeas hfin C,
      (∀ j : Fin K, (L ψ) j ∈ Icc 0 (C j)) ∧
      controlSynthesisMap Ω Λ hmeas hfin (WithLp.ofLp (L ψ)) = ψ := by
    intro ψ hψ
    obtain ⟨b, hb, rfl⟩ := mem_admissibleValueSet_iff.mp hψ
    have hL_eq : ∀ j : Fin K, (L (∑ i : Fin K, b i • φ i)) j = b j := fun j ↦ by
      change ⟪φ j, ∑ i : Fin K, b i • φ i⟫_ℝ = b j
      rw [inner_sum]
      rw [Finset.sum_eq_single j]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, horth.1 j, one_pow, mul_one]
      · intro i _ hij
        rw [real_inner_smul_right, horth.2 hij.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    refine ⟨fun j ↦ by rw [hL_eq j]; exact hb j, ?_⟩
    rw [controlSynthesisMap_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [show (WithLp.ofLp (L _)) j = b j from hL_eq j]
  have hΓ_adm : Γ ∈ admissibleCoeffControls τ T C :=
    ⟨hΓ_mem, hu.2.mono fun t ht ↦ (hcoord (u t) ht).1⟩
  refine ⟨Γ, hΓ_adm, hu.2.mono fun t ht ↦ (hcoord (u t) ht).2, ?_⟩
  filter_upwards [hu.2] with t ht
  rw [← (hcoord (u t) ht).2, controlSynthesisMap_apply,
    norm_sum_smul_controlBasisLp_sq hmeas hsub hfin hpos hdisj, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, Γ]

/-- Squared `L²` norm of a `MemLp` curve on `Icc τ T` equals the interval integral of its
pointwise squared norm when `τ ≤ T`. -/
private lemma norm_toLp_sq_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {τ T : ℝ} (hτT : τ ≤ T) {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Icc τ T))) :
    ‖hf.toLp f‖ ^ 2 = ∫ t in τ..T, ‖f t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun t ↦ ⟪(hf.toLp f : ℝ → E) t, (hf.toLp f : ℝ → E) t⟫_ℝ)
      =ᵐ[volume.restrict (Icc τ T)] fun t ↦ ‖f t‖ ^ 2 := by
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht, real_inner_self_eq_norm_sq]
  rw [integral_congr_ae hae, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτT]

/-- Convergence of weighted interval integrals along a weakly convergent sequence in
`L²(Icc τ T; ℝ^K)`. -/
theorem tendsto_integral_mul_coord_of_weak_tendsto {τ T : ℝ}
    {Γ : ℕ → ℝ → EuclideanSpace ℝ (Fin K)} {ΓStar : ℝ → EuclideanSpace ℝ (Fin K)}
    (hΓ : ∀ n, MemLp (Γ n) 2 (volume.restrict (Icc τ T)))
    (hΓStar : MemLp ΓStar 2 (volume.restrict (Icc τ T)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ ((hΓ n).toLp (Γ n))) atTop
      (𝓝 (toWeakSpace ℝ _ (hΓStar.toLp ΓStar))))
    {a b : ℝ} (ha : a ∈ Icc τ T) (hb : b ∈ Icc τ T) (hab : a ≤ b)
    (j : Fin K) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) :
    Tendsto (fun n ↦ ∫ s in a..b, w s * Γ n s j) atTop (𝓝 (∫ s in a..b, w s * ΓStar s j)) := by
  have := isFiniteMeasure_restrict_Icc_opt τ T
  have hsub : Icc a b ⊆ Icc τ T := Icc_subset_Icc ha.1 hb.2
  let ej : EuclideanSpace ℝ (Fin K) := EuclideanSpace.single j (1 : ℝ)
  have hej_norm : ‖ej‖ = 1 := by
    have hsq : ‖ej‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left, starRingEnd_apply,
        star_one, one_mul]
      simp [ej]
    nlinarith [norm_nonneg ej]
  let ψ : ℝ → EuclideanSpace ℝ (Fin K) := (Icc a b).indicator fun s ↦ w s • ej
  have hψ_mem : MemLp ψ 2 (volume.restrict (Icc τ T)) := by
    obtain ⟨B, hB⟩ := isCompact_Icc (a := a) (b := b) |>.exists_bound_of_continuousOn hw
    have hmeas : AEStronglyMeasurable ψ (volume.restrict (Icc τ T)) := by
      rw [aestronglyMeasurable_indicator_iff measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left hsub]
      exact (hw.aestronglyMeasurable measurableSet_Icc).smul aestronglyMeasurable_const
    refine MemLp.of_bound hmeas (max B 0) ?_
    filter_upwards with s
    dsimp only [ψ]
    by_cases hs : s ∈ Icc a b
    · rw [Set.indicator_of_mem hs, norm_smul, hej_norm, mul_one]
      exact (hB s hs).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hs, norm_zero]
      exact le_max_right _ _
  let ψLp := hψ_mem.toLp ψ
  have hinner_eq : ∀ {f : ℝ → EuclideanSpace ℝ (Fin K)}
      (hf : MemLp f 2 (volume.restrict (Icc τ T))),
      ⟪ψLp, hf.toLp f⟫_ℝ = ∫ s in a..b, w s * f s j := by
    intro f hf
    rw [L2.inner_def]
    have hae : (fun s ↦ ⟪(ψLp : ℝ → EuclideanSpace ℝ (Fin K)) s,
          (hf.toLp f : ℝ → EuclideanSpace ℝ (Fin K)) s⟫_ℝ)
        =ᵐ[volume.restrict (Icc τ T)]
        (Icc a b).indicator (fun s ↦ w s * f s j) := by
      filter_upwards [hψ_mem.coeFn_toLp, hf.coeFn_toLp] with s hψs hfs
      rw [hψs, hfs]
      dsimp only [ψ]
      by_cases hs : s ∈ Icc a b
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, real_inner_smul_left,
          EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, inner_zero_left]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left hsub,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (innerSL ℝ ψLp)
  simpa only [innerSL_apply_apply, hinner_eq] using heval

/-- Weak lower semicontinuity of the quadratic `L²` control effort along a weakly convergent
sequence in `L²(Icc τ T; ℝ^K)`. -/
theorem eventually_integral_norm_sq_sub_le_of_weak_tendsto {τ T : ℝ} (hτT : τ ≤ T)
    {Γ : ℕ → ℝ → EuclideanSpace ℝ (Fin K)} {ΓStar : ℝ → EuclideanSpace ℝ (Fin K)}
    (hΓ : ∀ n, MemLp (Γ n) 2 (volume.restrict (Icc τ T)))
    (hΓStar : MemLp ΓStar 2 (volume.restrict (Icc τ T)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ ((hΓ n).toLp (Γ n))) atTop
      (𝓝 (toWeakSpace ℝ _ (hΓStar.toLp ΓStar))))
    {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (∫ t in τ..T, ‖ΓStar t‖ ^ 2) - η ≤ ∫ t in τ..T, ‖Γ n t‖ ^ 2 := by
  let gStar := hΓStar.toLp ΓStar
  have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (innerSL ℝ gStar)
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp heval) (η / 2) (half_pos hη)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  let gn := (hΓ n).toLp (Γ n)
  have hdist := hn₀ n hn
  rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, Real.dist_eq] at hdist
  have hclose : ‖gStar‖ ^ 2 - η / 2 ≤ ⟪gStar, gn⟫_ℝ := by
    have hab := (abs_lt.mp hdist).1
    linarith
  have hsq : 0 ≤ ‖gn - gStar‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_comm gStar gn] at hsq
  rw [← norm_toLp_sq_eq_intervalIntegral hτT (hΓ n),
    ← norm_toLp_sq_eq_intervalIntegral hτT hΓStar]
  dsimp only [gn, gStar] at hclose hsq ⊢
  linarith

/-- Weak sequential compactness of `admissibleCoeffControls τ T C` in `L²(Icc τ T; ℝ^K)`,
delivering a weakly convergent subsequence whose limit remains admissible, together with weak
lower semicontinuity of the quadratic effort and convergence of weighted interval integrals. -/
theorem exists_weak_subseq_admissibleCoeffControls {τ T : ℝ} (hτT : τ ≤ T) {C : Fin K → ℝ}
    {Γ : ℕ → ℝ → EuclideanSpace ℝ (Fin K)} (hΓ : ∀ n, Γ n ∈ admissibleCoeffControls τ T C) :
    ∃ (ΓStar : ℝ → EuclideanSpace ℝ (Fin K)) (hΓStar : ΓStar ∈ admissibleCoeffControls τ T C)
      (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ _ ((hΓ (φ n)).1.toLp (Γ (φ n)))) atTop
        (𝓝 (toWeakSpace ℝ _ (hΓStar.1.toLp ΓStar))) ∧
      (∀ η > 0, ∃ n₀, ∀ n ≥ n₀,
        (∫ t in τ..T, ‖ΓStar t‖ ^ 2) - η ≤ ∫ t in τ..T, ‖Γ (φ n) t‖ ^ 2) ∧
      (∀ (j : Fin K) (a b : ℝ), a ∈ Icc τ T → b ∈ Icc τ T → a ≤ b →
        ∀ w : ℝ → ℝ, ContinuousOn w (Icc a b) →
          Tendsto (fun n ↦ ∫ s in a..b, w s * Γ (φ n) s j) atTop
            (𝓝 (∫ s in a..b, w s * ΓStar s j))) := by
  have := isFiniteMeasure_restrict_Icc_opt τ T
  let μI := volume.restrict (Icc τ T)
  let E := Lp (EuclideanSpace ℝ (Fin K)) 2 μI
  let g : ℕ → E := fun n ↦ (hΓ n).1.toLp (Γ n)
  let R : ℝ := Real.sqrt ((T - τ) * ∑ j : Fin K, (C j) ^ 2)
  have hg_ball : ∀ n, g n ∈ Metric.closedBall (0 : E) R := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖g n‖ ^ 2 ≤ (T - τ) * ∑ j : Fin K, (C j) ^ 2 := by
      rw [norm_toLp_sq_eq_intervalIntegral hτT (hΓ n).1, intervalIntegral.integral_of_le hτT,
        ← integral_Icc_eq_integral_Ioc]
      have hconst : (T - τ) * ∑ j : Fin K, (C j) ^ 2 =
          ∫ _t in Icc τ T, (∑ j : Fin K, (C j) ^ 2) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hτT]
      rw [hconst]
      refine integral_mono_ae ((hΓ n).1.norm.integrable_sq)
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
      filter_upwards [(hΓ n).2] with t ht
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      exact pow_le_pow_left₀ (ht j).1 (ht j).2 2
    exact Real.le_sqrt_of_sq_le hsq
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 R
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp
  obtain ⟨y, hy_mem, φ, hφ_mono, hφ_tend⟩ := hseq (x := fun n ↦ toWeakSpace ℝ E (g n))
    fun n ↦ ⟨g n, hg_ball n, rfl⟩
  obtain ⟨gStar, _, rfl⟩ := hy_mem
  let ΓStar : ℝ → EuclideanSpace ℝ (Fin K) := fun t ↦ (gStar : ℝ → EuclideanSpace ℝ (Fin K)) t
  have hΓStar_mem : MemLp ΓStar 2 μI := Lp.memLp gStar
  have htoLp_eq : hΓStar_mem.toLp ΓStar = gStar := Lp.toLp_coeFn gStar hΓStar_mem
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ E (g (φ n))) atTop
      (𝓝 (toWeakSpace ℝ E (hΓStar_mem.toLp ΓStar))) := by
    rwa [htoLp_eq]
  have hbox_j : ∀ j : Fin K, ∀ᵐ t ∂μI, ΓStar t j ∈ Icc 0 (C j) := by
    intro j
    let ej : EuclideanSpace ℝ (Fin K) := EuclideanSpace.single j (1 : ℝ)
    have hset_int : ∀ (A : Set ℝ) (hA : MeasurableSet A),
        (0 : ℝ) ≤ ∫ t in A, ΓStar t j ∂μI ∧
          ∫ t in A, ΓStar t j ∂μI ≤ ∫ _t in A, C j ∂μI := by
      intro A hA
      let ψA : E := indicatorConstLp 2 hA (measure_ne_top μI A) ej
      have hinner_A : ∀ h : E,
          ⟪ψA, h⟫_ℝ = ∫ t in A, (h : ℝ → EuclideanSpace ℝ (Fin K)) t j ∂μI := by
        intro h
        rw [L2.inner_def]
        have hae : (fun t ↦ ⟪(ψA : ℝ → EuclideanSpace ℝ (Fin K)) t,
              (h : ℝ → EuclideanSpace ℝ (Fin K)) t⟫_ℝ)
            =ᵐ[μI] A.indicator (fun t ↦ (h : ℝ → EuclideanSpace ℝ (Fin K)) t j) := by
          filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := μI)
            (hs := hA) (hμs := measure_ne_top μI A) (c := ej)] with t ht
          rw [ht]
          by_cases htA : t ∈ A
          · rw [Set.indicator_of_mem htA, Set.indicator_of_mem htA,
              EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
          · rw [Set.indicator_of_notMem htA, Set.indicator_of_notMem htA, inner_zero_left]
        rw [integral_congr_ae hae, integral_indicator hA]
      have htend := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hφ_tend)
        (innerSL ℝ ψA)
      simp only [innerSL_apply_apply, hinner_A] at htend
      have hnn : ∀ n, (0 : ℝ) ≤ ∫ t in A, (g (φ n) : ℝ → EuclideanSpace ℝ (Fin K)) t j ∂μI := by
        intro n
        refine setIntegral_nonneg_of_ae ?_
        filter_upwards [(hΓ (φ n)).1.coeFn_toLp, (hΓ (φ n)).2] with t hteq htb
        rw [hteq]
        exact (htb j).1
      have hle : ∀ n, (∫ t in A, (g (φ n) : ℝ → EuclideanSpace ℝ (Fin K)) t j ∂μI) ≤
          ∫ _t in A, C j ∂μI := by
        intro n
        have hint_n : IntegrableOn (fun t ↦ (g (φ n) : ℝ → EuclideanSpace ℝ (Fin K)) t j) A μI := by
          have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp'
            (Lp.memLp (g (φ n)))).integrable one_le_two
          exact hcomp.integrableOn
        refine setIntegral_mono_ae_restrict hint_n
          (integrableOn_const (hs := measure_ne_top μI A)) ?_
        filter_upwards [ae_restrict_of_ae ((hΓ (φ n)).1.coeFn_toLp),
          ae_restrict_of_ae ((hΓ (φ n)).2)] with t hteq htb
        rw [hteq]
        exact (htb j).2
      exact ⟨ge_of_tendsto' htend hnn, le_of_tendsto' htend hle⟩
    have hint_star : Integrable (fun t ↦ ΓStar t j) μI :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hΓStar_mem).integrable one_le_two
    have h0 : (0 : ℝ → ℝ) ≤ᵐ[μI] fun t ↦ ΓStar t j :=
      ae_nonneg_of_forall_setIntegral_nonneg hint_star fun A hA _ ↦ (hset_int A hA).1
    have h1 : (fun t ↦ ΓStar t j) ≤ᵐ[μI] fun _ ↦ C j :=
      ae_le_of_forall_setIntegral_le hint_star (integrable_const (C j))
        fun A hA _ ↦ (hset_int A hA).2
    filter_upwards [h0, h1] with t ht0 ht1
    exact ⟨ht0, ht1⟩
  have hΓStar_adm : ΓStar ∈ admissibleCoeffControls τ T C :=
    ⟨hΓStar_mem, ae_all_iff.mpr hbox_j⟩
  refine ⟨ΓStar, hΓStar_adm, φ, hφ_mono, hweak,
    fun η hη ↦ eventually_integral_norm_sq_sub_le_of_weak_tendsto hτT
      (fun n ↦ (hΓ (φ n)).1) hΓStar_adm.1 hweak hη,
    fun j a b ha hb hab w hw ↦ tendsto_integral_mul_coord_of_weak_tendsto
      (fun n ↦ (hΓ (φ n)).1) hΓStar_adm.1 hweak ha hb hab j hw⟩

/-- Direct-method minimization schema for `kpphCost`: any solution map `sol` that is continuous
on `[τ, T]`, invariant under `[τ, T]`-a.e. control changes, and weak-to-strong uniformly continuous
along weakly convergent sequences in `admissibleCoeffControls τ T C` admits an optimal synthesized
control minimizing `kpphCost τ T κ pTarget` over `admissibleControls Ω Λ hmeas hfin τ T C`. -/
theorem exists_min_kpphCost_of_weak_to_strong {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))} {hmeas : ∀ j, MeasurableSet (Λ j)}
    {hfin : ∀ j, volume (Λ j) ≠ ⊤} (hsub : ∀ j, Λ j ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hpos : ∀ j, 0 < volume.real (Λ j)) (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    {τ T κ : ℝ} (hτT : τ ≤ T) (hκ : 0 ≤ κ) {C : Fin K → ℝ} (hC : ∀ j, 0 ≤ C j)
    (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (sol : (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hsol_cont : ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C, ContinuousOn (sol u) (Icc τ T))
    (hsol_congr : ∀ {u₁ u₂},
      u₁ ∈ admissibleControls Ω Λ hmeas hfin τ T C →
      u₂ ∈ admissibleControls Ω Λ hmeas hfin τ T C →
      u₁ =ᵐ[volume.restrict (Icc τ T)] u₂ → EqOn (sol u₁) (sol u₂) (Icc τ T))
    (hsol_weak : ∀ (Γ : ℕ → ℝ → EuclideanSpace ℝ (Fin K)) (ΓStar : ℝ → EuclideanSpace ℝ (Fin K))
      (hΓ : ∀ n, Γ n ∈ admissibleCoeffControls τ T C)
      (hΓStar : ΓStar ∈ admissibleCoeffControls τ T C),
      Tendsto (fun n ↦ toWeakSpace ℝ _ ((hΓ n).1.toLp (Γ n))) atTop
        (𝓝 (toWeakSpace ℝ _ (hΓStar.1.toLp ΓStar))) →
      Tendsto (fun n ↦
        ⨆ t : Icc τ T,
          ‖sol (fun s ↦ controlSynthesisMap Ω Λ hmeas hfin (WithLp.ofLp (Γ n s))) t.1 -
            sol (fun s ↦ controlSynthesisMap Ω Λ hmeas hfin (WithLp.ofLp (ΓStar s))) t.1‖)
        atTop (𝓝 0)) :
    ∃ ΓStar ∈ admissibleCoeffControls τ T C,
      let uStar := fun t ↦ controlSynthesisMap Ω Λ hmeas hfin (WithLp.ofLp (ΓStar t))
      uStar ∈ admissibleControls Ω Λ hmeas hfin τ T C ∧
      ∀ v ∈ admissibleControls Ω Λ hmeas hfin τ T C,
        kpphCost τ T κ pTarget (sol uStar) uStar ≤ kpphCost τ T κ pTarget (sol v) v := by
  let U_ad := admissibleControls Ω Λ hmeas hfin τ T C
  let synth : (ℝ → EuclideanSpace ℝ (Fin K)) →
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun Γ t ↦ controlSynthesisMap Ω Λ hmeas hfin (WithLp.ofLp (Γ t))
  let J : (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) → ℝ :=
    fun u ↦ kpphCost τ T κ pTarget (sol u) u
  have hJ_nn : ∀ u, 0 ≤ J u := fun u ↦ by
    dsimp only [J]; rw [kpphCost_def]
    have h1 : 0 ≤ ∫ t in τ..T, ‖sol u t - pTarget‖ ^ 2 :=
      intervalIntegral.integral_nonneg hτT fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ t in τ..T, ‖u t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hτT fun _ _ ↦ sq_nonneg _
    positivity
  have hJ_ne : (J '' U_ad).Nonempty := ⟨J 0, 0, zero_mem_admissibleControls hC, rfl⟩
  have hJ_bdd : BddBelow (J '' U_ad) := ⟨0, by rintro _ ⟨u, _, rfl⟩; exact hJ_nn u⟩
  let J_inf : ℝ := sInf (J '' U_ad)
  have hmin_seq : ∀ n : ℕ, ∃ u ∈ U_ad, J u < J_inf + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : J_inf < J_inf + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨y, ⟨u, hu, rfl⟩, hy⟩ := (csInf_lt_iff hJ_bdd hJ_ne).mp hlt
    exact ⟨u, hu, hy⟩
  choose u_seq hu_seq hJ_seq using hmin_seq
  have hex_Γ : ∀ n : ℕ, ∃ Γ ∈ admissibleCoeffControls τ T C,
      (∀ᵐ t ∂volume.restrict (Icc τ T), synth Γ t = u_seq n t) := fun n ↦ by
    obtain ⟨Γ, hΓ, hae, _⟩ :=
      exists_admissibleCoeffControls_ae_eq_controlSynthesisMap hsub hpos hdisj (hu_seq n)
    exact ⟨Γ, hΓ, hae⟩
  choose Γ_seq hΓ_seq hae_Γ using hex_Γ
  have hsynth_eq_J : ∀ n, J (synth (Γ_seq n)) = J (u_seq n) := fun n ↦ by
    have hs_mem : synth (Γ_seq n) ∈ U_ad :=
      controlSynthesisMap_comp_mem_admissibleControls hmeas hfin (hΓ_seq n)
    have hy_eq : EqOn (sol (synth (Γ_seq n))) (sol (u_seq n)) (Icc τ T) :=
      hsol_congr hs_mem (hu_seq n) (hae_Γ n)
    dsimp only [J]; rw [kpphCost_def, kpphCost_def]
    have hI1 : ∫ t in τ..T, ‖sol (synth (Γ_seq n)) t - pTarget‖ ^ 2 =
        ∫ t in τ..T, ‖sol (u_seq n) t - pTarget‖ ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hτT] at ht; rw [hy_eq ht]
    have hI2 : ∫ t in τ..T, ‖synth (Γ_seq n) t‖ ^ 2 = ∫ t in τ..T, ‖u_seq n t‖ ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      have hIoc := (ae_restrict_iff' measurableSet_Ioc).mp
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (hae_Γ n))
      rw [uIoc_of_le hτT]
      exact hIoc.mono fun _ ht hm ↦ by rw [ht hm]
    rw [hI1, hI2]
  obtain ⟨ΓStar, hΓStar, φ, hφ_mono, hweak, hlsc, -⟩ :=
    exists_weak_subseq_admissibleCoeffControls hτT hΓ_seq
  let uStar : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := synth ΓStar
  have huStar : uStar ∈ U_ad := controlSynthesisMap_comp_mem_admissibleControls hmeas hfin hΓStar
  refine ⟨ΓStar, hΓStar, huStar, fun v hv ↦ ?_⟩
  have hJ_le_v : J_inf ≤ J v := csInf_le hJ_bdd ⟨v, hv, rfl⟩
  suffices hstar_le : J uStar ≤ J_inf from hstar_le.trans hJ_le_v
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hunif := hsol_weak (fun n ↦ Γ_seq (φ n)) ΓStar (fun n ↦ hΓ_seq (φ n)) hΓStar hweak
  let yStar := sol uStar
  let y_sub := fun n ↦ sol (synth (Γ_seq (φ n)))
  have hyStar_cont : ContinuousOn yStar (Icc τ T) := hsol_cont uStar huStar
  obtain ⟨B_y, hB_y⟩ := (isCompact_Icc (a := τ) (b := T)).exists_bound_of_continuousOn
    (hyStar_cont.sub (continuousOn_const (c := pTarget)))
  have hB_y_nn : 0 ≤ B_y := (norm_nonneg _).trans (hB_y τ (left_mem_Icc.mpr hτT))
  let d_sup : ℕ → ℝ := fun n ↦ ⨆ t : Icc τ T, ‖y_sub n t.1 - yStar t.1‖
  have hdiff_bdd : ∀ n, BddAbove (range fun t : Icc τ T ↦ ‖y_sub n t.1 - yStar t.1‖) := fun n ↦ by
    have : CompactSpace (Icc τ T) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hsub_mem : synth (Γ_seq (φ n)) ∈ U_ad :=
      controlSynthesisMap_comp_mem_admissibleControls hmeas hfin (hΓ_seq (φ n))
    have hcont_t : Continuous fun t : Icc τ T ↦ ‖y_sub n t.1 - yStar t.1‖ :=
      ((hsol_cont _ hsub_mem).sub hyStar_cont).norm.comp_continuous continuous_subtype_val
        fun t ↦ t.2
    exact (isCompact_range hcont_t).bddAbove
  have hd_nn : ∀ n, 0 ≤ d_sup n := fun n ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have htrack_err : ∀ n, (1 / 2 : ℝ) * (∫ t in τ..T, ‖yStar t - pTarget‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∫ t in τ..T, ‖y_sub n t - pTarget‖ ^ 2) +
        ((T - τ) / 2) * (2 * B_y + d_sup n) * d_sup n := fun n ↦ by
    have hi1 : IntervalIntegrable (fun t ↦ ‖yStar t - pTarget‖ ^ 2) volume τ T :=
      (((hyStar_cont.sub continuousOn_const).norm).pow 2).intervalIntegrable_of_Icc hτT
    have hi2 : IntervalIntegrable (fun t ↦ ‖y_sub n t - pTarget‖ ^ 2) volume τ T := by
      have hsub_mem : synth (Γ_seq (φ n)) ∈ U_ad :=
        controlSynthesisMap_comp_mem_admissibleControls hmeas hfin (hΓ_seq (φ n))
      exact ((((hsol_cont _ hsub_mem).sub continuousOn_const).norm).pow 2).intervalIntegrable_of_Icc
        hτT
    have hdiff_le : (∫ t in τ..T, ‖yStar t - pTarget‖ ^ 2) -
          (∫ t in τ..T, ‖y_sub n t - pTarget‖ ^ 2) ≤
        (T - τ) * (2 * B_y + d_sup n) * d_sup n := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hmono : (∫ t in τ..T, ‖yStar t - pTarget‖ ^ 2 - ‖y_sub n t - pTarget‖ ^ 2) ≤
          ∫ _t in τ..T, (2 * B_y + d_sup n) * d_sup n := by
        refine intervalIntegral.integral_mono_on hτT (hi1.sub hi2) intervalIntegrable_const
          fun t ht ↦ ?_
        have hle_d : ‖y_sub n t - yStar t‖ ≤ d_sup n := le_ciSup (hdiff_bdd n) ⟨t, ht⟩
        have hby : ‖yStar t - pTarget‖ ≤ B_y := hB_y t ht
        have hbn : ‖y_sub n t - pTarget‖ ≤ B_y + d_sup n := by
          calc ‖y_sub n t - pTarget‖
              = ‖(yStar t - pTarget) + (y_sub n t - yStar t)‖ := by congr 1; abel
            _ ≤ ‖yStar t - pTarget‖ + ‖y_sub n t - yStar t‖ := norm_add_le _ _
            _ ≤ B_y + d_sup n := add_le_add hby hle_d
        have hdiff_abs : |‖yStar t - pTarget‖ - ‖y_sub n t - pTarget‖| ≤ d_sup n := by
          have := abs_norm_sub_norm_le (yStar t - pTarget) (y_sub n t - pTarget)
          rw [show (yStar t - pTarget) - (y_sub n t - pTarget) = -(y_sub n t - yStar t) by abel,
            norm_neg] at this
          exact this.trans hle_d
        calc ‖yStar t - pTarget‖ ^ 2 - ‖y_sub n t - pTarget‖ ^ 2
            = (‖yStar t - pTarget‖ + ‖y_sub n t - pTarget‖) *
                (‖yStar t - pTarget‖ - ‖y_sub n t - pTarget‖) := by ring
          _ ≤ (‖yStar t - pTarget‖ + ‖y_sub n t - pTarget‖) * d_sup n :=
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans hdiff_abs) (by positivity)
          _ ≤ (2 * B_y + d_sup n) * d_sup n :=
              mul_le_mul_of_nonneg_right (by linarith) (hd_nn n)
      refine hmono.trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  have hlim_err : Tendsto (fun n ↦ ((T - τ) / 2) * (2 * B_y + d_sup n) * d_sup n) atTop (𝓝 0) := by
    have hd_lim : Tendsto d_sup atTop (𝓝 0) := hunif
    simpa only [add_zero, mul_zero] using
      ((tendsto_const_nhds.add hd_lim).const_mul ((T - τ) / 2)).mul hd_lim
  obtain ⟨n₁, hn₁⟩ := (Metric.tendsto_atTop.mp hlim_err) (ε / 3) (by positivity)
  have hsynth_norm : ∀ γ : ℝ → EuclideanSpace ℝ (Fin K),
      (∫ t in τ..T, ‖synth γ t‖ ^ 2) = ∫ t in τ..T, ‖γ t‖ ^ 2 := fun γ ↦
    intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [synth]
      rw [controlSynthesisMap_apply, norm_sum_smul_controlBasisLp_sq hmeas hsub hfin hpos hdisj,
        EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]
  have heffort_ev : ∃ n₂, ∀ n ≥ n₂,
      (κ / 2) * (∫ t in τ..T, ‖uStar t‖ ^ 2) ≤
        (κ / 2) * (∫ t in τ..T, ‖synth (Γ_seq (φ n)) t‖ ^ 2) + ε / 3 := by
    rcases eq_or_lt_of_le hκ with rfl | hκ_pos
    · exact ⟨0, fun n _ ↦ by simp only [zero_div, zero_mul, zero_add]; positivity⟩
    · obtain ⟨n₂, hn₂⟩ := hlsc (2 * ε / (3 * κ)) (by positivity)
      refine ⟨n₂, fun n hn ↦ ?_⟩
      rw [hsynth_norm ΓStar, hsynth_norm (Γ_seq (φ n))]
      have hmul := mul_le_mul_of_nonneg_left (hn₂ n hn) (by positivity : 0 ≤ κ / 2)
      have heq : (κ / 2) * (2 * ε / (3 * κ)) = ε / 3 := by field_simp [hκ_pos.ne']
      linarith
  obtain ⟨n₂, hn₂⟩ := heffort_ev
  obtain ⟨n₃, hn₃⟩ : ∃ n₃, 1 / ((φ n₃ : ℝ) + 1) < ε / 3 := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 3)
    refine ⟨m, ?_⟩
    have hm_le : (m : ℝ) + 1 ≤ (φ m : ℝ) + 1 := by
      have : m ≤ φ m := hφ_mono.id_le m
      exact_mod_cast Nat.succ_le_succ this
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hm_le) hm
  let n := max n₁ (max n₂ n₃)
  have h1 : ((T - τ) / 2) * (2 * B_y + d_sup n) * d_sup n < ε / 3 := by
    have hd := hn₁ n (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have h2 := hn₂ n ((le_max_left _ _).trans (le_max_right _ _))
  have h3 : J (synth (Γ_seq (φ n))) < J_inf + ε / 3 := by
    rw [hsynth_eq_J]
    have hphi_le : (φ n₃ : ℝ) + 1 ≤ (φ n : ℝ) + 1 := by
      have hn₃_le : n₃ ≤ n := (le_max_right _ _).trans (le_max_right _ _)
      exact_mod_cast Nat.succ_le_succ (hφ_mono.monotone hn₃_le)
    have hdiv : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((φ n₃ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hphi_le
    linarith [hJ_seq (φ n)]
  dsimp only [J] at h3 ⊢
  rw [kpphCost_def] at h3 ⊢
  linarith [htrack_err n]

end WeakCompactness

end Papers.arxiv_2007_11785
