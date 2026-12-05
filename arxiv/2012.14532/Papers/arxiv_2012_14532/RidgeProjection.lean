module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyang Lu, Dejan Slepcev,
   "Average-distance problem with curvature penalization for data parameterization: regularity
   of minimizers", arXiv:2012.14532v1, https://arxiv.org/abs/2012.14532. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/abs/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14532.LipschitzRegularity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Measure.Support

/-!
# Ridge Negligibility, Normal Hyperplanes, and Corollary 3.3

Metric projection properties from Section 3.3 of `arXiv:2012.14532v1`:

1. **Ridge Lebesgue-nullity (`volume_medialAxisCore_eq_zero`)**: For any subset `S ⊆ ℝ^d`, the
   distance function `x ↦ d(x, S)` is 1-Lipschitz and therefore differentiable Lebesgue-a.e. by
   Rademacher's theorem; at any differentiability point `x`, a nearest point `p ∈ Π_S(x)` with
   `x ≠ p` uniquely determines `∇ d(·, S)(x) = (x - p) / |x - p|`, so the ridge
   `ℛ_S = Metric.medialAxisCore S` has `d`-dimensional Lebesgue measure zero. Consequently, for
   any `μ ≪ volume` and nonempty compact `S`, `μ(ℛ_S) = 0` and `μ`-a.e. point has a unique
   nearest point in `S` (`ae_hasUniqueNearestPoint_of_absolutelyContinuous`).
2. **Normal-hyperplane containment (`nearestPointProj_curveImage_eq_imp_inner_eq_zero`)**: If
   `x ∈ ℝ^d` projects onto `φ(t)` (`t ∈ (0, L(φ))`) in `Γ_φ`, then `x - φ(t)` is orthogonal to
   `φ'(t)`.
3. **Corollary 3.3 (`\label{points 0}`, `corollary_3_3_projectedMass_singleton_eq_zero`)**: Since
   every affine hyperplane orthogonal to a nonzero vector has `d`-dimensional Lebesgue measure zero
   (`volume_hyperplane_eq_zero`), the mass projecting onto `{φ(t)}` vanishes for every
   `t ∈ (0, L(φ))` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
4. **Cousin's lemma (`cousin_partition`)**: Existence of gauge-fine tagged partitions on `[t₀, t₁]`,
   used in `MassProjection.lean` to prove the tubular normal-strip volume bound for Corollary 3.4.

## Main declarations

- `Papers.«arxiv-2012.14532».volume_medialAxisCore_eq_zero`: Lebesgue nullity of the ridge `ℛ_S`.
- `Papers.«arxiv-2012.14532».ae_hasUniqueNearestPoint_of_absolutelyContinuous`: `μ`-a.e. uniqueness
  of nearest points for `μ ≪ volume`.
- `Papers.«arxiv-2012.14532».nearestPointProj_curveImage_eq_imp_inner_eq_zero` and
  `volume_hyperplane_eq_zero`: normal-hyperplane containment and hyperplane nullity.
- `Papers.«arxiv-2012.14532».corollary_3_3_projectedMass_singleton_eq_zero`: Corollary 3.3
  (`\label{points 0}`).
- `Papers.«arxiv-2012.14532».cousin_partition`: tagged gauge partition on compact intervals.

## Source correspondence

- `curve-pen-arXiv.tex`, Section 3.3 (`\eqref{projection}`, `\eqref{proj}`, Definition 3.2,
  lines 2013–2051)
- `curve-pen-arXiv.tex`, Corollary 3.3 (`\label{points 0}`, lines 2053–2071)
-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal Real InnerProductSpace Topology

/-! ### Ridge Lebesgue-nullity via Rademacher's theorem (lines 2028–2041) -/

private theorem fderiv_infDist_apply_of_mem_metricProjSet {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {x p : EuclideanSpace ℝ (Fin d)}
    (hd : DifferentiableAt ℝ (fun y ↦ infDist y S) x)
    (hp : p ∈ Metric.metricProjSet S x) (hxp : x ≠ p)
    (v : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (fun y ↦ infDist y S) x) v = ‖x - p‖⁻¹ * ⟪x - p, v⟫_ℝ := by
  have hpS : p ∈ S := (Metric.mem_metricProjSet_iff.1 hp).1
  have hdist : dist x p = infDist x S := (Metric.mem_metricProjSet_iff_dist_eq_infDist.1 hp).2
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖)
      (‖x - p‖⁻¹ • innerSL ℝ (x - p)) (x - p) :=
    TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.2 hxp)
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - p)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const p
  have hg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - p‖)
      ((‖x - p‖⁻¹ • innerSL ℝ (x - p)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    hnorm.comp x hsub
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hφ : HasDerivAt (fun t : ℝ ↦ ‖(x + t • v) - p‖ - infDist (x + t • v) S)
      (‖x - p‖⁻¹ * ⟪x - p, v⟫_ℝ - (fderiv ℝ (fun y ↦ infDist y S) x) v) 0 := by
    have h1 := hg.comp_hasDerivAt_of_eq 0 hline (by simp)
    have h2 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    exact (h1.sub h2).congr_deriv
      (by simp [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_left])
  have hmin : IsLocalMin (fun t : ℝ ↦ ‖(x + t • v) - p‖ - infDist (x + t • v) S) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simp only [zero_smul, add_zero, ← dist_eq_norm, hdist, sub_self]
    exact sub_nonneg.2 (infDist_le_dist_of_mem hpS)
  exact (sub_eq_zero.1 (hmin.hasDerivAt_eq_zero hφ)).symm

/-- For any subset `S ⊆ ℝ^d`, the ridge (medial axis core)
`ℛ_S = {x : ∃ p, q ∈ Π_S(x), p ≠ q}` has `d`-dimensional Lebesgue measure zero
(Section 3.3, lines 2028–2035). -/
theorem volume_medialAxisCore_eq_zero {d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    volume (Metric.medialAxisCore S) = 0 := by
  have hlip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ infDist x S) := by
    refine lipschitzWith_iff_dist_le_mul.2 fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
    refine ⟨sub_le_iff_le_add'.2 infDist_le_infDist_add_dist, ?_⟩
    rw [dist_comm]
    exact sub_le_iff_le_add'.2 infDist_le_infDist_add_dist
  have hae : ∀ᵐ x ∂volume, DifferentiableAt ℝ (fun y ↦ infDist y S) x :=
    hlip.ae_differentiableAt
  refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hae)
  intro hd
  obtain ⟨p, hp, q, hq, hpq⟩ := Metric.mem_medialAxisCore_iff.1 hx
  have hdp : dist x p = infDist x S := (Metric.mem_metricProjSet_iff_dist_eq_infDist.1 hp).2
  have hdq : dist x q = infDist x S := (Metric.mem_metricProjSet_iff_dist_eq_infDist.1 hq).2
  have hxp : x ≠ p := by
    rintro rfl
    rw [dist_self] at hdp
    have hxq : dist x q = 0 := hdq.trans hdp.symm
    exact hpq (dist_eq_zero.1 hxq)
  have hxq : x ≠ q := by
    rintro rfl
    rw [dist_self] at hdq
    have hxp0 : dist x p = 0 := hdp.trans hdq.symm
    exact hpq (dist_eq_zero.1 hxp0).symm
  have hnorm_eq : ‖x - p‖ = ‖x - q‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, hdp, hdq]
  have hnorm_pos : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxp)
  have hinner : ∀ v : EuclideanSpace ℝ (Fin d), ⟪x - p, v⟫_ℝ = ⟪x - q, v⟫_ℝ := by
    intro v
    have h1 := fderiv_infDist_apply_of_mem_metricProjSet hd hp hxp v
    have h2 := fderiv_infDist_apply_of_mem_metricProjSet hd hq hxq v
    rw [← hnorm_eq] at h2
    exact mul_left_cancel₀ (inv_ne_zero hnorm_pos.ne') (h1.symm.trans h2)
  have hzero : ⟪q - p, q - p⟫_ℝ = 0 := by
    have hsub : q - p = (x - p) - (x - q) := by abel
    nth_rw 1 [hsub]
    rw [inner_sub_left, hinner (q - p), sub_self]
  exact hpq (sub_eq_zero.1 (inner_self_eq_zero.1 hzero)).symm

/-- If `μ ≪ volume` and `S ⊆ ℝ^d` is nonempty and compact (in particular for any
`IsAdmissibleContinuum S` or `φ.curveImage`), then `μ(ℛ_S) = 0` and `μ`-a.e. `x ∈ ℝ^d` has a
unique nearest point in `S` (lines 2033–2041). -/
theorem ae_hasUniqueNearestPoint_of_absolutelyContinuous {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ≪ volume)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_ne : S.Nonempty) (hS_comp : IsCompact S) :
    μ (Metric.medialAxisCore S) = 0 ∧ ∀ᵐ x ∂μ, Metric.HasUniqueNearestPoint S x := by
  have h0 : μ (Metric.medialAxisCore S) = 0 := hμ (volume_medialAxisCore_eq_zero S)
  refine ⟨h0, ?_⟩
  rw [ae_iff]
  have hcompl : {x | ¬ Metric.HasUniqueNearestPoint S x} = Metric.medialAxisCore S := by
    ext x
    rw [mem_ofPred_eq, ← Metric.mem_unpSet_iff,
      Metric.unpSet_eq_compl_medialAxisCore hS_ne hS_comp.isClosed, mem_compl_iff, not_not]
  rwa [hcompl]

/-! ### Normal-hyperplane containment and Corollary 3.3 (`\label{points 0}`) -/

/-- Support-filtered bound on `projectedMass μ S B`: if every `x ∈ supp μ` whose nearest point
in `S` lies in `B` belongs to `E`, then `projectedMass μ S B ≤ μ E`. -/
theorem projectedMass_le_of_support_subset {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (S B E : Set (EuclideanSpace ℝ (Fin d)))
    (hsub : ∀ x ∈ μ.support, Metric.nearestPointProj S x ∈ B → x ∈ E) :
    projectedMass μ S B ≤ μ E := by
  rw [projectedMass_def]
  have hnull : μ μ.supportᶜ = 0 := ae_iff.1 μ.support_mem_ae
  calc μ (Metric.nearestPointProj S ⁻¹' B)
    _ ≤ μ (E ∪ μ.supportᶜ) := measure_mono fun x hx ↦ by
        by_cases hxs : x ∈ μ.support
        · exact Or.inl (hsub x hxs hx)
        · exact Or.inr hxs
    _ ≤ μ E + μ μ.supportᶜ := measure_union_le E μ.supportᶜ
    _ = μ E := by rw [hnull, add_zero]

/-- If `x ∈ ℝ^d` projects onto `φ(t)` (`t ∈ (0, L(φ))`) in `Γ_φ`, then `x - φ(t)` is
orthogonal to `φ'(t)` (lines 2062–2069). -/
theorem nearestPointProj_curveImage_eq_imp_inner_eq_zero {d : ℕ}
    (φ : ArcLengthCurve d) (hL : 0 < φ.length) (hH2 : φ.MemH2)
    {t : ℝ} (ht : t ∈ Ioo 0 φ.length) {x : EuclideanSpace ℝ (Fin d)}
    (hproj : Metric.nearestPointProj φ.curveImage x = φ t) :
    ⟪x - φ t, φ.tangentMap hL hH2 ⟨t, Ioo_subset_Icc_self ht⟩⟫_ℝ = 0 := by
  have hne : (Metric.metricProjSet φ.curveImage x).Nonempty :=
    Metric.metricProjSet_nonempty φ.curveImage_nonempty φ.isCompact_curveImage.isClosed x
  have hmem : φ t ∈ Metric.metricProjSet φ.curveImage x := by
    rw [← hproj]
    exact Metric.nearestPointProj_mem_metricProjSet hne
  have hmin : IsLocalMin (fun s : ℝ ↦ ‖φ s - x‖ ^ 2) t := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ ?_
    have hs_mem : φ s ∈ φ.curveImage := by
      rw [ArcLengthCurve.curveImage_def, ← φ.length_eq_domainLen]
      exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩
    have hle : dist x (φ t) ≤ dist x (φ s) := (Metric.mem_metricProjSet_iff.1 hmem).2 (φ s) hs_mem
    rw [dist_comm x (φ t), dist_comm x (φ s), dist_eq_norm, dist_eq_norm] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hderiv : HasDerivAt (fun s : ℝ ↦ ‖φ s - x‖ ^ 2)
      (2 * ⟪φ t - x, φ.tangentMap hL hH2 ⟨t, Ioo_subset_Icc_self ht⟩⟫_ℝ) t := by
    have h1 := TauCeti.hasFDerivAt_norm_sq_sub x (φ t)
    have h2 := φ.hasDerivAt_of_memH2 hL hH2 ht
    have hcomp := h1.comp_hasDerivAt t h2
    refine hcomp.congr_deriv ?_
    simp only [smul_apply, innerSL_apply_apply, inner_sub_left]
    ring
  have hzero : 2 * ⟪φ t - x, φ.tangentMap hL hH2 ⟨t, Ioo_subset_Icc_self ht⟩⟫_ℝ = 0 :=
    hmin.hasDerivAt_eq_zero hderiv
  have hinner : ⟪φ t - x, φ.tangentMap hL hH2 ⟨t, Ioo_subset_Icc_self ht⟩⟫_ℝ = 0 := by
    linarith
  have hneg : x - φ t = -(φ t - x) := by abel
  rw [hneg, inner_neg_left, hinner, neg_zero]

/-- Every affine hyperplane `{x ∈ ℝ^d : ⟪x - p, v⟫_ℝ = 0}` with `v ≠ 0` has `d`-dimensional
Lebesgue measure zero. -/
theorem volume_hyperplane_eq_zero {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    volume {x : EuclideanSpace ℝ (Fin d) | ⟪x - p, v⟫_ℝ = 0} = 0 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (Submodule.span ℝ {v})ᗮ
  have hW_ne : W ≠ ⊤ := by
    intro htop
    have hvW : v ∈ W := htop ▸ Submodule.mem_top
    have h0 : ⟪v, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hvW
    exact hv (inner_self_eq_zero.1 h0)
  have hset : {x : EuclideanSpace ℝ (Fin d) | ⟪x - p, v⟫_ℝ = 0} =
      (fun x ↦ x + (-p)) ⁻¹' (W : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, W,
      Submodule.mem_orthogonal_singleton_iff_inner_right, sub_eq_add_neg, real_inner_comm]
  rw [hset, (measurePreserving_add_right volume (-p)).measure_preimage
    W.isClosed_of_finiteDimensional.measurableSet.nullMeasurableSet]
  exact Measure.addHaar_submodule volume W hW_ne

/-- **Corollary 3.3 (`\label{points 0}`, lines 2053–2071)**: If `μ ≪ volume` is a compactly
supported finite measure, `λ, ε > 0`, `p ≥ 1`, `φ` is a minimizer of `ℰ_μ^{λ,ε,p}`, and
`t ∈ (0, L(φ))`, then the mass projecting onto `{φ(t)}` in `Γ_φ` is zero (generalizing `d ≥ 2`
to all `d : ℕ`). -/
theorem corollary_3_3_projectedMass_singleton_eq_zero {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) (hsupp : IsCompact μ.support)
    {lam eps p : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hp : 1 ≤ p)
    {φ : ArcLengthCurve d} (hmin : IsMinOn (curvPenalizedEnergy μ lam eps p) univ φ)
    {t : ℝ} (ht : t ∈ Ioo 0 φ.length) :
    projectedMass μ φ.curveImage {φ t} = 0 := by
  have hL : 0 < φ.length := ht.1.trans ht.2
  obtain ⟨hH2, -, -, -⟩ :=
    minimizer_length_curvature_confinement_bounds hsupp hlam heps hp hmin
  let v := φ.tangentMap hL hH2 ⟨t, Ioo_subset_Icc_self ht⟩
  have hv : v ≠ 0 := by
    intro h0
    have hnorm := φ.norm_tangentMap hL hH2 ⟨t, Ioo_subset_Icc_self ht⟩
    change ‖v‖ = 1 at hnorm
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  refine nonpos_iff_eq_zero.1 ?_
  calc projectedMass μ φ.curveImage {φ t}
    _ ≤ μ {x | ⟪x - φ t, v⟫_ℝ = 0} :=
        projectedMass_le_of_support_subset μ φ.curveImage {φ t} _ fun x _ hx ↦
          nearestPointProj_curveImage_eq_imp_inner_eq_zero φ hL hH2 ht (mem_singleton_iff.1 hx)
    _ = 0 := hμ (volume_hyperplane_eq_zero (φ t) hv)

/-! ### Cousin's tagged gauge-partition lemma on compact intervals -/

/-- **Cousin's lemma**: For `t₀ ≤ t₁` and any positive gauge `δ : ℝ → ℝ` on `[t₀, t₁]`, there
exists a tagged partition `t₀ = u_0 ≤ τ_0 ≤ u_1 ≤ ... ≤ u_M = t₁` with
`[u_k, u_{k+1}] ⊆ (τ_k - δ(τ_k), τ_k + δ(τ_k))` for every `k < M`. -/
theorem cousin_partition {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {δ : ℝ → ℝ}
    (hδ : ∀ τ ∈ Icc t₀ t₁, 0 < δ τ) :
    ∃ (M : ℕ) (u τ : ℕ → ℝ),
      u 0 = t₀ ∧ u M = t₁ ∧
      ∀ k < M, u k ≤ τ k ∧ τ k ≤ u (k + 1) ∧
        τ k - δ (τ k) < u k ∧ u (k + 1) < τ k + δ (τ k) := by
  let P : ℝ → Prop := fun x ↦
    x ∈ Icc t₀ t₁ ∧ ∃ (M : ℕ) (u τ : ℕ → ℝ),
      u 0 = t₀ ∧ u M = x ∧
      ∀ k < M, u k ≤ τ k ∧ τ k ≤ u (k + 1) ∧
        τ k - δ (τ k) < u k ∧ u (k + 1) < τ k + δ (τ k)
  let S : Set ℝ := {x | P x}
  have ht₀ : t₀ ∈ S := ⟨⟨le_rfl, ht⟩, 0, fun _ ↦ t₀, fun _ ↦ t₀, rfl, rfl, fun k hk ↦ by omega⟩
  have hbdd : BddAbove S := ⟨t₁, fun x hx ↦ hx.1.2⟩
  set s := sSup S
  have hs_lo : t₀ ≤ s := le_csSup hbdd ht₀
  have hs_hi : s ≤ t₁ := csSup_le ⟨t₀, ht₀⟩ fun x hx ↦ hx.1.2
  have hs_mem : s ∈ Icc t₀ t₁ := ⟨hs_lo, hs_hi⟩
  have hδs : 0 < δ s := hδ s hs_mem
  obtain ⟨x, hxS, hx_gt⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀⟩ (sub_lt_self s hδs)
  have hx_le : x ≤ s := le_csSup hbdd hxS
  obtain ⟨-, M, u, τ, hu0, huM, hstep⟩ := hxS
  have hsP : P s := by
    rcases eq_or_lt_of_le hx_le with rfl | hlt
    · exact ⟨hs_mem, M, u, τ, hu0, huM, hstep⟩
    · refine ⟨hs_mem, M + 1, fun k ↦ if k = M + 1 then s else u k,
        fun k ↦ if k = M then s else τ k, ?_, by simp, fun k hk ↦ ?_⟩
      · simp [hu0]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hkM | hkM
        · have hk1 : k + 1 ≠ M + 1 := by omega
          have hk0 : k ≠ M + 1 := by omega
          have hkM' : k ≠ M := by omega
          simpa [hk0, hk1, hkM'] using hstep k hkM
        · rw [hkM]
          dsimp only
          simp only [(Nat.succ_ne_self M).symm, ↓reduceIte, huM]
          exact ⟨hx_le, le_rfl, hx_gt, lt_add_of_pos_right s hδs⟩
  have hs_eq : s = t₁ := by
    by_contra hne
    have hs_lt : s < t₁ := lt_of_le_of_ne hs_hi hne
    set x' := min t₁ (s + δ s / 2)
    have hs_lt' : s < x' := lt_min hs_lt (by linarith)
    obtain ⟨-, Ms, us, τs, hus0, husM, hsteps⟩ := hsP
    have hx'S : x' ∈ S := by
      refine ⟨⟨hs_lo.trans hs_lt'.le, min_le_left _ _⟩, Ms + 1,
        fun k ↦ if k = Ms + 1 then x' else us k,
        fun k ↦ if k = Ms then s else τs k, ?_, by simp, fun k hk ↦ ?_⟩
      · simp [hus0]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hkM | hkM
        · have hk1 : k + 1 ≠ Ms + 1 := by omega
          have hk0 : k ≠ Ms + 1 := by omega
          have hkM' : k ≠ Ms := by omega
          simpa [hk0, hk1, hkM'] using hsteps k hkM
        · rw [hkM]
          dsimp only
          simp only [(Nat.succ_ne_self Ms).symm, ↓reduceIte, husM]
          refine ⟨le_rfl, hs_lt'.le, sub_lt_self s hδs, ?_⟩
          exact (min_le_right t₁ (s + δ s / 2)).trans_lt (by linarith)
    exact not_lt_of_ge (le_csSup hbdd hx'S) hs_lt'
  obtain ⟨-, M, u, τ, hu0, huM, hstep⟩ := hsP
  exact ⟨M, u, τ, hu0, huM.trans hs_eq, hstep⟩

end Papers.arxiv_2012_14532
