module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Duse, "A generalized Montel theorem
   for a class of first order elliptic equations with measurable coefficients",
   arXiv:2011.12185, https://arxiv.org/abs/2011.12185v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.DiracBeltrami
public import PaperLib.Analysis.EllipticPDE.HodgeDiracEnergy
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.PDE.SemilinearParabolicSystem.Defs
public import PaperLib.Analysis.Sobolev.Duality.Basic

import PaperLib.Analysis.EllipticPDE.DiracBeltramiCaccioppoli
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness

/-!
# Generalized Montel Compactness for Dirac--Beltrami Equations

This module formalizes Section 2 of Erik Duse's paper on generalized Montel theorems for the
Dirac--Beltrami equation `𝓓⁻ F = M 𝓓⁺ F` with measurable uniformly elliptic coefficients
`‖M(x)‖ ≤ M₀ < 1`, proved unconditionally under standard Lean axioms:

1. **Hodge--Dirac algebraic and formal-adjoint identities** (`Eq. (2.1)`):
   anticommutation `𝓓⁻ 𝓓⁺ = -𝓓⁺ 𝓓⁻`, Hodge--Laplacian identities `(𝓓⁺)² = -(𝓓⁻)² = Δ`,
   formal skew-adjointness of `𝓓⁺`, and formal self-adjointness of `𝓓⁻`.
2. **Repaired Caccioppoli inequalities and interior `H¹` estimates** (`eq:Cap`,
   `eq:Cap2`): interior cutoff gradient estimates and `H¹(U)`-by-`L²` bounds with
   explicit dependence on the ellipticity bound `M₀` (see
   `Papers/arxiv_2011_12185/DiracBeltramiCounterexamples.lean` for why a constant depending only
   on `n` fails as `M₀ → 1⁻`).
3. **Repaired Proposition 0.1 (`prop:Mont`)** (`prop1_diracBeltrami_montel`):
   every bounded sequence of global `H¹(Ω; ⋀)` Dirac--Beltrami solutions admits a subsequence
   converging weakly in `H¹(Ω; ⋀)` to a global Dirac--Beltrami solution `F_lim` and strongly in
   `H¹(U; ⋀)` on every relatively compact open subset `U ⋐ Ω` (without needing `C²` regularity of
   `Ω`).
4. **Theorem 0.3 (`thm:main`)** (`thm3_diracBeltrami_montel_loc`):
   every sequence of local `H¹_loc(Ω; ⋀)` Dirac--Beltrami solutions uniformly bounded in `L²` on
   relatively compact subsets admits on each `U ⋐ Ω` a subsequence converging strongly in `H¹(U; ⋀)`
   to a Dirac--Beltrami solution `F_U ∈ H¹(U; ⋀)`.
5. **Non-vacuity witness** (`witness_diracBeltrami_montel`):
   explicit non-constant solutions on a planar ball with a nontrivial nonzero Beltrami field `M`.
-/

public section

namespace Papers.arxiv_2011_12185

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace Laplacian Topology

/-! ### Section 1: Hodge--Dirac Identities and Formal Adjoints -/

section HodgeDiracIdentities

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- **Hodge--Dirac identities (`Eq. (2.1)`)**: on compactly supported smooth exterior forms
`φ : 𝓓(Ω, ⋀(ℝ^n))`, the operators `𝓓⁺ = d + δ` and `𝓓⁻ = d - δ` anticommute and satisfy
`(𝓓⁺)² φ = -(𝓓⁻)² φ = Δ φ` componentwise. -/
theorem hodgeDirac_identities (φ : 𝓓(Ω, EllipticPDE.ExteriorFormFiber n)) :
    EllipticPDE.smoothHodgeDiracMinus (EllipticPDE.smoothHodgeDiracPlus φ) =
      -EllipticPDE.smoothHodgeDiracPlus (EllipticPDE.smoothHodgeDiracMinus φ) ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)) (s : Finset (Fin n)),
      EllipticPDE.smoothHodgeDiracPlus (EllipticPDE.smoothHodgeDiracPlus φ) x s =
        Δ (fun y ↦ φ y s) x) ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)) (s : Finset (Fin n)),
      -(EllipticPDE.smoothHodgeDiracMinus (EllipticPDE.smoothHodgeDiracMinus φ)) x s =
        Δ (fun y ↦ φ y s) x) :=
  ⟨EllipticPDE.smoothHodgeDiracMinus_smoothHodgeDiracPlus φ,
    fun x s ↦ EllipticPDE.smoothHodgeDiracPlus_sq_apply φ x s,
    fun x s ↦ EllipticPDE.neg_smoothHodgeDiracMinus_sq_apply φ x s⟩

/-- **Formal adjoint identities for `𝓓⁺` and `𝓓⁻`**: `𝓓⁺` is formally skew-adjoint and `𝓓⁻` is
formally self-adjoint against compactly supported smooth test forms `φ : 𝓓(Ω, ⋀(ℝ^n))`. -/
theorem hodgeDirac_formal_adjoints (F : EllipticPDE.ExteriorFormH1 Ω)
    (φ : 𝓓(Ω, EllipticPDE.ExteriorFormFiber n)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪EllipticPDE.exteriorFormL2ToFun (EllipticPDE.hodgeDiracPlusL F) x, φ x⟫_ℝ =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪EllipticPDE.exteriorFormH1ToFun F x, EllipticPDE.smoothHodgeDiracPlus φ x⟫_ℝ ∧
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪EllipticPDE.exteriorFormL2ToFun (EllipticPDE.hodgeDiracMinusL F) x, φ x⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪EllipticPDE.exteriorFormH1ToFun F x, EllipticPDE.smoothHodgeDiracMinus φ x⟫_ℝ :=
  ⟨EllipticPDE.integral_inner_hodgeDiracPlusL_eq_neg F φ,
    EllipticPDE.integral_inner_hodgeDiracMinusL_eq F φ⟩

end HodgeDiracIdentities

/-! ### Section 2: Repaired Caccioppoli Inequalities and Interior `H¹` Bounds -/

section CaccioppoliInequalities

variable {n : ℕ}

/-- **Repaired Caccioppoli inequality (`eq:Cap`) for global solutions**: with explicit
dependence on `M₀ < 1` (the constant `(4 / (1 - M₀))²` necessarily depends on `M₀`), every
global Dirac--Beltrami solution `F` satisfies the interior gradient cutoff bound. -/
theorem diracBeltrami_caccioppoli_cutoff
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) →
      (EllipticPDE.ExteriorFormFiber n →L[ℝ] EllipticPDE.ExteriorFormFiber n)}
    {M₀ : ℝ} (hM : EllipticPDE.IsUniformlyEllipticBeltramiCoeff Ω M M₀)
    {F : EllipticPDE.ExteriorFormH1 Ω} (hF : EllipticPDE.IsDiracBeltramiSol Ω M F)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∑ s : Finset (Fin n), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ψ x ^ 2 * ‖TauCeti.W1p.gradient (F s) x‖ ^ 2 ≤
      (4 / (1 - M₀)) ^ 2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖gradient ψ x‖ ^ 2 * ‖EllipticPDE.exteriorFormH1ToFun F x‖ ^ 2 :=
  EllipticPDE.caccioppoli_cutoff_of_isDiracBeltramiSol hM hF hψ hcpt hts

/-- **Repaired Caccioppoli inequality (`eq:Cap`) for local solutions** on a relatively
compact open subset `V ⋐ Ω`. -/
theorem diracBeltrami_caccioppoli_cutoff_loc
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) →
      (EllipticPDE.ExteriorFormFiber n →L[ℝ] EllipticPDE.ExteriorFormFiber n)}
    {M₀ : ℝ} (hM : EllipticPDE.IsUniformlyEllipticBeltramiCoeff Ω M M₀)
    {F : EuclideanSpace ℝ (Fin n) → EllipticPDE.ExteriorFormFiber n}
    (hF : EllipticPDE.IsDiracBeltramiSolLoc Ω M F)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ)
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hψV : tsupport ψ ⊆ (V : Set (EuclideanSpace ℝ (Fin n))))
    (F_V : EllipticPDE.ExteriorFormH1 V)
    (hFV : ∀ s : Finset (Fin n),
      (TauCeti.W1p.value (F_V s) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑V]
        fun x ↦ F x s) :
    ∑ s : Finset (Fin n), ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
        ψ x ^ 2 * ‖TauCeti.W1p.gradient (F_V s) x‖ ^ 2 ≤
      (4 / (1 - M₀)) ^ 2 * ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
        ‖gradient ψ x‖ ^ 2 * ‖F x‖ ^ 2 :=
  EllipticPDE.caccioppoli_cutoff_of_isDiracBeltramiSolLoc hM hF hψ hcpt hVc hVΩ hψV F_V hFV

/-- **Interior `H¹(U)` estimate (`eq:Cap2`) for global solutions**: for `U ⋐ Ω`, there
exists `C > 0` (depending on `n`, `M₀`, `U`, `Ω`) with `‖F|_U‖_{H¹(U)} ≤ C ‖F‖_{L²(Ω)}`. -/
theorem diracBeltrami_interior_h1_bound
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) →
      (EllipticPDE.ExteriorFormFiber n →L[ℝ] EllipticPDE.ExteriorFormFiber n)}
    {M₀ : ℝ} (hM : EllipticPDE.IsUniformlyEllipticBeltramiCoeff Ω M M₀)
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hUc : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))))
    (hUΩ : closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C > 0, ∀ F : EllipticPDE.ExteriorFormH1 Ω, EllipticPDE.IsDiracBeltramiSol Ω M F →
      ‖EllipticPDE.restrictExteriorFormH1L (subset_closure.trans hUΩ) F‖ ≤
        C * ‖EllipticPDE.exteriorFormH1ValueL F‖ :=
  EllipticPDE.norm_exteriorFormH1_le_of_isDiracBeltramiSol hM hUc hUΩ

/-- **Interior `H¹(U)` estimate (`eq:Cap2`) for local solutions**: for nested
`U ⋐ V ⋐ Ω`, there exists `C > 0` (depending on `n`, `M₀`, `U`, `V`) with
`‖F_U‖_{H¹(U)} ≤ C ‖F_V‖_{L²(V)}`. -/
theorem diracBeltrami_interior_h1_bound_loc
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) →
      (EllipticPDE.ExteriorFormFiber n →L[ℝ] EllipticPDE.ExteriorFormFiber n)}
    {M₀ : ℝ} (hM : EllipticPDE.IsUniformlyEllipticBeltramiCoeff Ω M M₀)
    {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (hUV : closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (V : Set (EuclideanSpace ℝ (Fin n))))
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C > 0, ∀ {F : EuclideanSpace ℝ (Fin n) → EllipticPDE.ExteriorFormFiber n},
      EllipticPDE.IsDiracBeltramiSolLoc Ω M F →
      ∀ F_U : EllipticPDE.ExteriorFormH1 U,
        (∀ s : Finset (Fin n),
          (TauCeti.W1p.value (F_U s) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑U]
            fun x ↦ F x s) →
      ∀ F_V : EllipticPDE.ExteriorFormH1 V,
        (∀ s : Finset (Fin n),
          (TauCeti.W1p.value (F_V s) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑V]
            fun x ↦ F x s) →
        ‖F_U‖ ≤ C * ‖EllipticPDE.exteriorFormH1ValueL F_V‖ :=
  EllipticPDE.norm_exteriorFormH1_le_of_isDiracBeltramiSolLoc hM hUV hVc hVΩ

end CaccioppoliInequalities

/-! ### Section 3: Weak Compactness, Weak Closure, Proposition 0.1, and Theorem 0.3 -/

section MontelTheorems

variable {n : ℕ}

private lemma exists_between_compact_closure_open
    {U Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hUc : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))))
    (hUΩ : closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ W : Opens (EuclideanSpace ℝ (Fin n)),
      closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsCompact (closure (W : Set (EuclideanSpace ℝ (Fin n)))) ∧
      closure (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨δ, hδ, hδΩ⟩ := hUc.exists_cthickening_subset_open Ω.isOpen hUΩ
  refine ⟨⟨Metric.thickening (δ / 2) (closure (U : Set (EuclideanSpace ℝ (Fin n)))),
    Metric.isOpen_thickening⟩, Metric.self_subset_thickening (half_pos hδ) _, ?_, ?_⟩
  · exact hUc.cthickening.of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening _ _)
  · exact (Metric.closure_thickening_subset_cthickening _ _).trans
      ((Metric.cthickening_mono (half_le_self hδ.le) _).trans hδΩ)

private lemma tendsto_finset_sum_atTop {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (S : Finset ι) (f : ι → ℕ → α) (g : ι → α)
    (hf : ∀ i ∈ S, Filter.Tendsto (f i) Filter.atTop (𝓝 (g i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ S, f i k) Filter.atTop (𝓝 (∑ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def singlePiLpL {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Finset (Fin n)) : X →L[ℝ] PiLp 2 (fun _ : Finset (Fin n) ↦ X) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun t ↦ if t = s then u else 0)
      map_add' := fun u v ↦ PiLp.ext fun t ↦ by
        rw [PiLp.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
        split_ifs <;> simp
      map_smul' := fun c u ↦ PiLp.ext fun t ↦ by
        rw [PiLp.smul_apply, RingHom.id_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
        split_ifs <;> simp }
    1 fun u ↦ by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg u)
      rw [PiLp.norm_sq_eq_of_L2]
      change (∑ t : Finset (Fin n), ‖if t = s then u else 0‖ ^ 2) ≤ ‖u‖ ^ 2
      have hterm (t : Finset (Fin n)) :
          ‖if t = s then u else 0‖ ^ 2 = if t = s then ‖u‖ ^ 2 else 0 := by
        split_ifs <;> simp
      simp_rw [hterm]
      simp

private lemma singlePiLpL_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s t : Finset (Fin n)) (u : X) :
    singlePiLpL (n := n) s u t = if t = s then u else 0 := by
  rw [singlePiLpL, LinearMap.mkContinuous_apply]; rfl

private lemma piLp_eq_sum_single {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : PiLp 2 (fun _ : Finset (Fin n) ↦ X)) :
    F = ∑ s : Finset (Fin n), singlePiLpL (n := n) s (F s) := by
  refine PiLp.ext fun t ↦ ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [singlePiLpL_apply]
  simp

private lemma topDualPairing_flip_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Function.Injective (topDualPairing ℝ E).flip := by
  intro x y hxy
  rw [← sub_eq_zero]
  by_contra hne
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
  obtain ⟨f, _, hf_val⟩ := exists_dual_vector ℝ (x - y) (norm_ne_zero_iff.mpr hne)
  have h0 : f (x - y) = 0 := by
    rw [map_sub]
    have hx := DFunLike.congr_fun hxy f
    simp only [LinearMap.flip_apply, topDualPairing_apply] at hx
    exact sub_eq_zero.mpr hx
  rw [hf_val] at h0
  exact hnorm.ne' (norm_eq_zero.mp (by simpa using h0))

private lemma tendsto_toWeakSpace_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} {l : Filter α} {f : α → E} {x : E} :
    Filter.Tendsto (fun k ↦ toWeakSpace ℝ E (f k)) l (𝓝 (toWeakSpace ℝ E x)) ↔
      ∀ L : StrongDual ℝ E, Filter.Tendsto (fun k ↦ L (f k)) l (𝓝 (L x)) := by
  have h := WeakBilin.tendsto_iff_forall_eval_tendsto (l := l)
    (f := fun k ↦ (toWeakSpace ℝ E (f k) : WeakBilin (topDualPairing ℝ E).flip))
    (x := (toWeakSpace ℝ E x : WeakBilin (topDualPairing ℝ E).flip))
    _ topDualPairing_flip_injective
  exact h

private lemma tendsto_toWeakSpace_piLp_iff {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℕ → PiLp 2 (fun _ : Finset (Fin n) ↦ X)} {F₀ : PiLp 2 (fun _ : Finset (Fin n) ↦ X)} :
    Filter.Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Finset (Fin n) ↦ X)) (F k))
      Filter.atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Finset (Fin n) ↦ X)) F₀)) ↔
    ∀ s : Finset (Fin n),
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ X (F k s))
        Filter.atTop (𝓝 (toWeakSpace ℝ X (F₀ s))) := by
  rw [tendsto_toWeakSpace_iff]
  constructor
  · intro h s
    rw [tendsto_toWeakSpace_iff]
    intro L
    let projL : PiLp 2 (fun _ : Finset (Fin n) ↦ X) →L[ℝ] X :=
      PiLp.proj 2 (fun _ : Finset (Fin n) ↦ X) s
    simpa [projL] using h (L.comp projL)
  · intro h L
    have hsum (k : ℕ) :
        L (F k) = ∑ s : Finset (Fin n), (L.comp (singlePiLpL s)) (F k s) := by
      conv_lhs => rw [piLp_eq_sum_single (F k), map_sum]
      rfl
    have hsum0 : L F₀ = ∑ s : Finset (Fin n), (L.comp (singlePiLpL s)) (F₀ s) := by
      conv_lhs => rw [piLp_eq_sum_single F₀, map_sum]
      rfl
    simp_rw [hsum]
    rw [hsum0]
    exact tendsto_finset_sum_atTop Finset.univ _ _ fun s _ ↦
      (tendsto_toWeakSpace_iff.mp (h s)) (L.comp (singlePiLpL s))

private lemma tendsto_exteriorFormFiber_iff
    {f : ℕ → EllipticPDE.ExteriorFormFiber n} {g : EllipticPDE.ExteriorFormFiber n} :
    Filter.Tendsto f Filter.atTop (𝓝 g) ↔
      ∀ s : Finset (Fin n), Filter.Tendsto (fun k ↦ f k s) Filter.atTop (𝓝 (g s)) := by
  constructor
  · intro h s
    exact ((PiLp.continuous_apply 2 (fun _ : Finset (Fin n) ↦ ℝ) s).tendsto g).comp h
  · intro h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Filter.Tendsto (fun k ↦ ‖f k - g‖ ^ 2) Filter.atTop (𝓝 0) := by
      simp_rw [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]
      have hterm (s : Finset (Fin n)) :
          Filter.Tendsto (fun k ↦ ‖f k s - g s‖ ^ 2) Filter.atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (h s)).pow 2
      simpa using tendsto_finset_sum_atTop Finset.univ _ _ fun s _ ↦ hterm s
    simpa using hsq.sqrt

private lemma exists_subseq_tendsto_toWeakSpace_piLp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hseq : ∀ u : ℕ → X, Bornology.IsBounded (Set.range u) →
      ∃ l : X, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Filter.Tendsto (fun k ↦ toWeakSpace ℝ X (u (ψ k)))
          Filter.atTop (𝓝 (toWeakSpace ℝ X l)))
    {F : ℕ → PiLp 2 (fun _ : Finset (Fin n) ↦ X)}
    (hbd : ∃ B : ℝ, ∀ j, ‖F j‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (F_lim : PiLp 2 (fun _ : Finset (Fin n) ↦ X)), StrictMono φ ∧
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Finset (Fin n) ↦ X)) (F (φ k)))
        Filter.atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Finset (Fin n) ↦ X)) F_lim)) := by
  obtain ⟨B, hB⟩ := hbd
  have hind : ∀ S : Finset (Finset (Fin n)),
      ∃ (φ : ℕ → ℕ) (L : Finset (Fin n) → X),
        StrictMono φ ∧ ∀ s ∈ S,
          Filter.Tendsto (fun k ↦ toWeakSpace ℝ X (F (φ k) s))
            Filter.atTop (𝓝 (toWeakSpace ℝ X (L s))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨id, fun _ ↦ 0, strictMono_id, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | @insert a S ha ih =>
      obtain ⟨φ₁, L₁, hφ₁, hlim₁⟩ := ih
      have hbd_a : Bornology.IsBounded (Set.range (fun k ↦ F (φ₁ k) a)) :=
        isBounded_iff_forall_norm_le.mpr
          ⟨B, by rintro _ ⟨k, rfl⟩; exact (PiLp.norm_apply_le (F (φ₁ k)) a).trans (hB (φ₁ k))⟩
      obtain ⟨l_a, ψ, hψ, hlim_a⟩ := hseq (fun k ↦ F (φ₁ k) a) hbd_a
      refine ⟨φ₁ ∘ ψ, fun s ↦ if s = a then l_a else L₁ s, hφ₁.comp hψ, fun s hs ↦ ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hsS
      · simpa using hlim_a
      · have hne : s ≠ a := fun h ↦ ha (h ▸ hsS)
        dsimp only
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
        exact (hlim₁ s hsS).comp hψ.tendsto_atTop
  obtain ⟨φ, L, hφ, hlim⟩ := hind Finset.univ
  refine ⟨φ, WithLp.toLp 2 L, hφ, tendsto_toWeakSpace_piLp_iff.mpr fun s ↦ ?_⟩
  exact hlim s (Finset.mem_univ s)

private lemma exists_subseq_tendsto_ae_lp_pair
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*} [Finite ι]
    (u : ι → ℕ → Lp ℝ 2 μ) (u₀ : ι → Lp ℝ 2 μ)
    (hu : ∀ i, Filter.Tendsto (u i) Filter.atTop (𝓝 (u₀ i))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i : ι,
      ∀ᵐ x ∂μ, Filter.Tendsto (fun k ↦ (u i (ψ k) : α → ℝ) x)
        Filter.atTop (𝓝 ((u₀ i : α → ℝ) x)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hind : ∀ S : Finset ι, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i ∈ S,
      ∀ᵐ x ∂μ, Filter.Tendsto (fun k ↦ (u i (ψ k) : α → ℝ) x) Filter.atTop
        (𝓝 ((u₀ i : α → ℝ) x)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | @insert a S ha ih =>
      obtain ⟨ψ₁, hψ₁, hlim₁⟩ := ih
      have hmeas : TendstoInMeasure μ (fun k ↦ (u a (ψ₁ k) : α → ℝ)) Filter.atTop
          (u₀ a : α → ℝ) :=
        MeasureTheory.tendstoInMeasure_of_tendsto_Lp ((hu a).comp hψ₁.tendsto_atTop)
      obtain ⟨ρ, hρ, hρ_ae⟩ := hmeas.exists_seq_tendsto_ae
      refine ⟨ψ₁ ∘ ρ, hψ₁.comp hρ, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact hρ_ae
      · filter_upwards [hlim₁ i hiS] with x hx
        exact hx.comp hρ.tendsto_atTop
  obtain ⟨ψ, hψ, hlim⟩ := hind Finset.univ
  exact ⟨ψ, hψ, fun i ↦ hlim i (Finset.mem_univ i)⟩

private noncomputable def diracBeltramiSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) →
      (EllipticPDE.ExteriorFormFiber n →L[ℝ] EllipticPDE.ExteriorFormFiber n)) :
    Submodule ℝ (EllipticPDE.ExteriorFormH1 Ω) where
  carrier := { F | EllipticPDE.IsDiracBeltramiSol Ω M F }
  zero_mem' := EllipticPDE.IsDiracBeltramiSol.zero
  add_mem' := fun hF hG ↦ hF.add hG
  smul_mem' := fun c _ hF ↦ hF.smul c

private lemma isClosed_diracBeltramiSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) →
      (EllipticPDE.ExteriorFormFiber n →L[ℝ] EllipticPDE.ExteriorFormFiber n)) :
    IsClosed (diracBeltramiSubmodule Ω M : Set (EllipticPDE.ExteriorFormH1 Ω)) := by
  refine IsSeqClosed.isClosed fun u F₀ hu hlim ↦ ?_
  change EllipticPDE.IsDiracBeltramiSol Ω M F₀
  have hplus (s : Finset (Fin n)) :
      Filter.Tendsto (fun k ↦ EllipticPDE.hodgeDiracPlusL (u k) s) Filter.atTop
        (𝓝 (EllipticPDE.hodgeDiracPlusL F₀ s)) :=
    ((PiLp.continuous_apply 2 _ s).comp EllipticPDE.hodgeDiracPlusL.continuous).tendsto F₀
      |>.comp hlim
  have hminus (s : Finset (Fin n)) :
      Filter.Tendsto (fun k ↦ EllipticPDE.hodgeDiracMinusL (u k) s) Filter.atTop
        (𝓝 (EllipticPDE.hodgeDiracMinusL F₀ s)) :=
    ((PiLp.continuous_apply 2 _ s).comp EllipticPDE.hodgeDiracMinusL.continuous).tendsto F₀
      |>.comp hlim
  let seq : Bool × Finset (Fin n) → ℕ →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun p k ↦ if p.1 then EllipticPDE.hodgeDiracPlusL (u k) p.2
      else EllipticPDE.hodgeDiracMinusL (u k) p.2
  let lim : Bool × Finset (Fin n) →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun p ↦ if p.1 then EllipticPDE.hodgeDiracPlusL F₀ p.2
      else EllipticPDE.hodgeDiracMinusL F₀ p.2
  obtain ⟨ψ, -, hψ_ae⟩ := exists_subseq_tendsto_ae_lp_pair seq lim fun p ↦ by
    dsimp only [seq, lim]
    cases p.1
    · simpa using hminus p.2
    · simpa using hplus p.2
  have hsol_k (k : ℕ) : EllipticPDE.IsDiracBeltramiSol Ω M (u (ψ k)) := hu (ψ k)
  have hsol_all : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ k : ℕ, EllipticPDE.exteriorFormL2ToFun (EllipticPDE.hodgeDiracMinusL (u (ψ k))) x =
        M x (EllipticPDE.exteriorFormL2ToFun (EllipticPDE.hodgeDiracPlusL (u (ψ k))) x) :=
    MeasureTheory.ae_all_iff.mpr fun k ↦ EllipticPDE.isDiracBeltramiSol_iff.mp (hsol_k k)
  have hpt_plus : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      Filter.Tendsto
        (fun k ↦ EllipticPDE.exteriorFormL2ToFun (EllipticPDE.hodgeDiracPlusL (u (ψ k))) x)
        Filter.atTop (𝓝 (EllipticPDE.exteriorFormL2ToFun (EllipticPDE.hodgeDiracPlusL F₀) x)) := by
    have hcomp : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ∀ s : Finset (Fin n), Filter.Tendsto
          (fun k ↦ (EllipticPDE.hodgeDiracPlusL (u (ψ k)) s : EuclideanSpace ℝ (Fin n) → ℝ) x)
          Filter.atTop
          (𝓝 ((EllipticPDE.hodgeDiracPlusL F₀ s : EuclideanSpace ℝ (Fin n) → ℝ) x)) :=
      MeasureTheory.ae_all_iff.mpr fun s ↦ by simpa [seq, lim] using hψ_ae (true, s)
    filter_upwards [hcomp] with x hx
    refine tendsto_exteriorFormFiber_iff.mpr fun s ↦ ?_
    simpa only [EllipticPDE.exteriorFormL2ToFun_apply] using hx s
  have hpt_minus : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      Filter.Tendsto
        (fun k ↦ EllipticPDE.exteriorFormL2ToFun (EllipticPDE.hodgeDiracMinusL (u (ψ k))) x)
        Filter.atTop
        (𝓝 (EllipticPDE.exteriorFormL2ToFun (EllipticPDE.hodgeDiracMinusL F₀) x)) := by
    have hcomp : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ∀ s : Finset (Fin n), Filter.Tendsto
          (fun k ↦ (EllipticPDE.hodgeDiracMinusL (u (ψ k)) s : EuclideanSpace ℝ (Fin n) → ℝ) x)
          Filter.atTop
          (𝓝 ((EllipticPDE.hodgeDiracMinusL F₀ s : EuclideanSpace ℝ (Fin n) → ℝ) x)) :=
      MeasureTheory.ae_all_iff.mpr fun s ↦ by simpa [seq, lim] using hψ_ae (false, s)
    filter_upwards [hcomp] with x hx
    refine tendsto_exteriorFormFiber_iff.mpr fun s ↦ ?_
    simpa only [EllipticPDE.exteriorFormL2ToFun_apply] using hx s
  rw [EllipticPDE.isDiracBeltramiSol_iff]
  filter_upwards [hsol_all, hpt_plus, hpt_minus] with x hx_sol hx_p hx_m
  have hx_Mp : Filter.Tendsto
      (fun k ↦ M x (EllipticPDE.exteriorFormL2ToFun (EllipticPDE.hodgeDiracPlusL (u (ψ k))) x))
      Filter.atTop
      (𝓝 (M x (EllipticPDE.exteriorFormL2ToFun (EllipticPDE.hodgeDiracPlusL F₀) x))) :=
    (M x).continuous.tendsto _ |>.comp hx_p
  exact tendsto_nhds_unique hx_m (hx_Mp.congr fun k ↦ (hx_sol k).symm)

private lemma isDiracBeltramiSol_of_tendsto_toWeakSpace
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) →
      (EllipticPDE.ExteriorFormFiber n →L[ℝ] EllipticPDE.ExteriorFormFiber n)}
    {F : ℕ → EllipticPDE.ExteriorFormH1 Ω} {F_lim : EllipticPDE.ExteriorFormH1 Ω}
    (hF : ∀ k, EllipticPDE.IsDiracBeltramiSol Ω M (F k))
    (hweak : Filter.Tendsto (fun k ↦ toWeakSpace ℝ (EllipticPDE.ExteriorFormH1 Ω) (F k))
      Filter.atTop (𝓝 (toWeakSpace ℝ (EllipticPDE.ExteriorFormH1 Ω) F_lim))) :
    EllipticPDE.IsDiracBeltramiSol Ω M F_lim := by
  let S : Submodule ℝ (EllipticPDE.ExteriorFormH1 Ω) := diracBeltramiSubmodule Ω M
  have hcl : toWeakSpace ℝ (EllipticPDE.ExteriorFormH1 Ω) F_lim ∈
      closure (toWeakSpace ℝ (EllipticPDE.ExteriorFormH1 Ω) '' (S : Set _)) :=
    mem_closure_of_tendsto hweak (Filter.Eventually.of_forall fun k ↦ ⟨F k, hF k, rfl⟩)
  rw [← S.convex.toWeakSpace_closure ℝ, (isClosed_diracBeltramiSubmodule Ω M).closure_eq] at hcl
  obtain ⟨G, hG, hGeq⟩ := hcl
  exact (toWeakSpace ℝ (EllipticPDE.ExteriorFormH1 Ω)).injective hGeq ▸ hG

private lemma tendsto_of_isCompactOperator_of_tendsto_toWeakSpace
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SeparatingDual ℝ F]
    {K : E →L[ℝ] F} (hK : IsCompactOperator K) {x : ℕ → E} {x₀ : E} {B : ℝ}
    (hx_bd : ∀ k, ‖x k‖ ≤ B)
    (hx_weak : Filter.Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) Filter.atTop
      (𝓝 (toWeakSpace ℝ E x₀))) :
    Filter.Tendsto (fun k ↦ K (x k)) Filter.atTop (𝓝 (K x₀)) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨ψ, hψ_mono, hψ_dist⟩ :=
    Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfreq)
  obtain ⟨y, ρ, hρ_mono, hρ_lim⟩ := hK.exists_subseq_tendsto (fun m ↦ hx_bd (ψ m))
  have h1 : Filter.Tendsto (fun m ↦ toWeakSpace ℝ F (K (x (ψ (ρ m))))) Filter.atTop
      (𝓝 (toWeakSpace ℝ F y)) :=
    (toWeakSpaceCLM ℝ F).continuous.tendsto y |>.comp hρ_lim
  have h2 : Filter.Tendsto (fun m ↦ toWeakSpace ℝ F (K (x (ψ (ρ m))))) Filter.atTop
      (𝓝 (toWeakSpace ℝ F (K x₀))) :=
    (WeakSpace.map K).continuous.tendsto (toWeakSpace ℝ E x₀) |>.comp
      (hx_weak.comp (hψ_mono.comp hρ_mono).tendsto_atTop)
  have hy : y = K x₀ := (toWeakSpace ℝ F).injective (tendsto_nhds_unique h1 h2)
  rw [hy, Metric.tendsto_atTop] at hρ_lim
  obtain ⟨M, hM⟩ := hρ_lim ε hε
  exact (hM M le_rfl).not_ge (hψ_dist (ρ M))

private lemma restrict_valueL_sub_eq {W Ω : Opens (EuclideanSpace ℝ (Fin n))} (hW : W ≤ Ω)
    (A B : EllipticPDE.ExteriorFormH1 Ω) (s : Finset (Fin n)) :
    EllipticPDE.exteriorFormH1ValueL (EllipticPDE.restrictExteriorFormH1L hW (A - B)) s =
      TauCeti.W1p.valueL (TauCeti.W1p.restrictL hW (A s)) -
        TauCeti.W1p.valueL (TauCeti.W1p.restrictL hW (B s)) := by
  rw [EllipticPDE.exteriorFormH1ValueL_apply, EllipticPDE.restrictExteriorFormH1L_apply,
    PiLp.sub_apply, map_sub, ← TauCeti.W1p.valueL_apply, map_sub]

private lemma restrictExteriorFormH1L_comp {U W Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hUW : U ≤ W) (hWΩ : W ≤ Ω) (hUΩ : U ≤ Ω) (v : EllipticPDE.ExteriorFormH1 Ω) :
    EllipticPDE.restrictExteriorFormH1L hUW (EllipticPDE.restrictExteriorFormH1L hWΩ v) =
      EllipticPDE.restrictExteriorFormH1L hUΩ v := by
  refine PiLp.ext fun s ↦ ?_
  rw [EllipticPDE.restrictExteriorFormH1L_apply, EllipticPDE.restrictExteriorFormH1L_apply,
    EllipticPDE.restrictExteriorFormH1L_apply]
  refine TauCeti.W1p.restrictL_eq_of_value_ae_eq hUW ?_
  have hmU := ae_mono (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hUW))
  exact ((TauCeti.W1p.value_restrictL_ae hWΩ (v s)).filter_mono hmU).trans
    (TauCeti.W1p.value_restrictL_ae hUΩ (v s)).symm

private lemma val_norm_tendsto_zero_of_weak_subseq
    {Ω W : Opens (EuclideanSpace ℝ (Fin n))} (hWΩ' : W ≤ Ω)
    (hWc : IsCompact (closure (W : Set (EuclideanSpace ℝ (Fin n)))))
    (hWΩ : closure (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {F : ℕ → EllipticPDE.ExteriorFormH1 Ω} {F_lim : EllipticPDE.ExteriorFormH1 Ω}
    {φ : ℕ → ℕ} {B : ℝ} (hB : ∀ j, ‖F j‖ ≤ B)
    (hweak : Filter.Tendsto (fun k ↦ toWeakSpace ℝ (EllipticPDE.ExteriorFormH1 Ω) (F (φ k)))
      Filter.atTop (𝓝 (toWeakSpace ℝ (EllipticPDE.ExteriorFormH1 Ω) F_lim))) :
    Filter.Tendsto
      (fun k ↦ ‖EllipticPDE.exteriorFormH1ValueL (EllipticPDE.restrictExteriorFormH1L hWΩ'
        (F (φ k) - F_lim))‖) Filter.atTop (𝓝 0) := by
  let K_s : TauCeti.W1p volume Ω 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    (TauCeti.W1p.valueL (mu := volume) (Omega := W) (p := 2)).comp (TauCeti.W1p.restrictL hWΩ')
  have hK : IsCompactOperator K_s := TauCeti.W1p.isCompactOperator_valueL_restrictL hWc hWΩ
  have hweak_s := tendsto_toWeakSpace_piLp_iff.mp hweak
  have hval_comp (s : Finset (Fin n)) :
      Filter.Tendsto (fun k ↦ K_s (F (φ k) s)) Filter.atTop (𝓝 (K_s (F_lim s))) :=
    tendsto_of_isCompactOperator_of_tendsto_toWeakSpace hK
      (fun k ↦ (PiLp.norm_apply_le (F (φ k)) s).trans (hB (φ k))) (hweak_s s)
  have hsq : Filter.Tendsto
      (fun k ↦ ‖EllipticPDE.exteriorFormH1ValueL (EllipticPDE.restrictExteriorFormH1L hWΩ'
        (F (φ k) - F_lim))‖ ^ 2) Filter.atTop (𝓝 0) := by
    simp_rw [PiLp.norm_sq_eq_of_L2]
    have hterm (s : Finset (Fin n)) :
        Filter.Tendsto (fun k ↦
            ‖EllipticPDE.exteriorFormH1ValueL (EllipticPDE.restrictExteriorFormH1L hWΩ'
              (F (φ k) - F_lim)) s‖ ^ 2) Filter.atTop (𝓝 0) := by
      simp_rw [restrict_valueL_sub_eq hWΩ']
      have hsub := (tendsto_iff_norm_sub_tendsto_zero.mp (hval_comp s)).pow 2
      simpa only [K_s, ContinuousLinearMap.comp_apply, zero_pow two_ne_zero] using hsub
    have hsum := tendsto_finset_sum_atTop Finset.univ _ _ fun s _ ↦ hterm s
    simpa only [Finset.sum_const_zero] using hsum
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-- **Repaired Proposition 0.1 (`prop:Mont`)**: every bounded sequence `F : ℕ → H¹(Ω; ⋀)`
of global Dirac--Beltrami solutions with `‖M‖_{L^∞(Ω)} ≤ M₀ < 1` admits a subsequence converging
weakly in `H¹(Ω; ⋀)` to a global Dirac--Beltrami solution `F_lim ∈ H¹(Ω; ⋀)` and strongly in
`H¹(U; ⋀)` on every relatively compact open subset `U ⋐ Ω`. -/
theorem prop1_diracBeltrami_montel
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) →
      (EllipticPDE.ExteriorFormFiber n →L[ℝ] EllipticPDE.ExteriorFormFiber n)}
    {M₀ : ℝ} (hM : EllipticPDE.IsUniformlyEllipticBeltramiCoeff Ω M M₀)
    {F : ℕ → EllipticPDE.ExteriorFormH1 Ω}
    (hF : ∀ j, EllipticPDE.IsDiracBeltramiSol Ω M (F j))
    (hbd : ∃ B : ℝ, ∀ j, ‖F j‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (F_lim : EllipticPDE.ExteriorFormH1 Ω),
      StrictMono φ ∧ EllipticPDE.IsDiracBeltramiSol Ω M F_lim ∧
        Filter.Tendsto (fun k ↦ toWeakSpace ℝ (EllipticPDE.ExteriorFormH1 Ω) (F (φ k)))
          Filter.atTop (𝓝 (toWeakSpace ℝ (EllipticPDE.ExteriorFormH1 Ω) F_lim)) ∧
        ∀ (U : Opens (EuclideanSpace ℝ (Fin n))),
          IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))) →
          ∀ hU : closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆
            (Ω : Set (EuclideanSpace ℝ (Fin n))),
            Filter.Tendsto
              (fun k ↦ EllipticPDE.restrictExteriorFormH1L (subset_closure.trans hU) (F (φ k)))
              Filter.atTop
              (𝓝 (EllipticPDE.restrictExteriorFormH1L (subset_closure.trans hU) F_lim)) := by
  obtain ⟨B, hB⟩ := hbd
  obtain ⟨φ, F_lim, hφ, hweak⟩ :=
    exists_subseq_tendsto_toWeakSpace_piLp
      (fun u hu ↦ TauCeti.W1p.exists_subseq_tendsto_toWeakSpace
        (mu := volume) (Omega := Ω) (p := 2) (by norm_num) (by simp) hu)
      ⟨B, hB⟩
  have hF_lim : EllipticPDE.IsDiracBeltramiSol Ω M F_lim :=
    isDiracBeltramiSol_of_tendsto_toWeakSpace (fun k ↦ hF (φ k)) hweak
  refine ⟨φ, F_lim, hφ, hF_lim, hweak, fun U hUc hU ↦ ?_⟩
  obtain ⟨W, hUW, hWc, hWΩ⟩ := exists_between_compact_closure_open hUc hU
  have hWΩ' : W ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ)
  have hval_norm := val_norm_tendsto_zero_of_weak_subseq hWΩ' hWc hWΩ hB hweak
  obtain ⟨C, _, hC⟩ := EllipticPDE.norm_exteriorFormH1_le_of_isDiracBeltramiSol
    (hM.mono hWΩ') hUc hUW
  have hUW' : U ≤ W := SetLike.coe_subset_coe.mp (subset_closure.trans hUW)
  have hU' : U ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hU)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun k ↦ C * ‖EllipticPDE.exteriorFormH1ValueL
      (EllipticPDE.restrictExteriorFormH1L hWΩ' (F (φ k) - F_lim))‖) (fun k ↦ ?_) ?_
  · have hdiff_sol : EllipticPDE.IsDiracBeltramiSol W M
        (EllipticPDE.restrictExteriorFormH1L hWΩ' (F (φ k) - F_lim)) :=
      ((hF (φ k)).sub hF_lim).restrictL hWΩ'
    have hCk := hC (EllipticPDE.restrictExteriorFormH1L hWΩ' (F (φ k) - F_lim)) hdiff_sol
    have hlhs :
        EllipticPDE.restrictExteriorFormH1L hUW'
            (EllipticPDE.restrictExteriorFormH1L hWΩ' (F (φ k) - F_lim)) =
          EllipticPDE.restrictExteriorFormH1L hU' (F (φ k)) -
            EllipticPDE.restrictExteriorFormH1L hU' F_lim :=
      (restrictExteriorFormH1L_comp hUW' hWΩ' hU' (F (φ k) - F_lim)).trans
        (map_sub (EllipticPDE.restrictExteriorFormH1L hU') (F (φ k)) F_lim)
    exact (congrArg norm hlhs.symm).trans_le hCk
  · simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hval_norm

/-- **Repaired Proposition 0.1 (`prop:Mont`) on a smooth bounded domain**: specializes
`prop1_diracBeltrami_montel` to a smooth bounded domain
`TauCeti.PDE.IsSmoothBoundedDomain`. -/
theorem prop1_diracBeltrami_montel_c2Domain
    {ΩSet : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain ΩSet)
    {M : EuclideanSpace ℝ (Fin n) →
      (EllipticPDE.ExteriorFormFiber n →L[ℝ] EllipticPDE.ExteriorFormFiber n)}
    {M₀ : ℝ}
    (hM : EllipticPDE.IsUniformlyEllipticBeltramiCoeff ⟨ΩSet, hΩ.isOpen⟩ M M₀)
    {F : ℕ → EllipticPDE.ExteriorFormH1 ⟨ΩSet, hΩ.isOpen⟩}
    (hF : ∀ j, EllipticPDE.IsDiracBeltramiSol ⟨ΩSet, hΩ.isOpen⟩ M (F j))
    (hbd : ∃ B : ℝ, ∀ j, ‖F j‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (F_lim : EllipticPDE.ExteriorFormH1 ⟨ΩSet, hΩ.isOpen⟩),
      StrictMono φ ∧ EllipticPDE.IsDiracBeltramiSol ⟨ΩSet, hΩ.isOpen⟩ M F_lim ∧
        Filter.Tendsto
          (fun k ↦ toWeakSpace ℝ (EllipticPDE.ExteriorFormH1 ⟨ΩSet, hΩ.isOpen⟩) (F (φ k)))
          Filter.atTop (𝓝 (toWeakSpace ℝ (EllipticPDE.ExteriorFormH1 ⟨ΩSet, hΩ.isOpen⟩) F_lim)) ∧
        ∀ (U : Opens (EuclideanSpace ℝ (Fin n))),
          IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))) →
          ∀ hU : closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ ΩSet,
            Filter.Tendsto
              (fun k ↦ EllipticPDE.restrictExteriorFormH1L (subset_closure.trans hU) (F (φ k)))
              Filter.atTop
              (𝓝 (EllipticPDE.restrictExteriorFormH1L (subset_closure.trans hU) F_lim)) :=
  prop1_diracBeltrami_montel hM hF hbd

/-- **Theorem 0.3 (`thm:main`), general open-domain form**: given a sequence of local
Dirac--Beltrami solutions `F : ℕ → ℝⁿ → ⋀(ℝⁿ)` on an open set `Ω` (with `‖M‖_{L^∞(Ω)} ≤ M₀ < 1`)
that is uniformly bounded in `L²(W)` on every relatively compact open `W ⋐ Ω`, for every `U ⋐ Ω`
there exist a subsequence `φ` and a solution `F_U ∈ H¹(U; ⋀)` such that every sequence of
`H¹(U; ⋀)` representatives of `F` converges strongly in `H¹(U; ⋀)` along `φ` to `F_U`. -/
theorem thm3_diracBeltrami_montel_loc
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) →
      (EllipticPDE.ExteriorFormFiber n →L[ℝ] EllipticPDE.ExteriorFormFiber n)}
    {M₀ : ℝ} (hM : EllipticPDE.IsUniformlyEllipticBeltramiCoeff Ω M M₀)
    {F : ℕ → EuclideanSpace ℝ (Fin n) → EllipticPDE.ExteriorFormFiber n}
    (hF : ∀ j, EllipticPDE.IsDiracBeltramiSolLoc Ω M (F j))
    (hL2 : ∀ W : Opens (EuclideanSpace ℝ (Fin n)),
      IsCompact (closure (W : Set (EuclideanSpace ℝ (Fin n)))) →
      closure (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      ∃ B : ℝ, ∀ j (F_W : EllipticPDE.ExteriorFormH1 W),
        (∀ s : Finset (Fin n),
          (TauCeti.W1p.value (F_W s) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑W]
            fun x ↦ F j x s) →
        ‖EllipticPDE.exteriorFormH1ValueL F_W‖ ≤ B)
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hUc : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))))
    (hUΩ : closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (φ : ℕ → ℕ) (F_U : EllipticPDE.ExteriorFormH1 U),
      StrictMono φ ∧ EllipticPDE.IsDiracBeltramiSol U M F_U ∧
        ∀ w : ℕ → EllipticPDE.ExteriorFormH1 U,
          (∀ j s, (TauCeti.W1p.value (w j s) : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict ↑U] fun x ↦ F j x s) →
          Filter.Tendsto (fun k ↦ w (φ k)) Filter.atTop (𝓝 F_U) := by
  obtain ⟨V, hUV, hVc, hVΩ⟩ := exists_between_compact_closure_open hUc hUΩ
  obtain ⟨W, hVW, hWc, hWΩ⟩ := exists_between_compact_closure_open hVc hVΩ
  let hUV' : U ≤ V := SetLike.coe_subset_coe.mp (subset_closure.trans hUV)
  let hVW' : V ≤ W := SetLike.coe_subset_coe.mp (subset_closure.trans hVW)
  let hWΩ' : W ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ)
  let hVΩ' : V ≤ Ω := hVW'.trans hWΩ'
  have hrep_W (j : ℕ) : ∃ F_W : EllipticPDE.ExteriorFormH1 W,
      ∀ s : Finset (Fin n),
        (TauCeti.W1p.value (F_W s) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑W]
          fun x ↦ F j x s :=
    (EllipticPDE.memExteriorFormH1Loc_iff.mp
      (EllipticPDE.isDiracBeltramiSolLoc_iff.mp (hF j)).1) W hWΩ hWc
  choose rep_W hrep_W_ae using hrep_W
  let hrep_V (j : ℕ) : EllipticPDE.ExteriorFormH1 V :=
    EllipticPDE.restrictExteriorFormH1L hVW' (rep_W j)
  have hrep_V_ae (j : ℕ) (s : Finset (Fin n)) :
      (TauCeti.W1p.value (hrep_V j s) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑V]
        fun x ↦ F j x s := by
    change (TauCeti.W1p.value (EllipticPDE.restrictExteriorFormH1L hVW' (rep_W j) s) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑V] fun x ↦ F j x s
    rw [EllipticPDE.restrictExteriorFormH1L_apply]
    exact (TauCeti.W1p.value_restrictL_ae hVW' (rep_W j s)).trans
      ((hrep_W_ae j s).filter_mono (ae_mono (Measure.restrict_mono_set volume hVW')))
  have hV_sol (j : ℕ) : EllipticPDE.IsDiracBeltramiSol V M (hrep_V j) :=
    (EllipticPDE.isDiracBeltramiSolLoc_iff.mp (hF j)).2 V hVΩ hVc (hrep_V j) (hrep_V_ae j)
  obtain ⟨B₀, hB₀⟩ := hL2 W hWc hWΩ
  obtain ⟨C, hCpos, hC⟩ := diracBeltrami_interior_h1_bound_loc hM hVW hWc hWΩ
  have hV_bd : ∃ B : ℝ, ∀ j, ‖hrep_V j‖ ≤ B :=
    ⟨C * B₀, fun j ↦ (hC (hF j) (hrep_V j) (hrep_V_ae j) (rep_W j) (hrep_W_ae j)).trans
      (mul_le_mul_of_nonneg_left (hB₀ j (rep_W j) (hrep_W_ae j)) hCpos.le)⟩
  obtain ⟨φ, F_Vlim, hφ, hFVlim_sol, -, hV_tend⟩ :=
    prop1_diracBeltrami_montel (hM.mono hVΩ') hV_sol hV_bd
  refine ⟨φ, EllipticPDE.restrictExteriorFormH1L hUV' F_Vlim, hφ, hFVlim_sol.restrictL hUV',
    fun w hw ↦ ?_⟩
  have hw_eq (j : ℕ) : w j = EllipticPDE.restrictExteriorFormH1L hUV' (hrep_V j) := by
    refine PiLp.ext fun s ↦ TauCeti.W1p.ext_value (Lp.ext ?_)
    have hmU := ae_mono (Measure.restrict_mono_set volume hUV')
    rw [EllipticPDE.restrictExteriorFormH1L_apply]
    exact (hw j s).trans (((hrep_V_ae j s).filter_mono hmU).symm.trans
      (TauCeti.W1p.value_restrictL_ae hUV' (hrep_V j s)).symm)
  simpa only [hw_eq] using hV_tend U hUc hUV

/-- **Theorem 0.3 (`thm:main`)** on a bounded domain `ΩSet ⊆ ℝⁿ` and smooth relatively
compact subset `U ⋐ ΩSet` (with `F_U ∈ H¹(U; ⋀)` correcting the paper's `W¹'²(Ω)` typo). -/
theorem thm3_diracBeltrami_montel_loc_smooth
    {ΩSet : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen ΩSet ∧ IsPreconnected ΩSet ∧ ΩSet.Nonempty ∧ Bornology.IsBounded ΩSet)
    {M : EuclideanSpace ℝ (Fin n) →
      (EllipticPDE.ExteriorFormFiber n →L[ℝ] EllipticPDE.ExteriorFormFiber n)}
    {M₀ : ℝ}
    (hM : EllipticPDE.IsUniformlyEllipticBeltramiCoeff ⟨ΩSet, hΩ.1⟩ M M₀)
    {F : ℕ → EuclideanSpace ℝ (Fin n) → EllipticPDE.ExteriorFormFiber n}
    (hF : ∀ j, EllipticPDE.IsDiracBeltramiSolLoc ⟨ΩSet, hΩ.1⟩ M (F j))
    (hL2 : ∀ W : Opens (EuclideanSpace ℝ (Fin n)),
      IsCompact (closure (W : Set (EuclideanSpace ℝ (Fin n)))) →
      closure (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ ΩSet →
      ∃ B : ℝ, ∀ j (F_W : EllipticPDE.ExteriorFormH1 W),
        (∀ s : Finset (Fin n),
          (TauCeti.W1p.value (F_W s) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑W]
            fun x ↦ F j x s) →
        ‖EllipticPDE.exteriorFormH1ValueL F_W‖ ≤ B)
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hU_smooth : TauCeti.PDE.IsSmoothBoundedDomain (U : Set (EuclideanSpace ℝ (Fin n))))
    (hUΩ : closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ ΩSet) :
    ∃ (φ : ℕ → ℕ) (F_U : EllipticPDE.ExteriorFormH1 U),
      StrictMono φ ∧ EllipticPDE.IsDiracBeltramiSol U M F_U ∧
        ∀ w : ℕ → EllipticPDE.ExteriorFormH1 U,
          (∀ j s, (TauCeti.W1p.value (w j s) : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict ↑U] fun x ↦ F j x s) →
          Filter.Tendsto (fun k ↦ w (φ k)) Filter.atTop (𝓝 F_U) :=
  thm3_diracBeltrami_montel_loc (Ω := ⟨ΩSet, hΩ.1⟩) hM hF hL2 hU_smooth.isCompact_closure hUΩ

end MontelTheorems

/-! ### Section 4: Non-Vacuity Witness -/

section Witness

private lemma ae_zero_of_w1pPartialDerivL_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : TauCeti.W1p volume Ω 2} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : (TauCeti.W1p.gradient u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict ↑Ω] fun x ↦ gradient f x)
    (i : Fin 2) (hi : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪gradient f x,
      EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 0) :
    TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i u = 0 := by
  refine Lp.ext ?_
  filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae (Ω := Ω) i u, hg,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with x hpx hgx hz
  rw [hpx, hgx, hi x, hz, Pi.zero_apply]

private lemma w1pPartialDerivL_coord0 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : TauCeti.W1p volume Ω 2}
    (hg : (TauCeti.W1p.gradient u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict ↑Ω] fun x ↦ gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 u : EuclideanSpace ℝ (Fin 2) → ℝ) x = 1 := by
  have hgrad (x : EuclideanSpace ℝ (Fin 2)) :
      gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x = EuclideanSpace.single 0 (1 : ℝ) := by
    have hfd : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
        ext y
        rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
        simp
      rw [heq]
      exact ContinuousLinearMap.hasFDerivAt _
    exact hfd.gradient
  filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae (Ω := Ω) 0 u, hg] with x hpx hgx
  rw [hpx, hgx, hgrad x]
  simp

private lemma w1pPartialDerivL_negHalf_coord1 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {w : TauCeti.W1p volume Ω 2}
    (hg : (TauCeti.W1p.gradient w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict ↑Ω]
        fun x ↦ gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * y 1) x) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 w : EuclideanSpace ℝ (Fin 2) → ℝ) x =
        -(1 / 2 : ℝ) := by
  have hgrad (x : EuclideanSpace ℝ (Fin 2)) :
      gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * y 1) x =
        (-(1 / 2 : ℝ)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    have hfd : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * y 1)
        ((-(1 / 2 : ℝ)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * y 1) =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
            ((-(1 / 2 : ℝ)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
        ext y
        rw [InnerProductSpace.toDual_apply_apply, inner_smul_left,
          EuclideanSpace.inner_single_left]
        simp
      rw [heq]
      exact ContinuousLinearMap.hasFDerivAt _
    exact hfd.gradient
  filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae (Ω := Ω) 1 w, hg] with x hpx hgx
  rw [hpx, hgx, hgrad x]
  simp [inner_smul_left]

private lemma exteriorDerivFormL_topForm_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (W₀ : TauCeti.W1p volume Ω 2) :
    EllipticPDE.exteriorDerivFormL (singlePiLpL (n := 2) Finset.univ W₀) = 0 := by
  refine PiLp.ext fun t ↦ ?_
  rw [EllipticPDE.exteriorDerivFormL_apply, PiLp.zero_apply]
  refine Finset.sum_eq_zero fun i hit ↦ ?_
  have hne : t.erase i ≠ Finset.univ :=
    fun h ↦ Finset.notMem_erase i t (h ▸ Finset.mem_univ i)
  rw [singlePiLpL_apply, ite_eq_right hne, map_zero, smul_zero]

private lemma codifferentialFormL_zeroForm_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (U₀ : TauCeti.W1p volume Ω 2) :
    EllipticPDE.codifferentialFormL (EllipticPDE.zeroFormOfW1p U₀) = 0 := by
  refine PiLp.ext fun s ↦ ?_
  rw [EllipticPDE.codifferentialFormL_apply, PiLp.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [EllipticPDE.zeroFormOfW1p_apply, ite_eq_right (Finset.insert_ne_empty i s), map_zero,
    smul_zero]

private lemma singlePiLpL_apply_of_ne {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s t : Finset (Fin n)} (h : t ≠ s) (u : X) :
    singlePiLpL (n := n) s u t = 0 := by
  rw [singlePiLpL_apply, ite_eq_right_iff.mpr fun ht ↦ (h ht).elim]

private lemma zeroFormOfW1p_apply_empty {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u₀ : TauCeti.W1p volume Ω 2) :
    EllipticPDE.zeroFormOfW1p u₀ ∅ = u₀ := by
  rw [EllipticPDE.zeroFormOfW1p_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

private lemma zeroFormOfW1p_apply_of_ne {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {s : Finset (Fin n)} (h : s ≠ ∅) (u₀ : TauCeti.W1p volume Ω 2) :
    EllipticPDE.zeroFormOfW1p u₀ s = 0 := by
  rw [EllipticPDE.zeroFormOfW1p_apply, ite_eq_right_iff.mpr fun hs ↦ (h hs).elim]

private lemma witness_U0_d1 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {U₀ : TauCeti.W1p volume Ω 2}
    (hU₀_grad : (TauCeti.W1p.gradient U₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict ↑Ω] fun x ↦ gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x) :
    TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 U₀ = 0 := by
  refine ae_zero_of_w1pPartialDerivL_eq_zero hU₀_grad 1 fun x ↦ ?_
  have hfd : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
      ext y
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
      simp
    rw [heq]
    exact ContinuousLinearMap.hasFDerivAt _
  rw [hfd.gradient, EuclideanSpace.inner_single_right]
  norm_num

private lemma witness_W0_d0 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {W₀ : TauCeti.W1p volume Ω 2}
    (hW₀_grad : (TauCeti.W1p.gradient W₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict ↑Ω]
        fun x ↦ gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * y 1) x) :
    TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 W₀ = 0 := by
  refine ae_zero_of_w1pPartialDerivL_eq_zero hW₀_grad 0 fun x ↦ ?_
  have hfd : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * y 1)
      ((-(1 / 2 : ℝ)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * y 1) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          ((-(1 / 2 : ℝ)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
      ext y
      rw [InnerProductSpace.toDual_apply_apply, inner_smul_left,
        EuclideanSpace.inner_single_left]
      simp
    rw [heq]
    exact ContinuousLinearMap.hasFDerivAt _
  rw [hfd.gradient, real_inner_smul_left, EuclideanSpace.inner_single_left]
  norm_num

private lemma witness_hd_comp_zero_left {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (U₀ : TauCeti.W1p volume Ω 2) :
    (EllipticPDE.exteriorDerivFormL (EllipticPDE.zeroFormOfW1p U₀)).ofLp {0} =
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 U₀ := by
  have hs0_sign : (TauCeti.ExteriorAlgebra.basisEraseSign (0 : Fin 2) ({0} : Finset (Fin 2)) :
      ℝ) = 1 := by
    have hf : ({0} : Finset (Fin 2)).filter (· < (0 : Fin 2)) = ∅ := by decide
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hf]
    simp
  have he0 : ({0} : Finset (Fin 2)).erase 0 = ∅ := by decide
  rw [EllipticPDE.exteriorDerivFormL_apply]
  trans (TauCeti.ExteriorAlgebra.basisEraseSign (0 : Fin 2) ({0} : Finset (Fin 2)) : ℝ) •
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 ((EllipticPDE.zeroFormOfW1p U₀).ofLp
        (({0} : Finset (Fin 2)).erase 0))
  · exact Finset.sum_singleton _ _
  · rw [he0, zeroFormOfW1p_apply_empty, hs0_sign, one_smul]

private lemma witness_hd_comp_zero_right {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (W₀ : TauCeti.W1p volume Ω 2) :
    (EllipticPDE.codifferentialFormL (singlePiLpL (n := 2) Finset.univ W₀)).ofLp {0} =
      -(TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 W₀) := by
  have hs10_sign : (TauCeti.ExteriorAlgebra.basisEraseSign (1 : Fin 2) ({0} : Finset (Fin 2)) :
      ℝ) = -1 := by
    have hf : ({0} : Finset (Fin 2)).filter (· < (1 : Fin 2)) = {0} := by decide
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hf]
    simp
  have hf1 : Finset.univ.filter (fun i : Fin 2 ↦ i ∉ ({0} : Finset (Fin 2))) = {1} := by decide
  have heq : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = Finset.univ := by decide
  rw [EllipticPDE.codifferentialFormL_apply, hf1]
  trans (TauCeti.ExteriorAlgebra.basisEraseSign (1 : Fin 2) ({0} : Finset (Fin 2)) : ℝ) •
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1
        ((singlePiLpL (n := 2) Finset.univ W₀).ofLp (insert 1 {0}))
  · exact Finset.sum_singleton _ _
  · rw [singlePiLpL_apply, ite_eq_left_iff.mpr fun h ↦ (h heq).elim, hs10_sign, neg_one_smul]

private lemma witness_hd_comp_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {U₀ W₀ : TauCeti.W1p volume Ω 2}
    (hU₀_grad : (TauCeti.W1p.gradient U₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict ↑Ω] fun x ↦ gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x)
    (hW₀_grad : (TauCeti.W1p.gradient W₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict ↑Ω]
        fun x ↦ gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * y 1) x) :
    (EllipticPDE.exteriorDerivFormL (EllipticPDE.zeroFormOfW1p U₀)).ofLp {0} =
      ((2 : ℝ) • EllipticPDE.codifferentialFormL
        (singlePiLpL (n := 2) Finset.univ W₀)).ofLp {0} := by
  simp only [PiLp.smul_apply, witness_hd_comp_zero_left, witness_hd_comp_zero_right, smul_neg]
  refine Lp.ext ?_
  filter_upwards [w1pPartialDerivL_coord0 hU₀_grad,
    w1pPartialDerivL_negHalf_coord1 hW₀_grad,
    Lp.coeFn_neg ((2 : ℝ) • TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 W₀),
    Lp.coeFn_smul (2 : ℝ) (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 W₀)] with x hx0 hx1 hneg hsm
  rw [hx0, hneg, Pi.neg_apply, hsm, Pi.smul_apply, hx1, smul_eq_mul]
  norm_num

private lemma witness_hd_comp_one_left {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {U₀ : TauCeti.W1p volume Ω 2} (hU₀_d1 : TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1 U₀ = 0) :
    (EllipticPDE.exteriorDerivFormL (EllipticPDE.zeroFormOfW1p U₀)).ofLp {1} = 0 := by
  have he1 : ({1} : Finset (Fin 2)).erase 1 = ∅ := by decide
  rw [EllipticPDE.exteriorDerivFormL_apply]
  trans (TauCeti.ExteriorAlgebra.basisEraseSign (1 : Fin 2) ({1} : Finset (Fin 2)) : ℝ) •
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 1
        ((EllipticPDE.zeroFormOfW1p U₀).ofLp (({1} : Finset (Fin 2)).erase 1))
  · exact Finset.sum_singleton _ _
  · rw [he1, zeroFormOfW1p_apply_empty, hU₀_d1, smul_zero]

private lemma witness_hd_comp_one_right {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {W₀ : TauCeti.W1p volume Ω 2} (hW₀_d0 : TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0 W₀ = 0) :
    (EllipticPDE.codifferentialFormL (singlePiLpL (n := 2) Finset.univ W₀)).ofLp {1} = 0 := by
  have hf0 : Finset.univ.filter (fun i : Fin 2 ↦ i ∉ ({1} : Finset (Fin 2))) = {0} := by decide
  have heq : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = Finset.univ := by decide
  rw [EllipticPDE.codifferentialFormL_apply, hf0]
  trans (TauCeti.ExteriorAlgebra.basisEraseSign (0 : Fin 2) ({1} : Finset (Fin 2)) : ℝ) •
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 0
        ((singlePiLpL (n := 2) Finset.univ W₀).ofLp (insert 0 {1}))
  · exact Finset.sum_singleton _ _
  · rw [singlePiLpL_apply, ite_eq_left_iff.mpr fun h ↦ (h heq).elim, hW₀_d0, smul_zero]

private lemma witness_hd_comp_empty {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (U₀ W₀ : TauCeti.W1p volume Ω 2) :
    (EllipticPDE.exteriorDerivFormL (EllipticPDE.zeroFormOfW1p U₀)).ofLp ∅ =
      ((2 : ℝ) • EllipticPDE.codifferentialFormL
        (singlePiLpL (n := 2) Finset.univ W₀)).ofLp ∅ := by
  have hl : (EllipticPDE.exteriorDerivFormL (EllipticPDE.zeroFormOfW1p U₀)).ofLp ∅ = 0 := by
    rw [EllipticPDE.exteriorDerivFormL_apply]
    exact Finset.sum_empty
  have hr : (EllipticPDE.codifferentialFormL (singlePiLpL (n := 2) Finset.univ W₀)).ofLp ∅ =
      0 := by
    rw [EllipticPDE.codifferentialFormL_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : (insert i ∅ : Finset (Fin 2)) ≠ Finset.univ := by fin_cases i <;> decide
    rw [singlePiLpL_apply_of_ne hne, map_zero, smul_zero]
  simp only [PiLp.smul_apply, hl, hr, smul_zero]

private lemma witness_hd_comp_univ {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (U₀ W₀ : TauCeti.W1p volume Ω 2) :
    (EllipticPDE.exteriorDerivFormL (EllipticPDE.zeroFormOfW1p U₀)).ofLp Finset.univ =
      ((2 : ℝ) • EllipticPDE.codifferentialFormL
        (singlePiLpL (n := 2) Finset.univ W₀)).ofLp Finset.univ := by
  have hl : (EllipticPDE.exteriorDerivFormL (EllipticPDE.zeroFormOfW1p U₀)).ofLp Finset.univ =
      0 := by
    rw [EllipticPDE.exteriorDerivFormL_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : (Finset.univ.erase i : Finset (Fin 2)) ≠ ∅ := by fin_cases i <;> decide
    rw [zeroFormOfW1p_apply_of_ne hne, map_zero, smul_zero]
  have hr : (EllipticPDE.codifferentialFormL (singlePiLpL (n := 2) Finset.univ W₀)).ofLp
      Finset.univ = 0 := by
    rw [EllipticPDE.codifferentialFormL_apply]
    have hf : Finset.univ.filter (fun i : Fin 2 ↦ i ∉ (Finset.univ : Finset (Fin 2))) = ∅ := by
      simp
    rw [hf, Finset.sum_empty]
  simp only [PiLp.smul_apply, hl, hr, smul_zero]

private lemma witness_hd_eq_two_codiff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {U₀ W₀ : TauCeti.W1p volume Ω 2}
    (hU₀_grad : (TauCeti.W1p.gradient U₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict ↑Ω] fun x ↦ gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x)
    (hW₀_grad : (TauCeti.W1p.gradient W₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict ↑Ω]
        fun x ↦ gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * y 1) x) :
    EllipticPDE.exteriorDerivFormL
        (EllipticPDE.zeroFormOfW1p U₀ + singlePiLpL (n := 2) Finset.univ W₀) =
      (2 : ℝ) • EllipticPDE.codifferentialFormL
        (EllipticPDE.zeroFormOfW1p U₀ + singlePiLpL (n := 2) Finset.univ W₀) := by
  have hmap1 := (map_add (EllipticPDE.exteriorDerivFormL (Ω := Ω))
    (EllipticPDE.zeroFormOfW1p U₀) (singlePiLpL (n := 2) Finset.univ W₀)).trans
    (by rw [exteriorDerivFormL_topForm_eq_zero, add_zero])
  have hmap2 := (map_add (EllipticPDE.codifferentialFormL (Ω := Ω))
    (EllipticPDE.zeroFormOfW1p U₀) (singlePiLpL (n := 2) Finset.univ W₀)).trans
    (by rw [codifferentialFormL_zeroForm_eq_zero, zero_add])
  rw [hmap1, hmap2]
  have hU₀_d1 := witness_U0_d1 hU₀_grad
  have hW₀_d0 := witness_W0_d0 hW₀_grad
  refine PiLp.ext fun s ↦ ?_
  have hs : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by revert s; decide
  rcases hs with rfl | rfl | rfl | rfl
  · exact witness_hd_comp_empty U₀ W₀
  · exact witness_hd_comp_zero hU₀_grad hW₀_grad
  · simp only [PiLp.smul_apply, witness_hd_comp_one_left hU₀_d1,
      witness_hd_comp_one_right hW₀_d0, smul_zero]
  · exact witness_hd_comp_univ U₀ W₀

private lemma witness_exists_base_form :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
    let M : EuclideanSpace ℝ (Fin 2) →
        (EllipticPDE.ExteriorFormFiber 2 →L[ℝ] EllipticPDE.ExteriorFormFiber 2) :=
      fun _ ↦ (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ (EllipticPDE.ExteriorFormFiber 2)
    ∃ F₀ : EllipticPDE.ExteriorFormH1 Ω,
      EllipticPDE.IsDiracBeltramiSol Ω M F₀ ∧ F₀ ≠ 0 := by
  intro Ω M
  let u₀Fun : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  let w₀Fun : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(1 / 2 : ℝ) * x 1
  have hu₀_cd : ContDiff ℝ 1 u₀Fun :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hw₀_cd : ContDiff ℝ 1 w₀Fun :=
    ((-(1 / 2 : ℝ)) •
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).contDiff
  obtain ⟨U₀, hU₀_val, hU₀_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
      (Omega := Ω) (p := 2) isOpen_univ hu₀_cd.contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
      Metric.ball_subset_closedBall (Set.subset_univ _)
  obtain ⟨W₀, _, hW₀_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
      (Omega := Ω) (p := 2) isOpen_univ hw₀_cd.contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
      Metric.ball_subset_closedBall (Set.subset_univ _)
  let F₀ : EllipticPDE.ExteriorFormH1 Ω :=
    EllipticPDE.zeroFormOfW1p U₀ + singlePiLpL (n := 2) Finset.univ W₀
  have hd_eq : EllipticPDE.exteriorDerivFormL F₀ =
      (2 : ℝ) • EllipticPDE.codifferentialFormL F₀ :=
    witness_hd_eq_two_codiff hU₀_grad hW₀_grad
  have hF₀_sol : EllipticPDE.IsDiracBeltramiSol Ω M F₀ := by
    have hL2_eq : EllipticPDE.hodgeDiracMinusL F₀ =
        (1 / 3 : ℝ) • EllipticPDE.hodgeDiracPlusL F₀ := by
      rw [EllipticPDE.hodgeDiracMinusL_apply, EllipticPDE.hodgeDiracPlusL_apply, hd_eq]
      module
    rw [EllipticPDE.isDiracBeltramiSol_iff, hL2_eq]
    have hae (s : Finset (Fin 2)) := Lp.coeFn_smul (1 / 3 : ℝ) (EllipticPDE.hodgeDiracPlusL F₀ s)
    filter_upwards [ae_all_iff.mpr hae] with x hx
    refine PiLp.ext fun s ↦ ?_
    rw [EllipticPDE.exteriorFormL2ToFun_apply, PiLp.smul_apply, hx s, Pi.smul_apply, smul_eq_mul]
    dsimp only [M]
    rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
      EllipticPDE.exteriorFormL2ToFun_apply, smul_eq_mul]
  have hF₀_ne : F₀ ≠ 0 := by
    intro h0
    have hU0 : U₀ = 0 := by
      have hne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
      have hc := congrArg (fun G : EllipticPDE.ExteriorFormH1 Ω ↦ G ∅) h0
      simpa [F₀, EllipticPDE.zeroFormOfW1p_apply, singlePiLpL_apply, hne] using hc
    have hae0 : u₀Fun =ᵐ[volume.restrict ↑Ω] (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      have hv0 : (TauCeti.W1p.value U₀ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict ↑Ω]
          0 := by
        rw [hU0, ← TauCeti.W1p.valueL_apply, map_zero]
        exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      exact hU₀_val.symm.trans hv0
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ { x | 0 < x 0 }
    have hS_open : IsOpen S :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
    have hx_mem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ S := by
      refine ⟨?_, by simp⟩
      change EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2
      rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
      simp
    have hS_pos : 0 < volume S := hS_open.measure_pos volume ⟨_, hx_mem⟩
    have hS_null : volume S = 0 := by
      have hae1 : ∀ᵐ x ∂volume,
          x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) → u₀Fun x = 0 :=
        (MeasureTheory.ae_restrict_iff' Ω.isOpen.measurableSet).mp hae0
      have hae' : volume { x | x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧ u₀Fun x ≠ 0 } = 0 := by
        rw [ae_iff] at hae1
        simpa only [not_imp] using hae1
      have hS_sub : S ⊆ { x | x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧ u₀Fun x ≠ 0 } :=
        fun x hx ↦ ⟨hx.1, ne_of_gt hx.2⟩
      exact measure_mono_null hS_sub hae'
    exact hS_pos.ne' hS_null
  exact ⟨F₀, hF₀_sol, hF₀_ne⟩

private noncomputable abbrev witnessOmega : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 2, Metric.isOpen_ball⟩

private noncomputable abbrev witnessU : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

private noncomputable abbrev witnessM : EuclideanSpace ℝ (Fin 2) →
    (EllipticPDE.ExteriorFormFiber 2 →L[ℝ] EllipticPDE.ExteriorFormFiber 2) :=
  fun _ ↦ (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ (EllipticPDE.ExteriorFormFiber 2)

private noncomputable def witnessF (j : ℕ) : EllipticPDE.ExteriorFormH1 witnessOmega :=
  ((j : ℝ) + 1)⁻¹ • Classical.choose witness_exists_base_form

private lemma witness_M_elliptic :
    EllipticPDE.IsUniformlyEllipticBeltramiCoeff witnessOmega witnessM (1 / 3 : ℝ) := by
  rw [EllipticPDE.isUniformlyEllipticBeltramiCoeff_iff]
  refine ⟨by norm_num, by norm_num, Filter.Eventually.of_forall fun _ ↦ ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  calc (1 / 3 : ℝ) * ‖ContinuousLinearMap.id ℝ (EllipticPDE.ExteriorFormFiber 2)‖
      ≤ (1 / 3 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num)
    _ = 1 / 3 := by ring

private lemma witness_M_ne_zero : witnessM ≠ 0 := by
  intro h0
  let e₀ : EllipticPDE.ExteriorFormFiber 2 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hc := congrArg (fun v : EllipticPDE.ExteriorFormFiber 2 ↦ v ∅)
    (DFunLike.congr_fun (congrFun h0 0) e₀)
  simp only [witnessM, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    PiLp.smul_apply, e₀, smul_eq_mul, mul_one, Pi.zero_apply, zero_apply,
    PiLp.zero_apply] at hc
  norm_num at hc

private lemma witness_F_sol (j : ℕ) :
    EllipticPDE.IsDiracBeltramiSol witnessOmega witnessM (witnessF j) :=
  (Classical.choose_spec witness_exists_base_form).1.smul _

private lemma witness_F_bd : ∃ B : ℝ, ∀ j, ‖witnessF j‖ ≤ B := by
  refine ⟨‖Classical.choose witness_exists_base_form‖, fun j ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
  have hle : |((j : ℝ) + 1)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ h1
  change ‖((j : ℝ) + 1)⁻¹ • Classical.choose witness_exists_base_form‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  nlinarith [norm_nonneg (Classical.choose witness_exists_base_form)]

private lemma witness_F_ne : witnessF 0 ≠ witnessF 1 ∧ witnessF 0 ≠ 0 := by
  have hne := (Classical.choose_spec witness_exists_base_form).2
  have h0 : witnessF 0 = Classical.choose witness_exists_base_form := by
    dsimp only [witnessF]
    rw [Nat.cast_zero, zero_add, inv_one, one_smul]
  have h1 : witnessF 1 = (1 / 2 : ℝ) • Classical.choose witness_exists_base_form :=
    congrArg (· • Classical.choose witness_exists_base_form)
      (by norm_num : (((1 : ℕ) : ℝ) + 1)⁻¹ = 1 / 2)
  refine ⟨fun heq ↦ hne ?_, fun heq ↦ hne (h0 ▸ heq)⟩
  have hdiff : ((1 : ℝ) - (1 / 2 : ℝ)) • Classical.choose witness_exists_base_form = 0 := by
    rw [sub_smul, one_smul, ← h1, ← heq, h0, sub_self]
  exact smul_eq_zero.mp hdiff |>.resolve_left (by norm_num)

private lemma witness_c2 :
    TauCeti.PDE.IsSmoothBoundedDomain (witnessOmega : Set (EuclideanSpace ℝ (Fin 2))) :=
  TauCeti.PDE.isSmoothBoundedDomain_ball 0 (by norm_num)

private lemma witness_smooth :
    TauCeti.PDE.IsSmoothBoundedDomain (witnessU : Set (EuclideanSpace ℝ (Fin 2))) :=
  TauCeti.PDE.isSmoothBoundedDomain_ball 0 (by norm_num)

private lemma witness_U_sub :
    closure (witnessU : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (witnessOmega : Set (EuclideanSpace ℝ (Fin 2))) :=
  Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball one_lt_two)

private lemma witness_montel_subseq :
    ∃ (φ : ℕ → ℕ) (F_lim : EllipticPDE.ExteriorFormH1 witnessOmega),
      StrictMono φ ∧ EllipticPDE.IsDiracBeltramiSol witnessOmega witnessM F_lim ∧
        Filter.Tendsto (fun k ↦ toWeakSpace ℝ (EllipticPDE.ExteriorFormH1 witnessOmega)
            (witnessF (φ k)))
          Filter.atTop
          (𝓝 (toWeakSpace ℝ (EllipticPDE.ExteriorFormH1 witnessOmega) F_lim)) ∧
        Filter.Tendsto
          (fun k ↦ EllipticPDE.restrictExteriorFormH1L (U := witnessU)
            (subset_closure.trans witness_U_sub) (witnessF (φ k)))
          Filter.atTop
          (𝓝 (EllipticPDE.restrictExteriorFormH1L (U := witnessU)
            (subset_closure.trans witness_U_sub) F_lim)) := by
  obtain ⟨φ, F_lim, hφ, hFlim_sol, hweak, hstrong⟩ :=
    prop1_diracBeltrami_montel witness_M_elliptic witness_F_sol witness_F_bd
  have hlim := hstrong witnessU (isCompact_closedBall 0 1 |>.of_isClosed_subset isClosed_closure
    Metric.closure_ball_subset_closedBall) witness_U_sub
  exact ⟨φ, F_lim, hφ, hFlim_sol, hweak, hlim⟩

/-- **Non-vacuity witness for Proposition 0.1 and Theorem 0.3**: on the open planar disk
`Ω = B(0, 2) ⊆ ℝ²` with the nontrivial nonzero constant Beltrami field `M = (1/3) I` (`M₀ = 1/3`),
the sequence `F j = ((j : ℝ) + 1)⁻¹ • F₀` of non-constant `H¹(Ω; ⋀)` solutions satisfies every
hypothesis and conclusion of `prop1_diracBeltrami_montel_c2Domain` and
`thm3_diracBeltrami_montel_loc_smooth`. -/
theorem witness_diracBeltrami_montel :
    let ΩSet : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ΩSet, Metric.isOpen_ball⟩
    let USet : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨USet, Metric.isOpen_ball⟩
    let M : EuclideanSpace ℝ (Fin 2) →
        (EllipticPDE.ExteriorFormFiber 2 →L[ℝ] EllipticPDE.ExteriorFormFiber 2) :=
      fun _ ↦ (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ (EllipticPDE.ExteriorFormFiber 2)
    ∃ (F : ℕ → EllipticPDE.ExteriorFormH1 Ω),
      TauCeti.PDE.IsSmoothBoundedDomain ΩSet ∧
      TauCeti.PDE.IsSmoothBoundedDomain USet ∧
      closure USet ⊆ ΩSet ∧
      M ≠ 0 ∧
      EllipticPDE.IsUniformlyEllipticBeltramiCoeff Ω M (1 / 3 : ℝ) ∧
      (∀ j, EllipticPDE.IsDiracBeltramiSol Ω M (F j)) ∧
      (∃ B : ℝ, ∀ j, ‖F j‖ ≤ B) ∧
      F 0 ≠ F 1 ∧ F 0 ≠ 0 ∧
      (∃ (φ : ℕ → ℕ) (F_lim : EllipticPDE.ExteriorFormH1 Ω),
        StrictMono φ ∧ EllipticPDE.IsDiracBeltramiSol Ω M F_lim ∧
          Filter.Tendsto (fun k ↦ toWeakSpace ℝ (EllipticPDE.ExteriorFormH1 Ω) (F (φ k)))
            Filter.atTop (𝓝 (toWeakSpace ℝ (EllipticPDE.ExteriorFormH1 Ω) F_lim)) ∧
          Filter.Tendsto
            (fun k ↦ EllipticPDE.restrictExteriorFormH1L (U := U) (subset_closure.trans
              (Metric.closure_ball_subset_closedBall.trans
                (Metric.closedBall_subset_ball one_lt_two))) (F (φ k)))
            Filter.atTop
            (𝓝 (EllipticPDE.restrictExteriorFormH1L (U := U) (subset_closure.trans
              (Metric.closure_ball_subset_closedBall.trans
                (Metric.closedBall_subset_ball one_lt_two))) F_lim))) := by
  intro ΩSet Ω USet U M
  dsimp only [Ω, U, M, ΩSet, USet]
  exact ⟨witnessF, witness_c2, witness_smooth, witness_U_sub, witness_M_ne_zero,
    witness_M_elliptic, witness_F_sol, witness_F_bd, witness_F_ne.1, witness_F_ne.2,
    witness_montel_subseq⟩

end Witness

end Papers.arxiv_2011_12185

end
