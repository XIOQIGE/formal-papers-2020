module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dibakar Dey, "Almost Kenmotsu metric as
   Ricci-Yamabe soliton", arXiv:2005.02322, https://arxiv.org/abs/2005.02322. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_02322.Defs
public import PaperLib.Geometry.Riemannian.FlatParallelSplitting
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Tangential
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Exponential Pullback Metric Under Orthogonal Parallel Splitting (`arXiv:2005.02322`)

Proves that when a Riemannian manifold `(M, g)` admits an orthogonal complementary parallel
splitting `TM = D₁ ⊕ D₂` into constant-curvature factors `κ₁, κ₂`, the differential of the
Riemannian exponential map preserves the splitting and evaluates the pullback inner product
decoupled across `D₁` and `D₂` via Jacobi fields and Gronwall uniqueness, supporting Theorems 3.3
and 3.5 of Dibakar Dey, *"Almost Kenmotsu metric as Ricci-Yamabe soliton"* (`arXiv:2005.02322`).

## Main declarations
- `Papers.arxiv_2005_02322.starProjection_eq_zero_of_mem_orthogonal`:
  orthogonal-projection vanishing helper.
- `Papers.arxiv_2005_02322.inner_mfderiv_riemannianExp_of_parallelSplitting`:
  decoupled pullback metric of `riemannianExp` under an orthogonal parallel splitting.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set
open TopologicalSpace VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2005_02322

section ParallelSplitting

/-- Orthogonal projection of an element in `Kᗮ` onto `K` vanishes. -/
theorem starProjection_eq_zero_of_mem_orthogonal {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (K : Submodule ℝ F) [K.HasOrthogonalProjection]
    {u : F} (hu : u ∈ Kᗮ) :
    K.starProjection u = 0 :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := u) (Submodule.zero_mem K)
    fun w hw ↦ by
      rw [sub_zero, real_inner_comm]
      exact (Submodule.mem_orthogonal K u).1 hu w hw

private theorem starProjection_eq_sum_orthonormalFrame {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ}
    {D : Submodule ℝ F} {v : Fin m → F} (horth : Orthonormal ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = D) (u : F) :
    D.starProjection u = ∑ i : Fin m, inner ℝ (v i) u • v i := by
  let p : F := ∑ i : Fin m, inner ℝ (v i) u • v i
  have hp_mem : p ∈ D := Submodule.sum_mem D fun i _ ↦
    Submodule.smul_mem D _ (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hsub_orth : u - p ∈ Dᗮ := by
    rw [← hspan, Submodule.mem_orthogonal]
    intro w hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    simp only [inner_sub_right, sum_inner, real_inner_smul_left]
    have hdot (j : Fin m) : inner ℝ (v j) p = inner ℝ (v j) u := by
      simp only [p, inner_sum, real_inner_smul_right]
      have hite : ∀ i : Fin m, inner ℝ (v j) (v i) = if i = j then 1 else 0 := fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp [horth.1 i]
        · simp [hij, horth.2 (Ne.symm hij)]
      simp [hite]
    have hsum : ∑ i : Fin m, c i * inner ℝ (v i) p = ∑ i : Fin m, c i * inner ℝ (v i) u :=
      Finset.sum_congr rfl fun i _ ↦ congrArg (c i * ·) (hdot i)
    rw [hsum, sub_self]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := u) hp_mem fun w hw ↦ ?_
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal D (u - p)).1 hsub_orth w hw

section BasicOrth

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem orthogonal_eq_of_parallelSplitting
    {D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (horth : ∀ (x : M) {u v : TangentSpace I x}, u ∈ D₁ x → v ∈ D₂ x → inner ℝ u v = 0)
    (hsup : ∀ x : M, D₁ x ⊔ D₂ x = ⊤) (x : M) :
    (D₁ x)ᗮ = D₂ x := by
  ext z
  refine ⟨fun hz ↦ ?_, fun hz u hu ↦ horth x hu hz⟩
  have hmem : z ∈ D₁ x ⊔ D₂ x := (hsup x).symm ▸ Submodule.mem_top
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.1 hmem
  have hz₂_orth : z₂ ∈ (D₁ x)ᗮ := fun u hu ↦ horth x hu hz₂
  have hz₁_orth : z₁ ∈ (D₁ x)ᗮ := by
    simpa only [add_sub_cancel_right] using (D₁ x)ᗮ.sub_mem hz hz₂_orth
  have hz₁_zero : z₁ = 0 := by
    have hinf : z₁ ∈ D₁ x ⊓ (D₁ x)ᗮ := ⟨hz₁, hz₁_orth⟩
    rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hinf
  simpa only [hz₁_zero, zero_add] using hz₂

private theorem starProjection_add_eq_left
    {D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (horth : ∀ (x : M) {u v : TangentSpace I x}, u ∈ D₁ x → v ∈ D₂ x → inner ℝ u v = 0)
    (x : M) [(D₁ x).HasOrthogonalProjection] {u₁ u₂ : TangentSpace I x}
    (hu₁ : u₁ ∈ D₁ x) (hu₂ : u₂ ∈ D₂ x) :
    (D₁ x).starProjection (u₁ + u₂) = u₁ := by
  have hu₂_orth : u₂ ∈ (D₁ x)ᗮ := fun w hw ↦ horth x hw hu₂
  rw [map_add, (D₁ x).starProjection_eq_self_iff.mpr hu₁,
    starProjection_eq_zero_of_mem_orthogonal (D₁ x) hu₂_orth, add_zero]

end BasicOrth

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
private theorem isParallelSubbundle_starProjection_alongCurve {m : ℕ}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} (hD : IsParallelSubbundle I D m)
    {γ : ℝ → M} {s : Set ℝ} {k : ℕ∞ω} (hk : 1 ≤ k) (hk_le : k ≤ ∞)
    {X : ∀ t, TangentSpace I (γ t)}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent k (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent k
      (fun r ↦ TotalSpace.mk' E (γ r) ((D (γ r)).starProjection (X r))) s ∧
    ∀ t ∈ s, UniqueDiffWithinAt ℝ s t →
      alongCurveWithin (leviCivitaConnection I M) γ
        (fun r ↦ (D (γ r)).starProjection (X r)) s t ∈ D (γ t) := by
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I k γ s :=
    (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x) (IB := I) (n := k)).comp_contMDiffOn hX
  constructor
  · intro t ht
    obtain ⟨U, V, hU_open, htU, hV_sm, hU⟩ := hD (γ t)
    have hnear : ∀ᶠ r in 𝓝[s] t, γ r ∈ U :=
      (hγ t ht).continuousWithinAt.preimage_mem_nhdsWithin (hU_open.mem_nhds htU)
    have hev : (fun r ↦ TotalSpace.mk' E (γ r) ((D (γ r)).starProjection (X r))) =ᶠ[𝓝[s] t]
        (fun r ↦ TotalSpace.mk' E (γ r)
          (∑ i : Fin m, inner ℝ (V i (γ r)) (X r) • V i (γ r))) := by
      filter_upwards [hnear] with r hr
      obtain ⟨horth, hspan, -⟩ := hU (γ r) hr
      exact congrArg (TotalSpace.mk' E (γ r))
        (starProjection_eq_sum_orthonormalFrame horth hspan (X r))
    have h0 : TotalSpace.mk' E (γ t) ((D (γ t)).starProjection (X t)) =
        TotalSpace.mk' E (γ t) (∑ i : Fin m, inner ℝ (V i (γ t)) (X t) • V i (γ t)) := by
      obtain ⟨horth, hspan, -⟩ := hU (γ t) htU
      exact congrArg (TotalSpace.mk' E (γ t))
        (starProjection_eq_sum_orthonormalFrame horth hspan (X t))
    let : IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hk_le
    have hsum : ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent k
        (fun r ↦ TotalSpace.mk' E (γ r)
          (∑ i : Fin m, inner ℝ (V i (γ r)) (X r) • V i (γ r))) s t := by
      refine ContMDiffWithinAt.sum_sectionAlong Finset.univ _ (hγ t ht) fun i _ ↦ ?_
      have hVi : ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent k
          (fun r ↦ TotalSpace.mk' E (γ r) (V i (γ r))) s t :=
        ((hV_sm i).of_le hk_le).contMDiffAt.comp_contMDiffWithinAt t (hγ t ht)
      have hc : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ) k
          (fun r ↦ inner ℝ (V i (γ r)) (X r)) s t :=
        ContMDiffWithinAt.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x)
          hVi (hX t ht)
      exact hc.smul_totalSpace hVi
    exact hsum.congr_of_eventuallyEq hev h0
  · intro t ht hu
    obtain ⟨U, V, hU_open, htU, hV_sm, hU⟩ := hD (γ t)
    have hnear : ∀ᶠ r in 𝓝[s] t, γ r ∈ U :=
      (hγ t ht).continuousWithinAt.preimage_mem_nhdsWithin (hU_open.mem_nhds htU)
    have hev : (fun r ↦ (D (γ r)).starProjection (X r)) =ᶠ[𝓝[s] t]
        (fun r ↦ ∑ i : Fin m, inner ℝ (V i (γ r)) (X r) • V i (γ r)) := by
      filter_upwards [hnear] with r hr
      obtain ⟨horth, hspan, -⟩ := hU (γ r) hr
      exact starProjection_eq_sum_orthonormalFrame horth hspan (X r)
    have h0 : (D (γ t)).starProjection (X t) =
        ∑ i : Fin m, inner ℝ (V i (γ t)) (X t) • V i (γ t) := by
      obtain ⟨horth, hspan, -⟩ := hU (γ t) htU
      exact starProjection_eq_sum_orthonormalFrame horth hspan (X t)
    rw [alongCurveWithin_congr _ γ _ hev h0]
    have hγm : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t :=
      (hγ t ht).mdifferentiableWithinAt (hk.trans_lt' (by norm_num)).ne'
    have hXm : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I.tangent
        (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s t :=
      (hX t ht).mdifferentiableWithinAt (hk.trans_lt' (by norm_num)).ne'
    have hVi_m (i : Fin m) : MDiffAt (T% (V i)) (γ t) :=
      (hV_sm i (γ t)).mdifferentiableAt (by simp)
    have hVi_curve (i : Fin m) : DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E) γ (fun r ↦ V i (γ r)) (γ t)) s t :=
      TauCeti.Manifold.differentiableWithinAt_sectionCoord γ _
        ((hVi_m i).comp_mdifferentiableWithinAt t hγm)
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    have hXc : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ X (γ t)) s t :=
      TauCeti.Manifold.differentiableWithinAt_sectionCoord γ X hXm
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    have hc_diff (i : Fin m) : DifferentiableWithinAt ℝ
        (fun r ↦ inner ℝ (V i (γ r)) (X r)) s t :=
      (isMetricCompatible_leviCivitaConnection I).differentiableWithinAt_inner hγm (hVi_curve i)
        hXc
    have hterm_coord (i : Fin m) : DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E) γ
          (fun r ↦ inner ℝ (V i (γ r)) (X r) • V i (γ r)) (γ t)) s t := by
      rw [sectionCoord_fun_smul]
      exact (hc_diff i).smul (hVi_curve i)
    have hsum := alongCurveWithin_sum (leviCivitaConnection I M) γ Finset.univ
      (fun i r ↦ inner ℝ (V i (γ r)) (X r) • V i (γ r)) fun i _ ↦ hterm_coord i
    refine Eq.mpr (congrArg (· ∈ D (γ t)) hsum) (Submodule.sum_mem (D (γ t)) fun i _ ↦ ?_)
    rw [alongCurveWithin_smul _ γ (fun r ↦ V i (γ r)) _ s (hc_diff i) (hVi_curve i),
      alongCurveWithin_pullback_curveVelocityWithin _ γ (V i) hu hγm (hVi_m i)]
    obtain ⟨-, hspan, hpar⟩ := hU (γ t) htU
    exact Submodule.add_mem (D (γ t))
      (Submodule.smul_mem (D (γ t)) _ (hspan ▸ Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.smul_mem (D (γ t)) _ (hpar i (curveVelocityWithin I γ s t)))

omit [T2Space M] in
private theorem alongCurveWithin_starProjection_comm {m₁ m₂ : ℕ}
    {D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hD₁ : IsParallelSubbundle I D₁ m₁) (hD₂ : IsParallelSubbundle I D₂ m₂)
    (horth : ∀ (x : M) {u v : TangentSpace I x}, u ∈ D₁ x → v ∈ D₂ x → inner ℝ u v = 0)
    (hsup : ∀ x : M, D₁ x ⊔ D₂ x = ⊤)
    {γ : ℝ → M} {s : Set ℝ} {k : ℕ∞ω} (hk : 1 ≤ k) (hk_le : k ≤ ∞)
    {X : ∀ t, TangentSpace I (γ t)}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent k (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s)
    {t : ℝ} (ht : t ∈ s) (hu : UniqueDiffWithinAt ℝ s t) :
    (D₁ (γ t)).starProjection (alongCurveWithin (leviCivitaConnection I M) γ X s t) =
      alongCurveWithin (leviCivitaConnection I M) γ
        (fun r ↦ (D₁ (γ r)).starProjection (X r)) s t := by
  let X₁ := fun r ↦ (D₁ (γ r)).starProjection (X r)
  let X₂ := fun r ↦ (D₂ (γ r)).starProjection (X r)
  have hX₁ := (isParallelSubbundle_starProjection_alongCurve hD₁ hk hk_le hX)
  have hX₂ := (isParallelSubbundle_starProjection_alongCurve hD₂ hk hk_le hX)
  have hsplit : X = fun r ↦ X₁ r + X₂ r := funext fun r ↦ by
    have hD2 : (D₂ (γ r)) = (D₁ (γ r))ᗮ :=
      (orthogonal_eq_of_parallelSplitting horth hsup (γ r)).symm
    simp only [X₁, X₂, hD2, Submodule.starProjection_add_starProjection_orthogonal]
  have hX₁_coord : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ X₁ (γ t)) s t :=
    TauCeti.Manifold.differentiableWithinAt_sectionCoord γ X₁
      ((hX₁.1 t ht).mdifferentiableWithinAt (hk.trans_lt' (by norm_num)).ne')
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hX₂_coord : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ X₂ (γ t)) s t :=
    TauCeti.Manifold.differentiableWithinAt_sectionCoord γ X₂
      ((hX₂.1 t ht).mdifferentiableWithinAt (hk.trans_lt' (by norm_num)).ne')
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  conv_lhs => rw [hsplit, alongCurveWithin_add _ γ X₁ X₂ s hX₁_coord hX₂_coord]
  exact starProjection_add_eq_left horth (γ t) (hX₁.2 t ht hu) (hX₂.2 t ht hu)

private theorem starProjection_curvatureTensor_of_parallelSplitting {m₁ m₂ : ℕ}
    {D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hD₁ : IsParallelSubbundle I D₁ m₁) (hD₂ : IsParallelSubbundle I D₂ m₂)
    (horth : ∀ (x : M) {u v : TangentSpace I x}, u ∈ D₁ x → v ∈ D₂ x → inner ℝ u v = 0)
    (hsup : ∀ x : M, D₁ x ⊔ D₂ x = ⊤)
    (x : M) (u v w : TangentSpace I x) :
    (D₁ x).starProjection ((leviCivitaConnection I M).curvatureTensor x u v w) =
      (leviCivitaConnection I M).curvatureTensor x
        ((D₁ x).starProjection u) ((D₁ x).starProjection v) ((D₁ x).starProjection w) := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have htor : cov.torsion = 0 := torsion_leviCivitaConnection_eq_zero I
  have hD2 : (D₁ x)ᗮ = D₂ x := orthogonal_eq_of_parallelSplitting horth hsup x
  have hvanish_first {a b : TangentSpace I x} (c : TangentSpace I x)
      (ha : a ∈ D₁ x) (hb : b ∈ D₂ x) : cov.curvatureTensor x a b c = 0 := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [inner_zero_left, hmc.inner_curvatureTensor_swap_pairs htor]
    exact horth x (hD₁.curvatureTensor_mem x c z ha) hb
  have hvanish_third {a b c : TangentSpace I x}
      (ha : a ∈ D₁ x) (hb : b ∈ D₁ x) (hc : c ∈ D₂ x) : cov.curvatureTensor x a b c = 0 := by
    have h2 : cov.curvatureTensor x a b c ∈ D₂ x := hD₂.curvatureTensor_mem x a b hc
    have hcyc := cov.curvatureTensor_cyclic_eq_zero htor x a b c
    have h1 : cov.curvatureTensor x a b c ∈ D₁ x := by
      have heq : cov.curvatureTensor x a b c =
          -(cov.curvatureTensor x b c a + cov.curvatureTensor x c a b) :=
        eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hcyc)
      rw [heq]
      exact Submodule.neg_mem _ (Submodule.add_mem _
        (hD₁.curvatureTensor_mem x b c ha) (hD₁.curvatureTensor_mem x c a hb))
    have hinf : cov.curvatureTensor x a b c ∈ D₁ x ⊓ D₂ x := ⟨h1, h2⟩
    rwa [← hD2, Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hinf
  have hdecomp (y : TangentSpace I x) :
      y = (D₁ x).starProjection y + (D₂ x).starProjection y := by
    rw [← hD2]
    exact ((D₁ x).starProjection_add_starProjection_orthogonal y).symm
  have hu₁ := Submodule.starProjection_apply_mem (D₁ x) u
  have hu₂ := Submodule.starProjection_apply_mem (D₂ x) u
  have hv₁ := Submodule.starProjection_apply_mem (D₁ x) v
  have hv₂ := Submodule.starProjection_apply_mem (D₂ x) v
  have hw₁ := Submodule.starProjection_apply_mem (D₁ x) w
  have hw₂ := Submodule.starProjection_apply_mem (D₂ x) w
  have h121 := hvanish_first ((D₁ x).starProjection w) hu₁ hv₂
  have h122 := hvanish_first ((D₂ x).starProjection w) hu₁ hv₂
  have h211 : cov.curvatureTensor x ((D₂ x).starProjection u) ((D₁ x).starProjection v)
      ((D₁ x).starProjection w) = 0 := by
    rw [cov.curvatureTensor_antisymm, LinearMap.neg_apply,
      hvanish_first ((D₁ x).starProjection w) hv₁ hu₂, neg_zero]
  have h212 : cov.curvatureTensor x ((D₂ x).starProjection u) ((D₁ x).starProjection v)
      ((D₂ x).starProjection w) = 0 := by
    rw [cov.curvatureTensor_antisymm, LinearMap.neg_apply,
      hvanish_first ((D₂ x).starProjection w) hv₁ hu₂, neg_zero]
  have h112 := hvanish_third hu₁ hv₁ hw₂
  have h221 : cov.curvatureTensor x ((D₂ x).starProjection u) ((D₂ x).starProjection v)
      ((D₁ x).starProjection w) = 0 := by
    have h2 := hD₁.curvatureTensor_mem x ((D₂ x).starProjection u) ((D₂ x).starProjection v) hw₁
    have hcyc := cov.curvatureTensor_cyclic_eq_zero htor x
      ((D₂ x).starProjection u) ((D₂ x).starProjection v) ((D₁ x).starProjection w)
    have h1 : cov.curvatureTensor x ((D₂ x).starProjection u) ((D₂ x).starProjection v)
        ((D₁ x).starProjection w) ∈ D₂ x := by
      have heq : cov.curvatureTensor x ((D₂ x).starProjection u) ((D₂ x).starProjection v)
          ((D₁ x).starProjection w) =
          -(cov.curvatureTensor x ((D₂ x).starProjection v) ((D₁ x).starProjection w)
              ((D₂ x).starProjection u) +
            cov.curvatureTensor x ((D₁ x).starProjection w) ((D₂ x).starProjection u)
              ((D₂ x).starProjection v)) :=
        eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hcyc)
      rw [heq]
      exact Submodule.neg_mem _ (Submodule.add_mem _
        (hD₂.curvatureTensor_mem x _ _ hu₂) (hD₂.curvatureTensor_mem x _ _ hv₂))
    have hinf : cov.curvatureTensor x ((D₂ x).starProjection u) ((D₂ x).starProjection v)
        ((D₁ x).starProjection w) ∈ D₁ x ⊓ (D₁ x)ᗮ := ⟨h2, hD2 ▸ h1⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hinf
    exact hinf
  have hR_split : cov.curvatureTensor x u v w =
      cov.curvatureTensor x ((D₁ x).starProjection u) ((D₁ x).starProjection v)
        ((D₁ x).starProjection w) +
      cov.curvatureTensor x ((D₂ x).starProjection u) ((D₂ x).starProjection v)
        ((D₂ x).starProjection w) := by
    conv_lhs => rw [hdecomp u, hdecomp v, hdecomp w]
    simp only [map_add, LinearMap.add_apply]
    rw [h121, h122, h211, h212, h112, h221]
    simp only [add_zero, zero_add]
  rw [hR_split]
  exact starProjection_add_eq_left horth x
    (hD₁.curvatureTensor_mem x _ _ hw₁) (hD₂.curvatureTensor_mem x _ _ hw₂)

end ParallelSplitting

section DecoupledJacobi

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem inner_starProjection_mfderiv_riemannianExp_of_parallelSplitting
    {m₁ m₂ : ℕ} {D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hD₁ : IsParallelSubbundle I D₁ m₁) (hD₂ : IsParallelSubbundle I D₂ m₂)
    (horth : ∀ (x : M) {u v : TangentSpace I x}, u ∈ D₁ x → v ∈ D₂ x → inner ℝ u v = 0)
    (hsup : ∀ x : M, D₁ x ⊔ D₂ x = ⊤) (κ₁ : ℝ)
    (hR₁ : ∀ (x : M) {u v w : TangentSpace I x}, u ∈ D₁ x → v ∈ D₁ x → w ∈ D₁ x →
      (leviCivitaConnection I M).curvatureTensor x u v w =
        κ₁ • (inner ℝ v w • u - inner ℝ u w • v))
    {p : M} {v : TangentSpace I p} (hv : v ∈ expDomain I M p) (w z : TangentSpace I p) :
    let v₁ := (D₁ p).starProjection v
    let w₁ := (D₁ p).starProjection w
    let z₁ := (D₁ p).starProjection z
    let w₁perp := w₁ - (ℝ ∙ v₁).starProjection w₁
    let z₁perp := z₁ - (ℝ ∙ v₁).starProjection z₁
    inner ℝ ((D₁ (riemannianExp I M p v)).starProjection
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w))
      ((D₁ (riemannianExp I M p v)).starProjection
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v z)) =
      inner ℝ ((ℝ ∙ v₁).starProjection w₁) ((ℝ ∙ v₁).starProjection z₁) +
        curvatureSine (κ₁ * ‖v₁‖ ^ 2) 1 ^ 2 * inner ℝ w₁perp z₁perp := by
  set s : Set ℝ := Icc 0 1
  have hs_conn : IsPreconnected s := isPreconnected_Icc
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ s := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ s := right_mem_Icc.mpr zero_le_one
  set γ : ℝ → M := fun t ↦ riemannianExp I M p (t • v)
  have hsub : s ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval (mem_expDomain_iff.1 hv)
  let Jw : ∀ t, TangentSpace I (γ t) :=
    fun t ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w)
  let Jz : ∀ t, TangentSpace I (γ t) :=
    fun t ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • z)
  have hJw : IsJacobiFieldOn I γ Jw s :=
    (isJacobiFieldOn_mfderiv_riemannianExp p v w).mono hs_uniq hsub
  have hJz : IsJacobiFieldOn I γ Jz s :=
    (isJacobiFieldOn_mfderiv_riemannianExp p v z).mono hs_uniq hsub
  have hγ : IsGeodesicCurveOn I γ s := hJw.isGeodesicCurveOn
  have hγ_diff : MDifferentiableOn 𝓘(ℝ, ℝ) I γ s := hγ.mdifferentiableOn
  set T : ∀ t, TangentSpace I (γ t) := curveVelocityWithin I γ s
  have hT_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun r ↦ TotalSpace.mk' E (γ r) (T r)) s :=
    (hγ.contMDiffOn_curveVelocityLiftWithin_infty.of_le (by simp)).congr fun r _ ↦
      (curveVelocityLiftWithin_apply γ s r).symm
  have hT_0 : T 0 = v := by
    have hγ_geo_diff : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (geodesicInterval I M p v) :=
      (isJacobiFieldOn_mfderiv_riemannianExp p v w).isGeodesicCurveOn.mdifferentiableOn
    rw [show T 0 = curveVelocityWithin I γ s 0 from rfl,
      curveVelocityWithin_subset hsub (hs_uniq 0 h0) (hγ_geo_diff 0 zero_mem_geodesicInterval),
      curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval),
      curveVelocity_riemannianExp_smul_zero]
  have hT_acc : ∀ r ∈ s, alongCurveWithin (leviCivitaConnection I M) γ T s r = 0 :=
    fun r hr ↦ by rw [← accelerationWithin_def]; exact hγ.accelerationWithin_eq_zero r hr
  have hγ0 : γ 0 = p := by
    change riemannianExp I M p ((0 : ℝ) • v) = p
    rw [zero_smul, riemannianExp_zero]
  have hproj_congr {x y : M} (hxy : x = y) (a : TangentSpace I x) :
      (D₁ x).starProjection a = (D₁ y).starProjection a := by
    cases hxy; rfl
  have hinner_congr {x y : M} (hxy : x = y) (a b : TangentSpace I x) :
      @inner ℝ (TangentSpace I x) _ a b = @inner ℝ (TangentSpace I y) _ a b := by
    cases hxy; rfl
  have hcongr_sub {x y : M} (hxy : x = y) (a b : TangentSpace I x)
      (c d : TangentSpace I y) (ha : HEq a c) (hb : HEq b d) :
      HEq (a - b) (c - d) := by
    cases hxy; cases ha; cases hb; rfl
  have hcoord {Y : ∀ t, TangentSpace I (γ t)}
      (hY : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (Y r)) s)
      {r : ℝ} (hr : r ∈ s) :
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ Y (γ r)) s r :=
    TauCeti.Manifold.differentiableWithinAt_sectionCoord γ Y
      ((hY r hr).mdifferentiableWithinAt one_ne_zero)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r))
  let T₁ : ∀ t, TangentSpace I (γ t) := fun r ↦ (D₁ (γ r)).starProjection (T r)
  have hT₁_pair := isParallelSubbundle_starProjection_alongCurve hD₁ (by simp) (by simp) hT_sm
  have hT₁_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun r ↦ TotalSpace.mk' E (γ r) (T₁ r)) s :=
    hT₁_pair.1
  have hT₁_coord (r : ℝ) (hr : r ∈ s) :
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ T₁ (γ r)) s r :=
    hcoord (hT₁_sm.of_le (by norm_num)) hr
  have hT₁_par : ∀ r ∈ s, alongCurveWithin (leviCivitaConnection I M) γ T₁ s r = 0 := fun r hr ↦ by
    rw [← alongCurveWithin_starProjection_comm hD₁ hD₂ horth hsup (by simp) (by simp) hT_sm hr
      (hs_uniq r hr), hT_acc r hr, map_zero]
  have hT₁_0 : T₁ 0 = (D₁ p).starProjection v := by
    change (D₁ (γ 0)).starProjection (T 0) = (D₁ p).starProjection v
    rw [hproj_congr hγ0 (T 0), hT_0]
  have hhmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hT₁_norm (r : ℝ) (hr : r ∈ s) :
      inner ℝ (T₁ r) (T₁ r) = ‖(D₁ p).starProjection v‖ ^ 2 := by
    rw [hhmc.inner_eq_of_alongCurveWithin_eq_zero hs_conn hγ_diff hT₁_coord hT₁_coord hT₁_par
      hT₁_par hr h0, hinner_congr hγ0 (T₁ 0) (T₁ 0), hT₁_0, real_inner_self_eq_norm_sq]
  have hJ_split (u : TangentSpace I p) :
      let Ju : ∀ t, TangentSpace I (γ t) :=
        fun t ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • u)
      let u₁ := (D₁ p).starProjection u
      let v₁ := (D₁ p).starProjection v
      let u₁perp := u₁ - (ℝ ∙ v₁).starProjection u₁
      let X : ∀ t, TangentSpace I (γ t) := fun r ↦
        (D₁ (γ r)).starProjection (Ju r) - ((inner ℝ v₁ u₁ / ‖v₁‖ ^ 2) * r) • T₁ r
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
        (fun r ↦ TotalSpace.mk' E (γ r) (alongCurveWithin (leviCivitaConnection I M) γ X s r))
        s ∧
      X 0 = 0 ∧
      alongCurveWithin (leviCivitaConnection I M) γ X s 0 = u₁perp ∧
      (∀ r ∈ s, alongCurveWithin (leviCivitaConnection I M) γ
        (alongCurveWithin (leviCivitaConnection I M) γ X s) s r = -(κ₁ * ‖v₁‖ ^ 2) • X r) ∧
      (∀ r ∈ s, inner ℝ (X r) (T₁ r) = 0) := by
    intro Ju u₁ v₁ u₁perp X
    have hJu : IsJacobiFieldOn I γ Ju s :=
      (isJacobiFieldOn_mfderiv_riemannianExp p v u).mono hs_uniq hsub
    let J₁ : ∀ t, TangentSpace I (γ t) := fun r ↦ (D₁ (γ r)).starProjection (Ju r)
    have hJ₁_pair := isParallelSubbundle_starProjection_alongCurve hD₁ (by simp) (by simp)
      hJu.contMDiffOn
    have hJ₁_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun r ↦ TotalSpace.mk' E (γ r) (J₁ r)) s :=
      hJ₁_pair.1
    have hDJ₁_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
        (fun r ↦ TotalSpace.mk' E (γ r)
          (alongCurveWithin (leviCivitaConnection I M) γ J₁ s r)) s :=
      contMDiffOn_alongCurveWithin_leviCivitaConnection (m := ∞) (k := ∞)
        (by simp) (by simp) hs_uniq hJ₁_sm
    have hJ₁_coord (r : ℝ) (hr : r ∈ s) :
        DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ J₁ (γ r)) s r :=
      hcoord (hJ₁_sm.of_le (by norm_num)) hr
    have hDJ₁_coord (r : ℝ) (hr : r ∈ s) : DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E) γ
          (alongCurveWithin (leviCivitaConnection I M) γ J₁ s) (γ r)) s r :=
      differentiableWithinAt_sectionCoord_alongCurveWithin_leviCivitaConnection
        hs_uniq (hJ₁_sm r hr) hr
    have hJ₁_0 : J₁ 0 = 0 := by
      dsimp only [J₁, Ju]
      rw [show (0 : ℝ) • u = (0 : TangentSpace 𝓘(ℝ, TangentSpace I p) ((0 : ℝ) • v)) from
        zero_smul ℝ u, map_zero, map_zero]
    have hDJ_0 : alongCurveWithin (leviCivitaConnection I M) γ Ju s 0 = u := by
      have hsub_eq : alongCurveWithin (leviCivitaConnection I M) γ Ju s 0 =
          alongCurveWithin (leviCivitaConnection I M) γ Ju (geodesicInterval I M p v) 0 :=
        (isJacobiFieldOn_mfderiv_riemannianExp p v u).alongCurveWithin_subset
          (hs_uniq 0 h0) hsub h0
      rw [hsub_eq]
      exact alongCurveWithin_mfderiv_riemannianExp_zero p v u
    have hDJ₁_0 : alongCurveWithin (leviCivitaConnection I M) γ J₁ s 0 = u₁ := by
      rw [← alongCurveWithin_starProjection_comm hD₁ hD₂ horth hsup (by simp) (by simp)
        hJu.contMDiffOn h0 (hs_uniq 0 h0), hproj_congr hγ0 _, hDJ_0]
    have hD2J₁ (r : ℝ) (hr : r ∈ s) :
        alongCurveWithin (leviCivitaConnection I M) γ
          (alongCurveWithin (leviCivitaConnection I M) γ J₁ s) s r =
          -(κ₁ • (‖v₁‖ ^ 2 • J₁ r - inner ℝ (J₁ r) (T₁ r) • T₁ r)) := by
      have hcomm1 : alongCurveWithin (leviCivitaConnection I M) γ J₁ s =ᶠ[𝓝[s] r]
          fun t ↦ (D₁ (γ t)).starProjection
            (alongCurveWithin (leviCivitaConnection I M) γ Ju s t) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (alongCurveWithin_starProjection_comm hD₁ hD₂ horth hsup (by simp) (by simp)
          hJu.contMDiffOn ht (hs_uniq t ht)).symm
      have hcomm1_pt : alongCurveWithin (leviCivitaConnection I M) γ J₁ s r =
          (D₁ (γ r)).starProjection
            (alongCurveWithin (leviCivitaConnection I M) γ Ju s r) :=
        (alongCurveWithin_starProjection_comm hD₁ hD₂ horth hsup (by simp) (by simp)
          hJu.contMDiffOn hr (hs_uniq r hr)).symm
      rw [alongCurveWithin_congr _ γ _ hcomm1 hcomm1_pt,
        ← alongCurveWithin_starProjection_comm hD₁ hD₂ horth hsup (by simp) (by simp)
          hJu.contMDiffOn_alongCurveWithin hr (hs_uniq r hr),
        hJu.alongCurveWithin_alongCurveWithin_eq hr, map_neg,
        starProjection_curvatureTensor_of_parallelSplitting hD₁ hD₂ horth hsup,
        hR₁ (γ r) (Submodule.starProjection_apply_mem _ _)
          (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _),
        hT₁_norm r hr]
    have hinner_deriv1 (r : ℝ) (hr : r ∈ s) :
        HasDerivWithinAt (fun t ↦ inner ℝ (J₁ t) (T₁ t))
          (inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ J₁ s r) (T₁ r)) s r := by
      have hp := hhmc.hasDerivWithinAt_inner_alongCurveWithin (hγ_diff r hr)
        (hJ₁_coord r hr) (hT₁_coord r hr)
      rwa [hT₁_par r hr, inner_zero_right, add_zero] at hp
    have hinner_deriv2 (r : ℝ) (hr : r ∈ s) :
        HasDerivWithinAt
          (fun t ↦ inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ J₁ s t) (T₁ t))
          0 s r := by
      have hp := hhmc.hasDerivWithinAt_inner_alongCurveWithin (hγ_diff r hr)
        (hDJ₁_coord r hr) (hT₁_coord r hr)
      rw [hT₁_par r hr, inner_zero_right, add_zero, hD2J₁ r hr] at hp
      have h0d : inner ℝ (-(κ₁ • (‖v₁‖ ^ 2 • J₁ r - inner ℝ (J₁ r) (T₁ r) • T₁ r))) (T₁ r) =
          0 := by
        simp only [inner_neg_left, real_inner_smul_left, inner_sub_left, hT₁_norm r hr]
        ring
      rwa [h0d] at hp
    have hinner_D1 (r : ℝ) (hr : r ∈ s) :
        inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ J₁ s r) (T₁ r) =
          inner ℝ u₁ v₁ := by
      rw [IsPreconnected.eq_of_hasDerivWithinAt_zero hs_conn hinner_deriv2 hr h0,
        hinner_congr hγ0 _ (T₁ 0), hDJ₁_0, hT₁_0]
    have hinner_J1T1 (r : ℝ) (hr : r ∈ s) : inner ℝ (J₁ r) (T₁ r) = r * inner ℝ u₁ v₁ := by
      have hd : ∀ t ∈ s, HasDerivWithinAt
          (fun t ↦ inner ℝ (J₁ t) (T₁ t) - t * inner ℝ u₁ v₁) 0 s t := fun t ht ↦ by
        have h1d := hinner_deriv1 t ht
        rw [hinner_D1 t ht] at h1d
        exact (h1d.sub ((hasDerivAt_id' t).mul_const (inner ℝ u₁ v₁)).hasDerivWithinAt).congr_deriv
          (by ring)
      have heq := IsPreconnected.eq_of_hasDerivWithinAt_zero hs_conn hd hr h0
      simp only [hJ₁_0, inner_zero_left, zero_mul, sub_zero] at heq
      linarith
    let c : ℝ := inner ℝ v₁ u₁ / ‖v₁‖ ^ 2
    let f : ℝ → ℝ := fun r ↦ -c * r
    have hf_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 2 f :=
      (contDiff_const.mul contDiff_id).contMDiff
    have hX_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s := by
      have hterm := (hf_sm.contMDiffOn).smul_totalSpace hT₁_sm
      refine (hJ₁_sm.add_sectionAlong hterm).congr fun r _ ↦ ?_
      dsimp only [X, J₁, f, c]
      rw [sub_eq_add_neg, neg_mul, neg_smul]
    have hDX (r : ℝ) (hr : r ∈ s) :
        alongCurveWithin (leviCivitaConnection I M) γ X s r =
          alongCurveWithin (leviCivitaConnection I M) γ J₁ s r - c • T₁ r := by
      have hsub_eq : X = fun t ↦ J₁ t + f t • T₁ t := funext fun t ↦ by
        dsimp only [X, J₁, f, c]
        rw [sub_eq_add_neg, neg_mul, neg_smul]
      have hf_hasDeriv : HasDerivWithinAt f (-c) s r :=
        (((hasDerivAt_id' r).const_mul (-c)).congr_deriv (mul_one (-c))).hasDerivWithinAt
      have hf_diff : DifferentiableWithinAt ℝ f s r := hf_hasDeriv.differentiableWithinAt
      have hfT_coord : DifferentiableWithinAt ℝ
          (sectionCoord ℝ (F := E) γ (fun t ↦ f t • T₁ t) (γ r)) s r := by
        rw [sectionCoord_fun_smul]
        exact hf_diff.smul (hT₁_coord r hr)
      have hf_deriv : derivWithin f s r = -c := hf_hasDeriv.derivWithin (hs_uniq r hr)
      rw [hsub_eq, alongCurveWithin_add _ γ J₁ _ s (hJ₁_coord r hr) hfT_coord,
        alongCurveWithin_smul _ γ T₁ f s hf_diff (hT₁_coord r hr), hf_deriv, hT₁_par r hr,
        smul_zero, add_zero, neg_smul, sub_eq_add_neg]
    have hDX_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
        (fun r ↦ TotalSpace.mk' E (γ r)
          (alongCurveWithin (leviCivitaConnection I M) γ X s r)) s := by
      have hterm :=
        (contMDiffOn_const (n := 1) (c := -c)).smul_totalSpace (hT₁_sm.of_le (by norm_num))
      refine (hDJ₁_sm.add_sectionAlong hterm).congr fun r hr ↦ ?_
      rw [hDX r hr, sub_eq_add_neg, neg_smul]
    refine ⟨hX_sm, hDX_sm, ?_, ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · change J₁ 0 - (inner ℝ v₁ u₁ / ‖v₁‖ ^ 2 * 0) • T₁ 0 = 0
      rw [hJ₁_0, mul_zero, zero_smul, sub_zero]
    · have h0_eq : alongCurveWithin (leviCivitaConnection I M) γ J₁ s 0 - c • T₁ 0 =
          u₁ - c • (D₁ p).starProjection v :=
        eq_of_heq (hcongr_sub hγ0 _ _ _ _ (heq_of_eq hDJ₁_0)
          (heq_of_eq (congrArg (c • ·) hT₁_0)))
      rw [hDX 0 h0, h0_eq]
      simp only [u₁perp, v₁, c, Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id,
        id_eq]
      rfl
    · have hDX_ev : alongCurveWithin (leviCivitaConnection I M) γ X s =ᶠ[𝓝[s] r]
          fun t ↦ alongCurveWithin (leviCivitaConnection I M) γ J₁ s t + (-c) • T₁ t := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hDX t ht, sub_eq_add_neg, neg_smul]
      have hDX_pt : alongCurveWithin (leviCivitaConnection I M) γ X s r =
          alongCurveWithin (leviCivitaConnection I M) γ J₁ s r + (-c) • T₁ r := by
        rw [hDX r hr, sub_eq_add_neg, neg_smul]
      have hcT_coord : DifferentiableWithinAt ℝ
          (sectionCoord ℝ (F := E) γ (fun t ↦ (-c) • T₁ t) (γ r)) s r := by
        rw [sectionCoord_fun_smul]
        exact (differentiableWithinAt_const (-c)).smul (hT₁_coord r hr)
      rw [alongCurveWithin_congr _ γ _ hDX_ev hDX_pt,
        alongCurveWithin_add _ γ _ _ s (hDJ₁_coord r hr) hcT_coord,
        alongCurveWithin_const_smul, hT₁_par r hr, smul_zero, add_zero, hD2J₁ r hr]
      by_cases hv1 : (D₁ p).starProjection v = 0
      · have hT1_z : T₁ r = 0 := by
          have hnorm := hT₁_norm r hr
          rw [hv1, norm_zero, zero_pow two_ne_zero, inner_self_eq_zero] at hnorm
          exact hnorm
        simp [X, J₁, hT1_z, smul_smul]
      · have hc_mul : c * ‖v₁‖ ^ 2 = inner ℝ u₁ v₁ := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv1)), real_inner_comm]
        have hstep : ‖v₁‖ ^ 2 • J₁ r - inner ℝ (J₁ r) (T₁ r) • T₁ r = ‖v₁‖ ^ 2 • X r := by
          rw [hinner_J1T1 r hr]
          have hmul : ‖v₁‖ ^ 2 * (inner ℝ v₁ u₁ / ‖v₁‖ ^ 2 * r) = r * inner ℝ u₁ v₁ := by
            calc ‖v₁‖ ^ 2 * (inner ℝ v₁ u₁ / ‖v₁‖ ^ 2 * r)
              _ = (inner ℝ v₁ u₁ / ‖v₁‖ ^ 2 * ‖v₁‖ ^ 2) * r := by ring
              _ = inner ℝ u₁ v₁ * r := by rw [hc_mul]
              _ = r * inner ℝ u₁ v₁ := mul_comm _ _
          simp only [X, J₁, smul_sub, smul_smul]
          congr 2
          exact hmul.symm
        rw [hstep, smul_smul, neg_smul]
    · rw [inner_sub_left, real_inner_smul_left, hT₁_norm r hr, hinner_J1T1 r hr]
      by_cases hv1 : (D₁ p).starProjection v = 0
      · dsimp only [v₁]; rw [hv1]; simp
      · have hr_ne : ‖(D₁ p).starProjection v‖ ≠ 0 := norm_ne_zero_iff.mpr hv1
        dsimp only [v₁]
        rw [real_inner_comm ((D₁ p).starProjection v) u₁, mul_right_comm,
          div_mul_cancel₀ _ (pow_ne_zero 2 hr_ne), mul_comm, sub_self]
  obtain ⟨hXw_sm, hDXw_sm, hXw0, hDXw0, hD2Xw, hXwT⟩ := hJ_split w
  obtain ⟨hXz_sm, hDXz_sm, hXz0, hDXz0, hD2Xz, hXzT⟩ := hJ_split z
  intro v₁ w₁ z₁ w₁perp z₁perp
  let Xw : ∀ t, TangentSpace I (γ t) := fun r ↦
    (D₁ (γ r)).starProjection (Jw r) - ((inner ℝ v₁ w₁ / ‖v₁‖ ^ 2) * r) • T₁ r
  let Xz : ∀ t, TangentSpace I (γ t) := fun r ↦
    (D₁ (γ r)).starProjection (Jz r) - ((inner ℝ v₁ z₁ / ‖v₁‖ ^ 2) * r) • T₁ r
  let DXw := alongCurveWithin (leviCivitaConnection I M) γ Xw s
  let DXz := alongCurveWithin (leviCivitaConnection I M) γ Xz s
  let lam : ℝ := κ₁ * ‖v₁‖ ^ 2
  let k0 : ℝ := inner ℝ w₁perp z₁perp
  let f : ℝ → ℝ := fun r ↦ inner ℝ (Xw r) (Xz r) - curvatureSine lam r ^ 2 * k0
  let g : ℝ → ℝ := fun r ↦ inner ℝ (DXw r) (Xz r) + inner ℝ (Xw r) (DXz r) -
    2 * curvatureSine lam r * curvatureCosine lam r * k0
  let h : ℝ → ℝ := fun r ↦ inner ℝ (DXw r) (DXz r) - curvatureCosine lam r ^ 2 * k0
  let F : ℝ → ℝ × ℝ × ℝ := fun r ↦ (f r, g r, h r)
  let F' : ℝ → ℝ × ℝ × ℝ := fun r ↦ (g r, -2 * lam * f r + 2 * h r, -lam * g r)
  have hF_deriv (r : ℝ) (hr : r ∈ s) : HasDerivWithinAt F (F' r) s r := by
    have hXw_c := hcoord (hXw_sm.of_le (by norm_num)) hr
    have hXz_c := hcoord (hXz_sm.of_le (by norm_num)) hr
    have hDXw_c := hcoord hDXw_sm hr
    have hDXz_c := hcoord hDXz_sm hr
    have hS := (hasDerivAt_curvatureSine lam r).hasDerivWithinAt (s := s)
    have hC := (hasDerivAt_curvatureCosine lam r).hasDerivWithinAt (s := s)
    have hf1 := hhmc.hasDerivWithinAt_inner_alongCurveWithin (hγ_diff r hr) hXw_c hXz_c
    have hf2 := (hS.pow 2).mul_const k0
    have hf_d : HasDerivWithinAt f (g r) s r := by
      refine (hf1.sub hf2).congr_deriv ?_
      simp [g]; ring
    have hg1 := hhmc.hasDerivWithinAt_inner_alongCurveWithin (hγ_diff r hr) hDXw_c hXz_c
    have hg2 := hhmc.hasDerivWithinAt_inner_alongCurveWithin (hγ_diff r hr) hXw_c hDXz_c
    have hg3 := ((hS.mul hC).const_mul 2).mul_const k0
    have hg_eq : ((fun r ↦ inner ℝ (DXw r) (Xz r)) + (fun r ↦ inner ℝ (Xw r) (DXz r))) -
        (fun y ↦ 2 * (curvatureSine lam * curvatureCosine lam) y * k0) = g :=
      funext fun r ↦ by simp [g, mul_assoc]
    have hg_d : HasDerivWithinAt g (-2 * lam * f r + 2 * h r) s r := by
      rw [← hg_eq]
      refine ((hg1.add hg2).sub hg3).congr_deriv ?_
      rw [hD2Xw r hr, hD2Xz r hr]
      simp only [real_inner_smul_left, real_inner_smul_right, f, h, lam]
      ring
    have hh1 := hhmc.hasDerivWithinAt_inner_alongCurveWithin (hγ_diff r hr) hDXw_c hDXz_c
    have hh2 := (hC.pow 2).mul_const k0
    have hh_d : HasDerivWithinAt h (-lam * g r) s r := by
      refine (hh1.sub hh2).congr_deriv ?_
      rw [hD2Xw r hr, hD2Xz r hr]
      simp only [real_inner_smul_left, real_inner_smul_right, g, lam]
      ring
    exact hf_d.prodMk (hg_d.prodMk hh_d)
  let K : ℝ := 2 * |lam| + 2
  have hF_bound (r : ℝ) (_ : r ∈ s) : ‖F' r‖ ≤ K * ‖F r‖ := by
    have hf_le : |f r| ≤ ‖F r‖ := by simp [F, Prod.norm_def]
    have hg_le : |g r| ≤ ‖F r‖ := by simp [F, Prod.norm_def]
    have hh_le : |h r| ≤ ‖F r‖ := by simp [F, Prod.norm_def]
    have hK_pos : 1 ≤ K := by linarith [abs_nonneg lam]
    have h1 : ‖g r‖ ≤ K * ‖F r‖ := by
      rw [Real.norm_eq_abs]; nlinarith [norm_nonneg (F r)]
    have h2 : ‖-2 * lam * f r + 2 * h r‖ ≤ K * ‖F r‖ := by
      rw [Real.norm_eq_abs]
      calc |-2 * lam * f r + 2 * h r|
        _ ≤ |-2 * lam * f r| + |2 * h r| := abs_add_le _ _
        _ = 2 * |lam| * |f r| + 2 * |h r| := by
            rw [abs_mul, abs_mul, abs_neg, abs_two, mul_assoc]; simp
        _ ≤ 2 * |lam| * ‖F r‖ + 2 * ‖F r‖ := by gcongr
        _ = K * ‖F r‖ := by ring
    have h3 : ‖-lam * g r‖ ≤ K * ‖F r‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      calc |lam| * |g r| ≤ |lam| * ‖F r‖ := by gcongr
        _ ≤ K * ‖F r‖ := by nlinarith [abs_nonneg lam, norm_nonneg (F r)]
    exact max_le h1 (max_le h2 h3)
  have hXw0' : Xw 0 = 0 := hXw0
  have hXz0' : Xz 0 = 0 := hXz0
  have hDXw0' : DXw 0 = w₁perp := hDXw0
  have hDXz0' : DXz 0 = z₁perp := hDXz0
  have hF0 : F 0 = 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [F, f, hXw0', hXz0', curvatureSine_zero_right, zero_pow two_ne_zero, zero_mul,
        sub_zero, Prod.fst_zero, inner_zero_left]
    · simp only [F, g, hXw0', hXz0', curvatureSine_zero_right, zero_mul, mul_zero, sub_zero,
        Prod.snd_zero, Prod.fst_zero, inner_zero_right, inner_zero_left, add_zero]
    · simp only [F, h, k0, curvatureCosine_zero_right, one_pow, one_mul, Prod.snd_zero]
      rw [hinner_congr hγ0 (DXw 0) (DXz 0), hDXw0', hDXz0', sub_self]
  have hf1 : f 1 = 0 := by
    have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
      hF_deriv hF_bound h0 hF0 1 h1
    exact congrArg Prod.fst hzero
  have hX_inner : inner ℝ (Xw 1) (Xz 1) = curvatureSine lam 1 ^ 2 * k0 := sub_eq_zero.1 hf1
  have hLHS : inner ℝ
      ((D₁ (riemannianExp I M p v)).starProjection
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w))
      ((D₁ (riemannianExp I M p v)).starProjection
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v z)) =
      inner ℝ ((D₁ (γ 1)).starProjection (Jw 1)) ((D₁ (γ 1)).starProjection (Jz 1)) := by
    have hcongr : ∀ (v' w' z' : TangentSpace I p), v' = v → w' = w → z' = z →
        inner ℝ ((D₁ (riemannianExp I M p v)).starProjection
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w))
          ((D₁ (riemannianExp I M p v)).starProjection
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v z)) =
        inner ℝ ((D₁ (riemannianExp I M p v')).starProjection
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v' w'))
          ((D₁ (riemannianExp I M p v')).starProjection
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v' z')) := by
      rintro _ _ _ rfl rfl rfl; rfl
    exact hcongr ((1 : ℝ) • v) ((1 : ℝ) • w) ((1 : ℝ) • z)
      (one_smul ℝ v) (one_smul ℝ w) (one_smul ℝ z)
  have hJw1 : (D₁ (γ 1)).starProjection (Jw 1) = (inner ℝ v₁ w₁ / ‖v₁‖ ^ 2) • T₁ 1 + Xw 1 := by
    simp only [Xw, mul_one, add_sub_cancel]
  have hJz1 : (D₁ (γ 1)).starProjection (Jz 1) = (inner ℝ v₁ z₁ / ‖v₁‖ ^ 2) • T₁ 1 + Xz 1 := by
    simp only [Xz, mul_one, add_sub_cancel]
  rw [hLHS, hJw1, hJz1, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hT₁_norm 1 h1,
    hXwT 1 h1, real_inner_comm (Xz 1) (T₁ 1), hXzT 1 h1, mul_zero, mul_zero, add_zero, zero_add,
    hX_inner]
  have hrad : inner ℝ ((ℝ ∙ v₁).starProjection w₁) ((ℝ ∙ v₁).starProjection z₁) =
      (inner ℝ v₁ w₁ / ‖v₁‖ ^ 2) * (inner ℝ v₁ z₁ / ‖v₁‖ ^ 2) * ‖v₁‖ ^ 2 := by
    simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rw [hrad]
  ring

/-- Decoupled pullback inner product of `riemannianExp` under an orthogonal complementary parallel
splitting `TM = D₁ ⊕ D₂` into constant-curvature factors `κ₁, κ₂`. -/
theorem inner_mfderiv_riemannianExp_of_parallelSplitting
    {m₁ m₂ : ℕ} {D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hD₁ : IsParallelSubbundle I D₁ m₁) (hD₂ : IsParallelSubbundle I D₂ m₂)
    (horth : ∀ (x : M) {u v : TangentSpace I x}, u ∈ D₁ x → v ∈ D₂ x → inner ℝ u v = 0)
    (hsup : ∀ x : M, D₁ x ⊔ D₂ x = ⊤) (κ₁ κ₂ : ℝ)
    (hR₁ : ∀ (x : M) {u v w : TangentSpace I x}, u ∈ D₁ x → v ∈ D₁ x → w ∈ D₁ x →
      (leviCivitaConnection I M).curvatureTensor x u v w =
        κ₁ • (inner ℝ v w • u - inner ℝ u w • v))
    (hR₂ : ∀ (x : M) {u v w : TangentSpace I x}, u ∈ D₂ x → v ∈ D₂ x → w ∈ D₂ x →
      (leviCivitaConnection I M).curvatureTensor x u v w =
        κ₂ • (inner ℝ v w • u - inner ℝ u w • v))
    {p : M} {v : TangentSpace I p} (hv : v ∈ expDomain I M p) (w z : TangentSpace I p) :
    let v₁ := (D₁ p).starProjection v
    let w₁ := (D₁ p).starProjection w
    let z₁ := (D₁ p).starProjection z
    let v₂ := (D₂ p).starProjection v
    let w₂ := (D₂ p).starProjection w
    let z₂ := (D₂ p).starProjection z
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v z) =
      (inner ℝ ((ℝ ∙ v₁).starProjection w₁) ((ℝ ∙ v₁).starProjection z₁) +
        curvatureSine (κ₁ * ‖v₁‖ ^ 2) 1 ^ 2 *
          inner ℝ (w₁ - (ℝ ∙ v₁).starProjection w₁) (z₁ - (ℝ ∙ v₁).starProjection z₁)) +
      (inner ℝ ((ℝ ∙ v₂).starProjection w₂) ((ℝ ∙ v₂).starProjection z₂) +
        curvatureSine (κ₂ * ‖v₂‖ ^ 2) 1 ^ 2 *
          inner ℝ (w₂ - (ℝ ∙ v₂).starProjection w₂) (z₂ - (ℝ ∙ v₂).starProjection z₂)) := by
  have horth' : ∀ (x : M) {u v : TangentSpace I x}, u ∈ D₂ x → v ∈ D₁ x → inner ℝ u v = 0 :=
    fun x {u v} hu hv ↦ by rw [real_inner_comm]; exact horth x hv hu
  have hsup' : ∀ x : M, D₂ x ⊔ D₁ x = ⊤ := fun x ↦ by rw [sup_comm, hsup x]
  have h1 := inner_starProjection_mfderiv_riemannianExp_of_parallelSplitting
    hD₁ hD₂ horth hsup κ₁ hR₁ hv w z
  have h2 := inner_starProjection_mfderiv_riemannianExp_of_parallelSplitting
    hD₂ hD₁ horth' hsup' κ₂ hR₂ hv w z
  set q := riemannianExp I M p v
  set Lw := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w
  set Lz := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v z
  have hD2q : D₂ q = (D₁ q)ᗮ := (orthogonal_eq_of_parallelSplitting horth hsup q).symm
  have hLw : Lw = (D₁ q).starProjection Lw + (D₂ q).starProjection Lw := by
    rw [hD2q]
    exact ((D₁ q).starProjection_add_starProjection_orthogonal Lw).symm
  have hLz : Lz = (D₁ q).starProjection Lz + (D₂ q).starProjection Lz := by
    rw [hD2q]
    exact ((D₁ q).starProjection_add_starProjection_orthogonal Lz).symm
  have ho12 : inner ℝ ((D₁ q).starProjection Lw) ((D₂ q).starProjection Lz) = 0 :=
    horth q (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)
  have ho21 : inner ℝ ((D₂ q).starProjection Lw) ((D₁ q).starProjection Lz) = 0 :=
    horth' q (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)
  have hsplit : inner ℝ Lw Lz =
      inner ℝ ((D₁ q).starProjection Lw) ((D₁ q).starProjection Lz) +
        inner ℝ ((D₂ q).starProjection Lw) ((D₂ q).starProjection Lz) := by
    conv_lhs => rw [hLw, hLz]
    rw [inner_add_left, inner_add_right, inner_add_right, ho12, ho21, add_zero, zero_add]
  rw [hsplit, h1, h2]

end DecoupledJacobi

end Papers.arxiv_2005_02322

end
