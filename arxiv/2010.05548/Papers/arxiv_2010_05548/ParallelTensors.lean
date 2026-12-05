module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punam Gupta, Sanjay Kumar Singh, "Second
   Order parallel tensor on generalized f.pk-space form and hypersurfaces of generalized
   f.pk-space form", arXiv:2010.05548 (v1), https://arxiv.org/abs/2010.05548. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_05548.Defs

import PaperLib.Geometry.Contact.SasakianCurvature
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Sphere.Connected

/-!
# Second-Order Parallel Tensors on Generalized `f.pk`-Space Forms (`arXiv:2010.05548v1`)

Formalizes Section 3 (`Theorem 3.4`, `Remarks 3.5-3.7`, `Corollary 3.11`, repaired
`Corollary 3.12`, and `Theorem 3.13` — rank-`1` vanishing and Case-2 disproof on `S³ × ℝ²`)
of Gupta & Singh (`arXiv:2010.05548v1`, `main.tex:221-344`) under standard Lean axioms.
See `README.md#formalization-notes` for source discrepancies.
-/

public noncomputable section

namespace Papers.arxiv_2010_05548

open Bundle CovariantDerivative FiberBundle FramedGeometry Metric Module VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

section LinearCombDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {s : ℕ}

/-- `H` is a linear combination of the metric `g` and structure `1`-forms `ηᵃ ⊗ ηᵇ`. -/
def IsLinearCombMetricAndEtas (S : MetricFPKStructure I M s)
    (H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∃ (a : M → ℝ) (b : Fin s → Fin s → M → ℝ), ∀ (x : M) (u v : TangentSpace I x),
    H x u v = a x * inner ℝ u v + ∑ i : Fin s, ∑ j : Fin s, b i j x * (S.η i x u * S.η j x v)

/-- Unfolding lemma for `IsLinearCombMetricAndEtas`. -/
theorem isLinearCombMetricAndEtas_def (S : MetricFPKStructure I M s)
    (H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsLinearCombMetricAndEtas S H ↔ ∃ (a : M → ℝ) (b : Fin s → Fin s → M → ℝ),
      ∀ (x : M) (u v : TangentSpace I x), H x u v =
        a x * inner ℝ u v + ∑ i : Fin s, ∑ j : Fin s, b i j x * (S.η i x u * S.η j x v) := Iff.rfl

/-- Characterization of `IsLinearCombMetricAndEtas`. -/
@[simp, grind =]
theorem isLinearCombMetricAndEtas_iff (S : MetricFPKStructure I M s)
    (H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsLinearCombMetricAndEtas S H ↔ ∃ (a : M → ℝ) (b : Fin s → Fin s → M → ℝ),
      ∀ (x : M) (u v : TangentSpace I x), H x u v =
        a x * inner ℝ u v + ∑ i : Fin s, ∑ j : Fin s, b i j x * (S.η i x u * S.η j x v) := Iff.rfl

private theorem horiz_part_mem_ker {S : MetricFPKStructure I M s} (x : M)
    (u : TangentSpace I x) (i : Fin s) :
    S.η i x (u - ∑ a : Fin s, S.η a x u • S.ξ a x) = 0 := by simp [S.η_ξ]

private theorem inner_horiz_part {S : MetricFPKStructure I M s} (x : M) (u v : TangentSpace I x) :
    inner ℝ (u - ∑ a : Fin s, S.η a x u • S.ξ a x) (v - ∑ b : Fin s, S.η b x v • S.ξ b x) =
      inner ℝ u v - ∑ a : Fin s, S.η a x u * S.η a x v := by
  simp only [inner_sub_left, inner_sub_right, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, S.inner_ξ_left, S.inner_ξ_right, map_smul, smul_eq_mul, S.η_ξ, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self,
    Finset.sum_const_zero, sub_zero]

end LinearCombDef

section MainResults

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_sp : Type*} [TopologicalSpace H_sp] {I : ModelWithCorners ℝ E H_sp}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_sp M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section Theorem3_4

variable {s : ℕ}

private theorem sum_sub_diag_mul {α : Type*} [Fintype α] [DecidableEq α] (c : α → α → ℝ)
    (lam : ℝ) (p q : α → ℝ) :
    (∑ a : α, ∑ b : α, (c a b - if a = b then lam else 0) * (p a * q b)) =
      (∑ a : α, ∑ b : α, p a * q b * c a b) - lam * ∑ a : α, p a * q a := by
  simp_rw [sub_mul, Finset.sum_sub_distrib]; congr 1
  · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by simp [ite_mul]

/-- On a generalized `f.pk`-space form with `F k r x ≠ 0`, a parallel symmetric `(0, 2)`-tensor
`H` satisfies `H x u (S.ξ a x) = 0` for all horizontal `u ∈ ⋂ i, ker (S.η i x)` and all `a`. -/
theorem IsParallelBilinear.apply_horizontal_ξ_eq_zero {S : MetricFPKStructure I M s}
    {F₁ F₂ : M → ℝ} {F : Fin s → Fin s → M → ℝ} (hfpk : IsGeneralizedFPKSpaceForm S F₁ F₂ F)
    {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H)
    (hsym : ∀ (x : M) (u v : TangentSpace I x), H x u v = H x v u)
    {x : M} {k r : Fin s} (hF : F k r x ≠ 0)
    {u : TangentSpace I x} (hu : ∀ i : Fin s, S.η i x u = 0) (a : Fin s) :
    H x u (S.ξ a x) = 0 := by
  have hφ2u : S.φ x (S.φ x u) = -u := by simp [S.φ_apply_φ, hu]
  have hstep (b : Fin s) : F k r x * H x u (S.ξ b x) + F k b x * H x u (S.ξ r x) = 0 := by
    have heq := hH.curvature_eq_zero x u (S.ξ k x) (S.ξ r x) (S.ξ b x)
    simp only [hfpk.curvatureTensor_ξ_ξ, hφ2u, neg_smul, smul_neg, neg_neg, map_smul, smul_apply,
      smul_eq_mul, hsym x (S.ξ r x) u] at heq; exact heq
  have hr0 : H x u (S.ξ r x) = 0 := (mul_eq_zero.mp (by linarith [hstep r] :
    (2 * F k r x) * H x u (S.ξ r x) = 0)).resolve_left (mul_ne_zero two_ne_zero hF)
  have ha0 := hstep a; rw [hr0, mul_zero, add_zero] at ha0
  exact (mul_eq_zero.mp ha0).resolve_left hF

/-- Horizontal restriction formula for parallel `H` when `F k r x ≠ 0`. -/
theorem IsParallelBilinear.apply_horizontal_eq_mul_inner {S : MetricFPKStructure I M s}
    {F₁ F₂ : M → ℝ} {F : Fin s → Fin s → M → ℝ} (hfpk : IsGeneralizedFPKSpaceForm S F₁ F₂ F)
    {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H) {x : M} {k r : Fin s} (hF : F k r x ≠ 0)
    {u v : TangentSpace I x} (hu : ∀ i : Fin s, S.η i x u = 0)
    (hv : ∀ i : Fin s, S.η i x v = 0) :
    H x u v =
      ((F k r x)⁻¹ * ∑ j : Fin s, F k j x * H x (S.ξ r x) (S.ξ j x)) * inner ℝ u v := by
  have heq := hH.curvature_eq_zero x u (S.ξ k x) (S.ξ r x) v
  have hR1 : (leviCivitaConnection I M).curvatureTensor x u (S.ξ k x) (S.ξ r x) = F k r x • u := by
    rw [hfpk.curvatureTensor_ξ_ξ x k r u, show S.φ x (S.φ x u) = -u by simp [S.φ_apply_φ, hu],
      neg_smul, smul_neg, neg_neg]
  have hR2 : (leviCivitaConnection I M).curvatureTensor x u (S.ξ k x) v =
      -∑ j : Fin s, (F k j x * inner ℝ u v) • S.ξ j x := by
    rw [hfpk.curvatureTensor_ξ_right x k u v, S.inner_φ_φ]
    simp only [hu, hv, mul_zero, Finset.sum_const_zero, sub_zero, zero_smul, zero_add, smul_smul]
  rw [hR1, hR2] at heq; simp only [map_smul, map_neg, map_sum, smul_apply, smul_eq_mul] at heq
  have hmul : F k r x * H x u v =
      (∑ j : Fin s, F k j x * H x (S.ξ r x) (S.ξ j x)) * inner ℝ u v := by
    rw [(by linarith [heq] : F k r x * H x u v =
      ∑ j : Fin s, F k j x * inner ℝ u v * H x (S.ξ r x) (S.ξ j x)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← one_mul (H x u v), ← inv_mul_cancel₀ hF, mul_assoc, hmul]; ring

/-- **Theorem 3.4 (pointwise)** (`\label{th-sec}`, `main.tex:221-227`). -/
theorem thm_3_4_pointwise_of_ne_zero {S : MetricFPKStructure I M s} {F₁ F₂ : M → ℝ}
    {F : Fin s → Fin s → M → ℝ} (hfpk : IsGeneralizedFPKSpaceForm S F₁ F₂ F)
    {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H)
    (hsym : ∀ (x : M) (u v : TangentSpace I x), H x u v = H x v u)
    {x : M} {k r : Fin s} (hF : F k r x ≠ 0) (u v : TangentSpace I x) :
    let lam : ℝ := (F k r x)⁻¹ * ∑ j : Fin s, F k j x * H x (S.ξ r x) (S.ξ j x)
    H x u v = lam * inner ℝ u v + ∑ a : Fin s, ∑ b : Fin s,
      (H x (S.ξ a x) (S.ξ b x) - if a = b then lam else 0) * (S.η a x u * S.η b x v) := by
  intro lam; set u₀ := u - ∑ a : Fin s, S.η a x u • S.ξ a x
  set v₀ := v - ∑ b : Fin s, S.η b x v • S.ξ b x
  have hu_k := horiz_part_mem_ker x u (S := S); have hv_k := horiz_part_mem_ker x v (S := S)
  have h_uξ : ∀ b, H x u₀ (S.ξ b x) = 0 := hH.apply_horizontal_ξ_eq_zero hfpk hsym hF hu_k
  have h_ξv : ∀ a, H x (S.ξ a x) v₀ = 0 := fun a ↦ by
    rw [hsym]; exact hH.apply_horizontal_ξ_eq_zero hfpk hsym hF hv_k a
  have hdec : H x u v = H x u₀ v₀ +
      ∑ a : Fin s, ∑ b : Fin s, S.η a x u * S.η b x v * H x (S.ξ a x) (S.ξ b x) := by
    conv_lhs => rw [show u = u₀ + ∑ a : Fin s, S.η a x u • S.ξ a x by simp [u₀],
      show v = v₀ + ∑ b : Fin s, S.η b x v • S.ξ b x by simp [v₀]]
    simp only [map_add, map_sum, map_smul, add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, h_uξ, h_ξv, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    refine congrArg (H x u₀ v₀ + ·) ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hdec, hH.apply_horizontal_eq_mul_inner hfpk hF hu_k hv_k, inner_horiz_part,
    sum_sub_diag_mul (fun a b ↦ H x (S.ξ a x) (S.ξ b x)) lam]; ring

/-- **Theorem 3.4 (horizontal-projection form)** (`main.tex:236-248`): corrected Eqs. `(3.5)-(3.6)`.
-/
theorem thm_3_4_pointwise_proj_of_ne_zero {S : MetricFPKStructure I M s} {F₁ F₂ : M → ℝ}
    {F : Fin s → Fin s → M → ℝ} (hfpk : IsGeneralizedFPKSpaceForm S F₁ F₂ F)
    {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H)
    (hsym : ∀ (x : M) (u v : TangentSpace I x), H x u v = H x v u)
    {x : M} {k r : Fin s} (hF : F k r x ≠ 0) (u v : TangentSpace I x) :
    let lam : ℝ := (F k r x)⁻¹ * ∑ j : Fin s, F k j x * H x (S.ξ r x) (S.ξ j x)
    H x u v = lam * (inner ℝ u v - ∑ a : Fin s, S.η a x u * S.η a x v) +
      ∑ a : Fin s, S.η a x u * H x (S.ξ a x) v + ∑ b : Fin s, S.η b x v * H x u (S.ξ b x) -
      ∑ a : Fin s, ∑ b : Fin s, S.η a x u * S.η b x v * H x (S.ξ a x) (S.ξ b x) := by
  intro lam
  have h1 (a : Fin s) (w : TangentSpace I x) :
      H x (S.ξ a x) w = ∑ b : Fin s, S.η b x w * H x (S.ξ a x) (S.ξ b x) := by
    have h0 : H x (S.ξ a x) (w - ∑ b : Fin s, S.η b x w • S.ξ b x) = 0 := by
      rw [hsym]; exact hH.apply_horizontal_ξ_eq_zero hfpk hsym hF (horiz_part_mem_ker x w) a
    conv_lhs => rw [show w = (w - ∑ b : Fin s, S.η b x w • S.ξ b x) +
      ∑ b : Fin s, S.η b x w • S.ξ b x by simp]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, h0, zero_add]
  have hs1 : (∑ a : Fin s, S.η a x u * H x (S.ξ a x) v) =
      ∑ a : Fin s, ∑ b : Fin s, S.η a x u * S.η b x v * H x (S.ξ a x) (S.ξ b x) := by
    simp_rw [h1 _ v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have h2 (b : Fin s) : H x u (S.ξ b x) = ∑ a : Fin s, S.η a x u * H x (S.ξ a x) (S.ξ b x) := by
    rw [hsym, h1 b u]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hsym]
  have hs2 : (∑ b : Fin s, S.η b x v * H x u (S.ξ b x)) =
      ∑ a : Fin s, ∑ b : Fin s, S.η a x u * S.η b x v * H x (S.ξ a x) (S.ξ b x) := by
    simp_rw [h2, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hs1, hs2, thm_3_4_pointwise_of_ne_zero hfpk hH hsym hF u v,
    sum_sub_diag_mul (fun a b ↦ H x (S.ξ a x) (S.ξ b x)) lam]; ring

/-- **Theorem 3.4 (global)** (`\label{th-sec}`, `main.tex:221-227`). -/
theorem thm_3_4 {S : MetricFPKStructure I M s} {F₁ F₂ : M → ℝ} {F : Fin s → Fin s → M → ℝ}
    (hfpk : IsGeneralizedFPKSpaceForm S F₁ F₂ F)
    {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H)
    (hsym : ∀ (x : M) (u v : TangentSpace I x), H x u v = H x v u)
    (hF : ∀ x : M, ∃ k r : Fin s, F k r x ≠ 0) : IsLinearCombMetricAndEtas S H := by
  classical
  let a : M → ℝ := fun x ↦ let k := (hF x).choose; let r := (hF x).choose_spec.choose
    (F k r x)⁻¹ * ∑ j : Fin s, F k j x * H x (S.ξ r x) (S.ξ j x)
  exact ⟨a, fun i j x ↦ H x (S.ξ i x) (S.ξ j x) - if i = j then a x else 0,
    fun x u v ↦ thm_3_4_pointwise_of_ne_zero hfpk hH hsym (hF x).choose_spec.choose_spec u v⟩

/-- **Theorem 3.4 (single nowhere-zero component)**. -/
theorem thm_3_4_of_exists_ne_zero {S : MetricFPKStructure I M s} {F₁ F₂ : M → ℝ}
    {F : Fin s → Fin s → M → ℝ} (hfpk : IsGeneralizedFPKSpaceForm S F₁ F₂ F)
    {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H)
    (hsym : ∀ (x : M) (u v : TangentSpace I x), H x u v = H x v u)
    (hF : ∃ k r : Fin s, ∀ x : M, F k r x ≠ 0) : IsLinearCombMetricAndEtas S H :=
  thm_3_4 hfpk hH hsym fun x ↦ let ⟨k, r, hkr⟩ := hF; ⟨k, r, hkr x⟩

end Theorem3_4

section Remarks3_5_to_3_7

/-- **Remark 3.5 (pointwise)** (`main.tex:250-252`): for `s = 1`, `H = H(ξ, ξ) g`. -/
theorem remark_3_5_pointwise {S : MetricFPKStructure I M 1} {F₁ F₂ : M → ℝ}
    {F : Fin 1 → Fin 1 → M → ℝ} (hfpk : IsGeneralizedFPKSpaceForm S F₁ F₂ F)
    {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H)
    (hsym : ∀ (x : M) (u v : TangentSpace I x), H x u v = H x v u)
    {x : M} (hF : F 0 0 x ≠ 0) (u v : TangentSpace I x) :
    H x u v = H x (S.ξ 0 x) (S.ξ 0 x) * inner ℝ u v := by
  have hmain := thm_3_4_pointwise_of_ne_zero hfpk hH hsym hF u v; dsimp only at hmain
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, ← mul_assoc, inv_mul_cancel₀ hF,
    one_mul] at hmain; simpa using hmain

/-- **Remark 3.5 (global)** (`main.tex:250-252`). -/
theorem remark_3_5 {S : MetricFPKStructure I M 1} {F₁ F₂ : M → ℝ} {F : Fin 1 → Fin 1 → M → ℝ}
    (hfpk : IsGeneralizedFPKSpaceForm S F₁ F₂ F)
    {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H)
    (hsym : ∀ (x : M) (u v : TangentSpace I x), H x u v = H x v u)
    (hF : ∀ x : M, F 0 0 x ≠ 0) (x : M) (u v : TangentSpace I x) :
    H x u v = H x (S.ξ 0 x) (S.ξ 0 x) * inner ℝ u v :=
  remark_3_5_pointwise hfpk hH hsym (hF x) u v

section SManifoldCurvature

variable {s : ℕ}

/-- On any `S`-manifold, `(∇_{ξₖ} φ) X = 0` for every smooth vector field `X`. -/
theorem IsSStructure.covDerivPhi_ξ_left {S : MetricFPKStructure I M s} (hS : IsSStructure S)
    (k : Fin s) {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    covDerivPhi S (S.ξ k) X x = 0 := by
  rw [isSStructure_iff, isKStructure_iff, isNormal_def] at hS
  rcases hS with ⟨⟨hN, hdPhi⟩, hdEta⟩; refine ext_inner_right ℝ fun z ↦ ?_
  obtain ⟨Z, hZ, hZz⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  have hbk := two_mul_inner_covDerivPhi_eq S (S.contMDiff_ξ' k) hX hZ x
  have hφX := S.contMDiff_φ_apply' hX; have hφZ := S.contMDiff_φ_apply' hZ
  rw [hdPhi (S.contMDiff_ξ' k) hφX hφZ x, hdPhi (S.contMDiff_ξ' k) hX hZ x, hN hX hZ x] at hbk
  have h1 (j) : twoDEta S j (fun y ↦ S.φ y (X y)) Z x =
      2 * inner ℝ (S.φ x (X x)) (S.φ x (Z x)) := by rw [hdEta j hφX hZ x, S.fundamentalForm_def]
  have h2 (j) : twoDEta S j (fun y ↦ S.φ y (Z y)) X x =
      2 * inner ℝ (S.φ x (X x)) (S.φ x (Z x)) := by
    rw [hdEta j hφZ hX x, S.fundamentalForm_def, real_inner_comm]
  have h3 (j) : twoDEta S j (fun y ↦ S.φ y (X y)) (S.ξ k) x = 0 := by
    rw [hdEta j hφX (S.contMDiff_ξ' k) x, S.fundamentalForm_def, S.φ_ξ, inner_zero_right, mul_zero]
  have h4 (j) : twoDEta S j (fun y ↦ S.φ y (Z y)) (S.ξ k) x = 0 := by
    rw [hdEta j hφZ (S.contMDiff_ξ' k) x, S.fundamentalForm_def, S.φ_ξ, inner_zero_right, mul_zero]
  simp only [sub_self, inner_zero_left, add_zero, h1, h2, h3, h4, zero_mul,
    Finset.sum_const_zero] at hbk; rw [inner_zero_left, ← hZz]; linarith

/-- On any `S`-manifold, `R(u, ξₖ) ξᵣ = -φ² u`. -/
theorem IsSStructure.curvatureTensor_ξ_ξ {S : MetricFPKStructure I M s} (hS : IsSStructure S)
    (x : M) (k r : Fin s) (u : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u (S.ξ k x) (S.ξ r x) = -S.φ x (S.φ x u) := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hξk := S.contMDiff_ξ' k; have hξr := S.contMDiff_ξ' r
  have md {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) : MDiffAt (T% W) x :=
    hW.contMDiffAt.mdifferentiableAt (by simp)
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  rw [← hXu, (leviCivitaConnection I M).curvatureTensor_apply x hX hξk hξr,
    CovariantDerivative.curvatureOperator_apply]
  have hzero : leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M (S.ξ r) y (S.ξ k y))
      x (X x) = 0 := by
    rw [show (fun y ↦ leviCivitaConnection I M (S.ξ r) y (S.ξ k y)) = 0 from funext fun y ↦ by
      rw [hS.covDeriv_ξ r y (S.ξ k y), S.φ_ξ, neg_zero]; rfl, hcov.zero (Set.mem_univ x)]; rfl
  have hneg : leviCivitaConnection I M (fun y ↦ -S.φ y (X y)) x (S.ξ k x) =
      -leviCivitaConnection I M (fun y ↦ S.φ y (X y)) x (S.ξ k x) := by
    rw [show (fun y ↦ -S.φ y (X y)) = -(fun y ↦ S.φ y (X y)) from rfl,
      hcov.neg (md (S.contMDiff_φ_apply' hX)) (Set.mem_univ x)]; rfl
  have htor : mlieBracket I X (S.ξ k) x = -S.φ x (X x) - leviCivitaConnection I M X x (S.ξ k x) :=
    (((leviCivitaConnection I M).torsion_eq_zero_iff.mp
      (torsion_leviCivitaConnection_eq_zero I (M := M))) (md hX) (md hξk)).symm.trans
      (by rw [hS.covDeriv_ξ k x (X x)])
  have hcov_br : leviCivitaConnection I M (S.ξ r) x (mlieBracket I X (S.ξ k) x) =
      S.φ x (S.φ x (X x)) + S.φ x (leviCivitaConnection I M X x (S.ξ k x)) := by
    rw [hS.covDeriv_ξ r x, htor, map_sub, map_neg, neg_sub, sub_neg_eq_add]; abel
  have hcov_phi := hS.covDerivPhi_ξ_left k hX x; rw [covDerivPhi_def, sub_eq_zero] at hcov_phi
  rw [show (fun y ↦ leviCivitaConnection I M (S.ξ r) y (X y)) = fun y ↦ -S.φ y (X y) from
    funext fun y ↦ hS.covDeriv_ξ r y (X y), hzero, hneg, hcov_br, hcov_phi]; abel

private theorem IsSStructure.apply_horizontal_ξ_eq_zero {S : MetricFPKStructure I M s}
    (hS : IsSStructure S) {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H)
    (hsym : ∀ (x : M) (u v : TangentSpace I x), H x u v = H x v u)
    {x : M} {u : TangentSpace I x} (hu : ∀ i : Fin s, S.η i x u = 0) (a : Fin s) :
    H x u (S.ξ a x) = 0 := by
  have heq := hH.curvature_eq_zero x u (S.ξ a x) (S.ξ a x) (S.ξ a x)
  rw [hS.curvatureTensor_ξ_ξ x a a u, show S.φ x (S.φ x u) = -u by simp [S.φ_apply_φ, hu],
    neg_neg, hsym x (S.ξ a x) u] at heq; linarith

/-- **Remark 3.6 (constancy along `ξ`)** (`main.tex:254-256`). -/
theorem remark_3_6_const_ξ [PreconnectedSpace M]
    {S : MetricFPKStructure I M s} (hS : IsSStructure S)
    {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H)
    (hsym : ∀ (x : M) (u v : TangentSpace I x), H x u v = H x v u)
    (j γ : Fin s) (x y : M) : H x (S.ξ j x) (S.ξ γ x) = H y (S.ξ j y) (S.ξ γ y) := by
  have hH' := (isParallelBilinear_def H).mp hH
  have hprod := (leviCivitaConnection I M).derivBilinearTensor_eq_zero_iff
    (fun _ _ _ h₁ h₂ ↦ hH'.1.mdifferentiableAt_apply h₁ h₂) |>.mp hH'.2
  have hzero (z : M) : mfderiv I 𝓘(ℝ) (fun p ↦ H p (S.ξ j p) (S.ξ γ p)) z = 0 := by
    rw [← TauCeti.mvfderiv_eq_zero_iff]; ext w
    rw [hprod ((S.contMDiff_ξ' j).contMDiffAt.mdifferentiableAt (by simp))
      ((S.contMDiff_ξ' γ).contMDiffAt.mdifferentiableAt (by simp)) w,
      hS.covDeriv_ξ j z w, hS.covDeriv_ξ γ z w]
    have h1 : H z (-S.φ z w) (S.ξ γ z) = 0 := by
      rw [map_neg, neg_apply, neg_eq_zero]
      exact hS.apply_horizontal_ξ_eq_zero hH hsym (fun i ↦ S.η_φ i z w) γ
    have h2 : H z (S.ξ j z) (-S.φ z w) = 0 := by
      rw [map_neg, neg_eq_zero, hsym]
      exact hS.apply_horizontal_ξ_eq_zero hH hsym (fun i ↦ S.η_φ i z w) j
    rw [h1, h2, add_zero]; rfl
  exact (hH'.1.contMDiff (S.contMDiff_ξ' j) (S.contMDiff_ξ' γ)).mdifferentiable (by simp)
    |>.apply_eq_of_mfderiv_eq_zero hzero x y

/-- **Remark 3.6 (`S`-space forms)** (`main.tex:256-260`): constant-coefficient splitting. -/
theorem remark_3_6 [PreconnectedSpace M]
    {S : MetricFPKStructure I M s} {c : M → ℝ} (hSS : IsSSpaceForm S c) (hs : 1 ≤ s)
    {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H)
    (hsym : ∀ (x : M) (u v : TangentSpace I x), H x u v = H x v u) :
    ∃ (a : ℝ) (b : Fin s → Fin s → ℝ), ∀ (x : M) (u v : TangentSpace I x),
      H x u v = a * inner ℝ u v + ∑ i : Fin s, ∑ j : Fin s, b i j * (S.η i x u * S.η j x v) := by
  rw [isSSpaceForm_def] at hSS; by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM; let i₀ : Fin s := ⟨0, hs⟩
    let a : ℝ := ∑ j : Fin s, H x₀ (S.ξ i₀ x₀) (S.ξ j x₀)
    refine ⟨a, fun i j ↦ H x₀ (S.ξ i x₀) (S.ξ j x₀) - if i = j then a else 0, fun x u v ↦ ?_⟩
    have hconst (i j : Fin s) : H x (S.ξ i x) (S.ξ j x) = H x₀ (S.ξ i x₀) (S.ξ j x₀) :=
      remark_3_6_const_ξ hSS.1 hH hsym i j x x₀
    simpa [a, hconst] using thm_3_4_pointwise_of_ne_zero hSS.2 hH hsym (x := x)
      (k := i₀) (r := i₀) one_ne_zero u v
  · exact ⟨0, 0, fun x ↦ (hM ⟨x⟩).elim⟩

end SManifoldCurvature

section SasakianRemark3_7

private theorem sasakian_curvatureTensor_ξ_right
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M} (hS : S.IsSasakian)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) v =
      S.η x v • u - inner ℝ u v • S.ξ x := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [hmc.inner_curvatureTensor_swap_pairs (torsion_leviCivitaConnection_eq_zero I (M := M))
      x u (S.ξ x) v w,
    hmc.inner_curvatureTensor_eq_neg x v w u (S.ξ x), hS.curvatureTensor_ξ x v w,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, S.inner_ξ_left]; ring

/-- **Remark 3.7 (Sasakian proportionality)** (`main.tex:262-266`). -/
theorem remark_3_7 [PreconnectedSpace M]
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M} (hS : S.IsSasakian)
    {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H)
    (hsym : ∀ (x : M) (u v : TangentSpace I x), H x u v = H x v u) :
    ∃ c : ℝ, ∀ (x : M) (u v : TangentSpace I x), H x u v = c * inner ℝ u v := by
  have hSS := (isSStructure_ofAlmostContactMetric_iff S).mpr hS
  have hpt (x : M) (u v : TangentSpace I x) : H x u v = H x (S.ξ x) (S.ξ x) * inner ℝ u v := by
    set u₀ := u - S.η x u • S.ξ x; set v₀ := v - S.η x v • S.ξ x
    have hu₀ : S.η x u₀ = 0 := by simp [u₀]
    have hv₀ : S.η x v₀ = 0 := by simp [v₀]
    have h_uξ : H x u₀ (S.ξ x) = 0 := by
      simpa using hSS.apply_horizontal_ξ_eq_zero hH hsym (fun _ ↦ by simpa using hu₀) 0
    have h_ξv : H x (S.ξ x) v₀ = 0 := by
      rw [hsym]; simpa using hSS.apply_horizontal_ξ_eq_zero hH hsym (fun _ ↦ by simpa using hv₀) 0
    have h_hor : H x u₀ v₀ = H x (S.ξ x) (S.ξ x) * inner ℝ u₀ v₀ := by
      have heq := hH.curvature_eq_zero x u₀ (S.ξ x) (S.ξ x) v₀
      rw [sasakian_curvatureTensor_ξ_right hS x u₀ (S.ξ x), S.η_ξ, one_smul, S.inner_ξ_right,
        hu₀, zero_smul, sub_zero, sasakian_curvatureTensor_ξ_right hS x u₀ v₀, hv₀, zero_smul,
        zero_sub, ← neg_smul, map_smul, smul_eq_mul] at heq; linarith
    have hinner : inner ℝ u₀ v₀ = inner ℝ u v - S.η x u * S.η x v := by
      simp [u₀, v₀, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        S.inner_ξ_left, S.inner_ξ_right]
    conv_lhs => rw [show u = u₀ + S.η x u • S.ξ x by simp [u₀],
      show v = v₀ + S.η x v • S.ξ x by simp [v₀]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h_uξ, h_ξv, mul_zero,
      add_zero, zero_add, h_hor, hinner]; ring
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM; refine ⟨H x₀ (S.ξ x₀) (S.ξ x₀), fun x u v ↦ ?_⟩
    rw [hpt x u v, show H x (S.ξ x) (S.ξ x) = H x₀ (S.ξ x₀) (S.ξ x₀) by
      simpa using remark_3_6_const_ξ hSS hH hsym 0 0 x x₀]
  · exact ⟨0, fun x ↦ (hM ⟨x⟩).elim⟩

/-- **Remark 3.7 (Sasakian-space form specialization)** (`main.tex:262-266`). -/
theorem remark_3_7_sSpaceForm [PreconnectedSpace M]
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M} {c : M → ℝ}
    (hSS : IsSSpaceForm (MetricFPKStructure.ofAlmostContactMetric S) c)
    {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H)
    (hsym : ∀ (x : M) (u v : TangentSpace I x), H x u v = H x v u) :
    ∃ a : ℝ, ∀ (x : M) (u v : TangentSpace I x), H x u v = a * inner ℝ u v := by
  rw [isSSpaceForm_def, isSStructure_ofAlmostContactMetric_iff] at hSS
  exact remark_3_7 hSS.1 hH hsym

/-- **Remark 3.7 (generalized Sasakian-space form specialization)** (`main.tex:262-266`). -/
theorem remark_3_7_generalizedSasakian [PreconnectedSpace M]
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {F₁ F₂ : M → ℝ} {F : Fin 1 → Fin 1 → M → ℝ}
    (hfpk : IsGeneralizedFPKSpaceForm (MetricFPKStructure.ofAlmostContactMetric S) F₁ F₂ F)
    (hF : ∀ x : M, F 0 0 x ≠ 0) (hS : S.IsSasakian)
    {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H)
    (hsym : ∀ (x : M) (u v : TangentSpace I x), H x u v = H x v u) :
    ∃ a : ℝ, ∀ (x : M) (u v : TangentSpace I x), H x u v = a * inner ℝ u v := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM; refine ⟨H x₀ (S.ξ x₀) (S.ξ x₀), fun x u v ↦ ?_⟩
    have hconst : H x (S.ξ x) (S.ξ x) = H x₀ (S.ξ x₀) (S.ξ x₀) := by
      simpa using remark_3_6_const_ξ ((isSStructure_ofAlmostContactMetric_iff S).mpr hS)
        hH hsym 0 0 x x₀
    simpa [hconst] using remark_3_5 hfpk hH hsym hF x u v
  · exact ⟨0, fun x ↦ (hM ⟨x⟩).elim⟩

end SasakianRemark3_7

end Remarks3_5_to_3_7

section Corollary3_11

variable {s : ℕ}

private theorem ricciBilin_symm (x : M) (u v : TangentSpace I x) :
    ricciBilin I M x u v = ricciBilin I M x v u := by
  rw [ricciBilin_apply, ricciBilin_apply]
  exact IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
    (torsion_leviCivitaConnection_eq_zero I (M := M)) x u v

/-- **Corollary 3.11 (pointwise)** (`main.tex:298-303`). -/
theorem cor_3_11_pointwise {S : MetricFPKStructure I M s} {F₁ F₂ : M → ℝ}
    {F : Fin s → Fin s → M → ℝ} (hfpk : IsGeneralizedFPKSpaceForm S F₁ F₂ F)
    (hric : IsRicciSymmetric I M) {x : M} {k r : Fin s} (hF : F k r x ≠ 0)
    (u v : TangentSpace I x) :
    let lam : ℝ := (F k r x)⁻¹ * ∑ j : Fin s, F k j x * ricciBilin I M x (S.ξ r x) (S.ξ j x)
    ricciBilin I M x u v = lam * inner ℝ u v + ∑ a : Fin s, ∑ b : Fin s,
      (ricciBilin I M x (S.ξ a x) (S.ξ b x) - if a = b then lam else 0) *
        (S.η a x u * S.η b x v) :=
  thm_3_4_pointwise_of_ne_zero hfpk (isParallelBilinear_ricciBilin hric) ricciBilin_symm hF u v

/-- **Corollary 3.11 (global)** (`main.tex:298-303`). -/
theorem cor_3_11 {S : MetricFPKStructure I M s} {F₁ F₂ : M → ℝ} {F : Fin s → Fin s → M → ℝ}
    (hfpk : IsGeneralizedFPKSpaceForm S F₁ F₂ F) (hric : IsRicciSymmetric I M)
    (hF : ∀ x : M, ∃ k r : Fin s, F k r x ≠ 0) : IsLinearCombMetricAndEtas S (ricciBilin I M) :=
  thm_3_4 hfpk (isParallelBilinear_ricciBilin hric) ricciBilin_symm hF

end Corollary3_11

section Corollary3_12

variable {s : ℕ}

/-- **Corollary 3.12 (Case 1 repaired, pointwise)** (`main.tex:305-315`). -/
theorem cor_3_12_pointwise (S : MetricFPKStructure I M s) (F : Fin s → Fin s → M → ℝ)
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hprs : SatisfiesPseudoRicciSymmEq I M α) (hharm : TauCeti.Manifold.HasHarmonicCurvature I M)
    {x : M} (hα : α x ≠ 0) (k r : Fin s) :
    let lam : ℝ := (F k r x)⁻¹ * ∑ j : Fin s, F k j x * ricciBilin I M x (S.ξ r x) (S.ξ j x)
    (leviCivitaConnection I M).ricciTensor x = 0 ∧ lam = 0 ∧
      (∀ a b : Fin s, ricciBilin I M x (S.ξ a x) (S.ξ b x) - (if a = b then lam else 0) = 0) ∧
      ∀ u v : TangentSpace I x, lam * inner ℝ u v + ∑ a : Fin s, ∑ b : Fin s,
        (ricciBilin I M x (S.ξ a x) (S.ξ b x) - if a = b then lam else 0) *
          (S.η a x u * S.η b x v) = 0 := by
  intro lam
  have hric0 := ricciTensor_eq_zero_of_satisfiesPseudoRicciSymmEq_of_hasHarmonicCurvature
    hprs hharm hα
  have hbil0 (u v : TangentSpace I x) : ricciBilin I M x u v = 0 := by
    rw [ricciBilin_apply, hric0, LinearMap.zero_apply, LinearMap.zero_apply]
  have hlam : lam = 0 := by simp [lam, hbil0]
  exact ⟨hric0, hlam, fun a b ↦ by simp [hbil0, hlam], fun u v ↦ by simp [hlam, hbil0]⟩

/-- **Corollary 3.12 (Case 1 repaired, global)** (`main.tex:305-315`). -/
theorem cor_3_12_repaired {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hprs : SatisfiesPseudoRicciSymmEq I M α) (hharm : TauCeti.Manifold.HasHarmonicCurvature I M)
    (hα : ∀ x : M, α x ≠ 0) :
    IsRicciFlat I M ∧ IsRicciSymmetric I M ∧ ∀ x : M, ricciBilin I M x = 0 := by
  have hflat := isRicciFlat_of_satisfiesPseudoRicciSymmEq_of_hasHarmonicCurvature hprs hharm hα
  refine ⟨hflat, hflat.isRicciSymmetric, fun x ↦ ?_⟩
  ext u v; rw [ricciBilin_apply, (isRicciFlat_def I M).mp hflat x]; rfl

/-- **Corollary 3.12 (Case 1 repaired on generalized `f.pk`-space forms)**. -/
theorem cor_3_12_repaired_fpk {S : MetricFPKStructure I M s} {F₁ F₂ : M → ℝ}
    {F : Fin s → Fin s → M → ℝ} (hfpk : IsGeneralizedFPKSpaceForm S F₁ F₂ F)
    (hF : ∀ x : M, ∃ k r : Fin s, F k r x ≠ 0) {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hprs : SatisfiesPseudoRicciSymmEq I M α) (hharm : TauCeti.Manifold.HasHarmonicCurvature I M)
    (hα : ∀ x : M, α x ≠ 0) :
    IsLinearCombMetricAndEtas S (ricciBilin I M) ∧ ∀ x : M, ricciBilin I M x = 0 := by
  obtain ⟨_, hsym, hzero⟩ := cor_3_12_repaired hprs hharm hα
  exact ⟨cor_3_11 hfpk hsym hF, hzero⟩

/-- **Corollary 3.12 (nonexistence of genuine pseudo-Ricci-symmetric harmonic manifolds)**. -/
theorem cor_3_12_not_isPseudoRicciSymmetric {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hharm : TauCeti.Manifold.HasHarmonicCurvature I M) (hα : ∀ x : M, α x ≠ 0) :
    ¬ IsPseudoRicciSymmetric I M α :=
  not_isPseudoRicciSymmetric_of_hasHarmonicCurvature_of_forall_ne_zero hharm hα

end Corollary3_12

section RankOneTrue

/-- **Theorem 3.13 (`s = 1`, pointwise)** (`main.tex:320-324`): parallel skew `H` vanishes where
`F 0 0 x ≠ 0`. -/
theorem thm_3_13_rank_one_pointwise {S : MetricFPKStructure I M 1} {F₁ F₂ : M → ℝ}
    {F : Fin 1 → Fin 1 → M → ℝ} (hfpk : IsGeneralizedFPKSpaceForm S F₁ F₂ F)
    {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H)
    (hskew : ∀ (x : M) (u v : TangentSpace I x), H x u v = -H x v u)
    {x : M} (hF : F 0 0 x ≠ 0) : H x = 0 := by
  have hξξ : H x (S.ξ 0 x) (S.ξ 0 x) = 0 := by linarith [hskew x (S.ξ 0 x) (S.ξ 0 x)]
  have hhor {u v : TangentSpace I x} (hu : S.η 0 x u = 0) (hv : S.η 0 x v = 0) : H x u v = 0 := by
    have heq := hH.curvature_eq_zero x u (S.ξ 0 x) (S.ξ 0 x) v
    have hR1 : (leviCivitaConnection I M).curvatureTensor x u (S.ξ 0 x) (S.ξ 0 x) =
        F 0 0 x • u := by
      rw [hfpk.curvatureTensor_ξ_ξ x 0 0 u, show S.φ x (S.φ x u) = -u by simp [S.φ_apply_φ, hu],
        neg_smul, smul_neg, neg_neg]
    have hR2 : (leviCivitaConnection I M).curvatureTensor x u (S.ξ 0 x) v =
        -(F 0 0 x * inner ℝ u v) • S.ξ 0 x := by
      rw [hfpk.curvatureTensor_ξ_right x 0 u v, Fin.sum_univ_one, S.inner_φ_φ]
      simp [hu, hv, smul_smul]
    rw [hR1, hR2, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hξξ, mul_zero,
      add_zero] at heq; exact (mul_eq_zero.mp heq).resolve_left hF
  have hξφ {w : TangentSpace I x} (hw : S.η 0 x w = 0) : H x (S.ξ 0 x) (S.φ x w) = 0 := by
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hww : inner ℝ (S.φ x w) (S.φ x w) = inner ℝ w w := by rw [S.inner_φ_φ]; simp [hw]
      have hφφ2 : inner ℝ (S.φ x w) (S.φ x (S.φ x w)) = 0 := by
        rw [show S.φ x (S.φ x w) = -w by simp [S.φ_apply_φ, hw], inner_neg_right, S.inner_φ_self,
          neg_zero]
      have heq := hH.curvature_eq_zero x w (S.ξ 0 x) w (S.φ x w)
      have hR1 : (leviCivitaConnection I M).curvatureTensor x w (S.ξ 0 x) w =
          -(F 0 0 x * inner ℝ w w) • S.ξ 0 x := by
        rw [hfpk.curvatureTensor_ξ_right x 0 w w, Fin.sum_univ_one, hw, zero_smul, zero_add, hww,
          smul_smul, neg_smul]
      have hR2 : (leviCivitaConnection I M).curvatureTensor x w (S.ξ 0 x) (S.φ x w) = 0 := by
        rw [hfpk.curvatureTensor_ξ_right x 0 w (S.φ x w), Fin.sum_univ_one, S.η_φ, zero_smul,
          zero_add, hφφ2, zero_smul, smul_zero, neg_zero]
      rw [hR1, hR2, map_zero, add_zero, map_smul, smul_apply, smul_eq_mul] at heq
      exact (mul_eq_zero.mp heq).resolve_left
        (neg_ne_zero.mpr (mul_ne_zero hF (inner_self_eq_zero.not.mpr hw0)))
  have hξu {u : TangentSpace I x} (hu : S.η 0 x u = 0) : H x (S.ξ 0 x) u = 0 := by
    have h1 := hξφ (S.η_φ 0 x u)
    rw [show S.φ x (S.φ x u) = -u by simp [S.φ_apply_φ, hu], map_neg, neg_eq_zero] at h1; exact h1
  ext u v; set u₀ := u - S.η 0 x u • S.ξ 0 x; set v₀ := v - S.η 0 x v • S.ξ 0 x
  have hu₀ : S.η 0 x u₀ = 0 := by simp [u₀]
  have hv₀ : S.η 0 x v₀ = 0 := by simp [v₀]
  have huξ : H x u₀ (S.ξ 0 x) = 0 := by rw [hskew]; exact neg_eq_zero.mpr (hξu hu₀)
  conv_lhs => rw [show u = u₀ + S.η 0 x u • S.ξ 0 x by simp [u₀],
    show v = v₀ + S.η 0 x v • S.ξ 0 x by simp [v₀]]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hhor hu₀ hv₀, huξ, hξu hv₀,
    hξξ, mul_zero, add_zero]; rfl

/-- **Theorem 3.13 (`s = 1`, global)** (`main.tex:320-324`). -/
theorem thm_3_13_rank_one_true {S : MetricFPKStructure I M 1} {F₁ F₂ : M → ℝ}
    {F : Fin 1 → Fin 1 → M → ℝ} (hfpk : IsGeneralizedFPKSpaceForm S F₁ F₂ F)
    {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H)
    (hskew : ∀ (x : M) (u v : TangentSpace I x), H x u v = -H x v u)
    (hF : ∀ x : M, F 0 0 x ≠ 0) (x : M) : H x = 0 :=
  thm_3_13_rank_one_pointwise hfpk hH hskew (hF x)

end RankOneTrue


section ProdKStructure

open TauCeti.Manifold (prodVectorField contMDiff_prodVectorField tangentSpaceProdEquiv
  tangentSpaceProdEquiv_prodVectorField tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
  leviCivitaConnection_eq_fderiv_model_space)

variable {s : ℕ}

omit [T2Space M] in
private theorem leviCivita_torsion_free' {U V : Π y : M, TangentSpace I y} {y : M}
    (hU : MDiffAt (T% U) y) (hV : MDiffAt (T% V) y) :
    leviCivitaConnection I M V y (U y) - leviCivitaConnection I M U y (V y) =
      mlieBracket I U V y :=
  ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (torsion_leviCivitaConnection_eq_zero I (M := M))) hU hV

omit [T2Space M] in
private theorem nijenhuisTorsion_eq_covDerivPhi (S : MetricFPKStructure I M s)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    nijenhuisTorsion S X Y x = covDerivPhi S (fun y ↦ S.φ y (X y)) Y x -
      covDerivPhi S (fun y ↦ S.φ y (Y y)) X x + S.φ x (covDerivPhi S Y X x) -
      S.φ x (covDerivPhi S X Y x) := by
  have md {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :=
    hW.contMDiffAt.mdifferentiableAt (x := x) (by simp)
  rw [nijenhuisTorsion_def, ← leviCivita_torsion_free' (md (S.contMDiff_φ_apply' hX))
      (md (S.contMDiff_φ_apply' hY)), ← leviCivita_torsion_free' (md hX) (md hY),
    ← leviCivita_torsion_free' (md (S.contMDiff_φ_apply' hX)) (md hY),
    ← leviCivita_torsion_free' (md hX) (md (S.contMDiff_φ_apply' hY)),
    covDerivPhi_def, covDerivPhi_def, covDerivPhi_def, covDerivPhi_def]; simp only [map_sub]; abel

omit [T2Space M] in
private theorem twoDEta_eq_inner_covDeriv_ξ (S : MetricFPKStructure I M s) (i : Fin s)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    twoDEta S i X Y x = inner ℝ (leviCivitaConnection I M (S.ξ i) x (X x)) (Y x) -
      inner ℝ (leviCivitaConnection I M (S.ξ i) x (Y x)) (X x) := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have md {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :=
    hW.contMDiffAt.mdifferentiableAt (x := x) (by simp)
  have hfun (W : Π y : M, TangentSpace I y) :
      (fun y ↦ S.η i y (W y)) = fun y ↦ inner ℝ (W y) (S.ξ i y) :=
    funext fun y ↦ (S.inner_ξ_right y (W y) i).symm
  rw [twoDEta_def, hfun Y, hfun X, hmc.mvfderiv_inner_eq X (md hY) (md (S.contMDiff_ξ' i)),
    hmc.mvfderiv_inner_eq Y (md hX) (md (S.contMDiff_ξ' i)), ← leviCivita_torsion_free' (md hX)
    (md hY)]
  simp only [inner_sub_left, ← S.inner_ξ_right, real_inner_comm (Y x), real_inner_comm (X x)]; ring

omit [T2Space M] in
private theorem threeDPhi_eq_covDerivPhi (S : MetricFPKStructure I M s)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    threeDPhi S X Y Z x = inner ℝ (Y x) (covDerivPhi S X Z x) +
      inner ℝ (Z x) (covDerivPhi S Y X x) + inner ℝ (X x) (covDerivPhi S Z Y x) := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have md {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :=
    hW.contMDiffAt.mdifferentiableAt (x := x) (by simp)
  have hterm (A B C : Π y : M, TangentSpace I y) (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
      mvfderiv I (fun y ↦ S.fundamentalForm y (B y) (C y)) x (A x) =
        S.fundamentalForm x (leviCivitaConnection I M B x (A x)) (C x) +
          S.fundamentalForm x (B x) (leviCivitaConnection I M C x (A x)) +
          inner ℝ (B x) (covDerivPhi S A C x) := by
    rw [show (fun y ↦ S.fundamentalForm y (B y) (C y)) = fun y ↦ inner ℝ (B y) (S.φ y (C y)) from
        funext fun y ↦ S.fundamentalForm_def y (B y) (C y),
      hmc.mvfderiv_inner_eq A (md hB) (md (S.contMDiff_φ_apply' hC))]
    dsimp only; rw [covDerivPhi_def, inner_sub_right, S.fundamentalForm_def, S.fundamentalForm_def]
    ring
  rw [threeDPhi_def, hterm X Y Z hY hZ, hterm Y Z X hZ hX, hterm Z X Y hX hY,
    ← leviCivita_torsion_free' (md hX) (md hY), ← leviCivita_torsion_free' (md hY) (md hZ),
    ← leviCivita_torsion_free' (md hZ) (md hX)]; simp only [S.fundamentalForm_def, inner_sub_left]
  rw [S.inner_φ_right x (leviCivitaConnection I M X x (Y x)) (Z x),
    S.inner_φ_right x (leviCivitaConnection I M Y x (Z x)) (X x),
    S.inner_φ_right x (leviCivitaConnection I M Z x (X x)) (Y x),
    real_inner_comm (S.φ x (leviCivitaConnection I M X x (Y x))) (Z x),
    real_inner_comm (S.φ x (leviCivitaConnection I M Y x (Z x))) (X x),
    real_inner_comm (S.φ x (leviCivitaConnection I M Z x (X x))) (Y x)]; ring

omit [T2Space M] in
private theorem covDerivPhi_congr_right {S : MetricFPKStructure I M s}
    (X : Π x : M, TangentSpace I x) {Y₁ Y₂ : Π x : M, TangentSpace I x} {x : M}
    (h1 : MDiffAt (T% Y₁) x) (h2 : MDiffAt (T% Y₂) x)
    (hφ1 : MDiffAt (T% fun y ↦ S.φ y (Y₁ y)) x) (hφ2 : MDiffAt (T% fun y ↦ S.φ y (Y₂ y)) x)
    (heq : Y₁ =ᶠ[𝓝 x] Y₂) : covDerivPhi S X Y₁ x = covDerivPhi S X Y₂ x := by
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  rw [covDerivPhi_def, covDerivPhi_def,
    hcov.congr_of_eventuallyEq hφ1 hφ2 Filter.univ_mem (heq.mono fun y hy ↦ congrArg (S.φ y) hy),
    hcov.congr_of_eventuallyEq h1 h2 Filter.univ_mem heq]

omit [T2Space M] in
private theorem covDerivPhi_add_right {S : MetricFPKStructure I M s}
    (X : Π x : M, TangentSpace I x) {Y₁ Y₂ : Π x : M, TangentSpace I x} {x : M}
    (h1 : MDiffAt (T% Y₁) x) (h2 : MDiffAt (T% Y₂) x)
    (hφ1 : MDiffAt (T% fun y ↦ S.φ y (Y₁ y)) x) (hφ2 : MDiffAt (T% fun y ↦ S.φ y (Y₂ y)) x) :
    covDerivPhi S X (Y₁ + Y₂) x = covDerivPhi S X Y₁ x + covDerivPhi S X Y₂ x := by
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  rw [covDerivPhi_def, show (fun y ↦ S.φ y ((Y₁ + Y₂) y)) =
      (fun y ↦ S.φ y (Y₁ y)) + fun y ↦ S.φ y (Y₂ y) from funext fun y ↦ map_add (S.φ y) _ _,
    hcov.add hφ1 hφ2 (Set.mem_univ x), hcov.add h1 h2 (Set.mem_univ x), add_apply, add_apply,
    map_add, covDerivPhi_def, covDerivPhi_def]; abel

omit [T2Space M] in
private theorem covDerivPhi_sum_smul {ι : Type*} (S : MetricFPKStructure I M s)
    (X : Π x : M, TangentSpace I x) (t : Finset ι) {f : ι → M → ℝ}
    {Y : ι → Π x : M, TangentSpace I x} {x : M} (hf : ∀ i ∈ t, MDiffAt (f i) x)
    (hY : ∀ i ∈ t, MDiffAt (T% (Y i)) x) (hφY : ∀ i ∈ t, MDiffAt (T% fun y ↦ S.φ y (Y i y)) x) :
    covDerivPhi S X (fun y ↦ ∑ i ∈ t, f i y • Y i y) x =
      ∑ i ∈ t, f i x • covDerivPhi S X (Y i) x := by
  classical
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  have hφsm (u : Finset ι) (hfu : ∀ i ∈ u, MDiffAt (f i) x)
      (hφYu : ∀ i ∈ u, MDiffAt (T% fun y ↦ S.φ y (Y i y)) x) :
      MDiffAt (T% fun y ↦ S.φ y (∑ i ∈ u, f i y • Y i y)) x := by
    rw [show (T% fun y ↦ S.φ y (∑ i ∈ u, f i y • Y i y)) =
        fun y ↦ ⟨y, ∑ i ∈ u, f i y • S.φ y (Y i y)⟩ from
      funext fun y ↦ TotalSpace.ext rfl (heq_of_eq (by simp [map_sum, map_smul]))]
    exact MDifferentiableAt.sum_section fun i hi ↦ (hfu i hi).smul_section (hφYu i hi)
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, covDerivPhi_def, map_zero]
    rw [show (fun y : M ↦ (0 : TangentSpace I y)) = 0 from rfl, hcov.zero (Set.mem_univ x),
      zero_apply, map_zero, sub_self]
  | @insert a u ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf hY hφY
    have hφa : MDiffAt (T% fun y ↦ S.φ y ((f a • Y a) y)) x :=
      (hf.1.smul_section hφY.1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ TotalSpace.ext rfl (heq_of_eq (by simp [map_smul])))
    have hadd : covDerivPhi S X (fun y ↦ ∑ i ∈ insert a u, f i y • Y i y) x =
        covDerivPhi S X (f a • Y a) x + covDerivPhi S X (fun y ↦ ∑ i ∈ u, f i y • Y i y) x := by
      rw [show (fun y ↦ ∑ i ∈ insert a u, f i y • Y i y) =
        (f a • Y a) + fun y ↦ ∑ i ∈ u, f i y • Y i y from funext fun y ↦ Finset.sum_insert ha]
      exact covDerivPhi_add_right X (hf.1.smul_section hY.1) (MDifferentiableAt.sum_section
        fun i hi ↦ (hf.2 i hi).smul_section (hY.2 i hi)) hφa (hφsm u hf.2 hφY.2)
    have hsmul : covDerivPhi S X (f a • Y a) x = f a x • covDerivPhi S X (Y a) x := by
      rw [covDerivPhi_def, show (fun y ↦ S.φ y ((f a • Y a) y)) = f a • fun y ↦ S.φ y (Y a y) from
          funext fun y ↦ map_smul (S.φ y) _ _, hcov.leibniz hφY.1 hf.1 (Set.mem_univ x),
        hcov.leibniz hY.1 hf.1 (Set.mem_univ x), add_apply, add_apply, smul_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, map_add,
        map_smul, map_smul, covDerivPhi_def, smul_sub]; abel
    rw [hadd, hsmul, ih hf.2 hY.2 hφY.2, Finset.sum_insert ha]

private def constEuclidVec (k : ℕ) (j : Fin k) :
    Π y : EuclideanSpace ℝ (Fin k), TangentSpace (𝓡 k) y :=
  fun y ↦ (tangentSpaceCastModel (𝓡 k) y).symm (EuclideanSpace.single j (1 : ℝ))

private theorem covDeriv_constEuclidVec_eq_zero (k : ℕ) (j : Fin k)
    (y : EuclideanSpace ℝ (Fin k)) (w : TangentSpace (𝓡 k) y) :
    leviCivitaConnection (𝓡 k) (EuclideanSpace ℝ (Fin k)) (constEuclidVec k j) y w = 0 := by
  apply (tangentSpaceCastModel (𝓡 k) y).injective
  conv_lhs => rw [← (tangentSpaceCastModel (𝓡 k) y).symm_apply_apply w]
  rw [leviCivitaConnection_eq_fderiv_model_space (V := constEuclidVec k j) (x := y)
    (differentiableAt_const (c := EuclideanSpace.single j (1 : ℝ)))
    (tangentSpaceCastModel (𝓡 k) y w), map_zero]
  change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin k) ↦ EuclideanSpace.single j (1 : ℝ)) y _ = 0
  simp

private theorem covDeriv_prodEuclidean_ξ_natAdd (S : MetricFPKStructure I M s) (k : ℕ)
    (j : Fin k) (p : M × EuclideanSpace ℝ (Fin k)) (w : TangentSpace (I.prod (𝓡 k)) p) :
    leviCivitaConnection (I.prod (𝓡 k)) (M × EuclideanSpace ℝ (Fin k))
      ((S.prodEuclidean k).ξ (Fin.natAdd s j)) p w = 0 := by
  apply (tangentSpaceProdEquiv p).injective
  have hξ_eq : (S.prodEuclidean k).ξ (Fin.natAdd s j) =
      prodVectorField (0 : Π x : M, TangentSpace I x) (constEuclidVec k j) := by
    funext q; apply (tangentSpaceProdEquiv q).injective
    rw [MetricFPKStructure.prodEuclidean_ξ_natAdd, tangentSpaceProdEquiv_prodVectorField]; rfl
  have hc : CMDiff ∞ (T% (constEuclidVec k j)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  rw [hξ_eq, tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
    (Y₁ := (0 : Π x : M, TangentSpace I x)) ((contMDiff_zeroSection ℝ _).mdifferentiableAt
    one_ne_zero) (hc.contMDiffAt.mdifferentiableAt (by simp)) w,
    ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).zero (Set.mem_univ p.1),
    zero_apply, covDeriv_constEuclidVec_eq_zero]; simp only [map_zero]; rfl

private theorem mdiffAt_prodEuclidean_η_natAdd (S : MetricFPKStructure I M s) (k : ℕ)
    (j : Fin k) {Z : Π q : M × EuclideanSpace ℝ (Fin k), TangentSpace (I.prod (𝓡 k)) q}
    {p : M × EuclideanSpace ℝ (Fin k)} (hZ : MDiffAt (T% Z) p) :
    MDiffAt (fun q ↦ (S.prodEuclidean k).η (Fin.natAdd s j) q (Z q)) p := by
  rw [show (fun q ↦ (S.prodEuclidean k).η (Fin.natAdd s j) q (Z q)) =
    fun q ↦ inner ℝ (Z q) ((S.prodEuclidean k).ξ (Fin.natAdd s j) q) from
    funext fun q ↦ ((S.prodEuclidean k).inner_ξ_right q (Z q) _).symm]
  exact hZ.inner_bundle (((S.prodEuclidean k).contMDiff_ξ' _).contMDiffAt.mdifferentiableAt
    (by simp))

private theorem mvfderiv_prodEuclidean_η_natAdd (S : MetricFPKStructure I M s) (k : ℕ)
    (j : Fin k) {Z : Π q : M × EuclideanSpace ℝ (Fin k), TangentSpace (I.prod (𝓡 k)) q}
    {p : M × EuclideanSpace ℝ (Fin k)} (hZ : MDiffAt (T% Z) p)
    (w : TangentSpace (I.prod (𝓡 k)) p) :
    mvfderiv (I.prod (𝓡 k)) (fun q ↦ (S.prodEuclidean k).η (Fin.natAdd s j) q (Z q)) p w =
      (S.prodEuclidean k).η (Fin.natAdd s j) p
        (leviCivitaConnection (I.prod (𝓡 k)) (M × EuclideanSpace ℝ (Fin k)) Z p w) := by
  obtain ⟨W, _, hWp⟩ := FiberBundle.exists_contMDiff_section_eq (I.prod (𝓡 k))
    (E × EuclideanSpace ℝ (Fin k)) ∞ w
  have hmc := isMetricCompatible_leviCivitaConnection (I := I.prod (𝓡 k))
    (M := M × EuclideanSpace ℝ (Fin k))
  rw [← hWp, show (fun q ↦ (S.prodEuclidean k).η (Fin.natAdd s j) q (Z q)) =
      fun q ↦ inner ℝ (Z q) ((S.prodEuclidean k).ξ (Fin.natAdd s j) q) from
      funext fun q ↦ ((S.prodEuclidean k).inner_ξ_right q (Z q) _).symm,
    hmc.mvfderiv_inner_eq W hZ
      (((S.prodEuclidean k).contMDiff_ξ' _).contMDiffAt.mdifferentiableAt (by simp))]
  dsimp only; rw [hWp, covDeriv_prodEuclidean_ξ_natAdd S k j p w, inner_zero_right, add_zero,
    (S.prodEuclidean k).inner_ξ_right]

private theorem covDerivPhi_prodEuclidean_eq (S : MetricFPKStructure I M s) (k : ℕ)
    (p : M × EuclideanSpace ℝ (Fin k))
    {X Y : Π q : M × EuclideanSpace ℝ (Fin k), TangentSpace (I.prod (𝓡 k)) q}
    (_hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    {U V : Π x : M, TangentSpace I x} (_hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    (hUp : U p.1 = (tangentSpaceProdEquiv p (X p)).1)
    (hVp : V p.1 = (tangentSpaceProdEquiv p (Y p)).1) :
    tangentSpaceProdEquiv p (covDerivPhi (S.prodEuclidean k) X Y p) =
      (covDerivPhi S U V p.1, 0) := by
  let e := trivializationAt E (TangentSpace I) p.1; let b := Module.finBasis ℝ E
  let ψ := equivTangentBundleProd I M (𝓡 k) (EuclideanSpace ℝ (Fin k))
  have hx : p.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p.1
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b hx
  have md {Z : Π q : M × EuclideanSpace ℝ (Fin k), TangentSpace (I.prod (𝓡 k)) q}
      (hZ : CMDiff ∞ (T% Z)) : MDiffAt (T% Z) p := hZ.contMDiffAt.mdifferentiableAt (by simp)
  have mdM {W : Π x : M, TangentSpace I x} (hW : CMDiff ∞ (T% W)) : MDiffAt (T% W) p.1 :=
    hW.contMDiffAt.mdifferentiableAt (by simp)
  have he_prod : MDiffAt (fun q ↦ (e (ψ (T% Y q)).1).2) p :=
    MDifferentiableAt.comp p (g := fun v : TotalSpace E (TangentSpace I) ↦ (e v).2)
      ((Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (IB := I) (n := 1)
        (ψ (T% Y p)).1).mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_fst.comp p (((contMDiff_equivTangentBundleProd (I := I) (M := M)
        (I' := 𝓡 k) (M' := EuclideanSpace ℝ (Fin k)) (n := 1)).mdifferentiable
          one_ne_zero _).comp p (md hY)))
  let f : Fin (Module.finrank ℝ E) → M × EuclideanSpace ℝ (Fin k) → ℝ :=
    fun i q ↦ b.repr (e (ψ (T% Y q)).1).2 i
  let g : Fin k → M × EuclideanSpace ℝ (Fin k) → ℝ :=
    fun j q ↦ (S.prodEuclidean k).η (Fin.natAdd s j) q (Y q)
  let fM : Fin (Module.finrank ℝ E) → M → ℝ := fun i x ↦ e.localFrameCoeff I b i x (V x)
  have hf (i) : MDiffAt (f i) p :=
    ((b.coord i).toContinuousLinearMap.contMDiff.mdifferentiable one_ne_zero _).comp p he_prod
  have hg (j) : MDiffAt (g j) p :=
    ((S.prodEuclidean k).contMDiff_η_apply (Fin.natAdd s j) hY).contMDiffAt.mdifferentiableAt
      (by simp)
  have hfM (i) : MDiffAt (fM i) p.1 := mdifferentiableAt_localFrameCoeff b hx (mdM hV) i
  let sP (i : Fin (Module.finrank ℝ E)) :=
    prodVectorField (F i) (0 : Π y : EuclideanSpace ℝ (Fin k), TangentSpace (𝓡 k) y)
  let vP (j : Fin k) := prodVectorField (0 : Π x : M, TangentSpace I x) (constEuclidVec k j)
  have hcR (j) : CMDiff ∞ (T% (constEuclidVec k j)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hsP (i) : CMDiff ∞ (T% (sP i)) :=
    contMDiff_prodVectorField (hF i) (contMDiff_zeroSection ℝ _)
  have hvP (j) : CMDiff ∞ (T% (vP j)) :=
    contMDiff_prodVectorField (contMDiff_zeroSection ℝ _) (hcR j)
  have hφ_vP (j : Fin k) q : (S.prodEuclidean k).φ q (vP j q) = 0 := by
    apply (tangentSpaceProdEquiv q).injective; rw [MetricFPKStructure.prodEuclidean_φ]
    dsimp only [vP]; rw [tangentSpaceProdEquiv_prodVectorField]; simp; rfl
  let Y₁ (q) := ∑ i, f i q • sP i q; let Y₂ (q) := ∑ j, g j q • vP j q
  have hY_eq : Y =ᶠ[𝓝 p] Y₁ + Y₂ := by
    filter_upwards [continuousAt_fst.eventually (e.open_baseSet.mem_nhds hx),
      Filter.eventually_all.2 fun i ↦ continuousAt_fst.eventually (hFeq i)] with q hq hFq
    have hq' : q.1 ∈ e.baseSet := hq
    have hsum1 : tangentSpaceProdEquiv q (Y₁ q) = (∑ i, f i q • F i q.1, 0) := by
      simp only [Y₁, map_sum, map_smul, sP, tangentSpaceProdEquiv_prodVectorField, Prod.smul_mk]
      exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
    have hsum2 : tangentSpaceProdEquiv q (Y₂ q) = (0, (tangentSpaceCastModel (𝓡 k) q.2).symm
        (∑ j, g j q • EuclideanSpace.single j (1 : ℝ))) := by
      simp only [Y₂, map_sum, map_smul, vP, tangentSpaceProdEquiv_prodVectorField, Prod.smul_mk,
        constEuclidVec]
      exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
    have hexp := b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hq'
      (tangentSpaceProdEquiv q (Y q)).1
    rw [e.continuousLinearMapAt_apply_of_mem ℝ hq' _] at hexp
    have h2eq : (tangentSpaceCastModel (𝓡 k) q.2).symm
        (∑ j : Fin k, g j q • EuclideanSpace.single j (1 : ℝ)) =
        (tangentSpaceProdEquiv q (Y q)).2 := by
      rw [show (∑ j : Fin k, g j q • EuclideanSpace.single j (1 : ℝ)) =
          tangentSpaceCastModel (𝓡 k) q.2 (tangentSpaceProdEquiv q (Y q)).2 from by
        ext r; simp [g, MetricFPKStructure.prodEuclidean_η_natAdd, Finset.sum_apply,
          Pi.single_apply], ContinuousLinearEquiv.symm_apply_apply]
    apply (tangentSpaceProdEquiv q).injective
    rw [Pi.add_apply, map_add, hsum1, hsum2, Prod.mk_add_mk, add_zero, zero_add]
    exact Prod.ext (by simpa only [f, ψ, hFq, equivTangentBundleProd_apply,
      TauCeti.Manifold.tangentSpaceProdEquiv_apply] using hexp) h2eq.symm
  have hV_eq : V =ᶠ[𝓝 p.1] fun x ↦ ∑ i, fM i x • F i x := by
    filter_upwards [e.eventually_eq_localFrame_sum_coeff_smul (I := I) b (s := V) hx,
      Filter.eventually_all.2 hFeq] with x hx' hFx
    exact hx'.trans (Finset.sum_congr rfl fun i _ ↦ by rw [hFx i])
  have hY1_d : MDiffAt (T% Y₁) p :=
    MDifferentiableAt.sum_section fun i _ ↦ (hf i).smul_section (md (hsP i))
  have hY2_d : MDiffAt (T% Y₂) p :=
    MDifferentiableAt.sum_section fun j _ ↦ (hg j).smul_section (md (hvP j))
  have hφY1_d : MDiffAt (T% fun q ↦ (S.prodEuclidean k).φ q (Y₁ q)) p := by
    rw [show (T% fun q ↦ (S.prodEuclidean k).φ q (Y₁ q)) =
        fun q ↦ ⟨q, ∑ i, f i q • (S.prodEuclidean k).φ q (sP i q)⟩ from
      funext fun q ↦ TotalSpace.ext rfl (heq_of_eq (by simp [Y₁, map_sum, map_smul]))]
    exact MDifferentiableAt.sum_section fun i _ ↦
      (hf i).smul_section (md ((S.prodEuclidean k).contMDiff_φ_apply' (hsP i)))
  have hφY2_d : MDiffAt (T% fun q ↦ (S.prodEuclidean k).φ q (Y₂ q)) p := by
    rw [show (T% fun q ↦ (S.prodEuclidean k).φ q (Y₂ q)) =
        T% (0 : Π q : M × EuclideanSpace ℝ (Fin k), TangentSpace (I.prod (𝓡 k)) q) from
      funext fun q ↦ TotalSpace.ext rfl (heq_of_eq (by simp [Y₂, map_sum, map_smul, hφ_vP]))]
    exact (contMDiff_zeroSection ℝ _).mdifferentiableAt one_ne_zero
  have hcov_Y := covDerivPhi_congr_right (S := S.prodEuclidean k) X (md hY)
    (mdifferentiableAt_add_section hY1_d hY2_d) (md ((S.prodEuclidean k).contMDiff_φ_apply' hY))
    ((mdifferentiableAt_add_section hφY1_d hφY2_d).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ TotalSpace.ext rfl
        (heq_of_eq (by simp [Pi.add_apply, map_add])))) hY_eq
  have hcov_vP (j : Fin k) : covDerivPhi (S.prodEuclidean k) X (vP j) p = 0 := by
    have hcd0 : leviCivitaConnection (I.prod (𝓡 k)) (M × EuclideanSpace ℝ (Fin k))
        (vP j) p (X p) = 0 := by
      apply (tangentSpaceProdEquiv p).injective; dsimp only [vP]
      rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
        (Y₁ := (0 : Π x : M, TangentSpace I x))
        ((contMDiff_zeroSection ℝ _).mdifferentiableAt one_ne_zero)
        ((hcR j).contMDiffAt.mdifferentiableAt (by simp)) (X p),
        ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).zero
          (Set.mem_univ p.1), zero_apply, covDeriv_constEuclidVec_eq_zero]
      simp only [map_zero]; rfl
    rw [covDerivPhi_def, show (fun q ↦ (S.prodEuclidean k).φ q (vP j q)) = 0 from
      funext (hφ_vP j), ((leviCivitaConnection (I.prod (𝓡 k)) _).isCovariantDerivativeOn
      (s := Set.univ)).zero (Set.mem_univ p), zero_apply, hcd0, map_zero, sub_zero]
  have hcov_sP (i : Fin (Module.finrank ℝ E)) :
      tangentSpaceProdEquiv p (covDerivPhi (S.prodEuclidean k) X (sP i) p) =
        (covDerivPhi S U (F i) p.1, 0) := by
    have hφeq : (fun q ↦ (S.prodEuclidean k).φ q (sP i q)) =
        prodVectorField (fun x ↦ S.φ x (F i x))
          (0 : Π y : EuclideanSpace ℝ (Fin k), TangentSpace (𝓡 k) y) := by
      funext q; apply (tangentSpaceProdEquiv q).injective
      rw [MetricFPKStructure.prodEuclidean_φ, tangentSpaceProdEquiv_prodVectorField]
      dsimp only [sP]; rw [tangentSpaceProdEquiv_prodVectorField]; rfl
    have hcd1 := tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      (Y₂ := (0 : Π y : EuclideanSpace ℝ (Fin k), TangentSpace (𝓡 k) y))
      (mdM (S.contMDiff_φ_apply' (hF i)))
      ((contMDiff_zeroSection ℝ _).mdifferentiableAt one_ne_zero) (X p)
    have hcd2 := tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      (Y₂ := (0 : Π y : EuclideanSpace ℝ (Fin k), TangentSpace (𝓡 k) y))
      (mdM (hF i)) ((contMDiff_zeroSection ℝ _).mdifferentiableAt one_ne_zero) (X p)
    rw [covDerivPhi_def, map_sub, hφeq, hcd1, MetricFPKStructure.prodEuclidean_φ]
    dsimp only [sP]; rw [hcd2, ← hUp,
      ((leviCivitaConnection (𝓡 k) _).isCovariantDerivativeOn (s := Set.univ)).zero
        (Set.mem_univ p.2), zero_apply, Prod.mk_sub_mk, sub_zero, covDerivPhi_def]
  have hcov_V : covDerivPhi S U V p.1 = ∑ i, fM i p.1 • covDerivPhi S U (F i) p.1 := by
    have hsm : MDiffAt (T% fun x ↦ ∑ i, fM i x • F i x) p.1 :=
      MDifferentiableAt.sum_section fun i _ ↦ (hfM i).smul_section (mdM (hF i))
    have hφsm : MDiffAt (T% fun x ↦ S.φ x (∑ i, fM i x • F i x)) p.1 := by
      rw [show (T% fun x ↦ S.φ x (∑ i, fM i x • F i x)) =
          fun x ↦ ⟨x, ∑ i, fM i x • S.φ x (F i x)⟩ from
        funext fun x ↦ TotalSpace.ext rfl (heq_of_eq (by simp [map_sum, map_smul]))]
      exact MDifferentiableAt.sum_section fun i _ ↦
        (hfM i).smul_section (mdM (S.contMDiff_φ_apply' (hF i)))
    rw [covDerivPhi_congr_right U (mdM hV) hsm (mdM (S.contMDiff_φ_apply' hV)) hφsm hV_eq,
      covDerivPhi_sum_smul S U Finset.univ (fun i _ ↦ hfM i) (fun i _ ↦ mdM (hF i))
        (fun i _ ↦ mdM (S.contMDiff_φ_apply' (hF i)))]
  have hf_eq (i : Fin (Module.finrank ℝ E)) : f i p = fM i p.1 := by
    rw [show fM i p.1 = b.repr (e (T% V p.1)).2 i from e.localFrameCoeff_eq_coeff (I := I) hx]
    simp only [f, ψ, equivTangentBundleProd_apply,
      TauCeti.Manifold.tangentSpaceProdEquiv_apply, hVp]
  rw [hcov_Y, covDerivPhi_add_right X hY1_d hY2_d hφY1_d hφY2_d,
    covDerivPhi_sum_smul (S.prodEuclidean k) X Finset.univ (fun i _ ↦ hf i)
      (fun i _ ↦ md (hsP i)) (fun i _ ↦ md ((S.prodEuclidean k).contMDiff_φ_apply' (hsP i))),
    covDerivPhi_sum_smul (S.prodEuclidean k) X Finset.univ (fun j _ ↦ hg j)
      (fun j _ ↦ md (hvP j)) (fun j _ ↦ md ((S.prodEuclidean k).contMDiff_φ_apply' (hvP j)))]
  simp only [map_sum, map_smul, hcov_vP, hcov_sP, smul_zero, Finset.sum_const_zero, add_zero,
    hf_eq, hcov_V]; exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])

/-- Euclidean product stabilization preserves normality (`N = 0`). -/
theorem isNormal_prodEuclidean (S : MetricFPKStructure I M s) (k : ℕ) (hN : IsNormal S) :
    IsNormal (S.prodEuclidean k) := by
  rw [isNormal_def] at hN ⊢; intro X Y hX hY p
  obtain ⟨U, hU, hUp⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞
    (tangentSpaceProdEquiv p (X p)).1
  obtain ⟨V, hV, hVp⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞
    (tangentSpaceProdEquiv p (Y p)).1
  have hφU : S.φ p.1 (U p.1) = (tangentSpaceProdEquiv p ((S.prodEuclidean k).φ p (X p))).1 := by
    rw [MetricFPKStructure.prodEuclidean_φ, hUp]
  have hφV : S.φ p.1 (V p.1) = (tangentSpaceProdEquiv p ((S.prodEuclidean k).φ p (Y p))).1 := by
    rw [MetricFPKStructure.prodEuclidean_φ, hVp]
  apply (tangentSpaceProdEquiv p).injective
  rw [normalityTensor_def, nijenhuisTorsion_eq_covDerivPhi (S.prodEuclidean k) hX hY p]
  simp only [map_add, map_sub, map_zero,
    covDerivPhi_prodEuclidean_eq S k p ((S.prodEuclidean k).contMDiff_φ_apply' hX) hY
      (S.contMDiff_φ_apply' hU) hV hφU hVp,
    covDerivPhi_prodEuclidean_eq S k p ((S.prodEuclidean k).contMDiff_φ_apply' hY) hX
      (S.contMDiff_φ_apply' hV) hU hφV hUp, MetricFPKStructure.prodEuclidean_φ,
    covDerivPhi_prodEuclidean_eq S k p hY hX hV hU hVp hUp,
    covDerivPhi_prodEuclidean_eq S k p hX hY hU hV hUp hVp]
  have htwo_left (i : Fin s) : twoDEta (S.prodEuclidean k) (Fin.castAdd k i) X Y p =
      twoDEta S i U V p.1 := by
    rw [twoDEta_eq_inner_covDeriv_ξ _ _ hX hY p, twoDEta_eq_inner_covDeriv_ξ _ _ hU hV p.1]
    have hξ_eq : (S.prodEuclidean k).ξ (Fin.castAdd k i) =
        prodVectorField (S.ξ i) (0 : Π y : EuclideanSpace ℝ (Fin k), TangentSpace (𝓡 k) y) := by
      funext q; apply (tangentSpaceProdEquiv q).injective
      rw [MetricFPKStructure.prodEuclidean_ξ_castAdd, tangentSpaceProdEquiv_prodVectorField]; rfl
    have hcd (Z : Π q : M × EuclideanSpace ℝ (Fin k), TangentSpace (I.prod (𝓡 k)) q) :
        tangentSpaceProdEquiv p (leviCivitaConnection (I.prod (𝓡 k)) _
          (prodVectorField (S.ξ i) 0) p (Z p)) =
          (leviCivitaConnection I M (S.ξ i) p.1 (tangentSpaceProdEquiv p (Z p)).1, 0) := by
      rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
        (Y₂ := (0 : Π y : EuclideanSpace ℝ (Fin k), TangentSpace (𝓡 k) y))
        ((S.contMDiff_ξ' i).contMDiffAt.mdifferentiableAt (by simp))
        ((contMDiff_zeroSection ℝ _).mdifferentiableAt one_ne_zero) (Z p),
        ((leviCivitaConnection (𝓡 k) _).isCovariantDerivativeOn (s := Set.univ)).zero
          (Set.mem_univ p.2), zero_apply]
    rw [TauCeti.Manifold.inner_tangentSpace_prod p _ (Y p),
      TauCeti.Manifold.inner_tangentSpace_prod p _ (X p), hξ_eq, hcd X, hcd Y]
    simp only [inner_zero_left, add_zero, hUp, hVp]
  have htwo_right (j : Fin k) : twoDEta (S.prodEuclidean k) (Fin.natAdd s j) X Y p = 0 := by
    rw [twoDEta_eq_inner_covDeriv_ξ _ _ hX hY p, covDeriv_prodEuclidean_ξ_natAdd,
      covDeriv_prodEuclidean_ξ_natAdd]; simp
  have hsum : tangentSpaceProdEquiv p
      (∑ a : Fin (s + k), twoDEta (S.prodEuclidean k) a X Y p • (S.prodEuclidean k).ξ a p) =
      (∑ i : Fin s, twoDEta S i U V p.1 • S.ξ i p.1, 0) := by
    rw [Fin.sum_univ_add, map_add, map_sum, map_sum]
    simp only [map_smul, map_zero, MetricFPKStructure.prodEuclidean_ξ_castAdd, htwo_left,
      htwo_right, zero_smul, Finset.sum_const_zero, add_zero]
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  have hNp := hN hU hV p.1; rw [normalityTensor_def, nijenhuisTorsion_eq_covDerivPhi S hU hV p.1]
    at hNp
  rw [hsum]; simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero]; exact Prod.ext hNp rfl

/-- Euclidean product stabilization preserves `IsKStructure` (`N = 0` and `3 dΦ = 0`). -/
theorem isKStructure_prodEuclidean (S : MetricFPKStructure I M s) (k : ℕ)
    (hK : IsKStructure S) : IsKStructure (S.prodEuclidean k) := by
  rw [isKStructure_def] at hK ⊢
  refine ⟨isNormal_prodEuclidean S k hK.1, fun X Y Z hX hY hZ p ↦ ?_⟩
  obtain ⟨U, hU, hUp⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞
    (tangentSpaceProdEquiv p (X p)).1
  obtain ⟨V, hV, hVp⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞
    (tangentSpaceProdEquiv p (Y p)).1
  obtain ⟨W, hW, hWp⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞
    (tangentSpaceProdEquiv p (Z p)).1
  rw [threeDPhi_eq_covDerivPhi (S.prodEuclidean k) hX hY hZ p,
    TauCeti.Manifold.inner_tangentSpace_prod p (Y p),
    TauCeti.Manifold.inner_tangentSpace_prod p (Z p),
    TauCeti.Manifold.inner_tangentSpace_prod p (X p),
    covDerivPhi_prodEuclidean_eq S k p hX hZ hU hW hUp hWp,
    covDerivPhi_prodEuclidean_eq S k p hY hX hV hU hVp hUp,
    covDerivPhi_prodEuclidean_eq S k p hZ hY hW hV hWp hVp]
  simp only [inner_zero_right, add_zero, ← hUp, ← hVp, ← hWp,
    ← threeDPhi_eq_covDerivPhi S hU hV hW p.1]; exact hK.2 hU hV hW p.1

end ProdKStructure

end MainResults

section ConcreteWitnessesAndDisproof

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- `S³ × ℝ²` is Ricci-symmetric. -/
theorem isRicciSymmetric_stdSphere3ProdR2 :
    IsRicciSymmetric ((𝓡 3).prod (𝓡 2))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2)) := by
  rw [isRicciSymmetric_def]; intro p; ext u v w
  rw [TauCeti.Manifold.derivRicciTensor_leviCivitaConnection_prod,
    (isRicciSymmetric_def (𝓡 3) _).mp (isRicciSymmetric_sphere 3) p.1,
    (isRicciSymmetric_def (𝓡 2) _).mp (isRicciSymmetric_euclideanSpace 2) p.2]; simp

/-- `S³ × ℝ²` is not Ricci-flat. -/
theorem not_isRicciFlat_stdSphere3ProdR2 :
    ¬ IsRicciFlat ((𝓡 3).prod (𝓡 2))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2)) := by
  intro hflat; rw [isRicciFlat_def] at hflat
  let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2) :=
    (⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp [PiLp.norm_single]⟩, 0)
  let v₀ := stdSphere3ProdR2FPK.ξ (Fin.castAdd 2 0) p₀
  have hv₀_comp : TauCeti.Manifold.tangentSpaceProdEquiv p₀ v₀ = ((stdSphereFPK 1).ξ 0 p₀.1, 0) :=
    by rw [show v₀ = stdSphere3ProdR2FPK.ξ (Fin.castAdd 2 0) p₀ from rfl,
      stdSphere3ProdR2FPK_def]; exact MetricFPKStructure.prodEuclidean_ξ_castAdd _ 2 p₀ 0
  have hv₀_fst : inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p₀ v₀).1
      (TauCeti.Manifold.tangentSpaceProdEquiv p₀ v₀).1 = 1 := by
    have hprod := TauCeti.Manifold.inner_tangentSpace_prod p₀ v₀ v₀
    rw [hv₀_comp] at hprod; simp only [inner_zero_left, add_zero] at hprod
    rw [hv₀_comp, ← hprod, real_inner_self_eq_norm_sq, stdSphere3ProdR2FPK.norm_ξ, one_pow]
  have hric : (leviCivitaConnection ((𝓡 3).prod (𝓡 2)) _).ricciTensor p₀ v₀ v₀ = 0 := by
    rw [hflat p₀]; rfl
  rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_prod, TauCeti.ricciTensor_sphere,
    TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space] at hric
  simp only [LinearMap.zero_apply, add_zero, Nat.cast_ofNat, hv₀_fst] at hric; norm_num at hric

/-- Explicit Ricci formula on `S³ × ℝ²`: `Ric = 2 g - 2 η₁ ⊗ η₁ - 2 η₂ ⊗ η₂`. -/
theorem ricciBilin_stdSphere3ProdR2_eq
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace ((𝓡 3).prod (𝓡 2)) p) :
    ricciBilin ((𝓡 3).prod (𝓡 2))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2)) p u v =
      2 * inner ℝ u v - 2 * (stdSphere3ProdR2FPK.η (Fin.natAdd 1 (0 : Fin 2)) p u *
          stdSphere3ProdR2FPK.η (Fin.natAdd 1 (0 : Fin 2)) p v) -
        2 * (stdSphere3ProdR2FPK.η (Fin.natAdd 1 (1 : Fin 2)) p u *
          stdSphere3ProdR2FPK.η (Fin.natAdd 1 (1 : Fin 2)) p v) := by
  rw [ricciBilin_apply, TauCeti.Manifold.ricciTensor_leviCivitaConnection_prod,
    TauCeti.ricciTensor_sphere, TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space]
  simp only [LinearMap.zero_apply, add_zero, Nat.cast_ofNat]
  have hprod := TauCeti.Manifold.inner_tangentSpace_prod p u v
  have hsnd : inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
      (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 =
      stdSphere3ProdR2FPK.η (Fin.natAdd 1 (0 : Fin 2)) p u *
          stdSphere3ProdR2FPK.η (Fin.natAdd 1 (0 : Fin 2)) p v +
        stdSphere3ProdR2FPK.η (Fin.natAdd 1 (1 : Fin 2)) p u *
          stdSphere3ProdR2FPK.η (Fin.natAdd 1 (1 : Fin 2)) p v := by
    rw [stdSphere3ProdR2FPK_def, MetricFPKStructure.prodEuclidean_η_natAdd _ 2 p 0 u,
      MetricFPKStructure.prodEuclidean_η_natAdd _ 2 p 0 v,
      MetricFPKStructure.prodEuclidean_η_natAdd _ 2 p 1 u,
      MetricFPKStructure.prodEuclidean_η_natAdd _ 2 p 1 v,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    simp only [NormedSpace.fromTangentSpace, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two]; ring
  linarith

/-- Joint non-vacuity witness for Theorem 3.4 and Corollary 3.11 on `S³ × ℝ²`. -/
theorem witness_thm_3_4_cor_3_11_stdSphere3ProdR2 :
    2 ≤ (3 : ℕ) ∧ IsGeneralizedFPKSpaceForm stdSphere3ProdR2FPK (fun _ ↦ 1) (fun _ ↦ 0)
        (padMatrixProd (fun (_ _ : Fin 1) _ ↦ 1) 2) ∧
      (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2),
        ∃ k r : Fin 3, padMatrixProd (fun (_ _ : Fin 1) _ ↦ 1) 2 k r p ≠ 0) ∧
      IsRicciSymmetric ((𝓡 3).prod (𝓡 2))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2)) ∧
      ¬ IsRicciFlat ((𝓡 3).prod (𝓡 2))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2)) ∧
      IsLinearCombMetricAndEtas stdSphere3ProdR2FPK (ricciBilin ((𝓡 3).prod (𝓡 2))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2))) := by
  have hF : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2),
      ∃ k r : Fin 3, padMatrixProd (fun (_ _ : Fin 1) _ ↦ 1) 2 k r p ≠ 0 := fun _ ↦
    ⟨Fin.castAdd 2 0, Fin.castAdd 2 0, by rw [padMatrixProd_castAdd_castAdd]; exact one_ne_zero⟩
  exact ⟨by decide, stdSphere3ProdR2_isGeneralizedFPKSpaceForm, hF,
    isRicciSymmetric_stdSphere3ProdR2, not_isRicciFlat_stdSphere3ProdR2,
    cor_3_11 stdSphere3ProdR2_isGeneralizedFPKSpaceForm isRicciSymmetric_stdSphere3ProdR2 hF⟩

private def euclidR2FPK : MetricFPKStructure (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2 where
  toPointwise y :=
    { φ := 0, ξ i := (tangentSpaceCastModel (𝓡 2) y).symm (EuclideanSpace.single i (1 : ℝ))
      η i := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.comp
        (tangentSpaceCastModel (𝓡 2) y).toLinearEquiv.toLinearMap
      η_ξ i j := by change (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) i = _; simp
      φ_apply_φ v := by
        apply (tangentSpaceCastModel (𝓡 2) y).injective
        simp only [LinearMap.zero_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          ContinuousLinearEquiv.coe_toLinearEquiv, map_zero, map_add, map_neg, map_sum,
          ContinuousLinearEquiv.apply_symm_apply, map_smul]
        ext i; fin_cases i <;> simp [Fin.sum_univ_two]
      φ_ξ _ := rfl
      inner_φ_φ u v := by
        simp only [LinearMap.zero_apply, inner_zero_left]
        rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
        have hproj (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
            (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap w = w i := rfl
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          ContinuousLinearEquiv.coe_toLinearEquiv, hproj, NormedSpace.fromTangentSpace,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]; ring }
  contMDiff_ξ _ := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  contMDiff_φ_apply _ _ := contMDiff_zeroSection ℝ _

/-- Joint non-vacuity witness for repaired Corollary 3.12 on `ℝ²`. -/
theorem witness_cor_3_12_repaired_r2 :
    ∃ (S : MetricFPKStructure (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2)
      (α : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace (𝓡 2) x →L[ℝ] ℝ),
      IsGeneralizedFPKSpaceForm S (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ _ ↦ 1) ∧
      (∀ _ : EuclideanSpace ℝ (Fin 2), ∃ _ _ : Fin 2, (1 : ℝ) ≠ 0) ∧
      TauCeti.Manifold.HasHarmonicCurvature (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∧
      SatisfiesPseudoRicciSymmEq (𝓡 2) (EuclideanSpace ℝ (Fin 2)) α ∧ (∀ x, α x ≠ 0) := by
  let α : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace (𝓡 2) x →L[ℝ] ℝ := fun x ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      (tangentSpaceCastModel (𝓡 2) x).toContinuousLinearMap
  refine ⟨euclidR2FPK, α, ⟨contMDiff_const, contMDiff_const, fun _ _ ↦ contMDiff_const,
    fun x u v w ↦ by
      rw [TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
      simp [show ∀ z w, euclidR2FPK.φ z w = 0 from fun _ _ ↦ by
        rw [MetricFPKStructure.φ_def]; rfl]⟩,
    fun _ ↦ ⟨0, 0, one_ne_zero⟩, TauCeti.Manifold.hasHarmonicCurvature_euclideanSpace 2,
    by rw [satisfiesPseudoRicciSymmEq_def]; intro x u v w
       rw [(isRicciSymmetric_def (𝓡 2) _).mp (isRicciSymmetric_euclideanSpace 2) x,
         TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space]; simp,
    fun x h0 ↦ by
      have hev := congrArg (fun L ↦ L (euclidR2FPK.ξ 0 x)) h0
      have h1 : α x (euclidR2FPK.ξ 0 x) = 1 := by
        rw [MetricFPKStructure.ξ_def]
        change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1
        simp
      rw [h1] at hev; simp at hev⟩

/-- Joint non-vacuity witness for `thm_3_13_rank_one_true` on `S⁵`. -/
theorem witness_thm_3_13_rank_one_stdSphere5 :
    ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) ∧
      IsSStructure (stdSphereFPK 2) ∧
      IsGeneralizedFPKSpaceForm (stdSphereFPK 2) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ _ ↦ 1) ∧
      (∀ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1, (1 : ℝ) ≠ 0) ∧
      ¬ IsRicciFlat (𝓡 5) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) ∧
      ∀ H : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) →
          TangentSpace (𝓡 5) x →L[ℝ] TangentSpace (𝓡 5) x →L[ℝ] ℝ,
        IsParallelBilinear (I := 𝓡 5) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) H →
        (∀ x u v, H x u v = -H x v u) → ∀ x, H x = 0 :=
  ⟨TauCeti.connectedSpace_euclideanSphere (by decide),
    by rw [stdSphereFPK_def, isSStructure_ofAlmostContactMetric_iff]
       exact TauCeti.Manifold.isSasakian_stdSphereSasakianStructure 2,
    stdSphere5_isGeneralizedFPKSpaceForm, fun _ ↦ one_ne_zero,
    not_isRicciFlat_sphere (n := 5) (by decide),
    fun _ hH hskew ↦ thm_3_13_rank_one_true stdSphere5_isGeneralizedFPKSpaceForm hH hskew
      fun _ ↦ one_ne_zero⟩

/-- `stdSphere3ProdR2FPK` on `S³ × ℝ²` is normal (`IsNormal`). -/
theorem isNormal_stdSphere3ProdR2 : IsNormal stdSphere3ProdR2FPK := by
  have hSS : IsSStructure (stdSphereFPK 1) := by
    rw [stdSphereFPK_def, isSStructure_ofAlmostContactMetric_iff]
    exact TauCeti.Manifold.isSasakian_stdSphereSasakianStructure 1
  rw [isSStructure_def, isKStructure_def] at hSS; rw [stdSphere3ProdR2FPK_def]
  exact isNormal_prodEuclidean _ 2 hSS.1.1

/-- `stdSphere3ProdR2FPK` on `S³ × ℝ²` is a `K`-structure (`IsKStructure`). -/
theorem isKStructure_stdSphere3ProdR2 : IsKStructure stdSphere3ProdR2FPK := by
  have hSS : IsSStructure (stdSphereFPK 1) := by
    rw [stdSphereFPK_def, isSStructure_ofAlmostContactMetric_iff]
    exact TauCeti.Manifold.isSasakian_stdSphereSasakianStructure 1
  rw [isSStructure_def] at hSS; rw [stdSphere3ProdR2FPK_def]
  exact isKStructure_prodEuclidean _ 2 hSS.1

/-- Parallel nonzero skew-symmetric `2`-form `H = η₁ ∧ η₂` on `S³ × ℝ²` (`s = 3`). -/
def skewWitnessH
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2)) :
    TangentSpace ((𝓡 3).prod (𝓡 2)) p →L[ℝ] TangentSpace ((𝓡 3).prod (𝓡 2)) p →L[ℝ] ℝ :=
  (innerSL ℝ (stdSphere3ProdR2FPK.ξ (Fin.natAdd 1 (0 : Fin 2)) p)).smulRight
      (innerSL ℝ (stdSphere3ProdR2FPK.ξ (Fin.natAdd 1 (1 : Fin 2)) p)) -
    (innerSL ℝ (stdSphere3ProdR2FPK.ξ (Fin.natAdd 1 (1 : Fin 2)) p)).smulRight
      (innerSL ℝ (stdSphere3ProdR2FPK.ξ (Fin.natAdd 1 (0 : Fin 2)) p))

/-- Pointwise evaluation `skewWitnessH p u v = η₁(u) η₂(v) - η₂(u) η₁(v)`. -/
@[simp]
theorem skewWitnessH_apply
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace ((𝓡 3).prod (𝓡 2)) p) :
    skewWitnessH p u v =
      stdSphere3ProdR2FPK.η (Fin.natAdd 1 (0 : Fin 2)) p u *
          stdSphere3ProdR2FPK.η (Fin.natAdd 1 (1 : Fin 2)) p v -
        stdSphere3ProdR2FPK.η (Fin.natAdd 1 (1 : Fin 2)) p u *
          stdSphere3ProdR2FPK.η (Fin.natAdd 1 (0 : Fin 2)) p v := by simp [skewWitnessH]

/-- `skewWitnessH` is skew-symmetric at every point. -/
theorem skewWitnessH_skew
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace ((𝓡 3).prod (𝓡 2)) p) : skewWitnessH p u v = -skewWitnessH p v u := by
  rw [skewWitnessH_apply, skewWitnessH_apply]; ring

/-- `skewWitnessH` is non-zero at every point `p`. -/
theorem skewWitnessH_ne_zero
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2)) :
    skewWitnessH p ≠ 0 := fun h0 ↦ by
  have hev := congrArg (fun B ↦ B (stdSphere3ProdR2FPK.ξ (Fin.natAdd 1 (0 : Fin 2)) p)
    (stdSphere3ProdR2FPK.ξ (Fin.natAdd 1 (1 : Fin 2)) p)) h0
  simp [stdSphere3ProdR2FPK.η_ξ] at hev

private theorem mdiffAt_stdSphere3ProdR2_η_natAdd (j : Fin 2)
    {Z : Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2),
      TangentSpace ((𝓡 3).prod (𝓡 2)) q}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hZ : MDifferentiableAt ((𝓡 3).prod (𝓡 2)) ((𝓡 3).prod (𝓡 2)).tangent (T% Z) p) :
    MDifferentiableAt ((𝓡 3).prod (𝓡 2)) 𝓘(ℝ)
      (fun q ↦ stdSphere3ProdR2FPK.η (Fin.natAdd 1 j) q (Z q)) p := by
  rw [stdSphere3ProdR2FPK_def]; exact mdiffAt_prodEuclidean_η_natAdd (stdSphereFPK 1) 2 j hZ

private theorem mvfderiv_stdSphere3ProdR2_η_natAdd (j : Fin 2)
    {Z : Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2),
      TangentSpace ((𝓡 3).prod (𝓡 2)) q}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hZ : MDifferentiableAt ((𝓡 3).prod (𝓡 2)) ((𝓡 3).prod (𝓡 2)).tangent (T% Z) p)
    (w : TangentSpace ((𝓡 3).prod (𝓡 2)) p) :
    mvfderiv ((𝓡 3).prod (𝓡 2))
      (fun q ↦ stdSphere3ProdR2FPK.η (Fin.natAdd 1 j) q (Z q)) p w =
      stdSphere3ProdR2FPK.η (Fin.natAdd 1 j) p
        (leviCivitaConnection ((𝓡 3).prod (𝓡 2)) _ Z p w) := by
  rw [stdSphere3ProdR2FPK_def]; exact mvfderiv_prodEuclidean_η_natAdd (stdSphereFPK 1) 2 j hZ w

/-- `skewWitnessH` is parallel (`∇ skewWitnessH = 0`) on `S³ × ℝ²`. -/
theorem isParallelBilinear_skewWitnessH :
    IsParallelBilinear (I := (𝓡 3).prod (𝓡 2))
      (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2))
      skewWitnessH := by
  have hsmooth : SmoothBilinearPair ((𝓡 3).prod (𝓡 2))
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) skewWitnessH := by
    rw [smoothBilinearPair_def]; intro σ τ hσ hτ
    rw [show (fun p ↦ skewWitnessH p (σ p) (τ p)) = fun p ↦
        stdSphere3ProdR2FPK.η (Fin.natAdd 1 (0 : Fin 2)) p (σ p) *
          stdSphere3ProdR2FPK.η (Fin.natAdd 1 (1 : Fin 2)) p (τ p) -
        stdSphere3ProdR2FPK.η (Fin.natAdd 1 (1 : Fin 2)) p (σ p) *
          stdSphere3ProdR2FPK.η (Fin.natAdd 1 (0 : Fin 2)) p (τ p) from
      funext fun p ↦ skewWitnessH_apply p (σ p) (τ p)]
    exact (((stdSphere3ProdR2FPK.contMDiff_η_apply _ hσ).mul
      (stdSphere3ProdR2FPK.contMDiff_η_apply _ hτ)).sub
      ((stdSphere3ProdR2FPK.contMDiff_η_apply _ hσ).mul
        (stdSphere3ProdR2FPK.contMDiff_η_apply _ hτ))).of_le (by simp)
  rw [isParallelBilinear_def]
  refine ⟨hsmooth, (leviCivitaConnection ((𝓡 3).prod (𝓡 2)) _).derivBilinearTensor_eq_zero_iff
    (fun _ _ _ h₁ h₂ ↦ hsmooth.mdifferentiableAt_apply h₁ h₂) |>.mpr fun p σ τ hσ hτ w ↦ ?_⟩
  have h0σ := mdiffAt_stdSphere3ProdR2_η_natAdd 0 hσ
  have h1σ := mdiffAt_stdSphere3ProdR2_η_natAdd 1 hσ
  have h0τ := mdiffAt_stdSphere3ProdR2_η_natAdd 0 hτ
  have h1τ := mdiffAt_stdSphere3ProdR2_η_natAdd 1 hτ
  rw [show (fun q ↦ skewWitnessH q (σ q) (τ q)) =
      ((fun q ↦ stdSphere3ProdR2FPK.η (Fin.natAdd 1 (0 : Fin 2)) q (σ q)) *
        fun q ↦ stdSphere3ProdR2FPK.η (Fin.natAdd 1 (1 : Fin 2)) q (τ q)) -
      ((fun q ↦ stdSphere3ProdR2FPK.η (Fin.natAdd 1 (1 : Fin 2)) q (σ q)) *
        fun q ↦ stdSphere3ProdR2FPK.η (Fin.natAdd 1 (0 : Fin 2)) q (τ q)) from
      funext fun q ↦ skewWitnessH_apply q (σ q) (τ q),
    mvfderiv_sub (h0σ.mul h1τ) (h1σ.mul h0τ), sub_apply, mvfderiv_mul h0σ h1τ,
    mvfderiv_mul h1σ h0τ]
  have d0σ := mvfderiv_stdSphere3ProdR2_η_natAdd 0 hσ w
  have d1σ := mvfderiv_stdSphere3ProdR2_η_natAdd 1 hσ w
  have d0τ := mvfderiv_stdSphere3ProdR2_η_natAdd 0 hτ w
  have d1τ := mvfderiv_stdSphere3ProdR2_η_natAdd 1 hτ w
  simp only [add_apply, smul_apply, smul_eq_mul, d0σ, d1σ, d0τ, d1τ, skewWitnessH_apply]
  ring

/-- **Theorem 3.13 (Case-2 disproof on `S³ × ℝ²`)** (`main.tex:320-324`). -/
theorem thm_3_13_disproof :
    ¬ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H_sp : Type} [TopologicalSpace H_sp] {I : ModelWithCorners ℝ E H_sp}
        {M : Type} [TopologicalSpace M] [ChartedSpace H_sp M] [T2Space M] [IsManifold I ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        {s : ℕ}, 1 ≤ s → (S : MetricFPKStructure I M s) → [ConnectedSpace M] →
        IsKStructure S → {F₁ F₂ : M → ℝ} → {F : Fin s → Fin s → M → ℝ} →
        IsGeneralizedFPKSpaceForm S F₁ F₂ F → (∃ k r : Fin s, ∀ x : M, F k r x ≠ 0) →
        (H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →
        IsParallelBilinear (I := I) (M := M) H →
        (∀ (x : M) (u v : TangentSpace I x), H x u v = -H x v u) → ∀ x : M, H x = 0 := by
  intro hall
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by decide)
  let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2) :=
    (⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp [PiLp.norm_single]⟩, 0)
  exact skewWitnessH_ne_zero p₀ (hall (by decide : 1 ≤ 3) stdSphere3ProdR2FPK
    isKStructure_stdSphere3ProdR2 stdSphere3ProdR2_isGeneralizedFPKSpaceForm
    ⟨Fin.castAdd 2 0, Fin.castAdd 2 0, fun _ ↦ by rw [padMatrixProd_castAdd_castAdd]; norm_num⟩
    skewWitnessH isParallelBilinear_skewWitnessH skewWitnessH_skew p₀)

/-- Joint witness bundling all properties of `skewWitnessH` on `S³ × ℝ²`. -/
theorem witness_thm_3_13_disproof_stdSphere3ProdR2 :
    ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2)) ∧
      IsKStructure stdSphere3ProdR2FPK ∧
      IsGeneralizedFPKSpaceForm stdSphere3ProdR2FPK (fun _ ↦ 1) (fun _ ↦ 0)
        (padMatrixProd (fun (_ _ : Fin 1) _ ↦ 1) 2) ∧
      (∃ k r : Fin 3, ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ×
          EuclideanSpace ℝ (Fin 2),
        padMatrixProd (fun (_ _ : Fin 1) _ ↦ 1) 2 k r p ≠ 0) ∧
      IsParallelBilinear (I := (𝓡 3).prod (𝓡 2))
        (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2))
        skewWitnessH ∧
      (∀ p u v, skewWitnessH p u v = -skewWitnessH p v u) ∧ ∃ p, skewWitnessH p ≠ 0 := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by decide)
  exact ⟨inferInstance, isKStructure_stdSphere3ProdR2, stdSphere3ProdR2_isGeneralizedFPKSpaceForm,
    ⟨Fin.castAdd 2 0, Fin.castAdd 2 0, fun _ ↦ by rw [padMatrixProd_castAdd_castAdd]; norm_num⟩,
    isParallelBilinear_skewWitnessH, skewWitnessH_skew,
    ⟨(⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp [PiLp.norm_single]⟩, 0),
      skewWitnessH_ne_zero _⟩⟩

end ConcreteWitnessesAndDisproof

end Papers.arxiv_2010_05548

end
