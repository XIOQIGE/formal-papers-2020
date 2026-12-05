module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tito Alexandro Medina Tejeda,
   "Extendibility and boundedness of invariants on singularities of wavefronts",
   arXiv:2011.09511v2, https://arxiv.org/abs/2011.09511. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09511.Defs

/-!
# Coordinate Invariance and Parallel Surfaces

Formalizes Section 3 (Proposition 3.3, Lemma 3.1, Lemma 3.2) of T. A. Medina-Tejeda, *Extendibility
and boundedness of invariants on singularities of wavefronts* (`arXiv:2011.09511v2`):

- **Proposition 3.3 (`\label{inv}`, Invariance property)**: transformation laws of
  `λ_Ω`, `K_Ω`, `H_Ω`, `k_{1Ω}`, `k_{2Ω}` under reparametrization `x ∘ h` with pullback frame
  `Ω^h = (Ω ∘ h) Dh` (invariant for orientation-preserving diffeomorphisms; `H_{Ω^h}` flips sign
  when `det(Dh) < 0`).
- **Lemma 3.1 (`\label{lem1}`)**: local existence of an embedded regular parallel surface
  `y_l = x + l n` (`l ≠ 0`) whose derivative `D y_l` forms a tangent moving base of `x` with
  `Λ_{D y_l} = I - l α_l`.
- **Lemma 3.2 (`\label{lem2}`)**: curvature formulas on `Ω = D y_l`, equivalence between
  `rank(Dx(p)) = 0` and `p` being an umbilical point of `y_l` with positive Gaussian curvature,
  and equivalence between `rank(Dx(p)) = 1` and `y_l` being free of umbilical points on an open
  neighborhood of `p`.

## Main declarations

In `namespace Papers.arxiv_2011_09511`:

- `tmbDensity_tmbPullback`, `tmbRelCurv_tmbPullback`, `tmbRelMeanCurv_tmbPullback`,
  `tmbRelPrincipalCurv_tmbPullback_of_det_pos`.
- `parallelSurface`, `exists_parallelSurface_tmb`, `parallelSurface_tmb_curvatures`,
  `isRankZeroSingularPoint_iff_isUmbilicalAt_parallelSurface`,
  `isRankOneSingularPoint_iff_exists_nhds_not_isUmbilicalAt_parallelSurface`.

## Source correspondence

Compiled source: `Extendibility.tex` (`arXiv:2011.09511v2`),
Proposition 3.3 (`\label{inv}`), Lemma 3.1 (`\label{lem1}`), and Lemma 3.2 (`\label{lem2}`).

## Formalization notes

- Proposition 3.3 (`\label{inv}`) holds for orientation-preserving diffeomorphisms (`det Dh > 0`);
  for orientation-reversing diffeomorphisms (`det Dh < 0`), `H_{Ω^h} = -(H_Ω ∘ h)`. See
  `Papers/arxiv_2011_09511/Errata.lean` and `README.md`.
- Lemma 3.1 (`\label{lem1}`) is formalized with `l ≠ 0` and `Topology.IsEmbedding`; the strict
  positivity claim `l > 0` can fail on a cuspidal edge. See
  `Papers/arxiv_2011_09511/ErrataLemma36.lean` and `README.md`.
-/

@[expose] public section

open Filter Function InnerProductGeometry Matrix Set Topology WaveFront WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2011_09511

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Jacobian matrix `Dh(q)` of a smooth planar map `h : ℝ² → ℝ²` with respect to the standard
basis of `ℝ²`. -/
noncomputable def jacobianMat (h : ℝ² → ℝ²) (q : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ h q)

/-- Entrywise formula for `jacobianMat h q`. -/
theorem jacobianMat_apply (h : ℝ² → ℝ²) (q : ℝ²) (i j : Fin 2) :
    jacobianMat h q i j = (fderiv ℝ h q (EuclideanSpace.single j 1)) i := by
  simp [jacobianMat, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

/-! ### 1. Proposition 3.3 (`\label{inv}`): Reparametrization Invariance -/

private lemma contDiffAt_jacobianMat_entry {h : ℝ² → ℝ²} {q : ℝ²}
    (hh : ContDiffAt ℝ ∞ h q) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun r ↦ jacobianMat h r i j) q := by
  have heq : (fun r ↦ jacobianMat h r i j) =
      fun r ↦ (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i)
        ((fderiv ℝ h r) (EuclideanSpace.single j 1)) := by
    funext r; rw [jacobianMat_apply]; rfl
  rw [heq]
  exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).contDiff.contDiffAt.comp q
    ((hh.fderiv_right (by simp)).clm_apply contDiffAt_const)

private lemma paramTangent_comp_eq_sum {f : ℝ² → ℝ³} {h : ℝ² → ℝ²} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (h q)) (hh : DifferentiableAt ℝ h q) (i : Fin 2) :
    ParametricSurface.paramTangent (f ∘ h) q i =
      jacobianMat h q 0 i • ParametricSurface.paramTangent f (h q) 0 +
      jacobianMat h q 1 i • ParametricSurface.paramTangent f (h q) 1 := by
  rw [ParametricSurface.paramTangent_def, fderiv_comp q hf hh, ContinuousLinearMap.comp_apply]
  have hv : fderiv ℝ h q (EuclideanSpace.single i 1) =
      jacobianMat h q 0 i • EuclideanSpace.single 0 1 +
      jacobianMat h q 1 i • EuclideanSpace.single 1 1 := by
    ext k; fin_cases k <;> simp [jacobianMat_apply]
  rw [hv, map_add, map_smul, map_smul, ParametricSurface.paramTangent_def,
    ParametricSurface.paramTangent_def]

/-- Column expansion of `tmbPullback w h q k` in terms of `jacobianMat h q`. -/
theorem tmbPullback_eq_sum (w : ℝ² → (Fin 2 → ℝ³)) (h : ℝ² → ℝ²) (q : ℝ²) (k : Fin 2) :
    tmbPullback w h q k =
      jacobianMat h q 0 k • w (h q) 0 + jacobianMat h q 1 k • w (h q) 1 := by
  simp [tmbPullback_apply]; rfl

/-- Pullback `Ω^h = (Ω ∘ h) Dh` of a tangent moving base under a local diffeomorphism `h`
is a tangent moving base for `x ∘ h`. -/
theorem tmbPullback_isTangentMovingBaseOn {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U V : Set ℝ²} {h : ℝ² → ℝ²} (hw : IsTangentMovingBaseOn x w U) (hV : IsOpen V)
    (hh : ContDiffOn ℝ ∞ h V) (hmaps : MapsTo h V U)
    (hdet : ∀ q ∈ V, (jacobianMat h q).det ≠ 0) :
    IsTangentMovingBaseOn (x ∘ h) (tmbPullback w h) V := by
  refine ⟨hV, hw.contDiffOn_surface.comp hh hmaps, ?_, fun q hq ↦ ?_⟩
  · rw [contDiffOn_pi]
    intro i q hq
    have hhi := hh.contDiffAt (hV.mem_nhds hq)
    have hwi (j : Fin 2) : ContDiffAt ℝ ∞ (fun r ↦ w (h r) j) q :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ³) j).contDiff.contDiffAt.comp
        (h q) (hw.contDiffOn_base.contDiffAt (hw.isOpen.mem_nhds (hmaps hq)))).comp q hhi
    have heq : (fun r ↦ tmbPullback w h r i) =
        fun r ↦ jacobianMat h r 0 i • w (h r) 0 + jacobianMat h r 1 i • w (h r) 1 := by
      funext r; exact tmbPullback_eq_sum w h r i
    rw [heq]
    exact (((contDiffAt_jacobianMat_entry hhi 0 i).smul (hwi 0)).add
      ((contDiffAt_jacobianMat_entry hhi 1 i).smul (hwi 1))).contDiffWithinAt
  · let J := jacobianMat h q
    have hJ : IsUnit J.det := (hdet q hq).isUnit
    have hli : LinearIndependent ℝ (tmbPullback w h q) := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hcomb : (J 0 0 * c 0 + J 0 1 * c 1) • w (h q) 0 +
          (J 1 0 * c 0 + J 1 1 * c 1) • w (h q) 1 = 0 := by
        have hc' : c 0 • tmbPullback w h q 0 + c 1 • tmbPullback w h q 1 = 0 := by
          simpa [Fin.sum_univ_two] using hc
        rw [tmbPullback_eq_sum, tmbPullback_eq_sum] at hc'
        calc
          (J 0 0 * c 0 + J 0 1 * c 1) • w (h q) 0 +
              (J 1 0 * c 0 + J 1 1 * c 1) • w (h q) 1
            = c 0 • (J 0 0 • w (h q) 0 + J 1 0 • w (h q) 1) +
              c 1 • (J 0 1 • w (h q) 0 + J 1 1 • w (h q) 1) := by module
          _ = 0 := hc'
      have hcoeffs := Fintype.linearIndependent_iff.mp (hw.linearIndependent (hmaps hq))
        ![J 0 0 * c 0 + J 0 1 * c 1, J 1 0 * c 0 + J 1 1 * c 1]
        (by simpa [Fin.sum_univ_two] using hcomb)
      have hmul : J *ᵥ c = 0 := by
        ext k; fin_cases k
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hcoeffs 0
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hcoeffs 1
      have hc0 := Matrix.eq_zero_of_mulVec_eq_zero (hdet q hq) hmul
      intro i; exact congrFun hc0 i
    have hspan_base (k : Fin 2) : ParametricSurface.paramTangent x (h q) k ∈
        Submodule.span ℝ (Set.range (tmbPullback w h q)) := by
      have hmem : ParametricSurface.paramTangent x (h q) k ∈
          Submodule.span ℝ (Set.range (w (h q))) := by
        fin_cases k
        · have hm := (hw.2.2.2 (h q) (hmaps hq)).2.1
          rw [partialU_eq_paramTangent] at hm; exact hm
        · have hm := (hw.2.2.2 (h q) (hmaps hq)).2.2
          rw [partialV_eq_paramTangent] at hm; exact hm
      rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hmem with ⟨a, ha⟩
      have ha' : a 0 • w (h q) 0 + a 1 • w (h q) 1 = ParametricSurface.paramTangent x (h q) k := by
        simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using ha
      let b : Fin 2 → ℝ := J⁻¹ *ᵥ ![a 0, a 1]
      have hJb : J *ᵥ b = ![a 0, a 1] := by
        simp only [b, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJ, Matrix.one_mulVec]
      have hb0 : J 0 0 * b 0 + J 0 1 * b 1 = a 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hJb 0
      have hb1 : J 1 0 * b 0 + J 1 1 * b 1 = a 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hJb 1
      refine Finsupp.mem_span_range_iff_exists_finsupp.mpr
        ⟨Finsupp.single 0 (b 0) + Finsupp.single 1 (b 1), ?_⟩
      rw [Finsupp.sum_add_index (by simp) (fun _ _ _ _ ↦ add_smul _ _ _),
        Finsupp.sum_single_index (zero_smul _ (tmbPullback w h q 0)),
        Finsupp.sum_single_index (zero_smul _ (tmbPullback w h q 1))]
      rw [tmbPullback_eq_sum, tmbPullback_eq_sum]
      calc
        b 0 • (J 0 0 • w (h q) 0 + J 1 0 • w (h q) 1) +
            b 1 • (J 0 1 • w (h q) 0 + J 1 1 • w (h q) 1)
          = (J 0 0 * b 0 + J 0 1 * b 1) • w (h q) 0 +
            (J 1 0 * b 0 + J 1 1 * b 1) • w (h q) 1 := by module
        _ = a 0 • w (h q) 0 + a 1 • w (h q) 1 := by rw [hb0, hb1]
        _ = ParametricSurface.paramTangent x (h q) k := ha'
    have hxd := (hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds (hmaps hq))).differentiableAt
      (by simp)
    have hhd := (hh.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
    refine ⟨hli, ?_, ?_⟩
    · rw [partialU_eq_paramTangent, paramTangent_comp_eq_sum hxd hhd 0]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hspan_base 0))
        (Submodule.smul_mem _ _ (hspan_base 1))
    · rw [partialV_eq_paramTangent, paramTangent_comp_eq_sum hxd hhd 1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hspan_base 0))
        (Submodule.smul_mem _ _ (hspan_base 1))

/-- Matrix conjugation `Λ_{Ω^h} = (Dh)ᵀ (Λ_Ω ∘ h) (Dh)⁻ᵀ` under pullback `Ω^h = (Ω ∘ h) Dh`. -/
theorem tmbLambda_tmbPullback {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U V : Set ℝ²} {h : ℝ² → ℝ²} (hw : IsTangentMovingBaseOn x w U) (hV : IsOpen V)
    (hh : ContDiffOn ℝ ∞ h V) (hmaps : MapsTo h V U)
    (hdet : ∀ q ∈ V, (jacobianMat h q).det ≠ 0) {q : ℝ²} (hq : q ∈ V) :
    tmbLambda (x ∘ h) (tmbPullback w h) q =
      (jacobianMat h q)ᵀ * tmbLambda x w (h q) * ((jacobianMat h q)ᵀ)⁻¹ := by
  have hwp := tmbPullback_isTangentMovingBaseOn hw hV hh hmaps hdet
  have hli := hwp.linearIndependent hq
  let J := jacobianMat h q
  let K := Jᵀ
  have hK : IsUnit K.det := by
    rw [Matrix.det_transpose]; exact (hdet q hq).isUnit
  have hxd := (hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds (hmaps hq))).differentiableAt
    (by simp)
  have hhd := (hh.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
  have hcol (i : Fin 2) :
      tmbLambda (x ∘ h) (tmbPullback w h) q i 0 • tmbPullback w h q 0 +
        tmbLambda (x ∘ h) (tmbPullback w h) q i 1 • tmbPullback w h q 1 =
      (K * tmbLambda x w (h q) * K⁻¹) i 0 • tmbPullback w h q 0 +
        (K * tmbLambda x w (h q) * K⁻¹) i 1 • tmbPullback w h q 1 := by
    rw [← hwp.paramTangent_eq_sum_base hq i, paramTangent_comp_eq_sum hxd hhd i,
      hw.paramTangent_eq_sum_base (hmaps hq) 0, hw.paramTangent_eq_sum_base (hmaps hq) 1]
    let hL := tmbLambda x w (h q)
    have hKK : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul _ hK
    have h00 : K⁻¹ 0 0 * K 0 0 + K⁻¹ 0 1 * K 1 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hKK 0) 0
    have h01 : K⁻¹ 0 0 * K 0 1 + K⁻¹ 0 1 * K 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hKK 0) 1
    have h10 : K⁻¹ 1 0 * K 0 0 + K⁻¹ 1 1 * K 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hKK 1) 0
    have h11 : K⁻¹ 1 0 * K 0 1 + K⁻¹ 1 1 * K 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hKK 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have hc0 : ((K i 0 * hL 0 0 + K i 1 * hL 1 0) * K⁻¹ 0 0 +
          (K i 0 * hL 0 1 + K i 1 * hL 1 1) * K⁻¹ 1 0) * K 0 0 +
        ((K i 0 * hL 0 0 + K i 1 * hL 1 0) * K⁻¹ 0 1 +
          (K i 0 * hL 0 1 + K i 1 * hL 1 1) * K⁻¹ 1 1) * K 1 0 =
        K i 0 * hL 0 0 + K i 1 * hL 1 0 := by
      calc
        _ = (K i 0 * hL 0 0 + K i 1 * hL 1 0) *
              (K⁻¹ 0 0 * K 0 0 + K⁻¹ 0 1 * K 1 0) +
            (K i 0 * hL 0 1 + K i 1 * hL 1 1) *
              (K⁻¹ 1 0 * K 0 0 + K⁻¹ 1 1 * K 1 0) := by ring
        _ = K i 0 * hL 0 0 + K i 1 * hL 1 0 := by rw [h00, h10]; ring
    have hc1 : ((K i 0 * hL 0 0 + K i 1 * hL 1 0) * K⁻¹ 0 0 +
          (K i 0 * hL 0 1 + K i 1 * hL 1 1) * K⁻¹ 1 0) * K 0 1 +
        ((K i 0 * hL 0 0 + K i 1 * hL 1 0) * K⁻¹ 0 1 +
          (K i 0 * hL 0 1 + K i 1 * hL 1 1) * K⁻¹ 1 1) * K 1 1 =
        K i 0 * hL 0 1 + K i 1 * hL 1 1 := by
      calc
        _ = (K i 0 * hL 0 0 + K i 1 * hL 1 0) *
              (K⁻¹ 0 0 * K 0 1 + K⁻¹ 0 1 * K 1 1) +
            (K i 0 * hL 0 1 + K i 1 * hL 1 1) *
              (K⁻¹ 1 0 * K 0 1 + K⁻¹ 1 1 * K 1 1) := by ring
        _ = K i 0 * hL 0 1 + K i 1 * hL 1 1 := by rw [h01, h11]; ring
    rw [tmbPullback_eq_sum, tmbPullback_eq_sum]
    have hK00 : jacobianMat h q 0 0 = K 0 0 := rfl
    have hK01 : jacobianMat h q 0 1 = K 1 0 := rfl
    have hK10 : jacobianMat h q 1 0 = K 0 1 := rfl
    have hK11 : jacobianMat h q 1 1 = K 1 1 := rfl
    have hKi0 : jacobianMat h q 0 i = K i 0 := rfl
    have hKi1 : jacobianMat h q 1 i = K i 1 := rfl
    rw [hK00, hK01, hK10, hK11, hKi0, hKi1]
    dsimp only [K, J, hL]
    calc
      K i 0 • (hL 0 0 • w (h q) 0 + hL 0 1 • w (h q) 1) +
          K i 1 • (hL 1 0 • w (h q) 0 + hL 1 1 • w (h q) 1)
        = (K i 0 * hL 0 0 + K i 1 * hL 1 0) • w (h q) 0 +
          (K i 0 * hL 0 1 + K i 1 * hL 1 1) • w (h q) 1 := by module
      _ = (((K i 0 * hL 0 0 + K i 1 * hL 1 0) * K⁻¹ 0 0 +
              (K i 0 * hL 0 1 + K i 1 * hL 1 1) * K⁻¹ 1 0) * K 0 0 +
            ((K i 0 * hL 0 0 + K i 1 * hL 1 0) * K⁻¹ 0 1 +
              (K i 0 * hL 0 1 + K i 1 * hL 1 1) * K⁻¹ 1 1) * K 1 0) • w (h q) 0 +
          (((K i 0 * hL 0 0 + K i 1 * hL 1 0) * K⁻¹ 0 0 +
              (K i 0 * hL 0 1 + K i 1 * hL 1 1) * K⁻¹ 1 0) * K 0 1 +
            ((K i 0 * hL 0 0 + K i 1 * hL 1 0) * K⁻¹ 0 1 +
              (K i 0 * hL 0 1 + K i 1 * hL 1 1) * K⁻¹ 1 1) * K 1 1) • w (h q) 1 := by
          rw [hc0, hc1]
      _ = ((K i 0 * hL 0 0 + K i 1 * hL 1 0) * K⁻¹ 0 0 +
            (K i 0 * hL 0 1 + K i 1 * hL 1 1) * K⁻¹ 1 0) •
            (K 0 0 • w (h q) 0 + K 0 1 • w (h q) 1) +
          ((K i 0 * hL 0 0 + K i 1 * hL 1 0) * K⁻¹ 0 1 +
            (K i 0 * hL 0 1 + K i 1 * hL 1 1) * K⁻¹ 1 1) •
            (K 1 0 • w (h q) 0 + K 1 1 • w (h q) 1) := by module
  ext i j
  have hdiff : (tmbLambda (x ∘ h) (tmbPullback w h) q i 0 -
        (K * tmbLambda x w (h q) * K⁻¹) i 0) • tmbPullback w h q 0 +
      (tmbLambda (x ∘ h) (tmbPullback w h) q i 1 -
        (K * tmbLambda x w (h q) * K⁻¹) i 1) • tmbPullback w h q 1 = 0 := by
    calc
      (tmbLambda (x ∘ h) (tmbPullback w h) q i 0 -
            (K * tmbLambda x w (h q) * K⁻¹) i 0) • tmbPullback w h q 0 +
          (tmbLambda (x ∘ h) (tmbPullback w h) q i 1 -
            (K * tmbLambda x w (h q) * K⁻¹) i 1) • tmbPullback w h q 1
        = (tmbLambda (x ∘ h) (tmbPullback w h) q i 0 • tmbPullback w h q 0 +
            tmbLambda (x ∘ h) (tmbPullback w h) q i 1 • tmbPullback w h q 1) -
          ((K * tmbLambda x w (h q) * K⁻¹) i 0 • tmbPullback w h q 0 +
            (K * tmbLambda x w (h q) * K⁻¹) i 1 • tmbPullback w h q 1) := by module
      _ = 0 := by rw [hcol i, sub_self]
  have hc := Fintype.linearIndependent_iff.mp hli
    ![tmbLambda (x ∘ h) (tmbPullback w h) q i 0 - (K * tmbLambda x w (h q) * K⁻¹) i 0,
      tmbLambda (x ∘ h) (tmbPullback w h) q i 1 - (K * tmbLambda x w (h q) * K⁻¹) i 1]
    (by simpa [Fin.sum_univ_two] using hdiff)
  fin_cases j
  · exact sub_eq_zero.mp (hc 0)
  · exact sub_eq_zero.mp (hc 1)

/-- **Proposition 3.3 (`\label{inv}`, density invariance)**: `λ_{Ω^h} = λ_Ω ∘ h` for any
local diffeomorphism `h`. -/
theorem tmbDensity_tmbPullback {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U V : Set ℝ²} {h : ℝ² → ℝ²} (hw : IsTangentMovingBaseOn x w U) (hV : IsOpen V)
    (hh : ContDiffOn ℝ ∞ h V) (hmaps : MapsTo h V U)
    (hdet : ∀ q ∈ V, (jacobianMat h q).det ≠ 0) {q : ℝ²} (hq : q ∈ V) :
    tmbDensity (x ∘ h) (tmbPullback w h) q = tmbDensity x w (h q) := by
  rw [tmbDensity_def, tmbLambda_tmbPullback hw hV hh hmaps hdet hq,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    Matrix.det_transpose, mul_right_comm (jacobianMat h q).det _ ((jacobianMat h q).det)⁻¹,
    mul_inv_cancel₀ (hdet q hq), one_mul, ← tmbDensity_def]

/-- Transformation of the induced unit normal under pullback `Ω^h = (Ω ∘ h) Dh`:
`n_{Ω^h}(q) = sgn(det Dh(q)) n_Ω(h(q))`. -/
theorem tmbNormal_tmbPullback {w : ℝ² → (Fin 2 → ℝ³)} {h : ℝ² → ℝ²} {q : ℝ²}
    (hdet : (jacobianMat h q).det ≠ 0) :
    tmbNormal (tmbPullback w h) q =
      (if 0 < (jacobianMat h q).det then (1 : ℝ) else -1) • tmbNormal w (h q) := by
  let J := jacobianMat h q
  have hcr : tmbCross (tmbPullback w h) q = J.det • tmbCross w (h q) := by
    rw [tmbCross_def, tmbPullback_eq_sum, tmbPullback_eq_sum, tmbCross_def, cross3_def,
      Matrix.det_fin_two]
    dsimp only [J]
    ext k; fin_cases k <;> simp [cross_apply] <;> ring
  rw [tmbNormal_def, hcr, norm_smul, Real.norm_eq_abs, tmbNormal_def]
  dsimp only [J]
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · rw [abs_of_neg hneg, ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt.mpr hneg.le),
      mul_inv, inv_neg, neg_mul, neg_smul, neg_smul, smul_smul, mul_assoc,
      mul_comm ‖tmbCross w (h q)‖⁻¹, ← mul_assoc, inv_mul_cancel₀ hneg.ne, one_mul, one_smul]
  · rw [abs_of_pos hpos, ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn, one_smul,
      mul_inv, smul_smul, mul_assoc, mul_comm ‖tmbCross w (h q)‖⁻¹, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul]

/-- Matrix transformation `μ_{Ω^h} = sgn(det Dh) (Dh)ᵀ (μ_Ω ∘ h) (Dh)⁻ᵀ`. -/
theorem tmbMu_tmbPullback {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U V : Set ℝ²} {h : ℝ² → ℝ²} (hw : IsTangentMovingBaseOn x w U) (hV : IsOpen V)
    (hh : ContDiffOn ℝ ∞ h V) (hmaps : MapsTo h V U)
    (hdet : ∀ q ∈ V, (jacobianMat h q).det ≠ 0) {q : ℝ²} (hq : q ∈ V) :
    tmbMu (tmbPullback w h) q =
      (if 0 < (jacobianMat h q).det then (1 : ℝ) else -1) •
        ((jacobianMat h q)ᵀ * tmbMu w (h q) * ((jacobianMat h q)ᵀ)⁻¹) := by
  have hwp := tmbPullback_isTangentMovingBaseOn hw hV hh hmaps hdet
  have hli := hwp.linearIndependent hq
  let J := jacobianMat h q
  let K := Jᵀ
  let s : ℝ := if 0 < J.det then 1 else -1
  have hK : IsUnit K.det := by
    rw [Matrix.det_transpose]; exact (hdet q hq).isUnit
  have hdet_cont : ContinuousAt (fun r ↦ (jacobianMat h r).det) q := by
    have heq : (fun r ↦ (jacobianMat h r).det) =
        fun r ↦ jacobianMat h r 0 0 * jacobianMat h r 1 1 -
          jacobianMat h r 0 1 * jacobianMat h r 1 0 := by
      funext r; simp [Matrix.det_fin_two]
    rw [heq]
    have hhi := hh.contDiffAt (hV.mem_nhds hq)
    exact (((contDiffAt_jacobianMat_entry hhi 0 0).continuousAt.mul
      (contDiffAt_jacobianMat_entry hhi 1 1).continuousAt).sub
      ((contDiffAt_jacobianMat_entry hhi 0 1).continuousAt.mul
      (contDiffAt_jacobianMat_entry hhi 1 0).continuousAt))
  have hneq_ev : ∀ᶠ r in 𝓝 q, (jacobianMat h r).det ≠ 0 :=
    hdet_cont.eventually_ne (hdet q hq)
  have hs_ev : ∀ᶠ r in 𝓝 q,
      (if 0 < (jacobianMat h r).det then (1 : ℝ) else -1) = s := by
    rcases lt_or_gt_of_ne (hdet q hq) with hneg | hpos
    · filter_upwards [hdet_cont.eventually (gt_mem_nhds hneg)] with r hr
      simp [s, J, not_lt.mpr hr.le, not_lt.mpr hneg.le]
    · filter_upwards [hdet_cont.eventually (lt_mem_nhds hpos)] with r hr
      simp [s, J, hr, hpos]
  have hn_ev : tmbNormal (tmbPullback w h) =ᶠ[𝓝 q] fun r ↦ s • tmbNormal w (h r) := by
    filter_upwards [hneq_ev, hs_ev] with r hr1 hr2
    rw [tmbNormal_tmbPullback hr1, hr2]
  have hnd : DifferentiableAt ℝ (tmbNormal w) (h q) :=
    (hw.contDiffOn_tmbNormal.contDiffAt (hw.isOpen.mem_nhds (hmaps hq))).differentiableAt (by simp)
  have hhd : DifferentiableAt ℝ h q := (hh.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
  have hcol (i : Fin 2) :
      tmbMu (tmbPullback w h) q i 0 • tmbPullback w h q 0 +
        tmbMu (tmbPullback w h) q i 1 • tmbPullback w h q 1 =
      (s • (K * tmbMu w (h q) * K⁻¹)) i 0 • tmbPullback w h q 0 +
        (s • (K * tmbMu w (h q) * K⁻¹)) i 1 • tmbPullback w h q 1 := by
    rw [← hwp.paramTangent_tmbNormal_eq_sum_base hq i, ParametricSurface.paramTangent_def,
      hn_ev.fderiv_eq]
    have hcomp_d : DifferentiableAt ℝ (tmbNormal w ∘ h) q := hnd.comp q hhd
    have hcomp_smul : (fun r ↦ s • tmbNormal w (h r)) = s • (tmbNormal w ∘ h) := rfl
    rw [hcomp_smul, fderiv_const_smul hcomp_d s, smul_apply,
      ← ParametricSurface.paramTangent_def,
      paramTangent_comp_eq_sum hnd hhd i,
      hw.paramTangent_tmbNormal_eq_sum_base (hmaps hq) 0,
      hw.paramTangent_tmbNormal_eq_sum_base (hmaps hq) 1]
    let hM := tmbMu w (h q)
    have hKK : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul _ hK
    have h00 : K⁻¹ 0 0 * K 0 0 + K⁻¹ 0 1 * K 1 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hKK 0) 0
    have h01 : K⁻¹ 0 0 * K 0 1 + K⁻¹ 0 1 * K 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hKK 0) 1
    have h10 : K⁻¹ 1 0 * K 0 0 + K⁻¹ 1 1 * K 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hKK 1) 0
    have h11 : K⁻¹ 1 0 * K 0 1 + K⁻¹ 1 1 * K 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hKK 1) 1
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_two]
    have hc0 : (s * (((K i 0 * hM 0 0 + K i 1 * hM 1 0) * K⁻¹ 0 0 +
          (K i 0 * hM 0 1 + K i 1 * hM 1 1) * K⁻¹ 1 0))) * K 0 0 +
        (s * (((K i 0 * hM 0 0 + K i 1 * hM 1 0) * K⁻¹ 0 1 +
          (K i 0 * hM 0 1 + K i 1 * hM 1 1) * K⁻¹ 1 1))) * K 1 0 =
        s * (K i 0 * hM 0 0 + K i 1 * hM 1 0) := by
      calc
        _ = s * ((K i 0 * hM 0 0 + K i 1 * hM 1 0) *
              (K⁻¹ 0 0 * K 0 0 + K⁻¹ 0 1 * K 1 0) +
            (K i 0 * hM 0 1 + K i 1 * hM 1 1) *
              (K⁻¹ 1 0 * K 0 0 + K⁻¹ 1 1 * K 1 0)) := by ring
        _ = s * (K i 0 * hM 0 0 + K i 1 * hM 1 0) := by rw [h00, h10]; ring
    have hc1 : (s * (((K i 0 * hM 0 0 + K i 1 * hM 1 0) * K⁻¹ 0 0 +
          (K i 0 * hM 0 1 + K i 1 * hM 1 1) * K⁻¹ 1 0))) * K 0 1 +
        (s * (((K i 0 * hM 0 0 + K i 1 * hM 1 0) * K⁻¹ 0 1 +
          (K i 0 * hM 0 1 + K i 1 * hM 1 1) * K⁻¹ 1 1))) * K 1 1 =
        s * (K i 0 * hM 0 1 + K i 1 * hM 1 1) := by
      calc
        _ = s * ((K i 0 * hM 0 0 + K i 1 * hM 1 0) *
              (K⁻¹ 0 0 * K 0 1 + K⁻¹ 0 1 * K 1 1) +
            (K i 0 * hM 0 1 + K i 1 * hM 1 1) *
              (K⁻¹ 1 0 * K 0 1 + K⁻¹ 1 1 * K 1 1)) := by ring
        _ = s * (K i 0 * hM 0 1 + K i 1 * hM 1 1) := by rw [h01, h11]; ring
    rw [tmbPullback_eq_sum, tmbPullback_eq_sum]
    have hK00 : jacobianMat h q 0 0 = K 0 0 := rfl
    have hK01 : jacobianMat h q 0 1 = K 1 0 := rfl
    have hK10 : jacobianMat h q 1 0 = K 0 1 := rfl
    have hK11 : jacobianMat h q 1 1 = K 1 1 := rfl
    have hKi0 : jacobianMat h q 0 i = K i 0 := rfl
    have hKi1 : jacobianMat h q 1 i = K i 1 := rfl
    rw [hK00, hK01, hK10, hK11, hKi0, hKi1]
    dsimp only [K, J, hM]
    calc
      s • (K i 0 • (hM 0 0 • w (h q) 0 + hM 0 1 • w (h q) 1) +
          K i 1 • (hM 1 0 • w (h q) 0 + hM 1 1 • w (h q) 1))
        = (s * (K i 0 * hM 0 0 + K i 1 * hM 1 0)) • w (h q) 0 +
          (s * (K i 0 * hM 0 1 + K i 1 * hM 1 1)) • w (h q) 1 := by module
      _ = ((s * (((K i 0 * hM 0 0 + K i 1 * hM 1 0) * K⁻¹ 0 0 +
              (K i 0 * hM 0 1 + K i 1 * hM 1 1) * K⁻¹ 1 0))) * K 0 0 +
            (s * (((K i 0 * hM 0 0 + K i 1 * hM 1 0) * K⁻¹ 0 1 +
              (K i 0 * hM 0 1 + K i 1 * hM 1 1) * K⁻¹ 1 1))) * K 1 0) • w (h q) 0 +
          ((s * (((K i 0 * hM 0 0 + K i 1 * hM 1 0) * K⁻¹ 0 0 +
              (K i 0 * hM 0 1 + K i 1 * hM 1 1) * K⁻¹ 1 0))) * K 0 1 +
            (s * (((K i 0 * hM 0 0 + K i 1 * hM 1 0) * K⁻¹ 0 1 +
              (K i 0 * hM 0 1 + K i 1 * hM 1 1) * K⁻¹ 1 1))) * K 1 1) • w (h q) 1 := by
          rw [hc0, hc1]
      _ = (s * (((K i 0 * hM 0 0 + K i 1 * hM 1 0) * K⁻¹ 0 0 +
            (K i 0 * hM 0 1 + K i 1 * hM 1 1) * K⁻¹ 1 0))) •
            (K 0 0 • w (h q) 0 + K 0 1 • w (h q) 1) +
          (s * (((K i 0 * hM 0 0 + K i 1 * hM 1 0) * K⁻¹ 0 1 +
            (K i 0 * hM 0 1 + K i 1 * hM 1 1) * K⁻¹ 1 1))) •
            (K 1 0 • w (h q) 0 + K 1 1 • w (h q) 1) := by module
  ext i j
  have hdiff : (tmbMu (tmbPullback w h) q i 0 -
        (s • (K * tmbMu w (h q) * K⁻¹)) i 0) • tmbPullback w h q 0 +
      (tmbMu (tmbPullback w h) q i 1 -
        (s • (K * tmbMu w (h q) * K⁻¹)) i 1) • tmbPullback w h q 1 = 0 := by
    calc
      (tmbMu (tmbPullback w h) q i 0 -
            (s • (K * tmbMu w (h q) * K⁻¹)) i 0) • tmbPullback w h q 0 +
          (tmbMu (tmbPullback w h) q i 1 -
            (s • (K * tmbMu w (h q) * K⁻¹)) i 1) • tmbPullback w h q 1
        = (tmbMu (tmbPullback w h) q i 0 • tmbPullback w h q 0 +
            tmbMu (tmbPullback w h) q i 1 • tmbPullback w h q 1) -
          ((s • (K * tmbMu w (h q) * K⁻¹)) i 0 • tmbPullback w h q 0 +
            (s • (K * tmbMu w (h q) * K⁻¹)) i 1 • tmbPullback w h q 1) := by module
      _ = 0 := by rw [hcol i, sub_self]
  have hc := Fintype.linearIndependent_iff.mp hli
    ![tmbMu (tmbPullback w h) q i 0 - (s • (K * tmbMu w (h q) * K⁻¹)) i 0,
      tmbMu (tmbPullback w h) q i 1 - (s • (K * tmbMu w (h q) * K⁻¹)) i 1]
    (by simpa [Fin.sum_univ_two] using hdiff)
  fin_cases j
  · exact sub_eq_zero.mp (hc 0)
  · exact sub_eq_zero.mp (hc 1)

/-- **Proposition 3.3 (`\label{inv}`, relative Gaussian curvature invariance)**:
`K_{Ω^h} = K_Ω ∘ h` for any local diffeomorphism `h` (both orientation-preserving and
orientation-reversing). -/
theorem tmbRelCurv_tmbPullback {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U V : Set ℝ²} {h : ℝ² → ℝ²} (hw : IsTangentMovingBaseOn x w U) (hV : IsOpen V)
    (hh : ContDiffOn ℝ ∞ h V) (hmaps : MapsTo h V U)
    (hdet : ∀ q ∈ V, (jacobianMat h q).det ≠ 0) {q : ℝ²} (hq : q ∈ V) :
    tmbRelCurv (tmbPullback w h) q = tmbRelCurv w (h q) := by
  rw [tmbRelCurv_def, tmbMu_tmbPullback hw hV hh hmaps hdet hq,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Matrix.det_transpose,
    mul_right_comm (jacobianMat h q).det _ ((jacobianMat h q).det)⁻¹,
    mul_inv_cancel₀ (hdet q hq), one_mul, ← tmbRelCurv_def]
  split_ifs <;> ring

/-- **Proposition 3.3 (`\label{inv}`, relative mean curvature transformation)**:
`H_{Ω^h}(q) = sgn(det Dh(q)) H_Ω(h(q))` (equals `H_Ω(h(q))` when `0 < det Dh(q)`). -/
theorem tmbRelMeanCurv_tmbPullback {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U V : Set ℝ²} {h : ℝ² → ℝ²} (hw : IsTangentMovingBaseOn x w U) (hV : IsOpen V)
    (hh : ContDiffOn ℝ ∞ h V) (hmaps : MapsTo h V U)
    (hdet : ∀ q ∈ V, (jacobianMat h q).det ≠ 0) {q : ℝ²} (hq : q ∈ V) :
    tmbRelMeanCurv (x ∘ h) (tmbPullback w h) q =
      (if 0 < (jacobianMat h q).det then (1 : ℝ) else -1) * tmbRelMeanCurv x w (h q) := by
  let K := (jacobianMat h q)ᵀ
  let s : ℝ := if 0 < (jacobianMat h q).det then 1 else -1
  have hK : IsUnit K.det := by
    rw [Matrix.det_transpose]; exact (hdet q hq).isUnit
  have hadj : (K * tmbLambda x w (h q) * K⁻¹).adjugate =
      K * (tmbLambda x w (h q)).adjugate * K⁻¹ := by
    have hKadj : K.adjugate = K.det • K⁻¹ := by
      have h1 : K * K.adjugate = K.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := Matrix.mul_adjugate K
      calc
        K.adjugate = (K⁻¹ * K) * K.adjugate := by rw [Matrix.nonsing_inv_mul _ hK, Matrix.one_mul]
        _ = K⁻¹ * (K * K.adjugate) := by rw [Matrix.mul_assoc]
        _ = K⁻¹ * (K.det • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by rw [h1]
        _ = K.det • K⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
    have hKinv_adj : K⁻¹.adjugate = (K.det)⁻¹ • K := by
      have h2 : K⁻¹ * K⁻¹.adjugate = K⁻¹.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
        Matrix.mul_adjugate K⁻¹
      calc
        K⁻¹.adjugate = (K * K⁻¹) * K⁻¹.adjugate := by
            rw [Matrix.mul_nonsing_inv _ hK, Matrix.one_mul]
        _ = K * (K⁻¹ * K⁻¹.adjugate) := by rw [Matrix.mul_assoc]
        _ = K * (K⁻¹.det • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by rw [h2]
        _ = (K.det)⁻¹ • K := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    calc
      (K * tmbLambda x w (h q) * K⁻¹).adjugate
        = K⁻¹.adjugate * (K * tmbLambda x w (h q)).adjugate :=
          Matrix.adjugate_mul_distrib (K * tmbLambda x w (h q)) K⁻¹
      _ = K⁻¹.adjugate * ((tmbLambda x w (h q)).adjugate * K.adjugate) := by
          rw [Matrix.adjugate_mul_distrib K (tmbLambda x w (h q))]
      _ = ((K.det)⁻¹ • K) * ((tmbLambda x w (h q)).adjugate * (K.det • K⁻¹)) := by
          rw [hKadj, hKinv_adj]
      _ = ((K.det)⁻¹ * K.det) • (K * (tmbLambda x w (h q)).adjugate * K⁻¹) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
      _ = K * (tmbLambda x w (h q)).adjugate * K⁻¹ := by
          rw [inv_mul_cancel₀ (hK.ne_zero), one_smul]
  rw [tmbRelMeanCurv_def, tmbRelMeanCurv_def, tmbWeingarten_def, tmbWeingarten_def,
    tmbMu_tmbPullback hw hV hh hmaps hdet hq, tmbLambda_tmbPullback hw hV hh hmaps hdet hq,
    hadj]
  have hconj : (s • (K * tmbMu w (h q) * K⁻¹)) * (K * (tmbLambda x w (h q)).adjugate * K⁻¹) =
      s • (K * (tmbMu w (h q) * (tmbLambda x w (h q)).adjugate) * K⁻¹) := by
    rw [Matrix.smul_mul]
    congr 1
    calc
      (K * tmbMu w (h q) * K⁻¹) * (K * (tmbLambda x w (h q)).adjugate * K⁻¹)
        = K * (tmbMu w (h q) * ((K⁻¹ * K) * ((tmbLambda x w (h q)).adjugate * K⁻¹))) := by
          simp only [Matrix.mul_assoc]
      _ = K * (tmbMu w (h q) * (tmbLambda x w (h q)).adjugate) * K⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hK, Matrix.one_mul, ← Matrix.mul_assoc,
            ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [hconj, Matrix.trace_smul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hK, Matrix.one_mul, smul_eq_mul]
  ring

/-- **Proposition 3.3 (`\label{inv}`, orientation-preserving principal curvature invariance)**:
when `0 < det(Dh(q))`, `k_{1Ω^h}(q) = k_{1Ω}(h(q))` and `k_{2Ω^h}(q) = k_{2Ω}(h(q))`. -/
theorem tmbRelPrincipalCurv_tmbPullback_of_det_pos {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U V : Set ℝ²} {h : ℝ² → ℝ²} (hw : IsTangentMovingBaseOn x w U) (hV : IsOpen V)
    (hh : ContDiffOn ℝ ∞ h V) (hmaps : MapsTo h V U)
    (hdet : ∀ q ∈ V, (jacobianMat h q).det ≠ 0) {q : ℝ²} (hq : q ∈ V)
    (hpos : 0 < (jacobianMat h q).det) :
    tmbRelPrincipalCurv1 (x ∘ h) (tmbPullback w h) q = tmbRelPrincipalCurv1 x w (h q) ∧
      tmbRelPrincipalCurv2 (x ∘ h) (tmbPullback w h) q = tmbRelPrincipalCurv2 x w (h q) := by
  have hlam := tmbDensity_tmbPullback hw hV hh hmaps hdet hq
  have hK := tmbRelCurv_tmbPullback hw hV hh hmaps hdet hq
  have hH := tmbRelMeanCurv_tmbPullback hw hV hh hmaps hdet hq
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn, one_mul] at hH
  simp only [tmbRelPrincipalCurv1_def, tmbRelPrincipalCurv2_def, hlam, hK, hH, and_self]

/-! ### 2. Lemma 3.1 (`\label{lem1}`) and Lemma 3.2 (`\label{lem2}`): Parallel Surfaces -/

/-- The parallel surface `y_l = x + l n` associated to a tangent moving base `w` with unit normal
`n = tmbNormal w`. -/
def parallelSurface (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (l : ℝ) (q : ℝ²) : ℝ³ :=
  x q + l • tmbNormal w q

/-- Derivative expansion `∂_i (x + l n)(q) = ∑_j (Λ_Ω + l μ_Ω)(i, j) w_j(q)`. -/
theorem paramTangent_parallelSurface {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (l : ℝ) {q : ℝ²} (hq : q ∈ U) (i : Fin 2) :
    ParametricSurface.paramTangent (parallelSurface x w l) q i =
      (tmbLambda x w q i 0 + l * tmbMu w q i 0) • w q 0 +
      (tmbLambda x w q i 1 + l * tmbMu w q i 1) • w q 1 := by
  have hxd := (hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds hq)).differentiableAt (by simp)
  have hnd :=
    (hw.contDiffOn_tmbNormal.contDiffAt (hw.isOpen.mem_nhds hq)).differentiableAt (by simp)
  have heq : parallelSurface x w l = x + l • tmbNormal w := rfl
  rw [ParametricSurface.paramTangent_def, heq,
    fderiv_add hxd (hnd.const_smul l),
    fderiv_const_smul hnd l, add_apply, smul_apply,
    ← ParametricSurface.paramTangent_def, ← ParametricSurface.paramTangent_def,
    hw.paramTangent_eq_sum_base hq i, hw.paramTangent_tmbNormal_eq_sum_base hq i]
  module

/-- Pointwise immersion criterion for `y_l = x + l n`: `Dy_l(q)` is injective iff
`det(Λ_Ω + l μ_Ω)(q) = λ_Ω(q) - 2 l H_Ω(q) + l² K_Ω(q) ≠ 0`. -/
theorem injective_fderiv_parallelSurface_iff {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (l : ℝ) {q : ℝ²} (hq : q ∈ U) :
    Injective (fderiv ℝ (parallelSurface x w l) q) ↔
      tmbDensity x w q - 2 * l * tmbRelMeanCurv x w q + l ^ 2 * tmbRelCurv w q ≠ 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := tmbLambda x w q + l • tmbMu w q
  have hdet_eq : M.det =
      tmbDensity x w q - 2 * l * tmbRelMeanCurv x w q + l ^ 2 * tmbRelCurv w q := by
    rw [← Matrix.det_transpose, Matrix.transpose_add, Matrix.transpose_smul]
    exact det_add_smul_tmbMu x w q l
  have hfv (v : ℝ²) : fderiv ℝ (parallelSurface x w l) q v =
      (Mᵀ *ᵥ ofLp v) 0 • w q 0 + (Mᵀ *ᵥ ofLp v) 1 • w q 1 := by
    rw [ParametricSurface.fderiv_apply_fin_two, paramTangent_parallelSurface hw l hq 0,
      paramTangent_parallelSurface hw l hq 1]
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    module
  rw [← hdet_eq, injective_iff_map_eq_zero]
  refine ⟨fun hinj hd0 ↦ ?_, fun hdet v hv ↦ ?_⟩
  · have hMT : Mᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨v0, hv0_ne, hv0_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMT
    have hv0' : toLp 2 v0 ≠ 0 := fun hz ↦ hv0_ne (funext fun i ↦ congrArg (fun z : ℝ² ↦ z i) hz)
    exact hv0' (hinj (toLp 2 v0) (by rw [hfv]; simp [congrFun hv0_mul 0, congrFun hv0_mul 1]))
  · rw [hfv] at hv
    have hc := Fintype.linearIndependent_iff.mp (hw.linearIndependent hq)
      (Mᵀ *ᵥ ofLp v) (by simpa [Fin.sum_univ_two] using hv)
    have hMT : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hmul : Mᵀ *ᵥ ofLp v = 0 := funext hc
    have hv0 := Matrix.eq_zero_of_mulVec_eq_zero hMT hmul
    ext i; exact congrFun hv0 i

/-- Swapping the two columns of a tangent moving base yields a tangent moving base with opposite
unit normal, negated `λ_Ω` and `K_Ω`, and invariant `H_Ω`. -/
def swapTmb (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : Fin 2 → ℝ³ :=
  ![w q 1, w q 0]

theorem swapTmb_isTangentMovingBaseOn {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) :
    IsTangentMovingBaseOn x (swapTmb w) U := by
  have hpi : ContDiffOn ℝ ∞ (swapTmb w) U := by
    rw [contDiffOn_pi]
    intro i q hq
    fin_cases i
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ³) 1).contDiff.contDiffAt
        |>.comp q (hw.contDiffOn_base.contDiffAt (hw.isOpen.mem_nhds hq))).contDiffWithinAt
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ³) 0).contDiff.contDiffAt
        |>.comp q (hw.contDiffOn_base.contDiffAt (hw.isOpen.mem_nhds hq))).contDiffWithinAt
  refine ⟨hw.isOpen, hw.contDiffOn_surface, hpi, fun q hq ↦ ?_⟩
  have hli : LinearIndependent ℝ (swapTmb w q) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc' := Fintype.linearIndependent_iff.mp (hw.linearIndependent hq) ![c 1, c 0] (by
      simpa [swapTmb, Fin.sum_univ_two, add_comm] using hc)
    intro i; fin_cases i <;> [exact hc' 1; exact hc' 0]
  have hrange : Set.range (swapTmb w q) = Set.range (w q) := by
    ext v; simp only [Set.mem_range, swapTmb]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · fin_cases i <;> [exact ⟨1, hi⟩; exact ⟨0, hi⟩]
    · fin_cases i <;> [exact ⟨1, hi⟩; exact ⟨0, hi⟩]
  rw [hrange]
  exact ⟨hli, (hw.2.2.2 q hq).2.1, (hw.2.2.2 q hq).2.2⟩

theorem tmbNormal_swapTmb (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) :
    tmbNormal (swapTmb w) q = -tmbNormal w q := by
  have hcr : tmbCross (swapTmb w) q = -tmbCross w q := by
    rw [tmbCross_def, tmbCross_def, swapTmb, cross3_def, cross3_def]
    ext k; fin_cases k <;> simp [cross_apply] <;> ring
  rw [tmbNormal_def, hcr, norm_neg, smul_neg, tmbNormal_def]

theorem swapTmb_curvatures {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    tmbDensity x (swapTmb w) q = -tmbDensity x w q ∧
      tmbRelCurv (swapTmb w) q = -tmbRelCurv w q ∧
      tmbRelMeanCurv x (swapTmb w) q = tmbRelMeanCurv x w q := by
  have hws := swapTmb_isTangentMovingBaseOn hw
  have hli := hws.linearIndependent hq
  have hLs (i : Fin 2) :
      tmbLambda x (swapTmb w) q i 0 = tmbLambda x w q i 1 ∧
      tmbLambda x (swapTmb w) q i 1 = tmbLambda x w q i 0 := by
    have hcol : tmbLambda x (swapTmb w) q i 0 • swapTmb w q 0 +
          tmbLambda x (swapTmb w) q i 1 • swapTmb w q 1 =
        tmbLambda x w q i 1 • swapTmb w q 0 +
          tmbLambda x w q i 0 • swapTmb w q 1 := by
      rw [← hws.paramTangent_eq_sum_base hq i, hw.paramTangent_eq_sum_base hq i]
      simp only [swapTmb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      module
    have hdiff : (tmbLambda x (swapTmb w) q i 0 - tmbLambda x w q i 1) • swapTmb w q 0 +
        (tmbLambda x (swapTmb w) q i 1 - tmbLambda x w q i 0) • swapTmb w q 1 = 0 := by
      calc
        (tmbLambda x (swapTmb w) q i 0 - tmbLambda x w q i 1) • swapTmb w q 0 +
            (tmbLambda x (swapTmb w) q i 1 - tmbLambda x w q i 0) • swapTmb w q 1
          = (tmbLambda x (swapTmb w) q i 0 • swapTmb w q 0 +
              tmbLambda x (swapTmb w) q i 1 • swapTmb w q 1) -
            (tmbLambda x w q i 1 • swapTmb w q 0 +
              tmbLambda x w q i 0 • swapTmb w q 1) := by module
        _ = 0 := by rw [hcol, sub_self]
    have hc := Fintype.linearIndependent_iff.mp hli
      ![tmbLambda x (swapTmb w) q i 0 - tmbLambda x w q i 1,
        tmbLambda x (swapTmb w) q i 1 - tmbLambda x w q i 0]
      (by simpa [Fin.sum_univ_two] using hdiff)
    exact ⟨sub_eq_zero.mp (hc 0), sub_eq_zero.mp (hc 1)⟩
  have hMs (i : Fin 2) :
      tmbMu (swapTmb w) q i 0 = -tmbMu w q i 1 ∧
      tmbMu (swapTmb w) q i 1 = -tmbMu w q i 0 := by
    have hn_eq : tmbNormal (swapTmb w) = (-1 : ℝ) • tmbNormal w := by
      funext r; rw [Pi.smul_apply, tmbNormal_swapTmb, neg_one_smul]
    have hnd : DifferentiableAt ℝ (tmbNormal w) q :=
      (hw.contDiffOn_tmbNormal.contDiffAt (hw.isOpen.mem_nhds hq)).differentiableAt (by simp)
    have hcol : tmbMu (swapTmb w) q i 0 • swapTmb w q 0 +
          tmbMu (swapTmb w) q i 1 • swapTmb w q 1 =
        (-tmbMu w q i 1) • swapTmb w q 0 +
          (-tmbMu w q i 0) • swapTmb w q 1 := by
      rw [← hws.paramTangent_tmbNormal_eq_sum_base hq i, ParametricSurface.paramTangent_def,
        hn_eq, fderiv_const_smul hnd (-1), smul_apply,
        ← ParametricSurface.paramTangent_def, hw.paramTangent_tmbNormal_eq_sum_base hq i]
      simp only [swapTmb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      module
    have hdiff : (tmbMu (swapTmb w) q i 0 - (-tmbMu w q i 1)) • swapTmb w q 0 +
        (tmbMu (swapTmb w) q i 1 - (-tmbMu w q i 0)) • swapTmb w q 1 = 0 := by
      calc
        (tmbMu (swapTmb w) q i 0 - (-tmbMu w q i 1)) • swapTmb w q 0 +
            (tmbMu (swapTmb w) q i 1 - (-tmbMu w q i 0)) • swapTmb w q 1
          = (tmbMu (swapTmb w) q i 0 • swapTmb w q 0 +
              tmbMu (swapTmb w) q i 1 • swapTmb w q 1) -
            ((-tmbMu w q i 1) • swapTmb w q 0 +
              (-tmbMu w q i 0) • swapTmb w q 1) := by module
        _ = 0 := by rw [hcol, sub_self]
    have hc := Fintype.linearIndependent_iff.mp hli
      ![tmbMu (swapTmb w) q i 0 - (-tmbMu w q i 1),
        tmbMu (swapTmb w) q i 1 - (-tmbMu w q i 0)]
      (by simpa [Fin.sum_univ_two] using hdiff)
    exact ⟨sub_eq_zero.mp (hc 0), sub_eq_zero.mp (hc 1)⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [tmbDensity_def, Matrix.det_fin_two, (hLs 0).1, (hLs 0).2, (hLs 1).1, (hLs 1).2]
    ring
  · simp only [tmbRelCurv_def, Matrix.det_fin_two, (hMs 0).1, (hMs 0).2, (hMs 1).1, (hMs 1).2]
    ring
  · simp only [tmbRelMeanCurv_def, tmbWeingarten_def, Matrix.trace_fin_two, Matrix.mul_apply,
      Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
      (hLs 0).1, (hLs 0).2, (hLs 1).1, (hLs 1).2, (hMs 0).1, (hMs 0).2, (hMs 1).1, (hMs 1).2]
    ring

/-- Any `C^∞` map `f : ℝ² → ℝ³` whose derivative at `p ∈ U` is injective restricts to a
topological embedding on an open neighborhood `W ⊆ U` of `p`. -/
private lemma exists_nhds_isEmbedding_of_injective_fderiv {f : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hinj : Injective (fderiv ℝ f p)) :
    ∃ W ⊆ U, IsOpen W ∧ p ∈ W ∧ Topology.IsEmbedding (W.domRestrict f) := by
  let L : ℝ² →L[ℝ] ℝ³ := fderiv ℝ f p
  let π : ℝ³ →L[ℝ] ℝ² := ContinuousLinearMap.adjoint L
  have hcomp_inj : Injective (π.comp L) := by
    intro u v huv
    have hsub : π (L (u - v)) = 0 := by
      change (π.comp L) (u - v) = 0
      rw [map_sub, huv, sub_self]
    have hinner : inner ℝ (L (u - v)) (L (u - v)) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hsub, inner_zero_right]
    exact sub_eq_zero.mp (hinj (by rw [inner_self_eq_zero.mp hinner, map_zero]))
  let eL : ℝ² ≃L[ℝ] ℝ² :=
    (LinearEquiv.ofInjectiveEndo (π.comp L).toLinearMap hcomp_inj).toContinuousLinearEquiv
  have heL_coe : (eL : ℝ² →L[ℝ] ℝ²) = π.comp L := by
    ext v; rfl
  have hf_at : ContDiffAt ℝ ∞ f p := hf.contDiffAt (hU.mem_nhds hp)
  have hf_strict : HasStrictFDerivAt f L p :=
    hf_at.hasStrictFDerivAt (hf_at.differentiableAt (by simp)).hasFDerivAt (by simp)
  have hπf_strict : HasStrictFDerivAt (π ∘ f) (eL : ℝ² →L[ℝ] ℝ²) p := by
    rw [heL_coe]
    exact (π.hasStrictFDerivAt (x := f p)).comp p hf_strict
  let φ := hπf_strict.toOpenPartialHomeomorph (π ∘ f)
  let W : Set ℝ² := U ∩ φ.source
  have hW_sub : W ⊆ U := inter_subset_left
  have hW_open : IsOpen W := hU.inter φ.open_source
  have hpW : p ∈ W := ⟨hp, hπf_strict.mem_toOpenPartialHomeomorph_source⟩
  have hφ_emb : Topology.IsEmbedding (W.domRestrict (π ∘ f)) := by
    have h1 : Topology.IsEmbedding (Subtype.val : φ.target → ℝ²) := Topology.IsEmbedding.subtypeVal
    have h2 : Topology.IsEmbedding φ.toHomeomorphSourceTarget :=
      φ.toHomeomorphSourceTarget.isEmbedding
    have h3 : Topology.IsEmbedding (Set.inclusion (inter_subset_right : W ⊆ φ.source)) :=
      Topology.IsEmbedding.inclusion inter_subset_right
    have hcomp := (h1.comp h2).comp h3
    convert hcomp using 1
    funext ⟨q, hq⟩
    change (π ∘ f) q = φ q
    rw [hπf_strict.toOpenPartialHomeomorph_coe]
  have hf_cont : Continuous (W.domRestrict f) :=
    continuousOn_iff_continuous_domRestrict.mp (hf.continuousOn.mono hW_sub)
  refine ⟨W, hW_sub, hW_open, hpW, ?_⟩
  exact Topology.IsEmbedding.of_comp hf_cont π.continuous hφ_emb

/-- **Lemma 3.1 (`\label{lem1}`)**: near any singular point `p ∈ U ∩ Σ(x)` of a wavefront, after
possibly swapping the two columns of `w` (`w' = w` or `swapTmb w` when `H_Ω(p) = 0`), there exist
an open neighborhood `V ⊆ U` of `p` and `l ≠ 0` such that `y_l = x + l n` restricts to a
topological embedding (`Topology.IsEmbedding`) and immersion on `V`, `D y_l` is a tangent moving
base of `x` on `V` inducing the same normal `tmbNormal w'`, and `Λ_{D y_l} = I - l μ_{D y_l}` with
`μ_{D y_l} = α_lᵀ`. The paper's claim `l ∈ ℝ⁺` does not hold in general (see `ErrataLemma36.lean`
and `README.md`); `l ≠ 0` with `Topology.IsEmbedding` is the sharp amended statement. -/
theorem exists_parallelSurface_tmb {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    {p : ℝ²} (hpu : p ∈ U) (hps : p ∈ singularSet x) :
    ∃ (V : Set ℝ²) (l : ℝ) (w' : ℝ² → (Fin 2 → ℝ³)),
      IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ l ≠ 0 ∧
      IsTangentMovingBaseOn x w' U ∧
      Topology.IsEmbedding (V.domRestrict (parallelSurface x w' l)) ∧
      (∀ q ∈ V, Injective (fderiv ℝ (parallelSurface x w' l) q)) ∧
      (∀ q ∈ V, ParametricSurface.normalCross (parallelSurface x w' l) q ≠ 0) ∧
      IsTangentMovingBaseOn x
        (fun q i ↦ ParametricSurface.paramTangent (parallelSurface x w' l) q i) V ∧
      (∀ q ∈ V,
        tmbNormal (fun r i ↦ ParametricSurface.paramTangent (parallelSurface x w' l) r i) q =
          tmbNormal w' q) ∧
      (∀ q ∈ V,
        tmbLambda x (fun r i ↦ ParametricSurface.paramTangent (parallelSurface x w' l) r i) q =
          1 - l • tmbMu
            (fun r i ↦ ParametricSurface.paramTangent (parallelSurface x w' l) r i) q) := by
  have hlam0 : tmbDensity x w p = 0 :=
    not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hpu).not.mp
      (fun h ↦ h.2 hps))
  have hrel := (isFrontOn_iff_relCurvs_ne_zero hw).mp hf p ⟨hpu, hps⟩
  have hor : tmbRelCurv w p ≠ 0 ∨ tmbRelMeanCurv x w p ≠ 0 := hrel
  have hsmall_l : ∀ (w₀ : ℝ² → (Fin 2 → ℝ³)),
      tmbDensity x w₀ p = 0 → tmbRelMeanCurv x w₀ p < 0 →
      ∃ l : ℝ, 0 < l ∧
        0 < tmbDensity x w₀ p - 2 * l * tmbRelMeanCurv x w₀ p + l ^ 2 * tmbRelCurv w₀ p := by
    intro w₀ hlam_w₀ hHneg
    let l : ℝ := min 1 (-tmbRelMeanCurv x w₀ p / (|tmbRelCurv w₀ p| + 1))
    have hl_pos : 0 < l := lt_min zero_lt_one (div_pos (neg_pos.mpr hHneg) (by positivity))
    have hl1 : l ≤ 1 := min_le_left _ _
    have hl2 : l ≤ -tmbRelMeanCurv x w₀ p / (|tmbRelCurv w₀ p| + 1) := min_le_right _ _
    have hK_bound : l * |tmbRelCurv w₀ p| < -tmbRelMeanCurv x w₀ p := by
      have hden : 0 < |tmbRelCurv w₀ p| + 1 := by positivity
      have hm := (le_div_iff₀ hden).mp hl2
      have hK_nn : 0 ≤ |tmbRelCurv w₀ p| := abs_nonneg _
      nlinarith
    have hK_le : -|tmbRelCurv w₀ p| ≤ tmbRelCurv w₀ p := neg_abs_le _
    refine ⟨l, hl_pos, ?_⟩
    rw [hlam_w₀, zero_sub]
    have hsq_bound : l ^ 2 * tmbRelCurv w₀ p ≥ -(l * (l * |tmbRelCurv w₀ p|)) := by
      have h1 : l * tmbRelCurv w₀ p ≥ l * (-|tmbRelCurv w₀ p|) :=
        mul_le_mul_of_nonneg_left hK_le hl_pos.le
      have h2 : l * (l * tmbRelCurv w₀ p) ≥ l * (l * (-|tmbRelCurv w₀ p|)) :=
        mul_le_mul_of_nonneg_left h1 hl_pos.le
      calc
        l ^ 2 * tmbRelCurv w₀ p = l * (l * tmbRelCurv w₀ p) := by ring
        _ ≥ l * (l * (-|tmbRelCurv w₀ p|)) := h2
        _ = -(l * (l * |tmbRelCurv w₀ p|)) := by ring
    nlinarith
  have hstep : ∃ (l : ℝ) (w' : ℝ² → (Fin 2 → ℝ³)),
      l ≠ 0 ∧ IsTangentMovingBaseOn x w' U ∧
      0 < tmbDensity x w' p - 2 * l * tmbRelMeanCurv x w' p + l ^ 2 * tmbRelCurv w' p := by
    by_cases hH : tmbRelMeanCurv x w p = 0
    · have hK : tmbRelCurv w p ≠ 0 := hor.resolve_right (not_not.mpr hH)
      rcases lt_or_gt_of_ne hK with hKneg | hKpos
      · refine ⟨1, swapTmb w, one_ne_zero, swapTmb_isTangentMovingBaseOn hw, ?_⟩
        obtain ⟨hlam', hK', hH'⟩ := swapTmb_curvatures hw hpu
        rw [hlam', hK', hH', hlam0, hH]
        linarith
      · refine ⟨1, w, one_ne_zero, hw, ?_⟩
        rw [hlam0, hH]
        linarith
    · rcases lt_or_gt_of_ne hH with hHneg | hHpos
      · obtain ⟨l, hl, hpos⟩ := hsmall_l w hlam0 hHneg
        exact ⟨l, w, hl.ne', hw, hpos⟩
      · let l : ℝ := min 1 (tmbRelMeanCurv x w p / (|tmbRelCurv w p| + 1))
        have hl_pos : 0 < l := lt_min zero_lt_one (div_pos hHpos (by positivity))
        have hl1 : l ≤ 1 := min_le_left _ _
        have hl2 : l ≤ tmbRelMeanCurv x w p / (|tmbRelCurv w p| + 1) := min_le_right _ _
        have hK_bound : l * |tmbRelCurv w p| < tmbRelMeanCurv x w p := by
          have hden : 0 < |tmbRelCurv w p| + 1 := by positivity
          have hm := (le_div_iff₀ hden).mp hl2
          have hK_nn : 0 ≤ |tmbRelCurv w p| := abs_nonneg _
          nlinarith
        have hK_le : -|tmbRelCurv w p| ≤ tmbRelCurv w p := neg_abs_le _
        refine ⟨-l, w, neg_ne_zero.mpr hl_pos.ne', hw, ?_⟩
        rw [hlam0]
        have hsq_bound : (-l) ^ 2 * tmbRelCurv w p ≥ -(l * (l * |tmbRelCurv w p|)) := by
          have h1 : l * tmbRelCurv w p ≥ l * (-|tmbRelCurv w p|) :=
            mul_le_mul_of_nonneg_left hK_le hl_pos.le
          have h2 : l * (l * tmbRelCurv w p) ≥ l * (l * (-|tmbRelCurv w p|)) :=
            mul_le_mul_of_nonneg_left h1 hl_pos.le
          calc
            (-l) ^ 2 * tmbRelCurv w p = l * (l * tmbRelCurv w p) := by ring
            _ ≥ l * (l * (-|tmbRelCurv w p|)) := h2
            _ = -(l * (l * |tmbRelCurv w p|)) := by ring
        nlinarith
  obtain ⟨l, w', hl0, hw', hDp⟩ := hstep
  let D : ℝ² → ℝ := fun q ↦
    tmbDensity x w' q - 2 * l * tmbRelMeanCurv x w' q + l ^ 2 * tmbRelCurv w' q
  have hD_cont : ContinuousOn D U :=
    ((hw'.contDiffOn_tmbDensity.sub (contDiffOn_const.mul hw'.contDiffOn_tmbRelMeanCurv)).add
      (contDiffOn_const.mul hw'.contDiffOn_tmbRelCurv)).continuousOn
  have hV_open_sub : IsOpen {q ∈ U | 0 < D q} :=
    hD_cont.isOpen_inter_preimage hw'.isOpen isOpen_Ioi
  let V : Set ℝ² := {q ∈ U | 0 < D q}
  have hpV : p ∈ V := ⟨hpu, hDp⟩
  have hVU : V ⊆ U := fun _ hq ↦ hq.1
  let yl : ℝ² → ℝ³ := parallelSurface x w' l
  let wl : ℝ² → (Fin 2 → ℝ³) := fun q i ↦ ParametricSurface.paramTangent yl q i
  have hyl_cd : ContDiffOn ℝ ∞ yl U :=
    hw'.contDiffOn_surface.add (hw'.contDiffOn_tmbNormal.const_smul l)
  have hM_det (q : ℝ²) :
      (tmbLambda x w' q + l • tmbMu w' q).det = D q := by
    rw [← Matrix.det_transpose, Matrix.transpose_add, Matrix.transpose_smul]
    exact det_add_smul_tmbMu x w' q l
  have hwl_tmb : IsTangentMovingBaseOn x wl V := by
    refine ⟨hV_open_sub, hw'.contDiffOn_surface.mono hVU, ?_, fun q hq ↦ ?_⟩
    · rw [contDiffOn_pi]
      intro i q hq
      exact (((hyl_cd.contDiffAt (hw'.isOpen.mem_nhds hq.1)).fderiv_right
        (by simp)).clm_apply contDiffAt_const).contDiffWithinAt
    · let M := tmbLambda x w' q + l • tmbMu w' q
      have hM : IsUnit M.det := by rw [hM_det q]; exact hq.2.ne'.isUnit
      have hli : LinearIndependent ℝ (wl q) := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hc' : c 0 • wl q 0 + c 1 • wl q 1 = 0 := by simpa [Fin.sum_univ_two] using hc
        dsimp only [wl, yl] at hc'
        simp only [paramTangent_parallelSurface hw' l hq.1] at hc'
        have hcomb : (M 0 0 * c 0 + M 1 0 * c 1) • w' q 0 +
            (M 0 1 * c 0 + M 1 1 * c 1) • w' q 1 = 0 := by
          calc
            (M 0 0 * c 0 + M 1 0 * c 1) • w' q 0 +
                (M 0 1 * c 0 + M 1 1 * c 1) • w' q 1
              = c 0 • (M 0 0 • w' q 0 + M 0 1 • w' q 1) +
                c 1 • (M 1 0 • w' q 0 + M 1 1 • w' q 1) := by module
            _ = 0 := hc'
        have hcoeffs := Fintype.linearIndependent_iff.mp (hw'.linearIndependent hq.1)
          ![M 0 0 * c 0 + M 1 0 * c 1, M 0 1 * c 0 + M 1 1 * c 1]
          (by simpa [Fin.sum_univ_two] using hcomb)
        have hMT : Mᵀ.det ≠ 0 := by rw [Matrix.det_transpose, hM_det q]; exact hq.2.ne'
        have hmul : Mᵀ *ᵥ c = 0 := by
          ext k; fin_cases k
          · simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two] using
              hcoeffs 0
          · simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two] using
              hcoeffs 1
        have hc0 := Matrix.eq_zero_of_mulVec_eq_zero hMT hmul
        intro i; exact congrFun hc0 i
      have hspan_sub :
          Submodule.span ℝ (Set.range (w' q)) ≤ Submodule.span ℝ (Set.range (wl q)) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have hMT : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
        let b : Fin 2 → ℝ := Mᵀ⁻¹ *ᵥ ![if j = 0 then 1 else 0, if j = 1 then 1 else 0]
        have hMb : Mᵀ *ᵥ b = ![if j = 0 then 1 else 0, if j = 1 then 1 else 0] := by
          simp only [b, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMT, Matrix.one_mulVec]
        have hb0 : M 0 0 * b 0 + M 1 0 * b 1 = if j = 0 then 1 else 0 := by
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two] using
            congrFun hMb 0
        have hb1 : M 0 1 * b 0 + M 1 1 * b 1 = if j = 1 then 1 else 0 := by
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two] using
            congrFun hMb 1
        rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
        refine ⟨b, ?_⟩
        dsimp only [wl, yl]
        rw [Fin.sum_univ_two]
        simp only [paramTangent_parallelSurface hw' l hq.1]
        calc
          b 0 • (M 0 0 • w' q 0 + M 0 1 • w' q 1) +
              b 1 • (M 1 0 • w' q 0 + M 1 1 • w' q 1)
            = (M 0 0 * b 0 + M 1 0 * b 1) • w' q 0 +
              (M 0 1 * b 0 + M 1 1 * b 1) • w' q 1 := by module
          _ = (if j = 0 then (1 : ℝ) else 0) • w' q 0 +
              (if j = 1 then (1 : ℝ) else 0) • w' q 1 := by rw [hb0, hb1]
          _ = w' q j := by fin_cases j <;> simp
      exact ⟨hli, hspan_sub (hw'.2.2.2 q hq.1).2.1, hspan_sub (hw'.2.2.2 q hq.1).2.2⟩
  have hnorm_eq (q : ℝ²) (hq : q ∈ V) : tmbNormal wl q = tmbNormal w' q := by
    let M := tmbLambda x w' q + l • tmbMu w' q
    have hcr : tmbCross wl q = M.det • tmbCross w' q := by
      rw [tmbCross_def, tmbCross_def, cross3_def, Matrix.det_fin_two]
      dsimp only [wl, yl]
      simp only [paramTangent_parallelSurface hw' l hq.1, M, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      ext k; fin_cases k <;> simp [cross_apply] <;> ring
    have hMpos : 0 < M.det := by rw [hM_det q]; exact hq.2
    rw [tmbNormal_def, hcr, norm_smul, Real.norm_eq_abs, abs_of_pos hMpos, tmbNormal_def,
      mul_inv, smul_smul, mul_assoc, mul_comm ‖tmbCross w' q‖⁻¹, ← mul_assoc,
      inv_mul_cancel₀ hMpos.ne', one_mul]
  have hinj (q : ℝ²) (hq : q ∈ V) : Injective (fderiv ℝ yl q) :=
    (injective_fderiv_parallelSurface_iff hw' l hq.1).mpr hq.2.ne'
  have hnc (q : ℝ²) (hq : q ∈ V) : ParametricSurface.normalCross yl q ≠ 0 :=
    (ParametricSurface.injective_fderiv_iff_normalCross_ne_zero yl q).mp (hinj q hq)
  have hlam_eq (q : ℝ²) (hq : q ∈ V) :
      tmbLambda x wl q = 1 - l • tmbMu wl q := by
    have hn_ev : tmbNormal wl =ᶠ[𝓝 q] tmbNormal w' :=
      Filter.eventually_of_mem (hV_open_sub.mem_nhds hq) hnorm_eq
    have hcol (i : Fin 2) :
        tmbLambda x wl q i 0 • wl q 0 + tmbLambda x wl q i 1 • wl q 1 =
        (1 - l • tmbMu wl q) i 0 • wl q 0 + (1 - l • tmbMu wl q) i 1 • wl q 1 := by
      rw [← hwl_tmb.paramTangent_eq_sum_base hq i]
      have hwi : wl q i = (1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 • wl q 0 +
          (1 : Matrix (Fin 2) (Fin 2) ℝ) i 1 • wl q 1 := by
        fin_cases i <;> simp [Matrix.one_apply]
      have hmu_i : ParametricSurface.paramTangent (tmbNormal w') q i =
          tmbMu wl q i 0 • wl q 0 + tmbMu wl q i 1 • wl q 1 := by
        rw [ParametricSurface.paramTangent_def, ← hn_ev.fderiv_eq,
          ← ParametricSurface.paramTangent_def, hwl_tmb.paramTangent_tmbNormal_eq_sum_base hq i]
      have hwl_def : wl q i = ParametricSurface.paramTangent x q i +
          l • ParametricSurface.paramTangent (tmbNormal w') q i := by
        dsimp only [wl, yl]
        have hxd := (hw'.contDiffOn_surface.contDiffAt (hw'.isOpen.mem_nhds hq.1)).differentiableAt
          (by simp)
        have hnd := (hw'.contDiffOn_tmbNormal.contDiffAt
          (hw'.isOpen.mem_nhds hq.1)).differentiableAt (by simp)
        have heq : parallelSurface x w' l = x + l • tmbNormal w' := rfl
        rw [ParametricSurface.paramTangent_def, heq,
          fderiv_add hxd (hnd.const_smul l), fderiv_const_smul hnd l,
          add_apply, smul_apply,
          ← ParametricSurface.paramTangent_def, ← ParametricSurface.paramTangent_def]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      calc
        ParametricSurface.paramTangent x q i
          = wl q i - l • ParametricSurface.paramTangent (tmbNormal w') q i := by
            rw [hwl_def]; module
        _ = ((1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 • wl q 0 +
              (1 : Matrix (Fin 2) (Fin 2) ℝ) i 1 • wl q 1) -
            l • (tmbMu wl q i 0 • wl q 0 + tmbMu wl q i 1 • wl q 1) := by
            rw [← hwi, hmu_i]
        _ = ((1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 - l * tmbMu wl q i 0) • wl q 0 +
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) i 1 - l * tmbMu wl q i 1) • wl q 1 := by module
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hdiff :
        (tmbLambda x wl q i 0 - ((1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 - l * tmbMu wl q i 0)) •
          wl q 0 +
        (tmbLambda x wl q i 1 - ((1 : Matrix (Fin 2) (Fin 2) ℝ) i 1 - l * tmbMu wl q i 1)) •
          wl q 1 = 0 := by
      have hcol' : tmbLambda x wl q i 0 • wl q 0 + tmbLambda x wl q i 1 • wl q 1 =
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 - l * tmbMu wl q i 0) • wl q 0 +
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) i 1 - l * tmbMu wl q i 1) • wl q 1 := by
        simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using hcol i
      calc
        (tmbLambda x wl q i 0 - ((1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 - l * tmbMu wl q i 0)) •
              wl q 0 +
            (tmbLambda x wl q i 1 - ((1 : Matrix (Fin 2) (Fin 2) ℝ) i 1 - l * tmbMu wl q i 1)) •
              wl q 1
          = (tmbLambda x wl q i 0 • wl q 0 + tmbLambda x wl q i 1 • wl q 1) -
            (((1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 - l * tmbMu wl q i 0) • wl q 0 +
              ((1 : Matrix (Fin 2) (Fin 2) ℝ) i 1 - l * tmbMu wl q i 1) • wl q 1) := by module
        _ = 0 := by rw [hcol', sub_self]
    have hc := Fintype.linearIndependent_iff.mp (hwl_tmb.linearIndependent hq)
      ![tmbLambda x wl q i 0 - ((1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 - l * tmbMu wl q i 0),
        tmbLambda x wl q i 1 - ((1 : Matrix (Fin 2) (Fin 2) ℝ) i 1 - l * tmbMu wl q i 1)]
      (by simpa [Fin.sum_univ_two] using hdiff)
    fin_cases j
    · exact sub_eq_zero.mp (hc 0)
    · exact sub_eq_zero.mp (hc 1)
  obtain ⟨W, hWV, hW_open, hpW, hW_emb⟩ :=
    exists_nhds_isEmbedding_of_injective_fderiv hV_open_sub hpV (hyl_cd.mono hVU) (hinj p hpV)
  have hwl_tmb_W : IsTangentMovingBaseOn x wl W :=
    ⟨hW_open, hwl_tmb.2.1.mono hWV, hwl_tmb.2.2.1.mono hWV, fun q hq ↦ hwl_tmb.2.2.2 q (hWV hq)⟩
  exact ⟨W, l, w', hW_open, hpW, hWV.trans hVU, hl0, hw', hW_emb,
    fun q hq ↦ hinj q (hWV hq), fun q hq ↦ hnc q (hWV hq), hwl_tmb_W,
    fun q hq ↦ hnorm_eq q (hWV hq), fun q hq ↦ hlam_eq q (hWV hq)⟩

/-- **Lemma 3.2(1)–(3) (`\label{lem2}`)**: for the parallel-surface tangent moving base
`Ω = D y_l` on `V` (`Λ_Ω = I - l μ_Ω`, `μ_Ω = α_lᵀ`), the relative invariants of `(x, D y_l)`
are expressed in terms of the Gaussian, mean, and principal curvatures `K_l, H_l, κ_{1l}, κ_{2l}`
of `y_l`:
1. `I_Ω = I_l`, `II_Ω = II_l`, `μ_Ω = α_lᵀ`, `α_Ω = μ_Ω - l K_l I`;
2. `K_Ω = K_l`, `H_Ω = H_l + l K_l`, `λ_Ω = 1 + 2 l H_l + l² K_l`;
3. `k_{1Ω} = κ_{1l} (1 + l κ_{2l})` and `k_{2Ω} = κ_{2l} (1 + l κ_{1l})`. -/
theorem parallelSurface_tmb_curvatures {x yl : ℝ² → ℝ³} {V : Set ℝ²} {l : ℝ}
    (hwl : IsTangentMovingBaseOn x (fun q i ↦ ParametricSurface.paramTangent yl q i) V)
    (hyl_cd : ContDiffOn ℝ ∞ yl V)
    (hL_eq : ∀ q ∈ V,
      tmbLambda x (fun r i ↦ ParametricSurface.paramTangent yl r i) q =
        1 - l • tmbMu (fun r i ↦ ParametricSurface.paramTangent yl r i) q)
    {q : ℝ²} (hq : q ∈ V) :
    let wl := fun r i ↦ ParametricSurface.paramTangent yl r i
    let Kl := ParametricSurface.gaussCurvature yl q
    let Hl := ParametricSurface.meanCurvature yl q
    let k1l := ParametricSurface.principalCurvMin yl q
    let k2l := ParametricSurface.principalCurvMax yl q
    tmbFirstForm wl q = ParametricSurface.firstFundForm yl q ∧
      tmbSecondForm wl q = ParametricSurface.secondFundFormMat yl q ∧
      tmbMu wl q = (ParametricSurface.weingartenMatrix yl q)ᵀ ∧
      tmbWeingarten x wl q = tmbMu wl q - (l * Kl) • 1 ∧
      tmbRelCurv wl q = Kl ∧
      tmbRelMeanCurv x wl q = Hl + l * Kl ∧
      tmbDensity x wl q = 1 + 2 * l * Hl + l ^ 2 * Kl ∧
      tmbRelPrincipalCurv1 x wl q = k1l * (1 + l * k2l) ∧
      tmbRelPrincipalCurv2 x wl q = k2l * (1 + l * k1l) := by
  intro wl Kl Hl k1l k2l
  have hI : tmbFirstForm wl q = ParametricSurface.firstFundForm yl q := rfl
  have hnc : ParametricSurface.normalCross yl q ≠ 0 := by
    rw [← ParametricSurface.firstFundForm_det_pos_iff, ← hI]
    exact (hwl.tmbFirstForm_posDef hq).det_pos
  have hun_eq (r : ℝ²) (hr : r ∈ V) :
      ParametricSurface.unitNormal yl r = tmbNormal wl r := by
    rw [ParametricSurface.unitNormal_def, tmbNormal_def, ParametricSurface.normalCross_def,
      tmbCross_def, cross3_def]
  have hII : tmbSecondForm wl q = ParametricSurface.secondFundFormMat yl q := by
    have hyl2 : ContDiffAt ℝ 2 yl q :=
      (hyl_cd.contDiffAt (hwl.isOpen.mem_nhds hq)).of_le (by simp)
    have hnd : DifferentiableAt ℝ (tmbNormal wl) q :=
      (hwl.contDiffOn_tmbNormal.contDiffAt (hwl.isOpen.mem_nhds hq)).differentiableAt (by simp)
    ext i j
    rw [tmbSecondForm_apply, ParametricSurface.secondFundFormMat_apply]
    have horth : (fun r ↦ inner ℝ (ParametricSurface.paramTangent yl r i)
        (tmbNormal wl r)) =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hwl.isOpen.mem_nhds hq) fun r hr ↦ by
        dsimp only; exact inner_base_tmbNormal wl r i
    have hpd : DifferentiableAt ℝ (fun r ↦ ParametricSurface.paramTangent yl r i) q :=
      ((hyl_cd.contDiffAt (hwl.isOpen.mem_nhds hq)).fderiv_right (m := 1)
        (by simp) |>.clm_apply contDiffAt_const).differentiableAt (by simp)
    have h0 : fderiv ℝ (fun r ↦ inner ℝ (ParametricSurface.paramTangent yl r i)
        (tmbNormal wl r)) q (EuclideanSpace.single j 1) = 0 := by rw [horth.fderiv_eq]; simp
    have h1 : fderiv ℝ (fun r ↦ inner ℝ (ParametricSurface.paramTangent yl r i)
        (tmbNormal wl r)) q (EuclideanSpace.single j 1) =
        inner ℝ (ParametricSurface.paramTangent yl q i)
          (ParametricSurface.paramTangent (tmbNormal wl) q j) +
        inner ℝ (ParametricSurface.paramSecondDeriv yl q j i) (tmbNormal wl q) := by
      rw [(hpd.hasFDerivAt.inner ℝ hnd.hasFDerivAt).fderiv]; rfl
    rw [ParametricSurface.paramSecondDeriv_comm hyl2 j i, ← hun_eq q hq] at h1
    linarith
  have hMu : tmbMu wl q = (ParametricSurface.weingartenMatrix yl q)ᵀ := by
    rw [tmbMu_def, ParametricSurface.weingartenMatrix_def, hI, hII,
      Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_nonsing_inv,
      (ParametricSurface.firstFundForm_isSymm yl q).eq, Matrix.neg_mul, Matrix.mul_neg]
  have hK : tmbRelCurv wl q = Kl := by
    dsimp only [Kl]
    rw [tmbRelCurv_def, hMu, Matrix.det_transpose, ParametricSurface.gaussCurvature_def]
  have hW : tmbWeingarten x wl q = tmbMu wl q - (l * Kl) • 1 := by
    rw [tmbWeingarten_def, hL_eq q hq, ← hK, tmbRelCurv_def, Matrix.det_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two] <;> ring
  have hH : tmbRelMeanCurv x wl q = Hl + l * Kl := by
    dsimp only [Hl]
    rw [tmbRelMeanCurv_def, hW, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, hMu, Matrix.trace_transpose,
      ParametricSurface.meanCurvature_def]
    ring
  have hlam : tmbDensity x wl q = 1 + 2 * l * Hl + l ^ 2 * Kl := by
    dsimp only [Hl]
    rw [tmbDensity_def, hL_eq q hq, ← hK, tmbRelCurv_def]
    have htr : (tmbMu wl q).trace = -2 * ParametricSurface.meanCurvature yl q := by
      rw [hMu, Matrix.trace_transpose, ParametricSurface.meanCurvature_def]; ring
    rw [Matrix.trace_fin_two] at htr
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, zero_ne_one, one_ne_zero, ↓reduceIte]
    linear_combination -l * htr
  have hyl2 : ContDiffAt ℝ 2 yl q :=
    (hyl_cd.contDiffAt (hwl.isOpen.mem_nhds hq)).of_le (by simp)
  have hdisc : 0 ≤ Hl ^ 2 - Kl := ParametricSurface.sq_meanCurvature_sub_gaussCurvature_nonneg hyl2
  have hsq_rel : tmbRelMeanCurv x wl q ^ 2 - tmbDensity x wl q * tmbRelCurv wl q =
      Hl ^ 2 - Kl := by
    rw [hH, hlam, hK]; ring
  have hk1 : tmbRelPrincipalCurv1 x wl q = k1l * (1 + l * k2l) := by
    rw [tmbRelPrincipalCurv1_def, hsq_rel, hH]
    simp only [k1l, k2l, ParametricSurface.principalCurvMin_def,
      ParametricSurface.principalCurvMax_def]
    have hsq : √(Hl ^ 2 - Kl) ^ 2 = Hl ^ 2 - Kl := Real.sq_sqrt hdisc
    linear_combination l * hsq
  have hk2 : tmbRelPrincipalCurv2 x wl q = k2l * (1 + l * k1l) := by
    rw [tmbRelPrincipalCurv2_def, hsq_rel, hH]
    simp only [k1l, k2l, ParametricSurface.principalCurvMin_def,
      ParametricSurface.principalCurvMax_def]
    have hsq : √(Hl ^ 2 - Kl) ^ 2 = Hl ^ 2 - Kl := Real.sq_sqrt hdisc
    linear_combination l * hsq
  exact ⟨hI, hII, hMu, hW, hK, hH, hlam, hk1, hk2⟩

/-- **Lemma 3.2(4) (`\label{lem2}`)**: at a singular point `p ∈ Σ(x) ∩ V` for `Ω = D y_l`,
`rank(Dx(p)) = 0` if and only if `y_l` has an umbilical point at `p` of positive Gaussian
curvature (`K_l(p) = 1/l²`, `H_l(p) = -1/l`); equivalently, `rank(Dx(p)) = 1` if and only if
`y_l` is not umbilical at `p` (and hence free of umbilical points on an open neighborhood of
`p`). -/
theorem isRankZeroSingularPoint_iff_isUmbilicalAt_parallelSurface
    {x yl : ℝ² → ℝ³} {V : Set ℝ²} {l : ℝ} (hl0 : l ≠ 0)
    (hwl : IsTangentMovingBaseOn x (fun q i ↦ ParametricSurface.paramTangent yl q i) V)
    (hf : IsFrontOn x (tmbNormal (fun q i ↦ ParametricSurface.paramTangent yl q i)) V)
    (hyl_cd : ContDiffOn ℝ ∞ yl V)
    (hL_eq : ∀ q ∈ V,
      tmbLambda x (fun r i ↦ ParametricSurface.paramTangent yl r i) q =
        1 - l • tmbMu (fun r i ↦ ParametricSurface.paramTangent yl r i) q)
    {p : ℝ²} (hp : p ∈ V) (hps : p ∈ singularSet x) :
    IsRankZeroSingularPoint x p ↔
      TauCeti.IsUmbilicalAt yl p ∧ 0 < ParametricSurface.gaussCurvature yl p := by
  let wl := fun r i ↦ ParametricSurface.paramTangent yl r i
  obtain ⟨hI, _, _, _, hK, hH, hlam, _, _⟩ :=
    parallelSurface_tmb_curvatures hwl hyl_cd hL_eq hp
  have hyl2 : ContDiffAt ℝ 2 yl p :=
    (hyl_cd.contDiffAt (hwl.isOpen.mem_nhds hp)).of_le (by simp)
  have hnc : ParametricSurface.normalCross yl p ≠ 0 := by
    rw [← ParametricSurface.firstFundForm_det_pos_iff, ← hI]
    exact (hwl.tmbFirstForm_posDef hp).det_pos
  have hlam0 : tmbDensity x wl p = 0 :=
    not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hwl hp).not.mp
      (fun h ↦ h.2 hps))
  rw [isRankZeroSingularPoint_iff_tmbLambda_eq_zero hwl hp]
  refine ⟨fun hL0 ↦ ?_, fun ⟨humb, _⟩ ↦ ?_⟩
  · have hH0 : tmbRelMeanCurv x wl p = 0 := by
      rw [tmbRelMeanCurv_def, tmbWeingarten_def, hL0]; simp
    have hHl_eq : ParametricSurface.meanCurvature yl p =
        -l * ParametricSurface.gaussCurvature yl p := by
      linarith
    have hKl_eq : ParametricSurface.gaussCurvature yl p = 1 / l ^ 2 := by
      rw [hlam0, hHl_eq] at hlam
      have hmul : l ^ 2 * ParametricSurface.gaussCurvature yl p = 1 := by
        linarith
      field_simp [hl0]; linarith
    have hdisc_eq : ParametricSurface.meanCurvature yl p ^ 2 =
        ParametricSurface.gaussCurvature yl p := by
      rw [hHl_eq, hKl_eq]
      field_simp [hl0]
    exact ⟨(ParametricSurface.isUmbilicalAt_iff_sq_meanCurvature_eq_gaussCurvature hyl2 hnc).mpr
      hdisc_eq, by rw [hKl_eq]; positivity⟩
  · have hdisc_eq : ParametricSurface.meanCurvature yl p ^ 2 =
        ParametricSurface.gaussCurvature yl p :=
      (ParametricSurface.isUmbilicalAt_iff_sq_meanCurvature_eq_gaussCurvature hyl2 hnc).mp humb
    have hlam_sq : tmbDensity x wl p = (1 + l * ParametricSurface.meanCurvature yl p) ^ 2 := by
      rw [hlam, ← hdisc_eq]; ring
    have hH_factor : 1 + l * ParametricSurface.meanCurvature yl p = 0 := by
      rw [hlam_sq] at hlam0; exact sq_eq_zero_iff.mp hlam0
    have hH0 : tmbRelMeanCurv x wl p = 0 := by
      rw [hH, ← hdisc_eq]
      linear_combination (ParametricSurface.meanCurvature yl p) * hH_factor
    by_contra hL_ne
    have hr1 : IsRankOneSingularPoint x p :=
      ⟨hps, fun hx0 ↦ hL_ne ((isRankZeroSingularPoint_iff_tmbLambda_eq_zero hwl hp).mp hx0)⟩
    exact ((isFrontNear_rankOne_iff hwl hp hps).mp ⟨V, hwl.isOpen, hp, Subset.rfl, hf, hr1⟩) hH0

/-- **Lemma 3.2(4) (`\label{lem2}`)**: at a singular point `p ∈ Σ(x) ∩ V` for `Ω = D y_l`,
`rank(Dx(p)) = 1` if and only if `y_l` is free of umbilical points on an open neighborhood
`W ⊆ V` of `p`. -/
theorem isRankOneSingularPoint_iff_exists_nhds_not_isUmbilicalAt_parallelSurface
    {x yl : ℝ² → ℝ³} {V : Set ℝ²} {l : ℝ} (hl0 : l ≠ 0)
    (hwl : IsTangentMovingBaseOn x (fun q i ↦ ParametricSurface.paramTangent yl q i) V)
    (hyl_cd : ContDiffOn ℝ ∞ yl V)
    (hL_eq : ∀ q ∈ V,
      tmbLambda x (fun r i ↦ ParametricSurface.paramTangent yl r i) q =
        1 - l • tmbMu (fun r i ↦ ParametricSurface.paramTangent yl r i) q)
    {p : ℝ²} (hp : p ∈ V) (hps : p ∈ singularSet x) :
    IsRankOneSingularPoint x p ↔
      ∃ W ⊆ V, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, ¬TauCeti.IsUmbilicalAt yl q := by
  let wl := fun r i ↦ ParametricSurface.paramTangent yl r i
  have hnc (q : ℝ²) (hq : q ∈ V) : ParametricSurface.normalCross yl q ≠ 0 := by
    rw [← ParametricSurface.firstFundForm_det_pos_iff]
    exact (hwl.tmbFirstForm_posDef hq).det_pos
  have hyl2 (q : ℝ²) (hq : q ∈ V) : ContDiffAt ℝ 2 yl q :=
    (hyl_cd.contDiffAt (hwl.isOpen.mem_nhds hq)).of_le (by simp)
  have hlam0 : tmbDensity x wl p = 0 :=
    not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hwl hp).not.mp
      (fun h ↦ h.2 hps))
  have hrk0_iff : IsRankZeroSingularPoint x p ↔ TauCeti.IsUmbilicalAt yl p := by
    rw [isRankZeroSingularPoint_iff_tmbLambda_eq_zero hwl hp]
    refine ⟨fun hL0 ↦ ?_, fun humb ↦ ?_⟩
    · obtain ⟨_, _, _, _, hK, hH, hlam, _, _⟩ :=
        parallelSurface_tmb_curvatures hwl hyl_cd hL_eq hp
      have hH0 : tmbRelMeanCurv x wl p = 0 := by
        rw [tmbRelMeanCurv_def, tmbWeingarten_def, hL0]; simp
      have hHl_eq : ParametricSurface.meanCurvature yl p =
          -l * ParametricSurface.gaussCurvature yl p := by
        linarith
      have hKl_eq : ParametricSurface.gaussCurvature yl p = 1 / l ^ 2 := by
        rw [hlam0, hHl_eq] at hlam
        have hmul : l ^ 2 * ParametricSurface.gaussCurvature yl p = 1 := by linarith
        field_simp [hl0]; linarith
      have hdisc_eq : ParametricSurface.meanCurvature yl p ^ 2 =
          ParametricSurface.gaussCurvature yl p := by
        rw [hHl_eq, hKl_eq]; field_simp [hl0]
      exact (ParametricSurface.isUmbilicalAt_iff_sq_meanCurvature_eq_gaussCurvature
        (hyl2 p hp) (hnc p hp)).mpr hdisc_eq
    · obtain ⟨_, _, hMu, _, _, _, _, _, _⟩ :=
        parallelSurface_tmb_curvatures hwl hyl_cd hL_eq hp
      obtain ⟨_, hshape⟩ := TauCeti.isUmbilicalAt_iff_shapeOperator.mp humb
      obtain ⟨κ, hκ⟩ := hshape (ParametricSurface.unitNormal yl p)
      have hW : ParametricSurface.weingartenMatrix yl p = (-κ) • 1 := by
        rw [ParametricSurface.weingartenMatrix_eq_neg_toMatrix_shapeOperator (hyl2 p hp),
          hκ, map_smul, LinearMap.toMatrix_id, ← neg_smul]
      have hMu_eq : tmbMu wl p = (-κ) • 1 := by
        rw [hMu, hW, Matrix.transpose_smul, Matrix.transpose_one]
      have hL_scalar : tmbLambda x wl p = (1 + l * κ) • 1 := by
        rw [hL_eq p hp, hMu_eq, smul_smul]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hdet0 : (1 + l * κ) ^ 2 = 0 := by
        have h := hlam0
        rw [tmbDensity_def, hL_scalar, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
          mul_one] at h
        exact h
      rw [hL_scalar, sq_eq_zero_iff.mp hdet0, zero_smul]
  have hrk1_iff : IsRankOneSingularPoint x p ↔ ¬TauCeti.IsUmbilicalAt yl p := by
    rw [← hrk0_iff]
    exact ⟨fun hr1 hr0 ↦ hr1.2 hr0, fun hnr0 ↦ ⟨hps, hnr0⟩⟩
  rw [hrk1_iff]
  refine ⟨fun hnu ↦ ?_, fun ⟨W, _, _, hpW, hW⟩ ↦ hW p hpW⟩
  let D : ℝ² → ℝ := fun q ↦
    tmbRelMeanCurv x wl q ^ 2 - tmbDensity x wl q * tmbRelCurv wl q
  have hD_eq (q : ℝ²) (hq : q ∈ V) :
      D q = ParametricSurface.meanCurvature yl q ^ 2 - ParametricSurface.gaussCurvature yl q := by
    obtain ⟨_, _, _, _, hK, hH, hlam, _, _⟩ :=
      parallelSurface_tmb_curvatures hwl hyl_cd hL_eq hq
    dsimp only [D]
    rw [hH, hlam, hK]; ring
  have hD_cont : ContinuousOn D V :=
    ((hwl.contDiffOn_tmbRelMeanCurv.pow 2).sub
      (hwl.contDiffOn_tmbDensity.mul hwl.contDiffOn_tmbRelCurv)).continuousOn
  have hDp : 0 < D p := by
    rw [hD_eq p hp]
    exact (ParametricSurface.not_isUmbilicalAt_iff_discriminant_pos (hyl2 p hp) (hnc p hp)).mp hnu
  refine ⟨{q ∈ V | 0 < D q}, fun _ hq ↦ hq.1,
    hD_cont.isOpen_inter_preimage hwl.isOpen isOpen_Ioi, ⟨hp, hDp⟩, fun q hq ↦ ?_⟩
  exact (ParametricSurface.not_isUmbilicalAt_iff_discriminant_pos (hyl2 q hq.1) (hnc q hq.1)).mpr
    (hD_eq q hq.1 ▸ hq.2)

/-- Divergence `|f q / g q| → +∞` at `p` when `f p ≠ 0`, `g p = 0`, and `g ≠ 0` off `Σ(x)`. -/
lemma tendsto_abs_div_atTop_of_ne_zero {f g : ℝ² → ℝ} {x : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hf : ContinuousAt f p) (hfp : f p ≠ 0)
    (hg : ContinuousAt g p) (hgp : g p = 0)
    (hg_ne : ∀ q ∈ U \ singularSet x, g q ≠ 0) :
    Tendsto (fun q ↦ |f q / g q|) (𝓝[U \ singularSet x] p) atTop := by
  have hf_abs : Tendsto (fun q ↦ |f q|) (𝓝[U \ singularSet x] p) (𝓝 |f p|) :=
    hf.norm.tendsto.mono_left nhdsWithin_le_nhds
  have hg_abs : Tendsto (fun q ↦ |g q|) (𝓝[U \ singularSet x] p) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa [hgp] using hg.norm.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact abs_pos.mpr (hg_ne q hq)
  exact (hf_abs.pos_mul_atTop (abs_pos.mpr hfp) (tendsto_inv_nhdsGT_zero.comp hg_abs)).congr
    fun q ↦ by rw [Function.comp_apply, abs_div, div_eq_mul_inv]

end

end Papers.arxiv_2011_09511

