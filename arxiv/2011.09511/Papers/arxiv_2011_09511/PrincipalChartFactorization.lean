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

public import Papers.arxiv_2011_09511.RankOneCurvature

/-!
# Principal-Chart Factorization of the Second Fundamental Form at Rank 1

This module establishes the local diagonal principal-chart factorization of the surface second
fundamental form `(e, f, g)` in terms of `(K_Ω, λ_Ω)` around any point of a wavefront whose
singularities all have rank 1, supporting Theorems 4.1 (`\label{K1}`) and 4.2 (`\label{K2}`) of
Section 4 of T. A. Medina-Tejeda, *Extendibility and boundedness of invariants on singularities of
wavefronts* (`arXiv:2011.09511v2`).

## Main declarations

* `Papers.arxiv_2011_09511.contDiffOn_tmbSurfaceSecondForm_entry`
* `Papers.arxiv_2011_09511.local_secondForm_bound_from_relCurv_rankOne`
* `Papers.arxiv_2011_09511.local_secondForm_ideal_from_relCurv_rankOne`
* `Papers.arxiv_2011_09511.det_tmbSurfaceSecondForm_eq`

## Source correspondence

Compiled source: `Extendibility.tex` (`arXiv:2011.09511v2`),
Section 4, local diagonalization steps in the proofs of Theorems 4.1 (`\label{K1}`) and 4.2
(`\label{K2}`).
-/

public section

noncomputable section

open Filter InnerProductGeometry Set Topology WaveFront WithLp
open scoped ContDiff Matrix

namespace Papers.arxiv_2011_09511

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Entries of `tmbSurfaceSecondForm x w` are `C^∞` on `U`. -/
lemma contDiffOn_tmbSurfaceSecondForm_entry {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun q ↦ tmbSurfaceSecondForm x w q i j) U := by
  have hxi : ContDiffOn ℝ ∞ (fun q ↦ ParametricSurface.paramTangent x q i) U := by
    intro q hq
    exact (((hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds hq)).fderiv_right
      (by simp)).clm_apply contDiffAt_const).contDiffWithinAt
  have hnj : ContDiffOn ℝ ∞ (fun q ↦ ParametricSurface.paramTangent (tmbNormal w) q j) U := by
    intro q hq
    exact (((hw.contDiffOn_tmbNormal.contDiffAt (hw.isOpen.mem_nhds hq)).fderiv_right
      (by simp)).clm_apply contDiffAt_const).contDiffWithinAt
  exact (hxi.inner ℝ hnj).neg

private lemma contDiffOn_tmb_vec {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun q ↦ w q i) U := fun q hq ↦
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ³) i).contDiff.contDiffAt.comp q
    (hw.contDiffOn_base.contDiffAt (hw.isOpen.mem_nhds hq))).contDiffWithinAt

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

private lemma lagrange_norm_sq_cross (u₀ u₁ v : ℝ³) :
    inner ℝ (cross3 u₀ u₁) (cross3 u₀ u₁) * inner ℝ v v =
      inner ℝ v (cross3 u₀ u₁) ^ 2 +
      inner ℝ (inner ℝ v u₁ • u₀ - inner ℝ v u₀ • u₁)
        (inner ℝ v u₁ • u₀ - inner ℝ v u₀ • u₁) := by
  have h0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
  have h1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
  have h2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl
  simp only [cross3_def, cross_apply, h0, h1, h2, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma exists_smooth_tmbDensity_ratio_of_normal_pm {x : ℝ² → ℝ³}
    {w₁ w₂ : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw₁ : IsTangentMovingBaseOn x w₁ U) (hw₂ : IsTangentMovingBaseOn x w₂ U)
    (hnorm : ∀ q ∈ U, tmbNormal w₁ q = tmbNormal w₂ q ∨ tmbNormal w₁ q = -tmbNormal w₂ q) :
    ∃ ρ : ℝ² → ℝ, ContDiffOn ℝ ∞ ρ U ∧ (∀ q ∈ U, ρ q ≠ 0) ∧
      (∀ q ∈ U, tmbDensity x w₁ q = ρ q * tmbDensity x w₂ q) ∧
      ((∀ r ∈ U, tmbNormal w₁ r = tmbNormal w₂ r) →
        ∀ q ∈ U, tmbRelCurv w₁ q = ρ q * tmbRelCurv w₂ q) := by
  let I₁ : ℝ² → Matrix (Fin 2) (Fin 2) ℝ := tmbFirstForm w₁
  let G : ℝ² → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦
    Matrix.of fun i j ↦ inner ℝ (w₁ q i) (w₂ q j)
  let A : ℝ² → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦
    ((I₁ q).det)⁻¹ • ((I₁ q).adjugate * G q)
  have hI₁_cd (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q ↦ I₁ q i j) U :=
    (contDiffOn_tmb_vec hw₁ i).inner ℝ (contDiffOn_tmb_vec hw₁ j)
  have hG_cd (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q ↦ G q i j) U :=
    (contDiffOn_tmb_vec hw₁ i).inner ℝ (contDiffOn_tmb_vec hw₂ j)
  have hdet_pos : ∀ q ∈ U, 0 < (I₁ q).det := fun q hq ↦ (hw₁.tmbFirstForm_posDef hq).det_pos
  have hdet_cd : ContDiffOn ℝ ∞ (fun q ↦ (I₁ q).det) U := by
    have heq : (fun q ↦ (I₁ q).det) =
        fun q ↦ I₁ q 0 0 * I₁ q 1 1 - I₁ q 0 1 * I₁ q 1 0 := funext fun q ↦ Matrix.det_fin_two _
    rw [heq]; exact ((hI₁_cd 0 0).mul (hI₁_cd 1 1)).sub ((hI₁_cd 0 1).mul (hI₁_cd 1 0))
  have hadj_cd (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q ↦ (I₁ q).adjugate i j) U := by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
    exacts [hI₁_cd 1 1, (hI₁_cd 0 1).neg, (hI₁_cd 1 0).neg, hI₁_cd 0 0]
  have hA_cd (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q ↦ A q i j) U := by
    simp only [A, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
    exact (hdet_cd.inv fun q hq ↦ (hdet_pos q hq).ne').mul
      (((hadj_cd i 0).mul (hG_cd 0 j)).add ((hadj_cd i 1).mul (hG_cd 1 j)))
  have hIA (q : ℝ²) (hq : q ∈ U) : I₁ q * A q = G q := by
    calc
      I₁ q * A q = ((I₁ q).det)⁻¹ • ((I₁ q * (I₁ q).adjugate) * G q) := by
          simp only [A, Matrix.mul_smul, Matrix.mul_assoc]
      _ = ((I₁ q).det)⁻¹ • (((I₁ q).det • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * G q) := by
          rw [Matrix.mul_adjugate]
      _ = G q := by
          rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ (hdet_pos q hq).ne',
            one_smul]
  have hA_basis (q : ℝ²) (hq : q ∈ U) (k : Fin 2) :
      w₂ q k = A q 0 k • w₁ q 0 + A q 1 k • w₁ q 1 := by
    let v : ℝ³ := w₂ q k - (A q 0 k • w₁ q 0 + A q 1 k • w₁ q 1)
    have hv_w (i : Fin 2) : inner ℝ v (w₁ q i) = 0 := by
      have h1 : inner ℝ v (w₁ q i) = G q i k - (I₁ q * A q) i k := by
        dsimp [v, G, I₁]
        simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
          Matrix.mul_apply, tmbFirstForm_apply, Fin.sum_univ_two,
          real_inner_comm (w₂ q k), real_inner_comm (w₁ q 0), real_inner_comm (w₁ q 1)]
        ring
      rw [h1, hIA q hq, sub_self]
    have hv_n : inner ℝ v (tmbNormal w₁ q) = 0 := by
      have hw₂_n : inner ℝ (w₂ q k) (tmbNormal w₁ q) = 0 := by
        rcases hnorm q hq with hp | hm
        · rw [hp]; exact inner_base_tmbNormal w₂ q k
        · rw [hm, inner_neg_right, inner_base_tmbNormal w₂ q k, neg_zero]
      change inner ℝ (w₂ q k - (A q 0 k • w₁ q 0 + A q 1 k • w₁ q 1)) (tmbNormal w₁ q) = 0
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hw₂_n, inner_base_tmbNormal w₁ q 0, inner_base_tmbNormal w₁ q 1]
      ring
    have hv_cr : inner ℝ v (cross3 (w₁ q 0) (w₁ q 1)) = 0 := by
      have h1 := hv_n
      rw [tmbNormal_def, tmbCross_def, real_inner_smul_right] at h1
      have hn_ne : ‖cross3 (w₁ q 0) (w₁ q 1)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (hw₁.tmbCross_ne_zero hq)
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hn_ne)
    have hlag := lagrange_norm_sq_cross (w₁ q 0) (w₁ q 1) v
    rw [hv_w 0, hv_w 1, hv_cr] at hlag
    simp only [zero_smul, sub_self, inner_zero_right, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at hlag
    have hcn_ne : inner ℝ (cross3 (w₁ q 0) (w₁ q 1)) (cross3 (w₁ q 0) (w₁ q 1)) ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hw₁.tmbCross_ne_zero hq))
    have hv0 : v = 0 := inner_self_eq_zero.mp ((mul_eq_zero.mp hlag).resolve_left hcn_ne)
    exact sub_eq_zero.mp hv0
  have hA_det_ne : ∀ q ∈ U, (A q).det ≠ 0 := by
    intro q hq hdet0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hcomb : v 0 • w₂ q 0 + v 1 • w₂ q 1 = 0 := by
      rw [hA_basis q hq 0, hA_basis q hq 1]
      have hv0 : A q 0 0 * v 0 + A q 0 1 * v 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv_mul 0
      have hv1 : A q 1 0 * v 0 + A q 1 1 * v 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv_mul 1
      calc
        v 0 • (A q 0 0 • w₁ q 0 + A q 1 0 • w₁ q 1) +
            v 1 • (A q 0 1 • w₁ q 0 + A q 1 1 • w₁ q 1)
          = (A q 0 0 * v 0 + A q 0 1 * v 1) • w₁ q 0 +
            (A q 1 0 * v 0 + A q 1 1 * v 1) • w₁ q 1 := by module
        _ = 0 := by rw [hv0, hv1]; simp
    have hli := Fintype.linearIndependent_iff.mp (hw₂.linearIndependent hq) v
      (by simpa [Fin.sum_univ_two] using hcomb)
    exact hv_ne (funext hli)
  have hmat_rel {q : ℝ²} (hq : q ∈ U) {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
      (heq : ∀ i : Fin 2, M₁ i 0 • w₁ q 0 + M₁ i 1 • w₁ q 1 =
        M₂ i 0 • w₂ q 0 + M₂ i 1 • w₂ q 1) : M₁ = M₂ * (A q)ᵀ := by
    ext i j
    have hcol : M₁ i 0 • w₁ q 0 + M₁ i 1 • w₁ q 1 =
        (M₂ * (A q)ᵀ) i 0 • w₁ q 0 + (M₂ * (A q)ᵀ) i 1 • w₁ q 1 := by
      rw [heq i, hA_basis q hq 0, hA_basis q hq 1]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; module
    have hdiff : (M₁ i 0 - (M₂ * (A q)ᵀ) i 0) • w₁ q 0 +
        (M₁ i 1 - (M₂ * (A q)ᵀ) i 1) • w₁ q 1 = 0 := by
      calc
        _ = (M₁ i 0 • w₁ q 0 + M₁ i 1 • w₁ q 1) -
            ((M₂ * (A q)ᵀ) i 0 • w₁ q 0 + (M₂ * (A q)ᵀ) i 1 • w₁ q 1) := by module
        _ = 0 := by rw [hcol, sub_self]
    have hc := Fintype.linearIndependent_iff.mp (hw₁.linearIndependent hq)
      ![M₁ i 0 - (M₂ * (A q)ᵀ) i 0, M₁ i 1 - (M₂ * (A q)ᵀ) i 1]
      (by simpa [Fin.sum_univ_two] using hdiff)
    fin_cases j <;> [exact sub_eq_zero.mp (hc 0); exact sub_eq_zero.mp (hc 1)]
  have hL_rel : ∀ q ∈ U, tmbLambda x w₁ q = tmbLambda x w₂ q * (A q)ᵀ := fun q hq ↦
    hmat_rel hq fun i ↦ by
      rw [← hw₁.paramTangent_eq_sum_base hq i, hw₂.paramTangent_eq_sum_base hq i]
  have hMu_rel : (∀ r ∈ U, tmbNormal w₁ r = tmbNormal w₂ r) →
      ∀ q ∈ U, tmbMu w₁ q = tmbMu w₂ q * (A q)ᵀ := by
    intro hplus q hq
    have hn_ev : tmbNormal w₁ =ᶠ[𝓝 q] tmbNormal w₂ :=
      Filter.eventually_of_mem (hw₁.isOpen.mem_nhds hq) hplus
    exact hmat_rel hq fun i ↦ by
      rw [← hw₁.paramTangent_tmbNormal_eq_sum_base hq i, ParametricSurface.paramTangent_def,
        hn_ev.fderiv_eq, ← ParametricSurface.paramTangent_def,
        hw₂.paramTangent_tmbNormal_eq_sum_base hq i]
  refine ⟨fun q ↦ (A q).det, ?_, hA_det_ne, fun q hq ↦ ?_, fun hplus q hq ↦ ?_⟩
  · have heq : (fun q ↦ (A q).det) =
        fun q ↦ A q 0 0 * A q 1 1 - A q 0 1 * A q 1 0 := by
      funext q; simp [Matrix.det_fin_two]
    rw [heq]
    exact ((hA_cd 0 0).mul (hA_cd 1 1)).sub ((hA_cd 0 1).mul (hA_cd 1 0))
  · rw [tmbDensity_def, hL_rel q hq, Matrix.det_mul, Matrix.det_transpose,
      mul_comm, ← tmbDensity_def]
  · rw [tmbRelCurv_def, hMu_rel hplus q hq, Matrix.det_mul, Matrix.det_transpose,
      mul_comm, ← tmbRelCurv_def]

private lemma tmb_changeOfBasis_bound_of_normal_pm {x : ℝ² → ℝ³} {w₁ w₂ : ℝ² → (Fin 2 → ℝ³)}
    {U W : Set ℝ²} {a : ℝ² → ℝ}
    (hw₁ : IsTangentMovingBaseOn x w₁ U) (hw₂ : IsTangentMovingBaseOn x w₂ U)
    (hnorm : ∀ q ∈ U, tmbNormal w₁ q = tmbNormal w₂ q ∨ tmbNormal w₁ q = -tmbNormal w₂ q)
    (hW : IsCompact W) (hWU : W ⊆ U)
    (hb : ∃ C₁ > 0, ∀ q ∈ W, |a q| ≤ C₁ * |tmbDensity x w₁ q|) :
    ∃ C₂ > 0, ∀ q ∈ W, |a q| ≤ C₂ * |tmbDensity x w₂ q| := by
  obtain ⟨ρ, hρ_cd, _, hρ_eq, _⟩ := exists_smooth_tmbDensity_ratio_of_normal_pm hw₁ hw₂ hnorm
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hb
  by_cases hW_ne : W.Nonempty
  · obtain ⟨q₀, _, hmax⟩ := hW.exists_isMaxOn hW_ne (hρ_cd.continuousOn.norm.mono hWU)
    refine ⟨C₁ * |ρ q₀| + 1, by positivity, fun q hq ↦ ?_⟩
    have h1 := hC₁ q hq
    rw [hρ_eq q (hWU hq), abs_mul] at h1
    have hρ_le : |ρ q| ≤ |ρ q₀| := hmax hq
    have h2 := mul_le_mul_of_nonneg_right hρ_le (by positivity : 0 ≤ C₁ * |tmbDensity x w₂ q|)
    nlinarith [abs_nonneg (tmbDensity x w₂ q)]
  · rw [Set.not_nonempty_iff_eq_empty] at hW_ne
    exact ⟨1, zero_lt_one, fun q hq ↦ by simp [hW_ne] at hq⟩

private lemma inPrincipalIdealOn_tmbDensity_iff_of_normal_pm {x : ℝ² → ℝ³}
    {w₁ w₂ : ℝ² → (Fin 2 → ℝ³)} {U V : Set ℝ²} {a : ℝ² → ℝ}
    (hw₁ : IsTangentMovingBaseOn x w₁ U) (hw₂ : IsTangentMovingBaseOn x w₂ U)
    (hnorm : ∀ q ∈ U, tmbNormal w₁ q = tmbNormal w₂ q ∨ tmbNormal w₁ q = -tmbNormal w₂ q)
    (hVU : V ⊆ U) :
    InPrincipalIdealOn a (tmbDensity x w₁) V ↔ InPrincipalIdealOn a (tmbDensity x w₂) V := by
  obtain ⟨ρ, hρ_cd, hρ_ne, hρ_eq, _⟩ := exists_smooth_tmbDensity_ratio_of_normal_pm hw₁ hw₂ hnorm
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ_cd, hφ_eq⟩
    refine ⟨fun q ↦ φ q * ρ q, hφ_cd.mul (hρ_cd.mono hVU), fun q hq ↦ ?_⟩
    rw [hφ_eq q hq, hρ_eq q (hVU hq)]; ring
  · rintro ⟨φ, hφ_cd, hφ_eq⟩
    refine ⟨fun q ↦ φ q / ρ q,
      hφ_cd.div (hρ_cd.mono hVU) fun q hq ↦ hρ_ne q (hVU hq), fun q hq ↦ ?_⟩
    rw [hφ_eq q hq, hρ_eq q (hVU hq)]
    have hne := hρ_ne q (hVU hq)
    field_simp [hne]

private lemma tmbSurfaceSecondForm_pm_of_normal_pm {x : ℝ² → ℝ³}
    {w₁ w₂ : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw₁ : IsTangentMovingBaseOn x w₁ U) (hw₂ : IsTangentMovingBaseOn x w₂ U)
    (hnorm : ∀ q ∈ U, tmbNormal w₁ q = tmbNormal w₂ q ∨ tmbNormal w₁ q = -tmbNormal w₂ q) :
    ∃ σ : ℝ² → ℝ, ContDiffOn ℝ ∞ σ U ∧ (∀ q ∈ U, σ q = 1 ∨ σ q = -1) ∧
      ∀ q ∈ U, ∀ a b : Fin 2,
        tmbSurfaceSecondForm x w₁ q a b = σ q * tmbSurfaceSecondForm x w₂ q a b := by
  let σ : ℝ² → ℝ := fun q ↦ inner ℝ (tmbNormal w₁ q) (tmbNormal w₂ q)
  have hσ_cd : ContDiffOn ℝ ∞ σ U :=
    hw₁.contDiffOn_tmbNormal.inner ℝ hw₂.contDiffOn_tmbNormal
  have hn₂_one {q : ℝ²} (hq : q ∈ U) : inner ℝ (tmbNormal w₂ q) (tmbNormal w₂ q) = 1 := by
    have hne : ‖tmbCross w₂ q‖ ≠ 0 := norm_ne_zero_iff.mpr (hw₂.tmbCross_ne_zero hq)
    rw [tmbNormal_def, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hne]
  have hσ_val {q : ℝ²} (hq : q ∈ U) :
      (tmbNormal w₁ q = tmbNormal w₂ q → σ q = 1) ∧
      (tmbNormal w₁ q = -tmbNormal w₂ q → σ q = -1) :=
    ⟨fun h ↦ by dsimp only [σ]; rw [h, hn₂_one hq],
     fun h ↦ by dsimp only [σ]; rw [h, inner_neg_left, hn₂_one hq]⟩
  refine ⟨σ, hσ_cd, fun q hq ↦ (hnorm q hq).imp (hσ_val hq).1 (hσ_val hq).2, fun q hq a b ↦ ?_⟩
  rcases hnorm q hq with hp | hm
  · have hσq := (hσ_val hq).1 hp
    have hU_pos : IsOpen (U ∩ σ ⁻¹' Set.Ioi 0) :=
      hσ_cd.continuousOn.isOpen_inter_preimage hw₁.isOpen isOpen_Ioi
    have hev : tmbNormal w₁ =ᶠ[𝓝 q] tmbNormal w₂ := by
      filter_upwards [hU_pos.mem_nhds ⟨hq, by simp [hσq]⟩] with r hr
      exact (hnorm r hr.1).resolve_right fun hmr ↦
        by linarith [(hσ_val hr.1).2 hmr, show 0 < σ r from hr.2]
    change -inner ℝ (ParametricSurface.paramTangent x q a)
      (fderiv ℝ (tmbNormal w₁) q (EuclideanSpace.single b 1)) =
      σ q * -inner ℝ (ParametricSurface.paramTangent x q a)
        (fderiv ℝ (tmbNormal w₂) q (EuclideanSpace.single b 1))
    rw [hev.fderiv_eq, hσq, one_mul]
  · have hσq := (hσ_val hq).2 hm
    have hU_neg : IsOpen (U ∩ σ ⁻¹' Set.Iio 0) :=
      hσ_cd.continuousOn.isOpen_inter_preimage hw₁.isOpen isOpen_Iio
    have hev : tmbNormal w₁ =ᶠ[𝓝 q] fun r ↦ -tmbNormal w₂ r := by
      filter_upwards [hU_neg.mem_nhds ⟨hq, by simp [hσq]⟩] with r hr
      exact (hnorm r hr.1).resolve_left fun hpr ↦
        by linarith [(hσ_val hr.1).1 hpr, show σ r < 0 from hr.2]
    have hfd : fderiv ℝ (tmbNormal w₁) q = -fderiv ℝ (tmbNormal w₂) q := by
      rw [hev.fderiv_eq]; exact fderiv_neg
    change -inner ℝ (ParametricSurface.paramTangent x q a)
      (fderiv ℝ (tmbNormal w₁) q (EuclideanSpace.single b 1)) =
      σ q * -inner ℝ (ParametricSurface.paramTangent x q a)
        (fderiv ℝ (tmbNormal w₂) q (EuclideanSpace.single b 1))
    rw [hfd, neg_apply, inner_neg_right, hσq]; ring

private lemma quad_pos_of_lin_neg {b c : ℝ} (hb : b < 0) :
    ∃ l : ℝ, l ≠ 0 ∧ 0 < -2 * l * b + l ^ 2 * c := by
  let l : ℝ := min 1 (-b / (|c| + 1))
  have hl : 0 < l := lt_min zero_lt_one (div_pos (neg_pos.mpr hb) (by positivity))
  have hm := (le_div_iff₀ (by positivity : 0 < |c| + 1)).mp (min_le_right 1 (-b / (|c| + 1)))
  have hKc : l * |c| < -b := by nlinarith [abs_nonneg c]
  have hsq : l * (l * (-|c|)) ≤ l * (l * c) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (neg_abs_le c) hl.le) hl.le
  exact ⟨l, hl.ne', by nlinarith [show l ^ 2 * c = l * (l * c) by ring]⟩

private lemma exists_parallelSurface_tmb_of_rankOne {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    {p : ℝ²} (hpu : p ∈ U) (hrk1 : IsRankOneSingularPoint x p) :
    ∃ (V : Set ℝ²) (l : ℝ),
      IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ l ≠ 0 ∧
      (∀ q ∈ V, Function.Injective (fderiv ℝ (parallelSurface x w l) q)) ∧
      IsTangentMovingBaseOn x
        (fun q i ↦ ParametricSurface.paramTangent (parallelSurface x w l) q i) V ∧
      (∀ q ∈ V,
        tmbNormal (fun r i ↦ ParametricSurface.paramTangent (parallelSurface x w l) r i) q =
          tmbNormal w q) ∧
      (∀ q ∈ V,
        tmbLambda x (fun r i ↦ ParametricSurface.paramTangent (parallelSurface x w l) r i) q =
          1 - l • tmbMu
            (fun r i ↦ ParametricSurface.paramTangent (parallelSurface x w l) r i) q) := by
  have hlam0 : tmbDensity x w p = 0 :=
    not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hpu).not.mp
      (fun h ↦ h.2 hrk1.1))
  have hH_ne : tmbRelMeanCurv x w p ≠ 0 :=
    (isRankOneSingularPoint_iff_tmbRelMeanCurv_ne_zero hw hf hpu hrk1.1).mp hrk1
  have hstep : ∃ l : ℝ, l ≠ 0 ∧
      0 < tmbDensity x w p - 2 * l * tmbRelMeanCurv x w p + l ^ 2 * tmbRelCurv w p := by
    rcases lt_or_gt_of_ne hH_ne with hHneg | hHpos
    · obtain ⟨l, hl0, hpos⟩ := quad_pos_of_lin_neg (c := tmbRelCurv w p) hHneg
      exact ⟨l, hl0, by rw [hlam0]; linarith⟩
    · obtain ⟨l, hl0, hpos⟩ :=
        quad_pos_of_lin_neg (c := tmbRelCurv w p) (neg_lt_zero.mpr hHpos)
      refine ⟨-l, neg_ne_zero.mpr hl0, ?_⟩
      rw [hlam0]
      nlinarith [show (-l) ^ 2 * tmbRelCurv w p = l ^ 2 * tmbRelCurv w p by ring,
        show -2 * (-l) * tmbRelMeanCurv x w p = -2 * l * (-tmbRelMeanCurv x w p) by ring]
  obtain ⟨l, hl0, hDp⟩ := hstep
  let D : ℝ² → ℝ := fun q ↦
    tmbDensity x w q - 2 * l * tmbRelMeanCurv x w q + l ^ 2 * tmbRelCurv w q
  have hD_cont : ContinuousOn D U :=
    ((hw.contDiffOn_tmbDensity.sub (contDiffOn_const.mul hw.contDiffOn_tmbRelMeanCurv)).add
      (contDiffOn_const.mul hw.contDiffOn_tmbRelCurv)).continuousOn
  let V : Set ℝ² := {q ∈ U | 0 < D q}
  have hV_open : IsOpen V := hD_cont.isOpen_inter_preimage hw.isOpen isOpen_Ioi
  have hpV : p ∈ V := ⟨hpu, hDp⟩
  have hVU : V ⊆ U := fun _ hq ↦ hq.1
  let yl : ℝ² → ℝ³ := parallelSurface x w l
  let wl : ℝ² → (Fin 2 → ℝ³) := fun q i ↦ ParametricSurface.paramTangent yl q i
  have hyl_cd : ContDiffOn ℝ ∞ yl U :=
    hw.contDiffOn_surface.add (hw.contDiffOn_tmbNormal.const_smul l)
  have hM_det (q : ℝ²) : (tmbLambda x w q + l • tmbMu w q).det = D q := by
    rw [← Matrix.det_transpose, Matrix.transpose_add, Matrix.transpose_smul]
    exact det_add_smul_tmbMu x w q l
  have hwl_tmb : IsTangentMovingBaseOn x wl V := by
    refine ⟨hV_open, hw.contDiffOn_surface.mono hVU, ?_, fun q hq ↦ ?_⟩
    · rw [contDiffOn_pi]
      intro i q hq
      exact (((hyl_cd.contDiffAt (hw.isOpen.mem_nhds hq.1)).fderiv_right
        (by simp)).clm_apply contDiffAt_const).contDiffWithinAt
    · let M := tmbLambda x w q + l • tmbMu w q
      have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
        rw [← Matrix.det_fin_two, hM_det q]; exact hq.2.ne'
      have hli : LinearIndependent ℝ (wl q) := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hc' : c 0 • wl q 0 + c 1 • wl q 1 = 0 := by simpa [Fin.sum_univ_two] using hc
        dsimp only [wl, yl] at hc'
        simp only [paramTangent_parallelSurface hw l hq.1] at hc'
        have hcomb : (M 0 0 * c 0 + M 1 0 * c 1) • w q 0 +
            (M 0 1 * c 0 + M 1 1 * c 1) • w q 1 = 0 := by
          calc
            _ = c 0 • (M 0 0 • w q 0 + M 0 1 • w q 1) +
                c 1 • (M 1 0 • w q 0 + M 1 1 • w q 1) := by module
            _ = 0 := hc'
        have hcoeffs := Fintype.linearIndependent_iff.mp (hw.linearIndependent hq.1)
          ![M 0 0 * c 0 + M 1 0 * c 1, M 0 1 * c 0 + M 1 1 * c 1]
          (by simpa [Fin.sum_univ_two] using hcomb)
        have h0 : M 0 0 * c 0 + M 1 0 * c 1 = 0 := hcoeffs 0
        have h1 : M 0 1 * c 0 + M 1 1 * c 1 = 0 := hcoeffs 1
        intro i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
        · exact mul_left_cancel₀ hd (by linear_combination M 1 1 * h0 - M 1 0 * h1)
        · exact mul_left_cancel₀ hd (by linear_combination -M 0 1 * h0 + M 0 0 * h1)
      have hspan_sub :
          Submodule.span ℝ (Set.range (w q)) ≤ Submodule.span ℝ (Set.range (wl q)) := by
        let d := M 0 0 * M 1 1 - M 0 1 * M 1 0
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
        fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
        · refine ⟨![M 1 1 / d, -M 0 1 / d], ?_⟩
          have hc0 : (M 1 1 / d) * M 0 0 + (-M 0 1 / d) * M 1 0 = 1 := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]; ring
          have hc1 : (M 1 1 / d) * M 0 1 + (-M 0 1 / d) * M 1 1 = 0 := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]; left; ring
          dsimp only [wl, yl]; rw [Fin.sum_univ_two]
          simp only [paramTangent_parallelSurface hw l hq.1, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          change (M 1 1 / d) • (M 0 0 • w q 0 + M 0 1 • w q 1) +
              (-M 0 1 / d) • (M 1 0 • w q 0 + M 1 1 • w q 1) = w q 0
          calc
            _ = ((M 1 1 / d) * M 0 0 + (-M 0 1 / d) * M 1 0) • w q 0 +
                ((M 1 1 / d) * M 0 1 + (-M 0 1 / d) * M 1 1) • w q 1 := by module
            _ = w q 0 := by rw [hc0, hc1]; simp
        · refine ⟨![-M 1 0 / d, M 0 0 / d], ?_⟩
          have hc0 : (-M 1 0 / d) * M 0 0 + (M 0 0 / d) * M 1 0 = 0 := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]; left; ring
          have hc1 : (-M 1 0 / d) * M 0 1 + (M 0 0 / d) * M 1 1 = 1 := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]; ring
          dsimp only [wl, yl]; rw [Fin.sum_univ_two]
          simp only [paramTangent_parallelSurface hw l hq.1, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          change (-M 1 0 / d) • (M 0 0 • w q 0 + M 0 1 • w q 1) +
              (M 0 0 / d) • (M 1 0 • w q 0 + M 1 1 • w q 1) = w q 1
          calc
            _ = ((-M 1 0 / d) * M 0 0 + (M 0 0 / d) * M 1 0) • w q 0 +
                ((-M 1 0 / d) * M 0 1 + (M 0 0 / d) * M 1 1) • w q 1 := by module
            _ = w q 1 := by rw [hc0, hc1]; simp
      exact ⟨hli, hspan_sub (hw.2.2.2 q hq.1).2.1, hspan_sub (hw.2.2.2 q hq.1).2.2⟩
  have hnorm_eq (q : ℝ²) (hq : q ∈ V) : tmbNormal wl q = tmbNormal w q := by
    let M := tmbLambda x w q + l • tmbMu w q
    have hcr : tmbCross wl q = M.det • tmbCross w q := by
      rw [tmbCross_def, tmbCross_def, cross3_def, Matrix.det_fin_two]; dsimp only [wl, yl]
      simp only [paramTangent_parallelSurface hw l hq.1, M, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      ext k; fin_cases k <;> simp [cross_apply] <;> ring
    have hMpos : 0 < M.det := hM_det q ▸ hq.2
    rw [tmbNormal_def, hcr, norm_smul, Real.norm_eq_abs, abs_of_pos hMpos, tmbNormal_def,
      mul_inv, smul_smul, mul_assoc, mul_comm ‖tmbCross w q‖⁻¹, ← mul_assoc,
      inv_mul_cancel₀ hMpos.ne', one_mul]
  refine ⟨V, l, hV_open, hpV, hVU, hl0, fun q hq ↦ (injective_fderiv_parallelSurface_iff hw l
    hq.1).mpr hq.2.ne', hwl_tmb, hnorm_eq, fun q hq ↦ ?_⟩
  have hn_ev : tmbNormal wl =ᶠ[𝓝 q] tmbNormal w :=
    Filter.eventually_of_mem (hV_open.mem_nhds hq) hnorm_eq
  have hxd := (hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds hq.1)).differentiableAt
    (by simp)
  have hnd := (hw.contDiffOn_tmbNormal.contDiffAt (hw.isOpen.mem_nhds hq.1)).differentiableAt
    (by simp)
  ext i j
  have hcol : tmbLambda x wl q i 0 • wl q 0 + tmbLambda x wl q i 1 • wl q 1 =
      (1 - l • tmbMu wl q) i 0 • wl q 0 + (1 - l • tmbMu wl q) i 1 • wl q 1 := by
    rw [← hwl_tmb.paramTangent_eq_sum_base hq i]
    have hwi : wl q i = (1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 • wl q 0 +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i 1 • wl q 1 := by fin_cases i <;> simp [Matrix.one_apply]
    have hmu_i : ParametricSurface.paramTangent (tmbNormal w) q i =
        tmbMu wl q i 0 • wl q 0 + tmbMu wl q i 1 • wl q 1 := by
      rw [ParametricSurface.paramTangent_def, ← hn_ev.fderiv_eq,
        ← ParametricSurface.paramTangent_def, hwl_tmb.paramTangent_tmbNormal_eq_sum_base hq i]
    have hwl_def : wl q i = ParametricSurface.paramTangent x q i +
        l • ParametricSurface.paramTangent (tmbNormal w) q i := by
      change ParametricSurface.paramTangent (x + l • tmbNormal w) q i = _
      rw [ParametricSurface.paramTangent_def, fderiv_add hxd (hnd.const_smul l),
        fderiv_const_smul hnd l, add_apply, smul_apply, ← ParametricSurface.paramTangent_def,
        ← ParametricSurface.paramTangent_def]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show ParametricSurface.paramTangent x q i =
      wl q i - l • ParametricSurface.paramTangent (tmbNormal w) q i by rw [hwl_def]; module,
      hwi, hmu_i]; module
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1 - l • tmbMu wl q
  have hdiff : (tmbLambda x wl q i 0 - R i 0) • wl q 0 +
      (tmbLambda x wl q i 1 - R i 1) • wl q 1 = 0 := by
    rw [show (tmbLambda x wl q i 0 - R i 0) • wl q 0 + (tmbLambda x wl q i 1 - R i 1) • wl q 1 =
      (tmbLambda x wl q i 0 • wl q 0 + tmbLambda x wl q i 1 • wl q 1) -
        (R i 0 • wl q 0 + R i 1 • wl q 1) by module, hcol, sub_self]
  have hc := Fintype.linearIndependent_iff.mp (hwl_tmb.linearIndependent hq)
    ![tmbLambda x wl q i 0 - R i 0, tmbLambda x wl q i 1 - R i 1]
    (by simpa [Fin.sum_univ_two] using hdiff)
  fin_cases j <;> [exact sub_eq_zero.mp (hc 0); exact sub_eq_zero.mp (hc 1)]

private lemma tmbSecondForm_and_mu_of_eq_paramTangent {x₂ y₂ : ℝ² → ℝ³} {w₂ : ℝ² → (Fin 2 → ℝ³)}
    {Z : Set ℝ²} (hw₂ : IsTangentMovingBaseOn x₂ w₂ Z) (hy₂_cd : ContDiffOn ℝ ∞ y₂ Z)
    (heq : ∀ z ∈ Z, ∀ i : Fin 2, w₂ z i = ParametricSurface.paramTangent y₂ z i)
    {z : ℝ²} (hz : z ∈ Z) :
    tmbSecondForm w₂ z = ParametricSurface.secondFundFormMat y₂ z ∧
      tmbMu w₂ z = (ParametricSurface.weingartenMatrix y₂ z)ᵀ := by
  have hI : tmbFirstForm w₂ z = ParametricSurface.firstFundForm y₂ z := by
    ext i j; simp [tmbFirstForm_apply, ParametricSurface.firstFundForm_apply, heq z hz]
  have hun_ev : tmbNormal w₂ =ᶠ[𝓝 z] ParametricSurface.unitNormal y₂ := by
    filter_upwards [hw₂.isOpen.mem_nhds hz] with r hr
    rw [tmbNormal_def, ParametricSurface.unitNormal_def, tmbCross_def,
      ParametricSurface.normalCross_def, cross3_def, heq r hr 0, heq r hr 1]
  have hII : tmbSecondForm w₂ z = ParametricSurface.secondFundFormMat y₂ z := by
    ext i j
    rw [tmbSecondForm_apply, ParametricSurface.secondFundFormMat_apply,
      ParametricSurface.paramTangent_def, hun_ev.fderiv_eq,
      ← ParametricSurface.paramTangent_def, heq z hz i]
    have hy₂_at : ContDiffAt ℝ 2 y₂ z :=
      (hy₂_cd.contDiffAt (hw₂.isOpen.mem_nhds hz)).of_le (by simp)
    have hnd_w : DifferentiableAt ℝ (tmbNormal w₂) z :=
      (hw₂.contDiffOn_tmbNormal.contDiffAt (hw₂.isOpen.mem_nhds hz)).differentiableAt (by simp)
    have hnd : DifferentiableAt ℝ (ParametricSurface.unitNormal y₂) z :=
      hnd_w.congr_of_eventuallyEq hun_ev.symm
    have horth : (fun r ↦ inner ℝ (ParametricSurface.paramTangent y₂ r i)
        (ParametricSurface.unitNormal y₂ r)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hw₂.isOpen.mem_nhds hz, hun_ev] with r hr hnr
      rw [← hnr, ← heq r hr i]
      exact inner_base_tmbNormal w₂ r i
    have hpd : DifferentiableAt ℝ (fun r ↦ ParametricSurface.paramTangent y₂ r i) z :=
      ((hy₂_cd.contDiffAt (hw₂.isOpen.mem_nhds hz)).fderiv_right (m := 1)
        (by simp) |>.clm_apply contDiffAt_const).differentiableAt (by simp)
    have h0 : fderiv ℝ (fun r ↦ inner ℝ (ParametricSurface.paramTangent y₂ r i)
        (ParametricSurface.unitNormal y₂ r)) z (EuclideanSpace.single j 1) = 0 := by
      rw [horth.fderiv_eq]; simp
    have h1 : fderiv ℝ (fun r ↦ inner ℝ (ParametricSurface.paramTangent y₂ r i)
        (ParametricSurface.unitNormal y₂ r)) z (EuclideanSpace.single j 1) =
        inner ℝ (ParametricSurface.paramTangent y₂ z i)
          (ParametricSurface.paramTangent (ParametricSurface.unitNormal y₂) z j) +
        inner ℝ (ParametricSurface.paramSecondDeriv y₂ z j i)
          (ParametricSurface.unitNormal y₂ z) := by
      rw [(hpd.hasFDerivAt.inner ℝ hnd.hasFDerivAt).fderiv]; rfl
    rw [ParametricSurface.paramSecondDeriv_comm hy₂_at j i] at h1
    linarith
  have hMu : tmbMu w₂ z = (ParametricSurface.weingartenMatrix y₂ z)ᵀ := by
    rw [tmbMu_def, ParametricSurface.weingartenMatrix_def, hI, hII,
      Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_nonsing_inv,
      (ParametricSurface.firstFundForm_isSymm y₂ z).eq, Matrix.neg_mul, Matrix.mul_neg]
  exact ⟨hII, hMu⟩

private lemma exists_diagonal_chart_factorization_rankOne {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    (hrk1_all : ∀ q ∈ U ∩ singularSet x, IsRankOneSingularPoint x q)
    {q₀ : ℝ²} (hq₀ : q₀ ∈ U) (hsing : q₀ ∈ singularSet x) :
    ∃ (V₁ : Set ℝ²) (l : ℝ) (h : OpenPartialHomeomorph ℝ² ℝ²)
      (Z₂ : Set ℝ²) (swapped : Bool) (α₁ α₂ : ℝ² → ℝ),
      IsOpen V₁ ∧ q₀ ∈ V₁ ∧ V₁ ⊆ U ∧ l ≠ 0 ∧
      IsTangentMovingBaseOn x
        (fun q i ↦ ParametricSurface.paramTangent (parallelSurface x w l) q i) V₁ ∧
      (∀ q ∈ V₁,
        tmbNormal (fun r i ↦ ParametricSurface.paramTangent (parallelSurface x w l) r i) q =
          tmbNormal w q) ∧
      q₀ ∈ h.target ∧ h.target ⊆ V₁ ∧
      ContDiffOn ℝ ∞ (↑h) h.source ∧ ContDiffOn ℝ ∞ (↑h.symm) h.target ∧
      (∀ z ∈ h.source, 0 < (jacobianMat (↑h) z).det) ∧
      IsOpen Z₂ ∧ h.symm q₀ ∈ Z₂ ∧ Z₂ ⊆ h.source ∧
      ContDiffOn ℝ ∞ α₁ Z₂ ∧ ContDiffOn ℝ ∞ α₂ Z₂ ∧
      let wl := fun r i ↦ ParametricSurface.paramTangent (parallelSurface x w l) r i
      let x₂ := x ∘ h
      let w₂ := tmbPullback wl h
      ∀ z ∈ Z₂,
        tmbSurfaceSecondForm x₂ w₂ z 0 1 = 0 ∧
        (if swapped then
          tmbSurfaceSecondForm x₂ w₂ z 0 0 = α₁ z * tmbDensity x₂ w₂ z ∧
          tmbSurfaceSecondForm x₂ w₂ z 1 1 = α₂ z * tmbRelCurv w₂ z
        else
          tmbSurfaceSecondForm x₂ w₂ z 0 0 = α₂ z * tmbRelCurv w₂ z ∧
          tmbSurfaceSecondForm x₂ w₂ z 1 1 = α₁ z * tmbDensity x₂ w₂ z) := by
  have hrk1 : IsRankOneSingularPoint x q₀ := hrk1_all q₀ ⟨hq₀, hsing⟩
  obtain ⟨V₁, l, hV₁, hq₀V₁, hV₁U, hl0, hinj_yl, hwl_tmb, hnorm_wl, hL_eq⟩ :=
    exists_parallelSurface_tmb_of_rankOne hw hf hq₀ hrk1
  let yl := parallelSurface x w l
  let wl := fun r i ↦ ParametricSurface.paramTangent yl r i
  have hyl_cd : ContDiffOn ℝ ∞ yl V₁ :=
    (hw.contDiffOn_surface.add (hw.contDiffOn_tmbNormal.const_smul l)).mono hV₁U
  have hfl_front : IsFrontOn x (tmbNormal wl) V₁ := by
    rw [isFrontOn_iff_relCurvs_ne_zero hwl_tmb]
    intro q hq
    obtain ⟨_, _, _, _, hK, hH, hlam, _, _⟩ :=
      parallelSurface_tmb_curvatures hwl_tmb hyl_cd hL_eq hq.1
    have hlam0 : tmbDensity x wl q = 0 :=
      not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hwl_tmb hq.1).not.mp
        (fun h ↦ h.2 hq.2))
    by_contra hboth; push Not at hboth
    rw [hK] at hboth
    rw [hlam0, hboth.1, mul_zero, add_zero] at hlam
    rw [hboth.1, hboth.2, mul_zero, add_zero] at hH
    rw [← hH] at hlam; linarith
  have hnot_umb : ¬TauCeti.IsUmbilicalAt yl q₀ :=
    not_isUmbilicalAt_parallelSurface_of_rankOne hl0 hwl_tmb hfl_front hyl_cd hL_eq hq₀V₁ hrk1
  obtain ⟨h, hq₀_tgt, htgt_V₁, hh_cd, hhsymm_cd, hh_det_pos, _, hdiag⟩ :=
    ParametricSurface.exists_principalDirections_chart
      hV₁ hq₀V₁ hyl_cd (hinj_yl q₀ hq₀V₁) hnot_umb
  let x₂ := x ∘ h
  let y₂ := yl ∘ h
  let w₂ := tmbPullback wl h
  have hh_maps : MapsTo h h.source V₁ := fun z hz ↦ htgt_V₁ (h.map_source hz)
  have hh_det_ne : ∀ z ∈ h.source, (jacobianMat h z).det ≠ 0 :=
    fun z hz ↦ (hh_det_pos z hz).ne'
  have hw₂_tmb : IsTangentMovingBaseOn x₂ w₂ h.source :=
    tmbPullback_isTangentMovingBaseOn hwl_tmb h.open_source hh_cd hh_maps hh_det_ne
  have hy₂_cd : ContDiffOn ℝ ∞ y₂ h.source := hyl_cd.comp hh_cd hh_maps
  have hw₂_eq_y₂ (z : ℝ²) (hz : z ∈ h.source) (i : Fin 2) :
      w₂ z i = ParametricSurface.paramTangent y₂ z i := by
    have hyld : DifferentiableAt ℝ yl (h z) :=
      (hyl_cd.contDiffAt (hV₁.mem_nhds (hh_maps hz))).differentiableAt (by simp)
    have hhd : DifferentiableAt ℝ h z :=
      (hh_cd.contDiffAt (h.open_source.mem_nhds hz)).differentiableAt (by simp)
    dsimp only [w₂]; rw [tmbPullback_apply, paramTangent_comp_eq_sum hyld hhd i]; rfl
  have hL₂_eq (z : ℝ²) (hz : z ∈ h.source) :
      tmbLambda x₂ w₂ z = 1 - l • tmbMu w₂ z := by
    have hdet_pos : 0 < (jacobianMat h z).det := hh_det_pos z hz
    have hK : IsUnit (jacobianMat h z)ᵀ.det := by
      rw [Matrix.det_transpose]; exact (hh_det_ne z hz).isUnit
    rw [tmbLambda_tmbPullback hwl_tmb h.open_source hh_cd hh_maps hh_det_ne hz,
      tmbMu_tmbPullback hwl_tmb h.open_source hh_cd hh_maps hh_det_ne hz,
      ite_eq_left_iff.mpr fun hn ↦ absurd hdet_pos hn, one_smul,
      hL_eq (h z) (hh_maps hz), Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.mul_nonsing_inv _ hK,
      Matrix.mul_smul, Matrix.smul_mul]
  have hI₂_eq (z : ℝ²) (hz : z ∈ h.source) :
      tmbFirstForm w₂ z = ParametricSurface.firstFundForm y₂ z := by
    ext i j; simp [tmbFirstForm_apply, ParametricSurface.firstFundForm_apply, hw₂_eq_y₂ z hz]
  have hII_Mu₂ (z : ℝ²) (hz : z ∈ h.source) :
      tmbSecondForm w₂ z = ParametricSurface.secondFundFormMat y₂ z ∧
        tmbMu w₂ z = (ParametricSurface.weingartenMatrix y₂ z)ᵀ :=
    tmbSecondForm_and_mu_of_eq_paramTangent hw₂_tmb hy₂_cd hw₂_eq_y₂ hz
  let E₂ : ℝ² → ℝ := fun z ↦ tmbFirstForm w₂ z 0 0
  let G₂ : ℝ² → ℝ := fun z ↦ tmbFirstForm w₂ z 1 1
  let eΩ : ℝ² → ℝ := fun z ↦ tmbSecondForm w₂ z 0 0
  let gΩ : ℝ² → ℝ := fun z ↦ tmbSecondForm w₂ z 1 1
  let μ₀₀ : ℝ² → ℝ := fun z ↦ tmbMu w₂ z 0 0
  let μ₁₁ : ℝ² → ℝ := fun z ↦ tmbMu w₂ z 1 1
  let lam₀₀ : ℝ² → ℝ := fun z ↦ tmbLambda x₂ w₂ z 0 0
  let lam₁₁ : ℝ² → ℝ := fun z ↦ tmbLambda x₂ w₂ z 1 1
  have hdiag_w₂ (z : ℝ²) (hz : z ∈ h.source) :
      tmbFirstForm w₂ z 0 1 = 0 ∧ tmbFirstForm w₂ z 1 0 = 0 ∧
      tmbSecondForm w₂ z 0 1 = 0 ∧ tmbSecondForm w₂ z 1 0 = 0 ∧
      tmbMu w₂ z 0 1 = 0 ∧ tmbMu w₂ z 1 0 = 0 ∧
      tmbLambda x₂ w₂ z 0 1 = 0 ∧ tmbLambda x₂ w₂ z 1 0 = 0 := by
    obtain ⟨hF, hf, hW01, hW10⟩ := hdiag z hz
    have hy₂2 : ContDiffAt ℝ 2 y₂ z :=
      (hy₂_cd.contDiffAt (h.open_source.mem_nhds hz)).of_le (by simp)
    have hIsym := (ParametricSurface.firstFundForm_isSymm y₂ z).apply 0 1
    have hIIsym := (ParametricSurface.secondFundFormMat_isSymm hy₂2).apply 0 1
    rw [hI₂_eq z hz, (hII_Mu₂ z hz).1, (hII_Mu₂ z hz).2]
    dsimp only [y₂] at hIsym hIIsym ⊢
    have hL01 : tmbLambda x₂ w₂ z 0 1 = 0 := by
      rw [hL₂_eq z hz, (hII_Mu₂ z hz).2]; dsimp only [y₂]; simp [hW10]
    have hL10 : tmbLambda x₂ w₂ z 1 0 = 0 := by
      rw [hL₂_eq z hz, (hII_Mu₂ z hz).2]; dsimp only [y₂]; simp [hW01]
    exact ⟨hF, by linarith, hf, by linarith, by simp [hW10], by simp [hW01], hL01, hL10⟩
  have hEG_pos (z : ℝ²) (hz : z ∈ h.source) : 0 < E₂ z ∧ 0 < G₂ z := by
    have hli := hw₂_tmb.linearIndependent hz
    have hpos (i : Fin 2) : 0 < inner ℝ (w₂ z i) (w₂ z i) := by
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr (hli.ne_zero i))
    exact ⟨hpos 0, hpos 1⟩
  have hMu_diag (z : ℝ²) (hz : z ∈ h.source) :
      μ₀₀ z * E₂ z = -eΩ z ∧ μ₁₁ z * G₂ z = -gΩ z := by
    obtain ⟨hF01, hF10, _, _, _, _, _, _⟩ := hdiag_w₂ z hz
    have hrel := hw₂_tmb.tmbFirstForm_mul_tmbMu_transpose hz
    have h00 := congrFun (congrFun hrel 0) 0
    have h11 := congrFun (congrFun hrel 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Fin.sum_univ_two,
      hF01, hF10, zero_mul, add_zero, zero_add] at h00 h11
    dsimp only [μ₀₀, E₂, eΩ, μ₁₁, G₂, gΩ] at h00 h11 ⊢
    exact ⟨by linarith, by linarith⟩
  have hK₂_eq (z : ℝ²) (hz : z ∈ h.source) :
      tmbRelCurv w₂ z = μ₀₀ z * μ₁₁ z ∧
      tmbRelCurv w₂ z * (E₂ z * G₂ z) = eΩ z * gΩ z := by
    obtain ⟨_, _, _, _, hM01, hM10, _, _⟩ := hdiag_w₂ z hz
    obtain ⟨hmu0, hmu1⟩ := hMu_diag z hz
    have hK : tmbRelCurv w₂ z = μ₀₀ z * μ₁₁ z := by
      rw [tmbRelCurv_def, Matrix.det_fin_two, hM01, hM10]; dsimp [μ₀₀, μ₁₁]; ring
    refine ⟨hK, ?_⟩
    rw [hK]
    calc
      μ₀₀ z * μ₁₁ z * (E₂ z * G₂ z) = (μ₀₀ z * E₂ z) * (μ₁₁ z * G₂ z) := by ring
      _ = (-eΩ z) * (-gΩ z) := by rw [hmu0, hmu1]
      _ = eΩ z * gΩ z := by ring
  have hlam₂_eq (z : ℝ²) (hz : z ∈ h.source) :
      tmbDensity x₂ w₂ z = lam₀₀ z * lam₁₁ z := by
    obtain ⟨_, _, _, _, _, _, hL01, hL10⟩ := hdiag_w₂ z hz
    rw [tmbDensity_def, Matrix.det_fin_two, hL01, hL10]; dsimp [lam₀₀, lam₁₁]; ring
  have hII₂_entries (z : ℝ²) (hz : z ∈ h.source) :
      tmbSurfaceSecondForm x₂ w₂ z 0 0 = lam₀₀ z * eΩ z ∧
      tmbSurfaceSecondForm x₂ w₂ z 0 1 = 0 ∧
      tmbSurfaceSecondForm x₂ w₂ z 1 1 = lam₁₁ z * gΩ z := by
    obtain ⟨_, _, hf01, hf10, _, _, hL01, hL10⟩ := hdiag_w₂ z hz
    rw [(fundamentalForms_decomp hw₂_tmb hz).2]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hf01, hf10, hL01, hL10,
      mul_zero, zero_mul, add_zero, zero_add]
    exact ⟨rfl, trivial, rfl⟩
  have hw_V₁ : IsTangentMovingBaseOn x w V₁ :=
    ⟨hV₁, hw.contDiffOn_surface.mono hV₁U, hw.contDiffOn_base.mono hV₁U,
      fun q hq ↦ hw.2.2.2 q (hV₁U hq)⟩
  obtain ⟨ρ_wl, _, _, hlam_wl_eq, _⟩ :=
    exists_smooth_tmbDensity_ratio_of_normal_pm hwl_tmb hw_V₁
      (fun q hq ↦ Or.inl (hnorm_wl q hq))
  let z₀ := h.symm q₀
  have hz₀_src : z₀ ∈ h.source := h.map_target hq₀_tgt
  have hz₀_eq : h z₀ = q₀ := h.right_inv hq₀_tgt
  have hlam_z₀ : lam₀₀ z₀ * lam₁₁ z₀ = 0 := by
    have hlam_q₀ : tmbDensity x w q₀ = 0 :=
      not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq₀).not.mp
        (fun hd ↦ hd.2 hsing))
    rw [← hlam₂_eq z₀ hz₀_src,
      tmbDensity_tmbPullback hwl_tmb h.open_source hh_cd hh_maps hh_det_ne hz₀_src,
      hz₀_eq, hlam_wl_eq q₀ hq₀V₁, hlam_q₀, mul_zero]
  have hL_z₀_ne : ¬(lam₀₀ z₀ = 0 ∧ lam₁₁ z₀ = 0) := by
    rintro ⟨h00, h11⟩
    obtain ⟨_, _, _, _, _, _, hL01, hL10⟩ := hdiag_w₂ z₀ hz₀_src
    have hL0 : tmbLambda x₂ w₂ z₀ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> assumption
    have hK : IsUnit (jacobianMat h z₀)ᵀ.det := by
      rw [Matrix.det_transpose]; exact (hh_det_ne z₀ hz₀_src).isUnit
    have hpull := tmbLambda_tmbPullback hwl_tmb h.open_source hh_cd hh_maps hh_det_ne hz₀_src
    rw [hL0, hz₀_eq] at hpull
    have hLwl : tmbLambda x wl q₀ = 0 := by
      have hm := congrArg (fun M ↦ ((jacobianMat h z₀)ᵀ)⁻¹ * (M * (jacobianMat h z₀)ᵀ)) hpull
      rw [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_assoc _ ((jacobianMat h z₀)ᵀ)⁻¹ _,
        Matrix.nonsing_inv_mul _ hK, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hK, Matrix.one_mul] at hm
      exact hm.symm
    have hL_q₀ : tmbLambda x w q₀ = 0 := (isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw hq₀).mp
      ((isRankZeroSingularPoint_iff_tmbLambda_eq_zero hwl_tmb hq₀V₁).mpr hLwl)
    exact hrk1.2 ((isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw hq₀).mpr hL_q₀)
  have hE_cd : ContDiffOn ℝ ∞ E₂ h.source := hw₂_tmb.contDiffOn_tmbFirstForm_entry 0 0
  have hG_cd : ContDiffOn ℝ ∞ G₂ h.source := hw₂_tmb.contDiffOn_tmbFirstForm_entry 1 1
  have he_cd : ContDiffOn ℝ ∞ eΩ h.source := hw₂_tmb.contDiffOn_tmbSecondForm_entry 0 0
  have hg_cd : ContDiffOn ℝ ∞ gΩ h.source := hw₂_tmb.contDiffOn_tmbSecondForm_entry 1 1
  have hL00_cd : ContDiffOn ℝ ∞ lam₀₀ h.source := hw₂_tmb.contDiffOn_tmbLambda_entry 0 0
  have hL11_cd : ContDiffOn ℝ ∞ lam₁₁ h.source := hw₂_tmb.contDiffOn_tmbLambda_entry 1 1
  have hbranch (lam_a lam_b mu_a curv_a curv_b : ℝ² → ℝ) (i_a i_b : Fin 2)
      (hlam_ab : ∀ z ∈ h.source, tmbDensity x₂ w₂ z = lam_a z * lam_b z)
      (hK_ab : ∀ z ∈ h.source, tmbRelCurv w₂ z * (E₂ z * G₂ z) = curv_a z * curv_b z)
      (hII_a : ∀ z ∈ h.source, tmbSurfaceSecondForm x₂ w₂ z i_a i_a = lam_a z * curv_a z)
      (hII_b : ∀ z ∈ h.source, tmbSurfaceSecondForm x₂ w₂ z i_b i_b = lam_b z * curv_b z)
      (ha_z₀ : lam_a z₀ = 0) (hb_ne : lam_b z₀ ≠ 0) (ha_val : lam_a z₀ = 1 - l * mu_a z₀)
      (hmu_ne : mu_a z₀ ≠ 0 → curv_a z₀ ≠ 0)
      (hlam_b_cd : ContDiffOn ℝ ∞ lam_b h.source) (hcurv_a_cd : ContDiffOn ℝ ∞ curv_a h.source) :
      ∃ (Z₂ : Set ℝ²) (α₁ α₂ : ℝ² → ℝ), IsOpen Z₂ ∧ z₀ ∈ Z₂ ∧ Z₂ ⊆ h.source ∧
        ContDiffOn ℝ ∞ α₁ Z₂ ∧ ContDiffOn ℝ ∞ α₂ Z₂ ∧
        ∀ z ∈ Z₂, tmbSurfaceSecondForm x₂ w₂ z i_a i_a = α₁ z * tmbDensity x₂ w₂ z ∧
          tmbSurfaceSecondForm x₂ w₂ z i_b i_b = α₂ z * tmbRelCurv w₂ z := by
    have hmu0 : mu_a z₀ ≠ 0 := fun hm ↦ by
      rw [hm, mul_zero, sub_zero] at ha_val; exact one_ne_zero (ha_val.symm.trans ha_z₀)
    have hca0 : curv_a z₀ ≠ 0 := hmu_ne hmu0
    let Z₂ : Set ℝ² := (h.source ∩ lam_b ⁻¹' {0}ᶜ) ∩ (h.source ∩ curv_a ⁻¹' {0}ᶜ)
    have hZ₂_open : IsOpen Z₂ :=
      (hlam_b_cd.continuousOn.isOpen_inter_preimage h.open_source isOpen_compl_singleton).inter
        (hcurv_a_cd.continuousOn.isOpen_inter_preimage h.open_source isOpen_compl_singleton)
    have hZ₂_src : Z₂ ⊆ h.source := fun _ r ↦ r.1.1
    refine ⟨Z₂, fun z ↦ curv_a z / lam_b z, fun z ↦ lam_b z * E₂ z * G₂ z / curv_a z,
      hZ₂_open, ⟨⟨hz₀_src, hb_ne⟩, ⟨hz₀_src, hca0⟩⟩, hZ₂_src,
      (hcurv_a_cd.mono hZ₂_src).div (hlam_b_cd.mono hZ₂_src) (fun _ hr ↦ hr.1.2),
      (((hlam_b_cd.mono hZ₂_src).mul (hE_cd.mono hZ₂_src)).mul
        (hG_cd.mono hZ₂_src)).div (hcurv_a_cd.mono hZ₂_src) (fun _ hr ↦ hr.2.2),
      fun z hz ↦ ⟨?_, ?_⟩⟩
    · have hb_z : lam_b z ≠ 0 := hz.1.2
      rw [hII_a z (hZ₂_src hz), hlam_ab z (hZ₂_src hz)]; field_simp [hb_z]
    · have hca_ne : curv_a z ≠ 0 := hz.2.2
      rw [hII_b z (hZ₂_src hz)]
      have hKprod := hK_ab z (hZ₂_src hz)
      field_simp [hca_ne]; linear_combination -lam_b z * hKprod
  rcases mul_eq_zero.mp hlam_z₀ with h00_z | h11_z
  · obtain ⟨Z₂, α₁, α₂, hZ₂, hz₀Z₂, hZ₂_src, hα₁_cd, hα₂_cd, hfac⟩ :=
      hbranch lam₀₀ lam₁₁ μ₀₀ eΩ gΩ 0 1 hlam₂_eq (fun z hz ↦ (hK₂_eq z hz).2)
        (fun z hz ↦ (hII₂_entries z hz).1) (fun z hz ↦ (hII₂_entries z hz).2.2)
        h00_z (fun h11 ↦ hL_z₀_ne ⟨h00_z, h11⟩)
        (by dsimp [lam₀₀, μ₀₀]; rw [hL₂_eq z₀ hz₀_src]; simp)
        (fun hmu0 he0 ↦ by
          have hr := (hMu_diag z₀ hz₀_src).1; rw [he0, neg_zero] at hr
          exact (mul_eq_zero.mp hr).elim hmu0 (hEG_pos z₀ hz₀_src).1.ne')
        hL11_cd he_cd
    exact ⟨V₁, l, h, Z₂, true, α₁, α₂, hV₁, hq₀V₁, hV₁U, hl0, hwl_tmb, hnorm_wl,
      hq₀_tgt, htgt_V₁, hh_cd, hhsymm_cd, hh_det_pos, hZ₂, hz₀Z₂, hZ₂_src, hα₁_cd, hα₂_cd,
      fun z hz ↦ ⟨(hII₂_entries z (hZ₂_src hz)).2.1, by simp only [↓reduceIte]; exact hfac z hz⟩⟩
  · obtain ⟨Z₂, α₁, α₂, hZ₂, hz₀Z₂, hZ₂_src, hα₁_cd, hα₂_cd, hfac⟩ :=
      hbranch lam₁₁ lam₀₀ μ₁₁ gΩ eΩ 1 0
        (fun z hz ↦ by rw [hlam₂_eq z hz, mul_comm])
        (fun z hz ↦ by rw [(hK₂_eq z hz).2, mul_comm])
        (fun z hz ↦ (hII₂_entries z hz).2.2) (fun z hz ↦ (hII₂_entries z hz).1)
        h11_z (fun h00 ↦ hL_z₀_ne ⟨h00, h11_z⟩)
        (by dsimp [lam₁₁, μ₁₁]; rw [hL₂_eq z₀ hz₀_src]; simp)
        (fun hmu1 hg0 ↦ by
          have hr := (hMu_diag z₀ hz₀_src).2; rw [hg0, neg_zero] at hr
          exact (mul_eq_zero.mp hr).elim hmu1 (hEG_pos z₀ hz₀_src).2.ne')
        hL00_cd hg_cd
    exact ⟨V₁, l, h, Z₂, false, α₁, α₂, hV₁, hq₀V₁, hV₁U, hl0, hwl_tmb, hnorm_wl,
      hq₀_tgt, htgt_V₁, hh_cd, hhsymm_cd, hh_det_pos, hZ₂, hz₀Z₂, hZ₂_src, hα₁_cd, hα₂_cd,
      fun z hz ↦ ⟨(hII₂_entries z (hZ₂_src hz)).2.1,
        by simp only [Bool.false_eq_true, ↓reduceIte]; exact (hfac z hz).symm⟩⟩

private lemma inv_chart_pullback_props {x : ℝ² → ℝ³} {w wl : ℝ² → (Fin 2 → ℝ³)}
    {U V₁ : Set ℝ²} {h : OpenPartialHomeomorph ℝ² ℝ²}
    (hw : IsTangentMovingBaseOn x w U) (hV₁ : IsOpen V₁) (hV₁U : V₁ ⊆ U)
    (hwl_tmb : IsTangentMovingBaseOn x wl V₁)
    (hnorm_wl : ∀ q ∈ V₁, tmbNormal wl q = tmbNormal w q)
    (htgt_V₁ : h.target ⊆ V₁) (hh_cd : ContDiffOn ℝ ∞ h h.source)
    (hhsymm_cd : ContDiffOn ℝ ∞ h.symm h.target)
    (hh_det_pos : ∀ z ∈ h.source, 0 < (jacobianMat h z).det) :
    IsTangentMovingBaseOn x w V₁ ∧
    IsTangentMovingBaseOn (x ∘ h) (tmbPullback wl h) h.source ∧
    (∀ q ∈ h.target, (jacobianMat h.symm q).det ≠ 0) ∧
    (∀ q ∈ h.target,
      tmbSurfaceSecondForm ((x ∘ h) ∘ h.symm) (tmbPullback (tmbPullback wl h) h.symm) q =
        tmbSurfaceSecondForm x (tmbPullback (tmbPullback wl h) h.symm) q) ∧
    (∀ q ∈ h.target,
      tmbDensity ((x ∘ h) ∘ h.symm) (tmbPullback (tmbPullback wl h) h.symm) q =
        tmbDensity x (tmbPullback (tmbPullback wl h) h.symm) q) ∧
    IsTangentMovingBaseOn x (tmbPullback (tmbPullback wl h) h.symm) h.target ∧
    (∀ q ∈ h.target,
      tmbNormal (tmbPullback (tmbPullback wl h) h.symm) q = tmbNormal w q ∨
      tmbNormal (tmbPullback (tmbPullback wl h) h.symm) q = -tmbNormal w q) := by
  have hh_maps : MapsTo h h.source V₁ := fun z hz ↦ htgt_V₁ (h.map_source hz)
  have hh_det_ne : ∀ z ∈ h.source, (jacobianMat h z).det ≠ 0 :=
    fun z hz ↦ (hh_det_pos z hz).ne'
  have hw₂_tmb : IsTangentMovingBaseOn (x ∘ h) (tmbPullback wl h) h.source :=
    tmbPullback_isTangentMovingBaseOn hwl_tmb h.open_source hh_cd hh_maps hh_det_ne
  have hhsymm_det_ne : ∀ q ∈ h.target, (jacobianMat h.symm q).det ≠ 0 := by
    intro q hq
    have hhd : DifferentiableAt ℝ h (h.symm q) :=
      (hh_cd.contDiffAt (h.open_source.mem_nhds (h.map_target hq))).differentiableAt (by simp)
    have hsd : DifferentiableAt ℝ h.symm q :=
      (hhsymm_cd.contDiffAt (h.open_target.mem_nhds hq)).differentiableAt (by simp)
    have hcomp : h ∘ h.symm =ᶠ[𝓝 q] id := by
      filter_upwards [h.open_target.mem_nhds hq] with r hr; exact h.right_inv hr
    have hfd : fderiv ℝ (h ∘ h.symm) q = ContinuousLinearMap.id ℝ ℝ² := by
      rw [hcomp.fderiv_eq, fderiv_id]
    rw [fderiv_comp q hhd hsd] at hfd
    have hfd_lm : (fderiv ℝ h (h.symm q)).toLinearMap.comp (fderiv ℝ h.symm q).toLinearMap =
        LinearMap.id := congrArg ContinuousLinearMap.toLinearMap hfd
    have hmat : jacobianMat h (h.symm q) * jacobianMat h.symm q = 1 := by
      let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      have hm := congrArg (LinearMap.toMatrix B B) hfd_lm
      rw [LinearMap.toMatrix_comp B B B, LinearMap.toMatrix_id] at hm
      exact hm
    have hdet_mul := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
    exact right_ne_zero_of_mul_eq_one hdet_mul
  have hev {q : ℝ²} (hq : q ∈ h.target) : (x ∘ h) ∘ h.symm =ᶠ[𝓝 q] x :=
    Filter.eventually_of_mem (h.open_target.mem_nhds hq) fun r hr ↦ by simp [h.right_inv hr]
  refine ⟨⟨hV₁, hw.contDiffOn_surface.mono hV₁U, hw.contDiffOn_base.mono hV₁U,
      fun q hq ↦ hw.2.2.2 q (hV₁U hq)⟩, hw₂_tmb, hhsymm_det_ne, ?_, ?_, ?_, ?_⟩
  · intro q hq
    ext a b
    change -inner ℝ (ParametricSurface.paramTangent ((x ∘ h) ∘ h.symm) q a) _ =
      -inner ℝ (ParametricSurface.paramTangent x q a) _
    simp only [ParametricSurface.paramTangent_def, (hev hq).fderiv_eq]
  · intro q hq
    simp only [tmbDensity_def, tmbLambda_def, ParametricSurface.paramTangent_def,
      (hev hq).fderiv_eq]
  · have h1 := tmbPullback_isTangentMovingBaseOn hw₂_tmb h.open_target hhsymm_cd
      (fun _ hq ↦ h.map_target hq) hhsymm_det_ne
    have h1_base : ContDiffOn ℝ ∞ (tmbPullback (tmbPullback wl h) h.symm) h.target := h1.2.2.1
    refine ⟨h1.1, hw.contDiffOn_surface.mono (fun _ hq ↦ hV₁U (htgt_V₁ hq)), h1_base,
      fun q hq ↦ ?_⟩
    have hq' := h1.2.2.2 q hq
    simp only [partialU_eq_paramTangent, partialV_eq_paramTangent,
      ParametricSurface.paramTangent_def, (hev hq).fderiv_eq] at hq' ⊢
    exact hq'
  · intro q hq
    have hz_src : h.symm q ∈ h.source := h.map_target hq
    have hdet_pos : 0 < (jacobianMat h (h.symm q)).det := hh_det_pos (h.symm q) hz_src
    have hw₂_n : tmbNormal (tmbPullback wl h) (h.symm q) = tmbNormal w q := by
      rw [tmbNormal_tmbPullback (hh_det_ne (h.symm q) hz_src),
        ite_eq_left_iff.mpr fun hn ↦ absurd hdet_pos hn,
        one_smul, h.right_inv hq, hnorm_wl q (htgt_V₁ hq)]
    rw [tmbNormal_tmbPullback (hhsymm_det_ne q hq), hw₂_n]
    split_ifs
    · exact Or.inl (one_smul _ _)
    · exact Or.inr (neg_one_smul _ _)

/-- Local `O(|λ_Ω|)` bound on `(e, f, g)` from `|K_Ω| ≤ C₀ |λ_Ω|` around any point `q₀ ∈ W` of a
wavefront on `U` with only rank-1 singularities. -/
lemma local_secondForm_bound_from_relCurv_rankOne {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U W : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    (hrk1_all : ∀ q ∈ U ∩ singularSet x, IsRankOneSingularPoint x q)
    (hW_comp : IsCompact W) (hWU : W ⊆ U) {q₀ : ℝ²} (hq₀W : q₀ ∈ W)
    {C₀ : ℝ} (hK_bound : ∀ q ∈ W, |tmbRelCurv w q| ≤ C₀ * |tmbDensity x w q|) :
    ∃ (N : Set ℝ²) (C' : ℝ), IsOpen N ∧ q₀ ∈ N ∧ 0 < C' ∧
      ∀ q ∈ N ∩ W,
        |tmbSurfaceSecondForm x w q 0 0| ≤ C' * |tmbDensity x w q| ∧
        |tmbSurfaceSecondForm x w q 0 1| ≤ C' * |tmbDensity x w q| ∧
        |tmbSurfaceSecondForm x w q 1 1| ≤ C' * |tmbDensity x w q| := by
  have hq₀ : q₀ ∈ U := hWU hq₀W
  by_cases hsing : q₀ ∈ singularSet x
  · obtain ⟨V₁, l, h, Z₂, swapped, α₁, α₂, hV₁, hq₀V₁, hV₁U, _, hwl_tmb, hnorm_wl,
        hq₀_tgt, htgt_V₁, hh_cd, hhsymm_cd, hh_det_pos, hZ₂, hz₀Z₂, hZ₂_src, hα₁_cd, hα₂_cd,
        hII₂_fac⟩ := exists_diagonal_chart_factorization_rankOne hw hf hrk1_all hq₀ hsing
    let wl := fun r i ↦ ParametricSurface.paramTangent (parallelSurface x w l) r i
    let x₂ := x ∘ h
    let w₂ := tmbPullback wl h
    let z₀ := h.symm q₀
    have hz₀_eq : h z₀ = q₀ := h.right_inv hq₀_tgt
    have hh_maps : MapsTo h h.source V₁ := fun z hz ↦ htgt_V₁ (h.map_source hz)
    have hh_det_ne : ∀ z ∈ h.source, (jacobianMat h z).det ≠ 0 :=
      fun z hz ↦ (hh_det_pos z hz).ne'
    obtain ⟨hw_V₁, hw₂_tmb, hhsymm_det_ne, hII_congr, hlam_congr, hw_pull_tmb, hnorm_pull⟩ :=
      inv_chart_pullback_props hw hV₁ hV₁U hwl_tmb hnorm_wl htgt_V₁ hh_cd hhsymm_cd hh_det_pos
    obtain ⟨ρ_wl, _, _, hlam_wl_eq, hK_wl_eq⟩ :=
      exists_smooth_tmbDensity_ratio_of_normal_pm hwl_tmb hw_V₁
        (fun q hq ↦ Or.inl (hnorm_wl q hq))
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
      Metric.isOpen_iff.mp (hV₁.inter h.open_target) q₀ ⟨hq₀V₁, hq₀_tgt⟩
    let K_q₀ := Metric.closedBall q₀ (r₀ / 2) ∩ W
    have hK_q₀_sub : K_q₀ ⊆ V₁ ∩ h.target :=
      fun _ hq ↦ hr₀_sub (Metric.closedBall_subset_ball (half_lt_self hr₀_pos) hq.1)
    have hKwl_bound : ∀ q ∈ K_q₀, |tmbRelCurv wl q| ≤ C₀ * |tmbDensity x wl q| := by
      intro q hq
      rw [hK_wl_eq hnorm_wl q (hK_q₀_sub hq).1, hlam_wl_eq q (hK_q₀_sub hq).1, abs_mul, abs_mul]
      calc
        |ρ_wl q| * |tmbRelCurv w q|
          ≤ |ρ_wl q| * (C₀ * |tmbDensity x w q|) :=
            mul_le_mul_of_nonneg_left (hK_bound q hq.2) (abs_nonneg _)
        _ = C₀ * (|ρ_wl q| * |tmbDensity x w q|) := by ring
    have hopen_z₀ : IsOpen (Z₂ ∩ h ⁻¹' Metric.ball q₀ (r₀ / 2)) :=
      (hh_cd.continuousOn.mono hZ₂_src).isOpen_inter_preimage hZ₂ Metric.isOpen_ball
    have hz₀_in : z₀ ∈ Z₂ ∩ h ⁻¹' Metric.ball q₀ (r₀ / 2) := by
      refine ⟨hz₀Z₂, ?_⟩
      change h z₀ ∈ Metric.ball q₀ (r₀ / 2)
      rw [hz₀_eq]; exact Metric.mem_ball_self (half_pos hr₀_pos)
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hopen_z₀ z₀ hz₀_in
    let B_full := Metric.closedBall z₀ (δ₀ / 2)
    have hB_full_comp : IsCompact B_full := isCompact_closedBall z₀ (δ₀ / 2)
    have hB_full_sub : B_full ⊆ Z₂ ∩ h ⁻¹' Metric.ball q₀ (r₀ / 2) :=
      (Metric.closedBall_subset_ball (half_lt_self hδ₀_pos)).trans hδ₀_sub
    obtain ⟨z₁, _, hmax₁⟩ := hB_full_comp.exists_isMaxOn
      ⟨z₀, Metric.mem_closedBall_self (half_pos hδ₀_pos).le⟩
      (hα₁_cd.continuousOn.norm.mono fun _ hz ↦ (hB_full_sub hz).1)
    obtain ⟨z₂, _, hmax₂⟩ := hB_full_comp.exists_isMaxOn
      ⟨z₀, Metric.mem_closedBall_self (half_pos hδ₀_pos).le⟩
      (hα₂_cd.continuousOn.norm.mono fun _ hz ↦ (hB_full_sub hz).1)
    let M₁ : ℝ := |α₁ z₁| + 1
    let M₂ : ℝ := |α₂ z₂| + 1
    let C₂ : ℝ := max M₁ (M₂ * C₀) + 1
    have hC₂_pos : 0 < C₂ := lt_of_lt_of_le
      (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one)
      (le_trans (le_max_left _ _) (by linarith))
    have hterm_K {z : ℝ²} (hzZ₂ : z ∈ Z₂) (hhz_K : h z ∈ K_q₀) (hα₂_le : |α₂ z| ≤ M₂) :
        |α₂ z * tmbRelCurv w₂ z| ≤ C₂ * |tmbDensity x₂ w₂ z| := by
      have hK_z : |tmbRelCurv w₂ z| ≤ C₀ * |tmbDensity x₂ w₂ z| := by
        rw [tmbRelCurv_tmbPullback hwl_tmb h.open_source hh_cd hh_maps hh_det_ne (hZ₂_src hzZ₂),
          tmbDensity_tmbPullback hwl_tmb h.open_source hh_cd hh_maps hh_det_ne (hZ₂_src hzZ₂)]
        exact hKwl_bound (h z) hhz_K
      rw [abs_mul]
      calc
        |α₂ z| * |tmbRelCurv w₂ z| ≤ M₂ * (C₀ * |tmbDensity x₂ w₂ z|) :=
          mul_le_mul hα₂_le hK_z (abs_nonneg _) (add_nonneg (abs_nonneg _) zero_le_one)
        _ = (M₂ * C₀) * |tmbDensity x₂ w₂ z| := by ring
        _ ≤ C₂ * |tmbDensity x₂ w₂ z| :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (by linarith)) (abs_nonneg _)
    have hterm_lam {z : ℝ²} (hα₁_le : |α₁ z| ≤ M₁) :
        |α₁ z * tmbDensity x₂ w₂ z| ≤ C₂ * |tmbDensity x₂ w₂ z| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hα₁_le (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (by linarith)) (abs_nonneg _))
    have hII₂_bound : ∀ z ∈ B_full ∩ h ⁻¹' W,
        |tmbSurfaceSecondForm x₂ w₂ z 0 0| ≤ C₂ * |tmbDensity x₂ w₂ z| ∧
        |tmbSurfaceSecondForm x₂ w₂ z 0 1| ≤ C₂ * |tmbDensity x₂ w₂ z| ∧
        |tmbSurfaceSecondForm x₂ w₂ z 1 1| ≤ C₂ * |tmbDensity x₂ w₂ z| := by
      intro z hz
      have hzZ₂ : z ∈ Z₂ := (hB_full_sub hz.1).1
      have hhz_K : h z ∈ K_q₀ := ⟨Metric.ball_subset_closedBall (hB_full_sub hz.1).2, hz.2⟩
      have hα₁_le : |α₁ z| ≤ M₁ := by
        have h1 : |α₁ z| ≤ |α₁ z₁| := by
          simpa only [Real.norm_eq_abs] using Set.mem_ofPred.mp (hmax₁ hz.1)
        dsimp [M₁]; linarith
      have hα₂_le : |α₂ z| ≤ M₂ := by
        have h2 : |α₂ z| ≤ |α₂ z₂| := by
          simpa only [Real.norm_eq_abs] using Set.mem_ofPred.mp (hmax₂ hz.1)
        dsimp [M₂]; linarith
      have hf_bd0 : |tmbSurfaceSecondForm x₂ w₂ z 0 1| ≤ C₂ * |tmbDensity x₂ w₂ z| := by
        rw [(hII₂_fac z hzZ₂).1, abs_zero]; exact mul_nonneg hC₂_pos.le (abs_nonneg _)
      have hfac := (hII₂_fac z hzZ₂).2
      cases swapped <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfac
      · exact ⟨hfac.1 ▸ hterm_K hzZ₂ hhz_K hα₂_le, hf_bd0, hfac.2 ▸ hterm_lam hα₁_le⟩
      · exact ⟨hfac.1 ▸ hterm_lam hα₁_le, hf_bd0, hfac.2 ▸ hterm_K hzZ₂ hhz_K hα₂_le⟩
    let N : Set ℝ² := h.target ∩ h.symm ⁻¹' Metric.ball z₀ (δ₀ / 2)
    have hN_open : IsOpen N :=
      hhsymm_cd.continuousOn.isOpen_inter_preimage h.open_target Metric.isOpen_ball
    have hq₀N : q₀ ∈ N := by
      refine ⟨hq₀_tgt, ?_⟩
      change z₀ ∈ Metric.ball z₀ (δ₀ / 2)
      exact Metric.mem_ball_self (half_pos hδ₀_pos)
    let W_q : Set ℝ² := ((fun z ↦ h z) '' B_full) ∩ W
    have hW_q_comp : IsCompact W_q :=
      (hB_full_comp.image_of_continuousOn
        (hh_cd.continuousOn.mono fun _ hz ↦ hZ₂_src (hB_full_sub hz).1)).inter hW_comp
    have hW_q_tgt : W_q ⊆ h.target := by
      rintro q ⟨⟨z, hz_B, rfl⟩, _⟩
      exact h.map_source (hZ₂_src (hB_full_sub hz_B).1)
    have hN_sub_Wq : N ∩ W ⊆ W_q := by
      rintro q ⟨⟨hq_tgt, hq_ball⟩, hqW⟩
      refine ⟨⟨h.symm q, Metric.ball_subset_closedBall hq_ball, h.right_inv hq_tgt⟩, hqW⟩
    obtain ⟨C₃, hC₃_pos, hb_pull⟩ := tmb_reparam_secondForm_bound
      hw₂_tmb h.open_target hhsymm_cd (fun _ hq ↦ h.map_target hq) hhsymm_det_ne hW_q_comp hW_q_tgt
      ⟨C₂, hC₂_pos, fun q hq ↦ by
        obtain ⟨⟨z, hz_B, rfl⟩, hqW⟩ := hq
        rw [h.left_inv (hZ₂_src (hB_full_sub hz_B).1)]
        exact hII₂_bound z ⟨hz_B, hqW⟩⟩
    have hw_tgt : IsTangentMovingBaseOn x w h.target :=
      ⟨h.open_target, hw.contDiffOn_surface.mono fun _ hq ↦ hV₁U (htgt_V₁ hq),
        hw.contDiffOn_base.mono fun _ hq ↦ hV₁U (htgt_V₁ hq),
        fun q hq ↦ hw.2.2.2 q (hV₁U (htgt_V₁ hq))⟩
    obtain ⟨σ, _, hσ_pm, hII_pm⟩ :=
      tmbSurfaceSecondForm_pm_of_normal_pm hw_pull_tmb hw_tgt hnorm_pull
    have hbd_entry (a b : Fin 2)
        (hpull_ab : ∀ q ∈ W_q,
          |tmbSurfaceSecondForm (x₂ ∘ h.symm) (tmbPullback w₂ h.symm) q a b| ≤
            C₃ * |tmbDensity (x₂ ∘ h.symm) (tmbPullback w₂ h.symm) q|) :
        ∃ C_ab > 0, ∀ q ∈ W_q,
          |tmbSurfaceSecondForm x w q a b| ≤ C_ab * |tmbDensity x w q| :=
      tmb_changeOfBasis_bound_of_normal_pm (a := fun q ↦ tmbSurfaceSecondForm x w q a b)
        hw_pull_tmb hw_tgt hnorm_pull hW_q_comp hW_q_tgt
        ⟨C₃, hC₃_pos, fun q hq ↦ by
          have hq3 := hpull_ab q hq
          dsimp only [x₂, w₂, wl] at hq3
          rw [hII_congr q (hW_q_tgt hq), hlam_congr q (hW_q_tgt hq),
            hII_pm q (hW_q_tgt hq) a b, abs_mul] at hq3
          have hσ1 : |σ q| = 1 := by
            rcases hσ_pm q (hW_q_tgt hq) with h1 | h1 <;> simp [h1]
          rwa [hσ1, one_mul] at hq3⟩
    obtain ⟨C₄, hC₄_pos, he_bd⟩ := hbd_entry 0 0 fun q hq ↦ (hb_pull q hq).1
    obtain ⟨C₅, _, hf_bd⟩ := hbd_entry 0 1 fun q hq ↦ (hb_pull q hq).2.1
    obtain ⟨C₆, _, hg_bd⟩ := hbd_entry 1 1 fun q hq ↦ (hb_pull q hq).2.2
    let C' : ℝ := max C₄ (max C₅ C₆)
    have hmono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) {q : ℝ²} :
        c₁ * |tmbDensity x w q| ≤ c₂ * |tmbDensity x w q| :=
      mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    refine ⟨N, C', hN_open, hq₀N, lt_of_lt_of_le hC₄_pos (le_max_left _ _), fun q hq ↦ ?_⟩
    exact ⟨(he_bd q (hN_sub_Wq hq)).trans (hmono (le_max_left _ _)),
      (hf_bd q (hN_sub_Wq hq)).trans (hmono (le_trans (le_max_left _ _) (le_max_right _ _))),
      (hg_bd q (hN_sub_Wq hq)).trans (hmono (le_trans (le_max_right _ _) (le_max_right _ _)))⟩
  · have hlam0_ne : tmbDensity x w q₀ ≠ 0 :=
      (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq₀).mp ⟨hq₀, hsing⟩
    let N : Set ℝ² := {q ∈ U | |tmbDensity x w q₀| / 2 < |tmbDensity x w q|}
    have hN_open : IsOpen N :=
      hw.contDiffOn_tmbDensity.continuousOn.norm.isOpen_inter_preimage hw.isOpen isOpen_Ioi
    have hq₀N : q₀ ∈ N := ⟨hq₀, half_lt_self (abs_pos.mpr hlam0_ne)⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hN_open q₀ hq₀N
    let K_ball := Metric.closedBall q₀ (r / 2)
    have hK_sub : K_ball ⊆ N := (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    let δ : ℝ := |tmbDensity x w q₀| / 2
    have hδ_pos : 0 < δ := half_pos (abs_pos.mpr hlam0_ne)
    have hbd_ij (a b : Fin 2) : ∃ C > 0, ∀ q ∈ Metric.ball q₀ (r / 2),
        |tmbSurfaceSecondForm x w q a b| ≤ C * |tmbDensity x w q| := by
      obtain ⟨q_max, _, hmax⟩ := (isCompact_closedBall q₀ (r / 2)).exists_isMaxOn
        ⟨q₀, Metric.mem_closedBall_self (half_pos hr_pos).le⟩
        ((contDiffOn_tmbSurfaceSecondForm_entry hw a b).continuousOn.norm.mono
          fun _ hz ↦ (hK_sub hz).1)
      let M : ℝ := |tmbSurfaceSecondForm x w q_max a b| + 1
      refine ⟨M / δ, by positivity, fun q hq ↦ ?_⟩
      have hqK : q ∈ K_ball := Metric.ball_subset_closedBall hq
      have hm : |tmbSurfaceSecondForm x w q a b| ≤ |tmbSurfaceSecondForm x w q_max a b| := by
        simpa only [Real.norm_eq_abs] using Set.mem_ofPred.mp (hmax hqK)
      have h2 : M ≤ (M / δ) * |tmbDensity x w q| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
        exact mul_le_mul_of_nonneg_left (hK_sub hqK).2.le (by positivity)
      linarith
    obtain ⟨C₁, _, h1⟩ := hbd_ij 0 0
    obtain ⟨C₂, _, h2⟩ := hbd_ij 0 1
    obtain ⟨C₃, _, h3⟩ := hbd_ij 1 1
    have hmono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) {q : ℝ²} :
        c₁ * |tmbDensity x w q| ≤ c₂ * |tmbDensity x w q| :=
      mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    refine ⟨Metric.ball q₀ (r / 2), max C₁ (max C₂ C₃), Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos hr_pos), by positivity, fun q hq ↦ ?_⟩
    exact ⟨(h1 q hq.1).trans (hmono (le_max_left _ _)),
      (h2 q hq.1).trans (hmono (le_trans (le_max_left _ _) (le_max_right _ _))),
      (h3 q hq.1).trans (hmono (le_trans (le_max_right _ _) (le_max_right _ _)))⟩

/-- Local principal-ideal membership `(e, f, g) ∈ 𝔗_Ω(N)` from `K_Ω ∈ 𝔗_Ω(V₀)` around any point
`q₀ ∈ V₀` of a wavefront on `U` with only rank-1 singularities. -/
lemma local_secondForm_ideal_from_relCurv_rankOne {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U V₀ : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    (hrk1_all : ∀ q ∈ U ∩ singularSet x, IsRankOneSingularPoint x q)
    (hV₀ : IsOpen V₀) {q₀ : ℝ²} (hq₀V₀ : q₀ ∈ V₀) (hV₀U : V₀ ⊆ U)
    (hid_K : InPrincipalIdealOn (tmbRelCurv w) (tmbDensity x w) V₀) :
    ∃ N : Set ℝ², IsOpen N ∧ q₀ ∈ N ∧ N ⊆ V₀ ∧
      InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm x w q 0 0) (tmbDensity x w) N ∧
      InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm x w q 0 1) (tmbDensity x w) N ∧
      InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm x w q 1 1) (tmbDensity x w) N := by
  have hq₀ : q₀ ∈ U := hV₀U hq₀V₀
  by_cases hsing : q₀ ∈ singularSet x
  · obtain ⟨V₁, l, h, Z₂, swapped, α₁, α₂, hV₁, hq₀V₁, hV₁U, _, hwl_tmb, hnorm_wl,
        hq₀_tgt, htgt_V₁, hh_cd, hhsymm_cd, hh_det_pos, hZ₂, hz₀Z₂, hZ₂_src, hα₁_cd, hα₂_cd,
        hII₂_fac⟩ := exists_diagonal_chart_factorization_rankOne hw hf hrk1_all hq₀ hsing
    let wl := fun r i ↦ ParametricSurface.paramTangent (parallelSurface x w l) r i
    let x₂ := x ∘ h
    let w₂ := tmbPullback wl h
    let z₀ := h.symm q₀
    have hz₀_eq : h z₀ = q₀ := h.right_inv hq₀_tgt
    have hh_maps : MapsTo h h.source V₁ := fun z hz ↦ htgt_V₁ (h.map_source hz)
    have hh_det_ne : ∀ z ∈ h.source, (jacobianMat h z).det ≠ 0 :=
      fun z hz ↦ (hh_det_pos z hz).ne'
    obtain ⟨hw_V₁, hw₂_tmb, hhsymm_det_ne, hII_congr, hlam_congr, hw_pull_tmb, hnorm_pull⟩ :=
      inv_chart_pullback_props hw hV₁ hV₁U hwl_tmb hnorm_wl htgt_V₁ hh_cd hhsymm_cd hh_det_pos
    let V₁₀ := V₁ ∩ V₀ ∩ h.target
    obtain ⟨φ₀, hφ₀_cd, hφ₀_eq⟩ := hid_K
    obtain ⟨ρ_wl, _, _, hlam_wl_eq, hK_wl_eq⟩ :=
      exists_smooth_tmbDensity_ratio_of_normal_pm hwl_tmb hw_V₁
        (fun q hq ↦ Or.inl (hnorm_wl q hq))
    have hφ₁_eq (q : ℝ²) (hq : q ∈ V₁₀) : tmbRelCurv wl q = φ₀ q * tmbDensity x wl q := by
      rw [hK_wl_eq hnorm_wl q hq.1.1, hφ₀_eq q hq.1.2, hlam_wl_eq q hq.1.1]; ring
    let Z₃ : Set ℝ² := Z₂ ∩ h ⁻¹' V₁₀
    have hZ₃_src : Z₃ ⊆ h.source := fun (_ : ℝ²) (hz : _ ∈ Z₃) ↦ hZ₂_src hz.1
    have hZ₃_open : IsOpen Z₃ :=
      (hh_cd.continuousOn.mono hZ₂_src).isOpen_inter_preimage hZ₂
        ((hV₁.inter hV₀).inter h.open_target)
    have hz₀Z₃ : z₀ ∈ Z₃ := by
      refine ⟨hz₀Z₂, ?_⟩
      change h z₀ ∈ V₁₀
      rw [hz₀_eq]; exact ⟨⟨hq₀V₁, hq₀V₀⟩, hq₀_tgt⟩
    have hK₂_id (z : ℝ²) (hz : z ∈ Z₃) :
        tmbRelCurv w₂ z = φ₀ (h z) * tmbDensity x₂ w₂ z := by
      dsimp only [w₂, x₂, wl]
      rw [tmbRelCurv_tmbPullback hwl_tmb h.open_source hh_cd hh_maps hh_det_ne (hZ₃_src hz),
        tmbDensity_tmbPullback hwl_tmb h.open_source hh_cd hh_maps hh_det_ne (hZ₃_src hz),
        hφ₁_eq (h z) hz.2]
    have hφ₁h_cd : ContDiffOn ℝ ∞ (fun z ↦ φ₀ (h z)) Z₃ :=
      (hφ₀_cd.mono fun (_ : ℝ²) (hr : _ ∈ V₁₀) ↦ hr.1.2).comp (hh_cd.mono hZ₃_src)
        (fun (_ : ℝ²) (hz : _ ∈ Z₃) ↦ hz.2)
    have hterm_K_id {f : ℝ² → ℝ} (hf : ∀ z ∈ Z₃, f z = α₂ z * tmbRelCurv w₂ z) :
        InPrincipalIdealOn f (tmbDensity x₂ w₂) Z₃ :=
      ⟨fun z ↦ α₂ z * φ₀ (h z),
        (hα₂_cd.mono (fun (_ : ℝ²) (hz : _ ∈ Z₃) ↦ hz.1)).mul hφ₁h_cd,
        fun z hz ↦ by rw [hf z hz, hK₂_id z hz]; ring⟩
    have hterm_lam_id {f : ℝ² → ℝ} (hf : ∀ z ∈ Z₃, f z = α₁ z * tmbDensity x₂ w₂ z) :
        InPrincipalIdealOn f (tmbDensity x₂ w₂) Z₃ :=
      ⟨fun z ↦ α₁ z, hα₁_cd.mono (fun (_ : ℝ²) (hz : _ ∈ Z₃) ↦ hz.1), fun z hz ↦ hf z hz⟩
    have hid_II₂ :
        InPrincipalIdealOn (fun z ↦ tmbSurfaceSecondForm x₂ w₂ z 0 0) (tmbDensity x₂ w₂) Z₃ ∧
        InPrincipalIdealOn (fun z ↦ tmbSurfaceSecondForm x₂ w₂ z 0 1) (tmbDensity x₂ w₂) Z₃ ∧
        InPrincipalIdealOn (fun z ↦ tmbSurfaceSecondForm x₂ w₂ z 1 1) (tmbDensity x₂ w₂) Z₃ := by
      have hf_id : InPrincipalIdealOn (fun z ↦ tmbSurfaceSecondForm x₂ w₂ z 0 1)
          (tmbDensity x₂ w₂) Z₃ :=
        ⟨fun _ ↦ 0, contDiffOn_const, fun z hz ↦ by dsimp only; rw [(hII₂_fac z hz.1).1, zero_mul]⟩
      have hfac (z : ℝ²) (hz : z ∈ Z₃) := (hII₂_fac z hz.1).2
      cases swapped <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfac
      · exact ⟨hterm_K_id fun z hz ↦ (hfac z hz).1, hf_id, hterm_lam_id fun z hz ↦ (hfac z hz).2⟩
      · exact ⟨hterm_lam_id fun z hz ↦ (hfac z hz).1, hf_id, hterm_K_id fun z hz ↦ (hfac z hz).2⟩
    let N : Set ℝ² := h.target ∩ h.symm ⁻¹' Z₃
    have hN_open : IsOpen N :=
      hhsymm_cd.continuousOn.isOpen_inter_preimage h.open_target hZ₃_open
    have hq₀N : q₀ ∈ N := ⟨hq₀_tgt, hz₀Z₃⟩
    have hNV₀ : N ⊆ V₀ := by
      intro q hq
      have h1 : h (h.symm q) ∈ V₀ := hq.2.2.1.2
      rwa [h.right_inv hq.1] at h1
    have hNU : N ⊆ U := fun _ hq ↦ hV₀U (hNV₀ hq)
    have hN_tgt : N ⊆ h.target := fun _ hq ↦ hq.1
    have hw₂_Z₃ : IsTangentMovingBaseOn x₂ w₂ Z₃ :=
      ⟨hZ₃_open, hw₂_tmb.contDiffOn_surface.mono hZ₃_src,
        hw₂_tmb.contDiffOn_base.mono hZ₃_src, fun z hz ↦ hw₂_tmb.2.2.2 z (hZ₃_src hz)⟩
    obtain ⟨he_p, hf_p, hg_p⟩ := inPrincipalIdealOn_tmb_reparam_secondForm
      hw₂_Z₃ hN_open (hhsymm_cd.mono hN_tgt) (fun (_ : ℝ²) (hq : _ ∈ N) ↦ hq.2)
      (fun q hq ↦ hhsymm_det_ne q hq.1) hid_II₂
    have hw_N : IsTangentMovingBaseOn x w N :=
      ⟨hN_open, hw.contDiffOn_surface.mono hNU, hw.contDiffOn_base.mono hNU,
        fun q hq ↦ hw.2.2.2 q (hNU hq)⟩
    have hw_pull_N : IsTangentMovingBaseOn x (tmbPullback w₂ h.symm) N :=
      ⟨hN_open, hw_pull_tmb.contDiffOn_surface.mono hN_tgt,
        hw_pull_tmb.contDiffOn_base.mono hN_tgt,
        fun q hq ↦ hw_pull_tmb.2.2.2 q (hN_tgt hq)⟩
    obtain ⟨σ, hσ_cd, hσ_pm, hII_pm⟩ :=
      tmbSurfaceSecondForm_pm_of_normal_pm hw_pull_N hw_N
        (fun q hq ↦ hnorm_pull q (hN_tgt hq))
    have hid_entry (a b : Fin 2)
        (hp_ab : InPrincipalIdealOn
          (fun q ↦ tmbSurfaceSecondForm (x₂ ∘ h.symm) (tmbPullback w₂ h.symm) q a b)
          (tmbDensity (x₂ ∘ h.symm) (tmbPullback w₂ h.symm)) N) :
        InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm x w q a b) (tmbDensity x w) N := by
      obtain ⟨φ, hφ_cd, hφ_eq⟩ := hp_ab
      have h_ab : InPrincipalIdealOn
          (fun q ↦ tmbSurfaceSecondForm x (tmbPullback w₂ h.symm) q a b)
          (tmbDensity x (tmbPullback w₂ h.symm)) N :=
        ⟨φ, hφ_cd, fun q hq ↦ by
          have hq_eq := hφ_eq q hq
          dsimp only [x₂, w₂, wl] at hq_eq ⊢
          rwa [hII_congr q (hN_tgt hq), hlam_congr q (hN_tgt hq)] at hq_eq⟩
      obtain ⟨φ', hφ'_cd, hφ'_eq⟩ := (inPrincipalIdealOn_tmbDensity_iff_of_normal_pm
        (a := fun q ↦ tmbSurfaceSecondForm x (tmbPullback w₂ h.symm) q a b) hw_pull_N hw_N
        (fun q hq ↦ hnorm_pull q (hN_tgt hq)) Subset.rfl).mp h_ab
      refine ⟨fun q ↦ σ q * φ' q, hσ_cd.mul hφ'_cd, fun q hq ↦ ?_⟩
      have hσ2 : σ q * σ q = 1 := by rcases hσ_pm q hq with h1 | h1 <;> simp [h1]
      have hq_eq' := hφ'_eq q hq
      dsimp only at hq_eq'
      have h1 : σ q * tmbSurfaceSecondForm x (tmbPullback w₂ h.symm) q a b =
          (σ q * φ' q) * tmbDensity x w q := by rw [hq_eq']; ring
      rw [hII_pm q hq a b, ← mul_assoc, hσ2, one_mul] at h1
      exact h1
    exact ⟨N, hN_open, hq₀N, hNV₀, hid_entry 0 0 he_p, hid_entry 0 1 hf_p, hid_entry 1 1 hg_p⟩
  · have hlam0_ne : tmbDensity x w q₀ ≠ 0 :=
      (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq₀).mp ⟨hq₀, hsing⟩
    let N : Set ℝ² := {q ∈ U | |tmbDensity x w q₀| / 2 < |tmbDensity x w q|}
    have hN_open : IsOpen N :=
      hw.contDiffOn_tmbDensity.continuousOn.norm.isOpen_inter_preimage hw.isOpen isOpen_Ioi
    have hq₀N : q₀ ∈ N := ⟨hq₀, half_lt_self (abs_pos.mpr hlam0_ne)⟩
    have hlam_ne_N : ∀ q ∈ N, tmbDensity x w q ≠ 0 := fun q hq h0 ↦ by
      have hlt := hq.2; rw [h0, abs_zero] at hlt; linarith [abs_pos.mpr hlam0_ne]
    have hid_ij (a b : Fin 2) :
        InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm x w q a b) (tmbDensity x w) (N ∩ V₀) :=
      ⟨fun q ↦ tmbSurfaceSecondForm x w q a b / tmbDensity x w q,
        ((contDiffOn_tmbSurfaceSecondForm_entry hw a b).mono
          (fun (_ : ℝ²) (hq : _ ∈ N ∩ V₀) ↦ hq.1.1)).div
          (hw.contDiffOn_tmbDensity.mono (fun (_ : ℝ²) (hq : _ ∈ N ∩ V₀) ↦ hq.1.1))
          (fun q hq ↦ hlam_ne_N q hq.1),
        fun q hq ↦ (div_mul_cancel₀ _ (hlam_ne_N q hq.1)).symm⟩
    exact ⟨N ∩ V₀, hN_open.inter hV₀, ⟨hq₀N, hq₀V₀⟩, fun _ hq ↦ hq.2,
      hid_ij 0 0, hid_ij 0 1, hid_ij 1 1⟩

/-- Determinant identity `det(II) = K_Ω · det(I_Ω) · λ_Ω` on `U`. -/
lemma det_tmbSurfaceSecondForm_eq {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    (tmbSurfaceSecondForm x w q).det =
      tmbRelCurv w q * (tmbFirstForm w q).det * tmbDensity x w q := by
  rw [(fundamentalForms_decomp hw hq).2, Matrix.det_mul, ← tmbDensity_def]
  have hd_ne : (tmbFirstForm w q).det ≠ 0 := (hw.tmbFirstForm_posDef hq).det_pos.ne'
  have hIIΩ_det : (tmbSecondForm w q).det = tmbRelCurv w q * (tmbFirstForm w q).det := by
    rw [tmbRelCurv_def, tmbMu_def, Matrix.det_mul, Matrix.det_neg, Fintype.card_fin,
      Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    field_simp [hd_ne]
  rw [hIIΩ_det]; ring

end Papers.arxiv_2011_09511
