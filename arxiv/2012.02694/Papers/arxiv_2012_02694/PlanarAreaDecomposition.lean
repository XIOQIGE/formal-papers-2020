module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Timsit, "Moduli of Legendrian
   foliations and quadratic differentials in the Heisenberg group", arXiv:2012.02694,
   https://arxiv.org/abs/2012.02694, DOI: https://doi.org/10.2140/pjm.2021.314.233. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02694.PlanarModulus

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Planar Area Decomposition and Abel-Dini Series Estimates

Formalization of the planar Jacobian and area decomposition in Section 2.1 of Robin Timsit,
*Moduli of Legendrian foliations and quadratic differentials in the Heisenberg group*
(`arXiv:2012.02694`), together with sublevel measurability and Abel-Dini series estimates reused
across the planar and Heisenberg foliation-modulus theorems:

1. **Planar Jacobian and area decomposition**: `planarJacobian`, `planarJacobian_eq_im`,
   `planarJacobian_ne_zero_of_mem_source`, `planar_area_decomposition_iff_remark`,
   `exists_planar_area_decomposition`.
2. **Sublevel measurability and Abel-Dini series lemmas**: `measurable_domRestrict_congr`,
   `measurableSet_sublevel_of_continuousOn`, `abel_dini_sq_tsum_le_one`,
   `abel_dini_pow_four_tsum_le_one`, `abel_dini_tsum_eq_top`.

## Main declarations

* `Papers.arxiv_2012_02694.planarJacobian`,
  `Papers.arxiv_2012_02694.planarJacobian_eq_im`,
  `Papers.arxiv_2012_02694.planarJacobian_ne_zero_of_mem_source`,
  `Papers.arxiv_2012_02694.planar_area_decomposition_iff_remark`,
  `Papers.arxiv_2012_02694.exists_planar_area_decomposition`.
* `Papers.arxiv_2012_02694.measurable_domRestrict_congr`,
  `Papers.arxiv_2012_02694.measurableSet_sublevel_of_continuousOn`,
  `Papers.arxiv_2012_02694.abel_dini_sq_tsum_le_one`,
  `Papers.arxiv_2012_02694.abel_dini_pow_four_tsum_le_one`,
  `Papers.arxiv_2012_02694.abel_dini_tsum_eq_top`.

## Source correspondence

* `main.tex`: , , ,
   (lines 274–295, 319–347).

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2012_02694

open Complex Filter Function MeasureTheory Metric Set Topology
  TauCeti.RiemannSurface TauCeti.RiemannSurface.QuadraticDifferential
open scoped ComplexConjugate ENNReal Manifold NNReal Real

/-! ### Area decomposition (Lemma 1 & Remark 1) -/

/-- The real Jacobian determinant `J_Φ(s, p)` of `Φ : ℝ × ℝ → ℂ`. -/
def planarJacobian (Φ : ℝ × ℝ → ℂ) (sp : ℝ × ℝ) : ℝ :=
  ((fderiv ℝ (Complex.equivRealProdCLM ∘ Φ) sp).toLinearMap).det

/-- Definitional unfolding of `planarJacobian`. -/
theorem planarJacobian_def (Φ : ℝ × ℝ → ℂ) (sp : ℝ × ℝ) :
    planarJacobian Φ sp = ((fderiv ℝ (Complex.equivRealProdCLM ∘ Φ) sp).toLinearMap).det := rfl

private lemma hasDerivAt_prodMk_left_real (s p : ℝ) : HasDerivAt (fun τ : ℝ ↦ (τ, p)) (1, 0) s :=
  (hasDerivAt_id s).prodMk (hasDerivAt_const s p)

private lemma hasDerivAt_prodMk_right_real (s p : ℝ) : HasDerivAt (fun r : ℝ ↦ (s, r)) (0, 1) p :=
  (hasDerivAt_const p s).prodMk (hasDerivAt_id p)

/-- Imaginary-part formula `J_Φ(s, p) = Im(conj(∂_s Φ(s, p)) * ∂_p Φ(s, p))`. -/
theorem planarJacobian_eq_im {Φ : ℝ × ℝ → ℂ} {s p : ℝ} (hΦ : DifferentiableAt ℝ Φ (s, p)) :
    planarJacobian Φ (s, p) =
      (star (deriv (fun τ ↦ Φ (τ, p)) s) * deriv (fun r ↦ Φ (s, r)) p).im := by
  have hcomp : HasFDerivAt (Complex.equivRealProdCLM ∘ Φ)
      ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp (fderiv ℝ Φ (s, p))) (s, p) :=
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt.comp (s, p) hΦ.hasFDerivAt
  have hds : deriv (fun τ ↦ Φ (τ, p)) s = fderiv ℝ Φ (s, p) (1, 0) :=
    (hΦ.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prodMk_left_real s p)).deriv
  have hdp : deriv (fun r ↦ Φ (s, r)) p = fderiv ℝ Φ (s, p) (0, 1) :=
    (hΦ.hasFDerivAt.comp_hasDerivAt p (hasDerivAt_prodMk_right_real s p)).deriv
  rw [planarJacobian_def, hcomp.fderiv, hds, hdp]
  set M := ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp (fderiv ℝ Φ (s, p))).toLinearMap
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ := LinearEquiv.finTwoArrow ℝ ℝ
  have hdet : M.det = (e.symm.toLinearMap ∘ₗ M ∘ₗ e.toLinearMap).det := by
    simpa [LinearEquiv.conj_apply] using (LinearMap.det_conj M e.symm).symm
  rw [hdet, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  have he0 : e (Pi.single 0 1) = (1, 0) := by ext <;> simp [e]
  have he1 : e (Pi.single 1 1) = (0, 1) := by ext <;> simp [e]
  have h00 : (LinearMap.toMatrix' (e.symm.toLinearMap ∘ₗ M ∘ₗ e.toLinearMap)) 0 0 =
      ((fderiv ℝ Φ (s, p)) (1, 0)).re := by
    change (e.symm (M (e (Pi.single 0 1)))) 0 = _; rw [he0]; rfl
  have h11 : (LinearMap.toMatrix' (e.symm.toLinearMap ∘ₗ M ∘ₗ e.toLinearMap)) 1 1 =
      ((fderiv ℝ Φ (s, p)) (0, 1)).im := by
    change (e.symm (M (e (Pi.single 1 1)))) 1 = _; rw [he1]; rfl
  have h01 : (LinearMap.toMatrix' (e.symm.toLinearMap ∘ₗ M ∘ₗ e.toLinearMap)) 0 1 =
      ((fderiv ℝ Φ (s, p)) (0, 1)).re := by
    change (e.symm (M (e (Pi.single 1 1)))) 0 = _; rw [he1]; rfl
  have h10 : (LinearMap.toMatrix' (e.symm.toLinearMap ∘ₗ M ∘ₗ e.toLinearMap)) 1 0 =
      ((fderiv ℝ Φ (s, p)) (1, 0)).im := by
    change (e.symm (M (e (Pi.single 0 1)))) 1 = _; rw [he0]; rfl
  rw [h00, h11, h01, h10, star_def, mul_im, conj_re, conj_im]; ring

private theorem contDiffAt_partialDiffeomorph {n : WithTop ℕ∞}
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ n) {sp : ℝ × ℝ}
    (hsp : sp ∈ Φ.source) : ContDiffAt ℝ n Φ sp :=
  (contMDiffOn_iff_contDiffOn.mp Φ.contMDiffOn).contDiffAt (Φ.open_source.mem_nhds hsp)

private theorem contDiffAt_partialDiffeomorph_symm {n : WithTop ℕ∞}
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ n) {z : ℂ}
    (hz : z ∈ Φ.target) : ContDiffAt ℝ n Φ.symm z :=
  (contMDiffOn_iff_contDiffOn.mp Φ.symm.contMDiffOn).contDiffAt (Φ.open_target.mem_nhds hz)

/-- For any `C^n` partial diffeomorphism `Φ` (`n ≠ 0`) between `ℝ × ℝ` and `ℂ`, the Jacobian
determinant `planarJacobian Φ sp` is nonzero at every `sp ∈ Φ.source`. -/
theorem planarJacobian_ne_zero_of_mem_source {n : WithTop ℕ∞} (hn : n ≠ 0)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ n) {sp : ℝ × ℝ}
    (hsp : sp ∈ Φ.source) : planarJacobian Φ sp ≠ 0 := by
  have hΦ := (contDiffAt_partialDiffeomorph Φ hsp).differentiableAt hn
  have hΨ := (contDiffAt_partialDiffeomorph_symm Φ (Φ.map_source hsp)).differentiableAt hn
  set F := Complex.equivRealProdCLM ∘ Φ; set G := Φ.symm ∘ Complex.equivRealProdCLM.symm
  have hF : DifferentiableAt ℝ F sp :=
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).differentiableAt.comp sp hΦ
  have hG : DifferentiableAt ℝ G (F sp) :=
    hΨ.comp (F sp) (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).differentiableAt
  have hev : G ∘ F =ᶠ[𝓝 sp] id := by
    filter_upwards [Φ.open_source.mem_nhds hsp] with x hx
    change Φ.symm (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (Φ x))) = x
    rw [Complex.equivRealProdCLM.symm_apply_apply]; exact Φ.left_inv hx
  have hid : (fderiv ℝ G (F sp)).comp (fderiv ℝ F sp) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [← fderiv_comp sp hG hF, hev.fderiv_eq, fderiv_id]
  have hdet := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L.toLinearMap.det) hid
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at hdet
  have h1 : ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).toLinearMap).det = 1 := LinearMap.det_id
  rw [h1] at hdet; exact right_ne_zero_of_mul_eq_one hdet

/-- **Algebraic equivalence of the planar area-decomposition identities** along a horizontal
trajectory. -/
theorem planar_area_decomposition_iff_remark {I : Set ℝ} {Φ : ℝ × ℝ → ℂ}
    {q : QuadraticDifferential ℂ} {s p : ℝ} (hs : s ∈ I)
    (hγ : IsPlanarHorizontalTrajectoryOn q I (fun τ ↦ Φ (τ, p))) (lam : ℝ → ℝ) :
    ‖planarCoeff q (Φ (s, p))‖ * planarJacobian Φ (s, p) =
        √‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖ * lam p ↔
      √((planarCoeff q (Φ (s, p)) * (deriv (fun τ ↦ Φ (τ, p)) s) ^ 2).re) *
          planarJacobian Φ (s, p) =
        lam p * ‖deriv (fun τ ↦ Φ (τ, p)) s‖ ^ 2 := by
  obtain ⟨hd_ne, hq_ne⟩ := hγ.deriv_ne_zero_and_planarCoeff_ne_zero hs
  have hsq_pos : 0 < √‖planarCoeff q (Φ (s, p))‖ :=
    Real.sqrt_pos.mpr (norm_pos_iff.mpr hq_ne)
  have hd_pos : 0 < ‖deriv (fun τ ↦ Φ (τ, p)) s‖ := norm_pos_iff.mpr hd_ne
  rw [hγ.sqrt_re_planarCoeff_mul_deriv_sq hs]
  constructor
  · intro h
    have h1 : √‖planarCoeff q (Φ (s, p))‖ *
        (√‖planarCoeff q (Φ (s, p))‖ * planarJacobian Φ (s, p)) =
        √‖planarCoeff q (Φ (s, p))‖ * (‖deriv (fun τ ↦ Φ (τ, p)) s‖ * lam p) := by
      rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]; linarith
    have h2 := mul_left_cancel₀ hsq_pos.ne' h1; nlinarith
  · intro h
    have h1 : ‖deriv (fun τ ↦ Φ (τ, p)) s‖ *
        (√‖planarCoeff q (Φ (s, p))‖ * planarJacobian Φ (s, p)) =
        ‖deriv (fun τ ↦ Φ (τ, p)) s‖ * (lam p * ‖deriv (fun τ ↦ Φ (τ, p)) s‖) := by linarith
    have h2 := mul_left_cancel₀ hd_pos.ne' h1
    calc ‖planarCoeff q (Φ (s, p))‖ * planarJacobian Φ (s, p)
        = √‖planarCoeff q (Φ (s, p))‖ *
            (√‖planarCoeff q (Φ (s, p))‖ * planarJacobian Φ (s, p)) := by
            rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      _ = √‖planarCoeff q (Φ (s, p))‖ * (lam p * ‖deriv (fun τ ↦ Φ (τ, p)) s‖) := by rw [h2]
      _ = √‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖ * lam p := by ring

/-- **Planar area decomposition along a horizontal-trajectory foliation**: for a `C^2` foliation
diffeomorphism
`Φ : I × J → U` whose leaves `s ↦ Φ(s, p)` are horizontal trajectories of a holomorphic quadratic
differential `q` on `U`, there exists a continuous nonvanishing function `lam : ℝ → ℝ` on `J`
factoring `‖planarCoeff q (Φ(s, p))‖ * J_Φ(s, p)` as `√‖planarCoeff q (Φ(s, p))‖ * ‖∂_s Φ‖ * lam p`.
-/
theorem exists_planar_area_decomposition {I J : Set ℝ} {U : Set ℂ}
    (hI_open : IsOpen I) (hI_ord : OrdConnected I) (hI_ne : I.Nonempty) (hJ_open : IsOpen J)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ 2)
    (hsrc : Φ.source = I ×ˢ J) (htgt : Φ.target = U)
    {q : QuadraticDifferential ℂ} (hq : ∀ z ∈ U, q.HolomorphicAt z)
    (hΓ : ∀ p ∈ J, IsPlanarHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p))) :
    ∃ lam : ℝ → ℝ, ContinuousOn lam J ∧ (∀ p ∈ J, lam p ≠ 0) ∧
      (∀ s ∈ I, ∀ p ∈ J,
        ‖planarCoeff q (Φ (s, p))‖ * planarJacobian Φ (s, p) =
          √‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖ * lam p) ∧
      (∀ s ∈ I, ∀ p ∈ J,
        √((planarCoeff q (Φ (s, p)) * (deriv (fun τ ↦ Φ (τ, p)) s) ^ 2).re) *
            planarJacobian Φ (s, p) =
          lam p * ‖deriv (fun τ ↦ Φ (τ, p)) s‖ ^ 2) := by
  have hU_open : IsOpen U := htgt ▸ Φ.open_target
  have hq_diff : DifferentiableOn ℂ (planarCoeff q) U :=
    (forall_holomorphicAt_iff_diffOn_planarCoeff hU_open).mp hq
  have hΦ_c2 : ∀ sp ∈ I ×ˢ J, ContDiffAt ℝ 2 Φ sp := fun sp hsp ↦
    contDiffAt_partialDiffeomorph Φ (hsrc ▸ hsp)
  have hΦ_mem : ∀ sp ∈ I ×ˢ J, Φ sp ∈ U := fun sp hsp ↦ htgt ▸ Φ.map_source (hsrc ▸ hsp)
  let Φs : ℝ × ℝ → ℂ := fun sp ↦ fderiv ℝ Φ sp (1, 0)
  let Φp : ℝ × ℝ → ℂ := fun sp ↦ fderiv ℝ Φ sp (0, 1)
  have hΦs_eq : ∀ s ∈ I, ∀ p ∈ J, deriv (fun τ ↦ Φ (τ, p)) s = Φs (s, p) := fun s hs p hp ↦
    (((hΦ_c2 (s, p) ⟨hs, hp⟩).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_prodMk_left_real s p)).deriv
  have hΦp_eq : ∀ s ∈ I, ∀ p ∈ J, deriv (fun r ↦ Φ (s, r)) p = Φp (s, p) := fun s hs p hp ↦
    (((hΦ_c2 (s, p) ⟨hs, hp⟩).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p
      (hasDerivAt_prodMk_right_real s p)).deriv
  have hΦs_c1 : ∀ sp ∈ I ×ˢ J, ContDiffAt ℝ 1 Φs sp := fun sp hsp ↦
    ((hΦ_c2 sp hsp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hΦp_c1 : ∀ sp ∈ I ×ˢ J, ContDiffAt ℝ 1 Φp sp := fun sp hsp ↦
    ((hΦ_c2 sp hsp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  let g : ℝ × ℝ → ℝ := fun sp ↦ (planarCoeff q (Φ sp) * (Φs sp) ^ 2).re
  let μ : ℝ × ℝ → ℝ := fun sp ↦ √(g sp)
  have hq_smooth : ContDiffOn ℝ 1 (planarCoeff q) U :=
    ((hq_diff.contDiffOn hU_open).restrict_scalars ℝ)
  have hg_c1 : ∀ sp ∈ I ×ˢ J, ContDiffAt ℝ 1 g sp := fun sp hsp ↦ by
    have h1 : ContDiffAt ℝ 1 (fun x ↦ planarCoeff q (Φ x)) sp :=
      (hq_smooth.contDiffAt (hU_open.mem_nhds (hΦ_mem sp hsp))).comp sp
        ((hΦ_c2 sp hsp).of_le (by norm_num))
    exact Complex.reCLM.contDiff.contDiffAt.comp sp (h1.mul ((hΦs_c1 sp hsp).pow 2))
  have hg_pos : ∀ s ∈ I, ∀ p ∈ J, 0 < g (s, p) := fun s hs p hp ↦ by
    dsimp only [g]; rw [← hΦs_eq s hs p hp]
    exact (isPlanarHorizontalTrajectoryOn_iff_planarCoeff.mp (hΓ p hp)).2 s hs |>.2
  have hμ_c1 : ∀ s ∈ I, ∀ p ∈ J, ContDiffAt ℝ 1 μ (s, p) := fun s hs p hp ↦
    (hg_c1 (s, p) ⟨hs, hp⟩).sqrt (hg_pos s hs p hp).ne'
  have hμ_sq : ∀ s ∈ I, ∀ p ∈ J,
      ((μ (s, p) : ℂ) ^ 2) = planarCoeff q (Φ (s, p)) * (Φs (s, p)) ^ 2 := fun s hs p hp ↦ by
    obtain ⟨him, hre⟩ := (isPlanarHorizontalTrajectoryOn_iff_planarCoeff.mp (hΓ p hp)).2 s hs
    rw [hΦs_eq s hs p hp] at him hre
    exact Complex.ext
      (by dsimp only [μ, g]; rw [← Complex.ofReal_pow, Complex.ofReal_re, Real.sq_sqrt hre.le])
      (by rw [← Complex.ofReal_pow, Complex.ofReal_im, him])
  have hderiv_ratio : ∀ p ∈ J, ∀ s ∈ I,
      HasDerivAt (fun τ ↦ ((μ (τ, p) : ℂ) * Φp (τ, p) / Φs (τ, p)).im) 0 s := by
    intro p hp s hs; have hsp : (s, p) ∈ I ×ˢ J := ⟨hs, hp⟩
    have hΦ_diff : DifferentiableAt ℝ Φ (s, p) := (hΦ_c2 (s, p) hsp).differentiableAt (by norm_num)
    have hΦs_ne : Φs (s, p) ≠ 0 := by
      rw [← hΦs_eq s hs p hp]; exact ((hΓ p hp).deriv_ne_zero_and_planarCoeff_ne_zero hs).1
    have hq_at : HasDerivAt (planarCoeff q) (deriv (planarCoeff q) (Φ (s, p))) (Φ (s, p)) :=
      (hq_diff.differentiableAt (hU_open.mem_nhds (hΦ_mem (s, p) hsp))).hasDerivAt
    have hqs : HasDerivAt (fun τ ↦ planarCoeff q (Φ (τ, p)))
        (deriv (planarCoeff q) (Φ (s, p)) * Φs (s, p)) s := by
      have h1 := hq_at.scomp s
        (hΦ_diff.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prodMk_left_real s p))
      rw [smul_eq_mul, mul_comm] at h1; exact h1
    have hqp : HasDerivAt (fun r ↦ planarCoeff q (Φ (s, r)))
        (deriv (planarCoeff q) (Φ (s, p)) * Φp (s, p)) p := by
      have h1 := hq_at.scomp p
        (hΦ_diff.hasFDerivAt.comp_hasDerivAt p (hasDerivAt_prodMk_right_real s p))
      rw [smul_eq_mul, mul_comm] at h1; exact h1
    set Φss := fderiv ℝ Φs (s, p) (1, 0); set Φsp := fderiv ℝ Φp (s, p) (1, 0)
    set Φps := fderiv ℝ Φs (s, p) (0, 1)
    have h_symm : Φps = Φsp := by
      have h2 := (hΦ_c2 (s, p) hsp).isSymmSndFDerivAt (by simp)
      have hdΦ : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (s, p)) (s, p) :=
        ((hΦ_c2 (s, p) hsp).fderiv_right (m := 1) (by norm_num)).differentiableAt
          (by norm_num) |>.hasFDerivAt
      have hdΦs := ((ContinuousLinearMap.apply ℝ ℂ (1, 0)).hasFDerivAt.comp (s, p) hdΦ).fderiv
      have hdΦp := ((ContinuousLinearMap.apply ℝ ℂ (0, 1)).hasFDerivAt.comp (s, p) hdΦ).fderiv
      have hΦs_comp : Φs = (ContinuousLinearMap.apply ℝ ℂ (1, 0)) ∘ (fderiv ℝ Φ) := rfl
      have hΦp_comp : Φp = (ContinuousLinearMap.apply ℝ ℂ (0, 1)) ∘ (fderiv ℝ Φ) := rfl
      change fderiv ℝ Φs (s, p) (0, 1) = fderiv ℝ Φp (s, p) (1, 0)
      rw [hΦs_comp, hΦp_comp, hdΦs, hdΦp]; exact h2 (0, 1) (1, 0)
    have hd_Φs_s : HasDerivAt (fun τ ↦ Φs (τ, p)) Φss s := by
      simpa only [Function.comp_def] using ((hΦs_c1 (s, p) hsp).differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prodMk_left_real s p)
    have hd_Φs_p : HasDerivAt (fun r ↦ Φs (s, r)) Φps p := by
      simpa only [Function.comp_def] using ((hΦs_c1 (s, p) hsp).differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt p (hasDerivAt_prodMk_right_real s p)
    have hd_Φp_s : HasDerivAt (fun τ ↦ Φp (τ, p)) Φsp s := by
      simpa only [Function.comp_def] using ((hΦp_c1 (s, p) hsp).differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prodMk_left_real s p)
    set μs := fderiv ℝ μ (s, p) (1, 0); set μp := fderiv ℝ μ (s, p) (0, 1)
    have hd_μ_s : HasDerivAt (fun τ ↦ (μ (τ, p) : ℂ)) (μs : ℂ) s :=
      HasDerivAt.ofReal_comp <| by
        simpa only [Function.comp_def] using ((hμ_c1 s hs p hp).differentiableAt
          (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prodMk_left_real s p)
    have hd_μ_p : HasDerivAt (fun r ↦ (μ (s, r) : ℂ)) (μp : ℂ) p :=
      HasDerivAt.ofReal_comp <| by
        simpa only [Function.comp_def] using ((hμ_c1 s hs p hp).differentiableAt
          (by norm_num)).hasFDerivAt.comp_hasDerivAt p (hasDerivAt_prodMk_right_real s p)
    have h_lhs_s : HasDerivAt (fun τ ↦ (μ (τ, p) : ℂ) ^ 2)
        (2 * (μ (s, p) : ℂ) * (μs : ℂ)) s := by
      simpa [pow_one, mul_assoc] using hd_μ_s.fun_pow 2
    have h_rhs_s : HasDerivAt (fun τ ↦ planarCoeff q (Φ (τ, p)) * (Φs (τ, p)) ^ 2)
        ((deriv (planarCoeff q) (Φ (s, p)) * Φs (s, p)) * (Φs (s, p)) ^ 2 +
          planarCoeff q (Φ (s, p)) * (2 * Φs (s, p) * Φss)) s := by
      refine hqs.fun_mul ?_
      simpa [pow_one, mul_assoc] using hd_Φs_s.fun_pow 2
    have hid_s : 2 * (μ (s, p) : ℂ) * (μs : ℂ) =
        (deriv (planarCoeff q) (Φ (s, p)) * Φs (s, p)) * (Φs (s, p)) ^ 2 +
          planarCoeff q (Φ (s, p)) * (2 * Φs (s, p) * Φss) :=
      h_lhs_s.unique (h_rhs_s.congr_of_eventuallyEq (by
        filter_upwards [hI_open.mem_nhds hs] with τ hτ; exact hμ_sq τ hτ p hp))
    have h_lhs_p : HasDerivAt (fun r ↦ (μ (s, r) : ℂ) ^ 2)
        (2 * (μ (s, p) : ℂ) * (μp : ℂ)) p := by
      simpa [pow_one, mul_assoc] using hd_μ_p.fun_pow 2
    have h_rhs_p : HasDerivAt (fun r ↦ planarCoeff q (Φ (s, r)) * (Φs (s, r)) ^ 2)
        ((deriv (planarCoeff q) (Φ (s, p)) * Φp (s, p)) * (Φs (s, p)) ^ 2 +
          planarCoeff q (Φ (s, p)) * (2 * Φs (s, p) * Φps)) p := by
      refine hqp.fun_mul ?_
      simpa [pow_one, mul_assoc] using hd_Φs_p.fun_pow 2
    have hid_p : 2 * (μ (s, p) : ℂ) * (μp : ℂ) =
        (deriv (planarCoeff q) (Φ (s, p)) * Φp (s, p)) * (Φs (s, p)) ^ 2 +
          planarCoeff q (Φ (s, p)) * (2 * Φs (s, p) * Φps) :=
      h_lhs_p.unique (h_rhs_p.congr_of_eventuallyEq (by
        filter_upwards [hJ_open.mem_nhds hp] with r hr; exact hμ_sq s hs r hr))
    have hq_rel := (hμ_sq s hs p hp).symm
    have h2μ_ne : (2 : ℂ) * (μ (s, p) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hg_pos s hs p hp)).ne')
    have heq11_mul : (2 * (μ (s, p) : ℂ)) *
        (Φs (s, p) * ((μs : ℂ) * Φp (s, p) + (μ (s, p) : ℂ) * Φsp) -
          (μ (s, p) : ℂ) * Φss * Φp (s, p)) =
        (2 * (μ (s, p) : ℂ)) * ((μp : ℂ) * (Φs (s, p)) ^ 2) := by
      rw [← h_symm]
      calc (2 * (μ (s, p) : ℂ)) *
              (Φs (s, p) * ((μs : ℂ) * Φp (s, p) + (μ (s, p) : ℂ) * Φps) -
                (μ (s, p) : ℂ) * Φss * Φp (s, p))
          = (2 * (μ (s, p) : ℂ) * (μs : ℂ)) * Φs (s, p) * Φp (s, p) +
              2 * ((μ (s, p) : ℂ) ^ 2) * Φs (s, p) * Φps -
              2 * ((μ (s, p) : ℂ) ^ 2) * Φss * Φp (s, p) := by ring
        _ = ((deriv (planarCoeff q) (Φ (s, p)) * Φs (s, p)) * (Φs (s, p)) ^ 2 +
              planarCoeff q (Φ (s, p)) * (2 * Φs (s, p) * Φss)) * Φs (s, p) * Φp (s, p) +
              2 * (planarCoeff q (Φ (s, p)) * (Φs (s, p)) ^ 2) * Φs (s, p) * Φps -
              2 * (planarCoeff q (Φ (s, p)) * (Φs (s, p)) ^ 2) * Φss * Φp (s, p) := by
            rw [hid_s, ← hq_rel]
        _ = ((deriv (planarCoeff q) (Φ (s, p)) * Φp (s, p)) * (Φs (s, p)) ^ 2 +
              planarCoeff q (Φ (s, p)) * (2 * Φs (s, p) * Φps)) * (Φs (s, p)) ^ 2 := by ring
        _ = (2 * (μ (s, p) : ℂ) * (μp : ℂ)) * (Φs (s, p)) ^ 2 := by rw [← hid_p]
        _ = (2 * (μ (s, p) : ℂ)) * ((μp : ℂ) * (Φs (s, p)) ^ 2) := by ring
    have hd_quot : HasDerivAt (fun τ ↦ (μ (τ, p) : ℂ) * Φp (τ, p) / Φs (τ, p)) (μp : ℂ) s := by
      refine ((hd_μ_s.fun_mul hd_Φp_s).fun_div hd_Φs_s hΦs_ne).congr_deriv ?_
      have hnum_eq : ((μs : ℂ) * Φp (s, p) + (μ (s, p) : ℂ) * Φsp) * Φs (s, p) -
          (μ (s, p) : ℂ) * Φp (s, p) * Φss = (μp : ℂ) * (Φs (s, p)) ^ 2 := by
        linear_combination mul_left_cancel₀ h2μ_ne heq11_mul
      rw [hnum_eq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hΦs_ne)]
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hd_quot
  obtain ⟨s₀, hs₀⟩ := hI_ne
  let lam : ℝ → ℝ := fun p ↦ ((μ (s₀, p) : ℂ) * Φp (s₀, p) / Φs (s₀, p)).im
  have hlam_const : ∀ s ∈ I, ∀ p ∈ J,
      ((μ (s, p) : ℂ) * Φp (s, p) / Φs (s, p)).im = lam p := fun s hs p hp ↦
    hI_open.is_const_of_deriv_eq_zero (isPreconnected_iff_ordConnected.mpr hI_ord)
      (fun τ hτ ↦ (hderiv_ratio p hp τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hderiv_ratio p hp τ hτ).deriv) hs hs₀
  have hlam_rk : ∀ s ∈ I, ∀ p ∈ J,
      √((planarCoeff q (Φ (s, p)) * (deriv (fun τ ↦ Φ (τ, p)) s) ^ 2).re) *
          planarJacobian Φ (s, p) =
        lam p * ‖deriv (fun τ ↦ Φ (τ, p)) s‖ ^ 2 := fun s hs p hp ↦ by
    have hΦ_diff : DifferentiableAt ℝ Φ (s, p) :=
      (hΦ_c2 (s, p) ⟨hs, hp⟩).differentiableAt (by norm_num)
    rw [planarJacobian_eq_im hΦ_diff, hΦs_eq s hs p hp, hΦp_eq s hs p hp, ← hlam_const s hs p hp]
    change μ (s, p) * (star (Φs (s, p)) * Φp (s, p)).im =
      ((μ (s, p) : ℂ) * Φp (s, p) / Φs (s, p)).im * ‖Φs (s, p)‖ ^ 2
    have hdiv : (μ (s, p) : ℂ) * Φp (s, p) / Φs (s, p) =
        ((μ (s, p) : ℂ) * (star (Φs (s, p)) * Φp (s, p))) * ((‖Φs (s, p)‖ ^ 2)⁻¹ : ℝ) := by
      rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.ofReal_inv,
        Complex.ofReal_pow, starRingEnd_apply]
      ring
    rw [hdiv, mul_comm _ (((‖Φs (s, p)‖ ^ 2)⁻¹ : ℝ) : ℂ), Complex.im_ofReal_mul,
      Complex.im_ofReal_mul]
    have hnsq_ne : (‖Φs (s, p)‖ ^ 2 : ℝ) ≠ 0 := by
      rw [← hΦs_eq s hs p hp]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
        ((hΓ p hp).deriv_ne_zero_and_planarCoeff_ne_zero hs).1)
    rw [inv_mul_eq_div, div_mul_cancel₀ _ hnsq_ne]
  have hlam_area : ∀ s ∈ I, ∀ p ∈ J,
      ‖planarCoeff q (Φ (s, p))‖ * planarJacobian Φ (s, p) =
        √‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖ * lam p :=
    fun s hs p hp ↦ (planar_area_decomposition_iff_remark hs (hΓ p hp) lam).mpr (hlam_rk s hs p hp)
  have hlam_ne : ∀ p ∈ J, lam p ≠ 0 := fun p hp h0 ↦ by
    have hrk := hlam_rk s₀ hs₀ p hp; rw [h0, zero_mul] at hrk
    exact mul_ne_zero (Real.sqrt_pos.mpr
      ((isPlanarHorizontalTrajectoryOn_iff_planarCoeff.mp (hΓ p hp)).2 s₀ hs₀).2).ne'
      (planarJacobian_ne_zero_of_mem_source (by norm_num) Φ (hsrc ▸ ⟨hs₀, hp⟩)) hrk
  have hlam_cont : ContinuousOn lam J := fun p hp ↦ by
    have hmap : ContinuousAt (fun r : ℝ ↦ (s₀, r)) p := continuousAt_const.prodMk continuousAt_id
    have hΦs_ne : Φs (s₀, p) ≠ 0 := by
      rw [← hΦs_eq s₀ hs₀ p hp]; exact ((hΓ p hp).deriv_ne_zero_and_planarCoeff_ne_zero hs₀).1
    exact (Complex.imCLM.continuous.continuousAt.comp
      (((Complex.continuous_ofReal.continuousAt.comp
          ((hμ_c1 s₀ hs₀ p hp).continuousAt.comp hmap)).mul
          ((hΦp_c1 (s₀, p) ⟨hs₀, hp⟩).continuousAt.comp hmap)).div
        ((hΦs_c1 (s₀, p) ⟨hs₀, hp⟩).continuousAt.comp hmap) hΦs_ne)).continuousWithinAt
  exact ⟨lam, hlam_cont, hlam_ne, hlam_area, hlam_rk⟩

/-! ### Sublevel measurability and Abel-Dini series estimates -/

/-- Congruence of `Measurable (S.domRestrict ·)` under pointwise equality on `S`. -/
theorem measurable_domRestrict_congr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S : Set α} {f g : α → β} (hf : Measurable (S.domRestrict f))
    (hfg : ∀ x ∈ S, f x = g x) : Measurable (S.domRestrict g) := by
  have heq : S.domRestrict g = S.domRestrict f := by ext x; exact (hfg x.1 x.2).symm
  rw [heq]; exact hf

/-- For an open set `S` and a function `f` continuous on `S`, the sublevel set
`{x ∈ S | f x ≤ c}` is measurable. -/
theorem measurableSet_sublevel_of_continuousOn {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {S : Set X} (hS : IsOpen S)
    {f : X → ℝ} (hf : ContinuousOn f S) (c : ℝ) :
    MeasurableSet {x : X | x ∈ S ∧ f x ≤ c} := by
  have heq : {x : X | x ∈ S ∧ f x ≤ c} = S ∩ (S ∩ f ⁻¹' Ioi c)ᶜ := by
    ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_and, mem_preimage, mem_Ioi,
      not_lt]
    exact ⟨fun ⟨hx, hfx⟩ ↦ ⟨hx, fun _ ↦ hfx⟩, fun ⟨hx, hfx⟩ ↦ ⟨hx, hfx hx⟩⟩
  rw [heq]
  exact hS.measurableSet.inter (hf.isOpen_inter_preimage hS isOpen_Ioi).measurableSet.compl

/-- Convergent Abel-Dini telescoping bound: for any nonnegative sequence `a : ℕ → ℝ` with partial
sums `S m = ∑_{j=0}^m a j`, `(∑' m, ENNReal.ofReal (a m / (1 + S m)^2)) ≤ 1`. -/
theorem abel_dini_sq_tsum_le_one {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) :
    let S : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1), a j
    (∑' m : ℕ, ENNReal.ofReal (a m / (1 + S m) ^ 2)) ≤ 1 := by
  intro S
  have hS_nn : ∀ m, 0 ≤ S m := fun m ↦ Finset.sum_nonneg fun j _ ↦ ha j
  have hpart : ∀ N : ℕ, (∑ m ∈ Finset.range N, ENNReal.ofReal (a m / (1 + S m) ^ 2)) ≤ 1 := by
    intro N
    have hterm : ∀ m, a m / (1 + S m) ^ 2 ≤
        (if m = 0 then 1 else 1 / (1 + S (m - 1))) - 1 / (1 + S m) := by
      intro m; rcases m with _ | m
      · have hp : 0 < 1 + a 0 := by linarith [ha 0]
        rw [ite_eq_left rfl, show S 0 = a 0 by simp [S],
          show (1 : ℝ) - 1 / (1 + a 0) = a 0 / (1 + a 0) by field_simp; ring]
        exact div_le_div_of_nonneg_left (ha 0) hp (by nlinarith [ha 0])
      · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        have haS : a (m + 1) = S (m + 1) - S m := by
          dsimp only [S]; rw [Finset.sum_range_succ]; ring
        have hp1 : 0 < 1 + S m := by linarith [hS_nn m]
        have hp2 : 0 < 1 + S (m + 1) := by linarith [hS_nn (m + 1)]
        rw [haS, show 1 / (1 + S m) - 1 / (1 + S (m + 1)) =
            (S (m + 1) - S m) / ((1 + S m) * (1 + S (m + 1))) by field_simp; ring]
        exact div_le_div_of_nonneg_left (by linarith [ha (m + 1)]) (mul_pos hp1 hp2)
          (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [ha (m + 1)]) hp2.le)
    have hsum_le : (∑ m ∈ Finset.range N, ENNReal.ofReal (a m / (1 + S m) ^ 2)) ≤
        ENNReal.ofReal (∑ m ∈ Finset.range N,
          ((if m = 0 then (1 : ℝ) else 1 / (1 + S (m - 1))) - 1 / (1 + S m))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · exact Finset.sum_le_sum fun m _ ↦ ENNReal.ofReal_le_ofReal (hterm m)
      · intro m _; exact (div_nonneg (ha m) (sq_nonneg _)).trans (hterm m)
    refine hsum_le.trans (ENNReal.ofReal_le_one.mpr ?_)
    rcases N with _ | N
    · simp
    · have htel : ∀ k : ℕ, ∑ m ∈ Finset.range (k + 1),
          ((if m = 0 then (1 : ℝ) else 1 / (1 + S (m - 1))) - 1 / (1 + S m)) =
          1 - 1 / (1 + S k) := fun k ↦ by
        induction k with
        | zero => simp
        | succ j ih =>
          rw [Finset.sum_range_succ, ih]
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; ring
      rw [htel N]
      linarith [div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (by linarith [hS_nn N] : 0 ≤ 1 + S N)]
  rw [ENNReal.tsum_eq_iSup_nat]; exact iSup_le hpart

/-- Quartic Abel-Dini bound: for any nonnegative sequence `a : ℕ → ℝ` with partial sums
`S m = ∑_{j=0}^m a j`, `(∑' m, ENNReal.ofReal (a m / (1 + S m)^4)) ≤ 1`. -/
theorem abel_dini_pow_four_tsum_le_one {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) :
    let S : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1), a j
    (∑' m : ℕ, ENNReal.ofReal (a m / (1 + S m) ^ 4)) ≤ 1 := by
  intro S
  have hle : ∀ m : ℕ, ENNReal.ofReal (a m / (1 + S m) ^ 4) ≤
      ENNReal.ofReal (a m / (1 + S m) ^ 2) := fun m ↦ by
    have hS_nn : 0 ≤ S m := Finset.sum_nonneg fun j _ ↦ ha j
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (ha m) (by positivity) ?_)
    calc (1 + S m) ^ 2 = (1 + S m) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (1 + S m) ^ 2 * (1 + S m) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      _ = (1 + S m) ^ 4 := by ring
  exact (tsum_le_tsum hle).trans (abel_dini_sq_tsum_le_one ha)

/-- Divergent Abel-Dini theorem: if `a : ℕ → ℝ` is nonnegative with `∑' m, a m = ⊤`, then
`∑' m, a m / (1 + S m) = ⊤` where `S m = ∑_{j=0}^m a j`. -/
theorem abel_dini_tsum_eq_top {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m)
    (hdiv : (∑' m : ℕ, ENNReal.ofReal (a m)) = ⊤) :
    let S : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1), a j
    (∑' m : ℕ, ENNReal.ofReal (a m / (1 + S m))) = ⊤ := by
  classical
  intro S
  have hS_nn : ∀ m, 0 ≤ S m := fun m ↦ Finset.sum_nonneg fun j _ ↦ ha j
  have hS_mono : Monotone S := fun i j hij ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hij 1))
      fun _ _ _ ↦ ha _
  have hS_unbdd : ∀ B : ℝ, ∃ m : ℕ, B ≤ S m := by
    intro B; rw [ENNReal.tsum_eq_iSup_nat] at hdiv
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp (show ENNReal.ofReal (max B 1) <
      ⨆ n, ∑ j ∈ Finset.range n, ENNReal.ofReal (a j) by rw [hdiv]; exact ENNReal.ofReal_lt_top)
    refine ⟨n, ?_⟩
    have hn_le : ∑ j ∈ Finset.range n, ENNReal.ofReal (a j) ≤ ENNReal.ofReal (S n) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ ha j]
      exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ n)) fun _ _ _ ↦ ha _)
    have hlt_real : max B 1 < S n := by
      by_contra hle; push Not at hle
      exact (hn.trans_le hn_le).not_ge (ENNReal.ofReal_le_ofReal hle)
    exact (le_max_left B 1).trans hlt_real.le
  have hstep : ∀ n₀ : ℕ, ∃ n₁ : ℕ, n₀ < n₁ ∧
      (1 / 4 : ℝ) ≤ ∑ m ∈ Finset.Ioc n₀ n₁, a m / (1 + S m) := by
    intro n₀
    have hex : ∃ n : ℕ, n₀ < n ∧ 2 * (1 + S n₀) ≤ 1 + S n := by
      obtain ⟨m, hm⟩ := hS_unbdd (2 * (1 + S n₀))
      refine ⟨max m (n₀ + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self n₀) (le_max_right _ _), ?_⟩
      linarith [hS_mono (le_max_left m (n₀ + 1))]
    let n₁ := Nat.find hex
    have hn₁_lt : n₀ < n₁ := (Nat.find_spec hex).1
    have hn₁_ge : 2 * (1 + S n₀) ≤ 1 + S n₁ := (Nat.find_spec hex).2
    have hprev : 1 + S (n₁ - 1) < 2 * (1 + S n₀) := by
      by_cases hgt : n₀ < n₁ - 1
      · have hnot := Nat.find_min hex (show n₁ - 1 < n₁ by omega)
        push Not at hnot; exact hnot hgt
      · have heq : n₁ - 1 = n₀ := by omega
        rw [heq]; linarith [hS_nn n₀]
    refine ⟨n₁, hn₁_lt, ?_⟩
    by_cases hjump : 2 * (1 + S (n₁ - 1)) ≤ 1 + S n₁
    · have hsingle : (1 / 4 : ℝ) ≤ a n₁ / (1 + S n₁) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₁ ≠ 0)
        have ha_eq : a n₁ = S n₁ - S (n₁ - 1) := by
          rw [hk, Nat.succ_sub_one]; dsimp only [S]; rw [Finset.sum_range_succ]; ring
        rw [ha_eq, le_div_iff₀ (by linarith [hS_nn n₁])]; linarith
      have hterm_nn : ∀ m ∈ Finset.Ioc n₀ n₁, 0 ≤ a m / (1 + S m) := fun m _ ↦
        div_nonneg (ha m) (by linarith [hS_nn m])
      exact hsingle.trans (Finset.single_le_sum hterm_nn (Finset.mem_Ioc.mpr ⟨hn₁_lt, le_rfl⟩))
    · push Not at hjump
      have h4 : 1 + S n₁ < 4 * (1 + S n₀) := by linarith
      have hsum_diff : ∑ m ∈ Finset.Ioc n₀ n₁, a m = S n₁ - S n₀ := by
        have hsdiff : Finset.range (n₁ + 1) \ Finset.range (n₀ + 1) = Finset.Ioc n₀ n₁ := by
          ext m; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ioc]; omega
        dsimp only [S]; rw [← hsdiff, Finset.sum_sdiff_eq_sub (Finset.range_mono (by omega))]
      have hpos4 : 0 < 4 * (1 + S n₀) := by linarith [hS_nn n₀]
      calc (1 / 4 : ℝ) = (1 + S n₀) / (4 * (1 + S n₀)) := by
            have hne : 1 + S n₀ ≠ 0 := by linarith [hS_nn n₀]
            field_simp
        _ ≤ (S n₁ - S n₀) / (4 * (1 + S n₀)) :=
            div_le_div_of_nonneg_right (by linarith) hpos4.le
        _ = ∑ m ∈ Finset.Ioc n₀ n₁, a m / (4 * (1 + S n₀)) := by
            rw [← Finset.sum_div, hsum_diff]
        _ ≤ ∑ m ∈ Finset.Ioc n₀ n₁, a m / (1 + S m) := Finset.sum_le_sum fun m hm ↦
            div_le_div_of_nonneg_left (ha m) (by linarith [hS_nn m])
              (by linarith [hS_mono (Finset.mem_Ioc.mp hm).2])
  choose next hnext_lt hnext_sum using hstep
  let N : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ next prev)
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun k ↦ hnext_lt (N k)
  have hsum_K : ∀ K : ℕ, ENNReal.ofReal ((K : ℝ) / 4) ≤
      ∑ m ∈ Finset.range (N K + 1), ENNReal.ofReal (a m / (1 + S m)) := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      have hlt : N K < N (K + 1) := hN_mono (Nat.lt_succ_self K)
      have hsub : Finset.range (N K + 1) ∪ Finset.Ioc (N K) (N (K + 1)) ⊆
          Finset.range (N (K + 1) + 1) := fun m hm ↦ by
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc] at hm ⊢; omega
      have hdisj : Disjoint (Finset.range (N K + 1)) (Finset.Ioc (N K) (N (K + 1))) :=
        Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Ioc] at hm1 hm2; omega
      have hstep_enn : ENNReal.ofReal (1 / 4 : ℝ) ≤
          ∑ m ∈ Finset.Ioc (N K) (N (K + 1)), ENNReal.ofReal (a m / (1 + S m)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ div_nonneg (ha m) (by linarith [hS_nn m])]
        exact ENNReal.ofReal_le_ofReal (hnext_sum (N K))
      calc ENNReal.ofReal (((K + 1 : ℕ) : ℝ) / 4)
          = ENNReal.ofReal ((K : ℝ) / 4) + ENNReal.ofReal (1 / 4 : ℝ) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; push_cast; ring
        _ ≤ (∑ m ∈ Finset.range (N K + 1), ENNReal.ofReal (a m / (1 + S m))) +
              (∑ m ∈ Finset.Ioc (N K) (N (K + 1)), ENNReal.ofReal (a m / (1 + S m))) :=
            add_le_add ih hstep_enn
        _ = ∑ m ∈ Finset.range (N K + 1) ∪ Finset.Ioc (N K) (N (K + 1)),
              ENNReal.ofReal (a m / (1 + S m)) := (Finset.sum_union hdisj).symm
        _ ≤ ∑ m ∈ Finset.range (N (K + 1) + 1), ENNReal.ofReal (a m / (1 + S m)) :=
            Finset.sum_le_sum_of_subset hsub
  rw [ENNReal.tsum_eq_iSup_nat, eq_top_iff]; refine le_of_forall_lt fun c hc ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · exact absurd hc (lt_irrefl ⊤)
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * c.toReal)
  have hK1 : 0 < K := by
    by_contra hK0; have h0 : K = 0 := Nat.eq_zero_of_not_pos hK0
    rw [h0, Nat.cast_zero] at hK; linarith [ENNReal.toReal_nonneg (a := c)]
  have hc_lt : c < ENNReal.ofReal ((K : ℝ) / 4) := by
    rw [← ENNReal.ofReal_toReal hc_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  exact hc_lt.trans_le ((hsum_K K).trans (le_iSup (fun n ↦
    ∑ m ∈ Finset.range n, ENNReal.ofReal (a m / (1 + S m))) (N K + 1)))

end Papers.arxiv_2012_02694
