module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranadip Gangopadhyay, Anjali Shriwastawa,
   Bankteshwar Tiwari, "On equivalence of two non-Riemannian curvatures in warped product
   Finsler metrics", arXiv:2011.12045, https://arxiv.org/abs/2011.12045. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12045.FundamentalMatrix

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Geodesic Spray Coefficients of Warped Product Finsler Metrics

Coordinate formulas for the geodesic spray coefficients `G¹ = Φ ᾱ²` and `G^k = Ḡ^k + Ψ ᾱ v^k`
(`\eqref{eqn10.00}`–`\eqref{eqn10.0}`) of a warped product Finsler metric `F = ᾱ √(w(r, s))`
via the fundamental metric tensor `g_{ij}` and spray right-hand side `sprayRHS`.

## Main declarations

- `sprayCoeff_warpedFinslerOfW_eq`
- `sprayCoeff_warpedFinslerOfW_zero`
- `sprayCoeff_warpedFinslerOfW_succ`

## Source correspondence

- `main.tex` (`arXiv:2011.12045`):
  - Section 2 Lemma (`\eqref{eqn10.00}` and `\eqref{eqn10.0}`, lines 105–119):
    `sprayCoeff_warpedFinslerOfW_eq`, `sprayCoeff_warpedFinslerOfW_zero`,
    `sprayCoeff_warpedFinslerOfW_succ`.

## Formalization notes

- In Section 2, line 116 of `main.tex`, `X = 2 w_s χ_s / (χ Λ)` is the exact Schur-complement
  inverse-metric rank-1 coefficient while `W = 2 / Λ` is a misprint for `W = 2 / χ`; Lean defines
  `warpedW = 2 / Λ` and `warpedX = 2 (w_{ss} - 1) / Λ` so that `W + X = 2 w_{ss} / Λ`.
  See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set Matrix FinslerGeometry
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Operator

namespace Papers.arxiv_2011_12045

/-! ### 4. Geodesic Spray Coefficients (`\eqref{eqn10.00}`–`\eqref{eqn10.0}`) -/

section GeodesicSprayWarped

variable {m : ℕ}

private noncomputable def baseAlphaSq (A : Matrix (Fin m) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  (tailVec z).ofLp ⬝ᵥ (A *ᵥ (tailVec z).ofLp)

private noncomputable def fiberQuadBilin (A : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ (tailVec u).ofLp ⬝ᵥ (A *ᵥ (tailVec v).ofLp)
            map_add' := fun v₁ v₂ ↦ by simp [mulVec_add, dotProduct_add]
            map_smul' := fun c v ↦ by simp [mulVec_smul, dotProduct_smul] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp [add_dotProduct]
      map_smul' := fun c u ↦ by ext v; simp [smul_dotProduct] }

private lemma fiberQuadBilin_symm {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (u v : EuclideanSpace ℝ (Fin (m + 1))) :
    fiberQuadBilin A u v = fiberQuadBilin A v u := by
  have hT : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  change (tailVec u).ofLp ⬝ᵥ (A *ᵥ (tailVec v).ofLp) =
    (tailVec v).ofLp ⬝ᵥ (A *ᵥ (tailVec u).ofLp)
  rw [dotProduct_mulVec, ← vecMul_transpose, hT, dotProduct_comm]

private lemma contDiff_baseAlphaSq (A : Matrix (Fin m) (Fin m) ℝ) :
    ContDiff ℝ ∞ (baseAlphaSq A) := by
  have heq : baseAlphaSq A = fun z ↦ fiberQuadBilin A z z := rfl
  rw [heq]
  exact (fiberQuadBilin A).isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)

private lemma fderiv_baseAlphaSq {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (y u : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (baseAlphaSq A) y u = 2 * ((tailVec u).ofLp ⬝ᵥ (A *ᵥ (tailVec y).ofLp)) := by
  have heq : baseAlphaSq A = fun z ↦ fiberQuadBilin A z z := rfl
  rw [heq]
  have h1 := (fiberQuadBilin A).isBoundedBilinearMap.hasFDerivAt (y, y)
  have h2 := HasFDerivAt.comp
    (g := fun p : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) ↦
      fiberQuadBilin A p.1 p.2)
    (f := fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ (z, z))
    y h1 ((hasFDerivAt_id y).prodMk (hasFDerivAt_id y))
  have h3 := DFunLike.congr_fun h2.fderiv u
  simp only [IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    fiberQuadBilin_symm hA y u] at h3
  exact h3.trans (by
    change fiberQuadBilin A u y + fiberQuadBilin A u y =
      2 * ((tailVec u).ofLp ⬝ᵥ (A *ᵥ (tailVec y).ofLp))
    dsimp [fiberQuadBilin]; ring)

private noncomputable def barQuadBilin (A : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ u.ofLp ⬝ᵥ (A *ᵥ v.ofLp)
            map_add' := fun v₁ v₂ ↦ by simp [mulVec_add, dotProduct_add]
            map_smul' := fun c v ↦ by simp [mulVec_smul, dotProduct_smul] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp [add_dotProduct]
      map_smul' := fun c u ↦ by ext v; simp [smul_dotProduct] }

private lemma barQuadBilin_symm {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (u v : EuclideanSpace ℝ (Fin m)) :
    barQuadBilin A u v = barQuadBilin A v u := by
  have hT : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  change u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (A *ᵥ u.ofLp)
  rw [dotProduct_mulVec, ← vecMul_transpose, hT, dotProduct_comm]

private lemma contDiffOn_baseAlpha_vel {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ riemannianNorm A (tailVec z))
      {z : EuclideanSpace ℝ (Fin (m + 1)) | tailVec z ≠ 0} := by
  have hq : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) :=
    (barQuadBilin A).isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)
  have hcd : ContDiffOn ℝ ∞ (riemannianNorm A) ({(0 : EuclideanSpace ℝ (Fin m))}ᶜ) := by
    have hsq : riemannianNorm A =
        fun v : EuclideanSpace ℝ (Fin m) ↦ Real.sqrt (v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) :=
      funext fun v ↦ riemannianNorm_apply A v
    rw [hsq]
    refine hq.contDiffOn.sqrt fun v hv ↦ ?_
    rw [← sq_riemannianNorm hA.posSemidef v]
    exact pow_ne_zero 2 (riemannianNorm_pos hA hv).ne'
  exact hcd.comp tailVecCLM.contDiff.contDiffOn fun _ hz ↦ hz

private lemma contDiffOn_warpedRatio_vel
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef) :
    ContDiffOn ℝ ∞ (fun z ↦ warpedRatio Abar x z)
      {z : EuclideanSpace ℝ (Fin (m + 1)) | tailVec z ≠ 0} := by
  have h0 : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z 0)
      {z : EuclideanSpace ℝ (Fin (m + 1)) | tailVec z ≠ 0} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).contDiff.contDiffOn
  refine h0.div (contDiffOn_baseAlpha_vel hA) fun z hz ↦ ?_
  exact (riemannianNorm_pos hA hz).ne'

private lemma fderiv_uncurry_two_vars {g : ℝ → ℝ → ℝ} {gr gs : ℝ → ℝ → ℝ}
    {p : ℝ × ℝ} (hg : DifferentiableAt ℝ (Function.uncurry g) p)
    (hgr : HasDerivAt (fun r' ↦ g r' p.2) (gr p.1 p.2) p.1)
    (hgs : HasDerivAt (fun s' ↦ g p.1 s') (gs p.1 p.2) p.2) (v : ℝ × ℝ) :
    fderiv ℝ (Function.uncurry g) p v = gr p.1 p.2 * v.1 + gs p.1 p.2 * v.2 := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have h1 : fderiv ℝ (Function.uncurry g) p ((1 : ℝ), (0 : ℝ)) = gr p.1 p.2 := by
    have hc := (HasFDerivAt.comp (g := Function.uncurry g) (f := fun r' : ℝ ↦ (r', p.2)) p.1
      hg.hasFDerivAt ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))).fderiv
    have hval := DFunLike.congr_fun hc 1
    change fderiv ℝ (fun r' ↦ g r' p.2) p.1 1 = _ at hval
    rw [hgr.hasFDerivAt.fderiv] at hval
    simpa [ContinuousLinearMap.comp_apply] using hval.symm
  have h2 : fderiv ℝ (Function.uncurry g) p ((0 : ℝ), (1 : ℝ)) = gs p.1 p.2 := by
    have hc := (HasFDerivAt.comp (g := Function.uncurry g) (f := fun s' : ℝ ↦ (p.1, s')) p.2
      hg.hasFDerivAt ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv
    have hval := DFunLike.congr_fun hc 1
    change fderiv ℝ (fun s' ↦ g p.1 s') p.2 1 = _ at hval
    rw [hgs.hasFDerivAt.fderiv] at hval
    simpa [ContinuousLinearMap.comp_apply] using hval.symm
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2]
  ring

private lemma contDiffAt_pos_baseAlpha
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ 2 Abar Ubar)
    {x : EuclideanSpace ℝ (Fin (m + 1))} {ybar : EuclideanSpace ℝ (Fin m)}
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hybar : ybar ≠ 0) :
    ContDiffAt ℝ 2
      (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ baseAlpha Abar (tailVec z) ybar) x := by
  let q : EuclideanSpace ℝ (Fin m) → ℝ := fun xbar ↦
    ∑ i : Fin m, ∑ j : Fin m, ybar i * (Abar xbar i j * ybar j)
  have hq_cd : ContDiffOn ℝ 2 q Ubar := by
    refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
    let evM : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact contDiffOn_const.mul ((evM.contDiff.comp_contDiffOn hA_cd).mul contDiffOn_const)
  have hq_eq : ∀ xbar ∈ Ubar, q xbar = (riemannianNorm (Abar xbar) ybar) ^ 2 := fun xbar hxb ↦ by
    rw [sq_riemannianNorm (hA xbar hxb).posSemidef ybar]
    simp only [q, dotProduct, mulVec, Finset.mul_sum]
  have hq_pos : 0 < q (tailVec x) := by
    rw [hq_eq (tailVec x) hxbar]; exact pow_pos (riemannianNorm_pos (hA _ hxbar) hybar) 2
  have hsqrt : ContDiffAt ℝ 2 (fun xbar ↦ Real.sqrt (q xbar)) (tailVec x) :=
    (hq_cd.contDiffAt (hUbar.mem_nhds hxbar)).sqrt hq_pos.ne'
  have hcomp : ContDiffAt ℝ 2 (fun z ↦ Real.sqrt (q (tailVec z))) x :=
    hsqrt.comp x tailVecCLM.contDiff.contDiffAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [tailVecCLM.continuous.continuousAt.preimage_mem_nhds (hUbar.mem_nhds hxbar)]
    with z hz
  rw [hq_eq (tailVec z) hz, Real.sqrt_sq (riemannianNorm_nonneg _ _), baseAlpha_apply]

private lemma fderiv_pos_baseAlpha_sq
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ 2 Abar Ubar)
    {x : EuclideanSpace ℝ (Fin (m + 1))} {ybar : EuclideanSpace ℝ (Fin m)}
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hybar : ybar ≠ 0)
    (u : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (fun z ↦ (baseAlpha Abar (tailVec z) ybar) ^ 2) x u =
      2 * baseAlpha Abar (tailVec x) ybar *
        fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) ybar) x u := by
  have hd := (contDiffAt_pos_baseAlpha hUbar hA_cd hxbar hA hybar).differentiableAt (by simp)
  have hfd := (hd.hasFDerivAt.pow 2).fderiv
  have hval := DFunLike.congr_fun hfd u
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one] at hval
  exact hval

private lemma fderiv_pos_warpedRatio
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ 2 Abar Ubar)
    {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0) :
    DifferentiableAt ℝ (fun z ↦ warpedRatio Abar z y) x ∧
      ∀ u, fderiv ℝ (fun z ↦ warpedRatio Abar z y) x u =
        -(warpedRatio Abar x y / baseAlpha Abar (tailVec x) (tailVec y)) *
          fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x u := by
  have hα_cd := contDiffAt_pos_baseAlpha hUbar hA_cd hxbar hA hy
  have hα_d : DifferentiableAt ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x :=
    hα_cd.differentiableAt (by simp)
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) :=
    riemannianNorm_pos (hA _ hxbar) hy
  have hinv := (hasDerivAt_inv hα_pos.ne').comp_hasFDerivAt x hα_d.hasFDerivAt
  have hdiv := hinv.const_mul (y 0)
  have heq : (fun z ↦ warpedRatio Abar z y) =
      fun z ↦ y 0 * (baseAlpha Abar (tailVec z) (tailVec y))⁻¹ := rfl
  refine ⟨heq ▸ hdiv.differentiableAt, fun u ↦ ?_⟩
  rw [heq]
  have hval := DFunLike.congr_fun hdiv.fderiv u
  simp only [smul_apply, smul_eq_mul, warpedRatio_def] at hval ⊢
  change fderiv ℝ (fun z ↦ y 0 * (baseAlpha Abar (tailVec z) (tailVec y))⁻¹) x u = _ at hval
  rw [hval]
  field_simp [hα_pos.ne']

private lemma differentiableAt_slice_of_comp_tailVec
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (x : EuclideanSpace ℝ (Fin (m + 1)))
    (hcomp : DifferentiableAt ℝ (g ∘ tailVec) x) :
    DifferentiableAt ℝ g (tailVec x) := by
  let sec : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun v ↦ x + joinVec 0 (v - tailVec x)
  have hsec_at : sec (tailVec x) = x := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [sec]
  have hsec : (g ∘ tailVec) ∘ sec = g := by ext v; simp [sec]
  have hsec_d : DifferentiableAt ℝ sec (tailVec x) :=
    differentiableAt_const x |>.add
      (joinVecCLM.differentiableAt.comp (tailVec x)
        ((differentiableAt_const (0 : ℝ)).prodMk
          (differentiableAt_id.sub (differentiableAt_const (tailVec x)))))
  have hdiff := (hsec_at ▸ hcomp).comp (tailVec x) hsec_d
  rwa [hsec] at hdiff

private lemma fderiv_pos_baseAlpha_single_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} {ybar : EuclideanSpace ℝ (Fin m)} :
    fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) ybar) x (EuclideanSpace.single 0 1) = 0 := by
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun xbar ↦ baseAlpha Abar xbar ybar
  have heq : (fun z ↦ baseAlpha Abar (tailVec z) ybar) = g ∘ tailVec := rfl
  rw [heq]
  by_cases hd : DifferentiableAt ℝ g (tailVec x)
  · rw [(hd.hasFDerivAt.comp x tailVecCLM.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, tailVecCLM_apply, tailVec_single_zero, map_zero]
  · have hnd : ¬ DifferentiableAt ℝ (g ∘ tailVec) x :=
      fun hcomp ↦ hd (differentiableAt_slice_of_comp_tailVec x hcomp)
    rw [fderiv_zero_of_not_differentiableAt hnd]; rfl

private lemma fderiv_pos_baseAlpha_single_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ 2 Abar Ubar)
    {x : EuclideanSpace ℝ (Fin (m + 1))} {ybar : EuclideanSpace ℝ (Fin m)}
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef)
    (hybar : ybar ≠ 0) (k : Fin m) :
    baseAlpha Abar (tailVec x) ybar *
      fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) ybar) x (EuclideanSpace.single k.succ 1) =
      posDerivHalfSq (fun xbar' ybar' ↦ baseAlpha Abar xbar' ybar') (tailVec x) ybar
        (EuclideanSpace.single k 1) := by
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun xbar ↦ baseAlpha Abar xbar ybar
  have hd_full := (contDiffAt_pos_baseAlpha hUbar hA_cd hxbar hA hybar).differentiableAt (by simp)
  have hd_g : DifferentiableAt ℝ g (tailVec x) :=
    differentiableAt_slice_of_comp_tailVec x hd_full
  have hcomp := (hd_g.hasFDerivAt.comp x tailVecCLM.hasFDerivAt).fderiv
  have h1 : fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) ybar) x (EuclideanSpace.single k.succ 1) =
      fderiv ℝ g (tailVec x) (EuclideanSpace.single k 1) := by
    have hval := DFunLike.congr_fun hcomp (EuclideanSpace.single k.succ 1)
    simp only [ContinuousLinearMap.comp_apply, tailVecCLM_apply, tailVec_single_succ] at hval
    exact hval
  have hhalf : (fun xbar ↦ halfSq (baseAlpha Abar xbar) ybar) =
      fun xbar ↦ (1 / 2 : ℝ) * (g xbar) ^ 2 := by
    ext xbar; rw [halfSq_apply]; ring
  have hfd_half := ((hd_g.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).fderiv
  have hval2 := DFunLike.congr_fun hfd_half (EuclideanSpace.single k 1)
  rw [posDerivHalfSq_apply, hhalf, hval2, h1]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, g]
  ring

private lemma posDerivHalfSq_warpedFinslerOfW_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ 2 Abar Ubar)
    {w ws wr : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hxW : (x 0, warpedRatio Abar x y) ∈ Wdom) :
    posDerivHalfSq (warpedFinslerOfW Abar w) x y (EuclideanSpace.single 0 1) =
      (1 / 2 : ℝ) * (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 *
        wr (x 0) (warpedRatio Abar x y) := by
  let q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * (baseAlpha Abar (tailVec z) (tailVec y)) ^ 2
  let pmap : EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ := fun z ↦ (z 0, warpedRatio Abar z y)
  have hα_cd := contDiffAt_pos_baseAlpha hUbar hA_cd hxbar hA hy
  have hq_d : DifferentiableAt ℝ q x :=
    ((hα_cd.differentiableAt (by simp)).pow 2).const_mul (1 / 2 : ℝ)
  obtain ⟨hsr_d, hsr_fd⟩ := fderiv_pos_warpedRatio hUbar hA_cd hxbar hA hy
  have hp_d : DifferentiableAt ℝ pmap x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).differentiableAt.prodMk hsr_d
  have hw_d : DifferentiableAt ℝ (Function.uncurry w) (pmap x) :=
    (hw_cd.contDiffAt (hWdom.mem_nhds hxW)).differentiableAt (by simp)
  have heq : (fun z ↦ halfSq (warpedFinslerOfW Abar w z) y) =ᶠ[𝓝 x]
      fun z ↦ q z * Function.uncurry w (pmap z) := by
    filter_upwards [hp_d.continuousAt.preimage_mem_nhds (hWdom.mem_nhds hxW)] with z hz
    rw [halfSq_warpedFinslerOfW hy (hw_nonneg (pmap z) hz)]; rfl
  have hprod := (hq_d.hasFDerivAt.mul (hw_d.hasFDerivAt.comp x hp_d.hasFDerivAt)).fderiv
  rw [posDerivHalfSq_apply, heq.fderiv_eq]
  change fderiv ℝ (q * (Function.uncurry w ∘ pmap)) x (EuclideanSpace.single 0 1) = _
  rw [hprod]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp_apply]
  have hq_0 : fderiv ℝ q x (EuclideanSpace.single 0 1) = 0 := by
    have h1 := ((hα_cd.differentiableAt (by simp)).hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)
    have hval := DFunLike.congr_fun h1.fderiv (EuclideanSpace.single 0 1)
    change fderiv ℝ q x (EuclideanSpace.single 0 1) = _ at hval
    rw [hval]
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      fderiv_pos_baseAlpha_single_zero, mul_zero]
  have hp_0 : fderiv ℝ pmap x (EuclideanSpace.single 0 1) = (1, 0) := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).hasFDerivAt (x := x)).prodMk
      hsr_d.hasFDerivAt
    have hval := DFunLike.congr_fun h1.fderiv (EuclideanSpace.single 0 1)
    change fderiv ℝ pmap x (EuclideanSpace.single 0 1) = _ at hval
    rw [hval]
    simp only [EuclideanSpace.single, ContinuousLinearMap.prod_apply, PiLp.proj_apply,
      PiLp.single_apply, ↓reduceIte, hsr_fd, fderiv_pos_baseAlpha_single_zero, mul_zero]
  rw [hq_0, hp_0, fderiv_uncurry_two_vars hw_d (hwr _ hxW) (hws _ hxW)]
  dsimp [q, pmap, Function.uncurry]; ring

private lemma posDerivHalfSq_warpedFinslerOfW_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ 2 Abar Ubar)
    {w ws wr : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hxW : (x 0, warpedRatio Abar x y) ∈ Wdom) (k : Fin m) :
    posDerivHalfSq (warpedFinslerOfW Abar w) x y (EuclideanSpace.single k.succ 1) =
      (1 / 2 : ℝ) * warpedChi w ws (x 0) (warpedRatio Abar x y) *
        posDerivHalfSq (fun xbar' ybar' ↦ baseAlpha Abar xbar' ybar') (tailVec x) (tailVec y)
          (EuclideanSpace.single k 1) := by
  let q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * (baseAlpha Abar (tailVec z) (tailVec y)) ^ 2
  let pmap : EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ := fun z ↦ (z 0, warpedRatio Abar z y)
  have hα_cd := contDiffAt_pos_baseAlpha hUbar hA_cd hxbar hA hy
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) :=
    riemannianNorm_pos (hA _ hxbar) hy
  have hq_d : DifferentiableAt ℝ q x :=
    ((hα_cd.differentiableAt (by simp)).pow 2).const_mul (1 / 2 : ℝ)
  obtain ⟨hsr_d, hsr_fd⟩ := fderiv_pos_warpedRatio hUbar hA_cd hxbar hA hy
  have hp_d : DifferentiableAt ℝ pmap x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).differentiableAt.prodMk hsr_d
  have hw_d : DifferentiableAt ℝ (Function.uncurry w) (pmap x) :=
    (hw_cd.contDiffAt (hWdom.mem_nhds hxW)).differentiableAt (by simp)
  have heq : (fun z ↦ halfSq (warpedFinslerOfW Abar w z) y) =ᶠ[𝓝 x]
      fun z ↦ q z * Function.uncurry w (pmap z) := by
    filter_upwards [hp_d.continuousAt.preimage_mem_nhds (hWdom.mem_nhds hxW)] with z hz
    rw [halfSq_warpedFinslerOfW hy (hw_nonneg (pmap z) hz)]; rfl
  have hprod := (hq_d.hasFDerivAt.mul (hw_d.hasFDerivAt.comp x hp_d.hasFDerivAt)).fderiv
  rw [posDerivHalfSq_apply, heq.fderiv_eq]
  change fderiv ℝ (q * (Function.uncurry w ∘ pmap)) x (EuclideanSpace.single k.succ 1) = _
  rw [hprod]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp_apply]
  have hq_k : fderiv ℝ q x (EuclideanSpace.single k.succ 1) =
      baseAlpha Abar (tailVec x) (tailVec y) *
        fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x
          (EuclideanSpace.single k.succ 1) := by
    have h1 := ((hα_cd.differentiableAt (by simp)).hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)
    have hval := DFunLike.congr_fun h1.fderiv (EuclideanSpace.single k.succ 1)
    change fderiv ℝ q x (EuclideanSpace.single k.succ 1) = _ at hval
    rw [hval]
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hp_k : fderiv ℝ pmap x (EuclideanSpace.single k.succ 1) =
      (0, -(warpedRatio Abar x y / baseAlpha Abar (tailVec x) (tailVec y)) *
        fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x
          (EuclideanSpace.single k.succ 1)) := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).hasFDerivAt (x := x)).prodMk
      hsr_d.hasFDerivAt
    have hval := DFunLike.congr_fun h1.fderiv (EuclideanSpace.single k.succ 1)
    change fderiv ℝ pmap x (EuclideanSpace.single k.succ 1) = _ at hval
    rw [hval]
    simp [EuclideanSpace.single, hsr_fd]
  rw [hq_k, hp_k, fderiv_uncurry_two_vars hw_d (hwr _ hxW) (hws _ hxW),
    ← fderiv_pos_baseAlpha_single_succ hUbar hA_cd hxbar hA hy k, warpedChi_def]
  have hα_def : Real.sqrt ((tailVec y).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ (tailVec y).ofLp)) =
      baseAlpha Abar (tailVec x) (tailVec y) := rfl
  dsimp [q, pmap, Function.uncurry]
  rw [hα_def]
  field_simp [hα_pos.ne']; ring

private lemma differentiableAt_uncurry_ws_of_contDiffOn
    {w ws : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    {p : ℝ × ℝ} (hp : p ∈ Wdom) :
    DifferentiableAt ℝ (Function.uncurry ws) p := by
  have heq : Function.uncurry ws =ᶠ[𝓝 p]
      fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry w) q (0, 1) := by
    filter_upwards [hWdom.mem_nhds hp] with q hq
    have hd := (hw_cd.contDiffAt (hWdom.mem_nhds hq)).differentiableAt (by simp)
    have hc := (HasFDerivAt.comp (g := Function.uncurry w) (f := fun s' : ℝ ↦ (q.1, s')) q.2
      hd.hasFDerivAt ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))).fderiv
    have hval := DFunLike.congr_fun hc 1
    change fderiv ℝ (fun s' ↦ w q.1 s') q.2 1 = _ at hval
    rw [(hws q hq).hasFDerivAt.fderiv] at hval
    simpa [ContinuousLinearMap.comp_apply, Function.uncurry] using hval
  have hd2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry w) q (0, 1)) p :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).differentiableAt.comp p
      (((hw_cd.contDiffAt (hWdom.mem_nhds hp)).fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero)
  exact hd2.congr_of_eventuallyEq heq

private lemma differentiableAt_clm_of_basis {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hL : ∀ i : Fin n, DifferentiableAt ℝ (fun z ↦ L z (EuclideanSpace.single i 1)) x) :
    DifferentiableAt ℝ L x := by
  let reconstruct : (Fin n → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    ∑ i : Fin n, (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      (EuclideanSpace.proj i)).comp (ContinuousLinearMap.proj i)
  have heq : L = reconstruct ∘ fun z i ↦ L z (EuclideanSpace.single i 1) := by
    ext z u
    have hu : u = ∑ i : Fin n, u i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hu]
    simp [reconstruct, sum_apply, smul_eq_mul]
  rw [heq]
  exact reconstruct.differentiableAt.comp x (differentiableAt_pi.mpr hL)

private lemma velDerivHalfSq_warpedFinslerOfW_coords
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {w ws : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    {z y : EuclideanSpace ℝ (Fin (m + 1))}
    (hAz : (Abar (tailVec z)).PosDef) (hy : tailVec y ≠ 0)
    (hzW : (z 0, warpedRatio Abar z y) ∈ Wdom) :
    velDerivHalfSq (warpedFinslerOfW Abar w) z y (EuclideanSpace.single 0 1) =
      (1 / 2 : ℝ) * baseAlpha Abar (tailVec z) (tailVec y) *
        ws (z 0) (warpedRatio Abar z y) ∧
    ∀ k : Fin m,
      velDerivHalfSq (warpedFinslerOfW Abar w) z y (EuclideanSpace.single k.succ 1) =
        (1 / 2 : ℝ) * warpedChi w ws (z 0) (warpedRatio Abar z y) *
          velDerivHalfSq (fun xbar ybar ↦ baseAlpha Abar xbar ybar) (tailVec z) (tailVec y)
            (EuclideanSpace.single k 1) := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {v | tailVec v ≠ 0}
  have hS : IsOpen S := tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  let qz : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := baseAlphaSq (Abar (tailVec z))
  let srz : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun v ↦ warpedRatio Abar z v
  have hsz_d : DifferentiableAt ℝ srz y :=
    ((contDiffOn_warpedRatio_vel hAz).contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
  have hqz_d : DifferentiableAt ℝ qz y :=
    ((contDiff_baseAlphaSq _).differentiable (by simp)) y
  have hcont_p : ContinuousAt (fun v ↦ (z 0, srz v)) y :=
    continuousAt_const.prodMk hsz_d.continuousAt
  have hhalf_eq : halfSq (warpedFinslerOfW Abar w z) =ᶠ[𝓝 y]
      fun v ↦ ((1 / 2 : ℝ) * qz v) * w (z 0) (srz v) := by
    filter_upwards [hS.mem_nhds hy, hcont_p.preimage_mem_nhds (hWdom.mem_nhds hzW)] with
      v hv_tail hv
    rw [halfSq_warpedFinslerOfW hv_tail (hw_nonneg (z 0, srz v) hv), baseAlpha_apply,
      sq_riemannianNorm hAz.posSemidef (tailVec v)]; rfl
  have hcomp := (hws (z 0, srz y) hzW).comp_hasFDerivAt y hsz_d.hasFDerivAt
  have hprod := ((hqz_d.hasFDerivAt.const_mul (1 / 2 : ℝ)).mul hcomp).fderiv
  have hαz_pos : 0 < baseAlpha Abar (tailVec z) (tailVec y) := riemannianNorm_pos hAz hy
  have hqz_val : qz y = (baseAlpha Abar (tailVec z) (tailVec y)) ^ 2 := by
    have hnonneg : 0 ≤ (tailVec y).ofLp ⬝ᵥ Abar (tailVec z) *ᵥ (tailVec y).ofLp := by
      rw [← sq_riemannianNorm hAz.posSemidef (tailVec y)]; exact sq_nonneg _
    dsimp [qz, baseAlphaSq]; rw [Real.sq_sqrt hnonneg]
  have hvel_u : ∀ u, velDerivHalfSq (warpedFinslerOfW Abar w) z y u =
      ((1 / 2 : ℝ) * qz y) * (ws (z 0) (srz y) * fderiv ℝ srz y u) +
        w (z 0) (srz y) * ((1 / 2 : ℝ) * fderiv ℝ qz y u) := fun u ↦ by
    rw [velDerivHalfSq_apply, hhalf_eq.fderiv_eq]
    change fderiv ℝ ((fun v ↦ (1 / 2 : ℝ) * qz v) * (w (z 0) ∘ srz)) y u = _
    have hval := DFunLike.congr_fun hprod u
    rw [hval]
    simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [hvel_u (EuclideanSpace.single 0 1), hqz_val,
      fderiv_warpedRatio_single_zero hAz hy, fderiv_baseAlphaSq hAz]
    simp only [EuclideanSpace.single, tailVec_single_zero, WithLp.ofLp_zero, zero_dotProduct,
      mul_zero, add_zero, srz]
    field_simp [hαz_pos.ne']
  · have hbar_vel : velDerivHalfSq (fun xbar ybar ↦ baseAlpha Abar xbar ybar)
        (tailVec z) (tailVec y) (EuclideanSpace.single k 1) =
        (Abar (tailVec z) *ᵥ (tailVec y).ofLp) k := by
      have hhalf_bar : halfSq (baseAlpha Abar (tailVec z)) =
          fun ybar : EuclideanSpace ℝ (Fin m) ↦
            (1 / 2 : ℝ) * (ybar.ofLp ⬝ᵥ (Abar (tailVec z) *ᵥ ybar.ofLp)) := by
        ext ybar; rw [halfSq_apply, baseAlpha_apply, sq_riemannianNorm hAz.posSemidef ybar]; ring
      have hfd_bar := ((barQuadBilin (Abar (tailVec z))).isBoundedBilinearMap.hasFDerivAt
        (tailVec y, tailVec y)).comp
        (g := fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
          barQuadBilin (Abar (tailVec z)) p.1 p.2)
        (f := fun z' : EuclideanSpace ℝ (Fin m) ↦ (z', z')) (tailVec y)
        ((hasFDerivAt_id (tailVec y)).prodMk (hasFDerivAt_id (tailVec y)))
      rw [velDerivHalfSq_apply, hhalf_bar]
      have h1 := ((hfd_bar.const_mul (1 / 2 : ℝ)).fderiv)
      have hval := DFunLike.congr_fun h1 (EuclideanSpace.single k 1)
      change fderiv ℝ (fun ybar : EuclideanSpace ℝ (Fin m) ↦
        (1 / 2 : ℝ) * barQuadBilin (Abar (tailVec z)) ybar ybar) (tailVec y)
        (EuclideanSpace.single k 1) = _ at hval
      change fderiv ℝ (fun ybar : EuclideanSpace ℝ (Fin m) ↦
        (1 / 2 : ℝ) * barQuadBilin (Abar (tailVec z)) ybar ybar) (tailVec y)
        (EuclideanSpace.single k 1) = _
      rw [hval]
      simp only [IsBoundedBilinearMap.deriv_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        barQuadBilin_symm hAz (tailVec y)]
      simp [barQuadBilin, dotProduct, mulVec, EuclideanSpace.single]
      ring
    rw [hvel_u (EuclideanSpace.single k.succ 1), hqz_val,
      fderiv_warpedRatio_single_succ hAz hy k, fderiv_baseAlphaSq hAz, hbar_vel, warpedChi_def]
    simp only [one_div, baseAlpha_apply, riemannianNorm_apply, tailVec_single_succ,
      PiLp.ofLp_single, single_dotProduct, one_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, inv_mul_cancel_left₀]
    have hsqrt_ne :
        √((tailVec y).ofLp ⬝ᵥ Abar (tailVec z) *ᵥ (tailVec y).ofLp) ≠ 0 := by
      simpa [baseAlpha_apply, riemannianNorm_apply] using hαz_pos.ne'
    field_simp [hsqrt_ne]; ring

private lemma differentiableAt_velDerivHalfSq_baseAlpha_pos
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ 2 Abar Ubar)
    {xbar : EuclideanSpace ℝ (Fin m)} (ybar : EuclideanSpace ℝ (Fin m))
    (hxbar : xbar ∈ Ubar) (hA : ∀ xbar' ∈ Ubar, (Abar xbar').PosDef) (k : Fin m) :
    DifferentiableAt ℝ
      (fun xbar' ↦ velDerivHalfSq (fun x' y' ↦ baseAlpha Abar x' y') xbar' ybar
        (EuclideanSpace.single k 1)) xbar := by
  let evM : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦
        (1 / 2 : ℝ) * (∑ j : Fin m, ybar j * M j k + ∑ j : Fin m, M k j * ybar j),
      map_add' := fun M₁ M₂ ↦ by
        simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]; ring,
      map_smul' := fun c M ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 : ∑ j : Fin m, ybar j * (c * M j k) = c * ∑ j : Fin m, ybar j * M j k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        have h2 : ∑ j : Fin m, (c * M k j) * ybar j = c * ∑ j : Fin m, M k j * ybar j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1, h2]; ring }
  have hd_ev : DifferentiableAt ℝ (evM ∘ Abar) xbar :=
    evM.differentiableAt.comp xbar ((hA_cd.contDiffAt (hUbar.mem_nhds hxbar)).differentiableAt
      (by simp))
  have heq : (fun xbar' ↦ velDerivHalfSq (fun x' y' ↦ baseAlpha Abar x' y') xbar' ybar
      (EuclideanSpace.single k 1)) =ᶠ[𝓝 xbar] evM ∘ Abar := by
    filter_upwards [hUbar.mem_nhds hxbar] with xbar' hxb'
    have hhalf_bar : halfSq (baseAlpha Abar xbar') =
        fun y' : EuclideanSpace ℝ (Fin m) ↦
          (1 / 2 : ℝ) * barQuadBilin (Abar xbar') y' y' := by
      ext y'
      rw [halfSq_apply, baseAlpha_apply, sq_riemannianNorm (hA xbar' hxb').posSemidef y']
      dsimp [barQuadBilin]; ring
    have hfd_bar := ((barQuadBilin (Abar xbar')).isBoundedBilinearMap.hasFDerivAt
      (ybar, ybar)).comp
      (g := fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        barQuadBilin (Abar xbar') p.1 p.2)
      (f := fun z' : EuclideanSpace ℝ (Fin m) ↦ (z', z')) ybar
      ((hasFDerivAt_id ybar).prodMk (hasFDerivAt_id ybar))
    have h2 := (hfd_bar.const_mul (1 / 2 : ℝ)).fderiv
    have hval := DFunLike.congr_fun h2 (EuclideanSpace.single k 1)
    rw [velDerivHalfSq_apply, hhalf_bar]
    change fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin m) ↦
      (1 / 2 : ℝ) * barQuadBilin (Abar xbar') y' y') ybar
      (EuclideanSpace.single k 1) = _ at hval
    change fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin m) ↦
      (1 / 2 : ℝ) * barQuadBilin (Abar xbar') y' y') ybar
      (EuclideanSpace.single k 1) = _
    rw [hval]
    simp [barQuadBilin, dotProduct, mulVec, EuclideanSpace.single, evM]
  exact hd_ev.congr_of_eventuallyEq heq

private lemma differentiableAt_uncurry_warpedChi_of_contDiffOn
    {w ws : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    {p : ℝ × ℝ} (hp : p ∈ Wdom) :
    DifferentiableAt ℝ (Function.uncurry (warpedChi w ws)) p := by
  have heq : Function.uncurry (warpedChi w ws) =
      fun q : ℝ × ℝ ↦ 2 * Function.uncurry w q - q.2 * Function.uncurry ws q := by
    ext q; simp [Function.uncurry, warpedChi_def]
  rw [heq]
  have hw_d : DifferentiableAt ℝ (Function.uncurry w) p :=
    (hw_cd.contDiffAt (hWdom.mem_nhds hp)).differentiableAt (by simp)
  have hws_d : DifferentiableAt ℝ (Function.uncurry ws) p :=
    differentiableAt_uncurry_ws_of_contDiffOn hWdom hw_cd hws hp
  exact (hw_d.const_mul 2).sub (differentiableAt_snd.mul hws_d)

private lemma eventually_posDef_tailVec
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) :
    ∀ᶠ z in 𝓝 x, (Abar (tailVec z)).PosDef :=
  Filter.Eventually.mono
    (tailVecCLM.continuous.continuousAt.preimage_mem_nhds (hUbar.mem_nhds hxbar))
    fun z hz ↦ hA (tailVec z) hz

private lemma differentiableAt_velDerivHalfSq_warpedFinslerOfW
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ 2 Abar Ubar)
    {w ws : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hxW : (x 0, warpedRatio Abar x y) ∈ Wdom) :
    DifferentiableAt ℝ (fun z ↦ velDerivHalfSq (warpedFinslerOfW Abar w) z y) x := by
  let pmap : EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ := fun z ↦ (z 0, warpedRatio Abar z y)
  have hα_cd := contDiffAt_pos_baseAlpha hUbar hA_cd hxbar hA hy
  have hα_d : DifferentiableAt ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x :=
    hα_cd.differentiableAt (by simp)
  obtain ⟨hsr_d, _⟩ := fderiv_pos_warpedRatio hUbar hA_cd hxbar hA hy
  have hp_d : DifferentiableAt ℝ pmap x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).differentiableAt.prodMk hsr_d
  have hws_d : DifferentiableAt ℝ (Function.uncurry ws) (pmap x) :=
    differentiableAt_uncurry_ws_of_contDiffOn hWdom hw_cd hws hxW
  have hchi_d : DifferentiableAt ℝ (Function.uncurry (warpedChi w ws)) (pmap x) :=
    differentiableAt_uncurry_warpedChi_of_contDiffOn hWdom hw_cd hws hxW
  have hA_nhds := eventually_posDef_tailVec hUbar hxbar hA
  have hW_nhds : ∀ᶠ z in 𝓝 x, pmap z ∈ Wdom :=
    hp_d.continuousAt.preimage_mem_nhds (hWdom.mem_nhds hxW)
  refine differentiableAt_clm_of_basis fun i ↦ ?_
  refine Fin.cases ?_ ?_ i
  · have heq0 :
        (fun z ↦ velDerivHalfSq (warpedFinslerOfW Abar w) z y (EuclideanSpace.single 0 1)) =ᶠ[𝓝 x]
        fun z ↦ ((1 / 2 : ℝ) * baseAlpha Abar (tailVec z) (tailVec y)) *
          Function.uncurry ws (pmap z) := by
      filter_upwards [hA_nhds, hW_nhds] with z hAz hzW
      exact (velDerivHalfSq_warpedFinslerOfW_coords hWdom hw_nonneg hws hAz hy hzW).1
    rw [heq0.differentiableAt_iff]
    exact (hα_d.const_mul (1 / 2 : ℝ)).mul (hws_d.comp x hp_d)
  · intro k
    have heqk : (fun z ↦ velDerivHalfSq (warpedFinslerOfW Abar w) z y
        (EuclideanSpace.single k.succ 1)) =ᶠ[𝓝 x]
        fun z ↦ ((1 / 2 : ℝ) * Function.uncurry (warpedChi w ws) (pmap z)) *
          velDerivHalfSq (fun xbar ybar ↦ baseAlpha Abar xbar ybar) (tailVec z) (tailVec y)
            (EuclideanSpace.single k 1) := by
      filter_upwards [hA_nhds, hW_nhds] with z hAz hzW
      exact (velDerivHalfSq_warpedFinslerOfW_coords hWdom hw_nonneg hws hAz hy hzW).2 k
    rw [heqk.differentiableAt_iff]
    have hbar_d := (differentiableAt_velDerivHalfSq_baseAlpha_pos hUbar hA_cd (tailVec y)
      hxbar hA k).comp x tailVecCLM.differentiableAt
    exact ((hchi_d.comp x hp_d).const_mul (1 / 2 : ℝ)).mul hbar_d

private lemma sprayRHS_warpedFinslerOfW_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ 2 Abar Ubar)
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hxW : (x 0, warpedRatio Abar x y) ∈ Wdom) :
    sprayRHS (warpedFinslerOfW Abar w) x y (EuclideanSpace.single 0 1) =
      (1 / 2 : ℝ) * (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 *
        (warpedRatio Abar x y * wrs (x 0) (warpedRatio Abar x y) -
          wr (x 0) (warpedRatio Abar x y)) +
      (1 / 2 : ℝ) * warpedChiS ws wss (x 0) (warpedRatio Abar x y) *
        fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x y := by
  let pmap : EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ := fun z ↦ (z 0, warpedRatio Abar z y)
  have hα_cd := contDiffAt_pos_baseAlpha hUbar hA_cd hxbar hA hy
  have hα_d : DifferentiableAt ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x :=
    hα_cd.differentiableAt (by simp)
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) :=
    riemannianNorm_pos (hA _ hxbar) hy
  obtain ⟨hsr_d, hsr_fd⟩ := fderiv_pos_warpedRatio hUbar hA_cd hxbar hA hy
  have hp_d : DifferentiableAt ℝ pmap x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).differentiableAt.prodMk hsr_d
  have hws_d : DifferentiableAt ℝ (Function.uncurry ws) (pmap x) :=
    differentiableAt_uncurry_ws_of_contDiffOn hWdom hw_cd hws hxW
  have hA_nhds := eventually_posDef_tailVec hUbar hxbar hA
  have hW_nhds : ∀ᶠ z in 𝓝 x, pmap z ∈ Wdom :=
    hp_d.continuousAt.preimage_mem_nhds (hWdom.mem_nhds hxW)
  have heq :
      (fun z ↦ velDerivHalfSq (warpedFinslerOfW Abar w) z y (EuclideanSpace.single 0 1)) =ᶠ[𝓝 x]
      fun z ↦ ((1 / 2 : ℝ) * baseAlpha Abar (tailVec z) (tailVec y)) *
        Function.uncurry ws (pmap z) := by
    filter_upwards [hA_nhds, hW_nhds] with z hAz hzW
    exact (velDerivHalfSq_warpedFinslerOfW_coords hWdom hw_nonneg hws hAz hy hzW).1
  have hvel_d := differentiableAt_velDerivHalfSq_warpedFinslerOfW hUbar hA_cd hWdom hw_cd hw_nonneg
    hws hxbar hA hy hxW
  have h1 : fderiv ℝ (fun z ↦ velDerivHalfSq (warpedFinslerOfW Abar w) z y) x y
      (EuclideanSpace.single 0 1) =
      fderiv ℝ (fun z ↦ velDerivHalfSq (warpedFinslerOfW Abar w) z y
        (EuclideanSpace.single 0 1)) x y := by
    have hval := DFunLike.congr_fun
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).hasFDerivAt.comp
        x hvel_d.hasFDerivAt).fderiv y
    change fderiv ℝ (fun z ↦ velDerivHalfSq (warpedFinslerOfW Abar w) z y
      (EuclideanSpace.single 0 1)) x y =
      fderiv ℝ (fun z ↦ velDerivHalfSq (warpedFinslerOfW Abar w) z y) x y
        (EuclideanSpace.single 0 1) at hval
    exact hval.symm
  have hprod := ((hα_d.hasFDerivAt.const_mul (1 / 2 : ℝ)).mul
    (hws_d.hasFDerivAt.comp x hp_d.hasFDerivAt)).fderiv
  have hp_y : fderiv ℝ pmap x y =
      (y 0, -(warpedRatio Abar x y / baseAlpha Abar (tailVec x) (tailVec y)) *
        fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x y) := by
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).hasFDerivAt (x := x)).prodMk
      hsr_d.hasFDerivAt
    have hv := DFunLike.congr_fun h2.fderiv y
    change fderiv ℝ pmap x y = _ at hv
    rw [hv]; simp [hsr_fd]
  have hy0 : y 0 = warpedRatio Abar x y * baseAlpha Abar (tailVec x) (tailVec y) := by
    rw [warpedRatio_def, div_mul_cancel₀ _ hα_pos.ne']
  rw [sprayRHS_apply,
    posDerivHalfSq_warpedFinslerOfW_zero hUbar hA_cd hWdom hw_cd hw_nonneg hws hwr hxbar hA hy hxW,
    h1, heq.fderiv_eq]
  change fderiv ℝ ((fun z ↦ (1 / 2 : ℝ) * baseAlpha Abar (tailVec z) (tailVec y)) *
    (Function.uncurry ws ∘ pmap)) x y - _ = _
  rw [hprod]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp_apply, hp_y, fderiv_uncurry_two_vars hws_d (hwrs _ hxW) (hwss _ hxW),
    hy0, warpedChiS_def]
  set α := baseAlpha Abar (tailVec x) (tailVec y)
  dsimp [pmap, Function.uncurry]
  field_simp [hα_pos.ne']; ring

private lemma sprayRHS_warpedFinslerOfW_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ 2 Abar Ubar)
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hxW : (x 0, warpedRatio Abar x y) ∈ Wdom) (k : Fin m) :
    sprayRHS (warpedFinslerOfW Abar w) x y (EuclideanSpace.single k.succ 1) =
      (1 / 2 : ℝ) * warpedChi w ws (x 0) (warpedRatio Abar x y) *
        sprayRHS (fun xbar ybar ↦ baseAlpha Abar xbar ybar) (tailVec x) (tailVec y)
          (EuclideanSpace.single k 1) +
      (1 / 2 : ℝ) * (warpedRatio Abar x y * baseAlpha Abar (tailVec x) (tailVec y) *
          (2 * wr (x 0) (warpedRatio Abar x y) -
            warpedRatio Abar x y * wrs (x 0) (warpedRatio Abar x y)) -
        (warpedRatio Abar x y / baseAlpha Abar (tailVec x) (tailVec y)) *
          warpedChiS ws wss (x 0) (warpedRatio Abar x y) *
          fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x y) *
        velDerivHalfSq (fun xbar ybar ↦ baseAlpha Abar xbar ybar) (tailVec x) (tailVec y)
          (EuclideanSpace.single k 1) := by
  let Fbar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun xbar ybar ↦ baseAlpha Abar xbar ybar
  let pmap : EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ := fun z ↦ (z 0, warpedRatio Abar z y)
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) :=
    riemannianNorm_pos (hA _ hxbar) hy
  obtain ⟨hsr_d, hsr_fd⟩ := fderiv_pos_warpedRatio hUbar hA_cd hxbar hA hy
  have hp_d : DifferentiableAt ℝ pmap x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).differentiableAt.prodMk hsr_d
  have hchi_d : DifferentiableAt ℝ (Function.uncurry (warpedChi w ws)) (pmap x) :=
    differentiableAt_uncurry_warpedChi_of_contDiffOn hWdom hw_cd hws hxW
  have hbar_d := differentiableAt_velDerivHalfSq_baseAlpha_pos hUbar hA_cd (tailVec y) hxbar hA k
  have hA_nhds := eventually_posDef_tailVec hUbar hxbar hA
  have hW_nhds : ∀ᶠ z in 𝓝 x, pmap z ∈ Wdom :=
    hp_d.continuousAt.preimage_mem_nhds (hWdom.mem_nhds hxW)
  have heq : (fun z ↦ velDerivHalfSq (warpedFinslerOfW Abar w) z y
      (EuclideanSpace.single k.succ 1)) =ᶠ[𝓝 x]
      fun z ↦ ((1 / 2 : ℝ) * Function.uncurry (warpedChi w ws) (pmap z)) *
        velDerivHalfSq Fbar (tailVec z) (tailVec y) (EuclideanSpace.single k 1) := by
    filter_upwards [hA_nhds, hW_nhds] with z hAz hzW
    exact (velDerivHalfSq_warpedFinslerOfW_coords hWdom hw_nonneg hws hAz hy hzW).2 k
  have hvel_d := differentiableAt_velDerivHalfSq_warpedFinslerOfW hUbar hA_cd hWdom hw_cd hw_nonneg
    hws hxbar hA hy hxW
  have h1 : fderiv ℝ (fun z ↦ velDerivHalfSq (warpedFinslerOfW Abar w) z y) x y
      (EuclideanSpace.single k.succ 1) =
      fderiv ℝ (fun z ↦ velDerivHalfSq (warpedFinslerOfW Abar w) z y
        (EuclideanSpace.single k.succ 1)) x y := by
    have hval := DFunLike.congr_fun
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k.succ 1)).hasFDerivAt.comp
        x hvel_d.hasFDerivAt).fderiv y
    change fderiv ℝ (fun z ↦ velDerivHalfSq (warpedFinslerOfW Abar w) z y
      (EuclideanSpace.single k.succ 1)) x y =
      fderiv ℝ (fun z ↦ velDerivHalfSq (warpedFinslerOfW Abar w) z y) x y
        (EuclideanSpace.single k.succ 1) at hval
    exact hval.symm
  have hbar_comp := hbar_d.hasFDerivAt.comp x tailVecCLM.hasFDerivAt
  have hprod := (((hchi_d.hasFDerivAt.comp x hp_d.hasFDerivAt).const_mul (1 / 2 : ℝ)).mul
    hbar_comp).fderiv
  have hbar_all_d : DifferentiableAt ℝ (fun xbar ↦ velDerivHalfSq Fbar xbar (tailVec y))
      (tailVec x) :=
    differentiableAt_clm_of_basis fun j ↦
      differentiableAt_velDerivHalfSq_baseAlpha_pos hUbar hA_cd (tailVec y) hxbar hA j
  have hbar_eval : fderiv ℝ (fun xbar ↦ velDerivHalfSq Fbar xbar (tailVec y)
      (EuclideanSpace.single k 1)) (tailVec x) (tailVec y) =
      fderiv ℝ (fun xbar ↦ velDerivHalfSq Fbar xbar (tailVec y)) (tailVec x) (tailVec y)
        (EuclideanSpace.single k 1) := by
    have hval := DFunLike.congr_fun
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).hasFDerivAt.comp
        (tailVec x) hbar_all_d.hasFDerivAt).fderiv (tailVec y)
    change fderiv ℝ (fun xbar ↦ velDerivHalfSq Fbar xbar (tailVec y)
      (EuclideanSpace.single k 1)) (tailVec x) (tailVec y) =
      fderiv ℝ (fun xbar ↦ velDerivHalfSq Fbar xbar (tailVec y)) (tailVec x) (tailVec y)
        (EuclideanSpace.single k 1) at hval
    exact hval
  have hp_y : fderiv ℝ pmap x y =
      (y 0, -(warpedRatio Abar x y / baseAlpha Abar (tailVec x) (tailVec y)) *
        fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x y) := by
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).hasFDerivAt (x := x)).prodMk
      hsr_d.hasFDerivAt
    have hv := DFunLike.congr_fun h2.fderiv y
    change fderiv ℝ pmap x y = _ at hv
    rw [hv]; simp [hsr_fd]
  have hchi_r : HasDerivAt (fun r' ↦ warpedChi w ws r' (pmap x).2)
      (2 * wr (pmap x).1 (pmap x).2 - (pmap x).2 * wrs (pmap x).1 (pmap x).2) (pmap x).1 :=
    ((hwr _ hxW).const_mul 2).sub ((hwrs _ hxW).const_mul (pmap x).2)
  have hchi_s : HasDerivAt (fun s' ↦ warpedChi w ws (pmap x).1 s')
      (warpedChiS ws wss (pmap x).1 (pmap x).2) (pmap x).2 := by
    have hd1 := ((hws _ hxW).const_mul 2).sub ((hasDerivAt_id' _).mul (hwss _ hxW))
    refine hd1.congr_deriv ?_
    simp [warpedChiS_def]; ring
  have hy0 : y 0 = warpedRatio Abar x y * baseAlpha Abar (tailVec x) (tailVec y) := by
    rw [warpedRatio_def, div_mul_cancel₀ _ hα_pos.ne']
  rw [sprayRHS_apply,
    posDerivHalfSq_warpedFinslerOfW_succ hUbar hA_cd hWdom hw_cd hw_nonneg hws hwr
      hxbar hA hy hxW k,
    h1, heq.fderiv_eq]
  change fderiv ℝ ((fun z ↦ (1 / 2 : ℝ) * (Function.uncurry (warpedChi w ws) ∘ pmap) z) *
    ((fun xbar' ↦ velDerivHalfSq (fun x' y' ↦ baseAlpha Abar x' y') xbar' (tailVec y)
      (EuclideanSpace.single k 1)) ∘ tailVec)) x y - _ = _
  rw [hprod]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, tailVecCLM_apply, smul_eq_mul,
    Function.comp_apply, hp_y,
    fderiv_uncurry_two_vars hchi_d (g := warpedChi w ws)
      (gr := fun r' s' ↦ 2 * wr r' s' - s' * wrs r' s') (gs := warpedChiS ws wss)
      hchi_r hchi_s,
    sprayRHS_apply, hy0]
  dsimp only [Fbar] at hbar_eval
  rw [hbar_eval]
  dsimp [pmap, Function.uncurry, Fbar]
  ring

private lemma baseAlpha_sprayRHS_self_half
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ 2 Abar Ubar)
    {x : EuclideanSpace ℝ (Fin (m + 1))} {ybar : EuclideanSpace ℝ (Fin m)}
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hybar : ybar ≠ 0) :
    (ybar.ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ
      (sprayCoeff (fun xbar' ybar' ↦ baseAlpha Abar xbar' ybar') (tailVec x) ybar).ofLp)) =
      (1 / 2 : ℝ) * baseAlpha Abar (tailVec x) ybar *
        fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) ybar) x (joinVec 0 ybar) := by
  let Fbar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun xbar' ybar' ↦ baseAlpha Abar xbar' ybar'
  let Gbar := sprayCoeff Fbar (tailVec x) ybar
  have hFxbar : IsMinkowskiNorm (Fbar (tailVec x)) :=
    (isSmoothFinslerMetricOn_riemannianMetric
      (A := fun _ : EuclideanSpace ℝ (Fin m) ↦ Abar (tailVec x))
      (U := Set.univ) contDiffOn_const (fun _ _ ↦ hA _ hxbar)).2 (tailVec x) (Set.mem_univ _)
  have hAT : (Abar (tailVec x))ᵀ = Abar (tailVec x) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (hA _ hxbar).isHermitian.eq
  have hquad : ybar.ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ Gbar.ofLp) =
      Gbar.ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ ybar.ofLp) := by
    rw [dotProduct_mulVec, ← vecMul_transpose, hAT, dotProduct_comm]
  have hbilin : fundamentalTensor (Fbar (tailVec x)) ybar ((2 : ℝ) • Gbar) ybar =
      2 * (Gbar.ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ ybar.ofLp)) := by
    have hgb : fundamentalTensor (Fbar (tailVec x)) ybar ((2 : ℝ) • Gbar) ybar =
        ((2 : ℝ) • Gbar).ofLp ⬝ᵥ
          (fundamentalMatrix (Fbar (tailVec x)) ybar *ᵥ ybar.ofLp) := by
      rw [dotProduct_mulVec_fundamentalMatrix_bilinear]
    dsimp only [Fbar] at hgb ⊢
    have hfm : fundamentalMatrix (fun ybar' ↦ baseAlpha Abar (tailVec x) ybar') ybar =
        Abar (tailVec x) := by
      simp_rw [baseAlpha_def]; exact fundamentalMatrix_riemannianNorm (hA _ hxbar) ybar
    rw [hgb, hfm, WithLp.ofLp_smul]
    simp [smul_dotProduct]
  have h2G := fundamentalTensor_two_smul_sprayCoeff hFxbar hybar ybar
  rw [hbilin] at h2G
  have hvel_eq : ∀ xbar' ∈ Ubar, velDerivHalfSq Fbar xbar' ybar ybar =
      (baseAlpha Abar xbar' ybar) ^ 2 := by
    intro xbar' hxb'
    have hhalf_bar : halfSq (baseAlpha Abar xbar') =
        fun y' : EuclideanSpace ℝ (Fin m) ↦
          (1 / 2 : ℝ) * barQuadBilin (Abar xbar') y' y' := by
      ext y'
      rw [halfSq_apply, baseAlpha_apply, sq_riemannianNorm (hA xbar' hxb').posSemidef y']
      dsimp [barQuadBilin]; ring
    have hfd_bar := ((barQuadBilin (Abar xbar')).isBoundedBilinearMap.hasFDerivAt
      (ybar, ybar)).comp
      (g := fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        barQuadBilin (Abar xbar') p.1 p.2)
      (f := fun z : EuclideanSpace ℝ (Fin m) ↦ (z, z)) ybar
      ((hasFDerivAt_id ybar).prodMk (hasFDerivAt_id ybar))
    rw [velDerivHalfSq_apply, hhalf_bar]
    have h1 := ((hfd_bar.const_mul (1 / 2 : ℝ)).fderiv)
    have hval := DFunLike.congr_fun h1 ybar
    change fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin m) ↦
      (1 / 2 : ℝ) * barQuadBilin (Abar xbar') y' y') ybar ybar = _ at hval
    rw [hval, baseAlpha_apply, sq_riemannianNorm (hA xbar' hxb').posSemidef ybar]
    simp only [IsBoundedBilinearMap.deriv_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    change (1 / 2 : ℝ) * (ybar.ofLp ⬝ᵥ (Abar xbar' *ᵥ ybar.ofLp) +
      ybar.ofLp ⬝ᵥ (Abar xbar' *ᵥ ybar.ofLp)) = _
    ring
  have hpos_eq : (fun xbar' ↦ halfSq (Fbar xbar') ybar) =
      fun xbar' ↦ (1 / 2 : ℝ) * (baseAlpha Abar xbar' ybar) ^ 2 := by
    ext xbar'; rw [halfSq_apply]; ring
  have hα_cd := contDiffAt_pos_baseAlpha hUbar hA_cd hxbar hA hybar
  have hα_g : DifferentiableAt ℝ (fun xbar' ↦ baseAlpha Abar xbar' ybar) (tailVec x) :=
    differentiableAt_slice_of_comp_tailVec x (hα_cd.differentiableAt (by simp))
  have hcomp_z : fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) ybar) x (joinVec 0 ybar) =
      fderiv ℝ (fun xbar' ↦ baseAlpha Abar xbar' ybar) (tailVec x) ybar := by
    have hc := (hα_g.hasFDerivAt.comp x tailVecCLM.hasFDerivAt).fderiv
    have hval := DFunLike.congr_fun hc (joinVec 0 ybar)
    change fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) ybar) x (joinVec 0 ybar) =
      fderiv ℝ (fun xbar' ↦ baseAlpha Abar xbar' ybar) (tailVec x) ybar at hval
    exact hval
  have hvel_d : DifferentiableAt ℝ (fun xbar' ↦ velDerivHalfSq Fbar xbar' ybar) (tailVec x) :=
    differentiableAt_clm_of_basis fun j ↦
      differentiableAt_velDerivHalfSq_baseAlpha_pos hUbar hA_cd ybar hxbar hA j
  have h1 : fderiv ℝ (fun xbar' ↦ velDerivHalfSq Fbar xbar' ybar) (tailVec x) ybar ybar =
      fderiv ℝ (fun xbar' ↦ velDerivHalfSq Fbar xbar' ybar ybar) (tailVec x) ybar := by
    have hval := DFunLike.congr_fun
      ((ContinuousLinearMap.apply ℝ ℝ ybar).hasFDerivAt.comp (tailVec x) hvel_d.hasFDerivAt).fderiv
      ybar
    change fderiv ℝ (fun xbar' ↦ velDerivHalfSq Fbar xbar' ybar ybar) (tailVec x) ybar =
      fderiv ℝ (fun xbar' ↦ velDerivHalfSq Fbar xbar' ybar) (tailVec x) ybar ybar at hval
    exact hval.symm
  have hvel_ev : (fun xbar' ↦ velDerivHalfSq Fbar xbar' ybar ybar) =ᶠ[𝓝 (tailVec x)]
      fun xbar' ↦ (baseAlpha Abar xbar' ybar) ^ 2 :=
    Filter.eventually_of_mem (hUbar.mem_nhds hxbar) hvel_eq
  have hfd_sq := (hα_g.hasFDerivAt.pow 2).fderiv
  have hfd_half := ((hα_g.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).fderiv
  rw [sprayRHS_apply, posDerivHalfSq_apply, h1, hvel_ev.fderiv_eq, hpos_eq] at h2G
  have hv_sq := DFunLike.congr_fun hfd_sq ybar
  have hv_half := DFunLike.congr_fun hfd_half ybar
  change fderiv ℝ (fun xbar' ↦ (baseAlpha Abar xbar' ybar) ^ 2) (tailVec x) ybar = _ at hv_sq
  change fderiv ℝ (fun xbar' ↦ (1 / 2 : ℝ) * (baseAlpha Abar xbar' ybar) ^ 2)
    (tailVec x) ybar = _ at hv_half
  rw [hv_sq, hv_half] at h2G
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h2G
  rw [hquad, hcomp_z]
  linarith

private lemma sprayCoeff_warpedFinslerOfW_eq_of_posDef
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ 2 Abar Ubar)
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hxW : (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hcd : ContDiffAt ℝ 2 (halfSq (warpedFinslerOfW Abar w x)) y)
    (hpd : (fundamentalMatrix (warpedFinslerOfW Abar w x) y).PosDef)
    (hΛ : warpedLambda w ws wss (x 0) (warpedRatio Abar x y) ≠ 0) :
    sprayCoeff (warpedFinslerOfW Abar w) x y =
      joinVec
        (warpedPhi w ws wss wr wrs (x 0) (warpedRatio Abar x y) *
          (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2)
        (sprayCoeff (fun xbar ybar ↦ baseAlpha Abar xbar ybar) (tailVec x) (tailVec y) +
          (warpedPsi w ws wss wr wrs (x 0) (warpedRatio Abar x y) *
            baseAlpha Abar (tailVec x) (tailVec y)) • tailVec y) := by
  let F := warpedFinslerOfW Abar w
  let Fbar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun xbar ybar ↦ baseAlpha Abar xbar ybar
  let s := warpedRatio Abar x y
  let α := baseAlpha Abar (tailVec x) (tailVec y)
  let Gbar := sprayCoeff Fbar (tailVec x) (tailVec y)
  let Φ := warpedPhi w ws wss wr wrs (x 0) s
  let Ψ := warpedPsi w ws wss wr wrs (x 0) s
  let Gstar : EuclideanSpace ℝ (Fin (m + 1)) := joinVec (Φ * α ^ 2) (Gbar + (Ψ * α) • tailVec y)
  have hAx : (Abar (tailVec x)).PosDef := hA _ hxbar
  have hα_pos : 0 < α := riemannianNorm_pos hAx hy
  have hy_ne : y ≠ 0 := by intro h0; apply hy; ext i; simp [h0, tailVec_apply]
  have hslice_nhds : ∀ᶠ s' in 𝓝 s, (x 0, s') ∈ Wdom :=
    (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (hWdom.mem_nhds hxW)
  have hw_nonneg' : ∀ᶠ s' in 𝓝 s, 0 ≤ w (x 0) s' :=
    hslice_nhds.mono fun s' hs' ↦ hw_nonneg (x 0, s') hs'
  have hws' : ∀ᶠ s' in 𝓝 s, HasDerivAt (w (x 0)) (ws (x 0) s') s' :=
    hslice_nhds.mono fun s' hs' ↦ hws (x 0, s') hs'
  have hwss' : HasDerivAt (ws (x 0)) (wss (x 0) s) s := hwss (x 0, s) hxW
  have hGbar_dot : (tailVec y).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ Gbar.ofLp) =
      (1 / 2 : ℝ) * α *
        fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x (joinVec 0 (tailVec y)) :=
    baseAlpha_sprayRHS_self_half hUbar hA_cd hxbar hA hy
  have hα_fderiv_y : fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x y =
      fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x (joinVec 0 (tailVec y)) := by
    let g : EuclideanSpace ℝ (Fin m) → ℝ := fun xbar ↦ baseAlpha Abar xbar (tailVec y)
    have hα_cd := contDiffAt_pos_baseAlpha hUbar hA_cd hxbar hA hy
    have hα_g : DifferentiableAt ℝ g (tailVec x) :=
      differentiableAt_slice_of_comp_tailVec x (hα_cd.differentiableAt (by simp))
    have hc := (hα_g.hasFDerivAt.comp x tailVecCLM.hasFDerivAt).fderiv
    have hy1 := DFunLike.congr_fun hc y
    have hy2 := DFunLike.congr_fun hc (joinVec 0 (tailVec y))
    change fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x y =
      fderiv ℝ g (tailVec x) (tailVec y) at hy1
    change fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x (joinVec 0 (tailVec y)) =
      fderiv ℝ g (tailVec x) (tailVec y) at hy2
    exact hy1.trans hy2.symm
  have hbilin_basis : ∀ i : Fin (m + 1),
      fundamentalTensor (F x) y ((2 : ℝ) • Gstar) (EuclideanSpace.single i 1) =
      sprayRHS F x y (EuclideanSpace.single i 1) := by
    intro i
    have hrow : fundamentalTensor (F x) y ((2 : ℝ) • Gstar) (EuclideanSpace.single i 1) =
        2 * (fundamentalMatrix (F x) y i 0 * (Φ * α ^ 2) +
          ∑ j : Fin m, fundamentalMatrix (F x) y i j.succ *
            (Gbar j + Ψ * α * (tailVec y) j)) := by
      have hft := dotProduct_mulVec_fundamentalMatrix_bilinear
        (F := F x) (y := y) (u := (2 : ℝ) • Gstar) (v := EuclideanSpace.single i 1)
      simp only [← WithLp.ofLp_smul, WithLp.toLp_ofLp] at hft
      have hgsymm : ∀ a b : Fin (m + 1),
          fundamentalMatrix (F x) y a b = fundamentalMatrix (F x) y b a := fun a b ↦
        (fundamentalMatrix_isSymm hcd).apply b a
      rw [← hft]
      dsimp only [F] at hgsymm ⊢
      have he_single : ∀ a : Fin (m + 1),
          (EuclideanSpace.single i (1 : ℝ)).ofLp a = if a = i then 1 else 0 := fun a ↦ by
        simp [EuclideanSpace.single]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
        Fin.sum_univ_succ, Gstar, joinVec_apply_zero, joinVec_apply_succ, tailVec_apply,
        he_single, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hgsymm 0 i, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hgsymm j.succ i]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tailVec_apply]
        ring
    rw [hrow]
    dsimp only [F]
    refine Fin.cases ?_ ?_ i
    · rw [fundamentalMatrix_warpedFinslerOfW_zero_zero hAx hy hw_nonneg' hws' hwss',
        sprayRHS_warpedFinslerOfW_zero hUbar hA_cd hWdom hw_cd hw_nonneg hws hwss hwr hwrs
          hxbar hA hy hxW]
      simp_rw [fundamentalMatrix_warpedFinslerOfW_zero_succ hAx hy hw_nonneg' hws' hwss']
      have hAT : (Abar (tailVec x))ᵀ = Abar (tailVec x) := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hAx.isHermitian.eq
      have hdot_G : (Abar (tailVec x) *ᵥ (tailVec y).ofLp) ⬝ᵥ Gbar.ofLp =
          (tailVec y).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ Gbar.ofLp) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← vecMul_transpose, hAT, dotProduct_comm]
      have hquad_y : (Abar (tailVec x) *ᵥ (tailVec y).ofLp) ⬝ᵥ (tailVec y).ofLp = α ^ 2 := by
        rw [dotProduct_comm, ← sq_riemannianNorm hAx.posSemidef (tailVec y)]; rfl
      have hsum_j : ∑ j : Fin m,
          (1 / 2 : ℝ) * warpedChiS ws wss (x 0) s *
            ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) j / α) *
            (Gbar j + Ψ * α * (tailVec y) j) =
          (1 / 2 : ℝ) * warpedChiS ws wss (x 0) s / α *
            ((tailVec y).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ Gbar.ofLp) + Ψ * α * α ^ 2) := by
        have hterm : ∀ j : Fin m,
            (1 / 2 : ℝ) * warpedChiS ws wss (x 0) s *
              ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) j / α) *
              (Gbar j + Ψ * α * (tailVec y) j) =
            (1 / 2 : ℝ) * warpedChiS ws wss (x 0) s / α *
              ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) j * Gbar j +
                Ψ * α * ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) j * (tailVec y) j)) :=
          fun j ↦ by ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        change (Abar (tailVec x) *ᵥ (tailVec y).ofLp) ⬝ᵥ Gbar.ofLp +
          Ψ * α * ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) ⬝ᵥ (tailVec y).ofLp) = _
        rw [hdot_G, hquad_y]
      rw [hsum_j, hGbar_dot, hα_fderiv_y]
      dsimp only [Φ, Ψ]
      rw [warpedPhi_def, warpedPsi_def, warpedU_def, warpedV_def, warpedW_def, warpedX_def]
      dsimp only
      have hdet_id := wss_mul_warpedChi_sub_sq_warpedChiS w ws wss (x 0) s
      have hΛ' : warpedLambda w ws wss (x 0) s ≠ 0 := hΛ
      field_simp [hα_pos.ne', hΛ']
      rw [← hdet_id]
      ring
    · intro k
      rw [fundamentalMatrix_warpedFinslerOfW_succ_zero hAx hy hw_nonneg' hws' hwss' k,
        sprayRHS_warpedFinslerOfW_succ hUbar hA_cd hWdom hw_cd hw_nonneg hws hwss hwr hwrs
          hxbar hA hy hxW k]
      simp_rw [fundamentalMatrix_warpedFinslerOfW_succ_succ hAx hy hw_nonneg' hws' hwss' k]
      have hAT : (Abar (tailVec x))ᵀ = Abar (tailVec x) := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hAx.isHermitian.eq
      have hdot_G : (Abar (tailVec x) *ᵥ (tailVec y).ofLp) ⬝ᵥ Gbar.ofLp =
          (tailVec y).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ Gbar.ofLp) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← vecMul_transpose, hAT, dotProduct_comm]
      have hquad_y : (Abar (tailVec x) *ᵥ (tailVec y).ofLp) ⬝ᵥ (tailVec y).ofLp = α ^ 2 := by
        rw [dotProduct_comm, ← sq_riemannianNorm hAx.posSemidef (tailVec y)]; rfl
      have hAG_k : 2 * (Abar (tailVec x) *ᵥ Gbar.ofLp) k =
          sprayRHS Fbar (tailVec x) (tailVec y) (EuclideanSpace.single k 1) := by
        have hFbar_mink : IsMinkowskiNorm (Fbar (tailVec x)) :=
          (isSmoothFinslerMetricOn_riemannianMetric
            (A := fun _ : EuclideanSpace ℝ (Fin m) ↦ Abar (tailVec x))
            (U := Set.univ) contDiffOn_const (fun _ _ ↦ hAx)).2 (tailVec x) (Set.mem_univ _)
        have h2G := fundamentalTensor_two_smul_sprayCoeff hFbar_mink hy
          (EuclideanSpace.single k 1)
        have hft := dotProduct_mulVec_fundamentalMatrix_bilinear
          (F := Fbar (tailVec x)) (y := tailVec y)
          (u := (2 : ℝ) • Gbar)
          (v := EuclideanSpace.single k 1)
        simp only [← WithLp.ofLp_smul, WithLp.toLp_ofLp] at hft
        change ((fundamentalTensor (Fbar (tailVec x)) (tailVec y)) ((2 : ℝ) • Gbar))
          (EuclideanSpace.single k 1) = _ at h2G
        rw [← hft] at h2G
        dsimp only [Fbar] at h2G
        have hfm : fundamentalMatrix (fun ybar ↦ baseAlpha Abar (tailVec x) ybar) (tailVec y) =
            Abar (tailVec x) := by
          simp_rw [baseAlpha_def]; exact fundamentalMatrix_riemannianNorm hAx (tailVec y)
        rw [hfm] at h2G
        have he_k : ∀ j : Fin m,
            (EuclideanSpace.single k (1 : ℝ)).ofLp j = if j = k then 1 else 0 := fun j ↦ by
          simp [EuclideanSpace.single]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, he_k,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h2G
        have hsym_k : ∑ l : Fin m, (2 * Gbar l) * Abar (tailVec x) l k =
            2 * (Abar (tailVec x) *ᵥ Gbar.ofLp) k := by
          simp only [mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hlk : Abar (tailVec x) l k = Abar (tailVec x) k l :=
            congrFun (congrFun hAT k) l
          rw [hlk]; ring
        rw [← hsym_k]
        exact h2G
      have hAy_k : (Abar (tailVec x) *ᵥ (tailVec y).ofLp) k =
          velDerivHalfSq Fbar (tailVec x) (tailVec y) (EuclideanSpace.single k 1) := by
        have hhalf_bar : halfSq (Fbar (tailVec x)) =
            fun y' : EuclideanSpace ℝ (Fin m) ↦
              (1 / 2 : ℝ) * barQuadBilin (Abar (tailVec x)) y' y' := by
          ext y'
          dsimp only [Fbar]
          rw [halfSq_apply, baseAlpha_apply, sq_riemannianNorm hAx.posSemidef y']
          dsimp [barQuadBilin]; ring
        have hfd_bar := ((barQuadBilin (Abar (tailVec x))).isBoundedBilinearMap.hasFDerivAt
          (tailVec y, tailVec y)).comp
          (g := fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
            barQuadBilin (Abar (tailVec x)) p.1 p.2)
          (f := fun z : EuclideanSpace ℝ (Fin m) ↦ (z, z)) (tailVec y)
          ((hasFDerivAt_id (tailVec y)).prodMk (hasFDerivAt_id (tailVec y)))
        rw [velDerivHalfSq_apply, hhalf_bar]
        have h1 := ((hfd_bar.const_mul (1 / 2 : ℝ)).fderiv)
        have hval := DFunLike.congr_fun h1 (EuclideanSpace.single k 1)
        change fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin m) ↦
          (1 / 2 : ℝ) * barQuadBilin (Abar (tailVec x)) y' y') (tailVec y)
          (EuclideanSpace.single k 1) = _ at hval
        change (Abar (tailVec x) *ᵥ (tailVec y).ofLp) k =
          fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin m) ↦
            (1 / 2 : ℝ) * barQuadBilin (Abar (tailVec x)) y' y') (tailVec y)
            (EuclideanSpace.single k 1)
        rw [hval]
        simp only [IsBoundedBilinearMap.deriv_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          barQuadBilin_symm hAx (tailVec y)]
        simp [barQuadBilin, dotProduct, mulVec, EuclideanSpace.single]
        ring
      have hsum_j : ∑ j : Fin m,
          ((1 / 2 : ℝ) * warpedChi w ws (x 0) s * Abar (tailVec x) k j -
            (1 / 2 : ℝ) * s * warpedChiS ws wss (x 0) s *
              (((Abar (tailVec x) *ᵥ (tailVec y).ofLp) k / α) *
               ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) j / α))) *
          (Gbar j + Ψ * α * (tailVec y) j) =
          (1 / 2 : ℝ) * warpedChi w ws (x 0) s *
            ((Abar (tailVec x) *ᵥ Gbar.ofLp) k + Ψ * α * (Abar (tailVec x) *ᵥ (tailVec y).ofLp) k) -
          (1 / 2 : ℝ) * s * warpedChiS ws wss (x 0) s *
            ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) k / α ^ 2) *
            ((tailVec y).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ Gbar.ofLp) + Ψ * α * α ^ 2) := by
        have hterm : ∀ j : Fin m,
            ((1 / 2 : ℝ) * warpedChi w ws (x 0) s * Abar (tailVec x) k j -
              (1 / 2 : ℝ) * s * warpedChiS ws wss (x 0) s *
                (((Abar (tailVec x) *ᵥ (tailVec y).ofLp) k / α) *
                 ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) j / α))) *
            (Gbar j + Ψ * α * (tailVec y) j) =
            (1 / 2 : ℝ) * warpedChi w ws (x 0) s *
              (Abar (tailVec x) k j * Gbar j + Ψ * α * (Abar (tailVec x) k j * (tailVec y) j)) -
            (1 / 2 : ℝ) * s * warpedChiS ws wss (x 0) s *
              ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) k / α ^ 2) *
              ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) j * Gbar j +
                Ψ * α * ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) j * (tailVec y) j)) :=
          fun j ↦ by ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        congr 2
        change (Abar (tailVec x) *ᵥ (tailVec y).ofLp) ⬝ᵥ Gbar.ofLp +
          Ψ * α * ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) ⬝ᵥ (tailVec y).ofLp) = _
        rw [hdot_G, hquad_y]
      rw [hsum_j, hGbar_dot, hα_fderiv_y]
      have hterm1 : 2 * ((1 / 2 : ℝ) * warpedChi w ws (x 0) s *
          (Abar (tailVec x) *ᵥ Gbar.ofLp) k) =
          (1 / 2 : ℝ) * warpedChi w ws (x 0) s *
            sprayRHS Fbar (tailVec x) (tailVec y) (EuclideanSpace.single k 1) := by
        linear_combination (1 / 2 : ℝ) * warpedChi w ws (x 0) s * hAG_k
      rw [← hAy_k]
      change 2 * ((1 / 2 : ℝ) * warpedChiS ws wss (x 0) s *
            ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) k / α) * (Φ * α ^ 2) +
          ((1 / 2 : ℝ) * warpedChi w ws (x 0) s *
              ((Abar (tailVec x) *ᵥ Gbar.ofLp) k +
                Ψ * α * (Abar (tailVec x) *ᵥ (tailVec y).ofLp) k) -
            (1 / 2 : ℝ) * s * warpedChiS ws wss (x 0) s *
              ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) k / α ^ 2) *
              ((1 / 2 : ℝ) * α * fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x
                (joinVec 0 (tailVec y)) + Ψ * α * α ^ 2))) =
        (1 / 2 : ℝ) * warpedChi w ws (x 0) s *
          sprayRHS Fbar (tailVec x) (tailVec y) (EuclideanSpace.single k 1) +
        (1 / 2 : ℝ) * (s * α * (2 * wr (x 0) s - s * wrs (x 0) s) -
          (s / α) * warpedChiS ws wss (x 0) s *
            fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x
              (joinVec 0 (tailVec y))) *
          (Abar (tailVec x) *ᵥ (tailVec y).ofLp) k
      have hdet_id := wss_mul_warpedChi_sub_sq_warpedChiS w ws wss (x 0) s
      have hΛ' : warpedLambda w ws wss (x 0) s ≠ 0 := hΛ
      have hrem : 2 * ((1 / 2 : ℝ) * warpedChiS ws wss (x 0) s *
            ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) k / α) * (Φ * α ^ 2) +
          (1 / 2 : ℝ) * warpedChi w ws (x 0) s *
            (Ψ * α * (Abar (tailVec x) *ᵥ (tailVec y).ofLp) k) -
          (1 / 2 : ℝ) * s * warpedChiS ws wss (x 0) s *
            ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) k / α ^ 2) *
            ((1 / 2 : ℝ) * α * fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x
              (joinVec 0 (tailVec y)) + Ψ * α * α ^ 2)) =
          (1 / 2 : ℝ) * (s * α * (2 * wr (x 0) s - s * wrs (x 0) s) -
            (s / α) * warpedChiS ws wss (x 0) s *
              fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec z) (tailVec y)) x
                (joinVec 0 (tailVec y))) *
            (Abar (tailVec x) *ᵥ (tailVec y).ofLp) k := by
        dsimp only [Φ, Ψ]
        rw [warpedPhi_def, warpedPsi_def, warpedU_def, warpedV_def, warpedW_def, warpedX_def]
        dsimp only
        field_simp [hα_pos.ne', hΛ']
        rw [← hdet_id]
        ring
      linear_combination hterm1 + hrem
  have hbilin_all : ∀ w_vec,
      fundamentalTensor (F x) y ((2 : ℝ) • Gstar) w_vec = sprayRHS F x y w_vec := by
    intro w_vec
    have hw_exp : w_vec = ∑ i : Fin (m + 1), w_vec i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hw_exp]
    conv_rhs => rw [hw_exp]
    simp only [map_sum, map_smul, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hb := hbilin_basis i
    simp only [map_smul, smul_apply, smul_eq_mul] at hb
    rw [hb]
  let δ := Gstar - sprayCoeff F x y
  have hsymm := FinslerGeometry.fundamentalTensor_symm hcd
  have h2G_bilin : ∀ w', fundamentalTensor (F x) y ((2 : ℝ) • sprayCoeff F x y) w' =
      sprayRHS F x y w' := fun w' ↦ by
    have hunit : IsUnit (fundamentalMatrix (F x) y).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
    let r : Fin (m + 1) → ℝ := fun j ↦ sprayRHS F x y (EuclideanSpace.single j 1)
    have h2G : (2 : ℝ) • sprayCoeff F x y =
        WithLp.toLp 2 ((fundamentalMatrix (F x) y)⁻¹ *ᵥ r) := by
      rw [sprayCoeff_def, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
    rw [h2G, hsymm, ← WithLp.toLp_ofLp 2 w',
      ← dotProduct_mulVec_fundamentalMatrix_bilinear, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit, one_mulVec]
    have hw : WithLp.toLp 2 w'.ofLp =
        ∑ j : Fin (m + 1), w' j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    conv_rhs => rw [← WithLp.toLp_ofLp 2 w', hw]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, r]
  have hδ0 : fundamentalTensor (F x) y ((2 : ℝ) • δ) ((2 : ℝ) • δ) = 0 := by
    have hsub : (2 : ℝ) • δ = (2 : ℝ) • Gstar - (2 : ℝ) • sprayCoeff F x y := by
      dsimp [δ]; rw [smul_sub]
    have hlin : fundamentalTensor (F x) y ((2 : ℝ) • Gstar - (2 : ℝ) • sprayCoeff F x y)
        ((2 : ℝ) • Gstar - (2 : ℝ) • sprayCoeff F x y) =
        fundamentalTensor (F x) y ((2 : ℝ) • Gstar)
          ((2 : ℝ) • Gstar - (2 : ℝ) • sprayCoeff F x y) -
        fundamentalTensor (F x) y ((2 : ℝ) • sprayCoeff F x y)
          ((2 : ℝ) • Gstar - (2 : ℝ) • sprayCoeff F x y) := by
      rw [hsymm, map_sub, hsymm ((2 : ℝ) • Gstar - (2 : ℝ) • sprayCoeff F x y),
        hsymm ((2 : ℝ) • Gstar - (2 : ℝ) • sprayCoeff F x y)]
    rw [hsub, hlin, hbilin_all, h2G_bilin, sub_self]
  by_contra hne
  have h2δ_ne : (2 : ℝ) • δ ≠ 0 := smul_ne_zero two_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
  exact ((fundamentalMatrix_posDef_iff hcd).mp hpd _ h2δ_ne).ne' hδ0

/-- Vector identity for the geodesic spray `G = (Φ ᾱ², Ḡ + Ψ ᾱ ȳ)` of a warped product Finsler
metric (`\eqref{eqn10.00}`–`\eqref{eqn10.0}`). -/
theorem sprayCoeff_warpedFinslerOfW_eq
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ 2 Abar Ubar)
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hxW : (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hFx : IsMinkowskiNorm (warpedFinslerOfW Abar w x))
    (hΛ : warpedLambda w ws wss (x 0) (warpedRatio Abar x y) ≠ 0) :
    sprayCoeff (warpedFinslerOfW Abar w) x y =
      joinVec
        (warpedPhi w ws wss wr wrs (x 0) (warpedRatio Abar x y) *
          (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2)
        (sprayCoeff (fun xbar ybar ↦ baseAlpha Abar xbar ybar) (tailVec x) (tailVec y) +
          (warpedPsi w ws wss wr wrs (x 0) (warpedRatio Abar x y) *
            baseAlpha Abar (tailVec x) (tailVec y)) • tailVec y) := by
  have hy_ne : y ≠ 0 := by intro h0; apply hy; ext i; simp [h0, tailVec_apply]
  exact sprayCoeff_warpedFinslerOfW_eq_of_posDef hUbar hA_cd hWdom hw_cd hw_nonneg hws hwss
    hwr hwrs hxbar hA hy hxW ((hFx.contDiffAt_halfSq hy_ne).of_le (by simp))
    (hFx.fundamentalMatrix_posDef hy_ne) hΛ

/-- Vector identity for the geodesic spray of `F = ᾱ φ(r, s)` off the vertical axis
(`tailVec y ≠ 0`). -/
theorem sprayCoeff_warpedFinslerOfPhi_eq
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ 2 Abar Ubar)
    {phi : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hphi_pos : ∀ p ∈ Wdom, 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ Wdom, w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfPhi Abar phi) U)
    (hxW_all : ∀ x ∈ U, ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      tailVec y ≠ 0 → (x 0, warpedRatio Abar x y) ∈ Wdom)
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ U)
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hΛ : warpedLambda w ws wss (x 0) (warpedRatio Abar x y) ≠ 0) :
    sprayCoeff (warpedFinslerOfPhi Abar phi) x y =
      joinVec
        (warpedPhi w ws wss wr wrs (x 0) (warpedRatio Abar x y) *
          (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2)
        (sprayCoeff (fun xbar ybar ↦ baseAlpha Abar xbar ybar) (tailVec x) (tailVec y) +
          (warpedPsi w ws wss wr wrs (x 0) (warpedRatio Abar x y) *
            baseAlpha Abar (tailVec x) (tailVec y)) • tailVec y) := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {v | tailVec v ≠ 0}
  have hS : IsOpen S := tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  have hy_ne : y ≠ 0 := by intro h0; apply hy; ext i; simp [h0, tailVec_apply]
  have hxW : (x 0, warpedRatio Abar x y) ∈ Wdom := hxW_all x hx y hy
  have hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2 := fun p hp ↦ by rw [hw_eq p hp]; exact sq_nonneg _
  have hcongr_US : ∀ z ∈ U, ∀ v ∈ S,
      warpedFinslerOfPhi Abar phi z v = warpedFinslerOfW Abar w z v := fun z hz v hv ↦ by
    have hp := hxW_all z hz v hv
    rw [warpedFinslerOfPhi_of_tailVec_ne_zero hv, warpedFinslerOfW_of_tailVec_ne_zero hv,
      hw_eq _ hp, Real.sqrt_sq (hphi_pos _ hp).le]
  have hslice_eq : warpedFinslerOfPhi Abar phi x =ᶠ[𝓝 y] warpedFinslerOfW Abar w x := by
    filter_upwards [hS.mem_nhds hy] with v hv; exact hcongr_US x hx v hv
  have hhalf_eq : halfSq (warpedFinslerOfPhi Abar phi x) =ᶠ[𝓝 y]
      halfSq (warpedFinslerOfW Abar w x) :=
    hslice_eq.mono fun v hv ↦ by simp only [halfSq_apply, hv]
  have hG_eq : sprayCoeff (warpedFinslerOfPhi Abar phi) x y =
      sprayCoeff (warpedFinslerOfW Abar w) x y := by
    have hpos : posDerivHalfSq (warpedFinslerOfPhi Abar phi) x y =
        posDerivHalfSq (warpedFinslerOfW Abar w) x y := by
      have hev : (fun z ↦ halfSq (warpedFinslerOfPhi Abar phi z) y) =ᶠ[𝓝 x]
          fun z ↦ halfSq (warpedFinslerOfW Abar w z) y := by
        filter_upwards [hU.mem_nhds hx] with z hz
        simp only [halfSq_apply, hcongr_US z hz y hy]
      rw [posDerivHalfSq_def, posDerivHalfSq_def, hev.fderiv_eq]
    have hvel_ev : (fun z ↦ velDerivHalfSq (warpedFinslerOfPhi Abar phi) z y) =ᶠ[𝓝 x]
        fun z ↦ velDerivHalfSq (warpedFinslerOfW Abar w) z y := by
      filter_upwards [hU.mem_nhds hx] with z hz
      have hzv : halfSq (warpedFinslerOfPhi Abar phi z) =ᶠ[𝓝 y]
          halfSq (warpedFinslerOfW Abar w z) := by
        filter_upwards [hS.mem_nhds hy] with v hv; simp only [halfSq_apply, hcongr_US z hz v hv]
      rw [velDerivHalfSq_def, velDerivHalfSq_def, hzv.fderiv_eq]
    have hft : fundamentalTensor (warpedFinslerOfPhi Abar phi x) y =
        fundamentalTensor (warpedFinslerOfW Abar w x) y := by
      ext u v
      rw [fundamentalTensor_apply, fundamentalTensor_apply,
        (Filter.EventuallyEq.fderiv hhalf_eq).fderiv_eq]
    have hmat : fundamentalMatrix (warpedFinslerOfPhi Abar phi x) y =
        fundamentalMatrix (warpedFinslerOfW Abar w x) y := by
      simp only [fundamentalMatrix_def, hft]
    ext i
    rw [sprayCoeff_apply, sprayCoeff_apply, hmat, sprayRHS_def, sprayRHS_def, hpos,
      hvel_ev.fderiv_eq]
  have hcd : ContDiffAt ℝ 2 (halfSq (warpedFinslerOfW Abar w x)) y :=
    ((hF.2 x hx).contDiffAt_halfSq hy_ne).of_le (by simp) |>.congr_of_eventuallyEq hhalf_eq.symm
  have hpd : (fundamentalMatrix (warpedFinslerOfW Abar w x) y).PosDef := by
    have hft : fundamentalTensor (warpedFinslerOfW Abar w x) y =
        fundamentalTensor (warpedFinslerOfPhi Abar phi x) y := by
      ext u v
      rw [fundamentalTensor_apply, fundamentalTensor_apply,
        (Filter.EventuallyEq.fderiv hhalf_eq.symm).fderiv_eq]
    have hmat : fundamentalMatrix (warpedFinslerOfW Abar w x) y =
        fundamentalMatrix (warpedFinslerOfPhi Abar phi x) y := by
      simp only [fundamentalMatrix_def, hft]
    rw [hmat]; exact (hF.2 x hx).fundamentalMatrix_posDef hy_ne
  rw [hG_eq]
  exact sprayCoeff_warpedFinslerOfW_eq_of_posDef hUbar hA_cd hWdom hw_cd hw_nonneg hws hwss
    hwr hwrs hxbar hA hy hxW hcd hpd hΛ

/-- Radial geodesic spray coefficient `G¹ = Φ ᾱ²` (`\eqref{eqn10.00}`). -/
theorem sprayCoeff_warpedFinslerOfW_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ 2 Abar Ubar)
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hxW : (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hFx : IsMinkowskiNorm (warpedFinslerOfW Abar w x))
    (hΛ : warpedLambda w ws wss (x 0) (warpedRatio Abar x y) ≠ 0) :
    sprayCoeff (warpedFinslerOfW Abar w) x y 0 =
      warpedPhi w ws wss wr wrs (x 0) (warpedRatio Abar x y) *
        (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 := by
  rw [sprayCoeff_warpedFinslerOfW_eq hUbar hA_cd hWdom hw_cd hw_nonneg hws hwss hwr hwrs
    hxbar hA hy hxW hFx hΛ, joinVec_apply_zero]

/-- Fiber geodesic spray coefficient `G^{k+1} = Ḡ^k + Ψ ᾱ v^{k+1}` (`\eqref{eqn10.00}`). -/
theorem sprayCoeff_warpedFinslerOfW_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ 2 Abar Ubar)
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hxW : (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hFx : IsMinkowskiNorm (warpedFinslerOfW Abar w x))
    (hΛ : warpedLambda w ws wss (x 0) (warpedRatio Abar x y) ≠ 0) (k : Fin m) :
    sprayCoeff (warpedFinslerOfW Abar w) x y k.succ =
      sprayCoeff (fun xbar ybar ↦ baseAlpha Abar xbar ybar) (tailVec x) (tailVec y) k +
        warpedPsi w ws wss wr wrs (x 0) (warpedRatio Abar x y) *
          baseAlpha Abar (tailVec x) (tailVec y) * y k.succ := by
  rw [sprayCoeff_warpedFinslerOfW_eq hUbar hA_cd hWdom hw_cd hw_nonneg hws hwss hwr hwrs
    hxbar hA hy hxW hFx hΛ, joinVec_apply_succ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    tailVec_apply]

end GeodesicSprayWarped

end Papers.arxiv_2011_12045
