module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn P. Drake, Grady B. Wright, "A
   stable algorithm for divergence-free radial basis functions in the flat limit",
   arXiv:2001.04557 (v2), https://arxiv.org/abs/2001.04557, DOI:
   https://doi.org/10.1016/j.jcp.2020.109595. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2001_04557.RadialKernelProfiles
public import Papers.arxiv_2001_04557.SurfaceOperators

/-!
# Matrix-Valued Surface Divergence-Free and Curl-Free RBF Kernels

Formalizes Section 2.2 (Eq. (2) and Eq. (7) stream-function columns) and
Section 5 (surface curl-free kernel $\Phi_{\mathrm{curl}}$, line 1298) of Kathryn P. Drake and
Grady B. Wright, *A stable algorithm for divergence-free radial basis functions in the flat limit*
(`arXiv:2001.04557v2`).

## Main declarations

* `RadialBasis.radialHessianXX`, `RadialBasis.radialHessianXY`,
  `RadialBasis.radialHessianXX_eq_of_contDiffAt`: ambient radial Hessians and closed form.
* `RadialBasis.divFreeRbfKernel`, `RadialBasis.divFreeRbfKernel_eq_of_contDiffAt`,
  `RadialBasis.transpose_divFreeRbfKernel`, `RadialBasis.dotProduct_self_divFreeRbfKernel_mulVec`,
  `RadialBasis.vecSurfaceDiv_divFreeRbfKernel_mulVec_sphere`: $\Phi_{\mathrm{div}}(\mathbf{x},
  \mathbf{y})$, closed form, symmetry, tangency, and surface divergence-freeness.
* `RadialBasis.kernelColumnStreamFunction`, `RadialBasis.surfaceCurl_kernelColumnStreamFunction`:
  scalar column stream function $\psi_{\mathbf{y}, \mathbf{c}}$.
* `RadialBasis.mqDivFreeKernel`, `RadialBasis.imqDivFreeKernel`, `RadialBasis.iqDivFreeKernel`,
  `RadialBasis.gaDivFreeKernel`: Table 1 kernel instantiations.
* `RadialBasis.curlFreeRbfKernel`, `RadialBasis.transpose_curlFreeRbfKernel`,
  `RadialBasis.dotProduct_self_curlFreeRbfKernel_mulVec`: surface curl-free kernel
  $\Phi_{\mathrm{curl}}$.

## Source correspondence

* `vector_rbf_qr_short_arxiv.tex` (`arXiv:2001.04557v2`):
  * Section 2.2 (Eq. (2), lines 202–220; Eq. (7), lines 253–257).
  * Section 5 (line 1298): `curlFreeRbfKernel`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2001_04557
open Papers.arxiv_2001_04557

noncomputable section

open Matrix Metric Set
open scoped ContDiff Matrix Real

namespace RadialBasis

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ## Ambient Radial Hessians and Matrix Surface Divergence-Free RBF Kernel -/

/-- Ambient `3 × 3` Hessian $\nabla_{\mathbf{x}} \nabla_{\mathbf{x}}^\mathrm{T}
[\psi(\|\mathbf{x} - \mathbf{y}\|^2)]$. -/
def radialHessianXX (ψ : ℝ → ℝ) (x y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  TangentialCalculus.ambientJacobian
    (fun z ↦ TangentialCalculus.ambientGrad (fun w ↦ ψ (dotProduct (w - y) (w - y))) z) x

theorem radialHessianXX_def (ψ : ℝ → ℝ) (x y : Fin 3 → ℝ) :
    radialHessianXX ψ x y = TangentialCalculus.ambientJacobian
      (fun z ↦ TangentialCalculus.ambientGrad (fun w ↦ ψ (dotProduct (w - y) (w - y))) z) x :=
  by rfl

/-- Mixed ambient `3 × 3` Hessian $\nabla_{\mathbf{x}} \nabla_{\mathbf{y}}^\mathrm{T}
[\psi(\|\mathbf{x} - \mathbf{y}\|^2)]$. -/
def radialHessianXY (ψ : ℝ → ℝ) (x y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  TangentialCalculus.ambientJacobian
    (fun z ↦ TangentialCalculus.ambientGrad (fun w ↦ ψ (dotProduct (z - w) (z - w))) y) x

theorem radialHessianXY_def (ψ : ℝ → ℝ) (x y : Fin 3 → ℝ) :
    radialHessianXY ψ x y = TangentialCalculus.ambientJacobian
      (fun z ↦ TangentialCalculus.ambientGrad (fun w ↦ ψ (dotProduct (z - w) (z - w))) y) x :=
  by rfl

private lemma dotProduct_sub_swap (x y : Fin 3 → ℝ) :
    dotProduct (x - y) (x - y) = dotProduct (y - x) (y - x) := by
  simp only [dotProduct, Pi.sub_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Antisymmetry of the radial ambient gradient under swapping differentiation and center points. -/
theorem ambientGrad_radial_swap (ψ : ℝ → ℝ) (z y : Fin 3 → ℝ) :
    TangentialCalculus.ambientGrad (fun w ↦ ψ (dotProduct (z - w) (z - w))) y =
      -TangentialCalculus.ambientGrad (fun w ↦ ψ (dotProduct (w - y) (w - y))) z := by
  let g : (Fin 3 → ℝ) → ℝ := fun u ↦ ψ (dotProduct u u)
  have hg_even : ∀ u : Fin 3 → ℝ, g (-u) = g u := fun u ↦ by simp [g, dotProduct]
  have h1 : (fun w ↦ ψ (dotProduct (w - y) (w - y))) = fun w ↦ g (w - y) := rfl
  have h2 : (fun w ↦ ψ (dotProduct (z - w) (z - w))) = fun w ↦ g (w - z) := by
    funext w; rw [← hg_even (w - z), neg_sub]
  have hfneg (u v : Fin 3 → ℝ) : fderiv ℝ g (-u) v = -(fderiv ℝ g u v) := by
    let negId : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := -ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
    by_cases hg : DifferentiableAt ℝ g u
    · have hg' : DifferentiableAt ℝ g (-(-u)) := by rwa [neg_neg]
      have hcomp := (hg'.hasFDerivAt.comp (-u) (negId.hasFDerivAt (x := -u))).fderiv
      have heq : (g ∘ fun w : Fin 3 → ℝ ↦ -w) = g := funext hg_even
      rw [heq, neg_neg] at hcomp
      have hv := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L v) hcomp
      simp [negId] at hv ⊢; linarith
    · have hg' : ¬ DifferentiableAt ℝ g (-u) := fun hd ↦ by
        have heq : (g ∘ fun w : Fin 3 → ℝ ↦ -w) = g := funext hg_even
        have hd0 := (hd.hasFDerivAt.comp u (negId.hasFDerivAt (x := u))).differentiableAt
        rw [heq] at hd0; exact hg hd0
      rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hg']; simp
  ext i
  rw [Pi.neg_apply, TangentialCalculus.ambientGrad_apply, TangentialCalculus.ambientGrad_apply,
    h1, h2, fderiv_comp_sub, fderiv_comp_sub,
    show y - z = -(z - y) from (neg_sub z y).symm, hfneg]

/-- Antisymmetry $\nabla_{\mathbf{x}}\nabla_{\mathbf{y}}^\mathrm{T}
[\psi(\|\mathbf{x}-\mathbf{y}\|^2)] = -\nabla_{\mathbf{x}}\nabla_{\mathbf{x}}^\mathrm{T}
[\psi(\|\mathbf{x}-\mathbf{y}\|^2)]$. -/
theorem radialHessianXY_eq_neg_radialHessianXX (ψ : ℝ → ℝ) (x y : Fin 3 → ℝ) :
    radialHessianXY ψ x y = -radialHessianXX ψ x y := by
  ext i j
  rw [radialHessianXY_def, radialHessianXX_def, Matrix.neg_apply,
    TangentialCalculus.ambientJacobian_apply, TangentialCalculus.ambientJacobian_apply]
  have heq : (fun z ↦ TangentialCalculus.ambientGrad
      (fun w ↦ ψ (dotProduct (z - w) (z - w))) y i) =
      -(fun z ↦ TangentialCalculus.ambientGrad
        (fun w ↦ ψ (dotProduct (w - y) (w - y))) z i) := by
    funext z; rw [Pi.neg_apply, ambientGrad_radial_swap, Pi.neg_apply]
  rw [heq, fderiv_neg, neg_apply]

/-- Matrix-valued surface divergence-free RBF kernel
$\Phi_{\mathrm{div}}(\mathbf{x}, \mathbf{y}) =
Q(\mathbf{x})\bigl(\nabla_{\mathbf{x}}\nabla_{\mathbf{x}}^\mathrm{T}
[\psi(\|\mathbf{x}-\mathbf{y}\|^2)]\bigr)Q(\mathbf{y})$. -/
def divFreeRbfKernel (ψ : ℝ → ℝ) (x y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.crossProductMatrix ℝ x * radialHessianXX ψ x y * TauCeti.crossProductMatrix ℝ y

theorem divFreeRbfKernel_def (ψ : ℝ → ℝ) (x y : Fin 3 → ℝ) :
    divFreeRbfKernel ψ x y =
      TauCeti.crossProductMatrix ℝ x * radialHessianXX ψ x y * TauCeti.crossProductMatrix ℝ y :=
  by rfl

/-- Equivalence between the $\nabla_{\mathbf{x}}\nabla_{\mathbf{x}}^\mathrm{T}$ and
$-\nabla_{\mathbf{x}}\nabla_{\mathbf{y}}^\mathrm{T}$ representations of
$\Phi_{\mathrm{div}}(\mathbf{x}, \mathbf{y})$. -/
theorem divFreeRbfKernel_eq_neg_mul_hessianXY (ψ : ℝ → ℝ) (x y : Fin 3 → ℝ) :
    divFreeRbfKernel ψ x y =
      -(TauCeti.crossProductMatrix ℝ x * radialHessianXY ψ x y *
        TauCeti.crossProductMatrix ℝ y) := by
  rw [divFreeRbfKernel_def, radialHessianXY_eq_neg_radialHessianXX, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg]

/-- Differentiability of the squared Euclidean distance $w \mapsto \|w - y\|^2$ on
$\mathbb{R}^3$. -/
theorem differentiableAt_dotProduct_sub_self (y x : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ dotProduct (w - y) (w - y)) x := by
  have heq : (fun w : Fin 3 → ℝ ↦ dotProduct (w - y) (w - y)) =
      fun w ↦ ∑ i : Fin 3, (w i - y i) ^ 2 := by funext w; simp [dotProduct, sq]
  rw [heq]; exact DifferentiableAt.fun_sum fun i _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt.sub
      (differentiableAt_const _)).pow 2)

/-- Ambient gradient of the squared Euclidean distance:
$\nabla_{\mathbf{x}} \|\mathbf{x} - \mathbf{y}\|^2 = 2(\mathbf{x} - \mathbf{y})$. -/
theorem ambientGrad_dotProduct_sub_self (y x : Fin 3 → ℝ) :
    TangentialCalculus.ambientGrad (fun w : Fin 3 → ℝ ↦ dotProduct (w - y) (w - y)) x =
      (2 : ℝ) • (x - y) := by
  have heq : (fun w : Fin 3 → ℝ ↦ dotProduct (w - y) (w - y)) =
      fun w ↦ ∑ i : Fin 3, (w i - y i) ^ 2 := by funext w; simp [dotProduct, sq]
  ext k; rw [TangentialCalculus.ambientGrad_apply, heq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  let ek : Fin 3 → ℝ := Pi.single k 1
  have hterm (i : Fin 3) :
      HasDerivAt (fun t : ℝ ↦ (x i + t * ek i - y i) ^ 2) (2 * (x i - y i) * ek i) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x i + t * ek i - y i) (ek i) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (ek i)).const_add (x i)).sub_const (y i)
    simpa [mul_assoc] using h1.fun_pow 2
  have hd : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin 3, (x i + t * ek i - y i) ^ 2)
      (2 * (x k - y k)) 0 := by
    convert HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i using 1
    rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [ek, Pi.single_eq_of_ne hi])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [ek]
  have hd_sum : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ ∑ i : Fin 3, (w i - y i) ^ 2) x := by
    rw [← heq]; exact differentiableAt_dotProduct_sub_self y x
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • ek) ek 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ek).const_add x
  have heq_comp :
      ((fun w : Fin 3 → ℝ ↦ ∑ i : Fin 3, (w i - y i) ^ 2) ∘ fun t : ℝ ↦ x + t • ek) =
        fun t : ℝ ↦ ∑ i : Fin 3, (x i + t * ek i - y i) ^ 2 := by
    funext t; simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hx0 : x + (0 : ℝ) • ek = x := by simp
  have hd_sum' : HasFDerivAt (fun w : Fin 3 → ℝ ↦ ∑ i : Fin 3, (w i - y i) ^ 2)
      (fderiv ℝ (fun w : Fin 3 → ℝ ↦ ∑ i : Fin 3, (w i - y i) ^ 2) x) (x + (0 : ℝ) • ek) := by
    rw [hx0]; exact hd_sum.hasFDerivAt
  have hcomp := (hd_sum'.comp_hasDerivAt 0 h1).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (congrFun heq_comp.symm))
  exact hcomp.unique hd

/-- Chain-rule formula for the ambient gradient of a radially symmetric function
$w \mapsto \psi(\|w - y\|^2)$. -/
theorem ambientGrad_radial_of_differentiableAt {ψ : ℝ → ℝ} {x y : Fin 3 → ℝ}
    (hψ : DifferentiableAt ℝ ψ (dotProduct (x - y) (x - y))) :
    TangentialCalculus.ambientGrad (fun w ↦ ψ (dotProduct (w - y) (w - y))) x =
      (2 * deriv ψ (dotProduct (x - y) (x - y))) • (x - y) := by
  let s : (Fin 3 → ℝ) → ℝ := fun w ↦ dotProduct (w - y) (w - y)
  have hs : DifferentiableAt ℝ s x := differentiableAt_dotProduct_sub_self y x
  ext k; rw [TangentialCalculus.ambientGrad_apply, Pi.smul_apply, smul_eq_mul]
  have hcomp : fderiv ℝ (ψ ∘ s) x = (deriv ψ (s x)) • fderiv ℝ s x := by
    rw [fderiv_comp x hψ hs]; ext v; simp [smul_eq_mul, mul_comm]
  change fderiv ℝ (ψ ∘ s) x (Pi.single k 1) = _
  rw [hcomp, smul_apply, smul_eq_mul, ← TangentialCalculus.ambientGrad_apply,
    ambientGrad_dotProduct_sub_self]
  simp [s, mul_comm, mul_left_comm]

private lemma ambientJacobian_eq_of_eventuallyEq {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (h : u =ᶠ[nhds x] v) :
    TangentialCalculus.ambientJacobian u x = TangentialCalculus.ambientJacobian v x := by
  ext i j; rw [TangentialCalculus.ambientJacobian_apply, TangentialCalculus.ambientJacobian_apply]
  exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1))
    (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (h.mono fun z hz ↦ congrFun hz i))

/-- A $C^{n+1}$ scalar function at $s_0$ has $C^n$ derivative at $s_0$. -/
theorem contDiffAt_deriv_of_contDiffAt_succ {ψ : ℝ → ℝ} {s₀ : ℝ} {n : ℕ}
    (hψ : ContDiffAt ℝ (n + 1 : ℕ) ψ s₀) : ContDiffAt ℝ n (deriv ψ) s₀ :=
  (hψ.fderiv_right (m := n) (by norm_cast)).clm_apply contDiffAt_const

/-- Closed-form ambient Hessian $\nabla_{\mathbf{x}}\nabla_{\mathbf{x}}^\mathrm{T}
[\psi(\|\mathbf{x}-\mathbf{y}\|^2)] = 2\psi'(s) I_3 + 4\psi''(s)(\mathbf{x}-\mathbf{y})
(\mathbf{x}-\mathbf{y})^\mathrm{T}$ at $s = \|\mathbf{x}-\mathbf{y}\|^2$. -/
theorem radialHessianXX_eq_of_contDiffAt {ψ : ℝ → ℝ} {x y : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (dotProduct (x - y) (x - y))) :
    let s₀ := dotProduct (x - y) (x - y)
    radialHessianXX ψ x y =
      (2 * deriv ψ s₀) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (4 * deriv (deriv ψ) s₀) • Matrix.vecMulVec (x - y) (x - y) := by
  intro s₀
  let s : (Fin 3 → ℝ) → ℝ := fun z ↦ dotProduct (z - y) (z - y)
  have hs_diff : ∀ z, DifferentiableAt ℝ s z := differentiableAt_dotProduct_sub_self y
  have hs_cont : Continuous s := continuous_iff_continuousAt.mpr fun z ↦ (hs_diff z).continuousAt
  have hψ_z : ∀ᶠ z in nhds x, ContDiffAt ℝ 2 ψ (s z) :=
    (hs_cont.continuousAt).eventually (hψ.eventually (by norm_num))
  have hev : (fun z ↦ TangentialCalculus.ambientGrad (fun w ↦ ψ (s w)) z) =ᶠ[nhds x]
      fun z ↦ (2 * deriv ψ (s z)) • (z - y) :=
    hψ_z.mono fun z hz ↦ ambientGrad_radial_of_differentiableAt (hz.differentiableAt (by norm_num))
  have hd1 : DifferentiableAt ℝ (deriv ψ) s₀ :=
    (contDiffAt_deriv_of_contDiffAt_succ (n := 1) hψ).differentiableAt (by norm_num)
  have hf_diff : DifferentiableAt ℝ (fun z ↦ 2 * deriv ψ (s z)) x :=
    (hd1.comp x (hs_diff x)).const_mul 2
  have hv_diff : DifferentiableAt ℝ (fun z : Fin 3 → ℝ ↦ z - y) x :=
    differentiableAt_id.sub (differentiableAt_const y)
  rw [radialHessianXX_def, ambientJacobian_eq_of_eventuallyEq hev,
    TangentialCalculus.ambientJacobian_scalar_mul hf_diff hv_diff,
    show (fun z : Fin 3 → ℝ ↦ z - y) = fun z ↦ id z - y from rfl,
    TangentialCalculus.ambientJacobian_sub differentiableAt_id (differentiableAt_const y)]
  change (2 * deriv ψ (s x)) •
      (TangentialCalculus.ambientJacobian (fun z ↦ z) x -
        TangentialCalculus.ambientJacobian (fun _ ↦ y) x) +
    Matrix.vecMulVec (x - y) (TangentialCalculus.ambientGrad (fun z ↦ 2 * deriv ψ (s z)) x) = _
  rw [TangentialCalculus.ambientJacobian_id, TangentialCalculus.ambientJacobian_const, sub_zero]
  have hgrad_f : TangentialCalculus.ambientGrad (fun z ↦ 2 * deriv ψ (s z)) x =
      (4 * deriv (deriv ψ) s₀) • (x - y) := by
    ext k; rw [TangentialCalculus.ambientGrad_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * deriv ψ t) (2 * deriv (deriv ψ) s₀) (s x) :=
      hd1.hasDerivAt.const_mul 2
    have hcomp := (hd2.comp_hasFDerivAt x (hs_diff x).hasFDerivAt).fderiv
    change fderiv ℝ ((fun t : ℝ ↦ 2 * deriv ψ t) ∘ s) x (Pi.single k 1) = _
    rw [hcomp, smul_apply, smul_eq_mul,
      ← TangentialCalculus.ambientGrad_apply, ambientGrad_dotProduct_sub_self]
    simp [s₀]; ring
  rw [hgrad_f]
  ext i j; simp [s, s₀]

private lemma crossProductMatrix_mul_vecMulVec_mul_crossProductMatrix (x y : Fin 3 → ℝ) :
    TauCeti.crossProductMatrix ℝ x * Matrix.vecMulVec (x - y) (x - y) *
        TauCeti.crossProductMatrix ℝ y =
      -Matrix.vecMulVec (crossProduct x y) (crossProduct x y) := by
  have hL : TauCeti.crossProductMatrix ℝ x *ᵥ (x - y) = -crossProduct x y := by
    rw [TauCeti.crossProductMatrix_mulVec, map_sub, cross_self, zero_sub]
  have hR : (TauCeti.crossProductMatrix ℝ y)ᵀ *ᵥ (x - y) = crossProduct x y := by
    rw [TauCeti.transpose_crossProductMatrix, neg_mulVec, TauCeti.crossProductMatrix_mulVec,
      map_sub, cross_self, sub_zero, cross_anticomm]
  ext i j; have hi := congrFun hL i; have hj := congrFun hR j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.neg_apply, mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.transpose_apply, Pi.neg_apply] at hi hj ⊢
  calc _ = (TauCeti.crossProductMatrix ℝ x i 0 * (x - y) 0 +
          TauCeti.crossProductMatrix ℝ x i 1 * (x - y) 1 +
          TauCeti.crossProductMatrix ℝ x i 2 * (x - y) 2) *
        (TauCeti.crossProductMatrix ℝ y 0 j * (x - y) 0 +
          TauCeti.crossProductMatrix ℝ y 1 j * (x - y) 1 +
          TauCeti.crossProductMatrix ℝ y 2 j * (x - y) 2) := by ring
    _ = -(crossProduct x y i * crossProduct x y j) := by rw [hi, hj]; ring

/-- Explicit closed-form formula for $\Phi_{\mathrm{div}}(\mathbf{x}, \mathbf{y})$ in terms of
$\psi'(s)$ and $\psi''(s)$ at $s = \|\mathbf{x} - \mathbf{y}\|^2$. -/
theorem divFreeRbfKernel_eq_of_contDiffAt {ψ : ℝ → ℝ} {x y : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (dotProduct (x - y) (x - y))) :
    let s₀ := dotProduct (x - y) (x - y)
    divFreeRbfKernel ψ x y =
      (2 * deriv ψ s₀) • (TauCeti.crossProductMatrix ℝ x * TauCeti.crossProductMatrix ℝ y) -
        (4 * deriv (deriv ψ) s₀) • Matrix.vecMulVec (crossProduct x y) (crossProduct x y) := by
  intro s₀
  rw [divFreeRbfKernel_def, radialHessianXX_eq_of_contDiffAt hψ, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    crossProductMatrix_mul_vecMulVec_mul_crossProductMatrix, smul_neg, ← sub_eq_add_neg]

/-- Swap symmetry of the ambient radial Hessian. -/
theorem transpose_radialHessianXX {ψ : ℝ → ℝ} {x y : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (dotProduct (x - y) (x - y))) :
    (radialHessianXX ψ x y)ᵀ = radialHessianXX ψ y x := by
  have hψ' : ContDiffAt ℝ 2 ψ (dotProduct (y - x) (y - x)) := by rwa [← dotProduct_sub_swap]
  rw [radialHessianXX_eq_of_contDiffAt hψ, radialHessianXX_eq_of_contDiffAt hψ',
    dotProduct_sub_swap x y, transpose_add, transpose_smul, transpose_one, transpose_smul]
  congr 2; ext i j; simp [Matrix.vecMulVec_apply]; ring

/-- Self-symmetry of the ambient radial Hessian. -/
theorem transpose_radialHessianXX_self {ψ : ℝ → ℝ} {x y : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (dotProduct (x - y) (x - y))) :
    (radialHessianXX ψ x y)ᵀ = radialHessianXX ψ x y := by
  rw [radialHessianXX_eq_of_contDiffAt hψ, transpose_add, transpose_smul, transpose_one,
    transpose_smul]
  congr 2; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

/-- Matrix kernel transpose symmetry:
$\Phi_{\mathrm{div}}(\mathbf{x}, \mathbf{y})^\mathrm{T} = \Phi_{\mathrm{div}}(\mathbf{y},
\mathbf{x})$. -/
theorem transpose_divFreeRbfKernel {ψ : ℝ → ℝ} {x y : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (dotProduct (x - y) (x - y))) :
    (divFreeRbfKernel ψ x y)ᵀ = divFreeRbfKernel ψ y x := by
  rw [divFreeRbfKernel_def, divFreeRbfKernel_def, Matrix.transpose_mul, Matrix.transpose_mul,
    TauCeti.transpose_crossProductMatrix, TauCeti.transpose_crossProductMatrix,
    transpose_radialHessianXX hψ]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

/-- Column tangency: $\mathbf{x} \cdot (\Phi_{\mathrm{div}}(\mathbf{x}, \mathbf{y})\mathbf{c}) = 0$
for all $\mathbf{x}, \mathbf{y}, \mathbf{c} \in \mathbb{R}^3$. -/
@[simp, grind =]
theorem dotProduct_self_divFreeRbfKernel_mulVec (ψ : ℝ → ℝ) (x y c : Fin 3 → ℝ) :
    dotProduct x (divFreeRbfKernel ψ x y *ᵥ c) = 0 := by
  rw [divFreeRbfKernel_def, ← mulVec_mulVec, ← mulVec_mulVec,
    TauCeti.crossProductMatrix_mulVec, dot_self_cross]

/-- Column tangency on $\mathbb{S}^2$. -/
theorem dotProduct_ofLp_divFreeRbfKernel_mulVec (ψ : ℝ → ℝ) (x : S2) (y c : Fin 3 → ℝ) :
    dotProduct x.1.ofLp (divFreeRbfKernel ψ x.1.ofLp y *ᵥ c) = 0 :=
  dotProduct_self_divFreeRbfKernel_mulVec ψ x.1.ofLp y c

/-- Scalar stream function $\psi_{\mathbf{y},\mathbf{c}}(\mathbf{z}) =
\nabla_{\mathbf{z}}[\psi(\|\mathbf{z} - \mathbf{y}\|^2)] \cdot (Q(\mathbf{y})\mathbf{c})$
generating the column $\mathbf{x} \mapsto \Phi_{\mathrm{div}}(\mathbf{x}, \mathbf{y})\mathbf{c}$
via $\mathbf{L}_{\mathbf{x}} \psi_{\mathbf{y},\mathbf{c}}(\mathbf{x})$. -/
def kernelColumnStreamFunction (ψ : ℝ → ℝ) (y c : Fin 3 → ℝ) (z : Fin 3 → ℝ) : ℝ :=
  dotProduct
    (TangentialCalculus.ambientGrad (fun w ↦ ψ (dotProduct (w - y) (w - y))) z)
    (TauCeti.crossProductMatrix ℝ y *ᵥ c)

theorem kernelColumnStreamFunction_def (ψ : ℝ → ℝ) (y c z : Fin 3 → ℝ) :
    kernelColumnStreamFunction ψ y c z =
      dotProduct
        (TangentialCalculus.ambientGrad (fun w ↦ ψ (dotProduct (w - y) (w - y))) z)
        (TauCeti.crossProductMatrix ℝ y *ᵥ c) :=
  by rfl

private lemma ambientGrad_dotProduct_const {G : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hG : DifferentiableAt ℝ G x) (d : Fin 3 → ℝ) :
    TangentialCalculus.ambientGrad (fun z ↦ dotProduct (G z) d) x =
      (TangentialCalculus.ambientJacobian G x)ᵀ *ᵥ d := by
  have heq : (fun z ↦ dotProduct (G z) d) = fun z ↦ ∑ i : Fin 3, G z i * d i := by
    funext z; simp [dotProduct]
  ext j; rw [TangentialCalculus.ambientGrad_apply, heq, mulVec, dotProduct]
  have hd : ∀ i : Fin 3, DifferentiableAt ℝ (fun z ↦ G z i * d i) x := fun i ↦
    ((differentiableAt_pi.mp hG i).mul (differentiableAt_const _))
  rw [fderiv_fun_sum fun i _ ↦ hd i, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_mul_const (differentiableAt_pi.mp hG i), smul_apply, smul_eq_mul,
    Matrix.transpose_apply, TangentialCalculus.ambientJacobian_apply, mul_comm]

private lemma differentiableAt_ambientGrad_radial {ψ : ℝ → ℝ} {x y : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (dotProduct (x - y) (x - y))) :
    DifferentiableAt ℝ
      (fun z ↦ TangentialCalculus.ambientGrad (fun w ↦ ψ (dotProduct (w - y) (w - y))) z) x := by
  let s : (Fin 3 → ℝ) → ℝ := fun z ↦ dotProduct (z - y) (z - y)
  have hs_diff : ∀ z, DifferentiableAt ℝ s z := differentiableAt_dotProduct_sub_self y
  have hs_cont : Continuous s := continuous_iff_continuousAt.mpr fun z ↦ (hs_diff z).continuousAt
  have hψ_z : ∀ᶠ z in nhds x, ContDiffAt ℝ 2 ψ (s z) :=
    (hs_cont.continuousAt).eventually (hψ.eventually (by norm_num))
  have hev : (fun z ↦ TangentialCalculus.ambientGrad (fun w ↦ ψ (s w)) z) =ᶠ[nhds x]
      fun z ↦ (2 * deriv ψ (s z)) • (z - y) :=
    hψ_z.mono fun z hz ↦ ambientGrad_radial_of_differentiableAt (hz.differentiableAt (by norm_num))
  have hd1 : DifferentiableAt ℝ (deriv ψ) (s x) :=
    (contDiffAt_deriv_of_contDiffAt_succ (n := 1) hψ).differentiableAt (by norm_num)
  exact (((hd1.comp x (hs_diff x)).const_mul 2).smul
    (differentiableAt_id.sub (differentiableAt_const y))).congr_of_eventuallyEq hev

/-- Stream-function representation of a single kernel column:
$\mathbf{L}_{\mathbf{x}} \psi_{\mathbf{y},\mathbf{c}}(\mathbf{x}) =
\Phi_{\mathrm{div}}(\mathbf{x}, \mathbf{y})\mathbf{c}$. -/
theorem surfaceCurl_kernelColumnStreamFunction {ψ : ℝ → ℝ} {x y : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (dotProduct (x - y) (x - y))) (c : Fin 3 → ℝ) :
    TangentialCalculus.surfaceCurl (kernelColumnStreamFunction ψ y c) x =
      divFreeRbfKernel ψ x y *ᵥ c := by
  rw [TangentialCalculus.surfaceCurl_def, divFreeRbfKernel_def, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  rw [show kernelColumnStreamFunction ψ y c =
      fun z ↦ dotProduct
        (TangentialCalculus.ambientGrad (fun w ↦ ψ (dotProduct (w - y) (w - y))) z)
        (TauCeti.crossProductMatrix ℝ y *ᵥ c) from funext (kernelColumnStreamFunction_def ψ y c),
    ambientGrad_dotProduct_const (differentiableAt_ambientGrad_radial hψ),
    ← radialHessianXX_def, transpose_radialHessianXX_self hψ]

/-- Local $C^2$ regularity of the kernel column stream function when $\psi$ is $C^3$ at
$\|\mathbf{x} - \mathbf{y}\|^2$. -/
theorem contDiffAt_kernelColumnStreamFunction {ψ : ℝ → ℝ} {x y : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 3 ψ (dotProduct (x - y) (x - y))) (c : Fin 3 → ℝ) :
    ContDiffAt ℝ 2 (kernelColumnStreamFunction ψ y c) x := by
  let s : (Fin 3 → ℝ) → ℝ := fun z ↦ dotProduct (z - y) (z - y)
  have hs_cont : Continuous s :=
    continuous_iff_continuousAt.mpr fun z ↦ (differentiableAt_dotProduct_sub_self y z).continuousAt
  have hs_c2 : ContDiff ℝ 2 s := by
    have heq : s = fun z ↦ ∑ i : Fin 3, (z i - y i) ^ 2 := by funext z; simp [s, dotProduct, sq]
    rw [heq]; exact ContDiff.sum fun i _ ↦
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.sub
        contDiff_const).pow 2)
  have hev : kernelColumnStreamFunction ψ y c =ᶠ[nhds x]
      fun z ↦ ∑ i : Fin 3, (2 * deriv ψ (s z) * (z i - y i)) *
        (TauCeti.crossProductMatrix ℝ y *ᵥ c) i :=
    ((hs_cont.continuousAt).eventually (hψ.eventually (by norm_num))).mono fun z hz ↦ by
      rw [kernelColumnStreamFunction_def,
        ambientGrad_radial_of_differentiableAt (hz.differentiableAt (by norm_num))]
      simp [s, dotProduct, mul_assoc]
  have hd1 : ContDiffAt ℝ 2 (deriv ψ) (s x) := contDiffAt_deriv_of_contDiffAt_succ (n := 2) hψ
  exact (ContDiffAt.sum fun i _ ↦ (((contDiffAt_const.mul (hd1.comp x hs_c2.contDiffAt)).mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt.sub
      contDiffAt_const)).mul contDiffAt_const)).congr_of_eventuallyEq hev

private lemma eventuallyEq_divFreeRbfKernel_surfaceCurl {ψ : ℝ → ℝ} {x y : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 3 ψ (dotProduct (x - y) (x - y))) (c : Fin 3 → ℝ) :
    (fun z ↦ divFreeRbfKernel ψ z y *ᵥ c) =ᶠ[nhds x]
      TangentialCalculus.surfaceCurl (kernelColumnStreamFunction ψ y c) := by
  have hs_cont : Continuous (fun z : Fin 3 → ℝ ↦ dotProduct (z - y) (z - y)) :=
    continuous_iff_continuousAt.mpr fun z ↦ (differentiableAt_dotProduct_sub_self y z).continuousAt
  have hψ2 : ContDiffAt ℝ 2 ψ (dotProduct (x - y) (x - y)) := hψ.of_le (by norm_num)
  exact ((hs_cont.continuousAt).eventually (hψ2.eventually (by norm_num))).mono
    fun z hz ↦ (surfaceCurl_kernelColumnStreamFunction hz c).symm

/-- Ambient differentiability of a column $\mathbf{z} \mapsto \Phi_{\mathrm{div}}(\mathbf{z},
\mathbf{y})\mathbf{c}$ when $\psi$ is $C^3$ at $\|\mathbf{x} - \mathbf{y}\|^2$. -/
theorem differentiableAt_divFreeRbfKernel_mulVec {ψ : ℝ → ℝ} {x y : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 3 ψ (dotProduct (x - y) (x - y))) (c : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun z ↦ divFreeRbfKernel ψ z y *ᵥ c) x := by
  rcases _root_.eventually_nhds_iff.mp
      ((contDiffAt_kernelColumnStreamFunction hψ c).eventually (by norm_num)) with
    ⟨U, hU, hUo, hxU⟩
  have hf : ContDiffOn ℝ 1 (fderiv ℝ (kernelColumnStreamFunction ψ y c)) U :=
    fun z hz ↦ ((hU z hz).fderiv_right (m := 1) (by norm_num)).contDiffWithinAt
  have hgrad_i (i : Fin 3) : ContDiffOn ℝ 1
      (fun z ↦ TangentialCalculus.ambientGrad (kernelColumnStreamFunction ψ y c) z i) U := by
    have heq : (fun z ↦ TangentialCalculus.ambientGrad (kernelColumnStreamFunction ψ y c) z i) =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) ∘
          fderiv ℝ (kernelColumnStreamFunction ψ y c) :=
      funext fun z ↦ TangentialCalculus.ambientGrad_apply _ z i
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn hf
  have hcoord (a : Fin 3) : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ z a) U :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).contDiff.contDiffOn
  have hsc : ContDiffOn ℝ 1
      (TangentialCalculus.surfaceCurl (kernelColumnStreamFunction ψ y c)) U := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · have heq : (fun z ↦ TangentialCalculus.surfaceCurl (kernelColumnStreamFunction ψ y c) z 0) =
          fun z ↦ z 1 * TangentialCalculus.ambientGrad (kernelColumnStreamFunction ψ y c) z 2 -
            z 2 * TangentialCalculus.ambientGrad (kernelColumnStreamFunction ψ y c) z 1 := by
        funext z; simp [TangentialCalculus.surfaceCurl_eq_cross, cross_apply]
      rw [Fin.zero_eta, heq]; exact ((hcoord 1).mul (hgrad_i 2)).sub ((hcoord 2).mul (hgrad_i 1))
    · have heq : (fun z ↦ TangentialCalculus.surfaceCurl (kernelColumnStreamFunction ψ y c) z 1) =
          fun z ↦ z 2 * TangentialCalculus.ambientGrad (kernelColumnStreamFunction ψ y c) z 0 -
            z 0 * TangentialCalculus.ambientGrad (kernelColumnStreamFunction ψ y c) z 2 := by
        funext z; simp [TangentialCalculus.surfaceCurl_eq_cross, cross_apply]
      rw [Fin.mk_one, heq]; exact ((hcoord 2).mul (hgrad_i 0)).sub ((hcoord 0).mul (hgrad_i 2))
    · have heq : (fun z ↦ TangentialCalculus.surfaceCurl (kernelColumnStreamFunction ψ y c) z 2) =
          fun z ↦ z 0 * TangentialCalculus.ambientGrad (kernelColumnStreamFunction ψ y c) z 1 -
            z 1 * TangentialCalculus.ambientGrad (kernelColumnStreamFunction ψ y c) z 0 := by
        funext z; simp [TangentialCalculus.surfaceCurl_eq_cross, cross_apply]
      change ContDiffOn ℝ 1
        (fun z ↦ TangentialCalculus.surfaceCurl (kernelColumnStreamFunction ψ y c) z 2) U
      rw [heq]; exact ((hcoord 0).mul (hgrad_i 1)).sub ((hcoord 1).mul (hgrad_i 0))
  exact ((hsc.contDiffAt (hUo.mem_nhds hxU)).congr_of_eventuallyEq
    (eventuallyEq_divFreeRbfKernel_surfaceCurl hψ c)).differentiableAt (by norm_num)

/-- Exact surface divergence-freeness of each column of $\Phi_{\mathrm{div}}(\cdot, \mathbf{y})$
on $\mathbb{S}^2$ whenever $\psi$ is $C^3$ at $\|\mathbf{x} - \mathbf{y}\|^2$. -/
theorem vecSurfaceDiv_divFreeRbfKernel_mulVec_sphere {ψ : ℝ → ℝ} {x : S2} {y : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 3 ψ (dotProduct (x.1.ofLp - y) (x.1.ofLp - y))) (c : Fin 3 → ℝ) :
    TangentialCalculus.vecSurfaceDiv x.1.ofLp
      (fun z ↦ divFreeRbfKernel ψ z y *ᵥ c) x.1.ofLp = 0 := by
  have hev := eventuallyEq_divFreeRbfKernel_surfaceCurl hψ c
  have hdiv_eq : TangentialCalculus.vecSurfaceDiv x.1.ofLp
      (fun z ↦ divFreeRbfKernel ψ z y *ᵥ c) x.1.ofLp =
      TangentialCalculus.vecSurfaceDiv x.1.ofLp
        (TangentialCalculus.surfaceCurl (kernelColumnStreamFunction ψ y c)) x.1.ofLp := by
    rw [TangentialCalculus.vecSurfaceDiv_eq_sum_scalarTangentialGrad,
      TangentialCalculus.vecSurfaceDiv_eq_sum_scalarTangentialGrad]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TangentialCalculus.scalarTangentialGrad_def, TangentialCalculus.scalarTangentialGrad_def]
    congr 1; ext j
    rw [TangentialCalculus.ambientGrad_apply, TangentialCalculus.ambientGrad_apply]
    exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1))
      (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hev.mono fun z hz ↦ congrFun hz i))
  rw [hdiv_eq,
    TangentialCalculus.vecSurfaceDiv_surfaceCurl (contDiffAt_kernelColumnStreamFunction hψ c)]

/-! ### Instantiations for the four Table 1 radial kernels -/

/-- Multiquadric (MQ) matrix-valued surface divergence-free RBF kernel. -/
def mqDivFreeKernel (ε : ℝ) (x y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  divFreeRbfKernel (mqSqProfile ε) x y

theorem mqDivFreeKernel_def (ε : ℝ) (x y : Fin 3 → ℝ) :
    mqDivFreeKernel ε x y = divFreeRbfKernel (mqSqProfile ε) x y := by rfl

/-- Inverse multiquadric (IMQ) matrix-valued surface divergence-free RBF kernel. -/
def imqDivFreeKernel (ε : ℝ) (x y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  divFreeRbfKernel (imqSqProfile ε) x y

theorem imqDivFreeKernel_def (ε : ℝ) (x y : Fin 3 → ℝ) :
    imqDivFreeKernel ε x y = divFreeRbfKernel (imqSqProfile ε) x y := by rfl

/-- Inverse quadratic (IQ) matrix-valued surface divergence-free RBF kernel. -/
def iqDivFreeKernel (ε : ℝ) (x y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  divFreeRbfKernel (iqSqProfile ε) x y

theorem iqDivFreeKernel_def (ε : ℝ) (x y : Fin 3 → ℝ) :
    iqDivFreeKernel ε x y = divFreeRbfKernel (iqSqProfile ε) x y := by rfl

/-- Gaussian (GA) matrix-valued surface divergence-free RBF kernel. -/
def gaDivFreeKernel (ε : ℝ) (x y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  divFreeRbfKernel (gaSqProfile ε) x y

theorem gaDivFreeKernel_def (ε : ℝ) (x y : Fin 3 → ℝ) :
    gaDivFreeKernel ε x y = divFreeRbfKernel (gaSqProfile ε) x y := by rfl

private lemma one_add_sq_mul_nonneg_pos (ε : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 < 1 + ε ^ 2 * s := by
  positivity

private lemma dotProduct_sub_nonneg (x y : Fin 3 → ℝ) : 0 ≤ dotProduct (x - y) (x - y) :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Identity `dotProduct u u = ‖WithLp.toLp 2 u‖ ^ 2` relating `Fin 3 → ℝ` dot products to
Euclidean norm squared. -/
theorem dotProduct_eq_norm_sq_e3 (u : Fin 3 → ℝ) :
    dotProduct u u = ‖(WithLp.toLp 2 u : E3)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- Squared Euclidean distance between any two points on $\mathbb{S}^2$ lies in `[0, 30]`. -/
theorem dotProduct_sub_sphere_mem_Icc (x y : S2) :
    dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp) ∈ Set.Icc (0 : ℝ) 30 := by
  rw [dotProduct_eq_norm_sq_e3]
  refine ⟨sq_nonneg _, ?_⟩
  have hvec : (WithLp.toLp 2 (x.1.ofLp - y.1.ofLp) : E3) = x.1 - y.1 := rfl
  have hnorm : ‖x.1 - y.1‖ ≤ 2 := by
    calc ‖x.1 - y.1‖ ≤ ‖x.1‖ + ‖y.1‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]; norm_num
  rw [hvec]; nlinarith [norm_nonneg (x.1 - y.1)]

/-- Squared Euclidean distance between any point in `closedBall 0 2` and any point on
$\mathbb{S}^2$ lies in `[0, 30]`. -/
theorem dotProduct_closedBall2_sub_sphere_mem_Icc {z : Fin 3 → ℝ}
    (hz : z ∈ Metric.closedBall (0 : Fin 3 → ℝ) 2) (y : S2) :
    dotProduct (z - y.1.ofLp) (z - y.1.ofLp) ∈ Set.Icc (0 : ℝ) 30 := by
  refine ⟨dotProduct_sub_nonneg _ _, ?_⟩
  rw [mem_closedBall, dist_zero_right] at hz
  have hcoord (i : Fin 3) : (z i - y.1.ofLp i) ^ 2 ≤ 9 := by
    have hzi : |z i| ≤ 2 := (norm_le_pi_norm z i).trans hz
    have hyi : |y.1.ofLp i| ≤ 1 := by
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le y.1 i).trans_eq (norm_eq_of_mem_sphere y)
    have habs : |z i - y.1.ofLp i| ≤ 3 := by linarith [abs_sub (z i) (y.1.ofLp i), hzi, hyi]
    nlinarith [abs_nonneg (z i - y.1.ofLp i), sq_abs (z i - y.1.ofLp i)]
  simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_three]
  linarith [hcoord 0, hcoord 1, hcoord 2]

/-- Exact pointwise surface divergence-freeness of the multiquadric (MQ) kernel columns on
$\mathbb{S}^2$. -/
theorem vecSurfaceDiv_mqDivFreeKernel_mulVec_sphere (ε : ℝ) (x : S2) (y c : Fin 3 → ℝ) :
    TangentialCalculus.vecSurfaceDiv x.1.ofLp
      (fun z ↦ mqDivFreeKernel ε z y *ᵥ c) x.1.ofLp = 0 :=
  vecSurfaceDiv_divFreeRbfKernel_mulVec_sphere
    ((contDiffAt_mqSqProfile ε
      (one_add_sq_mul_nonneg_pos ε (dotProduct_sub_nonneg _ _))).of_le (by norm_num)) c

/-- Exact pointwise surface divergence-freeness of the inverse multiquadric (IMQ) kernel
columns on $\mathbb{S}^2$. -/
theorem vecSurfaceDiv_imqDivFreeKernel_mulVec_sphere (ε : ℝ) (x : S2) (y c : Fin 3 → ℝ) :
    TangentialCalculus.vecSurfaceDiv x.1.ofLp
      (fun z ↦ imqDivFreeKernel ε z y *ᵥ c) x.1.ofLp = 0 :=
  vecSurfaceDiv_divFreeRbfKernel_mulVec_sphere
    ((contDiffAt_imqSqProfile ε
      (one_add_sq_mul_nonneg_pos ε (dotProduct_sub_nonneg _ _))).of_le (by norm_num)) c

/-- Exact pointwise surface divergence-freeness of the inverse quadratic (IQ) kernel columns on
$\mathbb{S}^2$. -/
theorem vecSurfaceDiv_iqDivFreeKernel_mulVec_sphere (ε : ℝ) (x : S2) (y c : Fin 3 → ℝ) :
    TangentialCalculus.vecSurfaceDiv x.1.ofLp
      (fun z ↦ iqDivFreeKernel ε z y *ᵥ c) x.1.ofLp = 0 :=
  vecSurfaceDiv_divFreeRbfKernel_mulVec_sphere
    ((contDiffAt_iqSqProfile ε
      (one_add_sq_mul_nonneg_pos ε (dotProduct_sub_nonneg _ _))).of_le (by norm_num)) c

/-- Exact pointwise surface divergence-freeness of the Gaussian (GA) kernel columns on
$\mathbb{S}^2$. -/
theorem vecSurfaceDiv_gaDivFreeKernel_mulVec_sphere (ε : ℝ) (x : S2) (y c : Fin 3 → ℝ) :
    TangentialCalculus.vecSurfaceDiv x.1.ofLp
      (fun z ↦ gaDivFreeKernel ε z y *ᵥ c) x.1.ofLp = 0 :=
  vecSurfaceDiv_divFreeRbfKernel_mulVec_sphere
    ((contDiff_gaSqProfile ε).contDiffAt.of_le (by norm_num)) c

/-! ## Surface Curl-Free Kernel (Section 5) -/

/-- Matrix-valued surface curl-free radial basis function kernel
$\Phi_{\mathrm{curl}}(\mathbf{x}, \mathbf{y}) =
-P(\mathbf{x})\bigl(\nabla_{\mathbf{x}}\nabla_{\mathbf{x}}^\mathrm{T}
[\psi(\|\mathbf{x}-\mathbf{y}\|^2)]\bigr)P(\mathbf{y})$. -/
def curlFreeRbfKernel (ψ : ℝ → ℝ) (x y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -(TangentialCalculus.tangentProj x * radialHessianXX ψ x y *
    TangentialCalculus.tangentProj y)

theorem curlFreeRbfKernel_def (ψ : ℝ → ℝ) (x y : Fin 3 → ℝ) :
    curlFreeRbfKernel ψ x y =
      -(TangentialCalculus.tangentProj x * radialHessianXX ψ x y *
        TangentialCalculus.tangentProj y) :=
  by rfl

/-- Equivalent mixed-Hessian form
$\Phi_{\mathrm{curl}}(\mathbf{x}, \mathbf{y}) =
P(\mathbf{x})\bigl(\nabla_{\mathbf{x}}\nabla_{\mathbf{y}}^\mathrm{T}
[\psi(\|\mathbf{x}-\mathbf{y}\|^2)]\bigr)P(\mathbf{y})$. -/
theorem curlFreeRbfKernel_eq_mul_hessianXY (ψ : ℝ → ℝ) (x y : Fin 3 → ℝ) :
    curlFreeRbfKernel ψ x y =
      TangentialCalculus.tangentProj x * radialHessianXY ψ x y *
        TangentialCalculus.tangentProj y := by
  rw [curlFreeRbfKernel_def, radialHessianXY_eq_neg_radialHessianXX, Matrix.mul_neg,
    Matrix.neg_mul]

/-- Transpose symmetry
$\Phi_{\mathrm{curl}}(\mathbf{x}, \mathbf{y})^\mathrm{T} =
\Phi_{\mathrm{curl}}(\mathbf{y}, \mathbf{x})$. -/
theorem transpose_curlFreeRbfKernel {ψ : ℝ → ℝ} {x y : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (dotProduct (x - y) (x - y))) :
    (curlFreeRbfKernel ψ x y)ᵀ = curlFreeRbfKernel ψ y x := by
  rw [curlFreeRbfKernel_def, curlFreeRbfKernel_def, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_mul, TangentialCalculus.transpose_tangentProj,
    TangentialCalculus.transpose_tangentProj, transpose_radialHessianXX hψ, Matrix.mul_assoc]

/-- Column tangency of $\Phi_{\mathrm{curl}}(\mathbf{x}, \mathbf{y})$ at any unit normal
$\mathbf{x}$. -/
theorem dotProduct_self_curlFreeRbfKernel_mulVec (ψ : ℝ → ℝ) {x : Fin 3 → ℝ}
    (hx : TangentialCalculus.IsUnitNormal x) (y c : Fin 3 → ℝ) :
    dotProduct x (curlFreeRbfKernel ψ x y *ᵥ c) = 0 := by
  rw [curlFreeRbfKernel_def, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec,
    TangentialCalculus.dotProduct_self_tangentProj_mulVec hx, neg_zero]

/-- Column tangency of $\Phi_{\mathrm{curl}}(\mathbf{x}, \mathbf{y})$ on $\mathbb{S}^2$. -/
theorem dotProduct_ofLp_curlFreeRbfKernel_mulVec (ψ : ℝ → ℝ) (x : S2) (y c : Fin 3 → ℝ) :
    dotProduct x.1.ofLp (curlFreeRbfKernel ψ x.1.ofLp y *ᵥ c) = 0 :=
  dotProduct_self_curlFreeRbfKernel_mulVec ψ
    (TangentialCalculus.isUnitNormal_ofLp_mem_sphere x) y c

end RadialBasis

end

end Papers.arxiv_2001_04557
