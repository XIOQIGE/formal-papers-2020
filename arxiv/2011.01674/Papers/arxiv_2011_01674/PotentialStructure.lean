module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aathira Prasad, Puduru Viswanadha Reddy,
   "Open-loop potential difference games with inequality constraints", arXiv:2011.01674,
   https://arxiv.org/abs/2011.01674. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2011_01674.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.Alternating.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare

/-!
# Potential Structure and Construction for Open-Loop Potential Difference Games

This module formalizes Sections 3.1 and 3.2 of Prasad and Reddy (`arXiv:2011.01674`) under
standard Lean axioms:

- **Section 3.1**: Gradient-matching assumption (`Assumption35`, Assumption 3.5), the dynamic
  difference condition (`lemma_3_6_difference_condition`, Lemma 3.6), player-level Lagrangians
  and common-multiplier KKT correspondence (`remark_3_10_common_multiplier_kkt`, Remark 3.10),
  and the verification theorem (`theorem_3_8_verification`, Theorem 3.8).
- **Section 3.2**: Conservative vector fields on convex open domains (`lemma_3_11_*`, Lemma 3.11),
  the cross-partial symmetry conditions (`SatisfiesPotentialSymmetry`, eqs. (25a)–(25c)), explicit
  line-integral construction of potential cost functions (`theorem_3_13_construction`,
  Theorem 3.13), and invariance of OCP optimality under constant shifts (`remark_3_14_const_shift`,
  Remark 3.14).
-/

public section

open scoped BigOperators InnerProductSpace Gradient Topology

namespace Papers.arxiv_2011_01674

/-! ### Private Calculus Utilities -/

private theorem gradient_add_const_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (c : ℝ) (x : E) :
    gradient (fun y ↦ f y + c) x = gradient f x := by simp only [gradient, fderiv_add_const]

private theorem gradient_const_add_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) (f : E → ℝ) (x : E) :
    gradient (fun y ↦ c + f y) x = gradient f x := by simp only [gradient, fderiv_const_add]

private theorem gradient_add_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : gradient (fun y ↦ f y + g y) x = gradient f x + gradient g x :=
  (hasGradientAt_iff_hasFDerivAt.2 <| by
    rw [map_add]; exact (hasGradientAt_iff_hasFDerivAt.1 hf.hasGradientAt).add
      (hasGradientAt_iff_hasFDerivAt.1 hg.hasGradientAt)).gradient

private theorem gradient_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : gradient (fun y ↦ f y - g y) x = gradient f x - gradient g x :=
  (hasGradientAt_iff_hasFDerivAt.2 <| by
    rw [map_sub]; exact (hasGradientAt_iff_hasFDerivAt.1 hf.hasGradientAt).sub
      (hasGradientAt_iff_hasFDerivAt.1 hg.hasGradientAt)).gradient

private theorem gradient_add_eq_of_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ h : E → ℝ} {x : E} (hf₁ : DifferentiableAt ℝ f₁ x)
    (hf₂ : DifferentiableAt ℝ f₂ x) (hh : DifferentiableAt ℝ h x)
    (heq : gradient f₁ x = gradient f₂ x) :
    gradient (fun y ↦ f₁ y + h y) x = gradient (fun y ↦ f₂ y + h y) x := by
  rw [gradient_add_eq hf₁ hh, gradient_add_eq hf₂ hh, heq]

private theorem gradient_sub_eq_of_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ h : E → ℝ} {x : E} (hf₁ : DifferentiableAt ℝ f₁ x)
    (hf₂ : DifferentiableAt ℝ f₂ x) (hh : DifferentiableAt ℝ h x)
    (heq : gradient f₁ x = gradient f₂ x) :
    gradient (fun y ↦ f₁ y - h y) x = gradient (fun y ↦ f₂ y - h y) x := by
  rw [gradient_sub_eq hf₁ hh, gradient_sub_eq hf₂ hh, heq]

private theorem sub_eq_sub_of_gradient_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (hgrad : ∀ x, gradient f x = gradient g x) (x₁ x₂ : E) :
    f x₁ - g x₁ = f x₂ - g x₂ := by
  refine is_const_of_fderiv_eq_zero (hf.sub hg) (fun x ↦ ?_) x₁ x₂
  have hg0 : gradient (fun y ↦ f y - g y) x = 0 := by
    rw [gradient_sub_eq (hf x) (hg x), hgrad x, sub_self]
  exact (hasGradientAt_iff_hasFDerivAt.1 (hg0 ▸ ((hf.sub hg) x).hasGradientAt)).fderiv.trans
    (by simp)

private theorem sub_eq_sub_updatePlayerVec {N : ℕ} {d : Fin N → ℕ} {f g : JointVec d → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin N)
    (hgrad : ∀ u, gradient (fun wi ↦ f (updatePlayerVec u i wi)) (playerVec u i) =
      gradient (fun wi ↦ g (updatePlayerVec u i wi)) (playerVec u i))
    (u : JointVec d) (wi : EuclideanSpace ℝ (Fin (d i))) :
    f u - g u = f (updatePlayerVec u i wi) - g (updatePlayerVec u i wi) := by
  have hupd : Differentiable ℝ (fun z ↦ updatePlayerVec u i z) :=
    fun z ↦ (hasFDerivAt_updatePlayerVec u i z).differentiableAt
  simpa [updatePlayerVec_playerVec] using sub_eq_sub_of_gradient_eq
    (f := fun z ↦ f (updatePlayerVec u i z)) (g := fun z ↦ g (updatePlayerVec u i z))
    (hf.comp hupd) (hg.comp hupd) (fun z ↦ by
      simpa [updatePlayerVec_idem, playerVec_updatePlayerVec_self] using
        hgrad (updatePlayerVec u i z)) (playerVec u i) wi

private theorem vecComp_playerVec {N : ℕ} {d : Fin N → ℕ} {a b : JointVec d}
    (h : VecComp a b) (i : Fin N) : VecComp (playerVec a i) (playerVec b i) := by
  simp only [vecComp_iff, vecNonneg_iff, playerVec_apply] at h ⊢
  exact ⟨fun j ↦ h.1 ⟨i, j⟩, fun j ↦ h.2.1 ⟨i, j⟩, fun j ↦ h.2.2 ⟨i, j⟩⟩

private theorem playerVec_zero {N : ℕ} {d : Fin N → ℕ} (i : Fin N) :
    playerVec (0 : JointVec d) i = 0 := by ext j; simp

private theorem sum_inner_embedPlayerCLM {N : ℕ} {d : Fin N → ℕ}
    (f : (p : Fin N) → EuclideanSpace ℝ (Fin (d p))) (i : Fin N)
    (a : EuclideanSpace ℝ (Fin (d i))) :
    ∑ p : Fin N, ⟪f p, playerVec (embedPlayerCLM i a) p⟫_ℝ = ⟪f i, a⟫_ℝ := by
  rw [Finset.sum_eq_single i]
  · congr 1; ext j; simp
  · intro p _ hp
    rw [show playerVec (embedPlayerCLM i a) p = 0 by ext j; simp [hp], inner_zero_right]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private theorem gradient_comp_coord {E₂ : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : EuclideanSpace ℝ ι → E₂} {L : EuclideanSpace ℝ ι →L[ℝ] E₂} {x : EuclideanSpace ℝ ι}
    (hg : HasFDerivAt g L x) {φ : E₂ → ℝ} (hφ : DifferentiableAt ℝ φ (g x))
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ∀ y, ψ y = φ (g y)) (a : ι) :
    gradient ψ x a = fderiv ℝ φ (g x) (L (EuclideanSpace.single a 1)) := by
  rw [show ψ = fun y ↦ φ (g y) from funext hψ]
  have hcomp : HasFDerivAt (fun y ↦ φ (g y)) ((fderiv ℝ φ (g x)).comp L) x :=
    hφ.hasFDerivAt.comp x hg
  have h1 : gradient (fun y ↦ φ (g y)) x a =
      ⟪gradient (fun y ↦ φ (g y)) x, EuclideanSpace.single a 1⟫_ℝ := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  rw [h1, ← InnerProductSpace.toDual_apply_apply,
    ← (hasGradientAt_iff_hasFDerivAt.1 hcomp.differentiableAt.hasGradientAt).fderiv,
    hcomp.fderiv]; rfl

private theorem differentiable_inner_const_left {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (a : F) {φ : E → F} (hφ : Differentiable ℝ φ) : Differentiable ℝ (fun y ↦ ⟪a, φ y⟫_ℝ) :=
  (InnerProductSpace.toDual ℝ F a).differentiable.comp hφ

private theorem gradient_comp_of_hasGradientAt {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {φ : F → ℝ} {ψ : E → F} {L : E →L[ℝ] F} {x : E} {v : F} {g : E}
    {f : E → ℝ} (hψ : HasFDerivAt ψ L x) (hφ : HasGradientAt φ v (ψ x))
    (hf : ∀ y, f y = φ (ψ y)) (heq : ∀ a, ⟪v, L a⟫_ℝ = ⟪g, a⟫_ℝ) : gradient f x = g := by
  rw [show f = φ ∘ ψ from funext hf]
  have h1 := (hasGradientAt_iff_hasFDerivAt.1 hφ).comp x hψ
  rw [show (InnerProductSpace.toDual ℝ F v).comp L = InnerProductSpace.toDual ℝ E g by
    ext a; exact heq a] at h1
  exact (hasGradientAt_iff_hasFDerivAt.2 h1).gradient

/-! ### Section 3.1: Assumption 3.5, Lemma 3.6, Remark 3.10, and Theorem 3.8 -/

namespace NZDG

variable {N K n r : ℕ} {m s : Fin N → ℕ}

/-- Gradient-matching conditions between the potential costs `{P_k}` and player costs `{g_k^i}`
(Assumption 3.5, `asm:gradient`, eqs. (10a)–(10b)). Under separability
`g_k^i(x, u, v) = gu_k^i(x, u) + gv_k^i(x, v)`, `∇_{u^i} g_k^i = ∇_{u^i} gu_k^i` and
`∇_{v^i} g_k^i = ∇_{v^i} gv_k^i` (see `Assumption35.of_separable`). -/
structure Assumption35 (G : NZDG N K n r m s) (P : PotentialCosts K n m s) : Prop where
  /-- `∂P_k / ∂u_k^i = ∂g_k^i / ∂u_k^i` for `k < K` and `i ∈ Fin N`. -/
  grad_u_eq : ∀ (k : Fin K) (i : Fin N) (x : StateVec n) (u : JointVec m) (v : JointVec s),
    gradient (fun ui ↦ P.P k x (updatePlayerVec u i ui) v) (playerVec u i) =
      gradient (fun ui ↦ G.g k i x (updatePlayerVec u i ui) v) (playerVec u i)
  /-- `∂P_k / ∂v_k^i = ∂g_k^i / ∂v_k^i` for `k < K` and `i ∈ Fin N`. -/
  grad_v_eq : ∀ (k : Fin K) (i : Fin N) (x : StateVec n) (u : JointVec m) (v : JointVec s),
    gradient (fun vi ↦ P.P k x u (updatePlayerVec v i vi)) (playerVec v i) =
      gradient (fun vi ↦ G.g k i x u (updatePlayerVec v i vi)) (playerVec v i)
  /-- `∂P_k / ∂x_k = ∂g_k^i / ∂x_k` for `k < K` and `i ∈ Fin N`. -/
  grad_x_eq : ∀ (k : Fin K) (i : Fin N) (x : StateVec n) (u : JointVec m) (v : JointVec s),
    gradient (fun y ↦ P.P k y u v) x = gradient (fun y ↦ G.g k i y u v) x
  /-- `∂P_K / ∂x_K = ∂g_K^i / ∂x_K` for `i ∈ Fin N`. -/
  grad_xK_eq : ∀ (i : Fin N) (x : StateVec n) (v : JointVec s),
    gradient (fun y ↦ P.PK y v) x = gradient (fun y ↦ G.gK i y v) x
  /-- `∂P_K / ∂v_K^i = ∂g_K^i / ∂v_K^i` for `i ∈ Fin N`. -/
  grad_vK_eq : ∀ (i : Fin N) (x : StateVec n) (v : JointVec s),
    gradient (fun vi ↦ P.PK x (updatePlayerVec v i vi)) (playerVec v i) =
      gradient (fun vi ↦ G.gK i x (updatePlayerVec v i vi)) (playerVec v i)

/-- Construct `Assumption35` from the literal separable partial-gradient equations (10a)–(10b)
when `g_k^i(x, u, v) = gu_k^i(x, u) + gv_k^i(x, v)`. -/
theorem Assumption35.of_separable {G : NZDG N K n r m s} {P : PotentialCosts K n m s}
    (gu : Fin K → Fin N → StateVec n → JointVec m → ℝ)
    (gv : Fin K → Fin N → StateVec n → JointVec s → ℝ)
    (hsep : ∀ k i x u v, G.g k i x u v = gu k i x u + gv k i x v)
    (hgu : ∀ k i x u v,
      gradient (fun ui ↦ P.P k x (updatePlayerVec u i ui) v) (playerVec u i) =
        gradient (fun ui ↦ gu k i x (updatePlayerVec u i ui)) (playerVec u i))
    (hgv : ∀ k i x u v,
      gradient (fun vi ↦ P.P k x u (updatePlayerVec v i vi)) (playerVec v i) =
        gradient (fun vi ↦ gv k i x (updatePlayerVec v i vi)) (playerVec v i))
    (hgx : ∀ k i x u v,
      gradient (fun y ↦ P.P k y u v) x = gradient (fun y ↦ G.g k i y u v) x)
    (hgxK : ∀ i x v, gradient (fun y ↦ P.PK y v) x = gradient (fun y ↦ G.gK i y v) x)
    (hgvK : ∀ i x v,
      gradient (fun vi ↦ P.PK x (updatePlayerVec v i vi)) (playerVec v i) =
        gradient (fun vi ↦ G.gK i x (updatePlayerVec v i vi)) (playerVec v i)) :
    G.Assumption35 P where
  grad_u_eq k i x u v := by simp_rw [hsep]; rw [gradient_add_const_eq, hgu]
  grad_v_eq k i x u v := by simp_rw [hsep]; rw [gradient_const_add_eq, hgv]
  grad_x_eq := hgx; grad_xK_eq := hgxK; grad_vK_eq := hgvK

/-- Stage cost functions `g_k^i` are `C^2` under Assumption 2.1. -/
theorem Assumption21.contDiff_g {G : NZDG N K n r m s} (hA : G.Assumption21) (k : Fin K)
    (i : Fin N) : ContDiff ℝ 2 (fun p : (StateVec n × JointVec m) × JointVec s ↦
      G.g k i p.1.1 p.1.2 p.2) := by
  rw [show (fun p : (StateVec n × JointVec m) × JointVec s ↦ G.g k i p.1.1 p.1.2 p.2) =
      fun p ↦ hA.gu k i p.1.1 p.1.2 + hA.gv k i p.1.1 p.2 from
    funext fun p ↦ hA.separable k i _ _ _]
  exact ((hA.contDiff_gu k i).comp contDiff_fst).add
    ((hA.contDiff_gv k i).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))

/-- Stage cost functions `g_k^i` are differentiable everywhere under Assumption 2.1. -/
theorem Assumption21.differentiable_g {G : NZDG N K n r m s} (hA : G.Assumption21) (k : Fin K)
    (i : Fin N) : Differentiable ℝ (fun p : (StateVec n × JointVec m) × JointVec s ↦
      G.g k i p.1.1 p.1.2 p.2) := (hA.contDiff_g k i).differentiable (by decide)

/-- Terminal cost functions `g_K^i` are differentiable everywhere under Assumption 2.1. -/
theorem Assumption21.differentiable_gK {G : NZDG N K n r m s} (hA : G.Assumption21) (i : Fin N) :
    Differentiable ℝ (fun p : StateVec n × JointVec s ↦ G.gK i p.1 p.2) :=
  (hA.contDiff_gK i).differentiable (by decide)

/-- Stagewise difference identity (Lemma 3.6, eq. (15a)): under `Assumption35`, the difference
`P_k(x, u, v) - g_k^i(x, u, v)` is independent of `(x, u^i, v^i)`. -/
theorem lemma_3_6_stage_diff_eq {G : NZDG N K n r m s} {P : PotentialCosts K n m s} (k : Fin K)
    (i : Fin N) (hg : Differentiable ℝ (fun p : (StateVec n × JointVec m) × JointVec s ↦
      G.g k i p.1.1 p.1.2 p.2)) (h34 : G.Assumption35 P) (x₁ x₂ : StateVec n) (u : JointVec m)
    (wi : EuclideanSpace ℝ (Fin (m i))) (v : JointVec s) (zi : EuclideanSpace ℝ (Fin (s i))) :
    P.P k x₁ u v - G.g k i x₁ u v =
      P.P k x₂ (updatePlayerVec u i wi) (updatePlayerVec v i zi) -
        G.g k i x₂ (updatePlayerVec u i wi) (updatePlayerVec v i zi) := by
  have hP := (P.contDiff_P k).differentiable (by decide)
  exact (sub_eq_sub_of_gradient_eq (f := fun y ↦ P.P k y u v) (g := fun y ↦ G.g k i y u v)
    (hP.comp ((differentiable_id.prodMk (differentiable_const u)).prodMk (differentiable_const v)))
    (hg.comp ((differentiable_id.prodMk (differentiable_const u)).prodMk (differentiable_const v)))
    (fun y ↦ h34.grad_x_eq k i y u v) x₁ x₂).trans
    ((sub_eq_sub_updatePlayerVec (f := fun u' ↦ P.P k x₂ u' v) (g := fun u' ↦ G.g k i x₂ u' v)
      (hP.comp (((differentiable_const x₂).prodMk differentiable_id).prodMk
        (differentiable_const v)))
      (hg.comp (((differentiable_const x₂).prodMk differentiable_id).prodMk
        (differentiable_const v))) i (fun u' ↦ h34.grad_u_eq k i x₂ u' v) u wi).trans
      (sub_eq_sub_updatePlayerVec (f := fun v' ↦ P.P k x₂ (updatePlayerVec u i wi) v')
        (g := fun v' ↦ G.g k i x₂ (updatePlayerVec u i wi) v')
        (hP.comp ((differentiable_const (x₂, updatePlayerVec u i wi)).prodMk differentiable_id))
        (hg.comp ((differentiable_const (x₂, updatePlayerVec u i wi)).prodMk differentiable_id))
        i (fun v' ↦ h34.grad_v_eq k i x₂ (updatePlayerVec u i wi) v') v zi))

/-- Terminal difference identity (Lemma 3.6, eq. (15b)): under `Assumption35`, the difference
`P_K(x, v) - g_K^i(x, v)` is independent of `(x, v^i)`. -/
theorem lemma_3_6_term_diff_eq {G : NZDG N K n r m s} {P : PotentialCosts K n m s} (i : Fin N)
    (hgK : Differentiable ℝ (fun p : StateVec n × JointVec s ↦ G.gK i p.1 p.2))
    (h34 : G.Assumption35 P) (x₁ x₂ : StateVec n) (v : JointVec s)
    (zi : EuclideanSpace ℝ (Fin (s i))) :
    P.PK x₁ v - G.gK i x₁ v =
      P.PK x₂ (updatePlayerVec v i zi) - G.gK i x₂ (updatePlayerVec v i zi) := by
  have hPK := P.contDiff_PK.differentiable (by decide)
  exact (sub_eq_sub_of_gradient_eq (f := fun y ↦ P.PK y v) (g := fun y ↦ G.gK i y v)
    (hPK.comp (differentiable_id.prodMk (differentiable_const v)))
    (hgK.comp (differentiable_id.prodMk (differentiable_const v)))
    (fun y ↦ h34.grad_xK_eq i y v) x₁ x₂).trans
    (sub_eq_sub_updatePlayerVec (f := fun v' ↦ P.PK x₂ v') (g := fun v' ↦ G.gK i x₂ v')
      (hPK.comp ((differentiable_const x₂).prodMk differentiable_id))
      (hgK.comp ((differentiable_const x₂).prodMk differentiable_id))
      i (fun v' ↦ h34.grad_vK_eq i x₂ v') v zi)

/-- General dynamic potential difference condition (Lemma 3.6, `lem:Difference Condition`)
assuming only differentiability of `g` and `gK`. -/
theorem lemma_3_6_difference_condition_of_differentiable {G : NZDG N K n r m s}
    {P : PotentialCosts K n m s} (i : Fin N)
    (hg : ∀ k : Fin K, Differentiable ℝ (fun p : (StateVec n × JointVec m) × JointVec s ↦
      G.g k i p.1.1 p.1.2 p.2))
    (hgK : Differentiable ℝ (fun p : StateVec n × JointVec s ↦ G.gK i p.1 p.2))
    (h34 : G.Assumption35 P) (u : UProfile K m) (v : VProfile K s)
    (wi : Fin K → EuclideanSpace ℝ (Fin (m i))) (zi : Fin (K + 1) → EuclideanSpace ℝ (Fin (s i))) :
    G.potentialObj P u v - G.potentialObj P (updateUProfile u i wi) (updateVProfile v i zi) =
      G.playerObj i u v - G.playerObj i (updateUProfile u i wi) (updateVProfile v i zi) := by
  simp only [potentialObj_apply, playerObj_apply, updateUProfile_apply, updateVProfile_apply]
  have hK := lemma_3_6_term_diff_eq i hgK h34 (G.stateTraj u (Fin.last K))
    (G.stateTraj (updateUProfile u i wi) (Fin.last K)) (v (Fin.last K)) (zi (Fin.last K))
  have hsum :
      (∑ k : Fin K, P.P k (G.stateTraj u k.castSucc) (u k) (v k.castSucc)) -
        (∑ k : Fin K, P.P k (G.stateTraj (updateUProfile u i wi) k.castSucc)
          (updatePlayerVec (u k) i (wi k)) (updatePlayerVec (v k.castSucc) i (zi k.castSucc))) =
      (∑ k : Fin K, G.g k i (G.stateTraj u k.castSucc) (u k) (v k.castSucc)) -
        (∑ k : Fin K, G.g k i (G.stateTraj (updateUProfile u i wi) k.castSucc)
          (updatePlayerVec (u k) i (wi k)) (updatePlayerVec (v k.castSucc) i (zi k.castSucc))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    linarith [lemma_3_6_stage_diff_eq k i (hg k) h34 (G.stateTraj u k.castSucc)
      (G.stateTraj (updateUProfile u i wi) k.castSucc) (u k) (wi k) (v k.castSucc) (zi k.castSucc)]
  linarith

/-- Dynamic potential difference condition (Lemma 3.6, `lem:Difference Condition`) under
Assumptions 2.1 and 3.5. -/
theorem lemma_3_6_difference_condition {G : NZDG N K n r m s} {P : PotentialCosts K n m s}
    (hA : G.Assumption21) (h34 : G.Assumption35 P) (i : Fin N) (u : UProfile K m) (v : VProfile K s)
    (wi : Fin K → EuclideanSpace ℝ (Fin (m i))) (zi : Fin (K + 1) → EuclideanSpace ℝ (Fin (s i))) :
    G.potentialObj P u v - G.potentialObj P (updateUProfile u i wi) (updateVProfile v i zi) =
      G.playerObj i u v - G.playerObj i (updateUProfile u i wi) (updateVProfile v i zi) :=
  lemma_3_6_difference_condition_of_differentiable i
    (fun k ↦ hA.differentiable_g k i) (hA.differentiable_gK i) h34 u v wi zi

/-- Player `i`'s instantaneous Lagrangian `L_k^i` (eq. (19a)). -/
noncomputable def playerInstLagrangian (G : NZDG N K n r m s) (k : Fin K) (i : Fin N)
    (x : StateVec n) (u : JointVec m) (v : JointVec s) (lamNext : StateVec n) (mu : ConCod r) : ℝ :=
  G.g k i x u v + ⟪lamNext, G.f k x u⟫_ℝ - ⟪mu, G.h k.castSucc x v⟫_ℝ

/-- Definitional equality for `playerInstLagrangian`. -/
theorem playerInstLagrangian_def (G : NZDG N K n r m s) (k : Fin K) (i : Fin N)
    (x : StateVec n) (u : JointVec m) (v : JointVec s) (lamNext : StateVec n) (mu : ConCod r) :
    G.playerInstLagrangian k i x u v lamNext mu =
      G.g k i x u v + ⟪lamNext, G.f k x u⟫_ℝ - ⟪mu, G.h k.castSucc x v⟫_ℝ := by rfl

/-- Evaluation formula for `playerInstLagrangian`. -/
@[simp] theorem playerInstLagrangian_apply (G : NZDG N K n r m s) (k : Fin K) (i : Fin N)
    (x : StateVec n) (u : JointVec m) (v : JointVec s) (lamNext : StateVec n) (mu : ConCod r) :
    G.playerInstLagrangian k i x u v lamNext mu =
      G.g k i x u v + ⟪lamNext, G.f k x u⟫_ℝ - ⟪mu, G.h k.castSucc x v⟫_ℝ := by rfl

/-- Player `i`'s terminal Lagrangian `L_K^i` (eq. (19b)). -/
noncomputable def playerTermLagrangian (G : NZDG N K n r m s) (i : Fin N) (x : StateVec n)
    (v : JointVec s) (mu : ConCod r) : ℝ :=
  G.gK i x v - ⟪mu, G.h (Fin.last K) x v⟫_ℝ

/-- Definitional equality for `playerTermLagrangian`. -/
theorem playerTermLagrangian_def (G : NZDG N K n r m s) (i : Fin N) (x : StateVec n)
    (v : JointVec s) (mu : ConCod r) :
    G.playerTermLagrangian i x v mu = G.gK i x v - ⟪mu, G.h (Fin.last K) x v⟫_ℝ := by rfl

/-- Evaluation formula for `playerTermLagrangian`. -/
@[simp] theorem playerTermLagrangian_apply (G : NZDG N K n r m s) (i : Fin N) (x : StateVec n)
    (v : JointVec s) (mu : ConCod r) :
    G.playerTermLagrangian i x v mu = G.gK i x v - ⟪mu, G.h (Fin.last K) x v⟫_ℝ := by rfl

/-- First-order KKT optimality conditions for player `i`'s best-response problem given rival
strategies `(u*^{-i}, v*^{-i})` with co-states `Λi` and multipliers `δi` (eqs. (18) & (20)). -/
def SatisfiesPlayerKKT (G : NZDG N K n r m s) (i : Fin N) (uStar : UProfile K m)
    (vStar : VProfile K s) (lam : Fin (K + 1) → StateVec n) (mu : Fin (K + 1) → ConCod r) : Prop :=
  (∀ k : Fin K, gradient (fun ui ↦ G.playerInstLagrangian k i (G.stateTraj uStar k.castSucc)
    (updatePlayerVec (uStar k) i ui) (vStar k.castSucc) (lam k.succ) (mu k.castSucc))
    (playerVec (uStar k) i) = 0) ∧
  (∀ k : Fin K, lam k.castSucc = gradient (fun x ↦ G.playerInstLagrangian k i x (uStar k)
    (vStar k.castSucc) (lam k.succ) (mu k.castSucc)) (G.stateTraj uStar k.castSucc)) ∧
  (lam (Fin.last K) = gradient (fun x ↦ G.playerTermLagrangian i x (vStar (Fin.last K))
    (mu (Fin.last K))) (G.stateTraj uStar (Fin.last K))) ∧
  (∀ k : Fin (K + 1), VecComp (G.h k (G.stateTraj uStar k) (vStar k)) (mu k)) ∧
  (∀ k : Fin K, VecComp (gradient (fun vi ↦ G.playerInstLagrangian k i
    (G.stateTraj uStar k.castSucc) (uStar k) (updatePlayerVec (vStar k.castSucc) i vi)
    (lam k.succ) (mu k.castSucc)) (playerVec (vStar k.castSucc) i))
    (playerVec (vStar k.castSucc) i)) ∧
  VecComp (gradient (fun vi ↦ G.playerTermLagrangian i (G.stateTraj uStar (Fin.last K))
    (updatePlayerVec (vStar (Fin.last K)) i vi) (mu (Fin.last K)))
    (playerVec (vStar (Fin.last K)) i)) (playerVec (vStar (Fin.last K)) i)

/-- Characterization of `SatisfiesPlayerKKT`. -/
@[simp] theorem satisfiesPlayerKKT_iff (G : NZDG N K n r m s) (i : Fin N)
    {uStar : UProfile K m} {vStar : VProfile K s}
    {lam : Fin (K + 1) → StateVec n} {mu : Fin (K + 1) → ConCod r} :
    G.SatisfiesPlayerKKT i uStar vStar lam mu ↔
      (∀ k : Fin K, gradient (fun ui ↦ G.playerInstLagrangian k i (G.stateTraj uStar k.castSucc)
        (updatePlayerVec (uStar k) i ui) (vStar k.castSucc) (lam k.succ) (mu k.castSucc))
        (playerVec (uStar k) i) = 0) ∧
      (∀ k : Fin K, lam k.castSucc = gradient (fun x ↦ G.playerInstLagrangian k i x (uStar k)
        (vStar k.castSucc) (lam k.succ) (mu k.castSucc)) (G.stateTraj uStar k.castSucc)) ∧
      (lam (Fin.last K) = gradient (fun x ↦ G.playerTermLagrangian i x (vStar (Fin.last K))
        (mu (Fin.last K))) (G.stateTraj uStar (Fin.last K))) ∧
      (∀ k : Fin (K + 1), VecComp (G.h k (G.stateTraj uStar k) (vStar k)) (mu k)) ∧
      (∀ k : Fin K, VecComp (gradient (fun vi ↦ G.playerInstLagrangian k i
        (G.stateTraj uStar k.castSucc) (uStar k) (updatePlayerVec (vStar k.castSucc) i vi)
        (lam k.succ) (mu k.castSucc)) (playerVec (vStar k.castSucc) i))
        (playerVec (vStar k.castSucc) i)) ∧
      VecComp (gradient (fun vi ↦ G.playerTermLagrangian i (G.stateTraj uStar (Fin.last K))
        (updatePlayerVec (vStar (Fin.last K)) i vi) (mu (Fin.last K)))
        (playerVec (vStar (Fin.last K)) i)) (playerVec (vStar (Fin.last K)) i) := by rfl

/-- Common-multiplier KKT correspondence (eqs. (16)–(20) and Remark 3.10): under Assumptions 2.1
and 3.5, any OCP KKT tuple `(u*, v*, λ*, μ*)` satisfies every player `i`'s KKT system with the
same co-states `Λ^i = λ*` and coupled-constraint multipliers `δ^i = μ*`. -/
theorem remark_3_10_common_multiplier_kkt {G : NZDG N K n r m s} {P : PotentialCosts K n m s}
    (hA : G.Assumption21) (h34 : G.Assumption35 P) {uStar : UProfile K m} {vStar : VProfile K s}
    {lam : Fin (K + 1) → StateVec n} {mu : Fin (K + 1) → ConCod r}
    (hkkt : G.SatisfiesOCPKKT P uStar vStar lam mu) (i : Fin N) :
    G.SatisfiesPlayerKKT i uStar vStar lam mu := by
  rw [satisfiesOCPKKT_def] at hkkt; rcases hkkt with ⟨hgu, hgx, hgxK, hcomp_h, hcomp_v, hcomp_vK⟩
  have hP := fun k ↦ (P.contDiff_P k).differentiable (by decide)
  have hPK := P.contDiff_PK.differentiable (by decide)
  have hf := fun k ↦ (hA.contDiff_f k).differentiable (by decide)
  have hh := fun k ↦ (hA.contDiff_h k).differentiable (by decide)
  have hupd : ∀ {d : Fin N → ℕ} (w : JointVec d),
      Differentiable ℝ (fun wi ↦ updatePlayerVec w i wi) :=
    fun w wi ↦ (hasFDerivAt_updatePlayerVec w i wi).differentiableAt
  rw [satisfiesPlayerKKT_iff]; refine ⟨?_, ?_, ?_, hcomp_h, ?_, ?_⟩
  · intro k; let xk := G.stateTraj uStar k.castSucc
    have hL : DifferentiableAt ℝ (fun u ↦ G.instLagrangian P k xk u (vStar k.castSucc)
        (lam k.succ) (mu k.castSucc)) (uStar k) := by
      simp only [instLagrangian_apply]
      exact ((((hP k).comp (((differentiable_const xk).prodMk differentiable_id).prodMk
        (differentiable_const _))) _).add ((differentiable_inner_const_left (lam k.succ)
        ((hf k).comp ((differentiable_const xk).prodMk differentiable_id))) _)).sub
        (differentiableAt_const _)
    have hblk := playerVec_gradient_eq_gradient_update hL i
    rw [hgu k, playerVec_zero] at hblk; rw [hblk]
    simp only [instLagrangian_apply, playerInstLagrangian_apply, add_sub_assoc]
    exact gradient_add_eq_of_eq
      (((hA.differentiable_g k i).comp (((differentiable_const xk).prodMk
        (hupd (uStar k))).prodMk (differentiable_const _))) _)
      (((hP k).comp (((differentiable_const xk).prodMk (hupd (uStar k))).prodMk
        (differentiable_const _))) _)
      (((differentiable_inner_const_left (lam k.succ) ((hf k).comp
        ((differentiable_const xk).prodMk (hupd (uStar k))))).sub (differentiable_const _)) _)
      (h34.grad_u_eq k i _ _ _).symm
  · intro k; rw [hgx k]; simp only [instLagrangian_apply, playerInstLagrangian_apply, add_sub_assoc]
    exact gradient_add_eq_of_eq
      (((hP k).comp ((differentiable_id.prodMk (differentiable_const _)).prodMk
        (differentiable_const _))) _)
      (((hA.differentiable_g k i).comp ((differentiable_id.prodMk (differentiable_const _)).prodMk
        (differentiable_const _))) _)
      (((differentiable_inner_const_left (lam k.succ) ((hf k).comp (differentiable_id.prodMk
        (differentiable_const _)))).sub (differentiable_inner_const_left (mu k.castSucc)
        ((hh k.castSucc).comp (differentiable_id.prodMk (differentiable_const _))))) _)
      (h34.grad_x_eq k i _ _ _)
  · rw [hgxK]; simp only [termLagrangian_apply, playerTermLagrangian_apply]
    exact gradient_sub_eq_of_eq
      ((hPK.comp (differentiable_id.prodMk (differentiable_const _))) _)
      (((hA.differentiable_gK i).comp (differentiable_id.prodMk (differentiable_const _))) _)
      ((differentiable_inner_const_left (mu (Fin.last K)) ((hh (Fin.last K)).comp
        (differentiable_id.prodMk (differentiable_const _)))) _) (h34.grad_xK_eq i _ _)
  · intro k; let xk := G.stateTraj uStar k.castSucc
    have hL : DifferentiableAt ℝ (fun v ↦ G.instLagrangian P k xk (uStar k) v
        (lam k.succ) (mu k.castSucc)) (vStar k.castSucc) := by
      simp only [instLagrangian_apply]
      exact ((((hP k).comp ((differentiable_const (xk, uStar k)).prodMk differentiable_id)) _).add
        (differentiableAt_const _)).sub ((differentiable_inner_const_left (mu k.castSucc)
        ((hh k.castSucc).comp ((differentiable_const xk).prodMk differentiable_id))) _)
    have hvc := vecComp_playerVec (hcomp_v k) i
    rw [playerVec_gradient_eq_gradient_update hL i] at hvc
    rwa [show gradient (fun vi ↦ G.instLagrangian P k xk (uStar k)
        (updatePlayerVec (vStar k.castSucc) i vi) (lam k.succ) (mu k.castSucc)) _ =
      gradient (fun vi ↦ G.playerInstLagrangian k i xk (uStar k)
        (updatePlayerVec (vStar k.castSucc) i vi) (lam k.succ) (mu k.castSucc)) _ by
      simp only [instLagrangian_apply, playerInstLagrangian_apply, add_sub_assoc]
      exact gradient_add_eq_of_eq
        (((hP k).comp ((differentiable_const (xk, uStar k)).prodMk (hupd _))) _)
        (((hA.differentiable_g k i).comp ((differentiable_const (xk, uStar k)).prodMk (hupd _))) _)
        (((differentiable_const _).sub (differentiable_inner_const_left (mu k.castSucc)
          ((hh k.castSucc).comp ((differentiable_const xk).prodMk (hupd _))))) _)
        (h34.grad_v_eq k i _ _ _)] at hvc
  · let xK := G.stateTraj uStar (Fin.last K)
    have hL : DifferentiableAt ℝ (fun v ↦ G.termLagrangian P xK v (mu (Fin.last K)))
        (vStar (Fin.last K)) := by
      simp only [termLagrangian_apply]
      exact ((hPK.comp ((differentiable_const xK).prodMk differentiable_id)) _).sub
        ((differentiable_inner_const_left (mu (Fin.last K)) ((hh (Fin.last K)).comp
          ((differentiable_const xK).prodMk differentiable_id))) _)
    have hvc := vecComp_playerVec hcomp_vK i
    rw [playerVec_gradient_eq_gradient_update hL i] at hvc
    rwa [show gradient (fun vi ↦ G.termLagrangian P xK (updatePlayerVec (vStar (Fin.last K)) i vi)
        (mu (Fin.last K))) _ =
      gradient (fun vi ↦ G.playerTermLagrangian i xK (updatePlayerVec (vStar (Fin.last K)) i vi)
        (mu (Fin.last K))) _ by
      simp only [termLagrangian_apply, playerTermLagrangian_apply]
      exact gradient_sub_eq_of_eq
        ((hPK.comp ((differentiable_const xK).prodMk (hupd _))) _)
        (((hA.differentiable_gK i).comp ((differentiable_const xK).prodMk (hupd _))) _)
        ((differentiable_inner_const_left (mu (Fin.last K)) ((hh (Fin.last K)).comp
          ((differentiable_const xK).prodMk (hupd _)))) _) (h34.grad_vK_eq i _ _)] at hvc

/-- Verification theorem (Theorem 3.8, `thm:verfication`), general differentiable form:
if `g` and `gK` are differentiable and `Assumption35 G P` holds, every optimal solution of
`OCP` is an open-loop Nash equilibrium of `NZDG`, so `G` is an OLPDG with potential costs `P`. -/
theorem theorem_3_8_verification_of_differentiable {G : NZDG N K n r m s}
    {P : PotentialCosts K n m s} (hg : ∀ (k : Fin K) (i : Fin N),
      Differentiable ℝ (fun p : (StateVec n × JointVec m) × JointVec s ↦ G.g k i p.1.1 p.1.2 p.2))
    (hgK : ∀ i : Fin N, Differentiable ℝ (fun p : StateVec n × JointVec s ↦ G.gK i p.1 p.2))
    (h34 : G.Assumption35 P) : G.IsOLPDGWith P := by
  rw [isOLPDGWith_iff]; intro uStar vStar hopt
  rw [isOCPOptimal_iff] at hopt; rw [isOpenLoopNashEquilibrium_iff]
  refine ⟨hopt.1, fun i wi zi hadm ↦ ?_⟩
  linarith [hopt.2 (updateUProfile uStar i wi) (updateVProfile vStar i zi) hadm,
    lemma_3_6_difference_condition_of_differentiable i (fun k ↦ hg k i) (hgK i)
      h34 uStar vStar wi zi]

/-- Verification theorem (Theorem 3.8, `thm:verfication`): under Assumptions 2.1 and 3.5,
every optimal solution of `OCP` is an open-loop Nash equilibrium of `NZDG`. -/
theorem theorem_3_8_verification {G : NZDG N K n r m s} {P : PotentialCosts K n m s}
    (hA : G.Assumption21) (h34 : G.Assumption35 P) : G.IsOLPDGWith P :=
  theorem_3_8_verification_of_differentiable
    (fun k i ↦ hA.differentiable_g k i) (fun i ↦ hA.differentiable_gK i) h34

/-- Corollary of Theorem 3.8: under Assumptions 2.1 and 3.5, `G` is an OLPDG. -/
theorem theorem_3_8_isOLPDG {G : NZDG N K n r m s} {P : PotentialCosts K n m s}
    (hA : G.Assumption21) (h34 : G.Assumption35 P) : G.IsOLPDG :=
  (isOLPDG_iff G).2 ⟨P, theorem_3_8_verification hA h34⟩

end NZDG

/-! ### Section 3.2: Lemma 3.11 — Conservative Vector Fields on Convex Open Domains -/

section ConservativeField

/-- Symmetry of the Jacobian matrix of a vector field `F : ℝ^ι → ℝ^ι` on `Ω` (Lemma 3.11(b),
eq. (23), Remark 3.12): `∂[F(x)]_i / ∂[x]_j = ∂[F(x)]_j / ∂[x]_i` for all `x ∈ Ω` and `i, j`. -/
def IsSymmetricJacobianOn {ι : Type*} [DecidableEq ι]
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (Ω : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∀ x ∈ Ω, ∀ i j : ι, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single j 1) =
    fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single i 1)

/-- Definitional equality for `IsSymmetricJacobianOn`. -/
theorem isSymmetricJacobianOn_def {ι : Type*} [DecidableEq ι]
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (Ω : Set (EuclideanSpace ℝ ι)) :
    IsSymmetricJacobianOn F Ω = ∀ x ∈ Ω, ∀ i j : ι,
      fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single i 1) := by rfl

/-- Characterization of `IsSymmetricJacobianOn`. -/
@[simp] theorem isSymmetricJacobianOn_iff {ι : Type*} [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ ι)} :
    IsSymmetricJacobianOn F Ω ↔ ∀ x ∈ Ω, ∀ i j : ι,
      fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single i 1) := by rfl

/-- Equivalent coordinate-free (inner-product) symmetry of the Fréchet derivative of `F` on `Ω`
(Remark 3.12). -/
theorem isSymmetricJacobianOn_iff_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ ι)}
    (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ F x) :
    IsSymmetricJacobianOn F Ω ↔
      ∀ x ∈ Ω, ∀ u v : EuclideanSpace ℝ ι, ⟪fderiv ℝ F x u, v⟫_ℝ = ⟪fderiv ℝ F x v, u⟫_ℝ := by
  have hcoord : ∀ x ∈ Ω, ∀ i : ι, ∀ u : EuclideanSpace ℝ ι,
      fderiv ℝ (fun y ↦ F y i) x u = ⟪fderiv ℝ F x u, EuclideanSpace.single i 1⟫_ℝ :=
    fun x hx i u ↦ by
      have hcomp' : HasFDerivAt (fun y ↦ F y i) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
          (EuclideanSpace.single i 1)).comp (fderiv ℝ F x)) x := by
        convert (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
          (EuclideanSpace.single i 1)).hasFDerivAt.comp x (hdiff x hx).hasFDerivAt using 1
        funext y; simp [EuclideanSpace.inner_single_left]
      simpa [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_comm] using congrArg (fun L ↦ L u) hcomp'.fderiv
  constructor
  · intro hsym x hx u v
    have hdecomp : ∀ w : EuclideanSpace ℝ ι, w = ∑ j : ι, w j • EuclideanSpace.single j (1 : ℝ) :=
      fun w ↦ by ext k; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hdecomp u, hdecomp v]
    conv_rhs => rw [hdecomp u, hdecomp v]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij := hsym x hx i j; rw [hcoord x hx i, hcoord x hx j] at hij; rw [hij]; ring
  · intro hinner x hx i j
    rw [hcoord x hx i, hcoord x hx j]
    exact hinner x hx (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- Straight-line integral potential `Φ(x) = c + ∫_0^1 ⟨F(a + z (x - a)), x - a⟩ dz`. -/
noncomputable def lineIntegralPotential {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (a : EuclideanSpace ℝ ι) (c : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  c + ∫ z in (0 : ℝ)..1, ⟪F (a + z • (x - a)), x - a⟫_ℝ

/-- Definitional equality for `lineIntegralPotential`. -/
theorem lineIntegralPotential_def {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (a : EuclideanSpace ℝ ι) (c : ℝ)
    (x : EuclideanSpace ℝ ι) : lineIntegralPotential F a c x =
      c + ∫ z in (0 : ℝ)..1, ⟪F (a + z • (x - a)), x - a⟫_ℝ := by rfl

/-- Evaluation formula for `lineIntegralPotential`. -/
@[simp] theorem lineIntegralPotential_apply {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (a : EuclideanSpace ℝ ι) (c : ℝ)
    (x : EuclideanSpace ℝ ι) : lineIntegralPotential F a c x =
      c + ∫ z in (0 : ℝ)..1, ⟪F (a + z • (x - a)), x - a⟫_ℝ := by rfl

private noncomputable def vecToForm1 (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι [⋀^Fin 1]→L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ ι) ℝ
        (0 : Fin 1) (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) u)
      map_add' := fun _ _ ↦ by ext f; simp
      map_smul' := fun _ _ ↦ by ext f; simp }

private noncomputable def evalForm0 (ι : Type*) [Fintype ι] :
    (EuclideanSpace ℝ ι [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun α ↦ α ![], map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun α ↦ by simpa using α.le_opNorm ![])

/-- Differentiability and exact gradient of `lineIntegralPotential` on a convex open domain
(via Poincaré's lemma `StarConvex.extDeriv_poincareHomotopy`). -/
theorem hasGradientAt_lineIntegralPotential {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hsym : IsSymmetricJacobianOn F Ω) {a : EuclideanSpace ℝ ι} (ha : a ∈ Ω) (c : ℝ) :
    ∀ x ∈ Ω, HasGradientAt (lineIntegralPotential F a c) (F x) x := by
  let α : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι [⋀^Fin 1]→L[ℝ] ℝ) := fun x ↦ vecToForm1 ι (F x)
  have hα : ContDiffOn ℝ 1 α Ω := (vecToForm1 ι).contDiff.comp_contDiffOn hF
  have hα1 : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞) α Ω := by rwa [WithTop.coe_one]
  have hdiffF : ∀ x ∈ Ω, DifferentiableAt ℝ F x := fun x hx ↦
    (hF.differentiableOn (by decide) x hx).differentiableAt (hΩ_open.mem_nhds hx)
  have hinner_sym := (isSymmetricJacobianOn_iff_inner hdiffF).1 hsym
  have hclosed : ∀ y ∈ Ω, extDeriv α y = 0 := fun y hy ↦ by
    ext v; rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl,
      TauCeti.extDeriv_apply_pair_of_differentiableAt
        ((hα.differentiableOn (by decide) y hy).differentiableAt (hΩ_open.mem_nhds hy))]
    have hterm : ∀ w : EuclideanSpace ℝ ι, fderiv ℝ (fun z ↦ α z (fun _ ↦ w)) y =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) w).comp (fderiv ℝ F y) := fun w ↦ by
      have hcomp' : HasFDerivAt (fun z ↦ α z (fun _ ↦ w))
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) w).comp (fderiv ℝ F y)) y := by
        convert (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) w).hasFDerivAt.comp y
          (hdiffF y hy).hasFDerivAt using 1
        funext z; simp [α, vecToForm1, real_inner_comm]
      exact hcomp'.fderiv
    rw [hterm (v 1), hterm (v 0)]
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    change ⟪v 1, fderiv ℝ F y (v 0)⟫_ℝ - ⟪v 0, fderiv ℝ F y (v 1)⟫_ℝ = 0
    rw [real_inner_comm (fderiv ℝ F y (v 0)) (v 1), real_inner_comm (fderiv ℝ F y (v 1)) (v 0),
      hinner_sym y hy (v 0) (v 1), sub_self]
  have hstar : StarConvex ℝ a Ω := hΩ_conv.starConvex ha
  have hK_cd : ContDiffOn ℝ 1 (TauCeti.poincareHomotopy a α) Ω := by
    have h := hstar.contDiffOn_poincareHomotopy hΩ_open (r := 1) hα1; rwa [WithTop.coe_one] at h
  have hline_eq : ∀ x ∈ Ω,
      lineIntegralPotential F a c x = c + evalForm0 ι (TauCeti.poincareHomotopy a α x) := by
    intro x hx; rw [lineIntegralPotential_apply, TauCeti.poincareHomotopy_apply]
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ (t ^ 0) • (α (AffineMap.lineMap a x t)).curryLeft (x - a))
        MeasureTheory.volume (0 : ℝ) 1 := by
      have hseg : Set.MapsTo (AffineMap.lineMap a x) (Set.uIcc (0 : ℝ) 1) Ω := fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht; exact hΩ_conv.lineMap_mem ha hx ht
      exact ((continuousOn_pow 0).smul (((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ)
        (E := EuclideanSpace ℝ ι) (F := ℝ) (n := 0)).toContinuousLinearMap.flip
        (x - a)).continuous.comp_continuousOn
          (hα.continuousOn.comp AffineMap.lineMap_continuous.continuousOn hseg))).intervalIntegrable
    rw [← (evalForm0 ι).intervalIntegral_comp_comm hint]; congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [evalForm0, α, vecToForm1, AffineMap.lineMap_apply_module', add_comm a, inner_sub_right]
  intro x hx; rw [hasGradientAt_iff_hasFDerivAt]
  have hK_diff := (hK_cd.differentiableOn (by decide) x hx).differentiableAt (hΩ_open.mem_nhds hx)
  have hcomp : HasFDerivAt (fun y ↦ c + evalForm0 ι (TauCeti.poincareHomotopy a α y))
      ((evalForm0 ι).comp (fderiv ℝ (TauCeti.poincareHomotopy a α) x)) x :=
    ((evalForm0 ι).hasFDerivAt.comp x hK_diff.hasFDerivAt).const_add c
  rw [show (evalForm0 ι).comp (fderiv ℝ (TauCeti.poincareHomotopy a α) x) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (F x) by
    ext v; have hev := congrArg (fun β ↦ β ![v]) (hstar.extDeriv_poincareHomotopy hΩ_open hα
      hclosed hx); rw [TauCeti.extDeriv_apply_fin_one] at hev; simpa [evalForm0, α, vecToForm1]
      using hev] at hcomp
  exact hcomp.congr_of_eventuallyEq (by
    filter_upwards [hΩ_open.mem_nhds hx] with y hy; exact hline_eq y hy)

/-- Equivalence (a) ↔ (b) of Lemma 3.11 (`lem:potential`): a `C^1` vector field `F` on a convex
open domain `Ω` is conservative iff its Jacobian is symmetric on `Ω`. -/
theorem lemma_3_11_conservative_iff_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hF : ContDiffOn ℝ 1 F Ω) :
    (∃ Φ : EuclideanSpace ℝ ι → ℝ, ∀ x ∈ Ω, HasGradientAt Φ (F x) x) ↔
      IsSymmetricJacobianOn F Ω := by
  have hdiffF : ∀ x ∈ Ω, DifferentiableAt ℝ F x := fun x hx ↦
    (hF.differentiableOn (by decide) x hx).differentiableAt (hΩ_open.mem_nhds hx)
  constructor
  · rintro ⟨Φ, hΦ⟩; rw [isSymmetricJacobianOn_iff_inner hdiffF]; intro x hx u v
    have hΦ_cd : ContDiffAt ℝ 2 Φ x :=
      (contDiffAt_succ_iff_hasFDerivAt (n := 1)).2
        ⟨fun y ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (F y),
         ⟨Ω, hΩ_open.mem_nhds hx, fun y hy ↦ hasGradientAt_iff_hasFDerivAt.1 (hΦ y hy)⟩,
         (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).contDiff.contDiffAt.comp x
           (hF.contDiffAt (hΩ_open.mem_nhds hx))⟩
    have hsym2 := (hΦ_cd.isSymmSndFDerivAt (by simp)).eq u v
    have hdual_fderiv : ∀ w, fderiv ℝ (fderiv ℝ Φ) x w =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (fderiv ℝ F x w) := fun w ↦ by
      have hfderiv_eq : fderiv ℝ Φ =ᶠ[𝓝 x]
          fun y ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (F y) := by
        filter_upwards [hΩ_open.mem_nhds hx] with y hy
        exact (hasGradientAt_iff_hasFDerivAt.1 (hΦ y hy)).fderiv
      rw [(((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).hasFDerivAt.comp x
        (hdiffF x hx).hasFDerivAt).congr_of_eventuallyEq hfderiv_eq).fderiv]; rfl
    have h1 := congrArg (fun L ↦ L v) (hdual_fderiv u)
    have h2 := congrArg (fun L ↦ L u) (hdual_fderiv v)
    simp only [InnerProductSpace.toDual_apply_apply] at h1 h2; linarith
  · intro hsym
    rcases Ω.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨fun _ ↦ 0, fun _ h ↦ h.elim⟩
    · exact ⟨lineIntegralPotential F a 0,
        hasGradientAt_lineIntegralPotential hΩ_open hΩ_conv hF hsym ha 0⟩

/-- Part (c) of Lemma 3.11 (`lem:potential`): path-integral evaluation of a potential function
along any `C^1` curve `α : [0, 1] → Ω` from `a` to `b`. -/
theorem lemma_3_11_path_integral {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ ι)}
    {Φ : EuclideanSpace ℝ ι → ℝ} (hF_cont : ContinuousOn F Ω)
    (hΦ : ∀ x ∈ Ω, HasGradientAt Φ (F x) x)
    {α : ℝ → EuclideanSpace ℝ ι} {a b : EuclideanSpace ℝ ι}
    (hα_mem : ∀ z ∈ Set.Icc (0 : ℝ) 1, α z ∈ Ω)
    (hα_deriv : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt α (deriv α z) z)
    (hα_dcont : ContinuousOn (deriv α) (Set.Icc (0 : ℝ) 1)) (hα0 : α 0 = a) (hα1 : α 1 = b) :
    Φ b - Φ a = ∫ z in (0 : ℝ)..1, ⟪F (α z), deriv α z⟫_ℝ := by
  have hcomp_deriv : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Φ (α t)) ⟪F (α z), deriv α z⟫_ℝ z := fun z hz ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hz; rw [← InnerProductSpace.toDual_apply_apply]
    exact (hasGradientAt_iff_hasFDerivAt.1 (hΦ (α z) (hα_mem z hz))).comp_hasDerivAt z
      (hα_deriv z hz)
  have hint : IntervalIntegrable (fun z ↦ ⟪F (α z), deriv α z⟫_ℝ) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
    exact (hF_cont.comp (fun z hz ↦ (hα_deriv z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ hα_mem z hz)).inner hα_dcont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hint
  rw [hα0, hα1] at hftc; exact hftc.symm

/-- Piecewise-`C^1` curve version of Lemma 3.11(c) over a finite monotone partition
`0 = t_0 ≤ t_1 ≤ ... ≤ t_M = 1`. -/
theorem lemma_3_11_piecewise_path_integral {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ ι)}
    {Φ : EuclideanSpace ℝ ι → ℝ} (hΦ : ∀ x ∈ Ω, HasGradientAt Φ (F x) x)
    {M : ℕ} {t : Fin (M + 1) → ℝ} (ht_mono : Monotone t) (ht0 : t 0 = 0) (htM : t (Fin.last M) = 1)
    {α : ℝ → EuclideanSpace ℝ ι} {a b : EuclideanSpace ℝ ι}
    (hα_cont : ContinuousOn α (Set.Icc (0 : ℝ) 1)) (hα_mem : ∀ z ∈ Set.Icc (0 : ℝ) 1, α z ∈ Ω)
    (hα_deriv : ∀ j : Fin M, ∀ z ∈ Set.Ioo (t j.castSucc) (t j.succ), HasDerivAt α (deriv α z) z)
    (hα_int : ∀ j : Fin M, IntervalIntegrable (fun z ↦ ⟪F (α z), deriv α z⟫_ℝ)
      MeasureTheory.volume (t j.castSucc) (t j.succ)) (hα0 : α 0 = a) (hα1 : α 1 = b) :
    Φ b - Φ a = ∫ z in (0 : ℝ)..1, ⟪F (α z), deriv α z⟫_ℝ := by
  let p : ℕ → ℝ := fun k ↦ if hk : k < M + 1 then t ⟨k, hk⟩ else 1
  have hp0 : p 0 = 0 := by simp [p, ht0]
  have hpM : p M = 1 := by simp only [p, Nat.lt_succ_self, ↓reduceDIte]; exact htM
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun z ↦ ⟪F (α z), deriv α z⟫_ℝ) (a := p) (n := M) (fun k hk ↦ by
      simp only [p, Nat.lt_succ_of_lt hk, Nat.succ_lt_succ hk, ↓reduceDIte]; exact hα_int ⟨k, hk⟩)
  rw [hp0, hpM] at hsum; rw [← hsum]
  have hΦ_cont : ContinuousOn Φ Ω := fun x hx ↦
    (hasGradientAt_iff_hasFDerivAt.1 (hΦ x hx)).continuousAt.continuousWithinAt
  have hterm : ∀ k ∈ Finset.range M,
      ∫ z in p k..p (k + 1), ⟪F (α z), deriv α z⟫_ℝ = Φ (α (p (k + 1))) - Φ (α (p k)) := by
    intro k hk; have hlt : k < M := Finset.mem_range.1 hk; let j : Fin M := ⟨k, hlt⟩
    rw [show p k = t j.castSucc by dsimp [p, j]; split_ifs <;> [rfl; omega],
      show p (k + 1) = t j.succ by dsimp [p, j]; split_ifs <;> [rfl; omega]]
    have hsub : Set.Icc (t j.castSucc) (t j.succ) ⊆ Set.Icc (0 : ℝ) 1 := fun z hz ↦
      ⟨le_trans (ht0 ▸ ht_mono (Fin.zero_le _)) hz.1,
       le_trans hz.2 (htM ▸ ht_mono (Fin.le_last _))⟩
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (ht_mono (Fin.castSucc_le_succ j))
      (hΦ_cont.comp (hα_cont.mono hsub) (fun z hz ↦ hα_mem z (hsub hz)))
      (fun z hz ↦ by
        rw [← InnerProductSpace.toDual_apply_apply]
        exact (hasGradientAt_iff_hasFDerivAt.1
          (hΦ (α z) (hα_mem z (hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩)))).comp_hasDerivAt z
          (hα_deriv j z hz)) (hα_int j)
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun k ↦ Φ (α (p k))) M, hp0, hpM, hα0, hα1]

end ConservativeField

/-! ### Section 3.2: Stacked Spaces, Theorem 3.13 (Construction), and Remark 3.14 -/
section PotentialConstruction

/-- Index type for the stacked stage vector `(x_k, u_k, v_k)` of dimension `n + m + s`. -/
public abbrev StageIdx (n : ℕ) {N : ℕ} (m s : Fin N → ℕ) := Fin n ⊕ JointIdx m ⊕ JointIdx s
/-- Stacked Euclidean space `ℝ^{n + m + s}` for stage `k < K`. -/
public abbrev StageVec (n : ℕ) {N : ℕ} (m s : Fin N → ℕ) := EuclideanSpace ℝ (StageIdx n m s)
/-- Index type for the stacked terminal vector `(x_K, v_K)` of dimension `n + s`. -/
public abbrev TermIdx (n : ℕ) {N : ℕ} (s : Fin N → ℕ) := Fin n ⊕ JointIdx s
/-- Stacked Euclidean space `ℝ^{n + s}` for the terminal stage `K`. -/
public abbrev TermVec (n : ℕ) {N : ℕ} (s : Fin N → ℕ) := EuclideanSpace ℝ (TermIdx n s)

section StagePack
variable {n N : ℕ} {m s : Fin N → ℕ}
/-- Pack `(x, u, v)` into the stacked stage vector `StageVec n m s`. -/
def packStage (x : StateVec n) (u : JointVec m) (v : JointVec s) : StageVec n m s :=
  WithLp.toLp 2 (Sum.elim x (Sum.elim u v))
/-- Extract the state block `x` from a stacked stage vector. -/
def stageX (w : StageVec n m s) : StateVec n := WithLp.toLp 2 (fun i ↦ w (Sum.inl i))
/-- Extract the `u`-control block from a stacked stage vector. -/
def stageU (w : StageVec n m s) : JointVec m := WithLp.toLp 2 (fun p ↦ w (Sum.inr (Sum.inl p)))
/-- Extract the `v`-control block from a stacked stage vector. -/
def stageV (w : StageVec n m s) : JointVec s := WithLp.toLp 2 (fun p ↦ w (Sum.inr (Sum.inr p)))
@[simp] theorem stageX_packStage (x : StateVec n) (u : JointVec m) (v : JointVec s) :
    stageX (packStage x u v) = x := by ext i; rfl
@[simp] theorem stageU_packStage (x : StateVec n) (u : JointVec m) (v : JointVec s) :
    stageU (packStage x u v) = u := by ext p; rfl
@[simp] theorem stageV_packStage (x : StateVec n) (u : JointVec m) (v : JointVec s) :
    stageV (packStage x u v) = v := by ext p; rfl
@[simp] theorem packStage_unpack (w : StageVec n m s) :
    packStage (stageX w) (stageU w) (stageV w) = w := by ext (i | p | q) <;> rfl
/-- Continuous linear equivalence between `(ℝ^n × ℝ^m) × ℝ^s` and `StageVec n m s`. -/
noncomputable def packStageCLE (n : ℕ) {N : ℕ} (m s : Fin N → ℕ) :
    ((StateVec n × JointVec m) × JointVec s) ≃L[ℝ] StageVec n m s :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ packStage p.1.1 p.1.2 p.2
      invFun := fun w ↦ ((stageX w, stageU w), stageV w)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
      right_inv := packStage_unpack
      map_add' := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ↦ by ext (i | p | q) <;> rfl
      map_smul' := fun _ ⟨⟨_, _⟩, _⟩ ↦ by ext (i | p | q) <;> rfl }
@[simp] theorem packStageCLE_apply (p : (StateVec n × JointVec m) × JointVec s) :
    packStageCLE n m s p = packStage p.1.1 p.1.2 p.2 := by
  rw [packStageCLE, LinearEquiv.coe_toContinuousLinearEquiv']; rfl
theorem inner_packStage (x₁ x₂ : StateVec n) (u₁ u₂ : JointVec m) (v₁ v₂ : JointVec s) :
    ⟪packStage x₁ u₁ v₁, packStage x₂ u₂ v₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪u₁, u₂⟫_ℝ + ⟪v₁, v₂⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, packStage, Sum.elim_inl, Sum.elim_inr]; ring

private noncomputable def packStageXCLM : StateVec n →L[ℝ] StageVec n m s :=
  LinearMap.toContinuousLinearMap
    ⟨⟨(packStage · 0 0), fun _ _ ↦ by ext (i | p | q) <;> simp [packStage]⟩,
      fun _ _ ↦ by ext (i | p | q) <;> simp [packStage]⟩
private noncomputable def packStageUCLM : JointVec m →L[ℝ] StageVec n m s :=
  LinearMap.toContinuousLinearMap
    ⟨⟨(packStage 0 · 0), fun _ _ ↦ by ext (i | p | q) <;> simp [packStage]⟩,
      fun _ _ ↦ by ext (i | p | q) <;> simp [packStage]⟩
private noncomputable def packStageVCLM : JointVec s →L[ℝ] StageVec n m s :=
  LinearMap.toContinuousLinearMap
    ⟨⟨(packStage 0 0 ·), fun _ _ ↦ by ext (i | p | q) <;> simp [packStage]⟩,
      fun _ _ ↦ by ext (i | p | q) <;> simp [packStage]⟩

private theorem hasFDerivAt_packStage_x (x : StateVec n) (u : JointVec m) (v : JointVec s) :
    HasFDerivAt (fun y ↦ packStage y u v) (packStageXCLM (n := n) (m := m) (s := s)) x := by
  rw [show (fun y : StateVec n ↦ packStage y u v) = fun y ↦ packStageXCLM y + packStage 0 u v from
    funext fun y ↦ by ext (i | p | q) <;> simp [packStage, packStageXCLM]]
  exact packStageXCLM.hasFDerivAt.add_const _
private theorem hasFDerivAt_packStage_u (x : StateVec n) (u : JointVec m) (v : JointVec s) :
    HasFDerivAt (fun u' ↦ packStage x u' v) (packStageUCLM (n := n) (m := m) (s := s)) u := by
  rw [show (fun u' : JointVec m ↦ packStage x u' v) = fun u' ↦ packStageUCLM u' + packStage x 0 v
    from funext fun u' ↦ by ext (i | p | q) <;> simp [packStage, packStageUCLM]]
  exact packStageUCLM.hasFDerivAt.add_const _
private theorem hasFDerivAt_packStage_v (x : StateVec n) (u : JointVec m) (v : JointVec s) :
    HasFDerivAt (fun v' ↦ packStage x u v') (packStageVCLM (n := n) (m := m) (s := s)) v := by
  rw [show (fun v' : JointVec s ↦ packStage x u v') = fun v' ↦ packStageVCLM v' + packStage x u 0
    from funext fun v' ↦ by ext (i | p | q) <;> simp [packStage, packStageVCLM]]
  exact packStageVCLM.hasFDerivAt.add_const _

private theorem single_stageX (a : Fin n) :
    (EuclideanSpace.single (Sum.inl a) (1 : ℝ) : StageVec n m s) =
      packStage (EuclideanSpace.single a 1) 0 0 := by
  ext (b | p | q) <;> simp [packStage, EuclideanSpace.single]
private theorem single_stageU (i : Fin N) (a : Fin (m i)) :
    (EuclideanSpace.single (Sum.inr (Sum.inl ⟨i, a⟩)) (1 : ℝ) : StageVec n m s) =
      packStage 0 (embedPlayerCLM i (EuclideanSpace.single a 1)) 0 := by
  ext (b | ⟨p, q⟩ | r) <;> simp [packStage, EuclideanSpace.single]
  by_cases hp : p = i
  · subst hp; simp
  · simp [hp]
private theorem single_stageV (i : Fin N) (a : Fin (s i)) :
    (EuclideanSpace.single (Sum.inr (Sum.inr ⟨i, a⟩)) (1 : ℝ) : StageVec n m s) =
      packStage 0 0 (embedPlayerCLM i (EuclideanSpace.single a 1)) := by
  ext (b | p | ⟨q, r⟩) <;> simp [packStage, EuclideanSpace.single]
  by_cases hq : q = i
  · subst hq; simp
  · simp [hq]

private noncomputable def projStageU (i : Fin N) :
    StageVec n m s →L[ℝ] EuclideanSpace ℝ (Fin (m i)) :=
  LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ playerVec (stageU z) i,
    fun _ _ ↦ by ext l; simp [stageU]⟩, fun _ _ ↦ by ext l; simp [stageU]⟩
private noncomputable def projStageV (i : Fin N) :
    StageVec n m s →L[ℝ] EuclideanSpace ℝ (Fin (s i)) :=
  LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ playerVec (stageV z) i,
    fun _ _ ↦ by ext l; simp [stageV]⟩, fun _ _ ↦ by ext l; simp [stageV]⟩
end StagePack

section TermPack
variable {n N : ℕ} {s : Fin N → ℕ}

/-- Pack `(x, v)` into the stacked terminal vector `TermVec n s`. -/
def packTerm (x : StateVec n) (v : JointVec s) : TermVec n s := WithLp.toLp 2 (Sum.elim x v)
/-- Extract the state block `x` from a stacked terminal vector. -/
def termX (w : TermVec n s) : StateVec n := WithLp.toLp 2 (fun i ↦ w (Sum.inl i))
/-- Extract the `v`-control block from a stacked terminal vector. -/
def termV (w : TermVec n s) : JointVec s := WithLp.toLp 2 (fun p ↦ w (Sum.inr p))

@[simp] theorem termX_packTerm (x : StateVec n) (v : JointVec s) :
    termX (packTerm x v) = x := by ext i; rfl
@[simp] theorem termV_packTerm (x : StateVec n) (v : JointVec s) :
    termV (packTerm x v) = v := by ext p; rfl
@[simp] theorem packTerm_unpack (w : TermVec n s) :
    packTerm (termX w) (termV w) = w := by ext (i | p) <;> rfl

/-- Continuous linear equivalence between `ℝ^n × ℝ^s` and `TermVec n s`. -/
noncomputable def packTermCLE (n : ℕ) {N : ℕ} (s : Fin N → ℕ) :
    (StateVec n × JointVec s) ≃L[ℝ] TermVec n s :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ packTerm p.1 p.2, invFun := fun w ↦ (termX w, termV w)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := packTerm_unpack
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext (i | p) <;> rfl
      map_smul' := fun _ ⟨_, _⟩ ↦ by ext (i | p) <;> rfl }

@[simp] theorem packTermCLE_apply (p : StateVec n × JointVec s) :
    packTermCLE n s p = packTerm p.1 p.2 := by
  rw [packTermCLE, LinearEquiv.coe_toContinuousLinearEquiv']; rfl

theorem inner_packTerm (x₁ x₂ : StateVec n) (v₁ v₂ : JointVec s) :
    ⟪packTerm x₁ v₁, packTerm x₂ v₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪v₁, v₂⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, packTerm, Sum.elim_inl, Sum.elim_inr]

private noncomputable def packTermXCLM : StateVec n →L[ℝ] TermVec n s :=
  LinearMap.toContinuousLinearMap
    ⟨⟨(packTerm · 0), fun _ _ ↦ by ext (i | p) <;> simp [packTerm]⟩,
      fun _ _ ↦ by ext (i | p) <;> simp [packTerm]⟩
private noncomputable def packTermVCLM : JointVec s →L[ℝ] TermVec n s :=
  LinearMap.toContinuousLinearMap
    ⟨⟨(packTerm 0 ·), fun _ _ ↦ by ext (i | p) <;> simp [packTerm]⟩,
      fun _ _ ↦ by ext (i | p) <;> simp [packTerm]⟩

private theorem hasFDerivAt_packTerm_x (x : StateVec n) (v : JointVec s) :
    HasFDerivAt (fun y ↦ packTerm y v) (packTermXCLM (n := n) (s := s)) x := by
  rw [show (fun y : StateVec n ↦ packTerm y v) = fun y ↦ packTermXCLM y + packTerm 0 v from
    funext fun y ↦ by ext (i | p) <;> simp [packTerm, packTermXCLM]]
  exact packTermXCLM.hasFDerivAt.add_const _
private theorem hasFDerivAt_packTerm_v (x : StateVec n) (v : JointVec s) :
    HasFDerivAt (fun v' ↦ packTerm x v') (packTermVCLM (n := n) (s := s)) v := by
  rw [show (fun v' : JointVec s ↦ packTerm x v') = fun v' ↦ packTermVCLM v' + packTerm x 0 from
    funext fun v' ↦ by ext (i | p) <;> simp [packTerm, packTermVCLM]]
  exact packTermVCLM.hasFDerivAt.add_const _

private theorem single_termX (a : Fin n) :
    (EuclideanSpace.single (Sum.inl a) (1 : ℝ) : TermVec n s) =
      packTerm (EuclideanSpace.single a 1) 0 := by
  ext (b | p) <;> simp [packTerm, EuclideanSpace.single]
private theorem single_termV (i : Fin N) (a : Fin (s i)) :
    (EuclideanSpace.single (Sum.inr ⟨i, a⟩) (1 : ℝ) : TermVec n s) =
      packTerm 0 (embedPlayerCLM i (EuclideanSpace.single a 1)) := by
  ext (b | ⟨p, q⟩) <;> simp [packTerm, EuclideanSpace.single]
  by_cases hp : p = i
  · subst hp; simp
  · simp [hp]

private noncomputable def projTermV (i : Fin N) :
    TermVec n s →L[ℝ] EuclideanSpace ℝ (Fin (s i)) :=
  LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ playerVec (termV z) i,
    fun _ _ ↦ by ext l; simp [termV]⟩, fun _ _ ↦ by ext l; simp [termV]⟩
end TermPack

private theorem inner_jointVec_eq_sum_playerVec {N : ℕ} {d : Fin N → ℕ} (a b : JointVec d) :
    ⟪a, b⟫_ℝ = ∑ i : Fin N, ⟪playerVec a i, playerVec b i⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_sigma, playerVec_apply]

private theorem fderiv_fderiv_symm_of_contDiff2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (w d₁ d₂ : E) :
    fderiv ℝ (fun z ↦ fderiv ℝ φ z d₂) w d₁ = fderiv ℝ (fun z ↦ fderiv ℝ φ z d₁) w d₂ := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ φ) w :=
    (((contDiff_succ_iff_fderiv (n := 1)).1 hφ).2.2.differentiable (by decide)) w
  have h1 := congrArg (fun L ↦ L d₁)
    ((ContinuousLinearMap.apply ℝ ℝ d₂).hasFDerivAt.comp w hf1.hasFDerivAt).fderiv
  have h2 := congrArg (fun L ↦ L d₂)
    ((ContinuousLinearMap.apply ℝ ℝ d₁).hasFDerivAt.comp w hf1.hasFDerivAt).fderiv
  simp only [Function.comp_def, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.comp_apply] at h1 h2
  rw [h1, h2]; exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq d₁ d₂

namespace NZDG

variable {N K n r : ℕ} {m s : Fin N → ℕ}

/-- Cross-player second-partial and state-gradient symmetry conditions for constructing
potential cost functions (Theorem 3.13, eqs. (25a)–(25c)). -/
structure SatisfiesPotentialSymmetry (G : NZDG N K n r m s) : Prop where
  /-- (25a) `∂²g_k^i / (∂(u_k^j)' ∂u_k^i) = (∂²g_k^j / (∂(u_k^i)' ∂u_k^j))'`. -/
  symm_uu : ∀ (k : Fin K) (i j : Fin N) (x : StateVec n) (u : JointVec m) (v : JointVec s)
      (a : EuclideanSpace ℝ (Fin (m i))) (b : EuclideanSpace ℝ (Fin (m j))),
    ⟪fderiv ℝ (fun u' ↦ gradient (fun ui ↦ G.g k i x (updatePlayerVec u' i ui) v)
        (playerVec u' i)) u (embedPlayerCLM j b), a⟫_ℝ =
      ⟪fderiv ℝ (fun u' ↦ gradient (fun uj ↦ G.g k j x (updatePlayerVec u' j uj) v)
        (playerVec u' j)) u (embedPlayerCLM i a), b⟫_ℝ
  /-- (25b, stage) `∂g_k^i / ∂x_k = ∂g_k^j / ∂x_k` for `k < K`. -/
  grad_x_eq : ∀ (k : Fin K) (i j : Fin N) (x : StateVec n) (u : JointVec m) (v : JointVec s),
    gradient (fun y ↦ G.g k i y u v) x = gradient (fun y ↦ G.g k j y u v) x
  /-- (25b, terminal) `∂g_K^i / ∂x_K = ∂g_K^j / ∂x_K`. -/
  grad_xK_eq : ∀ (i j : Fin N) (x : StateVec n) (v : JointVec s),
    gradient (fun y ↦ G.gK i y v) x = gradient (fun y ↦ G.gK j y v) x
  /-- (25c, stage) `∂²g_k^i / (∂(v_k^j)' ∂v_k^i) = (∂²g_k^j / (∂(v_k^i)' ∂v_k^j))'`. -/
  symm_vv : ∀ (k : Fin K) (i j : Fin N) (x : StateVec n) (u : JointVec m) (v : JointVec s)
      (a : EuclideanSpace ℝ (Fin (s i))) (b : EuclideanSpace ℝ (Fin (s j))),
    ⟪fderiv ℝ (fun v' ↦ gradient (fun vi ↦ G.g k i x u (updatePlayerVec v' i vi))
        (playerVec v' i)) v (embedPlayerCLM j b), a⟫_ℝ =
      ⟪fderiv ℝ (fun v' ↦ gradient (fun vj ↦ G.g k j x u (updatePlayerVec v' j vj))
        (playerVec v' j)) v (embedPlayerCLM i a), b⟫_ℝ
  /-- (25c, terminal) `∂²g_K^i / (∂(v_K^j)' ∂v_K^i) = (∂²g_K^j / (∂(v_K^i)' ∂v_K^j))'`. -/
  symm_vvK : ∀ (i j : Fin N) (x : StateVec n) (v : JointVec s)
      (a : EuclideanSpace ℝ (Fin (s i))) (b : EuclideanSpace ℝ (Fin (s j))),
    ⟪fderiv ℝ (fun v' ↦ gradient (fun vi ↦ G.gK i x (updatePlayerVec v' i vi))
        (playerVec v' i)) v (embedPlayerCLM j b), a⟫_ℝ =
      ⟪fderiv ℝ (fun v' ↦ gradient (fun vj ↦ G.gK j x (updatePlayerVec v' j vj))
        (playerVec v' j)) v (embedPlayerCLM i a), b⟫_ℝ

/-- Stage vector field `F_k(x_k, u_k, v_k)` of dimension `n + m + s` (Theorem 3.13). -/
noncomputable def stageVectorField (G : NZDG N K n r m s) [NeZero N] (k : Fin K)
    (w : StageVec n m s) : StageVec n m s :=
  packStage
    (gradient (fun y ↦ G.g k 0 y (stageU w) (stageV w)) (stageX w))
    (WithLp.toLp 2 (fun p : JointIdx m ↦
      gradient (fun ui ↦ G.g k p.1 (stageX w) (updatePlayerVec (stageU w) p.1 ui) (stageV w))
        (playerVec (stageU w) p.1) p.2))
    (WithLp.toLp 2 (fun p : JointIdx s ↦
      gradient (fun vi ↦ G.g k p.1 (stageX w) (stageU w) (updatePlayerVec (stageV w) p.1 vi))
        (playerVec (stageV w) p.1) p.2))

/-- Terminal vector field `F_K(x_K, v_K)` of dimension `n + s` (Theorem 3.13). -/
noncomputable def termVectorField (G : NZDG N K n r m s) [NeZero N]
    (w : TermVec n s) : TermVec n s :=
  packTerm
    (gradient (fun y ↦ G.gK 0 y (termV w)) (termX w))
    (WithLp.toLp 2 (fun p : JointIdx s ↦
      gradient (fun vi ↦ G.gK p.1 (termX w) (updatePlayerVec (termV w) p.1 vi))
        (playerVec (termV w) p.1) p.2))

/-- Inner product of `stageVectorField` with a packed direction vector `(dx, du, dv)`. -/
theorem inner_stageVectorField (G : NZDG N K n r m s) [NeZero N] (k : Fin K)
    (w : StageVec n m s) (dx : StateVec n) (du : JointVec m) (dv : JointVec s) :
    ⟪G.stageVectorField k w, packStage dx du dv⟫_ℝ =
      ⟪gradient (fun y ↦ G.g k 0 y (stageU w) (stageV w)) (stageX w), dx⟫_ℝ +
      ∑ i : Fin N, ⟪gradient (fun ui ↦ G.g k i (stageX w)
        (updatePlayerVec (stageU w) i ui) (stageV w)) (playerVec (stageU w) i),
        playerVec du i⟫_ℝ +
      ∑ i : Fin N, ⟪gradient (fun vi ↦ G.g k i (stageX w) (stageU w)
        (updatePlayerVec (stageV w) i vi)) (playerVec (stageV w) i),
        playerVec dv i⟫_ℝ := by
  rw [stageVectorField, inner_packStage, inner_jointVec_eq_sum_playerVec,
    inner_jointVec_eq_sum_playerVec]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ext j; simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ext j; simp

/-- Inner product of `termVectorField` with a packed direction vector `(dx, dv)`. -/
theorem inner_termVectorField (G : NZDG N K n r m s) [NeZero N]
    (w : TermVec n s) (dx : StateVec n) (dv : JointVec s) :
    ⟪G.termVectorField w, packTerm dx dv⟫_ℝ =
      ⟪gradient (fun y ↦ G.gK 0 y (termV w)) (termX w), dx⟫_ℝ +
      ∑ i : Fin N, ⟪gradient (fun vi ↦ G.gK i (termX w)
        (updatePlayerVec (termV w) i vi)) (playerVec (termV w) i),
        playerVec dv i⟫_ℝ := by
  rw [termVectorField, inner_packTerm, inner_jointVec_eq_sum_playerVec]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ext j; simp

private theorem stage_coord_x_eq_fderiv {G : NZDG N K n r m s} {k : Fin K} {i : Fin N}
    {w : StageVec n m s} (hd : DifferentiableAt ℝ (fun z ↦ G.g k i (stageX z) (stageU z)
      (stageV z)) w) (a : Fin n) :
    gradient (fun y ↦ G.g k i y (stageU w) (stageV w)) (stageX w) a =
      fderiv ℝ (fun z ↦ G.g k i (stageX z) (stageU z) (stageV z)) w
        (EuclideanSpace.single (Sum.inl a) 1) := by
  simpa [single_stageX, packStageXCLM] using
    gradient_comp_coord (hasFDerivAt_packStage_x (stageX w) (stageU w) (stageV w))
      (by rwa [packStage_unpack] : DifferentiableAt ℝ _ (packStage (stageX w) (stageU w)
        (stageV w))) (fun _ ↦ by simp) a

private theorem stage_coord_u_eq_fderiv {G : NZDG N K n r m s} {k : Fin K} {i : Fin N}
    {w : StageVec n m s} (hd : DifferentiableAt ℝ (fun z ↦ G.g k i (stageX z) (stageU z)
      (stageV z)) w) (a : Fin (m i)) :
    gradient (fun ui ↦ G.g k i (stageX w) (updatePlayerVec (stageU w) i ui) (stageV w))
      (playerVec (stageU w) i) a =
      fderiv ℝ (fun z ↦ G.g k i (stageX z) (stageU z) (stageV z)) w
        (EuclideanSpace.single (Sum.inr (Sum.inl ⟨i, a⟩)) 1) := by
  simpa [single_stageU, packStageUCLM, updatePlayerVec_playerVec] using
    gradient_comp_coord ((hasFDerivAt_packStage_u (stageX w)
      (updatePlayerVec (stageU w) i (playerVec (stageU w) i)) (stageV w)).comp _
      (hasFDerivAt_updatePlayerVec (stageU w) i (playerVec (stageU w) i)))
      (by simpa using hd : DifferentiableAt ℝ _ (packStage (stageX w)
        (updatePlayerVec (stageU w) i (playerVec (stageU w) i)) (stageV w))) (fun _ ↦ by simp) a

private theorem stage_coord_v_eq_fderiv {G : NZDG N K n r m s} {k : Fin K} {i : Fin N}
    {w : StageVec n m s} (hd : DifferentiableAt ℝ (fun z ↦ G.g k i (stageX z) (stageU z)
      (stageV z)) w) (a : Fin (s i)) :
    gradient (fun vi ↦ G.g k i (stageX w) (stageU w) (updatePlayerVec (stageV w) i vi))
      (playerVec (stageV w) i) a =
      fderiv ℝ (fun z ↦ G.g k i (stageX z) (stageU z) (stageV z)) w
        (EuclideanSpace.single (Sum.inr (Sum.inr ⟨i, a⟩)) 1) := by
  simpa [single_stageV, packStageVCLM, updatePlayerVec_playerVec] using
    gradient_comp_coord ((hasFDerivAt_packStage_v (stageX w) (stageU w)
      (updatePlayerVec (stageV w) i (playerVec (stageV w) i))).comp _
      (hasFDerivAt_updatePlayerVec (stageV w) i (playerVec (stageV w) i)))
      (by simpa using hd : DifferentiableAt ℝ _ (packStage (stageX w) (stageU w)
        (updatePlayerVec (stageV w) i (playerVec (stageV w) i)))) (fun _ ↦ by simp) a

private theorem term_coord_x_eq_fderiv {G : NZDG N K n r m s} {i : Fin N} {w : TermVec n s}
    (hd : DifferentiableAt ℝ (fun z ↦ G.gK i (termX z) (termV z)) w) (a : Fin n) :
    gradient (fun y ↦ G.gK i y (termV w)) (termX w) a =
      fderiv ℝ (fun z ↦ G.gK i (termX z) (termV z)) w (EuclideanSpace.single (Sum.inl a) 1) := by
  simpa [single_termX, packTermXCLM] using
    gradient_comp_coord (hasFDerivAt_packTerm_x (termX w) (termV w))
      (by rwa [packTerm_unpack] : DifferentiableAt ℝ _ (packTerm (termX w) (termV w)))
      (fun _ ↦ by simp) a

private theorem term_coord_v_eq_fderiv {G : NZDG N K n r m s} {i : Fin N} {w : TermVec n s}
    (hd : DifferentiableAt ℝ (fun z ↦ G.gK i (termX z) (termV z)) w) (a : Fin (s i)) :
    gradient (fun vi ↦ G.gK i (termX w) (updatePlayerVec (termV w) i vi))
      (playerVec (termV w) i) a =
      fderiv ℝ (fun z ↦ G.gK i (termX z) (termV z)) w
        (EuclideanSpace.single (Sum.inr ⟨i, a⟩) 1) := by
  simpa [single_termV, packTermVCLM, updatePlayerVec_playerVec] using
    gradient_comp_coord ((hasFDerivAt_packTerm_v (termX w)
      (updatePlayerVec (termV w) i (playerVec (termV w) i))).comp _
      (hasFDerivAt_updatePlayerVec (termV w) i (playerVec (termV w) i)))
      (by simpa using hd : DifferentiableAt ℝ _ (packTerm (termX w)
        (updatePlayerVec (termV w) i (playerVec (termV w) i)))) (fun _ ↦ by simp) a

private theorem contDiff_stage_g {G : NZDG N K n r m s}
    (gu : Fin K → Fin N → StateVec n → JointVec m → ℝ)
    (gv : Fin K → Fin N → StateVec n → JointVec s → ℝ)
    (hsep : ∀ k i x u v, G.g k i x u v = gu k i x u + gv k i x v)
    (hgu : ∀ k i, ContDiff ℝ 2 (fun p : StateVec n × JointVec m ↦ gu k i p.1 p.2))
    (hgv : ∀ k i, ContDiff ℝ 2 (fun p : StateVec n × JointVec s ↦ gv k i p.1 p.2))
    (k : Fin K) (i : Fin N) :
    ContDiff ℝ 2 (fun w : StageVec n m s ↦ G.g k i (stageX w) (stageU w) (stageV w)) := by
  rw [show (fun w : StageVec n m s ↦ G.g k i (stageX w) (stageU w) (stageV w)) =
      fun w ↦ gu k i ((packStageCLE n m s).symm w).1.1 ((packStageCLE n m s).symm w).1.2 +
        gv k i ((packStageCLE n m s).symm w).1.1 ((packStageCLE n m s).symm w).2 from
    funext fun w ↦ hsep k i (stageX w) (stageU w) (stageV w)]
  have hinv : ContDiff ℝ 2 (packStageCLE n m s).symm := (packStageCLE n m s).symm.contDiff
  exact ((hgu k i).comp (contDiff_fst.comp hinv)).add
    ((hgv k i).comp ((contDiff_fst.comp (contDiff_fst.comp hinv)).prodMk (contDiff_snd.comp hinv)))

/-- `stageVectorField` is `C^1` everywhere on `ℝ^{n+m+s}` (Theorem 3.13). -/
theorem theorem_3_13_stageVectorField_contDiff {G : NZDG N K n r m s} [NeZero N]
    (gu : Fin K → Fin N → StateVec n → JointVec m → ℝ)
    (gv : Fin K → Fin N → StateVec n → JointVec s → ℝ)
    (hsep : ∀ k i x u v, G.g k i x u v = gu k i x u + gv k i x v)
    (hgu : ∀ k i, ContDiff ℝ 2 (fun p : StateVec n × JointVec m ↦ gu k i p.1 p.2))
    (hgv : ∀ k i, ContDiff ℝ 2 (fun p : StateVec n × JointVec s ↦ gv k i p.1 p.2))
    (k : Fin K) : ContDiff ℝ 1 (G.stageVectorField k) := by
  have hg_cd := contDiff_stage_g gu gv hsep hgu hgv k
  have heval : ∀ i d, ContDiff ℝ 1 (fun w : StageVec n m s ↦
      fderiv ℝ (fun z ↦ G.g k i (stageX z) (stageU z) (stageV z)) w d) := fun i d ↦
    (ContinuousLinearMap.apply ℝ ℝ d).contDiff.comp
      ((contDiff_succ_iff_fderiv (n := 1)).1 (hg_cd i)).2.2
  refine (WithLp.linearEquiv 2 ℝ (StageIdx n m s → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.2 fun idx ↦ ?_)
  rcases idx with a | ⟨i, a⟩ | ⟨i, a⟩
  · convert heval 0 (EuclideanSpace.single (Sum.inl a) 1) using 1
    funext w; exact stage_coord_x_eq_fderiv ((hg_cd 0).differentiable (by decide) w) a
  · convert heval i (EuclideanSpace.single (Sum.inr (Sum.inl ⟨i, a⟩)) 1) using 1
    funext w; exact stage_coord_u_eq_fderiv ((hg_cd i).differentiable (by decide) w) a
  · convert heval i (EuclideanSpace.single (Sum.inr (Sum.inr ⟨i, a⟩)) 1) using 1
    funext w; exact stage_coord_v_eq_fderiv ((hg_cd i).differentiable (by decide) w) a

/-- `termVectorField` is `C^1` everywhere on `ℝ^{n+s}` (Theorem 3.13). -/
theorem theorem_3_13_termVectorField_contDiff {G : NZDG N K n r m s} [NeZero N]
    (hgK : ∀ i, ContDiff ℝ 2 (fun p : StateVec n × JointVec s ↦ G.gK i p.1 p.2)) :
    ContDiff ℝ 1 G.termVectorField := by
  have hg_cd : ∀ i, ContDiff ℝ 2 (fun w : TermVec n s ↦ G.gK i (termX w) (termV w)) :=
    fun i ↦ (hgK i).comp (packTermCLE n s).symm.contDiff
  have heval : ∀ i d, ContDiff ℝ 1 (fun w : TermVec n s ↦
      fderiv ℝ (fun z ↦ G.gK i (termX z) (termV z)) w d) := fun i d ↦
    (ContinuousLinearMap.apply ℝ ℝ d).contDiff.comp
      ((contDiff_succ_iff_fderiv (n := 1)).1 (hg_cd i)).2.2
  refine (WithLp.linearEquiv 2 ℝ (TermIdx n s → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.2 fun idx ↦ ?_)
  rcases idx with a | ⟨i, a⟩
  · convert heval 0 (EuclideanSpace.single (Sum.inl a) 1) using 1
    funext w; exact term_coord_x_eq_fderiv ((hg_cd 0).differentiable (by decide) w) a
  · convert heval i (EuclideanSpace.single (Sum.inr ⟨i, a⟩) 1) using 1
    funext w; exact term_coord_v_eq_fderiv ((hg_cd i).differentiable (by decide) w) a

/-- Symmetry of the Jacobian of `stageVectorField` everywhere on `ℝ^{n+m+s}` (Theorem 3.13). -/
theorem theorem_3_13_stageVectorField_symm {G : NZDG N K n r m s} [NeZero N]
    (gu : Fin K → Fin N → StateVec n → JointVec m → ℝ)
    (gv : Fin K → Fin N → StateVec n → JointVec s → ℝ)
    (hsep : ∀ k i x u v, G.g k i x u v = gu k i x u + gv k i x v)
    (hgu : ∀ k i, ContDiff ℝ 2 (fun p : StateVec n × JointVec m ↦ gu k i p.1 p.2))
    (hgv : ∀ k i, ContDiff ℝ 2 (fun p : StateVec n × JointVec s ↦ gv k i p.1 p.2))
    (hsym : G.SatisfiesPotentialSymmetry) (k : Fin K) :
    IsSymmetricJacobianOn (G.stageVectorField k) Set.univ := by
  have hg_cd := contDiff_stage_g gu gv hsep hgu hgv k
  have hF_diff : ∀ w, DifferentiableAt ℝ (G.stageVectorField k) w :=
    (theorem_3_13_stageVectorField_contDiff gu gv hsep hgu hgv k).differentiable (by decide)
  have hproj : ∀ (w : StageVec n m s) (idx : StageIdx n m s),
      HasFDerivAt (fun z ↦ G.stageVectorField k z idx)
        ((EuclideanSpace.proj (𝕜 := ℝ) idx).comp (fderiv ℝ (G.stageVectorField k) w)) w :=
    fun w idx ↦ (EuclideanSpace.proj (𝕜 := ℝ) idx).hasFDerivAt.comp w (hF_diff w).hasFDerivAt
  have hcx : ∀ i a, (fun z ↦ G.stageVectorField k z (Sum.inl a)) =
      fun z ↦ fderiv ℝ (fun y ↦ G.g k i (stageX y) (stageU y) (stageV y)) z
        (EuclideanSpace.single (Sum.inl a) 1) := fun i a ↦ funext fun z ↦ by
    change gradient (fun y ↦ G.g k 0 y (stageU z) (stageV z)) (stageX z) a = _
    rw [hsym.grad_x_eq k 0 i]
    exact stage_coord_x_eq_fderiv ((hg_cd i).differentiable (by decide) z) a
  have hcu : ∀ i a, (fun z ↦ G.stageVectorField k z (Sum.inr (Sum.inl ⟨i, a⟩))) =
      fun z ↦ fderiv ℝ (fun y ↦ G.g k i (stageX y) (stageU y) (stageV y)) z
        (EuclideanSpace.single (Sum.inr (Sum.inl ⟨i, a⟩)) 1) := fun i a ↦ funext fun z ↦
    stage_coord_u_eq_fderiv ((hg_cd i).differentiable (by decide) z) a
  have hcv : ∀ i a, (fun z ↦ G.stageVectorField k z (Sum.inr (Sum.inr ⟨i, a⟩))) =
      fun z ↦ fderiv ℝ (fun y ↦ G.g k i (stageX y) (stageU y) (stageV y)) z
        (EuclideanSpace.single (Sum.inr (Sum.inr ⟨i, a⟩)) 1) := fun i a ↦ funext fun z ↦
    stage_coord_v_eq_fderiv ((hg_cd i).differentiable (by decide) z) a
  have huv_zero : ∀ w i a j b,
      fderiv ℝ (fun z ↦ G.stageVectorField k z (Sum.inr (Sum.inl ⟨i, a⟩))) w
        (EuclideanSpace.single (Sum.inr (Sum.inr ⟨j, b⟩)) 1) = 0 := fun w i a j b ↦ by
    have h1 := (hproj w (Sum.inr (Sum.inl ⟨i, a⟩))).differentiableAt.hasFDerivAt
    rw [← packStage_unpack w] at h1
    have hcomp := (h1.comp (stageV w)
      (hasFDerivAt_packStage_v (stageX w) (stageU w) (stageV w))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v' ↦ by
        change gradient (fun ui ↦ gu k i (stageX w) (updatePlayerVec (stageU w) i ui))
          (playerVec (stageU w) i) a =
          gradient (fun ui ↦ G.g k i (stageX w) (updatePlayerVec (stageU w) i ui) v')
          (playerVec (stageU w) i) a
        simp_rw [hsep, gradient_add_const_eq])
    simpa [single_stageV, packStage_unpack, packStageVCLM] using
      congrArg (fun L ↦ L (embedPlayerCLM j (EuclideanSpace.single b 1)))
        (hcomp.unique (hasFDerivAt_const _ (stageV w)))
  have hvu_zero : ∀ w i a j b,
      fderiv ℝ (fun z ↦ G.stageVectorField k z (Sum.inr (Sum.inr ⟨i, a⟩))) w
        (EuclideanSpace.single (Sum.inr (Sum.inl ⟨j, b⟩)) 1) = 0 := fun w i a j b ↦ by
    have h1 := (hproj w (Sum.inr (Sum.inr ⟨i, a⟩))).differentiableAt.hasFDerivAt
    rw [← packStage_unpack w] at h1
    have hcomp := (h1.comp (stageU w)
      (hasFDerivAt_packStage_u (stageX w) (stageU w) (stageV w))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u' ↦ by
        change gradient (fun vi ↦ gv k i (stageX w) (updatePlayerVec (stageV w) i vi))
          (playerVec (stageV w) i) a =
          gradient (fun vi ↦ G.g k i (stageX w) u' (updatePlayerVec (stageV w) i vi))
          (playerVec (stageV w) i) a
        simp_rw [hsep, gradient_const_add_eq])
    simpa [single_stageU, packStage_unpack, packStageUCLM] using
      congrArg (fun L ↦ L (embedPlayerCLM j (EuclideanSpace.single b 1)))
        (hcomp.unique (hasFDerivAt_const _ (stageU w)))
  have heval_uu : ∀ w i a j b,
      fderiv ℝ (fun z ↦ G.stageVectorField k z (Sum.inr (Sum.inl ⟨i, a⟩))) w
        (EuclideanSpace.single (Sum.inr (Sum.inl ⟨j, b⟩)) 1) =
      ⟪fderiv ℝ (fun u' ↦ gradient (fun ui ↦ G.g k i (stageX w)
          (updatePlayerVec u' i ui) (stageV w)) (playerVec u' i))
        (stageU w) (embedPlayerCLM j (EuclideanSpace.single b 1)),
        EuclideanSpace.single a 1⟫_ℝ := fun w i a j b ↦ by
    have hF' : HasFDerivAt (G.stageVectorField k) (fderiv ℝ (G.stageVectorField k) w)
        (packStage (stageX w) (stageU w) (stageV w)) := by
      rw [packStage_unpack]; exact (hF_diff w).hasFDerivAt
    have h1' := (((projStageU i).hasFDerivAt.comp _ hF').comp (stageU w)
      (hasFDerivAt_packStage_u (stageX w) (stageU w) (stageV w))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u' ↦ by
        change gradient (fun ui ↦ G.g k i (stageX w) (updatePlayerVec u' i ui) (stageV w))
            (playerVec u' i) =
          projStageU i (G.stageVectorField k (packStage (stageX w) u' (stageV w)))
        ext l; simp [projStageU, stageVectorField])
    rw [(hproj w _).fderiv, h1'.fderiv, single_stageU, real_inner_comm,
      EuclideanSpace.inner_single_left]; simp [projStageU, stageU, packStageUCLM]
  have heval_vv : ∀ w i a j b,
      fderiv ℝ (fun z ↦ G.stageVectorField k z (Sum.inr (Sum.inr ⟨i, a⟩))) w
        (EuclideanSpace.single (Sum.inr (Sum.inr ⟨j, b⟩)) 1) =
      ⟪fderiv ℝ (fun v' ↦ gradient (fun vi ↦ G.g k i (stageX w) (stageU w)
          (updatePlayerVec v' i vi)) (playerVec v' i))
        (stageV w) (embedPlayerCLM j (EuclideanSpace.single b 1)),
        EuclideanSpace.single a 1⟫_ℝ := fun w i a j b ↦ by
    have hF' : HasFDerivAt (G.stageVectorField k) (fderiv ℝ (G.stageVectorField k) w)
        (packStage (stageX w) (stageU w) (stageV w)) := by
      rw [packStage_unpack]; exact (hF_diff w).hasFDerivAt
    have h1' := (((projStageV i).hasFDerivAt.comp _ hF').comp (stageV w)
      (hasFDerivAt_packStage_v (stageX w) (stageU w) (stageV w))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v' ↦ by
        change gradient (fun vi ↦ G.g k i (stageX w) (stageU w) (updatePlayerVec v' i vi))
            (playerVec v' i) =
          projStageV i (G.stageVectorField k (packStage (stageX w) (stageU w) v'))
        ext l; simp [projStageV, stageVectorField])
    rw [(hproj w _).fderiv, h1'.fderiv, single_stageV, real_inner_comm,
      EuclideanSpace.inner_single_left]; simp [projStageV, stageV, packStageVCLM]
  intro w _ idx₁ idx₂
  rcases idx₁ with a | ⟨i, a⟩ | ⟨i, a⟩ <;> rcases idx₂ with b | ⟨j, b⟩ | ⟨j, b⟩
  · rw [hcx 0 a, hcx 0 b]; exact fderiv_fderiv_symm_of_contDiff2 (hg_cd 0) w _ _
  · rw [hcx j a, hcu j b]; exact fderiv_fderiv_symm_of_contDiff2 (hg_cd j) w _ _
  · rw [hcx j a, hcv j b]; exact fderiv_fderiv_symm_of_contDiff2 (hg_cd j) w _ _
  · rw [hcu i a, hcx i b]; exact fderiv_fderiv_symm_of_contDiff2 (hg_cd i) w _ _
  · rw [heval_uu w i a j b, heval_uu w j b i a]
    exact hsym.symm_uu k i j (stageX w) (stageU w) (stageV w) _ _
  · rw [huv_zero, hvu_zero]
  · rw [hcv i a, hcx i b]; exact fderiv_fderiv_symm_of_contDiff2 (hg_cd i) w _ _
  · rw [hvu_zero, huv_zero]
  · rw [heval_vv w i a j b, heval_vv w j b i a]
    exact hsym.symm_vv k i j (stageX w) (stageU w) (stageV w) _ _

/-- Symmetry of the Jacobian of `termVectorField` everywhere on `ℝ^{n+s}` (Theorem 3.13). -/
theorem theorem_3_13_termVectorField_symm {G : NZDG N K n r m s} [NeZero N]
    (hgK : ∀ i, ContDiff ℝ 2 (fun p : StateVec n × JointVec s ↦ G.gK i p.1 p.2))
    (hsym : G.SatisfiesPotentialSymmetry) :
    IsSymmetricJacobianOn G.termVectorField Set.univ := by
  have hg_cd : ∀ i, ContDiff ℝ 2 (fun w : TermVec n s ↦ G.gK i (termX w) (termV w)) :=
    fun i ↦ (hgK i).comp (packTermCLE n s).symm.contDiff
  have hF_diff : ∀ w, DifferentiableAt ℝ G.termVectorField w :=
    (theorem_3_13_termVectorField_contDiff hgK).differentiable (by decide)
  have hcx : ∀ i a, (fun z ↦ G.termVectorField z (Sum.inl a)) =
      fun z ↦ fderiv ℝ (fun y ↦ G.gK i (termX y) (termV y)) z
        (EuclideanSpace.single (Sum.inl a) 1) := fun i a ↦ funext fun z ↦ by
    change gradient (fun y ↦ G.gK 0 y (termV z)) (termX z) a = _
    rw [hsym.grad_xK_eq 0 i]
    exact term_coord_x_eq_fderiv ((hg_cd i).differentiable (by decide) z) a
  have hcv : ∀ i a, (fun z ↦ G.termVectorField z (Sum.inr ⟨i, a⟩)) =
      fun z ↦ fderiv ℝ (fun y ↦ G.gK i (termX y) (termV y)) z
        (EuclideanSpace.single (Sum.inr ⟨i, a⟩) 1) := fun i a ↦ funext fun z ↦
    term_coord_v_eq_fderiv ((hg_cd i).differentiable (by decide) z) a
  have heval_vv : ∀ w i a j b,
      fderiv ℝ (fun z ↦ G.termVectorField z (Sum.inr ⟨i, a⟩)) w
        (EuclideanSpace.single (Sum.inr ⟨j, b⟩) 1) =
      ⟪fderiv ℝ (fun v' ↦ gradient (fun vi ↦ G.gK i (termX w)
          (updatePlayerVec v' i vi)) (playerVec v' i))
        (termV w) (embedPlayerCLM j (EuclideanSpace.single b 1)),
        EuclideanSpace.single a 1⟫_ℝ := fun w i a j b ↦ by
    have hF' : HasFDerivAt G.termVectorField (fderiv ℝ G.termVectorField w)
        (packTerm (termX w) (termV w)) := by
      rw [packTerm_unpack]; exact (hF_diff w).hasFDerivAt
    have h1' := (((projTermV i).hasFDerivAt.comp _ hF').comp (termV w)
      (hasFDerivAt_packTerm_v (termX w) (termV w))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v' ↦ by
        change gradient (fun vi ↦ G.gK i (termX w) (updatePlayerVec v' i vi)) (playerVec v' i) =
          projTermV i (G.termVectorField (packTerm (termX w) v'))
        ext l; simp [projTermV, termVectorField])
    have h2 : HasFDerivAt (fun z ↦ G.termVectorField z (Sum.inr ⟨i, a⟩))
        ((EuclideanSpace.proj (𝕜 := ℝ) ((Sum.inr ⟨i, a⟩) : TermIdx n s)).comp
          (fderiv ℝ G.termVectorField w)) w :=
      (EuclideanSpace.proj (𝕜 := ℝ)
        ((Sum.inr ⟨i, a⟩) : TermIdx n s)).hasFDerivAt.comp w (hF_diff w).hasFDerivAt
    rw [h2.fderiv, h1'.fderiv, single_termV, real_inner_comm, EuclideanSpace.inner_single_left]
    simp [projTermV, termV, packTermVCLM]
  intro w _ idx₁ idx₂
  rcases idx₁ with a | ⟨i, a⟩ <;> rcases idx₂ with b | ⟨j, b⟩
  · rw [hcx 0 a, hcx 0 b]; exact fderiv_fderiv_symm_of_contDiff2 (hg_cd 0) w _ _
  · rw [hcx j a, hcv j b]; exact fderiv_fderiv_symm_of_contDiff2 (hg_cd j) w _ _
  · rw [hcv i a, hcx i b]; exact fderiv_fderiv_symm_of_contDiff2 (hg_cd i) w _ _
  · rw [heval_vv w i a j b, heval_vv w j b i a]
    exact hsym.symm_vvK i j (termX w) (termV w) _ _

/-- Raw stage potential function via straight-line integration of `stageVectorField` (eq. (26a)). -/
noncomputable def constructedStagePotential (G : NZDG N K n r m s) [NeZero N] (k : Fin K)
    (w0 : StageVec n m s) (c : ℝ) (x : StateVec n) (u : JointVec m) (v : JointVec s) : ℝ :=
  lineIntegralPotential (G.stageVectorField k) w0 c (packStage x u v)

/-- Evaluation formula for `constructedStagePotential`. -/
@[simp] theorem constructedStagePotential_apply (G : NZDG N K n r m s) [NeZero N] (k : Fin K)
    (w0 : StageVec n m s) (c : ℝ) (x : StateVec n) (u : JointVec m) (v : JointVec s) :
    G.constructedStagePotential k w0 c x u v =
      lineIntegralPotential (G.stageVectorField k) w0 c (packStage x u v) := by rfl

/-- Raw terminal potential function via straight-line integration of `termVectorField`
(eq. (26b)). -/
noncomputable def constructedTermPotential (G : NZDG N K n r m s) [NeZero N]
    (w0K : TermVec n s) (cK : ℝ) (x : StateVec n) (v : JointVec s) : ℝ :=
  lineIntegralPotential G.termVectorField w0K cK (packTerm x v)

/-- Evaluation formula for `constructedTermPotential`. -/
@[simp] theorem constructedTermPotential_apply (G : NZDG N K n r m s) [NeZero N]
    (w0K : TermVec n s) (cK : ℝ) (x : StateVec n) (v : JointVec s) :
    G.constructedTermPotential w0K cK x v =
      lineIntegralPotential G.termVectorField w0K cK (packTerm x v) := by rfl

private theorem contDiff2_lineIntegralPotential {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hF_cd : ContDiff ℝ 1 F)
    (hF_sym : IsSymmetricJacobianOn F Set.univ) (a : EuclideanSpace ℝ ι) (c : ℝ) :
    ContDiff ℝ 2 (lineIntegralPotential F a c) := by
  have hgrad := hasGradientAt_lineIntegralPotential isOpen_univ convex_univ
    hF_cd.contDiffOn hF_sym (Set.mem_univ a) c
  refine (contDiff_succ_iff_fderiv (n := 1)).2
    ⟨fun w ↦ (hasGradientAt_iff_hasFDerivAt.1 (hgrad w (Set.mem_univ w))).differentiableAt,
     by simp, ?_⟩
  rw [show fderiv ℝ (lineIntegralPotential F a c) =
      fun w ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (F w) from
    funext fun w ↦ (hasGradientAt_iff_hasFDerivAt.1 (hgrad w (Set.mem_univ w))).fderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).contDiff.comp hF_cd

/-- Constructed `PotentialCosts` for `G` from arbitrary basepoints `(w0, w0K)` and constants
`(c, cK)` under separability, `C^2` regularity, and `SatisfiesPotentialSymmetry`
(Theorem 3.13, eqs. (26a)–(26b)). -/
noncomputable def constructedPotentialCosts (G : NZDG N K n r m s) [NeZero N]
    (gu : Fin K → Fin N → StateVec n → JointVec m → ℝ)
    (gv : Fin K → Fin N → StateVec n → JointVec s → ℝ)
    (hsep : ∀ k i x u v, G.g k i x u v = gu k i x u + gv k i x v)
    (hgu : ∀ k i, ContDiff ℝ 2 (fun p : StateVec n × JointVec m ↦ gu k i p.1 p.2))
    (hgv : ∀ k i, ContDiff ℝ 2 (fun p : StateVec n × JointVec s ↦ gv k i p.1 p.2))
    (hgK : ∀ i, ContDiff ℝ 2 (fun p : StateVec n × JointVec s ↦ G.gK i p.1 p.2))
    (hsym : G.SatisfiesPotentialSymmetry)
    (w0 : Fin K → StageVec n m s) (w0K : TermVec n s) (c : Fin K → ℝ) (cK : ℝ) :
    PotentialCosts K n m s where
  P k x u v := G.constructedStagePotential k (w0 k) (c k) x u v
  PK x v := G.constructedTermPotential w0K cK x v
  contDiff_P k := (contDiff2_lineIntegralPotential
    (theorem_3_13_stageVectorField_contDiff gu gv hsep hgu hgv k)
    (theorem_3_13_stageVectorField_symm gu gv hsep hgu hgv hsym k)
    (w0 k) (c k)).comp (packStageCLE n m s).contDiff
  contDiff_PK := (contDiff2_lineIntegralPotential (theorem_3_13_termVectorField_contDiff hgK)
    (theorem_3_13_termVectorField_symm hgK hsym) w0K cK).comp (packTermCLE n s).contDiff

/-- Theorem 3.13 (`thm:construction`): under separability, `C^2` regularity, and the symmetry
conditions `SatisfiesPotentialSymmetry` (eqs. (25a)–(25c)), the constructed potential costs `P`
satisfy `Assumption35`, the path-integral formulas (26a)–(26b) along any `C^1` curve from the
basepoints, and verify that `G` is an OLPDG with potential costs `P`. -/
theorem theorem_3_13_construction {G : NZDG N K n r m s} [NeZero N]
    (gu : Fin K → Fin N → StateVec n → JointVec m → ℝ)
    (gv : Fin K → Fin N → StateVec n → JointVec s → ℝ)
    (hsep : ∀ k i x u v, G.g k i x u v = gu k i x u + gv k i x v)
    (hgu : ∀ k i, ContDiff ℝ 2 (fun p : StateVec n × JointVec m ↦ gu k i p.1 p.2))
    (hgv : ∀ k i, ContDiff ℝ 2 (fun p : StateVec n × JointVec s ↦ gv k i p.1 p.2))
    (hgK : ∀ i, ContDiff ℝ 2 (fun p : StateVec n × JointVec s ↦ G.gK i p.1 p.2))
    (hsym : G.SatisfiesPotentialSymmetry)
    (w0 : Fin K → StageVec n m s) (w0K : TermVec n s) (c : Fin K → ℝ) (cK : ℝ) :
    let P := G.constructedPotentialCosts gu gv hsep hgu hgv hgK hsym w0 w0K c cK
    G.Assumption35 P ∧ G.IsOLPDGWith P ∧ G.IsOLPDG ∧
    (∀ (k : Fin K) (x : StateVec n) (u : JointVec m) (v : JointVec s) (α : ℝ → StageVec n m s),
      (∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt α (deriv α z) z) →
      ContinuousOn (deriv α) (Set.Icc (0 : ℝ) 1) → α 0 = w0 k → α 1 = packStage x u v →
      P.P k x u v = c k + ∫ z in (0 : ℝ)..1, ⟪G.stageVectorField k (α z), deriv α z⟫_ℝ) ∧
    (∀ (x : StateVec n) (v : JointVec s) (αK : ℝ → TermVec n s),
      (∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt αK (deriv αK z) z) →
      ContinuousOn (deriv αK) (Set.Icc (0 : ℝ) 1) → αK 0 = w0K → αK 1 = packTerm x v →
      P.PK x v = cK + ∫ z in (0 : ℝ)..1, ⟪G.termVectorField (αK z), deriv αK z⟫_ℝ) := by
  intro P
  have hFk_cd := theorem_3_13_stageVectorField_contDiff gu gv hsep hgu hgv
  have hFk_sym := theorem_3_13_stageVectorField_symm gu gv hsep hgu hgv hsym
  have hFK_cd := theorem_3_13_termVectorField_contDiff hgK
  have hFK_sym := theorem_3_13_termVectorField_symm hgK hsym
  have hgrad_k : ∀ k w, HasGradientAt (lineIntegralPotential (G.stageVectorField k) (w0 k) (c k))
      (G.stageVectorField k w) w := fun k w ↦ hasGradientAt_lineIntegralPotential isOpen_univ
    convex_univ (hFk_cd k).contDiffOn (hFk_sym k) (Set.mem_univ _) (c k) w (Set.mem_univ _)
  have hgrad_K : ∀ w, HasGradientAt (lineIntegralPotential G.termVectorField w0K cK)
      (G.termVectorField w) w := fun w ↦ hasGradientAt_lineIntegralPotential isOpen_univ
    convex_univ hFK_cd.contDiffOn hFK_sym (Set.mem_univ _) cK w (Set.mem_univ _)
  have h34 : G.Assumption35 P := ⟨
    fun k i x u v ↦ gradient_comp_of_hasGradientAt
      ((hasFDerivAt_packStage_u x (updatePlayerVec u i (playerVec u i)) v).comp _
        (hasFDerivAt_updatePlayerVec u i (playerVec u i)))
      (hgrad_k k _) (fun _ ↦ rfl) (fun a ↦ by
        change ⟪G.stageVectorField k (packStage x (updatePlayerVec u i (playerVec u i)) v),
          packStage 0 (embedPlayerCLM i a) 0⟫_ℝ = _
        rw [updatePlayerVec_playerVec, inner_stageVectorField, stageX_packStage, stageU_packStage,
          stageV_packStage, sum_inner_embedPlayerCLM]; simp [playerVec_zero]),
    fun k i x u v ↦ gradient_comp_of_hasGradientAt
      ((hasFDerivAt_packStage_v x u (updatePlayerVec v i (playerVec v i))).comp _
        (hasFDerivAt_updatePlayerVec v i (playerVec v i)))
      (hgrad_k k _) (fun _ ↦ rfl) (fun a ↦ by
        change ⟪G.stageVectorField k (packStage x u (updatePlayerVec v i (playerVec v i))),
          packStage 0 0 (embedPlayerCLM i a)⟫_ℝ = _
        rw [updatePlayerVec_playerVec, inner_stageVectorField, stageX_packStage, stageU_packStage,
          stageV_packStage, sum_inner_embedPlayerCLM]; simp [playerVec_zero]),
    fun k i x u v ↦ gradient_comp_of_hasGradientAt (hasFDerivAt_packStage_x x u v)
      (hgrad_k k (packStage x u v)) (fun _ ↦ rfl) (fun dx ↦ by
        change ⟪G.stageVectorField k (packStage x u v), packStage dx 0 0⟫_ℝ = _
        rw [inner_stageVectorField]; simp [playerVec_zero, hsym.grad_x_eq k 0 i]),
    fun i x v ↦ gradient_comp_of_hasGradientAt (hasFDerivAt_packTerm_x x v)
      (hgrad_K (packTerm x v)) (fun _ ↦ rfl) (fun dx ↦ by
        change ⟪G.termVectorField (packTerm x v), packTerm dx 0⟫_ℝ = _
        rw [inner_termVectorField]; simp [playerVec_zero, hsym.grad_xK_eq 0 i]),
    fun i x v ↦ gradient_comp_of_hasGradientAt
      ((hasFDerivAt_packTerm_v x (updatePlayerVec v i (playerVec v i))).comp _
        (hasFDerivAt_updatePlayerVec v i (playerVec v i)))
      (hgrad_K _) (fun _ ↦ rfl) (fun a ↦ by
        change ⟪G.termVectorField (packTerm x (updatePlayerVec v i (playerVec v i))),
          packTerm 0 (embedPlayerCLM i a)⟫_ℝ = _
        rw [updatePlayerVec_playerVec, inner_termVectorField, termX_packTerm, termV_packTerm,
          sum_inner_embedPlayerCLM]; simp)⟩
  have hg_diff : ∀ (k : Fin K) (i : Fin N),
      Differentiable ℝ (fun p : (StateVec n × JointVec m) × JointVec s ↦
        G.g k i p.1.1 p.1.2 p.2) := fun k i ↦ by
    rw [show (fun p : (StateVec n × JointVec m) × JointVec s ↦ G.g k i p.1.1 p.1.2 p.2) =
        fun p ↦ gu k i p.1.1 p.1.2 + gv k i p.1.1 p.2 from funext fun p ↦ hsep k i _ _ _]
    exact (((hgu k i).comp contDiff_fst).add
      ((hgv k i).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))).differentiable
        (by decide)
  have holpdg := theorem_3_8_verification_of_differentiable hg_diff
    (fun i ↦ (hgK i).differentiable (by decide)) h34
  refine ⟨h34, holpdg, (isOLPDG_iff G).2 ⟨P, holpdg⟩, ?_, ?_⟩
  · intro k x u v α hα_d hα_dc hα0 hα1
    have hpath := lemma_3_11_path_integral (hFk_cd k).continuous.continuousOn
      (fun w _ ↦ hgrad_k k w) (fun _ _ ↦ Set.mem_univ _) hα_d hα_dc hα0 hα1
    have hbase : lineIntegralPotential (G.stageVectorField k) (w0 k) (c k) (w0 k) = c k := by simp
    change lineIntegralPotential (G.stageVectorField k) (w0 k) (c k) (packStage x u v) = _; linarith
  · intro x v αK hα_d hα_dc hα0 hα1
    have hpath := lemma_3_11_path_integral hFK_cd.continuous.continuousOn
      (fun w _ ↦ hgrad_K w) (fun _ _ ↦ Set.mem_univ _) hα_d hα_dc hα0 hα1
    have hbase : lineIntegralPotential G.termVectorField w0K cK w0K = cK := by simp
    change lineIntegralPotential G.termVectorField w0K cK (packTerm x v) = _; linarith

/-- Shift a `PotentialCosts` family by stage constants `c : Fin K → ℝ` and terminal constant
`cK : ℝ` (Remark 3.14). -/
def shiftPotentialCosts (P : PotentialCosts K n m s) (c : Fin K → ℝ) (cK : ℝ) :
    PotentialCosts K n m s where
  P k x u v := P.P k x u v + c k; PK x v := P.PK x v + cK
  contDiff_P k := (P.contDiff_P k).add contDiff_const
  contDiff_PK := P.contDiff_PK.add contDiff_const

/-- Remark 3.14: shifting potential costs by constants shifts `potentialObj` by `cK + ∑ k, c k`
and preserves `IsOCPOptimal`. -/
theorem remark_3_14_const_shift (G : NZDG N K n r m s) (P : PotentialCosts K n m s)
    (c : Fin K → ℝ) (cK : ℝ) :
    (∀ u v, G.potentialObj (shiftPotentialCosts P c cK) u v =
      G.potentialObj P u v + (cK + ∑ k : Fin K, c k)) ∧
    (∀ uStar vStar, G.IsOCPOptimal (shiftPotentialCosts P c cK) uStar vStar ↔
      G.IsOCPOptimal P uStar vStar) := by
  have hobj : ∀ u v, G.potentialObj (shiftPotentialCosts P c cK) u v =
      G.potentialObj P u v + (cK + ∑ k : Fin K, c k) := fun u v ↦ by
    simp only [potentialObj_apply, shiftPotentialCosts, Finset.sum_add_distrib]; ring
  refine ⟨hobj, fun uStar vStar ↦ ?_⟩; simp only [isOCPOptimal_iff, hobj]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun u v h ↦ by linarith [h2 u v h]⟩,
         fun ⟨h1, h2⟩ ↦ ⟨h1, fun u v h ↦ by linarith [h2 u v h]⟩⟩

end NZDG
end PotentialConstruction
end Papers.arxiv_2011_01674
