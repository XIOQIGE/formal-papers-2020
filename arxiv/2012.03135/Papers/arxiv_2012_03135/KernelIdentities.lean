module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masatoshi Noumi, Ayako Sano, "An infinite
   family of higher-order difference operators that commute with Ruijsenaars operators of type
   A", arXiv:2012.03135, https://arxiv.org/abs/2012.03135, DOI:
   https://doi.org/10.1007/s11005-021-01435-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03135.WronskiRecurrence
public import PaperLib.Analysis.RuijsenaarsMacdonald.EllipticKernel
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Meromorphic.Complex

/-!
# Kernel Identities for Ruijsenaars and Higher-Order Difference Operators

This module formalizes the Cauchy-type and dual Cauchy-type kernel identities for the Ruijsenaars
operators $D_r^x$ and the higher-order Noumi--Sano difference operators $H_r^x$ (`arXiv:2012.03135`,
Section 1 and Section 4):

* **Meromorphic gamma shift interface and Cauchy kernel (`IsMeromorphicHirotaGamma`,
  `cauchyKernel`)**: models a nonzero normal-form meromorphic function $G : \mathbb{C} \to
  \mathbb{C}$ satisfying $G(z + \delta) = [z]\,G(z)$ away from poles, proves propagation of
  analyticity and $G(z + m\delta) = [z]_m\,G(z)$, and defines $\Phi(x; y)$.
* **Cauchy kernel intertwining `(DD)` and `(HH)`**: proves `kajiharaNoumi_cauchy_sum_eq`,
  `ruijsenaarsOp_cauchyKernel_eq`, and `higherRuijsenaarsOp_cauchyKernel_eq`.
* **Dual Cauchy kernel and balanced `(HD)` identity (`dualCauchyKernel`,
  `higherRuijsenaarsOp_dualCauchyKernel_eq`)**: proves `kajiharaNoumi_neg_delta_eq`,
  `kajiharaNoumi_dualCauchy_ratio_eq`, and $H_r^{(x; \delta, \kappa)} \Psi(x; y) =
  (-1)^r D_r^{(y; \kappa, \delta)} \Psi(x; y)$ under $m\kappa + n\delta = 0$ on the entire regular
  shift loci via continuous extension from the dense generic locus.
* **Concrete witnesses**: instantiates `(DD)` and `(HH)` on `Complex.Gamma` for $n = 2$ and all
  $r \in \mathbb{N}$, and `(HD)` on `UpperHalfPlane.I.jacobiOddTheta`.

## Main declarations

* `Papers.arxiv_2012_03135.IsMeromorphicHirotaGamma`, `Papers.arxiv_2012_03135.cauchyKernel`.
* `Papers.arxiv_2012_03135.kajiharaNoumi_cauchy_sum_eq`,
  `Papers.arxiv_2012_03135.ruijsenaarsOp_cauchyKernel_eq`,
  `Papers.arxiv_2012_03135.higherRuijsenaarsOp_cauchyKernel_eq`.
* `Papers.arxiv_2012_03135.dualCauchyKernel`,
  `Papers.arxiv_2012_03135.kajiharaNoumi_neg_delta_eq`,
  `Papers.arxiv_2012_03135.kajiharaNoumi_dualCauchy_ratio_eq`,
  `Papers.arxiv_2012_03135.higherRuijsenaarsOp_dualCauchyKernel_eq`.
* `Papers.arxiv_2012_03135.isMeromorphicHirotaGamma_gamma`,
  `Papers.arxiv_2012_03135.cauchyKernel_gamma_witness`,
  `Papers.arxiv_2012_03135.dualCauchyKernel_jacobiOddTheta_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.03135`):
* Lines 188--235 (, equations (1.10)--(1.13)): meromorphic shift
  $G(z + \delta) = [z]\,G(z)$, Cauchy kernel $\Phi(x; y)$, specialization (1.12), and `(DD)`/`(HH)`.
* Lines 348--375 (Theorem 1.5) and lines 885--971 (Section 4, equations (4.1)--(4.6)): summary and
  proof of `(DD)`, `(HH)`, and `(HD)`.

## Formalization Notes

* Line 203: writes `$r = 0, 1, \ldots, r$` for `$r = 0, 1, \ldots, n$`.
* Lines 210 and 218 (equation (1.12)): writes `\mu, \nu \in \mathbb{N}^m` in the $m = n$ case
  (indices lie in $\mathbb{N}^n$).
* Line 936 (Section 4, equation (4.3)): writes `[y_k + x_i - k_i]` instead of `[y_k + x_i - \kappa]`
  for $a_1 = \cdots = a_m = \kappa$ (written as `-\kappa` after $y_k \mapsto -y_k$ on line 957).
-/

public section

namespace Papers.arxiv_2012_03135

open Filter Finset RuijsenaarsMacdonald
open scoped BigOperators Topology UpperHalfPlane

/-! ### 1. Meromorphic Hirota gamma functions and Cauchy kernel -/

/-- Predicate expressing that $G : \mathbb{C} \to \mathbb{C}$ is a nonzero meromorphic function on
$\mathbb{C}$ in canonical normal form satisfying the first-order multiplicative shift equation
$G(z + \delta) = f(z)\,G(z)$ outside a discrete set. -/
def IsMeromorphicHirotaGamma (f : ℂ → ℂ) (δ : ℂ) (G : ℂ → ℂ) : Prop :=
  MeromorphicNFOn G Set.univ ∧ (∃ z₀ : ℂ, G z₀ ≠ 0) ∧
    (fun z ↦ G (z + δ)) =ᶠ[Filter.codiscrete ℂ] (fun z ↦ f z * G z)

/-- Unapplied definitional equality for `IsMeromorphicHirotaGamma`. -/
theorem isMeromorphicHirotaGamma_def (f : ℂ → ℂ) (δ : ℂ) (G : ℂ → ℂ) :
    IsMeromorphicHirotaGamma f δ G = (MeromorphicNFOn G Set.univ ∧ (∃ z₀ : ℂ, G z₀ ≠ 0) ∧
      (fun z ↦ G (z + δ)) =ᶠ[Filter.codiscrete ℂ] (fun z ↦ f z * G z)) := by rfl

@[simp]
theorem isMeromorphicHirotaGamma_iff (f : ℂ → ℂ) (δ : ℂ) (G : ℂ → ℂ) :
    IsMeromorphicHirotaGamma f δ G ↔ MeromorphicNFOn G Set.univ ∧ (∃ z₀ : ℂ, G z₀ ≠ 0) ∧
      (fun z ↦ G (z + δ)) =ᶠ[Filter.codiscrete ℂ] (fun z ↦ f z * G z) := by rfl

/-- Every `IsMeromorphicHirotaGamma` function is meromorphic on $\mathbb{C}$. -/
theorem IsMeromorphicHirotaGamma.meromorphic {f : ℂ → ℂ} {δ : ℂ} {G : ℂ → ℂ}
    (hG : IsMeromorphicHirotaGamma f δ G) : Meromorphic G :=
  meromorphicOn_univ.mp hG.1.meromorphicOn

/-- A normal-form meromorphic function satisfying `IsMeromorphicHirotaGamma` is analytic at every
point where its value is nonzero. -/
theorem IsMeromorphicHirotaGamma.analyticAt_of_ne_zero {f : ℂ → ℂ} {δ : ℂ} {G : ℂ → ℂ}
    (hG : IsMeromorphicHirotaGamma f δ G) {z : ℂ} (hz : G z ≠ 0) : AnalyticAt ℂ G z :=
  (meromorphicNFAt_iff_analyticAt_or.mp (hG.1 (Set.mem_univ z))).resolve_right fun h ↦ hz h.2.2

/-- If $f$ is entire and $G$ is analytic at $z$, then $G$ is analytic at $z + \delta$ and satisfies
$G(z + \delta) = f(z)\,G(z)$ pointwise at $z$. -/
theorem IsMeromorphicHirotaGamma.analyticAt_add_and_shift_eq {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {δ : ℂ} {G : ℂ → ℂ} (hG : IsMeromorphicHirotaGamma f δ G)
    {z : ℂ} (hz : AnalyticAt ℂ G z) : AnalyticAt ℂ G (z + δ) ∧ G (z + δ) = f z * G z := by
  have hrhs_an : AnalyticAt ℂ (fun w ↦ f w * G w) z := (hf.analyticAt z).mul hz
  have hnf_lhs : MeromorphicNFAt (fun w ↦ G (w + δ)) z :=
    meromorphicNFAt_fun_comp_add_const_iff_meromorphicNFAt.mpr (hG.1 (Set.mem_univ (z + δ)))
  have hne : (fun w ↦ G (w + δ)) =ᶠ[𝓝[≠] z] (fun w ↦ f w * G w) := by
    have hd := mem_codiscrete.mp hG.2.2 z
    rwa [Filter.disjoint_principal_right, compl_compl] at hd
  have hnhds : (fun w ↦ G (w + δ)) =ᶠ[𝓝 z] (fun w ↦ f w * G w) :=
    (hnf_lhs.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hrhs_an.meromorphicNFAt).mp hne
  have han_comp : AnalyticAt ℂ ((fun w ↦ G (w + δ)) ∘ fun u ↦ u - δ) (z + δ) :=
    AnalyticAt.comp (by simpa only [add_sub_cancel_right] using
      (analyticAt_congr hnhds.symm).mp hrhs_an) (analyticAt_id.sub analyticAt_const)
  exact ⟨by simpa only [Function.comp_def, sub_add_cancel] using han_comp, hnhds.eq_of_nhds⟩

/-- Pointwise shift identity $G(z + \delta) = f(z)\,G(z)$ whenever $G(z) \ne 0$. -/
theorem IsMeromorphicHirotaGamma.shift_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {δ : ℂ} {G : ℂ → ℂ} (hG : IsMeromorphicHirotaGamma f δ G) {z : ℂ} (hz : G z ≠ 0) :
    G (z + δ) = f z * G z :=
  (hG.analyticAt_add_and_shift_eq hf (hG.analyticAt_of_ne_zero hz)).2

/-- Iterated shift identity $G(z + m\delta) = [z]_m\,G(z)$ and propagation of analyticity for every
$m \in \mathbb{N}$ starting from any point $z$ where $G$ is analytic. -/
theorem IsMeromorphicHirotaGamma.analyticAt_add_nsmul_and_shift_eq {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {δ : ℂ} {G : ℂ → ℂ} (hG : IsMeromorphicHirotaGamma f δ G)
    {z : ℂ} (hz : AnalyticAt ℂ G z) (m : ℕ) :
    AnalyticAt ℂ G (z + (m : ℂ) * δ) ∧ G (z + (m : ℂ) * δ) = thetaShiftFac f z δ m * G z := by
  induction m with
  | zero => simp [hz, thetaShiftFac_zero]
  | succ m ih =>
    obtain ⟨han_s, heq_s⟩ := hG.analyticAt_add_and_shift_eq hf ih.1
    rw [show z + ((m + 1 : ℕ) : ℂ) * δ = z + (m : ℂ) * δ + δ by push_cast; ring]
    exact ⟨han_s, by rw [heq_s, ih.2, thetaShiftFac_succ]; ring⟩

/-- The multivariable Cauchy-type kernel function
$\Phi(x; y) = \prod_{i=1}^n \prod_{k=1}^n G(x_i + y_k) / G(x_i + y_k + \kappa)$. -/
noncomputable def cauchyKernel (G : ℂ → ℂ) (κ : ℂ) {n : ℕ} (x y : Fin n → ℂ) : ℂ :=
  ∏ i : Fin n, ∏ k : Fin n, G (x i + y k) / G (x i + y k + κ)

/-- Unapplied definitional formula for `cauchyKernel`. -/
theorem cauchyKernel_def (G : ℂ → ℂ) (κ : ℂ) {n : ℕ} :
    cauchyKernel G κ (n := n) =
      fun x y ↦ ∏ i : Fin n, ∏ k : Fin n, G (x i + y k) / G (x i + y k + κ) := by rfl

@[simp, grind =]
theorem cauchyKernel_apply (G : ℂ → ℂ) (κ : ℂ) {n : ℕ} (x y : Fin n → ℂ) :
    cauchyKernel G κ x y = ∏ i : Fin n, ∏ k : Fin n, G (x i + y k) / G (x i + y k + κ) := by rfl

/-- Symmetry $\Phi(x; y) = \Phi(y; x)$ of the Cauchy-type kernel. -/
theorem cauchyKernel_comm (G : ℂ → ℂ) (κ : ℂ) {n : ℕ} (x y : Fin n → ℂ) :
    cauchyKernel G κ x y = cauchyKernel G κ y x := by
  rw [cauchyKernel_apply, cauchyKernel_apply, Finset.prod_comm]
  exact Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ by rw [add_comm (x i)]

private lemma cauchyKernel_shift_left {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {δ : ℂ} {G : ℂ → ℂ} (hG : IsMeromorphicHirotaGamma f δ G) {n : ℕ} (κ : ℂ) {x y : Fin n → ℂ}
    (hGxy : ∀ i k : Fin n, AnalyticAt ℂ G (x i + y k))
    (hGxyκ : ∀ i k : Fin n, G (x i + y k + κ) ≠ 0) (μ : Fin n → ℕ) :
    cauchyKernel G κ (fun i ↦ x i + (μ i : ℂ) * δ) y =
      (∏ i : Fin n, ∏ k : Fin n,
        thetaShiftFac f (x i + y k) δ (μ i) / thetaShiftFac f (x i + y k + κ) δ (μ i)) *
        cauchyKernel G κ x y := by
  rw [cauchyKernel_apply, cauchyKernel_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hnum := (hG.analyticAt_add_nsmul_and_shift_eq hf (hGxy i k) (μ i)).2
  have hden := (hG.analyticAt_add_nsmul_and_shift_eq hf
    (hG.analyticAt_of_ne_zero (hGxyκ i k)) (μ i)).2
  rw [show x i + (μ i : ℂ) * δ + y k = x i + y k + (μ i : ℂ) * δ by ring,
    show x i + y k + (μ i : ℂ) * δ + κ = x i + y k + κ + (μ i : ℂ) * δ by ring,
    hnum, hden, mul_div_mul_comm]

/-! ### 2. Kajihara--Noumi Cauchy duality and intertwining identities `(DD)` and `(HH)` -/

/-- Equal-parameter Cauchy specialization of Kajihara--Noumi multiple hypergeometric duality for
two $n$-tuples $x, y : \mathrm{Fin}\,n \to \mathbb{C}$ with parameter $\kappa \in \mathbb{C}$. -/
theorem kajiharaNoumi_cauchy_sum_eq {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (r : ℕ) {x y : Fin n → ℂ} {δ κ : ℂ}
    (hx : ∀ i j : Fin n, i ≠ j → f (x i - x j) ≠ 0)
    (hxδ : ∀ i j : Fin n, ∀ s < r, f (x i - x j + ((s : ℂ) + 1) * δ) ≠ 0)
    (hy : ∀ k l : Fin n, k ≠ l → f (y k - y l) ≠ 0)
    (hyδ : ∀ k l : Fin n, ∀ s < r, f (y k - y l + ((s : ℂ) + 1) * δ) ≠ 0)
    (hxyκ : ∀ i k : Fin n, ∀ s < r, f (x i + y k + κ + (s : ℂ) * δ) ≠ 0) :
    ∑ μ ∈ (Finset.univ : Finset (Fin n)).piAntidiag r,
      (diffProd f (fun i ↦ x i + (μ i : ℂ) * δ) / diffProd f x) *
        (∏ i : Fin n, ∏ j : Fin n,
          thetaShiftFac f (x i - x j + κ) δ (μ i) / thetaShiftFac f (x i - x j + δ) δ (μ i)) *
        (∏ i : Fin n, ∏ k : Fin n,
          thetaShiftFac f (x i + y k) δ (μ i) / thetaShiftFac f (x i + y k + κ) δ (μ i)) =
    ∑ ν ∈ (Finset.univ : Finset (Fin n)).piAntidiag r,
      (diffProd f (fun k ↦ y k + (ν k : ℂ) * δ) / diffProd f y) *
        (∏ k : Fin n, ∏ l : Fin n,
          thetaShiftFac f (y k - y l + κ) δ (ν k) / thetaShiftFac f (y k - y l + δ) δ (ν k)) *
        (∏ k : Fin n, ∏ i : Fin n,
          thetaShiftFac f (y k + x i) δ (ν k) / thetaShiftFac f (y k + x i + κ) δ (ν k)) := by
  have hdiff : ∀ u : Fin n → ℂ, diffProd f (fun k ↦ u k + κ) = diffProd f u := fun u ↦ by
    simp only [diffProd_def]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ congrArg f (by ring)
  have hkn := kajiharaNoumi_duality hf r (x := x) (a := fun _ ↦ κ) (y := fun k ↦ y k + κ)
    (b := fun _ ↦ κ) (δ := δ) rfl hx hxδ
    (fun k l hkl ↦ by simpa only [add_sub_add_right_eq_sub] using hy k l hkl)
    (fun k l s hs ↦ by simpa only [add_sub_add_right_eq_sub] using hyδ k l s hs)
    (fun i k s hs ↦ by
      simpa only [show x i + (y k + κ) + (s : ℂ) * δ = x i + y k + κ + (s : ℂ) * δ by ring]
        using hxyκ i k s hs)
  refine Eq.trans (Finset.sum_congr rfl fun μ _ ↦ ?_)
    (Eq.trans hkn (Finset.sum_congr rfl fun ν _ ↦ ?_))
  · congr 1; refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show x i + (y k + κ) - κ = x i + y k by ring, add_assoc]
  · have hshift : diffProd f (fun k ↦ y k + κ + (ν k : ℂ) * δ) =
        diffProd f (fun k ↦ y k + (ν k : ℂ) * δ) := by
      simpa only [add_right_comm] using hdiff (fun k ↦ y k + (ν k : ℂ) * δ)
    rw [hshift, hdiff y]; congr 1
    · congr 1; exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
        simp only [add_sub_add_right_eq_sub]
    · refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show y k + κ + x i - κ = y k + x i by ring, show y k + κ + x i = y k + x i + κ by ring]

private lemma prod_thetaShiftFac_indicatorVec (f : ℂ → ℂ) {n m : ℕ} (δ : ℂ)
    (A B : Fin n → Fin m → ℂ) (I : Finset (Fin n)) :
    (∏ i : Fin n, ∏ k : Fin m,
      thetaShiftFac f (A i k) δ (indicatorVec I i) / thetaShiftFac f (B i k) δ (indicatorVec I i)) =
      ∏ i ∈ I, ∏ k : Fin m, f (A i k) / f (B i k) := by
  rw [← Finset.prod_subset (Finset.subset_univ I)]
  · refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    rw [indicatorVec_apply_of_mem hi, thetaShiftFac_one, thetaShiftFac_one]
  · intro i _ hi; refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [indicatorVec_apply_of_notMem hi, thetaShiftFac_zero, thetaShiftFac_zero, div_one]

/-- Cauchy kernel intertwining identity $D_r^x \Phi(x; y) = D_r^y \Phi(x; y)$ for the Ruijsenaars
difference operators associated with any entire Hirota function `f` and meromorphic gamma function
`G`. -/
theorem ruijsenaarsOp_cauchyKernel_eq {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {δ : ℂ} {G : ℂ → ℂ} (hG : IsMeromorphicHirotaGamma f δ G)
    {n : ℕ} (κ : ℂ) (r : ℕ) (x y : Complex.RegularShiftLocus f n δ)
    (hGxy : ∀ i k : Fin n, AnalyticAt ℂ G (x.1 i + y.1 k))
    (hGxyκ : ∀ i k : Fin n, G (x.1 i + y.1 k + κ) ≠ 0)
    (hfxyκ : ∀ i k : Fin n, f (x.1 i + y.1 k + κ) ≠ 0) :
    ShiftDiffOp.evalHom (ruijsenaarsOp f n δ κ r) (fun x' ↦ cauchyKernel G κ x'.1 y.1) x =
      ShiftDiffOp.evalHom (ruijsenaarsOp f n δ κ r) (fun y' ↦ cauchyKernel G κ x.1 y'.1) y := by
  have hside (u v : Complex.RegularShiftLocus f n δ)
      (huv : ∀ i k : Fin n, AnalyticAt ℂ G (u.1 i + v.1 k))
      (huvκ : ∀ i k : Fin n, G (u.1 i + v.1 k + κ) ≠ 0) :
      ShiftDiffOp.evalHom (ruijsenaarsOp f n δ κ r) (fun u' ↦ cauchyKernel G κ u'.1 v.1) u =
        (∑ I : Finset (Fin n) with I.card = r,
          (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (u.1 i - u.1 j + κ) / f (u.1 i - u.1 j)) *
            (∏ i ∈ I, ∏ k : Fin n, f (u.1 i + v.1 k) / f (u.1 i + v.1 k + κ))) *
          cauchyKernel G κ u.1 v.1 := by
    rw [evalHom_ruijsenaarsOp_apply, Finset.sum_mul, Finset.powersetCard_eq_filter]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [ruijsenaarsCoeff_apply, shiftPoint_def,
      cauchyKernel_shift_left hf.differentiable hG κ huv huvκ (indicatorVec I),
      prod_thetaShiftFac_indicatorVec, mul_assoc]
  have hfn : (fun y' : Complex.RegularShiftLocus f n δ ↦ cauchyKernel G κ x.1 y'.1) =
      fun y' ↦ cauchyKernel G κ y'.1 x.1 := funext fun y' ↦ cauchyKernel_comm G κ x.1 y'.1
  rw [hfn, hside x y hGxy hGxyκ, hside y x (fun k i ↦ by rw [add_comm]; exact hGxy i k)
    (fun k i ↦ by rw [add_comm (y.1 k) (x.1 i)]; exact hGxyκ i k), cauchyKernel_comm G κ y.1 x.1]
  exact congrArg (· * cauchyKernel G κ x.1 y.1) (@ruijsenaars_kernel_DD_sum n f hf.differentiable
    hf.exists_ne_zero hf.isOddRiemannTheta x.1 y.1 κ r
    (fun i j hij ↦ by simpa using x.2 i j hij 0) (fun k l hkl ↦ by simpa using y.2 k l hkl 0) hfxyκ)

/-- Higher-order Cauchy kernel intertwining identity $H_r^x \Phi(x; y) = H_r^y \Phi(x; y)$ for the
Noumi--Sano difference operators at every order $r \in \mathbb{N}$. -/
theorem higherRuijsenaarsOp_cauchyKernel_eq {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {δ : ℂ} {G : ℂ → ℂ} (hG : IsMeromorphicHirotaGamma f δ G)
    {n : ℕ} (κ : ℂ) (r : ℕ) (hδ : ∀ s : ℕ, 1 ≤ s → s ≤ r → f ((s : ℂ) * δ) ≠ 0)
    (x y : Complex.RegularShiftLocus f n δ)
    (hGxy : ∀ i k : Fin n, AnalyticAt ℂ G (x.1 i + y.1 k))
    (hGxyκ : ∀ i k : Fin n, G (x.1 i + y.1 k + κ) ≠ 0)
    (hfxyκ : ∀ i k : Fin n, ∀ s < r, f (x.1 i + y.1 k + κ + (s : ℂ) * δ) ≠ 0) :
    ShiftDiffOp.evalHom (higherRuijsenaarsOp f n δ κ r) (fun x' ↦ cauchyKernel G κ x'.1 y.1) x =
      ShiftDiffOp.evalHom (higherRuijsenaarsOp f n δ κ r)
        (fun y' ↦ cauchyKernel G κ x.1 y'.1) y := by
  have hloc (u : Complex.RegularShiftLocus f n δ) (i j : Fin n) (s : ℕ) (hs : s < r) :
      f (u.1 i - u.1 j + ((s : ℂ) + 1) * δ) ≠ 0 := by
    by_cases hij : i = j
    · subst hij; simpa [sub_self, zero_add] using hδ (s + 1) (Nat.succ_pos s) (Nat.succ_le_of_lt hs)
    · simpa [Int.cast_add, Int.cast_natCast, Int.cast_one] using u.2 i j hij (s + 1)
  have hside (u v : Complex.RegularShiftLocus f n δ)
      (huv : ∀ i k : Fin n, AnalyticAt ℂ G (u.1 i + v.1 k))
      (huvκ : ∀ i k : Fin n, G (u.1 i + v.1 k + κ) ≠ 0) :
      ShiftDiffOp.evalHom (higherRuijsenaarsOp f n δ κ r) (fun u' ↦ cauchyKernel G κ u'.1 v.1) u =
      (∑ μ ∈ (Finset.univ : Finset (Fin n)).piAntidiag r,
        (diffProd f (fun i ↦ u.1 i + (μ i : ℂ) * δ) / diffProd f u.1) *
          (∏ i : Fin n, ∏ j : Fin n,
            thetaShiftFac f (u.1 i - u.1 j + κ) δ (μ i) /
              thetaShiftFac f (u.1 i - u.1 j + δ) δ (μ i)) *
          (∏ i : Fin n, ∏ k : Fin n,
            thetaShiftFac f (u.1 i + v.1 k) δ (μ i) /
              thetaShiftFac f (u.1 i + v.1 k + κ) δ (μ i))) *
        cauchyKernel G κ u.1 v.1 := by
    rw [evalHom_higherRuijsenaarsOp_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [higherCoeff_apply, shiftPoint_def,
      cauchyKernel_shift_left hf.differentiable hG κ huv huvκ μ]; ring
  have hfn : (fun y' : Complex.RegularShiftLocus f n δ ↦ cauchyKernel G κ x.1 y'.1) =
      fun y' ↦ cauchyKernel G κ y'.1 x.1 := funext fun y' ↦ cauchyKernel_comm G κ x.1 y'.1
  rw [hfn, hside x y hGxy hGxyκ, hside y x (fun k i ↦ by rw [add_comm]; exact hGxy i k)
    (fun k i ↦ by rw [add_comm (y.1 k) (x.1 i)]; exact hGxyκ i k), cauchyKernel_comm G κ y.1 x.1]
  exact congrArg (· * cauchyKernel G κ x.1 y.1) (kajiharaNoumi_cauchy_sum_eq hf r
    (fun i j hij ↦ by simpa using x.2 i j hij 0) (hloc x)
    (fun k l hkl ↦ by simpa using y.2 k l hkl 0) (hloc y) hfxyκ)

/-! ### 3. Dual Cauchy kernel and balanced intertwining identity `(HD)` -/

/-- The dual Cauchy-type kernel function
$\Psi(x; y) = \prod_{i=1}^m \prod_{k=1}^n f(x_i - y_k)$. -/
def dualCauchyKernel (f : ℂ → ℂ) {m n : ℕ} (x : Fin m → ℂ) (y : Fin n → ℂ) : ℂ :=
  ∏ i : Fin m, ∏ k : Fin n, f (x i - y k)

/-- Unapplied definitional formula for `dualCauchyKernel`. -/
theorem dualCauchyKernel_def (f : ℂ → ℂ) {m n : ℕ} :
    dualCauchyKernel f (m := m) (n := n) = fun x y ↦ ∏ i : Fin m, ∏ k : Fin n, f (x i - y k) :=
  by rfl

@[simp, grind =]
theorem dualCauchyKernel_apply (f : ℂ → ℂ) {m n : ℕ} (x : Fin m → ℂ) (y : Fin n → ℂ) :
    dualCauchyKernel f x y = ∏ i : Fin m, ∏ k : Fin n, f (x i - y k) := by rfl

private lemma thetaShiftFac_add_div {f : ℂ → ℂ} {z δ : ℂ} {k : ℕ}
    (hz0 : f z ≠ 0) (hz : ∀ s < k, f (z + (s : ℂ) * δ) ≠ 0) :
    thetaShiftFac f (z + δ) δ k / thetaShiftFac f z δ k = f (z + (k : ℂ) * δ) / f z := by
  rcases k with _ | k'
  · simp [thetaShiftFac_zero, div_self hz0]
  · have hmid : thetaShiftFac f (z + δ) δ k' ≠ 0 := thetaShiftFac_ne_zero_iff.mpr fun s hs ↦ by
      simpa only [show z + δ + (s : ℂ) * δ = z + ((s + 1 : ℕ) : ℂ) * δ by push_cast; ring]
        using hz (s + 1) (Nat.succ_lt_succ hs)
    rw [thetaShiftFac_succ, thetaShiftFac_succ',
      show z + δ + (k' : ℂ) * δ = z + ((k' + 1 : ℕ) : ℂ) * δ by push_cast; ring,
      mul_comm (thetaShiftFac _ _ _ _), mul_div_mul_right _ _ hmid]

private lemma thetaShiftFac_neg_self_eq_zero {f : ℂ → ℂ} (hf0 : f 0 = 0) (δ : ℂ) {k : ℕ}
    (hk : 2 ≤ k) : thetaShiftFac f (-δ) δ k = 0 :=
  thetaShiftFac_def f (-δ) δ k ▸
    Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < k)) (by simpa using hf0)

private lemma prod_erase_skew_cancel {f : ℂ → ℂ} (hf_neg : ∀ w, f (-w) = -f w)
    {n : ℕ} {y : Fin n → ℂ} {δ : ℂ} (K : Finset (Fin n))
    (hyδ : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → f (y k - y l + δ) ≠ 0) :
    (∏ k ∈ K, ∏ l ∈ K.erase k, f (y k - y l - δ) / f (y k - y l + δ)) = 1 := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | @insert a K ha ih =>
    rw [Finset.prod_insert ha, Finset.erase_insert ha]
    have hrest : (∏ k ∈ K, ∏ l ∈ (insert a K).erase k, f (y k - y l - δ) / f (y k - y l + δ)) =
        (∏ k ∈ K, f (y k - y a - δ) / f (y k - y a + δ)) *
          ∏ k ∈ K, ∏ l ∈ K.erase k, f (y k - y l - δ) / f (y k - y l + δ) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hak : a ≠ k := fun h ↦ ha (h ▸ hk)
      rw [Finset.erase_insert_of_ne hak,
        Finset.prod_insert (fun hm ↦ ha ((Finset.mem_erase.mp hm).2))]
    rw [hrest, ih (fun k hk l hl hkl ↦ hyδ k (Finset.mem_insert_of_mem hk)
      l (Finset.mem_insert_of_mem hl) hkl), mul_one, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hak : a ≠ k := fun h ↦ ha (h ▸ hk)
    have h1 := hyδ a (Finset.mem_insert_self a K) k (Finset.mem_insert_of_mem hk) hak
    have h2 := hyδ k (Finset.mem_insert_of_mem hk) a (Finset.mem_insert_self a K) hak.symm
    rw [show y a - y k - δ = -(y k - y a + δ) by ring,
      show y k - y a - δ = -(y a - y k + δ) by ring, hf_neg, hf_neg]
    field_simp [h1, h2]

/-- Specialization of Kajihara--Noumi duality at $a_1 = \cdots = a_m = \kappa$ and
$b_1 = \cdots = b_n = -\delta$ under the balancing condition $m\kappa + n\delta = 0$, reducing the
right-hand sum to subsets $K \subseteq \mathrm{Fin}\,n$ of cardinality $r$. -/
theorem kajiharaNoumi_neg_delta_eq {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {m n : ℕ} (r : ℕ) {x : Fin m → ℂ} {y : Fin n → ℂ} {δ κ : ℂ}
    (hbal : (m : ℂ) * κ + (n : ℂ) * δ = 0)
    (hx : ∀ i j : Fin m, i ≠ j → f (x i - x j) ≠ 0)
    (hxδ : ∀ i j : Fin m, ∀ s < r, f (x i - x j + ((s : ℂ) + 1) * δ) ≠ 0)
    (hy : ∀ k l : Fin n, k ≠ l → f (y k - y l) ≠ 0)
    (hyδ : ∀ k l : Fin n, ∀ s < r, f (y k - y l + ((s : ℂ) + 1) * δ) ≠ 0)
    (hxy0 : ∀ i : Fin m, ∀ k : Fin n, f (x i + y k) ≠ 0)
    (hxy : ∀ i : Fin m, ∀ k : Fin n, ∀ s < r, f (x i + y k + (s : ℂ) * δ) ≠ 0) :
    ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag r,
      (diffProd f (fun i ↦ x i + (μ i : ℂ) * δ) / diffProd f x) *
        (∏ i : Fin m, ∏ j : Fin m,
          thetaShiftFac f (x i - x j + κ) δ (μ i) / thetaShiftFac f (x i - x j + δ) δ (μ i)) *
        (∏ i : Fin m, ∏ k : Fin n, f (x i + y k + (μ i : ℂ) * δ) / f (x i + y k)) =
    (-1 : ℂ) ^ r *
      ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (∏ k ∈ K, ∏ l ∈ Finset.univ \ K, f (y k - y l - δ) / f (y k - y l)) *
          (∏ k ∈ K, ∏ i : Fin m, f (y k + x i - κ) / f (y k + x i)) := by
  have hsum_bal : (∑ _ : Fin m, κ) = ∑ _ : Fin n, (-δ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination hbal
  have hkn := kajiharaNoumi_duality hf r (x := x) (a := fun _ ↦ κ) (y := y) (b := fun _ ↦ -δ)
    (δ := δ) hsum_bal hx hxδ hy hyδ hxy
  refine Eq.trans (Finset.sum_congr rfl fun μ hμ ↦ ?_) (Eq.trans hkn ?_)
  · have hμ_le : ∀ i : Fin m, μ i ≤ r := fun i ↦ (Finset.mem_piAntidiag.mp hμ).1 ▸
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    rw [sub_neg_eq_add]
    exact (thetaShiftFac_add_div (hxy0 i k) fun s hs ↦ hxy i k s (lt_of_lt_of_le hs (hμ_le i))).symm
  · let term : (Fin n → ℕ) → ℂ := fun ν ↦
      (diffProd f (fun k ↦ y k + (ν k : ℂ) * δ) / diffProd f y) *
        (∏ k : Fin n, ∏ l : Fin n,
          thetaShiftFac f (y k - y l + -δ) δ (ν k) / thetaShiftFac f (y k - y l + δ) δ (ν k)) *
        (∏ k : Fin n, ∏ i : Fin m,
          thetaShiftFac f (y k + x i - κ) δ (ν k) / thetaShiftFac f (y k + x i) δ (ν k))
    change ∑ ν ∈ (Finset.univ : Finset (Fin n)).piAntidiag r, term ν = _
    have hfilter : (∑ ν ∈ (Finset.univ : Finset (Fin n)).piAntidiag r, term ν) =
        ∑ ν ∈ ((Finset.univ : Finset (Fin n)).piAntidiag r).filter (fun ν ↦ ∀ k, ν k ≤ 1),
          term ν := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun ν hν hnot ↦ ?_).symm
      rw [Finset.mem_filter, not_and] at hnot
      have hnot' := hnot hν; push Not at hnot'; obtain ⟨k₀, hk₀⟩ := hnot'
      have hinner0 : (∏ l : Fin n, thetaShiftFac f (y k₀ - y l + -δ) δ (ν k₀) /
          thetaShiftFac f (y k₀ - y l + δ) δ (ν k₀)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) (by
          rw [sub_self, zero_add, thetaShiftFac_neg_self_eq_zero hf.map_zero δ hk₀, zero_div])
      have hmid0 : (∏ k : Fin n, ∏ l : Fin n, thetaShiftFac f (y k - y l + -δ) δ (ν k) /
          thetaShiftFac f (y k - y l + δ) δ (ν k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) hinner0
      simp only [term, hmid0, mul_zero, zero_mul]
    rw [hfilter, Finset.mul_sum]
    refine (Finset.sum_bij (fun (K : Finset (Fin n)) _ ↦ indicatorVec K)
      (fun K hK ↦ Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨by
        rw [sum_indicatorVec, (Finset.mem_powersetCard.mp hK).2], fun _ _ ↦ Finset.mem_univ _⟩,
        fun k ↦ by simp only [indicatorVec_apply]; split_ifs <;> omega⟩)
      (fun _ _ _ _ h ↦ indicatorVec_injective n h) (fun ν hν ↦ ?_) (fun K hK ↦ ?_)).symm
    · obtain ⟨hν_anti, hν_le⟩ := Finset.mem_filter.mp hν
      let K : Finset (Fin n) := Finset.univ.filter fun k ↦ ν k = 1
      have hν_eq : indicatorVec K = ν := by
        ext k; have hk := hν_le k
        simp only [indicatorVec_apply, K, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> omega
      exact ⟨K, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [← sum_indicatorVec, hν_eq, (Finset.mem_piAntidiag.mp hν_anti).1]⟩, hν_eq⟩
    · have hK_card : K.card = r := (Finset.mem_powersetCard.mp hK).2
      simp only [term]
      rw [diffProd_shift_indicatorVec_div hf.map_neg hy K δ,
        prod_thetaShiftFac_indicatorVec f δ (fun k i ↦ y k + x i - κ) (fun k i ↦ y k + x i) K,
        prod_thetaShiftFac_indicatorVec f δ (fun k l ↦ y k - y l + -δ) (fun k l ↦ y k - y l + δ) K]
      have hprod2 : (∏ k ∈ K, ∏ l : Fin n, f (y k - y l + -δ) / f (y k - y l + δ)) =
          (-1 : ℂ) ^ r * ∏ k ∈ K, ∏ l ∈ Finset.univ \ K, f (y k - y l - δ) / f (y k - y l + δ) := by
        have hinner (k : Fin n) (hk : k ∈ K) :
            (∏ l : Fin n, f (y k - y l + -δ) / f (y k - y l + δ)) =
            (-1 : ℂ) * (∏ l ∈ K.erase k, f (y k - y l - δ) / f (y k - y l + δ)) *
              (∏ l ∈ Finset.univ \ K, f (y k - y l - δ) / f (y k - y l + δ)) := by
          have hδ_ne : f δ ≠ 0 := by simpa using hyδ k k 0 (hK_card ▸ Finset.card_pos.mpr ⟨k, hk⟩)
          have huniv : (Finset.univ : Finset (Fin n)) =
              insert k (K.erase k ∪ (Finset.univ \ K)) := by
            ext l; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
              Finset.mem_erase, Finset.mem_sdiff, true_and, true_iff]; tauto
          have hdisj : Disjoint (K.erase k) (Finset.univ \ K) := Finset.disjoint_left.mpr
            fun _ hl1 hl2 ↦ (Finset.mem_sdiff.mp hl2).2 (Finset.mem_of_mem_erase hl1)
          simp_rw [← sub_eq_add_neg]; conv_lhs => rw [huniv]
          rw [Finset.prod_insert (by simp [hk]), Finset.prod_union hdisj, ← mul_assoc]
          congr 2; rw [sub_self, zero_sub, zero_add, hf.map_neg, neg_div, div_self hδ_ne]
        rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, hK_card, prod_erase_skew_cancel hf.map_neg K (fun k hk l _ _ ↦ by
            simpa using hyδ k l 0 (hK_card ▸ Finset.card_pos.mpr ⟨k, hk⟩)), mul_one]
      have hcombine : (∏ k ∈ K, ∏ l ∈ Finset.univ \ K, f (y k - y l + δ) / f (y k - y l)) *
          ((-1 : ℂ) ^ r * ∏ k ∈ K, ∏ l ∈ Finset.univ \ K, f (y k - y l - δ) / f (y k - y l + δ)) =
          (-1 : ℂ) ^ r * ∏ k ∈ K, ∏ l ∈ Finset.univ \ K, f (y k - y l - δ) / f (y k - y l) := by
        rw [mul_left_comm, ← Finset.prod_mul_distrib]; congr 1
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun l _ ↦ ?_
        have hne : f (y k - y l + δ) ≠ 0 := by
          simpa using hyδ k l 0 (hK_card ▸ Finset.card_pos.mpr ⟨k, hk⟩)
        rw [div_mul_div_cancel₀' hne]
      rw [hprod2, ← mul_assoc, hcombine, mul_assoc]

/-- Dual-Cauchy ratio specialization obtained from `kajiharaNoumi_neg_delta_eq` by substituting
$y_k \mapsto -y_k$ under the balancing condition $m\kappa + n\delta = 0$. -/
theorem kajiharaNoumi_dualCauchy_ratio_eq {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {m n : ℕ} (r : ℕ) {x : Fin m → ℂ} {y : Fin n → ℂ} {δ κ : ℂ}
    (hbal : (m : ℂ) * κ + (n : ℂ) * δ = 0)
    (hx : ∀ i j : Fin m, i ≠ j → f (x i - x j) ≠ 0)
    (hxδ : ∀ i j : Fin m, ∀ s < r, f (x i - x j + ((s : ℂ) + 1) * δ) ≠ 0)
    (hy : ∀ k l : Fin n, k ≠ l → f (y k - y l) ≠ 0)
    (hyδ : ∀ k l : Fin n, ∀ s < r, f (y l - y k + ((s : ℂ) + 1) * δ) ≠ 0)
    (hxy0 : ∀ i : Fin m, ∀ k : Fin n, f (x i - y k) ≠ 0)
    (hxy : ∀ i : Fin m, ∀ k : Fin n, ∀ s < r, f (x i - y k + (s : ℂ) * δ) ≠ 0) :
    ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag r,
      (diffProd f (fun i ↦ x i + (μ i : ℂ) * δ) / diffProd f x) *
        (∏ i : Fin m, ∏ j : Fin m,
          thetaShiftFac f (x i - x j + κ) δ (μ i) / thetaShiftFac f (x i - x j + δ) δ (μ i)) *
        (∏ i : Fin m, ∏ k : Fin n, f (x i - y k + (μ i : ℂ) * δ) / f (x i - y k)) =
    (-1 : ℂ) ^ r *
      ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (∏ k ∈ K, ∏ l ∈ Finset.univ \ K, f (y k - y l + δ) / f (y k - y l)) *
          (∏ k ∈ K, ∏ i : Fin m, f (x i - y k - κ) / f (x i - y k)) := by
  have h := kajiharaNoumi_neg_delta_eq hf r (x := x) (y := fun k ↦ -y k) hbal hx hxδ
    (fun k l hkl ↦ by
      rw [show -y k - -y l = -(y k - y l) by ring, hf.map_neg, neg_ne_zero]; exact hy k l hkl)
    (fun k l s hs ↦ by
      simpa only [show -y k - -y l + ((s : ℂ) + 1) * δ = y l - y k + ((s : ℂ) + 1) * δ by ring]
        using hyδ k l s hs)
    (fun i k ↦ by simpa only [sub_eq_add_neg] using hxy0 i k)
    (fun i k s hs ↦ by simpa only [sub_eq_add_neg] using hxy i k s hs)
  refine Eq.trans (Finset.sum_congr rfl fun _ _ ↦ by congr 1) (Eq.trans h ?_)
  congr 1; refine Finset.sum_congr rfl fun K _ ↦ ?_; congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun l _ ↦ ?_
    rw [show -y k - -y l - δ = -(y k - y l + δ) by ring,
      show -y k - -y l = -(y k - y l) by ring, hf.map_neg, hf.map_neg, neg_div_neg_eq]
  · refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show -y k + x i - κ = x i - y k - κ by ring, show -y k + x i = x i - y k by ring]

private lemma dense_dualCauchy_generic_y {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {m n : ℕ} (r : ℕ) (x : Fin m → ℂ) (δ : ℂ) :
    Dense {y' : Fin n → ℂ |
      (∀ k l : Fin n, k ≠ l → f (y' k - y' l) ≠ 0) ∧
      (∀ k l : Fin n, k ≠ l → ∀ s < r, f (y' l - y' k + ((s : ℂ) + 1) * δ) ≠ 0) ∧
      (∀ i : Fin m, ∀ k : Fin n, f (x i - y' k) ≠ 0) ∧
      (∀ i : Fin m, ∀ k : Fin n, ∀ s < r, f (x i - y' k + (s : ℂ) * δ) ≠ 0)} := by
  classical
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 ≠ p.2
  let mn := (Finset.univ : Finset (Fin m × Fin n))
  have h1 := isOpen_dense_biInter pairs (fun p ↦ {y' : Fin n → ℂ | f (y' p.1 - y' p.2) ≠ 0})
    fun p hp ↦ isOpen_dense_ne_zero_affine hf.differentiable hf.exists_ne_zero
      ((continuous_apply p.1).sub (continuous_apply p.2))
      (Function.update (0 : Fin n → ℂ) p.1 1) fun _ _ ↦ by
        simp [Function.update_of_ne (Finset.mem_filter.mp hp).2.symm]; ring
  have h2 := isOpen_dense_biInter (pairs ×ˢ Finset.range r)
    (fun ps ↦ {y' : Fin n → ℂ | f (y' ps.1.2 - y' ps.1.1 + ((ps.2 : ℂ) + 1) * δ) ≠ 0})
    fun ps hps ↦ isOpen_dense_ne_zero_affine hf.differentiable hf.exists_ne_zero
      (((continuous_apply ps.1.2).sub (continuous_apply ps.1.1)).add continuous_const)
      (Function.update (0 : Fin n → ℂ) ps.1.2 1) fun _ _ ↦ by
        simp [Function.update_of_ne (Finset.mem_filter.mp (Finset.mem_product.mp hps).1).2]; ring
  have h3 := isOpen_dense_biInter mn (fun ik ↦ {y' : Fin n → ℂ | f (x ik.1 - y' ik.2) ≠ 0})
    fun ik _ ↦ isOpen_dense_ne_zero_affine hf.differentiable hf.exists_ne_zero
      (continuous_const.sub (continuous_apply ik.2))
      (Function.update (0 : Fin n → ℂ) ik.2 (-1)) fun _ _ ↦ by simp; ring
  have h4 := isOpen_dense_biInter (mn ×ˢ Finset.range r)
    (fun iks ↦ {y' : Fin n → ℂ | f (x iks.1.1 - y' iks.1.2 + (iks.2 : ℂ) * δ) ≠ 0})
    fun iks _ ↦ isOpen_dense_ne_zero_affine hf.differentiable hf.exists_ne_zero
      ((continuous_const.sub (continuous_apply iks.1.2)).add continuous_const)
      (Function.update (0 : Fin n → ℂ) iks.1.2 (-1)) fun _ _ ↦ by simp; ring
  refine ((h1.2.inter_of_isOpen_left h2.2 h1.1).inter_of_isOpen_left
    (h3.2.inter_of_isOpen_left h4.2 h3.1) (h1.1.inter h2.1)).mono ?_
  rintro y' ⟨⟨hy1, hy2⟩, ⟨hy3, hy4⟩⟩
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hy1 hy2 hy3 hy4
  exact ⟨fun k l hkl ↦ hy1 (k, l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl⟩),
    fun k l hkl s hs ↦ hy2 ((k, l), s) (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl⟩, Finset.mem_range.mpr hs⟩),
    fun i k ↦ hy3 (i, k) (Finset.mem_univ _),
    fun i k s hs ↦ hy4 ((i, k), s) (Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_range.mpr hs⟩)⟩

/-- Balanced dual Cauchy kernel intertwining identity
$H_r^{(x; \delta, \kappa)} \Psi(x; y) = (-1)^r D_r^{(y; \kappa, \delta)} \Psi(x; y)$
for $x \in \mathrm{RegularShiftLocus}(f, m, \delta)$ and
$y \in \mathrm{RegularShiftLocus}(f, n, \kappa)$ under $m\kappa + n\delta = 0$. -/
theorem higherRuijsenaarsOp_dualCauchyKernel_eq {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {m n : ℕ} {δ κ : ℂ} (hbal : (m : ℂ) * κ + (n : ℂ) * δ = 0) (r : ℕ)
    (hδ : ∀ s : ℕ, 1 ≤ s → s ≤ r → f ((s : ℂ) * δ) ≠ 0)
    (x : Complex.RegularShiftLocus f m δ) (y : Complex.RegularShiftLocus f n κ) :
    ShiftDiffOp.evalHom (higherRuijsenaarsOp f m δ κ r) (fun x' ↦ dualCauchyKernel f x'.1 y.1) x =
      (-1 : ℂ) ^ r *
        ShiftDiffOp.evalHom (ruijsenaarsOp f n κ δ r) (fun y' ↦ dualCauchyKernel f x.1 y'.1) y := by
  rw [evalHom_higherRuijsenaarsOp_apply, evalHom_ruijsenaarsOp_apply]
  simp_rw [ruijsenaarsCoeff_apply, shiftPoint_def]
  let lhsFn : (Fin n → ℂ) → ℂ := fun y' ↦ ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag r,
    higherCoeff f δ κ μ x * dualCauchyKernel f (fun i ↦ x.1 i + (μ i : ℂ) * δ) y'
  let rhsFn : (Fin n → ℂ) → ℂ := fun y' ↦ (-1 : ℂ) ^ r *
    ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      (∏ k ∈ K, ∏ l ∈ Finset.univ \ K, f (y' k - y' l + δ) / f (y' k - y' l)) *
        dualCauchyKernel f x.1 (fun k ↦ y' k + (indicatorVec K k : ℂ) * κ)
  change lhsFn y.1 = rhsFn y.1
  have hxδ (i j : Fin m) (s : ℕ) (hs : s < r) : f (x.1 i - x.1 j + ((s : ℂ) + 1) * δ) ≠ 0 := by
    by_cases hij : i = j
    · subst hij; simpa [sub_self, zero_add] using hδ (s + 1) (Nat.succ_pos s) (Nat.succ_le_of_lt hs)
    · simpa [Int.cast_add, Int.cast_natCast, Int.cast_one] using x.2 i j hij (s + 1)
  let U : Set (Fin n → ℂ) := {y' | (∀ k l : Fin n, k ≠ l → f (y' k - y' l) ≠ 0) ∧
    (∀ k l : Fin n, k ≠ l → ∀ s < r, f (y' l - y' k + ((s : ℂ) + 1) * δ) ≠ 0) ∧
    (∀ i : Fin m, ∀ k : Fin n, f (x.1 i - y' k) ≠ 0) ∧
    (∀ i : Fin m, ∀ k : Fin n, ∀ s < r, f (x.1 i - y' k + (s : ℂ) * δ) ≠ 0)}
  have hEqOn : ∀ y' ∈ U, lhsFn y' = rhsFn y' := by
    rintro y' ⟨hy1, hy2, hy3, hy4⟩
    have hyδ' (k l : Fin n) (s : ℕ) (hs : s < r) : f (y' l - y' k + ((s : ℂ) + 1) * δ) ≠ 0 := by
      by_cases hkl : k = l
      · subst hkl
        simpa [sub_self, zero_add] using hδ (s + 1) (Nat.succ_pos s) (Nat.succ_le_of_lt hs)
      · exact hy2 k l hkl s hs
    have hrat := congrArg (· * dualCauchyKernel f x.1 y')
      (kajiharaNoumi_dualCauchy_ratio_eq hf r (x := x.1) (y := y') hbal
        (fun i j hij ↦ by simpa using x.2 i j hij 0) hxδ hy1 hyδ' hy3 hy4)
    refine Eq.trans ?_ (Eq.trans hrat ?_)
    · simp only [lhsFn, Finset.sum_mul, higherCoeff_apply, dualCauchyKernel_apply]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      conv_rhs => rw [mul_assoc]
      congr 1; rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [show x.1 i + (μ i : ℂ) * δ - y' k = x.1 i - y' k + (μ i : ℂ) * δ by ring,
        div_mul_cancel₀ _ (hy3 i k)]
    · simp only [rhsFn, mul_assoc, Finset.sum_mul, dualCauchyKernel_apply]
      congr 1; refine Finset.sum_congr rfl fun K _ ↦ ?_; congr 1
      rw [Finset.prod_comm (s := K), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hK_ite : (∏ k ∈ K, f (x.1 i - y' k - κ) / f (x.1 i - y' k)) =
          ∏ k : Fin n, if k ∈ K then f (x.1 i - y' k - κ) / f (x.1 i - y' k) else 1 := by
        rw [← Finset.prod_subset (Finset.subset_univ K)]
        · exact Finset.prod_congr rfl fun k hk ↦ (ite_eq_left hk).symm
        · intro k _ hk; exact ite_eq_right hk
      rw [hK_ite, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hk : k ∈ K
      · rw [ite_eq_left hk, indicatorVec_apply_of_mem hk, Nat.cast_one, one_mul,
          show x.1 i - (y' k + κ) = x.1 i - y' k - κ by ring, div_mul_cancel₀ _ (hy3 i k)]
      · rw [ite_eq_right hk, indicatorVec_apply_of_notMem hk, Nat.cast_zero, zero_mul, add_zero,
          one_mul]
  have hf_cont : Continuous f := hf.differentiable.continuous
  have hcont_lhs : ContinuousAt lhsFn y.1 := by
    refine tendsto_finsetSum _ fun μ _ ↦ continuousAt_const.mul ?_
    rw [dualCauchyKernel_def]
    exact tendsto_finsetProd _ fun _ _ ↦ tendsto_finsetProd _ fun k _ ↦
      hf_cont.continuousAt.comp ((continuous_const.sub (continuous_apply k)).continuousAt)
  have hcont_rhs : ContinuousAt rhsFn y.1 := by
    refine continuousAt_const.mul (tendsto_finsetSum _ fun K _ ↦ ContinuousAt.mul ?_ ?_)
    · refine tendsto_finsetProd _ fun k hk ↦ tendsto_finsetProd _ fun l hl ↦ ContinuousAt.div
        (hf_cont.continuousAt.comp
          ((((continuous_apply k).sub (continuous_apply l)).add continuous_const).continuousAt))
        (hf_cont.continuousAt.comp (((continuous_apply k).sub (continuous_apply l)).continuousAt))
        (by simpa using y.2 k l (fun h ↦ (Finset.mem_sdiff.mp hl).2 (h ▸ hk)) 0)
    · simp_rw [dualCauchyKernel_apply]
      exact tendsto_finsetProd _ fun _ _ ↦ tendsto_finsetProd _ fun k _ ↦ hf_cont.continuousAt.comp
        ((continuous_const.sub ((continuous_apply k).add continuous_const)).continuousAt)
  have hnebot : (nhdsWithin y.1 U).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_dualCauchy_generic_y hf r x.1 δ y.1)
  exact tendsto_nhds_unique (hcont_lhs.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.Eventually.mono (eventually_nhdsWithin_of_forall fun _ hy' ↦ hEqOn _ hy')
        fun _ h ↦ h.symm))

/-! ### 4. Concrete meromorphic and elliptic witnesses -/

/-- Euler's gamma function `Complex.Gamma` is a meromorphic Hirota gamma function for the rational
Hirota function `id : ℂ → ℂ` with shift step $\delta = 1$. -/
theorem isMeromorphicHirotaGamma_gamma :
    IsMeromorphicHirotaGamma (id : ℂ → ℂ) 1 Complex.Gamma := by
  refine ⟨MeromorphicNFOn.Gamma, ⟨1, by simp⟩, mem_codiscrete.mpr fun z ↦ ?_⟩
  rw [Filter.disjoint_principal_right, compl_compl]
  by_cases hz : z = 0
  · subst hz; filter_upwards [self_mem_nhdsWithin] with w hw; exact Complex.Gamma_add_one w hw
  · filter_upwards [nhdsWithin_le_nhds (compl_singleton_mem_nhds hz)] with w hw
    exact Complex.Gamma_add_one w hw

/-- Concrete two-variable rational Cauchy kernel witness on `Complex.Gamma`: at $n = 2$,
$\delta = 1$, $\kappa = 1 / 5$, $x = (1, 4 / 3)$, and $y = (2, 7 / 3)$, both the first-order
Ruijsenaars and the higher-order Noumi--Sano intertwining identities hold simultaneously for every
order $r \in \mathbb{N}$. -/
theorem cauchyKernel_gamma_witness (r : ℕ) :
    let x₀ : Fin 2 → ℂ := ![1, 4 / 3]
    let y₀ : Fin 2 → ℂ := ![2, 7 / 3]
    ∃ (hx : x₀ ∈ Complex.RegularShiftLocus (id : ℂ → ℂ) 2 1)
      (hy : y₀ ∈ Complex.RegularShiftLocus (id : ℂ → ℂ) 2 1),
      ShiftDiffOp.evalHom (ruijsenaarsOp (id : ℂ → ℂ) 2 1 (1 / 5) r)
          (fun x' ↦ cauchyKernel Complex.Gamma (1 / 5) x'.1 y₀) ⟨x₀, hx⟩ =
        ShiftDiffOp.evalHom (ruijsenaarsOp (id : ℂ → ℂ) 2 1 (1 / 5) r)
          (fun y' ↦ cauchyKernel Complex.Gamma (1 / 5) x₀ y'.1) ⟨y₀, hy⟩ ∧
      ShiftDiffOp.evalHom (higherRuijsenaarsOp (id : ℂ → ℂ) 2 1 (1 / 5) r)
          (fun x' ↦ cauchyKernel Complex.Gamma (1 / 5) x'.1 y₀) ⟨x₀, hx⟩ =
        ShiftDiffOp.evalHom (higherRuijsenaarsOp (id : ℂ → ℂ) 2 1 (1 / 5) r)
          (fun y' ↦ cauchyKernel Complex.Gamma (1 / 5) x₀ y'.1) ⟨y₀, hy⟩ := by
  have hnot_int (ε k : ℤ) (hε : ε = 1 ∨ ε = -1) (h0 : (ε : ℂ) / 3 + (k : ℂ) * 1 = 0) : False := by
    have hmul : (ε : ℂ) + 3 * (k : ℂ) = 0 := by linear_combination 3 * h0
    have hint : ε + 3 * k = 0 := by exact_mod_cast hmul
    omega
  have hx : (![1, 4 / 3] : Fin 2 → ℂ) ∈ Complex.RegularShiftLocus (id : ℂ → ℂ) 2 1 := by
    intro i j hij k; fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · rw [id_eq, Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, show (1 : ℂ) - 4 / 3 = (-1 : ℤ) / 3 by norm_num]
      exact hnot_int (-1) k (Or.inr rfl)
    · rw [id_eq, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
        Matrix.cons_val_zero, show (4 / 3 : ℂ) - 1 = (1 : ℤ) / 3 by norm_num]
      exact hnot_int 1 k (Or.inl rfl)
    · exact (hij rfl).elim
  have hy : (![2, 7 / 3] : Fin 2 → ℂ) ∈ Complex.RegularShiftLocus (id : ℂ → ℂ) 2 1 := by
    intro i j hij k; fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · rw [id_eq, Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, show (2 : ℂ) - 7 / 3 = (-1 : ℤ) / 3 by norm_num]
      exact hnot_int (-1) k (Or.inr rfl)
    · rw [id_eq, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
        Matrix.cons_val_zero, show (7 / 3 : ℂ) - 2 = (1 : ℤ) / 3 by norm_num]
      exact hnot_int 1 k (Or.inl rfl)
    · exact (hij rfl).elim
  have hre_pos (i k : Fin 2) : 0 < ((![1, 4 / 3] : Fin 2 → ℂ) i + (![2, 7 / 3] : Fin 2 → ℂ) k).re :=
    by fin_cases i <;> fin_cases k <;> norm_num
  have hGxy (i k : Fin 2) :
      AnalyticAt ℂ Complex.Gamma ((![1, 4 / 3] : Fin 2 → ℂ) i + (![2, 7 / 3] : Fin 2 → ℂ) k) :=
    isMeromorphicHirotaGamma_gamma.analyticAt_of_ne_zero
      (Complex.Gamma_ne_zero_of_re_pos (hre_pos i k))
  have hGxyκ (i k : Fin 2) :
      Complex.Gamma ((![1, 4 / 3] : Fin 2 → ℂ) i + (![2, 7 / 3] : Fin 2 → ℂ) k + 1 / 5) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by have := hre_pos i k; norm_num at this ⊢; linarith)
  have hfxyκ_s (i k : Fin 2) (s : ℕ) :
      ((![1, 4 / 3] : Fin 2 → ℂ) i + (![2, 7 / 3] : Fin 2 → ℂ) k + 1 / 5 + (s : ℂ) * 1) ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0
    have hp := hre_pos i k; rw [Complex.add_re] at hp
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re, Complex.natCast_re,
      mul_one, Complex.zero_re] at hre
    linarith
  exact ⟨hx, hy,
    ruijsenaarsOp_cauchyKernel_eq Complex.isHirotaEntire_id isMeromorphicHirotaGamma_gamma
      (1 / 5) r ⟨_, hx⟩ ⟨_, hy⟩ hGxy hGxyκ (fun i k ↦ by simpa using hfxyκ_s i k 0),
    higherRuijsenaarsOp_cauchyKernel_eq Complex.isHirotaEntire_id isMeromorphicHirotaGamma_gamma
      (1 / 5) r (fun s hs1 _ ↦ by simp [Nat.pos_iff_ne_zero.mp hs1])
      ⟨_, hx⟩ ⟨_, hy⟩ hGxy hGxyκ (fun i k s _ ↦ hfxyκ_s i k s)⟩

/-- Concrete two-variable elliptic dual Cauchy kernel witness on the Jacobi odd theta function
`UpperHalfPlane.I.jacobiOddTheta` at $m = n = 2$, $r = 1$, $\delta = 1 / 5$, $\kappa = -1 / 5$,
$x = (0, i / 3)$, and $y = (1 / 7, 1 / 7 + i / 4)$. -/
theorem dualCauchyKernel_jacobiOddTheta_witness :
    let f : ℂ → ℂ := UpperHalfPlane.I.jacobiOddTheta
    let x₀ : Fin 2 → ℂ := ![0, Complex.I / 3]
    let y₀ : Fin 2 → ℂ := ![1 / 7, 1 / 7 + Complex.I / 4]
    ∃ (hx : x₀ ∈ Complex.RegularShiftLocus f 2 (1 / 5))
      (hy : y₀ ∈ Complex.RegularShiftLocus f 2 (-1 / 5)),
      ShiftDiffOp.evalHom (higherRuijsenaarsOp f 2 (1 / 5) (-1 / 5) 1)
          (fun x' ↦ dualCauchyKernel f x'.1 y₀) ⟨x₀, hx⟩ =
        (-1 : ℂ) ^ (1 : ℕ) *
          ShiftDiffOp.evalHom (ruijsenaarsOp f 2 (-1 / 5) (1 / 5) 1)
            (fun y' ↦ dualCauchyKernel f x₀ y'.1) ⟨y₀, hy⟩ := by
  let f : ℂ → ℂ := UpperHalfPlane.I.jacobiOddTheta
  have him_notMem (z : ℂ) (hz : ∀ a : ℤ, z.im ≠ a) : f z ≠ 0 := by
    intro h0; rw [UpperHalfPlane.jacobiOddTheta_eq_zero_iff, PeriodPair.mem_lattice] at h0
    obtain ⟨a, _, hab⟩ := h0; have him := congrArg Complex.im hab
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, UpperHalfPlane.coe_I,
      mul_one, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.I_im, Complex.intCast_im,
      Complex.I_re, mul_zero, add_zero] at him
    exact hz a him.symm
  have hx : (![0, Complex.I / 3] : Fin 2 → ℂ) ∈ Complex.RegularShiftLocus f 2 (1 / 5) := by
    intro i j hij k; refine him_notMem _ fun a ha ↦ ?_; fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at ha
      norm_num [Complex.div_ofNat_im] at ha
      have : 3 * a = -1 := by exact_mod_cast (by linarith : (3 : ℝ) * a = -1)
      omega
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Matrix.cons_val_zero] at ha
      norm_num [Complex.div_ofNat_im] at ha
      have : 3 * a = 1 := by exact_mod_cast (by linarith : (3 : ℝ) * a = 1)
      omega
    · exact hij rfl
  have hy : (![1 / 7, 1 / 7 + Complex.I / 4] : Fin 2 → ℂ) ∈
      Complex.RegularShiftLocus f 2 (-1 / 5) := by
    intro i j hij k; refine him_notMem _ fun a ha ↦ ?_; fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at ha
      norm_num [Complex.div_ofNat_im] at ha
      have : 4 * a = -1 := by exact_mod_cast (by linarith : (4 : ℝ) * a = -1)
      omega
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Matrix.cons_val_zero] at ha
      norm_num [Complex.div_ofNat_im] at ha
      have : 4 * a = 1 := by exact_mod_cast (by linarith : (4 : ℝ) * a = 1)
      omega
    · exact hij rfl
  have hδ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ 1) : f ((s : ℂ) * (1 / 5)) ≠ 0 := by
    obtain rfl : s = 1 := by omega
    intro h0; rw [UpperHalfPlane.jacobiOddTheta_eq_zero_iff, PeriodPair.mem_lattice] at h0
    obtain ⟨a, b, hab⟩ := h0; have him := congrArg Complex.im hab
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, UpperHalfPlane.coe_I,
      mul_one, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.I_im, Complex.intCast_im,
      Complex.I_re, mul_zero, add_zero] at him
    norm_num at him; obtain rfl : a = 0 := by exact_mod_cast him
    have hre := congrArg Complex.re hab
    simp only [Int.cast_zero, zero_mul, zero_add, UpperHalfPlane.periodPair_ω₂, mul_one,
      Complex.intCast_re] at hre
    norm_num at hre
    have : 5 * b = 1 := by exact_mod_cast (by linarith : (5 : ℝ) * b = 1)
    omega
  exact ⟨hx, hy, higherRuijsenaarsOp_dualCauchyKernel_eq
    (Complex.isHirotaEntire_jacobiOddTheta UpperHalfPlane.I) (by norm_num) 1 hδ ⟨_, hx⟩ ⟨_, hy⟩⟩

end Papers.arxiv_2012_03135
