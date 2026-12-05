module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makrand A Khanwale, Kumar Saurabh, Milinda
   Fernando, Victor M. Calo, James A. Rossmanith, Hari Sundar, Baskar Ganapathysubramanian, "A
   fully-coupled framework for solving Cahn-Hilliard Navier-Stokes equations: Second-order,
   energy-stable numerical methods on adaptive octree based meshes", arXiv:2009.06628,
   https://arxiv.org/abs/2009.06628, DOI: https://doi.org/10.1016/j.cpc.2022.108501. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_06628.Defs

import PaperLib.Analysis.Sobolev.BallPoincareSobolev
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.Symmetry

/-!
# Sobolev Calculus, Skew-Symmetry, and Forcing Identities

Establishes the Sobolev calculus tools needed for the Crank--Nicolson Cahn--Hilliard
Navier--Stokes energy stability proof under standard Lean axioms:

* Integration by parts between `W1p0 volume Ω 2` and `W1p volume Ω 2`, divergence integration by
  parts on `SobolevH10Vec Ω`, and strong vanishing of `sobolevDivH10L` from weak solenoidality.
* Closure of `W1p volume Ω 2 ∩ L^∞(Ω)` under products and the polynomial double-well free energy
  `ψ(φ) = (1/4)(φ² - 1)²`, plus `W1p` membership of `‖v‖²` and the vertical coordinate `y`.
* Skew-symmetry of the divergence-form advection trilinear form (`rem:skew-symmetry`,
  `eqn:trilinear_zero_vel` and `eqn:trilinear_zero_massflux`).
* The gradient-norm identity (`prop:forcing_aside`, with the corrected free/summed index order)
  in both weak `H²` (`forcing_aside_sobolev`) and classical `C²` (`forcing_aside_contDiff`) forms.
-/

public section

noncomputable section

namespace Papers.arxiv_2009_06628

open Bornology Filter MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped Distributions ENNReal Gradient InnerProductSpace

/-! ### Private `L²` and `MemLp` helpers -/

private lemma l2Inner_lp_eq_inner {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (a b : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    l2Inner Ω a b = ⟪a, b⟫_ℝ := by
  rw [l2Inner_def, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma memLp_two_mul_of_memLp_top {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ f x * g x) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  hf.mul (r := 2) hg

private lemma memLp_top_mul_of_memLp_top {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : MemLp g ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ f x * g x) ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  hf.mul (r := ∞) hg

private lemma integrable_mul_of_memLp_two {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ f x * g x) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  exact hf.integrable_mul hg

private lemma lp_coeFn_finset_sum {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (∑ i ∈ s, f i : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x =
        ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
      with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hsum]

/-! ### Integration by parts (`W1p0` × `W1p`) and weak solenoidality -/

private lemma w1p0_ibp_testFunction {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, ℝ)) (f : W1p volume Ω 2) (i : Fin d) :
    l2Inner Ω (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)) (w1pPartialDerivL i f) =
      -l2Inner Ω (w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 φ)) (W1p.value f) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  have hwd : HasWeakLineDerivOn volume Ω (W1p.value f)
      (fun x ↦ innerSL ℝ (W1p.gradient f x) e) e :=
    (W1p.hasWeakFDerivOn f).hasWeakLineDerivOn e
  have hibp := hwd.integral_lineDeriv_smul_eq_neg_integral_smul φ
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (Ω := Ω) φ e,
    ← setIntegral_smul_eq_integral_smul (Ω := Ω) φ] at hibp
  have hlhs :
      l2Inner Ω (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)) (w1pPartialDerivL i f) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • innerSL ℝ (W1p.gradient f x) e := by
    rw [l2Inner_def]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ,
      w1pPartialDerivL_apply_ae i f] with x hφx hfx
    rw [hφx, hfx, innerSL_apply_apply, smul_eq_mul]
  have hrhs :
      l2Inner Ω (w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 φ)) (W1p.value f) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x e • W1p.value f x := by
    rw [l2Inner_def]
    refine integral_congr_ae ?_
    filter_upwards [w1pPartialDerivL_apply_ae i (W1p.ofTestFunctionₗ volume Ω 2 φ),
      gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hdx hgx
    rw [W1p.gradient_ofTestFunctionₗ] at hdx
    rw [hdx, hgx, smul_eq_mul]
    have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x :=
      φ.contDiff.differentiable (by simp) x
    have hgrad : ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, e⟫_ℝ =
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x e := by
      rw [hdiff.hasGradientAt.hasFDerivAt.hasLineDerivAt e |>.lineDeriv]
      simp only [InnerProductSpace.toDual_apply_apply]
    rw [hgrad]
  rw [hlhs, hrhs]
  linarith

/-- Integration by parts between `W1p0 volume Ω 2` and `W1p volume Ω 2` along coordinate `i`. -/
theorem w1p0_ibp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : W1p0 volume Ω 2} {f : W1p volume Ω 2} (i : Fin d) :
    l2Inner Ω (W1p.value (u : W1p volume Ω 2)) (w1pPartialDerivL i f) =
      -l2Inner Ω (w1pPartialDerivL i (u : W1p volume Ω 2)) (W1p.value f) := by
  let S : Set (W1p volume Ω 2) :=
    {v | ⟪W1p.valueL (mu := volume) (Omega := Ω) (p := 2) v, w1pPartialDerivL i f⟫_ℝ =
      -⟪w1pPartialDerivL i v, W1p.value f⟫_ℝ}
  have hS_closed : IsClosed S :=
    isClosed_eq
      ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.inner continuous_const)
      ((w1pPartialDerivL i).continuous.inner continuous_const).neg
  have hS_test : ∀ φ : 𝓓(Ω, ℝ), W1p.ofTestFunctionₗ volume Ω 2 φ ∈ S := fun φ ↦ by
    change ⟪W1p.valueL (mu := volume) (Omega := Ω) (p := 2)
        (W1p.ofTestFunctionₗ volume Ω 2 φ), w1pPartialDerivL i f⟫_ℝ =
      -⟪w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 φ), W1p.value f⟫_ℝ
    rw [W1p.valueL_apply, ← l2Inner_lp_eq_inner, ← l2Inner_lp_eq_inner]
    exact w1p0_ibp_testFunction φ f i
  have hu : (u : W1p volume Ω 2) ∈ S :=
    w1p0Submodule_subset_of_isClosed hS_closed hS_test u.2
  change ⟪W1p.valueL (mu := volume) (Omega := Ω) (p := 2) (u : W1p volume Ω 2),
      w1pPartialDerivL i f⟫_ℝ =
    -⟪w1pPartialDerivL i (u : W1p volume Ω 2), W1p.value f⟫_ℝ at hu
  rw [W1p.valueL_apply] at hu
  rw [l2Inner_lp_eq_inner, l2Inner_lp_eq_inner]
  exact hu

/-- Divergence integration by parts for `v ∈ H₀¹(Ω)^d` and `f ∈ H¹(Ω)`. -/
theorem sobolevH10Vec_div_ibp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v : SobolevH10Vec Ω) (f : W1p volume Ω 2) :
    ∑ i : Fin d, l2Inner Ω (W1p.value (v i : W1p volume Ω 2)) (w1pPartialDerivL i f) =
      -l2Inner Ω (sobolevDivH10L v) (W1p.value f) := by
  have hsum :
      ∑ i : Fin d, l2Inner Ω (W1p.value (v i : W1p volume Ω 2)) (w1pPartialDerivL i f) =
        -∑ i : Fin d, ⟪w1pPartialDerivL i (v i : W1p volume Ω 2), W1p.value f⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [w1p0_ibp (u := v i) (f := f) i, l2Inner_lp_eq_inner]
  rw [hsum, l2Inner_lp_eq_inner, sobolevDivH10L_apply, sobolevDivL_apply, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sobolevH10VecInclL_apply]

/-- Weak solenoidality against all `H¹(Ω)` test functions implies `sobolevDivH10L v = 0` in
`L²(Ω)`. -/
theorem sobolevDivH10L_eq_zero_of_weak_solenoidal {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {v : SobolevH10Vec Ω}
    (h : ∀ q : W1p volume Ω 2, l2Inner Ω (W1p.value q) (sobolevDivH10L v) = 0) :
    sobolevDivH10L v = 0 := by
  have hdense : DenseRange (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
    W1p0.denseRange_valueL_two
  have hzero :
      ∀ g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        ⟪g, sobolevDivH10L v⟫_ℝ = 0 := by
    have heq : (fun g ↦ ⟪g, sobolevDivH10L v⟫_ℝ) = (fun _ ↦ (0 : ℝ)) := by
      refine hdense.equalizer (continuous_id.inner continuous_const) continuous_const ?_
      funext u
      simp only [Function.comp_apply, W1p0.valueL_apply, ← l2Inner_lp_eq_inner]
      exact h (u : W1p volume Ω 2)
    intro g
    exact congrFun heq g
  exact inner_self_eq_zero.mp (hzero (sobolevDivH10L v))

/-- The Crank--Nicolson midpoint velocity is strongly divergence-free whenever both endpoint
velocities are weakly solenoidal. -/
theorem sobolevDivH10L_timeAvg_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {v_k v_k1 : SobolevH10Vec Ω}
    (hk : ∀ q : W1p volume Ω 2, l2Inner Ω (W1p.value q) (sobolevDivH10L v_k) = 0)
    (hk1 : ∀ q : W1p volume Ω 2, l2Inner Ω (W1p.value q) (sobolevDivH10L v_k1) = 0) :
    sobolevDivH10L (timeAvg v_k v_k1) = 0 := by
  rw [timeAvg_def, map_smul, map_add,
    sobolevDivH10L_eq_zero_of_weak_solenoidal hk,
    sobolevDivH10L_eq_zero_of_weak_solenoidal hk1, add_zero, smul_zero]

/-- For a divergence-free `v ∈ H₀¹(Ω)^d`, the advection-gradient pairing `∑ᵢ (vᵢ, ∂ᵢ f)` vanishes
for every `f ∈ H¹(Ω)`. -/
theorem sobolevH10Vec_div_zero_ibp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {v : SobolevH10Vec Ω} (hv : sobolevDivH10L v = 0) (f : W1p volume Ω 2) :
    ∑ i : Fin d, l2Inner Ω (W1p.value (v i : W1p volume Ω 2)) (w1pPartialDerivL i f) = 0 := by
  rw [sobolevH10Vec_div_ibp, hv, l2Inner_lp_eq_inner, inner_zero_left, neg_zero]

/-! ### Products, polynomial chain rule, `velSqNorm`, and `yCoord` in `W1p volume Ω 2` -/

/-- Product rule in `W1p volume Ω 2 ∩ L^∞(Ω)`: the pointwise product of two essentially bounded
`H¹(Ω)` functions belongs to `H¹(Ω)` with weak partial derivatives obeying the Leibniz rule. -/
theorem exists_w1p_mul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u v : W1p volume Ω 2} (hu : IsBoundedW1p u) (hv : IsBoundedW1p v) :
    ∃ uv : W1p volume Ω 2,
      (W1p.value uv =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ W1p.value u x * W1p.value v x) ∧
      ∀ i : Fin d,
        w1pPartialDerivL i uv =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ W1p.value u x * w1pPartialDerivL i v x +
            W1p.value v x * w1pPartialDerivL i u x := by
  rw [isBoundedW1p_iff] at hu hv
  have hval_mem :
      MemLp (fun x ↦ W1p.value u x * W1p.value v x) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    memLp_two_mul_of_memLp_top hu (Lp.memLp (W1p.value v))
  have hgrad_mem :
      MemLp (fun x ↦ W1p.value u x • W1p.gradient v x + W1p.value v x • W1p.gradient u x) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hu.smul (r := 2) (Lp.memLp (W1p.gradient v))).add
      (hv.smul (r := 2) (Lp.memLp (W1p.gradient u)))
  let uv : W1p volume Ω 2 :=
    W1p.mk (hval_mem.toLp _) (hgrad_mem.toLp _) <|
      ((W1p.hasWeakFDerivOn_mul_of_w12 u v).congr_ae hval_mem.coeFn_toLp.symm).congr_ae_deriv
        (hgrad_mem.coeFn_toLp.mono fun _ hx ↦ congrArg (innerSL ℝ) hx.symm)
  refine ⟨uv, ?_, fun i ↦ ?_⟩
  · dsimp only [uv]
    rw [W1p.value_mk]
    exact hval_mem.coeFn_toLp
  · filter_upwards [w1pPartialDerivL_apply_ae i uv, hgrad_mem.coeFn_toLp,
      w1pPartialDerivL_apply_ae i v, w1pPartialDerivL_apply_ae i u] with x hduv hg hdv hdu
    have hgrad_mk : W1p.gradient uv = hgrad_mem.toLp _ := W1p.gradient_mk _ _ _
    rw [hduv, hgrad_mk, hg, inner_add_left, inner_smul_left, inner_smul_left,
      conj_trivial, conj_trivial, hdv, hdu]

/-- Double-well polynomial chain rule in `H¹(Ω)`: for an essentially bounded `φ ∈ H¹(Ω)` on a
bounded open domain `Ω`, `ψ(φ) = (1/4)(φ² - 1)²` belongs to `H¹(Ω)` with weak partial derivatives
`ψ'(φ) ∂ᵢ φ`. -/
theorem exists_w1p_freeEnergy {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : W1p volume Ω 2} (hφ : IsBoundedW1p φ) :
    ∃ ψφ : W1p volume Ω 2,
      (W1p.value ψφ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ freeEnergy (W1p.value φ x)) ∧
      ∀ i : Fin d,
        w1pPartialDerivL i ψφ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ freeEnergyDeriv (W1p.value φ x) * w1pPartialDerivL i φ x := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := hΩ.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  obtain ⟨φ2, hφ2_val, hφ2_grad⟩ := exists_w1p_mul hφ hφ
  have hφ_top :
      MemLp (W1p.value φ) ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isBoundedW1p_iff φ).mp hφ
  have hφ2_bdd : IsBoundedW1p φ2 :=
    (isBoundedW1p_iff φ2).mpr ((memLp_top_mul_of_memLp_top hφ_top hφ_top).ae_eq hφ2_val.symm)
  let c1 : W1p volume Ω 2 := constW1p hfin 1
  have hc1_val :
      W1p.value c1 =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (1 : ℝ) :=
    value_constW1p_ae hfin 1
  have hc1_top :
      MemLp (W1p.value c1) ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_const (1 : ℝ)).ae_eq hc1_val.symm
  let w : W1p volume Ω 2 := φ2 - c1
  have hw_val :
      W1p.value w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ (W1p.value φ x) ^ 2 - 1 := by
    filter_upwards [W1p.value_sub_ae φ2 c1, hφ2_val, hc1_val] with x hsub h2 h1
    rw [hsub, Pi.sub_apply, h2, h1]; ring
  have hw_bdd : IsBoundedW1p w := by
    rw [isBoundedW1p_iff]
    exact (((isBoundedW1p_iff φ2).mp hφ2_bdd).sub hc1_top).ae_eq (W1p.value_sub_ae φ2 c1).symm
  have hw_grad : ∀ i : Fin d,
      w1pPartialDerivL i w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ 2 * W1p.value φ x * w1pPartialDerivL i φ x := fun i ↦ by
    have hsub : w1pPartialDerivL i w = w1pPartialDerivL i φ2 := by
      dsimp only [w]
      rw [map_sub, w1pPartialDerivL_constW1p, sub_zero]
    rw [hsub]
    filter_upwards [hφ2_grad i] with x hx
    rw [hx]; ring
  obtain ⟨w2, hw2_val, hw2_grad⟩ := exists_w1p_mul hw_bdd hw_bdd
  refine ⟨(1 / 4 : ℝ) • w2, ?_, fun i ↦ ?_⟩
  · filter_upwards [W1p.value_smul_ae (1 / 4 : ℝ) w2, hw2_val, hw_val] with x hsmul h2 hw'
    rw [hsmul, Pi.smul_apply, smul_eq_mul, h2, hw', freeEnergy_def]
    ring
  · have hsmul :
        w1pPartialDerivL i ((1 / 4 : ℝ) • w2) = (1 / 4 : ℝ) • w1pPartialDerivL i w2 :=
      map_smul (w1pPartialDerivL i) (1 / 4 : ℝ) w2
    rw [hsmul]
    filter_upwards [Lp.coeFn_smul (1 / 4 : ℝ) (w1pPartialDerivL i w2), hw2_grad i, hw_val,
      hw_grad i] with x hs h2 hw' hwg
    rw [hs, Pi.smul_apply, smul_eq_mul, h2, hw', hwg, freeEnergyDeriv_def]
    ring

/-- The squared Euclidean speed `‖v‖² = ∑ᵢ vᵢ²` of an essentially bounded `v ∈ H₀¹(Ω)^d` belongs
to `H¹(Ω)` with weak partial derivatives `2 ∑ᵢ vᵢ ∂ⱼ vᵢ`. -/
theorem exists_w1p_velSqNorm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {v : SobolevH10Vec Ω} (hv : ∀ i : Fin d, IsBoundedW1p (v i : W1p volume Ω 2)) :
    ∃ nv : W1p volume Ω 2,
      (W1p.value nv =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] velSqNorm v) ∧
      ∀ j : Fin d,
        w1pPartialDerivL j nv =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ 2 * ∑ i : Fin d,
            W1p.value (v i : W1p volume Ω 2) x *
              w1pPartialDerivL j (v i : W1p volume Ω 2) x := by
  choose sqW hsq_val hsq_grad using fun i : Fin d ↦ exists_w1p_mul (hv i) (hv i)
  refine ⟨∑ i : Fin d, sqW i, ?_, fun j ↦ ?_⟩
  · have hval_all :
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∀ i : Fin d, W1p.value (sqW i) x =
            W1p.value (v i : W1p volume Ω 2) x * W1p.value (v i : W1p volume Ω 2) x :=
      ae_all_iff.mpr hsq_val
    filter_upwards [W1p.value_finsetSum_ae Finset.univ sqW, hval_all] with x hsum hall
    rw [hsum, velSqNorm_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hall i, sq]
  · have hgrad_all :
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∀ i : Fin d, w1pPartialDerivL j (sqW i) x =
            W1p.value (v i : W1p volume Ω 2) x * w1pPartialDerivL j (v i : W1p volume Ω 2) x +
              W1p.value (v i : W1p volume Ω 2) x * w1pPartialDerivL j (v i : W1p volume Ω 2) x :=
      ae_all_iff.mpr (fun i ↦ hsq_grad i j)
    rw [map_sum]
    filter_upwards [lp_coeFn_finset_sum Finset.univ (fun i ↦ w1pPartialDerivL j (sqW i)),
      hgrad_all] with x hsum hall
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hall i]; ring

/-- On a bounded open domain `Ω`, the vertical coordinate `y(x) = x₁` belongs to `H¹(Ω)` with
constant weak gradient `-ĝ` (`gravityVec`). -/
theorem exists_w1p_yCoord {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 1 < d) (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ yW : W1p volume Ω 2,
      (W1p.value yW =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] yCoord hd) ∧
      ∀ i : Fin d,
        w1pPartialDerivL i yW =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun _ ↦ -gravityVec hd i := by
  let e1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, hd⟩ (1 : ℝ)
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ e1
  obtain ⟨yW, hy_val, hy_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2) hΩ ℓ
  refine ⟨yW, ?_, fun i ↦ ?_⟩
  · filter_upwards [hy_val] with x hx
    rw [hx, yCoord_def]
    simp only [ℓ, e1, innerSL_apply_apply, EuclideanSpace.inner_single_left, one_mul, conj_trivial]
  · filter_upwards [w1pPartialDerivL_apply_ae i yW, hy_grad] with x hdx hgx
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ℓ = e1 := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
      ext w
      simp [ℓ, InnerProductSpace.toDual_apply_apply]
    rw [hdx, hgx, hdual, gravityVec_def]
    simp only [e1, EuclideanSpace.inner_single_left, one_mul, conj_trivial, PiLp.single_apply]
    by_cases h : i = ⟨1, hd⟩
    · subst h; simp
    · have hne : (⟨1, hd⟩ : Fin d) ≠ i := Ne.symm h
      simp [h, hne]

/-! ### Skew-symmetry of divergence-form advection (`rem:skew-symmetry`) -/

/-- Divergence-form advection trilinear form (`rem:skew-symmetry`, `appendix.tex:42-45`):
`b(F, v, w) = ∑ᵢ ∑ⱼ (Fⱼ ∂ⱼ vᵢ, wᵢ) + (1/2) ∑ᵢ ∑ⱼ (vᵢ ∂ⱼ Fⱼ, wᵢ)`. -/
def trilinearAdvection {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (F : Fin d → W1p volume Ω 2) (v w : SobolevH10Vec Ω) : ℝ :=
  (∑ i : Fin d, ∑ j : Fin d,
    l2Inner Ω
      (fun x ↦ W1p.value (F j) x * w1pPartialDerivL j (v i : W1p volume Ω 2) x)
      (W1p.value (w i : W1p volume Ω 2))) +
  (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
    l2Inner Ω
      (fun x ↦ W1p.value (v i : W1p volume Ω 2) x * w1pPartialDerivL j (F j) x)
      (W1p.value (w i : W1p volume Ω 2)))

lemma trilinearAdvection_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (F : Fin d → W1p volume Ω 2) (v w : SobolevH10Vec Ω) :
    trilinearAdvection F v w =
      (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω
          (fun x ↦ W1p.value (F j) x * w1pPartialDerivL j (v i : W1p volume Ω 2) x)
          (W1p.value (w i : W1p volume Ω 2))) +
      (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω
          (fun x ↦ W1p.value (v i : W1p volume Ω 2) x * w1pPartialDerivL j (F j) x)
          (W1p.value (w i : W1p volume Ω 2))) := by rfl

private lemma trilinearAdvection_term_eq_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {g : W1p volume Ω 2} {u w : W1p0 volume Ω 2} (j : Fin d)
    (hg : IsBoundedW1p g) (hu : IsBoundedW1p (u : W1p volume Ω 2))
    (hw : IsBoundedW1p (w : W1p volume Ω 2)) :
    l2Inner Ω (fun x ↦ W1p.value g x * w1pPartialDerivL j (u : W1p volume Ω 2) x)
        (W1p.value (w : W1p volume Ω 2)) +
      l2Inner Ω (fun x ↦ W1p.value g x * w1pPartialDerivL j (w : W1p volume Ω 2) x)
        (W1p.value (u : W1p volume Ω 2)) +
      l2Inner Ω (fun x ↦ W1p.value (u : W1p volume Ω 2) x * w1pPartialDerivL j g x)
        (W1p.value (w : W1p volume Ω 2)) = 0 := by
  let u1 : W1p volume Ω 2 := (u : W1p volume Ω 2)
  let w1 : W1p volume Ω 2 := (w : W1p volume Ω 2)
  obtain ⟨gu, hgu_val, hgu_grad⟩ := exists_w1p_mul hg hu
  have hibp := w1p0_ibp (u := w) (f := gu) j
  have hwtop := (isBoundedW1p_iff w1).mp hw
  have hint1 :
      Integrable (fun x ↦ W1p.value w1 x * (W1p.value g x * w1pPartialDerivL j u1 x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have h1 := memLp_two_mul_of_memLp_top hwtop (Lp.memLp (W1p.value g))
    exact (integrable_mul_of_memLp_two h1 (Lp.memLp (w1pPartialDerivL j u1))).congr
      (Eventually.of_forall fun _ ↦ mul_assoc _ _ _)
  have hint2 :
      Integrable (fun x ↦ W1p.value w1 x * (W1p.value u1 x * w1pPartialDerivL j g x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have h2 := memLp_two_mul_of_memLp_top hwtop (Lp.memLp (W1p.value u1))
    exact (integrable_mul_of_memLp_two h2 (Lp.memLp (w1pPartialDerivL j g))).congr
      (Eventually.of_forall fun _ ↦ mul_assoc _ _ _)
  have hlhs :
      l2Inner Ω (W1p.value w1) (w1pPartialDerivL j gu) =
        l2Inner Ω (fun x ↦ W1p.value g x * w1pPartialDerivL j u1 x) (W1p.value w1) +
        l2Inner Ω (fun x ↦ W1p.value u1 x * w1pPartialDerivL j g x) (W1p.value w1) := by
    simp only [l2Inner_def]
    have hcongr :
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            W1p.value w1 x * w1pPartialDerivL j gu x) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (W1p.value w1 x * (W1p.value g x * w1pPartialDerivL j u1 x) +
             W1p.value w1 x * (W1p.value u1 x * w1pPartialDerivL j g x)) := by
      refine integral_congr_ae ?_
      filter_upwards [hgu_grad j] with x hx
      rw [hx]
      ring
    exact hcongr.trans ((integral_add hint1 hint2).trans
      (congrArg₂ (· + ·)
        (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _))
        (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _))))
  have hrhs :
      l2Inner Ω (w1pPartialDerivL j w1) (W1p.value gu) =
        l2Inner Ω (fun x ↦ W1p.value g x * w1pPartialDerivL j w1 x) (W1p.value u1) := by
    simp only [l2Inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgu_val] with x hx
    rw [hx]
    ring
  change l2Inner Ω (W1p.value w1) (w1pPartialDerivL j gu) =
    -l2Inner Ω (w1pPartialDerivL j w1) (W1p.value gu) at hibp
  rw [hlhs, hrhs] at hibp
  linarith

/-- Skew-symmetry of the divergence-form advection trilinear form (`rem:skew-symmetry`):
`b(F, v, w) = -b(F, w, v)` for essentially bounded `F ∈ H¹(Ω)^d` and `v, w ∈ H₀¹(Ω)^d`. -/
theorem trilinearAdvection_skew {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {F : Fin d → W1p volume Ω 2} {v w : SobolevH10Vec Ω}
    (hF : ∀ j : Fin d, IsBoundedW1p (F j))
    (hv : ∀ i : Fin d, IsBoundedW1p (v i : W1p volume Ω 2))
    (hw : ∀ i : Fin d, IsBoundedW1p (w i : W1p volume Ω 2)) :
    trilinearAdvection F v w = -trilinearAdvection F w v := by
  have hsymm_div :
      (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω
          (fun x ↦ W1p.value (w i : W1p volume Ω 2) x * w1pPartialDerivL j (F j) x)
          (W1p.value (v i : W1p volume Ω 2))) =
      (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω
          (fun x ↦ W1p.value (v i : W1p volume Ω 2) x * w1pPartialDerivL j (F j) x)
          (W1p.value (w i : W1p volume Ω 2))) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [l2Inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_right_comm, mul_comm (W1p.value (w i : W1p volume Ω 2) x), mul_right_comm]
  have hsum :
      (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω
          (fun x ↦ W1p.value (F j) x * w1pPartialDerivL j (v i : W1p volume Ω 2) x)
          (W1p.value (w i : W1p volume Ω 2))) +
      (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω
          (fun x ↦ W1p.value (F j) x * w1pPartialDerivL j (w i : W1p volume Ω 2) x)
          (W1p.value (v i : W1p volume Ω 2))) +
      (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω
          (fun x ↦ W1p.value (v i : W1p volume Ω 2) x * w1pPartialDerivL j (F j) x)
          (W1p.value (w i : W1p volume Ω 2))) = 0 := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      trilinearAdvection_term_eq_zero j (hF j) (hv i) (hw i)
  rw [trilinearAdvection_def, trilinearAdvection_def, hsymm_div]
  linarith

/-- Vanishing of the diagonal divergence-form advection trilinear form
(`eqn:trilinear_zero_vel` & `eqn:trilinear_zero_massflux` in `rem:skew-symmetry`):
`b(F, v, v) = 0`. -/
theorem trilinearAdvection_self_eq_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {F : Fin d → W1p volume Ω 2} {v : SobolevH10Vec Ω}
    (hF : ∀ j : Fin d, IsBoundedW1p (F j))
    (hv : ∀ i : Fin d, IsBoundedW1p (v i : W1p volume Ω 2)) :
    trilinearAdvection F v v = 0 := by
  have hskew := trilinearAdvection_skew hF hv hv
  linarith

/-! ### Appendix Proposition 2 (`prop:forcing_aside`, repaired index order) -/

private lemma w1pPartialDerivL_comm_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : W1p volume Ω 2) (dφ : Fin d → W1p volume Ω 2)
    (hdφ : ∀ j : Fin d, W1p.value (dφ j) = w1pPartialDerivL j φ) (i j : Fin d) :
    w1pPartialDerivL j (dφ i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      w1pPartialDerivL i (dφ j) := by
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have h1 :
      HasWeakLineDerivOn volume Ω (fun x ↦ ⟪W1p.gradient φ x, ei⟫_ℝ)
        (fun x ↦ ⟪W1p.gradient (dφ i) x, ej⟫_ℝ) ej := by
    have h0 := (W1p.hasWeakFDerivOn (dφ i)).hasWeakLineDerivOn ej
    rw [hdφ i] at h0
    exact (h0.congr_ae (w1pPartialDerivL_apply_ae i φ)).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ rfl)
  have h1_comm :
      HasWeakLineDerivOn volume Ω (fun x ↦ ⟪W1p.gradient φ x, ej⟫_ℝ)
        (fun x ↦ ⟪W1p.gradient (dφ i) x, ej⟫_ℝ) ei :=
    W1p.hasWeakLineDerivOn_inner_gradient_comm h1
  have h2 :
      HasWeakLineDerivOn volume Ω (fun x ↦ ⟪W1p.gradient φ x, ej⟫_ℝ)
        (fun x ↦ ⟪W1p.gradient (dφ j) x, ei⟫_ℝ) ei := by
    have h0 := (W1p.hasWeakFDerivOn (dφ j)).hasWeakLineDerivOn ei
    rw [hdφ j] at h0
    exact (h0.congr_ae (w1pPartialDerivL_apply_ae j φ)).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [w1pPartialDerivL_apply_ae j (dφ i), w1pPartialDerivL_apply_ae i (dφ j),
    h1_comm.ae_eq h2] with x hji hij hcomm
  rw [hji, hij, hcomm]

/-- Weak `H²` form of Appendix Proposition 2 (`prop:forcing_aside`, `appendix.tex:6-13`, with the
repaired index order `∑ⱼ (∂ⱼ φ)(∂ⱼ ∂ᵢ φ) = (1/2) ∂ᵢ (‖∇φ‖²)`). -/
theorem forcing_aside_sobolev {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : W1p volume Ω 2) (dφ : Fin d → W1p volume Ω 2)
    (hdφ : ∀ j : Fin d, W1p.value (dφ j) = w1pPartialDerivL j φ)
    (hbdd : ∀ j : Fin d, IsBoundedW1p (dφ j)) :
    ∃ gSq : W1p volume Ω 2,
      (W1p.value gSq =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        phiGradSqNorm φ) ∧
      ∀ i : Fin d,
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∑ j : Fin d, w1pPartialDerivL j φ x * w1pPartialDerivL j (dφ i) x =
            (1 / 2 : ℝ) * w1pPartialDerivL i gSq x := by
  choose sqW hsq_val hsq_grad using fun j : Fin d ↦ exists_w1p_mul (hbdd j) (hbdd j)
  refine ⟨∑ j : Fin d, sqW j, ?_, fun i ↦ ?_⟩
  · have hval_all :
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∀ j : Fin d, W1p.value (sqW j) x =
            W1p.value (dφ j) x * W1p.value (dφ j) x :=
      ae_all_iff.mpr hsq_val
    filter_upwards [W1p.value_finsetSum_ae Finset.univ sqW, hval_all] with x hsum hall
    rw [hsum, phiGradSqNorm_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hall j, hdφ j, sq]
  · have hgrad_all :
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∀ j : Fin d, w1pPartialDerivL i (sqW j) x =
            W1p.value (dφ j) x * w1pPartialDerivL i (dφ j) x +
              W1p.value (dφ j) x * w1pPartialDerivL i (dφ j) x :=
      ae_all_iff.mpr (fun j ↦ hsq_grad j i)
    have hcomm_all :
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∀ j : Fin d, w1pPartialDerivL j (dφ i) x = w1pPartialDerivL i (dφ j) x :=
      ae_all_iff.mpr (fun j ↦ w1pPartialDerivL_comm_ae φ dφ hdφ i j)
    rw [map_sum]
    filter_upwards [lp_coeFn_finset_sum Finset.univ (fun j ↦ w1pPartialDerivL i (sqW j)),
      hgrad_all, hcomm_all] with x hsum hgrad hcomm
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hgrad j, hdφ j, hcomm j]
    ring

/-- Classical `C²` pointwise form of Appendix Proposition 2 (`prop:forcing_aside`, repaired index
order): `∑ⱼ (∂ⱼ φ)(∂ⱼ ∂ᵢ φ) = (1/2) ∂ᵢ (∑ⱼ (∂ⱼ φ)²)` at every `x ∈ Ω`. -/
theorem forcing_aside_contDiff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : Fin d) :
    ∑ j : Fin d,
      fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) *
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i (1 : ℝ))) x
          (EuclideanSpace.single j (1 : ℝ)) =
      (1 / 2 : ℝ) *
        fderiv ℝ (fun y ↦ ∑ j : Fin d, (fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) ^ 2) x
          (EuclideanSpace.single i (1 : ℝ)) := by
  have hφx : ContDiffAt ℝ 2 φ x := hφ.contDiffAt (Ω.isOpen.mem_nhds hx)
  have hsymm : IsSymmSndFDerivAt ℝ φ x := hφx.isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφx.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
  have hpartial : ∀ v : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun y ↦ fderiv ℝ φ y v) ((fderiv ℝ (fderiv ℝ φ) x).flip v) x := fun v ↦ by
    have hclm := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    convert hclm using 1
    ext w
    simp
  have hsq : ∀ j : Fin d,
      HasFDerivAt (fun y ↦ (fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) ^ 2)
        ((2 * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) •
          ((fderiv ℝ (fderiv ℝ φ) x).flip (EuclideanSpace.single j (1 : ℝ)))) x := fun j ↦ by
    have hp := (hpartial (EuclideanSpace.single j (1 : ℝ))).pow 2
    convert hp using 1
    ext w
    simp only [smul_apply, smul_eq_mul]
    ring
  have hsum :
      HasFDerivAt (fun y ↦ ∑ j : Fin d, (fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) ^ 2)
        (∑ j : Fin d, (2 * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) •
          ((fderiv ℝ (fderiv ℝ φ) x).flip (EuclideanSpace.single j (1 : ℝ)))) x :=
    HasFDerivAt.fun_sum fun j _ ↦ hsq j
  rw [hsum.fderiv, sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hpartial (EuclideanSpace.single i (1 : ℝ))).fderiv]
  simp only [smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hsymm.eq (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))]
  ring

end Papers.arxiv_2009_06628
