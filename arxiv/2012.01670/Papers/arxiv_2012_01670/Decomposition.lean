module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Guo Liu, "Kronecker theta function and
   a decomposition theorem for theta functions I", arXiv:2012.01670,
   https://arxiv.org/abs/2012.01670v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Papers.arxiv_2012_01670.KroneckerTheta

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quasi-Doubly Periodic Meromorphic Decomposition Theorems

This module formalizes in Lean under standard Lean axioms the residue-cancellation, meromorphic
normal-form extension, and Fourier uniqueness engine together with the two quasi-doubly periodic
meromorphic decomposition theorems (in terms of $K_y(z - a_k \mid \tau)$ and
$\theta_3(z + y - a_k \mid \tau) / \theta_1(z - a_k \mid \tau)$) from Zhi-Guo Liu, *Kronecker
theta function and a decomposition theorem for theta functions I* (`arXiv:2012.01670`).

## Main declarations

- `Papers.arxiv_2012_01670.differentiable_toMeromorphicNFOn_of_order_nonneg`,
  `Papers.arxiv_2012_01670.toMeromorphicNFOn_shift_affine`,
  `Papers.arxiv_2012_01670.eq_of_toMeromorphicNFOn_eq_zero`: meromorphic normal-form extension
  across removable singularities and affine lattice-shift transfer.
- `Papers.arxiv_2012_01670.kronecker_decomposition_codiscrete`,
  `Papers.arxiv_2012_01670.kronecker_decomposition_finset`,
  `Papers.arxiv_2012_01670.kronecker_decomposition`: meromorphic decomposition in terms of
  $K_y(z - a_k \mid \tau)$.
- `Papers.arxiv_2012_01670.theta3_meromorphic_decomposition_codiscrete`,
  `Papers.arxiv_2012_01670.theta3_meromorphic_decomposition_finset`,
  `Papers.arxiv_2012_01670.theta3_meromorphic_decomposition`: meromorphic decomposition in terms
  of $\theta_3(z + y - a_k \mid \tau) / \theta_1(z - a_k \mid \tau)$.

## Source correspondence

- `main.tex`, Sections 1 and 2:
  - Theorem (, , , lines 194--204 and
    , , , lines 279--322):
    `kronecker_decomposition_codiscrete`, `kronecker_decomposition_finset`,
    `kronecker_decomposition`.
  - Theorem (, , , lines 206--216 and
    323): `theta3_meromorphic_decomposition_codiscrete`,
    `theta3_meromorphic_decomposition_finset`, `theta3_meromorphic_decomposition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_01670

open scoped Topology

/-! ### 1. Residue Cancellation, Normal-Form Extension, and Fourier Uniqueness Engine -/

/-- Eventual equality on `Filter.codiscreteWithin Set.univ` implies eventual equality on every
punctured neighborhood `nhdsWithin z₀ {z₀}ᶜ`. -/
theorem eventuallyEq_nhdsNE_of_codiscreteWithin {f₁ f₂ : ℂ → ℂ}
    (h : f₁ =ᶠ[Filter.codiscreteWithin Set.univ] f₂) (z₀ : ℂ) :
    f₁ =ᶠ[nhdsWithin z₀ {z₀}ᶜ] f₂ := by
  have hmem := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp h) z₀ (Set.mem_univ z₀)
  rw [Set.compl_univ, Set.union_empty] at hmem
  exact Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hmem, fun _ hx ↦ hx⟩

private lemma tendsto_add_const_nhdsNE (z₀ c : ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ z + c) (nhdsWithin z₀ {z₀}ᶜ)
      (nhdsWithin (z₀ + c) {z₀ + c}ᶜ) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_id.add continuous_const).tendsto z₀ |>.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact fun h ↦ hz (add_right_cancel h)

private lemma meromorphicOrderAt_comp_add (f : ℂ → ℂ) (z₀ c : ℂ) :
    meromorphicOrderAt (fun z ↦ f (z + c)) z₀ = meromorphicOrderAt f (z₀ + c) := by
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ z + c) z₀ := analyticAt_id.add analyticAt_const
  have hg' : deriv (fun z : ℂ ↦ z + c) z₀ ≠ 0 := by simp
  exact meromorphicOrderAt_comp_of_deriv_ne_zero (f := f) hg hg'

/-- Lower bound on the meromorphic order of a finite sum of meromorphic functions. -/
theorem meromorphicOrderAt_sum_ge {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (z₀ : ℂ)
    {n : WithTop ℤ} (hn : n ≤ 0)
    (hF_mero : ∀ i ∈ s, MeromorphicAt (F i) z₀)
    (hF_ord : ∀ i ∈ s, n ≤ meromorphicOrderAt (F i) z₀) :
    n ≤ meromorphicOrderAt (fun z ↦ ∑ i ∈ s, F i z) z₀ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using hn.trans analyticAt_const.meromorphicOrderAt_nonneg
  | insert i t hi ih =>
    have hfun : (fun z ↦ ∑ j ∈ insert i t, F j z) =
        F i + fun z ↦ ∑ j ∈ t, F j z := by
      ext z; simp [Finset.sum_insert hi]
    rw [hfun]
    have h1 := hF_ord i (Finset.mem_insert_self i t)
    have h2 := ih (fun j hj ↦ hF_mero j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hF_ord j (Finset.mem_insert_of_mem hj))
    exact (le_min h1 h2).trans
      (meromorphicOrderAt_add (hF_mero i (Finset.mem_insert_self i t))
        (MeromorphicAt.fun_sum fun j hj ↦ hF_mero j (Finset.mem_insert_of_mem hj)))

/-- A meromorphic function with at most a simple pole and vanishing residue at `z₀` has
nonnegative meromorphic order at `z₀`. -/
theorem meromorphicOrderAt_nonneg_of_residue_eq_zero {d : ℂ → ℂ} {z₀ : ℂ}
    (hd : MeromorphicAt d z₀) (hord : (-1 : WithTop ℤ) ≤ meromorphicOrderAt d z₀)
    (hres : TauCeti.Contour.residue d z₀ = 0) :
    0 ≤ meromorphicOrderAt d z₀ := by
  by_contra hlt
  push Not at hlt
  lift meromorphicOrderAt d z₀ to ℤ using hlt.ne_top with k hk
  have hk_lt : k < 0 := WithTop.coe_lt_zero.mp (hk ▸ hlt)
  have hk_ge : -1 ≤ k := by exact_mod_cast (hk ▸ hord : ((-1 : ℤ) : WithTop ℤ) ≤ k)
  have hk_eq : meromorphicOrderAt d z₀ = -1 := by
    rw [← hk]
    exact congrArg WithTop.some (by omega : k = -1)
  have htr : TauCeti.Contour.residue d z₀ = meromorphicTrailingCoeffAt d z₀ :=
    TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hk_eq
  exact hd.meromorphicTrailingCoeffAt_ne_zero (by rw [hk_eq]; decide) (htr ▸ hres)

private lemma meromorphicOrderAt_nonneg_iff_shift_affine {d : ℂ → ℂ} (hd : MeromorphicOn d Set.univ)
    {u v ω : ℂ} (hu : u ≠ 0)
    (hshift : ∀ z₀ : ℂ, d =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ u * d (z + ω) + v) (z₀ : ℂ) :
    0 ≤ meromorphicOrderAt d (z₀ + ω) ↔ 0 ≤ meromorphicOrderAt d z₀ := by
  have hd_z : MeromorphicAt d z₀ := hd z₀ (Set.mem_univ z₀)
  have hd_w : MeromorphicAt (fun z ↦ d (z + ω)) z₀ := by
    have ha : AnalyticAt ℂ (fun z : ℂ ↦ z + ω) z₀ := analyticAt_id.add analyticAt_const
    exact (hd (z₀ + ω) (Set.mem_univ _)).comp_analyticAt (f := d) (g := fun z ↦ z + ω) ha
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [meromorphicOrderAt_congr (hshift z₀)]
    have h1 : 0 ≤ meromorphicOrderAt (fun z ↦ u * d (z + ω)) z₀ := by
      have hsm : (fun z ↦ u * d (z + ω)) = u • fun z ↦ d (z + ω) := rfl
      rw [hsm, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hu, meromorphicOrderAt_comp_add]
      exact h
    have h2 : 0 ≤ meromorphicOrderAt (fun _ : ℂ ↦ v) z₀ :=
      analyticAt_const.meromorphicOrderAt_nonneg
    exact (le_min h1 h2).trans (meromorphicOrderAt_add (hd_w.const_smul u)
      analyticAt_const.meromorphicAt)
  · have hinv : (fun z ↦ d (z + ω)) =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ u⁻¹ * (d z - v) := by
      filter_upwards [hshift z₀] with z hz
      rw [hz, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
    have hsm : (fun z ↦ u⁻¹ * (d z - v)) = u⁻¹ • (d + fun _ ↦ -v) := by
      funext z; simp [sub_eq_add_neg]
    rw [← meromorphicOrderAt_comp_add, meromorphicOrderAt_congr hinv, hsm,
      meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (inv_ne_zero hu)]
    have h2 : 0 ≤ meromorphicOrderAt (fun _ : ℂ ↦ (-v)) z₀ :=
      analyticAt_const.meromorphicOrderAt_nonneg
    exact (le_min h h2).trans (meromorphicOrderAt_add hd_z analyticAt_const.meromorphicAt)

/-- Propagation of nonnegative meromorphic order across `ModPeriodEquiv τ` under invertible affine
shift relations in $\pi$ and $\pi\tau$. -/
theorem meromorphicOrderAt_nonneg_of_modPeriodEquiv {d : ℂ → ℂ} {τ : ℂ}
    (hd : MeromorphicOn d Set.univ) {u₁ v₁ u₂ v₂ : ℂ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hpi : ∀ z₀ : ℂ, d =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ u₁ * d (z + Real.pi) + v₁)
    (htau : ∀ z₀ : ℂ, d =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ u₂ * d (z + Real.pi * τ) + v₂)
    {w a : ℂ} (hwa : ModPeriodEquiv τ w a) (ha : 0 ≤ meromorphicOrderAt d a) :
    0 ≤ meromorphicOrderAt d w := by
  have step_pi : ∀ (z : ℂ) (m : ℤ),
      0 ≤ meromorphicOrderAt d z → 0 ≤ meromorphicOrderAt d (z + (m : ℂ) * Real.pi) := by
    intro z m hz
    induction m using Int.induction_on with
    | zero => simpa using hz
    | succ k ih =>
      rw [show z + (((k : ℤ) + 1 : ℤ) : ℂ) * Real.pi =
          (z + ((k : ℤ) : ℂ) * Real.pi) + Real.pi by push_cast; ring]
      exact (meromorphicOrderAt_nonneg_iff_shift_affine hd hu₁ hpi _).mpr ih
    | pred k ih =>
      set m' : ℤ := -(k : ℤ) - 1
      have hm1 : (z + (m' : ℂ) * Real.pi) + Real.pi = z + ((-(k : ℤ) : ℤ) : ℂ) * Real.pi := by
        dsimp [m']; push_cast; ring
      exact (meromorphicOrderAt_nonneg_iff_shift_affine hd hu₁ hpi _).mp (hm1.symm ▸ ih)
  have step_tau : ∀ (z : ℂ) (n : ℤ),
      0 ≤ meromorphicOrderAt d z → 0 ≤ meromorphicOrderAt d (z + (n : ℂ) * (Real.pi * τ)) := by
    intro z n hz
    induction n using Int.induction_on with
    | zero => simpa using hz
    | succ k ih =>
      rw [show z + (((k : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * τ) =
          (z + ((k : ℤ) : ℂ) * (Real.pi * τ)) + Real.pi * τ by push_cast; ring]
      exact (meromorphicOrderAt_nonneg_iff_shift_affine hd hu₂ htau _).mpr ih
    | pred k ih =>
      set n' : ℤ := -(k : ℤ) - 1
      have hn1 : (z + (n' : ℂ) * (Real.pi * τ)) + Real.pi * τ =
          z + ((-(k : ℤ) : ℤ) : ℂ) * (Real.pi * τ) := by
        dsimp [n']; push_cast; ring
      exact (meromorphicOrderAt_nonneg_iff_shift_affine hd hu₂ htau _).mp (hn1.symm ▸ ih)
  rw [ModPeriodEquiv_iff, mem_periodLattice_iff] at hwa
  obtain ⟨m, n, hmn⟩ := hwa
  have hw_eq : w = (a + (m : ℂ) * Real.pi) + (n : ℂ) * (Real.pi * τ) := by
    linear_combination hmn
  rw [hw_eq]
  exact step_tau _ n (step_pi a m ha)

/-- Global meromorphic normal form `toMeromorphicNFOn d Set.univ` is entire whenever `d` is
meromorphic on $\mathbb{C}$ with nonnegative meromorphic order everywhere. -/
theorem differentiable_toMeromorphicNFOn_of_order_nonneg {d : ℂ → ℂ}
    (hd : MeromorphicOn d Set.univ) (hord : ∀ w : ℂ, 0 ≤ meromorphicOrderAt d w) :
    Differentiable ℂ (toMeromorphicNFOn d Set.univ) := by
  intro w
  have hnf : MeromorphicNFAt (toMeromorphicNFOn d Set.univ) w :=
    meromorphicNFOn_toMeromorphicNFOn d Set.univ (Set.mem_univ w)
  have hnn : 0 ≤ meromorphicOrderAt (toMeromorphicNFOn d Set.univ) w := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hd (Set.mem_univ w)]
    exact hord w
  exact (hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp hnn).differentiableAt

/-- Continuity transfer of a punctured-neighborhood affine shift relation to the entire normal form
`toMeromorphicNFOn d Set.univ`. -/
theorem toMeromorphicNFOn_shift_affine {d : ℂ → ℂ} (hd : MeromorphicOn d Set.univ)
    (hr_diff : Differentiable ℂ (toMeromorphicNFOn d Set.univ)) {u v ω : ℂ}
    (hshift : ∀ z₀ : ℂ, d =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ u * d (z + ω) + v) (z₀ : ℂ) :
    toMeromorphicNFOn d Set.univ z₀ =
      u * toMeromorphicNFOn d Set.univ (z₀ + ω) + v := by
  set r := toMeromorphicNFOn d Set.univ
  have heq1 : r =ᶠ[nhdsWithin z₀ {z₀}ᶜ] d :=
    hd.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z₀)
  have heq2 : (fun z ↦ r (z + ω)) =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ d (z + ω) :=
    (tendsto_add_const_nhdsNE z₀ ω).eventually
      (hd.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ (z₀ + ω)))
  have heq : r =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ u * r (z + ω) + v := by
    filter_upwards [heq1, heq2, hshift z₀] with z h1 h2 hs
    rw [h1, hs, h2]
  have ht1 : Filter.Tendsto r (nhdsWithin z₀ {z₀}ᶜ) (nhds (r z₀)) :=
    hr_diff.continuous.tendsto z₀ |>.mono_left nhdsWithin_le_nhds
  have ht2 : Filter.Tendsto (fun z ↦ u * r (z + ω) + v) (nhdsWithin z₀ {z₀}ᶜ)
      (nhds (u * r (z₀ + ω) + v)) :=
    ((continuous_const.mul (hr_diff.continuous.comp (continuous_id.add continuous_const))).add
      continuous_const).tendsto z₀ |>.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique ht1 (ht2.congr' heq.symm)

/-- A point `z` of analyticity of `f` cannot be congruent modulo `periodLattice τ` to any pole in
`P` when `f` satisfies invertible multiplicative shift laws in $\pi$ and $\pi\tau$. -/
theorem not_modPeriodEquiv_of_analyticAt {f : ℂ → ℂ} {τ : ℂ} {P : Finset ℂ}
    (hf_mero : MeromorphicOn f Set.univ)
    (hP : IsCompleteModPeriodPoleSet τ f P) {u₁ u₂ : ℂ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hpi : f =ᶠ[Filter.codiscreteWithin Set.univ] fun z ↦ u₁ * f (z + Real.pi))
    (htau : f =ᶠ[Filter.codiscreteWithin Set.univ] fun z ↦ u₂ * f (z + Real.pi * τ))
    {z a : ℂ} (hz : AnalyticAt ℂ f z) (ha : a ∈ P) :
    ¬ ModPeriodEquiv τ z a := by
  intro hza
  have hpi' : ∀ z₀ : ℂ, f =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun w ↦ u₁ * f (w + Real.pi) + 0 := fun z₀ ↦ by
    simpa using eventuallyEq_nhdsNE_of_codiscreteWithin hpi z₀
  have htau' : ∀ z₀ : ℂ, f =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun w ↦ u₂ * f (w + Real.pi * τ) + 0 :=
    fun z₀ ↦ by simpa using eventuallyEq_nhdsNE_of_codiscreteWithin htau z₀
  have hnn : 0 ≤ meromorphicOrderAt f a :=
    meromorphicOrderAt_nonneg_of_modPeriodEquiv hf_mero hu₁ hu₂ hpi' htau'
      ((equivalence_modPeriodEquiv τ).symm hza) hz.meromorphicOrderAt_nonneg
  exact hnn.not_gt (hP.1 a ha)

/-- Vanishing of `toMeromorphicNFOn (f - g) Set.univ` implies codiscrete equality of `f` and `g`
together with pointwise equality wherever both `f` and `g` are analytic. -/
theorem eq_of_toMeromorphicNFOn_eq_zero {f g : ℂ → ℂ}
    (hf_mero : MeromorphicOn f Set.univ) (hg_mero : MeromorphicOn g Set.univ)
    (hr_zero : ∀ z : ℂ, toMeromorphicNFOn (f - g) Set.univ z = 0) :
    (f =ᶠ[Filter.codiscreteWithin Set.univ] g) ∧
      ∀ z : ℂ, AnalyticAt ℂ f z → AnalyticAt ℂ g z → f z = g z := by
  have hd_mero : MeromorphicOn (f - g) Set.univ := hf_mero.sub hg_mero
  have hcod : f =ᶠ[Filter.codiscreteWithin Set.univ] g := by
    filter_upwards [toMeromorphicNFOn_eqOn_codiscrete hd_mero] with z hz
    rw [Pi.sub_apply, hr_zero z] at hz
    exact sub_eq_zero.mp hz
  refine ⟨hcod, fun z hfz hgz ↦ ?_⟩
  have hfg_an : AnalyticAt ℂ (f - g) z := hfz.sub hgz
  have hfg_nhds : f - g =ᶠ[nhds z] toMeromorphicNFOn (f - g) Set.univ := by
    refine Filter.EventuallyEq.trans ?_ (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hd_mero
      (Set.mem_univ z)).symm
    exact (toMeromorphicNFAt_eq_self.mpr hfg_an.meromorphicNFAt).symm.eventuallyEq
  have hz0 : (f - g) z = toMeromorphicNFOn (f - g) Set.univ z := hfg_nhds.eq_of_nhds
  rw [hr_zero z, Pi.sub_apply, sub_eq_zero] at hz0
  exact hz0

private lemma eq_zero_of_entire_quasiPeriodic_pi {r : ℂ → ℂ} {y τ : ℂ} (hr : Differentiable ℂ r)
    (hpi : ∀ z : ℂ, r z = r (z + Real.pi))
    (htau : ∀ z : ℂ, r z = Complex.exp (2 * Complex.I * y) * r (z + Real.pi * τ))
    (hy : ∀ m : ℤ, Complex.exp (2 * Complex.I * y) ≠ qParam τ ^ m) :
    ∀ z : ℂ, r z = 0 := by
  have hr_an : ∀ z : ℂ, AnalyticAt ℂ r z := fun z ↦ hr.analyticAt z
  have hr_cont : Continuous r := hr.continuous
  have hr'_cont : Continuous (deriv r) :=
    (show Differentiable ℂ (deriv r) from fun z ↦ (hr_an z).deriv.differentiableAt).continuous
  have hmode_zero : ∀ m : ℤ,
      (∫ x in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) * r (Real.pi * (x : ℂ))) =
      0 := by
    intro m
    let F : ℂ → ℝ → ℂ := fun w x ↦
      r (Real.pi * ((x : ℂ) + w)) * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))
    let F' : ℂ → ℝ → ℂ := fun w x ↦
      Real.pi * deriv r (Real.pi * ((x : ℂ) + w)) *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))
    let Φ : ℂ → ℂ := fun w ↦ ∫ x in (0 : ℝ)..1, F w x
    let Ψ : ℂ → ℂ := fun w ↦ Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * w) * Φ w
    have hΦ_deriv : ∀ w₀ : ℂ,
        HasDerivAt Φ (2 * Real.pi * Complex.I * (m : ℂ) * Φ w₀) w₀ := by
      intro w₀
      let K : Set (ℂ × ℝ) := Metric.closedBall w₀ 1 ×ˢ Set.Icc 0 1
      have hK_comp : IsCompact K := (isCompact_closedBall w₀ 1).prod isCompact_Icc
      have hK_ne : K.Nonempty :=
        ⟨(w₀, 0), Metric.mem_closedBall_self zero_le_one, Set.left_mem_Icc.mpr zero_le_one⟩
      have hcont_F' : Continuous fun p : ℂ × ℝ ↦ ‖F' p.1 p.2‖ := by
        refine (Continuous.mul (Continuous.mul continuous_const
          (hr'_cont.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd |>.add
            continuous_fst)))) (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_snd)))).norm
      obtain ⟨p_max, _, hp_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont_F'.continuousOn
      set B : ℝ := ‖F' p_max.1 p_max.2‖
      have hball : Metric.closedBall w₀ 1 ∈ nhds w₀ :=
        Metric.closedBall_mem_nhds w₀ zero_lt_one
      have hF_cont : ∀ w : ℂ, Continuous (F w) := fun w ↦
        (hr_cont.comp (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      have hF'_cont : Continuous (F' w₀) :=
        (continuous_const.mul (hr'_cont.comp (continuous_const.mul
          (Complex.continuous_ofReal.add continuous_const)))).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) (bound := fun _ ↦ B) hball
        (Filter.Eventually.of_forall fun w ↦ (hF_cont w).aestronglyMeasurable)
        ((hF_cont w₀).intervalIntegrable 0 1)
        hF'_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x hx w hw ↦ by
          have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by
            rw [Set.uIoc_of_le zero_le_one] at hx
            exact Set.Ioc_subset_Icc_self hx
          have hpair : (w, x) ∈ K := ⟨hw, hx'⟩
          exact hp_max hpair)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun x _ w _ ↦ by
          dsimp only [F, F']
          have hin : HasDerivAt (fun u : ℂ ↦ (Real.pi : ℂ) * ((x : ℂ) + u)) (Real.pi : ℂ) w := by
            simpa using ((hasDerivAt_id w).const_add (x : ℂ)).const_mul (Real.pi : ℂ)
          simpa [mul_comm (deriv r _), mul_assoc] using
            ((hr _).hasDerivAt.comp w hin).mul_const _)
      have hx_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (F w₀)
            (F' w₀ x - 2 * Real.pi * Complex.I * (m : ℂ) * F w₀ x) x := by
        intro x _
        dsimp only [F, F']
        have h1 : HasDerivAt (fun t : ℝ ↦ r ((Real.pi : ℂ) * ((t : ℂ) + w₀)))
            ((Real.pi : ℂ) * deriv r ((Real.pi : ℂ) * ((x : ℂ) + w₀))) x := by
          have hc : HasDerivAt (fun u : ℂ ↦ (Real.pi : ℂ) * (u + w₀)) (Real.pi : ℂ) (x : ℂ) := by
            simpa using ((hasDerivAt_id (x : ℂ)).add_const w₀).const_mul (Real.pi : ℂ)
          simpa [mul_comm (deriv r _)] using
            ((hr _).hasDerivAt.comp (x : ℂ) hc).comp_ofReal
        have h2 : HasDerivAt
            (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))
            ((-2 * Real.pi * Complex.I * (m : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) x := by
          have hc : HasDerivAt (fun u : ℂ ↦ -2 * Real.pi * Complex.I * (m : ℂ) * u)
              (-2 * Real.pi * Complex.I * (m : ℂ)) (x : ℂ) := by
            simpa using (hasDerivAt_id (x : ℂ)).const_mul (-2 * Real.pi * Complex.I * (m : ℂ))
          simpa [mul_comm (Complex.exp _)] using (hc.cexp).comp_ofReal
        convert h1.mul h2 using 1
        ring
      have hint_diff : IntervalIntegrable
          (fun x ↦ F' w₀ x - 2 * Real.pi * Complex.I * (m : ℂ) * F w₀ x)
          MeasureTheory.volume 0 1 :=
        (hF'_cont.intervalIntegrable 0 1).sub (((hF_cont w₀).const_mul _).intervalIntegrable 0 1)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hx_deriv hint_diff
      have hper_end : F w₀ 1 - F w₀ 0 = 0 := by
        dsimp only [F]
        have hexp1 : Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (1 : ℝ)) = 1 := by
          rw [Complex.ofReal_one, show -2 * Real.pi * Complex.I * (m : ℂ) * 1 =
              ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
        have hr1 : r ((Real.pi : ℂ) * (((1 : ℝ) : ℂ) + w₀)) = r ((Real.pi : ℂ) * w₀) := by
          rw [Complex.ofReal_one, show (Real.pi : ℂ) * (1 + w₀) =
            (Real.pi : ℂ) * w₀ + Real.pi by ring, ← hpi]
        rw [hr1, hexp1, Complex.ofReal_zero, zero_add, mul_zero, Complex.exp_zero, mul_one]
        ring
      rw [hper_end, intervalIntegral.integral_sub (hF'_cont.intervalIntegrable 0 1)
        (((hF_cont w₀).const_mul _).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, sub_eq_zero] at hftc
      exact hftc ▸ hdom.2
    have hΨ_deriv : ∀ w : ℂ, HasDerivAt Ψ 0 w := fun w ↦ by
      dsimp only [Ψ]
      have hexp : HasDerivAt (fun u : ℂ ↦ Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * u))
          ((-2 * Real.pi * Complex.I * (m : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * w)) w := by
        have hc : HasDerivAt (fun u : ℂ ↦ -2 * Real.pi * Complex.I * (m : ℂ) * u)
            (-2 * Real.pi * Complex.I * (m : ℂ)) w := by
          simpa using (hasDerivAt_id w).const_mul (-2 * Real.pi * Complex.I * (m : ℂ))
        simpa [mul_comm (Complex.exp _)] using hc.cexp
      convert hexp.mul (hΦ_deriv w) using 1
      ring
    have hΨ_diff : Differentiable ℂ Ψ := fun w ↦ (hΨ_deriv w).differentiableAt
    have hΨ_const : Ψ τ = Ψ 0 :=
      is_const_of_deriv_eq_zero hΨ_diff (fun w ↦ (hΨ_deriv w).deriv) τ 0
    have hΦ_tau : Φ τ = Complex.exp (-2 * Complex.I * y) * Φ 0 := by
      dsimp only [Φ, F]
      have hcongr : ∀ x : ℝ,
          r ((Real.pi : ℂ) * ((x : ℂ) + τ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) =
            Complex.exp (-2 * Complex.I * y) *
              (r ((Real.pi : ℂ) * (x : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) := by
        intro x
        have hrt := htau ((Real.pi : ℂ) * (x : ℂ))
        rw [show (Real.pi : ℂ) * ((x : ℂ) + τ) = (Real.pi : ℂ) * (x : ℂ) + Real.pi * τ by ring,
          hrt]
        have hcancel : Complex.exp (-2 * Complex.I * y) * Complex.exp (2 * Complex.I * y) = 1 := by
          rw [← Complex.exp_add, show -2 * Complex.I * y + 2 * Complex.I * y = 0 by ring,
            Complex.exp_zero]
        linear_combination r ((Real.pi : ℂ) * (x : ℂ) + Real.pi * τ) *
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) * (-hcancel)
      simp_rw [hcongr, intervalIntegral.integral_const_mul]
      simp
    have hqm : Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * τ) = qParam τ ^ (-m) := by
      rw [← qPow_intCast, qPow_def]
      congr 1; push_cast; ring
    have hrel : (1 - qParam τ ^ (-m) * Complex.exp (-2 * Complex.I * y)) * Φ 0 = 0 := by
      dsimp only [Ψ] at hΨ_const
      rw [mul_zero, Complex.exp_zero, one_mul, hΦ_tau, hqm] at hΨ_const
      linear_combination -hΨ_const
    have hfac_ne : 1 - qParam τ ^ (-m) * Complex.exp (-2 * Complex.I * y) ≠ 0 := by
      intro h0
      have h1 : qParam τ ^ (-m) * Complex.exp (-2 * Complex.I * y) = 1 :=
        (sub_eq_zero.mp h0).symm
      have heq : Complex.exp (2 * Complex.I * y) = qParam τ ^ (-m) := by
        have hexp_inv : Complex.exp (2 * Complex.I * y) * Complex.exp (-2 * Complex.I * y) = 1 := by
          rw [← Complex.exp_add, show 2 * Complex.I * y + -2 * Complex.I * y = 0 by ring,
            Complex.exp_zero]
        linear_combination Complex.exp (2 * Complex.I * y) * (-h1) + qParam τ ^ (-m) * hexp_inv
      exact hy (-m) heq
    have hΦ0 : Φ 0 = 0 := (mul_eq_zero.mp hrel).resolve_left hfac_ne
    dsimp only [Φ, F] at hΦ0
    simpa [mul_comm] using hΦ0
  let g : ℝ → ℂ := fun x ↦ r ((Real.pi : ℂ) * (x : ℂ))
  have hg_cont : Continuous g :=
    hr_cont.comp (continuous_const.mul Complex.continuous_ofReal)
  have hg_end : g 0 = g (0 + 1) := by
    dsimp only [g]
    rw [zero_add, Complex.ofReal_zero, mul_zero, Complex.ofReal_one, mul_one, hpi 0, zero_add]
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let G : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco 1 0 g, AddCircle.liftIco_continuous hg_end hg_cont.continuousOn⟩
  have hfc_zero : ∀ m : ℤ, fourierCoeff G m = 0 := fun m ↦ by
    change fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 g) m = 0
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
    rw [zero_add, sub_zero, div_one, one_smul]
    have hcongr : ∀ x : ℝ,
        fourier (-m) (x : AddCircle (1 : ℝ)) • g x =
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) *
            r ((Real.pi : ℂ) * (x : ℂ)) := fun x ↦ by
      rw [fourier_coe_apply, smul_eq_mul]
      dsimp only [g]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) =
          -2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) := by
        rw [Complex.ofReal_one, div_one]
        push_cast
        ring
      rw [harg]
    rw [intervalIntegral.integral_congr fun x _ ↦ hcongr x]
    exact hmode_zero m
  have hsum_zero : Summable (fourierCoeff G) := by
    rw [funext hfc_zero]
    exact summable_zero
  have hg_Ico : ∀ x ∈ Set.Ico (0 : ℝ) 1, r ((Real.pi : ℂ) * (x : ℂ)) = 0 := fun x hx ↦ by
    have hp := has_pointwise_sum_fourier_series_of_summable hsum_zero (x : AddCircle (1 : ℝ))
    simp only [hfc_zero, zero_smul] at hp
    have hGx : G (x : AddCircle (1 : ℝ)) = 0 := hp.unique hasSum_zero
    change AddCircle.liftIco 1 0 g (x : AddCircle (1 : ℝ)) = 0 at hGx
    have hx' : x ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hx
    have hval : AddCircle.liftIco 1 0 g (x : AddCircle (1 : ℝ)) = g x :=
      AddCircle.liftIco_coe_apply hx'
    dsimp only [g] at hval
    rw [hval] at hGx
    exact hGx
  let seq : ℕ → ℂ := fun n ↦ (Real.pi : ℂ) * ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hseq_tend : Filter.Tendsto seq Filter.atTop (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
    · have hreal : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using (Complex.continuous_ofReal.tendsto 0 |>.comp hreal).const_mul (Real.pi : ℂ)
    · dsimp only [seq]
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ?_
      rw [Complex.ofReal_ne_zero]
      positivity
  have hseq_zero : ∀ n : ℕ, r (seq n) = 0 := fun n ↦ by
    apply hg_Ico (1 / ((n : ℝ) + 2))
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  have hfreq : ∃ᶠ w in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, r w = 0 :=
    hseq_tend.frequently (Filter.Eventually.of_forall hseq_zero).frequently
  have han_univ : AnalyticOnNhd ℂ r Set.univ := fun z _ ↦ hr_an z
  exact fun z ↦ han_univ.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ 0) hfreq (Set.mem_univ z)

/-! ### 2. Quasi-Doubly Periodic Meromorphic Decomposition Theorems -/

/-- Codiscrete-functional-equation form of the Kronecker decomposition theorem over a `Finset ℂ`
of pairwise $\Lambda$-inequivalent simple poles: under
$f(z) = f(z + \pi) = e^{2iy} f(z + \pi\tau)$ away from a discrete set and
$e^{2iy} \neq q^m$ for all $m \in \mathbb{Z}$, $f$ agrees codiscretely and at every point of
analyticity with $\sum_{a \in P} \mathrm{res}(f; a)\,K_y(z - a \mid \tau)$. -/
theorem kronecker_decomposition_codiscrete {f : ℂ → ℂ} {y τ : ℂ} {P : Finset ℂ}
    (hτ : 0 < τ.im) (hf_mero : MeromorphicOn f Set.univ)
    (hf_poles : ∀ w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt f w)
    (hP : IsCompleteModPeriodPoleSet τ f P)
    (hpi : f =ᶠ[Filter.codiscreteWithin Set.univ] fun z ↦ f (z + Real.pi))
    (htau : f =ᶠ[Filter.codiscreteWithin Set.univ]
      fun z ↦ Complex.exp (2 * Complex.I * y) * f (z + Real.pi * τ))
    (hy : ∀ m : ℤ, Complex.exp (2 * Complex.I * y) ≠ qParam τ ^ m) :
    (f =ᶠ[Filter.codiscreteWithin Set.univ]
        fun z ↦ ∑ a ∈ P, TauCeti.Contour.residue f a * kroneckerTheta y (z - a) τ) ∧
      ∀ z : ℂ, AnalyticAt ℂ f z →
        f z = ∑ a ∈ P, TauCeti.Contour.residue f a * kroneckerTheta y (z - a) τ := by
  have hy_lat : y ∉ periodLattice τ := fun hmem ↦ by
    rw [mem_periodLattice_iff] at hmem
    obtain ⟨k, m, hkm⟩ := hmem
    exact hy m (exp_two_I_eq_qParam_zpow_iff.mpr ⟨k, hkm⟩)
  let g : ℂ → ℂ := fun z ↦ ∑ a ∈ P, TauCeti.Contour.residue f a * kroneckerTheta y (z - a) τ
  have hg_mero : MeromorphicOn g Set.univ := fun w _ ↦
    MeromorphicAt.fun_sum fun a _ ↦
      analyticAt_const.meromorphicAt.mul (meromorphicAt_kroneckerTheta_sub y a w hτ)
  have hg_pi : ∀ z : ℂ, g z = g (z + Real.pi) := fun z ↦ by
    dsimp only [g]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show z + Real.pi - a = (z - a) + Real.pi by ring, kroneckerTheta_add_pi y _ hτ]
  have hg_tau : ∀ z : ℂ, g z = Complex.exp (2 * Complex.I * y) * g (z + Real.pi * τ) := fun z ↦ by
    dsimp only [g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show z + Real.pi * τ - a = (z - a) + Real.pi * τ by ring,
      ← mul_assoc, mul_comm (Complex.exp _) (TauCeti.Contour.residue f a), mul_assoc,
      ← kroneckerTheta_eq_exp_mul_add_pi_mul_tau y (z - a) hτ]
  let d : ℂ → ℂ := f - g
  have hd_mero : MeromorphicOn d Set.univ := hf_mero.sub hg_mero
  have hd_pi : ∀ z₀ : ℂ, d =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ 1 * d (z + Real.pi) + 0 := fun z₀ ↦ by
    filter_upwards [eventuallyEq_nhdsNE_of_codiscreteWithin hpi z₀] with z hz
    simp only [d, Pi.sub_apply, hz, hg_pi z, one_mul, add_zero]
  have hd_tau : ∀ z₀ : ℂ,
      d =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ Complex.exp (2 * Complex.I * y) * d (z + Real.pi * τ) +
        0 := fun z₀ ↦ by
    filter_upwards [eventuallyEq_nhdsNE_of_codiscreteWithin htau z₀] with z hz
    simp only [d, Pi.sub_apply, hz, hg_tau z, add_zero]
    ring
  have hd_ord_P : ∀ a ∈ P, 0 ≤ meromorphicOrderAt d a := by
    intro a ha
    have hF_mero : ∀ b ∈ P, MeromorphicAt
        (fun z ↦ TauCeti.Contour.residue f b * kroneckerTheta y (z - b) τ) a := fun b _ ↦
      analyticAt_const.meromorphicAt.mul (meromorphicAt_kroneckerTheta_sub y b a hτ)
    have hF_ord : ∀ b ∈ P, (-1 : WithTop ℤ) ≤ meromorphicOrderAt
        (fun z ↦ TauCeti.Contour.residue f b * kroneckerTheta y (z - b) τ) a := fun b _ ↦ by
      have h1 : (0 : WithTop ℤ) ≤
          meromorphicOrderAt (fun _ : ℂ ↦ TauCeti.Contour.residue f b) a :=
        analyticAt_const.meromorphicOrderAt_nonneg
      have h2 := neg_one_le_meromorphicOrderAt_kroneckerTheta_sub y b a hτ
      have hc_mero : MeromorphicAt (fun _ : ℂ ↦ TauCeti.Contour.residue f b) a :=
        analyticAt_const.meromorphicAt
      have hm := meromorphicOrderAt_mul hc_mero (meromorphicAt_kroneckerTheta_sub y b a hτ)
      have hadd := (show (-1 : WithTop ℤ) ≤ 0 + -1 by decide).trans (add_le_add h1 h2)
      exact hadd.trans (le_of_eq hm.symm)
    have hg_ord_a : (-1 : WithTop ℤ) ≤ meromorphicOrderAt g a :=
      meromorphicOrderAt_sum_ge P
        (fun b z ↦ TauCeti.Contour.residue f b * kroneckerTheta y (z - b) τ) a
        (by decide) hF_mero hF_ord
    have hd_ord_a : (-1 : WithTop ℤ) ≤ meromorphicOrderAt d a := by
      have hneg : (-1 : WithTop ℤ) ≤ meromorphicOrderAt (-g) a := by
        rw [← meromorphicOrderAt_neg]
        exact hg_ord_a
      exact (le_min (hf_poles a) hneg).trans
        (meromorphicOrderAt_add (hf_mero a (Set.mem_univ a)) (hg_mero a (Set.mem_univ a)).neg)
    have hg_res_a : TauCeti.Contour.residue g a = TauCeti.Contour.residue f a := by
      have hsum_fn : g = ∑ b ∈ P, fun z ↦
          TauCeti.Contour.residue f b * kroneckerTheta y (z - b) τ := by
        ext z; simp [g]
      rw [hsum_fn, TauCeti.Contour.residue_sum P hF_mero]
      rw [Finset.sum_eq_single a]
      · rw [TauCeti.Contour.residue_const_mul, residue_kroneckerTheta_sub hτ hy_lat a, mul_one]
      · intro b hb hba
        have hnot : ¬ ModPeriodEquiv τ a b := hP.2.1 ha hb hba.symm
        have han : AnalyticAt ℂ
            (fun z ↦ TauCeti.Contour.residue f b * kroneckerTheta y (z - b) τ) a :=
          analyticAt_const.mul (analyticAt_kroneckerTheta_sub hτ hnot)
        exact TauCeti.Contour.residue_eq_zero_of_analyticAt han
      · intro ha'; exact absurd ha ha'
    have hd_res_a : TauCeti.Contour.residue d a = 0 := by
      dsimp only [d]
      rw [TauCeti.Contour.residue_sub (hf_mero a (Set.mem_univ a)) (hg_mero a (Set.mem_univ a)),
        hg_res_a, sub_self]
    exact meromorphicOrderAt_nonneg_of_residue_eq_zero
      (hd_mero a (Set.mem_univ a)) hd_ord_a hd_res_a
  have hd_ord_all : ∀ w : ℂ, 0 ≤ meromorphicOrderAt d w := by
    intro w
    by_cases hw_f : meromorphicOrderAt f w < 0
    · obtain ⟨a, ha, hwa⟩ := hP.2.2 w hw_f
      exact meromorphicOrderAt_nonneg_of_modPeriodEquiv hd_mero one_ne_zero (Complex.exp_ne_zero _)
        hd_pi hd_tau hwa (hd_ord_P a ha)
    · push Not at hw_f
      have hg_ord_w : 0 ≤ meromorphicOrderAt g w := by
        have hF_mero : ∀ b ∈ P, MeromorphicAt
            (fun z ↦ TauCeti.Contour.residue f b * kroneckerTheta y (z - b) τ) w := fun b _ ↦
          analyticAt_const.meromorphicAt.mul (meromorphicAt_kroneckerTheta_sub y b w hτ)
        refine meromorphicOrderAt_sum_ge P
          (fun b z ↦ TauCeti.Contour.residue f b * kroneckerTheta y (z - b) τ) w
          le_rfl hF_mero fun b hb ↦ ?_
        have hnot : ¬ ModPeriodEquiv τ w b := by
          intro hwb
          have hpi_f : ∀ z₀ : ℂ,
              f =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ 1 * f (z + Real.pi) + 0 := fun z₀ ↦ by
            simpa using eventuallyEq_nhdsNE_of_codiscreteWithin hpi z₀
          have htau_f : ∀ z₀ : ℂ, f =ᶠ[nhdsWithin z₀ {z₀}ᶜ]
              fun z ↦ Complex.exp (2 * Complex.I * y) * f (z + Real.pi * τ) + 0 := fun z₀ ↦ by
            simpa using eventuallyEq_nhdsNE_of_codiscreteWithin htau z₀
          have hnn : 0 ≤ meromorphicOrderAt f b :=
            meromorphicOrderAt_nonneg_of_modPeriodEquiv hf_mero one_ne_zero (Complex.exp_ne_zero _)
              hpi_f htau_f ((equivalence_modPeriodEquiv τ).symm hwb) hw_f
          exact hnn.not_gt (hP.1 b hb)
        exact (analyticAt_const.mul
          (analyticAt_kroneckerTheta_sub hτ hnot)).meromorphicOrderAt_nonneg
      have hneg : 0 ≤ meromorphicOrderAt (-g) w := by
        rw [← meromorphicOrderAt_neg]
        exact hg_ord_w
      exact (le_min hw_f hneg).trans
        (meromorphicOrderAt_add (hf_mero w (Set.mem_univ w)) (hg_mero w (Set.mem_univ w)).neg)
  let r : ℂ → ℂ := toMeromorphicNFOn d Set.univ
  have hr_diff : Differentiable ℂ r :=
    differentiable_toMeromorphicNFOn_of_order_nonneg hd_mero hd_ord_all
  have hr_pi : ∀ z : ℂ, r z = r (z + Real.pi) := fun z ↦ by
    simpa [one_mul, add_zero] using toMeromorphicNFOn_shift_affine hd_mero hr_diff hd_pi z
  have hr_tau : ∀ z : ℂ, r z = Complex.exp (2 * Complex.I * y) * r (z + Real.pi * τ) := fun z ↦ by
    simpa [add_zero] using toMeromorphicNFOn_shift_affine hd_mero hr_diff hd_tau z
  have hr_zero := eq_zero_of_entire_quasiPeriodic_pi hr_diff hr_pi hr_tau hy
  obtain ⟨hcod, hpt⟩ := eq_of_toMeromorphicNFOn_eq_zero hf_mero hg_mero hr_zero
  refine ⟨hcod, fun z hfz ↦ hpt z hfz ?_⟩
  refine Finset.analyticAt_fun_sum P fun a ha ↦ analyticAt_const.mul
    (analyticAt_kroneckerTheta_sub hτ ?_)
  exact not_modPeriodEquiv_of_analyticAt hf_mero hP one_ne_zero (Complex.exp_ne_zero _)
    (by simpa using hpi) htau hfz ha

/-- `Finset`-indexed form of the Kronecker decomposition theorem: for $\mathrm{Im}\,\tau > 0$,
a meromorphic function $f$ on $\mathbb{C}$ with only simple poles, complete $\Lambda$-inequivalent
pole set `P`, and functional equations $f(z) = f(z + \pi) = e^{2iy} f(z + \pi\tau)$ with
$e^{2iy} \neq q^m$ ($m \in \mathbb{Z}$) equals
$\sum_{a \in P} \mathrm{res}(f; a)\,K_y(z - a \mid \tau)$ at every point of analyticity. -/
theorem kronecker_decomposition_finset {f : ℂ → ℂ} {y τ : ℂ} {P : Finset ℂ}
    (hτ : 0 < τ.im) (hf_mero : MeromorphicOn f Set.univ)
    (hf_poles : ∀ w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt f w)
    (hP : IsCompleteModPeriodPoleSet τ f P)
    (hpi : ∀ z : ℂ, f z = f (z + Real.pi))
    (htau : ∀ z : ℂ, f z = Complex.exp (2 * Complex.I * y) * f (z + Real.pi * τ))
    (hy : ∀ m : ℤ, Complex.exp (2 * Complex.I * y) ≠ qParam τ ^ m) :
    ∀ z : ℂ, AnalyticAt ℂ f z →
      f z = ∑ a ∈ P, TauCeti.Contour.residue f a * kroneckerTheta y (z - a) τ :=
  (kronecker_decomposition_codiscrete hτ hf_mero hf_poles hP
    (Filter.Eventually.of_forall hpi) (Filter.Eventually.of_forall htau) hy).2

/-- `Fin n`-indexed form of the Kronecker decomposition theorem: for $\mathrm{Im}\,\tau > 0$, a
meromorphic function $f$ on $\mathbb{C}$ with only simple poles, complete $\Lambda$-inequivalent
pole family `a : Fin n → ℂ`, and $f(z) = f(z + \pi) = e^{2iy} f(z + \pi\tau)$ with
$e^{2iy} \neq q^m$ ($m \in \mathbb{Z}$) satisfies
$f(z) = \sum_{k=1}^n \mathrm{res}(f; a_k)\,K_y(z - a_k \mid \tau)$ at every point of analyticity.
-/
theorem kronecker_decomposition {f : ℂ → ℂ} {y τ : ℂ} {n : ℕ} {a : Fin n → ℂ}
    (hτ : 0 < τ.im) (hf_mero : MeromorphicOn f Set.univ)
    (hf_poles : ∀ w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt f w)
    (ha : IsCompleteModPeriodPoleFamily τ f a)
    (hpi : ∀ z : ℂ, f z = f (z + Real.pi))
    (htau : ∀ z : ℂ, f z = Complex.exp (2 * Complex.I * y) * f (z + Real.pi * τ))
    (hy : ∀ m : ℤ, Complex.exp (2 * Complex.I * y) ≠ qParam τ ^ m) :
    ∀ z : ℂ, AnalyticAt ℂ f z →
      f z = ∑ k : Fin n, TauCeti.Contour.residue f (a k) * kroneckerTheta y (z - a k) τ := by
  intro z hz
  rw [kronecker_decomposition_finset hτ hf_mero hf_poles ha.isCompleteModPeriodPoleSet hpi htau
    hy z hz]
  exact Finset.sum_map Finset.univ ⟨a, ha.injective⟩
    (fun x ↦ TauCeti.Contour.residue f x * kroneckerTheta y (z - x) τ)

private lemma kroneckerTheta_shift_halfPeriod_eq_theta3 {y z τ : ℂ} (hτ : 0 < τ.im) :
    kroneckerTheta (y + (Real.pi + Real.pi * τ) / 2) z τ =
      deriv (fun w ↦ theta1 w τ) 0 * Complex.exp (-Complex.I * z) * theta3 (z + y) τ /
        (theta1 z τ * theta3 y τ) := by
  rw [kroneckerTheta_def, show z + (y + (Real.pi + Real.pi * τ) / 2) =
      (z + y) + (Real.pi + Real.pi * τ) / 2 by ring,
    theta1_add_pi_add_pi_mul_tau_div_two (z + y) hτ,
    theta1_add_pi_add_pi_mul_tau_div_two y hτ]
  have hq_ne : qPow τ (-1 / 8) ≠ 0 := qPow_ne_zero _ _
  have he_ne : Complex.exp (-Complex.I * y) ≠ 0 := Complex.exp_ne_zero _
  have hexp : Complex.exp (-Complex.I * (z + y)) =
      Complex.exp (-Complex.I * z) * Complex.exp (-Complex.I * y) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]
  have hnum : deriv (fun w ↦ theta1 w τ) 0 *
      (qPow τ (-1 / 8) * (Complex.exp (-Complex.I * z) * Complex.exp (-Complex.I * y)) *
        theta3 (z + y) τ) =
      (qPow τ (-1 / 8) * Complex.exp (-Complex.I * y)) *
        (deriv (fun w ↦ theta1 w τ) 0 * Complex.exp (-Complex.I * z) * theta3 (z + y) τ) := by
    ring
  have hden : theta1 z τ * (qPow τ (-1 / 8) * Complex.exp (-Complex.I * y) * theta3 y τ) =
      (qPow τ (-1 / 8) * Complex.exp (-Complex.I * y)) * (theta1 z τ * theta3 y τ) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hq_ne he_ne)]

/-- Codiscrete-functional-equation form of the $\theta_3$-quotient meromorphic decomposition:
if $f$ is meromorphic on $\mathbb{C}$ with only simple poles, `P` is a complete
$\Lambda$-inequivalent pole set, $f(z) = -f(z + \pi) = -e^{2iy} f(z + \pi\tau)$ codiscretely, and
$e^{2iy} \neq -q^{m + 1/2}$ ($m \in \mathbb{Z}$), then $f$ agrees codiscretely and at every point
of analyticity with
$\frac{\theta_1'(0\mid\tau)}{\theta_3(y\mid\tau)}
\sum_{a \in P} \mathrm{res}(f; a)\,\frac{\theta_3(z + y - a\mid\tau)}{\theta_1(z - a\mid\tau)}$.
-/
theorem theta3_meromorphic_decomposition_codiscrete {f : ℂ → ℂ} {y τ : ℂ} {P : Finset ℂ}
    (hτ : 0 < τ.im) (hf_mero : MeromorphicOn f Set.univ)
    (hf_poles : ∀ w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt f w)
    (hP : IsCompleteModPeriodPoleSet τ f P)
    (hpi : f =ᶠ[Filter.codiscreteWithin Set.univ] fun z ↦ -f (z + Real.pi))
    (htau : f =ᶠ[Filter.codiscreteWithin Set.univ]
      fun z ↦ -Complex.exp (2 * Complex.I * y) * f (z + Real.pi * τ))
    (hy : ∀ m : ℤ, Complex.exp (2 * Complex.I * y) ≠ -qPow τ ((m : ℂ) + 1 / 2)) :
    (f =ᶠ[Filter.codiscreteWithin Set.univ]
        fun z ↦ deriv (fun w ↦ theta1 w τ) 0 / theta3 y τ *
          ∑ a ∈ P, TauCeti.Contour.residue f a * (theta3 (z + y - a) τ / theta1 (z - a) τ)) ∧
      ∀ z : ℂ, AnalyticAt ℂ f z →
        f z = deriv (fun w ↦ theta1 w τ) 0 / theta3 y τ *
          ∑ a ∈ P, TauCeti.Contour.residue f a * (theta3 (z + y - a) τ / theta1 (z - a) τ) := by
  let y' : ℂ := y + (Real.pi + Real.pi * τ) / 2
  let F : ℂ → ℂ := fun z ↦ Complex.exp (-Complex.I * z) * f z
  have hexp_an : ∀ w : ℂ, AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (-Complex.I * z)) w := fun w ↦
    (Complex.differentiable_exp.comp
      (differentiable_const (-Complex.I) |>.mul differentiable_id)).analyticAt w
  have hF_mero : MeromorphicOn F Set.univ := fun w _ ↦
    (hexp_an w).meromorphicAt.mul (hf_mero w (Set.mem_univ w))
  have hF_ord : ∀ w : ℂ, meromorphicOrderAt F w = meromorphicOrderAt f w := fun w ↦ by
    have hexp_ord : meromorphicOrderAt (fun z : ℂ ↦ Complex.exp (-Complex.I * z)) w = 0 := by
      have hne : Complex.exp (-Complex.I * w) ≠ 0 := Complex.exp_ne_zero _
      have han : analyticOrderAt (fun z : ℂ ↦ Complex.exp (-Complex.I * z)) w = 0 :=
        (hexp_an w).analyticOrderAt_eq_zero.mpr hne
      rw [(hexp_an w).meromorphicOrderAt_eq, han]
      rfl
    rw [show F = (fun z ↦ Complex.exp (-Complex.I * z)) * f from rfl,
      meromorphicOrderAt_mul (hexp_an w).meromorphicAt (hf_mero w (Set.mem_univ w)), hexp_ord,
      zero_add]
  have hF_poles : ∀ w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt F w := fun w ↦
    (hF_ord w).symm ▸ hf_poles w
  have hP_F : IsCompleteModPeriodPoleSet τ F P := by
    refine ⟨fun a ha ↦ (hF_ord a).symm ▸ hP.1 a ha, hP.2.1, fun w hw ↦ ?_⟩
    rw [hF_ord w] at hw
    exact hP.2.2 w hw
  have hF_pi : F =ᶠ[Filter.codiscreteWithin Set.univ] fun z ↦ F (z + Real.pi) := by
    filter_upwards [hpi] with z hz
    dsimp only [F]
    have hexp : Complex.exp (-Complex.I * (z + Real.pi)) = -Complex.exp (-Complex.I * z) := by
      rw [show -Complex.I * (z + Real.pi) = -Complex.I * z - Real.pi * Complex.I by ring,
        sub_eq_add_neg, Complex.exp_add, Complex.exp_neg_pi_mul_I, mul_neg_one]
    conv_lhs => rw [hz]
    rw [hexp]
    ring
  have hF_tau : F =ᶠ[Filter.codiscreteWithin Set.univ]
      fun z ↦ Complex.exp (2 * Complex.I * y') * F (z + Real.pi * τ) := by
    filter_upwards [htau] with z hz
    dsimp only [F, y']
    have hexp : Complex.exp (2 * Complex.I * (y + (Real.pi + Real.pi * τ) / 2)) *
        Complex.exp (-Complex.I * (z + Real.pi * τ)) =
        -Complex.exp (-Complex.I * z) * Complex.exp (2 * Complex.I * y) := by
      rw [← Complex.exp_add,
        show 2 * Complex.I * (y + (Real.pi + Real.pi * τ) / 2) +
            -Complex.I * (z + Real.pi * τ) =
          Real.pi * Complex.I + (-Complex.I * z + 2 * Complex.I * y) by ring,
        Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_add]
      ring
    conv_lhs => rw [hz]
    linear_combination f (z + Real.pi * τ) * (-hexp)
  have hy' : ∀ m : ℤ, Complex.exp (2 * Complex.I * y') ≠ qParam τ ^ m := fun m hm ↦ by
    dsimp only [y'] at hm
    have hexp : Complex.exp (2 * Complex.I * (y + (Real.pi + Real.pi * τ) / 2)) =
        -Complex.exp (2 * Complex.I * y) * Complex.exp (Real.pi * Complex.I * τ) := by
      rw [show 2 * Complex.I * (y + (Real.pi + Real.pi * τ) / 2) =
          Real.pi * Complex.I + (2 * Complex.I * y + Real.pi * Complex.I * τ) by ring,
        Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_add]
      ring
    rw [hexp] at hm
    have hq_inv : qParam τ ^ m * Complex.exp (-(Real.pi * Complex.I * τ)) =
        qPow τ ((m : ℂ) - 1 / 2) := by
      rw [← qPow_intCast, qPow_def, qPow_def, ← Complex.exp_add]
      congr 1; ring
    have heq : Complex.exp (2 * Complex.I * y) = -qPow τ (((m - 1 : ℤ) : ℂ) + 1 / 2) := by
      have hmul : Complex.exp (Real.pi * Complex.I * τ) *
          Complex.exp (-(Real.pi * Complex.I * τ)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have hstep : Complex.exp (2 * Complex.I * y) = -qPow τ ((m : ℂ) - 1 / 2) := by
        calc Complex.exp (2 * Complex.I * y)
            = Complex.exp (2 * Complex.I * y) *
                (Complex.exp (Real.pi * Complex.I * τ) *
                  Complex.exp (-(Real.pi * Complex.I * τ))) := by rw [hmul, mul_one]
          _ = -((-Complex.exp (2 * Complex.I * y) * Complex.exp (Real.pi * Complex.I * τ)) *
                Complex.exp (-(Real.pi * Complex.I * τ))) := by ring
          _ = -(qParam τ ^ m * Complex.exp (-(Real.pi * Complex.I * τ))) := by rw [hm]
          _ = -qPow τ ((m : ℂ) - 1 / 2) := by rw [hq_inv]
      rw [hstep]
      congr 2; push_cast; ring
    exact hy (m - 1) heq
  have hdec := kronecker_decomposition_codiscrete hτ hF_mero hF_poles hP_F hF_pi hF_tau hy'
  have hres_F : ∀ a : ℂ,
      TauCeti.Contour.residue F a = Complex.exp (-Complex.I * a) * TauCeti.Contour.residue f a := by
    intro a
    by_cases hfa_lt : meromorphicOrderAt f a < 0
    · have hfa_ge := hf_poles a
      lift meromorphicOrderAt f a to ℤ using hfa_lt.ne_top with k hk
      have hk_neg : meromorphicOrderAt f a = -1 := by
        rw [← hk]
        have h1 : k < 0 := WithTop.coe_lt_zero.mp (hk ▸ hfa_lt)
        have h2 : (-1 : ℤ) ≤ k := by exact_mod_cast (hk ▸ hfa_ge : ((-1 : ℤ) : WithTop ℤ) ≤ k)
        exact congrArg WithTop.some (by omega : k = -1)
      have hFa_neg : meromorphicOrderAt F a = -1 := (hF_ord a).trans hk_neg
      rw [TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hFa_neg,
        TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hk_neg]
      have hFa_mero : MeromorphicAt F a := hF_mero a (Set.mem_univ a)
      have hfa_mero : MeromorphicAt f a := hf_mero a (Set.mem_univ a)
      have hlim1 : Filter.Tendsto (fun z ↦ (z - a) * F z) (nhdsWithin a {a}ᶜ)
          (𝓝 (meromorphicTrailingCoeffAt F a)) := by
        have ht := hFa_mero.tendsto_nhds_meromorphicTrailingCoeffAt
        rw [hFa_neg] at ht
        simpa [Pi.mul_def] using ht
      have hlim2 : Filter.Tendsto (fun z ↦ Complex.exp (-Complex.I * z) * ((z - a) * f z))
          (nhdsWithin a {a}ᶜ)
          (𝓝 (Complex.exp (-Complex.I * a) * meromorphicTrailingCoeffAt f a)) := by
        have hc : Filter.Tendsto (fun z : ℂ ↦ Complex.exp (-Complex.I * z)) (nhdsWithin a {a}ᶜ)
            (𝓝 (Complex.exp (-Complex.I * a))) :=
          ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto a).mono_left
            nhdsWithin_le_nhds
        have hf_lim : Filter.Tendsto (fun z ↦ (z - a) * f z) (nhdsWithin a {a}ᶜ)
            (𝓝 (meromorphicTrailingCoeffAt f a)) := by
          have ht := hfa_mero.tendsto_nhds_meromorphicTrailingCoeffAt
          rw [hk_neg] at ht
          simpa [Pi.mul_def] using ht
        exact hc.mul hf_lim
      exact tendsto_nhds_unique hlim1 (hlim2.congr fun z ↦ by dsimp [F]; ring)
    · have hfa_nn : 0 ≤ meromorphicOrderAt f a := not_lt.mp hfa_lt
      have hFa_nn : 0 ≤ meromorphicOrderAt F a := (hF_ord a).symm ▸ hfa_nn
      rw [TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg hFa_nn,
        TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg hfa_nn, mul_zero]
  have hsum_eq : ∀ z : ℂ,
      (∑ a ∈ P, TauCeti.Contour.residue F a * kroneckerTheta y' (z - a) τ) =
        Complex.exp (-Complex.I * z) * (deriv (fun w ↦ theta1 w τ) 0 / theta3 y τ *
          ∑ a ∈ P, TauCeti.Contour.residue f a * (theta3 (z + y - a) τ / theta1 (z - a) τ)) := by
    intro z
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hres_F a, show y' = y + (Real.pi + Real.pi * τ) / 2 from rfl,
      kroneckerTheta_shift_halfPeriod_eq_theta3 hτ]
    have hexp : Complex.exp (-Complex.I * a) * Complex.exp (-Complex.I * (z - a)) =
        Complex.exp (-Complex.I * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    have harg : z - a + y = z + y - a := by ring
    rw [harg]
    linear_combination (deriv (fun w ↦ theta1 w τ) 0 * theta3 (z + y - a) τ /
      (theta1 (z - a) τ * theta3 y τ) * TauCeti.Contour.residue f a) * hexp
  refine ⟨?_, fun z hz ↦ ?_⟩
  · filter_upwards [hdec.1] with z hz
    dsimp only [F] at hz
    rw [hsum_eq z] at hz
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hz
  · have hFz : AnalyticAt ℂ F z := (hexp_an z).mul hz
    have hval := hdec.2 z hFz
    dsimp only [F] at hval
    rw [hsum_eq z] at hval
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hval

/-- `Finset`-indexed form of the $\theta_3$-quotient meromorphic decomposition theorem. -/
theorem theta3_meromorphic_decomposition_finset {f : ℂ → ℂ} {y τ : ℂ} {P : Finset ℂ}
    (hτ : 0 < τ.im) (hf_mero : MeromorphicOn f Set.univ)
    (hf_poles : ∀ w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt f w)
    (hP : IsCompleteModPeriodPoleSet τ f P)
    (hpi : ∀ z : ℂ, f z = -f (z + Real.pi))
    (htau : ∀ z : ℂ, f z = -Complex.exp (2 * Complex.I * y) * f (z + Real.pi * τ))
    (hy : ∀ m : ℤ, Complex.exp (2 * Complex.I * y) ≠ -qPow τ ((m : ℂ) + 1 / 2)) :
    ∀ z : ℂ, AnalyticAt ℂ f z →
      f z = deriv (fun w ↦ theta1 w τ) 0 / theta3 y τ *
        ∑ a ∈ P, TauCeti.Contour.residue f a * (theta3 (z + y - a) τ / theta1 (z - a) τ) :=
  (theta3_meromorphic_decomposition_codiscrete hτ hf_mero hf_poles hP
    (Filter.Eventually.of_forall hpi) (Filter.Eventually.of_forall htau) hy).2

/-- `Fin n`-indexed form of the $\theta_3$-quotient meromorphic decomposition theorem: for
$\mathrm{Im}\,\tau > 0$, a meromorphic function $f$ on $\mathbb{C}$ with only simple poles,
complete $\Lambda$-inequivalent pole family `a : Fin n → ℂ`, and
$f(z) = -f(z + \pi) = -e^{2iy} f(z + \pi\tau)$ with
$e^{2iy} \neq -q^{m + 1/2}$ ($m \in \mathbb{Z}$),
$$f(z) = \frac{\theta_1'(0 \mid \tau)}{\theta_3(y \mid \tau)}
  \sum_{k=1}^n \mathrm{res}(f; a_k)\,\frac{\theta_3(z + y - a_k \mid \tau)}
  {\theta_1(z - a_k \mid \tau)}$$
at every point of analyticity. -/
theorem theta3_meromorphic_decomposition {f : ℂ → ℂ} {y τ : ℂ} {n : ℕ} {a : Fin n → ℂ}
    (hτ : 0 < τ.im) (hf_mero : MeromorphicOn f Set.univ)
    (hf_poles : ∀ w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt f w)
    (ha : IsCompleteModPeriodPoleFamily τ f a)
    (hpi : ∀ z : ℂ, f z = -f (z + Real.pi))
    (htau : ∀ z : ℂ, f z = -Complex.exp (2 * Complex.I * y) * f (z + Real.pi * τ))
    (hy : ∀ m : ℤ, Complex.exp (2 * Complex.I * y) ≠ -qPow τ ((m : ℂ) + 1 / 2)) :
    ∀ z : ℂ, AnalyticAt ℂ f z →
      f z = deriv (fun w ↦ theta1 w τ) 0 / theta3 y τ *
        ∑ k : Fin n, TauCeti.Contour.residue f (a k) *
          (theta3 (z + y - a k) τ / theta1 (z - a k) τ) := by
  intro z hz
  rw [theta3_meromorphic_decomposition_finset hτ hf_mero hf_poles ha.isCompleteModPeriodPoleSet
    hpi htau hy z hz]
  congr 1
  exact Finset.sum_map Finset.univ ⟨a, ha.injective⟩
    (fun x ↦ TauCeti.Contour.residue f x * (theta3 (z + y - x) τ / theta1 (z - x) τ))

end Papers.arxiv_2012_01670
