module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adem Kaya, "Application of adapted-bubbles
   to the Helmholtz equation with large wave numbers in 2d", arXiv:2011.11021,
   https://arxiv.org/abs/2011.11021, DOI: https://doi.org/10.4208/nmtma.OA-2022-0083. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2011_11021.OneDimRFB
public import Papers.arxiv_2011_11021.OneDimRFBExact

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# 1D Linear FEM Stencil, Taylor Truncation Error, and Pollution Analysis

This module formalizes the one-dimensional linear finite element finite-difference stencil,
genuine two-element and global uniform-mesh interior assembly, $C^8$ Taylor truncation error
expansion, explicit uniform plane-wave remainder bounds, pollution divergence at fixed $c h$, and
pollution control under bounded $c^2 h$ from Section 3.3 of Adem Kaya, *Application of
adapted-bubbles to the Helmholtz equation with large wave numbers in 2d* (`arXiv:2011.11021v2`),
under standard Lean axioms.

## Main declarations

* `femStencilDiscrete1D`, `femStencil1D`, `twoElem_fem_pairing_eq_femStencilDiscrete1D`,
  `uniformMesh_fem_pairing_eq_femStencilDiscrete1D`, `sin_helmholtz_bvp`: 3-point standard 1D
  linear FEM Helmholtz operator, genuine two-element variational assembly via `helmholtzElemForm1D`,
  global uniform-mesh interior assembly on `[0, 1]`, and the exact homogeneous plane wave BVP.
* `femTaylorLead1D`, `femStencil1D_sub_helmholtzOp1D_sub_lead_isBigO`,
  `femStencil1D_sub_lead_isBigO_of_helmholtz`: genuine Taylor expansion of the 1D linear FEM
  stencil for arbitrary `ContDiff ℝ 8` functions via `taylor_integral_remainder`.
* `femStencil1D_sin_eq`, `femTaylorLead1D_sin_eq`, `cos_taylor2_remainder_bound`,
  `femStencil1D_sin_truncation_bound`, `femStencil1D_sin_truncation_isBigO`,
  `fem_pollution_divergence_of_fixed_ch`, `fem_pollution_bounded_of_cSqH`: exact plane-wave
  stencil identity, explicit uniform remainder bounds, $O(h^6)$ asymptotic bound, pollution
  blow-up at fixed $c h = \kappa > 0$, and mitigation under bounded $c^2 h$.

## Source correspondence

* Section 3.3 (Eqs. (10)–(12)): 1D linear FEM stencil, Taylor truncation error, and pollution
  effect analysis.
-/

public section

open scoped Topology
open Filter

namespace Papers.arxiv_2011_11021

/-! ### 1. 1D Linear FEM Stencil and Genuine Two-Element Assembly -/

/-- Discrete 3-point standard 1D linear FEM operator scaled by $1 / h$ at an interior node. -/
noncomputable def femStencilDiscrete1D (c h U_prev U_curr U_next : ℝ) : ℝ :=
  -(U_next - 2 * U_curr + U_prev) / h ^ 2 - c ^ 2 * (U_next + 4 * U_curr + U_prev) / 6

theorem femStencilDiscrete1D_def (c h U_prev U_curr U_next : ℝ) :
    femStencilDiscrete1D c h U_prev U_curr U_next =
      -(U_next - 2 * U_curr + U_prev) / h ^ 2 - c ^ 2 * (U_next + 4 * U_curr + U_prev) / 6 := by
  rfl

/-- Continuum 3-point standard 1D linear FEM operator applied to $u : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def femStencil1D (c h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  femStencilDiscrete1D c h (u (x - h)) (u x) (u (x + h))

theorem femStencil1D_def (c h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    femStencil1D c h u x = femStencilDiscrete1D c h (u (x - h)) (u x) (u (x + h)) := by
  rfl

@[simp, grind =]
theorem femStencil1D_apply (c h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    femStencil1D c h u x =
      -(u (x + h) - 2 * u x + u (x - h)) / h ^ 2 -
        c ^ 2 * (u (x + h) + 4 * u x + u (x - h)) / 6 := by
  rfl

private theorem helmholtzElemForm1D_linear_pair {c a b U₀ U₁ : ℝ} (hab : a ≠ b) (j : Fin 2) :
    helmholtzElemForm1D c a b
        (fun x ↦ U₀ * localShape1D a b 0 x + U₁ * localShape1D a b 1 x)
        (localShape1D a b j) =
      U₀ * ((if (0 : Fin 2) = j then 1 else -1) / (b - a) -
          c ^ 2 * ((if (0 : Fin 2) = j then 2 else 1) * (b - a) / 6)) +
        U₁ * ((if (1 : Fin 2) = j then 1 else -1) / (b - a) -
          c ^ 2 * ((if (1 : Fin 2) = j then 2 else 1) * (b - a) / 6)) := by
  have hc0 : ContDiff ℝ 1 (localShape1D a b 0) := (contDiff_localShape1D a b 0).of_le le_top
  have hc1 : ContDiff ℝ 1 (localShape1D a b 1) := (contDiff_localShape1D a b 1).of_le le_top
  have hcj : ContDiff ℝ 1 (localShape1D a b j) := (contDiff_localShape1D a b j).of_le le_top
  have hadd := helmholtzElemForm1D_add_left_of_contDiff c a b
    (u₁ := fun x ↦ U₀ * localShape1D a b 0 x)
    (u₂ := fun x ↦ U₁ * localShape1D a b 1 x)
    (contDiff_const.mul hc0) (contDiff_const.mul hc1) hcj
  have hfun : (fun x ↦ U₀ * localShape1D a b 0 x + U₁ * localShape1D a b 1 x) =
      (fun x ↦ U₀ * localShape1D a b 0 x) + (fun x ↦ U₁ * localShape1D a b 1 x) := rfl
  rw [hfun, hadd, helmholtzElemForm1D_smul_left, helmholtzElemForm1D_smul_left]
  have h0 := localShape1D_elem_integrals hab 0 j
  have h1 := localShape1D_elem_integrals hab 1 j
  rw [helmholtzElemForm1D_def, helmholtzElemForm1D_def, h0.1, h0.2, h1.1, h1.2]

/-- Genuine two-element variational assembly of the 3-point 1D linear FEM stencil: pairing the
nodal linear trial function on $[x_j - h, x_j]$ and $[x_j, x_j + h]$ with the hat test functions
at $x_j$ and scaling by $1 / h$ reproduces `femStencilDiscrete1D` identically. -/
theorem twoElem_fem_pairing_eq_femStencilDiscrete1D {c h x_j U_prev U_curr U_next : ℝ}
    (hh : 0 < h) :
    (helmholtzElemForm1D c (x_j - h) x_j
        (fun x ↦ U_prev * localShape1D (x_j - h) x_j 0 x +
          U_curr * localShape1D (x_j - h) x_j 1 x)
        (localShape1D (x_j - h) x_j 1) +
      helmholtzElemForm1D c x_j (x_j + h)
        (fun x ↦ U_curr * localShape1D x_j (x_j + h) 0 x +
          U_next * localShape1D x_j (x_j + h) 1 x)
        (localShape1D x_j (x_j + h) 0)) / h =
      femStencilDiscrete1D c h U_prev U_curr U_next := by
  have hL : x_j - h ≠ x_j := by linarith
  have hR : x_j ≠ x_j + h := by linarith
  rw [helmholtzElemForm1D_linear_pair hL 1, helmholtzElemForm1D_linear_pair hR 0]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, h01, h10]
  have hsubL : x_j - (x_j - h) = h := by ring
  have hsubR : x_j + h - x_j = h := by ring
  rw [hsubL, hsubR, femStencilDiscrete1D_def]
  field_simp [hh.ne']
  ring

/-- Global interior assembly on `uniformMesh1D (n + 1)` over $[0, 1]$: for any interior node
index $j$ ($1 \le j \le n + 1$), the global Helmholtz pairing `helmholtzBilin1D` between the
nodal interpolant `nodalInterp1D M u` and the hat basis function `nodalHat1D M j`, divided by
the uniform step $h = 1 / (n + 2)$, equals `femStencilDiscrete1D` evaluated at the three
consecutive nodal values. -/
theorem uniformMesh_fem_pairing_eq_femStencilDiscrete1D {n : ℕ} (c : ℝ) (u : ℝ → ℝ)
    {j : Fin (n + 3)} (hj0 : 0 < j.1) (hj_last : j.1 < n + 2) :
    let M := uniformMesh1D (n + 1)
    let h := 1 / ((n : ℝ) + 2)
    let j_prev : Fin (n + 3) := ⟨j.1 - 1, by omega⟩
    let j_next : Fin (n + 3) := ⟨j.1 + 1, by omega⟩
    helmholtzBilin1D c (nodalInterp1D M u) (nodalHat1D M j) / h =
      femStencilDiscrete1D c h (u (M.node j_prev)) (u (M.node j)) (u (M.node j_next)) := by
  intro M h j_prev j_next
  have hh_pos : 0 < h := by
    change 0 < 1 / ((n : ℝ) + 2)
    positivity
  have hL : IsPiecewiseAffine1D M (nodalInterp1D M u) := isPiecewiseAffine1D_nodalInterp1D M u
  have hJ : IsPiecewiseAffine1D M (nodalHat1D M j) := isPiecewiseAffine1D_nodalHat1D M j
  have hL' := hL
  have hJ' := hJ
  rw [isPiecewiseAffine1D_def] at hL' hJ'
  let kL : Fin (n + 2) := ⟨j.1 - 1, by omega⟩
  let kR : Fin (n + 2) := ⟨j.1, by omega⟩
  have hkL_cast : kL.castSucc = j_prev := by ext; simp [kL, j_prev]
  have hkL_succ : kL.succ = j := by ext; simp only [kL, Fin.val_succ]; omega
  have hkR_cast : kR.castSucc = j := by ext; simp [kR]
  have hkR_succ : kR.succ = j_next := by ext; simp [kR, j_next]
  have hlenL : M.node kL.succ - M.node kL.castSucc = h := by
    have he := uniformMesh1D_elem_length (n + 1) kL
    convert he using 1
    simp only [h, Nat.cast_add, Nat.cast_one]
    ring
  have hlenR : M.node kR.succ - M.node kR.castSucc = h := by
    have he := uniformMesh1D_elem_length (n + 1) kR
    convert he using 1
    simp only [h, Nat.cast_add, Nat.cast_one]
    ring
  have hnodeL : M.node j - h = M.node j_prev := by
    rw [← hkL_succ, ← hkL_cast]
    linarith [hlenL]
  have hnodeR : M.node j + h = M.node j_next := by
    rw [← hkR_cast, ← hkR_succ]
    linarith [hlenR]
  have hsum : helmholtzBilin1D c (nodalInterp1D M u) (nodalHat1D M j) =
      ∑ k : Fin (n + 2), helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ)
        (nodalInterp1D M u) (nodalHat1D M j) := by
    have hduv : IntervalIntegrable (fun x ↦ deriv (nodalInterp1D M u) x * deriv (nodalHat1D M j) x)
        MeasureTheory.volume 0 1 := by
      have hsub : ∀ k : Fin (n + 2),
          IntervalIntegrable (fun x ↦ deriv (nodalInterp1D M u) x * deriv (nodalHat1D M j) x)
            MeasureTheory.volume (M.node k.castSucc) (M.node k.succ) := fun k ↦ by
        obtain ⟨α₁, β₁, h₁⟩ := hL'.2 k
        obtain ⟨α₂, β₂, h₂⟩ := hJ'.2 k
        have hconst : IntervalIntegrable (fun _ : ℝ ↦ β₁ * β₂)
            MeasureTheory.volume (M.node k.castSucc) (M.node k.succ) :=
          intervalIntegrable_const
        refine hconst.congr_uIoo fun x hx ↦ ?_
        rw [Set.uIoo_of_le (M.elem_le k)] at hx
        have hd1 : deriv (nodalInterp1D M u) x = β₁ := by
          have hloc : nodalInterp1D M u =ᶠ[nhds x] fun y ↦ α₁ + β₁ * y :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨Set.Ioo (M.node k.castSucc) (M.node k.succ),
                Ioo_mem_nhds hx.1 hx.2, fun y hy ↦ h₁ y (Set.Ioo_subset_Icc_self hy)⟩
          rw [hloc.deriv_eq]
          exact (by simpa using (hasDerivAt_id x).const_mul β₁ |>.const_add α₁ :
            HasDerivAt (fun y ↦ α₁ + β₁ * y) β₁ x).deriv
        have hd2 : deriv (nodalHat1D M j) x = β₂ := by
          have hloc : nodalHat1D M j =ᶠ[nhds x] fun y ↦ α₂ + β₂ * y :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨Set.Ioo (M.node k.castSucc) (M.node k.succ),
                Ioo_mem_nhds hx.1 hx.2, fun y hy ↦ h₂ y (Set.Ioo_subset_Icc_self hy)⟩
          rw [hloc.deriv_eq]
          exact (by simpa using (hasDerivAt_id x).const_mul β₂ |>.const_add α₂ :
            HasDerivAt (fun y ↦ α₂ + β₂ * y) β₂ x).deriv
        rw [hd1, hd2]
      let f : ℕ → ℝ := fun m ↦ if hm : m < n + 3 then M.node ⟨m, hm⟩ else 1
      have hfin := IntervalIntegrable.trans_iterate
        (μ := MeasureTheory.volume) (f := fun x ↦ deriv (nodalInterp1D M u) x *
          deriv (nodalHat1D M j) x) (a := f) (n := n + 2) fun m hm ↦ by
          have hm1 : m < n + 3 := by omega
          have hm2 : m + 1 < n + 3 := by omega
          have hsubm := hsub ⟨m, hm⟩
          have hc1 : (⟨m, hm⟩ : Fin (n + 2)).castSucc = ⟨m, hm1⟩ := rfl
          have hc2 : (⟨m, hm⟩ : Fin (n + 2)).succ = ⟨m + 1, hm2⟩ := rfl
          simp only [f, hm1, hm2, ↓reduceDIte]
          rwa [← hc1, ← hc2]
      have hf0 : f 0 = 0 := by simp [f, M.node_zero]
      have hfl : f (n + 2) = 1 := by
        have hlt : n + 2 < n + 3 := by omega
        simpa [f, hlt, Fin.last] using M.node_last
      simpa [hf0, hfl] using hfin
    have huv : IntervalIntegrable (fun x ↦ nodalInterp1D M u x * nodalHat1D M j x)
        MeasureTheory.volume 0 1 :=
      (hL'.1.mul hJ'.1).intervalIntegrable_of_Icc zero_le_one
    exact helmholtzBilin1D_eq_sum_elem M c hduv huv
  have hterm : ∀ k : Fin (n + 2),
      helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ)
        (nodalInterp1D M u) (nodalHat1D M j) =
        if k = kL then
          helmholtzElemForm1D c (M.node j - h) (M.node j)
            (fun x ↦ u (M.node j_prev) * localShape1D (M.node j - h) (M.node j) 0 x +
              u (M.node j) * localShape1D (M.node j - h) (M.node j) 1 x)
            (localShape1D (M.node j - h) (M.node j) 1)
        else if k = kR then
          helmholtzElemForm1D c (M.node j) (M.node j + h)
            (fun x ↦ u (M.node j) * localShape1D (M.node j) (M.node j + h) 0 x +
              u (M.node j_next) * localShape1D (M.node j) (M.node j + h) 1 x)
            (localShape1D (M.node j) (M.node j + h) 0)
        else 0 := fun k ↦ by
    have helem : ∀ f g : ℝ → ℝ, Set.EqOn (nodalInterp1D M u) f
        (Set.Icc (M.node k.castSucc) (M.node k.succ)) →
        Set.EqOn (nodalHat1D M j) g (Set.Icc (M.node k.castSucc) (M.node k.succ)) →
        helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ)
          (nodalInterp1D M u) (nodalHat1D M j) =
          helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ) f g := fun f g hf hg ↦ by
      rw [helmholtzElemForm1D_def, helmholtzElemForm1D_def]
      have hint1 : ∫ x in M.node k.castSucc..M.node k.succ,
          deriv (nodalInterp1D M u) x * deriv (nodalHat1D M j) x =
          ∫ x in M.node k.castSucc..M.node k.succ, deriv f x * deriv g x := by
        refine intervalIntegral.integral_congr_Ioo_of_le (M.elem_le k) fun x hx ↦ ?_
        have hloc1 : nodalInterp1D M u =ᶠ[nhds x] f :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Set.Ioo (M.node k.castSucc) (M.node k.succ), Ioo_mem_nhds hx.1 hx.2,
              fun y hy ↦ hf (Set.Ioo_subset_Icc_self hy)⟩
        have hloc2 : nodalHat1D M j =ᶠ[nhds x] g :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Set.Ioo (M.node k.castSucc) (M.node k.succ), Ioo_mem_nhds hx.1 hx.2,
              fun y hy ↦ hg (Set.Ioo_subset_Icc_self hy)⟩
        rw [hloc1.deriv_eq, hloc2.deriv_eq]
      have hint2 : ∫ x in M.node k.castSucc..M.node k.succ,
          nodalInterp1D M u x * nodalHat1D M j x =
          ∫ x in M.node k.castSucc..M.node k.succ, f x * g x := by
        refine intervalIntegral.integral_congr_Ioo_of_le (M.elem_le k) fun x hx ↦ ?_
        rw [hf (Set.Ioo_subset_Icc_self hx), hg (Set.Ioo_subset_Icc_self hx)]
      rw [hint1, hint2]
    by_cases hkL : k = kL
    · subst hkL
      simp only [↓reduceIte]
      have hcongr := helem
        (fun x ↦ u (M.node j_prev) * localShape1D (M.node kL.castSucc) (M.node kL.succ) 0 x +
          u (M.node j) * localShape1D (M.node kL.castSucc) (M.node kL.succ) 1 x)
        (localShape1D (M.node kL.castSucc) (M.node kL.succ) 1)
        (fun x hx ↦ by
          rw [nodalInterp1D_elem_eq M u kL hx]
          simp [localShape1D_zero, localShape1D_one, hkL_cast, hkL_succ])
        (fun x hx ↦ by
          rw [nodalHat1D_elem_formula M j kL hx, hkL_cast, hkL_succ]
          have hne : j ≠ j_prev := fun h ↦ by
            have := congrArg Fin.val h
            simp only [j_prev] at this
            omega
          simp [hne, localShape1D_one])
      rw [hcongr, hkL_cast, hkL_succ, ← hnodeL]
    · by_cases hkR : k = kR
      · subst hkR
        simp only [hkL, ↓reduceIte]
        have hcongr := helem
          (fun x ↦ u (M.node j) * localShape1D (M.node kR.castSucc) (M.node kR.succ) 0 x +
            u (M.node j_next) * localShape1D (M.node kR.castSucc) (M.node kR.succ) 1 x)
          (localShape1D (M.node kR.castSucc) (M.node kR.succ) 0)
          (fun x hx ↦ by
            rw [nodalInterp1D_elem_eq M u kR hx]
            simp [localShape1D_zero, localShape1D_one, hkR_cast, hkR_succ])
          (fun x hx ↦ by
            rw [nodalHat1D_elem_formula M j kR hx, hkR_cast, hkR_succ]
            simp [localShape1D_zero])
        rw [hcongr, hkR_cast, hkR_succ, ← hnodeR]
      · simp only [hkL, hkR, ↓reduceIte]
        have hne1 : j ≠ k.castSucc := fun h ↦ hkR (Fin.ext (by
          have := congrArg Fin.val h
          simpa [kR, Fin.val_castSucc] using this.symm))
        have hne2 : j ≠ k.succ := fun h ↦ hkL (Fin.ext (by
          have := congrArg Fin.val h
          simp only [kL, Fin.val_succ] at this ⊢
          omega))
        have hzero : Set.EqOn (nodalHat1D M j) (fun _ ↦ 0)
            (Set.Icc (M.node k.castSucc) (M.node k.succ)) := fun x hx ↦ by
          rw [nodalHat1D_elem_formula M j k hx]
          simp [hne1, hne2]
        rw [helem (nodalInterp1D M u) (fun _ ↦ 0) (fun _ _ ↦ rfl) hzero]
        simp
  have hkLR : kL ≠ kR := fun h ↦ by
    have := congrArg Fin.val h
    simp only [kL, kR] at this
    omega
  rw [hsum]
  simp_rw [hterm]
  have hsum2 : ∑ x ∈ Finset.univ.erase kL,
      (if x = kR then
        helmholtzElemForm1D c (M.node j) (M.node j + h)
          (fun x ↦ u (M.node j) * localShape1D (M.node j) (M.node j + h) 0 x +
            u (M.node j_next) * localShape1D (M.node j) (M.node j + h) 1 x)
          (localShape1D (M.node j) (M.node j + h) 0)
      else 0) =
      helmholtzElemForm1D c (M.node j) (M.node j + h)
        (fun x ↦ u (M.node j) * localShape1D (M.node j) (M.node j + h) 0 x +
          u (M.node j_next) * localShape1D (M.node j) (M.node j + h) 1 x)
        (localShape1D (M.node j) (M.node j + h) 0) := by
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_erase, hkLR.symm]
  have hsplit : ∑ k : Fin (n + 2),
      (if k = kL then
        helmholtzElemForm1D c (M.node j - h) (M.node j)
          (fun x ↦ u (M.node j_prev) * localShape1D (M.node j - h) (M.node j) 0 x +
            u (M.node j) * localShape1D (M.node j - h) (M.node j) 1 x)
          (localShape1D (M.node j - h) (M.node j) 1)
      else if k = kR then
        helmholtzElemForm1D c (M.node j) (M.node j + h)
          (fun x ↦ u (M.node j) * localShape1D (M.node j) (M.node j + h) 0 x +
            u (M.node j_next) * localShape1D (M.node j) (M.node j + h) 1 x)
          (localShape1D (M.node j) (M.node j + h) 0)
      else 0) =
      helmholtzElemForm1D c (M.node j - h) (M.node j)
        (fun x ↦ u (M.node j_prev) * localShape1D (M.node j - h) (M.node j) 0 x +
          u (M.node j) * localShape1D (M.node j - h) (M.node j) 1 x)
        (localShape1D (M.node j - h) (M.node j) 1) +
      helmholtzElemForm1D c (M.node j) (M.node j + h)
        (fun x ↦ u (M.node j) * localShape1D (M.node j) (M.node j + h) 0 x +
          u (M.node j_next) * localShape1D (M.node j) (M.node j + h) 1 x)
        (localShape1D (M.node j) (M.node j + h) 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kL)]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase kL,
        (if x = kL then
          helmholtzElemForm1D c (M.node j - h) (M.node j)
            (fun x ↦ u (M.node j_prev) * localShape1D (M.node j - h) (M.node j) 0 x +
              u (M.node j) * localShape1D (M.node j - h) (M.node j) 1 x)
            (localShape1D (M.node j - h) (M.node j) 1)
        else if x = kR then
          helmholtzElemForm1D c (M.node j) (M.node j + h)
            (fun x ↦ u (M.node j) * localShape1D (M.node j) (M.node j + h) 0 x +
              u (M.node j_next) * localShape1D (M.node j) (M.node j + h) 1 x)
            (localShape1D (M.node j) (M.node j + h) 0)
        else 0) =
        ∑ x ∈ Finset.univ.erase kL,
          (if x = kR then
            helmholtzElemForm1D c (M.node j) (M.node j + h)
              (fun x ↦ u (M.node j) * localShape1D (M.node j) (M.node j + h) 0 x +
                u (M.node j_next) * localShape1D (M.node j) (M.node j + h) 1 x)
              (localShape1D (M.node j) (M.node j + h) 0)
          else 0) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : x ≠ kL := Finset.ne_of_mem_erase hx
      simp [hne]
    rw [hrest, hsum2]
  rw [hsplit]
  exact twoElem_fem_pairing_eq_femStencilDiscrete1D hh_pos

/-- Exact homogeneous plane wave $u(x) = \sin(c x)$ satisfies $-u'' - c^2 u = 0$ everywhere with
Dirichlet boundary values $u(0) = 0$ and $u(1) = \sin c$. -/
theorem sin_helmholtz_bvp (c x : ℝ) :
    helmholtzOp1D c (fun t ↦ Real.sin (c * t)) x = 0 ∧
      Real.sin (c * 0) = 0 ∧ Real.sin (c * 1) = Real.sin c := by
  refine ⟨?_, by simp, by simp⟩
  rw [helmholtzOp1D_apply]
  have hd1 : deriv (fun t ↦ Real.sin (c * t)) = fun t ↦ c * Real.cos (c * t) := by
    ext t
    have h : HasDerivAt (fun s ↦ Real.sin (c * s)) (Real.cos (c * t) * c) t :=
      (Real.hasDerivAt_sin (c * t)).comp t (by simpa using (hasDerivAt_id t).const_mul c)
    simpa [mul_comm] using h.deriv
  have hd2 : HasDerivAt (fun t ↦ c * Real.cos (c * t)) (-(c ^ 2 * Real.sin (c * x))) x := by
    have hcos : HasDerivAt (fun t ↦ Real.cos (c * t)) (-Real.sin (c * x) * c) x :=
      (Real.hasDerivAt_cos (c * x)).comp x (by simpa using (hasDerivAt_id x).const_mul c)
    convert hcos.const_mul c using 1
    ring
  rw [hd1]
  have hd2x : deriv (fun t ↦ c * Real.cos (c * t)) x = -(c ^ 2 * Real.sin (c * x)) := hd2.deriv
  rw [hd2x]
  ring

/-! ### 2. 1D Linear FEM Taylor Truncation Error and Pollution Analysis -/

/-- Leading Taylor truncation differential polynomial for the standard 1D linear FEM stencil:
$\tau_{\mathrm{lead}}(x) = -\frac{c^2 h^2}{6} u'' -
\left(\frac{c^2 h^4}{72} + \frac{h^2}{12}\right) u^{(4)} - \frac{h^4}{360} u^{(6)}$. -/
noncomputable def femTaylorLead1D (c h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(c ^ 2 * h ^ 2 / 6) * iteratedDeriv 2 u x -
    (c ^ 2 * h ^ 4 / 72 + h ^ 2 / 12) * iteratedDeriv 4 u x -
    (h ^ 4 / 360) * iteratedDeriv 6 u x

theorem femTaylorLead1D_def (c h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    femTaylorLead1D c h u x =
      -(c ^ 2 * h ^ 2 / 6) * iteratedDeriv 2 u x -
        (c ^ 2 * h ^ 4 / 72 + h ^ 2 / 12) * iteratedDeriv 4 u x -
        (h ^ 4 / 360) * iteratedDeriv 6 u x := by
  rfl

private theorem symmetric_sum_taylor_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 8 u) (x : ℝ) :
    (fun h : ℝ ↦ (u (x + h) + u (x - h)) -
        (2 * u x + h ^ 2 * iteratedDeriv 2 u x + (h ^ 4 / 12) * iteratedDeriv 4 u x +
          (h ^ 6 / 360) * iteratedDeriv 6 u x)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 8) := by
  let g : ℝ → ℝ := fun t ↦ u (x + t) + u (x - t)
  have hg_cont : ContDiff ℝ 8 g :=
    (hu.comp (contDiff_const.add contDiff_id)).add (hu.comp (contDiff_const.sub contDiff_id))
  have hg_deriv : ∀ k : ℕ, k ≤ 8 →
      iteratedDeriv k g 0 = (1 + (-1 : ℝ) ^ k) * iteratedDeriv k u x := fun k hk ↦ by
    have hk8 : (k : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hk
    have h1 : ContDiffAt ℝ k (fun t ↦ u (x + t)) 0 :=
      (hu.comp (contDiff_const.add contDiff_id)).contDiffAt.of_le hk8
    have h2 : ContDiffAt ℝ k (fun t ↦ u (x - t)) 0 :=
      (hu.comp (contDiff_const.sub contDiff_id)).contDiffAt.of_le hk8
    have hadd : iteratedDeriv k g 0 =
        iteratedDeriv k (fun t ↦ u (x + t)) 0 + iteratedDeriv k (fun t ↦ u (x - t)) 0 := by
      change iteratedDeriv k ((fun t ↦ u (x + t)) + (fun t ↦ u (x - t))) 0 = _
      exact iteratedDeriv_add h1 h2
    have hd_plus : iteratedDeriv k (fun t ↦ u (x + t)) 0 = iteratedDeriv k u x := by
      simpa using congrArg (fun f : ℝ → ℝ ↦ f 0) (iteratedDeriv_comp_const_add k u x)
    have hd_minus : iteratedDeriv k (fun t ↦ u (x - t)) 0 =
        (-1 : ℝ) ^ k * iteratedDeriv k u x := by
      simpa [smul_eq_mul] using
        congrArg (fun f : ℝ → ℝ ↦ f 0) (iteratedDeriv_comp_const_sub k u x)
    rw [hadd, hd_plus, hd_minus]
    ring
  have hg0 : iteratedDeriv 0 g 0 = 2 * u x := by
    have h := hg_deriv 0 (by omega)
    norm_num at h ⊢
    linarith
  have hg1 : iteratedDeriv 1 g 0 = 0 := by rw [hg_deriv 1 (by omega)]; ring
  have hg2 : iteratedDeriv 2 g 0 = 2 * iteratedDeriv 2 u x := by
    rw [hg_deriv 2 (by omega)]; ring
  have hg3 : iteratedDeriv 3 g 0 = 0 := by rw [hg_deriv 3 (by omega)]; ring
  have hg4 : iteratedDeriv 4 g 0 = 2 * iteratedDeriv 4 u x := by
    rw [hg_deriv 4 (by omega)]; ring
  have hg5 : iteratedDeriv 5 g 0 = 0 := by rw [hg_deriv 5 (by omega)]; ring
  have hg6 : iteratedDeriv 6 g 0 = 2 * iteratedDeriv 6 u x := by
    rw [hg_deriv 6 (by omega)]; ring
  have hg7 : iteratedDeriv 7 g 0 = 0 := by rw [hg_deriv 7 (by omega)]; ring
  have hcont8 : Continuous (iteratedDeriv 8 g) := hg_cont.continuous_iteratedDeriv 8 le_rfl
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖iteratedDeriv 8 g t‖ ≤ M := by
    obtain ⟨t₀, _, ht₀⟩ := (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).exists_isMaxOn
      ⟨(0 : ℝ), by norm_num⟩ hcont8.norm.continuousOn
    exact ⟨‖iteratedDeriv 8 g t₀‖, fun t ht ↦ ht₀ ht⟩
  have hpoly : ∀ h : ℝ, h ≠ 0 → taylorWithinEval g 7 (Set.uIcc 0 h) 0 h =
      2 * u x + h ^ 2 * iteratedDeriv 2 u x + (h ^ 4 / 12) * iteratedDeriv 4 u x +
        (h ^ 6 / 360) * iteratedDeriv 6 u x := fun h hh0 ↦ by
    have hu_diff : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) h) := uniqueDiffOn_uIcc (Ne.symm hh0)
    have heq : ∀ k : ℕ, k ≤ 7 →
        iteratedDerivWithin k g (Set.uIcc 0 h) 0 = iteratedDeriv k g 0 := fun k hk ↦ by
      refine iteratedDerivWithin_eq_iteratedDeriv hu_diff ?_ Set.left_mem_uIcc
      exact (hg_cont.contDiffAt (x := 0)).of_le (by norm_cast; omega)
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      sub_zero, smul_eq_mul]
    rw [heq 0 (by omega), heq 1 (by omega), heq 2 (by omega), heq 3 (by omega),
      heq 4 (by omega), heq 5 (by omega), heq 6 (by omega), heq 7 (by omega)]
    rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7]
    norm_num [Nat.factorial]
    ring
  rw [Asymptotics.isBigO_iff]
  refine ⟨M / 5040, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  by_cases hh0 : h = 0
  · subst hh0
    simp [show u x + u x - 2 * u x = 0 from by ring]
  · have htay := taylor_integral_remainder (f := g) (x := h) (x₀ := 0) (n := 7)
      (hg_cont.contDiffOn (s := Set.uIcc 0 h))
    rw [hpoly h hh0] at htay
    have hrem : g h - (2 * u x + h ^ 2 * iteratedDeriv 2 u x +
        (h ^ 4 / 12) * iteratedDeriv 4 u x + (h ^ 6 / 360) * iteratedDeriv 6 u x) =
        ∫ t in (0 : ℝ)..h, ((h - t) ^ 7 / 5040) * iteratedDeriv 8 g t := by
      rw [htay]
      refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
      have hu_diff : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) h) := uniqueDiffOn_uIcc (Ne.symm hh0)
      have h8 : iteratedDerivWithin 8 g (Set.uIcc 0 h) t = iteratedDeriv 8 g t :=
        iteratedDerivWithin_eq_iteratedDeriv hu_diff hg_cont.contDiffAt
          (Set.Ioo_subset_Icc_self ht)
      rw [smul_eq_mul, h8]
      norm_num [Nat.factorial]
    have hg_eq : u (x + h) + u (x - h) = g h := rfl
    rw [hg_eq, hrem]
    have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) h,
        ‖((h - t) ^ 7 / 5040) * iteratedDeriv 8 g t‖ ≤ (|h| ^ 7 / 5040) * M := by
      intro t ht
      have ht_uIcc : t ∈ Set.uIcc (0 : ℝ) h := Set.uIoc_subset_uIcc ht
      have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 := by
        rcases Set.mem_uIcc.mp ht_uIcc with ⟨ht0, hth⟩ | ⟨hth, ht0⟩
        · exact ⟨by linarith, hth.trans (abs_lt.mp hh).2.le⟩
        · exact ⟨(abs_lt.mp hh).1.le.trans hth, by linarith⟩
      have hht : |h - t| ≤ |h| := by
        rcases Set.mem_uIcc.mp ht_uIcc with ⟨ht0, hth⟩ | ⟨hth, ht0⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr hth), abs_of_nonneg (ht0.trans hth)]; linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr hth), abs_of_nonpos (hth.trans ht0)]; linarith
      rw [norm_mul, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 5040)]
      exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hht 7)
        (by norm_num)) (hM t ht_Icc) (norm_nonneg _) (by positivity)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    refine hint.trans_eq ?_
    rw [Real.norm_eq_abs, abs_pow, sub_zero]
    ring

/-- Genuine $C^8$ Taylor truncation error expansion of the 1D linear FEM stencil: for any
$u \in C^8(\mathbb{R})$ and any $c, x \in \mathbb{R}$,
$\mathrm{femStencil1D}(c, h, u, x) - \mathcal{L}u(x) - \tau_{\mathrm{lead}}(x) = O(h^6)$ as
$h \to 0$ ($h \neq 0$). -/
theorem femStencil1D_sub_helmholtzOp1D_sub_lead_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 8 u)
    (c x : ℝ) :
    (fun h : ℝ ↦ (femStencil1D c h u x - helmholtzOp1D c u x) - femTaylorLead1D c h u x) =O[𝓝[≠] 0]
      (fun h : ℝ ↦ h ^ 6) := by
  let P : ℝ → ℝ := fun h ↦
    2 * u x + h ^ 2 * iteratedDeriv 2 u x + (h ^ 4 / 12) * iteratedDeriv 4 u x +
      (h ^ 6 / 360) * iteratedDeriv 6 u x
  let E : ℝ → ℝ := fun h ↦ (u (x + h) + u (x - h)) - P h
  have hE : E =O[𝓝 0] (fun h : ℝ ↦ h ^ 8) := symmetric_sum_taylor_isBigO hu x
  have hdiv : (fun h : ℝ ↦ -E h / h ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ 6) := by
    rw [Asymptotics.isBigO_iff] at hE ⊢
    rcases hE with ⟨C, hC⟩
    refine ⟨|C|, ?_⟩
    filter_upwards [hC] with h hh
    by_cases hh0 : h = 0
    · subst hh0
      simp
    · simp only [Real.norm_eq_abs, abs_pow] at hh ⊢
      rw [abs_div, abs_neg, abs_pow, div_le_iff₀ (pow_pos (abs_pos.mpr hh0) 2)]
      have h1 : |E h| ≤ |C| * |h| ^ 8 :=
        hh.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (abs_nonneg _) 8))
      calc |E h| ≤ |C| * |h| ^ 8 := h1
        _ = |C| * |h| ^ 6 * |h| ^ 2 := by ring
  have hmass : (fun h : ℝ ↦ -(c ^ 2 / 6) * E h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 6) := by
    have hE6 : E =O[𝓝 0] (fun h : ℝ ↦ h ^ 6) := by
      refine hE.trans ?_
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul]
      have hsq : |h| ^ 2 ≤ 1 := by nlinarith [abs_nonneg h]
      calc |h| ^ 8 = |h| ^ 2 * |h| ^ 6 := by ring
        _ ≤ 1 * |h| ^ 6 := mul_le_mul_of_nonneg_right hsq (pow_nonneg (abs_nonneg _) 6)
        _ = |h| ^ 6 := one_mul _
    exact hE6.const_mul_left _
  have htail : (fun h : ℝ ↦ -(c ^ 2 / 6) * (P h - 2 * u x - h ^ 2 * iteratedDeriv 2 u x -
      (h ^ 4 / 12) * iteratedDeriv 4 u x)) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 6) := by
    let K : ℝ := -(c ^ 2 / 6) * (iteratedDeriv 6 u x / 360)
    rw [Asymptotics.isBigO_iff]
    refine ⟨|K|, ?_⟩
    filter_upwards with h
    have hK : -(c ^ 2 / 6) * (P h - 2 * u x - h ^ 2 * iteratedDeriv 2 u x -
        (h ^ 4 / 12) * iteratedDeriv 4 u x) = K * h ^ 6 := by
      dsimp [P, K]; ring
    rw [hK, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow]
  have htot := ((hdiv.mono nhdsWithin_le_nhds).add (hmass.mono nhdsWithin_le_nhds)).add htail
  refine htot.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h (hh0 : h ≠ 0)
  have hsum : u (x + h) + u (x - h) = P h + E h := by dsimp [E]; ring
  have hP : P h = 2 * u x + h ^ 2 * iteratedDeriv 2 u x + (h ^ 4 / 12) * iteratedDeriv 4 u x +
      (h ^ 6 / 360) * iteratedDeriv 6 u x := rfl
  rw [femStencil1D_apply, helmholtzOp1D_def, femTaylorLead1D_def]
  have huadd : u (x + h) - 2 * u x + u (x - h) = (u (x + h) + u (x - h)) - 2 * u x := by ring
  have huadd2 : u (x + h) + 4 * u x + u (x - h) = (u (x + h) + u (x - h)) + 4 * u x := by ring
  rw [huadd, huadd2, hsum, hP]
  field_simp [hh0]
  ring

/-- When $u \in C^8(\mathbb{R})$ solves $-u''(x) - c^2 u(x) = 0$ at $x$, the 1D linear FEM
truncation residual satisfies `femStencil1D c h u x - femTaylorLead1D c h u x = O(h^6)`. -/
theorem femStencil1D_sub_lead_isBigO_of_helmholtz {u : ℝ → ℝ} (hu : ContDiff ℝ 8 u)
    {c x : ℝ} (hhelm : helmholtzOp1D c u x = 0) :
    (fun h : ℝ ↦ femStencil1D c h u x - femTaylorLead1D c h u x) =O[𝓝[≠] 0]
      (fun h : ℝ ↦ h ^ 6) := by
  have h := femStencil1D_sub_helmholtzOp1D_sub_lead_isBigO hu c x
  have h0 : (fun h : ℝ ↦ femStencil1D c h u x - femTaylorLead1D c h u x) =
      fun h : ℝ ↦ (femStencil1D c h u x - helmholtzOp1D c u x) - femTaylorLead1D c h u x := by
    ext t
    rw [hhelm, sub_zero]
  rwa [h0]

/-- Exact trigonometric closed form for the 1D linear FEM stencil evaluated on the plane wave
$u(t) = \sin(c t)$. -/
theorem femStencil1D_sin_eq (c h x : ℝ) :
    femStencil1D c h (fun t ↦ Real.sin (c * t)) x =
      Real.sin (c * x) *
        (2 * (1 - Real.cos (c * h)) / h ^ 2 - c ^ 2 * (2 + Real.cos (c * h)) / 3) := by
  rw [femStencil1D_apply]
  have hadd : Real.sin (c * (x + h)) + Real.sin (c * (x - h)) =
      2 * Real.sin (c * x) * Real.cos (c * h) := by
    rw [show c * (x + h) = c * x + c * h by ring, show c * (x - h) = c * x - c * h by ring,
      Real.sin_add, Real.sin_sub]
    ring
  have h1 : Real.sin (c * (x + h)) - 2 * Real.sin (c * x) + Real.sin (c * (x - h)) =
      (Real.sin (c * (x + h)) + Real.sin (c * (x - h))) - 2 * Real.sin (c * x) := by ring
  have h2 : Real.sin (c * (x + h)) + 4 * Real.sin (c * x) + Real.sin (c * (x - h)) =
      (Real.sin (c * (x + h)) + Real.sin (c * (x - h))) + 4 * Real.sin (c * x) := by ring
  rw [h1, h2, hadd]
  ring

/-- Substitution of $u(t) = \sin(c t)$ into `femTaylorLead1D` yields the exact plane-wave
leading truncation polynomial $\sin(c x)\left(\frac{c^4 h^2}{12} - \frac{c^6 h^4}{90}\right)$. -/
theorem femTaylorLead1D_sin_eq (c h x : ℝ) :
    femTaylorLead1D c h (fun t ↦ Real.sin (c * t)) x =
      Real.sin (c * x) * (c ^ 4 * h ^ 2 / 12 - c ^ 6 * h ^ 4 / 90) := by
  have hd_even : ∀ m : ℕ,
      iteratedDeriv (2 * m) (fun t ↦ Real.sin (c * t)) x =
        (-1 : ℝ) ^ m * c ^ (2 * m) * Real.sin (c * x) := fun m ↦ by
    have hcomp := iteratedDeriv_comp_const_mul (n := 2 * m) (f := Real.sin)
      (Real.contDiff_sin.of_le le_top) c
    have hval := congrArg (fun f : ℝ → ℝ ↦ f x) hcomp
    rw [Real.iteratedDeriv_even_sin m] at hval
    simpa [Pi.mul_apply, Pi.pow_apply, mul_comm, mul_left_comm, mul_assoc] using hval
  have h2 : iteratedDeriv 2 (fun t ↦ Real.sin (c * t)) x = -(c ^ 2 * Real.sin (c * x)) := by
    simpa using hd_even 1
  have h4 : iteratedDeriv 4 (fun t ↦ Real.sin (c * t)) x = c ^ 4 * Real.sin (c * x) := by
    simpa using hd_even 2
  have h6 : iteratedDeriv 6 (fun t ↦ Real.sin (c * t)) x = -(c ^ 6 * Real.sin (c * x)) := by
    have h := hd_even 3
    norm_num at h
    exact h
  rw [femTaylorLead1D_def, h2, h4, h6]
  ring

private theorem cos_taylor_even_remainder_bound (n : ℕ) (s : ℝ) :
    |Real.cos s - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * s ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)| ≤
      |s| ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) := by
  let P : ℝ := ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * s ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)
  have hpoly : ∀ (m : ℕ) (hs : s ≠ 0),
      taylorWithinEval Real.cos (2 * m + 1) (Set.uIcc 0 s) 0 s =
        ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * s ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) := by
    intro m hs
    have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) s) := uniqueDiffOn_uIcc (Ne.symm hs)
    have heq : ∀ k : ℕ,
        iteratedDerivWithin k Real.cos (Set.uIcc 0 s) 0 = iteratedDeriv k Real.cos 0 := fun k ↦
      iteratedDerivWithin_eq_iteratedDeriv hu Real.contDiff_cos.contDiffAt Set.left_mem_uIcc
    rw [taylor_within_apply]
    simp_rw [sub_zero, smul_eq_mul, heq]
    have hderiv_val : ∀ j : ℕ,
        ((Nat.factorial j : ℝ)⁻¹ * s ^ j) * iteratedDeriv j Real.cos 0 =
          if Even j then (-1 : ℝ) ^ (j / 2) * s ^ j / (Nat.factorial j : ℝ) else 0 := fun j ↦ by
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk : k + k = 2 * k := by omega
        rw [hk]
        simp only [even_two, Even.mul_right, ↓reduceIte, Nat.mul_div_right _ zero_lt_two]
        have hcos := congrArg (fun f : ℝ → ℝ ↦ f 0) (Real.iteratedDeriv_even_cos k)
        change iteratedDeriv (2 * k) Real.cos 0 = (-1 : ℝ) ^ k * Real.cos 0 at hcos
        rw [Real.cos_zero, mul_one] at hcos
        rw [hcos]
        ring
      · simp only [Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k), ↓reduceIte]
        have hcos := congrArg (fun f : ℝ → ℝ ↦ f 0) (Real.iteratedDeriv_odd_cos k)
        change iteratedDeriv (2 * k + 1) Real.cos 0 = (-1 : ℝ) ^ (k + 1) * Real.sin 0 at hcos
        rw [Real.sin_zero, mul_zero] at hcos
        rw [hcos, mul_zero]
    simp_rw [hderiv_val]
    have hsum_even : ∀ N : ℕ,
        ∑ j ∈ Finset.range (2 * N),
          (if Even j then (-1 : ℝ) ^ (j / 2) * s ^ j / (Nat.factorial j : ℝ) else 0) =
        ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * s ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hodd : ¬ Even (2 * q + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one q)
        have hev : Even (2 * q) := even_two.mul_right q
        simp [hodd, hev]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    exact hsum_even (m + 1)
  cases n with
  | zero =>
    simpa [P] using Real.abs_cos_le_one s
  | succ m =>
    by_cases hs : s = 0
    · subst hs
      change |Real.cos 0 -
          ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (0 : ℝ) ^ (2 * k) /
            (Nat.factorial (2 * k) : ℝ)| ≤
        |(0 : ℝ)| ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ)
      rw [Real.cos_zero, Finset.sum_range_succ']
      simp
    · let N : ℕ := 2 * (m + 1)
      have hdeg : 2 * m + 1 + 1 = N := by dsimp [N]; omega
      have hpoly_m := hpoly m hs
      have htay :=
        taylor_integral_remainder (f := Real.cos) (x := s) (x₀ := 0) (n := 2 * m + 1)
          (Real.contDiff_cos.contDiffOn (s := Set.uIcc 0 s))
      rw [hpoly_m, hdeg] at htay
      have hrem : Real.cos s - P =
          ∫ t in (0 : ℝ)..s, ((s - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) *
            iteratedDeriv N Real.cos t := by
        change Real.cos s -
            ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * s ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) =
          _
        rw [htay]
        refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
        have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) s) := uniqueDiffOn_uIcc (Ne.symm hs)
        have hN : iteratedDerivWithin N Real.cos (Set.uIcc 0 s) t =
            iteratedDeriv N Real.cos t :=
          iteratedDerivWithin_eq_iteratedDeriv hu Real.contDiff_cos.contDiffAt
            (Set.Ioo_subset_Icc_self ht)
        rw [smul_eq_mul, hN]
        have hsub : 2 * m + 1 = N - 1 := by dsimp [N]; omega
        rw [hsub]
      rw [hrem]
      have hint_pos : ∫ t in (0 : ℝ)..|s|,
          (|s| - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ) =
          |s| ^ N / (Nat.factorial N : ℝ) := by
        have hcont : Continuous (fun t ↦ (|s| - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) :=
          ((continuous_const.sub continuous_id).pow (N - 1)).div_const _
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t ↦ -((|s| - t) ^ N / (Nat.factorial N : ℝ)))
          (f' := fun t ↦ (|s| - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) (fun t _ ↦ by
            have h1 : HasDerivAt (fun y ↦ |s| - y) (-1) t := (hasDerivAt_id t).const_sub |s|
            have hN1 : (N - 1) + 1 = N := by dsimp [N]; omega
            have hfac : (Nat.factorial N : ℝ) = (N : ℝ) * (Nat.factorial (N - 1) : ℝ) := by
              conv_lhs => rw [← hN1, Nat.factorial_succ, Nat.cast_mul, hN1]
            have hN0 : (N : ℝ) ≠ 0 := by dsimp [N]; positivity
            have hfac0 : (Nat.factorial (N - 1) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hpow := ((((hasDerivAt_pow N (|s| - t)).comp t h1).div_const
              (Nat.factorial N : ℝ)).neg)
            have hder : -(↑N * (|s| - t) ^ (N - 1) * -1 / ↑N.factorial) =
                (|s| - t) ^ (N - 1) / ↑(N - 1).factorial := by
              rw [hfac]
              field_simp [hN0, hfac0]
            have hfn : (-fun x ↦ ((fun x ↦ x ^ N) ∘ HSub.hSub |s|) x / (Nat.factorial N : ℝ)) =
                fun t ↦ -((|s| - t) ^ N / (Nat.factorial N : ℝ)) := rfl
            rw [hfn, hder] at hpow
            exact hpow)
          (hcont.intervalIntegrable 0 |s|)
        rw [hftc]
        have hNpos : 0 < N := by dsimp [N]; omega
        simp [hNpos.ne']
      have hbound : ‖∫ t in (0 : ℝ)..s,
            ((s - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) * iteratedDeriv N Real.cos t‖ ≤
          |s| ^ N / (Nat.factorial N : ℝ) := by
        have hN_cos : ∀ t : ℝ, iteratedDeriv N Real.cos t = (-1 : ℝ) ^ (m + 1) * Real.cos t :=
          fun t ↦ congrArg (fun f : ℝ → ℝ ↦ f t) (Real.iteratedDeriv_even_cos (m + 1))
        have h_cont : Continuous (fun t ↦
            ((s - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) * iteratedDeriv N Real.cos t) := by
          simp_rw [hN_cos]; fun_prop
        rcases le_or_gt 0 s with hs0 | hs0
        · rw [Real.norm_eq_abs, intervalIntegral.integral_of_le hs0]
          have hi : ‖∫ t in Set.Ioc 0 s,
                ((s - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) *
                  iteratedDeriv N Real.cos t‖ ≤
              ∫ t in Set.Ioc 0 s,
                ‖((s - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) *
                  iteratedDeriv N Real.cos t‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
          rw [← Real.norm_eq_abs]
          refine hi.trans ?_
          have hint : MeasureTheory.IntegrableOn
              (fun t ↦ ‖((s - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) *
                iteratedDeriv N Real.cos t‖)
              (Set.Ioc 0 s) :=
            h_cont.norm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          have hint2 : MeasureTheory.IntegrableOn
              (fun t ↦ (s - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) (Set.Ioc 0 s) :=
            (((continuous_const.sub continuous_id).pow (N - 1)).div_const
              _).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          have hle : ∫ t in Set.Ioc 0 s,
                ‖((s - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) *
                  iteratedDeriv N Real.cos t‖ ≤
              ∫ t in Set.Ioc 0 s, (s - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ) := by
            refine MeasureTheory.setIntegral_mono_on hint hint2 measurableSet_Ioc fun t ht ↦ ?_
            rw [norm_mul, Real.norm_eq_abs, abs_div, abs_pow,
              abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _) :
                (0 : ℝ) < (Nat.factorial (N - 1) : ℝ)),
              abs_of_nonneg (sub_nonneg.mpr ht.2)]
            have hsub_nonneg : 0 ≤ s - t := sub_nonneg.mpr ht.2
            have hcos : |iteratedDeriv N Real.cos t| ≤ 1 := Real.abs_iteratedDeriv_cos_le_one N t
            simpa using mul_le_mul_of_nonneg_left hcos
              (div_nonneg (pow_nonneg hsub_nonneg _) (Nat.cast_nonneg _))
          refine hle.trans_eq ?_
          have habs : |s| = s := abs_of_nonneg hs0
          rw [← intervalIntegral.integral_of_le hs0]
          conv_lhs => rw [← habs]
          rw [hint_pos]
        · have hsneg : 0 ≤ -s := by linarith
          have hsymm : (∫ t in (0 : ℝ)..s,
                ((s - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) *
                  iteratedDeriv N Real.cos t) =
              -(∫ t in s..0,
                ((s - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) *
                  iteratedDeriv N Real.cos t) :=
            intervalIntegral.integral_symm s 0
          have habs_norm : ‖∫ t in (0 : ℝ)..s,
                ((s - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) *
                  iteratedDeriv N Real.cos t‖ =
              ‖∫ t in (0 : ℝ)..(-s),
                ((t + s) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) *
                  iteratedDeriv N Real.cos (-t)‖ := by
            rw [hsymm, norm_neg, intervalIntegral.integral_of_le hs0.le]
            have hcomp := intervalIntegral.integral_comp_neg
              (fun t ↦ ((s - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) *
                iteratedDeriv N Real.cos t)
              (a := 0) (b := -s)
            simp only [neg_zero, neg_neg, sub_neg_eq_add] at hcomp
            rw [← intervalIntegral.integral_of_le hs0.le, ← hcomp]
            congr 1
            rw [intervalIntegral.integral_congr fun t _ ↦ ?_]
            ring_nf
          rw [habs_norm, intervalIntegral.integral_of_le hsneg]
          have hi : ‖∫ t in Set.Ioc 0 (-s),
                ((t + s) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) *
                  iteratedDeriv N Real.cos (-t)‖ ≤
              ∫ t in Set.Ioc 0 (-s),
                ‖((t + s) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) *
                  iteratedDeriv N Real.cos (-t)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
          refine hi.trans ?_
          have hint : MeasureTheory.IntegrableOn
              (fun t ↦ ‖((t + s) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) *
                iteratedDeriv N Real.cos (-t)‖)
              (Set.Ioc 0 (-s)) := by
            have hc : Continuous
                (fun t ↦ ‖((t + s) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) *
                  iteratedDeriv N Real.cos (-t)‖) := by
              simp_rw [hN_cos]; fun_prop
            exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          have hint2 : MeasureTheory.IntegrableOn
              (fun t ↦ (-s - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) (Set.Ioc 0 (-s)) :=
            (((continuous_const.sub continuous_id).pow (N - 1)).div_const
              _).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          have hle : ∫ t in Set.Ioc 0 (-s),
                ‖((t + s) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)) *
                  iteratedDeriv N Real.cos (-t)‖ ≤
              ∫ t in Set.Ioc 0 (-s), (-s - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ) := by
            refine MeasureTheory.setIntegral_mono_on hint hint2 measurableSet_Ioc fun t ht ↦ ?_
            rw [norm_mul, Real.norm_eq_abs, abs_div, abs_pow,
              abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _) :
                (0 : ℝ) < (Nat.factorial (N - 1) : ℝ))]
            have hsub_nonneg : 0 ≤ -s - t := by linarith [ht.2]
            have habs_t : |t + s| = -s - t := by
              rw [show t + s = -(-s - t) by ring, abs_neg, abs_of_nonneg hsub_nonneg]
            rw [habs_t]
            have hcos : |iteratedDeriv N Real.cos (-t)| ≤ 1 :=
              Real.abs_iteratedDeriv_cos_le_one N (-t)
            simpa using mul_le_mul_of_nonneg_left hcos
              (by positivity : 0 ≤ (-s - t) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ))
          refine hle.trans_eq ?_
          have habs_s : |s| = -s := abs_of_neg hs0
          rw [← intervalIntegral.integral_of_le hsneg, ← habs_s, hint_pos]
      simpa [Real.norm_eq_abs, N] using hbound

private theorem cos_taylor6_remainder_bound (s : ℝ) :
    |Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)| ≤ s ^ 8 / 40320 := by
  have h := cos_taylor_even_remainder_bound 4 s
  have hsum : ∑ k ∈ Finset.range 4, (-1 : ℝ) ^ k * s ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) =
      1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
    ring
  have hsq : |s| ^ (2 * 4) = s ^ 8 := by
    have : |s| ^ (2 * 4) = (|s| ^ 2) ^ 4 := by ring
    rw [this, sq_abs]
    ring
  rw [hsum, hsq] at h
  norm_num [Nat.factorial] at h
  exact h

private theorem cos_taylor4_remainder_bound (s : ℝ) :
    |Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24)| ≤ s ^ 6 / 720 := by
  have h := cos_taylor_even_remainder_bound 3 s
  have hsum : ∑ k ∈ Finset.range 3, (-1 : ℝ) ^ k * s ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) =
      1 - s ^ 2 / 2 + s ^ 4 / 24 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
    ring
  have hsq : |s| ^ (2 * 3) = s ^ 6 := by
    have : |s| ^ (2 * 3) = (|s| ^ 2) ^ 3 := by ring
    rw [this, sq_abs]
    ring
  rw [hsum, hsq] at h
  norm_num [Nat.factorial] at h
  exact h

/-- Explicit second-order cosine remainder bound used by 1D pseudo-bubble truncation estimates. -/
theorem cos_taylor2_remainder_bound (s : ℝ) :
    |Real.cos s - (1 - s ^ 2 / 2)| ≤ s ^ 4 / 24 := by
  have h := cos_taylor_even_remainder_bound 2 s
  have hsum : ∑ k ∈ Finset.range 2, (-1 : ℝ) ^ k * s ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) =
      1 - s ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
    ring
  have hsq : |s| ^ (2 * 2) = s ^ 4 := by
    have : |s| ^ (2 * 2) = (|s| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]
    ring
  rw [hsum, hsq] at h
  norm_num [Nat.factorial] at h
  exact h

/-- Explicit uniform remainder bound for the 1D linear FEM stencil on the plane wave $u(t) =
\sin(c t)$: for all $c, x \in \mathbb{R}$ and $h \neq 0$,
$$\left|\mathrm{femStencil1D}(c, h, \sin(c \cdot), x) - \sin(c x)\left(\frac{c^4 h^2}{12} -
\frac{c^6 h^4}{90}\right)\right| \le \frac{1}{1680} c^8 h^6 |\sin(c x)|.$$ -/
theorem femStencil1D_sin_truncation_bound (c x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    |femStencil1D c h (fun t ↦ Real.sin (c * t)) x -
        Real.sin (c * x) * (c ^ 4 * h ^ 2 / 12 - c ^ 6 * h ^ 4 / 90)| ≤
      (1 / 1680) * c ^ 8 * h ^ 6 * |Real.sin (c * x)| := by
  rw [femStencil1D_sin_eq]
  let s := c * h
  let r₁ := Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
  let r₂ := Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24)
  have hr₁ : |r₁| ≤ s ^ 8 / 40320 := cos_taylor6_remainder_bound s
  have hr₂ : |r₂| ≤ s ^ 6 / 720 := cos_taylor4_remainder_bound s
  have hcos1 : Real.cos (c * h) = 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + r₁ := by
    dsimp [r₁, s]; ring
  have hcos2 : Real.cos (c * h) = 1 - s ^ 2 / 2 + s ^ 4 / 24 + r₂ := by
    dsimp [r₂, s]; ring
  have hid : 2 * (1 - Real.cos (c * h)) / h ^ 2 - c ^ 2 * (2 + Real.cos (c * h)) / 3 -
      (c ^ 4 * h ^ 2 / 12 - c ^ 6 * h ^ 4 / 90) =
      -2 * r₁ / h ^ 2 - c ^ 2 * r₂ / 3 := by
    conv_lhs =>
      lhs; lhs; rw [hcos1]
    conv_lhs =>
      lhs; rhs; rw [hcos2]
    dsimp [s]
    field_simp [hh]
    ring
  rw [show Real.sin (c * x) * (2 * (1 - Real.cos (c * h)) / h ^ 2 -
        c ^ 2 * (2 + Real.cos (c * h)) / 3) -
      Real.sin (c * x) * (c ^ 4 * h ^ 2 / 12 - c ^ 6 * h ^ 4 / 90) =
      Real.sin (c * x) * (-2 * r₁ / h ^ 2 - c ^ 2 * r₂ / 3) by
    rw [← hid]; ring]
  rw [abs_mul]
  have hinner : |-2 * r₁ / h ^ 2 - c ^ 2 * r₂ / 3| ≤ (1 / 1680) * c ^ 8 * h ^ 6 := by
    have htri : |-2 * r₁ / h ^ 2 - c ^ 2 * r₂ / 3| ≤
        |-2 * r₁ / h ^ 2| + |-(c ^ 2 * r₂ / 3)| := by
      have h := abs_add_le (-2 * r₁ / h ^ 2) (-(c ^ 2 * r₂ / 3))
      simpa [sub_eq_add_neg] using h
    have h1 : |-2 * r₁ / h ^ 2| ≤ c ^ 8 * h ^ 6 / 20160 := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (sq_pos_of_ne_zero hh)]
      have h1a : 2 * |r₁| / h ^ 2 ≤ 2 * (s ^ 8 / 40320) / h ^ 2 := by gcongr
      refine h1a.trans_eq ?_
      dsimp [s]
      field_simp [hh]
      ring
    have h2 : |-(c ^ 2 * r₂ / 3)| ≤ c ^ 8 * h ^ 6 / 2160 := by
      rw [abs_neg, abs_div, abs_mul, abs_of_nonneg (sq_nonneg c),
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h2a : c ^ 2 * |r₂| / 3 ≤ c ^ 2 * (s ^ 6 / 720) / 3 := by gcongr
      refine h2a.trans_eq ?_
      dsimp [s]
      ring
    have hsum_le : c ^ 8 * h ^ 6 / 20160 + c ^ 8 * h ^ 6 / 2160 ≤
        (1 / 1680) * c ^ 8 * h ^ 6 := by
      have hc8 : 0 ≤ c ^ 8 * h ^ 6 := by positivity
      linarith
    exact htri.trans ((add_le_add h1 h2).trans hsum_le)
  have hmul := mul_le_mul_of_nonneg_left hinner (abs_nonneg (Real.sin (c * x)))
  refine hmul.trans_eq ?_
  ring

/-- Asymptotic $O(h^6)$ plane-wave truncation expansion for the 1D linear FEM stencil. -/
theorem femStencil1D_sin_truncation_isBigO (c x : ℝ) :
    (fun h : ℝ ↦ femStencil1D c h (fun t ↦ Real.sin (c * t)) x -
        Real.sin (c * x) * (c ^ 4 * h ^ 2 / 12 - c ^ 6 * h ^ 4 / 90)) =O[𝓝[≠] 0]
      (fun h : ℝ ↦ h ^ 6) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(1 / 1680) * c ^ 8 * |Real.sin (c * x)|, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have hb := femStencil1D_sin_truncation_bound c x hh
  have h6 : |h| ^ 6 = h ^ 6 := by
    have : |h| ^ 6 = (|h| ^ 2) ^ 3 := by ring
    rw [this, sq_abs]
    ring
  rw [h6]
  refine hb.trans_eq ?_
  ring

/-- Pollution blow-up for fixed $c h = \kappa > 0$: choosing $h(c) = \kappa / c$ causes the
leading 1D linear FEM pollution amplitude $c^4 h^2 / 12 = (\kappa^2 / 12) c^2$ to tend to
$+\infty$ as $c \to +\infty$. -/
theorem fem_pollution_divergence_of_fixed_ch {κ : ℝ} (hκ : 0 < κ) :
    Filter.Tendsto (fun c : ℝ ↦ c ^ 4 * (κ / c) ^ 2 / 12) Filter.atTop Filter.atTop := by
  have hconst : 0 < κ ^ 2 / 12 := by positivity
  have hrew : (fun c : ℝ ↦ c ^ 4 * (κ / c) ^ 2 / 12) =ᶠ[Filter.atTop]
      fun c : ℝ ↦ (κ ^ 2 / 12) * c ^ 2 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
    field_simp [hc.ne']
  rw [Filter.tendsto_congr' hrew]
  have hsq : Filter.Tendsto (fun c : ℝ ↦ c ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)
  exact Filter.Tendsto.const_mul_atTop hconst hsq

/-- Mitigation of the leading FEM pollution term under $c^2 |h| \le M$, and of the $O(c^6 h^4)$
term once the $c^4 h^2$ term is eliminated under $c^{3/2} |h| \le M$. -/
theorem fem_pollution_bounded_of_cSqH {c h M : ℝ} (_hM : 0 ≤ M) :
    (c ^ 2 * |h| ≤ M → c ^ 4 * h ^ 2 / 12 ≤ M ^ 2 / 12) ∧
      (0 ≤ c → c ^ (3 / 2 : ℝ) * |h| ≤ M → c ^ 6 * h ^ 4 / 90 ≤ M ^ 4 / 90) := by
  refine ⟨fun hle ↦ ?_, fun hc hle ↦ ?_⟩
  · have hsq : (c ^ 2 * |h|) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    have hid : c ^ 4 * h ^ 2 = (c ^ 2 * |h|) ^ 2 := by
      have : |h| ^ 2 = h ^ 2 := sq_abs h
      calc c ^ 4 * h ^ 2 = c ^ 4 * |h| ^ 2 := by rw [this]
        _ = (c ^ 2 * |h|) ^ 2 := by ring
    rw [hid]
    exact div_le_div_of_nonneg_right hsq (by norm_num)
  · have h4 : (c ^ (3 / 2 : ℝ) * |h|) ^ 4 ≤ M ^ 4 :=
      pow_le_pow_left₀ (by positivity) hle 4
    have hc6 : (c ^ (3 / 2 : ℝ)) ^ 4 = c ^ 6 := by
      rw [← Real.rpow_natCast (c ^ (3 / 2 : ℝ)) 4, ← Real.rpow_mul hc]
      norm_num
    have hid : c ^ 6 * h ^ 4 = (c ^ (3 / 2 : ℝ) * |h|) ^ 4 := by
      have hsq : |h| ^ 4 = h ^ 4 := by
        calc |h| ^ 4 = (|h| ^ 2) ^ 2 := by ring
          _ = (h ^ 2) ^ 2 := by rw [sq_abs]
          _ = h ^ 4 := by ring
      rw [mul_pow, hc6, hsq]
    rw [hid]
    exact div_le_div_of_nonneg_right h4 (by norm_num)

end Papers.arxiv_2011_11021
