module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Zhang, Yanhui Lv, "Supercloseness of
   finite element method on a Bakhvalov-type mesh for a singularly perturbed problem with two
   parameters", arXiv:2011.05631, https://arxiv.org/abs/2011.05631. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2011_05631.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Elementwise Piecewise Linear Calculus, Inverse Inequalities, and Linß Identity

Pointwise mesh properties of the piecewise linear hat basis functions `θ_i` and Lagrange
interpolants `v^I`, elementwise `P₁` interpolation error bounds in `L^∞`, `L²`, and `H¹`,
classical affine inverse inequalities on `[a, b]`, and the Linß integral identity (Eq. (26)) used
in the convection-term supercloseness analysis.

## Main declarations

- `mesh_pos_of_endpoints`, `mesh_node_mem_Icc`, `exists_mesh_interval_of_mem_Ioo`: structural
  properties of arbitrary strictly increasing meshes on `[0, 1]`.
- `continuous_hatFun`, `hatFun_eq_left_on_Icc`, `hatFun_eq_right_on_Icc`,
  `hatFun_eq_zero_of_outside`, `hasDerivAt_hatFun_of_mem_Ioo`, `lagrangeInterp_eq_on_Icc`,
  `continuous_lagrangeInterp`, `integral_zero_one_eq_sum_mesh`: continuity, elementwise affine
  formulas, interior derivatives, and interval-integral splitting across mesh cells.
- `abs_sub_endpointLinearInterp_le`, `intervalIntegral_sub_endpointLinearInterp_sq_le_sup`,
  `abs_deriv_sub_endpointLinearInterp_le`,
  `intervalIntegral_deriv_sub_endpointLinearInterp_sq_le_sup`: local `P₁` interpolation error
  bounds on `[a, b]` for `C²([a, b])` functions.
- `intervalIntegral_affine_sq`, `affine_eval_sq_le_inv_h`, `affine_slope_sq_le_inv_h_sq`:
  exact `L²` norm and inverse inequalities for affine functions on `[a, b]`.
- `linss_kernel_abs_le`, `linss_integral_identity`: the Linß integral identity (Eq. (26)) and
  sharp bound on its cubic kernel.

## Source correspondence

Corresponds to the finite element calculus ingredients in Sections 2.2, 3, and 4 of Jin Zhang
and Yanhui Lv, *Supercloseness of finite element method on a Bakhvalov-type mesh for a singularly
perturbed problem with two parameters*, `arXiv:2011.05631` (including Eq. (26)).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05631

open MeasureTheory Set

/-! ### Mesh geometry, hat basis continuity, and elementwise affine formulas -/

/-- A mesh `x : Fin (N + 1) → ℝ` with endpoints `x 0 = 0` and `x N = 1` has `0 < N`. -/
theorem mesh_pos_of_endpoints {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) : 0 < N := by
  by_contra hN
  have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
  subst hN0
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  linarith [h0 ▸ hx0]

/-- Every node of a strictly increasing mesh with `x 0 = 0` and `x N = 1` lies in `[0, 1]`. -/
theorem mesh_node_mem_Icc {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) (i : Fin (N + 1)) :
    x i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← hx0]
    exact hx.monotone (Fin.zero_le i)
  · rw [← hx1]
    exact hx.monotone (Fin.le_last i)

/-- Every point of `(0, 1)` outside `Set.range x` lies in some open mesh subinterval
`(x_k, x_{k+1})`. -/
theorem exists_mesh_interval_of_mem_Ioo {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hnot : t ∉ Set.range x) :
    ∃ k : Fin N, t ∈ Ioo (x k.castSucc) (x k.succ) := by
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun j ↦ x j < t
  have h0mem : (0 : Fin (N + 1)) ∈ S := by
    simp [S, hx0, ht.1]
  have hne : S.Nonempty := ⟨0, h0mem⟩
  let m : Fin (N + 1) := S.max' hne
  have hm_mem : m ∈ S := Finset.max'_mem S hne
  have hxm_lt : x m < t := (Finset.mem_filter.mp hm_mem).2
  have hm_lt_N : m.1 < N := by
    by_contra hge
    have hm_last : m = Fin.last N := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hm_last, hx1] at hxm_lt
    linarith [ht.2]
  refine ⟨⟨m.1, hm_lt_N⟩, hxm_lt, ?_⟩
  have hm_succ_not : (⟨m.1 + 1, by omega⟩ : Fin (N + 1)) ∉ S := by
    intro hmem
    have hle := Finset.le_max' S _ hmem
    change m.1 + 1 ≤ m.1 at hle
    omega
  have hge_t : t ≤ x ⟨m.1 + 1, by omega⟩ := by
    by_contra hlt
    exact hm_succ_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)
  have hne_t : t ≠ x ⟨m.1 + 1, by omega⟩ := fun heq ↦ hnot ⟨⟨m.1 + 1, by omega⟩, heq.symm⟩
  exact lt_of_le_of_ne hge_t hne_t

/-- Every piecewise linear hat function `θ_i` on a strictly increasing mesh is continuous on `ℝ`. -/
theorem continuous_hatFun {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (i : Fin (N + 1)) : Continuous (hatFun x i) := by
  by_cases hi0 : 0 < i.1
  · by_cases hiN : i.1 < N
    · have h1 : 0 < x i - x ⟨i.1 - 1, by omega⟩ :=
        sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))
      have h2 : 0 < x ⟨i.1 + 1, by omega⟩ - x i :=
        sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))
      have heq : hatFun x i = fun t ↦
          max 0 (min ((t - x ⟨i.1 - 1, by omega⟩) / (x i - x ⟨i.1 - 1, by omega⟩))
            ((x ⟨i.1 + 1, by omega⟩ - t) / (x ⟨i.1 + 1, by omega⟩ - x i))) := by
        ext t; rw [hatFun_def]
        by_cases hlt : t < x i
        · rw [ite_eq_left hlt, dite_eq_left hi0]
          have hLlt1 : (t - x ⟨i.1 - 1, by omega⟩) / (x i - x ⟨i.1 - 1, by omega⟩) < 1 :=
            (div_lt_one h1).mpr (by linarith)
          have hRgt1 : 1 < (x ⟨i.1 + 1, by omega⟩ - t) / (x ⟨i.1 + 1, by omega⟩ - x i) :=
            (one_lt_div h2).mpr (by linarith)
          rw [min_eq_left (hLlt1.trans hRgt1).le]
          by_cases hge : x ⟨i.1 - 1, by omega⟩ ≤ t
          · rw [ite_eq_left hge, max_eq_right (div_nonneg (sub_nonneg.mpr hge) h1.le)]
          · rw [ite_eq_right hge,
              max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le)]
        · rw [ite_eq_right hlt, dite_eq_left hiN]
          have hLge1 : 1 ≤ (t - x ⟨i.1 - 1, by omega⟩) / (x i - x ⟨i.1 - 1, by omega⟩) :=
            (one_le_div h1).mpr (by linarith [not_lt.mp hlt])
          have hRle1 : (x ⟨i.1 + 1, by omega⟩ - t) / (x ⟨i.1 + 1, by omega⟩ - x i) ≤ 1 :=
            (div_le_one h2).mpr (by linarith [not_lt.mp hlt])
          rw [min_eq_right (hRle1.trans hLge1)]
          by_cases hle : t ≤ x ⟨i.1 + 1, by omega⟩
          · rw [ite_eq_left hle, max_eq_right (div_nonneg (sub_nonneg.mpr hle) h2.le)]
          · rw [ite_eq_right hle,
              max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le)]
      rw [heq]; fun_prop
    · have h1 : 0 < x i - x ⟨i.1 - 1, by omega⟩ :=
        sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))
      have heq : hatFun x i = fun t ↦
          max 0 (min 1 ((t - x ⟨i.1 - 1, by omega⟩) / (x i - x ⟨i.1 - 1, by omega⟩))) := by
        ext t; rw [hatFun_def]
        by_cases hlt : t < x i
        · rw [ite_eq_left hlt, dite_eq_left hi0,
            min_eq_right ((div_lt_one h1).mpr (by linarith)).le]
          by_cases hge : x ⟨i.1 - 1, by omega⟩ ≤ t
          · rw [ite_eq_left hge, max_eq_right (div_nonneg (sub_nonneg.mpr hge) h1.le)]
          · rw [ite_eq_right hge,
              max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le)]
        · rw [ite_eq_right hlt, dite_eq_right hiN,
            min_eq_left ((one_le_div h1).mpr (by linarith [not_lt.mp hlt])),
            max_eq_right zero_le_one]
      rw [heq]; fun_prop
  · by_cases hiN : i.1 < N
    · have h2 : 0 < x ⟨i.1 + 1, by omega⟩ - x i :=
        sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))
      have heq : hatFun x i = fun t ↦
          max 0 (min 1 ((x ⟨i.1 + 1, by omega⟩ - t) / (x ⟨i.1 + 1, by omega⟩ - x i))) := by
        ext t; rw [hatFun_def]
        by_cases hlt : t < x i
        · rw [ite_eq_left hlt, dite_eq_right hi0,
            min_eq_left ((one_le_div h2).mpr (by linarith)), max_eq_right zero_le_one]
        · rw [ite_eq_right hlt, dite_eq_left hiN,
            min_eq_right ((div_le_one h2).mpr (by linarith [not_lt.mp hlt]))]
          by_cases hle : t ≤ x ⟨i.1 + 1, by omega⟩
          · rw [ite_eq_left hle, max_eq_right (div_nonneg (sub_nonneg.mpr hle) h2.le)]
          · rw [ite_eq_right hle,
              max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le)]
      rw [heq]; fun_prop
    · have heq : hatFun x i = fun _ ↦ 1 := by ext t; rw [hatFun_def]; split_ifs <;> simp_all
      rw [heq]; exact continuous_const

/-- The Lagrange interpolant `v^I` on a strictly increasing mesh is continuous on `ℝ`. -/
theorem continuous_lagrangeInterp {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (v : ℝ → ℝ) : Continuous (lagrangeInterp x v) := by
  have heq : lagrangeInterp x v = fun t ↦ ∑ i : Fin (N + 1), v (x i) * hatFun x i t :=
    funext fun t ↦ lagrangeInterp_def x v t
  rw [heq]
  have hterm : ∀ i : Fin (N + 1), Continuous fun t ↦ v (x i) * hatFun x i t :=
    fun i ↦ continuous_const.mul (continuous_hatFun hx i)
  fun_prop

/-- On `[x_k, x_{k+1}]`, the left hat basis function `θ_k` equals `(x_{k+1} - t) / (x_{k+1} - x_k)`.
-/
theorem hatFun_eq_left_on_Icc {N : ℕ} {x : Fin (N + 1) → ℝ}
    (k : Fin N) {t : ℝ} (ht : t ∈ Icc (x k.castSucc) (x k.succ)) :
    hatFun x k.castSucc t = (x k.succ - t) / (x k.succ - x k.castSucc) := by
  have hkN : k.castSucc.1 < N := k.isLt
  rw [hatFun_def, ite_eq_right (not_lt.mpr ht.1), dite_eq_left hkN]
  have hidx : (⟨k.castSucc.1 + 1, by omega⟩ : Fin (N + 1)) = k.succ := Fin.ext rfl
  rw [hidx, ite_eq_left ht.2]

/-- On `[x_k, x_{k+1}]`, the right hat basis function `θ_{k+1}` equals
`(t - x_k) / (x_{k+1} - x_k)`. -/
theorem hatFun_eq_right_on_Icc {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (k : Fin N) {t : ℝ} (ht : t ∈ Icc (x k.castSucc) (x k.succ)) :
    hatFun x k.succ t = (t - x k.castSucc) / (x k.succ - x k.castSucc) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [hatFun_self hx k.succ,
      div_self (sub_ne_zero.mpr (ne_of_gt (hx Fin.castSucc_lt_succ)))]
  · have hk0 : 0 < k.succ.1 := Nat.succ_pos k.1
    rw [hatFun_def, ite_eq_left hlt, dite_eq_left hk0]
    have hidx : (⟨k.succ.1 - 1, by omega⟩ : Fin (N + 1)) = k.castSucc :=
      Fin.ext (Nat.add_sub_cancel k.1 1)
    rw [hidx, ite_eq_left ht.1]

/-- Any hat basis function `θ_i` with `i ∉ {k, k+1}` vanishes identically on `[x_k, x_{k+1}]`. -/
theorem hatFun_eq_zero_of_outside {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (k : Fin N) {i : Fin (N + 1)} (hi1 : i ≠ k.castSucc) (hi2 : i ≠ k.succ)
    {t : ℝ} (ht : t ∈ Icc (x k.castSucc) (x k.succ)) :
    hatFun x i t = 0 := by
  rw [hatFun_def]
  have h1 : i.1 ≠ k.1 := fun h ↦ hi1 (Fin.ext h)
  have h2 : i.1 ≠ k.1 + 1 := fun h ↦ hi2 (Fin.ext h)
  by_cases hlt : i.1 < k.1
  · have hiN : i.1 < N := by omega
    have hxi_lt : x i < x k.castSucc := hx (Fin.mk_lt_mk.mpr hlt)
    rw [ite_eq_right (not_lt.mpr (le_trans hxi_lt.le ht.1)), dite_eq_left hiN]
    have hsucc_le : x ⟨i.1 + 1, by omega⟩ ≤ t :=
      le_trans (hx.monotone (Fin.mk_le_mk.mpr (by omega))) ht.1
    by_cases hle : t ≤ x ⟨i.1 + 1, by omega⟩
    · rw [ite_eq_left hle, le_antisymm hle hsucc_le, sub_self, zero_div]
    · rw [ite_eq_right hle]
  · have hgt : k.1 + 1 < i.1 := by omega
    have hi0 : 0 < i.1 := by omega
    have hlt_xi : t < x i := lt_of_le_of_lt ht.2 (hx (Fin.mk_lt_mk.mpr hgt))
    rw [ite_eq_left hlt_xi, dite_eq_left hi0]
    have ht_le_pred : t ≤ x ⟨i.1 - 1, by omega⟩ :=
      le_trans ht.2 (hx.monotone (Fin.mk_le_mk.mpr (by omega)))
    by_cases hge : x ⟨i.1 - 1, by omega⟩ ≤ t
    · rw [ite_eq_left hge, le_antisymm ht_le_pred hge, sub_self, zero_div]
    · rw [ite_eq_right hge]

/-- On each mesh cell `[x_k, x_{k+1}]`, the Lagrange interpolant `v^I` equals the local affine
endpoint interpolant of `v`. -/
theorem lagrangeInterp_eq_on_Icc {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (v : ℝ → ℝ) (k : Fin N) {t : ℝ} (ht : t ∈ Icc (x k.castSucc) (x k.succ)) :
    lagrangeInterp x v t =
      v (x k.castSucc) +
        ((v (x k.succ) - v (x k.castSucc)) / (x k.succ - x k.castSucc)) * (t - x k.castSucc) := by
  rw [lagrangeInterp_def]
  have hne : k.succ ≠ k.castSucc := ne_of_gt Fin.castSucc_lt_succ
  have hm1 : k.castSucc ∈ (Finset.univ : Finset (Fin (N + 1))) := Finset.mem_univ _
  have hm2 : k.succ ∈ (Finset.univ : Finset (Fin (N + 1))).erase k.castSucc :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
  have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin (N + 1))).erase k.castSucc).erase k.succ,
      v (x i) * hatFun x i t = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    rw [hatFun_eq_zero_of_outside hx k hi.2.1 hi.1 ht, mul_zero]
  rw [hrest, add_zero, hatFun_eq_left_on_Icc k ht, hatFun_eq_right_on_Icc hx k ht]
  have hpos : x k.succ - x k.castSucc ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (hx Fin.castSucc_lt_succ))
  field_simp [hpos]
  ring

/-- Interior derivative of a hat basis function `θ_i` on each open mesh subinterval
`(x_k, x_{k+1})`. -/
theorem hasDerivAt_hatFun_of_mem_Ioo {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (k : Fin N) (i : Fin (N + 1)) {t : ℝ} (ht : t ∈ Ioo (x k.castSucc) (x k.succ)) :
    HasDerivAt (hatFun x i)
      (if i = k.succ then (x k.succ - x k.castSucc)⁻¹
       else if i = k.castSucc then -(x k.succ - x k.castSucc)⁻¹
       else 0) t := by
  have hnhds : Ioo (x k.castSucc) (x k.succ) ∈ nhds t := Ioo_mem_nhds ht.1 ht.2
  by_cases hiR : i = k.succ
  · subst hiR; rw [ite_eq_left rfl]
    have heq : hatFun x k.succ =ᶠ[nhds t]
        fun s ↦ (s - x k.castSucc) / (x k.succ - x k.castSucc) :=
      Filter.eventuallyEq_of_mem hnhds fun s hs ↦ hatFun_eq_right_on_Icc hx k ⟨hs.1.le, hs.2.le⟩
    have hd : HasDerivAt (fun s ↦ (s - x k.castSucc) / (x k.succ - x k.castSucc))
        ((x k.succ - x k.castSucc)⁻¹) t := by
      simpa only [one_div] using
        ((hasDerivAt_id' t).sub_const (x k.castSucc)).div_const (x k.succ - x k.castSucc)
    exact hd.congr_of_eventuallyEq heq
  · rw [ite_eq_right hiR]
    by_cases hiL : i = k.castSucc
    · subst hiL; rw [ite_eq_left rfl]
      have heq : hatFun x k.castSucc =ᶠ[nhds t]
          fun s ↦ (x k.succ - s) / (x k.succ - x k.castSucc) :=
        Filter.eventuallyEq_of_mem hnhds fun s hs ↦ hatFun_eq_left_on_Icc k ⟨hs.1.le, hs.2.le⟩
      have hd : HasDerivAt (fun s ↦ (x k.succ - s) / (x k.succ - x k.castSucc))
          (-(x k.succ - x k.castSucc)⁻¹) t := by
        simpa only [zero_sub, neg_div, one_div] using
          ((hasDerivAt_id' t).const_sub (x k.succ)).div_const (x k.succ - x k.castSucc)
      exact hd.congr_of_eventuallyEq heq
    · rw [ite_eq_right hiL]
      have heq : hatFun x i =ᶠ[nhds t] fun _ ↦ 0 :=
        Filter.eventuallyEq_of_mem hnhds fun s hs ↦
          hatFun_eq_zero_of_outside hx k hiL hiR ⟨hs.1.le, hs.2.le⟩
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq

/-- Splitting an interval integral over `[0, 1]` into the sum of integrals over mesh cells
`[x_k, x_{k+1}]`. -/
theorem integral_zero_one_eq_sum_mesh {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) :
    ∫ t in (0 : ℝ)..1, g t = ∑ k : Fin N, ∫ t in x k.castSucc..x k.succ, g t := by
  let f : ℕ → ℝ := fun k ↦ if hk : k < N + 1 then x ⟨k, hk⟩ else 1
  have hf_val : ∀ (k : ℕ) (hk : k < N + 1), f k = x ⟨k, hk⟩ := fun k hk ↦ dite_eq_left hk
  have hint : ∀ k < N, IntervalIntegrable g volume (f k) (f (k + 1)) := by
    intro k hk
    rw [hf_val k (by omega), hf_val (k + 1) (by omega)]
    have hsub : uIcc (x ⟨k, by omega⟩) (x ⟨k + 1, by omega⟩) ⊆ uIcc (0 : ℝ) 1 := by
      have h1 := mesh_node_mem_Icc hx hx0 hx1 ⟨k, by omega⟩
      have h2 := mesh_node_mem_Icc hx hx0 hx1 ⟨k + 1, by omega⟩
      rw [uIcc_of_le (hx.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k))), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc h1.1 h2.2
    exact hg.mono_set hsub
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := f) (f := g) hint
  rw [hf_val 0 (Nat.zero_lt_succ N), show (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 from rfl,
    hx0, hf_val N (Nat.lt_succ_self N),
    show (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N from rfl, hx1] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in f k..f (k + 1), g t) N]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hf_val k.1 (by omega), hf_val (k.1 + 1) (by omega)]
  rfl

/-! ### Element `P₁` interpolation error bounds on `[a, b]` -/

/-- Sharp pointwise `P₁` interpolation error bound on `[a, b]`: for `g ∈ C²([a, b])` with
`|g''| ≤ M₂` on `(a, b)`, `|g(t) - g^I(t)| ≤ (1 / 8) (b - a)² M₂`. -/
theorem abs_sub_endpointLinearInterp_le {a b M₂ : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc a b)) (hbound : ∀ t ∈ Ioo a b, |iteratedDeriv 2 g t| ≤ M₂)
    {t : ℝ} (ht : t ∈ Icc a b) :
    |g t - (g a + ((g b - g a) / (b - a)) * (t - a))| ≤ (1 / 8) * (b - a) ^ 2 * M₂ := by
  have hM : 0 ≤ M₂ :=
    (abs_nonneg _).trans (hbound ((a + b) / 2) ⟨by linarith, by linarith⟩)
  set e : ℝ → ℝ := fun s ↦ g s - (g a + ((g b - g a) / (b - a)) * (s - a))
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hea : e a = 0 := by simp [e]
  have heb : e b = 0 := by simp only [e]; rw [div_mul_cancel₀ _ hba_ne]; ring
  change |e t| ≤ (1 / 8) * (b - a) ^ 2 * M₂
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · rw [hea, abs_zero]; positivity
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · rw [heb, abs_zero]; positivity
  have hprod_ne : (t - a) * (t - b) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hat.ne')
    (sub_ne_zero.mpr htb.ne)
  set K : ℝ := e t / ((t - a) * (t - b))
  set φ : ℝ → ℝ := fun s ↦ e s - K * ((s - a) * (s - b))
  have hφa : φ a = 0 := by simp [φ, hea]
  have hφb : φ b = 0 := by simp [φ, heb]
  have hφt : φ t = 0 := by simp only [φ, K]; rw [div_mul_cancel₀ _ hprod_ne, sub_self]
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    (hg.continuousOn.sub (by fun_prop)).sub (by fun_prop)
  obtain ⟨c₁, hc₁, hφ'c₁⟩ := exists_deriv_eq_zero hat (hφ_cont.mono (Icc_subset_Icc_right htb.le))
    (hφa.trans hφt.symm)
  obtain ⟨c₂, hc₂, hφ'c₂⟩ := exists_deriv_eq_zero htb (hφ_cont.mono (Icc_subset_Icc_left hat.le))
    (hφt.trans hφb.symm)
  have hc₁c₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hsub_open : Icc c₁ c₂ ⊆ Ioo a b := fun s hs ↦
    ⟨hc₁.1.trans_le hs.1, hs.2.trans_lt hc₂.2⟩
  have hg_open : ContDiffOn ℝ 2 g (Ioo a b) := hg.mono Ioo_subset_Icc_self
  have hφ_open : ContDiffOn ℝ 2 φ (Ioo a b) := by
    have hpoly : ContDiff ℝ 2 (fun s ↦ g a + ((g b - g a) / (b - a)) * (s - a) +
        K * ((s - a) * (s - b))) := by fun_prop
    have hφ_eq : φ = fun s ↦ g s - (g a + ((g b - g a) / (b - a)) * (s - a) +
        K * ((s - a) * (s - b))) := by ext s; simp only [φ, e]; ring
    rw [hφ_eq]; exact hg_open.sub hpoly.contDiffOn
  have hφ'_cont : ContinuousOn (deriv φ) (Icc c₁ c₂) := by
    have h1 : ContinuousOn (derivWithin φ (Ioo a b)) (Ioo a b) :=
      (hφ_open.of_le one_le_two).continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl
    exact (h1.congr fun s hs ↦ (derivWithin_of_isOpen isOpen_Ioo hs).symm).mono hsub_open
  obtain ⟨ξ, hξ, hφ''ξ⟩ := exists_deriv_eq_zero hc₁c₂ hφ'_cont (hφ'c₁.trans hφ'c₂.symm)
  have hξ_open : ξ ∈ Ioo a b := hsub_open ⟨hξ.1.le, hξ.2.le⟩
  have hnhds_ξ : Ioo a b ∈ nhds ξ := isOpen_Ioo.mem_nhds hξ_open
  have hderiv_φ_ev : deriv φ =ᶠ[nhds ξ]
      fun s ↦ deriv g s - (g b - g a) / (b - a) - K * (2 * s - (a + b)) := by
    filter_upwards [hnhds_ξ] with s hs
    have hdg : DifferentiableAt ℝ g s :=
      ((hg_open.of_le one_le_two).differentiableOn one_ne_zero s hs).differentiableAt
        (isOpen_Ioo.mem_nhds hs)
    have hd_lin : HasDerivAt (fun r ↦ g a + ((g b - g a) / (b - a)) * (r - a))
        ((g b - g a) / (b - a)) s := by
      simpa using
        (((hasDerivAt_id s).sub_const a).const_mul ((g b - g a) / (b - a))).const_add (g a)
    have hd_quad : HasDerivAt (fun r ↦ K * ((r - a) * (r - b))) (K * (2 * s - (a + b))) s := by
      have hq : HasDerivAt (fun r ↦ (r - a) * (r - b)) (1 * (s - b) + (s - a) * 1) s :=
        ((hasDerivAt_id s).sub_const a).mul ((hasDerivAt_id s).sub_const b)
      convert hq.const_mul K using 1; ring
    exact ((hdg.hasDerivAt.sub hd_lin).sub hd_quad).deriv
  have hdg'_ξ : DifferentiableAt ℝ (deriv g) ξ := by
    have hcd1 : ContDiffOn ℝ 1 (derivWithin g (Ioo a b)) (Ioo a b) :=
      ((contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mp hg_open).2.2
    have hcd1' : ContDiffOn ℝ 1 (deriv g) (Ioo a b) :=
      hcd1.congr fun s hs ↦ (derivWithin_of_isOpen isOpen_Ioo hs).symm
    exact (hcd1'.differentiableOn one_ne_zero ξ hξ_open).differentiableAt hnhds_ξ
  have hdd_φ : deriv (deriv φ) ξ = deriv (deriv g) ξ - 2 * K := by
    rw [hderiv_φ_ev.deriv_eq]
    have hd2 : HasDerivAt (fun _ : ℝ ↦ (g b - g a) / (b - a)) 0 ξ := hasDerivAt_const ξ _
    have hd3 : HasDerivAt (fun s : ℝ ↦ K * (2 * s - (a + b))) (2 * K) ξ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s - (a + b)) (2 * 1) ξ :=
        ((hasDerivAt_id ξ).const_mul 2).sub_const (a + b)
      convert h1.const_mul K using 1; ring
    have hd_all : HasDerivAt (fun s ↦ deriv g s - (g b - g a) / (b - a) - K * (2 * s - (a + b)))
        (deriv (deriv g) ξ - 0 - 2 * K) ξ := (hdg'_ξ.hasDerivAt.sub hd2).sub hd3
    linarith [hd_all.deriv]
  have hK_eq : K = deriv (deriv g) ξ / 2 := by linarith
  have he_eq : e t = (1 / 2) * iteratedDeriv 2 g ξ * ((t - a) * (t - b)) := by
    have h2 : iteratedDeriv 2 g ξ = deriv (deriv g) ξ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have het : e t = K * ((t - a) * (t - b)) := (div_mul_cancel₀ _ hprod_ne).symm
    rw [het, hK_eq, h2]; ring
  rw [he_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hquad : |(t - a) * (t - b)| ≤ (b - a) ^ 2 / 4 := by
    rw [abs_mul, abs_of_pos (sub_pos.mpr hat), abs_of_neg (sub_neg.mpr htb)]
    nlinarith [sq_nonneg ((t - a) - (b - t))]
  have hstep : (1 / 2) * |iteratedDeriv 2 g ξ| * |(t - a) * (t - b)| ≤
      (1 / 2) * M₂ * ((b - a) ^ 2 / 4) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hbound ξ hξ_open) (by norm_num)) hquad (abs_nonneg _)
      (by positivity)
  linarith

/-- Local `L²` `P₁` interpolation error bound on `[a, b]` from a uniform bound on `g''`. -/
theorem intervalIntegral_sub_endpointLinearInterp_sq_le_sup {a b M₂ : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc a b))
    (hbound : ∀ t ∈ Ioo a b, |iteratedDeriv 2 g t| ≤ M₂) :
    ∫ t in a..b, (g t - (g a + ((g b - g a) / (b - a)) * (t - a))) ^ 2 ≤
      (1 / 64) * (b - a) ^ 5 * M₂ ^ 2 := by
  have hM : 0 ≤ M₂ :=
    (abs_nonneg _).trans (hbound ((a + b) / 2) ⟨by linarith, by linarith⟩)
  have hcont : ContinuousOn (fun t ↦ (g t - (g a + ((g b - g a) / (b - a)) * (t - a))) ^ 2)
      (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact (hg.continuousOn.sub (by fun_prop)).pow 2
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab.le hcont.intervalIntegrable
    (intervalIntegrable_const (c := ((1 / 8) * (b - a) ^ 2 * M₂) ^ 2)) fun t ht ↦ by
      have h1 := abs_sub_endpointLinearInterp_le hab hg hbound ht
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

/-- Pointwise `P₁` interpolation derivative error bound on `(a, b)` for `g ∈ C²([a, b])`. -/
theorem abs_deriv_sub_endpointLinearInterp_le {a b M₂ : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc a b)) (hbound : ∀ t ∈ Ioo a b, |iteratedDeriv 2 g t| ≤ M₂)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    |deriv g t - (g b - g a) / (b - a)| ≤ (b - a) * M₂ := by
  have hM : 0 ≤ M₂ :=
    (abs_nonneg _).trans (hbound ((a + b) / 2) ⟨by linarith, by linarith⟩)
  have hg_open : ContDiffOn ℝ 2 g (Ioo a b) := hg.mono Ioo_subset_Icc_self
  have hdiff_open : DifferentiableOn ℝ g (Ioo a b) :=
    (hg_open.of_le one_le_two).differentiableOn one_ne_zero
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hab hg.continuousOn hdiff_open
  rw [← hslope]
  have hdg_cont_open : ContDiffOn ℝ 1 (deriv g) (Ioo a b) :=
    ((contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mp hg_open).2.2.congr
      fun s hs ↦ (derivWithin_of_isOpen isOpen_Ioo hs).symm
  rcases lt_trichotomy t c with htc | rfl | hct
  · have hsub : Icc t c ⊆ Ioo a b := fun s hs ↦ ⟨ht.1.trans_le hs.1, hs.2.trans_lt hc.2⟩
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (deriv g) htc
      (hdg_cont_open.continuousOn.mono hsub)
      ((hdg_cont_open.differentiableOn one_ne_zero).mono (Ioo_subset_Icc_self.trans hsub))
    have hdiff : deriv g t - deriv g c = -((c - t) * iteratedDeriv 2 g ξ) := by
      have h2 : iteratedDeriv 2 g ξ = deriv (deriv g) ξ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [h2, hξ_eq, mul_div_cancel₀ _ (sub_ne_zero.mpr htc.ne')]; ring
    rw [hdiff, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr htc)]
    exact mul_le_mul (by linarith [ht.1, hc.2]) (hbound ξ (hsub ⟨hξ.1.le, hξ.2.le⟩))
      (abs_nonneg _) (by linarith)
  · rw [sub_self, abs_zero]; positivity
  · have hsub : Icc c t ⊆ Ioo a b := fun s hs ↦ ⟨hc.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (deriv g) hct
      (hdg_cont_open.continuousOn.mono hsub)
      ((hdg_cont_open.differentiableOn one_ne_zero).mono (Ioo_subset_Icc_self.trans hsub))
    have hdiff : deriv g t - deriv g c = (t - c) * iteratedDeriv 2 g ξ := by
      have h2 : iteratedDeriv 2 g ξ = deriv (deriv g) ξ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [h2, hξ_eq, mul_div_cancel₀ _ (sub_ne_zero.mpr hct.ne')]
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hct)]
    exact mul_le_mul (by linarith [hc.1, ht.2]) (hbound ξ (hsub ⟨hξ.1.le, hξ.2.le⟩))
      (abs_nonneg _) (by linarith)

/-- Local `H¹`-seminorm `P₁` interpolation error bound on `[a, b]` from a uniform bound on `g''`.
-/
theorem intervalIntegral_deriv_sub_endpointLinearInterp_sq_le_sup {a b M₂ : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc a b))
    (hbound : ∀ t ∈ Ioo a b, |iteratedDeriv 2 g t| ≤ M₂) :
    ∫ t in a..b, (deriv g t - (g b - g a) / (b - a)) ^ 2 ≤ (b - a) ^ 3 * M₂ ^ 2 := by
  have hM : 0 ≤ M₂ :=
    (abs_nonneg _).trans (hbound ((a + b) / 2) ⟨by linarith, by linarith⟩)
  have hg1 : ContinuousOn (derivWithin g (Icc a b)) (Icc a b) :=
    (hg.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hint_within : IntervalIntegrable
      (fun t ↦ (derivWithin g (Icc a b) t - (g b - g a) / (b - a)) ^ 2) volume a b := by
    have hcont : ContinuousOn (fun t ↦ (derivWithin g (Icc a b) t - (g b - g a) / (b - a)) ^ 2)
        (uIcc a b) := by
      rw [uIcc_of_le hab.le]; exact (hg1.sub continuousOn_const).pow 2
    exact hcont.intervalIntegrable
  have hne_a : ∀ᵐ t ∂volume, t ≠ a := by rw [ae_iff]; simp
  have hne_b : ∀ᵐ t ∂volume, t ≠ b := by rw [ae_iff]; simp
  have hae_eq : ∀ᵐ t ∂volume, t ∈ uIoc a b →
      (deriv g t - (g b - g a) / (b - a)) ^ 2 =
        (derivWithin g (Icc a b) t - (g b - g a) / (b - a)) ^ 2 := by
    filter_upwards [hne_b] with t htb ht
    rw [uIoc_of_le hab.le] at ht
    have hopen : t ∈ Ioo a b := ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hopen.1 hopen.2)]
  rw [intervalIntegral.integral_congr_ae hae_eq]
  have hmono := intervalIntegral.integral_mono_ae_restrict (μ := volume) hab.le hint_within
    (intervalIntegrable_const (c := ((b - a) * M₂) ^ 2)) (by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hne_a, hne_b] with t hta htb ht
      have hopen : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hopen.1 hopen.2)]
      have h1 := abs_deriv_sub_endpointLinearInterp_le hab hg hbound hopen
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr hab.le) hM)).mpr h1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

/-! ### Exact `L²` norm and inverse inequalities for affine functions on `[a, b]` -/

/-- Exact squared `L²` integral of an affine function on `[a, b]` with endpoint values `w₀, w₁`. -/
theorem intervalIntegral_affine_sq {a b : ℝ} (hab : a < b) (w₀ w₁ : ℝ) :
    ∫ t in a..b, (w₀ + ((w₁ - w₀) / (b - a)) * (t - a)) ^ 2 =
      ((b - a) / 3) * (w₀ ^ 2 + w₀ * w₁ + w₁ ^ 2) := by
  set s : ℝ := (w₁ - w₀) / (b - a)
  set F : ℝ → ℝ := fun t ↦
    w₀ ^ 2 * (t - a) + w₀ * s * (t - a) ^ 2 + (1 / 3) * s ^ 2 * (t - a) ^ 3
  have hd : ∀ t ∈ uIcc a b, HasDerivAt F ((w₀ + s * (t - a)) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun r ↦ w₀ ^ 2 * (r - a)) (w₀ ^ 2 * 1) t :=
      ((hasDerivAt_id t).sub_const a).const_mul (w₀ ^ 2)
    have h2 : HasDerivAt (fun r ↦ w₀ * s * (r - a) ^ 2) (w₀ * s * (2 * (t - a) ^ 1 * 1)) t := by
      simpa using (((hasDerivAt_id t).sub_const a).pow 2).const_mul (w₀ * s)
    have h3 : HasDerivAt (fun r ↦ (1 / 3) * s ^ 2 * (r - a) ^ 3)
        ((1 / 3) * s ^ 2 * (3 * (t - a) ^ 2 * 1)) t := by
      simpa using (((hasDerivAt_id t).sub_const a).pow 3).const_mul ((1 / 3) * s ^ 2)
    convert (h1.add h2).add h3 using 1; ring
  have hint : IntervalIntegrable (fun t ↦ (w₀ + s * (t - a)) ^ 2) volume a b :=
    (by fun_prop : Continuous fun t ↦ (w₀ + s * (t - a)) ^ 2).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  simp only [F, s, sub_self, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), add_zero, sub_zero]
  field_simp [hba_ne]; ring

/-- Inverse `L^∞`–`L²` inequality for an affine function on `[a, b]`:
`w(t)² ≤ (4 / (b - a)) ∫_a^b w(s)² ds` for all `t ∈ [a, b]`. -/
theorem affine_eval_sq_le_inv_h {a b : ℝ} (hab : a < b) (w₀ w₁ : ℝ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (w₀ + ((w₁ - w₀) / (b - a)) * (t - a)) ^ 2 ≤
      (4 / (b - a)) * ∫ s in a..b, (w₀ + ((w₁ - w₀) / (b - a)) * (s - a)) ^ 2 := by
  rw [intervalIntegral_affine_sq hab w₀ w₁]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := hba.ne'
  have hrhs : (4 / (b - a)) * (((b - a) / 3) * (w₀ ^ 2 + w₀ * w₁ + w₁ ^ 2)) =
      (4 / 3) * (w₀ ^ 2 + w₀ * w₁ + w₁ ^ 2) := by field_simp [hba_ne]
  rw [hrhs]
  set lam : ℝ := (t - a) / (b - a)
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht.1) hba.le
  have hlam1 : lam ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right ht.2 a)
  have hwt : w₀ + ((w₁ - w₀) / (b - a)) * (t - a) = (1 - lam) * w₀ + lam * w₁ := by
    simp only [lam]; field_simp [hba_ne]; ring
  rw [hwt]
  have hconv : ((1 - lam) * w₀ + lam * w₁) ^ 2 ≤ (1 - lam) * w₀ ^ 2 + lam * w₁ ^ 2 := by
    have hdiff : (1 - lam) * w₀ ^ 2 + lam * w₁ ^ 2 - ((1 - lam) * w₀ + lam * w₁) ^ 2 =
        lam * (1 - lam) * (w₁ - w₀) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg hlam0 (sub_nonneg.mpr hlam1)) (sq_nonneg (w₁ - w₀))]
  have hw0 : w₀ ^ 2 ≤ (4 / 3) * (w₀ ^ 2 + w₀ * w₁ + w₁ ^ 2) := by
    nlinarith [sq_nonneg (w₀ + 2 * w₁)]
  have hw1 : w₁ ^ 2 ≤ (4 / 3) * (w₀ ^ 2 + w₀ * w₁ + w₁ ^ 2) := by
    nlinarith [sq_nonneg (2 * w₀ + w₁)]
  nlinarith

/-- Inverse `H¹`–`L²` inequality for an affine function on `[a, b]`:
`‖w'‖_{L²(a,b)}² ≤ (12 / (b - a)²) ‖w‖_{L²(a,b)}²`. -/
theorem affine_slope_sq_le_inv_h_sq {a b : ℝ} (hab : a < b) (w₀ w₁ : ℝ) :
    (b - a) * ((w₁ - w₀) / (b - a)) ^ 2 ≤
      (12 / (b - a) ^ 2) * ∫ s in a..b, (w₀ + ((w₁ - w₀) / (b - a)) * (s - a)) ^ 2 := by
  rw [intervalIntegral_affine_sq hab w₀ w₁]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := hba.ne'
  have hlhs : (b - a) * ((w₁ - w₀) / (b - a)) ^ 2 = (w₁ - w₀) ^ 2 / (b - a) := by
    field_simp [hba_ne]
  have hrhs : (12 / (b - a) ^ 2) * (((b - a) / 3) * (w₀ ^ 2 + w₀ * w₁ + w₁ ^ 2)) =
      (4 * (w₀ ^ 2 + w₀ * w₁ + w₁ ^ 2)) / (b - a) := by field_simp [hba_ne]; ring
  rw [hlhs, hrhs]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (w₀ + w₁)]) hba.le

/-! ### Linß integral identity (Eq. (26)) -/

/-- Pointwise bound on the cubic Linß kernel `(J_i²)'(t) = 2 J_i(t) (t - (a+b)/2)` on `[a, b]`. -/
theorem linss_kernel_abs_le {a b t : ℝ} (ht : t ∈ Icc a b) :
    |2 * ((1 / 2) * (t - a) * (t - b)) * (t - (a + b) / 2)| ≤ (b - a) ^ 3 / 8 := by
  have hsimp : 2 * ((1 / 2) * (t - a) * (t - b)) * (t - (a + b) / 2) =
      ((t - a) * (t - b)) * (t - (a + b) / 2) := by ring
  rw [hsimp, abs_mul]
  have h1 : |(t - a) * (t - b)| ≤ (b - a) ^ 2 / 4 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonpos (sub_nonpos.mpr ht.2)]
    nlinarith [sq_nonneg ((t - a) - (b - t))]
  have h2 : |t - (a + b) / 2| ≤ (b - a) / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  linarith [mul_le_mul h1 h2 (abs_nonneg _) (by positivity)]

/-- **Linß integral identity** (Eq. (26), Linß 2010 eq. (5.14)): for `g ∈ C³([a, b])`
and an affine function `w(t) = w₀ + s (t - a)` on `[a, b]`,
`∫_a^b (g' - (g(b) - g(a))/(b - a)) w = (1/6) ∫_a^b g''' (J²)' s - (1/3) ((b-a)/2)² ∫_a^b g''' w`
`+ (1/3) ((b-a)/2)² [g'' w]_a^b`, where `J(t) = (1/2) (t - a) (t - b)`. -/
theorem linss_integral_identity {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 3 g (Icc a b)) (w₀ s : ℝ) :
    ∫ t in a..b, (deriv g t - (g b - g a) / (b - a)) * (w₀ + s * (t - a)) =
      (1 / 6) * (∫ t in a..b,
        iteratedDeriv 3 g t *
          (2 * ((1 / 2) * (t - a) * (t - b)) * (t - (a + b) / 2)) * s) -
      (1 / 3) * ((b - a) / 2) ^ 2 *
        (∫ t in a..b, iteratedDeriv 3 g t * (w₀ + s * (t - a))) +
      (1 / 3) * ((b - a) / 2) ^ 2 *
        (iteratedDerivWithin 2 g (Icc a b) b * (w₀ + s * (b - a)) -
          iteratedDerivWithin 2 g (Icc a b) a * w₀) := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  set g₁ : ℝ → ℝ := derivWithin g (Icc a b)
  set g₂ : ℝ → ℝ := iteratedDerivWithin 2 g (Icc a b)
  set g₃ : ℝ → ℝ := iteratedDerivWithin 3 g (Icc a b)
  have hg₁_cd : ContDiffOn ℝ 2 g₁ (Icc a b) :=
    ((contDiffOn_succ_iff_derivWithin hud).mp hg).2.2
  have hg₂_eq : g₂ = derivWithin g₁ (Icc a b) := by
    ext t; simp [g₂, g₁, iteratedDerivWithin_succ]
  have hg₂_cd : ContDiffOn ℝ 1 g₂ (Icc a b) := by
    rw [hg₂_eq]; exact ((contDiffOn_succ_iff_derivWithin hud).mp hg₁_cd).2.2
  have hg₃_eq : g₃ = derivWithin g₂ (Icc a b) := by
    ext t; simp [g₃, g₂, iteratedDerivWithin_succ]
  have hg₃_cont : ContinuousOn g₃ (Icc a b) := by
    rw [hg₃_eq]; exact hg₂_cd.continuousOn_derivWithin hud le_rfl
  set m : ℝ := (a + b) / 2
  set w : ℝ → ℝ := fun t ↦ w₀ + s * (t - a)
  set J : ℝ → ℝ := fun t ↦ (1 / 2) * (t - a) * (t - b)
  set e : ℝ → ℝ := fun t ↦ g t - (g a + ((g b - g a) / (b - a)) * (t - a))
  set e₁ : ℝ → ℝ := fun t ↦ g₁ t - (g b - g a) / (b - a)
  set F : ℝ → ℝ := fun t ↦
    e t * w t - s * e t * (t - m) + s * e₁ t * J t -
      (1 / 6) * s * g₂ t * (2 * J t * (t - m)) +
      (1 / 3) * ((b - a) / 2) ^ 2 * g₂ t * w t
  set integrand : ℝ → ℝ := fun t ↦
    e₁ t * w t - (1 / 6) * (g₃ t * (2 * J t * (t - m)) * s) +
      (1 / 3) * ((b - a) / 2) ^ 2 * (g₃ t * w t)
  have hF_cont : ContinuousOn F (Icc a b) := by
    have he_c : ContinuousOn e (Icc a b) := hg.continuousOn.sub (by fun_prop)
    have he₁_c : ContinuousOn e₁ (Icc a b) := hg₁_cd.continuousOn.sub continuousOn_const
    have hg₂_c : ContinuousOn g₂ (Icc a b) := hg₂_cd.continuousOn
    have hw_c : ContinuousOn w (Icc a b) := by fun_prop
    have hJ_c : ContinuousOn J (Icc a b) := by fun_prop
    have hm_c : ContinuousOn (fun t ↦ t - m) (Icc a b) := by fun_prop
    have h1 := he_c.mul hw_c
    have h2 := ((continuousOn_const (c := s)).mul he_c).mul hm_c
    have h3 := ((continuousOn_const (c := s)).mul he₁_c).mul hJ_c
    have h4 := ((continuousOn_const (c := (1 / 6) * s)).mul hg₂_c).mul
      (((continuousOn_const (c := (2 : ℝ))).mul hJ_c).mul hm_c)
    have h5 := ((continuousOn_const (c := (1 / 3) * ((b - a) / 2) ^ 2)).mul hg₂_c).mul hw_c
    exact (((h1.sub h2).add h3).sub h4).add h5
  have hdg_open : ∀ t ∈ Ioo a b, HasDerivAt g (g₁ t) t := fun t ht ↦
    (((hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableOn one_ne_zero t
      (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hdg₁_open : ∀ t ∈ Ioo a b, HasDerivAt g₁ (g₂ t) t := fun t ht ↦ by
    have hd := ((hg₁_cd.of_le one_le_two).differentiableOn one_ne_zero t
      (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    rw [← hg₂_eq] at hd
    exact hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hdg₂_open : ∀ t ∈ Ioo a b, HasDerivAt g₂ (g₃ t) t := fun t ht ↦ by
    have hd := (hg₂_cd.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    rw [← hg₃_eq] at hd
    exact hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hF_deriv : ∀ t ∈ Ioo a b, HasDerivAt F (integrand t) t := by
    intro t ht
    have hdw : HasDerivAt w s t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).sub_const a).const_mul s).const_add w₀
    have hdm : HasDerivAt (fun r ↦ r - m) 1 t := (hasDerivAt_id' t).sub_const m
    have hdJ : HasDerivAt J (t - m) t := by
      have h1 : HasDerivAt (fun r ↦ (1 / 2) * (r - a)) (1 / 2) t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).sub_const a).const_mul (1 / 2 : ℝ)
      convert h1.mul ((hasDerivAt_id' t).sub_const b) using 1
      ring
    have hde : HasDerivAt e (e₁ t) t := by
      have hlin : HasDerivAt (fun r ↦ g a + ((g b - g a) / (b - a)) * (r - a))
          ((g b - g a) / (b - a)) t := by
        simpa only [mul_one] using
          (((hasDerivAt_id' t).sub_const a).const_mul ((g b - g a) / (b - a))).const_add (g a)
      exact (hdg_open t ht).sub hlin
    have hde₁ : HasDerivAt e₁ (g₂ t) t :=
      (hdg₁_open t ht).sub_const ((g b - g a) / (b - a))
    have hdK : HasDerivAt (fun r ↦ 2 * J r * (r - m))
        (2 * (t - m) * (t - m) + 2 * J t * 1) t := (hdJ.const_mul 2).mul hdm
    convert ((((hde.mul hdw).sub ((hde.const_mul s).mul hdm)).add
      ((hde₁.const_mul s).mul hdJ)).sub
      (((hdg₂_open t ht).const_mul ((1 / 6) * s)).mul hdK)).add
      (((hdg₂_open t ht).const_mul ((1 / 3) * ((b - a) / 2) ^ 2)).mul hdw) using 1
    simp only [integrand, J, m]; ring
  have hint_t1 : IntervalIntegrable (fun t ↦ e₁ t * w t) volume a b :=
    (by rw [uIcc_of_le hab.le]; exact (hg₁_cd.continuousOn.sub continuousOn_const).mul (by fun_prop)
      : ContinuousOn _ (uIcc a b)).intervalIntegrable
  have hint_t2 : IntervalIntegrable (fun t ↦ g₃ t * (2 * J t * (t - m)) * s) volume a b :=
    (by rw [uIcc_of_le hab.le]; exact (hg₃_cont.mul (by fun_prop)).mul continuousOn_const
      : ContinuousOn _ (uIcc a b)).intervalIntegrable
  have hint_t3 : IntervalIntegrable (fun t ↦ g₃ t * w t) volume a b :=
    (by rw [uIcc_of_le hab.le]; exact hg₃_cont.mul (by fun_prop)
      : ContinuousOn _ (uIcc a b)).intervalIntegrable
  have hint_all : IntervalIntegrable integrand volume a b :=
    (hint_t1.sub (hint_t2.const_mul (1 / 6))).add (hint_t3.const_mul ((1 / 3) * ((b - a) / 2) ^ 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hF_cont hF_deriv hint_all
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hea : e a = 0 := by simp [e]
  have heb : e b = 0 := by simp only [e]; rw [div_mul_cancel₀ _ hba_ne]; ring
  have hFb : F b = (1 / 3) * ((b - a) / 2) ^ 2 * g₂ b * (w₀ + s * (b - a)) := by
    simp only [F, heb, J, sub_self, mul_zero, zero_mul, w]; ring
  have hFa : F a = (1 / 3) * ((b - a) / 2) ^ 2 * g₂ a * w₀ := by
    simp only [F, hea, J, w, sub_self, mul_zero, zero_mul, add_zero]; ring
  have hsplit : ∫ t in a..b, integrand t =
      (∫ t in a..b, e₁ t * w t) -
      (1 / 6) * (∫ t in a..b, g₃ t * (2 * J t * (t - m)) * s) +
      (1 / 3) * ((b - a) / 2) ^ 2 * (∫ t in a..b, g₃ t * w t) := by
    simp only [integrand]
    rw [intervalIntegral.integral_add (hint_t1.sub (hint_t2.const_mul (1 / 6)))
        (hint_t3.const_mul ((1 / 3) * ((b - a) / 2) ^ 2)),
      intervalIntegral.integral_sub hint_t1 (hint_t2.const_mul (1 / 6)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hne_b : ∀ᵐ t ∂volume, t ≠ b := by rw [ae_iff]; simp
  have hg₃_ae : ∀ t ∈ Ioo a b, iteratedDeriv 3 g t = g₃ t := by
    intro t ht
    have h1 : deriv g =ᶠ[nhds t] g₁ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun r hr ↦ (hdg_open r hr).deriv
    have h2 : deriv (deriv g) =ᶠ[nhds t] g₂ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun r hr ↦ by
        have h1r : deriv g =ᶠ[nhds r] g₁ :=
          Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) fun u hu ↦ (hdg_open u hu).deriv
        rw [h1r.deriv_eq, (hdg₁_open r hr).deriv]
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h2.deriv_eq,
      (hdg₂_open t ht).deriv]
  have hcongr1 : ∫ t in a..b, (deriv g t - (g b - g a) / (b - a)) * w t =
      ∫ t in a..b, e₁ t * w t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne_b] with t htb ht
    rw [uIoc_of_le hab.le] at ht
    simp only [e₁, (hdg_open t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩).deriv]
  have hcongr2 : ∫ t in a..b, iteratedDeriv 3 g t * (2 * J t * (t - m)) * s =
      ∫ t in a..b, g₃ t * (2 * J t * (t - m)) * s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne_b] with t htb ht
    rw [uIoc_of_le hab.le] at ht; rw [hg₃_ae t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩]
  have hcongr3 : ∫ t in a..b, iteratedDeriv 3 g t * w t = ∫ t in a..b, g₃ t * w t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne_b] with t htb ht
    rw [uIoc_of_le hab.le] at ht; rw [hg₃_ae t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩]
  rw [show (fun t ↦ (deriv g t - (g b - g a) / (b - a)) * (w₀ + s * (t - a))) =
      fun t ↦ (deriv g t - (g b - g a) / (b - a)) * w t from rfl, hcongr1]
  rw [show (fun t ↦ iteratedDeriv 3 g t *
      (2 * ((1 / 2) * (t - a) * (t - b)) * (t - (a + b) / 2)) * s) =
      fun t ↦ iteratedDeriv 3 g t * (2 * J t * (t - m)) * s from rfl, hcongr2]
  rw [show (fun t ↦ iteratedDeriv 3 g t * (w₀ + s * (t - a))) =
      fun t ↦ iteratedDeriv 3 g t * w t from rfl, hcongr3]
  rw [hFb, hFa] at hftc
  linarith

end Papers.arxiv_2011_05631
