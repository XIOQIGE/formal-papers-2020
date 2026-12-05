/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Armen Edigarian, "A characterization of holomorphic mappings on a poly-plane", arXiv:2012.10984 (v1)
(2020-12-20), https://arxiv.org/abs/2012.10984. Original paper copyright (c) 2020 Armen Edigarian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Poly-Plane Domain and Poincaré Distance Definitions

Canonical carriers and metric definitions for the poly-plane $\mathbb{H}^n \subseteq \mathbb{C}^n$
and its curvature-$-4$ Poincaré distance:

1. `Papers.arxiv_2012_10984.polySet`, `Papers.arxiv_2012_10984.diag`,
   `Papers.arxiv_2012_10984.polyMap`, and `Papers.arxiv_2012_10984.polyEquiv`: the open convex
   connected poly-plane domain $\{z \in \mathbb{C}^n \mid \forall j,\, \mathrm{Im}\, z_j > 0\}$,
   the diagonal embedding $\lambda \mapsto (\lambda, \dots, \lambda)$, and the canonical
   equivalence $(\mathrm{Fin}\, n \to \mathbb{H}) \simeq \mathrm{polySet}\, n$.
2. `Papers.arxiv_2012_10984.poincareDist` and `Papers.arxiv_2012_10984.polyDist`: the hyperbolic
   distance $d_{\mathbb{H}}(a, b) = \frac{1}{2} \mathrm{dist}_{\mathbb{H}}(a, b)$ together with
   both explicit logarithmic formulas, translation and dilation invariance, and the product distance
   $d_{\mathbb{H}^n}(z, w) = \max_j d_{\mathbb{H}}(z_j, w_j)$.

## Main declarations

* `Papers.arxiv_2012_10984.polySet`, `Papers.arxiv_2012_10984.mem_polySet_iff`,
  `Papers.arxiv_2012_10984.isOpen_polySet`, `Papers.arxiv_2012_10984.convex_polySet`,
  `Papers.arxiv_2012_10984.isPreconnected_polySet`, `Papers.arxiv_2012_10984.isConnected_polySet`
* `Papers.arxiv_2012_10984.diag`, `Papers.arxiv_2012_10984.polyMap`,
  `Papers.arxiv_2012_10984.polyEquiv`
* `Papers.arxiv_2012_10984.poincareDist`, `Papers.arxiv_2012_10984.poincareDist_eq_log_div_sqrt`,
  `poincareDist_eq_half_log_div`, `poincareDist_vadd`,
  `Papers.arxiv_2012_10984.poincareDist_pos_smul`
* `Papers.arxiv_2012_10984.polyDist`, `Papers.arxiv_2012_10984.polyDist_eq_sup'`,
  `Papers.arxiv_2012_10984.poincareDist_le_polyDist`

## Source correspondence

Corresponds to the setup and hyperbolic distance definitions in Section 1 and Section 2 of
`main.tex` (`arXiv:2012.10984v1`).

-/

public section

open Complex Filter Metric Set Topology UpperHalfPlane
open scoped ComplexConjugate UpperHalfPlane

namespace Papers.arxiv_2012_10984

/-! ### Poly-plane domain, diagonal embedding, and coordinate equivalence -/

section PolyPlane

/-- The open poly-plane $\mathbb{H}^n = \{z : \mathrm{Fin}\, n \to \mathbb{C} \mid
\forall j,\, 0 < \mathrm{Im}\, z_j\}$. -/
@[expose] def polySet (n : ℕ) : Set (Fin n → ℂ) :=
  Set.univ.pi fun _ ↦ upperHalfPlaneSet

/-- Definitional formula for `Papers.arxiv_2012_10984.polySet`. -/
theorem polySet_def (n : ℕ) :
    polySet n = Set.univ.pi fun _ ↦ upperHalfPlaneSet :=
  rfl

/-- Membership characterization for `Papers.arxiv_2012_10984.polySet`. -/
@[simp, grind =]
theorem mem_polySet_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ polySet n ↔ ∀ j : Fin n, 0 < (z j).im := by
  simp [polySet, upperHalfPlaneSet]

/-- The poly-plane `Papers.arxiv_2012_10984.polySet n` is open in `Fin n → ℂ`. -/
theorem isOpen_polySet (n : ℕ) : IsOpen (polySet n) :=
  isOpen_set_pi finite_univ fun _ _ ↦ isOpen_upperHalfPlaneSet

/-- The poly-plane `Papers.arxiv_2012_10984.polySet n` is convex over `ℝ`. -/
theorem convex_polySet (n : ℕ) : Convex ℝ (polySet n) :=
  convex_pi fun _ _ ↦ convex_halfSpace_im_gt 0

/-- The poly-plane `Papers.arxiv_2012_10984.polySet n` is preconnected. -/
theorem isPreconnected_polySet (n : ℕ) : IsPreconnected (polySet n) :=
  (convex_polySet n).isPreconnected

/-- The poly-plane `Papers.arxiv_2012_10984.polySet n` is nonempty. -/
theorem nonempty_polySet (n : ℕ) : (polySet n).Nonempty :=
  ⟨fun _ ↦ Complex.I, fun _ _ ↦ by simp [upperHalfPlaneSet]⟩

/-- The poly-plane `Papers.arxiv_2012_10984.polySet n` is connected. -/
theorem isConnected_polySet (n : ℕ) : IsConnected (polySet n) :=
  ⟨nonempty_polySet n, isPreconnected_polySet n⟩

/-- The `0`-dimensional poly-plane is `Set.univ`. -/
@[simp]
theorem polySet_zero_eq_univ : polySet 0 = Set.univ := by
  ext z
  simp

/-- Diagonal embedding `λ ↦ (λ, ..., λ)` into `Fin n → ℂ`. -/
@[expose] def diag (n : ℕ) (z : ℂ) : Fin n → ℂ :=
  fun _ ↦ z

/-- Definitional formula for `Papers.arxiv_2012_10984.diag`. -/
theorem diag_def (n : ℕ) (z : ℂ) : diag n z = fun _ ↦ z :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2012_10984.diag`. -/
@[simp, grind =]
theorem diag_apply (n : ℕ) (z : ℂ) (j : Fin n) : diag n z j = z :=
  rfl

/-- If `0 < z.im`, then `diag n z` lies in `polySet n`. -/
theorem diag_mem_polySet {n : ℕ} {z : ℂ} (hz : 0 < z.im) : diag n z ∈ polySet n :=
  mem_polySet_iff.mpr fun _ ↦ hz

/-- For `1 ≤ n`, `diag n z ∈ polySet n` if and only if `0 < z.im`. -/
theorem diag_mem_polySet_iff {n : ℕ} (hn : 1 ≤ n) {z : ℂ} :
    diag n z ∈ polySet n ↔ 0 < z.im :=
  ⟨fun h ↦ mem_polySet_iff.mp h ⟨0, hn⟩, diag_mem_polySet⟩

@[simp]
theorem diag_add (n : ℕ) (z w : ℂ) : diag n (z + w) = diag n z + diag n w :=
  rfl

@[simp]
theorem diag_sub (n : ℕ) (z w : ℂ) : diag n (z - w) = diag n z - diag n w :=
  rfl

@[simp]
theorem smul_diag (n : ℕ) (c z : ℂ) : c • diag n z = diag n (c * z) :=
  rfl

@[simp]
theorem real_smul_diag (n : ℕ) (r : ℝ) (z : ℂ) : r • diag n z = diag n ((r : ℂ) * z) := by
  ext j
  simp [Complex.real_smul]

/-- The diagonal map `diag n : ℂ → (Fin n → ℂ)` is complex differentiable. -/
theorem differentiable_diag (n : ℕ) : Differentiable ℂ (diag n) :=
  differentiable_pi.mpr fun _ ↦ differentiable_id

/-- The diagonal map `diag n : ℂ → (Fin n → ℂ)` is continuous. -/
@[fun_prop]
theorem continuous_diag (n : ℕ) : Continuous (diag n) :=
  (differentiable_diag n).continuous

/-- Coercion embedding from `Fin n → ℍ` into `Fin n → ℂ`. -/
@[expose] def polyMap {n : ℕ} (z : Fin n → ℍ) : Fin n → ℂ :=
  fun j ↦ (z j : ℂ)

/-- Definitional formula for `Papers.arxiv_2012_10984.polyMap`. -/
theorem polyMap_def {n : ℕ} (z : Fin n → ℍ) : polyMap z = fun j ↦ (z j : ℂ) :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2012_10984.polyMap`. -/
@[simp, grind =]
theorem polyMap_apply {n : ℕ} (z : Fin n → ℍ) (j : Fin n) : polyMap z j = (z j : ℂ) :=
  rfl

/-- Every point of `Fin n → ℍ` coerces into `polySet n`. -/
theorem polyMap_mem_polySet {n : ℕ} (z : Fin n → ℍ) : polyMap z ∈ polySet n :=
  mem_polySet_iff.mpr fun j ↦ (z j).im_pos

/-- `Papers.arxiv_2012_10984.polyMap` is injective. -/
theorem polyMap_injective (n : ℕ) : Function.Injective (@polyMap n) := by
  intro z w h
  ext j
  exact congrFun h j

/-- `Papers.arxiv_2012_10984.polyMap` is continuous. -/
@[fun_prop]
theorem continuous_polyMap (n : ℕ) : Continuous (@polyMap n) :=
  continuous_pi fun j ↦ continuous_coe.comp (continuous_apply j)

/-- Canonical bijection between `Fin n → ℍ` and the subset `Papers.arxiv_2012_10984.polySet n`. -/
@[expose] def polyEquiv (n : ℕ) : (Fin n → ℍ) ≃ polySet n where
  toFun z := ⟨polyMap z, polyMap_mem_polySet z⟩
  invFun z j := ⟨z.1 j, mem_polySet_iff.mp z.2 j⟩
  left_inv z := by ext j; rfl
  right_inv z := by ext j; rfl

@[simp]
theorem polyEquiv_apply {n : ℕ} (z : Fin n → ℍ) : ((polyEquiv n z : polySet n) : Fin n → ℂ) =
    polyMap z :=
  rfl

@[simp]
theorem polyEquiv_symm_apply {n : ℕ} (z : polySet n) (j : Fin n) :
    ((polyEquiv n).symm z j : ℂ) = z.1 j :=
  rfl

/-- On `Fin n → ℂ` with `1 ≤ n`, the sup norm equals `Finset.univ.sup'` of coordinate norms. -/
theorem pi_norm_eq_sup' {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) :
    ‖z‖ = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
      fun j ↦ ‖z j‖ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have h0 : 0 ≤ Finset.univ.sup' hne fun j ↦ ‖z j‖ :=
    le_trans (norm_nonneg (z ⟨0, hn⟩)) (Finset.le_sup' (fun j ↦ ‖z j‖) (Finset.mem_univ _))
  refine le_antisymm ?_ (Finset.sup'_le hne _ fun j _ ↦ norm_le_pi_norm z j)
  exact (pi_norm_le_iff_of_nonneg h0).mpr fun j ↦
    Finset.le_sup' (fun k ↦ ‖z k‖) (Finset.mem_univ j)

end PolyPlane

/-! ### Curvature-`-4` Poincaré distance on `ℍ` and `ℍ^n` -/

section PoincareDistance

/-- The curvature-`-4` hyperbolic distance $d_{\mathbb{H}}(a, b) = \frac{1}{2} \mathrm{dist}(a, b)$
on `UpperHalfPlane`. -/
@[expose] noncomputable def poincareDist (a b : ℍ) : ℝ :=
  dist a b / 2

/-- Definitional formula for `Papers.arxiv_2012_10984.poincareDist`. -/
theorem poincareDist_def (a b : ℍ) : poincareDist a b = dist a b / 2 :=
  rfl

theorem poincareDist_nonneg (a b : ℍ) : 0 ≤ poincareDist a b :=
  div_nonneg dist_nonneg zero_le_two

@[simp]
theorem poincareDist_self (a : ℍ) : poincareDist a a = 0 := by
  simp [poincareDist]

theorem poincareDist_comm (a b : ℍ) : poincareDist a b = poincareDist b a := by
  simp [poincareDist, dist_comm]

theorem poincareDist_triangle (a b c : ℍ) :
    poincareDist a c ≤ poincareDist a b + poincareDist b c := by
  simp only [poincareDist]
  linarith [dist_triangle a b c]

@[simp]
theorem poincareDist_eq_zero_iff {a b : ℍ} : poincareDist a b = 0 ↔ a = b := by
  simp [poincareDist, div_eq_zero_iff]

theorem poincareDist_pos_iff {a b : ℍ} : 0 < poincareDist a b ↔ a ≠ b := by
  simp [poincareDist, dist_pos]

/-- `Papers.arxiv_2012_10984.poincareDist` agrees with
`Real.arsinh (dist (a : ℂ) b / (2 * √(a.im * b.im)))`. -/
theorem poincareDist_eq_arsinh (a b : ℍ) :
    poincareDist a b = Real.arsinh (dist (a : ℂ) b / (2 * √(a.im * b.im))) := by
  rw [poincareDist, UpperHalfPlane.dist_eq, mul_div_cancel_left₀ _ two_ne_zero]

/-- `Papers.arxiv_2012_10984.poincareDist` agrees with `TauCeti.hyperbolicDist` under the Cayley
transform `z ↦ (z - i) / (z + i)`. -/
theorem poincareDist_eq_hyperbolicDist_cayley (a b : ℍ) :
    poincareDist a b =
      TauCeti.hyperbolicDist (((a : ℂ) - Complex.I) / ((a : ℂ) + Complex.I))
        (((b : ℂ) - Complex.I) / ((b : ℂ) + Complex.I)) := by
  rw [poincareDist, Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- Explicit logarithmic formula
$d_{\mathbb{H}}(a, b) = \log \frac{|a - \bar{b}| + |a - b|}
{2 \sqrt{\mathrm{Im}\, a\, \mathrm{Im}\, b}}$. -/
theorem poincareDist_eq_log_div_sqrt (a b : ℍ) :
    poincareDist a b =
      Real.log ((dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) + dist (a : ℂ) (b : ℂ)) /
        (2 * √(a.im * b.im))) := by
  rw [poincareDist, ← Real.log_exp (dist a b / 2), exp_half_dist, add_comm]

/-- Difference of squared distances from `a` to `conj b` and to `b` equals `4 * a.im * b.im`. -/
private theorem dist_conj_sq_sub_dist_sq (a b : ℍ) :
    dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) ^ 2 - dist (a : ℂ) (b : ℂ) ^ 2 =
      4 * a.im * b.im := by
  simp only [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im, coe_re, coe_im]
  ring

/-- Explicit logarithmic ratio formula
$d_{\mathbb{H}}(a, b) = \frac{1}{2} \log \frac{|a - \bar{b}| + |a - b|}
{|a - \bar{b}| - |a - b|}$. -/
theorem poincareDist_eq_half_log_div (a b : ℍ) :
    poincareDist a b =
      (1 / 2 : ℝ) *
        Real.log ((dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) + dist (a : ℂ) (b : ℂ)) /
          (dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) - dist (a : ℂ) (b : ℂ))) := by
  set u := dist (a : ℂ) (starRingEnd ℂ (b : ℂ))
  set v := dist (a : ℂ) (b : ℂ)
  have hdiff_sq : u ^ 2 - v ^ 2 = 4 * a.im * b.im := dist_conj_sq_sub_dist_sq a b
  have hprod : (u + v) * (u - v) = 4 * a.im * b.im := by linarith
  have hupos : 0 < u + v := by
    have h1 : 0 < 4 * a.im * b.im := by positivity [a.im_pos, b.im_pos]
    nlinarith [dist_nonneg (x := (a : ℂ)) (y := starRingEnd ℂ (b : ℂ)),
      dist_nonneg (x := (a : ℂ)) (y := (b : ℂ))]
  have huvpos : 0 < u - v := by
    have h1 : 0 < 4 * a.im * b.im := by positivity [a.im_pos, b.im_pos]
    nlinarith
  have hratio : (u + v) / (u - v) = ((u + v) / (2 * √(a.im * b.im))) ^ 2 := by
    have hden : 2 * √(a.im * b.im) ≠ 0 := by positivity [a.im_pos, b.im_pos]
    field_simp [huvpos.ne', hden]
    rw [Real.sq_sqrt (mul_pos a.im_pos b.im_pos).le]
    linarith [hprod]
  rw [poincareDist_eq_log_div_sqrt, hratio, Real.log_pow]
  ring

/-- `Papers.arxiv_2012_10984.poincareDist` is invariant under real horizontal translations. -/
theorem poincareDist_vadd (r : ℝ) (a b : ℍ) :
    poincareDist (r +ᵥ a) (r +ᵥ b) = poincareDist a b := by
  simp only [poincareDist]
  rw [(isometry_real_vadd r).dist_eq a b]

/-- `Papers.arxiv_2012_10984.poincareDist` is invariant under positive real dilations. -/
theorem poincareDist_pos_smul (m : {x : ℝ // 0 < x}) (a b : ℍ) :
    poincareDist (m • a) (m • b) = poincareDist a b := by
  simp only [poincareDist]
  rw [(isometry_pos_mul m).dist_eq a b]

/-- `Papers.arxiv_2012_10984.poincareDist` is continuous on `ℍ × ℍ`. -/
@[fun_prop]
theorem continuous_poincareDist : Continuous fun p : ℍ × ℍ ↦ poincareDist p.1 p.2 :=
  continuous_dist.div_const 2

/-- The product hyperbolic distance on $\mathbb{H}^n$,
$d_{\mathbb{H}^n}(z, w) = \max_{j} d_{\mathbb{H}}(z_j, w_j) = \frac{1}{2} \mathrm{dist}(z, w)$. -/
@[expose] noncomputable def polyDist {n : ℕ} (z w : Fin n → ℍ) : ℝ :=
  dist z w / 2

/-- Definitional formula for `Papers.arxiv_2012_10984.polyDist`. -/
theorem polyDist_def {n : ℕ} (z w : Fin n → ℍ) : polyDist z w = dist z w / 2 :=
  rfl

theorem polyDist_nonneg {n : ℕ} (z w : Fin n → ℍ) : 0 ≤ polyDist z w :=
  div_nonneg dist_nonneg zero_le_two

@[simp]
theorem polyDist_self {n : ℕ} (z : Fin n → ℍ) : polyDist z z = 0 := by
  simp [polyDist]

theorem polyDist_comm {n : ℕ} (z w : Fin n → ℍ) : polyDist z w = polyDist w z := by
  simp [polyDist, dist_comm]

theorem polyDist_triangle {n : ℕ} (z w u : Fin n → ℍ) :
    polyDist z u ≤ polyDist z w + polyDist w u := by
  simp only [polyDist]
  linarith [dist_triangle z w u]

@[simp]
theorem polyDist_eq_zero_iff {n : ℕ} {z w : Fin n → ℍ} : polyDist z w = 0 ↔ z = w := by
  simp [polyDist, div_eq_zero_iff]

/-- Coordinatewise domination: each `poincareDist (z j) (w j)` is at most `polyDist z w`. -/
theorem poincareDist_le_polyDist {n : ℕ} (z w : Fin n → ℍ) (j : Fin n) :
    poincareDist (z j) (w j) ≤ polyDist z w := by
  simp only [poincareDist, polyDist]
  exact div_le_div_of_nonneg_right (dist_le_pi_dist z w j) zero_le_two

/-- Explicit maximum formula $d_{\mathbb{H}^n}(z, w) = \max_{j=1,\dots,n} d_{\mathbb{H}}(z_j, w_j)$
for `1 ≤ n`. -/
theorem polyDist_eq_sup' {n : ℕ} (hn : 1 ≤ n) (z w : Fin n → ℍ) :
    polyDist z w =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) fun j ↦
        poincareDist (z j) (w j) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  refine le_antisymm ?_ (Finset.sup'_le hne _ fun j _ ↦ poincareDist_le_polyDist z w j)
  rw [polyDist]
  have h0 : 0 ≤ Finset.univ.sup' hne fun j ↦ poincareDist (z j) (w j) :=
    le_trans (poincareDist_nonneg (z ⟨0, hn⟩) (w ⟨0, hn⟩))
      (Finset.le_sup' (fun j ↦ poincareDist (z j) (w j)) (Finset.mem_univ _))
  have hle : dist z w ≤ 2 * Finset.univ.sup' hne fun j ↦ poincareDist (z j) (w j) := by
    rw [dist_pi_le_iff (mul_nonneg zero_le_two h0)]
    intro j
    calc
      dist (z j) (w j) = 2 * poincareDist (z j) (w j) := by simp [poincareDist]; ring
      _ ≤ 2 * Finset.univ.sup' hne fun k ↦ poincareDist (z k) (w k) :=
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ poincareDist (z k) (w k))
            (Finset.mem_univ j)) zero_le_two
  linarith

end PoincareDistance

end Papers.arxiv_2012_10984
