module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Armen Edigarian, "A characterization of holomorphic mappings on a poly-plane", arXiv:2012.10984 (v1)
(2020-12-20), https://arxiv.org/abs/2012.10984. Original paper copyright (c) 2020 Armen Edigarian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2012_10984.Defs

import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Poly-Plane Schwarz–Pick Lemma, Poincaré Distance Asymptotics, and Imaginary-Part Bounds

This file develops the hyperbolic-metric estimates on the poly-plane $\mathbb{H}^n$ used in the
proof of Edigarian's characterization of holomorphic mappings on $\mathbb{H}^n$:

1. **Poly-plane Schwarz–Pick lemma** (`Papers.arxiv_2012_10984.poincareDist_map_le`,
   `Papers.arxiv_2012_10984.poincareDist_mem_map_le`): any holomorphic map
   $f : \mathbb{H}^n \to \mathbb{H}$ is a contraction from $d_{\mathbb{H}^n}$ to $d_{\mathbb{H}}$,
   proved by transporting through the Cayley transform and slicing along a one-dimensional complex
   disc embedding passing through the two endpoints.
2. **Exact difference identity and sharp asymptotic bounds**
   (`Papers.arxiv_2012_10984.poincareDist_sub_half_log_eq`,
   `Papers.arxiv_2012_10984.log_one_sub_le_poincareDist_sub_half_log`,
   `Papers.arxiv_2012_10984.poincareDist_sub_half_log_le_log_one_add`,
   `Papers.arxiv_2012_10984.abs_poincareDist_sub_half_log_le`,
   `Papers.arxiv_2012_10984.abs_poincareDist_sub_half_log_le_two_mul_div`): the exact identity for
   $d_{\mathbb{H}}(a, b) - \frac{1}{2} \log \frac{|b|^2}{\mathrm{Im}\, a \, \mathrm{Im}\, b}$,
   together with sharp logarithmic bounds for $|a| < |b|$ and a linear bound $2 |a| / |b|$ for
   $|a| \le |b| / 2$.
3. **Imaginary-part lower bound along radial limits**
   (`Papers.arxiv_2012_10984.im_le_norm_sq_div_im`,
   `Papers.arxiv_2012_10984.im_ge_norm_sq_div_im_of_tendsto`,
   `Papers.arxiv_2012_10984.im_ge_im_of_tendsto`): if $t_j^{-1} f(t_j i w) \to a \in \mathbb{H}$
   for $w \in (0, \infty)^n$ and $t_j \to +\infty$, then
   $\mathrm{Im}\, f(z) \ge |a|^2 / \mathrm{Im}\, a \ge \mathrm{Im}\, a$ whenever
   $\mathrm{Im}\, z_k = w_k$ for all $k$.

## Main declarations

* `Papers.arxiv_2012_10984.poincareDist_map_le`
* `Papers.arxiv_2012_10984.poincareDist_mem_map_le`
* `Papers.arxiv_2012_10984.poincareDist_sub_half_log_eq`
* `Papers.arxiv_2012_10984.log_one_sub_le_poincareDist_sub_half_log`
* `Papers.arxiv_2012_10984.poincareDist_sub_half_log_le_log_one_add`
* `Papers.arxiv_2012_10984.abs_poincareDist_sub_half_log_le`
* `Papers.arxiv_2012_10984.abs_poincareDist_sub_half_log_le_two_mul_div`
* `Papers.arxiv_2012_10984.im_le_norm_sq_div_im`
* `Papers.arxiv_2012_10984.im_ge_norm_sq_div_im_of_tendsto`
* `Papers.arxiv_2012_10984.im_ge_im_of_tendsto`

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2012.10984v1`),
lines 170–216 (poly-plane hyperbolic metric contraction, Lemma on `poincareDist` asymptotics, and
the ensuing Corollary on imaginary-part lower bounds).

## Formalization notes

* In `main.tex` (lines 182–186), Lemma 6 asserts that for all
  $a, b \in \mathbb{H}$ with $|a| < |b|$, the difference
  $|d_{\mathbb{H}}(a, b) - \frac{1}{2} \log (|b|^2 / (\mathrm{Im}\, a \, \mathrm{Im}\, b))|$
  is at most $|a| / |b|$.
  This statement discrepancy fails as $|a| / |b| \to 1^-$ near the positive real axis: for
  $a = r + i \varepsilon$ and $b = R + i \varepsilon$ with $0 < r < R$ and $\varepsilon \to 0^+$,
  the left-hand side approaches $-\log(1 - r / R) > r / R$. We formalize the exact difference
  identity, the sharp bounds $\log(1 - |a|/|b|) \le \cdots \le \log(1 + |a|/|b|)$, the sharp
  absolute bound $-\log(1 - |a|/|b|)$ for $|a| < |b|$, and the linear bound $2|a|/|b|$ for
  $|a| \le |b|/2$, which suffices for the asymptotic argument in Corollary 7.
-/

public section

open Complex Filter Metric Set Topology UpperHalfPlane
open scoped ComplexConjugate UpperHalfPlane

namespace Papers.arxiv_2012_10984

/-! ### Poly-plane Schwarz–Pick lemma -/

private theorem tanh_le_tanh {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y :=
  (Real.artanh_le_artanh_iff ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩
    ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩).mp (by simpa [Real.artanh_tanh] using h)

private theorem tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

/-- **Poly-plane Schwarz–Pick inequality (bundled `ℍ` form).** Every holomorphic map
`f : (Fin n → ℂ) → ℂ` taking `polySet n` into `upperHalfPlaneSet` is a contraction from the
poly-plane distance `polyDist` to the upper half-plane Poincaré distance `poincareDist`. -/
theorem poincareDist_map_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polySet n))
    (hmaps : MapsTo f (polySet n) upperHalfPlaneSet) (z w : Fin n → ℍ) :
    poincareDist ⟨f (polyMap z), hmaps (polyMap_mem_polySet z)⟩
      ⟨f (polyMap w), hmaps (polyMap_mem_polySet w)⟩ ≤ polyDist z w := by
  by_cases hzw : z = w
  · subst hzw
    rw [poincareDist_self]
    exact polyDist_nonneg z z
  have hR_ne : polyDist z w ≠ 0 := mt polyDist_eq_zero_iff.mp hzw
  have hR_pos : 0 < polyDist z w := lt_of_le_of_ne (polyDist_nonneg z w) hR_ne.symm
  let R : ℝ := polyDist z w
  let r : ℝ := Real.tanh R
  have hr_pos : 0 < r := tanh_pos_of_pos hR_pos
  have hr_lt : r < 1 := Real.tanh_lt_one R
  let ψ : ℂ → ℂ := fun u ↦ (u - Complex.I) / (u + Complex.I)
  let ψInv : ℂ → ℂ := fun ζ ↦ Complex.I * (1 + ζ) / (1 - ζ)
  let a : Fin n → ℂ := fun j ↦ ψ (z j : ℂ)
  let b : Fin n → ℂ := fun j ↦ ψ (w j : ℂ)
  let u : Fin n → ℂ := fun j ↦ (b j - a j) / (1 - (starRingEnd ℂ) (a j) * b j)
  let v : Fin n → ℂ := fun j ↦ u j / (r : ℂ)
  let γ : Fin n → ℂ → ℂ := fun j ζ ↦
    ((v j * ζ) - (-a j)) / (1 - (starRingEnd ℂ) (-a j) * (v j * ζ))
  have ha_ball : ∀ j, a j ∈ ball (0 : ℂ) 1 := fun j ↦
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo (z j).im_pos
  have hb_ball : ∀ j, b j ∈ ball (0 : ℂ) 1 := fun j ↦
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo (w j).im_pos
  have ha_norm : ∀ j, ‖a j‖ < 1 := fun j ↦ mem_ball_zero_iff.mp (ha_ball j)
  have hb_norm : ∀ j, ‖b j‖ < 1 := fun j ↦ mem_ball_zero_iff.mp (hb_ball j)
  have hu_le : ∀ j, ‖u j‖ ≤ r := fun j ↦ by
    have hnorm_u : ‖u j‖ = TauCeti.pseudoHyperbolicExpr (b j) (a j) :=
      (TauCeti.pseudoHyperbolicExpr_def (b j) (a j)).symm
    rw [hnorm_u, TauCeti.pseudoHyperbolicExpr_comm,
      ← TauCeti.tanh_hyperbolicDist (ha_norm j) (hb_norm j),
      ← poincareDist_eq_hyperbolicDist_cayley (z j) (w j)]
    exact tanh_le_tanh (poincareDist_le_polyDist z w j)
  have hv_le : ∀ j, ‖v j‖ ≤ 1 := fun j ↦ by
    rw [show v j = u j / (r : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr_pos, div_le_one hr_pos]
    exact hu_le j
  have hγ_maps : ∀ j, MapsTo (γ j) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun j ↦ by
    have hscale : MapsTo (fun ζ : ℂ ↦ v j * ζ) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro ζ hζ
      rw [mem_ball_zero_iff] at hζ ⊢
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg ζ) (hv_le j)).trans_lt hζ
    have hmoeb : MapsTo (fun ξ : ℂ ↦ (ξ - (-a j)) / (1 - (starRingEnd ℂ) (-a j) * ξ))
        (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (a := -a j)
        (by simpa using ha_norm j)
    exact hmoeb.comp hscale
  have hγ_diff : ∀ j, DifferentiableOn ℂ (γ j) (ball (0 : ℂ) 1) := fun j ↦ by
    have hscale_maps : MapsTo (fun ζ : ℂ ↦ v j * ζ) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro ζ hζ
      rw [mem_ball_zero_iff] at hζ ⊢
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg ζ) (hv_le j)).trans_lt hζ
    have hscale_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ v j * ζ) (ball (0 : ℂ) 1) :=
      (differentiable_id.const_mul (v j)).differentiableOn
    have hmoeb_diff :
        DifferentiableOn ℂ (fun ξ : ℂ ↦ (ξ - (-a j)) / (1 - (starRingEnd ℂ) (-a j) * ξ))
          (ball (0 : ℂ) 1) :=
      TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -a j)
        (by simpa using ha_norm j)
    exact hmoeb_diff.comp hscale_diff hscale_maps
  have hψInv_diff : DifferentiableOn ℂ ψInv (ball (0 : ℂ) 1) := fun ζ hζ ↦ by
    have hζ1 : ζ ≠ 1 := by
      intro h
      rw [h] at hζ
      simp at hζ
    exact (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hζ1).differentiableAt
      |>.differentiableWithinAt
  have hψInv_maps : MapsTo ψInv (ball (0 : ℂ) 1) upperHalfPlaneSet :=
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
  let Φ : ℂ → Fin n → ℂ := fun ζ j ↦ ψInv (γ j ζ)
  have hΦ_maps : MapsTo Φ (ball (0 : ℂ) 1) (polySet n) := fun ζ hζ ↦
    mem_polySet_iff.mpr fun j ↦ hψInv_maps (hγ_maps j hζ)
  have hΦ_diff : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) :=
    differentiableOn_pi.mpr fun j ↦ hψInv_diff.comp (hγ_diff j) (hγ_maps j)
  have hψ_diff : DifferentiableOn ℂ ψ upperHalfPlaneSet :=
    TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun x (hx : 0 < x.im) ↦ hx.le
  have hψ_maps : MapsTo ψ upperHalfPlaneSet (ball (0 : ℂ) 1) :=
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
  let g : ℂ → ℂ := fun ζ ↦ ψ (f (Φ ζ))
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    hψ_diff.comp (hf.comp hΦ_diff hΦ_maps) (hmaps.comp hΦ_maps)
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    hψ_maps.comp (hmaps.comp hΦ_maps)
  have hΦ_zero : Φ 0 = polyMap z := by
    ext j
    have hγ0 : γ j 0 = ψ (z j : ℂ) := by
      simp [γ, a]
    rw [show Φ 0 j = ψInv (γ j 0) from rfl, hγ0, polyMap_apply]
    exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
      (TauCeti.add_I_ne_zero_of_im_nonneg (z j).im_pos.le)
  have hΦ_r : Φ (r : ℂ) = polyMap w := by
    ext j
    have hvr : v j * (r : ℂ) = u j :=
      div_mul_cancel₀ (u j) (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    have hγr : γ j (r : ℂ) = ψ (w j : ℂ) := by
      simp only [γ, hvr, u]
      exact TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (ha_norm j) (hb_ball j)
    rw [show Φ (r : ℂ) j = ψInv (γ j (r : ℂ)) from rfl, hγr, polyMap_apply]
    exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
      (TauCeti.add_I_ne_zero_of_im_nonneg (w j).im_pos.le)
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact hr_lt
  have hsp := TauCeti.hyperbolicDist_map_le hg_diff hg_maps h0_mem hr_mem
  have hg0 : g 0 = ψ (f (polyMap z)) := by simp [g, hΦ_zero]
  have hgr : g (r : ℂ) = ψ (f (polyMap w)) := by simp [g, hΦ_r]
  rw [hg0, hgr] at hsp
  have hnorm_r : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
  rw [poincareDist_eq_hyperbolicDist_cayley]
  refine hsp.trans_eq ?_
  rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right, hnorm_r, Real.artanh_tanh]

/-- **Poly-plane Schwarz–Pick inequality (membership form).** Version of
`Papers.arxiv_2012_10984.poincareDist_map_le` for points `z, w ∈ polySet n`. -/
theorem poincareDist_mem_map_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polySet n))
    (hmaps : MapsTo f (polySet n) upperHalfPlaneSet) {z w : Fin n → ℂ}
    (hz : z ∈ polySet n) (hw : w ∈ polySet n) :
    poincareDist ⟨f z, hmaps hz⟩ ⟨f w, hmaps hw⟩ ≤
      polyDist ((polyEquiv n).symm ⟨z, hz⟩) ((polyEquiv n).symm ⟨w, hw⟩) := by
  let z' : Fin n → ℍ := (polyEquiv n).symm ⟨z, hz⟩
  let w' : Fin n → ℍ := (polyEquiv n).symm ⟨w, hw⟩
  have hz' : polyMap z' = z := by
    ext j
    rw [polyMap_apply, polyEquiv_symm_apply]
  have hw' : polyMap w' = w := by
    ext j
    rw [polyMap_apply, polyEquiv_symm_apply]
  have hle := poincareDist_map_le hf hmaps z' w'
  have hfz : (⟨f (polyMap z'), hmaps (polyMap_mem_polySet z')⟩ : ℍ) = ⟨f z, hmaps hz⟩ := by
    ext
    simp [hz']
  have hfw : (⟨f (polyMap w'), hmaps (polyMap_mem_polySet w')⟩ : ℍ) = ⟨f w, hmaps hw⟩ := by
    ext
    simp [hw']
  rwa [hfz, hfw] at hle

/-! ### Poincaré distance asymptotic bounds -/

private theorem dist_conj_add_dist_pos (a b : ℍ) :
    0 < dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) + dist (a : ℂ) (b : ℂ) := by
  have hconj_ne : (a : ℂ) - starRingEnd ℂ (b : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, UpperHalfPlane.coe_im, Complex.zero_im] at him
    linarith [a.im_pos, b.im_pos]
  have hpos : 0 < dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) :=
    dist_pos.mpr (sub_ne_zero.mp hconj_ne)
  exact add_pos_of_pos_of_nonneg hpos dist_nonneg

/-- Exact difference identity comparing `poincareDist a b` with
`(1 / 2) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im))`. -/
theorem poincareDist_sub_half_log_eq (a b : ℍ) :
    poincareDist a b - (1 / 2 : ℝ) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im)) =
      Real.log ((dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) + dist (a : ℂ) (b : ℂ)) /
        (2 * ‖(b : ℂ)‖)) := by
  have hab_im : 0 < a.im * b.im := mul_pos a.im_pos b.im_pos
  have hb_norm : 0 < ‖(b : ℂ)‖ := norm_pos_iff.mpr b.ne_zero
  have hS_pos : 0 < dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) + dist (a : ℂ) (b : ℂ) :=
    dist_conj_add_dist_pos a b
  have hsqrt_eq :
      Real.sqrt (‖(b : ℂ)‖ ^ 2 / (a.im * b.im)) = ‖(b : ℂ)‖ / Real.sqrt (a.im * b.im) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hb_norm.le]
  have hhalf_log :
      (1 / 2 : ℝ) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im)) =
        Real.log (‖(b : ℂ)‖ / Real.sqrt (a.im * b.im)) := by
    rw [← hsqrt_eq, Real.log_sqrt (div_nonneg (sq_nonneg _) hab_im.le)]
    ring
  have hnum_pos :
      0 < (dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) + dist (a : ℂ) (b : ℂ)) /
        (2 * Real.sqrt (a.im * b.im)) := by
    positivity
  have hden_pos : 0 < ‖(b : ℂ)‖ / Real.sqrt (a.im * b.im) := by positivity
  rw [poincareDist_eq_log_div_sqrt, hhalf_log, ← Real.log_div hnum_pos.ne' hden_pos.ne']
  congr 1
  have hsqrt_ne : Real.sqrt (a.im * b.im) ≠ 0 := (Real.sqrt_pos.mpr hab_im).ne'
  field_simp [hb_norm.ne', hsqrt_ne]

/-- Sharp lower bound on `poincareDist a b - (1 / 2) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im))`
for `‖(a : ℂ)‖ < ‖(b : ℂ)‖`. -/
theorem log_one_sub_le_poincareDist_sub_half_log {a b : ℍ} (hab : ‖(a : ℂ)‖ < ‖(b : ℂ)‖) :
    Real.log (1 - ‖(a : ℂ)‖ / ‖(b : ℂ)‖) ≤
      poincareDist a b - (1 / 2 : ℝ) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im)) := by
  have hb_pos : 0 < ‖(b : ℂ)‖ := (norm_nonneg (a : ℂ)).trans_lt hab
  have h1_sub_pos : 0 < 1 - ‖(a : ℂ)‖ / ‖(b : ℂ)‖ :=
    sub_pos.mpr ((div_lt_one hb_pos).mpr hab)
  have hdist1 : ‖(b : ℂ)‖ - ‖(a : ℂ)‖ ≤ dist (a : ℂ) (b : ℂ) := by
    rw [dist_comm, Complex.dist_eq]
    exact norm_sub_norm_le (b : ℂ) (a : ℂ)
  have hdist2 : ‖(b : ℂ)‖ - ‖(a : ℂ)‖ ≤ dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) := by
    rw [dist_comm, Complex.dist_eq, ← Complex.norm_conj (b : ℂ)]
    exact norm_sub_norm_le (starRingEnd ℂ (b : ℂ)) (a : ℂ)
  rw [poincareDist_sub_half_log_eq]
  refine Real.log_le_log h1_sub_pos ?_
  rw [show 1 - ‖(a : ℂ)‖ / ‖(b : ℂ)‖ = (2 * (‖(b : ℂ)‖ - ‖(a : ℂ)‖)) / (2 * ‖(b : ℂ)‖) by
    field_simp [hb_pos.ne']]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Sharp upper bound on `poincareDist a b - (1 / 2) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im))`
for `‖(a : ℂ)‖ < ‖(b : ℂ)‖`. -/
theorem poincareDist_sub_half_log_le_log_one_add {a b : ℍ} (hab : ‖(a : ℂ)‖ < ‖(b : ℂ)‖) :
    poincareDist a b - (1 / 2 : ℝ) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im)) ≤
      Real.log (1 + ‖(a : ℂ)‖ / ‖(b : ℂ)‖) := by
  have hb_pos : 0 < ‖(b : ℂ)‖ := (norm_nonneg (a : ℂ)).trans_lt hab
  have hpos : 0 < (dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) + dist (a : ℂ) (b : ℂ)) /
      (2 * ‖(b : ℂ)‖) :=
    div_pos (dist_conj_add_dist_pos a b) (by positivity)
  have hdist1 : dist (a : ℂ) (b : ℂ) ≤ ‖(a : ℂ)‖ + ‖(b : ℂ)‖ := by
    rw [Complex.dist_eq]
    exact norm_sub_le (a : ℂ) (b : ℂ)
  have hdist2 : dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) ≤ ‖(a : ℂ)‖ + ‖(b : ℂ)‖ := by
    rw [Complex.dist_eq]
    calc
      ‖(a : ℂ) - starRingEnd ℂ (b : ℂ)‖ ≤ ‖(a : ℂ)‖ + ‖starRingEnd ℂ (b : ℂ)‖ :=
        norm_sub_le (a : ℂ) (starRingEnd ℂ (b : ℂ))
      _ = ‖(a : ℂ)‖ + ‖(b : ℂ)‖ := by rw [Complex.norm_conj]
  rw [poincareDist_sub_half_log_eq]
  refine Real.log_le_log hpos ?_
  rw [show 1 + ‖(a : ℂ)‖ / ‖(b : ℂ)‖ = (2 * (‖(a : ℂ)‖ + ‖(b : ℂ)‖)) / (2 * ‖(b : ℂ)‖) by
    field_simp [hb_pos.ne']
    ring]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Sharp absolute bound on `poincareDist a b - (1 / 2) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im))`
for `‖(a : ℂ)‖ < ‖(b : ℂ)‖`. -/
theorem abs_poincareDist_sub_half_log_le {a b : ℍ} (hab : ‖(a : ℂ)‖ < ‖(b : ℂ)‖) :
    |poincareDist a b - (1 / 2 : ℝ) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im))| ≤
      -Real.log (1 - ‖(a : ℂ)‖ / ‖(b : ℂ)‖) := by
  have hb_pos : 0 < ‖(b : ℂ)‖ := (norm_nonneg (a : ℂ)).trans_lt hab
  let t : ℝ := ‖(a : ℂ)‖ / ‖(b : ℂ)‖
  have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) hb_pos.le
  have ht1 : t < 1 := (div_lt_one hb_pos).mpr hab
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have h1pt : 0 < 1 + t := by linarith
  have hsq : (1 + t) * (1 - t) ≤ 1 := by nlinarith
  have hlog_sum : Real.log (1 + t) + Real.log (1 - t) ≤ 0 := by
    rw [← Real.log_mul h1pt.ne' h1mt.ne', ← Real.log_one]
    exact Real.log_le_log (mul_pos h1pt h1mt) hsq
  have hupper : poincareDist a b - (1 / 2 : ℝ) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im)) ≤
      -Real.log (1 - t) :=
    (poincareDist_sub_half_log_le_log_one_add hab).trans (by linarith)
  exact abs_le.mpr ⟨by linarith [log_one_sub_le_poincareDist_sub_half_log hab], hupper⟩

/-- Linear bound on `|poincareDist a b - (1 / 2) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im))|`
under the hypothesis `‖(a : ℂ)‖ ≤ ‖(b : ℂ)‖ / 2`. -/
theorem abs_poincareDist_sub_half_log_le_two_mul_div {a b : ℍ}
    (hab : ‖(a : ℂ)‖ ≤ ‖(b : ℂ)‖ / 2) :
    |poincareDist a b - (1 / 2 : ℝ) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im))| ≤
      2 * ‖(a : ℂ)‖ / ‖(b : ℂ)‖ := by
  have hb_pos : 0 < ‖(b : ℂ)‖ := norm_pos_iff.mpr b.ne_zero
  have hab_lt : ‖(a : ℂ)‖ < ‖(b : ℂ)‖ := lt_of_le_of_lt hab (half_lt_self hb_pos)
  let t : ℝ := ‖(a : ℂ)‖ / ‖(b : ℂ)‖
  have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) hb_pos.le
  have ht_half : t ≤ 1 / 2 := by
    rw [div_le_iff₀ hb_pos]
    linarith
  have h1mt : 1 / 2 ≤ 1 - t := by linarith
  have h1mt_pos : 0 < 1 - t := by linarith
  have hlog : -Real.log (1 - t) ≤ 2 * t := by
    rw [← Real.log_inv (1 - t)]
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mt_pos)
    have hinv : (1 - t)⁻¹ - 1 = t / (1 - t) := by
      field_simp [h1mt_pos.ne']
      ring
    have hdiv : t / (1 - t) ≤ 2 * t := by
      rw [div_le_iff₀ h1mt_pos]
      nlinarith
    linarith
  calc
    |poincareDist a b - (1 / 2 : ℝ) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im))|
      ≤ -Real.log (1 - t) := abs_poincareDist_sub_half_log_le hab_lt
    _ ≤ 2 * t := hlog
    _ = 2 * ‖(a : ℂ)‖ / ‖(b : ℂ)‖ := by ring

/-! ### Radial limit lower bound on imaginary parts -/

/-- For `0 < a.im`, `a.im ≤ ‖a‖ ^ 2 / a.im`. -/
theorem im_le_norm_sq_div_im {a : ℂ} (ha : 0 < a.im) : a.im ≤ ‖a‖ ^ 2 / a.im := by
  rw [le_div_iff₀ ha, ← sq, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg a.re]

private theorem poincareDist_poly_ray_le {n : ℕ} (hn : 0 < n) {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polySet n))
    (hmaps : MapsTo f (polySet n) upperHalfPlaneSet)
    {w : Fin n → ℝ} (hw : ∀ k : Fin n, 0 < w k)
    {z : Fin n → ℂ} (hz : z ∈ polySet n) (hzim : ∀ k : Fin n, (z k).im = w k)
    {s : ℝ} (hs : 0 < s) (hy : s • (fun k ↦ (w k : ℂ) * Complex.I) ∈ polySet n)
    (hs_norm : ∀ k : Fin n, 2 * ‖z k‖ ≤ s * w k) :
    poincareDist ⟨f z, hmaps hz⟩ ⟨f (s • fun k ↦ (w k : ℂ) * Complex.I), hmaps hy⟩ ≤
      (1 / 2 : ℝ) * Real.log s +
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
          fun k ↦ 2 * ‖z k‖ / w k) * s⁻¹ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  let M : ℝ := Finset.univ.sup' hne fun k ↦ 2 * ‖z k‖ / w k
  let zH : Fin n → ℍ := (polyEquiv n).symm ⟨z, hz⟩
  have hmap := poincareDist_mem_map_le hf hmaps hz hy
  rw [polyDist_eq_sup' hn] at hmap
  refine hmap.trans (Finset.sup'_le hne _ fun k _ ↦ ?_)
  let ykH : ℍ := (polyEquiv n).symm ⟨s • fun k ↦ (w k : ℂ) * Complex.I, hy⟩ k
  have hyk_coe : (ykH : ℂ) = (s • fun k ↦ (w k : ℂ) * Complex.I) k :=
    polyEquiv_symm_apply ⟨_, hy⟩ k
  have hyk_val : (s • fun k ↦ (w k : ℂ) * Complex.I) k = ((s * w k : ℝ) : ℂ) * Complex.I := by
    simp [Complex.real_smul]
    ring
  have hyk_norm : ‖(ykH : ℂ)‖ = s * w k := by
    rw [hyk_coe, hyk_val, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (mul_pos hs (hw k))]
  have hyk_im : ykH.im = s * w k := by
    rw [← UpperHalfPlane.coe_im, hyk_coe, hyk_val]
    simp
  have hzk_coe : (zH k : ℂ) = z k := polyEquiv_symm_apply ⟨z, hz⟩ k
  have hzk_im : (zH k).im = w k := by
    rw [← UpperHalfPlane.coe_im, hzk_coe, hzim k]
  have hzk_norm : ‖(zH k : ℂ)‖ = ‖z k‖ := by rw [hzk_coe]
  have hle_half : ‖(zH k : ℂ)‖ ≤ ‖(ykH : ℂ)‖ / 2 := by
    rw [hzk_norm, hyk_norm]
    linarith [hs_norm k]
  have hbd := abs_poincareDist_sub_half_log_le_two_mul_div hle_half
  have hlog_eq : ‖(ykH : ℂ)‖ ^ 2 / ((zH k).im * ykH.im) = s := by
    rw [hyk_norm, hzk_im, hyk_im]
    field_simp [hs.ne', (hw k).ne']
  have hupper := (abs_le.mp hbd).2
  rw [hlog_eq] at hupper
  have h2div : 2 * ‖(zH k : ℂ)‖ / ‖(ykH : ℂ)‖ ≤ M * s⁻¹ := by
    rw [hzk_norm, hyk_norm]
    have hk_le : 2 * ‖z k‖ / w k ≤ M := Finset.le_sup' (fun k ↦ 2 * ‖z k‖ / w k)
      (Finset.mem_univ k)
    calc
      2 * ‖z k‖ / (s * w k) = (2 * ‖z k‖ / w k) * s⁻¹ := by ring
      _ ≤ M * s⁻¹ := mul_le_mul_of_nonneg_right hk_le (inv_nonneg.mpr hs.le)
  linarith

private theorem le_poincareDist_smul (fz aH : ℍ) {s : ℝ} (hs : 0 < s)
    (hs_norm : 2 * ‖(fz : ℂ)‖ ≤ s * ‖(aH : ℂ)‖) :
    (1 / 2 : ℝ) * Real.log s +
        (1 / 2 : ℝ) * Real.log (‖(aH : ℂ)‖ ^ 2 / (fz.im * aH.im)) -
        (2 * ‖(fz : ℂ)‖ / ‖(aH : ℂ)‖) * s⁻¹ ≤
      poincareDist fz ((⟨s, hs⟩ : {x : ℝ // 0 < x}) • aH) := by
  let sPos : {x : ℝ // 0 < x} := ⟨s, hs⟩
  have ha_im_pos : 0 < aH.im := aH.im_pos
  have ha_norm_pos : 0 < ‖(aH : ℂ)‖ := norm_pos_iff.mpr aH.ne_zero
  have hfz_im_pos : 0 < fz.im := fz.im_pos
  have hta_norm : ‖((sPos • aH : ℍ) : ℂ)‖ = s * ‖(aH : ℂ)‖ := by
    rw [UpperHalfPlane.coe_pos_real_smul, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs]
  have hta_im : (sPos • aH).im = s * aH.im := by
    rw [UpperHalfPlane.pos_real_im]
  have hfz_le_half : ‖(fz : ℂ)‖ ≤ ‖((sPos • aH : ℍ) : ℂ)‖ / 2 := by
    rw [hta_norm]
    linarith
  have hbd_ta := abs_poincareDist_sub_half_log_le_two_mul_div hfz_le_half
  have hlower_ta := (abs_le.mp hbd_ta).1
  have hratio_ta :
      ‖((sPos • aH : ℍ) : ℂ)‖ ^ 2 / (fz.im * (sPos • aH).im) =
        s * (‖(aH : ℂ)‖ ^ 2 / (fz.im * aH.im)) := by
    rw [hta_norm, hta_im]
    field_simp [hs.ne', hfz_im_pos.ne', ha_im_pos.ne']
  have hconst_pos : 0 < ‖(aH : ℂ)‖ ^ 2 / (fz.im * aH.im) := by positivity
  have hlog_ta :
      Real.log (‖((sPos • aH : ℍ) : ℂ)‖ ^ 2 / (fz.im * (sPos • aH).im)) =
        Real.log s + Real.log (‖(aH : ℂ)‖ ^ 2 / (fz.im * aH.im)) := by
    rw [hratio_ta, Real.log_mul hs.ne' hconst_pos.ne']
  rw [hlog_ta, hta_norm] at hlower_ta
  have h2fz_eq : 2 * ‖(fz : ℂ)‖ / (s * ‖(aH : ℂ)‖) = (2 * ‖(fz : ℂ)‖ / ‖(aH : ℂ)‖) * s⁻¹ := by
    ring
  rw [h2fz_eq] at hlower_ta
  linarith

/-- **Imaginary-part lower bound via Poincaré asymptotics.** If `f : (Fin n → ℂ) → ℂ` is
holomorphic on `polySet n` into `upperHalfPlaneSet` and `t j⁻¹ * f (t j • (i w)) → a ∈ ℍ` along
`t j → +∞`, then `‖a‖ ^ 2 / a.im ≤ (f z).im` for every `z ∈ polySet n` with `(z k).im = w k`. -/
theorem im_ge_norm_sq_div_im_of_tendsto {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polySet n))
    (hmaps : MapsTo f (polySet n) upperHalfPlaneSet)
    {w : Fin n → ℝ} (hw : ∀ k : Fin n, 0 < w k)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {a : ℂ} (ha : a ∈ upperHalfPlaneSet)
    (hlim : Tendsto (fun j ↦ (t j : ℂ)⁻¹ * f (t j • fun k ↦ (w k : ℂ) * Complex.I))
      atTop (𝓝 a))
    {z : Fin n → ℂ} (hz : z ∈ polySet n) (hzim : ∀ k : Fin n, (z k).im = w k) :
    ‖a‖ ^ 2 / a.im ≤ (f z).im := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz_eq : ∀ j : ℕ, t j • (fun k : Fin 0 ↦ (w k : ℂ) * Complex.I) = z := by
      intro j
      ext k
      exact Fin.elim0 k
    have hconst :
        (fun j : ℕ ↦ (t j : ℂ)⁻¹ * f (t j • fun k : Fin 0 ↦ (w k : ℂ) * Complex.I)) =
          fun j ↦ (t j : ℂ)⁻¹ * f z := by
      funext j
      rw [hz_eq j]
    rw [hconst] at hlim
    have hreal : Tendsto (fun j : ℕ ↦ (t j)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp ht
    have hcinv : Tendsto (fun j : ℕ ↦ (t j : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
      have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
      rw [← h0]
      refine ((Complex.continuous_ofReal.tendsto 0).comp hreal).congr fun j ↦ ?_
      exact Complex.ofReal_inv (t j)
    have hzero : Tendsto (fun j : ℕ ↦ (t j : ℂ)⁻¹ * f z) atTop (𝓝 0) := by
      simpa using hcinv.mul_const (f z)
    have ha0 : a = 0 := tendsto_nhds_unique hlim hzero
    have haim : (0 : ℝ) < a.im := ha
    rw [ha0, Complex.zero_im] at haim
    exact False.elim (lt_irrefl 0 haim)
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
    have ha_im_pos : 0 < a.im := ha
    have ha_ne : a ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_im] at ha_im_pos
      exact lt_irrefl 0 ha_im_pos
    have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    have hfz_im_pos : 0 < (f z).im := hmaps hz
    let fz : ℍ := ⟨f z, hmaps hz⟩
    let aH : ℍ := ⟨a, ha⟩
    let q : Fin n → ℂ := fun k ↦ (w k : ℂ) * Complex.I
    let y : ℕ → Fin n → ℂ := fun j ↦ t j • q
    let b : ℕ → ℂ := fun j ↦ (t j : ℂ)⁻¹ * f (y j)
    let M : ℝ := Finset.univ.sup' hne fun k ↦ 2 * ‖z k‖ / w k
    have ht_pos : ∀ᶠ j in atTop, 0 < t j := ht.eventually (eventually_gt_atTop 0)
    have hb_mem : ∀ᶠ j in atTop, b j ∈ upperHalfPlaneSet :=
      hlim.eventually (isOpen_upperHalfPlaneSet.mem_nhds ha)
    have hy_norm : ∀ᶠ j in atTop, ∀ k : Fin n, 2 * ‖z k‖ ≤ t j * w k :=
      eventually_all.mpr fun k ↦
        (ht.atTop_mul_const (hw k)).eventually (eventually_ge_atTop (2 * ‖z k‖))
    have ha_norm_ev : ∀ᶠ j in atTop, 2 * ‖f z‖ ≤ t j * ‖a‖ :=
      (ht.atTop_mul_const ha_norm_pos).eventually (eventually_ge_atTop (2 * ‖f z‖))
    have hev_ineq : ∀ᶠ j in atTop,
        (1 / 2 : ℝ) * Real.log (‖a‖ ^ 2 / ((f z).im * a.im)) - (2 * ‖f z‖ / ‖a‖) * (t j)⁻¹ ≤
          M * (t j)⁻¹ + poincareDist (UpperHalfPlane.ofComplex (b j)) aH := by
      filter_upwards [ht_pos, hb_mem, hy_norm, ha_norm_ev] with j htj hbj hyk hfa
      have hy_mem : y j ∈ polySet n := mem_polySet_iff.mpr fun k ↦ by
        have hyim : (y j k).im = t j * w k := by simp [y, q, Complex.real_smul]
        rw [hyim]
        exact mul_pos htj (hw k)
      let tPos : {x : ℝ // 0 < x} := ⟨t j, htj⟩
      let fy : ℍ := ⟨f (y j), hmaps hy_mem⟩
      let bjH : ℍ := ⟨b j, hbj⟩
      have hfy_eq : fy = tPos • bjH := by
        ext
        change f (y j) = (t j : ℝ) • b j
        rw [Complex.real_smul, show b j = (t j : ℂ)⁻¹ * f (y j) from rfl,
          mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr htj.ne')]
      have hofC : UpperHalfPlane.ofComplex (b j) = bjH :=
        UpperHalfPlane.ofComplex_apply_of_im_pos hbj
      have htri : poincareDist fz (tPos • aH) ≤ poincareDist fz fy + poincareDist bjH aH := by
        calc
          poincareDist fz (tPos • aH) ≤ poincareDist fz fy + poincareDist fy (tPos • aH) :=
            poincareDist_triangle fz fy (tPos • aH)
          _ = poincareDist fz fy + poincareDist (tPos • bjH) (tPos • aH) := by rw [hfy_eq]
          _ = poincareDist fz fy + poincareDist bjH aH := by rw [poincareDist_pos_smul]
      have hpoly : poincareDist fz fy ≤ (1 / 2 : ℝ) * Real.log (t j) + M * (t j)⁻¹ :=
        poincareDist_poly_ray_le hn hf hmaps hw hz hzim htj hy_mem hyk
      have hlow : (1 / 2 : ℝ) * Real.log (t j) +
            (1 / 2 : ℝ) * Real.log (‖a‖ ^ 2 / ((f z).im * a.im)) -
            (2 * ‖f z‖ / ‖a‖) * (t j)⁻¹ ≤
          poincareDist fz (tPos • aH) :=
        le_poincareDist_smul fz aH htj hfa
      rw [hofC]
      linarith
    have hinv_tendsto : Tendsto (fun j : ℕ ↦ (t j)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ht
    have hbH_tendsto : Tendsto (fun j : ℕ ↦ UpperHalfPlane.ofComplex (b j)) atTop (𝓝 aH) := by
      rw [UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff]
      refine hlim.congr' ?_
      filter_upwards [hb_mem] with j hbj
      change b j = (UpperHalfPlane.ofComplex (b j) : ℂ)
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hbj]
    have hdist_tendsto :
        Tendsto (fun j : ℕ ↦ poincareDist (UpperHalfPlane.ofComplex (b j)) aH) atTop (𝓝 0) := by
      have hc : Continuous (fun p : ℍ ↦ poincareDist p aH) :=
        continuous_poincareDist.comp (continuous_id.prodMk continuous_const)
      have h := (hc.tendsto aH).comp hbH_tendsto
      rwa [poincareDist_self] at h
    have hlhs_tendsto :
        Tendsto (fun j : ℕ ↦
            (1 / 2 : ℝ) * Real.log (‖a‖ ^ 2 / ((f z).im * a.im)) - (2 * ‖f z‖ / ‖a‖) * (t j)⁻¹)
          atTop (𝓝 ((1 / 2 : ℝ) * Real.log (‖a‖ ^ 2 / ((f z).im * a.im)))) := by
      simpa using tendsto_const_nhds.sub (hinv_tendsto.const_mul (2 * ‖f z‖ / ‖a‖))
    have hrhs_tendsto :
        Tendsto (fun j : ℕ ↦ M * (t j)⁻¹ + poincareDist (UpperHalfPlane.ofComplex (b j)) aH)
          atTop (𝓝 0) := by
      simpa using (hinv_tendsto.const_mul M).add hdist_tendsto
    have hle_lim : (1 / 2 : ℝ) * Real.log (‖a‖ ^ 2 / ((f z).im * a.im)) ≤ 0 :=
      le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto hev_ineq
    have hlog_nonpos : Real.log (‖a‖ ^ 2 / ((f z).im * a.im)) ≤ 0 := by linarith
    have hratio_pos : 0 < ‖a‖ ^ 2 / ((f z).im * a.im) := by positivity
    have hratio_le_one : ‖a‖ ^ 2 / ((f z).im * a.im) ≤ 1 :=
      (Real.log_nonpos_iff hratio_pos.le).mp hlog_nonpos
    rw [div_le_one (mul_pos hfz_im_pos ha_im_pos)] at hratio_le_one
    rw [div_le_iff₀ ha_im_pos]
    linarith

/-- **Imaginary-part lower bound (simplified form).** Under the hypotheses of
`Papers.arxiv_2012_10984.im_ge_norm_sq_div_im_of_tendsto`, `a.im ≤ (f z).im`. -/
theorem im_ge_im_of_tendsto {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polySet n))
    (hmaps : MapsTo f (polySet n) upperHalfPlaneSet)
    {w : Fin n → ℝ} (hw : ∀ k : Fin n, 0 < w k)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {a : ℂ} (ha : a ∈ upperHalfPlaneSet)
    (hlim : Tendsto (fun j ↦ (t j : ℂ)⁻¹ * f (t j • fun k ↦ (w k : ℂ) * Complex.I))
      atTop (𝓝 a))
    {z : Fin n → ℂ} (hz : z ∈ polySet n) (hzim : ∀ k : Fin n, (z k).im = w k) :
    a.im ≤ (f z).im :=
  (im_le_norm_sq_div_im ha).trans
    (im_ge_norm_sq_div_im_of_tendsto hf hmaps hw ht ha hlim hz hzim)

end Papers.arxiv_2012_10984
