module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj Jain, "Classical inequalities for
   pseudo-integral", arXiv:2006.06927v1, https://arxiv.org/abs/2006.06927. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2006_06927.PseudoAlgebra

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Pseudo Hermite–Hadamard Inequalities (Section 4)

This module formalizes Section 4 ("Hermite-Hadamard Inequality") of Pankaj Jain's preprint
"Classical inequalities for pseudo-integral" (`arXiv:2006.06927v1`):

1. **Pseudo-convexity and pseudo-concavity (Definition 4.1 and Remark 4.6)**:
   * `IsPseudoConvexOn`: `f (t * x + (1 - t) * y) ≤_g (t ⊙ f x) ⊕ ((1 - t) ⊙ f y)` on `[a, b]`.
   * `IsPseudoConcaveOn`: reversed `≤_g` direction on `[a, b]`.
   * Exact equivalence bridges with classical `ConvexOn ℝ (Icc a b) (g ∘ f)` (for increasing `g`)
     and `ConcaveOn ℝ (Icc a b) (g ∘ f)` (for decreasing `g`).
2. **Pseudo Hermite–Hadamard double inequality (Theorem 4.2)**:
   * `gHermiteHadamard_le`: holds for BOTH strictly increasing and strictly decreasing generators
     under `IntervalIntegrable (g ∘ f) volume a b`.
   * `gHermiteHadamard_concave_ge`: reversed double inequality for pseudo-concave functions
     (Remark 4.6).
3. **$g$-Geometric–Logarithmic–Arithmetic Mean inequality (Corollary 4.3)**:
   * `gGeomLogArithMean_le`: `(u ⊗ v)^(1/2) ≤_g (1 / (g(Ln u) - g(Ln v))) ⊙ (u ⊖ v) ≤_g`
     `(1/2) ⊙ (u ⊕ v)` for increasing `g` and `0_g <_g u, v`, `u ≠ v`.
4. **El Farissi refinement (Theorem 4.5 and Remark 4.6)**:
   * `gElFarissiLower` / `gElFarissiUpper`: the refined lower and upper functionals `ℓ(λ)` and
     `L(λ)` for `λ ∈ [0, 1]` using the corrected midpoint `((1 + λ) * b + (1 - λ) * a) / 2`.
   * `gElFarissi_le` and `gElFarissi_concave_ge`: full four-step refinement chains holding for both
     strictly increasing and strictly decreasing generators across all `λ ∈ [0, 1]`.
5. **Counterexample and nonlinear generator witness**:
   * `elFarissi_source_typo_counterexample`: refutes the literal printed numerator
     `(1 + λ * b + (1 - λ) * a) / 2` of `main.tex:771`.
   * `cubicLinearGen_hermiteHadamard_witness`: joint satisfiability witness on `cubicLinearGen`
     using `f x = gExp g (gInv g x)` on `[0, 1]`.

## Main declarations

* `Papers.arxiv_2006_06927.IsPseudoConvexOn`, `Papers.arxiv_2006_06927.IsPseudoConcaveOn`:
  Definition 4.1 (`main.tex` line 688) and Remark 4.6 (`main.tex` line 824).
* `Papers.arxiv_2006_06927.gHermiteHadamard_le`: Theorem 4.2.
* `Papers.arxiv_2006_06927.gGeomLogArithMean_le`: Corollary 4.3.
* `Papers.arxiv_2006_06927.gElFarissiLower`, `Papers.arxiv_2006_06927.gElFarissiUpper`,
  `Papers.arxiv_2006_06927.gElFarissi_le`: Theorem 4.5.
* `Papers.arxiv_2006_06927.gHermiteHadamard_concave_ge`,
  `Papers.arxiv_2006_06927.gElFarissi_concave_ge`: Remark 4.6.

## Source correspondence

* Section 4 (`main.tex` lines 678–830): Definition 4.1 (`IsPseudoConvexOn`), Theorem 4.2
  (`gHermiteHadamard_le`), Corollary 4.3 (`gGeomLogArithMean_le`), Theorem 4.5
  (`gElFarissiLower`, `gElFarissiUpper`, `gElFarissi_le`), and Remark 4.6.

## Implementation notes

`main.tex:771` prints `(1 + λ b + (1 - λ) a) / 2` in place of `((1 + λ) b + (1 - λ) a) / 2` in the
definition of `ℓ(λ)` (Theorem 4.5), and `main.tex:814` prints `\le_e` for `\le_g`. See
`elFarissi_source_typo_counterexample` and `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2006_06927

/-! ### 1. Pseudo-Convexity and Pseudo-Concavity (Definition 4.1 & Remark 4.6) -/

section PseudoConvexity

/-- **Pseudo-convexity on `[a, b]`**: `f : ℝ → ℝ_g` is pseudo-convex on `[a, b]` if for all
`x, y ∈ [a, b]` and all `0 ≤ t ≤ 1`,
`f (t * x + (1 - t) * y) ≤_g (t ⊙ f x) ⊕ ((1 - t) ⊙ f y)`. -/
def IsPseudoConvexOn (g f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1,
    gLe g (f (t * x + (1 - t) * y)) (gAdd g (gSmul g t (f x)) (gSmul g (1 - t) (f y)))

/-- Definitional expansion of `IsPseudoConvexOn`. -/
theorem isPseudoConvexOn_def (g f : ℝ → ℝ) (a b : ℝ) :
    IsPseudoConvexOn g f a b ↔
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1,
        gLe g (f (t * x + (1 - t) * y)) (gAdd g (gSmul g t (f x)) (gSmul g (1 - t) (f y))) :=
  Iff.rfl

/-- **Pseudo-concavity on `[a, b]`**: `f : ℝ → ℝ_g` is pseudo-concave on `[a, b]` if for all
`x, y ∈ [a, b]` and all `0 ≤ t ≤ 1`,
`(t ⊙ f x) ⊕ ((1 - t) ⊙ f y) ≤_g f (t * x + (1 - t) * y)`. -/
def IsPseudoConcaveOn (g f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1,
    gLe g (gAdd g (gSmul g t (f x)) (gSmul g (1 - t) (f y))) (f (t * x + (1 - t) * y))

/-- Definitional expansion of `IsPseudoConcaveOn`. -/
theorem isPseudoConcaveOn_def (g f : ℝ → ℝ) (a b : ℝ) :
    IsPseudoConcaveOn g f a b ↔
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1,
        gLe g (gAdd g (gSmul g t (f x)) (gSmul g (1 - t) (f y))) (f (t * x + (1 - t) * y)) :=
  Iff.rfl

/-- For strictly increasing surjective `g`, pseudo-convexity of `f` on `[a, b]` is equivalent
to classical convexity of `g ∘ f` on `[a, b]`. -/
theorem isPseudoConvexOn_iff_convexOn_of_strictMono {g f : ℝ → ℝ}
    (hg : StrictMono g) (hsurj : Function.Surjective g) (a b : ℝ) :
    IsPseudoConvexOn g f a b ↔ ConvexOn ℝ (Icc a b) (g ∘ f) := by
  refine ⟨fun h => ⟨convex_Icc a b, fun x hx y hy s t hs ht hst => ?_⟩,
    fun h x hx y hy t ht => ?_⟩
  · have ht_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
    have h1 := h x hx y hy s ht_mem
    rw [gLe_iff_le (Or.inl hg) hsurj, gAdd_def, g_gSmul hsurj, g_gSmul hsurj,
      ← hg.le_iff_le, g_gInv hsurj] at h1
    have ht' : t = 1 - s := by linarith
    subst ht'
    simpa [smul_eq_mul] using h1
  · rw [gLe_iff_le (Or.inl hg) hsurj, gAdd_def, g_gSmul hsurj, g_gSmul hsurj,
      ← hg.le_iff_le, g_gInv hsurj]
    have h1 := h.2 hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring)
    simpa [smul_eq_mul] using h1

/-- For strictly decreasing surjective `g`, pseudo-convexity of `f` on `[a, b]` is equivalent
to classical convexity of `-(g ∘ f)` on `[a, b]` (i.e., concavity of `g ∘ f`). -/
theorem isPseudoConvexOn_iff_convexOn_neg_of_strictAnti {g f : ℝ → ℝ}
    (hg : StrictAnti g) (hsurj : Function.Surjective g) (a b : ℝ) :
    IsPseudoConvexOn g f a b ↔ ConvexOn ℝ (Icc a b) (fun x ↦ -(g (f x))) := by
  refine ⟨fun h => ⟨convex_Icc a b, fun x hx y hy s t hs ht hst => ?_⟩,
    fun h x hx y hy t ht => ?_⟩
  · have ht_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
    have h1 := h x hx y hy s ht_mem
    rw [gLe_iff_le (Or.inr hg) hsurj, gAdd_def, g_gSmul hsurj, g_gSmul hsurj,
      ← hg.le_iff_ge, g_gInv hsurj] at h1
    have ht' : t = 1 - s := by linarith
    subst ht'
    simp only [smul_eq_mul]
    linarith
  · rw [gLe_iff_le (Or.inr hg) hsurj, gAdd_def, g_gSmul hsurj, g_gSmul hsurj,
      ← hg.le_iff_ge, g_gInv hsurj]
    have h1 := h.2 hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring)
    simp only [smul_eq_mul] at h1
    linarith

/-- For strictly increasing surjective `g`, pseudo-concavity of `f` on `[a, b]` is equivalent
to classical convexity of `-(g ∘ f)` on `[a, b]`. -/
theorem isPseudoConcaveOn_iff_convexOn_neg_of_strictMono {g f : ℝ → ℝ}
    (hg : StrictMono g) (hsurj : Function.Surjective g) (a b : ℝ) :
    IsPseudoConcaveOn g f a b ↔ ConvexOn ℝ (Icc a b) (fun x ↦ -(g (f x))) := by
  refine ⟨fun h => ⟨convex_Icc a b, fun x hx y hy s t hs ht hst => ?_⟩,
    fun h x hx y hy t ht => ?_⟩
  · have ht_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
    have h1 := h x hx y hy s ht_mem
    rw [gLe_iff_le (Or.inl hg) hsurj, gAdd_def, g_gSmul hsurj, g_gSmul hsurj,
      ← hg.le_iff_le, g_gInv hsurj] at h1
    have ht' : t = 1 - s := by linarith
    subst ht'
    simp only [smul_eq_mul]
    linarith
  · rw [gLe_iff_le (Or.inl hg) hsurj, gAdd_def, g_gSmul hsurj, g_gSmul hsurj,
      ← hg.le_iff_le, g_gInv hsurj]
    have h1 := h.2 hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring)
    simp only [smul_eq_mul] at h1
    linarith

/-- For strictly decreasing surjective `g`, pseudo-concavity of `f` on `[a, b]` is equivalent
to classical convexity of `g ∘ f` on `[a, b]`. -/
theorem isPseudoConcaveOn_iff_convexOn_of_strictAnti {g f : ℝ → ℝ}
    (hg : StrictAnti g) (hsurj : Function.Surjective g) (a b : ℝ) :
    IsPseudoConcaveOn g f a b ↔ ConvexOn ℝ (Icc a b) (g ∘ f) := by
  refine ⟨fun h => ⟨convex_Icc a b, fun x hx y hy s t hs ht hst => ?_⟩,
    fun h x hx y hy t ht => ?_⟩
  · have ht_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
    have h1 := h x hx y hy s ht_mem
    rw [gLe_iff_le (Or.inr hg) hsurj, gAdd_def, g_gSmul hsurj, g_gSmul hsurj,
      ← hg.le_iff_ge, g_gInv hsurj] at h1
    have ht' : t = 1 - s := by linarith
    subst ht'
    simpa [smul_eq_mul] using h1
  · rw [gLe_iff_le (Or.inr hg) hsurj, gAdd_def, g_gSmul hsurj, g_gSmul hsurj,
      ← hg.le_iff_ge, g_gInv hsurj]
    have h1 := h.2 hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring)
    simpa [smul_eq_mul] using h1

end PseudoConvexity

/-! ### 2. Classical El Farissi Helper for Convex Real Functions -/

section ClassicalElFarissi

private lemma real_hermiteHadamard_bounds {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hφ : ConvexOn ℝ (Icc a b) φ) (hfi : IntervalIntegrable φ volume a b) :
    φ ((a + b) / 2) ≤ (b - a)⁻¹ * ∫ x in a..b, φ x ∧
      (b - a)⁻¹ * ∫ x in a..b, φ x ≤ (φ a + φ b) / 2 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hlin (t : ℝ) : (1 - t) * a + t * b = (b - a) * t + a := by ring
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ φ ((1 - t) * a + t * b)) volume 0 1 := by
    simp_rw [hlin]
    simpa [hne] using (hfi.comp_add_right a).comp_mul_left (c := b - a)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ φ (t * a + (1 - t) * b)) volume 0 1 := by
    have hswap : (fun t : ℝ ↦ φ (t * a + (1 - t) * b)) =
        fun t ↦ φ ((1 - (1 - t)) * a + (1 - t) * b) := by ext t; ring_nf
    rw [hswap]; simpa using (hint1.comp_sub_left 1).symm
  have hsymm_int : IntervalIntegrable
      (fun t : ℝ ↦ (φ ((1 - t) * a + t * b) + φ (t * a + (1 - t) * b)) / 2) volume 0 1 := by
    simpa only [div_eq_mul_inv] using (hint1.add hint2).mul_const (2⁻¹ : ℝ)
  have hi1 : ∫ t in (0 : ℝ)..1, φ ((1 - t) * a + t * b) = (b - a)⁻¹ * ∫ x in a..b, φ x := by
    simp_rw [hlin]; rw [intervalIntegral.integral_comp_mul_add φ hne a]; simp [smul_eq_mul]
  have hi2 : ∫ t in (0 : ℝ)..1, φ (t * a + (1 - t) * b) = (b - a)⁻¹ * ∫ x in a..b, φ x := by
    have hswap : (fun t : ℝ ↦ φ (t * a + (1 - t) * b)) =
        fun t ↦ φ ((1 - (1 - t)) * a + (1 - t) * b) := by ext t; ring_nf
    rw [hswap, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ φ ((1 - u) * a + u * b)) 1]
    simpa using hi1
  have hmean : (b - a)⁻¹ * ∫ x in a..b, φ x =
      ∫ t in (0 : ℝ)..1, (φ ((1 - t) * a + t * b) + φ (t * a + (1 - t) * b)) / 2 := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add hint1 hint2, hi1, hi2]
    ring
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      φ ((a + b) / 2) ≤ (φ ((1 - t) * a + t * b) + φ (t * a + (1 - t) * b)) / 2 ∧
        (φ ((1 - t) * a + t * b) + φ (t * a + (1 - t) * b)) / 2 ≤ (φ a + φ b) / 2 := fun t ht ↦ by
    have hp1 : (1 - t) * a + t * b ∈ Icc a b :=
      ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    have hp2 : t * a + (1 - t) * b ∈ Icc a b :=
      ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hb_mem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have hmid_eq : (2⁻¹ : ℝ) • ((1 - t) * a + t * b) + (2⁻¹ : ℝ) • (t * a + (1 - t) * b) =
        (a + b) / 2 := by simp only [smul_eq_mul]; ring
    have hlow := @hφ.2 _ hp1 _ hp2 2⁻¹ 2⁻¹ (by positivity) (by positivity) (by ring)
    rw [hmid_eq, smul_eq_mul, smul_eq_mul] at hlow
    have hup1 := @hφ.2 _ ha_mem _ hb_mem (1 - t) t (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hup2 := @hφ.2 _ ha_mem _ hb_mem t (1 - t) ht.1 (sub_nonneg.mpr ht.2) (by ring)
    simp only [smul_eq_mul] at hup1 hup2
    exact ⟨by linarith, by linarith⟩
  rw [hmean]
  refine ⟨?_, ?_⟩
  · simpa using intervalIntegral.integral_mono_on zero_le_one
      intervalIntegrable_const hsymm_int fun t ht ↦ (hpt t ht).1
  · simpa using intervalIntegral.integral_mono_on zero_le_one
      hsymm_int intervalIntegrable_const fun t ht ↦ (hpt t ht).2

private lemma real_elFarissi_bounds {φ : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hφ : ConvexOn ℝ (Icc a b) φ) (hfi : IntervalIntegrable φ volume a b)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let σ := lam * b + (1 - lam) * a
    let ell := lam * φ ((lam * b + (2 - lam) * a) / 2) +
      (1 - lam) * φ (((1 + lam) * b + (1 - lam) * a) / 2)
    let L := (φ σ + lam * φ a + (1 - lam) * φ b) / 2
    φ ((a + b) / 2) ≤ ell ∧ ell ≤ (b - a)⁻¹ * ∫ x in a..b, φ x ∧
      (b - a)⁻¹ * ∫ x in a..b, φ x ≤ L ∧ L ≤ (φ a + φ b) / 2 := by
  intro σ ell L
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb_mem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hσ_mem : σ ∈ Icc a b := ⟨by nlinarith, by nlinarith⟩
  have h1_mem : (lam * b + (2 - lam) * a) / 2 ∈ Icc a b := ⟨by nlinarith, by nlinarith⟩
  have h2_mem : ((1 + lam) * b + (1 - lam) * a) / 2 ∈ Icc a b :=
    ⟨by nlinarith, by nlinarith⟩
  have hstep1 : φ ((a + b) / 2) ≤ ell := by
    have hcomb : lam • ((lam * b + (2 - lam) * a) / 2) +
        (1 - lam) • (((1 + lam) * b + (1 - lam) * a) / 2) = (a + b) / 2 := by
      simp only [smul_eq_mul]; ring
    have hcvx := @hφ.2 _ h1_mem _ h2_mem lam (1 - lam) hlam0 (sub_nonneg.mpr hlam1) (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hcvx
    exact hcvx
  have hstep4 : L ≤ (φ a + φ b) / 2 := by
    have hcvx := @hφ.2 _ hb_mem _ ha_mem lam (1 - lam) hlam0 (sub_nonneg.mpr hlam1) (by ring)
    simp only [smul_eq_mul] at hcvx
    change (φ σ + lam * φ a + (1 - lam) * φ b) / 2 ≤ (φ a + φ b) / 2
    dsimp only [σ]
    linarith
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hsplit : lam = 0 ∨ lam = 1 ∨ (0 < lam ∧ lam < 1) := by
    rcases eq_or_lt_of_le hlam0 with rfl | h0
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hlam1 with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨h0, h1⟩)
  obtain ⟨hstep2, hstep3⟩ : ell ≤ (b - a)⁻¹ * ∫ x in a..b, φ x ∧
      (b - a)⁻¹ * ∫ x in a..b, φ x ≤ L := by
    have hhh := real_hermiteHadamard_bounds hab hφ hfi
    rcases hsplit with rfl | rfl | ⟨hlam_pos, hlam_lt⟩
    · have hσa : σ = a := by simp [σ]
      have hell : ell = φ ((a + b) / 2) := by simp only [ell]; ring_nf
      have hL : L = (φ a + φ b) / 2 := by simp only [L, hσa]; ring
      rw [hell, hL]
      exact hhh
    · have hσb : σ = b := by simp [σ]
      have hell : ell = φ ((a + b) / 2) := by simp only [ell]; ring_nf
      have hL : L = (φ a + φ b) / 2 := by simp only [L, hσb]; ring
      rw [hell, hL]
      exact hhh
    · have haσ : a < σ := by dsimp [σ]; nlinarith
      have hσb : σ < b := by dsimp [σ]; nlinarith
      have hint_on : IntegrableOn φ (Icc a b) volume :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hfi
      have hint_aσ : IntervalIntegrable φ volume a σ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le haσ.le).mpr
          (hint_on.mono_set (Icc_subset_Icc_right hσ_mem.2))
      have hint_σb : IntervalIntegrable φ volume σ b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hσb.le).mpr
          (hint_on.mono_set (Icc_subset_Icc_left hσ_mem.1))
      have hφ_aσ : ConvexOn ℝ (Icc a σ) φ :=
        hφ.subset (Icc_subset_Icc_right hσ_mem.2) (convex_Icc a σ)
      have hφ_σb : ConvexOn ℝ (Icc σ b) φ :=
        hφ.subset (Icc_subset_Icc_left hσ_mem.1) (convex_Icc σ b)
      have h1 := real_hermiteHadamard_bounds haσ hφ_aσ hint_aσ
      have h2 := real_hermiteHadamard_bounds hσb hφ_σb hint_σb
      have hσ_a_eq : σ - a = lam * (b - a) := by dsimp [σ]; ring
      have hb_σ_eq : b - σ = (1 - lam) * (b - a) := by dsimp [σ]; ring
      have hmid1 : (a + σ) / 2 = (lam * b + (2 - lam) * a) / 2 := by dsimp [σ]; ring
      have hmid2 : (σ + b) / 2 = ((1 + lam) * b + (1 - lam) * a) / 2 := by dsimp [σ]; ring
      have hl_mul : lam * φ ((a + σ) / 2) ≤ (b - a)⁻¹ * ∫ x in a..σ, φ x := by
        have hm := mul_le_mul_of_nonneg_left h1.1 hlam0
        have heq : lam * ((σ - a)⁻¹ * ∫ x in a..σ, φ x) = (b - a)⁻¹ * ∫ x in a..σ, φ x := by
          rw [hσ_a_eq, mul_inv_rev]
          field_simp [hba_pos.ne', hlam_pos.ne']
        exact hm.trans_eq heq
      have hr_mul : (1 - lam) * φ ((σ + b) / 2) ≤ (b - a)⁻¹ * ∫ x in σ..b, φ x := by
        have hm := mul_le_mul_of_nonneg_left h2.1 (sub_nonneg.mpr hlam1)
        have h1lam : 0 < 1 - lam := sub_pos.mpr hlam_lt
        have heq : (1 - lam) * ((b - σ)⁻¹ * ∫ x in σ..b, φ x) =
            (b - a)⁻¹ * ∫ x in σ..b, φ x := by
          rw [hb_σ_eq, mul_inv_rev]
          field_simp [hba_pos.ne', h1lam.ne']
        exact hm.trans_eq heq
      have hu_mul1 : (b - a)⁻¹ * ∫ x in a..σ, φ x ≤ lam * ((φ a + φ σ) / 2) := by
        have hm := mul_le_mul_of_nonneg_left h1.2 hlam0
        have heq : lam * ((σ - a)⁻¹ * ∫ x in a..σ, φ x) = (b - a)⁻¹ * ∫ x in a..σ, φ x := by
          rw [hσ_a_eq, mul_inv_rev]
          field_simp [hba_pos.ne', hlam_pos.ne']
        exact heq.symm.trans_le hm
      have hu_mul2 : (b - a)⁻¹ * ∫ x in σ..b, φ x ≤ (1 - lam) * ((φ σ + φ b) / 2) := by
        have hm := mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.mpr hlam1)
        have h1lam : 0 < 1 - lam := sub_pos.mpr hlam_lt
        have heq : (1 - lam) * ((b - σ)⁻¹ * ∫ x in σ..b, φ x) =
            (b - a)⁻¹ * ∫ x in σ..b, φ x := by
          rw [hb_σ_eq, mul_inv_rev]
          field_simp [hba_pos.ne', h1lam.ne']
        exact heq.symm.trans_le hm
      have hint_split : ∫ x in a..b, φ x = (∫ x in a..σ, φ x) + ∫ x in σ..b, φ x :=
        (intervalIntegral.integral_add_adjacent_intervals hint_aσ hint_σb).symm
      refine ⟨?_, ?_⟩
      · calc ell
            = lam * φ ((a + σ) / 2) + (1 - lam) * φ ((σ + b) / 2) := by rw [hmid1, hmid2]
          _ ≤ ((b - a)⁻¹ * ∫ x in a..σ, φ x) + (b - a)⁻¹ * ∫ x in σ..b, φ x :=
              add_le_add hl_mul hr_mul
          _ = (b - a)⁻¹ * ∫ x in a..b, φ x := by rw [hint_split, mul_add]
      · calc (b - a)⁻¹ * ∫ x in a..b, φ x
            = ((b - a)⁻¹ * ∫ x in a..σ, φ x) + (b - a)⁻¹ * ∫ x in σ..b, φ x := by
              rw [hint_split, mul_add]
          _ ≤ lam * ((φ a + φ σ) / 2) + (1 - lam) * ((φ σ + φ b) / 2) :=
              add_le_add hu_mul1 hu_mul2
          _ = L := by dsimp only [L]; ring
  exact ⟨hstep1, hstep2, hstep3, hstep4⟩

end ClassicalElFarissi

/-! ### 3. Pseudo Hermite–Hadamard, Mean Inequalities, and El Farissi Refinement -/

section HermiteHadamard

variable {g : ℝ → ℝ}

/-- Lower El Farissi functional
`ℓ(λ) = λ ⊙ f((λ b + (2 - λ) a) / 2) ⊕ (1 - λ) ⊙ f(((1 + λ) b + (1 - λ) a) / 2)`. -/
noncomputable def gElFarissiLower (g f : ℝ → ℝ) (a b lam : ℝ) : ℝ :=
  gAdd g (gSmul g lam (f ((lam * b + (2 - lam) * a) / 2)))
    (gSmul g (1 - lam) (f (((1 + lam) * b + (1 - lam) * a) / 2)))

/-- Definitional expansion of `gElFarissiLower`. -/
theorem gElFarissiLower_def (g f : ℝ → ℝ) (a b lam : ℝ) :
    gElFarissiLower g f a b lam =
      gAdd g (gSmul g lam (f ((lam * b + (2 - lam) * a) / 2)))
        (gSmul g (1 - lam) (f (((1 + lam) * b + (1 - lam) * a) / 2))) := rfl

/-- Upper El Farissi functional
`L(λ) = (1/2) ⊙ (f(λ b + (1 - λ) a) ⊕ λ ⊙ f a ⊕ (1 - λ) ⊙ f b)`. -/
noncomputable def gElFarissiUpper (g f : ℝ → ℝ) (a b lam : ℝ) : ℝ :=
  gSmul g (1 / 2) (gAdd g (f (lam * b + (1 - lam) * a))
    (gAdd g (gSmul g lam (f a)) (gSmul g (1 - lam) (f b))))

/-- Definitional expansion of `gElFarissiUpper`. -/
theorem gElFarissiUpper_def (g f : ℝ → ℝ) (a b lam : ℝ) :
    gElFarissiUpper g f a b lam =
      gSmul g (1 / 2) (gAdd g (f (lam * b + (1 - lam) * a))
        (gAdd g (gSmul g lam (f a)) (gSmul g (1 - lam) (f b)))) := rfl

private lemma g_elFarissi_eval (hsurj : Function.Surjective g) (f : ℝ → ℝ) (a b lam : ℝ) :
    g (gElFarissiLower g f a b lam) =
        lam * g (f ((lam * b + (2 - lam) * a) / 2)) +
          (1 - lam) * g (f (((1 + lam) * b + (1 - lam) * a) / 2)) ∧
      g (gSmul g (1 / (b - a)) (gIntegralOp g f a b)) = (b - a)⁻¹ * ∫ x in a..b, g (f x) ∧
      g (gElFarissiUpper g f a b lam) =
        (g (f (lam * b + (1 - lam) * a)) + lam * g (f a) + (1 - lam) * g (f b)) / 2 ∧
      g (gSmul g (1 / 2) (gAdd g (f a) (f b))) = (g (f a) + g (f b)) / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gElFarissiLower_def, gAdd_def, gSmul_def, g_gInv hsurj]
  · simp only [gSmul_def, gIntegralOp_def, g_gInv hsurj, one_div]
  · simp only [gElFarissiUpper_def, gSmul_def, gAdd_def, g_gInv hsurj]; ring
  · simp only [gSmul_def, gAdd_def, g_gInv hsurj]; ring

private lemma gElFarissi_chain_of_convexOn
    (hsurj : Function.Surjective g) {f : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hcvx : ConvexOn ℝ (Icc a b) (g ∘ f))
    (hfi : IntervalIntegrable (fun x ↦ g (f x)) volume a b)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let A := f ((a + b) / 2)
    let B := gElFarissiLower g f a b lam
    let C := gSmul g (1 / (b - a)) (gIntegralOp g f a b)
    let D := gElFarissiUpper g f a b lam
    let E := gSmul g (1 / 2) (gAdd g (f a) (f b))
    g A ≤ g B ∧ g B ≤ g C ∧ g C ≤ g D ∧ g D ≤ g E := by
  obtain ⟨s1, s2, s3, s4⟩ := real_elFarissi_bounds hab hcvx hfi hlam0 hlam1
  obtain ⟨eB, eC, eD, eE⟩ := g_elFarissi_eval hsurj f a b lam
  dsimp only
  rw [eB, eC, eD, eE]
  exact ⟨s1, s2, s3, s4⟩

private lemma gElFarissi_chain_of_convexOn_neg
    (hsurj : Function.Surjective g) {f : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hcvx : ConvexOn ℝ (Icc a b) (fun x ↦ -(g (f x))))
    (hfi : IntervalIntegrable (fun x ↦ g (f x)) volume a b)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let A := f ((a + b) / 2)
    let B := gElFarissiLower g f a b lam
    let C := gSmul g (1 / (b - a)) (gIntegralOp g f a b)
    let D := gElFarissiUpper g f a b lam
    let E := gSmul g (1 / 2) (gAdd g (f a) (f b))
    g E ≤ g D ∧ g D ≤ g C ∧ g C ≤ g B ∧ g B ≤ g A := by
  obtain ⟨s1, s2, s3, s4⟩ := real_elFarissi_bounds hab hcvx hfi.neg hlam0 hlam1
  rw [intervalIntegral.integral_neg] at s2 s3
  obtain ⟨eB, eC, eD, eE⟩ := g_elFarissi_eval hsurj f a b lam
  dsimp only
  rw [eB, eC, eD, eE]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma four_gLe_of_mono_g_le {g : ℝ → ℝ} (hg : StrictMono g)
    (hsurj : Function.Surjective g) {A B C D E : ℝ}
    (h : g A ≤ g B ∧ g B ≤ g C ∧ g C ≤ g D ∧ g D ≤ g E) :
    gLe g A B ∧ gLe g B C ∧ gLe g C D ∧ gLe g D E := by
  simp only [gLe_iff_le (Or.inl hg) hsurj]
  exact ⟨hg.le_iff_le.mp h.1, hg.le_iff_le.mp h.2.1,
    hg.le_iff_le.mp h.2.2.1, hg.le_iff_le.mp h.2.2.2⟩

private lemma four_gLe_of_anti_g_le {g : ℝ → ℝ} (hg : StrictAnti g)
    (hsurj : Function.Surjective g) {A B C D E : ℝ}
    (h : g A ≤ g B ∧ g B ≤ g C ∧ g C ≤ g D ∧ g D ≤ g E) :
    gLe g E D ∧ gLe g D C ∧ gLe g C B ∧ gLe g B A := by
  simp only [gLe_iff_le (Or.inr hg) hsurj]
  exact ⟨hg.le_iff_ge.mp h.2.2.2, hg.le_iff_ge.mp h.2.2.1,
    hg.le_iff_ge.mp h.2.1, hg.le_iff_ge.mp h.1⟩

private lemma gLe_trans {g : ℝ → ℝ} (hg : StrictMono g ∨ StrictAnti g)
    (hsurj : Function.Surjective g) {x y z : ℝ}
    (hxy : gLe g x y) (hyz : gLe g y z) : gLe g x z := by
  rw [gLe_iff_le hg hsurj] at hxy hyz ⊢
  exact hxy.trans hyz

/-- **El Farissi refinement of pseudo Hermite–Hadamard inequality**:
for `a < b`, any strictly monotone (increasing or decreasing) surjective `g`, any pseudo-convex
`f : ℝ → ℝ_g` on `[a, b]` with `g ∘ f` interval integrable, and all `λ ∈ [0, 1]`,
`f((a + b) / 2) ≤_g ℓ(λ) ≤_g (1 / (b - a)) ⊙ ∫^⊕_{[a, b]} f(x) ⊗ dx ≤_g L(λ) ≤_g`
`(1 / 2) ⊙ (f a ⊕ f b)`. -/
theorem gElFarissi_le (hg : StrictMono g ∨ StrictAnti g) (hsurj : Function.Surjective g)
    {f : ℝ → ℝ} {a b lam : ℝ} (hab : a < b) (hf : IsPseudoConvexOn g f a b)
    (hfi : IntervalIntegrable (fun x ↦ g (f x)) volume a b)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    gLe g (f ((a + b) / 2)) (gElFarissiLower g f a b lam) ∧
      gLe g (gElFarissiLower g f a b lam) (gSmul g (1 / (b - a)) (gIntegralOp g f a b)) ∧
      gLe g (gSmul g (1 / (b - a)) (gIntegralOp g f a b)) (gElFarissiUpper g f a b lam) ∧
      gLe g (gElFarissiUpper g f a b lam) (gSmul g (1 / 2) (gAdd g (f a) (f b))) := by
  rcases hg with hmono | hanti
  · have hcvx := (isPseudoConvexOn_iff_convexOn_of_strictMono hmono hsurj a b).mp hf
    exact four_gLe_of_mono_g_le hmono hsurj
      (gElFarissi_chain_of_convexOn hsurj hab hcvx hfi hlam0 hlam1)
  · have hcvx := (isPseudoConvexOn_iff_convexOn_neg_of_strictAnti hanti hsurj a b).mp hf
    have hch := gElFarissi_chain_of_convexOn_neg hsurj hab hcvx hfi hlam0 hlam1
    simp only [gLe_iff_le (Or.inr hanti) hsurj]
    exact ⟨hanti.le_iff_ge.mp hch.2.2.2, hanti.le_iff_ge.mp hch.2.2.1,
      hanti.le_iff_ge.mp hch.2.1, hanti.le_iff_ge.mp hch.1⟩

/-- **El Farissi refinement for pseudo-concave functions**:
when `f` is pseudo-concave on `[a, b]`, all four inequalities reverse direction. -/
theorem gElFarissi_concave_ge (hg : StrictMono g ∨ StrictAnti g) (hsurj : Function.Surjective g)
    {f : ℝ → ℝ} {a b lam : ℝ} (hab : a < b) (hf : IsPseudoConcaveOn g f a b)
    (hfi : IntervalIntegrable (fun x ↦ g (f x)) volume a b)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    gLe g (gSmul g (1 / 2) (gAdd g (f a) (f b))) (gElFarissiUpper g f a b lam) ∧
      gLe g (gElFarissiUpper g f a b lam) (gSmul g (1 / (b - a)) (gIntegralOp g f a b)) ∧
      gLe g (gSmul g (1 / (b - a)) (gIntegralOp g f a b)) (gElFarissiLower g f a b lam) ∧
      gLe g (gElFarissiLower g f a b lam) (f ((a + b) / 2)) := by
  rcases hg with hmono | hanti
  · have hcvx := (isPseudoConcaveOn_iff_convexOn_neg_of_strictMono hmono hsurj a b).mp hf
    have hch := gElFarissi_chain_of_convexOn_neg hsurj hab hcvx hfi hlam0 hlam1
    simp only [gLe_iff_le (Or.inl hmono) hsurj]
    exact ⟨hmono.le_iff_le.mp hch.1, hmono.le_iff_le.mp hch.2.1,
      hmono.le_iff_le.mp hch.2.2.1, hmono.le_iff_le.mp hch.2.2.2⟩
  · have hcvx := (isPseudoConcaveOn_iff_convexOn_of_strictAnti hanti hsurj a b).mp hf
    exact four_gLe_of_anti_g_le hanti hsurj
      (gElFarissi_chain_of_convexOn hsurj hab hcvx hfi hlam0 hlam1)

/-- **Pseudo Hermite–Hadamard inequality**: for `a < b`, any strictly monotone (increasing or
decreasing) surjective generator `g`, and any pseudo-convex function `f : ℝ → ℝ_g` on `[a, b]`
such that `g ∘ f` is interval integrable on `[a, b]`,
`f ((a + b) / 2) ≤_g (1 / (b - a)) ⊙ ∫^⊕_{[a, b]} f(x) ⊗ dx ≤_g (1 / 2) ⊙ (f a ⊕ f b)`. -/
theorem gHermiteHadamard_le (hg : StrictMono g ∨ StrictAnti g) (hsurj : Function.Surjective g)
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : IsPseudoConvexOn g f a b)
    (hfi : IntervalIntegrable (fun x ↦ g (f x)) volume a b) :
    gLe g (f ((a + b) / 2)) (gSmul g (1 / (b - a)) (gIntegralOp g f a b)) ∧
      gLe g (gSmul g (1 / (b - a)) (gIntegralOp g f a b))
        (gSmul g (1 / 2) (gAdd g (f a) (f b))) := by
  obtain ⟨e1, e2, e3, e4⟩ := gElFarissi_le hg hsurj hab hf hfi (lam := 0) le_rfl zero_le_one
  exact ⟨gLe_trans hg hsurj e1 e2, gLe_trans hg hsurj e3 e4⟩

/-- **Pseudo Hermite–Hadamard inequality for pseudo-concave functions**:
when `f` is pseudo-concave on `[a, b]`, both inequalities hold in the reversed direction
`(1 / 2) ⊙ (f a ⊕ f b) ≤_g (1 / (b - a)) ⊙ ∫^⊕_{[a, b]} f(x) ⊗ dx ≤_g f ((a + b) / 2)`. -/
theorem gHermiteHadamard_concave_ge (hg : StrictMono g ∨ StrictAnti g)
    (hsurj : Function.Surjective g) {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IsPseudoConcaveOn g f a b)
    (hfi : IntervalIntegrable (fun x ↦ g (f x)) volume a b) :
    gLe g (gSmul g (1 / 2) (gAdd g (f a) (f b)))
        (gSmul g (1 / (b - a)) (gIntegralOp g f a b)) ∧
      gLe g (gSmul g (1 / (b - a)) (gIntegralOp g f a b)) (f ((a + b) / 2)) := by
  obtain ⟨e1, e2, e3, e4⟩ :=
    gElFarissi_concave_ge hg hsurj hab hf hfi (lam := 0) le_rfl zero_le_one
  exact ⟨gLe_trans hg hsurj e1 e2, gLe_trans hg hsurj e3 e4⟩

private lemma gGeomLogArithMean_le_of_lt (hg : StrictMono g) (hsurj : Function.Surjective g)
    {u v : ℝ} (hu : gZero g < u) (hv : gZero g < v) (huv : u < v) :
    gLe g (gRpow g (gMul g u v) (1 / 2))
        (gSmul g (1 / (g (gLog g u) - g (gLog g v))) (gSub g u v)) ∧
      gLe g (gSmul g (1 / (g (gLog g u) - g (gLog g v))) (gSub g u v))
        (gSmul g (1 / 2) (gAdd g u v)) := by
  have hgu : 0 < g u := (gZero_lt_iff_pos hg hsurj u).mp hu
  have hgv : 0 < g v := (gZero_lt_iff_pos hg hsurj v).mp hv
  let a : ℝ := g (gLog g u)
  let b : ℝ := g (gLog g v)
  have ha_eq : a = Real.log (g u) := g_gLog hsurj u
  have hb_eq : b = Real.log (g v) := g_gLog hsurj v
  have hab : a < b := by rw [ha_eq, hb_eq]; exact Real.log_lt_log hgu (hg huv)
  let f : ℝ → ℝ := fun x ↦ gExp g (gInv g x)
  have hcomp : g ∘ f = Real.exp := by
    ext x; change g (gExp g (gInv g x)) = Real.exp x; rw [g_gExp hsurj, g_gInv hsurj]
  have hpcvx : IsPseudoConvexOn g f a b :=
    (isPseudoConvexOn_iff_convexOn_of_strictMono hg hsurj a b).mpr
      (hcomp ▸ convexOn_exp.subset (subset_univ _) (convex_Icc a b))
  have hfi : IntervalIntegrable (fun x ↦ g (f x)) volume a b := by
    change IntervalIntegrable (g ∘ f) volume a b
    rw [hcomp]
    exact Real.continuous_exp.intervalIntegrable a b
  obtain ⟨hh1, hh2⟩ := gHermiteHadamard_le (Or.inl hg) hsurj hab hpcvx hfi
  have hmid : f ((a + b) / 2) = gRpow g (gMul g u v) (1 / 2) := by
    apply hg.injective
    change (g ∘ f) ((a + b) / 2) = g (gRpow g (gMul g u v) (1 / 2))
    rw [hcomp, g_gRpow hsurj, g_gMul hsurj, ha_eq, hb_eq,
      Real.rpow_def_of_pos (mul_pos hgu hgv), Real.log_mul hgu.ne' hgv.ne']
    congr 1; ring
  have hint : gSmul g (1 / (b - a)) (gIntegralOp g f a b) =
      gSmul g (1 / (g (gLog g u) - g (gLog g v))) (gSub g u v) := by
    apply hg.injective
    rw [g_gSmul hsurj, g_gSmul hsurj, g_gSub hsurj, gIntegralOp_def, g_gInv hsurj]
    have hexp_int : (∫ x in a..b, g (f x)) = Real.exp b - Real.exp a := by
      change (∫ x in a..b, (g ∘ f) x) = Real.exp b - Real.exp a
      rw [hcomp, integral_exp]
    rw [hexp_int, ha_eq, hb_eq, Real.exp_log hgu, Real.exp_log hgv, ← ha_eq, ← hb_eq]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab.ne
    change 1 / (b - a) * (g v - g u) = 1 / (a - b) * (g u - g v)
    field_simp [hba, hab']; ring
  have havg : gSmul g (1 / 2) (gAdd g (f a) (f b)) = gSmul g (1 / 2) (gAdd g u v) := by
    apply hg.injective
    rw [g_gSmul hsurj, g_gSmul hsurj, g_gAdd hsurj, g_gAdd hsurj]
    change 1 / 2 * ((g ∘ f) a + (g ∘ f) b) = 1 / 2 * (g u + g v)
    rw [hcomp, ha_eq, hb_eq, Real.exp_log hgu, Real.exp_log hgv]
  rw [hmid, hint] at hh1
  rw [hint, havg] at hh2
  exact ⟨hh1, hh2⟩

/-- **$g$-Geometric–Logarithmic–Arithmetic Mean inequality**:
for strictly increasing surjective `g` and `0_g < u, v` with `u ≠ v`,
`(u ⊗ v)^(1/2) ≤_g (1 / (g(Ln u) - g(Ln v))) ⊙ (u ⊖ v) ≤_g (1/2) ⊙ (u ⊕ v)`. -/
theorem gGeomLogArithMean_le (hg : StrictMono g) (hsurj : Function.Surjective g)
    {u v : ℝ} (hu : gZero g < u) (hv : gZero g < v) (huv : u ≠ v) :
    gLe g (gRpow g (gMul g u v) (1 / 2))
        (gSmul g (1 / (g (gLog g u) - g (gLog g v))) (gSub g u v)) ∧
      gLe g (gSmul g (1 / (g (gLog g u) - g (gLog g v))) (gSub g u v))
        (gSmul g (1 / 2) (gAdd g u v)) := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact gGeomLogArithMean_le_of_lt hg hsurj hu hv hlt
  · obtain ⟨h1, h2⟩ := gGeomLogArithMean_le_of_lt hg hsurj hv hu hgt
    have hmul_sym : gRpow g (gMul g v u) (1 / 2) = gRpow g (gMul g u v) (1 / 2) := by
      rw [gMul_comm]
    have hadd_sym : gSmul g (1 / 2) (gAdd g v u) = gSmul g (1 / 2) (gAdd g u v) := by
      rw [gAdd_comm]
    have hmid_sym : gSmul g (1 / (g (gLog g v) - g (gLog g u))) (gSub g v u) =
        gSmul g (1 / (g (gLog g u) - g (gLog g v))) (gSub g u v) := by
      apply hg.injective
      rw [g_gSmul hsurj, g_gSmul hsurj, g_gSub hsurj, g_gSub hsurj]
      have hgu : 0 < g u := (gZero_lt_iff_pos hg hsurj u).mp hu
      have hgv : 0 < g v := (gZero_lt_iff_pos hg hsurj v).mp hv
      have hlog_ne : g (gLog g u) - g (gLog g v) ≠ 0 := by
        rw [g_gLog hsurj, g_gLog hsurj]
        exact sub_ne_zero.mpr (ne_of_gt (Real.log_lt_log hgv (hg hgt)))
      have hlog_ne' : g (gLog g v) - g (gLog g u) ≠ 0 := by
        intro h; apply hlog_ne; linarith
      field_simp [hlog_ne, hlog_ne']; ring
    rw [hmul_sym, hmid_sym] at h1
    rw [hmid_sym, hadd_sym] at h2
    exact ⟨h1, h2⟩

end HermiteHadamard

/-! ### 4. Section 4 Counterexample & Nonlinear Generator Witness -/

section CounterexampleAndWitness

/-- Counterexample showing that the literal expression `(1 + λ * b + (1 - λ) * a) / 2` in place
of `((1 + λ) * b + (1 - λ) * a) / 2` violates the first inequality `f ((a + b) / 2) ≤_g ℓ(λ)`:
for `g = id`, `[a, b] = [1, 3]`, `f(x) = x ^ 2`, and `λ = 1 / 2`, we have `f ((1 + 3) / 2) = 4`
whereas `(1/2)(3/2)^2 + (1/2)(3/2)^2 = 9 / 4 < 4`. -/
theorem elFarissi_source_typo_counterexample :
    let g : ℝ → ℝ := fun x ↦ x
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let a : ℝ := 1
    let b : ℝ := 3
    let lam : ℝ := 1 / 2
    let ellPrinted : ℝ := gAdd g (gSmul g lam (f ((lam * b + (2 - lam) * a) / 2)))
      (gSmul g (1 - lam) (f ((1 + lam * b + (1 - lam) * a) / 2)))
    StrictMono g ∧ Function.Surjective g ∧ a < b ∧
      IsPseudoConvexOn g f a b ∧ 0 ≤ lam ∧ lam ≤ 1 ∧
      ellPrinted < f ((a + b) / 2) := by
  intro g f a b lam ellPrinted
  have hmono : StrictMono g := fun _ _ hxy ↦ hxy
  have hsurj : Function.Surjective g := fun y ↦ ⟨y, rfl⟩
  have hinv : gInv g = fun y ↦ y := by ext y; exact g_gInv hsurj y
  have hcvx : ConvexOn ℝ (Icc a b) (g ∘ f) := by
    have hpow : ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ 2) := convexOn_pow 2
    exact hpow.subset (fun x hx ↦ show (0 : ℝ) ≤ x by linarith [hx.1]) (convex_Icc a b)
  have hpcvx : IsPseudoConvexOn g f a b :=
    (isPseudoConvexOn_iff_convexOn_of_strictMono hmono hsurj a b).mpr hcvx
  refine ⟨hmono, hsurj, by norm_num [a, b], hpcvx, by norm_num [lam], by norm_num [lam], ?_⟩
  simp only [ellPrinted, gAdd_def, gSmul_def, hinv, g, f, a, b, lam]
  norm_num

/-- Non-degenerate intended-domain satisfiability witness for `gHermiteHadamard_le`,
`gGeomLogArithMean_le`, and `gElFarissi_le` on the nonlinear smooth increasing generator
`cubicLinearGen(x) = x ^ 3 + x` with `f(x) = gExp g (gInv g x)` on `[0, 1]` and `λ = 1 / 3`. -/
theorem cubicLinearGen_hermiteHadamard_witness :
    let g := cubicLinearGen
    let f : ℝ → ℝ := fun x ↦ gExp g (gInv g x)
    gLe g (f ((0 + 1) / 2)) (gElFarissiLower g f 0 1 (1 / 3)) ∧
      gLe g (gElFarissiLower g f 0 1 (1 / 3)) (gSmul g (1 / (1 - 0)) (gIntegralOp g f 0 1)) ∧
      gLe g (gSmul g (1 / (1 - 0)) (gIntegralOp g f 0 1)) (gElFarissiUpper g f 0 1 (1 / 3)) ∧
      gLe g (gElFarissiUpper g f 0 1 (1 / 3)) (gSmul g (1 / 2) (gAdd g (f 0) (f 1))) ∧
      gLe g (f ((0 + 1) / 2)) (gSmul g (1 / (1 - 0)) (gIntegralOp g f 0 1)) ∧
      gLe g (gSmul g (1 / (1 - 0)) (gIntegralOp g f 0 1)) (gSmul g (1 / 2) (gAdd g (f 0) (f 1))) ∧
      gLe g (gRpow g (gMul g 1 2) (1 / 2))
        (gSmul g (1 / (g (gLog g 1) - g (gLog g 2))) (gSub g 1 2)) ∧
      gLe g (gSmul g (1 / (g (gLog g 1) - g (gLog g 2))) (gSub g 1 2))
        (gSmul g (1 / 2) (gAdd g 1 2)) := by
  intro g f
  obtain ⟨hm, hs, _, _⟩ := cubicLinearGen_props
  have hcomp : g ∘ f = Real.exp := by
    ext x
    change cubicLinearGen (gExp cubicLinearGen (gInv cubicLinearGen x)) = Real.exp x
    rw [g_gExp hs, g_gInv hs]
  have hcvx : ConvexOn ℝ (Icc 0 1) (g ∘ f) := by
    rw [hcomp]
    exact convexOn_exp.subset (subset_univ _) (convex_Icc 0 1)
  have hpcvx : IsPseudoConvexOn g f 0 1 :=
    (isPseudoConvexOn_iff_convexOn_of_strictMono hm hs 0 1).mpr hcvx
  have hfi : IntervalIntegrable (fun x ↦ g (f x)) volume 0 1 := by
    change IntervalIntegrable (g ∘ f) volume 0 1
    rw [hcomp]
    exact Real.continuous_exp.intervalIntegrable 0 1
  have h1 : gZero g < 1 := by
    rw [gZero_lt_iff_pos hm hs]
    show 0 < cubicLinearGen 1
    rw [cubicLinearGen_def]
    norm_num
  have h2 : gZero g < 2 := by
    rw [gZero_lt_iff_pos hm hs]
    show 0 < cubicLinearGen 2
    rw [cubicLinearGen_def]
    norm_num
  obtain ⟨e1, e2, e3, e4⟩ := gElFarissi_le (Or.inl hm) hs (by norm_num : (0 : ℝ) < 1)
    hpcvx hfi (lam := 1 / 3) (by norm_num) (by norm_num)
  obtain ⟨hh1, hh2⟩ := gHermiteHadamard_le (Or.inl hm) hs (by norm_num : (0 : ℝ) < 1) hpcvx hfi
  obtain ⟨m1, m2⟩ := gGeomLogArithMean_le hm hs h1 h2 (by norm_num)
  exact ⟨e1, e2, e3, e4, hh1, hh2, m1, m2⟩

end CounterexampleAndWitness

end Papers.arxiv_2006_06927
