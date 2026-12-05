module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Gao, Lacra Pavel, "Continuous-Time
   Convergence Rates in Potential and Monotone Games", arXiv:2011.10682v3,
   https://arxiv.org/abs/2011.10682, DOI: https://doi.org/10.1137/20m1381873. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2011_10682.RelativeMonotoneGame

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Mirror Regularizers, Scaled Conjugates, Mirror Maps, and Smoothness

This module formalizes primal mirror regularizers, scaled convex conjugates, mirror maps, and
first-order conjugate calculus on real inner product and Hilbert spaces from Gao and Pavel
(`arXiv:2011.10682v3`); dual-primal Bregman identities and steepness boundary geometry are in
`Papers.arxiv_2011_10682.MirrorBregmanAndSteepness`, and canonical examples are in
`Papers.arxiv_2011_10682.MirrorRegularizerExamples`:

1. Primal regularizer predicate `IsMirrorRegularizerOn` on nonempty compact convex sets, with
   positive scaling and nontrivial separation witnesses.
2. Scaled conjugate `mirrorConj` and mirror map `mirrorMap`, sharp strong-convexity variational
   inequalities without differentiability assumptions, unique attainment, global convexity and
   `C^1` smoothness of `mirrorConj` with `gradient (mirrorConj Ω ε ϑ) = mirrorMap Ω ε ϑ`, and
   `(ε * ρ)⁻¹`-cocoercivity and Lipschitz continuity of `mirrorMap`.
3. First-order KKT characterization (`mirrorMap_eq_iff_kkt`) and gradient inversion
   (`mirrorMap_smul_gradient`).

## Main declarations

- `Papers.arxiv_2011_10682.IsMirrorRegularizerOn`, `IsMirrorRegularizerOn.const_mul`,
  `IsMirrorRegularizerOn.smul`, `Papers.arxiv_2011_10682.exists_nontrivial_isMirrorRegularizerOn`,
  `Papers.arxiv_2011_10682.exists_nontrivial_not_isMirrorRegularizerOn`: primal mirror
  regularizers and nontrivial witnesses.
- `Papers.arxiv_2011_10682.mirrorConj`, `Papers.arxiv_2011_10682.mirrorMap`,
  `Papers.arxiv_2011_10682.existsUnique_isMaxOn_mirrorObjective`,
  `Papers.arxiv_2011_10682.inner_sub_mirrorMap_le`,
  `Papers.arxiv_2011_10682.convexOn_mirrorConj`,
  `Papers.arxiv_2011_10682.cocoercive_mirrorMap`,
  `Papers.arxiv_2011_10682.lipschitzWith_mirrorMap`: scaled conjugate, mirror map, convexity,
  and cocoercive/Lipschitz regularity.
- `Papers.arxiv_2011_10682.hasGradientAt_mirrorConj`,
  `Papers.arxiv_2011_10682.gradient_mirrorConj`,
  `Papers.arxiv_2011_10682.contDiff_mirrorConj`,
  `Papers.arxiv_2011_10682.mirrorMap_eq_iff_kkt`,
  `Papers.arxiv_2011_10682.mirrorMap_smul_gradient`: `C^1` smoothness of `mirrorConj`, KKT
  characterization, and gradient inversion.

## Source correspondence

Anchored to `Continuous_Time_Rates_In_Potential_Monotone_Game.tex`:

- Section 3, Equation (3.2), and Assumption 3: `IsMirrorRegularizerOn`, `mirrorConj`,
  `mirrorMap`,
  `exists_nontrivial_isMirrorRegularizerOn`, `exists_nontrivial_not_isMirrorRegularizerOn`.
- Section 8 (Appendix), Lemma 8.1 (parts `(i)`–`(iii)`):
  `convexOn_mirrorConj`, `hasGradientAt_mirrorConj`, `gradient_mirrorConj`, `contDiff_mirrorConj`,
  `cocoercive_mirrorMap`, `norm_mirrorMap_sub_le`, `lipschitzWith_mirrorMap`,
  `continuous_mirrorMap`, `mirrorMap_eq_iff_kkt`.

## Formalization notes

None (see `Papers.arxiv_2011_10682.MirrorBregmanAndSteepness` for Note 1).
-/

@[expose] public section

namespace Papers.arxiv_2011_10682

open Filter Set
open scoped Topology NNReal

/-! ### Section 1: Primal Mirror Regularizers -/

section PrimalRegularizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Primal mirror regularizer predicate on `Ω : Set E` with strong convexity modulus `ρ : ℝ`:
`Ω` is nonempty, compact, and convex, `0 < ρ`, and `ϑ` is lower semicontinuous and `ρ`-strongly
convex on `Ω`. -/
def IsMirrorRegularizerOn (Ω : Set E) (ρ : ℝ) (ϑ : E → ℝ) : Prop :=
  Ω.Nonempty ∧ IsCompact Ω ∧ Convex ℝ Ω ∧ 0 < ρ ∧
    LowerSemicontinuousOn ϑ Ω ∧ StrongConvexOn Ω ρ ϑ

/-- Definitional equality for `Papers.arxiv_2011_10682.IsMirrorRegularizerOn`. -/
theorem isMirrorRegularizerOn_def (Ω : Set E) (ρ : ℝ) (ϑ : E → ℝ) :
    IsMirrorRegularizerOn Ω ρ ϑ =
      (Ω.Nonempty ∧ IsCompact Ω ∧ Convex ℝ Ω ∧ 0 < ρ ∧
        LowerSemicontinuousOn ϑ Ω ∧ StrongConvexOn Ω ρ ϑ) := rfl

@[simp, grind =]
theorem isMirrorRegularizerOn_iff {Ω : Set E} {ρ : ℝ} {ϑ : E → ℝ} :
    IsMirrorRegularizerOn Ω ρ ϑ ↔
      Ω.Nonempty ∧ IsCompact Ω ∧ Convex ℝ Ω ∧ 0 < ρ ∧
        LowerSemicontinuousOn ϑ Ω ∧ StrongConvexOn Ω ρ ϑ := Iff.rfl

namespace IsMirrorRegularizerOn

/-- Nonemptiness of the domain `Ω` of a mirror regularizer. -/
theorem nonempty {Ω : Set E} {ρ : ℝ} {ϑ : E → ℝ} (h : IsMirrorRegularizerOn Ω ρ ϑ) :
    Ω.Nonempty := h.1

/-- Compactness of the domain `Ω` of a mirror regularizer. -/
theorem isCompact {Ω : Set E} {ρ : ℝ} {ϑ : E → ℝ} (h : IsMirrorRegularizerOn Ω ρ ϑ) :
    IsCompact Ω := h.2.1

/-- Closedness of the domain `Ω` of a mirror regularizer. -/
theorem isClosed {Ω : Set E} {ρ : ℝ} {ϑ : E → ℝ} (h : IsMirrorRegularizerOn Ω ρ ϑ) :
    IsClosed Ω := h.isCompact.isClosed

/-- Convexity of the domain `Ω` of a mirror regularizer. -/
theorem convex {Ω : Set E} {ρ : ℝ} {ϑ : E → ℝ} (h : IsMirrorRegularizerOn Ω ρ ϑ) :
    Convex ℝ Ω := h.2.2.1

/-- Strict positivity `0 < ρ` of the strong convexity modulus. -/
theorem rho_pos {Ω : Set E} {ρ : ℝ} {ϑ : E → ℝ} (h : IsMirrorRegularizerOn Ω ρ ϑ) :
    0 < ρ := h.2.2.2.1

/-- Lower semicontinuity of `ϑ` on `Ω`. -/
theorem lowerSemicontinuousOn {Ω : Set E} {ρ : ℝ} {ϑ : E → ℝ} (h : IsMirrorRegularizerOn Ω ρ ϑ) :
    LowerSemicontinuousOn ϑ Ω := h.2.2.2.2.1

/-- `ρ`-strong convexity of `ϑ` on `Ω`. -/
theorem strongConvexOn {Ω : Set E} {ρ : ℝ} {ϑ : E → ℝ} (h : IsMirrorRegularizerOn Ω ρ ϑ) :
    StrongConvexOn Ω ρ ϑ := h.2.2.2.2.2

/-- Strict convexity of `ϑ` on `Ω`. -/
theorem strictConvexOn {Ω : Set E} {ρ : ℝ} {ϑ : E → ℝ} (h : IsMirrorRegularizerOn Ω ρ ϑ) :
    StrictConvexOn ℝ Ω ϑ := h.strongConvexOn.strictConvexOn h.rho_pos

/-- Convexity of `ϑ` on `Ω`. -/
theorem convexOn {Ω : Set E} {ρ : ℝ} {ϑ : E → ℝ} (h : IsMirrorRegularizerOn Ω ρ ϑ) :
    ConvexOn ℝ Ω ϑ := h.strictConvexOn.convexOn

/-- Constructor for `IsMirrorRegularizerOn` when `ϑ` is continuous on `Ω`. -/
theorem of_continuousOn {Ω : Set E} {ρ : ℝ} {ϑ : E → ℝ} (hne : Ω.Nonempty) (hcomp : IsCompact Ω)
    (hconv : Convex ℝ Ω) (hρ : 0 < ρ) (hcont : ContinuousOn ϑ Ω) (hstrong : StrongConvexOn Ω ρ ϑ) :
    IsMirrorRegularizerOn Ω ρ ϑ :=
  ⟨hne, hcomp, hconv, hρ, hcont.lowerSemicontinuousOn, hstrong⟩

/-- Positive scalar multiplication preserves `IsMirrorRegularizerOn`, scaling the modulus to
`ε * ρ`. -/
theorem const_mul {Ω : Set E} {ρ : ℝ} {ϑ : E → ℝ} (h : IsMirrorRegularizerOn Ω ρ ϑ) {ε : ℝ}
    (hε : 0 < ε) : IsMirrorRegularizerOn Ω (ε * ρ) (fun x ↦ ε * ϑ x) := by
  refine ⟨h.nonempty, h.isCompact, h.convex, mul_pos hε h.rho_pos, ?_, ?_⟩
  · intro x hx b hb
    have hb' : ε⁻¹ * b < ϑ x := by
      have hm := mul_lt_mul_of_pos_left hb (inv_pos.mpr hε)
      rwa [inv_mul_cancel_left₀ hε.ne'] at hm
    filter_upwards [h.lowerSemicontinuousOn x hx (ε⁻¹ * b) hb'] with y hy
    have hm := mul_lt_mul_of_pos_left hy hε
    rwa [mul_inv_cancel_left₀ hε.ne'] at hm
  · refine ⟨h.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hsc := mul_le_mul_of_nonneg_left (h.strongConvexOn.2 hx hy ha hb hab) hε.le
    simp only [smul_eq_mul] at hsc ⊢
    linarith

/-- Positive `•`-scaling preserves `IsMirrorRegularizerOn`, scaling the modulus to `ε * ρ`. -/
theorem smul {Ω : Set E} {ρ : ℝ} {ϑ : E → ℝ} (h : IsMirrorRegularizerOn Ω ρ ϑ) {ε : ℝ}
    (hε : 0 < ε) : IsMirrorRegularizerOn Ω (ε * ρ) (ε • ϑ) :=
  h.const_mul hε

end IsMirrorRegularizerOn

private lemma half_norm_sq_convex_comb {x y : E} {a b : ℝ} (hab : a + b = 1) :
    (1 / 2 : ℝ) * ‖a • x + b • y‖ ^ 2 =
      a * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖y‖ ^ 2) -
        a * b * ((1 / 2 : ℝ) * ‖x - y‖ ^ 2) := by
  have h1 : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * (a * b) * inner ℝ x y + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have h2 : 2 * inner ℝ x y = ‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2 := by
    linarith [norm_sub_sq_real x y]
  have ha : a ^ 2 + a * b = a := by
    calc a ^ 2 + a * b = a * (a + b) := by ring
      _ = a := by rw [hab, mul_one]
  have hb : b ^ 2 + a * b = b := by
    calc b ^ 2 + a * b = b * (a + b) := by ring
      _ = b := by rw [hab, mul_one]
  calc (1 / 2 : ℝ) * ‖a • x + b • y‖ ^ 2
      = (1 / 2 : ℝ) * (a ^ 2 * ‖x‖ ^ 2 + a * b * (2 * inner ℝ x y) + b ^ 2 * ‖y‖ ^ 2) := by
        rw [h1]; ring
    _ = (a ^ 2 + a * b) * ((1 / 2 : ℝ) * ‖x‖ ^ 2) +
          (b ^ 2 + a * b) * ((1 / 2 : ℝ) * ‖y‖ ^ 2) -
          a * b * ((1 / 2 : ℝ) * ‖x - y‖ ^ 2) := by rw [h2]; ring
    _ = a * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖y‖ ^ 2) -
          a * b * ((1 / 2 : ℝ) * ‖x - y‖ ^ 2) := by rw [ha, hb]

/-- The half-squared norm `x ↦ (1 / 2) * ‖x‖ ^ 2` is `1`-strongly convex on any convex set `Ω`. -/
theorem strongConvexOn_half_norm_sq {Ω : Set E} (hΩ : Convex ℝ Ω) :
    StrongConvexOn Ω 1 (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
  ⟨hΩ, fun x _ y _ a b _ _ hab ↦ by
    simp only [smul_eq_mul, one_div]
    linarith [half_norm_sq_convex_comb (x := x) (y := y) hab]⟩

/-- Every closed segment in a real normed vector space is compact. -/
theorem isCompact_segment {x y : E} : IsCompact (segment ℝ x y) := by
  have hfin : ({x, y} : Set E).Finite := by simp
  simpa only [convexHull_pair] using hfin.isCompact_convexHull ℝ

/-- Nontrivial positive witness for `IsMirrorRegularizerOn` on any nontrivial real inner product
space `E`, exhibiting a domain containing at least two distinct strategies. -/
theorem exists_nontrivial_isMirrorRegularizerOn [Nontrivial E] :
    ∃ (Ω : Set E) (ϑ : E → ℝ),
      (∃ x ∈ Ω, ∃ y ∈ Ω, x ≠ y) ∧ IsMirrorRegularizerOn Ω 1 ϑ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨segment ℝ (0 : E) v, fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2,
    ⟨0, left_mem_segment ℝ 0 v, v, right_mem_segment ℝ 0 v, hv.symm⟩,
    IsMirrorRegularizerOn.of_continuousOn ⟨0, left_mem_segment ℝ 0 v⟩
      isCompact_segment (convex_segment 0 v) one_pos
      (by fun_prop : Continuous fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2).continuousOn
      (strongConvexOn_half_norm_sq (convex_segment 0 v))⟩

/-- Nontrivial negative witness for `IsMirrorRegularizerOn` on any nontrivial real inner product
space `E`: on a non-singleton compact convex segment, the zero potential fails to be a mirror
regularizer for every modulus `ρ : ℝ`. -/
theorem exists_nontrivial_not_isMirrorRegularizerOn [Nontrivial E] :
    ∃ (Ω : Set E) (ϑ : E → ℝ),
      Ω.Nonempty ∧ IsCompact Ω ∧ Convex ℝ Ω ∧ ∀ ρ : ℝ, ¬ IsMirrorRegularizerOn Ω ρ ϑ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨segment ℝ (0 : E) v, 0, ⟨0, left_mem_segment ℝ 0 v⟩,
    isCompact_segment, convex_segment 0 v, fun ρ hreg ↦ ?_⟩
  have hsc := hreg.strongConvexOn.2 (left_mem_segment ℝ 0 v) (right_mem_segment ℝ 0 v)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Pi.zero_apply, smul_zero, add_zero, zero_sub, norm_neg] at hsc
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith [hreg.rho_pos]

end PrimalRegularizer

/-! ### Section 2: Scaled Conjugate `mirrorConj` and Mirror Map `mirrorMap` -/

section MirrorMapAndConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scaled Fenchel–Legendre conjugate `ψ_ε⋆(z) = sup_{y ∈ Ω} (⟪y, z⟫ - ε * ϑ(y))` over a constraint
set `Ω`. -/
noncomputable def mirrorConj (Ω : Set E) (ε : ℝ) (ϑ : E → ℝ) (z : E) : ℝ :=
  sSup ((fun y ↦ inner ℝ y z - ε * ϑ y) '' Ω)

/-- Definitional equality for `Papers.arxiv_2011_10682.mirrorConj`. -/
theorem mirrorConj_def (Ω : Set E) (ε : ℝ) (ϑ : E → ℝ) (z : E) :
    mirrorConj Ω ε ϑ z = sSup ((fun y ↦ inner ℝ y z - ε * ϑ y) '' Ω) := rfl

@[grind =]
theorem mirrorConj_apply (Ω : Set E) (ε : ℝ) (ϑ : E → ℝ) (z : E) :
    mirrorConj Ω ε ϑ z = sSup ((fun y ↦ inner ℝ y z - ε * ϑ y) '' Ω) := rfl

@[simp, grind =]
theorem mirrorConj_singleton (x : E) (ε : ℝ) (ϑ : E → ℝ) (z : E) :
    mirrorConj {x} ε ϑ z = inner ℝ x z - ε * ϑ x := by
  simp [mirrorConj_def]

/-- Mirror map `C_ε(z) = argmax_{y ∈ Ω} (⟪y, z⟫ - ε * ϑ(y))`, returning the maximizer in `Ω` when
one exists and `0` otherwise. -/
noncomputable def mirrorMap (Ω : Set E) (ε : ℝ) (ϑ : E → ℝ) (z : E) : E :=
  @dite E (∃ x ∈ Ω, IsMaxOn (fun y ↦ inner ℝ y z - ε * ϑ y) Ω x)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional equality for `Papers.arxiv_2011_10682.mirrorMap`. -/
theorem mirrorMap_def (Ω : Set E) (ε : ℝ) (ϑ : E → ℝ) (z : E) :
    mirrorMap Ω ε ϑ z =
      @dite E (∃ x ∈ Ω, IsMaxOn (fun y ↦ inner ℝ y z - ε * ϑ y) Ω x)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

@[simp, grind =]
theorem mirrorMap_empty (ε : ℝ) (ϑ : E → ℝ) (z : E) :
    mirrorMap (∅ : Set E) ε ϑ z = 0 := by
  simp [mirrorMap_def]

@[simp, grind =]
theorem mirrorMap_singleton (x : E) (ε : ℝ) (ϑ : E → ℝ) (z : E) :
    mirrorMap {x} ε ϑ z = x := by
  have hex : ∃ w ∈ ({x} : Set E), IsMaxOn (fun y ↦ inner ℝ y z - ε * ϑ y) {x} w :=
    ⟨x, mem_singleton x, fun y hy ↦ by rw [mem_singleton_iff.mp hy]; exact le_rfl⟩
  rw [mirrorMap_def, dite_eq_left hex]
  exact mem_singleton_iff.mp hex.choose_spec.1

/-- Sharp strong-convexity variational inequality at a maximizer of `y ↦ ⟪y, z⟫ - ε * ϑ y` on `Ω`
without differentiability assumptions on `ϑ`: for all `y ∈ Ω`,
`⟪y - x, z⟫ ≤ ε * (ϑ y - ϑ x) - (ε * ρ / 2) * ‖y - x‖ ^ 2`. -/
theorem inner_sub_le_of_isMaxOn_mirrorObjective {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hstrong : StrongConvexOn Ω ρ ϑ) (hε : 0 < ε) {z x : E} (hx : x ∈ Ω)
    (hmax : IsMaxOn (fun y ↦ inner ℝ y z - ε * ϑ y) Ω x) {y : E} (hy : y ∈ Ω) :
    inner ℝ (y - x) z ≤ ε * (ϑ y - ϑ x) - (ε * ρ / 2) * ‖y - x‖ ^ 2 := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      inner ℝ (y - x) z ≤ ε * (ϑ y - ϑ x) - (1 - t) * ((ε * ρ / 2) * ‖y - x‖ ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    set w : E := (1 - t) • x + t • y
    have hopt := hmax (hstrong.1 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t))
    have hwx : inner ℝ w z - inner ℝ x z = t * inner ℝ (y - x) z := by
      rw [← inner_sub_left, show w - x = t • (y - x) by dsimp only [w]; module,
        real_inner_smul_left]
    have hsc := hstrong.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev x y] at hsc
    have hmul := mul_le_mul_of_nonneg_left hsc hε.le
    change inner ℝ w z - ε * ϑ w ≤ inner ℝ x z - ε * ϑ x at hopt
    have hcomb : t * inner ℝ (y - x) z ≤
        t * (ε * (ϑ y - ϑ x) - (1 - t) * ((ε * ρ / 2) * ‖y - x‖ ^ 2)) := by
      linarith
    exact le_of_mul_le_mul_left hcomb ht.1
  have hlim : Tendsto
      (fun t : ℝ ↦ ε * (ϑ y - ϑ x) - (1 - t) * ((ε * ρ / 2) * ‖y - x‖ ^ 2))
      (𝓝[>] 0) (𝓝 (ε * (ϑ y - ϑ x) - (1 - 0) * ((ε * ρ / 2) * ‖y - x‖ ^ 2))) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      ε * (ϑ y - ϑ x) - (1 - t) * ((ε * ρ / 2) * ‖y - x‖ ^ 2)).continuousWithinAt
  simpa using ge_of_tendsto hlim hev

/-- Existence of a maximizer of the mirror objective `y ↦ ⟪y, z⟫ - ε * ϑ y` on `Ω`. -/
theorem exists_isMaxOn_mirrorObjective {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z : E) :
    ∃ x ∈ Ω, IsMaxOn (fun y ↦ inner ℝ y z - ε * ϑ y) Ω x := by
  have hlsc₁ : LowerSemicontinuousOn (fun y ↦ ε * ϑ y) Ω :=
    (hϑ.const_mul hε).lowerSemicontinuousOn
  have hcont₂ : Continuous (fun y : E ↦ -inner ℝ y z) := by
    have hlin : (fun y : E ↦ -inner ℝ y z) = fun y ↦ -((innerSL ℝ z) y) := by
      ext y; simp [real_inner_comm]
    rw [hlin]; exact (innerSL ℝ z).continuous.neg
  obtain ⟨x, hx, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hϑ.nonempty hϑ.isCompact
    (hlsc₁.add hcont₂.continuousOn.lowerSemicontinuousOn)
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  have hle := hmin hy
  change ε * ϑ x + -inner ℝ x z ≤ ε * ϑ y + -inner ℝ y z at hle
  change inner ℝ y z - ε * ϑ y ≤ inner ℝ x z - ε * ϑ x
  linarith

/-- Uniqueness of the maximizer of `y ↦ ⟪y, z⟫ - ε * ϑ y` on `Ω` under `0 < ρ` and `0 < ε`. -/
theorem eq_of_isMaxOn_mirrorObjective {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hstrong : StrongConvexOn Ω ρ ϑ) (hρ : 0 < ρ) (hε : 0 < ε) {z x₁ x₂ : E}
    (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω)
    (hmax₁ : IsMaxOn (fun y ↦ inner ℝ y z - ε * ϑ y) Ω x₁)
    (hmax₂ : IsMaxOn (fun y ↦ inner ℝ y z - ε * ϑ y) Ω x₂) :
    x₁ = x₂ := by
  have h₁ := inner_sub_le_of_isMaxOn_mirrorObjective hstrong hε hx₁ hmax₁ hx₂
  have h₂ := inner_sub_le_of_isMaxOn_mirrorObjective hstrong hε hx₂ hmax₂ hx₁
  rw [norm_sub_rev x₁ x₂, show x₁ - x₂ = -(x₂ - x₁) by abel, inner_neg_left] at h₂
  have h0 : ‖x₂ - x₁‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) (mul_pos hε hρ)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))).symm

/-- Unique attainment of the mirror objective `y ↦ ⟪y, z⟫ - ε * ϑ y` on `Ω`. -/
theorem existsUnique_isMaxOn_mirrorObjective {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z : E) :
    ∃! x, x ∈ Ω ∧ IsMaxOn (fun y ↦ inner ℝ y z - ε * ϑ y) Ω x := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_mirrorObjective hϑ hε z
  exact ⟨x, ⟨hx, hmax⟩, fun y ⟨hy, hmaxy⟩ ↦
    eq_of_isMaxOn_mirrorObjective hϑ.strongConvexOn hϑ.rho_pos hε hy hx hmaxy hmax⟩

/-- For a mirror regularizer `ϑ` on `Ω` and `0 < ε`, `mirrorMap Ω ε ϑ z ∈ Ω`. -/
theorem mirrorMap_mem {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z : E) :
    mirrorMap Ω ε ϑ z ∈ Ω := by
  have hex := exists_isMaxOn_mirrorObjective hϑ hε z
  rw [mirrorMap_def, dite_eq_left hex]
  exact hex.choose_spec.1

/-- `mirrorMap Ω ε ϑ z` maximizes `y ↦ ⟪y, z⟫ - ε * ϑ y` over `Ω`. -/
theorem isMaxOn_mirrorMap {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z : E) :
    IsMaxOn (fun y ↦ inner ℝ y z - ε * ϑ y) Ω (mirrorMap Ω ε ϑ z) := by
  have hex := exists_isMaxOn_mirrorObjective hϑ hε z
  rw [mirrorMap_def, dite_eq_left hex]
  exact hex.choose_spec.2

/-- Optimality characterization of `mirrorMap`: `mirrorMap Ω ε ϑ z = x` if and only if `x ∈ Ω` and
`x` maximizes `y ↦ ⟪y, z⟫ - ε * ϑ y` on `Ω`. -/
theorem mirrorMap_eq_iff {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) {z x : E} :
    mirrorMap Ω ε ϑ z = x ↔ x ∈ Ω ∧ IsMaxOn (fun y ↦ inner ℝ y z - ε * ϑ y) Ω x :=
  ⟨by rintro rfl; exact ⟨mirrorMap_mem hϑ hε z, isMaxOn_mirrorMap hϑ hε z⟩,
    fun ⟨hx, hmax⟩ ↦ eq_of_isMaxOn_mirrorObjective hϑ.strongConvexOn hϑ.rho_pos hε
      (mirrorMap_mem hϑ hε z) hx (isMaxOn_mirrorMap hϑ hε z) hmax⟩

/-- Attainment formula for the scaled conjugate:
`mirrorConj Ω ε ϑ z = ⟪mirrorMap Ω ε ϑ z, z⟫ - ε * ϑ (mirrorMap Ω ε ϑ z)`. -/
theorem mirrorConj_eq {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z : E) :
    mirrorConj Ω ε ϑ z = inner ℝ (mirrorMap Ω ε ϑ z) z - ε * ϑ (mirrorMap Ω ε ϑ z) := by
  rw [mirrorConj_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    (hϑ.nonempty.image _) ?_ fun w hw ↦ ⟨_, mem_image_of_mem _ (mirrorMap_mem hϑ hε z), hw⟩
  rintro _ ⟨y, hy, rfl⟩
  exact isMaxOn_mirrorMap hϑ hε z hy

/-- Fenchel–Young upper bound: for every `y ∈ Ω`, `⟪y, z⟫ - ε * ϑ y ≤ mirrorConj Ω ε ϑ z`. -/
theorem le_mirrorConj {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z : E) {y : E} (hy : y ∈ Ω) :
    inner ℝ y z - ε * ϑ y ≤ mirrorConj Ω ε ϑ z := by
  rw [mirrorConj_eq hϑ hε z]
  exact isMaxOn_mirrorMap hϑ hε z hy

/-- Sharp strong-convexity variational inequality for `mirrorMap Ω ε ϑ z`: for all `y ∈ Ω`,
`⟪y - mirrorMap Ω ε ϑ z, z⟫ ≤ ε * (ϑ y - ϑ (mirrorMap Ω ε ϑ z)) -
  (ε * ρ / 2) * ‖y - mirrorMap Ω ε ϑ z‖ ^ 2`. -/
theorem inner_sub_mirrorMap_le {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z : E) {y : E} (hy : y ∈ Ω) :
    inner ℝ (y - mirrorMap Ω ε ϑ z) z ≤
      ε * (ϑ y - ϑ (mirrorMap Ω ε ϑ z)) - (ε * ρ / 2) * ‖y - mirrorMap Ω ε ϑ z‖ ^ 2 :=
  inner_sub_le_of_isMaxOn_mirrorObjective hϑ.strongConvexOn hε
    (mirrorMap_mem hϑ hε z) (isMaxOn_mirrorMap hϑ hε z) hy

/-- Global convexity of the scaled conjugate `mirrorConj Ω ε ϑ` on `Set.univ`. -/
theorem convexOn_mirrorConj {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) :
    ConvexOn ℝ Set.univ (mirrorConj Ω ε ϑ) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  set x := mirrorMap Ω ε ϑ (a • z₁ + b • z₂)
  have hx : x ∈ Ω := mirrorMap_mem hϑ hε (a • z₁ + b • z₂)
  have h₁ := mul_le_mul_of_nonneg_left (le_mirrorConj hϑ hε z₁ hx) ha
  have h₂ := mul_le_mul_of_nonneg_left (le_mirrorConj hϑ hε z₂ hx) hb
  rw [mirrorConj_eq hϑ hε (a • z₁ + b • z₂), inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  have hcomb : inner ℝ x z₁ * a + inner ℝ x z₂ * b - (a + b) * (ε * ϑ x) ≤
      a * mirrorConj Ω ε ϑ z₁ + b * mirrorConj Ω ε ϑ z₂ := by linarith
  rw [hab, one_mul] at hcomb
  simp only [smul_eq_mul]
  linarith

/-- `(ε * ρ)`-cocoercivity of `mirrorMap Ω ε ϑ` on `E`:
`(ε * ρ) * ‖mirrorMap Ω ε ϑ z₁ - mirrorMap Ω ε ϑ z₂‖ ^ 2 ≤
  ⟪mirrorMap Ω ε ϑ z₁ - mirrorMap Ω ε ϑ z₂, z₁ - z₂⟫`. -/
theorem cocoercive_mirrorMap {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z₁ z₂ : E) :
    (ε * ρ) * ‖mirrorMap Ω ε ϑ z₁ - mirrorMap Ω ε ϑ z₂‖ ^ 2 ≤
      inner ℝ (mirrorMap Ω ε ϑ z₁ - mirrorMap Ω ε ϑ z₂) (z₁ - z₂) := by
  set x₁ := mirrorMap Ω ε ϑ z₁
  set x₂ := mirrorMap Ω ε ϑ z₂
  have h₁ := inner_sub_mirrorMap_le hϑ hε z₁ (mirrorMap_mem hϑ hε z₂)
  have h₂ := inner_sub_mirrorMap_le hϑ hε z₂ (mirrorMap_mem hϑ hε z₁)
  rw [norm_sub_rev x₂ x₁] at h₁
  have hpair : inner ℝ (x₁ - x₂) (z₁ - z₂) = -(inner ℝ (x₂ - x₁) z₁ + inner ℝ (x₁ - x₂) z₂) := by
    rw [inner_sub_right, show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_left]
    ring
  linarith

/-- Norm Lipschitz bound for `mirrorMap Ω ε ϑ`:
`‖mirrorMap Ω ε ϑ z₁ - mirrorMap Ω ε ϑ z₂‖ ≤ (ε * ρ)⁻¹ * ‖z₁ - z₂‖`. -/
theorem norm_mirrorMap_sub_le {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z₁ z₂ : E) :
    ‖mirrorMap Ω ε ϑ z₁ - mirrorMap Ω ε ϑ z₂‖ ≤ (ε * ρ)⁻¹ * ‖z₁ - z₂‖ := by
  set d := mirrorMap Ω ε ϑ z₁ - mirrorMap Ω ε ϑ z₂
  have hεp : 0 < ε * ρ := mul_pos hε hϑ.rho_pos
  rcases eq_or_lt_of_le (norm_nonneg d) with h0 | hpos
  · rw [← h0]; positivity
  · have hco := (cocoercive_mirrorMap hϑ hε z₁ z₂).trans (real_inner_le_norm d (z₁ - z₂))
    have hmul : (ε * ρ) * ‖d‖ ≤ ‖z₁ - z₂‖ :=
      le_of_mul_le_mul_left (by simpa [sq, mul_assoc, mul_left_comm] using hco) hpos
    exact (le_inv_mul_iff₀ hεp).mpr hmul

/-- `(ε * ρ)⁻¹`-Lipschitz continuity of `mirrorMap Ω ε ϑ` on `E`. -/
theorem lipschitzWith_mirrorMap {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal (ε * ρ)⁻¹) (mirrorMap Ω ε ϑ) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr (mul_pos hε hϑ.rho_pos).le)]
  exact norm_mirrorMap_sub_le hϑ hε z₁ z₂

/-- Global continuity of `mirrorMap Ω ε ϑ` on `E`. -/
theorem continuous_mirrorMap {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) :
    Continuous (mirrorMap Ω ε ϑ) :=
  (lipschitzWith_mirrorMap hϑ hε).continuous

/-- Two-sided quadratic Taylor sandwich for `mirrorConj Ω ε ϑ`: for all `z, w : E`,
`0 ≤ mirrorConj Ω ε ϑ (z + w) - mirrorConj Ω ε ϑ z - ⟪mirrorMap Ω ε ϑ z, w⟫ ≤
  (ε * ρ)⁻¹ * ‖w‖ ^ 2`. -/
theorem mirrorConj_sub_linear_bounds {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z w : E) :
    0 ≤ mirrorConj Ω ε ϑ (z + w) - mirrorConj Ω ε ϑ z - inner ℝ (mirrorMap Ω ε ϑ z) w ∧
      mirrorConj Ω ε ϑ (z + w) - mirrorConj Ω ε ϑ z - inner ℝ (mirrorMap Ω ε ϑ z) w ≤
        (ε * ρ)⁻¹ * ‖w‖ ^ 2 := by
  set x := mirrorMap Ω ε ϑ z
  set x' := mirrorMap Ω ε ϑ (z + w)
  constructor
  · have hlow := le_mirrorConj hϑ hε (z + w) (mirrorMap_mem hϑ hε z)
    have hcur := mirrorConj_eq hϑ hε z
    rw [inner_add_right] at hlow
    linarith
  · have hopt := isMaxOn_mirrorMap hϑ hε z (mirrorMap_mem hϑ hε (z + w))
    change inner ℝ x' z - ε * ϑ x' ≤ inner ℝ x z - ε * ϑ x at hopt
    have hdiff : mirrorConj Ω ε ϑ (z + w) - mirrorConj Ω ε ϑ z - inner ℝ x w ≤
        inner ℝ (x' - x) w := by
      rw [mirrorConj_eq hϑ hε (z + w), mirrorConj_eq hϑ hε z, inner_add_right, inner_sub_left]
      linarith
    calc mirrorConj Ω ε ϑ (z + w) - mirrorConj Ω ε ϑ z - inner ℝ x w
        ≤ inner ℝ (x' - x) w := hdiff
      _ ≤ ‖x' - x‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ ((ε * ρ)⁻¹ * ‖(z + w) - z‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (norm_mirrorMap_sub_le hϑ hε (z + w) z) (norm_nonneg w)
      _ = (ε * ρ)⁻¹ * ‖w‖ ^ 2 := by rw [add_sub_cancel_left]; ring

end MirrorMapAndConjugate

section MirrorConjCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Fréchet derivative of `mirrorConj Ω ε ϑ` at `z`: its derivative is Riesz-represented by
`mirrorMap Ω ε ϑ z`. -/
theorem hasFDerivAt_mirrorConj {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z : E) :
    HasFDerivAt (mirrorConj Ω ε ϑ) (InnerProductSpace.toDual ℝ E (mirrorMap Ω ε ϑ z)) z := by
  have hbigO : (fun z' ↦ mirrorConj Ω ε ϑ z' - mirrorConj Ω ε ϑ z -
      InnerProductSpace.toDual ℝ E (mirrorMap Ω ε ϑ z) (z' - z)) =O[𝓝 z]
        fun z' ↦ ‖z' - z‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (ε * ρ)⁻¹ (Eventually.of_forall fun z' ↦ ?_)
    have hb := mirrorConj_sub_linear_bounds hϑ hε z (z' - z)
    rw [add_sub_cancel z z'] at hb
    rw [InnerProductSpace.toDual_apply_apply, Real.norm_of_nonneg hb.1,
      Real.norm_of_nonneg (sq_nonneg _)]
    exact hb.2
  exact HasFDerivAt.of_isLittleO
    (hbigO.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub z (by norm_num)))

/-- Riesz gradient derivative of `mirrorConj Ω ε ϑ`:
`HasGradientAt (mirrorConj Ω ε ϑ) (mirrorMap Ω ε ϑ z) z`. -/
theorem hasGradientAt_mirrorConj {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z : E) :
    HasGradientAt (mirrorConj Ω ε ϑ) (mirrorMap Ω ε ϑ z) z :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_mirrorConj hϑ hε z)

/-- Gradient identity `gradient (mirrorConj Ω ε ϑ) z = mirrorMap Ω ε ϑ z`. -/
theorem gradient_mirrorConj {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z : E) :
    gradient (mirrorConj Ω ε ϑ) z = mirrorMap Ω ε ϑ z :=
  (hasGradientAt_mirrorConj hϑ hε z).gradient

/-- Global Fréchet differentiability of `mirrorConj Ω ε ϑ` on `E`. -/
theorem differentiable_mirrorConj {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) :
    Differentiable ℝ (mirrorConj Ω ε ϑ) :=
  fun z ↦ (hasFDerivAt_mirrorConj hϑ hε z).differentiableAt

/-- Continuous differentiability (`C^1`) of `mirrorConj Ω ε ϑ` on `E`. -/
theorem contDiff_mirrorConj {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) :
    ContDiff ℝ 1 (mirrorConj Ω ε ϑ) :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun z ↦ InnerProductSpace.toDual ℝ E (mirrorMap Ω ε ϑ z),
      (InnerProductSpace.toDual ℝ E).continuous.comp (continuous_mirrorMap hϑ hε),
      hasFDerivAt_mirrorConj hϑ hε⟩

/-- First-order KKT characterization of `mirrorMap` at points `x ∈ Ω` where `ϑ` is Fréchet
differentiable: `mirrorMap Ω ε ϑ z = x` if and only if
`∀ y ∈ Ω, ⟪z - ε • gradient ϑ x, y - x⟫ ≤ 0`. -/
theorem mirrorMap_eq_iff_kkt {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) {z x : E}
    (hx : x ∈ Ω) (hdiff : DifferentiableAt ℝ ϑ x) :
    mirrorMap Ω ε ϑ z = x ↔ ∀ y ∈ Ω, inner ℝ (z - ε • gradient ϑ x) (y - x) ≤ 0 := by
  rw [mirrorMap_eq_iff hϑ hε]
  refine ⟨fun ⟨_, hmax⟩ y hy ↦ ?_, fun hkkt ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
  · let φ : ℝ → ℝ := fun t ↦ (inner ℝ (x + t • (y - x)) z - ε * ϑ (x + t • (y - x)))
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hlin : HasFDerivAt (fun w : E ↦ inner ℝ w z) (InnerProductSpace.toDual ℝ E z) x := by
      have heq : (fun w : E ↦ inner ℝ w z) = InnerProductSpace.toDual ℝ E z := by
        ext w; simp [real_inner_comm]
      rw [heq]; exact (InnerProductSpace.toDual ℝ E z).hasFDerivAt
    have hobj : HasFDerivAt (fun w : E ↦ inner ℝ w z - ε * ϑ w)
        (InnerProductSpace.toDual ℝ E (z - ε • gradient ϑ x)) x := by
      have hsub := hlin.fun_sub (hdiff.hasGradientAt.hasFDerivAt.const_mul ε)
      convert hsub using 1
      ext w; simp [map_sub, map_smul]
    have hderiv : HasDerivAt φ (inner ℝ (z - ε • gradient ϑ x) (y - x)) 0 := by
      have hobj0 : HasFDerivAt (fun w : E ↦ inner ℝ w z - ε * ϑ w)
          (InnerProductSpace.toDual ℝ E (z - ε • gradient ϑ x)) (x + (0 : ℝ) • (y - x)) := by
        simpa only [zero_smul, add_zero] using hobj
      simpa only [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hobj0.comp_hasDerivAt (0 : ℝ) hpath
    have hslope : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 (inner ℝ (z - ε • gradient ϑ x) (y - x))) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hderiv.hasDerivWithinAt
    refine le_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : x + t • (y - x) ∈ Ω := by
      rw [show x + t • (y - x) = (1 - t) • x + t • y by module]
      exact hϑ.convex hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [slope_def_field, φ, sub_zero, zero_smul, add_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax hmem)) ht.1.le
  · have h1 := hkkt y hy
    have hb := half_mul_norm_sub_sq_le_bregmanDivergence_of_strongConvexOn
      hϑ.strongConvexOn hy hx hdiff
    rw [bregmanDivergence_eq_inner_gradient hdiff y] at hb
    have hnn : 0 ≤ (ρ / 2) * ‖y - x‖ ^ 2 :=
      mul_nonneg (div_nonneg hϑ.rho_pos.le zero_le_two) (sq_nonneg _)
    have htan : ε * inner ℝ (gradient ϑ x) (y - x) ≤ ε * (ϑ y - ϑ x) :=
      mul_le_mul_of_nonneg_left (by linarith) hε.le
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm (y - x) z, inner_sub_left] at h1
    change inner ℝ y z - ε * ϑ y ≤ inner ℝ x z - ε * ϑ x
    linarith

/-- Gradient inversion for `mirrorMap`: at any `x ∈ Ω` where `ϑ` is Fréchet differentiable,
`mirrorMap Ω ε ϑ (ε • gradient ϑ x) = x`. -/
theorem mirrorMap_smul_gradient {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) {x : E}
    (hx : x ∈ Ω) (hdiff : DifferentiableAt ℝ ϑ x) :
    mirrorMap Ω ε ϑ (ε • gradient ϑ x) = x :=
  (mirrorMap_eq_iff_kkt hϑ hε hx hdiff).mpr fun _ _ ↦ by simp

end MirrorConjCalculus

end Papers.arxiv_2011_10682

end
