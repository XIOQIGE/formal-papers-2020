/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Schiela, Matthias Stöcklein, Martin
   Weiser, "A Primal-Dual Projection Algorithm for Efficient Constraint Preconditioning",
   arXiv:2012.01848, https://arxiv.org/abs/2012.01848, DOI: https://doi.org/10.1137/20m1380739.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01848.QuotientConvergence

/-!
# Convergence Examples and Infinite-Dimensional `lp 2` Witness for General PDP

Infinite-dimensional real Hilbert-space formalization of Examples 1 and 2 (Section 4.2, lines
713–800) together with a genuine infinite-dimensional oblique `lp 2` convergence witness for
Section 4 of Schiela, Stöcklein, and Weiser, *A primal dual projection algorithm for efficient
constraint preconditioning* (`arXiv:2012.01848`):

1. **Example 1 (codimension-1 orthogonal projection)**:
   - `Papers.arxiv_2012_01848.codimOneOrthProj` and
     `Papers.arxiv_2012_01848.codimOneOrthProj_props`: the orthogonal
     projection `P x = x - (‖n‖^2)⁻¹ ⟪n, x⟫ n` onto `(span {n})ᗮ` along `span {n}` (`n ≠ 0`).
   - `Papers.arxiv_2012_01848.example1_orth_angle_subspace_fails`: for `θ = π / 2` (`⟪n, nt⟫ = 0`,
     `nt ≠ 0`),
     `W ≤ Vt` holds and the subspace condition `V ≤ W ⊔ Vt` fails.
   - `Papers.arxiv_2012_01848.example1_codimOne_condition_number`: for `θ ∈ [0, π / 2)` with
     `|⟪n, nt⟫| = ‖n‖ ‖nt‖ cos θ`, `V ≤ W ⊔ Vt`, every coset slice is a singleton `{vTil}` with
     `⟪vTil - v, v⟫ = 0` and `cos θ ‖vTil‖ ≤ ‖v‖ ≤ ‖vTil‖`, giving `γ = cos² θ`, `Γ = 1`, and
     condition number `κ = (cos² θ)⁻¹`.
   - `Papers.arxiv_2012_01848.inf_orthogonal_span_ne_bot_of_span_ne_top` and
     `Papers.arxiv_2012_01848.example1_codimOne_sharp`: sharpness of `γ = cos² θ`, `Γ = 1`, and
     `κ = 1 / cos² θ` whenever `nt` is non-collinear with `n` and `V ⊓ Vt ≠ ⊥`.
2. **Example 2 (dropped constraints)**:
   - `Papers.arxiv_2012_01848.example2_dropped_constraints`: for any closed subspace `V ≤ Vt` of a
     real
     Hilbert space `X` with orthogonal projection `P = V.starProjection` (`W = Vᗮ`) and `b`
     satisfying `α ‖vTil‖² ≤ b vTil vTil ≤ M ‖vTil‖²` on `Vt`, the `‖·‖²`-infimum on every
     coset slice equals `‖v‖²` and `b` satisfies the norm equivalence with `γ = 1` and `Γ = M / α`.
3. **Genuine infinite-dimensional `lp 2` witness**:
   - `Papers.arxiv_2012_01848.exists_quotientConvergence_lp_two_witness`: constructs an explicit
     oblique
     idempotent projection `P`, closed surrogate `Vt ≠ range P` with `ker P ⊓ Vt ≠ ⊥` and
     `range P ≤ ker P ⊔ Vt`, and distinct symmetric coercive forms `b ≠ bt` on
     `lp (fun _ : ℕ ↦ ℝ) 2` (`¬ FiniteDimensional ℝ H`) achieving `γ = 1 / 9`, `Γ = 4`, and
     Kantorovich contraction factor `Θ = 35 / 37`, certifying all four linear convergence bounds,
     posterior contraction estimation, the infinite `HasSum` energy identity, and finite-step
     algorithmic termination for every tolerance `Λ_PDP > 0`.

## Main declarations

- `Papers.arxiv_2012_01848.codimOneOrthProj`
- `Papers.arxiv_2012_01848.codimOneOrthProj_apply`
- `Papers.arxiv_2012_01848.codimOneOrthProj_props`
- `Papers.arxiv_2012_01848.example1_orth_angle_subspace_fails`
- `Papers.arxiv_2012_01848.example1_codimOne_condition_number`
- `Papers.arxiv_2012_01848.inf_orthogonal_span_ne_bot_of_span_ne_top`
- `Papers.arxiv_2012_01848.example1_codimOne_sharp`
- `Papers.arxiv_2012_01848.example2_dropped_constraints`
- `Papers.arxiv_2012_01848.exists_quotientConvergence_lp_two_witness`

## Source correspondence

Read against `paper_arxiv.tex`, Section 4 (lines 713–840):
- Example 1 (lines 718–770): `Papers.arxiv_2012_01848.codimOneOrthProj`,
  `Papers.arxiv_2012_01848.codimOneOrthProj_props`,
  `Papers.arxiv_2012_01848.example1_orth_angle_subspace_fails`,
  `Papers.arxiv_2012_01848.example1_codimOne_condition_number`,
  `Papers.arxiv_2012_01848.inf_orthogonal_span_ne_bot_of_span_ne_top`,
  `Papers.arxiv_2012_01848.example1_codimOne_sharp`.
- Example 2 (lines 772–800): `Papers.arxiv_2012_01848.example2_dropped_constraints`.
- Infinite-dimensional joint hypothesis witness for `\label{thm:speed}`,
  `\eqref{eq:gradientSum}`, and `\label{terminationCriterion}`:
  `Papers.arxiv_2012_01848.exists_quotientConvergence_lp_two_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2012_01848

open Optimization

/-! ### Section 1: Examples 1 and 2 -/

section ConvergenceExamples

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Orthogonal projection onto `(Submodule.span ℝ {n})ᗮ` along `Submodule.span ℝ {n}`. -/
noncomputable def codimOneOrthProj (n : X) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - (‖n‖ ^ 2)⁻¹ • (innerSL ℝ n).smulRight n

@[simp, grind =] theorem codimOneOrthProj_apply (n x : X) :
    codimOneOrthProj n x = x - ((‖n‖ ^ 2)⁻¹ * ⟪n, x⟫_ℝ) • n := by
  simp [codimOneOrthProj, smul_smul]

/-- Structural identities for `codimOneOrthProj n` (`n ≠ 0`): idempotency,
`range = (span {n})ᗮ`, `ker = span {n}`, and self-adjointness. -/
theorem codimOneOrthProj_props {n : X} (hn : n ≠ 0) :
    (codimOneOrthProj n).comp (codimOneOrthProj n) = codimOneOrthProj n ∧
      LinearMap.range (codimOneOrthProj n).toLinearMap = (Submodule.span ℝ {n})ᗮ ∧
      LinearMap.ker (codimOneOrthProj n).toLinearMap = Submodule.span ℝ {n} ∧
      ∀ x y : X, ⟪codimOneOrthProj n x, y⟫_ℝ = ⟪x, codimOneOrthProj n y⟫_ℝ := by
  have hn2 : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  have hnn : ⟪n, n⟫_ℝ = ‖n‖ ^ 2 := real_inner_self_eq_norm_sq n
  have hin : ∀ x : X, ⟪n, codimOneOrthProj n x⟫_ℝ = 0 := fun x ↦ by
    rw [codimOneOrthProj_apply, inner_sub_right, inner_smul_right, hnn]; field_simp [hn2]; ring
  refine ⟨ContinuousLinearMap.ext fun x ↦ ?_, ?_, ?_, fun x y ↦ ?_⟩
  · rw [ContinuousLinearMap.comp_apply, codimOneOrthProj_apply, hin x, mul_zero, zero_smul,
      sub_zero]
  · ext v; rw [LinearMap.mem_range, Submodule.mem_orthogonal (Submodule.span ℝ {n}) v]
    refine ⟨fun ⟨x, hx⟩ u hu ↦ ?_, fun hv ↦ ⟨v, ?_⟩⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [← hx, inner_smul_left, RCLike.conj_to_real, ContinuousLinearMap.coe_coe, hin x, mul_zero]
    · have hnv : ⟪n, v⟫_ℝ = 0 := hv n (Submodule.subset_span (Set.mem_singleton n))
      simp [ContinuousLinearMap.coe_coe, codimOneOrthProj_apply, hnv]
  · ext v; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, codimOneOrthProj_apply,
      Submodule.mem_span_singleton]
    refine ⟨fun hv ↦ ⟨(‖n‖ ^ 2)⁻¹ * ⟪n, v⟫_ℝ, (sub_eq_zero.mp hv).symm⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    rw [← hc, inner_smul_right, hnn,
      show (‖n‖ ^ 2)⁻¹ * (c * ‖n‖ ^ 2) = c by field_simp [hn2], sub_self]
  · simp only [codimOneOrthProj_apply, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, real_inner_comm x n]; ring

/-- **Example 1 (`θ = π / 2` failure)**: when `⟪n, nt⟫_ℝ = 0` and `nt ≠ 0`,
`W = span {n} ≤ (span {nt})ᗮ = Vt` and the subspace condition `V ≤ W ⊔ Vt` fails. -/
theorem example1_orth_angle_subspace_fails {n nt : X} (hnt : nt ≠ 0) (horth : ⟪n, nt⟫_ℝ = 0) :
    Submodule.span ℝ {n} ≤ (Submodule.span ℝ {nt})ᗮ ∧
      ¬ ((Submodule.span ℝ {n})ᗮ ≤ Submodule.span ℝ {n} ⊔ (Submodule.span ℝ {nt})ᗮ) := by
  have horth' : ⟪nt, n⟫_ℝ = 0 := (real_inner_comm n nt).trans horth
  have hW_le : Submodule.span ℝ {n} ≤ (Submodule.span ℝ {nt})ᗮ := fun w hw u hu ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth', mul_zero, mul_zero]
  refine ⟨hW_le, fun hsub ↦ ?_⟩
  have hnt_V : nt ∈ (Submodule.span ℝ {n})ᗮ := fun u hu ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [inner_smul_left, RCLike.conj_to_real, horth, mul_zero]
  exact hnt (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
    ((sup_eq_right.mpr hW_le) ▸ hsub hnt_V) nt (Submodule.subset_span (Set.mem_singleton nt))))

private lemma example1_slice_singleton {n nt : X} (hin_ne : ⟪nt, n⟫_ℝ ≠ 0) (v : X) :
    let c := -⟪nt, v⟫_ℝ / ⟪nt, n⟫_ℝ
    c • n ∈ Submodule.span ℝ {n} ∧
      quotientSlice (Submodule.span ℝ {n}) (Submodule.span ℝ {nt})ᗮ v = {v + c • n} := by
  intro c; refine ⟨Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, ?_⟩
  ext u; simp only [mem_quotientSlice_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨huVt, hu_mk⟩
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.Quotient.mk_eq_zero (Submodule.span ℝ {n})).mp
        (show Submodule.Quotient.mk (u - v) = 0 from by
          rw [← Submodule.mkQ_apply, map_sub, hu_mk, sub_self]))
    have hu_eq : u = v + d • n := by rw [hd]; abel
    have hu0 : ⟪nt, u⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp huVt nt (Submodule.subset_span (Set.mem_singleton nt))
    rw [hu_eq, inner_add_right, inner_smul_right] at hu0
    rw [hu_eq, show d = c by dsimp only [c]; field_simp [hin_ne]; linarith]
  · rintro rfl; refine ⟨fun y hy ↦ ?_, ?_⟩
    · obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hvtil0 : ⟪nt, v + c • n⟫_ℝ = 0 := by
        dsimp only [c]; rw [inner_add_right, inner_smul_right]; field_simp [hin_ne]; ring
      rw [inner_smul_left, RCLike.conj_to_real, hvtil0, mul_zero]
    · rw [map_add]; simp only [Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero (Submodule.span ℝ {n})).mpr
        (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩), add_zero]

private lemma example1_pyth_norm {v w : X} (horth : ⟪w, v⟫_ℝ = 0) :
    ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have horth' : ⟪v, w⟫_ℝ = 0 := (real_inner_comm w v).trans horth
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right, horth, horth']; ring

private lemma example1_nt_decomp {n nt : X} (hn : n ≠ 0) {θ : ℝ}
    (hangle : |⟪n, nt⟫_ℝ| = ‖n‖ * ‖nt‖ * Real.cos θ) :
    let ntV : X := nt - (⟪n, nt⟫_ℝ / ‖n‖ ^ 2) • n
    ⟪n, nt⟫_ℝ ^ 2 = ‖n‖ ^ 2 * ‖nt‖ ^ 2 * Real.cos θ ^ 2 ∧
      ⟪n, ntV⟫_ℝ = 0 ∧ ‖ntV‖ ^ 2 = ‖nt‖ ^ 2 * (1 - Real.cos θ ^ 2) := by
  dsimp only; have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
  have hangle_sq : ⟪n, nt⟫_ℝ ^ 2 = ‖n‖ ^ 2 * ‖nt‖ ^ 2 * Real.cos θ ^ 2 := by
    have h1 := congr_arg (· ^ 2) hangle; rw [sq_abs] at h1; nlinarith
  have hn_ntV : ⟪n, nt - (⟪n, nt⟫_ℝ / ‖n‖ ^ 2) • n⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hn_pos.ne']; ring
  have horth_ntV : ⟪(⟪n, nt⟫_ℝ / ‖n‖ ^ 2) • n, nt - (⟪n, nt⟫_ℝ / ‖n‖ ^ 2) • n⟫_ℝ = 0 := by
    rw [inner_smul_left, RCLike.conj_to_real, hn_ntV, mul_zero]
  have h1 := example1_pyth_norm horth_ntV
  rw [show nt - (⟪n, nt⟫_ℝ / ‖n‖ ^ 2) • n + (⟪n, nt⟫_ℝ / ‖n‖ ^ 2) • n = nt by abel,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, hangle_sq] at h1
  have hdiv : ‖n‖ ^ 2 * ‖nt‖ ^ 2 * Real.cos θ ^ 2 / (‖n‖ ^ 2) ^ 2 * ‖n‖ ^ 2 =
      ‖nt‖ ^ 2 * Real.cos θ ^ 2 := by field_simp [hn_pos.ne']
  exact ⟨hangle_sq, hn_ntV, by linarith⟩

private lemma example1_orth_bound {n nt : X} (hn : n ≠ 0) (hnt : nt ≠ 0) {θ : ℝ}
    (hcos_pos : 0 < Real.cos θ) (hangle : |⟪n, nt⟫_ℝ| = ‖n‖ * ‖nt‖ * Real.cos θ)
    (hin_ne : ⟪nt, n⟫_ℝ ≠ 0) :
    ∀ v ∈ (Submodule.span ℝ {n})ᗮ,
      ∀ vTil ∈ quotientSlice (Submodule.span ℝ {n}) (Submodule.span ℝ {nt})ᗮ v,
        ⟪vTil - v, v⟫_ℝ = 0 ∧ Real.cos θ * ‖vTil‖ ≤ ‖v‖ ∧ ‖v‖ ≤ ‖vTil‖ := by
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn; have hnt_pos : 0 < ‖nt‖ := norm_pos_iff.mpr hnt
  obtain ⟨hangle_sq, _, hntV_sq⟩ := example1_nt_decomp hn hangle
  intro v hv vTil hvTil
  rw [(example1_slice_singleton hin_ne v).2, Set.mem_singleton_iff] at hvTil; subst hvTil
  set c : ℝ := -⟪nt, v⟫_ℝ / ⟪nt, n⟫_ℝ
  have hnv : ⟪n, v⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hv n (Submodule.subset_span (Set.mem_singleton n))
  have horth_wv : ⟪c • n, v⟫_ℝ = 0 := by rw [inner_smul_left, RCLike.conj_to_real, hnv, mul_zero]
  have hpyth := example1_pyth_norm horth_wv; let ntV : X := nt - (⟪n, nt⟫_ℝ / ‖n‖ ^ 2) • n
  have hint_eq : ⟪nt, v⟫_ℝ = ⟪ntV, v⟫_ℝ := by
    dsimp only [ntV]; rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hnv, mul_zero,
      sub_zero]
  have hcs : ⟪nt, v⟫_ℝ ^ 2 ≤ ‖nt‖ ^ 2 * (1 - Real.cos θ ^ 2) * ‖v‖ ^ 2 := by
    have h2 : |⟪ntV, v⟫_ℝ| ^ 2 ≤ (‖ntV‖ * ‖v‖) ^ 2 := by
      have := abs_real_inner_le_norm ntV v; nlinarith [abs_nonneg ⟪ntV, v⟫_ℝ]
    rwa [sq_abs, ← hint_eq, mul_pow, hntV_sq] at h2
  have hcos_sq_pos : 0 < Real.cos θ ^ 2 := sq_pos_of_pos hcos_pos
  have hw_sq : ‖c • n‖ ^ 2 = ⟪nt, v⟫_ℝ ^ 2 / (‖nt‖ ^ 2 * Real.cos θ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; dsimp only [c]
    rw [div_pow, neg_sq, show ⟪nt, n⟫_ℝ ^ 2 = ‖n‖ ^ 2 * ‖nt‖ ^ 2 * Real.cos θ ^ 2 by
      rw [real_inner_comm]; exact hangle_sq]
    field_simp [hn_pos.ne', hnt_pos.ne', hcos_pos.ne']
  have hw_le : ‖c • n‖ ^ 2 ≤ ((1 - Real.cos θ ^ 2) / Real.cos θ ^ 2) * ‖v‖ ^ 2 := by
    rw [hw_sq, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hcos_sq_pos]
    have := mul_le_mul_of_nonneg_right hcs hcos_sq_pos.le; nlinarith [sq_nonneg ‖nt‖]
  have hvtil_sq : Real.cos θ ^ 2 * ‖v + c • n‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [hpyth]; have := mul_le_mul_of_nonneg_left hw_le hcos_sq_pos.le
    have h1 : Real.cos θ ^ 2 * (((1 - Real.cos θ ^ 2) / Real.cos θ ^ 2) * ‖v‖ ^ 2) =
        (1 - Real.cos θ ^ 2) * ‖v‖ ^ 2 := by field_simp [hcos_sq_pos.ne']
    linarith
  refine ⟨by simpa [add_sub_cancel_left] using horth_wv,
    (sq_le_sq₀ (mul_nonneg hcos_pos.le (norm_nonneg _)) (norm_nonneg _)).mp
      (by rw [mul_pow]; exact hvtil_sq),
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖c • n‖])⟩

/-- **Example 1 (codimension-1 orthogonal projection, `θ ∈ [0, π / 2)`)**: singleton coset slice,
`cos θ ‖vTil‖ ≤ ‖v‖ ≤ ‖vTil‖`, and norm equivalence with `γ = cos² θ`, `Γ = 1`. -/
theorem example1_codimOne_condition_number {n nt : X} (hn : n ≠ 0) (hnt : nt ≠ 0)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2)
    (hangle : |⟪n, nt⟫_ℝ| = ‖n‖ * ‖nt‖ * Real.cos θ) :
    let V : Submodule ℝ X := (Submodule.span ℝ {n})ᗮ
    let W : Submodule ℝ X := Submodule.span ℝ {n}
    let Vt : Submodule ℝ X := (Submodule.span ℝ {nt})ᗮ
    let b : X →L[ℝ] X →L[ℝ] ℝ := innerSL ℝ
    0 < Real.cos θ ∧ V ≤ W ⊔ Vt ∧
      (∀ v : X, ∃ vTil : X, ∃ w ∈ W, vTil = v + w ∧ quotientSlice W Vt v = {vTil}) ∧
      (∀ v ∈ V, ∀ vTil ∈ quotientSlice W Vt v,
        ⟪vTil - v, v⟫_ℝ = 0 ∧ Real.cos θ * ‖vTil‖ ≤ ‖v‖ ∧ ‖v‖ ≤ ‖vTil‖) ∧
      (0 < Real.cos θ ^ 2 ∧ Real.cos θ ^ 2 ≤ 1 ∧
        (1 : ℝ) / Real.cos θ ^ 2 = (Real.cos θ ^ 2)⁻¹) ∧
      (∀ v ∈ V,
        Real.cos θ ^ 2 * sInf ((fun w : X ↦ b w w) '' quotientSlice W Vt v) ≤ b v v ∧
          b v v ≤ 1 * sInf ((fun w : X ↦ b w w) '' quotientSlice W Vt v)) := by
  dsimp only
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ0], hθpi⟩
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn; have hnt_pos : 0 < ‖nt‖ := norm_pos_iff.mpr hnt
  have hin_ne : ⟪nt, n⟫_ℝ ≠ 0 := fun h0 ↦ by
    have h0' : |⟪n, nt⟫_ℝ| = 0 := by rw [real_inner_comm, h0, abs_zero]
    rw [hangle] at h0'; nlinarith [mul_pos (mul_pos hn_pos hnt_pos) hcos_pos]
  have hsub : (Submodule.span ℝ {n})ᗮ ≤ Submodule.span ℝ {n} ⊔ (Submodule.span ℝ {nt})ᗮ := by
    intro v _; obtain ⟨hwW, hsing⟩ := example1_slice_singleton hin_ne v
    have hvtil_mem : v + (-⟪nt, v⟫_ℝ / ⟪nt, n⟫_ℝ) • n ∈
        quotientSlice (Submodule.span ℝ {n}) (Submodule.span ℝ {nt})ᗮ v := by
      rw [hsing]; exact Set.mem_singleton _
    rw [show v = -((-⟪nt, v⟫_ℝ / ⟪nt, n⟫_ℝ) • n) + (v + (-⟪nt, v⟫_ℝ / ⟪nt, n⟫_ℝ) • n) by abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.neg_mem _ hwW))
      (Submodule.mem_sup_right hvtil_mem.1)
  have hnorm_bounds := example1_orth_bound hn hnt hcos_pos hangle hin_ne
  refine ⟨hcos_pos, hsub, fun v ↦ ⟨v + (-⟪nt, v⟫_ℝ / ⟪nt, n⟫_ℝ) • n,
      (-⟪nt, v⟫_ℝ / ⟪nt, n⟫_ℝ) • n, (example1_slice_singleton hin_ne v).1, rfl,
      (example1_slice_singleton hin_ne v).2⟩, hnorm_bounds,
    ⟨sq_pos_of_pos hcos_pos, Real.cos_sq_le_one θ, one_div _⟩, fun v hv ↦ ?_⟩
  have hsing := (example1_slice_singleton hin_ne v).2
  set vTil := v + (-⟪nt, v⟫_ℝ / ⟪nt, n⟫_ℝ) • n
  have himg : (fun w : X ↦ (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ) w w) ''
      quotientSlice (Submodule.span ℝ {n}) (Submodule.span ℝ {nt})ᗮ v = {‖vTil‖ ^ 2} := by
    rw [hsing, Set.image_singleton, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  rw [himg, csInf_singleton, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]
  obtain ⟨_, hleft, hright⟩ := hnorm_bounds v hv vTil (by rw [hsing]; exact Set.mem_singleton _)
  have hsq1 : Real.cos θ ^ 2 * ‖vTil‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg hcos_pos.le (norm_nonneg _)) hleft 2
    rwa [mul_pow] at this
  exact ⟨hsq1, pow_le_pow_left₀ (norm_nonneg _) hright 2⟩

/-- Complementarity helper for Example 1 sharpness:
`span {n, nt} ≠ ⊤ → (span {n})ᗮ ⊓ (span {nt})ᗮ ≠ ⊥`. -/
theorem inf_orthogonal_span_ne_bot_of_span_ne_top {n nt : X}
    (hspan : Submodule.span ℝ ({n, nt} : Set X) ≠ ⊤) :
    (Submodule.span ℝ {n})ᗮ ⊓ (Submodule.span ℝ {nt})ᗮ ≠ ⊥ := by
  let K : Submodule ℝ X := Submodule.span ℝ ({n, nt} : Set X)
  have hfd : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  have hK_orth : Kᗮ = (Submodule.span ℝ {n})ᗮ ⊓ (Submodule.span ℝ {nt})ᗮ := by
    ext v; simp only [Submodule.mem_inf, Submodule.mem_orthogonal, K]
    refine ⟨fun hv ↦ ⟨fun u hu ↦ hv u (Submodule.span_mono (by simp) hu),
      fun u hu ↦ hv u (Submodule.span_mono (by simp) hu)⟩, fun ⟨hv1, hv2⟩ u hu ↦ ?_⟩
    have hsub : K ≤ Submodule.span ℝ {n} ⊔ Submodule.span ℝ {nt} := by
      rw [Submodule.span_le]; rintro y (rfl | rfl)
      · exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton y))
      · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton y))
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp (hsub hu)
    rw [inner_add_left, hv1 u₁ hu₁, hv2 u₂ hu₂, add_zero]
  intro hbot; rw [← hK_orth] at hbot; apply hspan
  change K = ⊤; rw [← K.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top]

/-- **Example 1 sharpness**: attainment of `γ = cos² θ` (when `nt` is non-collinear with `n`) and
of `Γ = 1` and minimal condition ratio `1 / cos² θ` (when `V ⊓ Vt ≠ ⊥`). -/
theorem example1_codimOne_sharp {n nt : X} (hn : n ≠ 0) (hnt : nt ≠ 0)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2)
    (hangle : |⟪n, nt⟫_ℝ| = ‖n‖ * ‖nt‖ * Real.cos θ) (hnoncol : ¬ ∃ c : ℝ, nt = c • n) :
    let V : Submodule ℝ X := (Submodule.span ℝ {n})ᗮ
    let W : Submodule ℝ X := Submodule.span ℝ {n}
    let Vt : Submodule ℝ X := (Submodule.span ℝ {nt})ᗮ
    (∃ v₁ ∈ V, v₁ ≠ 0 ∧
      ‖v₁‖ ^ 2 = Real.cos θ ^ 2 * sInf ((fun w : X ↦ ‖w‖ ^ 2) '' quotientSlice W Vt v₁)) ∧
      (V ⊓ Vt ≠ ⊥ →
        (∃ v₂ ∈ V, v₂ ≠ 0 ∧
          ‖v₂‖ ^ 2 = 1 * sInf ((fun w : X ↦ ‖w‖ ^ 2) '' quotientSlice W Vt v₂)) ∧
        ∀ {γ' Γ' : ℝ}, 0 < γ' → γ' ≤ Γ' →
          (∀ v ∈ V,
            γ' * sInf ((fun w : X ↦ ‖w‖ ^ 2) '' quotientSlice W Vt v) ≤ ‖v‖ ^ 2 ∧
              ‖v‖ ^ 2 ≤ Γ' * sInf ((fun w : X ↦ ‖w‖ ^ 2) '' quotientSlice W Vt v)) →
          1 / Real.cos θ ^ 2 ≤ Γ' / γ') := by
  dsimp only
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ0], hθpi⟩
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn; have hnt_pos : 0 < ‖nt‖ := norm_pos_iff.mpr hnt
  have hin_ne : ⟪nt, n⟫_ℝ ≠ 0 := fun h0 ↦ by
    have h0' : |⟪n, nt⟫_ℝ| = 0 := by rw [real_inner_comm, h0, abs_zero]
    rw [hangle] at h0'; nlinarith [mul_pos (mul_pos hn_pos hnt_pos) hcos_pos]
  have hcond := example1_codimOne_condition_number hn hnt hθ0 hθpi hangle
  obtain ⟨hangle_sq, hnv₁, hv₁_sq⟩ := example1_nt_decomp hn hangle
  let v₁ : X := nt - (⟪n, nt⟫_ℝ / ‖n‖ ^ 2) • n
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hnoncol ⟨⟪n, nt⟫_ℝ / ‖n‖ ^ 2, sub_eq_zero.mp h0⟩
  have hv₁_V : v₁ ∈ (Submodule.span ℝ {n})ᗮ := fun u hu ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [inner_smul_left, RCLike.conj_to_real, hnv₁, mul_zero]
  obtain ⟨vTil₁, w₁, hw₁, hvTil₁_eq, hsing₁⟩ := hcond.2.2.1 v₁
  have hvTil₁_mem : vTil₁ ∈ quotientSlice (Submodule.span ℝ {n}) (Submodule.span ℝ {nt})ᗮ v₁ := by
    rw [hsing₁]; exact Set.mem_singleton _
  have hw₁_eq : vTil₁ - v₁ = (-‖v₁‖ ^ 2 / ⟪nt, n⟫_ℝ) • n := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show vTil₁ - v₁ ∈ Submodule.span ℝ {n} by
      rw [hvTil₁_eq, add_sub_cancel_left]; exact hw₁)
    have hnt_v₁ : ⟪nt, v₁⟫_ℝ = ‖v₁‖ ^ 2 := by
      nth_rw 1 [show nt = v₁ + (⟪n, nt⟫_ℝ / ‖n‖ ^ 2) • n by simp [v₁]]
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hnv₁, mul_zero, add_zero,
        real_inner_self_eq_norm_sq]
    have hvTil₁_orth : ⟪nt, vTil₁⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hvTil₁_mem.1 nt
      (Submodule.subset_span (Set.mem_singleton nt))
    have h0 : ⟪nt, v₁ + c • n⟫_ℝ = 0 := by rwa [show v₁ + c • n = vTil₁ by rw [hc]; abel]
    rw [inner_add_right, inner_smul_right, hnt_v₁] at h0
    rw [← hc, show c = -‖v₁‖ ^ 2 / ⟪nt, n⟫_ℝ by field_simp [hin_ne]; linarith]
  have hvTil₁_sq : ‖v₁‖ ^ 2 = Real.cos θ ^ 2 * ‖vTil₁‖ ^ 2 := by
    have hpyth := example1_pyth_norm (hcond.2.2.2.1 v₁ hv₁_V vTil₁ hvTil₁_mem).1
    rw [show v₁ + (vTil₁ - v₁) = vTil₁ by abel, hw₁_eq, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, div_pow, neg_sq, show ⟪nt, n⟫_ℝ ^ 2 = ‖n‖ ^ 2 * ‖nt‖ ^ 2 * Real.cos θ ^ 2 by
        rw [real_inner_comm]; exact hangle_sq] at hpyth
    have hcos_sq_pos : 0 < Real.cos θ ^ 2 := sq_pos_of_pos hcos_pos
    rw [hpyth]; field_simp [hn_pos.ne', hnt_pos.ne', hcos_sq_pos.ne']; nlinarith [hv₁_sq]
  have himg₁ : (fun w : X ↦ ‖w‖ ^ 2) ''
      quotientSlice (Submodule.span ℝ {n}) (Submodule.span ℝ {nt})ᗮ v₁ = {‖vTil₁‖ ^ 2} := by
    rw [hsing₁, Set.image_singleton]
  refine ⟨⟨v₁, hv₁_V, hv₁_ne, by rw [himg₁, csInf_singleton, hvTil₁_sq]⟩, fun hne_bot ↦ ?_⟩
  have hex_v₂ : ∃ v₂ ∈ (Submodule.span ℝ {n})ᗮ ⊓ (Submodule.span ℝ {nt})ᗮ, v₂ ≠ 0 := by
    by_contra hnone; push Not at hnone; apply hne_bot
    rw [eq_bot_iff]; exact fun x hx ↦ (Submodule.mem_bot ℝ).mpr (hnone x hx)
  obtain ⟨v₂, ⟨hv₂_V, hv₂_Vt⟩, hv₂_ne⟩ := hex_v₂
  obtain ⟨vTil₂, _, _, _, hsing₂⟩ := hcond.2.2.1 v₂
  have hv₂_eq : v₂ = vTil₂ := by
    have hm : v₂ ∈ quotientSlice (Submodule.span ℝ {n}) (Submodule.span ℝ {nt})ᗮ v₂ := ⟨hv₂_Vt, rfl⟩
    rwa [hsing₂, Set.mem_singleton_iff] at hm
  have himg₂ : (fun w : X ↦ ‖w‖ ^ 2) ''
      quotientSlice (Submodule.span ℝ {n}) (Submodule.span ℝ {nt})ᗮ v₂ = {‖v₂‖ ^ 2} := by
    rw [hsing₂, ← hv₂_eq, Set.image_singleton]
  refine ⟨⟨v₂, hv₂_V, hv₂_ne, by rw [himg₂, csInf_singleton, one_mul]⟩,
    fun {γ' Γ'} hγ' hΓ' hbound' ↦ ?_⟩
  have h1 := (hbound' v₁ hv₁_V).1; rw [himg₁, csInf_singleton, hvTil₁_sq] at h1
  have hvTil₁_pos : 0 < ‖vTil₁‖ ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : ‖vTil₁‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    rw [h0, mul_zero] at hvTil₁_sq; exact hv₁_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hvTil₁_sq))
  have hγ'_le : γ' ≤ Real.cos θ ^ 2 := le_of_mul_le_mul_right h1 hvTil₁_pos
  have h2 := (hbound' v₂ hv₂_V).2; rw [himg₂, csInf_singleton] at h2
  have hΓ'_ge : 1 ≤ Γ' := by nlinarith [h2, sq_pos_of_pos (norm_pos_iff.mpr hv₂_ne)]
  calc 1 / Real.cos θ ^ 2 ≤ Γ' / Real.cos θ ^ 2 := div_le_div_of_nonneg_right hΓ'_ge (sq_nonneg _)
    _ ≤ Γ' / γ' := div_le_div_of_nonneg_left (by linarith) hγ' hγ'_le

/-- **Example 2 (dropped constraints)**: for closed `V ≤ Vt` with orthogonal projection
`P = V.starProjection` (`W = Vᗮ`) and `α ‖vTil‖² ≤ b vTil vTil ≤ M ‖vTil‖²` on `Vt`, `b` satisfies
the quotient-slice norm equivalence with `γ = 1` and `Γ = M / α`. -/
theorem example2_dropped_constraints [CompleteSpace X] (V Vt : Submodule ℝ X)
    (hV : IsClosed (V : Set X)) (hVVt : V ≤ Vt) (b : X →L[ℝ] X →L[ℝ] ℝ)
    {α M : ℝ} (hα : 0 < α) (hαM : α ≤ M)
    (hb_bound : ∀ vTil ∈ Vt, α * ‖vTil‖ ^ 2 ≤ b vTil vTil ∧ b vTil vTil ≤ M * ‖vTil‖ ^ 2) :
    have : CompleteSpace V := hV.completeSpace_coe
    let P := V.starProjection; let W := LinearMap.ker P.toLinearMap
    P.comp P = P ∧ LinearMap.range P.toLinearMap = V ∧ W = Vᗮ ∧ V ≤ W ⊔ Vt ∧
      (∀ v ∈ V, sInf ((fun vTil : X ↦ ‖vTil‖ ^ 2) '' quotientSlice W Vt v) = ‖v‖ ^ 2) ∧
      (∀ v ∈ V, 1 * sInf ((fun vTil : X ↦ b vTil vTil) '' quotientSlice W Vt v) ≤ b v v ∧
        b v v ≤ (M / α) * sInf ((fun vTil : X ↦ b vTil vTil) '' quotientSlice W Vt v)) ∧
      1 ≤ M / α ∧ (M / α) / 1 = M / α := by
  have : CompleteSpace V := hV.completeSpace_coe
  let P := V.starProjection; let W := LinearMap.ker P.toLinearMap
  have hP : P.comp P = P := ContinuousLinearMap.ext fun x ↦
    V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x)
  have hnorm_sInf : ∀ v ∈ V,
      sInf ((fun vTil : X ↦ ‖vTil‖ ^ 2) '' quotientSlice W Vt v) = ‖v‖ ^ 2 := fun v hv ↦ by
    have hv_slice : v ∈ quotientSlice W Vt v := ⟨hVVt hv, rfl⟩
    refine le_antisymm (csInf_le ⟨0, fun y hy ↦ by
        rcases hy with ⟨u, hu, rfl⟩; exact sq_nonneg _⟩ ⟨v, hv_slice, rfl⟩)
      (le_csInf ⟨‖v‖ ^ 2, v, hv_slice, rfl⟩ fun y hy ↦ ?_)
    rcases hy with ⟨u, hu, rfl⟩
    have hu_diff : u - v ∈ Vᗮ := by
      rw [← V.ker_starProjection]; exact (Submodule.Quotient.mk_eq_zero W).mp (by
        rw [← W.mkQ_apply, map_sub, hu.2, sub_self])
    have hpyth := example1_pyth_norm ((real_inner_comm v (u - v)).trans
      ((Submodule.mem_orthogonal _ _).mp hu_diff v hv))
    rw [show v + (u - v) = u by abel] at hpyth; nlinarith [sq_nonneg ‖u - v‖]
  have hb_equiv : ∀ v ∈ V,
      1 * sInf ((fun vTil : X ↦ b vTil vTil) '' quotientSlice W Vt v) ≤ b v v ∧
        b v v ≤ (M / α) * sInf ((fun vTil : X ↦ b vTil vTil) '' quotientSlice W Vt v) := by
    intro v hv; have hv_slice : v ∈ quotientSlice W Vt v := ⟨hVVt hv, rfl⟩
    have hbdd_b : BddBelow ((fun vTil : X ↦ b vTil vTil) '' quotientSlice W Vt v) :=
      ⟨0, fun y hy ↦ by
        rcases hy with ⟨u, hu, rfl⟩; nlinarith [(hb_bound u hu.1).1, sq_nonneg ‖u‖]⟩
    refine ⟨by rw [one_mul]; exact csInf_le hbdd_b ⟨v, hv_slice, rfl⟩, ?_⟩
    have hsInf_le : α * ‖v‖ ^ 2 ≤ sInf ((fun vTil : X ↦ b vTil vTil) '' quotientSlice W Vt v) := by
      refine le_csInf ⟨b v v, v, hv_slice, rfl⟩ fun y hy ↦ ?_
      rcases hy with ⟨u, hu, rfl⟩
      have hcs : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← hnorm_sInf v hv]; exact csInf_le ⟨0, fun z hz ↦ by
          rcases hz with ⟨w, hw, rfl⟩; exact sq_nonneg _⟩ ⟨u, hu, rfl⟩
      exact (mul_le_mul_of_nonneg_left hcs hα.le).trans (hb_bound u hu.1).1
    have hdiv : ‖v‖ ^ 2 ≤ sInf ((fun vTil : X ↦ b vTil vTil) '' quotientSlice W Vt v) / α :=
      (le_div_iff₀ hα).mpr (by linarith)
    calc b v v ≤ M * ‖v‖ ^ 2 := (hb_bound v (hVVt hv)).2
      _ ≤ M * (sInf ((fun vTil : X ↦ b vTil vTil) '' quotientSlice W Vt v) / α) :=
          mul_le_mul_of_nonneg_left hdiv (hα.le.trans hαM)
      _ = (M / α) * sInf ((fun vTil : X ↦ b vTil vTil) '' quotientSlice W Vt v) := by ring
  exact ⟨hP, V.range_starProjection, V.ker_starProjection, hVVt.trans le_sup_right,
    hnorm_sInf, hb_equiv, (one_le_div hα).mpr hαM, div_one _⟩

end ConvergenceExamples

/-! ### Section 2: Genuine Infinite-Dimensional `lp 2` Witness -/

section InfiniteDimConvergenceWitness

private abbrev LpTwo := lp (fun _ : ℕ ↦ ℝ) 2
private noncomputable def lpConvBasis (n : ℕ) : LpTwo := lp.single 2 n (1 : ℝ)

private lemma inner_lpConvBasis_left (n : ℕ) (x : LpTwo) : ⟪lpConvBasis n, x⟫_ℝ = x n := by
  rw [lp.inner_eq_tsum]; refine HasSum.tsum_eq ?_
  rw [show (fun k : ℕ ↦ ⟪(lpConvBasis n k : ℝ), x k⟫_ℝ) = fun k ↦ if k = n then x n else 0 from
    funext fun k ↦ by by_cases hk : k = n <;> simp [lpConvBasis, hk]]
  exact hasSum_ite_eq n (x n)

private lemma inner_lpConvBasis_self (n m : ℕ) :
    ⟪lpConvBasis n, lpConvBasis m⟫_ℝ = if n = m then 1 else 0 := by
  rw [inner_lpConvBasis_left]; by_cases h : n = m <;> simp [lpConvBasis, h]

private lemma lpConv_basis_ips :
    ⟪lpConvBasis 0, lpConvBasis 0⟫_ℝ = 1 ∧ ⟪lpConvBasis 0, lpConvBasis 1⟫_ℝ = 0 ∧
      ⟪lpConvBasis 0, lpConvBasis 2⟫_ℝ = 0 ∧ ⟪lpConvBasis 0, lpConvBasis 3⟫_ℝ = 0 ∧
      ⟪lpConvBasis 1, lpConvBasis 0⟫_ℝ = 0 ∧ ⟪lpConvBasis 1, lpConvBasis 1⟫_ℝ = 1 ∧
      ⟪lpConvBasis 1, lpConvBasis 2⟫_ℝ = 0 ∧ ⟪lpConvBasis 1, lpConvBasis 3⟫_ℝ = 0 ∧
      ⟪lpConvBasis 2, lpConvBasis 0⟫_ℝ = 0 ∧ ⟪lpConvBasis 2, lpConvBasis 1⟫_ℝ = 0 ∧
      ⟪lpConvBasis 2, lpConvBasis 2⟫_ℝ = 1 ∧ ⟪lpConvBasis 2, lpConvBasis 3⟫_ℝ = 0 ∧
      ⟪lpConvBasis 3, lpConvBasis 0⟫_ℝ = 0 ∧ ⟪lpConvBasis 3, lpConvBasis 1⟫_ℝ = 0 ∧
      ⟪lpConvBasis 3, lpConvBasis 2⟫_ℝ = 0 ∧ ⟪lpConvBasis 3, lpConvBasis 3⟫_ℝ = 1 := by
  simp only [inner_lpConvBasis_self]; norm_num

private lemma lpConv_orth_add {a b : LpTwo} (h : ⟪a, b⟫_ℝ = 0) :
    ⟪a + b, a + b⟫_ℝ = ⟪a, a⟫_ℝ + ⟪b, b⟫_ℝ := by
  have hba : ⟪b, a⟫_ℝ = 0 := (real_inner_comm a b).trans h
  rw [inner_add_left, inner_add_right, inner_add_right, h, hba]; ring

private noncomputable def lpConvProj : LpTwo →L[ℝ] LpTwo :=
  ContinuousLinearMap.id ℝ LpTwo -
    (innerSL ℝ (lpConvBasis 0)).smulRight (lpConvBasis 0 + lpConvBasis 1) -
    (innerSL ℝ (lpConvBasis 2)).smulRight (lpConvBasis 2)

private lemma lpConvProj_apply (u : LpTwo) :
    lpConvProj u = u - ⟪lpConvBasis 0, u⟫_ℝ • (lpConvBasis 0 + lpConvBasis 1) -
      ⟪lpConvBasis 2, u⟫_ℝ • lpConvBasis 2 := rfl

private noncomputable def lpConvVt : Submodule ℝ LpTwo :=
  LinearMap.ker (innerSL ℝ (lpConvBasis 0 - lpConvBasis 3)).toLinearMap

private noncomputable def lpConvInner : LpTwo →L[ℝ] LpTwo →L[ℝ] ℝ := innerSL ℝ

private noncomputable def lpConvB : LpTwo →L[ℝ] LpTwo →L[ℝ] ℝ :=
  lpConvInner + (2 : ℝ) • ((innerSL ℝ (lpConvBasis 1)).smulRight (innerSL ℝ (lpConvBasis 1)))

private lemma lpConvB_apply (u v : LpTwo) :
    lpConvB u v = ⟪u, v⟫_ℝ + 2 * (⟪lpConvBasis 1, u⟫_ℝ * ⟪lpConvBasis 1, v⟫_ℝ) := by
  dsimp only [lpConvB, lpConvInner]; simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]; rfl

private noncomputable def lpConvBt : LpTwo →L[ℝ] LpTwo →L[ℝ] ℝ := (2 : ℝ) • lpConvInner

private lemma lpConvBt_apply (u v : LpTwo) : lpConvBt u v = 2 * ⟪u, v⟫_ℝ := by
  dsimp only [lpConvBt, lpConvInner]; simp only [smul_apply, smul_eq_mul]; rfl

private lemma lpConv_coercive (u : LpTwo) :
    1 * ‖u‖ * ‖u‖ ≤ lpConvB u u ∧ 1 * ‖u‖ * ‖u‖ ≤ lpConvBt u u := by
  rw [lpConvB_apply, lpConvBt_apply, one_mul, ← sq, ← real_inner_self_eq_norm_sq]
  exact ⟨by nlinarith [sq_nonneg ⟪lpConvBasis 1, u⟫_ℝ],
    by linarith [real_inner_self_nonneg (x := u)]⟩

private lemma lpConv_norm_equiv (hP : lpConvProj.comp lpConvProj = lpConvProj)
    {v : LpTwo} (hv : v ∈ LinearMap.range lpConvProj.toLinearMap) :
    (1 / 9 : ℝ) * sInf ((fun w : LpTwo ↦ lpConvBt w w) ''
        quotientSlice (LinearMap.ker lpConvProj.toLinearMap) lpConvVt v) ≤ lpConvB v v ∧
      lpConvB v v ≤ (4 : ℝ) * sInf ((fun w : LpTwo ↦ lpConvBt w w) ''
        quotientSlice (LinearMap.ker lpConvProj.toLinearMap) lpConvVt v) := by
  let e₀ := lpConvBasis 0; let e₁ := lpConvBasis 1; let e₂ := lpConvBasis 2; let e₃ := lpConvBasis 3
  obtain ⟨h00, h01, h02, _, _, h11, _, h13, h20, h21, h22, _, h30, h31, h32, h33⟩ :=
    lpConv_basis_ips
  rcases hv with ⟨u, hu⟩; change lpConvProj u = v at hu; subst hu
  have he₀v : ⟪e₀, lpConvProj u⟫_ℝ = 0 := by
    rw [lpConvProj_apply, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_add_right, h00, h01, h02]; ring
  have he₂v : ⟪e₂, lpConvProj u⟫_ℝ = 0 := by
    rw [lpConvProj_apply, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_add_right, h20, h21, h22]; ring
  let v₁ : ℝ := ⟪e₁, lpConvProj u⟫_ℝ; let v₃ : ℝ := ⟪e₃, lpConvProj u⟫_ℝ
  let r : LpTwo := lpConvProj u - v₁ • e₁ - v₃ • e₃
  have hr1 : ⟪r, e₁⟫_ℝ = 0 := by
    rw [real_inner_comm]; dsimp only [r, v₁]
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, h11, h13]; ring
  have hr3 : ⟪r, e₃⟫_ℝ = 0 := by
    rw [real_inner_comm]; dsimp only [r, v₃]
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, h31, h33]; ring
  have hR_nn : 0 ≤ ⟪r, r⟫_ℝ := real_inner_self_nonneg
  have hv_norm : ⟪lpConvProj u, lpConvProj u⟫_ℝ = ⟪r, r⟫_ℝ + v₁ ^ 2 + v₃ ^ 2 := by
    have h1 : ⟪r, v₁ • e₁ + v₃ • e₃⟫_ℝ = 0 := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, hr1, hr3]; ring
    have h2 : ⟪v₁ • e₁, v₃ • e₃⟫_ℝ = 0 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, h13]; ring
    rw [show lpConvProj u = r + (v₁ • e₁ + v₃ • e₃) by dsimp only [r]; abel, lpConv_orth_add h1,
      lpConv_orth_add h2, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, RCLike.conj_to_real, h11, h33]; ring
  have hBv : lpConvB (lpConvProj u) (lpConvProj u) = ⟪r, r⟫_ℝ + 3 * v₁ ^ 2 + v₃ ^ 2 := by
    rw [lpConvB_apply, hv_norm]; dsimp only [v₁]; ring
  have he₀₁_ker : e₀ + e₁ ∈ LinearMap.ker lpConvProj.toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, lpConvProj_apply, inner_add_right,
      inner_add_right, h00, h01, h20, h21]; module
  let w₀ : LpTwo := lpConvProj u + v₃ • (e₀ + e₁)
  have hw₀_slice : w₀ ∈ quotientSlice (LinearMap.ker lpConvProj.toLinearMap) lpConvVt
      (lpConvProj u) := ⟨by
      rw [lpConvVt, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        inner_sub_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_add_right, inner_add_right, he₀v, h00, h01, h30, h31]; dsimp only [v₃]; ring,
    by rw [map_add, show (LinearMap.ker lpConvProj.toLinearMap).mkQ (v₃ • (e₀ + e₁)) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem _ v₃ he₀₁_ker), add_zero]⟩
  have hw₀_bt : lpConvBt w₀ w₀ = 2 * ⟪r, r⟫_ℝ + 2 * v₁ ^ 2 + 4 * v₁ * v₃ + 6 * v₃ ^ 2 := by
    have ha : ⟪lpConvProj u, e₀ + e₁⟫_ℝ = v₁ := by
      rw [inner_add_right, (real_inner_comm _ _).trans he₀v, zero_add]; exact real_inner_comm _ _
    have hc : ⟪lpConvProj u, v₃ • (e₀ + e₁)⟫_ℝ = v₃ * v₁ := by rw [inner_smul_right, ha]
    have hv₃ : ⟪v₃ • (e₀ + e₁), v₃ • (e₀ + e₁)⟫_ℝ = 2 * v₃ ^ 2 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, lpConv_orth_add h01, h00, h11]
      ring
    rw [lpConvBt_apply, show w₀ = lpConvProj u + v₃ • (e₀ + e₁) from rfl, inner_add_left,
      inner_add_right, inner_add_right, hc, (real_inner_comm _ _).trans hc, hv_norm, hv₃]; ring
  have hbdd : BddBelow ((fun w : LpTwo ↦ lpConvBt w w) ''
      quotientSlice (LinearMap.ker lpConvProj.toLinearMap) lpConvVt (lpConvProj u)) :=
    ⟨0, fun y hy ↦ by
      rcases hy with ⟨w, hw, rfl⟩; nlinarith [(lpConv_coercive w).2, norm_nonneg w]⟩
  refine ⟨?_, ?_⟩
  · have hle := csInf_le hbdd ⟨w₀, hw₀_slice, rfl⟩; dsimp only at hle
    have h9 : lpConvBt w₀ w₀ ≤ 9 * lpConvB (lpConvProj u) (lpConvProj u) := by
      rw [hw₀_bt, hBv]
      nlinarith only [hR_nn, sq_nonneg (v₃ - 2 * v₁), sq_nonneg v₁, sq_nonneg v₃]
    linarith only [hle, h9]
  · have hsInf_ge : lpConvBt w₀ w₀ ≤ sInf ((fun w : LpTwo ↦ lpConvBt w w) ''
        quotientSlice (LinearMap.ker lpConvProj.toLinearMap) lpConvVt (lpConvProj u)) := by
      refine le_csInf ⟨lpConvBt w₀ w₀, w₀, hw₀_slice, rfl⟩ fun y hy ↦ ?_
      rcases hy with ⟨w, hw, rfl⟩
      have hPw : lpConvProj w = lpConvProj u := by
        have hker : w - lpConvProj u ∈ LinearMap.ker lpConvProj.toLinearMap :=
          (Submodule.Quotient.mk_eq_zero _).mp (by
            rw [← Submodule.mkQ_apply, map_sub, hw.2, sub_self])
        have hsub0 : lpConvProj w - lpConvProj (lpConvProj u) = 0 := by rw [← map_sub]; exact hker
        rw [sub_eq_zero.mp hsub0, ← ContinuousLinearMap.comp_apply, hP]
      have hw_split0 : w = lpConvProj u + ⟪e₀, w⟫_ℝ • (e₀ + e₁) + ⟪e₂, w⟫_ℝ • e₂ := by
        have h1 := lpConvProj_apply w; rw [hPw] at h1; rw [h1]; dsimp only [e₀, e₁, e₂]; abel
      have hα_eq : ⟪e₀, w⟫_ℝ = v₃ := by
        have hw0 : ⟪e₀ - e₃, w⟫_ℝ = 0 := hw.1
        rw [hw_split0, inner_sub_left, inner_add_right, inner_add_right, inner_add_right,
          inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
          inner_add_right, inner_add_right, he₀v, h00, h01, h02, h30, h31, h32] at hw0
        change 0 + ⟪e₀, w⟫_ℝ * (1 + 0) + ⟪e₂, w⟫_ℝ * 0 -
          (v₃ + ⟪e₀, w⟫_ℝ * (0 + 0) + ⟪e₂, w⟫_ℝ * 0) = 0 at hw0
        linarith only [hw0]
      set β := ⟪e₂, w⟫_ℝ; have hw_eq : w = w₀ + β • e₂ := by rw [hw_split0, hα_eq]
      have hw₀_2 : ⟪w₀, e₂⟫_ℝ = 0 := by
        dsimp only [w₀]; rw [real_inner_comm, inner_add_right, inner_smul_right, inner_add_right,
          he₂v, h20, h21]; ring
      have horth : ⟪w₀, β • e₂⟫_ℝ = 0 := by rw [inner_smul_right, hw₀_2, mul_zero]
      dsimp only
      rw [lpConvBt_apply w₀ w₀, lpConvBt_apply w w, hw_eq, lpConv_orth_add horth,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, h22]
      nlinarith only [sq_nonneg β]
    have h4 : lpConvB (lpConvProj u) (lpConvProj u) ≤ 4 * lpConvBt w₀ w₀ := by
      rw [hBv, hw₀_bt]
      nlinarith only [hR_nn, sq_nonneg (2 * v₁ + 4 * v₃), sq_nonneg v₁, sq_nonneg v₃]
    linarith only [hsInf_ge, h4]

private lemma lpConv_witness_setup :
    let V := LinearMap.range lpConvProj.toLinearMap; let W := LinearMap.ker lpConvProj.toLinearMap
    ¬ FiniteDimensional ℝ LpTwo ∧ lpConvProj.comp lpConvProj = lpConvProj ∧
      IsClosed (lpConvVt : Set LpTwo) ∧
      (∃ v ∈ V, ∃ w ∈ W, ⟪v, w⟫_ℝ ≠ 0) ∧ lpConvVt ≠ V ∧ (W ⊓ lpConvVt) ≠ ⊥ ∧ V ≤ W ⊔ lpConvVt ∧
      (∀ u v : LpTwo, lpConvB u v = lpConvB v u) ∧
      (∀ u v : LpTwo, lpConvBt u v = lpConvBt v u) ∧ lpConvBt ≠ lpConvB ∧
      IsCoercive (lpConvB.bilinearComp V.subtypeL V.subtypeL) ∧
      IsCoercive (lpConvBt.bilinearComp lpConvVt.subtypeL lpConvVt.subtypeL) := by
  let e₀ := lpConvBasis 0; let e₁ := lpConvBasis 1; let e₂ := lpConvBasis 2; let e₃ := lpConvBasis 3
  obtain ⟨h00, h01, h02, h03, h10, h11, _, _, h20, h21, h22, h23, h30, h31, h32, h33⟩ :=
    lpConv_basis_ips
  have hinf : ¬ FiniteDimensional ℝ LpTwo := fun hfd ↦ by
    have horth : Orthonormal ℝ lpConvBasis := by
      rw [orthonormal_iff_ite]; exact inner_lpConvBasis_self
    exact not_lt_of_ge (by simpa using horth.linearIndependent.cardinal_le_rank)
      (Module.rank_lt_aleph0 ℝ LpTwo)
  have hP : lpConvProj.comp lpConvProj = lpConvProj := ContinuousLinearMap.ext fun u ↦ by
    rw [ContinuousLinearMap.comp_apply, lpConvProj_apply, lpConvProj_apply]
    simp only [inner_sub_right, inner_add_right, inner_smul_right, h00, h01, h02, h20, h21, h22]
    module
  have he₁_V : e₁ ∈ LinearMap.range lpConvProj.toLinearMap :=
    ⟨e₁, by rw [ContinuousLinearMap.coe_coe, lpConvProj_apply, h01, h21]; simp [e₁]⟩
  have he₃_V : e₃ ∈ LinearMap.range lpConvProj.toLinearMap :=
    ⟨e₃, by rw [ContinuousLinearMap.coe_coe, lpConvProj_apply, h03, h23]; simp [e₃]⟩
  have he₀₁_W : e₀ + e₁ ∈ LinearMap.ker lpConvProj.toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, lpConvProj_apply, inner_add_right,
      inner_add_right, h00, h01, h20, h21]; module
  have he₂_W : e₂ ∈ LinearMap.ker lpConvProj.toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, lpConvProj_apply, h02, h22]; module
  refine ⟨hinf, hP, ContinuousLinearMap.isClosed_ker (innerSL ℝ (e₀ - e₃)),
    ⟨e₁, he₁_V, e₀ + e₁, he₀₁_W, by rw [inner_add_right, h10, h11]; norm_num⟩, ?_, ?_, ?_,
    fun u v ↦ by rw [lpConvB_apply, lpConvB_apply, real_inner_comm v u]; ring,
    fun u v ↦ by rw [lpConvBt_apply, lpConvBt_apply, real_inner_comm v u], ?_,
    ⟨1, one_pos, fun u ↦ (lpConv_coercive u).1⟩, ⟨1, one_pos, fun u ↦ (lpConv_coercive u).2⟩⟩
  · intro heq; have he₃_Vt : e₃ ∈ lpConvVt := heq.symm ▸ he₃_V
    rw [lpConvVt, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      inner_sub_left, h03, h33] at he₃_Vt; norm_num at he₃_Vt
  · intro hbot; have he₂_Vt : e₂ ∈ lpConvVt := by
      rw [lpConvVt, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        inner_sub_left, h02, h32]; norm_num
    have hmem : e₂ ∈ (⊥ : Submodule ℝ LpTwo) :=
      hbot ▸ (⟨he₂_W, he₂_Vt⟩ : e₂ ∈ LinearMap.ker lpConvProj.toLinearMap ⊓ lpConvVt)
    rw [Submodule.mem_bot] at hmem
    have hval := congr_arg (fun w : LpTwo ↦ w 2) hmem; simp [e₂, lpConvBasis] at hval
  · have htop : LinearMap.ker lpConvProj.toLinearMap ⊔ lpConvVt = ⊤ := by
      rw [eq_top_iff]; intro u _
      have hpair : ⟪e₀ - e₃, e₀ + e₁⟫_ℝ = 1 := by
        rw [inner_sub_left, inner_add_right, inner_add_right, h00, h01, h30, h31]; ring
      have hrem : u - ⟪e₀ - e₃, u⟫_ℝ • (e₀ + e₁) ∈ lpConvVt := by
        rw [lpConvVt, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
          inner_sub_right, inner_smul_right, hpair, mul_one, sub_self]
      rw [← add_sub_cancel (⟪e₀ - e₃, u⟫_ℝ • (e₀ + e₁)) u]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ he₀₁_W))
        (Submodule.mem_sup_right hrem)
    exact le_top.trans_eq htop.symm
  · intro heq; have h := congr_arg (fun F : LpTwo →L[ℝ] LpTwo →L[ℝ] ℝ ↦ F e₁ e₁) heq
    change lpConvBt e₁ e₁ = lpConvB e₁ e₁ at h; rw [lpConvBt_apply, lpConvB_apply, h11] at h
    norm_num at h

private lemma lpConv_step0_pos (hVt : IsClosed (lpConvVt : Set LpTwo))
    (hbt_symm : ∀ u v : LpTwo, lpConvBt u v = lpConvBt v u)
    (hbV : IsCoercive (lpConvB.bilinearComp
      (LinearMap.range lpConvProj.toLinearMap).subtypeL
      (LinearMap.range lpConvProj.toLinearMap).subtypeL))
    (hbt : IsCoercive (lpConvBt.bilinearComp lpConvVt.subtypeL lpConvVt.subtypeL)) :
    let x := pdpSeq lpConvProj lpConvVt 0 lpConvB lpConvBt hVt hbt (lpConvBasis 1)
    0 < lpConvB (x 1 - x 0) (x 1 - x 0) := by
  let e₀ := lpConvBasis 0; let e₁ := lpConvBasis 1; let e₂ := lpConvBasis 2; let e₃ := lpConvBasis 3
  obtain ⟨h00, h01, _, h03, h10, h11, h12, _, h20, h21, _, h23, h30, h31, _, h33⟩ :=
    lpConv_basis_ips
  have hdy₀ : pdpSurrogateDir lpConvProj lpConvVt 0 lpConvB lpConvBt hVt hbt e₁ =
      (-3 / 2 : ℝ) • e₁ + (3 / 4 : ℝ) • (e₀ + e₃) := by
    symm; refine (eq_pdpSurrogateDir_iff lpConvProj lpConvVt 0 lpConvB hbt_symm hVt hbt e₁ _).mp ?_
    have hmem : (-3 / 2 : ℝ) • e₁ + (3 / 4 : ℝ) • (e₀ + e₃) ∈ lpConvVt := by
      rw [lpConvVt, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        inner_sub_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_right, inner_add_right, inner_add_right,
        h01, h00, h03, h31, h30, h33]; ring
    refine ⟨hmem, ?_⟩
    rw [show (lpConvVt : Set LpTwo) = {w : LpTwo | w - 0 ∈ lpConvVt} by ext w; simp,
      show pdpSurrogateObj 0 lpConvB lpConvBt e₁ (pdpMultiplier lpConvProj 0 lpConvB e₁) =
        bilinQuadratic 0 (0 + lpConvB e₁ + pdpMultiplier lpConvProj 0 lpConvB e₁) lpConvBt from
        funext (pdpSurrogateObj_def 0 lpConvB lpConvBt e₁ _)]
    refine (isMinOn_bilinQuadratic_affine_iff 0
      (0 + lpConvB e₁ + pdpMultiplier lpConvProj 0 lpConvB e₁) hbt_symm (fun w hw ↦ by
        simpa [ContinuousLinearMap.bilinearComp_apply] using hbt.apply_self_nonneg ⟨w, hw⟩)
      (by simpa using hmem)).mpr fun v hv ↦ ?_
    have hv_eq : ⟪e₀, v⟫_ℝ = ⟪e₃, v⟫_ℝ := by
      have hv0 : ⟪e₀ - e₃, v⟫_ℝ = 0 := hv; rwa [inner_sub_left, sub_eq_zero] at hv0
    rw [grad_add_pdpMultiplier_eq_precomp, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.comp_apply, zero_add, lpConvB_apply, lpConvBt_apply, lpConvProj_apply]
    dsimp only [e₀, e₁, e₂, e₃] at h11 h10 h12 hv_eq ⊢
    simp only [inner_add_left, inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h11, h10, h12, hv_eq]; ring
  have hdx₀ : pdpPrimalDir lpConvProj lpConvVt 0 lpConvB lpConvBt hVt hbt e₁ =
      (-9 / 4 : ℝ) • e₁ + (3 / 4 : ℝ) • e₃ := by
    rw [pdpPrimalDir_def, hdy₀, map_add, map_smul, map_smul, map_add, lpConvProj_apply,
      lpConvProj_apply, lpConvProj_apply]
    dsimp only [e₀, e₁, e₂, e₃] at h01 h00 h03 h21 h20 h23 ⊢
    simp only [h01, h00, h03, h21, h20, h23]; module
  have hdx₀_ne : pdpPrimalDir lpConvProj lpConvVt 0 lpConvB lpConvBt hVt hbt e₁ ≠ 0 := fun h0 ↦ by
    have hv : ⟪e₃, pdpPrimalDir lpConvProj lpConvVt 0 lpConvB lpConvBt hVt hbt e₁⟫_ℝ = 0 := by
      rw [h0, inner_zero_right]
    rw [hdx₀, inner_add_right, inner_smul_right, inner_smul_right, h31, h33] at hv; norm_num at hv
  set dx := pdpPrimalDir lpConvProj lpConvVt 0 lpConvB lpConvBt hVt hbt e₁
  set ω := pdpLineStep lpConvProj lpConvVt 0 lpConvB lpConvBt hVt hbt e₁
  have hω_pos : 0 < ω := pdpLineStep_pos lpConvProj lpConvVt 0 hbV lpConvBt hVt hbt hdx₀_ne
  have hdiff : pdpSeq lpConvProj lpConvVt 0 lpConvB lpConvBt hVt hbt e₁ 1 -
      pdpSeq lpConvProj lpConvVt 0 lpConvB lpConvBt hVt hbt e₁ 0 = ω • dx := by
    rw [pdpSeq_zero, pdpSeq_succ, pdpSeq_zero, pdpStep_def]; abel
  dsimp only; rw [hdiff]; simp only [map_smul, smul_apply, smul_eq_mul]
  have hbdx_pos : 0 < lpConvB dx dx :=
    lt_of_lt_of_le (by have := norm_pos_iff.mpr hdx₀_ne; positivity) (lpConv_coercive dx).1
  positivity

/-- **Genuine infinite-dimensional Hilbert-space convergence witness** on `lp (fun _ : ℕ ↦ ℝ) 2`:
simultaneously instantiates all hypotheses of `\label{thm:speed}`,
`\eqref{eq:gradientSum}`, and `\label{terminationCriterion}` with an oblique idempotent projection,
`Vt ≠ range P`, `ker P ⊓ Vt ≠ ⊥`, `b ≠ bt`, `γ = 1 / 9`, `Γ = 4`, and contraction rate
`Θ = 35 / 37`. -/
theorem exists_quotientConvergence_lp_two_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (P : H →L[ℝ] H) (Vt : Submodule ℝ H) (ℓ₀ : StrongDual ℝ H) (b bt : H →L[ℝ] H →L[ℝ] ℝ)
      (hP : P.comp P = P) (hVt : IsClosed (Vt : Set H))
      (hbV : IsCoercive (b.bilinearComp
        (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
      (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : H),
      let V := LinearMap.range P.toLinearMap; let W := LinearMap.ker P.toLinearMap
      let xStar := pdpOpt V ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
      let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
      ¬ FiniteDimensional ℝ H ∧ (∃ v ∈ V, ∃ w ∈ W, ⟪v, w⟫_ℝ ≠ 0) ∧
      Vt ≠ V ∧ (W ⊓ Vt) ≠ ⊥ ∧ V ≤ W ⊔ Vt ∧ (∀ u v, b u v = b v u) ∧ (∀ u v, bt u v = bt v u) ∧
      bt ≠ b ∧ (∀ v ∈ V,
        (1 / 9 : ℝ) * sInf ((fun w : H ↦ bt w w) '' quotientSlice W Vt v) ≤ b v v ∧
          b v v ≤ (4 : ℝ) * sInf ((fun w : H ↦ bt w w) '' quotientSlice W Vt v)) ∧
      (∀ k : ℕ, Real.sqrt (b (x (k + 1) - xStar) (x (k + 1) - xStar)) ≤
          (35 / 37 : ℝ) * Real.sqrt (b (x k - xStar) (x k - xStar)) ∧
        Real.sqrt (b (x k - xStar) (x k - xStar)) ≤
          (35 / 37 : ℝ) ^ k * Real.sqrt (b (x₀ - xStar) (x₀ - xStar)) ∧
        quotEnergyNorm P b (W.mkQ (x k - xStar)) ≤
          (35 / 37 : ℝ) ^ k * quotEnergyNorm P b (W.mkQ (x₀ - xStar))) ∧
      0 < b (x 1 - x 0) (x 1 - x 0) ∧
      (∀ k : ℕ, 1 < k → pdpContractionEst P Vt ℓ₀ b bt hVt hbt x₀ 1 k ≤ 35 / 37) ∧
      (∀ k : ℕ, HasSum (fun i : ℕ ↦ b (x (k + i + 1) - x (k + i)) (x (k + i + 1) - x (k + i)))
        (b (xStar - x k) (xStar - x k))) ∧
      (∀ Λ_PDP : ℝ, 0 < Λ_PDP → ∃ k : ℕ, 1 ≤ k ∧
        pdpErrorEst P Vt ℓ₀ b bt hVt hbt x₀ k (35 / 37) ≤
          Λ_PDP * pdpInitLowerEst P Vt ℓ₀ b bt hVt hbt x₀ k ∧
        Real.sqrt (b (xStar - x k) (xStar - x k)) ≤
          Λ_PDP * Real.sqrt (b (xStar - x₀) (xStar - x₀))) := by
  dsimp only; let e₁ := lpConvBasis 1
  obtain ⟨hinf, hP, hVt, horth, hneV, hinf_ne, hsub, hb_symm, hbt_symm, hneB, hbV, hbt⟩ :=
    lpConv_witness_setup
  have hbound : ∀ v ∈ LinearMap.range lpConvProj.toLinearMap,
      (1 / 9 : ℝ) * sInf ((fun w : LpTwo ↦ lpConvBt w w) ''
          quotientSlice (LinearMap.ker lpConvProj.toLinearMap) lpConvVt v) ≤ lpConvB v v ∧
        lpConvB v v ≤ (4 : ℝ) * sInf ((fun w : LpTwo ↦ lpConvBt w w) ''
          quotientSlice (LinearMap.ker lpConvProj.toLinearMap) lpConvVt v) :=
    fun v hv ↦ lpConv_norm_equiv hP hv
  have hθ_eq : ((4 : ℝ) / (1 / 9 : ℝ) - 1) / ((4 : ℝ) / (1 / 9 : ℝ) + 1) = 35 / 37 := by norm_num
  have hstep0_pos := lpConv_step0_pos hVt hbt_symm hbV hbt
  refine ⟨lpConvProj, lpConvVt, 0, lpConvB, lpConvBt, hP, hVt, hbV, hbt, e₁, hinf, horth, hneV,
    hinf_ne, hsub, hb_symm, hbt_symm, hneB, hbound, fun k ↦ ?_, hstep0_pos, fun k hk ↦ ?_,
    fun k ↦ ?_, fun Λ_PDP hΛ ↦ ?_⟩
  · rw [← hθ_eq]; exact ⟨sqrt_bilin_pdpSeq_succ_sub_opt_le hP hVt hsub 0 hb_symm hbt_symm hbt
        (by norm_num) (by norm_num) hbound e₁ k,
      sqrt_bilin_pdpSeq_sub_opt_le hP hVt hsub 0 hb_symm hbt_symm hbt
        (by norm_num) (by norm_num) hbound e₁ k,
      quotEnergyNorm_pdpSeq_sub_opt_le hP hVt hsub 0 hb_symm hbt_symm hbt
        (by norm_num) (by norm_num) hbound e₁ k⟩
  · rw [← hθ_eq]; exact (pdpContractionEst_le hP hVt hsub 0 hb_symm hbt_symm hbt (by norm_num)
      (by norm_num) hbound e₁ le_rfl hk (by simpa using hstep0_pos)).2
  · exact hasSum_bilin_pdpSeq_stepDiff hP hVt hsub 0 hb_symm hbt_symm hbt
      (by norm_num) (by norm_num) hbound e₁ k
  · set x := pdpSeq lpConvProj lpConvVt 0 lpConvB lpConvBt hVt hbt e₁
    let C := ((35 / 37 : ℝ) / Real.sqrt (1 - (35 / 37 : ℝ) ^ 2))
    have hpow0 : Filter.Tendsto (fun n : ℕ ↦ C * (35 / 37 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C
    obtain ⟨n, hn⟩ := (hpow0.eventually (eventually_le_nhds hΛ)).exists
    have hstep_k : Real.sqrt (lpConvB (x (n + 1) - x n) (x (n + 1) - x n)) ≤
        (35 / 37 : ℝ) ^ n * Real.sqrt (lpConvB (x 1 - x 0) (x 1 - x 0)) := by
      have h := sqrt_bilin_pdpSeq_stepDiff_shift_le hP hVt hsub 0 hb_symm hbt_symm hbt
        (by norm_num) (by norm_num) hbound e₁ 0 n
      rw [hθ_eq] at h; simpa [x] using h
    have hlow_ge : Real.sqrt (lpConvB (x 1 - x 0) (x 1 - x 0)) ≤
        pdpInitLowerEst lpConvProj lpConvVt 0 lpConvB lpConvBt hVt hbt e₁ (n + 1) := by
      rw [pdpInitLowerEst_def]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i : ℕ ↦ lpConvB (x (i + 1) - x i)
        (x (i + 1) - x i)) (fun i hi ↦ bilin_pdpSeq_stepDiff_nonneg lpConvVt 0 hVt hbV hbt e₁ i)
        (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
    have hcrit : pdpErrorEst lpConvProj lpConvVt 0 lpConvB lpConvBt hVt hbt e₁ (n + 1) (35 / 37) ≤
        Λ_PDP * pdpInitLowerEst lpConvProj lpConvVt 0 lpConvB lpConvBt hVt hbt e₁ (n + 1) := by
      rw [pdpErrorEst_def, Nat.add_sub_cancel]
      calc C * Real.sqrt (lpConvB (x (n + 1) - x n) (x (n + 1) - x n))
          ≤ C * ((35 / 37 : ℝ) ^ n * Real.sqrt (lpConvB (x 1 - x 0) (x 1 - x 0))) :=
            mul_le_mul_of_nonneg_left hstep_k (by positivity)
        _ = (C * (35 / 37 : ℝ) ^ n) * Real.sqrt (lpConvB (x 1 - x 0) (x 1 - x 0)) := by ring
        _ ≤ Λ_PDP * Real.sqrt (lpConvB (x 1 - x 0) (x 1 - x 0)) :=
            mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)
        _ ≤ Λ_PDP * pdpInitLowerEst lpConvProj lpConvVt 0 lpConvB lpConvBt hVt hbt e₁ (n + 1) :=
            mul_le_mul_of_nonneg_left hlow_ge hΛ.le
    refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), hcrit,
      pdp_termination_criterion hP hVt hsub 0 hb_symm hbt_symm hbt (by norm_num) (by norm_num)
        hbound e₁ (Nat.succ_le_succ (Nat.zero_le n)) (by norm_num) (by norm_num) hΛ.le
        (fun i ↦ ?_) hcrit⟩
    have h := sqrt_bilin_pdpSeq_stepDiff_succ_le hP hVt hsub 0 hb_symm hbt_symm hbt
      (by norm_num) (by norm_num) hbound e₁ (n + i)
    rw [hθ_eq] at h
    rwa [show n + 1 + i + 1 = n + i + 2 by omega, show n + 1 + i - 1 = n + i by omega,
      show n + 1 + i = n + i + 1 by omega]

end InfiniteDimConvergenceWitness

end Papers.arxiv_2012_01848
