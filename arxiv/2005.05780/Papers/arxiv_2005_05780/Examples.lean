module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "On uniqueness of two
   meromorphic functions sharing three sets with finite weights", arXiv:2005.05780v1,
   https://arxiv.org/abs/2005.05780v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_05780.MainTheorem

import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sharpness Examples, Note 1.4, and Errata Counterexamples

This module formalizes Examples 1.1–1.5 and Note 1.4 from Section 1 of Ahamed's paper
(`arXiv:2005.05780v1`, `main.tex:155–175`), showing that none of the structural hypotheses of
`theorem_1_2` can be dropped or replaced by arbitrary sets, together with compiling
counterexamples witnessing the statement discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2005_05780.shareSetWithWeight_add_two_mul_neg_of_symm`: reflection sharing
  principle for `f(z) = h(z) + 2 s` and `g(z) = -h(z)`.
* `Papers.arxiv_2005_05780.example_1_1` (`Example 1.1`, `main.tex:155–157`): sharpness of
  `c ≠ -(b / (2 * n)) * δ ^ (n - 1)` for `(a, b, c, n) = (1, 3, -2, 3)`.
* `Papers.arxiv_2005_05780.example_1_2` (`Example 1.2`, `main.tex:159–161`): sharpness of
  `n ≥ 3` (degree-two failure `n = 2`).
* `Papers.arxiv_2005_05780.example_1_3` (`Example 1.3`, `main.tex:163–165`): sharpness of
  `b ≠ 0` (`b = 0`, `n = 3`, cube root of unity scaling `g = ω • f`).
* `Papers.arxiv_2005_05780.example_1_4` (`Example 1.4`, `main.tex:167–169`): non-uniqueness for
  `{z | z ^ 3 - 6 z ^ 2 + 11 z - 6 = 0} = {1, 2, 3}` paired with derivative roots
  `{(6 - √3)/3, (6 + √3)/3}` and `{∞}`.
* `Papers.arxiv_2005_05780.example_1_5` (`Example 1.5`, `main.tex:170–172`): non-uniqueness for
  `{z | z ^ 3 - 15 z ^ 2 + 74 z - 120 = 0} = {4, 5, 6}` paired with derivative roots
  `{(15 - √3)/3, (15 + √3)/3}` and `{∞}`.
* `Papers.arxiv_2005_05780.note_1_4` (`Note 1.4`, `main.tex:173–175`): infinite family
  `{m, m + 1, m + 2}` (`m : ℕ`) paired with its cubic derivative roots
  `{m + 1 - 1/√3, m + 1 + 1/√3}` and `{∞}`.
* `Papers.arxiv_2005_05780.errata_theorem_1_2_literal_tautology_counterexample`: disproof of the
  literal `E_f = E_f` wording on `S2, S3` in Theorem 1.1 and Corollary 1.1.
* `Papers.arxiv_2005_05780.errata_lem2_1_index_one_counterexample`: disproof of the `i = 1`,
  `j = 1` lower summation index in Lemma 2.1.
* `Papers.arxiv_2005_05780.errata_lem2_3_missing_S1_counterexample`: disproof of the literal
  statement of Lemma 2.3 without `ShareSetWithWeight f g (S1 a b n) 0`.
* `Papers.arxiv_2005_05780.errata_subcase_2221_algebraic_typos`: verification of the algebraic
  discrepancies in `(3.12)` and `(3.13)`–`(3.15)`
  (–) on `(a, b, c, n) = (1, 3, 1, 3)`.
* `Papers.arxiv_2005_05780.errata_example_1_roots`: verification of the three distinct roots
  `{-1, -1 + √3, -1 - √3}` of `z ^ 3 + 3 z ^ 2 - 2 = 0` in Example 1.1.

## Source correspondence

* `main.tex` (`arXiv:2005.05780v1`), lines 155–175 (Examples 1.1–1.5
  and Note 1.4), plus errata witnesses for lines 146–151, 155–157, 179–180, 186–191, and 219–221.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Asymptotics Filter Function MeromorphicOn Polynomial Real Set Topology ValueDistribution

namespace Papers.arxiv_2005_05780

/-! ### Section 1: Reflection and Scaling Sharing Lemmas -/

section SharingSymmetries

private lemma valueMultiplicity_add_const_coe (h : ℂ → ℂ) (c α z : ℂ) :
    valueMultiplicity (fun w ↦ h w + c) (α : WithTop ℂ) z =
      valueMultiplicity h ((α - c : ℂ) : WithTop ℂ) z := by
  simp only [valueMultiplicity_coe]
  have hfn : (fun w ↦ (h w + c) - α) = fun w ↦ h w - (α - c) := funext fun w ↦ by ring
  rw [hfn]

private lemma valueMultiplicity_const_mul_coe {ω : ℂ} (hω : ω ≠ 0) (f : ℂ → ℂ) (α z : ℂ) :
    valueMultiplicity (fun w ↦ ω * f w) (α : WithTop ℂ) z =
      valueMultiplicity f ((ω⁻¹ * α : ℂ) : WithTop ℂ) z := by
  simp only [valueMultiplicity_coe]
  have hfn : (fun w ↦ ω * f w - α) = fun w ↦ ω • (f w - ω⁻¹ * α) := funext fun w ↦ by
    simp [smul_eq_mul, mul_sub, mul_inv_cancel_left₀ hω]
  by_cases hm : MeromorphicOn (fun w ↦ f w - ω⁻¹ * α) univ
  · have hm' : MeromorphicOn (fun w ↦ ω • (f w - ω⁻¹ * α)) univ := hm.const_smul ω
    rw [hfn, divisor_apply hm' (mem_univ z), divisor_apply hm (mem_univ z)]
    have hord : meromorphicOrderAt (fun w ↦ ω • (f w - ω⁻¹ * α)) z =
        meromorphicOrderAt (fun w ↦ f w - ω⁻¹ * α) z :=
      meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt hω
    rw [hord]
  · have hm' : ¬ MeromorphicOn (fun w ↦ ω • (f w - ω⁻¹ * α)) univ := fun hn ↦ hm <| by
      have hback : MeromorphicOn (fun w ↦ ω⁻¹ • (ω • (f w - ω⁻¹ * α))) univ := hn.const_smul ω⁻¹
      have heq : (fun w ↦ ω⁻¹ • (ω • (f w - ω⁻¹ * α))) = fun w ↦ f w - ω⁻¹ * α :=
        funext fun w ↦ inv_smul_smul₀ hω _
      rwa [heq] at hback
    rw [hfn, divisor_eq_zero_of_not_meromorphicOn hm', divisor_eq_zero_of_not_meromorphicOn hm]

private lemma valueMultiplicity_neg_coe (h : ℂ → ℂ) (α z : ℂ) :
    valueMultiplicity (fun w ↦ -h w) (α : WithTop ℂ) z =
      valueMultiplicity h ((-α : ℂ) : WithTop ℂ) z := by
  have h1 := valueMultiplicity_const_mul_coe (neg_ne_zero.mpr one_ne_zero) h α z
  have hfn : (fun w ↦ (-1 : ℂ) * h w) = fun w ↦ -h w := funext fun w ↦ by ring
  have hval : ((-1 : ℂ)⁻¹ * α : ℂ) = -α := by ring
  rwa [hfn, hval] at h1

private lemma poleMultiplicity_add_const {h : ℂ → ℂ} (hh : Meromorphic h) (c z : ℂ) :
    poleMultiplicity (fun w ↦ h w + c) z = poleMultiplicity h z := by
  have hhc : Meromorphic (fun w ↦ h w + c) := hh.add (Meromorphic.const c)
  by_cases hp : 0 < poleMultiplicity h z
  · have hord : meromorphicOrderAt h z = (-(poleMultiplicity h z : ℤ) : WithTop ℤ) := by
      have hp' := hp
      rw [poleMultiplicity_def, divisor_apply hh.meromorphicOn (mem_univ z)] at hp' ⊢
      cases ho : meromorphicOrderAt h z with
      | top => simp [ho] at hp'
      | coe k =>
        rw [ho] at hp'
        rw [WithTop.untop₀_coe] at hp' ⊢
        exact_mod_cast (by omega : k = -((-k).toNat : ℤ))
    have hlt : meromorphicOrderAt h z < meromorphicOrderAt (fun _ : ℂ ↦ c) z := by
      rw [hord]
      exact (WithTop.coe_lt_coe.mpr (by omega : -(poleMultiplicity h z : ℤ) < 0)).trans_le
        analyticAt_const.meromorphicOrderAt_nonneg
    have hadd : meromorphicOrderAt (fun w ↦ h w + c) z =
        (-(poleMultiplicity h z : ℤ) : WithTop ℤ) := by
      change meromorphicOrderAt (h + fun _ ↦ c) z = _
      exact (meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const c z) hlt).trans hord
    rw [poleMultiplicity_def, divisor_apply hhc.meromorphicOn (mem_univ z)]
    change (-(meromorphicOrderAt (fun w ↦ h w + c) z).untop₀).toNat = poleMultiplicity h z
    rw [hadd]
    have huntop : ((-(poleMultiplicity h z : ℤ) : WithTop ℤ)).untop₀ =
        -(poleMultiplicity h z : ℤ) := WithTop.untop₀_coe _
    rw [huntop]
    omega
  · have hp0 : poleMultiplicity h z = 0 := Nat.eq_zero_of_not_pos hp
    have hnn : 0 ≤ meromorphicOrderAt h z := by
      rw [poleMultiplicity_def, divisor_apply hh.meromorphicOn (mem_univ z)] at hp0
      cases ho : meromorphicOrderAt h z with
      | top => exact le_top
      | coe k => rw [ho, WithTop.untop₀_coe] at hp0; exact WithTop.coe_le_coe.mpr (by omega)
    have hadd_nn : 0 ≤ meromorphicOrderAt (fun w ↦ h w + c) z :=
      (le_min hnn analyticAt_const.meromorphicOrderAt_nonneg).trans
        (meromorphicOrderAt_add (hh z) (MeromorphicAt.const c z))
    rw [hp0, poleMultiplicity_def, divisor_apply hhc.meromorphicOn (mem_univ z)]
    change (-(meromorphicOrderAt (fun w ↦ h w + c) z).untop₀).toNat = 0
    cases ho : meromorphicOrderAt (fun w ↦ h w + c) z with
    | top => simp
    | coe k =>
      have hk0 : 0 ≤ k := WithTop.coe_le_coe.mp (ho ▸ hadd_nn)
      rw [WithTop.untop₀_coe]; omega

private lemma poleMultiplicity_const_mul {ω : ℂ} (hω : ω ≠ 0) {f : ℂ → ℂ} (hf : Meromorphic f)
    (z : ℂ) : poleMultiplicity (fun w ↦ ω * f w) z = poleMultiplicity f z := by
  have hωf : Meromorphic (fun w ↦ ω * f w) := (Meromorphic.const ω).fun_mul hf
  rw [poleMultiplicity_def, poleMultiplicity_def,
    divisor_apply hωf.meromorphicOn (mem_univ z),
    divisor_apply hf.meromorphicOn (mem_univ z)]
  have hord : meromorphicOrderAt (fun w ↦ ω * f w) z = meromorphicOrderAt f z := by
    simpa [smul_eq_mul] using
      (meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt (f := f) (x := z) hω)
  change (-(meromorphicOrderAt (fun w ↦ ω * f w) z).untop₀).toNat =
    (-(meromorphicOrderAt f z).untop₀).toNat
  rw [hord]

private lemma poleMultiplicity_neg {h : ℂ → ℂ} (hh : Meromorphic h) (z : ℂ) :
    poleMultiplicity (fun w ↦ -h w) z = poleMultiplicity h z := by
  have h1 := poleMultiplicity_const_mul (neg_ne_zero.mpr one_ne_zero) hh z
  have hfn : (fun w ↦ (-1 : ℂ) * h w) = fun w ↦ -h w := funext fun w ↦ by ring
  rwa [hfn] at h1

private lemma shareSetWithWeight_of_bijective_rel {u v : ℂ → ℂ} {S : Set (WithTop ℂ)}
    (htop : ⊤ ∉ S)
    (h1 : ∀ (z : ℂ) (α : ℂ), (α : WithTop ℂ) ∈ S → ∃ β : ℂ, (β : WithTop ℂ) ∈ S ∧
      valueMultiplicity u (α : WithTop ℂ) z = valueMultiplicity v (β : WithTop ℂ) z)
    (h2 : ∀ (z : ℂ) (α : ℂ), (α : WithTop ℂ) ∈ S → ∃ β : ℂ, (β : WithTop ℂ) ∈ S ∧
      valueMultiplicity v (α : WithTop ℂ) z = valueMultiplicity u (β : WithTop ℂ) z)
    (k : ℕ∞) : ValueDistribution.ShareSetWithWeight u v S k := by
  rw [shareSetWithWeight_def]
  ext ⟨z, j⟩
  simp only [mem_weightedSetPreimage, mem_weightedPreimage]
  constructor
  · rintro ⟨a, haS, hj1, hjmin⟩
    cases a with
    | top => exact absurd haS htop
    | coe α =>
      obtain ⟨β, hβS, heq⟩ := h1 z α haS
      exact ⟨(β : WithTop ℂ), hβS, hj1, heq ▸ hjmin⟩
  · rintro ⟨a, haS, hj1, hjmin⟩
    cases a with
    | top => exact absurd haS htop
    | coe α =>
      obtain ⟨β, hβS, heq⟩ := h2 z α haS
      exact ⟨(β : WithTop ℂ), hβS, hj1, heq ▸ hjmin⟩

/-- Reflection sharing principle: if `S ⊆ ℂ` (embedded in `WithTop ℂ`) is invariant under
`α ↦ 2 * s - α`, then for any meromorphic non-constant `h : ℂ → ℂ`, the reflected pair
`f(z) = h(z) + 2 * s` and `g(z) = -h(z)` are meromorphic, non-codiscretely-constant, distinct
codiscretely, and share both `S` and `S3 = {∞}` with every weight `k : ℕ∞` (hence CM). -/
theorem shareSetWithWeight_add_two_mul_neg_of_symm (s : ℂ) {S : Set (WithTop ℂ)} (htop : ⊤ ∉ S)
    (hsym : ∀ α : ℂ, (α : WithTop ℂ) ∈ S → ((2 * s - α : ℂ) : WithTop ℂ) ∈ S)
    {h : ℂ → ℂ} (hh : Meromorphic h) (hnh : ¬ ∃ w : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    Meromorphic (fun z ↦ h z + 2 * s) ∧
    Meromorphic (fun z ↦ -h z) ∧
    (¬ ∃ w : ℂ, (fun z ↦ h z + 2 * s) =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧
    (¬ ∃ w : ℂ, (fun z ↦ -h z) =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧
    (∀ k : ℕ∞, ValueDistribution.ShareSetWithWeight
      (fun z ↦ h z + 2 * s) (fun z ↦ -h z) S k) ∧
    (∀ k : ℕ∞, ValueDistribution.ShareSetWithWeight
      (fun z ↦ h z + 2 * s) (fun z ↦ -h z) S3 k) ∧
    ¬ ((fun z ↦ h z + 2 * s) =ᶠ[codiscrete ℂ] fun z ↦ -h z) := by
  have hf : Meromorphic (fun z ↦ h z + 2 * s) := hh.add (Meromorphic.const (2 * s))
  have hg : Meromorphic (fun z ↦ -h z) := hh.neg
  have hnf : ¬ ∃ w : ℂ, (fun z ↦ h z + 2 * s) =ᶠ[codiscrete ℂ] fun _ ↦ w := by
    rintro ⟨w, hw⟩
    exact hnh ⟨w - 2 * s, hw.mono fun z hz ↦ by dsimp only at hz ⊢; linear_combination hz⟩
  have hng : ¬ ∃ w : ℂ, (fun z ↦ -h z) =ᶠ[codiscrete ℂ] fun _ ↦ w := by
    rintro ⟨w, hw⟩
    exact hnh ⟨-w, hw.mono fun z hz ↦ by dsimp only at hz ⊢; linear_combination -hz⟩
  have hneq : ¬ ((fun z ↦ h z + 2 * s) =ᶠ[codiscrete ℂ] fun z ↦ -h z) := fun heq ↦
    hnh ⟨-s, heq.mono fun z hz ↦ by dsimp only at hz ⊢; linear_combination (1 / 2 : ℂ) * hz⟩
  have hS : ∀ k : ℕ∞, ShareSetWithWeight (fun z ↦ h z + 2 * s) (fun z ↦ -h z) S k := fun k ↦
    shareSetWithWeight_of_bijective_rel htop
      (fun z α hα ↦ ⟨2 * s - α, hsym α hα, by
        rw [valueMultiplicity_add_const_coe, valueMultiplicity_neg_coe]
        congr 2; ring⟩)
      (fun z α hα ↦ ⟨2 * s - α, hsym α hα, by
        rw [valueMultiplicity_neg_coe, valueMultiplicity_add_const_coe]
        congr 2; ring⟩) k
  have hS3 : ∀ k : ℕ∞, ShareSetWithWeight (fun z ↦ h z + 2 * s) (fun z ↦ -h z) S3 k := fun k ↦ by
    rw [shareSetWithWeight_S3_iff, shareValueWithWeight_iff]
    intro z
    simp only [valueMultiplicity_top, ← poleMultiplicity_def,
      poleMultiplicity_add_const hh (2 * s) z, poleMultiplicity_neg hh z]
  exact ⟨hf, hg, hnf, hng, hS, hS3, hneq⟩

end SharingSymmetries

/-! ### Section 2: Sharpness Examples 1.1–1.5 and Note 1.4 (`main.tex:155–175`) -/

section SharpnessExamples

/-- Sharpness of `c ≠ -(b / (2 * n)) * δ ^ (n - 1)`: when `(a, b, c, n) = (1, 3, -2, 3)`,
`c = -(b / (2 * n)) * δ ^ (n - 1) = -2`, `polyP 1 3 (-2) 3` is separable, `S1 = {0, -2}`, and
`S2 = {-1, -1 + √3, -1 - √3}`. For every non-codiscretely-constant meromorphic `φ`,
`f(z) = φ(z) - 2` and `g(z) = -φ(z)` share `S1, S2, S3` with weights `(0, 3, 1)`, yet
`f ≠ᶠ[codiscrete ℂ] g`. -/
theorem example_1_1 {φ : ℂ → ℂ} (hφ : Meromorphic φ)
    (hnφ : ¬ ∃ w : ℂ, φ =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    ((-2 : ℂ) = -((3 : ℂ) / (2 * (3 : ℕ))) * (deltaParam 1 3 3) ^ (3 - 1)) ∧
    (polyP 1 3 (-2) 3).Separable ∧
    S1 1 3 3 = {(0 : WithTop ℂ), ((-2 : ℂ) : WithTop ℂ)} ∧
    S2 1 3 (-2) 3 = {((-1 : ℂ) : WithTop ℂ), ((-1 + (Real.sqrt 3 : ℂ) : ℂ) : WithTop ℂ),
      ((-1 - (Real.sqrt 3 : ℂ) : ℂ) : WithTop ℂ)} ∧
    ValueDistribution.ShareSetWithWeight (fun z ↦ φ z - 2) (fun z ↦ -φ z) (S1 1 3 3) 0 ∧
    ValueDistribution.ShareSetWithWeight (fun z ↦ φ z - 2) (fun z ↦ -φ z) (S2 1 3 (-2) 3) 3 ∧
    ValueDistribution.ShareSetWithWeight (fun z ↦ φ z - 2) (fun z ↦ -φ z) S3 1 ∧
    ¬ ((fun z ↦ φ z - 2) =ᶠ[codiscrete ℂ] fun z ↦ -φ z) := by
  have hc_eq : (-2 : ℂ) = -((3 : ℂ) / (2 * (3 : ℕ))) * (deltaParam 1 3 3) ^ (3 - 1) := by
    rw [deltaParam_deg_three]; push_cast; norm_num
  have hsep : (polyP 1 3 (-2) 3).Separable := by
    rw [polyP_separable_iff_forall_eval_derivative_ne_zero one_ne_zero 3 (-2) (by omega)]
    intro z hz hdz
    rw [polyP_derivative_eq one_ne_zero 3 (-2) (by omega), deltaParam_deg_three] at hdz
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub] at hdz
    rw [polyP_eval] at hz
    rcases mul_eq_zero.mp hdz with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · norm_num at h1a
      · have hz0 : z = 0 := eq_zero_of_pow_eq_zero h1b
        rw [hz0] at hz; norm_num at hz
    · have hz2 : z = -2 := by linear_combination h2
      rw [hz2] at hz; norm_num at hz
  have hS1 : S1 1 3 3 = {(0 : WithTop ℂ), ((-2 : ℂ) : WithTop ℂ)} := by
    rw [S1_def, deltaParam_deg_three]; norm_num
  have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hS2 : S2 1 3 (-2) 3 = {((-1 : ℂ) : WithTop ℂ),
      ((-1 + (Real.sqrt 3 : ℂ) : ℂ) : WithTop ℂ),
      ((-1 - (Real.sqrt 3 : ℂ) : ℂ) : WithTop ℂ)} := by
    ext w
    cases w with
    | top =>
      simp only [S2_def, Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
        WithTop.top_ne_coe, false_and, exists_false, or_self]
    | coe z =>
      simp only [S2_def, Set.mem_ofPred_eq, WithTop.coe_inj,
        mem_insert_iff, mem_singleton_iff]
      have hfac : 1 * z ^ 3 + 3 * z ^ (3 - 1) + (-2 : ℂ) =
          (z - (-1)) * (z - (-1 + (Real.sqrt 3 : ℂ))) * (z - (-1 - (Real.sqrt 3 : ℂ))) := by
        calc 1 * z ^ 3 + 3 * z ^ 2 + (-2 : ℂ)
          _ = (z + 1) * ((z + 1) ^ 2 - 3) := by ring
          _ = (z + 1) * ((z + 1) ^ 2 - ((Real.sqrt 3 : ℂ)) ^ 2) := by rw [hsq3]
          _ = (z - (-1)) * (z - (-1 + (Real.sqrt 3 : ℂ))) *
                (z - (-1 - (Real.sqrt 3 : ℂ))) := by ring
      constructor
      · rintro ⟨_, rfl, hz⟩
        rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero] at hz
        tauto
      · intro hz
        refine ⟨z, rfl, ?_⟩
        rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
        tauto
  have htop_S1 : (⊤ : WithTop ℂ) ∉ S1 1 3 3 := by
    rw [mem_S1_iff]; simp
  have htop_S2 : (⊤ : WithTop ℂ) ∉ S2 1 3 (-2) 3 := by
    rw [mem_S2_iff]; rintro ⟨z, hz, _⟩; exact WithTop.top_ne_coe hz
  have hsym1 := shareSetWithWeight_add_two_mul_neg_of_symm (-1) (S := S1 1 3 3)
    htop_S1 (fun α hα ↦ by
      rw [mem_S1_iff, deltaParam_deg_three] at hα ⊢
      have hα' : α = 0 ∨ α = -2 := by
        rcases hα with h0 | hd
        · exact Or.inl (WithTop.coe_eq_coe.mp (h0.trans WithTop.coe_zero.symm))
        · exact Or.inr (by have := WithTop.coe_eq_coe.mp hd; linear_combination this)
      rcases hα' with rfl | rfl
      · right; congr 1; norm_num
      · left; rw [← WithTop.coe_zero]; congr 1; norm_num) hφ hnφ
  have hsym2 := shareSetWithWeight_add_two_mul_neg_of_symm (-1) (S := S2 1 3 (-2) 3)
    htop_S2 (fun α hα ↦ by
      rcases (mem_S2_iff _ _ _ _ _).mp hα with ⟨_, heq, hα0⟩
      rw [← WithTop.coe_eq_coe.mp heq] at hα0
      rw [mem_S2_iff]
      refine ⟨2 * (-1) - α, rfl, ?_⟩
      change 1 * (2 * (-1) - α) ^ 3 + 3 * (2 * (-1) - α) ^ 2 + (-2 : ℂ) = 0
      change 1 * α ^ 3 + 3 * α ^ 2 + (-2 : ℂ) = 0 at hα0
      linear_combination -hα0) hφ hnφ
  have hfn : (fun z ↦ φ z - 2) = fun z ↦ φ z + 2 * (-1 : ℂ) := funext fun z ↦ by ring
  rw [hfn]
  exact ⟨hc_eq, hsep, hS1, hS2, hsym1.2.2.2.2.1 0, hsym2.2.2.2.2.1 3, hsym1.2.2.2.2.2.1 1,
    hsym1.2.2.2.2.2.2⟩

/-- Sharpness of `n ≥ 3`: for degree `n = 2` with `a ≠ 0` and any `b, c : ℂ`,
`deltaParam a b 2 = -b / (2 * a)` is the sole root of `(polyP a b c 2).derivative = 2 a X + b`,
and for every non-codiscretely-constant meromorphic `h`, `f(z) = h(z) - b / a` and `g(z) = -h(z)`
share `{-b / (2 * a)}`, `S2 a b c 2 = {z | a z ^ 2 + b z + c = 0}`, and `S3 = {∞}` with every
weight `k : ℕ∞`, yet `f ≠ᶠ[codiscrete ℂ] g`. -/
theorem example_1_2 {a : ℂ} (ha : a ≠ 0) (b c : ℂ)
    {h : ℂ → ℂ} (hh : Meromorphic h) (hnh : ¬ ∃ w : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    deltaParam a b 2 = -b / (2 * a) ∧
    (∀ k : ℕ∞, ValueDistribution.ShareSetWithWeight (fun z ↦ h z - b / a) (fun z ↦ -h z)
      ({((-b / (2 * a) : ℂ) : WithTop ℂ)} : Set (WithTop ℂ)) k) ∧
    (∀ k : ℕ∞, ValueDistribution.ShareSetWithWeight (fun z ↦ h z - b / a) (fun z ↦ -h z)
      (S2 a b c 2) k) ∧
    (∀ k : ℕ∞, ValueDistribution.ShareSetWithWeight (fun z ↦ h z - b / a) (fun z ↦ -h z) S3 k) ∧
    ¬ ((fun z ↦ h z - b / a) =ᶠ[codiscrete ℂ] fun z ↦ -h z) := by
  have hdel : deltaParam a b 2 = -b / (2 * a) := by
    rw [deltaParam_def]; push_cast; ring
  have hfn : (fun z ↦ h z - b / a) = fun z ↦ h z + 2 * (-b / (2 * a)) := funext fun z ↦ by ring
  have hsym1 := shareSetWithWeight_add_two_mul_neg_of_symm (-b / (2 * a))
    (S := ({((-b / (2 * a) : ℂ) : WithTop ℂ)} : Set (WithTop ℂ)))
    (by simp)
    (fun α hα ↦ by
      simp only [mem_singleton_iff, WithTop.coe_inj] at hα ⊢
      rw [hα]; ring) hh hnh
  have htop_S2 : (⊤ : WithTop ℂ) ∉ S2 a b c 2 := by
    rw [mem_S2_iff]; rintro ⟨z, hz, _⟩; exact WithTop.top_ne_coe hz
  have hsym2 := shareSetWithWeight_add_two_mul_neg_of_symm (-b / (2 * a))
    (S := S2 a b c 2) htop_S2
    (fun α hα ↦ by
      rcases (mem_S2_iff _ _ _ _ _).mp hα with ⟨_, heq, hα0⟩
      rw [← WithTop.coe_eq_coe.mp heq] at hα0
      rw [mem_S2_iff]
      refine ⟨2 * (-b / (2 * a)) - α, rfl, ?_⟩
      have hident : a * (2 * (-b / (2 * a)) - α) ^ 2 + b * (2 * (-b / (2 * a)) - α) ^ (2 - 1) +
          c = a * α ^ 2 + b * α ^ (2 - 1) + c := by
        change a * (2 * (-b / (2 * a)) - α) ^ 2 + b * (2 * (-b / (2 * a)) - α) ^ 1 + c =
          a * α ^ 2 + b * α ^ 1 + c
        field_simp [ha]; ring
      exact hident.trans hα0) hh hnh
  rw [hfn]
  exact ⟨hdel, hsym1.2.2.2.2.1, hsym2.2.2.2.2.1, hsym1.2.2.2.2.2.1, hsym1.2.2.2.2.2.2⟩

/-- Sharpness of `b ≠ 0`: when `b = 0` and `a, c ≠ 0` (`n = 3`), `S1 a 0 3 = {0}` and
`S2 a 0 c 3 = {z | a z ^ 3 + c = 0}` (separable). For any cube root of unity `ω` (`ω ^ 3 = 1`,
`ω ≠ 1`) and any non-codiscretely-constant meromorphic `f`, `g(z) = ω * f(z)` shares `S1 a 0 3`,
`S2 a 0 c 3`, and `S3` with weights `(0, 3, 1)`, yet `f ≠ᶠ[codiscrete ℂ] g`. -/
theorem example_1_3 {a c ω : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1)
    {f : ℂ → ℂ} (hf : Meromorphic f) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    S1 a 0 3 = {(0 : WithTop ℂ)} ∧
    (polyP a 0 c 3).Separable ∧
    ValueDistribution.ShareSetWithWeight f (fun z ↦ ω * f z) (S1 a 0 3) 0 ∧
    ValueDistribution.ShareSetWithWeight f (fun z ↦ ω * f z) (S2 a 0 c 3) 3 ∧
    ValueDistribution.ShareSetWithWeight f (fun z ↦ ω * f z) S3 1 ∧
    ¬ (f =ᶠ[codiscrete ℂ] fun z ↦ ω * f z) := by
  have hω0 : ω ≠ 0 := fun h0 ↦ by rw [h0] at hω3; norm_num at hω3
  have hS1 : S1 a 0 3 = {(0 : WithTop ℂ)} := by
    rw [S1_def, deltaParam_deg_three]; simp
  have hsep : (polyP a 0 c 3).Separable := by
    rw [polyP_separable_iff_forall_eval_derivative_ne_zero ha 0 c (by omega)]
    intro z hz hdz
    rw [polyP_derivative_eq ha 0 c (by omega), deltaParam_deg_three] at hdz
    simp only [mul_zero, zero_div, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, sub_zero] at hdz
    rcases mul_eq_zero.mp hdz with h1 | hz0
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact absurd h1a (mul_ne_zero (by norm_num) ha)
      · have hz' : z = 0 := eq_zero_of_pow_eq_zero h1b
        rw [hz', polyP_eval_zero a 0 c (by omega)] at hz
        exact hc hz
    · rw [hz0, polyP_eval_zero a 0 c (by omega)] at hz
      exact hc hz
  have hsh1 : ShareSetWithWeight f (fun z ↦ ω * f z) (S1 a 0 3) 0 := by
    rw [hS1, shareSetWithWeight_singleton, shareValueWithWeight_iff]
    intro z
    have h0 := valueMultiplicity_const_mul_coe hω0 f 0 z
    simp only [WithTop.coe_zero, mul_zero] at h0
    rw [h0]
  have htop_S2 : (⊤ : WithTop ℂ) ∉ S2 a 0 c 3 := by
    rw [mem_S2_iff]; rintro ⟨z, hz, _⟩; exact WithTop.top_ne_coe hz
  have hinv : ω⁻¹ ^ 3 = 1 := by rw [inv_pow, hω3, inv_one]
  have hsh2 : ShareSetWithWeight f (fun z ↦ ω * f z) (S2 a 0 c 3) 3 :=
    shareSetWithWeight_of_bijective_rel htop_S2
      (fun z α hα ↦ ⟨ω * α, by
        rcases (mem_S2_iff _ _ _ _ _).mp hα with ⟨_, heq, hα0⟩
        rw [← WithTop.coe_eq_coe.mp heq] at hα0
        rw [mem_S2_iff]
        refine ⟨ω * α, rfl, ?_⟩
        calc a * (ω * α) ^ 3 + 0 * (ω * α) ^ (3 - 1) + c
          _ = a * (ω ^ 3 * α ^ 3) + c := by ring
          _ = a * α ^ 3 + 0 * α ^ (3 - 1) + c := by rw [hω3]; ring
          _ = 0 := hα0,
        by
          have hvm := valueMultiplicity_const_mul_coe hω0 f (ω * α) z
          rw [inv_mul_cancel_left₀ hω0] at hvm
          exact hvm.symm⟩)
      (fun z α hα ↦ ⟨ω⁻¹ * α, by
        rcases (mem_S2_iff _ _ _ _ _).mp hα with ⟨_, heq, hα0⟩
        rw [← WithTop.coe_eq_coe.mp heq] at hα0
        rw [mem_S2_iff]
        refine ⟨ω⁻¹ * α, rfl, ?_⟩
        calc a * (ω⁻¹ * α) ^ 3 + 0 * (ω⁻¹ * α) ^ (3 - 1) + c
          _ = a * (ω⁻¹ ^ 3 * α ^ 3) + c := by ring
          _ = a * α ^ 3 + 0 * α ^ (3 - 1) + c := by rw [hinv]; ring
          _ = 0 := hα0,
        valueMultiplicity_const_mul_coe hω0 f α z⟩) 3
  have hsh3 : ShareSetWithWeight f (fun z ↦ ω * f z) S3 1 := by
    rw [shareSetWithWeight_S3_iff, shareValueWithWeight_iff]
    intro z
    simp only [valueMultiplicity_top, ← poleMultiplicity_def, poleMultiplicity_const_mul hω0 hf z]
  have hneq : ¬ (f =ᶠ[codiscrete ℂ] fun z ↦ ω * f z) := fun heq ↦
    hnf ⟨0, heq.mono fun z hz ↦ by
      dsimp only at hz ⊢
      have hsub : (1 - ω) * f z = 0 := by linear_combination hz
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hω1.symm)⟩
  exact ⟨hS1, hsep, hsh1, hsh2, hsh3, hneq⟩

/-- Infinite cubic family of non-uniqueness examples: for every `m : ℕ`, let
`S_cubic = {m, m + 1, m + 2}` be the root set of `(X - m) * (X - (m + 1)) * (X - (m + 2))` and
`S_crit = {m + 1 - 1 / √3, m + 1 + 1 / √3}` be the root set of its derivative. Then for every
non-codiscretely-constant meromorphic `h`, `f(z) = h(z) + 2 * (m + 1)` and `g(z) = -h(z)` share
`S_crit`, `S_cubic`, and `S3` with weights `(0, 3, 1)`, while `f ≠ᶠ[codiscrete ℂ] g`. -/
theorem note_1_4 (m : ℕ) {h : ℂ → ℂ} (hh : Meromorphic h)
    (hnh : ¬ ∃ w : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    let P_m : Polynomial ℂ :=
      (Polynomial.X - Polynomial.C (m : ℂ)) *
      (Polynomial.X - Polynomial.C ((m : ℂ) + 1)) *
      (Polynomial.X - Polynomial.C ((m : ℂ) + 2))
    let S_crit : Set (WithTop ℂ) :=
      {(((m : ℂ) + 1 - 1 / (Real.sqrt 3 : ℂ) : ℂ) : WithTop ℂ),
       (((m : ℂ) + 1 + 1 / (Real.sqrt 3 : ℂ) : ℂ) : WithTop ℂ)}
    let S_cubic : Set (WithTop ℂ) :=
      {((m : ℂ) : WithTop ℂ), (((m : ℂ) + 1 : ℂ) : WithTop ℂ),
       (((m : ℂ) + 2 : ℂ) : WithTop ℂ)}
    ({w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ P_m.eval z = 0} = S_cubic) ∧
    ({w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ P_m.derivative.eval z = 0} = S_crit) ∧
    ValueDistribution.ShareSetWithWeight
      (fun z ↦ h z + 2 * ((m : ℂ) + 1)) (fun z ↦ -h z) S_crit 0 ∧
    ValueDistribution.ShareSetWithWeight
      (fun z ↦ h z + 2 * ((m : ℂ) + 1)) (fun z ↦ -h z) S_cubic 3 ∧
    ValueDistribution.ShareSetWithWeight
      (fun z ↦ h z + 2 * ((m : ℂ) + 1)) (fun z ↦ -h z) S3 1 ∧
    ¬ ((fun z ↦ h z + 2 * ((m : ℂ) + 1)) =ᶠ[codiscrete ℂ] fun z ↦ -h z) := by
  dsimp only
  set P_m : Polynomial ℂ :=
    (Polynomial.X - Polynomial.C (m : ℂ)) *
    (Polynomial.X - Polynomial.C ((m : ℂ) + 1)) *
    (Polynomial.X - Polynomial.C ((m : ℂ) + 2))
  set S_crit : Set (WithTop ℂ) :=
    {(((m : ℂ) + 1 - 1 / (Real.sqrt 3 : ℂ) : ℂ) : WithTop ℂ),
     (((m : ℂ) + 1 + 1 / (Real.sqrt 3 : ℂ) : ℂ) : WithTop ℂ)}
  set S_cubic : Set (WithTop ℂ) :=
    {((m : ℂ) : WithTop ℂ), (((m : ℂ) + 1 : ℂ) : WithTop ℂ),
     (((m : ℂ) + 2 : ℂ) : WithTop ℂ)}
  have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have htop_crit : (⊤ : WithTop ℂ) ∉ S_crit := by
    simp only [S_crit, mem_insert_iff, mem_singleton_iff, WithTop.top_ne_coe, or_self,
      not_false_eq_true]
  have htop_cub : (⊤ : WithTop ℂ) ∉ S_cubic := by
    simp only [S_cubic, mem_insert_iff, mem_singleton_iff, WithTop.top_ne_coe, or_self,
      not_false_eq_true]
  have hroots_P : {w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ P_m.eval z = 0} = S_cubic := by
    ext w
    cases w with
    | top =>
      simp only [Set.mem_ofPred_eq, WithTop.top_ne_coe, false_and, exists_false, htop_cub]
    | coe z =>
      simp only [P_m, S_cubic, Set.mem_ofPred_eq, WithTop.coe_inj,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨_, rfl, hz'⟩
        tauto
      · intro hz
        refine ⟨z, rfl, ?_⟩
        tauto
  have hderiv_P : P_m.derivative =
      Polynomial.C 3 * (Polynomial.X - Polynomial.C ((m : ℂ) + 1)) ^ 2 - Polynomial.C 1 := by
    have hP_exp : P_m = (Polynomial.X - Polynomial.C ((m : ℂ) + 1)) ^ 3 -
        (Polynomial.X - Polynomial.C ((m : ℂ) + 1)) := Polynomial.funext fun z ↦ by
      simp only [P_m, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [hP_exp]
    have hd : ((Polynomial.X - Polynomial.C ((m : ℂ) + 1)) ^ 3 -
        (Polynomial.X - Polynomial.C ((m : ℂ) + 1))).derivative =
        Polynomial.C 3 * (Polynomial.X - Polynomial.C ((m : ℂ) + 1)) ^ 2 - Polynomial.C 1 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C,
         mul_one]
      exact Polynomial.funext fun z ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        norm_num
    exact hd
  have hroots_dP :
      {w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ P_m.derivative.eval z = 0} = S_crit := by
    ext w
    cases w with
    | top =>
      simp only [Set.mem_ofPred_eq, WithTop.top_ne_coe, false_and, exists_false, htop_crit]
    | coe z =>
      rw [hderiv_P]
      simp only [S_crit, Set.mem_ofPred_eq, WithTop.coe_inj, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨_, rfl, hz'⟩
        have hinv_sq : (1 / (Real.sqrt 3 : ℂ)) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hsq3]
        have hf : 3 * (z - ((m : ℂ) + 1)) ^ 2 - 1 =
            3 * (z - ((m : ℂ) + 1 - 1 / (Real.sqrt 3 : ℂ))) *
              (z - ((m : ℂ) + 1 + 1 / (Real.sqrt 3 : ℂ))) := by
          calc 3 * (z - ((m : ℂ) + 1)) ^ 2 - 1
            _ = 3 * ((z - ((m : ℂ) + 1)) ^ 2 - (1 / (Real.sqrt 3 : ℂ)) ^ 2) := by
              rw [hinv_sq]; ring
            _ = 3 * (z - ((m : ℂ) + 1 - 1 / (Real.sqrt 3 : ℂ))) *
                  (z - ((m : ℂ) + 1 + 1 / (Real.sqrt 3 : ℂ))) := by ring
        rw [hf, mul_eq_zero, mul_eq_zero] at hz'
        rcases hz' with (h3 | h1) | h2
        · norm_num at h3
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (sub_eq_zero.mp h2)
      · intro hz
        have hinv_sq : (1 / (Real.sqrt 3 : ℂ)) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hsq3]
        refine ⟨z, rfl, ?_⟩
        calc 3 * (z - ((m : ℂ) + 1)) ^ 2 - 1
          _ = 3 * (z - ((m : ℂ) + 1 - 1 / (Real.sqrt 3 : ℂ))) *
                (z - ((m : ℂ) + 1 + 1 / (Real.sqrt 3 : ℂ))) := by
            calc 3 * (z - ((m : ℂ) + 1)) ^ 2 - 1
              _ = 3 * ((z - ((m : ℂ) + 1)) ^ 2 - (1 / (Real.sqrt 3 : ℂ)) ^ 2) := by
                rw [hinv_sq]; ring
              _ = 3 * (z - ((m : ℂ) + 1 - 1 / (Real.sqrt 3 : ℂ))) *
                    (z - ((m : ℂ) + 1 + 1 / (Real.sqrt 3 : ℂ))) := by ring
          _ = 0 := by
            rcases hz with h1 | h2
            · rw [sub_eq_zero.mpr h1]; ring
            · rw [sub_eq_zero.mpr h2]; ring
  have hsym_crit := shareSetWithWeight_add_two_mul_neg_of_symm ((m : ℂ) + 1) (S := S_crit)
    htop_crit
    (fun α hα ↦ by
      simp only [S_crit, mem_insert_iff, mem_singleton_iff, WithTop.coe_inj] at hα ⊢
      rcases hα with rfl | rfl <;> [right; left] <;> ring) hh hnh
  have hsym_cub := shareSetWithWeight_add_two_mul_neg_of_symm ((m : ℂ) + 1) (S := S_cubic)
    htop_cub
    (fun α hα ↦ by
      simp only [S_cubic, mem_insert_iff, mem_singleton_iff, WithTop.coe_inj] at hα ⊢
      rcases hα with rfl | rfl | rfl
      · right; right; ring
      · right; left; ring
      · left; ring) hh hnh
  exact ⟨hroots_P, hroots_dP, hsym_crit.2.2.2.2.1 0, hsym_cub.2.2.2.2.1 3,
    hsym_crit.2.2.2.2.2.1 1, hsym_crit.2.2.2.2.2.2⟩

/-- Cubic non-uniqueness example for `{z | z ^ 3 - 6 z ^ 2 + 11 z - 6 = 0} = {1, 2, 3}` and its
derivative root set `{z | 3 z ^ 2 - 12 z + 11 = 0} = {(6 - √3)/3, (6 + √3)/3}`: for every
non-codiscretely-constant meromorphic `h`, `f(z) = h(z) + 4` and `g(z) = -h(z)` share `S_crit`,
`S_cubic`, and `S3` with weights `(0, 3, 1)` while `f ≠ᶠ[codiscrete ℂ] g`. -/
theorem example_1_4 {h : ℂ → ℂ} (hh : Meromorphic h)
    (hnh : ¬ ∃ w : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    let S_crit : Set (WithTop ℂ) :=
      {(((6 - (Real.sqrt 3 : ℂ)) / 3 : ℂ) : WithTop ℂ),
       (((6 + (Real.sqrt 3 : ℂ)) / 3 : ℂ) : WithTop ℂ)}
    let S_cubic : Set (WithTop ℂ) :=
      {((1 : ℂ) : WithTop ℂ), ((2 : ℂ) : WithTop ℂ), ((3 : ℂ) : WithTop ℂ)}
    ({w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧
      z ^ 3 - 6 * z ^ 2 + 11 * z - 6 = 0} = S_cubic) ∧
    ({w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧
      3 * z ^ 2 - 12 * z + 11 = 0} = S_crit) ∧
    ValueDistribution.ShareSetWithWeight (fun z ↦ h z + 4) (fun z ↦ -h z) S_crit 0 ∧
    ValueDistribution.ShareSetWithWeight (fun z ↦ h z + 4) (fun z ↦ -h z) S_cubic 3 ∧
    ValueDistribution.ShareSetWithWeight (fun z ↦ h z + 4) (fun z ↦ -h z) S3 1 ∧
    ¬ ((fun z ↦ h z + 4) =ᶠ[codiscrete ℂ] fun z ↦ -h z) := by
  have hn := note_1_4 1 hh hnh
  have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsqrt_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)
  have h1 : ((1 : ℕ) : ℂ) + 1 - 1 / (Real.sqrt 3 : ℂ) = (6 - (Real.sqrt 3 : ℂ)) / 3 := by
    have hinv : 1 / (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) / 3 := by
      rw [div_eq_div_iff hsqrt_ne (by norm_num)]; linear_combination -hsq3
    rw [hinv]; push_cast; ring
  have h2 : ((1 : ℕ) : ℂ) + 1 + 1 / (Real.sqrt 3 : ℂ) = (6 + (Real.sqrt 3 : ℂ)) / 3 := by
    have hinv : 1 / (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) / 3 := by
      rw [div_eq_div_iff hsqrt_ne (by norm_num)]; linear_combination -hsq3
    rw [hinv]; push_cast; ring
  have hfn : (fun z ↦ h z + 2 * (((1 : ℕ) : ℂ) + 1)) = fun z ↦ h z + 4 :=
    funext fun z ↦ by push_cast; ring
  have hcub : ({(((1 : ℕ) : ℂ) : WithTop ℂ), ((((1 : ℕ) : ℂ) + 1 : ℂ) : WithTop ℂ),
      ((((1 : ℕ) : ℂ) + 2 : ℂ) : WithTop ℂ)} : Set (WithTop ℂ)) =
      {((1 : ℂ) : WithTop ℂ), ((2 : ℂ) : WithTop ℂ), ((3 : ℂ) : WithTop ℂ)} := by
    push_cast; norm_num
  dsimp only at hn ⊢
  rw [h1, h2, hfn, hcub] at hn
  have hP_eq : ({w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧
      z ^ 3 - 6 * z ^ 2 + 11 * z - 6 = 0}) =
      {w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧
        ((Polynomial.X - Polynomial.C ((1 : ℕ) : ℂ)) *
          (Polynomial.X - Polynomial.C (((1 : ℕ) : ℂ) + 1)) *
          (Polynomial.X - Polynomial.C (((1 : ℕ) : ℂ) + 2))).eval z = 0} := by
    ext w
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Nat.cast_one]
    refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
    rw [show (z - 1) * (z - (1 + 1)) * (z - (1 + 2)) = z ^ 3 - 6 * z ^ 2 + 11 * z - 6 by ring]
  have hdP_eq : ({w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧
      3 * z ^ 2 - 12 * z + 11 = 0}) =
      {w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧
        ((Polynomial.X - Polynomial.C ((1 : ℕ) : ℂ)) *
          (Polynomial.X - Polynomial.C (((1 : ℕ) : ℂ) + 1)) *
          (Polynomial.X - Polynomial.C (((1 : ℕ) : ℂ) + 2))).derivative.eval z = 0} := by
    have hd : ((Polynomial.X - Polynomial.C ((1 : ℕ) : ℂ)) *
        (Polynomial.X - Polynomial.C (((1 : ℕ) : ℂ) + 1)) *
        (Polynomial.X - Polynomial.C (((1 : ℕ) : ℂ) + 2))).derivative =
        Polynomial.C 3 * Polynomial.X ^ 2 - Polynomial.C 12 * Polynomial.X + Polynomial.C 11 := by
      have hpoly : (Polynomial.X - Polynomial.C ((1 : ℕ) : ℂ)) *
          (Polynomial.X - Polynomial.C (((1 : ℕ) : ℂ) + 1)) *
          (Polynomial.X - Polynomial.C (((1 : ℕ) : ℂ) + 2)) =
          Polynomial.X ^ 3 - Polynomial.C 6 * Polynomial.X ^ 2 +
            Polynomial.C 11 * Polynomial.X - Polynomial.C 6 := Polynomial.funext fun z ↦ by
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_one]
        ring
      rw [hpoly]
      exact Polynomial.funext fun z ↦ by
        simp [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
          Polynomial.derivative_pow]
        ring
    ext w
    rw [hd]
    simp only [Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  rw [hP_eq, hdP_eq]
  exact hn

/-- Cubic non-uniqueness example for `{z | z ^ 3 - 15 z ^ 2 + 74 z - 120 = 0} = {4, 5, 6}` and its
derivative root set `{z | 3 z ^ 2 - 30 z + 74 = 0} = {(15 - √3)/3, (15 + √3)/3}`: for every
non-codiscretely-constant meromorphic `φ`, `f(z) = φ(z) + 10` and `g(z) = -φ(z)` share `S_crit`,
`S_cubic`, and `S3` with weights `(0, 3, 1)` while `f ≠ᶠ[codiscrete ℂ] g`. -/
theorem example_1_5 {φ : ℂ → ℂ} (hφ : Meromorphic φ)
    (hnφ : ¬ ∃ w : ℂ, φ =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    let S_crit : Set (WithTop ℂ) :=
      {(((15 - (Real.sqrt 3 : ℂ)) / 3 : ℂ) : WithTop ℂ),
       (((15 + (Real.sqrt 3 : ℂ)) / 3 : ℂ) : WithTop ℂ)}
    let S_cubic : Set (WithTop ℂ) := {((4 : ℂ) : WithTop ℂ), ((5 : ℂ) : WithTop ℂ),
      ((6 : ℂ) : WithTop ℂ)}
    ({w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧
      z ^ 3 - 15 * z ^ 2 + 74 * z - 120 = 0} = S_cubic) ∧
    ({w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧
      3 * z ^ 2 - 30 * z + 74 = 0} = S_crit) ∧
    ValueDistribution.ShareSetWithWeight (fun z ↦ φ z + 10) (fun z ↦ -φ z) S_crit 0 ∧
    ValueDistribution.ShareSetWithWeight (fun z ↦ φ z + 10) (fun z ↦ -φ z) S_cubic 3 ∧
    ValueDistribution.ShareSetWithWeight (fun z ↦ φ z + 10) (fun z ↦ -φ z) S3 1 ∧
    ¬ ((fun z ↦ φ z + 10) =ᶠ[codiscrete ℂ] fun z ↦ -φ z) := by
  have hn := note_1_4 4 hφ hnφ
  have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsqrt_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)
  have h1 : ((4 : ℕ) : ℂ) + 1 - 1 / (Real.sqrt 3 : ℂ) = (15 - (Real.sqrt 3 : ℂ)) / 3 := by
    have hinv : 1 / (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) / 3 := by
      rw [div_eq_div_iff hsqrt_ne (by norm_num)]; linear_combination -hsq3
    rw [hinv]; push_cast; ring
  have h2 : ((4 : ℕ) : ℂ) + 1 + 1 / (Real.sqrt 3 : ℂ) = (15 + (Real.sqrt 3 : ℂ)) / 3 := by
    have hinv : 1 / (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) / 3 := by
      rw [div_eq_div_iff hsqrt_ne (by norm_num)]; linear_combination -hsq3
    rw [hinv]; push_cast; ring
  have hfn : (fun z ↦ φ z + 2 * (((4 : ℕ) : ℂ) + 1)) = fun z ↦ φ z + 10 :=
    funext fun z ↦ by push_cast; ring
  have hcub : ({(((4 : ℕ) : ℂ) : WithTop ℂ), ((((4 : ℕ) : ℂ) + 1 : ℂ) : WithTop ℂ),
      ((((4 : ℕ) : ℂ) + 2 : ℂ) : WithTop ℂ)} : Set (WithTop ℂ)) =
      {((4 : ℂ) : WithTop ℂ), ((5 : ℂ) : WithTop ℂ), ((6 : ℂ) : WithTop ℂ)} := by
    push_cast; norm_num
  dsimp only at hn ⊢
  rw [h1, h2, hfn, hcub] at hn
  have hP_eq : ({w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧
      z ^ 3 - 15 * z ^ 2 + 74 * z - 120 = 0}) =
      {w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧
        ((Polynomial.X - Polynomial.C ((4 : ℕ) : ℂ)) *
          (Polynomial.X - Polynomial.C (((4 : ℕ) : ℂ) + 1)) *
          (Polynomial.X - Polynomial.C (((4 : ℕ) : ℂ) + 2))).eval z = 0} := by
    ext w
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Nat.cast_ofNat]
    refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
    rw [show (z - 4) * (z - (4 + 1)) * (z - (4 + 2)) =
      z ^ 3 - 15 * z ^ 2 + 74 * z - 120 by ring]
  have hdP_eq : ({w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧
      3 * z ^ 2 - 30 * z + 74 = 0}) =
      {w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧
        ((Polynomial.X - Polynomial.C ((4 : ℕ) : ℂ)) *
          (Polynomial.X - Polynomial.C (((4 : ℕ) : ℂ) + 1)) *
          (Polynomial.X - Polynomial.C (((4 : ℕ) : ℂ) + 2))).derivative.eval z = 0} := by
    have hd : ((Polynomial.X - Polynomial.C ((4 : ℕ) : ℂ)) *
        (Polynomial.X - Polynomial.C (((4 : ℕ) : ℂ) + 1)) *
        (Polynomial.X - Polynomial.C (((4 : ℕ) : ℂ) + 2))).derivative =
        Polynomial.C 3 * Polynomial.X ^ 2 - Polynomial.C 30 * Polynomial.X + Polynomial.C 74 := by
      have hpoly : (Polynomial.X - Polynomial.C ((4 : ℕ) : ℂ)) *
          (Polynomial.X - Polynomial.C (((4 : ℕ) : ℂ) + 1)) *
          (Polynomial.X - Polynomial.C (((4 : ℕ) : ℂ) + 2)) =
          Polynomial.X ^ 3 - Polynomial.C 15 * Polynomial.X ^ 2 +
            Polynomial.C 74 * Polynomial.X - Polynomial.C 120 := Polynomial.funext fun z ↦ by
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_ofNat]
        ring
      rw [hpoly]
      exact Polynomial.funext fun z ↦ by
        simp [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
          Polynomial.derivative_pow]
        ring
    ext w
    rw [hd]
    simp only [Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  rw [hP_eq, hdP_eq]
  exact hn

end SharpnessExamples

/-! ### Section 3: Compiling Counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- Counterexample to the literal `E_f = E_f` wording on `S2` and `S3`: when the `S2` and `S3`
sharing conditions are written with `f` on both sides (`ShareSetWithWeight f f`), the valid
parameter tuple `(a, b, c, n) = (1, 3, 1, 3)` together with `f(z) = z` and `g(z) = -2 - z`
satisfies all standing hypotheses and shares `S1 = {0, -2}` with weight `0`, yet
`¬ f =ᶠ[codiscrete ℂ] g`. -/
theorem errata_theorem_1_2_literal_tautology_counterexample :
    let a : ℂ := 1
    let b : ℂ := 3
    let c : ℂ := 1
    let n : ℕ := 3
    let f : ℂ → ℂ := fun z ↦ z
    let g : ℂ → ℂ := fun z ↦ -2 - z
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ 3 ≤ n ∧
    (polyP a b c n).Separable ∧
    c ≠ -(b / (2 * (n : ℂ))) * (deltaParam a b n) ^ (n - 1) ∧
    Meromorphic f ∧ Meromorphic g ∧
    (¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧
    (¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧
    ValueDistribution.ShareSetWithWeight f g (S1 a b n) 0 ∧
    ValueDistribution.ShareSetWithWeight f f (S2 a b c n) n ∧
    ValueDistribution.ShareSetWithWeight f f S3 (n - 2) ∧
    ¬ (f =ᶠ[codiscrete ℂ] g) := by
  dsimp only
  have hsep : (polyP 1 3 1 3).Separable := by
    rw [polyP_separable_iff_forall_eval_derivative_ne_zero one_ne_zero 3 1 (by omega)]
    intro z hz hdz
    rw [polyP_derivative_eq one_ne_zero 3 1 (by omega), deltaParam_deg_three] at hdz
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub] at hdz
    rw [polyP_eval] at hz
    rcases mul_eq_zero.mp hdz with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · norm_num at h1a
      · rw [eq_zero_of_pow_eq_zero h1b] at hz; norm_num at hz
    · rw [show z = -2 by linear_combination h2] at hz; norm_num at hz
  have hc_excl : (1 : ℂ) ≠ -((3 : ℂ) / (2 * (3 : ℕ))) * (deltaParam 1 3 3) ^ (3 - 1) := by
    rw [deltaParam_deg_three]; push_cast; norm_num
  have hnf : ¬ ∃ w : ℂ, (fun z : ℂ ↦ z) =ᶠ[codiscrete ℂ] fun _ ↦ w := by
    rintro ⟨w, hw⟩
    have h0 : (fun z : ℂ ↦ z) =ᶠ[𝓝[≠] (w + 1)] fun _ : ℂ ↦ w :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hw (w + 1)
    have hlim : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (w + 1)) (𝓝 (w + 1)) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_c : Tendsto (fun _ : ℂ ↦ w) (𝓝[≠] (w + 1)) (𝓝 w) := tendsto_const_nhds
    have heq : w + 1 = w := tendsto_nhds_unique hlim (hlim_c.congr' h0.symm)
    norm_num at heq
  have htop_S1 : (⊤ : WithTop ℂ) ∉ S1 1 3 3 := by
    rw [mem_S1_iff]; simp
  have hsym := shareSetWithWeight_add_two_mul_neg_of_symm (-1) (S := S1 1 3 3)
    htop_S1
    (fun α hα ↦ by
      rw [mem_S1_iff, deltaParam_deg_three] at hα ⊢
      have hα' : α = 0 ∨ α = -2 := by
        rcases hα with h0 | hd
        · exact Or.inl (WithTop.coe_eq_coe.mp (h0.trans WithTop.coe_zero.symm))
        · exact Or.inr (by have := WithTop.coe_eq_coe.mp hd; linear_combination this)
      rcases hα' with rfl | rfl
      · right; congr 1; norm_num
      · left; rw [← WithTop.coe_zero]; congr 1; norm_num)
    (h := fun z : ℂ ↦ z + 2)
    (Meromorphic.id.add (Meromorphic.const 2))
    (by
      rintro ⟨w, hw⟩
      exact hnf ⟨w - 2, hw.mono fun z hz ↦ by dsimp only at hz ⊢; linear_combination hz⟩)
  have hf_eq : (fun z : ℂ ↦ (z + 2) + 2 * (-1 : ℂ)) = fun z ↦ z := funext fun z ↦ by ring
  have hg_eq : (fun z : ℂ ↦ -(z + 2)) = fun z ↦ -2 - z := funext fun z ↦ by ring
  rw [hf_eq, hg_eq] at hsym
  exact ⟨one_ne_zero, by norm_num, one_ne_zero, le_rfl, hsep, hc_excl,
    hsym.1, hsym.2.1, hsym.2.2.1, hsym.2.2.2.1, hsym.2.2.2.2.1 0, rfl, rfl,
    hsym.2.2.2.2.2.2⟩

/-- Counterexample to starting rational-function sums at index `1`: when the numerator and
denominator sums start at `i = 1` and `j = 1` (`∑_{i=1}^n a_i h^i / ∑_{j=1}^m b_j h^j`), every pair
of polynomials `(P, Q)` with `n ≥ 1, m ≥ 1` is divisible by `X` (hence never coprime), and for
`(n, m) = (2, 1)`, `a_1 = 1, a_2 = 1`, `b_1 = 1`, and `h = Complex.exp`, the quotient
`(exp z + (exp z)^2) / exp z = 1 + exp z` has characteristic `1 * T(r, exp) + O(1)`, refuting
`max 2 1 * T(r, exp) + S(r, exp) = 2 * T(r, exp) + S(r, exp)`. -/
theorem errata_lem2_1_index_one_counterexample :
    (∀ (n m : ℕ) (a b : ℕ → ℂ), 1 ≤ n → 1 ≤ m →
      ¬ IsCoprime
        (∑ i ∈ Finset.Icc 1 n, Polynomial.C (a i) * Polynomial.X ^ i)
        (∑ j ∈ Finset.Icc 1 m, Polynomial.C (b j) * Polynomial.X ^ j)) ∧
    Meromorphic Complex.exp ∧
    (¬ ∃ w : ℂ, Complex.exp =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧
    ¬ ValueDistribution.IsSmallError Complex.exp (fun r ↦
      ValueDistribution.characteristic
        (fun z ↦ (1 * Complex.exp z ^ 1 + 1 * Complex.exp z ^ 2) / (1 * Complex.exp z ^ 1)) ⊤ r -
      (max 2 1 : ℝ) * ValueDistribution.characteristic Complex.exp ⊤ r) := by
  have hnot_cop : ∀ (n m : ℕ) (a b : ℕ → ℂ), 1 ≤ n → 1 ≤ m →
      ¬ IsCoprime
        (∑ i ∈ Finset.Icc 1 n, Polynomial.C (a i) * Polynomial.X ^ i)
        (∑ j ∈ Finset.Icc 1 m, Polynomial.C (b j) * Polynomial.X ^ j) := by
    intro n m a b _ _ hcop
    have hdvd : ∀ (k : ℕ) (c : ℕ → ℂ),
        Polynomial.X ∣ ∑ i ∈ Finset.Icc 1 k, Polynomial.C (c i) * Polynomial.X ^ i := fun k c ↦
      Finset.dvd_sum fun i hi ↦ by
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        refine dvd_mul_of_dvd_right ?_ _
        rw [show i = (i - 1) + 1 by omega, pow_succ]
        exact dvd_mul_left _ _
    have hunit : IsUnit (Polynomial.X : Polynomial ℂ) :=
      hcop.isUnit_of_dvd' (hdvd n a) (hdvd m b)
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hunit
    simp at hdeg
  have hexp_mero : Meromorphic Complex.exp := fun z ↦
    (Complex.differentiable_exp.analyticAt z).meromorphicAt
  have hexp_nc : ¬ ∃ w : ℂ, Complex.exp =ᶠ[codiscrete ℂ] fun _ ↦ w := by
    rintro ⟨w, hw⟩
    have hw0 : Complex.exp =ᶠ[𝓝[≠] 0] fun _ : ℂ ↦ w :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hw 0
    have hw1 : Complex.exp =ᶠ[𝓝[≠] 1] fun _ : ℂ ↦ w :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hw 1
    have h0 : Complex.exp 0 = w := tendsto_nhds_unique
      (Complex.continuous_exp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hw0.symm)
    have h1 : Complex.exp 1 = w := tendsto_nhds_unique
      (Complex.continuous_exp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hw1.symm)
    rw [Complex.exp_zero] at h0
    have hexp1 : Complex.exp ((1 : ℝ) : ℂ) = 1 := by simpa using h1.trans h0.symm
    have hre := congrArg Complex.re hexp1
    rw [Complex.exp_ofReal_re, Complex.one_re] at hre
    have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  refine ⟨hnot_cop, hexp_mero, hexp_nc, fun hsmall ↦ ?_⟩
  let P_lin : Polynomial ℂ := Polynomial.X + Polynomial.C (1 : ℂ)
  let Q_one : Polynomial ℂ := Polynomial.C (1 : ℂ)
  have hfn : (fun z ↦ (1 * Complex.exp z ^ 1 + 1 * Complex.exp z ^ 2) / (1 * Complex.exp z ^ 1)) =
      fun z ↦ P_lin.eval (Complex.exp z) / Q_one.eval (Complex.exp z) := by
    ext z
    have hne : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
    dsimp only [P_lin, Q_one]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, pow_one, one_mul,
      div_one]
    field_simp [hne]
    ring
  have hP0 : P_lin ≠ 0 := by
    intro h
    have hev := congrArg (Polynomial.eval (0 : ℂ)) h
    simp [P_lin] at hev
  have h10 : Q_one ≠ 0 := Polynomial.C_ne_zero.mpr one_ne_zero
  have hcop1 : IsCoprime P_lin Q_one := isCoprime_one_right
  have hval := valiron_mohonko_poly hP0 h10 hcop1 hexp_mero hexp_nc
  have hdegP : P_lin.natDegree = 1 := by dsimp only [P_lin]; compute_degree!
  have hdegQ : Q_one.natDegree = 0 := Polynomial.natDegree_C 1
  rw [hdegP, hdegQ, ← hfn] at hval
  have hdiff := hval.sub hsmall
  have hdiff_eq : (fun r ↦
      (characteristic (fun z ↦ (1 * Complex.exp z ^ 1 + 1 * Complex.exp z ^ 2) /
          (1 * Complex.exp z ^ 1)) ⊤ r -
        (max (1 : ℕ) (0 : ℕ) : ℝ) * characteristic Complex.exp ⊤ r) -
      (characteristic (fun z ↦ (1 * Complex.exp z ^ 1 + 1 * Complex.exp z ^ 2) /
          (1 * Complex.exp z ^ 1)) ⊤ r -
        (max 2 1 : ℝ) * characteristic Complex.exp ⊤ r)) =
      characteristic Complex.exp ⊤ := by
    ext r; norm_num; ring
  rw [hdiff_eq] at hdiff
  obtain ⟨E, hE, hbd⟩ := hdiff
  obtain ⟨C, hlog⟩ := exists_log_sub_le_characteristic_top hexp_mero hexp_nc
  have hev_pos : ∀ᶠ r : ℝ in atTop, 0 < characteristic Complex.exp ⊤ r := by
    filter_upwards [eventually_ge_atTop (max 1 (Real.exp (C + 1)))] with r hr
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hrexp : Real.exp (C + 1) ≤ r := (le_max_right _ _).trans hr
    have hlog_ge : C + 1 ≤ Real.log r := by
      rw [← Real.log_exp (C + 1)]
      exact Real.log_le_log (Real.exp_pos _) hrexp
    linarith [hlog r hr1]
  have hev : ∀ᶠ r : ℝ in atTop, r ∉ E → False := by
    filter_upwards [hev_pos, hbd (1 / 2) (by norm_num)] with r hpos hSr hrE
    have hle := (abs_le.mp (hSr hrE)).2
    linarith
  obtain ⟨r, hrE, hr_imp⟩ := (hE.frequently_notMem.and_eventually hev).exists
  exact hr_imp hrE

/-- Counterexample showing that `ShareSetWithWeight f g (S1 a b n) 0` cannot be omitted from the
counting bound on `N̄(r, 0, f) + N̄(r, δ, f)`: for `(a, b, c, n) = (1, -7, 36, 3)` (`P(w) =
(w - 3)(w - 6)(w + 2)`, `δ = 14 / 3`, `c ≠ -(b / 6) * δ ^ 2`), the entire non-constant functions
`f(z) = 3 + exp z` and `g(z) = 3 - 15 * exp (-z)` share `(S2 1 (-7) 36 3, 3)` and `(S3, 1)` and
satisfy `auxPsi 1 (-7) 36 3 f g =ᶠ[codiscrete ℂ] fun _ ↦ 4` (`¬ auxPsi =ᶠ 0`), yet
`N̄(r, 0, f) + N̄(r, δ, f)` is not bounded by
`N̄(r, 1, F | 4 ≤ ·) + N̄(r, ∞, f | 2 ≤ ·) + S(r, f)`. -/
theorem errata_lem2_3_missing_S1_counterexample :
    let a : ℂ := 1
    let b : ℂ := -7
    let c : ℂ := 36
    let n : ℕ := 3
    let f : ℂ → ℂ := fun z ↦ 3 + Complex.exp z
    let g : ℂ → ℂ := fun z ↦ 3 - 15 * Complex.exp (-z)
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ 3 ≤ n ∧
    (polyP a b c n).Separable ∧
    c ≠ -(b / (2 * (n : ℂ))) * (deltaParam a b n) ^ (n - 1) ∧
    Meromorphic f ∧ Meromorphic g ∧
    (¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧
    (¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧
    ValueDistribution.ShareSetWithWeight f g (S2 a b c n) n ∧
    ValueDistribution.ShareSetWithWeight f g S3 (n - 2) ∧
    ¬ (auxPsi a b c n f g =ᶠ[codiscrete ℂ] 0) ∧
    ¬ ∃ S : ℝ → ℝ, ValueDistribution.IsSmallError f S ∧ ∀ r : ℝ, 1 ≤ r →
      ValueDistribution.truncatedLogCounting f 0 r +
        ValueDistribution.truncatedLogCounting f (deltaParam a b n : ℂ) r ≤
      ValueDistribution.reducedFilteredLogCounting (auxF a b c n f) 1 (n + 1 ≤ ·) r +
        ValueDistribution.reducedFilteredLogCounting f ⊤ (n - 1 ≤ ·) r + S r := by
  dsimp only
  set f : ℂ → ℂ := fun z ↦ 3 + Complex.exp z
  set g : ℂ → ℂ := fun z ↦ 3 - 15 * Complex.exp (-z)
  have hdel : deltaParam 1 (-7) 3 = 14 / 3 := by rw [deltaParam_deg_three]; norm_num
  have hsep : (polyP 1 (-7) 36 3).Separable := by
    rw [polyP_separable_iff_forall_eval_derivative_ne_zero one_ne_zero (-7) 36 (by omega)]
    intro z hz hdz
    rw [polyP_derivative_eq one_ne_zero (-7) 36 (by omega), hdel] at hdz
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, polyP_eval] at hz hdz
    rcases mul_eq_zero.mp hdz with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · norm_num at h1a
      · rw [eq_zero_of_pow_eq_zero h1b] at hz; norm_num at hz
    · rw [show z = 14 / 3 by linear_combination h2] at hz; norm_num at hz
  have hc_excl : (36 : ℂ) ≠ -((-7 : ℂ) / (2 * (3 : ℕ))) * (deltaParam 1 (-7) 3) ^ (3 - 1) := by
    rw [hdel]; push_cast; norm_num
  have hf_an : ∀ z : ℂ, AnalyticAt ℂ f z := fun z ↦
    analyticAt_const.add (Complex.differentiable_exp.analyticAt z)
  have hg_an : ∀ z : ℂ, AnalyticAt ℂ g z := fun z ↦
    analyticAt_const.sub (analyticAt_const.mul
      ((Complex.differentiable_exp.analyticAt (-z)).comp analyticAt_id.neg))
  have hf_m : Meromorphic f := fun z ↦ (hf_an z).meromorphicAt
  have hg_m : Meromorphic g := fun z ↦ (hg_an z).meromorphicAt
  have hexp_nc : ¬ ∃ w : ℂ, Complex.exp =ᶠ[codiscrete ℂ] fun _ ↦ w :=
    errata_lem2_1_index_one_counterexample.2.2.1
  have hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := by
    rintro ⟨w, hw⟩
    exact hexp_nc ⟨w - 3, hw.mono fun z hz ↦ by dsimp only [f] at hz; linear_combination hz⟩
  have hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w := by
    rintro ⟨w, hw⟩
    have hneg : (fun z : ℂ ↦ Complex.exp (-z)) =ᶠ[codiscrete ℂ] fun _ ↦ (3 - w) / 15 :=
      hw.mono fun z hz ↦ by
        dsimp only [g] at hz
        rw [eq_div_iff (by norm_num : (15 : ℂ) ≠ 0)]
        linear_combination -hz
    have h0 : (fun z : ℂ ↦ Complex.exp (-z)) =ᶠ[𝓝[≠] 0] fun _ ↦ (3 - w) / 15 :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hneg 0
    have h1 : (fun z : ℂ ↦ Complex.exp (-z)) =ᶠ[𝓝[≠] 1] fun _ ↦ (3 - w) / 15 :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hneg 1
    have he0 : Complex.exp 0 = (3 - w) / 15 := by
      simpa using tendsto_nhds_unique
        ((Complex.continuous_exp.comp continuous_neg).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds) (tendsto_const_nhds.congr' h0.symm)
    have he1 : Complex.exp (-1) = (3 - w) / 15 := by
      simpa using tendsto_nhds_unique
        ((Complex.continuous_exp.comp continuous_neg).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds) (tendsto_const_nhds.congr' h1.symm)
    rw [Complex.exp_zero] at he0
    have hexp_m1 : Complex.exp ((-1 : ℝ) : ℂ) = 1 := by simpa using he1.trans he0.symm
    have hre := congrArg Complex.re hexp_m1
    rw [Complex.exp_ofReal_re, Complex.one_re] at hre
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hf_pole0 : ∀ z : ℂ, valueMultiplicity f ⊤ z = 0 := fun z ↦ by
    rw [valueMultiplicity_top, divisor_apply hf_m.meromorphicOn (mem_univ z)]
    have hord := (hf_an z).meromorphicOrderAt_nonneg
    cases ho : meromorphicOrderAt f z with
    | top => simp
    | coe k => have hk := WithTop.coe_le_coe.mp (ho ▸ hord); rw [WithTop.untop₀_coe]; omega
  have hg_pole0 : ∀ z : ℂ, valueMultiplicity g ⊤ z = 0 := fun z ↦ by
    rw [valueMultiplicity_top, divisor_apply hg_m.meromorphicOn (mem_univ z)]
    have hord := (hg_an z).meromorphicOrderAt_nonneg
    cases ho : meromorphicOrderAt g z with
    | top => simp
    | coe k => have hk := WithTop.coe_le_coe.mp (ho ▸ hord); rw [WithTop.untop₀_coe]; omega
  have hsh3 : ShareSetWithWeight f g S3 (3 - 2) := by
    rw [shareSetWithWeight_S3_iff, shareValueWithWeight_iff]
    intro z; rw [hf_pole0 z, hg_pole0 z]
  let F := auxF 1 (-7) 36 3 f
  let G := auxF 1 (-7) 36 3 g
  have hFG_rel : (fun w ↦ G w - 1) =
      (fun w ↦ (225 : ℂ) * Complex.exp (-4 * w)) * fun w ↦ F w - 1 := by
    ext w
    have hu0 : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
    have hu4 : Complex.exp w ^ 4 ≠ 0 := pow_ne_zero 4 hu0
    have hexp_inv : Complex.exp (-w) = (Complex.exp w)⁻¹ := Complex.exp_neg w
    have hexp4 : Complex.exp (-4 * w) = (Complex.exp w ^ 4)⁻¹ := by
      rw [show -4 * w = -((4 : ℕ) * w) by ring, Complex.exp_neg, Complex.exp_nat_mul]
    dsimp only [F, G, Pi.mul_apply]
    rw [auxF_sub_one_eq 1 (-7) (by norm_num : (36 : ℂ) ≠ 0) (by omega) f w,
      auxF_sub_one_eq 1 (-7) (by norm_num : (36 : ℂ) ≠ 0) (by omega) g w,
      polyP_eval, polyP_eval]
    dsimp only [f, g]
    rw [hexp_inv, hexp4]
    set u := Complex.exp w
    have hmul_u : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
    have hsub : 3 - 15 * u⁻¹ = (3 * u - 15) * u⁻¹ := by
      calc 3 - 15 * u⁻¹ = 3 * (u * u⁻¹) - 15 * u⁻¹ := by rw [hmul_u, mul_one]
        _ = (3 * u - 15) * u⁻¹ := by ring
    rw [hsub]
    apply mul_left_cancel₀ hu4
    calc
      u ^ 4 * ((1 * ((3 * u - 15) * u⁻¹) ^ 3 + -7 * ((3 * u - 15) * u⁻¹) ^ (3 - 1) + 36) / -36)
        = (u * (3 * u - 15) ^ 3 * (u * u⁻¹) ^ 3 -
            7 * u ^ 2 * (3 * u - 15) ^ 2 * (u * u⁻¹) ^ 2 + 36 * u ^ 4) / -36 := by ring
      _ = (u * (3 * u - 15) ^ 3 - 7 * u ^ 2 * (3 * u - 15) ^ 2 + 36 * u ^ 4) / -36 := by
          rw [hmul_u]; ring
      _ = 225 * ((1 * (3 + u) ^ 3 + -7 * (3 + u) ^ (3 - 1) + 36) / -36) := by ring
      _ = 225 * (u ^ 4 * (u ^ 4)⁻¹) *
            ((1 * (3 + u) ^ 3 + -7 * (3 + u) ^ (3 - 1) + 36) / -36) := by
          rw [mul_inv_cancel₀ hu4, mul_one]
      _ = u ^ 4 * (225 * (u ^ 4)⁻¹ *
            ((1 * (3 + u) ^ 3 + -7 * (3 + u) ^ (3 - 1) + 36) / -36)) := by ring
  have hfac_an : ∀ z : ℂ, AnalyticAt ℂ (fun w ↦ (225 : ℂ) * Complex.exp (-4 * w)) z := fun z ↦
    analyticAt_const.mul ((Complex.differentiable_exp.analyticAt (-4 * z)).comp
      (analyticAt_const.mul analyticAt_id))
  have hfac_ne : ∀ z : ℂ, (225 : ℂ) * Complex.exp (-4 * z) ≠ 0 := fun z ↦
    mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hF_m : Meromorphic F := meromorphic_auxF 1 (-7) 36 3 hf_m
  have hG_m : Meromorphic G := meromorphic_auxF 1 (-7) 36 3 hg_m
  have hmult_FG : ∀ z : ℂ, valueMultiplicity F (1 : ℂ) z = valueMultiplicity G (1 : ℂ) z :=
    fun z ↦ by
      have hord := meromorphicOrderAt_mul_of_ne_zero (f := fun w ↦ F w - 1)
        (hfac_an z) (hfac_ne z)
      rw [← hFG_rel] at hord
      rw [valueMultiplicity_coe, valueMultiplicity_coe,
        divisor_apply (hF_m.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z),
        divisor_apply (hG_m.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z), hord]
  have hsh2 : ShareSetWithWeight f g (S2 1 (-7) 36 3) 3 := by
    rw [shareSetWithWeight_S2_iff_shareValueWithWeight_auxF (c := 36) (n := 3) one_ne_zero
      (by norm_num) (by omega) hsep hf_m hg_m, shareValueWithWeight_iff]
    intro z; dsimp only [F, G] at hmult_FG; rw [hmult_FG z]
  have hF1_le1 : ∀ z : ℂ, valueMultiplicity F (1 : WithTop ℂ) z ≤ 1 := fun z ↦ by
    dsimp only [F]
    change valueMultiplicity (auxF 1 (-7) 36 3 f) (1 : ℂ) z ≤ 1
    rw [valueMultiplicity_auxF_one_eq (c := 36) (n := 3) one_ne_zero (by norm_num) (by omega)
      hsep hf_m]
    by_cases hex : ∃ ζ ∈ (polyP 1 (-7) 36 3).roots.toFinset,
        0 < valueMultiplicity f (ζ : WithTop ℂ) z
    · obtain ⟨ζ, hζ, hζ_pos⟩ := hex
      rw [Finset.sum_eq_single ζ]
      · have hf_sub_an : AnalyticAt ℂ (fun u ↦ f u - ζ) z := (hf_an z).sub analyticAt_const
        rw [valueMultiplicity_coe,
          divisor_apply (hf_m.fun_sub (Meromorphic.const ζ)).meromorphicOn (mem_univ z),
          hf_sub_an.meromorphicOrderAt_eq] at hζ_pos ⊢
        have hdf_ne : deriv (fun u ↦ f u - ζ) z ≠ 0 := by
          have hd : HasDerivAt (fun u ↦ (3 + Complex.exp u) - ζ) (Complex.exp z) z := by
            simpa using ((hasDerivAt_const z (3 : ℂ)).add
              (Complex.hasDerivAt_exp z)).sub_const ζ
          rw [hd.deriv]; exact Complex.exp_ne_zero z
        have ha1 : analyticOrderAt (fun u ↦ f u - ζ) z ≤ 1 := by
          by_cases hfz0 : f z - ζ = 0
          · have heq := hf_sub_an.analyticOrderAt_deriv_add_one
            have hd_an : AnalyticAt ℂ (deriv (fun u ↦ f u - ζ)) z := hf_sub_an.deriv
            rw [hd_an.analyticOrderAt_eq_zero.mpr hdf_ne, zero_add] at heq
            have hfn_eq : (fun u ↦ (f u - ζ) - (f z - ζ)) = fun u ↦ f u - ζ :=
              funext fun u ↦ by rw [hfz0, sub_zero]
            rw [hfn_eq] at heq
            exact heq.symm.le
          · rw [hf_sub_an.analyticOrderAt_eq_zero.mpr hfz0]
            exact zero_le
        cases hao : analyticOrderAt (fun u ↦ f u - ζ) z with
        | top => rw [hao] at ha1; exact absurd ha1 (by simp)
        | coe m =>
          have hm1 : m ≤ 1 := by exact_mod_cast (hao ▸ ha1)
          simp only [ENat.map_natCast, WithTop.untop₀_coe]; omega
      · intro ζ' _ hne
        by_contra hpos'
        exact hne (WithTop.coe_eq_coe.mp (valueMultiplicity_eq_of_pos_of_pos hf_m
          (Nat.pos_of_ne_zero hpos') hζ_pos))
      · intro hmem; exact absurd hζ hmem
    · push Not at hex
      exact le_trans (Finset.sum_eq_zero (fun ζ hζ ↦ Nat.eq_zero_of_le_zero (hex ζ hζ))).le
        (Nat.zero_le 1)
  have hPsi_eq4 : auxPsi 1 (-7) 36 3 f g =ᶠ[codiscrete ℂ] fun _ ↦ (4 : ℂ) := by
    have hnF : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w :=
      not_const_auxF one_ne_zero (-7) (by norm_num) le_rfl hf_m hnf
    have hF1_ne0 : ∀ᶠ z in codiscrete ℂ, F z - 1 ≠ 0 :=
      (ne_const_codiscrete_of_not_const hF_m hnF 1).mono fun z hz ↦ sub_ne_zero.mpr hz
    have hF_an : ∀ z : ℂ, AnalyticAt ℂ F z := fun z ↦ by
      dsimp only [F]
      rw [funext (auxF_def 1 (-7) 36 3 f)]
      exact (((hf_an z).pow 2).mul ((analyticAt_const.mul (hf_an z)).add analyticAt_const)).div
        analyticAt_const (by norm_num)
    filter_upwards [hF1_ne0] with z hzF
    have hd_fac : HasDerivAt (fun w ↦ (225 : ℂ) * Complex.exp (-4 * w))
        (-900 * Complex.exp (-4 * z)) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ -4 * w) (-4) z := by
        simpa using (hasDerivAt_id z).const_mul (-4 : ℂ)
      convert (h1.cexp.const_mul (225 : ℂ)) using 1; ring
    have hd_F1 : HasDerivAt (fun w ↦ F w - 1) (deriv F z) z :=
      (hF_an z).differentiableAt.hasDerivAt.sub_const 1
    have hd_G1 : deriv (fun w ↦ G w - 1) z =
        -900 * Complex.exp (-4 * z) * (F z - 1) +
          (225 * Complex.exp (-4 * z)) * deriv F z := by
      rw [hFG_rel]; exact (hd_fac.mul hd_F1).deriv
    have hdG : deriv G z = deriv (fun w ↦ G w - 1) z := (deriv_sub_const (f := G) 1).symm
    have hzG : G z - 1 = 225 * Complex.exp (-4 * z) * (F z - 1) :=
      congrFun hFG_rel z
    have hexp_ne : Complex.exp (-4 * z) ≠ 0 := Complex.exp_ne_zero _
    rw [auxPsi_def, logDerivDiff_def]
    change deriv F z / (F z - 1) - deriv G z / (G z - 1) = 4
    rw [hdG, hd_G1, hzG]
    field_simp [hzF, hexp_ne]
    ring
  have hPsi_ne0 : ¬ (auxPsi 1 (-7) 36 3 f g =ᶠ[codiscrete ℂ] 0) := fun h0 ↦ by
    have h40 : ∀ᶠ _ : ℂ in 𝓝[≠] (0 : ℂ), (4 : ℂ) = 0 :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp (hPsi_eq4.symm.trans h0) 0
    obtain ⟨_, hc⟩ := h40.exists
    norm_num at hc
  refine ⟨one_ne_zero, by norm_num, by norm_num, le_rfl, hsep, hc_excl, hf_m, hg_m, hnf, hng,
    hsh2, hsh3, hPsi_ne0, ?_⟩
  rintro ⟨S, hS, hbd⟩
  have hredF_zero : ∀ r : ℝ, reducedFilteredLogCounting F 1 (4 ≤ ·) r = 0 := fun r ↦ by
    have hd0 : reducedFilterDivisor (valueDivisor F 1) (4 ≤ ·) = 0 := by
      ext z; rw [reducedFilterDivisor_valueDivisor_apply]
      have hle := hF1_le1 z
      simp [show ¬ (4 ≤ valueMultiplicity F 1 z) by omega]
    simp [reducedFilteredLogCounting_def, hd0]
  have hred_top_zero : ∀ r : ℝ, reducedFilteredLogCounting f ⊤ (2 ≤ ·) r = 0 := fun r ↦ by
    have hd0 : reducedFilterDivisor (valueDivisor f ⊤) (2 ≤ ·) = 0 := by
      ext z; rw [reducedFilterDivisor_valueDivisor_apply, hf_pole0 z]; simp
    rw [reducedFilteredLogCounting_def, hd0, map_zero, Pi.zero_apply]
  have hf3_zero : ∀ r : ℝ, truncatedLogCounting f ((3 : ℂ) : WithTop ℂ) r = 0 := fun r ↦ by
    have hd0 : (valueDivisor f ((3 : ℂ) : WithTop ℂ)).truncate₁ = 0 := by
      ext z
      have han_sub : AnalyticAt ℂ (fun w ↦ f w - 3) z := (hf_an z).sub analyticAt_const
      have hne0 : f z - 3 ≠ 0 := by
        dsimp only [f]; rw [add_sub_cancel_left]; exact Complex.exp_ne_zero z
      have hvm0 : valueMultiplicity f ((3 : ℂ) : WithTop ℂ) z = 0 := by
        rw [valueMultiplicity_coe,
          divisor_apply (hf_m.fun_sub (Meromorphic.const 3)).meromorphicOn (mem_univ z),
          han_sub.meromorphicOrderAt_eq, han_sub.analyticOrderAt_eq_zero.mpr hne0]
        simp
      rw [Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply, hvm0]
      simp
    rw [← logCounting_valueDivisor_truncate₁, hd0, map_zero]; rfl
  have hft_zero : ∀ r : ℝ, truncatedLogCounting f ⊤ r = 0 := fun r ↦ by
    have hd0 : (valueDivisor f ⊤).truncate₁ = 0 := by
      ext z
      simp only [Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply, hf_pole0 z]
      simp
    rw [← logCounting_valueDivisor_truncate₁, hd0, map_zero]; rfl
  let A : Finset (WithTop ℂ) := {(0 : WithTop ℂ), ((3 : ℂ) : WithTop ℂ), ⊤}
  obtain ⟨S_smt, hS_smt, hsmt⟩ := second_main_theorem_meromorphic hf_m hnf A
  have hT_small : IsSmallError f (characteristic f ⊤) := by
    refine IsSmallError.of_abs_le (S₂ := S + S_smt) ?_ (hS.add hS_smt)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hb_smt := hsmt r hr1
    have hs1 : (0 : WithTop ℂ) ∉ ({((3 : ℂ) : WithTop ℂ), ⊤} : Finset (WithTop ℂ)) := by simp
    have hs2 : ((3 : ℂ) : WithTop ℂ) ∉ ({⊤} : Finset (WithTop ℂ)) := by simp
    have hcard : A.card = 3 := by
      rw [Finset.card_insert_of_notMem hs1, Finset.card_insert_of_notMem hs2,
        Finset.card_singleton]
    have hsum : ∑ a ∈ A, truncatedLogCounting f a r =
        truncatedLogCounting f 0 r + truncatedLogCounting f ((3 : ℂ) : WithTop ℂ) r +
          truncatedLogCounting f ⊤ r := by
      change ∑ a ∈ insert (0 : WithTop ℂ) (insert ((3 : ℂ) : WithTop ℂ) {⊤}),
          truncatedLogCounting f a r = _
      rw [Finset.sum_insert hs1, Finset.sum_insert hs2, Finset.sum_singleton]; ring
    rw [hcard, hsum, hf3_zero r, hft_zero r] at hb_smt
    have hb_lem := hbd r hr1
    change truncatedLogCounting f 0 r + truncatedLogCounting f (deltaParam 1 (-7) 3 : ℂ) r ≤
      reducedFilteredLogCounting F 1 (4 ≤ ·) r +
        reducedFilteredLogCounting f ⊤ (2 ≤ ·) r + S r at hb_lem
    rw [hredF_zero r, hred_top_zero r] at hb_lem
    have hnn_d : 0 ≤ truncatedLogCounting f (deltaParam 1 (-7) 3 : ℂ) r :=
      truncatedLogCounting_nonneg hr1
    have hT_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
    norm_num at hb_smt
    dsimp only [Pi.add_apply]
    rw [abs_of_nonneg hT_nn]
    exact (by linarith : characteristic f ⊤ r ≤ S r + S_smt r).trans (le_abs_self _)
  exact not_isSmallError_characteristic_of_not_const hf_m hnf hT_small

/-- Algebraic verification on `(a, b, c, n) = (1, 3, 1, 3)` (`δ = -2`, `polyP 1 3 1 3` separable,
`c ≠ -(b / (2 * n)) * δ ^ (n - 1)`): evaluating `A * P(f) = P(g)` at `f(z₀) = δ = -2` and
`g(z₀) = 0` yields `A = c / P(δ) = 1 / 5` rather than `P(δ) / c = 5`; `-a δ^n - b δ = 14 ≠ -4 =
-a δ^n - b δ^(n - 1)`; and `P(X) - C(c / A) = (X + 2)^2 * (X - 1)` is not separable (`δ = -2` is a
double root), whereas the dual polynomial `polyP a b (c * (1 - A)) n` is separable. -/
theorem errata_subcase_2221_algebraic_typos :
    let a : ℂ := 1
    let b : ℂ := 3
    let c : ℂ := 1
    let n : ℕ := 3
    let δ : ℂ := deltaParam a b n
    let P : Polynomial ℂ := polyP a b c n
    let A_true : ℂ := c / P.eval δ
    let A_printed : ℂ := P.eval δ / c
    P.Separable ∧
    c ≠ -(b / (2 * (n : ℂ))) * δ ^ (n - 1) ∧
    A_true * P.eval δ = P.eval 0 ∧
    A_true = 1 / 5 ∧
    A_printed = 5 ∧
    A_true ≠ A_printed ∧
    (-a * δ ^ n - b * δ ≠ -a * δ ^ n - b * δ ^ (n - 1)) ∧
    P - Polynomial.C (c / A_true) =
      (Polynomial.X + Polynomial.C 2) ^ 2 * (Polynomial.X - Polynomial.C 1) ∧
    ¬ (P - Polynomial.C (c / A_true)).Separable ∧
    (polyP a b (c * (1 - A_true)) n).Separable := by
  dsimp only
  have hdel : deltaParam 1 3 3 = -2 := by rw [deltaParam_deg_three]; norm_num
  have hPd : (polyP 1 3 1 3).eval (deltaParam 1 3 3) = 5 := by
    rw [hdel, polyP_eval]; norm_num
  have hP0 : (polyP 1 3 1 3).eval 0 = 1 := polyP_eval_zero 1 3 1 (by omega)
  have hsep : (polyP 1 3 1 3).Separable := by
    rw [polyP_separable_iff_forall_eval_derivative_ne_zero one_ne_zero 3 1 (by omega)]
    intro z hz hdz
    rw [polyP_derivative_eq one_ne_zero 3 1 (by omega), hdel] at hdz
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub] at hdz
    rw [polyP_eval] at hz
    rcases mul_eq_zero.mp hdz with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · norm_num at h1a
      · rw [eq_zero_of_pow_eq_zero h1b] at hz; norm_num at hz
    · rw [show z = -2 by linear_combination h2] at hz; norm_num at hz
  have hc_excl : (1 : ℂ) ≠ -((3 : ℂ) / (2 * (3 : ℕ))) * (deltaParam 1 3 3) ^ (3 - 1) := by
    rw [hdel]; push_cast; norm_num
  have hfac : polyP 1 3 1 3 - Polynomial.C (1 / (1 / (polyP 1 3 1 3).eval (deltaParam 1 3 3))) =
      (Polynomial.X + Polynomial.C 2) ^ 2 * (Polynomial.X - Polynomial.C 1) := by
    rw [hPd, polyP_def]
    exact Polynomial.funext fun z ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      norm_num
      ring
  have hnot_sep :
      ¬ (polyP 1 3 1 3 -
          Polynomial.C (1 / (1 / (polyP 1 3 1 3).eval (deltaParam 1 3 3)))).Separable := by
    have heq_poly : polyP 1 3 1 3 -
        Polynomial.C (1 / (1 / (polyP 1 3 1 3).eval (deltaParam 1 3 3))) =
        polyP 1 3 (-4) 3 := by
      rw [hPd, polyP_def, polyP_def]
      exact Polynomial.funext fun z ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        norm_num
        ring
    rw [heq_poly, polyP_separable_iff_forall_eval_derivative_ne_zero one_ne_zero 3 (-4) (by omega)]
    intro hall
    have hev0 : (polyP 1 3 (-4) 3).eval (-2) = 0 := by
      rw [polyP_eval]; norm_num
    have hdev0 : (polyP 1 3 (-4) 3).derivative.eval (-2) = 0 := by
      rw [polyP_derivative_eq one_ne_zero 3 (-4) (by omega), hdel]
      simp
    exact hall (-2) hev0 hdev0
  have hA_rel : (1 / (polyP 1 3 1 3).eval (deltaParam 1 3 3)) *
      (polyP 1 3 1 3).eval (deltaParam 1 3 3) = 1 := by
    rw [hPd]; norm_num
  have hsep_dual :
      (polyP 1 3 (1 * (1 - 1 / (polyP 1 3 1 3).eval (deltaParam 1 3 3))) 3).Separable :=
    separable_polyP_mul_one_sub one_ne_zero (by norm_num) one_ne_zero le_rfl hc_excl hA_rel
  refine ⟨hsep, hc_excl, ?_, ?_, ?_, ?_, ?_, hfac, hnot_sep, hsep_dual⟩
  · rw [hPd, hP0]; norm_num
  · rw [hPd]
  · rw [hPd]; norm_num
  · rw [hPd]; norm_num
  · rw [hdel]; norm_num

/-- Distinctness of the three roots `{-1, -1 + √3, -1 - √3}` of `z ^ 3 + 3 z ^ 2 - 2 = 0`:
`-1 + √3 ≠ -1 - √3`, `-1 + √3` is a root of `polyP 1 3 (-2) 3`, and `S2 1 3 (-2) 3` is strictly
larger than `{-1, -1 - √3}`. -/
theorem errata_example_1_roots :
    ((-1 + (Real.sqrt 3 : ℂ) : ℂ) ≠ -1 - (Real.sqrt 3 : ℂ)) ∧
    (polyP 1 3 (-2) 3).eval (-1 + (Real.sqrt 3 : ℂ)) = 0 ∧
    S2 1 3 (-2) 3 ≠
      {((-1 : ℂ) : WithTop ℂ), ((-1 - (Real.sqrt 3 : ℂ) : ℂ) : WithTop ℂ)} := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hne : (-1 + (Real.sqrt 3 : ℂ) : ℂ) ≠ -1 - (Real.sqrt 3 : ℂ) := by
    intro h
    have h2 : (2 : ℂ) * (Real.sqrt 3 : ℂ) = 0 := by linear_combination h
    have hr : (2 : ℝ) * Real.sqrt 3 = 0 := by exact_mod_cast h2
    linarith
  have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hev : (polyP 1 3 (-2) 3).eval (-1 + (Real.sqrt 3 : ℂ)) = 0 := by
    rw [polyP_eval]
    calc 1 * (-1 + (Real.sqrt 3 : ℂ)) ^ 3 + 3 * (-1 + (Real.sqrt 3 : ℂ)) ^ 2 + (-2 : ℂ)
      _ = (Real.sqrt 3 : ℂ) * (((Real.sqrt 3 : ℂ)) ^ 2 - 3) := by ring
      _ = 0 := by rw [hsq3]; ring
  have hset_ne : S2 1 3 (-2) 3 ≠
      {((-1 : ℂ) : WithTop ℂ), ((-1 - (Real.sqrt 3 : ℂ) : ℂ) : WithTop ℂ)} := by
    intro hset
    have hmem : ((-1 + (Real.sqrt 3 : ℂ) : ℂ) : WithTop ℂ) ∈ S2 1 3 (-2) 3 := by
      rw [mem_S2_iff]
      refine ⟨-1 + (Real.sqrt 3 : ℂ), rfl, ?_⟩
      simpa [polyP_eval] using hev
    rw [hset] at hmem
    simp only [mem_insert_iff, mem_singleton_iff, WithTop.coe_inj] at hmem
    rcases hmem with h1 | h2
    · have h0 : (Real.sqrt 3 : ℂ) = 0 := by linear_combination h1
      have hr : Real.sqrt 3 = 0 := by exact_mod_cast h0
      linarith
    · exact hne h2
  exact ⟨hne, hev, hset_ne⟩

end ErrataCounterexamples

end Papers.arxiv_2005_05780
