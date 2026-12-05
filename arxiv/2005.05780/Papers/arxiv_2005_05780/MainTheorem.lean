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

public import Papers.arxiv_2005_05780.Case2

import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Main Three-Set Weighted Uniqueness Theorem and Degree-Three Corollary

This module completes the proof of Ahamed's main uniqueness theorem (`Theorem 1.1`, )
and its degree-three specialization (`Corollary 1.1`, ) for non-constant meromorphic
functions on `ℂ` sharing three sets `(S1, 0)`, `(S2, n)`, and `(S3, n - 2)` with finite weights:

1. **Subcase 2.2.1 (`theorem_1_2_subcase221`)**: Both swapped critical value preimages are empty;
   applying Fang's uniqueness theorem (`lem2_5`) to the Möbius-transformed functions
   `f / (f - δ)` and `(g - δ) / g` yields `f =ᶠ[codiscrete ℂ] g` or `f + g = δ`, the latter
   ruled out by `poly_sum_delta_ne_zero`.
2. **Subcase 2.2.2 (`theorem_1_2_subcase2221`, `theorem_1_2_subcase2222`)**: Exactly one swapped
   critical value preimage is nonempty, forcing `A = c / P(δ)` (or `A = P(δ) / c`), so
   `P(X) - C (c * A)` is separable with `n` distinct roots disjoint from `{0, δ, ⊤}`.
   Applying Nevanlinna's Second Main Theorem to `g` (respectively `f`) on the `n + 3` values
   `{⊤, 0, δ} ∪ S2Finset a b (c * (1 - A)) n` yields `(n - 2) * T(r, g) ≤ O(1) + S(r, g)`,
   contradicting `3 ≤ n`.
3. **Subcase 2.2.3 (`theorem_1_2_subcase223`)**: Both swapped preimages are nonempty, giving
   `A * c = P(δ)` and `A * P(δ) = c`, hence `A = ±1`, contradicting the parameter hypotheses.
4. **Main Results (`theorem_1_2`, `corollary_1_2`) & Non-Vacuity (`theorem_1_2_nonvacuous`)**:
   Combines Case 1 (`theorem_1_2_case1_contra`), Subcase 2.1 (`theorem_1_2_subcase21`), and
   Subcase 2.2 (`theorem_1_2_subcase22`), specializes to `n = 3`, and verifies joint satisfiability
   of all hypotheses on `(a, b, c, n, f, g) = (1, 3, 1, 3, Complex.tan, Complex.tan)`.

## Main declarations

* `Papers.arxiv_2005_05780.theorem_1_2_subcase221`
* `Papers.arxiv_2005_05780.theorem_1_2_subcase2221`,
  `Papers.arxiv_2005_05780.theorem_1_2_subcase2222`
* `Papers.arxiv_2005_05780.theorem_1_2_subcase223`,
  `Papers.arxiv_2005_05780.theorem_1_2_subcase22`
* `Papers.arxiv_2005_05780.theorem_1_2`, `Papers.arxiv_2005_05780.corollary_1_2`
* `Papers.arxiv_2005_05780.theorem_1_2_nonvacuous`

## Source correspondence

* `main.tex` (`arXiv:2005.05780v1`):
  - Section 1, Theorem 1.1: `theorem_1_2`.
  - Section 1, Corollary 1.1: `corollary_1_2`.
  - Section 3, Subcase 2.2.1 (`(3.11)`, ): `theorem_1_2_subcase221`.
  - Section 3, Subcase 2.2.2 (`(3.12)`–`(3.16)`, , –,
    ): `theorem_1_2_subcase2221`, `theorem_1_2_subcase2222`.
  - Section 3, Subcase 2.2.3: `theorem_1_2_subcase223`.

## Formalization Notes

* In `main.tex:147` and `main.tex:150`, the paper writes
  `E_f(\mathcal{S}_2, n) = E_f(\mathcal{S}_2, n)` and `E_f(\mathcal{S}_3, n - 2) =
  E_f(\mathcal{S}_3, n - 2)` with `E_f` on both sides; as confirmed by `main.tex:202` and the
  proof, the intended hypotheses are `ShareSetWithWeight f g (S2 a b c n) n` and
  `ShareSetWithWeight f g S3 (n - 2)`.
* In `main.tex:219–220` (`Subcase 2.2.2.1`), `(3.12)` writes `\mathcal{A} =
  P(\delta)/c` instead of `c / P(\delta)`, `(3.13)` drops the exponent `n - 1`
  on `b \delta^{n-1}`, and `(3.14)`–`(3.15)` (–) assert that
  `P(X) - c/\mathcal{A}` has `n` distinct roots whereas `X = \delta` is a double root
  (`(X - \delta)^2 * polyQDelta a b c n`). Here we instead form the separable polynomial
  `polyP a b (c * (1 - \mathcal{A})) n` (`P(g) - c \mathcal{A}`) whose `n` distinct roots avoid
  `{0, \delta, \infty}` and yield the contradiction via Nevanlinna's Second Main Theorem for all
  `n ≥ 3`. See `README.md#formalization-notes`.
-/

@[expose] public section

open Asymptotics Filter MeromorphicOn Polynomial Set Topology ValueDistribution

namespace Papers.arxiv_2005_05780

/-! ### Section 1: Subcase 2.2.1 (`E_f(0, 0) = E_g(δ, 0) = ∅` and `E_f(δ, 0) = E_g(0, 0) = ∅`) -/

section Subcase221

/-- Subcase 2.2.1: if both swapped preimage loci are empty, then `f =ᶠ[codiscrete ℂ] g`. -/
theorem theorem_1_2_subcase221 {a b c A : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) (hc_excl : c ≠ -(b / (2 * (n : ℂ))) * (deltaParam a b n) ^ (n - 1))
    (hA0 : A ≠ 0) {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hf0_om : ∀ z : ℂ, valueMultiplicity f 0 z = 0)
    (hfd_om : ∀ z : ℂ, valueMultiplicity f (deltaParam a b n : ℂ) z = 0)
    (hg0_om : ∀ z : ℂ, valueMultiplicity g 0 z = 0)
    (hgd_om : ∀ z : ℂ, valueMultiplicity g (deltaParam a b n : ℂ) z = 0)
    (hrel : ∀ᶠ z in codiscrete ℂ,
      A * (a * f z ^ n + b * f z ^ (n - 1) + c) = a * g z ^ n + b * g z ^ (n - 1) + c) :
    f =ᶠ[codiscrete ℂ] g := by
  set δ := deltaParam a b n
  have hδ0 : δ ≠ 0 := deltaParam_ne_zero ha hb hn
  have hΔf : (1 : ℂ) * (-δ) - (0 : ℂ) * 1 ≠ 0 := by simpa using neg_ne_zero.mpr hδ0
  have hΔg : (1 : ℂ) * (0 : ℂ) - (-δ) * 1 ≠ 0 := by simpa using hδ0
  let fStar := moebiusFun 1 0 1 (-δ) f
  let gStar := moebiusFun 1 (-δ) 1 0 g
  have hfS : Meromorphic fStar := meromorphic_moebiusFun hf
  have hgS : Meromorphic gStar := meromorphic_moebiusFun hg
  have hnfS := not_const_moebiusFun hf hnf hΔf
  have hngS := not_const_moebiusFun hg hng hΔg
  have hmf0 : moebiusVal 1 0 1 (-δ) 0 = 0 := by
    rw [← WithTop.coe_zero, moebiusVal_coe, mul_zero, zero_add,
      ite_eq_right (neg_ne_zero.mpr hδ0)]; simp
  have hmfd : moebiusVal 1 0 1 (-δ) (δ : ℂ) = ⊤ := by
    rw [moebiusVal_coe, one_mul, add_neg_cancel, ite_eq_left rfl]
  have hmftop : moebiusVal 1 0 1 (-δ) ⊤ = (1 : ℂ) := by
    rw [moebiusVal_top, ite_eq_right one_ne_zero]; simp
  have hmgd : moebiusVal 1 (-δ) 1 0 (δ : ℂ) = 0 := by
    rw [moebiusVal_coe, one_mul, add_zero, ite_eq_right hδ0]; simp
  have hmg0 : moebiusVal 1 (-δ) 1 0 0 = ⊤ := by
    rw [← WithTop.coe_zero, moebiusVal_coe, one_mul, zero_add, ite_eq_left rfl]
  have hmgtop : moebiusVal 1 (-δ) 1 0 ⊤ = (1 : ℂ) := by
    rw [moebiusVal_top, ite_eq_right one_ne_zero]; simp
  have hsh_top : ShareValueWithWeight f g ⊤ ⊤ := by
    rw [shareValueWithWeight_iff]; intro z
    simp only [valueMultiplicity_top, ← poleMultiplicity_def, top_add, min_top_right]
    exact_mod_cast alg_rel_poleMultiplicity_eq ha hc hn hA0 hf hg hrel z
  have hsh1 : ShareValueWithWeight fStar gStar (1 : ℂ) ⊤ := by
    rw [shareValueWithWeight_iff]; intro z
    have hf1 := valueMultiplicity_moebiusFun hf hnf hΔf ⊤ z
    have hg1 := valueMultiplicity_moebiusFun hg hng hΔg ⊤ z
    rw [hmftop] at hf1
    rw [hmgtop] at hg1
    rw [hf1, hg1]
    exact shareValueWithWeight_iff.mp hsh_top z
  have hom_f0 : ∀ z : ℂ, valueMultiplicity fStar 0 z = 0 := fun z ↦ by
    simpa [hmf0] using (valueMultiplicity_moebiusFun hf hnf hΔf 0 z).trans (hf0_om z)
  have hom_g0 : ∀ z : ℂ, valueMultiplicity gStar 0 z = 0 := fun z ↦ by
    simpa [hmgd] using (valueMultiplicity_moebiusFun hg hng hΔg (δ : ℂ) z).trans (hgd_om z)
  have hom_ft : ∀ z : ℂ, valueMultiplicity fStar ⊤ z = 0 := fun z ↦ by
    simpa [hmfd] using (valueMultiplicity_moebiusFun hf hnf hΔf (δ : ℂ) z).trans (hfd_om z)
  have hom_gt : ∀ z : ℂ, valueMultiplicity gStar ⊤ z = 0 := fun z ↦ by
    simpa [hmg0] using (valueMultiplicity_moebiusFun hg hng hΔg 0 z).trans (hg0_om z)
  have hdelta : 3 < truncatedDeficiency fStar 0 2 + truncatedDeficiency gStar 0 2 +
      truncatedDeficiency fStar ⊤ 2 + truncatedDeficiency gStar ⊤ 2 := by
    rw [truncatedDeficiency_eq_one_of_forall_valueMultiplicity_eq_zero hom_f0 2,
      truncatedDeficiency_eq_one_of_forall_valueMultiplicity_eq_zero hom_g0 2,
      truncatedDeficiency_eq_one_of_forall_valueMultiplicity_eq_zero hom_ft 2,
      truncatedDeficiency_eq_one_of_forall_valueMultiplicity_eq_zero hom_gt 2]
    norm_num
  rcases lem2_5 hfS hgS hnfS hngS hsh1 hdelta with hmul1 | heq1
  · filter_upwards [hmul1, ne_const_codiscrete_of_not_const hf hnf δ,
      ne_const_codiscrete_of_not_const hg hng 0] with z hz hfd hg0
    dsimp only [fStar, gStar, moebiusFun_apply] at hz
    have hfd' : f z + -δ ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hfd
    have h1 : f z / (f z + -δ) * ((g z + -δ) / g z) = 1 := by simpa using hz
    have h3 : f z * (g z - δ) = g z * (f z - δ) := by
      field_simp [hfd', hg0] at h1
      linear_combination h1
    have h4 : δ * (f z - g z) = 0 := by linear_combination -h3
    exact eq_of_sub_eq_zero ((mul_eq_zero.mp h4).resolve_left hδ0)
  · exfalso
    have hsum : ∀ᶠ z in codiscrete ℂ, g z = δ - f z := by
      filter_upwards [heq1, ne_const_codiscrete_of_not_const hf hnf δ,
        ne_const_codiscrete_of_not_const hg hng 0] with z hz hfd hg0
      dsimp only [fStar, gStar, moebiusFun_apply] at hz
      have hfd' : f z + -δ ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hfd
      have h1 : f z / (f z + -δ) = (g z + -δ) / g z := by simpa using hz
      have h3 : f z * g z = (f z - δ) * (g z - δ) := by
        field_simp [hfd', hg0] at h1
        linear_combination h1
      have h4 : δ * (f z + g z - δ) = 0 := by linear_combination h3
      exact eq_sub_of_add_eq' (eq_of_sub_eq_zero ((mul_eq_zero.mp h4).resolve_left hδ0))
    have hpoly : ∀ᶠ z in codiscrete ℂ,
        (Polynomial.C A * polyP a b c n - (polyP a b c n).comp
          (Polynomial.C δ - Polynomial.X)).eval (f z) = 0 := by
      filter_upwards [hrel, hsum] with z hz hgz
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_X, polyP_eval, ← hgz]
      exact sub_eq_zero.mpr hz
    exact poly_sum_delta_ne_zero ha hb hn hc_excl
      (poly_eval_codiscrete_zero_eq_zero hf hnf hpoly)

end Subcase221

/-! ### Section 2: Subcase 2.2.2 (Asymmetric Swapped Loci) -/

section Subcase222

/-- When `A * (polyP a b c n).eval (deltaParam a b n) = c` under the hypotheses of Theorem 1.2,
the dual polynomial `polyP a b (c * (1 - A)) n` is separable. -/
theorem separable_polyP_mul_one_sub {a b c A : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) (hc_excl : c ≠ -(b / (2 * (n : ℂ))) * (deltaParam a b n) ^ (n - 1))
    (hA_rel : A * (polyP a b c n).eval (deltaParam a b n) = c) :
    (polyP a b (c * (1 - A)) n).Separable := by
  set δ := deltaParam a b n
  set P := polyP a b c n
  have hA0 : A ≠ 0 := fun h0 ↦ hc (by simpa [h0] using hA_rel.symm)
  have hA1 : A ≠ 1 := fun h1 ↦ polyP_eval_deltaParam_ne_coe ha hb c hn
    (by simpa [h1] using hA_rel)
  have hc' : c * (1 - A) ≠ 0 := mul_ne_zero hc (sub_ne_zero.mpr (Ne.symm hA1))
  rw [polyP_separable_iff_forall_eval_derivative_ne_zero ha b (c * (1 - A)) (by omega)]
  intro z hz hdz
  rw [polyP_derivative_eq ha b (c * (1 - A)) (by omega)] at hdz
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub] at hdz
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases mul_eq_zero.mp hdz with hna | hzd
  · rcases mul_eq_zero.mp hna with hna' | hzpow
    · exact absurd hna' (mul_ne_zero hn0 ha)
    · have hz0 : z = 0 := eq_zero_of_pow_eq_zero hzpow
      rw [hz0, polyP_eval_zero a b (c * (1 - A)) (by omega)] at hz
      exact hc' hz
  · have hzd' : z = δ := sub_eq_zero.mp hzd
    rw [hzd'] at hz
    have hev_d : (polyP a b (c * (1 - A)) n).eval δ = P.eval δ - c * A := by
      simp only [P, polyP_eval]
      ring
    rw [hev_d] at hz
    have hev_eq : P.eval δ = c * A := sub_eq_zero.mp hz
    have hsq_eq : A * P.eval δ ^ 2 = A * c ^ 2 := by
      calc A * P.eval δ ^ 2 = (A * P.eval δ) * P.eval δ := by ring
        _ = c * (c * A) := by rw [hA_rel, hev_eq]
        _ = A * c ^ 2 := by ring
    have hdiff : (P.eval δ - c) * (P.eval δ + c) = 0 := by
      linear_combination mul_left_cancel₀ hA0 hsq_eq
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact polyP_eval_deltaParam_ne_coe ha hb c hn (sub_eq_zero.mp h1)
    · exact polyP_eval_deltaParam_ne_neg ha b hn hc_excl (eq_neg_of_add_eq_zero_left h2)

/-- Subcase 2.2.2.1: `f` omits `0`, `g` omits `δ`, and `E_f(δ, 0) = E_g(0, 0) ≠ ∅` yields a
contradiction via Nevanlinna's Second Main Theorem on `n + 3` values for `g`. -/
theorem theorem_1_2_subcase2221 {a b c A : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) (hc_excl : c ≠ -(b / (2 * (n : ℂ))) * (deltaParam a b n) ^ (n - 1))
    (hA0 : A ≠ 0) {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hf0_om : ∀ z : ℂ, valueMultiplicity f 0 z = 0)
    (hgd_om : ∀ z : ℂ, valueMultiplicity g (deltaParam a b n : ℂ) z = 0)
    (hd0_eq : ∀ z : ℂ, 0 < valueMultiplicity f (deltaParam a b n : ℂ) z ↔
      0 < valueMultiplicity g 0 z)
    (hd0_ne : ∃ z₀ : ℂ, 0 < valueMultiplicity f (deltaParam a b n : ℂ) z₀)
    (hrel : ∀ᶠ z in codiscrete ℂ,
      A * (a * f z ^ n + b * f z ^ (n - 1) + c) = a * g z ^ n + b * g z ^ (n - 1) + c) :
    False := by
  set δ := deltaParam a b n
  obtain ⟨z₀, hfd0⟩ := hd0_ne
  have hg00 : 0 < valueMultiplicity g 0 z₀ := (hd0_eq z₀).mp hfd0
  have hA_rel : A * (polyP a b c n).eval δ = c := by
    have hev := alg_rel_eval_eq_of_valueMultiplicity_pos hf hg hnf hng hrel hfd0 hg00
    rwa [polyP_eval_zero a b c (by omega)] at hev
  have hA1 : A ≠ 1 := fun h1 ↦ polyP_eval_deltaParam_ne_coe ha hb c hn
    (by simpa [h1] using hA_rel)
  set c' := c * (1 - A)
  have hc' : c' ≠ 0 := mul_ne_zero hc (sub_ne_zero.mpr (Ne.symm hA1))
  have hsep' : (polyP a b c' n).Separable :=
    separable_polyP_mul_one_sub ha hb hc hn hc_excl hA_rel
  set Sη := S2Finset a b c' n
  have hSη_card : Sη.card = n := S2Finset_card ha (by omega) hsep'
  have htop_not_Sη : (⊤ : WithTop ℂ) ∉ Sη := top_notMem_S2Finset a b c' n
  have h0_not_Sη : (0 : WithTop ℂ) ∉ Sη := zero_notMem_S2Finset a b hc' (by omega)
  have hd_not_Sη : ((δ : ℂ) : WithTop ℂ) ∉ Sη := deltaParam_notMem_S2Finset ha (by omega) hsep'
  have h0_ne_d : (0 : WithTop ℂ) ≠ ((δ : ℂ) : WithTop ℂ) := by
    rw [← WithTop.coe_zero]
    exact fun h ↦ deltaParam_ne_zero ha hb hn (WithTop.coe_eq_coe.mp h).symm
  have hd_not_ins : ((δ : ℂ) : WithTop ℂ) ∉ insert (0 : WithTop ℂ) Sη := by
    simp [h0_ne_d.symm, hd_not_Sη]
  have h0_not_ins : (0 : WithTop ℂ) ∉ Sη := h0_not_Sη
  have htop_not_ins :
      (⊤ : WithTop ℂ) ∉ insert ((δ : ℂ) : WithTop ℂ) (insert (0 : WithTop ℂ) Sη) := by
    simp [WithTop.top_ne_coe, htop_not_Sη]
  set S_big : Finset (WithTop ℂ) :=
    insert ⊤ (insert ((δ : ℂ) : WithTop ℂ) (insert (0 : WithTop ℂ) Sη))
  have hbig_card : S_big.card = n + 3 := by
    dsimp only [S_big]
    rw [Finset.card_insert_of_notMem htop_not_ins, Finset.card_insert_of_notMem hd_not_ins,
      Finset.card_insert_of_notMem h0_not_ins, hSη_card]
  have hpre : ∀ (η : WithTop ℂ) (z : ℂ), η ∈ Sη → 0 < valueMultiplicity g η z →
      0 < valueMultiplicity f ((-b / a : ℂ) : WithTop ℂ) z := by
    intro η z hη hgη
    simp only [Sη, S2Finset_def, Finset.mem_image, Multiset.mem_toFinset,
      Polynomial.mem_roots', Polynomial.IsRoot.def, polyP_eval] at hη
    obtain ⟨ζ, ⟨_, hζ_root⟩, rfl⟩ := hη
    have hnot_pole_g : poleMultiplicity g z = 0 := by
      by_contra hpg
      have htop_eq : (⊤ : WithTop ℂ) = (ζ : ℂ) :=
        valueMultiplicity_eq_of_pos_of_pos hg
          (by rw [valueMultiplicity_top, ← poleMultiplicity_def]; exact Nat.pos_of_ne_zero hpg) hgη
      exact WithTop.top_ne_coe htop_eq
    have hnot_pole_f : poleMultiplicity f z = 0 := by
      rw [alg_rel_poleMultiplicity_eq ha hc hn hA0 hf hg hrel z]; exact hnot_pole_g
    have hf_nn : 0 ≤ meromorphicOrderAt f z := by
      rw [poleMultiplicity_def, divisor_apply hf.meromorphicOn (mem_univ z)] at hnot_pole_f
      cases ho : meromorphicOrderAt f z with
      | top => exact le_top
      | coe k =>
        rw [ho, WithTop.untop₀_coe] at hnot_pole_f
        by_contra! hlt
        have hlk : k < 0 := WithTop.coe_lt_coe.mp hlt
        omega
    have hf_an : AnalyticAt ℂ (toMeromorphicNFAt f z) z :=
      (hf z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hf_nn
    have hf_eq := (hf z).eq_nhdsNE_toMeromorphicNFAt
    obtain ⟨_, hg_an, hg_eq, hg_val⟩ := meromorphic_nf_of_valueMultiplicity_pos hg hng hgη
    set f₀ := toMeromorphicNFAt f z
    set g₀ := toMeromorphicNFAt g z
    have hrel_z : (fun w ↦ A * (a * f₀ w ^ n + b * f₀ w ^ (n - 1) + c)) =ᶠ[𝓝[≠] z]
        fun w ↦ a * g₀ w ^ n + b * g₀ w ^ (n - 1) + c := by
      filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp hrel z, hf_eq, hg_eq]
        with w hw h1 h2
      have h1' : f₀ w = f w := h1.symm
      have h2' : g w = g₀ w := h2
      calc A * (a * f₀ w ^ n + b * f₀ w ^ (n - 1) + c)
        _ = A * (a * f w ^ n + b * f w ^ (n - 1) + c) := by rw [h1']
        _ = a * g w ^ n + b * g w ^ (n - 1) + c := hw
        _ = a * g₀ w ^ n + b * g₀ w ^ (n - 1) + c := by rw [h2']
    have hcf : ContinuousAt (fun w ↦ A * (a * f₀ w ^ n + b * f₀ w ^ (n - 1) + c)) z :=
      (analyticAt_const.mul (((analyticAt_const.mul (hf_an.pow n)).add
        (analyticAt_const.mul (hf_an.pow (n - 1)))).add analyticAt_const)).continuousAt
    have hcg : ContinuousAt (fun w ↦ a * g₀ w ^ n + b * g₀ w ^ (n - 1) + c) z :=
      (((analyticAt_const.mul (hg_an.pow n)).add
        (analyticAt_const.mul (hg_an.pow (n - 1)))).add analyticAt_const).continuousAt
    have heq_z : A * (a * f₀ z ^ n + b * f₀ z ^ (n - 1) + c) =
        a * g₀ z ^ n + b * g₀ z ^ (n - 1) + c :=
      tendsto_nhds_unique (hcf.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcg.tendsto.mono_left nhdsWithin_le_nhds).congr' hrel_z.symm)
    rw [hg_val] at heq_z
    have hrhs_c : a * ζ ^ n + b * ζ ^ (n - 1) + c = A * c := by
      dsimp only [c'] at hζ_root
      linear_combination hζ_root
    have hlhs_c : a * f₀ z ^ n + b * f₀ z ^ (n - 1) + c = c :=
      mul_left_cancel₀ hA0 (heq_z.trans hrhs_c)
    have hfac0 : f₀ z ^ (n - 1) * (a * f₀ z + b) = 0 := by
      have hpow : f₀ z ^ n = f₀ z ^ (n - 1) * f₀ z := by
        conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
      rw [show f₀ z ^ (n - 1) * (a * f₀ z + b) =
        a * (f₀ z ^ (n - 1) * f₀ z) + b * f₀ z ^ (n - 1) by ring, ← hpow]
      linear_combination hlhs_c
    rcases mul_eq_zero.mp hfac0 with hfp | hflin
    · have hf0_val : f₀ z = 0 := eq_zero_of_pow_eq_zero hfp
      have hf0_pos := valueMultiplicity_pos_of_nf_eval_eq hf hnf hf_an hf_eq hf0_val
      exact absurd (by simpa using hf0_pos) (by have := hf0_om z; omega)
    · have hfba : f₀ z = -b / a := eq_div_of_mul_eq ha (by linear_combination hflin)
      exact valueMultiplicity_pos_of_nf_eval_eq hf hnf hf_an hf_eq hfba
  have hsum_le : ∀ r : ℝ, 1 ≤ r →
      ∑ η ∈ Sη, truncatedLogCounting g η r ≤ characteristic f ⊤ r +
        (Classical.choose (exists_logCounting_le_characteristic_add_const hf (-b / a : ℂ))) := by
    intro r hr1
    have hdiv_le : (∑ η ∈ Sη, (valueDivisor g η).truncate₁) ≤
        (valueDivisor f ((-b / a : ℂ) : WithTop ℂ)).truncate₁ := fun z ↦ by
      simp only [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply,
        Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_apply,
        valueDivisor_apply]
      by_cases hex : ∃ η₀ ∈ Sη, 0 < valueMultiplicity g η₀ z
      · obtain ⟨η₀, hη₀, hgη₀⟩ := hex
        have hfba := hpre η₀ z hη₀ hgη₀
        rw [Finset.sum_eq_single η₀]
        · have h1 : min (valueMultiplicity g η₀ z : ℤ) 1 ≤ 1 := min_le_right _ _
          have h2 : (1 : ℤ) ≤ valueMultiplicity f ((-b / a : ℂ) : WithTop ℂ) z := by
            exact_mod_cast hfba
          exact h1.trans (le_min h2 le_rfl)
        · intro η _ hne
          have h0 : valueMultiplicity g η z = 0 := by
            by_contra hpos
            exact hne (valueMultiplicity_eq_of_pos_of_pos hg (Nat.pos_of_ne_zero hpos) hgη₀)
          simp [h0]
        · intro hnot
          exact absurd hη₀ hnot
      · push Not at hex
        have hsum0 : ∑ η ∈ Sη, min (valueMultiplicity g η z : ℤ) 1 = 0 :=
          Finset.sum_eq_zero fun η hη ↦ by
            have h0 := Nat.eq_zero_of_le_zero (hex η hη)
            simp [h0]
        rw [hsum0]
        positivity
    have hlog := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr1
    simp only [map_sum, Finset.sum_apply, logCounting_valueDivisor_truncate₁] at hlog
    have hle1 := truncatedLogCounting_le (f := f) (a := ((-b / a : ℂ) : WithTop ℂ)) hr1
    have hle2 := (Classical.choose_spec
      (exists_logCounting_le_characteristic_add_const hf (-b / a : ℂ))).2 r hr1
    linarith
  have h0_le : ∀ r : ℝ, 1 ≤ r →
      truncatedLogCounting g 0 r ≤ characteristic f ⊤ r +
        (Classical.choose (exists_logCounting_le_characteristic_add_const hf (δ : ℂ))) := by
    intro r hr1
    have hdiv_eq : (valueDivisor g 0).truncate₁ = (valueDivisor f (δ : ℂ)).truncate₁ := by
      ext z
      simp only [Function.locallyFinsuppWithin.truncate₁,
        Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply]
      by_cases hfd : 0 < valueMultiplicity f (δ : ℂ) z
      · have hg0 := (hd0_eq z).mp hfd
        have h1 : (1 : ℤ) ≤ valueMultiplicity g 0 z := by exact_mod_cast hg0
        have h2 : (1 : ℤ) ≤ valueMultiplicity f (δ : ℂ) z := by exact_mod_cast hfd
        rw [min_eq_right h1, min_eq_right h2]
      · have hg0 : ¬ 0 < valueMultiplicity g 0 z := fun h ↦ hfd ((hd0_eq z).mpr h)
        rw [Nat.eq_zero_of_not_pos hg0, Nat.eq_zero_of_not_pos hfd]
    have htr_eq : truncatedLogCounting g 0 r = truncatedLogCounting f (δ : ℂ) r := by
      rw [← logCounting_valueDivisor_truncate₁, ← logCounting_valueDivisor_truncate₁, hdiv_eq]
    rw [htr_eq]
    have hle1 := truncatedLogCounting_le (f := f) (a := (δ : ℂ)) hr1
    have hle2 := (Classical.choose_spec
      (exists_logCounting_le_characteristic_add_const hf (δ : ℂ))).2 r hr1
    linarith
  have hd_zero : ∀ r : ℝ, truncatedLogCounting g (δ : ℂ) r = 0 := fun r ↦ by
    have hdiv0 : (valueDivisor g (δ : ℂ)).truncate₁ = 0 := by
      ext z
      simp only [Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply, hgd_om z]
      simp
    rw [← logCounting_valueDivisor_truncate₁, hdiv0, map_zero, Pi.zero_apply]
  obtain ⟨Cfg, _, hCfg⟩ :=
    characteristic_sub_characteristic_bounded_of_alg_rel ha hc hn (inv_ne_zero hA0) hg hf
      (hrel.mono fun z hz ↦ by rw [← hz, inv_mul_cancel_left₀ hA0])
  obtain ⟨Sg, hSg, hsmt⟩ := second_main_theorem_meromorphic hg hng S_big
  let C1 := Classical.choose (exists_logCounting_le_characteristic_add_const hf (-b / a : ℂ))
  let C2 := Classical.choose (exists_logCounting_le_characteristic_add_const hf (δ : ℂ))
  let S_tot : ℝ → ℝ := fun r ↦ Sg r + (C1 + C2 + 2 * Cfg)
  have hS_tot : IsSmallError g S_tot :=
    hSg.add (IsSmallError.of_const_of_not_const hg hng (C1 + C2 + 2 * Cfg))
  obtain ⟨E, hE, hS_bd⟩ := (isSmallError_def g S_tot).mp hS_tot
  have hTg_pos := (tendsto_characteristic_top_atTop hg hng).eventually_gt_atTop 0
  have hev : ∀ᶠ r in atTop, r ∉ E → False := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hCfg, hS_bd (1 / 2) (by norm_num),
      hTg_pos] with r hr1 hfg_r hSr hTgp hrE
    have hsm := hsmt r hr1
    have hsum : ∑ α ∈ S_big, truncatedLogCounting g α r =
        truncatedLogCounting g ⊤ r + truncatedLogCounting g (δ : ℂ) r +
          truncatedLogCounting g 0 r + ∑ η ∈ Sη, truncatedLogCounting g η r := by
      dsimp only [S_big]
      rw [Finset.sum_insert htop_not_ins, Finset.sum_insert hd_not_ins,
        Finset.sum_insert h0_not_ins]
      ring
    have hcard_r : (S_big.card : ℝ) - 2 = (n : ℝ) + 1 := by
      rw [hbig_card]; push_cast; ring
    rw [hcard_r, hsum, hd_zero r] at hsm
    have htop_le : truncatedLogCounting g ⊤ r ≤ characteristic g ⊤ r := by
      refine (truncatedLogCounting_le (f := g) (a := ⊤) hr1).trans ?_
      have hm : 0 ≤ proximity g ⊤ r := proximity_nonneg (f := g) (a := ⊤) r
      change logCounting g ⊤ r ≤ proximity g ⊤ r + logCounting g ⊤ r
      linarith
    have h0_r := h0_le r hr1
    have hsum_r := hsum_le r hr1
    have hS_le : S_tot r ≤ (1 / 2 : ℝ) * characteristic g ⊤ r := (abs_le.mp (hSr hrE)).2
    have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [S_tot, C1, C2] at hS_le
    nlinarith
  obtain ⟨r, hrE, hr_imp⟩ := (hE.frequently_notMem.and_eventually hev).exists
  exact hr_imp hrE

/-- Subcase 2.2.2.2: symmetric counterpart where `f` omits `δ`, `g` omits `0`, and
`E_f(0, 0) = E_g(δ, 0) ≠ ∅`, obtained by swapping `(f, g, A) ↦ (g, f, A⁻¹)`. -/
theorem theorem_1_2_subcase2222 {a b c A : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) (hc_excl : c ≠ -(b / (2 * (n : ℂ))) * (deltaParam a b n) ^ (n - 1))
    (hA0 : A ≠ 0) {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hfd_om : ∀ z : ℂ, valueMultiplicity f (deltaParam a b n : ℂ) z = 0)
    (hg0_om : ∀ z : ℂ, valueMultiplicity g 0 z = 0)
    (h0d_eq : ∀ z : ℂ, 0 < valueMultiplicity f 0 z ↔
      0 < valueMultiplicity g (deltaParam a b n : ℂ) z)
    (h0d_ne : ∃ z₁ : ℂ, 0 < valueMultiplicity f 0 z₁)
    (hrel : ∀ᶠ z in codiscrete ℂ,
      A * (a * f z ^ n + b * f z ^ (n - 1) + c) = a * g z ^ n + b * g z ^ (n - 1) + c) :
    False := by
  obtain ⟨z₁, hf01⟩ := h0d_ne
  refine theorem_1_2_subcase2221 ha hb hc hn hc_excl (inv_ne_zero hA0) hg hf hng hnf
    hg0_om hfd_om (fun z ↦ (h0d_eq z).symm) ⟨z₁, (h0d_eq z₁).mp hf01⟩ ?_
  filter_upwards [hrel] with z hz
  rw [← hz, inv_mul_cancel_left₀ hA0]

end Subcase222

/-! ### Section 3: Subcase 2.2.3 & Full Subcase 2.2 Assembly -/

section Subcase22

/-- Subcase 2.2.3: both swapped preimage loci are nonempty, forcing `A = ±1` and contradicting
`c ≠ -(b / (2 * n)) * δ ^ (n - 1)`. -/
theorem theorem_1_2_subcase223 {a b c A : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) (hsep : (polyP a b c n).Separable)
    (hc_excl : c ≠ -(b / (2 * (n : ℂ))) * (deltaParam a b n) ^ (n - 1))
    {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (h0d_ne : ∃ z₀ : ℂ, 0 < valueMultiplicity f 0 z₀ ∧
      0 < valueMultiplicity g (deltaParam a b n : ℂ) z₀)
    (hd0_ne : ∃ z₁ : ℂ, 0 < valueMultiplicity f (deltaParam a b n : ℂ) z₁ ∧
      0 < valueMultiplicity g 0 z₁)
    (hrel : ∀ᶠ z in codiscrete ℂ,
      A * (a * f z ^ n + b * f z ^ (n - 1) + c) = a * g z ^ n + b * g z ^ (n - 1) + c) :
    False := by
  set δ := deltaParam a b n
  obtain ⟨z₀, hf0, hgd⟩ := h0d_ne
  obtain ⟨z₁, hfd, hg0⟩ := hd0_ne
  have h1 := alg_rel_eval_eq_of_valueMultiplicity_pos hf hg hnf hng hrel hf0 hgd
  have h2 := alg_rel_eval_eq_of_valueMultiplicity_pos hf hg hnf hng hrel hfd hg0
  rw [polyP_eval_zero a b c (by omega)] at h1 h2
  have hPd0 : (polyP a b c n).eval δ ≠ 0 := polyP_eval_deltaParam_ne_zero ha (by omega) hsep
  have hsq : (A ^ 2 - 1) * c = 0 := by
    linear_combination A * h1 + h2
  rcases mul_eq_zero.mp hsq with hA2 | hc0
  · rcases sq_eq_one_iff.mp (sub_eq_zero.mp hA2) with rfl | rfl
    · exact polyP_eval_deltaParam_ne_coe ha hb c hn (by linear_combination -h1)
    · exact polyP_eval_deltaParam_ne_neg ha b hn hc_excl (by linear_combination -h1)
  · exact hc hc0

/-- Full Subcase 2.2: under the Case 2 algebraic relation with swapped `S1` loci,
`f =ᶠ[codiscrete ℂ] g`. -/
theorem theorem_1_2_subcase22 {a b c A : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) (hsep : (polyP a b c n).Separable)
    (hc_excl : c ≠ -(b / (2 * (n : ℂ))) * (deltaParam a b n) ^ (n - 1))
    (hA0 : A ≠ 0) {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (h0d_eq : ∀ z : ℂ, 0 < valueMultiplicity f 0 z ↔
      0 < valueMultiplicity g (deltaParam a b n : ℂ) z)
    (hd0_eq : ∀ z : ℂ, 0 < valueMultiplicity f (deltaParam a b n : ℂ) z ↔
      0 < valueMultiplicity g 0 z)
    (hrel : ∀ᶠ z in codiscrete ℂ,
      A * (a * f z ^ n + b * f z ^ (n - 1) + c) = a * g z ^ n + b * g z ^ (n - 1) + c) :
    f =ᶠ[codiscrete ℂ] g := by
  set δ := deltaParam a b n
  by_cases h0d : ∃ z₀ : ℂ, 0 < valueMultiplicity f 0 z₀
  · by_cases hd0 : ∃ z₁ : ℂ, 0 < valueMultiplicity f (δ : ℂ) z₁
    · obtain ⟨z₀, hf0⟩ := h0d
      obtain ⟨z₁, hfd⟩ := hd0
      exact False.elim (theorem_1_2_subcase223 ha hb hc hn hsep hc_excl hf hg hnf hng
        ⟨z₀, hf0, (h0d_eq z₀).mp hf0⟩ ⟨z₁, hfd, (hd0_eq z₁).mp hfd⟩ hrel)
    · push Not at hd0
      have hfd_om : ∀ z : ℂ, valueMultiplicity f (δ : ℂ) z = 0 :=
        fun z ↦ Nat.eq_zero_of_le_zero (hd0 z)
      have hg0_om : ∀ z : ℂ, valueMultiplicity g 0 z = 0 := fun z ↦ by
        by_contra h; exact absurd ((hd0_eq z).mpr (Nat.pos_of_ne_zero h)) (by
          have := hd0 z; omega)
      exact False.elim (theorem_1_2_subcase2222 ha hb hc hn hc_excl hA0 hf hg hnf hng
        hfd_om hg0_om h0d_eq h0d hrel)
  · push Not at h0d
    have hf0_om : ∀ z : ℂ, valueMultiplicity f 0 z = 0 := fun z ↦ Nat.eq_zero_of_le_zero (h0d z)
    have hgd_om : ∀ z : ℂ, valueMultiplicity g (δ : ℂ) z = 0 := fun z ↦ by
      by_contra h; exact absurd ((h0d_eq z).mpr (Nat.pos_of_ne_zero h)) (by
        have := h0d z; omega)
    by_cases hd0 : ∃ z₁ : ℂ, 0 < valueMultiplicity f (δ : ℂ) z₁
    · exact False.elim (theorem_1_2_subcase2221 ha hb hc hn hc_excl hA0 hf hg hnf hng
        hf0_om hgd_om hd0_eq hd0 hrel)
    · push Not at hd0
      have hfd_om : ∀ z : ℂ, valueMultiplicity f (δ : ℂ) z = 0 :=
        fun z ↦ Nat.eq_zero_of_le_zero (hd0 z)
      have hg0_om : ∀ z : ℂ, valueMultiplicity g 0 z = 0 := fun z ↦ by
        by_contra h; exact absurd ((hd0_eq z).mpr (Nat.pos_of_ne_zero h)) (by
          have := hd0 z; omega)
      exact theorem_1_2_subcase221 ha hb hc hn hc_excl hA0 hf hg hnf hng
        hf0_om hfd_om hg0_om hgd_om hrel

end Subcase22

/-! ### Section 4: Main Theorem (`theorem_1_2`), Corollary (`corollary_1_2`), and Non-Vacuity -/

section MainResults

/-- **Three-set weighted uniqueness theorem**: for `n ≥ 3` and `a, b, c ∈ ℂ \ {0}` such that
`a z ^ n + b z ^ (n - 1) + c = 0` has no repeated root (`Separable`) and
`c ≠ -(b / (2 * n)) * (deltaParam a b n) ^ (n - 1)`, if two non-codiscretely-constant
meromorphic functions `f` and `g` on `ℂ` share `S1 = {0, deltaParam a b n}` with weight `0`,
`S2 = {z | a z ^ n + b z ^ (n - 1) + c = 0}` with weight `n`, and `S3 = {∞}` with weight `n - 2`,
then `f` and `g` coincide on `ℂ` outside a discrete set (`f =ᶠ[codiscrete ℂ] g`). -/
theorem theorem_1_2 {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {n : ℕ} (hn : 3 ≤ n)
    (hsep : (polyP a b c n).Separable)
    (hc_excl : c ≠ -(b / (2 * (n : ℂ))) * (deltaParam a b n) ^ (n - 1))
    {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hshare1 : ValueDistribution.ShareSetWithWeight f g (S1 a b n) 0)
    (hshare2 : ValueDistribution.ShareSetWithWeight f g (S2 a b c n) n)
    (hshare3 : ValueDistribution.ShareSetWithWeight f g S3 (n - 2)) :
    f =ᶠ[codiscrete ℂ] g := by
  by_cases hH : auxH a b c n f g =ᶠ[codiscrete ℂ] 0
  · obtain ⟨A, hA0, hrel⟩ :=
      theorem_1_2_case2_alg_relation ha hb hc hn hsep hf hg hnf hng hshare1 hshare2 hshare3 hH
    rcases case2_S1_dichotomy ha hb hc hn hsep hf hg hnf hng hshare1 hrel with
      ⟨h0_eq, hd_eq⟩ | ⟨h0d_eq, hd0_eq⟩
    · exact theorem_1_2_subcase21 ha hb hc hn hsep hc_excl hA0 hf hg hnf hng h0_eq hd_eq hrel
    · exact theorem_1_2_subcase22 ha hb hc hn hsep hc_excl hA0 hf hg hnf hng h0d_eq hd0_eq hrel
  · exact False.elim (theorem_1_2_case1_contra ha hb hc hn hsep hf hg hnf hng
      hshare1 hshare2 hshare3 hH)

/-- **Degree-three `(0, 3, 1)` three-set uniqueness specialization**: for `a, b, c ∈ ℂ \ {0}`
such that `a z ^ 3 + b z ^ 2 + c = 0` has no repeated root and `c ≠ -2 * b ^ 3 / (27 * a ^ 2)`,
any two non-codiscretely-constant meromorphic functions `f` and `g` sharing
`{0, -2 * b / (3 * a)}` with weight `0`, `{z | a z ^ 3 + b z ^ 2 + c = 0}` with weight `3`, and
`{∞}` with weight `1` coincide codiscretely on `ℂ`. -/
theorem corollary_1_2 {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsep : (polyP a b c 3).Separable)
    (hc_excl : c ≠ -2 * b ^ 3 / (27 * a ^ 2))
    {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hshare1 : ValueDistribution.ShareSetWithWeight f g
      ({(0 : WithTop ℂ), ((-2 * b / (3 * a) : ℂ) : WithTop ℂ)} : Set (WithTop ℂ)) 0)
    (hshare2 : ValueDistribution.ShareSetWithWeight f g
      ({w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ a * z ^ 3 + b * z ^ 2 + c = 0}) 3)
    (hshare3 : ValueDistribution.ShareSetWithWeight f g ({⊤} : Set (WithTop ℂ)) 1) :
    f =ᶠ[codiscrete ℂ] g := by
  have hS1_eq : S1 a b 3 = {(0 : WithTop ℂ), ((-2 * b / (3 * a) : ℂ) : WithTop ℂ)} := by
    rw [S1_def, deltaParam_deg_three]
  have hS2_eq : S2 a b c 3 =
      {w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ a * z ^ 3 + b * z ^ 2 + c = 0} := by
    simp [S2_def]
  have hc_excl' : c ≠ -(b / (2 * ((3 : ℕ) : ℂ))) * (deltaParam a b 3) ^ (3 - 1) := by
    rw [deltaParam_deg_three]
    intro h
    apply hc_excl
    rw [h]
    push_cast
    field_simp [ha]
    ring
  refine theorem_1_2 ha hb hc (by omega) hsep hc_excl' hf hg hnf hng ?_ ?_ ?_
  · rwa [hS1_eq]
  · rwa [hS2_eq]
  · rw [S3_def]
    exact hshare3

/-- Non-vacuity witness for `theorem_1_2`: the joint hypotheses of `theorem_1_2` are jointly
satisfied by `(a, b, c, n) = (1, 3, 1, 3)` and `f = g = Complex.tan`. -/
theorem theorem_1_2_nonvacuous :
    ∃ (a b c : ℂ) (n : ℕ) (f g : ℂ → ℂ),
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ 3 ≤ n ∧
      (polyP a b c n).Separable ∧
      c ≠ -(b / (2 * (n : ℂ))) * (deltaParam a b n) ^ (n - 1) ∧
      Meromorphic f ∧ Meromorphic g ∧
      (¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧
      (¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧
      ValueDistribution.ShareSetWithWeight f g (S1 a b n) 0 ∧
      ValueDistribution.ShareSetWithWeight f g (S2 a b c n) n ∧
      ValueDistribution.ShareSetWithWeight f g S3 (n - 2) := by
  refine ⟨1, 3, 1, 3, Complex.tan, Complex.tan,
    one_ne_zero, by norm_num, one_ne_zero, le_rfl, ?_, ?_,
    meromorphic_tan, meromorphic_tan,
    not_eventuallyEq_codiscrete_const_tan, not_eventuallyEq_codiscrete_const_tan,
    rfl, rfl, rfl⟩
  · rw [polyP_separable_iff_forall_eval_derivative_ne_zero one_ne_zero 3 1 (by omega)]
    intro z hz hdz
    rw [polyP_derivative_eq one_ne_zero 3 1 (by omega), deltaParam_deg_three] at hdz
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, polyP_eval] at hz hdz
    rcases mul_eq_zero.mp hdz with h3z | hzd
    · have hz0 : z = 0 := by linear_combination h3z / 3
      rw [hz0] at hz; norm_num at hz
    · have hzd' : z = -2 := by linear_combination hzd
      rw [hzd'] at hz; norm_num at hz
  · rw [deltaParam_deg_three]
    norm_num

end MainResults

end Papers.arxiv_2005_05780
