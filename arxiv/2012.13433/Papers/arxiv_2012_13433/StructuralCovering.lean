module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliaksei Semchankau, Dmitry Shabanov, Ilya
   Shkredov, "Number of $A+B\ne C$ solutions in abelian groups and application to counting
   independent sets in hypergraphs", arXiv:2012.13433, https://arxiv.org/abs/2012.13433.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13433.Defs
public import PaperLib.Combinatorics.Additive.AdditiveDimension
public import PaperLib.Combinatorics.Additive.Kneser

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Structural Popular-Sumset Lemmas, Chang's Theorem, and Bohr Covering

Formalization of Section 4 of `arXiv:2012.13433v1`:
- Lemma 1: `exists_subset_sdiff_disjoint_popularSub`.
- Theorem 9: `addDim_largeSpectrum_le`.
- Lemma 2 & Remark 1: `semchankau_levelSet_decomp`,
  `semchankau_levelSet_decomp_pairwiseDisjoint`, and `ZMod 3` sharpness counterexample
  `exists_semchankau_levelSet_one_delta_counterexample`.
- Propositions 1 & 2:
  `exists_bohrUnion_cover_disjoint_popularAdd_group`, `exists_bohrUnion_cover_disjoint_popularAdd`,
  `exists_bohrUnion_cover_compl_add`, and `ZMod 5` sharpness counterexamples
  `exists_bohrUnion_compl_add_zmod5_counterexample`,
  `exists_bohrUnion_popularAdd_zmod5_counterexample`, and
  `exists_bohrUnion_popularAdd_neg_rhs_zmod5_counterexample`.

## Main declarations

- `Papers.arxiv_2012_13433.exists_subset_sdiff_disjoint_popularSub`
- `Papers.arxiv_2012_13433.addDim_largeSpectrum_le`
- `Papers.arxiv_2012_13433.semchankau_levelSet_decomp`
- `Papers.arxiv_2012_13433.semchankau_levelSet_decomp_pairwiseDisjoint`
- `Papers.arxiv_2012_13433.exists_semchankau_levelSet_one_delta_counterexample`
- `Papers.arxiv_2012_13433.exists_bohrUnion_cover_disjoint_popularAdd_group`
- `Papers.arxiv_2012_13433.exists_bohrUnion_cover_disjoint_popularAdd`
- `Papers.arxiv_2012_13433.exists_bohrUnion_cover_compl_add`
- `Papers.arxiv_2012_13433.exists_bohrUnion_compl_add_zmod5_counterexample`
- `Papers.arxiv_2012_13433.exists_bohrUnion_popularAdd_zmod5_counterexample`
- `Papers.arxiv_2012_13433.exists_bohrUnion_popularAdd_neg_rhs_zmod5_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2012.13433v1`):
  - Section 4, Lemma 1 (`\label{l:struct}`, lines 589–600):
    `exists_subset_sdiff_disjoint_popularSub`.
  - Section 4, Theorem 9 (`\label{t:Chang}`, lines 618–625):
    `addDim_largeSpectrum_le`.
  - Section 4, Lemma 2 & Remark 1 (`\label{l:Semchankau}`, lines 630–686):
    `semchankau_levelSet_decomp`, `semchankau_levelSet_decomp_pairwiseDisjoint`,
    `exists_semchankau_levelSet_one_delta_counterexample`.
  - Section 4, Propositions 1 & 2 (`\label{p:Semchankau_A+B}`,
    lines 693–775): `exists_bohrUnion_cover_compl_add`,
    `exists_bohrUnion_cover_disjoint_popularAdd`,
    `exists_bohrUnion_cover_disjoint_popularAdd_group`,
    `exists_bohrUnion_compl_add_zmod5_counterexample`,
    `exists_bohrUnion_popularAdd_zmod5_counterexample`,
    `exists_bohrUnion_popularAdd_neg_rhs_zmod5_counterexample`.

## Formalization Notes

- Lemma 2 (`\label{l:Semchankau}`, lines 638–641) states boundary intervals of width `δ` rather
  than `3 * δ` (`exists_semchankau_levelSet_one_delta_counterexample`).
- Propositions 1 and 2 (`\label{p:Semchankau_A+B}`, lines
  693–775) require five aligned parameter/statement adjustments matching their proof (lines
  716–748), Lemma 2, and Theorem 8: (i) Markov threshold `(δ / 3) * p` gives `#Y ≤ 9 * ε ^ 2 *
  α ^ 2 * β * δ⁻¹ ^ 2 * p`; (ii) Bohr radius `(δ / 6) * (α * β) ^ (-1/2) / max 1 #Γ` matches
  `\Bohr(\Lambda, \zeta / |\Lambda|)` in proof line 731; (iii) disjointness from `A +_δ B` (resp.
  `A +_(η + δ) B`) and the resulting cardinality bound apply to `W \ Y` because Lemma 2 retains
  `Y' = W ∩ Y ⊆ Y`; (iv) Pollard's bound requires `√δ ≤ α, β` (resp. `√(η + δ) ≤ α, β` and
  `η + δ ≤ 1`); and (v) the printed upper bounds `p - |A| - |B| + 2 * p * √δ` and
  `p - |A| - |B| + 2 * p * √(η + δ)` omit the `max 0 (p - |A| - |B|)` clamp and `+ 1` ceiling
  rounding term from Theorem 8 (`exists_bohrUnion_compl_add_zmod5_counterexample`,
  `exists_bohrUnion_popularAdd_zmod5_counterexample`,
  `exists_bohrUnion_popularAdd_neg_rhs_zmod5_counterexample`).
-/

@[expose] public section

open Finset Filter
open scoped BigOperators Pointwise ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2012_13433

/-! ### Lemma 1: Robust Popular Difference Lemma -/

section PopularDifference

private lemma sum_addConvolution_neg_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X' Y Z : Finset G) :
    ∑ x ∈ X', Z.addConvolution (-Y) x = ∑ z ∈ Z, #{ab ∈ X' ×ˢ Y | ab.1 + ab.2 = z} := by
  have h1 : ∀ x ∈ X', Z.addConvolution (-Y) x = #{yz ∈ Z ×ˢ Y | yz.1 - yz.2 = x} := by
    intro x _; rw [← Finset.card_add_eq]
    refine Finset.card_nbij' (fun zw ↦ (zw.1, -zw.2)) (fun zy ↦ (zy.1, -zy.2))
      (fun zw hzw ↦ ?_) (fun zy hzy ↦ ?_) (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_neg] at hzw ⊢
      rcases hzw with ⟨⟨hz, y, hy, hy2⟩, hsum⟩
      rw [← hy2] at hsum ⊢
      exact ⟨⟨hz, by simpa using hy⟩, by simpa [sub_eq_add_neg] using hsum⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_neg] at hzy ⊢
      exact ⟨⟨hzy.1.1, ⟨zy.2, hzy.1.2, rfl⟩⟩, by rw [← sub_eq_add_neg]; exact hzy.2⟩
  rw [Finset.sum_congr rfl h1]
  have htot : ∑ x ∈ X', #{yz ∈ Z ×ˢ Y | yz.1 - yz.2 = x} =
      #(((X' ×ˢ Y) ×ˢ Z).filter fun xyz ↦ xyz.1.1 + xyz.1.2 = xyz.2) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun xyz : (G × G) × G ↦ xyz.1.1)
      (t := X') (fun xyz hxyz ↦
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hxyz).1).1).1)]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    refine Finset.card_nbij' (fun yz ↦ ((x, yz.2), yz.1)) (fun xyz ↦ (xyz.2, xyz.1.2))
      (fun yz hyz ↦ ?_) (fun xyz hxyz ↦ ?_) (fun _ _ ↦ rfl) (fun xyz hxyz ↦ ?_)
    · dsimp only
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hyz
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
        Finset.mem_product]
      exact ⟨⟨⟨⟨hx, hyz.1.2⟩, hyz.1.1⟩, by dsimp only; rw [← hyz.2]; abel⟩, rfl⟩
    · dsimp only
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
        Finset.mem_product] at hxyz
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      rcases hxyz with ⟨⟨⟨⟨hxX, hyY⟩, hzZ⟩, hsum⟩, hxz⟩
      exact ⟨⟨hzZ, hyY⟩, by dsimp only; rw [← hxz, ← hsum]; abel⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at hxyz
      exact Prod.ext (Prod.ext hxyz.2.symm rfl) rfl
  rw [htot, Finset.card_eq_sum_card_fiberwise (f := fun xyz : (G × G) × G ↦ xyz.2)
    (t := Z) (fun xyz hxyz ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hxyz).1).2)]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  refine Finset.card_nbij' (fun xyz ↦ xyz.1) (fun xy ↦ (xy, z))
    (fun xyz hxyz ↦ ?_) (fun xy hxy ↦ ?_) (fun xyz hxyz ↦ ?_) (fun _ _ ↦ rfl)
  · dsimp only
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hxyz
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    rcases hxyz with ⟨⟨⟨hxy, _⟩, hsum⟩, hxz⟩
    exact ⟨Finset.mem_product.mp hxy, hsum.trans hxz⟩
  · dsimp only
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hxy
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨Finset.mem_product.mpr hxy.1, hz⟩, by dsimp only; exact hxy.2⟩, rfl⟩
  · rw [Finset.mem_coe, Finset.mem_filter] at hxyz
    exact Prod.ext rfl hxyz.2.symm

/-- **Lemma 1**: if `X, Y, Z ⊆ G` satisfy `|X| ≥ ε |G|` and
`Disjoint Z (popularSumset X Y δ)` with `0 < δ`, `0 < ε`, `1 < T`, then there exists `X' ⊆ X`
with `|X'| ≤ |X| / T` such that `Disjoint (X \ X') (popularSumset Z (-Y) (δ * T / ε))`. -/
theorem exists_subset_sdiff_disjoint_popularSub {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {X Y Z : Finset G} (hX : X.Nonempty)
    {δ ε T : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hT : 1 < T)
    (hX_dens : ε * (Fintype.card G : ℝ) ≤ #X) (hdisj : Disjoint Z (popularSumset X Y δ)) :
    ∃ X' : Finset G, X' ⊆ X ∧ (#X' : ℝ) ≤ (#X : ℝ) / T ∧
      Disjoint (X \ X') (popularSumset Z (-Y) (δ * T / ε)) := by
  let η : ℝ := δ * T / ε
  let X' : Finset G := X ∩ popularSumset Z (-Y) η
  refine ⟨X', Finset.inter_subset_left, ?_, ?_⟩
  · have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hX.card_pos (Finset.card_le_univ X))
    have hZ_bound : ∀ z ∈ Z, (X.addConvolution Y z : ℝ) ≤ δ * (Fintype.card G : ℝ) := by
      intro z hz; have hnot := Finset.disjoint_left.mp hdisj hz
      rw [mem_popularSumset_iff, not_le] at hnot; exact hnot.le
    have hdouble :
        (#X' : ℝ) * (η * (Fintype.card G : ℝ)) ≤ (#Z : ℝ) * (δ * (Fintype.card G : ℝ)) := by
      calc (#X' : ℝ) * (η * (Fintype.card G : ℝ))
          = ∑ _x ∈ X', η * (Fintype.card G : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ X', (Z.addConvolution (-Y) x : ℝ) :=
            Finset.sum_le_sum fun x hx ↦ mem_popularSumset_iff.mp (Finset.mem_inter.mp hx).2
        _ = ∑ z ∈ Z, (#{ab ∈ X' ×ˢ Y | ab.1 + ab.2 = z} : ℝ) := by
            exact_mod_cast sum_addConvolution_neg_eq X' Y Z
        _ ≤ ∑ z ∈ Z, (X.addConvolution Y z : ℝ) := by
            refine Finset.sum_le_sum fun z _ ↦ ?_; rw [← Finset.card_add_eq]
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
              (Finset.product_subset_product_left Finset.inter_subset_left))
        _ ≤ ∑ _z ∈ Z, δ * (Fintype.card G : ℝ) := Finset.sum_le_sum hZ_bound
        _ = (#Z : ℝ) * (δ * (Fintype.card G : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hZ_le_N : (#Z : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast Finset.card_le_univ Z
    have h1 : (#X' : ℝ) * (η * (Fintype.card G : ℝ)) ≤
        (Fintype.card G : ℝ) * (δ * (Fintype.card G : ℝ)) :=
      hdouble.trans (mul_le_mul_of_nonneg_right hZ_le_N (by positivity))
    have h2 : (#X' : ℝ) * η ≤ (Fintype.card G : ℝ) * δ :=
      le_of_mul_le_mul_right (by linarith : ((#X' : ℝ) * η) * (Fintype.card G : ℝ) ≤
        ((Fintype.card G : ℝ) * δ) * (Fintype.card G : ℝ)) hNpos
    have h3 : (#X' : ℝ) * T ≤ ε * (Fintype.card G : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h2 hε.le
      have hlhs : (#X' : ℝ) * η * ε = ((#X' : ℝ) * T) * δ := by dsimp [η]; field_simp [hε.ne']
      have hrhs : (Fintype.card G : ℝ) * δ * ε = (ε * (Fintype.card G : ℝ)) * δ := by ring
      rw [hlhs, hrhs] at hmul; exact le_of_mul_le_mul_right hmul hδ
    rw [le_div_iff₀ (by linarith)]; linarith
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx1).1, hx2⟩)

end PopularDifference

/-! ### Theorem 9: Chang's Theorem -/

section ChangTheorem

private lemma cosh_le_exp_half_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have h1 := Real.exp_bound hx (by decide : 0 < 4)
  have h2 := Real.exp_bound (by simpa using hx : |-x| ≤ 1) (by decide : 0 < 4)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.succ_eq_add_one] at h1 h2
  have habs4 : |x| ^ 4 = x ^ 4 := by calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    _ = x ^ 4 := by rw [sq_abs]; ring
  have hb1 : Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * (5 / 96) := by
    have hsub := (abs_sub_le_iff.mp h1).1; rw [habs4] at hsub; linarith
  have hb2 : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 * (5 / 96) := by
    have hsub := (abs_sub_le_iff.mp h2).1; rw [abs_neg, habs4] at hsub; linarith
  have h4 : 0 ≤ x ^ 4 := by positivity
  have hcosh_le : Real.cosh x ≤ 1 + (x ^ 2 / 2) + (x ^ 2 / 2) ^ 2 / 2 := by
    rw [Real.cosh_eq]; linarith
  have hexp_ge : 1 + (x ^ 2 / 2) + (x ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ x ^ 2 / 2 by positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    linarith
  exact hcosh_le.trans hexp_ge

private lemma exp_sub_half_sq_le_one_add_tanh_mul {t u : ℝ} (ht : |t| ≤ 1) (hu : |u| ≤ 1) :
    Real.exp (t * u - t ^ 2 / 2) ≤ 1 + Real.tanh t * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t))
    (by linarith [(abs_le.mp hu).1] : 0 ≤ (1 + u) / 2)
    (by linarith [(abs_le.mp hu).2] : 0 ≤ (1 - u) / 2) (by ring)
  simp only [smul_eq_mul] at hconv
  have hcp : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hconv' : Real.exp (t * u) ≤ Real.cosh t * (1 + Real.tanh t * u) := by
    rw [show (1 + u) / 2 * t + (1 - u) / 2 * -t = t * u by ring] at hconv
    have hident : (1 + u) / 2 * Real.exp t + (1 - u) / 2 * Real.exp (-t) =
        Real.cosh t * (1 + Real.tanh t * u) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_eq, Real.sinh_eq]; field_simp [hcp]; ring
    linarith
  have h1tu_nn : 0 ≤ 1 + Real.tanh t * u := by
    have hlt1 : |Real.tanh t| ≤ 1 := by
      rw [abs_le, Real.tanh_eq_sinh_div_cosh]
      have hcp' := Real.cosh_pos t; have hsq := Real.cosh_sq_sub_sinh_sq t
      exact ⟨(le_div_iff₀ hcp').mpr (by nlinarith), (div_le_iff₀ hcp').mpr (by nlinarith)⟩
    nlinarith [(abs_le.mp hlt1).1, (abs_le.mp hlt1).2, (abs_le.mp hu).1, (abs_le.mp hu).2]
  calc Real.exp (t * u - t ^ 2 / 2)
      = Real.exp (t * u) * (Real.exp (t ^ 2 / 2))⁻¹ := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
    _ ≤ (Real.cosh t * (1 + Real.tanh t * u)) * (Real.cosh t)⁻¹ := by
        gcongr; exact cosh_le_exp_half_sq ht
    _ = 1 + Real.tanh t * u := by field_simp [hcp]

private lemma riesz_product_sum_eq_card {G : Type*} [AddCommGroup G] [Fintype G]
    {Λ : Finset (AddChar G ℂ)} (hΛ : AddDissociated (Λ : Set (AddChar G ℂ)))
    (ω : AddChar G ℂ → ℂ) (r : ℝ) :
    ∑ x : G, ∏ ψ ∈ Λ, (1 + r * (ω ψ * ψ x).re) = (Fintype.card G : ℝ) := by
  classical
  apply Complex.ofReal_injective; push_cast
  let coeff : AddChar G ℂ → ℤ → ℂ := fun ψ k ↦
    if k = 0 then 1 else if k = 1 then (r : ℂ) / 2 * ω ψ
    else (r : ℂ) / 2 * (starRingEnd ℂ) (ω ψ)
  let K : Finset ℤ := {-1, 0, 1}
  have hfactor : ∀ (ψ : AddChar G ℂ) (x : G),
      ((1 + r * (ω ψ * ψ x).re : ℝ) : ℂ) = ∑ k ∈ K, coeff ψ k * (k • ψ) x := by
    intro ψ x
    have hK_sum : ∑ k ∈ K, coeff ψ k * (k • ψ) x =
        coeff ψ (-1) * ((-1 : ℤ) • ψ) x + coeff ψ 0 * ((0 : ℤ) • ψ) x +
          coeff ψ 1 * ((1 : ℤ) • ψ) x := by
      dsimp [K]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hK_sum, show ((-1 : ℤ) • ψ) x = (starRingEnd ℂ) (ψ x) by
        rw [neg_smul, one_smul, AddChar.neg_apply, AddChar.map_neg_eq_conj],
      show ((0 : ℤ) • ψ) x = 1 by simp, show ((1 : ℤ) • ψ) x = ψ x by simp]
    simp only [coeff, show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte,
      one_ne_zero, mul_one]
    have hre : ((ω ψ * ψ x).re : ℂ) =
        (ω ψ * ψ x + (starRingEnd ℂ) (ω ψ) * (starRingEnd ℂ) (ψ x)) / 2 := by
      have h := Complex.add_conj (ω ψ * ψ x)
      rw [map_mul] at h; push_cast at h; linear_combination -h / 2
    push_cast; rw [hre]; ring
  have hprod_sum : ∀ x : G, (∏ ψ ∈ Λ, (1 + (r : ℂ) * ((ω ψ * ψ x).re : ℂ))) =
      ∑ σ ∈ Fintype.piFinset (fun _ : Λ ↦ K),
        ∏ ψ ∈ Λ.attach, coeff ψ.1 (σ ψ) * (σ ψ • ψ.1) x := by
    intro x
    have hfactor' : ∀ ψ : AddChar G ℂ,
        (1 + (r : ℂ) * ((ω ψ * ψ x).re : ℂ)) = ∑ k ∈ K, coeff ψ k * (k • ψ) x := by
      intro ψ
      simpa using hfactor ψ x
    simp_rw [hfactor']
    rw [← Finset.prod_attach Λ (fun ψ ↦ ∑ k ∈ K, coeff ψ k * (k • ψ) x),
      ← Finset.univ_eq_attach, Finset.prod_univ_sum]
  simp_rw [hprod_sum]; rw [Finset.sum_comm]
  have hchar_sum : ∀ σ ∈ Fintype.piFinset (fun _ : Λ ↦ K),
      ∑ x : G, ∏ ψ ∈ Λ.attach, coeff ψ.1 (σ ψ) * (σ ψ • ψ.1) x =
        if ∀ ψ : Λ, σ ψ = 0 then (Fintype.card G : ℂ) else 0 := by
    intro σ hσ
    have hprod : ∀ x : G, (∏ ψ ∈ Λ.attach, coeff ψ.1 (σ ψ) * (σ ψ • ψ.1) x) =
        (∏ ψ ∈ Λ.attach, coeff ψ.1 (σ ψ)) * (∑ ψ ∈ Λ.attach, σ ψ • ψ.1) x := by
      intro x; rw [Finset.prod_mul_distrib, AddChar.sum_apply]
    have hsum_char : ∑ x : G, (∑ ψ ∈ Λ.attach, σ ψ • ψ.1) x =
        if (∑ ψ ∈ Λ.attach, σ ψ • ψ.1) = 0 then (Fintype.card G : ℂ) else 0 := by
      have h := AddChar.sum_star_mul_eq_ite (χ := (0 : AddChar G ℂ))
        (ψ := ∑ ψ ∈ Λ.attach, σ ψ • ψ.1)
      simpa [eq_comm] using h
    simp_rw [hprod, ← Finset.mul_sum, hsum_char]
    split_ifs with hzero hσ0 hσ0
    · rw [Finset.prod_eq_one fun ψ _ ↦ by simp [coeff, hσ0 ψ], one_mul]
    · exfalso; apply hσ0; intro ψ
      have hμ : ∀ φ ∈ Λ, (if h : φ ∈ Λ then σ ⟨φ, h⟩ else 0) = -1 ∨
          (if h : φ ∈ Λ then σ ⟨φ, h⟩ else 0) = 0 ∨
          (if h : φ ∈ Λ then σ ⟨φ, h⟩ else 0) = 1 := by
        intro φ hφ
        have hmem := Fintype.mem_piFinset.mp hσ ⟨φ, hφ⟩
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h <;> simp only [h, hφ, ↓reduceDIte, true_or, or_true]
      have hsum_eq : ∑ φ ∈ Λ, (if h : φ ∈ Λ then σ ⟨φ, h⟩ else 0) • φ = 0 := by
        rw [← Finset.sum_attach Λ]; simpa using hzero
      simpa [ψ.2] using (addDissociated_iff_forall_coeff.mp hΛ) _ hμ hsum_eq ψ.1 ψ.2
    · exfalso; exact hzero (Finset.sum_eq_zero fun ψ _ ↦ by simp [hσ0 ψ])
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hchar_sum]
  simp_rw [← funext_iff]
  rw [Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun hnot ↦ absurd (Fintype.mem_piFinset.mpr fun _ ↦ by simp [K]) hnot]

/-- **Theorem 9 (`\label{t:Chang}`, Chang's theorem)**: for any finite additive abelian group `G`,
nonempty subset `A ⊆ G`, and `ε ∈ (0, 1]`, the additive dimension of `AddChar.largeSpectrum A ε`
satisfies `dim(Spec_ε(A)) ≤ 2 ε⁻² log₂(|G| / |A|)`. -/
theorem addDim_largeSpectrum_le {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} (hA : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((AddChar.largeSpectrum A ε).addDim : ℝ) ≤
      2 * ε⁻¹ ^ 2 * Real.logb 2 ((Fintype.card G : ℝ) / (#A : ℝ)) := by
  classical
  obtain ⟨Λ, hΛ_sub, hΛ_diss, hΛ_card⟩ :=
    Finset.exists_addDissociated_card_eq_addDim (AddChar.largeSpectrum A ε)
  rw [← hΛ_card]
  let ω : AddChar G ℂ → ℂ := fun ψ ↦
    if h : ψ.charSum A = 0 then 1 else star (ψ.charSum A) / (‖ψ.charSum A‖ : ℂ)
  have hω_norm : ∀ ψ : AddChar G ℂ, ‖ω ψ‖ = 1 := by
    intro ψ; dsimp [ω]; split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hω_sum : ∀ ψ ∈ Λ, ε * (#A : ℝ) ≤ ∑ a ∈ A, (ω ψ * ψ a).re := by
    intro ψ hψ; have hspec := AddChar.mem_largeSpectrum_iff.mp (hΛ_sub hψ)
    rw [show ∑ a ∈ A, (ω ψ * ψ a).re = (ω ψ * ψ.charSum A).re by
      rw [AddChar.charSum_def, Finset.mul_sum, Complex.re_sum]]
    dsimp [ω]; split_ifs with h0
    · rw [h0, norm_zero] at hspec
      have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
      have : 0 < ε * (#A : ℝ) := mul_pos hε0 hApos; linarith
    · have hnz : (‖ψ.charSum A‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have hmul : star (ψ.charSum A) / (‖ψ.charSum A‖ : ℂ) * ψ.charSum A =
          (‖ψ.charSum A‖ : ℂ) := by
        rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq,
          mul_div_cancel_right₀ _ hnz]
      change ε * (#A : ℝ) ≤ (star (ψ.charSum A) / (‖ψ.charSum A‖ : ℂ) * ψ.charSum A).re
      rw [hmul, Complex.ofReal_re]; exact hspec
  let r : ℝ := Real.tanh ε
  let P : G → ℝ := fun x ↦ ∏ ψ ∈ Λ, (1 + r * (ω ψ * ψ x).re)
  have hr_abs : |r| ≤ 1 := by
    rw [abs_le]; dsimp [r]; rw [Real.tanh_eq_sinh_div_cosh]
    have hcp := Real.cosh_pos ε; have hsq := Real.cosh_sq_sub_sinh_sq ε
    exact ⟨(le_div_iff₀ hcp).mpr (by nlinarith), (div_le_iff₀ hcp).mpr (by nlinarith)⟩
  have hP_nonneg : ∀ x : G, 0 ≤ P x := fun x ↦ Finset.prod_nonneg fun ψ _ ↦ by
    have hc : |(ω ψ * ψ x).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hω_norm, ψ.norm_apply, mul_one])
    nlinarith [(abs_le.mp hr_abs).1, (abs_le.mp hr_abs).2, (abs_le.mp hc).1, (abs_le.mp hc).2]
  have hP_lower_pt : ∀ a ∈ A,
      Real.exp (ε * (∑ ψ ∈ Λ, (ω ψ * ψ a).re) - ε ^ 2 / 2 * (#Λ : ℝ)) ≤ P a := by
    intro a _
    have harg : ε * (∑ ψ ∈ Λ, (ω ψ * ψ a).re) - ε ^ 2 / 2 * (#Λ : ℝ) =
        ∑ ψ ∈ Λ, (ε * (ω ψ * ψ a).re - ε ^ 2 / 2) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [harg, Real.exp_sum]
    have hprod_le : ∀ s : Finset (AddChar G ℂ),
        ∏ ψ ∈ s, Real.exp (ε * (ω ψ * ψ a).re - ε ^ 2 / 2) ≤
          ∏ ψ ∈ s, (1 + r * (ω ψ * ψ a).re) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert ψ s hψ ih =>
        rw [Finset.prod_insert hψ, Finset.prod_insert hψ]
        have hc : |(ω ψ * ψ a).re| ≤ 1 :=
          (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hω_norm, ψ.norm_apply, mul_one])
        exact mul_le_mul (exp_sub_half_sq_le_one_add_tanh_mul (by rwa [abs_of_pos hε0]) hc) ih
          (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
          (le_trans (Real.exp_nonneg _)
            (exp_sub_half_sq_le_one_add_tanh_mul (by rwa [abs_of_pos hε0]) hc))
    exact hprod_le Λ
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hjensen : (#A : ℝ) * Real.exp ((#A : ℝ)⁻¹ *
      ∑ a ∈ A, (ε * (∑ ψ ∈ Λ, (ω ψ * ψ a).re) - ε ^ 2 / 2 * (#Λ : ℝ))) ≤ ∑ a ∈ A, P a := by
    have hconv := convexOn_exp.map_sum_le (t := A) (w := fun _ ↦ (#A : ℝ)⁻¹)
      (p := fun a ↦ ε * (∑ ψ ∈ Λ, (ω ψ * ψ a).re) - ε ^ 2 / 2 * (#Λ : ℝ))
      (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hApos.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    calc (#A : ℝ) * Real.exp ((#A : ℝ)⁻¹ *
            ∑ a ∈ A, (ε * (∑ ψ ∈ Λ, (ω ψ * ψ a).re) - ε ^ 2 / 2 * (#Λ : ℝ)))
        ≤ (#A : ℝ) * ((#A : ℝ)⁻¹ *
            ∑ a ∈ A, Real.exp (ε * (∑ ψ ∈ Λ, (ω ψ * ψ a).re) - ε ^ 2 / 2 * (#Λ : ℝ))) :=
          mul_le_mul_of_nonneg_left hconv hApos.le
      _ = ∑ a ∈ A, Real.exp (ε * (∑ ψ ∈ Λ, (ω ψ * ψ a).re) - ε ^ 2 / 2 * (#Λ : ℝ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hApos.ne', one_mul]
      _ ≤ ∑ a ∈ A, P a := Finset.sum_le_sum hP_lower_pt
  have hexp_arg : ε ^ 2 / 2 * (#Λ : ℝ) ≤
      (#A : ℝ)⁻¹ * ∑ a ∈ A, (ε * (∑ ψ ∈ Λ, (ω ψ * ψ a).re) - ε ^ 2 / 2 * (#Λ : ℝ)) := by
    have hsum_lb : ε * (#A : ℝ) * (#Λ : ℝ) ≤ ∑ a ∈ A, ∑ ψ ∈ Λ, (ω ψ * ψ a).re := by
      rw [Finset.sum_comm]
      calc ε * (#A : ℝ) * (#Λ : ℝ)
          = ∑ _ψ ∈ Λ, ε * (#A : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ ψ ∈ Λ, ∑ a ∈ A, (ω ψ * ψ a).re := Finset.sum_le_sum hω_sum
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      le_inv_mul_iff₀ hApos]
    have := mul_le_mul_of_nonneg_left hsum_lb hε0.le; nlinarith
  have hexp_le : Real.exp (ε ^ 2 / 2 * (#Λ : ℝ)) ≤ (Fintype.card G : ℝ) / (#A : ℝ) := by
    rw [le_div_iff₀ hApos, mul_comm]
    calc (#A : ℝ) * Real.exp (ε ^ 2 / 2 * (#Λ : ℝ))
        ≤ (#A : ℝ) * Real.exp ((#A : ℝ)⁻¹ *
            ∑ a ∈ A, (ε * (∑ ψ ∈ Λ, (ω ψ * ψ a).re) - ε ^ 2 / 2 * (#Λ : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hApos.le
      _ ≤ ∑ a ∈ A, P a := hjensen
      _ ≤ ∑ x : G, P x := Finset.sum_le_univ_sum_of_nonneg hP_nonneg
      _ = (Fintype.card G : ℝ) := riesz_product_sum_eq_card hΛ_diss ω r
  have hlog_le : ε ^ 2 / 2 * (#Λ : ℝ) ≤ Real.log ((Fintype.card G : ℝ) / (#A : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le; rwa [Real.log_exp] at h
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hscaled : ε ^ 2 / 2 * (#Λ : ℝ) ≤ Real.logb 2 ((Fintype.card G : ℝ) / (#A : ℝ)) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
    have hmul : ε ^ 2 / 2 * (#Λ : ℝ) * Real.log 2 ≤ ε ^ 2 / 2 * (#Λ : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2_le1 (by positivity)
    linarith
  calc (#Λ : ℝ) = 2 * ε⁻¹ ^ 2 * (ε ^ 2 / 2 * (#Λ : ℝ)) := by field_simp [hε0.ne']
    _ ≤ 2 * ε⁻¹ ^ 2 * Real.logb 2 ((Fintype.card G : ℝ) / (#A : ℝ)) :=
        mul_le_mul_of_nonneg_left hscaled (by positivity)

end ChangTheorem

/-! ### Lemma 2 & Remark 1: Semchankau's Level-Set Decomposition and Counterexample -/

section LevelSetDecomposition

/-- **Lemma 2**: if `S` covers `G`, `|f x - g x| ≤ δ` for `x ∉ Y`, and
`|g x - g y| ≤ δ` on each `S j`, then the union of all sets `S j` meeting `X \ Y` (where
`X = {x | f x ∈ [α, β]}`) decomposes as `((X \ Y) ∪ Y') ∪ E' ∪ E''` with `Y' ⊆ Y`,
`E' ⊆ {x | f x ∈ [α - 3 * δ, α)}`, and `E'' ⊆ {x | f x ∈ (β, β + 3 * δ]}`. -/
theorem semchankau_levelSet_decomp {G ι : Type*} {δ α β : ℝ}
    (Y : Set G) (f g : G → ℝ) (S : ι → Set G)
    (hcov : ∀ x, ∃ j, x ∈ S j) (hfg : ∀ x ∉ Y, |f x - g x| ≤ δ)
    (hg : ∀ j, ∀ x ∈ S j, ∀ y ∈ S j, |g x - g y| ≤ δ) :
    let X : Set G := {x | f x ∈ Set.Icc α β}
    let E_minus : Set G := {x | f x ∈ Set.Ico (α - 3 * δ) α}
    let E_plus : Set G := {x | f x ∈ Set.Ioc β (β + 3 * δ)}
    ∃ Y' ⊆ Y, ∃ E' ⊆ E_minus, ∃ E'' ⊆ E_plus,
      (⋃ j ∈ {j | (S j ∩ (X \ Y)).Nonempty}, S j) = ((X \ Y) ∪ Y') ∪ E' ∪ E'' := by
  dsimp only
  let X : Set G := {x | f x ∈ Set.Icc α β}
  let E_minus : Set G := {x | f x ∈ Set.Ico (α - 3 * δ) α}
  let E_plus : Set G := {x | f x ∈ Set.Ioc β (β + 3 * δ)}
  let U : Set G := ⋃ j ∈ {j | (S j ∩ (X \ Y)).Nonempty}, S j
  refine ⟨Y ∩ U, Set.inter_subset_left, E_minus ∩ U, Set.inter_subset_left,
    E_plus ∩ U, Set.inter_subset_left, ?_⟩
  ext x; simp only [Set.mem_union, Set.mem_inter_iff]
  constructor
  · intro hxU
    rcases hxU with ⟨_, ⟨j, rfl⟩, _, ⟨⟨x₀, hx₀S, hx₀XY⟩, rfl⟩, hxS⟩
    have hxU' : x ∈ U := Set.mem_iUnion₂.mpr ⟨j, ⟨x₀, hx₀S, hx₀XY⟩, hxS⟩
    by_cases hxY : x ∈ Y
    · exact Or.inl (Or.inl (Or.inr ⟨hxY, hxU'⟩))
    · have h1 := abs_le.mp (hfg x hxY); have h2 := abs_le.mp (hg j x hxS x₀ hx₀S)
      have h3 := abs_le.mp (hfg x₀ hx₀XY.2); have hf₀ : α ≤ f x₀ ∧ f x₀ ≤ β := hx₀XY.1
      have hlo : α - 3 * δ ≤ f x := by linarith
      have hhi : f x ≤ β + 3 * δ := by linarith
      rcases lt_or_ge (f x) α with hlt | hge
      · exact Or.inl (Or.inr ⟨⟨hlo, hlt⟩, hxU'⟩)
      · rcases le_or_gt (f x) β with hle | hgt
        · exact Or.inl (Or.inl (Or.inl ⟨⟨hge, hle⟩, hxY⟩))
        · exact Or.inr ⟨⟨hgt, hhi⟩, hxU'⟩
  · rintro (((hxXY | ⟨_, hxU1⟩) | ⟨_, hxU2⟩) | ⟨_, hxU3⟩)
    · obtain ⟨j, hj⟩ := hcov x; exact Set.mem_iUnion₂.mpr ⟨j, ⟨x, hj, hxXY⟩, hj⟩
    · exact hxU1
    · exact hxU2
    · exact hxU3

/-- **Remark 1**: when the covering family `S` is pairwise disjoint, the subcollection
`{j | (S j ∩ (X \ Y)).Nonempty}` appearing in `semchankau_levelSet_decomp` remains pairwise
disjoint. -/
theorem semchankau_levelSet_decomp_pairwiseDisjoint {G ι : Type*} {α β : ℝ}
    (Y : Set G) (f : G → ℝ) (S : ι → Set G) (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    ({j | (S j ∩ ({x | f x ∈ Set.Icc α β} \ Y)).Nonempty} : Set ι).PairwiseDisjoint S :=
  fun _ _ _ _ hij ↦ hdisj hij

/-- Counterexample on `ZMod 3` showing that replacing `3 * δ` by `1 * δ` in Lemma 2 fails even
for `Y = ∅` and a single-set partition `S 0 = Set.univ`. -/
theorem exists_semchankau_levelSet_one_delta_counterexample :
    ∃ (Y : Set (ZMod 3)) (f g : ZMod 3 → ℝ) (S : Unit → Set (ZMod 3)),
      (∀ x, ∃ j, x ∈ S j) ∧ (Pairwise fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ x ∉ Y, |f x - g x| ≤ 1) ∧ (∀ j, ∀ x ∈ S j, ∀ y ∈ S j, |g x - g y| ≤ 1) ∧
      let X : Set (ZMod 3) := {x | f x ∈ Set.Icc (0 : ℝ) 0}
      let E_minus_1 : Set (ZMod 3) := {x | f x ∈ Set.Ico ((0 : ℝ) - 1) 0}
      let E_plus_1 : Set (ZMod 3) := {x | f x ∈ Set.Ioc (0 : ℝ) (0 + 1)}
      ∀ Y' ⊆ Y, ∀ E' ⊆ E_minus_1, ∀ E'' ⊆ E_plus_1,
        (⋃ j ∈ {j | (S j ∩ (X \ Y)).Nonempty}, S j) ≠ ((X \ Y) ∪ Y') ∪ E' ∪ E'' := by
  let f : ZMod 3 → ℝ := fun x ↦ if x = 1 then 3 else 0
  let g : ZMod 3 → ℝ := fun x ↦ if x = 1 then 2 else 1
  refine ⟨∅, f, g, fun _ ↦ Set.univ, fun x ↦ ⟨(), trivial⟩,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_, ?_, ?_⟩
  · intro x _
    fin_cases x <;> dsimp [f, g] <;> split_ifs <;> norm_num
  · intro _ x _ y _
    fin_cases x <;> fin_cases y <;> dsimp [g] <;> split_ifs <;> norm_num
  · dsimp only; intro Y' hY' E' hE' E'' hE'' heq
    have h1_mem : (1 : ZMod 3) ∈ ⋃ j ∈ {j : Unit | (Set.univ ∩ ({x | f x ∈ Set.Icc (0 : ℝ) 0} \
        (∅ : Set (ZMod 3)))).Nonempty}, (Set.univ : Set (ZMod 3)) :=
      Set.mem_iUnion₂.mpr ⟨(), ⟨0, trivial, by simp [f], id⟩, trivial⟩
    rw [heq] at h1_mem
    rcases h1_mem with ((hX | hY1) | hE1) | hE2
    · simp [f] at hX
    · exact hY' hY1
    · have hmem := hE' hE1
      change (0 - 1 ≤ f 1) ∧ f 1 < 0 at hmem
      simp only [f, ↓reduceIte] at hmem
      linarith [hmem.2]
    · have := hE'' hE2; simp [f] at this

end LevelSetDecomposition

/-! ### Propositions 1 and 2: Bohr-Union Covering of Sumset Complements -/

section BohrCovering

private lemma norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) : ‖(∏ i ∈ s, z i) - 1‖ ≤ ∑ i ∈ s, ‖z i - 1‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      show z a * (∏ i ∈ s, z i) - 1 = z a * ((∏ i ∈ s, z i) - 1) + (z a - 1) by ring]
    calc ‖z a * ((∏ i ∈ s, z i) - 1) + (z a - 1)‖
        ≤ ‖z a * ((∏ i ∈ s, z i) - 1)‖ + ‖z a - 1‖ := norm_add_le _ _
      _ = ‖(∏ i ∈ s, z i) - 1‖ + ‖z a - 1‖ := by
          rw [norm_mul, hz a (Finset.mem_insert_self a s), one_mul]
      _ ≤ (∑ i ∈ s, ‖z i - 1‖) + ‖z a - 1‖ := by
          gcongr; exact ih fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)
      _ = ‖z a - 1‖ + ∑ i ∈ s, ‖z i - 1‖ := add_comm _ _

private lemma norm_char_sub_one_le_of_mem_bohr {G : Type*} [AddCommGroup G] [Fintype G]
    {Γ : Finset (AddChar G ℂ)} {r : ℝ} (hr : 0 ≤ r) {b : G} (hb : b ∈ AddChar.bohrFinset Γ r)
    {χ : AddChar G ℂ} {μ : AddChar G ℂ → ℤ}
    (hμ : ∀ ψ, μ ψ = -1 ∨ μ ψ = 0 ∨ μ ψ = 1) (hχ : ∑ ψ ∈ Γ, μ ψ • ψ = χ) :
    ‖χ b - 1‖ ≤ (#Γ : ℝ) * r := by
  have hprod : χ b = ∏ ψ ∈ Γ, (μ ψ • ψ) b := by rw [← hχ, AddChar.sum_apply]
  rw [hprod]
  calc ‖(∏ ψ ∈ Γ, (μ ψ • ψ) b) - 1‖
      ≤ ∑ ψ ∈ Γ, ‖(μ ψ • ψ) b - 1‖ :=
        norm_prod_sub_one_le Γ _ fun ψ _ ↦ (μ ψ • ψ).norm_apply b
    _ ≤ ∑ _ψ ∈ Γ, r := by
        refine Finset.sum_le_sum fun ψ hψ ↦ ?_
        rcases hμ ψ with h | h | h
        · have hconj : ‖(starRingEnd ℂ) (ψ b) - 1‖ = ‖ψ b - 1‖ := by
            calc ‖(starRingEnd ℂ) (ψ b) - 1‖
                = ‖(starRingEnd ℂ) (ψ b - 1)‖ := by rw [map_sub, map_one]
              _ = ‖ψ b - 1‖ := Complex.norm_conj _
          rw [h, neg_smul, one_smul, AddChar.neg_apply, AddChar.map_neg_eq_conj, hconj]
          exact AddChar.mem_bohrFinset_iff.mp hb ψ hψ
        · rw [h, zero_zsmul, AddChar.zero_apply, sub_self, norm_zero]; exact hr
        · rw [h, one_smul]; exact AddChar.mem_bohrFinset_iff.mp hb ψ hψ
    _ = (#Γ : ℝ) * r := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma discreteConv_indicator_eq_addConvolution {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B : Finset G) (x : G) :
    AddChar.discreteConv (fun y : G ↦ if y ∈ A then (1 : ℂ) else 0)
      (fun y : G ↦ if y ∈ B then (1 : ℂ) else 0) x = (A.addConvolution B x : ℂ) := by
  rw [AddChar.discreteConv_apply, ← Finset.card_add_eq]
  have hterm : ∀ y : G, (if y ∈ A then (1 : ℂ) else 0) * (if x - y ∈ B then (1 : ℂ) else 0) =
      if y ∈ A ∧ x - y ∈ B then (1 : ℂ) else 0 := fun y ↦ by
    by_cases hy : y ∈ A <;> by_cases hxy : x - y ∈ B <;> simp [hy, hxy]
  simp_rw [hterm, Finset.sum_boole]; congr 1
  refine Finset.card_nbij' (fun y ↦ (y, x - y)) (fun ab ↦ ab.1)
    (fun y hy ↦ ?_) (fun ab hab ↦ ?_) (fun _ _ ↦ rfl) (fun ab hab ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product] at hy ⊢; exact ⟨⟨hy.1, hy.2⟩, add_sub_cancel y x⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at hab ⊢
    exact ⟨hab.1.1, by rw [← hab.2, add_sub_cancel_left]; exact hab.1.2⟩
  · simp only [Finset.mem_coe, Finset.mem_filter] at hab
    exact Prod.ext rfl (eq_sub_of_add_eq' hab.2).symm

private lemma norm_dft_indicator_eq_norm_charSum {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (χ : AddChar G ℂ) :
    ‖AddChar.dft (fun y : G ↦ if y ∈ A then (1 : ℂ) else 0) χ‖ = ‖χ.charSum A‖ := by
  have hsum : ∑ y : G, χ (-y) * (if y ∈ A then (1 : ℂ) else 0) =
      ∑ y ∈ A, χ (-y) * (if y ∈ A then (1 : ℂ) else 0) :=
    (Finset.sum_subset (Finset.subset_univ A) fun y _ hy ↦ by simp [hy]).symm
  have heq : AddChar.dft (fun y : G ↦ if y ∈ A then (1 : ℂ) else 0) χ = star (χ.charSum A) := by
    rw [AddChar.dft_apply]; simp only [smul_eq_mul]; rw [hsum, AddChar.charSum_def, star_sum]
    exact Finset.sum_congr rfl fun y hy ↦ by simp [hy, AddChar.map_neg_eq_conj]
  rw [heq, norm_star]

private lemma sum_norm_dft_indicator_sq {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (B : Finset G) :
    ∑ χ : AddChar G ℂ, ‖AddChar.dft (fun y : G ↦ if y ∈ B then (1 : ℂ) else 0) χ‖ ^ 2 =
      (Fintype.card G : ℝ) * (#B : ℝ) := by
  rw [AddChar.sum_norm_dft_sq_eq]; congr 1
  have hterm : ∀ x : G, ‖(if x ∈ B then (1 : ℂ) else 0)‖ ^ 2 = if x ∈ B then (1 : ℝ) else 0 :=
    fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]
  simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

private noncomputable def truncConvC {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (ε : ℝ) (x : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ χ ∈ AddChar.largeSpectrum A ε,
    χ x * (AddChar.dft (fun y : G ↦ if y ∈ A then (1 : ℂ) else 0) χ *
      AddChar.dft (fun y : G ↦ if y ∈ B then (1 : ℂ) else 0) χ)

private lemma card_filter_truncConv_err_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B : Finset G) {α β δ ε : ℝ}
    (hα : (#A : ℝ) = α * Fintype.card G) (hβ : (#B : ℝ) = β * Fintype.card G) (hδ : 0 < δ) :
    (#(Finset.univ.filter fun x : G ↦
      (δ / 3) * (Fintype.card G : ℝ) ≤
        |(A.addConvolution B x : ℝ) - (truncConvC A B ε x).re|) : ℝ) ≤
      9 * ε ^ 2 * α ^ 2 * β * δ⁻¹ ^ 2 * (Fintype.card G : ℝ) := by
  let N : ℝ := (Fintype.card G : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let indA : G → ℂ := fun y ↦ if y ∈ A then 1 else 0
  let indB : G → ℂ := fun y ↦ if y ∈ B then 1 else 0
  let Λ := AddChar.largeSpectrum A ε
  let H : AddChar G ℂ → ℂ := fun χ ↦
    if χ ∉ Λ then AddChar.dft indA χ * AddChar.dft indB χ else 0
  have hdiff_eq : ∀ x : G, ((A.addConvolution B x : ℝ) : ℂ) - truncConvC A B ε x =
      AddChar.dftInv H x := by
    intro x
    have hf_inv : ((A.addConvolution B x : ℝ) : ℂ) =
        AddChar.dftInv (AddChar.dft (AddChar.discreteConv indA indB)) x := by
      rw [AddChar.dftInv_dft, discreteConv_indicator_eq_addConvolution]; simp
    have htrunc : truncConvC A B ε x = AddChar.dftInv (fun χ ↦ if χ ∈ Λ then
        AddChar.dft indA χ * AddChar.dft indB χ else 0) x := by
      simp only [AddChar.dftInv_apply, smul_eq_mul]; dsimp [truncConvC]; congr 1
      have hsub := Finset.sum_subset (Finset.subset_univ Λ) (fun χ (_ : χ ∈ Finset.univ) hχ ↦
        show χ x * (if χ ∈ Λ then AddChar.dft indA χ * AddChar.dft indB χ else 0) = 0 by
          simp only [hχ, ↓reduceIte, mul_zero])
      rw [← hsub]; refine Finset.sum_congr rfl fun χ hχ ↦ by simp only [hχ, ↓reduceIte, indA, indB]
    rw [hf_inv, htrunc]; simp only [AddChar.dftInv_apply, smul_eq_mul]
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [AddChar.dft_discreteConv_apply]; by_cases hχ : χ ∈ Λ <;> simp [H, hχ]
  have hplanch := AddChar.sum_norm_dft_sq_eq (AddChar.dftInv H)
  rw [AddChar.dft_dftInv] at hplanch
  have hH_sum : ∑ χ : AddChar G ℂ, ‖H χ‖ ^ 2 ≤ (ε * (#A : ℝ)) ^ 2 * (N * (#B : ℝ)) := by
    calc ∑ χ : AddChar G ℂ, ‖H χ‖ ^ 2
        ≤ ∑ χ : AddChar G ℂ, (ε * (#A : ℝ)) ^ 2 * ‖AddChar.dft indB χ‖ ^ 2 := by
          refine Finset.sum_le_sum fun χ _ ↦ ?_
          by_cases hχ : χ ∈ Λ
          · have h0 : H χ = 0 := ite_eq_right_iff.mpr fun hnot ↦ absurd hχ hnot
            rw [h0, norm_zero, zero_pow (by norm_num)]
            exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
          · simp only [H, hχ, not_false_eq_true, ↓reduceIte, norm_mul, mul_pow]
            have hnot : ‖AddChar.dft indA χ‖ ≤ ε * (#A : ℝ) := by
              rw [norm_dft_indicator_eq_norm_charSum]
              exact le_of_not_ge (by simpa [Λ, AddChar.mem_largeSpectrum_iff] using hχ)
            exact mul_le_mul_of_nonneg_right
              (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hnot 2) (sq_nonneg _)
      _ = (ε * (#A : ℝ)) ^ 2 * ∑ χ : AddChar G ℂ, ‖AddChar.dft indB χ‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (ε * (#A : ℝ)) ^ 2 * (N * (#B : ℝ)) := by rw [sum_norm_dft_indicator_sq]
  have hL2 : ∑ x : G, |(A.addConvolution B x : ℝ) - (truncConvC A B ε x).re| ^ 2 ≤
      ε ^ 2 * α ^ 2 * β * N ^ 3 := by
    have hpt : ∀ x : G, |(A.addConvolution B x : ℝ) - (truncConvC A B ε x).re| ^ 2 ≤
        ‖AddChar.dftInv H x‖ ^ 2 := fun x ↦ by
      rw [show (A.addConvolution B x : ℝ) - (truncConvC A B ε x).re =
        (AddChar.dftInv H x).re by rw [← hdiff_eq x]; rfl]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have h1 : N * ∑ x : G, |(A.addConvolution B x : ℝ) - (truncConvC A B ε x).re| ^ 2 ≤
        N * (ε ^ 2 * α ^ 2 * β * N ^ 3) := by
      calc N * ∑ x : G, |(A.addConvolution B x : ℝ) - (truncConvC A B ε x).re| ^ 2
          ≤ N * ∑ x : G, ‖AddChar.dftInv H x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hpt x) hNpos.le
        _ = ∑ χ : AddChar G ℂ, ‖H χ‖ ^ 2 := hplanch.symm
        _ ≤ (ε * (#A : ℝ)) ^ 2 * (N * (#B : ℝ)) := hH_sum
        _ = N * (ε ^ 2 * α ^ 2 * β * N ^ 3) := by rw [hα, hβ]; ring
    exact le_of_mul_le_mul_left h1 hNpos
  let Y := Finset.univ.filter fun x : G ↦
    (δ / 3) * (Fintype.card G : ℝ) ≤ |(A.addConvolution B x : ℝ) - (truncConvC A B ε x).re|
  have hden_pos : 0 < ((δ / 3) * N) ^ 2 := by positivity
  have hmarkov : (#Y : ℝ) * ((δ / 3) * N) ^ 2 ≤
      ∑ x : G, |(A.addConvolution B x : ℝ) - (truncConvC A B ε x).re| ^ 2 := by
    calc (#Y : ℝ) * ((δ / 3) * N) ^ 2
        = ∑ _x ∈ Y, ((δ / 3) * N) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Y, |(A.addConvolution B x : ℝ) - (truncConvC A B ε x).re| ^ 2 :=
          Finset.sum_le_sum fun x hx ↦
            pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hx).2 2
      _ ≤ ∑ x : G, |(A.addConvolution B x : ℝ) - (truncConvC A B ε x).re| ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  calc (#Y : ℝ)
      ≤ (∑ x : G, |(A.addConvolution B x : ℝ) - (truncConvC A B ε x).re| ^ 2) / ((δ / 3) * N) ^ 2 :=
        (le_div_iff₀ hden_pos).mpr hmarkov
    _ ≤ (ε ^ 2 * α ^ 2 * β * N ^ 3) / ((δ / 3) * N) ^ 2 :=
        div_le_div_of_nonneg_right hL2 hden_pos.le
    _ = 9 * ε ^ 2 * α ^ 2 * β * δ⁻¹ ^ 2 * N := by field_simp [hδ.ne', hNpos.ne']; norm_num

private lemma truncConvC_oscillation_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B : Finset G) {α β δ ε : ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hα : (#A : ℝ) = α * Fintype.card G) (hβ : (#B : ℝ) = β * Fintype.card G) (hδ : 0 < δ)
    {Γ₀ : Finset (AddChar G ℂ)} (hΓ₀_sub : Γ₀ ⊆ AddChar.largeSpectrum A ε)
    (hΓ₀_diss : AddDissociated (Γ₀ : Set (AddChar G ℂ)))
    (hΓ₀_card : #Γ₀ = (AddChar.largeSpectrum A ε).addDim)
    {b : G} (hb : b ∈ AddChar.bohrFinset Γ₀
      ((δ / 6) * (α * β) ^ (-(1 : ℝ) / 2) / max 1 (#Γ₀ : ℝ))) (x : G) :
    |(truncConvC A B ε (x + b)).re - (truncConvC A B ε x).re| ≤
      (δ / 6) * (Fintype.card G : ℝ) := by
  let N : ℝ := (Fintype.card G : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hα_pos : 0 < α := by have : 0 < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos; nlinarith
  have hβ_pos : 0 < β := by have : 0 < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos; nlinarith
  let ζ : ℝ := (δ / 6) * (α * β) ^ (-(1 : ℝ) / 2)
  have hζ_pos : 0 < ζ := by positivity
  let indA : G → ℂ := fun y ↦ if y ∈ A then 1 else 0
  let indB : G → ℂ := fun y ↦ if y ∈ B then 1 else 0
  let Λ := AddChar.largeSpectrum A ε
  have hχ_bound : ∀ χ ∈ Λ, ‖χ b - 1‖ ≤ ζ := by
    intro χ hχ
    obtain ⟨μ, hμ, hsum⟩ :=
      Finset.exists_coeff_sum_eq_of_addDissociated_card_eq_addDim hΓ₀_sub hΓ₀_diss hΓ₀_card hχ
    have h1 := norm_char_sub_one_le_of_mem_bohr (by positivity) hb hμ hsum
    have hM₀_pos : 0 < max 1 (#Γ₀ : ℝ) := by positivity
    calc ‖χ b - 1‖ ≤ (#Γ₀ : ℝ) * (ζ / max 1 (#Γ₀ : ℝ)) := h1
      _ ≤ max 1 (#Γ₀ : ℝ) * (ζ / max 1 (#Γ₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)
      _ = ζ := mul_div_cancel₀ ζ hM₀_pos.ne'
  have hcs : ∑ χ : AddChar G ℂ, ‖AddChar.dft indA χ‖ * ‖AddChar.dft indB χ‖ ≤
      Real.sqrt (α * β) * N ^ 2 := by
    have hsq : (∑ χ : AddChar G ℂ, ‖AddChar.dft indA χ‖ * ‖AddChar.dft indB χ‖) ^ 2 ≤
        (Real.sqrt (α * β) * N ^ 2) ^ 2 := by
      calc (∑ χ : AddChar G ℂ, ‖AddChar.dft indA χ‖ * ‖AddChar.dft indB χ‖) ^ 2
          ≤ (∑ χ : AddChar G ℂ, ‖AddChar.dft indA χ‖ ^ 2) *
              (∑ χ : AddChar G ℂ, ‖AddChar.dft indB χ‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = (N * (#A : ℝ)) * (N * (#B : ℝ)) := by
            rw [sum_norm_dft_indicator_sq, sum_norm_dft_indicator_sq]
        _ = (α * β) * N ^ 4 := by rw [hα, hβ]; ring
        _ = (Real.sqrt (α * β) * N ^ 2) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hdiff_C : truncConvC A B ε (x + b) - truncConvC A B ε x =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ χ ∈ Λ, χ x * (AddChar.dft indA χ * AddChar.dft indB χ) * (χ b - 1) := by
    dsimp [truncConvC]; rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun χ _ ↦ ?_; rw [χ.map_add_eq_mul]; ring
  calc |(truncConvC A B ε (x + b)).re - (truncConvC A B ε x).re|
      ≤ ‖truncConvC A B ε (x + b) - truncConvC A B ε x‖ :=
        Complex.abs_re_le_norm (truncConvC A B ε (x + b) - truncConvC A B ε x)
    _ = N⁻¹ * ‖∑ χ ∈ Λ, χ x * (AddChar.dft indA χ * AddChar.dft indB χ) * (χ b - 1)‖ := by
        rw [hdiff_C, norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ N⁻¹ * ∑ χ ∈ Λ, ‖χ x * (AddChar.dft indA χ * AddChar.dft indB χ) * (χ b - 1)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ N⁻¹ * ∑ χ ∈ Λ, ‖AddChar.dft indA χ‖ * ‖AddChar.dft indB χ‖ * ζ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ hχ ↦ ?_) (by positivity)
        rw [norm_mul, norm_mul, norm_mul, χ.norm_apply, one_mul]
        exact mul_le_mul_of_nonneg_left (hχ_bound χ hχ) (by positivity)
    _ = N⁻¹ * ζ * ∑ χ ∈ Λ, ‖AddChar.dft indA χ‖ * ‖AddChar.dft indB χ‖ := by
        rw [← Finset.sum_mul]; ring
    _ ≤ N⁻¹ * ζ * ∑ χ : AddChar G ℂ, ‖AddChar.dft indA χ‖ * ‖AddChar.dft indB χ‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity) (by positivity)
    _ ≤ N⁻¹ * ζ * (Real.sqrt (α * β) * N ^ 2) := mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (δ / 6) * N := by
        dsimp [ζ]; rw [neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
        have hsq_pos : 0 < Real.sqrt (α * β) := Real.sqrt_pos.mpr (by positivity)
        field_simp [hNpos.ne', hsq_pos.ne']

private lemma card_bohr_cover_le_pow {G : Type*} [AddCommGroup G] [Fintype G]
    (Γ : Finset (AddChar G ℂ)) {ζ : ℝ} (hζ : 0 < ζ)
    (hρ_lt : #Γ ≠ 0 → ζ / (2 * max 1 (#Γ : ℝ)) < 2 * Real.pi)
    {S : Finset G}
    (hS_bound : #S * #(AddChar.bohrFinset Γ (ζ / (2 * max 1 (#Γ : ℝ)))) ≤ Fintype.card G) :
    #S ≤ ⌈(Fintype.card G : ℝ) / #(AddChar.bohrFinset Γ (ζ / (2 * max 1 (#Γ : ℝ))))⌉₊ ∧
      (#S : ℝ) ≤ (8 * Real.pi * max 1 (#Γ : ℝ) / ζ) ^ #Γ := by
  let M : ℝ := max 1 (#Γ : ℝ)
  let ρ₂ : ℝ := ζ / (2 * M)
  let B₂ := AddChar.bohrFinset Γ ρ₂
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hρ₂_pos : 0 < ρ₂ := by positivity
  have hB₂_pos : (0 : ℝ) < (#B₂ : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, AddChar.zero_mem_bohrFinset hρ₂_pos.le⟩)
  have hS_ceil : #S ≤ ⌈(Fintype.card G : ℝ) / (#B₂ : ℝ)⌉₊ := by
    have h1 : (#S : ℝ) ≤ (Fintype.card G : ℝ) / (#B₂ : ℝ) := by
      rw [le_div_iff₀ hB₂_pos]
      have hcast : ((#S * #B₂ : ℕ) : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_le.mpr hS_bound
      rwa [Nat.cast_mul] at hcast
    simpa using Nat.ceil_mono h1
  refine ⟨hS_ceil, ?_⟩
  rcases eq_or_ne #Γ 0 with hΓ0 | hΓ_ne
  · have hB₂_univ : B₂ = Finset.univ := by ext x; simp [B₂, Finset.card_eq_zero.mp hΓ0]
    have hS_le1 : #S ≤ 1 := by
      have hcard_B₂ : #B₂ = Fintype.card G := by rw [hB₂_univ, Finset.card_univ]
      rw [hcard_B₂] at hS_bound; nlinarith [Fintype.card_pos (α := G)]
    rw [hΓ0, pow_zero]; exact_mod_cast hS_le1
  · have hΓ1 : 1 ≤ #Γ := Nat.pos_of_ne_zero hΓ_ne
    have hvol := card_bohrFinset_ge_div_two_pi_pow Γ hρ₂_pos (hρ_lt hΓ_ne)
    have hratio : (Fintype.card G : ℝ) / (#B₂ : ℝ) ≤ (4 * Real.pi * M / ζ) ^ #Γ := by
      have hdiv : (ρ₂ / (2 * Real.pi))⁻¹ = 4 * Real.pi * M / ζ := by
        dsimp [ρ₂]; field_simp [hζ.ne', (show (0 : ℝ) < 2 * Real.pi by positivity).ne']; norm_num
      have hpow_pos : 0 < (ρ₂ / (2 * Real.pi)) ^ #Γ := by positivity
      have h1 : (Fintype.card G : ℝ) ≤ (#B₂ : ℝ) * (4 * Real.pi * M / ζ) ^ #Γ := by
        calc (Fintype.card G : ℝ)
            = ((ρ₂ / (2 * Real.pi)) ^ #Γ)⁻¹ *
                ((ρ₂ / (2 * Real.pi)) ^ #Γ * (Fintype.card G : ℝ)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul]
          _ = ((ρ₂ / (2 * Real.pi)) ^ #Γ * (Fintype.card G : ℝ)) *
                ((ρ₂ / (2 * Real.pi))⁻¹) ^ #Γ := by rw [inv_pow, mul_comm]
          _ ≤ (#B₂ : ℝ) * (4 * Real.pi * M / ζ) ^ #Γ := by
              rw [hdiv]; exact mul_le_mul_of_nonneg_right hvol (by positivity)
      rwa [div_le_iff₀ hB₂_pos, mul_comm]
    have hbase_ge1 : 1 ≤ 4 * Real.pi * M / ζ := by
      rw [le_div_iff₀ hζ]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp (hρ_lt hΓ_ne); linarith
    have hpow_ge1 : 1 ≤ (4 * Real.pi * M / ζ) ^ #Γ := one_le_pow₀ hbase_ge1
    have hceil_le : (#S : ℝ) ≤ 2 * (4 * Real.pi * M / ζ) ^ #Γ := by
      have hS_r : (#S : ℝ) ≤ (⌈(Fintype.card G : ℝ) / (#B₂ : ℝ)⌉₊ : ℝ) := Nat.cast_le.mpr hS_ceil
      have hcl := Nat.ceil_lt_add_one (show 0 ≤ (Fintype.card G : ℝ) / (#B₂ : ℝ) by positivity)
      linarith
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ #Γ := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hΓ1
    calc (#S : ℝ) ≤ 2 * (4 * Real.pi * M / ζ) ^ #Γ := hceil_le
      _ ≤ (2 : ℝ) ^ #Γ * (4 * Real.pi * M / ζ) ^ #Γ :=
          mul_le_mul_of_nonneg_right h2pow (by positivity)
      _ = (8 * Real.pi * M / ζ) ^ #Γ := by rw [← mul_pow]; congr 1; ring

private lemma exists_bohrUnion_cover_core {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A B C : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    {α β θ δ ε : ℝ} (hα : (#A : ℝ) = α * Fintype.card G) (hβ : (#B : ℝ) = β * Fintype.card G)
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hC : ∀ c ∈ C, (A.addConvolution B c : ℝ) ≤ θ * (Fintype.card G : ℝ)) :
    ∃ (Y W : Finset G) (Γ : Finset (AddChar G ℂ)) (S : Finset G),
      C \ Y ⊆ W ∧
      (#Y : ℝ) ≤ 9 * ε ^ 2 * α ^ 2 * β * δ⁻¹ ^ 2 * (Fintype.card G : ℝ) ∧
      #Γ ≤ ⌊2 * ε⁻¹ ^ 2 * Real.logb 2 (1 / α)⌋₊ ∧
      let B_set := AddChar.bohrFinset Γ ((δ / 6) * (α * β) ^ (-(1 : ℝ) / 2) / max 1 (#Γ : ℝ))
      W = S.biUnion (fun s ↦ s +ᵥ B_set) ∧
      #S ≤ ⌈(Fintype.card G : ℝ) /
        #(AddChar.bohrFinset Γ ((δ / 6) * (α * β) ^ (-(1 : ℝ) / 2) / (2 * max 1 (#Γ : ℝ))))⌉₊ ∧
      (#S : ℝ) ≤ (48 * Real.pi * max 1 (#Γ : ℝ) * Real.sqrt (α * β) / δ) ^ #Γ ∧
      Disjoint (W \ Y) (popularSumset A B (θ + δ)) := by
  classical
  let N : ℝ := (Fintype.card G : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hα_pos : 0 < α := by have : 0 < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos; nlinarith
  have hβ_pos : 0 < β := by have : 0 < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos; nlinarith
  let f : G → ℝ := fun x ↦ (A.addConvolution B x : ℝ)
  let g : G → ℝ := fun x ↦ (truncConvC A B ε x).re
  let Y : Finset G := Finset.univ.filter fun x ↦ (δ / 3) * N ≤ |f x - g x|
  obtain ⟨Γ₀, hΓ₀_sub, hΓ₀_diss, hΓ₀_card⟩ :=
    Finset.exists_addDissociated_card_eq_addDim (AddChar.largeSpectrum A ε)
  let ζ : ℝ := (δ / 6) * (α * β) ^ (-(1 : ℝ) / 2)
  have hζ_pos : 0 < ζ := by positivity
  let Γ : Finset (AddChar G ℂ) :=
    if 2 * Real.pi ≤ ζ / (2 * max 1 (#Γ₀ : ℝ)) then ∅ else Γ₀
  have hΓ_card_le_Λ : #Γ ≤ (AddChar.largeSpectrum A ε).addDim := by
    dsimp [Γ]; split_ifs <;> simp [hΓ₀_card]
  have hΓ_card : #Γ ≤ ⌊2 * ε⁻¹ ^ 2 * Real.logb 2 (1 / α)⌋₊ := by
    apply Nat.le_floor
    have hchang := addDim_largeSpectrum_le hA hε0 hε1
    have hdiv_eq : N / (#A : ℝ) = 1 / α := by
      dsimp [N] at hα ⊢; rw [hα]; field_simp [hα_pos.ne', hNpos.ne']
    rw [hdiv_eq] at hchang; exact (Nat.cast_le.mpr hΓ_card_le_Λ).trans hchang
  let r : ℝ := (δ / 6) * (α * β) ^ (-(1 : ℝ) / 2) / max 1 (#Γ : ℝ)
  let B_set := AddChar.bohrFinset Γ ((δ / 6) * (α * β) ^ (-(1 : ℝ) / 2) / max 1 (#Γ : ℝ))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hg_osc : ∀ (x b : G), b ∈ B_set → |g (x + b) - g x| ≤ (δ / 6) * N := by
    intro x b hb
    have hb₀ : b ∈ AddChar.bohrFinset Γ₀ (ζ / max 1 (#Γ₀ : ℝ)) := by
      dsimp [B_set, Γ] at hb; split_ifs at hb with hbig
      · rw [AddChar.mem_bohrFinset_iff]; intro ψ _
        have htri : ‖ψ b - 1‖ ≤ 2 :=
          (norm_sub_le (ψ b) 1).trans (by rw [ψ.norm_apply, norm_one]; norm_num)
        have h2pi : 2 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        have hM₀ : 0 < max 1 (#Γ₀ : ℝ) := by positivity
        have hle1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * max 1 (#Γ₀ : ℝ))).mp hbig
        have hle2 : 2 * Real.pi ≤ ζ / max 1 (#Γ₀ : ℝ) := (le_div_iff₀ hM₀).mpr (by linarith)
        linarith
      · exact hb
    exact truncConvC_oscillation_le A B hA hB hα hβ hδ hΓ₀_sub hΓ₀_diss hΓ₀_card hb₀ x
  let B_half := AddChar.bohrFinset Γ ((δ / 6) * (α * β) ^ (-(1 : ℝ) / 2) / (2 * max 1 (#Γ : ℝ)))
  have hB_half_eq : B_half = AddChar.bohrFinset Γ (r / 2) := by
    dsimp [B_half, r]; congr 1; ring
  have h0_half : (0 : G) ∈ B_half := by
    rw [hB_half_eq]; exact AddChar.zero_mem_bohrFinset (by positivity)
  have hdiff_half : ∀ x ∈ B_half, ∀ y ∈ B_half, x - y ∈ B_set := by
    intro x hx y hy; rw [hB_half_eq] at hx hy
    have hneg_mem : -y ∈ AddChar.bohrFinset Γ (r / 2) := by
      rw [← AddChar.neg_bohrFinset]; exact Finset.neg_mem_neg hy
    have hsub := Finset.mem_add.mpr ⟨x, hx, -y, hneg_mem, (sub_eq_add_neg x y).symm⟩
    have hmono := AddChar.add_bohrFinset_subset Γ (r / 2) (r / 2) hsub
    rwa [add_halves] at hmono
  obtain ⟨S_cov, hS_cov_univ, hS_cov_bound⟩ :=
    exists_bohrFinset_cover B_half B_set h0_half hdiff_half
  let S : Finset G := S_cov.filter fun s ↦ ((s +ᵥ B_set) ∩ (C \ Y)).Nonempty
  let W : Finset G := S.biUnion fun s ↦ s +ᵥ B_set
  have hS_bound : #S * #B_half ≤ Fintype.card G :=
    (Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))).trans hS_cov_bound
  have hρ_lt : #Γ ≠ 0 → ζ / (2 * max 1 (#Γ : ℝ)) < 2 * Real.pi := by
    intro hΓ_ne
    by_cases hbig : 2 * Real.pi ≤ ζ / (2 * max 1 (#Γ₀ : ℝ))
    · exfalso; apply hΓ_ne; simp [Γ, hbig]
    · simp [Γ, hbig, not_le.mp hbig]
  obtain ⟨hS_ceil, hS_exp0⟩ := card_bohr_cover_le_pow Γ hζ_pos hρ_lt hS_bound
  have hS_exp : (#S : ℝ) ≤ (48 * Real.pi * max 1 (#Γ : ℝ) * Real.sqrt (α * β) / δ) ^ #Γ := by
    have hbase : 8 * Real.pi * max 1 (#Γ : ℝ) / ζ =
        48 * Real.pi * max 1 (#Γ : ℝ) * Real.sqrt (α * β) / δ := by
      dsimp [ζ]; rw [neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      have hsq_pos : 0 < Real.sqrt (α * β) := Real.sqrt_pos.mpr (by positivity)
      field_simp [hδ.ne', hsq_pos.ne']; norm_num
    rwa [← hbase]
  refine ⟨Y, W, Γ, S, ?_, card_filter_truncConv_err_le A B hα hβ hδ,
    hΓ_card, rfl, hS_ceil, hS_exp, ?_⟩
  · intro x hxCY
    have hx_univ : x ∈ S_cov.biUnion (fun s ↦ s +ᵥ B_set) := by
      rw [← hS_cov_univ]; exact Finset.mem_univ x
    obtain ⟨s, hs_cov, hxs⟩ := Finset.mem_biUnion.mp hx_univ
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr
      ⟨hs_cov, ⟨x, Finset.mem_inter.mpr ⟨hxs, hxCY⟩⟩⟩, hxs⟩
  · rw [Finset.disjoint_left]; intro x hxWY hxpop
    obtain ⟨hxW, hx_notY⟩ := Finset.mem_sdiff.mp hxWY
    obtain ⟨s, hsS, hxs⟩ := Finset.mem_biUnion.mp hxW
    obtain ⟨c, hc_inter⟩ := (Finset.mem_filter.mp hsS).2
    obtain ⟨hcs, hcCY⟩ := Finset.mem_inter.mp hc_inter
    obtain ⟨hcC, hc_notY⟩ := Finset.mem_sdiff.mp hcCY
    obtain ⟨bx, hbx, rfl⟩ := Finset.mem_vadd_finset.mp hxs
    obtain ⟨bc, hbc, hceq⟩ := Finset.mem_vadd_finset.mp hcs
    have hfx : |f (s +ᵥ bx) - g (s +ᵥ bx)| < (δ / 3) * N := by
      have : s +ᵥ bx ∉ Y := hx_notY; simpa [Y] using this
    have hfc_err : |f c - g c| < (δ / 3) * N := by
      have : c ∉ Y := hc_notY; simpa [Y] using this
    have hgx_osc : |g (s +ᵥ bx) - g s| ≤ (δ / 6) * N := by
      simpa [vadd_eq_add, add_comm] using hg_osc s bx hbx
    have hgc_osc : |g c - g s| ≤ (δ / 6) * N := by
      rw [← hceq]; simpa [vadd_eq_add, add_comm] using hg_osc s bc hbc
    have hfc_le : f c ≤ θ * N := hC c hcC
    have hfx_lt : f (s +ᵥ bx) < (θ + δ) * N := by
      have h1 := (abs_lt.mp hfx).2; have h2 := (abs_lt.mp hfc_err).1
      have h3 := (abs_le.mp hgx_osc).2; have h4 := (abs_le.mp hgc_osc).1
      linarith
    have hpop := mem_popularSumset_iff.mp hxpop
    change (θ + δ) * N ≤ f (s +ᵥ bx) at hpop
    linarith

/-- **Proposition 2 (general finite abelian group version)**: for nonempty `A, B ⊆ G` of densities
`α, β` and `C ⊆ G` disjoint from `popularSumset A B η`, there exist an exceptional set `Y`, a
union `W` of translates of a Bohr set of dimension `≤ ⌊2 ε⁻² log₂(1 / α)⌋₊`, and a shift set `S`
covering `C \ Y ⊆ W` with `Disjoint (W \ Y) (popularSumset A B (η + δ))`. -/
theorem exists_bohrUnion_cover_disjoint_popularAdd_group {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A B C : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    {α β η δ ε : ℝ} (hα : (#A : ℝ) = α * Fintype.card G) (hβ : (#B : ℝ) = β * Fintype.card G)
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hC : Disjoint C (popularSumset A B η)) :
    ∃ (Y W : Finset G) (Γ : Finset (AddChar G ℂ)) (S : Finset G),
      C \ Y ⊆ W ∧
      (#Y : ℝ) ≤ 9 * ε ^ 2 * α ^ 2 * β * δ⁻¹ ^ 2 * (Fintype.card G : ℝ) ∧
      #Γ ≤ ⌊2 * ε⁻¹ ^ 2 * Real.logb 2 (1 / α)⌋₊ ∧
      let B_set := AddChar.bohrFinset Γ ((δ / 6) * (α * β) ^ (-(1 : ℝ) / 2) / max 1 (#Γ : ℝ))
      W = S.biUnion (fun s ↦ s +ᵥ B_set) ∧
      #S ≤ ⌈(Fintype.card G : ℝ) /
        #(AddChar.bohrFinset Γ ((δ / 6) * (α * β) ^ (-(1 : ℝ) / 2) / (2 * max 1 (#Γ : ℝ))))⌉₊ ∧
      (#S : ℝ) ≤ (48 * Real.pi * max 1 (#Γ : ℝ) * Real.sqrt (α * β) / δ) ^ #Γ ∧
      Disjoint (W \ Y) (popularSumset A B (η + δ)) := by
  refine exists_bohrUnion_cover_core hA hB hα hβ hδ hε0 hε1 fun c hc ↦ ?_
  have hnot := Finset.disjoint_left.mp hC hc
  rw [mem_popularSumset_iff, not_le] at hnot; exact hnot.le

private lemma card_sdiff_popularSumset_zmod_le {p : ℕ} [Fact p.Prime]
    (A B : Finset (ZMod p)) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hminA : Real.sqrt θ * (p : ℝ) ≤ (#A : ℝ)) (hminB : Real.sqrt θ * (p : ℝ) ≤ (#B : ℝ)) :
    (#(Finset.univ \ popularSumset A B θ) : ℝ) ≤
      max 0 ((p : ℝ) - (#A : ℝ) - (#B : ℝ)) + 2 * (p : ℝ) * Real.sqrt θ + 1 := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hθp_pos : 0 < θ * (p : ℝ) := mul_pos hθ0 hp
  have hsp_pos : 0 < Real.sqrt θ * (p : ℝ) := mul_pos (Real.sqrt_pos.mpr hθ0) hp
  set r : ℕ := ⌈θ * (p : ℝ)⌉₊
  set s : ℕ := ⌈Real.sqrt θ * (p : ℝ)⌉₊
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hθ_le_sqrt : θ ≤ Real.sqrt θ := by
    have hsq := Real.sqrt_le_sqrt (show θ ^ 2 ≤ θ by nlinarith)
    rwa [Real.sqrt_sq hθ0.le] at hsq
  have hrs : r ≤ s := Nat.ceil_mono (mul_le_mul_of_nonneg_right hθ_le_sqrt hp.le)
  have hsA : s ≤ #A := Nat.ceil_le.mpr hminA
  have hsB : s ≤ #B := Nat.ceil_le.mpr hminB
  have hpop_eq : popularSumset A B θ = A.popularAdd B r := by
    simpa [ZMod.card, r] using popularSumset_eq_popularAdd A B hθ0
  have hcomp : #(Finset.univ \ popularSumset A B θ) = p - #(popularSumset A B θ) := by
    simpa [ZMod.card] using card_sdiff_popularSumset A B θ
  have hpoll := ZMod.pollard hsA hsB
  have hsplit : Finset.Icc 1 s = Finset.Icc 1 (r - 1) ∪ Finset.Icc r s := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_Icc : Disjoint (Finset.Icc 1 (r - 1)) (Finset.Icc r s) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_Icc] at hi1 hi2; omega
  have hsum_upper : ∑ i ∈ Finset.Icc 1 s, #(A.popularAdd B i) ≤
      (r - 1) * p + s * #(A.popularAdd B r) := by
    rw [hsplit, Finset.sum_union hdisj_Icc]
    have hlow : ∑ i ∈ Finset.Icc 1 (r - 1), #(A.popularAdd B i) ≤ (r - 1) * p := by
      calc ∑ i ∈ Finset.Icc 1 (r - 1), #(A.popularAdd B i)
          ≤ ∑ _i ∈ Finset.Icc 1 (r - 1), p :=
            Finset.sum_le_sum fun _ _ ↦ (Finset.card_le_univ _).trans_eq (ZMod.card p)
        _ = (r - 1) * p := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; congr 1
    have hhigh : ∑ i ∈ Finset.Icc r s, #(A.popularAdd B i) ≤ s * #(A.popularAdd B r) := by
      calc ∑ i ∈ Finset.Icc r s, #(A.popularAdd B i)
          ≤ ∑ _i ∈ Finset.Icc r s, #(A.popularAdd B r) :=
            Finset.sum_le_sum fun i hi ↦
              Finset.card_le_card (Finset.popularAdd_anti (Finset.mem_Icc.mp hi).1)
        _ = (s + 1 - r) * #(A.popularAdd B r) := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        _ ≤ s * #(A.popularAdd B r) := Nat.mul_le_mul_right _ (by omega)
    exact Nat.add_le_add hlow hhigh
  have hmain_nat : s * min p (#A + #B - s) ≤ (r - 1) * p + s * #(popularSumset A B θ) := by
    rw [hpop_eq]; exact hpoll.trans hsum_upper
  have hr_sub1_le : ((r - 1 : ℕ) : ℝ) ≤ θ * (p : ℝ) := by
    rw [Nat.cast_sub hr1, Nat.cast_one]
    have hr_lt := Nat.ceil_lt_add_one hθp_pos.le; linarith
  have hs_ge : Real.sqrt θ * (p : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_lt : (s : ℝ) < Real.sqrt θ * (p : ℝ) + 1 := Nat.ceil_lt_add_one hsp_pos.le
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have htail : ((r - 1 : ℕ) : ℝ) * (p : ℝ) ≤ (s : ℝ) * (Real.sqrt θ * (p : ℝ)) := by
    calc ((r - 1 : ℕ) : ℝ) * (p : ℝ) ≤ (θ * (p : ℝ)) * (p : ℝ) :=
          mul_le_mul_of_nonneg_right hr_sub1_le hp.le
      _ = (Real.sqrt θ * (p : ℝ)) * (Real.sqrt θ * (p : ℝ)) := by
          have : Real.sqrt θ * Real.sqrt θ = θ := Real.mul_self_sqrt hθ0.le
          calc (θ * (p : ℝ)) * (p : ℝ) = (Real.sqrt θ * Real.sqrt θ * (p : ℝ)) * (p : ℝ) := by
                rw [this]
            _ = (Real.sqrt θ * (p : ℝ)) * (Real.sqrt θ * (p : ℝ)) := by ring
      _ ≤ (s : ℝ) * (Real.sqrt θ * (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hs_ge hsp_pos.le
  have h2 : (p : ℝ) - (#A : ℝ) - (#B : ℝ) ≤ max 0 ((p : ℝ) - (#A : ℝ) - (#B : ℝ)) :=
    le_max_right 0 _
  have hmax_nn : 0 ≤ max 0 ((p : ℝ) - (#A : ℝ) - (#B : ℝ)) := le_max_left 0 _
  rw [hcomp]
  have hpop_le_p : #(popularSumset A B θ) ≤ p :=
    (Finset.card_le_univ _).trans_eq (ZMod.card p)
  rw [Nat.cast_sub hpop_le_p]
  have hmain_r : (s : ℝ) * ((min p (#A + #B - s) : ℕ) : ℝ) ≤
      ((r - 1 : ℕ) : ℝ) * (p : ℝ) + (s : ℝ) * (#(popularSumset A B θ) : ℝ) := by
    exact_mod_cast hmain_nat
  have hcomm : 2 * (p : ℝ) * Real.sqrt θ = 2 * (Real.sqrt θ * (p : ℝ)) := by ring
  by_cases hp_min : p ≤ #A + #B - s
  · rw [min_eq_left hp_min] at hmain_r
    have hs_mul : (s : ℝ) * ((p : ℝ) - (#(popularSumset A B θ) : ℝ)) ≤
        (s : ℝ) * (Real.sqrt θ * (p : ℝ)) := by linarith
    have hdiff_le := le_of_mul_le_mul_left hs_mul hs_pos
    linarith
  · push Not at hp_min
    rw [min_eq_right hp_min.le] at hmain_r
    have hsAB : s ≤ #A + #B := by omega
    have hmin_cast : ((#A + #B - s : ℕ) : ℝ) = (#A : ℝ) + (#B : ℝ) - (s : ℝ) := by
      rw [Nat.cast_sub hsAB, Nat.cast_add (R := ℝ) #A #B]
    rw [hmin_cast] at hmain_r
    have hs_mul : (s : ℝ) * ((p : ℝ) - (#(popularSumset A B θ) : ℝ)) ≤
        (s : ℝ) * ((p : ℝ) - (#A : ℝ) - (#B : ℝ) + (s : ℝ) + Real.sqrt θ * (p : ℝ)) := by
      have hid : (s : ℝ) * ((p : ℝ) - (#A : ℝ) - (#B : ℝ) + (s : ℝ) + Real.sqrt θ * (p : ℝ)) =
          (s : ℝ) * (p : ℝ) - (s : ℝ) * ((#A : ℝ) + (#B : ℝ) - (s : ℝ)) +
            (s : ℝ) * (Real.sqrt θ * (p : ℝ)) := by ring
      linarith
    have hdiff_le := le_of_mul_le_mul_left hs_mul hs_pos
    linarith

/-- **Proposition 2**: in `ZMod p` (`p` prime), for nonempty
`A, B` of densities `α, β` with `√(η + δ) ≤ min α β` and `C` disjoint from `popularSumset A B η`
(`η + δ ≤ 1`), there exist `Y, W, Γ, S` covering `C \ Y ⊆ W` by Bohr translates with
`Disjoint (W \ Y) (popularSumset A B (η + δ))` and Pollard cardinality control on `W \ Y`. -/
theorem exists_bohrUnion_cover_disjoint_popularAdd {p : ℕ} [Fact p.Prime]
    {A B C : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty)
    {α β η δ ε : ℝ} (hα : (#A : ℝ) = α * p) (hβ : (#B : ℝ) = β * p)
    (hη : 0 < η) (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hηδ : η + δ ≤ 1)
    (hminA : Real.sqrt (η + δ) ≤ α) (hminB : Real.sqrt (η + δ) ≤ β)
    (hC : Disjoint C (popularSumset A B η)) :
    ∃ (Y W : Finset (ZMod p)) (Γ : Finset (AddChar (ZMod p) ℂ)) (S : Finset (ZMod p)),
      C \ Y ⊆ W ∧
      (#Y : ℝ) ≤ 9 * ε ^ 2 * α ^ 2 * β * δ⁻¹ ^ 2 * p ∧
      #Γ ≤ ⌊2 * ε⁻¹ ^ 2 * Real.logb 2 (1 / α)⌋₊ ∧
      let B_set := AddChar.bohrFinset Γ ((δ / 6) * (α * β) ^ (-(1 : ℝ) / 2) / max 1 (#Γ : ℝ))
      W = S.biUnion (fun s ↦ s +ᵥ B_set) ∧
      #S ≤ ⌈(p : ℝ) /
        #(AddChar.bohrFinset Γ ((δ / 6) * (α * β) ^ (-(1 : ℝ) / 2) / (2 * max 1 (#Γ : ℝ))))⌉₊ ∧
      (#S : ℝ) ≤ (48 * Real.pi * max 1 (#Γ : ℝ) * Real.sqrt (α * β) / δ) ^ #Γ ∧
      Disjoint (W \ Y) (popularSumset A B (η + δ)) ∧
      (#(W \ Y) : ℝ) ≤
        max 0 ((p : ℝ) - (#A : ℝ) - (#B : ℝ)) + 2 * (p : ℝ) * Real.sqrt (η + δ) + 1 := by
  have hp : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hα' : (#A : ℝ) = α * Fintype.card (ZMod p) := by simpa [ZMod.card] using hα
  have hβ' : (#B : ℝ) = β * Fintype.card (ZMod p) := by simpa [ZMod.card] using hβ
  obtain ⟨Y, W, Γ, S, hCY, hY, hΓ, hW, hS_ceil, hS_exp, hdisj⟩ :=
    exists_bohrUnion_cover_disjoint_popularAdd_group hA hB hα' hβ' hδ hε0 hε1 hC
  refine ⟨Y, W, Γ, S, hCY, by simpa [ZMod.card] using hY, hΓ, hW, ?_, hS_exp, hdisj, ?_⟩
  · simpa [ZMod.card] using hS_ceil
  · have hsub := Finset.subset_compl_iff_disjoint_right.mpr hdisj
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (card_sdiff_popularSumset_zmod_le A B (add_pos hη hδ) hηδ ?_ ?_)
    · rw [hα]; exact mul_le_mul_of_nonneg_right hminA hp
    · rw [hβ]; exact mul_le_mul_of_nonneg_right hminB hp

/-- **Proposition 1**: specialization of the Bohr-union covering to
the sumset complement `C = Finset.univ \ (A + B)` in `ZMod p` (`p` prime) with `0 < δ ≤ 1`
and `√δ ≤ min α β`. -/
theorem exists_bohrUnion_cover_compl_add {p : ℕ} [Fact p.Prime]
    {A B : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty)
    {α β δ ε : ℝ} (hα : (#A : ℝ) = α * p) (hβ : (#B : ℝ) = β * p)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hminA : Real.sqrt δ ≤ α) (hminB : Real.sqrt δ ≤ β) :
    ∃ (Y W : Finset (ZMod p)) (Γ : Finset (AddChar (ZMod p) ℂ)) (S : Finset (ZMod p)),
      (Finset.univ \ (A + B)) \ Y ⊆ W ∧
      (#Y : ℝ) ≤ 9 * ε ^ 2 * α ^ 2 * β * δ⁻¹ ^ 2 * p ∧
      #Γ ≤ ⌊2 * ε⁻¹ ^ 2 * Real.logb 2 (1 / α)⌋₊ ∧
      let B_set := AddChar.bohrFinset Γ ((δ / 6) * (α * β) ^ (-(1 : ℝ) / 2) / max 1 (#Γ : ℝ))
      W = S.biUnion (fun s ↦ s +ᵥ B_set) ∧
      #S ≤ ⌈(p : ℝ) /
        #(AddChar.bohrFinset Γ ((δ / 6) * (α * β) ^ (-(1 : ℝ) / 2) / (2 * max 1 (#Γ : ℝ))))⌉₊ ∧
      (#S : ℝ) ≤ (48 * Real.pi * max 1 (#Γ : ℝ) * Real.sqrt (α * β) / δ) ^ #Γ ∧
      Disjoint (W \ Y) (popularSumset A B δ) ∧
      (#(W \ Y) : ℝ) ≤
        max 0 ((p : ℝ) - (#A : ℝ) - (#B : ℝ)) + 2 * (p : ℝ) * Real.sqrt δ + 1 := by
  have hp : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hα' : (#A : ℝ) = α * Fintype.card (ZMod p) := by simpa [ZMod.card] using hα
  have hβ' : (#B : ℝ) = β * Fintype.card (ZMod p) := by simpa [ZMod.card] using hβ
  obtain ⟨Y, W, Γ, S, hCY, hY, hΓ, hW, hS_ceil, hS_exp, hdisj⟩ :=
    exists_bohrUnion_cover_core (C := Finset.univ \ (A + B)) (θ := 0) hA hB hα' hβ' hδ0 hε0 hε1
      fun c hc ↦ by
        rw [Finset.addConvolution_eq_zero.mpr (Finset.mem_sdiff.mp hc).2, Nat.cast_zero, zero_mul]
  rw [zero_add] at hdisj
  refine ⟨Y, W, Γ, S, hCY, by simpa [ZMod.card] using hY, hΓ, hW, ?_, hS_exp, hdisj, ?_⟩
  · simpa [ZMod.card] using hS_ceil
  · have hsub := Finset.subset_compl_iff_disjoint_right.mpr hdisj
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (card_sdiff_popularSumset_zmod_le A B hδ0 hδ1 ?_ ?_)
    · rw [hα]; exact mul_le_mul_of_nonneg_right hminA hp
    · rw [hβ]; exact mul_le_mul_of_nonneg_right hminB hp

/-- Counterexample on `ZMod 5` demonstrating that the printed cardinality bound
`|W| ≤ p - |A| - |B| + 2 * p * √δ` in Proposition 1 (`\label{p:Semchankau_A+B}`, `main.tex`,
line 712) fails without the `+ 1` ceiling-rounding term from Theorem 8,
even when `C = univ \ (A + B) ≠ ∅`, `√δ ≤ min α β`, and `|Y|` is allowed the factor of `9`:
taking `p = 5`, `A = {0, 1, 2}` (`α = 3 / 5`), `B = {0, 1}` (`β = 2 / 5`), `δ = 1 / 400`, and
`ε = 1 / 1200`, we have `C = {4} ≠ ∅`, `9 * ε ^ 2 * α ^ 2 * β * δ⁻¹ ^ 2 * 5 = 18 / 25 < 1`
(forcing `Y = ∅`), and `4 ∈ W \ Y ⊆ W`, so `1 ≤ #(W \ Y) ≤ #W` whereas
`5 - #A - #B + 2 * 5 * √δ = 1 / 2 < 1`. -/
theorem exists_bohrUnion_compl_add_zmod5_counterexample :
    ∃ (A B : Finset (ZMod 5)) (α β δ ε : ℝ),
      A.Nonempty ∧ B.Nonempty ∧ (Finset.univ \ (A + B)).Nonempty ∧
      (#A : ℝ) = α * 5 ∧ (#B : ℝ) = β * 5 ∧
      0 < δ ∧ δ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      Real.sqrt δ ≤ α ∧ Real.sqrt δ ≤ β ∧
      ∀ Y W : Finset (ZMod 5),
        (Finset.univ \ (A + B)) \ Y ⊆ W →
        (#Y : ℝ) ≤ 9 * ε ^ 2 * α ^ 2 * β * δ⁻¹ ^ 2 * 5 →
        (5 : ℝ) - (#A : ℝ) - (#B : ℝ) + 2 * (5 : ℝ) * Real.sqrt δ < (#(W \ Y) : ℝ) ∧
        (5 : ℝ) - (#A : ℝ) - (#B : ℝ) + 2 * (5 : ℝ) * Real.sqrt δ < (#W : ℝ) := by
  have hA_card : #({0, 1, 2} : Finset (ZMod 5)) = 3 := by decide
  have hB_card : #({0, 1} : Finset (ZMod 5)) = 2 := by decide
  have h4_mem : (4 : ZMod 5) ∈ Finset.univ \ (({0, 1, 2} : Finset (ZMod 5)) + {0, 1}) := by decide
  have hsqrt : Real.sqrt (1 / 400 : ℝ) = 1 / 20 := by
    rw [show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨{0, 1, 2}, {0, 1}, 3 / 5, 2 / 5, 1 / 400, 1 / 1200,
    ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨4, h4_mem⟩,
    by rw [hA_card]; norm_num, by rw [hB_card]; norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hsqrt]; norm_num, by rw [hsqrt]; norm_num, ?_⟩
  intro Y W hsub hY
  norm_num at hY
  have hY_lt1 : #Y < 1 := by exact_mod_cast (show (#Y : ℝ) < 1 by linarith)
  have hY_emp : Y = ∅ := Finset.card_eq_zero.mp (by omega)
  subst hY_emp
  rw [Finset.sdiff_empty] at hsub ⊢
  have hW_pos : 1 ≤ #W := Finset.card_pos.mpr ⟨4, hsub h4_mem⟩
  have hW_r : (1 : ℝ) ≤ (#W : ℝ) := by exact_mod_cast hW_pos
  rw [hA_card, hB_card, hsqrt]
  norm_num
  linarith

/-- Counterexample on `ZMod 5` demonstrating that the printed cardinality bound
`|W| ≤ p - |A| - |B| + 2 * p * √(η + δ)` in Proposition 2 (`\label{p:Semchankau_A+B_alt}`,
`main.tex`, line 773) fails without the `+ 1` ceiling-rounding term even when `C ≠ ∅`,
`#A + #B ≤ p`, `η + δ ≤ 1`, and `√(η + δ) ≤ min α β`: taking `p = 5`, `A = {0, 1, 2}`,
`B = {0, 1}`, `C = {4}`, `η = 1 / 800`, `δ = 1 / 800`, and `ε = 1 / 2400` forces `Y = ∅` and
`1 ≤ #(W \ Y) ≤ #W`, whereas `5 - #A - #B + 2 * 5 * √(η + δ) = 1 / 2 < 1`. -/
theorem exists_bohrUnion_popularAdd_zmod5_counterexample :
    ∃ (A B C : Finset (ZMod 5)) (α β η δ ε : ℝ),
      A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
      (#A : ℝ) = α * 5 ∧ (#B : ℝ) = β * 5 ∧
      0 < η ∧ 0 < δ ∧ 0 < ε ∧ ε ≤ 1 ∧ η + δ ≤ 1 ∧
      Real.sqrt (η + δ) ≤ α ∧ Real.sqrt (η + δ) ≤ β ∧
      Disjoint C (popularSumset A B η) ∧
      ∀ Y W : Finset (ZMod 5),
        C \ Y ⊆ W →
        (#Y : ℝ) ≤ 9 * ε ^ 2 * α ^ 2 * β * δ⁻¹ ^ 2 * 5 →
        (5 : ℝ) - (#A : ℝ) - (#B : ℝ) + 2 * (5 : ℝ) * Real.sqrt (η + δ) < (#(W \ Y) : ℝ) ∧
        (5 : ℝ) - (#A : ℝ) - (#B : ℝ) + 2 * (5 : ℝ) * Real.sqrt (η + δ) < (#W : ℝ) := by
  have hA_card : #({0, 1, 2} : Finset (ZMod 5)) = 3 := by decide
  have hB_card : #({0, 1} : Finset (ZMod 5)) = 2 := by decide
  have h4_not : (4 : ZMod 5) ∉ ({0, 1, 2} : Finset (ZMod 5)) + {0, 1} := by decide
  have hsqrt : Real.sqrt ((1 / 800 : ℝ) + 1 / 800) = 1 / 20 := by
    rw [show (1 / 800 : ℝ) + 1 / 800 = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdisj : Disjoint ({4} : Finset (ZMod 5))
      (popularSumset ({0, 1, 2} : Finset (ZMod 5)) {0, 1} (1 / 800)) := by
    rw [Finset.disjoint_singleton_left, mem_popularSumset_iff, ZMod.card 5,
      Finset.addConvolution_eq_zero.mpr h4_not]
    norm_num
  refine ⟨{0, 1, 2}, {0, 1}, {4}, 3 / 5, 2 / 5, 1 / 800, 1 / 800, 1 / 2400,
    ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨4, by decide⟩,
    by rw [hA_card]; norm_num, by rw [hB_card]; norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hsqrt]; norm_num, by rw [hsqrt]; norm_num, hdisj, ?_⟩
  intro Y W hsub hY
  norm_num at hY
  have hY_lt1 : #Y < 1 := by exact_mod_cast (show (#Y : ℝ) < 1 by linarith)
  have hY_emp : Y = ∅ := Finset.card_eq_zero.mp (by omega)
  subst hY_emp
  rw [Finset.sdiff_empty] at hsub ⊢
  have hW_pos : 1 ≤ #W := Finset.card_pos.mpr ⟨4, hsub (Finset.mem_singleton_self 4)⟩
  have hW_r : (1 : ℝ) ≤ (#W : ℝ) := by exact_mod_cast hW_pos
  rw [hA_card, hB_card, hsqrt]
  norm_num
  linarith

/-- Counterexample on `ZMod 5` demonstrating that the printed cardinality bound
`|W| ≤ p - |A| - |B| + 2 * p * √(η + δ)` in Proposition 2 (`\label{p:Semchankau_A+B_alt}`,
`main.tex`, line 773) also requires clamping `p - |A| - |B|` to `max 0 (p - |A| - |B|)` even when
`1 ≤ √(η + δ) * p`: taking `p = 5`, `A = B = univ` (`α = β = 1`), `C = ∅`, and
`η = δ = ε = 1 / 50` gives `p - #A - #B + 2 * p * √(η + δ) = -3 < 0 ≤ #(W \ Y) ≤ #W`. -/
theorem exists_bohrUnion_popularAdd_neg_rhs_zmod5_counterexample :
    ∃ (A B C : Finset (ZMod 5)) (α β η δ ε : ℝ),
      A.Nonempty ∧ B.Nonempty ∧
      (#A : ℝ) = α * 5 ∧ (#B : ℝ) = β * 5 ∧
      0 < η ∧ 0 < δ ∧ 0 < ε ∧ ε ≤ 1 ∧ η + δ ≤ 1 ∧
      1 ≤ Real.sqrt (η + δ) * 5 ∧
      Real.sqrt (η + δ) ≤ α ∧ Real.sqrt (η + δ) ≤ β ∧
      Disjoint C (popularSumset A B η) ∧
      ∀ Y W : Finset (ZMod 5),
        (5 : ℝ) - (#A : ℝ) - (#B : ℝ) + 2 * (5 : ℝ) * Real.sqrt (η + δ) < (#(W \ Y) : ℝ) ∧
        (5 : ℝ) - (#A : ℝ) - (#B : ℝ) + 2 * (5 : ℝ) * Real.sqrt (η + δ) < (#W : ℝ) := by
  have hsqrt : Real.sqrt ((1 / 50 : ℝ) + 1 / 50) = 1 / 5 := by
    rw [show (1 / 50 : ℝ) + 1 / 50 = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨Finset.univ, Finset.univ, ∅, 1, 1, 1 / 50, 1 / 50, 1 / 50,
    ⟨0, Finset.mem_univ 0⟩, ⟨0, Finset.mem_univ 0⟩,
    by rw [Finset.card_univ, ZMod.card 5]; norm_num,
    by rw [Finset.card_univ, ZMod.card 5]; norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hsqrt]; norm_num, by rw [hsqrt]; norm_num, by rw [hsqrt]; norm_num,
    Finset.disjoint_empty_left _, ?_⟩
  intro Y W
  rw [Finset.card_univ, ZMod.card 5, hsqrt]
  have h1 : (0 : ℝ) ≤ (#(W \ Y) : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (#W : ℝ) := Nat.cast_nonneg _
  norm_num
  exact ⟨by linarith, by linarith⟩

end BohrCovering

end Papers.arxiv_2012_13433
