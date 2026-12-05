module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Duy Ho, "Extended
   cyclic codes, maximal arcs and ovoids", arXiv:2012.09399, https://arxiv.org/abs/2012.09399.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_09399.CyclicDenniston

import PaperLib.InformationTheory.Coding.PlotkinGriesmer
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.InformationTheory.Coding.Puncture.Basic

/-!
# Dual Distance and Polar Generator Representation for Maximal-Arc Codes

Formalizes Steps 1 and 2 toward Theorem 3 in Section 4 (`sec-arcs`) of `arXiv:2012.09399v2`
(`main.tex`) under standard Lean axioms:

1. `two_le_hammingMinDist_euclideanDual_of_max_arc_params`: any linear
   `[(q + 1)(t - 1) + 1, 3, (q + 1)(t - 1) + 1 - t]` code over `𝔽_q` (`1 < t < q`) has Euclidean
   dual minimum distance at least `2`, proved via puncturing and the Griesmer bound.
2. `polar_rep_of_max_arc_params`: any extended cyclic code over `𝔽_q` (`char F = 2`, `1 < t < q`)
   with parameters `[(q + 1)(t - 1) + 1, 3, (q + 1)(t - 1) + 1 - t]` has odd punctured block
   length `N = (q + 1)(t - 1)`, check polynomial `(X - 1) * q_poly` with `q_poly` irreducible of
   degree `2`, and parity-extended polar generator matrix `extPolarEvalMatrix hξ hKF N γ⁻¹`
   over a quadratic extension `K / F`.

## Main declarations

* `Papers.«arxiv-2012.09399».two_le_hammingMinDist_euclideanDual_of_max_arc_params`
* `Papers.«arxiv-2012.09399».polar_rep_of_max_arc_params`

## Source correspondence

* `main.tex` (`arXiv:2012.09399v2`): Section 4 (`sec-arcs`), Theorem 3 (`L443–448`).
-/

public section

namespace Papers.arxiv_2012_09399

open Matrix Polynomial Set TauCeti

/-! ### 1. Griesmer Dual-Distance Bound (`2 ≤ d(C^⊥)`) -/

section GriesmerDual

private lemma griesmerBound_max_arc_punctured {q t : ℕ} (ht1 : 1 < t) (htq : t < q) :
    griesmerBound q 3 (q * (t - 1)) = (q + 1) * (t - 1) + 1 := by
  have hq1 : 1 ≤ q := by omega
  have hq_pos : 0 < q := by omega
  have hdiv1 : (q * (t - 1) + q - 1) / q = t - 1 := by
    rw [show q * (t - 1) + q - 1 = q * (t - 1) + (q - 1) by omega,
      Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (by omega : q - 1 < q), add_zero]
  have hdiv2 : (t - 1 + q - 1) / q = 1 := by
    rw [show t - 1 + q - 1 = q * 1 + (t - 2) by omega,
      Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (by omega : t - 2 < q), add_zero]
  rw [griesmerBound_succ hq1, hdiv1, griesmerBound_succ hq1, griesmerBound_one_middle, hdiv2]
  ring

private lemma euclideanDual_ne_bot_of_max_arc_params {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] {t : ℕ} (ht1 : 1 < t) (htq : t < Fintype.card F) {C : LinearCode F ι}
    (hLen : Fintype.card ι = (Fintype.card F + 1) * (t - 1) + 1)
    (hDim : Module.finrank F C = 3) : C.euclideanDual ≠ ⊥ := fun hbot ↦ by
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  rw [hDim, hLen, hbot, finrank_bot, add_zero] at hsum
  have hq4 : 4 ≤ Fintype.card F + 1 := by omega
  have ht1' : 1 ≤ t - 1 := by omega
  have hN : 4 ≤ (Fintype.card F + 1) * (t - 1) := by nlinarith
  omega

/-- Any linear `[(q + 1)(t - 1) + 1, 3, (q + 1)(t - 1) + 1 - t]` code over `𝔽_q` (`1 < t < q`)
has Euclidean dual minimum distance at least `2`. -/
theorem two_le_hammingMinDist_euclideanDual_of_max_arc_params {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {t : ℕ} (ht1 : 1 < t) (htq : t < Fintype.card F)
    {C : LinearCode F ι} (hLen : Fintype.card ι = (Fintype.card F + 1) * (t - 1) + 1)
    (hDim : Module.finrank F C = 3)
    (hDist : (C : Set (ι → F)).hammingMinDist = (Fintype.card F + 1) * (t - 1) + 1 - t) :
    2 ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist := by
  classical
  have hdual_ne := euclideanDual_ne_bot_of_max_arc_params ht1 htq hLen hDim
  by_contra hlt
  obtain ⟨c', hc', hc'0, hc'wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist
    (fun h ↦ hdual_ne (Submodule.toAddSubgroup_injective h))
  have hw1 : 1 ≤ hammingNorm c' := hammingNorm_pos_iff.mpr hc'0
  have hw_lt : hammingNorm c' < 2 := by rw [Submodule.coe_toAddSubgroup] at hc'wt; omega
  have hw_eq1 : hammingNorm c' = 1 := by omega
  have hsupp_card : (Function.support c').ncard = 1 := by
    rw [← hammingNorm_eq_ncard_support, hw_eq1]
  obtain ⟨i₀, hi₀⟩ := Set.ncard_eq_one.mp hsupp_card
  have hc'i₀ : c' i₀ ≠ 0 := by
    rw [← Function.mem_support, hi₀]; exact Set.mem_singleton i₀
  have hc'_other : ∀ j : ι, j ≠ i₀ → c' j = 0 := fun j hj ↦ by
    by_contra hne
    have hmem : j ∈ Function.support c' := hne
    rw [hi₀, Set.mem_singleton_iff] at hmem
    exact hj hmem
  have hC_zero : ∀ x ∈ C, x i₀ = 0 := fun x hx ↦ by
    have hdot : x ⬝ᵥ c' = 0 := Submodule.mem_euclideanDual.mp hc' x hx
    have hsum : x ⬝ᵥ c' = x i₀ * c' i₀ :=
      Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [hc'_other j hj, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)
    rw [hsum] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right hc'i₀
  let P : LinearCode F ↥({i₀}ᶜ : Set ι) := puncture C ({i₀}ᶜ : Set ι)
  have hP_dim : Module.finrank F P = 3 := by
    have hp := TauCeti.finrank_puncture_eq C ({i₀}ᶜ : Set ι) fun x hx hx0 ↦ funext fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; exact hC_zero x hx
      · exact hx0 ⟨i, hi⟩
    change Module.finrank F P = Module.finrank F C at hp
    rw [hp, hDim]
  have hP_ne : P ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hP_dim; omega
  have hP_len : Fintype.card ↥({i₀}ᶜ : Set ι) = (Fintype.card F + 1) * (t - 1) := by
    have hcompl := Set.ncard_add_ncard_compl ({i₀} : Set ι)
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card, hLen, Set.ncard_eq_toFinset_card',
      Set.toFinset_card] at hcompl
    omega
  have hd_eq : Fintype.card F * (t - 1) = (Fintype.card F + 1) * (t - 1) + 1 - t := by
    rw [add_mul, one_mul, add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ t), Nat.add_sub_cancel]
  have hP_dist : Fintype.card F * (t - 1) ≤ (P : Set (↥({i₀}ᶜ : Set ι) → F)).hammingMinDist := by
    refine (Set.le_hammingMinDist_iff_hammingNorm
      (fun h ↦ hP_ne (Submodule.toAddSubgroup_injective h))).mpr fun y hy hy0 ↦ ?_
    obtain ⟨x, hxC, hxy⟩ := mem_puncture.mp hy
    have hx0 : x ≠ 0 := fun h0 ↦ hy0 (funext fun j ↦ by rw [← hxy j, h0]; rfl)
    have hsupp : Function.support x = Subtype.val '' Function.support y := by
      ext i
      simp only [Function.mem_support, Set.mem_image, Subtype.exists, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      refine ⟨fun hxi ↦ ?_, fun ⟨j, hj0, hyj, hj⟩ ↦ by subst hj; rwa [hxy ⟨j, hj0⟩]⟩
      have hi0 : i ≠ i₀ := fun h ↦ hxi (h ▸ hC_zero x hxC)
      exact ⟨i, hi0, by rwa [← hxy ⟨i, hi0⟩], rfl⟩
    have hnorm : hammingNorm y = hammingNorm x := by
      rw [hammingNorm_eq_ncard_support, hammingNorm_eq_ncard_support, hsupp,
        Set.ncard_image_of_injective _ Subtype.val_injective]
    rw [hd_eq, ← hDist, hnorm]
    exact Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx0
  have hgries : griesmerBound (Fintype.card F) 3 (Fintype.card F * (t - 1)) ≤
      Fintype.card ↥({i₀}ᶜ : Set ι) :=
    (TauCeti.griesmerBound_mono_right hP_dist (Fintype.card F) 3).trans
      ((TauCeti.griesmerBound_mono_middle hP_dim.ge (Fintype.card F) _).trans
        (TauCeti.griesmerBound_le_card hP_ne))
  rw [hP_len, griesmerBound_max_arc_punctured ht1 htq] at hgries
  omega

end GriesmerDual

/-! ### 2. Check Polynomial Structure, Irreducibility, and Odd Length -/

section CheckPolyStructure

private lemma odd_card_add_one {F : Type*} [Field F] [Fintype F] [CharP F 2] :
    Odd (Fintype.card F + 1) := by
  obtain ⟨n, -, hcard⟩ := FiniteField.card F 2
  rw [hcard]
  exact (even_two.pow_of_ne_zero n.ne_zero).add_one

private lemma coprime_card_add_sub_one {F : Type*} [Field F] [Fintype F] [CharP F 2] :
    Nat.Coprime (Fintype.card F + 1) (Fintype.card F - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (Fintype.card F + 1) (Fintype.card F - 1)
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hd1 := Nat.gcd_dvd_left (Fintype.card F + 1) (Fintype.card F - 1)
  have hd2 : (d : ℤ) ∣ 2 := by
    have hcast : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by zify [hq1]
    rw [show (2 : ℤ) = ((Fintype.card F : ℤ) + 1) - ((Fintype.card F : ℤ) - 1) by ring]
    exact dvd_sub (Int.natCast_dvd.mpr hd1) (hcast ▸ Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
  have hd_le : d ≤ 2 := Nat.le_of_dvd (by decide) (Int.natCast_dvd.mp hd2)
  obtain ⟨m, hm⟩ := (odd_card_add_one (F := F)).of_dvd_nat hd1
  omega

private lemma hammingNorm_parityExtend_le {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (v : Fin N → F) : hammingNorm (parityExtend v) ≤ hammingNorm v + 1 := by
  have hsupp : Function.support (parityExtend v) ⊆ insert none (some '' Function.support v) := by
    intro j hj
    cases j with
    | none => exact Set.mem_insert _ _
    | some i =>
      refine Set.mem_insert_of_mem _ ⟨i, ?_, rfl⟩
      simpa [Function.mem_support, parityExtend_some] using hj
  calc hammingNorm (parityExtend v)
      = (Function.support (parityExtend v)).ncard := hammingNorm_eq_ncard_support _
    _ ≤ (insert none (some '' Function.support v)).ncard :=
        Set.ncard_le_ncard hsupp (Set.toFinite _)
    _ ≤ (some '' Function.support v).ncard + 1 := Set.ncard_insert_le _ _
    _ = (Function.support v).ncard + 1 := by
        rw [Set.ncard_image_of_injective _ (Option.some_injective (α := Fin N))]
    _ = hammingNorm v + 1 := by rw [hammingNorm_eq_ncard_support]

private lemma not_X_sub_one_dvd_genPoly {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    {C' : LinearCode F (Fin N)} {g : F[X]} (hC'_gen : C' = cyclicCodeOfGenPoly N g)
    (hDual2 : 2 ≤ ((parityExtension C').euclideanDual : Set (Option (Fin N) → F)).hammingMinDist) :
    ¬ ((X - 1 : F[X]) ∣ g) := by
  intro hdvd
  have hsum_zero : ∀ x ∈ C', ∑ i : Fin N, x i = 0 := fun x hx ↦ by
    have hgx : g ∣ codewordToPoly x := mem_cyclicCodeOfGenPoly.mp (hC'_gen ▸ hx)
    have hroot : (codewordToPoly x).IsRoot 1 :=
      Polynomial.dvd_iff_isRoot.mp (by rw [C_1]; exact dvd_trans hdvd hgx)
    rw [Polynomial.IsRoot.def, eval_codewordToPoly] at hroot
    simpa only [one_pow, mul_one] using hroot
  have hy_none_zero : ∀ y ∈ parityExtension C', y none = 0 := fun y hy ↦ by
    obtain ⟨hyC', hysum⟩ := mem_parityExtension.mp hy
    rw [Fintype.sum_option] at hysum
    have hsome : ∑ i : Fin N, y (some i) = 0 := hsum_zero (y ∘ some) hyC'
    rw [hsome, add_zero] at hysum
    exact hysum
  let d₀ : Option (Fin N) → F := Pi.single none 1
  have hd₀_mem : d₀ ∈ (parityExtension C').euclideanDual :=
    Submodule.mem_euclideanDual.mpr fun y hy ↦ by
      have hdot : y ⬝ᵥ d₀ = y none * 1 :=
        Finset.sum_eq_single none (fun j _ hj ↦ by simp [d₀, hj])
          (fun h ↦ absurd (Finset.mem_univ none) h)
      rw [hdot, hy_none_zero y hy, zero_mul]
  have hd₀_ne : d₀ ≠ 0 := fun h0 ↦
    (one_ne_zero (α := F)) (by simpa [d₀] using congrFun h0 none)
  have hd₀_supp : Function.support d₀ = {none} := by
    ext j
    simp only [Function.mem_support, Set.mem_singleton_iff, d₀, Pi.single_apply]
    split_ifs with hj
    · subst hj; simp
    · simp [hj]
  have hd₀_norm : hammingNorm d₀ = 1 := by
    rw [hammingNorm_eq_ncard_support, hd₀_supp, Set.ncard_singleton]
  have hle := Set.hammingMinDist_le_hammingNorm
    ((parityExtension C').euclideanDual).zero_mem hd₀_mem hd₀_ne
  rw [hd₀_norm] at hle
  omega

private lemma factor_checkPoly_X_sub_one {F : Type*} [Field F] {N : ℕ} {g h : F[X]}
    (hh_mon : h.Monic) (hh_deg : h.natDegree = 3) (hgh : g * h = X ^ N - 1)
    (hg_not : ¬ ((X - 1 : F[X]) ∣ g)) :
    ∃ q_poly : F[X], q_poly.Monic ∧ q_poly.natDegree = 2 ∧ h = (X - 1) * q_poly := by
  have hX1_dvd : (X - 1 : F[X]) ∣ g * h := by
    rw [hgh, ← C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp
  have hX1_prime : Prime (X - 1 : F[X]) := by
    rw [← C_1]; exact (irreducible_X_sub_C (1 : F)).prime
  have hX1_dvd_h : (X - 1 : F[X]) ∣ h := (hX1_prime.dvd_or_dvd hX1_dvd).resolve_left hg_not
  obtain ⟨q_poly, hq_eq⟩ := hX1_dvd_h
  have hX1_mon : (X - 1 : F[X]).Monic := by rw [← C_1]; exact monic_X_sub_C (1 : F)
  have hX1_ne : (X - 1 : F[X]) ≠ 0 := hX1_mon.ne_zero
  have hq_ne : q_poly ≠ 0 := fun h0 ↦ hh_mon.ne_zero (by rw [hq_eq, h0, mul_zero])
  have hq_mon : q_poly.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hq_eq
    rw [hh_mon.leadingCoeff, leadingCoeff_mul, hX1_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq_deg : q_poly.natDegree = 2 := by
    have hdeg := natDegree_mul hX1_ne hq_ne
    rw [← hq_eq, hh_deg, ← C_1, natDegree_X_sub_C] at hdeg
    omega
  exact ⟨q_poly, hq_mon, hq_deg, hq_eq⟩

private lemma codewordToPoly_even_indicator {F : Type*} [Field F] {k : ℕ} :
    codewordToPoly (fun i : Fin (2 * k) ↦ if Even (i : ℕ) then (1 : F) else 0) =
      ∑ m ∈ Finset.range k, (X ^ 2 : F[X]) ^ m := by
  ext d
  have hsum_coeff : (∑ m ∈ Finset.range k, (X ^ 2 : F[X]) ^ m).coeff d =
      ∑ m ∈ Finset.range k, ((X ^ 2 : F[X]) ^ m).coeff d := by
    simp
  by_cases hd : d < 2 * k
  · have hcoe : d = (⟨d, hd⟩ : Fin (2 * k)).1 := rfl
    conv_lhs => rw [hcoe, coeff_codewordToPoly]
    dsimp only
    rw [hsum_coeff]
    simp_rw [← pow_mul, coeff_X_pow]
    by_cases hev : Even d
    · obtain ⟨m₀, hm₀⟩ := even_iff_two_dvd.mp hev
      have hm₀_mem : m₀ ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      simp only [hev, ↓reduceIte]
      rw [Finset.sum_eq_single m₀]
      · simp [hm₀]
      · intro m _ hmne; simp [show d ≠ 2 * m by omega]
      · intro hnot; exact absurd hm₀_mem hnot
    · simp only [hev, ↓reduceIte]
      exact (Finset.sum_eq_zero fun m _ ↦ by
        simp [show d ≠ 2 * m by rintro rfl; exact hev ⟨m, by omega⟩]).symm
  · rw [coeff_codewordToPoly_of_ge _ (by omega), hsum_coeff]
    simp_rw [← pow_mul, coeff_X_pow]
    exact (Finset.sum_eq_zero fun m hm ↦ by
      have := Finset.mem_range.mp hm
      simp [show d ≠ 2 * m by omega]).symm

private lemma X_sub_one_sq_char_two {F : Type*} [Field F] [CharP F 2] :
    (X - 1 : F[X]) ^ 2 = X ^ 2 - 1 := by
  have h2 : (2 : F[X]) = 0 := by rw [← C_ofNat, CharTwo.two_eq_zero, map_zero]
  calc (X - 1 : F[X]) ^ 2 = X ^ 2 - 1 - 2 * (X - 1) := by ring
    _ = X ^ 2 - 1 := by rw [h2, zero_mul, sub_zero]

private lemma X_pow_sub_one_sq_char_two {F : Type*} [Field F] [CharP F 2] (k : ℕ) :
    (X ^ k - 1 : F[X]) ^ 2 = X ^ (2 * k) - 1 := by
  have h2 : (2 : F[X]) = 0 := by rw [← C_ofNat, CharTwo.two_eq_zero, map_zero]
  calc (X ^ k - 1 : F[X]) ^ 2 = (X ^ k) ^ 2 - 1 - 2 * (X ^ k - 1) := by ring
    _ = X ^ (2 * k) - 1 := by rw [h2, zero_mul, sub_zero, ← pow_mul, mul_comm k 2]

private lemma not_isRoot_one_of_max_arc_params {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [DecidableEq F] {t : ℕ} (ht1 : 1 < t) (htq : t < Fintype.card F)
    {C' : LinearCode F (Fin ((Fintype.card F + 1) * (t - 1)))}
    (hDist : (parityExtension C' :
      Set (Option (Fin ((Fintype.card F + 1) * (t - 1))) → F)).hammingMinDist =
      (Fintype.card F + 1) * (t - 1) + 1 - t)
    {g h q_poly : F[X]} (hgh : g * h = X ^ ((Fintype.card F + 1) * (t - 1)) - 1)
    (hC'_gen : C' = cyclicCodeOfGenPoly ((Fintype.card F + 1) * (t - 1)) g)
    (hq_eq : h = (X - 1) * q_poly) : ¬ q_poly.IsRoot 1 := by
  intro hroot
  let N := (Fintype.card F + 1) * (t - 1)
  have hN_pos : 0 < N := mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt ht1)
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  rw [C_1] at hr
  have hh_sq : h = (X - 1) ^ 2 * r := by rw [hq_eq, hr, sq, mul_assoc]
  have hX1_sq_dvd : (X - 1 : F[X]) ^ 2 ∣ X ^ N - 1 := ⟨g * r, by rw [← hgh, hh_sq]; ring⟩
  rcases Nat.even_or_odd N with hEven | hOdd
  · obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hEven
    have hodd_q1 : Odd (Fintype.card F + 1) := odd_card_add_one
    have h2_dvd_t1 : 2 ∣ t - 1 := (hodd_q1.coprime_two_right.symm).dvd_of_dvd_mul_left ⟨k, hk⟩
    obtain ⟨m, hm⟩ := h2_dvd_t1
    have hm_pos : 1 ≤ m := by omega
    have ht3 : 3 ≤ t := by omega
    have hq4 : 4 ≤ Fintype.card F := by
      obtain ⟨n, -, hcard⟩ := FiniteField.card F 2
      have h3lt : 3 < 2 ^ (n : ℕ) := hcard ▸ (by omega : 3 < Fintype.card F)
      have hn2 : 2 ≤ (n : ℕ) := by
        by_contra hn
        have : (n : ℕ) ≤ 1 := by omega
        have : 2 ^ (n : ℕ) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) this
        omega
      rw [hcard]; exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hn2)
    have hlt_dist : k + 1 < N + 1 - t := by
      have hd_eq : Fintype.card F * (t - 1) = N + 1 - t := by
        dsimp [N]
        rw [add_mul, one_mul, add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ t), Nat.add_sub_cancel]
      have hk2 : 2 * k = (Fintype.card F + 1) * (t - 1) := hk.symm
      have h2lt : 2 * (k + 1) < 2 * (Fintype.card F * (t - 1)) := by nlinarith
      omega
    let v0 : Fin (2 * k) → F := fun i ↦ if Even (i : ℕ) then 1 else 0
    let e : Fin N ≃ Fin (2 * k) := finCongr hk
    let v : Fin N → F := v0 ∘ e
    have hv_poly : codewordToPoly v = ∑ j ∈ Finset.range k, (X ^ 2 : F[X]) ^ j := by
      rw [← codewordToPoly_even_indicator (F := F) (k := k)]
      ext d
      by_cases hd : d < N
      · have hd2 : d < 2 * k := hk ▸ hd
        have h1 : d = (⟨d, hd⟩ : Fin N).1 := rfl
        have h2 : d = (⟨d, hd2⟩ : Fin (2 * k)).1 := rfl
        conv_lhs => rw [h1, coeff_codewordToPoly]
        conv_rhs => rw [h2, coeff_codewordToPoly]
        simp [v, v0, e]
      · rw [coeff_codewordToPoly_of_ge _ (by omega),
          coeff_codewordToPoly_of_ge _ (by omega)]
    have hmul_poly : (X - 1 : F[X]) ^ 2 * codewordToPoly v = X ^ N - 1 := by
      rw [hv_poly, X_sub_one_sq_char_two, mul_comm, geom_sum_mul, ← pow_mul, ← hk]
    have hg_dvd : g ∣ codewordToPoly v := by
      have hX1_ne : (X - 1 : F[X]) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (by rw [← C_1]; exact X_sub_C_ne_zero 1)
      have heq : (X - 1 : F[X]) ^ 2 * codewordToPoly v = (X - 1 : F[X]) ^ 2 * (g * r) := by
        rw [hmul_poly, ← hgh, hh_sq]; ring
      exact ⟨r, mul_left_cancel₀ hX1_ne heq⟩
    have hv_mem : v ∈ C' := hC'_gen ▸ mem_cyclicCodeOfGenPoly.mpr hg_dvd
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have hval := congrFun h0 ⟨0, hN_pos⟩
      simp [v, v0, e] at hval
    have hsupp_v : Function.support v ⊆
        Set.range (fun j : Fin k ↦ (⟨2 * (j : ℕ), by omega⟩ : Fin N)) := by
      intro i hi
      have hev : Even (i : ℕ) := by
        by_contra hodd
        exact hi (by simp [v, v0, e, hodd])
      obtain ⟨j, hj⟩ := even_iff_two_dvd.mp hev
      exact ⟨⟨j, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hf_inj : Function.Injective (fun j : Fin k ↦ (⟨2 * (j : ℕ), by omega⟩ : Fin N)) :=
      fun j₁ j₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    have hv_norm : hammingNorm v ≤ k := by
      rw [hammingNorm_eq_ncard_support]
      calc (Function.support v).ncard
          ≤ (Set.range (fun j : Fin k ↦ (⟨2 * (j : ℕ), by omega⟩ : Fin N))).ncard :=
            Set.ncard_le_ncard hsupp_v (Set.toFinite _)
        _ = k := by
            rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hext_norm : hammingNorm (parityExtend v) ≤ k + 1 :=
      (hammingNorm_parityExtend_le v).trans (Nat.add_le_add_right hv_norm 1)
    have hext_ne : parityExtend v ≠ 0 :=
      fun h ↦ hv_ne (parityExtend_injective (h.trans (map_zero parityExtend).symm))
    have hv_ext_mem : parityExtend v ∈ parityExtension C' :=
      parityExtension_def C' ▸ Submodule.mem_map_of_mem hv_mem
    have hmin_le :=
      Set.hammingMinDist_le_hammingNorm (parityExtension C').zero_mem hv_ext_mem hext_ne
    rw [hDist] at hmin_le
    omega
  · have hsq : Squarefree (X ^ N - 1 : F[X]) := squarefree_X_pow_sub_one_of_odd_char_two hOdd
    have hunit : IsUnit (X - 1 : F[X]) := hsq (X - 1) (by rwa [← sq])
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [← C_1, natDegree_X_sub_C] at hdeg0
    omega

private lemma codewordToPoly_inv_pow_sub_one {F : Type*} [Field F] {N : ℕ} (a : F) :
    codewordToPoly (fun i : Fin N ↦ a⁻¹ ^ (i : ℕ) - 1) =
      ∑ i ∈ Finset.range N, (C a⁻¹ * X : F[X]) ^ i - ∑ i ∈ Finset.range N, (X : F[X]) ^ i := by
  ext d
  have hsum1 : (∑ i ∈ Finset.range N, (C a⁻¹ * X : F[X]) ^ i).coeff d =
      ∑ i ∈ Finset.range N, ((C a⁻¹ * X : F[X]) ^ i).coeff d := by
    simp
  have hsum2 : (∑ i ∈ Finset.range N, (X : F[X]) ^ i).coeff d =
      ∑ i ∈ Finset.range N, ((X : F[X]) ^ i).coeff d := by
    simp
  rw [coeff_sub, hsum1, hsum2]
  simp_rw [mul_pow, ← map_pow, coeff_C_mul_X_pow, coeff_X_pow]
  by_cases hd : d < N
  · have hcoe : d = (⟨d, hd⟩ : Fin N).1 := rfl
    conv_lhs => rw [hcoe, coeff_codewordToPoly]
    have hd_mem : d ∈ Finset.range N := Finset.mem_range.mpr hd
    rw [Finset.sum_eq_single d (fun i _ hi ↦ by simp [hi.symm]) (fun h ↦ absurd hd_mem h),
      Finset.sum_eq_single d (fun i _ hi ↦ by simp [hi.symm]) (fun h ↦ absurd hd_mem h)]
    simp
  · rw [coeff_codewordToPoly_of_ge _ (by omega),
      Finset.sum_eq_zero (fun i hi ↦ by have := Finset.mem_range.mp hi; simp [show d ≠ i by omega]),
      Finset.sum_eq_zero (fun i hi ↦ by have := Finset.mem_range.mp hi; simp [show d ≠ i by omega]),
      sub_zero]

private lemma not_isRoot_base_of_max_arc_params {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [DecidableEq F] {t : ℕ} (ht1 : 1 < t) (htq : t < Fintype.card F)
    {C' : LinearCode F (Fin ((Fintype.card F + 1) * (t - 1)))}
    (hDist : (parityExtension C' :
      Set (Option (Fin ((Fintype.card F + 1) * (t - 1))) → F)).hammingMinDist =
      (Fintype.card F + 1) * (t - 1) + 1 - t)
    {g h q_poly : F[X]} (hgh : g * h = X ^ ((Fintype.card F + 1) * (t - 1)) - 1)
    (hC'_gen : C' = cyclicCodeOfGenPoly ((Fintype.card F + 1) * (t - 1)) g)
    (hq_eq : h = (X - 1) * q_poly)
    (hq_not1 : ¬ q_poly.IsRoot 1) : ∀ a : F, ¬ q_poly.IsRoot a := by
  intro a hroot_a
  let N := (Fintype.card F + 1) * (t - 1)
  have hN_pos : 0 < N := mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt ht1)
  have ha1 : a ≠ 1 := fun h1 ↦ hq_not1 (h1 ▸ hroot_a)
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_a
  have hh_fac : h = (X - 1) * (X - C a) * r := by rw [hq_eq, hr, mul_assoc]
  have ha_pow : a ^ N = 1 := by
    have hdvd1 : X - C a ∣ h := ⟨(X - 1) * r, by rw [hh_fac]; ring⟩
    have hdvd : X - C a ∣ X ^ N - 1 := dvd_trans hdvd1 ⟨g, by rw [mul_comm, hgh]⟩
    have hrootN := Polynomial.dvd_iff_isRoot.mp hdvd
    rw [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at hrootN
    exact hrootN
  have ha0 : a ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_pow hN_pos.ne'] at ha_pow)
  let u : Fˣ := Units.mk0 a ha0
  let ord : ℕ := orderOf u
  have hord_pos : 0 < ord := orderOf_pos u
  have hu1 : u ≠ 1 := fun h1 ↦ ha1 (congrArg Units.val h1)
  have hord_gt1 : 1 < ord :=
    Nat.lt_of_le_of_ne hord_pos fun h1 ↦ hu1 (orderOf_eq_one_iff.mp h1.symm)
  have huN : u ^ N = 1 := Units.ext (by simp [u, ha_pow])
  have huq1 : u ^ (Fintype.card F - 1) = 1 :=
    Units.ext (by simp [u, FiniteField.pow_card_sub_one_eq_one a ha0])
  have hord_dvd_N : ord ∣ N := orderOf_dvd_of_pow_eq_one huN
  have hord_dvd_q1 : ord ∣ Fintype.card F - 1 := orderOf_dvd_of_pow_eq_one huq1
  have hcop : Nat.Coprime (Fintype.card F + 1) ord :=
    coprime_card_add_sub_one.coprime_dvd_right hord_dvd_q1
  have hord_dvd_t1 : ord ∣ t - 1 := hcop.symm.dvd_of_dvd_mul_left hord_dvd_N
  have hord_le_t1 : ord ≤ t - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt ht1) hord_dvd_t1
  have hN_mul : ord * (N / ord) = N := Nat.mul_div_cancel' hord_dvd_N
  have ht_lt_div : t < N / ord := by
    have hmul : ord * t < ord * (N / ord) := by
      rw [hN_mul]
      calc ord * t ≤ (t - 1) * t := Nat.mul_le_mul_right t hord_le_t1
        _ < (t - 1) * (Fintype.card F + 1) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (Nat.sub_pos_of_lt ht1)
        _ = N := mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hdiv_le_N : N / ord ≤ N := Nat.div_le_self N ord
  have hlt_dist : N - N / ord + 1 < N + 1 - t := by
    have ht_le_N : t ≤ N := by nlinarith
    omega
  let v : Fin N → F := fun i ↦ a⁻¹ ^ (i : ℕ) - 1
  have hP1 : (X - C a : F[X]) * ∑ i ∈ Finset.range N, (C a⁻¹ * X : F[X]) ^ i =
      C a * (X ^ N - 1) := by
    have hg := geom_sum_mul (C a⁻¹ * X : F[X]) N
    have hpowN : (C a⁻¹ * X : F[X]) ^ N = X ^ N := by
      rw [mul_pow, ← map_pow, inv_pow, ha_pow, inv_one, map_one, one_mul]
    have hCa : C a * (C a⁻¹ * X - 1) = X - C a := by
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul]
    calc (X - C a : F[X]) * ∑ i ∈ Finset.range N, (C a⁻¹ * X : F[X]) ^ i
        = C a * ((∑ i ∈ Finset.range N, (C a⁻¹ * X : F[X]) ^ i) * (C a⁻¹ * X - 1)) := by
          rw [← hCa]; ring
      _ = C a * (X ^ N - 1) := by rw [hg, hpowN]
  have hP0 : (X - 1 : F[X]) * ∑ i ∈ Finset.range N, (X : F[X]) ^ i = X ^ N - 1 := by
    rw [mul_comm, geom_sum_mul]
  have hmul_poly : (X - 1 : F[X]) * (X - C a) * codewordToPoly v =
      (X ^ N - 1) * (C (a - 1) * X) := by
    rw [codewordToPoly_inv_pow_sub_one, mul_sub]
    have hleft : (X - 1 : F[X]) * (X - C a) * ∑ i ∈ Finset.range N, (C a⁻¹ * X : F[X]) ^ i =
        (X - 1) * (C a * (X ^ N - 1)) := by rw [mul_assoc, hP1]
    have hright : (X - 1 : F[X]) * (X - C a) * ∑ i ∈ Finset.range N, (X : F[X]) ^ i =
        (X - C a) * (X ^ N - 1) := by
      calc (X - 1 : F[X]) * (X - C a) * ∑ i ∈ Finset.range N, (X : F[X]) ^ i
          = (X - C a) * ((X - 1) * ∑ i ∈ Finset.range N, (X : F[X]) ^ i) := by ring
        _ = (X - C a) * (X ^ N - 1) := by rw [hP0]
    rw [hleft, hright, map_sub, map_one]
    ring
  have hg_dvd : g ∣ codewordToPoly v := by
    have hne : (X - 1 : F[X]) * (X - C a) ≠ 0 :=
      mul_ne_zero (by rw [← C_1]; exact X_sub_C_ne_zero 1) (X_sub_C_ne_zero a)
    have heq : (X - 1 : F[X]) * (X - C a) * codewordToPoly v =
        (X - 1 : F[X]) * (X - C a) * (g * r * (C (a - 1) * X)) := by
      rw [hmul_poly, ← hgh, hh_fac]; ring
    exact ⟨r * (C (a - 1) * X), by rw [← mul_assoc]; exact mul_left_cancel₀ hne heq⟩
  have hv_mem : v ∈ C' := hC'_gen ▸ mem_cyclicCodeOfGenPoly.mpr hg_dvd
  have h1_lt_N : 1 < N := lt_of_lt_of_le hord_gt1 (Nat.le_of_dvd hN_pos hord_dvd_N)
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 ⟨1, h1_lt_N⟩
    simp only [v, pow_one, Pi.zero_apply, sub_eq_zero] at hval
    exact ha1 (by rw [← inv_inv a, hval, inv_one])
  let f : Fin (N / ord) → Fin N := fun j ↦ ⟨ord * (j : ℕ), by
    calc ord * (j : ℕ) < ord * (N / ord) := Nat.mul_lt_mul_of_pos_left j.2 hord_pos
      _ = N := hN_mul⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
    Fin.ext (Nat.mul_left_cancel hord_pos (congrArg Fin.val h))
  have ha_inv_ord : a⁻¹ ^ ord = 1 := by
    have hu_inv : u⁻¹ ^ ord = 1 := by rw [inv_pow, pow_orderOf_eq_one, inv_one]
    simpa [u] using congrArg Units.val hu_inv
  have hf_zero : ∀ j : Fin (N / ord), v (f j) = 0 := fun j ↦ by
    dsimp [v, f]
    rw [pow_mul, ha_inv_ord, one_pow, sub_self]
  have hcompl_ge : N / ord ≤ (Function.support v)ᶜ.ncard := by
    have hsub : Set.range f ⊆ (Function.support v)ᶜ := by
      rintro _ ⟨j, rfl⟩
      simp [Function.mem_support, hf_zero j]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  have hsum_compl := Set.ncard_add_ncard_compl (Function.support v)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← hammingNorm_eq_ncard_support] at hsum_compl
  have hv_norm : hammingNorm v ≤ N - N / ord := by omega
  have hext_norm : hammingNorm (parityExtend v) ≤ N - N / ord + 1 :=
    (hammingNorm_parityExtend_le v).trans (Nat.add_le_add_right hv_norm 1)
  have hext_ne : parityExtend v ≠ 0 :=
    fun h ↦ hv_ne (parityExtend_injective (h.trans (map_zero parityExtend).symm))
  have hv_ext_mem : parityExtend v ∈ parityExtension C' :=
    parityExtension_def C' ▸ Submodule.mem_map_of_mem hv_mem
  have hmin_le :=
    Set.hammingMinDist_le_hammingNorm (parityExtension C').zero_mem hv_ext_mem hext_ne
  rw [hDist] at hmin_le
  omega

private lemma irreducible_factor_and_odd_len_of_max_arc_params {F : Type*} [Field F] [Fintype F]
    [CharP F 2] [DecidableEq F] {t : ℕ} (ht1 : 1 < t) (htq : t < Fintype.card F)
    {C' : LinearCode F (Fin ((Fintype.card F + 1) * (t - 1)))}
    (hDist : (parityExtension C' :
      Set (Option (Fin ((Fintype.card F + 1) * (t - 1))) → F)).hammingMinDist =
      (Fintype.card F + 1) * (t - 1) + 1 - t)
    (hDual2 : 2 ≤ ((parityExtension C').euclideanDual :
      Set (Option (Fin ((Fintype.card F + 1) * (t - 1))) → F)).hammingMinDist)
    {g h : F[X]} (hh_mon : h.Monic) (hh_deg : h.natDegree = 3)
    (hgh : g * h = X ^ ((Fintype.card F + 1) * (t - 1)) - 1)
    (hC'_gen : C' = cyclicCodeOfGenPoly ((Fintype.card F + 1) * (t - 1)) g) :
    Odd ((Fintype.card F + 1) * (t - 1)) ∧
      ∃ q_poly : F[X], q_poly.Monic ∧ Irreducible q_poly ∧ q_poly.natDegree = 2 ∧
        h = (X - 1) * q_poly := by
  have hg_not1 := not_X_sub_one_dvd_genPoly hC'_gen hDual2
  obtain ⟨q_poly, hq_mon, hq_deg, hq_eq⟩ := factor_checkPoly_X_sub_one hh_mon hh_deg hgh hg_not1
  have hq_not1 := not_isRoot_one_of_max_arc_params ht1 htq hDist hgh hC'_gen hq_eq
  have hq_noroots :=
    not_isRoot_base_of_max_arc_params ht1 htq hDist hgh hC'_gen hq_eq hq_not1
  have hq_irred : Irreducible q_poly :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hq_deg]; decide) hq_noroots
  have hodd_N : Odd ((Fintype.card F + 1) * (t - 1)) := by
    by_contra hnot
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
    have hX1_dvd_Xk : (X - 1 : F[X]) ∣ X ^ k - 1 := by
      rw [← C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp
    have hq_dvd_sq : q_poly ∣ (X ^ k - 1) ^ 2 :=
      dvd_trans (hq_eq ▸ dvd_mul_left q_poly _)
        ⟨g, by rw [mul_comm, hgh, hk, X_pow_sub_one_sq_char_two]⟩
    have hq_dvd_Xk : q_poly ∣ X ^ k - 1 :=
      hq_irred.prime.dvd_of_dvd_pow hq_dvd_sq
    have hX1_irred : Irreducible (X - 1 : F[X]) := by
      rw [← C_1]; exact irreducible_X_sub_C (1 : F)
    have hcop : IsCoprime (X - 1 : F[X]) q_poly :=
      hX1_irred.coprime_iff_not_dvd.mpr fun hdvd ↦
        hq_not1 (Polynomial.dvd_iff_isRoot.mp (by rwa [C_1]))
    have hh_dvd_Xk : h ∣ X ^ k - 1 := by rw [hq_eq]; exact hcop.mul_dvd hX1_dvd_Xk hq_dvd_Xk
    obtain ⟨s, hs⟩ := hh_dvd_Xk
    have hgh_eq : h * g = h * (s * (X ^ k - 1)) := by
      calc h * g = g * h := mul_comm h g
        _ = (X ^ k - 1) ^ 2 := by rw [hgh, hk, X_pow_sub_one_sq_char_two]
        _ = (h * s) * (X ^ k - 1) := by rw [sq, ← hs]
        _ = h * (s * (X ^ k - 1)) := mul_assoc _ _ _
    have hg_eq : g = s * (X ^ k - 1) := mul_left_cancel₀ hh_mon.ne_zero hgh_eq
    exact hg_not1 (dvd_trans hX1_dvd_Xk ⟨s, by rw [hg_eq, mul_comm]⟩)
  exact ⟨hodd_N, q_poly, hq_mon, hq_irred, hq_deg, hq_eq⟩

end CheckPolyStructure

/-! ### 3. Shared Polar Generator Representation for Maximal-Arc Codes -/

section PolarRepresentation

/-- Every extended cyclic `[(q + 1)(t - 1) + 1, 3, (q + 1)(t - 1) + 1 - t]` code over `𝔽_q`
(`char F = 2`, `1 < t < q`) has odd punctured block length `N = (q + 1)(t - 1)` and is
permutation-equivalent to the parity extension `(extPolarEvalMatrix hξ hKF N γ⁻¹).generatedBy`
over a quadratic extension `K / F`, with `γ ^ N = 1`, `γ ∉ F`, and linearly independent rows. -/
theorem polar_rep_of_max_arc_params {F ι : Type*} [Field F] [Fintype F] [CharP F 2]
    [DecidableEq F] [Fintype ι] {t : ℕ} (ht1 : 1 < t) (htq : t < Fintype.card F)
    {C : LinearCode F ι} (hExt : IsExtendedCyclicCode C)
    (hLen : Fintype.card ι = (Fintype.card F + 1) * (t - 1) + 1)
    (hDim : Module.finrank F C = 3)
    (hDist : (C : Set (ι → F)).hammingMinDist = (Fintype.card F + 1) * (t - 1) + 1 - t) :
    Odd ((Fintype.card F + 1) * (t - 1)) ∧
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F K) (ξ : K)
        (hKF : Module.finrank F K = 2) (hξ : ξ ∉ Set.range (algebraMap F K))
        (γ : K) (C' : LinearCode F (Fin ((Fintype.card F + 1) * (t - 1)))),
        γ ^ ((Fintype.card F + 1) * (t - 1)) = 1 ∧
        γ ∉ Set.range (algebraMap F K) ∧
        IsPermutationEquivalent C (parityExtension C') ∧
        parityExtension C' =
          (extPolarEvalMatrix hξ hKF ((Fintype.card F + 1) * (t - 1)) γ⁻¹).generatedBy ∧
        LinearIndependent F
          (extPolarEvalMatrix hξ hKF ((Fintype.card F + 1) * (t - 1)) γ⁻¹).row := by
  let N := (Fintype.card F + 1) * (t - 1)
  obtain ⟨n, C', hn_card, hC'_cyc, hperm⟩ := isExtendedCyclicCode_iff.mp hExt
  have hn_eq : n = (Fintype.card F + 1) * (t - 1) := by omega
  subst hn_eq
  have hN_pos : 0 < N := mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt ht1)
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hExt_len : Fintype.card (Option (Fin N)) = N + 1 := by
    rw [Fintype.card_option, Fintype.card_fin]
  have hExt_dim : Module.finrank F (parityExtension C') = 3 := by
    rw [← hperm.finrank_eq, hDim]
  have hC'_dim : Module.finrank F C' = 3 := by
    rw [← finrank_parityExtension, hExt_dim]
  have hExt_dist :
      (parityExtension C' : Set (Option (Fin N) → F)).hammingMinDist = N + 1 - t := by
    rw [← hperm.hammingMinDist_eq, hDist]
  have hDual2 :
      2 ≤ ((parityExtension C').euclideanDual : Set (Option (Fin N) → F)).hammingMinDist :=
    two_le_hammingMinDist_euclideanDual_of_max_arc_params ht1 htq hExt_len hExt_dim hExt_dist
  obtain ⟨g, h, _, hh_mon, hgh, hC'_gen, hC'_rec, _, _, hh_deg⟩ :=
    exists_checkPoly_of_isCyclicCode hC'_cyc
  rw [hC'_dim] at hh_deg
  obtain ⟨hodd_N, q_poly, hq_mon, hq_irred, hq_deg, hq_eq⟩ :=
    irreducible_factor_and_odd_len_of_max_arc_params ht1 htq hExt_dist hDual2
      hh_mon hh_deg hgh hC'_gen
  obtain ⟨K, _, _, _, ξ, hKF, hξ, hsplit2⟩ := exists_quadratic_extension_char_two F
  obtain ⟨γ, hγ_root⟩ := hsplit2 q_poly hq_irred hq_deg
  have hγ_pow : γ ^ N = 1 := by
    have hdvd : q_poly ∣ X ^ N - 1 :=
      dvd_trans (hq_eq ▸ dvd_mul_left q_poly _) ⟨g, by rw [mul_comm, hgh]⟩
    obtain ⟨r, hr⟩ := hdvd
    have hev := congrArg (aeval γ) hr
    rw [map_mul, hγ_root, zero_mul, map_sub, map_pow, aeval_X, map_one] at hev
    exact sub_eq_zero.mp hev
  have hγ_notF : γ ∉ Set.range (algebraMap F K) := by
    rintro ⟨a, rfl⟩
    have hroot : q_poly.IsRoot a := by
      rw [Polynomial.IsRoot.def]
      apply (algebraMap F K).injective
      rw [map_zero, ← Polynomial.eval₂_at_apply, ← aeval_def, hγ_root]
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    rcases hq_irred.isUnit_or_isUnit hr with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [natDegree_X_sub_C] at h0
      omega
    · have hr0 : r ≠ 0 := fun h0 ↦ hq_mon.ne_zero (by rw [hr, h0, mul_zero])
      have hmul := natDegree_mul (X_sub_C_ne_zero a) hr0
      rw [← hr, hq_deg, natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu] at hmul
      omega
  have hγ_ne1 : γ ≠ 1 := fun h1 ↦ hγ_notF ⟨1, by rw [map_one, h1]⟩
  obtain ⟨hpol_rec, _, hpol_li⟩ :=
    generatedBy_evalMatrix_eq_cyclicCodeOfGenPoly_of_one_mul_irred hξ hKF hN_pos.ne'
      hγ_pow hγ_notF hq_mon hq_irred hγ_root
  have hext_gen : parityExtension C' = (extPolarEvalMatrix hξ hKF N γ⁻¹).generatedBy := by
    rw [hC'_rec, hq_eq, ← hpol_rec]
    exact parityExtension_generatedBy_evalMatrix hξ hKF hodd_N hγ_ne1 hγ_pow
  have hext_li := linearIndependent_extPolarEvalMatrix_row hξ hKF hodd_N
    (inv_ne_one.mpr hγ_ne1) (by rw [inv_pow, hγ_pow, inv_one]) hpol_li
  exact ⟨hodd_N, K, inferInstance, inferInstance, inferInstance, ξ, hKF, hξ, γ, C',
    hγ_pow, hγ_notF, hperm, hext_gen, hext_li⟩

end PolarRepresentation

end Papers.arxiv_2012_09399

end
