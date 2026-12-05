module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Liu, "Examples on the sharpness of an
   inequality about multiplicities over hyperfields", arXiv:2010.09492 (v1),
   https://arxiv.org/abs/2010.09492, DOI: https://doi.org/10.13140/RG.2.2.22666.70089. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_09492.SignChanges
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Grabiner's Construction and Simultaneous Sharpness over the Sign Hyperfield

This module formalizes the second half of Section 3.1 (Proposition 3.1.5 and Remark 3.1.6) of Ziqi
Liu's preprint *Examples on the sharpness of an inequality about multiplicities over hyperfields*
(`arXiv:2010.09492v1`) under standard Lean axioms:

1. **Grabiner's polynomial (`HyperPoly.grabinerPoly`)**: explicit real polynomial
   `∑_{i=0}^n (s_i / (2n)^{i^2}) T^i` realizing any prescribed sign sequence
   `s : Fin (n + 1) → SignHyperfield` with nonzero leading sign, achieving positive root
   multiplicity sum equal to `σ(p)` (`exists_real_poly_pos_roots_eq_signChanges`, Proposition
   3.1.5).
2. **Simultaneous sharpness along `realSignHom : ℝ → 𝕊` (`exists_corresponding_eq_mult_sign`)**:
   for every polynomial `p_bar` over `SignHyperfield`, Grabiner's polynomial simultaneously
   achieves equality `∑_{a ∈ f⁻¹(b)} mult_a(P) = mult_b(p_bar)` across all `b ∈ 𝕊` (Remark 3.1.6),
   together with a compiling counterexample (`remark_3_1_6_same_parity_counterexample`) to the
   intermediate sign-product remark when consecutive nonzero indices have the same parity.

## Main declarations

- `Papers.arxiv_2010_09492.HyperPoly.realOfSign`,
  `Papers.arxiv_2010_09492.HyperPoly.grabinerPoly`: canonical embedding `𝕊 → ℝ` and Grabiner's
  polynomial `∑_{i=0}^n (s_i / (2n)^{i^2}) T^i`.
- `Papers.arxiv_2010_09492.HyperPoly.exists_real_poly_pos_roots_eq_signChanges`: Grabiner's
  positive-root realization theorem (Proposition 3.1.5).
- `Papers.arxiv_2010_09492.HyperPoly.exists_corresponding_eq_mult_sign`: simultaneous sharpness
  of the multiplicity inequality under `realSignHom : ℝ → 𝕊` for all `b ∈ 𝕊` (Remark 3.1.6).
- `Papers.arxiv_2010_09492.HyperPoly.remark_3_1_6_same_parity_counterexample`: counterexample to
  `P(-(2n)^{2k}) P(-(2n)^{2l}) < 0` when `s_k s_l = 1` and `k ≡ l (mod 2)`.

## Source correspondence

- `main.tex` (`arXiv:2010.09492v1`), Section 3.1:
  - `HyperPoly.grabinerPoly`, `HyperPoly.exists_real_poly_pos_roots_eq_signChanges`
    (Proposition 3.1.5).
  - `HyperPoly.exists_corresponding_eq_mult_sign`,
    `HyperPoly.remark_3_1_6_same_parity_counterexample` (Remark 3.1.6).

## Formalization notes

- Remark 3.1.6 (`main.tex`, line 668) asserts
  `p(-(2n)^{2k}) p(-(2n)^{2l}) < 0` for consecutive nonzero `s_k, s_l` with `s_k s_l > 0`, which
  fails when `k` and `l` have the same parity (`HyperPoly.remark_3_1_6_same_parity_counterexample`);
  `HyperPoly.exists_corresponding_eq_mult_sign` establishes the intended negative-root count via
  `p(-T)` (`s_k (-1)^k` vs `s_l (-1)^l`).
-/

public section

namespace Papers.arxiv_2010_09492

namespace HyperPoly

/-! ### 1. Grabiner's Polynomial and Evaluation Sign Dominance (Proposition 3.1.5) -/

/-- Canonical embedding `𝕊 → ℝ` sending `-1 ↦ -1`, `0 ↦ 0`, and `1 ↦ 1`. -/
def realOfSign : SignHyperfield → ℝ
  | .negOne => -1
  | .zero => 0
  | .one => 1

/-- Evaluation of `realOfSign` at `-1`. -/
@[simp, grind =] theorem realOfSign_negOne : realOfSign (-1) = -1 := by rfl

/-- Evaluation of `realOfSign` at `0`. -/
@[simp, grind =] theorem realOfSign_zero : realOfSign 0 = 0 := by rfl

/-- Evaluation of `realOfSign` at `1`. -/
@[simp, grind =] theorem realOfSign_one : realOfSign 1 = 1 := by rfl

private lemma realSignHom_realOfSign (x : SignHyperfield) :
    realSignHom ⟨realOfSign x⟩ = x := by
  rcases x with _ | _ | _
  · exact realSignHom_of_neg (by norm_num [realOfSign])
  · exact realSignHom_zero
  · exact realSignHom_of_pos (by norm_num [realOfSign])

private lemma abs_realOfSign_le_one (x : SignHyperfield) : |realOfSign x| ≤ 1 := by
  rcases x with _ | _ | _ <;> norm_num [realOfSign]

private lemma realOfSign_eq_zero_iff {x : SignHyperfield} : realOfSign x = 0 ↔ x = 0 := by
  rcases x with _ | _ | _
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩; norm_num [realOfSign] at h
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩; norm_num [realOfSign] at h

private lemma realOfSign_mul (x y : SignHyperfield) :
    realOfSign (x * y) = realOfSign x * realOfSign y := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> norm_num [realOfSign]

/-- Grabiner's real polynomial `∑_{i=0}^n (s_i / (2n)^{i^2}) T^i` realizing any sign sequence
`s : Fin (n + 1) → SignHyperfield`. -/
noncomputable def grabinerPoly (n : ℕ) (s : Fin (n + 1) → SignHyperfield) : Polynomial ℝ :=
  ∑ i : Fin (n + 1),
    Polynomial.monomial (i : ℕ) (realOfSign (s i) / ((2 * n : ℝ) ^ ((i : ℕ) ^ 2)))

/-- Unfolding of `grabinerPoly`. -/
theorem grabinerPoly_def (n : ℕ) (s : Fin (n + 1) → SignHyperfield) :
    grabinerPoly n s = ∑ i : Fin (n + 1),
      Polynomial.monomial (i : ℕ) (realOfSign (s i) / ((2 * n : ℝ) ^ ((i : ℕ) ^ 2))) := by rfl

/-- Coefficient of `grabinerPoly n s` at `i ≤ n`. -/
theorem coeff_grabinerPoly_of_le (n : ℕ) (s : Fin (n + 1) → SignHyperfield) {i : ℕ} (hi : i ≤ n) :
    (grabinerPoly n s).coeff i =
      realOfSign (s ⟨i, Nat.lt_succ_of_le hi⟩) / ((2 * n : ℝ) ^ (i ^ 2)) := by
  rw [grabinerPoly_def]
  have hsum : (∑ j : Fin (n + 1),
      Polynomial.monomial (j : ℕ) (realOfSign (s j) / ((2 * n : ℝ) ^ ((j : ℕ) ^ 2)))).coeff i =
      ∑ j : Fin (n + 1),
        (Polynomial.monomial (j : ℕ)
          (realOfSign (s j) / ((2 * n : ℝ) ^ ((j : ℕ) ^ 2)))).coeff i :=
    map_sum (Polynomial.lcoeff ℝ i) _ _
  rw [hsum, Finset.sum_eq_single ⟨i, Nat.lt_succ_of_le hi⟩]
  · simp
  · intro b _ hb
    rw [Polynomial.coeff_monomial, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) hb)]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Coefficient of `grabinerPoly n s` above degree `n`. -/
theorem coeff_grabinerPoly_of_gt (n : ℕ) (s : Fin (n + 1) → SignHyperfield) {i : ℕ} (hi : n < i) :
    (grabinerPoly n s).coeff i = 0 := by
  rw [grabinerPoly_def]
  have hsum : (∑ j : Fin (n + 1),
      Polynomial.monomial (j : ℕ) (realOfSign (s j) / ((2 * n : ℝ) ^ ((j : ℕ) ^ 2)))).coeff i =
      ∑ j : Fin (n + 1),
        (Polynomial.monomial (j : ℕ)
          (realOfSign (s j) / ((2 * n : ℝ) ^ ((j : ℕ) ^ 2)))).coeff i :=
    map_sum (Polynomial.lcoeff ℝ i) _ _
  rw [hsum]
  apply Finset.sum_eq_zero
  intro b _
  rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ by omega)]

private lemma grabiner_denom_pos (n i : ℕ) (hi : i ≤ n) : 0 < (2 * n : ℝ) ^ (i ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hi0 : i = 0 := by omega
    subst hi0; norm_num
  · exact pow_pos (by positivity) _

private lemma realSignHom_coeff_grabinerPoly (n : ℕ) (s : Fin (n + 1) → SignHyperfield)
    (i : Fin (n + 1)) : realSignHom ⟨(grabinerPoly n s).coeff i⟩ = s i := by
  rw [coeff_grabinerPoly_of_le n s (Nat.lt_succ_iff.mp i.2), div_eq_mul_inv]
  have hpos : 0 < ((2 * n : ℝ) ^ ((i : ℕ) ^ 2))⁻¹ :=
    inv_pos.mpr (grabiner_denom_pos n i (Nat.lt_succ_iff.mp i.2))
  change realSignHom (⟨realOfSign (s i)⟩ * ⟨((2 * n : ℝ) ^ ((i : ℕ) ^ 2))⁻¹⟩) = s i
  rw [realSignHom.map_mul, realSignHom_realOfSign, realSignHom_of_pos hpos]
  exact mul_one (s i)

private lemma grabinerPoly_ne_zero (n : ℕ) {s : Fin (n + 1) → SignHyperfield}
    (hs_top : s (Fin.last n) ≠ 0) : grabinerPoly n s ≠ 0 := by
  intro h0
  have hc := congrArg (fun P : Polynomial ℝ ↦ P.coeff n) h0
  rw [coeff_grabinerPoly_of_le n s le_rfl, Polynomial.coeff_zero, div_eq_zero_iff] at hc
  rcases hc with hnum | hden
  · exact hs_top (realOfSign_eq_zero_iff.mp hnum)
  · exact (grabiner_denom_pos n n le_rfl).ne' hden

private lemma natDegree_grabinerPoly (n : ℕ) {s : Fin (n + 1) → SignHyperfield}
    (hs_top : s (Fin.last n) ≠ 0) : (grabinerPoly n s).natDegree = n := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact fun _ hi ↦ coeff_grabinerPoly_of_gt n s hi
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_grabinerPoly_of_le n s le_rfl]
    exact div_ne_zero (mt realOfSign_eq_zero_iff.mp hs_top) (grabiner_denom_pos n n le_rfl).ne'

private lemma mapPoly_grabinerPoly (n : ℕ) {s : Fin (n + 1) → SignHyperfield}
    (hs_top : s (Fin.last n) ≠ 0) :
    (ofPoly (grabinerPoly n s) (grabinerPoly_ne_zero n hs_top)).mapPoly realSignHom =
      ofFn n s hs_top := by
  ext i
  · simp [natDegree_grabinerPoly n hs_top]
  · by_cases hi : i ≤ n
    · rw [coeff_mapPoly, coeff_ofPoly, coeff_ofFn_of_le n s hs_top hi]
      exact realSignHom_coeff_grabinerPoly n s ⟨i, Nat.lt_succ_of_le hi⟩
    · push Not at hi
      rw [coeff_mapPoly, coeff_ofPoly, coeff_grabinerPoly_of_gt n s hi,
        coeff_ofFn_of_gt n s hs_top hi]
      exact realSignHom_zero

private lemma grabiner_eval_sign {n : ℕ} (hn : 1 ≤ n) (s : Fin (n + 1) → SignHyperfield)
    (ε : SignHyperfield) (hε : ε ≠ 0) (k : Fin (n + 1)) (hsk : s k ≠ 0) :
    realSignHom ⟨(grabinerPoly n s).eval
      (realOfSign ε * (2 * n : ℝ) ^ (2 * (k : ℕ)))⟩ = ε ^ (k : ℕ) * s k := by
  let B : ℝ := 2 * n
  have hB_ge2 : (2 : ℝ) ≤ B := by dsimp [B]; exact_mod_cast Nat.mul_le_mul_left 2 hn
  have hB_pos : 0 < B := by linarith
  have hB_ge1 : (1 : ℝ) ≤ B := by linarith
  have hε_abs : |realOfSign ε| = 1 := by
    rcases ε with _ | _ | _
    · norm_num [realOfSign]
    · exact absurd rfl hε
    · norm_num [realOfSign]
  let x : ℝ := realOfSign ε * B ^ (2 * (k : ℕ))
  let term : Fin (n + 1) → ℝ := fun i ↦
    realOfSign (s i) / B ^ ((i : ℕ) ^ 2) * x ^ (i : ℕ)
  have heval : (grabinerPoly n s).eval x = ∑ i : Fin (n + 1), term i := by
    change Polynomial.evalRingHom x (grabinerPoly n s) = ∑ i : Fin (n + 1), term i
    rw [grabinerPoly_def, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [term, B, Polynomial.eval_monomial]
  have hx_pow : ∀ i : ℕ, x ^ i = (realOfSign ε) ^ i * B ^ (2 * (k : ℕ) * i) := by
    intro i; dsimp [x]; rw [mul_pow, ← pow_mul]
  have hmain : term k = realOfSign (ε ^ (k : ℕ) * s k) * B ^ ((k : ℕ) ^ 2) := by
    dsimp [term]
    rw [hx_pow, realOfSign_mul]
    have hpow_ε : (realOfSign ε) ^ (k : ℕ) = realOfSign (ε ^ (k : ℕ)) := by
      induction (k : ℕ) with
      | zero => norm_num [realOfSign]
      | succ m ih => rw [pow_succ, pow_succ, realOfSign_mul, ih]
    have hexp : 2 * (k : ℕ) * (k : ℕ) = (k : ℕ) ^ 2 + (k : ℕ) ^ 2 := by ring
    rw [hpow_ε, hexp, pow_add]
    have hden_ne : B ^ ((k : ℕ) ^ 2) ≠ 0 := (pow_pos hB_pos _).ne'
    field_simp [hden_ne]
  have hbound_other : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase k,
      |term i| ≤ B ^ ((k : ℕ) ^ 2) / B := by
    intro i hi
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hne_nat : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hik (Fin.ext h)
    have hexp_le : 2 * (k : ℕ) * (i : ℕ) + 1 ≤ (k : ℕ) ^ 2 + (i : ℕ) ^ 2 := by
      have hne_int : ((k : ℤ) - (i : ℤ)) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne hne_nat.symm)
      have hsq : (1 : ℤ) ≤ ((k : ℤ) - (i : ℤ)) ^ 2 := by
        rcases lt_or_gt_of_ne hne_int with h | h <;> nlinarith
      zify; nlinarith
    have hpow_le : B ^ (2 * (k : ℕ) * (i : ℕ) + 1) ≤ B ^ ((k : ℕ) ^ 2 + (i : ℕ) ^ 2) :=
      pow_le_pow_right₀ hB_ge1 hexp_le
    rw [pow_succ, pow_add] at hpow_le
    have hBi_pos : 0 < B ^ ((i : ℕ) ^ 2) := pow_pos hB_pos _
    have hratio : B ^ (2 * (k : ℕ) * (i : ℕ)) / B ^ ((i : ℕ) ^ 2) ≤ B ^ ((k : ℕ) ^ 2) / B := by
      rw [div_le_div_iff₀ hBi_pos hB_pos]
      linarith
    dsimp [term]
    rw [hx_pow, abs_mul, abs_div, abs_mul, abs_of_pos hBi_pos, abs_of_pos (pow_pos hB_pos _),
      abs_pow, hε_abs, one_pow, one_mul]
    have hs_le : |realOfSign (s i)| ≤ 1 := abs_realOfSign_le_one (s i)
    calc |realOfSign (s i)| / B ^ ((i : ℕ) ^ 2) * B ^ (2 * (k : ℕ) * (i : ℕ))
        = |realOfSign (s i)| * (B ^ (2 * (k : ℕ) * (i : ℕ)) / B ^ ((i : ℕ) ^ 2)) := by ring
      _ ≤ 1 * (B ^ ((k : ℕ) ^ 2) / B) :=
          mul_le_mul hs_le hratio (by positivity) zero_le_one
      _ = B ^ ((k : ℕ) ^ 2) / B := one_mul _
  have hrest_abs : |∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase k, term i| ≤
      (1 / 2 : ℝ) * B ^ ((k : ℕ) ^ 2) := by
    have hcard : ((Finset.univ : Finset (Fin (n + 1))).erase k).card = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin, Nat.add_sub_cancel]
    calc |∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase k, term i|
        ≤ ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase k, |term i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin (n + 1))).erase k, (B ^ ((k : ℕ) ^ 2) / B) :=
          Finset.sum_le_sum hbound_other
      _ = (n : ℝ) * (B ^ ((k : ℕ) ^ 2) / B) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = (1 / 2 : ℝ) * B ^ ((k : ℕ) ^ 2) := by
          dsimp [B]
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn_ne]
  have hsplit : ∑ i : Fin (n + 1), term i =
      term k + ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase k, term i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  rw [heval, hsplit, hmain]
  have hBk_pos : 0 < B ^ ((k : ℕ) ^ 2) := pow_pos hB_pos _
  have hprod_ne : ε ^ (k : ℕ) * s k ≠ 0 := mul_ne_zero (pow_ne_zero _ hε) hsk
  rw [abs_le] at hrest_abs
  rcases hprod : ε ^ (k : ℕ) * s k with _ | _ | _
  · have hval : realOfSign SignHyperfield.negOne = -1 := rfl
    rw [hval]; exact realSignHom_of_neg (by linarith)
  · exact absurd hprod hprod_ne
  · have hval : realOfSign SignHyperfield.one = 1 := rfl
    rw [hval]; exact realSignHom_of_pos (by linarith)

/-! ### 2. Root Separation and Simultaneous Sharpness along `ℝ → 𝕊` (Prop 3.1.5 & Rem 3.1.6) -/

private lemma exists_root_Ioo_of_opp_sign {P : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hs : realSignHom ⟨P.eval a⟩ = -realSignHom ⟨P.eval b⟩) (ha0 : realSignHom ⟨P.eval a⟩ ≠ 0) :
    ∃ r : ℝ, a < r ∧ r < b ∧ P.IsRoot r := by
  have hcont : ContinuousOn (fun x ↦ P.eval x) (Set.Icc a b) := P.continuous.continuousOn
  rcases h1 : realSignHom ⟨P.eval a⟩ with _ | _ | _
  · have hpa_neg : P.eval a < 0 := realSignHom_eq_negOne_iff.mp h1
    have h2 : realSignHom ⟨P.eval b⟩ = .one := by
      rw [h1] at hs; have h := congrArg Neg.neg hs; rw [neg_neg] at h; exact h.symm
    have hpb_pos : 0 < P.eval b := realSignHom_eq_one_iff.mp h2
    have h0_mem : (0 : ℝ) ∈ Set.Icc (P.eval a) (P.eval b) := ⟨hpa_neg.le, hpb_pos.le⟩
    obtain ⟨r, ⟨har, hrb⟩, hr0⟩ := intermediate_value_Icc hab.le hcont h0_mem
    refine ⟨r, lt_of_le_of_ne har (fun h ↦ ?_), lt_of_le_of_ne hrb (fun h ↦ ?_), hr0⟩ <;>
      (subst h; linarith)
  · exact absurd h1 ha0
  · have hpa_pos : 0 < P.eval a := realSignHom_eq_one_iff.mp h1
    have h2 : realSignHom ⟨P.eval b⟩ = .negOne := by
      rw [h1] at hs; have h := congrArg Neg.neg hs; rw [neg_neg] at h; exact h.symm
    have hpb_neg : P.eval b < 0 := realSignHom_eq_negOne_iff.mp h2
    have h0_mem : (0 : ℝ) ∈ Set.Icc (P.eval b) (P.eval a) := ⟨hpb_neg.le, hpa_pos.le⟩
    obtain ⟨r, ⟨har, hrb⟩, hr0⟩ := intermediate_value_Icc' hab.le hcont h0_mem
    refine ⟨r, lt_of_le_of_ne har (fun h ↦ ?_), lt_of_le_of_ne hrb (fun h ↦ ?_), hr0⟩ <;>
      (subst h; linarith)

private lemma grabiner_pos_roots_ge {n : ℕ} (hn : 1 ≤ n) {s : Fin (n + 1) → SignHyperfield}
    (hs_top : s (Fin.last n) ≠ 0) :
    (ofFn n s hs_top).signChanges ≤
      ((grabinerPoly n s).roots.filter (fun a : ℝ ↦ realSignHom ⟨a⟩ = 1)).card := by
  classical
  let P := grabinerPoly n s
  have hP : P ≠ 0 := grabinerPoly_ne_zero n hs_top
  let pbar := ofFn n s hs_top
  let B : ℝ := 2 * n
  have hB_gt1 : 1 < B := by
    dsimp [B]
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hn
    linarith
  have hB_pos : 0 < B := by linarith
  let x : ℕ → ℝ := fun k ↦ B ^ (2 * k)
  have hx_mono : StrictMono x := fun a b hab ↦ pow_lt_pow_right₀ hB_gt1 (by omega)
  let S := (Finset.range pbar.deg).filter (IsSignChangeAt pbar)
  have hr_ex : ∀ k ∈ S, ∃ r : ℝ, x k < r ∧
      (∀ hk : k < pbar.deg, r < x (nextNZ pbar k hk)) ∧
      r ∈ (P.roots.filter (fun a : ℝ ↦ realSignHom ⟨a⟩ = 1)).toFinset := by
    intro k hkS
    have hk_lt : k < pbar.deg := Finset.mem_range.mp (Finset.mem_filter.mp hkS).1
    have hk_le_n : k ≤ n := by simp only [pbar, deg_ofFn] at hk_lt; omega
    obtain ⟨hpk_ne, hpv_eq⟩ := coeff_nextNZ_of_signChange hk_lt (Finset.mem_filter.mp hkS).2
    let v := nextNZ pbar k hk_lt
    obtain ⟨hkv, hv_le, hpv_ne, _⟩ := nextNZ_spec pbar hk_lt
    have hv_le_n : v ≤ n := by simp only [pbar, deg_ofFn] at hv_le; exact hv_le
    have hsk : s ⟨k, Nat.lt_succ_of_le hk_le_n⟩ = pbar.coeff k :=
      (coeff_ofFn_of_le n s hs_top hk_le_n).symm
    have hsv : s ⟨v, Nat.lt_succ_of_le hv_le_n⟩ = pbar.coeff v :=
      (coeff_ofFn_of_le n s hs_top hv_le_n).symm
    have hev_k : realSignHom ⟨P.eval (x k)⟩ = pbar.coeff k := by
      have h := grabiner_eval_sign hn s 1 (by decide) ⟨k, Nat.lt_succ_of_le hk_le_n⟩ (hsk ▸ hpk_ne)
      simpa [P, x, B, hsk] using h
    have hev_v : realSignHom ⟨P.eval (x v)⟩ = pbar.coeff v := by
      have h := grabiner_eval_sign hn s 1 (by decide) ⟨v, Nat.lt_succ_of_le hv_le_n⟩ (hsv ▸ hpv_ne)
      simpa [P, x, B, hsv] using h
    obtain ⟨r, hxr, hrxv, hroot⟩ := exists_root_Ioo_of_opp_sign (hx_mono hkv)
      (by rw [hev_k, hev_v, hpv_eq, neg_neg]) (hev_k ▸ hpk_ne)
    have hr_pos : 0 < r := lt_trans (pow_pos hB_pos _) hxr
    refine ⟨r, hxr, fun _ ↦ hrxv, ?_⟩
    rw [Multiset.mem_toFinset, Multiset.mem_filter, Polynomial.mem_roots hP]
    exact ⟨hroot, realSignHom_of_pos hr_pos⟩
  let rho : ℕ → ℝ := fun k ↦ if hk : k ∈ S then Classical.choose (hr_ex k hk) else 0
  have hrho_spec : ∀ k (hk : k ∈ S), x k < rho k ∧
      (∀ hlt : k < pbar.deg, rho k < x (nextNZ pbar k hlt)) ∧
      rho k ∈ (P.roots.filter (fun a : ℝ ↦ realSignHom ⟨a⟩ = 1)).toFinset := by
    intro k hk; simp only [rho, hk, ↓reduceDIte]; exact Classical.choose_spec (hr_ex k hk)
  have hinj : Set.InjOn rho S := by
    intro k₁ hk₁ k₂ hk₂ heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hk₁_lt : k₁ < pbar.deg := Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1
      have hk₂_lt : k₂ < pbar.deg := Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1
      obtain ⟨hpk₂_ne, _⟩ := coeff_nextNZ_of_signChange hk₂_lt (Finset.mem_filter.mp hk₂).2
      have hv_le : nextNZ pbar k₁ hk₁_lt ≤ k₂ := nextNZ_le_of_lt_ne_zero hk₁_lt hlt hpk₂_ne
      linarith [(hrho_spec k₁ hk₁).2.1 hk₁_lt, hx_mono.monotone hv_le, (hrho_spec k₂ hk₂).1]
    · rfl
    · have hk₁_lt : k₁ < pbar.deg := Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1
      have hk₂_lt : k₂ < pbar.deg := Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1
      obtain ⟨hpk₁_ne, _⟩ := coeff_nextNZ_of_signChange hk₁_lt (Finset.mem_filter.mp hk₁).2
      have hv_le : nextNZ pbar k₂ hk₂_lt ≤ k₁ := nextNZ_le_of_lt_ne_zero hk₂_lt hgt hpk₁_ne
      linarith [(hrho_spec k₂ hk₂).2.1 hk₂_lt, hx_mono.monotone hv_le, (hrho_spec k₁ hk₁).1]
  have hsub : S.image rho ⊆ (P.roots.filter (fun a : ℝ ↦ realSignHom ⟨a⟩ = 1)).toFinset := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩; exact (hrho_spec k hk).2.2
  calc pbar.signChanges = S.card := signChanges_eq_card_filter pbar
    _ = (S.image rho).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (P.roots.filter (fun a : ℝ ↦ realSignHom ⟨a⟩ = 1)).toFinset.card :=
        Finset.card_le_card hsub
    _ ≤ (P.roots.filter (fun a : ℝ ↦ realSignHom ⟨a⟩ = 1)).card := Multiset.toFinset_card_le _

private lemma grabiner_neg_roots_ge {n : ℕ} (hn : 1 ≤ n) {s : Fin (n + 1) → SignHyperfield}
    (hs_top : s (Fin.last n) ≠ 0) :
    (ofFn n s hs_top).negVar.signChanges ≤
      ((grabinerPoly n s).roots.filter (fun a : ℝ ↦ realSignHom ⟨a⟩ = -1)).card := by
  classical
  let P := grabinerPoly n s
  have hP : P ≠ 0 := grabinerPoly_ne_zero n hs_top
  let qbar := (ofFn n s hs_top).negVar
  let B : ℝ := 2 * n
  have hB_gt1 : 1 < B := by
    dsimp [B]
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hn
    linarith
  have hB_pos : 0 < B := by linarith
  let y : ℕ → ℝ := fun k ↦ -(B ^ (2 * k))
  have hy_anti : StrictAnti y := fun a b hab ↦ neg_lt_neg (pow_lt_pow_right₀ hB_gt1 (by omega))
  let S := (Finset.range qbar.deg).filter (IsSignChangeAt qbar)
  have hr_ex : ∀ k ∈ S, ∃ r : ℝ,
      (∀ hk : k < qbar.deg, y (nextNZ qbar k hk) < r) ∧ r < y k ∧
      r ∈ (P.roots.filter (fun a : ℝ ↦ realSignHom ⟨a⟩ = -1)).toFinset := by
    intro k hkS
    have hk_lt : k < qbar.deg := Finset.mem_range.mp (Finset.mem_filter.mp hkS).1
    have hk_le_n : k ≤ n := by simp only [qbar, deg_negVar, deg_ofFn] at hk_lt; omega
    obtain ⟨hqk_ne, hqv_eq⟩ := coeff_nextNZ_of_signChange hk_lt (Finset.mem_filter.mp hkS).2
    let v := nextNZ qbar k hk_lt
    obtain ⟨hkv, hv_le, hqv_ne, _⟩ := nextNZ_spec qbar hk_lt
    have hv_le_n : v ≤ n := by simp only [qbar, deg_negVar, deg_ofFn] at hv_le; exact hv_le
    have hsk_ne : s ⟨k, Nat.lt_succ_of_le hk_le_n⟩ ≠ 0 := fun h0 ↦ hqk_ne (by
      rw [coeff_negVar, coeff_ofFn_of_le n s hs_top hk_le_n, h0, MulZeroClass.mul_zero])
    have hsv_ne : s ⟨v, Nat.lt_succ_of_le hv_le_n⟩ ≠ 0 := fun h0 ↦ hqv_ne (by
      change qbar.coeff v = 0
      rw [coeff_negVar, coeff_ofFn_of_le n s hs_top hv_le_n, h0, MulZeroClass.mul_zero])
    have hev_k : realSignHom ⟨P.eval (y k)⟩ = qbar.coeff k := by
      have h := grabiner_eval_sign hn s (-1) (by decide) ⟨k, Nat.lt_succ_of_le hk_le_n⟩ hsk_ne
      simpa [P, y, B, qbar, coeff_ofFn_of_le n s hs_top hk_le_n] using h
    have hev_v : realSignHom ⟨P.eval (y v)⟩ = qbar.coeff v := by
      have h := grabiner_eval_sign hn s (-1) (by decide) ⟨v, Nat.lt_succ_of_le hv_le_n⟩ hsv_ne
      simpa [P, y, B, qbar, coeff_ofFn_of_le n s hs_top hv_le_n] using h
    obtain ⟨r, hyvr, hryk, hroot⟩ := exists_root_Ioo_of_opp_sign (hy_anti hkv)
      (by rw [hev_v, hev_k, hqv_eq]) (hev_v ▸ hqv_ne)
    have hr_neg : r < 0 := lt_trans hryk (neg_neg_of_pos (pow_pos hB_pos _))
    refine ⟨r, fun _ ↦ hyvr, hryk, ?_⟩
    rw [Multiset.mem_toFinset, Multiset.mem_filter, Polynomial.mem_roots hP]
    exact ⟨hroot, realSignHom_of_neg hr_neg⟩
  let rho : ℕ → ℝ := fun k ↦ if hk : k ∈ S then Classical.choose (hr_ex k hk) else 0
  have hrho_spec : ∀ k (hk : k ∈ S),
      (∀ hlt : k < qbar.deg, y (nextNZ qbar k hlt) < rho k) ∧ rho k < y k ∧
      rho k ∈ (P.roots.filter (fun a : ℝ ↦ realSignHom ⟨a⟩ = -1)).toFinset := by
    intro k hk; simp only [rho, hk, ↓reduceDIte]; exact Classical.choose_spec (hr_ex k hk)
  have hinj : Set.InjOn rho S := by
    intro k₁ hk₁ k₂ hk₂ heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hk₁_lt : k₁ < qbar.deg := Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1
      have hk₂_lt : k₂ < qbar.deg := Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1
      obtain ⟨hqk₂_ne, _⟩ := coeff_nextNZ_of_signChange hk₂_lt (Finset.mem_filter.mp hk₂).2
      have hv_le : nextNZ qbar k₁ hk₁_lt ≤ k₂ := nextNZ_le_of_lt_ne_zero hk₁_lt hlt hqk₂_ne
      linarith [(hrho_spec k₁ hk₁).1 hk₁_lt, hy_anti.antitone hv_le, (hrho_spec k₂ hk₂).2.1]
    · rfl
    · have hk₁_lt : k₁ < qbar.deg := Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1
      have hk₂_lt : k₂ < qbar.deg := Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1
      obtain ⟨hqk₁_ne, _⟩ := coeff_nextNZ_of_signChange hk₁_lt (Finset.mem_filter.mp hk₁).2
      have hv_le : nextNZ qbar k₂ hk₂_lt ≤ k₁ := nextNZ_le_of_lt_ne_zero hk₂_lt hgt hqk₁_ne
      linarith [(hrho_spec k₂ hk₂).1 hk₂_lt, hy_anti.antitone hv_le, (hrho_spec k₁ hk₁).2.1]
  have hsub : S.image rho ⊆ (P.roots.filter (fun a : ℝ ↦ realSignHom ⟨a⟩ = -1)).toFinset := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩; exact (hrho_spec k hk).2.2
  calc qbar.signChanges = S.card := signChanges_eq_card_filter qbar
    _ = (S.image rho).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (P.roots.filter (fun a : ℝ ↦ realSignHom ⟨a⟩ = -1)).toFinset.card :=
        Finset.card_le_card hsub
    _ ≤ (P.roots.filter (fun a : ℝ ↦ realSignHom ⟨a⟩ = -1)).card := Multiset.toFinset_card_le _

/-- For every sign sequence `s : Fin (n + 1) → SignHyperfield` with nonzero leading sign, Grabiner's
polynomial `P ∈ ℝ[T]` has degree `n`, coefficient signs `s_i`, and positive root multiplicity sum
equal to the number of sign changes. -/
theorem exists_real_poly_pos_roots_eq_signChanges (n : ℕ) (s : Fin (n + 1) → SignHyperfield)
    (hs_top : s (Fin.last n) ≠ 0) :
    ∃ (P : Polynomial ℝ) (hP : P ≠ 0),
      P.natDegree = n ∧
      (∀ i : Fin (n + 1), realSignHom ⟨P.coeff i⟩ = s i) ∧
      (∑ᶠ a ∈ {a : ℝ | 0 < a}, P.rootMultiplicity a) =
        ((ofPoly P hP).mapPoly realSignHom).signChanges := by
  classical
  let P := grabinerPoly n s
  have hP : P ≠ 0 := grabinerPoly_ne_zero n hs_top
  refine ⟨P, hP, natDegree_grabinerPoly n hs_top, realSignHom_coeff_grabinerPoly n s, ?_⟩
  have hset : {a : ℝ | 0 < a} = {a : ℝ | realSignHom ⟨a⟩ = 1} := by
    ext a; exact realSignHom_eq_one_iff.symm
  rw [hset, finsum_rootMultiplicity_preimage_eq_card_filter, mapPoly_grabinerPoly n hs_top]
  apply le_antisymm
  · have hle := card_roots_filter_le_mult_mapPoly realSignHom P hP 1
    rwa [mapPoly_grabinerPoly n hs_top, mult_one_eq_signChanges] at hle
  · rcases eq_or_ne n 0 with rfl | hn0
    · rw [signChanges_def, deg_ofFn]; simp
    · exact grabiner_pos_roots_ge (Nat.pos_of_ne_zero hn0) hs_top

/-- Simultaneous sharpness of the multiplicity inequality under `realSignHom : ℝ → 𝕊`: for every
polynomial `p_bar` over `SignHyperfield`, there exists a single corresponding real polynomial `P`
achieving equality `∑_{a ∈ f⁻¹(b)} mult_a(P) = mult_b(p_bar)` for every `b ∈ 𝕊`. -/
theorem exists_corresponding_eq_mult_sign (p_bar : HyperPoly SignHyperfield) :
    ∃ (P : Polynomial ℝ) (hP : P ≠ 0),
      IsCorrespondingPoly realSignHom p_bar (ofPoly P hP) ∧
      ∀ b : SignHyperfield,
        (∑ᶠ a ∈ {a : ℝ | realSignHom ⟨a⟩ = b}, P.rootMultiplicity a) = mult b p_bar := by
  classical
  let n := p_bar.deg
  let s : Fin (n + 1) → SignHyperfield := fun i ↦ p_bar.coeff i
  have hs_top : s (Fin.last n) ≠ 0 := p_bar.leading_ne_zero
  have hpbar_eq : ofFn n s hs_top = p_bar := by
    ext i
    · rfl
    · by_cases hi : i ≤ n
      · exact coeff_ofFn_of_le n s hs_top hi
      · push Not at hi
        rw [coeff_ofFn_of_gt n s hs_top hi, p_bar.coeff_eq_zero_of_gt hi]
  let P := grabinerPoly n s
  have hP : P ≠ 0 := grabinerPoly_ne_zero n hs_top
  have hmap : (ofPoly P hP).mapPoly realSignHom = p_bar :=
    (mapPoly_grabinerPoly n hs_top).trans hpbar_eq
  have hsc0_of_deg0 : ∀ r : HyperPoly SignHyperfield, r.deg = 0 → r.signChanges = 0 := by
    intro r hr; rw [signChanges_def, hr]; simp
  refine ⟨P, hP, (isCorrespondingPoly_iff _ _ _).mpr hmap, fun b ↦ ?_⟩
  rcases b with _ | _ | _
  · change (∑ᶠ a ∈ {a : ℝ | realSignHom ⟨a⟩ = -1}, P.rootMultiplicity a) = mult (-1) p_bar
    rw [finsum_rootMultiplicity_preimage_eq_card_filter]
    apply le_antisymm
    · rw [← hmap]; exact card_roots_filter_le_mult_mapPoly realSignHom P hP (-1)
    · rw [← hpbar_eq, mult_negOne_eq_signChanges_negVar]
      rcases eq_or_ne n 0 with hn0 | hn0
      · rw [hsc0_of_deg0 _ (by simp [hn0])]; exact Nat.zero_le _
      · exact grabiner_neg_roots_ge (Nat.pos_of_ne_zero hn0) hs_top
  · change (∑ᶠ a ∈ {a : ℝ | realSignHom ⟨a⟩ = 0}, P.rootMultiplicity a) = mult 0 p_bar
    have hset0 : {a : ℝ | realSignHom ⟨a⟩ = 0} = {0} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, realSignHom.map_eq_zero_iff]
      exact ⟨congrArg DiscreteHyper.val, fun h ↦ DiscreteHyper.ext h⟩
    have h0_disc : (⟨(0 : ℝ)⟩ : DiscreteHyper ℝ) = 0 := rfl
    rw [hset0, finsum_mem_singleton, ← mult_ofPoly_eq_rootMultiplicity P hP 0, h0_disc,
      ← mult_zero_mapPoly realSignHom (ofPoly P hP), hmap]
  · change (∑ᶠ a ∈ {a : ℝ | realSignHom ⟨a⟩ = 1}, P.rootMultiplicity a) = mult 1 p_bar
    rw [finsum_rootMultiplicity_preimage_eq_card_filter]
    apply le_antisymm
    · rw [← hmap]; exact card_roots_filter_le_mult_mapPoly realSignHom P hP 1
    · rw [← hpbar_eq, mult_one_eq_signChanges]
      rcases eq_or_ne n 0 with hn0 | hn0
      · rw [hsc0_of_deg0 _ (by simp [hn0])]; exact Nat.zero_le _
      · exact grabiner_pos_roots_ge (Nat.pos_of_ne_zero hn0) hs_top

/-- Same-parity counterexample to the intermediate sign-product assertion on negative evaluation
points: for `n = 2` and `s = ![1, 0, 1]`, `s 0` and `s 2` are consecutive nonzero coefficients
with `s 0 * s 2 = 1`, yet Grabiner's polynomial `P(T) = 1 + T^2 / 256` satisfies
`P(-(2n)^0) * P(-(2n)^4) > 0` and has no negative roots. -/
theorem remark_3_1_6_same_parity_counterexample :
    let s : Fin 3 → SignHyperfield := ![1, 0, 1]
    let P : Polynomial ℝ := grabinerPoly 2 s
    s (Fin.last 2) = 1 ∧ s 0 ≠ 0 ∧ s 0 * s 2 = 1 ∧ s 1 = 0 ∧
      0 < P.eval (-(2 * (2 : ℝ)) ^ (2 * 0)) * P.eval (-(2 * (2 : ℝ)) ^ (2 * 2)) ∧
      ∀ x : ℝ, 0 < P.eval x := by
  intro s P
  have heval : ∀ x : ℝ, P.eval x = 1 + x ^ 2 / 256 := by
    intro x
    change Polynomial.evalRingHom x (grabinerPoly 2 s) = 1 + x ^ 2 / 256
    rw [grabinerPoly_def, map_sum, Fin.sum_univ_three]
    dsimp [s]
    simp only [realOfSign_one, realOfSign_zero, Polynomial.eval_monomial, Polynomial.eval_C]
    ring
  refine ⟨rfl, by decide, rfl, rfl, ?_, fun x ↦ ?_⟩
  · rw [heval, heval]; norm_num
  · rw [heval]; positivity

end HyperPoly
end Papers.arxiv_2010_09492
