module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junru Ma, Jinquan Luo, "MDS Symbol-Pair
   Codes from Repeated-Root Cyclic Codes", arXiv:2012.05050 (v1),
   https://arxiv.org/abs/2012.05050. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05050.DistanceTwelveWeights

/-!
# Length-`3p` MDS Symbol-Pair Codes of Minimum Symbol-Pair Distance `12` (Theorem 2)

This module completes the formalization of Section 3, Theorem 2 of
Junru Ma and Jinquan Luo, *MDS Symbol-Pair Codes from Repeated-Root Cyclic Codes*
(`arXiv:2012.05050v1`), building on `Papers.«arxiv-2012.05050».DistanceTwelveWeights` under
standard Lean axioms:

* Elimination of `(w_H(c), w_p(c)) = (9, 11)` via iterated Euler derivatives `(X d/dX)^m`,
  Vandermonde inversion on third roots of unity, and residue-class moment identities.
* Universal lower bound `12 ≤ symbolPairWeight c` for nonzero codewords `c ∈ codeMDS3p12 p ω`.
* Proof that `codeMDS3p12 p ω` has minimum symbol-pair distance `12` and is an MDS `(3p, 12)_p`
  symbol-pair code (`thmMDS3p12p`) for every odd prime `p` with `3 ∣ p - 1`.

## Main declarations

* `Papers.«arxiv-2012.05050».not_exists_mem_codeMDS3p12_hammingNorm_nine_symbolPairWeight_eleven`,
  `Papers.«arxiv-2012.05050».twelve_le_symbolPairWeight_of_mem_codeMDS3p12`,
  `Papers.«arxiv-2012.05050».symbolPairMinDist_codeMDS3p12`,
  `Papers.«arxiv-2012.05050».isMDSSymbolPairCode_codeMDS3p12`,
  `Papers.«arxiv-2012.05050».thmMDS3p12p`.

## Source correspondence

* Section 3, Theorem 2 (`main.tex`,
  lines 675–889): `not_exists_mem_codeMDS3p12_hammingNorm_nine_symbolPairWeight_eleven`,
  `twelve_le_symbolPairWeight_of_mem_codeMDS3p12`, `symbolPairMinDist_codeMDS3p12`,
  `isMDSSymbolPairCode_codeMDS3p12`, `thmMDS3p12p`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2012_05050

/-! ### Elimination of `(w_H(c), w_p(c)) = (9, 11)` via Euler derivatives and residue moments -/

section WeightNineElevenElimination

private noncomputable def eulerDeriv {R : Type*} [Semiring R] (P : R[X]) : R[X] :=
  X * P.derivative

@[simp] private lemma coeff_eulerDeriv {R : Type*} [CommSemiring R] (P : R[X]) (e : ℕ) :
    (eulerDeriv P).coeff e = (e : R) * P.coeff e := by
  rcases e with _ | e
  · simp [eulerDeriv]
  · rw [eulerDeriv, mul_comm X, coeff_mul_X, coeff_derivative]
    push_cast; ring

@[simp] private lemma coeff_iterate_eulerDeriv {R : Type*} [CommSemiring R] (m : ℕ) (P : R[X])
    (e : ℕ) : (eulerDeriv^[m] P).coeff e = (e : R) ^ m * P.coeff e := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', coeff_eulerDeriv, ih, pow_succ', mul_assoc]

private lemma X_sub_C_pow_dvd_eulerDeriv {F : Type*} [CommRing F] {α : F} {r : ℕ} {P : F[X]}
    (hdvd : (X - C α) ^ (r + 1) ∣ P) :
    (X - C α) ^ r ∣ eulerDeriv P := by
  obtain ⟨Q, rfl⟩ := hdvd
  rw [eulerDeriv, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
    sub_zero, mul_one, Nat.add_sub_cancel, pow_succ (X - C α) r]
  exact ⟨X * (C ((r + 1 : ℕ) : F) * Q + (X - C α) * Q.derivative), by ring⟩

private lemma X_sub_C_pow_sub_dvd_iterate_eulerDeriv {F : Type*} [CommRing F] {α : F} {k : ℕ}
    {P : F[X]} (hdvd : (X - C α) ^ k ∣ P) (m : ℕ) :
    (X - C α) ^ (k - m) ∣ eulerDeriv^[m] P := by
  induction m with
  | zero => simpa using hdvd
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    by_cases hlt : m < k
    · have hsub : k - m = (k - (m + 1)) + 1 := by omega
      rw [hsub] at ih
      exact X_sub_C_pow_dvd_eulerDeriv ih
    · have hzero : k - (m + 1) = 0 := by omega
      rw [hzero, pow_zero]
      exact one_dvd _

private lemma eval_iterate_eulerDeriv_eq_zero_of_X_sub_C_pow_dvd {F : Type*} [CommRing F]
    {α : F} {k m : ℕ} {P : F[X]} (hm : m < k) (hdvd : (X - C α) ^ k ∣ P) :
    (eulerDeriv^[m] P).eval α = 0 := by
  have hdvd_m := X_sub_C_pow_sub_dvd_iterate_eulerDeriv hdvd m
  have h1 : X - C α ∣ (X - C α) ^ (k - m) := by
    simpa only [pow_one] using pow_dvd_pow (X - C α) (by omega : 1 ≤ k - m)
  rw [← IsRoot.def, ← dvd_iff_isRoot]
  exact h1.trans hdvd_m

private def residueMoment {p : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (x : Fin (3 * p) → F) (m : ℕ) (j : Fin 3) : F :=
  ∑ i ∈ residueSupport x j, (i.1 : F) ^ m * x i

private lemma coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

private lemma iterate_eulerDeriv_codewordToPoly_eq_sum {p : ℕ} {F : Type*} [Field F]
    (x : Fin (3 * p) → F) (m : ℕ) :
    eulerDeriv^[m] (TauCeti.codewordToPoly x) =
      ∑ i : Fin (3 * p), C ((i.1 : F) ^ m * x i) * X ^ i.1 := by
  ext e
  rw [coeff_iterate_eulerDeriv, coeff_sum]
  by_cases he : e < 3 * p
  · rw [Finset.sum_eq_single ⟨e, he⟩]
    · rw [coeff_C_mul_X_pow]
      have hc := TauCeti.coeff_codewordToPoly x ⟨e, he⟩
      dsimp only at hc ⊢
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hc]
    · intro i _ hie
      rw [coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hie
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [TauCeti.coeff_codewordToPoly_of_ge x (Nat.not_lt.mp he), mul_zero,
      Finset.sum_eq_zero]
    intro i _
    rw [coeff_C_mul_X_pow]
    exact ite_eq_right_iff.mpr fun h ↦ by have := i.2; omega

private lemma eval_iterate_eulerDeriv_codewordToPoly_of_cubed_eq_one
    {p : ℕ} {F : Type*} [Field F] [DecidableEq F] (x : Fin (3 * p) → F) (m : ℕ)
    {α : F} (hα3 : α ^ 3 = 1) :
    (eulerDeriv^[m] (TauCeti.codewordToPoly x)).eval α =
      residueMoment x m 0 + residueMoment x m 1 * α + residueMoment x m 2 * α ^ 2 := by
  rw [iterate_eulerDeriv_codewordToPoly_eq_sum, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  have hsupp :
      (∑ i : Fin (3 * p), ((i.1 : F) ^ m * x i) * α ^ i.1) =
        ∑ i ∈ wordSupport x, ((i.1 : F) ^ m * x i) * α ^ i.1 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ ?_)
    rw [mem_wordSupport, not_not] at hi
    simp [hi]
  have hunion : wordSupport x = residueSupport x 0 ∪ residueSupport x 1 ∪ residueSupport x 2 := by
    ext i
    simp only [Finset.mem_union, mem_residueSupport, mem_wordSupport, Fin.val_zero,
      Fin.val_one, Fin.val_two]
    have : i.1 % 3 = 0 ∨ i.1 % 3 = 1 ∨ i.1 % 3 = 2 := by omega
    tauto
  have hdisj01 : Disjoint (residueSupport x 0) (residueSupport x 1) := by
    rw [Finset.disjoint_left]; intro i h0 h1; rw [mem_residueSupport] at h0 h1
    change _ ∧ i.1 % 3 = 0 at h0; change _ ∧ i.1 % 3 = 1 at h1; omega
  have hdisj01_2 : Disjoint (residueSupport x 0 ∪ residueSupport x 1) (residueSupport x 2) := by
    rw [Finset.disjoint_left]; intro i h01 h2
    rw [Finset.mem_union, mem_residueSupport, mem_residueSupport] at h01
    rw [mem_residueSupport] at h2
    change (_ ∧ i.1 % 3 = 0) ∨ (_ ∧ i.1 % 3 = 1) at h01; change _ ∧ i.1 % 3 = 2 at h2; omega
  rw [hsupp, hunion, Finset.sum_union hdisj01_2, Finset.sum_union hdisj01]
  have hpart : ∀ j : Fin 3,
      (∑ i ∈ residueSupport x j, ((i.1 : F) ^ m * x i) * α ^ i.1) =
        residueMoment x m j * α ^ j.1 := by
    intro j
    rw [residueMoment, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mem_residueSupport] at hi
    have hdiv : i.1 = 3 * (i.1 / 3) + j.1 := by
      have := Nat.div_add_mod i.1 3; omega
    have hpow : α ^ i.1 = α ^ j.1 := by
      rw [hdiv, pow_add, pow_mul, hα3, one_pow, one_mul]
    rw [hpow]
  rw [hpart 0, hpart 1, hpart 2]
  simp

private lemma vandermonde_three_eq_zero {p : ℕ} {F : Type*} [Field F] [CharP F p] (hp : 3 < p)
    {ω a b c : F} (hω1 : ω ≠ 1) (hω_cyc : ω ^ 2 + ω + 1 = 0)
    (h1 : a + b + c = 0) (h2 : a + b * ω + c * ω ^ 2 = 0) (h3 : a + b * ω ^ 2 + c * ω = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h3_ne : (3 : F) ≠ 0 := three_ne_zero_of_three_lt hp
  have hω_ne : ω ≠ 0 := fun h0 ↦ by
    have hω3 := omega_cubed_eq_one hω_cyc
    rw [h0, zero_pow (by decide : 3 ≠ 0)] at hω3
    exact zero_ne_one hω3
  have h3a : (3 : F) * a = 0 := by
    linear_combination h1 + h2 + h3 - (b + c) * hω_cyc
  have ha : a = 0 := (mul_eq_zero.mp h3a).resolve_left h3_ne
  have hc_mul : c * (ω * (ω - 1)) = 0 := by
    linear_combination h2 - ω * h1 + (ω - 1) * ha
  have hc : c = 0 :=
    (mul_eq_zero.mp hc_mul).resolve_right (mul_ne_zero hω_ne (sub_ne_zero.mpr hω1))
  have hb : b = 0 := by linear_combination h1 - ha - hc
  exact ⟨ha, hb, hc⟩

private lemma vandermonde_two_proportional {F : Type*} [Field F] {ω a b c : F}
    (hω1 : ω ≠ 1) (hω_cyc : ω ^ 2 + ω + 1 = 0)
    (h1 : a + b + c = 0) (h2 : a + b * ω + c * ω ^ 2 = 0) :
    b = ω * a ∧ c = ω ^ 2 * a := by
  have hω_ne : ω ≠ 0 := fun h0 ↦ by
    have hω3 := omega_cubed_eq_one hω_cyc
    rw [h0, zero_pow (by decide : 3 ≠ 0)] at hω3
    exact zero_ne_one hω3
  have hb_mul : (ω * (ω - 1)) * (b - ω * a) = 0 := by
    linear_combination ω ^ 2 * h1 - h2 - (ω - 1) * a * hω_cyc
  have hb : b = ω * a :=
    sub_eq_zero.mp ((mul_eq_zero.mp hb_mul).resolve_left (mul_ne_zero hω_ne (sub_ne_zero.mpr hω1)))
  have hc : c = ω ^ 2 * a := by
    linear_combination h1 - hb - a * hω_cyc
  exact ⟨hb, hc⟩

private lemma residueMoment_conditions_of_mem_codeMDS3p12
    {p : ℕ} {F : Type*} [Field F] [DecidableEq F] [CharP F p] (hp : 5 < p)
    {ω : F} (hω1 : ω ≠ 1) (hω_cyc : ω ^ 2 + ω + 1 = 0)
    {x : Fin (3 * p) → F} (hx : x ∈ codeMDS3p12 p ω) :
    (∀ j : Fin 3, residueMoment x 0 j = 0) ∧
      (∀ j : Fin 3, residueMoment x 1 j = 0) ∧
      (residueMoment x 2 1 = ω * residueMoment x 2 0 ∧
        residueMoment x 2 2 = ω ^ 2 * residueMoment x 2 0) ∧
      residueMoment x 3 0 + residueMoment x 3 1 + residueMoment x 3 2 = 0 ∧
      residueMoment x 4 0 + residueMoment x 4 1 + residueMoment x 4 2 = 0 := by
  have hx' : x ∈ TauCeti.cyclicCodeOfGenPoly (3 * p) (genPolyMDS3p12 ω) := by
    rwa [← codeMDS3p12_def]
  have hdvd : genPolyMDS3p12 ω ∣ TauCeti.codewordToPoly x :=
    TauCeti.mem_cyclicCodeOfGenPoly.mp hx'
  have hdvd1 : (X - 1) ^ 5 ∣ TauCeti.codewordToPoly x := by
    refine dvd_trans ?_ hdvd
    rw [genPolyMDS3p12_def, mul_assoc]; exact dvd_mul_right ((X - 1) ^ 5) _
  have hdvdω : (X - C ω) ^ 3 ∣ TauCeti.codewordToPoly x := by
    refine dvd_trans ?_ hdvd
    rw [genPolyMDS3p12_def]; exact ⟨(X - 1) ^ 5 * (X - C (ω ^ 2)) ^ 2, by ring⟩
  have hdvdω2 : (X - C (ω ^ 2)) ^ 2 ∣ TauCeti.codewordToPoly x := by
    refine dvd_trans ?_ hdvd
    rw [genPolyMDS3p12_def]; exact dvd_mul_left _ _
  have hω3 : ω ^ 3 = 1 := omega_cubed_eq_one hω_cyc
  have hω2_3 : (ω ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm 2 3, pow_mul, hω3, one_pow]
  have hω4 : (ω ^ 2) ^ 2 = ω := by
    calc
      (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω3, one_mul]
  have hev1 : ∀ m < 5, residueMoment x m 0 + residueMoment x m 1 + residueMoment x m 2 = 0 := by
    intro m hm
    have h0 : (eulerDeriv^[m] (TauCeti.codewordToPoly x)).eval 1 = 0 :=
      eval_iterate_eulerDeriv_eq_zero_of_X_sub_C_pow_dvd hm (by simpa only [C_1] using hdvd1)
    rw [eval_iterate_eulerDeriv_codewordToPoly_of_cubed_eq_one x m
      (by ring : (1 : F) ^ 3 = 1)] at h0
    simpa using h0
  have hevω : ∀ m < 3,
      residueMoment x m 0 + residueMoment x m 1 * ω + residueMoment x m 2 * ω ^ 2 = 0 := by
    intro m hm
    have h0 := eval_iterate_eulerDeriv_eq_zero_of_X_sub_C_pow_dvd hm hdvdω
    rwa [eval_iterate_eulerDeriv_codewordToPoly_of_cubed_eq_one x m hω3] at h0
  have hevω2 : ∀ m < 2,
      residueMoment x m 0 + residueMoment x m 1 * ω ^ 2 + residueMoment x m 2 * ω = 0 := by
    intro m hm
    have h0 := eval_iterate_eulerDeriv_eq_zero_of_X_sub_C_pow_dvd hm hdvdω2
    rw [eval_iterate_eulerDeriv_codewordToPoly_of_cubed_eq_one x m hω2_3, hω4] at h0
    exact h0
  have hm0 := vandermonde_three_eq_zero (by omega) hω1 hω_cyc
    (hev1 0 (by decide)) (hevω 0 (by decide)) (hevω2 0 (by decide))
  have hm1 := vandermonde_three_eq_zero (by omega) hω1 hω_cyc
    (hev1 1 (by decide)) (hevω 1 (by decide)) (hevω2 1 (by decide))
  have hm2 := vandermonde_two_proportional hω1 hω_cyc (hev1 2 (by decide)) (hevω 2 (by decide))
  refine ⟨fun j ↦ by fin_cases j <;> simp [hm0.1, hm0.2.1, hm0.2.2],
    fun j ↦ by fin_cases j <;> simp [hm1.1, hm1.2.1, hm1.2.2],
    hm2, hev1 3 (by decide), hev1 4 (by decide)⟩

private lemma cast_sub_ne_zero_of_lt {p : ℕ} {F : Type*} [Field F] [CharP F p] [hp : Fact p.Prime]
    (hp3 : 3 < p) {a b : ℕ} (hab : a < b) (hbp : b < 3 * p) (hmod : a % 3 = b % 3) :
    (b : F) - (a : F) ≠ 0 := by
  have hcast : (b : F) - (a : F) = ((b - a : ℕ) : F) := by
    rw [Nat.cast_sub hab.le]
  rw [hcast, ne_eq, CharP.cast_eq_zero_iff F p]
  have hdiv : b - a = 3 * ((b - a) / 3) := by omega
  rw [hdiv]
  intro hdvd
  rcases hp.1.dvd_mul.mp hdvd with h1 | h2
  · exact Nat.not_dvd_of_pos_of_lt (by decide) hp3 h1
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h2

private lemma sum_triple_fin {n : ℕ} {F : Type*} [AddCommMonoid F] {a₀ a₁ a₂ : Fin n}
    (h01 : a₀.1 < a₁.1) (h12 : a₁.1 < a₂.1) (f : Fin n → F) :
    ∑ i ∈ ({a₀, a₁, a₂} : Finset (Fin n)), f i = f a₀ + f a₁ + f a₂ := by
  have hne01 : a₀ ≠ a₁ := fun h ↦ by have := congrArg Fin.val h; omega
  have hne02 : a₀ ≠ a₂ := fun h ↦ by have := congrArg Fin.val h; omega
  have hne12 : a₁ ≠ a₂ := fun h ↦ by have := congrArg Fin.val h; omega
  rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
    Finset.sum_singleton, add_assoc]

private lemma card_fin_two {n : ℕ} {a₀ a₁ : Fin n} (h01 : a₀.1 < a₁.1) :
    ({a₀, a₁} : Finset (Fin n)).card = 2 := by
  have hne01 : a₀ ≠ a₁ := fun h ↦ by have := congrArg Fin.val h; omega
  rw [Finset.card_insert_of_notMem (by simp [hne01]), Finset.card_singleton]

private lemma card_fin_four {n : ℕ} {a₀ a₁ a₂ a₃ : Fin n}
    (h01 : a₀.1 < a₁.1) (h12 : a₁.1 < a₂.1) (h23 : a₂.1 < a₃.1) :
    ({a₀, a₁, a₂, a₃} : Finset (Fin n)).card = 4 := by
  have hne01 : a₀ ≠ a₁ := fun h ↦ by have := congrArg Fin.val h; omega
  have hne02 : a₀ ≠ a₂ := fun h ↦ by have := congrArg Fin.val h; omega
  have hne03 : a₀ ≠ a₃ := fun h ↦ by have := congrArg Fin.val h; omega
  have hne12 : a₁ ≠ a₂ := fun h ↦ by have := congrArg Fin.val h; omega
  have hne13 : a₁ ≠ a₃ := fun h ↦ by have := congrArg Fin.val h; omega
  have hne23 : a₂ ≠ a₃ := fun h ↦ by have := congrArg Fin.val h; omega
  rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
    Finset.card_insert_of_notMem (by simp [hne12, hne13]),
    Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]

private lemma residueMoment_triple_relations {p : ℕ} {F : Type*} [Field F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] (hp : 5 < p) {x : Fin (3 * p) → F} {j : Fin 3}
    {a₀ a₁ a₂ : Fin (3 * p)} (h01 : a₀.1 < a₁.1) (h12 : a₁.1 < a₂.1)
    (hsupp : residueSupport x j = {a₀, a₁, a₂})
    (hM0 : residueMoment x 0 j = 0) (hM1 : residueMoment x 1 j = 0) :
    residueMoment x 2 j ≠ 0 ∧
      residueMoment x 3 j = ((a₀.1 : F) + (a₁.1 : F) + (a₂.1 : F)) * residueMoment x 2 j ∧
      residueMoment x 4 j =
        ((a₀.1 : F) ^ 2 + (a₁.1 : F) ^ 2 + (a₂.1 : F) ^ 2 +
          (a₀.1 : F) * (a₁.1 : F) + (a₀.1 : F) * (a₂.1 : F) + (a₁.1 : F) * (a₂.1 : F)) *
          residueMoment x 2 j := by
  have heval : ∀ m, residueMoment x m j =
      (a₀.1 : F) ^ m * x a₀ + (a₁.1 : F) ^ m * x a₁ + (a₂.1 : F) ^ m * x a₂ := by
    intro m
    rw [residueMoment, hsupp, sum_triple_fin h01 h12]
  have h0 : x a₀ + x a₁ + x a₂ = 0 := by
    have := heval 0; simp only [pow_zero, one_mul] at this; rw [← this, hM0]
  have h1 : (a₀.1 : F) * x a₀ + (a₁.1 : F) * x a₁ + (a₂.1 : F) * x a₂ = 0 := by
    have := heval 1; simp only [pow_one] at this; rw [← this, hM1]
  have h2_fac : residueMoment x 2 j =
      ((a₂.1 : F) - (a₀.1 : F)) * ((a₂.1 : F) - (a₁.1 : F)) * x a₂ := by
    rw [heval 2]
    linear_combination -(a₀.1 : F) * (a₁.1 : F) * h0 + ((a₀.1 : F) + (a₁.1 : F)) * h1
  have ha₀_mem : a₀ ∈ residueSupport x j := by rw [hsupp]; simp
  have ha₁_mem : a₁ ∈ residueSupport x j := by rw [hsupp]; simp
  have ha₂_mem : a₂ ∈ residueSupport x j := by rw [hsupp]; simp
  rw [mem_residueSupport] at ha₀_mem ha₁_mem ha₂_mem
  have h2_ne : residueMoment x 2 j ≠ 0 := by
    rw [h2_fac]
    exact mul_ne_zero
      (mul_ne_zero
        (cast_sub_ne_zero_of_lt (by omega) (h01.trans h12) a₂.2 (ha₀_mem.2.trans ha₂_mem.2.symm))
        (cast_sub_ne_zero_of_lt (by omega) h12 a₂.2 (ha₁_mem.2.trans ha₂_mem.2.symm)))
      ha₂_mem.1
  have h3_eq : residueMoment x 3 j =
      ((a₀.1 : F) + (a₁.1 : F) + (a₂.1 : F)) * residueMoment x 2 j := by
    rw [heval 3, heval 2]
    linear_combination (a₀.1 : F) * (a₁.1 : F) * (a₂.1 : F) * h0 -
      ((a₀.1 : F) * (a₁.1 : F) + (a₀.1 : F) * (a₂.1 : F) + (a₁.1 : F) * (a₂.1 : F)) * h1
  have h4_eq : residueMoment x 4 j =
      ((a₀.1 : F) ^ 2 + (a₁.1 : F) ^ 2 + (a₂.1 : F) ^ 2 +
        (a₀.1 : F) * (a₁.1 : F) + (a₀.1 : F) * (a₂.1 : F) + (a₁.1 : F) * (a₂.1 : F)) *
        residueMoment x 2 j := by
    rw [heval 4, heval 2]
    linear_combination ((a₀.1 : F) + (a₁.1 : F) + (a₂.1 : F)) *
      (a₀.1 : F) * (a₁.1 : F) * (a₂.1 : F) * h0 -
      (((a₀.1 : F) + (a₁.1 : F) + (a₂.1 : F)) *
        ((a₀.1 : F) * (a₁.1 : F) + (a₀.1 : F) * (a₂.1 : F) + (a₁.1 : F) * (a₂.1 : F)) -
        (a₀.1 : F) * (a₁.1 : F) * (a₂.1 : F)) * h1
  exact ⟨h2_ne, h3_eq, h4_eq⟩

private lemma master_equations_of_residueSupport_triples
    {p : ℕ} {F : Type*} [Field F] [DecidableEq F] [CharP F p] [Fact p.Prime] (hp : 5 < p)
    {ω : F} (hω1 : ω ≠ 1) (hω_cyc : ω ^ 2 + ω + 1 = 0)
    {x : Fin (3 * p) → F} (hx : x ∈ codeMDS3p12 p ω)
    {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : Fin (3 * p)}
    (ha01 : a₀.1 < a₁.1) (ha12 : a₁.1 < a₂.1)
    (hb01 : b₀.1 < b₁.1) (hb12 : b₁.1 < b₂.1)
    (hc01 : c₀.1 < c₁.1) (hc12 : c₁.1 < c₂.1)
    (hsupp0 : residueSupport x 0 = {a₀, a₁, a₂})
    (hsupp1 : residueSupport x 1 = {b₀, b₁, b₂})
    (hsupp2 : residueSupport x 2 = {c₀, c₁, c₂}) :
    (((a₀.1 : F) + (a₁.1 : F) + (a₂.1 : F)) +
      ((b₀.1 : F) + (b₁.1 : F) + (b₂.1 : F)) * ω +
      ((c₀.1 : F) + (c₁.1 : F) + (c₂.1 : F)) * ω ^ 2 = 0) ∧
    (((a₀.1 : F) ^ 2 + (a₁.1 : F) ^ 2 + (a₂.1 : F) ^ 2 +
        (a₀.1 : F) * (a₁.1 : F) + (a₀.1 : F) * (a₂.1 : F) + (a₁.1 : F) * (a₂.1 : F)) +
      ((b₀.1 : F) ^ 2 + (b₁.1 : F) ^ 2 + (b₂.1 : F) ^ 2 +
        (b₀.1 : F) * (b₁.1 : F) + (b₀.1 : F) * (b₂.1 : F) + (b₁.1 : F) * (b₂.1 : F)) * ω +
      ((c₀.1 : F) ^ 2 + (c₁.1 : F) ^ 2 + (c₂.1 : F) ^ 2 +
        (c₀.1 : F) * (c₁.1 : F) + (c₀.1 : F) * (c₂.1 : F) + (c₁.1 : F) * (c₂.1 : F)) *
        ω ^ 2 = 0) := by
  obtain ⟨hM0, hM1, ⟨hM2_1, hM2_2⟩, hM3, hM4⟩ :=
    residueMoment_conditions_of_mem_codeMDS3p12 hp hω1 hω_cyc hx
  obtain ⟨hM20_ne, h30, h40⟩ :=
    residueMoment_triple_relations hp ha01 ha12 hsupp0 (hM0 0) (hM1 0)
  obtain ⟨_, h31, h41⟩ :=
    residueMoment_triple_relations hp hb01 hb12 hsupp1 (hM0 1) (hM1 1)
  obtain ⟨_, h32, h42⟩ :=
    residueMoment_triple_relations hp hc01 hc12 hsupp2 (hM0 2) (hM1 2)
  rw [h30, h31, h32, hM2_1, hM2_2] at hM3
  rw [h40, h41, h42, hM2_1, hM2_2] at hM4
  have hI_mul :
      (((a₀.1 : F) + (a₁.1 : F) + (a₂.1 : F)) +
        ((b₀.1 : F) + (b₁.1 : F) + (b₂.1 : F)) * ω +
        ((c₀.1 : F) + (c₁.1 : F) + (c₂.1 : F)) * ω ^ 2) * residueMoment x 2 0 = 0 := by
    linear_combination hM3
  have hII_mul :
      (((a₀.1 : F) ^ 2 + (a₁.1 : F) ^ 2 + (a₂.1 : F) ^ 2 +
          (a₀.1 : F) * (a₁.1 : F) + (a₀.1 : F) * (a₂.1 : F) + (a₁.1 : F) * (a₂.1 : F)) +
        ((b₀.1 : F) ^ 2 + (b₁.1 : F) ^ 2 + (b₂.1 : F) ^ 2 +
          (b₀.1 : F) * (b₁.1 : F) + (b₀.1 : F) * (b₂.1 : F) + (b₁.1 : F) * (b₂.1 : F)) * ω +
        ((c₀.1 : F) ^ 2 + (c₁.1 : F) ^ 2 + (c₂.1 : F) ^ 2 +
          (c₀.1 : F) * (c₁.1 : F) + (c₀.1 : F) * (c₂.1 : F) + (c₁.1 : F) * (c₂.1 : F)) *
          ω ^ 2) * residueMoment x 2 0 = 0 := by
    linear_combination hM4
  exact ⟨(mul_eq_zero.mp hI_mul).resolve_right hM20_ne,
    (mul_eq_zero.mp hII_mul).resolve_right hM20_ne⟩

private lemma mem_residueSupport_of_two_block {p k r l : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {x : Fin (3 * p) → F}
    (hsupp : wordSupport x =
      Finset.univ.filter fun i : Fin (3 * p) ↦ i.1 < k ∨ (l ≤ i.1 ∧ i.1 < l + r))
    (j : Fin 3) (i : Fin (3 * p)) :
    i ∈ residueSupport x j ↔ (i.1 < k ∨ (l ≤ i.1 ∧ i.1 < l + r)) ∧ i.1 % 3 = j.1 := by
  rw [mem_residueSupport, ← mem_wordSupport, hsupp, Finset.mem_filter]
  simp

private lemma residueSupport_eq_pair_of_two_block {p k r l : ℕ} {F : Type*} [Field F]
    [DecidableEq F] {x : Fin (3 * p) → F}
    (hsupp : wordSupport x =
      Finset.univ.filter fun i : Fin (3 * p) ↦ i.1 < k ∨ (l ≤ i.1 ∧ i.1 < l + r))
    (j : Fin 3) {a₀ a₁ : Fin (3 * p)}
    (hiff : ∀ n : ℕ, ((n < k ∨ (l ≤ n ∧ n < l + r)) ∧ n % 3 = j.1) ↔ n = a₀.1 ∨ n = a₁.1) :
    residueSupport x j = {a₀, a₁} := by
  ext i
  rw [mem_residueSupport_of_two_block hsupp, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff, Fin.ext_iff]
  exact hiff i.1

private lemma residueSupport_eq_triple_of_two_block {p k r l : ℕ} {F : Type*} [Field F]
    [DecidableEq F] {x : Fin (3 * p) → F}
    (hsupp : wordSupport x =
      Finset.univ.filter fun i : Fin (3 * p) ↦ i.1 < k ∨ (l ≤ i.1 ∧ i.1 < l + r))
    (j : Fin 3) {a₀ a₁ a₂ : Fin (3 * p)}
    (hiff : ∀ n : ℕ,
      ((n < k ∨ (l ≤ n ∧ n < l + r)) ∧ n % 3 = j.1) ↔ n = a₀.1 ∨ n = a₁.1 ∨ n = a₂.1) :
    residueSupport x j = {a₀, a₁, a₂} := by
  ext i
  rw [mem_residueSupport_of_two_block hsupp, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  exact hiff i.1

private lemma residueSupport_eq_quadruple_of_two_block {p k r l : ℕ} {F : Type*} [Field F]
    [DecidableEq F] {x : Fin (3 * p) → F}
    (hsupp : wordSupport x =
      Finset.univ.filter fun i : Fin (3 * p) ↦ i.1 < k ∨ (l ≤ i.1 ∧ i.1 < l + r))
    (j : Fin 3) {a₀ a₁ a₂ a₃ : Fin (3 * p)}
    (hiff : ∀ n : ℕ,
      ((n < k ∨ (l ≤ n ∧ n < l + r)) ∧ n % 3 = j.1) ↔
        n = a₀.1 ∨ n = a₁.1 ∨ n = a₂.1 ∨ n = a₃.1) :
    residueSupport x j = {a₀, a₁, a₂, a₃} := by
  ext i
  rw [mem_residueSupport_of_two_block hsupp, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  exact hiff i.1

private lemma master_equations_of_two_block
    {p k r l : ℕ} {F : Type*} [Field F] [DecidableEq F] [CharP F p] [Fact p.Prime] (hp : 5 < p)
    {ω : F} (hω1 : ω ≠ 1) (hω_cyc : ω ^ 2 + ω + 1 = 0)
    {x : Fin (3 * p) → F} (hx : x ∈ codeMDS3p12 p ω)
    (hsupp : wordSupport x =
      Finset.univ.filter fun i : Fin (3 * p) ↦ i.1 < k ∨ (l ≤ i.1 ∧ i.1 < l + r))
    (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℕ)
    (ha : a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < 3 * p)
    (hb : b₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < 3 * p)
    (hc : c₀ < c₁ ∧ c₁ < c₂ ∧ c₂ < 3 * p)
    (h0 : ∀ n : ℕ, ((n < k ∨ (l ≤ n ∧ n < l + r)) ∧ n % 3 = 0) ↔ n = a₀ ∨ n = a₁ ∨ n = a₂)
    (h1 : ∀ n : ℕ, ((n < k ∨ (l ≤ n ∧ n < l + r)) ∧ n % 3 = 1) ↔ n = b₀ ∨ n = b₁ ∨ n = b₂)
    (h2 : ∀ n : ℕ, ((n < k ∨ (l ≤ n ∧ n < l + r)) ∧ n % 3 = 2) ↔ n = c₀ ∨ n = c₁ ∨ n = c₂) :
    (((a₀ : F) + (a₁ : F) + (a₂ : F)) +
      ((b₀ : F) + (b₁ : F) + (b₂ : F)) * ω +
      ((c₀ : F) + (c₁ : F) + (c₂ : F)) * ω ^ 2 = 0) ∧
    (((a₀ : F) ^ 2 + (a₁ : F) ^ 2 + (a₂ : F) ^ 2 +
        (a₀ : F) * (a₁ : F) + (a₀ : F) * (a₂ : F) + (a₁ : F) * (a₂ : F)) +
      ((b₀ : F) ^ 2 + (b₁ : F) ^ 2 + (b₂ : F) ^ 2 +
        (b₀ : F) * (b₁ : F) + (b₀ : F) * (b₂ : F) + (b₁ : F) * (b₂ : F)) * ω +
      ((c₀ : F) ^ 2 + (c₁ : F) ^ 2 + (c₂ : F) ^ 2 +
        (c₀ : F) * (c₁ : F) + (c₀ : F) * (c₂ : F) + (c₁ : F) * (c₂ : F)) *
        ω ^ 2 = 0) := by
  have hs0 : residueSupport x 0 =
      {⟨a₀, by omega⟩, ⟨a₁, by omega⟩, ⟨a₂, ha.2.2⟩} :=
    residueSupport_eq_triple_of_two_block hsupp 0 h0
  have hs1 : residueSupport x 1 =
      {⟨b₀, by omega⟩, ⟨b₁, by omega⟩, ⟨b₂, hb.2.2⟩} :=
    residueSupport_eq_triple_of_two_block hsupp 1 h1
  have hs2 : residueSupport x 2 =
      {⟨c₀, by omega⟩, ⟨c₁, by omega⟩, ⟨c₂, hc.2.2⟩} :=
    residueSupport_eq_triple_of_two_block hsupp 2 h2
  exact master_equations_of_residueSupport_triples hp hω1 hω_cyc hx
    ha.1 ha.2.1 hb.1 hb.2.1 hc.1 hc.2.1 hs0 hs1 hs2

private lemma not_two_block_eight_one {p : ℕ} {F : Type*} [Field F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] (hp : 5 < p) {ω : F} (hω1 : ω ≠ 1) (hω_cyc : ω ^ 2 + ω + 1 = 0)
    {x : Fin (3 * p) → F} (hx : x ∈ codeMDS3p12 p ω)
    {l : ℕ} (hkl : 9 ≤ l) (hlr : l + 1 ≤ 3 * p - 1)
    (hcard : ∀ j : Fin 3, (residueSupport x j).card = 3)
    (hsupp : wordSupport x =
      Finset.univ.filter fun i : Fin (3 * p) ↦ i.1 < 8 ∨ (l ≤ i.1 ∧ i.1 < l + 1)) :
    False := by
  by_cases hl2 : l % 3 = 2
  · obtain ⟨hI, hII⟩ := master_equations_of_two_block hp hω1 hω_cyc hx hsupp
      0 3 6 1 4 7 2 5 l (by omega) (by omega) (by omega)
      (fun n ↦ by omega) (fun n ↦ by omega) (fun n ↦ by omega)
    push_cast at hI hII
    set L : F := (l : F)
    have hL : L = 3 * ω + 5 := by
      linear_combination ω * hI - ((L + 7) * (ω - 1) + 12) * hω_cyc
    rw [hL] at hII
    have h15 : (15 : F) = 0 := by
      linear_combination -ω * hII + (9 * ω ^ 3 + 42 * ω ^ 2 + 48 * ω + 15) * hω_cyc
    have h15_ne : (15 : F) ≠ 0 := by
      rw [show (15 : F) = (3 : F) * ((5 : ℕ) : F) by norm_num]
      exact mul_ne_zero (three_ne_zero_of_three_lt (by omega))
        ((CharP.cast_eq_zero_iff F p 5).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp))
    exact h15_ne h15
  · have h2 : residueSupport x 2 = {⟨2, by omega⟩, ⟨5, by omega⟩} :=
      residueSupport_eq_pair_of_two_block hsupp 2 fun n ↦ by
        change _ ∧ n % 3 = 2 ↔ _; dsimp; omega
    have hc2 := hcard 2
    rw [h2, card_fin_two (by dsimp; omega)] at hc2
    omega

private lemma not_two_block_seven_two {p : ℕ} {F : Type*} [Field F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] (hp : 5 < p) {ω : F} (hω1 : ω ≠ 1) (hω_cyc : ω ^ 2 + ω + 1 = 0)
    {x : Fin (3 * p) → F} (hx : x ∈ codeMDS3p12 p ω)
    {l : ℕ} (hkl : 8 ≤ l) (hlr : l + 2 ≤ 3 * p - 1)
    (hcard : ∀ j : Fin 3, (residueSupport x j).card = 3)
    (hsupp : wordSupport x =
      Finset.univ.filter fun i : Fin (3 * p) ↦ i.1 < 7 ∨ (l ≤ i.1 ∧ i.1 < l + 2)) :
    False := by
  have hmod : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
  rcases hmod with hl0 | hl1 | hl2
  · have h0 : residueSupport x 0 =
        {⟨0, by omega⟩, ⟨3, by omega⟩, ⟨6, by omega⟩, ⟨l, by omega⟩} :=
      residueSupport_eq_quadruple_of_two_block hsupp 0 fun n ↦ by
        change _ ∧ n % 3 = 0 ↔ _; dsimp; omega
    have hc0 := hcard 0
    rw [h0, card_fin_four (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)] at hc0
    omega
  · obtain ⟨hI, hII⟩ := master_equations_of_two_block hp hω1 hω_cyc hx hsupp
      0 3 6 1 4 l 2 5 (l + 1) (by omega) (by omega) (by omega)
      (fun n ↦ by omega) (fun n ↦ by omega) (fun n ↦ by omega)
    push_cast at hI hII
    set L : F := (l : F)
    have hL : L = 3 * ω ^ 2 + 4 := by
      linear_combination -hI + (L + 5) * hω_cyc
    rw [hL] at hII
    have h3 : (3 : F) = 0 := by
      linear_combination hII - (9 * ω ^ 4 + 42 * ω ^ 2 - 3 * ω + 60) * hω_cyc
    exact three_ne_zero_of_three_lt (by omega) h3
  · have h0 : residueSupport x 0 =
        {⟨0, by omega⟩, ⟨3, by omega⟩, ⟨6, by omega⟩, ⟨l + 1, by omega⟩} :=
      residueSupport_eq_quadruple_of_two_block hsupp 0 fun n ↦ by
        change _ ∧ n % 3 = 0 ↔ _; dsimp; omega
    have hc0 := hcard 0
    rw [h0, card_fin_four (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)] at hc0
    omega

private lemma not_two_block_six_three {p : ℕ} {F : Type*} [Field F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] (hp : 5 < p) {ω : F} (hω1 : ω ≠ 1) (hω_cyc : ω ^ 2 + ω + 1 = 0)
    {x : Fin (3 * p) → F} (hx : x ∈ codeMDS3p12 p ω)
    {l : ℕ} (hkl : 7 ≤ l) (hlr : l + 3 ≤ 3 * p - 1)
    (hsupp : wordSupport x =
      Finset.univ.filter fun i : Fin (3 * p) ↦ i.1 < 6 ∨ (l ≤ i.1 ∧ i.1 < l + 3)) :
    False := by
  have hmod : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
  rcases hmod with hl0 | hl1 | hl2
  · obtain ⟨hI, _⟩ := master_equations_of_two_block hp hω1 hω_cyc hx hsupp
      0 3 l 1 4 (l + 1) 2 5 (l + 2) (by omega) (by omega) (by omega)
      (fun n ↦ by omega) (fun n ↦ by omega) (fun n ↦ by omega)
    push_cast at hI
    set L : F := (l : F)
    have h9 : (9 : F) = 0 := by
      linear_combination (ω - 1) * hI - ((ω - 1) * (L + 6) + 3 * ω - 6) * hω_cyc
    have h9_ne : (9 : F) ≠ 0 := by
      rw [show (9 : F) = (3 : F) * (3 : F) by norm_num]
      exact mul_ne_zero (three_ne_zero_of_three_lt (by omega))
        (three_ne_zero_of_three_lt (by omega))
    exact h9_ne h9
  · obtain ⟨hI, _⟩ := master_equations_of_two_block hp hω1 hω_cyc hx hsupp
      0 3 (l + 2) 1 4 l 2 5 (l + 1) (by omega) (by omega) (by omega)
      (fun n ↦ by omega) (fun n ↦ by omega) (fun n ↦ by omega)
    push_cast at hI
    set L : F := (l : F)
    have h3 : (3 : F) = 0 := by
      linear_combination ω * hI - (ω * (L + 5) + 3 * (ω - 1)) * hω_cyc
    exact three_ne_zero_of_three_lt (by omega) h3
  · obtain ⟨hI, _⟩ := master_equations_of_two_block hp hω1 hω_cyc hx hsupp
      0 3 (l + 1) 1 4 (l + 2) 2 5 l (by omega) (by omega) (by omega)
      (fun n ↦ by omega) (fun n ↦ by omega) (fun n ↦ by omega)
    push_cast at hI
    set L : F := (l : F)
    have h3 : (3 : F) = 0 := by
      linear_combination -hI + (L + 7) * hω_cyc
    exact three_ne_zero_of_three_lt (by omega) h3

private lemma not_two_block_five_four {p : ℕ} {F : Type*} [Field F] [DecidableEq F]
    [CharP F p] [Fact p.Prime] (hp : 5 < p) {ω : F} (hω1 : ω ≠ 1) (hω_cyc : ω ^ 2 + ω + 1 = 0)
    {x : Fin (3 * p) → F} (hx : x ∈ codeMDS3p12 p ω)
    {l : ℕ} (hkl : 6 ≤ l) (hlr : l + 4 ≤ 3 * p - 1)
    (hcard : ∀ j : Fin 3, (residueSupport x j).card = 3)
    (hsupp : wordSupport x =
      Finset.univ.filter fun i : Fin (3 * p) ↦ i.1 < 5 ∨ (l ≤ i.1 ∧ i.1 < l + 4)) :
    False := by
  have hmod : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
  rcases hmod with hl0 | hl1 | hl2
  · have h0 : residueSupport x 0 =
        {⟨0, by omega⟩, ⟨3, by omega⟩, ⟨l, by omega⟩, ⟨l + 3, by omega⟩} :=
      residueSupport_eq_quadruple_of_two_block hsupp 0 fun n ↦ by
        change _ ∧ n % 3 = 0 ↔ _; dsimp; omega
    have hc0 := hcard 0
    rw [h0, card_fin_four (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)] at hc0
    omega
  · have h1 : residueSupport x 1 =
        {⟨1, by omega⟩, ⟨4, by omega⟩, ⟨l, by omega⟩, ⟨l + 3, by omega⟩} :=
      residueSupport_eq_quadruple_of_two_block hsupp 1 fun n ↦ by
        change _ ∧ n % 3 = 1 ↔ _; dsimp; omega
    have hc1 := hcard 1
    rw [h1, card_fin_four (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)] at hc1
    omega
  · obtain ⟨hI, hII⟩ := master_equations_of_two_block hp hω1 hω_cyc hx hsupp
      0 3 (l + 1) 1 4 (l + 2) 2 l (l + 3) (by omega) (by omega) (by omega)
      (fun n ↦ by omega) (fun n ↦ by omega) (fun n ↦ by omega)
    push_cast at hI hII
    set L : F := (l : F)
    have hL : L = 3 * ω + 2 := by
      linear_combination ω * hI - (ω * (L + 4) + (L + 1) * (ω - 1) + 3) * hω_cyc
    rw [hL] at hII
    have h6 : (6 : F) = 0 := by
      linear_combination -ω * hII + (ω * (27 * ω ^ 2 + 57 * ω + 21) + 6) * hω_cyc
    have h6_ne : (6 : F) ≠ 0 := by
      rw [show (6 : F) = ((2 : ℕ) : F) * (3 : F) by norm_num]
      exact mul_ne_zero
        ((CharP.cast_eq_zero_iff F p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
        (three_ne_zero_of_three_lt (by omega))
    exact h6_ne h6

/-- No codeword `c ∈ codeMDS3p12 p ω` has `hammingNorm c = 9` and `symbolPairWeight c = 11`. -/
theorem not_exists_mem_codeMDS3p12_hammingNorm_nine_symbolPairWeight_eleven
    {p : ℕ} {F : Type*} [Field F] [DecidableEq F] [CharP F p] [Fact p.Prime] (hp : 5 < p)
    {ω : F} (hω1 : ω ≠ 1) (hω_cyc : ω ^ 2 + ω + 1 = 0) :
    ¬ ∃ c ∈ codeMDS3p12 p ω, hammingNorm c = 9 ∧ symbolPairWeight c = 11 := by
  rintro ⟨c, hc, hnorm, hwt⟩
  have hcyc := isCyclicCode_codeMDS3p12 hp.le hω_cyc
  obtain ⟨x', k, r, l, hx'C, hr1, hrk, hkr, hkl, hlr, -, hx'_norm, hx'_wt, hx'_supp⟩ :=
    exists_two_block_cyclicShift_of_symbolPairWeight_eq_add_two hcyc hc
      (by omega) (by omega) (by omega)
  rw [hnorm] at hkr hx'_norm
  rw [hwt] at hx'_wt
  have hx'0 : x' ≠ 0 := by
    intro h0; rw [h0, hammingNorm_zero] at hx'_norm; omega
  have hcard : ∀ j : Fin 3, (residueSupport x' j).card = 3 := by
    have hsum := hammingNorm_eq_sum_card_residueSupport x'
    have h3_0 := card_residueSupport_eq_zero_or_ge_three_of_mem_codeMDS3p12 hp hω_cyc hx'C 0
    have h3_1 := card_residueSupport_eq_zero_or_ge_three_of_mem_codeMDS3p12 hp hω_cyc hx'C 1
    have h3_2 := card_residueSupport_eq_zero_or_ge_three_of_mem_codeMDS3p12 hp hω_cyc hx'C 2
    have hno_empty : ∀ r₀ : Fin 3, (residueSupport x' r₀).card ≠ 0 := by
      intro r₀ hr₀
      have hge12 := twelve_le_symbolPairWeight_of_residueSupport_eq_empty hp hω1 hω_cyc hx'C hx'0
        hx'_norm.le (Finset.card_eq_zero.mp hr₀)
      omega
    have h0_ne := hno_empty 0; have h1_ne := hno_empty 1; have h2_ne := hno_empty 2
    have hc0 : (residueSupport x' 0).card = 3 := by omega
    have hc1 : (residueSupport x' 1).card = 3 := by omega
    have hc2 : (residueSupport x' 2).card = 3 := by omega
    intro j; fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
  have hcases : (k = 8 ∧ r = 1) ∨ (k = 7 ∧ r = 2) ∨ (k = 6 ∧ r = 3) ∨ (k = 5 ∧ r = 4) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_two_block_eight_one hp hω1 hω_cyc hx'C hkl hlr hcard hx'_supp
  · exact not_two_block_seven_two hp hω1 hω_cyc hx'C hkl hlr hcard hx'_supp
  · exact not_two_block_six_three hp hω1 hω_cyc hx'C hkl hlr hx'_supp
  · exact not_two_block_five_four hp hω1 hω_cyc hx'C hkl hlr hcard hx'_supp

end WeightNineElevenElimination

/-! ### Main Theorem 2 -/

section MainTheorem2

/-- Every nonzero codeword `c ∈ codeMDS3p12 p ω` has symbol-pair weight at least `12`. -/
theorem twelve_le_symbolPairWeight_of_mem_codeMDS3p12
    {p : ℕ} {F : Type*} [Field F] [DecidableEq F] [CharP F p] [Fact p.Prime] (hp : 5 < p)
    {ω : F} (hω1 : ω ≠ 1) (hω_cyc : ω ^ 2 + ω + 1 = 0)
    {c : Fin (3 * p) → F} (hc : c ∈ codeMDS3p12 p ω) (hc0 : c ≠ 0) :
    12 ≤ symbolPairWeight c := by
  by_cases hle8 : hammingNorm c ≤ 8
  · exact twelve_le_symbolPairWeight_of_mem_codeMDS3p12_of_hammingNorm_le_eight
      hp hω1 hω_cyc hc hc0 hle8
  · by_cases hlt_n : hammingNorm c < 3 * p
    · have hpos : 0 < hammingNorm c := hammingNorm_pos_iff.mpr hc0
      have hge1 : hammingNorm c + 1 ≤ symbolPairWeight c :=
        hammingNorm_add_one_le_symbolPairWeight hpos hlt_n
      by_cases hle10 : hammingNorm c ≤ 10
      · have hne_add_one : symbolPairWeight c ≠ hammingNorm c + 1 := fun hwt1 ↦
          not_exists_mem_codeMDS3p12_symbolPairWeight_eq_add_one hp hω_cyc
            ⟨c, hc, hpos, hle10, hwt1⟩
        by_cases h9 : hammingNorm c = 9
        · have hne11 : symbolPairWeight c ≠ 11 := fun hwt11 ↦
            not_exists_mem_codeMDS3p12_hammingNorm_nine_symbolPairWeight_eleven hp hω1 hω_cyc
              ⟨c, hc, h9, hwt11⟩
          omega
        · omega
      · omega
    · have hnorm_le : hammingNorm c ≤ 3 * p := by
        simpa only [Fintype.card_fin] using hammingNorm_le_card_fintype (x := c)
      rw [symbolPairWeight_eq_self_of_hammingNorm_eq (by omega)]
      omega

/-- The minimum symbol-pair distance of `codeMDS3p12 p ω` is `12`. -/
theorem symbolPairMinDist_codeMDS3p12
    {p : ℕ} {F : Type*} [Field F] [DecidableEq F] [CharP F p] [Fact p.Prime] (hp : 5 < p)
    {ω : F} (hω1 : ω ≠ 1) (hω_cyc : ω ^ 2 + ω + 1 = 0) :
    symbolPairMinDist (codeMDS3p12 p ω : Set (Fin (3 * p) → F)) = 12 := by
  obtain ⟨c₀, hc₀_mem, hc₀_ne, _, hc₀_wt⟩ := exists_witness_codeMDS3p12 hp hω_cyc
  have hC_ne_bot : codeMDS3p12 p ω ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at hc₀_mem; exact hc₀_ne hc₀_mem
  refine le_antisymm ?_ ?_
  · exact hc₀_wt ▸ symbolPairMinDist_le_symbolPairWeight hc₀_mem hc₀_ne
  · rw [le_symbolPairMinDist_iff_symbolPairWeight hC_ne_bot]
    exact fun c hc hc0 ↦ twelve_le_symbolPairWeight_of_mem_codeMDS3p12 hp hω1 hω_cyc hc hc0

/-- Over a finite field `F` of characteristic `p > 5` with a primitive third root of unity `ω`,
`codeMDS3p12 p ω` is an MDS `(3p, 12)` symbol-pair code. -/
theorem isMDSSymbolPairCode_codeMDS3p12
    {p : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    (hp : 5 < p) {ω : F} (hω1 : ω ≠ 1) (hω_cyc : ω ^ 2 + ω + 1 = 0) :
    IsMDSSymbolPairCode (codeMDS3p12 p ω : Set (Fin (3 * p) → F)) := by
  rw [isMDSSymbolPairCode_linear_iff, symbolPairMinDist_codeMDS3p12 hp hω1 hω_cyc,
    finrank_codeMDS3p12 hp.le hω_cyc]
  refine ⟨by decide, by omega, by omega⟩

/-- **Theorem 2**: for every odd prime `p` with `3 ∣ p - 1`, there exists
a repeated-root cyclic `[3p, 3p - 10, 6]_p` code over `ZMod p` of minimum symbol-pair distance `12`
which is an MDS `(3p, 12)_p` symbol-pair code. -/
theorem thmMDS3p12p {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2) (hdvd : 3 ∣ p - 1) :
    ∃ C : TauCeti.LinearCode (ZMod p) (Fin (3 * p)),
      TauCeti.IsCyclicCode C ∧
        IsRepeatedRootConstacyclicCode p 1 C ∧
        Module.finrank (ZMod p) C = 3 * p - 10 ∧
        (C : Set (Fin (3 * p) → ZMod p)).hammingMinDist = 6 ∧
        symbolPairMinDist (C : Set (Fin (3 * p) → ZMod p)) = 12 ∧
        IsMDSSymbolPairCode (C : Set (Fin (3 * p) → ZMod p)) := by
  have hp7 : 7 ≤ p := seven_le_of_prime_of_odd_of_three_dvd_sub_one hp.out hodd hdvd
  obtain ⟨ω, hω1, hω_cyc⟩ := exists_primThirdRoot_zmod hodd hdvd
  refine ⟨codeMDS3p12 p ω,
    isCyclicCode_codeMDS3p12 (by omega) hω_cyc,
    isRepeatedRootConstacyclicCode_codeMDS3p12 (by omega) hω_cyc,
    finrank_codeMDS3p12 (by omega) hω_cyc,
    hammingMinDist_codeMDS3p12 (by omega) hω_cyc,
    symbolPairMinDist_codeMDS3p12 (by omega) hω1 hω_cyc,
    isMDSSymbolPairCode_codeMDS3p12 (by omega) hω1 hω_cyc⟩

end MainTheorem2

end Papers.arxiv_2012_05050
