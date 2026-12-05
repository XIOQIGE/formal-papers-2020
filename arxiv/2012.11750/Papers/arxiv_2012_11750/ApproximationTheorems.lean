module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Juan Luis Varona, "A Couple of Transcendental Prime-Representing Constants", arXiv:2012.11750v2,
https://arxiv.org/abs/2012.11750 (Amer. Math. Monthly 128 (2021), no. 10, 922–928;
DOI: 10.1080/00029890.2021.1977885). Original paper copyright (c) 2020 Juan Luis Varona, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.NumberTheory.DiophantineApproximation.Roth

/-!
# Diophantine Approximation Theorems (Liouville and Roth)

This module formalizes the transcendence equivalence between `ℚ` and `ℤ`, the irreducible
integer-polynomial characterization of algebraic degree and transcendence from Section 1, the
irrationality of algebraic numbers of degree at least `2`, and the finiteness forms of Liouville's
theorem (1844) and Roth's theorem (1955) used in Section 3 of Varona's paper *A Couple of
Transcendental Prime-Representing Constants* (`arXiv:2012.11750v2`).

## Main declarations

- `Papers.arxiv_2012_11750.transcendental_rat_iff_int`: a real number is transcendental over `ℚ`
  if and only if it is transcendental over `ℤ`.
- `Papers.arxiv_2012_11750.isAlgebraic_natDegree_eq_iff_exists_irreducible_int`: a real number is
  algebraic of degree `n ≥ 1` if and only if it is a root of a nonzero irreducible polynomial in
  `ℤ[X]` of degree `n`.
- `Papers.arxiv_2012_11750.transcendental_int_iff_forall_irreducible_int_ne_zero`: a real number is
  transcendental if and only if it is not a root of any nonzero irreducible polynomial in `ℤ[X]` of
  degree `n ≥ 1`.
- `Papers.arxiv_2012_11750.irrational_of_isAlgebraic_two_le_natDegree`: every real algebraic number
  over `ℚ` whose minimal polynomial has degree at least `2` is irrational.
- `Papers.arxiv_2012_11750.liouville_theorem_pairs`: Liouville's theorem for all integer-natural
  fractions `(p, q)` with `q > 0`.
- `Papers.arxiv_2012_11750.liouville_theorem_rat`: Liouville's theorem stated over reduced rational
  numbers `r : ℚ`.
- `Papers.arxiv_2012_11750.roth_theorem_pairs`: Roth's theorem for all integer-natural fractions
  `(p, q)` with `q > 0`.
- `Papers.arxiv_2012_11750.roth_theorem_rat`: Roth's theorem stated over reduced rational numbers
  `r : ℚ`.

## Source correspondence

Corresponds to Section 1 (Introduction, algebraic degree, transcendence over `ℤ` vs `ℚ`) and
Section 3 (Proofs of the theorems, Liouville's and Roth's theorem environments) of `main.tex`
(`arXiv:2012.11750v2`):

- Section 1 (degree and transcendence over `ℤ` vs `ℚ`):
  `Papers.arxiv_2012_11750.transcendental_rat_iff_int`,
  `Papers.arxiv_2012_11750.isAlgebraic_natDegree_eq_iff_exists_irreducible_int`,
  `Papers.arxiv_2012_11750.transcendental_int_iff_forall_irreducible_int_ne_zero`,
  `Papers.arxiv_2012_11750.irrational_of_isAlgebraic_two_le_natDegree`.
- Section 3 (`liouville` environment): `Papers.arxiv_2012_11750.liouville_theorem_pairs`,
  `Papers.arxiv_2012_11750.liouville_theorem_rat`.
- Section 3 (`roth` environment): `Papers.arxiv_2012_11750.roth_theorem_pairs`,
  `Papers.arxiv_2012_11750.roth_theorem_rat`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2012_11750

/-- A real number is transcendental over `ℚ` if and only if it is transcendental over `ℤ`. -/
theorem transcendental_rat_iff_int (x : ℝ) : Transcendental ℚ x ↔ Transcendental ℤ x := by
  simpa only [Transcendental] using (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).not.symm

/-- A real number `ξ` is algebraic over `ℚ` with minimal polynomial of degree `n` (`n ≥ 1`) if
and only if `ξ` is a root of a nonzero irreducible polynomial in `ℤ[X]` of degree `n`. -/
theorem isAlgebraic_natDegree_eq_iff_exists_irreducible_int {ξ : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (IsAlgebraic ℚ ξ ∧ (minpoly ℚ ξ).natDegree = n) ↔
      ∃ P : Polynomial ℤ, P ≠ 0 ∧ Irreducible P ∧ P.natDegree = n ∧ Polynomial.aeval ξ P = 0 := by
  constructor
  · rintro ⟨hξ, hdeg⟩
    refine ⟨TauCeti.primitiveMinpoly ξ, TauCeti.primitiveMinpoly_ne_zero ξ,
      TauCeti.irreducible_primitiveMinpoly hξ, ?_, TauCeti.aeval_primitiveMinpoly hξ⟩
    rw [TauCeti.natDegree_primitiveMinpoly, hdeg]
  · rintro ⟨P, -, hP_irr, hP_deg, hP_root⟩
    have hP_deg_nz : P.natDegree ≠ 0 := by omega
    have hprim : P.IsPrimitive := hP_irr.isPrimitive hP_deg_nz
    have hP_rat_irr : Irreducible (P.map (Int.castRingHom ℚ)) :=
      (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hP_irr
    have haeval : Polynomial.aeval ξ (P.map (Int.castRingHom ℚ)) = 0 := by
      rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, hP_root]
    have hξ : IsAlgebraic ℚ ξ := ⟨P.map (Int.castRingHom ℚ), hP_rat_irr.ne_zero, haeval⟩
    have hdvd : minpoly ℚ ξ ∣ P.map (Int.castRingHom ℚ) := minpoly.dvd ℚ ξ haeval
    obtain ⟨u, hu⟩ := (minpoly.irreducible hξ.isIntegral).associated_of_dvd hP_rat_irr hdvd
    obtain ⟨c, hc0, huc⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hdeg_eq : (minpoly ℚ ξ).natDegree = (P.map (Int.castRingHom ℚ)).natDegree := by
      rw [← hu, ← huc, Polynomial.natDegree_mul_C hc0.ne_zero]
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)),
      hP_deg] at hdeg_eq
    exact ⟨hξ, hdeg_eq⟩

/-- A real number `ξ` is transcendental over `ℤ` (equivalently over `ℚ`) if and only if it is not
a root of any nonzero irreducible polynomial in `ℤ[X]` of degree `n ≥ 1`. -/
theorem transcendental_int_iff_forall_irreducible_int_ne_zero (ξ : ℝ) :
    Transcendental ℤ ξ ↔
      ∀ (n : ℕ), 1 ≤ n →
        ∀ P : Polynomial ℤ, P ≠ 0 → Irreducible P → P.natDegree = n → Polynomial.aeval ξ P ≠ 0 := by
  rw [← transcendental_rat_iff_int, Transcendental]
  constructor
  · intro hnot n hn P hP0 hP_irr hP_deg hP_root
    exact hnot ((isAlgebraic_natDegree_eq_iff_exists_irreducible_int hn).mpr
      ⟨P, hP0, hP_irr, hP_deg, hP_root⟩).1
  · intro hfor hξ
    have hpos : 1 ≤ (minpoly ℚ ξ).natDegree := minpoly.natDegree_pos hξ.isIntegral
    obtain ⟨P, hP0, hP_irr, hP_deg, hP_root⟩ :=
      (isAlgebraic_natDegree_eq_iff_exists_irreducible_int hpos).mp ⟨hξ, rfl⟩
    exact hfor (minpoly ℚ ξ).natDegree hpos P hP0 hP_irr hP_deg hP_root

/-- Every real algebraic number over `ℚ` whose minimal polynomial has degree at least `2` is
irrational. -/
theorem irrational_of_isAlgebraic_two_le_natDegree {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ)
    (hdeg : 2 ≤ (minpoly ℚ ξ).natDegree) : Irrational ξ := by
  rintro ⟨r, rfl⟩
  have h1 : (minpoly ℚ (r : ℝ)).natDegree = 1 :=
    minpoly.natDegree_eq_one_iff.mpr ⟨r, eq_ratCast (algebraMap ℚ ℝ) r⟩
  omega

/-- If `|ξ - p / q| ≥ c * q ^ (-α)` for all `p : ℤ` and `q > 0` with `c > 0`, `0 ≤ α`, and
`0 < δ`, then for every `K : ℝ` only finitely many pairs `(p, q) : ℤ × ℕ` with `q > 0` satisfy
`|ξ - p / q| < K / q ^ (α + δ)`. -/
private lemma finite_pairs_of_lower_bound {ξ c α δ : ℝ} (hc : 0 < c) (hα : 0 ≤ α) (hδ : 0 < δ)
    (hbound : ∀ (p : ℤ) (q : ℕ), 0 < q → c * (q : ℝ) ^ (-α) ≤ |ξ - (p : ℝ) / (q : ℝ)|)
    (K : ℝ) :
    {pq : ℤ × ℕ | 0 < pq.2 ∧
      |ξ - (pq.1 : ℝ) / (pq.2 : ℝ)| < K / (pq.2 : ℝ) ^ (α + δ)}.Finite := by
  by_cases hK : K ≤ 0
  · refine Set.finite_empty.subset ?_
    rintro ⟨p, q⟩ ⟨hq, hlt⟩
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hden : 0 < (q : ℝ) ^ (α + δ) := Real.rpow_pos_of_pos hqR (α + δ)
    have hnonpos : K / (q : ℝ) ^ (α + δ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hK hden.le
    linarith [abs_nonneg (ξ - (p : ℝ) / (q : ℝ))]
  · push Not at hK
    set Q : ℕ := ⌈(K / c) ^ δ⁻¹⌉₊
    set M : ℤ := ⌈(Q : ℝ) * (|ξ| + K)⌉
    have hfin : (Set.Icc (-M) M ×ˢ Set.Icc 1 Q).Finite :=
      (Set.finite_Icc (-M) M).prod (Set.finite_Icc 1 Q)
    refine hfin.subset ?_
    rintro ⟨p, q⟩ ⟨hq, hlt⟩
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hpow_ad : 0 < (q : ℝ) ^ (α + δ) := Real.rpow_pos_of_pos hqR (α + δ)
    have hpow_d : 0 < (q : ℝ) ^ δ := Real.rpow_pos_of_pos hqR δ
    have hcomb : c * (q : ℝ) ^ (-α) < K / (q : ℝ) ^ (α + δ) :=
      (hbound p q hq).trans_lt hlt
    have hmul : c * (q : ℝ) ^ (-α) * (q : ℝ) ^ (α + δ) < K :=
      (lt_div_iff₀ hpow_ad).mp hcomb
    have hcancel : (q : ℝ) ^ (-α) * (q : ℝ) ^ (α + δ) = (q : ℝ) ^ δ := by
      rw [← Real.rpow_add hqR, neg_add_cancel_left]
    have hqd_lt : (q : ℝ) ^ δ < K / c := by
      rw [mul_assoc, hcancel] at hmul
      exact (lt_div_iff₀' hc).mpr hmul
    have hq_le_real : (q : ℝ) ≤ (K / c) ^ δ⁻¹ := by
      calc (q : ℝ) = ((q : ℝ) ^ δ) ^ δ⁻¹ := by
            rw [← Real.rpow_mul hqR.le, mul_inv_cancel₀ hδ.ne', Real.rpow_one]
        _ ≤ (K / c) ^ δ⁻¹ :=
            Real.rpow_le_rpow hpow_d.le hqd_lt.le (inv_nonneg.mpr hδ.le)
    have hqQ : q ≤ Q := by
      exact_mod_cast hq_le_real.trans (Nat.le_ceil _)
    have hqQ_real : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hpow_ge_one : (1 : ℝ) ≤ (q : ℝ) ^ (α + δ) :=
      Real.one_le_rpow hq1 (by linarith)
    have hdiv_le_K : K / (q : ℝ) ^ (α + δ) ≤ K :=
      div_le_self hK.le hpow_ge_one
    have habs_div : |(p : ℝ) / (q : ℝ)| ≤ |ξ| + K := by
      have h1 : |(p : ℝ) / (q : ℝ)| - |ξ| ≤ |(p : ℝ) / (q : ℝ) - ξ| :=
        abs_sub_abs_le_abs_sub ((p : ℝ) / (q : ℝ)) ξ
      rw [abs_sub_comm] at h1
      linarith
    have habs_p : |(p : ℝ)| ≤ (Q : ℝ) * (|ξ| + K) := by
      have h1 : |(p : ℝ)| / (q : ℝ) ≤ |ξ| + K := by
        simpa only [abs_div, abs_of_pos hqR] using habs_div
      have h2 : |(p : ℝ)| ≤ (q : ℝ) * (|ξ| + K) := by
        rw [mul_comm]
        exact (div_le_iff₀ hqR).mp h1
      exact h2.trans (mul_le_mul_of_nonneg_right hqQ_real (by positivity))
    have hp_bounds : (-M : ℝ) ≤ p ∧ (p : ℝ) ≤ M := by
      have hle : |(p : ℝ)| ≤ (M : ℝ) := habs_p.trans (Int.le_ceil _)
      exact abs_le.mp hle
    exact ⟨⟨by exact_mod_cast hp_bounds.1, by exact_mod_cast hp_bounds.2⟩, ⟨hq, hqQ⟩⟩

/-- **Liouville's theorem (1844), all-fractions form**: if `ξ : ℝ` is algebraic over `ℚ` of degree
`n ≥ 2`, then for any `ε > 0` and `K : ℝ`, only finitely many integer-natural pairs `(p, q)` with
`q > 0` satisfy `|ξ - p / q| < K / q ^ (n + ε)`. -/
theorem liouville_theorem_pairs {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ)
    (hdeg : 2 ≤ (minpoly ℚ ξ).natDegree) {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    {pq : ℤ × ℕ | 0 < pq.2 ∧
      |ξ - (pq.1 : ℝ) / (pq.2 : ℝ)| <
        K / (pq.2 : ℝ) ^ (((minpoly ℚ ξ).natDegree : ℝ) + ε)}.Finite := by
  have hirr : Irrational ξ := irrational_of_isAlgebraic_two_le_natDegree hξ hdeg
  have hf_ne : TauCeti.primitiveMinpoly ξ ≠ 0 := TauCeti.primitiveMinpoly_ne_zero ξ
  have hf_root : Polynomial.eval ξ (Polynomial.map (algebraMap ℤ ℝ) (TauCeti.primitiveMinpoly ξ)) =
      0 := by
    rw [Polynomial.eval_map_algebraMap]
    exact TauCeti.aeval_primitiveMinpoly hξ
  obtain ⟨A, hA, hliou⟩ := Liouville.exists_pos_real_of_irrational_root hirr hf_ne hf_root
  refine finite_pairs_of_lower_bound (inv_pos.mpr hA) (Nat.cast_nonneg _) hε ?_ K
  intro p q hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 := hliou p (q - 1)
  have hq_succ : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hq
  rw [hq_succ, TauCeti.natDegree_primitiveMinpoly] at h1
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (minpoly ℚ ξ).natDegree := pow_pos hqR _
  have hle : A⁻¹ * ((q : ℝ) ^ (minpoly ℚ ξ).natDegree)⁻¹ ≤ |ξ - (p : ℝ) / (q : ℝ)| := by
    rw [← mul_inv, inv_le_iff_one_le_mul₀' (mul_pos hA hpow_pos)]
    linarith
  rwa [Real.rpow_neg hqR.le, Real.rpow_natCast]

/-- **Liouville's theorem (1844), rational-number form**: if `ξ : ℝ` is algebraic over `ℚ` of
degree `n ≥ 2`, then for any `ε > 0` and `K : ℝ`, only finitely many rational numbers `r : ℚ`
satisfy `|ξ - r| < K / r.den ^ (n + ε)`. -/
theorem liouville_theorem_rat {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ)
    (hdeg : 2 ≤ (minpoly ℚ ξ).natDegree) {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    {r : ℚ | |ξ - (r : ℝ)| <
      K / (r.den : ℝ) ^ (((minpoly ℚ ξ).natDegree : ℝ) + ε)}.Finite := by
  have hinj : Function.Injective (fun r : ℚ ↦ (r.num, r.den)) := by
    intro r₁ r₂ h
    have hnum : r₁.num = r₂.num := congrArg Prod.fst h
    have hden : r₁.den = r₂.den := congrArg Prod.snd h
    exact Rat.ext hnum hden
  refine (liouville_theorem_pairs hξ hdeg hε K).preimage hinj.injOn |>.subset ?_
  intro r hr
  rw [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [Set.mem_ofPred_eq] at hr
  refine ⟨r.pos, ?_⟩
  simpa only [← Rat.cast_def] using hr

/-- **Roth's theorem (1955), all-fractions form**: if `ξ : ℝ` is an irrational algebraic number
over `ℚ`, then for any `ε > 0`, only finitely many integer-natural pairs `(p, q)` with `q > 0`
satisfy `|ξ - p / q| < 1 / q ^ (2 + ε)`. -/
theorem roth_theorem_pairs {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ) (hirr : Irrational ξ)
    {ε : ℝ} (hε : 0 < ε) :
    {pq : ℤ × ℕ | 0 < pq.2 ∧
      |ξ - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / (pq.2 : ℝ) ^ (2 + ε)}.Finite := by
  obtain ⟨c, hc, hbound⟩ := hξ.exists_pos_mul_rpow_neg_le_abs_sub_div hirr (half_pos hε)
  have hfin := finite_pairs_of_lower_bound hc (by linarith : (0 : ℝ) ≤ 2 + ε / 2)
    (half_pos hε) hbound 1
  simpa only [show (2 : ℝ) + ε / 2 + ε / 2 = 2 + ε by ring] using hfin

/-- **Roth's theorem (1955), rational-number form**: if `ξ : ℝ` is an irrational algebraic number
over `ℚ`, then for any `ε > 0`, only finitely many rational numbers `r : ℚ` satisfy
`|ξ - r| < 1 / r.den ^ (2 + ε)`. -/
theorem roth_theorem_rat {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ) (hirr : Irrational ξ)
    {ε : ℝ} (hε : 0 < ε) :
    {r : ℚ | |ξ - (r : ℝ)| < 1 / (r.den : ℝ) ^ (2 + ε)}.Finite := by
  have hinj : Function.Injective (fun r : ℚ ↦ (r.num, r.den)) := by
    intro r₁ r₂ h
    exact Rat.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine (roth_theorem_pairs hξ hirr hε).preimage hinj.injOn |>.subset ?_
  intro r hr
  rw [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [Set.mem_ofPred_eq] at hr
  refine ⟨r.pos, ?_⟩
  simpa only [← Rat.cast_def] using hr

end Papers.arxiv_2012_11750
