module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoming Sun, Yuan Sun, Jiaheng Wang, Kewen
   Wu, Zhiyu Xia, and Yufan Zheng, "On the Degree of Boolean Functions as Polynomials over
   $\mathbb{Z}_{m}$", lipics-icalp-2020-100, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.100.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic

import CslibFrontier.Computability.QueryComplexity.RelevantCoordinates
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basics of Boolean Functions, Modular Degree, Periodicity, and Sensitivity

This module formalizes Section 2.1 and the periodicity definitions of Section 2.2 of
`lipics-icalp-2020-100`:

- Non-trivial, non-degenerate, and symmetric Boolean functions on `Cslib.BitString n`.
- Unique multilinear polynomial representations over `ℤ` and `ZMod m` (Fact 2.1).
- Exact integer degree `intDegree` (matching `Cslib.QueryComplexity.degree`) and modulo-`m`
  degree `modDegree` (Definition 2.2).
- Chinese Remainder Theorem characterization `modDegree (m * m') f = max (modDegree m f)
  (modDegree m' f)` for coprime `m, m'` (Fact 2.3).
- Restrictions of Boolean functions and monotonicity of `modDegree` under restriction
  (Definition 2.4, Fact 2.5).
- Simon's logarithmic sensitivity lower bound for non-degenerate Boolean functions
  (Definition 2.6, Theorem 2.7), derived from
  `Cslib.BitString.card_relevant_le_sensitivity_mul_four_pow`.
- Periodicity and base-`m` period `basePeriod` of symmetric Boolean functions, together with the
  concrete `NAE` and constant examples (Definition 2.8).
-/

public section

namespace Papers.lipics_icalp_2020_100

open Cslib Cslib.BitString Finset MvPolynomial

/-! ### Subclasses of Boolean functions and bit-flipping -/

/-- Flipping all coordinates in `S` of a bit string `x`. -/
@[expose] def flipSet {n : ℕ} (x : BitString n) (S : Finset (Fin n)) : BitString n :=
  fun i => if i ∈ S then !x i else x i

lemma flipSet_empty {n : ℕ} (x : BitString n) : flipSet x ∅ = x := by
  funext i; simp [flipSet]

lemma flipSet_singleton {n : ℕ} (x : BitString n) (i : Fin n) :
    flipSet x {i} = Function.update x i (!x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipSet]
  · simp [flipSet, h]

/-- A Boolean function is non-trivial if it is not constant. -/
@[expose] def IsNonTrivial {n : ℕ} (f : BooleanFunction n) : Prop :=
  ∃ x y : BitString n, f x ≠ f y

/-- A Boolean function is non-degenerate if it depends on every input coordinate. -/
@[expose] def IsNonDegenerate {n : ℕ} (f : BooleanFunction n) : Prop :=
  ∀ i : Fin n, ∃ x : BitString n, IsSensitiveCoord f x i

/-- A Boolean function is symmetric if its value depends only on the Hamming weight of its input. -/
@[expose] def IsSymmetric {n : ℕ} (f : BooleanFunction n) : Prop :=
  ∀ x y : BitString n, weight x = weight y → f x = f y

lemma IsNonDegenerate.isNonTrivial {n : ℕ} (hn : 0 < n) {f : BooleanFunction n}
    (hf : IsNonDegenerate f) : IsNonTrivial f := by
  obtain ⟨x, hx⟩ := hf ⟨0, hn⟩
  exact ⟨Function.update x ⟨0, hn⟩ (!x ⟨0, hn⟩), x, hx⟩

lemma IsNonTrivial.pos {n : ℕ} {f : BooleanFunction n} (hf : IsNonTrivial f) : 0 < n := by
  by_contra h
  have hn : n = 0 := by omega
  subst hn
  obtain ⟨x, y, hxy⟩ := hf
  exact hxy (congrArg f (funext fun i => i.elim0))

/-- The canonical input of Hamming weight `min t n` (first `t` bits set to `true`). -/
@[expose] def canonBitString (n t : ℕ) : BitString n :=
  fun i => decide (i.val < t)

lemma weight_canonBitString {n t : ℕ} (ht : t ≤ n) : weight (canonBitString n t) = t := by
  unfold weight canonBitString
  rw [← Finset.card_range t]
  refine Finset.card_nbij (fun i : Fin n => i.val)
    (fun i hi => Finset.mem_range.mpr (by simpa using (Finset.mem_filter.mp hi).2))
    (fun a _ b _ hab => Fin.ext hab)
    (fun k hk => ?_)
  have hkt : k < t := Finset.mem_range.mp hk
  exact ⟨⟨k, lt_of_lt_of_le hkt ht⟩, by simp [hkt], rfl⟩

/-- The univariate version `F : ℕ → Bool` of a symmetric Boolean function `f`. -/
@[expose] def univariate {n : ℕ} (f : BooleanFunction n) (t : ℕ) : Bool :=
  f (canonBitString n t)

lemma IsSymmetric.apply_eq_univariate {n : ℕ} {f : BooleanFunction n}
    (hf : IsSymmetric f) (x : BitString n) : f x = univariate f (weight x) :=
  hf x (canonBitString n (weight x)) (weight_canonBitString (weight_le_length x)).symm

lemma IsSymmetric.isNonTrivial_iff_univariate {n : ℕ} {f : BooleanFunction n}
    (hf : IsSymmetric f) :
    IsNonTrivial f ↔ ∃ a b, a ≤ n ∧ b ≤ n ∧ univariate f a ≠ univariate f b := by
  constructor
  · rintro ⟨x, y, hxy⟩
    refine ⟨weight x, weight y, weight_le_length x, weight_le_length y, ?_⟩
    rwa [← hf.apply_eq_univariate x, ← hf.apply_eq_univariate y]
  · rintro ⟨a, b, _, _, hab⟩
    exact ⟨canonBitString n a, canonBitString n b, hab⟩

/-! ### Degree, modulo-`m` degree, and Fact 2.1 -/

/-- Exact integer degree `deg(f)` of a Boolean function (Definition 2.2). -/
noncomputable def intDegree {n : ℕ} (f : BooleanFunction n) : ℕ :=
  BitString.totalDegree (fun x => bitVal ℤ (f x))

/-- Modulo-`m` degree `deg_m(f)` of a Boolean function (Definition 2.2). -/
noncomputable def modDegree (m : ℕ) {n : ℕ} (f : BooleanFunction n) : ℕ :=
  BitString.totalDegree (fun x => bitVal (ZMod m) (f x))

/-- The subset Möbius coefficient of `f` over a commutative ring `R`. -/
@[expose] def mobiusCoeff (R : Type*) [CommRing R] {n : ℕ} (f : BooleanFunction n)
    (S : Finset (Fin n)) : R :=
  subsetMobius (fun T => bitVal R (f (fun i => decide (i ∈ T)))) S

lemma mobiusCoeff_intCast (R : Type*) [CommRing R] {n : ℕ} (f : BooleanFunction n)
    (S : Finset (Fin n)) :
    ((mobiusCoeff ℤ f S : ℤ) : R) = mobiusCoeff R f S := by
  have h := map_subsetMobius (Int.castAddHom R)
    (fun T : Finset (Fin n) => bitVal ℤ (f (fun i => decide (i ∈ T)))) S
  simpa [mobiusCoeff, bitVal, apply_ite] using h

lemma totalDegree_le_iff_mobiusCoeff {R : Type*} [CommRing R] {n : ℕ}
    (f : BooleanFunction n) (D : ℕ) :
    BitString.totalDegree (fun x => bitVal R (f x)) ≤ D ↔
      ∀ S : Finset (Fin n), D < #S → mobiusCoeff R f S = 0 :=
  BitString.totalDegree_le_iff_mem_lowDegree.trans mem_lowDegree_iff_subsetMobius_eq_zero

lemma modDegree_le_iff_mobiusCoeff {m n : ℕ} (f : BooleanFunction n) (D : ℕ) :
    modDegree m f ≤ D ↔ ∀ S : Finset (Fin n), D < #S → mobiusCoeff (ZMod m) f S = 0 :=
  totalDegree_le_iff_mobiusCoeff f D

lemma modDegree_le_length (m : ℕ) {n : ℕ} (f : BooleanFunction n) :
    modDegree m f ≤ n :=
  (BitString.totalDegree_le_card _).trans_eq (Fintype.card_fin n)

/-- `intDegree f` agrees with `Cslib.QueryComplexity.degree f`. -/
theorem intDegree_eq_degree {n : ℕ} (f : BooleanFunction n) :
    intDegree f = QueryComplexity.degree f := by
  refine le_antisymm ?_ ?_
  · rw [intDegree, totalDegree_le_iff_mobiusCoeff]
    intro S hS
    have hR : mobiusCoeff ℝ f S = 0 :=
      (totalDegree_le_iff_mobiusCoeff (R := ℝ) f _).mp le_rfl S hS
    rw [← mobiusCoeff_intCast ℝ f S] at hR
    exact_mod_cast hR
  · change BitString.totalDegree (fun x => bitVal ℝ (f x)) ≤ intDegree f
    rw [totalDegree_le_iff_mobiusCoeff]
    intro S hS
    rw [← mobiusCoeff_intCast ℝ f S,
      (totalDegree_le_iff_mobiusCoeff (R := ℤ) f _).mp le_rfl S hS]
    simp

/-- A multivariate polynomial is multilinear if every variable appears with exponent at most `1`. -/
def IsMultilinear {ι R : Type*} [CommRing R] (P : MvPolynomial ι R) : Prop :=
  ∀ d ∈ P.support, ∀ i : ι, d i ≤ 1

/-- The explicit multilinear polynomial representing `f` over a commutative ring `R` (Fact 2.1). -/
noncomputable def repPoly (R : Type*) [CommRing R] {n : ℕ} (f : BooleanFunction n) :
    MvPolynomial (Fin n) R :=
  ∑ a : BitString n,
    C (bitVal R (f a)) *
      ∏ i : Fin n, (C (2 * bitVal R (a i) - 1) * X i + C (1 - bitVal R (a i)))

/-- The canonical monomial-basis multilinear polynomial of `f` over `R`. -/
noncomputable def mobiusPoly (R : Type*) [CommRing R] {n : ℕ} (f : BooleanFunction n) :
    MvPolynomial (Fin n) R :=
  ∑ S : Finset (Fin n), C (mobiusCoeff R f S) * ∏ i ∈ S, X i

private noncomputable def setExp {n : ℕ} (S : Finset (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.indicator S (fun _ _ => 1)

private lemma setExp_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    setExp S i = if i ∈ S then 1 else 0 := by
  classical
  unfold setExp
  by_cases hi : i ∈ S
  · simp [Finsupp.indicator_of_mem hi, hi]
  · simp [Finsupp.indicator_of_notMem hi, hi]

private lemma setExp_empty {n : ℕ} : setExp (∅ : Finset (Fin n)) = 0 := by
  ext i; simp [setExp_apply]

private lemma setExp_insert {n : ℕ} {a : Fin n} {s : Finset (Fin n)} (ha : a ∉ s) :
    Finsupp.single a 1 + setExp s = setExp (insert a s) := by
  ext i
  rw [Finsupp.add_apply, setExp_apply, setExp_apply]
  by_cases hi : i = a
  · subst hi; simp [ha]
  · simp [hi]

private lemma indicator_monomial_eq {R : Type*} [CommRing R] {n : ℕ} (S : Finset (Fin n)) :
    (∏ i ∈ S, (X i : MvPolynomial (Fin n) R)) = monomial (setExp S) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, setExp_empty, MvPolynomial.monomial_zero', map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      setExp_insert ha]

private lemma mobiusPoly_coeff_setExp {R : Type*} [CommRing R] {n : ℕ}
    (f : BooleanFunction n) (S : Finset (Fin n)) :
    (mobiusPoly R f).coeff (setExp S) = mobiusCoeff R f S := by
  classical
  unfold mobiusPoly
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single S]
  · rw [indicator_monomial_eq, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    simp
  · intro T _ hTS
    rw [indicator_monomial_eq, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    have hne : setExp T ≠ setExp S := by
      intro heq
      apply hTS
      ext i
      have hi := DFunLike.congr_fun heq i
      rw [setExp_apply, setExp_apply] at hi
      by_cases hT : i ∈ T <;> by_cases hS : i ∈ S <;> simp_all
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ S) h

private lemma isMultilinear_mobiusPoly {R : Type*} [CommRing R] {n : ℕ}
    (f : BooleanFunction n) : IsMultilinear (mobiusPoly R f) := by
  classical
  intro d hd i
  unfold mobiusPoly at hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hd
  obtain ⟨S, _, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [indicator_monomial_eq, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial] at hS
  split_ifs at hS with hEq
  · subst hEq
    rw [setExp_apply]
    split_ifs <;> omega
  · exact absurd rfl hS

private lemma eval_mobiusPoly {R : Type*} [CommRing R] {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    MvPolynomial.eval (fun i => bitVal R (x i)) (mobiusPoly R f) = bitVal R (f x) := by
  classical
  have h := congrFun (eq_sum_subsetMobius_smul_monomial (fun y : BitString n => bitVal R (f y))) x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, BitString.monomial] at h
  rw [mobiusPoly, map_sum]
  refine (Finset.sum_congr rfl fun S _ => ?_).trans h.symm
  simp [mobiusCoeff, map_prod]

private lemma isMultilinear_eq_of_eval_eq {R : Type*} [CommRing R] {n : ℕ}
    {P Q : MvPolynomial (Fin n) R} (hP : IsMultilinear P) (hQ : IsMultilinear Q)
    (heval : ∀ x : BitString n,
      MvPolynomial.eval (fun i => bitVal R (x i)) P =
        MvPolynomial.eval (fun i => bitVal R (x i)) Q) :
    P = Q := by
  classical
  have hsub : IsMultilinear (P - Q) := by
    intro d hd i
    rw [MvPolynomial.mem_support_iff] at hd
    have hcd : (P - Q).coeff d = P.coeff d - Q.coeff d := rfl
    rw [hcd] at hd
    by_cases h1 : P.coeff d = 0
    · have h2 : Q.coeff d ≠ 0 := by intro h2; exact hd (by simp [h1, h2])
      exact hQ d (MvPolynomial.mem_support_iff.mpr h2) i
    · exact hP d (MvPolynomial.mem_support_iff.mpr h1) i
  have hzero : ∀ x : BitString n, MvPolynomial.eval (fun i => bitVal R (x i)) (P - Q) = 0 := by
    intro x; simp [heval x]
  suffices hD : P - Q = 0 from sub_eq_zero.mp hD
  set D := P - Q
  have hcoeff : ∀ d : Fin n →₀ ℕ, D.coeff d = 0 := by
    intro d
    by_cases hmult : ∀ i, d i ≤ 1
    · have hMob : subsetMobius
          (fun T : Finset (Fin n) =>
            MvPolynomial.eval (fun i => bitVal R (decide (i ∈ T))) D) d.support = 0 := by
        simp [subsetMobius, hzero]
      have hMobD : subsetMobius
          (fun T : Finset (Fin n) =>
            MvPolynomial.eval (fun i => bitVal R (decide (i ∈ T))) D) d.support = D.coeff d := by
        have hstep : ∀ T : Finset (Fin n),
            MvPolynomial.eval (fun i => bitVal R (decide (i ∈ T))) D =
            ∑ e ∈ D.support, D.coeff e *
              BitString.monomial R e.support (fun i => decide (i ∈ T)) := by
          intro T
          conv_lhs => rw [D.as_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [MvPolynomial.eval_monomial, Finsupp.prod, BitString.monomial]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          exact bitVal_pow _ (Finsupp.mem_support_iff.mp hi)
        simp_rw [hstep, subsetMobius_sum, subsetMobius_const_mul, subsetMobius_monomial]
        by_cases hdD : d ∈ D.support
        · rw [Finset.sum_eq_single d]
          · simp
          · intro e he hed
            have hne : e.support ≠ d.support := by
              intro hsup
              apply hed
              ext i
              have he1 := hsub e he i
              have hd1 := hsub d hdD i
              by_cases hi : i ∈ e.support
              · have hi' : i ∈ d.support := hsup ▸ hi
                have hp1 : 0 < e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
                have hp2 : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi')
                omega
              · have hi' : i ∉ d.support := hsup ▸ hi
                rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hi']
            simp [hne]
          · intro h; exact absurd hdD h
        · rw [MvPolynomial.notMem_support_iff.mp hdD]
          refine Finset.sum_eq_zero fun e he => ?_
          have hne : e.support ≠ d.support := by
            intro hsup
            apply hdD
            have heq : e = d := by
              ext i
              have he1 := hsub e he i
              have hd1 := hmult i
              by_cases hi : i ∈ e.support
              · have hi' : i ∈ d.support := hsup ▸ hi
                have hp1 : 0 < e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
                have hp2 : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi')
                omega
              · have hi' : i ∉ d.support := hsup ▸ hi
                rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hi']
            exact heq ▸ he
          simp [hne]
      rw [← hMobD, hMob]
    · by_contra hne
      exact hmult (hsub d (MvPolynomial.mem_support_iff.mpr hne))
  exact MvPolynomial.ext _ _ hcoeff

private lemma coeff_C_ne_zero_imp {ι R : Type*} [CommRing R] {c : R} {d : ι →₀ ℕ}
    (hd : d ∈ (C c : MvPolynomial ι R).support) : d = 0 := by
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  by_contra hne
  exact hd (by simp [Ne.symm hne])

private lemma coeff_one_ne_zero_imp {ι R : Type*} [CommRing R] {d : ι →₀ ℕ}
    (hd : d ∈ (1 : MvPolynomial ι R).support) : d = 0 := by
  have : (1 : MvPolynomial ι R) = C 1 := map_one C |>.symm
  rw [this] at hd
  exact coeff_C_ne_zero_imp hd

private lemma isMultilinear_repPoly {R : Type*} [CommRing R] {n : ℕ}
    (f : BooleanFunction n) : IsMultilinear (repPoly R f) := by
  classical
  have hfactor : ∀ (a : BitString n) (p j : Fin n), p ≠ j →
      ∀ d ∈ (C (2 * bitVal R (a p) - 1) * X p + C (1 - bitVal R (a p))).support, d j = 0 := by
    intro a p j hne d hd
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
    · have hX : C (2 * bitVal R (a p) - 1) * (X p : MvPolynomial (Fin n) R) =
          monomial (Finsupp.single p 1) (2 * bitVal R (a p) - 1) := by
        rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
      rw [hX] at h1
      have hmem := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
      subst hmem; simp [Finsupp.single_eq_of_ne hne.symm]
    · have hmem := coeff_C_ne_zero_imp h2
      subst hmem; simp
  have hprod_supp : ∀ (a : BitString n) (s : Finset (Fin n)) (j : Fin n), j ∉ s →
      ∀ d ∈ (∏ i ∈ s, (C (2 * bitVal R (a i) - 1) * X i + C (1 - bitVal R (a i)))).support,
        d j = 0 := by
    intro a s j
    induction s using Finset.induction_on with
    | empty =>
      intro _ d hd
      rw [Finset.prod_empty] at hd
      have h0 := coeff_one_ne_zero_imp hd
      subst h0; simp
    | insert p t hp ih =>
      intro hj d hd
      rw [Finset.prod_insert hp] at hd
      obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
      have hne : p ≠ j := fun h => hj (h ▸ Finset.mem_insert_self p t)
      have hjt : j ∉ t := fun h => hj (Finset.mem_insert_of_mem h)
      simp [hfactor a p j hne d₁ hd₁, ih hjt d₂ hd₂]
  have hprod : ∀ (a : BitString n) (s : Finset (Fin n)),
      IsMultilinear
        (∏ i ∈ s, (C (2 * bitVal R (a i) - 1) * X i + C (1 - bitVal R (a i)))) := by
    intro a s
    induction s using Finset.induction_on with
    | empty =>
      intro d hd i
      rw [Finset.prod_empty] at hd
      have h0 := coeff_one_ne_zero_imp hd
      subst h0; simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj]
      intro d hd i
      rw [add_mul] at hd
      rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
      · have hX : C (2 * bitVal R (a j) - 1) * (X j : MvPolynomial (Fin n) R) =
            monomial (Finsupp.single j 1) (2 * bitVal R (a j) - 1) := by
          rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
        rw [hX] at h1
        obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1)
        have hd₁' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd₁)
        subst hd₁'
        by_cases hij : i = j
        · subst hij; simp [hprod_supp a s i hj d₂ hd₂]
        · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, zero_add]
          exact ih d₂ hd₂ i
      · obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
        have hd₁' := coeff_C_ne_zero_imp hd₁
        subst hd₁'
        simpa using ih d₂ hd₂ i
  intro d hd i
  unfold repPoly at hd
  obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ ha)
  have hd₁' := coeff_C_ne_zero_imp hd₁
  subst hd₁'
  simpa using hprod a Finset.univ d₂ hd₂ i

private lemma eval_repPoly {R : Type*} [CommRing R] {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    MvPolynomial.eval (fun i => bitVal R (x i)) (repPoly R f) = bitVal R (f x) := by
  classical
  unfold repPoly
  rw [map_sum, Finset.sum_eq_single x]
  · rw [map_mul, MvPolynomial.eval_C, map_prod]
    have hprod : ∏ i : Fin n,
        MvPolynomial.eval (fun j => bitVal R (x j))
          (C (2 * bitVal R (x i) - 1) * X i + C (1 - bitVal R (x i))) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      cases hxi : x i
      · simp [bitVal, hxi]
      · simp [bitVal, hxi]; ring
    rw [hprod, mul_one]
  · intro a _ hax
    rw [map_mul, MvPolynomial.eval_C, map_prod]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hax
    have hzero : ∏ j : Fin n,
        MvPolynomial.eval (fun k => bitVal R (x k))
          (C (2 * bitVal R (a j) - 1) * X j + C (1 - bitVal R (a j))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases hai : a i <;> cases hxi : x i <;> simp_all [bitVal]
    rw [hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- **Fact 2.1**: Every Boolean function has a unique multilinear polynomial representation over
any commutative ring `R`, given explicitly by `repPoly R f = mobiusPoly R f`. -/
theorem existsUnique_multilinear_rep (R : Type*) [CommRing R] {n : ℕ}
    (f : BooleanFunction n) :
    ∃! P : MvPolynomial (Fin n) R,
      IsMultilinear P ∧
        ∀ x : BitString n, MvPolynomial.eval (fun i => bitVal R (x i)) P = bitVal R (f x) :=
  ⟨repPoly R f, ⟨isMultilinear_repPoly f, eval_repPoly f⟩,
    fun _ ⟨hPm, hPe⟩ => isMultilinear_eq_of_eval_eq hPm (isMultilinear_repPoly f)
      fun x => (hPe x).trans (eval_repPoly f x).symm⟩

/-- The explicit Lagrange polynomial `repPoly R f` coincides with `mobiusPoly R f`. -/
theorem repPoly_eq_mobiusPoly (R : Type*) [CommRing R] {n : ℕ} (f : BooleanFunction n) :
    repPoly R f = mobiusPoly R f :=
  isMultilinear_eq_of_eval_eq (isMultilinear_repPoly f) (isMultilinear_mobiusPoly f)
    fun x => (eval_repPoly f x).trans (eval_mobiusPoly f x).symm

/-- Reducing the unique integer polynomial of `f` modulo `m` gives the unique `ZMod m` polynomial
of `f` (Fact 2.1). -/
theorem map_repPoly_intCast (m : ℕ) {n : ℕ} (f : BooleanFunction n) :
    MvPolynomial.map (Int.castRingHom (ZMod m)) (repPoly ℤ f) = repPoly (ZMod m) f := by
  rw [repPoly_eq_mobiusPoly, repPoly_eq_mobiusPoly, mobiusPoly, mobiusPoly, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_mul, MvPolynomial.map_C, map_prod]
  simp only [MvPolynomial.map_X, eq_intCast, mobiusCoeff_intCast]

/-- The `totalDegree` of `repPoly R f` equals `BitString.totalDegree` of `f` over `R`. -/
theorem totalDegree_repPoly_eq (R : Type*) [CommRing R] {n : ℕ} (f : BooleanFunction n) :
    (repPoly R f).totalDegree = BitString.totalDegree (fun x => bitVal R (f x)) := by
  classical
  rw [repPoly_eq_mobiusPoly]
  refine le_antisymm ?_ ?_
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun d hd => ?_
    have hmult := isMultilinear_mobiusPoly f d hd
    have hdeq : d = setExp d.support := by
      ext i
      rw [setExp_apply]
      by_cases hi : i ∈ d.support
      · have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hle := hmult i
        simp [hi]; omega
      · simp [hi, Finsupp.notMem_support_iff.mp hi]
    have hcard : d.sum (fun _ k => k) = #d.support := by
      rw [Finsupp.sum, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle := hmult i
      omega
    rw [hcard]
    by_contra hgt
    push Not at hgt
    have hzero : mobiusCoeff R f d.support = 0 :=
      (totalDegree_le_iff_mobiusCoeff (R := R) f _).mp le_rfl d.support hgt
    have hc : (mobiusPoly R f).coeff d = 0 := by
      rw [hdeq, mobiusPoly_coeff_setExp, hzero]
    exact MvPolynomial.mem_support_iff.mp hd hc
  · rw [totalDegree_le_iff_mobiusCoeff]
    intro S hS
    rw [← mobiusPoly_coeff_setExp]
    have hsum : (setExp S).sum (fun _ k => k) = #S := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp [setExp_apply]
    have hlt : (mobiusPoly R f).totalDegree < (setExp S).sum (fun _ k => k) := by
      rwa [hsum]
    exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt hlt

theorem totalDegree_repPoly_zmod (m : ℕ) {n : ℕ} (f : BooleanFunction n) :
    (repPoly (ZMod m) f).totalDegree = modDegree m f :=
  totalDegree_repPoly_eq (ZMod m) f

/-! ### Fact 2.3: Chinese Remainder Theorem for `modDegree` -/

/-- If `d ∣ m`, then `modDegree d f ≤ modDegree m f`. -/
theorem modDegree_le_of_dvd {d m n : ℕ} (hdm : d ∣ m) (f : BooleanFunction n) :
    modDegree d f ≤ modDegree m f := by
  rw [modDegree_le_iff_mobiusCoeff]
  intro S hS
  have hm : mobiusCoeff (ZMod m) f S = 0 := (modDegree_le_iff_mobiusCoeff f _).mp le_rfl S hS
  rw [← mobiusCoeff_intCast (ZMod m) f S] at hm
  rw [← mobiusCoeff_intCast (ZMod d) f S]
  have hcast := congrArg (ZMod.castHom hdm (ZMod d)) hm
  simpa using hcast

/-- **Fact 2.3**: For coprime `m` and `m'`, `deg_{m * m'}(f) = max (deg_m f) (deg_{m'} f)`. -/
theorem modDegree_mul_of_coprime {m m' n : ℕ} (hcop : Nat.Coprime m m')
    (f : BooleanFunction n) :
    modDegree (m * m') f = max (modDegree m f) (modDegree m' f) := by
  refine le_antisymm ?_ (max_le (modDegree_le_of_dvd (dvd_mul_right m m') f)
    (modDegree_le_of_dvd (dvd_mul_left m' m) f))
  rw [modDegree_le_iff_mobiusCoeff]
  intro S hS
  have hm : mobiusCoeff (ZMod m) f S = 0 :=
    (modDegree_le_iff_mobiusCoeff f _).mp le_rfl S (lt_of_le_of_lt (le_max_left _ _) hS)
  have hm' : mobiusCoeff (ZMod m') f S = 0 :=
    (modDegree_le_iff_mobiusCoeff f _).mp le_rfl S (lt_of_le_of_lt (le_max_right _ _) hS)
  rw [← mobiusCoeff_intCast (ZMod m) f S, ZMod.intCast_zmod_eq_zero_iff_dvd] at hm
  rw [← mobiusCoeff_intCast (ZMod m') f S, ZMod.intCast_zmod_eq_zero_iff_dvd] at hm'
  rw [← mobiusCoeff_intCast (ZMod (m * m')) f S, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcopZ : IsCoprime (m : ℤ) (m' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  simpa only [Nat.cast_mul] using hcopZ.mul_dvd hm hm'

/-! ### Definition 2.4 & Fact 2.5: Restrictions and degree monotonicity -/

/-- Extending a bit string on the free coordinates `S` using a fixed assignment `σ` outside `S`. -/
@[expose] def extendRestriction {n : ℕ} (S : Finset (Fin n)) (σ : {i : Fin n // i ∉ S} → Bool)
    (y : BitString S.card) : BitString n :=
  fun i =>
    if hi : i ∈ S then
      y ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)
    else
      σ ⟨i, hi⟩

/-- **Definition 2.4 (Restriction)**: fixing coordinates outside `S` via `σ` yields a Boolean
function on `#S` bits. -/
@[expose] def restrictFun {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n))
    (σ : {i : Fin n // i ∉ S} → Bool) : BooleanFunction S.card :=
  fun y => f (extendRestriction S σ y)

/-- **Fact 2.5**: Restricting a Boolean function cannot increase its modulo-`m` degree. -/
theorem modDegree_restrictFun_le (m : ℕ) {n : ℕ} (f : BooleanFunction n)
    (S : Finset (Fin n)) (σ : {i : Fin n // i ∉ S} → Bool) :
    modDegree m (restrictFun f S σ) ≤ modDegree m f := by
  change BitString.totalDegree (fun y => bitVal (ZMod m) (f (extendRestriction S σ y))) ≤
    modDegree m f
  rw [BitString.totalDegree_le_iff_mem_lowDegree]
  refine comp_mem_lowDegree (R := ZMod m) (φ := extendRestriction S σ) (fun i => ?_)
    (mem_lowDegree_totalDegree (fun x => bitVal (ZMod m) (f x)))
  unfold extendRestriction
  split_ifs with hi
  · exact bitVal_mem_lowDegree ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)
  · exact const_mem_lowDegree 1 (bitVal (ZMod m) (σ ⟨i, hi⟩))

/-! ### Definition 2.6 & Theorem 2.7: Simon's sensitivity lower bound -/

/-- **Theorem 2.7** (Simon 1982): Every non-degenerate Boolean function on `n ≥ 2` bits satisfies
`s(f) ≥ (1/2) log₂ n - (1/2) log₂ log₂ n + 1/2`. -/
theorem simon_sensitivity_lower_bound {n : ℕ} (hn : 2 ≤ n) (f : BooleanFunction n)
    (hf : IsNonDegenerate f) :
    (1 / 2 : ℝ) * Real.logb 2 n - (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 n) + 1 / 2 ≤
      (sensitivity f : ℝ) := by
  have hs_pos : 0 < sensitivity f := by
    obtain ⟨x, hx⟩ := hf ⟨0, by omega⟩
    have h1 : 1 ≤ sensitivityAt f x := by
      simpa using card_le_sensitivityAt (S := {⟨0, by omega⟩}) (by simp [hx])
    exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (sensitivityAt_le_sensitivity f x))
  have hs_real_pos : (0 : ℝ) < (sensitivity f : ℝ) := by exact_mod_cast hs_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_ge_one : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
    norm_num
    exact_mod_cast hn
  have hlogn_pos : (0 : ℝ) < Real.logb 2 n := lt_of_lt_of_le zero_lt_one hlogn_ge_one
  have hcard : n ≤ sensitivity f * 4 ^ sensitivity f := by
    have hrel := card_relevant_le_sensitivity_mul_four_pow f
    have hall : ({i : Fin n | ∃ x, IsSensitiveCoord f x i} : Finset (Fin n)) = Finset.univ := by
      ext i; simp [hf i]
    rw [hall, Finset.card_univ, Fintype.card_fin] at hrel
    exact hrel
  have hcard_real : (n : ℝ) ≤ (sensitivity f : ℝ) * (4 : ℝ) ^ sensitivity f := by
    exact_mod_cast hcard
  have hlog_bound : Real.logb 2 n ≤ Real.logb 2 (sensitivity f) + 2 * (sensitivity f : ℝ) := by
    have h1 : Real.logb 2 n ≤ Real.logb 2 ((sensitivity f : ℝ) * (4 : ℝ) ^ sensitivity f) :=
      Real.logb_le_logb_of_le (by norm_num) hn_pos hcard_real
    have h4 : (4 : ℝ) ^ sensitivity f = (2 : ℝ) ^ (2 * sensitivity f) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4, Real.logb_mul hs_real_pos.ne' (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
    push_cast at h1
    linarith
  by_cases hsmall : (sensitivity f : ℝ) ≤ (1 / 2 : ℝ) * Real.logb 2 n
  · have hlog_s : Real.logb 2 (sensitivity f) ≤ Real.logb 2 ((1 / 2 : ℝ) * Real.logb 2 n) :=
      Real.logb_le_logb_of_le (by norm_num) hs_real_pos hsmall
    have hhalf : Real.logb 2 ((1 / 2 : ℝ) * Real.logb 2 n) = Real.logb 2 (Real.logb 2 n) - 1 := by
      rw [Real.logb_mul (by norm_num) hlogn_pos.ne', one_div, Real.logb_inv,
        Real.logb_self_eq_one (by norm_num)]
      ring
    linarith
  · push Not at hsmall
    by_cases hn4 : 4 ≤ n
    · have hlogn_ge_two : (2 : ℝ) ≤ Real.logb 2 n := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
        norm_num
        exact_mod_cast hn4
      have hloglog_ge_one : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hlogn_pos]
        simpa using hlogn_ge_two
      linarith
    · have hs1 : (1 : ℝ) ≤ (sensitivity f : ℝ) := by exact_mod_cast hs_pos
      have hn_cases : n = 2 ∨ n = 3 := by omega
      rcases hn_cases with rfl | rfl
      · have h1 : Real.logb 2 (2 : ℕ) = 1 := by
          norm_num
        rw [h1, Real.logb_one]
        linarith
      · have h3_gt : (3 / 2 : ℝ) < Real.logb 2 (3 : ℝ) := by
          rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
          have hpow : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < ((3 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
          nlinarith
        have h3_lt : Real.logb 2 (3 : ℝ) < 2 := by
          rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
          norm_num
        have hlog_lt : Real.logb 2 (3 / 2 : ℝ) < Real.logb 2 (Real.logb 2 (3 : ℝ)) :=
          Real.logb_lt_logb (by norm_num) (by norm_num) h3_gt
        have h32 : Real.logb 2 (3 / 2 : ℝ) = Real.logb 2 (3 : ℝ) - 1 := by
          rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
        have hcast3 : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
        rw [hcast3]
        linarith

/-! ### Periodicity, base-`m` period (Definition 2.8), `MOD`, and `NAE` -/

/-- A function `F : ℕ → Bool` is `ℓ`-periodic on `{0, ..., n}` if `F a = F b` whenever
`a, b ≤ n` and `ℓ ∣ (a - b)`. -/
@[expose] def IsPeriodicOn (n : ℕ) (F : ℕ → Bool) (ℓ : ℕ) : Prop :=
  ∀ a b, a ≤ n → b ≤ n → (ℓ : ℤ) ∣ (a : ℤ) - b → F a = F b

/-- A symmetric Boolean function `f` is `ℓ`-periodic if its univariate version is `ℓ`-periodic
on `{0, ..., n}`. -/
@[expose] def IsPeriodic {n : ℕ} (f : BooleanFunction n) (ℓ : ℕ) : Prop :=
  IsPeriodicOn n (univariate f) ℓ

lemma isPeriodicOn_iff_step {n ℓ : ℕ} (hℓ : 0 < ℓ) {F : ℕ → Bool} :
    IsPeriodicOn n F ℓ ↔ ∀ a, a + ℓ ≤ n → F a = F (a + ℓ) := by
  constructor
  · intro h a ha
    exact h a (a + ℓ) (by omega) ha ⟨-1, by omega⟩
  · intro h a b ha hb hdvd
    have hstep : ∀ k a, a + k * ℓ ≤ n → F a = F (a + k * ℓ) := by
      intro k
      induction k with
      | zero => intro a _; simp
      | succ k ih =>
        intro a ha'
        have h1 : F a = F (a + k * ℓ) := ih a (by nlinarith)
        have h2 : F (a + k * ℓ) = F (a + k * ℓ + ℓ) := h (a + k * ℓ) (by nlinarith)
        simpa [Nat.succ_mul, Nat.add_assoc] using h1.trans h2
    obtain ⟨k, hk⟩ := hdvd
    rcases le_total a b with hab | hba
    · have hk_le : k ≤ 0 := by nlinarith
      set m := (-k).toNat
      have hmZ : (m : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have hba' : b = a + m * ℓ := by
        have hZ : (b : ℤ) = (a : ℤ) + (m : ℤ) * (ℓ : ℤ) := by
          rw [hmZ]; linarith
        exact_mod_cast hZ
      rw [hba']
      exact hstep m a (by omega)
    · have hk_ge : 0 ≤ k := by nlinarith
      set m := k.toNat
      have hmZ : (m : ℤ) = k := Int.toNat_of_nonneg hk_ge
      have hab' : a = b + m * ℓ := by
        have hZ : (a : ℤ) = (b : ℤ) + (m : ℤ) * (ℓ : ℤ) := by
          rw [hmZ]; linarith
        exact_mod_cast hZ
      rw [hab']
      exact (hstep m b (by omega)).symm

lemma isPeriodicOn_of_gt {n ℓ : ℕ} (hℓ : n < ℓ) (F : ℕ → Bool) : IsPeriodicOn n F ℓ := by
  intro a b ha hb ⟨k, hk⟩
  have hk0 : k = 0 := by nlinarith
  have habZ : (a : ℤ) = (b : ℤ) := by rw [hk0, mul_zero] at hk; linarith
  have hab : a = b := by exact_mod_cast habZ
  rw [hab]

lemma isPeriodicOn_of_dvd {n ℓ₁ ℓ₂ : ℕ} (hdvd : ℓ₁ ∣ ℓ₂) {F : ℕ → Bool}
    (h : IsPeriodicOn n F ℓ₁) : IsPeriodicOn n F ℓ₂ :=
  fun a b ha hb hdiv => h a b ha hb ((Int.ofNat_dvd.mpr hdvd).trans hdiv)

lemma isPeriodicOn_one_iff {n : ℕ} {F : ℕ → Bool} :
    IsPeriodicOn n F 1 ↔ ∀ a b, a ≤ n → b ≤ n → F a = F b := by
  constructor
  · intro h a b ha hb; exact h a b ha hb (one_dvd _)
  · intro h a b ha hb _; exact h a b ha hb

/-- **Definition 2.8 (Base-`m` period)**: the minimum power of `m` for which `f` is periodic. -/
noncomputable def basePeriod (m : ℕ) {n : ℕ} (f : BooleanFunction n) : ℕ :=
  m ^ sInf {t : ℕ | IsPeriodic f (m ^ t)}

lemma exists_pow_isPeriodic {m n : ℕ} (hm : 2 ≤ m) (f : BooleanFunction n) :
    ∃ t : ℕ, IsPeriodic f (m ^ t) := by
  refine ⟨n + 1, isPeriodicOn_of_gt ?_ _⟩
  calc n < n + 1 := Nat.lt_succ_self n
    _ < 2 ^ (n + 1) := Nat.lt_two_pow_self
    _ ≤ m ^ (n + 1) := Nat.pow_le_pow_left hm _

lemma isPeriodic_basePeriod {m n : ℕ} (hm : 2 ≤ m) (f : BooleanFunction n) :
    IsPeriodic f (basePeriod m f) :=
  Nat.sInf_mem (s := {t : ℕ | IsPeriodic f (m ^ t)}) (exists_pow_isPeriodic hm f)

lemma basePeriod_eq_pow {m n : ℕ} (hm : 2 ≤ m) (f : BooleanFunction n) :
    ∃ t : ℕ, basePeriod m f = m ^ t ∧ IsPeriodic f (m ^ t) ∧
      ∀ s < t, ¬IsPeriodic f (m ^ s) := by
  set t := sInf {t : ℕ | IsPeriodic f (m ^ t)}
  refine ⟨t, rfl, Nat.sInf_mem (s := {t : ℕ | IsPeriodic f (m ^ t)}) (exists_pow_isPeriodic hm f),
    fun s hs => ?_⟩
  exact fun h => absurd (Nat.sInf_le h) (not_le_of_gt hs)

lemma basePeriod_le_pow {m n t : ℕ} (hm : 2 ≤ m) {f : BooleanFunction n}
    (hf : IsPeriodic f (m ^ t)) : basePeriod m f ≤ m ^ t :=
  Nat.pow_le_pow_right (by omega) (Nat.sInf_le hf)

lemma basePeriod_eq_one_iff {m n : ℕ} (hm : 2 ≤ m) {f : BooleanFunction n}
    (hfs : IsSymmetric f) : basePeriod m f = 1 ↔ ¬IsNonTrivial f := by
  rw [hfs.isNonTrivial_iff_univariate]
  push Not
  constructor
  · intro h1 a b ha hb
    have hper : IsPeriodic f 1 := by
      have := isPeriodic_basePeriod hm f
      rwa [h1] at this
    exact isPeriodicOn_one_iff.mp hper a b ha hb
  · intro hconst
    have h0 : IsPeriodic f (m ^ 0) := by
      rw [pow_zero]
      exact isPeriodicOn_one_iff.mpr hconst
    have hle : sInf {t : ℕ | IsPeriodic f (m ^ t)} ≤ 0 := Nat.sInf_le h0
    simp [basePeriod, Nat.eq_zero_of_le_zero hle]

/-- Weight modular function `MOD_n^{c, m}(x) = [|x| ≡ c (mod m)]` (Section 2.3). -/
@[expose] def modFun (n c m : ℕ) : BooleanFunction n :=
  fun x => decide (weight x % m = c % m)

lemma isSymmetric_modFun (n c m : ℕ) : IsSymmetric (modFun n c m) :=
  fun _ _ h => by simp [modFun, h]

lemma univariate_modFun {n c m t : ℕ} (ht : t ≤ n) :
    univariate (modFun n c m) t = decide (t % m = c % m) := by
  simp [univariate, modFun, weight_canonBitString ht]

lemma isPeriodic_modFun (n c m : ℕ) : IsPeriodic (modFun n c m) m := by
  intro a b ha hb hdvd
  rw [univariate_modFun ha, univariate_modFun hb]
  have hmod : a % m = b % m := by
    have hz : (b : ℤ) % (m : ℤ) = (a : ℤ) % (m : ℤ) :=
      Int.modEq_iff_dvd.mpr hdvd
    exact_mod_cast hz.symm
  simp [hmod]

/-- Not-all-equal function `NAE_n(x) = [∃ i j, x_i ≠ x_j]` (Section 2.2). -/
@[expose] def naeFun (n : ℕ) : BooleanFunction n :=
  fun x => decide (∃ i j : Fin n, x i ≠ x j)

lemma isSymmetric_naeFun (n : ℕ) : IsSymmetric (naeFun n) := by
  intro x y hxy
  have hiff : ∀ z : BitString n, (∃ i j : Fin n, z i ≠ z j) ↔ 0 < weight z ∧ weight z < n := by
    intro z
    constructor
    · rintro ⟨i, j, hij⟩
      cases hzi : z i <;> cases hzj : z j
      · exact absurd (hzi.trans hzj.symm) hij
      · refine ⟨Finset.card_pos.mpr ⟨j, by simp [hzj]⟩, ?_⟩
        calc weight z < Fintype.card (Fin n) :=
              Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => by
                have := Finset.mem_filter.mp (h ▸ Finset.mem_univ i)
                simp [hzi] at this)
          _ = n := Fintype.card_fin n
      · refine ⟨Finset.card_pos.mpr ⟨i, by simp [hzi]⟩, ?_⟩
        calc weight z < Fintype.card (Fin n) :=
              Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => by
                have := Finset.mem_filter.mp (h ▸ Finset.mem_univ j)
                simp [hzj] at this)
          _ = n := Fintype.card_fin n
      · exact absurd (hzi.trans hzj.symm) hij
    · rintro ⟨hpos, hlt⟩
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      have hne_univ : ({k : Fin n | z k = true} : Finset (Fin n)) ≠ Finset.univ := by
        intro h
        have := congrArg Finset.card h
        simp [weight] at hlt this
        omega
      obtain ⟨j, hj⟩ : ∃ j : Fin n, z j ≠ true := by
        by_contra hall; push Not at hall
        exact hne_univ (Finset.eq_univ_of_forall fun k => by simp [hall k])
      exact ⟨i, j, by rw [(Finset.mem_filter.mp hi).2]; exact hj.symm⟩
  simp [naeFun, hiff, hxy]

lemma univariate_naeFun {n t : ℕ} (ht : t ≤ n) :
    univariate (naeFun n) t = decide (0 < t ∧ t < n) := by
  unfold univariate naeFun
  refine decide_eq_decide.mpr ?_
  constructor
  · rintro ⟨i, j, hij⟩
    simp only [canonBitString] at hij
    by_cases hi : i.val < t <;> by_cases hj : j.val < t <;> simp_all <;> omega
  · rintro ⟨h0, htn⟩
    exact ⟨⟨0, by omega⟩, ⟨t, htn⟩, by simp [canonBitString, h0]⟩

/-- Section 2.2 example: `π_3(NAE_3) = 3`. -/
theorem basePeriod_three_naeFun_three : basePeriod 3 (naeFun 3) = 3 := by
  have h1 : IsPeriodic (naeFun 3) (3 ^ 1) := by
    unfold IsPeriodic
    rw [isPeriodicOn_iff_step (by norm_num)]
    intro a ha
    have ha0 : a = 0 := by omega
    subst ha0
    simp [univariate_naeFun]
  have h0 : ¬IsPeriodic (naeFun 3) (3 ^ 0) := by
    intro h
    have := isPeriodicOn_one_iff.mp h 0 1 (by omega) (by omega)
    simp [univariate_naeFun] at this
  have hs : sInf {t : ℕ | IsPeriodic (naeFun 3) (3 ^ t)} = 1 := by
    refine le_antisymm (Nat.sInf_le h1) ?_
    by_contra hlt
    have h0' : sInf {t : ℕ | IsPeriodic (naeFun 3) (3 ^ t)} = 0 := by omega
    have hmem := Nat.sInf_mem (s := {t : ℕ | IsPeriodic (naeFun 3) (3 ^ t)})
      (exists_pow_isPeriodic (m := 3) (by norm_num) (naeFun 3))
    rw [h0'] at hmem
    exact h0 hmem
  simp [basePeriod, hs]

/-- Section 2.2 example: `π_3(NAE_4) = 9`. -/
theorem basePeriod_three_naeFun_four : basePeriod 3 (naeFun 4) = 9 := by
  have h2 : IsPeriodic (naeFun 4) (3 ^ 2) := isPeriodicOn_of_gt (by norm_num) _
  have h1 : ¬IsPeriodic (naeFun 4) (3 ^ 1) := by
    intro h
    have := (isPeriodicOn_iff_step (by norm_num)).mp h 0 (by omega)
    simp [univariate_naeFun] at this
  have h0 : ¬IsPeriodic (naeFun 4) (3 ^ 0) := by
    intro h
    have := isPeriodicOn_one_iff.mp h 0 1 (by omega) (by omega)
    simp [univariate_naeFun] at this
  have hs : sInf {t : ℕ | IsPeriodic (naeFun 4) (3 ^ t)} = 2 := by
    refine le_antisymm (Nat.sInf_le h2) ?_
    by_contra hlt
    have hmem := Nat.sInf_mem (s := {t : ℕ | IsPeriodic (naeFun 4) (3 ^ t)})
      (exists_pow_isPeriodic (m := 3) (by norm_num) (naeFun 4))
    have hcases : sInf {t : ℕ | IsPeriodic (naeFun 4) (3 ^ t)} = 0 ∨
        sInf {t : ℕ | IsPeriodic (naeFun 4) (3 ^ t)} = 1 := by omega
    rcases hcases with h' | h' <;> rw [h'] at hmem
    · exact h0 hmem
    · exact h1 hmem
  simp [basePeriod, hs]

/-! ### Semantic characterization lemmas -/

lemma flipSet_apply {n : ℕ} (x : BitString n) (S : Finset (Fin n)) (i : Fin n) :
    flipSet x S i = if i ∈ S then !x i else x i := rfl

lemma canonBitString_apply (n t : ℕ) (i : Fin n) :
    canonBitString n t i = decide (i.val < t) := rfl

lemma univariate_eq {n : ℕ} (f : BooleanFunction n) (t : ℕ) :
    univariate f t = f (canonBitString n t) := rfl

lemma mobiusCoeff_eq (R : Type*) [CommRing R] {n : ℕ} (f : BooleanFunction n)
    (S : Finset (Fin n)) :
    mobiusCoeff R f S =
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) •
        bitVal R (f (fun i => decide (i ∈ T))) := by
  classical
  unfold mobiusCoeff subsetMobius
  rfl

lemma extendRestriction_of_mem {n : ℕ} (S : Finset (Fin n))
    (σ : {i : Fin n // i ∉ S} → Bool) (y : BitString S.card) {i : Fin n} (hi : i ∈ S) :
    extendRestriction S σ y i = y ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) := by
  simp [extendRestriction, hi]

lemma extendRestriction_of_notMem {n : ℕ} (S : Finset (Fin n))
    (σ : {i : Fin n // i ∉ S} → Bool) (y : BitString S.card) {i : Fin n} (hi : i ∉ S) :
    extendRestriction S σ y i = σ ⟨i, hi⟩ := by
  simp [extendRestriction, hi]

lemma restrictFun_apply {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n))
    (σ : {i : Fin n // i ∉ S} → Bool) (y : BitString S.card) :
    restrictFun f S σ y = f (extendRestriction S σ y) := rfl

lemma modFun_apply (n c m : ℕ) (x : BitString n) :
    modFun n c m x = decide (weight x % m = c % m) := rfl

lemma isSensitiveCoord_iff {n : ℕ} (f : BooleanFunction n) (x : BitString n) (i : Fin n) :
    IsSensitiveCoord f x i ↔ f (Function.update x i (!x i)) ≠ f x := Iff.rfl

end Papers.lipics_icalp_2020_100
