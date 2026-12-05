module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjie Lv, Xian Lian, Ruihu Li, Hanxu Hou,
   "Additive Conjucyclic Codes over $\F_{q^2}$: Trace Correspondence and Applications to Quantum
   Codes", arXiv:2007.03963v3, https://arxiv.org/abs/2007.03963. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.Hull
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.CharP.Algebra

/-!
# Foundations for $\mathbb{F}_q$-Linear Conjucyclic Codes over $\mathbb{F}_{q^2}$

Core definitions and foundational lemmas for $\mathbb{F}_q$-linear additive conjucyclic codes
over a quadratic finite-field extension $\mathbb{F}_{q^2}/\mathbb{F}_q$, following Section 2
and the basic setup of Sections 3–4 of `arXiv:2007.03963v3`
(compiled manuscript title: *Additive Conjucyclic Codes over $\F_{q^2}$: A Trace Correspondence and
Quantum Error-Correction*, `Template-AIMS_Mathematics.tex`).

## Main declarations

* `conj`: the Frobenius conjugation $\bar{\alpha} = \alpha^q$ in
  $\mathrm{Gal}(\mathbb{F}_{q^2}/\mathbb{F}_q)$.
* `conjucyclicShift`: the right conjucyclic shift operator
  $T(c_0, \dots, c_{n-1}) = (\bar{c}_{n-1}, c_0, \dots, c_{n-2})$.
* `IsConjucyclicCode`: predicate asserting that an $\mathbb{F}_q$-linear code is closed under $T$
  (Definition 2.2).
* `alternatingInner`, `alternatingInner_skew`, `alternatingInner_self`,
  `alternatingInner_nondegenerate`, and `alternatingDual`: the $\mathbb{F}_q$-valued alternating
  inner product $\langle u, v \rangle_{a,\beta} = (\bar{\beta}^2 - \beta^2)
  \sum_{i}(u_i\bar{v}_i - \bar{u}_i v_i)$ (Equation (4.1), Proposition 4.1) and
  $\mathscr{C}^{\perp_{a,\beta}}$ (Definition 4.4).
* `traceEuclideanDual`: the trace-Euclidean dual $\mathscr{C}^{\mathrm{Tr}}$ over
  $\mathbb{F}_{q^2}^n$ (Remark 4.11).
* `isAdditiveGeneratorMatrix`: predicate for an $\mathbb{F}_q$-basis generator matrix of an
  additive code over $\mathbb{F}_{q^2}$ (Definition 3.8).
* `largestSubfieldCyclicSubcode`: supplementary formalization (from an earlier preprint draft,
  omitted in `v3`) of the largest $q$-ary cyclic code $\mathcal{H}(\mathscr{C})$ contained in an
  additive conjucyclic code $\mathscr{C}$.

## Source correspondence

* Definitions 2.1–2.2 (`Template-AIMS_Mathematics.tex`, lines 124–146)
* Definition 3.8 (`Template-AIMS_Mathematics.tex`, lines 407–409)
* Proposition 4.1 & Equation (4.1) (`Template-AIMS_Mathematics.tex`, lines 497–538)
* Remark 4.2 (`Template-AIMS_Mathematics.tex`, lines 540–551)
* Definition 4.4 (`Template-AIMS_Mathematics.tex`, lines 579–585)
* Remark 4.11 (`Template-AIMS_Mathematics.tex`, lines 694–704)
-/

public section

namespace Papers.arxiv_2007_03963

open TauCeti

/-! ### Quadratic finite-field conjugation and trace identities -/

section Conjugation

/-- The Frobenius conjugation $\bar{\alpha} = \alpha^q$ in
$\mathrm{Gal}(\mathbb{F}_{q^2}/\mathbb{F}_q)$, where $q = |\mathbb{F}_q|$. -/
noncomputable def conj (Fq Fq2 : Type*) [Field Fq] [Fintype Fq] [Field Fq2] [Fintype Fq2]
    [Algebra Fq Fq2] : Fq2 ≃ₐ[Fq] Fq2 :=
  FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fq2

/-- Evaluation of `conj Fq Fq2` as the $q$-th power map. -/
@[simp]
theorem conj_apply {Fq Fq2 : Type*} [Field Fq] [Fintype Fq] [Field Fq2] [Fintype Fq2]
    [Algebra Fq Fq2] (x : Fq2) : conj Fq Fq2 x = x ^ Fintype.card Fq :=
  FiniteField.coe_frobeniusAlgEquivOfAlgebraic Fq Fq2 ▸ rfl

/-- Conjugation fixes elements embedded from the base field $\mathbb{F}_q$. -/
theorem conj_algebraMap {Fq Fq2 : Type*} [Field Fq] [Fintype Fq] [Field Fq2] [Fintype Fq2]
    [Algebra Fq Fq2] (c : Fq) : conj Fq Fq2 (algebraMap Fq Fq2 c) = algebraMap Fq Fq2 c :=
  (conj Fq Fq2).commutes c

/-- Conjugation is an involution when $[\mathbb{F}_{q^2} : \mathbb{F}_q] = 2$. -/
theorem conj_conj {Fq Fq2 : Type*} [Field Fq] [Fintype Fq] [Field Fq2] [Fintype Fq2]
    [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) (x : Fq2) :
    conj Fq Fq2 (conj Fq Fq2 x) = x := by
  have hord : orderOf (conj Fq Fq2) = 2 := by
    rw [conj, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hq2]
  have hpow : (conj Fq Fq2) ^ 2 = 1 := hord ▸ pow_orderOf_eq_one _
  exact DFunLike.congr_fun hpow x

/-- The field trace $\mathrm{Tr}_{\mathbb{F}_{q^2}/\mathbb{F}_q}(x)$ embeds as $x + \bar{x}$ when
$[\mathbb{F}_{q^2} : \mathbb{F}_q] = 2$. -/
@[simp]
theorem algebraMap_trace {Fq Fq2 : Type*} [Field Fq] [Fintype Fq] [Field Fq2] [Fintype Fq2]
    [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) (x : Fq2) :
    algebraMap Fq Fq2 (Algebra.trace Fq Fq2 x) = x + conj Fq Fq2 x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hq2, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.card_eq_fintype_card, pow_zero, pow_one, ← conj_apply]

/-- Conjugation preserves the field trace $\mathrm{Tr}_{\mathbb{F}_{q^2}/\mathbb{F}_q}$. -/
theorem trace_conj {Fq Fq2 : Type*} [Field Fq] [Fintype Fq] [Field Fq2] [Fintype Fq2]
    [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) (x : Fq2) :
    Algebra.trace Fq Fq2 (conj Fq Fq2 x) = Algebra.trace Fq Fq2 x := by
  apply (algebraMap Fq Fq2).injective
  rw [algebraMap_trace hq2, algebraMap_trace hq2, conj_conj hq2, add_comm]

/-- An element $x \in \mathbb{F}_{q^2}$ lies in $\mathbb{F}_q$ if and only if $\bar{x} = x$. -/
theorem mem_range_algebraMap_iff_conj_eq {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (x : Fq2) :
    x ∈ Set.range (algebraMap Fq Fq2) ↔ conj Fq Fq2 x = x := by
  classical
  constructor
  · rintro ⟨c, rfl⟩
    exact conj_algebraMap c
  · intro hx
    have hpow : x ^ Fintype.card Fq = x := by simpa [conj_apply] using hx
    have hne : (Polynomial.X ^ Fintype.card Fq - Polynomial.X : Polynomial Fq2) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial Fq2 ↦ p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one,
        Polynomial.coeff_zero] at hc
      split_ifs at hc with h1
      · have := Fintype.one_lt_card (α := Fq); omega
      · norm_num at hc
    have hmem : x ∈ (Polynomial.X ^ Fintype.card Fq - Polynomial.X : Polynomial Fq2).roots := by
      rw [Polynomial.mem_roots hne]
      simp [hpow]
    have hsub : ((Finset.univ.image (algebraMap Fq Fq2)).val) ≤
        (Polynomial.X ^ Fintype.card Fq - Polynomial.X : Polynomial Fq2).roots := by
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a ∈ Finset.univ.image (algebraMap Fq Fq2)
      · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) ha, Nat.succ_le_iff,
          Multiset.count_pos, Polynomial.mem_roots hne]
        rcases Finset.mem_image.mp ha with ⟨c, _, rfl⟩
        simp [← map_pow, FiniteField.pow_card]
      · have h0 : Multiset.count a (Finset.univ.image (algebraMap Fq Fq2)).val = 0 :=
          Multiset.count_eq_zero.mpr ha
        rw [h0]
        exact Nat.zero_le _
    have hcard_le : (Polynomial.X ^ Fintype.card Fq - Polynomial.X : Polynomial Fq2).roots.card ≤
        Fintype.card Fq := by
      have hdeg : (Polynomial.X ^ Fintype.card Fq - Polynomial.X : Polynomial Fq2).natDegree =
          Fintype.card Fq := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · simp
        · simp [Fintype.one_lt_card]
      exact (Polynomial.card_roots' _).trans_eq hdeg
    have hcard_img : ((Finset.univ.image (algebraMap Fq Fq2)).val).card = Fintype.card Fq := by
      rw [Finset.card_val, Finset.card_image_of_injective _ (algebraMap Fq Fq2).injective,
        Finset.card_univ]
    have heq : (Finset.univ.image (algebraMap Fq Fq2)).val =
        (Polynomial.X ^ Fintype.card Fq - Polynomial.X : Polynomial Fq2).roots :=
      Multiset.eq_of_le_of_card_le hsub (hcard_img ▸ hcard_le)
    rw [← heq, Finset.mem_val, Finset.mem_image] at hmem
    rcases hmem with ⟨c, _, rfl⟩
    exact ⟨c, rfl⟩

/-- If $y \in \mathbb{F}_{q^2}$ satisfies $\bar{y} = y$, there exists $c \in \mathbb{F}_q$ with
$\mathrm{algebraMap}(c) = y$. -/
theorem exists_algebraMap_eq_of_conj_eq {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] {y : Fq2} (hy : conj Fq Fq2 y = y) :
    ∃ c : Fq, algebraMap Fq Fq2 c = y :=
  (mem_range_algebraMap_iff_conj_eq y).mpr hy

private lemma card_sq_of_finrank_two {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) :
    Fintype.card Fq2 = Fintype.card Fq ^ 2 := by
  rw [Module.card_eq_pow_finrank (K := Fq) (V := Fq2), hq2]

/-! ### Non-degeneracy lemmas for a primitive element $\beta \in \mathbb{F}_{q^2}$ -/

section PrimitiveElement

/-- A primitive element $\beta$ of $\mathbb{F}_{q^2}$ is nonzero. -/
theorem primitive_ne_zero {Fq2 : Type*} [Field Fq2] [Fintype Fq2] {β : Fq2}
    (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) : β ≠ 0 := by
  have hpos : 0 < Fintype.card Fq2 - 1 := by
    have : 1 < Fintype.card Fq2 := Fintype.one_lt_card
    omega
  exact hβ.ne_zero (Nat.ne_of_gt hpos)

/-- $\beta^{q-1} \neq 1$ for a primitive element $\beta \in \mathbb{F}_{q^2}$. -/
theorem primitive_pow_q_sub_one_ne_one {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) :
    β ^ (Fintype.card Fq - 1) ≠ 1 := by
  intro h
  have hdvd : Fintype.card Fq2 - 1 ∣ Fintype.card Fq - 1 := hβ.dvd_of_pow_eq_one _ h
  have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hq2_card : Fintype.card Fq2 = Fintype.card Fq ^ 2 := card_sq_of_finrank_two hq2
  have hle : Fintype.card Fq2 - 1 ≤ Fintype.card Fq - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hq) hdvd
  rw [hq2_card] at hle
  have h1 : 1 ≤ Fintype.card Fq ^ 2 := Nat.one_le_pow 2 _ (Nat.le_of_lt hq)
  zify [Nat.le_of_lt hq, h1] at hle hq
  nlinarith

/-- $\beta^{2(q-1)} \neq 1$ for a primitive element $\beta \in \mathbb{F}_{q^2}$. -/
theorem primitive_pow_two_mul_q_sub_one_ne_one {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) :
    β ^ (2 * (Fintype.card Fq - 1)) ≠ 1 := by
  intro h
  have hdvd : Fintype.card Fq2 - 1 ∣ 2 * (Fintype.card Fq - 1) := hβ.dvd_of_pow_eq_one _ h
  have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hq2_card : Fintype.card Fq2 = Fintype.card Fq ^ 2 := card_sq_of_finrank_two hq2
  have hle : Fintype.card Fq2 - 1 ≤ 2 * (Fintype.card Fq - 1) :=
    Nat.le_of_dvd (by omega) hdvd
  rw [hq2_card] at hle
  have h1 : 1 ≤ Fintype.card Fq ^ 2 := Nat.one_le_pow 2 _ (Nat.le_of_lt hq)
  zify [Nat.le_of_lt hq, h1] at hle hq
  nlinarith

/-- $\beta + \bar{\beta} \neq 0$ for a primitive element $\beta \in \mathbb{F}_{q^2}$. -/
theorem primitive_add_conj_ne_zero {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) :
    β + conj Fq Fq2 β ≠ 0 := by
  intro h
  have hβ0 : β ≠ 0 := primitive_ne_zero hβ
  have hq : 1 ≤ Fintype.card Fq := Fintype.card_pos
  have heq : β ^ Fintype.card Fq = -β := by
    have : β + β ^ Fintype.card Fq = 0 := by simpa [conj_apply] using h
    exact eq_neg_of_add_eq_zero_right this
  have h1 : β * β ^ (Fintype.card Fq - 1) = β * (-1) := by
    rw [← pow_succ', Nat.sub_add_cancel hq, heq]; ring
  have h2 : β ^ (Fintype.card Fq - 1) = -1 := mul_left_cancel₀ hβ0 h1
  apply primitive_pow_two_mul_q_sub_one_ne_one hq2 hβ
  rw [mul_comm, pow_mul, h2]
  norm_num

/-- $\beta - \bar{\beta} \neq 0$ for a primitive element $\beta \in \mathbb{F}_{q^2}$. -/
theorem primitive_sub_conj_ne_zero {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) :
    β - conj Fq Fq2 β ≠ 0 := by
  intro h
  have hβ0 : β ≠ 0 := primitive_ne_zero hβ
  have hq : 1 ≤ Fintype.card Fq := Fintype.card_pos
  have heq : β ^ Fintype.card Fq = β := by
    have h0 : β - β ^ Fintype.card Fq = 0 := by simpa [conj_apply] using h
    exact (sub_eq_zero.mp h0).symm
  have h1 : β * β ^ (Fintype.card Fq - 1) = β * 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hq, heq, mul_one]
  exact primitive_pow_q_sub_one_ne_one hq2 hβ (mul_left_cancel₀ hβ0 h1)

/-- $\beta - \beta^{2q - 1} \neq 0$ for a primitive element $\beta \in \mathbb{F}_{q^2}$. -/
theorem primitive_sub_pow_two_mul_q_sub_one_ne_zero {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) :
    β - β ^ (2 * Fintype.card Fq - 1) ≠ 0 := by
  intro h
  have hβ0 : β ≠ 0 := primitive_ne_zero hβ
  have hq : 1 ≤ Fintype.card Fq := Fintype.card_pos
  have hsplit : β ^ (2 * Fintype.card Fq - 1) = β * β ^ (2 * (Fintype.card Fq - 1)) := by
    rw [← pow_succ', show 2 * (Fintype.card Fq - 1) + 1 = 2 * Fintype.card Fq - 1 by omega]
  have heq : β * 1 = β * β ^ (2 * (Fintype.card Fq - 1)) := by
    rw [mul_one, ← hsplit]
    exact sub_eq_zero.mp h
  exact primitive_pow_two_mul_q_sub_one_ne_one hq2 hβ (mul_left_cancel₀ hβ0 heq).symm

/-- $\bar{\beta}^2 - \beta^2 \neq 0$ for a primitive element $\beta \in \mathbb{F}_{q^2}$. -/
theorem conj_sq_sub_primitive_sq_ne_zero {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) :
    conj Fq Fq2 β ^ 2 - β ^ 2 ≠ 0 := by
  have hfact : conj Fq Fq2 β ^ 2 - β ^ 2 = -(β + conj Fq Fq2 β) * (β - conj Fq Fq2 β) := by ring
  rw [hfact]
  exact mul_ne_zero (neg_ne_zero.mpr (primitive_add_conj_ne_zero hq2 hβ))
    (primitive_sub_conj_ne_zero hq2 hβ)

/-- $\mathrm{Tr}_{\mathbb{F}_{q^2}/\mathbb{F}_q}(\beta) \neq 0$ for a primitive element
$\beta \in \mathbb{F}_{q^2}$. -/
theorem trace_primitive_ne_zero {Fq Fq2 : Type*} [Field Fq] [Finite Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) :
    Algebra.trace Fq Fq2 β ≠ 0 := by
  let _ := Fintype.ofFinite Fq
  intro h
  have h0 : algebraMap Fq Fq2 (Algebra.trace Fq Fq2 β) = 0 := by simp [h]
  rw [algebraMap_trace hq2] at h0
  exact primitive_add_conj_ne_zero hq2 hβ h0

end PrimitiveElement

end Conjugation

/-! ### Conjucyclic shift and additive conjucyclic codes (Definition 2.2) -/

section Conjucyclic

/-- The right conjucyclic shift operator $T : \mathbb{F}_{q^2}^n \to \mathbb{F}_{q^2}^n$ sending
$(c_0, c_1, \dots, c_{n-1}) \mapsto (\bar{c}_{n-1}, c_0, \dots, c_{n-2})$. -/
noncomputable def conjucyclicShift (Fq Fq2 : Type*) [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (n : ℕ) :
    (Fin n → Fq2) →ₗ[Fq] (Fin n → Fq2) where
  toFun v i :=
    if (i : ℕ) = 0 then
      conj Fq Fq2 (v ((cyclicShiftPerm n).symm i))
    else
      v ((cyclicShiftPerm n).symm i)
  map_add' u v := by
    ext i
    simp only [Pi.add_apply, map_add]
    split_ifs <;> rfl
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, Algebra.smul_def, map_mul, conj_algebraMap]
    split_ifs <;> rfl

/-- Coordinate evaluation of `conjucyclicShift`. -/
theorem conjucyclicShift_apply {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (n : ℕ) (v : Fin n → Fq2) (i : Fin n) :
    conjucyclicShift Fq Fq2 n v i =
      if (i : ℕ) = 0 then conj Fq Fq2 (v ((cyclicShiftPerm n).symm i))
      else v ((cyclicShiftPerm n).symm i) := by
  simp [conjucyclicShift]

/-- `conjucyclicShift` is injective. -/
theorem conjucyclicShift_injective {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (n : ℕ) :
    Function.Injective (conjucyclicShift Fq Fq2 n) := by
  intro u v h
  ext j
  have hi := congrFun h (cyclicShiftPerm n j)
  simp only [conjucyclicShift_apply, Equiv.symm_apply_apply] at hi
  split_ifs at hi
  · exact (conj Fq Fq2).injective hi
  · exact hi

/-- Action of `conjucyclicShift` on coordinate `0` of length `m + 1`. -/
@[simp]
theorem conjucyclicShift_apply_zero {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] {m : ℕ} (v : Fin (m + 1) → Fq2) :
    conjucyclicShift Fq Fq2 (m + 1) v 0 = conj Fq Fq2 (v (Fin.last m)) := by
  simp [conjucyclicShift]

/-- Action of `conjucyclicShift` on coordinate `i.succ` of length `m + 1`. -/
@[simp]
theorem conjucyclicShift_apply_succ {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] {m : ℕ} (v : Fin (m + 1) → Fq2) (i : Fin m) :
    conjucyclicShift Fq Fq2 (m + 1) v i.succ = v i.castSucc := by
  simp [conjucyclicShift]

/-- When $v_i \in \mathbb{F}_q$ for all $i$, `conjucyclicShift` agrees with `cyclicShift`
on the embedded vector. -/
theorem conjucyclicShift_comp_algebraMap {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (n : ℕ) (u : Fin n → Fq) :
    conjucyclicShift Fq Fq2 n (fun i ↦ algebraMap Fq Fq2 (u i)) =
      fun i ↦ algebraMap Fq Fq2 (cyclicShift Fq n u i) := by
  ext i
  simp only [conjucyclicShift, LinearMap.coe_mk, AddHom.coe_mk, cyclicShift_apply]
  split_ifs <;> simp

/-- An $\mathbb{F}_q$-linear additive code $\mathscr{C} \le \mathbb{F}_{q^2}^n$ is
**conjucyclic** if it is closed under the right conjucyclic shift $T$ (Definition 2.2). -/
def IsConjucyclicCode {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] {n : ℕ}
    (C : Submodule Fq (Fin n → Fq2)) : Prop :=
  ∀ v ∈ C, conjucyclicShift Fq Fq2 n v ∈ C

/-- Unfolding `IsConjucyclicCode`. -/
@[simp, grind =]
theorem isConjucyclicCode_iff {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] {n : ℕ} {C : Submodule Fq (Fin n → Fq2)} :
    IsConjucyclicCode C ↔ ∀ v ∈ C, conjucyclicShift Fq Fq2 n v ∈ C :=
  Iff.rfl

/-- `IsConjucyclicCode C` is equivalent to `C.map (conjucyclicShift Fq Fq2 n) ≤ C`. -/
theorem isConjucyclicCode_iff_map_le {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] {n : ℕ} {C : Submodule Fq (Fin n → Fq2)} :
    IsConjucyclicCode C ↔ C.map (conjucyclicShift Fq Fq2 n) ≤ C := by
  rw [Submodule.map_le_iff_le_comap]
  rfl

/-- `IsConjucyclicCode C` is equivalent to `C.map (conjucyclicShift Fq Fq2 n) = C`. -/
theorem isConjucyclicCode_iff_map_eq {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] {n : ℕ} {C : Submodule Fq (Fin n → Fq2)} :
    IsConjucyclicCode C ↔ C.map (conjucyclicShift Fq Fq2 n) = C := by
  rw [isConjucyclicCode_iff_map_le]
  refine ⟨fun hle ↦ Submodule.eq_of_le_of_finrank_eq hle ?_, fun heq ↦ heq.le⟩
  exact (LinearEquiv.ofInjectiveEndo (conjucyclicShift Fq Fq2 n)
    (conjucyclicShift_injective n)).finrank_map_eq C

/-- The zero code `⊥` is conjucyclic. -/
theorem isConjucyclicCode_bot {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (n : ℕ) :
    IsConjucyclicCode (⊥ : Submodule Fq (Fin n → Fq2)) := by
  intro v hv
  rw [Submodule.mem_bot] at hv ⊢
  simp [hv]

/-- The ambient space `⊤` is conjucyclic. -/
theorem isConjucyclicCode_top {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (n : ℕ) :
    IsConjucyclicCode (⊤ : Submodule Fq (Fin n → Fq2)) :=
  fun _ _ ↦ trivial

/-! ### Alternating inner product, alternating dual, and trace-Euclidean dual -/

private lemma alternatingInner_aux {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) (β : Fq2)
    {n : ℕ} (u v : Fin n → Fq2) :
    ∃ c : Fq, algebraMap Fq Fq2 c =
      (conj Fq Fq2 β ^ 2 - β ^ 2) *
        ∑ i : Fin n, (u i * conj Fq Fq2 (v i) - conj Fq Fq2 (u i) * v i) := by
  apply exists_algebraMap_eq_of_conj_eq
  simp only [map_mul, map_sub, map_pow, map_sum, conj_conj hq2]
  have hsum :
      (∑ x : Fin n, (conj Fq Fq2 (u x) * v x - u x * conj Fq Fq2 (v x))) =
        -∑ i : Fin n, (u i * conj Fq Fq2 (v i) - conj Fq Fq2 (u i) * v i) := by
    rw [← Finset.sum_neg_distrib]
    congr 1; ext i; ring
  rw [hsum]
  ring

/-- The $\mathbb{F}_q$-valued alternating inner product on $\mathbb{F}_{q^2}^n$:
$\langle u, v \rangle_a = (\bar{\beta}^2 - \beta^2)\sum_{i=0}^{n-1}(u_i\bar{v}_i - \bar{u}_i v_i)
\in \mathbb{F}_q$. -/
noncomputable def alternatingInner {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) (β : Fq2)
    {n : ℕ} (u v : Fin n → Fq2) : Fq :=
  Classical.choose (alternatingInner_aux hq2 β u v)

/-- Characterization of `alternatingInner` after embedding into $\mathbb{F}_{q^2}$. -/
@[simp]
theorem algebraMap_alternatingInner {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) (β : Fq2)
    {n : ℕ} (u v : Fin n → Fq2) :
    algebraMap Fq Fq2 (alternatingInner hq2 β u v) =
      (conj Fq Fq2 β ^ 2 - β ^ 2) *
        ∑ i : Fin n, (u i * conj Fq Fq2 (v i) - conj Fq Fq2 (u i) * v i) :=
  Classical.choose_spec (alternatingInner_aux hq2 β u v)

/-- Vanishing of `alternatingInner` in $\mathbb{F}_q$ is equivalent to vanishing of its
defining sum in $\mathbb{F}_{q^2}$. -/
theorem alternatingInner_eq_zero_iff {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) (β : Fq2)
    {n : ℕ} (u v : Fin n → Fq2) :
    alternatingInner hq2 β u v = 0 ↔
      (conj Fq Fq2 β ^ 2 - β ^ 2) *
        ∑ i : Fin n, (u i * conj Fq Fq2 (v i) - conj Fq Fq2 (u i) * v i) = 0 := by
  rw [← map_eq_zero_iff (algebraMap Fq Fq2) (algebraMap Fq Fq2).injective,
    algebraMap_alternatingInner]

/-- `alternatingInner` is additive in the left argument. -/
theorem alternatingInner_add_left {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) (β : Fq2)
    {n : ℕ} (u₁ u₂ v : Fin n → Fq2) :
    alternatingInner hq2 β (u₁ + u₂) v =
      alternatingInner hq2 β u₁ v + alternatingInner hq2 β u₂ v := by
  apply (algebraMap Fq Fq2).injective
  simp only [map_add, algebraMap_alternatingInner, Pi.add_apply]
  have hsum :
      (∑ i : Fin n, ((u₁ i + u₂ i) * conj Fq Fq2 (v i) -
          (conj Fq Fq2 (u₁ i) + conj Fq Fq2 (u₂ i)) * v i)) =
        (∑ i : Fin n, (u₁ i * conj Fq Fq2 (v i) - conj Fq Fq2 (u₁ i) * v i)) +
        ∑ i : Fin n, (u₂ i * conj Fq Fq2 (v i) - conj Fq Fq2 (u₂ i) * v i) := by
    rw [← Finset.sum_add_distrib]
    congr 1; ext i; ring
  rw [hsum]
  ring

/-- `alternatingInner` is $\mathbb{F}_q$-homogeneous in the left argument. -/
theorem alternatingInner_smul_left {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) (β : Fq2)
    {n : ℕ} (c : Fq) (u v : Fin n → Fq2) :
    alternatingInner hq2 β (c • u) v = c * alternatingInner hq2 β u v := by
  apply (algebraMap Fq Fq2).injective
  simp only [map_mul, algebraMap_alternatingInner]
  have hsum :
      (∑ i : Fin n, ((c • u) i * conj Fq Fq2 (v i) - conj Fq Fq2 ((c • u) i) * v i)) =
        algebraMap Fq Fq2 c *
          ∑ i : Fin n, (u i * conj Fq Fq2 (v i) - conj Fq Fq2 (u i) * v i) := by
    rw [Finset.mul_sum]
    congr 1; ext i
    simp only [Pi.smul_apply, Algebra.smul_def, map_mul, conj_algebraMap]
    ring
  rw [hsum]
  ring

/-- `alternatingInner` is additive in the right argument. -/
theorem alternatingInner_add_right {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) (β : Fq2)
    {n : ℕ} (u v₁ v₂ : Fin n → Fq2) :
    alternatingInner hq2 β u (v₁ + v₂) =
      alternatingInner hq2 β u v₁ + alternatingInner hq2 β u v₂ := by
  apply (algebraMap Fq Fq2).injective
  simp only [map_add, algebraMap_alternatingInner, Pi.add_apply]
  have hsum :
      (∑ i : Fin n, (u i * (conj Fq Fq2 (v₁ i) + conj Fq Fq2 (v₂ i)) -
          conj Fq Fq2 (u i) * (v₁ i + v₂ i))) =
        (∑ i : Fin n, (u i * conj Fq Fq2 (v₁ i) - conj Fq Fq2 (u i) * v₁ i)) +
        ∑ i : Fin n, (u i * conj Fq Fq2 (v₂ i) - conj Fq Fq2 (u i) * v₂ i) := by
    rw [← Finset.sum_add_distrib]
    congr 1; ext i; ring
  rw [hsum]
  ring

/-- `alternatingInner` is $\mathbb{F}_q$-homogeneous in the right argument. -/
theorem alternatingInner_smul_right {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) (β : Fq2)
    {n : ℕ} (c : Fq) (u v : Fin n → Fq2) :
    alternatingInner hq2 β u (c • v) = c * alternatingInner hq2 β u v := by
  apply (algebraMap Fq Fq2).injective
  simp only [map_mul, algebraMap_alternatingInner]
  have hsum :
      (∑ i : Fin n, (u i * conj Fq Fq2 ((c • v) i) - conj Fq Fq2 (u i) * (c • v) i)) =
        algebraMap Fq Fq2 c *
          ∑ i : Fin n, (u i * conj Fq Fq2 (v i) - conj Fq Fq2 (u i) * v i) := by
    rw [Finset.mul_sum]
    congr 1; ext i
    simp only [Pi.smul_apply, Algebra.smul_def, map_mul, conj_algebraMap]
    ring
  rw [hsum]
  ring

/-- Proposition 4.1 (skew-symmetry): $\langle v, u \rangle_{a,\beta} =
-\langle u, v \rangle_{a,\beta}$. -/
theorem alternatingInner_skew {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) (β : Fq2)
    {n : ℕ} (u v : Fin n → Fq2) :
    alternatingInner hq2 β v u = -alternatingInner hq2 β u v := by
  apply (algebraMap Fq Fq2).injective
  simp only [map_neg, algebraMap_alternatingInner]
  rw [← neg_mul, Finset.mul_sum, Finset.mul_sum]
  congr 1; ext i; ring

/-- Proposition 4.1 (alternating property): $\langle u, u \rangle_{a,\beta} = 0$ for every
$u \in \mathbb{F}_{q^2}^n$. -/
theorem alternatingInner_self {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) (β : Fq2)
    {n : ℕ} (u : Fin n → Fq2) :
    alternatingInner hq2 β u u = 0 := by
  rw [alternatingInner_eq_zero_iff]
  simp [mul_comm]

/-- Proposition 4.1 (nondegeneracy): For a primitive element $\beta$ of $\mathbb{F}_{q^2}$,
if $\langle u, v \rangle_{a,\beta} = 0$ for all $v \in \mathbb{F}_{q^2}^n$, then $u = 0$. -/
theorem alternatingInner_nondegenerate {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ} {u : Fin n → Fq2}
    (hu : ∀ v : Fin n → Fq2, alternatingInner hq2 β u v = 0) :
    u = 0 := by
  classical
  have hγ : conj Fq Fq2 β ^ 2 - β ^ 2 ≠ 0 := conj_sq_sub_primitive_sq_ne_zero hq2 hβ
  have hdiff : conj Fq Fq2 β - β ≠ 0 := by
    intro h0
    apply primitive_sub_conj_ne_zero hq2 hβ
    linear_combination -h0
  ext i
  have h1 := (alternatingInner_eq_zero_iff hq2 β u (Pi.single i (1 : Fq2))).mp
    (hu (Pi.single i (1 : Fq2)))
  have hsum1 : (∑ j : Fin n, (u j * conj Fq Fq2 ((Pi.single i (1 : Fq2) : Fin n → Fq2) j) -
      conj Fq Fq2 (u j) * (Pi.single i (1 : Fq2) : Fin n → Fq2) j)) =
      u i - conj Fq Fq2 (u i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum1] at h1
  have hconj : conj Fq Fq2 (u i) = u i :=
    (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hγ)).symm
  have h2 := (alternatingInner_eq_zero_iff hq2 β u (Pi.single i β)).mp (hu (Pi.single i β))
  have hsum2 : (∑ j : Fin n, (u j * conj Fq Fq2 ((Pi.single i β : Fin n → Fq2) j) -
      conj Fq Fq2 (u j) * (Pi.single i β : Fin n → Fq2) j)) =
      u i * (conj Fq Fq2 β - β) := by
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, hconj]
      ring
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum2] at h2
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hγ)).resolve_right hdiff

/-- Remark 4.2: When $q = 2$ and $\beta$ is a primitive element of $\mathbb{F}_4$,
$\langle u, v \rangle_{a,\beta} = \mathrm{Tr}_{\mathbb{F}_4/\mathbb{F}_2}
(\sum_{i=0}^{n-1} u_i \bar{v}_i)$ (`Template-AIMS_Mathematics.tex`, lines 540–551). -/
theorem alternatingInner_eq_trace_of_card_two {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    (hq : Fintype.card Fq = 2) {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1))
    {n : ℕ} (u v : Fin n → Fq2) :
    alternatingInner hq2 β u v =
      Algebra.trace Fq Fq2 (∑ i : Fin n, u i * conj Fq Fq2 (v i)) := by
  have hcFq : CharP Fq 2 := by
    rcases FiniteField.card' (K := Fq) with ⟨p, hcp, m, hprime, hcard⟩
    have hp2 : p = 2 := by
      have hdvd : p ∣ 2 := hq ▸ hcard ▸ dvd_pow_self p m.ne_zero
      exact (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hdvd
    exact hp2 ▸ hcp
  have hcFq2 : CharP Fq2 2 := charP_of_injective_algebraMap (algebraMap Fq Fq2).injective 2
  have hβ0 : β ≠ 0 := primitive_ne_zero hβ
  have hβ1 : β ≠ 1 := by
    intro h1
    apply primitive_pow_q_sub_one_ne_one hq2 hβ
    simp [h1]
  have hq2_card : Fintype.card Fq2 = 4 := by
    rw [card_sq_of_finrank_two hq2, hq]
    norm_num
  have hβ_cube : β ^ 3 = 1 := by
    have hpow := FiniteField.pow_card_sub_one_eq_one β hβ0
    rwa [hq2_card] at hpow
  have hquad : β ^ 2 + β + 1 = 0 := by
    have hfac : (β - 1) * (β ^ 2 + β + 1) = β ^ 3 - 1 := by ring
    have h0 : (β - 1) * (β ^ 2 + β + 1) = 0 := by rw [hfac, hβ_cube, sub_self]
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hβ1)
  have hcoeff : conj Fq Fq2 β ^ 2 - β ^ 2 = 1 := by
    rw [conj_apply, hq, CharTwo.sub_eq_add]
    have h4 : (β ^ 2) ^ 2 = β * β ^ 3 := by ring
    rw [h4, hβ_cube, mul_one]
    calc β + β ^ 2 = (β ^ 2 + β + 1) + 1 := by
          rw [add_comm (β ^ 2) β, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = 1 := by rw [hquad, zero_add]
  apply (algebraMap Fq Fq2).injective
  simp only [algebraMap_alternatingInner, hcoeff, one_mul, algebraMap_trace hq2, map_sum,
    CharTwo.sub_eq_add, map_mul, conj_conj hq2, Finset.sum_add_distrib]

/-- Definition 4.4: The alternating dual code $\mathscr{C}^{\perp_{a,\beta}}$ of an
$\mathbb{F}_q$-linear code $\mathscr{C} \le \mathbb{F}_{q^2}^n$ (`Template-AIMS_Mathematics.tex`,
lines 579–585). -/
noncomputable def alternatingDual {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) (β : Fq2)
    {n : ℕ} (C : Submodule Fq (Fin n → Fq2)) : Submodule Fq (Fin n → Fq2) where
  carrier := {v : Fin n → Fq2 | ∀ u ∈ C, alternatingInner hq2 β u v = 0}
  zero_mem' u _ := by
    rw [alternatingInner_eq_zero_iff]
    simp
  add_mem' {v₁ v₂} hv₁ hv₂ u hu := by
    rw [alternatingInner_add_right, hv₁ u hu, hv₂ u hu, add_zero]
  smul_mem' c {v} hv u hu := by
    rw [alternatingInner_smul_right, hv u hu, mul_zero]

/-- Membership characterization for `alternatingDual`. -/
@[simp, grind =]
theorem mem_alternatingDual {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) (β : Fq2)
    {n : ℕ} {C : Submodule Fq (Fin n → Fq2)} {v : Fin n → Fq2} :
    v ∈ alternatingDual hq2 β C ↔ ∀ u ∈ C, alternatingInner hq2 β u v = 0 :=
  Iff.rfl

/-- The trace-Euclidean dual code $\mathscr{C}^{\mathrm{Tr}} = \{\vec{v} \in \mathbb{F}_{q^2}^n \mid
\forall \vec{u} \in \mathscr{C}, \mathrm{Tr}(\langle \vec{u}, \vec{v} \rangle_e) = 0\}$
(Remark 4.11, lines 694–704). -/
noncomputable def traceEuclideanDual (Fq Fq2 : Type*) [Field Fq]
    [Field Fq2] [Algebra Fq Fq2] {n : ℕ}
    (C : Submodule Fq (Fin n → Fq2)) : Submodule Fq (Fin n → Fq2) where
  carrier := {v : Fin n → Fq2 | ∀ u ∈ C, Algebra.trace Fq Fq2 (∑ i : Fin n, u i * v i) = 0}
  zero_mem' u _ := by simp
  add_mem' {v₁ v₂} hv₁ hv₂ u hu := by
    have heq : (∑ i : Fin n, u i * (v₁ + v₂) i) =
        (∑ i : Fin n, u i * v₁ i) + ∑ i : Fin n, u i * v₂ i := by
      rw [← Finset.sum_add_distrib]
      congr 1; ext i; simp [mul_add]
    rw [heq, map_add, hv₁ u hu, hv₂ u hu, add_zero]
  smul_mem' c {v} hv u hu := by
    have heq : (∑ i : Fin n, u i * (c • v) i) = c • ∑ i : Fin n, u i * v i := by
      rw [Finset.smul_sum]
      congr 1; ext i
      simp only [Pi.smul_apply, Algebra.smul_def]
      ring
    rw [heq, map_smul, hv u hu, smul_zero]

/-- Membership characterization for `traceEuclideanDual`. -/
@[simp, grind =]
theorem mem_traceEuclideanDual {Fq Fq2 : Type*} [Field Fq]
    [Field Fq2] [Algebra Fq Fq2] {n : ℕ}
    {C : Submodule Fq (Fin n → Fq2)} {v : Fin n → Fq2} :
    v ∈ traceEuclideanDual Fq Fq2 C ↔
      ∀ u ∈ C, Algebra.trace Fq Fq2 (∑ i : Fin n, u i * v i) = 0 :=
  Iff.rfl

/-! ### Additive generator matrices and subfield cyclic subcode $\mathcal{H}(\mathscr{C})$ -/

/-- Definition 3.8: A $k \times n$ matrix $G$ over $\mathbb{F}_{q^2}$ is an **additive generator
matrix** of an $\mathbb{F}_q$-linear code $\mathscr{C} \le \mathbb{F}_{q^2}^n$ if its rows form
an $\mathbb{F}_q$-basis of $\mathscr{C}$ (`Template-AIMS_Mathematics.tex`, lines 407–409). -/
def isAdditiveGeneratorMatrix (Fq : Type*) [Field Fq] {Fq2 : Type*} [Field Fq2] [Algebra Fq Fq2]
    {k n : ℕ} (G : Matrix (Fin k) (Fin n) Fq2) (C : Submodule Fq (Fin n → Fq2)) : Prop :=
  LinearIndependent Fq (fun i : Fin k ↦ G i) ∧
    Submodule.span Fq (Set.range (fun i : Fin k ↦ G i)) = C

/-- Unfolding `isAdditiveGeneratorMatrix`. -/
@[simp, grind =]
theorem isAdditiveGeneratorMatrix_iff {Fq : Type*} [Field Fq] {Fq2 : Type*} [Field Fq2]
    [Algebra Fq Fq2] {k n : ℕ} (G : Matrix (Fin k) (Fin n) Fq2)
    (C : Submodule Fq (Fin n → Fq2)) :
    isAdditiveGeneratorMatrix Fq G C ↔
      LinearIndependent Fq (fun i : Fin k ↦ G i) ∧
        Submodule.span Fq (Set.range (fun i : Fin k ↦ G i)) = C :=
  Iff.rfl

/-- Componentwise $\mathbb{F}_q$-linear embedding $\mathbb{F}_q^n \hookrightarrow
\mathbb{F}_{q^2}^n$. -/
def subfieldCodeEmbed (Fq Fq2 : Type*) [Field Fq] [Field Fq2] [Algebra Fq Fq2] (n : ℕ) :
    (Fin n → Fq) →ₗ[Fq] (Fin n → Fq2) where
  toFun u i := algebraMap Fq Fq2 (u i)
  map_add' u v := by ext i; simp
  map_smul' c u := by ext i; simp [Algebra.smul_def]

/-- `subfieldCodeEmbed` is injective. -/
theorem subfieldCodeEmbed_injective {Fq Fq2 : Type*} [Field Fq] [Field Fq2] [Algebra Fq Fq2]
    (n : ℕ) :
    Function.Injective (subfieldCodeEmbed Fq Fq2 n) := by
  intro u v h
  ext i
  exact (algebraMap Fq Fq2).injective (congrFun h i)

/-- Supplementary extension (earlier preprint draft, omitted in `v3`): the largest $q$-ary linear
cyclic code $\mathcal{H}(\mathscr{C})$ inside an additive conjucyclic code
$\mathscr{C} \le \mathbb{F}_{q^2}^n$, viewed as a $q$-ary linear code of length $n$. -/
def largestSubfieldCyclicSubcode {Fq Fq2 : Type*} [Field Fq] [Field Fq2] [Algebra Fq Fq2]
    {n : ℕ} (C : Submodule Fq (Fin n → Fq2)) : LinearCode Fq (Fin n) :=
  C.comap (subfieldCodeEmbed Fq Fq2 n)

/-- Membership in `largestSubfieldCyclicSubcode C`. -/
@[simp, grind =]
theorem mem_largestSubfieldCyclicSubcode {Fq Fq2 : Type*} [Field Fq] [Field Fq2] [Algebra Fq Fq2]
    {n : ℕ} {C : Submodule Fq (Fin n → Fq2)} {u : Fin n → Fq} :
    u ∈ largestSubfieldCyclicSubcode C ↔ (fun i ↦ algebraMap Fq Fq2 (u i)) ∈ C :=
  Iff.rfl

/-- For any conjucyclic code $\mathscr{C}$, `largestSubfieldCyclicSubcode C` is a $q$-ary linear
cyclic code of length $n$. -/
theorem isCyclicCode_largestSubfieldCyclicSubcode {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] {n : ℕ} {C : Submodule Fq (Fin n → Fq2)}
    (hC : IsConjucyclicCode C) :
    IsCyclicCode (largestSubfieldCyclicSubcode C) := by
  intro u hu
  rw [mem_largestSubfieldCyclicSubcode, ← conjucyclicShift_comp_algebraMap]
  exact hC _ hu

/-- Maximality of `largestSubfieldCyclicSubcode C`: every $q$-ary cyclic code $E \le \mathbb{F}_q^n$
whose embedding lies in $\mathscr{C}$ is contained in `largestSubfieldCyclicSubcode C`. -/
theorem le_largestSubfieldCyclicSubcode {Fq Fq2 : Type*} [Field Fq] [Field Fq2] [Algebra Fq Fq2]
    {n : ℕ} {C : Submodule Fq (Fin n → Fq2)} {E : LinearCode Fq (Fin n)}
    (hEC : E.map (subfieldCodeEmbed Fq Fq2 n) ≤ C) :
    E ≤ largestSubfieldCyclicSubcode C := by
  intro u hu
  exact hEC (Submodule.mem_map_of_mem hu)

end Conjucyclic

end Papers.arxiv_2007_03963
