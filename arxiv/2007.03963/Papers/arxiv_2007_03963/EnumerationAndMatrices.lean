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

public import Papers.arxiv_2007_03963.DualityAndQuantum
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Enumeration, Generator Matrices, and Parity-Check Matrices for Conjucyclic Codes

Formalizes the enumeration, generator matrix, parity-check matrix, characteristic-$2$, and
trace-Euclidean duality results of Sections 3 and 4 of `arXiv:2007.03963v3`
(compiled manuscript title: *Additive Conjucyclic Codes over $\F_{q^2}$: A Trace Correspondence and
Quantum Error-Correction*, `Template-AIMS_Mathematics.tex`):

* **Equation (3.5) & Theorem 3.7** (`X_pow_two_mul_sub_one_eq_prod`,
  `card_conjucyclicCodes_eq_pow_factors`): the number of $\mathbb{F}_q$-linear additive conjucyclic
  codes of length $n$ over $\mathbb{F}_{q^2}$ is $(p^\ell + 1)^t$, where $2n = p^\ell n_0$ with
  $\gcd(n_0, p) = 1$ and $x^{n_0} - 1 = g_1(x)\cdots g_t(x)$ into distinct monic irreducibles over
  $\mathbb{F}_q$.
* **Definition 3.8 & Theorem 3.9** (`conjucyclicGenMatrix` and
  `isAdditiveGeneratorMatrix_conjucyclicGenMatrix`): construction of the $(2n - k) \times n$
  additive generator matrix $\widehat{G}$ with rows $T^i(W_{g(x)})$.
* **Lemma 4.6** (`cyclicSymplecticDualGenMatrix` and
  `isGeneratorMatrix_symplecticDual_of_cyclic`): construction of the $k \times 2n$ generator
  matrix $H_s$ of the symplectic dual $\mathscr{D}^{\perp_s}$.
* **Theorem 4.7 & Remark 4.8** (`conjucyclicParityCheckMatrix`,
  `isAdditiveGeneratorMatrix_alternatingDual`, and `mem_iff_alternatingInner_rows_eq_zero`):
  construction of the $k \times n$ matrix $\widehat{H}_a$ as an additive generator matrix of
  $\mathscr{C}^{\perp_{a,\beta}}$ and parity-check matrix of $\mathscr{C}$.
* **Corollary 4.9 & Corollary 4.10** (`conjucyclicParityCheckMatrix_row_eq_charTwo` and
  `isConjucyclicCode_alternatingDual_of_char_two`): in characteristic $2$, the rows of
  $\widehat{H}_a$ are consecutive conjucyclic shifts of a single vector and
  $\mathscr{C}^{\perp_{a,\beta}}$ is again conjucyclic.
* **Remark 4.11** (`traceEuclideanDual_eq_frobenius_alternatingDual` and
  `isConjucyclicCode_traceEuclideanDual_of_card_two`): when $q = 2$,
  $\mathscr{C}^{\mathrm{Tr}} = (\mathscr{C}^{\perp_{a,\beta}})^2$ is also conjucyclic.

## Source correspondence

* Factorization Eq. (3.5) and Theorem 3.7 (`Template-AIMS_Mathematics.tex`, lines 376–395)
* Definition 3.8, polynomial vectors, and Theorem 3.9
  (`Template-AIMS_Mathematics.tex`, lines 407–449)
* Reciprocal polynomial, symplectic transformation $\tau$, and Lemma 4.6
  (`Template-AIMS_Mathematics.tex`, lines 601–638)
* Theorem 4.7 and Remark 4.8 (`Template-AIMS_Mathematics.tex`, lines 640–664)
* Corollary 4.9 and Corollary 4.10 (`Template-AIMS_Mathematics.tex`, lines 668–692)
* Remark 4.11 (`Template-AIMS_Mathematics.tex`, lines 694–700)
-/

public section

namespace Papers.arxiv_2007_03963

open TauCeti

/-! ### Theorem 3.7: Enumeration of additive conjucyclic codes -/

section Enumeration

private lemma sub_pow_char_pow {R : Type*} [CommRing R] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP R p] (a b : R) (ℓ : ℕ) :
    (a - b) ^ (p ^ ℓ) = a ^ (p ^ ℓ) - b ^ (p ^ ℓ) := by
  induction ℓ with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, sub_pow_char, ← pow_mul, ← pow_mul]

/-- Equation (3.5): When $2n = p^\ell n_0$ with $p = \mathrm{ringChar}(\mathbb{F}_q)$ and
$x^{n_0} - 1 = \prod_{i=0}^{t-1} g_i(x)$, we have
$x^{2n} - 1 = \prod_{i=0}^{t-1} g_i(x)^{p^\ell}$. -/
theorem X_pow_two_mul_sub_one_eq_prod {Fq : Type*} [Field Fq] [Finite Fq]
    {n p ℓ n₀ t : ℕ} (h2n : 2 * n = p ^ ℓ * n₀) (hp : p = ringChar Fq)
    (g : Fin t → Polynomial Fq) (hfac : Polynomial.X ^ n₀ - 1 = ∏ i : Fin t, g i) :
    Polynomial.X ^ (2 * n) - 1 = ∏ i : Fin t, (g i) ^ (p ^ ℓ) := by
  let _ := Fintype.ofFinite Fq
  have hp_char : CharP Fq p := hp ▸ ringChar.charP Fq
  have hp_ne0 : p ≠ 0 := CharP.char_ne_zero_of_finite Fq p
  have hp_prime : Fact (Nat.Prime p) :=
    ⟨(CharP.char_is_prime_or_zero Fq p).resolve_right hp_ne0⟩
  calc Polynomial.X ^ (2 * n) - 1
      = (Polynomial.X ^ n₀) ^ (p ^ ℓ) - (1 : Polynomial Fq) ^ (p ^ ℓ) := by
          rw [h2n, mul_comm, pow_mul, one_pow]
    _ = (Polynomial.X ^ n₀ - 1) ^ (p ^ ℓ) :=
          (sub_pow_char_pow p (Polynomial.X ^ n₀) 1 ℓ).symm
    _ = ∏ i : Fin t, (g i) ^ (p ^ ℓ) := by rw [hfac, Finset.prod_pow]

private lemma irred_dvd_finset_prod {Fq : Type*} [Field Fq]
    {p : Polynomial Fq} (hp : Irreducible p) {ι : Type*} (s : Finset ι) (f : ι → Polynomial Fq)
    (hdvd : p ∣ ∏ j ∈ s, f j) : ∃ j ∈ s, p ∣ f j := by
  classical
  have hp' : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd (isUnit_iff_dvd_one.mpr hdvd) hp'.not_isUnit
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp'.dvd_or_dvd hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨j, hj, hpj⟩ := ih hps
      exact ⟨j, Finset.mem_insert_of_mem hj, hpj⟩

private lemma irred_dvd_of_dvd_pow {Fq : Type*} [Field Fq]
    {p a : Polynomial Fq} (hp : Irreducible p) : ∀ {k : ℕ}, p ∣ a ^ k → p ∣ a
  | 0, h => by
    simp only [pow_zero] at h
    exact absurd (isUnit_iff_dvd_one.mpr h)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).not_isUnit
  | k + 1, h => by
    rw [pow_succ] at h
    rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).dvd_or_dvd h with hpk | hpa
    · exact irred_dvd_of_dvd_pow hp hpk
    · exact hpa

private lemma not_dvd_prod_erase_of_monic_irred {Fq : Type*} [Field Fq]
    {t : ℕ} {g : Fin t → Polynomial Fq} (hg_monic : ∀ i, (g i).Monic)
    (hg_irred : ∀ i, Irreducible (g i)) (hg_inj : Function.Injective g)
    (e : Fin t → ℕ) (i : Fin t) :
    ¬ (g i ∣ ∏ j ∈ Finset.univ.erase i, (g j) ^ (e j)) := by
  intro hdvd
  obtain ⟨j, hj_mem, hj_dvd⟩ := irred_dvd_finset_prod (hg_irred i) _ _ hdvd
  have hj_ne : j ≠ i := (Finset.mem_erase.mp hj_mem).1
  have hgj : g i ∣ g j := irred_dvd_of_dvd_pow (hg_irred i) hj_dvd
  have hassoc : Associated (g i) (g j) := (hg_irred i).associated_of_dvd (hg_irred j) hgj
  exact hj_ne (hg_inj (Polynomial.eq_of_monic_of_associated (hg_monic i) (hg_monic j) hassoc)).symm

private lemma factorExponent_nonempty {Fq : Type*} [Field Fq]
    (g f : Polynomial Fq) (B : ℕ) [DecidablePred (fun k ↦ g ^ k ∣ f)] :
    ((Finset.range (B + 1)).filter (fun k ↦ g ^ k ∣ f)).Nonempty :=
  ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ B), by rw [pow_zero]; exact one_dvd f⟩⟩

private noncomputable def factorExponent {Fq : Type*} [Field Fq]
    (g f : Polynomial Fq) (B : ℕ) : ℕ :=
  let _ := Classical.decPred (fun k ↦ g ^ k ∣ f)
  ((Finset.range (B + 1)).filter (fun k ↦ g ^ k ∣ f)).max' (factorExponent_nonempty g f B)

private lemma factorExponent_le {Fq : Type*} [Field Fq] (g f : Polynomial Fq) (B : ℕ) :
    factorExponent g f B ≤ B := by
  dsimp only [factorExponent]
  let _ := Classical.decPred (fun k ↦ g ^ k ∣ f)
  have hmem := Finset.max'_mem _ (factorExponent_nonempty g f B)
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)

private lemma pow_factorExponent_dvd {Fq : Type*} [Field Fq] (g f : Polynomial Fq) (B : ℕ) :
    g ^ (factorExponent g f B) ∣ f := by
  dsimp only [factorExponent]
  let _ := Classical.decPred (fun k ↦ g ^ k ∣ f)
  have hmem := Finset.max'_mem _ (factorExponent_nonempty g f B)
  exact (Finset.mem_filter.mp hmem).2

private lemma not_pow_factorExponent_succ_dvd {Fq : Type*} [Field Fq]
    {g f : Polynomial Fq} {B : ℕ} (hB : ¬ (g ^ (B + 1) ∣ f)) :
    ¬ (g ^ (factorExponent g f B + 1) ∣ f) := by
  intro hdvd
  set e := factorExponent g f B
  have he_le : e ≤ B := factorExponent_le g f B
  have he_lt : e < B := lt_of_le_of_ne he_le (fun h ↦ hB (h ▸ hdvd))
  dsimp only [e, factorExponent] at hdvd ⊢
  let _ := Classical.decPred (fun k ↦ g ^ k ∣ f)
  have hmem : ((Finset.range (B + 1)).filter (fun k ↦ g ^ k ∣ f)).max'
      (factorExponent_nonempty g f B) + 1 ∈
      (Finset.range (B + 1)).filter (fun k ↦ g ^ k ∣ f) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_lt_succ he_lt), hdvd⟩
  have hle := Finset.le_max' _ _ hmem
  omega

/-- Explicit bijection between exponent tuples `(s_0, ..., s_{t-1}) ∈ {0, ..., p^ℓ}^t` and monic
divisors of `x^{2n} - 1` over `Fq`. -/
noncomputable def monicDvdEquiv {Fq : Type*} [Field Fq]
    {m B t : ℕ} (g : Fin t → Polynomial Fq) (hg_monic : ∀ i, (g i).Monic)
    (hg_irred : ∀ i, Irreducible (g i)) (hg_inj : Function.Injective g)
    (hprod : Polynomial.X ^ m - 1 = ∏ i : Fin t, (g i) ^ B) :
    (Fin t → Fin (B + 1)) ≃ {f : Polynomial Fq // f.Monic ∧ f ∣ Polynomial.X ^ m - 1} where
  toFun s :=
    ⟨∏ i : Fin t, (g i) ^ (s i : ℕ),
      Polynomial.monic_prod_of_monic _ _ (fun i _ ↦ (hg_monic i).pow _),
      by
        rw [hprod]
        exact Finset.prod_dvd_prod_of_dvd _ _
          (fun i _ ↦ pow_dvd_pow (g i) (Nat.le_of_lt_succ (s i).2))⟩
  invFun f := fun i ↦
    ⟨factorExponent (g i) f.1 B, Nat.lt_succ_of_le (factorExponent_le (g i) f.1 B)⟩
  left_inv s := by
    ext i
    dsimp only
    set P := ∏ j : Fin t, (g j) ^ (s j : ℕ)
    have h1 : (g i) ^ (s i : ℕ) ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h2 : ¬ ((g i) ^ ((s i : ℕ) + 1) ∣ P) := by
      intro hdvd
      have hsplit : P = (g i) ^ (s i : ℕ) * ∏ j ∈ Finset.univ.erase i, (g j) ^ (s j : ℕ) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
      rw [hsplit, pow_succ] at hdvd
      have hne0 : (g i) ^ (s i : ℕ) ≠ 0 := ((hg_monic i).pow _).ne_zero
      exact not_dvd_prod_erase_of_monic_irred hg_monic hg_irred hg_inj (fun j ↦ (s j : ℕ)) i
        ((mul_dvd_mul_iff_left hne0).mp hdvd)
    have hle1 : (s i : ℕ) ≤ factorExponent (g i) P B := by
      dsimp only [factorExponent]
      let _ := Classical.decPred (fun k ↦ g i ^ k ∣ P)
      exact Finset.le_max' _ (s i : ℕ)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (s i).2, h1⟩)
    have hle2 : factorExponent (g i) P B ≤ (s i : ℕ) := by
      by_contra hgt
      have hsucc : (s i : ℕ) + 1 ≤ factorExponent (g i) P B := by omega
      exact h2 ((pow_dvd_pow (g i) hsucc).trans (pow_factorExponent_dvd (g i) P B))
    exact Nat.le_antisymm hle2 hle1
  right_inv f := by
    ext1
    dsimp only
    set e : Fin t → ℕ := fun i ↦ factorExponent (g i) f.1 B
    set P := ∏ i : Fin t, (g i) ^ (e i)
    have hP_monic : P.Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun i _ ↦ (hg_monic i).pow _)
    have hcop_pair : ∀ i ∈ (Finset.univ : Finset (Fin t)),
        ∀ j ∈ (Finset.univ : Finset (Fin t)), i ≠ j →
          IsCoprime ((g i) ^ (e i)) ((g j) ^ (e j)) := by
      intro i _ j _ hij
      have hndvd : ¬ (g i ∣ g j) := by
        intro hdvd
        have hassoc := (hg_irred i).associated_of_dvd (hg_irred j) hdvd
        exact hij (hg_inj (Polynomial.eq_of_monic_of_associated (hg_monic i) (hg_monic j) hassoc))
      exact ((hg_irred i).coprime_iff_not_dvd.mpr hndvd).pow
    have hP_dvd : P ∣ f.1 :=
      Finset.prod_dvd_of_coprime hcop_pair (fun i _ ↦ pow_factorExponent_dvd (g i) f.1 B)
    rcases hP_dvd with ⟨q, hfq⟩
    have hq_monic : q.Monic := by
      have hm : (P * q).Monic := hfq ▸ f.2.1
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at hm
      exact hm
    suffices hq1 : q = 1 by rw [hfq, hq1, mul_one]
    by_contra hq_ne1
    have hq_not_unit : ¬ IsUnit q := by
      intro hu
      have hdeg0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hlc : q.coeff 0 = 1 := by
        have := hq_monic.leadingCoeff
        rwa [hqC, Polynomial.leadingCoeff_C] at this
      exact hq_ne1 (by rw [hqC, hlc, map_one])
    obtain ⟨r, hr_irred, hr_dvd⟩ :=
      WfDvdMonoid.exists_irreducible_factor hq_not_unit hq_monic.ne_zero
    have hr_dvd_prod : r ∣ ∏ i : Fin t, (g i) ^ B := by
      rw [← hprod]
      exact hr_dvd.trans ((dvd_mul_of_dvd_right (dvd_refl q) P).trans (hfq ▸ f.2.2))
    obtain ⟨i, _, hi_dvd⟩ := irred_dvd_finset_prod hr_irred _ _ hr_dvd_prod
    have hr_dvd_gi : r ∣ g i := irred_dvd_of_dvd_pow hr_irred hi_dvd
    have hassoc : Associated r (g i) := hr_irred.associated_of_dvd (hg_irred i) hr_dvd_gi
    have hgi_dvd_q : g i ∣ q := hassoc.dvd_iff_dvd_left.mp hr_dvd
    have hnot_B : ¬ ((g i) ^ (B + 1) ∣ f.1) := by
      intro hdvd
      have hdvd_full : (g i) ^ (B + 1) ∣ ∏ j : Fin t, (g j) ^ B := hprod ▸ hdvd.trans f.2.2
      have hsplit : (∏ j : Fin t, (g j) ^ B) =
          (g i) ^ B * ∏ j ∈ Finset.univ.erase i, (g j) ^ B :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
      rw [hsplit, pow_succ] at hdvd_full
      have hne0 : (g i) ^ B ≠ 0 := ((hg_monic i).pow B).ne_zero
      exact not_dvd_prod_erase_of_monic_irred hg_monic hg_irred hg_inj (fun _ ↦ B) i
        ((mul_dvd_mul_iff_left hne0).mp hdvd_full)
    have hgi_succ_dvd : (g i) ^ (e i + 1) ∣ f.1 := by
      rw [hfq, pow_succ]
      exact mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) hgi_dvd_q
    exact not_pow_factorExponent_succ_dvd hnot_B hgi_succ_dvd

private lemma exists_codeword_poly_mul_mod {Fq : Type*} [Field Fq] {m : ℕ} [NeZero m]
    {D : LinearCode Fq (Fin m)} (hD : IsCyclicCode D) {u : Fin m → Fq} (hu : u ∈ D)
    (a : Polynomial Fq) :
    ∃ w ∈ D, (Polynomial.X ^ m - 1 : Polynomial Fq) ∣ a * codewordToPoly u - codewordToPoly w := by
  induction a using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨wp, hwp, hdp⟩ := ihp
    obtain ⟨wq, hwq, hdq⟩ := ihq
    refine ⟨wp + wq, D.add_mem hwp hwq, ?_⟩
    rw [add_mul, map_add, add_sub_add_comm]
    exact dvd_add hdp hdq
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    induction k with
    | zero =>
      refine ⟨c • u, D.smul_mem c hu, ?_⟩
      simp [map_smul, Polynomial.smul_eq_C_mul]
    | succ k ih =>
      obtain ⟨wk, hwk, hdk⟩ := ih
      refine ⟨cyclicShift Fq m wk, hD wk hwk, ?_⟩
      rw [codewordToPoly_cyclicShift]
      have heq :
          Polynomial.C c * Polynomial.X ^ (k + 1) * codewordToPoly u -
            (Polynomial.X * codewordToPoly wk -
              Polynomial.C (wk ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩) *
                (Polynomial.X ^ m - 1)) =
          Polynomial.X *
              (Polynomial.C c * Polynomial.X ^ k * codewordToPoly u - codewordToPoly wk) +
            Polynomial.C (wk ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩) *
              (Polynomial.X ^ m - 1) := by
        rw [pow_succ']
        ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right hdk _) (dvd_mul_left _ _)

private lemma eq_zero_of_dvd_X_pow_sub_one_of_natDegree_lt {Fq : Type*} [Field Fq]
    {m : ℕ} {r : Polynomial Fq} (hdvd : Polynomial.X ^ m - 1 ∣ r)
    (hdeg : r.natDegree < m) : r = 0 := by
  by_contra hr0
  have hle := Polynomial.natDegree_le_of_dvd hdvd hr0
  rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C] at hle
  omega

/-- Classical correspondence between `q`-ary cyclic codes of length `m > 0` and monic divisors of
`x^m - 1`. -/
noncomputable def cyclicCodeEquivMonicDivisor {Fq : Type*} [Field Fq] [Finite Fq]
    (m : ℕ) [NeZero m] :
    {D : LinearCode Fq (Fin m) // IsCyclicCode D} ≃
      {f : Polynomial Fq // f.Monic ∧ f ∣ Polynomial.X ^ m - 1} :=
  Equiv.symm <| Equiv.ofBijective
    (fun f ↦ ⟨cyclicCodeOfGenPoly m f.1, isCyclicCode_cyclicCodeOfGenPoly f.2.2⟩)
    ⟨by
      rintro ⟨f₁, hf₁m, hf₁d⟩ ⟨f₂, hf₂m, hf₂d⟩ heq
      have hcode : cyclicCodeOfGenPoly m f₁ = cyclicCodeOfGenPoly m f₂ := congrArg Subtype.val heq
      have hdim : m - f₁.natDegree = m - f₂.natDegree := by
        have h1 := finrank_cyclicCodeOfGenPoly hf₁d
        have h2 := finrank_cyclicCodeOfGenPoly hf₂d
        rw [hcode] at h1
        omega
      have hdeg1_le : f₁.natDegree ≤ m := natDegree_le_of_dvd_X_pow_sub_one hf₁d
      have hdeg2_le : f₂.natDegree ≤ m := natDegree_le_of_dvd_X_pow_sub_one hf₂d
      have hdeg_eq : f₁.natDegree = f₂.natDegree := by omega
      ext1
      dsimp only
      by_cases hm : f₁.natDegree = m
      · have h1 : f₁ = Polynomial.X ^ m - 1 := by
          refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hf₁m
            (Polynomial.monic_X_pow_sub_C (1 : Fq) (NeZero.ne m)) hf₁d ?_).symm
          rw [Polynomial.natDegree_X_pow_sub_C, hm]
        have h2 : f₂ = Polynomial.X ^ m - 1 := by
          refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hf₂m
            (Polynomial.monic_X_pow_sub_C (1 : Fq) (NeZero.ne m)) hf₂d ?_).symm
          rw [Polynomial.natDegree_X_pow_sub_C, ← hdeg_eq, hm]
        exact h1.trans h2.symm
      · have hlt1 : f₁.natDegree < m := lt_of_le_of_ne hdeg1_le hm
        have hmem1 : polyToCodeword m f₁ ∈ cyclicCodeOfGenPoly m f₁ := by
          rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hlt1]
        rw [hcode, mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hlt1]
          at hmem1
        exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
          hf₂m hf₁m hmem1 (le_of_eq hdeg_eq),
    by
      let _ := Fintype.ofFinite Fq
      rintro ⟨D, hD⟩
      by_cases hbot : D = ⊥
      · refine ⟨⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (NeZero.ne m), dvd_rfl⟩, ?_⟩
        ext1
        exact cyclicCodeOfGenPoly_X_pow_sub_one.trans hbot.symm
      · classical
        have hex : ∃ v ∈ D, v ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hbot
          ext v
          simp only [Submodule.mem_bot]
          exact ⟨fun hv ↦ hall v hv, fun hv ↦ hv ▸ D.zero_mem⟩
        let degSet : Finset ℕ :=
          (Finset.univ.filter (fun v : Fin m → Fq ↦ v ∈ D ∧ v ≠ 0)).image
            (fun v ↦ (codewordToPoly v).natDegree)
        have hne_deg : degSet.Nonempty := by
          obtain ⟨v, hv, hv0⟩ := hex
          exact ⟨(codewordToPoly v).natDegree,
            Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hv0⟩, rfl⟩⟩
        obtain ⟨u₀, hu₀_mem, hu₀_deg⟩ :=
          Finset.mem_image.mp (Finset.min'_mem degSet hne_deg)
        have hu₀D : u₀ ∈ D := (Finset.mem_filter.mp hu₀_mem).2.1
        have hu₀0 : u₀ ≠ 0 := (Finset.mem_filter.mp hu₀_mem).2.2
        have hmin_deg : ∀ v ∈ D, v ≠ 0 →
            (codewordToPoly u₀).natDegree ≤ (codewordToPoly v).natDegree := by
          intro v hv hv0
          rw [hu₀_deg]
          exact Finset.min'_le degSet _
            (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hv0⟩, rfl⟩)
        set p₀ := codewordToPoly u₀
        have hp₀0 : p₀ ≠ 0 := by
          intro h
          apply hu₀0
          apply codewordToPoly_injective
          dsimp only [p₀] at h
          rw [h, map_zero]
        set c := (p₀.leadingCoeff)⁻¹
        set u := c • u₀
        have huD : u ∈ D := D.smul_mem c hu₀D
        set g := Polynomial.C c * p₀
        have hg_eq : codewordToPoly u = g := by
          dsimp only [u, g]
          rw [map_smul, Polynomial.smul_eq_C_mul]
        have hg_monic : g.Monic := by
          dsimp only [g, c]
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp₀0)]
        have hrem_zero : ∀ f : Polynomial Fq,
            (∃ v ∈ D, (Polynomial.X ^ m - 1 : Polynomial Fq) ∣ f - codewordToPoly v) →
              f % g = 0 := by
          intro f ⟨v, hv, hdvd⟩
          by_cases hg_deg0 : g.natDegree = 0
          · have hg1 : g = 1 := by
              have hgC := Polynomial.eq_C_of_natDegree_eq_zero hg_deg0
              have hlc : g.coeff 0 = 1 := by
                have := hg_monic.leadingCoeff
                rwa [hgC, Polynomial.leadingCoeff_C] at this
              rw [hgC, hlc, map_one]
            rw [hg1, EuclideanDomain.mod_one]
          · by_contra hr0
            set r := f % g
            have hdiv : g * (f / g) + r = f := EuclideanDomain.div_add_mod f g
            obtain ⟨w₁, hw₁, hdw₁⟩ := exists_codeword_poly_mul_mod hD huD (f / g)
            rw [hg_eq, mul_comm (f / g) g] at hdw₁
            have hr_lt_g : r.natDegree < g.natDegree := Polynomial.natDegree_mod_lt f hg_deg0
            have hg_lt_m : g.natDegree < m := by
              rw [← hg_eq]
              exact natDegree_codewordToPoly_lt u
            have hr_sub : r = f - g * (f / g) := by
              calc r = (g * (f / g) + r) - g * (f / g) := by ring
                _ = f - g * (f / g) := by rw [hdiv]
            by_cases hvw0 : v - w₁ = 0
            · have hvw_eq : v = w₁ := sub_eq_zero.mp hvw0
              have hdvd_r : Polynomial.X ^ m - 1 ∣ r := by
                have hdiff : r = (f - codewordToPoly v) -
                    (g * (f / g) - codewordToPoly w₁) := by rw [hvw_eq, hr_sub]; ring
                rw [hdiff]
                exact dvd_sub hdvd hdw₁
              exact hr0 (eq_zero_of_dvd_X_pow_sub_one_of_natDegree_lt hdvd_r
                (lt_trans hr_lt_g hg_lt_m))
            · have hdvd_r : Polynomial.X ^ m - 1 ∣ r - codewordToPoly (v - w₁) := by
                have hdiff : r - codewordToPoly (v - w₁) =
                    (f - codewordToPoly v) - (g * (f / g) - codewordToPoly w₁) := by
                  rw [map_sub, hr_sub]; ring
                rw [hdiff]
                exact dvd_sub hdvd hdw₁
              have hr_lt_m : (r - codewordToPoly (v - w₁)).natDegree < m :=
                lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
                  (max_lt (lt_trans hr_lt_g hg_lt_m) (natDegree_codewordToPoly_lt _))
              have hr_eq : r = codewordToPoly (v - w₁) :=
                sub_eq_zero.mp (eq_zero_of_dvd_X_pow_sub_one_of_natDegree_lt hdvd_r hr_lt_m)
              rw [hr_eq] at hr_lt_g
              have hmin := hmin_deg (v - w₁) (D.sub_mem hv hw₁) hvw0
              have hg_le_p0 : g.natDegree ≤ p₀.natDegree := by
                calc g.natDegree ≤ (Polynomial.C c).natDegree + p₀.natDegree :=
                      Polynomial.natDegree_mul_le
                  _ = p₀.natDegree := by simp
              omega
        have hg_dvd : g ∣ Polynomial.X ^ m - 1 :=
          EuclideanDomain.mod_eq_zero.mp
            (hrem_zero (Polynomial.X ^ m - 1) ⟨0, D.zero_mem, by simp⟩)
        refine ⟨⟨g, hg_monic, hg_dvd⟩, ?_⟩
        refine Subtype.ext (SetLike.ext fun v ↦ ?_)
        dsimp only
        rw [mem_cyclicCodeOfGenPoly]
        refine ⟨?_, fun hv ↦ EuclideanDomain.mod_eq_zero.mp
          (hrem_zero (codewordToPoly v) ⟨v, hv, by simp⟩)⟩
        rintro ⟨q, hq⟩
        obtain ⟨w, hw, hdw⟩ := exists_codeword_poly_mul_mod hD huD q
        rw [hg_eq, mul_comm q g, ← hq] at hdw
        have hlt : (codewordToPoly v - codewordToPoly w).natDegree < m :=
          lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
            (max_lt (natDegree_codewordToPoly_lt v) (natDegree_codewordToPoly_lt w))
        have hvw : v = w := codewordToPoly_injective
          (sub_eq_zero.mp (eq_zero_of_dvd_X_pow_sub_one_of_natDegree_lt hdw hlt))
        exact hvw ▸ hw⟩

/-- Theorem 3.7: Let $2n = p^\ell n_0$ where $p = \mathrm{ringChar}(\mathbb{F}_q)$,
$\ell \ge 0$, $n_0 > 0$, $\gcd(n_0, p) = 1$, and $x^{n_0} - 1 = \prod_{i=0}^{t-1} g_i(x)$ into
distinct monic irreducibles over $\mathbb{F}_q$. Then there are $(p^\ell + 1)^t$ distinct
$\mathbb{F}_q$-linear additive conjucyclic codes of length $n$ over $\mathbb{F}_{q^2}$. -/
theorem card_conjucyclicCodes_eq_pow_factors {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1))
    {n p ℓ n₀ t : ℕ} (hn : 0 < n) (hp : p = ringChar Fq) (h2n : 2 * n = p ^ ℓ * n₀)
    (g : Fin t → Polynomial Fq) (hg_monic : ∀ i, (g i).Monic)
    (hg_irred : ∀ i, Irreducible (g i)) (hg_inj : Function.Injective g)
    (hfac : Polynomial.X ^ n₀ - 1 = ∏ i : Fin t, g i) :
    Nat.card {C : Submodule Fq (Fin n → Fq2) // IsConjucyclicCode C} = (p ^ ℓ + 1) ^ t := by
  have : NeZero (2 * n) := ⟨by omega⟩
  let ψ := traceFlatEquiv hq2 hβ n
  have hcancel1 : ∀ C : Submodule Fq (Fin n → Fq2),
      (C.map ψ.toLinearMap).map ψ.symm.toLinearMap = C := by
    intro C; ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
      fun hx ↦ ⟨ψ x, ⟨x, hx, rfl⟩, ψ.symm_apply_apply x⟩⟩
  have hcancel2 : ∀ D : LinearCode Fq (Fin (2 * n)),
      (D.map ψ.symm.toLinearMap).map ψ.toLinearMap = D := by
    intro D; ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
      fun hx ↦ ⟨ψ.symm x, ⟨x, hx, rfl⟩, ψ.apply_symm_apply x⟩⟩
  have e₁ : {C : Submodule Fq (Fin n → Fq2) // IsConjucyclicCode C} ≃
      {D : LinearCode Fq (Fin (2 * n)) // IsCyclicCode D} :=
    { toFun := fun C ↦
        ⟨C.1.map ψ.toLinearMap, (isConjucyclicCode_iff_isCyclicCode hq2 hβ C.1).mp C.2⟩
      invFun := fun D ↦ ⟨D.1.map ψ.symm.toLinearMap, by
        rw [isConjucyclicCode_iff_isCyclicCode hq2 hβ, hcancel2]
        exact D.2⟩
      left_inv := fun C ↦ Subtype.ext (hcancel1 C.1)
      right_inv := fun D ↦ Subtype.ext (hcancel2 D.1) }
  have hprod := X_pow_two_mul_sub_one_eq_prod h2n hp g hfac
  have e₂ := cyclicCodeEquivMonicDivisor (Fq := Fq) (2 * n)
  have e₃ := (monicDvdEquiv g hg_monic hg_irred hg_inj hprod).symm
  rw [Nat.card_congr ((e₁.trans e₂).trans e₃)]
  simp

/-- `Fintype.card` version of Theorem 3.7 (`card_conjucyclicCodes_eq_pow_factors`). -/
theorem fintypeCard_conjucyclicCodes_eq_pow_factors {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1))
    {n p ℓ n₀ t : ℕ}
    [Fintype {C : Submodule Fq (Fin n → Fq2) // IsConjucyclicCode C}]
    (hn : 0 < n) (hp : p = ringChar Fq) (h2n : 2 * n = p ^ ℓ * n₀)
    (g : Fin t → Polynomial Fq) (hg_monic : ∀ i, (g i).Monic)
    (hg_irred : ∀ i, Irreducible (g i)) (hg_inj : Function.Injective g)
    (hfac : Polynomial.X ^ n₀ - 1 = ∏ i : Fin t, g i) :
    Fintype.card {C : Submodule Fq (Fin n → Fq2) // IsConjucyclicCode C} = (p ^ ℓ + 1) ^ t := by
  rw [← Nat.card_eq_fintype_card]
  exact card_conjucyclicCodes_eq_pow_factors hq2 hβ hn hp h2n g hg_monic hg_irred hg_inj hfac

end Enumeration

/-! ### Sections 3–4 definitions: polynomial vectors, reciprocal polynomial, and matrices -/

section MatrixDefinitions

/-- The length-$2n$ vector $V_{f(x)} = (f_0, f_1, \dots, f_{2n-1}) \in \mathbb{F}_q^{2n}$
attached to a polynomial $f(x) \in \mathbb{F}_q[x]$ (`Template-AIMS_Mathematics.tex`, line 415). -/
def polyVec (Fq : Type*) [Semiring Fq] (n : ℕ) (f : Polynomial Fq) : Fin (2 * n) → Fq :=
  polyToCodeword (2 * n) f

/-- Definitional unfolding of `polyVec`. -/
theorem polyVec_def (Fq : Type*) [Semiring Fq] (n : ℕ) (f : Polynomial Fq) :
    polyVec Fq n f = polyToCodeword (2 * n) f := by
  simp [polyVec]

/-- Coordinate evaluation of `polyVec`. -/
@[simp]
theorem polyVec_apply (Fq : Type*) [Semiring Fq] (n : ℕ) (f : Polynomial Fq) (i : Fin (2 * n)) :
    polyVec Fq n f i = f.coeff (i : ℕ) := by
  simp [polyVec, polyToCodeword_apply]

/-- The vector $W_{f(x)} = \Psi_\beta^{-1}(V_{f(x)}) \in \mathbb{F}_{q^2}^n$ attached to
$f(x) \in \mathbb{F}_q[x]$ (cf. Theorem 3.9, `Template-AIMS_Mathematics.tex`, line 421). -/
noncomputable def polyConjVec {Fq Fq2 : Type*} [Field Fq] [Fintype Fq] [Field Fq2] [Fintype Fq2]
    [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) {β : Fq2}
    (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) (f : Polynomial Fq) :
    Fin n → Fq2 :=
  (traceFlatEquiv hq2 hβ n).symm (polyVec Fq n f)

/-- Definitional unfolding of `polyConjVec`. -/
theorem polyConjVec_def {Fq Fq2 : Type*} [Field Fq] [Fintype Fq] [Field Fq2] [Fintype Fq2]
    [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) {β : Fq2}
    (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) (f : Polynomial Fq) :
    polyConjVec hq2 hβ n f = (traceFlatEquiv hq2 hβ n).symm (polyVec Fq n f) := by
  simp [polyConjVec]

/-- Applying $\Psi$ to $W_{f(x)}$ recovers $V_{f(x)}$. -/
@[simp]
theorem traceFlatEquiv_polyConjVec {Fq Fq2 : Type*} [Field Fq] [Fintype Fq] [Field Fq2]
    [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) {β : Fq2}
    (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) (f : Polynomial Fq) :
    traceFlatEquiv hq2 hβ n (polyConjVec hq2 hβ n f) = polyVec Fq n f :=
  (traceFlatEquiv hq2 hβ n).apply_symm_apply _

/-- The normalized reciprocal polynomial $h^*(x) = h_{\mathrm{lc}}^{-1} x^{\deg h} h(1/x)$
(`Template-AIMS_Mathematics.tex`, line 603). -/
noncomputable def reciprocalNormPoly {Fq : Type*} [Field Fq] (h : Polynomial Fq) : Polynomial Fq :=
  Polynomial.C (h.leadingCoeff)⁻¹ * h.reverse

/-- Definitional unfolding of `reciprocalNormPoly`. -/
theorem reciprocalNormPoly_def {Fq : Type*} [Field Fq] (h : Polynomial Fq) :
    reciprocalNormPoly h = Polynomial.C (h.leadingCoeff)⁻¹ * h.reverse := by
  simp [reciprocalNormPoly]

/-- For a monic polynomial $h$, `reciprocalNormPoly h` coincides with `h.reverse`. -/
@[simp]
theorem reciprocalNormPoly_of_monic {Fq : Type*} [Field Fq] {h : Polynomial Fq}
    (hh : h.Monic) :
    reciprocalNormPoly h = h.reverse := by
  simp [reciprocalNormPoly, hh.leadingCoeff]

private lemma splitHalfEquiv_symm_fst {R : Type*} [Semiring R] {n : ℕ}
    (v : Fin (2 * n) → R) (i : Fin n) :
    ((splitHalfEquiv R n).symm v).1 i = v ⟨i, by omega⟩ := by
  have h := congrFun ((splitHalfEquiv R n).apply_symm_apply v) ⟨i, by omega⟩
  simpa [splitHalfEquiv_apply_left] using h

private lemma splitHalfEquiv_symm_snd {R : Type*} [Semiring R] {n : ℕ}
    (v : Fin (2 * n) → R) (i : Fin n) :
    ((splitHalfEquiv R n).symm v).2 i = v ⟨n + i, by omega⟩ := by
  have h := congrFun ((splitHalfEquiv R n).apply_symm_apply v) ⟨n + i, by omega⟩
  simpa [splitHalfEquiv_apply_right] using h

/-- The linear transformation $\tau : \mathbb{F}_q^{2n} \to \mathbb{F}_q^{2n}$ given by
$\tau(v_0,\dots,v_{2n-1}) = (-v_n,\dots,-v_{2n-1}, v_0,\dots,v_{n-1})$
(Lemma 4.6, `Template-AIMS_Mathematics.tex`, lines 617–621). -/
def symplecticSwap (Fq : Type*) [Ring Fq] (n : ℕ) :
    (Fin (2 * n) → Fq) →ₗ[Fq] (Fin (2 * n) → Fq) where
  toFun v :=
    splitHalfEquiv Fq n (-((splitHalfEquiv Fq n).symm v).2, ((splitHalfEquiv Fq n).symm v).1)
  map_add' u v := by
    have hp : (-((splitHalfEquiv Fq n).symm (u + v)).2, ((splitHalfEquiv Fq n).symm (u + v)).1) =
        (-((splitHalfEquiv Fq n).symm u).2, ((splitHalfEquiv Fq n).symm u).1) +
          (-((splitHalfEquiv Fq n).symm v).2, ((splitHalfEquiv Fq n).symm v).1) := by
      ext i <;> simp [map_add, add_comm]
    rw [hp, map_add]
  map_smul' c v := by
    have hp : (-((splitHalfEquiv Fq n).symm (c • v)).2, ((splitHalfEquiv Fq n).symm (c • v)).1) =
        c • (-((splitHalfEquiv Fq n).symm v).2, ((splitHalfEquiv Fq n).symm v).1) := by
      ext i <;> simp [map_smul, Pi.smul_apply, smul_neg]
    rw [hp, map_smul, RingHom.id_apply]

/-- Action of `symplecticSwap` on the first $n$ coordinates. -/
@[simp]
theorem symplecticSwap_apply_left (Fq : Type*) [Ring Fq] {n : ℕ}
    (v : Fin (2 * n) → Fq) (i : Fin n) :
    symplecticSwap Fq n v ⟨i, by omega⟩ = -v ⟨n + i, by omega⟩ := by
  dsimp only [symplecticSwap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [splitHalfEquiv_apply_left]
  exact congrArg Neg.neg (splitHalfEquiv_symm_snd v i)

/-- Action of `symplecticSwap` on the last $n$ coordinates. -/
@[simp]
theorem symplecticSwap_apply_right (Fq : Type*) [Ring Fq] {n : ℕ}
    (v : Fin (2 * n) → Fq) (i : Fin n) :
    symplecticSwap Fq n v ⟨n + i, by omega⟩ = v ⟨i, by omega⟩ := by
  dsimp only [symplecticSwap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [splitHalfEquiv_apply_right]
  exact splitHalfEquiv_symm_fst v i

/-- Applying `symplecticSwap` twice negates the vector. -/
@[simp]
theorem symplecticSwap_symplecticSwap (Fq : Type*) [Ring Fq] (n : ℕ) (v : Fin (2 * n) → Fq) :
    symplecticSwap Fq n (symplecticSwap Fq n v) = -v := by
  ext k
  rcases k with ⟨m, hm⟩
  by_cases hlt : m < n
  · have hk : (⟨m, hm⟩ : Fin (2 * n)) = ⟨(⟨m, hlt⟩ : Fin n), by omega⟩ := rfl
    rw [hk, symplecticSwap_apply_left, symplecticSwap_apply_right, Pi.neg_apply]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = n + j := ⟨m - n, by omega⟩
    have hj : j < n := by omega
    have hk : (⟨n + j, hm⟩ : Fin (2 * n)) = ⟨n + (⟨j, hj⟩ : Fin n), by omega⟩ := rfl
    rw [hk, symplecticSwap_apply_right, symplecticSwap_apply_left, Pi.neg_apply]

/-- `symplecticSwap` is injective. -/
theorem symplecticSwap_injective (Fq : Type*) [Ring Fq] (n : ℕ) :
    Function.Injective (symplecticSwap Fq n) := by
  intro u v h
  have h2 := congrArg (symplecticSwap Fq n) h
  simp only [symplecticSwap_symplecticSwap] at h2
  exact neg_injective h2

/-- The $(2n - k) \times n$ additive generator matrix $\widehat{G}$ of the conjucyclic code
corresponding to generator polynomial $g(x)$ of degree $k$, with row $i$ equal to
$T^i(W_{g(x)})$ (Theorem 3.9, `Template-AIMS_Mathematics.tex`, lines 417–427). -/
noncomputable def conjucyclicGenMatrix {Fq Fq2 : Type*} [Field Fq] [Fintype Fq] [Field Fq2]
    [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) {β : Fq2}
    (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) (g : Polynomial Fq) :
    Matrix (Fin (2 * n - g.natDegree)) (Fin n) Fq2 :=
  Matrix.of fun i ↦ (conjucyclicShift Fq Fq2 n)^[i] (polyConjVec hq2 hβ n g)

/-- Row evaluation of `conjucyclicGenMatrix`. -/
@[simp]
theorem conjucyclicGenMatrix_row {Fq Fq2 : Type*} [Field Fq] [Fintype Fq] [Field Fq2]
    [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) {β : Fq2}
    (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) (g : Polynomial Fq)
    (i : Fin (2 * n - g.natDegree)) :
    conjucyclicGenMatrix hq2 hβ n g i =
      (conjucyclicShift Fq Fq2 n)^[i] (polyConjVec hq2 hβ n g) := by
  ext j; simp [conjucyclicGenMatrix]

/-- The $k \times 2n$ generator matrix $H_s$ of the symplectic dual $\mathscr{D}^{\perp_s}$ of
$\mathscr{D} = \langle g(x) \rangle$, with row $i$ equal to $\tau(\sigma^i(V_{h^*(x)}))$ where
$h(x) = (x^{2n} - 1) / g(x)$ (Lemma 4.6, `Template-AIMS_Mathematics.tex`, lines 607–616). -/
noncomputable def cyclicSymplecticDualGenMatrix (Fq : Type*) [Field Fq] (n : ℕ)
    (g : Polynomial Fq) : Matrix (Fin g.natDegree) (Fin (2 * n)) Fq :=
  Matrix.of fun i ↦
    symplecticSwap Fq n
      ((cyclicShift Fq (2 * n))^[i]
        (polyVec Fq n (reciprocalNormPoly ((Polynomial.X ^ (2 * n) - 1) / g))))

/-- Row evaluation of `cyclicSymplecticDualGenMatrix`. -/
@[simp]
theorem cyclicSymplecticDualGenMatrix_row (Fq : Type*) [Field Fq] (n : ℕ)
    (g : Polynomial Fq) (i : Fin g.natDegree) :
    cyclicSymplecticDualGenMatrix Fq n g i =
      symplecticSwap Fq n
        ((cyclicShift Fq (2 * n))^[i]
          (polyVec Fq n (reciprocalNormPoly ((Polynomial.X ^ (2 * n) - 1) / g)))) := by
  ext j; simp [cyclicSymplecticDualGenMatrix]

/-- The $k \times n$ matrix $\widehat{H}_a$ over $\mathbb{F}_{q^2}$ with row $i$ equal to
$\Psi_\beta^{-1}(\tau(\sigma^i(V_{h^*(x)})))$ (Theorem 4.7 / Eq. (4.2),
`Template-AIMS_Mathematics.tex`, lines 640–650). -/
noncomputable def conjucyclicParityCheckMatrix {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) {β : Fq2}
    (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) (g : Polynomial Fq) :
    Matrix (Fin g.natDegree) (Fin n) Fq2 :=
  Matrix.of fun i ↦
    (traceFlatEquiv hq2 hβ n).symm (cyclicSymplecticDualGenMatrix Fq n g i)

/-- Row evaluation of `conjucyclicParityCheckMatrix`. -/
@[simp]
theorem conjucyclicParityCheckMatrix_row {Fq Fq2 : Type*} [Field Fq] [Fintype Fq] [Field Fq2]
    [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) {β : Fq2}
    (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) (g : Polynomial Fq)
    (i : Fin g.natDegree) :
    conjucyclicParityCheckMatrix hq2 hβ n g i =
      (traceFlatEquiv hq2 hβ n).symm (cyclicSymplecticDualGenMatrix Fq n g i) := by
  ext j; simp [conjucyclicParityCheckMatrix]

end MatrixDefinitions

/-! ### Theorem 3.9: Additive generator matrix of a conjucyclic code -/

section GeneratorMatrix

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) :
    (∑ j ∈ s, f j).coeff d = ∑ j ∈ s, (f j).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma linearIndependent_of_distinct_natDegree {Fq : Type*} [Field Fq] {k : ℕ}
    (p : Fin k → Polynomial Fq) (hp0 : ∀ i, p i ≠ 0)
    (hdeg : Function.Injective (fun i ↦ (p i).natDegree)) :
    LinearIndependent Fq p := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha
  by_contra hne
  have hsupp : (Finset.univ.filter (fun i : Fin k ↦ a i ≠ 0)).Nonempty := by
    rw [Finset.filter_nonempty_iff]
    by_contra hall
    push Not at hall
    exact hne (fun i ↦ hall i (Finset.mem_univ i))
  let S := Finset.univ.filter (fun i : Fin k ↦ a i ≠ 0)
  let D := S.image (fun i ↦ (p i).natDegree)
  have hD : D.Nonempty := hsupp.image _
  obtain ⟨i₀, hi₀S, hi₀D⟩ := Finset.mem_image.mp (Finset.max'_mem D hD)
  have hai₀ : a i₀ ≠ 0 := by
    dsimp only [S] at hi₀S
    exact (Finset.mem_filter.mp hi₀S).2
  have hmax : ∀ j ∈ S, j ≠ i₀ → (p j).natDegree < (p i₀).natDegree := by
    intro j hjS hji₀
    have hle : (p j).natDegree ≤ (p i₀).natDegree := by
      rw [hi₀D]
      exact Finset.le_max' D _ (Finset.mem_image_of_mem _ hjS)
    exact lt_of_le_of_ne hle (fun heq ↦ hji₀ (hdeg heq))
  have hsum_eq : (∑ i : Fin k, a i • p i) =
      a i₀ • p i₀ + ∑ j ∈ S.erase i₀, a j • p j := by
    rw [← Finset.sum_subset (Finset.subset_univ S)
      (fun j _ hjS ↦ by simp [S] at hjS; simp [hjS])]
    exact (Finset.add_sum_erase S (fun i ↦ a i • p i) hi₀S).symm
  have hcoeff0 := congrArg (fun q : Polynomial Fq ↦ q.coeff (p i₀).natDegree) ha
  rw [hsum_eq, Polynomial.coeff_add, Polynomial.coeff_zero, coeff_finset_sum] at hcoeff0
  have hrest0 : (∑ j ∈ S.erase i₀, (a j • p j).coeff (p i₀).natDegree) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨hji₀, hjS⟩ := Finset.mem_erase.mp hj
    rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hmax j hjS hji₀), mul_zero]
  rw [hrest0, add_zero, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_natDegree] at hcoeff0
  rcases mul_eq_zero.mp hcoeff0 with ha0 | hlc0
  · exact hai₀ ha0
  · exact Polynomial.leadingCoeff_ne_zero.mpr (hp0 i₀) hlc0

private lemma cyclicShift_iterate_polyToCodeword {Fq : Type*} [Field Fq] {m : ℕ} [NeZero m]
    (f : Polynomial Fq) :
    ∀ k : ℕ, f.natDegree + k < m →
      (cyclicShift Fq m)^[k] (polyToCodeword m f) = polyToCodeword m (Polynomial.X ^ k * f)
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Function.iterate_succ_apply', cyclicShift_iterate_polyToCodeword f k (by omega)]
    have hdeg_k : (Polynomial.X ^ k * f).natDegree < m - 1 := by
      calc (Polynomial.X ^ k * f).natDegree
          ≤ (Polynomial.X ^ k : Polynomial Fq).natDegree + f.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ k + f.natDegree := Nat.add_le_add_right (Polynomial.natDegree_X_pow_le k) _
        _ < m - 1 := by omega
    have hlast : polyToCodeword m (Polynomial.X ^ k * f)
        ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ = 0 := by
      rw [polyToCodeword_apply]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_k
    apply codewordToPoly_injective
    rw [codewordToPoly_cyclicShift, hlast, map_zero, zero_mul, sub_zero,
      codewordToPoly_polyToCodeword_of_natDegree_lt (n := m) (lt_trans hdeg_k (by omega)),
      codewordToPoly_polyToCodeword_of_natDegree_lt (n := m)]
    · rw [pow_succ', mul_assoc]
    · calc (Polynomial.X ^ (k + 1) * f).natDegree
          ≤ (Polynomial.X ^ (k + 1) : Polynomial Fq).natDegree + f.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (k + 1) + f.natDegree := Nat.add_le_add_right (Polynomial.natDegree_X_pow_le _) _
        _ < m := by omega

private lemma linearIndependent_cyclicShifts {Fq : Type*} [Field Fq] {m : ℕ} [NeZero m]
    {f : Polynomial Fq} (hf : f ∣ Polynomial.X ^ m - 1) :
    LinearIndependent Fq
      (fun i : Fin (m - f.natDegree) ↦ (cyclicShift Fq m)^[i] (polyToCodeword m f)) := by
  have hf0 : f ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hf
  have hdeg_le : f.natDegree ≤ m := natDegree_le_of_dvd_X_pow_sub_one hf
  have hrew : (fun i : Fin (m - f.natDegree) ↦ (cyclicShift Fq m)^[i] (polyToCodeword m f)) =
      fun i : Fin (m - f.natDegree) ↦ polyToCodeword m (Polynomial.X ^ (i : ℕ) * f) := by
    refine funext fun i ↦ ?_
    have hi : (i : ℕ) < m - f.natDegree := i.2
    exact cyclicShift_iterate_polyToCodeword f i (by omega)
  rw [hrew]
  refine LinearIndependent.of_comp codewordToPoly ?_
  have hcomp : (codewordToPoly ∘
      fun i : Fin (m - f.natDegree) ↦ polyToCodeword m (Polynomial.X ^ (i : ℕ) * f)) =
      fun i : Fin (m - f.natDegree) ↦ Polynomial.X ^ (i : ℕ) * f := by
    refine funext fun i ↦ ?_
    have hi : (i : ℕ) < m - f.natDegree := i.2
    have hdeg_lt : (Polynomial.X ^ (i : ℕ) * f).natDegree < m := by
      calc (Polynomial.X ^ (i : ℕ) * f).natDegree
          ≤ (Polynomial.X ^ (i : ℕ) : Polynomial Fq).natDegree + f.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (i : ℕ) + f.natDegree := Nat.add_le_add_right (Polynomial.natDegree_X_pow_le _) _
        _ < m := by omega
    simp only [Function.comp_apply]
    exact codewordToPoly_polyToCodeword_of_natDegree_lt hdeg_lt
  rw [hcomp]
  apply linearIndependent_of_distinct_natDegree
  · intro i
    exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hf0
  · intro i j hij
    dsimp only at hij
    rw [Polynomial.natDegree_X_pow_mul (i : ℕ) hf0,
      Polynomial.natDegree_X_pow_mul (j : ℕ) hf0] at hij
    exact Fin.ext (by omega)

private lemma span_cyclicShifts_eq_cyclicCodeOfGenPoly {Fq : Type*} [Field Fq] {m : ℕ} [NeZero m]
    {f : Polynomial Fq} (hf : f ∣ Polynomial.X ^ m - 1) :
    Submodule.span Fq
      (Set.range (fun i : Fin (m - f.natDegree) ↦ (cyclicShift Fq m)^[i] (polyToCodeword m f))) =
      cyclicCodeOfGenPoly m f := by
  have hli := linearIndependent_cyclicShifts hf
  have hdeg_le : f.natDegree ≤ m := natDegree_le_of_dvd_X_pow_sub_one hf
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : (i : ℕ) < m - f.natDegree := i.2
    have hdeg_lt : (Polynomial.X ^ (i : ℕ) * f).natDegree < m := by
      calc (Polynomial.X ^ (i : ℕ) * f).natDegree
          ≤ (Polynomial.X ^ (i : ℕ) : Polynomial Fq).natDegree + f.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (i : ℕ) + f.natDegree := Nat.add_le_add_right (Polynomial.natDegree_X_pow_le _) _
        _ < m := by omega
    dsimp only
    rw [SetLike.mem_coe, mem_cyclicCodeOfGenPoly,
      cyclicShift_iterate_polyToCodeword f i (by omega),
      codewordToPoly_polyToCodeword_of_natDegree_lt hdeg_lt]
    exact dvd_mul_left f _
  · rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_cyclicCodeOfGenPoly hf]

/-- Theorem 3.9: If $0 < n$ and $g(x) \mid x^{2n} - 1$, then `conjucyclicGenMatrix hq2 hβ n g` is an
additive generator matrix for the conjucyclic code
$\mathscr{C} = \Psi_\beta^{-1}(\langle g(x) \rangle)$. -/
theorem isAdditiveGeneratorMatrix_conjucyclicGenMatrix {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ} (hn : 0 < n)
    {g : Polynomial Fq} (hg : g ∣ Polynomial.X ^ (2 * n) - 1) :
    isAdditiveGeneratorMatrix Fq (conjucyclicGenMatrix hq2 hβ n g)
      ((cyclicCodeOfGenPoly (2 * n) g).map (traceFlatEquiv hq2 hβ n).symm.toLinearMap) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  let ψ := traceFlatEquiv hq2 hβ n
  have hrows : (fun i : Fin (2 * n - g.natDegree) ↦ conjucyclicGenMatrix hq2 hβ n g i) =
      fun i : Fin (2 * n - g.natDegree) ↦
        ψ.symm ((cyclicShift Fq (2 * n))^[i] (polyToCodeword (2 * n) g)) := by
    ext i j
    rw [conjucyclicGenMatrix_row, polyConjVec_def, polyVec_def]
    exact congrFun
      (traceFlatEquiv_symm_iterate_cyclicShift hq2 hβ n (polyToCodeword (2 * n) g) i).symm j
  rw [isAdditiveGeneratorMatrix_iff, hrows]
  refine ⟨?_, ?_⟩
  · exact (LinearMap.linearIndependent_iff ψ.symm.toLinearMap (LinearEquiv.ker ψ.symm)).mpr
      (linearIndependent_cyclicShifts hg)
  · have hrange :
        Set.range (fun i : Fin (2 * n - g.natDegree) ↦
          ψ.symm ((cyclicShift Fq (2 * n))^[i] (polyToCodeword (2 * n) g))) =
        ψ.symm.toLinearMap ''
          Set.range (fun i : Fin (2 * n - g.natDegree) ↦
            (cyclicShift Fq (2 * n))^[i] (polyToCodeword (2 * n) g)) := by
      ext x; simp
    rw [hrange, ← Submodule.map_span, span_cyclicShifts_eq_cyclicCodeOfGenPoly hg]

end GeneratorMatrix

/-! ### Lemma 4.6 and Theorem 4.7: Symplectic dual and alternating parity-check matrix -/

section ParityCheckMatrix

/-- Skew-symmetry of `symplecticInnerFlat`. -/
theorem symplecticInnerFlat_skew (Fq : Type*) [CommRing Fq] (n : ℕ) (u v : Fin (2 * n) → Fq) :
    symplecticInnerFlat Fq n u v = -symplecticInnerFlat Fq n v u := by
  simp only [symplecticInnerFlat_apply, ← Finset.sum_neg_distrib]
  congr 1; ext i; ring

/-- `symplecticInnerFlat` is additive in the left argument. -/
theorem symplecticInnerFlat_add_left (Fq : Type*) [CommRing Fq] (n : ℕ)
    (u₁ u₂ v : Fin (2 * n) → Fq) :
    symplecticInnerFlat Fq n (u₁ + u₂) v =
      symplecticInnerFlat Fq n u₁ v + symplecticInnerFlat Fq n u₂ v := by
  simp only [symplecticInnerFlat_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  congr 1; ext i; ring

/-- `symplecticInnerFlat` is `Fq`-homogeneous in the left argument. -/
theorem symplecticInnerFlat_smul_left (Fq : Type*) [CommRing Fq] (n : ℕ) (c : Fq)
    (u v : Fin (2 * n) → Fq) :
    symplecticInnerFlat Fq n (c • u) v = c * symplecticInnerFlat Fq n u v := by
  simp only [symplecticInnerFlat_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1; ext i; ring

/-- Key identity in Lemma 4.6 (`Template-AIMS_Mathematics.tex`, line 635):
$\langle d, \tau(w) \rangle_s = \langle d, w \rangle_e$. -/
theorem symplecticInnerFlat_symplecticSwap_right (Fq : Type*) [CommRing Fq] (n : ℕ)
    (d w : Fin (2 * n) → Fq) :
    symplecticInnerFlat Fq n d (symplecticSwap Fq n w) = d ⬝ᵥ w := by
  simp only [symplecticInnerFlat_apply, symplecticSwap_apply_left, symplecticSwap_apply_right,
    mul_neg, sub_neg_eq_add]
  have h2n : 2 * n = n + n := by omega
  have hsplit : d ⬝ᵥ w =
      (∑ i : Fin n, d ⟨i, by omega⟩ * w ⟨i, by omega⟩) +
        ∑ i : Fin n, d ⟨n + i, by omega⟩ * w ⟨n + i, by omega⟩ := by
    rw [dotProduct, ← Equiv.sum_comp (finCongr h2n.symm), Fin.sum_univ_add]
    rfl
  rw [hsplit, ← Finset.sum_add_distrib]

/-- The symplectic dual code $\mathscr{D}^{\perp_s} \le \mathbb{F}_q^{2n}$
(`Template-AIMS_Mathematics.tex`, Section 2, line 162). -/
def symplecticDualFlat (Fq : Type*) [CommRing Fq] (n : ℕ)
    (D : LinearCode Fq (Fin (2 * n))) : LinearCode Fq (Fin (2 * n)) where
  carrier := {w : Fin (2 * n) → Fq | ∀ d ∈ D, symplecticInnerFlat Fq n d w = 0}
  zero_mem' d _ := by simp [symplecticInnerFlat_apply]
  add_mem' {w₁ w₂} hw₁ hw₂ d hd := by
    have h1 := hw₁ d hd
    have h2 := hw₂ d hd
    simp only [symplecticInnerFlat_apply, Pi.add_apply] at h1 h2 ⊢
    have hsum :
        (∑ i : Fin n, (d ⟨i, by omega⟩ * (w₁ ⟨n + i, by omega⟩ + w₂ ⟨n + i, by omega⟩) -
            d ⟨n + i, by omega⟩ * (w₁ ⟨i, by omega⟩ + w₂ ⟨i, by omega⟩))) =
          (∑ i : Fin n, (d ⟨i, by omega⟩ * w₁ ⟨n + i, by omega⟩ -
              d ⟨n + i, by omega⟩ * w₁ ⟨i, by omega⟩)) +
          ∑ i : Fin n, (d ⟨i, by omega⟩ * w₂ ⟨n + i, by omega⟩ -
              d ⟨n + i, by omega⟩ * w₂ ⟨i, by omega⟩) := by
      rw [← Finset.sum_add_distrib]; congr 1; ext i; ring
    rw [hsum, h1, h2, add_zero]
  smul_mem' c {w} hw d hd := by
    have h1 := hw d hd
    simp only [symplecticInnerFlat_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    have hsum :
        (∑ i : Fin n, (d ⟨i, by omega⟩ * (c * w ⟨n + i, by omega⟩) -
            d ⟨n + i, by omega⟩ * (c * w ⟨i, by omega⟩))) =
          c * ∑ i : Fin n, (d ⟨i, by omega⟩ * w ⟨n + i, by omega⟩ -
              d ⟨n + i, by omega⟩ * w ⟨i, by omega⟩) := by
      rw [Finset.mul_sum]; congr 1; ext i; ring
    rw [hsum, h1, mul_zero]

/-- Membership characterization for `symplecticDualFlat`. -/
@[simp, grind =]
theorem mem_symplecticDualFlat {Fq : Type*} [CommRing Fq] {n : ℕ}
    {D : LinearCode Fq (Fin (2 * n))} {w : Fin (2 * n) → Fq} :
    w ∈ symplecticDualFlat Fq n D ↔ ∀ d ∈ D, symplecticInnerFlat Fq n d w = 0 :=
  Iff.rfl

/-- `symplecticDualFlat Fq n D = (Submodule.euclideanDual D).map (symplecticSwap Fq n)`. -/
theorem symplecticDualFlat_eq_map_euclideanDual (Fq : Type*) [CommRing Fq] (n : ℕ)
    (D : LinearCode Fq (Fin (2 * n))) :
    symplecticDualFlat Fq n D = (Submodule.euclideanDual D).map (symplecticSwap Fq n) := by
  ext z
  simp only [mem_symplecticDualFlat, Submodule.mem_map, Submodule.mem_euclideanDual]
  constructor
  · intro hz
    refine ⟨-symplecticSwap Fq n z, ?_, ?_⟩
    · intro d hd
      have h := hz d hd
      rw [← h, ← symplecticInnerFlat_symplecticSwap_right, map_neg,
        symplecticSwap_symplecticSwap, neg_neg]
    · rw [map_neg, symplecticSwap_symplecticSwap, neg_neg]
  · rintro ⟨w, hw, rfl⟩ d hd
    rw [symplecticInnerFlat_symplecticSwap_right]
    exact hw d hd

/-- Lemma 4.6: For $0 < n$ and $g(x) \mid x^{2n} - 1$, the matrix $H_s$
(`cyclicSymplecticDualGenMatrix Fq n g`) has $\mathbb{F}_q$-linearly independent rows spanning
$\mathscr{D}^{\perp_s}$ (where $\mathscr{D} = \langle g(x) \rangle$), and hence is a generator
matrix of $\mathscr{D}^{\perp_s}$. -/
theorem isGeneratorMatrix_symplecticDual_of_cyclic (Fq : Type*) [Field Fq] {n : ℕ} (hn : 0 < n)
    {g : Polynomial Fq} (hg : g ∣ Polynomial.X ^ (2 * n) - 1) :
    LinearIndependent Fq (fun i : Fin g.natDegree ↦ cyclicSymplecticDualGenMatrix Fq n g i) ∧
      Submodule.span Fq
        (Set.range (fun i : Fin g.natDegree ↦ cyclicSymplecticDualGenMatrix Fq n g i)) =
        symplecticDualFlat Fq n (cyclicCodeOfGenPoly (2 * n) g) ∧
      TauCeti.LinearCode.IsGeneratorMatrix
        (symplecticDualFlat Fq n (cyclicCodeOfGenPoly (2 * n) g))
        (cyclicSymplecticDualGenMatrix Fq n g) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  set h := (Polynomial.X ^ (2 * n) - 1) / g
  have hmul : h * g = Polynomial.X ^ (2 * n) - 1 := by
    rw [mul_comm]
    exact EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_X_pow_sub_one hg) hg
  have hh_dvd : h ∣ Polynomial.X ^ (2 * n) - 1 := ⟨g, hmul.symm⟩
  have hh0 : h ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hh_dvd
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  have hdeg_sum : h.natDegree + g.natDegree = 2 * n := by
    rw [← Polynomial.natDegree_mul hh0 hg0, hmul, ← Polynomial.C_1,
      Polynomial.natDegree_X_pow_sub_C]
  set hstar := reciprocalNormPoly h
  have hlc_ne0 : (h.leadingCoeff)⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hh0)
  let u : Fqˣ := Units.mk0 (h.leadingCoeff)⁻¹ hlc_ne0
  have hhstar_eq : hstar = Polynomial.C (u : Fq) * h.reverse := rfl
  have hhrev_dvd : h.reverse ∣ Polynomial.X ^ (2 * n) - 1 := reverse_dvd_X_pow_sub_one hmul
  have hhstar_dvd : hstar ∣ Polynomial.X ^ (2 * n) - 1 := by
    rw [hhstar_eq]
    refine dvd_trans ⟨Polynomial.C ((u⁻¹ : Fq)), ?_⟩ hhrev_dvd
    calc h.reverse = Polynomial.C ((u⁻¹ : Fq) * (u : Fq)) * h.reverse := by
          rw [inv_mul_cancel₀ (Units.ne_zero u), map_one, one_mul]
      _ = (Polynomial.C (u : Fq) * h.reverse) * Polynomial.C (u⁻¹ : Fq) := by
          rw [map_mul]; ring
  have hhstar_deg : hstar.natDegree = h.natDegree := by
    rw [hhstar_eq, Polynomial.natDegree_C_mul (Units.ne_zero u),
      natDegree_reverse_of_dvd_X_pow_sub_one hh_dvd]
  have hdeg_idx : 2 * n - hstar.natDegree = g.natDegree := by omega
  let eIdx : Fin g.natDegree ≃ Fin (2 * n - hstar.natDegree) := finCongr hdeg_idx.symm
  let baseRow : Fin g.natDegree → (Fin (2 * n) → Fq) :=
    fun i ↦ (cyclicShift Fq (2 * n))^[i] (polyVec Fq n hstar)
  have hbase_li : LinearIndependent Fq baseRow :=
    (linearIndependent_cyclicShifts hhstar_dvd).comp eIdx eIdx.injective
  have hbase_span : Submodule.span Fq (Set.range baseRow) =
      Submodule.euclideanDual (cyclicCodeOfGenPoly (2 * n) g) := by
    have hrange : Set.range baseRow =
        Set.range (fun j : Fin (2 * n - hstar.natDegree) ↦
          (cyclicShift Fq (2 * n))^[j] (polyToCodeword (2 * n) hstar)) := by
      ext x
      simp only [Set.mem_range, baseRow, polyVec_def]
      exact ⟨by rintro ⟨i, rfl⟩; exact ⟨eIdx i, rfl⟩,
        by rintro ⟨j, rfl⟩; exact ⟨eIdx.symm j, by simp [eIdx]⟩⟩
    rw [hrange, span_cyclicShifts_eq_cyclicCodeOfGenPoly hhstar_dvd, hhstar_eq,
      cyclicCodeOfGenPoly_C_mul_unit, ← euclideanDual_cyclicCodeOfGenPoly_of_dvd hg]
  have hrows_eq : (fun i : Fin g.natDegree ↦ cyclicSymplecticDualGenMatrix Fq n g i) =
      fun i : Fin g.natDegree ↦ symplecticSwap Fq n (baseRow i) := by
    ext i j; rw [cyclicSymplecticDualGenMatrix_row]
  have hli : LinearIndependent Fq
      (fun i : Fin g.natDegree ↦ cyclicSymplecticDualGenMatrix Fq n g i) := by
    rw [hrows_eq]
    exact hbase_li.map' (symplecticSwap Fq n)
      (LinearMap.ker_eq_bot_of_injective (symplecticSwap_injective Fq n))
  have hspan : Submodule.span Fq
      (Set.range (fun i : Fin g.natDegree ↦ cyclicSymplecticDualGenMatrix Fq n g i)) =
      symplecticDualFlat Fq n (cyclicCodeOfGenPoly (2 * n) g) := by
    have hrange : Set.range (fun i : Fin g.natDegree ↦ symplecticSwap Fq n (baseRow i)) =
        symplecticSwap Fq n '' Set.range baseRow := by ext x; simp
    rw [hrows_eq, hrange, ← Submodule.map_span, hbase_span,
      ← symplecticDualFlat_eq_map_euclideanDual]
  refine ⟨hli, hspan, ?_⟩
  rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows]
  exact hspan

private lemma alternatingDual_eq_map_symplecticDualFlat {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ}
    (C : Submodule Fq (Fin n → Fq2)) :
    alternatingDual hq2 β C =
      (symplecticDualFlat Fq n (C.map (traceFlatEquiv hq2 hβ n).toLinearMap)).map
        (traceFlatEquiv hq2 hβ n).symm.toLinearMap := by
  let ψ := traceFlatEquiv hq2 hβ n
  ext v
  simp only [mem_alternatingDual, Submodule.mem_map, LinearEquiv.coe_coe, mem_symplecticDualFlat]
  constructor
  · intro hv
    refine ⟨ψ v, ?_, ψ.symm_apply_apply v⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [symplecticInnerFlat_traceFlatEquiv hq2 hβ, hv u hu, neg_zero]
  · rintro ⟨w, hw, rfl⟩ u hu
    have h0 := hw (ψ u) ⟨u, hu, rfl⟩
    rw [← ψ.apply_symm_apply w, symplecticInnerFlat_traceFlatEquiv hq2 hβ, neg_eq_zero] at h0
    exact h0

/-- Theorem 4.7: For $0 < n$ and $g(x) \mid x^{2n} - 1$,
`conjucyclicParityCheckMatrix hq2 hβ n g` is an additive generator matrix of
$\mathscr{C}^{\perp_{a,\beta}}$ where $\mathscr{C} = \Psi_\beta^{-1}(\langle g(x) \rangle)$. -/
theorem isAdditiveGeneratorMatrix_alternatingDual {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ} (hn : 0 < n)
    {g : Polynomial Fq} (hg : g ∣ Polynomial.X ^ (2 * n) - 1) :
    isAdditiveGeneratorMatrix Fq (conjucyclicParityCheckMatrix hq2 hβ n g)
      (alternatingDual hq2 β
        ((cyclicCodeOfGenPoly (2 * n) g).map (traceFlatEquiv hq2 hβ n).symm.toLinearMap)) := by
  let ψ := traceFlatEquiv hq2 hβ n
  set D := cyclicCodeOfGenPoly (2 * n) g
  set C := D.map ψ.symm.toLinearMap
  have hCD : C.map ψ.toLinearMap = D := by
    ext x
    simp only [C, Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
      fun hx ↦ ⟨ψ.symm x, ⟨x, hx, rfl⟩, ψ.apply_symm_apply x⟩⟩
  obtain ⟨hli, hspan, _⟩ := isGeneratorMatrix_symplecticDual_of_cyclic Fq hn hg
  have hrows : (fun i : Fin g.natDegree ↦ conjucyclicParityCheckMatrix hq2 hβ n g i) =
      fun i : Fin g.natDegree ↦ ψ.symm (cyclicSymplecticDualGenMatrix Fq n g i) := by
    ext i j; rw [conjucyclicParityCheckMatrix_row]
  rw [isAdditiveGeneratorMatrix_iff, alternatingDual_eq_map_symplecticDualFlat hq2 hβ C, hCD,
    hrows]
  refine ⟨?_, ?_⟩
  · exact (LinearMap.linearIndependent_iff ψ.symm.toLinearMap (LinearEquiv.ker ψ.symm)).mpr hli
  · have hrange :
        Set.range (fun i : Fin g.natDegree ↦ ψ.symm (cyclicSymplecticDualGenMatrix Fq n g i)) =
        ψ.symm.toLinearMap ''
          Set.range (fun i : Fin g.natDegree ↦ cyclicSymplecticDualGenMatrix Fq n g i) := by
      ext x; simp
    rw [hrange, ← Submodule.map_span, hspan]

/-- Theorem 4.7 & Remark 4.8: $\widehat{H}_a$ is a parity-check matrix for
$\mathscr{C} = \Psi_\beta^{-1}(\langle g(x) \rangle)$ with respect to the alternating inner product:
$c \in \mathscr{C}$ if and only if $\langle (\widehat{H}_a)_i, c \rangle_{a,\beta} = 0$ for all
$0 \le i < \deg g$. -/
theorem mem_iff_alternatingInner_rows_eq_zero {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ} (hn : 0 < n)
    {g : Polynomial Fq} (hg : g ∣ Polynomial.X ^ (2 * n) - 1) (c : Fin n → Fq2) :
    c ∈ (cyclicCodeOfGenPoly (2 * n) g).map (traceFlatEquiv hq2 hβ n).symm.toLinearMap ↔
      ∀ i : Fin g.natDegree,
        alternatingInner hq2 β (conjucyclicParityCheckMatrix hq2 hβ n g i) c = 0 := by
  let ψ := traceFlatEquiv hq2 hβ n
  set D := cyclicCodeOfGenPoly (2 * n) g
  obtain ⟨_, hspan, _⟩ := isGeneratorMatrix_symplecticDual_of_cyclic Fq hn hg
  have hmem_C : c ∈ D.map ψ.symm.toLinearMap ↔ ψ c ∈ D := by
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨by rintro ⟨d, hd, rfl⟩; simpa using hd,
      fun hcD ↦ ⟨ψ c, hcD, ψ.symm_apply_apply c⟩⟩
  have hrow_rel : ∀ i : Fin g.natDegree,
      symplecticInnerFlat Fq n (cyclicSymplecticDualGenMatrix Fq n g i) (ψ c) =
        -alternatingInner hq2 β (conjucyclicParityCheckMatrix hq2 hβ n g i) c := by
    intro i
    have h1 := symplecticInnerFlat_traceFlatEquiv hq2 hβ n
      ((traceFlatEquiv hq2 hβ n).symm (cyclicSymplecticDualGenMatrix Fq n g i)) c
    rw [(traceFlatEquiv hq2 hβ n).apply_symm_apply] at h1
    have hrow : conjucyclicParityCheckMatrix hq2 hβ n g i =
        (traceFlatEquiv hq2 hβ n).symm (cyclicSymplecticDualGenMatrix Fq n g i) := by
      ext j; rw [conjucyclicParityCheckMatrix_row]
    rwa [hrow]
  rw [hmem_C, ← Submodule.euclideanDual_euclideanDual D, Submodule.mem_euclideanDual]
  constructor
  · intro hdual i
    have hrow_mem : cyclicSymplecticDualGenMatrix Fq n g i ∈ symplecticDualFlat Fq n D := by
      rw [← hspan]
      exact Submodule.subset_span ⟨i, rfl⟩
    rw [symplecticDualFlat_eq_map_euclideanDual, Submodule.mem_map] at hrow_mem
    obtain ⟨w, hw, hweq⟩ := hrow_mem
    have hinner : symplecticInnerFlat Fq n (cyclicSymplecticDualGenMatrix Fq n g i) (ψ c) = 0 := by
      rw [← hweq, symplecticInnerFlat_skew, symplecticInnerFlat_symplecticSwap_right,
        dotProduct_comm, hdual w hw, neg_zero]
    rw [hrow_rel i, neg_eq_zero] at hinner
    exact hinner
  · intro hall w hw
    have hsw : symplecticSwap Fq n w ∈ symplecticDualFlat Fq n D := by
      rw [symplecticDualFlat_eq_map_euclideanDual]
      exact Submodule.mem_map_of_mem hw
    rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hsw
    obtain ⟨a, ha⟩ := hsw
    have hinner : symplecticInnerFlat Fq n (symplecticSwap Fq n w) (ψ c) = 0 := by
      rw [← ha]
      induction (Finset.univ : Finset (Fin g.natDegree)) using Finset.induction_on with
      | empty => simp [symplecticInnerFlat_apply]
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, symplecticInnerFlat_add_left,
          symplecticInnerFlat_smul_left, ih, add_zero]
        have hj0 : symplecticInnerFlat Fq n (cyclicSymplecticDualGenMatrix Fq n g j) (ψ c) = 0 := by
          rw [hrow_rel j, hall j, neg_zero]
        rw [hj0, mul_zero]
    rw [symplecticInnerFlat_skew, symplecticInnerFlat_symplecticSwap_right, dotProduct_comm,
      neg_eq_zero] at hinner
    exact hinner

end ParityCheckMatrix

/-! ### Corollary 4.9, Corollary 4.10, and Remark 4.11: Characteristic 2 and $q = 2$ -/

section CharacteristicTwo

/-- In characteristic $2$, $\tau(\sigma(\vec{v})) = \sigma(\tau(\vec{v}))$
(Corollary 4.9, `Template-AIMS_Mathematics.tex`, line 680). -/
theorem symplecticSwap_comm_cyclicShift_of_char_two {Fq : Type*} [Field Fq]
    (hc : ringChar Fq = 2) (n : ℕ) (v : Fin (2 * n) → Fq) :
    symplecticSwap Fq n (cyclicShift Fq (2 * n) v) =
      cyclicShift Fq (2 * n) (symplecticSwap Fq n v) := by
  have hp_char : CharP Fq 2 := hc ▸ ringChar.charP Fq
  have h2 : (2 : Fq) = 0 := CharP.cast_eq_zero Fq 2
  have hneg : ∀ x : Fq, -x = x := fun x ↦
    neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul])
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    ext k
    rw [cyclicShift_apply]
    rcases k with ⟨r, hr⟩
    by_cases hr0 : r = 0
    · subst hr0
      have h0 : (⟨0, hr⟩ : Fin (2 * (m + 1))) = ⟨(0 : Fin (m + 1)), by omega⟩ := rfl
      rw [h0, symplecticSwap_apply_left, hneg]
      have hsymm : (cyclicShiftPerm (2 * (m + 1))).symm ⟨(0 : Fin (m + 1)), by omega⟩ =
          ⟨(m + 1) + (⟨m, by omega⟩ : Fin (m + 1)), by omega⟩ := by
        ext; rw [cyclicShiftPerm_symm_apply_val]
        simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hsymm, symplecticSwap_apply_right, cyclicShift_apply]
      congr 1; ext; rw [cyclicShiftPerm_symm_apply_val]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod]
      rw [show m + 1 + 0 + (2 * (m + 1) - 1) = m + 2 * (m + 1) by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · by_cases hrm : r < m + 1
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, r = j + 1 := ⟨r - 1, by omega⟩
        have hidx : (⟨j + 1, hr⟩ : Fin (2 * (m + 1))) =
            ⟨(⟨j + 1, hrm⟩ : Fin (m + 1)), by omega⟩ := rfl
        rw [hidx, symplecticSwap_apply_left, hneg]
        have hsymm : (cyclicShiftPerm (2 * (m + 1))).symm
            ⟨(⟨j + 1, hrm⟩ : Fin (m + 1)), by omega⟩ =
            ⟨(⟨j, by omega⟩ : Fin (m + 1)), by omega⟩ := by
          ext; rw [cyclicShiftPerm_symm_apply_val]; simp only
          rw [show j + 1 + (2 * (m + 1) - 1) = j + 2 * (m + 1) by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hsymm, symplecticSwap_apply_left, hneg, cyclicShift_apply]
        congr 1; ext; rw [cyclicShiftPerm_symm_apply_val]; simp only
        rw [show m + 1 + (j + 1) + (2 * (m + 1) - 1) = m + 1 + j + 2 * (m + 1) by omega,
          Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      · by_cases hreq : r = m + 1
        · subst hreq
          have hidx : (⟨m + 1, hr⟩ : Fin (2 * (m + 1))) =
              ⟨(m + 1) + (0 : Fin (m + 1)), by omega⟩ := by ext; simp
          rw [hidx, symplecticSwap_apply_right]
          have hsymm : (cyclicShiftPerm (2 * (m + 1))).symm
              ⟨(m + 1) + (0 : Fin (m + 1)), by omega⟩ =
              ⟨(⟨m, by omega⟩ : Fin (m + 1)), by omega⟩ := by
            ext; rw [cyclicShiftPerm_symm_apply_val]
            simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero]
            rw [show m + 1 + (2 * (m + 1) - 1) = m + 2 * (m + 1) by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsymm, symplecticSwap_apply_left, hneg, cyclicShift_apply]
          congr 1; ext; rw [cyclicShiftPerm_symm_apply_val]
          simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · obtain ⟨j, rfl⟩ : ∃ j : ℕ, r = (m + 1) + (j + 1) := ⟨r - (m + 2), by omega⟩
          have hj : j + 1 < m + 1 := by omega
          have hidx : (⟨(m + 1) + (j + 1), hr⟩ : Fin (2 * (m + 1))) =
              ⟨(m + 1) + (⟨j + 1, hj⟩ : Fin (m + 1)), by omega⟩ := rfl
          rw [hidx, symplecticSwap_apply_right]
          have hsymm : (cyclicShiftPerm (2 * (m + 1))).symm
              ⟨(m + 1) + (⟨j + 1, hj⟩ : Fin (m + 1)), by omega⟩ =
              ⟨(m + 1) + (⟨j, by omega⟩ : Fin (m + 1)), by omega⟩ := by
            ext; rw [cyclicShiftPerm_symm_apply_val]; simp only
            rw [show m + 1 + (j + 1) + (2 * (m + 1) - 1) = m + 1 + j + 2 * (m + 1) by omega,
              Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsymm, symplecticSwap_apply_right, cyclicShift_apply]
          congr 1; ext; rw [cyclicShiftPerm_symm_apply_val]; simp only
          rw [show j + 1 + (2 * (m + 1) - 1) = j + 2 * (m + 1) by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)

private lemma ringChar_eq_two_of_algebra {Fq Fq2 : Type*} [Field Fq] [Field Fq2] [Algebra Fq Fq2]
    (hc : ringChar Fq2 = 2) : ringChar Fq = 2 := by
  have hc2 : CharP Fq2 2 := hc ▸ ringChar.charP Fq2
  have hc1 : CharP Fq 2 := ⟨fun x ↦ by
    rw [← (algebraMap Fq Fq2).injective.eq_iff, map_natCast, map_zero]
    exact @CharP.cast_eq_zero_iff Fq2 _ 2 hc2 x⟩
  exact @ringChar.eq Fq _ 2 hc1

private lemma symplecticSwap_iterate_cyclicShift_of_char_two {Fq : Type*} [Field Fq]
    (hc : ringChar Fq = 2) (n : ℕ) (w : Fin (2 * n) → Fq) :
    ∀ k : ℕ, symplecticSwap Fq n ((cyclicShift Fq (2 * n))^[k] w) =
      (cyclicShift Fq (2 * n))^[k] (symplecticSwap Fq n w)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      symplecticSwap_comm_cyclicShift_of_char_two hc,
      symplecticSwap_iterate_cyclicShift_of_char_two hc n w k]

/-- Corollary 4.9: When $\mathrm{char}(\mathbb{F}_{q^2}) = 2$, the $i$-th row of the additive
parity-check matrix $\widehat{H}_a$ equals
$T^i(\Psi_\beta^{-1}(\tau(V_{h^*(x)})))$ where $h(x) = (x^{2n} - 1)/g(x)$. -/
theorem conjucyclicParityCheckMatrix_row_eq_charTwo {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1))
    (hc : ringChar Fq2 = 2) (n : ℕ) (g : Polynomial Fq) (i : Fin g.natDegree) :
    conjucyclicParityCheckMatrix hq2 hβ n g i =
      (conjucyclicShift Fq Fq2 n)^[i]
        ((traceFlatEquiv hq2 hβ n).symm
          (symplecticSwap Fq n
            (polyVec Fq n (reciprocalNormPoly ((Polynomial.X ^ (2 * n) - 1) / g))))) := by
  have hcFq := ringChar_eq_two_of_algebra (Fq := Fq) hc
  rw [conjucyclicParityCheckMatrix_row, cyclicSymplecticDualGenMatrix_row,
    symplecticSwap_iterate_cyclicShift_of_char_two hcFq,
    traceFlatEquiv_symm_iterate_cyclicShift hq2 hβ]

/-- Corollary 4.10: If $\mathrm{char}(\mathbb{F}_{q^2}) = 2$ and $\mathscr{C}$ is an additive
conjucyclic code over $\mathbb{F}_{q^2}$, then its alternating dual
$\mathscr{C}^{\perp_{a,\beta}}$ is also additive conjucyclic. -/
theorem isConjucyclicCode_alternatingDual_of_char_two {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1))
    (hc : ringChar Fq2 = 2) {n : ℕ} {C : Submodule Fq (Fin n → Fq2)}
    (hC : IsConjucyclicCode C) :
    IsConjucyclicCode (alternatingDual hq2 β C) := by
  have hcFq := ringChar_eq_two_of_algebra (Fq := Fq) hc
  let ψ := traceFlatEquiv hq2 hβ n
  set D := C.map ψ.toLinearMap
  have hD : IsCyclicCode D := (isConjucyclicCode_iff_isCyclicCode hq2 hβ C).mp hC
  have heuc : IsCyclicCode (Submodule.euclideanDual D) := hD.euclideanDual
  have hsymp : IsCyclicCode (symplecticDualFlat Fq n D) := by
    rw [symplecticDualFlat_eq_map_euclideanDual]
    rintro _ ⟨w, hw, rfl⟩
    rw [← symplecticSwap_comm_cyclicShift_of_char_two hcFq]
    exact Submodule.mem_map_of_mem (heuc w hw)
  rw [isConjucyclicCode_iff_isCyclicCode hq2 hβ, alternatingDual_eq_map_symplecticDualFlat hq2 hβ C]
  have hmap : ((symplecticDualFlat Fq n D).map ψ.symm.toLinearMap).map ψ.toLinearMap =
      symplecticDualFlat Fq n D := by
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
      fun hx ↦ ⟨ψ.symm x, ⟨x, hx, rfl⟩, ψ.apply_symm_apply x⟩⟩
  rw [hmap]
  exact hsymp

/-- Componentwise Frobenius conjugation equivalence $(c_0,\dots,c_{n-1}) \mapsto
(\bar{c}_0,\dots,\bar{c}_{n-1})$ on $\mathbb{F}_{q^2}^n$. -/
noncomputable def vecConjEquiv (Fq Fq2 : Type*) [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) (n : ℕ) :
    (Fin n → Fq2) ≃ₗ[Fq] (Fin n → Fq2) where
  toFun v i := conj Fq Fq2 (v i)
  invFun v i := conj Fq Fq2 (v i)
  left_inv v := by ext i; exact conj_conj hq2 (v i)
  right_inv v := by ext i; exact conj_conj hq2 (v i)
  map_add' u v := by ext i; exact map_add (conj Fq Fq2) (u i) (v i)
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, Algebra.smul_def, map_mul, conj_algebraMap]

/-- Coordinate evaluation of `vecConjEquiv`. -/
@[simp]
theorem vecConjEquiv_apply (Fq Fq2 : Type*) [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2) {n : ℕ}
    (v : Fin n → Fq2) (i : Fin n) :
    vecConjEquiv Fq Fq2 hq2 n v i = conj Fq Fq2 (v i) := by
  simp [vecConjEquiv]

/-- Remark 4.11 (Part 1): When $q = 2$, the trace-Euclidean dual $\mathscr{C}^{\mathrm{Tr}}$ equals
$(\mathscr{C}^{\perp_{a,\beta}})^2 =
\{(\bar{c}_0,\dots,\bar{c}_{n-1}) \mid c \in \mathscr{C}^{\perp_{a,\beta}}\}$,
where $\bar{x} = x^2$. -/
theorem traceEuclideanDual_eq_frobenius_alternatingDual {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    (hq : Fintype.card Fq = 2) {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1))
    {n : ℕ} (C : Submodule Fq (Fin n → Fq2)) :
    traceEuclideanDual Fq Fq2 C =
      (alternatingDual hq2 β C).map (vecConjEquiv Fq Fq2 hq2 n).toLinearMap := by
  ext v
  simp only [mem_traceEuclideanDual, Submodule.mem_map, LinearEquiv.coe_coe, mem_alternatingDual]
  constructor
  · intro hv
    refine ⟨vecConjEquiv Fq Fq2 hq2 n v, ?_, ?_⟩
    · intro u hu
      rw [alternatingInner_eq_trace_of_card_two hq2 hq hβ]
      have hsum : (∑ i : Fin n, u i * conj Fq Fq2 (vecConjEquiv Fq Fq2 hq2 n v i)) =
          ∑ i : Fin n, u i * v i := by
        congr 1; ext i
        simp only [vecConjEquiv_apply]
        rw [conj_conj hq2]
      rw [hsum]
      exact hv u hu
    · ext i
      simp only [vecConjEquiv_apply]
      rw [conj_conj hq2]
  · rintro ⟨w, hw, rfl⟩ u hu
    have h0 := hw u hu
    rw [alternatingInner_eq_trace_of_card_two hq2 hq hβ] at h0
    exact h0

/-- Remark 4.11 (Part 2): When $q = 2$ and $\mathscr{C}$ is a quaternary additive conjucyclic
code, its trace-Euclidean dual $\mathscr{C}^{\mathrm{Tr}}$ is also additive conjucyclic. -/
theorem isConjucyclicCode_traceEuclideanDual_of_card_two {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    (hq : Fintype.card Fq = 2) {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1))
    {n : ℕ} {C : Submodule Fq (Fin n → Fq2)} (hC : IsConjucyclicCode C) :
    IsConjucyclicCode (traceEuclideanDual Fq Fq2 C) := by
  have hcFq : CharP Fq 2 := by
    rcases FiniteField.card' (K := Fq) with ⟨p, hcp, m, hprime, hcard⟩
    have hp2 : p = 2 := by
      have hdvd : p ∣ 2 := hq ▸ hcard ▸ dvd_pow_self p m.ne_zero
      exact (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hdvd
    exact hp2 ▸ hcp
  have hcFq2 : CharP Fq2 2 := charP_of_injective_algebraMap (algebraMap Fq Fq2).injective 2
  have hrFq2 : ringChar Fq2 = 2 := ringChar.eq Fq2 2
  have halt : IsConjucyclicCode (alternatingDual hq2 β C) :=
    isConjucyclicCode_alternatingDual_of_char_two hq2 hβ hrFq2 hC
  rw [traceEuclideanDual_eq_frobenius_alternatingDual hq2 hq hβ, isConjucyclicCode_iff]
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨conjucyclicShift Fq Fq2 n w, isConjucyclicCode_iff.mp halt w hw, ?_⟩
  ext i
  simp only [LinearEquiv.coe_coe, vecConjEquiv_apply, conjucyclicShift_apply]
  split_ifs <;> rfl

end CharacteristicTwo

end Papers.arxiv_2007_03963
