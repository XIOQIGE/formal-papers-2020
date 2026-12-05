module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Varchenko, "Determinant of
   $\mathbb F_p$-hypergeometric solutions under ample reduction", arXiv:2010.11275,
   https://arxiv.org/abs/2010.11275. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_11275.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Order.PiLex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Leading Term of a Polynomial Solution of the $\mathbb{F}_p$-KZ Equations

This module formalizes Section 5 of Alexander Varchenko, *Determinant of
$\mathbb{F}_p$-hypergeometric solutions under ample reduction*
(`main.tex`, `arXiv:2010.11275v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2010_11275.sigmaLexLt`: the $\sigma$-lexicographical strict order $<_\sigma$ on
  monomial exponent vectors `Fin n →₀ ℕ` with $z_{\sigma(1)} >_\sigma \dots >_\sigma z_{\sigma(n)}$,
  shown to be a translation-invariant well-founded strict total order.
- `Papers.arxiv_2010_11275.scalarSigmaLeadMon`, `Papers.arxiv_2010_11275.scalarSigmaLeadCoeff`,
  `Papers.arxiv_2010_11275.scalarSigmaLeadTerm`, `Papers.arxiv_2010_11275.sigmaLeadMon`,
  `Papers.arxiv_2010_11275.sigmaLeadCoeff`, `Papers.arxiv_2010_11275.sigmaLeadTerm` (and their
  identity-permutation specializations `idLeadMon`, `idLeadCoeff`, `idLeadTerm`): $\sigma$-leading
  monomials, coefficients, and terms for scalar and vector polynomials, with multiplicativity and
  homogeneity APIs.
- `Papers.arxiv_2010_11275.omegaMatM`, `Papers.arxiv_2010_11275.sumOmegaMatM`,
  `Papers.arxiv_2010_11275.IsLeadingSystemSol`: the rescaled matrices $\Omega_{jl}^M$, partial
  sums $\Omega_j^M = \sum_{l > j} \Omega_{jl}^M$, and the leading-term algebraic system.
- `Papers.arxiv_2010_11275.kzSolution_idLeadCoeff_eq`,
  `Papers.arxiv_2010_11275.kzSolution_idLeadCoeff_omegaMatM`,
  `Papers.arxiv_2010_11275.isLeadingSystemSol_iff`,
  `Papers.arxiv_2010_11275.isLeadingSystemSol_sum_d`,
  `Papers.arxiv_2010_11275.homogeneous_kzSolution_deg_mod`,
  `Papers.arxiv_2010_11275.card_projective_leadingSystemSol`: the leading-term equations for
  polynomial KZ solutions, their exact classification, degree congruence, and solution count.
- `Papers.arxiv_2010_11275.example53_idLeadMon`,
  `Papers.arxiv_2010_11275.example53_idLeadCoeff`,
  `Papers.arxiv_2010_11275.example53_kzSolution_mem_span`,
  `Papers.arxiv_2010_11275.example53_linearIndependent`: the $n = 2$, $p = 3$, $q = 2$,
  $m = (1, 1)$ example showing $(z_1 - z_2)^2 (1, -1)$ freely generates all polynomial KZ solutions
  over $\mathbb{F}_3[z_1^3, z_2^3]$.

## Source correspondence

- `main.tex` (Section 5.1): `sigmaLexLt`, `sigmaLexLt_irrefl`,
  `sigmaLexLt_trans`, `sigmaLexLt_trichotomous`, `sigmaLexLt_add_right_iff`,
  `sigmaLexLt_wellFounded`, `scalarSigmaLeadMon`, `scalarSigmaLeadCoeff`, `scalarSigmaLeadTerm`,
  `sigmaLeadMon`, `sigmaLeadCoeff`, `sigmaLeadTerm`, `idLeadMon`, `idLeadCoeff`, `idLeadTerm`.
- `main.tex` (Section 5.2, Lemma 5.1, Eq. (5.1),
  Eq. (5.2)): `kzSolution_idLeadCoeff_eq`.
- `main.tex` (Section 5.2, Eq. (5.3), Corollary
  5.2, Eq. (5.5)): `omegaMatM`, `sumOmegaMatM`, `IsLeadingSystemSol`,
  `kzSolution_idLeadCoeff_omegaMatM`.
- `main.tex` (Section 5.2, Theorem 5.3, Eq. (5.6),
  Eq. (5.7), Eq. (5.8)): `isLeadingSystemSol_iff`.
- `main.tex` (Section 5.2, Corollaries 5.4, 5.5, 5.6): `isLeadingSystemSol_sum_d`,
  `homogeneous_kzSolution_deg_mod`, `isLeadingSystemSol_unique_d`, `isLeadingSystemSol_smul`,
  `card_projective_leadingSystemSol`.
- `main.tex` (Section 5.3, Example): `example53Sol`,
  `example53_isKZSolution`, `example53_idLeadMon`, `example53_idLeadCoeff`,
  `example53_kzSolution_mem_span`, `example53_linearIndependent`.

-/

public section

namespace Papers.arxiv_2010_11275

open MvPolynomial Finset Matrix

/-! ### Section 5.1: $\sigma$-Lexicographical Ordering and Leading Terms -/

/-- The $\sigma$-lexicographical strict order $<_\sigma$ on monomial exponent vectors
`Fin n →₀ ℕ`, ordered so that $z_{\sigma(0)} >_\sigma z_{\sigma(1)} >_\sigma \dots >_\sigma
z_{\sigma(n-1)}$. -/
def sigmaLexLt {n : ℕ} (σ : Equiv.Perm (Fin n)) (d₁ d₂ : Fin n →₀ ℕ) : Prop :=
  ∃ k : Fin n, (∀ j < k, d₁ (σ j) = d₂ (σ j)) ∧ d₁ (σ k) < d₂ (σ k)

theorem sigmaLexLt_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (d₁ d₂ : Fin n →₀ ℕ) :
    sigmaLexLt σ d₁ d₂ ↔ ∃ k : Fin n, (∀ j < k, d₁ (σ j) = d₂ (σ j)) ∧ d₁ (σ k) < d₂ (σ k) :=
  Iff.rfl

theorem sigmaLexLt_irrefl {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n →₀ ℕ) :
    ¬ sigmaLexLt σ d d := fun ⟨_, _, hk⟩ ↦ lt_irrefl _ hk

theorem sigmaLexLt_trans {n : ℕ} (σ : Equiv.Perm (Fin n)) {d₁ d₂ d₃ : Fin n →₀ ℕ}
    (h₁₂ : sigmaLexLt σ d₁ d₂) (h₂₃ : sigmaLexLt σ d₂ d₃) : sigmaLexLt σ d₁ d₃ := by
  rcases h₁₂, h₂₃ with ⟨⟨k₁, heq₁, hlt₁⟩, ⟨k₂, heq₂, hlt₂⟩⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact ⟨k₁, fun j hj ↦ (heq₁ j hj).trans (heq₂ j (hj.trans hlt)), heq₂ k₁ hlt ▸ hlt₁⟩
  · exact ⟨k₁, fun j hj ↦ (heq₁ j hj).trans (heq₂ j hj), hlt₁.trans hlt₂⟩
  · exact ⟨k₂, fun j hj ↦ (heq₁ j (hj.trans hgt)).trans (heq₂ j hj), (heq₁ k₂ hgt).symm ▸ hlt₂⟩

theorem sigmaLexLt_asymm {n : ℕ} (σ : Equiv.Perm (Fin n)) {d₁ d₂ : Fin n →₀ ℕ}
    (h : sigmaLexLt σ d₁ d₂) : ¬ sigmaLexLt σ d₂ d₁ :=
  fun h' ↦ sigmaLexLt_irrefl σ d₁ (sigmaLexLt_trans σ h h')

theorem sigmaLexLt_trichotomous {n : ℕ} (σ : Equiv.Perm (Fin n)) (d₁ d₂ : Fin n →₀ ℕ) :
    sigmaLexLt σ d₁ d₂ ∨ d₁ = d₂ ∨ sigmaLexLt σ d₂ d₁ := by
  by_cases hne : ∃ k : Fin n, d₁ (σ k) ≠ d₂ (σ k)
  · classical
    let s := Finset.univ.filter fun j : Fin n ↦ d₁ (σ j) ≠ d₂ (σ j)
    let hs : s.Nonempty := let ⟨j, hj⟩ := hne; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let k := s.min' hs
    have hlt_eq : ∀ j < k, d₁ (σ j) = d₂ (σ j) := fun j hj ↦ by
      by_contra hneq
      exact not_le.mpr hj (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneq⟩))
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp (Finset.min'_mem s hs)).2 with hlt | hgt
    · exact Or.inl ⟨k, hlt_eq, hlt⟩
    · exact Or.inr (Or.inr ⟨k, fun j hj ↦ (hlt_eq j hj).symm, hgt⟩)
  · push Not at hne
    exact Or.inr (Or.inl (Finsupp.ext fun a ↦ by simpa using hne (σ.symm a)))

theorem sigmaLexLt_add_right_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (d₁ d₂ e : Fin n →₀ ℕ) :
    sigmaLexLt σ (d₁ + e) (d₂ + e) ↔ sigmaLexLt σ d₁ d₂ := by
  simp only [sigmaLexLt_iff, Finsupp.add_apply, Nat.add_right_cancel_iff, add_lt_add_iff_right]

theorem sigmaLexLt_add_left_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (e d₁ d₂ : Fin n →₀ ℕ) :
    sigmaLexLt σ (e + d₁) (e + d₂) ↔ sigmaLexLt σ d₁ d₂ := by
  rw [add_comm e d₁, add_comm e d₂, sigmaLexLt_add_right_iff]

theorem sigmaLexLt_add_of_lt_of_le {n : ℕ} (σ : Equiv.Perm (Fin n)) {d₁ d₂ e₁ e₂ : Fin n →₀ ℕ}
    (hd : sigmaLexLt σ d₁ d₂) (he : sigmaLexLt σ e₁ e₂ ∨ e₁ = e₂) :
    sigmaLexLt σ (d₁ + e₁) (d₂ + e₂) :=
  he.elim (fun he ↦ sigmaLexLt_trans σ ((sigmaLexLt_add_right_iff σ d₁ d₂ e₁).mpr hd)
    ((sigmaLexLt_add_left_iff σ d₂ e₁ e₂).mpr he))
    (fun h ↦ h ▸ (sigmaLexLt_add_right_iff σ d₁ d₂ e₁).mpr hd)

private theorem sigmaLexLt_add_le_add {n : ℕ} (σ : Equiv.Perm (Fin n)) {d₁ d₂ e₁ e₂ : Fin n →₀ ℕ}
    (hd : sigmaLexLt σ d₁ d₂ ∨ d₁ = d₂) (he : sigmaLexLt σ e₁ e₂ ∨ e₁ = e₂) :
    sigmaLexLt σ (d₁ + e₁) (d₂ + e₂) ∨ (d₁ = d₂ ∧ e₁ = e₂) :=
  hd.elim (fun hd ↦ Or.inl (sigmaLexLt_add_of_lt_of_le σ hd he)) fun hd ↦
    he.elim (fun he ↦ Or.inl (hd ▸ (sigmaLexLt_add_left_iff σ d₂ e₁ e₂).mpr he))
      (fun he ↦ Or.inr ⟨hd, he⟩)

theorem sigmaLexLt_single_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    sigmaLexLt σ (Finsupp.single (σ j) 1) (Finsupp.single (σ i) 1) ↔ i < j := by
  refine ⟨fun ⟨k, heq, hlt⟩ ↦ ?_, fun hij ↦ ⟨i, fun r hr ↦ ?_, ?_⟩⟩
  · have hki : k = i := by
      by_contra hne
      rw [Finsupp.single_eq_of_ne (fun h ↦ hne (σ.injective h))] at hlt
      exact Nat.not_lt_zero _ hlt
    subst hki
    have hkj : j ≠ k := fun h ↦ lt_irrefl _ (h ▸ hlt)
    by_contra hle
    have h1 := heq j (lt_of_le_of_ne (not_lt.mp hle) hkj)
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (fun h ↦ hkj (σ.injective h))] at h1
    exact one_ne_zero h1
  · rw [Finsupp.single_eq_of_ne (fun h ↦ ne_of_lt (hr.trans hij) (σ.injective h)),
      Finsupp.single_eq_of_ne (fun h ↦ ne_of_lt hr (σ.injective h))]
  · rw [Finsupp.single_eq_of_ne (fun h ↦ ne_of_lt hij (σ.injective h)), Finsupp.single_eq_same]
    exact Nat.zero_lt_one

/-- The $\sigma$-lexicographical strict order is globally well-founded on `Fin n →₀ ℕ`. -/
theorem sigmaLexLt_wellFounded {n : ℕ} (σ : Equiv.Perm (Fin n)) : WellFounded (sigmaLexLt σ) :=
  InvImage.wf (fun d : Fin n →₀ ℕ ↦ fun k : Fin n ↦ d (σ k)) (Pi.Lex.wellFounded (· < ·))

private theorem exists_sigmaLex_max {n : ℕ} (σ : Equiv.Perm (Fin n))
    (s : Finset (Fin n →₀ ℕ)) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ d ∈ s, d ≠ m → sigmaLexLt σ d m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨m, hm, hmax⟩ := ih ht
      rcases sigmaLexLt_trichotomous σ a m with hlt | heq | hgt
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun d hd hdm ↦
          (Finset.mem_insert.mp hd).elim (· ▸ hlt) (fun hdt ↦ hmax d hdt hdm)⟩
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun d hd hdm ↦
          (Finset.mem_insert.mp hd).elim (fun h ↦ absurd (h.trans heq) hdm)
            (fun hdt ↦ hmax d hdt hdm)⟩
      · refine ⟨a, Finset.mem_insert_self a t, fun d hd hda ↦ ?_⟩
        rcases Finset.mem_insert.mp hd with rfl | hdt
        · exact absurd rfl hda
        · exact if hdm : d = m then hdm ▸ hgt else sigmaLexLt_trans σ (hmax d hdt hdm) hgt
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      exact ⟨a, Finset.mem_singleton_self a,
        fun d hd hda ↦ absurd (Finset.mem_singleton.mp hd) hda⟩

private theorem eq_of_sigmaLex_max {n : ℕ} (σ : Equiv.Perm (Fin n)) {s : Finset (Fin n →₀ ℕ)}
    {m₁ m₂ : Fin n →₀ ℕ} (hm₁ : m₁ ∈ s) (hmax₁ : ∀ d ∈ s, d ≠ m₁ → sigmaLexLt σ d m₁)
    (hm₂ : m₂ ∈ s) (hmax₂ : ∀ d ∈ s, d ≠ m₂ → sigmaLexLt σ d m₂) : m₁ = m₂ := by
  by_contra hne
  exact sigmaLexLt_asymm σ (hmax₁ m₂ hm₂ (Ne.symm hne)) (hmax₂ m₁ hm₁ hne)

/-- The finite set of monomial exponents appearing with nonzero coefficient in some coordinate of
a vector polynomial `I : Fin n → MvPolynomial (Fin n) R`. -/
noncomputable def vecSupport {n : ℕ} {R : Type*} [CommSemiring R]
    (I : Fin n → MvPolynomial (Fin n) R) : Finset (Fin n →₀ ℕ) :=
  Finset.univ.biUnion fun a : Fin n ↦ (I a).support

theorem mem_vecSupport_iff {n : ℕ} {R : Type*} [CommSemiring R]
    (I : Fin n → MvPolynomial (Fin n) R) (d : Fin n →₀ ℕ) :
    d ∈ vecSupport I ↔ ∃ a : Fin n, (I a).coeff d ≠ 0 := by
  simp [vecSupport, MvPolynomial.mem_support_iff]

theorem vecSupport_nonempty_iff {n : ℕ} {R : Type*} [CommSemiring R]
    (I : Fin n → MvPolynomial (Fin n) R) : (vecSupport I).Nonempty ↔ I ≠ 0 := by
  refine ⟨fun ⟨d, hd⟩ h0 ↦ by simp [h0, mem_vecSupport_iff] at hd, fun hne ↦ ?_⟩
  have ⟨a, ha⟩ : ∃ a : Fin n, I a ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr ha
  exact ⟨d, (mem_vecSupport_iff I d).mpr ⟨a, MvPolynomial.mem_support_iff.mp hd⟩⟩

/-- The $\sigma$-leading monomial exponent of a scalar polynomial `f : MvPolynomial (Fin n) R`
(returning `0` if `f = 0`). -/
noncomputable def scalarSigmaLeadMon {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) R) : Fin n →₀ ℕ := by
  classical
  exact if h : f.support.Nonempty then (exists_sigmaLex_max σ f.support h).choose else 0

/-- The $\sigma$-leading coefficient of a scalar polynomial `f : MvPolynomial (Fin n) R`. -/
noncomputable def scalarSigmaLeadCoeff {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) R) : R :=
  f.coeff (scalarSigmaLeadMon σ f)

/-- The $\sigma$-leading term of a scalar polynomial `f : MvPolynomial (Fin n) R`. -/
noncomputable def scalarSigmaLeadTerm {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  monomial (scalarSigmaLeadMon σ f) (scalarSigmaLeadCoeff σ f)

/-- The $\sigma$-leading monomial exponent of a vector polynomial
`I : Fin n → MvPolynomial (Fin n) R` (returning `0` if `I = 0`). -/
noncomputable def sigmaLeadMon {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (I : Fin n → MvPolynomial (Fin n) R) : Fin n →₀ ℕ := by
  classical
  exact if h : (vecSupport I).Nonempty then (exists_sigmaLex_max σ (vecSupport I) h).choose else 0

/-- The $\sigma$-leading coefficient vector of `I : Fin n → MvPolynomial (Fin n) R`. -/
noncomputable def sigmaLeadCoeff {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (I : Fin n → MvPolynomial (Fin n) R) : Fin n → R :=
  fun a ↦ (I a).coeff (sigmaLeadMon σ I)

/-- The $\sigma$-leading term vector of `I : Fin n → MvPolynomial (Fin n) R`. -/
noncomputable def sigmaLeadTerm {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (I : Fin n → MvPolynomial (Fin n) R) :
    Fin n → MvPolynomial (Fin n) R :=
  fun a ↦ monomial (sigmaLeadMon σ I) (sigmaLeadCoeff σ I a)

/-- The $\mathrm{id}$-leading monomial exponent of a vector polynomial. -/
noncomputable def idLeadMon {n : ℕ} {R : Type*} [CommSemiring R]
    (I : Fin n → MvPolynomial (Fin n) R) : Fin n →₀ ℕ := sigmaLeadMon (Equiv.refl (Fin n)) I

/-- The $\mathrm{id}$-leading coefficient vector of a vector polynomial. -/
noncomputable def idLeadCoeff {n : ℕ} {R : Type*} [CommSemiring R]
    (I : Fin n → MvPolynomial (Fin n) R) : Fin n → R := sigmaLeadCoeff (Equiv.refl (Fin n)) I

/-- The $\mathrm{id}$-leading term vector of a vector polynomial. -/
noncomputable def idLeadTerm {n : ℕ} {R : Type*} [CommSemiring R]
    (I : Fin n → MvPolynomial (Fin n) R) : Fin n → MvPolynomial (Fin n) R :=
  sigmaLeadTerm (Equiv.refl (Fin n)) I

theorem scalarSigmaLeadCoeff_eq {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) R) :
    scalarSigmaLeadCoeff σ f = f.coeff (scalarSigmaLeadMon σ f) := by rfl

theorem scalarSigmaLeadTerm_eq {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) R) :
    scalarSigmaLeadTerm σ f = monomial (scalarSigmaLeadMon σ f) (scalarSigmaLeadCoeff σ f) := by rfl

theorem sigmaLeadCoeff_apply {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (I : Fin n → MvPolynomial (Fin n) R) (a : Fin n) :
    sigmaLeadCoeff σ I a = (I a).coeff (sigmaLeadMon σ I) := by rfl

theorem sigmaLeadTerm_apply {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (I : Fin n → MvPolynomial (Fin n) R) (a : Fin n) :
    sigmaLeadTerm σ I a = monomial (sigmaLeadMon σ I) (sigmaLeadCoeff σ I a) := by rfl

theorem idLeadMon_eq {n : ℕ} {R : Type*} [CommSemiring R]
    (I : Fin n → MvPolynomial (Fin n) R) : idLeadMon I = sigmaLeadMon (Equiv.refl (Fin n)) I := by
  rfl

theorem idLeadCoeff_eq {n : ℕ} {R : Type*} [CommSemiring R]
    (I : Fin n → MvPolynomial (Fin n) R) :
    idLeadCoeff I = sigmaLeadCoeff (Equiv.refl (Fin n)) I := by rfl

theorem idLeadTerm_eq {n : ℕ} {R : Type*} [CommSemiring R]
    (I : Fin n → MvPolynomial (Fin n) R) :
    idLeadTerm I = sigmaLeadTerm (Equiv.refl (Fin n)) I := by rfl

@[simp] theorem scalarSigmaLeadMon_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) : scalarSigmaLeadMon σ (0 : MvPolynomial (Fin n) R) = 0 := by
  simp [scalarSigmaLeadMon]

@[simp] theorem scalarSigmaLeadCoeff_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) : scalarSigmaLeadCoeff σ (0 : MvPolynomial (Fin n) R) = 0 := by
  simp [scalarSigmaLeadCoeff]

@[simp] theorem scalarSigmaLeadTerm_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) : scalarSigmaLeadTerm σ (0 : MvPolynomial (Fin n) R) = 0 := by
  simp [scalarSigmaLeadTerm]

theorem scalarSigmaLeadMon_mem_support {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) R} (hf : f ≠ 0) :
    scalarSigmaLeadMon σ f ∈ f.support := by
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  dsimp only [scalarSigmaLeadMon]; rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact (exists_sigmaLex_max σ f.support hne).choose_spec.1

theorem scalarSigmaLeadCoeff_ne_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) R} (hf : f ≠ 0) :
    scalarSigmaLeadCoeff σ f ≠ 0 :=
  MvPolynomial.mem_support_iff.mp (scalarSigmaLeadMon_mem_support σ hf)

theorem scalarSigmaLeadMon_max {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) R} {d : Fin n →₀ ℕ}
    (hd : d ∈ f.support) (hne : d ≠ scalarSigmaLeadMon σ f) :
    sigmaLexLt σ d (scalarSigmaLeadMon σ f) := by
  have hne_s : f.support.Nonempty := ⟨d, hd⟩
  have hdef : scalarSigmaLeadMon σ f = (exists_sigmaLex_max σ f.support hne_s).choose := by
    dsimp only [scalarSigmaLeadMon]; exact dite_eq_left_of_eq_true (eq_true hne_s)
  rw [hdef] at hne ⊢; exact (exists_sigmaLex_max σ f.support hne_s).choose_spec.2 d hd hne

theorem scalar_coeff_eq_zero_of_sigmaLexLt {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) R} {d : Fin n →₀ ℕ}
    (h : sigmaLexLt σ (scalarSigmaLeadMon σ f) d) : f.coeff d = 0 := by
  by_contra hne
  exact sigmaLexLt_asymm σ h (scalarSigmaLeadMon_max σ (MvPolynomial.mem_support_iff.mpr hne)
    fun h' ↦ sigmaLexLt_irrefl σ _ (h' ▸ h))

theorem scalarSigmaLeadMon_eq_of_max {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) R} {m : Fin n →₀ ℕ}
    (hm : f.coeff m ≠ 0) (hzero : ∀ d, sigmaLexLt σ m d → f.coeff d = 0) :
    scalarSigmaLeadMon σ f = m := by
  have hm_mem : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hm
  refine eq_of_sigmaLex_max σ
    (scalarSigmaLeadMon_mem_support σ (MvPolynomial.support_nonempty.mp ⟨m, hm_mem⟩))
    (fun _ hd hne ↦ scalarSigmaLeadMon_max σ hd hne) hm_mem fun d hd hne ↦ ?_
  rcases sigmaLexLt_trichotomous σ d m with hlt | heq | hgt
  · exact hlt
  · exact absurd heq hne
  · exact absurd (hzero d hgt) (MvPolynomial.mem_support_iff.mp hd)

theorem scalarSigmaLeadMon_monomial {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (d : Fin n →₀ ℕ) {c : R} (hc : c ≠ 0) :
    scalarSigmaLeadMon σ (monomial d c) = d :=
  scalarSigmaLeadMon_eq_of_max σ (by simpa using hc) fun e he ↦ by
    simp [MvPolynomial.coeff_monomial, show d ≠ e from fun h ↦ sigmaLexLt_irrefl σ d (h ▸ he)]

theorem scalarSigmaLeadCoeff_monomial {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (d : Fin n →₀ ℕ) {c : R} (hc : c ≠ 0) :
    scalarSigmaLeadCoeff σ (monomial d c) = c := by
  simp [scalarSigmaLeadCoeff, scalarSigmaLeadMon_monomial σ d hc]

private theorem coeff_mul_eq_zero_of_bound {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) {f g : MvPolynomial (Fin n) R} {mf mg e : Fin n →₀ ℕ}
    (hf : ∀ d, sigmaLexLt σ mf d → f.coeff d = 0) (hg : ∀ d, sigmaLexLt σ mg d → g.coeff d = 0)
    (he : sigmaLexLt σ (mf + mg) e) : (f * g).coeff e = 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : sigmaLexLt σ mf x.1
  · rw [hf x.1 h1, zero_mul]
  · by_cases h2 : sigmaLexLt σ mg x.2
    · rw [hg x.2 h2, mul_zero]
    · exfalso
      rcases sigmaLexLt_add_le_add σ
          ((sigmaLexLt_trichotomous σ x.1 mf).imp_right fun h ↦ h.resolve_right h1)
          ((sigmaLexLt_trichotomous σ x.2 mg).imp_right fun h ↦ h.resolve_right h2) with
        hlt | ⟨h1e, h2e⟩
      · exact sigmaLexLt_asymm σ he (hx ▸ hlt)
      · have hsum : mf + mg = e := by rw [← h1e, ← h2e, hx]
        rw [hsum] at he; exact sigmaLexLt_irrefl σ e he

private theorem coeff_mul_top_of_bound {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) {f g : MvPolynomial (Fin n) R} {mf mg : Fin n →₀ ℕ}
    (hf : ∀ d, sigmaLexLt σ mf d → f.coeff d = 0)
    (hg : ∀ d, sigmaLexLt σ mg d → g.coeff d = 0) :
    (f * g).coeff (mf + mg) = f.coeff mf * g.coeff mg := by
  have hmem : (mf, mg) ∈ Finset.antidiagonal (mf + mg) := Finset.mem_antidiagonal.mpr rfl
  rw [MvPolynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  suffices h0 : ∑ x ∈ (Finset.antidiagonal (mf + mg)).erase (mf, mg),
      f.coeff x.1 * g.coeff x.2 = 0 by rw [h0, add_zero]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hne : x ≠ (mf, mg) := Finset.ne_of_mem_erase hx
  have hadd : x.1 + x.2 = mf + mg := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
  by_cases h1 : sigmaLexLt σ mf x.1
  · rw [hf x.1 h1, zero_mul]
  · by_cases h2 : sigmaLexLt σ mg x.2
    · rw [hg x.2 h2, mul_zero]
    · exfalso
      rcases sigmaLexLt_add_le_add σ
          ((sigmaLexLt_trichotomous σ x.1 mf).imp_right fun h ↦ h.resolve_right h1)
          ((sigmaLexLt_trichotomous σ x.2 mg).imp_right fun h ↦ h.resolve_right h2) with
        hlt | ⟨h1e, h2e⟩
      · exact sigmaLexLt_irrefl σ _ (hadd ▸ hlt)
      · exact hne (Prod.ext h1e h2e)

theorem scalarSigmaLeadMon_mul {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (σ : Equiv.Perm (Fin n)) {f g : MvPolynomial (Fin n) R} (hf : f ≠ 0) (hg : g ≠ 0) :
    scalarSigmaLeadMon σ (f * g) = scalarSigmaLeadMon σ f + scalarSigmaLeadMon σ g := by
  have hf_b : ∀ d, sigmaLexLt σ (scalarSigmaLeadMon σ f) d → f.coeff d = 0 :=
    fun _ hd ↦ scalar_coeff_eq_zero_of_sigmaLexLt σ hd
  have hg_b : ∀ d, sigmaLexLt σ (scalarSigmaLeadMon σ g) d → g.coeff d = 0 :=
    fun _ hd ↦ scalar_coeff_eq_zero_of_sigmaLexLt σ hd
  refine scalarSigmaLeadMon_eq_of_max σ ?_ (fun _ he ↦ coeff_mul_eq_zero_of_bound σ hf_b hg_b he)
  rw [coeff_mul_top_of_bound σ hf_b hg_b]
  exact mul_ne_zero (scalarSigmaLeadCoeff_ne_zero σ hf) (scalarSigmaLeadCoeff_ne_zero σ hg)

theorem scalarSigmaLeadCoeff_mul {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (σ : Equiv.Perm (Fin n)) {f g : MvPolynomial (Fin n) R} (hf : f ≠ 0) (hg : g ≠ 0) :
    scalarSigmaLeadCoeff σ (f * g) = scalarSigmaLeadCoeff σ f * scalarSigmaLeadCoeff σ g := by
  rw [scalarSigmaLeadCoeff_eq, scalarSigmaLeadMon_mul σ hf hg,
    coeff_mul_top_of_bound σ (fun _ hd ↦ scalar_coeff_eq_zero_of_sigmaLexLt σ hd)
      (fun _ hd ↦ scalar_coeff_eq_zero_of_sigmaLexLt σ hd)]; rfl

@[simp] theorem sigmaLeadMon_zero {n : ℕ} {R : Type*} [CommSemiring R] (σ : Equiv.Perm (Fin n)) :
    sigmaLeadMon σ (0 : Fin n → MvPolynomial (Fin n) R) = 0 := by
  have hempty : vecSupport (0 : Fin n → MvPolynomial (Fin n) R) = ∅ := by
    ext d; simp [mem_vecSupport_iff]
  simp [sigmaLeadMon, hempty]

@[simp] theorem sigmaLeadCoeff_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) : sigmaLeadCoeff σ (0 : Fin n → MvPolynomial (Fin n) R) = 0 := by
  ext a; simp [sigmaLeadCoeff]

@[simp] theorem sigmaLeadTerm_zero {n : ℕ} {R : Type*} [CommSemiring R] (σ : Equiv.Perm (Fin n)) :
    sigmaLeadTerm σ (0 : Fin n → MvPolynomial (Fin n) R) = 0 := by ext a; simp [sigmaLeadTerm]

theorem sigmaLeadMon_mem_vecSupport {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) {I : Fin n → MvPolynomial (Fin n) R} (hI : I ≠ 0) :
    sigmaLeadMon σ I ∈ vecSupport I := by
  have hne : (vecSupport I).Nonempty := (vecSupport_nonempty_iff I).mpr hI
  dsimp only [sigmaLeadMon]; rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact (exists_sigmaLex_max σ (vecSupport I) hne).choose_spec.1

theorem sigmaLeadCoeff_ne_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) {I : Fin n → MvPolynomial (Fin n) R} (hI : I ≠ 0) :
    sigmaLeadCoeff σ I ≠ 0 := fun h0 ↦ by
  obtain ⟨a, ha⟩ := (mem_vecSupport_iff I _).mp (sigmaLeadMon_mem_vecSupport σ hI)
  exact ha (congr_fun h0 a)

theorem sigmaLeadMon_max {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) {I : Fin n → MvPolynomial (Fin n) R} {d : Fin n →₀ ℕ}
    (hd : d ∈ vecSupport I) (hne : d ≠ sigmaLeadMon σ I) :
    sigmaLexLt σ d (sigmaLeadMon σ I) := by
  have hne_s : (vecSupport I).Nonempty := ⟨d, hd⟩
  have hdef : sigmaLeadMon σ I = (exists_sigmaLex_max σ (vecSupport I) hne_s).choose := by
    dsimp only [sigmaLeadMon]; exact dite_eq_left_of_eq_true (eq_true hne_s)
  rw [hdef] at hne ⊢; exact (exists_sigmaLex_max σ (vecSupport I) hne_s).choose_spec.2 d hd hne

theorem coeff_eq_zero_of_sigmaLexLt {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) {I : Fin n → MvPolynomial (Fin n) R} {d : Fin n →₀ ℕ}
    (h : sigmaLexLt σ (sigmaLeadMon σ I) d) (a : Fin n) : (I a).coeff d = 0 := by
  by_contra hne
  exact sigmaLexLt_asymm σ h (sigmaLeadMon_max σ ((mem_vecSupport_iff I d).mpr ⟨a, hne⟩)
    fun h' ↦ sigmaLexLt_irrefl σ _ (h' ▸ h))

theorem sigmaLeadMon_eq_of_max {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) {I : Fin n → MvPolynomial (Fin n) R} {m : Fin n →₀ ℕ}
    (hm : ∃ a : Fin n, (I a).coeff m ≠ 0)
    (hzero : ∀ d, sigmaLexLt σ m d → ∀ a : Fin n, (I a).coeff d = 0) :
    sigmaLeadMon σ I = m := by
  have hm_mem : m ∈ vecSupport I := (mem_vecSupport_iff I m).mpr hm
  refine eq_of_sigmaLex_max σ
    (sigmaLeadMon_mem_vecSupport σ ((vecSupport_nonempty_iff I).mp ⟨m, hm_mem⟩))
    (fun _ hd hne ↦ sigmaLeadMon_max σ hd hne) hm_mem fun d hd hne ↦ ?_
  rcases sigmaLexLt_trichotomous σ d m with hlt | heq | hgt
  · exact hlt
  · exact absurd heq hne
  · obtain ⟨a, ha⟩ := (mem_vecSupport_iff I d).mp hd
    exact absurd (hzero d hgt a) ha

/-- Multiplicativity of the $\sigma$-leading monomial under scalar polynomial multiplication over
an integral domain. -/
theorem sigmaLeadMon_smul {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (σ : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) R} {I : Fin n → MvPolynomial (Fin n) R}
    (hf : f ≠ 0) (hI : I ≠ 0) :
    sigmaLeadMon σ (f • I) = scalarSigmaLeadMon σ f + sigmaLeadMon σ I := by
  have hf_b : ∀ d, sigmaLexLt σ (scalarSigmaLeadMon σ f) d → f.coeff d = 0 :=
    fun _ hd ↦ scalar_coeff_eq_zero_of_sigmaLexLt σ hd
  have hI_b : ∀ a d, sigmaLexLt σ (sigmaLeadMon σ I) d → (I a).coeff d = 0 :=
    fun a _ hd ↦ coeff_eq_zero_of_sigmaLexLt σ hd a
  obtain ⟨a, ha⟩ := (mem_vecSupport_iff I _).mp (sigmaLeadMon_mem_vecSupport σ hI)
  refine sigmaLeadMon_eq_of_max σ ⟨a, ?_⟩ fun _ he b ↦ coeff_mul_eq_zero_of_bound σ hf_b (hI_b b) he
  change (f * I a).coeff (scalarSigmaLeadMon σ f + sigmaLeadMon σ I) ≠ 0
  rw [coeff_mul_top_of_bound σ hf_b (hI_b a)]
  exact mul_ne_zero (scalarSigmaLeadCoeff_ne_zero σ hf) ha

/-- Multiplicativity of the $\sigma$-leading coefficient under scalar polynomial multiplication over
an integral domain. -/
theorem sigmaLeadCoeff_smul {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (σ : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) R} {I : Fin n → MvPolynomial (Fin n) R}
    (hf : f ≠ 0) (hI : I ≠ 0) :
    sigmaLeadCoeff σ (f • I) = scalarSigmaLeadCoeff σ f • sigmaLeadCoeff σ I := by
  ext a
  rw [sigmaLeadCoeff_apply, sigmaLeadMon_smul σ hf hI]
  change (f * I a).coeff (scalarSigmaLeadMon σ f + sigmaLeadMon σ I) =
    scalarSigmaLeadCoeff σ f * sigmaLeadCoeff σ I a
  rw [coeff_mul_top_of_bound σ (fun _ hd ↦ scalar_coeff_eq_zero_of_sigmaLexLt σ hd)
    (fun _ hd ↦ coeff_eq_zero_of_sigmaLexLt σ hd a)]; rfl

/-- The $\sigma$-leading monomial of a nonzero homogeneous vector polynomial of degree $D$ has
degree $D$. -/
theorem sigmaLeadMon_degree_of_isHomogeneous {n D : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) {I : Fin n → MvPolynomial (Fin n) R} (hI : I ≠ 0)
    (hhom : ∀ a : Fin n, (I a).IsHomogeneous D) : (sigmaLeadMon σ I).degree = D := by
  obtain ⟨a, ha⟩ := (mem_vecSupport_iff I _).mp (sigmaLeadMon_mem_vecSupport σ hI)
  rw [Finsupp.degree_eq_weight_one]; exact hhom a ha

/-- Sum of exponents of a `Finsupp` on `Fin n` equals its `Finsupp.degree`. -/
theorem sum_eq_finsupp_degree {n : ℕ} (d : Fin n →₀ ℕ) : ∑ j : Fin n, d j = d.degree := by
  rw [Finsupp.degree_apply]
  exact (Finset.sum_subset (Finset.subset_univ d.support)
    fun _ _ hj ↦ Finsupp.notMem_support_iff.mp hj).symm

/-! ### Section 5.2: Leading Term of a Polynomial KZ Solution -/

private theorem coeff_sub_eq {n : ℕ} {R : Type*} [CommRing R]
    (f g : MvPolynomial (Fin n) R) (d : Fin n →₀ ℕ) :
    (f - g).coeff d = f.coeff d - g.coeff d :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_sub f g) d

private theorem single_ne_single_of_ne {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    (Finsupp.single j 1 : Fin n →₀ ℕ) ≠ Finsupp.single k 1 := fun h ↦ by
  have := congr_arg (fun f : Fin n →₀ ℕ ↦ f j) h
  simp [Finsupp.single_eq_of_ne hjk] at this

private theorem scalarSigmaLeadMon_X_sub_X {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {j k : Fin n} (hjk : j ≠ k) :
    scalarSigmaLeadMon (Equiv.refl (Fin n)) ((X j - X k : MvPolynomial (Fin n) R)) =
      Finsupp.single (min j k) 1 := by
  have hcoeff : ∀ d : Fin n →₀ ℕ, (X j - X k : MvPolynomial (Fin n) R).coeff d =
      (if Finsupp.single j 1 = d then 1 else 0) - (if Finsupp.single k 1 = d then 1 else 0) :=
    fun d ↦ by rw [coeff_sub_eq, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · rw [min_eq_left (le_of_lt hlt)]
    refine scalarSigmaLeadMon_eq_of_max (Equiv.refl (Fin n))
      (by rw [hcoeff]; simp [single_ne_single_of_ne (Ne.symm hjk)]) fun d hd ↦ ?_
    rw [hcoeff]; simp [show Finsupp.single j 1 ≠ d from fun h ↦ sigmaLexLt_irrefl _ _ (h ▸ hd),
      show Finsupp.single k 1 ≠ d from fun h ↦ sigmaLexLt_asymm (Equiv.refl (Fin n)) (h ▸ hd)
        ((sigmaLexLt_single_iff (Equiv.refl (Fin n)) j k).mpr hlt)]
  · rw [min_eq_right (le_of_lt hgt)]
    refine scalarSigmaLeadMon_eq_of_max (Equiv.refl (Fin n))
      (by rw [hcoeff]; simp [single_ne_single_of_ne hjk]) fun d hd ↦ ?_
    rw [hcoeff]; simp [show Finsupp.single j 1 ≠ d from fun h ↦
        sigmaLexLt_asymm (Equiv.refl (Fin n)) (h ▸ hd)
          ((sigmaLexLt_single_iff (Equiv.refl (Fin n)) k j).mpr hgt),
      show Finsupp.single k 1 ≠ d from fun h ↦ sigmaLexLt_irrefl _ _ (h ▸ hd)]

private theorem scalarSigmaLeadCoeff_X_sub_X {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {j k : Fin n} (hjk : j ≠ k) :
    scalarSigmaLeadCoeff (Equiv.refl (Fin n)) ((X j - X k : MvPolynomial (Fin n) R)) =
      if j < k then 1 else -1 := by
  rw [scalarSigmaLeadCoeff_eq, scalarSigmaLeadMon_X_sub_X hjk, coeff_sub_eq,
    MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · simp [hlt, min_eq_left (le_of_lt hlt), single_ne_single_of_ne (Ne.symm hjk)]
  · simp [not_lt.mpr (le_of_lt hgt), min_eq_right (le_of_lt hgt), single_ne_single_of_ne hjk]

private theorem X_sub_X_ne_zero {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {j k : Fin n} (hjk : j ≠ k) : (X j - X k : MvPolynomial (Fin n) R) ≠ 0 := fun h0 ↦ by
  have hc := congr_arg (fun f : MvPolynomial (Fin n) R ↦ f.coeff (Finsupp.single j 1)) h0
  rw [coeff_sub_eq, MvPolynomial.coeff_X, MvPolynomial.coeff_X] at hc
  simp [single_ne_single_of_ne (Ne.symm hjk)] at hc

private theorem scalarSigmaLead_prod_X_sub_X {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (j : Fin n) (s : Finset (Fin n)) (hj : j ∉ s) :
    (∏ k ∈ s, (X j - X k : MvPolynomial (Fin n) R)) ≠ 0 ∧
    scalarSigmaLeadMon (Equiv.refl (Fin n)) (∏ k ∈ s, (X j - X k : MvPolynomial (Fin n) R)) =
      ∑ k ∈ s, Finsupp.single (min j k) 1 ∧
    scalarSigmaLeadCoeff (Equiv.refl (Fin n)) (∏ k ∈ s, (X j - X k : MvPolynomial (Fin n) R)) =
      ∏ k ∈ s, (if j < k then (1 : R) else -1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨one_ne_zero,
      by simpa [MvPolynomial.C_1] using
        scalarSigmaLeadMon_monomial (R := R) (Equiv.refl (Fin n)) 0 (one_ne_zero (α := R)),
      by simpa [MvPolynomial.C_1] using
        scalarSigmaLeadCoeff_monomial (R := R) (Equiv.refl (Fin n)) 0 (one_ne_zero (α := R))⟩
  | @insert a t hat ih =>
    have hja : j ≠ a := fun h ↦ hj (h ▸ Finset.mem_insert_self a t)
    obtain ⟨ht_ne, ht_mon, ht_coeff⟩ := ih (fun h ↦ hj (Finset.mem_insert_of_mem h))
    have ha_ne : (X j - X a : MvPolynomial (Fin n) R) ≠ 0 := X_sub_X_ne_zero hja
    rw [Finset.prod_insert hat, Finset.sum_insert hat, Finset.prod_insert hat]
    exact ⟨mul_ne_zero ha_ne ht_ne,
      by rw [scalarSigmaLeadMon_mul _ ha_ne ht_ne, scalarSigmaLeadMon_X_sub_X hja, ht_mon],
      by rw [scalarSigmaLeadCoeff_mul _ ha_ne ht_ne, scalarSigmaLeadCoeff_X_sub_X hja, ht_coeff]⟩

private theorem coeff_mul_pderiv_at_lead {n : ℕ} {R : Type*} [CommRing R]
    (j : Fin n) {P f : MvPolynomial (Fin n) R} {M d E : Fin n →₀ ℕ}
    (hP : ∀ u, sigmaLexLt (Equiv.refl (Fin n)) M u → P.coeff u = 0)
    (hf : ∀ u, sigmaLexLt (Equiv.refl (Fin n)) d u → f.coeff u = 0)
    (hE : E + Finsupp.single j 1 = M + d) :
    (P * pderiv j f).coeff E = P.coeff M * ((d j : R) * f.coeff d) := by
  have hpd_zero : ∀ u, sigmaLexLt (Equiv.refl (Fin n)) d (u + Finsupp.single j 1) →
      (pderiv j f).coeff u = 0 := fun u hu ↦ by rw [MvPolynomial.coeff_pderiv, hf _ hu, zero_mul]
  rw [MvPolynomial.coeff_mul]
  by_cases hdj : d j = 0
  · rw [hdj, Nat.cast_zero, zero_mul, mul_zero]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : sigmaLexLt (Equiv.refl (Fin n)) M x.1
    · rw [hP x.1 h1, zero_mul]
    · rcases sigmaLexLt_trichotomous (Equiv.refl (Fin n)) d (x.2 + Finsupp.single j 1) with
        hgt | heq | hlt
      · rw [hpd_zero x.2 hgt, mul_zero]
      · exfalso; have := congr_arg (fun g : Fin n →₀ ℕ ↦ g j) heq; simp [hdj] at this
      · exfalso
        have hsum : x.1 + (x.2 + Finsupp.single j 1) = M + d := by rw [← add_assoc, hx, hE]
        rcases sigmaLexLt_add_le_add (Equiv.refl (Fin n))
            ((sigmaLexLt_trichotomous (Equiv.refl (Fin n)) x.1 M).imp_right
              fun h ↦ h.resolve_right h1) (Or.inl hlt) with h' | ⟨_, hne⟩
        · exact sigmaLexLt_irrefl (Equiv.refl (Fin n)) _ (hsum ▸ h')
        · exact sigmaLexLt_irrefl (Equiv.refl (Fin n)) _ (hne ▸ hlt)
  · let d' : Fin n →₀ ℕ := d - Finsupp.single j 1
    have hd'_add : d' + Finsupp.single j 1 = d := by
      ext r; by_cases hr : r = j
      · subst hr; simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hdj)
      · simp [d', hr]
    have hpair : M + d' = E :=
      add_right_cancel (b := Finsupp.single j 1) (by rw [add_assoc, hd'_add, hE])
    have hmem : (M, d') ∈ Finset.antidiagonal E := Finset.mem_antidiagonal.mpr hpair
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ x ∈ (Finset.antidiagonal E).erase (M, d'),
        P.coeff x.1 * (pderiv j f).coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne : x ≠ (M, d') := Finset.ne_of_mem_erase hx
      have hadd : x.1 + x.2 = E := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
      by_cases h1 : sigmaLexLt (Equiv.refl (Fin n)) M x.1
      · rw [hP x.1 h1, zero_mul]
      · by_cases h2 : sigmaLexLt (Equiv.refl (Fin n)) d (x.2 + Finsupp.single j 1)
        · rw [hpd_zero x.2 h2, mul_zero]
        · exfalso
          have hsum : x.1 + (x.2 + Finsupp.single j 1) = M + d := by rw [← add_assoc, hadd, hE]
          rcases sigmaLexLt_add_le_add (Equiv.refl (Fin n))
              ((sigmaLexLt_trichotomous (Equiv.refl (Fin n)) x.1 M).imp_right
                fun h ↦ h.resolve_right h1)
              ((sigmaLexLt_trichotomous (Equiv.refl (Fin n)) _ d).imp_right
                fun h ↦ h.resolve_right h2) with hlt | ⟨h1e, h2e⟩
          · exact sigmaLexLt_irrefl (Equiv.refl (Fin n)) _ (hsum ▸ hlt)
          · exact hne (Prod.ext h1e
              (add_right_cancel (b := Finsupp.single j 1) (h2e.trans hd'_add.symm)))
    rw [hrest, add_zero, MvPolynomial.coeff_pderiv, hd'_add]
    have hnat : d' j + 1 = d j := by simpa using congr_arg (fun g : Fin n →₀ ℕ ↦ g j) hd'_add
    rw [← Nat.cast_add_one, hnat]; ring

/-- Leading-term equations for any nonzero polynomial KZ solution over $\mathbb{F}_p$. -/
theorem kzSolution_idLeadCoeff_eq {p q n : ℕ} [Fact p.Prime] (hq : (q : ZMod p) ≠ 0)
    {m : Fin n → ℕ} {I : Fin n → MvPolynomial (Fin n) (ZMod p)}
    (hI : IsKZSolution p q m I) (hI_ne : I ≠ 0) :
    (∑ j : Fin n, (m j : ZMod p) * idLeadCoeff I j = 0) ∧
    (∀ j : Fin n,
      (∑ l ∈ Finset.univ.filter (j < ·), omegaMat p m j l *ᵥ idLeadCoeff I) =
        ((q : ZMod p) * (idLeadMon I j : ZMod p)) • idLeadCoeff I) ∧
    (∀ j : Fin n, j.1 + 1 = n → (idLeadMon I j : ZMod p) = 0) := by
  set d := idLeadMon I; set C := idLeadCoeff I
  have hweight : ∑ j : Fin n, (m j : ZMod p) * C j = 0 := by
    have h0 := congr_arg (fun f : MvPolynomial (Fin n) (ZMod p) ↦ f.coeff d) hI.2
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] at h0
    simpa [C, idLeadCoeff_eq, sigmaLeadCoeff_apply, d, idLeadMon_eq] using h0
  have hdiff : ∀ j : Fin n, (∑ l ∈ Finset.univ.filter (j < ·), omegaMat p m j l *ᵥ C) =
      ((q : ZMod p) * (d j : ZMod p)) • C := fun j ↦ by
    let Pj : MvPolynomial (Fin n) (ZMod p) := ∏ k ∈ Finset.univ.erase j, (X j - X k)
    let Mj : Fin n →₀ ℕ := ∑ k ∈ Finset.univ.erase j, Finsupp.single (min j k) 1
    let cPj : ZMod p := ∏ k ∈ Finset.univ.erase j, (if j < k then (1 : ZMod p) else -1)
    have hPj := scalarSigmaLead_prod_X_sub_X (R := ZMod p) j (Finset.univ.erase j)
      (Finset.notMem_erase j Finset.univ)
    have hPj_coeff : Pj.coeff Mj = cPj := by
      have hc := hPj.2.2; rw [scalarSigmaLeadCoeff_eq] at hc
      change Pj.coeff (scalarSigmaLeadMon (Equiv.refl (Fin n)) Pj) = cPj at hc; rwa [hPj.2.1] at hc
    have hPj_bound : ∀ u, sigmaLexLt (Equiv.refl (Fin n)) Mj u → Pj.coeff u = 0 :=
      fun _ hu ↦ scalar_coeff_eq_zero_of_sigmaLexLt (Equiv.refl (Fin n)) (hPj.2.1.symm ▸ hu)
    have hcPj_ne : cPj ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by
      split_ifs <;> [exact one_ne_zero; exact neg_ne_zero.mpr one_ne_zero]
    let E : Fin n →₀ ℕ := Mj + d - Finsupp.single j 1
    ext a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hpos : 1 ≤ (Mj + d) j
    · have hE_add : E + Finsupp.single j 1 = Mj + d := by
        ext r; by_cases hr : r = j
        · subst hr; simp only [E, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          exact Nat.sub_add_cancel hpos
        · simp [E, hr]
      have heq := congr_arg (fun f : MvPolynomial (Fin n) (ZMod p) ↦ f.coeff E) (hI.1 j a)
      have hLHS : ((q : ZMod p) • (Pj * pderiv j (I a))).coeff E =
          (q : ZMod p) * cPj * (d j : ZMod p) * C a := by
        rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_mul_pderiv_at_lead j hPj_bound
          (fun _ hu ↦ coeff_eq_zero_of_sigmaLexLt (Equiv.refl (Fin n)) hu a) hE_add, hPj_coeff]
        change (q : ZMod p) * (cPj * ((d j : ZMod p) * C a)) = _; ring
      have hGl_bound : ∀ l : Fin n, ∀ u, sigmaLexLt (Equiv.refl (Fin n)) d u →
          (∑ b : Fin n, MvPolynomial.C (omegaMat p m j l a b) * I b).coeff u = 0 := fun l u hu ↦ by
        rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun b _ ↦ by
          rw [MvPolynomial.coeff_C_mul,
            coeff_eq_zero_of_sigmaLexLt (Equiv.refl (Fin n)) hu b, mul_zero]
      have hQl_data : ∀ l : Fin n,
          (∀ u, sigmaLexLt (Equiv.refl (Fin n))
            (∑ k ∈ (Finset.univ.erase j).erase l, Finsupp.single (min j k) 1) u →
              (∏ k ∈ (Finset.univ.erase j).erase l,
                (X j - X k : MvPolynomial (Fin n) (ZMod p))).coeff u = 0) ∧
          (∏ k ∈ (Finset.univ.erase j).erase l,
              (X j - X k : MvPolynomial (Fin n) (ZMod p))).coeff
              (∑ k ∈ (Finset.univ.erase j).erase l, Finsupp.single (min j k) 1) =
            ∏ k ∈ (Finset.univ.erase j).erase l, (if j < k then (1 : ZMod p) else -1) := fun l ↦ by
        have hQl := scalarSigmaLead_prod_X_sub_X (R := ZMod p) j ((Finset.univ.erase j).erase l)
          (fun h ↦ Finset.notMem_erase j Finset.univ (Finset.mem_of_mem_erase h))
        refine ⟨fun _ hu ↦ scalar_coeff_eq_zero_of_sigmaLexLt (Equiv.refl (Fin n))
          (hQl.2.1.symm ▸ hu), ?_⟩
        have hc := hQl.2.2; rw [scalarSigmaLeadCoeff_eq] at hc; rwa [hQl.2.1] at hc
      have hRHS : (∑ l ∈ Finset.univ.erase j, (∏ k ∈ (Finset.univ.erase j).erase l, (X j - X k)) *
            ∑ b : Fin n, MvPolynomial.C (omegaMat p m j l a b) * I b).coeff E =
          cPj * ∑ l ∈ Finset.univ.filter (j < ·), (omegaMat p m j l *ᵥ C) a := by
        rw [MvPolynomial.coeff_sum, Finset.mul_sum]
        have hsub : Finset.univ.filter (j < ·) ⊆ Finset.univ.erase j := fun l hl ↦
          Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hl).2, Finset.mem_univ l⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hjl : j < l := (Finset.mem_filter.mp hl).2
          have hMl_add : (∑ k ∈ (Finset.univ.erase j).erase l, Finsupp.single (min j k) 1) +
              Finsupp.single j 1 = Mj := by
            have hsum := Finset.add_sum_erase (Finset.univ.erase j)
              (fun k : Fin n ↦ Finsupp.single (min j k) 1) (hsub hl)
            rwa [min_eq_left (le_of_lt hjl), add_comm] at hsum
          have hMl_d : (∑ k ∈ (Finset.univ.erase j).erase l, Finsupp.single (min j k) 1) + d = E :=
            add_right_cancel (b := Finsupp.single j 1) (by rw [add_right_comm, hMl_add, hE_add])
          have hcQl : (∏ k ∈ (Finset.univ.erase j).erase l, (if j < k then (1 : ZMod p) else -1)) =
              cPj := by
            have hprod := Finset.mul_prod_erase (Finset.univ.erase j)
              (fun k : Fin n ↦ if j < k then (1 : ZMod p) else -1) (hsub hl)
            rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hjl h), one_mul] at hprod
          have hGl_top : (∑ b : Fin n, MvPolynomial.C (omegaMat p m j l a b) * I b).coeff d =
              (omegaMat p m j l *ᵥ C) a := by
            dsimp only [mulVec, dotProduct]; rw [MvPolynomial.coeff_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by rw [MvPolynomial.coeff_C_mul]; rfl
          rw [← hMl_d, coeff_mul_top_of_bound (Equiv.refl (Fin n)) (hQl_data l).1 (hGl_bound l),
            (hQl_data l).2, hcQl, hGl_top]
        · intro l hl_erase hl_not_gt
          have hlj : l < j := lt_of_le_of_ne
            (not_lt.mp fun h ↦ hl_not_gt (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩))
            (Finset.ne_of_mem_erase hl_erase)
          have hMl_add : (∑ k ∈ (Finset.univ.erase j).erase l, Finsupp.single (min j k) 1) +
              Finsupp.single l 1 = Mj := by
            have hsum := Finset.add_sum_erase (Finset.univ.erase j)
              (fun k : Fin n ↦ Finsupp.single (min j k) 1) hl_erase
            rwa [min_eq_right (le_of_lt hlj), add_comm] at hsum
          have hlt_E : sigmaLexLt (Equiv.refl (Fin n))
              ((∑ k ∈ (Finset.univ.erase j).erase l, Finsupp.single (min j k) 1) + d) E := by
            rw [← sigmaLexLt_add_right_iff (Equiv.refl (Fin n)) _ E (Finsupp.single j 1),
              hE_add, ← hMl_add]
            have hrew : (∑ k ∈ (Finset.univ.erase j).erase l, Finsupp.single (min j k) 1) +
                Finsupp.single l 1 + d =
              ((∑ k ∈ (Finset.univ.erase j).erase l, Finsupp.single (min j k) 1) + d) +
                Finsupp.single l 1 := by abel
            rw [hrew, sigmaLexLt_add_left_iff]
            exact (sigmaLexLt_single_iff (Equiv.refl (Fin n)) l j).mpr hlj
          exact coeff_mul_eq_zero_of_bound (Equiv.refl (Fin n)) (hQl_data l).1 (hGl_bound l) hlt_E
      change ((q : ZMod p) • (Pj * pderiv j (I a))).coeff E =
          (∑ l ∈ Finset.univ.erase j, (∏ k ∈ (Finset.univ.erase j).erase l, (X j - X k)) *
            ∑ b : Fin n, MvPolynomial.C (omegaMat p m j l a b) * I b).coeff E at heq
      rw [hLHS, hRHS] at heq
      exact mul_left_cancel₀ hcPj_ne (heq.symm.trans (by ring))
    · have h0 : Mj j + d j = 0 := by simpa using Nat.eq_zero_of_not_pos (fun h ↦ hpos h)
      have hMj0 : Mj j = 0 := Nat.eq_zero_of_add_eq_zero_right h0
      have hno_gt : Finset.univ.filter (j < ·) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro l hl
        have hjl : j < l := (Finset.mem_filter.mp hl).2
        have hle := Finset.single_le_sum (f := fun k : Fin n ↦
          (Finsupp.single (min j k) 1 : Fin n →₀ ℕ) j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨ne_of_gt hjl, Finset.mem_univ l⟩)
        have hval : (Finsupp.single (min j l) 1 : Fin n →₀ ℕ) j = 1 := by
          rw [min_eq_left (le_of_lt hjl), Finsupp.single_eq_same]
        have hsum_apply : Mj j =
            ∑ k ∈ Finset.univ.erase j, (Finsupp.single (min j k) 1 : Fin n →₀ ℕ) j := by simp [Mj]
        omega
      simp [hno_gt, Nat.eq_zero_of_add_eq_zero_left h0]
  refine ⟨hweight, hdiff, fun j hj ↦ ?_⟩
  have hno_gt : Finset.univ.filter (j < ·) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro l hl; have hjl : j < l := (Finset.mem_filter.mp hl).2; omega
  have h0 : ((q : ZMod p) * (d j : ZMod p)) • C = 0 := by
    have := hdiff j; rw [hno_gt, Finset.sum_empty] at this; exact this.symm
  have ⟨a, ha⟩ : ∃ a : Fin n, C a ≠ 0 := by
    by_contra hall; push Not at hall
    exact sigmaLeadCoeff_ne_zero (Equiv.refl (Fin n)) hI_ne (funext hall)
  have hmul : (q : ZMod p) * (d j : ZMod p) * C a = 0 := by
    simpa [Pi.smul_apply, smul_eq_mul] using congr_fun h0 a
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right ha)).resolve_left hq

/-! ### Rescaled Matrices $\Omega_{jl}^M$, $\Omega_j^M$, and Leading System -/

/-- The $n \times n$ matrix $\Omega_{jl}^M$ over $\mathbb{F}_p$, with $(j,j)$-entry $M_l$,
$(j,l)$-entry $-M_l$, $(l,j)$-entry $-M_j$, $(l,l)$-entry $M_j$, and all other entries zero
(and identically zero when $j = l$). -/
def omegaMatM (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) (j l : Fin n) :
    Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun a b ↦
    if j = l then 0
    else if a = j ∧ b = j then (exponentM p q m l : ZMod p)
    else if a = j ∧ b = l then -(exponentM p q m l : ZMod p)
    else if a = l ∧ b = j then -(exponentM p q m j : ZMod p)
    else if a = l ∧ b = l then (exponentM p q m j : ZMod p)
    else 0

theorem omegaMatM_apply (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) (j l a b : Fin n) :
    omegaMatM p q m j l a b =
      if j = l then 0
      else if a = j ∧ b = j then (exponentM p q m l : ZMod p)
      else if a = j ∧ b = l then -(exponentM p q m l : ZMod p)
      else if a = l ∧ b = j then -(exponentM p q m j : ZMod p)
      else if a = l ∧ b = l then (exponentM p q m j : ZMod p)
      else 0 := by rfl

@[simp] theorem omegaMatM_self (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) (j : Fin n) :
    omegaMatM p q m j j = 0 := by ext a b; simp [omegaMatM_apply]

theorem omegaMatM_eq_inv_q_smul_omegaMat {p q n : ℕ} [Fact p.Prime]
    (m : Fin n → ℕ) (j l : Fin n) : omegaMatM p q m j l = (q : ZMod p)⁻¹ • omegaMat p m j l := by
  ext a b
  simp only [omegaMatM_apply, Matrix.smul_apply, omegaMat_apply, smul_eq_mul, exponentM_cast]
  split_ifs <;> ring

theorem omegaMatM_mulVec_left {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ) {j l : Fin n}
    (hjl : j ≠ l) (v : Fin n → ZMod p) :
    (omegaMatM p q m j l *ᵥ v) j = (exponentM p q m l : ZMod p) * (v j - v l) := by
  rw [omegaMatM_eq_inv_q_smul_omegaMat, Matrix.smul_mulVec, Pi.smul_apply,
    omegaMat_mulVec_left m hjl v, exponentM_cast, smul_eq_mul]; ring

theorem omegaMatM_mulVec_right {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ) {j l : Fin n}
    (hjl : j ≠ l) (v : Fin n → ZMod p) :
    (omegaMatM p q m j l *ᵥ v) l = (exponentM p q m j : ZMod p) * (v l - v j) := by
  rw [omegaMatM_eq_inv_q_smul_omegaMat, Matrix.smul_mulVec, Pi.smul_apply,
    omegaMat_mulVec_right m hjl v, exponentM_cast, smul_eq_mul]; ring

theorem omegaMatM_mulVec_of_ne {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ) {j l a : Fin n}
    (haj : a ≠ j) (hal : a ≠ l) (v : Fin n → ZMod p) : (omegaMatM p q m j l *ᵥ v) a = 0 := by
  rw [omegaMatM_eq_inv_q_smul_omegaMat, Matrix.smul_mulVec, Pi.smul_apply,
    omegaMat_mulVec_of_ne m haj hal v, smul_zero]

/-- The partial sum matrix $\Omega_j^M = \sum_{l > j} \Omega_{jl}^M$. -/
def sumOmegaMatM (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) (j : Fin n) :
    Matrix (Fin n) (Fin n) (ZMod p) :=
  ∑ l ∈ Finset.univ.filter (j < ·), omegaMatM p q m j l

theorem sumOmegaMatM_mulVec {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ) (j : Fin n)
    (v : Fin n → ZMod p) :
    sumOmegaMatM p q m j *ᵥ v = ∑ l ∈ Finset.univ.filter (j < ·), omegaMatM p q m j l *ᵥ v := by
  ext a
  simp only [sumOmegaMatM, Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply,
    Finset.sum_mul]
  exact Finset.sum_comm

theorem sumOmegaMatM_mulVec_apply {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ) (j a : Fin n)
    (v : Fin n → ZMod p) :
    (sumOmegaMatM p q m j *ᵥ v) a =
      if a < j then 0
      else if a = j then
        ∑ l ∈ Finset.univ.filter (j < ·), (exponentM p q m l : ZMod p) * (v j - v l)
      else (exponentM p q m j : ZMod p) * (v a - v j) := by
  rw [sumOmegaMatM_mulVec, Finset.sum_apply]
  rcases lt_trichotomy a j with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    exact Finset.sum_eq_zero fun l hl ↦
      omegaMatM_mulVec_of_ne m (ne_of_lt hlt) (ne_of_lt (hlt.trans (Finset.mem_filter.mp hl).2)) v
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl a),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact Finset.sum_congr rfl fun l hl ↦
      omegaMatM_mulVec_left m (ne_of_lt (Finset.mem_filter.mp hl).2) v
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hgt)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hgt), Finset.sum_eq_single a]
    · exact omegaMatM_mulVec_right m (ne_of_lt hgt) v
    · exact fun _ _ hla ↦ omegaMatM_mulVec_of_ne m (ne_of_gt hgt) (Ne.symm hla) v
    · exact fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hgt⟩) hnot

/-- The algebraic system satisfied by the $\mathrm{id}$-leading coefficient $C \in \mathbb{F}_p^n$
and reduced exponent vector $d \in \mathbb{F}_p^n$ of a polynomial KZ solution. -/
def IsLeadingSystemSol (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ)
    (C d : Fin n → ZMod p) : Prop :=
  (∑ j : Fin n, (exponentM p q m j : ZMod p) * C j = 0) ∧
  (∀ j : Fin n, j.1 + 1 < n → sumOmegaMatM p q m j *ᵥ C = d j • C) ∧
  (∀ j : Fin n, j.1 + 1 = n → d j = 0)

theorem isLeadingSystemSol_iff_def {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ)
    (C d : Fin n → ZMod p) :
    IsLeadingSystemSol p q m C d ↔
      (∑ j : Fin n, (exponentM p q m j : ZMod p) * C j = 0) ∧
      (∀ j : Fin n, j.1 + 1 < n → sumOmegaMatM p q m j *ᵥ C = d j • C) ∧
      (∀ j : Fin n, j.1 + 1 = n → d j = 0) := Iff.rfl

private theorem natCast_q_ne_zero {p q : ℕ} [Fact p.Prime] (hq : 0 < q) (hqp : q < p) :
    (q : ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff q p).not.mpr (Nat.not_dvd_of_pos_of_lt hq hqp)

private theorem exponentM_cast_ne_zero {p q n : ℕ} [Fact p.Prime] (hq : 0 < q) (hqp : q < p)
    {m : Fin n → ℕ} {i : Fin n} (hm₀ : 0 < m i) (hmq : m i < q) :
    (exponentM p q m i : ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff _ p).not.mpr
    (Nat.not_dvd_of_pos_of_lt (exponentM_pos hq hqp hm₀ hmq) (exponentM_lt m i))

/-- The $\mathrm{id}$-leading term of any nonzero polynomial KZ solution satisfies
`IsLeadingSystemSol p q m`. -/
theorem kzSolution_idLeadCoeff_omegaMatM {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ} {I : Fin n → MvPolynomial (Fin n) (ZMod p)}
    (hI : IsKZSolution p q m I) (hI_ne : I ≠ 0) :
    IsLeadingSystemSol p q m (idLeadCoeff I) (fun j ↦ (idLeadMon I j : ZMod p)) := by
  have hq0 : (q : ZMod p) ≠ 0 := natCast_q_ne_zero hq hqp
  obtain ⟨hweight, hdiff, hlast⟩ := kzSolution_idLeadCoeff_eq hq0 hI hI_ne
  refine ⟨?_, fun j _ ↦ ?_, hlast⟩
  · calc ∑ j : Fin n, (exponentM p q m j : ZMod p) * idLeadCoeff I j
        = -((q : ZMod p)⁻¹ * ∑ j : Fin n, (m j : ZMod p) * idLeadCoeff I j) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [exponentM_cast]; ring
      _ = 0 := by rw [hweight, mul_zero, neg_zero]
  · rw [sumOmegaMatM_mulVec]
    calc ∑ l ∈ Finset.univ.filter (j < ·), omegaMatM p q m j l *ᵥ idLeadCoeff I
        = (q : ZMod p)⁻¹ • ∑ l ∈ Finset.univ.filter (j < ·),
            omegaMat p m j l *ᵥ idLeadCoeff I := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by
              rw [omegaMatM_eq_inv_q_smul_omegaMat, Matrix.smul_mulVec]
      _ = (idLeadMon I j : ZMod p) • idLeadCoeff I := by
            rw [hdiff j, smul_smul, inv_mul_cancel_left₀ hq0]

/-- Every nonzero vector `C : Fin n → R` has a unique first nonzero coordinate. -/
theorem exists_first_nonzero_of_ne_zero {n : ℕ} {R : Type*} [Zero R]
    {C : Fin n → R} (hC : C ≠ 0) : ∃! i : Fin n, C i ≠ 0 ∧ ∀ j < i, C j = 0 := by
  classical
  have ⟨j₀, hj₀⟩ : ∃ j : Fin n, C j ≠ 0 := by
    by_contra hall; push Not at hall; exact hC (funext hall)
  let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ C j ≠ 0
  have hs : s.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  let i := s.min' hs
  have hi_ne : C i ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hi_min : ∀ j < i, C j = 0 := fun j hj ↦ by
    by_contra hne
    exact not_le.mpr hj (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
  refine ⟨i, ⟨hi_ne, hi_min⟩, fun i' ⟨hi'_ne, hi'_min⟩ ↦ ?_⟩
  rcases lt_trichotomy i' i with hlt | heq | hgt
  · exact absurd (hi_min i' hlt) hi'_ne
  · exact heq
  · exact absurd (hi'_min i hgt) hi_ne

private theorem filter_le_eq_insert_lt {n : ℕ} (i : Fin n) :
    Finset.univ.filter (i ≤ ·) = insert i (Finset.univ.filter (i < ·)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)

/-- Complete classification of solutions `(C, d)` to the leading-term system
`IsLeadingSystemSol p q m C d` with first nonzero coordinate at index `i`. -/
theorem isLeadingSystemSol_iff {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    {C d : Fin n → ZMod p} {i : Fin n}
    (hCi : C i ≠ 0) (hCpre : ∀ j < i, C j = 0) :
    IsLeadingSystemSol p q m C d ↔
      (∀ j < i, d j = (exponentM p q m j : ZMod p)) ∧
      d i = ∑ j ∈ Finset.univ.filter (i ≤ ·), (exponentM p q m j : ZMod p) ∧
      d i ≠ (exponentM p q m i : ZMod p) ∧
      (∀ j : Fin n, i < j → d j = 0) ∧
      (∑ l ∈ Finset.univ.filter (i < ·), (exponentM p q m l : ZMod p)) ≠ 0 ∧
      (∀ j : Fin n, i < j →
        C j = -((exponentM p q m i : ZMod p) /
          (∑ l ∈ Finset.univ.filter (i < ·), (exponentM p q m l : ZMod p))) * C i) := by
  have hMi_ne : ∀ j : Fin n, (exponentM p q m j : ZMod p) ≠ 0 :=
    fun j ↦ exponentM_cast_ne_zero hq hqp (hm₀ j) (hmq j)
  set S : ZMod p := ∑ l ∈ Finset.univ.filter (i < ·), (exponentM p q m l : ZMod p)
  have hS_add : (exponentM p q m i : ZMod p) + S =
      ∑ j ∈ Finset.univ.filter (i ≤ ·), (exponentM p q m j : ZMod p) := by
    rw [filter_le_eq_insert_lt i, Finset.sum_insert (by simp)]
  have hweight_split : ∑ j : Fin n, (exponentM p q m j : ZMod p) * C j =
      (exponentM p q m i : ZMod p) * C i +
        ∑ l ∈ Finset.univ.filter (i < ·), (exponentM p q m l : ZMod p) * C l := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i ≤ ·),
      Finset.sum_eq_zero (s := Finset.univ.filter (fun x : Fin n ↦ ¬ i ≤ x)) (fun j hj ↦ by
        rw [hCpre j (not_le.mp (Finset.mem_filter.mp hj).2), mul_zero]),
      add_zero, filter_le_eq_insert_lt i, Finset.sum_insert (by simp)]
  constructor
  · rintro ⟨hweight, heig, hlast⟩
    have hdi_pre : ∀ j < i, d j = (exponentM p q m j : ZMod p) := fun j hji ↦ by
      have hcoord := congr_fun (heig j (by omega)) i
      rw [sumOmegaMatM_mulVec_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (le_of_lt hji))),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hji)), hCpre j hji, sub_zero] at hcoord
      exact mul_right_cancel₀ hCi (by simpa using hcoord.symm)
    have hnot_last : i.1 + 1 < n := by
      by_contra hge
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hCpre j (by omega), mul_zero])
        (fun hnot ↦ absurd (Finset.mem_univ i) hnot)] at hweight
      exact mul_ne_zero (hMi_ne i) hCi hweight
    have htail_sum : ∑ l ∈ Finset.univ.filter (i < ·), (exponentM p q m l : ZMod p) * C l =
        -(exponentM p q m i : ZMod p) * C i := by
      rw [hweight_split] at hweight; simpa [neg_mul] using eq_neg_of_add_eq_zero_right hweight
    have hdi_eq : d i = ∑ j ∈ Finset.univ.filter (i ≤ ·), (exponentM p q m j : ZMod p) := by
      have hcoord := congr_fun (heig i hnot_last) i
      rw [sumOmegaMatM_mulVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl i)),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Pi.smul_apply, smul_eq_mul] at hcoord
      have h1 : ∑ l ∈ Finset.univ.filter (i < ·), (exponentM p q m l : ZMod p) * (C i - C l) =
          S * C i - ∑ l ∈ Finset.univ.filter (i < ·), (exponentM p q m l : ZMod p) * C l := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, htail_sum] at hcoord; rw [← hS_add]
      exact mul_right_cancel₀ hCi (by linear_combination -hcoord)
    have hrel_gt : ∀ j : Fin n, i < j → S * C j = -(exponentM p q m i : ZMod p) * C i :=
      fun j hij ↦ by
        have hcoord := congr_fun (heig i hnot_last) j
        rw [sumOmegaMatM_mulVec_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (le_of_lt hij))),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hij)), Pi.smul_apply, smul_eq_mul,
          hdi_eq, ← hS_add] at hcoord
        linear_combination -hcoord
    have hS_ne : S ≠ 0 := fun hS0 ↦ by
      have h0 := hrel_gt ⟨i.1 + 1, hnot_last⟩ (by simp [Fin.lt_def])
      rw [hS0, zero_mul] at h0
      exact neg_ne_zero.mpr (mul_ne_zero (hMi_ne i) hCi) (by simpa [neg_mul] using h0.symm)
    have hdi_ne : d i ≠ (exponentM p q m i : ZMod p) := fun h ↦ by
      rw [hdi_eq, ← hS_add] at h; exact hS_ne (by linear_combination h)
    have hCj_eq : ∀ j : Fin n, i < j → C j = -((exponentM p q m i : ZMod p) / S) * C i :=
      fun j hij ↦ mul_left_cancel₀ hS_ne (by rw [hrel_gt j hij]; field_simp [hS_ne])
    have hdj_gt : ∀ j : Fin n, i < j → d j = 0 := fun j hij ↦ by
      by_cases hj_last : j.1 + 1 = n
      · exact hlast j hj_last
      · have hcoord := congr_fun (heig j (by omega)) i
        rw [sumOmegaMatM_mulVec_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hij h)] at hcoord
        exact (mul_eq_zero.mp (by simpa using hcoord.symm)).resolve_right hCi
    exact ⟨hdi_pre, hdi_eq, hdi_ne, hdj_gt, hS_ne, hCj_eq⟩
  · rintro ⟨hdi_pre, hdi_eq, _, hdj_gt, hS_ne, hCj_eq⟩
    have htail : ∑ l ∈ Finset.univ.filter (i < ·), (exponentM p q m l : ZMod p) * C l =
        -(exponentM p q m i : ZMod p) * C i := by
      have h1 : ∑ l ∈ Finset.univ.filter (i < ·), (exponentM p q m l : ZMod p) * C l =
          S * (-((exponentM p q m i : ZMod p) / S) * C i) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l hl ↦ by rw [hCj_eq l (Finset.mem_filter.mp hl).2]
      rw [h1]; field_simp [hS_ne]
    have hweight : ∑ j : Fin n, (exponentM p q m j : ZMod p) * C j = 0 := by
      rw [hweight_split, htail]; ring
    refine ⟨hweight, fun j _ ↦ ?_, fun j hj_last ↦ ?_⟩
    · ext a; rw [sumOmegaMatM_mulVec_apply]; simp only [Pi.smul_apply, smul_eq_mul]
      rcases lt_trichotomy j i with hji | rfl | hij
      · rw [hdi_pre j hji]
        rcases lt_trichotomy a j with haj | rfl | hja
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd haj h), hCpre a (haj.trans hji), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl a)),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hCpre a hji, mul_zero]
          have hsum_tail :
              ∑ l ∈ Finset.univ.filter (a < ·), (exponentM p q m l : ZMod p) * C l = 0 := by
            rw [← hweight]; symm
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (a < ·),
              Finset.sum_eq_zero (s := Finset.univ.filter (fun x : Fin n ↦ ¬ a < x)) (fun l hl ↦ by
                rw [hCpre l (lt_of_le_of_lt (not_lt.mp (Finset.mem_filter.mp hl).2) hji),
                  mul_zero]), add_zero]
          calc ∑ l ∈ Finset.univ.filter (a < ·), (exponentM p q m l : ZMod p) * (0 - C l)
              = -(∑ l ∈ Finset.univ.filter (a < ·), (exponentM p q m l : ZMod p) * C l) := by
                  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = 0 := by rw [hsum_tail, neg_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (le_of_lt hja))),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hja)), hCpre j hji, sub_zero]
      · rw [hdi_eq, ← hS_add]
        rcases lt_trichotomy a j with haj | rfl | hja
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd haj h), hCpre a haj, mul_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl a)),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          have hsum_eval :
              ∑ l ∈ Finset.univ.filter (a < ·), (exponentM p q m l : ZMod p) * (C a - C l) =
                S * C a - ∑ l ∈ Finset.univ.filter (a < ·), (exponentM p q m l : ZMod p) * C l := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsum_eval, htail]; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (le_of_lt hja))),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hja)), hCj_eq a hja]
          field_simp [hS_ne]; ring
      · rw [hdj_gt j hij, zero_mul]
        rcases lt_trichotomy a j with haj | rfl | hja
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd haj h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl a)),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          exact Finset.sum_eq_zero fun l hl ↦ by
            rw [hCj_eq a hij, hCj_eq l (hij.trans (Finset.mem_filter.mp hl).2), sub_self, mul_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (le_of_lt hja))),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hja)),
            hCj_eq a (hij.trans hja), hCj_eq j hij, sub_self, mul_zero]
    · have hne : i ≠ j := fun h ↦ by
        subst h
        have hempty : Finset.univ.filter (i < ·) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro l hl; have hil : i < l := (Finset.mem_filter.mp hl).2; omega
        simp only [S, hempty, Finset.sum_empty] at hS_ne; exact hS_ne rfl
      exact hdj_gt j (by omega)

/-- For any solution `(C, d)` of `IsLeadingSystemSol p q m` with `C ≠ 0`,
$\sum_{j=1}^n d_j = \sum_{j=1}^n M_j$ in $\mathbb{F}_p$. -/
theorem isLeadingSystemSol_sum_d {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ} (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    {C d : Fin n → ZMod p} (hsol : IsLeadingSystemSol p q m C d) (hC : C ≠ 0) :
    ∑ j : Fin n, d j = ∑ j : Fin n, (exponentM p q m j : ZMod p) := by
  obtain ⟨i, ⟨hCi, hCpre⟩, _⟩ := exists_first_nonzero_of_ne_zero hC
  obtain ⟨hpre, hdi, _, hgt, _, _⟩ := (isLeadingSystemSol_iff hq hqp hm₀ hmq hCi hCpre).mp hsol
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i),
    Finset.sum_congr rfl (fun j hj ↦ hpre j (Finset.mem_filter.mp hj).2),
    Finset.sum_eq_single i
      (fun j hj hji ↦ hgt j (lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) (Ne.symm hji)))
      (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩) hnot), hdi]
  have hge_eq : Finset.univ.filter (i ≤ ·) = Finset.univ.filter (fun x : Fin n ↦ ¬ x < i) := by
    ext j; simp [not_lt]
  rw [hge_eq, Finset.sum_filter_add_sum_filter_not]

/-- Any nonzero homogeneous polynomial KZ solution of degree $D$ satisfies
$D \equiv \sum_{j=1}^n M_j \pmod p$. -/
theorem homogeneous_kzSolution_deg_mod {p q n D : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ} (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    {I : Fin n → MvPolynomial (Fin n) (ZMod p)} (hI : IsKZSolution p q m I) (hI_ne : I ≠ 0)
    (hhom : ∀ a : Fin n, (I a).IsHomogeneous D) :
    (D : ZMod p) = ∑ j : Fin n, (exponentM p q m j : ZMod p) := by
  rw [← sigmaLeadMon_degree_of_isHomogeneous (Equiv.refl (Fin n)) hI_ne hhom,
    ← sum_eq_finsupp_degree, Nat.cast_sum]
  exact isLeadingSystemSol_sum_d hq hqp hm₀ hmq
    (kzSolution_idLeadCoeff_omegaMatM hq hqp hI hI_ne)
    (sigmaLeadCoeff_ne_zero (Equiv.refl (Fin n)) hI_ne)

/-- In any solution `(C, d)` of `IsLeadingSystemSol p q m` with `C ≠ 0`, `d` is uniquely
determined by `C`. -/
theorem isLeadingSystemSol_unique_d {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ} (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    {C d₁ d₂ : Fin n → ZMod p}
    (h₁ : IsLeadingSystemSol p q m C d₁) (h₂ : IsLeadingSystemSol p q m C d₂) (hC : C ≠ 0) :
    d₁ = d₂ := by
  obtain ⟨i, ⟨hCi, hCpre⟩, _⟩ := exists_first_nonzero_of_ne_zero hC
  obtain ⟨hpre₁, hdi₁, _, hgt₁, _, _⟩ := (isLeadingSystemSol_iff hq hqp hm₀ hmq hCi hCpre).mp h₁
  obtain ⟨hpre₂, hdi₂, _, hgt₂, _, _⟩ := (isLeadingSystemSol_iff hq hqp hm₀ hmq hCi hCpre).mp h₂
  ext j; rcases lt_trichotomy j i with hlt | rfl | hgt
  · rw [hpre₁ j hlt, hpre₂ j hlt]
  · rw [hdi₁, hdi₂]
  · rw [hgt₁ j hgt, hgt₂ j hgt]

/-- Nonzero scalar multiples of `C` preserve `IsLeadingSystemSol p q m`. -/
theorem isLeadingSystemSol_smul {p q n : ℕ} [Fact p.Prime] {m : Fin n → ℕ}
    {C d : Fin n → ZMod p} (hsol : IsLeadingSystemSol p q m C d) (c : (ZMod p)ˣ) :
    IsLeadingSystemSol p q m ((c : ZMod p) • C) d := by
  refine ⟨?_, fun j hj ↦ by rw [Matrix.mulVec_smul, hsol.2.1 j hj, smul_comm], hsol.2.2⟩
  calc ∑ j : Fin n, (exponentM p q m j : ZMod p) * ((c : ZMod p) • C) j
      = (c : ZMod p) * ∑ j : Fin n, (exponentM p q m j : ZMod p) * C j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    _ = 0 := by rw [hsol.1, mul_zero]

/-- The setoid on nonzero solutions `(C, d)` of `IsLeadingSystemSol p q m` identifying
`(C, d)` with `(u • C, d)` for `u ∈ (ZMod p)ˣ`. -/
def leadingSystemSetoid (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) :
    Setoid {x : (Fin n → ZMod p) × (Fin n → ZMod p) //
      IsLeadingSystemSol p q m x.1 x.2 ∧ x.1 ≠ 0} where
  r x y := ∃ u : (ZMod p)ˣ, y.1.1 = (u : ZMod p) • x.1.1 ∧ y.1.2 = x.1.2
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp, rfl⟩
      symm := fun ⟨u, hC, hd⟩ ↦ ⟨u⁻¹, by rw [hC, smul_smul, Units.inv_mul, one_smul], hd.symm⟩
      trans := fun ⟨u, hC₁, hd₁⟩ ⟨v, hC₂, hd₂⟩ ↦
        ⟨v * u, by rw [hC₂, hC₁, smul_smul, Units.val_mul], hd₂.trans hd₁⟩ }

/-- The number of projective equivalence classes of nonzero solutions `(C, d)` of
`IsLeadingSystemSol p q m` equals `(n - 1)` decreased by the number of indices
`i` with `i.1 + 2 ≤ n` and `∑_{j > i} M_j = 0` in $\mathbb{F}_p$. -/
theorem card_projective_leadingSystemSol {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q) :
    Nat.card (Quotient (leadingSystemSetoid p q m)) =
      (n - 1) - (Finset.univ.filter fun i : Fin n ↦
        i.1 + 2 ≤ n ∧
          ∑ j ∈ Finset.univ.filter (i < ·), (exponentM p q m j : ZMod p) = 0).card := by
  classical
  let validSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    i.1 + 1 < n ∧ (∑ j ∈ Finset.univ.filter (i < ·), (exponentM p q m j : ZMod p)) ≠ 0
  have hMi_ne : ∀ j : Fin n, (exponentM p q m j : ZMod p) ≠ 0 :=
    fun j ↦ exponentM_cast_ne_zero hq hqp (hm₀ j) (hmq j)
  let mkSol : validSet →
      {x : (Fin n → ZMod p) × (Fin n → ZMod p) // IsLeadingSystemSol p q m x.1 x.2 ∧ x.1 ≠ 0} :=
    fun ⟨i, hi⟩ ↦
      let C : Fin n → ZMod p := fun j ↦
        if j < i then 0 else if j = i then 1 else
          -((exponentM p q m i : ZMod p) /
            ∑ l ∈ Finset.univ.filter (i < ·), (exponentM p q m l : ZMod p))
      let d : Fin n → ZMod p := fun j ↦
        if j < i then (exponentM p q m j : ZMod p)
        else if j = i then ∑ l ∈ Finset.univ.filter (i ≤ ·), (exponentM p q m l : ZMod p) else 0
      have hS_ne := (Finset.mem_filter.mp hi).2.2
      have hCi : C i ≠ 0 := by simp [C]
      have hsol : IsLeadingSystemSol p q m C d := by
        rw [isLeadingSystemSol_iff hq hqp hm₀ hmq hCi (fun j hj ↦ by simp [C, hj])]
        refine ⟨fun j hj ↦ by simp [d, hj], by simp [d], ?_,
          fun j hj ↦ by simp [d, not_lt.mpr (le_of_lt hj), ne_of_gt hj], hS_ne,
          fun j hj ↦ by simp [C, not_lt.mpr (le_of_lt hj), ne_of_gt hj]⟩
        simp only [d, lt_irrefl, ↓reduceIte]
        rw [filter_le_eq_insert_lt i, Finset.sum_insert (by simp)]
        exact fun h ↦ hS_ne (by linear_combination h)
      ⟨(C, d), hsol, fun h0 ↦ hCi (congr_fun h0 i)⟩
  let toIndex : {x : (Fin n → ZMod p) × (Fin n → ZMod p) //
      IsLeadingSystemSol p q m x.1 x.2 ∧ x.1 ≠ 0} → validSet := fun x ↦
    let i := (exists_first_nonzero_of_ne_zero x.2.2).choose
    have hi_spec := (exists_first_nonzero_of_ne_zero x.2.2).choose_spec.1
    have hS_ne : (∑ l ∈ Finset.univ.filter (i < ·), (exponentM p q m l : ZMod p)) ≠ 0 :=
      ((isLeadingSystemSol_iff hq hqp hm₀ hmq hi_spec.1 hi_spec.2).mp x.2.1).2.2.2.2.1
    have hilt : i.1 + 1 < n := by
      by_contra hge
      have hempty : Finset.univ.filter (i < ·) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro l hl; have hil : i < l := (Finset.mem_filter.mp hl).2; omega
      simp [hempty] at hS_ne
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hilt, hS_ne⟩⟩
  have htoIndex_eq : ∀ x y, (leadingSystemSetoid p q m).r x y → toIndex x = toIndex y := by
    rintro x y ⟨u, hC, _⟩
    have hx := (exists_first_nonzero_of_ne_zero x.2.2).choose_spec.1
    exact Subtype.ext ((exists_first_nonzero_of_ne_zero y.2.2).choose_spec.2 _
      ⟨by rw [hC, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero u.ne_zero hx.1,
       fun j hj ↦ by rw [hC, Pi.smul_apply, smul_eq_mul, hx.2 j hj, mul_zero]⟩)
  let equiv : Quotient (leadingSystemSetoid p q m) ≃ validSet :=
    { toFun := Quotient.lift toIndex htoIndex_eq
      invFun := fun i ↦ Quotient.mk (leadingSystemSetoid p q m) (mkSol i)
      left_inv := fun qx ↦ Quotient.inductionOn qx fun x ↦ by
        change Quotient.mk (leadingSystemSetoid p q m) (mkSol (toIndex x)) =
          Quotient.mk (leadingSystemSetoid p q m) x
        apply Quotient.sound
        set ix : validSet := toIndex x
        have hx_spec : x.1.1 ix.1 ≠ 0 ∧ ∀ j < ix.1, x.1.1 j = 0 :=
          (exists_first_nonzero_of_ne_zero x.2.2).choose_spec.1
        have hiff_x := (isLeadingSystemSol_iff hq hqp hm₀ hmq hx_spec.1 hx_spec.2).mp x.2.1
        refine ⟨Units.mk0 (x.1.1 ix.1) hx_spec.1, ?_, ?_⟩
        · ext j; simp only [Pi.smul_apply, smul_eq_mul, mkSol, Units.val_mk0]
          rcases lt_trichotomy j ix.1 with hlt | rfl | hgt
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, mul_zero, hx_spec.2 j hlt]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hgt)),
              ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hgt), hiff_x.2.2.2.2.2 j hgt]; ring
        · ext j; simp only [mkSol]
          rcases lt_trichotomy j ix.1 with hlt | rfl | hgt
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hiff_x.1 j hlt]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hiff_x.2.1]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hgt)),
              ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hgt), hiff_x.2.2.2.1 j hgt]
      right_inv := fun i ↦ Subtype.ext <| by
        change (exists_first_nonzero_of_ne_zero (mkSol i).2.2).choose = i.1
        exact ((exists_first_nonzero_of_ne_zero (mkSol i).2.2).choose_spec.2 i.1
          ⟨by simp [mkSol], fun j hj ↦ by simp [mkSol, hj]⟩).symm }
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  let allLt : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 + 1 < n
  let zeroTail : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    i.1 + 2 ≤ n ∧ ∑ j ∈ Finset.univ.filter (i < ·), (exponentM p q m j : ZMod p) = 0
  have hallLt_card : allLt.card = n - 1 := by
    have hcard : allLt.card = (Finset.univ : Finset (Fin (n - 1))).card :=
      Finset.card_bij
        (fun (i : Fin n) (hi : i ∈ allLt) ↦
          (⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (n - 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
        (fun k _ ↦ ⟨⟨k.1, by have := k.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change k.1 + 1 < n; have := k.2; omega⟩,
          rfl⟩)
    simpa using hcard
  have hvalid_eq : validSet = allLt \ zeroTail := by
    ext i
    simp only [validSet, allLt, zeroTail, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨hlt, hne⟩ ↦ ⟨hlt, fun ⟨_, h0⟩ ↦ hne h0⟩,
      fun ⟨hlt, hnot⟩ ↦ ⟨hlt, fun h0 ↦ hnot ⟨?_, h0⟩⟩⟩
    by_contra hlt2
    have hsingle : Finset.univ.filter (i < ·) = {⟨n - 1, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.lt_def]; omega
    rw [hsingle, Finset.sum_singleton] at h0; exact hMi_ne ⟨n - 1, by omega⟩ h0
  have hsub : zeroTail ⊆ allLt := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, by have := (Finset.mem_filter.mp hi).2.1; omega⟩
  rw [hvalid_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hallLt_card]

/-! ### Section 5.3: Example ($n = 2, p = 3, q = 2, m = (1, 1)$) -/

/-- The polynomial solution $I(z) = (z_1 - z_2)^2 (1, -1)$ for $n = 2, p = 3, q = 2, m = (1, 1)$. -/
noncomputable def example53Sol : Fin 2 → MvPolynomial (Fin 2) (ZMod 3) :=
  ![(X 0 - X 1) ^ 2, -((X 0 - X 1) ^ 2)]

private theorem example53_exponentM (j : Fin 2) : exponentM 3 2 ![1, 1] j = 1 := by
  refine (exponentM_unique (p := 3) (q := 2) ![1, 1] j (by decide) ?_).symm
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have hdiv : (1 : ZMod 3) = -((1 : ZMod 3) / (2 : ZMod 3)) :=
    mul_right_cancel₀ h2 (by field_simp [h2]; decide)
  fin_cases j <;> simpa using hdiv

/-- `example53Sol` is a polynomial solution of the KZ system for $n = 2, p = 3, q = 2,
m = (1, 1)$. -/
theorem example53_isKZSolution : IsKZSolution 3 2 ![1, 1] example53Sol := by
  have hp0 : pderiv (0 : Fin 2) ((X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 2) =
      2 * (X 0 - X 1) := by
    rw [pderiv_pow, map_sub, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring
  have hp1 : pderiv (1 : Fin 2) ((X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 2) =
      -2 * (X 0 - X 1) := by
    rw [pderiv_pow, map_sub, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), pderiv_X_self]; ring
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hC2 : (MvPolynomial.C (2 : ZMod 3) : MvPolynomial (Fin 2) (ZMod 3)) = 2 := map_ofNat _ 2
  have hC1 : (MvPolynomial.C (1 : ZMod 3) : MvPolynomial (Fin 2) (ZMod 3)) = 1 := map_one _
  have hCm1 : (MvPolynomial.C (-(1 : ZMod 3)) : MvPolynomial (Fin 2) (ZMod 3)) = -1 := by
    rw [map_neg, map_one]
  have hchar : (3 : MvPolynomial (Fin 2) (ZMod 3)) = 0 := by
    simpa [map_ofNat] using congr_arg
      (MvPolynomial.C : ZMod 3 →+* MvPolynomial (Fin 2) (ZMod 3)) (by decide : (3 : ZMod 3) = 0)
  refine ⟨fun i a ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases a <;>
    · simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue, example53Sol, herase0, herase1,
        Finset.prod_singleton, Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty,
        one_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, omegaMat_apply,
        map_neg, hp0, hp1, MvPolynomial.smul_eq_C_mul]
      norm_num [hC2, hC1, hCm1]
      first | linear_combination (2 * (X 0 - X 1) ^ 2) * hchar
            | linear_combination (-2 * (X 0 - X 1) ^ 2) * hchar
  · change ∑ a : Fin 2, MvPolynomial.C ((![1, 1] : Fin 2 → ℕ) a : ZMod 3) * example53Sol a = 0
    simp [Fin.sum_univ_two, example53Sol]

private theorem example53_sq_lead :
    scalarSigmaLeadMon (Equiv.refl (Fin 2)) ((X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 2) =
      Finsupp.single 0 2 ∧
    ((X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 2).coeff (Finsupp.single 0 2) = 1 := by
  have hne : (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) ≠ 0 :=
    X_sub_X_ne_zero (by decide : (0 : Fin 2) ≠ 1)
  have hmon :
      scalarSigmaLeadMon (Equiv.refl (Fin 2)) ((X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 2) =
        Finsupp.single 0 2 := by
    rw [sq, scalarSigmaLeadMon_mul (Equiv.refl (Fin 2)) hne hne,
      scalarSigmaLeadMon_X_sub_X (by decide : (0 : Fin 2) ≠ 1)]
    exact (Finsupp.single_add (0 : Fin 2) 1 1).symm
  refine ⟨hmon, ?_⟩
  have hmul := scalarSigmaLeadCoeff_mul (Equiv.refl (Fin 2)) hne hne
  rw [← sq, scalarSigmaLeadCoeff_X_sub_X (by decide : (0 : Fin 2) ≠ 1),
    scalarSigmaLeadCoeff_eq, hmon] at hmul
  simpa using hmul

/-- The $\mathrm{id}$-leading monomial of `example53Sol` is $z_1^2$. -/
theorem example53_idLeadMon : idLeadMon example53Sol = Finsupp.single 0 2 := by
  obtain ⟨hmon_sq, hcoeff_sq⟩ := example53_sq_lead
  refine sigmaLeadMon_eq_of_max (Equiv.refl (Fin 2)) ⟨0, by simp [example53Sol, hcoeff_sq]⟩
    fun d hd a ↦ ?_
  have h0 := scalar_coeff_eq_zero_of_sigmaLexLt (Equiv.refl (Fin 2)) (hmon_sq.symm ▸ hd)
  fin_cases a <;> simp [example53Sol, h0]

/-- The $\mathrm{id}$-leading coefficient of `example53Sol` is $(1, -1)$. -/
theorem example53_idLeadCoeff : idLeadCoeff example53Sol = ![(1 : ZMod 3), -1] := by
  obtain ⟨_, hcoeff_sq⟩ := example53_sq_lead
  ext a; rw [idLeadCoeff_eq, sigmaLeadCoeff_apply, ← idLeadMon_eq, example53_idLeadMon]
  fin_cases a <;> simp [example53Sol, hcoeff_sq]

private theorem example53Sol_ne_zero : example53Sol ≠ 0 := fun h0 ↦ by
  have hc := congr_fun example53_idLeadCoeff 0
  rw [h0, idLeadCoeff_eq, sigmaLeadCoeff_zero] at hc; exact zero_ne_one hc

private theorem monomial_mul_p_mem_frobeniusSubring {p n : ℕ}
    (c : ZMod p) (qexp : Fin n →₀ ℕ) : monomial (p • qexp) c ∈ frobeniusSubring p n := by
  have hmon : (monomial (p • qexp) c : MvPolynomial (Fin n) (ZMod p)) =
      MvPolynomial.C c * ∏ j : Fin n, ((X j : MvPolynomial (Fin n) (ZMod p)) ^ p) ^ qexp j := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    exact congr_arg _ (Finset.prod_congr rfl fun j _ ↦ by
      rw [Finsupp.smul_apply, smul_eq_mul, pow_mul])
  rw [hmon]
  exact Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨c, rfl⟩))
    (Subring.prod_mem _ fun j _ ↦ Subring.pow_mem _ (Subring.subset_closure (Or.inr ⟨j, rfl⟩)) _)

/-- For $n = 2, p = 3, q = 2, m = (1, 1)$, every polynomial KZ solution belongs to the
$\mathbb{F}_3[z_1^3, z_2^3]$-submodule generated by `example53Sol`. -/
theorem example53_kzSolution_mem_span
    {J : Fin 2 → MvPolynomial (Fin 2) (ZMod 3)} (hJ : IsKZSolution 3 2 ![1, 1] J) :
    J ∈ Submodule.span (frobeniusSubring 3 2) {example53Sol} := by
  suffices hmain : ∀ d : Fin 2 →₀ ℕ, ∀ K : Fin 2 → MvPolynomial (Fin 2) (ZMod 3),
      IsKZSolution 3 2 ![1, 1] K → (K = 0 ∨ idLeadMon K = d) →
      K ∈ Submodule.span (frobeniusSubring 3 2) {example53Sol} from
    hmain (idLeadMon J) J hJ (Or.inr rfl)
  intro d; induction d using (sigmaLexLt_wellFounded (Equiv.refl (Fin 2))).induction with
  | h d ih =>
    rintro K hK (rfl | hmon_eq)
    · exact Submodule.zero_mem _
    · by_cases hK0 : K = 0
      · subst hK0; exact Submodule.zero_mem _
      · have hsol := kzSolution_idLeadCoeff_omegaMatM (p := 3) (q := 2)
          (by decide) (by decide) hK hK0
        have hC_ne : idLeadCoeff K ≠ 0 := sigmaLeadCoeff_ne_zero (Equiv.refl (Fin 2)) hK0
        obtain ⟨i, ⟨hCi, hCpre⟩, _⟩ := exists_first_nonzero_of_ne_zero hC_ne
        have hiff := (isLeadingSystemSol_iff (p := 3) (q := 2) (by decide) (by decide)
          (fun j ↦ by fin_cases j <;> decide) (fun j ↦ by fin_cases j <;> decide) hCi hCpre).mp hsol
        have hi0 : i = 0 := by
          fin_cases i
          · rfl
          · exfalso; have hS_ne := hiff.2.2.2.2.1
            have hempty : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
            simp [hempty] at hS_ne
        subst hi0
        have hd0_mod : (idLeadMon K 0 : ZMod 3) = (2 : ZMod 3) := by
          have hdi := hiff.2.1
          rw [show Finset.univ.filter ((0 : Fin 2) ≤ ·) = Finset.univ by decide,
            Fin.sum_univ_two, example53_exponentM 0, example53_exponentM 1] at hdi
          simpa [one_add_one_eq_two] using hdi
        have hd1_mod : (idLeadMon K 1 : ZMod 3) = 0 := hiff.2.2.2.1 1 (by decide)
        have hC1_eq : idLeadCoeff K 1 = -idLeadCoeff K 0 := by
          have h1 := hiff.2.2.2.2.2 1 (by decide)
          rw [show Finset.univ.filter ((0 : Fin 2) < ·) = {1} by decide,
            Finset.sum_singleton, example53_exponentM 0, example53_exponentM 1] at h1
          simpa using h1
        have hd0_rem : idLeadMon K 0 % 3 = 2 := by
          have hval := congr_arg ZMod.val hd0_mod; rwa [ZMod.val_natCast] at hval
        have hd1_rem : idLeadMon K 1 % 3 = 0 := by
          have hval := congr_arg ZMod.val hd1_mod; rwa [ZMod.val_natCast] at hval
        let qexp : Fin 2 →₀ ℕ :=
          Finsupp.single 0 (idLeadMon K 0 / 3) + Finsupp.single 1 (idLeadMon K 1 / 3)
        let c : ZMod 3 := idLeadCoeff K 0
        let g : MvPolynomial (Fin 2) (ZMod 3) := monomial (3 • qexp) c
        have hg_ne : g ≠ 0 := fun h0 ↦ hCi (MvPolynomial.monomial_eq_zero.mp h0)
        have hsum_exp : 3 • qexp + Finsupp.single 0 2 = idLeadMon K := by
          ext j; fin_cases j <;> simp [qexp] <;> omega
        let f : frobeniusSubring 3 2 := ⟨g, monomial_mul_p_mem_frobeniusSubring c qexp⟩
        let K' : Fin 2 → MvPolynomial (Fin 2) (ZMod 3) := K - f • example53Sol
        have hlead_mon_f : idLeadMon (f • example53Sol) = idLeadMon K := by
          change idLeadMon (g • example53Sol) = _
          rw [idLeadMon_eq, sigmaLeadMon_smul (Equiv.refl (Fin 2)) hg_ne example53Sol_ne_zero,
            scalarSigmaLeadMon_monomial (Equiv.refl (Fin 2)) (3 • qexp) hCi,
            ← idLeadMon_eq, example53_idLeadMon, hsum_exp]
        have hlead_coeff_f : idLeadCoeff (f • example53Sol) = idLeadCoeff K := by
          change idLeadCoeff (g • example53Sol) = _
          rw [idLeadCoeff_eq, sigmaLeadCoeff_smul (Equiv.refl (Fin 2)) hg_ne example53Sol_ne_zero,
            scalarSigmaLeadCoeff_monomial (Equiv.refl (Fin 2)) (3 • qexp) hCi,
            ← idLeadCoeff_eq, example53_idLeadCoeff]
          ext a; fin_cases a <;> simp [hC1_eq]
        have hK'_mem : K' ∈ Submodule.span (frobeniusSubring 3 2) {example53Sol} := by
          by_cases hK'0 : K' = 0
          · rw [hK'0]; exact Submodule.zero_mem _
          · have hlt : sigmaLexLt (Equiv.refl (Fin 2)) (idLeadMon K') d := by
              rw [← hmon_eq]
              obtain ⟨a, ha⟩ := (mem_vecSupport_iff K' _).mp
                (sigmaLeadMon_mem_vecSupport (Equiv.refl (Fin 2)) hK'0)
              have hne_d : idLeadMon K' ≠ idLeadMon K := fun heq ↦ ha <| by
                change (K a - (f • example53Sol) a).coeff (idLeadMon K') = 0
                rw [coeff_sub_eq, heq]
                have hc2 : ((f • example53Sol) a).coeff (idLeadMon K) =
                    idLeadCoeff (f • example53Sol) a := by rw [← hlead_mon_f]; rfl
                rw [show (K a).coeff (idLeadMon K) = idLeadCoeff K a from rfl,
                  hc2, hlead_coeff_f, sub_self]
              rcases sigmaLexLt_trichotomous (Equiv.refl (Fin 2)) (idLeadMon K') (idLeadMon K) with
                hlt | heq | hgt
              · exact hlt
              · exact absurd heq hne_d
              · exfalso; apply ha
                change (K a - (f • example53Sol) a).coeff (idLeadMon K') = 0
                rw [coeff_sub_eq, coeff_eq_zero_of_sigmaLexLt (Equiv.refl (Fin 2)) hgt a,
                  coeff_eq_zero_of_sigmaLexLt (Equiv.refl (Fin 2))
                    (by rwa [← idLeadMon_eq, hlead_mon_f]) a, sub_zero]
            exact ih (idLeadMon K') hlt K'
              (isKZSolution_sub hK (isKZSolution_smul_frobenius f example53_isKZSolution))
              (Or.inr rfl)
        rw [show K = K' + f • example53Sol by simp [K']]
        exact Submodule.add_mem _ hK'_mem
          (Submodule.smul_mem _ f (Submodule.subset_span (Set.mem_singleton _)))

/-- For $n = 2, p = 3, q = 2, m = (1, 1)$, `example53Sol` is linearly independent over
$\mathbb{F}_3[z_1^3, z_2^3]$ (so the module of all polynomial KZ solutions is free of rank 1). -/
theorem example53_linearIndependent :
    LinearIndependent (frobeniusSubring 3 2) (fun _ : Unit ↦ example53Sol) :=
  (linearIndependent_unique_iff (R := frobeniusSubring 3 2)
    (v := fun _ : Unit ↦ example53Sol)).mpr example53Sol_ne_zero

end Papers.arxiv_2010_11275
end
