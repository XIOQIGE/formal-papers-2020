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

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2010_11275.Defs
public import Papers.arxiv_2010_11275.FpGammaBeta
public import Papers.arxiv_2010_11275.HypergeomLeadingTerm
public import Papers.arxiv_2010_11275.HypergeomSolutions
public import Papers.arxiv_2010_11275.LeadingTerm
public import Papers.arxiv_2010_11275.Sl2Representation

import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness, $L$-Admissible Filtration, and Ample Completeness of Hypergeometric KZ Solutions

This module formalizes Section 8 of Alexander Varchenko, *Determinant of
$\mathbb{F}_p$-hypergeometric solutions under ample reduction*
(`main.tex`, `arXiv:2010.11275v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2010_11275.le_ter_paper_sign_counterexample`,
  `Papers.arxiv_2010_11275.thm_uniq_unbounded_deg_counterexample`: counterexamples to the sign
  prefactor in Eq. (8.1) ($n = 3, p = 7, q = 3, m = (2, 2, 2), l = 1$) and to unbounded
  individual variable degrees in Theorem 8.1 ($n = 6, p = 13, q = 3,
  m = (2, 2, 2, 1, 1, 1), l = 1$).
- `Papers.arxiv_2010_11275.eq_hypergeomSol_of_idLead_of_degreeOf_lt`,
  `Papers.arxiv_2010_11275.eq_hypergeomSol_rank_of_idLead`: repaired uniqueness characterization
  of $I^{[l]}(z)$ among homogeneous polynomial KZ solutions with $\deg_{z_j} I_a < p$
  (Theorem 8.1), and unconditional uniqueness at top rank $l = r$.
- `Papers.arxiv_2010_11275.IsLAdmissible`, `Papers.arxiv_2010_11275.kzSolutionModule`,
  `Papers.arxiv_2010_11275.lAdmissibleModule`: $L$-admissible polynomial vectors
  (Eq. (8.6)), the $\mathbb{F}_p[z^p]$-module of all polynomial KZ solutions, and its
  filtration $\mathcal{M}_L$.
- `Papers.arxiv_2010_11275.mem_frobeniusSubring_iff_pderiv_eq_zero`,
  `Papers.arxiv_2010_11275.mem_lAdmissibleModule_zero_iff`,
  `Papers.arxiv_2010_11275.const_mem_lAdmissibleModule_zero_iff`,
  `Papers.arxiv_2010_11275.const_mem_lAdmissibleModule_zero`,
  `Papers.arxiv_2010_11275.lAdmissibleModule_mono`: kernel characterization of
  $\mathbb{F}_p[z^p]$, description of $\mathcal{M}_{(0,\dots,0)}$, and monotonicity of
  $\mathcal{M}_L$.
- `Papers.arxiv_2010_11275.thm_L_adm_plus_one_counterexample`,
  `Papers.arxiv_2010_11275.lAdmissibleModule_exponentM_eq_hypergeomModule`: counterexample at
  $L = (M_1 + 1, \dots, M_n + 1)$ ($n = 2, p = 5, q = 3, m = (2, 2)$) and repaired equality
  $\mathcal{M}_{(M_1,\dots,M_n)} = \mathcal{M}$ (Theorem 8.2).
- `Papers.arxiv_2010_11275.kzSolution_mem_hypergeomModule_of_ampleReduction`,
  `Papers.arxiv_2010_11275.kzSolutionModule_eq_hypergeomModule_of_ampleReduction`: completeness
  of $\mathbb{F}_p$-hypergeometric solutions among all polynomial KZ solutions under ample
  reduction (Theorem 8.3).

## Source correspondence

- `main.tex` (Section 8.1, Eq. (8.1), Theorem
  8.1): `le_ter_paper_sign_counterexample`, `thm_uniq_unbounded_deg_counterexample`,
  `eq_hypergeomSol_of_idLead_of_degreeOf_lt`, `eq_hypergeomSol_rank_of_idLead`.
- `main.tex` (Section 8.2, Eq. (8.6), Theorem
  8.2): `IsLAdmissible`, `kzSolutionModule`, `lAdmissibleModule`,
  `mem_frobeniusSubring_iff_pderiv_eq_zero`, `mem_lAdmissibleModule_zero_iff`,
  `const_mem_lAdmissibleModule_zero_iff`, `const_mem_lAdmissibleModule_zero`,
  `lAdmissibleModule_mono`, `thm_L_adm_plus_one_counterexample`,
  `lAdmissibleModule_exponentM_eq_hypergeomModule`.
- `main.tex` (Section 8.3, Theorem 8.3):
  `kzSolution_mem_hypergeomModule_of_ampleReduction`,
  `kzSolutionModule_eq_hypergeomModule_of_ampleReduction`.

## Formalization notes

- In Eq. (8.1) and Theorem 8.1 (`arXiv:2010.11275v1`, Section 8.1,
  lines 2174–2195), writing $(-1)^{M_{i(l)} + 1}$ before
  $\frac{f^{(i(l))}v}{M_{i(l)}} - \frac{\sum_{j > i(l)} f^{(j)}v}{\sum_{j > i(l)} M_j}$ differs by
  $(-1)^{1 + \sum_{j < i(l)} M_j}$ from the true $\mathrm{id}$-leading coefficient of $I^{[l]}(z)$
  (counterexample at $n = 3, p = 7, q = 3, m = (2, 2, 2), l = 1$ in
  `le_ter_paper_sign_counterexample`).
- In Theorem 8.1 (`arXiv:2010.11275v1`, Section 8.1, lines 2191–2228), when $l < r$,
  a homogeneous polynomial KZ solution with the same $\mathrm{id}$-leading term as $I^{[l]}(z)$
  need not equal $I^{[l]}(z)$ without bounding individual variable degrees below $p$, since adding
  $z_n^{(l' - l)p} I^{[l']}(z)$ ($l' > l$) preserves total degree $\delta_l$ and has a
  $<_{\mathrm{id}}$-smaller leading monomial (counterexample at $n = 6, p = 13, q = 3,
  m = (2, 2, 2, 1, 1, 1), l = 1$ in `thm_uniq_unbounded_deg_counterexample`; repaired under
  $\deg_{z_j} I_a < p$ in `eq_hypergeomSol_of_idLead_of_degreeOf_lt` and unconditionally at $l = r$
  in `eq_hypergeomSol_rank_of_idLead`).
- In Eq. (8.6) (`arXiv:2010.11275v1`, Section 8.2, line 2248), the denominator displays
  $\partial z_i^{L_j + 1}$ for $\partial z_j^{L_j + 1}$; and in Theorem 8.2
  (`arXiv:2010.11275v1`, Section 8.2, line 2276), $L = (M_1 + 1, \dots, M_n + 1)$ shifts the bound
  by $+1$ relative to line 2294 of the proof ($r_j \le M_j$), failing at $n = 2, p = 5, q = 3,
  m = (2, 2)$ (`thm_L_adm_plus_one_counterexample`) and holding for $L = (M_1, \dots, M_n)$
  (`lAdmissibleModule_exponentM_eq_hypergeomModule`).
-/

public section

namespace Papers.arxiv_2010_11275

open MvPolynomial Finset

/-! ### Private Helpers on Leading Terms and Finset Sums -/

private theorem coeff_add_eq' {n : ℕ} {R : Type*} [CommSemiring R]
    (f g : MvPolynomial (Fin n) R) (d : Fin n →₀ ℕ) :
    (f + g).coeff d = f.coeff d + g.coeff d :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_add f g) d

private theorem coeff_neg_eq' {n : ℕ} {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin n) R) (d : Fin n →₀ ℕ) : (-f).coeff d = -f.coeff d :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_neg f) d

private theorem coeff_sub_eq' {n : ℕ} {R : Type*} [CommRing R]
    (f g : MvPolynomial (Fin n) R) (d : Fin n →₀ ℕ) :
    (f - g).coeff d = f.coeff d - g.coeff d :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_sub f g) d

private theorem idLeadCoeff_apply' {n : ℕ} {R : Type*} [CommSemiring R]
    (I : Fin n → MvPolynomial (Fin n) R) (a : Fin n) :
    idLeadCoeff I a = (I a).coeff (idLeadMon I) := by
  rw [idLeadCoeff_eq, sigmaLeadCoeff_apply, idLeadMon_eq]

private theorem idLeadMon_mem_vecSupport {n : ℕ} {R : Type*} [CommSemiring R]
    {I : Fin n → MvPolynomial (Fin n) R} (hI : I ≠ 0) : idLeadMon I ∈ vecSupport I := by
  rw [idLeadMon_eq]; exact sigmaLeadMon_mem_vecSupport (Equiv.refl (Fin n)) hI

private theorem idLeadCoeff_ne_zero {n : ℕ} {R : Type*} [CommSemiring R]
    {I : Fin n → MvPolynomial (Fin n) R} (hI : I ≠ 0) : idLeadCoeff I ≠ 0 := by
  rw [idLeadCoeff_eq]; exact sigmaLeadCoeff_ne_zero (Equiv.refl (Fin n)) hI

private theorem coeff_eq_zero_of_idLexLt {n : ℕ} {R : Type*} [CommSemiring R]
    {I : Fin n → MvPolynomial (Fin n) R} {d : Fin n →₀ ℕ}
    (h : sigmaLexLt (Equiv.refl (Fin n)) (idLeadMon I) d) (a : Fin n) : (I a).coeff d = 0 := by
  rw [idLeadMon_eq] at h; exact coeff_eq_zero_of_sigmaLexLt (Equiv.refl (Fin n)) h a

private theorem idLeadMon_degree_of_isHomogeneous {n D : ℕ} {R : Type*} [CommSemiring R]
    {I : Fin n → MvPolynomial (Fin n) R} (hI : I ≠ 0)
    (hhom : ∀ a : Fin n, (I a).IsHomogeneous D) : (idLeadMon I).degree = D := by
  rw [idLeadMon_eq]; exact sigmaLeadMon_degree_of_isHomogeneous (Equiv.refl (Fin n)) hI hhom

private theorem sigmaLeadMon_neg {n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin n)) (I : Fin n → MvPolynomial (Fin n) R) :
    sigmaLeadMon σ (-I) = sigmaLeadMon σ I := by
  by_cases hI : I = 0
  · subst hI; simp
  · obtain ⟨a, ha⟩ := (mem_vecSupport_iff I _).mp (sigmaLeadMon_mem_vecSupport σ hI)
    refine sigmaLeadMon_eq_of_max σ ⟨a, ?_⟩ fun d hd b ↦ ?_
    · rw [Pi.neg_apply, coeff_neg_eq']; exact neg_ne_zero.mpr ha
    · rw [Pi.neg_apply, coeff_neg_eq', coeff_eq_zero_of_sigmaLexLt σ hd b, neg_zero]

private theorem sigmaLeadCoeff_neg {n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin n)) (I : Fin n → MvPolynomial (Fin n) R) :
    sigmaLeadCoeff σ (-I) = -sigmaLeadCoeff σ I := by
  ext a; rw [sigmaLeadCoeff_apply, Pi.neg_apply, Pi.neg_apply, coeff_neg_eq', sigmaLeadMon_neg,
    sigmaLeadCoeff_apply]

private theorem idLeadMon_add_of_lt {n : ℕ} {R : Type*} [CommRing R]
    {I J : Fin n → MvPolynomial (Fin n) R} (hI : I ≠ 0)
    (hlt : sigmaLexLt (Equiv.refl (Fin n)) (idLeadMon J) (idLeadMon I)) :
    idLeadMon (I + J) = idLeadMon I ∧ idLeadCoeff (I + J) = idLeadCoeff I := by
  obtain ⟨a, ha⟩ := (mem_vecSupport_iff I _).mp (idLeadMon_mem_vecSupport hI)
  have hJ_at : ∀ b : Fin n, (J b).coeff (idLeadMon I) = 0 := fun b ↦
    coeff_eq_zero_of_idLexLt hlt b
  have hmon : idLeadMon (I + J) = idLeadMon I := by
    rw [idLeadMon_eq]
    refine sigmaLeadMon_eq_of_max (Equiv.refl (Fin n)) ⟨a, ?_⟩ fun d hd b ↦ ?_
    · rw [Pi.add_apply, coeff_add_eq', hJ_at a, add_zero]; exact ha
    · rw [Pi.add_apply, coeff_add_eq', coeff_eq_zero_of_idLexLt hd b,
        coeff_eq_zero_of_idLexLt (sigmaLexLt_trans (Equiv.refl (Fin n)) hlt hd) b, add_zero]
  exact ⟨hmon, funext fun b ↦ by
    rw [idLeadCoeff_apply', hmon, Pi.add_apply, coeff_add_eq', hJ_at b, add_zero,
      idLeadCoeff_apply']⟩

private theorem sigmaLexLt_idLeadMon_sub_of_same_idLead {n : ℕ} {R : Type*} [CommRing R]
    {I J : Fin n → MvPolynomial (Fin n) R}
    (hmon : idLeadMon J = idLeadMon I) (hcoeff : idLeadCoeff J = idLeadCoeff I)
    (hne : I - J ≠ 0) :
    sigmaLexLt (Equiv.refl (Fin n)) (idLeadMon (I - J)) (idLeadMon I) := by
  obtain ⟨a, ha⟩ := (mem_vecSupport_iff (I - J) _).mp (idLeadMon_mem_vecSupport hne)
  have hne_d : idLeadMon (I - J) ≠ idLeadMon I := fun heq ↦ ha <| by
    rw [Pi.sub_apply, coeff_sub_eq', heq, ← idLeadCoeff_apply' I a]
    have hcJ : (J a).coeff (idLeadMon I) = idLeadCoeff J a := by
      rw [← hmon, idLeadCoeff_apply']
    rw [hcJ, hcoeff, sub_self]
  rcases sigmaLexLt_trichotomous (Equiv.refl (Fin n)) (idLeadMon (I - J)) (idLeadMon I) with
    hlt | heq | hgt
  · exact hlt
  · exact absurd heq hne_d
  · exfalso; apply ha
    rw [Pi.sub_apply, coeff_sub_eq', coeff_eq_zero_of_idLexLt hgt a,
      coeff_eq_zero_of_idLexLt (hmon.symm ▸ hgt) a, sub_zero]

private theorem sum_filter_lt_add_ge' {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin n) (f : Fin n → M) :
    (∑ j ∈ Finset.univ.filter (· < i), f j) + ∑ j ∈ Finset.univ.filter (i ≤ ·), f j =
      ∑ j : Fin n, f j := by
  have hge : Finset.univ.filter (i ≤ ·) = Finset.univ.filter (fun j : Fin n ↦ ¬ j < i) := by
    ext j; simp [not_lt]
  rw [hge, Finset.sum_filter_add_sum_filter_not]

private theorem sum_filter_le_eq_add_gt' {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin n) (f : Fin n → M) :
    ∑ j ∈ Finset.univ.filter (i ≤ ·), f j = f i + ∑ j ∈ Finset.univ.filter (i < ·), f j := by
  have hle : Finset.univ.filter (i ≤ ·) = insert i (Finset.univ.filter (i < ·)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
  rw [hle, Finset.sum_insert (by simp)]

/-! ### Section 8.1: Uniqueness Property -/

/-- Primality witness for $p = 7$. -/
local instance instFactPrime7Uniq : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Primality witness for $p = 13$. -/
local instance instFactPrime13Uniq : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- At $n = 3$, $p = 7$, $q = 3$, $m = (2, 2, 2)$, and $l = 1$ (so $M = (4, 4, 4)$, $r = 1$, and
the $0$-based threshold index is $i(1) = 1$), the polynomial vector $-I^{[1]}(z)$ is a homogeneous
KZ solution of degree $5$ with individual variable degrees $< 7$ whose $\mathrm{id}$-leading
monomial and $\mathrm{id}$-leading coefficient match the displayed sign $(-1)^{M_{i(l)} + 1}$ in
both coordinate and tensor-space forms, yet $-I^{[1]}(z) \neq I^{[1]}(z)$. -/
theorem le_ter_paper_sign_counterexample :
    let m : Fin 3 → ℕ := ![2, 2, 2]
    let hl₁ : 1 ≤ 1 := le_rfl
    let hl₂ : 1 ≤ hypergeomRank 7 3 m := by
      have hM : exponentM 7 3 m = ![4, 4, 4] := by
        ext j; have h3 : (3 : ZMod 7) ≠ 0 := by decide
        fin_cases j <;> exact (exponentM_unique m _ (by decide)
          (by dsimp [m]; field_simp [h3]; decide)).symm
      change 1 ≤ (∑ j : Fin 3, exponentM 7 3 m j) / 7; rw [hM]; decide
    let i := leadIndex 7 3 m 1 hl₁ hl₂
    let B := (∑ j ∈ Finset.univ.filter (i < ·), exponentM 7 3 m j) - (1 - 1) * 7
    let J : Fin 3 → MvPolynomial (Fin 3) (ZMod 7) := -hypergeomSol 7 3 m 1
    let paperCoord : Fin 3 → ZMod 7 := fun k ↦
      (-1 : ZMod 7) ^ (exponentM 7 3 m i + 1) *
        (fpGamma 7 ((exponentM 7 3 m i + 1 : ℕ) : ℤ) * fpGamma 7 ((B + 1 : ℕ) : ℤ) /
          fpGamma 7
            (((∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM 7 3 m j) - 1 * 7 + 1 : ℕ) : ℤ)) *
        (if k < i then 0
          else if k = i then (exponentM 7 3 m i : ZMod 7)⁻¹
          else -(∑ j ∈ Finset.univ.filter (i < ·), (exponentM 7 3 m j : ZMod 7))⁻¹)
    IsKZSolution 7 3 m J ∧
      (∀ a : Fin 3, (J a).IsHomogeneous (hypergeomSolDeg 7 3 m 1)) ∧
      (∀ a j : Fin 3, (J a).degreeOf j < 7) ∧
      idLeadMon J = hypergeomLeadMon 7 3 m 1 ∧
      idLeadCoeff J = paperCoord ∧
      coordToWeightMinusTwo 7 m (idLeadCoeff J) =
        ((-1 : ZMod 7) ^ (exponentM 7 3 m i + 1) *
          (fpGamma 7 ((exponentM 7 3 m i + 1 : ℕ) : ℤ) * fpGamma 7 ((B + 1 : ℕ) : ℤ) /
            fpGamma 7
              (((∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM 7 3 m j) - 1 * 7 + 1 : ℕ) : ℤ))) •
          ((exponentM 7 3 m i : ZMod 7)⁻¹ • tensorBasisVec 7 m i -
            (∑ j ∈ Finset.univ.filter (i < ·), (exponentM 7 3 m j : ZMod 7))⁻¹ •
              (∑ j ∈ Finset.univ.filter (i < ·), tensorBasisVec 7 m j)) ∧
      J ≠ hypergeomSol 7 3 m 1 := by
  intro m hl₁ hl₂ i B J paperCoord
  have hm₀ : ∀ j : Fin 3, 0 < m j := fun j ↦ by fin_cases j <;> decide
  have hmq : ∀ j : Fin 3, m j < 3 := fun j ↦ by fin_cases j <;> decide
  have hM : exponentM 7 3 m = ![4, 4, 4] := by
    ext j; have h3 : (3 : ZMod 7) ≠ 0 := by decide
    fin_cases j <;> exact (exponentM_unique m _ (by decide)
      (by dsimp [m]; field_simp [h3]; decide)).symm
  have hi_eq : i = 1 := by dsimp only [i]; rw [leadIndex_eq_iff, hM]; decide
  have hkz : IsKZSolution 7 3 m J :=
    isKZSolution_neg (hypergeomSol_isKZSolution (by decide) (by decide) hm₀ hmq hl₁)
  have hhom : ∀ a : Fin 3, (J a).IsHomogeneous (hypergeomSolDeg 7 3 m 1) := fun a ↦
    (hypergeomSol_isHomogeneous (by decide) (by decide) hm₀ hmq hl₁ hl₂ a).neg
  have hdeg_val : hypergeomSolDeg 7 3 m 1 = 5 := by
    change (∑ j : Fin 3, exponentM 7 3 m j) - 1 * 7 = 5; rw [hM]; decide
  have hdegOf : ∀ a j : Fin 3, (J a).degreeOf j < 7 := fun a j ↦ by
    rw [MvPolynomial.degreeOf_lt_iff (by decide : 0 < 7)]
    intro d hd
    have hd_deg : ∑ k : Fin 3, d k = 5 := by
      have h1 := hhom a (MvPolynomial.mem_support_iff.mp hd)
      rw [hdeg_val, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h1
      simpa using h1
    have hle := Finset.single_le_sum (f := fun k ↦ d k) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
    omega
  have hmon : idLeadMon J = hypergeomLeadMon 7 3 m 1 := by
    rw [idLeadMon_eq, sigmaLeadMon_neg, ← idLeadMon_eq,
      idLeadMon_hypergeomSol (by decide) (by decide) hm₀ hmq hl₁ hl₂]
  have hsum_le : ∑ j ∈ Finset.univ.filter (· ≤ i), exponentM 7 3 m j = 8 := by
    rw [hi_eq, hM]; decide
  have hMi : exponentM 7 3 m i = 4 := by rw [hi_eq, hM]; rfl
  have hcoeff : idLeadCoeff J = paperCoord := by
    rw [idLeadCoeff_eq, sigmaLeadCoeff_neg, ← idLeadCoeff_eq,
      hypergeomSol_idLeadCoeff_repaired (by decide) (by decide) hm₀ hmq hl₁ hl₂]
    ext k; rw [Pi.neg_apply]; dsimp only [paperCoord, B]
    rw [hsum_le, hMi, (by decide : (-1 : ZMod 7) ^ (1 + 8) = -1),
      (by decide : (-1 : ZMod 7) ^ (4 + 1) = -1)]
    split_ifs <;> ring
  have htensor : coordToWeightMinusTwo 7 m (idLeadCoeff J) =
      ((-1 : ZMod 7) ^ (exponentM 7 3 m i + 1) *
        (fpGamma 7 ((exponentM 7 3 m i + 1 : ℕ) : ℤ) * fpGamma 7 ((B + 1 : ℕ) : ℤ) /
          fpGamma 7
            (((∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM 7 3 m j) - 1 * 7 + 1 : ℕ) : ℤ))) •
        ((exponentM 7 3 m i : ZMod 7)⁻¹ • tensorBasisVec 7 m i -
          (∑ j ∈ Finset.univ.filter (i < ·), (exponentM 7 3 m j : ZMod 7))⁻¹ •
            (∑ j ∈ Finset.univ.filter (i < ·), tensorBasisVec 7 m j)) := by
    have hJ_neg : idLeadCoeff J = -idLeadCoeff (hypergeomSol 7 3 m 1) := by
      rw [idLeadCoeff_eq, sigmaLeadCoeff_neg, ← idLeadCoeff_eq]
    have hrep := (coordToWeightMinusTwo_hypergeomSol_idLeadCoeff_repaired (p := 7) (q := 3)
      (m := m) (by decide) (by decide) hm₀ hmq hl₁ hl₂).2
    set G : ZMod 7 := fpGamma 7 ((exponentM 7 3 m i + 1 : ℕ) : ℤ) * fpGamma 7 ((B + 1 : ℕ) : ℤ) /
      fpGamma 7 (((∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM 7 3 m j) - 1 * 7 + 1 : ℕ) : ℤ)
    set vA := (exponentM 7 3 m i : ZMod 7)⁻¹ • tensorBasisVec 7 m i
    set vB := (∑ j ∈ Finset.univ.filter (i < ·), (exponentM 7 3 m j : ZMod 7))⁻¹ •
      (∑ j ∈ Finset.univ.filter (i < ·), tensorBasisVec 7 m j)
    change coordToWeightMinusTwo 7 m (idLeadCoeff (hypergeomSol 7 3 m 1)) =
      ((-1 : ZMod 7) ^ (1 + ∑ j ∈ Finset.univ.filter (· ≤ i), exponentM 7 3 m j) * G) •
        (vB - vA) at hrep
    rw [hJ_neg, map_neg, hrep]
    have hp9 : (-1 : ZMod 7) ^ (1 + ∑ j ∈ Finset.univ.filter (· ≤ i), exponentM 7 3 m j) = -1 := by
      rw [hsum_le]; decide
    have hp5 : (-1 : ZMod 7) ^ (exponentM 7 3 m i + 1) = -1 := by rw [hMi]; decide
    rw [hp9, hp5, neg_one_mul, neg_smul, neg_neg, smul_sub, smul_sub, neg_smul, neg_smul]
    abel
  have hne : J ≠ hypergeomSol 7 3 m 1 := fun heq ↦ by
    have hsol_ne := hypergeomSol_ne_zero (p := 7) (q := 3) (by decide) (by decide) hm₀ hmq hl₁ hl₂
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (idLeadCoeff_ne_zero hsol_ne)
    have hk_eq := congr_fun (congr_arg idLeadCoeff heq) k
    rw [idLeadCoeff_eq, sigmaLeadCoeff_neg, Pi.neg_apply, ← idLeadCoeff_eq] at hk_eq
    exact mul_ne_zero (by decide : (2 : ZMod 7) ≠ 0) hk (by linear_combination -hk_eq)
  exact ⟨hkz, hhom, hdegOf, hmon, hcoeff, htensor, hne⟩

/-- At $n = 6$, $p = 13$, $q = 3$, $m = (2, 2, 2, 1, 1, 1)$, and $l = 1$ ($r = 2$),
$I(z) = I^{[1]}(z) + z_6^{13} I^{[2]}(z)$ is a homogeneous polynomial KZ solution of degree $23$
with the same $\mathrm{id}$-leading monomial and $\mathrm{id}$-leading coefficient as $I^{[1]}(z)$,
yet $I(z) \neq I^{[1]}(z)$. -/
theorem thm_uniq_unbounded_deg_counterexample :
    let m : Fin 6 → ℕ := ![2, 2, 2, 1, 1, 1]
    let I : Fin 6 → MvPolynomial (Fin 6) (ZMod 13) :=
      hypergeomSol 13 3 m 1 +
        (X 5 ^ 13 : MvPolynomial (Fin 6) (ZMod 13)) • hypergeomSol 13 3 m 2
    IsKZSolution 13 3 m I ∧
      (∀ a : Fin 6, (I a).IsHomogeneous 23) ∧
      idLeadMon I = idLeadMon (hypergeomSol 13 3 m 1) ∧
      idLeadCoeff I = idLeadCoeff (hypergeomSol 13 3 m 1) ∧
      I ≠ hypergeomSol 13 3 m 1 := by
  intro m I
  have hm₀ : ∀ j : Fin 6, 0 < m j := fun j ↦ by fin_cases j <;> decide
  have hmq : ∀ j : Fin 6, m j < 3 := fun j ↦ by fin_cases j <;> decide
  have hM : exponentM 13 3 m = ![8, 8, 8, 4, 4, 4] := by
    ext j; have h3 : (3 : ZMod 13) ≠ 0 := by decide
    fin_cases j <;> exact (exponentM_unique m _ (by decide)
      (by dsimp [m]; field_simp [h3]; decide)).symm
  have hsum : ∑ j : Fin 6, exponentM 13 3 m j = 36 := by rw [hM]; decide
  have hrank : hypergeomRank 13 3 m = 2 := by
    change (∑ j : Fin 6, exponentM 13 3 m j) / 13 = 2; rw [hsum]
  have hl1 : 1 ≤ hypergeomRank 13 3 m := by rw [hrank]; decide
  have hl2 : 2 ≤ hypergeomRank 13 3 m := by rw [hrank]
  let f : frobeniusSubring 13 6 := ⟨X 5 ^ 13, Subring.subset_closure (Or.inr ⟨5, rfl⟩)⟩
  have hkz : IsKZSolution 13 3 m I :=
    isKZSolution_add (hypergeomSol_isKZSolution (by decide) (by decide) hm₀ hmq le_rfl)
      (isKZSolution_smul_frobenius f
        (hypergeomSol_isKZSolution (by decide) (by decide) hm₀ hmq (by decide)))
  have hhom : ∀ a : Fin 6, (I a).IsHomogeneous 23 := fun a ↦ by
    have hh1 := hypergeomSol_isHomogeneous (p := 13) (q := 3)
      (by decide) (by decide) hm₀ hmq le_rfl hl1 a
    have hh2 := hypergeomSol_isHomogeneous (p := 13) (q := 3)
      (by decide) (by decide) hm₀ hmq (by decide) hl2 a
    have hdeg1 : hypergeomSolDeg 13 3 m 1 = 23 := by
      change (∑ j : Fin 6, exponentM 13 3 m j) - 1 * 13 = 23; rw [hsum]
    have hdeg2 : hypergeomSolDeg 13 3 m 2 = 10 := by
      change (∑ j : Fin 6, exponentM 13 3 m j) - 2 * 13 = 10; rw [hsum]
    rw [hdeg1] at hh1; rw [hdeg2] at hh2
    have hX : (X 5 ^ 13 : MvPolynomial (Fin 6) (ZMod 13)).IsHomogeneous 13 := by
      simpa using (MvPolynomial.isHomogeneous_X (ZMod 13) (5 : Fin 6)).pow 13
    exact hh1.add (by simpa using hX.mul hh2)
  have hX_mon : (X 5 ^ 13 : MvPolynomial (Fin 6) (ZMod 13)) =
      monomial (Finsupp.single 5 13) 1 := MvPolynomial.X_pow_eq_monomial
  have hX_ne : (X 5 ^ 13 : MvPolynomial (Fin 6) (ZMod 13)) ≠ 0 := by
    rw [hX_mon]; exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  have hsol1_ne := hypergeomSol_ne_zero (p := 13) (q := 3)
    (by decide) (by decide) hm₀ hmq le_rfl hl1
  have hsol2_ne := hypergeomSol_ne_zero (p := 13) (q := 3)
    (by decide) (by decide) hm₀ hmq (by decide) hl2
  have hi1 : leadIndex 13 3 m 1 le_rfl hl1 = 2 := by rw [leadIndex_eq_iff, hM]; decide
  have hi2 : leadIndex 13 3 m 2 (by decide) hl2 = 1 := by rw [leadIndex_eq_iff, hM]; decide
  have hlt : sigmaLexLt (Equiv.refl (Fin 6))
      (idLeadMon ((X 5 ^ 13 : MvPolynomial (Fin 6) (ZMod 13)) • hypergeomSol 13 3 m 2))
      (idLeadMon (hypergeomSol 13 3 m 1)) := by
    have hmon2 : idLeadMon
        ((X 5 ^ 13 : MvPolynomial (Fin 6) (ZMod 13)) • hypergeomSol 13 3 m 2) =
        Finsupp.single 5 13 + hypergeomLeadMon 13 3 m 2 := by
      rw [idLeadMon_eq, sigmaLeadMon_smul (Equiv.refl (Fin 6)) hX_ne hsol2_ne,
        hX_mon, scalarSigmaLeadMon_monomial (Equiv.refl (Fin 6)) _ one_ne_zero, ← idLeadMon_eq,
        idLeadMon_hypergeomSol (by decide) (by decide) hm₀ hmq (by decide) hl2]
    rw [hmon2, idLeadMon_hypergeomSol (by decide) (by decide) hm₀ hmq le_rfl hl1, sigmaLexLt_iff]
    refine ⟨1, fun j hj ↦ ?_, ?_⟩
    · obtain rfl : j = 0 := by omega
      simp only [Equiv.refl_apply, Finsupp.add_apply, Finsupp.single_apply,
        hypergeomLeadMon_apply m (by decide) hl2 0, hypergeomLeadMon_apply m le_rfl hl1 0,
        hi1, hi2, hM]
      decide
    · simp only [Equiv.refl_apply, Finsupp.add_apply, Finsupp.single_apply,
        hypergeomLeadMon_apply m (by decide) hl2 1, hypergeomLeadMon_apply m le_rfl hl1 1,
        hi1, hi2, hM]
      decide
  obtain ⟨hmon_I, hcoeff_I⟩ := idLeadMon_add_of_lt hsol1_ne hlt
  have hne : I ≠ hypergeomSol 13 3 m 1 := fun heq ↦ by
    have hsmul0 : (X 5 ^ 13 : MvPolynomial (Fin 6) (ZMod 13)) • hypergeomSol 13 3 m 2 = 0 := by
      simpa [I] using sub_eq_zero.mpr heq
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hsol2_ne
    exact mul_ne_zero hX_ne ha (congr_fun hsmul0 a)
  exact ⟨hkz, hhom, hmon_I, hcoeff_I, hne⟩

/-- Repaired uniqueness property for $\mathbb{F}_p$-hypergeometric solutions: for $1 \le l \le r$,
any homogeneous polynomial KZ solution $I(z)$ with individual variable degrees $\deg_{z_j} I_a < p$
having the same $\mathrm{id}$-leading monomial and $\mathrm{id}$-leading coefficient as $I^{[l]}(z)$
coincides with $I^{[l]}(z)$. -/
theorem eq_hypergeomSol_of_idLead_of_degreeOf_lt {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m)
    {I : Fin n → MvPolynomial (Fin n) (ZMod p)}
    (hI : IsKZSolution p q m I)
    (hhom : ∃ D : ℕ, ∀ a : Fin n, (I a).IsHomogeneous D)
    (hdeg : ∀ a j : Fin n, (I a).degreeOf j < p)
    (hmon : idLeadMon I = idLeadMon (hypergeomSol p q m l))
    (hcoeff : idLeadCoeff I = idLeadCoeff (hypergeomSol p q m l)) :
    I = hypergeomSol p q m l := by
  by_contra hne
  have hJ_ne : I - hypergeomSol p q m l ≠ 0 := sub_ne_zero.mpr hne
  set J := I - hypergeomSol p q m l
  have hsol_ne : hypergeomSol p q m l ≠ 0 := hypergeomSol_ne_zero hq hqp hm₀ hmq hl₁ hl₂
  have hI_ne : I ≠ 0 := fun h0 ↦
    idLeadCoeff_ne_zero hsol_ne (by rw [← hcoeff, h0, idLeadCoeff_eq, sigmaLeadCoeff_zero])
  obtain ⟨D, hD⟩ := hhom
  have hD_eq : D = hypergeomSolDeg p q m l := by
    have hd1 := idLeadMon_degree_of_isHomogeneous hI_ne hD
    have hd2 := idLeadMon_degree_of_isHomogeneous hsol_ne
      (hypergeomSol_isHomogeneous hq hqp hm₀ hmq hl₁ hl₂)
    rw [hmon, hd2] at hd1; exact hd1.symm
  have hJ_hom : ∀ b : Fin n, (J b).IsHomogeneous (hypergeomSolDeg p q m l) := fun b ↦
    (hD_eq ▸ hD b).sub (hypergeomSol_isHomogeneous hq hqp hm₀ hmq hl₁ hl₂ b)
  have hJ_kz : IsKZSolution p q m J :=
    isKZSolution_sub hI (hypergeomSol_isKZSolution hq hqp hm₀ hmq hl₁)
  set a := idLeadMon J
  have ha_lt_p : ∀ j : Fin n, a j < p := fun j ↦ by
    obtain ⟨b, hb⟩ := (mem_vecSupport_iff J a).mp (idLeadMon_mem_vecSupport hJ_ne)
    change (I b - hypergeomSol p q m l b).coeff a ≠ 0 at hb
    rw [coeff_sub_eq'] at hb
    by_cases hIb : (I b).coeff a ≠ 0
    · exact (MvPolynomial.monomial_le_degreeOf j
        (MvPolynomial.mem_support_iff.mpr hIb)).trans_lt (hdeg b j)
    · push Not at hIb; rw [hIb, zero_sub, neg_ne_zero] at hb
      exact (((hypergeomSol_coeff_ne_zero_iff hq hqp hm₀ hmq hl₁ hl₂ a).mp
        fun h0 ↦ hb (congr_fun h0 b)).2 j).trans_lt (exponentM_lt m j)
  have ha_sum : ∑ j : Fin n, a j = hypergeomSolDeg p q m l := by
    rw [sum_eq_finsupp_degree]; exact idLeadMon_degree_of_isHomogeneous hJ_ne hJ_hom
  have ha_lex : sigmaLexLt (Equiv.refl (Fin n)) a (hypergeomLeadMon p q m l) := by
    rw [← idLeadMon_hypergeomSol hq hqp hm₀ hmq hl₁ hl₂, ← hmon]
    exact sigmaLexLt_idLeadMon_sub_of_same_idLead hmon.symm hcoeff.symm hJ_ne
  obtain ⟨k, ⟨hCk, hCpre⟩, _⟩ := exists_first_nonzero_of_ne_zero (idLeadCoeff_ne_zero hJ_ne)
  obtain ⟨hpre_mod, _, hak_ne_mod, hgt_mod, _, _⟩ :=
    (isLeadingSystemSol_iff hq hqp hm₀ hmq hCk hCpre).mp
      (kzSolution_idLeadCoeff_omegaMatM hq hqp hJ_kz hJ_ne)
  have ha_pre : ∀ j < k, a j = exponentM p q m j := fun j hjk ↦ by
    have hval := congr_arg ZMod.val (hpre_mod j hjk)
    rwa [ZMod.val_natCast_of_lt (ha_lt_p j), ZMod.val_natCast_of_lt (exponentM_lt m j)] at hval
  have ha_gt : ∀ j : Fin n, k < j → a j = 0 := fun j hkj ↦ by
    have hval := congr_arg ZMod.val (hgt_mod j hkj)
    rwa [ZMod.val_natCast_of_lt (ha_lt_p j), ZMod.val_zero] at hval
  have hak_ne : a k ≠ exponentM p q m k := fun heq ↦ hak_ne_mod (by rw [heq])
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hlp_le : l * p ≤ ∑ j : Fin n, exponentM p q m j := (Nat.le_div_iff_mul_le hp).mp hl₂
  have hak_add : a k + l * p = ∑ j ∈ Finset.univ.filter (k ≤ ·), exponentM p q m j := by
    have h1 := sum_filter_lt_add_ge' k (fun j ↦ a j)
    have hlt_eq : ∑ j ∈ Finset.univ.filter (· < k), a j =
        ∑ j ∈ Finset.univ.filter (· < k), exponentM p q m j :=
      Finset.sum_congr rfl fun j hj ↦ ha_pre j (Finset.mem_filter.mp hj).2
    have hge_eq : ∑ j ∈ Finset.univ.filter (k ≤ ·), a j = a k := by
      rw [sum_filter_le_eq_add_gt' k,
        Finset.sum_eq_zero fun j hj ↦ ha_gt j (Finset.mem_filter.mp hj).2, add_zero]
    have h2 := sum_filter_lt_add_ge' k (exponentM p q m)
    have hdeg_def : hypergeomSolDeg p q m l = (∑ j : Fin n, exponentM p q m j) - l * p := rfl
    omega
  set i := leadIndex p q m l hl₁ hl₂
  rcases lt_trichotomy k i with hki | hki_eq | hik
  · obtain ⟨r, hr_pre, hr_lt⟩ := (sigmaLexLt_iff (Equiv.refl (Fin n)) _ _).mp ha_lex
    change (∀ j < r, a j = hypergeomLeadMon p q m l j) at hr_pre
    change a r < hypergeomLeadMon p q m l r at hr_lt
    have hkr : k = r := by
      rcases lt_trichotomy k r with hlt | heq | hgt
      · exfalso
        have hdr := hr_pre k hlt
        rw [hypergeomLeadMon_apply m hl₁ hl₂ k, ite_eq_left_iff.mpr fun h ↦ absurd hki h] at hdr
        exact hak_ne hdr
      · exact heq
      · exfalso
        have hri : r < i := hgt.trans hki
        rw [ha_pre r hgt, hypergeomLeadMon_apply m hl₁ hl₂ r,
          ite_eq_left_iff.mpr fun h ↦ absurd hri h] at hr_lt
        exact lt_irrefl _ hr_lt
    subst hkr
    rw [hypergeomLeadMon_apply m hl₁ hl₂ k, ite_eq_left_iff.mpr fun h ↦ absurd hki h] at hr_lt
    exact ne_of_lt hki ((leadIndex_eq_iff m hl₁ hl₂ k).mpr ⟨by omega, by omega⟩).symm
  · have ha_eq_d0 : a = hypergeomLeadMon p q m l := by
      have hk_def : leadIndex p q m l hl₁ hl₂ = k := hki_eq.symm
      ext j; rw [hypergeomLeadMon_apply m hl₁ hl₂ j, hk_def]
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; exact ha_pre j hlt
      · simp only [lt_irrefl, ↓reduceIte]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hgt)),
          ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hgt)]
        exact ha_gt j hgt
    rw [ha_eq_d0] at ha_lex; exact sigmaLexLt_irrefl (Equiv.refl (Fin n)) _ ha_lex
  · have hi_spec := leadIndex_spec m hl₁ hl₂
    change l * p ≤ ∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j ∧
      (∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j) - l * p <
        exponentM p q m i at hi_spec
    have hsplit_i := sum_filter_le_eq_add_gt' i (exponentM p q m)
    have hsub : Finset.univ.filter (k ≤ ·) ⊆ Finset.univ.filter (i < ·) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_lt_of_le hik (Finset.mem_filter.mp hj).2⟩
    have hle_tail := Finset.sum_le_sum_of_subset (f := exponentM p q m) hsub
    omega

/-- Unconditional uniqueness at the top index $l = r$: when $1 \le r$, any homogeneous polynomial
KZ solution $I(z)$ with the same $\mathrm{id}$-leading monomial and $\mathrm{id}$-leading
coefficient as $I^{[r]}(z)$ coincides with $I^{[r]}(z)$, without any separate variable-degree
hypothesis. -/
theorem eq_hypergeomSol_rank_of_idLead {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    (hr : 1 ≤ hypergeomRank p q m)
    {I : Fin n → MvPolynomial (Fin n) (ZMod p)}
    (hI : IsKZSolution p q m I)
    (hhom : ∃ D : ℕ, ∀ a : Fin n, (I a).IsHomogeneous D)
    (hmon : idLeadMon I = idLeadMon (hypergeomSol p q m (hypergeomRank p q m)))
    (hcoeff : idLeadCoeff I = idLeadCoeff (hypergeomSol p q m (hypergeomRank p q m))) :
    I = hypergeomSol p q m (hypergeomRank p q m) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hsol_ne := hypergeomSol_ne_zero hq hqp hm₀ hmq hr le_rfl
  have hI_ne : I ≠ 0 := fun h0 ↦
    idLeadCoeff_ne_zero hsol_ne (by rw [← hcoeff, h0, idLeadCoeff_eq, sigmaLeadCoeff_zero])
  obtain ⟨D, hD⟩ := hhom
  have hD_eq : D = hypergeomSolDeg p q m (hypergeomRank p q m) := by
    have hd1 := idLeadMon_degree_of_isHomogeneous hI_ne hD
    have hd2 := idLeadMon_degree_of_isHomogeneous hsol_ne
      (hypergeomSol_isHomogeneous hq hqp hm₀ hmq hr le_rfl)
    rw [hmon, hd2] at hd1; exact hd1.symm
  have hD_lt : D < p := by
    rw [hD_eq]
    change (∑ j : Fin n, exponentM p q m j) - ((∑ j : Fin n, exponentM p q m j) / p) * p < p
    rw [Nat.mul_comm]
    have hmod := Nat.mod_lt (∑ j : Fin n, exponentM p q m j) hp
    have hdiv := Nat.div_add_mod (∑ j : Fin n, exponentM p q m j) p
    omega
  refine eq_hypergeomSol_of_idLead_of_degreeOf_lt hq hqp hm₀ hmq hr le_rfl hI ⟨D, hD⟩
    (fun a j ↦ ?_) hmon hcoeff
  rw [MvPolynomial.degreeOf_lt_iff hp]
  intro d hd
  have hd_deg : ∑ k : Fin n, d k = D := by
    have h1 := hD a (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h1
    simpa using h1
  have hle := Finset.single_le_sum (f := fun k ↦ d k) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
  omega

/-! ### Section 8.2: $L$-Admissible Solutions and Filtration -/

/-- A polynomial vector $I(z) \in (\mathbb{F}_p[z_1, \dots, z_n])^n$ is $L$-admissible for
$L = (L_1, \dots, L_n) \in \mathbb{N}^n$ if $\partial^{L_j + 1} I_a / \partial z_j^{L_j + 1} = 0$
for all $j, a \in \{1, \dots, n\}$. -/
def IsLAdmissible (p : ℕ) {n : ℕ} (L : Fin n → ℕ)
    (I : Fin n → MvPolynomial (Fin n) (ZMod p)) : Prop :=
  ∀ j a : Fin n, ((pderiv j)^[L j + 1]) (I a) = 0

/-- Unapplied unfolding equation for `IsLAdmissible`. -/
theorem isLAdmissible_def (p : ℕ) {n : ℕ} (L : Fin n → ℕ) :
    IsLAdmissible p L = fun I ↦ ∀ j a : Fin n, ((pderiv j)^[L j + 1]) (I a) = 0 := by
  ext I; rfl

/-- Unfolding equivalence for `IsLAdmissible`. -/
@[simp, grind =]
theorem isLAdmissible_iff (p : ℕ) {n : ℕ} (L : Fin n → ℕ)
    (I : Fin n → MvPolynomial (Fin n) (ZMod p)) :
    IsLAdmissible p L I ↔ ∀ j a : Fin n, ((pderiv j)^[L j + 1]) (I a) = 0 :=
  Iff.rfl

private theorem iterate_pderiv_zero {p n : ℕ} (j : Fin n) :
    ∀ k : ℕ, ((pderiv j)^[k]) (0 : MvPolynomial (Fin n) (ZMod p)) = 0
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', iterate_pderiv_zero j k, map_zero]

private theorem iterate_pderiv_add {p n : ℕ} (j : Fin n) :
    ∀ (k : ℕ) (f g : MvPolynomial (Fin n) (ZMod p)),
      ((pderiv j)^[k]) (f + g) = ((pderiv j)^[k]) f + ((pderiv j)^[k]) g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [Function.iterate_succ_apply']; rw [iterate_pderiv_add j k f g, map_add]

private theorem iterate_pderiv_frobenius_mul {p n : ℕ} (j : Fin n) (c : frobeniusSubring p n) :
    ∀ (k : ℕ) (f : MvPolynomial (Fin n) (ZMod p)),
      ((pderiv j)^[k]) (c.1 * f) = c.1 * ((pderiv j)^[k]) f
  | 0, _ => rfl
  | k + 1, f => by
    simp only [Function.iterate_succ_apply']
    rw [iterate_pderiv_frobenius_mul j c k f, pderiv_mul,
      pderiv_eq_zero_of_mem_frobeniusSubring c.2 j, zero_mul, zero_add]

private theorem isLAdmissible_zero (p : ℕ) {n : ℕ} (L : Fin n → ℕ) : IsLAdmissible p L 0 :=
  fun j _ ↦ iterate_pderiv_zero j (L j + 1)

private theorem isLAdmissible_add {p n : ℕ} {L : Fin n → ℕ}
    {I J : Fin n → MvPolynomial (Fin n) (ZMod p)}
    (hI : IsLAdmissible p L I) (hJ : IsLAdmissible p L J) : IsLAdmissible p L (I + J) :=
  fun j a ↦ by rw [Pi.add_apply, iterate_pderiv_add, hI j a, hJ j a, add_zero]

private theorem isLAdmissible_smul_frobenius {p n : ℕ} {L : Fin n → ℕ}
    (c : frobeniusSubring p n) {I : Fin n → MvPolynomial (Fin n) (ZMod p)}
    (hI : IsLAdmissible p L I) : IsLAdmissible p L (c • I) := fun j a ↦ by
  have hsmul : (c • I) a = c.1 * I a := rfl
  rw [hsmul, iterate_pderiv_frobenius_mul, hI j a, mul_zero]

/-- The $\mathbb{F}_p[z^p]$-module of all polynomial solutions of the KZ system. -/
noncomputable def kzSolutionModule (p q : ℕ) {n : ℕ} (m : Fin n → ℕ) :
    Submodule (frobeniusSubring p n) (Fin n → MvPolynomial (Fin n) (ZMod p)) where
  carrier := {I | IsKZSolution p q m I}
  zero_mem' := isKZSolution_zero p q n m
  add_mem' hI hJ := isKZSolution_add hI hJ
  smul_mem' c _ hI := isKZSolution_smul_frobenius c hI

/-- Membership criterion for `kzSolutionModule`. -/
@[simp, grind =]
theorem mem_kzSolutionModule_iff {p q n : ℕ} {m : Fin n → ℕ}
    {I : Fin n → MvPolynomial (Fin n) (ZMod p)} :
    I ∈ kzSolutionModule p q m ↔ IsKZSolution p q m I :=
  Iff.rfl

/-- The $\mathbb{F}_p[z^p]$-submodule $\mathcal{M}_L$ of all $L$-admissible polynomial solutions of
the KZ system. -/
noncomputable def lAdmissibleModule (p q : ℕ) {n : ℕ} (m L : Fin n → ℕ) :
    Submodule (frobeniusSubring p n) (Fin n → MvPolynomial (Fin n) (ZMod p)) where
  carrier := {I | IsKZSolution p q m I ∧ IsLAdmissible p L I}
  zero_mem' := ⟨isKZSolution_zero p q n m, isLAdmissible_zero p L⟩
  add_mem' hI hJ := ⟨isKZSolution_add hI.1 hJ.1, isLAdmissible_add hI.2 hJ.2⟩
  smul_mem' c _ hI := ⟨isKZSolution_smul_frobenius c hI.1, isLAdmissible_smul_frobenius c hI.2⟩

/-- Membership criterion for `lAdmissibleModule`. -/
@[simp, grind =]
theorem mem_lAdmissibleModule_iff {p q n : ℕ} {m L : Fin n → ℕ}
    {I : Fin n → MvPolynomial (Fin n) (ZMod p)} :
    I ∈ lAdmissibleModule p q m L ↔ IsKZSolution p q m I ∧ IsLAdmissible p L I :=
  Iff.rfl

/-- Every $L$-admissible submodule $\mathcal{M}_L$ is contained in `kzSolutionModule`. -/
theorem lAdmissibleModule_le_kzSolutionModule (p q : ℕ) {n : ℕ} (m L : Fin n → ℕ) :
    lAdmissibleModule p q m L ≤ kzSolutionModule p q m :=
  fun _ hI ↦ hI.1

private theorem coeff_iterate_pderiv {p n : ℕ} (j : Fin n) :
    ∀ (k : ℕ) (f : MvPolynomial (Fin n) (ZMod p)) (u : Fin n →₀ ℕ),
      (((pderiv j)^[k]) f).coeff u =
        (∏ r ∈ Finset.range k, ((u j + 1 + r : ℕ) : ZMod p)) *
          f.coeff (u + Finsupp.single j k)
  | 0, _, _ => by simp
  | k + 1, f, u => by
    rw [Function.iterate_succ_apply', MvPolynomial.coeff_pderiv, ← Nat.cast_add_one,
      coeff_iterate_pderiv j k f (u + Finsupp.single j 1), Finset.prod_range_succ']
    have hshift : ∀ r : ℕ,
        (((u + Finsupp.single j 1 : Fin n →₀ ℕ) j) + 1 + r : ℕ) = u j + 1 + (r + 1) := fun r ↦ by
      rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega
    simp_rw [hshift]
    rw [add_assoc, ← Finsupp.single_add, Nat.add_comm 1 k, Nat.add_zero]
    ring

private theorem iterate_pderiv_eq_zero_iff {p n : ℕ} [Fact p.Prime]
    (j : Fin n) (L : ℕ) (f : MvPolynomial (Fin n) (ZMod p)) :
    ((pderiv j)^[L + 1]) f = 0 ↔ ∀ d ∈ f.support, d j % p ≤ L := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  constructor
  · intro h0 d hd
    by_contra hgt; push Not at hgt
    have hf_ne : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    set r₀ := d j % p
    have hr₀_lt : r₀ < p := Nat.mod_lt _ hp
    have hr₀_le : r₀ ≤ d j := Nat.mod_le _ _
    let u : Fin n →₀ ℕ := d - Finsupp.single j (L + 1)
    have hu_add : u + Finsupp.single j (L + 1) = d := by
      ext s; by_cases hs : s = j
      · subst hs; simp only [u, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [u, hs]
    have huj : u j = d j - (L + 1) := by simp [u, Finsupp.single_eq_same]
    have hc := congr_arg (fun g : MvPolynomial (Fin n) (ZMod p) ↦ g.coeff u) h0
    rw [coeff_iterate_pderiv, hu_add, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    have hprod_ne : ∏ r ∈ Finset.range (L + 1), ((u j + 1 + r : ℕ) : ZMod p) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro r hr
      have hrL : r ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hdiv := Nat.div_add_mod (d j) p
      have heq_nat : u j + 1 + r = p * (d j / p) + (r₀ - L + r) := by dsimp only [r₀] at *; omega
      rw [heq_nat, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (ZMod p) p, zero_mul, zero_add,
        Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    exact mul_ne_zero hprod_ne hf_ne hc
  · intro hle; ext u
    rw [coeff_iterate_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    set d := u + Finsupp.single j (L + 1)
    by_cases hd : d ∈ f.support
    · have hr₀_le : d j % p ≤ L := hle d hd
      have hdj : d j = u j + (L + 1) := by simp [d, Finsupp.single_eq_same]
      have hdiv := Nat.div_add_mod (d j) p
      let r : ℕ := L - d j % p
      have hr_mem : r ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
      have hfac0 : ((u j + 1 + r : ℕ) : ZMod p) = 0 := by
        have heq_nat : u j + 1 + r = p * (d j / p) := by dsimp only [r]; omega
        rw [heq_nat, Nat.cast_mul, CharP.cast_eq_zero (ZMod p) p, zero_mul]
      rw [Finset.prod_eq_zero hr_mem hfac0, zero_mul]
    · rw [MvPolynomial.notMem_support_iff.mp hd, mul_zero]

private theorem monomial_mul_p_mem_frobeniusSubring' {p n : ℕ}
    (c : ZMod p) (qexp : Fin n →₀ ℕ) : monomial (p • qexp) c ∈ frobeniusSubring p n := by
  have hmon : (monomial (p • qexp) c : MvPolynomial (Fin n) (ZMod p)) =
      C c * ∏ j : Fin n, ((X j : MvPolynomial (Fin n) (ZMod p)) ^ p) ^ qexp j := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    exact congr_arg _ (Finset.prod_congr rfl fun j _ ↦ by
      rw [Finsupp.smul_apply, smul_eq_mul, pow_mul])
  rw [hmon]
  exact Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨c, rfl⟩))
    (Subring.prod_mem _ fun j _ ↦ Subring.pow_mem _ (Subring.subset_closure (Or.inr ⟨j, rfl⟩)) _)

/-- For a prime $p$, a polynomial $f \in \mathbb{F}_p[z_1, \dots, z_n]$ belongs to the Frobenius
subring $\mathbb{F}_p[z_1^p, \dots, z_n^p]$ if and only if $\partial f / \partial z_j = 0$ for all
$j \in \{1, \dots, n\}$. -/
theorem mem_frobeniusSubring_iff_pderiv_eq_zero {p n : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin n) (ZMod p)) :
    f ∈ frobeniusSubring p n ↔ ∀ j : Fin n, pderiv j f = 0 := by
  refine ⟨fun hf j ↦ pderiv_eq_zero_of_mem_frobeniusSubring hf j, fun hpd ↦ ?_⟩
  have hmod : ∀ d ∈ f.support, ∀ j : Fin n, d j % p = 0 := fun d hd j ↦ by
    have h0 : ((pderiv j)^[0 + 1]) f = 0 := hpd j
    exact Nat.eq_zero_of_le_zero ((iterate_pderiv_eq_zero_iff j 0 f).mp h0 d hd)
  rw [MvPolynomial.as_sum f]
  refine Subring.sum_mem _ fun d hd ↦ ?_
  let qexp : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ d j / p
  have hd_eq : d = p • qexp := by
    ext j; have hqj : qexp j = d j / p := rfl
    rw [Finsupp.smul_apply, smul_eq_mul, hqj]
    have hdiv := Nat.div_add_mod (d j) p; have hm := hmod d hd j; omega
  rw [hd_eq]; exact monomial_mul_p_mem_frobeniusSubring' (f.coeff (p • qexp)) qexp

/-- Characterization of the $(0, \dots, 0)$-admissible submodule $\mathcal{M}_{(0,\dots,0)}$:
$I \in \mathcal{M}_{(0,\dots,0)}$ if and only if each coordinate $I_a$ lies in $\mathbb{F}_p[z^p]$
and $I$ satisfies the algebraic Casimir and weight equations. -/
theorem mem_lAdmissibleModule_zero_iff {p q n : ℕ} [Fact p.Prime] {m : Fin n → ℕ}
    {I : Fin n → MvPolynomial (Fin n) (ZMod p)} :
    I ∈ lAdmissibleModule p q m 0 ↔
      (∀ a : Fin n, I a ∈ frobeniusSubring p n) ∧
        (∀ i a : Fin n,
          ∑ j ∈ Finset.univ.erase i,
            (∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k)) *
              ∑ b : Fin n, C (omegaMat p m i j a b) * I b = 0) ∧
        IsKZWeightEq p m I := by
  rw [mem_lAdmissibleModule_iff]
  have hadm : IsLAdmissible p 0 I ↔ ∀ a : Fin n, I a ∈ frobeniusSubring p n := by
    simp only [isLAdmissible_iff, Pi.zero_apply, Nat.zero_add, Function.iterate_one,
      mem_frobeniusSubring_iff_pderiv_eq_zero]
    exact ⟨fun h a j ↦ h j a, fun h j a ↦ h a j⟩
  refine ⟨fun ⟨⟨hdiff, hw⟩, h0⟩ ↦ ?_, fun ⟨hfrob, halg, hw⟩ ↦ ?_⟩
  · have hfrob := hadm.mp h0
    refine ⟨hfrob, fun i a ↦ ?_, hw⟩
    have hi := hdiff i a
    rw [pderiv_eq_zero_of_mem_frobeniusSubring (hfrob a) i, mul_zero, smul_zero] at hi
    exact hi.symm
  · refine ⟨⟨fun i a ↦ ?_, hw⟩, hadm.mpr hfrob⟩
    rw [pderiv_eq_zero_of_mem_frobeniusSubring (hfrob a) i, mul_zero, smul_zero, halg i a]

/-- A constant polynomial vector lies in $\mathcal{M}_{(0,\dots,0)}$ if and only if it solves the
KZ system. -/
theorem const_mem_lAdmissibleModule_zero_iff {p q n : ℕ} {m : Fin n → ℕ}
    (v : Fin n → ZMod p) :
    (fun a : Fin n ↦ C (v a)) ∈ lAdmissibleModule p q m 0 ↔
      IsKZSolution p q m (fun a : Fin n ↦ C (v a)) := by
  simp

/-- Every constant polynomial solution of the KZ system lies in $\mathcal{M}_{(0,\dots,0)}$. -/
theorem const_mem_lAdmissibleModule_zero {p q n : ℕ} {m : Fin n → ℕ}
    {v : Fin n → ZMod p}
    (hsol : IsKZSolution p q m (fun a : Fin n ↦ C (v a))) :
    (fun a : Fin n ↦ C (v a)) ∈ lAdmissibleModule p q m 0 :=
  (const_mem_lAdmissibleModule_zero_iff v).mpr hsol

/-- Filtration monotonicity: if $L_j \le L'_j$ for all $j$, then
$\mathcal{M}_L \le \mathcal{M}_{L'}$. -/
theorem lAdmissibleModule_mono {p q n : ℕ} {m L L' : Fin n → ℕ}
    (hLL' : ∀ j : Fin n, L j ≤ L' j) :
    lAdmissibleModule p q m L ≤ lAdmissibleModule p q m L' := by
  rintro I ⟨hkz, hL⟩
  refine ⟨hkz, fun j a ↦ ?_⟩
  have hsplit : L' j + 1 = (L' j - L j) + (L j + 1) := by have := hLL' j; omega
  rw [hsplit, Function.iterate_add_apply, hL j a, iterate_pderiv_zero]

/-- Primality witness for $p = 5$. -/
local instance instFactPrime5LAdm : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Counterexample to taking $L = (M_1 + 1, \dots, M_n + 1)$: at $n = 2$, $p = 5$, $q = 3$, and
$m = (2, 2)$ (where $M = (1, 1)$ and $r = 0$, so $\mathcal{M} = 0$), the vector
$I(z) = ((z_1 - z_2)^2, -(z_1 - z_2)^2)$ belongs to $\mathcal{M}_{(M_1 + 1, M_2 + 1)}$ but not to
$\mathcal{M}$. -/
theorem thm_L_adm_plus_one_counterexample :
    let m : Fin 2 → ℕ := ![2, 2]
    let I : Fin 2 → MvPolynomial (Fin 2) (ZMod 5) := ![(X 0 - X 1) ^ 2, -((X 0 - X 1) ^ 2)]
    exponentM 5 3 m = ![1, 1] ∧
      hypergeomRank 5 3 m = 0 ∧
      hypergeomModule 5 3 m = ⊥ ∧
      I ∈ lAdmissibleModule 5 3 m (fun j ↦ exponentM 5 3 m j + 1) ∧
      I ∉ hypergeomModule 5 3 m ∧
      lAdmissibleModule 5 3 m (fun j ↦ exponentM 5 3 m j + 1) ≠ hypergeomModule 5 3 m := by
  intro m I
  have hM : exponentM 5 3 m = ![1, 1] := by
    ext j; have h3 : (3 : ZMod 5) ≠ 0 := by decide
    fin_cases j <;> exact (exponentM_unique m _ (by decide)
      (by dsimp [m]; field_simp [h3]; decide)).symm
  have hrank : hypergeomRank 5 3 m = 0 := by
    change (∑ j : Fin 2, exponentM 5 3 m j) / 5 = 0; rw [hM]; decide
  have hmod_bot : hypergeomModule 5 3 m = ⊥ := by
    change Submodule.span (frobeniusSubring 5 2)
      (Set.range fun l : Fin (hypergeomRank 5 3 m) ↦ hypergeomSol 5 3 m (l.1 + 1)) = ⊥
    rw [hrank, Set.range_eq_empty, Submodule.span_empty]
  have hp0 : pderiv (0 : Fin 2) ((X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 5)) ^ 2) =
      2 * (X 0 - X 1) := by
    rw [pderiv_pow, map_sub, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring
  have hp1 : pderiv (1 : Fin 2) ((X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 5)) ^ 2) =
      -2 * (X 0 - X 1) := by
    rw [pderiv_pow, map_sub, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), pderiv_X_self]; ring
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hC3 : (C (3 : ZMod 5) : MvPolynomial (Fin 2) (ZMod 5)) = 3 := map_ofNat _ 3
  have hC2 : (C (2 : ZMod 5) : MvPolynomial (Fin 2) (ZMod 5)) = 2 := map_ofNat _ 2
  have hCm2 : (C (-(2 : ZMod 5)) : MvPolynomial (Fin 2) (ZMod 5)) = -2 := by
    rw [map_neg, map_ofNat]
  have hchar : (5 : MvPolynomial (Fin 2) (ZMod 5)) = 0 := by
    simpa [map_ofNat] using congr_arg
      (C : ZMod 5 →+* MvPolynomial (Fin 2) (ZMod 5)) (by decide : (5 : ZMod 5) = 0)
  have hkz : IsKZSolution 5 3 m I := by
    refine ⟨fun i a ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases a <;>
      · simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue, I, m, herase0, herase1,
          Finset.prod_singleton, Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty,
          one_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, omegaMat_apply,
          map_neg, hp0, hp1, MvPolynomial.smul_eq_C_mul]
        norm_num [hC3, hC2, hCm2]
        first | linear_combination (2 * (X 0 - X 1) ^ 2) * hchar
              | linear_combination (-2 * (X 0 - X 1) ^ 2) * hchar
    · change ∑ a : Fin 2, C (m a : ZMod 5) * I a = 0; simp [Fin.sum_univ_two, I, m]
  have hhom_sq : ((X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 5)) ^ 2).IsHomogeneous 2 := by
    simpa using ((MvPolynomial.isHomogeneous_X (ZMod 5) (0 : Fin 2)).sub
      (MvPolynomial.isHomogeneous_X (ZMod 5) (1 : Fin 2))).pow 2
  have hhom_I : ∀ a : Fin 2, (I a).IsHomogeneous 2 := fun a ↦ by
    fin_cases a <;> [exact hhom_sq; exact hhom_sq.neg]
  have hadm : IsLAdmissible 5 (fun j ↦ exponentM 5 3 m j + 1) I := fun j a ↦ by
    rw [iterate_pderiv_eq_zero_iff]
    intro d hd
    have hd_sum : ∑ k : Fin 2, d k = 2 := by
      have h1 := hhom_I a (MvPolynomial.mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h1
      simpa using h1
    have hdj_le : d j ≤ 2 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hd_sum
    have hMj : exponentM 5 3 m j = 1 := by rw [hM]; fin_cases j <;> rfl
    have hmod_le : d j % 5 ≤ d j := Nat.mod_le _ _
    dsimp only; rw [hMj]; omega
  have hI_mem : I ∈ lAdmissibleModule 5 3 m (fun j ↦ exponentM 5 3 m j + 1) := ⟨hkz, hadm⟩
  have hI_ne : I ≠ 0 := fun h0 ↦ by
    have hev := congr_arg (eval (![1, 0] : Fin 2 → ZMod 5)) (congr_fun h0 0)
    simp [I] at hev
  have hI_not_mem : I ∉ hypergeomModule 5 3 m := by rw [hmod_bot, Submodule.mem_bot]; exact hI_ne
  exact ⟨hM, hrank, hmod_bot, hI_mem, hI_not_mem, fun heq ↦ hI_not_mem (heq ▸ hI_mem)⟩

/-! ### Homogeneous Decomposition and Leading-Term Reduction Step -/

private theorem isHomogeneous_finset_sum {ι : Type*} (s : Finset ι) {n d : ℕ}
    {R : Type*} [CommSemiring R] (g : ι → MvPolynomial (Fin n) R)
    (hg : ∀ x ∈ s, (g x).IsHomogeneous d) : (∑ x ∈ s, g x).IsHomogeneous d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_zero (Fin n) R d
  | @insert x t hxt ih =>
    rw [Finset.sum_insert hxt]
    exact (hg x (Finset.mem_insert_self x t)).add
      (ih fun y hy ↦ hg y (Finset.mem_insert_of_mem hy))

private theorem weight_one_single {n : ℕ} (i : Fin n) :
    (Finsupp.weight 1) (Finsupp.single i 1 : Fin n →₀ ℕ) = 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]; simp

private theorem pderiv_eq_zero_of_isHomogeneous_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin n) {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous 0) : pderiv i f = 0 := by
  ext d
  rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hc : f.coeff (d + Finsupp.single i 1) = 0
  · rw [hc, zero_mul]
  · exfalso; have hdeg := hf hc; rw [map_add, weight_one_single] at hdeg; omega

private theorem isHomogeneous_pderiv_succ {n e : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin n) {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous (e + 1)) :
    (pderiv i f).IsHomogeneous e := by
  intro d hd; rw [MvPolynomial.coeff_pderiv] at hd
  have hdeg := hf (left_ne_zero_of_mul hd)
  rw [map_add, weight_one_single] at hdeg; omega

private theorem sum_homogeneousComponent_of_lt {n B : ℕ} {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin n) R} (hB : f.totalDegree < B) :
    ∑ k ∈ Finset.range B, (MvPolynomial.homogeneousComponent k) f = f := by
  rw [← Finset.sum_subset (Finset.range_mono (by omega : f.totalDegree + 1 ≤ B))]
  · exact MvPolynomial.sum_homogeneousComponent f
  · intro k hkB hknot
    have hgt : f.totalDegree < k := by simp only [Finset.mem_range] at hkB hknot; omega
    refine MvPolynomial.homogeneousComponent_eq_zero' k f fun s hs ↦ ?_
    have hle : s.degree ≤ f.totalDegree := by
      simpa [Finsupp.degree_apply, Finsupp.sum] using MvPolynomial.le_totalDegree hs
    omega

private theorem sum_homogeneousComponent_vec {n : ℕ} {R : Type*} [CommSemiring R]
    (I : Fin n → MvPolynomial (Fin n) R) :
    I = ∑ D ∈ Finset.range ((Finset.univ.sup fun a : Fin n ↦ (I a).totalDegree) + 1),
      fun a : Fin n ↦ (MvPolynomial.homogeneousComponent D) (I a) := by
  funext a
  rw [Finset.sum_apply, sum_homogeneousComponent_of_lt
    (Nat.lt_succ_of_le (Finset.le_sup (f := fun b : Fin n ↦ (I b).totalDegree)
      (Finset.mem_univ a)))]

private theorem isKZSolution_homogeneousComponent {p q n : ℕ} {m : Fin n → ℕ}
    {I : Fin n → MvPolynomial (Fin n) (ZMod p)} (hI : IsKZSolution p q m I) (D : ℕ) :
    IsKZSolution p q m (fun a ↦ (MvPolynomial.homogeneousComponent D) (I a)) := by
  refine ⟨fun i a ↦ ?_, ?_⟩
  · by_cases hn2 : 2 ≤ n
    · let B : ℕ := (Finset.univ.sup fun b : Fin n ↦ (I b).totalDegree) + D + 1
      have hB_lt : ∀ b : Fin n, (I b).totalDegree < B := fun b ↦ by
        have hle := Finset.le_sup (f := fun c : Fin n ↦ (I c).totalDegree) (Finset.mem_univ b)
        dsimp only [B]; omega
      have hD_mem : D ∈ Finset.range B := Finset.mem_range.mpr (by dsimp only [B]; omega)
      set P : MvPolynomial (Fin n) (ZMod p) := ∏ k ∈ Finset.univ.erase i, (X i - X k)
      have hP_hom : P.IsHomogeneous (n - 1) := by
        have hcard : (Finset.univ.erase i).card = n - 1 := by simp
        simpa [hcard] using MvPolynomial.IsHomogeneous.prod (Finset.univ.erase i)
          (fun k ↦ (X i - X k : MvPolynomial (Fin n) (ZMod p))) (fun _ ↦ 1) fun k _ ↦
          (MvPolynomial.isHomogeneous_X (ZMod p) i).sub (MvPolynomial.isHomogeneous_X (ZMod p) k)
      have hQ_hom : ∀ j ∈ Finset.univ.erase i,
          (∏ k ∈ (Finset.univ.erase i).erase j,
            (X i - X k : MvPolynomial (Fin n) (ZMod p))).IsHomogeneous (n - 2) := fun j hj ↦ by
        have hcard : ((Finset.univ.erase i).erase j).card = n - 2 := by
          rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]; omega
        simpa [hcard] using MvPolynomial.IsHomogeneous.prod ((Finset.univ.erase i).erase j)
          (fun k ↦ (X i - X k : MvPolynomial (Fin n) (ZMod p))) (fun _ ↦ 1) fun k _ ↦
          (MvPolynomial.isHomogeneous_X (ZMod p) i).sub (MvPolynomial.isHomogeneous_X (ZMod p) k)
      let lhsTerm : ℕ → MvPolynomial (Fin n) (ZMod p) := fun k ↦
        (q : ZMod p) • (P * pderiv i ((MvPolynomial.homogeneousComponent k) (I a)))
      let rhsTerm : ℕ → MvPolynomial (Fin n) (ZMod p) := fun k ↦
        ∑ j ∈ Finset.univ.erase i, (∏ r ∈ (Finset.univ.erase i).erase j, (X i - X r)) *
          ∑ b : Fin n, C (omegaMat p m i j a b) * (MvPolynomial.homogeneousComponent k) (I b)
      have hlhs_hom : ∀ k : ℕ, (lhsTerm k).IsHomogeneous ((n - 2) + k) := fun k ↦ by
        dsimp only [lhsTerm]
        rcases k with _ | e
        · rw [pderiv_eq_zero_of_isHomogeneous_zero i
            (MvPolynomial.homogeneousComponent_isHomogeneous 0 (I a)), mul_zero, smul_zero]
          exact MvPolynomial.isHomogeneous_zero _ _ _
        · rw [MvPolynomial.smul_eq_C_mul]
          have hmul := (MvPolynomial.isHomogeneous_C (Fin n) (q : ZMod p)).mul
            (hP_hom.mul (isHomogeneous_pderiv_succ i
              (MvPolynomial.homogeneousComponent_isHomogeneous (e + 1) (I a))))
          rwa [show 0 + (n - 1 + e) = n - 2 + (e + 1) by omega] at hmul
      have hrhs_hom : ∀ k : ℕ, (rhsTerm k).IsHomogeneous ((n - 2) + k) := fun k ↦
        isHomogeneous_finset_sum (Finset.univ.erase i) _ fun j hj ↦
          (hQ_hom j hj).mul (isHomogeneous_finset_sum Finset.univ _ fun b _ ↦ by
            simpa using (MvPolynomial.isHomogeneous_C (Fin n) (omegaMat p m i j a b)).mul
              (MvPolynomial.homogeneousComponent_isHomogeneous k (I b)))
      have hlhs_sum : ∑ k ∈ Finset.range B, lhsTerm k = (q : ZMod p) • (P * pderiv i (I a)) := by
        conv_rhs => rw [← sum_homogeneousComponent_of_lt (hB_lt a)]
        rw [map_sum, Finset.mul_sum, Finset.smul_sum]
      have hrhs_sum : ∑ k ∈ Finset.range B, rhsTerm k =
          ∑ j ∈ Finset.univ.erase i, (∏ r ∈ (Finset.univ.erase i).erase j, (X i - X r)) *
            ∑ b : Fin n, C (omegaMat p m i j a b) * I b := by
        dsimp only [rhsTerm]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.mul_sum, sum_homogeneousComponent_of_lt (hB_lt b)]
      have heq_comp := congr_arg (MvPolynomial.homogeneousComponent ((n - 2) + D)) (hI.1 i a)
      change (MvPolynomial.homogeneousComponent ((n - 2) + D))
          ((q : ZMod p) • (P * pderiv i (I a))) =
        (MvPolynomial.homogeneousComponent ((n - 2) + D))
          (∑ j ∈ Finset.univ.erase i, (∏ r ∈ (Finset.univ.erase i).erase j, (X i - X r)) *
            ∑ b : Fin n, C (omegaMat p m i j a b) * I b) at heq_comp
      rw [← hlhs_sum, ← hrhs_sum, map_sum, map_sum] at heq_comp
      have hlhs_proj : ∀ k ∈ Finset.range B,
          (MvPolynomial.homogeneousComponent ((n - 2) + D)) (lhsTerm k) =
            if k = D then lhsTerm k else 0 := fun k _ ↦ by
        rw [MvPolynomial.homogeneousComponent_of_mem
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (hlhs_hom k))]; simp [eq_comm]
      have hrhs_proj : ∀ k ∈ Finset.range B,
          (MvPolynomial.homogeneousComponent ((n - 2) + D)) (rhsTerm k) =
            if k = D then rhsTerm k else 0 := fun k _ ↦ by
        rw [MvPolynomial.homogeneousComponent_of_mem
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (hrhs_hom k))]; simp [eq_comm]
      rw [Finset.sum_congr rfl hlhs_proj, Finset.sum_congr rfl hrhs_proj,
        Finset.sum_ite_eq' _ D, Finset.sum_ite_eq' _ D,
        ite_eq_left_iff.mpr fun h ↦ absurd hD_mem h,
        ite_eq_left_iff.mpr fun h ↦ absurd hD_mem h] at heq_comp
      exact heq_comp
    · have herase : Finset.univ.erase i = ∅ := by
        ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty,
          iff_false, not_not]; ext; have := i.2; have := k.2; omega
      have hbase := hI.1 i a
      rw [herase, Finset.prod_empty, one_mul, Finset.sum_empty] at hbase ⊢
      rcases D with _ | e
      · rw [pderiv_eq_zero_of_isHomogeneous_zero i
          (MvPolynomial.homogeneousComponent_isHomogeneous 0 (I a)), smul_zero]
      · have hcomm : (q : ZMod p) • pderiv i ((MvPolynomial.homogeneousComponent (e + 1)) (I a)) =
            (MvPolynomial.homogeneousComponent e) ((q : ZMod p) • pderiv i (I a)) := by
          ext d
          rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_pderiv,
            MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent,
            MvPolynomial.coeff_smul, MvPolynomial.coeff_pderiv]
          have hdeg : (d + Finsupp.single i 1).degree = d.degree + 1 := by
            rw [map_add, show (Finsupp.single i 1 : Fin n →₀ ℕ).degree = 1 by
              simp [Finsupp.degree_apply]]
          rw [hdeg]; split_ifs with h1 h2 h2 <;> [rfl; omega; omega; simp]
        rw [hcomm, hbase, map_zero]
  · ext d
    rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    simp_rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_homogeneousComponent]
    by_cases hd : d.degree = D
    · simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h]
      have hw := congr_arg (fun f : MvPolynomial (Fin n) (ZMod p) ↦ f.coeff d) hI.2
      rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hw
      simp_rw [MvPolynomial.coeff_C_mul] at hw; exact hw
    · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd, mul_zero]; simp

private theorem idLeadCoeff_hypergeomSol_leadIndex_ne_zero' {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    idLeadCoeff (hypergeomSol p q m l) (leadIndex p q m l hl₁ hl₂) ≠ 0 := by
  have hne : hypergeomSol p q m l ≠ 0 := hypergeomSol_ne_zero hq hqp hm₀ hmq hl₁ hl₂
  obtain ⟨i₀, ⟨hCi₀, hpre₀⟩, _⟩ := exists_first_nonzero_of_ne_zero (idLeadCoeff_ne_zero hne)
  set i := leadIndex p q m l hl₁ hl₂
  rcases lt_trichotomy i₀ i with hlt | rfl | hgt
  · exfalso; apply hCi₀
    rw [congr_fun (hypergeomSol_idLeadCoeff_eq_choose hq hqp hm₀ hmq hl₁ hl₂) i₀]; simp [i, hlt]
  · exact hCi₀
  · exfalso
    have hsol := kzSolution_idLeadCoeff_omegaMatM hq hqp
      (hypergeomSol_isKZSolution hq hqp hm₀ hmq hl₁) hne
    have hdi_pre := ((isLeadingSystemSol_iff hq hqp hm₀ hmq hCi₀ hpre₀).mp hsol).1 i hgt
    rw [idLeadMon_hypergeomSol hq hqp hm₀ hmq hl₁ hl₂,
      hypergeomLeadMon_apply m hl₁ hl₂ i] at hdi_pre
    simp only [i, lt_irrefl, ↓reduceIte] at hdi_pre
    have hc_lt := (leadIndex_spec m hl₁ hl₂).2
    have hMi_lt := exponentM_lt (p := p) (q := q) m i
    have hval := congr_arg ZMod.val hdi_pre
    rw [ZMod.val_natCast_of_lt (hc_lt.trans hMi_lt), ZMod.val_natCast_of_lt hMi_lt] at hval
    exact ne_of_lt hc_lt hval

private theorem exists_frobenius_smul_hypergeomSol_same_idLead {p q n D : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    {K : Fin n → MvPolynomial (Fin n) (ZMod p)}
    (hK_kz : IsKZSolution p q m K) (hK_ne : K ≠ 0)
    (hK_hom : ∀ a : Fin n, (K a).IsHomogeneous D)
    {i : Fin n} (hCi : idLeadCoeff K i ≠ 0) (hCpre : ∀ j < i, idLeadCoeff K j = 0)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m)
    (hi_eq : leadIndex p q m l hl₁ hl₂ = i) :
    ∃ f : frobeniusSubring p n,
      (∀ a : Fin n, ((f • hypergeomSol p q m l) a).IsHomogeneous D) ∧
        idLeadMon (f • hypergeomSol p q m l) = idLeadMon K ∧
        idLeadCoeff (f • hypergeomSol p q m l) = idLeadCoeff K := by
  have hsol_ne : hypergeomSol p q m l ≠ 0 := hypergeomSol_ne_zero hq hqp hm₀ hmq hl₁ hl₂
  have hCl_i : idLeadCoeff (hypergeomSol p q m l) i ≠ 0 := by
    rw [← hi_eq]; exact idLeadCoeff_hypergeomSol_leadIndex_ne_zero' hq hqp hm₀ hmq hl₁ hl₂
  have hCl_pre : ∀ j < i, idLeadCoeff (hypergeomSol p q m l) j = 0 := fun j hji ↦ by
    have hj_lt : j < leadIndex p q m l hl₁ hl₂ := hi_eq ▸ hji
    rw [congr_fun (hypergeomSol_idLeadCoeff_eq_choose hq hqp hm₀ hmq hl₁ hl₂) j]; simp [hj_lt]
  have hsys_K := (isLeadingSystemSol_iff hq hqp hm₀ hmq hCi hCpre).mp
    (kzSolution_idLeadCoeff_omegaMatM hq hqp hK_kz hK_ne)
  have hsys_l := (isLeadingSystemSol_iff hq hqp hm₀ hmq hCl_i hCl_pre).mp
    (kzSolution_idLeadCoeff_omegaMatM hq hqp
      (hypergeomSol_isKZSolution hq hqp hm₀ hmq hl₁) hsol_ne)
  have hd_mod : ∀ j : Fin n, idLeadMon K j % p = hypergeomLeadMon p q m l j := fun j ↦ by
    rw [hypergeomLeadMon_apply m hl₁ hl₂ j, hi_eq]
    rcases lt_trichotomy j i with hlt | hji | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      have hval := congr_arg ZMod.val (hsys_K.1 j hlt)
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (exponentM_lt m j)] at hval
    · subst j; simp only [lt_irrefl, ↓reduceIte]
      have hi_spec := leadIndex_spec m hl₁ hl₂; rw [hi_eq] at hi_spec
      have hc_lt : (∑ k ∈ Finset.univ.filter (i ≤ ·), exponentM p q m k) - l * p < p :=
        hi_spec.2.trans (exponentM_lt m i)
      have hc_cast : (((∑ k ∈ Finset.univ.filter (i ≤ ·), exponentM p q m k) - l * p : ℕ) :
          ZMod p) = ∑ k ∈ Finset.univ.filter (i ≤ ·), (exponentM p q m k : ZMod p) := by
        have h1 := congr_arg (Nat.cast : ℕ → ZMod p) (Nat.sub_add_cancel hi_spec.1)
        rwa [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (ZMod p) p, mul_zero, add_zero,
          Nat.cast_sum] at h1
      have hval := congr_arg ZMod.val (hsys_K.2.1.trans hc_cast.symm)
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hc_lt] at hval
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hgt)),
        ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hgt)]
      have hval := congr_arg ZMod.val (hsys_K.2.2.2.1 j hgt)
      rwa [ZMod.val_natCast, ZMod.val_zero] at hval
  let qexp : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ idLeadMon K j / p
  let c : ZMod p := idLeadCoeff K i / idLeadCoeff (hypergeomSol p q m l) i
  have hc_ne : c ≠ 0 := div_ne_zero hCi hCl_i
  let g : MvPolynomial (Fin n) (ZMod p) := monomial (p • qexp) c
  have hg_ne : g ≠ 0 := MvPolynomial.monomial_eq_zero.not.mpr hc_ne
  let f : frobeniusSubring p n := ⟨g, monomial_mul_p_mem_frobeniusSubring' c qexp⟩
  have hsum_exp : p • qexp + idLeadMon (hypergeomSol p q m l) = idLeadMon K := by
    rw [idLeadMon_hypergeomSol hq hqp hm₀ hmq hl₁ hl₂]; ext j
    have hqj : qexp j = idLeadMon K j / p := rfl
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hqj, ← hd_mod j]
    exact Nat.div_add_mod (idLeadMon K j) p
  have hmon_f : idLeadMon (f • hypergeomSol p q m l) = idLeadMon K := by
    change idLeadMon (g • hypergeomSol p q m l) = idLeadMon K
    rw [idLeadMon_eq, sigmaLeadMon_smul (Equiv.refl (Fin n)) hg_ne hsol_ne,
      scalarSigmaLeadMon_monomial (Equiv.refl (Fin n)) (p • qexp) hc_ne, ← idLeadMon_eq, hsum_exp]
  have hcoeff_f : idLeadCoeff (f • hypergeomSol p q m l) = idLeadCoeff K := by
    change idLeadCoeff (g • hypergeomSol p q m l) = idLeadCoeff K
    rw [idLeadCoeff_eq, sigmaLeadCoeff_smul (Equiv.refl (Fin n)) hg_ne hsol_ne,
      scalarSigmaLeadCoeff_monomial (Equiv.refl (Fin n)) (p • qexp) hc_ne, ← idLeadCoeff_eq]
    ext a; rw [Pi.smul_apply, smul_eq_mul]
    rcases lt_trichotomy a i with hlt | rfl | hgt
    · rw [hCl_pre a hlt, hCpre a hlt, mul_zero]
    · exact div_mul_cancel₀ _ hCl_i
    · rw [hsys_l.2.2.2.2.2 a hgt, hsys_K.2.2.2.2.2 a hgt]; dsimp only [c]; field_simp [hCl_i]
  have hhom_f : ∀ a : Fin n, ((f • hypergeomSol p q m l) a).IsHomogeneous D := fun a ↦ by
    have hdeg_K : (idLeadMon K).degree = D := idLeadMon_degree_of_isHomogeneous hK_ne hK_hom
    have hdeg_l : (idLeadMon (hypergeomSol p q m l)).degree = hypergeomSolDeg p q m l :=
      idLeadMon_degree_of_isHomogeneous hsol_ne
        (hypergeomSol_isHomogeneous hq hqp hm₀ hmq hl₁ hl₂)
    have hdeg_add : (p • qexp).degree + hypergeomSolDeg p q m l = D := by
      rw [← hdeg_l, ← map_add, hsum_exp, hdeg_K]
    have hmul := (MvPolynomial.isHomogeneous_monomial (R := ZMod p) (d := p • qexp) c rfl).mul
      (hypergeomSol_isHomogeneous hq hqp hm₀ hmq hl₁ hl₂ a)
    rwa [hdeg_add] at hmul
  exact ⟨f, hhom_f, hmon_f, hcoeff_f⟩

private theorem hypergeomSol_mem_hypergeomModule {p q n : ℕ} [Fact p.Prime] {m : Fin n → ℕ}
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    hypergeomSol p q m l ∈ hypergeomModule p q m :=
  Submodule.subset_span ⟨⟨l - 1, by omega⟩, by dsimp; congr 1; omega⟩

/-- Repaired $L$-admissibility characterization: for $L = (M_1, \dots, M_n)$, the submodule
$\mathcal{M}_L$ of $L$-admissible polynomial KZ solutions coincides with the
$\mathbb{F}_p[z^p]$-module $\mathcal{M}$ of $\mathbb{F}_p$-hypergeometric solutions. -/
theorem lAdmissibleModule_exponentM_eq_hypergeomModule {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q) :
    lAdmissibleModule p q m (exponentM p q m) = hypergeomModule p q m := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hsub_right : hypergeomModule p q m ≤ lAdmissibleModule p q m (exponentM p q m) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    refine ⟨hypergeomSol_isKZSolution hq hqp hm₀ hmq (Nat.succ_pos l.1), fun j a ↦ ?_⟩
    rw [iterate_pderiv_eq_zero_iff]; intro d hd
    have hne : (fun k : Fin n ↦ (hypergeomSol p q m (l.1 + 1) k).coeff d) ≠ 0 := fun h0 ↦
      MvPolynomial.mem_support_iff.mp hd (congr_fun h0 a)
    exact (Nat.mod_le _ _).trans
      (((hypergeomSol_coeff_ne_zero_iff hq hqp hm₀ hmq (Nat.succ_pos l.1) l.2 d).mp hne).2 j)
  refine le_antisymm ?_ hsub_right
  have hhom_step : ∀ (D : ℕ) (d : Fin n →₀ ℕ) (K : Fin n → MvPolynomial (Fin n) (ZMod p)),
      IsKZSolution p q m K → IsLAdmissible p (exponentM p q m) K →
      (∀ a : Fin n, (K a).IsHomogeneous D) → idLeadMon K = d →
      K ∈ hypergeomModule p q m := by
    intro D d
    induction d using (sigmaLexLt_wellFounded (Equiv.refl (Fin n))).induction with
    | h d ih =>
      intro K hK_kz hK_adm hK_hom hd_eq
      by_cases hK0 : K = 0
      · rw [hK0]; exact Submodule.zero_mem _
      · obtain ⟨a₀, ha₀⟩ := (mem_vecSupport_iff K _).mp (idLeadMon_mem_vecSupport hK0)
        have hd_rem_le : ∀ j : Fin n, idLeadMon K j % p ≤ exponentM p q m j := fun j ↦
          (iterate_pderiv_eq_zero_iff j (exponentM p q m j) (K a₀)).mp
            (hK_adm j a₀) (idLeadMon K) (MvPolynomial.mem_support_iff.mpr ha₀)
        obtain ⟨i, ⟨hCi, hCpre⟩, _⟩ := exists_first_nonzero_of_ne_zero (idLeadCoeff_ne_zero hK0)
        have hsys := (isLeadingSystemSol_iff hq hqp hm₀ hmq hCi hCpre).mp
          (kzSolution_idLeadCoeff_omegaMatM hq hqp hK_kz hK0)
        set r_i := idLeadMon K i % p
        have hri_lt_p : r_i < p := Nat.mod_lt _ hp
        have hri_cast : (r_i : ZMod p) = (idLeadMon K i : ZMod p) := by
          have hcast := congr_arg (Nat.cast : ℕ → ZMod p) (Nat.div_add_mod (idLeadMon K i) p).symm
          rw [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (ZMod p) p, zero_mul, zero_add]
            at hcast
          exact hcast.symm
        have hri_lt_Mi : r_i < exponentM p q m i :=
          lt_of_le_of_ne (hd_rem_le i) fun heq ↦ hsys.2.2.1 (hri_cast.symm.trans (by rw [heq]))
        set T := ∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j
        have hT_mod : T % p = r_i := by
          have h2 : (r_i : ZMod p) = (T : ZMod p) := by rw [hri_cast, hsys.2.1, Nat.cast_sum]
          have hval := congr_arg ZMod.val h2
          rw [ZMod.val_natCast_of_lt hri_lt_p, ZMod.val_natCast] at hval; exact hval.symm
        let l : ℕ := T / p
        have hT_eq : l * p + r_i = T := by
          dsimp only [l]; rw [Nat.mul_comm, ← hT_mod]; exact Nat.div_add_mod T p
        have hMi_le_T : exponentM p q m i ≤ T :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)
        have hl₁ : 1 ≤ l := by
          rcases Nat.eq_zero_or_pos l with hl_zero | hl_pos
          · exfalso; rw [hl_zero, zero_mul, zero_add] at hT_eq
            exact lt_irrefl _ (hri_lt_Mi.trans_le (hMi_le_T.trans_eq hT_eq.symm))
          · exact hl_pos
        have hl₂ : l ≤ hypergeomRank p q m :=
          (Nat.le_div_iff_mul_le hp).mpr ((Nat.le_add_right (l * p) r_i).trans
            (hT_eq.le.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))))
        have hi_lead : leadIndex p q m l hl₁ hl₂ = i := by
          rw [leadIndex_eq_iff]
          refine ⟨(Nat.le_add_right (l * p) r_i).trans hT_eq.le, ?_⟩
          exact (by rw [← hT_eq, Nat.add_sub_cancel_left] : T - l * p = r_i).trans_lt hri_lt_Mi
        obtain ⟨f, hhom_f, hmon_f, hcoeff_f⟩ :=
          exists_frobenius_smul_hypergeomSol_same_idLead hq hqp hm₀ hmq hK_kz hK0 hK_hom
            hCi hCpre hl₁ hl₂ hi_lead
        have hf_mem_M := Submodule.smul_mem _ f (hypergeomSol_mem_hypergeomModule hl₁ hl₂)
        let K' := K - f • hypergeomSol p q m l
        have hK'_adm := Submodule.sub_mem (lAdmissibleModule p q m (exponentM p q m))
          ⟨hK_kz, hK_adm⟩ (hsub_right hf_mem_M)
        have hK'_hom : ∀ a : Fin n, (K' a).IsHomogeneous D := fun a ↦ (hK_hom a).sub (hhom_f a)
        have hK'_mem_M : K' ∈ hypergeomModule p q m := by
          by_cases hK'0 : K' = 0
          · rw [hK'0]; exact Submodule.zero_mem _
          · exact ih (idLeadMon K')
              (hd_eq ▸ sigmaLexLt_idLeadMon_sub_of_same_idLead hmon_f hcoeff_f hK'0)
              K' hK'_adm.1 hK'_adm.2 hK'_hom rfl
        rw [show K = K' + f • hypergeomSol p q m l by simp [K']]
        exact Submodule.add_mem _ hK'_mem_M hf_mem_M
  rintro I ⟨hI_kz, hI_adm⟩
  rw [sum_homogeneousComponent_vec I]
  refine Submodule.sum_mem _ fun D _ ↦ ?_
  have hD_adm : IsLAdmissible p (exponentM p q m)
      (fun a ↦ (MvPolynomial.homogeneousComponent D) (I a)) := fun j a ↦ by
    rw [iterate_pderiv_eq_zero_iff]; intro d hd
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hd
    split_ifs at hd with hdeg
    · exact (iterate_pderiv_eq_zero_iff j (exponentM p q m j) (I a)).mp (hI_adm j a) d
        (MvPolynomial.mem_support_iff.mpr hd)
    · exact absurd rfl hd
  exact hhom_step D _ _ (isKZSolution_homogeneousComponent hI_kz D) hD_adm
    (fun a ↦ MvPolynomial.homogeneousComponent_isHomogeneous D (I a)) rfl

/-! ### Section 8.3: Ample Reduction Completeness -/

/-- Under ample reduction ($r = n - 1$), every polynomial solution $I(z)$ of the KZ system belongs
to the $\mathbb{F}_p[z^p]$-module $\mathcal{M}$ of $\mathbb{F}_p$-hypergeometric solutions. -/
theorem kzSolution_mem_hypergeomModule_of_ampleReduction {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    (hamp : HasAmpleReduction p q m)
    {I : Fin n → MvPolynomial (Fin n) (ZMod p)} (hI : IsKZSolution p q m I) :
    I ∈ hypergeomModule p q m := by
  have hhom_step : ∀ (D : ℕ) (d : Fin n →₀ ℕ) (K : Fin n → MvPolynomial (Fin n) (ZMod p)),
      IsKZSolution p q m K → (∀ a : Fin n, (K a).IsHomogeneous D) → idLeadMon K = d →
      K ∈ hypergeomModule p q m := by
    intro D d
    induction d using (sigmaLexLt_wellFounded (Equiv.refl (Fin n))).induction with
    | h d ih =>
      intro K hK_kz hK_hom hd_eq
      by_cases hK0 : K = 0
      · rw [hK0]; exact Submodule.zero_mem _
      · obtain ⟨i, ⟨hCi, hCpre⟩, _⟩ := exists_first_nonzero_of_ne_zero (idLeadCoeff_ne_zero hK0)
        have hsys := (isLeadingSystemSol_iff hq hqp hm₀ hmq hCi hCpre).mp
          (kzSolution_idLeadCoeff_omegaMatM hq hqp hK_kz hK0)
        have hi_lt : i.1 + 1 < n := by
          by_contra hge
          have hempty : Finset.univ.filter (i < ·) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; rw [Fin.lt_def]; omega
          have hS_ne := hsys.2.2.2.2.1; simp [hempty] at hS_ne
        let l : ℕ := n - 1 - i.1
        have hl₁ : 1 ≤ l := by dsimp only [l]; omega
        have hl_n : l ≤ n - 1 := by dsimp only [l]; omega
        have hl₂ : l ≤ hypergeomRank p q m := hamp.symm ▸ hl_n
        have hi_lead : leadIndex p q m l hl₁ hl₂ = i := by
          have hval := leadIndex_of_ampleReduction hamp hl₁ hl_n
          ext; dsimp only [l] at hval ⊢; omega
        obtain ⟨f, hhom_f, hmon_f, hcoeff_f⟩ :=
          exists_frobenius_smul_hypergeomSol_same_idLead hq hqp hm₀ hmq hK_kz hK0 hK_hom
            hCi hCpre hl₁ hl₂ hi_lead
        have hf_mem_M := Submodule.smul_mem _ f (hypergeomSol_mem_hypergeomModule hl₁ hl₂)
        let K' := K - f • hypergeomSol p q m l
        have hK'_kz : IsKZSolution p q m K' := isKZSolution_sub hK_kz
          (isKZSolution_smul_frobenius f (hypergeomSol_isKZSolution hq hqp hm₀ hmq hl₁))
        have hK'_hom : ∀ a : Fin n, (K' a).IsHomogeneous D := fun a ↦ (hK_hom a).sub (hhom_f a)
        have hK'_mem_M : K' ∈ hypergeomModule p q m := by
          by_cases hK'0 : K' = 0
          · rw [hK'0]; exact Submodule.zero_mem _
          · exact ih (idLeadMon K')
              (hd_eq ▸ sigmaLexLt_idLeadMon_sub_of_same_idLead hmon_f hcoeff_f hK'0)
              K' hK'_kz hK'_hom rfl
        rw [show K = K' + f • hypergeomSol p q m l by simp [K']]
        exact Submodule.add_mem _ hK'_mem_M hf_mem_M
  rw [sum_homogeneousComponent_vec I]
  refine Submodule.sum_mem _ fun D _ ↦
    hhom_step D _ _ (isKZSolution_homogeneousComponent hI D)
      (fun a ↦ MvPolynomial.homogeneousComponent_isHomogeneous D (I a)) rfl

/-- Under ample reduction ($r = n - 1$), the $\mathbb{F}_p[z^p]$-module of all polynomial KZ
solutions coincides with `hypergeomModule p q m`. -/
theorem kzSolutionModule_eq_hypergeomModule_of_ampleReduction {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    (hamp : HasAmpleReduction p q m) :
    kzSolutionModule p q m = hypergeomModule p q m := by
  refine le_antisymm
    (fun _ hI ↦ kzSolution_mem_hypergeomModule_of_ampleReduction hq hqp hm₀ hmq hamp hI) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, rfl⟩
  exact hypergeomSol_isKZSolution hq hqp hm₀ hmq (Nat.succ_pos l.1)

end Papers.arxiv_2010_11275
end
