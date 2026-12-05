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
public import Papers.arxiv_2010_11275.DeterminantDiffEq
public import Papers.arxiv_2010_11275.FpGammaBeta
public import Papers.arxiv_2010_11275.HypergeomLeadingTerm
public import Papers.arxiv_2010_11275.HypergeomSolutions
public import Papers.arxiv_2010_11275.LeadingTerm
public import Papers.arxiv_2010_11275.Sl2Representation

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\mathbb{F}_p$-Hypergeometric Determinant Formula and Trivial-Bundle Isomorphism

This module formalizes Sections 7.2 (main determinant theorem), 7.3, 7.4 (unconditional linear
factor divisibility), and 7.5 of Alexander Varchenko, *Determinant of
$\mathbb{F}_p$-hypergeometric solutions under ample reduction*
(`main.tex`, `arXiv:2010.11275v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2010_11275.det_hypergeomCoordMatrix_ne_zero`,
  `Papers.arxiv_2010_11275.det_hypergeomCoordMatrix_isHomogeneous`,
  `Papers.arxiv_2010_11275.scalarSigmaLeadMon_id_det_hypergeomCoordMatrix`,
  `Papers.arxiv_2010_11275.scalarSigmaLeadCoeff_id_det_hypergeomCoordMatrix`,
  `Papers.arxiv_2010_11275.lem_nonz_paper_sign_counterexample`: nonvanishing, homogeneity
  degree (Eq. (7.6)), $\mathrm{id}$-leading monomial (Eq. (7.7)), repaired
  $\mathrm{id}$-leading coefficient (Eq. (7.8)) of $\det c(z)$ (Lemma 7.3), and a
  counterexample to the paper's sign in Eq. (7.8) at $n = 2, p = 7, q = 3, m = (2, 2)$.
- `Papers.arxiv_2010_11275.sub_pow_dvd_det_hypergeomCoordMatrix`: unconditional divisibility of
  $\det c(z)$ by $(z_i - z_j)^{M_i + M_j - p}$ for all $i \ne j$ and by their product over
  $1 \le i < j \le n$ (Lemma 7.6).
- `Papers.arxiv_2010_11275.det_hypergeomCoordMatrix_repaired`,
  `Papers.arxiv_2010_11275.det_hypergeomCoordMatrix_factorial`,
  `Papers.arxiv_2010_11275.thm_det_paper_sign_counterexample`: the main $\mathbb{F}_p$
  determinant theorem (Theorem 7.2) in repaired $\Gamma_{\mathbb{F}_p}$ form (Eq. (7.4)
  with $(-1)^{n - 1}$) and exact factorial form (Eq. (7.4) combined with Eq. (7.5)), plus
  a counterexample to omitting $(-1)^{n - 1}$ in Eq. (7.4) at $n = 2, p = 7, q = 3,
  m = (2, 2)$.
- `Papers.arxiv_2010_11275.det_eval_hypergeomCoordMatrix_ne_zero`,
  `Papers.arxiv_2010_11275.existsUnique_sing_eval_comb`,
  `Papers.arxiv_2010_11275.singFiberLinearEquiv`,
  `Papers.arxiv_2010_11275.singTrivialBundleEquiv`,
  `Papers.arxiv_2010_11275.nonempty_distinctCoords`,
  `Papers.arxiv_2010_11275.ample_three_point_nonvacuity`: unique expansion of every singular
  vector $w \in \mathrm{Sing}\,V[-2]$ in the evaluated $\mathbb{F}_p$-hypergeometric solutions at
  any point $x \in (\mathbb{F}_p^n)^o$ (Corollary 7.7), fiberwise $\mathbb{F}_p$-linear
  isomorphism, trivial-bundle isomorphism over $(\mathbb{F}_p^n)^o$ (Section 7.5), and
  non-vacuity witnesses.

## Source correspondence & errata

- Section 7.2 (Theorem 7.2, Eq. (7.4), Eq. (7.5)):
  `det_hypergeomCoordMatrix_repaired`, `det_hypergeomCoordMatrix_factorial`,
  `thm_det_paper_sign_counterexample`. Because the $\Gamma_{\mathbb{F}_p}$-quotient equals
  $+\prod M_k! / (\sum M_k - (n - 1)p)!$ (`fpGamma_prod_div_eq_factorial`), the factorial formula
  holds verbatim with $(-1)^{n - 1}$ while the $\Gamma_{\mathbb{F}_p}$ formula acquires
  $(-1)^{n - 1}$.
- Section 7.3 (Lemma 7.3, Eq. (7.6), Eq. (7.7), Eq. (7.8)):
  `det_hypergeomCoordMatrix_ne_zero`, `det_hypergeomCoordMatrix_isHomogeneous`,
  `scalarSigmaLeadMon_id_det_hypergeomCoordMatrix`,
  `scalarSigmaLeadCoeff_id_det_hypergeomCoordMatrix`, `lem_nonz_paper_sign_counterexample`.
  Propagating the repaired sign from `hypergeomSol_idLeadCoeff_repaired` across the $n - 1$ rows
  multiplies Eq. (7.8) by $(-1)^{n - 1}$, replacing $n(n - 1)/2$ by
  $(n - 1)(n - 2)/2 = n(n - 1)/2 - (n - 1)$.
- Section 7.4 (Lemma 7.6): `sub_pow_dvd_det_hypergeomCoordMatrix`.
- Section 7.5 (Corollary 7.7): `det_eval_hypergeomCoordMatrix_ne_zero`,
  `existsUnique_sing_eval_comb`, `singFiberLinearEquiv`, `singTrivialBundleEquiv`,
  `nonempty_distinctCoords`, `ample_three_point_nonvacuity`.
-/

public section

namespace Papers.arxiv_2010_11275

open MvPolynomial Finset Matrix

/-! ### Private Combinatorial, Matrix, and Leading-Term Helpers -/

private theorem odd_prime_of_ample_bounds {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) : Odd p := by
  have hk0 := hm₀ ⟨0, by omega⟩
  have hkq := hmq ⟨0, by omega⟩
  exact (Fact.out : p.Prime).odd_of_ne_two (by omega)

private theorem choose_two_step (k : ℕ) :
    k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
  induction k with
  | zero => simp
  | succ m _ =>
    have hmul : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [Nat.add_sub_cancel, hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    omega

private theorem choose_two_pred_add (n : ℕ) (hn : 1 ≤ n) :
    (n - 1) * (n - 2) / 2 + (n - 1) = n * (n - 1) / 2 := by
  have h := choose_two_step (n - 1)
  rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at h
  omega

private theorem sum_fin_succ_eq_choose_two (k : ℕ) :
    (∑ l : Fin k, (l.1 + 1)) = (k + 1) * k / 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    have h := choose_two_step (m + 1)
    rw [Nat.add_sub_cancel] at h
    omega

private theorem sum_fin_rev_val (n : ℕ) :
    (∑ i : Fin n, (n - 1 - i.1)) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    have htail : (∑ i : Fin m, (m - (i.1 + 1))) = ∑ i : Fin m, (m - 1 - i.1) :=
      Finset.sum_congr rfl fun i _ ↦ by omega
    rw [htail, ih, choose_two_step m]

private theorem card_filter_gt_fin {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (i < ·)).card = n - 1 - i.1 := by
  simpa using Finset.card_bij
    (fun (j : Fin n) (hj : j ∈ Finset.univ.filter (i < ·)) ↦
      (⟨j.1 - (i.1 + 1), by have hij : i < j := (Finset.mem_filter.mp hj).2; omega⟩ :
        Fin (n - 1 - i.1)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have h1 : i < j₁ := (Finset.mem_filter.mp hj₁).2
      have h2 : i < j₂ := (Finset.mem_filter.mp hj₂).2
      have hv := congr_arg Fin.val h; dsimp only at hv; ext; omega)
    (fun r _ ↦ ⟨⟨i.1 + 1 + r.1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Fin.lt_def]; change i.1 < i.1 + 1 + r.1; omega⟩,
      by ext; dsimp only; omega⟩)

private theorem sum_upper_pairs_add {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℕ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (f i + f j)) =
      (n - 1) * ∑ i : Fin n, f i := by
  set A := ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (f i + f j)
  set S := ∑ i : Fin n, f i
  have h1 : A = ∑ i : Fin n, ∑ j : Fin n, if i < j then f i + f j else 0 :=
    Finset.sum_congr rfl fun i _ ↦
      Finset.sum_filter (fun j : Fin n ↦ i < j) (fun j ↦ f i + f j)
  have h2 : A = ∑ i : Fin n, ∑ j : Fin n, if j < i then f i + f j else 0 := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      split_ifs <;> omega
  have htot : 2 * A + 2 * S = 2 * n * S := by
    have hA2 : 2 * A = ∑ i : Fin n, ∑ j : Fin n,
        ((if i < j then f i + f j else 0) + (if j < i then f i + f j else 0)) := by
      calc
        2 * A = A + A := two_mul A
        _ = (∑ i : Fin n, ∑ j : Fin n, if i < j then f i + f j else 0) +
              (∑ i : Fin n, ∑ j : Fin n, if j < i then f i + f j else 0) :=
            congrArg₂ (· + ·) h1 h2
        _ = ∑ i : Fin n, ((∑ j : Fin n, if i < j then f i + f j else 0) +
              (∑ j : Fin n, if j < i then f i + f j else 0)) := (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin n, ∑ j : Fin n,
              ((if i < j then f i + f j else 0) + (if j < i then f i + f j else 0)) :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
    have hdiag : 2 * S = ∑ i : Fin n, ∑ j : Fin n, if i = j then f i + f j else 0 := by
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← two_mul, ← Finset.mul_sum]
      rfl
    have hall : (∑ i : Fin n, ∑ j : Fin n, (f i + f j)) = 2 * n * S := by
      have hfi : (∑ i : Fin n, ∑ _j : Fin n, f i) = n * S := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          ← Finset.mul_sum]
        rfl
      have hfj : (∑ _i : Fin n, ∑ j : Fin n, f j) = n * S := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      calc
        (∑ i : Fin n, ∑ j : Fin n, (f i + f j))
          = ∑ i : Fin n, ((∑ _j : Fin n, f i) + ∑ j : Fin n, f j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib
        _ = (∑ i : Fin n, ∑ _j : Fin n, f i) + ∑ _i : Fin n, ∑ j : Fin n, f j :=
            Finset.sum_add_distrib
        _ = n * S + n * S := by rw [hfi, hfj]
        _ = 2 * n * S := by ring
    rw [hA2, hdiag, ← Finset.sum_add_distrib, ← hall]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
    · simp
    · simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]
  have hn_mul : 2 * n * S = 2 * ((n - 1) * S) + 2 * S := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    ring
  omega

private theorem det_of_upperAntiTriangular {k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin k) (Fin k) R)
    (htri : ∀ l j : Fin k, j.1 + l.1 < k - 1 → M l j = 0) :
    M.det = (-1 : R) ^ (k * (k - 1) / 2) * ∏ l : Fin k, M l (Fin.rev l) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (Fin.last m)]
    · rw [Fin.val_last, Fin.succAbove_last]
      have hsub : (M.submatrix Fin.castSucc Fin.succ).det =
          (-1 : R) ^ (m * (m - 1) / 2) *
            ∏ l : Fin m, M l.castSucc (Fin.rev l).succ :=
        ih _ fun l j hlj ↦ htri l.castSucc j.succ (by
          simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      have hrev_succ : ∀ l : Fin m, (Fin.rev l).succ = Fin.rev l.castSucc := fun l ↦ by
        ext; simp only [Fin.val_succ, Fin.val_rev, Fin.val_castSucc]; omega
      have hrev_last : Fin.rev (Fin.last m) = 0 := by ext; simp
      rw [hsub, Fin.prod_univ_castSucc, hrev_last]
      simp_rw [hrev_succ]
      have hexp : (-1 : R) ^ m * (-1 : R) ^ (m * (m - 1) / 2) =
          (-1 : R) ^ ((m + 1) * m / 2) := by
        rw [← pow_add, choose_two_step m]
      rw [Nat.add_sub_cancel, ← hexp]
      ring
    · intro i _ hi
      have hlt : (0 : Fin (m + 1)).1 + i.1 < (m + 1) - 1 := by
        have := Fin.val_lt_last hi; simp only [Fin.val_zero, zero_add]; omega
      rw [htri i 0 hlt, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem sigmaLexLt_add_le_add' {n : ℕ} (σ : Equiv.Perm (Fin n))
    {d₁ d₂ e₁ e₂ : Fin n →₀ ℕ}
    (hd : sigmaLexLt σ d₁ d₂ ∨ d₁ = d₂) (he : sigmaLexLt σ e₁ e₂ ∨ e₁ = e₂) :
    sigmaLexLt σ (d₁ + e₁) (d₂ + e₂) ∨ (d₁ = d₂ ∧ e₁ = e₂) :=
  hd.elim (fun hd ↦ Or.inl (sigmaLexLt_add_of_lt_of_le σ hd he)) fun hd ↦
    he.elim (fun he ↦ Or.inl (hd ▸ (sigmaLexLt_add_left_iff σ d₂ e₁ e₂).mpr he))
      (fun he ↦ Or.inr ⟨hd, he⟩)

private theorem coeff_mul_of_bound {n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin n)) {f g : MvPolynomial (Fin n) R} {mf mg : Fin n →₀ ℕ}
    (hf : ∀ d, sigmaLexLt σ mf d → f.coeff d = 0)
    (hg : ∀ d, sigmaLexLt σ mg d → g.coeff d = 0) :
    (∀ e, sigmaLexLt σ (mf + mg) e → (f * g).coeff e = 0) ∧
      (f * g).coeff (mf + mg) = f.coeff mf * g.coeff mg := by
  refine ⟨fun e he ↦ ?_, ?_⟩
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : sigmaLexLt σ mf x.1
    · rw [hf x.1 h1, zero_mul]
    · by_cases h2 : sigmaLexLt σ mg x.2
      · rw [hg x.2 h2, mul_zero]
      · exfalso
        rcases sigmaLexLt_add_le_add' σ
            ((sigmaLexLt_trichotomous σ x.1 mf).imp_right fun h ↦ h.resolve_right h1)
            ((sigmaLexLt_trichotomous σ x.2 mg).imp_right fun h ↦ h.resolve_right h2) with
          hlt | ⟨h1e, h2e⟩
        · exact sigmaLexLt_asymm σ he (hx ▸ hlt)
        · rw [← h1e, ← h2e, hx] at he; exact sigmaLexLt_irrefl σ e he
  · have hmem : (mf, mg) ∈ Finset.antidiagonal (mf + mg) := Finset.mem_antidiagonal.mpr rfl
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
        rcases sigmaLexLt_add_le_add' σ
            ((sigmaLexLt_trichotomous σ x.1 mf).imp_right fun h ↦ h.resolve_right h1)
            ((sigmaLexLt_trichotomous σ x.2 mg).imp_right fun h ↦ h.resolve_right h2) with
          hlt | ⟨h1e, h2e⟩
        · exact sigmaLexLt_irrefl σ _ (hadd ▸ hlt)
        · exact hne (Prod.ext h1e h2e)

private theorem coeff_finset_prod_of_bound {ι : Type*} (s : Finset ι)
    {n : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n))
    (f : ι → MvPolynomial (Fin n) R) (d : ι → (Fin n →₀ ℕ))
    (hb : ∀ i ∈ s, ∀ u, sigmaLexLt σ (d i) u → (f i).coeff u = 0) :
    (∀ u, sigmaLexLt σ (∑ i ∈ s, d i) u → (∏ i ∈ s, f i).coeff u = 0) ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty, MvPolynomial.coeff_one]
    exact ⟨fun u hu ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd hu
      (by subst h0; exact sigmaLexLt_irrefl σ 0), rfl⟩
  | @insert a t hat ih =>
    obtain ⟨ih_z, ih_top⟩ := ih fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    obtain ⟨hm_z, hm_top⟩ := coeff_mul_of_bound σ (hb a (Finset.mem_insert_self a t)) ih_z
    rw [Finset.sum_insert hat, Finset.prod_insert hat, Finset.prod_insert hat]
    exact ⟨hm_z, hm_top.trans (congr_arg _ ih_top)⟩

private theorem det_lead_of_row_bound {k n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) R))
    (d : Fin k → (Fin n →₀ ℕ))
    (hb : ∀ l j : Fin k, ∀ u, sigmaLexLt σ (d l) u → (M l j).coeff u = 0)
    (hdet_ne : (Matrix.of fun l j : Fin k ↦ (M l j).coeff (d l)).det ≠ 0) :
    M.det ≠ 0 ∧
      scalarSigmaLeadMon σ M.det = ∑ l : Fin k, d l ∧
      scalarSigmaLeadCoeff σ M.det =
        (Matrix.of fun l j : Fin k ↦ (M l j).coeff (d l)).det := by
  set D : Fin n →₀ ℕ := ∑ l : Fin k, d l
  set Cmat : Matrix (Fin k) (Fin k) R := Matrix.of fun l j ↦ (M l j).coeff (d l)
  have hperm_data : ∀ π : Equiv.Perm (Fin k),
      (∀ u, sigmaLexLt σ D u → (∏ j : Fin k, M (π j) j).coeff u = 0) ∧
        (∏ j : Fin k, M (π j) j).coeff D = ∏ j : Fin k, Cmat (π j) j := fun π ↦ by
    have hsum : (∑ j : Fin k, d (π j)) = D := Equiv.sum_comp π d
    obtain ⟨hz, htop⟩ := coeff_finset_prod_of_bound Finset.univ σ
      (fun j ↦ M (π j) j) (fun j ↦ d (π j)) (fun j _ ↦ hb (π j) j)
    rw [hsum] at hz htop
    exact ⟨hz, htop⟩
  have hcoeff_zsmul : ∀ (s : ℤˣ) (g : MvPolynomial (Fin n) R) (u : Fin n →₀ ℕ),
      (s • g).coeff u = s • (g.coeff u) := fun s g u ↦ by
    rw [Units.smul_def, Units.smul_def]
    exact AddMonoidHom.map_zsmul (MvPolynomial.lcoeff R u).toAddMonoidHom (g := g) (s : ℤ)
  have htop_eq : M.det.coeff D = Cmat.det := by
    rw [Matrix.det_apply, MvPolynomial.coeff_sum, Matrix.det_apply]
    exact Finset.sum_congr rfl fun π _ ↦ by
      rw [hcoeff_zsmul, (hperm_data π).2]
  have hzero_above : ∀ u, sigmaLexLt σ D u → M.det.coeff u = 0 := fun u hu ↦ by
    rw [Matrix.det_apply, MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun π _ ↦ by
      rw [hcoeff_zsmul, (hperm_data π).1 u hu, smul_zero]
  have hM_ne : M.det ≠ 0 := fun h0 ↦ hdet_ne (by simpa [h0] using htop_eq.symm)
  have hmon : scalarSigmaLeadMon σ M.det = D :=
    scalarSigmaLeadMon_eq_of_max σ (htop_eq ▸ hdet_ne) hzero_above
  exact ⟨hM_ne, hmon, by rw [scalarSigmaLeadCoeff_eq, hmon, htop_eq]⟩

private theorem isHomogeneous_finset_sum' {ι : Type*} (s : Finset ι)
    {R σ : Type*} [CommSemiring R] {d : ℕ} {f : ι → MvPolynomial σ R}
    (hf : ∀ i ∈ s, (f i).IsHomogeneous d) :
    (∑ i ∈ s, f i).IsHomogeneous d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.isHomogeneous_zero]
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isHomogeneous_finset_prod {ι : Type*} (s : Finset ι)
    {R σ : Type*} [CommSemiring R] {d : ι → ℕ} {f : ι → MvPolynomial σ R}
    (hf : ∀ i ∈ s, (f i).IsHomogeneous (d i)) :
    (∏ i ∈ s, f i).IsHomogeneous (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_one σ R
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Section 7.3: Nonvanishing, Degree, and Leading Term of $\det c(z)$ -/

private theorem leadIndex_ample_eq {p q n : ℕ} [Fact p.Prime] (hn : 2 ≤ n)
    {m : Fin n → ℕ} (hamp : HasAmpleReduction p q m) (l : Fin (n - 1)) :
    leadIndex p q m (l.1 + 1) (Nat.succ_pos l.1)
      (by have hr : hypergeomRank p q m = n - 1 := hamp; omega) =
      ⟨n - 2 - l.1, by omega⟩ := by
  have h1 := leadIndex_of_ampleReduction hamp (l := l.1 + 1) (Nat.succ_pos l.1) (by omega)
  ext; dsimp only; omega

private theorem hypergeomCoordMatrix_row_bound {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m)
    (l j : Fin (n - 1)) (u : Fin n →₀ ℕ)
    (hu : sigmaLexLt (Equiv.refl (Fin n)) (hypergeomLeadMon p q m (l.1 + 1)) u) :
    (hypergeomCoordMatrix p q m l j).coeff u = 0 := by
  have hl₂ : l.1 + 1 ≤ hypergeomRank p q m := by
    have hr : hypergeomRank p q m = n - 1 := hamp; omega
  have hmon := idLeadMon_hypergeomSol hq hqp hm₀ hmq (Nat.succ_pos l.1) hl₂
  rw [idLeadMon_eq] at hmon
  rw [← hmon] at hu
  rw [hypergeomCoordMatrix_apply, MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [MvPolynomial.coeff_C_mul, coeff_eq_zero_of_sigmaLexLt (Equiv.refl (Fin n)) hu k, mul_zero]

private theorem hypergeomCoordMatrix_leadCoeff_entry {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m) :
    (∀ l j : Fin (n - 1), j.1 + l.1 < (n - 1) - 1 →
      (hypergeomCoordMatrix p q m l j).coeff (hypergeomLeadMon p q m (l.1 + 1)) = 0) ∧
    (∀ r : Fin (n - 1),
      let r_n : Fin n := ⟨r.1, by omega⟩
      let B := (∑ k ∈ Finset.univ.filter (r_n < ·), exponentM p q m k) - (n - 2 - r.1) * p
      let c := (∑ k ∈ Finset.univ.filter (r_n ≤ ·), exponentM p q m k) - (n - 1 - r.1) * p
      (hypergeomCoordMatrix p q m (Fin.rev r) r).coeff
          (hypergeomLeadMon p q m ((Fin.rev r).1 + 1)) =
        (-1 : ZMod p) ^ (∑ k ∈ Finset.univ.filter (· ≤ r_n), exponentM p q m k) *
          (fpGamma p ((exponentM p q m r_n + 1 : ℕ) : ℤ) * fpGamma p ((B + 1 : ℕ) : ℤ) /
            fpGamma p ((c + 1 : ℕ) : ℤ))) := by
  have hcoeff_eq : ∀ l j : Fin (n - 1),
      (hypergeomCoordMatrix p q m l j).coeff (hypergeomLeadMon p q m (l.1 + 1)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j.1),
          (exponentM p q m k : ZMod p) * idLeadCoeff (hypergeomSol p q m (l.1 + 1)) k := by
    intro l j
    have hl₂ : l.1 + 1 ≤ hypergeomRank p q m := by
      have hr : hypergeomRank p q m = n - 1 := hamp; omega
    have hmon := idLeadMon_hypergeomSol hq hqp hm₀ hmq (Nat.succ_pos l.1) hl₂
    rw [hypergeomCoordMatrix_apply, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MvPolynomial.coeff_C_mul, ← hmon, idLeadCoeff_eq, sigmaLeadCoeff_apply, idLeadMon_eq]
  refine ⟨fun l j hlj ↦ ?_, fun r ↦ ?_⟩
  · rw [hcoeff_eq l j]
    have hl₂ : l.1 + 1 ≤ hypergeomRank p q m := by
      have hr : hypergeomRank p q m = n - 1 := hamp; omega
    have hi := leadIndex_ample_eq hn hamp l
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k.1 ≤ j.1 := (Finset.mem_filter.mp hk).2
    have hki : k < leadIndex p q m (l.1 + 1) (Nat.succ_pos l.1) hl₂ := by
      rw [hi, Fin.lt_def]; change k.1 < n - 2 - l.1; omega
    rw [congr_fun (hypergeomSol_idLeadCoeff_repaired hq hqp hm₀ hmq (Nat.succ_pos l.1) hl₂) k]
    simp [hki]
  · intro r_n B c
    let l := Fin.rev r
    have hl_val : l.1 = n - 2 - r.1 := by dsimp only [l]; rw [Fin.val_rev]; omega
    have hl1 : l.1 + 1 = n - 1 - r.1 := by omega
    have hl1_sub : l.1 + 1 - 1 = n - 2 - r.1 := by omega
    have hl₂ : l.1 + 1 ≤ hypergeomRank p q m := by
      have hr : hypergeomRank p q m = n - 1 := hamp; omega
    have hi : leadIndex p q m (l.1 + 1) (Nat.succ_pos l.1) hl₂ = r_n := by
      rw [leadIndex_ample_eq hn hamp l]; ext; dsimp only [r_n]; omega
    rw [hcoeff_eq l r]
    have hmem_rn : r_n ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ r.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem_rn]
    have hrest : ∑ k ∈ (Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ r.1)).erase r_n,
        (exponentM p q m k : ZMod p) * idLeadCoeff (hypergeomSol p q m (l.1 + 1)) k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : k ≠ r_n := Finset.ne_of_mem_erase hk
      have hle : k.1 ≤ r.1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2
      have hlt : k < leadIndex p q m (l.1 + 1) (Nat.succ_pos l.1) hl₂ := by
        rw [hi, Fin.lt_def]
        exact lt_of_le_of_ne hle fun hv ↦ hne (Fin.ext hv)
      rw [congr_fun (hypergeomSol_idLeadCoeff_repaired hq hqp hm₀ hmq (Nat.succ_pos l.1) hl₂) k]
      simp [hlt]
    rw [hrest, add_zero,
      congr_fun (hypergeomSol_idLeadCoeff_repaired hq hqp hm₀ hmq (Nat.succ_pos l.1) hl₂) r_n]
    rw [hi, hl1_sub, show (l.1).succ = l.1 + 1 from rfl, hl1]
    simp only [lt_irrefl, ↓reduceIte]
    have hMr_ne : (exponentM p q m r_n : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (exponentM_pos hq hqp (hm₀ r_n) (hmq r_n))
        (exponentM_lt m r_n)
    rw [pow_add, pow_one]
    field_simp [hMr_ne]
    ring

private theorem factorial_zmod_ne_zero' {p t : ℕ} [Fact p.Prime] (ht : t < p) :
    (t.factorial : ZMod p) ≠ 0 := by
  induction t with
  | zero => simp
  | succ s ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero
      ((ZMod.natCast_eq_zero_iff _ p).not.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos s) ht))
      (ih (Nat.lt_of_succ_lt ht))

private theorem det_leadCoeffMatrix_eq {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m) :
    let Cmat : Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod p) :=
      Matrix.of fun l j ↦
        (hypergeomCoordMatrix p q m l j).coeff (hypergeomLeadMon p q m (l.1 + 1))
    Cmat.det =
      (-1 : ZMod p) ^
          ((n - 1) * (n - 2) / 2 + ∑ j : Fin n, (n - 1 - j.1) * exponentM p q m j) *
        ((∏ k : Fin n, fpGamma p ((exponentM p q m k + 1 : ℕ) : ℤ)) /
          fpGamma p (((∑ k : Fin n, exponentM p q m k) - (n - 1) * p + 1 : ℕ) : ℤ)) ∧
      Cmat.det ≠ 0 := by
  intro Cmat
  have hp_odd : Odd p := odd_prime_of_ample_bounds hn hqp hm₀ hmq
  obtain ⟨htri, hanti⟩ := hypergeomCoordMatrix_leadCoeff_entry hn hq hqp hm₀ hmq hamp
  have hdet_tri : Cmat.det =
      (-1 : ZMod p) ^ ((n - 1) * ((n - 1) - 1) / 2) *
        ∏ r : Fin (n - 1), Cmat (Fin.rev r) r := by
    rw [det_of_upperAntiTriangular Cmat (fun l j hlj ↦ htri l j hlj),
      ← Equiv.prod_comp Fin.revPerm (fun l : Fin (n - 1) ↦ Cmat l (Fin.rev l))]
    refine congr_arg _ (Finset.prod_congr rfl fun r _ ↦ ?_)
    rw [Fin.revPerm_apply, Fin.rev_rev]
  rw [show (n - 1) - 1 = n - 2 by omega] at hdet_tri
  let T : Fin n → ℕ := fun k ↦
    (∑ j ∈ Finset.univ.filter (k ≤ ·), exponentM p q m j) - (n - 1 - k.1) * p
  have hT_lt : ∀ k : Fin n, T k < p := fun k ↦ by
    by_cases hlast : k.1 < n - 1
    · let l : Fin (n - 1) := ⟨n - 2 - k.1, by omega⟩
      have hl₁ : 1 ≤ l.1 + 1 := Nat.le_add_left 1 l.1
      have hl₂ : l.1 + 1 ≤ hypergeomRank p q m := by
        have hr : hypergeomRank p q m = n - 1 := hamp; omega
      have hi : leadIndex p q m (l.1 + 1) hl₁ hl₂ = k := by
        rw [leadIndex_ample_eq hn hamp l]; ext; dsimp only [l]; omega
      have hspec := (leadIndex_spec m hl₁ hl₂).2
      rw [hi, show l.1 + 1 = n - 1 - k.1 by dsimp only [l]; omega] at hspec
      exact lt_trans hspec (exponentM_lt m k)
    · have hsingle : Finset.univ.filter (k ≤ ·) = {k} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.le_def]; omega
      dsimp only [T]
      rw [hsingle, Finset.sum_singleton, show n - 1 - k.1 = 0 by omega, zero_mul, Nat.sub_zero]
      exact exponentM_lt m k
  have hGammaT_ne : ∀ k : Fin n, fpGamma p ((T k + 1 : ℕ) : ℤ) ≠ 0 := fun k ↦ by
    rw [fpGamma_nat_succ hp_odd (hT_lt k)]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (factorial_zmod_ne_zero' (hT_lt k))
  have hprod_anti : (∏ r : Fin (n - 1), Cmat (Fin.rev r) r) =
      (-1 : ZMod p) ^ (∑ j : Fin n, (n - 1 - j.1) * exponentM p q m j) *
        ((∏ k : Fin n, fpGamma p ((exponentM p q m k + 1 : ℕ) : ℤ)) /
          fpGamma p (((∑ k : Fin n, exponentM p q m k) - (n - 1) * p + 1 : ℕ) : ℤ)) := by
    have hterm : ∀ r : Fin (n - 1),
        Cmat (Fin.rev r) r =
          (-1 : ZMod p) ^
              (∑ k ∈ Finset.univ.filter (· ≤ (⟨r.1, by omega⟩ : Fin n)), exponentM p q m k) *
            (fpGamma p ((exponentM p q m ⟨r.1, by omega⟩ + 1 : ℕ) : ℤ) *
              fpGamma p ((T ⟨r.1 + 1, by omega⟩ + 1 : ℕ) : ℤ) /
              fpGamma p ((T ⟨r.1, by omega⟩ + 1 : ℕ) : ℤ)) := fun r ↦ by
      have hr := hanti r
      dsimp only [Cmat, Matrix.of_apply]
      have hB : (∑ k ∈ Finset.univ.filter ((⟨r.1, by omega⟩ : Fin n) < ·), exponentM p q m k) -
          (n - 2 - r.1) * p = T ⟨r.1 + 1, by omega⟩ := by
        dsimp only [T]
        have hfilt : Finset.univ.filter ((⟨r.1, by omega⟩ : Fin n) < ·) =
            Finset.univ.filter ((⟨r.1 + 1, by omega⟩ : Fin n) ≤ ·) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
          omega
        rw [hfilt, show n - 2 - r.1 = n - 1 - (r.1 + 1) by omega]
      simpa only [hB] using hr
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    · congr 1
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [← Finset.sum_filter]
      have hcard : (Finset.univ.filter (fun r : Fin (n - 1) ↦
          j ≤ (⟨r.1, by omega⟩ : Fin n))).card = n - 1 - j.1 := by
        by_cases hj : j.1 < n - 1
        · let j' : Fin (n - 1) := ⟨j.1, hj⟩
          have hfilt : Finset.univ.filter (fun r : Fin (n - 1) ↦
              j ≤ (⟨r.1, by omega⟩ : Fin n)) =
              insert j' (Finset.univ.filter (j' < ·)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.le_def, Fin.lt_def, Fin.ext_iff]
            dsimp only [j']; omega
          rw [hfilt, Finset.card_insert_of_notMem (by simp), card_filter_gt_fin j']
          dsimp only [j']; omega
        · have hempty : Finset.univ.filter (fun r : Fin (n - 1) ↦
              j ≤ (⟨r.1, by omega⟩ : Fin n)) = ∅ := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, Fin.le_def]; omega
          rw [hempty, Finset.card_empty]; omega
      rw [Finset.sum_const, hcard, smul_eq_mul]
    · have htel : ∀ s : ℕ, (hs : s ≤ n - 1) →
          (∏ r ∈ Finset.univ.filter (fun r : Fin (n - 1) ↦ r.1 < s),
            (fpGamma p ((exponentM p q m ⟨r.1, by omega⟩ + 1 : ℕ) : ℤ) *
              fpGamma p ((T ⟨r.1 + 1, by omega⟩ + 1 : ℕ) : ℤ) /
              fpGamma p ((T ⟨r.1, by omega⟩ + 1 : ℕ) : ℤ))) =
          (∏ r ∈ Finset.univ.filter (fun r : Fin (n - 1) ↦ r.1 < s),
              fpGamma p ((exponentM p q m ⟨r.1, by omega⟩ + 1 : ℕ) : ℤ)) *
            fpGamma p ((T ⟨s, by omega⟩ + 1 : ℕ) : ℤ) /
            fpGamma p ((T ⟨0, by omega⟩ + 1 : ℕ) : ℤ) := by
        intro s hs
        induction s with
        | zero =>
          have hempty : Finset.univ.filter (fun r : Fin (n - 1) ↦ r.1 < 0) = ∅ := by ext; simp
          rw [hempty, Finset.prod_empty, Finset.prod_empty, one_mul,
            div_self (hGammaT_ne ⟨0, by omega⟩)]
        | succ s ih =>
          let r_s : Fin (n - 1) := ⟨s, hs⟩
          have hfilt : Finset.univ.filter (fun r : Fin (n - 1) ↦ r.1 < s + 1) =
              insert r_s (Finset.univ.filter (fun r : Fin (n - 1) ↦ r.1 < s)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; dsimp only [r_s]; omega
          have hnotmem : r_s ∉ Finset.univ.filter (fun r : Fin (n - 1) ↦ r.1 < s) := by
            simp [r_s]
          rw [hfilt, Finset.prod_insert hnotmem, Finset.prod_insert hnotmem, ih (by omega)]
          have hne_s := hGammaT_ne ⟨s, by omega⟩
          have hne_0 := hGammaT_ne ⟨0, by omega⟩
          dsimp only [r_s]
          field_simp [hne_s, hne_0]
      have huniv : Finset.univ.filter (fun r : Fin (n - 1) ↦ r.1 < n - 1) = Finset.univ := by
        ext r; simp
      have hfull := htel (n - 1) le_rfl
      rw [huniv] at hfull
      rw [hfull]
      have hT0 : T ⟨0, by omega⟩ = (∑ k : Fin n, exponentM p q m k) - (n - 1) * p := by
        dsimp only [T]
        have h0 : Finset.univ.filter ((⟨0, by omega⟩ : Fin n) ≤ ·) = Finset.univ := by
          ext k; simp [Fin.le_def]
        rw [h0, Nat.sub_zero]
      have hTn : T ⟨n - 1, by omega⟩ = exponentM p q m ⟨n - 1, by omega⟩ := by
        dsimp only [T]
        have hn1 : Finset.univ.filter ((⟨n - 1, by omega⟩ : Fin n) ≤ ·) =
            {⟨n - 1, by omega⟩} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.le_def]; omega
        rw [hn1, Finset.sum_singleton, Nat.sub_self, zero_mul, Nat.sub_zero]
      have hprod_n : (∏ r : Fin (n - 1),
            fpGamma p ((exponentM p q m ⟨r.1, by omega⟩ + 1 : ℕ) : ℤ)) *
          fpGamma p ((exponentM p q m ⟨n - 1, by omega⟩ + 1 : ℕ) : ℤ) =
          ∏ k : Fin n, fpGamma p ((exponentM p q m k + 1 : ℕ) : ℤ) := by
        let lastN : Fin n := ⟨n - 1, by omega⟩
        have hsplit := Finset.mul_prod_erase Finset.univ
          (fun k : Fin n ↦ fpGamma p ((exponentM p q m k + 1 : ℕ) : ℤ))
          (Finset.mem_univ lastN)
        have herase : (∏ r : Fin (n - 1),
              fpGamma p ((exponentM p q m ⟨r.1, by omega⟩ + 1 : ℕ) : ℤ)) =
            ∏ k ∈ Finset.univ.erase lastN,
              fpGamma p ((exponentM p q m k + 1 : ℕ) : ℤ) := by
          refine Finset.prod_bij (fun (r : Fin (n - 1)) _ ↦ (⟨r.1, by omega⟩ : Fin n))
            (fun r _ ↦ Finset.mem_erase.mpr
              ⟨fun h ↦ by have hv := congr_arg Fin.val h; dsimp only [lastN] at hv; omega,
                Finset.mem_univ _⟩)
            (fun r₁ _ r₂ _ h ↦ by
              have hv := congr_arg Fin.val h; dsimp only at hv; exact Fin.ext hv)
            (fun k hk ↦ ⟨⟨k.1, by
              have hne : k ≠ lastN := Finset.ne_of_mem_erase hk
              have hv : k.1 ≠ n - 1 := fun hv ↦ hne (Fin.ext hv)
              omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ ↦ rfl)
        rw [herase, mul_comm, hsplit]
      rw [hT0, hTn, hprod_n]
  have hdet_val : Cmat.det =
      (-1 : ZMod p) ^
          ((n - 1) * (n - 2) / 2 + ∑ j : Fin n, (n - 1 - j.1) * exponentM p q m j) *
        ((∏ k : Fin n, fpGamma p ((exponentM p q m k + 1 : ℕ) : ℤ)) /
          fpGamma p (((∑ k : Fin n, exponentM p q m k) - (n - 1) * p + 1 : ℕ) : ℤ)) := by
    rw [hdet_tri, hprod_anti, ← mul_assoc, ← pow_add]
  refine ⟨hdet_val, ?_⟩
  rw [hdet_val]
  obtain ⟨hfac_eq, hfac_ne⟩ := fpGamma_prod_div_eq_factorial hn hqp hm₀ hmq hamp
  rw [hfac_eq]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hfac_ne

/-- Under ample reduction, the coordinate determinant $\det c(z)$ is nonzero. -/
theorem det_hypergeomCoordMatrix_ne_zero {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m) :
    (hypergeomCoordMatrix p q m).det ≠ 0 :=
  (det_lead_of_row_bound (Equiv.refl (Fin n)) (hypergeomCoordMatrix p q m)
    (fun l ↦ hypergeomLeadMon p q m (l.1 + 1))
    (hypergeomCoordMatrix_row_bound hq hqp hm₀ hmq hamp)
    (det_leadCoeffMatrix_eq hn hq hqp hm₀ hmq hamp).2).1

/-- Under ample reduction, $\det c(z)$ is a homogeneous polynomial of degree
$(n - 1) \sum_{j=1}^n M_j - \frac{n(n - 1)}{2} p$. -/
theorem det_hypergeomCoordMatrix_isHomogeneous {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m) :
    (hypergeomCoordMatrix p q m).det.IsHomogeneous
      ((n - 1) * (∑ j : Fin n, exponentM p q m j) - (n * (n - 1) / 2) * p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set S : ℕ := ∑ j : Fin n, exponentM p q m j
  have hS_ge : (n - 1) * p ≤ S := by
    have hr : S / p = n - 1 := hamp
    exact hr ▸ Nat.div_mul_le_self S p
  have hdeg_sum : (∑ l : Fin (n - 1), hypergeomSolDeg p q m (l.1 + 1)) =
      (n - 1) * S - (n * (n - 1) / 2) * p := by
    have hadd : (∑ l : Fin (n - 1), (hypergeomSolDeg p q m (l.1 + 1) + (l.1 + 1) * p)) =
        (n - 1) * S := by
      have hterm : ∀ l : Fin (n - 1),
          hypergeomSolDeg p q m (l.1 + 1) + (l.1 + 1) * p = S := fun l ↦ by
        change S - (l.1 + 1) * p + (l.1 + 1) * p = S
        have hle : (l.1 + 1) * p ≤ (n - 1) * p := Nat.mul_le_mul_right p l.2
        omega
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_fin_succ_eq_choose_two (n - 1),
      show n - 1 + 1 = n by omega] at hadd
    omega
  rw [← hdeg_sum, Matrix.det_apply]
  refine isHomogeneous_finset_sum' Finset.univ fun σ _ ↦ ?_
  have hprod_hom : (∏ j : Fin (n - 1), hypergeomCoordMatrix p q m (σ j) j).IsHomogeneous
      (∑ l : Fin (n - 1), hypergeomSolDeg p q m (l.1 + 1)) := by
    rw [← Equiv.sum_comp σ (fun l : Fin (n - 1) ↦ hypergeomSolDeg p q m (l.1 + 1))]
    refine isHomogeneous_finset_prod Finset.univ fun j _ ↦ ?_
    have hl₂ : (σ j).1 + 1 ≤ hypergeomRank p q m := by
      have hr : hypergeomRank p q m = n - 1 := hamp; omega
    exact (hypergeomSol_eq_sum_hypergeomCoordMatrix hn hq hqp hm₀ hmq (σ j)).2.2 hl₂ j
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hprod_hom
  · rw [hs, Units.smul_def, show ((-1 : ℤˣ) : ℤ) = (-1 : ℤ) from rfl, neg_one_zsmul]
    exact hprod_hom.neg

/-- Under ample reduction, the $\mathrm{id}$-leading monomial exponent of $\det c(z)$ has $j$-th
entry $(n - 1 - j) M_j + \sum_{k > j} M_k - (n - 1 - j) p$ for $0 \le j < n - 1$ and $0$ at
$j = n - 1$. -/
theorem scalarSigmaLeadMon_id_det_hypergeomCoordMatrix {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m) :
    scalarSigmaLeadMon (Equiv.refl (Fin n)) (hypergeomCoordMatrix p q m).det =
      Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦
        if j.1 < n - 1 then
          (n - 1 - j.1) * exponentM p q m j +
            (∑ k ∈ Finset.univ.filter (j < ·), exponentM p q m k) -
            (n - 1 - j.1) * p
        else 0) := by
  have hmon := (det_lead_of_row_bound (Equiv.refl (Fin n)) (hypergeomCoordMatrix p q m)
    (fun l ↦ hypergeomLeadMon p q m (l.1 + 1))
    (hypergeomCoordMatrix_row_bound hq hqp hm₀ hmq hamp)
    (det_leadCoeffMatrix_eq hn hq hqp hm₀ hmq hamp).2).2.1
  rw [hmon]
  ext j
  change (∑ l : Fin (n - 1), hypergeomLeadMon p q m (l.1 + 1)) j =
    if j.1 < n - 1 then
      (n - 1 - j.1) * exponentM p q m j +
        (∑ k ∈ Finset.univ.filter (j < ·), exponentM p q m k) -
        (n - 1 - j.1) * p
    else 0
  rw [show (∑ l : Fin (n - 1), hypergeomLeadMon p q m (l.1 + 1)) j =
    ∑ l : Fin (n - 1), hypergeomLeadMon p q m (l.1 + 1) j by simp]
  rw [← Equiv.sum_comp Fin.revPerm (fun l : Fin (n - 1) ↦ hypergeomLeadMon p q m (l.1 + 1) j)]
  have hterm : ∀ r : Fin (n - 1),
      hypergeomLeadMon p q m ((Fin.rev r).1 + 1) j =
        if j < (⟨r.1, by omega⟩ : Fin n) then exponentM p q m j
        else if j = (⟨r.1, by omega⟩ : Fin n) then
          (∑ k ∈ Finset.univ.filter ((⟨r.1, by omega⟩ : Fin n) ≤ ·), exponentM p q m k) -
            (n - 1 - r.1) * p
        else 0 := fun r ↦ by
    let l := Fin.rev r
    have hl₂ : l.1 + 1 ≤ hypergeomRank p q m := by
      have hr : hypergeomRank p q m = n - 1 := hamp; omega
    have hi : leadIndex p q m (l.1 + 1) (Nat.succ_pos l.1) hl₂ = ⟨r.1, by omega⟩ := by
      rw [leadIndex_ample_eq hn hamp l]; ext; dsimp only [l]; rw [Fin.val_rev]; omega
    rw [hypergeomLeadMon_apply m (Nat.succ_pos l.1) hl₂ j, hi,
      show (l.1).succ = n - 1 - r.1 by dsimp only [l]; rw [Fin.val_rev]; omega]
  simp only [Fin.revPerm_apply]
  simp_rw [hterm]
  by_cases hj : j.1 < n - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    let j' : Fin (n - 1) := ⟨j.1, hj⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j')]
    have hj_eq : (⟨j'.1, by omega⟩ : Fin n) = j := by ext; rfl
    simp only [hj_eq, lt_irrefl, ↓reduceIte]
    have hrest : (∑ r ∈ Finset.univ.erase j',
        if j < (⟨r.1, by omega⟩ : Fin n) then exponentM p q m j
        else if j = (⟨r.1, by omega⟩ : Fin n) then
          (∑ k ∈ Finset.univ.filter ((⟨r.1, by omega⟩ : Fin n) ≤ ·), exponentM p q m k) -
            (n - 1 - r.1) * p
        else 0) = (n - 2 - j.1) * exponentM p q m j := by
      have hsub : Finset.univ.filter (j' < ·) ⊆ Finset.univ.erase j' := fun r hr ↦
        Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hr).2, Finset.mem_univ r⟩
      rw [← Finset.sum_subset hsub]
      · have hgt : ∀ r ∈ Finset.univ.filter (j' < ·),
            (if j < (⟨r.1, by omega⟩ : Fin n) then exponentM p q m j
              else if j = (⟨r.1, by omega⟩ : Fin n) then
                (∑ k ∈ Finset.univ.filter ((⟨r.1, by omega⟩ : Fin n) ≤ ·), exponentM p q m k) -
                  (n - 1 - r.1) * p
              else 0) = exponentM p q m j := fun r hr ↦ by
          have hjr : j < (⟨r.1, by omega⟩ : Fin n) := (Finset.mem_filter.mp hr).2
          simp [hjr]
        rw [Finset.sum_congr rfl hgt, Finset.sum_const, card_filter_gt_fin j', smul_eq_mul]
        exact congr_arg (· * exponentM p q m j) (by dsimp only [j']; omega)
      · intro r hr_er hr_not
        have hne : j ≠ (⟨r.1, by omega⟩ : Fin n) := fun h ↦
          Finset.ne_of_mem_erase hr_er (Fin.ext (congr_arg Fin.val h).symm)
        have hnot_lt : ¬ j < (⟨r.1, by omega⟩ : Fin n) := fun h ↦
          hr_not (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
        simp [hnot_lt, hne]
    rw [hrest]
    let l_j : Fin (n - 1) := Fin.rev j'
    have hl₂_j : l_j.1 + 1 ≤ hypergeomRank p q m := by
      have hr : hypergeomRank p q m = n - 1 := hamp; omega
    have hi_j : leadIndex p q m (l_j.1 + 1) (Nat.succ_pos l_j.1) hl₂_j = j := by
      rw [leadIndex_ample_eq hn hamp l_j]; ext; simp only [l_j, j', Fin.val_rev]; omega
    have hge_p : (n - 1 - j.1) * p ≤ ∑ k ∈ Finset.univ.filter (j ≤ ·), exponentM p q m k := by
      have hspec := (leadIndex_spec m (Nat.succ_pos l_j.1) hl₂_j).1
      rwa [hi_j, show (l_j.1).succ = n - 1 - j.1 by
        simp only [l_j, j', Fin.val_rev]; omega] at hspec
    have hsplit_ge : (∑ k ∈ Finset.univ.filter (j ≤ ·), exponentM p q m k) =
        exponentM p q m j + ∑ k ∈ Finset.univ.filter (j < ·), exponentM p q m k := by
      have hfilt : Finset.univ.filter (j ≤ ·) = insert j (Finset.univ.filter (j < ·)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
      rw [hfilt, Finset.sum_insert (by simp)]
    have hmul_j : (n - 1 - j.1) * exponentM p q m j =
        exponentM p q m j + (n - 2 - j.1) * exponentM p q m j := by
      conv_lhs => rw [show n - 1 - j.1 = 1 + (n - 2 - j.1) by omega]
      ring
    dsimp only [j']
    omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have h1 : ¬ j < (⟨r.1, by omega⟩ : Fin n) := by rw [Fin.lt_def]; dsimp only; omega
    have h2 : j ≠ (⟨r.1, by omega⟩ : Fin n) := by rw [Ne, Fin.ext_iff]; dsimp only; omega
    simp [h1, h2]

/-- Repaired $\mathrm{id}$-leading coefficient of $\det c(z)$ under ample reduction, equal to
$(-1)^{(n-1)(n-2)/2 + \sum_{j=0}^{n-2} (n - 1 - j) M_j}$ times the $\Gamma_{\mathbb{F}_p}$
quotient (equivalently $(-1)^{n - 1}$ times the paper's constant). -/
theorem scalarSigmaLeadCoeff_id_det_hypergeomCoordMatrix {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m) :
    scalarSigmaLeadCoeff (Equiv.refl (Fin n)) (hypergeomCoordMatrix p q m).det =
      (-1 : ZMod p) ^
          ((n - 1) * (n - 2) / 2 + ∑ j : Fin n, (n - 1 - j.1) * exponentM p q m j) *
        ((∏ k : Fin n, fpGamma p ((exponentM p q m k + 1 : ℕ) : ℤ)) /
          fpGamma p (((∑ k : Fin n, exponentM p q m k) - (n - 1) * p + 1 : ℕ) : ℤ)) := by
  obtain ⟨hdet_val, hdet_ne⟩ := det_leadCoeffMatrix_eq hn hq hqp hm₀ hmq hamp
  exact (det_lead_of_row_bound (Equiv.refl (Fin n)) (hypergeomCoordMatrix p q m)
    (fun l ↦ hypergeomLeadMon p q m (l.1 + 1))
    (hypergeomCoordMatrix_row_bound hq hqp hm₀ hmq hamp) hdet_ne).2.2.trans hdet_val

/-- Counterexample at $n = 2, p = 7, q = 3, m = (2, 2)$ showing that ample reduction holds and the
paper's constant without $(-1)^{n - 1}$ equals the negative of the true $\mathrm{id}$-leading
coefficient of $\det c(z)$ ($5 \ne 2$ in $\mathbb{F}_7$). -/
theorem lem_nonz_paper_sign_counterexample :
    let _inst : Fact (Nat.Prime 7) := ⟨by decide⟩
    let m : Fin 2 → ℕ := ![2, 2]
    let paperConst : ZMod 7 :=
      (-1 : ZMod 7) ^ (2 * (2 - 1) / 2 + ∑ j : Fin 2, (2 - 1 - j.1) * exponentM 7 3 m j) *
        ((∏ k : Fin 2, fpGamma 7 ((exponentM 7 3 m k + 1 : ℕ) : ℤ)) /
          fpGamma 7 (((∑ k : Fin 2, exponentM 7 3 m k) - (2 - 1) * 7 + 1 : ℕ) : ℤ))
    HasAmpleReduction 7 3 m ∧
      paperConst =
        -scalarSigmaLeadCoeff (Equiv.refl (Fin 2)) (hypergeomCoordMatrix 7 3 m).det ∧
      paperConst ≠
        scalarSigmaLeadCoeff (Equiv.refl (Fin 2)) (hypergeomCoordMatrix 7 3 m).det := by
  intro _inst m paperConst
  have hamp : HasAmpleReduction 7 3 m := ga_fact_paper_sign_counterexample.1
  have hm₀ : ∀ k : Fin 2, 0 < m k := fun k ↦ by fin_cases k <;> decide
  have hmq : ∀ k : Fin 2, m k < 3 := fun k ↦ by fin_cases k <;> decide
  have hlead := scalarSigmaLeadCoeff_id_det_hypergeomCoordMatrix
    (p := 7) (q := 3) (n := 2) (by decide) (by decide) (by decide) hm₀ hmq hamp
  have hneg : paperConst =
      -scalarSigmaLeadCoeff (Equiv.refl (Fin 2)) (hypergeomCoordMatrix 7 3 m).det := by
    rw [hlead]
    dsimp only [paperConst]
    rw [show 2 * (2 - 1) / 2 = 1 by decide, show (2 - 1) * (2 - 2) / 2 = 0 by decide,
      zero_add, pow_add, pow_one]
    ring
  have hne0 : scalarSigmaLeadCoeff (Equiv.refl (Fin 2)) (hypergeomCoordMatrix 7 3 m).det ≠ 0 :=
    scalarSigmaLeadCoeff_ne_zero (Equiv.refl (Fin 2))
      (det_hypergeomCoordMatrix_ne_zero (by decide) (by decide) (by decide) hm₀ hmq hamp)
  refine ⟨hamp, hneg, fun heq ↦ ?_⟩
  have h2 : (2 : ZMod 7) *
      scalarSigmaLeadCoeff (Equiv.refl (Fin 2)) (hypergeomCoordMatrix 7 3 m).det = 0 := by
    have hself := heq.symm.trans hneg
    calc
      (2 : ZMod 7) * scalarSigmaLeadCoeff (Equiv.refl (Fin 2)) (hypergeomCoordMatrix 7 3 m).det
        = scalarSigmaLeadCoeff (Equiv.refl (Fin 2)) (hypergeomCoordMatrix 7 3 m).det +
            scalarSigmaLeadCoeff (Equiv.refl (Fin 2)) (hypergeomCoordMatrix 7 3 m).det := by ring
      _ = scalarSigmaLeadCoeff (Equiv.refl (Fin 2)) (hypergeomCoordMatrix 7 3 m).det +
            (-scalarSigmaLeadCoeff (Equiv.refl (Fin 2)) (hypergeomCoordMatrix 7 3 m).det) :=
          congr_arg (_ + ·) hself
      _ = 0 := add_neg_cancel _
  exact mul_ne_zero (by decide : (2 : ZMod 7) ≠ 0) hne0 h2

/-! ### Section 7.4: Unconditional Linear-Factor Divisibility of $\det c(z)$ -/

/-- Under ample reduction, $\det c(z)$ is divisible by $(z_i - z_j)^{M_i + M_j - p}$ for all
$i \ne j$, and hence by $\prod_{1 \le i < j \le n} (-1)^{M_j} (z_j - z_i)^{M_i + M_j - p}$. -/
theorem sub_pow_dvd_det_hypergeomCoordMatrix {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m) :
    (∀ i j : Fin n, i ≠ j →
      (X i - X j) ^ (exponentM p q m i + exponentM p q m j - p) ∣
        (hypergeomCoordMatrix p q m).det) ∧
    ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
      C ((-1 : ZMod p) ^ exponentM p q m j) *
        (X j - X i) ^ (exponentM p q m i + exponentM p q m j - p)) ∣
      (hypergeomCoordMatrix p q m).det) := by
  have hdeq := (det_hypergeomCoordMatrix_isScalarDetDiffEq hn hq hqp hm₀ hmq).1
  have hne := det_hypergeomCoordMatrix_ne_zero hn hq hqp hm₀ hmq hamp
  obtain ⟨hpair, hprod⟩ := sub_pow_dvd_of_isScalarDetDiffEq hamp hdeq hne
  refine ⟨hpair, ?_⟩
  have hrew : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        C ((-1 : ZMod p) ^ exponentM p q m j) *
          (X j - X i) ^ (exponentM p q m i + exponentM p q m j - p)) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        (-1 : MvPolynomial (Fin n) (ZMod p)) ^ exponentM p q m j *
          (X j - X i) ^ (exponentM p q m i + exponentM p q m j - p) := by
    simp
  rwa [hrew]

/-! ### Section 7.2: Main $\mathbb{F}_p$-Hypergeometric Determinant Theorem -/

private theorem scalarSigmaLead_C_ne_zero {n : ℕ} {R : Type*} [CommRing R] {c : R} (hc : c ≠ 0) :
    (C c : MvPolynomial (Fin n) R) ≠ 0 ∧
      scalarSigmaLeadCoeff (Equiv.refl (Fin n)) (C c : MvPolynomial (Fin n) R) = c := by
  have hm : (C c : MvPolynomial (Fin n) R) = monomial 0 c := rfl
  rw [hm]
  exact ⟨fun h0 ↦ hc (by simpa using congr_arg (fun f : MvPolynomial (Fin n) R ↦ f.coeff 0) h0),
    scalarSigmaLeadCoeff_monomial (Equiv.refl (Fin n)) 0 hc⟩

private theorem scalarSigmaLead_X_sub_X_of_lt {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {i j : Fin n} (hij : i < j) :
    (X j - X i : MvPolynomial (Fin n) R) ≠ 0 ∧
      scalarSigmaLeadCoeff (Equiv.refl (Fin n)) (X j - X i : MvPolynomial (Fin n) R) = -1 := by
  have hne_single : (Finsupp.single j 1 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := fun h ↦ by
    have hc := congr_arg (fun f : Fin n →₀ ℕ ↦ f i) h
    rw [Finsupp.single_eq_of_ne (ne_of_lt hij), Finsupp.single_eq_same] at hc
    exact zero_ne_one hc
  have hcoeff : ∀ d : Fin n →₀ ℕ,
      (X j - X i : MvPolynomial (Fin n) R).coeff d =
        (if Finsupp.single j 1 = d then 1 else 0) -
          (if Finsupp.single i 1 = d then 1 else 0) := fun d ↦ by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  have htop : (X j - X i : MvPolynomial (Fin n) R).coeff (Finsupp.single i 1) = -1 := by
    rw [hcoeff]; simp [hne_single]
  have hne : (X j - X i : MvPolynomial (Fin n) R) ≠ 0 := fun h0 ↦ by
    rw [h0] at htop; exact neg_ne_zero.mpr one_ne_zero htop.symm
  have hmon : scalarSigmaLeadMon (Equiv.refl (Fin n)) (X j - X i : MvPolynomial (Fin n) R) =
      Finsupp.single i 1 := by
    refine scalarSigmaLeadMon_eq_of_max (Equiv.refl (Fin n))
      (htop ▸ neg_ne_zero.mpr one_ne_zero) fun d hd ↦ ?_
    rw [hcoeff]
    have h1 : Finsupp.single j 1 ≠ d := fun h ↦
      sigmaLexLt_asymm (Equiv.refl (Fin n)) (h ▸ hd)
        ((sigmaLexLt_single_iff (Equiv.refl (Fin n)) i j).mpr hij)
    have h2 : Finsupp.single i 1 ≠ d := fun h ↦
      sigmaLexLt_irrefl (Equiv.refl (Fin n)) _ (h ▸ hd)
    simp [h1, h2]
  exact ⟨hne, by rw [scalarSigmaLeadCoeff_eq, hmon, htop]⟩

private theorem scalarSigmaLeadCoeff_pow {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {f : MvPolynomial (Fin n) R} (hf : f ≠ 0) (k : ℕ) :
    f ^ k ≠ 0 ∧
      scalarSigmaLeadCoeff (Equiv.refl (Fin n)) (f ^ k) =
        scalarSigmaLeadCoeff (Equiv.refl (Fin n)) f ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    have h1 := scalarSigmaLead_C_ne_zero (n := n) (one_ne_zero (α := R))
    simpa using h1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ⟨mul_ne_zero ih.1 hf,
      by rw [scalarSigmaLeadCoeff_mul (Equiv.refl (Fin n)) ih.1 hf, ih.2]⟩

private theorem scalarSigmaLeadCoeff_finset_prod {ι : Type*} (s : Finset ι)
    {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (f : ι → MvPolynomial (Fin n) R) (hf : ∀ a ∈ s, f a ≠ 0) :
    (∏ a ∈ s, f a) ≠ 0 ∧
      scalarSigmaLeadCoeff (Equiv.refl (Fin n)) (∏ a ∈ s, f a) =
        ∏ a ∈ s, scalarSigmaLeadCoeff (Equiv.refl (Fin n)) (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have h1 := scalarSigmaLead_C_ne_zero (n := n) (one_ne_zero (α := R))
    simpa using h1
  | @insert a t hat ih =>
    obtain ⟨ht_ne, ht_c⟩ := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have ha_ne := hf a (Finset.mem_insert_self a t)
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact ⟨mul_ne_zero ha_ne ht_ne,
      by rw [scalarSigmaLeadCoeff_mul (Equiv.refl (Fin n)) ha_ne ht_ne, ht_c]⟩

/-- Repaired $\Gamma_{\mathbb{F}_p}$ determinant formula for the coordinate matrix $c(z)$ of
$\mathbb{F}_p$-hypergeometric solutions under ample reduction, including the prefactor
$(-1)^{n - 1}$. -/
theorem det_hypergeomCoordMatrix_repaired {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m) :
    (hypergeomCoordMatrix p q m).det =
      C ((-1 : ZMod p) ^ (n - 1) *
          ((∏ k : Fin n, fpGamma p ((exponentM p q m k + 1 : ℕ) : ℤ)) /
            fpGamma p (((∑ k : Fin n, exponentM p q m k) - (n - 1) * p + 1 : ℕ) : ℤ))) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
          C ((-1 : ZMod p) ^ exponentM p q m j) *
            (X j - X i) ^ (exponentM p q m i + exponentM p q m j - p) := by
  have hp_odd : Odd p := odd_prime_of_ample_bounds hn hqp hm₀ hmq
  set D_det : ℕ := (n - 1) * (∑ j : Fin n, exponentM p q m j) - (n * (n - 1) / 2) * p
  set Pprod : MvPolynomial (Fin n) (ZMod p) :=
    ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
      C ((-1 : ZMod p) ^ exponentM p q m j) *
        (X j - X i) ^ (exponentM p q m i + exponentM p q m j - p)
  obtain ⟨Q, hQ_eq⟩ := (sub_pow_dvd_det_hypergeomCoordMatrix hn hq hqp hm₀ hmq hamp).2
  have hdet_ne := det_hypergeomCoordMatrix_ne_zero hn hq hqp hm₀ hmq hamp
  have hP_ne : Pprod ≠ 0 := left_ne_zero_of_mul (hQ_eq ▸ hdet_ne)
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ_eq ▸ hdet_ne)
  have hP_hom : Pprod.IsHomogeneous D_det := by
    have hsum_deg : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (exponentM p q m i + exponentM p q m j - p)) = D_det := by
      have hadd_p : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
          (exponentM p q m i + exponentM p q m j - p)) +
          (n * (n - 1) / 2) * p =
          (n - 1) * ∑ j : Fin n, exponentM p q m j := by
        have hp_sum : (n * (n - 1) / 2) * p =
            ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (i < ·), p := by
          simp_rw [Finset.sum_const, card_filter_gt_fin, smul_eq_mul, ← Finset.sum_mul,
            sum_fin_rev_val]
        rw [hp_sum, ← Finset.sum_add_distrib]
        have hinner : ∀ i : Fin n,
            (∑ j ∈ Finset.univ.filter (i < ·),
              (exponentM p q m i + exponentM p q m j - p)) +
              (∑ _j ∈ Finset.univ.filter (i < ·), p) =
            ∑ j ∈ Finset.univ.filter (i < ·), (exponentM p q m i + exponentM p q m j) :=
          fun i ↦ by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hle := prime_le_add_exponentM_of_ampleReduction hamp
              (ne_of_lt (Finset.mem_filter.mp hj).2)
            omega
        simp_rw [hinner]
        exact sum_upper_pairs_add (by omega) (exponentM p q m)
      dsimp only [D_det]; omega
    rw [← hsum_deg]
    refine isHomogeneous_finset_prod Finset.univ fun i _ ↦ ?_
    refine isHomogeneous_finset_prod (Finset.univ.filter (i < ·)) fun j _ ↦ ?_
    have hlin : (X j - X i : MvPolynomial (Fin n) (ZMod p)).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X _ j).sub (MvPolynomial.isHomogeneous_X _ i)
    simpa only [zero_add, one_mul] using
      (MvPolynomial.isHomogeneous_C _ _).mul (hlin.pow _)
  have hdet_hom := det_hypergeomCoordMatrix_isHomogeneous hn hq hqp hm₀ hmq hamp
  have hQ_deg0 : Q.totalDegree = 0 := by
    have h1 : (hypergeomCoordMatrix p q m).det.totalDegree = D_det :=
      hdet_hom.totalDegree hdet_ne
    have h2 : Pprod.totalDegree = D_det := hP_hom.totalDegree hP_ne
    have h3 : (hypergeomCoordMatrix p q m).det.totalDegree =
        Pprod.totalDegree + Q.totalDegree := by
      rw [hQ_eq, MvPolynomial.totalDegree_mul_of_isDomain hP_ne hQ_ne]
    omega
  have hQ_C : Q = C (Q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQ_deg0
  have hQ0_ne : Q.coeff 0 ≠ 0 := fun h0 ↦ hQ_ne (by rw [hQ_C, h0, map_zero])
  have hdet_C : (hypergeomCoordMatrix p q m).det = C (Q.coeff 0) * Pprod := by
    conv_lhs => rw [hQ_eq, hQ_C, mul_comm]
  have hP_lead : scalarSigmaLeadCoeff (Equiv.refl (Fin n)) Pprod =
      (-1 : ZMod p) ^ (n - 1) *
        (-1 : ZMod p) ^
          ((n - 1) * (n - 2) / 2 + ∑ j : Fin n, (n - 1 - j.1) * exponentM p q m j) := by
    have hfactor : ∀ i : Fin n, ∀ j ∈ Finset.univ.filter (i < ·),
        (C ((-1 : ZMod p) ^ exponentM p q m j) *
            (X j - X i : MvPolynomial (Fin n) (ZMod p)) ^
              (exponentM p q m i + exponentM p q m j - p)) ≠ 0 ∧
        scalarSigmaLeadCoeff (Equiv.refl (Fin n))
            (C ((-1 : ZMod p) ^ exponentM p q m j) *
              (X j - X i : MvPolynomial (Fin n) (ZMod p)) ^
                (exponentM p q m i + exponentM p q m j - p)) =
          (-1 : ZMod p) ^ (exponentM p q m i + 1) := by
      intro i j hj
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hc_ne : (-1 : ZMod p) ^ exponentM p q m j ≠ 0 := pow_ne_zero _ (by norm_num)
      obtain ⟨hC_ne, hC_lead⟩ := scalarSigmaLead_C_ne_zero (n := n) hc_ne
      obtain ⟨hX_ne, hX_lead⟩ := scalarSigmaLead_X_sub_X_of_lt (R := ZMod p) hij
      obtain ⟨hpow_ne, hpow_lead⟩ := scalarSigmaLeadCoeff_pow hX_ne
        (exponentM p q m i + exponentM p q m j - p)
      refine ⟨mul_ne_zero hC_ne hpow_ne, ?_⟩
      rw [scalarSigmaLeadCoeff_mul (Equiv.refl (Fin n)) hC_ne hpow_ne, hC_lead, hpow_lead,
        hX_lead]
      have hle_p := prime_le_add_exponentM_of_ampleReduction hamp (ne_of_lt hij)
      have hexp_eq : exponentM p q m j + (exponentM p q m i + exponentM p q m j - p) + p =
          exponentM p q m i + 2 * exponentM p q m j := by omega
      have hp_pow : (-1 : ZMod p) ^ p = -1 := hp_odd.neg_one_pow
      have h2_pow : (-1 : ZMod p) ^ (2 * exponentM p q m j) = 1 := by
        rw [pow_mul]; norm_num
      have hmul_p := congr_arg (fun e : ℕ ↦ (-1 : ZMod p) ^ e) hexp_eq
      rw [pow_add, pow_add, pow_add, hp_pow, h2_pow, mul_one] at hmul_p
      calc
        (-1 : ZMod p) ^ exponentM p q m j *
            (-1 : ZMod p) ^ (exponentM p q m i + exponentM p q m j - p)
          = -(((-1 : ZMod p) ^ exponentM p q m j *
              (-1 : ZMod p) ^ (exponentM p q m i + exponentM p q m j - p)) * (-1)) := by ring
        _ = (-1 : ZMod p) ^ (exponentM p q m i + 1) := by
          rw [hmul_p, pow_succ]; ring
    have houter := scalarSigmaLeadCoeff_finset_prod Finset.univ
      (fun i : Fin n ↦ ∏ j ∈ Finset.univ.filter (i < ·),
        C ((-1 : ZMod p) ^ exponentM p q m j) *
          (X j - X i) ^ (exponentM p q m i + exponentM p q m j - p))
      (fun i _ ↦ (scalarSigmaLeadCoeff_finset_prod (Finset.univ.filter (i < ·)) _
        fun j hj ↦ (hfactor i j hj).1).1)
    dsimp only [Pprod]
    rw [houter.2]
    have hrow : ∀ i : Fin n,
        scalarSigmaLeadCoeff (Equiv.refl (Fin n))
          (∏ j ∈ Finset.univ.filter (i < ·),
            C ((-1 : ZMod p) ^ exponentM p q m j) *
              (X j - X i : MvPolynomial (Fin n) (ZMod p)) ^
                (exponentM p q m i + exponentM p q m j - p)) =
        (-1 : ZMod p) ^ ((n - 1 - i.1) * exponentM p q m i + (n - 1 - i.1)) := fun i ↦ by
      rw [(scalarSigmaLeadCoeff_finset_prod (Finset.univ.filter (i < ·)) _
        fun j hj ↦ (hfactor i j hj).1).2]
      rw [Finset.prod_congr rfl fun j hj ↦ (hfactor i j hj).2, Finset.prod_const,
        card_filter_gt_fin i, ← pow_mul, mul_comm (exponentM p q m i + 1), mul_add, mul_one]
    simp_rw [hrow, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, sum_fin_rev_val]
    rw [← choose_two_pred_add n (by omega)]
    have hexp_comm : (∑ x : Fin n, (n - 1 - x.1) * exponentM p q m x) +
        ((n - 1) * (n - 2) / 2 + (n - 1)) =
        (n - 1) + ((n - 1) * (n - 2) / 2 +
          ∑ j : Fin n, (n - 1 - j.1) * exponentM p q m j) := by omega
    rw [hexp_comm, pow_add]
  obtain ⟨hCQ_ne, hCQ_lead⟩ := scalarSigmaLead_C_ne_zero (n := n) hQ0_ne
  have hlead_eq : scalarSigmaLeadCoeff (Equiv.refl (Fin n)) (hypergeomCoordMatrix p q m).det =
      Q.coeff 0 * scalarSigmaLeadCoeff (Equiv.refl (Fin n)) Pprod := by
    conv_lhs => rw [hdet_C]
    rw [scalarSigmaLeadCoeff_mul (Equiv.refl (Fin n)) hCQ_ne hP_ne, hCQ_lead]
  rw [scalarSigmaLeadCoeff_id_det_hypergeomCoordMatrix hn hq hqp hm₀ hmq hamp, hP_lead] at hlead_eq
  set Ssign : ZMod p :=
    (-1 : ZMod p) ^ ((n - 1) * (n - 2) / 2 + ∑ j : Fin n, (n - 1 - j.1) * exponentM p q m j)
  have hSsign_ne : Ssign ≠ 0 := pow_ne_zero _ (by norm_num)
  have hQ0_val : Q.coeff 0 =
      (-1 : ZMod p) ^ (n - 1) *
        ((∏ k : Fin n, fpGamma p ((exponentM p q m k + 1 : ℕ) : ℤ)) /
          fpGamma p (((∑ k : Fin n, exponentM p q m k) - (n - 1) * p + 1 : ℕ) : ℤ)) := by
    apply mul_right_cancel₀ hSsign_ne
    have hsq : (-1 : ZMod p) ^ (n - 1) * (-1 : ZMod p) ^ (n - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      Q.coeff 0 * Ssign
        = Q.coeff 0 * ((-1 : ZMod p) ^ (n - 1) * (-1 : ZMod p) ^ (n - 1)) * Ssign := by
          rw [hsq, mul_one]
      _ = (-1 : ZMod p) ^ (n - 1) * (Q.coeff 0 * ((-1 : ZMod p) ^ (n - 1) * Ssign)) := by ring
      _ = (-1 : ZMod p) ^ (n - 1) *
          (Ssign * ((∏ k : Fin n, fpGamma p ((exponentM p q m k + 1 : ℕ) : ℤ)) /
            fpGamma p (((∑ k : Fin n, exponentM p q m k) - (n - 1) * p + 1 : ℕ) : ℤ))) := by
          rw [← hlead_eq]
      _ = _ := by ring
  rw [hdet_C, hQ0_val]

/-- Exact factorial determinant formula for the coordinate matrix $c(z)$ of
$\mathbb{F}_p$-hypergeometric solutions under ample reduction. -/
theorem det_hypergeomCoordMatrix_factorial {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m) :
    (hypergeomCoordMatrix p q m).det =
      C ((-1 : ZMod p) ^ (n - 1) *
          ((∏ k : Fin n, ((exponentM p q m k).factorial : ZMod p)) /
            (((∑ k : Fin n, exponentM p q m k) - (n - 1) * p).factorial : ZMod p))) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
          C ((-1 : ZMod p) ^ exponentM p q m j) *
            (X j - X i) ^ (exponentM p q m i + exponentM p q m j - p) := by
  rw [det_hypergeomCoordMatrix_repaired hn hq hqp hm₀ hmq hamp,
    (fpGamma_prod_div_eq_factorial hn hqp hm₀ hmq hamp).1]

/-- Counterexample at $n = 2, p = 7, q = 3, m = (2, 2)$ showing that ample reduction holds and
omitting $(-1)^{n - 1}$ in the $\Gamma_{\mathbb{F}_p}$ determinant formula yields
$-\det c(z) \ne \det c(z)$. -/
theorem thm_det_paper_sign_counterexample :
    let _inst : Fact (Nat.Prime 7) := ⟨by decide⟩
    let m : Fin 2 → ℕ := ![2, 2]
    let paperDet : MvPolynomial (Fin 2) (ZMod 7) :=
      C ((∏ k : Fin 2, fpGamma 7 ((exponentM 7 3 m k + 1 : ℕ) : ℤ)) /
          fpGamma 7 (((∑ k : Fin 2, exponentM 7 3 m k) - (2 - 1) * 7 + 1 : ℕ) : ℤ)) *
        ∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (i < ·),
          C ((-1 : ZMod 7) ^ exponentM 7 3 m j) *
            (X j - X i) ^ (exponentM 7 3 m i + exponentM 7 3 m j - 7)
    HasAmpleReduction 7 3 m ∧
      paperDet = -(hypergeomCoordMatrix 7 3 m).det ∧
      paperDet ≠ (hypergeomCoordMatrix 7 3 m).det := by
  intro _inst m paperDet
  have hamp : HasAmpleReduction 7 3 m := ga_fact_paper_sign_counterexample.1
  have hm₀ : ∀ k : Fin 2, 0 < m k := fun k ↦ by fin_cases k <;> decide
  have hmq : ∀ k : Fin 2, m k < 3 := fun k ↦ by fin_cases k <;> decide
  have hdet := det_hypergeomCoordMatrix_repaired
    (p := 7) (q := 3) (n := 2) (by decide) (by decide) (by decide) hm₀ hmq hamp
  have hneg : paperDet = -(hypergeomCoordMatrix 7 3 m).det := by
    rw [hdet]
    dsimp only [paperDet]
    rw [show (-1 : ZMod 7) ^ (2 - 1) = -1 by decide, neg_one_mul, map_neg, neg_mul, neg_neg]
  have hne0 := det_hypergeomCoordMatrix_ne_zero
    (p := 7) (q := 3) (n := 2) (by decide) (by decide) (by decide) hm₀ hmq hamp
  refine ⟨hamp, hneg, fun heq ↦ ?_⟩
  have h2 : C (2 : ZMod 7) * (hypergeomCoordMatrix 7 3 m).det = 0 := by
    have hself := heq.symm.trans hneg
    calc
      C (2 : ZMod 7) * (hypergeomCoordMatrix 7 3 m).det
        = (hypergeomCoordMatrix 7 3 m).det + (hypergeomCoordMatrix 7 3 m).det := by
          rw [show (2 : ZMod 7) = (1 + 1 : ZMod 7) by decide, map_add, map_one, add_mul, one_mul]
      _ = (hypergeomCoordMatrix 7 3 m).det + -(hypergeomCoordMatrix 7 3 m).det :=
          congr_arg (_ + ·) hself
      _ = 0 := add_neg_cancel _
  have hC2_ne : (C (2 : ZMod 7) : MvPolynomial (Fin 2) (ZMod 7)) ≠ 0 :=
    (scalarSigmaLead_C_ne_zero (by decide : (2 : ZMod 7) ≠ 0)).1
  exact mul_ne_zero hC2_ne hne0 h2

/-! ### Section 7.5: Pointwise Evaluation, Initial Value Problem, and Bundle Trivialization -/

/-- Under ample reduction, at every point $x \in \mathbb{F}_p^n$ with pairwise distinct
coordinates, the evaluated coordinate matrix $c(x)$ has nonzero determinant in $\mathbb{F}_p$. -/
theorem det_eval_hypergeomCoordMatrix_ne_zero {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m)
    {x : Fin n → ZMod p} (hx : Function.Injective x) :
    ((hypergeomCoordMatrix p q m).map (MvPolynomial.eval x)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det,
    det_hypergeomCoordMatrix_factorial hn hq hqp hm₀ hmq hamp]
  simp only [map_mul, eval_C, map_prod, map_pow, map_sub, eval_X]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (fpGamma_prod_div_eq_factorial hn hqp hm₀ hmq hamp).2) ?_
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hij : j ≠ i := ne_of_gt (Finset.mem_filter.mp hj).2
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (sub_ne_zero.mpr (hx.ne hij)))

private theorem eval_hypergeomSol_coordToWeightMinusTwo {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q)
    (x : Fin n → ZMod p) (l : Fin (n - 1)) :
    coordToWeightMinusTwo p m
        (fun a ↦ MvPolynomial.eval x (hypergeomSol p q m (l.1 + 1) a)) =
      ∑ j : Fin (n - 1),
        MvPolynomial.eval x (hypergeomCoordMatrix p q m l j) •
          (singBasisVec p q hq hqp hm₀ hmq j : sl2TensorSpace p m) := by
  have hexp := (hypergeomSol_eq_sum_hypergeomCoordMatrix hn hq hqp hm₀ hmq l).1
  have hfun : (fun a : Fin n ↦ MvPolynomial.eval x (hypergeomSol p q m (l.1 + 1) a)) =
      ∑ j : Fin (n - 1),
        MvPolynomial.eval x (hypergeomCoordMatrix p q m l j) • singBasisCoord p q m j := by
    ext a
    rw [hexp a, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Pi.smul_apply, smul_eq_mul]
  rw [hfun, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, singBasisVec_coe]

/-- Fiberwise $\mathbb{F}_p$-linear isomorphism $\mathrm{Sing}\,V[-2] \xrightarrow{\sim}
\mathbb{F}_p^{n - 1}$ sending a singular vector $w$ to its unique expansion coefficients
$(c_1, \dots, c_{n - 1})$ with $w = \sum_{l=1}^{n-1} c_l I^{[l]}(x)$ at a configuration
$x \in (\mathbb{F}_p^n)^o$ with distinct coordinates. -/
noncomputable def singFiberLinearEquiv {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m)
    {x : Fin n → ZMod p} (hx : Function.Injective x) :
    singWeightMinusTwoSubspace p m ≃ₗ[ZMod p] (Fin (n - 1) → ZMod p) := by
  let b := singBasis p q hn hq hqp hm₀ hmq
  let A : Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod p) :=
    ((hypergeomCoordMatrix p q m).map (MvPolynomial.eval x))ᵀ
  have hA_unit : IsUnit A.det :=
    (Matrix.det_transpose ((hypergeomCoordMatrix p q m).map (MvPolynomial.eval x))).symm ▸
      isUnit_iff_ne_zero.mpr (det_eval_hypergeomCoordMatrix_ne_zero hn hq hqp hm₀ hmq hamp hx)
  let eMat : (Fin (n - 1) → ZMod p) ≃ₗ[ZMod p] (Fin (n - 1) → ZMod p) :=
    { toFun := fun v ↦ A⁻¹ *ᵥ v
      map_add' := fun u v ↦ Matrix.mulVec_add A⁻¹ u v
      map_smul' := fun r v ↦ by simp [Matrix.mulVec_smul]
      invFun := fun c ↦ A *ᵥ c
      left_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mulVec]
      right_inv := fun c ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_unit, Matrix.one_mulVec] }
  exact b.equivFun.trans eMat

@[simp]
theorem singFiberLinearEquiv_symm_coe {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m)
    {x : Fin n → ZMod p} (hx : Function.Injective x)
    (c : Fin (n - 1) → ZMod p) :
    ((singFiberLinearEquiv hn hq hqp hm₀ hmq hamp hx).symm c : sl2TensorSpace p m) =
      ∑ l : Fin (n - 1),
        c l • coordToWeightMinusTwo p m
          (fun a ↦ MvPolynomial.eval x (hypergeomSol p q m (l.1 + 1) a)) := by
  let b := singBasis p q hn hq hqp hm₀ hmq
  let A : Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod p) :=
    ((hypergeomCoordMatrix p q m).map (MvPolynomial.eval x))ᵀ
  change (b.equivFun.symm (A *ᵥ c) : sl2TensorSpace p m) = _
  rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
  simp_rw [Submodule.coe_smul]
  dsimp only [b]
  simp_rw [singBasis_apply, eval_hypergeomSol_coordToWeightMinusTwo hn hq hqp hm₀ hmq x,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoeff : (A *ᵥ c) j =
      ∑ l : Fin (n - 1), c l * MvPolynomial.eval x (hypergeomCoordMatrix p q m l j) := by
    simp only [A, mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [hcoeff, Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_smul]

theorem singFiberLinearEquiv_spec {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m)
    {x : Fin n → ZMod p} (hx : Function.Injective x)
    (w : singWeightMinusTwoSubspace p m) :
    w.1 = ∑ l : Fin (n - 1),
      (singFiberLinearEquiv hn hq hqp hm₀ hmq hamp hx w l) •
        coordToWeightMinusTwo p m
          (fun a ↦ MvPolynomial.eval x (hypergeomSol p q m (l.1 + 1) a)) := by
  have h := congr_arg (Subtype.val : singWeightMinusTwoSubspace p m → sl2TensorSpace p m)
    ((singFiberLinearEquiv hn hq hqp hm₀ hmq hamp hx).symm_apply_apply w)
  exact h.symm.trans (singFiberLinearEquiv_symm_coe hn hq hqp hm₀ hmq hamp hx _)

/-- Under ample reduction, for every $x = (x_1, \dots, x_n) \in \mathbb{F}_p^n$ with pairwise
distinct coordinates and every $w \in \mathrm{Sing}\,V[-2]$, there exists a unique coefficient
vector $(c_1, \dots, c_{n - 1}) \in \mathbb{F}_p^{n - 1}$ such that
$w = \sum_{l=1}^{n-1} c_l I^{[l]}(x)$. -/
theorem existsUnique_sing_eval_comb {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m)
    {x : Fin n → ZMod p} (hx : Function.Injective x)
    (w : singWeightMinusTwoSubspace p m) :
    ∃! c : Fin (n - 1) → ZMod p,
      w.1 = ∑ l : Fin (n - 1),
        c l • coordToWeightMinusTwo p m
          (fun a ↦ MvPolynomial.eval x (hypergeomSol p q m (l.1 + 1) a)) := by
  let e := singFiberLinearEquiv hn hq hqp hm₀ hmq hamp hx
  refine ⟨e w, singFiberLinearEquiv_spec hn hq hqp hm₀ hmq hamp hx w, fun c hc ↦ ?_⟩
  have hsub : e.symm c = w := Subtype.ext <|
    (singFiberLinearEquiv_symm_coe hn hq hqp hm₀ hmq hamp hx c).trans hc.symm
  exact (congr_arg e hsub).symm.trans (e.apply_symm_apply c) |>.symm

/-- Isomorphism of trivial bundles over $(\mathbb{F}_p^n)^o = \{x \in \mathbb{F}_p^n \mid x \text{
is injective}\}$ between $\mathrm{Sing}\,V[-2] \times (\mathbb{F}_p^n)^o$ and
$\mathbb{F}_p^{n - 1} \times (\mathbb{F}_p^n)^o$, sending $(w, x)$ to $((c_1, \dots, c_{n-1}), x)$
where $w = \sum_{l=1}^{n-1} c_l I^{[l]}(x)$. -/
noncomputable def singTrivialBundleEquiv {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m) :
    singWeightMinusTwoSubspace p m × {x : Fin n → ZMod p // Function.Injective x} ≃
      (Fin (n - 1) → ZMod p) × {x : Fin n → ZMod p // Function.Injective x} where
  toFun p_wx := (singFiberLinearEquiv hn hq hqp hm₀ hmq hamp p_wx.2.2 p_wx.1, p_wx.2)
  invFun p_cx := ((singFiberLinearEquiv hn hq hqp hm₀ hmq hamp p_cx.2.2).symm p_cx.1, p_cx.2)
  left_inv p_wx := Prod.ext (LinearEquiv.symm_apply_apply _ p_wx.1) rfl
  right_inv p_cx := Prod.ext (LinearEquiv.apply_symm_apply _ p_cx.1) rfl

@[simp]
theorem singTrivialBundleEquiv_snd {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m)
    (wx : singWeightMinusTwoSubspace p m × {x : Fin n → ZMod p // Function.Injective x}) :
    (singTrivialBundleEquiv hn hq hqp hm₀ hmq hamp wx).2 = wx.2 := by
  rfl

@[simp]
theorem singTrivialBundleEquiv_symm_snd {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m)
    (cx : (Fin (n - 1) → ZMod p) × {x : Fin n → ZMod p // Function.Injective x}) :
    ((singTrivialBundleEquiv hn hq hqp hm₀ hmq hamp).symm cx).2 = cx.2 := by
  rfl

@[simp]
theorem singTrivialBundleEquiv_fst {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m)
    (w : singWeightMinusTwoSubspace p m)
    (x : {x : Fin n → ZMod p // Function.Injective x}) :
    (singTrivialBundleEquiv hn hq hqp hm₀ hmq hamp (w, x)).1 =
      singFiberLinearEquiv hn hq hqp hm₀ hmq hamp x.2 w := by
  rfl

@[simp]
theorem singTrivialBundleEquiv_symm_fst_coe {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m)
    (c : Fin (n - 1) → ZMod p)
    (x : {x : Fin n → ZMod p // Function.Injective x}) :
    (((singTrivialBundleEquiv hn hq hqp hm₀ hmq hamp).symm (c, x)).1 : sl2TensorSpace p m) =
      ∑ l : Fin (n - 1),
        c l • coordToWeightMinusTwo p m
          (fun a ↦ MvPolynomial.eval x.1 (hypergeomSol p q m (l.1 + 1) a)) := by
  exact singFiberLinearEquiv_symm_coe hn hq hqp hm₀ hmq hamp x.2 c

/-- Fiberwise additivity of `singTrivialBundleEquiv` over each base point
$x \in (\mathbb{F}_p^n)^o$. -/
theorem singTrivialBundleEquiv_fst_add {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m)
    (w₁ w₂ : singWeightMinusTwoSubspace p m)
    (x : {x : Fin n → ZMod p // Function.Injective x}) :
    (singTrivialBundleEquiv hn hq hqp hm₀ hmq hamp (w₁ + w₂, x)).1 =
      (singTrivialBundleEquiv hn hq hqp hm₀ hmq hamp (w₁, x)).1 +
        (singTrivialBundleEquiv hn hq hqp hm₀ hmq hamp (w₂, x)).1 := by
  exact map_add (singFiberLinearEquiv hn hq hqp hm₀ hmq hamp x.2) w₁ w₂

/-- Fiberwise $\mathbb{F}_p$-scalar linearity of `singTrivialBundleEquiv` over each base point
$x \in (\mathbb{F}_p^n)^o$. -/
theorem singTrivialBundleEquiv_fst_smul {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m)
    (r : ZMod p) (w : singWeightMinusTwoSubspace p m)
    (x : {x : Fin n → ZMod p // Function.Injective x}) :
    (singTrivialBundleEquiv hn hq hqp hm₀ hmq hamp (r • w, x)).1 =
      r • (singTrivialBundleEquiv hn hq hqp hm₀ hmq hamp (w, x)).1 := by
  exact map_smul (singFiberLinearEquiv hn hq hqp hm₀ hmq hamp x.2) r w

/-! ### Non-Vacuity Witnesses -/

/-- Whenever $n \le p$, the configuration space $(\mathbb{F}_p^n)^o$ of $n$-tuples in $\mathbb{F}_p$
with pairwise distinct coordinates is nonempty (witnessed by $i \mapsto i \bmod p$). -/
theorem nonempty_distinctCoords {p n : ℕ} (hnp : n ≤ p) :
    Nonempty {x : Fin n → ZMod p // Function.Injective x} := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩⟩
  · have : NeZero p := ⟨by omega⟩
    refine ⟨⟨fun i : Fin n ↦ (i.1 : ZMod p), fun i j hij ↦ ?_⟩⟩
    have hv := congr_arg ZMod.val hij
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.2 hnp),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.2 hnp)] at hv
    exact Fin.ext hv

/-- Joint non-vacuity witness at $n = 3, p = 7, q = 5, m = (1, 3, 3)$ and $x = (0, 1, 2)$
instantiating ample reduction, the $2 \times 2$ $\mathbb{F}_p$-hypergeometric determinant formula,
and unique initial-value expansion of a nonzero vector in $\mathrm{Sing}\,V[-2]$. -/
theorem ample_three_point_nonvacuity :
    let _inst : Fact (Nat.Prime 7) := ⟨by decide⟩
    let m : Fin 3 → ℕ := ![1, 3, 3]
    let x : Fin 3 → ZMod 7 := ![0, 1, 2]
    let hm₀ : ∀ k : Fin 3, 0 < m k := fun k ↦ by fin_cases k <;> decide
    let hmq : ∀ k : Fin 3, m k < 5 := fun k ↦ by fin_cases k <;> decide
    let w : singWeightMinusTwoSubspace 7 m :=
      singBasisVec 7 5 (by decide) (by decide) hm₀ hmq 0
    HasAmpleReduction 7 5 m ∧
      Function.Injective x ∧
      (w : sl2TensorSpace 7 m) ≠ 0 ∧
      (hypergeomCoordMatrix 7 5 m).det ≠ 0 ∧
      (hypergeomCoordMatrix 7 5 m).det =
        C ((-1 : ZMod 7) ^ (3 - 1) *
            ((∏ k : Fin 3, fpGamma 7 ((exponentM 7 5 m k + 1 : ℕ) : ℤ)) /
              fpGamma 7 (((∑ k : Fin 3, exponentM 7 5 m k) - (3 - 1) * 7 + 1 : ℕ) : ℤ))) *
          ∏ i : Fin 3, ∏ j ∈ Finset.univ.filter (i < ·),
            C ((-1 : ZMod 7) ^ exponentM 7 5 m j) *
              (X j - X i) ^ (exponentM 7 5 m i + exponentM 7 5 m j - 7) ∧
      ∃! c : Fin (3 - 1) → ZMod 7,
        w.1 = ∑ l : Fin (3 - 1),
          c l • coordToWeightMinusTwo 7 m
            (fun a ↦ MvPolynomial.eval x (hypergeomSol 7 5 m (l.1 + 1) a)) := by
  intro _inst m x hm₀ hmq w
  have h5 : (5 : ZMod 7) ≠ 0 := by decide
  have hM : exponentM 7 5 m = ![4, 5, 5] := by
    ext k
    fin_cases k <;>
    · symm
      refine exponentM_unique m _ (by decide) ?_
      dsimp [m]; field_simp [h5]; decide
  have hamp : HasAmpleReduction 7 5 m := by
    change (∑ k : Fin 3, exponentM 7 5 m k) / 7 = 3 - 1
    rw [hM]; decide
  have hx : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hw_ne : (w : sl2TensorSpace 7 m) ≠ 0 := by
    let b := singBasis 7 5 (by decide) (by decide) (by decide) hm₀ hmq
    have hb_ne : b 0 ≠ 0 := b.ne_zero 0
    have hw_eq : w = b 0 :=
      (singBasis_apply 7 5 (by decide) (by decide) (by decide) hm₀ hmq 0).symm
    exact fun h0 ↦ hb_ne (hw_eq.symm.trans (Subtype.ext h0))
  exact ⟨hamp, hx, hw_ne,
    det_hypergeomCoordMatrix_ne_zero (by decide) (by decide) (by decide) hm₀ hmq hamp,
    det_hypergeomCoordMatrix_repaired (by decide) (by decide) (by decide) hm₀ hmq hamp,
    existsUnique_sing_eval_comb (by decide) (by decide) (by decide) hm₀ hmq hamp hx w⟩

end Papers.arxiv_2010_11275
end
