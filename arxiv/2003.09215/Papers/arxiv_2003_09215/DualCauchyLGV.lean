module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "Schur Polynomials through Lindström Gessel Viennot Lemma", arXiv:2003.09215 (v1),
https://arxiv.org/abs/2003.09215v1. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2003_09215.DualCauchyGraph
public import Papers.arxiv_2003_09215.DualCauchyMatrix
public import Papers.arxiv_2003_09215.CauchyIdentityLGV
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import PaperLib.Combinatorics.SymmetricFunction.PartialSchur
import PaperLib.Combinatorics.Young.BetaSet
import Mathlib.Algebra.MvPolynomial.CommRing
import Papers.arxiv_2003_09215.Vandermonde
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Dual Cauchy Identity via the Lindström–Gessel–Viennot Lemma (`arXiv:2003.09215`)

Formalization of Section 5 (Remarks, *Dual Cauchy identity*, lines 272–303) of Rui Xiong,
*Schur Polynomials through Lindström Gessel Viennot Lemma* (`arXiv:2003.09215v1`,
`SchurPolynomialsThroughLGVLemma.tex`).

## Main declarations

* `dcPerm`, `finSumFinEquiv_dcPerm_inl`, `finSumFinEquiv_dcPerm_inr`: canonical permutation
  `Equiv.Perm (Fin n ⊕ Fin m)` indexing the non-intersecting `(n + m)`-path tuples on
  `dualCauchyCutoffDigraph n m` by Young diagrams `μ ⊆ n × m`.
* `det_dualCauchyStarMatrix_eq_vandermonde_mul_sum_schur`: LGV evaluation of
  `(-1)^(m * n) * det(dualCauchyStarMatrix x y)` as
  `(∏_{i < j} (x_i - x_j)) * (∏_{i < j} (y_i - y_j)) * ∑_{μ ⊆ n × m} s_μ(x) s_{μ'}(y)`.
* `dualCauchy_prod_one_add_eq_sum_youngDiagram`: Young-diagram form of the dual Cauchy identity
  `∏_{i, j} (1 + x_i y_j) = ∑_{μ ⊆ n × m} s_μ(x) s_{μ'}(y)` over any `[CommRing R]`.
* `dualCauchy_prod_one_add_eq_sum_schur`: general `[Fintype σ] [Fintype τ] [CommSemiring R]`
  `[CommSemiring S] [Algebra R S]` partition form of the dual Cauchy identity proved directly
  from the LGV theorem.
* `dualCauchyLGV_witness_fin_two`: concrete `ℚ` non-vacuity witness on `Fin 2 × Fin 1` and
  `Fin 2 × Fin 2`.

## Formalization Notes

* In `SchurPolynomialsThroughLGVLemma.tex` (`arXiv:2003.09215v1`),
  lines 280–296 omit the factor `(-1)^{m n}` on `det(*)` and miswrite `(-y_n)^{m+n-1}` in the
  bottom-right corner of `(*)`, alongside the graph-index/orientation issues recorded in
  `DualCauchyGraph.lean` and `Errata.lean`.
-/

public section

namespace Papers.arxiv_2003_09215

open Finset

section DualCauchyLGVProof

private def dcCutoffSourceFin (n m : ℕ) (k : Fin (n + m)) :
    ↥(dualCauchyBox n m : Set (ℤ × ℤ)) :=
  dcCutoffSource n m (finSumFinEquiv.symm k)

private def dcCutoffTargetFin (n m : ℕ) (k : Fin (n + m)) :
    ↥(dualCauchyBox n m : Set (ℤ × ℤ)) :=
  dcCutoffTarget n m (finSumFinEquiv.symm k)

private lemma dcCutoffSourceFin_inl (n m : ℕ) (i : Fin n) :
    (dcCutoffSourceFin n m (finSumFinEquiv (.inl i))).1 = (1, (i : ℤ) + 1) := by
  change (dcCutoffSource n m (finSumFinEquiv.symm (finSumFinEquiv (.inl i)))).1 = _
  rw [Equiv.symm_apply_apply, dcCutoffSource_coe, dcSource_inl]

private lemma dcCutoffSourceFin_inr (n m : ℕ) (j : Fin m) :
    (dcCutoffSourceFin n m (finSumFinEquiv (.inr j))).1 = ((m : ℤ) + n, (n : ℤ) + m + 1 - j) := by
  change (dcCutoffSource n m (finSumFinEquiv.symm (finSumFinEquiv (.inr j)))).1 = _
  rw [Equiv.symm_apply_apply, dcCutoffSource_coe, dcSource_inr]

private lemma dcCutoffTargetFin_coe (n m : ℕ) (r : Fin (n + m)) :
    (dcCutoffTargetFin n m r).1 = ((m : ℤ) + n - (r : ℕ), (n : ℤ) + 1) := by
  change (dcCutoffTarget n m (finSumFinEquiv.symm r)).1 = _
  rw [dcCutoffTarget_coe, dcTarget_def, Equiv.apply_symm_apply]

private def dcWalkCast {V : Type*} {Q : V → V → Type*} {a b a' b' : V}
    (ha : a = a') (hb : b = b') (p : TauCeti.ArrowWalk Q a b) :
    TauCeti.ArrowWalk Q a' b' := by
  subst ha; subst hb; exact p

private lemma pathWeight_dcWalkCast {V R : Type*} {Q : V → V → Type*} [Monoid R]
    (w : ∀ x y, Q x y → R) {a b a' b' : V} (ha : a = a') (hb : b = b')
    (p : TauCeti.ArrowWalk Q a b) :
    TauCeti.pathWeight w (dcWalkCast ha hb p) = TauCeti.pathWeight w p := by
  subst ha; subst hb; rfl

private lemma areVertexDisjoint_dcWalkCast_left {V : Type*} {Q : V → V → Type*}
    {a₁ b₁ a₁' b₁' a₂ b₂ : V} (ha₁ : a₁ = a₁') (hb₁ : b₁ = b₁')
    (p₁ : TauCeti.ArrowWalk Q a₁ b₁) (p₂ : TauCeti.ArrowWalk Q a₂ b₂) :
    TauCeti.AreVertexDisjoint (dcWalkCast ha₁ hb₁ p₁) p₂ ↔
      TauCeti.AreVertexDisjoint p₁ p₂ := by
  subst ha₁; subst hb₁; rfl

private lemma areVertexDisjoint_dcWalkCast_right {V : Type*} {Q : V → V → Type*}
    {a₁ b₁ a₂ b₂ a₂' b₂' : V} (ha₂ : a₂ = a₂') (hb₂ : b₂ = b₂')
    (p₁ : TauCeti.ArrowWalk Q a₁ b₁) (p₂ : TauCeti.ArrowWalk Q a₂ b₂) :
    TauCeti.AreVertexDisjoint p₁ (dcWalkCast ha₂ hb₂ p₂) ↔
      TauCeti.AreVertexDisjoint p₁ p₂ := by
  subst ha₂; subst hb₂; rfl

private def dcPermLeft (n m : ℕ) (μ : YoungDiagram) (hrow : μ.rowLen 0 ≤ m) (i : Fin n) :
    Fin (n + m) :=
  ⟨m + n - 1 - μ.betaNumber n i, by
    have hi := i.isLt
    have hr := (μ.rowLen_anti 0 i (Nat.zero_le _)).trans hrow
    rw [YoungDiagram.betaNumber_def]
    omega⟩

private def dcPermRight (n m : ℕ) (μ : YoungDiagram) (hcol : μ.colLen 0 ≤ n) (j : Fin m) :
    Fin (n + m) :=
  ⟨μ.transpose.betaNumber m j, by
    have hj := j.isLt
    have hr : μ.transpose.rowLen j ≤ n := by
      rw [YoungDiagram.rowLen_transpose]
      exact (μ.colLen_anti 0 j (Nat.zero_le _)).trans hcol
    rw [YoungDiagram.betaNumber_def]
    omega⟩

private lemma dcPermLeft_strictMono {n m : ℕ} (μ : YoungDiagram) (hrow : μ.rowLen 0 ≤ m) :
    StrictMono (dcPermLeft n m μ hrow) := fun i₁ i₂ hi ↦ by
  have h1 := i₁.isLt; have h2 := i₂.isLt
  have hr1 := (μ.rowLen_anti 0 i₁ (Nat.zero_le _)).trans hrow
  have hr2 := (μ.rowLen_anti 0 i₂ (Nat.zero_le _)).trans hrow
  have hbeta : μ.betaNumber n i₂ < μ.betaNumber n i₁ := μ.strictAnti_betaNumber n hi
  change m + n - 1 - μ.betaNumber n i₁ < m + n - 1 - μ.betaNumber n i₂
  have hb1 : μ.betaNumber n i₁ ≤ m + n - 1 := by rw [YoungDiagram.betaNumber_def]; omega
  have hb2 : μ.betaNumber n i₂ ≤ m + n - 1 := by rw [YoungDiagram.betaNumber_def]; omega
  omega

private lemma dcPermRight_strictAnti {n m : ℕ} (μ : YoungDiagram) (hcol : μ.colLen 0 ≤ n) :
    StrictAnti (dcPermRight n m μ hcol) := fun _ _ hj ↦
  μ.transpose.strictAnti_betaNumber m hj

private lemma dcPermLeft_ne_dcPermRight {n m : ℕ} (μ : YoungDiagram)
    (hcol : μ.colLen 0 ≤ n) (hrow : μ.rowLen 0 ≤ m) (i : Fin n) (j : Fin m) :
    dcPermLeft n m μ hrow i ≠ dcPermRight n m μ hcol j := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [dcPermLeft, dcPermRight] at hv
  rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def, YoungDiagram.rowLen_transpose] at hv
  have hi := i.isLt; have hj := j.isLt
  have h1 := (μ.rowLen_anti 0 i (Nat.zero_le _)).trans hrow
  have h2 := (μ.colLen_anti 0 j (Nat.zero_le _)).trans hcol
  exact μ.rowLen_add_colLen_ne_add_add_one i j (by omega)

private noncomputable def dcTargetEquiv (n m : ℕ) (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ m) : Fin n ⊕ Fin m ≃ Fin (n + m) := by
  refine Equiv.ofBijective (Sum.elim (dcPermLeft n m μ hμ.2) (dcPermRight n m μ hμ.1)) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  rintro (i₁ | j₁) (i₂ | j₂) h
  · exact congrArg Sum.inl ((dcPermLeft_strictMono μ hμ.2).injective h)
  · exact absurd h (dcPermLeft_ne_dcPermRight μ hμ.1 hμ.2 i₁ j₂)
  · exact absurd h.symm (dcPermLeft_ne_dcPermRight μ hμ.1 hμ.2 i₂ j₁)
  · exact congrArg Sum.inr ((dcPermRight_strictAnti μ hμ.1).injective h)

/-- Canonical admissible permutation `dcPerm n m μ : Equiv.Perm (Fin n ⊕ Fin m)` associated to a
Young diagram `μ ⊆ n × m`. -/
noncomputable def dcPerm (n m : ℕ) (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ m) : Equiv.Perm (Fin n ⊕ Fin m) :=
  (dcTargetEquiv n m μ hμ).trans finSumFinEquiv.symm

@[simp, grind =]
theorem finSumFinEquiv_dcPerm_inl {n m : ℕ} (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ m) (i : Fin n) :
    (finSumFinEquiv (dcPerm n m μ hμ (.inl i)) : ℕ) = m + n - 1 - μ.betaNumber n i := by
  simp [dcPerm, dcTargetEquiv, dcPermLeft]

@[simp, grind =]
theorem finSumFinEquiv_dcPerm_inr {n m : ℕ} (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ m) (j : Fin m) :
    (finSumFinEquiv (dcPerm n m μ hμ (.inr j)) : ℕ) = μ.transpose.betaNumber m j := by
  simp [dcPerm, dcTargetEquiv, dcPermRight]

private noncomputable def dcPermFin (n m : ℕ) (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ m) : Equiv.Perm (Fin (n + m)) :=
  finSumFinEquiv.permCongr (dcPerm n m μ hμ)

private lemma dcPermFin_inl {n m : ℕ} (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ m) (i : Fin n) :
    dcPermFin n m μ hμ (finSumFinEquiv (.inl i)) = finSumFinEquiv (dcPerm n m μ hμ (.inl i)) := by
  simp [dcPermFin, Equiv.permCongr_apply]

private lemma dcPermFin_inr {n m : ℕ} (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ m) (j : Fin m) :
    dcPermFin n m μ hμ (finSumFinEquiv (.inr j)) = finSumFinEquiv (dcPerm n m μ hμ (.inr j)) := by
  simp [dcPermFin, Equiv.permCongr_apply]

private lemma dcPermFin_injective {n m : ℕ} {μ₁ μ₂ : YoungDiagram}
    (h₁ : μ₁.colLen 0 ≤ n ∧ μ₁.rowLen 0 ≤ m) (h₂ : μ₂.colLen 0 ≤ n ∧ μ₂.rowLen 0 ≤ m)
    (h : dcPermFin n m μ₁ h₁ = dcPermFin n m μ₂ h₂) : μ₁ = μ₂ := by
  refine YoungDiagram.eq_of_betaNumber_eq h₁.1 h₂.1 fun i hi ↦ ?_
  have hv := congrArg (fun σ ↦ (σ (finSumFinEquiv (.inl ⟨i, hi⟩)) : ℕ)) h
  simp only [dcPermFin_inl, finSumFinEquiv_dcPerm_inl] at hv
  have hb1 : μ₁.betaNumber n i ≤ m + n - 1 := by
    have := (μ₁.rowLen_anti 0 i (Nat.zero_le _)).trans h₁.2
    rw [YoungDiagram.betaNumber_def]; omega
  have hb2 : μ₂.betaNumber n i ≤ m + n - 1 := by
    have := (μ₂.rowLen_anti 0 i (Nat.zero_le _)).trans h₂.2
    rw [YoungDiagram.betaNumber_def]; omega
  omega

private lemma sign_dcPermFin {n m : ℕ} (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ m) :
    Equiv.Perm.sign (dcPermFin n m μ hμ) = (-1 : ℤˣ) ^ (m * n + m.choose 2 + μ.card) := by
  let revR : Equiv.Perm (Fin n ⊕ Fin m) := Equiv.sumCongr (Equiv.refl (Fin n)) Fin.revPerm
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) := revR.trans (dcTargetEquiv n m μ hμ)
  have hl : StrictMono (e ∘ Sum.inl) := dcPermLeft_strictMono μ hμ.2
  have hr : StrictMono (e ∘ Sum.inr) := fun j₁ j₂ hj ↦
    dcPermRight_strictAnti μ hμ.1 (Fin.rev_lt_rev.mpr hj)
  have hconj :
      dcPermFin n m μ hμ =
        (finSumFinEquiv.symm.trans e) * (finSumFinEquiv.permCongr revR) := by
    ext x
    simp only [dcPermFin, dcPerm, revR, e, Equiv.Perm.mul_apply, Equiv.permCongr_apply,
      Equiv.trans_apply, Equiv.symm_apply_apply]
    cases finSumFinEquiv.symm x with
    | inl i => simp
    | inr j => simp
  have hsign_rev : Equiv.Perm.sign (finSumFinEquiv.permCongr revR) = (-1 : ℤˣ) ^ m.choose 2 := by
    rw [Equiv.Perm.sign_permCongr]
    simp [revR, Fin.sign_revPerm]
  have hsign_e : Equiv.Perm.sign (finSumFinEquiv.symm.trans e) =
      (-1 : ℤˣ) ^ (∑ i : Fin n, (e (.inl i) : ℕ) + ∑ i : Fin n, (i : ℕ)) :=
    TauCeti.sign_shuffle rfl e hl hr
  have hrev_sum : ∑ i : Fin n, (n - 1 - (i : ℕ)) = ∑ i : Fin n, (i : ℕ) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
    have hi := i.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hsum_beta := YoungDiagram.sum_betaNumber μ hμ.1
  rw [hrev_sum] at hsum_beta
  have hadd_sum :
      (∑ i : Fin n, (e (.inl i) : ℕ)) + ∑ i : Fin n, μ.betaNumber n i = n * (m + n - 1) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i : Fin n, ((e (.inl i) : ℕ) + μ.betaNumber n i)
        = ∑ i : Fin n, (m + n - 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hi := i.isLt
            have hr' := (μ.rowLen_anti 0 i (Nat.zero_le _)).trans hμ.2
            change m + n - 1 - μ.betaNumber n i + μ.betaNumber n i = m + n - 1
            rw [YoungDiagram.betaNumber_def]; omega
      _ = n * (m + n - 1) := by simp [Finset.sum_const]
  have hpar : (∑ i : Fin n, (e (.inl i) : ℕ) + ∑ i : Fin n, (i : ℕ)) + μ.card =
      m * n + 2 * ∑ i : Fin n, (i : ℕ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · have hcard0 : μ.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        rintro ⟨i, j⟩ h
        rw [YoungDiagram.mem_cells] at h
        exact absurd ((YoungDiagram.mem_iff_lt_colLen.mp h).trans_le
          ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ.1)) (Nat.not_lt_zero _)
      simp [hcard0]
    · have hmn : n * (m + n - 1) = m * n + n * (n - 1) := by
        rw [show m + n - 1 = m + (n - 1) by omega, Nat.mul_add, Nat.mul_comm n m]
      have htri : ∑ i : Fin n, (i : ℕ) = n.choose 2 := by
        rw [← hrev_sum]
        simp_rw [← Fin.card_Ioi]
        exact sum_card_Ioi_fin_dual n
      have h2t : 2 * ∑ i : Fin n, (i : ℕ) = n * (n - 1) := by
        rw [htri, Nat.choose_two_right]
        rcases Nat.even_mul_pred_self n with ⟨t, ht⟩
        omega
      omega
  have hneg_e : (-1 : ℤˣ) ^ (∑ i : Fin n, (e (.inl i) : ℕ) + ∑ i : Fin n, (i : ℕ)) =
      (-1 : ℤˣ) ^ (m * n + μ.card) := by
    have hmul :
        (-1 : ℤˣ) ^ (∑ i : Fin n, (e (.inl i) : ℕ) + ∑ i : Fin n, (i : ℕ)) * (-1 : ℤˣ) ^ μ.card =
          (-1 : ℤˣ) ^ (m * n) := by
      rw [← pow_add, hpar, pow_add, pow_mul (-1 : ℤˣ) 2 _,
        show (-1 : ℤˣ) ^ 2 = 1 from rfl, one_pow, mul_one]
    calc (-1 : ℤˣ) ^ (∑ i : Fin n, (e (.inl i) : ℕ) + ∑ i : Fin n, (i : ℕ))
        = ((-1 : ℤˣ) ^ (∑ i : Fin n, (e (.inl i) : ℕ) + ∑ i : Fin n, (i : ℕ)) *
            (-1 : ℤˣ) ^ μ.card) * (-1 : ℤˣ) ^ μ.card := by
            rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 from rfl,
              one_pow, mul_one]
      _ = (-1 : ℤˣ) ^ (m * n) * (-1 : ℤˣ) ^ μ.card := by rw [hmul]
      _ = (-1 : ℤˣ) ^ (m * n + μ.card) := (pow_add _ _ _).symm
  rw [hconj, Equiv.Perm.sign_mul, hsign_e, hsign_rev, hneg_e, ← pow_add]
  ring_nf

private lemma eq_of_strictAnti_image_eq {m : ℕ} {α : Type*} [LinearOrder α] {f g : Fin m → α}
    (hf : StrictAnti f) (hg : StrictAnti g) (him : Finset.univ.image f = Finset.univ.image g) :
    f = g := by
  ext j
  have hcard : ∀ {h : Fin m → α}, StrictAnti h →
      (Finset.univ.image h).filter (h j < ·) =
        (Finset.univ.filter (· < j)).image h := fun {h} hh ↦ by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, rfl⟩, hlt⟩
      refine ⟨x, ?_, rfl⟩
      by_contra hle
      exact hlt.not_ge (hh.antitone (not_lt.mp hle))
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, hh hx⟩
  have hfilt : (Finset.univ.filter (· < j) : Finset (Fin m)) = Finset.Iio j :=
    Finset.ext fun _ ↦ by simp
  have hcf : ((Finset.univ.image f).filter (f j < ·)).card = j.1 := by
    rw [hcard hf, Finset.card_image_of_injective _ hf.injective, hfilt, Fin.card_Iio]
  have hcg : ((Finset.univ.image g).filter (g j < ·)).card = j.1 := by
    rw [hcard hg, Finset.card_image_of_injective _ hg.injective, hfilt, Fin.card_Iio]
  rcases lt_trichotomy (f j) (g j) with hlt | heq | hgt
  · exfalso
    have hss : (Finset.univ.image g).filter (g j < ·) ⊂
        (Finset.univ.image f).filter (f j < ·) := by
      refine ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
      · rw [him]
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, hlt.trans hy.2⟩
      · have hmem : g j ∈ (Finset.univ.image f).filter (f j < ·) := by
          rw [him]
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hlt⟩
        exact (lt_irrefl (g j)) (Finset.mem_filter.mp (hsub hmem)).2
    have hc := Finset.card_lt_card hss
    omega
  · exact heq
  · exfalso
    have hss : (Finset.univ.image f).filter (f j < ·) ⊂
        (Finset.univ.image g).filter (g j < ·) := by
      refine ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
      · rw [← him]
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, hgt.trans hy.2⟩
      · have hmem : f j ∈ (Finset.univ.image g).filter (g j < ·) := by
          rw [← him]
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hgt⟩
        exact (lt_irrefl (f j)) (Finset.mem_filter.mp (hsub hmem)).2
    have hc := Finset.card_lt_card hss
    omega

private lemma exists_boundedYoungDiagram_of_isNonIntersecting {n m : ℕ}
    (σ : Equiv.Perm (Fin (n + m)))
    (P : TauCeti.PathTuple (dualCauchyCutoffDigraph n m).AdjHom
      (dcCutoffSourceFin n m) (dcCutoffTargetFin n m) σ)
    (hP : TauCeti.IsNonIntersecting P) :
    ∃ μ ∈ boundedYoungDiagrams n m,
      ∃ hμ : μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ m, σ = dcPermFin n m μ hμ := by
  let k : Fin n ⊕ Fin m → ℕ := fun c ↦ (σ (finSumFinEquiv c) : ℕ)
  have hl : StrictMono (fun i : Fin n ↦ k (.inl i)) := fun i₁ i₂ hi ↦ by
    have hu₁ : (dcCutoffSourceFin n m (finSumFinEquiv (.inl i₁))).1.2 ≤ n := by
      have := i₁.isLt; rw [dcCutoffSourceFin_inl]; omega
    have hu₂ : (dcCutoffSourceFin n m (finSumFinEquiv (.inl i₂))).1.2 ≤ n := by
      have := i₂.isLt; rw [dcCutoffSourceFin_inl]; omega
    have hv₁ : (dcCutoffTargetFin n m (σ (finSumFinEquiv (.inl i₁)))).1.2 = (n : ℤ) + 1 := rfl
    have hv₂ : (dcCutoffTargetFin n m (σ (finSumFinEquiv (.inl i₂)))).1.2 = (n : ℤ) + 1 := rfl
    have hvne : dcCutoffTargetFin n m (σ (finSumFinEquiv (.inl i₁))) ≠
        dcCutoffTargetFin n m (σ (finSumFinEquiv (.inl i₂))) := fun h ↦ by
      have h0 : finSumFinEquiv.symm (σ (finSumFinEquiv (.inl i₁))) =
          finSumFinEquiv.symm (σ (finSumFinEquiv (.inl i₂))) :=
        dcTarget_injective (congrArg Subtype.val h)
      exact hi.ne (Sum.inl.inj (finSumFinEquiv.injective
        (σ.injective (finSumFinEquiv.symm.injective h0))))
    have hdisj : TauCeti.AreVertexDisjoint
        (dcLowerWalkEquiv hu₁ hv₁ (P (finSumFinEquiv (.inl i₁))))
        (dcLowerWalkEquiv hu₂ hv₂ (P (finSumFinEquiv (.inl i₂)))) :=
      (areVertexDisjoint_dcLowerWalkEquiv_iff hu₁ hv₁ hu₂ hv₂ hvne
        (P (finSumFinEquiv (.inl i₁))) (P (finSumFinEquiv (.inl i₂)))).mpr
        (hP (fun h ↦ hi.ne (Sum.inl.inj (finSumFinEquiv.injective h))))
    by_contra hle
    have hle' : k (.inl i₂) ≤ k (.inl i₁) := not_lt.mp hle
    have hi1 := i₁.isLt; have hi2 := i₂.isLt
    have hk1 := (σ (finSumFinEquiv (.inl i₁))).isLt
    have hk2 := (σ (finSumFinEquiv (.inl i₂))).isLt
    refine not_areVertexDisjoint_of_cross_left_top
      (dcLowerWalkEquiv hu₁ hv₁ (P (finSumFinEquiv (.inl i₁))))
      (dcLowerWalkEquiv hu₂ hv₂ (P (finSumFinEquiv (.inl i₂))))
      (by rw [dcCutoffSourceFin_inl, dcCutoffSourceFin_inl])
      (by rw [dcCutoffSourceFin_inl, dcCutoffSourceFin_inl]; dsimp; omega)
      (by rw [dcCutoffTargetFin_coe, dcCutoffTargetFin_coe]; dsimp only [k] at hle' ⊢; omega)
      rfl
      (by
        rw [dcCutoffSourceFin_inl, dcCutoffTargetFin_coe]
        dsimp only [k] at hle' ⊢
        omega) hdisj
  have hr : StrictAnti (fun j : Fin m ↦ k (.inr j)) := fun j₁ j₂ hj ↦ by
    have hu₁ : (n : ℤ) + 2 ≤ (dcCutoffSourceFin n m (finSumFinEquiv (.inr j₁))).1.2 := by
      have := j₁.isLt; rw [dcCutoffSourceFin_inr]; omega
    have hu₂ : (n : ℤ) + 2 ≤ (dcCutoffSourceFin n m (finSumFinEquiv (.inr j₂))).1.2 := by
      have := j₂.isLt; rw [dcCutoffSourceFin_inr]; omega
    have hv₁ : (dcCutoffTargetFin n m (σ (finSumFinEquiv (.inr j₁)))).1.2 = (n : ℤ) + 1 := rfl
    have hv₂ : (dcCutoffTargetFin n m (σ (finSumFinEquiv (.inr j₂)))).1.2 = (n : ℤ) + 1 := rfl
    have hvne : dcCutoffTargetFin n m (σ (finSumFinEquiv (.inr j₁))) ≠
        dcCutoffTargetFin n m (σ (finSumFinEquiv (.inr j₂))) := fun h ↦ by
      have h0 : finSumFinEquiv.symm (σ (finSumFinEquiv (.inr j₁))) =
          finSumFinEquiv.symm (σ (finSumFinEquiv (.inr j₂))) :=
        dcTarget_injective (congrArg Subtype.val h)
      exact hj.ne (Sum.inr.inj (finSumFinEquiv.injective
        (σ.injective (finSumFinEquiv.symm.injective h0))))
    have hdisj : TauCeti.AreVertexDisjoint
        (dcUpperWalkEquiv hu₁ hv₁ (P (finSumFinEquiv (.inr j₁))))
        (dcUpperWalkEquiv hu₂ hv₂ (P (finSumFinEquiv (.inr j₂)))) :=
      (areVertexDisjoint_dcUpperWalkEquiv_iff hu₁ hv₁ hu₂ hv₂ hvne
        (P (finSumFinEquiv (.inr j₁))) (P (finSumFinEquiv (.inr j₂)))).mpr
        (hP (fun h ↦ hj.ne (Sum.inr.inj (finSumFinEquiv.injective h))))
    by_contra hle
    have hle' : k (.inr j₁) ≤ k (.inr j₂) := not_lt.mp hle
    have hj1 := j₁.isLt; have hj2 := j₂.isLt
    have hk1 := (σ (finSumFinEquiv (.inr j₁))).isLt
    have hk2 := (σ (finSumFinEquiv (.inr j₂))).isLt
    refine not_areVertexDisjoint_of_cross_left_top
      (dcUpperWalkEquiv hu₁ hv₁ (P (finSumFinEquiv (.inr j₁))))
      (dcUpperWalkEquiv hu₂ hv₂ (P (finSumFinEquiv (.inr j₂))))
      (by rw [dcCutoffSourceFin_inr, dcCutoffSourceFin_inr, reflUpper_apply, reflUpper_apply])
      (by
        rw [dcCutoffSourceFin_inr, dcCutoffSourceFin_inr, reflUpper_apply, reflUpper_apply]
        dsimp
        omega)
      (by
        rw [dcCutoffTargetFin_coe, dcCutoffTargetFin_coe, reflUpper_apply, reflUpper_apply]
        dsimp only [k] at hle' ⊢
        omega)
      (by rw [dcCutoffTargetFin_coe, dcCutoffTargetFin_coe, reflUpper_apply, reflUpper_apply])
      (by
        rw [dcCutoffSourceFin_inr, dcCutoffTargetFin_coe, reflUpper_apply, reflUpper_apply]
        dsimp only [k] at hle' ⊢
        omega) hdisj
  let z : Fin n ↪o Fin (n + m) :=
    OrderEmbedding.ofStrictMono
      (fun i : Fin n ↦ ⟨m + n - 1 - k (.inl i.rev), by
        have hi := i.isLt; have hk := (σ (finSumFinEquiv (.inl i.rev))).isLt; omega⟩)
      (fun i₁ i₂ hi ↦ by
        have hk1 : k (.inl i₁.rev) < n + m := (σ (finSumFinEquiv (.inl i₁.rev))).isLt
        have hk2 : k (.inl i₂.rev) < n + m := (σ (finSumFinEquiv (.inl i₂.rev))).isLt
        have hlt : k (.inl i₂.rev) < k (.inl i₁.rev) := hl (Fin.rev_lt_rev.mpr hi)
        change m + n - 1 - k (.inl i₁.rev) < m + n - 1 - k (.inl i₂.rev)
        omega)
  let μ : YoungDiagram := YoungDiagram.ofOrderEmb z
  have hcol : μ.colLen 0 ≤ n := YoungDiagram.colLen_ofOrderEmb_le z
  have hrow : μ.rowLen 0 ≤ m := by
    change (YoungDiagram.ofOrderEmb z).rowLen 0 ≤ m
    have := YoungDiagram.rowLen_ofOrderEmb_le z
    omega
  have hμ : μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ m := ⟨hcol, hrow⟩
  refine ⟨μ, mem_boundedYoungDiagrams.mpr hμ, hμ, ?_⟩
  have h_inl : ∀ i : Fin n,
      σ (finSumFinEquiv (.inl i)) = dcPermFin n m μ hμ (finSumFinEquiv (.inl i)) := fun i ↦ by
    apply Fin.ext
    have hbeta := YoungDiagram.betaNumber_ofOrderEmb z i
    have hki : k (.inl i) < n + m := (σ (finSumFinEquiv (.inl i))).isLt
    change μ.betaNumber n i = m + n - 1 - k (.inl i.rev.rev) at hbeta
    rw [Fin.rev_rev] at hbeta
    rw [dcPermFin_inl, finSumFinEquiv_dcPerm_inl, hbeta]
    change k (.inl i) = m + n - 1 - (m + n - 1 - k (.inl i))
    omega
  have him_inr :
      Finset.univ.image (fun j : Fin m ↦ σ (finSumFinEquiv (.inr j))) =
        Finset.univ.image (fun j : Fin m ↦ dcPermFin n m μ hμ (finSumFinEquiv (.inr j))) := by
    ext x
    have him_eq : ∀ (τ : Equiv.Perm (Fin (n + m))),
        x ∈ Finset.univ.image (fun j : Fin m ↦ τ (finSumFinEquiv (.inr j))) ↔
          x ∉ Finset.univ.image (fun i : Fin n ↦ τ (finSumFinEquiv (.inl i))) := fun τ ↦ by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩ ⟨i, hi⟩
        have heq := finSumFinEquiv.injective (τ.injective (hj.trans hi.symm))
        cases heq
      · intro hnot
        cases hτ : finSumFinEquiv.symm (τ.symm x) with
        | inl i =>
          exfalso
          apply hnot
          refine ⟨i, ?_⟩
          have := congrArg finSumFinEquiv hτ
          rw [Equiv.apply_symm_apply] at this
          rw [← this, Equiv.apply_symm_apply]
        | inr j =>
          refine ⟨j, ?_⟩
          have := congrArg finSumFinEquiv hτ
          rw [Equiv.apply_symm_apply] at this
          rw [← this, Equiv.apply_symm_apply]
    rw [him_eq σ, him_eq (dcPermFin n m μ hμ)]
    have hinl_im :
        Finset.univ.image (fun i : Fin n ↦ σ (finSumFinEquiv (.inl i))) =
          Finset.univ.image (fun i : Fin n ↦ dcPermFin n m μ hμ (finSumFinEquiv (.inl i))) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (h_inl i).symm.trans hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, (h_inl i).trans hi⟩⟩
    rw [hinl_im]
  have h_inr_fn :=
    eq_of_strictAnti_image_eq
      (f := fun j : Fin m ↦ σ (finSumFinEquiv (.inr j)))
      (g := fun j : Fin m ↦ dcPermFin n m μ hμ (finSumFinEquiv (.inr j)))
      (fun j₁ j₂ hj ↦ hr hj)
      (fun j₁ j₂ hj ↦ by
        simp only [Fin.lt_def, dcPermFin_inr, finSumFinEquiv_dcPerm_inr]
        exact μ.transpose.strictAnti_betaNumber m hj)
      him_inr
  refine Equiv.ext fun r ↦ ?_
  obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective r
  cases c with
  | inl i => exact h_inl i
  | inr j => exact congrFun h_inr_fn j

private lemma sum_nonIntersecting_dcPermFin_eq_det_mul_det {R : Type*} [CommRing R] {n m : ℕ}
    (x y : ℤ → R) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ m) :
    (∑ P ∈ TauCeti.nonIntersectingFinset
        (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_dualCauchyCutoffDigraph n m))
        (dcCutoffSourceFin n m) (dcCutoffTargetFin n m) (dcPermFin n m μ hμ),
      TauCeti.pathTupleWeight (fun a b _ ↦ dualCauchyWeight n m x y a.1 b.1) P) =
      (Matrix.of fun i j : Fin n ↦
          latticePathWeightSum (mainWeight x) (1, (i : ℤ) + 1)
            (1 + (μ.betaNumber n j : ℤ), (n : ℤ))).det *
        (Matrix.of fun j r : Fin m ↦
          latticePathWeightSum (mainWeight (-y)) (1, (j : ℤ) + 1)
            (1 + (μ.transpose.betaNumber m r : ℤ), (m : ℤ))).det := by
  classical
  let bLow : ℤ × ℤ := ((m : ℤ) + n, (n : ℤ))
  let bUp : ℤ × ℤ := ((m : ℤ) + n, (m : ℤ))
  let sLow : Fin n → ℤ × ℤ := fun i ↦ (1, (i : ℤ) + 1)
  let tLow : Fin n → ℤ × ℤ := fun i ↦ (1 + (μ.betaNumber n i : ℤ), (n : ℤ))
  let sUp : Fin m → ℤ × ℤ := fun j ↦ (1, (j : ℤ) + 1)
  let tUp : Fin m → ℤ × ℤ := fun j ↦ (1 + (μ.transpose.betaNumber m j : ℤ), (m : ℤ))
  have hsLow : ∀ i : Fin n, sLow i ∈ latticeBox (1, 1) bLow := fun i ↦ by
    have hi := i.isLt; rw [mem_latticeBox]; dsimp only [sLow, bLow]; omega
  have htLow : ∀ i : Fin n, tLow i ∈ latticeBox (1, 1) bLow := fun i ↦ by
    have hi := i.isLt
    have hr := (μ.rowLen_anti 0 i (Nat.zero_le _)).trans hμ.2
    dsimp only [tLow, bLow]
    rw [mem_latticeBox, YoungDiagram.betaNumber_def]
    omega
  have hsUp : ∀ j : Fin m, sUp j ∈ latticeBox (1, 1) bUp := fun j ↦ by
    have hj := j.isLt; rw [mem_latticeBox]; dsimp only [sUp, bUp]; omega
  have htUp : ∀ j : Fin m, tUp j ∈ latticeBox (1, 1) bUp := fun j ↦ by
    have hj := j.isLt
    have hc := (μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ.1
    dsimp only [tUp, bUp]
    rw [mem_latticeBox, YoungDiagram.betaNumber_def, YoungDiagram.rowLen_transpose]
    omega
  let hsLow' : Fin n → ↥(latticeBox (1, 1) bLow : Set (ℤ × ℤ)) := fun i ↦ ⟨sLow i, hsLow i⟩
  let htLow' : Fin n → ↥(latticeBox (1, 1) bLow : Set (ℤ × ℤ)) := fun i ↦ ⟨tLow i, htLow i⟩
  let hsUp' : Fin m → ↥(latticeBox (1, 1) bUp : Set (ℤ × ℤ)) := fun j ↦ ⟨sUp j, hsUp j⟩
  let htUp' : Fin m → ↥(latticeBox (1, 1) bUp : Set (ℤ × ℤ)) := fun j ↦ ⟨tUp j, htUp j⟩
  have hordLow : ∀ τ : Equiv.Perm (Fin n), τ ≠ 1 →
      ∀ Q : TauCeti.PathTuple (latticeBoxDigraph (1, 1) bLow).AdjHom hsLow' htLow' τ,
        ¬ TauCeti.IsNonIntersecting Q := fun τ hτ Q hQ ↦ by
    have hex : ∃ i₁ i₂ : Fin n, i₁ < i₂ ∧ τ i₂ < τ i₁ := by
      by_contra hall; push Not at hall
      have hmon : Monotone τ := fun a b hab ↦
        hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (hall a b)
      have hs := hmon.strictMono_of_injective τ.injective
      have hsum : ∑ i : Fin n, (τ i : ℕ) = ∑ i : Fin n, (i : ℕ) :=
        Fintype.sum_equiv τ _ _ fun _ ↦ rfl
      have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun i : Fin n ↦ (i : ℕ)) (g := fun i : Fin n ↦ (τ i : ℕ))
        fun i _ ↦ Fin.le_def.mp (hs.id_le i)).mp hsum.symm
      exact hτ (Equiv.ext fun i ↦ Fin.ext (heq i (Finset.mem_univ i)).symm)
    obtain ⟨i₁, i₂, hi, hinv⟩ := hex
    let q₁ := (latticeWalkEquivBox (1, 1) bLow (hsLow i₁) (htLow (τ i₁))).symm (Q i₁)
    let q₂ := (latticeWalkEquivBox (1, 1) bLow (hsLow i₂) (htLow (τ i₂))).symm (Q i₂)
    have hdisj : TauCeti.AreVertexDisjoint q₁ q₂ := by
      rw [← areVertexDisjoint_latticeWalkEquivBox_iff (1, 1) bLow
        (hsLow i₁) (htLow (τ i₁)) (hsLow i₂) (htLow (τ i₂)),
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hQ hi.ne
    have hbeta : μ.betaNumber n (τ i₁) < μ.betaNumber n (τ i₂) := μ.strictAnti_betaNumber n hinv
    have hi1 := i₁.isLt; have hi2 := i₂.isLt
    exact not_areVertexDisjoint_of_cross_left_top q₁ q₂ rfl (by dsimp only [sLow]; omega)
      (by dsimp only [tLow]; omega) rfl (by dsimp only [sLow, tLow]; omega) hdisj
  have hordUp : ∀ τ : Equiv.Perm (Fin m), τ ≠ 1 →
      ∀ Q : TauCeti.PathTuple (latticeBoxDigraph (1, 1) bUp).AdjHom hsUp' htUp' τ,
        ¬ TauCeti.IsNonIntersecting Q := fun τ hτ Q hQ ↦ by
    have hex : ∃ j₁ j₂ : Fin m, j₁ < j₂ ∧ τ j₂ < τ j₁ := by
      by_contra hall; push Not at hall
      have hmon : Monotone τ := fun a b hab ↦
        hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (hall a b)
      have hs := hmon.strictMono_of_injective τ.injective
      have hsum : ∑ j : Fin m, (τ j : ℕ) = ∑ j : Fin m, (j : ℕ) :=
        Fintype.sum_equiv τ _ _ fun _ ↦ rfl
      have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun j : Fin m ↦ (j : ℕ)) (g := fun j : Fin m ↦ (τ j : ℕ))
        fun j _ ↦ Fin.le_def.mp (hs.id_le j)).mp hsum.symm
      exact hτ (Equiv.ext fun j ↦ Fin.ext (heq j (Finset.mem_univ j)).symm)
    obtain ⟨j₁, j₂, hj, hinv⟩ := hex
    let q₁ := (latticeWalkEquivBox (1, 1) bUp (hsUp j₁) (htUp (τ j₁))).symm (Q j₁)
    let q₂ := (latticeWalkEquivBox (1, 1) bUp (hsUp j₂) (htUp (τ j₂))).symm (Q j₂)
    have hdisj : TauCeti.AreVertexDisjoint q₁ q₂ := by
      rw [← areVertexDisjoint_latticeWalkEquivBox_iff (1, 1) bUp
        (hsUp j₁) (htUp (τ j₁)) (hsUp j₂) (htUp (τ j₂)),
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hQ hj.ne
    have hbeta : μ.transpose.betaNumber m (τ j₁) < μ.transpose.betaNumber m (τ j₂) :=
      μ.transpose.strictAnti_betaNumber m hinv
    have hj1 := j₁.isLt; have hj2 := j₂.isLt
    exact not_areVertexDisjoint_of_cross_left_top q₁ q₂ rfl (by dsimp only [sUp]; omega)
      (by dsimp only [tUp]; omega) rfl (by dsimp only [sUp, tUp]; omega) hdisj
  have hdetLow := det_latticePathWeightSum_eq_sum_nonIntersecting_id (mainWeight x)
    sLow tLow hsLow htLow hordLow
  have hdetUp := det_latticePathWeightSum_eq_sum_nonIntersecting_id (mainWeight (-y))
    sUp tUp hsUp htUp hordUp
  rw [show (Matrix.of fun i j : Fin n ↦ latticePathWeightSum (mainWeight x) (1, (i : ℤ) + 1)
        (1 + (μ.betaNumber n j : ℤ), (n : ℤ))) =
      Matrix.of fun i j : Fin n ↦ latticePathWeightSum (mainWeight x) (sLow i) (tLow j) from rfl,
    show (Matrix.of fun j r : Fin m ↦ latticePathWeightSum (mainWeight (-y)) (1, (j : ℤ) + 1)
        (1 + (μ.transpose.betaNumber m r : ℤ), (m : ℤ))) =
      Matrix.of fun j r : Fin m ↦ latticePathWeightSum (mainWeight (-y)) (sUp j) (tUp r) from rfl,
    hdetLow, hdetUp, Finset.sum_mul_sum, ← Finset.sum_product']
  have hsL : ∀ i : Fin n,
      dcCutoffSourceFin n m (finSumFinEquiv (.inl i)) = dcCutoffSource n m (.inl i) :=
    fun i ↦ congrArg (dcCutoffSource n m) (Equiv.symm_apply_apply _ _)
  have hsU : ∀ j : Fin m,
      dcCutoffSourceFin n m (finSumFinEquiv (.inr j)) = dcCutoffSource n m (.inr j) :=
    fun j ↦ congrArg (dcCutoffSource n m) (Equiv.symm_apply_apply _ _)
  have htL : ∀ i : Fin n,
      dcCutoffTargetFin n m (dcPermFin n m μ hμ (finSumFinEquiv (.inl i))) =
        dcCutoffTarget n m (dcPerm n m μ hμ (.inl i)) := fun i ↦ by
    change dcCutoffTarget n m
      (finSumFinEquiv.symm (dcPermFin n m μ hμ (finSumFinEquiv (.inl i)))) = _
    rw [dcPermFin_inl, Equiv.symm_apply_apply]
  have htU : ∀ j : Fin m,
      dcCutoffTargetFin n m (dcPermFin n m μ hμ (finSumFinEquiv (.inr j))) =
        dcCutoffTarget n m (dcPerm n m μ hμ (.inr j)) := fun j ↦ by
    change dcCutoffTarget n m
      (finSumFinEquiv.symm (dcPermFin n m μ hμ (finSumFinEquiv (.inr j)))) = _
    rw [dcPermFin_inr, Equiv.symm_apply_apply]
  have huL : ∀ i : Fin n,
      (dcCutoffSourceFin n m (finSumFinEquiv (.inl i))).1.2 ≤ n := fun i ↦ by
    have := i.isLt; rw [hsL i, dcCutoffSource_coe, dcSource_inl]; omega
  have huU : ∀ j : Fin m,
      (n : ℤ) + 2 ≤ (dcCutoffSourceFin n m (finSumFinEquiv (.inr j))).1.2 := fun j ↦ by
    have := j.isLt; rw [hsU j, dcCutoffSource_coe, dcSource_inr]; omega
  have hvAll : ∀ r : Fin (n + m), (dcCutoffTargetFin n m r).1.2 = (n : ℤ) + 1 := fun _ ↦ rfl
  have hsL_pt : ∀ i : Fin n,
      (dcCutoffSourceFin n m (finSumFinEquiv (.inl i))).1 = sLow i := fun i ↦ by
    rw [hsL i, dcCutoffSource_coe, dcSource_inl]
  have hsU_pt : ∀ j : Fin m,
      reflUpper n m (dcCutoffSourceFin n m (finSumFinEquiv (.inr j))).1 = sUp j := fun j ↦ by
    rw [hsU j, dcCutoffSource_coe, dcSource_inr, reflUpper_apply]
    dsimp only [sUp]; ext <;> omega
  have htL_eq : ∀ i : Fin n,
      ((dcCutoffTargetFin n m (dcPermFin n m μ hμ (finSumFinEquiv (.inl i)))).1.1, (n : ℤ)) =
        tLow i := fun i ↦ by
    have hi := i.isLt
    have hr := (μ.rowLen_anti 0 i (Nat.zero_le _)).trans hμ.2
    have hb : μ.betaNumber n i ≤ m + n - 1 := by rw [YoungDiagram.betaNumber_def]; omega
    rw [htL i, dcCutoffTarget_coe, dcTarget_def, finSumFinEquiv_dcPerm_inl]
    dsimp only [tLow]
    ext <;> [omega; rfl]
  have htU_eq : ∀ j : Fin m,
      reflUpper n m
          ((dcCutoffTargetFin n m (dcPermFin n m μ hμ (finSumFinEquiv (.inr j)))).1.1,
            (n : ℤ) + 2) =
        tUp j := fun j ↦ by
    rw [htU j, dcCutoffTarget_coe, dcTarget_def, reflUpper_apply, finSumFinEquiv_dcPerm_inr]
    dsimp only [tUp]
    ext <;> omega
  let hequiv_low : ∀ i : Fin n,
      TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom
        (dcCutoffSourceFin n m (finSumFinEquiv (.inl i)))
        (dcCutoffTargetFin n m (dcPermFin n m μ hμ (finSumFinEquiv (.inl i)))) ≃
      TauCeti.ArrowWalk (latticeBoxDigraph (1, 1) bLow).AdjHom (hsLow' i) (htLow' i) := fun i ↦
    (dcLowerWalkEquiv (huL i) (hvAll _)).trans
      ((Equiv.cast (congrArg₂ (fun a b ↦ TauCeti.ArrowWalk latticeDigraph.AdjHom a b)
        (hsL_pt i) (htL_eq i))).trans
        (latticeWalkEquivBox (1, 1) bLow (hsLow i) (htLow i)))
  let hequiv_up : ∀ j : Fin m,
      TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom
        (dcCutoffSourceFin n m (finSumFinEquiv (.inr j)))
        (dcCutoffTargetFin n m (dcPermFin n m μ hμ (finSumFinEquiv (.inr j)))) ≃
      TauCeti.ArrowWalk (latticeBoxDigraph (1, 1) bUp).AdjHom (hsUp' j) (htUp' j) := fun j ↦
    (dcUpperWalkEquiv (huU j) (hvAll _)).trans
      ((Equiv.cast (congrArg₂ (fun a b ↦ TauCeti.ArrowWalk latticeDigraph.AdjHom a b)
        (hsU_pt j) (htU_eq j))).trans
        (latticeWalkEquivBox (1, 1) bUp (hsUp j) (htUp j)))
  have hwt_low : ∀ (i : Fin n) (p),
      TauCeti.pathWeight (fun a b _ ↦ mainWeight x a.1 b.1) (hequiv_low i p) =
        TauCeti.pathWeight (fun a b _ ↦ dualCauchyWeight n m x y a.1 b.1) p := fun i p ↦ by
    dsimp only [hequiv_low, Equiv.trans_apply, Equiv.cast_apply]
    rw [pathWeight_latticeWalkEquivBox]
    have hcast : ∀ {a a' b b' : ℤ × ℤ} (ha : a = a') (hb : b = b')
        (q : TauCeti.ArrowWalk latticeDigraph.AdjHom a b),
        TauCeti.pathWeight (fun u v _ ↦ mainWeight x u v)
          (cast (congrArg₂ (fun a b ↦ TauCeti.ArrowWalk latticeDigraph.AdjHom a b) ha hb) q) =
          TauCeti.pathWeight (fun u v _ ↦ mainWeight x u v) q := by
      rintro _ _ _ _ rfl rfl q; rfl
    rw [hcast (hsL_pt i) (htL_eq i)]
    exact pathWeight_dcLowerWalkEquiv x y (huL i) (hvAll _) p
  have hwt_up : ∀ (j : Fin m) (p),
      TauCeti.pathWeight (fun a b _ ↦ mainWeight (-y) a.1 b.1) (hequiv_up j p) =
        TauCeti.pathWeight (fun a b _ ↦ dualCauchyWeight n m x y a.1 b.1) p := fun j p ↦ by
    dsimp only [hequiv_up, Equiv.trans_apply, Equiv.cast_apply]
    rw [pathWeight_latticeWalkEquivBox]
    have hcast : ∀ {a a' b b' : ℤ × ℤ} (ha : a = a') (hb : b = b')
        (q : TauCeti.ArrowWalk latticeDigraph.AdjHom a b),
        TauCeti.pathWeight (fun u v _ ↦ mainWeight (-y) u v)
          (cast (congrArg₂ (fun a b ↦ TauCeti.ArrowWalk latticeDigraph.AdjHom a b) ha hb) q) =
          TauCeti.pathWeight (fun u v _ ↦ mainWeight (-y) u v) q := by
      rintro _ _ _ _ rfl rfl q; rfl
    rw [hcast (hsU_pt j) (htU_eq j)]
    exact pathWeight_dcUpperWalkEquiv x y (huU j) (hvAll _) p
  have hdisj_low : ∀ {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) (p₁ p₂),
      TauCeti.AreVertexDisjoint (hequiv_low i₁ p₁) (hequiv_low i₂ p₂) ↔
        TauCeti.AreVertexDisjoint p₁ p₂ := fun {i₁ i₂} hne p₁ p₂ ↦ by
    have hvne : dcCutoffTargetFin n m (dcPermFin n m μ hμ (finSumFinEquiv (.inl i₁))) ≠
        dcCutoffTargetFin n m (dcPermFin n m μ hμ (finSumFinEquiv (.inl i₂))) := fun h ↦ by
      have h0 := dcTarget_injective (congrArg Subtype.val h)
      exact hne (Sum.inl.inj (finSumFinEquiv.injective
        ((dcPermFin n m μ hμ).injective (finSumFinEquiv.symm.injective h0))))
    dsimp only [hequiv_low, Equiv.trans_apply, Equiv.cast_apply]
    rw [areVertexDisjoint_latticeWalkEquivBox_iff]
    have hcast_disj : ∀ {a₁ a₁' b₁ b₁' a₂ a₂' b₂ b₂' : ℤ × ℤ}
        (ha₁ : a₁ = a₁') (hb₁ : b₁ = b₁') (ha₂ : a₂ = a₂') (hb₂ : b₂ = b₂')
        (q₁ : TauCeti.ArrowWalk latticeDigraph.AdjHom a₁ b₁)
        (q₂ : TauCeti.ArrowWalk latticeDigraph.AdjHom a₂ b₂),
        TauCeti.AreVertexDisjoint
          (cast (congrArg₂ (fun a b ↦ TauCeti.ArrowWalk latticeDigraph.AdjHom a b) ha₁ hb₁) q₁)
          (cast (congrArg₂ (fun a b ↦ TauCeti.ArrowWalk latticeDigraph.AdjHom a b) ha₂ hb₂) q₂) ↔
          TauCeti.AreVertexDisjoint q₁ q₂ := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl _ _; rfl
    rw [hcast_disj (hsL_pt i₁) (htL_eq i₁) (hsL_pt i₂) (htL_eq i₂)]
    exact areVertexDisjoint_dcLowerWalkEquiv_iff (huL i₁) (hvAll _) (huL i₂) (hvAll _) hvne p₁ p₂
  have hdisj_up : ∀ {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) (p₁ p₂),
      TauCeti.AreVertexDisjoint (hequiv_up j₁ p₁) (hequiv_up j₂ p₂) ↔
        TauCeti.AreVertexDisjoint p₁ p₂ := fun {j₁ j₂} hne p₁ p₂ ↦ by
    have hvne : dcCutoffTargetFin n m (dcPermFin n m μ hμ (finSumFinEquiv (.inr j₁))) ≠
        dcCutoffTargetFin n m (dcPermFin n m μ hμ (finSumFinEquiv (.inr j₂))) := fun h ↦ by
      have h0 := dcTarget_injective (congrArg Subtype.val h)
      exact hne (Sum.inr.inj (finSumFinEquiv.injective
        ((dcPermFin n m μ hμ).injective (finSumFinEquiv.symm.injective h0))))
    dsimp only [hequiv_up, Equiv.trans_apply, Equiv.cast_apply]
    rw [areVertexDisjoint_latticeWalkEquivBox_iff]
    have hcast_disj : ∀ {a₁ a₁' b₁ b₁' a₂ a₂' b₂ b₂' : ℤ × ℤ}
        (ha₁ : a₁ = a₁') (hb₁ : b₁ = b₁') (ha₂ : a₂ = a₂') (hb₂ : b₂ = b₂')
        (q₁ : TauCeti.ArrowWalk latticeDigraph.AdjHom a₁ b₁)
        (q₂ : TauCeti.ArrowWalk latticeDigraph.AdjHom a₂ b₂),
        TauCeti.AreVertexDisjoint
          (cast (congrArg₂ (fun a b ↦ TauCeti.ArrowWalk latticeDigraph.AdjHom a b) ha₁ hb₁) q₁)
          (cast (congrArg₂ (fun a b ↦ TauCeti.ArrowWalk latticeDigraph.AdjHom a b) ha₂ hb₂) q₂) ↔
          TauCeti.AreVertexDisjoint q₁ q₂ := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl _ _; rfl
    rw [hcast_disj (hsU_pt j₁) (htU_eq j₁) (hsU_pt j₂) (htU_eq j₂)]
    exact areVertexDisjoint_dcUpperWalkEquiv_iff (huU j₁) (hvAll _) (huU j₂) (hvAll _) hvne p₁ p₂
  let φ : TauCeti.PathTuple (dualCauchyCutoffDigraph n m).AdjHom
        (dcCutoffSourceFin n m) (dcCutoffTargetFin n m) (dcPermFin n m μ hμ) →
      TauCeti.PathTuple (latticeBoxDigraph (1, 1) bLow).AdjHom hsLow' htLow' 1 ×
        TauCeti.PathTuple (latticeBoxDigraph (1, 1) bUp).AdjHom hsUp' htUp' 1 :=
    fun P ↦ (fun i ↦ hequiv_low i (P (finSumFinEquiv (.inl i))),
      fun j ↦ hequiv_up j (P (finSumFinEquiv (.inr j))))
  let ψ : TauCeti.PathTuple (latticeBoxDigraph (1, 1) bLow).AdjHom hsLow' htLow' 1 ×
        TauCeti.PathTuple (latticeBoxDigraph (1, 1) bUp).AdjHom hsUp' htUp' 1 →
      TauCeti.PathTuple (dualCauchyCutoffDigraph n m).AdjHom
        (dcCutoffSourceFin n m) (dcCutoffTargetFin n m) (dcPermFin n m μ hμ) :=
    fun ⟨Q₁, Q₂⟩ r ↦
      match h : finSumFinEquiv.symm r with
      | .inl i =>
        have hrr : finSumFinEquiv (.inl i) = r := by rw [← h, Equiv.apply_symm_apply]
        dcWalkCast (congrArg (dcCutoffSourceFin n m) hrr)
          (congrArg (fun k ↦ dcCutoffTargetFin n m (dcPermFin n m μ hμ k)) hrr)
          ((hequiv_low i).symm (Q₁ i))
      | .inr j =>
        have hrr : finSumFinEquiv (.inr j) = r := by rw [← h, Equiv.apply_symm_apply]
        dcWalkCast (congrArg (dcCutoffSourceFin n m) hrr)
          (congrArg (fun k ↦ dcCutoffTargetFin n m (dcPermFin n m μ hμ k)) hrr)
          ((hequiv_up j).symm (Q₂ j))
  have hφ_non : ∀ P, TauCeti.IsNonIntersecting P ↔
      TauCeti.IsNonIntersecting (φ P).1 ∧ TauCeti.IsNonIntersecting (φ P).2 := fun P ↦ by
    simp only [TauCeti.isNonIntersecting_iff, φ]
    constructor
    · intro h
      refine ⟨fun {i₁ i₂} hne ↦
          (hdisj_low hne _ _).mpr (h (fun heq ↦ hne (Sum.inl.inj (finSumFinEquiv.injective heq)))),
        fun {j₁ j₂} hne ↦
          (hdisj_up hne _ _).mpr (h (fun heq ↦ hne (Sum.inr.inj (finSumFinEquiv.injective heq))))⟩
    · rintro ⟨h1, h2⟩ r₁ r₂ hne
      obtain ⟨c₁, rfl⟩ := finSumFinEquiv.surjective r₁
      obtain ⟨c₂, rfl⟩ := finSumFinEquiv.surjective r₂
      cases c₁ with
      | inl i₁ =>
        cases c₂ with
        | inl i₂ =>
          have hne' : i₁ ≠ i₂ :=
            fun heq ↦ hne (congrArg (fun k ↦ finSumFinEquiv (.inl k)) heq)
          exact (hdisj_low hne' _ _).mp (h1 hne')
        | inr j₂ =>
          have hvne : dcCutoffTargetFin n m (dcPermFin n m μ hμ (finSumFinEquiv (.inl i₁))) ≠
              dcCutoffTargetFin n m (dcPermFin n m μ hμ (finSumFinEquiv (.inr j₂))) := fun h ↦ by
            have h0 := dcTarget_injective (congrArg Subtype.val h)
            have h1' := finSumFinEquiv.injective
              ((dcPermFin n m μ hμ).injective (finSumFinEquiv.symm.injective h0))
            cases h1'
          exact areVertexDisjoint_dcLower_dcUpper (huL i₁) (hvAll _) (huU j₂) (hvAll _) hvne _ _
      | inr j₁ =>
        cases c₂ with
        | inl i₂ =>
          have hvne : dcCutoffTargetFin n m (dcPermFin n m μ hμ (finSumFinEquiv (.inr j₁))) ≠
              dcCutoffTargetFin n m (dcPermFin n m μ hμ (finSumFinEquiv (.inl i₂))) := fun h ↦ by
            have h0 := dcTarget_injective (congrArg Subtype.val h)
            have h1' := finSumFinEquiv.injective
              ((dcPermFin n m μ hμ).injective (finSumFinEquiv.symm.injective h0))
            cases h1'
          exact (areVertexDisjoint_dcLower_dcUpper (huL i₂) (hvAll _) (huU j₁) (hvAll _) hvne.symm
            (P (finSumFinEquiv (.inl i₂))) (P (finSumFinEquiv (.inr j₁)))).symm
        | inr j₂ =>
          have hne' : j₁ ≠ j₂ :=
            fun heq ↦ hne (congrArg (fun k ↦ finSumFinEquiv (.inr k)) heq)
          exact (hdisj_up hne' _ _).mp (h2 hne')
  refine Finset.sum_bij (fun P _ ↦ φ P) (fun P hP ↦ ?_) (fun P₁ _ P₂ _ h ↦ ?_)
      (fun Q hQ ↦ ?_) (fun P _ ↦ ?_)
  · rw [TauCeti.mem_nonIntersectingFinset] at hP
    rw [Finset.mem_product, TauCeti.mem_nonIntersectingFinset, TauCeti.mem_nonIntersectingFinset]
    exact (hφ_non P).mp hP
  · ext r
    obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective r
    cases c with
    | inl i => exact (hequiv_low i).injective (congrFun (congrArg Prod.fst h) i)
    | inr j => exact (hequiv_up j).injective (congrFun (congrArg Prod.snd h) j)
  · rw [Finset.mem_product, TauCeti.mem_nonIntersectingFinset, TauCeti.mem_nonIntersectingFinset]
      at hQ
    have hwalk : ∀ {a b : ↥(dualCauchyBox n m : Set (ℤ × ℤ))} (ha : a = a) (hb : b = b)
        (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom a b),
        dcWalkCast ha hb p = p := fun _ _ _ ↦ rfl
    have hφψ : φ (ψ Q) = Q := by
      ext r
      · dsimp only [φ, ψ]
        have hsym : finSumFinEquiv.symm (finSumFinEquiv (.inl r : Fin n ⊕ Fin m)) = .inl r :=
          Equiv.symm_apply_apply _ _
        split <;> rename_i heq
        · rw [hsym] at heq
          have hr : r = _ := Sum.inl.inj heq
          subst hr
          rw [hwalk]
          exact (hequiv_low r).apply_symm_apply _
        · rw [hsym] at heq; cases heq
      · dsimp only [φ, ψ]
        have hsym : finSumFinEquiv.symm (finSumFinEquiv (.inr r : Fin n ⊕ Fin m)) = .inr r :=
          Equiv.symm_apply_apply _ _
        split <;> rename_i heq
        · rw [hsym] at heq; cases heq
        · rw [hsym] at heq
          have hr : r = _ := Sum.inr.inj heq
          subst hr
          rw [hwalk]
          exact (hequiv_up r).apply_symm_apply _
    refine ⟨ψ Q, (TauCeti.mem_nonIntersectingFinset _).mpr ((hφ_non (ψ Q)).mpr ?_), hφψ⟩
    rw [hφψ]; exact hQ
  · simp only [TauCeti.pathTupleWeight_def, ← Equiv.prod_comp finSumFinEquiv,
      Fintype.prod_sum_type, φ]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ (hwt_low i (P (finSumFinEquiv (.inl i)))).symm
    · refine Finset.prod_congr rfl fun j _ ↦ (hwt_up j (P (finSumFinEquiv (.inr j)))).symm

private lemma det_pow_betaNumber_dual {R : Type*} [CommRing R] {r : ℕ} (u : Fin r → R)
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ r) :
    (Matrix.of fun i j : Fin r ↦ u i ^ μ.betaNumber r j).det =
      (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (u i - u j)) *
        MvPolynomial.aeval u (TauCeti.diagramSchurPoly r R μ) := by
  have hbi := congrArg (MvPolynomial.aeval u)
    (TauCeti.diagramSchurPoly_mul_alternant (R := R) r μ hμ)
  rw [map_mul, show MvPolynomial.aeval u (TauCeti.alternant (Fin r) R fun j ↦ μ.betaNumber r j) =
      (Matrix.of fun i j : Fin r ↦ u i ^ μ.betaNumber r j).det by
    rw [TauCeti.alternant_def, AlgHom.map_det]; congr 1; ext i j; simp,
    show MvPolynomial.aeval u (TauCeti.alternant (Fin r) R fun j ↦ r - 1 - (j : ℕ)) =
      ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (u i - u j) by
      rw [show (fun j : Fin r ↦ r - 1 - (j : ℕ)) = (fun j : Fin r ↦ (j : ℕ)) ∘ Fin.revPerm from
          funext fun j ↦ by simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]; omega,
        TauCeti.alternant_comp_perm, TauCeti.alternant_fin_val_eq_vandermonde,
        Fin.sign_revPerm, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod]
      simp only [map_prod, map_sub, MvPolynomial.aeval_X]
      rw [prod_Ioi_neg_swap_dual u, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
        neg_one_sq, one_pow, one_mul],
    mul_comm] at hbi
  exact hbi.symm

/-- **Dual Cauchy LGV theorem**: combining LGV on `dualCauchyCutoffDigraph n m` with the
non-intersecting path-tuple classification gives
`(-1)^(m * n) * det(dualCauchyStarMatrix x y) =
  ∏_{i < j} (x_i - x_j) * ∏_{i < j} (y_i - y_j) * ∑_{μ ⊆ n × m} s_μ(x) s_{μ'}(y)`. -/
theorem det_dualCauchyStarMatrix_eq_vandermonde_mul_sum_schur {R : Type*} [CommRing R] {n m : ℕ}
    (x : Fin n → R) (y : Fin m → R) :
    (-1 : R) ^ (m * n) * (dualCauchyStarMatrix x y).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j)) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (y i - y j)) *
        ∑ μ ∈ boundedYoungDiagrams n m,
          MvPolynomial.aeval x (TauCeti.diagramSchurPoly n R μ) *
            MvPolynomial.aeval y (TauCeti.diagramSchurPoly m R μ.transpose) := by
  classical
  let x' : ℤ → R := fun k ↦ if h : 1 ≤ k ∧ k ≤ (n : ℤ) then x ⟨(k - 1).toNat, by omega⟩ else 0
  let y' : ℤ → R := fun k ↦ if h : 1 ≤ k ∧ k ≤ (m : ℤ) then y ⟨(k - 1).toNat, by omega⟩ else 0
  have hx'0 : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x' k = 0 := fun k hk ↦ by
    dsimp [x']; rw [dite_eq_right_iff]; intro h; omega
  have hy'0 : ∀ k : ℤ, (m : ℤ) + 1 ≤ k → y' k = 0 := fun k hk ↦ by
    dsimp [y']; rw [dite_eq_right_iff]; intro h; omega
  have hx'v : (fun i : Fin n ↦ x' ((i : ℤ) + 1)) = x := funext fun i ↦ by
    have hi := i.isLt
    have hc : 1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (n : ℤ) := ⟨by omega, by omega⟩
    dsimp only [x']; rw [dite_eq_left hc]; congr 1; ext; dsimp; omega
  have hy'v : (fun j : Fin m ↦ y' ((j : ℤ) + 1)) = y := funext fun j ↦ by
    have hj := j.isLt
    have hc : 1 ≤ (j : ℤ) + 1 ∧ (j : ℤ) + 1 ≤ (m : ℤ) := ⟨by omega, by omega⟩
    dsimp only [y']; rw [dite_eq_left hc]; congr 1; ext; dsimp; omega
  have hQ := Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_dualCauchyCutoffDigraph n m)
  have hmat := dualCauchyCutoffPathWeightSum_eq_starMatrix_transpose x' y' hx'0 hy'0
  rw [hx'v, hy'v] at hmat
  have hdet_sub :
      (dualCauchyStarMatrix x y).det =
        (Matrix.of fun r c : Fin (n + m) ↦
          dualCauchyCutoffPathWeightSum n m x' y'
            (dcCutoffSourceFin n m r) (dcCutoffTargetFin n m c)).det := by
    rw [← Matrix.det_transpose, ← hmat]
    symm
    have hsub :
        (Matrix.of fun r c : Fin (n + m) ↦
          dualCauchyCutoffPathWeightSum n m x' y'
            (dcCutoffSourceFin n m r) (dcCutoffTargetFin n m c)) =
          (Matrix.of fun r c : Fin n ⊕ Fin m ↦
            dualCauchyCutoffPathWeightSum n m x' y'
              (dcCutoffSource n m r) (dcCutoffTarget n m c)).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm := rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hdet_lgv :
      (dualCauchyStarMatrix x y).det =
        ∑ σ : Equiv.Perm (Fin (n + m)),
          Equiv.Perm.sign σ •
            ∑ P ∈ TauCeti.nonIntersectingFinset hQ
                (dcCutoffSourceFin n m) (dcCutoffTargetFin n m) σ,
              TauCeti.pathTupleWeight (fun a b _ ↦ dualCauchyWeight n m x' y' a.1 b.1) P := by
    rw [hdet_sub]
    exact Digraph.IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting
      (isAcyclic_dualCauchyCutoffDigraph n m) (fun a b _ ↦ dualCauchyWeight n m x' y' a.1 b.1)
      (dcCutoffSourceFin n m) (dcCutoffTargetFin n m)
  let σOf : ↥(boundedYoungDiagrams n m) → Equiv.Perm (Fin (n + m)) :=
    fun μ ↦ dcPermFin n m μ.1 (mem_boundedYoungDiagrams.mp μ.2)
  have hσ_inj : Function.Injective σOf := fun μ₁ μ₂ h ↦ Subtype.ext (dcPermFin_injective _ _ h)
  let S : Finset (Equiv.Perm (Fin (n + m))) := Finset.univ.image σOf
  have hsum_perm :
      (∑ σ : Equiv.Perm (Fin (n + m)),
          Equiv.Perm.sign σ •
            ∑ P ∈ TauCeti.nonIntersectingFinset hQ
                (dcCutoffSourceFin n m) (dcCutoffTargetFin n m) σ,
              TauCeti.pathTupleWeight (fun a b _ ↦ dualCauchyWeight n m x' y' a.1 b.1) P) =
        ∑ μ ∈ boundedYoungDiagrams n m,
          if hμ : μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ m then
            Equiv.Perm.sign (dcPermFin n m μ hμ) •
              ∑ P ∈ TauCeti.nonIntersectingFinset hQ
                  (dcCutoffSourceFin n m) (dcCutoffTargetFin n m) (dcPermFin n m μ hμ),
                TauCeti.pathTupleWeight (fun a b _ ↦ dualCauchyWeight n m x' y' a.1 b.1) P
          else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ S), Finset.sum_image (fun _ _ _ _ h ↦ hσ_inj h),
      ← Finset.sum_coe_sort (boundedYoungDiagrams n m)]
    · refine Finset.sum_congr rfl fun μ _ ↦ ?_
      simp [σOf, mem_boundedYoungDiagrams.mp μ.2]
    · intro σ _ hσ
      suffices hemp :
          TauCeti.nonIntersectingFinset hQ
            (dcCutoffSourceFin n m) (dcCutoffTargetFin n m) σ = ∅ by
        simp [hemp]
      rw [Finset.eq_empty_iff_forall_notMem]
      intro P hP
      obtain ⟨μ, hμ_mem, hμ_bnd, rfl⟩ := exists_boundedYoungDiagram_of_isNonIntersecting σ P
        ((TauCeti.mem_nonIntersectingFinset hQ).mp hP)
      exact hσ (Finset.mem_image.mpr ⟨⟨μ, hμ_mem⟩, Finset.mem_univ _, rfl⟩)
  have hterm : ∀ μ ∈ boundedYoungDiagrams n m,
      (-1 : R) ^ (m * n) *
        (if hμ : μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ m then
          Equiv.Perm.sign (dcPermFin n m μ hμ) •
            ∑ P ∈ TauCeti.nonIntersectingFinset hQ
                (dcCutoffSourceFin n m) (dcCutoffTargetFin n m) (dcPermFin n m μ hμ),
              TauCeti.pathTupleWeight (fun a b _ ↦ dualCauchyWeight n m x' y' a.1 b.1) P
        else 0) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j)) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (y i - y j)) *
        (MvPolynomial.aeval x (TauCeti.diagramSchurPoly n R μ) *
          MvPolynomial.aeval y (TauCeti.diagramSchurPoly m R μ.transpose)) := by
    intro μ hmem
    have hμ := mem_boundedYoungDiagrams.mp hmem
    rw [dite_eq_left hμ, sign_dcPermFin μ hμ,
      sum_nonIntersecting_dcPermFin_eq_det_mul_det x' y' μ hμ]
    have hlow_mat :
        (Matrix.of fun i j : Fin n ↦
          latticePathWeightSum (mainWeight x') (1, (i : ℤ) + 1)
            (1 + (μ.betaNumber n j : ℤ), (n : ℤ))) =
          Matrix.of fun i j : Fin n ↦ x i ^ μ.betaNumber n j := by
      ext i j
      simp only [Matrix.of_apply]
      rw [show (1 + (μ.betaNumber n j : ℤ)) = (μ.betaNumber n j : ℤ) + 1 by ring,
        latticePathWeightSum_mainWeight_one_t_nat_eq_pow x' _ (by have := i.isLt; omega) hx'0,
        congrFun hx'v i]
    have hup_mat :
        (Matrix.of fun j r : Fin m ↦
          latticePathWeightSum (mainWeight (-y')) (1, (j : ℤ) + 1)
            (1 + (μ.transpose.betaNumber m r : ℤ), (m : ℤ))) =
          Matrix.of fun j r : Fin m ↦ (-y j) ^ μ.transpose.betaNumber m r := by
      ext j r
      simp only [Matrix.of_apply]
      have hny'0 : ∀ k : ℤ, (m : ℤ) + 1 ≤ k → (-y') k = 0 := fun k hk ↦ by
        simp [hy'0 k hk]
      rw [show (1 + (μ.transpose.betaNumber m r : ℤ)) =
          (μ.transpose.betaNumber m r : ℤ) + 1 by ring,
        latticePathWeightSum_mainWeight_one_t_nat_eq_pow (-y') _ (by have := j.isLt; omega) hny'0]
      simp [congrFun hy'v j]
    have hv_neg :
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (-y i - -y j)) =
          (-1 : R) ^ m.choose 2 * ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (y i - y j) := by
      rw [show (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (-y i - -y j)) =
          ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (y j - y i) from
        Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring,
        prod_Ioi_neg_swap_dual y]
    have hs_neg :
        MvPolynomial.aeval (-y) (TauCeti.diagramSchurPoly m R μ.transpose) =
          (-1 : R) ^ μ.card * MvPolynomial.aeval y (TauCeti.diagramSchurPoly m R μ.transpose) := by
      have hhom := (TauCeti.isHomogeneous_diagramSchurPoly (N := m) (R := R)
        (μ := μ.transpose)).eval₂_const_mul (algebraMap R R) y (-1 : R)
      simp only [← MvPolynomial.aeval_def, neg_one_mul, YoungDiagram.card_transpose] at hhom
      exact hhom
    rw [hlow_mat, hup_mat,
      show (Matrix.of fun j r : Fin m ↦ (-y j) ^ μ.transpose.betaNumber m r) =
        Matrix.of fun j r : Fin m ↦ (-y) j ^ μ.transpose.betaNumber m r from rfl,
      det_pow_betaNumber_dual x μ hμ.1,
      det_pow_betaNumber_dual (-y) μ.transpose (by rw [YoungDiagram.colLen_transpose]; exact hμ.2),
      show (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((-y) i - (-y) j)) =
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (-y i - -y j) from rfl,
      hv_neg, hs_neg, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hsign_cancel :
        (-1 : R) ^ (m * n) * (-1 : R) ^ (m * n + m.choose 2 + μ.card) *
          (-1 : R) ^ m.choose 2 * (-1 : R) ^ μ.card = 1 := by
      calc (-1 : R) ^ (m * n) * (-1 : R) ^ (m * n + m.choose 2 + μ.card) *
            (-1 : R) ^ m.choose 2 * (-1 : R) ^ μ.card
          = (-1 : R) ^ (2 * (m * n + m.choose 2 + μ.card)) := by simp only [pow_add]; ring
        _ = ((-1 : R) ^ 2) ^ (m * n + m.choose 2 + μ.card) := pow_mul _ 2 _
        _ = 1 := by norm_num
    calc _ = ((-1 : R) ^ (m * n) * (-1 : R) ^ (m * n + m.choose 2 + μ.card) *
              (-1 : R) ^ m.choose 2 * (-1 : R) ^ μ.card) *
            ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j)) *
              (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (y i - y j)) *
              (MvPolynomial.aeval x (TauCeti.diagramSchurPoly n R μ) *
                MvPolynomial.aeval y (TauCeti.diagramSchurPoly m R μ.transpose))) := by ring
      _ = _ := by rw [hsign_cancel, one_mul]
  rw [hdet_lgv, hsum_perm, Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- **Dual Cauchy identity in Young-diagram form (Section 5, lines 274–276)** over any
commutative ring `R`, obtained by equating `det_dualCauchyStarMatrix` with
`det_dualCauchyStarMatrix_eq_vandermonde_mul_sum_schur` in `MvPolynomial (Fin n ⊕ Fin m) ℤ`,
cancelling the Vandermonde products, and evaluating via `MvPolynomial.aeval (Sum.elim x y)`. -/
theorem dualCauchy_prod_one_add_eq_sum_youngDiagram {R : Type*} [CommRing R] {n m : ℕ}
    (x : Fin n → R) (y : Fin m → R) :
    (∏ i : Fin n, ∏ j : Fin m, (1 + x i * y j)) =
      ∑ μ ∈ boundedYoungDiagrams n m,
        MvPolynomial.aeval x (TauCeti.diagramSchurPoly n R μ) *
          MvPolynomial.aeval y (TauCeti.diagramSchurPoly m R μ.transpose) := by
  let P := MvPolynomial (Fin n ⊕ Fin m) ℤ
  let X_x : Fin n → P := fun i ↦ MvPolynomial.X (Sum.inl i)
  let X_y : Fin m → P := fun j ↦ MvPolynomial.X (Sum.inr j)
  let Vx : P := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X_x i - X_x j)
  let Vy : P := ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X_y i - X_y j)
  have hVx_ne : Vx ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj h ↦ by
      have hev := congrArg (MvPolynomial.eval
        (Sum.elim (fun k : Fin n ↦ (k : ℤ)) (fun _ : Fin m ↦ (0 : ℤ)))) h
      simp only [X_x, map_sub, MvPolynomial.eval_X, Sum.elim_inl, map_zero, sub_eq_zero] at hev
      exact (Finset.mem_Ioi.mp hj).ne (Fin.ext (Int.ofNat.inj hev))
  have hVy_ne : Vy ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj h ↦ by
      have hev := congrArg (MvPolynomial.eval
        (Sum.elim (fun _ : Fin n ↦ (0 : ℤ)) (fun k : Fin m ↦ (k : ℤ)))) h
      simp only [X_y, map_sub, MvPolynomial.eval_X, Sum.elim_inr, map_zero, sub_eq_zero] at hev
      exact (Finset.mem_Ioi.mp hj).ne (Fin.ext (Int.ofNat.inj hev))
  have hP_scaled :
      Vx * Vy * (∏ i : Fin n, ∏ j : Fin m, (1 + X_x i * X_y j)) =
        Vx * Vy * ∑ μ ∈ boundedYoungDiagrams n m,
          MvPolynomial.aeval X_x (TauCeti.diagramSchurPoly n P μ) *
            MvPolynomial.aeval X_y (TauCeti.diagramSchurPoly m P μ.transpose) :=
    (det_dualCauchyStarMatrix X_x X_y).symm.trans
      (det_dualCauchyStarMatrix_eq_vandermonde_mul_sum_schur X_x X_y)
  have hP :
      (∏ i : Fin n, ∏ j : Fin m, (1 + X_x i * X_y j)) =
        ∑ μ ∈ boundedYoungDiagrams n m,
          MvPolynomial.aeval X_x (TauCeti.diagramSchurPoly n P μ) *
            MvPolynomial.aeval X_y (TauCeti.diagramSchurPoly m P μ.transpose) :=
    mul_left_cancel₀ hVy_ne (mul_left_cancel₀ hVx_ne
      (by simpa only [mul_assoc] using hP_scaled))
  let φ : P →ₐ[ℤ] R := MvPolynomial.aeval (Sum.elim x y)
  have hφ_x : ∀ i : Fin n, φ (X_x i) = x i := fun i ↦ by
    dsimp [φ, X_x]; rw [MvPolynomial.aeval_X, Sum.elim_inl]
  have hφ_y : ∀ j : Fin m, φ (X_y j) = y j := fun j ↦ by
    dsimp [φ, X_y]; rw [MvPolynomial.aeval_X, Sum.elim_inr]
  have hmap_diag : ∀ {r : ℕ} (w : Fin r → P) (ν : YoungDiagram),
      φ (MvPolynomial.aeval w (TauCeti.diagramSchurPoly r P ν)) =
        MvPolynomial.aeval (fun i ↦ φ (w i)) (TauCeti.diagramSchurPoly r R ν) := fun w ν ↦ by
    rw [← TauCeti.map_diagramSchurPoly (Int.castRingHom P),
      ← TauCeti.map_diagramSchurPoly (Int.castRingHom R)]
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, Algebra.algebraMap_self,
      RingHom.id_comp]
    change φ.toRingHom (MvPolynomial.eval₂ (Int.castRingHom P) w _) = _
    rw [MvPolynomial.hom_eval₂, Subsingleton.elim (φ.toRingHom.comp (Int.castRingHom P))
      (Int.castRingHom R)]
    rfl
  have hev := congrArg φ hP
  simp only [map_prod, map_add, map_one, map_mul, hφ_x, hφ_y, map_sum] at hev
  rw [hev]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [hmap_diag X_x μ, hmap_diag X_y μ.transpose]
  simp only [hφ_x, hφ_y]

private lemma card_le_mul_of_colLen_le_rowLen_le {n m : ℕ} (μ : YoungDiagram)
    (hcol : μ.colLen 0 ≤ n) (hrow : μ.rowLen 0 ≤ m) : μ.card ≤ n * m := by
  have hsub : μ.cells ⊆ Finset.range n ×ˢ Finset.range m := by
    intro c hc
    have hmem := (YoungDiagram.mem_cells _).mp hc
    have hi : c.1 < n := (YoungDiagram.mem_iff_lt_colLen.mp hmem).trans_le
      ((μ.colLen_anti 0 c.2 (Nat.zero_le _)).trans hcol)
    have hj : c.2 < m := (YoungDiagram.mem_iff_lt_rowLen.mp hmem).trans_le
      ((μ.rowLen_anti 0 c.1 (Nat.zero_le _)).trans hrow)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩
  simpa [Finset.card_product, Finset.card_range] using Finset.card_le_card hsub

private lemma eval₂Hom_aeval_schurPoly {σ R S : Type*} [Fintype σ]
    [CommSemiring R] [CommSemiring S] [Algebra R S] {n m k : ℕ}
    (ψ : MvPolynomial (Fin n ⊕ Fin m) ℕ →+* S) (w : σ → S)
    (X_w : Fin (Fintype.card σ) → MvPolynomial (Fin n ⊕ Fin m) ℕ)
    (hψ_w : ∀ r, ψ (X_w r) = w ((Fintype.equivFin σ).symm r)) (ν : k.Partition) :
    ψ (MvPolynomial.aeval X_w (TauCeti.schurPoly (Fin (Fintype.card σ)) ℕ ν)) =
      MvPolynomial.aeval w (TauCeti.schurPoly σ R ν) := by
  rw [TauCeti.schurPoly_eq_rename, TauCeti.schurPoly_eq_rename,
    TauCeti.rename_diagramSchurPoly (YoungDiagram.ofPartition ν)
      (Fintype.equivFin (Fin (Fintype.card σ))).symm,
    ← TauCeti.map_diagramSchurPoly (N := Fintype.card σ) (algebraMap ℕ R)]
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_map,
    MvPolynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun c ↦ by simp
  · ext r; exact hψ_w r

/-- **Dual Cauchy identity in partition form (Section 5, lines 274–276)** over any commutative
`R`-algebra `S` (`[CommSemiring R] [CommSemiring S] [Algebra R S]`) and arbitrary finite alphabets
`σ, τ`:
`∏_{i ∈ σ} ∏_{j ∈ τ} (1 + u_i * v_j) = ∑_{k = 0}^{|σ||τ|} ∑_{ν ⊢ k} s_ν(u) * s_{ν'}(v)`,
proved from `dualCauchy_prod_one_add_eq_sum_youngDiagram` by specialization from `MvPolynomial ℕ`.
-/
theorem dualCauchy_prod_one_add_eq_sum_schur {σ τ R S : Type*} [Fintype σ] [Fintype τ]
    [CommSemiring R] [CommSemiring S] [Algebra R S] (u : σ → S) (v : τ → S) :
    (∏ i : σ, ∏ j : τ, (1 + u i * v j)) =
      ∑ k ∈ Finset.range (Fintype.card σ * Fintype.card τ + 1),
        ∑ ν : k.Partition,
          MvPolynomial.aeval u (TauCeti.schurPoly σ R ν) *
            MvPolynomial.aeval v (TauCeti.schurPoly τ R ν.conjugate) := by
  classical
  let n : ℕ := Fintype.card σ
  let m : ℕ := Fintype.card τ
  let Pℕ := MvPolynomial (Fin n ⊕ Fin m) ℕ
  let Pℤ := MvPolynomial (Fin n ⊕ Fin m) ℤ
  let Xℕ_x : Fin n → Pℕ := fun i ↦ MvPolynomial.X (Sum.inl i)
  let Xℕ_y : Fin m → Pℕ := fun j ↦ MvPolynomial.X (Sum.inr j)
  let Xℤ_x : Fin n → Pℤ := fun i ↦ MvPolynomial.X (Sum.inl i)
  let Xℤ_y : Fin m → Pℤ := fun j ↦ MvPolynomial.X (Sum.inr j)
  have hdiagℤ :
      (∏ i : Fin n, ∏ j : Fin m, (1 + Xℤ_x i * Xℤ_y j)) =
        ∑ μ ∈ boundedYoungDiagrams n m,
          MvPolynomial.aeval Xℤ_x (TauCeti.diagramSchurPoly n ℤ μ) *
            MvPolynomial.aeval Xℤ_y (TauCeti.diagramSchurPoly m ℤ μ.transpose) := by
    rw [dualCauchy_prod_one_add_eq_sum_youngDiagram Xℤ_x Xℤ_y]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hcast : ∀ {r : ℕ} (w : Fin r → Pℤ) (ν : YoungDiagram),
        MvPolynomial.aeval w (TauCeti.diagramSchurPoly r Pℤ ν) =
          MvPolynomial.aeval w (TauCeti.diagramSchurPoly r ℤ ν) := fun w ν ↦ by
      rw [← TauCeti.map_diagramSchurPoly (Int.castRingHom Pℤ),
        MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
        Subsingleton.elim ((algebraMap Pℤ Pℤ).comp (Int.castRingHom Pℤ)) (algebraMap ℤ Pℤ),
        ← MvPolynomial.aeval_def]
    rw [hcast Xℤ_x μ, hcast Xℤ_y μ.transpose]
  have hpartℤ :
      (∏ i : Fin n, ∏ j : Fin m, (1 + Xℤ_x i * Xℤ_y j)) =
        ∑ k ∈ Finset.range (n * m + 1), ∑ ν : k.Partition,
          MvPolynomial.aeval Xℤ_x (TauCeti.schurPoly (Fin n) ℤ ν) *
            MvPolynomial.aeval Xℤ_y (TauCeti.schurPoly (Fin m) ℤ ν.conjugate) := by
    rw [hdiagℤ]
    symm
    have hsig :
        (∑ k ∈ Finset.range (n * m + 1), ∑ ν : k.Partition,
            MvPolynomial.aeval Xℤ_x (TauCeti.schurPoly (Fin n) ℤ ν) *
              MvPolynomial.aeval Xℤ_y (TauCeti.schurPoly (Fin m) ℤ ν.conjugate)) =
          ∑ x ∈ (Finset.range (n * m + 1)).sigma (fun k ↦ (Finset.univ : Finset k.Partition)),
            MvPolynomial.aeval Xℤ_x (TauCeti.schurPoly (Fin n) ℤ x.2) *
              MvPolynomial.aeval Xℤ_y (TauCeti.schurPoly (Fin m) ℤ x.2.conjugate) :=
      Finset.sum_sigma' (Finset.range (n * m + 1)) (fun k ↦ (Finset.univ : Finset k.Partition))
        fun k ν ↦ MvPolynomial.aeval Xℤ_x (TauCeti.schurPoly (Fin n) ℤ ν) *
          MvPolynomial.aeval Xℤ_y (TauCeti.schurPoly (Fin m) ℤ ν.conjugate)
    rw [hsig]
    let p : (k : ℕ) × k.Partition → Prop :=
      fun x ↦ (YoungDiagram.ofPartition x.2).colLen 0 ≤ n ∧
        (YoungDiagram.ofPartition x.2).rowLen 0 ≤ m
    rw [← Finset.sum_filter_of_ne (p := p)]
    · refine Finset.sum_bij (fun x _ ↦ YoungDiagram.ofPartition x.2)
        (fun x hx ↦ mem_boundedYoungDiagrams.mpr (Finset.mem_filter.mp hx).2)
        (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun μ hμ ↦ ?_) (fun x _ ↦ ?_)
      · have hk1 : x₁.1 = (YoungDiagram.ofPartition x₁.2).card :=
          (YoungDiagram.card_ofPartition x₁.2).symm
        have hk2 : x₂.1 = (YoungDiagram.ofPartition x₂.2).card :=
          (YoungDiagram.card_ofPartition x₂.2).symm
        have hk : x₁.1 = x₂.1 := hk1.trans ((congrArg YoungDiagram.card heq).trans hk2.symm)
        cases x₁ with | mk k₁ ν₁ => cases x₂ with | mk k₂ ν₂ =>
        dsimp only at hk heq ⊢
        subst hk
        congr 1
        exact YoungDiagram.ofPartition_injective heq
      · have hbnd := mem_boundedYoungDiagrams.mp hμ
        have hcard : μ.card < n * m + 1 :=
          Nat.lt_succ_of_le (card_le_mul_of_colLen_le_rowLen_le μ hbnd.1 hbnd.2)
        refine ⟨⟨μ.card, μ.toPartition rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hcard,
            Finset.mem_univ _⟩, ?_⟩, YoungDiagram.ofPartition_toPartition rfl⟩
        dsimp only [p]
        rwa [YoungDiagram.ofPartition_toPartition rfl]
      · rw [TauCeti.schurPoly_eq_rename, TauCeti.schurPoly_eq_rename,
          TauCeti.rename_diagramSchurPoly, TauCeti.rename_diagramSchurPoly,
          YoungDiagram.ofPartition_conjugate]
    · intro x _ hne
      by_contra hnot
      rw [not_and_or] at hnot
      rcases hnot with hcol | hrow
      · have hlt : Fintype.card (Fin n) < x.2.parts.card := by
          rw [Fintype.card_fin, ← YoungDiagram.colLen_zero_ofPartition x.2]
          exact not_le.mp hcol
        exact hne (by simp [TauCeti.schurPoly_eq_zero_of_card_lt x.2 hlt])
      · have hlt : Fintype.card (Fin m) < x.2.conjugate.parts.card := by
          rw [Fintype.card_fin, ← YoungDiagram.colLen_zero_ofPartition x.2.conjugate,
            YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose]
          exact not_le.mp hrow
        exact hne (by simp [TauCeti.schurPoly_eq_zero_of_card_lt x.2.conjugate hlt])
  let mapℤ : Pℕ →+* Pℤ := MvPolynomial.map (Nat.castRingHom ℤ)
  have hmap_x : ∀ i : Fin n, mapℤ (Xℕ_x i) = Xℤ_x i := fun i ↦ by
    dsimp [mapℤ, Xℕ_x, Xℤ_x]; rw [MvPolynomial.map_X]
  have hmap_y : ∀ j : Fin m, mapℤ (Xℕ_y j) = Xℤ_y j := fun j ↦ by
    dsimp [mapℤ, Xℕ_y, Xℤ_y]; rw [MvPolynomial.map_X]
  have hmap_schur : ∀ {r k : ℕ} (w : Fin r → Pℕ) (ν : k.Partition),
      mapℤ (MvPolynomial.aeval w (TauCeti.schurPoly (Fin r) ℕ ν)) =
        MvPolynomial.aeval (fun i ↦ mapℤ (w i)) (TauCeti.schurPoly (Fin r) ℤ ν) := by
    intro r k w ν
    rw [← TauCeti.map_schurPoly ν (Nat.castRingHom ℤ)]
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂]
    congr 1
    exact RingHom.ext fun c ↦ by simp [mapℤ]
  have hpartℕ :
      (∏ i : Fin n, ∏ j : Fin m, (1 + Xℕ_x i * Xℕ_y j)) =
        ∑ k ∈ Finset.range (n * m + 1), ∑ ν : k.Partition,
          MvPolynomial.aeval Xℕ_x (TauCeti.schurPoly (Fin n) ℕ ν) *
            MvPolynomial.aeval Xℕ_y (TauCeti.schurPoly (Fin m) ℕ ν.conjugate) := by
    apply MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    change mapℤ _ = mapℤ _
    rw [map_prod, map_sum]
    have hlhs :
        (∏ i : Fin n, mapℤ (∏ j : Fin m, (1 + Xℕ_x i * Xℕ_y j))) =
          ∏ i : Fin n, ∏ j : Fin m, (1 + Xℤ_x i * Xℤ_y j) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [hmap_x, hmap_y]
    have hrhs :
        (∑ k ∈ Finset.range (n * m + 1), mapℤ (∑ ν : k.Partition,
            MvPolynomial.aeval Xℕ_x (TauCeti.schurPoly (Fin n) ℕ ν) *
              MvPolynomial.aeval Xℕ_y (TauCeti.schurPoly (Fin m) ℕ ν.conjugate))) =
          ∑ k ∈ Finset.range (n * m + 1), ∑ ν : k.Partition,
            MvPolynomial.aeval Xℤ_x (TauCeti.schurPoly (Fin n) ℤ ν) *
              MvPolynomial.aeval Xℤ_y (TauCeti.schurPoly (Fin m) ℤ ν.conjugate) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [map_mul, hmap_schur Xℕ_x ν, hmap_schur Xℕ_y ν.conjugate]
      simp_rw [hmap_x, hmap_y]
    rw [hlhs, hrhs, hpartℤ]
  let eσ : σ ≃ Fin n := Fintype.equivFin σ
  let eτ : τ ≃ Fin m := Fintype.equivFin τ
  let ψ : Pℕ →+* S := MvPolynomial.eval₂Hom (algebraMap ℕ S) (Sum.elim (u ∘ eσ.symm) (v ∘ eτ.symm))
  have hψ_x : ∀ i : Fin n, ψ (Xℕ_x i) = u (eσ.symm i) := fun i ↦ by
    dsimp [ψ, Xℕ_x]; rw [MvPolynomial.eval₂Hom_X', Sum.elim_inl]; rfl
  have hψ_y : ∀ j : Fin m, ψ (Xℕ_y j) = v (eτ.symm j) := fun j ↦ by
    dsimp [ψ, Xℕ_y]; rw [MvPolynomial.eval₂Hom_X', Sum.elim_inr]; rfl
  have hev := congrArg ψ hpartℕ
  simp only [map_prod, map_add, map_one, map_mul, hψ_x, hψ_y, map_sum] at hev
  have hlhs_eq :
      (∏ i : Fin n, ∏ j : Fin m, (1 + u (eσ.symm i) * v (eτ.symm j))) =
        ∏ i : σ, ∏ j : τ, (1 + u i * v j) :=
    Fintype.prod_equiv eσ.symm _ (fun i ↦ ∏ j : τ, (1 + u i * v j)) fun i ↦
      Fintype.prod_equiv eτ.symm _ (fun j ↦ 1 + u (eσ.symm i) * v j) fun _ ↦ rfl
  rw [← hlhs_eq, hev]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [eval₂Hom_aeval_schurPoly (R := R) ψ u Xℕ_x hψ_x ν,
    eval₂Hom_aeval_schurPoly (R := R) ψ v Xℕ_y hψ_y ν.conjugate]

/-- Concrete non-vacuity witness on `ℚ` for `det_dualCauchyStarMatrix`,
`dualCauchy_prod_one_add_eq_sum_youngDiagram`, and `dualCauchy_prod_one_add_eq_sum_schur`:
* On `n = 2`, `m = 1` with `u = ![2, 3]`, `v = ![5]`, verifies
  `(-1)^(1*2) * det(*) = -11 * 16 = -176`.
* On `n = 2`, `m = 2` with `x = ![1, 2]`, `y = ![3, 4]`, verifies
  `∏_{i, j} (1 + x_i y_j) = 1260 ≠ 0` and equality with both Young-diagram and partition sums. -/
theorem dualCauchyLGV_witness_fin_two :
    let u : Fin 2 → ℚ := ![2, 3]
    let v : Fin 1 → ℚ := ![5]
    let x : Fin 2 → ℚ := ![1, 2]
    let y : Fin 2 → ℚ := ![3, 4]
    (-1 : ℚ) ^ (1 * 2) * (dualCauchyStarMatrix u v).det =
        (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, (u i - u j)) *
          (∏ i : Fin 1, ∏ j ∈ Finset.Ioi i, (v i - v j)) *
          (∏ i : Fin 2, ∏ j : Fin 1, (1 + u i * v j)) ∧
      (-1 : ℚ) ^ (1 * 2) * (dualCauchyStarMatrix u v).det = (-176 : ℚ) ∧
      (∏ i : Fin 2, ∏ j : Fin 2, (1 + x i * y j)) =
        (∑ μ ∈ boundedYoungDiagrams 2 2,
          MvPolynomial.aeval x (TauCeti.diagramSchurPoly 2 ℚ μ) *
            MvPolynomial.aeval y (TauCeti.diagramSchurPoly 2 ℚ μ.transpose)) ∧
      (∏ i : Fin 2, ∏ j : Fin 2, (1 + x i * y j)) =
        (∑ k ∈ Finset.range (2 * 2 + 1), ∑ ν : k.Partition,
          MvPolynomial.aeval x (TauCeti.schurPoly (Fin 2) ℚ ν) *
            MvPolynomial.aeval y (TauCeti.schurPoly (Fin 2) ℚ ν.conjugate)) ∧
      (∏ i : Fin 2, ∏ j : Fin 2, (1 + x i * y j)) = (1260 : ℚ) := by
  intro u v x y
  have h1 := det_dualCauchyStarMatrix u v
  have hval1 :
      (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, (u i - u j)) *
        (∏ i : Fin 1, ∏ j ∈ Finset.Ioi i, (v i - v j)) *
        (∏ i : Fin 2, ∏ j : Fin 1, (1 + u i * v j)) = (-176 : ℚ) := by
    rw [Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_two,
      show (Finset.Ioi (0 : Fin 2) : Finset (Fin 2)) = {1} by decide,
      show (Finset.Ioi (1 : Fin 2) : Finset (Fin 2)) = ∅ by decide,
      show (Finset.Ioi (0 : Fin 1) : Finset (Fin 1)) = ∅ by decide,
      Finset.prod_singleton, Finset.prod_empty, Fin.prod_univ_one, Fin.prod_univ_one]
    norm_num [u, v]
  have h2 := dualCauchy_prod_one_add_eq_sum_youngDiagram x y
  have h3 := dualCauchy_prod_one_add_eq_sum_schur (R := ℚ) x y
  simp only [Fintype.card_fin] at h3
  have hval2 : (∏ i : Fin 2, ∏ j : Fin 2, (1 + x i * y j)) = (1260 : ℚ) := by
    rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    change ((1 + 1 * 3) * (1 + 1 * 4)) * ((1 + 2 * 3) * (1 + 2 * 4)) = (1260 : ℚ)
    norm_num
  exact ⟨h1, h1.trans hval1, h2, h3, hval2⟩

end DualCauchyLGVProof

end Papers.arxiv_2003_09215
