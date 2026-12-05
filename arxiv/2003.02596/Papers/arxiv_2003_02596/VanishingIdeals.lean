module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kabat, Beata Strycharz-Szemberg,
   "Diminished Fermat-type arrangements and unexpected curves", arXiv:2003.02596v1,
   https://arxiv.org/abs/2003.02596v1, DOI: https://doi.org/10.5802/crmath.77. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_02596.Arrangements

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Vanishing Ideals of Diminished Fermat Point Configurations

Homogeneous vanishing ideals of the diminished Fermat grids `Y_m = W_{2m} \ W_m`, the coordinate
points `X = {X₁, X₂, X₃}`, and the diminished Fermat point sets `Z_m = Y_m ∪ X` from Kabat and
Strycharz-Szemberg's paper *Diminished Fermat-type arrangements and unexpected curves*
(`arXiv:2003.02596v1`, 2020-03-05; DOI `10.5802/crmath.77`, 2020-09-14).

## Main declarations

- `vanishingIdeal_diminishedGrid_eq_span`, `linearIndependent_yGenPoly`,
  `isAlmostCompleteIntersection_vanishingIdeal_diminishedGrid`,
  `vanishingIdeal_diminishedGrid_three`,
  `isAlmostCompleteIntersection_vanishingIdeal_diminishedGrid_three`.
- `vanishingIdeal_coordPoints`, `vanishingIdeal_diminishedPoints_eq_inf`,
  `vanishingIdeal_diminishedPoints_eq_span`, `vanishingIdeal_diminishedPoints_three`,
  `linearIndependent_zGenPoly`, `finrank_idealHomogPiece_vanishingIdeal_diminishedPoints`,
  `imposesIndependentConditions_diminishedPoints_three`.
- `fermatGridGen`, `vanishingIdeal_fermatGrid_eq_span`,
  `not_isAlmostCompleteIntersection_vanishingIdeal_fermatGrid`.

## Source correspondence

- `vanishingIdeal_diminishedGrid_three`,
  `isAlmostCompleteIntersection_vanishingIdeal_diminishedGrid_three`,
  `not_isAlmostCompleteIntersection_vanishingIdeal_fermatGrid`: Lemma 1.
- `vanishingIdeal_diminishedPoints_eq_inf`, `vanishingIdeal_diminishedPoints_three`:
  Eq. (2) and Lemma 2.
- `imposesIndependentConditions_diminishedPoints_three`: Corollary 3.
- `vanishingIdeal_diminishedGrid_eq_span`,
  `isAlmostCompleteIntersection_vanishingIdeal_diminishedGrid`: Lemma 6.
- `vanishingIdeal_diminishedPoints_eq_span`, `linearIndependent_zGenPoly`,
  `finrank_idealHomogPiece_vanishingIdeal_diminishedPoints`: Lemma 7.

## Formalization notes

- In the proof of Lemma 2 (`Diminished_Fermat.tex:224-233`, referenced in Lemma 7 at `:340-342`),
  writing `F = α f₁ + β f₂ + γ f₃ ∈ I(Z_m)` with `f₁ = x^{2m} - y^{2m}` does not yield
  `β(1 : 0 : 0) = 0` or `(-α + γ - β)(0 : 0 : 1) = 0`; the proof uses the equivalent generating
  basis with `f₁' = y^{2m} - z^{2m}` (`span_yGenPoly_eq_alt`). See `Papers.arxiv_2003_02596.Errata`.

All definitions and theorems are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2003_02596

open MvPolynomial
open PaperLib
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Vanishing ideal of `Y_m = W_{2m} \ W_m` -/

private lemma yGenPoly_mem_vanishingIdeal {m : ℕ} (k : Fin 3) :
    yGenPoly m k ∈ Projectivization.vanishingIdeal (diminishedGrid m) := by
  rw [Projectivization.mem_vanishingIdeal_iff_of_isHomogeneous (yGenPoly_isHomogeneous m k)]
  intro P hP
  rw [mem_diminishedGrid_iff, mem_fermatGrid_iff, mem_fermatGrid_iff] at hP
  rcases hP with ⟨⟨h201, h202⟩, hnot⟩
  have hsq0 : (P.rep 0 ^ m) ^ 2 = (P.rep 2 ^ m) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm m 2, h202]
  have hsq1 : (P.rep 1 ^ m) ^ 2 = (P.rep 2 ^ m) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm m 2, ← h201, h202]
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;> rw [yGenPoly_apply, yGenPolyR_def] <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_sub, map_mul, map_add, map_pow, eval_X]
  · exact sub_eq_zero.mpr h201
  · exact sub_eq_zero.mpr h202
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq0 with h0 | h0 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq1 with h1 | h1
    · exact False.elim (hnot ⟨h0.trans h1.symm, h0⟩)
    · rw [h1, neg_add_cancel, mul_zero]
    · rw [h0, neg_add_cancel, zero_mul]
    · rw [h0, neg_add_cancel, zero_mul]

private noncomputable def block (m : ℕ) (r : Fin 3 → Fin m) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ := by
  classical
  exact ∑ s ∈ F.support.filter (fun s : Fin 3 →₀ ℕ ↦ ∀ i, s i % m = r i),
    monomial s (F.coeff s)

private lemma sum_block {m : ℕ} (hm : 1 ≤ m) (F : MvPolynomial (Fin 3) ℂ) :
    ∑ r : Fin 3 → Fin m, block m r F = F := by
  classical
  let rem : (Fin 3 →₀ ℕ) → (Fin 3 → Fin m) := fun s i ↦ ⟨s i % m, Nat.mod_lt (s i) hm⟩
  have hblk : ∀ r : Fin 3 → Fin m, block m r F =
      ∑ s ∈ F.support with rem s = r, monomial s (F.coeff s) := fun r ↦ by
    rw [block]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext s; simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    exact ⟨fun h ↦ funext fun i ↦ Fin.ext (h i), fun h i ↦ congrArg Fin.val (congrFun h i)⟩
  simp_rw [hblk]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
  exact F.as_sum.symm

private lemma dvd_sub_add_iff_mod_eq {m r s : ℕ} (hr : r < m) :
    m ∣ (m - r + s) ↔ s % m = r := by
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le r) hr
  conv_lhs => rw [← Nat.div_add_mod s m]
  rw [show m - r + (m * (s / m) + s % m) = m * (s / m) + (m - r + s % m) by omega,
    Nat.dvd_add_right (dvd_mul_right m (s / m))]
  have hs : s % m < m := Nat.mod_lt s hm0
  constructor
  · rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
    have hk2 : k < 2 := by
      by_contra h
      have : 2 * m ≤ m * k := by nlinarith
      omega
    have hk1 : k = 1 := by omega
    subst hk1; omega
  · intro h; rw [show m - r + s % m = m by omega]

private lemma eval_block_eq_zero_of_forall {m : ℕ} (hm : 1 ≤ m) (r₀ : Fin 3 → Fin m)
    (F : MvPolynomial (Fin 3) ℂ) (v : Fin 3 → ℂ)
    (heval_zero : ∀ a : Fin 3 → Fin m, eval (fun i ↦ zetaM m ^ (a i : ℕ) * v i) F = 0) :
    eval v (block m r₀ F) = 0 := by
  classical
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  let ζ := zetaM m
  have hζ : IsPrimitiveRoot ζ m := isPrimitiveRoot_zetaM hm0
  have hsum_zero : ∑ a : Fin 3 → Fin m,
      (∏ i : Fin 3, (ζ ^ (m - (r₀ i : ℕ))) ^ (a i : ℕ)) *
        eval (fun i ↦ ζ ^ (a i : ℕ) * v i) F = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by rw [heval_zero a, mul_zero]
  have hcalc : ∑ a : Fin 3 → Fin m,
      (∏ i : Fin 3, (ζ ^ (m - (r₀ i : ℕ))) ^ (a i : ℕ)) *
        eval (fun i ↦ ζ ^ (a i : ℕ) * v i) F =
      (m : ℂ) ^ 3 * eval v (block m r₀ F) := by
    have heval_exp : ∀ (a : Fin 3 → Fin m) (s : Fin 3 →₀ ℕ),
        eval (fun i ↦ ζ ^ (a i : ℕ) * v i) (monomial s (F.coeff s)) =
          F.coeff s * (∏ i : Fin 3, v i ^ s i) * ∏ i : Fin 3, (ζ ^ s i) ^ (a i : ℕ) := by
      intro a s
      rw [eval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
        (fun _ _ ↦ pow_zero _)]
      simp only [mul_pow, Finset.prod_mul_distrib]
      have hswap : ∏ i : Fin 3, (ζ ^ (a i : ℕ)) ^ s i =
          ∏ i : Fin 3, (ζ ^ s i) ^ (a i : ℕ) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm, pow_mul]
      rw [hswap]; ring
    conv_lhs =>
      arg 2; ext a
      rw [show F = ∑ s ∈ F.support, monomial s (F.coeff s) from F.as_sum, map_sum,
        Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ s ∈ F.support,
        ∑ a : Fin 3 → Fin m, (∏ i : Fin 3, (ζ ^ (m - (r₀ i : ℕ))) ^ (a i : ℕ)) *
          eval (fun i ↦ ζ ^ (a i : ℕ) * v i) (monomial s (F.coeff s)) =
          if (∀ i : Fin 3, s i % m = (r₀ i : ℕ)) then
            (m : ℂ) ^ 3 * eval v (monomial s (F.coeff s))
          else 0 := by
      intro s _
      simp_rw [heval_exp]
      have hreord : ∀ a : Fin 3 → Fin m,
          (∏ i : Fin 3, (ζ ^ (m - (r₀ i : ℕ))) ^ (a i : ℕ)) *
            (F.coeff s * (∏ i : Fin 3, v i ^ s i) * ∏ i : Fin 3, (ζ ^ s i) ^ (a i : ℕ)) =
          (F.coeff s * ∏ i : Fin 3, v i ^ s i) *
            ∏ i : Fin 3, (ζ ^ (m - (r₀ i : ℕ) + s i)) ^ (a i : ℕ) := fun a ↦ by
        rw [← mul_assoc, mul_comm (∏ i : Fin 3, _), mul_assoc, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← mul_pow, ← pow_add]
      simp_rw [hreord, ← Finset.mul_sum, hζ.sum_prod_pow_pow_eq]
      have hprod_ite : (∏ i : Fin 3, if m ∣ m - (r₀ i : ℕ) + s i then (m : ℂ) else 0) =
          if (∀ i : Fin 3, s i % m = (r₀ i : ℕ)) then (m : ℂ) ^ 3 else 0 := by
        simp_rw [dvd_sub_add_iff_mod_eq (r₀ _).isLt]
        by_cases h : ∀ i : Fin 3, s i % m = (r₀ i : ℕ)
        · simp [h]
        · rw [ite_eq_right_iff.mpr fun hx ↦ absurd hx h]
          push Not at h; obtain ⟨i₀, hi₀⟩ := h
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [hprod_ite]
      split_ifs
      · rw [eval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
          (fun _ _ ↦ pow_zero _)]; ring
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, block, map_sum, Finset.mul_sum]
  rw [hcalc] at hsum_zero
  exact (mul_eq_zero.mp hsum_zero).resolve_left (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hm0))

private lemma eval_block_eq_zero {m : ℕ} (hm : 1 ≤ m) (r₀ : Fin 3 → Fin m)
    {F : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hF : F.IsHomogeneous d)
    (hmem : F ∈ Projectivization.vanishingIdeal (diminishedGrid m))
    {v : Fin 3 → ℂ} (hv : v ≠ 0) (hvmem : Projectivization.mk ℂ v hv ∈ diminishedGrid m) :
    eval v (block m r₀ F) = 0 := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  let ζ := zetaM m
  have hζ : IsPrimitiveRoot ζ m := isPrimitiveRoot_zetaM hm0
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm0
  have hζm : ζ ^ m = 1 := hζ.pow_eq_one
  refine eval_block_eq_zero_of_forall hm r₀ F v fun a ↦ ?_
  let v' : Fin 3 → ℂ := fun i ↦ ζ ^ (a i : ℕ) * v i
  have hv' : v' ≠ 0 := fun h ↦ hv (funext fun i ↦
    (mul_eq_zero.mp (congrFun h i)).resolve_left (pow_ne_zero _ hζ0))
  have hpowm : ∀ i : Fin 3, v' i ^ m = v i ^ m := fun i ↦ by
    dsimp [v']; rw [mul_pow, ← pow_mul, mul_comm (a i : ℕ) m, pow_mul, hζm, one_pow, one_mul]
  have hpow2m : ∀ i : Fin 3, v' i ^ (2 * m) = v i ^ (2 * m) := fun i ↦ by
    rw [mul_comm 2 m, pow_mul, pow_mul, hpowm i]
  have hv'mem : Projectivization.mk ℂ v' hv' ∈ diminishedGrid m := by
    rw [mem_diminishedGrid_iff, mk_mem_fermatGrid_iff, mk_mem_fermatGrid_iff] at hvmem ⊢
    simpa only [hpow2m, hpowm] using hvmem
  exact (Projectivization.mem_vanishingIdeal_iff_forall_mk_of_isHomogeneous hF).mp
    hmem v' hv' hv'mem

private lemma eval_aeval_eq (v : Fin 3 → ℂ) (g : Fin 3 → MvPolynomial (Fin 3) ℂ)
    (P : MvPolynomial (Fin 3) ℂ) :
    eval v (aeval g P) = eval (fun i ↦ eval v (g i)) P := by
  have hcomp : (aeval v).comp (aeval g) = aeval fun i ↦ eval v (g i) :=
    algHom_ext fun i ↦ by simp
  simpa using AlgHom.congr_fun hcomp P

private noncomputable def compressed (m : ℕ) (r₀ : Fin 3 → Fin m) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ := by
  classical
  exact ∑ s ∈ F.support.filter (fun s : Fin 3 →₀ ℕ ↦ ∀ i, s i % m = r₀ i),
    monomial (Finsupp.equivFunOnFinite.symm (fun i ↦ s i / m)) (F.coeff s)

private lemma compressed_isHomogeneous {m d : ℕ} (hm : 1 ≤ m) (r₀ : Fin 3 → Fin m)
    {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous d) :
    (compressed m r₀ F).IsHomogeneous ((d - ∑ i : Fin 3, (r₀ i : ℕ)) / m) := by
  classical
  rw [compressed]
  refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [Finset.mem_filter] at hs
  refine isHomogeneous_monomial _ ?_
  have hdeg : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hF (mem_support_iff.mp hs.1)
  let q : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ s i / m)
  have hqdeg : q.degree = ∑ i : Fin 3, s i / m := by
    change ∑ i ∈ q.support, q i = ∑ i : Fin 3, s i / m
    rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi]]
    simp [q, Finsupp.equivFunOnFinite_symm_apply_apply]
  have hsum : m * q.degree + ∑ i : Fin 3, (r₀ i : ℕ) = d := by
    rw [hqdeg, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hdiv : ∑ i : Fin 3, (m * (s i / m) + (r₀ i : ℕ)) = ∑ i : Fin 3, s i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← hs.2 i, Nat.div_add_mod]
    rw [hdiv]
    calc ∑ i : Fin 3, s i = ∑ i ∈ s.support, s i :=
          (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi]).symm
      _ = d := hdeg
  have hsub : m * q.degree = d - ∑ i : Fin 3, (r₀ i : ℕ) := by omega
  rw [← hsub, Nat.mul_div_cancel_left _ hm]

private lemma block_eq_prod_X_mul_aeval_compressed {m : ℕ} (r₀ : Fin 3 → Fin m)
    (F : MvPolynomial (Fin 3) ℂ) :
    block m r₀ F = (∏ i : Fin 3, X i ^ (r₀ i : ℕ)) *
      aeval (fun i : Fin 3 ↦ X i ^ m) (compressed m r₀ F) := by
  classical
  rw [block, compressed, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_filter] at hs
  apply MvPolynomial.funext; intro x
  simp only [map_mul, map_prod, map_pow, eval_X, eval_monomial, eval_aeval_eq]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, ← pow_add, ← hs.2 i, add_comm, Nat.div_add_mod]

private lemma compressed_eval_signs_eq_zero {m d : ℕ} (hm : 1 ≤ m) (r₀ : Fin 3 → Fin m)
    {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous d)
    (hmem : F ∈ Projectivization.vanishingIdeal (diminishedGrid m))
    {w : Fin 3 → ℂ} (hw0 : w 0 = 1) (hw : ∀ i, w i = 1 ∨ w i = -1)
    (hne : w 1 = -1 ∨ w 2 = -1) :
    eval w (compressed m r₀ F) = 0 := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  let v : Fin 3 → ℂ := fun i ↦ if w i = 1 then 1 else zetaM (2 * m)
  have hzeta0 : zetaM (2 * m) ≠ 0 :=
    (isPrimitiveRoot_zetaM (mul_ne_zero (by decide) hm0)).ne_zero (mul_ne_zero (by decide) hm0)
  have hv0 : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp [v, hw0] at h0
  have hv_ne : ∀ i, v i ≠ 0 := fun i ↦ by dsimp [v]; split_ifs <;> [exact one_ne_zero; exact hzeta0]
  have hpowm : ∀ i, v i ^ m = w i := fun i ↦ by
    dsimp [v]; rcases hw i with h1 | hneg
    · simp [h1]
    · have hne1 : (-1 : ℂ) ≠ 1 := by norm_num
      simp [hneg, hne1, zetaM_two_mul_pow hm0]
  have hpow2m : ∀ i, v i ^ (2 * m) = 1 := fun i ↦ by
    rw [mul_comm 2 m, pow_mul, hpowm i]
    rcases hw i with h | h <;> simp [h]
  have hv_mem : Projectivization.mk ℂ v hv0 ∈ diminishedGrid m := by
    rw [mem_diminishedGrid_iff, mk_mem_fermatGrid_iff, mk_mem_fermatGrid_iff]
    refine ⟨⟨by rw [hpow2m 0, hpow2m 1], by rw [hpow2m 0, hpow2m 2]⟩, fun ⟨h01, h02⟩ ↦ ?_⟩
    rw [hpowm 0, hpowm 1] at h01
    rw [hpowm 0, hpowm 2] at h02
    rw [hw0] at h01 h02
    rcases hne with h1 | h2
    · rw [h1] at h01; norm_num at h01
    · rw [h2] at h02; norm_num at h02
  have hblk0 := eval_block_eq_zero hm r₀ hF hmem hv0 hv_mem
  rw [block_eq_prod_X_mul_aeval_compressed, map_mul, map_prod, eval_aeval_eq] at hblk0
  simp only [map_pow, eval_X, hpowm] at hblk0
  have hpref : ∏ i : Fin 3, v i ^ (r₀ i : ℕ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hv_ne i)
  exact (mul_eq_zero.mp hblk0).resolve_left hpref

private noncomputable def reduceExp (s : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![s 0 + 2 * (s 1 / 2) + 2 * (s 2 / 2), s 1 % 2, s 2 % 2]

private lemma reduceExp_degree (s : Fin 3 →₀ ℕ) : (reduceExp s).degree = s.degree := by
  have hdeg : ∀ t : Fin 3 →₀ ℕ, t.degree = t 0 + t 1 + t 2 := fun t ↦ by
    change ∑ i ∈ t.support, t i = t 0 + t 1 + t 2
    rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi], Fin.sum_univ_three, add_assoc]
  rw [hdeg (reduceExp s), hdeg s]
  simp only [reduceExp, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have h1 := Nat.div_add_mod (s 1) 2
  have h2 := Nat.div_add_mod (s 2) 2
  omega

private noncomputable def reduceModSq (P : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  ∑ s ∈ P.support, monomial (reduceExp s) (P.coeff s)

private lemma reduceModSq_isHomogeneous {P : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hP : P.IsHomogeneous d) : (reduceModSq P).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun s hs ↦
    isHomogeneous_monomial _ (by
      rw [reduceExp_degree, Finsupp.degree_eq_weight_one]
      exact hP (mem_support_iff.mp hs))

private lemma reduceModSq_support_le (P : MvPolynomial (Fin 3) ℂ) {t : Fin 3 →₀ ℕ}
    (ht : t ∈ (reduceModSq P).support) : t 1 ≤ 1 ∧ t 2 ≤ 1 := by
  rw [mem_support_iff, reduceModSq, coeff_sum] at ht
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  rw [coeff_monomial] at hs
  split_ifs at hs with heq
  · subst heq; simp only [reduceExp, Finsupp.equivFunOnFinite_symm_apply_apply,
      Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨Nat.lt_succ_iff.mp (Nat.mod_lt (s 1) (by decide)),
      Nat.lt_succ_iff.mp (Nat.mod_lt (s 2) (by decide))⟩
  · exact absurd rfl hs

private lemma sub_reduceModSq_mem_ideal (P : MvPolynomial (Fin 3) ℂ) :
    P - reduceModSq P ∈
      Ideal.span ({X 0 ^ 2 - X 1 ^ 2, X 0 ^ 2 - X 2 ^ 2} : Set (MvPolynomial (Fin 3) ℂ)) := by
  let J : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {X 0 ^ 2 - X 1 ^ 2, X 0 ^ 2 - X 2 ^ 2}
  change P - reduceModSq P ∈ J
  nth_rw 1 [P.as_sum]
  rw [reduceModSq, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem J fun s _ ↦ ?_
  have hs1 : monomial s (P.coeff s) = C (P.coeff s) * X 0 ^ s 0 * X 1 ^ (s 1 % 2) *
      X 2 ^ (s 2 % 2) * ((X 1 ^ 2) ^ (s 1 / 2) * (X 2 ^ 2) ^ (s 2 / 2)) := by
    apply MvPolynomial.funext; intro x
    simp only [eval_monomial, map_mul, map_pow, eval_C, eval_X]
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_three]
    have h1 : x 1 ^ s 1 = x 1 ^ (s 1 % 2) * (x 1 ^ 2) ^ (s 1 / 2) := by
      rw [← pow_mul, ← pow_add, add_comm, Nat.div_add_mod]
    have h2 : x 2 ^ s 2 = x 2 ^ (s 2 % 2) * (x 2 ^ 2) ^ (s 2 / 2) := by
      rw [← pow_mul, ← pow_add, add_comm, Nat.div_add_mod]
    rw [h1, h2]; ring
  have hs2 : monomial (reduceExp s) (P.coeff s) = C (P.coeff s) * X 0 ^ s 0 *
      X 1 ^ (s 1 % 2) * X 2 ^ (s 2 % 2) * ((X 0 ^ 2) ^ (s 1 / 2) * (X 0 ^ 2) ^ (s 2 / 2)) := by
    apply MvPolynomial.funext; intro x
    simp only [eval_monomial, map_mul, map_pow, eval_C, eval_X]
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_three]
    simp only [reduceExp, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, pow_add, pow_mul]
    ring
  rw [hs1, hs2, ← mul_sub]
  refine Ideal.mul_mem_left J _ ?_
  have hid : (X 1 ^ 2 : MvPolynomial (Fin 3) ℂ) ^ (s 1 / 2) * (X 2 ^ 2) ^ (s 2 / 2) -
      (X 0 ^ 2) ^ (s 1 / 2) * (X 0 ^ 2) ^ (s 2 / 2) =
      ((X 1 ^ 2) ^ (s 1 / 2) - (X 0 ^ 2) ^ (s 1 / 2)) * (X 2 ^ 2) ^ (s 2 / 2) +
      (X 0 ^ 2) ^ (s 1 / 2) * ((X 2 ^ 2) ^ (s 2 / 2) - (X 0 ^ 2) ^ (s 2 / 2)) := by ring
  rw [hid]
  have hdvd1 : (X 1 ^ 2 - X 0 ^ 2 : MvPolynomial (Fin 3) ℂ) ∣
      (X 1 ^ 2) ^ (s 1 / 2) - (X 0 ^ 2) ^ (s 1 / 2) :=
    sub_dvd_pow_sub_pow _ _ _
  have hdvd2 : (X 2 ^ 2 - X 0 ^ 2 : MvPolynomial (Fin 3) ℂ) ∣
      (X 2 ^ 2) ^ (s 2 / 2) - (X 0 ^ 2) ^ (s 2 / 2) :=
    sub_dvd_pow_sub_pow _ _ _
  have hmem1 : X 1 ^ 2 - X 0 ^ 2 ∈ J := by
    rw [← neg_sub (X 0 ^ 2) (X 1 ^ 2)]
    exact J.neg_mem (Ideal.subset_span (by simp))
  have hmem2 : X 2 ^ 2 - X 0 ^ 2 ∈ J := by
    rw [← neg_sub (X 0 ^ 2) (X 2 ^ 2)]
    exact J.neg_mem (Ideal.subset_span (by simp))
  obtain ⟨q₁, hq₁⟩ := hdvd1
  obtain ⟨q₂, hq₂⟩ := hdvd2
  exact J.add_mem (J.mul_mem_right _ (hq₁ ▸ J.mul_mem_right _ hmem1))
    (J.mul_mem_left _ (hq₂ ▸ J.mul_mem_right _ hmem2))

private lemma monomial_exp3_eq (a b c : ℕ) (r : ℂ) :
    monomial (Finsupp.equivFunOnFinite.symm ![a, b, c]) r =
      C r * X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  apply MvPolynomial.funext; intro x
  simp only [eval_monomial, map_mul, map_pow, eval_C, eval_X]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_three]
  simp [Finsupp.equivFunOnFinite_symm_apply_apply, mul_assoc]

private lemma mem_compressed_ideal_of_eval_eq_zero {P : MvPolynomial (Fin 3) ℂ} {d' : ℕ}
    (hP : P.IsHomogeneous d')
    (h1 : eval ![1, 1, -1] P = 0) (h2 : eval ![1, -1, 1] P = 0)
    (h3 : eval ![1, -1, -1] P = 0) :
    P ∈ Ideal.span ({X 0 ^ 2 - X 1 ^ 2, X 0 ^ 2 - X 2 ^ 2,
      (X 0 + X 2) * (X 1 + X 2)} : Set (MvPolynomial (Fin 3) ℂ)) := by
  let I₀ : Ideal (MvPolynomial (Fin 3) ℂ) :=
    Ideal.span {X 0 ^ 2 - X 1 ^ 2, X 0 ^ 2 - X 2 ^ 2, (X 0 + X 2) * (X 1 + X 2)}
  set Q := reduceModSq P
  have hsub_mem : P - Q ∈ I₀ :=
    (Ideal.span_mono (by intro x hx; rcases hx with rfl | rfl <;> simp))
      (sub_reduceModSq_mem_ideal P)
  have hdiff_eval : ∀ w : Fin 3 → ℂ, (∀ i, w i = 1 ∨ w i = -1) →
      eval w (P - Q) = 0 := fun w hw ↦ by
    have hsq : ∀ i : Fin 3, w i ^ 2 = 1 := fun i ↦ by rcases hw i with h | h <;> simp [h]
    have hspan : P - Q ∈
        Ideal.span ({X 0 ^ 2 - X 1 ^ 2, X 0 ^ 2 - X 2 ^ 2} : Set (MvPolynomial (Fin 3) ℂ)) :=
      sub_reduceModSq_mem_ideal P
    refine Submodule.span_induction (fun G hG ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [smul_eq_mul, ha]) hspan
    rcases hG with rfl | rfl <;> simp [hsq 0, hsq 1, hsq 2]
  have hQ_eval : ∀ w : Fin 3 → ℂ, (∀ i, w i = 1 ∨ w i = -1) → eval w P = 0 →
      eval w Q = 0 := fun w hw hPw ↦ by
    have hd := hdiff_eval w hw
    rw [map_sub, hPw, zero_sub, neg_eq_zero] at hd
    exact hd
  have hQ1 : eval ![1, 1, -1] Q = 0 := hQ_eval ![1, 1, -1] (fun i ↦ by fin_cases i <;> simp) h1
  have hQ2 : eval ![1, -1, 1] Q = 0 := hQ_eval ![1, -1, 1] (fun i ↦ by fin_cases i <;> simp) h2
  have hQ3 : eval ![1, -1, -1] Q = 0 := hQ_eval ![1, -1, -1] (fun i ↦ by fin_cases i <;> simp) h3
  have hQhom : Q.IsHomogeneous d' := reduceModSq_isHomogeneous hP
  have hQdeg : ∀ t ∈ Q.support, t 0 + t 1 + t 2 = d' ∧ t 1 ≤ 1 ∧ t 2 ≤ 1 := fun t ht ↦ by
    have htd : t.degree = d' := by
      rw [Finsupp.degree_eq_weight_one]; exact hQhom (mem_support_iff.mp ht)
    have hsum : t.degree = t 0 + t 1 + t 2 := by
      change ∑ i ∈ t.support, t i = t 0 + t 1 + t 2
      rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi], Fin.sum_univ_three, add_assoc]
    rw [hsum] at htd
    exact ⟨htd, reduceModSq_support_le P ht⟩
  have hQI : Q ∈ I₀ := by
    rcases Nat.lt_trichotomy d' 1 with hd0 | hd1 | hd2
    · have hd0' : d' = 0 := by omega
      subst hd0'
      have hsub : Q.support ⊆ ({0} : Finset (Fin 3 →₀ ℕ)) := fun t ht ↦ by
        obtain ⟨hdeg, _⟩ := hQdeg t ht
        rw [Finset.mem_singleton]
        ext i; fin_cases i <;> simp <;> omega
      have hQeq : Q = C (Q.coeff 0) := by
        conv_lhs =>
          rw [Q.as_sum, Finset.sum_subset hsub fun t _ hnt ↦ by
            rw [Finsupp.notMem_support_iff.mp hnt, map_zero], Finset.sum_singleton]
        simp [monomial_zero']
      rw [hQeq, eval_C] at hQ1
      rw [hQeq, hQ1, map_zero]; exact I₀.zero_mem
    · subst hd1
      let e0 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 0, 0]
      let e1 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 1, 0]
      let e2 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 0, 1]
      have hsub : Q.support ⊆ {e0, e1, e2} := fun t ht ↦ by
        obtain ⟨hdeg, ht1, ht2⟩ := hQdeg t ht
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hcases : (t 0 = 1 ∧ t 1 = 0 ∧ t 2 = 0) ∨ (t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 0) ∨
            (t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 1) := by omega
        rcases hcases with ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩
        · left; ext i; fin_cases i <;> simp [e0, h0, h1', h2']
        · right; left; ext i; fin_cases i <;> simp [e1, h0, h1', h2']
        · right; right; ext i; fin_cases i <;> simp [e2, h0, h1', h2']
      have he01 : e0 ≠ e1 := fun h ↦ by
        have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp [e0, e1] at this
      have he02 : e0 ≠ e2 := fun h ↦ by
        have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp [e0, e2] at this
      have he12 : e1 ≠ e2 := fun h ↦ by
        have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp [e1, e2] at this
      have hQeq : Q = C (Q.coeff e0) * X 0 + C (Q.coeff e1) * X 1 + C (Q.coeff e2) * X 2 := by
        conv_lhs =>
          rw [Q.as_sum, Finset.sum_subset hsub fun t _ hnt ↦ by
            rw [Finsupp.notMem_support_iff.mp hnt, map_zero]]
        rw [Finset.sum_insert (by simp [he01, he02]), Finset.sum_insert (by simp [he12]),
          Finset.sum_singleton]
        simp only [e0, e1, e2, monomial_exp3_eq, pow_one, pow_zero, mul_one]; ring
      rw [hQeq] at hQ1 hQ2 hQ3
      simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_one, mul_neg] at hQ1 hQ2 hQ3
      have ha0 : Q.coeff e0 = 0 := by linear_combination (hQ1 + hQ2) / 2
      have ha1 : Q.coeff e1 = 0 := by linear_combination (hQ1 - hQ3) / 2
      have ha2 : Q.coeff e2 = 0 := by linear_combination (hQ2 - hQ3) / 2
      rw [hQeq, ha0, ha1, ha2]; simp [I₀.zero_mem]
    · have hd2' : 2 ≤ d' := hd2
      let s00 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![d', 0, 0]
      let s10 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![d' - 1, 1, 0]
      let s01 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![d' - 1, 0, 1]
      let s11 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![d' - 2, 1, 1]
      have hsub : Q.support ⊆ {s00, s10, s01, s11} := fun t ht ↦ by
        obtain ⟨hdeg, ht1, ht2⟩ := hQdeg t ht
        simp only [Finset.mem_insert, Finset.mem_singleton]
        interval_cases h1v : t 1 <;> interval_cases h2v : t 2
        · left; ext i; fin_cases i <;> simp [s00, h1v, h2v]; omega
        · right; right; left; ext i; fin_cases i <;> simp [s01, h1v, h2v]; omega
        · right; left; ext i; fin_cases i <;> simp [s10, h1v, h2v]; omega
        · right; right; right; ext i; fin_cases i <;> simp [s11, h1v, h2v]; omega
      have hs00_10 : s00 ≠ s10 := fun h ↦ by
        have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp [s00, s10] at this
      have hs00_01 : s00 ≠ s01 := fun h ↦ by
        have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h; simp [s00, s01] at this
      have hs00_11 : s00 ≠ s11 := fun h ↦ by
        have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp [s00, s11] at this
      have hs10_01 : s10 ≠ s01 := fun h ↦ by
        have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp [s10, s01] at this
      have hs10_11 : s10 ≠ s11 := fun h ↦ by
        have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h; simp [s10, s11] at this
      have hs01_11 : s01 ≠ s11 := fun h ↦ by
        have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp [s01, s11] at this
      have hQeq : Q = C (Q.coeff s00) * X 0 ^ d' + C (Q.coeff s10) * X 0 ^ (d' - 1) * X 1 +
          C (Q.coeff s01) * X 0 ^ (d' - 1) * X 2 +
          C (Q.coeff s11) * X 0 ^ (d' - 2) * X 1 * X 2 := by
        conv_lhs =>
          rw [Q.as_sum, Finset.sum_subset hsub fun t _ hnt ↦ by
            rw [Finsupp.notMem_support_iff.mp hnt, map_zero]]
        rw [Finset.sum_insert (by simp [hs00_10, hs00_01, hs00_11]),
          Finset.sum_insert (by simp [hs10_01, hs10_11]),
          Finset.sum_insert (by simp [hs01_11]), Finset.sum_singleton]
        simp only [s00, s10, s01, s11, monomial_exp3_eq, pow_one, pow_zero, mul_one]; ring
      rw [hQeq] at hQ1 hQ2 hQ3
      simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one, mul_neg] at hQ1 hQ2 hQ3
      have hc10 : Q.coeff s10 = Q.coeff s00 := by linear_combination -(hQ2 + hQ3) / 2
      have hc01 : Q.coeff s01 = Q.coeff s00 := by linear_combination -(hQ1 + hQ3) / 2
      have hc11 : Q.coeff s11 = Q.coeff s00 := by linear_combination -(hQ1 + hQ2) / 2
      have hQfactor : Q = C (Q.coeff s00) * X 0 ^ (d' - 2) *
          ((X 0 + X 2) * (X 1 + X 2) + (X 0 ^ 2 - X 2 ^ 2)) := by
        obtain ⟨k, rfl⟩ : ∃ k, d' = k + 2 := ⟨d' - 2, by omega⟩
        conv_lhs => rw [hQeq, hc10, hc01, hc11]
        simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega, pow_succ]
        ring
      rw [hQfactor]
      refine I₀.mul_mem_left _ (I₀.add_mem (Ideal.subset_span (by simp))
        (Ideal.subset_span (by simp)))
  have hPeq : P = (P - Q) + Q := by ring
  rw [hPeq]; exact I₀.add_mem hsub_mem hQI

/-- For every `m ≥ 1`, the vanishing ideal `I(Y_m)` of the diminished Fermat grid
`Y_m = W_{2m} \ W_m` is generated in degree `2m` by `yGenPoly m`. -/
theorem vanishingIdeal_diminishedGrid_eq_span {m : ℕ} (hm : 1 ≤ m) :
    Projectivization.vanishingIdeal (diminishedGrid m) = Ideal.span (Set.range (yGenPoly m)) := by
  have hy0 : yGenPoly m 0 = X 0 ^ (2 * m) - X 1 ^ (2 * m) := by
    rw [yGenPoly_apply, yGenPolyR_def]; rfl
  have hy1 : yGenPoly m 1 = X 0 ^ (2 * m) - X 2 ^ (2 * m) := by
    rw [yGenPoly_apply, yGenPolyR_def]; rfl
  have hy2 : yGenPoly m 2 = (X 0 ^ m + X 2 ^ m) * (X 1 ^ m + X 2 ^ m) := by
    rw [yGenPoly_apply, yGenPolyR_def]; rfl
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro F hF
    rw [← sum_homogeneousComponent F]
    refine Ideal.sum_mem _ fun D _ ↦ ?_
    have hFD_hom : (homogeneousComponent D F).IsHomogeneous D :=
      homogeneousComponent_isHomogeneous D F
    have hFD_mem : homogeneousComponent D F ∈ Projectivization.vanishingIdeal (diminishedGrid m) :=
      homogeneousComponent_mem_of_mem (Projectivization.isHomogeneous_vanishingIdeal _) hF D
    rw [← sum_block hm (homogeneousComponent D F)]
    refine Ideal.sum_mem _ fun r₀ _ ↦ ?_
    let P := compressed m r₀ (homogeneousComponent D F)
    have hP_hom : P.IsHomogeneous ((D - ∑ i : Fin 3, (r₀ i : ℕ)) / m) :=
      compressed_isHomogeneous hm r₀ hFD_hom
    have hP_ideal : P ∈ Ideal.span ({X 0 ^ 2 - X 1 ^ 2, X 0 ^ 2 - X 2 ^ 2,
        (X 0 + X 2) * (X 1 + X 2)} : Set (MvPolynomial (Fin 3) ℂ)) :=
      mem_compressed_ideal_of_eval_eq_zero hP_hom
        (compressed_eval_signs_eq_zero hm r₀ hFD_hom hFD_mem (by simp)
          (fun i ↦ by fin_cases i <;> simp) (by simp))
        (compressed_eval_signs_eq_zero hm r₀ hFD_hom hFD_mem (by simp)
          (fun i ↦ by fin_cases i <;> simp) (by simp))
        (compressed_eval_signs_eq_zero hm r₀ hFD_hom hFD_mem (by simp)
          (fun i ↦ by fin_cases i <;> simp) (by simp))
    have haeval_mem : aeval (fun i : Fin 3 ↦ X i ^ m) P ∈ Ideal.span (Set.range (yGenPoly m)) := by
      refine Submodule.span_induction (fun G hG ↦ ?_) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Ideal.add_mem _ ha hb)
        (fun q _ _ ha ↦ by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha) hP_ideal
      have hpow2m : ∀ i : Fin 3, (X i ^ m : MvPolynomial (Fin 3) ℂ) ^ 2 = X i ^ (2 * m) :=
        fun i ↦ by rw [← pow_mul, mul_comm m 2]
      rcases hG with rfl | rfl | rfl
      · simp only [map_sub, map_pow, aeval_X, hpow2m]
        exact Ideal.subset_span ⟨0, hy0⟩
      · simp only [map_sub, map_pow, aeval_X, hpow2m]
        exact Ideal.subset_span ⟨1, hy1⟩
      · simp only [map_mul, map_add, aeval_X]
        exact Ideal.subset_span ⟨2, hy2⟩
    rw [block_eq_prod_X_mul_aeval_compressed]
    exact Ideal.mul_mem_left _ _ haeval_mem
  · rintro _ ⟨k, rfl⟩; exact yGenPoly_mem_vanishingIdeal k

/-- For every `m ≥ 1`, the three degree-`2m` generators `yGenPoly m` are `ℂ`-linearly
independent. -/
theorem linearIndependent_yGenPoly {m : ℕ} (hm : 1 ≤ m) : LinearIndependent ℂ (yGenPoly m) := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have h2m0 : 2 * m ≠ 0 := by omega
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hc' : c 0 • yGenPoly m 0 + c 1 • yGenPoly m 1 + c 2 • yGenPoly m 2 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hc
  rw [yGenPoly_def, yGenPolyR_def] at hc'
  have h0 : c 0 = 0 := by
    have he : -c 0 = 0 := by simpa [hm0, h2m0] using congrArg (eval ![0, 1, 0]) hc'
    exact neg_eq_zero.mp he
  have h1 : c 1 = 0 := by
    simpa [hm0, h2m0, h0] using congrArg (eval ![1, 0, 0]) hc'
  have h2 : c 2 = 0 := by
    have he := congrArg (eval ![1, 1, 1]) hc'
    simp only [smul_eq_C_mul, map_add, map_sub, map_mul, map_pow, map_zero, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, sub_self, mul_zero,
      zero_add] at he
    linear_combination he / 4
  fin_cases k <;> assumption

/-- For every `m ≥ 1`, `I(Y_m)` is an almost complete intersection in `ℂ[X₀, X₁, X₂]`. -/
theorem isAlmostCompleteIntersection_vanishingIdeal_diminishedGrid {m : ℕ} (hm : 1 ≤ m) :
    (Projectivization.vanishingIdeal (diminishedGrid m)).IsAlmostCompleteIntersection := by
  have hfin : (diminishedGrid m).Finite := diminishedGrid_finite hm
  have hne_set : (diminishedGrid m).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcard := diminishedGrid_ncard hm
    rw [hemp, Set.ncard_empty] at hcard
    nlinarith
  have hht : (Projectivization.vanishingIdeal (diminishedGrid m)).height = 2 :=
    Projectivization.height_vanishingIdeal hfin hne_set
  have hne_top : Projectivization.vanishingIdeal (diminishedGrid m) ≠ ⊤ := fun htop ↦ by
    simp [htop] at hht
  have hspan : Projectivization.vanishingIdeal (diminishedGrid m) =
      Ideal.span (Set.range (yGenPoly m)) :=
    vanishingIdeal_diminishedGrid_eq_span hm
  have hfg : (Projectivization.vanishingIdeal (diminishedGrid m)).FG := by
    rw [hspan]; exact Submodule.fg_span (Set.finite_range _)
  rw [MvPolynomial.isAlmostCompleteIntersection_iff_spanFinrank_eq_of_height_eq hfg hne_top hht,
    hspan, MvPolynomial.spanFinrank_span_range_of_isHomogeneous_of_linearIndependent
      (yGenPoly_isHomogeneous m) (linearIndependent_yGenPoly hm)]
  simp

/-- The vanishing ideal `I(Y)` of the `27` double points `Y = Y₃` is generated in degree `6` by
`yGenPoly 3`. -/
theorem vanishingIdeal_diminishedGrid_three :
    Projectivization.vanishingIdeal (diminishedGrid 3) = Ideal.span (Set.range (yGenPoly 3)) :=
  vanishingIdeal_diminishedGrid_eq_span (by decide : 1 ≤ 3)

/-- `I(Y)` for `Y = Y₃` is an almost complete intersection. -/
theorem isAlmostCompleteIntersection_vanishingIdeal_diminishedGrid_three :
    (Projectivization.vanishingIdeal (diminishedGrid 3)).IsAlmostCompleteIntersection :=
  isAlmostCompleteIntersection_vanishingIdeal_diminishedGrid (by decide : 1 ≤ 3)

/-! ### 2. Ideal of `Z_m = Y_m ∪ X` and `Z = Z_3` -/

/-- The vanishing ideal of the three coordinate points `X = {X₁, X₂, X₃}` is
`(X₀ X₁, X₀ X₂, X₁ X₂)`. -/
theorem vanishingIdeal_coordPoints :
    Projectivization.vanishingIdeal coordPoints =
      Ideal.span {X 0 * X 1, X 0 * X 2, X 1 * X 2} := by
  have hI : (Ideal.span ({X 0 * X 1, X 0 * X 2, X 1 * X 2} :
      Set (MvPolynomial (Fin 3) ℂ))).IsHomogeneous (homogeneousSubmodule (Fin 3) ℂ) :=
    Ideal.homogeneous_span _ _ fun p hp ↦ by
      rcases hp with rfl | rfl | rfl <;>
        exact ⟨2, (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)⟩
  refine le_antisymm (fun F hF ↦ ?_) ?_
  · have hcoord_pt : ∀ (i₀ : Fin 3) (v : Fin 3 → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv ∈ coordPoints → v = Pi.single i₀ 1 →
        ∀ s ∈ F.support, ∃ j ≠ i₀, s j ≠ 0 := by
      intro i₀ v hv hvmem hveq s hs
      by_contra hall; push Not at hall
      have hs_eq : s = Finsupp.single i₀ (s i₀) := by
        ext j; by_cases hj : j = i₀
        · subst hj; simp
        · simp [hall j hj, Finsupp.single_eq_of_ne hj]
      have hval := (homogeneousComponent_isHomogeneous (s i₀) F).coeff_single_eq_eval i₀
      have hev := (Projectivization.mem_vanishingIdeal_iff.mp hF) (Projectivization.mk ℂ v hv)
        hvmem (s i₀)
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
      have hev' : eval v (homogeneousComponent (s i₀) F) = 0 := by
        rw [← hc, Units.smul_def,
          (homogeneousComponent_isHomogeneous (s i₀) F).eval_smul] at hev
        exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ c.ne_zero)
      rw [hveq] at hev'
      rw [hev', coeff_homogeneousComponent, Finsupp.degree_single, ← hs_eq] at hval
      simp only [↓reduceIte] at hval
      exact (mem_support_iff.mp hs) hval
    have hv0 : (![(1 : ℂ), 0, 0] : Fin 3 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hv1 : (![(0 : ℂ), 1, 0] : Fin 3 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    have hv2 : (![(0 : ℂ), 0, 1] : Fin 3 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
    have hX1 : Projectivization.mk ℂ ![1, 0, 0] hv0 ∈ coordPoints := by
      rw [← X1_def hv0]; exact X1_mem_coordPoints
    have hX2 : Projectivization.mk ℂ ![0, 1, 0] hv1 ∈ coordPoints := by
      rw [← X2_def hv1]; exact X2_mem_coordPoints
    have hX3 : Projectivization.mk ℂ ![0, 0, 1] hv2 ∈ coordPoints := by
      rw [← X3_def hv2]; exact X3_mem_coordPoints
    rw [F.as_sum]
    refine Ideal.sum_mem _ fun s hs ↦ ?_
    obtain ⟨j0, hj0_ne, hj0⟩ := hcoord_pt 0 _ hv0 hX1 (by ext i; fin_cases i <;> simp) s hs
    obtain ⟨j1, hj1_ne, hj1⟩ := hcoord_pt 1 _ hv1 hX2 (by ext i; fin_cases i <;> simp) s hs
    obtain ⟨j2, hj2_ne, hj2⟩ := hcoord_pt 2 _ hv2 hX3 (by ext i; fin_cases i <;> simp) s hs
    have h0 : 1 ≤ s 1 ∨ 1 ≤ s 2 := by fin_cases j0 <;> simp_all <;> omega
    have h1 : 1 ≤ s 0 ∨ 1 ≤ s 2 := by fin_cases j1 <;> simp_all <;> omega
    have h2 : 1 ≤ s 0 ∨ 1 ≤ s 1 := by fin_cases j2 <;> simp_all <;> omega
    have hfactor : ∀ (a b : Fin 3), 1 ≤ s a → 1 ≤ s b → a ≠ b →
        monomial s (F.coeff s) =
          monomial (s - (Finsupp.single a 1 + Finsupp.single b 1)) (F.coeff s) * (X a * X b) := by
      intro a b ha hb hab
      have hs_eq : (s - (Finsupp.single a 1 + Finsupp.single b 1)) +
          (Finsupp.single a 1 + Finsupp.single b 1) = s := by
        ext k; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs <;> subst_vars <;> omega
      rw [X, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one, hs_eq]
    rcases (by omega : (1 ≤ s 0 ∧ 1 ≤ s 1) ∨ (1 ≤ s 0 ∧ 1 ≤ s 2) ∨ (1 ≤ s 1 ∧ 1 ≤ s 2)) with
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [hfactor 0 1 ha hb (by decide)]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [hfactor 0 2 ha hb (by decide)]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [hfactor 1 2 ha hb (by decide)]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [Projectivization.le_vanishingIdeal_iff hI, ← coordPoints_eq_idealZeroLocus]

/-- `I(Z_m) = I(Y_m) ∩ (X₀ X₁, X₀ X₂, X₁ X₂)`. -/
theorem vanishingIdeal_diminishedPoints_eq_inf (m : ℕ) :
    Projectivization.vanishingIdeal (diminishedPoints m) =
      Projectivization.vanishingIdeal (diminishedGrid m) ⊓
        Ideal.span {X 0 * X 1, X 0 * X 2, X 1 * X 2} := by
  rw [diminishedPoints_def, Projectivization.vanishingIdeal_union, vanishingIdeal_coordPoints]

private lemma span_yGenPoly_eq_alt (m : ℕ) :
    Ideal.span (Set.range (yGenPoly m)) =
      Ideal.span {X 1 ^ (2 * m) - X 2 ^ (2 * m), X 0 ^ (2 * m) - X 2 ^ (2 * m),
        (X 0 ^ m + X 2 ^ m) * (X 1 ^ m + X 2 ^ m)} := by
  have hy0 : yGenPoly m 0 = X 0 ^ (2 * m) - X 1 ^ (2 * m) := by
    rw [yGenPoly_apply, yGenPolyR_def]; rfl
  have hy1 : yGenPoly m 1 = X 0 ^ (2 * m) - X 2 ^ (2 * m) := by
    rw [yGenPoly_apply, yGenPolyR_def]; rfl
  have hy2 : yGenPoly m 2 = (X 0 ^ m + X 2 ^ m) * (X 1 ^ m + X 2 ^ m) := by
    rw [yGenPoly_apply, yGenPolyR_def]; rfl
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · rw [hy0, ← sub_sub_sub_cancel_right (X 0 ^ (2 * m) : MvPolynomial (Fin 3) ℂ)
          (X 1 ^ (2 * m)) (X 2 ^ (2 * m))]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    · rw [hy1]; exact Ideal.subset_span (by simp)
    · rw [hy2]; exact Ideal.subset_span (by simp)
  · intro p hp
    rcases hp with rfl | rfl | rfl
    · rw [← sub_sub_sub_cancel_right (X 1 ^ (2 * m) : MvPolynomial (Fin 3) ℂ)
          (X 2 ^ (2 * m)) (X 0 ^ (2 * m))]
      rw [show (X 1 ^ (2 * m) - X 0 ^ (2 * m) : MvPolynomial (Fin 3) ℂ) -
          (X 2 ^ (2 * m) - X 0 ^ (2 * m)) = yGenPoly m 1 - yGenPoly m 0 by
            rw [hy0, hy1, ← neg_sub (X 0 ^ (2 * m)) (X 1 ^ (2 * m)),
              ← neg_sub (X 0 ^ (2 * m)) (X 2 ^ (2 * m))]
            exact neg_sub_neg _ _]
      exact Ideal.sub_mem _ (Ideal.subset_span ⟨1, rfl⟩) (Ideal.subset_span ⟨0, rfl⟩)
    · exact Ideal.subset_span ⟨1, hy1⟩
    · exact Ideal.subset_span ⟨2, hy2⟩

private lemma homogEvalIdeal_pi_single_eq (i₀ j k : Fin 3) (hj : j ≠ i₀) (hk : k ≠ i₀)
    (hjk : j ≠ k) :
    (homogEvalIdeal (Pi.single i₀ (1 : ℂ))).toIdeal =
      Ideal.span ({X j, X k} : Set (MvPolynomial (Fin 3) ℂ)) := by
  have hne : (Pi.single i₀ (1 : ℂ) : Fin 3 → ℂ) i₀ ≠ 0 := by simp
  rw [MvPolynomial.homogEvalIdeal_eq_span_sub hne]
  congr 1; ext p; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨l, hl, hp⟩ ↦ ?_, ?_⟩
  · have hl' : l = j ∨ l = k := by
      fin_cases i₀ <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hj |
          exact absurd rfl hk | exact absurd rfl hjk | exact absurd rfl hl
    rcases hl' with rfl | rfl
    · left; simpa [Pi.single_eq_of_ne hl] using hp.symm
    · right; simpa [Pi.single_eq_of_ne hl] using hp.symm
  · rintro (rfl | rfl)
    · exact ⟨j, hj, by simp [Pi.single_eq_of_ne hj]⟩
    · exact ⟨k, hk, by simp [Pi.single_eq_of_ne hk]⟩

private lemma mem_span_pair_X_of_eval_single {p : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) {i₀ j k : Fin 3} (hj : j ≠ i₀) (hk : k ≠ i₀) (hjk : j ≠ k)
    (heval : eval (Pi.single i₀ 1) p = 0) :
    p ∈ Ideal.span ({X j, X k} : Set (MvPolynomial (Fin 3) ℂ)) := by
  have hmem := (mem_homogEvalIdeal_iff_of_isHomogeneous (Pi.single i₀ 1) hp).mpr heval
  change p ∈ (homogEvalIdeal (Pi.single i₀ (1 : ℂ))).toIdeal at hmem
  rwa [homogEvalIdeal_pi_single_eq i₀ j k hj hk hjk] at hmem

private lemma homogeneousComponent_mem_span_zGenPoly {m : ℕ} (hm : 1 ≤ m) {D : ℕ}
    {G : MvPolynomial (Fin 3) ℂ} (hG_hom : G.IsHomogeneous D)
    (hG_mem : G ∈ Projectivization.vanishingIdeal (diminishedPoints m)) :
    G ∈ Ideal.span (Set.range (zGenPoly m)) := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have h2m0 : 2 * m ≠ 0 := by omega
  have hv0 : (![(1 : ℂ), 0, 0] : Fin 3 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hv1 : (![(0 : ℂ), 1, 0] : Fin 3 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have hv2 : (![(0 : ℂ), 0, 1] : Fin 3 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
  have hG_Y : G ∈ Projectivization.vanishingIdeal (diminishedGrid m) :=
    Projectivization.vanishingIdeal_anti
      (fun P hP ↦ mem_diminishedPoints_iff.mpr (Or.inl hP)) hG_mem
  rw [vanishingIdeal_diminishedGrid_eq_span hm] at hG_Y
  by_cases hD : D < 2 * m
  · have hbot := MvPolynomial.idealHomogPiece_span_range_eq_bot_of_lt
      (yGenPoly_isHomogeneous m) hD
    rw [MvPolynomial.idealHomogPiece_eq_bot_iff.mp hbot G hG_Y hG_hom]
    exact Ideal.zero_mem _
  · push Not at hD
    rw [span_yGenPoly_eq_alt] at hG_Y
    let f1 : MvPolynomial (Fin 3) ℂ := X 1 ^ (2 * m) - X 2 ^ (2 * m)
    let f2 : MvPolynomial (Fin 3) ℂ := X 0 ^ (2 * m) - X 2 ^ (2 * m)
    let f3 : MvPolynomial (Fin 3) ℂ := (X 0 ^ m + X 2 ^ m) * (X 1 ^ m + X 2 ^ m)
    have hp : ∀ i : Fin 3, (X i ^ m : MvPolynomial (Fin 3) ℂ).IsHomogeneous m := fun i ↦ by
      simpa [one_mul] using (isHomogeneous_X ℂ i).pow m
    have hf1 : f1.IsHomogeneous (2 * m) := by
      simpa [one_mul] using ((isHomogeneous_X ℂ 1).pow (2 * m)).sub
        ((isHomogeneous_X ℂ 2).pow (2 * m))
    have hf2 : f2.IsHomogeneous (2 * m) := by
      simpa [one_mul] using ((isHomogeneous_X ℂ 0).pow (2 * m)).sub
        ((isHomogeneous_X ℂ 2).pow (2 * m))
    have hf3 : f3.IsHomogeneous (2 * m) := by
      rw [show 2 * m = m + m by omega]
      exact ((hp 0).add (hp 2)).mul ((hp 1).add (hp 2))
    obtain ⟨α₀, g₁, hg₁, hGeq⟩ := Ideal.mem_span_insert.mp hG_Y
    obtain ⟨β₀, g₂, hg₂, hg₁eq⟩ := Ideal.mem_span_insert.mp hg₁
    obtain ⟨γ₀, hγ₀⟩ := Ideal.mem_span_singleton.mp hg₂
    have hG0 : G = α₀ * f1 + β₀ * f2 + γ₀ * f3 := by rw [hGeq, hg₁eq, hγ₀]; ring
    let α := homogeneousComponent (D - 2 * m) α₀
    let β := homogeneousComponent (D - 2 * m) β₀
    let γ := homogeneousComponent (D - 2 * m) γ₀
    have hα_hom : α.IsHomogeneous (D - 2 * m) := homogeneousComponent_isHomogeneous _ _
    have hβ_hom : β.IsHomogeneous (D - 2 * m) := homogeneousComponent_isHomogeneous _ _
    have hγ_hom : γ.IsHomogeneous (D - 2 * m) := homogeneousComponent_isHomogeneous _ _
    have hG1 : G = α * f1 + β * f2 + γ * f3 := by
      have hc := congrArg (homogeneousComponent D) hG0
      rw [homogeneousComponent_eq_self hG_hom, map_add, map_add,
        hf1.homogeneousComponent_mul_right α₀ D, hf2.homogeneousComponent_mul_right β₀ D,
        hf3.homogeneousComponent_mul_right γ₀ D] at hc
      simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hD h] at hc
      exact hc
    have heval_X : ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv ∈ coordPoints → eval v G = 0 := fun v hv hvmem ↦
      (Projectivization.mem_vanishingIdeal_iff_forall_mk_of_isHomogeneous hG_hom).mp hG_mem
        v hv (mem_diminishedPoints_iff.mpr (Or.inr hvmem))
    have hG_X1 : eval ![1, 0, 0] G = 0 :=
      heval_X ![1, 0, 0] hv0 (by rw [← X1_def hv0]; exact X1_mem_coordPoints)
    have hG_X2 : eval ![0, 1, 0] G = 0 :=
      heval_X ![0, 1, 0] hv1 (by rw [← X2_def hv1]; exact X2_mem_coordPoints)
    have hG_X3 : eval ![0, 0, 1] G = 0 :=
      heval_X ![0, 0, 1] hv2 (by rw [← X3_def hv2]; exact X3_mem_coordPoints)
    have hs0 : (Pi.single 0 (1 : ℂ) : Fin 3 → ℂ) = ![1, 0, 0] := by ext i; fin_cases i <;> simp
    have hs1 : (Pi.single 1 (1 : ℂ) : Fin 3 → ℂ) = ![0, 1, 0] := by ext i; fin_cases i <;> simp
    have hs2 : (Pi.single 2 (1 : ℂ) : Fin 3 → ℂ) = ![0, 0, 1] := by ext i; fin_cases i <;> simp
    have hβ_eval : eval (Pi.single 0 1) β = 0 := by
      rw [hs0]; rw [hG1] at hG_X1; simpa [f1, f2, f3, hm0, h2m0] using hG_X1
    have hα_eval : eval (Pi.single 1 1) α = 0 := by
      rw [hs1]; rw [hG1] at hG_X2; simpa [f1, f2, f3, hm0, h2m0] using hG_X2
    have hγ_eval : eval (Pi.single 2 1) (-α + γ - β) = 0 := by
      rw [hs2]; rw [hG1] at hG_X3
      simp only [map_add, map_sub, map_neg, map_mul, map_pow, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_pow hm0, zero_pow h2m0, one_pow, f1, f2, f3]
        at hG_X3 ⊢
      linear_combination hG_X3
    have hβ_mem := mem_span_pair_X_of_eval_single hβ_hom (j := 1) (k := 2)
      (by decide) (by decide) (by decide) hβ_eval
    have hα_mem := mem_span_pair_X_of_eval_single hα_hom (j := 0) (k := 2)
      (by decide) (by decide) (by decide) hα_eval
    have hγ_mem := mem_span_pair_X_of_eval_single ((hα_hom.neg.add hγ_hom).sub hβ_hom)
      (j := 0) (k := 1) (by decide) (by decide) (by decide) hγ_eval
    obtain ⟨β₁, gβ, hgβ, hβeq⟩ := Ideal.mem_span_insert.mp hβ_mem
    obtain ⟨β₂, hβ₂⟩ := Ideal.mem_span_singleton.mp hgβ
    obtain ⟨α₁, gα, hgα, hαeq⟩ := Ideal.mem_span_insert.mp hα_mem
    obtain ⟨α₂, hα₂⟩ := Ideal.mem_span_singleton.mp hgα
    obtain ⟨γ₁, gγ, hgγ, hγeq⟩ := Ideal.mem_span_insert.mp hγ_mem
    obtain ⟨γ₂, hγ₂⟩ := Ideal.mem_span_singleton.mp hgγ
    have hα_form : α = X 0 * α₁ + X 2 * α₂ := by rw [hαeq, hα₂]; ring
    have hβ_form : β = X 1 * β₁ + X 2 * β₂ := by rw [hβeq, hβ₂]; ring
    have hγ_form : γ = X 0 * γ₁ + X 1 * γ₂ + X 0 * α₁ + X 2 * α₂ + X 1 * β₁ + X 2 * β₂ := by
      have h := congrArg (· + α + β) (by rw [hγeq, hγ₂]; ring : -α + γ - β = γ₁ * X 0 + γ₂ * X 1)
      linear_combination h + hα_form + hβ_form
    have hG_comb : G = α₁ * zGenPoly m 0 + β₁ * zGenPoly m 1 + γ₁ * zGenPoly m 5 +
        γ₂ * zGenPoly m 4 + α₁ * zGenPoly m 5 + β₁ * zGenPoly m 4 + α₂ * zGenPoly m 2 +
        β₂ * zGenPoly m 3 := by
      rw [hG1, hα_form, hβ_form, hγ_form, zGenPoly_def, zGenPolyR_def]
      dsimp [f1, f2, f3]
      rw [show 2 * m = m + m by omega, pow_add]; ring
    rw [hG_comb]
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨5, rfl⟩)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨4, rfl⟩)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨5, rfl⟩)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨4, rfl⟩)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨2, rfl⟩)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨3, rfl⟩))

private lemma zGenPoly_mem_vanishingIdeal {m : ℕ} (hm : 1 ≤ m) (k : Fin 6) :
    zGenPoly m k ∈ Projectivization.vanishingIdeal (diminishedPoints m) := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have h2m0 : 2 * m ≠ 0 := by omega
  have hv0 : (![(1 : ℂ), 0, 0] : Fin 3 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hv1 : (![(0 : ℂ), 1, 0] : Fin 3 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have hv2 : (![(0 : ℂ), 0, 1] : Fin 3 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
  rw [diminishedPoints_def, Projectivization.vanishingIdeal_union]
  refine Ideal.mem_inf.mpr ⟨?_, ?_⟩
  · rw [vanishingIdeal_diminishedGrid_eq_span hm]
    have hz_mem : ∀ j : Fin 3, yGenPoly m j ∈ Ideal.span (Set.range (yGenPoly m)) := fun j ↦
      Ideal.subset_span ⟨j, rfl⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show zGenPoly m 0 = X 0 * (yGenPoly m 1 - yGenPoly m 0) by
          rw [zGenPoly_apply, zGenPolyR_def, yGenPoly_def, yGenPolyR_def]; dsimp; ring]
      exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (hz_mem 1) (hz_mem 0))
    · rw [show zGenPoly m 1 = X 1 * yGenPoly m 1 by
          rw [zGenPoly_apply, zGenPolyR_def, yGenPoly_def, yGenPolyR_def]; rfl]
      exact Ideal.mul_mem_left _ _ (hz_mem 1)
    · rw [show zGenPoly m 2 = X 2 * (yGenPoly m 1 - yGenPoly m 0) + X 2 * yGenPoly m 2 by
          rw [zGenPoly_apply, zGenPolyR_def, yGenPoly_def, yGenPolyR_def]; dsimp
          rw [show 2 * m = m + m by omega, pow_add]; ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (hz_mem 1) (hz_mem 0)))
        (Ideal.mul_mem_left _ _ (hz_mem 2))
    · rw [show zGenPoly m 3 = X 2 * yGenPoly m 1 + X 2 * yGenPoly m 2 by
          rw [zGenPoly_apply, zGenPolyR_def, yGenPoly_def, yGenPolyR_def]; dsimp
          rw [show 2 * m = m + m by omega, pow_add]; ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hz_mem 1))
        (Ideal.mul_mem_left _ _ (hz_mem 2))
    · rw [show zGenPoly m 4 = X 1 * yGenPoly m 2 by
          rw [zGenPoly_apply, zGenPolyR_def, yGenPoly_def, yGenPolyR_def]; dsimp; ring]
      exact Ideal.mul_mem_left _ _ (hz_mem 2)
    · rw [show zGenPoly m 5 = X 0 * yGenPoly m 2 by
          rw [zGenPoly_apply, zGenPolyR_def, yGenPoly_def, yGenPolyR_def]; dsimp; ring]
      exact Ideal.mul_mem_left _ _ (hz_mem 2)
  · rw [Projectivization.mem_vanishingIdeal_iff_forall_mk_of_isHomogeneous
      (zGenPoly_isHomogeneous m k)]
    intro v hv hvmem
    rw [mem_coordPoints_iff] at hvmem
    have hv_coords : (v 1 = 0 ∧ v 2 = 0) ∨ (v 0 = 0 ∧ v 2 = 0) ∨ (v 0 = 0 ∧ v 1 = 0) := by
      rcases hvmem with hX | hX | hX
      · rw [X1_def hv0, Projectivization.mk_eq_mk_iff] at hX
        obtain ⟨u, hu⟩ := hX
        exact Or.inl ⟨by simpa using (congrFun hu 1).symm, by simpa using (congrFun hu 2).symm⟩
      · rw [X2_def hv1, Projectivization.mk_eq_mk_iff] at hX
        obtain ⟨u, hu⟩ := hX
        exact Or.inr (Or.inl ⟨by simpa using (congrFun hu 0).symm,
          by simpa using (congrFun hu 2).symm⟩)
      · rw [X3_def hv2, Projectivization.mk_eq_mk_iff] at hX
        obtain ⟨u, hu⟩ := hX
        exact Or.inr (Or.inr ⟨by simpa using (congrFun hu 0).symm,
          by simpa using (congrFun hu 1).symm⟩)
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp
    rw [zGenPoly_apply, zGenPolyR_def]
    rcases hv_coords with ⟨h1, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h1⟩ <;>
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | simp [h1, h2, zero_pow hm0, zero_pow h2m0]
      | simp [h0, h2, zero_pow hm0, zero_pow h2m0]
      | simp [h0, h1, zero_pow hm0, zero_pow h2m0]

/-- For every `m ≥ 1`, `I(Z_m)` is generated in degree `2m + 1` by the six polynomials
`zGenPoly m`. -/
theorem vanishingIdeal_diminishedPoints_eq_span {m : ℕ} (hm : 1 ≤ m) :
    Projectivization.vanishingIdeal (diminishedPoints m) =
      Ideal.span (Set.range (zGenPoly m)) := by
  refine le_antisymm (fun F hF ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [← sum_homogeneousComponent F]
    exact Ideal.sum_mem _ fun D _ ↦
      homogeneousComponent_mem_span_zGenPoly hm (homogeneousComponent_isHomogeneous D F)
        (homogeneousComponent_mem_of_mem (Projectivization.isHomogeneous_vanishingIdeal _) hF D)
  · rintro _ ⟨k, rfl⟩; exact zGenPoly_mem_vanishingIdeal hm k

/-- The vanishing ideal `I(Z)` of the `30`-point configuration `Z = Z₃` is generated in degree `7`
by `zGenPoly 3`. -/
theorem vanishingIdeal_diminishedPoints_three :
    Projectivization.vanishingIdeal (diminishedPoints 3) = Ideal.span (Set.range (zGenPoly 3)) :=
  vanishingIdeal_diminishedPoints_eq_span (by decide : 1 ≤ 3)

private noncomputable def mon3 (a b c : ℕ) : MvPolynomial (Fin 3) ℂ :=
  X 0 ^ a * X 1 ^ b * X 2 ^ c

private noncomputable def exp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c]

private lemma mon3_eq_monomial (a b c : ℕ) : mon3 a b c = monomial (exp3 a b c) (1 : ℂ) := by
  rw [exp3, monomial_exp3_eq, map_one, one_mul]; rfl

private lemma coeff_exp3_mon3 (a' b' c' a b c : ℕ) :
    (mon3 a b c).coeff (exp3 a' b' c') =
      if a = a' ∧ b = b' ∧ c = c' then 1 else 0 := by
  rw [mon3_eq_monomial, coeff_monomial]
  have heq : exp3 a b c = exp3 a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
    refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨ha, hb, hc⟩ ↦ by subst ha hb hc; rfl⟩
    · simpa [exp3] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
    · simpa [exp3] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
    · simpa [exp3] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
  simp [heq]

/-- For every `m ≥ 2`, the six degree-`(2m + 1)` generators `zGenPoly m` are `ℂ`-linearly
independent. -/
theorem linearIndependent_zGenPoly {m : ℕ} (hm : 2 ≤ m) : LinearIndependent ℂ (zGenPoly m) := by
  have hz0 : zGenPoly m 0 = mon3 1 (2 * m) 0 - mon3 1 0 (2 * m) := by
    rw [zGenPoly_apply, zGenPolyR_def]; dsimp [mon3]; ring
  have hz1 : zGenPoly m 1 = mon3 (2 * m) 1 0 - mon3 0 1 (2 * m) := by
    rw [zGenPoly_apply, zGenPolyR_def]; dsimp [mon3]; ring
  have hz2 : zGenPoly m 2 =
      mon3 m m 1 + mon3 m 0 (m + 1) + mon3 0 (2 * m) 1 + mon3 0 m (m + 1) := by
    rw [zGenPoly_apply, zGenPolyR_def]; dsimp [mon3]
    rw [show 2 * m = m + m by omega, pow_add, pow_succ]; ring
  have hz3 : zGenPoly m 3 =
      mon3 (2 * m) 0 1 + mon3 m 0 (m + 1) + mon3 m m 1 + mon3 0 m (m + 1) := by
    rw [zGenPoly_apply, zGenPolyR_def]; dsimp [mon3]
    rw [show 2 * m = m + m by omega, pow_add, pow_succ]; ring
  have hz4 : zGenPoly m 4 =
      mon3 m (m + 1) 0 + mon3 m 1 m + mon3 0 (m + 1) m + mon3 0 1 (2 * m) := by
    rw [zGenPoly_apply, zGenPolyR_def]; dsimp [mon3]
    rw [show 2 * m = m + m by omega, pow_add, pow_succ]; ring
  have hz5 : zGenPoly m 5 =
      mon3 (m + 1) m 0 + mon3 (m + 1) 0 m + mon3 1 m m + mon3 1 0 (2 * m) := by
    rw [zGenPoly_apply, zGenPolyR_def]; dsimp [mon3]
    rw [show 2 * m = m + m by omega, pow_add, pow_succ]; ring
  let probe : Fin 6 → Fin 3 →₀ ℕ := fun
    | 0 => exp3 1 (2 * m) 0
    | 1 => exp3 (2 * m) 1 0
    | 2 => exp3 0 (2 * m) 1
    | 3 => exp3 (2 * m) 0 1
    | 4 => exp3 m (m + 1) 0
    | 5 => exp3 (m + 1) m 0
  have h01 : (0 : ℕ) ≠ 1 := by omega
  have h0m : (0 : ℕ) ≠ m := by omega
  have h0m1 : (0 : ℕ) ≠ m + 1 := by omega
  have h02m : (0 : ℕ) ≠ 2 * m := by omega
  have h1m : (1 : ℕ) ≠ m := by omega
  have h1m1 : (1 : ℕ) ≠ m + 1 := by omega
  have h12m : (1 : ℕ) ≠ 2 * m := by omega
  have hmm1 : m ≠ m + 1 := by omega
  have hm2m : m ≠ 2 * m := by omega
  have hm12m : m + 1 ≠ 2 * m := by omega
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hck := congrArg (fun p : MvPolynomial (Fin 3) ℂ ↦ p.coeff (probe k)) hc
  rw [coeff_sum, Fin.sum_univ_six] at hck
  simp only [coeff_smul, smul_eq_mul,
    show (0 : MvPolynomial (Fin 3) ℂ).coeff (probe k) = 0 from rfl] at hck
  fin_cases k <;>
  · dsimp at hck ⊢
    simp only [probe, hz0, hz1, hz2, hz3, hz4, hz5, coeff_exp3_mon3,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.coe_add,
      Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      h01, h01.symm, h0m, h0m.symm, h0m1, h0m1.symm, h02m, h02m.symm,
      h1m, h1m.symm, h1m1, h1m1.symm, h12m, h12m.symm,
      hmm1, hmm1.symm, hm2m, hm2m.symm, hm12m, hm12m.symm,
      and_true, and_false, ↓reduceIte, sub_zero, add_zero, zero_add, mul_zero, mul_one] at hck
    exact hck

/-- For every `m ≥ 2`, the degree-`(2m + 1)` homogeneous piece `[I(Z_m)]_{2m+1}` has complex
dimension `6`. -/
theorem finrank_idealHomogPiece_vanishingIdeal_diminishedPoints {m : ℕ} (hm : 2 ≤ m) :
    Module.finrank ℂ (MvPolynomial.idealHomogPiece
      (Projectivization.vanishingIdeal (diminishedPoints m)) (2 * m + 1)) = 6 := by
  rw [vanishingIdeal_diminishedPoints_eq_span (by omega : 1 ≤ m),
    MvPolynomial.finrank_idealHomogPiece_span_range_of_linearIndependent
      (zGenPoly_isHomogeneous m) (linearIndependent_zGenPoly hm), Fintype.card_fin]

/-- The `30`-point set `Z = Z₃` imposes independent conditions on forms of degree `7`. -/
theorem imposesIndependentConditions_diminishedPoints_three :
    Projectivization.ImposesIndependentConditions (diminishedPoints 3) 7 := by
  rw [Projectivization.imposesIndependentConditions_iff_finrank_idealHomogPiece]
  refine ⟨diminishedPoints_finite (by decide : 1 ≤ 3), ?_⟩
  have hfr := finrank_idealHomogPiece_vanishingIdeal_diminishedPoints (by decide : 2 ≤ 3)
  rw [show 2 * 3 + 1 = 7 by decide] at hfr
  have hch : Nat.choose (2 + 7) 2 = 36 := by decide
  rw [hfr, diminishedPoints_three_ncard, hch]
  norm_num

/-! ### 3. Complete intersection ideal of `W_m` -/

/-- The two degree-`m` generators `g₁ = X₀ᵐ - X₁ᵐ` and `g₂ = X₀ᵐ - X₂ᵐ` of `I(W_m)`. -/
noncomputable def fermatGridGen (m : ℕ) (k : Fin 2) : MvPolynomial (Fin 3) ℂ :=
  ![X 0 ^ m - X 1 ^ m, X 0 ^ m - X 2 ^ m] k

/-- Definitional vector formula for `fermatGridGen`. -/
theorem fermatGridGen_def (m : ℕ) :
    fermatGridGen m = ![X 0 ^ m - X 1 ^ m, X 0 ^ m - X 2 ^ m] := by rfl

/-- Each `fermatGridGen m k` is homogeneous of degree `m`. -/
theorem fermatGridGen_isHomogeneous (m : ℕ) (k : Fin 2) :
    (fermatGridGen m k).IsHomogeneous m := by
  fin_cases k <;> dsimp [fermatGridGen] <;>
    simpa [one_mul] using ((isHomogeneous_X ℂ _).pow m).sub ((isHomogeneous_X ℂ _).pow m)

private lemma span_range_fermatGridGen_eq (m : ℕ) :
    Ideal.span (Set.range (fermatGridGen m)) =
      Ideal.span ({X 0 ^ m - X 1 ^ m, X 0 ^ m - X 2 ^ m} : Set (MvPolynomial (Fin 3) ℂ)) := by
  congr 1; ext p; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩; fin_cases k <;> simp [fermatGridGen]
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- For every `m ≥ 1`, the vanishing ideal `I(W_m)` of the Fermat grid `W_m` is generated by
`X₀ᵐ - X₁ᵐ` and `X₀ᵐ - X₂ᵐ`. -/
theorem vanishingIdeal_fermatGrid_eq_span {m : ℕ} (hm : 1 ≤ m) :
    Projectivization.vanishingIdeal (fermatGrid m) =
      Ideal.span ({X 0 ^ m - X 1 ^ m, X 0 ^ m - X 2 ^ m} : Set (MvPolynomial (Fin 3) ℂ)) := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have hI : (Ideal.span ({X 0 ^ m - X 1 ^ m, X 0 ^ m - X 2 ^ m} :
      Set (MvPolynomial (Fin 3) ℂ))).IsHomogeneous (homogeneousSubmodule (Fin 3) ℂ) := by
    rw [← span_range_fermatGridGen_eq]
    exact MvPolynomial.isHomogeneous_span_range_of_isHomogeneous (fermatGridGen_isHomogeneous m)
  refine le_antisymm ?_ ?_
  · intro F hF
    rw [← sum_homogeneousComponent F]
    refine Ideal.sum_mem _ fun D _ ↦ ?_
    have hFD_hom : (homogeneousComponent D F).IsHomogeneous D :=
      homogeneousComponent_isHomogeneous D F
    have hFD_mem : homogeneousComponent D F ∈ Projectivization.vanishingIdeal (fermatGrid m) :=
      homogeneousComponent_mem_of_mem (Projectivization.isHomogeneous_vanishingIdeal _) hF D
    rw [← sum_block hm (homogeneousComponent D F)]
    refine Ideal.sum_mem _ fun r₀ _ ↦ ?_
    let P := compressed m r₀ (homogeneousComponent D F)
    have hP_hom : P.IsHomogeneous ((D - ∑ i : Fin 3, (r₀ i : ℕ)) / m) :=
      compressed_isHomogeneous hm r₀ hFD_hom
    have hζ : IsPrimitiveRoot (zetaM m) m := isPrimitiveRoot_zetaM hm0
    have hζ0 : zetaM m ≠ 0 := hζ.ne_zero hm0
    have hblk0 : eval (![(1 : ℂ), 1, 1]) (block m r₀ (homogeneousComponent D F)) = 0 := by
      refine eval_block_eq_zero_of_forall hm r₀ _ _ fun a ↦ ?_
      let v' : Fin 3 → ℂ := fun i ↦ zetaM m ^ (a i : ℕ) * (![(1 : ℂ), 1, 1] i)
      have hv' : v' ≠ 0 := fun h ↦ by
        have h0 := congrFun h 0
        simp [v', pow_ne_zero _ hζ0] at h0
      have hv'mem : Projectivization.mk ℂ v' hv' ∈ fermatGrid m := by
        rw [mk_mem_fermatGrid_iff]
        have hpow : ∀ i : Fin 3, v' i ^ m = 1 := fun i ↦ by
          have h1 : (![(1 : ℂ), 1, 1] i) = 1 := by fin_cases i <;> rfl
          dsimp [v']
          rw [h1, mul_one, ← pow_mul, mul_comm (a i : ℕ) m, pow_mul, hζ.pow_eq_one, one_pow]
        exact ⟨by rw [hpow 0, hpow 1], by rw [hpow 0, hpow 2]⟩
      exact (Projectivization.mem_vanishingIdeal_iff_forall_mk_of_isHomogeneous hFD_hom).mp
        hFD_mem v' hv' hv'mem
    have hP_eval : eval (![(1 : ℂ), 1, 1]) P = 0 := by
      rw [block_eq_prod_X_mul_aeval_compressed, map_mul, map_prod, eval_aeval_eq] at hblk0
      have h1 : ∀ i : Fin 3, (![(1 : ℂ), 1, 1] i) = 1 := fun i ↦ by fin_cases i <;> rfl
      simp only [map_pow, eval_X, h1, one_pow, Finset.prod_const_one, one_mul] at hblk0
      have h1eq : (fun _ : Fin 3 ↦ (1 : ℂ)) = ![(1 : ℂ), 1, 1] := funext fun i ↦ (h1 i).symm
      rw [h1eq] at hblk0
      exact hblk0
    have hP_mem : P ∈ (homogEvalIdeal ![(1 : ℂ), 1, 1]).toIdeal :=
      (mem_homogEvalIdeal_iff_of_isHomogeneous ![(1 : ℂ), 1, 1] hP_hom).mpr hP_eval
    change P ∈ (homogEvalIdeal ![(1 : ℂ), 1, 1]).toIdeal at hP_mem
    rw [MvPolynomial.homogEvalIdeal_eq_span_sub (i₀ := 0) (by simp)] at hP_mem
    have hP_span : P ∈ Ideal.span ({X 0 - X 1, X 0 - X 2} : Set (MvPolynomial (Fin 3) ℂ)) := by
      refine Ideal.span_le.mpr ?_ hP_mem
      rintro p ⟨j, hj, rfl⟩
      have hjs : j = 1 ∨ j = 2 := by clear * - j hj; revert j hj; decide
      rcases hjs with rfl | rfl
      · have hneg : (X 1 - C (![(1 : ℂ), 1, 1] 1 / ![(1 : ℂ), 1, 1] 0) * X 0 :
            MvPolynomial (Fin 3) ℂ) = -(X 0 - X 1) := by simp
        rw [hneg]
        exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
      · have hneg : (X 2 - C (![(1 : ℂ), 1, 1] 2 / ![(1 : ℂ), 1, 1] 0) * X 0 :
            MvPolynomial (Fin 3) ℂ) = -(X 0 - X 2) := by simp
        rw [hneg]
        exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
    have haeval_mem : aeval (fun i : Fin 3 ↦ X i ^ m) P ∈
        Ideal.span ({X 0 ^ m - X 1 ^ m, X 0 ^ m - X 2 ^ m} : Set (MvPolynomial (Fin 3) ℂ)) := by
      refine Submodule.span_induction (fun G hG ↦ ?_) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Ideal.add_mem _ ha hb)
        (fun q _ _ ha ↦ by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha) hP_span
      rcases hG with rfl | rfl <;> simp only [map_sub, aeval_X] <;>
        exact Ideal.subset_span (by simp)
    rw [block_eq_prod_X_mul_aeval_compressed]
    exact Ideal.mul_mem_left _ _ haeval_mem
  · rw [Projectivization.le_vanishingIdeal_iff hI, fermatGrid_def]

/-- For every `m ≥ 1`, the two generators `fermatGridGen m` of `I(W_m)` are `ℂ`-linearly
independent. -/
theorem linearIndependent_fermatGridGen {m : ℕ} (hm : 1 ≤ m) :
    LinearIndependent ℂ (fermatGridGen m) := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hc' : c 0 • fermatGridGen m 0 + c 1 • fermatGridGen m 1 = 0 := by
    simpa [Fin.sum_univ_two] using hc
  have h0 : c 0 = 0 := by
    have he := congrArg (eval ![0, 1, 0]) hc'
    simpa [fermatGridGen, hm0] using neg_eq_zero.mp (by simpa [fermatGridGen, hm0] using he)
  have h1 : c 1 = 0 := by
    have he := congrArg (eval ![0, 0, 1]) hc'
    simpa [fermatGridGen, hm0, h0] using neg_eq_zero.mp (by
      simpa [fermatGridGen, hm0, h0] using he)
  fin_cases k <;> assumption

/-- For every `m ≥ 1`, `I(W_m)` has Krull height `2` and `spanFinrank` `2`, so `W_m` is a
complete intersection (not merely an almost complete intersection). -/
theorem height_vanishingIdeal_fermatGrid {m : ℕ} (hm : 1 ≤ m) :
    (Projectivization.vanishingIdeal (fermatGrid m)).height = 2 := by
  have hne : (fermatGrid m).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcard := fermatGrid_ncard hm
    rw [hemp, Set.ncard_empty] at hcard
    nlinarith
  exact Projectivization.height_vanishingIdeal (fermatGrid_finite hm) hne

/-- For every `m ≥ 1`, `Submodule.spanFinrank (I(W_m)) = 2`. -/
theorem spanFinrank_vanishingIdeal_fermatGrid {m : ℕ} (hm : 1 ≤ m) :
    Submodule.spanFinrank (Projectivization.vanishingIdeal (fermatGrid m)) = 2 := by
  rw [vanishingIdeal_fermatGrid_eq_span hm, ← span_range_fermatGridGen_eq,
    MvPolynomial.spanFinrank_span_range_of_isHomogeneous_of_linearIndependent
      (fermatGridGen_isHomogeneous m) (linearIndependent_fermatGridGen hm),
    Fintype.card_fin]

/-- For every `m ≥ 1`, `I(W_m)` is a complete intersection rather than an almost complete
intersection. -/
theorem not_isAlmostCompleteIntersection_vanishingIdeal_fermatGrid {m : ℕ} (hm : 1 ≤ m) :
    ¬ (Projectivization.vanishingIdeal (fermatGrid m)).IsAlmostCompleteIntersection := by
  intro haci
  have hcoe := haci.spanFinrank_coe_eq
  rw [spanFinrank_vanishingIdeal_fermatGrid hm, height_vanishingIdeal_fermatGrid hm] at hcoe
  norm_num at hcoe

end Papers.arxiv_2003_02596
