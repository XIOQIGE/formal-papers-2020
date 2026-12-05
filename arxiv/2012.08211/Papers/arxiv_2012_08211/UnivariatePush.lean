module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Wright, "The H and J functionals in
   the theory of complete exponential sums", arXiv:2012.08211v1, https://arxiv.org/abs/2012.08211v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08211.UnivariateClaim2

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Section 14 Mod-p Reduction and Cluster Oscillatory Integral Approximation

Formalizes the reduced mod-`p` integer polynomial `shiftedModPoly` (`main.tex` L2150–2158) and
the cluster-level oscillatory integral approximation `univarFStar_cluster_approx` of
`arXiv:2012.08211v1`, under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_08211

open MeasureTheory Polynomial Set

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma p_pos : (0 : ℝ) < p := zero_lt_one.trans one_lt_p
private lemma p_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private lemma norm_natCast_le_one (m : ℕ) : ‖(m : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (m : ℤ)

private lemma norm_p_zpow_int (m : ℤ) : ‖(p : ℚ_[p]) ^ m‖ = (p : ℝ) ^ (-m) := by
  rw [norm_zpow, Padic.norm_p, inv_zpow, zpow_neg]

private lemma norm_p_pow_pow (a b : ℕ) :
    ‖((p : ℚ_[p]) ^ a) ^ b‖ = (p : ℝ) ^ (-((a : ℤ) * (b : ℤ))) := by
  rw [← pow_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_mul]

private lemma padic_norm_le_zpow_of_lt_succ {x : ℚ_[p]} {m : ℤ}
    (hx : ‖x‖ < (p : ℝ) ^ (m + 1)) : ‖x‖ ≤ (p : ℝ) ^ m := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero]; exact (zpow_pos (p_pos (p := p)) m).le
  · rw [Padic.norm_eq_zpow_neg_valuation hx0] at hx ⊢
    have := (zpow_lt_zpow_iff_right₀ (one_lt_p (p := p))).mp hx
    exact zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by omega)

private lemma padicInt_toZMod_eq_zero_iff (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 :=
  (PadicInt.toZMod_eq_zero_iff_dvd x).trans (PadicInt.norm_lt_one_iff_dvd x).symm

private lemma coeff_finset_sum_poly {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simp

private lemma eval_finset_sum_poly {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma padic_norm_le_one_of_norm_mul_p_zpow_le {c : ℚ_[p]} {k : ℤ}
    (hc : ‖c‖ ≤ (p : ℝ) ^ k) : ‖(p : ℚ_[p]) ^ k * c‖ ≤ 1 := by
  rw [norm_mul, norm_p_zpow_int]
  exact (mul_le_mul_of_nonneg_left hc (zpow_pos (p_pos (p := p)) (-k)).le).trans_eq
    (by rw [← zpow_add₀ (p_pos (p := p)).ne', neg_add_cancel, zpow_zero])

end Helpers

section ModPApprox

variable {p : ℕ} [Fact p.Prime]

/-- Integer mod-`p` polynomial `Q_mod ∈ ℤ[X]` associated with a cluster-shifted polynomial `Q`. -/
def shiftedModPoly (Q : ℚ_[p][X]) (sStar : ℕ) : ℤ[X] := by
  classical
  exact ∑ j ∈ Finset.Icc 1 (maxGaussIndex Q),
    (C (let e : ℚ_[p] := (p : ℚ_[p]) ^ ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1)) * Q.coeff j
      if he : ‖e‖ ≤ 1 then ((PadicInt.toZMod (Padic.lift e he)).val : ℤ) else (0 : ℤ)) *
      X ^ j : ℤ[X])

/-- Defining formula for `shiftedModPoly`. -/
theorem shiftedModPoly_def (Q : ℚ_[p][X]) (sStar : ℕ) :
    shiftedModPoly Q sStar = by
      classical
      exact ∑ j ∈ Finset.Icc 1 (maxGaussIndex Q),
        (C (let e : ℚ_[p] := (p : ℚ_[p]) ^ ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1)) * Q.coeff j
          if he : ‖e‖ ≤ 1 then ((PadicInt.toZMod (Padic.lift e he)).val : ℤ) else (0 : ℤ)) *
          X ^ j : ℤ[X]) := by rfl

theorem shiftedModPoly_natDegree_le (Q : ℚ_[p][X]) (sStar : ℕ) :
    (shiftedModPoly Q sStar).natDegree ≤ Q.natDegree := by
  classical
  rw [shiftedModPoly_def]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
  exact (natDegree_C_mul_X_pow_le _ j).trans
    ((Finset.mem_Icc.mp hj).2.trans (maxGaussIndex_le_natDegree Q))

@[simp, grind =]
theorem shiftedModPoly_coeff_zero (Q : ℚ_[p][X]) (sStar : ℕ) :
    (shiftedModPoly Q sStar).coeff 0 = 0 := by
  classical
  rw [shiftedModPoly_def, coeff_finset_sum_poly]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [coeff_C_mul_X_pow]; split_ifs with h
    · exfalso; have := (Finset.mem_Icc.mp hj).1; omega
    · rfl

theorem shiftedModPoly_nonconst {sStar : ℕ} {Q : ℚ_[p][X]} {H : ℝ}
    (hs1 : 1 ≤ sStar) (h0 : Q.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖Q.coeff j‖)
    {w₀ : ℕ}
    (hz₀ : (((p ^ (sStar - 1) * w₀ : ℕ) : ℚ_[p]) ∈ univarFStar Q H sStar)) :
    ∃ j, 1 ≤ j ∧ ¬ (p : ℤ) ∣ (shiftedModPoly Q sStar).coeff j := by
  classical
  obtain ⟨_, j, hj_mem, hj_eq⟩ := section14_claim1 hs1 h0 hgt hz₀
  have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj_mem).1; omega
  have hjn : j ≤ maxGaussIndex Q := (Finset.mem_Icc.mp hj_mem).2
  refine ⟨j, hj1, fun hdvd ↦ ?_⟩
  let e : ℚ_[p] := (p : ℚ_[p]) ^ ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1)) * Q.coeff j
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]; rw [norm_mul, norm_p_zpow_int, hj_eq,
      ← zpow_add₀ (p_pos (p := p)).ne', neg_add_cancel, zpow_zero]
  have hcoeff_eq : (shiftedModPoly Q sStar).coeff j =
      ((PadicInt.toZMod (Padic.lift e he_norm.le)).val : ℤ) := by
    rw [shiftedModPoly_def, coeff_finset_sum_poly, Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij])
      (fun hmem ↦ False.elim (hmem (Finset.mem_Icc.mpr ⟨hj1, hjn⟩))),
      coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    dsimp only
    split_ifs with h
    · rfl
    · exact absurd he_norm.le h
  rw [hcoeff_eq] at hdvd
  have hcast0 : (((PadicInt.toZMod (Padic.lift e he_norm.le)).val : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  have hzmod0 : PadicInt.toZMod (Padic.lift e he_norm.le) = 0 := by
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at hcast0
  have hlt1 : ‖Padic.lift e he_norm.le‖ < 1 := (padicInt_toZMod_eq_zero_iff _).mp hzmod0
  rw [PadicInt.norm_def, PadicInt.coe_lift, he_norm] at hlt1
  exact lt_irrefl 1 hlt1

private lemma padicAddChar_eval_const_on_ball_of_FStar {Q : ℚ_[p][X]} {H : ℝ} {sStar : ℕ}
    (hs1 : 1 ≤ sStar) (h0 : Q.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖Q.coeff j‖)
    {z₀ z : ℚ_[p]} (hz₀ : z₀ ∈ univarFStar Q H sStar)
    (hz : z ∈ padicBall p z₀ ((p : ℝ) ^ (-(sStar : ℤ)))) :
    padicAddChar p (Q.eval z) = padicAddChar p (Q.eval z₀) := by
  refine padicAddChar_eq_of_norm_sub_le_one ?_
  have hsub : Q.eval z - Q.eval z₀ =
      ∑ k ∈ Finset.Icc 1 Q.natDegree, (Q.hasseDeriv k).eval z₀ * (z - z₀) ^ k := by
    have hdeg : (taylor z₀ Q).natDegree < Q.natDegree + 1 := by
      rw [natDegree_taylor]; exact Nat.lt_succ_of_le le_rfl
    have htaylor : Q.eval z = (taylor z₀ Q).eval (z - z₀) := by
      rw [taylor_eval, sub_add_cancel]
    rw [htaylor, eval_eq_sum_range' hdeg, Finset.sum_range_succ']
    simp only [taylor_coeff, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one]
    rw [add_sub_cancel_right]
    refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun a _ b _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩) fun i _ ↦ rfl
    rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hsub]
  refine norm_sum_padic_le _ _ zero_le_one fun k hk ↦ ?_
  have hk1 := (Finset.mem_Icc.mp hk).1
  rw [norm_mul, norm_pow]
  have h1 := univarFStar_hasseDeriv_le hs1 h0 hgt hz₀ hk1
  have h2 : ‖z - z₀‖ ^ k ≤ (p : ℝ) ^ (-(sStar : ℤ) * (k : ℤ)) := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (mem_padicBall_iff.mp hz) k
    rwa [← zpow_natCast ((p : ℝ) ^ (-(sStar : ℤ))), ← zpow_mul] at hpow
  refine (mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) (zpow_pos (p_pos (p := p)) _).le).trans ?_
  rw [← zpow_add₀ (p_pos (p := p)).ne']
  exact zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le (by linarith)

private lemma padicAddChar_eval_shifted_eq_stdAddChar {sStar : ℕ} {Q : ℚ_[p][X]} {H : ℝ}
    (hs1 : 1 ≤ sStar) (h0 : Q.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖Q.coeff j‖)
    {w₀ : ℕ}
    (hz₀ : (((p ^ (sStar - 1) * w₀ : ℕ) : ℚ_[p]) ∈ univarFStar Q H sStar)) (w : ℕ) :
    padicAddChar p (Q.eval ((p ^ (sStar - 1) * w : ℕ) : ℚ_[p])) =
      Complex.exp (2 * Real.pi * Complex.I *
        (((shiftedModPoly Q sStar).eval (w : ℤ) : ℤ) : ℂ) / (p : ℂ)) := by
  classical
  obtain ⟨hclaim1_all, _⟩ := section14_claim1 hs1 h0 hgt hz₀
  set n := maxGaussIndex Q
  let z₀ : ℚ_[p] := ((p ^ (sStar - 1) * w₀ : ℕ) : ℚ_[p])
  have hn2 := two_le_maxGaussIndex_of_nonempty_univarDiagSet h0 hgt
    ⟨z₀, (mem_univarFStar_iff.mp hz₀).1⟩
  have hg1 : 1 < padicGaussNorm Q := by
    obtain ⟨j, -, hj1⟩ := hgt; exact hj1.trans_le (norm_coeff_le_padicGaussNorm Q j)
  have hQ0 : Q ≠ 0 := padicGaussNorm_pos_iff.mp (zero_lt_one.trans hg1)
  have hcoeff_all : ∀ j, 1 ≤ j →
      ‖Q.coeff j‖ ≤ (p : ℝ) ^ ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1)) := fun j hj1 ↦ by
    by_cases hjd : j ≤ Q.natDegree
    · exact hclaim1_all j hj1 hjd
    · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hjd), norm_zero]
      exact (zpow_pos (p_pos (p := p)) _).le
  have hsplit : Q.eval ((p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) -
      ∑ j ∈ Finset.Icc 1 n, Q.coeff j * ((p : ℚ_[p]) ^ (sStar - 1) * (w : ℚ_[p])) ^ j ∈
      padicIntSet p := by
    rw [mem_padicIntSet_iff, eval_eq_sum_range]
    have hsum0 : ∑ j ∈ Finset.range (Q.natDegree + 1),
          Q.coeff j * (((p ^ (sStar - 1) * w : ℕ) : ℚ_[p])) ^ j =
        ∑ j ∈ Finset.Icc 1 Q.natDegree,
          Q.coeff j * ((p : ℚ_[p]) ^ (sStar - 1) * (w : ℚ_[p])) ^ j := by
      rw [Finset.sum_range_succ', h0, zero_mul, add_zero]
      refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun a _ b _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
          by have := Finset.mem_Icc.mp hj; omega⟩) fun i _ ↦ ?_
      · rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · push_cast; ring
    have hsplit_Icc : Finset.Icc 1 Q.natDegree =
        Finset.Icc 1 n ∪ Finset.Icc (n + 1) Q.natDegree := by
      have := maxGaussIndex_le_natDegree Q
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) Q.natDegree) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      have := (Finset.mem_Icc.mp hj1).2; have := (Finset.mem_Icc.mp hj2).1; omega
    rw [hsum0, hsplit_Icc, Finset.sum_union hdisj, add_sub_cancel_left]
    refine norm_sum_padic_le _ _ zero_le_one fun j hj ↦ ?_
    have hj_gt : n < j := (Finset.mem_Icc.mp hj).1
    have hj_lt : ‖Q.coeff j‖ ≤ (p : ℝ) ^ ((n : ℤ) * (sStar : ℤ) - ((n : ℤ) - 1) - 1) := by
      have hlt := (norm_coeff_lt_padicGaussNorm_of_gt_maxGaussIndex hQ0 hj_gt).trans_le
        (norm_coeff_maxGaussIndex Q ▸ hcoeff_all n (by omega))
      exact padic_norm_le_zpow_of_lt_succ (by simpa [sub_add_cancel] using hlt)
    rw [norm_mul, mul_pow, norm_mul, norm_p_pow_pow, norm_pow]
    have hw_pow : ‖(w : ℚ_[p])‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_natCast_le_one w)
    have hpow_eq : (p : ℝ) ^ (-(((sStar - 1 : ℕ) : ℤ) * (j : ℤ))) =
        (p : ℝ) ^ (-((sStar : ℤ) - 1) * (j : ℤ)) := by
      congr 1; have hc1 : ((sStar - 1 : ℕ) : ℤ) = (sStar : ℤ) - 1 := by omega
      rw [hc1]; ring
    rw [hpow_eq]
    refine (mul_le_mul hj_lt (mul_le_of_le_one_right (zpow_pos (p_pos (p := p)) _).le hw_pow)
      (by positivity) (zpow_pos (p_pos (p := p)) _).le).trans ?_
    rw [← zpow_add₀ (p_pos (p := p)).ne']
    refine zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le ?_
    have h1_nn : 0 ≤ (sStar : ℤ) - 1 := by omega
    have hjn : (n : ℤ) + 1 ≤ (j : ℤ) := by omega
    nlinarith
  have hchar1 := padicAddChar_eq_of_norm_sub_le_one (p := p)
    (w := ∑ j ∈ Finset.Icc 1 n, Q.coeff j * ((p : ℚ_[p]) ^ (sStar - 1) * (w : ℚ_[p])) ^ j)
    (mem_padicIntSet_iff.mp hsplit)
  rw [hchar1]
  have happrox : (∑ j ∈ Finset.Icc 1 n, Q.coeff j * ((p : ℚ_[p]) ^ (sStar - 1) * (w : ℚ_[p])) ^ j) -
      (p : ℚ_[p]) ^ (-(1 : ℤ)) * (((shiftedModPoly Q sStar).eval (w : ℤ) : ℤ) : ℚ_[p]) ∈
      padicIntSet p := by
    rw [mem_padicIntSet_iff]
    have heval_mod : (((shiftedModPoly Q sStar).eval (w : ℤ) : ℤ) : ℚ_[p]) =
        ∑ j ∈ Finset.Icc 1 n,
          (((let e : ℚ_[p] := (p : ℚ_[p]) ^ ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1)) * Q.coeff j
            if he : ‖e‖ ≤ 1 then ((PadicInt.toZMod (Padic.lift e he)).val : ℤ) else 0) : ℤ) :
            ℚ_[p]) * (w : ℚ_[p]) ^ j := by
      rw [shiftedModPoly_def, eval_finset_sum_poly, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [heval_mod, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine norm_sum_padic_le _ _ zero_le_one fun j hj ↦ ?_
    have hj1 := (Finset.mem_Icc.mp hj).1
    let e : ℚ_[p] := (p : ℚ_[p]) ^ ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1)) * Q.coeff j
    have he_le : ‖e‖ ≤ 1 := padic_norm_le_one_of_norm_mul_p_zpow_le (hcoeff_all j hj1)
    have hQ_coeff_eq : Q.coeff j * ((p : ℚ_[p]) ^ (sStar - 1) * (w : ℚ_[p])) ^ j =
        (p : ℚ_[p]) ^ (-(1 : ℤ)) * (e * (w : ℚ_[p]) ^ j) := by
      dsimp [e]
      have hexp : (j : ℤ) * ((sStar : ℤ) - 1) =
          -(1 : ℤ) + ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1)) := by ring
      have hp1 : ((p : ℚ_[p]) ^ (sStar - 1)) ^ j =
          (p : ℚ_[p]) ^ ((j : ℤ) * ((sStar : ℤ) - 1)) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul]
        congr 1
        have hs1_cast : ((sStar - 1 : ℕ) : ℤ) = (sStar : ℤ) - 1 := by omega
        rw [hs1_cast]; ring
      rw [mul_pow, hp1]
      calc Q.coeff j * ((p : ℚ_[p]) ^ ((j : ℤ) * ((sStar : ℤ) - 1)) * (w : ℚ_[p]) ^ j)
          = ((p : ℚ_[p]) ^ (-(1 : ℤ)) *
              (p : ℚ_[p]) ^ ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1))) *
              Q.coeff j * (w : ℚ_[p]) ^ j := by
            rw [← zpow_add₀ p_ne, ← hexp]; ring
        _ = (p : ℚ_[p]) ^ (-(1 : ℤ)) *
              ((p : ℚ_[p]) ^ ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1)) * Q.coeff j *
                (w : ℚ_[p]) ^ j) := by ring
    have hite : (if he : ‖e‖ ≤ 1 then ((PadicInt.toZMod (Padic.lift e he)).val : ℤ) else 0) =
        ((PadicInt.toZMod (Padic.lift e he_le)).val : ℤ) := by
      split_ifs
      rfl
    rw [hQ_coeff_eq, show (let e' : ℚ_[p] :=
        (p : ℚ_[p]) ^ ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1)) * Q.coeff j
      if he : ‖e'‖ ≤ 1 then ((PadicInt.toZMod (Padic.lift e' he)).val : ℤ) else 0) =
      ((PadicInt.toZMod (Padic.lift e he_le)).val : ℤ) from hite,
      ← mul_sub, ← sub_mul, norm_mul, norm_mul, norm_p_zpow_int, neg_neg, zpow_one]
    have hsub_norm : ‖e - (((PadicInt.toZMod (Padic.lift e he_le)).val : ℤ) : ℚ_[p])‖ ≤
        (p : ℝ)⁻¹ := by
      let ez : ℤ_[p] := Padic.lift e he_le
      let vz : ℤ_[p] := ((PadicInt.toZMod ez).val : ℤ_[p])
      have hv_eq : (((PadicInt.toZMod ez).val : ℤ) : ℚ_[p]) = (vz : ℚ_[p]) := by
        dsimp [vz]; simp
      have hdvd : PadicInt.toZMod (ez - vz) = 0 := by
        rw [map_sub, show PadicInt.toZMod vz = PadicInt.toZMod ez from by
          dsimp [vz]; rw [map_natCast, ZMod.natCast_zmod_val], sub_self]
      have hlt : ‖ez - vz‖ < 1 := (padicInt_toZMod_eq_zero_iff _).mp hdvd
      rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_lift, ← hv_eq] at hlt
      simpa [zpow_neg_one] using padic_norm_le_zpow_of_lt_succ (m := -1) (by simpa using hlt)
    have hw_pow : ‖(w : ℚ_[p]) ^ j‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_natCast_le_one w)
    calc (p : ℝ) * (‖e - (((PadicInt.toZMod (Padic.lift e he_le)).val : ℤ) : ℚ_[p])‖ *
            ‖(w : ℚ_[p]) ^ j‖)
        ≤ (p : ℝ) * ((p : ℝ)⁻¹ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsub_norm hw_pow (norm_nonneg _) (inv_nonneg.mpr (p_pos (p := p)).le))
            (p_pos (p := p)).le
      _ = 1 := by rw [mul_one, mul_inv_cancel₀ (p_pos (p := p)).ne']
  rw [padicAddChar_eq_of_norm_sub_le_one (mem_padicIntSet_iff.mp happrox)]
  simpa using padicAddChar_p_zpow_neg_mul_int (p := p) 1 ((shiftedModPoly Q sStar).eval (w : ℤ))

/-- Section 14 cluster-level oscillatory integral approximation (`main.tex` L2150–2158):
on each `p^{-(sStar-1)}`-cluster `r₀ ∈ univarClusters P H sStar`, the integral of
`padicAddChar p (P.eval z)` over `univarFStar P H sStar ∩ padicBall p r₀ (p^{-(sStar-1)})`
equals `c * p^{-sStar} ∑_{t=0}^{p-1} e^{2πi Q_r₀(t)/p}` up to `(d*(d-1)/2) * p^{-sStar}`,
for a unit-norm phase `c` and `Q_r₀ : ℤ[X]` with `deg Q_r₀ ≤ d`, `Q_r₀(0) = 0`, and nonconstant
modulo `p`. -/
theorem univarFStar_cluster_approx [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {d sStar : ℕ} {P : ℚ_[p][X]} {H : ℝ}
    (hdeg : P.natDegree ≤ d) (hdp : d < p) (hs1 : 1 ≤ sStar)
    (hH_le : H ≤ (p : ℝ) ^ (sStar : ℤ))
    (h0 : P.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖)
    {r₀ : ℕ} (hr₀ : r₀ ∈ univarClusters P H sStar) :
    ∃ (c : ℂ) (Q_mod : ℤ[X]), ‖c‖ = 1 ∧ Q_mod.natDegree ≤ d ∧ Q_mod.coeff 0 = 0 ∧
      (∃ k, 1 ≤ k ∧ ¬ (p : ℤ) ∣ Q_mod.coeff k) ∧
      ‖∫ z in univarFStar P H sStar ∩
          padicBall p (r₀ : ℚ_[p]) ((p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ))),
            padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) -
        c * ((p : ℂ) ^ (-(sStar : ℤ)) * ∑ t ∈ Finset.range p,
          Complex.exp (2 * Real.pi * Complex.I *
            ((Q_mod.eval (t : ℤ) : ℤ) : ℂ) / (p : ℂ)))‖ ≤
        ((d * (d - 1) / 2 : ℕ) : ℝ) * (p : ℝ) ^ (-(sStar : ℤ)) := by
  classical
  obtain ⟨hr₀_lt, w₀, _, hz₀_F⟩ := mem_univarClusters_iff.mp hr₀
  have hr₀_int : (r₀ : ℚ_[p]) ∈ padicIntSet p := by
    rw [mem_padicIntSet_iff]; exact norm_natCast_le_one r₀
  let Q := shiftedPoly P (r₀ : ℚ_[p])
  have hQ_deg : Q.natDegree ≤ d := (natDegree_shiftedPoly_le P _).trans hdeg
  have hQ0 : Q.coeff 0 = 0 := shiftedPoly_coeff_zero P _
  have hn2 := two_le_maxGaussIndex_of_nonempty_univarDiagSet h0 hgt
    ⟨_, (mem_univarFStar_iff.mp hz₀_F).1⟩
  have hshift₀ := univarFStar_shiftedPoly (p := p) hr₀_int (H := H) (sStar := sStar)
    (y := ((p ^ (sStar - 1) * w₀ : ℕ) : ℚ_[p]))
    (by rw [mem_padicIntSet_iff]; exact norm_natCast_le_one _) h0 hgt
  have hQ_gt : ∃ j, 2 ≤ j ∧ 1 < ‖Q.coeff j‖ := hshift₀.1.2.2 hn2
  have hz₀_Q : ((p ^ (sStar - 1) * w₀ : ℕ) : ℚ_[p]) ∈ univarFStar Q H sStar :=
    hshift₀.2.mpr (by simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hz₀_F)
  let Q_mod := shiftedModPoly Q sStar
  refine ⟨padicAddChar p (P.eval (r₀ : ℚ_[p])), Q_mod, norm_padicAddChar _,
    (shiftedModPoly_natDegree_le Q sStar).trans hQ_deg,
    shiftedModPoly_coeff_zero Q sStar,
    shiftedModPoly_nonconst hs1 hQ0 hQ_gt hz₀_Q, ?_⟩
  have hpow_eq : p ^ sStar = p ^ (sStar - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel hs1]
  have hlt_pow : ∀ w < p, r₀ + p ^ (sStar - 1) * w < p ^ sStar := fun w hw ↦ by
    rw [hpow_eq]
    calc r₀ + p ^ (sStar - 1) * w < p ^ (sStar - 1) + p ^ (sStar - 1) * w :=
          Nat.add_lt_add_right hr₀_lt _
      _ = p ^ (sStar - 1) * (w + 1) := by ring
      _ ≤ p ^ (sStar - 1) * p := Nat.mul_le_mul_left _ hw
  let W_good := (Finset.range p).filter fun w ↦
    ((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) ∈ univarFStar P H sStar
  let W_bad := (Finset.range p).filter fun w ↦
    ¬ (((p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) ∈ univarFStar Q H sStar)
  have hW_good_eq : W_good = (Finset.range p).filter fun w ↦
      ((p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) ∈ univarFStar Q H sStar := by
    ext w
    simp only [W_good, Finset.mem_filter, Finset.mem_range]
    have hsh := univarFStar_shiftedPoly (p := p) hr₀_int (H := H) (sStar := sStar)
      (y := ((p ^ (sStar - 1) * w : ℕ) : ℚ_[p]))
      (by rw [mem_padicIntSet_iff]; exact norm_natCast_le_one _) h0 hgt
    constructor
    · rintro ⟨hw, hmem⟩
      exact ⟨hw, hsh.2.mpr (by simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hmem)⟩
    · rintro ⟨hw, hmem⟩
      exact ⟨hw, by simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hsh.2.mp hmem⟩
  have hset_eq : univarFStar P H sStar ∩
        padicBall p (r₀ : ℚ_[p]) ((p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ))) =
      ⋃ w ∈ W_good, padicBall p ((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p])
        ((p : ℝ) ^ (-(sStar : ℤ))) := by
    rw [univarFStar_eq_biUnion_balls hs1 h0 hgt, Set.iUnion₂_inter]
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_univarFStarReps_iff, W_good,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨r, ⟨hr, hrF⟩, hzr, hzr₀⟩
      let r₁ := r % p ^ (sStar - 1); let w := r / p ^ (sStar - 1)
      have hr_split : r₁ + p ^ (sStar - 1) * w = r := Nat.mod_add_div r (p ^ (sStar - 1))
      have hw_lt : w < p := Nat.div_lt_of_lt_mul (by rwa [← hpow_eq])
      have hr₁_lt : r₁ < p ^ (sStar - 1) :=
        Nat.mod_lt r (pow_pos (Fact.out : p.Prime).pos _)
      have hz_ball1 : z ∈ padicBall p (r₁ : ℚ_[p]) ((p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ))) := by
        have h1 : ‖z - (r : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ)) :=
          (mem_padicBall_iff.mp hzr).trans
            (zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by omega))
        have h2 : ‖(r : ℚ_[p]) - (r₁ : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ)) := by
          rw [← hr_split]; push_cast
          rw [add_sub_cancel_left, norm_mul, norm_pow, Padic.norm_p, inv_pow,
            ← zpow_natCast, ← zpow_neg]
          exact mul_le_of_le_one_right (zpow_pos (p_pos (p := p)) _).le (norm_natCast_le_one w)
        rw [mem_padicBall_iff, show z - (r₁ : ℚ_[p]) =
          (z - (r : ℚ_[p])) + ((r : ℚ_[p]) - (r₁ : ℚ_[p])) by ring]
        exact (Padic.nonarchimedean _ _).trans (max_le h1 h2)
      have hr₁_eq : r₁ = r₀ := by
        by_contra hne
        exact Set.disjoint_left.mp (pairwiseDisjoint_padicBall_range (p := p) (sStar - 1)
          (Finset.mem_range.mpr hr₁_lt) (Finset.mem_range.mpr hr₀_lt) hne) hz_ball1 hzr₀
      refine ⟨w, ⟨hw_lt, ?_⟩, ?_⟩
      · simpa [← hr₁_eq, hr_split] using hrF
      · simpa [← hr₁_eq, hr_split] using hzr
    · rintro ⟨w, ⟨hw, hwF⟩, hzw⟩
      refine ⟨r₀ + p ^ (sStar - 1) * w, ⟨hlt_pow w hw, hwF⟩, hzw, ?_⟩
      have h1 : ‖z - ((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p])‖ ≤
          (p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ)) :=
        (mem_padicBall_iff.mp hzw).trans (zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by omega))
      have h2 : ‖((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) - (r₀ : ℚ_[p])‖ ≤
          (p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ)) := by
        push_cast
        rw [add_sub_cancel_left, norm_mul, norm_pow, Padic.norm_p, inv_pow,
          ← zpow_natCast, ← zpow_neg]
        exact mul_le_of_le_one_right (zpow_pos (p_pos (p := p)) _).le (norm_natCast_le_one w)
      rw [mem_padicBall_iff, show z - (r₀ : ℚ_[p]) =
        (z - ((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p])) +
        (((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) - (r₀ : ℚ_[p])) by ring]
      exact (Padic.nonarchimedean _ _).trans (max_le h1 h2)
  have hdisj : Set.PairwiseDisjoint (W_good : Set ℕ) fun w ↦
      padicBall p ((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) ((p : ℝ) ^ (-(sStar : ℤ))) := by
    intro w₁ hw₁ w₂ hw₂ hne
    have hw₁' := Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)
    have hw₂' := Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)
    have hneq_r : r₀ + p ^ (sStar - 1) * w₁ ≠ r₀ + p ^ (sStar - 1) * w₂ := fun h ↦ by
      have hp_pos : 0 < p ^ (sStar - 1) := pow_pos (Fact.out : p.Prime).pos _
      exact hne (Nat.eq_of_mul_eq_mul_left hp_pos (Nat.add_left_cancel h))
    exact pairwiseDisjoint_padicBall_range (p := p) sStar
      (Finset.mem_range.mpr (hlt_pow w₁ (Finset.mem_range.mp hw₁'.1)))
      (Finset.mem_range.mpr (hlt_pow w₂ (Finset.mem_range.mp hw₂'.1))) hneq_r
  have hint_all : IntegrableOn (fun z : ℚ_[p] ↦ padicAddChar p (P.eval z))
      (padicIntSet p) (TauCeti.localAddHaar ℚ_[p]) :=
    (continuous_padicAddChar.comp P.continuous).continuousOn.integrableOn_compact
      isCompact_padicIntSet
  have hsub_int : ∀ w ∈ W_good,
      padicBall p ((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) ((p : ℝ) ^ (-(sStar : ℤ))) ⊆
        padicIntSet p := fun w hw ↦ by
    rw [padicIntSet_eq_biUnion_padicBall (p := p) sStar]
    exact Set.subset_biUnion_of_mem
      (u := fun x : ℕ ↦ padicBall p (x : ℚ_[p]) ((p : ℝ) ^ (-(sStar : ℤ))))
      (Finset.mem_range.mpr (hlt_pow w (Finset.mem_range.mp (Finset.mem_filter.mp hw).1)))
  rw [hset_eq, MeasureTheory.integral_biUnion_finset W_good
    (fun w _ ↦ measurableSet_padicBall _ _) hdisj fun w hw ↦ hint_all.mono_set (hsub_int w hw)]
  have hterm_eq : ∀ w ∈ W_good,
      ∫ z in padicBall p ((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) ((p : ℝ) ^ (-(sStar : ℤ))),
        padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) =
      padicAddChar p (P.eval (r₀ : ℚ_[p])) * ((p : ℂ) ^ (-(sStar : ℤ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((Q_mod.eval (w : ℤ) : ℤ) : ℂ) / (p : ℂ))) := by
    intro w hw
    let zw : ℚ_[p] := ((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p])
    let yw : ℚ_[p] := ((p ^ (sStar - 1) * w : ℕ) : ℚ_[p])
    have hywF : yw ∈ univarFStar Q H sStar := by
      rw [hW_good_eq] at hw; exact (Finset.mem_filter.mp hw).2
    have hconst : EqOn (fun z ↦ padicAddChar p (P.eval z))
        (fun _ ↦ padicAddChar p (P.eval zw))
        (padicBall p zw ((p : ℝ) ^ (-(sStar : ℤ)))) := fun z hz ↦ by
      dsimp only
      have hz_shift : z - (r₀ : ℚ_[p]) ∈ padicBall p yw ((p : ℝ) ^ (-(sStar : ℤ))) := by
        rw [mem_padicBall_iff] at hz ⊢
        simpa [zw, yw, Nat.cast_add, add_sub_add_right_eq_sub, sub_sub] using hz
      have hQ_const := padicAddChar_eval_const_on_ball_of_FStar hs1 hQ0 hQ_gt hywF hz_shift
      have hPeval : P.eval z = P.eval (r₀ : ℚ_[p]) + Q.eval (z - (r₀ : ℚ_[p])) := by
        dsimp [Q]; rw [eval_shiftedPoly, add_sub_cancel, add_sub_cancel]
      have hPzw : P.eval zw = P.eval (r₀ : ℚ_[p]) + Q.eval yw := by
        dsimp [Q]; rw [eval_shiftedPoly]; simp [zw, yw]
      rw [hPeval, hPzw, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hQ_const]
    rw [setIntegral_congr_fun (measurableSet_padicBall _ _) hconst, setIntegral_const,
      localAddHaar_real_padicBall_zpow, Complex.real_smul]
    have hPzw : P.eval zw = P.eval (r₀ : ℚ_[p]) + Q.eval yw := by
      dsimp [Q]; rw [eval_shiftedPoly]; simp [zw, yw]
    rw [hPzw, AddChar.map_add_eq_mul,
      padicAddChar_eval_shifted_eq_stdAddChar hs1 hQ0 hQ_gt hz₀_Q w]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, norm_mul,
    norm_padicAddChar, one_mul, ← mul_sub, norm_mul,
    show ‖(p : ℂ) ^ (-(sStar : ℤ))‖ = (p : ℝ) ^ (-(sStar : ℤ)) by
      rw [norm_zpow, Complex.norm_natCast]]
  have hsum_diff : ∑ w ∈ W_good,
        Complex.exp (2 * Real.pi * Complex.I * ((Q_mod.eval (w : ℤ) : ℤ) : ℂ) / (p : ℂ)) -
      ∑ t ∈ Finset.range p,
        Complex.exp (2 * Real.pi * Complex.I * ((Q_mod.eval (t : ℤ) : ℤ) : ℂ) / (p : ℂ)) =
      -∑ w ∈ W_bad,
        Complex.exp (2 * Real.pi * Complex.I * ((Q_mod.eval (w : ℤ) : ℤ) : ℂ) / (p : ℂ)) := by
    have hpart : Finset.range p = W_good ∪ W_bad := by
      ext w
      rw [Finset.mem_union, hW_good_eq]
      simp only [W_bad, Finset.mem_filter, Finset.mem_range]
      tauto
    have hdisj_W : Disjoint W_good W_bad := by
      rw [Finset.disjoint_left, hW_good_eq]; intro w hw1 hw2
      exact (Finset.mem_filter.mp hw2).2 (Finset.mem_filter.mp hw1).2
    rw [hpart, Finset.sum_union hdisj_W]
    ring
  rw [hsum_diff, norm_neg, mul_comm ((p : ℝ) ^ (-(sStar : ℤ)))]
  refine mul_le_mul_of_nonneg_right ?_ (zpow_pos (p_pos (p := p)) _).le
  have hnorm_sum : ‖∑ w ∈ W_bad,
      Complex.exp (2 * Real.pi * Complex.I * ((Q_mod.eval (w : ℤ) : ℤ) : ℂ) / (p : ℂ))‖ ≤
      (W_bad.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ w ∈ W_bad, ‖Complex.exp
        (2 * Real.pi * Complex.I * ((Q_mod.eval (w : ℤ) : ℤ) : ℂ) / (p : ℂ))‖ = 1 := by
      intro w _
      rw [show (2 * Real.pi * Complex.I * ((Q_mod.eval (w : ℤ) : ℤ) : ℂ) / (p : ℂ)) =
        (((2 * Real.pi * ((Q_mod.eval (w : ℤ) : ℤ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact hnorm_sum.trans (by
    exact_mod_cast section14_claim2 hQ_deg hdp hs1 hH_le hQ0 hQ_gt hz₀_Q
      (Finset.filter_subset _ _) (fun w hw ↦ (Finset.mem_filter.mp hw).2))

end ModPApprox

end Papers.arxiv_2012_08211

end
