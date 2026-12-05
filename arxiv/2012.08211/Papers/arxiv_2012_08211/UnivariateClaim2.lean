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

public import Papers.arxiv_2012_08211.UnivariateShift

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Section 14 Claim 2: Exceptional Residue Bound in a Cluster

Formalizes mod-`p` root counting (`padic_poly_mod_p_root_card_le`) and Section 14 Claim 2
(`section14_claim2`, `main.tex` L2132–2148) of `arXiv:2012.08211v1`: inside a cluster containing a
point of `univarFStar Q H sStar`, at most `d * (d - 1) / 2` residues `w ∈ {0, ..., p - 1}` fail
to lie in `univarFStar Q H sStar`, under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_08211

open Polynomial Set

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma p_pos : (0 : ℝ) < p := zero_lt_one.trans one_lt_p

private lemma norm_natCast_le_one (m : ℕ) : ‖(m : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (m : ℤ)

private lemma norm_p_pow_pow (a b : ℕ) :
    ‖((p : ℚ_[p]) ^ a) ^ b‖ = (p : ℝ) ^ (-((a : ℤ) * (b : ℤ))) := by
  rw [← pow_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_mul]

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

private lemma norm_factorial_eq_one {k : ℕ} (hk : k < p) : ‖(k.factorial : ℚ_[p])‖ = 1 :=
  inv_eq_one.mp (inv_norm_factorial_padic_eq_one_of_lt_prime (p := p) hk)

private lemma norm_choose_eq_one {n k : ℕ} (hkn : k ≤ n) (hnp : n < p) :
    ‖((n.choose k : ℕ) : ℚ_[p])‖ = 1 := by
  have hmul := Nat.choose_mul_factorial_mul_factorial hkn
  have hn1 := norm_factorial_eq_one (p := p) hnp
  have hk1 := norm_factorial_eq_one (p := p) (hkn.trans_lt hnp)
  have hnk1 := norm_factorial_eq_one (p := p) ((Nat.sub_le n k).trans_lt hnp)
  have hnorm := congr_arg (fun m : ℕ ↦ ‖(m : ℚ_[p])‖) hmul
  push_cast at hnorm
  rw [norm_mul, norm_mul, hk1, hnk1, mul_one, mul_one] at hnorm
  exact hnorm.trans hn1

private lemma norm_choose_mul_pow_le {P : ℚ_[p][X]} {z : ℚ_[p]} (hz : z ∈ padicIntSet p)
    (a b m n : ℕ) :
    ‖((a.choose b : ℕ) : ℚ_[p]) * P.coeff m * z ^ n‖ ≤ ‖P.coeff m‖ := by
  rw [norm_mul, norm_mul, norm_pow]
  have h1 := mul_le_of_le_one_left (norm_nonneg (P.coeff m))
    (norm_natCast_le_one (p := p) (a.choose b))
  have h2 := mul_le_of_le_one_right (norm_nonneg (P.coeff m))
    (pow_le_one₀ (norm_nonneg z) (mem_padicIntSet_iff.mp hz) (n := n))
  exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg z) n)).trans h2

private lemma norm_hasseDeriv_maxGaussIndex_self (P : ℚ_[p][X]) {z : ℚ_[p]}
    (hz : z ∈ padicIntSet p) :
    ‖(P.hasseDeriv (maxGaussIndex P)).eval z‖ = padicGaussNorm P := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  · set n := maxGaussIndex P
    have hdeg : (P.hasseDeriv n).natDegree < P.natDegree + 1 :=
      Nat.lt_succ_of_le ((natDegree_hasseDeriv_le P n).trans (Nat.sub_le _ _))
    rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ']
    simp only [hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero,
      mul_one]
    have hrem : ‖∑ i ∈ Finset.range P.natDegree,
        (((i + 1 + n).choose n : ℕ) : ℚ_[p]) * P.coeff (i + 1 + n) * z ^ (i + 1)‖ <
        padicGaussNorm P :=
      norm_sum_padic_lt _ _ (padicGaussNorm_pos_iff.mpr hP0) fun i _ ↦
        (norm_choose_mul_pow_le hz _ _ _ _).trans_lt
          (norm_coeff_lt_padicGaussNorm_of_gt_maxGaussIndex hP0 (by omega))
    rw [add_comm, Padic.add_eq_max_of_ne (by rw [norm_coeff_maxGaussIndex]; exact hrem.ne'),
      norm_coeff_maxGaussIndex, max_eq_left hrem.le]

end Helpers

section ClaimTwo

variable {p : ℕ} [Fact p.Prime]

private lemma padic_poly_mod_p_root_card_le {R : ℚ_[p][X]} {m : ℕ} (hR0 : R ≠ 0)
    (hdeg : R.natDegree ≤ m) :
    ((Finset.range p).filter fun (w : ℕ) ↦ ‖R.eval (w : ℚ_[p])‖ < padicGaussNorm R).card ≤ m := by
  classical
  have hg_pos : 0 < padicGaussNorm R := padicGaussNorm_pos_iff.mpr hR0
  obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
    (fun j ↦ ‖R.coeff j‖)
  have hne0 : R.coeff i₀ ≠ 0 := fun h ↦ by
    have hEq := hi₀_eq.symm.trans (padicGaussNorm_def R).symm
    rw [h, norm_zero] at hEq
    linarith
  let c : ℚ_[p] := (R.coeff i₀)⁻¹
  have hc_norm : ‖c‖ = (padicGaussNorm R)⁻¹ := by
    dsimp [c]; rw [norm_inv, ← hi₀_eq, padicGaussNorm_def]
  let S : ℚ_[p][X] := c • R
  have hS_gauss : padicGaussNorm S = 1 := by
    dsimp [S]; rw [padicGaussNorm_smul, hc_norm, inv_mul_cancel₀ hg_pos.ne']
  have hS_coeff_le : ∀ j, ‖S.coeff j‖ ≤ 1 := padicGaussNorm_le_iff.mp hS_gauss.le
  let S_int : ℤ_[p][X] := ∑ j ∈ Finset.range (S.natDegree + 1),
    C (Padic.lift (S.coeff j) (hS_coeff_le j)) * X ^ j
  let S_mod : (ZMod p)[X] := S_int.map PadicInt.toZMod
  have hS_mod_ne : S_mod ≠ 0 := by
    intro h0
    have hcoeff := congr_arg (fun f : (ZMod p)[X] ↦ f.coeff i₀) h0
    rw [coeff_zero, coeff_map, coeff_finset_sum_poly] at hcoeff
    have hi₀_S : i₀ ≤ S.natDegree := by
      by_contra! hlt
      have hcz := coeff_eq_zero_of_natDegree_lt hlt
      have hsc : S.coeff i₀ = 1 := by
        dsimp [S, c]; exact inv_mul_cancel₀ hne0
      rw [hsc] at hcz; exact one_ne_zero hcz
    rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ by
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji])
      (fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hi₀_S)))),
      coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoeff
    have h1 : Padic.lift (S.coeff i₀) (hS_coeff_le i₀) = 1 := PadicInt.ext (by
      rw [PadicInt.coe_lift]; dsimp [S, c]
      exact inv_mul_cancel₀ hne0)
    rw [h1, map_one] at hcoeff
    exact one_ne_zero hcoeff
  have hS_mod_deg : S_mod.natDegree ≤ m := by
    refine natDegree_map_le.trans ?_
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
    exact (natDegree_C_mul_X_pow_le _ j).trans
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans ((natDegree_smul_le c R).trans hdeg))
  have hinj : Set.InjOn (fun w : ℕ ↦ (w : ZMod p))
      ((Finset.range p).filter fun (w : ℕ) ↦ ‖R.eval (w : ℚ_[p])‖ < padicGaussNorm R : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
    rw [← ZMod.val_natCast_of_lt ha', ← ZMod.val_natCast_of_lt hb', hab]
  have hroot : ∀ w ∈ (Finset.range p).filter fun (w : ℕ) ↦
        ‖R.eval (w : ℚ_[p])‖ < padicGaussNorm R,
      (w : ZMod p) ∈ S_mod.roots := by
    intro w hw
    have hw_lt : ‖R.eval (w : ℚ_[p])‖ < padicGaussNorm R := (Finset.mem_filter.mp hw).2
    have hSeval : S.eval (w : ℚ_[p]) = ((S_int.eval (w : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
      dsimp [S_int]
      rw [eval_finset_sum_poly, eval_eq_sum_range]
      simp [eval_mul, eval_C, eval_pow, eval_X]
    have hnorm_lt : ‖S_int.eval (w : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_def, ← hSeval]
      dsimp [S]; rw [eval_smul, smul_eq_mul, norm_mul, hc_norm]
      exact (inv_mul_lt_one₀ hg_pos).mpr hw_lt
    have hmod0 : S_mod.eval (w : ZMod p) = 0 := by
      dsimp [S_mod]
      rw [eval_map, ← map_natCast PadicInt.toZMod w, Polynomial.eval₂_hom]
      exact (padicInt_toZMod_eq_zero_iff _).mpr hnorm_lt
    exact (mem_roots hS_mod_ne).mpr hmod0
  refine (Finset.card_le_card_of_injOn (fun w : ℕ ↦ (w : ZMod p))
    (fun w hw ↦ Multiset.mem_toFinset.mpr (hroot w hw)) hinj).trans ?_
  exact ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans hS_mod_deg

/-- Section 14 Claim 2 (`main.tex` L2132–2148): in a cluster where
`((p ^ (sStar - 1) * w₀ : ℕ) : ℚ_[p]) ∈ univarFStar Q H sStar`, every set `S ⊆ Finset.range p`
of exceptional residues failing `univarFStar Q H sStar` has cardinality at most `d * (d - 1) / 2`.
-/
theorem section14_claim2 {d sStar : ℕ} {Q : ℚ_[p][X]} {H : ℝ}
    (hdeg : Q.natDegree ≤ d) (hdp : d < p) (hs1 : 1 ≤ sStar)
    (hH_le : H ≤ (p : ℝ) ^ (sStar : ℤ))
    (h0 : Q.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖Q.coeff j‖)
    {w₀ : ℕ}
    (hz₀ : (((p ^ (sStar - 1) * w₀ : ℕ) : ℚ_[p]) ∈ univarFStar Q H sStar))
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.range p)
    (hS_bad : ∀ w ∈ S, ((p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) ∉ univarFStar Q H sStar) :
    S.card ≤ d * (d - 1) / 2 := by
  classical
  set n := maxGaussIndex Q
  set z₀ : ℚ_[p] := ((p ^ (sStar - 1) * w₀ : ℕ) : ℚ_[p])
  have hn2 := two_le_maxGaussIndex_of_nonempty_univarDiagSet h0 hgt
    ⟨z₀, (mem_univarFStar_iff.mp hz₀).1⟩
  have hg1 : 1 < padicGaussNorm Q := by
    obtain ⟨j, -, hj1⟩ := hgt; exact hj1.trans_le (norm_coeff_le_padicGaussNorm Q j)
  have hQ0 : Q ≠ 0 := padicGaussNorm_pos_iff.mp (zero_lt_one.trans hg1)
  have hn_lt_p : n < p := (maxGaussIndex_le_natDegree Q).trans_lt (hdeg.trans_lt hdp)
  obtain ⟨hclaim1_all, _⟩ := section14_claim1 hs1 h0 hgt hz₀
  have hcoeff_n : ∀ j, 1 ≤ j → j ≤ n →
      ‖Q.coeff j‖ ≤ (p : ℝ) ^ ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1)) :=
    fun j hj1 hjn ↦ hclaim1_all j hj1 (hjn.trans (maxGaussIndex_le_natDegree Q))
  let R : ℕ → ℚ_[p][X] := fun k ↦ ∑ j ∈ Finset.Icc k n,
    C (((j.choose k : ℕ) : ℚ_[p]) * Q.coeff j *
      ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - k)) * X ^ (j - k)
  let M : ℕ → ℝ := fun k ↦ padicGaussNorm (R k)
  have hR_ne : ∀ k, 1 ≤ k → k ≤ n → R k ≠ 0 := fun k hk1 hkn ↦ by
    intro h0'
    have hcoeff0 := congr_arg (fun f : ℚ_[p][X] ↦ f.coeff (n - k)) h0'
    dsimp [R] at hcoeff0
    rw [coeff_finset_sum_poly, Finset.sum_eq_single n (fun j hj hjn ↦ by
      rw [coeff_C_mul_X_pow]; split_ifs with h
      · exfalso; have := Finset.mem_Icc.mp hj; omega
      · rfl)
      (fun hmem ↦ False.elim (hmem (Finset.mem_Icc.mpr ⟨hkn, le_rfl⟩))),
      coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoeff0
    have hnorm0 := congr_arg norm hcoeff0
    rw [norm_zero, norm_mul, norm_mul, norm_choose_eq_one hkn hn_lt_p, one_mul,
      norm_coeff_maxGaussIndex, norm_p_pow_pow] at hnorm0
    have hpos : 0 < padicGaussNorm Q * (p : ℝ) ^ (-(((sStar - 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ))) :=
      mul_pos (zero_lt_one.trans hg1) (zpow_pos (p_pos (p := p)) _)
    linarith
  have hR_deg : ∀ k, 1 ≤ k → k ≤ n → (R k).natDegree ≤ n - k := fun k hk1 hkn ↦ by
    dsimp [R]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le_sub_right (Finset.mem_Icc.mp hj).2 k)
  have heval_eq_or_lt : ∀ k, 1 ≤ k → k ≤ n → ∀ w : ℕ,
      (‖(R k).eval (w : ℚ_[p])‖ = M k →
        ‖(Q.hasseDeriv k).eval ((p ^ (sStar - 1) * w : ℕ) : ℚ_[p])‖ = M k) ∧
      (‖(R k).eval (w : ℚ_[p])‖ < M k →
        ‖(Q.hasseDeriv k).eval ((p ^ (sStar - 1) * w : ℕ) : ℚ_[p])‖ < M k) := by
    intro k _ hkn w
    have hdiff := norm_hasseDeriv_eval_p_mul_sub_lt_gauss (sStar := sStar) hdeg hdp hkn w
      (norm_natCast_le_one w) hg1
    have hsplit : (Q.hasseDeriv k).eval ((p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) =
        ((Q.hasseDeriv k).eval ((p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) -
          (R k).eval (w : ℚ_[p])) + (R k).eval (w : ℚ_[p]) := by ring
    constructor
    · intro heq
      rw [hsplit, add_comm, Padic.add_eq_max_of_ne (by linarith), max_eq_left (by linarith), heq]
    · intro hlt
      rw [hsplit]
      exact (Padic.nonarchimedean _ _).trans_lt (max_lt hdiff hlt)
  have hderiv_le_M : ∀ k, 1 ≤ k → k ≤ n → ∀ w : ℕ,
      ‖(Q.hasseDeriv k).eval ((p ^ (sStar - 1) * w : ℕ) : ℚ_[p])‖ ≤ M k := fun k _ hkn w ↦ by
    have hdiff := norm_hasseDeriv_eval_p_mul_sub_lt_gauss (sStar := sStar) hdeg hdp hkn w
      (norm_natCast_le_one w) hg1
    have hRk_le : ‖(R k).eval (w : ℚ_[p])‖ ≤ M k :=
      norm_eval_le_padicGaussNorm (norm_natCast_le_one w)
    have hsplit : (Q.hasseDeriv k).eval ((p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) =
        ((Q.hasseDeriv k).eval ((p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) -
          (R k).eval (w : ℚ_[p])) + (R k).eval (w : ℚ_[p]) := by ring
    rw [hsplit]
    exact (Padic.nonarchimedean _ _).trans (max_le hdiff.le hRk_le)
  have hMk_le : ∀ k, 1 ≤ k → k ≤ n →
      M k ≤ (p : ℝ) ^ ((k : ℤ) * (sStar : ℤ) - ((k : ℤ) - 1)) := fun k hk1 hkn ↦ by
    dsimp [M, R]
    rw [padicGaussNorm_le_iff]
    intro i
    rw [coeff_finset_sum_poly]
    refine norm_sum_padic_le _ _ (zpow_pos (p_pos (p := p)) _).le fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.mp hj
    rw [coeff_C_mul_X_pow]
    split_ifs with hij
    · rw [norm_mul, norm_mul, norm_p_pow_pow]
      have h1 := mul_le_of_le_one_left (norm_nonneg (Q.coeff j))
        (norm_natCast_le_one (p := p) (j.choose k))
      have hjc := hcoeff_n j (by omega) hj_mem.2
      have hpow_eq : (p : ℝ) ^ (-(((sStar - 1 : ℕ) : ℤ) * ((j - k : ℕ) : ℤ))) =
          (p : ℝ) ^ (-((sStar : ℤ) - 1) * ((j : ℤ) - (k : ℤ))) := by
        congr 1
        have hc1 : ((sStar - 1 : ℕ) : ℤ) = (sStar : ℤ) - 1 := by omega
        have hc2 : ((j - k : ℕ) : ℤ) = (j : ℤ) - (k : ℤ) := by omega
        rw [hc1, hc2]; ring
      rw [hpow_eq]
      refine ((mul_le_mul_of_nonneg_right h1 (zpow_pos (p_pos (p := p)) _).le).trans
        (mul_le_mul_of_nonneg_right hjc (zpow_pos (p_pos (p := p)) _).le)).trans ?_
      rw [← zpow_add₀ (p_pos (p := p)).ne']
      exact zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by linarith)
    · rw [norm_zero]; exact (zpow_pos (p_pos (p := p)) _).le
  obtain ⟨hd1_z0, hd2_z0, _, _⟩ := univarFStar_deriv_one_two h0 hgt hz₀
  have hM1 : M 1 = (p : ℝ) ^ (sStar : ℤ) := by
    have h1 := hderiv_le_M 1 le_rfl (by omega) w₀
    rw [hasseDeriv_one, hd1_z0] at h1
    exact le_antisymm (by simpa using hMk_le 1 le_rfl (by omega)) h1
  have hM2 : M 2 = (p : ℝ) ^ (2 * (sStar : ℤ) - 1) := by
    have h2 := hderiv_le_M 2 (by omega) hn2 w₀
    rw [hd2_z0] at h2
    exact le_antisymm (by simpa using hMk_le 2 (by omega) hn2) h2
  have hM_ratio : ∀ k, 1 ≤ k → k + 1 ≤ n →
      M (k + 1) ≤ (p : ℝ) ^ ((sStar : ℤ) - 1) * M k := fun k hk1 hkn ↦ by
    dsimp [M, R]
    rw [padicGaussNorm_le_iff]
    intro i
    rw [coeff_finset_sum_poly]
    have hMk_pos : 0 < M k := padicGaussNorm_pos_iff.mpr (hR_ne k hk1 (by omega))
    refine norm_sum_padic_le _ _ (mul_nonneg (zpow_pos (p_pos (p := p)) _).le hMk_pos.le)
      fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.mp hj
    rw [coeff_C_mul_X_pow]
    split_ifs with hij
    · have hchoose_id : ((k + 1 : ℕ) : ℚ_[p]) * ((j.choose (k + 1) : ℕ) : ℚ_[p]) =
          ((j - k : ℕ) : ℚ_[p]) * ((j.choose k : ℕ) : ℚ_[p]) := by
        exact_mod_cast (show (k + 1) * j.choose (k + 1) = (j - k) * j.choose k by
          rw [mul_comm, Nat.choose_succ_right_eq, mul_comm (j - k)])
      have hk1_norm : ‖((k + 1 : ℕ) : ℚ_[p])‖ = 1 := by
        have hk1_lt : k + 1 < p := hkn.trans_lt hn_lt_p
        have h1 := norm_factorial_eq_one (p := p) hk1_lt
        have h2 := norm_factorial_eq_one (p := p) (by omega : k < p)
        rw [Nat.factorial_succ, Nat.cast_mul, norm_mul, h2, mul_one] at h1
        exact h1
      have hterm_norm : ‖((j.choose (k + 1) : ℕ) : ℚ_[p]) * Q.coeff j *
            ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - (k + 1))‖ ≤
          ‖((j.choose k : ℕ) : ℚ_[p]) * Q.coeff j *
            ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - k)‖ * (p : ℝ) ^ ((sStar : ℤ) - 1) := by
        have hp_pow_eq : ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - k) =
            ((p : ℚ_[p]) ^ (sStar - 1)) * ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - (k + 1)) := by
          rw [← pow_succ', show j - (k + 1) + 1 = j - k by omega]
        have hnorm_p_s : ‖(p : ℚ_[p]) ^ (sStar - 1)‖ = (p : ℝ) ^ (-((sStar : ℤ) - 1)) := by
          rw [norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
          congr 1; omega
        calc ‖((j.choose (k + 1) : ℕ) : ℚ_[p]) * Q.coeff j *
                ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - (k + 1))‖
            = ‖((k + 1 : ℕ) : ℚ_[p]) * ((j.choose (k + 1) : ℕ) : ℚ_[p])‖ * ‖Q.coeff j‖ *
                ‖((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - (k + 1))‖ := by
                rw [norm_mul, norm_mul, norm_mul, hk1_norm, one_mul]
          _ = ‖((j - k : ℕ) : ℚ_[p])‖ * (‖((j.choose k : ℕ) : ℚ_[p])‖ * ‖Q.coeff j‖ *
                ‖((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - (k + 1))‖) := by
                rw [hchoose_id, norm_mul]; ring
          _ ≤ 1 * (‖((j.choose k : ℕ) : ℚ_[p]) * Q.coeff j *
                ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - (k + 1))‖) := by
                rw [norm_mul, norm_mul]
                exact mul_le_mul_of_nonneg_right (norm_natCast_le_one (j - k)) (by positivity)
          _ = ‖((j.choose k : ℕ) : ℚ_[p]) * Q.coeff j *
                ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - k)‖ * (p : ℝ) ^ ((sStar : ℤ) - 1) := by
                rw [one_mul, hp_pow_eq, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hnorm_p_s]
                have hcancel : (p : ℝ) ^ (-((sStar : ℤ) - 1)) * (p : ℝ) ^ ((sStar : ℤ) - 1) = 1 :=
                  by rw [← zpow_add₀ (p_pos (p := p)).ne', neg_add_cancel, zpow_zero]
                calc ‖((j.choose k : ℕ) : ℚ_[p])‖ * ‖Q.coeff j‖ *
                      ‖((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - (k + 1))‖
                    = ‖((j.choose k : ℕ) : ℚ_[p])‖ * ‖Q.coeff j‖ *
                        ‖((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - (k + 1))‖ *
                        ((p : ℝ) ^ (-((sStar : ℤ) - 1)) * (p : ℝ) ^ ((sStar : ℤ) - 1)) := by
                      rw [hcancel, mul_one]
                  _ = _ := by ring
      have hcoeff_Rk : ‖((j.choose k : ℕ) : ℚ_[p]) * Q.coeff j *
            ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - k)‖ ≤ M k := by
        have hc : (R k).coeff (j - k) =
            ((j.choose k : ℕ) : ℚ_[p]) * Q.coeff j * ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - k) := by
          dsimp [R]
          rw [coeff_finset_sum_poly, Finset.sum_eq_single j (fun m hm hmj ↦ by
            rw [coeff_C_mul_X_pow]; split_ifs with h
            · exfalso; have := Finset.mem_Icc.mp hm; omega
            · rfl)
            (fun hmem ↦ False.elim (hmem (Finset.mem_Icc.mpr ⟨by omega, hj_mem.2⟩))),
            coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact hc ▸ norm_coeff_le_padicGaussNorm (R k) (j - k)
      exact hterm_norm.trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcoeff_Rk (zpow_pos (p_pos (p := p)) _).le)
    · rw [norm_zero]; exact mul_nonneg (zpow_pos (p_pos (p := p)) _).le hMk_pos.le
  have hbad_sub : S ⊆ (Finset.Icc 1 (n - 1)).biUnion fun k ↦
      (Finset.range p).filter fun (w : ℕ) ↦ ‖(R k).eval (w : ℚ_[p])‖ < M k := by
    intro w hw
    have hw_r := Finset.mem_range.mp (hS_sub hw)
    have hwNF := hS_bad w hw
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hnot
    push Not at hnot
    have hgood : ∀ k, 1 ≤ k → k ≤ n - 1 →
        ‖(Q.hasseDeriv k).eval ((p ^ (sStar - 1) * w : ℕ) : ℚ_[p])‖ = M k := fun k hk1 hkn ↦ by
      have hge := hnot k ⟨hk1, hkn⟩ hw_r
      have hle : ‖(R k).eval (w : ℚ_[p])‖ ≤ M k :=
        norm_eval_le_padicGaussNorm (norm_natCast_le_one w)
      exact (heval_eq_or_lt k hk1 (by omega) w).1 (le_antisymm hle hge)
    let z : ℚ_[p] := ((p ^ (sStar - 1) * w : ℕ) : ℚ_[p])
    have hz_int : z ∈ padicIntSet p := by
      rw [mem_padicIntSet_iff]; exact norm_natCast_le_one _
    have hd1 : ‖Q.derivative.eval z‖ = (p : ℝ) ^ (sStar : ℤ) := by
      rw [← hasseDeriv_one, hgood 1 le_rfl (by omega), hM1]
    have hd2 : ‖(Q.hasseDeriv 2).eval z‖ = (p : ℝ) ^ (2 * (sStar : ℤ) - 1) := by
      rcases eq_or_lt_of_le hn2 with hn2_eq | hn2_lt
      · have heq := norm_hasseDeriv_maxGaussIndex_self Q hz_int
        have hz0_int : z₀ ∈ padicIntSet p :=
          (mem_univarDiagSet_iff.mp (mem_univarFStar_iff.mp hz₀).1).1
        have hz0_eq2 := norm_hasseDeriv_maxGaussIndex_self Q hz0_int
        rw [show maxGaussIndex Q = 2 from hn2_eq.symm] at heq hz0_eq2
        rw [heq, ← hz0_eq2, hd2_z0]
      · rw [hgood 2 (by omega) (by omega), hM2]
    have hle_all : ∀ k, 1 ≤ k → k ≤ n →
        ‖(Q.hasseDeriv k).eval z‖ ≤ (p : ℝ) ^ ((k : ℤ) * (sStar : ℤ) - ((k : ℤ) - 1)) :=
      fun k hk1 hkn ↦ (hderiv_le_M k hk1 hkn w).trans (hMk_le k hk1 hkn)
    have hratio : ∀ k, 2 ≤ k → k ≤ n →
        ‖(Q.hasseDeriv k).eval z‖ < (p : ℝ) ^ (sStar : ℤ) * ‖(Q.hasseDeriv (k - 1)).eval z‖ := by
      intro k hk2 hkn
      have hk1 : 1 ≤ k - 1 := by omega
      have hkm1_le : k - 1 ≤ n - 1 := by omega
      have hk_add : (k - 1) + 1 = k := by omega
      have h1 := (hderiv_le_M k (by omega) hkn w).trans (hk_add ▸ hM_ratio (k - 1) hk1 (by omega))
      rw [← hgood (k - 1) hk1 hkm1_le] at h1
      have hpos : 0 < ‖(Q.hasseDeriv (k - 1)).eval z‖ := by
        rw [hgood (k - 1) hk1 hkm1_le]
        exact padicGaussNorm_pos_iff.mpr (hR_ne (k - 1) hk1 (by omega))
      exact h1.trans_lt (mul_lt_mul_of_pos_right
        (zpow_lt_zpow_right₀ (one_lt_p (p := p)) (by omega : (sStar : ℤ) - 1 < (sStar : ℤ))) hpos)
    have hJ_ord : ∀ k, 3 ≤ k → k ≤ n →
        ‖(Q.hasseDeriv k).eval z‖ ^ ((k : ℝ)⁻¹) <
          ‖(Q.hasseDeriv 2).eval z‖ ^ ((2 : ℝ)⁻¹) := by
      intro k hk3 hkn
      have hle_k := hle_all k (by omega) hkn
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have h1 := Real.rpow_le_rpow (norm_nonneg _) hle_k (inv_nonneg.mpr hk_pos.le)
      rw [← Real.rpow_intCast, ← Real.rpow_mul (p_pos (p := p)).le] at h1
      have h2_eq : ‖(Q.hasseDeriv 2).eval z‖ ^ ((2 : ℝ)⁻¹) = (p : ℝ) ^ ((sStar : ℝ) - 1 / 2) := by
        rw [hd2, ← Real.rpow_intCast, ← Real.rpow_mul (p_pos (p := p)).le]
        congr 1; push_cast; ring
      rw [h2_eq]
      refine h1.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (one_lt_p (p := p)) ?_)
      rw [mul_inv_lt_iff₀ hk_pos]
      have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      push_cast; linarith
    have h2_lt_1 : ‖(Q.hasseDeriv 2).eval z‖ ^ ((2 : ℝ)⁻¹) < ‖Q.derivative.eval z‖ := by
      rw [hd1, hd2, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul (p_pos (p := p)).le]
      refine Real.rpow_lt_rpow_of_exponent_lt (one_lt_p (p := p)) ?_
      push_cast; linarith
    have hJ_eq : univarJ Q z = (p : ℝ) ^ ((sStar : ℝ) - 1 / 2) := by
      have h2_eq : ‖(Q.hasseDeriv 2).eval z‖ ^ ((2 : ℝ)⁻¹) = (p : ℝ) ^ ((sStar : ℝ) - 1 / 2) := by
        rw [hd2, ← Real.rpow_intCast, ← Real.rpow_mul (p_pos (p := p)).le]
        congr 1; push_cast; ring
      rw [← h2_eq]
      refine le_antisymm ((univarJ_le_iff (Real.rpow_nonneg (norm_nonneg _) _)).mpr fun k hk ↦ ?_)
        (hasseDeriv_rpow_le_univarJ Q z le_rfl)
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).1 with rfl | hk3
      · exact le_rfl
      · by_cases hkn : k ≤ n
        · exact (hJ_ord k hk3 hkn).le
        · have hk_lt_g : ‖(Q.hasseDeriv k).eval z‖ < padicGaussNorm Q := by
            have hdeg_k : (Q.hasseDeriv k).natDegree < Q.natDegree + 1 :=
              Nat.lt_succ_of_le ((natDegree_hasseDeriv_le Q k).trans (Nat.sub_le _ _))
            rw [eval_eq_sum_range' hdeg_k]
            refine norm_sum_padic_lt _ _ (zero_lt_one.trans hg1) fun i _ ↦ ?_
            rw [hasseDeriv_coeff]
            exact (norm_choose_mul_pow_le hz_int _ _ _ _).trans_lt
              (norm_coeff_lt_padicGaussNorm_of_gt_maxGaussIndex hQ0 (j := i + k) (by omega))
          have hn_rpow : (padicGaussNorm Q) ^ ((k : ℝ)⁻¹) <
              (padicGaussNorm Q) ^ ((n : ℝ)⁻¹) :=
            Real.rpow_lt_rpow_of_exponent_lt hg1
              (inv_strictAnti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : n < k)))
          have hk_lt_n : ‖(Q.hasseDeriv k).eval z‖ ^ ((k : ℝ)⁻¹) <
              ‖(Q.hasseDeriv n).eval z‖ ^ ((n : ℝ)⁻¹) := by
            rw [norm_hasseDeriv_maxGaussIndex_self Q hz_int]
            exact (Real.rpow_lt_rpow (norm_nonneg _) hk_lt_g
              (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))).trans hn_rpow
          refine hk_lt_n.le.trans ?_
          rcases eq_or_lt_of_le hn2 with hn2_eq | hn2_lt
          · rw [show n = 2 from hn2_eq.symm]; norm_num
          · exact (hJ_ord n hn2_lt le_rfl).le
    have hH_eq : univarH Q z = (p : ℝ) ^ (sStar : ℤ) := by
      rw [univarH_eq_max_deriv_univarJ, hd1, hJ_eq, max_eq_left]
      rw [← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le (one_lt_p (p := p)).le (by push_cast; linarith)
    have hJ_gt : (p : ℝ) ^ ((sStar : ℤ) - 1) < univarJ Q z := by
      rw [hJ_eq, ← Real.rpow_intCast]
      exact Real.rpow_lt_rpow_of_exponent_lt (one_lt_p (p := p)) (by push_cast; linarith)
    have hJ_le : univarJ Q z ≤ (p : ℝ) ^ (sStar : ℤ) := by
      rw [hJ_eq, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le (one_lt_p (p := p)).le (by push_cast; linarith)
    exact hwNF (mem_univarFStar_iff.mpr
      ⟨mem_univarDiagSet_iff.mpr ⟨hz_int, hJ_gt, hJ_le, hd1.le, hH_eq.symm ▸ hH_le⟩,
        hJ_ord, h2_lt_1, hratio⟩)
  refine (Finset.card_le_card hbad_sub).trans (Finset.card_biUnion_le.trans ?_)
  have hterm_le : ∀ k ∈ Finset.Icc 1 (n - 1),
      ((Finset.range p).filter fun (w : ℕ) ↦ ‖(R k).eval (w : ℚ_[p])‖ < M k).card ≤ n - k :=
    fun k hk ↦ padic_poly_mod_p_root_card_le (hR_ne k (Finset.mem_Icc.mp hk).1
      (by have := (Finset.mem_Icc.mp hk).2; omega))
      (hR_deg k (Finset.mem_Icc.mp hk).1 (by have := (Finset.mem_Icc.mp hk).2; omega))
  refine (Finset.sum_le_sum hterm_le).trans ?_
  have hsum_id : ∑ j ∈ Finset.Icc 1 (n - 1), (n - j) = n * (n - 1) / 2 := by
    rw [← Finset.sum_range_id n, show Finset.range n = insert 0 (Finset.Ico 1 n) by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), zero_add]
    refine Finset.sum_bij (fun j _ ↦ n - j)
      (fun j hj ↦ Finset.mem_Ico.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun a ha b hb hab ↦ by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun i hi ↦ ⟨n - i, Finset.mem_Icc.mpr (by have := Finset.mem_Ico.mp hi; omega),
        by have := Finset.mem_Ico.mp hi; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_id]
  exact Nat.div_le_div_right (Nat.mul_le_mul (maxGaussIndex_le_natDegree Q |>.trans hdeg)
    (Nat.sub_le_sub_right (maxGaussIndex_le_natDegree Q |>.trans hdeg) 1))

end ClaimTwo

end Papers.arxiv_2012_08211

end
