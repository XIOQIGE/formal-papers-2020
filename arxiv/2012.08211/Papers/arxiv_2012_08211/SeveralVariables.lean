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

public import Papers.arxiv_2012_08211.MvBasic
public import Papers.arxiv_2012_08211.SublevelMeasure
public import Papers.arxiv_2012_08211.HomogeneousPoly

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Multivariate p-adic Oscillatory Integral Bounds

Formalizes Theorem 1.5 (eq. (8)), its full-integral remark, and the complete proof in Section 10
(Lemmas 10.1 and 10.2, and the diagonal sublevel measure bound) of `arXiv:2012.08211v1`, together
with the `n = 1` specialization for `univarOscInt`, proved under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2012_08211

open MeasureTheory Polynomial Set
open scoped NNReal ENNReal

section LevelSetsAndConstancy
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

private lemma one_lt_p_real' : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma p_pos_real' : (0 : ℝ) < p := zero_lt_one.trans one_lt_p_real'
private lemma finsupp_sum_add' (α β : Fin n →₀ ℕ) :
    (α + β).sum (fun _ e ↦ e) = α.sum (fun _ e ↦ e) + β.sum (fun _ e ↦ e) := by
  simp [Finsupp.sum_fintype, Finset.sum_add_distrib]
private lemma cast_finsupp_sum' (α : Fin n →₀ ℕ) :
    (α.sum fun _ e ↦ (e : ℝ)) = ((α.sum fun _ e ↦ e : ℕ) : ℝ) := by simp [Finsupp.sum]
private lemma finsupp_sum_pos_of_ne_zero {α : Fin n →₀ ℕ} (h : α ≠ 0) :
    1 ≤ α.sum (fun _ e ↦ e) := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by by_contra! hall; exact h (Finsupp.ext hall)
  have := Finset.single_le_sum (f := fun k ↦ α k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega
private lemma norm_natCast_le_one' (m : ℕ) : ‖(m : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (m : ℤ)
private lemma norm_prod_pow_le {h : Fin n → ℚ_[p]} {r : ℝ} (hh : ∀ i, ‖h i‖ ≤ r)
    (γ : Fin n →₀ ℕ) : ‖∏ i : Fin n, h i ^ γ i‖ ≤ r ^ (γ.sum fun _ e ↦ e) := by
  rw [norm_prod, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hh i) _
private lemma norm_natCast_mul_prod_le_one {z : Fin n → ℚ_[p]} (hz : z ∈ padicIntBox p n)
    (m : ℕ) {c : ℚ_[p]} (hc : ‖c‖ ≤ 1) (γ : Fin n →₀ ℕ) :
    ‖(m : ℚ_[p]) * c * ∏ i : Fin n, z i ^ γ i‖ ≤ 1 := by
  rw [norm_mul, norm_mul]
  exact (mul_le_mul ((mul_le_mul (norm_natCast_le_one' m) hc (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)) ((norm_prod_pow_le (mem_padicIntBox_iff.mp hz) γ).trans_eq
    (one_pow _)) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
private lemma exists_zpow_bracket {x : ℝ} (hx : 0 < x) :
    ∃ m : ℤ, (p : ℝ) ^ (m - 1) < x ∧ x ≤ (p : ℝ) ^ m := by
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (one_lt_p_real' (p := p))
  let y : ℝ := Real.log x / Real.log (p : ℝ); let m : ℤ := ⌈y⌉
  have hpow : ∀ k : ℤ, (p : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (p : ℝ)) := fun k ↦ by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos p_pos_real', mul_comm]
  have hlt : ((m - 1 : ℤ) : ℝ) < y := by have := Int.ceil_lt_add_one y; push_cast; linarith
  exact ⟨m, (hpow (m - 1)).symm ▸ Real.exp_log hx ▸ Real.exp_lt_exp.mpr ((lt_div_iff₀ hlp).mp hlt),
    (hpow m).symm ▸ Real.exp_log hx ▸ Real.exp_le_exp.mpr ((div_le_iff₀ hlp).mp (Int.le_ceil y))⟩
private lemma continuous_sum_fn {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Dyadic level set `E_{s,v}` of points in `ℤ_p^n` with `p^{s-1} < J_P(z) ≤ p^s`,
`p^{v-1} < H_P(z) ≤ p^v`, and `H ≤ H_P(z)`. -/
def mvLevelSet (P : MvPolynomial (Fin n) ℚ_[p]) (H : ℝ) (s v : ℤ) : Set (Fin n → ℚ_[p]) :=
  {z ∈ padicIntBox p n | (p : ℝ) ^ (s - 1) < mvJ P z ∧ mvJ P z ≤ (p : ℝ) ^ s ∧
    (p : ℝ) ^ (v - 1) < mvH P z ∧ mvH P z ≤ (p : ℝ) ^ v ∧ H ≤ mvH P z}
/-- Defining formula for `mvLevelSet`. -/
theorem mvLevelSet_def (P : MvPolynomial (Fin n) ℚ_[p]) (H : ℝ) (s v : ℤ) :
    mvLevelSet P H s v =
      {z ∈ padicIntBox p n | (p : ℝ) ^ (s - 1) < mvJ P z ∧ mvJ P z ≤ (p : ℝ) ^ s ∧
        (p : ℝ) ^ (v - 1) < mvH P z ∧ mvH P z ≤ (p : ℝ) ^ v ∧ H ≤ mvH P z} := by rfl
/-- Membership characterization for `mvLevelSet`. -/
@[simp, grind =] theorem mem_mvLevelSet_iff {P : MvPolynomial (Fin n) ℚ_[p]} {H : ℝ} {s v : ℤ}
    {z : Fin n → ℚ_[p]} :
    z ∈ mvLevelSet P H s v ↔ z ∈ padicIntBox p n ∧ (p : ℝ) ^ (s - 1) < mvJ P z ∧
      mvJ P z ≤ (p : ℝ) ^ s ∧ (p : ℝ) ^ (v - 1) < mvH P z ∧ mvH P z ≤ (p : ℝ) ^ v ∧
      H ≤ mvH P z := by rfl

private lemma taylor_hasseDeriv_term_le (P : MvPolynomial (Fin n) ℚ_[p]) {s : ℤ}
    {z h : Fin n → ℚ_[p]} (hJ : mvJ P z ≤ (p : ℝ) ^ s) (hh : ∀ i, ‖h i‖ ≤ (p : ℝ) ^ (-s))
    (β γ : Fin n →₀ ℕ) (hβγ : 2 ≤ (β + γ).sum (fun _ e ↦ e)) :
    ‖((β.prod fun i k ↦ (k + γ i).choose k : ℕ) : ℚ_[p]) *
        (MvPolynomial.hasseDeriv (β + γ) P).eval z * ∏ i : Fin n, h i ^ γ i‖ ≤
      (mvJ P z) ^ (β.sum fun _ e ↦ e) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ (-s) := zpow_pos p_pos_real' (-s)
  have hJb : 0 ≤ (mvJ P z) ^ (β.sum fun _ e ↦ e) := pow_nonneg (mvJ_nonneg P z) _
  have hJg : 0 ≤ (mvJ P z) ^ (γ.sum fun _ e ↦ e) := pow_nonneg (mvJ_nonneg P z) _
  have h1 : ‖(MvPolynomial.hasseDeriv (β + γ) P).eval z‖ ≤
      (mvJ P z) ^ (β.sum fun _ e ↦ e) * (mvJ P z) ^ (γ.sum fun _ e ↦ e) := by
    rw [← pow_add, ← finsupp_sum_add']; exact hasseDeriv_norm_le_mvJ_pow P z hβγ
  have h3 : (mvJ P z) ^ (γ.sum fun _ e ↦ e) * ((p : ℝ) ^ (-s)) ^ (γ.sum fun _ e ↦ e) ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (mvJ_nonneg P z) hp_pos.le) <|
      (mul_le_mul_of_nonneg_right hJ hp_pos.le).trans_eq
        (by rw [← zpow_add₀ p_pos_real'.ne', add_neg_cancel, zpow_zero])
  rw [norm_mul, norm_mul]
  calc _ ≤ 1 * ((mvJ P z) ^ (β.sum fun _ e ↦ e) * (mvJ P z) ^ (γ.sum fun _ e ↦ e)) *
          ((p : ℝ) ^ (-s)) ^ (γ.sum fun _ e ↦ e) :=
        mul_le_mul (mul_le_mul (norm_natCast_le_one' _) h1 (norm_nonneg _) zero_le_one)
          (norm_prod_pow_le hh γ) (norm_nonneg _) (mul_nonneg zero_le_one (mul_nonneg hJb hJg))
    _ = (mvJ P z) ^ (β.sum fun _ e ↦ e) *
          ((mvJ P z) ^ (γ.sum fun _ e ↦ e) * ((p : ℝ) ^ (-s)) ^ (γ.sum fun _ e ↦ e)) := by ring
    _ ≤ (mvJ P z) ^ (β.sum fun _ e ↦ e) := by simpa using mul_le_mul_of_nonneg_left h3 hJb

private lemma norm_hasseDeriv_eval_on_ball (P : MvPolynomial (Fin n) ℚ_[p]) {s : ℤ}
    {z t : Fin n → ℚ_[p]} (hJ : mvJ P z ≤ (p : ℝ) ^ s)
    (ht : t ∈ padicBoxBall p z ((p : ℝ) ^ (-s)))
    {β : Fin n →₀ ℕ} (hβ : 2 ≤ β.sum (fun _ e ↦ e)) :
    ‖(MvPolynomial.hasseDeriv β P).eval t‖ ≤ (mvJ P z) ^ (β.sum fun _ e ↦ e) := by
  rw [show t = z + (t - z) by abel, mvPolynomial_taylor_hasseDeriv_eval]
  exact norm_sum_padic_le _ _ (pow_nonneg (mvJ_nonneg P z) _) fun γ _ ↦
    taylor_hasseDeriv_term_le P hJ (mem_padicBoxBall_iff.mp ht) β γ
      (by rw [finsupp_sum_add']; omega)

private lemma mvJ_le_on_ball (P : MvPolynomial (Fin n) ℚ_[p]) {s : ℤ} {z t : Fin n → ℚ_[p]}
    (hJ : mvJ P z ≤ (p : ℝ) ^ s) (ht : t ∈ padicBoxBall p z ((p : ℝ) ^ (-s))) :
    mvJ P t ≤ mvJ P z := by
  rw [mvJ_le_iff (mvJ_nonneg P z)]; intro β hβ; rw [cast_finsupp_sum']
  have hβ2 : 2 ≤ β.sum (fun _ e ↦ e) := (mem_mvIndexSetGeTwo_iff.mp hβ).1
  have hr := Real.rpow_le_rpow (norm_nonneg _) (norm_hasseDeriv_eval_on_ball P hJ ht hβ2)
    (inv_nonneg.mpr (Nat.cast_nonneg (β.sum fun _ e ↦ e)))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (mvJ_nonneg P z),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at hr

private lemma mvGradNorm_le_of_ball (P : MvPolynomial (Fin n) ℚ_[p]) {s : ℤ} {z t : Fin n → ℚ_[p]}
    {M : ℝ} (hJ : mvJ P z ≤ (p : ℝ) ^ s) (hJM : mvJ P z ≤ M) (hgradM : mvGradNorm P z ≤ M)
    (ht : t ∈ padicBoxBall p z ((p : ℝ) ^ (-s))) : mvGradNorm P t ≤ M := by
  have hM : 0 ≤ M := (mvJ_nonneg P z).trans hJM
  rw [mvGradNorm_le_iff hM]; intro i
  let e_i : Fin n →₀ ℕ := Finsupp.single i 1
  have he_sum : e_i.sum (fun _ e ↦ e) = 1 := Finsupp.sum_single_index rfl
  rw [← hasseDeriv_single_one, show t = z + (t - z) by abel, mvPolynomial_taylor_hasseDeriv_eval]
  refine norm_sum_padic_le _ _ hM fun γ _ ↦ ?_
  by_cases hγ : γ = 0
  · subst hγ
    have hterm : ((e_i.prod fun j k ↦ (k + (0 : Fin n →₀ ℕ) j).choose k : ℕ) : ℚ_[p]) *
        (MvPolynomial.hasseDeriv (e_i + 0) P).eval z *
        ∏ j : Fin n, (t - z) j ^ (0 : Fin n →₀ ℕ) j =
        (MvPolynomial.pderiv i P).eval z := by simp [e_i, hasseDeriv_single_one]
    rw [hterm]; exact (pderiv_norm_le_mvGradNorm P z i).trans hgradM
  · have hγ1 := finsupp_sum_pos_of_ne_zero hγ
    have hterm := taylor_hasseDeriv_term_le P hJ (mem_padicBoxBall_iff.mp ht) e_i γ
      (by rw [finsupp_sum_add', he_sum]; omega)
    rw [he_sum, pow_one] at hterm; exact hterm.trans hJM

/-- Gradient stability on a `p^{-s}`-ball (Section 10): if `J_P(z) ≤ p^s` and
`|∇P(z)| ≤ p^s`, then `|∇P(t)| ≤ p^s` whenever `|t - z| ≤ p^{-s}`. -/
theorem mvGradNorm_le_on_ball (P : MvPolynomial (Fin n) ℚ_[p]) {s : ℤ} {z t : Fin n → ℚ_[p]}
    (hJ : mvJ P z ≤ (p : ℝ) ^ s) (hgrad : mvGradNorm P z ≤ (p : ℝ) ^ s)
    (ht : t ∈ padicBoxBall p z ((p : ℝ) ^ (-s))) : mvGradNorm P t ≤ (p : ℝ) ^ s :=
  mvGradNorm_le_of_ball P hJ hJ hgrad ht

/-- Lemma 10.1: on a `p^{-s}`-ball around a point `z ∈ ℤ_p^n` with
`p^{s-1} < J_P(z) ≤ p^s`, both `J_P` and `H_P` are constant. -/
theorem mvJ_mvH_const_on_ball (P : MvPolynomial (Fin n) ℚ_[p]) {s : ℤ} {z t : Fin n → ℚ_[p]}
    (_hz : z ∈ padicIntBox p n) (hs1 : (p : ℝ) ^ (s - 1) < mvJ P z) (hs2 : mvJ P z ≤ (p : ℝ) ^ s)
    (ht : t ∈ padicBoxBall p z ((p : ℝ) ^ (-s))) : mvJ P t = mvJ P z ∧ mvH P t = mvH P z := by
  have hJ_pos : 0 < mvJ P z := (zpow_pos p_pos_real' (s - 1)).trans hs1
  have hJ_le : mvJ P t ≤ mvJ P z := mvJ_le_on_ball P hs2 ht
  have hz_ball : z ∈ padicBoxBall p t ((p : ℝ) ^ (-s)) := mem_padicBoxBall_iff.mpr fun i ↦ by
    rw [show z i - t i = -(t i - z i) by ring, norm_neg]; exact mem_padicBoxBall_iff.mp ht i
  have hJ_eq : mvJ P t = mvJ P z := by
    refine le_antisymm hJ_le ?_; by_contra! hlt
    obtain ⟨α, hα, hα_eq⟩ := exists_alpha_mvJ_eq hJ_pos
    have hα2 : 2 ≤ α.sum (fun _ e ↦ e) := (mem_mvIndexSetGeTwo_iff.mp hα).1
    have hα_pow : ‖(MvPolynomial.hasseDeriv α P).eval z‖ = (mvJ P z) ^ (α.sum fun _ e ↦ e) := by
      rw [← hα_eq, cast_finsupp_sum', ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    have hzt := norm_hasseDeriv_eval_on_ball P (hJ_le.trans hs2) hz_ball hα2
    have hstrict := pow_lt_pow_left₀ hlt (mvJ_nonneg P t) (by omega : α.sum (fun _ e ↦ e) ≠ 0)
    linarith
  have hH_le : ∀ {a b : Fin n → ℚ_[p]}, mvJ P a ≤ (p : ℝ) ^ s →
      b ∈ padicBoxBall p a ((p : ℝ) ^ (-s)) → mvH P b ≤ mvH P a := fun hJa hba ↦
    (mvH_eq_max_grad_mvJ P _).symm ▸ max_le
      (mvGradNorm_le_of_ball P hJa (mvJ_le_mvH P _) (mvGradNorm_le_mvH P _) hba)
      ((mvJ_le_on_ball P hJa hba).trans (mvJ_le_mvH P _))
  exact ⟨hJ_eq, le_antisymm (hH_le hs2 ht) (hH_le (hJ_eq.symm ▸ hs2) hz_ball)⟩
end LevelSetsAndConstancy

section BallVanishing
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

private lemma single_one_inj : Function.Injective (fun i : Fin n ↦ Finsupp.single i (1 : ℕ)) :=
  fun i j hij ↦ by
    by_contra hne
    have hval := congrArg (fun f : Fin n →₀ ℕ ↦ f i) hij
    simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hval

private lemma sum_mvIndexSet_eq_one (P : MvPolynomial (Fin n) ℚ_[p]) (t h : Fin n → ℚ_[p]) :
    ∑ α ∈ (mvIndexSet n P.totalDegree).filter (fun α ↦ α.sum (fun _ e ↦ e) = 1),
      (MvPolynomial.hasseDeriv α P).eval t * ∏ i : Fin n, h i ^ α i =
      ∑ i : Fin n, (MvPolynomial.pderiv i P).eval t * h i := by
  let S := mvIndexSet n P.totalDegree
  let g : Fin n → (Fin n →₀ ℕ) := fun i ↦ Finsupp.single i 1
  have hsub : S.filter (fun α ↦ α.sum (fun _ e ↦ e) = 1) ⊆ Finset.univ.image g := fun α hα ↦ by
    obtain ⟨i, rfl⟩ := finsupp_eq_single_one_of_sum_eq_one (Finset.mem_filter.mp hα).2
    exact Finset.mem_image_of_mem g (Finset.mem_univ i)
  rw [Finset.sum_subset hsub, Finset.sum_image (fun _ _ _ _ hij ↦ single_one_inj hij)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show MvPolynomial.hasseDeriv (g i) P = MvPolynomial.pderiv i P from
      hasseDeriv_single_one i P,
      Finset.prod_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)]
    simp only [Finsupp.single_eq_same, pow_one]
  · intro α hα hnot; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hα
    have hdeg : P.totalDegree < (g i).sum (fun _ e ↦ e) := by
      by_contra! hle
      exact hnot (Finset.mem_filter.mpr ⟨mem_mvIndexSet_iff.mpr hle, Finsupp.sum_single_index rfl⟩)
    rw [hasseDeriv_eq_zero_of_totalDegree_lt hdeg, map_zero, zero_mul]

/-- Lemma 10.2: if `s < v`, `J_P(t) ≤ p^s`, and `|∇P(t)| = p^v`, then the oscillatory
integral over `B_{p^{-s}}(t)` vanishes. -/
theorem mvBall_oscInt_eq_zero_of_lt [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (P : MvPolynomial (Fin n) ℚ_[p]) {s v : ℕ} (hsv : s < v) {t : Fin n → ℚ_[p]}
    (_ht : t ∈ padicIntBox p n) (hJ : mvJ P t ≤ (p : ℝ) ^ (s : ℤ))
    (hgrad : mvGradNorm P t = (p : ℝ) ^ (v : ℤ)) :
    ∫ z in padicBoxBall p t ((p : ℝ) ^ (-(s : ℤ))),
      padicAddChar p (P.eval z) ∂(padicProdMeasure p n) = 0 := by
  rw [setIntegral_padicBoxBall_zpow]
  suffices h0 : ∫ w in padicIntBox p n,
      padicAddChar p (P.eval (t + (p : ℚ_[p]) ^ s • w)) ∂(padicProdMeasure p n) = 0 by
    rw [h0, smul_zero]
  let a : Fin n → ℚ_[p] := fun i ↦ (p : ℚ_[p]) ^ s * (MvPolynomial.pderiv i P).eval t
  have hcongr : EqOn (fun w ↦ padicAddChar p (P.eval (t + (p : ℚ_[p]) ^ s • w)))
      (fun w ↦ padicAddChar p (P.eval t) * padicAddChar p (∑ i : Fin n, a i * w i))
      (padicIntBox p n) := fun w hw ↦ by
    dsimp only
    let h : Fin n → ℚ_[p] := (p : ℚ_[p]) ^ s • w
    have hps_pos : (0 : ℝ) < (p : ℝ) ^ (-(s : ℤ)) := zpow_pos p_pos_real' _
    have hh : ∀ i, ‖h i‖ ≤ (p : ℝ) ^ (-(s : ℤ)) := fun i ↦ by
      rw [show h i = (p : ℚ_[p]) ^ s * w i from rfl, norm_mul, norm_pow, Padic.norm_p, inv_pow,
        ← zpow_natCast, ← zpow_neg]
      exact mul_le_of_le_one_right hps_pos.le (mem_padicIntBox_iff.mp hw i)
    have hE : ‖P.eval (t + h) - (P.eval t + ∑ i : Fin n, a i * w i)‖ ≤ 1 := by
      let S := mvIndexSet n P.totalDegree
      have hlt2 : S.filter (fun α ↦ ¬ 2 ≤ α.sum (fun _ e ↦ e)) =
          insert (0 : Fin n →₀ ℕ) (S.filter (fun α ↦ α.sum (fun _ e ↦ e) = 1)) := by
        ext α; simp only [Finset.mem_filter, Finset.mem_insert]; refine ⟨fun ⟨hα, hlt⟩ ↦ ?_, ?_⟩
        · by_cases h0 : α = 0
          · exact Or.inl h0
          · have := finsupp_sum_pos_of_ne_zero h0; exact Or.inr ⟨hα, by omega⟩
        · rintro (rfl | ⟨hα, h1⟩)
          · exact ⟨mem_mvIndexSet_iff.mpr (by simp), by simp⟩
          · exact ⟨hα, by omega⟩
      have ht0 : (MvPolynomial.hasseDeriv (0 : Fin n →₀ ℕ) P).eval t *
          ∏ i : Fin n, h i ^ (0 : Fin n →₀ ℕ) i = P.eval t := by simp [MvPolynomial.hasseDeriv_zero]
      have hsplit : P.eval (t + h) - (P.eval t + ∑ i : Fin n, a i * w i) =
          ∑ α ∈ S.filter (fun α ↦ 2 ≤ α.sum (fun _ e ↦ e)),
            (MvPolynomial.hasseDeriv α P).eval t * ∏ i : Fin n, h i ^ α i := by
        rw [mvPolynomial_taylor_eval, ← Finset.sum_filter_add_sum_filter_not S
          (fun α ↦ 2 ≤ α.sum (fun _ e ↦ e)), hlt2, Finset.sum_insert (by simp),
          sum_mvIndexSet_eq_one, ht0,
          show ∑ i : Fin n, (MvPolynomial.pderiv i P).eval t * h i = ∑ i : Fin n, a i * w i from
            Finset.sum_congr rfl fun i _ ↦ by dsimp only [a, h, Pi.smul_apply, smul_eq_mul]; ring]
        ring
      rw [hsplit]; refine norm_sum_padic_le _ _ zero_le_one fun α hα ↦ ?_; rw [norm_mul]
      calc ‖(MvPolynomial.hasseDeriv α P).eval t‖ * ‖∏ i : Fin n, h i ^ α i‖
          ≤ (mvJ P t) ^ (α.sum fun _ e ↦ e) * ((p : ℝ) ^ (-(s : ℤ))) ^ (α.sum fun _ e ↦ e) :=
            mul_le_mul (hasseDeriv_norm_le_mvJ_pow P t (Finset.mem_filter.mp hα).2)
              (norm_prod_pow_le hh α) (norm_nonneg _) (pow_nonneg (mvJ_nonneg P t) _)
        _ = (mvJ P t * (p : ℝ) ^ (-(s : ℤ))) ^ (α.sum fun _ e ↦ e) := by rw [← mul_pow]
        _ ≤ 1 := pow_le_one₀ (mul_nonneg (mvJ_nonneg P t) hps_pos.le) <|
            (mul_le_mul_of_nonneg_right hJ hps_pos.le).trans_eq
              (by rw [← zpow_add₀ p_pos_real'.ne', add_neg_cancel, zpow_zero])
    rw [padicAddChar_eq_of_norm_sub_le_one hE, AddChar.map_add_eq_mul]
  rw [setIntegral_congr_fun (measurableSet_padicIntBox n) hcongr, integral_const_mul,
    integral_padicAddChar_dotProduct_padicIntBox]
  have hnot : ¬ ∀ i : Fin n, ‖a i‖ ≤ 1 := fun hall ↦ by
    obtain ⟨i, hi⟩ := exists_fin_mvGradNorm_eq (hgrad.symm ▸ zpow_pos p_pos_real' (v : ℤ))
    have hai : ‖a i‖ = (p : ℝ) ^ ((v : ℤ) - (s : ℤ)) := by
      rw [show a i = (p : ℚ_[p]) ^ s * (MvPolynomial.pderiv i P).eval t from rfl, norm_mul,
        norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg, hi, hgrad,
        ← zpow_add₀ p_pos_real'.ne', neg_add_eq_sub]
    linarith [hall i, one_lt_zpow₀ (one_lt_p_real' (p := p)) (by omega : (0 : ℤ) < (v : ℤ) - s)]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
end BallVanishing

section DiagonalSublevelMeasure
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

private lemma hasseDeriv_derivative_eq_smul {R : Type*} [CommSemiring R] (Q : R[X]) {k : ℕ}
    (hk : 1 ≤ k) : (Q.derivative).hasseDeriv (k - 1) = k • Q.hasseDeriv k := by
  have hc := LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := R) (k - 1) 1) Q
  simp only [LinearMap.comp_apply, Polynomial.hasseDeriv_one', LinearMap.smul_apply,
    Nat.sub_add_cancel hk] at hc
  have hch : k.choose (k - 1) = k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); simp
  rwa [hch] at hc

private lemma inv_norm_natCast_le {k : ℕ} (hk : 1 ≤ k) : ‖(k : ℚ_[p])‖⁻¹ ≤ (k : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  rw [Padic.norm_natCast_eq_zpow hk0, zpow_neg, zpow_natCast, inv_inv]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hk0)
    ⟨Nat.divMaxPow k p, by rw [mul_comm, Nat.divMaxPow_mul_pow_padicValNat]⟩

private lemma norm_hasseDeriv_one_lineRestrict_le (P : MvPolynomial (Fin n) ℚ_[p])
    (z : Fin n → ℚ_[p]) (u : Fin n → ℤ) :
    ‖((lineRestrict P z (fun i ↦ (u i : ℚ_[p]))).hasseDeriv 1).eval 0‖ ≤ mvGradNorm P z := by
  rw [hasseDeriv_lineRestrict_eval_zero]
  refine norm_sum_padic_le _ _ (mvGradNorm_nonneg P z) fun α hα ↦ ?_
  obtain ⟨i, rfl⟩ := finsupp_eq_single_one_of_sum_eq_one (mem_degFinset.mp hα)
  rw [hasseDeriv_single_one, Finset.prod_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp),
    Finsupp.single_eq_same, pow_one, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one (u i))).trans
    (pderiv_norm_le_mvGradNorm P z i)

private lemma zpow_step_of_padic_norm_gt {x : ℚ_[p]} {m : ℤ} (h : (p : ℝ) ^ m < ‖x‖) :
    (p : ℝ) ^ (m + 1) ≤ ‖x‖ := by
  have hx0 : x ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at h; linarith [zpow_pos (p_pos_real' (p := p)) m]
  rw [Padic.norm_eq_zpow_neg_valuation hx0] at h ⊢
  have hlt := (zpow_lt_zpow_iff_right₀ (one_lt_p_real' (p := p))).mp h
  exact (zpow_le_zpow_iff_right₀ (one_lt_p_real' (p := p))).mpr (by omega)

/-- Diagonal sublevel measure bound (Section 10): for every `d, n`, there exists
`C > 0` independent of `p` and `P` (with `P.totalDegree ≤ d`) such that for all `s ≥ 1`,
`μ({z ∈ ℤ_p^n | p^{s-1} < J_P(z) ≤ p^s ∧ |∇P(z)| ≤ p^s}) ≤ C p^{-s + 1}`. -/
theorem exists_mvDiagSet_measure_bound (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
      (P : MvPolynomial (Fin n) ℚ_[p]), P.totalDegree ≤ d → ∀ s : ℕ, 1 ≤ s →
        (padicProdMeasure p n).real {z ∈ padicIntBox p n |
          (p : ℝ) ^ ((s : ℤ) - 1) < mvJ P z ∧ mvJ P z ≤ (p : ℝ) ^ (s : ℤ) ∧
          mvGradNorm P z ≤ (p : ℝ) ^ (s : ℤ)} ≤ C * (p : ℝ) ^ (-(s : ℤ) + 1) := by
  by_cases hnd : n = 0 ∨ d < 2
  · refine ⟨1, zero_lt_one, fun p _ _ _ P hdeg s _ ↦ ?_⟩
    have hempty : {z ∈ padicIntBox p n | (p : ℝ) ^ ((s : ℤ) - 1) < mvJ P z ∧
        mvJ P z ≤ (p : ℝ) ^ (s : ℤ) ∧ mvGradNorm P z ≤ (p : ℝ) ^ (s : ℤ)} = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro z ⟨_, hgt, _, _⟩
      have hJ0 : mvJ P z = 0 := le_antisymm ((mvJ_le_iff le_rfl).mpr fun α hα ↦ by
        obtain ⟨h2, hle⟩ := mem_mvIndexSetGeTwo_iff.mp hα
        rcases hnd with rfl | hd2
        · exfalso; rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h2; simp at h2
        · omega) (mvJ_nonneg P z)
      rw [hJ0] at hgt; linarith [zpow_pos (p_pos_real' (p := p)) ((s : ℤ) - 1)]
    rw [hempty, measureReal_empty, one_mul]; exact (zpow_pos (p_pos_real' (p := p)) _).le
  · push Not at hnd
    have hn : 0 < n := Nat.pos_of_ne_zero hnd.1; have hd2 : 2 ≤ d := hnd.2
    obtain ⟨U, hU_ne, _, A, hU1, hA1, hdecomp⟩ := exists_universal_dir_hasseDeriv_decomp hn d
    let N : ℕ := ∑ k ∈ Finset.Icc 2 d, (U k).card
    let C : ℝ := ((N + 1 : ℕ) : ℝ) * sublevelConst d * ((d : ℝ) * A)
    have hA_pos : 0 < A := zero_lt_one.trans_le hA1
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    refine ⟨C, mul_pos (mul_pos hN1_pos (sublevelConst_pos d)) (mul_pos hd_pos hA_pos),
      fun p _ _ _ P hdeg s _ ↦ ?_⟩
    have hK0_pos : 0 < sublevelConst d * ((d : ℝ) * A) * (p : ℝ) ^ (-(s : ℤ) + 1) :=
      mul_pos (mul_pos (sublevelConst_pos d) (mul_pos hd_pos hA_pos))
        (zpow_pos (p_pos_real' (p := p)) _)
    set 𝒮 : Set (Fin n → ℚ_[p]) := {z ∈ padicIntBox p n |
      (p : ℝ) ^ ((s : ℤ) - 1) < mvJ P z ∧ mvJ P z ≤ (p : ℝ) ^ (s : ℤ) ∧
      mvGradNorm P z ≤ (p : ℝ) ^ (s : ℤ)}
    let 𝒮_ku (k : ℕ) (u : Fin n → ℤ) : Set (Fin n → ℚ_[p]) :=
      {z ∈ padicIntBox p n |
        (p : ℝ) ^ ((k : ℤ) * s - (k - 1 : ℤ)) ≤
          A * ‖((lineRestrict P z (fun i ↦ (u i : ℚ_[p]))).hasseDeriv k).eval 0‖ ∧
        ‖((lineRestrict P z (fun i ↦ (u i : ℚ_[p]))).hasseDeriv 1).eval 0‖ ≤ (p : ℝ) ^ (s : ℤ)}
    have hcover : 𝒮 ⊆ ⋃ k ∈ Finset.Icc 2 d, ⋃ u ∈ U k, 𝒮_ku k u := by
      intro z ⟨hz_box, hJ_gt, _, hgrad_le⟩
      obtain ⟨α, hα, hα_eq⟩ :=
        exists_alpha_mvJ_eq ((zpow_pos (p_pos_real' (p := p)) _).trans hJ_gt)
      obtain ⟨hα2, hα_deg⟩ := mem_mvIndexSetGeTwo_iff.mp hα
      set k := α.sum (fun _ e ↦ e) with hk_def
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hα_gt : (p : ℝ) ^ ((k : ℤ) * ((s : ℤ) - 1)) <
          ‖(MvPolynomial.hasseDeriv α P).eval z‖ := by
        have hr := Real.rpow_lt_rpow (zpow_pos (p_pos_real' (p := p)) _).le
          (hα_eq.symm ▸ hJ_gt) (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < k)
        rwa [← Real.rpow_intCast, ← Real.rpow_mul (p_pos_real' (p := p)).le,
          ← Int.cast_natCast k, ← Int.cast_mul, mul_comm ((s : ℤ) - 1), Real.rpow_intCast,
          cast_finsupp_sum', ← hk_def, ← Real.rpow_mul (norm_nonneg _), Int.cast_natCast,
          inv_mul_cancel₀ hk_ne, Real.rpow_one] at hr
      have hα_ge : (p : ℝ) ^ ((k : ℤ) * s - (k - 1 : ℤ)) ≤
          ‖(MvPolynomial.hasseDeriv α P).eval z‖ := by
        simpa [show (k : ℤ) * ((s : ℤ) - 1) + 1 = (k : ℤ) * s - (k - 1 : ℤ) by ring] using
          zpow_step_of_padic_norm_gt hα_gt
      have hdec := (hdecomp p P z α (hα_deg.trans hdeg)).2.2
      obtain ⟨u, hu, hu_sup⟩ := Finset.exists_mem_eq_sup' (hU_ne k)
        (fun u ↦ ‖((lineRestrict P z (fun i ↦ (u i : ℚ_[p]))).hasseDeriv k).eval 0‖)
      rw [hu_sup] at hdec
      exact mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hα2, hα_deg.trans hdeg⟩,
        mem_iUnion₂.mpr ⟨u, hu, hz_box, hα_ge.trans hdec,
          (norm_hasseDeriv_one_lineRestrict_le P z u).trans hgrad_le⟩⟩
    have hku_bound : ∀ k ∈ Finset.Icc 2 d, ∀ u ∈ U k, (padicProdMeasure p n).real (𝒮_ku k u) ≤
        sublevelConst d * ((d : ℝ) * A) * (p : ℝ) ^ (-(s : ℤ) + 1) := by
      intro k hk u hu
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
      have hk1 : 1 ≤ k - 1 := by omega
      have hu0 : u ⟨0, hn⟩ = 1 := hU1 k u hu
      let Minv : Matrix (Fin n) (Fin n) ℤ := unitVecMatInv hn u
      let MinvQ : Matrix (Fin n) (Fin n) ℚ_[p] := Minv.map (Int.castRingHom ℚ_[p])
      have hdet : Minv.det = 1 := det_unitVecMatInv hn hu0
      let Q : MvPolynomial (Fin n) ℚ_[p] := mvCompMat MinvQ P
      let T : Set (Fin n → ℚ_[p]) := MinvQ.mulVec ⁻¹' 𝒮_ku k u
      have hT_sub : T ⊆ padicIntBox p n := fun y hy ↦ by
        have hbox : MinvQ.mulVec y ∈ padicIntBox p n := hy.1
        rw [← image_intMatrix_padicIntBox (p := p) Minv hdet] at hbox
        obtain ⟨y', hy', hy'eq⟩ := hbox
        have hMinv : ((unitVecMat hn u).map (Int.castRingHom ℚ_[p])) * MinvQ = 1 := by
          rw [← Matrix.map_mul, unitVecMat_mul_inv hn hu0,
            Matrix.map_one _ (map_zero _) (map_one _)]
        have h1 := congrArg (((unitVecMat hn u).map (Int.castRingHom ℚ_[p])).mulVec) hy'eq
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show ((unitVecMat hn u).map
          (Int.castRingHom ℚ_[p])) * (Minv.map (Int.castRingHom ℚ_[p])) = 1 from hMinv,
          Matrix.one_mulVec, Matrix.one_mulVec] at h1
        exact h1 ▸ hy'
      have hT_meas : MeasurableSet T := by
        have hcont_line : ∀ m : ℕ, Continuous (fun z : Fin n → ℚ_[p] ↦
            ‖((lineRestrict P z (fun i ↦ (u i : ℚ_[p]))).hasseDeriv m).eval 0‖) := fun m ↦ by
          have hfun : (fun z : Fin n → ℚ_[p] ↦
              ‖((lineRestrict P z (fun i ↦ (u i : ℚ_[p]))).hasseDeriv m).eval 0‖) =
              fun z ↦ ‖∑ α ∈ degFinset n m, (MvPolynomial.hasseDeriv α P).eval z *
                ∏ i : Fin n, (u i : ℚ_[p]) ^ α i‖ :=
            funext fun z ↦ congrArg norm (hasseDeriv_lineRestrict_eval_zero P z _ m)
          rw [hfun]
          exact continuous_norm.comp (continuous_sum_fn (degFinset n m) _ fun α _ ↦
            (MvPolynomial.continuous_eval (p := MvPolynomial.hasseDeriv α P)).mul
              continuous_const)
        have hS_meas : MeasurableSet (𝒮_ku k u) := (measurableSet_padicIntBox n).inter <|
          (isClosed_Ici.preimage (continuous_const.mul (hcont_line k))).measurableSet.inter
            (isClosed_Iic.preimage (hcont_line 1)).measurableSet
        have hcont_mv : Continuous MinvQ.mulVec := continuous_pi fun i ↦ by
          have hmv : (fun z : Fin n → ℚ_[p] ↦ MinvQ.mulVec z i) =
              fun z : Fin n → ℚ_[p] ↦ ∑ j : Fin n, MinvQ i j * z j := funext fun _ ↦ rfl
          rw [hmv]
          exact continuous_sum_fn Finset.univ (fun (j : Fin n) (z : Fin n → ℚ_[p]) ↦
            MinvQ i j * z j) fun j _ ↦ (continuous_const (y := MinvQ i j)).mul (continuous_apply j)
        exact hS_meas.preimage hcont_mv.measurable
      rw [(padicProdMeasure_real_preimage_intMatrix_det_one Minv hdet (𝒮_ku k u)).symm]
      refine padicProdMeasure_real_le_of_slice_le hn hT_meas hT_sub hK0_pos.le fun y _ ↦ ?_
      let Qy : ℚ_[p][X] := slice0 hn Q y; let Qt : ℚ_[p][X] := Qy.derivative
      let B : ℝ := (p : ℝ) ^ (s : ℤ)
      let Ath : ℝ := ‖(k : ℚ_[p])‖ * A⁻¹ * (p : ℝ) ^ ((k : ℤ) * s - (k - 1 : ℤ))
      have hk_norm_pos : 0 < ‖(k : ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
      have hAth_pos : 0 < Ath :=
        mul_pos (mul_pos hk_norm_pos (inv_pos.mpr hA_pos)) (zpow_pos (p_pos_real' (p := p)) _)
      have hslice_sub : {t : ℚ_[p] | Function.update y ⟨0, hn⟩ t ∈ T} ⊆
          {t : ℚ_[p] | ‖t‖ ≤ 1 ∧ ‖Qt.eval t‖ ≤ B ∧ Ath ≤ ‖(Qt.hasseDeriv (k - 1)).eval t‖} := by
        intro t ht
        have ht_box : ‖t‖ ≤ 1 := by simpa using mem_padicIntBox_iff.mp (hT_sub ht) ⟨0, hn⟩
        have hslice_eq : slice0 hn Q (Function.update y ⟨0, hn⟩ t) = Qy := by
          simp only [Qy, slice0_def]; congr 1; ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
        have hder : ∀ m : ℕ, (Qy.hasseDeriv m).eval t =
            ((lineRestrict P (MinvQ.mulVec (Function.update y ⟨0, hn⟩ t))
              (fun i ↦ (u i : ℚ_[p]))).hasseDeriv m).eval 0 := fun m ↦ by
          have h1 := slice0_mvCompMat_unitVecMatInv hn u P (Function.update y ⟨0, hn⟩ t) m
          have h2 : slice0 hn (mvCompMat ((unitVecMatInv hn u).map (Int.castRingHom ℚ_[p])) P)
              (Function.update y ⟨0, hn⟩ t) = Qy := hslice_eq
          rw [h2, Function.update_self] at h1; exact h1
        have hQt_eval : ‖Qt.eval t‖ ≤ B := by
          have := hder 1; rw [Polynomial.hasseDeriv_one'] at this; rw [this]; exact ht.2.2
        have hQt_hd : Ath ≤ ‖(Qt.hasseDeriv (k - 1)).eval t‖ := by
          rw [show Qt.hasseDeriv (k - 1) = k • Qy.hasseDeriv k from
              hasseDeriv_derivative_eq_smul Qy (by omega),
            Polynomial.eval_smul, nsmul_eq_mul, norm_mul, hder k]
          simpa [Ath, mul_assoc] using mul_le_mul_of_nonneg_left
            ((inv_mul_le_iff₀ hA_pos).mpr ht.2.1) hk_norm_pos.le
        exact ⟨ht_box, hQt_eval, hQt_hd⟩
      have hdeg_Qt : Qt.natDegree ≤ d :=
        (Polynomial.natDegree_derivative_le Qy).trans <|
          (Nat.sub_le Qy.natDegree 1).trans <|
            (natDegree_slice0_mvCompMat_unitVecMatInv_le hn u P y).trans hdeg
      have hfin_int : TauCeti.localAddHaar ℚ_[p] (padicIntSet p) ≠ ⊤ := by
        simp [localAddHaar_padicIntSet]
      refine (measureReal_mono hslice_sub (ne_top_of_le_ne_top hfin_int
        (measure_mono fun _ ht ↦ mem_padicIntSet_iff.mpr ht.1))).trans
        ((measure_sublevel_real_thresholds hk1 Qt hdeg_Qt hAth_pos
          (zpow_pos (p_pos_real' (p := p)) _)).trans ?_)
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (sublevelConst_pos d).le
      have hratio : B / Ath = (‖(k : ℚ_[p])‖⁻¹ * A) * ((p : ℝ) ^ (-(s : ℤ) + 1)) ^ (k - 1) := by
        have hp0 : (p : ℝ) ≠ 0 := (p_pos_real' (p := p)).ne'
        rw [show ((p : ℝ) ^ (-(s : ℤ) + 1)) ^ (k - 1) =
            (p : ℝ) ^ (((k - 1 : ℕ) : ℤ) * (-(s : ℤ) + 1)) by
          rw [← zpow_natCast, ← zpow_mul, mul_comm]]
        have hexp : (s : ℤ) - ((k : ℤ) * s - (k - 1 : ℤ)) =
            ((k - 1 : ℕ) : ℤ) * (-(s : ℤ) + 1) := by
          have hkcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          rw [hkcast]; ring
        let m : ℤ := (k : ℤ) * s - (k - 1 : ℤ)
        dsimp only [B, Ath]
        rw [show (p : ℝ) ^ ((k : ℤ) * s - (k - 1 : ℤ)) = (p : ℝ) ^ m from rfl,
          div_eq_mul_inv, mul_inv, mul_inv, inv_inv, ← zpow_neg,
          show (p : ℝ) ^ (s : ℤ) * (‖(k : ℚ_[p])‖⁻¹ * A * (p : ℝ) ^ (-m)) =
            (‖(k : ℚ_[p])‖⁻¹ * A) * ((p : ℝ) ^ (s : ℤ) * (p : ℝ) ^ (-m)) by ring,
          ← zpow_add₀ hp0, ← sub_eq_add_neg, show (s : ℤ) - m =
            ((k - 1 : ℕ) : ℤ) * (-(s : ℤ) + 1) from hexp]
      rw [hratio, Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hk_norm_pos.le) hA_pos.le)
        (pow_nonneg (zpow_pos (p_pos_real' (p := p)) _).le _), ← Real.rpow_natCast,
        ← Real.rpow_mul (zpow_pos (p_pos_real' (p := p)) _).le,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      refine mul_le_mul_of_nonneg_right ?_ (zpow_pos (p_pos_real' (p := p)) _).le
      have hbase_ge : 1 ≤ ‖(k : ℚ_[p])‖⁻¹ * A := one_le_mul_of_one_le_of_one_le
        ((one_le_inv₀ hk_norm_pos).mpr (norm_natCast_le_one' k)) hA1
      have hbase_le : ‖(k : ℚ_[p])‖⁻¹ * A ≤ (d : ℝ) * A :=
        mul_le_mul_of_nonneg_right ((inv_norm_natCast_le (by omega)).trans
          (by exact_mod_cast hkd)) hA_pos.le
      exact (Real.rpow_le_rpow_of_exponent_le hbase_ge
        (inv_le_one_of_one_le₀ (by exact_mod_cast hk1))).trans (by simpa using hbase_le)
    have hunion_le : (padicProdMeasure p n).real 𝒮 ≤
        ∑ k ∈ Finset.Icc 2 d, ∑ u ∈ U k, (padicProdMeasure p n).real (𝒮_ku k u) :=
      (measureReal_mono hcover (ne_top_of_le_ne_top (by simp [padicProdMeasure_padicIntBox])
        (measure_mono (iUnion₂_subset fun _ _ ↦ iUnion₂_subset fun _ _ _ hz ↦ hz.1)))).trans <|
        (measureReal_biUnion_finset_le (μ := padicProdMeasure p n) (Finset.Icc 2 d) _).trans <|
          Finset.sum_le_sum fun k _ ↦
            measureReal_biUnion_finset_le (μ := padicProdMeasure p n) (U k) _
    refine hunion_le.trans ?_
    calc ∑ k ∈ Finset.Icc 2 d, ∑ u ∈ U k, (padicProdMeasure p n).real (𝒮_ku k u)
        ≤ ∑ k ∈ Finset.Icc 2 d, ∑ _u ∈ U k,
            sublevelConst d * ((d : ℝ) * A) * (p : ℝ) ^ (-(s : ℤ) + 1) :=
          Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun u hu ↦ hku_bound k hk u hu
      _ = (N : ℝ) * (sublevelConst d * ((d : ℝ) * A) * (p : ℝ) ^ (-(s : ℤ) + 1)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, N, Nat.cast_sum]
      _ ≤ ((N + 1 : ℕ) : ℝ) * (sublevelConst d * ((d : ℝ) * A) * (p : ℝ) ^ (-(s : ℤ) + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) hK0_pos.le
      _ = C * (p : ℝ) ^ (-(s : ℤ) + 1) := by dsimp only [C]; ring
end DiagonalSublevelMeasure

section MainTheorem
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

private lemma hasseDeriv_eval_zero_eq_coeff (P : MvPolynomial (Fin n) ℚ_[p]) (α : Fin n →₀ ℕ) :
    (MvPolynomial.hasseDeriv α P).eval 0 = P.coeff α := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, MvPolynomial.hasseDeriv_coeff,
    zero_add]
  have h1 : (α.prod fun j k ↦ ((0 : Fin n →₀ ℕ) j + k).choose k) = 1 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
    exact Finset.prod_eq_one fun _ _ ↦ by simp
  rw [h1, Nat.cast_one, one_mul]

private lemma eval_eq_sum_fintype (P : MvPolynomial (Fin n) ℚ_[p]) (z : Fin n → ℚ_[p]) :
    P.eval z = ∑ α ∈ P.support, P.coeff α * ∏ i : Fin n, z i ^ α i := by
  simp only [MvPolynomial.eval_eq']

private lemma mvOscInt_eq_zero_of_high_coeff_le_one [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (P : MvPolynomial (Fin n) ℚ_[p]) (h0 : P.coeff 0 = 0)
    (hhigh : ∀ α : Fin n →₀ ℕ, 2 ≤ α.sum (fun _ e ↦ e) → ‖P.coeff α‖ ≤ 1)
    {H : ℝ} (hH : 1 < H) : mvOscInt P H = 0 := by
  have hdiff : ∀ z ∈ padicIntBox p n,
      ‖P.eval z - ∑ i : Fin n, P.coeff (Finsupp.single i 1) * z i‖ ≤ 1 := fun z hz ↦ by
    have hlow : ∑ α ∈ P.support.filter (fun α ↦ ¬ 2 ≤ α.sum (fun _ e ↦ e)),
        P.coeff α * ∏ i : Fin n, z i ^ α i = ∑ i : Fin n, P.coeff (Finsupp.single i 1) * z i := by
      have hsub : P.support.filter (fun α ↦ ¬ 2 ≤ α.sum (fun _ e ↦ e)) ⊆
          Finset.univ.image (fun i : Fin n ↦ Finsupp.single i 1) := fun α hα ↦ by
        obtain ⟨hαs, hlt⟩ := Finset.mem_filter.mp hα
        have h1 : 1 ≤ α.sum (fun _ e ↦ e) :=
          finsupp_sum_pos_of_ne_zero fun h ↦ MvPolynomial.mem_support_iff.mp (h ▸ hαs) h0
        obtain ⟨i, rfl⟩ := finsupp_eq_single_one_of_sum_eq_one
          (Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) h1)
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [Finset.sum_subset hsub, Finset.sum_image (fun _ _ _ _ hij ↦ single_one_inj hij)]
      · exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)]; simp
      · intro α hα hnot; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hα
        have hns : Finsupp.single i 1 ∉ P.support := fun hs ↦
          hnot (Finset.mem_filter.mpr ⟨hs, by simp⟩)
        simp [MvPolynomial.notMem_support_iff.mp hns]
    have hts : P.eval z - ∑ i : Fin n, P.coeff (Finsupp.single i 1) * z i =
        ∑ α ∈ P.support.filter (fun α ↦ 2 ≤ α.sum (fun _ e ↦ e)),
          P.coeff α * ∏ i : Fin n, z i ^ α i := by
      rw [eval_eq_sum_fintype,
        ← Finset.sum_filter_add_sum_filter_not P.support (fun α ↦ 2 ≤ α.sum (fun _ e ↦ e)), hlow]
      ring
    rw [hts]; refine norm_sum_padic_le _ _ zero_le_one fun α hα ↦ ?_; rw [norm_mul]
    exact (mul_le_mul (hhigh α (Finset.mem_filter.mp hα).2)
      ((norm_prod_pow_le (mem_padicIntBox_iff.mp hz) α).trans_eq (one_pow _))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hJ_le : ∀ z ∈ padicIntBox p n, mvJ P z ≤ 1 := fun z hz ↦ (mvJ_le_iff zero_le_one).mpr
    fun α hα ↦ by
      rw [cast_finsupp_sum']
      refine Real.rpow_le_one (norm_nonneg _) ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
      rw [eval_eq_sum_fintype]
      refine norm_sum_padic_le _ _ zero_le_one fun m _ ↦ ?_
      rw [MvPolynomial.hasseDeriv_coeff]
      exact norm_natCast_mul_prod_le_one hz _
        (hhigh (m + α) (by rw [finsupp_sum_add']; have := (mem_mvIndexSetGeTwo_iff.mp hα).1; omega))
        m
  have hgrad_iff : ∀ z ∈ padicIntBox p n, (H ≤ mvH P z ↔ H ≤ mvGradNorm P 0) := fun z hz ↦ by
    have hpdiff : ∀ i : Fin n,
        ‖(MvPolynomial.pderiv i P).eval z - (MvPolynomial.pderiv i P).eval 0‖ ≤ 1 := fun i ↦ by
      rw [show (MvPolynomial.pderiv i P).eval z = (MvPolynomial.pderiv i P).eval (0 + z) by simp,
        ← hasseDeriv_single_one, mvPolynomial_taylor_hasseDeriv_eval,
        ← Finset.add_sum_erase _ _ (mem_mvIndexSet_iff.mpr (by simp) :
          (0 : Fin n →₀ ℕ) ∈ mvIndexSet n P.totalDegree)]
      have h0t : (((Finsupp.single i 1).prod fun j k ↦ (k + (0 : Fin n →₀ ℕ) j).choose k : ℕ) :
          ℚ_[p]) * (MvPolynomial.hasseDeriv (Finsupp.single i 1 + 0) P).eval 0 *
          ∏ j : Fin n, z j ^ (0 : Fin n →₀ ℕ) j =
          (MvPolynomial.hasseDeriv (Finsupp.single i 1) P).eval 0 := by simp
      rw [h0t, add_sub_cancel_left]
      refine norm_sum_padic_le _ _ zero_le_one fun γ hγ ↦ ?_
      have hγ1 := finsupp_sum_pos_of_ne_zero (Finset.mem_erase.mp hγ).1
      exact norm_natCast_mul_prod_le_one hz _ (by
        rw [hasseDeriv_eval_zero_eq_coeff]
        exact hhigh _ (by rw [finsupp_sum_add', Finsupp.sum_single_index rfl]; omega)) γ
    have hstep : ∀ {a b : ℚ_[p]}, ‖a - b‖ ≤ 1 → H ≤ ‖a‖ → H ≤ ‖b‖ := fun {a b} hab ha ↦ by
      by_contra! hb
      have hna := Padic.nonarchimedean (p := p) (a - b) b; rw [sub_add_cancel] at hna
      linarith [hna.trans_lt (max_lt (hab.trans_lt hH) hb)]
    have hg : H ≤ mvGradNorm P z ↔ H ≤ mvGradNorm P 0 := ⟨fun hMz ↦ by
      obtain ⟨i, hi⟩ := exists_fin_mvGradNorm_eq (zero_lt_one.trans (hH.trans_le hMz))
      exact (hstep (hpdiff i) (hi.symm ▸ hMz)).trans (pderiv_norm_le_mvGradNorm P 0 i),
      fun hM0 ↦ by
        obtain ⟨i, hi⟩ := exists_fin_mvGradNorm_eq (zero_lt_one.trans (hH.trans_le hM0))
        exact (hstep (by rw [← norm_neg, neg_sub]; exact hpdiff i) (hi.symm ▸ hM0)).trans
          (pderiv_norm_le_mvGradNorm P z i)⟩
    rw [mvH_eq_max_grad_mvJ P z, le_max_iff]
    exact ⟨fun h ↦ h.elim hg.mp (fun hJ ↦ by linarith [hJ_le z hz]), fun h ↦ Or.inl (hg.mpr h)⟩
  by_cases hH0 : H ≤ mvGradNorm P 0
  · have hdom : {z ∈ padicIntBox p n | H ≤ mvH P z} = padicIntBox p n :=
      Set.ext fun z ↦ ⟨(·.1), fun hz ↦ ⟨hz, (hgrad_iff z hz).mpr hH0⟩⟩
    rw [mvOscInt_def, hdom, setIntegral_congr_fun (measurableSet_padicIntBox n)
      (fun z hz ↦ padicAddChar_eq_of_norm_sub_le_one (hdiff z hz)),
      integral_padicAddChar_dotProduct_padicIntBox]
    have hnot : ¬ ∀ i : Fin n, ‖P.coeff (Finsupp.single i 1)‖ ≤ 1 := fun hall ↦ by
      have h0le : mvGradNorm P 0 ≤ 1 := (mvGradNorm_le_iff zero_le_one).mpr fun i ↦ by
        rw [← hasseDeriv_single_one, hasseDeriv_eval_zero_eq_coeff]; exact hall i
      linarith
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  · have hdom : {z ∈ padicIntBox p n | H ≤ mvH P z} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun z ⟨hz, hHz⟩ ↦ hH0 ((hgrad_iff z hz).mp hHz)
    rw [mvOscInt_def, hdom, setIntegral_empty]

private lemma one_lt_mvJInf_of_exists_high_coeff (P : MvPolynomial (Fin n) ℚ_[p])
    (hex : ∃ α : Fin n →₀ ℕ, 2 ≤ α.sum (fun _ e ↦ e) ∧ 1 < ‖P.coeff α‖) : 1 < mvJInf P := by
  let S := P.support.filter fun α ↦ 2 ≤ α.sum (fun _ e ↦ e) ∧ 1 < ‖P.coeff α‖
  have hSne : S.Nonempty := by
    obtain ⟨α, hα2, hα1⟩ := hex
    exact ⟨α, Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr fun h0 ↦ by
      rw [h0, norm_zero] at hα1; linarith, hα2, hα1⟩⟩
  obtain ⟨α, hαS, hα_max⟩ := Finset.exists_max_image S (fun β ↦ β.sum fun _ e ↦ e) hSne
  obtain ⟨hα2, hα1⟩ := (Finset.mem_filter.mp hαS).2
  obtain ⟨z, hz, hz_eq⟩ := exists_mem_padicIntBox_mvJ_eq_mvJInf P; rw [← hz_eq]
  have hhd_eq : ‖(MvPolynomial.hasseDeriv α P).eval z‖ = ‖P.coeff α‖ := by
    rw [eval_eq_sum_fintype]
    have h0val : (MvPolynomial.hasseDeriv α P).coeff 0 = P.coeff α := by
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero,
        hasseDeriv_eval_zero_eq_coeff]
    have h0mem : (0 : Fin n →₀ ℕ) ∈ (MvPolynomial.hasseDeriv α P).support :=
      MvPolynomial.mem_support_iff.mpr fun h0 ↦ by
        rw [h0val] at h0; rw [h0, norm_zero] at hα1; linarith
    rw [← Finset.add_sum_erase _ _ h0mem,
      show (MvPolynomial.hasseDeriv α P).coeff 0 * ∏ i : Fin n, z i ^ (0 : Fin n →₀ ℕ) i =
        P.coeff α by rw [h0val]; simp]
    set R := ∑ m ∈ (MvPolynomial.hasseDeriv α P).support.erase 0,
      (MvPolynomial.hasseDeriv α P).coeff m * ∏ i : Fin n, z i ^ m i
    have hR : ‖R‖ ≤ 1 := norm_sum_padic_le _ _ zero_le_one fun m hm ↦ by
      have hm1 := finsupp_sum_pos_of_ne_zero (Finset.mem_erase.mp hm).1
      have hcoeff_le : ‖P.coeff (m + α)‖ ≤ 1 := by
        by_contra! hgt
        have hmem : m + α ∈ S := Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr fun h0 ↦
          by rw [h0, norm_zero] at hgt; linarith, by rw [finsupp_sum_add']; omega, hgt⟩
        have hle := hα_max (m + α) hmem; rw [finsupp_sum_add'] at hle; omega
      rw [MvPolynomial.hasseDeriv_coeff]
      exact norm_natCast_mul_prod_le_one hz _ hcoeff_le m
    refine le_antisymm ((Padic.nonarchimedean _ _).trans (max_le le_rfl (hR.trans hα1.le))) ?_
    by_contra! hlt
    have hsub := Padic.nonarchimedean (p := p) (P.coeff α + R) (-R)
    rw [add_neg_cancel_right, norm_neg] at hsub
    exact lt_irrefl _ (hsub.trans_lt (max_lt hlt (hR.trans_lt hα1)))
  have hr : 1 < ‖P.coeff α‖ ^ ((α.sum (fun _ e ↦ e) : ℝ)⁻¹) := by
    rw [cast_finsupp_sum']
    have hpos : (0 : ℝ) < (α.sum (fun _ e ↦ e) : ℕ) := by exact_mod_cast (by omega : 0 < _)
    exact Real.one_lt_rpow hα1 (inv_pos.mpr hpos)
  exact hr.trans_le (hhd_eq ▸ hasseDeriv_rpow_le_mvJ P z hα2)

private lemma mvLevelSet_integral_eq_zero_of_lt [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (P : MvPolynomial (Fin n) ℚ_[p]) (H : ℝ) {s v : ℕ} (hsv : s < v) :
    ∫ z in mvLevelSet P H (s : ℤ) (v : ℤ),
      padicAddChar p (P.eval z) ∂(padicProdMeasure p n) = 0 := by
  classical
  let B := fun x : Fin n → Fin (p ^ s) ↦
    padicBoxBall p (fun i ↦ ((x i : ℕ) : ℚ_[p])) ((p : ℝ) ^ (-(s : ℤ)))
  let F : Finset (Fin n → Fin (p ^ s)) :=
    Finset.univ.filter fun x ↦ (fun i ↦ ((x i : ℕ) : ℚ_[p])) ∈ mvLevelSet P H (s : ℤ) (v : ℤ)
  have hE_eq : mvLevelSet P H (s : ℤ) (v : ℤ) = ⋃ x ∈ F, B x := by
    ext z; simp only [mem_iUnion, F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hz
      obtain ⟨x, hzx⟩ := mem_iUnion.mp
        (padicIntBox_eq_iUnion_padicBoxBall (p := p) (n := n) s ▸ hz.1)
      have hx_box : (fun i ↦ ((x i : ℕ) : ℚ_[p])) ∈ padicIntBox p n :=
        mem_padicIntBox_iff.mpr fun i ↦ norm_natCast_le_one' (x i : ℕ)
      have hxz : (fun i ↦ ((x i : ℕ) : ℚ_[p])) ∈ padicBoxBall p z ((p : ℝ) ^ (-(s : ℤ))) :=
        mem_padicBoxBall_iff.mpr fun i ↦ by
          rw [show ((x i : ℕ) : ℚ_[p]) - z i = -(z i - ((x i : ℕ) : ℚ_[p])) by ring, norm_neg]
          exact mem_padicBoxBall_iff.mp hzx i
      obtain ⟨hJeq, hHeq⟩ := mvJ_mvH_const_on_ball P hz.1 hz.2.1 hz.2.2.1 hxz
      exact ⟨x, ⟨hx_box, hJeq.symm ▸ hz.2.1, hJeq.symm ▸ hz.2.2.1, hHeq.symm ▸ hz.2.2.2.1,
        hHeq.symm ▸ hz.2.2.2.2.1, hHeq.symm ▸ hz.2.2.2.2.2⟩, hzx⟩
    · rintro ⟨x, hx, hzx⟩
      have hz_box : z ∈ padicIntBox p n :=
        padicIntBox_eq_iUnion_padicBoxBall (p := p) (n := n) s ▸ mem_iUnion.mpr ⟨x, hzx⟩
      obtain ⟨hJeq, hHeq⟩ := mvJ_mvH_const_on_ball P hx.1 hx.2.1 hx.2.2.1 hzx
      exact ⟨hz_box, hJeq.symm ▸ hx.2.1, hJeq.symm ▸ hx.2.2.1, hHeq.symm ▸ hx.2.2.2.1,
        hHeq.symm ▸ hx.2.2.2.2.1, hHeq.symm ▸ hx.2.2.2.2.2⟩
  have hint_box : IntegrableOn (fun z ↦ padicAddChar p (P.eval z))
      (padicIntBox p n) (padicProdMeasure p n) :=
    (continuous_padicAddChar.comp (MvPolynomial.continuous_eval (p := P))).continuousOn
      |>.integrableOn_compact (isCompact_padicIntBox n)
  rw [hE_eq, MeasureTheory.integral_biUnion_finset F (fun _ _ ↦ measurableSet_padicBoxBall _ _)
    ((pairwiseDisjoint_padicBoxBall_fin (p := p) (n := n) s).subset (Set.subset_univ _))
    (fun x _ ↦ hint_box.mono_set fun z hzx ↦
      padicIntBox_eq_iUnion_padicBoxBall (p := p) (n := n) s ▸ mem_iUnion.mpr ⟨x, hzx⟩)]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hxE := (Finset.mem_filter.mp hx).2
  let t : Fin n → ℚ_[p] := fun i ↦ ((x i : ℕ) : ℚ_[p])
  have hJ_lt_H : mvJ P t < mvH P t := hxE.2.2.1.trans_lt
    (((zpow_le_zpow_iff_right₀ one_lt_p_real').mpr (by omega : (s : ℤ) ≤ (v : ℤ) - 1)).trans_lt
      hxE.2.2.2.1)
  have hH_eq_grad : mvH P t = mvGradNorm P t := by
    rw [mvH_eq_max_grad_mvJ P t, max_eq_left_iff]; by_contra! hlt
    rw [mvH_eq_max_grad_mvJ P t, max_eq_right hlt.le] at hJ_lt_H; exact lt_irrefl _ hJ_lt_H
  have hgrad_eq : mvGradNorm P t = (p : ℝ) ^ (v : ℤ) := by
    have hpos : 0 < mvGradNorm P t := hH_eq_grad ▸
      (zpow_pos (p_pos_real' (p := p)) ((v : ℤ) - 1)).trans hxE.2.2.2.1
    obtain ⟨i, hi⟩ := exists_fin_mvGradNorm_eq hpos
    have hi_ne : (MvPolynomial.pderiv i P).eval t ≠ 0 := norm_pos_iff.mp (hi.symm ▸ hpos)
    have hgt : (p : ℝ) ^ ((v : ℤ) - 1) < ‖(MvPolynomial.pderiv i P).eval t‖ :=
      hi.symm ▸ hH_eq_grad ▸ hxE.2.2.2.1
    have hle : ‖(MvPolynomial.pderiv i P).eval t‖ ≤ (p : ℝ) ^ (v : ℤ) :=
      hi.symm ▸ hH_eq_grad ▸ hxE.2.2.2.2.1
    rw [Padic.norm_eq_zpow_neg_valuation hi_ne] at hgt hle hi
    have h1 := (zpow_lt_zpow_iff_right₀ (one_lt_p_real' (p := p))).mp hgt
    have h2 := (zpow_le_zpow_iff_right₀ (one_lt_p_real' (p := p))).mp hle
    rw [← hi, show -((MvPolynomial.pderiv i P).eval t).valuation = (v : ℤ) by omega]
  exact mvBall_oscInt_eq_zero_of_lt P hsv hxE.1 hxE.2.2.1 hgrad_eq

private lemma geom_sum_zpow_le (t M : ℕ) :
    ∑ s ∈ Finset.Icc t M, (p : ℝ) ^ (-(s : ℤ) + 1) ≤ 2 * (p : ℝ) * (p : ℝ) ^ (-(t : ℤ)) := by
  have hp_pos : (0 : ℝ) < p := p_pos_real'
  have hpt_pos : (0 : ℝ) < (p : ℝ) ^ (-(t : ℤ)) := zpow_pos hp_pos _
  by_cases htM : M < t
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (mul_nonneg (by norm_num) hp_pos.le) hpt_pos.le
  · have hp_ge : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    let k := M - t + 1
    have hsum : ∑ s ∈ Finset.Icc t M, (p : ℝ) ^ (-(s : ℤ) + 1) =
        (p : ℝ) * (p : ℝ) ^ (-(t : ℤ)) * ∑ j ∈ Finset.range k, ((p : ℝ)⁻¹) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun s _ ↦ s - t) (fun s hs ↦ by
        rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega)
        (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
        (fun j hj ↦ ⟨t + j, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
          by omega⟩) fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hs
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, show (p : ℝ) * (p : ℝ) ^ (-(t : ℤ)) =
        (p : ℝ) ^ (1 : ℤ) * (p : ℝ) ^ (-(t : ℤ)) by simp, ← zpow_add₀ hp_pos.ne',
        ← zpow_add₀ hp_pos.ne']
      congr 1; omega
    rw [hsum]
    have hgeom : ∑ j ∈ Finset.range k, ((p : ℝ)⁻¹) ^ j ≤ 2 := by
      have hmul := geom_sum_mul ((p : ℝ)⁻¹) k
      have h12 : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp_ge
        linarith
      have hnn : 0 ≤ ((p : ℝ)⁻¹) ^ k := pow_nonneg (inv_nonneg.mpr hp_pos.le) _
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, ((p : ℝ)⁻¹) ^ j :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr hp_pos.le) _
      nlinarith
    calc _ ≤ (p : ℝ) * (p : ℝ) ^ (-(t : ℤ)) * 2 :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg hp_pos.le hpt_pos.le)
      _ = 2 * (p : ℝ) * (p : ℝ) ^ (-(t : ℤ)) := by ring

/-- Theorem 1.5 (eq. (8)): for all `d, n`, there exists `C > 0`
depending only on `d, n` such that for every prime `p`, polynomial `P ∈ ℚ_p[X_1, …, X_n]` of
total degree `≤ d`, and `H > 0`, `‖mvOscInt P H‖ ≤ C * p * H⁻¹`. -/
theorem mvOscInt_bound (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
      (P : MvPolynomial (Fin n) ℚ_[p]), P.totalDegree ≤ d → ∀ H : ℝ, 0 < H →
        ‖mvOscInt P H‖ ≤ C * (p : ℝ) * H⁻¹ := by
  obtain ⟨C₀, hC₀_pos, hdiag⟩ := exists_mvDiagSet_measure_bound d n
  have hC_pos : 0 < max 1 (2 * C₀) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨max 1 (2 * C₀), hC_pos, fun p _ _ _ P hdeg H hH ↦ ?_⟩
  have hp_pos : (0 : ℝ) < p := p_pos_real' (p := p)
  by_cases hH1 : H ≤ 1
  · have h1 : (1 : ℝ) ≤ H⁻¹ := (one_le_inv₀ hH).mpr hH1
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := (one_lt_p_real' (p := p)).le
    calc ‖mvOscInt P H‖ ≤ 1 := norm_mvOscInt_le_one P H
      _ ≤ 1 * (p : ℝ) * H⁻¹ := by nlinarith
      _ ≤ max 1 (2 * C₀) * (p : ℝ) * H⁻¹ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hp_pos.le) (inv_nonneg.mpr hH.le)
  · push Not at hH1
    let P₀ : MvPolynomial (Fin n) ℚ_[p] := P - MvPolynomial.C (P.coeff 0)
    have hP₀_deg : P₀.totalDegree ≤ d :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le hdeg (by simp))
    rw [(norm_mvOscInt_sub_C P (P.coeff 0) H).symm]
    by_cases hex : ∃ α : Fin n →₀ ℕ, 2 ≤ α.sum (fun _ e ↦ e) ∧ 1 < ‖P₀.coeff α‖
    · have hJInf_gt : 1 < mvJInf P₀ := one_lt_mvJInf_of_exists_high_coeff P₀ hex
      obtain ⟨tℤ, ht1, ht2⟩ := exists_zpow_bracket (p := p) hH
      have ht_ge1 : 1 ≤ tℤ := by
        by_contra! hle
        linarith [zpow_le_one_of_nonpos₀ (one_lt_p_real' (p := p)).le (by omega : tℤ ≤ 0)]
      let t : ℕ := tℤ.toNat; have ht_cast : (t : ℤ) = tℤ := Int.toNat_of_nonneg (by omega)
      obtain ⟨zmax, _, hHmax⟩ := (isCompact_padicIntBox (p := p) n).exists_isMaxOn
        ⟨0, mem_padicIntBox_iff.mpr fun _ ↦ by simp⟩ (continuous_mvH P₀).continuousOn
      have hmax_pos : 0 < max (mvH P₀ zmax) H := lt_of_lt_of_le hH (le_max_right _ _)
      obtain ⟨Mℤ, _, hM2⟩ := exists_zpow_bracket (p := p) hmax_pos
      let M : ℕ := max t Mℤ.toNat
      have hM_ge_H : ∀ z ∈ padicIntBox p n, mvH P₀ z ≤ (p : ℝ) ^ (M : ℤ) := fun z hz ↦
        ((hHmax hz).trans (le_max_left _ _)).trans <| hM2.trans <|
          (zpow_le_zpow_iff_right₀ (one_lt_p_real' (p := p))).mpr (by omega)
      let I : Finset (ℕ × ℕ) :=
        ((Finset.Icc 1 M) ×ˢ (Finset.Icc t M)).filter fun sv ↦ sv.1 ≤ sv.2
      have hp1 : (1 : ℝ) < p := one_lt_p_real' (p := p)
      have hdom : {z ∈ padicIntBox p n | H ≤ mvH P₀ z} =
          ⋃ sv ∈ I, mvLevelSet P₀ H (sv.1 : ℤ) (sv.2 : ℤ) := by
        ext z; simp only [mem_ofPred, mem_iUnion, I, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, mem_mvLevelSet_iff]
        refine ⟨fun ⟨hz, hHz⟩ ↦ ?_, fun ⟨_, _, hz, _, _, _, _, hHz⟩ ↦ ⟨hz, hHz⟩⟩
        have hJz_gt1 : 1 < mvJ P₀ z := hJInf_gt.trans_le (mvJInf_le hz)
        obtain ⟨sℤ, hs1, hs2⟩ := exists_zpow_bracket (p := p) (zero_lt_one.trans hJz_gt1)
        have hs_ge1 : 1 ≤ sℤ := by
          by_contra! hle; linarith [zpow_le_one_of_nonpos₀ hp1.le (by omega : sℤ ≤ 0)]
        have hs_leM : sℤ ≤ M := by
          have := (zpow_lt_zpow_iff_right₀ hp1).mp
            (hs1.trans_le ((mvJ_le_mvH P₀ z).trans (hM_ge_H z hz))); omega
        obtain ⟨vℤ, hv1, hv2⟩ := exists_zpow_bracket (p := p) (hH.trans_le hHz)
        have hv_get : (t : ℤ) ≤ vℤ := by
          have := (zpow_lt_zpow_iff_right₀ hp1).mp
            ((ht_cast.symm ▸ ht1).trans_le (hHz.trans hv2)); omega
        have hv_leM : vℤ ≤ M := by
          have := (zpow_lt_zpow_iff_right₀ hp1).mp (hv1.trans_le (hM_ge_H z hz)); omega
        have hs_lev : sℤ ≤ vℤ := by
          have := (zpow_lt_zpow_iff_right₀ hp1).mp
            (hs1.trans_le ((mvJ_le_mvH P₀ z).trans hv2)); omega
        refine ⟨(sℤ.toNat, vℤ.toNat), ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩,
          hz, ?_, ?_, ?_, ?_, hHz⟩ <;>
          simp [Int.toNat_of_nonneg (by omega : 0 ≤ sℤ),
            Int.toNat_of_nonneg (by omega : 0 ≤ vℤ), hs1, hs2, hv1, hv2]
      have hmeas_E : ∀ sv : ℕ × ℕ, MeasurableSet (mvLevelSet P₀ H (sv.1 : ℤ) (sv.2 : ℤ)) :=
        fun _ ↦ (measurableSet_padicIntBox n).inter <|
          ((isOpen_Ioi.preimage (continuous_mvJ P₀)).measurableSet).inter <|
            ((isClosed_Iic.preimage (continuous_mvJ P₀)).measurableSet).inter <|
              ((isOpen_Ioi.preimage (continuous_mvH P₀)).measurableSet).inter <|
                ((isClosed_Iic.preimage (continuous_mvH P₀)).measurableSet).inter
                  (isClosed_Ici.preimage (continuous_mvH P₀)).measurableSet
      have hdisj : Set.PairwiseDisjoint (I : Set (ℕ × ℕ))
          (fun sv ↦ mvLevelSet P₀ H (sv.1 : ℤ) (sv.2 : ℤ)) := fun a _ b _ hab ↦ by
        rw [Function.onFun, Set.disjoint_left]; intro z hza hzb
        have h1 : a.1 = b.1 := by
          have := (zpow_lt_zpow_iff_right₀ hp1).mp (hza.2.1.trans_le hzb.2.2.1)
          have := (zpow_lt_zpow_iff_right₀ hp1).mp (hzb.2.1.trans_le hza.2.2.1)
          omega
        have h2 : a.2 = b.2 := by
          have := (zpow_lt_zpow_iff_right₀ hp1).mp (hza.2.2.2.1.trans_le hzb.2.2.2.2.1)
          have := (zpow_lt_zpow_iff_right₀ hp1).mp (hzb.2.2.2.1.trans_le hza.2.2.2.2.1)
          omega
        exact hab (Prod.ext h1 h2)
      have hint_box : IntegrableOn (fun z ↦ padicAddChar p (P₀.eval z))
          (padicIntBox p n) (padicProdMeasure p n) :=
        (continuous_padicAddChar.comp (MvPolynomial.continuous_eval (p := P₀))).continuousOn
          |>.integrableOn_compact (isCompact_padicIntBox n)
      have hint_eq : mvOscInt P₀ H = ∑ s ∈ Finset.Icc t M,
          ∫ z in mvLevelSet P₀ H (s : ℤ) (s : ℤ),
            padicAddChar p (P₀.eval z) ∂(padicProdMeasure p n) := by
        rw [mvOscInt_def, hdom, MeasureTheory.integral_biUnion_finset I
          (fun sv _ ↦ hmeas_E sv) hdisj (fun sv _ ↦ hint_box.mono_set fun _ h ↦ h.1),
          ← Finset.sum_subset (s₁ := (Finset.Icc t M).image fun s ↦ (s, s)) (s₂ := I)]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
        · intro sv hsv; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hsv; rw [Finset.mem_Icc] at hs
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, hs.2⟩, Finset.mem_Icc.mpr hs⟩, le_rfl⟩
        · intro sv hsv hnot
          have hne : sv.1 ≠ sv.2 := fun heq ↦ hnot <| Finset.mem_image.mpr
            ⟨sv.2, (Finset.mem_product.mp (Finset.mem_filter.mp hsv).1).2, Prod.ext heq.symm rfl⟩
          exact mvLevelSet_integral_eq_zero_of_lt P₀ H
            (lt_of_le_of_ne (Finset.mem_filter.mp hsv).2 hne)
      rw [hint_eq]
      have hterm_le : ∀ s ∈ Finset.Icc t M,
          ‖∫ z in mvLevelSet P₀ H (s : ℤ) (s : ℤ),
            padicAddChar p (P₀.eval z) ∂(padicProdMeasure p n)‖ ≤
          C₀ * (p : ℝ) ^ (-(s : ℤ) + 1) := fun s hs ↦ by
        have hsub : mvLevelSet P₀ H (s : ℤ) (s : ℤ) ⊆ {z ∈ padicIntBox p n |
            (p : ℝ) ^ ((s : ℤ) - 1) < mvJ P₀ z ∧ mvJ P₀ z ≤ (p : ℝ) ^ (s : ℤ) ∧
            mvGradNorm P₀ z ≤ (p : ℝ) ^ (s : ℤ)} := fun z hz ↦
          ⟨hz.1, hz.2.1, hz.2.2.1, (mvGradNorm_le_mvH P₀ z).trans hz.2.2.2.2.1⟩
        refine ((norm_integral_le_integral_norm _).trans (by simp)).trans <|
          (measureReal_mono hsub (ne_top_of_le_ne_top (by simp [padicProdMeasure_padicIntBox])
            (measure_mono fun _ h ↦ h.1))).trans <|
            hdiag p P₀ hP₀_deg s (by have := (Finset.mem_Icc.mp hs).1; omega)
      calc ‖∑ s ∈ Finset.Icc t M, ∫ z in mvLevelSet P₀ H (s : ℤ) (s : ℤ),
              padicAddChar p (P₀.eval z) ∂(padicProdMeasure p n)‖
          ≤ ∑ s ∈ Finset.Icc t M, C₀ * (p : ℝ) ^ (-(s : ℤ) + 1) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
        _ = C₀ * ∑ s ∈ Finset.Icc t M, (p : ℝ) ^ (-(s : ℤ) + 1) := (Finset.mul_sum ..).symm
        _ ≤ C₀ * (2 * (p : ℝ) * (p : ℝ) ^ (-(t : ℤ))) :=
            mul_le_mul_of_nonneg_left (geom_sum_zpow_le t M) hC₀_pos.le
        _ = (2 * C₀) * (p : ℝ) * (p : ℝ) ^ (-(t : ℤ)) := by ring
        _ ≤ max 1 (2 * C₀) * (p : ℝ) * H⁻¹ := mul_le_mul
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hp_pos.le)
            (by rw [zpow_neg, ht_cast]; exact inv_anti₀ hH ht2)
            (zpow_pos hp_pos _).le (mul_nonneg hC_pos.le hp_pos.le)
    · push Not at hex
      rw [mvOscInt_eq_zero_of_high_coeff_le_one P₀ (by simp [P₀]) hex hH1, norm_zero]
      exact mul_nonneg (mul_nonneg hC_pos.le hp_pos.le) (inv_nonneg.mpr hH.le)

/-- Remark following Theorem 1.5: full-box multivariate oscillatory integral
bound `‖mvOscIntFull P‖ ≤ C * p * (mvHInf P)⁻¹` whenever `0 < mvHInf P`. -/
theorem mvOscIntFull_bound (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
      (P : MvPolynomial (Fin n) ℚ_[p]), P.totalDegree ≤ d → 0 < mvHInf P →
        ‖mvOscIntFull P‖ ≤ C * (p : ℝ) * (mvHInf P)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := mvOscInt_bound d n
  refine ⟨C, hC, fun p _ _ _ P hdeg hpos ↦ ?_⟩
  rw [← mvOscInt_mvHInf]; exact hbound p P hdeg (mvHInf P) hpos

/-- Univariate specialization (`n = 1`) of Theorem 1.5:
`‖univarOscInt P H‖ ≤ C * p * H⁻¹` for all `p`, `P ∈ ℚ_p[X]` of degree `≤ d`, and `H > 0`. -/
theorem univarOscInt_bound_mul_p (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
      (P : ℚ_[p][X]), P.natDegree ≤ d → ∀ H : ℝ, 0 < H →
        ‖univarOscInt P H‖ ≤ C * (p : ℝ) * H⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := mvOscInt_bound d 1
  refine ⟨C, hC, fun p _ _ _ P hdeg H hH ↦ ?_⟩
  have htd : (P.toMvPolynomial (0 : Fin 1)).totalDegree ≤ d := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, map_sum]
    refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
    rw [map_mul, map_pow, Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow]
    exact (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hdeg
  rw [← mvOscInt_toMvPolynomial]
  exact hbound p (P.toMvPolynomial (0 : Fin 1)) htd H hH
end MainTheorem

end Papers.arxiv_2012_08211
end
