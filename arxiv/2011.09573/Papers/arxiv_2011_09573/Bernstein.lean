module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Hanson, Maxim Raginsky, Eduardo
   Sontag, "Learning Recurrent Neural Net Models of Nonlinear Systems", arXiv:2011.09573 (v4),
   https://arxiv.org/abs/2011.09573. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09573.Defs
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Bernstein Polynomial Approximation and Sample-Map Identities

This module proves the Bernstein polynomial approximation and modulus-of-continuity estimates
on $[0, T]$, the identity $\mathsf{S}^*_k \circ \mathsf{S}_k = B_{k-1}$ from
`arXiv:2011.09573v4`, the input-output projection approximation estimate for Lipschitz maps,
and a separation counterexample showing $\mathsf{S}_k \circ \mathsf{S}^*_k \neq \mathrm{id}$
for $k \ge 3$, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2011_09573

open Finset Filter Polynomial Topology

/-! ### Private Binomial and Trinomial Identities -/

private def binomW (m i : ℕ) (x : ℝ) : ℝ :=
  (m.choose i : ℝ) * x ^ i * (1 - x) ^ (m - i)

private lemma binomW_nonneg (m i : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ binomW m i x := by
  unfold binomW
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  positivity

private lemma sum_binom_pow_eq_pow (m : ℕ) (x y : ℝ) :
    ∑ i ∈ range (m + 1), (m.choose i : ℝ) * x ^ i * y ^ (m - i) = (x + y) ^ m := by
  rw [add_pow]
  exact sum_congr rfl fun _ _ ↦ by ring

private lemma sum_binomW (m : ℕ) (x : ℝ) : ∑ i ∈ range (m + 1), binomW m i x = 1 := by
  unfold binomW
  rw [sum_binom_pow_eq_pow]; simp

private lemma sum_binomW_fin (m : ℕ) (x : ℝ) :
    ∑ i : Fin (m + 1), binomW m (i : ℕ) x = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ binomW m i x)]
  exact sum_binomW m x

private lemma sum_binomW_mul_id (m : ℕ) (x : ℝ) :
    ∑ i ∈ range (m + 1), binomW m i x * (i : ℝ) = (m : ℝ) * x := by
  cases m with
  | zero => simp [binomW]
  | succ m =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm : ∀ i ∈ range (m + 1),
        binomW (m + 1) (i + 1) x * ((i + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * x * binomW m i x := by
      intro i _
      have hch : (i + 1) * (m + 1).choose (i + 1) = (m + 1) * m.choose i := by
        linarith [Nat.add_one_mul_choose_eq m i]
      have hch' : ((i + 1 : ℕ) : ℝ) * ((m + 1).choose (i + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose i : ℝ) := by exact_mod_cast hch
      unfold binomW
      rw [Nat.succ_sub_succ, pow_succ]
      linear_combination x ^ i * (1 - x) ^ (m - i) * x * hch'
    rw [sum_congr rfl hterm, ← mul_sum, sum_binomW, mul_one]

private lemma sum_binomW_mul_falling_two (m : ℕ) (x : ℝ) :
    ∑ i ∈ range (m + 1), binomW m i x * ((i : ℝ) * ((i : ℝ) - 1)) =
      (m : ℝ) * ((m : ℝ) - 1) * x ^ 2 := by
  cases m with
  | zero => simp [binomW]
  | succ m =>
    cases m with
    | zero => simp [Finset.sum_range_succ, binomW]
    | succ m =>
      rw [sum_range_succ', sum_range_succ']
      simp only [zero_add, Nat.cast_zero, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero]
      have hterm : ∀ i ∈ range (m + 1),
          binomW (m + 2) (i + 2) x * (((i + 2 : ℕ) : ℝ) * (((i + 2 : ℕ) : ℝ) - 1)) =
          ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * x ^ 2 * binomW m i x := by
        intro i _
        have h1 : (i + 2) * (m + 2).choose (i + 2) = (m + 2) * (m + 1).choose (i + 1) := by
          linarith [Nat.add_one_mul_choose_eq (m + 1) (i + 1)]
        have h2 : (i + 1) * (m + 1).choose (i + 1) = (m + 1) * m.choose i := by
          linarith [Nat.add_one_mul_choose_eq m i]
        have hch : (i + 2) * (i + 1) * (m + 2).choose (i + 2) =
            (m + 2) * (m + 1) * m.choose i := by
          calc
            (i + 2) * (i + 1) * (m + 2).choose (i + 2)
                = (i + 1) * ((i + 2) * (m + 2).choose (i + 2)) := by ring
            _ = (m + 2) * ((i + 1) * (m + 1).choose (i + 1)) := by rw [h1]; ring
            _ = (m + 2) * (m + 1) * m.choose i := by rw [h2]; ring
        have hch' : ((i + 2 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) * ((m + 2).choose (i + 2) : ℝ) =
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose i : ℝ) := by exact_mod_cast hch
        have hsub : m + 2 - (i + 2) = m - i := by omega
        have hi1 : (((i + 2 : ℕ) : ℝ) - 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
        have hm1 : (((m + 2 : ℕ) : ℝ) - 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        unfold binomW
        rw [hsub, hi1, hm1, pow_add]
        linear_combination x ^ i * x ^ 2 * (1 - x) ^ (m - i) * hch'
      rw [sum_congr rfl hterm, ← mul_sum, sum_binomW, mul_one]

private lemma sum_binomW_mul_sq (m : ℕ) (x : ℝ) :
    ∑ i ∈ range (m + 1), binomW m i x * (i : ℝ) ^ 2 =
      (m : ℝ) * x * (1 - x) + ((m : ℝ) * x) ^ 2 := by
  have hsplit :
      ∑ i ∈ range (m + 1), binomW m i x * (i : ℝ) ^ 2 =
      (∑ i ∈ range (m + 1), binomW m i x * ((i : ℝ) * ((i : ℝ) - 1))) +
      (∑ i ∈ range (m + 1), binomW m i x * (i : ℝ)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, sum_binomW_mul_falling_two, sum_binomW_mul_id]; ring

private lemma sum_binomW_central_sq (m : ℕ) (x : ℝ) :
    ∑ i ∈ range (m + 1), binomW m i x * ((i : ℝ) - (m : ℝ) * x) ^ 2 =
      (m : ℝ) * x * (1 - x) := by
  have hsplit :
      ∑ i ∈ range (m + 1), binomW m i x * ((i : ℝ) - (m : ℝ) * x) ^ 2 =
      (∑ i ∈ range (m + 1), binomW m i x * (i : ℝ) ^ 2) -
      2 * ((m : ℝ) * x) * (∑ i ∈ range (m + 1), binomW m i x * (i : ℝ)) +
      ((m : ℝ) * x) ^ 2 * (∑ i ∈ range (m + 1), binomW m i x) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, sum_binomW_mul_sq, sum_binomW_mul_id, sum_binomW]; ring

private def trinomW (k i j : ℕ) (p r q : ℝ) : ℝ :=
  ((k.choose i * (k - i).choose j : ℕ) : ℝ) * p ^ i * r ^ j * q ^ (k - i - j)

private lemma trinomial_choose_symm (k i j : ℕ) :
    k.choose i * (k - i).choose j = k.choose j * (k - j).choose i := by
  have h1 := Nat.choose_mul (n := k) (Nat.le_add_right i j)
  have h2 := Nat.choose_mul (n := k) (Nat.le_add_left j i)
  have hsymm : (i + j).choose i = (i + j).choose j := by
    simpa [Nat.add_sub_cancel_left] using (Nat.choose_symm (Nat.le_add_right i j)).symm
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel] at h2
  rw [← h1, hsymm, h2]

private lemma sum_trinomial_fst (k : ℕ) (p r q : ℝ) (f : ℕ → ℝ) :
    ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i), trinomW k i j p r q * f i =
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * p ^ i * (r + q) ^ (k - i) * f i := by
  refine sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [show k + 1 - i = k - i + 1 by omega]
  calc
    ∑ j ∈ range (k - i + 1), trinomW k i j p r q * f i
      = (k.choose i : ℝ) * p ^ i * f i *
          ∑ j ∈ range (k - i + 1), ((k - i).choose j : ℝ) * r ^ j * q ^ (k - i - j) := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ ↦ by unfold trinomW; push_cast; ring
    _ = (k.choose i : ℝ) * p ^ i * (r + q) ^ (k - i) * f i := by
          rw [sum_binom_pow_eq_pow]; ring

private lemma sum_trinomial_add (k : ℕ) (p r q : ℝ) (g : ℕ → ℝ) :
    ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i), trinomW k i j p r q * g (i + j) =
      ∑ m ∈ range (k + 1), (k.choose m : ℝ) * (p + r) ^ m * q ^ (k - m) * g m := by
  have hreindex :
      ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i), trinomW k i j p r q * g (i + j) =
      ∑ m ∈ range (k + 1), ∑ i ∈ range (m + 1),
        ((k.choose m * m.choose i : ℕ) : ℝ) * p ^ i * r ^ (m - i) * q ^ (k - m) * g m := by
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun x ↦ ⟨x.1 + x.2, x.1⟩) (fun y ↦ ⟨y.2, y.1 - y.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h; simp only [mem_sigma, mem_range] at h ⊢; omega
    · rintro ⟨m, a⟩ h; simp only [mem_sigma, mem_range] at h ⊢; omega
    · rintro ⟨a, b⟩ h
      simp only [mem_sigma, mem_range] at h
      exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
    · rintro ⟨m, a⟩ h
      simp only [mem_sigma, mem_range] at h
      exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
    · rintro ⟨a, b⟩ h
      simp only [mem_sigma, mem_range] at h
      have hch := Nat.choose_mul (n := k) (Nat.le_add_right a b)
      rw [Nat.add_sub_cancel_left] at hch
      dsimp only [trinomW]
      rw [Nat.add_sub_cancel_left, ← Nat.sub_sub, hch]
  rw [hreindex]
  refine sum_congr rfl fun m _ ↦ ?_
  calc
    ∑ i ∈ range (m + 1),
        ((k.choose m * m.choose i : ℕ) : ℝ) * p ^ i * r ^ (m - i) * q ^ (k - m) * g m
      = (k.choose m : ℝ) * q ^ (k - m) * g m *
          ∑ i ∈ range (m + 1), (m.choose i : ℝ) * p ^ i * r ^ (m - i) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by push_cast; ring
    _ = (k.choose m : ℝ) * (p + r) ^ m * q ^ (k - m) * g m := by
          rw [sum_binom_pow_eq_pow]; ring

private lemma sum_trinomial_snd (k : ℕ) (p r q : ℝ) (h : ℕ → ℝ) :
    ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i), trinomW k i j p r q * h j =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * r ^ j * (p + q) ^ (k - j) * h j := by
  have hswap :
      ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i), trinomW k i j p r q * h j =
      ∑ j ∈ range (k + 1), ∑ i ∈ range (k + 1 - j), trinomW k j i r p q * h j := by
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun x ↦ ⟨x.2, x.1⟩) (fun y ↦ ⟨y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hx; simp only [mem_sigma, mem_range] at hx ⊢; omega
    · rintro ⟨b, a⟩ hy; simp only [mem_sigma, mem_range] at hy ⊢; omega
    · intro _ _; rfl
    · intro _ _; rfl
    · rintro ⟨a, b⟩ hx
      simp only [mem_sigma, mem_range] at hx
      dsimp only [trinomW]
      rw [trinomial_choose_symm k a b, show k - a - b = k - b - a by omega]; ring
  rw [hswap]
  exact sum_trinomial_fst k r p q h

/-! ### Polynomial Representation of Bernstein Operators -/

private noncomputable def bernsteinPoly {T : ℝ} (hT : 0 < T) (m : ℕ)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) : ℝ[X] :=
  ∑ i : Fin (m + 1),
    C (u (bernsteinNode hT m i) * (m.choose (i : ℕ) : ℝ)) *
      (C (T⁻¹) * X) ^ (i : ℕ) * (1 - C (T⁻¹) * X) ^ (m - (i : ℕ))

private lemma bernsteinPoly_eval {T : ℝ} (hT : 0 < T) (m : ℕ)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) (t : ℝ) :
    (bernsteinPoly hT m u).eval t = bernsteinPolyFun hT m u t := by
  rw [bernsteinPoly, bernsteinPolyFun_def, ← coe_evalRingHom, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [coe_evalRingHom, eval_mul, eval_pow, eval_sub, eval_one, eval_C, eval_X]
  rw [div_eq_inv_mul]

private lemma bernsteinPoly_natDegree_le {T : ℝ} (hT : 0 < T) (m : ℕ)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    (bernsteinPoly hT m u).natDegree ≤ m := by
  rw [bernsteinPoly]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  have hdegX : (C (T⁻¹) * X : ℝ[X]).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simp [natDegree_X])
  have hdegSub : (1 - C (T⁻¹) * X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp [hdegX])
  have h1 : ((C (T⁻¹) * X : ℝ[X]) ^ (i : ℕ)).natDegree ≤ (i : ℕ) :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (i : ℕ) hdegX)
  have h2 : ((1 - C (T⁻¹) * X : ℝ[X]) ^ (m - (i : ℕ))).natDegree ≤ m - (i : ℕ) :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (m - (i : ℕ)) hdegSub)
  have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
  have h0 : (C (u (bernsteinNode hT m i) * (m.choose (i : ℕ) : ℝ)) : ℝ[X]).natDegree = 0 :=
    natDegree_C _
  calc
    (C (u (bernsteinNode hT m i) * (m.choose (i : ℕ) : ℝ)) *
        (C (T⁻¹) * X) ^ (i : ℕ) * (1 - C (T⁻¹) * X) ^ (m - (i : ℕ))).natDegree
      ≤ (C (u (bernsteinNode hT m i) * (m.choose (i : ℕ) : ℝ)) *
          (C (T⁻¹) * X) ^ (i : ℕ)).natDegree +
          ((1 - C (T⁻¹) * X) ^ (m - (i : ℕ))).natDegree := natDegree_mul_le
    _ ≤ ((C (u (bernsteinNode hT m i) * (m.choose (i : ℕ) : ℝ))).natDegree +
          ((C (T⁻¹) * X) ^ (i : ℕ)).natDegree) + (m - (i : ℕ)) :=
        Nat.add_le_add natDegree_mul_le h2
    _ ≤ m := by omega

/-- Evaluating the polynomial $\mathsf{S}^*_k(\mathsf{S}_k u)$ at any $t \in \mathbb{R}$
recovers the degree-$(k - 1)$ Bernstein polynomial $B_{k-1}(u, t)$. -/
theorem SStarPolyFun_SMap_eq_bernsteinPolyFun {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) (t : ℝ) :
    SStarPolyFun k (SMap hT k u) t = bernsteinPolyFun hT (k - 1) u t := by
  simp only [SStarPolyFun_def, SMap_apply]
  let p : ℝ[X] := bernsteinPoly hT (k - 1) u
  have hp_eval : bernsteinPolyFun hT (k - 1) u = fun x ↦ p.eval x :=
    funext fun x ↦ (bernsteinPoly_eval hT (k - 1) u x).symm
  have hdeg : p.natDegree < k :=
    Nat.lt_of_le_of_lt (bernsteinPoly_natDegree_le hT (k - 1) u) (by omega)
  rw [hp_eval]
  have hterm : ∀ ℓ : Fin k,
      iteratedDeriv (ℓ : ℕ) (fun x ↦ p.eval x) 0 * t ^ (ℓ : ℕ) /
        ((ℓ : ℕ).factorial : ℝ) = p.coeff (ℓ : ℕ) * t ^ (ℓ : ℕ) := by
    intro ℓ
    rw [Polynomial.iteratedDeriv_eval_zero]
    have hfac : ((ℓ : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun ℓ ↦ p.coeff ℓ * t ^ ℓ)]
  exact (Polynomial.eval_eq_sum_range' hdeg t).symm

/-- Composing the sample-reconstruction map $\mathsf{S}^*_k$ with the derivative-evaluation map
$\mathsf{S}_k$ recovers the degree-$(k - 1)$ Bernstein operator $B_{k-1}$. -/
theorem SStarMap_comp_SMap_eq_bernsteinOp {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    SStarMap T k (SMap hT k u) = bernsteinOp hT (k - 1) u := by
  ext t
  rw [SStarMap_apply, bernsteinOp_apply]
  exact SStarPolyFun_SMap_eq_bernsteinPolyFun hT hk u t.1

/-! ### Basic Properties of the Bernstein Operator on $[0, T]$ -/

private lemma bernsteinPolyFun_eq_sum_binomW {T : ℝ} (hT : 0 < T) (m : ℕ)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) (t : ℝ) :
    bernsteinPolyFun hT m u t =
      ∑ i : Fin (m + 1), binomW m (i : ℕ) (t / T) * u (bernsteinNode hT m i) := by
  rw [bernsteinPolyFun_def]
  exact sum_congr rfl fun _ _ ↦ by unfold binomW; ring

/-- The Bernstein operator fixes every constant function on $[0, T]$. -/
theorem bernsteinOp_const {T : ℝ} (hT : 0 < T) (m : ℕ) (c : ℝ) :
    bernsteinOp hT m (ContinuousMap.const _ c) = ContinuousMap.const _ c := by
  ext t
  rw [bernsteinOp_apply, bernsteinPolyFun_eq_sum_binomW]
  simp only [ContinuousMap.const_apply, ← sum_mul, sum_binomW_fin, one_mul]

/-- The Bernstein operator is a contraction with respect to the uniform norm on $[0, T]$. -/
theorem norm_bernsteinOp_le {T : ℝ} (hT : 0 < T) (m : ℕ) (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    ‖bernsteinOp hT m u‖ ≤ ‖u‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun t ↦ ?_
  rw [bernsteinOp_apply, bernsteinPolyFun_eq_sum_binomW, Real.norm_eq_abs]
  have hx0 : 0 ≤ (t : ℝ) / T := div_nonneg t.2.1 hT.le
  have hx1 : (t : ℝ) / T ≤ 1 := (div_le_one hT).mpr t.2.2
  calc
    |∑ i : Fin (m + 1), binomW m (i : ℕ) ((t : ℝ) / T) * u (bernsteinNode hT m i)|
      ≤ ∑ i : Fin (m + 1), |binomW m (i : ℕ) ((t : ℝ) / T) * u (bernsteinNode hT m i)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (m + 1), binomW m (i : ℕ) ((t : ℝ) / T) * ‖u‖ := by
        refine sum_le_sum fun i _ ↦ ?_
        have hw := binomW_nonneg m (i : ℕ) hx0 hx1
        rw [abs_mul, abs_of_nonneg hw]
        have hu : |u (bernsteinNode hT m i)| ≤ ‖u‖ := by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u (bernsteinNode hT m i)
        exact mul_le_mul_of_nonneg_left hu hw
    _ = ‖u‖ := by rw [← sum_mul, sum_binomW_fin, one_mul]

/-! ### Private Modulus-of-Continuity Helpers on $[0, T]$ -/

private lemma modulusOfContinuity_eq_on_Icc {T : ℝ} (u : C(Set.Icc (0 : ℝ) T, ℝ)) (δ : ℝ) :
    Metric.modulusOfContinuity u δ =
      Metric.modulusOfContinuityOn
        (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) T then u ⟨x, hx⟩ else 0)
        (Set.Icc (0 : ℝ) T) δ := by
  have heq : (fun x : Set.Icc (0 : ℝ) T ↦
      if hx : (x : ℝ) ∈ Set.Icc (0 : ℝ) T then u ⟨x, hx⟩ else 0) = u := by
    ext x; simp [x.2]
  simpa [heq] using Metric.modulusOfContinuity_comp_subtype
    (g := fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) T then u ⟨x, hx⟩ else 0)
    (Set.Icc (0 : ℝ) T) δ

private lemma isBounded_ext_Icc {T : ℝ} (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    Bornology.IsBounded
      ((fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) T then u ⟨x, hx⟩ else 0) ''
        Set.Icc (0 : ℝ) T) := by
  have himg : (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) T then u ⟨x, hx⟩ else 0) ''
      Set.Icc (0 : ℝ) T = Set.range u := by
    ext y
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, by simpa [hx] using h⟩,
      fun ⟨x, h⟩ ↦ ⟨x.1, x.2, by simpa [x.2] using h⟩⟩
  rw [himg]
  exact (isCompact_range u.continuous).isBounded

private lemma abs_sub_le_modulusOfContinuity {T : ℝ} (u : C(Set.Icc (0 : ℝ) T, ℝ))
    (x y : Set.Icc (0 : ℝ) T) {δ : ℝ} (hxy : |(x : ℝ) - (y : ℝ)| ≤ δ) :
    |u x - u y| ≤ Metric.modulusOfContinuity u δ := by
  have hbdd : Bornology.IsBounded ((fun z : Set.Icc (0 : ℝ) T ↦ u z) '' Set.univ) := by
    rw [Set.image_univ]; exact (isCompact_range u.continuous).isBounded
  have hdist : dist x y ≤ δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hxy
  rw [Metric.modulusOfContinuity_apply]
  simpa [Real.norm_eq_abs] using
    Metric.norm_sub_le_modulusOfContinuityOn hbdd (Set.mem_univ x) (Set.mem_univ y) hdist

private lemma modulusOfContinuity_mul_le_one_add {T : ℝ} (u : C(Set.Icc (0 : ℝ) T, ℝ))
    {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) :
    Metric.modulusOfContinuity u (lam * δ) ≤ (1 + lam) * Metric.modulusOfContinuity u δ := by
  rw [modulusOfContinuity_eq_on_Icc, modulusOfContinuity_eq_on_Icc]
  exact Metric.modulusOfContinuityOn_mul_le_one_add (convex_Icc 0 T) (isBounded_ext_Icc u) hlam hδ

private lemma abs_sub_le_one_add_sq_div_sq_mul_modulusOfContinuity {T : ℝ}
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) (x y : Set.Icc (0 : ℝ) T) {δ : ℝ} (hδ : 0 < δ) :
    |u x - u y| ≤ (1 + ((x : ℝ) - (y : ℝ)) ^ 2 / δ ^ 2) * Metric.modulusOfContinuity u δ := by
  rw [modulusOfContinuity_eq_on_Icc]
  have h := Metric.norm_sub_le_one_add_sq_div_sq_mul_modulusOfContinuityOn
    (convex_Icc 0 T) (isBounded_ext_Icc u) x.2 y.2 hδ
  simpa [x.2, y.2, Real.norm_eq_abs, sq_abs] using h

private lemma modulusOfContinuity_mono_self {T : ℝ} (u : C(Set.Icc (0 : ℝ) T, ℝ))
    {δ₁ δ₂ : ℝ} (h1 : 0 ≤ δ₁) (h2 : 0 ≤ δ₂) (hle : δ₁ ≤ δ₂) :
    Metric.modulusOfContinuity u δ₁ ≤ Metric.modulusOfContinuity u δ₂ := by
  have h := hasModulusOfContinuity_self u
  rw [hasModulusOfContinuity_def, isModulusOfContinuity_def] at h
  exact h.1.1 h1 h2 hle

/-! ### Modulus of Continuity and Uniform Error of Bernstein Operators -/

private lemma abs_bernsteinPolyFun_sub_le {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) (s t : Set.Icc (0 : ℝ) T) (hst : (s : ℝ) < (t : ℝ)) :
    |bernsteinPolyFun hT k u t - bernsteinPolyFun hT k u s| ≤
      2 * Metric.modulusOfContinuity u ((t : ℝ) - (s : ℝ)) := by
  have hk0 : k ≠ 0 := by omega
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let p : ℝ := (s : ℝ) / T
  let r : ℝ := ((t : ℝ) - (s : ℝ)) / T
  let q : ℝ := 1 - (t : ℝ) / T
  have hp0 : 0 ≤ p := div_nonneg s.2.1 hT.le
  have hr0 : 0 < r := div_pos (sub_pos.mpr hst) hT
  have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one hT).mpr t.2.2)
  have hpr : p + r = (t : ℝ) / T := by dsimp [p, r]; ring
  have hrq : r + q = 1 - p := by dsimp [p, r, q]; ring
  have hpq : p + q = 1 - r := by dsimp [p, r, q]; ring
  let node : ℕ → Set.Icc (0 : ℝ) T := fun i ↦
    if hi : i < k + 1 then bernsteinNode hT k ⟨i, hi⟩ else ⟨0, le_rfl, hT.le⟩
  have hw_nonneg : ∀ i j, 0 ≤ trinomW k i j p r q := fun i j ↦ by unfold trinomW; positivity
  have hB_eq : ∀ z : Set.Icc (0 : ℝ) T, bernsteinPolyFun hT k u z =
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((z : ℝ) / T) ^ i *
        (1 - (z : ℝ) / T) ^ (k - i) * u (node i) := by
    intro z
    rw [bernsteinPolyFun_eq_sum_binomW]
    have hcongr : ∑ i : Fin (k + 1), binomW k (i : ℕ) ((z : ℝ) / T) * u (bernsteinNode hT k i) =
      ∑ i : Fin (k + 1), binomW k (i : ℕ) ((z : ℝ) / T) * u (node (i : ℕ)) :=
      sum_congr rfl fun i _ ↦ by simp only [node, i.isLt, ↓reduceDIte, Fin.eta]
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun i ↦ binomW k i ((z : ℝ) / T) * u (node i))]; rfl
  have hBs : bernsteinPolyFun hT k u s =
      ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i), trinomW k i j p r q * u (node i) := by
    rw [sum_trinomial_fst (f := fun i ↦ u (node i)), hrq, hB_eq s]
  have hBt : bernsteinPolyFun hT k u t =
      ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i), trinomW k i j p r q * u (node (i + j)) := by
    rw [sum_trinomial_add (g := fun m ↦ u (node m)), hpr, hB_eq t]
  have hsum_w : ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i), trinomW k i j p r q = 1 := by
    have h1 := sum_trinomial_fst k p r q (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at h1; rw [h1, hrq]; exact sum_binomW k p
  have hsum_wj : ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i), trinomW k i j p r q * (j : ℝ) =
      (k : ℝ) * r := by rw [sum_trinomial_snd, hpq]; exact sum_binomW_mul_id k r
  have hdiff : bernsteinPolyFun hT k u t - bernsteinPolyFun hT k u s =
      ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i),
        trinomW k i j p r q * (u (node (i + j)) - u (node i)) := by
    rw [hBt, hBs, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hdiff]
  have hδpos : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
  calc
    |∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i),
        trinomW k i j p r q * (u (node (i + j)) - u (node i))|
      ≤ ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i),
          trinomW k i j p r q * ((1 + (j : ℝ) / ((k : ℝ) * r)) *
            Metric.modulusOfContinuity u ((t : ℝ) - (s : ℝ))) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_))
        have hi' : i < k + 1 := mem_range.mp hi
        have hij' : i + j < k + 1 := by have := mem_range.mp hj; omega
        rw [abs_mul, abs_of_nonneg (hw_nonneg i j)]
        refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg i j)
        have hdist : |(node (i + j) : ℝ) - (node i : ℝ)| ≤
            ((j : ℝ) / ((k : ℝ) * r)) * ((t : ℝ) - (s : ℝ)) := by
          simp only [node, hi', hij', ↓reduceDIte, bernsteinNode_val_of_pos hT hk0]
          rw [show (((i + j : ℕ) : ℝ) * T / (k : ℝ)) - ((i : ℝ) * T / (k : ℝ)) =
            (j : ℝ) * T / (k : ℝ) by push_cast; ring, abs_of_nonneg (by positivity)]
          apply le_of_eq; dsimp [r]; field_simp [(mul_pos hkpos hr0).ne', hT.ne', hδpos.ne']
        exact (abs_sub_le_modulusOfContinuity u (node (i + j)) (node i) hdist).trans
          (modulusOfContinuity_mul_le_one_add u (by positivity) hδpos)
    _ = ((∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i), trinomW k i j p r q) +
          (∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i), trinomW k i j p r q * (j : ℝ)) /
            ((k : ℝ) * r)) * Metric.modulusOfContinuity u ((t : ℝ) - (s : ℝ)) := by
        rw [add_mul, sum_mul, sum_div, sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ ↦ by
          rw [sum_mul, sum_div, sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    _ = 2 * Metric.modulusOfContinuity u ((t : ℝ) - (s : ℝ)) := by
        rw [hsum_w, hsum_wj, div_self (mul_pos hkpos hr0).ne']; ring

/-- Any modulus of continuity $\omega$ for $u \in C([0, T])$ yields the modulus $2 \omega$ for
the Bernstein approximant $B_k u$ whenever $k \ge 1$. -/
theorem bernsteinOp_modulusOfContinuity_le {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) {ω : ℝ → ℝ} (hω : HasModulusOfContinuity u ω) :
    HasModulusOfContinuity (bernsteinOp hT k u) (fun δ ↦ 2 * ω δ) := by
  rw [hasModulusOfContinuity_def] at hω ⊢
  have hω1 := hω.1
  rw [isModulusOfContinuity_def] at hω1 ⊢
  refine ⟨⟨fun a ha b hb hab ↦ mul_le_mul_of_nonneg_left (hω1.1 ha hb hab) (by norm_num),
    by simp [hω1.2.1], by simpa using hω1.2.2.const_mul 2⟩, ?_⟩
  intro δ hδ
  have hbdd : Bornology.IsBounded
      ((fun x : Set.Icc (0 : ℝ) T ↦ bernsteinOp hT k u x) '' Set.univ) := by
    rw [Set.image_univ]; exact (isCompact_range (bernsteinOp hT k u).continuous).isBounded
  have h2ω : 0 ≤ 2 * ω δ := mul_nonneg (by norm_num) (hω.1.nonneg hδ)
  rw [Metric.modulusOfContinuity_apply, Metric.modulusOfContinuityOn_le_iff hbdd h2ω,
    max_eq_right hδ]
  intro x _ y _ hxy
  have hxy' : |(x : ℝ) - (y : ℝ)| ≤ δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hxy
  rw [Real.norm_eq_abs, bernsteinOp_apply, bernsteinOp_apply]
  rcases lt_trichotomy (x : ℝ) (y : ℝ) with hlt | heq | hgt
  · rw [abs_sub_comm]
    have hle : (y : ℝ) - (x : ℝ) ≤ δ := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hxy'; exact hxy'
    exact (abs_bernsteinPolyFun_sub_le hT hk u x y hlt).trans <|
      mul_le_mul_of_nonneg_left
        ((modulusOfContinuity_mono_self u (by linarith) hδ hle).trans (hω.2 δ hδ)) (by norm_num)
  · have : x = y := Subtype.ext heq; subst this; simpa using h2ω
  · have hle : (x : ℝ) - (y : ℝ) ≤ δ := by
      rw [abs_of_pos (sub_pos.mpr hgt)] at hxy'; exact hxy'
    exact (abs_bernsteinPolyFun_sub_le hT hk u y x hgt).trans <|
      mul_le_mul_of_nonneg_left
        ((modulusOfContinuity_mono_self u (by linarith) hδ hle).trans (hω.2 δ hδ)) (by norm_num)

/-- The degree-$k$ Bernstein approximant satisfies the quantitative uniform error bound
$\|u - B_k u\|_\infty \le 2 \omega(T / \sqrt{k})$ for every $k \ge 1$ and every modulus of
continuity $\omega$ of $u$. -/
theorem norm_sub_bernsteinOp_le {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) {ω : ℝ → ℝ} (hω : HasModulusOfContinuity u ω) :
    ‖u - bernsteinOp hT k u‖ ≤ 2 * ω (T / Real.sqrt k) := by
  rw [hasModulusOfContinuity_def] at hω
  have hk0 : k ≠ 0 := by omega
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := T / Real.sqrt k
  have hδ : 0 < δ := div_pos hT (Real.sqrt_pos.mpr hkpos)
  have hω_nonneg : 0 ≤ 2 * ω δ := mul_nonneg (by norm_num) (hω.1.nonneg hδ.le)
  refine (ContinuousMap.norm_le _ hω_nonneg).mpr fun t ↦ ?_
  rw [ContinuousMap.sub_apply, bernsteinOp_apply, Real.norm_eq_abs]
  let x : ℝ := (t : ℝ) / T
  have hx0 : 0 ≤ x := div_nonneg t.2.1 hT.le
  have hx1 : x ≤ 1 := (div_le_one hT).mpr t.2.2
  have hdiff : u t - bernsteinPolyFun hT k u t =
      ∑ i : Fin (k + 1), binomW k (i : ℕ) x * (u t - u (bernsteinNode hT k i)) := by
    rw [bernsteinPolyFun_eq_sum_binomW]
    have h1 : u t = ∑ i : Fin (k + 1), binomW k (i : ℕ) x * u t := by
      rw [← sum_mul, sum_binomW_fin, one_mul]
    nth_rw 1 [h1]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by dsimp [x]; ring
  rw [hdiff]
  have hvar : ∑ i : Fin (k + 1), binomW k (i : ℕ) x * ((t : ℝ) - (bernsteinNode hT k i : ℝ)) ^ 2 =
      T ^ 2 * x * (1 - x) / (k : ℝ) := by
    have hterm : ∀ i : Fin (k + 1),
        binomW k (i : ℕ) x * ((t : ℝ) - (bernsteinNode hT k i : ℝ)) ^ 2 =
        (T / (k : ℝ)) ^ 2 * (binomW k (i : ℕ) x * ((i : ℝ) - (k : ℝ) * x) ^ 2) := by
      intro i; rw [bernsteinNode_val_of_pos hT hk0]; dsimp [x]
      field_simp [hT.ne', hkpos.ne']; ring
    simp_rw [hterm]
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ binomW k i x * ((i : ℝ) - (k : ℝ) * x) ^ 2),
      sum_binomW_central_sq]
    field_simp [hkpos.ne']
  have hδsq : δ ^ 2 = T ^ 2 / (k : ℝ) := by dsimp [δ]; rw [div_pow, Real.sq_sqrt hkpos.le]
  calc
    |∑ i : Fin (k + 1), binomW k (i : ℕ) x * (u t - u (bernsteinNode hT k i))|
      ≤ ∑ i : Fin (k + 1), binomW k (i : ℕ) x *
          ((1 + ((t : ℝ) - (bernsteinNode hT k i : ℝ)) ^ 2 / δ ^ 2) *
            Metric.modulusOfContinuity u δ) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
        have hw := binomW_nonneg k (i : ℕ) hx0 hx1
        rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left
          (abs_sub_le_one_add_sq_div_sq_mul_modulusOfContinuity u t (bernsteinNode hT k i) hδ) hw
    _ = ((∑ i : Fin (k + 1), binomW k (i : ℕ) x) +
          (∑ i : Fin (k + 1), binomW k (i : ℕ) x *
            ((t : ℝ) - (bernsteinNode hT k i : ℝ)) ^ 2) / δ ^ 2) *
          Metric.modulusOfContinuity u δ := by
        rw [add_mul, sum_mul, sum_div, sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ = (1 + x * (1 - x)) * Metric.modulusOfContinuity u δ := by
        rw [sum_binomW_fin, hvar, hδsq]; congr 1; field_simp [hT.ne', hkpos.ne']
    _ ≤ 2 * Metric.modulusOfContinuity u δ := by
        refine mul_le_mul_of_nonneg_right ?_ (Metric.modulusOfContinuity_nonneg u δ); nlinarith
    _ ≤ 2 * ω δ := mul_le_mul_of_nonneg_left (hω.2 δ hδ.le) (by norm_num)

/-! ### Projection Error Estimate for Lipschitz Input/Output Maps -/

/-- A Lipschitz input-output map $\mathsf{G}$ is approximated by
$\mathsf{S}^*_{k+1} \circ \mathsf{S}_{k+1} \circ \mathsf{G} \circ \mathsf{S}^*_k \circ
\mathsf{S}_k$ with error controlled by $\|\mathsf{G}\|_{\mathrm{Lip}}$ and the moduli of
continuity of $u$ and $\mathsf{G}(B_{k-1} u)$. -/
theorem lemma_SS_apx {T : ℝ} (hT : 0 < T)
    {G : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hG : IsLipschitzIO G) {k : ℕ} (hk : 2 ≤ k) (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    ‖G u - SStarMap T (k + 1) (SMap hT (k + 1) (G (SStarMap T k (SMap hT k u))))‖ ≤
      2 * lipNorm G * Metric.modulusOfContinuity u (2 * T / Real.sqrt k) +
        2 * Metric.modulusOfContinuity (G (bernsteinOp hT (k - 1) u)) (T / Real.sqrt k) := by
  have hk1 : 1 ≤ k := by omega
  have hk1' : 1 ≤ k - 1 := by omega
  rw [SStarMap_comp_SMap_eq_bernsteinOp hT hk1 u,
    SStarMap_comp_SMap_eq_bernsteinOp hT (by omega : 1 ≤ k + 1) (G (bernsteinOp hT (k - 1) u))]
  simp only [Nat.add_sub_cancel]
  set v : C(Set.Icc (0 : ℝ) T, ℝ) := bernsteinOp hT (k - 1) u
  have htri : ‖G u - bernsteinOp hT k (G v)‖ ≤ ‖G u - G v‖ + ‖G v - bernsteinOp hT k (G v)‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h1 : ‖G u - G v‖ ≤
      2 * lipNorm G * Metric.modulusOfContinuity u (2 * T / Real.sqrt k) := by
    have hbu := norm_sub_bernsteinOp_le hT hk1' u (hasModulusOfContinuity_self u)
    have harg : T / Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * T / Real.sqrt k := by
      have hkm1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hkm1) (Real.sqrt_pos.mpr hkpos)]
      have h4 : (k : ℝ) ≤ 4 * ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show k ≤ 4 * (k - 1) by omega)
      have hle : Real.sqrt k ≤ 2 * Real.sqrt ((k - 1 : ℕ) : ℝ) := by
        calc
          Real.sqrt k ≤ Real.sqrt (4 * ((k - 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt h4
          _ = 2 * Real.sqrt ((k - 1 : ℕ) : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
      nlinarith
    have hmono := modulusOfContinuity_mono_self u (by positivity) (by positivity) harg
    calc
      ‖G u - G v‖ ≤ lipNorm G * ‖u - v‖ := hG.norm_sub_le u v
      _ ≤ lipNorm G * (2 * Metric.modulusOfContinuity u (T / Real.sqrt ((k - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hbu (lipNorm_nonneg G)
      _ ≤ lipNorm G * (2 * Metric.modulusOfContinuity u (2 * T / Real.sqrt k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by norm_num)) (lipNorm_nonneg G)
      _ = 2 * lipNorm G * Metric.modulusOfContinuity u (2 * T / Real.sqrt k) := by ring
  exact htri.trans (add_le_add h1
    (norm_sub_bernsteinOp_le hT hk1 (G v) (hasModulusOfContinuity_self (G v))))

/-! ### Separation Property for $\mathsf{S}_k$ and $\mathsf{S}^*_k$ -/

/-- Separation property for `SMap` and `SStarMap`: for every $T > 0$ and $k \ge 3$, the
composition $\mathsf{S}_k \circ \mathsf{S}^*_k$ is not the identity on $\mathbb{R}^k$ (on the
quadratic basis vector $a_\ell = \mathbf{1}_{\ell = 2}$, its first component equals
$T / (2 (k - 1)) > 0 \neq 0 = a_1$). Note that `arXiv:2011.09573v4` asserts
$\mathsf{S}^*_k \circ \mathsf{S}_k = B_{k-1}$ and does not assert
$\mathsf{S}_k \circ \mathsf{S}^*_k = \mathrm{id}$. -/
theorem refute_S_comp_SStar {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 3 ≤ k) :
    ¬ (∀ a : Fin k → ℝ, SMap hT k (SStarMap T k a) = a) := by
  intro hall
  let a : Fin k → ℝ := fun ℓ ↦ if (ℓ : ℕ) = 2 then 1 else 0
  have h1 : SMap hT k (SStarMap T k a) ⟨1, by omega⟩ = 0 := by
    simpa [a] using congrFun (hall a) ⟨1, by omega⟩
  have hSStar : ∀ x : Set.Icc (0 : ℝ) T, SStarMap T k a x = (x : ℝ) ^ 2 / 2 := by
    intro x
    rw [SStarMap_apply, SStarPolyFun_def, Finset.sum_eq_single (⟨2, by omega⟩ : Fin k)]
    · simp [a, Nat.factorial]
    · intro b _ hb
      have hne : (b : ℕ) ≠ 2 := fun h ↦ hb (Fin.ext h)
      simp [a, hne]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  set m : ℕ := k - 1
  have hm0 : m ≠ 0 := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let q : ℝ[X] := C (T / (2 * (m : ℝ))) * X + C (((m : ℝ) - 1) / (2 * (m : ℝ))) * X ^ 2
  have hB_eq : bernsteinPolyFun hT m (SStarMap T k a) = fun t ↦ q.eval t := by
    funext t
    rw [bernsteinPolyFun_eq_sum_binomW]
    have hterm : ∀ i : Fin (m + 1),
        binomW m (i : ℕ) (t / T) * SStarMap T k a (bernsteinNode hT m i) =
        (T ^ 2 / (2 * (m : ℝ) ^ 2)) * (binomW m (i : ℕ) (t / T) * (i : ℝ) ^ 2) := by
      intro i; rw [hSStar, bernsteinNode_val_of_pos hT hm0]; ring
    simp_rw [hterm]
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ binomW m i (t / T) * (i : ℝ) ^ 2),
      sum_binomW_mul_sq]
    simp only [q, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    field_simp [hT.ne', hmpos.ne']; ring
  have hval : SMap hT k (SStarMap T k a) ⟨1, by omega⟩ = T / (2 * (m : ℝ)) := by
    rw [SMap_apply]
    change iteratedDeriv 1 (bernsteinPolyFun hT m (SStarMap T k a)) 0 = T / (2 * (m : ℝ))
    rw [hB_eq, Polynomial.iteratedDeriv_eval_zero]
    simp only [q, Nat.factorial_one, Nat.cast_one, one_mul, coeff_add, coeff_C_mul_X,
      coeff_C_mul_X_pow]
    norm_num
  have hpos : 0 < T / (2 * (m : ℝ)) := by positivity
  linarith

end Papers.arxiv_2011_09573

end
