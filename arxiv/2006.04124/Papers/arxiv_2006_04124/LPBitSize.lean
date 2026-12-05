module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Dadush, Samarth Tiwari, "On the
   Complexity of Branching Proofs", arXiv:2006.04124 (v1), https://arxiv.org/abs/2006.04124.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_04124.Defs
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Bit-Size Bounds for Rational Linear Programs and Farkas Extreme Rays

This module formalizes Section 3.4 Lemma 3.7 and Remark 3.8 of
Dadush and Tiwari, *"On the Complexity of Branching Proofs"* (`arXiv:2006.04124v1`) under standard
Lean axioms:

- Combinatorial and determinant bit-complexity bounds: `factorial_le_two_pow_mul_pred`,
  `factorial_le_two_pow_sq`, `int_det_natAbs_le_factorial_mul_prod_intLinfNorm`, and
  row-wise denominator clearing for rational linear systems.
- Finite LP optimal value attainment and bit-size bound (`lp_max_ratBitSize_le`): for $n \ge 1$,
  $A \in \mathbb{Q}^{m \times n}$, $b \in \mathbb{Q}^m$, and $c \in \mathbb{Q}^n$, whenever
  $\{x \in \mathbb{R}^n : A x \le b\}$ is nonempty and $c \cdot x$ is bounded above, the real
  supremum is attained at a rational feasible point with objective value
  $\mathrm{opt} \in \mathbb{Q}$ satisfying
  `ratBitSize opt ≤ 4 * (matBitSize A + vecBitSize b + vecBitSize c)`.
- Sparse extreme-ray Farkas certificate bit-size bound (`exists_small_farkas_ray`): for $n \ge 1$,
  whenever $\lambda \ge 0$, $A^\top \lambda = 0$, $b \cdot \lambda < 0$ is feasible over
  $\mathbb{Q}$, there exists a rational Farkas ray $\lambda^*$ supported on at most $n + 1$ rows
  whose active bit-size is bounded purely in terms of the active rows of $A$ and whose full dense
  `vecBitSize` is at most `8 * n * matBitSize A` independent of `b`.

## Main declarations

- `factorial_le_two_pow_sq`, `int_det_natAbs_le_factorial_mul_prod_intLinfNorm`.
- `lp_max_ratBitSize_le`.
- `exists_small_farkas_ray`.

## Source correspondence

- `branching-arxiv.tex` (`arXiv:2006.04124v1`), Section 3.4 (lines 2289–2316):
  - Lemma 3.7 Part 1: `lp_max_ratBitSize_le`.
  - Lemma 3.7 Part 2 and Remark 3.8: `exists_small_farkas_ray`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2006_04124

/-! ### Factorial, Leibniz determinant, and denominator-clearing bounds -/

section DetAndDenominators

/-- Tight power-of-two upper bound $r! \le 2^{r(r - 1)}$ for all $r \in \mathbb{N}$. -/
lemma factorial_le_two_pow_mul_pred (r : ℕ) :
    r.factorial ≤ 2 ^ (r * (r - 1)) := by
  induction r with
  | zero => simp
  | succ k ih =>
      rcases k with _ | k'
      · simp
      · have hk1 : k' + 2 ≤ 2 ^ (k' + 1) := Nat.lt_two_pow_self
        have hexp : (k' + 1) + (k' + 1) * k' ≤ (k' + 2) * (k' + 1) := by
          nlinarith
        calc (k' + 2).factorial
            = (k' + 2) * (k' + 1).factorial := Nat.factorial_succ (k' + 1)
          _ ≤ 2 ^ (k' + 1) * 2 ^ ((k' + 1) * k') := Nat.mul_le_mul hk1 ih
          _ = 2 ^ ((k' + 1) + (k' + 1) * k') := (Nat.pow_add 2 _ _).symm
          _ ≤ 2 ^ ((k' + 2) * (k' + 1)) := Nat.pow_le_pow_right (by norm_num) hexp

/-- Power-of-two upper bound $r! \le 2^{r^2}$ for all $r \in \mathbb{N}$. -/
theorem factorial_le_two_pow_sq (r : ℕ) :
    r.factorial ≤ 2 ^ (r * r) :=
  (factorial_le_two_pow_mul_pred r).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left r (Nat.sub_le r 1)))

/-- Combined bound $r \cdot r! \le 2^{r^2}$ for all $r \in \mathbb{N}$. -/
lemma mul_factorial_le_two_pow_sq (r : ℕ) :
    r * r.factorial ≤ 2 ^ (r * r) := by
  rcases r with _ | k
  · simp
  · have hk : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
    have hexp : (k + 1) + (k + 1) * k = (k + 1) * (k + 1) := by ring
    calc (k + 1) * (k + 1).factorial
        ≤ 2 ^ (k + 1) * 2 ^ ((k + 1) * k) :=
          Nat.mul_le_mul hk (factorial_le_two_pow_mul_pred (k + 1))
      _ = 2 ^ ((k + 1) + (k + 1) * k) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ ((k + 1) * (k + 1)) := by rw [hexp]

private lemma natAbs_zsmul_perm_sign {r : ℕ} (σ : Equiv.Perm (Fin r)) (x : ℤ) :
    (Equiv.Perm.sign σ • x).natAbs = x.natAbs := by
  rw [Units.smul_def, smul_eq_mul, Int.natAbs_mul]
  have hs : ((Equiv.Perm.sign σ : ℤ)).natAbs = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hs, one_mul]

/-- Row-wise Leibniz determinant bound: if every entry in row $u$ of $M \in \mathbb{Z}^{r \times r}$
has absolute value at most $B_u$, then $|\det M| \le r! \prod_{u=1}^r B_u$. -/
lemma int_det_natAbs_le_factorial_mul_prod {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (B : Fin r → ℕ) (hB : ∀ u v : Fin r, (M u v).natAbs ≤ B u) :
    (M.det).natAbs ≤ r.factorial * ∏ u : Fin r, B u := by
  rw [Matrix.det_apply]
  have hsum : (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ u : Fin r, M (σ u) u).natAbs ≤
      ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ • ∏ u : Fin r, M (σ u) u).natAbs := by
    induction (Finset.univ : Finset (Equiv.Perm (Fin r))) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  refine hsum.trans ?_
  calc ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ • ∏ u : Fin r, M (σ u) u).natAbs
      ≤ ∑ _σ : Equiv.Perm (Fin r), ∏ u : Fin r, B u := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [natAbs_zsmul_perm_sign, Int.natAbs_prod]
          calc ∏ u : Fin r, (M (σ u) u).natAbs
              ≤ ∏ u : Fin r, B (σ u) := Finset.prod_le_prod fun u _ ↦ hB (σ u) u
            _ = ∏ u : Fin r, B u := Equiv.prod_comp σ B
    _ = r.factorial * ∏ u : Fin r, B u := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

/-- Leibniz determinant bound in terms of row $\ell_\infty$ norms `intLinfNorm`. -/
theorem int_det_natAbs_le_factorial_mul_prod_intLinfNorm {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℤ) :
    (M.det).natAbs ≤ r.factorial * ∏ u : Fin r, intLinfNorm (M u) :=
  int_det_natAbs_le_factorial_mul_prod M (fun u ↦ intLinfNorm (M u))
    (fun u v ↦ natAbs_le_intLinfNorm (M u) v)

/-- Strict row-wise determinant bound when $r \ge 1$ and every entry in row $u$ is strictly less
than $B_u$. -/
private lemma int_det_natAbs_lt_factorial_mul_prod {r : ℕ} (hr : 1 ≤ r)
    (M : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℕ)
    (hB : ∀ u v : Fin r, (M u v).natAbs < B u) :
    (M.det).natAbs < r.factorial * ∏ u : Fin r, B u := by
  have hB_pos : ∀ u : Fin r, 1 ≤ B u := fun u ↦ by
    have := hB u ⟨0, hr⟩
    omega
  have hle : (M.det).natAbs ≤ r.factorial * ∏ u : Fin r, (B u - 1) :=
    int_det_natAbs_le_factorial_mul_prod M (fun u ↦ B u - 1) fun u v ↦ by
      have := hB u v
      omega
  have hprod_lt : (∏ u : Fin r, (B u - 1)) < ∏ u : Fin r, B u := by
    let u₀ : Fin r := ⟨0, hr⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀),
      ← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ u₀)]
    have hlt₀ : B u₀ - 1 < B u₀ := by
      have := hB_pos u₀
      omega
    have hrest_pos : 0 < ∏ u ∈ Finset.univ.erase u₀, B u :=
      Finset.prod_pos fun u _ ↦ hB_pos u
    have hrest_le : (∏ u ∈ Finset.univ.erase u₀, (B u - 1)) ≤
        ∏ u ∈ Finset.univ.erase u₀, B u :=
      Finset.prod_le_prod fun u _ ↦ Nat.sub_le (B u) 1
    calc (B u₀ - 1) * ∏ u ∈ Finset.univ.erase u₀, (B u - 1)
        ≤ (B u₀ - 1) * ∏ u ∈ Finset.univ.erase u₀, B u := Nat.mul_le_mul_left _ hrest_le
      _ < B u₀ * ∏ u ∈ Finset.univ.erase u₀, B u := Nat.mul_lt_mul_of_pos_right hlt₀ hrest_pos
  exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_left hprod_lt (Nat.factorial_pos r))

/-- Reduced numerator and denominator of $P / Q \in \mathbb{Q}$ ($Q \ne 0$) are bounded in
magnitude by $|P|$ and $|Q|$. -/
private lemma rat_num_den_le_of_eq_div {q : ℚ} {P Q : ℤ} (hQ : Q ≠ 0)
    (hq : q = (P : ℚ) / (Q : ℚ)) :
    q.num.natAbs ≤ P.natAbs ∧ q.den ≤ Q.natAbs := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hQ_cast : (Q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hQ
  have hcross_rat : (q.num : ℚ) * (Q : ℚ) = (P : ℚ) * (q.den : ℚ) := by
    have hdiv : (q.num : ℚ) / (q.den : ℚ) = (P : ℚ) / (Q : ℚ) := by
      rwa [Rat.num_div_den]
    exact (div_eq_div_iff hden_ne hQ_cast).mp hdiv
  have hcross_int : q.num * (Q : ℤ) = P * (q.den : ℤ) := by
    exact_mod_cast hcross_rat
  have hcross_nat : q.num.natAbs * Q.natAbs = P.natAbs * q.den := by
    have := congrArg Int.natAbs hcross_int
    simpa [Int.natAbs_mul] using this
  have hdvd_den : q.den ∣ Q.natAbs := by
    refine q.reduced.symm.dvd_of_dvd_mul_left ?_
    exact ⟨P.natAbs, hcross_nat.trans (Nat.mul_comm _ _)⟩
  have hQ_pos : 0 < Q.natAbs := Int.natAbs_pos.mpr hQ
  have hden_le : q.den ≤ Q.natAbs := Nat.le_of_dvd hQ_pos hdvd_den
  have hnum_le : q.num.natAbs ≤ P.natAbs := by
    rcases eq_or_ne P 0 with rfl | hP
    · simp [hq]
    · have hdvd_num : q.num.natAbs ∣ P.natAbs := by
        refine q.reduced.dvd_of_dvd_mul_right ?_
        exact ⟨Q.natAbs, hcross_nat.symm⟩
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hP) hdvd_num
  exact ⟨hnum_le, hden_le⟩

private def rowDenProd {r : ℕ} (v : Fin r → ℚ) : ℕ :=
  ∏ k : Fin r, (v k).den

private lemma rowDenProd_pos {r : ℕ} (v : Fin r → ℚ) : 0 < rowDenProd v :=
  Finset.prod_pos fun k _ ↦ (v k).pos

private def rowCleared {r : ℕ} (v : Fin r → ℚ) : Fin r → ℤ :=
  fun k ↦ (v k).num * ∏ k' ∈ Finset.univ.erase k, ((v k').den : ℤ)

private lemma rowCleared_cast_eq {r : ℕ} (v : Fin r → ℚ) (k : Fin r) :
    (rowCleared v k : ℚ) = (rowDenProd v : ℚ) * v k := by
  have hprod : (rowDenProd v : ℚ) =
      (∏ k' ∈ Finset.univ.erase k, ((v k').den : ℚ)) * ((v k).den : ℚ) := by
    simp only [rowDenProd, Nat.cast_prod]
    exact (Finset.prod_erase_mul Finset.univ (fun k' ↦ ((v k').den : ℚ)) (Finset.mem_univ k)).symm
  have hbn : v k * ((v k).den : ℚ) = ((v k).num : ℚ) := Rat.mul_den_eq_num (v k)
  simp only [rowCleared, Int.cast_mul, Int.cast_prod, Int.cast_natCast, hprod]
  linear_combination -(∏ k' ∈ Finset.univ.erase k, ((v k').den : ℚ)) * hbn

private lemma rowDenProd_le_two_pow {r : ℕ} (v : Fin r → ℚ) :
    rowDenProd v ≤ 2 ^ (∑ k : Fin r, (ratBitSize (v k) - 1)) := by
  calc rowDenProd v
      = ∏ k : Fin r, (v k).den := rfl
    _ ≤ ∏ k : Fin r, 2 ^ (ratBitSize (v k) - 1) := by
        refine Finset.prod_le_prod fun k _ ↦ ?_
        have hlt := den_lt_two_pow (v k)
        have hexp : (v k).den.size ≤ ratBitSize (v k) - 1 := by
          rw [ratBitSize_def]
          omega
        exact hlt.le.trans (Nat.pow_le_pow_right (by norm_num) hexp)
    _ = 2 ^ (∑ k : Fin r, (ratBitSize (v k) - 1)) := by rw [Finset.prod_pow_eq_pow_sum]

private lemma rowDenProd_lt_two_pow {r : ℕ} (hr : 1 ≤ r) (v : Fin r → ℚ) :
    rowDenProd v < 2 ^ (∑ k : Fin r, (ratBitSize (v k) - 1)) := by
  let k₀ : Fin r := ⟨0, hr⟩
  rw [rowDenProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), Nat.pow_add]
  have hlt₀ : (v k₀).den < 2 ^ (ratBitSize (v k₀) - 1) := by
    refine (den_lt_two_pow (v k₀)).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [ratBitSize_def]
    omega
  have hrest_le : (∏ k ∈ Finset.univ.erase k₀, (v k).den) ≤
      2 ^ (∑ k ∈ Finset.univ.erase k₀, (ratBitSize (v k) - 1)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun k _ ↦ (den_lt_two_pow (v k)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by rw [ratBitSize_def]; omega))
  have hpow_pos : 0 < 2 ^ (∑ k ∈ Finset.univ.erase k₀, (ratBitSize (v k) - 1)) := by positivity
  calc (v k₀).den * ∏ k ∈ Finset.univ.erase k₀, (v k).den
      ≤ (v k₀).den * 2 ^ (∑ k ∈ Finset.univ.erase k₀, (ratBitSize (v k) - 1)) :=
        Nat.mul_le_mul_left _ hrest_le
    _ < 2 ^ (ratBitSize (v k₀) - 1) * 2 ^ (∑ k ∈ Finset.univ.erase k₀, (ratBitSize (v k) - 1)) :=
        Nat.mul_lt_mul_of_pos_right hlt₀ hpow_pos

private lemma rowCleared_natAbs_lt_two_pow {r : ℕ} (v : Fin r → ℚ) (k : Fin r) :
    (rowCleared v k).natAbs < 2 ^ (∑ k' : Fin r, (ratBitSize (v k') - 1)) := by
  rw [rowCleared, Int.natAbs_mul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    Nat.pow_add]
  have hnum : (v k).num.natAbs < 2 ^ (ratBitSize (v k) - 1) := by
    refine (natAbs_num_lt_two_pow (v k)).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [ratBitSize_def]
    omega
  have hprod_eq : (∏ k' ∈ Finset.univ.erase k, ((v k').den : ℤ)).natAbs =
      ∏ k' ∈ Finset.univ.erase k, (v k').den := by
    rw [Int.natAbs_prod]
    exact Finset.prod_congr rfl fun k' _ ↦ Int.natAbs_natCast _
  rw [hprod_eq]
  have hrest : (∏ k' ∈ Finset.univ.erase k, (v k').den) ≤
      2 ^ (∑ k' ∈ Finset.univ.erase k, (ratBitSize (v k') - 1)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun k' _ ↦
      (den_lt_two_pow (v k')).le.trans
        (Nat.pow_le_pow_right (by norm_num) (by rw [ratBitSize_def]; omega))
  have hpow_pos : 0 < 2 ^ (∑ k' ∈ Finset.univ.erase k, (ratBitSize (v k') - 1)) := by positivity
  calc (v k).num.natAbs * ∏ k' ∈ Finset.univ.erase k, (v k').den
      ≤ (v k).num.natAbs * 2 ^ (∑ k' ∈ Finset.univ.erase k, (ratBitSize (v k') - 1)) :=
        Nat.mul_le_mul_left _ hrest
    _ < 2 ^ (ratBitSize (v k) - 1) * 2 ^ (∑ k' ∈ Finset.univ.erase k, (ratBitSize (v k') - 1)) :=
        Nat.mul_lt_mul_of_pos_right hnum hpow_pos

end DetAndDenominators

/-! ### Part 1: Bit-size of finite rational LP optima -/

section LPOptimumBitSize

/-- Basic optimal vertex extraction for full-column-rank rational LPs: if
$B \in \mathbb{Q}^{m \times r}$ has trivial kernel and $y_0 \in \mathbb{Q}^r$ maximizes
$c' \cdot y$ over $\{y : B y \le b\}$, then there exist $y^* \in \mathbb{Q}^r$ and a row embedding
$S : \mathrm{Fin}\, r \hookrightarrow \mathrm{Fin}\, m$ with $(B_S) y^* = b_S$, $\det(B_S) \ne 0$,
$B y^* \le b$, and $c' \cdot y^* = c' \cdot y_0$. -/
private lemma exists_basic_optimal_of_injective {m r : ℕ}
    (B : Matrix (Fin m) (Fin r) ℚ) (b : Fin m → ℚ) (c' : Fin r → ℚ)
    (hinj : Function.Injective B.mulVec)
    (y₀ : Fin r → ℚ) (hy₀_feas : B *ᵥ y₀ ≤ b)
    (hy₀_opt : ∀ y : Fin r → ℚ, B *ᵥ y ≤ b → c' ⬝ᵥ y ≤ c' ⬝ᵥ y₀) :
    ∃ (S : Fin r ↪ Fin m) (yStar : Fin r → ℚ),
      B *ᵥ yStar ≤ b ∧ c' ⬝ᵥ yStar = c' ⬝ᵥ y₀ ∧
        (B.submatrix S id) *ᵥ yStar = (b ∘ S) ∧
        IsUnit (B.submatrix S id).det := by
  classical
  suffices hstep : ∀ k : ℕ, k ≤ r →
      ∃ (S : Fin k ↪ Fin m) (y : Fin r → ℚ),
        B *ᵥ y ≤ b ∧ c' ⬝ᵥ y = c' ⬝ᵥ y₀ ∧
          (∀ u : Fin k, (B *ᵥ y) (S u) = b (S u)) ∧
          LinearIndependent ℚ (fun u : Fin k ↦ B (S u)) by
    obtain ⟨S, yStar, hfeas, hobj, htight, hli⟩ := hstep r le_rfl
    refine ⟨S, yStar, hfeas, hobj, funext fun u ↦ ?_, ?_⟩
    · simpa [Matrix.mulVec, Matrix.submatrix] using htight u
    · let M_S : Matrix (Fin r) (Fin r) ℚ := B.submatrix S id
      have hli_row : LinearIndependent ℚ M_S.row := hli
      have hinj_vec : Function.Injective M_S.vecMul :=
        Matrix.vecMul_injective_iff.mpr hli_row
      have hunit_tr : IsUnit M_Sᵀ :=
        Matrix.mulVec_injective_iff_isUnit.mp fun u₁ u₂ h ↦
          hinj_vec (by simpa only [Matrix.mulVec_transpose] using h)
      have hdet_tr : IsUnit M_Sᵀ.det := (Matrix.isUnit_iff_isUnit_det M_Sᵀ).mp hunit_tr
      rwa [Matrix.det_transpose] at hdet_tr
  intro k hk
  induction k with
  | zero =>
      exact ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, y₀, hy₀_feas, rfl,
        fun u ↦ Fin.elim0 u, linearIndependent_empty_type⟩
  | succ k ih =>
      obtain ⟨S, y, hy_feas, hy_obj, hy_tight, hli⟩ := ih (Nat.le_of_succ_le hk)
      let φ : (Fin r → ℚ) →ₗ[ℚ] (Fin k → ℚ) := (B.submatrix S id).mulVecLin
      have hdim_lt : Module.finrank ℚ (Fin k → ℚ) < Module.finrank ℚ (Fin r → ℚ) := by
        simp only [Module.finrank_fin_fun]
        omega
      have hker_ne : LinearMap.ker φ ≠ ⊥ := by
        intro hbot
        have hinj_φ : Function.Injective φ := LinearMap.ker_eq_bot.mp hbot
        exact not_le_of_gt hdim_lt (LinearMap.finrank_le_finrank_of_injective hinj_φ)
      obtain ⟨d₀, hd₀_mem, hd₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hd₀_tight : ∀ u : Fin k, (B *ᵥ d₀) (S u) = 0 := fun u ↦ by
        have hu := congrFun hd₀_mem u
        simpa [φ, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.submatrix] using hu
      have hex_d : ∃ d : Fin r → ℚ,
          (∀ u : Fin k, (B *ᵥ d) (S u) = 0) ∧ 0 ≤ c' ⬝ᵥ d ∧ ∃ i : Fin m, 0 < (B *ᵥ d) i := by
        have hBd₀_ne : B *ᵥ d₀ ≠ 0 := fun h0 ↦ hd₀_ne (hinj (by simpa using h0))
        by_cases hc0 : c' ⬝ᵥ d₀ = 0
        · have hex_nz : ∃ i : Fin m, (B *ᵥ d₀) i ≠ 0 := Function.ne_iff.mp hBd₀_ne
          obtain ⟨i₀, hi₀⟩ := hex_nz
          rcases lt_or_gt_of_ne hi₀ with hneg | hpos
          · refine ⟨-d₀, fun u ↦ by simp [Matrix.mulVec_neg, hd₀_tight u],
              by simp [hc0], i₀, by simp [Matrix.mulVec_neg, hneg]⟩
          · exact ⟨d₀, hd₀_tight, hc0.ge, i₀, hpos⟩
        · let d₁ : Fin r → ℚ := if 0 < c' ⬝ᵥ d₀ then d₀ else -d₀
          have hd₁_pos : 0 < c' ⬝ᵥ d₁ := by
            dsimp only [d₁]
            split_ifs with h
            · exact h
            · have hlt : c' ⬝ᵥ d₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hc0
              simpa using neg_pos.mpr hlt
          have hd₁_tight : ∀ u : Fin k, (B *ᵥ d₁) (S u) = 0 := fun u ↦ by
            dsimp only [d₁]
            split_ifs <;> simp [Matrix.mulVec_neg, hd₀_tight u]
          refine ⟨d₁, hd₁_tight, hd₁_pos.le, ?_⟩
          by_contra! hle0
          have hfeas1 : B *ᵥ (y + d₁) ≤ b := fun i ↦ by
            rw [Matrix.mulVec_add, Pi.add_apply]
            linarith [hy_feas i, hle0 i]
          have hopt1 := hy₀_opt (y + d₁) hfeas1
          rw [dotProduct_add, hy_obj] at hopt1
          linarith
      obtain ⟨d, hd_tight, hcd_nonneg, i₀, hi₀_pos⟩ := hex_d
      let Ipos : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < (B *ᵥ d) i
      have hIpos_ne : Ipos.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_pos⟩⟩
      obtain ⟨i_min, hi_min_mem, hi_min_le⟩ :=
        Finset.exists_min_image Ipos (fun i ↦ (b i - (B *ᵥ y) i) / (B *ᵥ d) i) hIpos_ne
      have hBd_imin_pos : 0 < (B *ᵥ d) i_min := (Finset.mem_filter.mp hi_min_mem).2
      let t : ℚ := (b i_min - (B *ᵥ y) i_min) / (B *ᵥ d) i_min
      have ht_nonneg : 0 ≤ t :=
        div_nonneg (sub_nonneg.mpr (hy_feas i_min)) hBd_imin_pos.le
      let y' : Fin r → ℚ := y + t • d
      have hy'_feas : B *ᵥ y' ≤ b := fun i ↦ by
        simp only [y', Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        rcases le_or_gt ((B *ᵥ d) i) 0 with hle | hgt
        · have hmul : t * (B *ᵥ d) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nonneg hle
          linarith [hy_feas i]
        · have hi_mem : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
          have htle : t ≤ (b i - (B *ᵥ y) i) / (B *ᵥ d) i := hi_min_le i hi_mem
          have hmul : t * (B *ᵥ d) i ≤ b i - (B *ᵥ y) i := (le_div_iff₀ hgt).mp htle
          linarith
      have hy'_obj : c' ⬝ᵥ y' = c' ⬝ᵥ y₀ := by
        apply le_antisymm (hy₀_opt y' hy'_feas)
        simp only [y', dotProduct_add, dotProduct_smul, smul_eq_mul, hy_obj]
        have : 0 ≤ t * (c' ⬝ᵥ d) := mul_nonneg ht_nonneg hcd_nonneg
        linarith
      have himin_not_mem : ∀ u : Fin k, S u ≠ i_min := by
        intro u hEq
        have := hd_tight u
        rw [hEq] at this
        linarith
      let S' : Fin (k + 1) ↪ Fin m :=
        { toFun := Fin.snoc S i_min
          inj' := by
            intro u₁ u₂
            refine Fin.lastCases ?_ (fun v₁ ↦ ?_) u₁ <;>
              refine Fin.lastCases ?_ (fun v₂ ↦ ?_) u₂ <;>
              intro hEq
            · rfl
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
              exact False.elim (himin_not_mem v₂ hEq.symm)
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
              exact False.elim (himin_not_mem v₁ hEq)
            · simp only [Fin.snoc_castSucc] at hEq
              exact congrArg Fin.castSucc (S.injective hEq) }
      have hS'_last : S' (Fin.last k) = i_min :=
        Fin.snoc_last (α := fun _ ↦ Fin m) i_min S
      have hS'_cast : ∀ v : Fin k, S' v.castSucc = S v := fun v ↦
        Fin.snoc_castSucc (α := fun _ ↦ Fin m) i_min S v
      refine ⟨S', y', hy'_feas, hy'_obj, fun u ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun v ↦ ?_) u
        · rw [hS'_last]
          simp only [y', Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, t]
          rw [div_mul_cancel₀ _ hBd_imin_pos.ne']
          ring
        · rw [hS'_cast v]
          simp only [y', Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, hd_tight v, mul_zero, add_zero]
          exact hy_tight v
      · rw [Fintype.linearIndependent_iff]
        intro μ hμ u
        have hdot_d : (∑ v : Fin (k + 1), μ v • B (S' v)) ⬝ᵥ d = 0 := by
          rw [hμ, zero_dotProduct]
        rw [Fin.sum_univ_castSucc] at hdot_d
        have hcast_zero : (∑ v : Fin k, μ v.castSucc • B (S' v.castSucc)) ⬝ᵥ d = 0 := by
          rw [sum_dotProduct]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          rw [hS'_cast v, smul_dotProduct, smul_eq_mul]
          have hv : B (S v) ⬝ᵥ d = 0 := hd_tight v
          rw [hv, mul_zero]
        rw [add_dotProduct, hcast_zero, zero_add, hS'_last, smul_dotProduct, smul_eq_mul] at hdot_d
        have hBd_dot : B i_min ⬝ᵥ d = (B *ᵥ d) i_min := rfl
        rw [hBd_dot] at hdot_d
        have hμ_last : μ (Fin.last k) = 0 :=
          (mul_eq_zero.mp hdot_d).resolve_right hBd_imin_pos.ne'
        rw [Fin.sum_univ_castSucc, hμ_last, zero_smul, add_zero] at hμ
        have hμ_cast : ∀ v : Fin k, μ v.castSucc = 0 := by
          refine Fintype.linearIndependent_iff.mp hli (fun v ↦ μ v.castSucc) ?_
          simpa only [hS'_cast] using hμ
        exact Fin.lastCases hμ_last hμ_cast u

/-- Finite rational LP optimum bit-size bound: for $n \ge 1$, $A \in \mathbb{Q}^{m \times n}$,
$b \in \mathbb{Q}^m$, and $c \in \mathbb{Q}^n$, if $\{x \in \mathbb{R}^n : A x \le b\}$ is
nonempty and $c \cdot x$ is bounded above on it, then the real supremum is attained by a rational
feasible vector with objective value $\mathrm{opt} \in \mathbb{Q}$ satisfying
$\langle \mathrm{opt} \rangle \le 4 (\langle A \rangle + \langle b \rangle + \langle c \rangle)$. -/
theorem lp_max_ratBitSize_le {m n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : Fin n → ℚ)
    (hP_ne : {x : Fin n → ℝ | (A.map (Rat.cast : ℚ → ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ)}.Nonempty)
    (hbdd : BddAbove ((fun x : Fin n → ℝ ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ x) ''
      {x : Fin n → ℝ | (A.map (Rat.cast : ℚ → ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ)})) :
    ∃ opt : ℚ,
      (∃ x : Fin n → ℚ, A *ᵥ x ≤ b ∧ c ⬝ᵥ x = opt) ∧
      sSup ((fun x : Fin n → ℝ ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ x) ''
        {x : Fin n → ℝ | (A.map (Rat.cast : ℚ → ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ)}) = (opt : ℝ) ∧
      ratBitSize opt ≤ 4 * (matBitSize A + vecBitSize b + vecBitSize c) := by
  classical
  let A_R : Matrix (Fin m) (Fin n) ℝ := A.map (Rat.cast : ℚ → ℝ)
  let b_R : Fin m → ℝ := fun i ↦ (b i : ℝ)
  let c_R : Fin n → ℝ := fun j ↦ (c j : ℝ)
  have hfeas_rat : ∃ x : Fin n → ℚ, A *ᵥ x ≤ b := by
    rw [Matrix.exists_mulVec_le_iff_not_exists_dual]
    rintro ⟨w, hw_nonneg, hAw, hwb⟩
    obtain ⟨x_R, hx_R⟩ := hP_ne
    let w_R : Fin m → ℝ := fun i ↦ (w i : ℝ)
    have hw_R_b : w_R ⬝ᵥ b_R < 0 := by
      have hcast : w_R ⬝ᵥ b_R = ((w ⬝ᵥ b : ℚ) : ℝ) := by simp [w_R, b_R, dotProduct]
      rw [hcast]
      exact_mod_cast hwb
    have hw_R_Ax : w_R ⬝ᵥ (A_R *ᵥ x_R) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have htr : A_Rᵀ *ᵥ w_R = 0 := by
        ext j
        have hj := congrFun hAw j
        simpa [A_R, w_R, Matrix.mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) hj
      rw [htr, zero_dotProduct]
    have hle : w_R ⬝ᵥ (A_R *ᵥ x_R) ≤ w_R ⬝ᵥ b_R := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hx_R i) ((Rat.cast_nonneg (K := ℝ)).mpr (hw_nonneg i))
    linarith
  have hfeas_lp : ∃ x : Fin n → ℚ,
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-b) x := by
    obtain ⟨x₀, hx₀⟩ := hfeas_rat
    refine ⟨x₀, fun i ↦ ?_⟩
    simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hx₀ i
  have hbdd_lp : BddBelow (((-c) ⬝ᵥ ·) ''
      {x : Fin n → ℚ | LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-b) x}) := by
    obtain ⟨M_R, hM_R⟩ := hbdd
    obtain ⟨M_Q, hM_Q⟩ := exists_rat_gt M_R
    refine ⟨-M_Q, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx_le : A *ᵥ x ≤ b := fun i ↦ by
      have hi := hx i
      simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hi
    have hx_R_mem : (fun j ↦ (x j : ℝ)) ∈ {y : Fin n → ℝ | A_R *ᵥ y ≤ b_R} := fun i ↦ by
      have hi := hx_le i
      simpa [A_R, b_R, Matrix.mulVec, dotProduct] using (Rat.cast_le (K := ℝ)).mpr hi
    have hcx_le : c_R ⬝ᵥ (fun j ↦ (x j : ℝ)) ≤ M_R := hM_R ⟨_, hx_R_mem, rfl⟩
    have hcx_rat : ((c ⬝ᵥ x : ℚ) : ℝ) < (M_Q : ℝ) := by
      have heq : ((c ⬝ᵥ x : ℚ) : ℝ) = c_R ⬝ᵥ (fun j ↦ (x j : ℝ)) := by
        simp [c_R, dotProduct]
      linarith
    have hcx_q : c ⬝ᵥ x ≤ M_Q := (Rat.cast_lt (K := ℝ).mp hcx_rat).le
    simpa only [neg_dotProduct, neg_le_neg_iff] using hcx_q
  obtain ⟨x_opt, y_opt, hx_opt, hy_opt, hstrong⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow
      hfeas_lp hbdd_lp
  have hx_opt_feas : A *ᵥ x_opt ≤ b := fun i ↦ by
    have hi := hx_opt.isUnrestrictedIneqPrimalFeasible i
    simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hi
  have hx_opt_max : ∀ x : Fin n → ℚ, A *ᵥ x ≤ b → c ⬝ᵥ x ≤ c ⬝ᵥ x_opt := by
    intro x hx
    have hfeas_x : LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-b) x := fun i ↦ by
      simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hx i
    have hle := hx_opt.le_dotProduct hfeas_x
    simpa only [neg_dotProduct, neg_le_neg_iff] using hle
  let opt : ℚ := c ⬝ᵥ x_opt
  have hsup_eq : sSup ((fun x : Fin n → ℝ ↦ c_R ⬝ᵥ x) '' {x : Fin n → ℝ | A_R *ᵥ x ≤ b_R}) =
      (opt : ℝ) := by
    have hx_R_mem : (fun j ↦ (x_opt j : ℝ)) ∈ {x : Fin n → ℝ | A_R *ᵥ x ≤ b_R} := fun i ↦ by
      simpa [A_R, b_R, Matrix.mulVec, dotProduct] using (Rat.cast_le (K := ℝ)).mpr (hx_opt_feas i)
    have hgreat : IsGreatest
        ((fun x : Fin n → ℝ ↦ c_R ⬝ᵥ x) '' {x : Fin n → ℝ | A_R *ᵥ x ≤ b_R}) (opt : ℝ) := by
      refine ⟨⟨fun j ↦ (x_opt j : ℝ), hx_R_mem, by simp [c_R, opt, dotProduct]⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      let y_R : Fin m → ℝ := fun i ↦ (y_opt i : ℝ)
      have hy_dual := hy_opt.isUnrestrictedIneqDualFeasible
      have hAy : Aᵀ *ᵥ y_opt = c := by
        ext j
        have hj := congrFun hy_dual.transpose_mulVec_eq j
        simpa only [Matrix.transpose_neg, Matrix.neg_mulVec, Pi.neg_apply, neg_inj] using hj
      have hby : b ⬝ᵥ y_opt = opt := by
        have : (-c) ⬝ᵥ x_opt = (-b) ⬝ᵥ y_opt := hstrong
        simpa only [opt, neg_dotProduct, neg_inj] using this.symm
      have hc_eq : c_R ⬝ᵥ x = y_R ⬝ᵥ (A_R *ᵥ x) := by
        have hAy_R : A_Rᵀ *ᵥ y_R = c_R := by
          ext j
          have hj := congrFun hAy j
          simpa [A_R, y_R, c_R, Matrix.mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) hj
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAy_R]
      dsimp only
      rw [hc_eq]
      calc y_R ⬝ᵥ (A_R *ᵥ x)
          ≤ y_R ⬝ᵥ b_R := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hx i) ((Rat.cast_nonneg (K := ℝ)).mpr (hy_dual.nonneg i))
        _ = (opt : ℝ) := by
            rw [dotProduct_comm, ← hby]
            simp [y_R, b_R, dotProduct]
    exact hgreat.csSup_eq
  refine ⟨opt, ⟨x_opt, hx_opt_feas, rfl⟩, hsup_eq, ?_⟩
  obtain ⟨S₀, T, hdet₀⟩ := Matrix.exists_row_col_basis_submatrix A
  let r : ℕ := A.rank
  let B : Matrix (Fin m) (Fin r) ℚ := A.submatrix id T
  let c' : Fin r → ℚ := fun k ↦ c (T k)
  let y₀ : Fin r → ℚ := ((A.submatrix S₀ T)⁻¹ * A.submatrix S₀ id) *ᵥ x_opt
  have hBy₀ : B *ᵥ y₀ = A *ᵥ x_opt := by
    dsimp only [B, y₀]
    rw [Matrix.mulVec_mulVec,
      Matrix.submatrix_col_mul_inv_mul_submatrix_eq (Fintype.card_fin A.rank) hdet₀]
  let embedT : (Fin r → ℚ) → (Fin n → ℚ) := fun y j ↦ ∑ k : Fin r, if T k = j then y k else 0
  have hA_embed : ∀ y : Fin r → ℚ, A *ᵥ embedT y = B *ᵥ y := by
    intro y
    ext i
    simp only [Matrix.mulVec, dotProduct, embedT, B, Matrix.submatrix_apply, id_eq]
    calc ∑ j : Fin n, A i j * ∑ k : Fin r, (if T k = j then y k else 0)
        = ∑ k : Fin r, ∑ j : Fin n, A i j * (if T k = j then y k else 0) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
      _ = ∑ k : Fin r, A i (T k) * y k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp
  have hc_embed : ∀ y : Fin r → ℚ, c ⬝ᵥ embedT y = c' ⬝ᵥ y := by
    intro y
    simp only [dotProduct, embedT, c']
    calc ∑ j : Fin n, c j * ∑ k : Fin r, (if T k = j then y k else 0)
        = ∑ k : Fin r, ∑ j : Fin n, c j * (if T k = j then y k else 0) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
      _ = ∑ k : Fin r, c (T k) * y k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp
  have hy₀_obj : c' ⬝ᵥ y₀ = opt := by
    let d : Fin n → ℚ := embedT y₀ - x_opt
    have hAd : A *ᵥ d = 0 := by
      rw [Matrix.mulVec_sub, hA_embed, hBy₀, sub_self]
    have hcd1 : c ⬝ᵥ (x_opt + d) ≤ opt :=
      hx_opt_max (x_opt + d) (by rw [Matrix.mulVec_add, hAd, add_zero]; exact hx_opt_feas)
    have hcd2 : c ⬝ᵥ (x_opt - d) ≤ opt :=
      hx_opt_max (x_opt - d) (by rw [Matrix.mulVec_sub, hAd, sub_zero]; exact hx_opt_feas)
    rw [dotProduct_add] at hcd1
    rw [dotProduct_sub] at hcd2
    have hcd0 : c ⬝ᵥ d = 0 := by linarith
    have : c ⬝ᵥ embedT y₀ = opt := by
      have : c ⬝ᵥ embedT y₀ - opt = c ⬝ᵥ d := by simp [d, opt, dotProduct_sub]
      linarith
    rwa [hc_embed] at this
  have hB_inj : Function.Injective B.mulVec := by
    intro y₁ y₂ hEq
    have hsub : (A.submatrix S₀ T) *ᵥ y₁ = (A.submatrix S₀ T) *ᵥ y₂ := by
      ext u
      exact congrFun hEq (S₀ u)
    exact (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hdet₀)) hsub
  obtain ⟨S, yStar, _, hyStar_obj, hyStar_eq, hdet_unit⟩ :=
    exists_basic_optimal_of_injective B b c' hB_inj y₀ (hBy₀.symm ▸ hx_opt_feas)
      (fun y hy ↦ by rw [hy₀_obj, ← hc_embed]; exact hx_opt_max (embedT y) (by rwa [hA_embed]))
  have hopt_eq : opt = c' ⬝ᵥ yStar := by rw [hyStar_obj, hy₀_obj]
  rcases eq_or_ne r 0 with hr0 | hr_ne
  · have hy_zero : c' ⬝ᵥ yStar = 0 := by
      simp only [dotProduct]
      exact Finset.sum_eq_zero fun ⟨_, hi⟩ _ ↦ by omega
    rw [hopt_eq, hy_zero]
    have h0 : ratBitSize 0 = 2 := by decide
    have hc_ge : 3 ≤ vecBitSize c := by
      rw [vecBitSize_def]
      have hsum : 2 ≤ ∑ j : Fin n, ratBitSize (c j) := by
        calc 2 ≤ ratBitSize (c ⟨0, hn⟩) := two_le_ratBitSize _
          _ ≤ ∑ j : Fin n, ratBitSize (c j) :=
              Finset.single_le_sum (f := fun j : Fin n ↦ ratBitSize (c j))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      omega
    omega
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr_ne
    let A_sub : Matrix (Fin r) (Fin r) ℚ := A.submatrix S T
    have hA_sub_y : A_sub *ᵥ yStar = b ∘ S := hyStar_eq
    let rowA : Fin r → Fin r → ℚ := fun u k ↦ A (S u) (T k)
    let D_row : Fin r → ℕ := fun u ↦ (b (S u)).den * rowDenProd (rowA u)
    let M : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun u k ↦
      ((b (S u)).den : ℤ) * rowCleared (rowA u) k
    let v : Fin r → ℤ := fun u ↦ (b (S u)).num * (rowDenProd (rowA u) : ℤ)
    have hrow_cast : ∀ u k : Fin r, (M u k : ℚ) = (D_row u : ℚ) * A_sub u k := fun u k ↦ by
      simp only [M, Matrix.of_apply, D_row, Int.cast_mul, Int.cast_natCast, rowCleared_cast_eq,
        Nat.cast_mul, mul_assoc, A_sub, Matrix.submatrix_apply, rowA]
    have hMy : (M.map (Int.cast : ℤ → ℚ)) *ᵥ yStar = fun u ↦ (v u : ℚ) := by
      ext u
      have hu := congrFun hA_sub_y u
      simp only [Matrix.mulVec, Matrix.map_apply, dotProduct] at hu ⊢
      have hv_cast : (v u : ℚ) = (D_row u : ℚ) * b (S u) := by
        have hbn : b (S u) * ((b (S u)).den : ℚ) = ((b (S u)).num : ℚ) :=
          Rat.mul_den_eq_num (b (S u))
        simp only [v, D_row, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        linear_combination -(rowDenProd (rowA u) : ℚ) * hbn
      simp_rw [hrow_cast u, mul_assoc, ← Finset.mul_sum]
      rw [hu, Function.comp_apply, hv_cast]
    have hM_det_ne : M.det ≠ 0 := by
      have hmap_eq : M.map (Int.cast : ℤ → ℚ) =
          Matrix.diagonal (fun u ↦ (D_row u : ℚ)) * A_sub := by
        ext u k
        simp only [Matrix.map_apply, Matrix.diagonal_mul, hrow_cast u k]
      have hdet_map : (M.map (Int.cast : ℤ → ℚ)).det = (M.det : ℚ) := by
        simp [Matrix.det_apply, Units.smul_def]
      have hdet_cast : ((M.det : ℤ) : ℚ) ≠ 0 := by
        rw [← hdet_map, hmap_eq, Matrix.det_mul, Matrix.det_diagonal]
        refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun u _ ↦ ?_)
          (isUnit_iff_ne_zero.mp hdet_unit)
        exact Nat.cast_ne_zero.mpr (Nat.mul_pos (b (S u)).pos (rowDenProd_pos (rowA u))).ne'
      exact Int.cast_ne_zero.mp hdet_cast
    have hcramer : ∀ k : Fin r, (M.det : ℚ) * yStar k = ((M.updateCol k v).det : ℚ) := by
      intro k
      have hk_lhs : (((M.adjugate.map (Int.cast : ℤ → ℚ)) *ᵥ
          ((M.map (Int.cast : ℤ → ℚ)) *ᵥ yStar)) k) = (M.det : ℚ) * yStar k := by
        rw [Matrix.mulVec_mulVec]
        have hmul_map : M.adjugate.map (Int.cast : ℤ → ℚ) * M.map (Int.cast : ℤ → ℚ) =
            (M.det : ℚ) • (1 : Matrix (Fin r) (Fin r) ℚ) := by
          ext i j
          have hij := congrArg (fun N ↦ (N i j : ℚ)) (Matrix.adjugate_mul M)
          simpa [Matrix.mul_apply, Matrix.one_apply] using hij
        rw [hmul_map, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      rw [hMy] at hk_lhs
      have hk_rhs : ((M.adjugate.map (Int.cast : ℤ → ℚ)) *ᵥ fun u ↦ (v u : ℚ)) k =
          ((M.cramer v k : ℤ) : ℚ) := by
        rw [Matrix.cramer_eq_adjugate_mulVec]
        simp [Matrix.mulVec, dotProduct]
      rw [← hk_lhs, hk_rhs, Matrix.cramer_apply]
    let w : Fin r → ℤ := rowCleared c'
    let D_c : ℕ := rowDenProd c'
    let P : ℤ := ∑ k : Fin r, w k * (M.updateCol k v).det
    let Q : ℤ := (D_c : ℤ) * M.det
    have hQ_ne : Q ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (rowDenProd_pos c').ne') hM_det_ne
    have hopt_div : opt = (P : ℚ) / (Q : ℚ) := by
      rw [eq_div_iff (Int.cast_ne_zero.mpr hQ_ne), hopt_eq]
      simp only [P, Q, c', dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hw_k := rowCleared_cast_eq c' k
      calc c' k * yStar k * ((D_c : ℚ) * (M.det : ℚ))
          = ((D_c : ℚ) * c' k) * ((M.det : ℚ) * yStar k) := by ring
        _ = (w k : ℚ) * ((M.updateCol k v).det : ℚ) := by rw [← hw_k, hcramer k]
    obtain ⟨hnum_le, hden_le⟩ := rat_num_den_le_of_eq_div hQ_ne hopt_div
    let R_row : Fin r → ℕ := fun u ↦
      (ratBitSize (b (S u)) - 1) + ∑ k : Fin r, (ratBitSize (rowA u k) - 1)
    have hM_lt : ∀ u k : Fin r, (M u k).natAbs < 2 ^ R_row u := fun u k ↦ by
      simp only [M, Matrix.of_apply, Int.natAbs_mul, Int.natAbs_natCast, R_row, Nat.pow_add]
      have hb_den : (b (S u)).den < 2 ^ (ratBitSize (b (S u)) - 1) :=
        (den_lt_two_pow _).trans_le (Nat.pow_le_pow_right (by norm_num)
          (by rw [ratBitSize_def]; omega))
      have hrc := rowCleared_natAbs_lt_two_pow (rowA u) k
      exact Nat.mul_lt_mul'' hb_den hrc
    have hv_lt : ∀ u : Fin r, (v u).natAbs < 2 ^ R_row u := fun u ↦ by
      simp only [v, Int.natAbs_mul, Int.natAbs_natCast, R_row, Nat.pow_add]
      have hb_num : (b (S u)).num.natAbs < 2 ^ (ratBitSize (b (S u)) - 1) :=
        (natAbs_num_lt_two_pow _).trans_le (Nat.pow_le_pow_right (by norm_num)
          (by rw [ratBitSize_def]; omega))
      have hrd := rowDenProd_le_two_pow (rowA u)
      have hpow_pos : 0 < 2 ^ (∑ k : Fin r, (ratBitSize (rowA u k) - 1)) := by positivity
      exact (Nat.mul_le_mul_left _ hrd).trans_lt (Nat.mul_lt_mul_of_pos_right hb_num hpow_pos)
    have hdetM_lt : M.det.natAbs < r.factorial * 2 ^ (∑ u : Fin r, R_row u) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact int_det_natAbs_lt_factorial_mul_prod hr1 M (fun u ↦ 2 ^ R_row u) hM_lt
    have hdetMk_lt : ∀ k : Fin r,
        (M.updateCol k v).det.natAbs < r.factorial * 2 ^ (∑ u : Fin r, R_row u) := fun k ↦ by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine int_det_natAbs_lt_factorial_mul_prod hr1 (M.updateCol k v) (fun u ↦ 2 ^ R_row u)
        fun u j ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        simpa using hv_lt u
      · simpa [hjk] using hM_lt u j
    let R_c : ℕ := ∑ k : Fin r, (ratBitSize (c' k) - 1)
    let E : ℕ := matBitSize A + (∑ i : Fin m, ratBitSize (b i)) + ∑ j : Fin n, ratBitSize (c j)
    have hsum_R_le : r * r + R_c + (∑ u : Fin r, R_row u) ≤ E := by
      have hr_le_m : r ≤ m := by simpa using Fintype.card_le_of_embedding S
      have hr_le_n : r ≤ n := by simpa using Fintype.card_le_of_embedding T
      have hsq : r * r ≤ m * n := Nat.mul_le_mul hr_le_m hr_le_n
      have hRc_le : R_c ≤ ∑ j : Fin n, ratBitSize (c j) := by
        calc R_c ≤ ∑ k : Fin r, ratBitSize (c (T k)) :=
              Finset.sum_le_sum fun k _ ↦ Nat.sub_le _ 1
          _ = ∑ j ∈ Finset.univ.map T, ratBitSize (c j) :=
              (Finset.sum_map Finset.univ T fun j ↦ ratBitSize (c j)).symm
          _ ≤ ∑ j : Fin n, ratBitSize (c j) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have hRb_le : (∑ u : Fin r, (ratBitSize (b (S u)) - 1)) ≤ ∑ i : Fin m, ratBitSize (b i) := by
        calc (∑ u : Fin r, (ratBitSize (b (S u)) - 1))
            ≤ ∑ u : Fin r, ratBitSize (b (S u)) := Finset.sum_le_sum fun u _ ↦ Nat.sub_le _ 1
          _ = ∑ i ∈ Finset.univ.map S, ratBitSize (b i) :=
              (Finset.sum_map Finset.univ S fun i ↦ ratBitSize (b i)).symm
          _ ≤ ∑ i : Fin m, ratBitSize (b i) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have hRA_le : (∑ u : Fin r, ∑ k : Fin r, (ratBitSize (rowA u k) - 1)) ≤
          ∑ i : Fin m, ∑ j : Fin n, ratBitSize (A i j) := by
        calc (∑ u : Fin r, ∑ k : Fin r, (ratBitSize (rowA u k) - 1))
            ≤ ∑ u : Fin r, ∑ k : Fin r, ratBitSize (A (S u) (T k)) :=
              Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun k _ ↦ Nat.sub_le _ 1
          _ ≤ ∑ u : Fin r, ∑ j : Fin n, ratBitSize (A (S u) j) := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              rw [← Finset.sum_map Finset.univ T fun j ↦ ratBitSize (A (S u) j)]
              exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
          _ = ∑ i ∈ Finset.univ.map S, ∑ j : Fin n, ratBitSize (A i j) :=
              (Finset.sum_map Finset.univ S fun i ↦ ∑ j : Fin n, ratBitSize (A i j)).symm
          _ ≤ ∑ i : Fin m, ∑ j : Fin n, ratBitSize (A i j) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have hRrow_split : (∑ u : Fin r, R_row u) =
          (∑ u : Fin r, (ratBitSize (b (S u)) - 1)) +
            ∑ u : Fin r, ∑ k : Fin r, (ratBitSize (rowA u k) - 1) :=
        Finset.sum_add_distrib
      dsimp only [E]
      rw [matBitSize_def, hRrow_split]
      omega
    have hQ_lt : Q.natAbs < 2 ^ E := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hDc := rowDenProd_lt_two_pow hr1 c'
      calc D_c * M.det.natAbs
          < 2 ^ R_c * (r.factorial * 2 ^ (∑ u : Fin r, R_row u)) :=
            Nat.mul_lt_mul'' hDc hdetM_lt
        _ ≤ 2 ^ R_c * (2 ^ (r * r) * 2 ^ (∑ u : Fin r, R_row u)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (factorial_le_two_pow_sq r))
        _ = 2 ^ (r * r + R_c + ∑ u : Fin r, R_row u) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
            congr 1
            ring
        _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hsum_R_le
    have hP_lt : P.natAbs < 2 ^ E := by
      have hsum_natAbs : P.natAbs ≤ ∑ k : Fin r, (w k).natAbs * (M.updateCol k v).det.natAbs := by
        dsimp only [P]
        induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_mul]; omega)
      have hterm_lt : (∑ k : Fin r, (w k).natAbs * (M.updateCol k v).det.natAbs) <
          r * (2 ^ R_c * (r.factorial * 2 ^ (∑ u : Fin r, R_row u))) := by
        have hlt_each : ∀ k : Fin r, (w k).natAbs * (M.updateCol k v).det.natAbs <
            2 ^ R_c * (r.factorial * 2 ^ (∑ u : Fin r, R_row u)) := fun k ↦
          Nat.mul_lt_mul'' (rowCleared_natAbs_lt_two_pow c' k) (hdetMk_lt k)
        have hne_univ : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr1⟩, Finset.mem_univ _⟩
        calc (∑ k : Fin r, (w k).natAbs * (M.updateCol k v).det.natAbs)
            < ∑ _k : Fin r, (2 ^ R_c * (r.factorial * 2 ^ (∑ u : Fin r, R_row u))) :=
              Finset.sum_lt_sum_of_nonempty hne_univ fun k _ ↦ hlt_each k
          _ = r * (2 ^ R_c * (r.factorial * 2 ^ (∑ u : Fin r, R_row u))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      calc P.natAbs
          < r * (2 ^ R_c * (r.factorial * 2 ^ (∑ u : Fin r, R_row u))) :=
            lt_of_le_of_lt hsum_natAbs hterm_lt
        _ = (r * r.factorial) * (2 ^ R_c * 2 ^ (∑ u : Fin r, R_row u)) := by ring
        _ ≤ 2 ^ (r * r) * (2 ^ R_c * 2 ^ (∑ u : Fin r, R_row u)) :=
            Nat.mul_le_mul_right _ (mul_factorial_le_two_pow_sq r)
        _ = 2 ^ (r * r + R_c + ∑ u : Fin r, R_row u) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
            congr 1
            ring
        _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hsum_R_le
    have hnum_size : opt.num.natAbs.size ≤ E := Nat.size_le.mpr (hnum_le.trans_lt hP_lt)
    have hden_size : opt.den.size ≤ E := Nat.size_le.mpr (hden_le.trans_lt hQ_lt)
    have hE_le : E ≤ matBitSize A + vecBitSize b + vecBitSize c := by
      dsimp only [E]
      rw [vecBitSize_def, vecBitSize_def]
      omega
    have hc_ge : 1 ≤ vecBitSize c := by
      rw [vecBitSize_def]
      omega
    rw [ratBitSize_def]
    omega

end LPOptimumBitSize

/-! ### Part 2 & Remark: Sparse extreme-ray Farkas certificates of small bit-size -/

section FarkasRayBitSize

private def IsRatFarkasRay {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b lam : Fin m → ℚ) :
    Prop :=
  (∀ i, 0 ≤ lam i) ∧ Aᵀ *ᵥ lam = 0 ∧ b ⬝ᵥ lam < 0

/-- Support-minimal Farkas ray extraction: every feasible system $\lambda \ge 0$,
$A^\top \lambda = 0$, $b \cdot \lambda < 0$ admits a solution $\lambda_0$ minimizing support size,
and deleting any one support element leaves the remaining active rows of $A$ linearly
independent. -/
private lemma exists_support_minimal_farkas_ray {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hfeas : ∃ lam : Fin m → ℚ, (∀ i, 0 ≤ lam i) ∧ Aᵀ *ᵥ lam = 0 ∧ b ⬝ᵥ lam < 0) :
    ∃ (k : ℕ) (e : Fin (k + 1) ↪ Fin m) (lam₀ : Fin m → ℚ),
      IsRatFarkasRay A b lam₀ ∧
      (∀ u : Fin (k + 1), 0 < lam₀ (e u)) ∧
      (Finset.univ.filter fun i ↦ lam₀ i ≠ 0) = Finset.univ.map e ∧
      LinearIndependent ℚ (fun u : Fin k ↦ A (e u.castSucc)) := by
  classical
  have hex_card : ∃ c : ℕ, ∃ lam : Fin m → ℚ,
      IsRatFarkasRay A b lam ∧ (Finset.univ.filter fun i ↦ lam i ≠ 0).card = c := by
    obtain ⟨lam, h1, h2, h3⟩ := hfeas
    exact ⟨_, lam, ⟨h1, h2, h3⟩, rfl⟩
  let cMin : ℕ := Nat.find hex_card
  obtain ⟨lam₀, hray₀, hcard₀⟩ := Nat.find_spec hex_card
  have hmin : ∀ lam : Fin m → ℚ, IsRatFarkasRay A b lam →
      cMin ≤ (Finset.univ.filter fun i ↦ lam i ≠ 0).card :=
    fun lam hray ↦ Nat.find_min' hex_card ⟨lam, hray, rfl⟩
  let supp₀ : Finset (Fin m) := Finset.univ.filter fun i ↦ lam₀ i ≠ 0
  have hsupp_ne : supp₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : lam₀ = 0 := by
      ext i
      by_contra hi
      have : i ∈ supp₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hemp] at this
      exact Finset.notMem_empty i this
    have hb0 := hray₀.2.2
    rw [hzero, dotProduct_zero] at hb0
    exact lt_irrefl 0 hb0
  let k : ℕ := supp₀.card - 1
  have hk_succ : k + 1 = supp₀.card := by
    have hpos : 1 ≤ supp₀.card := Finset.card_pos.mpr hsupp_ne
    omega
  let eqv : Fin (k + 1) ≃ {i // i ∈ supp₀} :=
    (finCongr hk_succ).trans supp₀.equivFin.symm
  let e : Fin (k + 1) ↪ Fin m := eqv.toEmbedding.trans (Function.Embedding.subtype _)
  have hmap_eq : Finset.univ.map e = supp₀ := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, e, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (eqv u).2, fun hi ↦ ⟨eqv.symm ⟨i, hi⟩, by simp⟩⟩
  have hpos_e : ∀ u : Fin (k + 1), 0 < lam₀ (e u) := fun u ↦ by
    have hmem : e u ∈ supp₀ := by
      rw [← hmap_eq]
      exact Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
    exact lt_of_le_of_ne (hray₀.1 (e u)) (Finset.mem_filter.mp hmem).2.symm
  refine ⟨k, e, lam₀, hray₀, hpos_e, hmap_eq.symm, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro μ hμ
  by_contra! hnot_zero
  obtain ⟨u₀, hu₀_ne⟩ := hnot_zero
  let w : Fin m → ℚ := fun i ↦ ∑ u : Fin k, if e u.castSucc = i then μ u else 0
  have hw_outside : ∀ i : Fin m, i ∉ supp₀ → w i = 0 := fun i hi ↦ by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hne : e u.castSucc ≠ i := by
      intro hEq
      apply hi
      rw [← hEq, ← hmap_eq]
      exact Finset.mem_map.mpr ⟨u.castSucc, Finset.mem_univ _, rfl⟩
    simp [hne]
  have hw_last : w (e (Fin.last k)) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hne : e u.castSucc ≠ e (Fin.last k) :=
      fun hEq ↦ Fin.castSucc_ne_last u (e.injective hEq)
    simp [hne]
  have hw_cast : ∀ u : Fin k, w (e u.castSucc) = μ u := fun u ↦ by
    simp only [w]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu
      have hne : e v.castSucc ≠ e u.castSucc :=
        fun hEq ↦ hvu (Fin.castSucc_inj.mp (e.injective hEq))
      simp [hne]
    · intro hu_abs
      exact False.elim (hu_abs (Finset.mem_univ u))
  have hAw : Aᵀ *ᵥ w = 0 := by
    ext j
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, w, Pi.zero_apply]
    calc ∑ i : Fin m, A i j * ∑ u : Fin k, (if e u.castSucc = i then μ u else 0)
        = ∑ u : Fin k, ∑ i : Fin m, A i j * (if e u.castSucc = i then μ u else 0) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
      _ = ∑ u : Fin k, μ u * A (e u.castSucc) j := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp [mul_comm]
      _ = 0 := by simpa using congrFun hμ j
  have hex_dir : ∃ d : Fin m → ℚ,
      Aᵀ *ᵥ d = 0 ∧ 0 ≤ b ⬝ᵥ d ∧ d (e (Fin.last k)) = 0 ∧
        (∀ i ∉ supp₀, d i = 0) ∧ ∃ i : Fin m, 0 < d i := by
    have hex_ray_contra : ∀ d : Fin m → ℚ,
        Aᵀ *ᵥ d = 0 → b ⬝ᵥ d < 0 → d (e (Fin.last k)) = 0 → (∀ i ∉ supp₀, d i = 0) →
          ¬ (∀ i, 0 ≤ d i) := by
      intro d hAd hbd hd_last hd_out hd_nonneg
      have hsub : (Finset.univ.filter fun i ↦ d i ≠ 0) ⊆ supp₀.erase (e (Fin.last k)) := by
        intro i hi
        have hdi : d i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hisupp : i ∈ supp₀ := by
          by_contra hni
          exact hdi (hd_out i hni)
        have hne_last : i ≠ e (Fin.last k) := fun hEq ↦ hdi (hEq ▸ hd_last)
        exact Finset.mem_erase.mpr ⟨hne_last, hisupp⟩
      have hlast_mem : e (Fin.last k) ∈ supp₀ := by
        rw [← hmap_eq]
        exact Finset.mem_map.mpr ⟨Fin.last k, Finset.mem_univ _, rfl⟩
      have hcard_lt : (Finset.univ.filter fun i ↦ d i ≠ 0).card < cMin := by
        calc (Finset.univ.filter fun i ↦ d i ≠ 0).card
            ≤ (supp₀.erase (e (Fin.last k))).card := Finset.card_le_card hsub
          _ < supp₀.card := Finset.card_erase_lt_of_mem hlast_mem
          _ = cMin := hcard₀
      exact not_lt_of_ge (hmin d ⟨hd_nonneg, hAd, hbd⟩) hcard_lt
    rcases lt_trichotomy (b ⬝ᵥ w) 0 with hbw_lt | hbw_eq | hbw_gt
    · refine ⟨-w, by simp [Matrix.mulVec_neg, hAw], by linarith [dotProduct_neg b w],
        by simp [hw_last], fun i hi ↦ by simp [hw_outside i hi], ?_⟩
      by_contra! hle
      exact hex_ray_contra w hAw hbw_lt hw_last hw_outside fun i ↦ by
        have := hle i
        linarith [Pi.neg_apply w i]
    · rcases lt_or_gt_of_ne hu₀_ne with hneg | hpos
      · refine ⟨-w, by simp [Matrix.mulVec_neg, hAw], by simp [dotProduct_neg, hbw_eq],
          by simp [hw_last], fun i hi ↦ by simp [hw_outside i hi], e u₀.castSucc, ?_⟩
        simp [hw_cast u₀, hneg]
      · refine ⟨w, hAw, hbw_eq.ge, hw_last, hw_outside, e u₀.castSucc, ?_⟩
        rw [hw_cast u₀]
        exact hpos
    · refine ⟨w, hAw, hbw_gt.le, hw_last, hw_outside, ?_⟩
      by_contra! hle
      exact hex_ray_contra (-w) (by simp [Matrix.mulVec_neg, hAw])
        (by linarith [dotProduct_neg b w]) (by simp [hw_last])
        (fun i hi ↦ by simp [hw_outside i hi]) (fun i ↦ neg_nonneg.mpr (hle i))
  obtain ⟨d, hAd, hbd_nonneg, _, hd_out, i₁, hi₁_pos⟩ := hex_dir
  let Ipos : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < d i
  have hIpos_ne : Ipos.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁_pos⟩⟩
  obtain ⟨i_min, hi_min_mem, hi_min_le⟩ :=
    Finset.exists_min_image Ipos (fun i ↦ lam₀ i / d i) hIpos_ne
  have hd_imin_pos : 0 < d i_min := (Finset.mem_filter.mp hi_min_mem).2
  have himin_supp : i_min ∈ supp₀ := by
    by_contra hni
    exact hd_imin_pos.ne' (hd_out i_min hni)
  have hlam₀_imin_pos : 0 < lam₀ i_min :=
    lt_of_le_of_ne (hray₀.1 i_min) (Finset.mem_filter.mp himin_supp).2.symm
  let t : ℚ := lam₀ i_min / d i_min
  have ht_pos : 0 < t := div_pos hlam₀_imin_pos hd_imin_pos
  let lam' : Fin m → ℚ := lam₀ - t • d
  have hray' : IsRatFarkasRay A b lam' := by
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · simp only [lam', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases le_or_gt (d i) 0 with hle | hgt
      · have hmul : t * d i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hle
        linarith [hray₀.1 i]
      · have hi_mem : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        have htle : t ≤ lam₀ i / d i := hi_min_le i hi_mem
        have hmul : t * d i ≤ lam₀ i := (le_div_iff₀ hgt).mp htle
        linarith
    · simp [lam', Matrix.mulVec_sub, Matrix.mulVec_smul, hray₀.2.1, hAd]
    · simp only [lam', dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have : 0 ≤ t * (b ⬝ᵥ d) := mul_nonneg ht_pos.le hbd_nonneg
      linarith [hray₀.2.2]
  have hsub' : (Finset.univ.filter fun i ↦ lam' i ≠ 0) ⊆ supp₀.erase i_min := by
    intro i hi
    have hli_ne : lam' i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hne_imin : i ≠ i_min := by
      intro hEq
      subst hEq
      apply hli_ne
      simp only [lam', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]
      rw [div_mul_cancel₀ _ hd_imin_pos.ne', sub_self]
    have hisupp : i ∈ supp₀ := by
      by_contra hni
      have hl0 : lam₀ i = 0 := by
        by_contra hnz
        exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      apply hli_ne
      simp [lam', hl0, hd_out i hni]
    exact Finset.mem_erase.mpr ⟨hne_imin, hisupp⟩
  have hcard_lt : (Finset.univ.filter fun i ↦ lam' i ≠ 0).card < cMin := by
    calc (Finset.univ.filter fun i ↦ lam' i ≠ 0).card
        ≤ (supp₀.erase i_min).card := Finset.card_le_card hsub'
      _ < supp₀.card := Finset.card_erase_lt_of_mem himin_supp
      _ = cMin := hcard₀
  exact not_lt_of_ge (hmin lam' hray') hcard_lt

/-- Extreme-ray Farkas certificate bit-size bound: for $n \ge 1$, $A \in \mathbb{Q}^{m \times n}$,
and $b \in \mathbb{Q}^m$, if the Farkas system $\lambda \ge 0$, $A^\top \lambda = 0$,
$b \cdot \lambda < 0$ is feasible, then there exists a rational Farkas certificate $\lambda^*$
supported on at most $n + 1$ rows whose active bit-size is bounded by $6(n + 1)$ times the active
row bit-size of $A$ and whose full dense bit-size satisfies
`vecBitSize lamStar ≤ 8 * n * matBitSize A` independent of $b$. -/
theorem exists_small_farkas_ray {m n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hfeas : ∃ lam : Fin m → ℚ, (∀ i, 0 ≤ lam i) ∧ Aᵀ *ᵥ lam = 0 ∧ b ⬝ᵥ lam < 0) :
    ∃ lamStar : Fin m → ℚ,
      ((∀ i, 0 ≤ lamStar i) ∧ Aᵀ *ᵥ lamStar = 0 ∧ b ⬝ᵥ lamStar < 0) ∧
      (Finset.univ.filter fun i ↦ lamStar i ≠ 0).card ≤ n + 1 ∧
      (∑ i : Fin m, if lamStar i = 0 then 0 else ratBitSize (lamStar i)) ≤
        6 * (n + 1) *
          (∑ i ∈ Finset.univ.filter (fun i ↦ lamStar i ≠ 0),
            (n + ∑ j : Fin n, ratBitSize (A i j))) ∧
      vecBitSize lamStar ≤ 8 * n * matBitSize A := by
  classical
  obtain ⟨k, e, lam₀, hray₀, hpos_e, hsupp_eq, hli⟩ :=
    exists_support_minimal_farkas_ray A b hfeas
  have hk_le_n : k ≤ n := by
    have hcard := hli.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using hcard
  have hm_pos : 1 ≤ m := by
    have := (e 0).2
    omega
  let B₀ : Matrix (Fin k) (Fin n) ℚ := A.submatrix (fun u : Fin k ↦ e u.castSucc) id
  have hli_row : LinearIndependent ℚ B₀.row := hli
  obtain ⟨T, hdet_ne⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hli_row
  let rowSub : Fin (k + 1) → Fin k → ℚ := fun u v ↦ A (e u) (T v)
  let A_sub : Matrix (Fin (k + 1)) (Fin k) ℚ := Matrix.of rowSub
  let A_sub₀ : Matrix (Fin k) (Fin k) ℚ := A_sub.submatrix Fin.castSucc id
  have hA_sub₀_det : A_sub₀.det ≠ 0 := hdet_ne
  let D_row : Fin (k + 1) → ℕ := fun u ↦ rowDenProd (rowSub u)
  let Z : Matrix (Fin (k + 1)) (Fin k) ℤ := Matrix.of fun u v ↦ rowCleared (rowSub u) v
  let Z₀ : Matrix (Fin k) (Fin k) ℤ := Z.submatrix Fin.castSucc id
  let z_last : Fin k → ℤ := fun v ↦ Z (Fin.last k) v
  have hZ₀_det_ne : Z₀.det ≠ 0 := by
    have hmap : Z₀.map (Int.cast : ℤ → ℚ) =
        Matrix.diagonal (fun u : Fin k ↦ (D_row u.castSucc : ℚ)) * A_sub₀ := by
      ext u v
      simp [Z₀, Z, D_row, A_sub₀, A_sub, rowSub, Matrix.diagonal_mul, rowCleared_cast_eq]
    have hdet_map : (Z₀.map (Int.cast : ℤ → ℚ)).det = (Z₀.det : ℚ) := by
      simp [Matrix.det_apply, Units.smul_def]
    have hcast_ne : ((Z₀.det : ℤ) : ℚ) ≠ 0 := by
      rw [← hdet_map, hmap, Matrix.det_mul, Matrix.det_diagonal]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun u _ ↦ ?_) hA_sub₀_det
      exact Nat.cast_ne_zero.mpr (rowDenProd_pos (rowSub u.castSucc)).ne'
    exact Int.cast_ne_zero.mp hcast_ne
  let s : ℤ := if 0 < Z₀.det then 1 else -1
  have hs_natAbs : s.natAbs = 1 := by
    dsimp only [s]
    split_ifs <;> rfl
  have hs_det_pos : 0 < s * Z₀.det := by
    dsimp only [s]
    split_ifs with h
    · simpa using h
    · have hlt : Z₀.det < 0 := lt_of_le_of_ne (not_lt.mp h) hZ₀_det_ne
      linarith
  let η : Fin (k + 1) → ℤ := Fin.snoc
    (fun u : Fin k ↦ s * (Z₀ᵀ.updateCol u (-z_last)).det) (s * Z₀.det)
  let μ_loc : Fin (k + 1) → ℤ := fun u ↦ (D_row u : ℤ) * η u
  have hμ_last_pos : 0 < μ_loc (Fin.last k) := by
    simp only [μ_loc, η, Fin.snoc_last]
    exact mul_pos (Nat.cast_pos.mpr (rowDenProd_pos _)) hs_det_pos
  let c_scale : ℚ := (μ_loc (Fin.last k) : ℚ) / lam₀ (e (Fin.last k))
  have hc_scale_pos : 0 < c_scale :=
    div_pos (Int.cast_pos.mpr hμ_last_pos) (hpos_e (Fin.last k))
  have hμ_eq_scale : ∀ u : Fin (k + 1), (μ_loc u : ℚ) = c_scale * lam₀ (e u) := by
    have hlast_eq : (μ_loc (Fin.last k) : ℚ) = c_scale * lam₀ (e (Fin.last k)) := by
      dsimp only [c_scale]
      rw [div_mul_cancel₀ _ (hpos_e (Fin.last k)).ne']
    have hsys_lam : A_sub₀ᵀ *ᵥ (fun u : Fin k ↦ c_scale * lam₀ (e u.castSucc)) =
        fun v : Fin k ↦ -(μ_loc (Fin.last k) : ℚ) * A_sub (Fin.last k) v := by
      ext v
      have hcol0 := congrFun hray₀.2.1 (T v)
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply] at hcol0 ⊢
      have hsum_supp : ∑ i : Fin m, A i (T v) * lam₀ i =
          ∑ u : Fin (k + 1), A_sub u v * lam₀ (e u) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ lam₀ i ≠ 0)]
        have hz : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ lam₀ i ≠ 0),
            A i (T v) * lam₀ i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [not_not.mp (Finset.mem_filter.mp hi).2]
        rw [hz, add_zero, hsupp_eq, Finset.sum_map Finset.univ e fun i ↦ A i (T v) * lam₀ i]
        rfl
      rw [hsum_supp, Fin.sum_univ_castSucc] at hcol0
      have hmul := congrArg (c_scale * ·) hcol0
      simp only [mul_add, Finset.mul_sum, mul_zero] at hmul
      have h1 : ∑ x : Fin k, A_sub₀ x v * (c_scale * lam₀ (e x.castSucc)) =
          ∑ x : Fin k, c_scale * (A_sub x.castSucc v * lam₀ (e x.castSucc)) :=
        Finset.sum_congr rfl fun x _ ↦ by simp [A_sub₀, A_sub, rowSub]; ring
      rw [h1]
      have h2 : c_scale * (A_sub (Fin.last k) v * lam₀ (e (Fin.last k))) =
          (μ_loc (Fin.last k) : ℚ) * A_sub (Fin.last k) v := by
        simp only [A_sub, Matrix.of_apply]
        linear_combination -rowSub (Fin.last k) v * hlast_eq
      linarith
    have hsys_μ : A_sub₀ᵀ *ᵥ (fun u : Fin k ↦ (μ_loc u.castSucc : ℚ)) =
        fun v : Fin k ↦ -(μ_loc (Fin.last k) : ℚ) * A_sub (Fin.last k) v := by
      have hcram_int : Z₀ᵀ *ᵥ (Z₀ᵀ.cramer (-z_last)) = Z₀ᵀ.det • (-z_last) := by
        rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      ext v
      have hv_int := congrArg (s * ·) (congrFun hcram_int v)
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.det_transpose, Pi.smul_apply,
        Pi.neg_apply, smul_eq_mul, Matrix.cramer_apply] at hv_int
      have hv_rat : ((∑ u : Fin k, Z₀ᵀ v u * (s * (Z₀ᵀ.updateCol u (-z_last)).det) : ℤ) : ℚ) =
          (((s * Z₀.det) * (-z_last v) : ℤ) : ℚ) := by
        refine congrArg (Int.cast : ℤ → ℚ) ?_
        calc ∑ u : Fin k, Z₀ᵀ v u * (s * (Z₀ᵀ.updateCol u (-z_last)).det)
            = ∑ u : Fin k, s * (Z₀ᵀ v u * (Z₀ᵀ.updateCol u (-z_last)).det) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = s * (Z₀.det * -z_last v) := hv_int
          _ = (s * Z₀.det) * (-z_last v) := by ring
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_neg] at hv_rat
      have hlhs : (A_sub₀ᵀ *ᵥ fun u : Fin k ↦ (μ_loc u.castSucc : ℚ)) v =
          ∑ u : Fin k, (Z₀ᵀ v u : ℚ) * (s * (Z₀ᵀ.updateCol u (-z_last)).det : ℚ) := by
        simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [μ_loc, η, Fin.snoc_castSucc, Z₀, Z, D_row, A_sub₀, A_sub, rowSub,
          Matrix.submatrix_apply, Matrix.of_apply, id_eq, Int.cast_mul, Int.cast_natCast,
          rowCleared_cast_eq]
        ring
      have hrhs : ((s : ℚ) * (Z₀.det : ℚ)) * -(z_last v : ℚ) =
          -(μ_loc (Fin.last k) : ℚ) * A_sub (Fin.last k) v := by
        simp only [z_last, Z, Matrix.of_apply, rowCleared_cast_eq, μ_loc, η, Fin.snoc_last,
          D_row, A_sub, rowSub, Int.cast_mul, Int.cast_natCast]
        ring
      rw [hlhs, hv_rat, hrhs]
    have hinj_tr : Function.Injective A_sub₀ᵀ.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr
          (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hA_sub₀_det))
    have hcast_eq := hinj_tr (hsys_μ.trans hsys_lam.symm)
    intro u
    exact Fin.lastCases hlast_eq (fun u₀ ↦ congrFun hcast_eq u₀) u
  let lamStar : Fin m → ℚ := c_scale • lam₀
  have hlamStar_supp : (Finset.univ.filter fun i ↦ lamStar i ≠ 0) =
      Finset.univ.map e := by
    rw [← hsupp_eq]
    ext i
    simp [lamStar, hc_scale_pos.ne']
  have hlamStar_e : ∀ u : Fin (k + 1), lamStar (e u) = (μ_loc u : ℚ) := fun u ↦ by
    simp [lamStar, (hμ_eq_scale u).symm]
  let supp := Finset.univ.filter fun i ↦ lamStar i ≠ 0
  let L_S : ℕ := ∑ i ∈ supp, (n + ∑ j : Fin n, ratBitSize (A i j))
  have hL_S_ge : 3 ≤ L_S := by
    have he0 : e 0 ∈ supp := by
      dsimp only [supp]
      rw [hlamStar_supp]
      exact Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩
    have hrow0 : 3 ≤ n + ∑ j : Fin n, ratBitSize (A (e 0) j) := by
      have h2 : 2 ≤ ∑ j : Fin n, ratBitSize (A (e 0) j) := by
        calc 2 ≤ ratBitSize (A (e 0) ⟨0, hn⟩) := two_le_ratBitSize _
          _ ≤ ∑ j : Fin n, ratBitSize (A (e 0) j) :=
              Finset.single_le_sum (f := fun j : Fin n ↦ ratBitSize (A (e 0) j))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      omega
    have hle_sum : n + (∑ j : Fin n, ratBitSize (A (e 0) j)) ≤ L_S :=
      Finset.single_le_sum (f := fun i : Fin m ↦ n + ∑ j : Fin n, ratBitSize (A i j))
        (fun _ _ ↦ Nat.zero_le _) he0
    exact hrow0.trans hle_sum
  have hactive_le :
      (∑ i : Fin m, if lamStar i = 0 then 0 else ratBitSize (lamStar i)) ≤
        (n + 1) * (2 + L_S) := by
    have hbit_u : ∀ u : Fin (k + 1), ratBitSize (lamStar (e u)) ≤ 2 + L_S := by
      intro u
      rw [hlamStar_e u, ratBitSize_intCast_eq]
      rcases eq_or_ne k 0 with hk0 | hk_ne
      · subst hk0
        have hu0 : u = Fin.last 0 := Fin.eq_zero u
        subst hu0
        have h1 : μ_loc (Fin.last 0) = 1 := by
          simp [μ_loc, D_row, rowDenProd, η, s, Z₀]
          rfl
        rw [h1]
        have hsize1 : (1 : ℤ).natAbs.size = 1 := rfl
        rw [hsize1]
        omega
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
        let R_u : Fin (k + 1) → ℕ := fun w ↦ ∑ v : Fin k, (ratBitSize (rowSub w v) - 1)
        have hDu_lt : ∀ w : Fin (k + 1), D_row w < 2 ^ R_u w := fun w ↦
          rowDenProd_lt_two_pow hk1 (rowSub w)
        have hZ_lt : ∀ (w : Fin (k + 1)) (v : Fin k), (Z w v).natAbs < 2 ^ R_u w := fun w v ↦
          rowCleared_natAbs_lt_two_pow (rowSub w) v
        have hη_le : (η u).natAbs ≤
            k.factorial * 2 ^ (∑ w ∈ Finset.univ.erase u, R_u w) := by
          refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u
          · simp only [η, Fin.snoc_last, Int.natAbs_mul, hs_natAbs, one_mul]
            have herase : (∑ w ∈ Finset.univ.erase (Fin.last k), R_u w) =
                ∑ w : Fin k, R_u w.castSucc := by
              have h1 := Finset.add_sum_erase Finset.univ R_u (Finset.mem_univ (Fin.last k))
              have h2 := Fin.sum_univ_castSucc R_u
              omega
            rw [herase, ← Finset.prod_pow_eq_pow_sum]
            exact (int_det_natAbs_lt_factorial_mul_prod hk1 Z₀
              (fun w ↦ 2 ^ R_u w.castSucc) (fun w v ↦ hZ_lt w.castSucc v)).le
          · simp only [η, Fin.snoc_castSucc, Int.natAbs_mul, hs_natAbs, one_mul]
            have htr_det : (Z₀ᵀ.updateCol u₀ (-z_last)).det =
                (Z₀.updateRow u₀ (-z_last)).det := by
              have hmat : Z₀ᵀ.updateCol u₀ (-z_last) = (Z₀.updateRow u₀ (-z_last))ᵀ := by
                ext i j
                simp [Matrix.updateCol_apply, Matrix.updateRow_apply]
              rw [hmat, Matrix.det_transpose]
            rw [htr_det]
            let rowIdx : Fin k → Fin (k + 1) := fun w ↦
              if w = u₀ then Fin.last k else w.castSucc
            have hrowIdx_inj : Function.Injective rowIdx := by
              intro w₁ w₂ hEq
              dsimp only [rowIdx] at hEq
              split_ifs at hEq with h1 h2 h2
              · rw [h1, h2]
              · exact False.elim (Fin.castSucc_ne_last w₂ hEq.symm)
              · exact False.elim (Fin.castSucc_ne_last w₁ hEq)
              · exact Fin.castSucc_inj.mp hEq
            have hrowIdx_mem : ∀ w : Fin k, rowIdx w ∈ Finset.univ.erase u₀.castSucc := fun w ↦ by
              rw [Finset.mem_erase]
              refine ⟨?_, Finset.mem_univ _⟩
              dsimp only [rowIdx]
              split_ifs with hw
              · exact (Fin.castSucc_ne_last u₀).symm
              · exact fun hEq ↦ hw (Fin.castSucc_inj.mp hEq)
            have hbound_det : (Z₀.updateRow u₀ (-z_last)).det.natAbs ≤
                k.factorial * ∏ w : Fin k, 2 ^ R_u (rowIdx w) := by
              refine int_det_natAbs_le_factorial_mul_prod _ _ fun w v ↦ ?_
              by_cases hw : w = u₀
              · subst hw
                simpa [rowIdx, z_last] using (hZ_lt (Fin.last k) v).le
              · simpa [Z₀, hw, rowIdx] using (hZ_lt w.castSucc v).le
            have hprod_le : (∏ w : Fin k, 2 ^ R_u (rowIdx w)) ≤
                2 ^ (∑ w ∈ Finset.univ.erase u₀.castSucc, R_u w) := by
              rw [Finset.prod_pow_eq_pow_sum]
              refine Nat.pow_le_pow_right (by norm_num) ?_
              let emb : Fin k ↪ Fin (k + 1) := ⟨rowIdx, hrowIdx_inj⟩
              change (∑ i : Fin k, R_u (emb i)) ≤ _
              rw [← Finset.sum_map Finset.univ emb R_u]
              exact Finset.sum_le_sum_of_subset fun x hx ↦ by
                rcases Finset.mem_map.mp hx with ⟨w, _, rfl⟩
                exact hrowIdx_mem w
            exact hbound_det.trans (Nat.mul_le_mul_left _ hprod_le)
        have hμ_lt : (μ_loc u).natAbs < 2 ^ L_S := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          have h1 : D_row u * (η u).natAbs <
              2 ^ R_u u * (k.factorial * 2 ^ (∑ w ∈ Finset.univ.erase u, R_u w)) := by
            have hpos_rhs : 0 < k.factorial * 2 ^ (∑ w ∈ Finset.univ.erase u, R_u w) := by
              positivity
            exact (Nat.mul_le_mul_left _ hη_le).trans_lt
              (Nat.mul_lt_mul_of_pos_right (hDu_lt u) hpos_rhs)
          have hsum_Ru : R_u u + ∑ w ∈ Finset.univ.erase u, R_u w =
              ∑ w : Fin (k + 1), R_u w :=
            Finset.add_sum_erase Finset.univ R_u (Finset.mem_univ u)
          have hexp_le : k * k + ∑ w : Fin (k + 1), R_u w ≤ L_S := by
            have hk_sq : k * k ≤ (k + 1) * n :=
              Nat.mul_le_mul (Nat.le_succ k) hk_le_n
            have hRu_le : (∑ w : Fin (k + 1), R_u w) ≤
                ∑ w : Fin (k + 1), ∑ j : Fin n, ratBitSize (A (e w) j) := by
              refine Finset.sum_le_sum fun w _ ↦ ?_
              calc ∑ v : Fin k, (ratBitSize (A (e w) (T v)) - 1)
                  ≤ ∑ v : Fin k, ratBitSize (A (e w) (T v)) :=
                    Finset.sum_le_sum fun v _ ↦ Nat.sub_le _ 1
                _ = ∑ j ∈ Finset.univ.map T, ratBitSize (A (e w) j) :=
                    (Finset.sum_map Finset.univ T fun j ↦ ratBitSize (A (e w) j)).symm
                _ ≤ ∑ j : Fin n, ratBitSize (A (e w) j) :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
            have hLS_eq : L_S =
                (k + 1) * n + ∑ w : Fin (k + 1), ∑ j : Fin n, ratBitSize (A (e w) j) := by
              dsimp only [L_S, supp]
              rw [hlamStar_supp, Finset.sum_map, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            omega
          calc D_row u * (η u).natAbs
              < 2 ^ R_u u * (k.factorial * 2 ^ (∑ w ∈ Finset.univ.erase u, R_u w)) := h1
            _ ≤ 2 ^ R_u u * (2 ^ (k * k) * 2 ^ (∑ w ∈ Finset.univ.erase u, R_u w)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (factorial_le_two_pow_sq k))
            _ = 2 ^ (k * k + ∑ w : Fin (k + 1), R_u w) := by
                rw [← hsum_Ru, ← Nat.pow_add, ← Nat.pow_add]
                congr 1
                ring
            _ ≤ 2 ^ L_S := Nat.pow_le_pow_right (by norm_num) hexp_le
        have hsize : (μ_loc u).natAbs.size ≤ L_S := Nat.size_le.mpr hμ_lt
        omega
    have hactive_eq : (∑ i : Fin m, if lamStar i = 0 then 0 else ratBitSize (lamStar i)) =
        ∑ u : Fin (k + 1), ratBitSize (lamStar (e u)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ lamStar i ≠ 0)]
      have hnot : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ lamStar i ≠ 0),
          if lamStar i = 0 then 0 else ratBitSize (lamStar i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hz : lamStar i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
        simp [hz]
      rw [hnot, add_zero, hlamStar_supp, Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hne : lamStar (e u) ≠ 0 := by
        have hmem : e u ∈ Finset.univ.filter (fun i ↦ lamStar i ≠ 0) := by
          rw [hlamStar_supp]
          exact Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
        exact (Finset.mem_filter.mp hmem).2
      simp [hne]
    rw [hactive_eq]
    calc (∑ u : Fin (k + 1), ratBitSize (lamStar (e u)))
        ≤ ∑ _u : Fin (k + 1), (2 + L_S) := Finset.sum_le_sum fun u _ ↦ hbit_u u
      _ = (k + 1) * (2 + L_S) := by simp
      _ ≤ (n + 1) * (2 + L_S) := Nat.mul_le_mul_right _ (Nat.add_le_add_right hk_le_n 1)
  refine ⟨lamStar, ⟨fun i ↦ mul_nonneg hc_scale_pos.le (hray₀.1 i),
    by simp [lamStar, Matrix.mulVec_smul, hray₀.2.1],
    by simp [lamStar, dotProduct_smul, mul_neg_of_pos_of_neg hc_scale_pos hray₀.2.2]⟩,
    by rw [hlamStar_supp, Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega, ?_, ?_⟩
  · have hmul : (n + 1) * (2 + L_S) ≤ 6 * (n + 1) * L_S := by nlinarith
    exact hactive_le.trans hmul
  · have hLS_le_mat : L_S ≤ matBitSize A := by
      dsimp only [L_S]
      calc (∑ i ∈ supp, (n + ∑ j : Fin n, ratBitSize (A i j)))
          ≤ ∑ i : Fin m, (n + ∑ j : Fin n, ratBitSize (A i j)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = matBitSize A := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, matBitSize_def]
    have hmat_ge : 3 * m * n ≤ matBitSize A := by
      rw [matBitSize_def]
      have hsum_ge : 2 * (m * n) ≤ ∑ i : Fin m, ∑ j : Fin n, ratBitSize (A i j) := by
        calc 2 * (m * n)
            = ∑ _i : Fin m, ∑ _j : Fin n, 2 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
                ring
          _ ≤ ∑ i : Fin m, ∑ j : Fin n, ratBitSize (A i j) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ two_le_ratBitSize _
      nlinarith
    have hvec_le : vecBitSize lamStar ≤
        3 * m + ∑ i : Fin m, if lamStar i = 0 then 0 else ratBitSize (lamStar i) := by
      rw [vecBitSize_def]
      have h0 : ratBitSize 0 = 2 := by decide
      have hterm : ∀ i : Fin m,
          ratBitSize (lamStar i) ≤ (if lamStar i = 0 then 0 else ratBitSize (lamStar i)) + 2 := by
        intro i
        split_ifs with hi
        · rw [hi, h0]
        · omega
      calc m + ∑ i : Fin m, ratBitSize (lamStar i)
          ≤ m + ∑ i : Fin m, ((if lamStar i = 0 then 0 else ratBitSize (lamStar i)) + 2) := by
              gcongr with i
              exact hterm i
        _ = 3 * m + ∑ i : Fin m, if lamStar i = 0 then 0 else ratBitSize (lamStar i) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
              omega
    have hactive_mat :
        (∑ i : Fin m, if lamStar i = 0 then 0 else ratBitSize (lamStar i)) ≤
          (n + 1) * (2 + matBitSize A) :=
      hactive_le.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hLS_le_mat 2))
    have hmat_ge3 : 3 ≤ matBitSize A := by nlinarith
    have h3m_le : 3 * m ≤ n * matBitSize A := by nlinarith
    have h4_le : (n + 1) * (2 + matBitSize A) ≤ 4 * n * matBitSize A := by
      have hn1 : n + 1 ≤ 2 * n := by omega
      have hm2 : 2 + matBitSize A ≤ 2 * matBitSize A := by omega
      calc (n + 1) * (2 + matBitSize A)
          ≤ (2 * n) * (2 * matBitSize A) := Nat.mul_le_mul hn1 hm2
        _ = 4 * n * matBitSize A := by ring
    nlinarith

end FarkasRayBitSize

/-! ### Non-vacuity benchmark instances on `Fin 2` -/

section BenchmarkWitnesses

/-- Concrete `Fin 2` non-vacuity instance for `lp_max_ratBitSize_le`: maximizing $x_0 + x_1$ over
$x_0 \le 1/2$, $x_1 \le 1/2$ attains rational optimum $1$ of small bit-size. -/
theorem exists_lp_max_ratBitSize_fin_two :
    ∃ opt : ℚ,
      (∃ x : Fin 2 → ℚ, (1 : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ x ≤ (fun _ ↦ 1 / 2) ∧
        (fun _ ↦ (1 : ℚ)) ⬝ᵥ x = opt) ∧
      sSup ((fun x : Fin 2 → ℝ ↦ (fun _ ↦ ((1 : ℚ) : ℝ)) ⬝ᵥ x) ''
        {x : Fin 2 → ℝ | ((1 : Matrix (Fin 2) (Fin 2) ℚ).map (Rat.cast : ℚ → ℝ)) *ᵥ x ≤
          fun _ ↦ ((1 / 2 : ℚ) : ℝ)}) = (opt : ℝ) ∧
      ratBitSize opt ≤
        4 * (matBitSize (1 : Matrix (Fin 2) (Fin 2) ℚ) +
          vecBitSize (fun _ : Fin 2 ↦ (1 / 2 : ℚ)) +
          vecBitSize (fun _ : Fin 2 ↦ (1 : ℚ))) := by
  apply lp_max_ratBitSize_le (by omega)
  · refine ⟨fun _ ↦ 0, fun i ↦ ?_⟩
    simp [Matrix.mulVec]
  · refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h0 : x 0 ≤ 1 / 2 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx 0
    have h1 : x 1 ≤ 1 / 2 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx 1
    simp only [dotProduct, Fin.sum_univ_two, Rat.cast_one, one_mul]
    linarith

/-- Concrete `Fin 2` non-vacuity instance for `exists_small_farkas_ray` on an infeasible 2-row
system $x_0 \le 0$, $-x_0 \le -1$ in $\mathbb{Q}^2$. -/
theorem exists_small_farkas_ray_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; -1, 0]
    let b : Fin 2 → ℚ := ![0, -1]
    ∃ lamStar : Fin 2 → ℚ,
      ((∀ i, 0 ≤ lamStar i) ∧ Aᵀ *ᵥ lamStar = 0 ∧ b ⬝ᵥ lamStar < 0) ∧
      (Finset.univ.filter fun i ↦ lamStar i ≠ 0).card ≤ 3 ∧
      vecBitSize lamStar ≤ 16 * matBitSize A := by
  intro A b
  have hfeas : ∃ lam : Fin 2 → ℚ, (∀ i, 0 ≤ lam i) ∧ Aᵀ *ᵥ lam = 0 ∧ b ⬝ᵥ lam < 0 := by
    refine ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
    · ext j
      fin_cases j <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [b, dotProduct, Fin.sum_univ_two]
  obtain ⟨lamStar, hray, hcard, _, hdense⟩ := exists_small_farkas_ray (by omega) A b hfeas
  exact ⟨lamStar, hray, hcard, by simpa [Nat.mul_assoc] using hdense⟩

end BenchmarkWitnesses

end Papers.arxiv_2006_04124
