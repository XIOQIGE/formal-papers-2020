module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thai Luan, "Efficient exponential
   Runge--Kutta methods of high order: construction and implementation", arXiv:2009.12714v1,
   https://arxiv.org/abs/2009.12714. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_12714.Schemes

import all Papers.arxiv_2009_12714.Defs

/-!
# Source Discrepancies and Counterexample Disproofs

Formal disproofs of the confirmed typographical discrepancies in Vu Thai Luan, *"Efficient
exponential Runge--Kutta methods of high order: construction and implementation"*
(`arXiv:2009.12714v1`, BIT Numer. Math. 61 (2021), DOI `10.1007/s10543-020-00834-z`):

1. `expRK3s3` raw step formula (`Efficient_expRK_revised.tex:209`, equation `(2.6)`): writes
   `D_{n2}` instead of `D_{n3}`, violating Condition 1 (`c₂ ≠ 2/3`), weakened Condition 3
   (`0 ≤ c₂`, `c₂ ≠ 2/3`), and Condition 3 (`c₂ ≠ 0`, even when `c₂ = 2/3`).
2. `expRK5s10` raw stage `U_{nq}` (`Efficient_expRK_revised.tex:636, 828`): writes `+ β₅`
   instead of `- β₅`, making `ψ_{3,q}(0) ≠ 0` for `q ∈ {8, 9, 10}` and violating Condition 5.
3. `expRK5s10` raw implementation step (v) (`Efficient_expRK_revised.tex:834`): omits the
   leading minus sign on the `φ₃` combination, disagreeing with `expRK5s10Concrete.step`.
4. `expRK4s5` raw implementation step (vi) (`Efficient_expRK_revised.tex:744`): writes
   `-d_4 + 5 d_5` instead of `-d_4 + 4 d_5`, disagreeing with `expRK4s5Tableau.step`.
5. `expRK4s6` raw implementation step (iii) (`Efficient_expRK_revised.tex:756`): omits the
   factor `2` in the `φ₃` slot, disagreeing with `expRK4s6Concrete.stage` at stage index `4`.
6. `expRK5s8` raw implementation steps (ii)–(v) (`Efficient_expRK_revised.tex:771,774,777,780`):
   omit the scalar factors `1/2`, `1/8`, `1/2`, and `(1/25, 1/125)` from `(2.8)`
   (`:231–238`), disagreeing with `expRK5s8Tableau.stage` at stage indices `2`–`5`.
-/

public section

namespace Papers.arxiv_2009_12714

open MeasureTheory NormedSpace NumericalAnalysis TauCeti.Semigroups
open scoped BigOperators

/-! ### 1. Disproofs for Raw `expRK3s3` -/

section ExpRK3s3Errata

/-- Every scale appearing in `expRK3s3RawTableau c₂` is nonnegative. -/
theorem raw_expRK3s3_hasNonnegScales (c₂ : ℝ) : (expRK3s3RawTableau c₂).HasNonnegScales := by
  refine ExpRKTableau.hasNonnegScales_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp; norm_num
  · fin_cases i <;> simp

/-- For `0 ≤ c₂ ≤ 1`, all nodes of `expRK3s3RawTableau c₂` lie in `[0, 1]`. -/
theorem raw_expRK3s3_hasUnitNodes {c₂ : ℝ} (hc₀ : 0 ≤ c₂) (hc₁ : c₂ ≤ 1) :
    (expRK3s3RawTableau c₂).HasUnitNodes := by
  rw [ExpRKTableau.hasUnitNodes_iff]
  exact fun i ↦ by fin_cases i <;> simp <;> constructor <;> linarith

/-- For `c₂ ≠ 2 / 3`, the raw `expRK3s3` tableau fails stiff order Condition 1. -/
theorem raw_expRK3s3_not_cond1 {c₂ : ℝ} (hc₂ : c₂ ≠ 2 / 3) :
    ¬ ExpRKTableau.Cond1.{0} (expRK3s3RawTableau c₂) := by
  intro hcond
  have h0 : ((expRK3s3RawTableau c₂).psi 2).eval (0 : ℝ) = 0 := hcond (0 : ℝ)
  rw [ExpRKTableau.psi_eval, Fin.sum_univ_three] at h0
  simp at h0
  exact absurd (by linarith) hc₂

/-- For `0 ≤ c₂` and `c₂ ≠ 2 / 3`, the raw `expRK3s3` tableau fails weakened Condition 3. -/
theorem raw_expRK3s3_not_weakCond3 {c₂ : ℝ} (hc₀ : 0 ≤ c₂) (hc₂ : c₂ ≠ 2 / 3) :
    ¬ (expRK3s3RawTableau c₂).WeakCond 3 := by
  intro hw
  rw [ExpRKTableau.weakCond_iff, ExpRKTableau.psi_scalarZero, Fin.sum_univ_three] at hw
  simp [PhiWeight.scalarZero_phi, PhiWeight.scalarZero_zero, Nat.factorial] at hw
  exact hc₂ ((sq_eq_sq₀ hc₀ (by norm_num)).mp (by linarith))

/-- For every `c₂ ≠ 0` (including `c₂ = 2 / 3`), the raw `expRK3s3` tableau fails Condition 3. -/
theorem raw_expRK3s3_not_cond3 {c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    ¬ ExpRKTableau.Cond3.{0} (expRK3s3RawTableau c₂) := by
  intro hcond
  have h0 :
      ∑ i : Fin 3, ((expRK3s3RawTableau c₂).b i).eval (0 : ℝ) * (1 : ℝ) *
        ((expRK3s3RawTableau c₂).psiStage 2 i).eval (0 : ℝ) = 0 :=
    hcond (0 : ℝ) (1 : ℝ)
  rw [Fin.sum_univ_three, ExpRKTableau.psiStage_eval, ExpRKTableau.psiStage_eval,
    ExpRKTableau.psiStage_eval] at h0
  simp at h0
  nlinarith [sq_pos_of_ne_zero hc₂]

/-- Explicit witness at `c₂ = 1 / 2`: `expRK3s3RawTableau (1 / 2)` satisfies all standing
tableau invariants while failing Condition 1, weakened Condition 3, and Condition 3. -/
theorem raw_expRK3s3_witness_half :
    let T := expRK3s3RawTableau (1 / 2)
    T.IsExplicit ∧ T.HasNonnegScales ∧ T.HasUnitNodes ∧
      ¬ ExpRKTableau.Cond1.{0} T ∧ ¬ T.WeakCond 3 ∧ ¬ ExpRKTableau.Cond3.{0} T := by
  refine ⟨expRK3s3RawTableau_isExplicit (1 / 2), raw_expRK3s3_hasNonnegScales (1 / 2),
    raw_expRK3s3_hasUnitNodes (by norm_num) (by norm_num),
    raw_expRK3s3_not_cond1 (by norm_num),
    raw_expRK3s3_not_weakCond3 (by norm_num) (by norm_num),
    raw_expRK3s3_not_cond3 (by norm_num)⟩

end ExpRK3s3Errata

/-! ### 2. Disproofs for Raw `expRK5s10` Stage `U_{nq}` (`+ β₅` Typo) -/

section ExpRK5s10StageErrata

private theorem sum_univ_ten {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_eight]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue]
  abel

private theorem lagrange_sq_sums {x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (x ^ 2 / 2 * alphaCoeff x y z + y ^ 2 / 2 * alphaCoeff y x z +
        z ^ 2 / 2 * alphaCoeff z x y = 0) ∧
      (x ^ 2 / 2 * betaCoeff x y z + y ^ 2 / 2 * betaCoeff y x z +
        z ^ 2 / 2 * betaCoeff z x y = -1) ∧
      (x ^ 2 / 2 * gammaCoeff x y z + y ^ 2 / 2 * gammaCoeff y x z +
        z ^ 2 / 2 * gammaCoeff z x y = 0) := by
  have h1 := sub_ne_zero.mpr hxy; have h2 := sub_ne_zero.mpr hxz
  have h3 := sub_ne_zero.mpr hxy.symm; have h4 := sub_ne_zero.mpr hyz
  have h5 := sub_ne_zero.mpr hxz.symm; have h6 := sub_ne_zero.mpr hyz.symm
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [alphaCoeff_apply, betaCoeff_apply, gammaCoeff_apply]; field_simp; ring)

private theorem lagrange_cube_sums {x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (x ^ 3 * alphaCoeff x y z + y ^ 3 * alphaCoeff y x z + z ^ 3 * alphaCoeff z x y = 0) ∧
      (x ^ 3 * betaCoeff x y z + y ^ 3 * betaCoeff y x z + z ^ 3 * betaCoeff z x y = 0) ∧
      (x ^ 3 * gammaCoeff x y z + y ^ 3 * gammaCoeff y x z + z ^ 3 * gammaCoeff z x y = 6) := by
  have h1 := sub_ne_zero.mpr hxy; have h2 := sub_ne_zero.mpr hxz
  have h3 := sub_ne_zero.mpr hxy.symm; have h4 := sub_ne_zero.mpr hyz
  have h5 := sub_ne_zero.mpr hxz.symm; have h6 := sub_ne_zero.mpr hyz.symm
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [alphaCoeff_apply, betaCoeff_apply, gammaCoeff_apply]; field_simp; ring)

private theorem raw_psi3_combine {cq c₅ c₆ c₇ : ℝ}
    (h56 : c₅ ≠ c₆) (h57 : c₅ ≠ c₇) (h67 : c₆ ≠ c₇) :
    cq ^ 2 / 2 * (c₅ ^ 2 / 2 * alphaCoeff c₅ c₆ c₇ + c₆ ^ 2 / 2 * alphaCoeff c₆ c₅ c₇ +
        c₇ ^ 2 / 2 * alphaCoeff c₇ c₅ c₆) +
      cq ^ 3 / 6 * (c₅ ^ 2 / 2 * betaCoeff c₅ c₆ c₇ - c₆ ^ 2 / 2 * betaCoeff c₆ c₅ c₇ -
        c₇ ^ 2 / 2 * betaCoeff c₇ c₅ c₆ - 1) +
      cq ^ 4 / 24 * (c₅ ^ 2 / 2 * gammaCoeff c₅ c₆ c₇ + c₆ ^ 2 / 2 * gammaCoeff c₆ c₅ c₇ +
        c₇ ^ 2 / 2 * gammaCoeff c₇ c₅ c₆) =
      (cq ^ 3 * c₅ * (c₆ + c₇)) / (3 * (c₅ - c₆) * (c₅ - c₇)) := by
  obtain ⟨ha, hb, hg⟩ := lagrange_sq_sums h56 h57 h67
  have h1 := sub_ne_zero.mpr h56; have h2 := sub_ne_zero.mpr h57
  have hsplit :
      c₅ ^ 2 / 2 * betaCoeff c₅ c₆ c₇ - c₆ ^ 2 / 2 * betaCoeff c₆ c₅ c₇ -
        c₇ ^ 2 / 2 * betaCoeff c₇ c₅ c₆ = c₅ ^ 2 * betaCoeff c₅ c₆ c₇ -
          (c₅ ^ 2 / 2 * betaCoeff c₅ c₆ c₇ + c₆ ^ 2 / 2 * betaCoeff c₆ c₅ c₇ +
            c₇ ^ 2 / 2 * betaCoeff c₇ c₅ c₆) := by ring
  rw [ha, hsplit, hb, hg]; simp only [betaCoeff_apply]; field_simp; ring

private theorem raw_expRK5s10_psiStage3_eval_zero (c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ)
    (h56 : c₅ ≠ c₆) (h57 : c₅ ≠ c₇) (h67 : c₆ ≠ c₇)
    {q : Fin 10} (hq : q = 7 ∨ q = 8 ∨ q = 9) :
    let T := expRK5s10RawTableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
    (T.psiStage 3 q).eval (0 : ℝ) =
      (T.c q ^ 3 * c₅ * (c₆ + c₇)) / (3 * (c₅ - c₆) * (c₅ - c₇)) := by
  dsimp only
  have h2f : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  have h3f : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  have h4f : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
  rcases hq with rfl | rfl | rfl <;>
    · rw [ExpRKTableau.psiStage_eval, sum_univ_ten]
      simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.mod_succ,
        Nat.reduceMod, Nat.ofNat_pos, Nat.reduceLT, Nat.lt_add_one, lt_self_iff_false,
        ↓reduceIte, Fin.reduceEq, false_or, or_self, or_false, and_false,
        expRK5s10RawTableau_c, expRK5s10RawTableau_a_of_ne, expRK5s10RawTableau_a_four,
        expRK5s10Tableau_a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        PhiWeight.eval_at_zero_real, PhiWeight.scalarZero_add, PhiWeight.scalarZero_phi,
        PhiWeight.scalarZero_zero, phiSeries_apply_zero_field, smul_eq_mul, mul_zero,
        add_zero, zero_add, neg_mul, Nat.add_one_sub_one, Nat.succ_eq_add_one,
        Nat.reduceAdd, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        h2f, h3f, h4f]
      refine (Eq.trans ?_ (raw_psi3_combine h56 h57 h67)); ring

/-- Nonnegativity of argument scales for `expRK5s10RawTableau` under nonnegative nodes. -/
theorem raw_expRK5s10_hasNonnegScales {c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ}
    (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hc₅ : 0 ≤ c₅) (hc₆ : 0 ≤ c₆) (hc₇ : 0 ≤ c₇)
    (hc₈ : 0 ≤ c₈) (hc₉ : 0 ≤ c₉) (hc₁₀ : 0 ≤ c₁₀) :
    (expRK5s10RawTableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).HasNonnegScales := by
  have hbase := expRK5s10Tableau_hasNonnegScales (c₂ := c₂) hc₃ hc₄ hc₅ hc₆ hc₇ hc₈ hc₉ hc₁₀
  refine ExpRKTableau.hasNonnegScales_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases h : (i = 7 ∨ i = 8 ∨ i = 9) ∧ j = 4
    · rcases h with ⟨hi, rfl⟩
      rw [expRK5s10RawTableau_a_four (hi := hi)]
      rcases hi with rfl | rfl | rfl <;>
        exact PhiWeight.hasNonnegScales_add (PhiWeight.hasNonnegScales_add
          (PhiWeight.hasNonnegScales_phi (by simp [*]))
          (PhiWeight.hasNonnegScales_phi (by simp [*])))
          (PhiWeight.hasNonnegScales_phi (by simp [*]))
    · rw [expRK5s10RawTableau_a_of_ne (h := h)]; exact hbase.1 i j
  · rw [expRK5s10RawTableau_b]; exact hbase.2 i

/-- For any admissible positive distinct nodes `c₅, c₆, c₇` and nonzero `c_q` (`q ∈ {7, 8, 9}`),
the raw `expRK5s10` internal stage defect weight `ψ_{3,q}(0)` is nonzero. -/
theorem raw_expRK5s10_psiStage3_ne_zero {c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ}
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆) (hc₇ : 0 < c₇)
    (h56 : c₅ ≠ c₆) (h57 : c₅ ≠ c₇) (h67 : c₆ ≠ c₇)
    {q : Fin 10} (hq : q = 7 ∨ q = 8 ∨ q = 9)
    (hcq : (expRK5s10RawTableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).c q ≠ 0) :
    ((expRK5s10RawTableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).psiStage 3 q).eval (0 : ℝ) ≠ 0 := by
  rw [raw_expRK5s10_psiStage3_eval_zero c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ h56 h57 h67 hq]
  have hden : 3 * (c₅ - c₆) * (c₅ - c₇) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h56)) (sub_ne_zero.mpr h57)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hcq) hc₅.ne')
    (add_pos hc₆ hc₇).ne') hden

/-- For all admissible positive distinct nodes `(c₅, c₆, c₇)` and `(c₈, c₉, c₁₀)`, the raw
`expRK5s10` tableau fails stiff order Condition 5 at `Z = 0, J = 1 : ℝ`. -/
theorem raw_expRK5s10_not_cond5 {c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ}
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆) (hc₇ : 0 < c₇)
    (h56 : c₅ ≠ c₆) (h57 : c₅ ≠ c₇) (h67 : c₆ ≠ c₇)
    (h89 : c₈ ≠ c₉) (h810 : c₈ ≠ c₁₀) (h910 : c₉ ≠ c₁₀) :
    ¬ ExpRKTableau.Cond5.{0} (expRK5s10RawTableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀) := by
  intro hcond
  have h0 :
      ∑ i : Fin 10, ((expRK5s10RawTableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).b i).eval (0 : ℝ) *
        (1 : ℝ) *
        ((expRK5s10RawTableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).psiStage 3 i).eval (0 : ℝ) = 0 :=
    hcond (0 : ℝ) (1 : ℝ)
  have h2f : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  have h3f : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  have h4f : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
  have hp7 := raw_expRK5s10_psiStage3_eval_zero c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
    h56 h57 h67 (q := 7) (Or.inl rfl)
  have hp8 := raw_expRK5s10_psiStage3_eval_zero c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
    h56 h57 h67 (q := 8) (Or.inr (Or.inl rfl))
  have hp9 := raw_expRK5s10_psiStage3_eval_zero c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
    h56 h57 h67 (q := 9) (Or.inr (Or.inr rfl))
  rw [sum_univ_ten, hp7, hp8, hp9] at h0
  simp only [expRK5s10RawTableau_b, expRK5s10RawTableau_c, expRK5s10Tableau_b,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    PhiWeight.eval_zero, zero_mul, add_zero, zero_add, mul_one,
    PhiWeight.eval_add, PhiWeight.eval_at_zero_real,
    PhiWeight.scalarZero_phi, h2f, h3f, h4f] at h0
  obtain ⟨ha, hb, hg⟩ := lagrange_cube_sums h89 h810 h910
  set K : ℝ := (c₅ * (c₆ + c₇)) / (3 * (c₅ - c₆) * (c₅ - c₇))
  have hK : K ≠ 0 := by
    dsimp only [K]
    exact div_ne_zero (mul_ne_zero hc₅.ne' (add_pos hc₆ hc₇).ne')
      (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h56)) (sub_ne_zero.mpr h57))
  have hK0 : K * (1 / 4 : ℝ) = 0 := by
    linear_combination h0 - (K / 2) * ha + (K / 6) * hb - (K / 24) * hg
  exact mul_ne_zero hK (by norm_num) hK0

/-- Concrete specialization of `raw_expRK5s10_psiStage3_ne_zero` and `raw_expRK5s10_not_cond5`
to the paper's chosen nodes `(1/2, 1/2, 1/3, 1/2, 1/3, 1/4, 3/10, 3/4, 1)`, together with
explicit admissibility checks. -/
theorem raw_expRK5s10_concrete_not_cond5 :
    let T := expRK5s10RawTableau
      (1 / 2) (1 / 2) (1 / 3) (1 / 2) (1 / 3) (1 / 4) (3 / 10) (3 / 4) 1
    T.IsExplicit ∧ T.HasNonnegScales ∧ T.HasUnitNodes ∧
      (∀ q : Fin 10, (q = 7 ∨ q = 8 ∨ q = 9) → (T.psiStage 3 q).eval (0 : ℝ) ≠ 0) ∧
      ¬ ExpRKTableau.Cond5.{0} T := by
  refine ⟨expRK5s10RawTableau_isExplicit _ _ _ _ _ _ _ _ _, ?_, ?_, fun q hq ↦ ?_, ?_⟩
  · apply raw_expRK5s10_hasNonnegScales <;> norm_num
  · rw [ExpRKTableau.hasUnitNodes_iff]; exact fun i ↦ by fin_cases i <;> simp <;> norm_num
  · refine raw_expRK5s10_psiStage3_ne_zero (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hq ?_
    rcases hq with rfl | rfl | rfl <;> simp
  · apply raw_expRK5s10_not_cond5 <;> norm_num

end ExpRK5s10StageErrata

/-! ### 3. Disproofs for Raw §5 `phipm` Implementation Formulas -/

section PhipmImplErrata

private theorem phipmComb_zero_fin4 (ρ : ℝ) (v₀ v₁ v₂ v₃ : ℝ) :
    phipmComb ((1 : ℝ) • (0 : ℝ →L[ℝ] ℝ)) ρ ![v₀, v₁, v₂, v₃] =
      v₀ + ρ * v₁ + ρ ^ 2 / 2 * v₂ + ρ ^ 3 / 6 * v₃ := by
  rw [phipmComb_smul, Fin.sum_univ_four]
  simp [smul_zero, Nat.factorial]; simp only [Rat.smul_def]; norm_num; ring

private theorem phipmComb_zero_fin5 (ρ : ℝ) (v₀ v₁ v₂ v₃ v₄ : ℝ) :
    phipmComb ((1 : ℝ) • (0 : ℝ →L[ℝ] ℝ)) ρ ![v₀, v₁, v₂, v₃, v₄] =
      v₀ + ρ * v₁ + ρ ^ 2 / 2 * v₂ + ρ ^ 3 / 6 * v₃ + ρ ^ 4 / 24 * v₄ := by
  rw [phipmComb_smul, Fin.sum_univ_five]
  simp [smul_zero, Nat.factorial]; simp only [Rat.smul_def]; norm_num; ring

/-- Non-degeneracy of active stage defects `D_{n5}, D_{n6}, D_{n7}, D_{n8}, D_{n9}, D_{n10}` for
`expRK5s10Concrete` on `E = ℝ, A = 0, g t u = t^2, t₀ = 0, h = 1, u₀ = 0`. -/
theorem raw_expRK5s10_impl_defect_ne_zero :
    let T := expRK5s10Concrete
    let A : ℝ →L[ℝ] ℝ := 0
    let g : ℝ → ℝ → ℝ := fun t _ ↦ t ^ 2
    let d := fun j ↦ (1 : ℝ) • T.stageDefect A g 0 1 0 j
    d 4 = 1 / 4 ∧ d 5 = 1 / 9 ∧ d 6 = 1 / 16 ∧ d 7 = 9 / 100 ∧ d 8 = 9 / 16 ∧ d 9 = 1 ∧
      d 4 ≠ 0 ∧ d 5 ≠ 0 ∧ d 6 ≠ 0 ∧ d 7 ≠ 0 ∧ d 8 ≠ 0 ∧ d 9 ≠ 0 := by
  dsimp only
  simp only [ExpRKTableau.stageDefect_def, expRK5s10Concrete_def, expRK5s10Tableau_c]
  norm_num

/-- Raw `expRK5s10` implementation step (iv) (with `+ β₅ d₅` in place of `- β₅ d₅`) disagrees
with `expRK5s10Concrete.stage` at stage index `7` (`U_{n8}`) on
`E = ℝ, A = 0, g t u = t^2, t₀ = 0, h = 1, u₀ = 0`. -/
theorem raw_expRK5s10_impl_iv_ne_stage :
    let T := expRK5s10Concrete
    let A : ℝ →L[ℝ] ℝ := 0
    let g : ℝ → ℝ → ℝ := fun t _ ↦ t ^ 2
    let d := fun j ↦ (1 : ℝ) • T.stageDefect A g 0 1 0 j
    let V : Fin 5 → ℝ := ![0, (1 : ℝ) • (A 0 + g 0 0),
      alphaCoeff (1 / 2) (1 / 3) (1 / 4) • d 4 + alphaCoeff (1 / 3) (1 / 2) (1 / 4) • d 5 +
        alphaCoeff (1 / 4) (1 / 2) (1 / 3) • d 6,
      betaCoeff (1 / 2) (1 / 3) (1 / 4) • d 4 - betaCoeff (1 / 3) (1 / 2) (1 / 4) • d 5 -
        betaCoeff (1 / 4) (1 / 2) (1 / 3) • d 6,
      gammaCoeff (1 / 2) (1 / 3) (1 / 4) • d 4 + gammaCoeff (1 / 3) (1 / 2) (1 / 4) • d 5 +
        gammaCoeff (1 / 4) (1 / 2) (1 / 3) • d 6]
    (0 : ℝ) + phipmComb ((1 : ℝ) • A) (T.c 7) V ≠ T.stage A g 0 1 0 7 := by
  dsimp only
  have hst := expRK5s10_phipm_iv (1 / 2) (1 / 2) (1 / 3) (1 / 2) (1 / 3) (1 / 4)
    (3 / 10) (3 / 4) 1 (0 : ℝ →L[ℝ] ℝ) (fun t _ ↦ t ^ 2) 0 1 0 (q := 7) (Or.inl rfl)
  rw [← expRK5s10Concrete_def] at hst; rw [← hst]
  obtain ⟨hd4, hd5, hd6, _⟩ := raw_expRK5s10_impl_defect_ne_zero
  dsimp only at hd4 hd5 hd6; simp only [phipmComb_zero_fin5]; rw [hd4, hd5, hd6]
  simp only [expRK5s10Concrete_def, expRK5s10Tableau_c, alphaCoeff_apply, betaCoeff_apply,
    gammaCoeff_apply, zero_apply, zero_add, smul_eq_mul, Matrix.cons_val]
  norm_num

/-- Raw `expRK5s10` implementation step (v) (with `+ (β₈ d₈ + β₉ d₉ + β₁₀ d₁₀)` in place of
`-(β₈ d₈ + β₉ d₉ + β₁₀ d₁₀)`) disagrees with `expRK5s10Concrete.step` on
`E = ℝ, A = 0, g t u = t^2, t₀ = 0, h = 1, u₀ = 0`. -/
theorem raw_expRK5s10_impl_v_ne_step :
    let T := expRK5s10Concrete
    let A : ℝ →L[ℝ] ℝ := 0
    let g : ℝ → ℝ → ℝ := fun t _ ↦ t ^ 2
    let d := fun j ↦ (1 : ℝ) • T.stageDefect A g 0 1 0 j
    let V : Fin 5 → ℝ := ![0, (1 : ℝ) • (A 0 + g 0 0),
      alphaCoeff (3 / 10) (3 / 4) 1 • d 7 + alphaCoeff (3 / 4) (3 / 10) 1 • d 8 +
        alphaCoeff 1 (3 / 10) (3 / 4) • d 9,
      betaCoeff (3 / 10) (3 / 4) 1 • d 7 + betaCoeff (3 / 4) (3 / 10) 1 • d 8 +
        betaCoeff 1 (3 / 10) (3 / 4) • d 9,
      gammaCoeff (3 / 10) (3 / 4) 1 • d 7 + gammaCoeff (3 / 4) (3 / 10) 1 • d 8 +
        gammaCoeff 1 (3 / 10) (3 / 4) • d 9]
    (0 : ℝ) + phipmComb ((1 : ℝ) • A) 1 V ≠ T.step A g 0 1 0 := by
  dsimp only
  have hstep := expRK5s10_phipm_v (1 / 2) (1 / 2) (1 / 3) (1 / 2) (1 / 3) (1 / 4)
    (3 / 10) (3 / 4) 1 (0 : ℝ →L[ℝ] ℝ) (fun t _ ↦ t ^ 2) 0 1 0
  rw [← expRK5s10Concrete_def] at hstep; rw [← hstep]
  obtain ⟨_, _, _, hd7, hd8, hd9, _⟩ := raw_expRK5s10_impl_defect_ne_zero
  dsimp only at hd7 hd8 hd9; simp only [phipmComb_zero_fin5]; rw [hd7, hd8, hd9]
  simp only [alphaCoeff_apply, betaCoeff_apply, gammaCoeff_apply, zero_apply, zero_add,
    smul_eq_mul]
  norm_num

/-- Non-degeneracy of the active stage defects `D_{n4}, D_{n5}` for `expRK4s5Tableau` on
`E = ℝ, A = 0, g t u = t, t₀ = 0, h = 1, u₀ = 0`. -/
theorem raw_expRK4s5_impl_vi_defect_ne_zero :
    let A : ℝ →L[ℝ] ℝ := 0
    let g : ℝ → ℝ → ℝ := fun t _ ↦ t
    let d := fun j ↦ (1 : ℝ) • expRK4s5Tableau.stageDefect A g 0 1 0 j
    d 3 = 1 ∧ d 4 = 1 / 2 ∧ d 3 ≠ 0 ∧ d 4 ≠ 0 := by
  dsimp only; simp only [ExpRKTableau.stageDefect_def, expRK4s5Tableau_c]; norm_num

/-- Raw `expRK4s5` implementation step (vi) (with `-d_4 + 5 d_5` in place of `-d_4 + 4 d_5`)
disagrees with `expRK4s5Tableau.step` on `E = ℝ, A = 0, g t u = t, t₀ = 0, h = 1, u₀ = 0`. -/
theorem raw_expRK4s5_impl_vi_ne_step :
    let A : ℝ →L[ℝ] ℝ := 0
    let g : ℝ → ℝ → ℝ := fun t _ ↦ t
    let d := fun j ↦ (1 : ℝ) • expRK4s5Tableau.stageDefect A g 0 1 0 j
    let V : Fin 4 → ℝ := ![0, (1 : ℝ) • (A 0 + g 0 0),
      -d 3 + (5 : ℝ) • d 4, (4 : ℝ) • d 3 - (8 : ℝ) • d 4]
    (0 : ℝ) + phipmComb ((1 : ℝ) • A) 1 V ≠ expRK4s5Tableau.step A g 0 1 0 := by
  dsimp only; rw [← expRK4s5_phipm_vi (0 : ℝ →L[ℝ] ℝ) (fun t _ ↦ t) 0 1 0]
  obtain ⟨hd3, hd4, _⟩ := raw_expRK4s5_impl_vi_defect_ne_zero
  dsimp only at hd3 hd4; simp only [phipmComb_zero_fin4]; rw [hd3, hd4]; norm_num

/-- Non-degeneracy of the active stage defects `D_{n3}, D_{n4}` and the `φ₃` combination for
`expRK4s6Concrete` on `E = ℝ, A = 0, g t u = t^2, t₀ = 0, h = 1, u₀ = 0`. -/
theorem raw_expRK4s6_impl_iii_defect_ne_zero :
    let T := expRK4s6Concrete
    let A : ℝ →L[ℝ] ℝ := 0
    let g : ℝ → ℝ → ℝ := fun t _ ↦ t ^ 2
    let c₃ : ℝ := 1 / 2
    let c₄ : ℝ := 1 / 3
    let d := fun j ↦ (1 : ℝ) • T.stageDefect A g 0 1 0 j
    d 2 = 1 / 4 ∧ d 3 = 1 / 9 ∧ d 2 ≠ 0 ∧ d 3 ≠ 0 ∧
      (1 / ((c₃ - c₄) * c₃)) • d 2 - (1 / ((c₃ - c₄) * c₄)) • d 3 ≠ 0 := by
  dsimp only
  simp only [ExpRKTableau.stageDefect_def, expRK4s6Concrete_def, expRK4s6Tableau_c]
  norm_num

/-- Raw `expRK4s6` implementation step (iii) (missing the factor `2` in the `φ₃` component)
disagrees with `expRK4s6Concrete.stage` at stage index `4` on
`E = ℝ, A = 0, g t u = t^2, t₀ = 0, h = 1, u₀ = 0`. -/
theorem raw_expRK4s6_impl_iii_ne_stage :
    let T := expRK4s6Concrete
    let A : ℝ →L[ℝ] ℝ := 0
    let g : ℝ → ℝ → ℝ := fun t _ ↦ t ^ 2
    let c₃ : ℝ := 1 / 2
    let c₄ : ℝ := 1 / 3
    let d := fun j ↦ (1 : ℝ) • T.stageDefect A g 0 1 0 j
    let V : Fin 4 → ℝ := ![0, (1 : ℝ) • (A 0 + g 0 0),
      (-c₄ / ((c₃ - c₄) * c₃)) • d 2 + (c₃ / ((c₃ - c₄) * c₄)) • d 3,
      (1 / ((c₃ - c₄) * c₃)) • d 2 - (1 / ((c₃ - c₄) * c₄)) • d 3]
    (0 : ℝ) + phipmComb ((1 : ℝ) • A) (T.c 4) V ≠ T.stage A g 0 1 0 4 := by
  dsimp only
  have hst := expRK4s6_phipm_iii (1 / 2) (1 / 2) (1 / 3) (5 / 6) (1 / 3)
    (0 : ℝ →L[ℝ] ℝ) (fun t _ ↦ t ^ 2) 0 1 0 (j := 4) (Or.inl rfl)
  rw [← expRK4s6Concrete_def] at hst; rw [← hst]
  obtain ⟨hd2, hd3, _⟩ := raw_expRK4s6_impl_iii_defect_ne_zero
  dsimp only at hd2 hd3; simp only [phipmComb_zero_fin4]; rw [hd2, hd3]
  simp only [expRK4s6Concrete_def, expRK4s6Tableau_c, zero_apply, zero_add, smul_eq_mul]
  norm_num

/-- Non-degeneracy of the active stage defects `D_{n2}, D_{n3}, D_{n4}, D_{n5}` for
`expRK5s8Tableau` on `E = ℝ, A = 0, g t u = t, t₀ = 0, h = 1, u₀ = 0`. -/
theorem raw_expRK5s8_impl_defect_ne_zero :
    let A : ℝ →L[ℝ] ℝ := 0
    let g : ℝ → ℝ → ℝ := fun t _ ↦ t
    let d := fun j ↦ (1 : ℝ) • expRK5s8Tableau.stageDefect A g 0 1 0 j
    d 1 = 1 / 2 ∧ d 2 = 1 / 2 ∧ d 3 = 1 / 4 ∧ d 4 = 1 / 2 ∧
      d 1 ≠ 0 ∧ d 2 ≠ 0 ∧ d 3 ≠ 0 ∧ d 4 ≠ 0 := by
  dsimp only; simp only [ExpRKTableau.stageDefect_def, expRK5s8Tableau_c]; norm_num

/-- Raw `expRK5s8` implementation step (ii) (`Efficient_expRK_revised.tex:771`, writing `d₂ / c₃²`
and omitting factor `1/2` from `:231`) disagrees with `expRK5s8Tableau.stage` at index `2` on
`E = ℝ, A = 0, g t u = t, t₀ = 0, h = 1, u₀ = 0`. -/
theorem raw_expRK5s8_impl_ii_ne_stage :
    let A : ℝ →L[ℝ] ℝ := 0
    let g : ℝ → ℝ → ℝ := fun t _ ↦ t
    let d := fun j ↦ (1 : ℝ) • expRK5s8Tableau.stageDefect A g 0 1 0 j
    let V : Fin 3 → ℝ := ![0, (1 : ℝ) • (A 0 + g 0 0), ((1 / 2 : ℝ) ^ 2)⁻¹ • d 1]
    (0 : ℝ) + phipmComb ((1 : ℝ) • A) (1 / 2) V ≠ expRK5s8Tableau.stage A g 0 1 0 2 := by
  dsimp only; rw [← expRK5s8_phipm_ii (0 : ℝ →L[ℝ] ℝ) (fun t _ ↦ t) 0 1 0]
  obtain ⟨hd1, _⟩ := raw_expRK5s8_impl_defect_ne_zero
  dsimp only at hd1; simp only [one_smul] at hd1
  rw [phipmComb_smul, phipmComb_smul, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [smul_zero, Nat.factorial, hd1]; norm_num

/-- Raw `expRK5s8` implementation step (iii) (`Efficient_expRK_revised.tex:774`, writing `d₃ / c₄²`
and omitting factor `1/8` from `:232`) disagrees with `expRK5s8Tableau.stage` at index `3` on
`E = ℝ, A = 0, g t u = t, t₀ = 0, h = 1, u₀ = 0`. -/
theorem raw_expRK5s8_impl_iii_ne_stage :
    let A : ℝ →L[ℝ] ℝ := 0
    let g : ℝ → ℝ → ℝ := fun t _ ↦ t
    let d := fun j ↦ (1 : ℝ) • expRK5s8Tableau.stageDefect A g 0 1 0 j
    let V : Fin 3 → ℝ := ![0, (1 : ℝ) • (A 0 + g 0 0), ((1 / 4 : ℝ) ^ 2)⁻¹ • d 2]
    (0 : ℝ) + phipmComb ((1 : ℝ) • A) (1 / 4) V ≠ expRK5s8Tableau.stage A g 0 1 0 3 := by
  dsimp only; rw [← expRK5s8_phipm_iii (0 : ℝ →L[ℝ] ℝ) (fun t _ ↦ t) 0 1 0]
  obtain ⟨_, hd2, _⟩ := raw_expRK5s8_impl_defect_ne_zero
  dsimp only at hd2; simp only [one_smul] at hd2
  rw [phipmComb_smul, phipmComb_smul, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [smul_zero, Nat.factorial, hd2]; norm_num

/-- Raw `expRK5s8` implementation step (iv) (`Efficient_expRK_revised.tex:777`, omitting factor
`1/2` in `v₂` from `:234`) disagrees with `expRK5s8Tableau.stage` at index `4` on
`E = ℝ, A = 0, g t u = t, t₀ = 0, h = 1, u₀ = 0`. -/
theorem raw_expRK5s8_impl_iv_ne_stage :
    let A : ℝ →L[ℝ] ℝ := 0
    let g : ℝ → ℝ → ℝ := fun t _ ↦ t
    let d := fun j ↦ (1 : ℝ) • expRK5s8Tableau.stageDefect A g 0 1 0 j
    let V : Fin 4 → ℝ := ![0, (1 : ℝ) • (A 0 + g 0 0),
      ((1 / 2 : ℝ) ^ 2)⁻¹ • (-d 2 + (4 : ℝ) • d 3),
      ((1 / 2 : ℝ) ^ 3)⁻¹ • ((2 : ℝ) • d 2 - (4 : ℝ) • d 3)]
    (0 : ℝ) + phipmComb ((1 : ℝ) • A) (1 / 2) V ≠ expRK5s8Tableau.stage A g 0 1 0 4 := by
  dsimp only; rw [← expRK5s8_phipm_iv (0 : ℝ →L[ℝ] ℝ) (fun t _ ↦ t) 0 1 0]
  obtain ⟨_, hd2, hd3, _⟩ := raw_expRK5s8_impl_defect_ne_zero
  dsimp only at hd2 hd3; simp only [phipmComb_zero_fin4]; rw [hd2, hd3]; norm_num

/-- Raw `expRK5s8` implementation step (v) (`Efficient_expRK_revised.tex:780`, omitting factors
`1/25` and `1/125` from `:237–238`) disagrees with `expRK5s8Tableau.stage` at index `5` on
`E = ℝ, A = 0, g t u = t, t₀ = 0, h = 1, u₀ = 0`. -/
theorem raw_expRK5s8_impl_v_ne_stage :
    let A : ℝ →L[ℝ] ℝ := 0
    let g : ℝ → ℝ → ℝ := fun t _ ↦ t
    let d := fun j ↦ (1 : ℝ) • expRK5s8Tableau.stageDefect A g 0 1 0 j
    let V : Fin 4 → ℝ := ![0, (1 : ℝ) • (A 0 + g 0 0),
      ((1 / 5 : ℝ) ^ 2)⁻¹ • ((8 : ℝ) • d 3 - (2 : ℝ) • d 4),
      ((1 / 5 : ℝ) ^ 3)⁻¹ • ((-32 : ℝ) • d 3 + (16 : ℝ) • d 4)]
    (0 : ℝ) + phipmComb ((1 : ℝ) • A) (1 / 5) V ≠ expRK5s8Tableau.stage A g 0 1 0 5 := by
  dsimp only; rw [← expRK5s8_phipm_v (0 : ℝ →L[ℝ] ℝ) (fun t _ ↦ t) 0 1 0]
  obtain ⟨_, _, hd3, hd4, _⟩ := raw_expRK5s8_impl_defect_ne_zero
  dsimp only at hd3 hd4; simp only [phipmComb_zero_fin4]; rw [hd3, hd4]; norm_num

end PhipmImplErrata

end Papers.arxiv_2009_12714
