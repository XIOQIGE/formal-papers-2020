module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dutta, S. Singh, "On Some Fractional
   order Binomial sequence spaces with infinite Matrices", arXiv:2012.07364 (v1),
   https://arxiv.org/abs/2012.07364. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07364.Duals

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Genuine-Carrier Counterexamples to Source Discrepancies

Formalizes explicit counterexamples under all standing parameter hypotheses
(`IsMursaleenNomanSeq lam`, `r ≠ 0`, `r + s ≠ 0`, `0 < α`) refuting four erroneous claims in
S. Dutta and S. Singh, *On Some Fractional order Binomial sequence spaces with infinite Matrices*
(`arXiv:2012.07364v1`), paired with `README.md ## Formalization Notes`.

## Main declarations

* `paperEq21Entry`, `errata_eq2_1_counterexample`: refutes Equation (2.1) (lines 131–134; also
  lines 191–198 and Equation (2.3)) at `(n, k) = (1, 0)` on `λ_k = k + 1`, `r = s = 1, α = 2`.
* `paperLemma3Inv`, `errata_lemma3_counterexample`: refutes Lemma 2.3 (lines 167–171) at
  `(n, k) = (2, 0)` on `λ_k = k + 1`.
* `paperTheorem4Inv`, `errata_theorem4_counterexample`: refutes Theorem 2.4 (lines 172–179) at
  `(n, k) = (1, 0)` on `λ_k = k + 1`, `r = s = 1`, `α = 1 / 2`.
* `errata_betaDual_lInfty_counterexample`: refutes Theorem 4.3(iii) (lines 367–375, display
  line 373) on `λ_k = k + 1`, `r = 1`, `s = 0`, `α = 1`, showing that
  `d_k = (-1)^k / (k + 1)^2` lies in `D_3^{r,s} ∩ D_4^{r,s}` yet fails to lie in
  `(Λ(B^{r,s}(Δ^{\tilde{\alpha}})))_∞^β`.
-/

public section

open Filter Topology Finset SequenceSpace DiscreteFractional

namespace Papers.arxiv_2012_07364

private lemma isStrictlyIncreasingPosSeq_nat_add_one :
    IsStrictlyIncreasingPosSeq (fun k : ℕ ↦ (k : ℝ) + 1) :=
  (isStrictlyIncreasingPosSeq_def _).2
    ⟨by simp, fun a b hab ↦ by dsimp only; exact_mod_cast Nat.add_lt_add_right hab 1⟩

private lemma isMursaleenNomanSeq_nat_add_one :
    IsMursaleenNomanSeq (fun k : ℕ ↦ (k : ℝ) + 1) :=
  (isMursaleenNomanSeq_def _).2
    ⟨isStrictlyIncreasingPosSeq_nat_add_one,
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop⟩

/-! ### 1. Counterexample to Equation (2.1) -/

/-- The formula written in Equation (2.1) (lines 131–134) of `arXiv:2012.07364v1` for the
`(n, k)` entry of `Λ(B^{r,s}(Δ^{\tilde{\alpha}}))`. -/
noncomputable def paperEq21Entry (lam : ℕ → ℝ) (r s α : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then
    ∑ i ∈ Icc k n,
      (lamDiff lam i / lam n) * (s + r)⁻¹ ^ n * (Nat.choose n (n - i) : ℝ) *
        (Real.Gamma (α + 1) /
          ((Nat.factorial (i - k) : ℝ) * Real.Gamma (α - ((i - k : ℕ) : ℝ) + 1))) *
        r ^ i * s ^ (n - i)
  else 0

/-- **Counterexample to Equation (2.1)**: on the intended domain `λ_k = k + 1`, `r = 1`, `s = 1`,
`α = 2`, all standing hypotheses hold, yet `paperEq21Entry` gives `3 / 4` at `(1, 0)` whereas the
true product `prodMatrix` gives `1 / 4` (and display `(*)`, compiled Equation (2.2), evaluates to
`-1 / 2`). -/
theorem errata_eq2_1_counterexample :
    let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let r : ℝ := 1
    let s : ℝ := 1
    let α : ℝ := 2
    IsMursaleenNomanSeq lam ∧ r ≠ 0 ∧ r + s ≠ 0 ∧ 0 < α ∧
      paperEq21Entry lam r s α 1 0 = 3 / 4 ∧
      prodMatrix lam r s α 1 0 = 1 / 4 ∧
      paperEq21Entry lam r s α ≠ prodMatrix lam r s α := by
  intro lam r s α
  have htrue : prodMatrix lam r s α 1 0 = 1 / 4 := by
    subst lam r s α
    rw [prodMatrix_one_zero]
    simp only [lamDiff_zero, lamDiff_succ, Nat.cast_zero, Nat.cast_one]
    field_simp
    ring
  have hpaper : paperEq21Entry lam r s α 1 0 = 3 / 4 := by
    simp only [paperEq21Entry, Nat.zero_le, ↓reduceIte]
    rw [sum_Icc_succ_top (Nat.zero_le 1)]
    simp only [Icc_self, sum_singleton, zero_add, Nat.sub_zero, Nat.choose_self, Nat.cast_one,
      Nat.sub_self, Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, mul_one,
      Nat.choose_zero_right, Nat.cast_zero, sub_zero]
    have hG3 : Real.Gamma (α + 1) = 2 := by
      have : α + 1 = (3 : ℝ) := by norm_num [α]
      rw [this, show (3 : ℝ) = (2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num : (2 : ℝ) ≠ 0),
        show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
      norm_num
    have hG2 : Real.Gamma (α - 1 + 1) = 1 := by
      have : α - 1 + 1 = (2 : ℝ) := by norm_num [α]
      rw [this, show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
        Real.Gamma_one, mul_one]
    rw [hG3, hG2]
    subst lam r s
    simp only [lamDiff_zero, lamDiff_succ, Nat.cast_zero, Nat.cast_one]
    field_simp
    ring
  refine ⟨isMursaleenNomanSeq_nat_add_one, by norm_num [r], by norm_num [r, s],
    by norm_num [α], hpaper, htrue, fun h ↦ ?_⟩
  have h10 := congrFun (congrFun h 1) 0
  linarith

/-! ### 2. Counterexample to Lemma 2.3 -/

/-- The purported inverse matrix $\Lambda^{-1}$ stated in Lemma 2.3 (lines 167–171) of
`arXiv:2012.07364v1`. -/
noncomputable def paperLemma3Inv (lam : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then (-1 : ℝ) ^ (n - k) * (lam n / lamDiff lam k) else 0

/-- **Counterexample to Lemma 2.3**: on `λ_k = k + 1`, `IsMursaleenNomanSeq lam` holds, yet
`(Λ * paperLemma3Inv) 2 0 = 2 / 3 ≠ 0 = idMatrix 2 0`, so `paperLemma3Inv` is not the inverse of
`Λ`. -/
theorem errata_lemma3_counterexample :
    let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    IsMursaleenNomanSeq lam ∧
      triMatrixMul (lambdaMatrix lam) (paperLemma3Inv lam) 2 0 = 2 / 3 ∧
      triMatrixMul (lambdaMatrix lam) (paperLemma3Inv lam) ≠ idMatrix ∧
      paperLemma3Inv lam ≠ triMatrixInv (lambdaMatrix lam) := by
  intro lam
  have hlam : IsStrictlyIncreasingPosSeq lam := isStrictlyIncreasingPosSeq_nat_add_one
  have hmul : triMatrixMul (lambdaMatrix lam) (paperLemma3Inv lam) 2 0 = 2 / 3 := by
    rw [triMatrixMul_apply, sum_range_succ, sum_range_succ, sum_range_one]
    rw [lambdaMatrix_apply_of_le lam (by omega), lambdaMatrix_apply_of_le lam (by omega),
      lambdaMatrix_apply_of_le lam le_rfl]
    simp only [paperLemma3Inv, Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero, pow_one,
      lamDiff_zero]
    dsimp only [lam]
    norm_num
  refine ⟨isMursaleenNomanSeq_nat_add_one, hmul, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h20 := congrFun (congrFun h 2) 0
    rw [hmul, idMatrix_apply] at h20
    norm_num at h20
  · have h20 := congrFun (congrFun h 2) 0
    rw [triMatrixInv_lambdaMatrix hlam,
      lambdaInvMatrix_apply_of_ne lam (by omega : (0 : ℕ) ≠ 2) (by omega : 0 + 1 ≠ 2)] at h20
    simp only [paperLemma3Inv, Nat.zero_le, ↓reduceIte, Nat.sub_zero, lamDiff_zero] at h20
    dsimp only [lam] at h20
    norm_num at h20

/-! ### 3. Counterexample to Theorem 2.4 -/

/-- The purported inverse matrix $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))^{-1}$ stated in
Theorem 2.4 (lines 172–179) of `arXiv:2012.07364v1`. -/
noncomputable def paperTheorem4Inv (lam : ℕ → ℝ) (r s α : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then
    (s + r) ^ k * ∑ i ∈ Icc k n,
      (-1 : ℝ) ^ (n - k) * (lam n / lamDiff lam k) * (Nat.choose i k : ℝ) *
        (Real.Gamma (-α + 1) /
          ((Nat.factorial (n - i) : ℝ) * Real.Gamma (-α - ((n - i : ℕ) : ℝ) + 1))) *
        r⁻¹ ^ i * s ^ (i - k)
  else 0

/-- **Counterexample to Theorem 2.4**: on `λ_k = k + 1`, `r = 1`, `s = 1`, `α = 1 / 2`, all
standing hypotheses hold, yet `prodMatrix * paperTheorem4Inv` has `(1, 0)` entry `3 / 8 ≠ 0`,
refuting Theorem 2.4. -/
theorem errata_theorem4_counterexample :
    let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let r : ℝ := 1
    let s : ℝ := 1
    let α : ℝ := 1 / 2
    IsMursaleenNomanSeq lam ∧ r ≠ 0 ∧ r + s ≠ 0 ∧ 0 < α ∧
      triMatrixMul (prodMatrix lam r s α) (paperTheorem4Inv lam r s α) 1 0 = 3 / 8 ∧
      triMatrixMul (prodMatrix lam r s α) (paperTheorem4Inv lam r s α) ≠ idMatrix ∧
      paperTheorem4Inv lam r s α ≠ triMatrixInv (prodMatrix lam r s α) := by
  intro lam r s α
  have hlam : IsStrictlyIncreasingPosSeq lam := isStrictlyIncreasingPosSeq_nat_add_one
  have hr : r ≠ 0 := by norm_num [r]
  have hrs : r + s ≠ 0 := by norm_num [r, s]
  have hGhalf : Real.Gamma (1 / 2 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have hGrel : Real.Gamma (1 / 2 : ℝ) = (-1 / 2 : ℝ) * Real.Gamma (-1 / 2 : ℝ) := by
    have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [← h1, Real.Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have hGneghalf : Real.Gamma (-(1 / 2 : ℝ)) ≠ 0 := by
    intro h0
    apply hGhalf
    rw [hGrel]
    convert mul_zero (-1 / 2 : ℝ)
    convert h0 using 2
    norm_num
  have hp00 : paperTheorem4Inv lam r s α 0 0 = 1 := by
    simp only [paperTheorem4Inv, le_rfl, Icc_self, sum_singleton, Nat.sub_self, pow_zero,
      Nat.choose_self, Nat.cast_one, Nat.factorial_zero, mul_one, Nat.cast_zero, sub_zero,
      ↓reduceIte, one_mul]
    have ha1 : -α + 1 = (1 / 2 : ℝ) := by norm_num [α]
    rw [ha1, div_self hGhalf, lamDiff_zero]
    subst lam
    simp only [Nat.cast_zero]
    field_simp
  have hp10 : paperTheorem4Inv lam r s α 1 0 = -1 := by
    simp only [paperTheorem4Inv, Nat.zero_le, ↓reduceIte]
    rw [sum_Icc_succ_top (Nat.zero_le 1)]
    simp only [Icc_self, sum_singleton, zero_add, Nat.sub_zero, Nat.choose_zero_right,
      Nat.cast_one, Nat.sub_self, Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one,
      mul_one, one_mul, Nat.cast_zero, sub_zero]
    have ha1 : -α + 1 = (1 / 2 : ℝ) := by norm_num [α]
    have ha2 : -α - 1 + 1 = (-1 / 2 : ℝ) := by norm_num [α]
    rw [ha1, ha2, div_self hGhalf, hGrel, lamDiff_zero]
    dsimp only [lam, r, s]
    field_simp [hGneghalf]
    simp only [Nat.cast_zero, Nat.cast_one]
    norm_num
  have hmul : triMatrixMul (prodMatrix lam r s α) (paperTheorem4Inv lam r s α) 1 0 = 3 / 8 := by
    rw [triMatrixMul_apply, sum_range_succ, sum_range_one, prodMatrix_one_zero, prodMatrix_one_one,
      hp00, hp10]
    subst lam r s α
    simp only [lamDiff_zero, lamDiff_succ, Nat.cast_zero, Nat.cast_one]
    field_simp
    ring
  refine ⟨isMursaleenNomanSeq_nat_add_one, hr, hrs, by norm_num [α], hmul,
    fun h ↦ ?_, fun h ↦ ?_⟩
  · have h10 := congrFun (congrFun h 1) 0
    rw [hmul, idMatrix_apply] at h10
    norm_num at h10
  · have h10 := congrFun (congrFun h 1) 0
    rw [triMatrixInv_prodMatrix hlam hr hrs α, hp10, prodInvMatrix_apply_eq_sum] at h10
    rw [sum_Icc_succ_top (Nat.zero_le 1), sum_Icc_succ_top (Nat.zero_le 1)] at h10
    simp only [Icc_self, sum_singleton, Nat.sub_zero, Nat.sub_self, cesaroKernel_zero_right,
      cesaroKernel_one_right, pow_zero, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one, mul_one, lambdaInvMatrix_diag, lambdaInvMatrix_subdiag, lamDiff_zero,
      lamDiff_succ] at h10
    dsimp only [lam, r, s, α] at h10
    norm_num at h10

/-! ### 4. Counterexample to Theorem 4.3(iii) -/

private lemma binomialMatrix_one_zero : binomialMatrix 1 0 = idMatrix := by
  ext n k
  rw [idMatrix_apply]
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [binomialMatrix_apply_of_gt 1 0 hlt, ite_eq_right (by omega)]
  · rw [binomialMatrix_apply_of_le 1 0 le_rfl, ite_eq_left rfl]
    simp
  · rw [binomialMatrix_apply_of_le 1 0 hgt.le, ite_eq_right (by omega)]
    have hsub : n - k ≠ 0 := by omega
    simp [zero_pow hsub]

/-- **Counterexample to Theorem 4.3(iii)**: for `λ_k = k + 1`, `r = 1`, `s = 0`, `α = 1`,
all standing hypotheses hold, and `d_k = (-1)^k / (k + 1)^2` satisfies both conditions of
`D_3^{r,s} ∩ D_4^{r,s}`, yet `d ∉ (Λ(B^{r,s}(Δ^{\tilde{\alpha}})))_∞^β` because the alternating
harmonic series converges while the harmonic series diverges (violating Schur's condition
`D_5^{r,s}`). -/
theorem errata_betaDual_lInfty_counterexample :
    let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let r : ℝ := 1
    let s : ℝ := 0
    let α : ℝ := 1
    let d : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2
    IsMursaleenNomanSeq lam ∧ r ≠ 0 ∧ r + s ≠ 0 ∧ 0 < α ∧
      d ∈ D3Set lam r s α ∩ D4Set lam r s α ∧
      d ∉ betaDual (fracBinomLInftySet lam r s α) ∧
      betaDual (fracBinomLInftySet lam r s α) ≠ D3Set lam r s α ∩ D4Set lam r s α := by
  intro lam r s α d
  have hlam : IsStrictlyIncreasingPosSeq lam := isStrictlyIncreasingPosSeq_nat_add_one
  have hr : r ≠ 0 := by norm_num [r]
  have hrs : r + s ≠ 0 := by norm_num [r, s]
  have hlamDiff : ∀ k, lamDiff lam k = 1 := fun k ↦ by
    cases k with
    | zero => simp [lam]
    | succ k => simp [lam]
  have hprod : ∀ n k, prodMatrix lam r s α n k = if k = n then 1 / ((n : ℝ) + 1) else 0 := by
    intro n k
    have hpeq : prodMatrix lam r s α = triMatrixMul (lambdaMatrix lam) (fracDiffMatrix 1) := by
      rw [prodMatrix_def]
      change triMatrixMul (lambdaMatrix lam)
        (triMatrixMul (binomialMatrix 1 0) (fracDiffMatrix 1)) = _
      rw [binomialMatrix_one_zero, triMatrixMul_id_left]
    rw [hpeq, triMatrixMul_apply]
    rcases lt_trichotomy n k with hlt | rfl | hgt
    · rw [ite_eq_right (by omega)]
      refine sum_eq_zero fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [fracDiffMatrix_apply_of_gt 1 (by omega), mul_zero]
    · rw [ite_eq_left rfl, sum_eq_single n]
      · rw [lambdaMatrix_apply_of_le lam le_rfl, fracDiffMatrix_diag, hlamDiff n]
        simp [lam]
      · intro j hj hjn
        have hjn' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
        rw [fracDiffMatrix_apply_of_gt 1 (by omega), mul_zero]
      · intro hn; exact (hn (mem_range.mpr (Nat.lt_succ_self n))).elim
    · rw [ite_eq_right (by omega)]
      have hzero : ∀ j ∈ range (n + 1), j ∉ ({k, k + 1} : Finset ℕ) →
          lambdaMatrix lam n j * fracDiffMatrix 1 j k = 0 := by
        intro j _ hj
        simp only [mem_insert, mem_singleton, not_or] at hj
        rcases lt_trichotomy j k with hjk | rfl | hgt1
        · rw [fracDiffMatrix_apply_of_gt 1 hjk, mul_zero]
        · exact (hj.1 rfl).elim
        · rw [fracDiffMatrix_apply_of_le 1 hgt1.le]
          have hne0 : j - k ≠ 0 := by omega
          have hne1 : j - k ≠ 1 := by omega
          rw [show (-1 : ℝ) = -(1 : ℝ) from rfl, cesaroKernel_neg_one, ite_eq_right hne0,
            ite_eq_right hne1, mul_zero]
      have hsub : ({k, k + 1} : Finset ℕ) ⊆ range (n + 1) := by
        intro j hj
        simp only [mem_insert, mem_singleton] at hj
        exact mem_range.mpr (by omega)
      rw [← sum_subset hsub hzero, sum_pair (by omega),
        lambdaMatrix_apply_of_le lam hgt.le, lambdaMatrix_apply_of_le lam (by omega),
        fracDiffMatrix_diag, fracDiffMatrix_apply_of_le 1 (Nat.le_succ k)]
      have hne0 : (k + 1) - k ≠ 0 := by omega
      have heq1 : k.succ - k = 1 := by omega
      rw [show (-1 : ℝ) = -(1 : ℝ) from rfl, cesaroKernel_neg_one, ite_eq_right hne0,
        ite_eq_left heq1, hlamDiff k, hlamDiff (k + 1)]
      ring
  have hprodInv : ∀ n k, prodInvMatrix lam r s α n k = if k = n then (n : ℝ) + 1 else 0 := by
    intro n k
    have hleft : triMatrixMul (prodMatrix lam r s α) (prodInvMatrix lam r s α) n k =
        idMatrix n k := by
      rw [triMatrixMul_prodMatrix_inv_right hlam hr hrs α]
    rw [triMatrixMul_apply, idMatrix_apply] at hleft
    have hdiag : ∑ j ∈ range (n + 1), prodMatrix lam r s α n j * prodInvMatrix lam r s α j k =
        (1 / ((n : ℝ) + 1)) * prodInvMatrix lam r s α n k := by
      rw [sum_eq_single n]
      · simp [hprod]
      · intro j _ hjn
        simp [hprod, hjn]
      · intro hn; exact (hn (mem_range.mpr (Nat.lt_succ_self n))).elim
    rw [hdiag] at hleft
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    by_cases hkn : k = n
    · subst hkn
      rw [ite_eq_left rfl] at hleft ⊢
      field_simp [hn1] at hleft ⊢
      linarith
    · rw [ite_eq_right (by omega)] at hleft
      rw [ite_eq_right hkn]
      have h1 : (1 / ((n : ℝ) + 1)) ≠ 0 := one_div_ne_zero hn1
      exact (mul_eq_zero.mp hleft).resolve_left h1
  have hbetaMat : ∀ n k,
      betaDualMatrix d lam r s α n k = if k ≤ n then (-1 : ℝ) ^ k / ((k : ℝ) + 1) else 0 := by
    intro n k
    rw [betaDualMatrix_def]
    split_ifs with hkn
    · rw [sum_eq_single k]
      · rw [hprodInv k k, ite_eq_left rfl]
        have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        dsimp [d]
        field_simp [hk1]
      · intro i _ hik
        rw [hprodInv i k, ite_eq_right (Ne.symm hik), mul_zero]
      · intro hk; exact (hk (mem_Icc.mpr ⟨le_rfl, hkn⟩)).elim
    · rfl
  have hd3 : d ∈ D3Set lam r s α := by
    rw [mem_D3Set_iff]
    intro k
    refine (memConvergentSeq_def _).2 ⟨(-1 : ℝ) ^ k / ((k : ℝ) + 1), ?_⟩
    refine tendsto_atTop_of_eventually_const (i₀ := k) fun n hn ↦ ?_
    rw [hbetaMat n k, ite_eq_left hn]
  have hd4 : d ∈ D4Set lam r s α := by
    rw [mem_D4Set_iff]
    have hanti : Antitone (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
      intro a b hab
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
    have ht0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨l, hl⟩ := hanti.tendsto_alternating_series_of_tendsto_zero ht0
    refine (memConvergentSeq_def _).2 ⟨l, ?_⟩
    have hrow : ∀ n, ∑' k, betaDualMatrix d lam r s α n k =
        ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 1)) := by
      intro n
      rw [tsum_eq_sum (s := range (n + 1))]
      · refine sum_congr rfl fun k hk ↦ ?_
        rw [hbetaMat n k, ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hk))]
        ring
      · intro k hk
        rw [hbetaMat n k, ite_eq_right (by simp only [mem_range, not_lt] at hk; omega)]
    simp_rw [hrow]
    exact hl.comp (tendsto_add_atTop_nat 1)
  have hd_not_beta : d ∉ betaDual (fracBinomLInftySet lam r s α) := by
    rw [mem_betaDual_iff]
    push Not
    let x : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * ((k : ℝ) + 1)
    refine ⟨x, ?_, ?_⟩
    · rw [mem_fracBinomLInftySet_iff]
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [sum_eq_single n]
      · rw [hprod n n, ite_eq_left rfl]
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        dsimp [x]
        have hcancel : (1 / ((n : ℝ) + 1)) * ((-1 : ℝ) ^ n * ((n : ℝ) + 1)) = (-1 : ℝ) ^ n := by
          field_simp [hn1]
        rw [hcancel, abs_pow, abs_neg, abs_one, one_pow]
      · intro k _ hkn
        rw [hprod n k, ite_eq_right hkn, zero_mul]
      · intro hn; exact (hn (mem_range.mpr (Nat.lt_succ_self n))).elim
    · rw [memCSSeq_def]
      rintro ⟨l, hl⟩
      have hsum_eq : ∀ n, ∑ k ∈ range (n + 1), d k * x k =
          ∑ k ∈ range (n + 1), (1 / ((k : ℝ) + 1)) := by
        intro n
        refine sum_congr rfl fun k _ ↦ ?_
        have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        dsimp [d, x]
        calc
          ((-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2) * ((-1 : ℝ) ^ k * ((k : ℝ) + 1))
              = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2 := by ring
          _ = 1 * ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2 := by
              rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          _ = 1 / ((k : ℝ) + 1) := by field_simp [hk1]
      simp_rw [hsum_eq] at hl
      have htop := Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 1)
      exact not_tendsto_atTop_of_tendsto_nhds hl htop
  refine ⟨isMursaleenNomanSeq_nat_add_one, hr, hrs, by norm_num [α],
    ⟨hd3, hd4⟩, hd_not_beta, fun h ↦ hd_not_beta (h.symm ▸ ⟨hd3, hd4⟩)⟩

end Papers.arxiv_2012_07364
