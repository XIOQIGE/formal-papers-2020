module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Factors for
   Describing the Control Ability of Linear Discrete-time Systems", arXiv:2004.07982 (v1),
   https://arxiv.org/abs/2004.07982v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_07982.ControlAbilityAndDistinct
public import Papers.arxiv_2004_07982.JordanPerturbation
import all Papers.arxiv_2004_07982.Defs

/-!
# Source Discrepancies and Genuine-Carrier Counterexamples

Formalizes eight genuine-carrier counterexamples covering all six numbered formalization notes
documented in `Papers/arxiv_2004_07982/README.md` (`## Formalization Notes`) for
`arXiv:2004.07982v1` (Mingwang Zhao, *"Analytical Factors for Describing the Control Ability of
Linear Discrete-time Systems"*), verifying every standing and local assumption of `paper04.tex`.
-/

public section

open scoped ENNReal BigOperators Matrix
open MeasureTheory Set Finset

namespace Papers.arxiv_2004_07982

/-! ### Private Helpers -/

private lemma isControllable_fin_one (a : ℝ) {b : ℝ} (hb : b ≠ 0)
    (B : Matrix (Fin 1) (Fin 1) ℝ) (hB : B 0 0 = b) : Matrix.IsControllable !![a] B := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']; intro x
  have hx : B *ᵥ (fun _ : Fin 1 ↦ x 0 / b) = x := by
    ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, hB, mul_div_cancel₀ _ hb]
  exact hx ▸ Matrix.mulVec_mem_reachableSubmodule !![a] B _

private lemma isControllable_fin_two_of_det {A : Matrix (Fin 2) (Fin 2) ℝ} {b : Fin 2 → ℝ}
    (hdet : b 0 * (A *ᵥ b) 1 - b 1 * (A *ᵥ b) 0 ≠ 0) :
    Matrix.IsControllable A (singleInputMatrix b) := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']; intro x
  let B := singleInputMatrix b
  have hb_mem : b ∈ Matrix.reachableSubmodule A B := by
    have h0 : B *ᵥ ![1] = b := by simp [B]
    exact h0 ▸ Matrix.mulVec_mem_reachableSubmodule A B ![1]
  have hAb_mem : A *ᵥ b ∈ Matrix.reachableSubmodule A B := by
    have h1 : (A ^ 1 * B) *ᵥ ![1] = A *ᵥ b := by rw [pow_one, ← Matrix.mulVec_mulVec]; simp [B]
    exact h1 ▸ Matrix.pow_mul_mulVec_mem_reachableSubmodule A B 1 ![1]
  let d := b 0 * (A *ᵥ b) 1 - b 1 * (A *ᵥ b) 0
  let c₀ : ℝ := (x 0 * (A *ᵥ b) 1 - x 1 * (A *ᵥ b) 0) / d
  let c₁ : ℝ := (b 0 * x 1 - b 1 * x 0) / d
  have hx : c₀ • b + c₁ • (A *ᵥ b) = x := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c₀, c₁] <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet] <;> ring
  exact hx ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ hb_mem) (Submodule.smul_mem _ _ hAb_mem)

private lemma eq10_fin_one_setup (p : ℝ) (hp : p ≠ 0) :
    Matrix.IsControllable (!![(0 : ℝ)]) (singleInputMatrix ![1]) ∧
      Function.Injective (![(0 : ℝ)] : Fin 1 → ℝ) ∧
      (∀ i : Fin 1, 0 ≤ (![(0 : ℝ)] : Fin 1 → ℝ) i ∧ (![(0 : ℝ)] : Fin 1 → ℝ) i < 1) ∧
      IsUnit !![p] ∧ !![p]⁻¹ * !![(0 : ℝ)] * !![p] = Matrix.diagonal ![0] ∧
      (‖(![1] : Fin 1 → ℝ)‖ = 1 ∧ ![1] ⬝ᵥ ![1] = (1 : ℝ)) ∧
      (volume (zonotopeInf !![(0 : ℝ)] ![1])).toReal = 1 ∧
      (volume (symmZonotopeInf !![(0 : ℝ)] ![1])).toReal = 2 := by
  have hA0 : !![(0 : ℝ)] = 0 := by ext i j; fin_cases i; fin_cases j; rfl
  have hdiag : !![(0 : ℝ)] = Matrix.diagonal ![0] := by ext i j; fin_cases i; fin_cases j; rfl
  have h0 : ∀ i : Fin 1, (0 : ℝ) ≤ ![0] i := fun i ↦ by fin_cases i; exact le_rfl
  have h1 : ∀ i : Fin 1, (![0] : Fin 1 → ℝ) i < 1 := fun i ↦ by fin_cases i; exact zero_lt_one
  refine ⟨isControllable_fin_one 0 one_ne_zero _ rfl, fun i j _ ↦ Subsingleton.elim i j,
    fun i ↦ ⟨h0 i, h1 i⟩,
    (Matrix.isUnit_iff_isUnit_det !![p]).mpr (by simpa using isUnit_iff_ne_zero.mpr hp),
    by rw [hA0, Matrix.mul_zero, Matrix.zero_mul]; exact hA0.symm.trans hdiag,
    ⟨le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i; norm_num)
      (by simpa using norm_le_pi_norm (![1] : Fin 1 → ℝ) 0), by simp⟩,
    by rw [hdiag, toReal_volume_zonotopeInf_diagonal h0 h1 ![1]]
       simp [shapeFactorDistinct_def, circumscribedSideDistinct_def],
    by rw [hdiag, volume_symmZonotopeInf_diagonal h0 h1 ![1], ENNReal.toReal_ofReal (by
         norm_num [shapeFactorDistinct_def, circumscribedSideDistinct_def])]
       norm_num [shapeFactorDistinct_def, circumscribedSideDistinct_def]⟩

private lemma circumscribedSideJordanPaper_zero {q : ℕ} (r : Fin q → ℕ) (lam : Fin q → ℝ)
    (beta : ∀ i : Fin q, Fin (r i) → ℝ) (i : Fin q) :
    circumscribedSideJordanPaper r lam beta i 0 =
      if h : 0 < r i then |beta i ⟨r i - 1, by omega⟩| / (1 - lam i) else 0 := rfl

private lemma circumscribedSideJordanPaper_succ {q : ℕ} (r : Fin q → ℕ) (lam : Fin q → ℝ)
    (beta : ∀ i : Fin q, Fin (r i) → ℝ) (i : Fin q) (d : ℕ) :
    circumscribedSideJordanPaper r lam beta i (d + 1) =
      if h : d + 1 < r i then |beta i ⟨r i - 1 - (d + 1), by omega⟩ +
        circumscribedSideJordanPaper r lam beta i d| / (1 - lam i) else 0 := rfl

/-! ### 1. Missing `2^n` Normalization and Arbitrary Diagonalizer Scaling in Eq. `eq:as17` -/

/-- Counterexample for Eq. (10) (`eq:as17`, `paper04.tex:251-256`) on `symmZonotopeInf`: for
`A = !![0]`, `b = ![1]`, `P = !![1]`, `q₀ = ![1]`, literal RHS is `1` while volume is `2`. -/
theorem erratum_eq10_normalization_missing_two_pow :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![0]
    let b : Fin 1 → ℝ := ![1]
    let P : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let lam : Fin 1 → ℝ := ![0]
    let q₀ : Fin 1 → ℝ := ![1]
    let rhsEq10 : ℝ := |P.det *
      (∏ j₁ : Fin 1, ∏ j₂ ∈ Finset.Ioi j₁, (lam j₂ - lam j₁) / (1 - lam j₁ * lam j₂)) *
      ∏ i : Fin 1, (q₀ ⬝ᵥ b) / (1 - lam i)|
    Matrix.IsControllable A (singleInputMatrix b) ∧
      Function.Injective lam ∧ (∀ i, 0 ≤ lam i ∧ lam i < 1) ∧
      IsUnit P ∧ P⁻¹ * A * P = Matrix.diagonal lam ∧
      q₀ ᵥ* A = lam 0 • q₀ ∧ ‖q₀‖ = 1 ∧ q₀ ⬝ᵥ q₀ = 1 ∧
      reachRegion A (singleInputMatrix b) 1 = symmZonotopeInf A b ∧
      (volume (zonotopeInf A b)).toReal = 1 ∧
      (volume (symmZonotopeInf A b)).toReal = 2 ∧
      (volume (reachRegion A (singleInputMatrix b) 1)).toReal = 2 ∧
      rhsEq10 = 1 ∧
      (volume (symmZonotopeInf A b)).toReal ≠ rhsEq10 ∧
      (volume (symmZonotopeInf A b)).toReal = (2 : ℝ) ^ 1 * rhsEq10 := by
  intro A b P lam q₀ rhsEq10
  obtain ⟨hC, hinj, hlam, hP, hdiag, hq, hvolZ, hvolS⟩ := eq10_fin_one_setup 1 one_ne_zero
  have hA0 : A = 0 := by ext i j; fin_cases i; fin_cases j; rfl
  have hz : ∀ (c : ℕ → ℝ) k, k ≠ 0 → c k • ((A ^ k) *ᵥ b) = 0 := fun c k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk; simp [hA0]
  have hreach : reachRegion A (singleInputMatrix b) 1 = symmZonotopeInf A b := by
    ext x; simp only [mem_reachRegion_iff, mem_symmZonotopeInf_iff]; constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨fun k ↦ if k = 0 then u 0 0 else 0, fun k ↦ by
        dsimp only; split_ifs
        · exact (pi_norm_le_iff_of_nonneg zero_le_one).mp (hu 0 Nat.zero_lt_one) 0
        · norm_num,
        by simpa [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, A, b] using
          hasSum_single (0 : ℕ) (hz (fun k ↦ if k = 0 then u 0 0 else 0))⟩
    · rintro ⟨c, hc, hx⟩
      refine ⟨fun _ _ ↦ c 0, fun _ _ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
        fin_cases j; exact hc 0, ?_⟩
      rw [hx.unique (by simpa using hasSum_single (0 : ℕ) (hz c))]; ext i; fin_cases i
      simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, A, b]
  have hrhs : rhsEq10 = 1 := by dsimp only [rhsEq10]; simp [P, q₀, b, lam]
  refine ⟨hC, hinj, hlam, hP, hdiag, by simp [A, q₀, lam], hq.1, hq.2, hreach, hvolZ, hvolS,
    hreach ▸ hvolS, hrhs, by rw [hvolS, hrhs]; norm_num, by rw [hvolS, hrhs]; norm_num⟩

/-- Counterexample for Eq. (10) (`eq:as17`, `paper04.tex:251-256`) showing arbitrary scaling of
`P` (`P = !![3]`, `q₀ = ![1]`) makes the RHS equal `3`, matching neither volume (`1` or `2`). -/
theorem erratum_eq10_arbitrary_diagonalizer_scaling :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![0]
    let b : Fin 1 → ℝ := ![1]
    let P : Matrix (Fin 1) (Fin 1) ℝ := !![3]
    let lam : Fin 1 → ℝ := ![0]
    let q₀ : Fin 1 → ℝ := ![1]
    let rhsEq10 : ℝ := |P.det *
      (∏ j₁ : Fin 1, ∏ j₂ ∈ Finset.Ioi j₁, (lam j₂ - lam j₁) / (1 - lam j₁ * lam j₂)) *
      ∏ i : Fin 1, (q₀ ⬝ᵥ b) / (1 - lam i)|
    Matrix.IsControllable A (singleInputMatrix b) ∧
      Function.Injective lam ∧ (∀ i, 0 ≤ lam i ∧ lam i < 1) ∧
      IsUnit P ∧ P⁻¹ * A * P = Matrix.diagonal lam ∧
      q₀ ᵥ* A = lam 0 • q₀ ∧ ‖q₀‖ = 1 ∧ q₀ ⬝ᵥ q₀ = 1 ∧
      rhsEq10 = 3 ∧
      (volume (zonotopeInf A b)).toReal = 1 ∧
      (volume (symmZonotopeInf A b)).toReal = 2 ∧
      rhsEq10 ≠ (volume (zonotopeInf A b)).toReal ∧
      rhsEq10 ≠ (volume (symmZonotopeInf A b)).toReal := by
  intro A b P lam q₀ rhsEq10
  obtain ⟨hC, hinj, hlam, hP, hdiag, hq, hvolZ, hvolS⟩ := eq10_fin_one_setup 3 (by norm_num)
  have hrhs : rhsEq10 = 3 := by dsimp only [rhsEq10]; simp [P, q₀, b, lam]
  refine ⟨hC, hinj, hlam, hP, hdiag, by simp [A, q₀, lam], hq.1, hq.2, hrhs, hvolZ, hvolS,
    by rw [hrhs, hvolZ]; norm_num, by rw [hrhs, hvolS]; norm_num⟩

/-- Non-degenerate `n = 2` counterexample for Eq. (10) (`eq:as17`, `paper04.tex:251-256`):
`A = diagonal ![0, 1 / 2]`, `P = diagonal ![3, 1]` gives RHS `3`, matching neither `1` nor `4`. -/
theorem erratum_eq10_arbitrary_diagonalizer_scaling_fin_two :
    let lam : Fin 2 → ℝ := ![0, 1 / 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal lam
    let b : Fin 2 → ℝ := ![1, 1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    let q : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
    let rhsEq10 : ℝ := |P.det *
      (∏ j₁ : Fin 2, ∏ j₂ ∈ Finset.Ioi j₁, (lam j₂ - lam j₁) / (1 - lam j₁ * lam j₂)) *
      ∏ i : Fin 2, (q i ⬝ᵥ b) / (1 - lam i)|
    Matrix.IsControllable A (singleInputMatrix b) ∧
      Function.Injective lam ∧ (∀ i, 0 ≤ lam i ∧ lam i < 1) ∧
      IsUnit P ∧ P⁻¹ * A * P = Matrix.diagonal lam ∧
      (∀ i, q i ᵥ* A = lam i • q i ∧ ‖q i‖ = 1 ∧ q i ⬝ᵥ q i = 1) ∧
      rhsEq10 = 3 ∧
      (volume (zonotopeInf A b)).toReal = 1 ∧
      (volume (symmZonotopeInf A b)).toReal = 4 ∧
      rhsEq10 ≠ (volume (zonotopeInf A b)).toReal ∧
      rhsEq10 ≠ (volume (symmZonotopeInf A b)).toReal := by
  intro lam A b P q rhsEq10
  have h0 : ∀ i, 0 ≤ lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have h1 : ∀ i, lam i < 1 := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hP : IsUnit P := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hdiag : P⁻¹ * A * P = Matrix.diagonal lam := by
    have hcomm : A * P = P * Matrix.diagonal lam := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, P, lam]
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.one_mul]
  have hq : ∀ i, q i ᵥ* A = lam i • q i ∧ ‖q i‖ = 1 ∧ q i ⬝ᵥ q i = 1 := fun i ↦ by
    have hnorm : ‖q i‖ = 1 := le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [q]) (by
        fin_cases i
        · simpa [q] using norm_le_pi_norm (q 0) 0
        · simpa [q] using norm_le_pi_norm (q 1) 1)
    fin_cases i <;> exact ⟨by ext j; fin_cases j <;> simp [A, q, lam, Matrix.vecMul_diagonal],
      hnorm, by simp [q]⟩
  have hI0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hI1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  have hshape : shapeFactorDistinct lam = 1 / 2 := by
    rw [shapeFactorDistinct_def, Fin.prod_univ_two, hI0, hI1]; norm_num [lam]
  have hvolZ : (volume (zonotopeInf A b)).toReal = 1 := by
    rw [toReal_volume_zonotopeInf_diagonal h0 h1 b, hshape, Fin.prod_univ_two]
    norm_num [circumscribedSideDistinct_def, lam, b]
  have hvolS : (volume (symmZonotopeInf A b)).toReal = 4 := by
    rw [volume_symmZonotopeInf_diagonal h0 h1 b, hshape, Fin.prod_univ_two,
      ENNReal.toReal_ofReal (by norm_num [circumscribedSideDistinct_def, lam, b])]
    norm_num [circumscribedSideDistinct_def, lam, b]
  have hrhs : rhsEq10 = 3 := by
    dsimp only [rhsEq10]; rw [Matrix.det_diagonal, Fin.prod_univ_two, Fin.prod_univ_two,
      Fin.prod_univ_two, hI0, hI1]; norm_num [lam, q, b, dotProduct]
  refine ⟨isControllable_fin_two_of_det (by norm_num [A, b, lam, Matrix.mulVec_diagonal]),
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by norm_num [lam]),
    fun i ↦ ⟨h0 i, h1 i⟩, hP, hdiag, hq, hrhs, hvolZ, hvolS,
    by rw [hrhs, hvolZ]; norm_num, by rw [hrhs, hvolS]; norm_num⟩

/-! ### 2. Missing `|·|` and `2^n` in Eqs. (21) `eq:e3d019` and (39) `eq:e3d0192` -/

/-- Counterexample for Eq. (21) (`eq:e3d019`, `paper04.tex:445`) and Eq. (39) (`eq:e3d0192`,
`paper04.tex:610`): `A = upperJordanBlock 1 0`, `b = ![-1]` gives `-1 < 0` while volumes are `1`
and `2`. -/
theorem erratum_eq21_missing_abs :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.upperJordanBlock 1 0
    let b : Fin 1 → ℝ := ![-1]
    let lam : ℝ := 0
    let rhsEq21 : ℝ := (b ⟨1 - 1, by decide⟩) ^ 1 /
      ((1 - lam) ^ 1 * (1 - lam ^ 2) ^ (1 * (1 - 1) / 2))
    let r : Fin 1 → ℕ := fun _ ↦ 1
    let lamVec : Fin 1 → ℝ := ![0]
    let beta : ∀ i : Fin 1, Fin (r i) → ℝ := fun _ ↦ b
    let rhsEq39 : ℝ :=
      |∏ i : Fin 1, ∏ j ∈ Finset.Ioi i,
          ((lamVec i - lamVec j) / (1 - lamVec i * lamVec j)) ^ (r i * r j)| *
        |∏ i : Fin 1, (beta i ⟨r i - 1, by simp [r]⟩) ^ r i /
          ((1 - lamVec i) ^ r i * (1 - lamVec i ^ 2) ^ (r i * (r i - 1) / 2))|
    Matrix.IsControllable A (singleInputMatrix b) ∧
      0 ≤ lam ∧ lam < 1 ∧ rhsEq21 = -1 ∧ rhsEq21 < 0 ∧ rhsEq39 = 1 ∧
      (volume (zonotopeInf A b)).toReal = 1 ∧ (volume (symmZonotopeInf A b)).toReal = 2 ∧
      rhsEq21 ≠ (volume (zonotopeInf A b)).toReal ∧
      rhsEq21 ≠ (volume (symmZonotopeInf A b)).toReal ∧
      rhsEq39 ≠ (volume (symmZonotopeInf A b)).toReal := by
  intro A b lam rhsEq21 r lamVec beta rhsEq39
  have hA : A = !![(0 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp [A, TauCeti.superdiagonalShift_apply]
  have hvolZ : (volume (zonotopeInf A b)).toReal = 1 := by
    rw [toReal_volume_zonotopeInf_upperJordanBlock (by decide : 0 < 1) le_rfl zero_lt_one b]
    norm_num [b]
  have hvolS : (volume (symmZonotopeInf A b)).toReal = 2 := by
    rw [volume_symmZonotopeInf_upperJordanBlock (by decide : 0 < 1) le_rfl zero_lt_one b,
      ENNReal.toReal_ofReal (by norm_num [b])]; norm_num [b]
  have hrhs21 : rhsEq21 = -1 := by norm_num [rhsEq21, b, lam]
  have hrhs39 : rhsEq39 = 1 := by norm_num [rhsEq39, r, lamVec, beta, b]
  refine ⟨by rw [hA]; exact isControllable_fin_one 0 (by norm_num [b]) (singleInputMatrix b) rfl,
    le_rfl, zero_lt_one, hrhs21, by linarith, hrhs39, hvolZ, hvolS,
    by rw [hrhs21, hvolZ]; norm_num, by rw [hrhs21, hvolS]; norm_num,
    by rw [hrhs39, hvolS]; norm_num⟩

/-! ### 3. Reachability vs. Null-Controllability Region Typo in Theorem 1 (`la:ab02`) -/

/-- Counterexample for `paper04.tex:236` (`la:ab02`): `x₀ = ![1]` lies in `reachRegion A₁ B₁ 1 ∩
nullControlRegion A₂ B₂ 1` yet `x₀ ∉ nullControlRegion A₁ B₁ k` for all `k`. -/
theorem erratum_theorem1_reach_vs_null_typo :
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let B₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let B₂ : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let x₀ : Fin 1 → ℝ := ![1]
    Matrix.IsControllable A₁ B₁ ∧ Matrix.IsControllable A₂ B₂ ∧
      (∀ i ≤ 1, nullControlRegion A₁ B₁ i ⊆ nullControlRegion A₂ B₂ i) ∧
      x₀ ∈ reachRegion A₁ B₁ 1 ∩ nullControlRegion A₂ B₂ 1 ∧
      x₀ ∉ nullControlRegion A₁ B₁ 1 ∧ (∀ k : ℕ, x₀ ∉ nullControlRegion A₁ B₁ k) := by
  intro A₁ B₁ A₂ B₂ x₀
  have hsub : ∀ i ≤ 1, nullControlRegion A₁ B₁ i ⊆ nullControlRegion A₂ B₂ i := by
    intro i hi x hx; rw [mem_nullControlRegion_iff] at hx ⊢; obtain ⟨u, hu, htraj⟩ := hx
    interval_cases i
    · simp only [Matrix.controlTrajectory_zero] at htraj; subst htraj
      exact ⟨0, fun _ _ ↦ by simp, Matrix.controlTrajectory_zero _ _ _ _⟩
    · refine ⟨fun k _ ↦ (1 / 4 : ℝ) • u k 0, fun k hk ↦ (pi_norm_le_iff_of_nonneg
        zero_le_one).mpr fun j ↦ by
          fin_cases j; dsimp only
          have hu0 := (pi_norm_le_iff_of_nonneg zero_le_one).mp (hu k hk) 0
          simp only [Real.norm_eq_abs, smul_eq_mul] at hu0 ⊢
          rw [abs_mul, abs_of_pos (by norm_num)]; linarith, ?_⟩
      have h0 := congr_fun htraj 0
      simp only [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, A₁, B₁,
        Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
        Pi.add_apply, Pi.zero_apply] at h0
      ext j; fin_cases j; simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
        A₂, B₂, dotProduct]; norm_num at h0 ⊢; linarith
  have hnot : ∀ k : ℕ, x₀ ∉ nullControlRegion A₁ B₁ k := fun k hk ↦ by
    obtain ⟨u, hu, htraj⟩ := (mem_nullControlRegion_iff _ _ _ _).mp hk
    have hge : ∀ m ≤ k, (1 : ℝ) ≤ Matrix.controlTrajectory A₁ B₁ x₀ u m 0 := fun m hm ↦ by
      induction m with
      | zero => simp [Matrix.controlTrajectory_zero, x₀]
      | succ m ih =>
        have hstep := (pi_norm_le_iff_of_nonneg zero_le_one).mp (hu m hm) 0
        have hm1 := ih (Nat.le_of_succ_le hm)
        simp only [Real.norm_eq_abs, Matrix.controlTrajectory_succ, A₁, B₁, Matrix.mulVec,
          dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
          Pi.add_apply] at hstep ⊢
        linarith [(abs_le.mp hstep).1]
    have hk0 := congr_fun htraj 0; simp only [Pi.zero_apply] at hk0; linarith [hge k le_rfl]
  refine ⟨isControllable_fin_one 2 one_ne_zero B₁ rfl,
    isControllable_fin_one 1 two_ne_zero B₂ rfl, hsub,
    ⟨(mem_reachRegion_iff _ _ _ _).mpr ⟨fun _ _ ↦ 1, fun _ _ ↦ (pi_norm_le_iff_of_nonneg
        zero_le_one).mpr fun j ↦ by fin_cases j; norm_num, by
      ext j; fin_cases j; simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
        A₁, B₁, x₀, dotProduct]⟩,
      (mem_nullControlRegion_iff _ _ _ _).mpr ⟨fun _ _ ↦ -1 / 2, fun _ _ ↦ (pi_norm_le_iff_of_nonneg
        zero_le_one).mpr fun j ↦ by fin_cases j; norm_num, by
      ext j; fin_cases j; simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
        A₂, B₂, x₀, dotProduct]; norm_num⟩⟩, hnot 1, hnot⟩

/-! ### 4. Literal Toeplitz Annihilator Matrix Typo (Eq. (17), `paper04.tex:391-399`) -/

/-- Counterexample for Eq. (17) (`paper04.tex:391-399`): for `n = 3` and `b = ![0, 1, 1]`,
literal `P` yields `(P *ᵥ b) 0 = -1 ≠ 0`, whereas `toeplitzAnnihilator 3 b *ᵥ b = ![0, 0, 1]`. -/
theorem erratum_eq17_annihilator_matrix :
    let b : Fin 3 → ℝ := ![0, 1, 1]
    let P : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1, -(b 1 / b 2), -(b 0 / b 2); 0, 1, -(b 1 / b 2); 0, 0, 1]
    b ⟨2, by decide⟩ ≠ 0 ∧ P.det = 1 ∧ IsUnit P ∧
      (∀ μ : ℝ, P * Matrix.upperJordanBlock 3 μ = Matrix.upperJordanBlock 3 μ * P) ∧
      (P *ᵥ b) 0 = -1 ∧ (P *ᵥ b) 0 ≠ 0 ∧ P *ᵥ b ≠ singleLastVec 3 (b ⟨2, by decide⟩) ∧
      toeplitzAnnihilator 3 b *ᵥ b = ![0, 0, 1] ∧
      toeplitzAnnihilator 3 b *ᵥ b = singleLastVec 3 (b ⟨2, by decide⟩) := by
  intro b P
  have hb2 : b ⟨2, by decide⟩ ≠ 0 := by norm_num [b]
  have hPdet : P.det = 1 := by rw [Matrix.det_of_isUpperTriangular (fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [P]), Fin.prod_univ_three]; simp [P]
  have hPb0 : (P *ᵥ b) 0 = -1 := by norm_num [P, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have htoep : toeplitzAnnihilator 3 b *ᵥ b = singleLastVec 3 (b ⟨2, by decide⟩) :=
    toeplitzAnnihilator_mulVec_eq_singleLast (by decide : 0 < 3) hb2
  refine ⟨hb2, hPdet, (Matrix.isUnit_iff_isUnit_det P).mpr (by rw [hPdet]; exact isUnit_one),
    fun μ ↦ by ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, b, Matrix.mul_apply, Matrix.upperJordanBlock_apply, Fin.sum_univ_three] <;> ring,
    hPb0, by norm_num [hPb0], fun h ↦ by
      have h0 := congr_fun h 0; simp only [singleLastVec_apply] at h0; norm_num [hPb0] at h0,
    htoep.trans (by ext i; fin_cases i <;> norm_num [singleLastVec_apply, b]), htoep⟩

/-! ### 5. Section 4 All-Negative Sign Cancellation (Eq. (42) `eq:64`) -/

/-- Counterexample for Eq. (42) (`eq:64`, `paper04.tex:636-647`): for `beta = fun _ ↦ ![-1, -1]`,
`circumscribedSideJordanPaper r lam beta 0 1 = 0` while `![-2, -1]` attains `2`. -/
theorem erratum_eq42_same_negative_sign :
    let r : Fin 1 → ℕ := fun _ ↦ 2
    let lam : Fin 1 → ℝ := ![0]
    let b : Fin 2 → ℝ := ![-1, -1]
    let beta : ∀ i : Fin 1, Fin (r i) → ℝ := fun _ ↦ b
    Matrix.IsControllable (Matrix.upperJordanBlock 2 (lam 0)) (singleInputMatrix b) ∧
      (∀ i, 0 ≤ lam i ∧ lam i < 1) ∧ (∀ i j, beta i j < 0) ∧
      circumscribedSideJordanPaper r lam beta 0 1 = 0 ∧
      circumscribedSideJordan r lam beta 0 ⟨0, by decide⟩ = 2 ∧
      ![-2, -1] ∈ symmZonotopeInf (Matrix.upperJordanBlock 2 0) b ∧
      ![-2, -1] ∈ reachRegion (Matrix.upperJordanBlock 2 0) (singleInputMatrix b) 2 ∧
      circumscribedSideJordanPaper r lam beta 0 1 < |(![-2, -1] : Fin 2 → ℝ) 0| := by
  intro r lam b beta
  have hpaper1 : circumscribedSideJordanPaper r lam beta 0 1 = 0 := by
    rw [circumscribedSideJordanPaper_succ,
      circumscribedSideJordanPaper_zero]; norm_num [r, lam, beta, b]
  have hmemInf : ![-2, -1] ∈ symmZonotopeInf (Matrix.upperJordanBlock 2 0) b := by
    refine (mem_symmZonotopeInf_iff _ _).mpr ⟨fun k ↦ if k < 2 then 1 else 0,
      fun k ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    have hzero : ∀ k ∉ ({0, 1} : Finset ℕ), (if k < 2 then (1 : ℝ) else 0) •
        ((Matrix.upperJordanBlock 2 0 ^ k) *ᵥ b) = 0 := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega)
      rw [pow_add, show (Matrix.upperJordanBlock 2 (0 : ℝ)) ^ 2 = 0 by simp, mul_zero]; simp
    exact (show (∑ k ∈ ({0, 1} : Finset ℕ), (if k < 2 then (1 : ℝ) else 0) •
        ((Matrix.upperJordanBlock 2 0 ^ k) *ᵥ b)) = ![-2, -1] by
      ext i; fin_cases i <;> simp [b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num) ▸
      hasSum_sum_of_ne_finset_zero hzero
  refine ⟨isControllable_fin_two_of_det (by norm_num [lam, b, Matrix.mulVec, dotProduct,
      Matrix.upperJordanBlock_apply, Fin.sum_univ_two]),
    fun i ↦ by fin_cases i; norm_num [lam],
    fun i j ↦ by fin_cases i; fin_cases j <;> norm_num [beta, b], hpaper1,
    by rw [circumscribedSideJordan_step (hj := by decide),
        show (⟨0 + 1, by decide⟩ : Fin (r 0)) = ⟨r 0 - 1, by decide⟩ from rfl,
        circumscribedSideJordan_last r lam beta 0 (by decide)]; norm_num [r, lam, beta, b],
    hmemInf, (mem_reachRegion_iff _ _ _ _).mpr ⟨fun _ _ ↦ 1, fun _ _ ↦
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by fin_cases j; norm_num, by
        ext i; fin_cases i <;> simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
          b, Matrix.mulVec, dotProduct, TauCeti.superdiagonalShift_apply, Fin.sum_univ_two];
        norm_num⟩, by rw [hpaper1]; norm_num⟩

/-! ### 6. Section 4 Factor Product Mismatch (`paper04.tex:683`) -/

/-- Counterexample for `paper04.tex:683`: for `q = 1, r = ![2], lam = ![1 / 2], b = ![0, 1]`,
`shapeFactorJordan * ∏ j, circumscribedSideJordan = 32 / 3 ≠ 16 / 3, 64 / 3`. -/
theorem erratum_sec4_factor_product_ne_volume :
    let r : Fin 1 → ℕ := fun _ ↦ 2
    let lam : Fin 1 → ℝ := ![1 / 2]
    let b : Fin 2 → ℝ := ![0, 1]
    let beta : ∀ i : Fin 1, Fin (r i) → ℝ := fun _ ↦ b
    let J := Matrix.upperJordanBlock 2 (1 / 2 : ℝ)
    Matrix.IsControllable J (singleInputMatrix b) ∧
      (∀ i, 0 ≤ lam i ∧ lam i < 1) ∧ (∀ i j, 0 ≤ beta i j) ∧
      shapeFactorJordan r lam = 4 / 3 ∧
      circumscribedSideJordan r lam beta 0 ⟨0, by decide⟩ = 4 ∧
      circumscribedSideJordan r lam beta 0 ⟨1, by decide⟩ = 2 ∧
      shapeFactorJordan r lam * ∏ j : Fin 2, circumscribedSideJordan r lam beta 0 j = 32 / 3 ∧
      shapeFactorJordan r lam * (circumscribedSideJordanPaper r lam beta 0 1 *
        circumscribedSideJordanPaper r lam beta 0 0) = 32 / 3 ∧
      (volume (zonotopeInf J b)).toReal = 16 / 3 ∧
      (volume (symmZonotopeInf J b)).toReal = 64 / 3 ∧
      shapeFactorJordan r lam * ∏ j : Fin 2, circumscribedSideJordan r lam beta 0 j ≠
        (volume (zonotopeInf J b)).toReal ∧
      shapeFactorJordan r lam * ∏ j : Fin 2, circumscribedSideJordan r lam beta 0 j ≠
        (volume (symmZonotopeInf J b)).toReal ∧
      (2 : ℝ) ^ 2 *
          (shapeFactorJordan r lam * ∏ j : Fin 2, circumscribedSideJordan r lam beta 0 j) ≠
        (volume (symmZonotopeInf J b)).toReal := by
  intro r lam b beta J
  have hF1 : shapeFactorJordan r lam = 4 / 3 := by rw [shapeFactorJordan_def, Fin.prod_univ_one,
    Fin.prod_univ_one, show Finset.Ioi (0 : Fin 1) = ∅ by decide]; norm_num [r, lam]
  have hF21 : circumscribedSideJordan r lam beta 0 ⟨1, by decide⟩ = 2 := by
    rw [show (⟨1, by decide⟩ : Fin (r 0)) = ⟨r 0 - 1, by decide⟩ from rfl,
      circumscribedSideJordan_last r lam beta 0 (by decide)]; norm_num [r, lam, beta, b]
  have hF20 : circumscribedSideJordan r lam beta 0 ⟨0, by decide⟩ = 4 := by
    rw [circumscribedSideJordan_step (hj := by decide),
      show (⟨0 + 1, by decide⟩ : Fin (r 0)) = ⟨1, by decide⟩ from rfl, hF21]
    norm_num [r, lam, beta, b]
  have hprod : shapeFactorJordan r lam * ∏ j : Fin 2, circumscribedSideJordan r lam beta 0 j =
      32 / 3 := by rw [Fin.prod_univ_two, hF1, show (0 : Fin 2) = ⟨0, by decide⟩ from rfl,
    show (1 : Fin 2) = ⟨1, by decide⟩ from rfl, hF20, hF21]; norm_num
  have hvolZ : (volume (zonotopeInf J b)).toReal = 16 / 3 := by
    rw [toReal_volume_zonotopeInf_upperJordanBlock (by decide : 0 < 2) (by norm_num) (by norm_num)]
    norm_num [b]
  have hvolS : (volume (symmZonotopeInf J b)).toReal = 64 / 3 := by
    rw [volume_symmZonotopeInf_upperJordanBlock (by decide : 0 < 2) (by norm_num) (by norm_num) b,
      ENNReal.toReal_ofReal (by norm_num [b])]; norm_num [b]
  refine ⟨isControllable_fin_two_of_det (by norm_num [J, b, Matrix.mulVec, dotProduct,
      Matrix.upperJordanBlock_apply, Fin.sum_univ_two]),
    fun i ↦ by fin_cases i; norm_num [lam],
    fun i j ↦ by fin_cases i; fin_cases j <;> norm_num [beta, b], hF1, hF20, hF21, hprod,
    by rw [hF1, circumscribedSideJordanPaper_succ, circumscribedSideJordanPaper_zero]
       norm_num [r, lam, beta, b],
    hvolZ, hvolS, by rw [hprod, hvolZ]; norm_num,
    by rw [hprod, hvolS]; norm_num, by rw [hprod, hvolS]; norm_num⟩

end Papers.arxiv_2004_07982
