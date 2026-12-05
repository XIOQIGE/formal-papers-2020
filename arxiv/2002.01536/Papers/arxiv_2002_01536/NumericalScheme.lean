module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2002_01536.Defs

/-!
# Backward-Euler Finite Difference Scheme and Trapezoidal Mass (`arXiv:2002.01536`, Section 5)

Formalizes the numerical discretization and discrete mass functional of Mohamed Salman,
*"The utilization of total mass to determine the switching points in the symmetric boundary
control of a diffusion problem"*, `arXiv:2002.01536`, Section 5 (`def:numerical` and
`prop:tridiagonal`):

- Spatial grid $\Delta x = 1/J$, $X_j = j\,\Delta x$ and temporal grid $\Delta t = T/N$,
  $\tau_n = n\,\Delta t$.
- Backward implicit finite-difference tridiagonal system (`eq:5.1`)
  $-b U_{j-1}^{n+1} + (1 + 2b) U_j^{n+1} - b U_{j+1}^{n+1} = U_j^n$ with
  $b = a\,\Delta t / (\Delta x)^2$.
- Strict positive definiteness, nonsingularity, and unique solvability of the backward-Euler step
  for all $J \ge 2$ and $b > 0$.
- Spatial trapezoidal rule total mass (`eq:5.2`) $\mu_n = \frac{\Delta x}{2} \sum_{j=0}^{J-1}
  (U_j^{n+1} + U_{j+1}^{n+1})$, its linearity, non-negativity, and exactness on constants.
- General-diffusivity $a > 0$ and general-amplitude $u_0 > 0$ asymptotic switching-interval
  formulas corresponding to Tables 1 and 2.
-/

public section

namespace Papers.arxiv_2002_01536

open scoped BigOperators Matrix

/-- Spatial mesh width $\Delta x = 1 / J$. -/
noncomputable def spatialStep (J : ℕ) : ℝ :=
  1 / (J : ℝ)

/-- Temporal step size $\Delta t = T / N$. -/
noncomputable def timeStep (T : ℝ) (N : ℕ) : ℝ :=
  T / (N : ℝ)

/-- Spatial grid node $X_j = j\,\Delta x$. -/
noncomputable def gridPoint (J j : ℕ) : ℝ :=
  (j : ℝ) * spatialStep J

/-- Temporal grid node $\tau_n = n\,\Delta t$. -/
noncomputable def timePoint (T : ℝ) (N n : ℕ) : ℝ :=
  (n : ℝ) * timeStep T N

/-- Parabolic mesh ratio $b = a\,\Delta t / (\Delta x)^2$ appearing in `eq:5.1`. -/
noncomputable def courantParam (a T : ℝ) (J N : ℕ) : ℝ :=
  a * timeStep T N / (spatialStep J) ^ 2

lemma spatialStep_pos {J : ℕ} (hJ : 1 ≤ J) : 0 < spatialStep J := by
  unfold spatialStep
  exact one_div_pos.mpr (Nat.cast_pos.mpr hJ)

lemma timeStep_pos {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) : 0 < timeStep T N := by
  unfold timeStep
  exact div_pos hT (Nat.cast_pos.mpr hN)

lemma courantParam_pos {a T : ℝ} (ha : 0 < a) (hT : 0 < T) {J N : ℕ} (hJ : 1 ≤ J) (hN : 1 ≤ N) :
    0 < courantParam a T J N := by
  unfold courantParam
  exact div_pos (mul_pos ha (timeStep_pos hT hN)) (sq_pos_of_pos (spatialStep_pos hJ))

/-- Interior $(J - 1) \times (J - 1)$ tridiagonal matrix for the backward implicit scheme
(`eq:5.1`) with diagonal entries $1 + 2b$ and subdiagonal/superdiagonal entries $-b$. -/
noncomputable def backwardEulerMatrix (m : ℕ) (b : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    if i = j then 1 + 2 * b
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -b
    else 0

lemma backwardEulerMatrix_apply (m : ℕ) (b : ℝ) (i j : Fin m) :
    backwardEulerMatrix m b i j =
      if i = j then 1 + 2 * b
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -b
      else 0 := by
  unfold backwardEulerMatrix
  simp

lemma backwardEulerMatrix_transpose (m : ℕ) (b : ℝ) :
    (backwardEulerMatrix m b)ᵀ = backwardEulerMatrix m b := by
  ext i j
  simp only [Matrix.transpose_apply, backwardEulerMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

/-- Strict diagonal dominance of the backward-Euler tridiagonal matrix (`prop:tridiagonal`):
for every row $i$, $\sum_{j \ne i} |A_{ij}| < |A_{ii}|$ whenever $b \ge 0$. -/
theorem backwardEulerMatrix_strictly_diagonally_dominant {m : ℕ} {b : ℝ} (hb : 0 ≤ b) (i : Fin m) :
    ∑ j ∈ Finset.univ.erase i, |backwardEulerMatrix m b i j| <
      |backwardEulerMatrix m b i i| := by
  have hdiag_pos : 0 < 1 + 2 * b := by linarith
  have hdiag : |backwardEulerMatrix m b i i| = 1 + 2 * b := by
    simp [backwardEulerMatrix_apply, abs_of_pos hdiag_pos]
  rw [hdiag]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      |backwardEulerMatrix m b i j| ≤
        (if (i : ℕ) + 1 = (j : ℕ) then b else 0) +
          (if (j : ℕ) + 1 = (i : ℕ) then b else 0) := by
    intro j hj
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [backwardEulerMatrix_apply, hne, ↓reduceIte]
    split_ifs <;> simp_all [abs_neg, abs_zero, abs_of_nonneg hb]
  have hsum_le : ∑ j ∈ Finset.univ.erase i, |backwardEulerMatrix m b i j| ≤
      (∑ j ∈ Finset.univ.erase i, if (i : ℕ) + 1 = (j : ℕ) then b else 0) +
      (∑ j ∈ Finset.univ.erase i, if (j : ℕ) + 1 = (i : ℕ) then b else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hterm
  have hcard1 :
      ((Finset.univ.erase i).filter (fun j : Fin m => (i : ℕ) + 1 = (j : ℕ))).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
    simp only [Finset.mem_filter] at hj₁ hj₂
    ext
    omega
  have hcard2 :
      ((Finset.univ.erase i).filter (fun j : Fin m => (j : ℕ) + 1 = (i : ℕ))).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
    simp only [Finset.mem_filter] at hj₁ hj₂
    ext
    omega
  have hsum1 : (∑ j ∈ Finset.univ.erase i, if (i : ℕ) + 1 = (j : ℕ) then b else 0) ≤ b := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left hb (by exact_mod_cast hcard1)
  have hsum2 : (∑ j ∈ Finset.univ.erase i, if (j : ℕ) + 1 = (i : ℕ) then b else 0) ≤ b := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left hb (by exact_mod_cast hcard2)
  linarith

/-- Right-hand side vector for `eq:5.1` incorporating Dirichlet boundary values $U_0^{n+1} =
U_J^{n+1} = \phi_{\mathrm{bc}}$. -/
noncomputable def backwardEulerRhs (m : ℕ) (b : ℝ) (U_prev : Fin m → ℝ) (ϕ_bc : ℝ) : Fin m → ℝ :=
  fun i =>
    U_prev i +
      (if (i : ℕ) = 0 then b * ϕ_bc else 0) +
      (if (i : ℕ) + 1 = m then b * ϕ_bc else 0)

private lemma backwardEulerMatrix_castSucc_castSucc (m : ℕ) (b : ℝ) (i j : Fin m) :
    backwardEulerMatrix (m + 1) b i.castSucc j.castSucc = backwardEulerMatrix m b i j := by
  simp only [backwardEulerMatrix_apply, Fin.castSucc_inj, Fin.val_castSucc]

private lemma backwardEulerMatrix_castSucc_last (m : ℕ) (b : ℝ) (i : Fin m) :
    backwardEulerMatrix (m + 1) b i.castSucc (Fin.last m) =
      if (i : ℕ) + 1 = m then -b else 0 := by
  simp only [backwardEulerMatrix_apply, Fin.val_last, Fin.val_castSucc]
  have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
  simp only [hne, ↓reduceIte]
  have hlt : ¬(m + 1 = (i : ℕ)) := by omega
  simp only [hlt, or_false]

private lemma backwardEulerMatrix_last_castSucc (m : ℕ) (b : ℝ) (j : Fin m) :
    backwardEulerMatrix (m + 1) b (Fin.last m) j.castSucc =
      if (j : ℕ) + 1 = m then -b else 0 := by
  simp only [backwardEulerMatrix_apply, Fin.val_last, Fin.val_castSucc]
  have hne : Fin.last m ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
  simp only [hne, ↓reduceIte]
  have hlt : ¬(m + 1 = (j : ℕ)) := by omega
  simp only [hlt, false_or]

private lemma backwardEulerMatrix_last_last (m : ℕ) (b : ℝ) :
    backwardEulerMatrix (m + 1) b (Fin.last m) (Fin.last m) = 1 + 2 * b := by
  simp [backwardEulerMatrix_apply]

private lemma quadForm_backwardEulerMatrix_ge :
    ∀ (m : ℕ) {b : ℝ}, 0 ≤ b → ∀ (v : Fin m → ℝ),
      ∑ i : Fin m, (v i) ^ 2 +
        (if h : 0 < m then b * (v ⟨m - 1, Nat.sub_lt h Nat.zero_lt_one⟩) ^ 2 else 0) ≤
      dotProduct v (backwardEulerMatrix m b *ᵥ v)
  | 0, _, _, _ => by
      simp [dotProduct]
  | 1, b, hb, v => by
      simp only [Fin.sum_univ_one, Nat.zero_lt_one, ↓reduceDIte, Nat.sub_self, Fin.zero_eta,
        dotProduct, Matrix.mulVec, backwardEulerMatrix_apply, ↓reduceIte]
      have hv0 : 0 ≤ b * (v 0) ^ 2 := mul_nonneg hb (sq_nonneg _)
      linarith
  | n + 2, b, hb, v => by
      revert v
      rw [show n + 2 = (n + 1) + 1 from rfl]
      generalize hm : n + 1 = m
      intro v
      have hpos_m : 0 < m := hm ▸ Nat.succ_pos n
      let w : Fin m → ℝ := fun i => v i.castSucc
      have ih := quadForm_backwardEulerMatrix_ge m hb w
      simp only [hpos_m, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at ih ⊢
      have hmul_cast : ∀ i : Fin m,
          (backwardEulerMatrix (m + 1) b *ᵥ v) i.castSucc =
            (backwardEulerMatrix m b *ᵥ w) i +
              (if (i : ℕ) + 1 = m then -b * v (Fin.last m) else 0) := by
        intro i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
          backwardEulerMatrix_castSucc_castSucc, backwardEulerMatrix_castSucc_last]
        dsimp [w]
        split_ifs <;> ring
      have hmul_last :
          (backwardEulerMatrix (m + 1) b *ᵥ v) (Fin.last m) =
            -b * w ⟨m - 1, Nat.sub_lt hpos_m Nat.zero_lt_one⟩ + (1 + 2 * b) * v (Fin.last m) := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
          backwardEulerMatrix_last_castSucc, backwardEulerMatrix_last_last]
        have hsum_eq : ∑ i : Fin m, (if (i : ℕ) + 1 = m then -b else 0) * v i.castSucc =
            -b * w ⟨m - 1, Nat.sub_lt hpos_m Nat.zero_lt_one⟩ := by
          rw [Finset.sum_eq_single ⟨m - 1, Nat.sub_lt hpos_m Nat.zero_lt_one⟩]
          · have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hpos_m
            simp [hm1, w]
          · intro i _ hi
            have hi_lt := i.isLt
            have hne : (i : ℕ) + 1 ≠ m := by
              intro heq
              apply hi
              ext
              dsimp only
              omega
            simp [hne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        rw [hsum_eq]
      have hdot_split :
          dotProduct v (backwardEulerMatrix (m + 1) b *ᵥ v) =
            dotProduct w (backwardEulerMatrix m b *ᵥ w) -
              2 * b * w ⟨m - 1, Nat.sub_lt hpos_m Nat.zero_lt_one⟩ * v (Fin.last m) +
              (1 + 2 * b) * (v (Fin.last m)) ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_castSucc, hmul_cast, hmul_last]
        have hcross : ∑ i : Fin m, v i.castSucc *
            (if (i : ℕ) + 1 = m then -b * v (Fin.last m) else 0) =
            -b * w ⟨m - 1, Nat.sub_lt hpos_m Nat.zero_lt_one⟩ * v (Fin.last m) := by
          rw [Finset.sum_eq_single ⟨m - 1, Nat.sub_lt hpos_m Nat.zero_lt_one⟩]
          · have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hpos_m
            simp only [hm1, ↓reduceIte, w]
            ring
          · intro i _ hi
            have hi_lt := i.isLt
            have hne : (i : ℕ) + 1 ≠ m := by
              intro heq
              apply hi
              ext
              dsimp only
              omega
            simp [hne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        have hdist : ∑ i : Fin m, v i.castSucc * ((backwardEulerMatrix m b *ᵥ w) i +
            (if (i : ℕ) + 1 = m then -b * v (Fin.last m) else 0)) =
            ∑ i : Fin m, w i * (backwardEulerMatrix m b *ᵥ w) i +
            ∑ i : Fin m, v i.castSucc *
              (if (i : ℕ) + 1 = m then -b * v (Fin.last m) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [w]
          ring
        rw [hdist, hcross]
        ring
      have hsum_sq : ∑ i : Fin (m + 1), (v i) ^ 2 =
          ∑ i : Fin m, (w i) ^ 2 + (v (Fin.last m)) ^ 2 := by
        simp [Fin.sum_univ_castSucc, w]
      have hsq_nonneg :
          0 ≤ b * (v (Fin.last m) - w ⟨m - 1, Nat.sub_lt hpos_m Nat.zero_lt_one⟩) ^ 2 :=
        mul_nonneg hb (sq_nonneg _)
      have hlast_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
      rw [hdot_split, hsum_sq, hlast_eq]
      linarith

/-- Coercivity of the backward-Euler tridiagonal matrix (`prop:tridiagonal`):
$\langle v, A v \rangle \ge \|v\|_2^2$ for all $b \ge 0$. -/
theorem sum_sq_le_dotProduct_backwardEulerMatrix {m : ℕ} {b : ℝ} (hb : 0 ≤ b) (v : Fin m → ℝ) :
    ∑ i : Fin m, (v i) ^ 2 ≤ dotProduct v (backwardEulerMatrix m b *ᵥ v) := by
  have h := quadForm_backwardEulerMatrix_ge m hb v
  split_ifs at h with hm
  · have hnonneg : 0 ≤ b * (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) ^ 2 :=
      mul_nonneg hb (sq_nonneg _)
    linarith
  · linarith

/-- Strict positive definiteness of `backwardEulerMatrix m b` for all $b \ge 0$
(`prop:tridiagonal`). -/
theorem dotProduct_backwardEulerMatrix_pos {m : ℕ} {b : ℝ} (hb : 0 ≤ b) {v : Fin m → ℝ}
    (hv : v ≠ 0) :
    0 < dotProduct v (backwardEulerMatrix m b *ᵥ v) := by
  have hne : ∃ i : Fin m, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne
  have hpos_i₀ : 0 < (v i₀) ^ 2 := sq_pos_of_ne_zero hi₀
  have hsum_pos : 0 < ∑ i : Fin m, (v i) ^ 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg (v i)) ⟨i₀, Finset.mem_univ i₀, hpos_i₀⟩
  exact lt_of_lt_of_le hsum_pos (sum_sq_le_dotProduct_backwardEulerMatrix hb v)

/-- Nonsingularity and unique solvability of the backward implicit finite-difference step
(`eq:5.1`, `prop:tridiagonal`) for all $J \ge 2$ and $b \ge 0$. -/
theorem backwardEulerMatrix_isUnit_det (m : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    IsUnit (backwardEulerMatrix m b).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hmul
  have hdiff : backwardEulerMatrix m b *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, hmul, sub_self]
  by_contra hne
  have hv : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
  have hpos := dotProduct_backwardEulerMatrix_pos hb hv
  rw [hdiff, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

theorem backwardEuler_step_exists_unique (m : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (U_prev : Fin m → ℝ) (ϕ_bc : ℝ) :
    ∃! U_next : Fin m → ℝ,
      backwardEulerMatrix m b *ᵥ U_next = backwardEulerRhs m b U_prev ϕ_bc := by
  have hunit := backwardEulerMatrix_isUnit_det m hb
  refine ⟨(backwardEulerMatrix m b)⁻¹ *ᵥ backwardEulerRhs m b U_prev ϕ_bc, ?_, ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  · intro U hU
    rw [← hU, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- Spatial trapezoidal rule approximation of total mass (`eq:5.2`):
$\mu_n = \frac{\Delta x}{2} \sum_{j=0}^{J-1} (U_j^{n+1} + U_{j+1}^{n+1})$. -/
noncomputable def trapezoidalMass (J : ℕ) (U : Fin (J + 1) → ℝ) : ℝ :=
  (spatialStep J / 2) * ∑ j : Fin J, (U j.castSucc + U j.succ)

lemma trapezoidalMass_def (J : ℕ) (U : Fin (J + 1) → ℝ) :
    trapezoidalMass J U = (spatialStep J / 2) * ∑ j : Fin J, (U j.castSucc + U j.succ) := by
  unfold trapezoidalMass; rfl

theorem trapezoidalMass_add (J : ℕ) (U V : Fin (J + 1) → ℝ) :
    trapezoidalMass J (U + V) = trapezoidalMass J U + trapezoidalMass J V := by
  unfold trapezoidalMass
  simp only [Pi.add_apply]
  have hsum : ∑ j : Fin J, (U j.castSucc + V j.castSucc + (U j.succ + V j.succ)) =
      ∑ j : Fin J, (U j.castSucc + U j.succ) + ∑ j : Fin J, (V j.castSucc + V j.succ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

theorem trapezoidalMass_smul (J : ℕ) (c : ℝ) (U : Fin (J + 1) → ℝ) :
    trapezoidalMass J (c • U) = c * trapezoidalMass J U := by
  unfold trapezoidalMass
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j : Fin J, (c * U j.castSucc + c * U j.succ) =
      c * ∑ j : Fin J, (U j.castSucc + U j.succ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

theorem trapezoidalMass_nonneg {J : ℕ} {U : Fin (J + 1) → ℝ} (hU : ∀ j, 0 ≤ U j) :
    0 ≤ trapezoidalMass J U := by
  unfold trapezoidalMass spatialStep
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun j _ => add_nonneg (hU _) (hU _)

theorem trapezoidalMass_const {J : ℕ} (hJ : 1 ≤ J) (c : ℝ) :
    trapezoidalMass J (fun _ => c) = c := by
  unfold trapezoidalMass spatialStep
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

/-- General-diffusivity ($a > 0$) even-to-odd asymptotic switching-interval formula
$\frac{1}{a\pi^2}\ln\frac{1-\alpha}{\beta}$ (Section 5, Tables 1 and 2). -/
noncomputable def scaledEvenStageInterval (a α β : ℝ) : ℝ :=
  (1 / (a * Real.pi ^ 2)) * Real.log ((1 - α) / β)

/-- General-diffusivity ($a > 0$) odd-to-even asymptotic switching-interval formula
$\frac{1}{a\pi^2}\ln\frac{1-\beta}{\alpha}$ (Section 5, Tables 1 and 2). -/
noncomputable def scaledOddStageInterval (a α β : ℝ) : ℝ :=
  (1 / (a * Real.pi ^ 2)) * Real.log ((1 - β) / α)

theorem scaledEvenStageInterval_pos {a α β : ℝ} (ha : 0 < a) (hβ : 0 < β) (hsum : α + β < 1) :
    0 < scaledEvenStageInterval a α β := by
  unfold scaledEvenStageInterval
  refine mul_pos (one_div_pos.mpr (mul_pos ha (sq_pos_of_pos Real.pi_pos))) ?_
  refine Real.log_pos ?_
  rw [one_lt_div hβ]
  linarith

theorem scaledOddStageInterval_pos {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hsum : α + β < 1) :
    0 < scaledOddStageInterval a α β := by
  unfold scaledOddStageInterval
  refine mul_pos (one_div_pos.mpr (mul_pos ha (sq_pos_of_pos Real.pi_pos))) ?_
  refine Real.log_pos ?_
  rw [one_lt_div hα]
  linarith

theorem scaledStageIntervals_eq_of_symmetric {a α : ℝ} :
    scaledEvenStageInterval a α α = scaledOddStageInterval a α α := by
  unfold scaledEvenStageInterval scaledOddStageInterval
  rfl

end Papers.arxiv_2002_01536
