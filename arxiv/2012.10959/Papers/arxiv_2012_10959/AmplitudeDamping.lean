module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqing Jiang, Kun Wang, Xin Wang,
   "Physical Implementability of Linear Maps and Its Application in Error Mitigation",
   arXiv:2012.10959 (v1), https://arxiv.org/abs/2012.10959v1, DOI:
   https://doi.org/10.22331/q-2021-12-07-600. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10959.TwoChannel

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Physical Implementability of Inverse Amplitude Damping and Generalized Amplitude Damping Maps

Section 3.5 ("Analytic expression for particular linear maps" — amplitude damping and generalized
amplitude damping channels, Theorem 11, and Lemma 12) of Jiaqing Jiang, Kun Wang, and Xin Wang,
*"Physical Implementability of Linear Maps and Its Application in Error Mitigation"*
(`arXiv:2012.10959v1`).

## Main declarations

- `qubitProdEquiv`: row-major basis equivalence `Fin 2 × Fin 2 ≃ Fin 4` (`(0,0) ↦ 0`, `(0,1) ↦ 1`,
  `(1,0) ↦ 2`, `(1,1) ↦ 3`).
- `adKraus0`, `adKraus1`, `adChannel`, `isCPTP_adChannel`, `adInverseChannel`,
  `adInverseChannel_comp_adChannel`, `adChannel_comp_adInverseChannel`,
  `eq_adInverseChannel_of_comp_eq_id`, `isInvertibleMap_adChannel`, `isHPTP_adInverseChannel`,
  `choiOp_adInverseChannel`: the qubit amplitude damping channel $\mathcal{A}_\epsilon$ and its
  inverse map $\mathcal{A}_\epsilon^{-1}$ (`eq:AD-channel`).
- `adPrimalJ1`, `adPrimalJ2`, `isPrimalSDPFeasible_adInverseChannel`, `adDualM`, `adDualK`,
  `adDualN`, `isDualSDPFeasible_adDual`, `gamma_adInverseChannel`, `nu_adInverseChannel`,
  `traceNorm_choiOp_adInverseChannel`, `tendsto_nu_adInverseChannel_sub_logb_traceNorm`,
  `tendsto_gamma_adInverseChannel_div_traceNorm`: **Theorem 11** (`thm:AD channel`), exact
  physical implementability $\nu(\mathcal{A}_\epsilon^{-1}) = \log_2 \frac{1+\epsilon}{1-\epsilon}$
  and asymptotic saturation of the Choi trace-norm upper bound as $\epsilon \to 1^-$.
- `gadKraus1`, `gadKraus2`, `gadKraus3`, `gadKraus4`, `gadChannel`, `isCPTP_gadChannel`,
  `gadChannel_zero_eq_adChannel`, `gadInverseChannel`, `gadInverseChannel_zero_eq_adInverseChannel`,
  `gadInverseChannel_comp_gadChannel`, `gadChannel_comp_gadInverseChannel`,
  `eq_gadInverseChannel_of_comp_eq_id`, `isInvertibleMap_gadChannel`, `isHPTP_gadInverseChannel`,
  `choiOp_gadInverseChannel`: the qubit generalized amplitude damping channel $\mathcal{A}_{y,N}$
  and its inverse map $\mathcal{A}_{y,N}^{-1}$.
- `gadCase1J1`, `gadCase1J2`, `isPrimalSDPFeasible_gadCase1`, `gadCase2J1`, `gadCase2J2`,
  `isPrimalSDPFeasible_gadCase2`, `gadCase2M`, `gadCase2K`, `gadCase2N`,
  `not_posSemidef_gad_case2_source_dual_slack`, `not_isDualSDPFeasible_gad_case2_source_dual`,
  `isDualSDPFeasible_gadCase2`, `gamma_gadInverseChannel`, `nu_gadInverseChannel`: **Lemma 12**
  (`lemma:generalized AD`, `eq:generalized AD`), exact physical implementability
  $\gamma(\mathcal{A}_{y,N}^{-1}) = \frac{1 + |y - 2Ny|}{1 - y}$.

## Source correspondence

-  (Section 3.5, L1012–1030): `adKraus0`, `adKraus1`, `adChannel`,
  `adInverseChannel`, `choiOp_adInverseChannel`.
- , ,  (Theorem 11,
  L1031–1092): `gamma_adInverseChannel`, `nu_adInverseChannel`,
  `traceNorm_choiOp_adInverseChannel`, `tendsto_nu_adInverseChannel_sub_logb_traceNorm`,
  `tendsto_gamma_adInverseChannel_div_traceNorm`.
- Generalized amplitude damping setup (L1106–1139): `gadKraus1`–`gadKraus4`, `gadChannel`,
  `gadChannel_zero_eq_adChannel`, `gadInverseChannel`, `choiOp_gadInverseChannel`.
- ,  (Lemma 12, L1141–1230):
  `gamma_gadInverseChannel`, `nu_gadInverseChannel`.

## Formalization Notes

- In the proof of Lemma 12 (, Case 2 $N > 1/2$, L1225–1228 of
  `arXiv:2012.10959v1`), the printed dual variable
  $N_A = \begin{bmatrix} 1 & 1 \\ 1 & 0 \end{bmatrix}$ violates the positive-semidefiniteness
  constraint $M_{AB} + N_A \otimes I_B \ge 0$ of `eq:r-SDP-Dual` (refuted in
  `not_posSemidef_gad_case2_source_dual_slack` and `not_isDualSDPFeasible_gad_case2_source_dual`).
  Replacing the off-diagonal signs via `gadCase2N := !![1, -1; -1, 0]` yields
  $M_{AB} + N_A \otimes I_B = \mathrm{diag}(2, 0, 0, 0) \ge 0$ with $\mathrm{Tr}\, N_A = 1$
  (`isDualSDPFeasible_gadCase2`), leaving the statement of Lemma 12 unchanged. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2012_10959

/-! ### Computational-basis indexing and 4×4 PSD helpers -/

section MatrixHelpers

/-- Row-major two-qubit computational-basis indexing `(0,0) ↦ 0`, `(0,1) ↦ 1`, `(1,0) ↦ 2`,
`(1,1) ↦ 3`, typing `finProdFinEquiv` directly with codomain `Fin 4`. -/
def qubitProdEquiv : Fin 2 × Fin 2 ≃ Fin 4 :=
  finProdFinEquiv

theorem qubitProdEquiv_def : qubitProdEquiv = finProdFinEquiv := by rfl

@[simp, grind =]
theorem qubitProdEquiv_00 : qubitProdEquiv (0, 0) = 0 := by rfl

@[simp, grind =]
theorem qubitProdEquiv_01 : qubitProdEquiv (0, 1) = 1 := by rfl

@[simp, grind =]
theorem qubitProdEquiv_10 : qubitProdEquiv (1, 0) = 2 := by rfl

@[simp, grind =]
theorem qubitProdEquiv_11 : qubitProdEquiv (1, 1) = 3 := by rfl

private lemma ofReal_sqrt_mul_self {x : ℝ} (hx : 0 ≤ x) :
    (√x : ℂ) * (√x : ℂ) = (x : ℂ) := by
  norm_cast
  exact Real.mul_self_sqrt hx

private lemma ofReal_sqrt_ne_zero {x : ℝ} (hx : 0 < x) :
    (√x : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hx)

private lemma posSemidef_diag_four {d₀ d₁ d₂ d₃ : ℝ}
    (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (h₃ : 0 ≤ d₃) :
    (!![(d₀ : ℂ), 0, 0, 0;
        0, (d₁ : ℂ), 0, 0;
        0, 0, (d₂ : ℂ), 0;
        0, 0, 0, (d₃ : ℂ)]).PosSemidef := by
  have hH : (!![(d₀ : ℂ), 0, 0, 0;
                0, (d₁ : ℂ), 0, 0;
                0, 0, (d₂ : ℂ), 0;
                0, 0, 0, (d₃ : ℂ)]).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  have hquad :
      star x ⬝ᵥ
        (!![(d₀ : ℂ), 0, 0, 0;
            0, (d₁ : ℂ), 0, 0;
            0, 0, (d₂ : ℂ), 0;
            0, 0, 0, (d₃ : ℂ)]) *ᵥ x =
        (d₀ : ℂ) * (star (x 0) * x 0) + (d₁ : ℂ) * (star (x 1) * x 1) +
          (d₂ : ℂ) * (star (x 2) * x 2) + (d₃ : ℂ) * (star (x 3) * x 3) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Pi.star_apply]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
    ring
  rw [hquad]
  exact add_nonneg
    (add_nonneg
      (add_nonneg
        (mul_nonneg (Complex.zero_le_real.mpr h₀) (star_mul_self_nonneg (x 0)))
        (mul_nonneg (Complex.zero_le_real.mpr h₁) (star_mul_self_nonneg (x 1))))
      (mul_nonneg (Complex.zero_le_real.mpr h₂) (star_mul_self_nonneg (x 2))))
    (mul_nonneg (Complex.zero_le_real.mpr h₃) (star_mul_self_nonneg (x 3)))

private lemma posSemidef_corner_four {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    (!![(a : ℂ), 0, 0, (b : ℂ);
        0, 0, 0, 0;
        0, 0, 0, 0;
        (b : ℂ), 0, 0, (a : ℂ)]).PosSemidef := by
  have hH : (!![(a : ℂ), 0, 0, (b : ℂ);
                0, 0, 0, 0;
                0, 0, 0, 0;
                (b : ℂ), 0, 0, (a : ℂ)]).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  have hquad :
      star x ⬝ᵥ
        (!![(a : ℂ), 0, 0, (b : ℂ);
            0, 0, 0, 0;
            0, 0, 0, 0;
            (b : ℂ), 0, 0, (a : ℂ)]) *ᵥ x =
        (((a - b : ℝ) : ℂ)) * (star (x 0) * x 0 + star (x 3) * x 3) +
          (b : ℂ) * (star (x 0 + x 3) * (x 0 + x 3)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Pi.star_apply, star_add,
      Complex.ofReal_sub]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
    ring
  rw [hquad]
  exact add_nonneg
    (mul_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr hba))
      (add_nonneg (star_mul_self_nonneg (x 0)) (star_mul_self_nonneg (x 3))))
    (mul_nonneg (Complex.zero_le_real.mpr hb) (star_mul_self_nonneg (x 0 + x 3)))

end MatrixHelpers

/-! ### Amplitude damping channel and its inverse (`eq:AD-channel`) -/

section AmplitudeDampingChannel

/-- First Kraus operator $A_0 = |0\rangle\langle 0| + \sqrt{1-\epsilon}\,|1\rangle\langle 1|$ of the
qubit amplitude damping channel (`eq:AD-channel`). -/
def adKraus0 (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, (√(1 - ε) : ℂ)]

theorem adKraus0_def (ε : ℝ) :
    adKraus0 ε = !![1, 0; 0, (√(1 - ε) : ℂ)] := by rfl

/-- Second Kraus operator $A_1 = \sqrt{\epsilon}\,|0\rangle\langle 1|$ of the qubit amplitude
damping channel (`eq:AD-channel`). -/
def adKraus1 (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (√ε : ℂ); 0, 0]

theorem adKraus1_def (ε : ℝ) :
    adKraus1 ε = !![0, (√ε : ℂ); 0, 0] := by rfl

/-- The qubit amplitude damping channel
$\mathcal{A}_\epsilon(\rho) = A_0 \rho A_0^\dagger + A_1 \rho A_1^\dagger$ (`eq:AD-channel`). -/
def adChannel (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun ρ := adKraus0 ε * ρ * (adKraus0 ε)ᴴ + adKraus1 ε * ρ * (adKraus1 ε)ᴴ
  map_add' ρ₁ ρ₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c ρ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]

theorem adChannel_def (ε : ℝ) :
    ⇑(adChannel ε) =
      fun ρ ↦ adKraus0 ε * ρ * (adKraus0 ε)ᴴ + adKraus1 ε * ρ * (adKraus1 ε)ᴴ := by rfl

@[simp, grind =]
theorem adChannel_apply (ε : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    adChannel ε ρ = adKraus0 ε * ρ * (adKraus0 ε)ᴴ + adKraus1 ε * ρ * (adKraus1 ε)ᴴ := by rfl

private lemma adChannel_eq_matrix {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    adChannel ε ρ =
      !![ρ 0 0 + (ε : ℂ) * ρ 1 1, (√(1 - ε) : ℂ) * ρ 0 1;
         (√(1 - ε) : ℂ) * ρ 1 0, (1 - (ε : ℂ)) * ρ 1 1] := by
  have hsq1 : (√(1 - ε) : ℂ) * (√(1 - ε) : ℂ) = 1 - (ε : ℂ) := by
    simpa [Complex.ofReal_sub] using ofReal_sqrt_mul_self (sub_nonneg.mpr hε₁)
  have hsq0 : (√ε : ℂ) * (√ε : ℂ) = (ε : ℂ) := ofReal_sqrt_mul_self hε₀
  ext i j
  simp only [adChannel_apply, adKraus0_def, adKraus1_def, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination ρ 1 1 * hsq0
  · ring
  · linear_combination ρ 1 1 * hsq1

/-- For $\epsilon \in [0, 1]$, the amplitude damping channel $\mathcal{A}_\epsilon$ is completely
positive and trace-preserving (`CPTP`). -/
theorem isCPTP_adChannel {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    IsCPTP (adChannel ε) := by
  let L : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![adKraus0 ε, adKraus1 ε]
  have hL : ∀ ρ, adChannel ε ρ = ∑ s : Fin 2, L s * ρ * (L s)ᴴ := fun ρ ↦ by
    simp [L, Fin.sum_univ_two, adChannel_apply]
  refine isCPTP_iff.mpr ⟨isCP_of_eq_sum_mul_conjTranspose L hL, ?_⟩
  rw [isTP_iff]
  intro ρ
  rw [adChannel_eq_matrix hε₀ hε₁ ρ]
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Explicit inverse linear map $\mathcal{A}_\epsilon^{-1}$ of the qubit amplitude damping channel
for $\epsilon \in [0, 1)$. -/
def adInverseChannel (ε : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun ρ :=
    !![ρ 0 0 - (ε : ℂ) / (1 - ε) * ρ 1 1, ρ 0 1 / (√(1 - ε) : ℂ);
       ρ 1 0 / (√(1 - ε) : ℂ), ρ 1 1 / (1 - (ε : ℂ))]
  map_add' ρ₁ ρ₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c ρ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

theorem adInverseChannel_def (ε : ℝ) :
    ⇑(adInverseChannel ε) = fun ρ ↦
      !![ρ 0 0 - (ε : ℂ) / (1 - ε) * ρ 1 1, ρ 0 1 / (√(1 - ε) : ℂ);
         ρ 1 0 / (√(1 - ε) : ℂ), ρ 1 1 / (1 - (ε : ℂ))] := by rfl

@[simp, grind =]
theorem adInverseChannel_apply (ε : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    adInverseChannel ε ρ =
      !![ρ 0 0 - (ε : ℂ) / (1 - ε) * ρ 1 1, ρ 0 1 / (√(1 - ε) : ℂ);
         ρ 1 0 / (√(1 - ε) : ℂ), ρ 1 1 / (1 - (ε : ℂ))] := by rfl

/-- Left inverse identity $\mathcal{A}_\epsilon^{-1} \circ \mathcal{A}_\epsilon = \mathrm{id}$ for
$\epsilon \in [0, 1)$. -/
theorem adInverseChannel_comp_adChannel {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (adInverseChannel ε).comp (adChannel ε) = LinearMap.id := by
  have h1 : (1 : ℂ) - (ε : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hε₁).ne'
  have hs : (√(1 - ε) : ℂ) ≠ 0 := ofReal_sqrt_ne_zero (sub_pos.mpr hε₁)
  ext ρ i j
  rw [LinearMap.comp_apply, LinearMap.id_apply, adChannel_eq_matrix hε₀ hε₁.le ρ,
    adInverseChannel_apply]
  fin_cases i <;> fin_cases j <;> simp
  · field_simp [h1]; ring
  · field_simp [hs]
  · field_simp [hs]
  · field_simp [h1]

/-- Right inverse identity $\mathcal{A}_\epsilon \circ \mathcal{A}_\epsilon^{-1} = \mathrm{id}$ for
$\epsilon \in [0, 1)$. -/
theorem adChannel_comp_adInverseChannel {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (adChannel ε).comp (adInverseChannel ε) = LinearMap.id := by
  ext ρ i j
  have hleft : ∀ X, adInverseChannel ε (adChannel ε X) = X := fun X ↦
    congrArg (fun L ↦ L X) (adInverseChannel_comp_adChannel hε₀ hε₁)
  exact congrArg (fun M ↦ M i j) (comp_right_eq_id_of_left_inv hleft ρ)

/-- Uniqueness of the inverse map: for $\epsilon \in [0, 1)$, any left inverse of `adChannel ε`
equals `adInverseChannel ε`. -/
theorem eq_adInverseChannel_of_comp_eq_id {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    {N : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)}
    (hN : ∀ X, N (adChannel ε X) = X) : N = adInverseChannel ε := by
  ext X i j
  have hR := congrArg (fun L ↦ L X) (adChannel_comp_adInverseChannel hε₀ hε₁)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hR
  calc N X i j = N (adChannel ε (adInverseChannel ε X)) i j := by rw [hR]
    _ = adInverseChannel ε X i j := by rw [hN]

/-- For $\epsilon \in [0, 1)$, the amplitude damping channel $\mathcal{A}_\epsilon$ is invertible
(`equ:inverse`). -/
theorem isInvertibleMap_adChannel {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    IsInvertibleMap (adChannel ε) :=
  isInvertibleMap_iff.mpr
    ⟨adInverseChannel ε, fun X ↦ congrArg (fun L ↦ L X) (adInverseChannel_comp_adChannel hε₀ hε₁)⟩

/-- For $\epsilon \in [0, 1)$, the inverse amplitude damping map $\mathcal{A}_\epsilon^{-1}$ is
Hermitian-preserving and trace-preserving (`HPTP`). -/
theorem isHPTP_adInverseChannel {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    IsHPTP (adInverseChannel ε) :=
  isHPTP_inverse_of_isCPTP (isCPTP_adChannel hε₀ hε₁.le) fun X ↦
    congrArg (fun L ↦ L X) (adInverseChannel_comp_adChannel hε₀ hε₁)

/-- Choi operator $J_{\mathcal{A}_\epsilon^{-1}}$ of the inverse amplitude damping map in the
standard computational basis (`(0,0), (0,1), (1,0), (1,1)` via `qubitProdEquiv`), matching
Section 4, L1022–1028. -/
theorem choiOp_adInverseChannel (ε : ℝ) :
    choiOp (adInverseChannel ε) =
      (!![1, 0, 0, 1 / (√(1 - ε) : ℂ);
          0, 0, 0, 0;
          0, 0, -(ε : ℂ) / (1 - ε), 0;
          1 / (√(1 - ε) : ℂ), 0, 0, 1 / (1 - (ε : ℂ))]).submatrix
        qubitProdEquiv qubitProdEquiv := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [choiOp_apply, adInverseChannel_apply]
  ring

end AmplitudeDampingChannel

/-! ### Theorem 11: Physical implementability of $\mathcal{A}_\epsilon^{-1}$ (`thm:AD channel`) -/

section AmplitudeDampingTheorem

/-- Primal SDP operator $J_1$ for $\mathcal{A}_\epsilon^{-1}$ in Theorem 11 (L1045–1051). -/
def adPrimalJ1 (ε : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (!![1 / (1 - (ε : ℂ)), 0, 0, 1 / (√(1 - ε) : ℂ);
      0, 0, 0, 0;
      0, 0, 0, 0;
      1 / (√(1 - ε) : ℂ), 0, 0, 1 / (1 - (ε : ℂ))]).submatrix
    qubitProdEquiv qubitProdEquiv

theorem adPrimalJ1_def (ε : ℝ) :
    adPrimalJ1 ε =
      (!![1 / (1 - (ε : ℂ)), 0, 0, 1 / (√(1 - ε) : ℂ);
          0, 0, 0, 0;
          0, 0, 0, 0;
          1 / (√(1 - ε) : ℂ), 0, 0, 1 / (1 - (ε : ℂ))]).submatrix
        qubitProdEquiv qubitProdEquiv := by rfl

/-- Primal SDP operator $J_2$ for $\mathcal{A}_\epsilon^{-1}$ in Theorem 11 (L1052–1057). -/
def adPrimalJ2 (ε : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (!![(ε : ℂ) / (1 - ε), 0, 0, 0;
      0, 0, 0, 0;
      0, 0, (ε : ℂ) / (1 - ε), 0;
      0, 0, 0, 0]).submatrix
    qubitProdEquiv qubitProdEquiv

theorem adPrimalJ2_def (ε : ℝ) :
    adPrimalJ2 ε =
      (!![(ε : ℂ) / (1 - ε), 0, 0, 0;
          0, 0, 0, 0;
          0, 0, (ε : ℂ) / (1 - ε), 0;
          0, 0, 0, 0]).submatrix
        qubitProdEquiv qubitProdEquiv := by rfl

/-- Primal SDP feasibility of $(1/(1-\epsilon), \epsilon/(1-\epsilon), J_1, J_2)$ in Theorem 11
(`eq:AD channel 1`, L1043–1063). -/
theorem isPrimalSDPFeasible_adInverseChannel {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    IsPrimalSDPFeasible (adInverseChannel ε) (1 / (1 - ε)) (ε / (1 - ε))
      (adPrimalJ1 ε) (adPrimalJ2 ε) := by
  have hpos : 0 < 1 - ε := sub_pos.mpr hε₁
  have h1c : (1 : ℂ) - (ε : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [isPrimalSDPFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [choiOp_adInverseChannel, adPrimalJ1_def, adPrimalJ2_def]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp
    · field_simp [h1c]
    · ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adPrimalJ1_def, Matrix.partialTraceRight_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adPrimalJ2_def, Matrix.partialTraceRight_apply, Fin.sum_univ_two]
  · have hb : 0 ≤ 1 / √(1 - ε) := by positivity
    have hba : 1 / √(1 - ε) ≤ 1 / (1 - ε) := by
      have hsq_le : 1 - ε ≤ √(1 - ε) := by
        have hle1 : √(1 - ε) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
        nlinarith [Real.mul_self_sqrt hpos.le, Real.sqrt_nonneg (1 - ε)]
      exact div_le_div_of_nonneg_left zero_le_one hpos hsq_le
    have heq : adPrimalJ1 ε =
        (!![(((1 / (1 - ε) : ℝ) : ℂ)), 0, 0, (((1 / √(1 - ε) : ℝ) : ℂ));
            0, 0, 0, 0;
            0, 0, 0, 0;
            (((1 / √(1 - ε) : ℝ) : ℂ)), 0, 0, (((1 / (1 - ε) : ℝ) : ℂ))]).submatrix
          qubitProdEquiv qubitProdEquiv := by
      rw [adPrimalJ1_def]; push_cast; rfl
    rw [heq]
    exact (posSemidef_corner_four hb hba).submatrix qubitProdEquiv
  · have hd : 0 ≤ ε / (1 - ε) := div_nonneg hε₀ hpos.le
    have heq : adPrimalJ2 ε =
        (!![(((ε / (1 - ε) : ℝ) : ℂ)), 0, 0, 0;
            0, (0 : ℝ), 0, 0;
            0, 0, (((ε / (1 - ε) : ℝ) : ℂ)), 0;
            0, 0, 0, (0 : ℝ)]).submatrix
          qubitProdEquiv qubitProdEquiv := by
      rw [adPrimalJ2_def]; push_cast; rfl
    rw [heq]
    exact (posSemidef_diag_four hd le_rfl hd le_rfl).submatrix qubitProdEquiv

/-- Dual SDP matrix $M_{AB}$ in Theorem 11 (L1067–1073) and Lemma 12 Case 1 (L1173–1179). -/
def adDualM : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (!![(1 : ℂ), 0, 1, 0;
      0, 1, 0, 1;
      1, 0, -2, 0;
      0, 1, 0, 0]).submatrix
    qubitProdEquiv qubitProdEquiv

theorem adDualM_def :
    adDualM =
      (!![(1 : ℂ), 0, 1, 0;
          0, 1, 0, 1;
          1, 0, -2, 0;
          0, 1, 0, 0]).submatrix
        qubitProdEquiv qubitProdEquiv := by rfl

/-- Dual SDP matrix $K_A = \begin{bmatrix} 1 & 1 \\ 1 & 0 \end{bmatrix}$ in Theorem 11 (L1074–1078)
and Lemma 12 Case 1 (L1181–1184). -/
def adDualK : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 1; 1, 0]

theorem adDualK_def :
    adDualK = !![(1 : ℂ), 1; 1, 0] := by rfl

/-- Dual SDP matrix $N_A = \begin{bmatrix} -1 & -1 \\ -1 & 2 \end{bmatrix}$ in Theorem 11
(L1079–1083) and Lemma 12 Case 1 (L1186–1189). -/
def adDualN : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(-1 : ℂ), -1; -1, 2]

theorem adDualN_def :
    adDualN = !![(-1 : ℂ), -1; -1, 2] := by rfl

/-- Dual SDP feasibility of `(adDualM, adDualN, adDualK)` (L1085–1086, L1173–1189). -/
theorem isDualSDPFeasible_adDual :
    IsDualSDPFeasible adDualM adDualN adDualK := by
  rw [isDualSDPFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [adDualM_def]
    refine Matrix.IsHermitian.submatrix ?_ qubitProdEquiv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [adDualN_def, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [adDualK_def, Matrix.conjTranspose_apply]
  · simp [adDualN_def, Matrix.trace, Fin.sum_univ_two]; norm_num
  · simp [adDualK_def, Matrix.trace, Fin.sum_univ_two]
  · have heq : adDualM + adDualN ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (!![((0 : ℝ) : ℂ), 0, 0, 0;
            0, ((0 : ℝ) : ℂ), 0, 0;
            0, 0, ((0 : ℝ) : ℂ), 0;
            0, 0, 0, ((2 : ℝ) : ℂ)]).submatrix qubitProdEquiv qubitProdEquiv := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        simp [adDualM_def, adDualN_def, Matrix.kroneckerMap_apply]
    rw [heq]
    exact (posSemidef_diag_four le_rfl le_rfl le_rfl (by norm_num)).submatrix qubitProdEquiv
  · have heq : -adDualM + adDualK ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (!![((0 : ℝ) : ℂ), 0, 0, 0;
            0, ((0 : ℝ) : ℂ), 0, 0;
            0, 0, ((2 : ℝ) : ℂ), 0;
            0, 0, 0, ((0 : ℝ) : ℂ)]).submatrix qubitProdEquiv qubitProdEquiv := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        simp [adDualM_def, adDualK_def, Matrix.kroneckerMap_apply]
    rw [heq]
    exact (posSemidef_diag_four le_rfl le_rfl (by norm_num) le_rfl).submatrix qubitProdEquiv

/-- **Theorem 11** (`thm:AD channel`, exponentiated form): for $\epsilon \in [0, 1)$,
$\gamma(\mathcal{A}_\epsilon^{-1}) = \frac{1 + \epsilon}{1 - \epsilon}$. -/
theorem gamma_adInverseChannel {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    gamma (adInverseChannel ε) = (1 + ε) / (1 - ε) := by
  apply le_antisymm
  · calc gamma (adInverseChannel ε)
        ≤ 1 / (1 - ε) + ε / (1 - ε) :=
          gamma_le_of_isPrimalSDPFeasible (isPrimalSDPFeasible_adInverseChannel hε₀ hε₁)
      _ = (1 + ε) / (1 - ε) := by ring
  · have hle := dual_le_gamma (isHPTP_adInverseChannel hε₀ hε₁) isDualSDPFeasible_adDual
    have htr : (adDualM * choiOp (adInverseChannel ε)).trace =
        (((1 + ε) / (1 - ε) : ℝ) : ℂ) := by
      have h1c : (1 : ℂ) - (ε : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hε₁).ne'
      rw [adDualM_def, choiOp_adInverseChannel]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.submatrix_apply,
        qubitProdEquiv_00, qubitProdEquiv_01, qubitProdEquiv_10, qubitProdEquiv_11]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
      push_cast
      field_simp [h1c]
      ring
    have hre : (adDualM * choiOp (adInverseChannel ε)).trace.re = (1 + ε) / (1 - ε) := by
      rw [htr, Complex.ofReal_re]
    linarith

/-- **Theorem 11** (`thm:AD channel`, logarithmic form): for $\epsilon \in [0, 1)$,
$\nu(\mathcal{A}_\epsilon^{-1}) = \log_2 \frac{1 + \epsilon}{1 - \epsilon}$. -/
theorem nu_adInverseChannel {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    nu (adInverseChannel ε) = Real.logb 2 ((1 + ε) / (1 - ε)) := by
  rw [nu_def, gamma_adInverseChannel hε₀ hε₁]

/-- Exact Choi trace norm $\|J_{\mathcal{A}_\epsilon^{-1}}\|_1 = \frac{2}{1 - \epsilon}$ for
$\epsilon \in [0, 1)$. -/
theorem traceNorm_choiOp_adInverseChannel {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (choiOp (adInverseChannel ε)).traceNorm = 2 / (1 - ε) := by
  have hpos1 : 0 < 1 - ε := sub_pos.mpr hε₁
  have hpos2 : 0 < 2 - ε := by linarith
  let s : ℝ := √(2 - ε)
  have hs_sq : s * s = 2 - ε := Real.mul_self_sqrt hpos2.le
  let u : ℝ := √(1 - ε) / s
  let v : ℝ := 1 / s
  have huv : u * u + v * v = 1 := by
    dsimp [u, v]
    have hnum : √(1 - ε) * √(1 - ε) = 1 - ε := Real.mul_self_sqrt hpos1.le
    calc (√(1 - ε) / s) * (√(1 - ε) / s) + (1 / s) * (1 / s)
        = (√(1 - ε) * √(1 - ε) + 1) / (s * s) := by ring
      _ = (2 - ε) / (2 - ε) := by rw [hnum, hs_sq]; ring
      _ = 1 := div_self hpos2.ne'
  let Umat : Matrix (Fin 4) (Fin 4) ℂ :=
    !![(u : ℂ), 0, 0, -(v : ℂ);
       0, 1, 0, 0;
       0, 0, 1, 0;
       (v : ℂ), 0, 0, (u : ℂ)]
  have hU_unit : Umat ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have huv_c : (u : ℂ) * (u : ℂ) + (v : ℂ) * (v : ℂ) = 1 := by exact_mod_cast huv
    ext i j
    simp only [Umat, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination huv_c
    · ring
    · ring
    · linear_combination huv_c
  let U : Matrix.unitaryGroup (Fin 4) ℂ := ⟨Umat, hU_unit⟩
  let Ustar : Matrix.unitaryGroup (Fin 4) ℂ := star U
  obtain ⟨d0, hd0⟩ : ∃ x : ℂ, x = (((2 - ε) / (1 - ε) : ℝ) : ℂ) := ⟨_, rfl⟩
  let d : Fin 4 → ℂ :=
    ![d0, 0, (((-ε) / (1 - ε) : ℝ) : ℂ), 0]
  let M4 : Matrix (Fin 4) (Fin 4) ℂ :=
    !![1, 0, 0, 1 / (√(1 - ε) : ℂ);
       0, 0, 0, 0;
       0, 0, -(ε : ℂ) / (1 - ε), 0;
       1 / (√(1 - ε) : ℂ), 0, 0, 1 / (1 - (ε : ℂ))]
  have hM4_eq : M4 = (U : Matrix (Fin 4) (Fin 4) ℂ) * Matrix.diagonal d *
      (Ustar : Matrix (Fin 4) (Fin 4) ℂ) := by
    have h1c : (1 : ℂ) - (ε : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr hpos1.ne'
    have hs_c : (s : ℂ) ≠ 0 := ofReal_sqrt_ne_zero hpos2
    have hsq1_c : (√(1 - ε) : ℂ) ≠ 0 := ofReal_sqrt_ne_zero hpos1
    have hnum_c : (√(1 - ε) : ℂ) ^ 2 = 1 - (ε : ℂ) := by
      rw [sq]
      simpa [Complex.ofReal_sub] using ofReal_sqrt_mul_self hpos1.le
    have hssq_c : (s : ℂ) ^ 2 = 2 - (ε : ℂ) := by
      dsimp [s]
      rw [sq]
      simpa [Complex.ofReal_sub] using ofReal_sqrt_mul_self hpos2.le
    have hu2_c : (u : ℂ) * d0 * (u : ℂ) = 1 := by
      rw [hd0]; dsimp [u]; push_cast; field_simp; rw [hnum_c, hssq_c]; ring
    have huv_c : (u : ℂ) * d0 * (v : ℂ) = ((√(1 - ε) : ℂ))⁻¹ := by
      rw [hd0]; dsimp [u, v]; push_cast; field_simp; rw [hnum_c, hssq_c]; ring
    have hv2_c : (v : ℂ) * d0 * (v : ℂ) = (1 - (ε : ℂ))⁻¹ := by
      rw [hd0]; dsimp [v]; push_cast; field_simp; rw [hssq_c]
    change M4 = Umat * Matrix.diagonal d * Umatᴴ
    ext i j
    simp only [M4, Umat, d, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination -hu2_c
    · linear_combination -huv_c
    · linear_combination -huv_c
    · linear_combination -hv2_c
  rw [choiOp_adInverseChannel, Matrix.traceNorm_submatrix_equiv]
  change M4.traceNorm = 2 / (1 - ε)
  rw [hM4_eq, Matrix.traceNorm_mul_unitary, Matrix.traceNorm_unitary_mul, Matrix.traceNorm_diagonal]
  simp only [Fin.sum_univ_four, d, hd0, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Complex.norm_real, Real.norm_eq_abs, norm_zero]
  have habs1 : |(2 - ε) / (1 - ε)| = (2 - ε) / (1 - ε) :=
    abs_of_nonneg (div_nonneg hpos2.le hpos1.le)
  have habs2 : |(-ε) / (1 - ε)| = ε / (1 - ε) := by
    rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hε₀ hpos1.le)]
  rw [habs1, habs2]
  ring

/-- **Theorem 11** (`thm:AD channel`, L1035–1038, ratio form): as $\epsilon \to 1^-$,
$\gamma(\mathcal{A}_\epsilon^{-1}) / \|J_{\mathcal{A}_\epsilon^{-1}}\|_1 \to 1$, saturating the
trace-norm upper bound of Theorem 10 (`thm:boundtracenorm`). -/
theorem tendsto_gamma_adInverseChannel_div_traceNorm :
    Filter.Tendsto
      (fun ε : ℝ ↦ gamma (adInverseChannel ε) / (choiOp (adInverseChannel ε)).traceNorm)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  have heq :
      (fun ε : ℝ ↦ (1 + ε) / 2) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
        fun ε : ℝ ↦ gamma (adInverseChannel ε) / (choiOp (adInverseChannel ε)).traceNorm := by
    filter_upwards [hmem] with ε hε
    have hpos : 0 < 1 - ε := sub_pos.mpr hε.2
    rw [gamma_adInverseChannel hε.1.le hε.2, traceNorm_choiOp_adInverseChannel hε.1.le hε.2]
    field_simp [hpos.ne']
  have hcont : Continuous (fun ε : ℝ ↦ (1 + ε) / 2) := by continuity
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ (1 + ε) / 2) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' heq

/-- **Theorem 11** (`thm:AD channel`, L1035–1038, logarithmic difference form): as
$\epsilon \to 1^-$,
$\nu(\mathcal{A}_\epsilon^{-1}) - \log_2 \|J_{\mathcal{A}_\epsilon^{-1}}\|_1 \to 0$. -/
theorem tendsto_nu_adInverseChannel_sub_logb_traceNorm :
    Filter.Tendsto
      (fun ε : ℝ ↦
        nu (adInverseChannel ε) - Real.logb 2 (choiOp (adInverseChannel ε)).traceNorm)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  have heq :
      (fun ε : ℝ ↦ Real.logb 2 ((1 + ε) / 2)) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
        fun ε : ℝ ↦
          nu (adInverseChannel ε) - Real.logb 2 (choiOp (adInverseChannel ε)).traceNorm := by
    filter_upwards [hmem] with ε hε
    have hpos : 0 < 1 - ε := sub_pos.mpr hε.2
    have hnum_pos : 0 < (1 + ε) / (1 - ε) := div_pos (by linarith [hε.1]) hpos
    have hden_pos : 0 < 2 / (1 - ε) := div_pos zero_lt_two hpos
    rw [nu_adInverseChannel hε.1.le hε.2, traceNorm_choiOp_adInverseChannel hε.1.le hε.2,
      ← Real.logb_div hnum_pos.ne' hden_pos.ne']
    congr 1
    field_simp [hpos.ne']
  have hcont_inner : Filter.Tendsto (fun ε : ℝ ↦ (1 + ε) / 2)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    have hcont : Continuous (fun ε : ℝ ↦ (1 + ε) / 2) := by continuity
    simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  have hlog : ContinuousAt (Real.logb 2) 1 := by
    unfold Real.logb
    exact (Real.continuousAt_log one_ne_zero).div_const (Real.log 2)
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ Real.logb 2 ((1 + ε) / 2))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hcomp := hlog.tendsto.comp hcont_inner
    rw [Real.logb_one] at hcomp
    exact hcomp
  exact hlim.congr' heq

end AmplitudeDampingTheorem

/-! ### Generalized amplitude damping channel and its inverse (L1106–1139) -/

section GeneralizedAmplitudeDampingChannel

/-- First Kraus operator $A_1 = \sqrt{1-N}(|0\rangle\langle 0| + \sqrt{1-y}\,|1\rangle\langle 1|)$
of the generalized amplitude damping channel (L1123). -/
def gadKraus1 (y N : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(√(1 - N) : ℂ), 0; 0, (√(1 - N) : ℂ) * (√(1 - y) : ℂ)]

theorem gadKraus1_def (y N : ℝ) :
    gadKraus1 y N = !![(√(1 - N) : ℂ), 0; 0, (√(1 - N) : ℂ) * (√(1 - y) : ℂ)] := by rfl

/-- Second Kraus operator $A_2 = \sqrt{y(1-N)}\,|0\rangle\langle 1|$ of the generalized amplitude
damping channel (L1124). -/
def gadKraus2 (y N : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (√(y * (1 - N)) : ℂ); 0, 0]

theorem gadKraus2_def (y N : ℝ) :
    gadKraus2 y N = !![0, (√(y * (1 - N)) : ℂ); 0, 0] := by rfl

/-- Third Kraus operator $A_3 = \sqrt{N}(\sqrt{1-y}\,|0\rangle\langle 0| + |1\rangle\langle 1|)$
of the generalized amplitude damping channel (L1125). -/
def gadKraus3 (y N : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(√N : ℂ) * (√(1 - y) : ℂ), 0; 0, (√N : ℂ)]

theorem gadKraus3_def (y N : ℝ) :
    gadKraus3 y N = !![(√N : ℂ) * (√(1 - y) : ℂ), 0; 0, (√N : ℂ)] := by rfl

/-- Fourth Kraus operator $A_4 = \sqrt{yN}\,|1\rangle\langle 0|$ of the generalized amplitude
damping channel (L1126). -/
def gadKraus4 (y N : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 0; (√(y * N) : ℂ), 0]

theorem gadKraus4_def (y N : ℝ) :
    gadKraus4 y N = !![0, 0; (√(y * N) : ℂ), 0] := by rfl

/-- The qubit generalized amplitude damping channel
$\mathcal{A}_{y,N}(\rho) = \sum_{k=1}^4 A_k \rho A_k^\dagger$ (L1115–1119). -/
def gadChannel (y N : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun ρ :=
    gadKraus1 y N * ρ * (gadKraus1 y N)ᴴ +
      gadKraus2 y N * ρ * (gadKraus2 y N)ᴴ +
      gadKraus3 y N * ρ * (gadKraus3 y N)ᴴ +
      gadKraus4 y N * ρ * (gadKraus4 y N)ᴴ
  map_add' ρ₁ ρ₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c ρ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]

theorem gadChannel_def (y N : ℝ) :
    ⇑(gadChannel y N) = fun ρ ↦
      gadKraus1 y N * ρ * (gadKraus1 y N)ᴴ +
        gadKraus2 y N * ρ * (gadKraus2 y N)ᴴ +
        gadKraus3 y N * ρ * (gadKraus3 y N)ᴴ +
        gadKraus4 y N * ρ * (gadKraus4 y N)ᴴ := by rfl

@[simp, grind =]
theorem gadChannel_apply (y N : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    gadChannel y N ρ =
      gadKraus1 y N * ρ * (gadKraus1 y N)ᴴ +
        gadKraus2 y N * ρ * (gadKraus2 y N)ᴴ +
        gadKraus3 y N * ρ * (gadKraus3 y N)ᴴ +
        gadKraus4 y N * ρ * (gadKraus4 y N)ᴴ := by rfl

private lemma gadChannel_eq_matrix {y N : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1)
    (hN₀ : 0 ≤ N) (hN₁ : N ≤ 1) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    gadChannel y N ρ =
      !![(1 - (N : ℂ) * y) * ρ 0 0 + (y : ℂ) * (1 - N) * ρ 1 1,
         (√(1 - y) : ℂ) * ρ 0 1;
         (√(1 - y) : ℂ) * ρ 1 0,
         (y : ℂ) * N * ρ 0 0 + (1 - (y : ℂ) + (N : ℂ) * y) * ρ 1 1] := by
  have hs1N : (√(1 - N) : ℂ) * (√(1 - N) : ℂ) = 1 - (N : ℂ) := by
    simpa [Complex.ofReal_sub] using ofReal_sqrt_mul_self (sub_nonneg.mpr hN₁)
  have hsN : (√N : ℂ) * (√N : ℂ) = (N : ℂ) := ofReal_sqrt_mul_self hN₀
  have hs1y : (√(1 - y) : ℂ) * (√(1 - y) : ℂ) = 1 - (y : ℂ) := by
    simpa [Complex.ofReal_sub] using ofReal_sqrt_mul_self (sub_nonneg.mpr hy₁)
  have hsy1N : (√(y * (1 - N)) : ℂ) * (√(y * (1 - N)) : ℂ) = (y : ℂ) * (1 - N) := by
    simpa [Complex.ofReal_mul, Complex.ofReal_sub] using
      ofReal_sqrt_mul_self (mul_nonneg hy₀ (sub_nonneg.mpr hN₁))
  have hsyN : (√(y * N) : ℂ) * (√(y * N) : ℂ) = (y : ℂ) * N := by
    simpa [Complex.ofReal_mul] using ofReal_sqrt_mul_self (mul_nonneg hy₀ hN₀)
  ext i j
  simp only [gadChannel_apply, gadKraus1_def, gadKraus2_def, gadKraus3_def, gadKraus4_def,
    Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination ρ 0 0 * hs1N + ρ 1 1 * hsy1N +
      ((√N : ℂ) * (√N : ℂ)) * ρ 0 0 * hs1y + (1 - (y : ℂ)) * ρ 0 0 * hsN
  · linear_combination (√(1 - y) : ℂ) * ρ 0 1 * (hs1N + hsN)
  · linear_combination (√(1 - y) : ℂ) * ρ 1 0 * (hs1N + hsN)
  · linear_combination ((√(1 - N) : ℂ) * (√(1 - N) : ℂ)) * ρ 1 1 * hs1y +
      (1 - (y : ℂ)) * ρ 1 1 * hs1N + ρ 1 1 * hsN + ρ 0 0 * hsyN

/-- For $y, N \in [0, 1]$, the generalized amplitude damping channel $\mathcal{A}_{y,N}$ is
completely positive and trace-preserving (`CPTP`). -/
theorem isCPTP_gadChannel {y N : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1)
    (hN₀ : 0 ≤ N) (hN₁ : N ≤ 1) : IsCPTP (gadChannel y N) := by
  let L : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![gadKraus1 y N, gadKraus2 y N, gadKraus3 y N, gadKraus4 y N]
  have hL : ∀ ρ, gadChannel y N ρ = ∑ s : Fin 4, L s * ρ * (L s)ᴴ := fun ρ ↦ by
    simp [L, Fin.sum_univ_four, gadChannel_apply, add_assoc]
  refine isCPTP_iff.mpr ⟨isCP_of_eq_sum_mul_conjTranspose L hL, ?_⟩
  rw [isTP_iff]
  intro ρ
  rw [gadChannel_eq_matrix hy₀ hy₁ hN₀ hN₁ ρ]
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- When $N = 0$, the generalized amplitude damping channel $\mathcal{A}_{y,0}$ reduces to the
conventional amplitude damping channel $\mathcal{A}_y$ (L1128). -/
@[simp]
theorem gadChannel_zero_eq_adChannel (y : ℝ) :
    gadChannel y 0 = adChannel y := by
  have h1 : gadKraus1 y 0 = adKraus0 y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gadKraus1_def, adKraus0_def]
  have h2 : gadKraus2 y 0 = adKraus1 y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gadKraus2_def, adKraus1_def]
  have h3 : gadKraus3 y 0 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gadKraus3_def]
  have h4 : gadKraus4 y 0 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gadKraus4_def]
  ext ρ i j
  rw [gadChannel_apply, adChannel_apply, h1, h2, h3, h4]
  simp

/-- Explicit inverse linear map $\mathcal{A}_{y,N}^{-1}$ of the generalized amplitude damping
channel for $y \in [0, 1)$ and $N \in [0, 1]$ (L1129–1139). -/
def gadInverseChannel (y N : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun ρ :=
    !![((1 - (y : ℂ) + (N : ℂ) * y) / (1 - y)) * ρ 0 0 +
          ((-(y : ℂ) + (N : ℂ) * y) / (1 - y)) * ρ 1 1,
       ρ 0 1 / (√(1 - y) : ℂ);
       ρ 1 0 / (√(1 - y) : ℂ),
       ((-(N : ℂ) * y) / (1 - y)) * ρ 0 0 + ((1 - (N : ℂ) * y) / (1 - y)) * ρ 1 1]
  map_add' ρ₁ ρ₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c ρ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

theorem gadInverseChannel_def (y N : ℝ) :
    ⇑(gadInverseChannel y N) = fun ρ ↦
      !![((1 - (y : ℂ) + (N : ℂ) * y) / (1 - y)) * ρ 0 0 +
            ((-(y : ℂ) + (N : ℂ) * y) / (1 - y)) * ρ 1 1,
         ρ 0 1 / (√(1 - y) : ℂ);
         ρ 1 0 / (√(1 - y) : ℂ),
         ((-(N : ℂ) * y) / (1 - y)) * ρ 0 0 + ((1 - (N : ℂ) * y) / (1 - y)) * ρ 1 1] := by rfl

@[simp, grind =]
theorem gadInverseChannel_apply (y N : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    gadInverseChannel y N ρ =
      !![((1 - (y : ℂ) + (N : ℂ) * y) / (1 - y)) * ρ 0 0 +
            ((-(y : ℂ) + (N : ℂ) * y) / (1 - y)) * ρ 1 1,
         ρ 0 1 / (√(1 - y) : ℂ);
         ρ 1 0 / (√(1 - y) : ℂ),
         ((-(N : ℂ) * y) / (1 - y)) * ρ 0 0 + ((1 - (N : ℂ) * y) / (1 - y)) * ρ 1 1] := by rfl

/-- For $y < 1$, when $N = 0$ the inverse generalized amplitude damping map reduces to
`adInverseChannel y`. -/
theorem gadInverseChannel_zero_eq_adInverseChannel {y : ℝ} (hy : y < 1) :
    gadInverseChannel y 0 = adInverseChannel y := by
  have h1c : (1 : ℂ) - (y : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hy).ne'
  ext ρ i j
  fin_cases i <;> fin_cases j <;> simp [gadInverseChannel_apply, adInverseChannel_apply]
  · field_simp [h1c]; ring
  · ring

/-- Left inverse identity $\mathcal{A}_{y,N}^{-1} \circ \mathcal{A}_{y,N} = \mathrm{id}$ for
$y \in [0, 1)$ and $N \in [0, 1]$. -/
theorem gadInverseChannel_comp_gadChannel {y N : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1)
    (hN₀ : 0 ≤ N) (hN₁ : N ≤ 1) :
    (gadInverseChannel y N).comp (gadChannel y N) = LinearMap.id := by
  have h1 : (1 : ℂ) - (y : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hy₁).ne'
  have hs : (√(1 - y) : ℂ) ≠ 0 := ofReal_sqrt_ne_zero (sub_pos.mpr hy₁)
  ext ρ i j
  rw [LinearMap.comp_apply, LinearMap.id_apply, gadChannel_eq_matrix hy₀ hy₁.le hN₀ hN₁ ρ,
    gadInverseChannel_apply]
  fin_cases i <;> fin_cases j <;> simp
  · field_simp [h1]; ring
  · field_simp [hs]
  · field_simp [hs]
  · field_simp [h1]; ring

/-- Right inverse identity $\mathcal{A}_{y,N} \circ \mathcal{A}_{y,N}^{-1} = \mathrm{id}$ for
$y \in [0, 1)$ and $N \in [0, 1]$. -/
theorem gadChannel_comp_gadInverseChannel {y N : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1)
    (hN₀ : 0 ≤ N) (hN₁ : N ≤ 1) :
    (gadChannel y N).comp (gadInverseChannel y N) = LinearMap.id := by
  ext ρ i j
  have hleft : ∀ X, gadInverseChannel y N (gadChannel y N X) = X := fun X ↦
    congrArg (fun L ↦ L X) (gadInverseChannel_comp_gadChannel hy₀ hy₁ hN₀ hN₁)
  exact congrArg (fun M ↦ M i j) (comp_right_eq_id_of_left_inv hleft ρ)

/-- Uniqueness of the inverse map: for $y \in [0, 1)$ and $N \in [0, 1]$, any left inverse of
`gadChannel y N` equals `gadInverseChannel y N`. -/
theorem eq_gadInverseChannel_of_comp_eq_id {y N : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1)
    (hN₀ : 0 ≤ N) (hN₁ : N ≤ 1) {M : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)}
    (hM : ∀ X, M (gadChannel y N X) = X) : M = gadInverseChannel y N := by
  ext X i j
  have hR := congrArg (fun L ↦ L X) (gadChannel_comp_gadInverseChannel hy₀ hy₁ hN₀ hN₁)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hR
  calc M X i j = M (gadChannel y N (gadInverseChannel y N X)) i j := by rw [hR]
    _ = gadInverseChannel y N X i j := by rw [hM]

/-- For $y \in [0, 1)$ and $N \in [0, 1]$, the generalized amplitude damping channel
$\mathcal{A}_{y,N}$ is invertible (L1129). -/
theorem isInvertibleMap_gadChannel {y N : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1)
    (hN₀ : 0 ≤ N) (hN₁ : N ≤ 1) : IsInvertibleMap (gadChannel y N) :=
  isInvertibleMap_iff.mpr ⟨gadInverseChannel y N, fun X ↦
    congrArg (fun L ↦ L X) (gadInverseChannel_comp_gadChannel hy₀ hy₁ hN₀ hN₁)⟩

/-- For $y \in [0, 1)$ and $N \in [0, 1]$, the inverse generalized amplitude damping map
$\mathcal{A}_{y,N}^{-1}$ is Hermitian-preserving and trace-preserving (`HPTP`). -/
theorem isHPTP_gadInverseChannel {y N : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1)
    (hN₀ : 0 ≤ N) (hN₁ : N ≤ 1) : IsHPTP (gadInverseChannel y N) :=
  isHPTP_inverse_of_isCPTP (isCPTP_gadChannel hy₀ hy₁.le hN₀ hN₁) fun X ↦
    congrArg (fun L ↦ L X) (gadInverseChannel_comp_gadChannel hy₀ hy₁ hN₀ hN₁)

/-- Choi operator $J_{\mathcal{A}_{y,N}^{-1}}$ of the inverse generalized amplitude damping map in
the computational basis (`(0,0), (0,1), (1,0), (1,1)` via `qubitProdEquiv`), matching
L1132–1138. -/
theorem choiOp_gadInverseChannel (y N : ℝ) :
    choiOp (gadInverseChannel y N) =
      (!![(1 - (y : ℂ) + (N : ℂ) * y) / (1 - y), 0, 0, 1 / (√(1 - y) : ℂ);
          0, -(N : ℂ) * y / (1 - y), 0, 0;
          0, 0, (-(y : ℂ) + (N : ℂ) * y) / (1 - y), 0;
          1 / (√(1 - y) : ℂ), 0, 0, (1 - (N : ℂ) * y) / (1 - y)]).submatrix
        qubitProdEquiv qubitProdEquiv := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [choiOp_apply, gadInverseChannel_apply]

end GeneralizedAmplitudeDampingChannel

/-! ### Lemma 12: Physical implementability of $\mathcal{A}_{y,N}^{-1}$ (`lemma:generalized AD`) -/

section GeneralizedAmplitudeDampingLemma

/-- Primal SDP operator $J_1$ for Case 1 ($N \le 1/2$) of Lemma 12 (L1158–1163). -/
def gadCase1J1 (y N : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (!![(1 - (N : ℂ) * y) / (1 - y), 0, 0, 1 / (√(1 - y) : ℂ);
      0, 0, 0, 0;
      0, 0, 0, 0;
      1 / (√(1 - y) : ℂ), 0, 0, (1 - (N : ℂ) * y) / (1 - y)]).submatrix
    qubitProdEquiv qubitProdEquiv

theorem gadCase1J1_def (y N : ℝ) :
    gadCase1J1 y N =
      (!![(1 - (N : ℂ) * y) / (1 - y), 0, 0, 1 / (√(1 - y) : ℂ);
          0, 0, 0, 0;
          0, 0, 0, 0;
          1 / (√(1 - y) : ℂ), 0, 0, (1 - (N : ℂ) * y) / (1 - y)]).submatrix
        qubitProdEquiv qubitProdEquiv := by rfl

/-- Primal SDP operator $J_2$ for Case 1 ($N \le 1/2$) of Lemma 12 (L1165–1170). -/
def gadCase1J2 (y N : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (!![((y : ℂ) - 2 * (N : ℂ) * y) / (1 - y), 0, 0, 0;
      0, (N : ℂ) * y / (1 - y), 0, 0;
      0, 0, ((y : ℂ) - (N : ℂ) * y) / (1 - y), 0;
      0, 0, 0, 0]).submatrix
    qubitProdEquiv qubitProdEquiv

theorem gadCase1J2_def (y N : ℝ) :
    gadCase1J2 y N =
      (!![((y : ℂ) - 2 * (N : ℂ) * y) / (1 - y), 0, 0, 0;
          0, (N : ℂ) * y / (1 - y), 0, 0;
          0, 0, ((y : ℂ) - (N : ℂ) * y) / (1 - y), 0;
          0, 0, 0, 0]).submatrix
        qubitProdEquiv qubitProdEquiv := by rfl

/-- Primal SDP feasibility in Case 1 ($N \le 1/2$) of Lemma 12 (L1154–1170). -/
theorem isPrimalSDPFeasible_gadCase1 {y N : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1)
    (hN₀ : 0 ≤ N) (hNhalf : N ≤ 1 / 2) :
    IsPrimalSDPFeasible (gadInverseChannel y N) ((1 - N * y) / (1 - y))
      ((y - N * y) / (1 - y)) (gadCase1J1 y N) (gadCase1J2 y N) := by
  have hpos : 0 < 1 - y := sub_pos.mpr hy₁
  rw [isPrimalSDPFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [choiOp_gadInverseChannel, gadCase1J1_def, gadCase1J2_def]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gadCase1J1_def, Matrix.partialTraceRight_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gadCase1J2_def, Matrix.partialTraceRight_apply, Fin.sum_univ_two]
    ring
  · have hb : 0 ≤ 1 / √(1 - y) := by positivity
    have hba : 1 / √(1 - y) ≤ (1 - N * y) / (1 - y) := by
      have hsq_le : √(1 - y) ≤ 1 - N * y := by
        have h1Ny : 0 ≤ 1 - N * y := by nlinarith
        have hsq : √(1 - y) * √(1 - y) ≤ (1 - N * y) * (1 - N * y) := by
          rw [Real.mul_self_sqrt hpos.le]
          nlinarith [sq_nonneg (N * y)]
        nlinarith [Real.sqrt_nonneg (1 - y)]
      calc 1 / √(1 - y) = √(1 - y) / (1 - y) := by
            have hs_ne : √(1 - y) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
            have hs2 : √(1 - y) * √(1 - y) = 1 - y := Real.mul_self_sqrt hpos.le
            rw [div_eq_div_iff hs_ne hpos.ne', one_mul, hs2]
        _ ≤ (1 - N * y) / (1 - y) := div_le_div_of_nonneg_right hsq_le hpos.le
    have heq : gadCase1J1 y N =
        (!![(((1 - N * y) / (1 - y) : ℝ) : ℂ), 0, 0, (((1 / √(1 - y) : ℝ) : ℂ));
            0, 0, 0, 0;
            0, 0, 0, 0;
            (((1 / √(1 - y) : ℝ) : ℂ)), 0, 0, (((1 - N * y) / (1 - y) : ℝ) : ℂ)]).submatrix
          qubitProdEquiv qubitProdEquiv := by
      rw [gadCase1J1_def]; push_cast; rfl
    rw [heq]
    exact (posSemidef_corner_four hb hba).submatrix qubitProdEquiv
  · have hd₀ : 0 ≤ (y - 2 * N * y) / (1 - y) := div_nonneg (by nlinarith) hpos.le
    have hd₁ : 0 ≤ (N * y) / (1 - y) := div_nonneg (mul_nonneg hN₀ hy₀) hpos.le
    have hd₂ : 0 ≤ (y - N * y) / (1 - y) := div_nonneg (by nlinarith) hpos.le
    have heq : gadCase1J2 y N =
        (!![(((y - 2 * N * y) / (1 - y) : ℝ) : ℂ), 0, 0, 0;
            0, (((N * y) / (1 - y) : ℝ) : ℂ), 0, 0;
            0, 0, (((y - N * y) / (1 - y) : ℝ) : ℂ), 0;
            0, 0, 0, ((0 : ℝ) : ℂ)]).submatrix
          qubitProdEquiv qubitProdEquiv := by
      rw [gadCase1J2_def]; push_cast; rfl
    rw [heq]
    exact (posSemidef_diag_four hd₀ hd₁ hd₂ le_rfl).submatrix qubitProdEquiv

/-- Primal SDP operator $J_1$ for Case 2 ($N > 1/2$) of Lemma 12 (L1197–1202). -/
def gadCase2J1 (y N : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (!![(1 - (y : ℂ) + (N : ℂ) * y) / (1 - y), 0, 0, 1 / (√(1 - y) : ℂ);
      0, 0, 0, 0;
      0, 0, 0, 0;
      1 / (√(1 - y) : ℂ), 0, 0, (1 - (y : ℂ) + (N : ℂ) * y) / (1 - y)]).submatrix
    qubitProdEquiv qubitProdEquiv

theorem gadCase2J1_def (y N : ℝ) :
    gadCase2J1 y N =
      (!![(1 - (y : ℂ) + (N : ℂ) * y) / (1 - y), 0, 0, 1 / (√(1 - y) : ℂ);
          0, 0, 0, 0;
          0, 0, 0, 0;
          1 / (√(1 - y) : ℂ), 0, 0, (1 - (y : ℂ) + (N : ℂ) * y) / (1 - y)]).submatrix
        qubitProdEquiv qubitProdEquiv := by rfl

/-- Primal SDP operator $J_2$ for Case 2 ($N > 1/2$) of Lemma 12 (L1204–1209). -/
def gadCase2J2 (y N : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (!![0, 0, 0, 0;
      0, (N : ℂ) * y / (1 - y), 0, 0;
      0, 0, ((y : ℂ) - (N : ℂ) * y) / (1 - y), 0;
      0, 0, 0, (2 * (N : ℂ) * y - y) / (1 - y)]).submatrix
    qubitProdEquiv qubitProdEquiv

theorem gadCase2J2_def (y N : ℝ) :
    gadCase2J2 y N =
      (!![0, 0, 0, 0;
          0, (N : ℂ) * y / (1 - y), 0, 0;
          0, 0, ((y : ℂ) - (N : ℂ) * y) / (1 - y), 0;
          0, 0, 0, (2 * (N : ℂ) * y - y) / (1 - y)]).submatrix
        qubitProdEquiv qubitProdEquiv := by rfl

/-- Primal SDP feasibility in Case 2 ($N \ge 1/2$) of Lemma 12 (L1193–1209). -/
theorem isPrimalSDPFeasible_gadCase2 {y N : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1)
    (hNhalf : 1 / 2 ≤ N) (hN₁ : N ≤ 1) :
    IsPrimalSDPFeasible (gadInverseChannel y N) ((1 - y + N * y) / (1 - y))
      ((N * y) / (1 - y)) (gadCase2J1 y N) (gadCase2J2 y N) := by
  have hpos : 0 < 1 - y := sub_pos.mpr hy₁
  rw [isPrimalSDPFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [choiOp_gadInverseChannel, gadCase2J1_def, gadCase2J2_def]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gadCase2J1_def, Matrix.partialTraceRight_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gadCase2J2_def, Matrix.partialTraceRight_apply, Fin.sum_univ_two]
    ring
  · have hb : 0 ≤ 1 / √(1 - y) := by positivity
    have hba : 1 / √(1 - y) ≤ (1 - y + N * y) / (1 - y) := by
      have hsq_le : √(1 - y) ≤ 1 - y + N * y := by
        have hpos_rhs : 0 ≤ 1 - y + N * y := by nlinarith
        have hsq : √(1 - y) * √(1 - y) ≤ (1 - y + N * y) * (1 - y + N * y) := by
          rw [Real.mul_self_sqrt hpos.le]
          nlinarith [sq_nonneg ((1 - N) * y)]
        nlinarith [Real.sqrt_nonneg (1 - y)]
      calc 1 / √(1 - y) = √(1 - y) / (1 - y) := by
            have hs_ne : √(1 - y) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
            have hs2 : √(1 - y) * √(1 - y) = 1 - y := Real.mul_self_sqrt hpos.le
            rw [div_eq_div_iff hs_ne hpos.ne', one_mul, hs2]
        _ ≤ (1 - y + N * y) / (1 - y) := div_le_div_of_nonneg_right hsq_le hpos.le
    have heq : gadCase2J1 y N =
        (!![(((1 - y + N * y) / (1 - y) : ℝ) : ℂ), 0, 0, (((1 / √(1 - y) : ℝ) : ℂ));
            0, 0, 0, 0;
            0, 0, 0, 0;
            (((1 / √(1 - y) : ℝ) : ℂ)), 0, 0, (((1 - y + N * y) / (1 - y) : ℝ) : ℂ)]).submatrix
          qubitProdEquiv qubitProdEquiv := by
      rw [gadCase2J1_def]; push_cast; rfl
    rw [heq]
    exact (posSemidef_corner_four hb hba).submatrix qubitProdEquiv
  · have hd₁ : 0 ≤ (N * y) / (1 - y) := div_nonneg (by nlinarith) hpos.le
    have hd₂ : 0 ≤ (y - N * y) / (1 - y) := div_nonneg (by nlinarith) hpos.le
    have hd₃ : 0 ≤ (2 * N * y - y) / (1 - y) := div_nonneg (by nlinarith) hpos.le
    have heq : gadCase2J2 y N =
        (!![((0 : ℝ) : ℂ), 0, 0, 0;
            0, (((N * y) / (1 - y) : ℝ) : ℂ), 0, 0;
            0, 0, (((y - N * y) / (1 - y) : ℝ) : ℂ), 0;
            0, 0, 0, (((2 * N * y - y) / (1 - y) : ℝ) : ℂ)]).submatrix
          qubitProdEquiv qubitProdEquiv := by
      rw [gadCase2J2_def]; push_cast; rfl
    rw [heq]
    exact (posSemidef_diag_four le_rfl hd₁ hd₂ hd₃).submatrix qubitProdEquiv

/-- Dual SDP matrix $M_{AB}$ in Case 2 ($N > 1/2$) of Lemma 12 (L1212–1218). -/
def gadCase2M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (!![(1 : ℂ), 0, 1, 0;
      0, -1, 0, 1;
      1, 0, 0, 0;
      0, 1, 0, 0]).submatrix
    qubitProdEquiv qubitProdEquiv

theorem gadCase2M_def :
    gadCase2M =
      (!![(1 : ℂ), 0, 1, 0;
          0, -1, 0, 1;
          1, 0, 0, 0;
          0, 1, 0, 0]).submatrix
        qubitProdEquiv qubitProdEquiv := by rfl

/-- Dual SDP matrix $K_A = \begin{bmatrix} 1 & 1 \\ 1 & 0 \end{bmatrix}$ in Case 2 ($N > 1/2$) of
Lemma 12 (L1220–1223). -/
def gadCase2K : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 1; 1, 0]

theorem gadCase2K_def :
    gadCase2K = !![(1 : ℂ), 1; 1, 0] := by rfl

/-- Repaired dual SDP matrix $N_A = \begin{bmatrix} 1 & -1 \\ -1 & 0 \end{bmatrix}$ in Case 2
($N > 1/2$) of Lemma 12 (correcting the off-diagonal sign typo in L1225–1228). -/
def gadCase2N : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), -1; -1, 0]

theorem gadCase2N_def :
    gadCase2N = !![(1 : ℂ), -1; -1, 0] := by rfl

/-- **Source proof-step counterexample** (Lemma 12, Case 2, L1225–1228 of `arXiv:2012.10959v1`):
with the printed matrix $N_A = \begin{bmatrix} 1 & 1 \\ 1 & 0 \end{bmatrix}$, the dual slack matrix
$M_{AB} + N_A \otimes I_B$ is not positive semidefinite (for $v = (0, 1, 0, -1)$,
$v^\dagger (M_{AB} + N_A \otimes I_B) v = -4 < 0$). -/
theorem not_posSemidef_gad_case2_source_dual_slack :
    ¬ (gadCase2M + !![(1 : ℂ), 1; 1, 0] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
  intro hpsd
  let v : Fin 2 × Fin 2 → ℂ :=
    ![0, 1, 0, -1] ∘ qubitProdEquiv
  have hnonneg := hpsd.dotProduct_mulVec_nonneg v
  have hval :
      star v ⬝ᵥ (gadCase2M + !![(1 : ℂ), 1; 1, 0] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v =
        (-4 : ℂ) := by
    simp only [v, gadCase2M_def, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
      Fin.sum_univ_two, Pi.star_apply, Function.comp_apply, Matrix.add_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      qubitProdEquiv_00, qubitProdEquiv_01, qubitProdEquiv_10, qubitProdEquiv_11]
    norm_num
  rw [hval] at hnonneg
  have hre : (0 : ℝ) ≤ (-4 : ℂ).re := (Complex.nonneg_iff.mp hnonneg).1
  norm_num at hre

/-- With the printed matrix $N_A = \begin{bmatrix} 1 & 1 \\ 1 & 0 \end{bmatrix}$ in L1225–1228,
`(gadCase2M, N_A, gadCase2K)` is not feasible for the dual SDP `eq:r-SDP-Dual`. -/
theorem not_isDualSDPFeasible_gad_case2_source_dual :
    ¬ IsDualSDPFeasible gadCase2M !![(1 : ℂ), 1; 1, 0] gadCase2K := by
  intro hD
  exact not_posSemidef_gad_case2_source_dual_slack (isDualSDPFeasible_iff.mp hD).2.2.2.2.2.1

/-- Dual SDP feasibility of the repaired triple `(gadCase2M, gadCase2N, gadCase2K)` in Case 2 of
Lemma 12, where $M_{AB} + N_A \otimes I_B = \mathrm{diag}(2, 0, 0, 0) \ge 0$ and
$-M_{AB} + K_A \otimes I_B = \mathrm{diag}(0, 2, 0, 0) \ge 0$. -/
theorem isDualSDPFeasible_gadCase2 :
    IsDualSDPFeasible gadCase2M gadCase2N gadCase2K := by
  rw [isDualSDPFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gadCase2M_def]
    refine Matrix.IsHermitian.submatrix ?_ qubitProdEquiv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gadCase2N_def, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gadCase2K_def, Matrix.conjTranspose_apply]
  · simp [gadCase2N_def, Matrix.trace, Fin.sum_univ_two]
  · simp [gadCase2K_def, Matrix.trace, Fin.sum_univ_two]
  · have heq : gadCase2M + gadCase2N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (!![((2 : ℝ) : ℂ), 0, 0, 0;
            0, ((0 : ℝ) : ℂ), 0, 0;
            0, 0, ((0 : ℝ) : ℂ), 0;
            0, 0, 0, ((0 : ℝ) : ℂ)]).submatrix qubitProdEquiv qubitProdEquiv := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        simp [gadCase2M_def, gadCase2N_def, Matrix.kroneckerMap_apply]
      norm_num
    rw [heq]
    exact (posSemidef_diag_four (by norm_num) le_rfl le_rfl le_rfl).submatrix qubitProdEquiv
  · have heq : -gadCase2M + gadCase2K ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (!![((0 : ℝ) : ℂ), 0, 0, 0;
            0, ((2 : ℝ) : ℂ), 0, 0;
            0, 0, ((0 : ℝ) : ℂ), 0;
            0, 0, 0, ((0 : ℝ) : ℂ)]).submatrix qubitProdEquiv qubitProdEquiv := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        simp [gadCase2M_def, gadCase2K_def, Matrix.kroneckerMap_apply]
      norm_num
    rw [heq]
    exact (posSemidef_diag_four le_rfl (by norm_num) le_rfl le_rfl).submatrix qubitProdEquiv

/-- **Lemma 12** (`lemma:generalized AD`, `eq:generalized AD`): for $y \in [0, 1)$ and
$N \in [0, 1]$,
$$\gamma(\mathcal{A}_{y,N}^{-1}) = \frac{1 + |y - 2Ny|}{1 - y}.$$ -/
theorem gamma_gadInverseChannel {y N : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1)
    (hN₀ : 0 ≤ N) (hN₁ : N ≤ 1) :
    gamma (gadInverseChannel y N) = (1 + |y - 2 * N * y|) / (1 - y) := by
  have h1c : (1 : ℂ) - (y : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hy₁).ne'
  have hHPTP : IsHPTP (gadInverseChannel y N) := isHPTP_gadInverseChannel hy₀ hy₁ hN₀ hN₁
  by_cases hcase : N ≤ 1 / 2
  · have habs : |y - 2 * N * y| = y - 2 * N * y := abs_of_nonneg (by nlinarith)
    rw [habs]
    apply le_antisymm
    · calc gamma (gadInverseChannel y N)
          ≤ (1 - N * y) / (1 - y) + (y - N * y) / (1 - y) :=
            gamma_le_of_isPrimalSDPFeasible (isPrimalSDPFeasible_gadCase1 hy₀ hy₁ hN₀ hcase)
        _ = (1 + (y - 2 * N * y)) / (1 - y) := by ring
    · have hle := dual_le_gamma hHPTP isDualSDPFeasible_adDual
      have htr : (adDualM * choiOp (gadInverseChannel y N)).trace =
          (((1 + (y - 2 * N * y)) / (1 - y) : ℝ) : ℂ) := by
        rw [adDualM_def, choiOp_gadInverseChannel]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, Matrix.submatrix_apply,
          qubitProdEquiv_00, qubitProdEquiv_01, qubitProdEquiv_10, qubitProdEquiv_11]
        simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
        push_cast
        field_simp [h1c]
        ring
      have hre : (adDualM * choiOp (gadInverseChannel y N)).trace.re =
          (1 + (y - 2 * N * y)) / (1 - y) := by
        rw [htr, Complex.ofReal_re]
      linarith
  · have hNhalf : 1 / 2 ≤ N := le_of_not_ge hcase
    have habs : |y - 2 * N * y| = 2 * N * y - y := by
      rw [← abs_neg, neg_sub, abs_of_nonneg (by nlinarith)]
    rw [habs]
    apply le_antisymm
    · calc gamma (gadInverseChannel y N)
          ≤ (1 - y + N * y) / (1 - y) + (N * y) / (1 - y) :=
            gamma_le_of_isPrimalSDPFeasible (isPrimalSDPFeasible_gadCase2 hy₀ hy₁ hNhalf hN₁)
        _ = (1 + (2 * N * y - y)) / (1 - y) := by ring
    · have hle := dual_le_gamma hHPTP isDualSDPFeasible_gadCase2
      have htr : (gadCase2M * choiOp (gadInverseChannel y N)).trace =
          (((1 + (2 * N * y - y)) / (1 - y) : ℝ) : ℂ) := by
        rw [gadCase2M_def, choiOp_gadInverseChannel]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, Matrix.submatrix_apply,
          qubitProdEquiv_00, qubitProdEquiv_01, qubitProdEquiv_10, qubitProdEquiv_11]
        simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
        push_cast
        field_simp [h1c]
        ring
      have hre : (gadCase2M * choiOp (gadInverseChannel y N)).trace.re =
          (1 + (2 * N * y - y)) / (1 - y) := by
        rw [htr, Complex.ofReal_re]
      linarith

/-- Logarithmic form of **Lemma 12** (`lemma:generalized AD`): for $y \in [0, 1)$ and
$N \in [0, 1]$,
$$\nu(\mathcal{A}_{y,N}^{-1}) = \log_2 \frac{1 + |y - 2Ny|}{1 - y}.$$ -/
theorem nu_gadInverseChannel {y N : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1)
    (hN₀ : 0 ≤ N) (hN₁ : N ≤ 1) :
    nu (gadInverseChannel y N) = Real.logb 2 ((1 + |y - 2 * N * y|) / (1 - y)) := by
  rw [nu_def, gamma_gadInverseChannel hy₀ hy₁ hN₀ hN₁]

end GeneralizedAmplitudeDampingLemma

end Papers.arxiv_2012_10959
