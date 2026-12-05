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

public import Papers.arxiv_2012_10959.StrongDuality

/-!
# Robustness of Physical Implementability and Semidefinite Programs

Appendix A of Jiaqing Jiang, Kun Wang, and Xin Wang,
*"Physical Implementability of Linear Maps and Its Application in Error Mitigation"*
(`arXiv:2012.10959v1`), proved under standard Lean axioms.

## Main declarations

- `robustnessSet`, `robustness`, `exists_completelyDepolarizing_mem_robustnessSet`,
  `robustnessSet_nonempty_of_isHPTP`, `robustnessSet_bddBelow`, `robustness_nonneg`,
  `robustness_le_of_mem`: definition and well-definedness of the robustness of physical
  implementability $R(\Phi)$.
- `IsRobustnessPrimalSDPFeasible`, `robustnessPrimalSDPSet`,
  `robustnessPrimalSDPSet_eq_robustnessSet`, `robustness_eq_sInf_robustnessPrimalSDPSet`:
  primal Choi-operator SDP characterization.
- `IsRobustnessSimplifiedPrimalFeasible`, `robustnessSimplifiedPrimalSet`,
  `robustnessSimplifiedPrimalSet_eq_robustnessSet`,
  `robustness_eq_sInf_robustnessSimplifiedPrimalSet`,
  `exists_strict_robustnessSimplifiedPrimal`: simplified primal SDP characterization and Slater
  point.
- `IsRobustnessDualFeasible`, `robustnessDualSet`, `exists_strict_robustnessDual`,
  `robustnessDual_le_simplifiedPrimal`, `robustnessDual_le_robustness`,
  `exists_optimal_robustnessDual`, `robustness_eq_sSup_robustnessDualSet`: simplified dual SDP,
  Slater point, weak duality, dual attainment, and strong SDP duality.
- `gamma_eq_two_mul_robustness_add_one`, `two_rpow_nu_eq_two_mul_robustness_add_one`,
  `nu_eq_logb_two_mul_robustness_add_one`, `robustness_eq_gamma_sub_one_div_two`,
  `robustness_mem_robustnessSet`, `exists_optimal_robustness`, `robustness_eq_zero_of_isCPTP`,
  `robustness_eq_zero_iff_isCPTP`: exact quantitative relation $2^{\nu(\Phi)} = 2 R(\Phi) + 1$,
  primal attainment, and faithfulness of $R(\Phi)$.

## Source correspondence

- ,  (Appendix A.1): `robustnessSet`, `robustness`,
  `exists_completelyDepolarizing_mem_robustnessSet`, `robustnessSet_nonempty_of_isHPTP`.
-  (Appendix A.1): `IsRobustnessPrimalSDPFeasible`, `robustnessPrimalSDPSet`,
  `robustnessPrimalSDPSet_eq_robustnessSet`, `robustness_eq_sInf_robustnessPrimalSDPSet`.
-  (Appendix A.1): `IsRobustnessSimplifiedPrimalFeasible`,
  `robustnessSimplifiedPrimalSet`, `robustnessSimplifiedPrimalSet_eq_robustnessSet`,
  `robustness_eq_sInf_robustnessSimplifiedPrimalSet`.
-  (Appendix A.1): `IsRobustnessDualFeasible`,
  `robustnessDualSet`, `robustnessDual_le_robustness`, `exists_optimal_robustnessDual`,
  `robustness_eq_sSup_robustnessDualSet`.
- Appendix A.2 Theorem ($2^{\nu(\mathcal{N})} = 2 R(\mathcal{N}) + 1$):
  `gamma_eq_two_mul_robustness_add_one`, `two_rpow_nu_eq_two_mul_robustness_add_one`,
  `exists_optimal_robustness`, `robustness_eq_zero_iff_isCPTP`.

## Formalization Notes

None for the declarations in this module.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2012_10959

private lemma complex_ofReal_smul_matrix {m n : Type*} (r : ℝ) (X : Matrix m n ℂ) :
    (r : ℂ) • X = r • X := by
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

/-! ### Definition of robustness of physical implementability -/

section RobustnessDef

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Set of nonnegative noise weights $s \ge 0$ for which mixing $\Phi$ with some CPTP channel $T$
yields a CPTP map $(1 + s)^{-1}(\Phi + s T)$. -/
def robustnessSet (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
    IsCPTP T ∧ IsCPTP ((((1 + s)⁻¹ : ℝ) : ℂ) • (Φ + (s : ℂ) • T))}

theorem robustnessSet_def (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    robustnessSet Φ =
      {s : ℝ | 0 ≤ s ∧ ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
        IsCPTP T ∧ IsCPTP ((((1 + s)⁻¹ : ℝ) : ℂ) • (Φ + (s : ℂ) • T))} := by rfl

theorem mem_robustnessSet_iff {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {s : ℝ} :
    s ∈ robustnessSet Φ ↔
      0 ≤ s ∧ ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
        IsCPTP T ∧ IsCPTP ((((1 + s)⁻¹ : ℝ) : ℂ) • (Φ + (s : ℂ) • T)) := by rfl

/-- Characterization of `s ∈ robustnessSet Φ` via a pair of CPTP maps `(T, K)` satisfying
`Φ + s • T = (1 + s) • K`. -/
theorem mem_robustnessSet_iff_exists_cptp_pair {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {s : ℝ} :
    s ∈ robustnessSet Φ ↔
      0 ≤ s ∧ ∃ T K : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
        IsCPTP T ∧ IsCPTP K ∧ Φ + (s : ℂ) • T = ((1 + s : ℝ) : ℂ) • K := by
  rw [mem_robustnessSet_iff]
  constructor
  · rintro ⟨hs, T, hT, hK⟩
    have h1s : (1 + s : ℝ) ≠ 0 := by linarith
    refine ⟨hs, T, (((1 + s)⁻¹ : ℝ) : ℂ) • (Φ + (s : ℂ) • T), hT, hK, ?_⟩
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h1s, Complex.ofReal_one, one_smul]
  · rintro ⟨hs, T, K, hT, hK, heq⟩
    have h1s : (1 + s : ℝ) ≠ 0 := by linarith
    refine ⟨hs, T, hT, ?_⟩
    rw [heq, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h1s, Complex.ofReal_one, one_smul]
    exact hK

/-- Absolute robustness of physical implementability $R(\Phi) = \inf \mathrm{robustnessSet}(\Phi)$
of a linear map $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$. -/
def robustness (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : ℝ :=
  sInf (robustnessSet Φ)

theorem robustness_def (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    robustness Φ = sInf (robustnessSet Φ) := by rfl

/-- `robustnessSet Φ` is bounded below by `0`. -/
theorem robustnessSet_bddBelow (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    BddBelow (robustnessSet Φ) :=
  ⟨0, fun _ hs ↦ hs.1⟩

/-- The robustness $R(\Phi)$ is nonnegative for every linear map $\Phi$. -/
theorem robustness_nonneg (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : 0 ≤ robustness Φ :=
  Real.sInf_nonneg fun _ hs ↦ hs.1

/-- Any feasible weight $s \in \mathrm{robustnessSet}(\Phi)$ upper-bounds $R(\Phi)$. -/
theorem robustness_le_of_mem {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {s : ℝ}
    (hs : s ∈ robustnessSet Φ) : robustness Φ ≤ s :=
  csInf_le (robustnessSet_bddBelow Φ) hs

/-- Mixing any HPTP map $\Phi$ on a nonempty input system with a sufficiently large weight of the
completely depolarizing channel yields a CPTP map. -/
theorem exists_completelyDepolarizing_mem_robustnessSet [Nonempty A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    ∃ s : ℝ, 0 ≤ s ∧
      IsCPTP ((((1 + s)⁻¹ : ℝ) : ℂ) •
        (Φ + (s : ℂ) • completelyDepolarizingChannel (A := A) (B := B))) := by
  classical
  have : Nonempty B := nonempty_codomain_of_isTP hΦ.isTP
  have hchoi := (isHPTP_iff_choiOp Φ).mp hΦ
  let c : ℝ := (-choiOp Φ).traceNorm + 1
  let dB : ℝ := Fintype.card B
  have hdB_pos : 0 < dB := Nat.cast_pos.mpr Fintype.card_pos
  have hdB_ne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc_pos : 0 < c := add_pos_of_nonneg_of_pos (Matrix.traceNorm_nonneg _) zero_lt_one
  let s : ℝ := c * dB
  have hs_nonneg : 0 ≤ s := (mul_pos hc_pos hdB_pos).le
  have h1s_pos : 0 < 1 + s := by linarith
  refine ⟨s, hs_nonneg, ?_⟩
  rw [isCPTP_iff_choiOp]
  have hsum_choi :
      choiOp (Φ + (s : ℂ) • completelyDepolarizingChannel (A := A) (B := B)) =
        ((c : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)) - (-choiOp Φ) := by
    rw [choiOp_add, choiOp_smul, choiOp_completelyDepolarizingChannel, smul_smul]
    have hsd : (s : ℂ) * (Fintype.card B : ℂ)⁻¹ = (c : ℂ) := by
      dsimp [s, dB]
      push_cast
      exact mul_inv_cancel_right₀ hdB_ne (c : ℂ)
    rw [hsd, sub_neg_eq_add, add_comm]
  refine ⟨?_, ?_⟩
  · rw [choiOp_smul, hsum_choi, complex_ofReal_smul_matrix]
    have hpd : (((c : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)) - (-choiOp Φ)).PosDef :=
      posDef_smul_one_sub_of_traceNorm_lt hchoi.1.neg (by dsimp [c]; linarith)
    exact hpd.posSemidef.smul (inv_nonneg.mpr h1s_pos.le)
  · have hdep := (isCPTP_iff_choiOp (completelyDepolarizingChannel (A := A) (B := B))).mp
      isCPTP_completelyDepolarizingChannel
    rw [choiOp_smul, choiOp_add, choiOp_smul, Matrix.partialTraceRight_smul,
      Matrix.partialTraceRight_add, Matrix.partialTraceRight_smul, hchoi.2, hdep.2]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    have h1s_c : (((1 + s)⁻¹ : ℝ) : ℂ) * (1 + (s : ℂ)) = 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
        inv_mul_cancel₀ h1s_pos.ne', Complex.ofReal_one]
    calc (((1 + s)⁻¹ : ℝ) : ℂ) * ((1 : Matrix A A ℂ) i j + (s : ℂ) * (1 : Matrix A A ℂ) i j)
        = ((((1 + s)⁻¹ : ℝ) : ℂ) * (1 + (s : ℂ))) * (1 : Matrix A A ℂ) i j := by ring
      _ = (1 : Matrix A A ℂ) i j := by rw [h1s_c, one_mul]

/-- For every HPTP map $\Phi$ on a nonempty input system, `robustnessSet Φ` is nonempty. -/
theorem robustnessSet_nonempty_of_isHPTP [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    (robustnessSet Φ).Nonempty := by
  classical
  have : Nonempty B := nonempty_codomain_of_isTP hΦ.isTP
  obtain ⟨s, hs, hK⟩ := exists_completelyDepolarizing_mem_robustnessSet hΦ
  exact ⟨s, mem_robustnessSet_iff.mpr
    ⟨hs, completelyDepolarizingChannel, isCPTP_completelyDepolarizingChannel, hK⟩⟩

end RobustnessDef

/-! ### Primal SDP characterization -/

section PrimalSDP

variable {A B : Type*} [Fintype B]

/-- Feasibility predicate for the Choi-operator primal SDP of $R(\Phi)$:
$s \ge 0$, $J_\Phi + s J_T = (1 + s) J_K$, $J_T \ge 0$, $\mathrm{Tr}_B J_T = I_A$,
$J_K \ge 0$, and $\mathrm{Tr}_B J_K = I_A$. -/
def IsRobustnessPrimalSDPFeasible [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (s : ℝ) (J_T J_K : Matrix (A × B) (A × B) ℂ) : Prop :=
  0 ≤ s ∧
  choiOp Φ + (s : ℂ) • J_T = ((1 + s : ℝ) : ℂ) • J_K ∧
  J_T.PosSemidef ∧ Matrix.partialTraceRight J_T = 1 ∧
  J_K.PosSemidef ∧ Matrix.partialTraceRight J_K = 1

theorem isRobustnessPrimalSDPFeasible_def [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (s : ℝ) (J_T J_K : Matrix (A × B) (A × B) ℂ) :
    IsRobustnessPrimalSDPFeasible Φ s J_T J_K =
      (0 ≤ s ∧
       choiOp Φ + (s : ℂ) • J_T = ((1 + s : ℝ) : ℂ) • J_K ∧
       J_T.PosSemidef ∧ Matrix.partialTraceRight J_T = 1 ∧
       J_K.PosSemidef ∧ Matrix.partialTraceRight J_K = 1) := by rfl

theorem isRobustnessPrimalSDPFeasible_iff [DecidableEq A] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {s : ℝ} {J_T J_K : Matrix (A × B) (A × B) ℂ} :
    IsRobustnessPrimalSDPFeasible Φ s J_T J_K ↔
      0 ≤ s ∧
      choiOp Φ + (s : ℂ) • J_T = ((1 + s : ℝ) : ℂ) • J_K ∧
      J_T.PosSemidef ∧ Matrix.partialTraceRight J_T = 1 ∧
      J_K.PosSemidef ∧ Matrix.partialTraceRight J_K = 1 := by rfl

/-- Set of objective values $s$ feasible for the Choi-operator primal SDP of $R(\Phi)$. -/
def robustnessPrimalSDPSet [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Set ℝ :=
  {s : ℝ | ∃ J_T J_K : Matrix (A × B) (A × B) ℂ, IsRobustnessPrimalSDPFeasible Φ s J_T J_K}

theorem robustnessPrimalSDPSet_def [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    robustnessPrimalSDPSet Φ =
      {s : ℝ | ∃ J_T J_K : Matrix (A × B) (A × B) ℂ,
        IsRobustnessPrimalSDPFeasible Φ s J_T J_K} := by rfl

theorem mem_robustnessPrimalSDPSet_iff [DecidableEq A] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {s : ℝ} :
    s ∈ robustnessPrimalSDPSet Φ ↔
      ∃ J_T J_K : Matrix (A × B) (A × B) ℂ, IsRobustnessPrimalSDPFeasible Φ s J_T J_K := by rfl

end PrimalSDP

section PrimalSDPEquiv

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Exact equality between the Choi-operator primal SDP feasible set and `robustnessSet Φ`. -/
theorem robustnessPrimalSDPSet_eq_robustnessSet [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    robustnessPrimalSDPSet Φ = robustnessSet Φ := by
  classical
  ext s
  rw [mem_robustnessPrimalSDPSet_iff, mem_robustnessSet_iff_exists_cptp_pair]
  constructor
  · rintro ⟨J_T, J_K, hfeas⟩
    obtain ⟨hs, heq, hJT_psd, hJT_pt, hJK_psd, hJK_pt⟩ :=
      isRobustnessPrimalSDPFeasible_iff.mp hfeas
    refine ⟨hs, ofChoiOp J_T, ofChoiOp J_K,
      (isCPTP_ofChoiOp_iff J_T).mpr ⟨hJT_psd, hJT_pt⟩,
      (isCPTP_ofChoiOp_iff J_K).mpr ⟨hJK_psd, hJK_pt⟩, ?_⟩
    apply choiOp_injective
    simpa [choiOp_add, choiOp_smul, choiOp_ofChoiOp] using heq
  · rintro ⟨hs, T, K, hT, hK, heq⟩
    obtain ⟨hT_psd, hT_pt⟩ := (isCPTP_iff_choiOp T).mp hT
    obtain ⟨hK_psd, hK_pt⟩ := (isCPTP_iff_choiOp K).mp hK
    refine ⟨choiOp T, choiOp K, isRobustnessPrimalSDPFeasible_iff.mpr
      ⟨hs, ?_, hT_psd, hT_pt, hK_psd, hK_pt⟩⟩
    simpa [choiOp_add, choiOp_smul] using congrArg choiOp heq

/-- Primal Choi-operator SDP characterization of $R(\Phi)$. -/
theorem robustness_eq_sInf_robustnessPrimalSDPSet [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    robustness Φ = sInf (robustnessPrimalSDPSet Φ) := by
  rw [robustness_def, robustnessPrimalSDPSet_eq_robustnessSet]

end PrimalSDPEquiv

/-! ### Simplified primal SDP characterization -/

section SimplifiedPrimalSDP

variable {A B : Type*} [Fintype B]

/-- Feasibility predicate for the simplified primal SDP of $R(\Phi)$:
$s \ge 0$, $\widetilde{J} - J_\Phi \ge 0$, $\mathrm{Tr}_B \widetilde{J} = (s + 1) I_A$, and
$\widetilde{J} \ge 0$. -/
def IsRobustnessSimplifiedPrimalFeasible [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (s : ℝ) (Jtilde : Matrix (A × B) (A × B) ℂ) : Prop :=
  0 ≤ s ∧
  (Jtilde - choiOp Φ).PosSemidef ∧
  Matrix.partialTraceRight Jtilde = ((s + 1 : ℝ) : ℂ) • (1 : Matrix A A ℂ) ∧
  Jtilde.PosSemidef

theorem isRobustnessSimplifiedPrimalFeasible_def [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (s : ℝ) (Jtilde : Matrix (A × B) (A × B) ℂ) :
    IsRobustnessSimplifiedPrimalFeasible Φ s Jtilde =
      (0 ≤ s ∧
       (Jtilde - choiOp Φ).PosSemidef ∧
       Matrix.partialTraceRight Jtilde = ((s + 1 : ℝ) : ℂ) • (1 : Matrix A A ℂ) ∧
       Jtilde.PosSemidef) := by rfl

theorem isRobustnessSimplifiedPrimalFeasible_iff [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {s : ℝ} {Jtilde : Matrix (A × B) (A × B) ℂ} :
    IsRobustnessSimplifiedPrimalFeasible Φ s Jtilde ↔
      0 ≤ s ∧
      (Jtilde - choiOp Φ).PosSemidef ∧
      Matrix.partialTraceRight Jtilde = ((s + 1 : ℝ) : ℂ) • (1 : Matrix A A ℂ) ∧
      Jtilde.PosSemidef := by rfl

/-- Set of objective values $s$ feasible for the simplified primal SDP of $R(\Phi)$. -/
def robustnessSimplifiedPrimalSet [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    Set ℝ :=
  {s : ℝ | ∃ Jtilde : Matrix (A × B) (A × B) ℂ,
    IsRobustnessSimplifiedPrimalFeasible Φ s Jtilde}

theorem robustnessSimplifiedPrimalSet_def [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    robustnessSimplifiedPrimalSet Φ =
      {s : ℝ | ∃ Jtilde : Matrix (A × B) (A × B) ℂ,
        IsRobustnessSimplifiedPrimalFeasible Φ s Jtilde} := by rfl

theorem mem_robustnessSimplifiedPrimalSet_iff [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {s : ℝ} :
    s ∈ robustnessSimplifiedPrimalSet Φ ↔
      ∃ Jtilde : Matrix (A × B) (A × B) ℂ,
        IsRobustnessSimplifiedPrimalFeasible Φ s Jtilde := by rfl

private lemma partialTraceRight_sub (X Y : Matrix (A × B) (A × B) ℂ) :
    Matrix.partialTraceRight (X - Y) =
      Matrix.partialTraceRight X - Matrix.partialTraceRight Y := by
  ext i j
  simp [Matrix.partialTraceRight_apply, Finset.sum_sub_distrib]

end SimplifiedPrimalSDP

section SimplifiedPrimalSDPEquiv

variable {A B : Type*} [Fintype A] [Fintype B]

/-- For every HPTP map $\Phi$, the simplified primal SDP feasible set coincides with
`robustnessSet Φ`. -/
theorem robustnessSimplifiedPrimalSet_eq_robustnessSet [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    robustnessSimplifiedPrimalSet Φ = robustnessSet Φ := by
  rw [← robustnessPrimalSDPSet_eq_robustnessSet]
  have hΦ_pt : Matrix.partialTraceRight (choiOp Φ) = 1 :=
    (isTP_iff_choiOp_partialTraceRight Φ).mp hΦ.isTP
  ext s
  rw [mem_robustnessSimplifiedPrimalSet_iff, mem_robustnessPrimalSDPSet_iff]
  constructor
  · rintro ⟨Jtilde, hfeas⟩
    obtain ⟨hs, hdiff_psd, hpt, hJ_psd⟩ := isRobustnessSimplifiedPrimalFeasible_iff.mp hfeas
    have hdiff_pt : Matrix.partialTraceRight (Jtilde - choiOp Φ) =
        (s : ℂ) • (1 : Matrix A A ℂ) := by
      rw [partialTraceRight_sub, hpt, hΦ_pt]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_one]
      ring
    by_cases hs0 : s = 0
    · subst hs0
      have htr0 : (Jtilde - choiOp Φ).trace.re = 0 := by
        rw [← Matrix.trace_partialTraceRight, hdiff_pt]
        simp
      have hJeq : Jtilde = choiOp Φ :=
        sub_eq_zero.mp ((Matrix.PosSemidef.re_trace_eq_zero_iff hdiff_psd).mp htr0)
      have hchoi_psd : (choiOp Φ).PosSemidef := hJeq ▸ hJ_psd
      refine ⟨choiOp Φ, choiOp Φ, isRobustnessPrimalSDPFeasible_iff.mpr
        ⟨le_rfl, ?_, hchoi_psd, hΦ_pt, hchoi_psd, hΦ_pt⟩⟩
      simp
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have h1s_pos : 0 < 1 + s := by linarith
      let J_T : Matrix (A × B) (A × B) ℂ := ((s⁻¹ : ℝ) : ℂ) • (Jtilde - choiOp Φ)
      let J_K : Matrix (A × B) (A × B) ℂ := (((1 + s)⁻¹ : ℝ) : ℂ) • Jtilde
      have hJT_psd : J_T.PosSemidef := by
        rw [show J_T = s⁻¹ • (Jtilde - choiOp Φ) from complex_ofReal_smul_matrix _ _]
        exact hdiff_psd.smul (inv_nonneg.mpr hs_pos.le)
      have hJK_psd : J_K.PosSemidef := by
        rw [show J_K = (1 + s)⁻¹ • Jtilde from complex_ofReal_smul_matrix _ _]
        exact hJ_psd.smul (inv_nonneg.mpr h1s_pos.le)
      have hJT_pt : Matrix.partialTraceRight J_T = 1 := by
        rw [Matrix.partialTraceRight_smul, hdiff_pt, smul_smul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hs0, Complex.ofReal_one, one_smul]
      have hJK_pt : Matrix.partialTraceRight J_K = 1 := by
        have hs1 : s + 1 = 1 + s := add_comm s 1
        rw [Matrix.partialTraceRight_smul, hpt, hs1, smul_smul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ h1s_pos.ne', Complex.ofReal_one, one_smul]
      refine ⟨J_T, J_K, isRobustnessPrimalSDPFeasible_iff.mpr
        ⟨hs, ?_, hJT_psd, hJT_pt, hJK_psd, hJK_pt⟩⟩
      have h1 : (s : ℂ) • J_T = Jtilde - choiOp Φ := by
        change (s : ℂ) • (((s⁻¹ : ℝ) : ℂ) • (Jtilde - choiOp Φ)) = Jtilde - choiOp Φ
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0, Complex.ofReal_one, one_smul]
      have h2 : ((1 + s : ℝ) : ℂ) • J_K = Jtilde := by
        change ((1 + s : ℝ) : ℂ) • ((((1 + s)⁻¹ : ℝ) : ℂ) • Jtilde) = Jtilde
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h1s_pos.ne', Complex.ofReal_one,
          one_smul]
      rw [h1, h2, add_sub_cancel]
  · rintro ⟨J_T, J_K, hfeas⟩
    obtain ⟨hs, heq, hJT_psd, _, hJK_psd, hJK_pt⟩ :=
      isRobustnessPrimalSDPFeasible_iff.mp hfeas
    let Jtilde : Matrix (A × B) (A × B) ℂ := ((1 + s : ℝ) : ℂ) • J_K
    refine ⟨Jtilde, isRobustnessSimplifiedPrimalFeasible_iff.mpr ⟨hs, ?_, ?_, ?_⟩⟩
    · have hsub : Jtilde - choiOp Φ = (s : ℂ) • J_T := by
        change ((1 + s : ℝ) : ℂ) • J_K - choiOp Φ = (s : ℂ) • J_T
        rw [← heq, add_sub_cancel_left]
      rw [hsub, complex_ofReal_smul_matrix]
      exact hJT_psd.smul hs
    · change Matrix.partialTraceRight (((1 + s : ℝ) : ℂ) • J_K) =
        ((s + 1 : ℝ) : ℂ) • (1 : Matrix A A ℂ)
      rw [Matrix.partialTraceRight_smul, hJK_pt, add_comm]
    · rw [show Jtilde = (1 + s) • J_K from complex_ofReal_smul_matrix _ _]
      exact hJK_psd.smul (by linarith)

/-- Simplified primal SDP characterization of $R(\Phi)$ for HPTP maps. -/
theorem robustness_eq_sInf_robustnessSimplifiedPrimalSet [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    robustness Φ = sInf (robustnessSimplifiedPrimalSet Φ) := by
  rw [robustness_def, robustnessSimplifiedPrimalSet_eq_robustnessSet hΦ]

/-- Strict primal Slater point for the simplified primal SDP of $R(\Phi)$: for every HPTP map
$\Phi$ on a nonempty input system, there exist $s > 0$ and $\widetilde{J}$ with
$\widetilde{J} - J_\Phi > 0$, $\widetilde{J} > 0$, and
$\mathrm{Tr}_B \widetilde{J} = (s + 1) I_A$. -/
theorem exists_strict_robustnessSimplifiedPrimal [Nonempty A] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    ∃ (s : ℝ) (Jtilde : Matrix (A × B) (A × B) ℂ),
      0 < s ∧
      (Jtilde - choiOp Φ).PosDef ∧
      Matrix.partialTraceRight Jtilde = ((s + 1 : ℝ) : ℂ) • (1 : Matrix A A ℂ) ∧
      Jtilde.PosDef := by
  obtain ⟨p₁, p₂, J₁, J₂, _, hp₂, hJ₁, hJ₂, hdiff, hpt₁, hpt₂⟩ :=
    exists_strict_primal_sdp_of_isHPTP hΦ
  have hΦ_pt : Matrix.partialTraceRight (choiOp Φ) = 1 :=
    (isTP_iff_choiOp_partialTraceRight Φ).mp hΦ.isTP
  have hp_diff : p₁ = p₂ + 1 := by
    let a₀ : A := Classical.arbitrary A
    have hpt_eq := congrArg (fun M ↦ Matrix.partialTraceRight M a₀ a₀) hdiff
    rw [hΦ_pt, partialTraceRight_sub, hpt₁, hpt₂] at hpt_eq
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at hpt_eq
    have hre := congrArg Complex.re hpt_eq
    simp only [Complex.one_re, Complex.sub_re, Complex.ofReal_re] at hre
    linarith
  refine ⟨p₂, J₁, hp₂, ?_, ?_, hJ₁⟩
  · have hsub : J₁ - choiOp Φ = J₂ := by rw [hdiff, sub_sub_cancel]
    rw [hsub]; exact hJ₂
  · rw [hpt₁, hp_diff]

end SimplifiedPrimalSDPEquiv

/-! ### Simplified dual SDP and strong duality -/

section SimplifiedDualSDP

variable {A B : Type*} [Fintype A]

/-- Feasibility predicate for the simplified dual SDP of $R(\Phi)$: Hermitian operators $M_{AB}$
and $N_A$ with $\mathrm{Tr}\, N_A = 1$, $N_A \otimes I_B - M_{AB} \ge 0$, and $M_{AB} \ge 0$. -/
def IsRobustnessDualFeasible [DecidableEq B] (M : Matrix (A × B) (A × B) ℂ)
    (N : Matrix A A ℂ) : Prop :=
  M.IsHermitian ∧ N.IsHermitian ∧
  N.trace = 1 ∧
  (N ⊗ₖ (1 : Matrix B B ℂ) - M).PosSemidef ∧
  M.PosSemidef

theorem isRobustnessDualFeasible_def [DecidableEq B] (M : Matrix (A × B) (A × B) ℂ)
    (N : Matrix A A ℂ) :
    IsRobustnessDualFeasible M N =
      (M.IsHermitian ∧ N.IsHermitian ∧
       N.trace = 1 ∧
       (N ⊗ₖ (1 : Matrix B B ℂ) - M).PosSemidef ∧
       M.PosSemidef) := by rfl

theorem isRobustnessDualFeasible_iff [DecidableEq B] {M : Matrix (A × B) (A × B) ℂ}
    {N : Matrix A A ℂ} :
    IsRobustnessDualFeasible M N ↔
      M.IsHermitian ∧ N.IsHermitian ∧
      N.trace = 1 ∧
      (N ⊗ₖ (1 : Matrix B B ℂ) - M).PosSemidef ∧
      M.PosSemidef := by rfl

/-- Strict dual Slater point for the simplified dual SDP of $R(\Phi)$: on a nonempty input
system $A$, there exist Hermitian $M_{AB}, N_A$ with $\mathrm{Tr}\, N_A = 1$,
$N_A \otimes I_B - M_{AB} > 0$, and $M_{AB} > 0$. -/
theorem exists_strict_robustnessDual [Nonempty A] [DecidableEq B] :
    ∃ (M : Matrix (A × B) (A × B) ℂ) (N : Matrix A A ℂ),
      M.IsHermitian ∧ N.IsHermitian ∧ N.trace = 1 ∧
      (N ⊗ₖ (1 : Matrix B B ℂ) - M).PosDef ∧ M.PosDef := by
  classical
  let dA : ℝ := Fintype.card A
  have hdA_pos : 0 < dA := Nat.cast_pos.mpr Fintype.card_pos
  have hdA_ne : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc_pos : 0 < (2 * dA)⁻¹ := inv_pos.mpr (by positivity)
  let N : Matrix A A ℂ := ((dA⁻¹ : ℝ) : ℂ) • (1 : Matrix A A ℂ)
  let M : Matrix (A × B) (A × B) ℂ := (((2 * dA)⁻¹ : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)
  have hM_pd : M.PosDef := by
    rw [show M = (2 * dA)⁻¹ • (1 : Matrix (A × B) (A × B) ℂ) from
      complex_ofReal_smul_matrix _ _]
    exact Matrix.PosDef.one.smul hc_pos
  have hN_herm : N.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hN_tr : N.trace = 1 := by
    simp only [N, dA, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast]
    exact inv_mul_cancel₀ hdA_ne
  have hdiff_eq : N ⊗ₖ (1 : Matrix B B ℂ) - M = M := by
    have hkron : N ⊗ₖ (1 : Matrix B B ℂ) =
        ((dA⁻¹ : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) := by
      dsimp [N]
      rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]
    rw [hkron]
    ext p q
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  exact ⟨M, N, hM_pd.isHermitian, hN_herm, hN_tr, by rw [hdiff_eq]; exact hM_pd, hM_pd⟩

end SimplifiedDualSDP

section SimplifiedDualStrongDuality

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Set of dual objective values $\mathrm{Re}\,\mathrm{Tr}[M J_\Phi] - 1$ over pairs $(M, N)$
feasible for `IsRobustnessDualFeasible`. -/
def robustnessDualSet [DecidableEq A] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Set ℝ :=
  {r : ℝ | ∃ (M : Matrix (A × B) (A × B) ℂ) (N : Matrix A A ℂ),
    IsRobustnessDualFeasible M N ∧ r = (M * choiOp Φ).trace.re - 1}

theorem robustnessDualSet_def [DecidableEq A] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    robustnessDualSet Φ =
      {r : ℝ | ∃ (M : Matrix (A × B) (A × B) ℂ) (N : Matrix A A ℂ),
        IsRobustnessDualFeasible M N ∧ r = (M * choiOp Φ).trace.re - 1} := by rfl

theorem mem_robustnessDualSet_iff [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {r : ℝ} :
    r ∈ robustnessDualSet Φ ↔
      ∃ (M : Matrix (A × B) (A × B) ℂ) (N : Matrix A A ℂ),
        IsRobustnessDualFeasible M N ∧ r = (M * choiOp Φ).trace.re - 1 := by rfl

/-- Weak SDP duality between the simplified dual SDP and the simplified primal SDP of $R(\Phi)$. -/
theorem robustnessDual_le_simplifiedPrimal [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {s : ℝ} {Jtilde : Matrix (A × B) (A × B) ℂ}
    (hP : IsRobustnessSimplifiedPrimalFeasible Φ s Jtilde)
    {M : Matrix (A × B) (A × B) ℂ} {N : Matrix A A ℂ}
    (hD : IsRobustnessDualFeasible M N) :
    (M * choiOp Φ).trace.re - 1 ≤ s := by
  obtain ⟨_, hdiff_psd, hpt, hJ_psd⟩ := isRobustnessSimplifiedPrimalFeasible_iff.mp hP
  obtain ⟨_, _, hN_tr, hNM_psd, hM_psd⟩ := isRobustnessDualFeasible_iff.mp hD
  have h1 : 0 ≤ (M * (Jtilde - choiOp Φ)).trace.re :=
    re_trace_mul_nonneg_of_posSemidef hM_psd hdiff_psd
  have h2 : 0 ≤ ((N ⊗ₖ (1 : Matrix B B ℂ) - M) * Jtilde).trace.re :=
    re_trace_mul_nonneg_of_posSemidef hNM_psd hJ_psd
  have htrN : ((N ⊗ₖ (1 : Matrix B B ℂ)) * Jtilde).trace.re = s + 1 := by
    rw [← Matrix.trace_partialTraceRight, Matrix.partialTraceRight_kronecker_one_mul, hpt,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hN_tr, smul_eq_mul, mul_one,
      Complex.ofReal_re]
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h1
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, htrN] at h2
  linarith

/-- Weak SDP duality for $R(\Phi)$: every feasible dual pair $(M, N)$ satisfies
$\mathrm{Re}\,\mathrm{Tr}[M J_\Phi] - 1 \le R(\Phi)$ when $\Phi$ is HPTP. -/
theorem robustnessDual_le_robustness [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ)
    {M : Matrix (A × B) (A × B) ℂ} {N : Matrix A A ℂ}
    (hD : IsRobustnessDualFeasible M N) :
    (M * choiOp Φ).trace.re - 1 ≤ robustness Φ := by
  by_cases hA : Nonempty A
  · rw [robustness_eq_sInf_robustnessSimplifiedPrimalSet hΦ]
    have hne : (robustnessSimplifiedPrimalSet Φ).Nonempty := by
      rw [robustnessSimplifiedPrimalSet_eq_robustnessSet hΦ]
      exact robustnessSet_nonempty_of_isHPTP hΦ
    refine le_csInf hne ?_
    rintro s ⟨Jtilde, hP⟩
    exact robustnessDual_le_simplifiedPrimal hP hD
  · have : IsEmpty A := not_nonempty_iff.mp hA
    obtain ⟨_, _, hN_tr, _, _⟩ := isRobustnessDualFeasible_iff.mp hD
    have h0 : N.trace = 0 := by simp [Matrix.trace]
    exact False.elim (zero_ne_one (h0 ▸ hN_tr))

/-- Attainment of the simplified dual SDP optimum: for every HPTP map $\Phi$ on a nonempty input
system, there exists a dual-feasible pair $(M, N)$ with
$\mathrm{Re}\,\mathrm{Tr}[M J_\Phi] - 1 = R(\Phi)$. -/
theorem exists_optimal_robustnessDual [Nonempty A] [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    ∃ (M : Matrix (A × B) (A × B) ℂ) (N : Matrix A A ℂ),
      IsRobustnessDualFeasible M N ∧ (M * choiOp Φ).trace.re - 1 = robustness Φ := by
  obtain ⟨M', N', K', hD', hval'⟩ := exists_dual_sdp_optimal hΦ
  obtain ⟨_, hN'H, hK'H, hN'tr, hK'tr, hMN', hMK'⟩ := isDualSDPFeasible_iff.mp hD'
  let M : Matrix (A × B) (A × B) ℂ :=
    (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (M' + N' ⊗ₖ (1 : Matrix B B ℂ))
  let N : Matrix A A ℂ := (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (N' + K')
  have hM_psd : M.PosSemidef := by
    rw [show M = (2 : ℝ)⁻¹ • (M' + N' ⊗ₖ (1 : Matrix B B ℂ)) from
      complex_ofReal_smul_matrix _ _]
    exact hMN'.smul (by norm_num)
  have hN_herm : N.IsHermitian := by
    have hNK : (N' + K').IsHermitian := hN'H.add hK'H
    rw [Matrix.IsHermitian, show Nᴴ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (N' + K')ᴴ by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal], hNK.eq]
  have hN_tr : N.trace = 1 := by
    simp only [N, Matrix.trace_smul, Matrix.trace_add, hN'tr, hK'tr, smul_eq_mul]
    norm_num
  have hNM_psd : (N ⊗ₖ (1 : Matrix B B ℂ) - M).PosSemidef := by
    have heq : N ⊗ₖ (1 : Matrix B B ℂ) - M =
        (2 : ℝ)⁻¹ • (-M' + K' ⊗ₖ (1 : Matrix B B ℂ)) := by
      have hkron : N ⊗ₖ (1 : Matrix B B ℂ) =
          (((2 : ℝ)⁻¹ : ℝ) : ℂ) •
            (N' ⊗ₖ (1 : Matrix B B ℂ) + K' ⊗ₖ (1 : Matrix B B ℂ)) := by
        dsimp [N]
        rw [Matrix.smul_kronecker, Matrix.add_kronecker]
      rw [hkron]
      ext p q
      simp only [M, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        Complex.real_smul, smul_eq_mul]
      ring
    rw [heq]
    exact hMK'.smul (by norm_num)
  have hD : IsRobustnessDualFeasible M N :=
    isRobustnessDualFeasible_iff.mpr ⟨hM_psd.isHermitian, hN_herm, hN_tr, hNM_psd, hM_psd⟩
  have hobj : (M * choiOp Φ).trace.re - 1 = (gamma Φ - 1) / 2 := by
    have htrN' : ((N' ⊗ₖ (1 : Matrix B B ℂ)) * choiOp Φ).trace = 1 := by
      rw [trace_kronecker_one_mul_choiOp, hΦ.isTP.apply, Matrix.trace_transpose, hN'tr]
    have htrM : (M * choiOp Φ).trace =
        (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((M' * choiOp Φ).trace + 1) := by
      change ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (M' + N' ⊗ₖ (1 : Matrix B B ℂ)) * choiOp Φ).trace = _
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, htrN',
        smul_eq_mul]
    have hreM : (M * choiOp Φ).trace.re = (2 : ℝ)⁻¹ * (gamma Φ + 1) := by
      rw [htrM, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re, Complex.one_re, hval']
    rw [hreM]
    ring
  obtain ⟨p₁, p₂, J₁, J₂, hP, hp_sum⟩ := exists_primal_sdp_optimal hΦ
  obtain ⟨hdiff, hpt₁, hpt₂, hJ₁, hJ₂⟩ := isPrimalSDPFeasible_iff.mp hP
  have hΦ_pt : Matrix.partialTraceRight (choiOp Φ) = 1 :=
    (isTP_iff_choiOp_partialTraceRight Φ).mp hΦ.isTP
  have hp_diff : p₁ - p₂ = 1 := by
    let a₀ : A := Classical.arbitrary A
    have hpt_eq := congrArg (fun X ↦ Matrix.partialTraceRight X a₀ a₀) hdiff
    rw [hΦ_pt, partialTraceRight_sub, hpt₁, hpt₂] at hpt_eq
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at hpt_eq
    have hre := congrArg Complex.re hpt_eq
    simp only [Complex.one_re, Complex.sub_re, Complex.ofReal_re] at hre
    linarith
  have hp₂_nonneg : 0 ≤ p₂ := by
    let a₀ : A := Classical.arbitrary A
    have hdiag : (0 : ℂ) ≤ Matrix.partialTraceRight J₂ a₀ a₀ :=
      hJ₂.partialTraceRight.diag_nonneg
    rw [hpt₂, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
    exact (Complex.nonneg_iff.mp hdiag).1
  have hP_simp : IsRobustnessSimplifiedPrimalFeasible Φ p₂ J₁ := by
    refine isRobustnessSimplifiedPrimalFeasible_iff.mpr ⟨hp₂_nonneg, ?_, ?_, hJ₁⟩
    · have hsub : J₁ - choiOp Φ = J₂ := by rw [hdiff, sub_sub_cancel]
      rw [hsub]; exact hJ₂
    · have hp₁_eq : p₁ = p₂ + 1 := by linarith
      rw [hpt₁, hp₁_eq]
  have hrob_le : robustness Φ ≤ p₂ := by
    apply robustness_le_of_mem
    rw [← robustnessSimplifiedPrimalSet_eq_robustnessSet hΦ]
    exact mem_robustnessSimplifiedPrimalSet_iff.mpr ⟨J₁, hP_simp⟩
  have hp₂_val : p₂ = (gamma Φ - 1) / 2 := by linarith
  refine ⟨M, N, hD, le_antisymm (robustnessDual_le_robustness hΦ hD) ?_⟩
  rw [hobj, ← hp₂_val]
  exact hrob_le

/-- Nonemptiness of `robustnessDualSet Φ` for every HPTP map $\Phi$ on a nonempty input system. -/
theorem robustnessDualSet_nonempty_of_isHPTP [Nonempty A] [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    (robustnessDualSet Φ).Nonempty := by
  obtain ⟨M, N, hD, _⟩ := exists_optimal_robustnessDual hΦ
  exact ⟨(M * choiOp Φ).trace.re - 1, mem_robustnessDualSet_iff.mpr ⟨M, N, hD, rfl⟩⟩

/-- Boundedness above of `robustnessDualSet Φ` for every HPTP map $\Phi$. -/
theorem robustnessDualSet_bddAbove_of_isHPTP [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    BddAbove (robustnessDualSet Φ) := by
  refine ⟨robustness Φ, ?_⟩
  rintro r ⟨M, N, hD, rfl⟩
  exact robustnessDual_le_robustness hΦ hD

/-- Strong SDP duality for $R(\Phi)$: for every HPTP map $\Phi$ on a nonempty input system,
$R(\Phi) = \sup \mathrm{robustnessDualSet}(\Phi)$. -/
theorem robustness_eq_sSup_robustnessDualSet [Nonempty A] [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    robustness Φ = sSup (robustnessDualSet Φ) := by
  obtain ⟨M, N, hD, hval⟩ := exists_optimal_robustnessDual hΦ
  apply le_antisymm
  · rw [← hval]
    exact le_csSup (robustnessDualSet_bddAbove_of_isHPTP hΦ)
      (mem_robustnessDualSet_iff.mpr ⟨M, N, hD, rfl⟩)
  · refine csSup_le (robustnessDualSet_nonempty_of_isHPTP hΦ) ?_
    rintro r ⟨M', N', hD', rfl⟩
    exact robustnessDual_le_robustness hΦ hD'

end SimplifiedDualStrongDuality

/-! ### Relation between robustness and physical implementability -/

section PhysicalImplementabilityRelation

variable {A B : Type*} [Fintype A] [Fintype B]

private lemma gamma_le_two_mul_add_one_of_mem_robustnessSet
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {s : ℝ} (hs : s ∈ robustnessSet Φ) :
    gamma Φ ≤ 2 * s + 1 := by
  obtain ⟨hs_nonneg, T, K, hT, hK, heq⟩ := mem_robustnessSet_iff_exists_cptp_pair.mp hs
  have hdecomp : Φ = ((1 + s : ℝ) : ℂ) • K - (s : ℂ) • T := eq_sub_of_add_eq heq
  have hmem : (1 + s) + s ∈ quasiprobCostSet Φ :=
    twoChannelCostSet_subset_quasiprobCostSet Φ
      (mem_twoChannelCostSet_iff.mpr ⟨1 + s, s, K, T, by linarith, hs_nonneg, hK, hT, hdecomp, rfl⟩)
  have hle := gamma_le_of_mem hmem
  linarith

private lemma exists_cptp_pair_at_gamma_sub_one_div_two [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    0 ≤ (gamma Φ - 1) / 2 ∧
    ∃ T K : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
      IsCPTP T ∧ IsCPTP K ∧
      Φ + (((gamma Φ - 1) / 2 : ℝ) : ℂ) • T =
        ((1 + (gamma Φ - 1) / 2 : ℝ) : ℂ) • K := by
  classical
  obtain ⟨η₁, η₂, O₁, O₂, _, hη₂, hO₁, hO₂, hdecomp, hsum⟩ :=
    exists_optimal_two_cptp_decomp hΦ
  let a₀ : A := Classical.arbitrary A
  let E : Matrix A A ℂ := Matrix.single a₀ a₀ 1
  have hEtr : E.trace = 1 := Matrix.trace_single_eq_same a₀ (1 : ℂ)
  have hdiff_c : ((η₁ - η₂ : ℝ) : ℂ) = 1 := by
    have htr := congrArg Matrix.trace (congrArg (fun L ↦ L E) hdecomp)
    rw [hΦ.isTP.apply E, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hO₁.isTP.apply E,
      hO₂.isTP.apply E, hEtr, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← Complex.ofReal_sub] at htr
    exact htr.symm
  have hdiff : η₁ - η₂ = 1 :=
    Complex.ofReal_injective (by simpa using hdiff_c)
  have hη₂_eq : η₂ = (gamma Φ - 1) / 2 := by linarith
  have hη₁_eq : 1 + η₂ = η₁ := by linarith
  refine ⟨hη₂_eq ▸ hη₂, O₂, O₁, hO₂, hO₁, ?_⟩
  rw [← hη₂_eq, hη₁_eq, hdecomp, sub_add_cancel]

/-- Exact linear relation between exponentiated physical implementability $\gamma(\Phi)$ and
robustness $R(\Phi)$: for every HPTP map $\Phi$ on a nonempty input system,
$\gamma(\Phi) = 2 R(\Phi) + 1$. -/
theorem gamma_eq_two_mul_robustness_add_one [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    gamma Φ = 2 * robustness Φ + 1 := by
  obtain ⟨hs_nonneg, T, K, hT, hK, heq⟩ := exists_cptp_pair_at_gamma_sub_one_div_two hΦ
  have hmem : (gamma Φ - 1) / 2 ∈ robustnessSet Φ :=
    mem_robustnessSet_iff_exists_cptp_pair.mpr ⟨hs_nonneg, T, K, hT, hK, heq⟩
  have hupper : robustness Φ ≤ (gamma Φ - 1) / 2 := robustness_le_of_mem hmem
  have hlower : (gamma Φ - 1) / 2 ≤ robustness Φ := by
    rw [robustness_def]
    refine le_csInf ⟨(gamma Φ - 1) / 2, hmem⟩ ?_
    intro s hs
    have hle := gamma_le_two_mul_add_one_of_mem_robustnessSet hs
    linarith
  linarith

/-- For every HPTP map $\Phi$ on a nonempty input system, $2^{\nu(\Phi)} = 2 R(\Phi) + 1$. -/
theorem two_rpow_nu_eq_two_mul_robustness_add_one [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    (2 : ℝ) ^ nu Φ = 2 * robustness Φ + 1 := by
  rw [two_rpow_nu_eq_gamma (gamma_pos_of_isHPTP hΦ), gamma_eq_two_mul_robustness_add_one hΦ]

/-- Logarithmic expression of physical implementability in terms of robustness:
$\nu(\Phi) = \log_2 (2 R(\Phi) + 1)$ for every HPTP map $\Phi$ on a nonempty input system. -/
theorem nu_eq_logb_two_mul_robustness_add_one [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    nu Φ = Real.logb 2 (2 * robustness Φ + 1) := by
  rw [nu_def, gamma_eq_two_mul_robustness_add_one hΦ]

/-- Explicit formula $R(\Phi) = (\gamma(\Phi) - 1) / 2$ for every HPTP map $\Phi$ on a nonempty
input system. -/
theorem robustness_eq_gamma_sub_one_div_two [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    robustness Φ = (gamma Φ - 1) / 2 := by
  have h := gamma_eq_two_mul_robustness_add_one hΦ
  linarith

/-- Attainment of the infimum defining $R(\Phi)$: for every HPTP map $\Phi$ on a nonempty input
system, `robustness Φ ∈ robustnessSet Φ`. -/
theorem robustness_mem_robustnessSet [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    robustness Φ ∈ robustnessSet Φ := by
  obtain ⟨hs_nonneg, T, K, hT, hK, heq⟩ := exists_cptp_pair_at_gamma_sub_one_div_two hΦ
  rw [robustness_eq_gamma_sub_one_div_two hΦ]
  exact mem_robustnessSet_iff_exists_cptp_pair.mpr ⟨hs_nonneg, T, K, hT, hK, heq⟩

/-- Existence of an optimal CPTP channel pair $(T, K)$ achieving $R(\Phi)$:
$\Phi + R(\Phi) T = (1 + R(\Phi)) K$. -/
theorem exists_optimal_robustness [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    ∃ T K : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
      IsCPTP T ∧ IsCPTP K ∧
      Φ + (robustness Φ : ℂ) • T = ((1 + robustness Φ : ℝ) : ℂ) • K :=
  (mem_robustnessSet_iff_exists_cptp_pair.mp (robustness_mem_robustnessSet hΦ)).2

/-- Every CPTP channel $\Phi$ has zero robustness of physical implementability. -/
theorem robustness_eq_zero_of_isCPTP {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ) :
    robustness Φ = 0 := by
  apply le_antisymm _ (robustness_nonneg Φ)
  apply robustness_le_of_mem
  rw [mem_robustnessSet_iff_exists_cptp_pair]
  refine ⟨le_rfl, Φ, Φ, hΦ, hΦ, ?_⟩
  simp

/-- Faithfulness of the robustness of physical implementability: for every HPTP map $\Phi$ on a
nonempty input system, $R(\Phi) = 0$ if and only if $\Phi$ is CPTP. -/
theorem robustness_eq_zero_iff_isCPTP [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    robustness Φ = 0 ↔ IsCPTP Φ := by
  refine ⟨fun h0 ↦ ?_, robustness_eq_zero_of_isCPTP⟩
  obtain ⟨T, K, _, hK, heq⟩ := exists_optimal_robustness hΦ
  rw [h0] at heq
  have hΦK : Φ = K := by simpa using heq
  exact hΦK ▸ hK

end PhysicalImplementabilityRelation

end Papers.arxiv_2012_10959
