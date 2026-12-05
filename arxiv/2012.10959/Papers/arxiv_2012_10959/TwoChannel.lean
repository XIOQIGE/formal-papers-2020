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

public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Papers.arxiv_2012_10959.Choi

import PaperLib.InformationTheory.QuantumEntropy.Gibbs

/-!
# Two-Channel Decomposition, Primal/Dual SDPs, and CPTN Relaxation

Section 3.2 (Lemma 2, Theorem 3, primal/dual SDPs, Lemma 4) and Appendix B (inequality-to-equality
dual reduction) of Jiaqing Jiang, Kun Wang, and Xin Wang,
*"Physical Implementability of Linear Maps and Its Application in Error Mitigation"*
(`arXiv:2012.10959v1`).

## Main declarations

- `exists_strict_primal_sdp_of_isHPTP`, `exists_two_cptp_decomp_of_isHPTP` (Lemma 2, `lem:N2`):
  every HPTP map admits a two-CPTP decomposition (with strictly positive definite Choi witness).
- `twoChannelCostSet`, `gamma_eq_sInf_twoChannelCostSet`, `nu_eq_logb_sInf_twoChannelCostSet`
  (Theorem 3, `thm:N2`): reduction of arbitrary quasiprobability decompositions to two CPTP maps.
- `IsPrimalSDPFeasible`, `primalSDPSet`, `gamma_eq_sInf_primalSDPSet` (`eq:r-SDP-Prime`).
- `IsDualSDPFeasible`, `dualSDPSet`, `IsDualSDPIneqFeasible`, `dualSDPIneqSet`,
  `dual_le_primal`, `dual_le_gamma`, `dualSDPIneqSet_eq_dualSDPSet` (`eq:r-SDP-Dual`,
  `eq:r-SDP-Dual-inequality`, Appendix B `appx:proof-of-the-dual`).
- `IsCPTNPrimalSDPFeasible`, `cptnPrimalSDPSet`, `twoCPTNChannelCostSet`,
  `gamma_eq_sInf_cptnPrimalSDPSet`, `gamma_eq_sInf_twoCPTNChannelCostSet`,
  `nu_eq_logb_sInf_twoCPTNChannelCostSet` (Lemma 4, `lem:N2-sub`, `eq:r-SDP-Prime-alt`).

## Source correspondence

- : `exists_two_cptp_decomp_of_isHPTP`.
- , : `gamma_eq_sInf_twoChannelCostSet`,
  `nu_eq_logb_sInf_twoChannelCostSet`.
- : `IsPrimalSDPFeasible`, `primalSDPSet`, `gamma_eq_sInf_primalSDPSet`.
- , , :
  `IsDualSDPFeasible`, `dualSDPSet`, `dual_le_primal`, `dual_le_gamma`,
  `dualSDPIneqSet_eq_dualSDPSet`.
- , , :
  `gamma_eq_sInf_cptnPrimalSDPSet`, `gamma_eq_sInf_twoCPTNChannelCostSet`,
  `nu_eq_logb_sInf_twoCPTNChannelCostSet`.

## Formalization Notes

None for the declarations in this module.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2012_10959

/-! ### Helper lemmas on Hermitian traces and spectral dominance -/

section HermHelpers

variable {n : Type*} [Fintype n]

/-- If `H` is Hermitian and `c : ℝ` exceeds `H.traceNorm`, then `c • 1 - H` is positive definite. -/
theorem posDef_smul_one_sub_of_traceNorm_lt [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {c : ℝ} (hc : H.traceNorm < c) :
    (((c : ℂ) • (1 : Matrix n n ℂ)) - H).PosDef := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  let d : n → ℂ := fun i ↦ ((c - hH.eigenvalues i : ℝ) : ℂ)
  have hdiag : ((c : ℂ) • (1 : Matrix n n ℂ)) - H = U * Matrix.diagonal d * Uᴴ := by
    calc ((c : ℂ) • (1 : Matrix n n ℂ)) - H
        = U * ((c : ℂ) • (1 : Matrix n n ℂ)) * Uᴴ -
            U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU, ← hspec]
      _ = U * (((c : ℂ) • (1 : Matrix n n ℂ)) -
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * Uᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal d * Uᴴ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [d]
          · simp [d, hij]
  have hd_pos : ∀ i : n, 0 < d i := fun i ↦ by
    have hle : hH.eigenvalues i ≤ H.traceNorm := by
      rw [hH.traceNorm_eq_sum_abs_eigenvalues]
      exact (le_abs_self (hH.eigenvalues i)).trans
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (hH.eigenvalues j)) (Finset.mem_univ i))
    exact Complex.zero_lt_real.mpr (sub_pos.mpr (lt_of_le_of_lt hle hc))
  have hD : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd_pos
  have hU_inj : Function.Injective (fun v ↦ v ᵥ* U) := by
    intro u v huv
    have h1 := congrArg (· ᵥ* Uᴴ) huv
    simpa [Matrix.vecMul_vecMul, hUU] using h1
  rw [hdiag]
  exact hD.mul_mul_conjTranspose_same hU_inj

/-- The trace of a product of two Hermitian complex matrices is real (zero imaginary part). -/
theorem trace_mul_im_eq_zero_of_isHermitian {M N : Matrix n n ℂ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) : (M * N).trace.im = 0 := by
  have hconj : star (M * N).trace = (M * N).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq, hN.eq,
      Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

/-- If `M, N` are Hermitian, `(M * N).trace = ((M * N).trace.re : ℂ)`. -/
theorem trace_mul_eq_ofReal_re_of_isHermitian {M N : Matrix n n ℂ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) :
    (M * N).trace = (((M * N).trace.re : ℝ) : ℂ) :=
  Complex.ext rfl (by simp [trace_mul_im_eq_zero_of_isHermitian hM hN])

/-- For Hermitian matrices `M, N`, `((M * N).trace).re` is nonnegative when both are PSD. -/
theorem re_trace_mul_nonneg_of_posSemidef {M N : Matrix n n ℂ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) : 0 ≤ (M * N).trace.re :=
  (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef hM hN)).1

end HermHelpers

/-! ### Lemma 2: Existence of a two-CPTP decomposition (and strict primal Slater point) -/

section LemmaN2

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Strict primal Slater construction from Lemma 2 (`lem:N2`): for any HPTP map `Φ` on a nonempty
input system `A`, there exist `p₁ > 0`, `p₂ > 0`, and positive definite `J₁, J₂` with
`choiOp Φ = J₁ - J₂`, `Tr_B J₁ = p₁ • 1`, and `Tr_B J₂ = p₂ • 1`. -/
theorem exists_strict_primal_sdp_of_isHPTP [Nonempty A] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    ∃ (p₁ p₂ : ℝ) (J₁ J₂ : Matrix (A × B) (A × B) ℂ),
      0 < p₁ ∧ 0 < p₂ ∧ J₁.PosDef ∧ J₂.PosDef ∧
      choiOp Φ = J₁ - J₂ ∧
      Matrix.partialTraceRight J₁ = (p₁ : ℂ) • 1 ∧
      Matrix.partialTraceRight J₂ = (p₂ : ℂ) • 1 := by
  classical
  have : Nonempty B := nonempty_codomain_of_isTP hΦ.isTP
  have hchoi := (isHPTP_iff_choiOp Φ).mp hΦ
  let c : ℝ := (choiOp Φ).traceNorm + 1
  let dB : ℝ := Fintype.card B
  have hdB_pos : 0 < dB := Nat.cast_pos.mpr Fintype.card_pos
  have h1_le_tn : 1 ≤ (choiOp Φ).traceNorm := by
    have htr : (choiOp Φ).trace = (Fintype.card A : ℂ) := by
      rw [← Matrix.trace_partialTraceRight, hchoi.2, Matrix.trace_one]
    have hre : (Fintype.card A : ℝ) ≤ (choiOp Φ).traceNorm := by
      simpa [htr] using Matrix.re_trace_le_traceNorm (choiOp Φ)
    have hcard : (1 : ℝ) ≤ Fintype.card A := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := A))
    linarith
  let p₁ : ℝ := c * dB
  let p₂ : ℝ := c * dB - 1
  let J₁ : Matrix (A × B) (A × B) ℂ := (c : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)
  let J₂ : Matrix (A × B) (A × B) ℂ := J₁ - choiOp Φ
  have hc_pos : 0 < c := by positivity
  have hp₁_pos : 0 < p₁ := mul_pos hc_pos hdB_pos
  have hp₂_pos : 0 < p₂ := by
    have hdB1 : (1 : ℝ) ≤ dB := by
      dsimp [dB]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := B))
    have hc2 : 2 ≤ c := by dsimp [c]; linarith
    dsimp [p₂]; nlinarith
  have hJ₁_pd : J₁.PosDef := by
    have hscale : J₁ = c • (1 : Matrix (A × B) (A × B) ℂ) := by
      ext i j; simp [J₁, Complex.real_smul]
    rw [hscale]
    exact Matrix.PosDef.one.smul hc_pos
  have hJ₂_pd : J₂.PosDef :=
    posDef_smul_one_sub_of_traceNorm_lt hchoi.1 (by dsimp [c]; linarith)
  have hpt₁ : Matrix.partialTraceRight J₁ = (p₁ : ℂ) • (1 : Matrix A A ℂ) := by
    dsimp [J₁, p₁, dB]
    rw [Matrix.partialTraceRight_smul, Matrix.partialTraceRight_one]
    ext i j; simp [Matrix.smul_apply, smul_eq_mul]; ring
  have hpt₂ : Matrix.partialTraceRight J₂ = (p₂ : ℂ) • (1 : Matrix A A ℂ) := by
    dsimp [J₂, p₂]
    rw [sub_eq_add_neg, Matrix.partialTraceRight_add,
      show Matrix.partialTraceRight (-choiOp Φ) = -Matrix.partialTraceRight (choiOp Φ) from by
        ext i j; simp [Matrix.partialTraceRight_apply],
      hpt₁, hchoi.2, ← sub_eq_add_neg]
    ext i j; simp [p₁, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  exact ⟨p₁, p₂, J₁, J₂, hp₁_pos, hp₂_pos, hJ₁_pd, hJ₂_pd, by simp [J₂], hpt₁, hpt₂⟩

/-- **Lemma 2** (`lem:N2`): Every HPTP map `Φ` admits a decomposition
`Φ = η₁ • O₁ - η₂ • O₂` with `η₁, η₂ ≥ 0` and CPTP maps `O₁, O₂`. -/
theorem exists_two_cptp_decomp_of_isHPTP [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    ∃ (η₁ η₂ : ℝ) (O₁ O₂ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
      0 ≤ η₁ ∧ 0 ≤ η₂ ∧ IsCPTP O₁ ∧ IsCPTP O₂ ∧ Φ = (η₁ : ℂ) • O₁ - (η₂ : ℂ) • O₂ := by
  classical
  obtain ⟨p₁, p₂, J₁, J₂, hp₁, hp₂, hJ₁, hJ₂, hdiff, hpt₁, hpt₂⟩ :=
    exists_strict_primal_sdp_of_isHPTP hΦ
  let O₁ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := ofChoiOp ((p₁ : ℂ)⁻¹ • J₁)
  let O₂ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := ofChoiOp ((p₂ : ℂ)⁻¹ • J₂)
  have hO₁ : IsCPTP O₁ := by
    rw [isCPTP_ofChoiOp_iff]
    refine ⟨?_, ?_⟩
    · have hs : (p₁ : ℂ)⁻¹ • J₁ = p₁⁻¹ • J₁ := by ext i j; simp [Complex.real_smul]
      rw [hs]; exact hJ₁.posSemidef.smul (inv_nonneg.mpr hp₁.le)
    · rw [Matrix.partialTraceRight_smul, hpt₁, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp₁.ne'), one_smul]
  have hO₂ : IsCPTP O₂ := by
    rw [isCPTP_ofChoiOp_iff]
    refine ⟨?_, ?_⟩
    · have hs : (p₂ : ℂ)⁻¹ • J₂ = p₂⁻¹ • J₂ := by ext i j; simp [Complex.real_smul]
      rw [hs]; exact hJ₂.posSemidef.smul (inv_nonneg.mpr hp₂.le)
    · rw [Matrix.partialTraceRight_smul, hpt₂, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp₂.ne'), one_smul]
  refine ⟨p₁, p₂, O₁, O₂, hp₁.le, hp₂.le, hO₁, hO₂, ?_⟩
  apply choiOp_injective
  simp only [choiOp_sub, choiOp_smul, O₁, O₂, choiOp_ofChoiOp, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp₁.ne'),
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp₂.ne'), one_smul]
  exact hdiff

theorem quasiprobCostSet_nonempty_of_isHPTP [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    (quasiprobCostSet Φ).Nonempty := by
  obtain ⟨η₁, η₂, O₁, O₂, hη₁, hη₂, hO₁, hO₂, hdecomp⟩ := exists_two_cptp_decomp_of_isHPTP hΦ
  refine ⟨η₁ + η₂, mem_quasiprobCostSet_iff.mpr ⟨2, ![η₁, -η₂], ![O₁, O₂], ?_, ?_, ?_⟩⟩
  · intro i; fin_cases i <;> assumption
  · simp [Fin.sum_univ_two, hdecomp, sub_eq_add_neg]
  · simp [Fin.sum_univ_two, abs_of_nonneg hη₁, abs_of_nonneg hη₂]

theorem one_le_gamma_of_isHPTP [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) : 1 ≤ gamma Φ :=
  one_le_gamma_of_isTP hΦ.isTP (quasiprobCostSet_nonempty_of_isHPTP hΦ)

theorem gamma_pos_of_isHPTP [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) : 0 < gamma Φ :=
  lt_of_lt_of_le zero_lt_one (one_le_gamma_of_isHPTP hΦ)

end LemmaN2

/-! ### Theorem 3: Reduction to two CPTP maps -/

section TheoremN2

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Set of two-CPTP decomposition costs `η₁ + η₂` where `Φ = η₁ • O₁ - η₂ • O₂` with `η₁, η₂ ≥ 0`
and `O₁, O₂` CPTP (`eq:N2`). -/
def twoChannelCostSet (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Set ℝ :=
  {r : ℝ | ∃ (η₁ η₂ : ℝ) (O₁ O₂ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
    0 ≤ η₁ ∧ 0 ≤ η₂ ∧ IsCPTP O₁ ∧ IsCPTP O₂ ∧
    Φ = (η₁ : ℂ) • O₁ - (η₂ : ℂ) • O₂ ∧ r = η₁ + η₂}

theorem twoChannelCostSet_def (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    twoChannelCostSet Φ =
      {r : ℝ | ∃ (η₁ η₂ : ℝ) (O₁ O₂ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
        0 ≤ η₁ ∧ 0 ≤ η₂ ∧ IsCPTP O₁ ∧ IsCPTP O₂ ∧
        Φ = (η₁ : ℂ) • O₁ - (η₂ : ℂ) • O₂ ∧ r = η₁ + η₂} := by rfl

theorem mem_twoChannelCostSet_iff {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {r : ℝ} :
    r ∈ twoChannelCostSet Φ ↔
      ∃ (η₁ η₂ : ℝ) (O₁ O₂ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
        0 ≤ η₁ ∧ 0 ≤ η₂ ∧ IsCPTP O₁ ∧ IsCPTP O₂ ∧
        Φ = (η₁ : ℂ) • O₁ - (η₂ : ℂ) • O₂ ∧ r = η₁ + η₂ := by rfl

theorem twoChannelCostSet_subset_quasiprobCostSet (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    twoChannelCostSet Φ ⊆ quasiprobCostSet Φ := by
  rintro r ⟨η₁, η₂, O₁, O₂, hη₁, hη₂, hO₁, hO₂, hdecomp, rfl⟩
  refine mem_quasiprobCostSet_iff.mpr ⟨2, ![η₁, -η₂], ![O₁, O₂], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · simp [Fin.sum_univ_two, hdecomp, sub_eq_add_neg]
  · simp [Fin.sum_univ_two, abs_of_nonneg hη₁, abs_of_nonneg hη₂]

theorem twoChannelCostSet_eq_quasiprobCostSet [Nonempty B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    twoChannelCostSet Φ = quasiprobCostSet Φ := by
  classical
  refine Set.Subset.antisymm (twoChannelCostSet_subset_quasiprobCostSet Φ) ?_
  intro r hr
  rcases mem_quasiprobCostSet_iff.mp hr with ⟨m, η, O, hO, hdecomp, rfl⟩
  let Spos : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 ≤ η i
  let Sneg : Finset (Fin m) := Finset.univ.filter fun i ↦ ¬(0 ≤ η i)
  let η₁ : ℝ := ∑ i ∈ Spos, η i
  let η₂ : ℝ := ∑ i ∈ Sneg, (-η i)
  have hη₁ : 0 ≤ η₁ := Finset.sum_nonneg fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hη₂ : 0 ≤ η₂ := Finset.sum_nonneg fun i hi ↦ by
    have hlt : η i < 0 := not_le.mp (Finset.mem_filter.mp hi).2
    linarith
  let D : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := completelyDepolarizingChannel
  have hD : IsCPTP D := isCPTP_completelyDepolarizingChannel
  let O₁ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ :=
    if η₁ = 0 then D else ∑ i ∈ Spos, ((η i / η₁ : ℝ) : ℂ) • O i
  let O₂ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ :=
    if η₂ = 0 then D else ∑ i ∈ Sneg, (((-η i) / η₂ : ℝ) : ℂ) • O i
  have hO₁ : IsCPTP O₁ := by
    by_cases h0 : η₁ = 0
    · simp only [O₁, h0, ↓reduceIte]; exact hD
    · simp only [O₁, h0, ↓reduceIte]
      have hpos : 0 < η₁ := lt_of_le_of_ne hη₁ (Ne.symm h0)
      refine IsCPTP.convex_sum Spos (fun i ↦ η i / η₁)
        (fun i hi ↦ div_nonneg (Finset.mem_filter.mp hi).2 hpos.le) ?_ O fun i _ ↦ hO i
      rw [← Finset.sum_div, div_self h0]
  have hO₂ : IsCPTP O₂ := by
    by_cases h0 : η₂ = 0
    · simp only [O₂, h0, ↓reduceIte]; exact hD
    · simp only [O₂, h0, ↓reduceIte]
      have hpos : 0 < η₂ := lt_of_le_of_ne hη₂ (Ne.symm h0)
      refine IsCPTP.convex_sum Sneg (fun i ↦ (-η i) / η₂)
        (fun i hi ↦ div_nonneg (by linarith [not_le.mp (Finset.mem_filter.mp hi).2]) hpos.le)
        ?_ O fun i _ ↦ hO i
      rw [← Finset.sum_div, div_self h0]
  have hpos_eq : (η₁ : ℂ) • O₁ = ∑ i ∈ Spos, (η i : ℂ) • O i := by
    by_cases h0 : η₁ = 0
    · have hall : ∀ i ∈ Spos, η i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ (Finset.mem_filter.mp hi).2).mp h0
      simp only [h0, Complex.ofReal_zero, zero_smul]
      symm; exact Finset.sum_eq_zero fun i hi ↦ by simp [hall i hi]
    · simp only [O₁, h0, ↓reduceIte, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ h0]
  have hneg_eq : (η₂ : ℂ) • O₂ = ∑ i ∈ Sneg, ((-η i : ℝ) : ℂ) • O i := by
    by_cases h0 : η₂ = 0
    · have hall : ∀ i ∈ Sneg, -η i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
          by linarith [not_le.mp (Finset.mem_filter.mp hi).2]).mp h0
      simp only [h0, Complex.ofReal_zero, zero_smul]
      symm; exact Finset.sum_eq_zero fun i hi ↦ by simp [hall i hi]
    · simp only [O₂, h0, ↓reduceIte, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ h0]
  refine mem_twoChannelCostSet_iff.mpr ⟨η₁, η₂, O₁, O₂, hη₁, hη₂, hO₁, hO₂, ?_, ?_⟩
  · rw [hdecomp, hpos_eq, hneg_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 ≤ η i),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by simp
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 ≤ η i)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (Finset.mem_filter.mp hi).2
    · exact Finset.sum_congr rfl fun i hi ↦ abs_of_neg (not_le.mp (Finset.mem_filter.mp hi).2)

/-- **Theorem 3** (`thm:N2`, exponentiated form): `γ(Φ)` equals the infimum of `η₁ + η₂` over
two-CPTP decompositions `Φ = η₁ O₁ - η₂ O₂`. -/
theorem gamma_eq_sInf_twoChannelCostSet [Nonempty B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    gamma Φ = sInf (twoChannelCostSet Φ) := by
  rw [gamma_def, twoChannelCostSet_eq_quasiprobCostSet]

/-- **Theorem 3** (`thm:N2`, `eq:N2`): `ν(Φ) = log₂ min { η₁ + η₂ | Φ = η₁ O₁ - η₂ O₂ }`. -/
theorem nu_eq_logb_sInf_twoChannelCostSet [Nonempty B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    nu Φ = Real.logb 2 (sInf (twoChannelCostSet Φ)) := by
  rw [nu_def, gamma_eq_sInf_twoChannelCostSet]

end TheoremN2

/-! ### Primal and dual SDPs (`eq:r-SDP-Prime`, `eq:r-SDP-Dual`, Appendix B) -/

section PrimalSDPDefs

variable {A B : Type*} [Fintype B]

/-- Feasibility predicate for the primal SDP (`eq:r-SDP-Prime`) of `2^{ν(Φ)}`. -/
def IsPrimalSDPFeasible [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (p₁ p₂ : ℝ) (J₁ J₂ : Matrix (A × B) (A × B) ℂ) : Prop :=
  choiOp Φ = J₁ - J₂ ∧
  Matrix.partialTraceRight J₁ = (p₁ : ℂ) • (1 : Matrix A A ℂ) ∧
  Matrix.partialTraceRight J₂ = (p₂ : ℂ) • (1 : Matrix A A ℂ) ∧
  J₁.PosSemidef ∧ J₂.PosSemidef

theorem isPrimalSDPFeasible_def [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (p₁ p₂ : ℝ) (J₁ J₂ : Matrix (A × B) (A × B) ℂ) :
    IsPrimalSDPFeasible Φ p₁ p₂ J₁ J₂ =
      (choiOp Φ = J₁ - J₂ ∧
       Matrix.partialTraceRight J₁ = (p₁ : ℂ) • (1 : Matrix A A ℂ) ∧
       Matrix.partialTraceRight J₂ = (p₂ : ℂ) • (1 : Matrix A A ℂ) ∧
       J₁.PosSemidef ∧ J₂.PosSemidef) := by rfl

theorem isPrimalSDPFeasible_iff [DecidableEq A] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {p₁ p₂ : ℝ} {J₁ J₂ : Matrix (A × B) (A × B) ℂ} :
    IsPrimalSDPFeasible Φ p₁ p₂ J₁ J₂ ↔
      choiOp Φ = J₁ - J₂ ∧
      Matrix.partialTraceRight J₁ = (p₁ : ℂ) • (1 : Matrix A A ℂ) ∧
      Matrix.partialTraceRight J₂ = (p₂ : ℂ) • (1 : Matrix A A ℂ) ∧
      J₁.PosSemidef ∧ J₂.PosSemidef := by rfl

/-- Set of primal SDP objective values `p₁ + p₂` (`eq:r-SDP-Prime`). -/
def primalSDPSet [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Set ℝ :=
  {r : ℝ | ∃ (p₁ p₂ : ℝ) (J₁ J₂ : Matrix (A × B) (A × B) ℂ),
    IsPrimalSDPFeasible Φ p₁ p₂ J₁ J₂ ∧ r = p₁ + p₂}

theorem primalSDPSet_def [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    primalSDPSet Φ =
      {r : ℝ | ∃ (p₁ p₂ : ℝ) (J₁ J₂ : Matrix (A × B) (A × B) ℂ),
        IsPrimalSDPFeasible Φ p₁ p₂ J₁ J₂ ∧ r = p₁ + p₂} := by rfl

theorem mem_primalSDPSet_iff [DecidableEq A] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {r : ℝ} :
    r ∈ primalSDPSet Φ ↔
      ∃ (p₁ p₂ : ℝ) (J₁ J₂ : Matrix (A × B) (A × B) ℂ),
        IsPrimalSDPFeasible Φ p₁ p₂ J₁ J₂ ∧ r = p₁ + p₂ := by rfl

private lemma nonneg_of_partialTraceRight_eq_smul_one [Nonempty A] [DecidableEq A]
    {J : Matrix (A × B) (A × B) ℂ} (hJ : J.PosSemidef) {p : ℝ}
    (hpt : Matrix.partialTraceRight J = (p : ℂ) • (1 : Matrix A A ℂ)) : 0 ≤ p := by
  let a₀ : A := Classical.arbitrary A
  have hdiag : (0 : ℂ) ≤ Matrix.partialTraceRight J a₀ a₀ := hJ.partialTraceRight.diag_nonneg
  rw [hpt, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
  exact (Complex.nonneg_iff.mp hdiag).1

end PrimalSDPDefs

section DualSDPDefs

variable {A B : Type*} [Fintype A]

/-- Feasibility predicate for the dual SDP (`eq:r-SDP-Dual`) of `2^{ν(Φ)}`. -/
def IsDualSDPFeasible [DecidableEq B] (M : Matrix (A × B) (A × B) ℂ)
    (N K : Matrix A A ℂ) : Prop :=
  M.IsHermitian ∧ N.IsHermitian ∧ K.IsHermitian ∧
  N.trace = 1 ∧ K.trace = 1 ∧
  (M + N ⊗ₖ (1 : Matrix B B ℂ)).PosSemidef ∧
  (-M + K ⊗ₖ (1 : Matrix B B ℂ)).PosSemidef

theorem isDualSDPFeasible_def [DecidableEq B] (M : Matrix (A × B) (A × B) ℂ)
    (N K : Matrix A A ℂ) :
    IsDualSDPFeasible M N K =
      (M.IsHermitian ∧ N.IsHermitian ∧ K.IsHermitian ∧
       N.trace = 1 ∧ K.trace = 1 ∧
       (M + N ⊗ₖ (1 : Matrix B B ℂ)).PosSemidef ∧
       (-M + K ⊗ₖ (1 : Matrix B B ℂ)).PosSemidef) := by rfl

theorem isDualSDPFeasible_iff [DecidableEq B] {M : Matrix (A × B) (A × B) ℂ}
    {N K : Matrix A A ℂ} :
    IsDualSDPFeasible M N K ↔
      M.IsHermitian ∧ N.IsHermitian ∧ K.IsHermitian ∧
      N.trace = 1 ∧ K.trace = 1 ∧
      (M + N ⊗ₖ (1 : Matrix B B ℂ)).PosSemidef ∧
      (-M + K ⊗ₖ (1 : Matrix B B ℂ)).PosSemidef := by rfl

/-- Feasibility predicate for the inequality-constrained dual SDP (`eq:r-SDP-Dual-inequality`,
Appendix B). -/
def IsDualSDPIneqFeasible [DecidableEq B] (M : Matrix (A × B) (A × B) ℂ)
    (N K : Matrix A A ℂ) : Prop :=
  M.IsHermitian ∧ N.IsHermitian ∧ K.IsHermitian ∧
  N.trace.re ≤ 1 ∧ K.trace.re ≤ 1 ∧
  (M + N ⊗ₖ (1 : Matrix B B ℂ)).PosSemidef ∧
  (-M + K ⊗ₖ (1 : Matrix B B ℂ)).PosSemidef

theorem isDualSDPIneqFeasible_iff [DecidableEq B] {M : Matrix (A × B) (A × B) ℂ}
    {N K : Matrix A A ℂ} :
    IsDualSDPIneqFeasible M N K ↔
      M.IsHermitian ∧ N.IsHermitian ∧ K.IsHermitian ∧
      N.trace.re ≤ 1 ∧ K.trace.re ≤ 1 ∧
      (M + N ⊗ₖ (1 : Matrix B B ℂ)).PosSemidef ∧
      (-M + K ⊗ₖ (1 : Matrix B B ℂ)).PosSemidef := by rfl

end DualSDPDefs

section PrimalDualSDP

variable {A B : Type*} [Fintype A] [Fintype B]

private lemma exists_cptp_of_partialTraceRight_eq_smul_one [Nonempty A] [Nonempty B]
    [DecidableEq A] {J : Matrix (A × B) (A × B) ℂ} (hJ : J.PosSemidef)
    {p : ℝ} (hpt : Matrix.partialTraceRight J = (p : ℂ) • (1 : Matrix A A ℂ)) :
    0 ≤ p ∧ ∃ O : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ, IsCPTP O ∧ (p : ℂ) • choiOp O = J := by
  classical
  have hp : 0 ≤ p := nonneg_of_partialTraceRight_eq_smul_one hJ hpt
  by_cases h0 : p = 0
  · subst h0
    have htr : J.trace.re = 0 := by
      rw [← Matrix.trace_partialTraceRight, hpt]; simp
    have hJ0 : J = 0 := (Matrix.PosSemidef.re_trace_eq_zero_iff hJ).mp htr
    exact ⟨le_rfl, completelyDepolarizingChannel, isCPTP_completelyDepolarizingChannel,
      by simp [hJ0]⟩
  · let O : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := ofChoiOp ((p : ℂ)⁻¹ • J)
    have hO : IsCPTP O := by
      rw [isCPTP_ofChoiOp_iff]
      refine ⟨?_, ?_⟩
      · have hs : (p : ℂ)⁻¹ • J = p⁻¹ • J := by ext i j; simp [Complex.real_smul]
        rw [hs]; exact hJ.smul (inv_nonneg.mpr hp)
      · rw [Matrix.partialTraceRight_smul, hpt, smul_smul,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h0), one_smul]
    refine ⟨hp, O, hO, ?_⟩
    rw [choiOp_ofChoiOp, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0), one_smul]

/-- Equivalence between `primalSDPSet Φ` and `twoChannelCostSet Φ` (`eq:r-SDP-Prime`). -/
theorem primalSDPSet_eq_twoChannelCostSet [Nonempty A] [Nonempty B] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    primalSDPSet Φ = twoChannelCostSet Φ := by
  classical
  ext r
  rw [mem_primalSDPSet_iff, mem_twoChannelCostSet_iff]
  constructor
  · rintro ⟨p₁, p₂, J₁, J₂, hfeas, rfl⟩
    obtain ⟨hdiff, hpt₁, hpt₂, hJ₁, hJ₂⟩ := isPrimalSDPFeasible_iff.mp hfeas
    obtain ⟨hp₁, O₁, hO₁, hOJ₁⟩ := exists_cptp_of_partialTraceRight_eq_smul_one hJ₁ hpt₁
    obtain ⟨hp₂, O₂, hO₂, hOJ₂⟩ := exists_cptp_of_partialTraceRight_eq_smul_one hJ₂ hpt₂
    refine ⟨p₁, p₂, O₁, O₂, hp₁, hp₂, hO₁, hO₂, ?_, rfl⟩
    apply choiOp_injective
    rw [choiOp_sub, choiOp_smul, choiOp_smul, hOJ₁, hOJ₂, hdiff]
  · rintro ⟨η₁, η₂, O₁, O₂, hη₁, hη₂, hO₁, hO₂, hdecomp, rfl⟩
    have hc₁ := (isCPTP_iff_choiOp O₁).mp hO₁
    have hc₂ := (isCPTP_iff_choiOp O₂).mp hO₂
    refine ⟨η₁, η₂, (η₁ : ℂ) • choiOp O₁, (η₂ : ℂ) • choiOp O₂, ?_, rfl⟩
    rw [isPrimalSDPFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hdecomp, choiOp_sub, choiOp_smul, choiOp_smul]
    · rw [Matrix.partialTraceRight_smul, hc₁.2]
    · rw [Matrix.partialTraceRight_smul, hc₂.2]
    · have hs : (η₁ : ℂ) • choiOp O₁ = η₁ • choiOp O₁ := by ext i j; simp [Complex.real_smul]
      rw [hs]; exact hc₁.1.smul hη₁
    · have hs : (η₂ : ℂ) • choiOp O₂ = η₂ • choiOp O₂ := by ext i j; simp [Complex.real_smul]
      rw [hs]; exact hc₂.1.smul hη₂

/-- Primal SDP characterization (`eq:r-SDP-Prime`): `γ(Φ) = inf (primalSDPSet Φ)`. -/
theorem gamma_eq_sInf_primalSDPSet [Nonempty A] [Nonempty B] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    gamma Φ = sInf (primalSDPSet Φ) := by
  rw [gamma_eq_sInf_twoChannelCostSet, primalSDPSet_eq_twoChannelCostSet]

/-- Any primal SDP feasible solution upper-bounds `γ(Φ)`. -/
theorem gamma_le_of_isPrimalSDPFeasible [Nonempty A] [Nonempty B] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {p₁ p₂ : ℝ} {J₁ J₂ : Matrix (A × B) (A × B) ℂ}
    (hfeas : IsPrimalSDPFeasible Φ p₁ p₂ J₁ J₂) : gamma Φ ≤ p₁ + p₂ := by
  have hmem : p₁ + p₂ ∈ quasiprobCostSet Φ := by
    rw [← twoChannelCostSet_eq_quasiprobCostSet, ← primalSDPSet_eq_twoChannelCostSet]
    exact mem_primalSDPSet_iff.mpr ⟨p₁, p₂, J₁, J₂, hfeas, rfl⟩
  exact gamma_le_of_mem hmem

/-- Set of dual SDP objective values `Re Tr[M J_Φ]` (`eq:r-SDP-Dual`). -/
def dualSDPSet [DecidableEq A] [DecidableEq B] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Set ℝ :=
  {r : ℝ | ∃ (M : Matrix (A × B) (A × B) ℂ) (N K : Matrix A A ℂ),
    IsDualSDPFeasible M N K ∧ r = (M * choiOp Φ).trace.re}

theorem dualSDPSet_def [DecidableEq A] [DecidableEq B] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    dualSDPSet Φ =
      {r : ℝ | ∃ (M : Matrix (A × B) (A × B) ℂ) (N K : Matrix A A ℂ),
        IsDualSDPFeasible M N K ∧ r = (M * choiOp Φ).trace.re} := by rfl

theorem mem_dualSDPSet_iff [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {r : ℝ} :
    r ∈ dualSDPSet Φ ↔
      ∃ (M : Matrix (A × B) (A × B) ℂ) (N K : Matrix A A ℂ),
        IsDualSDPFeasible M N K ∧ r = (M * choiOp Φ).trace.re := by rfl

/-- Set of objective values of the inequality-constrained dual SDP (`eq:r-SDP-Dual-inequality`). -/
def dualSDPIneqSet [DecidableEq A] [DecidableEq B] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Set ℝ :=
  {r : ℝ | ∃ (M : Matrix (A × B) (A × B) ℂ) (N K : Matrix A A ℂ),
    IsDualSDPIneqFeasible M N K ∧ r = (M * choiOp Φ).trace.re}

theorem mem_dualSDPIneqSet_iff [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {r : ℝ} :
    r ∈ dualSDPIneqSet Φ ↔
      ∃ (M : Matrix (A × B) (A × B) ℂ) (N K : Matrix A A ℂ),
        IsDualSDPIneqFeasible M N K ∧ r = (M * choiOp Φ).trace.re := by rfl

/-- **Weak duality** between the primal SDP (`eq:r-SDP-Prime`) and the inequality dual SDP
(`eq:r-SDP-Dual-inequality`). -/
theorem dual_ineq_le_primal [Nonempty A] [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {p₁ p₂ : ℝ} {J₁ J₂ : Matrix (A × B) (A × B) ℂ}
    (hP : IsPrimalSDPFeasible Φ p₁ p₂ J₁ J₂)
    {M : Matrix (A × B) (A × B) ℂ} {N K : Matrix A A ℂ}
    (hD : IsDualSDPIneqFeasible M N K) :
    (M * choiOp Φ).trace.re ≤ p₁ + p₂ := by
  obtain ⟨hdiff, hpt₁, hpt₂, hJ₁, hJ₂⟩ := isPrimalSDPFeasible_iff.mp hP
  obtain ⟨_, _, _, hNtr, hKtr, hMN, hMK⟩ := isDualSDPIneqFeasible_iff.mp hD
  have hp₁ : 0 ≤ p₁ := nonneg_of_partialTraceRight_eq_smul_one hJ₁ hpt₁
  have hp₂ : 0 ≤ p₂ := nonneg_of_partialTraceRight_eq_smul_one hJ₂ hpt₂
  have h1 : 0 ≤ ((-M + K ⊗ₖ (1 : Matrix B B ℂ)) * J₁).trace.re :=
    re_trace_mul_nonneg_of_posSemidef hMK hJ₁
  have h2 : 0 ≤ ((M + N ⊗ₖ (1 : Matrix B B ℂ)) * J₂).trace.re :=
    re_trace_mul_nonneg_of_posSemidef hMN hJ₂
  have htrK : ((K ⊗ₖ (1 : Matrix B B ℂ)) * J₁).trace.re = p₁ * K.trace.re := by
    rw [← Matrix.trace_partialTraceRight, Matrix.partialTraceRight_kronecker_one_mul, hpt₁,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have htrN : ((N ⊗ₖ (1 : Matrix B B ℂ)) * J₂).trace.re = p₂ * N.trace.re := by
    rw [← Matrix.trace_partialTraceRight, Matrix.partialTraceRight_kronecker_one_mul, hpt₂,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h1' : (M * J₁).trace.re ≤ p₁ * K.trace.re := by
    rw [Matrix.add_mul, Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg, Complex.add_re,
      Complex.neg_re, htrK] at h1
    linarith
  have h2' : -(M * J₂).trace.re ≤ p₂ * N.trace.re := by
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, htrN] at h2
    linarith
  have hobj : (M * choiOp Φ).trace.re = (M * J₁).trace.re - (M * J₂).trace.re := by
    rw [hdiff, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  calc (M * choiOp Φ).trace.re = (M * J₁).trace.re - (M * J₂).trace.re := hobj
    _ ≤ p₁ * K.trace.re + p₂ * N.trace.re := by linarith
    _ ≤ p₁ * 1 + p₂ * 1 := by gcongr
    _ = p₁ + p₂ := by ring

/-- Weak duality for the equality-constrained dual SDP (`eq:r-SDP-Dual`). -/
theorem dual_le_primal [Nonempty A] [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {p₁ p₂ : ℝ} {J₁ J₂ : Matrix (A × B) (A × B) ℂ}
    (hP : IsPrimalSDPFeasible Φ p₁ p₂ J₁ J₂)
    {M : Matrix (A × B) (A × B) ℂ} {N K : Matrix A A ℂ}
    (hD : IsDualSDPFeasible M N K) :
    (M * choiOp Φ).trace.re ≤ p₁ + p₂ := by
  obtain ⟨hM, hN, hK, hNtr, hKtr, hMN, hMK⟩ := isDualSDPFeasible_iff.mp hD
  exact dual_ineq_le_primal hP
    (isDualSDPIneqFeasible_iff.mpr ⟨hM, hN, hK, by simp [hNtr], by simp [hKtr], hMN, hMK⟩)

/-- Any dual SDP feasible solution lower-bounds `γ(Φ)`. -/
theorem dual_le_gamma [Nonempty A] [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ)
    {M : Matrix (A × B) (A × B) ℂ} {N K : Matrix A A ℂ}
    (hD : IsDualSDPFeasible M N K) :
    (M * choiOp Φ).trace.re ≤ gamma Φ := by
  have : Nonempty B := nonempty_codomain_of_isTP hΦ.isTP
  rw [gamma_eq_sInf_primalSDPSet]
  have hne : (primalSDPSet Φ).Nonempty := by
    rw [primalSDPSet_eq_twoChannelCostSet, twoChannelCostSet_eq_quasiprobCostSet]
    exact quasiprobCostSet_nonempty_of_isHPTP hΦ
  refine le_csInf hne ?_
  rintro r ⟨p₁, p₂, J₁, J₂, hP, rfl⟩
  exact dual_le_primal hP hD

/-- **Appendix B** (`appx:proof-of-the-dual`): Restricting `Tr N_A ≤ 1` and `Tr K_A ≤ 1` in
`eq:r-SDP-Dual-inequality` to equalities `Tr N_A = 1` and `Tr K_A = 1` in `eq:r-SDP-Dual`
yields the exact same set of dual objective values. -/
theorem dualSDPIneqSet_eq_dualSDPSet [Nonempty A] [DecidableEq A] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    dualSDPIneqSet Φ = dualSDPSet Φ := by
  ext r
  rw [mem_dualSDPIneqSet_iff, mem_dualSDPSet_iff]
  constructor
  · rintro ⟨M, N, K, hD, rfl⟩
    obtain ⟨hM, hNH, hKH, hNtr, hKtr, hMN, hMK⟩ := isDualSDPIneqFeasible_iff.mp hD
    let dA : ℝ := Fintype.card A
    have hdA_pos : 0 < dA := Nat.cast_pos.mpr Fintype.card_pos
    let cN : ℝ := (1 - N.trace.re) / dA
    let cK : ℝ := (1 - K.trace.re) / dA
    have hcN : 0 ≤ cN := div_nonneg (sub_nonneg.mpr hNtr) hdA_pos.le
    have hcK : 0 ≤ cK := div_nonneg (sub_nonneg.mpr hKtr) hdA_pos.le
    let N' : Matrix A A ℂ := N + (cN : ℂ) • (1 : Matrix A A ℂ)
    let K' : Matrix A A ℂ := K + (cK : ℂ) • (1 : Matrix A A ℂ)
    have hNim : N.trace.im = 0 := by
      simpa using trace_mul_im_eq_zero_of_isHermitian hNH Matrix.isHermitian_one
    have hKim : K.trace.im = 0 := by
      simpa using trace_mul_im_eq_zero_of_isHermitian hKH Matrix.isHermitian_one
    have hN'_tr : N'.trace = 1 := by
      apply Complex.ext
      · simp [N', cN, dA, Matrix.trace_add, Matrix.trace_smul]
      · simp [N', Matrix.trace_add, Matrix.trace_smul, hNim]
    have hK'_tr : K'.trace = 1 := by
      apply Complex.ext
      · simp [K', cK, dA, Matrix.trace_add, Matrix.trace_smul]
      · simp [K', Matrix.trace_add, Matrix.trace_smul, hKim]
    have hN'_herm : N'.IsHermitian := by
      refine hNH.add ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    have hK'_herm : K'.IsHermitian := by
      refine hKH.add ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    have hMN' : (M + N' ⊗ₖ (1 : Matrix B B ℂ)).PosSemidef := by
      have heq : M + N' ⊗ₖ (1 : Matrix B B ℂ) =
          (M + N ⊗ₖ (1 : Matrix B B ℂ)) + cN • (1 : Matrix (A × B) (A × B) ℂ) := by
        rw [show N' ⊗ₖ (1 : Matrix B B ℂ) =
            N ⊗ₖ (1 : Matrix B B ℂ) + (cN : ℂ) • ((1 : Matrix A A ℂ) ⊗ₖ (1 : Matrix B B ℂ)) by
          simp [N', Matrix.add_kronecker, Matrix.smul_kronecker],
          Matrix.one_kronecker_one, add_assoc]
        rfl
      rw [heq]
      exact hMN.add (Matrix.PosSemidef.one.smul hcN)
    have hMK' : (-M + K' ⊗ₖ (1 : Matrix B B ℂ)).PosSemidef := by
      have heq : -M + K' ⊗ₖ (1 : Matrix B B ℂ) =
          (-M + K ⊗ₖ (1 : Matrix B B ℂ)) + cK • (1 : Matrix (A × B) (A × B) ℂ) := by
        rw [show K' ⊗ₖ (1 : Matrix B B ℂ) =
            K ⊗ₖ (1 : Matrix B B ℂ) + (cK : ℂ) • ((1 : Matrix A A ℂ) ⊗ₖ (1 : Matrix B B ℂ)) by
          simp [K', Matrix.add_kronecker, Matrix.smul_kronecker],
          Matrix.one_kronecker_one, add_assoc]
        rfl
      rw [heq]
      exact hMK.add (Matrix.PosSemidef.one.smul hcK)
    exact ⟨M, N', K',
      isDualSDPFeasible_iff.mpr ⟨hM, hN'_herm, hK'_herm, hN'_tr, hK'_tr, hMN', hMK'⟩, rfl⟩
  · rintro ⟨M, N, K, hD, rfl⟩
    obtain ⟨hM, hNH, hKH, hNtr, hKtr, hMN, hMK⟩ := isDualSDPFeasible_iff.mp hD
    exact ⟨M, N, K,
      isDualSDPIneqFeasible_iff.mpr ⟨hM, hNH, hKH, by simp [hNtr], by simp [hKtr], hMN, hMK⟩, rfl⟩

end PrimalDualSDP

/-! ### Lemma 4: Equivalence with CPTN (subchannel) relaxation -/

section CPTNDefs

variable {A B : Type*} [Fintype B]

/-- Feasibility predicate for the relaxed CPTN primal SDP (`eq:r-SDP-Prime-alt`). -/
def IsCPTNPrimalSDPFeasible [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (p₁ p₂ : ℝ) (J₁ J₂ : Matrix (A × B) (A × B) ℂ) : Prop :=
  choiOp Φ = J₁ - J₂ ∧
  ((p₁ : ℂ) • (1 : Matrix A A ℂ) - Matrix.partialTraceRight J₁).PosSemidef ∧
  ((p₂ : ℂ) • (1 : Matrix A A ℂ) - Matrix.partialTraceRight J₂).PosSemidef ∧
  J₁.PosSemidef ∧ J₂.PosSemidef

theorem isCPTNPrimalSDPFeasible_iff [DecidableEq A] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {p₁ p₂ : ℝ} {J₁ J₂ : Matrix (A × B) (A × B) ℂ} :
    IsCPTNPrimalSDPFeasible Φ p₁ p₂ J₁ J₂ ↔
      choiOp Φ = J₁ - J₂ ∧
      ((p₁ : ℂ) • (1 : Matrix A A ℂ) - Matrix.partialTraceRight J₁).PosSemidef ∧
      ((p₂ : ℂ) • (1 : Matrix A A ℂ) - Matrix.partialTraceRight J₂).PosSemidef ∧
      J₁.PosSemidef ∧ J₂.PosSemidef := by rfl

/-- Objective value set for the CPTN-relaxed primal SDP (`eq:r-SDP-Prime-alt`). -/
def cptnPrimalSDPSet [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Set ℝ :=
  {r : ℝ | ∃ (p₁ p₂ : ℝ) (J₁ J₂ : Matrix (A × B) (A × B) ℂ),
    IsCPTNPrimalSDPFeasible Φ p₁ p₂ J₁ J₂ ∧ r = p₁ + p₂}

theorem primalSDPSet_subset_cptnPrimalSDPSet [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    primalSDPSet Φ ⊆ cptnPrimalSDPSet Φ := by
  rintro r ⟨p₁, p₂, J₁, J₂, hP, rfl⟩
  obtain ⟨hdiff, hpt₁, hpt₂, hJ₁, hJ₂⟩ := isPrimalSDPFeasible_iff.mp hP
  exact ⟨p₁, p₂, J₁, J₂, isCPTNPrimalSDPFeasible_iff.mpr
    ⟨hdiff, by rw [hpt₁, sub_self]; exact Matrix.PosSemidef.zero,
      by rw [hpt₂, sub_self]; exact Matrix.PosSemidef.zero, hJ₁, hJ₂⟩, rfl⟩

end CPTNDefs

section CPTNRelaxation

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Set of two-CPTN decomposition costs `η₁ + η₂` where `Φ = η₁ • O₁ - η₂ • O₂` with `η₁, η₂ ≥ 0`
and `O₁, O₂` CPTN (`eq:N2-sub`). -/
def twoCPTNChannelCostSet (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Set ℝ :=
  {r : ℝ | ∃ (η₁ η₂ : ℝ) (O₁ O₂ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
    0 ≤ η₁ ∧ 0 ≤ η₂ ∧ IsCPTN O₁ ∧ IsCPTN O₂ ∧
    Φ = (η₁ : ℂ) • O₁ - (η₂ : ℂ) • O₂ ∧ r = η₁ + η₂}

/-- Any feasible solution of the CPTN primal SDP (`eq:r-SDP-Prime-alt`) yields a feasible solution
of the CPTP primal SDP (`eq:r-SDP-Prime`) with identical objective `p₁ + p₂`. -/
theorem cptnPrimalSDPSet_eq_primalSDPSet [Nonempty A] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    cptnPrimalSDPSet Φ = primalSDPSet Φ := by
  classical
  have : Nonempty B := nonempty_codomain_of_isTP hΦ.isTP
  refine Set.Subset.antisymm ?_ (primalSDPSet_subset_cptnPrimalSDPSet Φ)
  rintro r ⟨p₁, p₂, J₁, J₂, hfeas, rfl⟩
  obtain ⟨hdiff, hle₁, hle₂, hJ₁, hJ₂⟩ := isCPTNPrimalSDPFeasible_iff.mp hfeas
  have hpt_diff : Matrix.partialTraceRight J₁ - Matrix.partialTraceRight J₂ =
      (1 : Matrix A A ℂ) := by
    have htp := (isTP_iff_choiOp_partialTraceRight Φ).mp hΦ.isTP
    rw [hdiff, sub_eq_add_neg, Matrix.partialTraceRight_add,
      show Matrix.partialTraceRight (-J₂) = -Matrix.partialTraceRight J₂ from by
        ext i j; simp [Matrix.partialTraceRight_apply],
      ← sub_eq_add_neg] at htp
    exact htp
  let Δ : Matrix A A ℂ :=
    (((p₁ + p₂) / 2 : ℝ) : ℂ) • (1 : Matrix A A ℂ) -
      ((1 / 2 : ℝ) : ℂ) • (Matrix.partialTraceRight J₁ + Matrix.partialTraceRight J₂)
  have hΔ_psd : Δ.PosSemidef := by
    have heq : Δ = (1 / 2 : ℝ) •
        (((p₁ : ℂ) • (1 : Matrix A A ℂ) - Matrix.partialTraceRight J₁) +
          ((p₂ : ℂ) • (1 : Matrix A A ℂ) - Matrix.partialTraceRight J₂)) := by
      ext i j; simp [Δ, Complex.real_smul]; ring
    rw [heq]
    exact (hle₁.add hle₂).smul (by norm_num)
  let dB : ℝ := Fintype.card B
  have hdB_pos : 0 < dB := Nat.cast_pos.mpr Fintype.card_pos
  let pad : Matrix (A × B) (A × B) ℂ := Δ ⊗ₖ (((dB⁻¹ : ℝ) : ℂ) • (1 : Matrix B B ℂ))
  have hpad_psd : pad.PosSemidef := by
    have hB_psd : (((dB⁻¹ : ℝ) : ℂ) • (1 : Matrix B B ℂ)).PosSemidef := by
      have hs : (((dB⁻¹ : ℝ) : ℂ) • (1 : Matrix B B ℂ)) = dB⁻¹ • (1 : Matrix B B ℂ) := by
        ext i j; simp [Complex.real_smul]
      rw [hs]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hdB_pos.le)
    exact hΔ_psd.kronecker hB_psd
  have hpad_pt : Matrix.partialTraceRight pad = Δ := by
    rw [Matrix.partialTraceRight_kronecker, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have h1 : ((dB⁻¹ : ℝ) : ℂ) * (Fintype.card B : ℂ) = 1 := by
      dsimp [dB]; push_cast; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [h1, one_smul]
  let J₁' : Matrix (A × B) (A × B) ℂ := J₁ + pad
  let J₂' : Matrix (A × B) (A × B) ℂ := J₂ + pad
  refine mem_primalSDPSet_iff.mpr ⟨(p₁ + p₂ + 1) / 2, (p₁ + p₂ - 1) / 2, J₁', J₂', ?_, by ring⟩
  rw [isPrimalSDPFeasible_iff]
  refine ⟨?_, ?_, ?_, hJ₁.add hpad_psd, hJ₂.add hpad_psd⟩
  · simp [J₁', J₂', hdiff]
  · rw [Matrix.partialTraceRight_add, hpad_pt]
    ext i j
    have hd := congrArg (fun M : Matrix A A ℂ ↦ M i j) hpt_diff
    simp only [Matrix.sub_apply] at hd
    simp only [Δ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    linear_combination (1 / 2 : ℂ) * hd
  · rw [Matrix.partialTraceRight_add, hpad_pt]
    ext i j
    have hd := congrArg (fun M : Matrix A A ℂ ↦ M i j) hpt_diff
    simp only [Matrix.sub_apply] at hd
    simp only [Δ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    linear_combination -(1 / 2 : ℂ) * hd

/-- CPTN SDP characterization (`eq:r-SDP-Prime-alt`): `γ(Φ) = inf (cptnPrimalSDPSet Φ)`. -/
theorem gamma_eq_sInf_cptnPrimalSDPSet [Nonempty A] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    gamma Φ = sInf (cptnPrimalSDPSet Φ) := by
  have : Nonempty B := nonempty_codomain_of_isTP hΦ.isTP
  rw [cptnPrimalSDPSet_eq_primalSDPSet hΦ, gamma_eq_sInf_primalSDPSet]

/-- Any CPTN primal SDP feasible solution upper-bounds `γ(Φ)`. -/
theorem gamma_le_of_isCPTNPrimalSDPFeasible [Nonempty A] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ)
    {p₁ p₂ : ℝ} {J₁ J₂ : Matrix (A × B) (A × B) ℂ}
    (hfeas : IsCPTNPrimalSDPFeasible Φ p₁ p₂ J₁ J₂) : gamma Φ ≤ p₁ + p₂ := by
  have : Nonempty B := nonempty_codomain_of_isTP hΦ.isTP
  have hmem : p₁ + p₂ ∈ primalSDPSet Φ := by
    rw [← cptnPrimalSDPSet_eq_primalSDPSet hΦ]
    exact ⟨p₁, p₂, J₁, J₂, hfeas, rfl⟩
  rw [primalSDPSet_eq_twoChannelCostSet, twoChannelCostSet_eq_quasiprobCostSet] at hmem
  exact gamma_le_of_mem hmem

/-- **Lemma 4** (`lem:N2-sub`, exponentiated form): relaxing CPTP to CPTN maps does not change
`γ(Φ)`. -/
theorem gamma_eq_sInf_twoCPTNChannelCostSet [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    gamma Φ = sInf (twoCPTNChannelCostSet Φ) := by
  classical
  have : Nonempty B := nonempty_codomain_of_isTP hΦ.isTP
  have hsub1 : twoChannelCostSet Φ ⊆ twoCPTNChannelCostSet Φ := by
    rintro r ⟨η₁, η₂, O₁, O₂, hη₁, hη₂, hO₁, hO₂, hdecomp, rfl⟩
    exact ⟨η₁, η₂, O₁, O₂, hη₁, hη₂, hO₁.isCPTN, hO₂.isCPTN, hdecomp, rfl⟩
  have hsub2 : twoCPTNChannelCostSet Φ ⊆ cptnPrimalSDPSet Φ := by
    rintro r ⟨η₁, η₂, O₁, O₂, hη₁, hη₂, hO₁, hO₂, hdecomp, rfl⟩
    have hc₁ := (isCPTN_iff_choiOp O₁).mp hO₁
    have hc₂ := (isCPTN_iff_choiOp O₂).mp hO₂
    refine ⟨η₁, η₂, (η₁ : ℂ) • choiOp O₁, (η₂ : ℂ) • choiOp O₂, ?_, rfl⟩
    rw [isCPTNPrimalSDPFeasible_iff]
    refine ⟨by rw [hdecomp, choiOp_sub, choiOp_smul, choiOp_smul], ?_, ?_, ?_, ?_⟩
    · have hs : (η₁ : ℂ) • (1 : Matrix A A ℂ) - Matrix.partialTraceRight ((η₁ : ℂ) • choiOp O₁) =
          η₁ • (1 - Matrix.partialTraceRight (choiOp O₁)) := by
        rw [Matrix.partialTraceRight_smul, ← smul_sub]; ext i j; simp [Complex.real_smul]
      rw [hs]; exact hc₁.2.smul hη₁
    · have hs : (η₂ : ℂ) • (1 : Matrix A A ℂ) - Matrix.partialTraceRight ((η₂ : ℂ) • choiOp O₂) =
          η₂ • (1 - Matrix.partialTraceRight (choiOp O₂)) := by
        rw [Matrix.partialTraceRight_smul, ← smul_sub]; ext i j; simp [Complex.real_smul]
      rw [hs]; exact hc₂.2.smul hη₂
    · have hs : (η₁ : ℂ) • choiOp O₁ = η₁ • choiOp O₁ := by ext i j; simp [Complex.real_smul]
      rw [hs]; exact hc₁.1.smul hη₁
    · have hs : (η₂ : ℂ) • choiOp O₂ = η₂ • choiOp O₂ := by ext i j; simp [Complex.real_smul]
      rw [hs]; exact hc₂.1.smul hη₂
  have heq : twoCPTNChannelCostSet Φ = twoChannelCostSet Φ :=
    Set.Subset.antisymm
      (hsub2.trans (by rw [cptnPrimalSDPSet_eq_primalSDPSet hΦ, primalSDPSet_eq_twoChannelCostSet]))
      hsub1
  rw [heq, gamma_eq_sInf_twoChannelCostSet]

/-- **Lemma 4** (`lem:N2-sub`, `eq:N2-sub`):
`ν(Φ) = log₂ min { η₁ + η₂ | Φ = η₁ O₁ - η₂ O₂, ηᵢ ≥ 0, Oᵢ CPTN }`. -/
theorem nu_eq_logb_sInf_twoCPTNChannelCostSet [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    nu Φ = Real.logb 2 (sInf (twoCPTNChannelCostSet Φ)) := by
  rw [nu_def, gamma_eq_sInf_twoCPTNChannelCostSet hΦ]

end CPTNRelaxation

end Papers.arxiv_2012_10959
