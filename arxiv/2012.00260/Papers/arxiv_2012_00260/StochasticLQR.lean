module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammad M. Baharloo, Jalal Arabneydi, and
Amir G. Aghdam, "Near-Optimal Control Strategy in Leader-Follower Networks: A Case Study for
Linear Quadratic Mean-Field Teams", arXiv:2012.00260 (v1), https://arxiv.org/abs/2012.00260.
Original paper copyright (c) 2020 Mohammad M. Baharloo, Jalal Arabneydi, and Amir G. Aghdam,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Probability.StrongLaw

import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Stochastic Linear-Quadratic Dynamic Programming and Lyapunov Trace Identities

Stochastic linear-quadratic control foundations, empirical mean moment scaling, almost-sure strong
law convergence, backward time-varying Lyapunov recursions, and finite-horizon completion of
squares for `arXiv:2012.00260v1` (*Near-Optimal Control Strategy in Leader-Follower Networks: A
Case Study for Linear Quadratic Mean-Field Teams*):

1. **Bilinear $L^2$ integrability, uncorrelated orthogonality, and ensemble $L^2$ closure**:
   integrability of $X(\omega)^\top M Y(\omega)$ for coordinatewise $L^2(P)$ random vectors,
   vanishing cross-expectation under `ProbabilityTheory.IsVecUncorrelated` or independence when
   $\mathbb{E}[Y] = 0$, and coordinatewise $L^2(P)$ preservation under
   `ProbabilityTheory.ensembleMean` (reusing `ProbabilityTheory.memLp_mulVec`,
   `ProbabilityTheory.vecMean`, `ProbabilityTheory.vecCov`, and `ProbabilityTheory.ensembleMean`
   from `PaperLib.Probability.LinearQuadraticGaussian.Basic`).
2. **Empirical mean covariance scaling and almost-sure strong law**: $n^{-1}$ covariance scaling
   $\mathrm{Cov}(\bar{X}) = n^{-1}\Sigma$ for pairwise uncorrelated or independent ensembles, and
   almost-sure convergence $\bar{X}_n \to \mathbb{E}[X_0]$ via Etemadi's vector-valued strong law
   of large numbers.
3. **Restricted-horizon positivity of `lqrCostToGoTV` and backward Lyapunov recursion**:
   positive semidefiniteness and symmetry of `ProbabilityTheory.lqrCostToGoTV` assuming stage
   hypotheses only on `Finset.Icc t T` (leaving index `0` unconstrained when $t \ge 1$), together
   with the backward time-varying Lyapunov recursion `ProbabilityTheory.lyapunovBackwardTV`.
4. **Finite-horizon stochastic Lyapunov trace and LQR completion-of-squares engines**: exact
   trace evaluation of $\mathbb{E}[\sum_{t=1}^T \xi_t^\top Q_t \xi_t]$ along zero-mean linear
   stochastic dynamics and exact finite-horizon stochastic Bellman completion of squares on
   `Finset.Icc 1 T`.

## Main declarations

- `Papers.arxiv_2012_00260.integrable_dotProduct_mulVec`,
  `Papers.arxiv_2012_00260.integral_dotProduct_mulVec_eq_zero_of_isVecUncorrelated`,
  `Papers.arxiv_2012_00260.integral_dotProduct_mulVec_eq_zero_of_indepFun`,
  `Papers.arxiv_2012_00260.memLp_ensembleMean` (alongside re-exported
  `ProbabilityTheory.memLp_mulVec`).
- `Papers.arxiv_2012_00260.vecCov_ensembleMean_eq_smul`,
  `Papers.arxiv_2012_00260.vecCov_ensembleMean_of_indep`,
  `Papers.arxiv_2012_00260.strong_law_ae_ensembleMean`.
- `Papers.arxiv_2012_00260.posSemidef_lqrCostToGoTV_of_Icc`,
  `Papers.arxiv_2012_00260.isSymm_lqrCostToGoTV_of_Icc`.
- `Papers.arxiv_2012_00260.lyapunovBackwardTV`,
  `Papers.arxiv_2012_00260.lyapunovBackwardTV_def`,
  `Papers.arxiv_2012_00260.lyapunovBackwardTV_of_ge`,
  `Papers.arxiv_2012_00260.lyapunovBackwardTV_self`,
  `Papers.arxiv_2012_00260.lyapunovBackwardTV_of_lt`,
  `Papers.arxiv_2012_00260.isSymm_lyapunovBackwardTV_of_Icc`,
  `Papers.arxiv_2012_00260.posSemidef_lyapunovBackwardTV_of_Icc`.
- `Papers.arxiv_2012_00260.memLp_of_linear_step_Icc`,
  `Papers.arxiv_2012_00260.vecMean_eq_zero_of_linear_step_Icc`,
  `Papers.arxiv_2012_00260.stochastic_lyapunov_trace`,
  `Papers.arxiv_2012_00260.stochastic_lqr_completion_of_squares`.

## Source correspondence

In `arXiv:2012.00260v1` (`Finalextended.tex`):
- Section III, Lemma 3 cross-term vanishing (`eq:proof_sentence4`):
  `integrable_dotProduct_mulVec`, `integral_dotProduct_mulVec_eq_zero_of_isVecUncorrelated`,
  `integral_dotProduct_mulVec_eq_zero_of_indepFun`.
- Section III, Riccati equations (`eq:Riccati-1`, `eq:Riccati-2`) and centralized finite-horizon
  optimality on $\{1, \dots, T\}$: `posSemidef_lqrCostToGoTV_of_Icc`,
  `isSymm_lqrCostToGoTV_of_Icc`, `stochastic_lqr_completion_of_squares`.
- Section III, Theorem 1 (`eq: delta J`, `eq:lyapunov`): `lyapunovBackwardTV`,
  `memLp_of_linear_step_Icc`, `vecMean_eq_zero_of_linear_step_Icc`, `stochastic_lyapunov_trace`.
- Section III, Theorem 2 (`eq:proof2`): `memLp_ensembleMean`, `vecCov_ensembleMean_eq_smul`,
  `vecCov_ensembleMean_of_indep`.
- Section III, Corollary 1 (mean-field consensus limit): `strong_law_ae_ensembleMean`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2012_00260

open ProbabilityTheory

/-! ### Section 1: Bilinear $L^2$ integrability, uncorrelated orthogonality, and ensemble moments -/

section BilinearMomentsAndEnsemble

open MeasureTheory

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

/-- Bilinear inner products $\omega \mapsto X(\omega) \cdot (M Y(\omega))$ of coordinatewise
$L^2(P)$ random vectors over finite index types are $P$-integrable. -/
theorem integrable_dotProduct_mulVec [Fintype ι] [Fintype κ] {P : Measure Ω}
    (M : Matrix ι κ ℝ) {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    Integrable (fun ω ↦ X ω ⬝ᵥ (M *ᵥ Y ω)) P := by
  have hpt : (fun ω ↦ X ω ⬝ᵥ (M *ᵥ Y ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : κ, M i j * (X ω i * Y ω j) := by
    funext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      ((hX i).integrable_mul (hY j)).const_mul (M i j)

/-- On a probability space, if $X$ and $Y$ are coordinatewise $L^2(P)$, uncorrelated, and
$\mathbb{E}_P[Y] = 0$, then $\mathbb{E}_P[X \cdot (M Y)] = 0$ for every matrix $M$. -/
theorem integral_dotProduct_mulVec_eq_zero_of_isVecUncorrelated [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : Matrix ι κ ℝ)
    {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (hUncorr : IsVecUncorrelated P X Y) (hMeanY : vecMean P Y = 0) :
    ∫ ω, X ω ⬝ᵥ (M *ᵥ Y ω) ∂P = 0 := by
  have hint : ∀ i j, Integrable (fun ω ↦ M i j * (X ω i * Y ω j)) P :=
    fun i j ↦ ((hX i).integrable_mul (hY j)).const_mul (M i j)
  have hpt : (fun ω ↦ X ω ⬝ᵥ (M *ᵥ Y ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : κ, M i j * (X ω i * Y ω j) := by
    funext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hYj : ∫ ω, Y ω j ∂P = 0 := by
    simpa only [vecMean_apply, Pi.zero_apply] using congrFun hMeanY j
  have hcov : cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; P] = 0 :=
    (isVecUncorrelated_iff P X Y).mp hUncorr i j
  have hsub := covariance_eq_sub (hX i) (hY j)
  simp only [Pi.mul_apply, hcov, hYj, mul_zero, sub_zero] at hsub
  rw [integral_const_mul, ← hsub, mul_zero]

/-- On a probability space, if $X$ and $Y$ are independent coordinatewise $L^2(P)$ random vectors
with $\mathbb{E}_P[Y] = 0$, then $\mathbb{E}_P[X \cdot (M Y)] = 0$ for every matrix $M$. -/
theorem integral_dotProduct_mulVec_eq_zero_of_indepFun [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : Matrix ι κ ℝ)
    {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (hIndep : X ⟂ᵢ[P] Y) (hMeanY : vecMean P Y = 0) :
    ∫ ω, X ω ⬝ᵥ (M *ᵥ Y ω) ∂P = 0 :=
  integral_dotProduct_mulVec_eq_zero_of_isVecUncorrelated M hX hY
    (hIndep.isVecUncorrelated hX hY) hMeanY

/-- Empirical ensemble averaging `ensembleMean` preserves coordinatewise $L^2(P)$ membership. -/
theorem memLp_ensembleMean {n : ℕ} {P : Measure Ω} {X : Fin n → Ω → ι → ℝ}
    (hX : ∀ k i, MemLp (fun ω ↦ X k ω i) 2 P) (i : ι) :
    MemLp (fun ω ↦ ensembleMean (fun k ↦ X k ω) i) 2 P := by
  simp only [ensembleMean_apply]
  exact (memLp_finsetSum Finset.univ fun k _ ↦ hX k i).const_mul (n : ℝ)⁻¹

/-- Inverse-population covariance scaling $\mathrm{Cov}_P(\bar{X}) = n^{-1}\Omega_m$ for $n > 0$
pairwise uncorrelated coordinatewise $L^2(P)$ vectors sharing common covariance $\Omega_m$. -/
theorem vecCov_ensembleMean_eq_smul {n : ℕ} (hn : 0 < n) {P : Measure Ω} [IsFiniteMeasure P]
    {X : Fin n → Ω → ι → ℝ} {Ωm : Matrix ι ι ℝ}
    (hLp : ∀ k i, MemLp (fun ω ↦ X k ω i) 2 P)
    (hCov : ∀ k, vecCov P (X k) = Ωm)
    (hUncorr : Pairwise fun k l ↦ IsVecUncorrelated P (X k) (X l)) :
    vecCov P (fun ω ↦ ensembleMean (fun k ↦ X k ω)) = (n : ℝ)⁻¹ • Ωm := by
  have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i j
  simp only [vecCov_apply, ensembleMean_apply, Matrix.smul_apply, smul_eq_mul]
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sum_fun_sum (fun k ↦ hLp k i) (fun l ↦ hLp l j)]
  have hterm : ∀ k : Fin n,
      (∑ l : Fin n, cov[fun ω ↦ X k ω i, fun ω ↦ X l ω j; P]) = Ωm i j := by
    intro k
    rw [Finset.sum_eq_single k]
    · simpa only [vecCov_apply] using congrFun (congrFun (hCov k) i) j
    · intro l _ hlk
      exact (isVecUncorrelated_iff P (X k) (X l)).mp (hUncorr hlk.symm) i j
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc ((n : ℝ)⁻¹) (n : ℝ) (Ωm i j), inv_mul_cancel₀ hnNe, one_mul]

/-- Inverse-population covariance scaling $\mathrm{Cov}_P(\bar{X}) = n^{-1}\Omega_m$ for $n > 0$
pairwise independent coordinatewise $L^2(P)$ vectors sharing common covariance $\Omega_m$. -/
theorem vecCov_ensembleMean_of_indep {n : ℕ} (hn : 0 < n) {P : Measure Ω} [IsFiniteMeasure P]
    {X : Fin n → Ω → ι → ℝ} {Ωm : Matrix ι ι ℝ}
    (hLp : ∀ k i, MemLp (fun ω ↦ X k ω i) 2 P)
    (hCov : ∀ k, vecCov P (X k) = Ωm)
    (hIndep : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    vecCov P (fun ω ↦ ensembleMean (fun k ↦ X k ω)) = (n : ℝ)⁻¹ • Ωm :=
  vecCov_ensembleMean_eq_smul hn hLp hCov fun _ _ hkl ↦
    (hIndep hkl).isVecUncorrelated (hLp _) (hLp _)

/-- Almost-sure strong law of large numbers for empirical ensemble means: if
$(X_k)_{k \in \mathbb{N}}$ are pairwise independent, identically distributed, coordinatewise
$P$-integrable random vectors on a probability space over a finite index type $\iota$, then
`ensembleMean (fun k : Fin n ↦ X k.1 ω)` converges $P$-almost surely to `vecMean P (X 0)`. -/
theorem strong_law_ae_ensembleMean [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ι → ℝ) (hInt : ∀ i : ι, Integrable (fun ω ↦ X 0 ω i) P)
    (hIndep : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l)
    (hIdent : ∀ k, IdentDistrib (X k) (X 0) P P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ ensembleMean (fun k : Fin n ↦ X k.1 ω))
      Filter.atTop (nhds (vecMean P (X 0))) := by
  cases nonempty_fintype ι
  have hInt0 : Integrable (X 0) P := integrable_pi_iff.mpr hInt
  have hIntAll : ∀ k, Integrable (X k) P := fun k ↦ (hIdent k).integrable_iff.mpr hInt0
  let Y : ℕ → Ω → ι → ℝ := fun k ↦ (hIntAll k).1.mk (X k)
  have hAE : ∀ᵐ ω ∂P, ∀ k, X k ω = Y k ω :=
    ae_all_iff.mpr fun k ↦ (hIntAll k).1.ae_eq_mk
  have hYInt : Integrable (Y 0) P := hInt0.congr (hIntAll 0).1.ae_eq_mk
  have hSLLN := strong_law_ae_of_measurable Y hYInt (hIntAll 0).1.stronglyMeasurable_mk
    (fun k l hkl ↦ (hIndep hkl).congr (hIntAll k).1.ae_eq_mk (hIntAll l).1.ae_eq_mk)
    (fun k ↦ ((hIntAll k).1.identDistrib_mk.symm.trans (hIdent k)).trans
      (hIntAll 0).1.identDistrib_mk)
  have hMean : ∫ ω, Y 0 ω ∂P = vecMean P (X 0) := by
    rw [← integral_congr_ae (hIntAll 0).1.ae_eq_mk, vecMean_def]
    exact funext fun i ↦ eval_integral hInt i
  filter_upwards [hAE, hSLLN] with ω hω₁ hω₂
  rw [hMean] at hω₂
  refine hω₂.congr fun n ↦ ?_
  ext i
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ensembleMean_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ Y k ω i) n]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ (congrFun (hω₁ k.1) i).symm)

end BilinearMomentsAndEnsemble

/-! ### Section 2: Restricted-horizon `lqrCostToGoTV` properties and `lyapunovBackwardTV` -/

section BackwardRecursions

variable {ι κ : Type*}

private lemma posSemidef_transpose_mul_mul_self [Finite ι] [Fintype κ] (M : Matrix κ ι ℝ)
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma isSymm_transpose_mul_mul_self [Fintype κ] (M : Matrix κ ι ℝ)
    {S : Matrix κ κ ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `lqrCostToGoTV A B Q R 0 (T + 1) t` assuming stage semidefiniteness
and control positive definiteness only on the active interval `Finset.Icc t T`. -/
theorem posSemidef_lqrCostToGoTV_of_Icc [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ℕ → Matrix ι ι ℝ) (B : ℕ → Matrix ι κ ℝ)
    {Q : ℕ → Matrix ι ι ℝ} {R : ℕ → Matrix κ κ ℝ} {T t : ℕ}
    (hQ : ∀ s ∈ Finset.Icc t T, (Q s).PosSemidef)
    (hR : ∀ s ∈ Finset.Icc t T, (R s).PosDef) :
    (lqrCostToGoTV A B Q R 0 (T + 1) t).PosSemidef := by
  suffices ∀ d s, T + 1 - s = d → t ≤ s → (lqrCostToGoTV A B Q R 0 (T + 1) s).PosSemidef from
    this (T + 1 - t) t rfl le_rfl
  intro d
  induction d with
  | zero =>
    intro s hs _
    rw [lqrCostToGoTV_of_ge A B Q R 0 (Nat.sub_eq_zero_iff_le.mp hs)]
    exact Matrix.PosSemidef.zero
  | succ d ih =>
    intro s hs hts
    have hsLt : s < T + 1 := by omega
    have hsMem : s ∈ Finset.Icc t T := Finset.mem_Icc.mpr ⟨hts, by omega⟩
    rw [lqrCostToGoTV_of_lt A B Q R 0 hsLt]
    exact Matrix.posSemidef_riccatiStep (A s) (B s) (hQ s hsMem) (hR s hsMem)
      (ih (s + 1) (by omega) (by omega))

/-- Symmetry of `lqrCostToGoTV A B Q R 0 (T + 1) t` assuming stage symmetry of `Q` and `R` only on
the active interval `Finset.Icc t T`. -/
theorem isSymm_lqrCostToGoTV_of_Icc [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ℕ → Matrix ι ι ℝ) (B : ℕ → Matrix ι κ ℝ)
    {Q : ℕ → Matrix ι ι ℝ} {R : ℕ → Matrix κ κ ℝ} {T t : ℕ}
    (hQ : ∀ s ∈ Finset.Icc t T, (Q s).IsSymm)
    (hR : ∀ s ∈ Finset.Icc t T, (R s).IsSymm) :
    (lqrCostToGoTV A B Q R 0 (T + 1) t).IsSymm := by
  suffices ∀ d s, T + 1 - s = d → t ≤ s → (lqrCostToGoTV A B Q R 0 (T + 1) s).IsSymm from
    this (T + 1 - t) t rfl le_rfl
  intro d
  induction d with
  | zero =>
    intro s hs _
    rw [lqrCostToGoTV_of_ge A B Q R 0 (Nat.sub_eq_zero_iff_le.mp hs)]
    exact Matrix.isSymm_zero
  | succ d ih =>
    intro s hs hts
    have hsLt : s < T + 1 := by omega
    have hsMem : s ∈ Finset.Icc t T := Finset.mem_Icc.mpr ⟨hts, by omega⟩
    rw [lqrCostToGoTV_of_lt A B Q R 0 hsLt]
    exact Matrix.isSymm_riccatiStep (A s) (B s) (hQ s hsMem) (hR s hsMem)
      (ih (s + 1) (by omega) (by omega))

/-- Backward time-varying discrete Lyapunov recursion: equals `Q T` for $t \ge T$ and
$A_t^\top M_{t+1} A_t + Q_t$ for $t < T$. -/
noncomputable def lyapunovBackwardTV [Fintype ι] (A Q : ℕ → Matrix ι ι ℝ) (T t : ℕ) :
    Matrix ι ι ℝ :=
  if _ : t < T then (A t)ᵀ * lyapunovBackwardTV A Q T (t + 1) * A t + Q t else Q T
termination_by T - t

/-- Definitional piecewise formula for `lyapunovBackwardTV`. -/
theorem lyapunovBackwardTV_def [Fintype ι] (A Q : ℕ → Matrix ι ι ℝ) (T t : ℕ) :
    lyapunovBackwardTV A Q T t =
      if t < T then (A t)ᵀ * lyapunovBackwardTV A Q T (t + 1) * A t + Q t else Q T := by
  rw [lyapunovBackwardTV]; split_ifs <;> rfl

/-- Boundary evaluation of `lyapunovBackwardTV` at any time $t \ge T$. -/
theorem lyapunovBackwardTV_of_ge [Fintype ι] (A Q : ℕ → Matrix ι ι ℝ) {T t : ℕ} (ht : T ≤ t) :
    lyapunovBackwardTV A Q T t = Q T := by
  rw [lyapunovBackwardTV_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr ht)

/-- Terminal evaluation `lyapunovBackwardTV A Q T T = Q T`. -/
@[simp, grind =]
theorem lyapunovBackwardTV_self [Fintype ι] (A Q : ℕ → Matrix ι ι ℝ) (T : ℕ) :
    lyapunovBackwardTV A Q T T = Q T :=
  lyapunovBackwardTV_of_ge A Q le_rfl

/-- One-step backward Lyapunov recursion for $t < T$. -/
theorem lyapunovBackwardTV_of_lt [Fintype ι] (A Q : ℕ → Matrix ι ι ℝ) {T t : ℕ} (ht : t < T) :
    lyapunovBackwardTV A Q T t = (A t)ᵀ * lyapunovBackwardTV A Q T (t + 1) * A t + Q t := by
  rw [lyapunovBackwardTV_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Symmetry of `lyapunovBackwardTV A Q T t` for $t \le T$ when `Q s` is symmetric for every
$s \in [t, T]$. -/
theorem isSymm_lyapunovBackwardTV_of_Icc [Fintype ι] (A : ℕ → Matrix ι ι ℝ)
    {Q : ℕ → Matrix ι ι ℝ} {T t : ℕ} (ht : t ≤ T)
    (hQ : ∀ s ∈ Finset.Icc t T, (Q s).IsSymm) :
    (lyapunovBackwardTV A Q T t).IsSymm := by
  suffices ∀ d s, T - s = d → t ≤ s → s ≤ T → (lyapunovBackwardTV A Q T s).IsSymm from
    this (T - t) t rfl le_rfl ht
  intro d
  induction d with
  | zero =>
    intro s hs hts hsT
    have hEq : s = T := le_antisymm hsT (Nat.sub_eq_zero_iff_le.mp hs)
    subst hEq
    rw [lyapunovBackwardTV_self]
    exact hQ s (Finset.mem_Icc.mpr ⟨hts, le_rfl⟩)
  | succ d ih =>
    intro s hs hts hsT
    have hsLt : s < T := by omega
    rw [lyapunovBackwardTV_of_lt A Q hsLt]
    exact (isSymm_transpose_mul_mul_self (A s)
      (ih (s + 1) (by omega) (by omega) (by omega))).add
      (hQ s (Finset.mem_Icc.mpr ⟨hts, hsT⟩))

/-- Positive semidefiniteness of `lyapunovBackwardTV A Q T t` for $t \le T$ when `Q s` is positive
semidefinite for every $s \in [t, T]$. -/
theorem posSemidef_lyapunovBackwardTV_of_Icc [Fintype ι] (A : ℕ → Matrix ι ι ℝ)
    {Q : ℕ → Matrix ι ι ℝ} {T t : ℕ} (ht : t ≤ T)
    (hQ : ∀ s ∈ Finset.Icc t T, (Q s).PosSemidef) :
    (lyapunovBackwardTV A Q T t).PosSemidef := by
  suffices ∀ d s, T - s = d → t ≤ s → s ≤ T → (lyapunovBackwardTV A Q T s).PosSemidef from
    this (T - t) t rfl le_rfl ht
  intro d
  induction d with
  | zero =>
    intro s hs hts hsT
    have hEq : s = T := le_antisymm hsT (Nat.sub_eq_zero_iff_le.mp hs)
    subst hEq
    rw [lyapunovBackwardTV_self]
    exact hQ s (Finset.mem_Icc.mpr ⟨hts, le_rfl⟩)
  | succ d ih =>
    intro s hs hts hsT
    have hsLt : s < T := by omega
    rw [lyapunovBackwardTV_of_lt A Q hsLt]
    exact (posSemidef_transpose_mul_mul_self (A s)
      (ih (s + 1) (by omega) (by omega) (by omega))).add
      (hQ s (Finset.mem_Icc.mpr ⟨hts, hsT⟩))

end BackwardRecursions

/-! ### Section 3: Stochastic Lyapunov trace identity and LQR completion of squares -/

section StochasticLyapunovAndLQR

open MeasureTheory

private lemma sum_Icc_sub_succ (v : ℕ → ℝ) (K : ℕ) :
    ∑ t ∈ Finset.Icc 1 K, (v t - v (t + 1)) = v 1 - v (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), ih]
    ring

private lemma dotProduct_transpose_mul_mul_mulVec_real {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Aᵀ * S * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (S *ᵥ (A *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Aᵀ (S *ᵥ (A *ᵥ x)), Matrix.vecMul_transpose]

private lemma integral_dotProduct_mulVec_eq_trace_of_vecMean_zero {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : Matrix ι ι ℝ) {X : Ω → ι → ℝ} (hLp : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hMean : vecMean P X = 0) :
    ∫ ω, X ω ⬝ᵥ (M *ᵥ X ω) ∂P = (vecCov P X * M).trace := by
  rw [integral_dotProduct_mulVec_eq_trace_add M hLp, hMean, Matrix.mulVec_zero, dotProduct_zero,
    add_zero, Matrix.trace_mul_comm]

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

/-- Forward propagation of coordinatewise $L^2(P)$ integrability along a linear stochastic
recursion $\xi_{t+1} = A_t \xi_t + \nu_t$ on `Finset.Icc 1 T`. -/
theorem memLp_of_linear_step_Icc {T t : ℕ} [Fintype ι] {P : Measure Ω}
    (A : ℕ → Matrix ι ι ℝ) {ξ ν : ℕ → Ω → ι → ℝ}
    (hStep : ∀ s ∈ Finset.Icc 1 (T - 1), ∀ ω, ξ (s + 1) ω = A s *ᵥ ξ s ω + ν s ω)
    (hLpξ1 : ∀ i, MemLp (fun ω ↦ ξ 1 ω i) 2 P)
    (hLpν : ∀ s ∈ Finset.Icc 1 (T - 1), ∀ i, MemLp (fun ω ↦ ν s ω i) 2 P)
    (ht : t ∈ Finset.Icc 1 T) (i : ι) :
    MemLp (fun ω ↦ ξ t ω i) 2 P := by
  revert i ht
  induction t with
  | zero =>
    intro ht
    exact absurd (Finset.mem_Icc.mp ht).1 (by omega)
  | succ s ih =>
    intro ht i
    rcases eq_or_ne s 0 with rfl | hs0
    · exact hLpξ1 i
    · have hsT : s + 1 ≤ T := (Finset.mem_Icc.mp ht).2
      have hsSub : s ∈ Finset.Icc 1 (T - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsIcc : s ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hEq : (fun ω ↦ ξ (s + 1) ω i) = fun ω ↦ (A s *ᵥ ξ s ω) i + ν s ω i :=
        funext fun ω ↦ congrFun (hStep s hsSub ω) i
      rw [hEq]
      exact (memLp_mulVec (A s) (ih hsIcc) i).add (hLpν s hsSub i)

/-- Forward propagation of zero expectation $\mathbb{E}_P[\xi_t] = 0$ along a linear stochastic
recursion $\xi_{t+1} = A_t \xi_t + \nu_t$ on `Finset.Icc 1 T` when $\mathbb{E}_P[\xi_1] = 0$ and
each disturbance $\nu_s$ has zero mean. -/
theorem vecMean_eq_zero_of_linear_step_Icc {T t : ℕ} [Fintype ι] {P : Measure Ω}
    [IsFiniteMeasure P] (A : ℕ → Matrix ι ι ℝ) {ξ ν : ℕ → Ω → ι → ℝ}
    (hStep : ∀ s ∈ Finset.Icc 1 (T - 1), ∀ ω, ξ (s + 1) ω = A s *ᵥ ξ s ω + ν s ω)
    (hLpξ1 : ∀ i, MemLp (fun ω ↦ ξ 1 ω i) 2 P) (hMeanξ1 : vecMean P (ξ 1) = 0)
    (hLpν : ∀ s ∈ Finset.Icc 1 (T - 1), ∀ i, MemLp (fun ω ↦ ν s ω i) 2 P)
    (hMeanν : ∀ s ∈ Finset.Icc 1 (T - 1), vecMean P (ν s) = 0)
    (ht : t ∈ Finset.Icc 1 T) :
    vecMean P (ξ t) = 0 := by
  revert ht
  induction t with
  | zero =>
    intro ht
    exact absurd (Finset.mem_Icc.mp ht).1 (by omega)
  | succ s ih =>
    intro ht
    rcases eq_or_ne s 0 with rfl | hs0
    · exact hMeanξ1
    · have hsT : s + 1 ≤ T := (Finset.mem_Icc.mp ht).2
      have hsSub : s ∈ Finset.Icc 1 (T - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsIcc : s ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hLpξs : ∀ i, MemLp (fun ω ↦ ξ s ω i) 2 P :=
        memLp_of_linear_step_Icc A hStep hLpξ1 hLpν hsIcc
      have hEq : ξ (s + 1) = fun ω ↦ A s *ᵥ ξ s ω + ν s ω := funext (hStep s hsSub)
      rw [hEq, vecMean_add (fun i ↦ (memLp_mulVec (A s) hLpξs i).integrable one_le_two)
        (fun i ↦ (hLpν s hsSub i).integrable one_le_two),
        vecMean_mulVec (A s) (fun i ↦ (hLpξs i).integrable one_le_two),
        ih hsIcc, hMeanν s hsSub, Matrix.mulVec_zero, add_zero]

/-- **Time-varying autonomous stochastic Lyapunov trace identity**: along a zero-mean linear
stochastic recursion $\xi_{t+1} = A_t \xi_t + \nu_t$ on $\{1, \dots, T\}$ ($T \ge 1$) with
pairwise state-noise uncorrelatedness $\mathrm{Cov}(\xi_t, \nu_t) = 0$ and symmetric stage weights
$Q_t$, the expected cumulative quadratic cost equals
$\mathrm{tr}(\mathrm{Cov}(\xi_1) M_1) + \sum_{t=1}^{T-1} \mathrm{tr}(\mathrm{Cov}(\nu_t) M_{t+1})$
where $M_t$ solves `lyapunovBackwardTV A Q T t`. -/
theorem stochastic_lyapunov_trace {T : ℕ} (hT : 1 ≤ T) [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] (A Q : ℕ → Matrix ι ι ℝ) {ξ ν : ℕ → Ω → ι → ℝ}
    (hSymmQ : ∀ t ∈ Finset.Icc 1 T, (Q t).IsSymm)
    (hStep : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ ω, ξ (t + 1) ω = A t *ᵥ ξ t ω + ν t ω)
    (hLpξ1 : ∀ i, MemLp (fun ω ↦ ξ 1 ω i) 2 P) (hMeanξ1 : vecMean P (ξ 1) = 0)
    (hLpν : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ i, MemLp (fun ω ↦ ν t ω i) 2 P)
    (hMeanν : ∀ t ∈ Finset.Icc 1 (T - 1), vecMean P (ν t) = 0)
    (hUncorr : ∀ t ∈ Finset.Icc 1 (T - 1), IsVecUncorrelated P (ξ t) (ν t)) :
    ∫ ω, (∑ t ∈ Finset.Icc 1 T, ξ t ω ⬝ᵥ (Q t *ᵥ ξ t ω)) ∂P =
      (vecCov P (ξ 1) * lyapunovBackwardTV A Q T 1).trace +
        ∑ t ∈ Finset.Icc 1 (T - 1),
          (vecCov P (ν t) * lyapunovBackwardTV A Q T (t + 1)).trace := by
  let M : ℕ → Matrix ι ι ℝ := lyapunovBackwardTV A Q T
  let V : ℕ → ℝ := fun t ↦ ∫ ω, ξ t ω ⬝ᵥ (M t *ᵥ ξ t ω) ∂P
  have hLpξ : ∀ t ∈ Finset.Icc 1 T, ∀ i, MemLp (fun ω ↦ ξ t ω i) 2 P :=
    fun t ht ↦ memLp_of_linear_step_Icc A hStep hLpξ1 hLpν ht
  rw [integral_finsetSum (Finset.Icc 1 T) fun t ht ↦
    integrable_dotProduct_mulVec (Q t) (hLpξ t ht) (hLpξ t ht)]
  have hStepEq : ∀ t ∈ Finset.Icc 1 (T - 1),
      (∫ ω, ξ t ω ⬝ᵥ (Q t *ᵥ ξ t ω) ∂P) =
        (V t - V (t + 1)) + (vecCov P (ν t) * M (t + 1)).trace := by
    intro t ht
    have htLt : t < T := by
      have := (Finset.mem_Icc.mp ht).2
      omega
    have htIcc : t ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, htLt.le⟩
    have hSymmM : (M (t + 1)).IsSymm :=
      isSymm_lyapunovBackwardTV_of_Icc A (by omega : t + 1 ≤ T) fun s hs ↦
        hSymmQ s (Finset.mem_Icc.mpr
          ⟨le_trans (by omega : 1 ≤ t + 1) (Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2⟩)
    have hNext : V (t + 1) =
        (∫ ω, (A t *ᵥ ξ t ω) ⬝ᵥ (M (t + 1) *ᵥ (A t *ᵥ ξ t ω)) ∂P) +
          (vecCov P (ν t) * M (t + 1)).trace := by
      have hpt : (fun ω ↦ ξ (t + 1) ω ⬝ᵥ (M (t + 1) *ᵥ ξ (t + 1) ω)) =
          fun ω ↦ ((A t *ᵥ ξ t ω) ⬝ᵥ (M (t + 1) *ᵥ (A t *ᵥ ξ t ω)) +
            ν t ω ⬝ᵥ (M (t + 1) *ᵥ ν t ω)) +
              2 * (ξ t ω ⬝ᵥ (((A t)ᵀ * M (t + 1)) *ᵥ ν t ω)) := by
        funext ω
        rw [hStep t ht ω, hSymmM.add_dotProduct_mulVec_add]
        have hcr : (A t *ᵥ ξ t ω) ⬝ᵥ (M (t + 1) *ᵥ ν t ω) =
            ξ t ω ⬝ᵥ (((A t)ᵀ * M (t + 1)) *ᵥ ν t ω) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (ξ t ω) (A t)ᵀ,
            Matrix.vecMul_transpose]
        rw [hcr]
      have hLpAξ : ∀ i, MemLp (fun ω ↦ (A t *ᵥ ξ t ω) i) 2 P :=
        memLp_mulVec (A t) (hLpξ t htIcc)
      have hInt1 := integrable_dotProduct_mulVec (M (t + 1)) hLpAξ hLpAξ
      have hInt2 := integrable_dotProduct_mulVec (M (t + 1)) (hLpν t ht) (hLpν t ht)
      have hInt12 : Integrable
          (fun ω ↦ (A t *ᵥ ξ t ω) ⬝ᵥ (M (t + 1) *ᵥ (A t *ᵥ ξ t ω)) +
            ν t ω ⬝ᵥ (M (t + 1) *ᵥ ν t ω)) P := hInt1.add hInt2
      have hInt3 := (integrable_dotProduct_mulVec ((A t)ᵀ * M (t + 1))
        (hLpξ t htIcc) (hLpν t ht)).const_mul 2
      dsimp only [V]
      rw [hpt, integral_add hInt12 hInt3, integral_add hInt1 hInt2, integral_const_mul,
        integral_dotProduct_mulVec_eq_zero_of_isVecUncorrelated ((A t)ᵀ * M (t + 1))
          (hLpξ t htIcc) (hLpν t ht) (hUncorr t ht) (hMeanν t ht),
        mul_zero, add_zero,
        integral_dotProduct_mulVec_eq_trace_of_vecMean_zero (M (t + 1)) (hLpν t ht) (hMeanν t ht)]
    have hMt : V t = (∫ ω, (A t *ᵥ ξ t ω) ⬝ᵥ (M (t + 1) *ᵥ (A t *ᵥ ξ t ω)) ∂P) +
        ∫ ω, ξ t ω ⬝ᵥ (Q t *ᵥ ξ t ω) ∂P := by
      have hpt : (fun ω ↦ ξ t ω ⬝ᵥ (M t *ᵥ ξ t ω)) =
          fun ω ↦ (A t *ᵥ ξ t ω) ⬝ᵥ (M (t + 1) *ᵥ (A t *ᵥ ξ t ω)) +
            ξ t ω ⬝ᵥ (Q t *ᵥ ξ t ω) := by
        funext ω
        dsimp only [M]
        rw [lyapunovBackwardTV_of_lt A Q htLt, Matrix.add_mulVec, dotProduct_add,
          dotProduct_transpose_mul_mul_mulVec_real (A t) (lyapunovBackwardTV A Q T (t + 1)) (ξ t ω)]
      have hLpAξ : ∀ i, MemLp (fun ω ↦ (A t *ᵥ ξ t ω) i) 2 P :=
        memLp_mulVec (A t) (hLpξ t htIcc)
      dsimp only [V]
      rw [hpt, integral_add (integrable_dotProduct_mulVec (M (t + 1)) hLpAξ hLpAξ)
        (integrable_dotProduct_mulVec (Q t) (hLpξ t htIcc) (hLpξ t htIcc))]
    linarith
  set K : ℕ := T - 1
  have hTK : T = K + 1 := (Nat.sub_add_cancel hT).symm
  have hLast : ∫ ω, ξ (K + 1) ω ⬝ᵥ (Q (K + 1) *ᵥ ξ (K + 1) ω) ∂P = V (K + 1) := by
    dsimp only [V, M]
    rw [← hTK, lyapunovBackwardTV_self]
  have hInit : V 1 = (vecCov P (ξ 1) * M 1).trace :=
    integral_dotProduct_mulVec_eq_trace_of_vecMean_zero (M 1) hLpξ1 hMeanξ1
  rw [hTK, Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), hLast,
    Finset.sum_congr rfl (fun t ht ↦ hStepEq t ht), Finset.sum_add_distrib,
    sum_Icc_sub_succ V K, hInit]
  dsimp only [M]
  rw [← hTK]
  ring

/-- **Time-varying finite-horizon stochastic LQR completion of squares**: on $\{1, \dots, T\}$
($T \ge 1$) along $y_{t+1} = A_t y_t + B_t u_t + \eta_t$ with $Q_t \succeq 0$, $R_t \succ 0$,
$\mathbb{E}[\eta_t] = 0$, and state/control uncorrelatedness with $\eta_t$, the expected quadratic
cost decomposes into the initial value expectation $\mathbb{E}[y_1^\top M_1 y_1]$, the noise-trace
sum $\sum_{t=1}^{T-1} \mathrm{tr}(\mathrm{Cov}(\eta_t) M_{t+1})$, and the expected positive
definite control-mismatch quadratic sum for `M := lqrCostToGoTV A B Q R 0 (T + 1)`. -/
theorem stochastic_lqr_completion_of_squares {T : ℕ} (hT : 1 ≤ T) [Fintype ι] [Fintype κ]
    [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : ℕ → Matrix ι ι ℝ) (B : ℕ → Matrix ι κ ℝ)
    {Q : ℕ → Matrix ι ι ℝ} {R : ℕ → Matrix κ κ ℝ}
    {y η : ℕ → Ω → ι → ℝ} {u : ℕ → Ω → κ → ℝ}
    (hQ : ∀ t ∈ Finset.Icc 1 T, (Q t).PosSemidef)
    (hR : ∀ t ∈ Finset.Icc 1 T, (R t).PosDef)
    (hStep : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ ω, y (t + 1) ω = A t *ᵥ y t ω + B t *ᵥ u t ω + η t ω)
    (hLpY : ∀ t ∈ Finset.Icc 1 T, ∀ i, MemLp (fun ω ↦ y t ω i) 2 P)
    (hLpU : ∀ t ∈ Finset.Icc 1 T, ∀ j, MemLp (fun ω ↦ u t ω j) 2 P)
    (hLpη : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ i, MemLp (fun ω ↦ η t ω i) 2 P)
    (hMeanη : ∀ t ∈ Finset.Icc 1 (T - 1), vecMean P (η t) = 0)
    (hUncorrY : ∀ t ∈ Finset.Icc 1 (T - 1), IsVecUncorrelated P (y t) (η t))
    (hUncorrU : ∀ t ∈ Finset.Icc 1 (T - 1), IsVecUncorrelated P (u t) (η t)) :
    ∫ ω, (∑ t ∈ Finset.Icc 1 T, (y t ω ⬝ᵥ (Q t *ᵥ y t ω) + u t ω ⬝ᵥ (R t *ᵥ u t ω))) ∂P =
      (∫ ω, y 1 ω ⬝ᵥ (lqrCostToGoTV A B Q R 0 (T + 1) 1 *ᵥ y 1 ω) ∂P) +
        (∑ t ∈ Finset.Icc 1 (T - 1),
          (vecCov P (η t) * lqrCostToGoTV A B Q R 0 (T + 1) (t + 1)).trace) +
        ∫ ω, (∑ t ∈ Finset.Icc 1 T,
          (u t ω + Matrix.lqrGain (A t) (B t) (R t)
              (lqrCostToGoTV A B Q R 0 (T + 1) (t + 1)) *ᵥ y t ω) ⬝ᵥ
            (Matrix.lqrControlHessian (B t) (R t)
              (lqrCostToGoTV A B Q R 0 (T + 1) (t + 1)) *ᵥ
              (u t ω + Matrix.lqrGain (A t) (B t) (R t)
                (lqrCostToGoTV A B Q R 0 (T + 1) (t + 1)) *ᵥ y t ω))) ∂P := by
  let M : ℕ → Matrix ι ι ℝ := lqrCostToGoTV A B Q R 0 (T + 1)
  let K : ℕ → Matrix κ ι ℝ := fun t ↦ Matrix.lqrGain (A t) (B t) (R t) (M (t + 1))
  let S : ℕ → Matrix κ κ ℝ := fun t ↦ Matrix.lqrControlHessian (B t) (R t) (M (t + 1))
  let V : ℕ → ℝ := fun t ↦ ∫ ω, y t ω ⬝ᵥ (M t *ᵥ y t ω) ∂P
  let err : ℕ → Ω → ℝ := fun t ω ↦ (u t ω + K t *ᵥ y t ω) ⬝ᵥ (S t *ᵥ (u t ω + K t *ᵥ y t ω))
  have hPosM : ∀ t ∈ Finset.Icc 1 T, (M (t + 1)).PosSemidef := fun t ht ↦
    posSemidef_lqrCostToGoTV_of_Icc A B
      (fun s hs ↦ hQ s (Finset.mem_Icc.mpr
        ⟨le_trans (by omega : 1 ≤ t + 1) (Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2⟩))
      (fun s hs ↦ hR s (Finset.mem_Icc.mpr
        ⟨le_trans (by omega : 1 ≤ t + 1) (Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2⟩))
  have hIntStage : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ y t ω ⬝ᵥ (Q t *ᵥ y t ω) + u t ω ⬝ᵥ (R t *ᵥ u t ω)) P :=
    fun t ht ↦ (integrable_dotProduct_mulVec (Q t) (hLpY t ht) (hLpY t ht)).add
      (integrable_dotProduct_mulVec (R t) (hLpU t ht) (hLpU t ht))
  have hIntErr : ∀ t ∈ Finset.Icc 1 T, Integrable (err t) P := by
    intro t ht
    have hLpDiff : ∀ j, MemLp (fun ω ↦ (u t ω + K t *ᵥ y t ω) j) 2 P :=
      fun j ↦ (hLpU t ht j).add (memLp_mulVec (K t) (hLpY t ht) j)
    exact integrable_dotProduct_mulVec (S t) hLpDiff hLpDiff
  have hBellman : ∀ t ∈ Finset.Icc 1 T,
      (∫ ω, (y t ω ⬝ᵥ (Q t *ᵥ y t ω) + u t ω ⬝ᵥ (R t *ᵥ u t ω)) ∂P) +
        (∫ ω, (A t *ᵥ y t ω + B t *ᵥ u t ω) ⬝ᵥ
          (M (t + 1) *ᵥ (A t *ᵥ y t ω + B t *ᵥ u t ω)) ∂P) =
      V t + ∫ ω, err t ω ∂P := by
    intro t ht
    have htLt : t < T + 1 := by
      have := (Finset.mem_Icc.mp ht).2
      omega
    have hLpZ : ∀ i, MemLp (fun ω ↦ (A t *ᵥ y t ω + B t *ᵥ u t ω) i) 2 P :=
      fun i ↦ (memLp_mulVec (A t) (hLpY t ht) i).add (memLp_mulVec (B t) (hLpU t ht) i)
    have hIntZ := integrable_dotProduct_mulVec (M (t + 1)) hLpZ hLpZ
    have hIntVt := integrable_dotProduct_mulVec (M t) (hLpY t ht) (hLpY t ht)
    rw [← integral_add (hIntStage t ht) hIntZ, ← integral_add hIntVt (hIntErr t ht)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hcomp := Matrix.lqr_step_completion_of_squares (A t) (B t) (Q t) (hR t ht) (hPosM t ht)
      (y t ω) (u t ω)
    have hMt : M t = Matrix.riccatiStep (A t) (B t) (Q t) (R t) (M (t + 1)) :=
      lqrCostToGoTV_of_lt A B Q R 0 htLt
    dsimp only [err, K, S]
    rw [← hMt] at hcomp
    exact hcomp
  have hStepEq : ∀ t ∈ Finset.Icc 1 (T - 1),
      (∫ ω, (y t ω ⬝ᵥ (Q t *ᵥ y t ω) + u t ω ⬝ᵥ (R t *ᵥ u t ω)) ∂P) =
        (V t - V (t + 1)) + (vecCov P (η t) * M (t + 1)).trace + ∫ ω, err t ω ∂P := by
    intro t ht
    have htIcc : t ∈ Finset.Icc 1 T :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
    have hSymmM : (M (t + 1)).IsSymm := (hPosM t htIcc).isHermitian.isSymm
    let z : Ω → ι → ℝ := fun ω ↦ A t *ᵥ y t ω + B t *ᵥ u t ω
    have hLpZ : ∀ i, MemLp (fun ω ↦ z ω i) 2 P :=
      fun i ↦ (memLp_mulVec (A t) (hLpY t htIcc) i).add (memLp_mulVec (B t) (hLpU t htIcc) i)
    have hUncorrZ : IsVecUncorrelated P z (η t) :=
      isVecUncorrelated_add_left
        (memLp_mulVec (A t) (hLpY t htIcc)) (memLp_mulVec (B t) (hLpU t htIcc)) (hLpη t ht)
        (isVecUncorrelated_mulVec_left (hLpY t htIcc) (hLpη t ht) (hUncorrY t ht) (A t))
        (isVecUncorrelated_mulVec_left (hLpU t htIcc) (hLpη t ht) (hUncorrU t ht) (B t))
    have hNext : V (t + 1) = (∫ ω, z ω ⬝ᵥ (M (t + 1) *ᵥ z ω) ∂P) +
        (vecCov P (η t) * M (t + 1)).trace := by
      have hpt : (fun ω ↦ y (t + 1) ω ⬝ᵥ (M (t + 1) *ᵥ y (t + 1) ω)) =
          fun ω ↦ (z ω ⬝ᵥ (M (t + 1) *ᵥ z ω) + η t ω ⬝ᵥ (M (t + 1) *ᵥ η t ω)) +
            2 * (z ω ⬝ᵥ (M (t + 1) *ᵥ η t ω)) := by
        funext ω
        rw [hStep t ht ω]
        exact hSymmM.add_dotProduct_mulVec_add (z ω) (η t ω)
      have hInt1 := integrable_dotProduct_mulVec (M (t + 1)) hLpZ hLpZ
      have hInt2 := integrable_dotProduct_mulVec (M (t + 1)) (hLpη t ht) (hLpη t ht)
      have hInt12 : Integrable
          (fun ω ↦ z ω ⬝ᵥ (M (t + 1) *ᵥ z ω) + η t ω ⬝ᵥ (M (t + 1) *ᵥ η t ω)) P :=
        hInt1.add hInt2
      have hInt3 := (integrable_dotProduct_mulVec (M (t + 1)) hLpZ (hLpη t ht)).const_mul 2
      dsimp only [V]
      rw [hpt, integral_add hInt12 hInt3, integral_add hInt1 hInt2, integral_const_mul,
        integral_dotProduct_mulVec_eq_zero_of_isVecUncorrelated (M (t + 1)) hLpZ (hLpη t ht)
          hUncorrZ (hMeanη t ht),
        mul_zero, add_zero,
        integral_dotProduct_mulVec_eq_trace_of_vecMean_zero (M (t + 1)) (hLpη t ht) (hMeanη t ht)]
    have hBell := hBellman t htIcc
    linarith
  rw [integral_finsetSum (Finset.Icc 1 T) hIntStage, integral_finsetSum (Finset.Icc 1 T) hIntErr]
  set H : ℕ := T - 1
  have hTH : T = H + 1 := (Nat.sub_add_cancel hT).symm
  have hLast : (∫ ω, (y (H + 1) ω ⬝ᵥ (Q (H + 1) *ᵥ y (H + 1) ω) +
      u (H + 1) ω ⬝ᵥ (R (H + 1) *ᵥ u (H + 1) ω)) ∂P) =
      V (H + 1) + ∫ ω, err (H + 1) ω ∂P := by
    rw [← hTH]
    have hTMem : T ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hT, le_rfl⟩
    have hBellT := hBellman T hTMem
    have hZero : M (T + 1) = 0 := lqrCostToGoTV_self A B Q R 0 (T + 1)
    simp only [hZero, Matrix.zero_mulVec, dotProduct_zero, integral_zero, add_zero] at hBellT
    exact hBellT
  rw [hTH, Finset.sum_Icc_succ_top (by omega : 1 ≤ H + 1),
    Finset.sum_Icc_succ_top (f := fun t ↦ ∫ ω, err t ω ∂P) (by omega : 1 ≤ H + 1),
    hLast, Finset.sum_congr rfl (fun t ht ↦ hStepEq t ht),
    Finset.sum_add_distrib, Finset.sum_add_distrib, sum_Icc_sub_succ V H]
  dsimp only [V, M]
  rw [← hTH]
  ring

end StochasticLyapunovAndLQR

end Papers.arxiv_2012_00260
