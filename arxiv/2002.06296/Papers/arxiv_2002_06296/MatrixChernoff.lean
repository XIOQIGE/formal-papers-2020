module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Dan Feldman, Harry
   Lang, Daniela Rus, Adiel Statman, "Sparse Coresets for SVD on Infinite Streams",
   arXiv:2002.06296, https://arxiv.org/abs/2002.06296. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2002_06296.Defs
public import Papers.arxiv_2002_06296.GoldenThompson
public import Papers.arxiv_2002_06296.Sensitivity

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Matrix Chernoff Bounds and Sensitivity-Sampling Coresets (`arXiv:2002.06296`, Theorem 2)

Unconditional formalization under standard Lean axioms of the i.i.d. Matrix Chernoff concentration
inequality (derived from the Golden–Thompson inequality in `GoldenThompson.lean`) and Theorem 2
(`thm:coreset`, `main.tex:268-277`), establishing that `m ≥ (3 t / ε²) (log₂ d + ln(1 / δ))`
i.i.d. sensitivity-proportional samples yield an `ε`-coreset for linear (and via homogeneous lift,
affine) hyperplanes with probability at least `1 - δ`.

## Main definitions

- `sensitivityPMF`: Discrete sensitivity sampling distribution `p(i) = s_A(a_i) / rank(A)`.
- `coresetSampleWeights`, `coresetSampleMatrix`: Importance-weighted subset and scaled-row matrix
  constructed from `m` sampled row indices.

## Main results

- `expected_trace_exp_sum_le`: Golden–Thompson MGF bound for sums of i.i.d. bounded PSD matrices
  with isotropic mean `μ • I_r`.
- `matrix_chernoff_upper`, `matrix_chernoff_lower`, `matrix_chernoff_two_sided`: Matrix Chernoff
  tail bounds for isotropic i.i.d. bounded PSD sums.
- `coreset_sampling_prob`: Theorem 2 (`thm:coreset`) for linear hyperplanes.
- `coreset_sampling_affine_prob`: Lifted weighted coreset theorem for affine hyperplanes.
-/

public section

namespace Papers.arxiv_2002_06296

open scoped Matrix RealInnerProductSpace

noncomputable section

/-! ### Finite `PMF` expectation and product-sum helpers -/

private theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h1 : ∑ a : α, p a = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  have hne : ∀ a ∈ (Finset.univ : Finset α), p a ≠ ⊤ := fun a _ ↦ p.apply_ne_top a
  rw [← ENNReal.toReal_sum hne, h1, ENNReal.toReal_one]

private theorem pmf_pi_sum_toReal_mul_succ {α : Type*} [Fintype α] (p : PMF α) (m : ℕ)
    (f : (Fin (m + 1) → α) → ℝ) :
    ∑ x : Fin (m + 1) → α,
        ((Cslib.Probability.PMF.pi (fun _ : Fin (m + 1) ↦ p)) x).toReal * f x =
      ∑ y : Fin m → α, ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p)) y).toReal *
        ∑ a : α, (p a).toReal * f (Fin.cons a y) := by
  let e : α × (Fin m → α) ≃ (Fin (m + 1) → α) := Fin.consEquiv (fun _ ↦ α)
  rw [← Fintype.sum_equiv e (fun z ↦
      ((Cslib.Probability.PMF.pi (fun _ : Fin (m + 1) ↦ p)) (e z)).toReal * f (e z))
      (fun x ↦ ((Cslib.Probability.PMF.pi (fun _ : Fin (m + 1) ↦ p)) x).toReal * f x)
      (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hpi : Cslib.Probability.PMF.pi (fun _ : Fin (m + 1) ↦ p) (Fin.cons a y) =
      p a * Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p) y := by
    rw [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_succ]
    simp [Fin.cons_zero, Fin.cons_succ]
  simp only [e, Fin.consEquiv_apply, hpi, ENNReal.toReal_mul]
  ring

private theorem pmf_toReal_eq_zero_of_not_mem_support {α : Type*} (p : PMF α) {a : α}
    (ha : a ∉ p.support) :
    (p a).toReal = 0 := by
  rw [PMF.mem_support_iff, not_not] at ha
  simp [ha]

private theorem eigUnit_mul_t {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.IsHermitian) :
    (hS.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ) *
      (hS.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.eigenvectorUnitary.prop.2

private theorem eigUnit_t_mul {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.IsHermitian) :
    (hS.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)ᵀ *
      (hS.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.eigenvectorUnitary.prop.1

private theorem eigUnit_isUnit {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.IsHermitian) :
    IsUnit (hS.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ) :=
  ⟨⟨hS.eigenvectorUnitary, (hS.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)ᵀ,
    eigUnit_mul_t hS, eigUnit_t_mul hS⟩, rfl⟩

private theorem trace_exp_smul_eq_sum_exp_eigenvalues {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ}
    (hS : S.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp (θ • S)).trace = ∑ i : Fin r, Real.exp (θ * hS.eigenvalues i) := by
  let U : Matrix (Fin r) (Fin r) ℝ := hS.eigenvectorUnitary
  have hU_inv : U⁻¹ = Uᵀ := Matrix.inv_eq_right_inv (eigUnit_mul_t hS)
  have hθS : θ • S = U * Matrix.diagonal (fun i ↦ θ * hS.eigenvalues i) * U⁻¹ := by
    calc
      θ • S = θ • (U * Matrix.diagonal hS.eigenvalues * Uᵀ) :=
        congrArg (θ • ·) (symm_spectral_eq hS)
      _ = U * (θ • Matrix.diagonal hS.eigenvalues) * U⁻¹ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, hU_inv]
      _ = U * Matrix.diagonal (fun i ↦ θ * hS.eigenvalues i) * U⁻¹ := by
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hexp : NormedSpace.exp (θ • S) =
      U * Matrix.diagonal (fun i ↦ Real.exp (θ * hS.eigenvalues i)) * Uᵀ := by
    calc
      NormedSpace.exp (θ • S)
        = NormedSpace.exp (U * Matrix.diagonal (fun i ↦ θ * hS.eigenvalues i) * U⁻¹) :=
          congrArg NormedSpace.exp hθS
      _ = U * NormedSpace.exp (Matrix.diagonal (fun i ↦ θ * hS.eigenvalues i)) * U⁻¹ :=
          Matrix.exp_conj U _ (eigUnit_isUnit hS)
      _ = U * Matrix.diagonal (fun i ↦ Real.exp (θ * hS.eigenvalues i)) * Uᵀ := by
          rw [Matrix.exp_diagonal, hU_inv]
          have hexp_pi : NormedSpace.exp (fun i ↦ θ * hS.eigenvalues i) =
              fun i ↦ Real.exp (θ * hS.eigenvalues i) := by
            ext i; rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
          rw [hexp_pi]
  rw [hexp, Matrix.trace_mul_cycle, eigUnit_t_mul hS, Matrix.one_mul, Matrix.trace_diagonal]

private theorem sum_posSemidef {ι : Type*} {r : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin r) (Fin r) ℝ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem smul_posSemidef {r : ℕ} {c : ℝ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hc : 0 ≤ c) (hA : A.PosSemidef) :
    (c • A).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.isHermitian.eq]
  · intro v
    simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (by simpa [star_trivial] using hA.dotProduct_mulVec_nonneg v)

private theorem isHermitian_smul {r : ℕ} {c : ℝ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) :
    (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-! ### Golden–Thompson MGF bound and i.i.d. Matrix Chernoff inequalities -/

/-- Matrix MGF bound via Golden–Thompson: if `X(a) ∈ ℝ^{r × r}` satisfies `0 ≼ X(a) ≼ R • I_r`
for all `a ∈ p.support` with isotropic expectation `∑ a, p(a) X(a) = μ • I_r`, then for any
`θ : ℝ` and `m : ℕ`,
`𝔼[tr(exp(θ ∑_{j=1}^m X_j))] ≤ r · exp(m μ (exp(θ R) - 1) / R)`. -/
theorem expected_trace_exp_sum_le {α : Type*} [Fintype α] {r : ℕ} (p : PMF α)
    (X : α → Matrix (Fin r) (Fin r) ℝ) {R μ : ℝ} (hR : 0 < R)
    (hX_psd : ∀ a ∈ p.support, (X a).PosSemidef)
    (hX_le : ∀ a ∈ p.support, (R • (1 : Matrix (Fin r) (Fin r) ℝ) - X a).PosSemidef)
    (hmean : ∑ a : α, (p a).toReal • X a = μ • (1 : Matrix (Fin r) (Fin r) ℝ))
    (θ : ℝ) (m : ℕ) :
    ∑ x : Fin m → α, ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p)) x).toReal *
        (NormedSpace.exp (θ • ∑ j : Fin m, X (x j))).trace ≤
      (r : ℝ) * Real.exp ((m : ℝ) * μ * ((Real.exp (θ * R) - 1) / R)) := by
  let c : ℝ := (Real.exp (θ * R) - 1) / R
  have hexp_mean_le :
      ((1 + μ * c) • (1 : Matrix (Fin r) (Fin r) ℝ) -
        ∑ a : α, (p a).toReal • NormedSpace.exp (θ • X a)).PosSemidef := by
    have hdiff_eq :
        (1 + μ * c) • (1 : Matrix (Fin r) (Fin r) ℝ) -
          ∑ a : α, (p a).toReal • NormedSpace.exp (θ • X a) =
        ∑ a : α, (p a).toReal •
          ((1 : Matrix (Fin r) (Fin r) ℝ) + c • X a - NormedSpace.exp (θ • X a)) := by
      simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_smul, pmf_sum_toReal_eq_one p, one_smul]
      have hsc : ∑ a : α, (p a).toReal • (c • X a) =
          (μ * c) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
        calc
          ∑ a : α, (p a).toReal • (c • X a)
            = ∑ a : α, c • ((p a).toReal • X a) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [smul_smul, smul_smul, mul_comm]
          _ = c • ∑ a : α, (p a).toReal • X a := (Finset.smul_sum).symm
          _ = c • (μ • (1 : Matrix (Fin r) (Fin r) ℝ)) := by rw [hmean]
          _ = (μ * c) • (1 : Matrix (Fin r) (Fin r) ℝ) := by rw [smul_smul, mul_comm]
      rw [hsc, add_smul, one_smul]
    rw [hdiff_eq]
    refine sum_posSemidef Finset.univ _ fun a _ ↦ ?_
    by_cases ha : a ∈ p.support
    · exact smul_posSemidef ENNReal.toReal_nonneg
        (exp_smul_le_one_add_of_posSemidef_le (hX_psd a ha) hR (hX_le a ha) θ)
    · rw [pmf_toReal_eq_zero_of_not_mem_support p ha, zero_smul]
      exact Matrix.PosSemidef.zero
  induction m with
  | zero =>
    have hcard : Fintype.card (Fin 0 → α) = 1 := by simp
    have hsum1 : ∑ x : Fin 0 → α,
        ((Cslib.Probability.PMF.pi (fun _ : Fin 0 ↦ p)) x).toReal = 1 :=
      pmf_sum_toReal_eq_one _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, smul_zero, NormedSpace.exp_zero,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one,
      ← Finset.sum_mul, hsum1, one_mul, le_refl]
  | succ m ih =>
    rw [pmf_pi_sum_toReal_mul_succ]
    have hinner : ∀ y : Fin m → α,
        y ∈ (Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p)).support →
        ∑ a : α, (p a).toReal *
            (NormedSpace.exp
              (θ • ∑ j : Fin (m + 1), X (Fin.cons (α := fun _ ↦ α) a y j))).trace ≤
          Real.exp (μ * c) *
            (NormedSpace.exp (θ • ∑ j : Fin m, X (y j))).trace := by
      intro y hy
      have hy_supp : ∀ j : Fin m, y j ∈ p.support :=
        (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hy
      let Sy : Matrix (Fin r) (Fin r) ℝ := ∑ j : Fin m, X (y j)
      have hSy_psd : Sy.PosSemidef :=
        sum_posSemidef Finset.univ _ fun j _ ↦ hX_psd (y j) (hy_supp j)
      have hθSy_herm : (θ • Sy).IsHermitian := isHermitian_smul hSy_psd.isHermitian
      have hexpSy_psd : (NormedSpace.exp (θ • Sy)).PosSemidef :=
        exp_posSemidef_of_isHermitian hθSy_herm
      have hterm : ∀ a : α,
          (p a).toReal *
              (NormedSpace.exp
                (θ • ∑ j : Fin (m + 1), X (Fin.cons (α := fun _ ↦ α) a y j))).trace ≤
            (p a).toReal *
              (NormedSpace.exp (θ • Sy) * NormedSpace.exp (θ • X a)).trace := by
        intro a
        by_cases ha : a ∈ p.support
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hsum_split :
              θ • ∑ j : Fin (m + 1), X (Fin.cons (α := fun _ ↦ α) a y j) =
                θ • Sy + θ • X a := by
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, smul_add, Sy]
            rw [add_comm]
          rw [hsum_split]
          exact trace_exp_add_le_trace_exp_mul_exp hθSy_herm
            (isHermitian_smul (hX_psd a ha).isHermitian)
        · rw [pmf_toReal_eq_zero_of_not_mem_support p ha, zero_mul, zero_mul]
      have htr_lin :
          ∑ a : α, (p a).toReal *
              (NormedSpace.exp (θ • Sy) * NormedSpace.exp (θ • X a)).trace =
            (NormedSpace.exp (θ • Sy) *
              ∑ a : α, (p a).toReal • NormedSpace.exp (θ • X a)).trace := by
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have htr_nn : 0 ≤ (NormedSpace.exp (θ • Sy)).trace := by
        rw [trace_exp_eq_sum_exp_eigenvalues hθSy_herm]
        exact Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
      calc
        ∑ a : α, (p a).toReal *
            (NormedSpace.exp
              (θ • ∑ j : Fin (m + 1), X (Fin.cons (α := fun _ ↦ α) a y j))).trace
          ≤ ∑ a : α, (p a).toReal *
              (NormedSpace.exp (θ • Sy) * NormedSpace.exp (θ • X a)).trace :=
            Finset.sum_le_sum fun a _ ↦ hterm a
        _ = (NormedSpace.exp (θ • Sy) *
              ∑ a : α, (p a).toReal • NormedSpace.exp (θ • X a)).trace := htr_lin
        _ ≤ (1 + μ * c) * (NormedSpace.exp (θ • Sy)).trace :=
            trace_mul_le_smul_trace hexpSy_psd hexp_mean_le
        _ ≤ Real.exp (μ * c) * (NormedSpace.exp (θ • Sy)).trace :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (μ * c)]) htr_nn
    calc
      ∑ y : Fin m → α, ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p)) y).toReal *
          ∑ a : α, (p a).toReal *
            (NormedSpace.exp
              (θ • ∑ j : Fin (m + 1), X (Fin.cons (α := fun _ ↦ α) a y j))).trace
        ≤ ∑ y : Fin m → α, ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p)) y).toReal *
            (Real.exp (μ * c) * (NormedSpace.exp (θ • ∑ j : Fin m, X (y j))).trace) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hy : y ∈ (Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p)).support
          · exact mul_le_mul_of_nonneg_left (hinner y hy) ENNReal.toReal_nonneg
          · rw [pmf_toReal_eq_zero_of_not_mem_support _ hy, zero_mul, zero_mul]
      _ = Real.exp (μ * c) *
            ∑ y : Fin m → α, ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p)) y).toReal *
              (NormedSpace.exp (θ • ∑ j : Fin m, X (y j))).trace := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ ≤ Real.exp (μ * c) * ((r : ℝ) * Real.exp ((m : ℝ) * μ * c)) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = (r : ℝ) * Real.exp (((m + 1 : ℕ) : ℝ) * μ * c) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2; push_cast; ring

private theorem exists_eigenvalue_gt_of_not_sub_posSemidef {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.IsHermitian) {B : ℝ}
    (hnot : ¬ (B • (1 : Matrix (Fin r) (Fin r) ℝ) - S).PosSemidef) :
    ∃ i : Fin r, B < hS.eigenvalues i := by
  by_contra hall
  push Not at hall
  apply hnot
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_trivial, hS.eq]
  · intro v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith [dotProduct_mulVec_le_of_eigenvalues_le hS hall v]

private theorem exists_eigenvalue_lt_of_not_sub_posSemidef {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.IsHermitian) {B : ℝ}
    (hnot : ¬ (S - B • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef) :
    ∃ i : Fin r, hS.eigenvalues i < B := by
  by_contra hall
  push Not at hall
  apply hnot
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_trivial, hS.eq]
  · intro v
    let U : Matrix (Fin r) (Fin r) ℝ := hS.eigenvectorUnitary
    let w : Fin r → ℝ := Uᵀ *ᵥ v
    have hmulT : ∀ (M : Matrix (Fin r) (Fin r) ℝ) (x y : Fin r → ℝ),
        dotProduct x (M *ᵥ y) = dotProduct (Mᵀ *ᵥ x) y := fun M x y ↦ by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    have hquad : dotProduct v (S *ᵥ v) = ∑ i : Fin r, hS.eigenvalues i * (w i) ^ 2 := by
      have h1 : dotProduct v (S *ᵥ v) =
          dotProduct v ((U * Matrix.diagonal hS.eigenvalues * Uᵀ) *ᵥ v) :=
        congrArg (fun M ↦ dotProduct v (M *ᵥ v)) (symm_spectral_eq hS)
      rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hmulT, ← Matrix.mulVec_mulVec]
      simp only [w, dotProduct, Matrix.mulVec_diagonal, sq]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hnorm : dotProduct v v = ∑ i : Fin r, (w i) ^ 2 := by
      have hU : U * Uᵀ = 1 := eigUnit_mul_t hS
      calc
        dotProduct v v = dotProduct v ((U * Uᵀ) *ᵥ v) := by rw [hU, Matrix.one_mulVec]
        _ = dotProduct w w := by rw [← Matrix.mulVec_mulVec, hmulT]
        _ = ∑ i : Fin r, (w i) ^ 2 := by simp [dotProduct, sq]
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hquad, hnorm, Finset.mul_sum]
    have hle : ∑ i : Fin r, B * (w i) ^ 2 ≤ ∑ i : Fin r, hS.eigenvalues i * (w i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hall i) (sq_nonneg _)
    linarith

/-- **Upper-tail Matrix Chernoff bound** for sums of i.i.d. bounded PSD matrices with isotropic
mean `μ • I_r`:
`Pr(λ_max(∑ X_j) > (1 + ε) m μ) ≤ r · exp(-(m μ / R) ((1 + ε) ln(1 + ε) - ε))`. -/
theorem matrix_chernoff_upper {α : Type*} [Fintype α] {r : ℕ} (p : PMF α)
    (X : α → Matrix (Fin r) (Fin r) ℝ) {R μ ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε)
    (hX_psd : ∀ a ∈ p.support, (X a).PosSemidef)
    (hX_le : ∀ a ∈ p.support, (R • (1 : Matrix (Fin r) (Fin r) ℝ) - X a).PosSemidef)
    (hmean : ∑ a : α, (p a).toReal • X a = μ • (1 : Matrix (Fin r) (Fin r) ℝ)) (m : ℕ) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p)).toOuterMeasure
        { x | ¬ (((1 + ε) * ((m : ℝ) * μ)) • (1 : Matrix (Fin r) (Fin r) ℝ) -
          ∑ j : Fin m, X (x j)).PosSemidef }).toReal ≤
      (r : ℝ) * Real.exp (-((m : ℝ) * μ / R) * ((1 + ε) * Real.log (1 + ε) - ε)) := by
  classical
  let P := Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p)
  let M : ℝ := (m : ℝ) * μ
  let θ : ℝ := Real.log (1 + ε) / R
  have hθ_pos : 0 < θ := div_pos (Real.log_pos (by linarith)) hR
  have hmarkov : ∀ x : Fin m → α,
      (P x).toReal * (if ¬ (((1 + ε) * M) • (1 : Matrix (Fin r) (Fin r) ℝ) -
          ∑ j : Fin m, X (x j)).PosSemidef then (1 : ℝ) else 0) ≤
        Real.exp (-(θ * ((1 + ε) * M))) *
          ((P x).toReal * (NormedSpace.exp (θ • ∑ j : Fin m, X (x j))).trace) := by
    intro x
    by_cases hx : x ∈ P.support
    · have hx_supp : ∀ j : Fin m, x j ∈ p.support :=
        (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hx
      have hS_psd : (∑ j : Fin m, X (x j)).PosSemidef :=
        sum_posSemidef Finset.univ _ fun j _ ↦ hX_psd (x j) (hx_supp j)
      have htr_eq := trace_exp_smul_eq_sum_exp_eigenvalues hS_psd.isHermitian θ
      by_cases hgood : (((1 + ε) * M) • (1 : Matrix (Fin r) (Fin r) ℝ) -
          ∑ j : Fin m, X (x j)).PosSemidef
      · simp only [hgood, not_true_eq_false, ↓reduceIte, mul_zero]
        have htr_nn : 0 ≤ (NormedSpace.exp (θ • ∑ j : Fin m, X (x j))).trace := by
          rw [htr_eq]; exact Finset.sum_nonneg fun k _ ↦ (Real.exp_pos _).le
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg ENNReal.toReal_nonneg htr_nn)
      · simp only [hgood, not_false_eq_true, ↓reduceIte]
        obtain ⟨i, hi⟩ := exists_eigenvalue_gt_of_not_sub_posSemidef hS_psd.isHermitian hgood
        have hterm : Real.exp (θ * ((1 + ε) * M)) ≤
            (NormedSpace.exp (θ • ∑ j : Fin m, X (x j))).trace := by
          rw [htr_eq]
          calc
            Real.exp (θ * ((1 + ε) * M)) ≤ Real.exp (θ * hS_psd.isHermitian.eigenvalues i) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi.le hθ_pos.le)
            _ ≤ ∑ k : Fin r, Real.exp (θ * hS_psd.isHermitian.eigenvalues k) :=
              Finset.single_le_sum (f := fun k ↦ Real.exp (θ * hS_psd.isHermitian.eigenvalues k))
                (fun k _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
        have h1 : (1 : ℝ) ≤ Real.exp (-(θ * ((1 + ε) * M))) *
            (NormedSpace.exp (θ • ∑ j : Fin m, X (x j))).trace := by
          calc
            (1 : ℝ) = Real.exp (-(θ * ((1 + ε) * M))) * Real.exp (θ * ((1 + ε) * M)) := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            _ ≤ Real.exp (-(θ * ((1 + ε) * M))) *
                (NormedSpace.exp (θ • ∑ j : Fin m, X (x j))).trace :=
              mul_le_mul_of_nonneg_left hterm (Real.exp_pos _).le
        have h2 := mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := P x))
        linarith
    · rw [pmf_toReal_eq_zero_of_not_mem_support P hx]
      simp
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hsum_le :
      ∑ x : Fin m → α, (P x).toReal *
          (if x ∈ { x | ¬ (((1 + ε) * M) • (1 : Matrix (Fin r) (Fin r) ℝ) -
            ∑ j : Fin m, X (x j)).PosSemidef } then (1 : ℝ) else 0) ≤
        Real.exp (-(θ * ((1 + ε) * M))) *
          ∑ x : Fin m → α, (P x).toReal *
            (NormedSpace.exp (θ • ∑ j : Fin m, X (x j))).trace := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ ↦ by simpa only [Set.mem_ofPred_eq] using hmarkov x
  have hmgf := expected_trace_exp_sum_le p X hR hX_psd hX_le hmean θ m
  have hexp_θR : Real.exp (θ * R) - 1 = ε := by
    have hθR : θ * R = Real.log (1 + ε) := div_mul_cancel₀ _ hR.ne'
    rw [hθR, Real.exp_log (by linarith)]
    ring
  calc
    ∑ x : Fin m → α, (P x).toReal *
        (if x ∈ { x | ¬ (((1 + ε) * M) • (1 : Matrix (Fin r) (Fin r) ℝ) -
          ∑ j : Fin m, X (x j)).PosSemidef } then (1 : ℝ) else 0)
      ≤ Real.exp (-(θ * ((1 + ε) * M))) *
          ((r : ℝ) * Real.exp (M * ((Real.exp (θ * R) - 1) / R))) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
    _ = (r : ℝ) * Real.exp (-(M / R) * ((1 + ε) * Real.log (1 + ε) - ε)) := by
        rw [mul_left_comm, ← Real.exp_add, hexp_θR]
        congr 2
        simp only [θ, M]
        have hRne : R ≠ 0 := hR.ne'
        field_simp [hRne]
        ring

/-- **Lower-tail Matrix Chernoff bound** for sums of i.i.d. bounded PSD matrices with isotropic
mean `μ • I_r` and `0 < ε < 1`:
`Pr(λ_min(∑ X_j) < (1 - ε) m μ) ≤ r · exp(-(m μ / R) ((1 - ε) ln(1 - ε) + ε))`. -/
theorem matrix_chernoff_lower {α : Type*} [Fintype α] {r : ℕ} (p : PMF α)
    (X : α → Matrix (Fin r) (Fin r) ℝ) {R μ ε : ℝ} (hR : 0 < R)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hX_psd : ∀ a ∈ p.support, (X a).PosSemidef)
    (hX_le : ∀ a ∈ p.support, (R • (1 : Matrix (Fin r) (Fin r) ℝ) - X a).PosSemidef)
    (hmean : ∑ a : α, (p a).toReal • X a = μ • (1 : Matrix (Fin r) (Fin r) ℝ)) (m : ℕ) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p)).toOuterMeasure
        { x | ¬ (∑ j : Fin m, X (x j) -
          ((1 - ε) * ((m : ℝ) * μ)) •
            (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef }).toReal ≤
      (r : ℝ) * Real.exp (-((m : ℝ) * μ / R) * ((1 - ε) * Real.log (1 - ε) + ε)) := by
  classical
  let P := Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p)
  let M : ℝ := (m : ℝ) * μ
  let θ : ℝ := Real.log (1 - ε) / R
  have hθ_neg : θ < 0 := div_neg_of_neg_of_pos (Real.log_neg (by linarith) (by linarith)) hR
  have hmarkov : ∀ x : Fin m → α,
      (P x).toReal * (if ¬ (∑ j : Fin m, X (x j) -
          ((1 - ε) * M) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef then (1 : ℝ) else 0) ≤
        Real.exp (-(θ * ((1 - ε) * M))) *
          ((P x).toReal * (NormedSpace.exp (θ • ∑ j : Fin m, X (x j))).trace) := by
    intro x
    by_cases hx : x ∈ P.support
    · have hx_supp : ∀ j : Fin m, x j ∈ p.support :=
        (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hx
      have hS_psd : (∑ j : Fin m, X (x j)).PosSemidef :=
        sum_posSemidef Finset.univ _ fun j _ ↦ hX_psd (x j) (hx_supp j)
      have htr_eq := trace_exp_smul_eq_sum_exp_eigenvalues hS_psd.isHermitian θ
      by_cases hgood : (∑ j : Fin m, X (x j) -
          ((1 - ε) * M) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef
      · simp only [hgood, not_true_eq_false, ↓reduceIte, mul_zero]
        have htr_nn : 0 ≤ (NormedSpace.exp (θ • ∑ j : Fin m, X (x j))).trace := by
          rw [htr_eq]; exact Finset.sum_nonneg fun k _ ↦ (Real.exp_pos _).le
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg ENNReal.toReal_nonneg htr_nn)
      · simp only [hgood, not_false_eq_true, ↓reduceIte]
        obtain ⟨i, hi⟩ := exists_eigenvalue_lt_of_not_sub_posSemidef hS_psd.isHermitian hgood
        have hterm : Real.exp (θ * ((1 - ε) * M)) ≤
            (NormedSpace.exp (θ • ∑ j : Fin m, X (x j))).trace := by
          rw [htr_eq]
          calc
            Real.exp (θ * ((1 - ε) * M)) ≤ Real.exp (θ * hS_psd.isHermitian.eigenvalues i) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hi.le hθ_neg.le)
            _ ≤ ∑ k : Fin r, Real.exp (θ * hS_psd.isHermitian.eigenvalues k) :=
              Finset.single_le_sum (f := fun k ↦ Real.exp (θ * hS_psd.isHermitian.eigenvalues k))
                (fun k _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
        have h1 : (1 : ℝ) ≤ Real.exp (-(θ * ((1 - ε) * M))) *
            (NormedSpace.exp (θ • ∑ j : Fin m, X (x j))).trace := by
          calc
            (1 : ℝ) = Real.exp (-(θ * ((1 - ε) * M))) * Real.exp (θ * ((1 - ε) * M)) := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            _ ≤ Real.exp (-(θ * ((1 - ε) * M))) *
                (NormedSpace.exp (θ • ∑ j : Fin m, X (x j))).trace :=
              mul_le_mul_of_nonneg_left hterm (Real.exp_pos _).le
        have h2 := mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := P x))
        linarith
    · rw [pmf_toReal_eq_zero_of_not_mem_support P hx]
      simp
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hsum_le :
      ∑ x : Fin m → α, (P x).toReal *
          (if x ∈ { x | ¬ (∑ j : Fin m, X (x j) -
            ((1 - ε) * M) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef } then
            (1 : ℝ) else 0) ≤
        Real.exp (-(θ * ((1 - ε) * M))) *
          ∑ x : Fin m → α, (P x).toReal *
            (NormedSpace.exp (θ • ∑ j : Fin m, X (x j))).trace := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ ↦ by simpa only [Set.mem_ofPred_eq] using hmarkov x
  have hmgf := expected_trace_exp_sum_le p X hR hX_psd hX_le hmean θ m
  have hexp_θR : Real.exp (θ * R) - 1 = -ε := by
    have hθR : θ * R = Real.log (1 - ε) := div_mul_cancel₀ _ hR.ne'
    rw [hθR, Real.exp_log (by linarith)]
    ring
  calc
    ∑ x : Fin m → α, (P x).toReal *
        (if x ∈ { x | ¬ (∑ j : Fin m, X (x j) -
          ((1 - ε) * M) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef } then (1 : ℝ) else 0)
      ≤ Real.exp (-(θ * ((1 - ε) * M))) *
          ((r : ℝ) * Real.exp (M * ((Real.exp (θ * R) - 1) / R))) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
    _ = (r : ℝ) * Real.exp (-(M / R) * ((1 - ε) * Real.log (1 - ε) + ε)) := by
        rw [mul_left_comm, ← Real.exp_add, hexp_θR]
        congr 2
        simp only [θ, M]
        have hRne : R ≠ 0 := hR.ne'
        field_simp [hRne]
        ring

/-! ### Sharp elementary Chernoff-exponent and numerical tail bounds -/

/-- Upper Chernoff exponent lower bound: for all `ε ≥ 0`,
`3 ε² / (2 (3 + ε)) ≤ (1 + ε) ln(1 + ε) - ε`. -/
theorem upper_chernoff_exponent_ge {ε : ℝ} (hε : 0 ≤ ε) :
    3 * ε ^ 2 / (2 * (3 + ε)) ≤ (1 + ε) * Real.log (1 + ε) - ε := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - 3 * (x ^ 2 + 6 * x) / (2 * (3 + x) ^ 2)
  let h : ℝ → ℝ := fun x ↦ (1 + x) * Real.log (1 + x) - x - 3 * x ^ 2 / (2 * (3 + x))
  have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (x ^ 2 * (x + 9) / ((1 + x) * (3 + x) ^ 3)) x := by
    intro x hx
    have hx1 : 1 + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have hx3 : 3 + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      have h := (hasDerivAt_id x).const_add 1
      simpa [one_div] using h.log hx1
    have hd_num : HasDerivAt (fun t : ℝ ↦ 3 * (t ^ 2 + 6 * t)) (3 * (2 * x + 6)) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hlin : HasDerivAt (fun t : ℝ ↦ 6 * t) 6 x := by
        simpa using (hasDerivAt_id x).const_mul 6
      exact (hsq.add hlin).const_mul 3
    have hd_den : HasDerivAt (fun t : ℝ ↦ 2 * (3 + t) ^ 2) (4 * (3 + x)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 3 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add 3
      have h2 := h1.pow 2
      have h3 := h2.const_mul 2
      convert h3 using 1; ring
    have hden_ne : 2 * (3 + x) ^ 2 ≠ 0 := by positivity
    have hd2 := hd_num.div hd_den hden_ne
    convert hd1.sub hd2 using 1
    field_simp [hx1, hx3]
    ring
  have hg_mono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦
        (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
      rw [(hg_deriv x (interior_subset hx)).deriv]
      positivity
  have hg_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g x := by
    intro x hx
    have h0 : g 0 = 0 := by simp [g]
    simpa [h0] using hg_mono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) hx hx
  have hh_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt h (g x) x := by
    intro x hx
    have hx1 : 1 + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have hx3 : 3 + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have hd_id1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa [one_div] using hd_id1.log hx1
    have hd_prod : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x := hd_id1.mul hd_log
    have hd_num : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (6 * x) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hsq.const_mul 3 using 1; ring
    have hd_den : HasDerivAt (fun t : ℝ ↦ 2 * (3 + t)) 2 x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 3 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add 3
      convert h1.const_mul 2 using 1; ring
    have hd_frac := hd_num.div hd_den (by linarith [Set.mem_Ici.mp hx] : 2 * (3 + x) ≠ 0)
    have hcomb : HasDerivAt
        (fun t : ℝ ↦ (1 + t) * Real.log (1 + t) - t - 3 * t ^ 2 / (2 * (3 + t)))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 -
          (6 * x * (2 * (3 + x)) - 3 * x ^ 2 * 2) / (2 * (3 + x)) ^ 2) x :=
      (hd_prod.sub (hasDerivAt_id x)).sub hd_frac
    convert hcomb using 1
    dsimp only [g]
    field_simp [hx1, hx3]
    ring
  have hh_mono : MonotoneOn h (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦
        (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hh_deriv x (interior_subset hx)).deriv]
      exact hg_nn x (interior_subset hx)
  have hh0 : h 0 = 0 := by simp [h]
  have hge := hh_mono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) hε hε
  rw [hh0] at hge
  dsimp only [h] at hge
  linarith

/-- Lower Chernoff exponent bound: for all `0 ≤ ε < 1`,
`ε² / 2 + ε³ / 6 + ε⁴ / 12 ≤ (1 - ε) ln(1 - ε) + ε`. -/
theorem lower_chernoff_exponent_ge {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ε ^ 2 / 2 + ε ^ 3 / 6 + ε ^ 4 / 12 ≤ (1 - ε) * Real.log (1 - ε) + ε := by
  let g : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - x - x ^ 2 / 2 - x ^ 3 / 3
  let h : ℝ → ℝ := fun x ↦
    (1 - x) * Real.log (1 - x) + x - (x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 12)
  have hg_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (x ^ 3 / (1 - x)) x := by
    intro x hx
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    have hd_log : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) (1 / (1 - x)) x := by
      have h1 := (hd_sub.log hx1).neg
      convert h1 using 1; field_simp [hx1]
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      convert h1.div_const 2 using 1; ring
    have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      convert h1.div_const 3 using 1; ring
    have hcomb : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t) - t - t ^ 2 / 2 - t ^ 3 / 3)
        (1 / (1 - x) - 1 - x - x ^ 2) x :=
      ((hd_log.sub (hasDerivAt_id x)).sub hd2).sub hd3
    convert hcomb using 1
    field_simp [hx1]
    ring
  have hg_mono : MonotoneOn g (Set.Ico (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦
        (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm := interior_subset hx
      rw [(hg_deriv x hxm).deriv]
      exact div_nonneg (pow_nonneg hxm.1 3) (by linarith [hxm.2])
  have hg_nn : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ g x := by
    intro x hx
    have h0 : g 0 = 0 := by simp [g]
    simpa [h0] using hg_mono ⟨le_rfl, zero_lt_one⟩ hx hx.1
  have hh_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt h (g x) x := by
    intro x hx
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - x)) x :=
      hd_sub.log hx1
    have hd_prod := hd_sub.mul hd_log
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      convert h1.div_const 2 using 1; ring
    have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (x ^ 2 / 2) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      convert h1.div_const 6 using 1; ring
    have hd4 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 12) (x ^ 3 / 3) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
        simpa using hasDerivAt_pow 4 x
      convert h1.div_const 12 using 1; ring
    have hcomb : HasDerivAt
        (fun t : ℝ ↦ (1 - t) * Real.log (1 - t) + t - (t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12))
        ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x)) + 1 - (x + x ^ 2 / 2 + x ^ 3 / 3)) x :=
      (hd_prod.add (hasDerivAt_id x)).sub ((hd2.add hd3).add hd4)
    convert hcomb using 1
    dsimp only [g]
    field_simp [hx1]
    ring
  have hh_mono : MonotoneOn h (Set.Ico (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦
        (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hh_deriv x (interior_subset hx)).deriv]
      exact hg_nn x (interior_subset hx)
  have hh0 : h 0 = 0 := by simp [h]
  have hge := hh_mono ⟨le_rfl, zero_lt_one⟩ ⟨hε0, hε1⟩ hε0
  rw [hh0] at hge
  dsimp only [h] at hge
  linarith

private theorem exp_neg_le_inv_sum {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    {b : ℝ} (hb : 0 < b) (hsum : b ≤ ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) :
    Real.exp (-x) ≤ b⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hb (hsum.trans (Real.sum_le_exp_of_nonneg hx n))

private theorem exp_neg_nine_sevenths_add_three_halves_le :
    Real.exp (-(9 / 7 : ℝ)) + Real.exp (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
  have h1 : Real.exp (-(9 / 7 : ℝ)) ≤ (3616 / 1000 : ℝ)⁻¹ := by
    refine exp_neg_le_inv_sum (by norm_num) 8 (by norm_num) ?_
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have h2 : Real.exp (-(3 / 2 : ℝ)) ≤ (4477 / 1000 : ℝ)⁻¹ := by
    refine exp_neg_le_inv_sum (by norm_num) 7 (by norm_num) ?_
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  linarith [show (3616 / 1000 : ℝ)⁻¹ + (4477 / 1000 : ℝ)⁻¹ ≤ 1 / 2 by norm_num]

private theorem exp_neg_nine_eighths_add_nine_fifths_le :
    Real.exp (-(9 / 8 : ℝ)) + Real.exp (-(9 / 5 : ℝ)) ≤ 1 / 2 := by
  have h1 : Real.exp (-(9 / 8 : ℝ)) ≤ (3074 / 1000 : ℝ)⁻¹ := by
    refine exp_neg_le_inv_sum (by norm_num) 6 (by norm_num) ?_
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have h2 : Real.exp (-(9 / 5 : ℝ)) ≤ (5950 / 1000 : ℝ)⁻¹ := by
    refine exp_neg_le_inv_sum (by norm_num) 6 (by norm_num) ?_
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  linarith [show (3074 / 1000 : ℝ)⁻¹ + (5950 / 1000 : ℝ)⁻¹ ≤ 1 / 2 by norm_num]

private theorem tail_term_le_two_exp_mul_delta {d r : ℕ} {c δ : ℝ}
    (hr2 : 2 ≤ r) (hrd : r ≤ d) (hc : 1 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (r : ℝ) * Real.exp (-c * (Real.logb 2 (d : ℝ) + Real.log (1 / δ))) ≤
      2 * Real.exp (-c) * δ := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (hr2.trans hrd)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hr2)
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (by norm_num) hd2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_c : Real.log 2 ≤ c := (Real.log_two_lt_d9.le).trans (by linarith)
  have hslope : 1 - c / Real.log 2 ≤ 0 := by
    rw [sub_nonpos, one_le_div hlog2_pos]
    exact hlog2_le_c
  have hlogd : Real.log 2 ≤ Real.log (d : ℝ) := Real.log_le_log (by norm_num) hd2
  have hlog_r_le : Real.log (r : ℝ) ≤ Real.log (d : ℝ) :=
    Real.log_le_log hr_pos (by exact_mod_cast hrd)
  have hpart1 : (r : ℝ) * Real.exp (-c * Real.logb 2 (d : ℝ)) ≤ 2 * Real.exp (-c) := by
    have hlhs : (r : ℝ) * Real.exp (-c * Real.logb 2 (d : ℝ)) =
        Real.exp (Real.log (r : ℝ) - c * Real.logb 2 (d : ℝ)) := by
      rw [Real.exp_sub, Real.exp_log hr_pos, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]
    have hrhs : 2 * Real.exp (-c) = Real.exp (Real.log 2 - c) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num), div_eq_mul_inv, ← Real.exp_neg]
    rw [hlhs, hrhs]
    apply Real.exp_le_exp.mpr
    have hlogb : Real.logb 2 (d : ℝ) = Real.log (d : ℝ) / Real.log 2 := rfl
    rw [hlogb]
    have h1 : Real.log (r : ℝ) - c * (Real.log (d : ℝ) / Real.log 2) ≤
        (1 - c / Real.log 2) * Real.log (d : ℝ) := by
      have : (1 - c / Real.log 2) * Real.log (d : ℝ) =
          Real.log (d : ℝ) - c * (Real.log (d : ℝ) / Real.log 2) := by ring
      linarith
    have h2 : (1 - c / Real.log 2) * Real.log (d : ℝ) ≤
        (1 - c / Real.log 2) * Real.log 2 :=
      mul_le_mul_of_nonpos_left hlogd hslope
    have h3 : (1 - c / Real.log 2) * Real.log 2 = Real.log 2 - c := by
      field_simp [hlog2_pos.ne']
    linarith
  have hpart2 : Real.exp (-c * Real.log (1 / δ)) ≤ δ := by
    have hlog_inv : Real.log (1 / δ) = -Real.log δ := by
      rw [one_div, Real.log_inv]
    rw [hlog_inv, neg_mul_neg]
    have hlog_neg : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le hδ1.le
    calc
      Real.exp (c * Real.log δ) ≤ Real.exp (1 * Real.log δ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hc hlog_neg)
      _ = δ := by rw [one_mul, Real.exp_log hδ0]
  calc
    (r : ℝ) * Real.exp (-c * (Real.logb 2 (d : ℝ) + Real.log (1 / δ)))
      = ((r : ℝ) * Real.exp (-c * Real.logb 2 (d : ℝ))) *
          Real.exp (-c * Real.log (1 / δ)) := by
        rw [mul_add, Real.exp_add, mul_assoc]
    _ ≤ (2 * Real.exp (-c)) * δ :=
        mul_le_mul hpart1 hpart2 (Real.exp_pos _).le (by positivity)

/-! ### Sensitivity sampling distribution and Theorem 2 (`thm:coreset`, `main.tex:268-277`) -/

/-- Discrete sensitivity sampling distribution on `Fin n` (`main.tex:270`):
`p(i) = s_A(a_i) / rank(A)` (where `rank(A) = ∑ i, s_A(a_i)` by Lemma 3). -/
def sensitivityPMF {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (hA : A ≠ 0) : PMF (Fin n) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (sensitivity A i / (A.rank : ℝ))) (by
    have hr_pos : (0 : ℝ) < (A.rank : ℝ) := Nat.cast_pos.mpr (rank_pos_of_ne_zero hA)
    have hnn : ∀ i : Fin n, 0 ≤ sensitivity A i / (A.rank : ℝ) := fun i ↦
      div_nonneg (sensitivity_nonneg A i) hr_pos.le
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnn i), ← Finset.sum_div,
      sum_sensitivity_eq_rank A, div_self hr_pos.ne', ENNReal.ofReal_one])

/-- Probability mass of `sensitivityPMF A hA` at row `i`. -/
theorem sensitivityPMF_apply {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (hA : A ≠ 0)
    (i : Fin n) :
    sensitivityPMF A hA i = ENNReal.ofReal (sensitivity A i / (A.rank : ℝ)) := by
  rfl

/-- Real probability mass of `sensitivityPMF A hA` at row `i`. -/
theorem sensitivityPMF_toReal {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (hA : A ≠ 0)
    (i : Fin n) :
    (sensitivityPMF A hA i).toReal = sensitivity A i / (A.rank : ℝ) := by
  have hr_pos : (0 : ℝ) < (A.rank : ℝ) := Nat.cast_pos.mpr (rank_pos_of_ne_zero hA)
  rw [sensitivityPMF_apply, ENNReal.toReal_ofReal (div_nonneg (sensitivity_nonneg A i) hr_pos.le)]

/-- Support characterization for `sensitivityPMF`: `i` is in the support iff `0 < s_A(a_i)`. -/
theorem mem_support_sensitivityPMF_iff {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (hA : A ≠ 0)
    (i : Fin n) :
    i ∈ (sensitivityPMF A hA).support ↔ 0 < sensitivity A i := by
  have hr_pos : (0 : ℝ) < (A.rank : ℝ) := Nat.cast_pos.mpr (rank_pos_of_ne_zero hA)
  rw [PMF.mem_support_iff, sensitivityPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    div_pos_iff_of_pos_right hr_pos]

/-- Importance weights `w_j = rank(A) / (m · s_A(a_{idx j}))` for `m` sensitivity samples
(matching Theorem 2 and Algorithm 2 Line 458). -/
def coresetSampleWeights {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (idx : Fin m → Fin n) :
    Fin m → ℝ :=
  fun j ↦ (A.rank : ℝ) / ((m : ℝ) * sensitivity A (idx j))

/-- Entrywise formula for `coresetSampleWeights`. -/
theorem coresetSampleWeights_apply {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (idx : Fin m → Fin n) (j : Fin m) :
    coresetSampleWeights A idx j = (A.rank : ℝ) / ((m : ℝ) * sensitivity A (idx j)) := by
  rfl

/-- Scaled-row coreset matrix `C` with row `j` equal to `√(w_j) • a_{idx j}`. -/
def coresetSampleMatrix {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (idx : Fin m → Fin n) :
    Matrix (Fin m) (Fin d) ℝ :=
  scaledRowsMatrix (fun j ↦ rowVec A (idx j)) (coresetSampleWeights A idx)

/-- Matrix expansion of `coresetSampleMatrix`. -/
theorem coresetSampleMatrix_eq {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (idx : Fin m → Fin n) :
    coresetSampleMatrix A idx =
      scaledRowsMatrix (fun j ↦ rowVec A (idx j)) (coresetSampleWeights A idx) := by
  rfl

/-- Every row of `coresetSampleMatrix A idx` is a strictly positive scalar multiple of a row of
`A` whenever `A ≠ 0`, `m > 0`, and all sampled rows have positive sensitivity. -/
theorem coresetSampleMatrix_isWeightedSubset {n d m : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : A ≠ 0) (hm : 0 < m) (idx : Fin m → Fin n)
    (hpos : ∀ j : Fin m, 0 < sensitivity A (idx j)) :
    IsWeightedSubset A (coresetSampleMatrix A idx) := by
  rw [isWeightedSubset_iff]
  intro j
  have hr_pos : (0 : ℝ) < (A.rank : ℝ) := Nat.cast_pos.mpr (rank_pos_of_ne_zero hA)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hw_pos : 0 < coresetSampleWeights A idx j := by
    simp only [coresetSampleWeights]
    exact div_pos hr_pos (mul_pos hm_pos (hpos j))
  refine ⟨Real.sqrt (coresetSampleWeights A idx j), idx j, Real.sqrt_pos.mpr hw_pos, ?_⟩
  exact rowVec_scaledRowsMatrix _ _ j

/-- Helper connecting spectral approximation of the left-singular-vector Gram sum `S` to
`IsLinearSVDCoreset` and `IsWeightedLinearSVDCoreset`. -/
theorem isLinearSVDCoreset_of_thinSVD_spectral {n d m r : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin n) (Fin d) ℝ} (svd : ThinSVD A r) {ε : ℝ}
    (idx : Fin m → Fin n) (hpos : ∀ j : Fin m, 0 < sensitivity A (idx j))
    (hupper : (((1 + ε) • (1 : Matrix (Fin r) (Fin r) ℝ)) -
      ∑ j : Fin m, (coresetSampleWeights A idx j) •
        Matrix.vecMulVec (svd.U (idx j)) (svd.U (idx j))).PosSemidef)
    (hlower : (∑ j : Fin m, (coresetSampleWeights A idx j) •
        Matrix.vecMulVec (svd.U (idx j)) (svd.U (idx j)) -
      ((1 - ε) • (1 : Matrix (Fin r) (Fin r) ℝ))).PosSemidef) :
    IsLinearSVDCoreset A ε (coresetSampleMatrix A idx) ∧
      IsWeightedLinearSVDCoreset A ε (fun j ↦ rowVec A (idx j))
        (coresetSampleWeights A idx) := by
  have hw_nn : ∀ j : Fin m, 0 ≤ coresetSampleWeights A idx j := fun j ↦ by
    simp only [coresetSampleWeights]
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hpos j).le)
  have hlin : IsLinearSVDCoreset A ε (coresetSampleMatrix A idx) := by
    rw [isLinearSVDCoreset_iff_gram hd]
    intro v
    let z : Fin r → ℝ := Matrix.diagonal svd.singVals *ᵥ (svd.Vᵀ *ᵥ v)
    have hAv : A *ᵥ v = svd.U *ᵥ z := by
      have hf := congrArg (fun M ↦ M *ᵥ v) svd.factor_eq
      simpa only [z, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hf
    have hA_gram : dotProduct v ((Aᵀ * A) *ᵥ v) = dotProduct z z := by
      calc
        dotProduct v ((Aᵀ * A) *ᵥ v) = dotProduct (A *ᵥ v) (A *ᵥ v) := by
          simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose,
            dotProduct_comm]
        _ = dotProduct (svd.U *ᵥ z) (svd.U *ᵥ z) := by rw [hAv]
        _ = dotProduct z ((svd.Uᵀ * svd.U) *ᵥ z) := by
          simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose,
            dotProduct_comm]
        _ = dotProduct z z := by rw [svd.U_orthonormal, Matrix.one_mulVec]
    have hrow_dot : ∀ i : Fin n, dotProduct (A i) v = dotProduct (svd.U i) z := by
      intro i
      have h1 := congrFun hAv i
      simpa only [Matrix.mulVec] using h1
    let S : Matrix (Fin r) (Fin r) ℝ :=
      ∑ j : Fin m, (coresetSampleWeights A idx j) •
        Matrix.vecMulVec (svd.U (idx j)) (svd.U (idx j))
    have hC_gram :
        dotProduct v (((coresetSampleMatrix A idx)ᵀ * coresetSampleMatrix A idx) *ᵥ v) =
          dotProduct z (S *ᵥ z) := by
      have h1 : dotProduct v (((coresetSampleMatrix A idx)ᵀ * coresetSampleMatrix A idx) *ᵥ v) =
          ∑ j : Fin m, (coresetSampleWeights A idx j) * (dotProduct (A (idx j)) v) ^ 2 := by
        calc
          dotProduct v (((coresetSampleMatrix A idx)ᵀ * coresetSampleMatrix A idx) *ᵥ v)
            = dotProduct (coresetSampleMatrix A idx *ᵥ v) (coresetSampleMatrix A idx *ᵥ v) := by
              simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                Matrix.mulVec_transpose, dotProduct_comm]
          _ = ∑ j : Fin m, (coresetSampleMatrix A idx *ᵥ v) j ^ 2 := by
              simp [dotProduct, sq]
          _ = ∑ j : Fin m, (coresetSampleWeights A idx j) * (dotProduct (A (idx j)) v) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hCj : (coresetSampleMatrix A idx *ᵥ v) j =
                  Real.sqrt (coresetSampleWeights A idx j) * dotProduct (A (idx j)) v := by
                simp only [Matrix.mulVec, dotProduct, coresetSampleMatrix, scaledRowsMatrix_apply,
                  rowVec_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
              rw [hCj, mul_pow, Real.sq_sqrt (hw_nn j)]
      rw [h1]
      have h2 : dotProduct z (S *ᵥ z) =
          ∑ j : Fin m, (coresetSampleWeights A idx j) * (dotProduct (svd.U (idx j)) z) ^ 2 := by
        simp only [S, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hv : dotProduct z (Matrix.vecMulVec (svd.U (idx j)) (svd.U (idx j)) *ᵥ z) =
            (dotProduct (svd.U (idx j)) z) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hv]
      rw [h2]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hrow_dot (idx j)]
    have hup := hupper.dotProduct_mulVec_nonneg z
    have hlo := hlower.dotProduct_mulVec_nonneg z
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hup hlo
    rw [hA_gram, hC_gram]
    rw [abs_le]
    constructor <;> linarith
  exact ⟨hlin, (isLinearSVDCoreset_scaledRowsMatrix_iff A ε _ hw_nn).mp hlin⟩

/-- **Theorem 2 (`thm:coreset`, `main.tex:268-277`)**: let `A ∈ ℝ^{n × d}` (`d ≥ 1`,
`A ≠ 0`), `ε ∈ (0, 1]`, `δ ∈ (0, 1)`, and let `m ≥ (3 t / ε²) (log₂ d + ln(1 / δ))` where
`t = ∑ i, s_A(a_i) = rank(A)`. Drawing `m` i.i.d. rows from `sensitivityPMF A hA` and weighting
each sample `j` by `t / (m · s_A(a_{idx j}))` (equivalently scaling row `j` by `√(t / (m s))`)
produces an `ε`-coreset for linear hyperplanes with probability at least `1 - δ`. -/
theorem coreset_sampling_prob {n d m : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : A ≠ 0)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : 3 * (A.rank : ℝ) / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (1 / δ)) ≤ (m : ℝ)) :
    1 - δ ≤ ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ sensitivityPMF A hA)).toOuterMeasure
      { idx | IsLinearSVDCoreset A ε (coresetSampleMatrix A idx) ∧
        IsWeightedSubset A (coresetSampleMatrix A idx) ∧
        IsWeightedLinearSVDCoreset A ε (fun j ↦ rowVec A (idx j))
          (coresetSampleWeights A idx) }).toReal := by
  classical
  let r := A.rank
  have hr_pos : 0 < r := rank_pos_of_ne_zero hA
  have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hr_le_d : r ≤ d := by
    have := Matrix.rank_le_width A
    simpa [Fintype.card_fin] using this
  have hlogb_nn : 0 ≤ Real.logb 2 (d : ℝ) := by
    change 0 ≤ Real.log (d : ℝ) / Real.log 2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hd)) (Real.log_pos (by norm_num)).le
  have hlogδ_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hm_posR : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_posR
  obtain ⟨svd⟩ := exists_thinSVD A
  let p := sensitivityPMF A hA
  let P := Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p)
  let X : Fin n → Matrix (Fin r) (Fin r) ℝ := fun i ↦
    if sensitivity A i = 0 then 0
    else ((r : ℝ) / ((m : ℝ) * sensitivity A i)) • Matrix.vecMulVec (svd.U i) (svd.U i)
  have hX_eq_of_supp : ∀ i ∈ p.support,
      X i = ((r : ℝ) / ((m : ℝ) * sensitivity A i)) •
        Matrix.vecMulVec (svd.U i) (svd.U i) := by
    intro i hi
    have hsi : 0 < sensitivity A i := (mem_support_sensitivityPMF_iff A hA i).mp hi
    simp [X, hsi.ne']
  have hX_psd : ∀ i ∈ p.support, (X i).PosSemidef := by
    intro i hi
    rw [hX_eq_of_supp i hi]
    have hsi : 0 < sensitivity A i := (mem_support_sensitivityPMF_iff A hA i).mp hi
    refine smul_posSemidef (by positivity) ?_
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    · intro z
      have hsq : dotProduct z (Matrix.vecMulVec (svd.U i) (svd.U i) *ᵥ z) =
          (dotProduct (svd.U i) z) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      simpa only [star_trivial, hsq] using sq_nonneg (dotProduct (svd.U i) z)
  have hR_pos : (0 : ℝ) < (r : ℝ) / (m : ℝ) := div_pos hr_posR hm_posR
  have hX_le : ∀ i ∈ p.support,
      (((r : ℝ) / (m : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ) - X i).PosSemidef := by
    intro i hi
    rw [hX_eq_of_supp i hi]
    have hsi : 0 < sensitivity A i := (mem_support_sensitivityPMF_iff A hA i).mp hi
    have hsi_eq : sensitivity A i = ∑ k : Fin r, (svd.U i k) ^ 2 :=
      sensitivity_eq_sum_sq_row svd i
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · ext a b
      simp [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]
    · intro z
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hsq : dotProduct z (Matrix.vecMulVec (svd.U i) (svd.U i) *ᵥ z) =
          (dotProduct (svd.U i) z) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hsq]
      have hcs : (dotProduct (svd.U i) z) ^ 2 ≤ sensitivity A i * dotProduct z z := by
        rw [hsi_eq]
        simpa only [dotProduct, sq] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (svd.U i) z
      have hdiv : (r : ℝ) / ((m : ℝ) * sensitivity A i) * (dotProduct (svd.U i) z) ^ 2 ≤
          (r : ℝ) / (m : ℝ) * dotProduct z z := by
        calc
          (r : ℝ) / ((m : ℝ) * sensitivity A i) * (dotProduct (svd.U i) z) ^ 2
            ≤ (r : ℝ) / ((m : ℝ) * sensitivity A i) * (sensitivity A i * dotProduct z z) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = (r : ℝ) / (m : ℝ) * dotProduct z z := by
              field_simp [hm_posR.ne', hsi.ne']
      linarith
  have hmean : ∑ i : Fin n, (p i).toReal • X i =
      ((1 : ℝ) / (m : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hterm : ∀ i : Fin n, (p i).toReal * X i a b =
        (1 / (m : ℝ)) * (svd.U i a * svd.U i b) := by
      intro i
      rw [sensitivityPMF_toReal]
      by_cases hsi : sensitivity A i = 0
      · have hU0 : ∀ k : Fin r, svd.U i k = 0 := by
          have hsum := sensitivity_eq_sum_sq_row svd i
          rw [hsi] at hsum
          intro k
          have hsq0 : (svd.U i k) ^ 2 = 0 :=
            le_antisymm (hsum ▸ Finset.single_le_sum (f := fun j ↦ (svd.U i j) ^ 2)
              (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)) (sq_nonneg _)
          exact sq_eq_zero_iff.mp hsq0
        simp [X, hsi, hU0 a]
      · simp only [X, hsi, ↓reduceIte, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
        have hr_ne : (A.rank : ℝ) ≠ 0 := hr_posR.ne'
        dsimp only [r]
        field_simp [hr_ne, hm_posR.ne', hsi]
    simp_rw [hterm, ← Finset.mul_sum]
    have horth : ∑ i : Fin n, svd.U i a * svd.U i b = (1 : Matrix (Fin r) (Fin r) ℝ) a b := by
      have h := congrFun (congrFun svd.U_orthonormal a) b
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
    rw [horth]
  -- Reduce to bounding the failure probability by `δ`.
  let Good : Set (Fin m → Fin n) :=
    { idx | IsLinearSVDCoreset A ε (coresetSampleMatrix A idx) ∧
      IsWeightedSubset A (coresetSampleMatrix A idx) ∧
      IsWeightedLinearSVDCoreset A ε (fun j ↦ rowVec A (idx j)) (coresetSampleWeights A idx) }
  suffices hfail : (P.toOuterMeasure Goodᶜ).toReal ≤ δ by
    linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P Good]
  -- Case 1: `r = 1` is exact deterministically on the support of `P`.
  by_cases hr1 : r = 1
  · have hzero : (P.toOuterMeasure Goodᶜ).toReal = 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      by_cases hidx : idx ∈ P.support
      · have hsupp : ∀ j : Fin m, 0 < sensitivity A (idx j) := fun j ↦
          (mem_support_sensitivityPMF_iff A hA (idx j)).mp
            ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hidx j)
        have hS_eq_one : ∑ j : Fin m, (coresetSampleWeights A idx j) •
            Matrix.vecMulVec (svd.U (idx j)) (svd.U (idx j)) = 1 := by
          ext a b
          have ha : a = b := Fin.ext (by omega)
          subst ha
          simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
            Matrix.one_apply_eq, coresetSampleWeights]
          have hterm : ∀ j : Fin m,
              (A.rank : ℝ) / ((m : ℝ) * sensitivity A (idx j)) *
                  (svd.U (idx j) a * svd.U (idx j) a) =
                1 / (m : ℝ) := by
            intro j
            have hsi_eq : sensitivity A (idx j) = (svd.U (idx j) a) ^ 2 := by
              rw [sensitivity_eq_sum_sq_row svd (idx j)]
              have hall_eq : ∀ x : Fin A.rank, x = a := fun x ↦
                Fin.ext (by omega)
              rw [Finset.sum_eq_single a (fun x _ hx ↦ (hx (hall_eq x)).elim)
                (fun h ↦ (h (Finset.mem_univ a)).elim)]
            have hsi_pos := hsupp j
            have hr1R : (A.rank : ℝ) = 1 := by exact_mod_cast hr1
            rw [hr1R, ← sq, ← hsi_eq]
            field_simp [hm_posR.ne', hsi_pos.ne']
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_posR.ne']
        have hup : (((1 + ε) • (1 : Matrix (Fin r) (Fin r) ℝ)) -
            ∑ j : Fin m, (coresetSampleWeights A idx j) •
              Matrix.vecMulVec (svd.U (idx j)) (svd.U (idx j))).PosSemidef := by
          rw [hS_eq_one, add_smul, one_smul, add_sub_cancel_left]
          exact smul_posSemidef hε0.le Matrix.PosSemidef.one
        have hlo : (∑ j : Fin m, (coresetSampleWeights A idx j) •
              Matrix.vecMulVec (svd.U (idx j)) (svd.U (idx j)) -
            ((1 - ε) • (1 : Matrix (Fin r) (Fin r) ℝ))).PosSemidef := by
          rw [hS_eq_one, sub_smul, one_smul, sub_sub_cancel]
          exact smul_posSemidef hε0.le Matrix.PosSemidef.one
        have hgood := isLinearSVDCoreset_of_thinSVD_spectral hd svd idx hsupp hup hlo
        have hmem : idx ∈ Good :=
          ⟨hgood.1, coresetSampleMatrix_isWeightedSubset hA hm_pos idx hsupp, hgood.2⟩
        simp [Set.mem_compl_iff, hmem]
      · rw [pmf_toReal_eq_zero_of_not_mem_support P hidx, zero_mul]
    linarith
  -- Case 2: `2 ≤ r ≤ d`.
  have hr2 : 2 ≤ r := by omega
  let BadU : Set (Fin m → Fin n) :=
    { idx | ¬ (((1 + ε) * ((m : ℝ) * ((1 : ℝ) / (m : ℝ)))) •
      (1 : Matrix (Fin r) (Fin r) ℝ) - ∑ j : Fin m, X (idx j)).PosSemidef }
  let BadL : Set (Fin m → Fin n) :=
    { idx | ¬ (∑ j : Fin m, X (idx j) -
      ((1 - ε) * ((m : ℝ) * ((1 : ℝ) / (m : ℝ)))) •
      (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef }
  have hsub_union : ∀ idx ∈ P.support, idx ∈ Goodᶜ → idx ∈ BadU ∪ BadL := by
    intro idx hidx hnot
    by_contra hneither
    rw [Set.mem_union, not_or] at hneither
    have hsupp : ∀ j : Fin m, 0 < sensitivity A (idx j) := fun j ↦
      (mem_support_sensitivityPMF_iff A hA (idx j)).mp
        ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hidx j)
    have hsum_eq : ∑ j : Fin m, X (idx j) =
        ∑ j : Fin m, (coresetSampleWeights A idx j) •
          Matrix.vecMulVec (svd.U (idx j)) (svd.U (idx j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact hX_eq_of_supp (idx j) ((mem_support_sensitivityPMF_iff A hA _).mpr (hsupp j))
    have hm1 : (m : ℝ) * ((1 : ℝ) / (m : ℝ)) = 1 := by field_simp [hm_posR.ne']
    have hup : (((1 + ε) • (1 : Matrix (Fin r) (Fin r) ℝ)) -
        ∑ j : Fin m, (coresetSampleWeights A idx j) •
          Matrix.vecMulVec (svd.U (idx j)) (svd.U (idx j))).PosSemidef := by
      have h := hneither.1
      simp only [BadU, Set.mem_ofPred_eq, not_not, hm1, mul_one, hsum_eq] at h
      exact h
    have hlo : (∑ j : Fin m, (coresetSampleWeights A idx j) •
          Matrix.vecMulVec (svd.U (idx j)) (svd.U (idx j)) -
        ((1 - ε) • (1 : Matrix (Fin r) (Fin r) ℝ))).PosSemidef := by
      have h := hneither.2
      simp only [BadL, Set.mem_ofPred_eq, not_not, hm1, mul_one, hsum_eq] at h
      exact h
    have hgood := isLinearSVDCoreset_of_thinSVD_spectral hd svd idx hsupp hup hlo
    exact hnot ⟨hgood.1, coresetSampleMatrix_isWeightedSubset hA hm_pos idx hsupp, hgood.2⟩
  have hfail_le_union :
      (P.toOuterMeasure Goodᶜ).toReal ≤
        (P.toOuterMeasure BadU).toReal + (P.toOuterMeasure BadL).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
      Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
      Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun idx _ ↦ ?_
    by_cases hidx : idx ∈ P.support
    · have hp_nn : 0 ≤ (P idx).toReal := ENNReal.toReal_nonneg
      by_cases h1 : idx ∈ Goodᶜ
      · rcases hsub_union idx hidx h1 with h2 | h3
        · by_cases h3 : idx ∈ BadL <;> simp [h1, h2, h3, hp_nn]
        · by_cases h2 : idx ∈ BadU <;> simp [h1, h2, h3, hp_nn]
      · by_cases h2 : idx ∈ BadU <;> by_cases h3 : idx ∈ BadL <;>
          simp [h1, h2, h3, hp_nn]
    · rw [pmf_toReal_eq_zero_of_not_mem_support P hidx]
      simp
  have hratio :
      3 / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (1 / δ)) ≤ (m : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hr_posR]
    calc
      3 / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (1 / δ)) * (r : ℝ)
        = 3 * (r : ℝ) / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (1 / δ)) := by ring
      _ ≤ (m : ℝ) := hm
  have hMdivR :
      (m : ℝ) * ((1 : ℝ) / (m : ℝ)) / ((r : ℝ) / (m : ℝ)) = (m : ℝ) / (r : ℝ) := by
    field_simp [hm_posR.ne', hr_posR.ne']
  have hupper_tail :
      (P.toOuterMeasure BadU).toReal ≤
        (r : ℝ) * Real.exp (-((m : ℝ) / (r : ℝ)) * ((1 + ε) * Real.log (1 + ε) - ε)) := by
    have h := matrix_chernoff_upper p X hR_pos hε0 hX_psd hX_le hmean m
    simpa only [P, BadU, hMdivR] using h
  -- Split on `ε = 1` vs `ε < 1`, and for `ε < 1` split at `ε = 1 / 2`.
  rcases eq_or_lt_of_le hε1 with rfl | hε_lt
  · have hBadL_zero : (P.toOuterMeasure BadL).toReal = 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      by_cases hidx : idx ∈ P.support
      · have hS_psd : (∑ j : Fin m, X (idx j)).PosSemidef :=
          sum_posSemidef Finset.univ _ fun j _ ↦
            hX_psd (idx j) ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hidx j)
        have hnotL : idx ∉ BadL := by
          simp [BadL, hS_psd]
        simp [hnotL]
      · rw [pmf_toReal_eq_zero_of_not_mem_support P hidx, zero_mul]
    have hup_exp : (9 / 8 : ℝ) * (Real.logb 2 (d : ℝ) + Real.log (1 / δ)) ≤
        ((m : ℝ) / (r : ℝ)) * ((1 + (1 : ℝ)) * Real.log (1 + (1 : ℝ)) - 1) := by
      have hexp := upper_chernoff_exponent_ge (ε := 1) (by norm_num)
      have h38 : (3 / 8 : ℝ) ≤ (1 + (1 : ℝ)) * Real.log (1 + (1 : ℝ)) - 1 := by
        linarith [show (3 * (1 : ℝ) ^ 2 / (2 * (3 + 1)) : ℝ) = 3 / 8 by norm_num]
      calc
        (9 / 8 : ℝ) * (Real.logb 2 (d : ℝ) + Real.log (1 / δ))
          = (3 / (1 : ℝ) ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (1 / δ))) * (3 / 8) := by ring
        _ ≤ ((m : ℝ) / (r : ℝ)) * ((1 + (1 : ℝ)) * Real.log (1 + (1 : ℝ)) - 1) :=
          mul_le_mul hratio h38 (by norm_num) (div_nonneg (Nat.cast_nonneg _) hr_posR.le)
    have htail1 :
        (r : ℝ) * Real.exp
            (-((m : ℝ) / (r : ℝ)) * ((1 + (1 : ℝ)) * Real.log (1 + (1 : ℝ)) - 1)) ≤
          2 * Real.exp (-(9 / 8 : ℝ)) * δ := by
      calc
        (r : ℝ) * Real.exp
              (-((m : ℝ) / (r : ℝ)) * ((1 + (1 : ℝ)) * Real.log (1 + (1 : ℝ)) - 1))
          ≤ (r : ℝ) * Real.exp
              (-(9 / 8 : ℝ) * (Real.logb 2 (d : ℝ) + Real.log (1 / δ))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg r)
        _ ≤ 2 * Real.exp (-(9 / 8 : ℝ)) * δ :=
            tail_term_le_two_exp_mul_delta hr2 hr_le_d (by norm_num) hδ0 hδ1
    have hexp_half : Real.exp (-(9 / 8 : ℝ)) ≤ 1 / 2 := by
      linarith [exp_neg_nine_eighths_add_nine_fifths_le, Real.exp_pos (-(9 / 5 : ℝ))]
    calc
      (P.toOuterMeasure Goodᶜ).toReal ≤ (P.toOuterMeasure BadU).toReal + 0 := by
        rw [← hBadL_zero]; exact hfail_le_union
      _ ≤ 2 * Real.exp (-(9 / 8 : ℝ)) * δ := by linarith [hupper_tail, htail1]
      _ ≤ 2 * (1 / 2) * δ := by nlinarith
      _ = δ := by ring
  · have hlower_tail :
        (P.toOuterMeasure BadL).toReal ≤
          (r : ℝ) *
            Real.exp (-((m : ℝ) / (r : ℝ)) * ((1 - ε) * Real.log (1 - ε) + ε)) := by
      have h := matrix_chernoff_lower p X hR_pos hε0 hε_lt hX_psd hX_le hmean m
      simpa only [P, BadL, hMdivR] using h
    by_cases hhalf : ε ≤ 1 / 2
    · have hf : 3 / 7 * ε ^ 2 ≤ (1 + ε) * Real.log (1 + ε) - ε := by
        have h1 := upper_chernoff_exponent_ge hε0.le
        have h2 : 3 / 7 * ε ^ 2 ≤ 3 * ε ^ 2 / (2 * (3 + ε)) := by
          rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (3 + ε))]
          nlinarith [sq_nonneg ε]
        linarith
      have hg : 1 / 2 * ε ^ 2 ≤ (1 - ε) * Real.log (1 - ε) + ε := by
        have h1 := lower_chernoff_exponent_ge hε0.le hε_lt
        nlinarith [pow_nonneg hε0.le 3, pow_nonneg hε0.le 4]
      have hup_exp : (9 / 7 : ℝ) * (Real.logb 2 (d : ℝ) + Real.log (1 / δ)) ≤
          ((m : ℝ) / (r : ℝ)) * ((1 + ε) * Real.log (1 + ε) - ε) := by
        calc
          (9 / 7 : ℝ) * (Real.logb 2 (d : ℝ) + Real.log (1 / δ))
            = (3 / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (1 / δ))) * (3 / 7 * ε ^ 2) := by
              field_simp [hε0.ne']; ring
          _ ≤ ((m : ℝ) / (r : ℝ)) * ((1 + ε) * Real.log (1 + ε) - ε) :=
            mul_le_mul hratio hf (by positivity) (div_nonneg (Nat.cast_nonneg _) hr_posR.le)
      have hlo_exp : (3 / 2 : ℝ) * (Real.logb 2 (d : ℝ) + Real.log (1 / δ)) ≤
          ((m : ℝ) / (r : ℝ)) * ((1 - ε) * Real.log (1 - ε) + ε) := by
        calc
          (3 / 2 : ℝ) * (Real.logb 2 (d : ℝ) + Real.log (1 / δ))
            = (3 / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (1 / δ))) * (1 / 2 * ε ^ 2) := by
              field_simp [hε0.ne']
          _ ≤ ((m : ℝ) / (r : ℝ)) * ((1 - ε) * Real.log (1 - ε) + ε) :=
            mul_le_mul hratio hg (by positivity) (div_nonneg (Nat.cast_nonneg _) hr_posR.le)
      have htU : (P.toOuterMeasure BadU).toReal ≤ 2 * Real.exp (-(9 / 7 : ℝ)) * δ := by
        calc
          (P.toOuterMeasure BadU).toReal
            ≤ (r : ℝ) *
                Real.exp (-((m : ℝ) / (r : ℝ)) * ((1 + ε) * Real.log (1 + ε) - ε)) :=
              hupper_tail
          _ ≤ (r : ℝ) *
                Real.exp (-(9 / 7 : ℝ) * (Real.logb 2 (d : ℝ) + Real.log (1 / δ))) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg r)
          _ ≤ 2 * Real.exp (-(9 / 7 : ℝ)) * δ :=
              tail_term_le_two_exp_mul_delta hr2 hr_le_d (by norm_num) hδ0 hδ1
      have htL : (P.toOuterMeasure BadL).toReal ≤ 2 * Real.exp (-(3 / 2 : ℝ)) * δ := by
        calc
          (P.toOuterMeasure BadL).toReal
            ≤ (r : ℝ) *
                Real.exp (-((m : ℝ) / (r : ℝ)) * ((1 - ε) * Real.log (1 - ε) + ε)) :=
              hlower_tail
          _ ≤ (r : ℝ) *
                Real.exp (-(3 / 2 : ℝ) * (Real.logb 2 (d : ℝ) + Real.log (1 / δ))) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg r)
          _ ≤ 2 * Real.exp (-(3 / 2 : ℝ)) * δ :=
              tail_term_le_two_exp_mul_delta hr2 hr_le_d (by norm_num) hδ0 hδ1
      have hsum_exp := exp_neg_nine_sevenths_add_three_halves_le
      calc
        (P.toOuterMeasure Goodᶜ).toReal
          ≤ 2 * (Real.exp (-(9 / 7 : ℝ)) + Real.exp (-(3 / 2 : ℝ))) * δ := by linarith
        _ ≤ 2 * (1 / 2) * δ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_exp (by norm_num)) hδ0.le
        _ = δ := by ring
    · push Not at hhalf
      have hf : 3 / 8 * ε ^ 2 ≤ (1 + ε) * Real.log (1 + ε) - ε := by
        have h1 := upper_chernoff_exponent_ge hε0.le
        have h2 : 3 / 8 * ε ^ 2 ≤ 3 * ε ^ 2 / (2 * (3 + ε)) := by
          rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (3 + ε))]
          nlinarith [sq_nonneg ε]
        linarith
      have hg : 3 / 5 * ε ^ 2 ≤ (1 - ε) * Real.log (1 - ε) + ε := by
        have h1 := lower_chernoff_exponent_ge hε0.le hε_lt
        have hpoly : 3 / 5 * ε ^ 2 ≤ ε ^ 2 / 2 + ε ^ 3 / 6 + ε ^ 4 / 12 := by
          have hfact : ε ^ 2 / 2 + ε ^ 3 / 6 + ε ^ 4 / 12 - 3 / 5 * ε ^ 2 =
              ε ^ 2 * (ε ^ 2 / 12 + ε / 6 - 1 / 10) := by ring
          have hpos2 : 0 ≤ ε ^ 2 / 12 + ε / 6 - 1 / 10 := by nlinarith
          nlinarith [sq_nonneg ε]
        linarith
      have hup_exp : (9 / 8 : ℝ) * (Real.logb 2 (d : ℝ) + Real.log (1 / δ)) ≤
          ((m : ℝ) / (r : ℝ)) * ((1 + ε) * Real.log (1 + ε) - ε) := by
        calc
          (9 / 8 : ℝ) * (Real.logb 2 (d : ℝ) + Real.log (1 / δ))
            = (3 / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (1 / δ))) * (3 / 8 * ε ^ 2) := by
              field_simp [hε0.ne']; ring
          _ ≤ ((m : ℝ) / (r : ℝ)) * ((1 + ε) * Real.log (1 + ε) - ε) :=
            mul_le_mul hratio hf (by positivity) (div_nonneg (Nat.cast_nonneg _) hr_posR.le)
      have hlo_exp : (9 / 5 : ℝ) * (Real.logb 2 (d : ℝ) + Real.log (1 / δ)) ≤
          ((m : ℝ) / (r : ℝ)) * ((1 - ε) * Real.log (1 - ε) + ε) := by
        calc
          (9 / 5 : ℝ) * (Real.logb 2 (d : ℝ) + Real.log (1 / δ))
            = (3 / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (1 / δ))) * (3 / 5 * ε ^ 2) := by
              field_simp [hε0.ne']; ring
          _ ≤ ((m : ℝ) / (r : ℝ)) * ((1 - ε) * Real.log (1 - ε) + ε) :=
            mul_le_mul hratio hg (by positivity) (div_nonneg (Nat.cast_nonneg _) hr_posR.le)
      have htU : (P.toOuterMeasure BadU).toReal ≤ 2 * Real.exp (-(9 / 8 : ℝ)) * δ := by
        calc
          (P.toOuterMeasure BadU).toReal
            ≤ (r : ℝ) *
                Real.exp (-((m : ℝ) / (r : ℝ)) * ((1 + ε) * Real.log (1 + ε) - ε)) :=
              hupper_tail
          _ ≤ (r : ℝ) *
                Real.exp (-(9 / 8 : ℝ) * (Real.logb 2 (d : ℝ) + Real.log (1 / δ))) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg r)
          _ ≤ 2 * Real.exp (-(9 / 8 : ℝ)) * δ :=
              tail_term_le_two_exp_mul_delta hr2 hr_le_d (by norm_num) hδ0 hδ1
      have htL : (P.toOuterMeasure BadL).toReal ≤ 2 * Real.exp (-(9 / 5 : ℝ)) * δ := by
        calc
          (P.toOuterMeasure BadL).toReal
            ≤ (r : ℝ) *
                Real.exp (-((m : ℝ) / (r : ℝ)) * ((1 - ε) * Real.log (1 - ε) + ε)) :=
              hlower_tail
          _ ≤ (r : ℝ) *
                Real.exp (-(9 / 5 : ℝ) * (Real.logb 2 (d : ℝ) + Real.log (1 / δ))) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg r)
          _ ≤ 2 * Real.exp (-(9 / 5 : ℝ)) * δ :=
              tail_term_le_two_exp_mul_delta hr2 hr_le_d (by norm_num) hδ0 hδ1
      have hsum_exp := exp_neg_nine_eighths_add_nine_fifths_le
      calc
        (P.toOuterMeasure Goodᶜ).toReal
          ≤ 2 * (Real.exp (-(9 / 8 : ℝ)) + Real.exp (-(9 / 5 : ℝ))) * δ := by linarith
        _ ≤ 2 * (1 / 2) * δ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_exp (by norm_num)) hδ0.le
        _ = δ := by ring

/-- The homogeneous lift `liftMatrix A ∈ ℝ^{n × (d+1)}` is always nonzero when `1 ≤ n`. -/
theorem liftMatrix_ne_zero {n d : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin d) ℝ) :
    liftMatrix A ≠ 0 := by
  intro h0
  have h := congrFun (congrFun h0 ⟨0, hn⟩) (Fin.last d)
  simp only [liftMatrix_apply_last, Matrix.zero_apply] at h
  norm_num at h

/-- **Affine-hyperplane coreset theorem via homogeneous lift** (`main.tex:599`):
sampling `m ≥ (3 rank(liftMatrix A) / ε²) (log₂(d + 1) + ln(1 / δ))` rows from
`sensitivityPMF (liftMatrix A)` with weights `coresetSampleWeights (liftMatrix A) idx` yields a
weighted `ε`-coreset for all affine hyperplanes in `ℝ^d` with probability at least `1 - δ`. -/
theorem coreset_sampling_affine_prob {n d m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (A : Matrix (Fin n) (Fin d) ℝ) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : 3 * ((liftMatrix A).rank : ℝ) / ε ^ 2 *
        (Real.logb 2 ((d + 1 : ℕ) : ℝ) + Real.log (1 / δ)) ≤ (m : ℝ)) :
    1 - δ ≤ ((Cslib.Probability.PMF.pi
        (fun _ : Fin m ↦ sensitivityPMF (liftMatrix A) (liftMatrix_ne_zero hn A))).toOuterMeasure
      { idx | IsWeightedAffineSVDCoreset A ε (fun j ↦ rowVec A (idx j))
        (coresetSampleWeights (liftMatrix A) idx) }).toReal := by
  have hbase := coreset_sampling_prob (Nat.le_add_left 1 d) (liftMatrix_ne_zero hn A)
    hε0 hε1 hδ0 hδ1 hm
  refine hbase.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_)
  intro idx hidx
  have hw := hidx.2.2
  simp only [Set.mem_ofPred_eq] at hw ⊢
  refine isWeightedAffineSVDCoreset_of_lifted hd A ε _ _ ?_
  simpa only [rowVec_liftMatrix] using hw

end

end Papers.arxiv_2002_06296
