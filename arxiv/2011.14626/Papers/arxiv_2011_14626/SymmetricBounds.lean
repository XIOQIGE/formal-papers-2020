module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, Frank de Hoog, "Low rank
   approximation of positive semi-definite symmetric matrices using Gaussian elimination and
   volume sampling", arXiv:2011.14626, https://arxiv.org/abs/2011.14626. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2011_14626.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Symmetric Polynomial Ratios, Eigenvalue Bounds, and Superadditivity

Finite-dimensional symmetric polynomial identities, ratio upper bounds, explicit geometric-spectrum
evaluations, Marcus–Lopes superadditivity, ratio monotonicity, and dyadic piecewise-constant bounds
for Section 3 of `arXiv:2011.14626v1` (`arXiv:2011.14626`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2011.14626».principalMinorSum_diagonal_eq_esymmVec`,
  `Papers.«arxiv-2011.14626».principalMinorSum_eq_esymmVec_sortedEigenvalues`: Orthogonal
  invariance identifying principal minor sums `c_k(M)` with `e_k(λ_1, …, λ_n)`.
* `Papers.«arxiv-2011.14626».esymmVec_succ_le_mul_tail_sum`,
  `Papers.«arxiv-2011.14626».esymmVec_succ_le_mul_esymmVec_one_tail`,
  `Papers.«arxiv-2011.14626».esymmVec_sortedEigenvalues_div_le_optimal`: Simple upper bound
  `e_{k+1}(λ) ≤ e_k(λ) ∑_{i > k} λ_i` and optimal nuclear-norm error bound on `e_{k+1} / e_k`.
* `Papers.«arxiv-2011.14626».geomEigenvalues`, `Papers.«arxiv-2011.14626».esymmVec_geomEigenvalues`,
  `Papers.«arxiv-2011.14626».esymmVec_geomEigenvalues_of_le`,
  `Papers.«arxiv-2011.14626».esymmVec_geomEigenvalues_succ_div`,
  `Papers.«arxiv-2011.14626».mul_esymmVec_geomEigenvalues_succ_div_eq`: Closed-form Gaussian
  product for geometric eigenvalues `(1, q, …, q^{n-1})` and consecutive ratio identities.
* `Papers.«arxiv-2011.14626».esymmVec_div_add_ge`, `Papers.«arxiv-2011.14626».esymmVec_div_mono`:
  Marcus–Lopes superadditivity and componentwise monotonicity of `e_{k+1}(λ) / e_k(λ)`.
* `Papers.«arxiv-2011.14626».invSqEigenvalues`, `Papers.«arxiv-2011.14626».dyadicPiecewiseUpper`,
  `Papers.«arxiv-2011.14626».dyadic_decomp_unique`,
  `Papers.«arxiv-2011.14626».esymmVec_invSqEigenvalues_div_le`: Inverse-square spectrum `1 / i^2`,
  unique dyadic index decomposition, and dyadic piecewise-constant ratio upper bound.

## Source correspondence

* `main.tex` (`arXiv:2011.14626v1`), Section 3, lines 183–253 and
  293–302 (Proposition 3, Proposition 4 / Eq. (9), Lemma 8, Figure 1 `pwlambda.tex`).

## Formalization Notes

* `main.tex`, line 204 (`arXiv:2011.14626v1`): the dyadic block
  index range is printed as `j = 1, …, 2^l - 1`, omitting every power-of-two index `i = 2^l`
  (`counterexample_dyadic_index_line204`); the unique dyadic decomposition matching Figure 1
  (`pwlambda.tex`) uses `j = 0, …, 2^l - 1` (`dyadic_decomp_unique`).
* `main.tex`, line 251 (`arXiv:2011.14626v1`): the second displayed
  geometric-spectrum identity writes `(q^k + ⋯ + q^n)` instead of `(q^k + ⋯ + q^{n-1})`
  (`counterexample_geomEigenvalues_line251`; repaired in
  `mul_esymmVec_geomEigenvalues_succ_div_eq`).
-/

public section

namespace Papers.arxiv_2011_14626

open Matrix BigOperators

/-! ### Spectral invariance of principal minor sums (`main.tex:185-187`) -/

/-- For a diagonal matrix `diagonal lam`, the sum of degree-`k` principal minors equals the
degree-`k` elementary symmetric polynomial `esymmVec k lam`. -/
theorem principalMinorSum_diagonal_eq_esymmVec {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) :
    (diagonal lam).principalMinorSum k = esymmVec k lam := by
  rw [Matrix.principalMinorSum_def, esymmVec_eq_sum_powersetCard]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.principalMinor_def, Matrix.det_submatrix_diagonal lam Subtype.val_injective]
  exact s.prod_coe_sort lam

/-- For any real symmetric `n × n` matrix `M`, the sum of its `k × k` principal minors equals the
degree-`k` elementary symmetric polynomial of its nonincreasingly ordered eigenvalues. -/
theorem principalMinorSum_eq_esymmVec_sortedEigenvalues {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (k : ℕ) :
    M.principalMinorSum k = esymmVec k (sortedEigenvalues hM) := by
  let U : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    ⟨sortedEigenvectorOrthogonal hM, (sortedEigenvectorOrthogonal hM)ᵀ,
      sortedEigenvectorOrthogonal_mul_transpose_self hM,
      sortedEigenvectorOrthogonal_transpose_mul_self hM⟩
  have hconj : M = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal (sortedEigenvalues hM) *
      (U⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) := spectral_decomp_sorted hM
  conv_lhs => rw [hconj]
  rw [Matrix.principalMinorSum_units_conj U (diagonal (sortedEigenvalues hM)) k,
    principalMinorSum_diagonal_eq_esymmVec]

/-! ### Nonnegativity, recursion, and simple tail-sum upper bound (`main.tex:210-221`) -/

/-- Elementary symmetric polynomials of nonnegative vectors are nonnegative. -/
theorem esymmVec_nonneg {n : ℕ} (k : ℕ) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    0 ≤ esymmVec k lam := by
  rw [esymmVec_eq_sum_powersetCard]
  exact Finset.sum_nonneg fun s _ ↦ Finset.prod_nonneg fun i _ ↦ hlam i

/-- Componentwise monotonicity of `esymmVec k` on nonnegative vectors. -/
theorem esymmVec_mono {n : ℕ} (k : ℕ) {lam mu : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hle : ∀ i, lam i ≤ mu i) :
    esymmVec k lam ≤ esymmVec k mu := by
  rw [esymmVec_eq_sum_powersetCard, esymmVec_eq_sum_powersetCard]
  exact Finset.sum_le_sum fun s _ ↦ Finset.prod_le_prod₀ (fun i _ ↦ hlam i) (fun i _ ↦ hle i)

/-- Strict positivity of `esymmVec k lam` when `k ≤ n` and every entry of `lam` is positive. -/
theorem esymmVec_pos_of_pos {n k : ℕ} (hk : k ≤ n) {lam : Fin n → ℝ} (hpos : ∀ i, 0 < lam i) :
    0 < esymmVec k lam := by
  rw [esymmVec_eq_sum_powersetCard]
  have hne : ((Finset.univ : Finset (Fin n)).powersetCard k).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  rcases hne with ⟨s₀, hs₀⟩
  exact lt_of_lt_of_le (Finset.prod_pos fun i _ ↦ hpos i)
    (Finset.single_le_sum (f := fun s : Finset (Fin n) ↦ ∏ i ∈ s, lam i)
      (fun s _ ↦ Finset.prod_nonneg fun i _ ↦ (hpos i).le) hs₀)

/-- Splitting recursion for `esymmVec (k + 1)` on `Fin (m + 1)` separating `Fin.last m` from the
initial `m` entries `lam ∘ Fin.castSucc`. -/
theorem esymmVec_fin_succ_snoc {m : ℕ} (k : ℕ) (lam : Fin (m + 1) → ℝ) :
    esymmVec (k + 1) lam =
      esymmVec k (lam ∘ Fin.castSucc) * lam (Fin.last m) +
        esymmVec (k + 1) (lam ∘ Fin.castSucc) := by
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      Finset.cons (Fin.last m) (Finset.univ.map Fin.castSuccEmb) (by simp) := by
    ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i
  have hval : (Finset.univ : Finset (Fin (m + 1))).val.map lam =
      lam (Fin.last m) ::ₘ (Finset.univ.val.map (lam ∘ Fin.castSucc)) := by
    rw [huniv, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]; rfl
  rw [esymmVec_def, esymmVec_def, esymmVec_def, hval, Multiset.esymm_cons]; ring

/-- Dropping the final entry of a nonnegative vector does not increase `esymmVec k`. -/
theorem esymmVec_castSucc_le {m : ℕ} (k : ℕ) {lam : Fin (m + 1) → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    esymmVec k (lam ∘ Fin.castSucc) ≤ esymmVec k lam := by
  cases k with
  | zero => simp [esymmVec_zero]
  | succ k =>
    rw [esymmVec_fin_succ_snoc]
    have hmul : 0 ≤ esymmVec k (lam ∘ Fin.castSucc) * lam (Fin.last m) :=
      mul_nonneg (esymmVec_nonneg k fun i ↦ hlam (Fin.castSucc i)) (hlam (Fin.last m))
    linarith

/-- Simple upper bound on `esymmVec (k + 1)` in terms of `esymmVec k` times the trailing sum
`∑_{i ≥ k} lam i` for nonnegative vectors of length `n > k`. -/
theorem esymmVec_succ_le_mul_tail_sum {n k : ℕ} (hkn : k < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    esymmVec (k + 1) lam ≤
      esymmVec k lam * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)), lam i := by
  induction n, hkn using Nat.le_induction with
  | base =>
    rw [esymmVec_fin_succ_snoc, esymmVec_of_gt (lt_add_one k), add_zero]
    have hfilt : (Finset.univ.filter (fun i : Fin (k + 1) ↦ k ≤ (i : ℕ))) = {Fin.last k} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_last]; omega
    rw [hfilt, Finset.sum_singleton]
    exact mul_le_mul_of_nonneg_right (esymmVec_castSucc_le k hlam) (hlam (Fin.last k))
  | succ m hkm ih =>
    let lam' : Fin m → ℝ := lam ∘ Fin.castSucc
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ k ≤ (i : ℕ)), lam i =
        lam (Fin.last m) + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)), lam' i := by
      rw [Finset.sum_filter, Fin.sum_univ_castSucc, Finset.sum_filter]
      have hlast : k ≤ m := by omega
      simp [lam', hlast, add_comm]
    calc esymmVec (k + 1) lam
        = esymmVec k lam' * lam (Fin.last m) + esymmVec (k + 1) lam' := esymmVec_fin_succ_snoc k lam
      _ ≤ esymmVec k lam' * lam (Fin.last m) +
            esymmVec k lam' * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)), lam' i :=
          add_le_add_right (ih (lam := lam') fun i ↦ hlam (Fin.castSucc i)) _
      _ = esymmVec k lam' *
            ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ k ≤ (i : ℕ)), lam i := by
          rw [hsum, mul_add]
      _ ≤ esymmVec k lam *
            ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ k ≤ (i : ℕ)), lam i :=
          mul_le_mul_of_nonneg_right (esymmVec_castSucc_le k hlam)
            (Finset.sum_nonneg fun i _ ↦ hlam i)

/-- Simple upper bound written directly in terms of `esymmVec 1` of the `(n - k)`-element tail
vector `(lam_k, …, lam_{n-1})`. -/
theorem esymmVec_succ_le_mul_esymmVec_one_tail {n k : ℕ} (hkn : k < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    esymmVec (k + 1) lam ≤
      esymmVec k lam * esymmVec 1 (fun j : Fin (n - k) ↦ lam ⟨k + j, by omega⟩) := by
  rw [esymmVec_one]
  have hreindex : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)), lam i =
      ∑ j : Fin (n - k), lam ⟨k + j, by omega⟩ :=
    Finset.sum_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.filter _) ↦
        (⟨(i : ℕ) - k, by simp at hi; omega⟩ : Fin (n - k)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have hv := congr_arg Fin.val h; dsimp at hv; ext; omega)
      (fun j _ ↦ ⟨⟨k + j, by omega⟩, by simp, by ext; simp⟩)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        congr 1; ext; dsimp; omega)
  rw [← hreindex]
  exact esymmVec_succ_le_mul_tail_sum hkn hlam

/-- For a positive semidefinite matrix `M` and `k ≤ M.rank`, the degree-`k` elementary symmetric
polynomial of `sortedEigenvalues hM.1` is strictly positive. -/
theorem esymmVec_sortedEigenvalues_pos_of_le_rank {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hk : k ≤ M.rank) :
    0 < esymmVec k (sortedEigenvalues hM.1) := by
  have hrn : M.rank ≤ n := by
    rw [rank_eq_card_sortedEigenvalues_ne_zero hM.1]; exact (Finset.card_le_univ _).trans (by simp)
  have hkn : k ≤ n := hk.trans hrn
  let s₀ : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hkn)
  have hs₀ : s₀ ∈ (Finset.univ : Finset (Fin n)).powersetCard k := by
    simp [s₀, Finset.mem_powersetCard]
  have hprod : 0 < ∏ i ∈ s₀, sortedEigenvalues hM.1 i := by
    refine Finset.prod_pos fun i hi ↦ ?_
    rcases Finset.mem_map.mp hi with ⟨j, _, rfl⟩
    exact (sortedEigenvalues_pos_iff_lt_rank hM (Fin.castLE hkn j)).mpr (lt_of_lt_of_le j.isLt hk)
  rw [esymmVec_eq_sum_powersetCard]
  exact lt_of_lt_of_le hprod
    (Finset.single_le_sum (f := fun s : Finset (Fin n) ↦ ∏ i ∈ s, sortedEigenvalues hM.1 i)
      (fun s _ ↦ Finset.prod_nonneg fun i _ ↦ sortedEigenvalues_nonneg hM i) hs₀)

/-- For a positive semidefinite matrix `M` and `k ≤ M.rank`, the consecutive elementary symmetric
ratio of `sortedEigenvalues hM.1` is bounded above by the optimal rank-`k` nuclear-norm error. -/
theorem esymmVec_sortedEigenvalues_div_le_optimal {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hk : k ≤ M.rank) :
    esymmVec (k + 1) (sortedEigenvalues hM.1) / esymmVec k (sortedEigenvalues hM.1) ≤
      (optimalApprox hM.1 k - M).nuclearNorm := by
  have hpos : 0 < esymmVec k (sortedEigenvalues hM.1) :=
    esymmVec_sortedEigenvalues_pos_of_le_rank hM hk
  rw [div_le_iff₀ hpos, nuclearNorm_optimalApprox_sub_eq hM k, mul_comm]
  by_cases hkn : k < n
  · exact esymmVec_succ_le_mul_tail_sum hkn (sortedEigenvalues_nonneg hM)
  · rw [esymmVec_of_gt (by omega : n < k + 1)]
    exact mul_nonneg hpos.le (Finset.sum_nonneg fun i _ ↦ sortedEigenvalues_nonneg hM i)

/-! ### Geometric eigenvalues, closed-form product, and line-251 repair (`main.tex:223-252`) -/

/-- Geometric eigenvalue vector `(1, q, q^2, …, q^{n-1})` on `Fin n`. -/
def geomEigenvalues (n : ℕ) (q : ℝ) : Fin n → ℝ := fun i ↦ q ^ (i : ℕ)

theorem geomEigenvalues_def (n : ℕ) (q : ℝ) :
    geomEigenvalues n q = fun i : Fin n ↦ q ^ (i : ℕ) := by rfl

@[simp]
theorem geomEigenvalues_apply (n : ℕ) (q : ℝ) (i : Fin n) :
    geomEigenvalues n q i = q ^ (i : ℕ) := by rfl

private theorem icc_one_eq_ico_succ (m : ℕ) : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

/-- Equivalent natural-power product form `∏_{i=1}^k (q^{i-1} - q^n) / (1 - q^i)` of
`esymmVec k (geomEigenvalues n q)`, proved by induction on `n`. -/
theorem esymmVec_geomEigenvalues_eq_prod {q : ℝ} (k n : ℕ)
    (hq1 : ∀ i ∈ Finset.Icc 1 k, q ^ i ≠ 1) :
    esymmVec k (geomEigenvalues n q) =
      ∏ i ∈ Finset.Icc 1 k, (q ^ (i - 1) - q ^ n) / (1 - q ^ i) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [esymmVec_zero]
    | succ k =>
      rw [esymmVec_of_gt (Nat.zero_lt_succ k)]
      exact (Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 k⟩) (by simp)).symm
  | succ n ih =>
    cases k with
    | zero => simp [esymmVec_zero]
    | succ k =>
      have hcast : geomEigenvalues (n + 1) q ∘ Fin.castSucc = geomEigenvalues n q := by ext i; simp
      have hq1' : ∀ i ∈ Finset.Icc 1 k, q ^ i ≠ 1 := fun i hi ↦
        hq1 i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
          (Finset.mem_Icc.mp hi).2.trans (Nat.le_succ k)⟩)
      have hqk1 : 1 - q ^ (k + 1) ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (hq1 (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)))
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotMem : k + 1 ∉ Finset.Icc 1 k := by simp
      set P := ∏ i ∈ Finset.Icc 1 k, (q ^ (i - 1) - q ^ n) / (1 - q ^ i)
      have hih1 : esymmVec (k + 1) (geomEigenvalues n q) =
          ((q ^ k - q ^ n) / (1 - q ^ (k + 1))) * P := by
        rw [ih (k + 1) hq1, hIcc, Finset.prod_insert hnotMem, Nat.add_sub_cancel]
      rw [esymmVec_fin_succ_snoc, hcast, geomEigenvalues_apply, Fin.val_last, ih k hq1', hih1]
      have hstep1 : P * q ^ n + (q ^ k - q ^ n) / (1 - q ^ (k + 1)) * P =
          ((1 - q ^ (n + 1)) / (1 - q ^ (k + 1))) * (q ^ k * P) := by field_simp [hqk1]; ring
      have hqpow : q ^ k * P = ∏ i ∈ Finset.Icc 1 k, (q ^ i - q ^ (n + 1)) / (1 - q ^ i) := by
        have hqk_prod : (∏ _i ∈ Finset.Icc 1 k, q) = q ^ k := by simp [Nat.card_Icc]
        rw [← hqk_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hqi : q * q ^ (i - 1) = q ^ i := by
          conv_rhs => rw [← Nat.sub_add_cancel hi1]
          rw [pow_succ']
        rw [mul_div_assoc', mul_sub, hqi, ← pow_succ']
      rw [hstep1, hqpow, Finset.prod_div_distrib, Finset.prod_div_distrib, div_mul_div_comm]
      congr 1
      · rw [icc_one_eq_ico_succ k, icc_one_eq_ico_succ (k + 1),
          Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range]
        simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Finset.prod_range_succ', pow_zero]
        have hshift : ∏ x ∈ Finset.range k, (q ^ (1 + x) - q ^ (n + 1)) =
            ∏ x ∈ Finset.range k, (q ^ (x + 1) - q ^ (n + 1)) :=
          Finset.prod_congr rfl fun x _ ↦ by rw [Nat.add_comm]
        rw [hshift, mul_comm]
      · rw [hIcc, Finset.prod_insert hnotMem]

/-- Closed-form evaluation of `esymmVec k (geomEigenvalues n q)` for `0 < q < 1` and all
`k, n : ℕ`. -/
theorem esymmVec_geomEigenvalues {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k n : ℕ) :
    esymmVec k (geomEigenvalues n q) =
      q ^ (k * (k - 1) / 2) *
        ∏ i ∈ Finset.Icc 1 k, (1 - q ^ ((n : ℤ) - (i : ℤ) + 1)) / (1 - q ^ i) := by
  have hne1 : ∀ i ∈ Finset.Icc 1 k, q ^ i ≠ 1 := fun i hi ↦
    (pow_lt_one₀ hq0.le hq1 (by have := (Finset.mem_Icc.mp hi).1; omega)).ne
  rw [esymmVec_geomEigenvalues_eq_prod k n hne1]
  have hsum : ∑ i ∈ Finset.Icc 1 k, (i - 1) = k * (k - 1) / 2 := by
    rw [icc_one_eq_ico_succ k, Finset.sum_Ico_eq_sum_range]; simp [Finset.sum_range_id]
  rw [← hsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  rw [← mul_div_assoc, mul_sub, mul_one]
  congr 2
  rw [← zpow_natCast q (i - 1), ← zpow_add₀ hq0.ne']
  have hexp : ((i - 1 : ℕ) : ℤ) + ((n : ℤ) - (i : ℤ) + 1) = (n : ℤ) := by omega
  rw [hexp, zpow_natCast]

/-- Pure natural-power closed-form evaluation of `esymmVec k (geomEigenvalues n q)` when
`k ≤ n`. -/
theorem esymmVec_geomEigenvalues_of_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k n : ℕ}
    (hkn : k ≤ n) :
    esymmVec k (geomEigenvalues n q) =
      q ^ (k * (k - 1) / 2) *
        ∏ i ∈ Finset.Icc 1 k, (1 - q ^ (n + 1 - i)) / (1 - q ^ i) := by
  rw [esymmVec_geomEigenvalues hq0 hq1 k n]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
  have hexp : (n : ℤ) - (i : ℤ) + 1 = ((n + 1 - i : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]

/-- Consecutive elementary symmetric ratio for `geomEigenvalues n q` when `0 < q < 1` and
`k ≤ n`. -/
theorem esymmVec_geomEigenvalues_succ_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k n : ℕ}
    (hk : k ≤ n) :
    esymmVec (k + 1) (geomEigenvalues n q) / esymmVec k (geomEigenvalues n q) =
      (q ^ k - q ^ n) / (1 - q ^ (k + 1)) := by
  have hpos : 0 < esymmVec k (geomEigenvalues n q) :=
    esymmVec_pos_of_pos hk fun i ↦ by rw [geomEigenvalues_apply]; positivity
  have hne1 : ∀ i ∈ Finset.Icc 1 (k + 1), q ^ i ≠ 1 := fun i hi ↦
    (pow_lt_one₀ hq0.le hq1 (by have := (Finset.mem_Icc.mp hi).1; omega)).ne
  have hne1' : ∀ i ∈ Finset.Icc 1 k, q ^ i ≠ 1 := fun i hi ↦
    hne1 i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans (Nat.le_succ k)⟩)
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [esymmVec_geomEigenvalues_eq_prod (k + 1) n hne1, hIcc, Finset.prod_insert (by simp),
    Nat.add_sub_cancel, ← esymmVec_geomEigenvalues_eq_prod k n hne1',
    mul_div_cancel_right₀ _ hpos.ne']

/-- Scaled consecutive ratio `(k + 1) * (e_{k+1} / e_k)` for `geomEigenvalues n q`, expressed via
the geometric tail sum `∑_{j = k}^{n - 1} q^j`. -/
theorem mul_esymmVec_geomEigenvalues_succ_div_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k n : ℕ}
    (hk : k ≤ n) :
    ((k : ℝ) + 1) *
        (esymmVec (k + 1) (geomEigenvalues n q) / esymmVec k (geomEigenvalues n q)) =
      (((k : ℝ) + 1) / ∑ i ∈ Finset.range (k + 1), q ^ i) *
        ∑ j ∈ Finset.Ico k n, q ^ j := by
  rw [esymmVec_geomEigenvalues_succ_div hq0 hq1 hk, geom_sum_eq hq1.ne (k + 1)]
  have hqsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have htail : ∑ j ∈ Finset.Ico k n, q ^ j = (q ^ k - q ^ n) / (1 - q) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hpow : ∑ m ∈ Finset.range (n - k), q ^ (k + m) =
        q ^ k * ∑ m ∈ Finset.range (n - k), q ^ m := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ pow_add q k m
    rw [hpow, geom_sum_eq hq1.ne (n - k), ← mul_div_assoc, div_eq_div_iff hqsub h1q]
    have hqn : q ^ k * q ^ (n - k) = q ^ n := by rw [← pow_add, Nat.add_sub_of_le hk]
    linear_combination (1 - q) * hqn
  rw [htail]
  have h1qk : 1 - q ^ (k + 1) ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)).ne'
  have hqk1 : q ^ (k + 1) - 1 ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)).ne
  field_simp [hqsub, h1q, h1qk, hqk1]; ring

/-- Concrete disproof at `n = 2, k = 1, q = 1 / 2` showing that replacing the upper summation
index `n - 1` by `n` in the scaled geometric ratio produces `1` instead of `2 / 3`. -/
theorem counterexample_geomEigenvalues_line251 :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ 1 < 2) ∧
    ((1 : ℝ) + 1) * (esymmVec (1 + 1) (geomEigenvalues 2 (1 / 2)) /
      esymmVec 1 (geomEigenvalues 2 (1 / 2))) = 2 / 3 ∧
    (((1 : ℝ) + 1) / ∑ i ∈ Finset.range (1 + 1), (1 / 2 : ℝ) ^ i) *
      ∑ j ∈ Finset.Icc 1 2, (1 / 2 : ℝ) ^ j = 1 ∧
    ((1 : ℝ) + 1) * (esymmVec (1 + 1) (geomEigenvalues 2 (1 / 2)) /
      esymmVec 1 (geomEigenvalues 2 (1 / 2))) ≠
    (((1 : ℝ) + 1) / ∑ i ∈ Finset.range (1 + 1), (1 / 2 : ℝ) ^ i) *
      ∑ j ∈ Finset.Icc 1 2, (1 / 2 : ℝ) ^ j := by
  have hval : ((1 : ℝ) + 1) * (esymmVec (1 + 1) (geomEigenvalues 2 (1 / 2)) /
      esymmVec 1 (geomEigenvalues 2 (1 / 2))) = 2 / 3 := by
    rw [esymmVec_geomEigenvalues_succ_div (by norm_num) (by norm_num) (by decide : 1 ≤ 2)]; norm_num
  have hprinted : (((1 : ℝ) + 1) / ∑ i ∈ Finset.range (1 + 1), (1 / 2 : ℝ) ^ i) *
      ∑ j ∈ Finset.Icc 1 2, (1 / 2 : ℝ) ^ j = 1 := by
    rw [show Finset.range (1 + 1) = {0, 1} by decide, show Finset.Icc 1 2 = {1, 2} by decide]
    norm_num
  refine ⟨⟨by norm_num, by norm_num, by decide⟩, hval, hprinted, ?_⟩
  rw [hval, hprinted]; norm_num

/-! ### Marcus–Lopes superadditivity and ratio monotonicity (`main.tex:295-301`) -/

private def esymmFintype {ι : Type*} [Fintype ι] (k : ℕ) (x : ι → ℝ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ s, x i

private def eraseVec {ι : Type*} (x : ι → ℝ) (i : ι) : {j : ι // j ≠ i} → ℝ := fun j ↦ x j.1

private noncomputable def mlDenom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (z : ι → ℝ) (i : ι) : ℝ :=
  esymmFintype (k + 1) (eraseVec z i) / esymmFintype k (eraseVec z i) + z i

private theorem card_subtype_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Fintype.card {j : ι // j ≠ i} = Fintype.card ι - 1 := by
  rw [← Finset.card_univ, ← Finset.card_map (Function.Embedding.subtype fun j : ι ↦ j ≠ i)]
  have hmap : (Finset.univ : Finset {j : ι // j ≠ i}).map (Function.Embedding.subtype _) =
      Finset.univ.erase i := by ext j; simp [Finset.mem_erase, eq_comm]
  rw [hmap, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

private theorem esymmFintype_zero {ι : Type*} [Fintype ι] (x : ι → ℝ) : esymmFintype 0 x = 1 := by
  simp [esymmFintype]

private theorem esymmFintype_one {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    esymmFintype 1 x = ∑ i : ι, x i := by
  classical simp [esymmFintype, Finset.powersetCard_one]

private theorem esymmFintype_of_card_lt {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : Fintype.card ι < k) (x : ι → ℝ) : esymmFintype k x = 0 := by
  have hemp : (Finset.univ : Finset ι).powersetCard k = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa using hk)
  simp [esymmFintype, hemp]

private theorem esymmFintype_pos {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : k ≤ Fintype.card ι) {x : ι → ℝ} (hx : ∀ i, 0 < x i) : 0 < esymmFintype k x := by
  have hne : ((Finset.univ : Finset ι).powersetCard k).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  rcases hne with ⟨s₀, hs₀⟩
  exact lt_of_lt_of_le (Finset.prod_pos fun i _ ↦ hx i)
    (Finset.single_le_sum (f := fun s : Finset ι ↦ ∏ i ∈ s, x i)
      (fun s _ ↦ Finset.prod_nonneg fun i _ ↦ (hx i).le) hs₀)

private theorem esymmFintype_nonneg {ι : Type*} [Fintype ι] (k : ℕ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ esymmFintype k x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ hx i

private theorem mlDenom_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hm : k + 2 ≤ Fintype.card ι) {z : ι → ℝ} (hz : ∀ i, 0 < z i) (i : ι) :
    0 < esymmFintype k (eraseVec z i) ∧ 0 < mlDenom k z i := by
  have hcard := card_subtype_ne i
  have hzk : 0 < esymmFintype k (eraseVec z i) :=
    esymmFintype_pos (by omega) (fun j ↦ hz j.1)
  exact ⟨hzk, add_pos_of_nonneg_of_pos
    (div_nonneg (esymmFintype_nonneg (k + 1) fun j ↦ (hz j.1).le) hzk.le) (hz i)⟩

private theorem esymmFintype_eraseVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (x : ι → ℝ) (i : ι) :
    esymmFintype m (eraseVec x i) = ∑ s ∈ (Finset.univ.erase i).powersetCard m, ∏ j ∈ s, x j := by
  let emb : {j : ι // j ≠ i} ↪ ι := Function.Embedding.subtype _
  have hmap : (Finset.univ : Finset {j : ι // j ≠ i}).map emb = Finset.univ.erase i := by
    ext j; simp [emb, Finset.mem_erase, eq_comm]
  rw [esymmFintype, ← hmap, Finset.powersetCard_map, Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [Finset.prod_map, emb, eraseVec]

private theorem esymmFintype_succ_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (x : ι → ℝ) (i : ι) :
    esymmFintype (m + 1) x =
      esymmFintype (m + 1) (eraseVec x i) + x i * esymmFintype m (eraseVec x i) := by
  rw [esymmFintype_eraseVec, esymmFintype_eraseVec, esymmFintype,
    ← Finset.esymm_map_val, ← Finset.esymm_map_val, ← Finset.esymm_map_val]
  have hval : (Finset.univ : Finset ι).val.map x = x i ::ₘ ((Finset.univ.erase i).val.map x) := by
    rw [← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase (Finset.mem_univ i)]
  rw [hval, Multiset.esymm_cons]

private theorem mul_esymmFintype_succ_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (x : ι → ℝ) :
    ((m : ℝ) + 1) * esymmFintype (m + 1) x = ∑ i : ι, x i * esymmFintype m (eraseVec x i) := by
  have hterm : ∀ i : ι, x i * esymmFintype m (eraseVec x i) =
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard (m + 1) with i ∈ s, ∏ j ∈ s, x j := by
    intro i
    rw [esymmFintype_eraseVec, Finset.mul_sum]
    refine Finset.sum_bij (fun t _ ↦ insert i t)
      (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_) (fun s hs ↦ ?_) (fun t ht ↦ ?_)
    · rcases Finset.mem_powersetCard.mp ht with ⟨htsub, htcard⟩
      have hi : i ∉ t := fun hmem ↦ Finset.notMem_erase i _ (htsub hmem)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hi, htcard]⟩,
        Finset.mem_insert_self i t⟩
    · rcases Finset.mem_powersetCard.mp ht₁ with ⟨ht₁sub, _⟩
      rcases Finset.mem_powersetCard.mp ht₂ with ⟨ht₂sub, _⟩
      have hi₁ : i ∉ t₁ := fun hmem ↦ Finset.notMem_erase i _ (ht₁sub hmem)
      have hi₂ : i ∉ t₂ := fun hmem ↦ Finset.notMem_erase i _ (ht₂sub hmem)
      simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using
        congr_arg (fun u : Finset ι ↦ u.erase i) h
    · rcases Finset.mem_filter.mp hs with ⟨hspow, his⟩
      rcases Finset.mem_powersetCard.mp hspow with ⟨_, hscard⟩
      refine ⟨s.erase i, Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase i (Finset.subset_univ s),
          by rw [Finset.card_erase_of_mem his, hscard]; omega⟩, Finset.insert_erase his⟩
    · rcases Finset.mem_powersetCard.mp ht with ⟨htsub, _⟩
      exact (Finset.prod_insert (fun hmem ↦ Finset.notMem_erase i _ (htsub hmem))).symm
  simp_rw [hterm, Finset.sum_filter]
  rw [Finset.sum_comm, esymmFintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hscard : s.card = m + 1 := (Finset.mem_powersetCard.mp hs).2
  simp [Finset.sum_ite_mem, hscard, Nat.cast_add, Nat.cast_one]

private theorem marcus_lopes_ratio_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hm : k + 2 ≤ Fintype.card ι) {z : ι → ℝ} (hz : ∀ i, 0 < z i) :
    (((k + 1 : ℕ) : ℝ) + 1) * (esymmFintype (k + 2) z / esymmFintype (k + 1) z) =
      (∑ i : ι, z i) - ∑ i : ι, (z i) ^ 2 / mlDenom k z i := by
  have hzm : 0 < esymmFintype (k + 1) z := esymmFintype_pos (by omega) hz
  have hmul := mul_esymmFintype_succ_eq_sum (k + 1) z
  have hsub : ∀ i : ι, z i * esymmFintype (k + 1) (eraseVec z i) =
      z i * esymmFintype (k + 1) z - (z i) ^ 2 * esymmFintype k (eraseVec z i) := by
    intro i; rw [esymmFintype_succ_split k z i]; ring
  simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hmul
  rw [mul_div_assoc', div_eq_iff hzm.ne', hmul, sub_mul]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases mlDenom_pos hm hz i with ⟨hzk_pos, hden_pos⟩
  have hden_ne : esymmFintype (k + 1) (eraseVec z i) / esymmFintype k (eraseVec z i) + z i ≠ 0 :=
    hden_pos.ne'
  have hsum_ne : esymmFintype (k + 1) (eraseVec z i) + z i * esymmFintype k (eraseVec z i) ≠ 0 := by
    rw [← esymmFintype_succ_split k z i]; exact hzm.ne'
  dsimp [mlDenom]
  rw [esymmFintype_succ_split k z i]
  field_simp [hden_ne, hzk_pos.ne', hsum_ne]

private theorem sq_div_le_add_sq_div {u v A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : A + B ≤ C) :
    (u + v) ^ 2 / C ≤ u ^ 2 / A + v ^ 2 / B := by
  have hAB : 0 < A + B := by positivity
  calc (u + v) ^ 2 / C
      ≤ (u + v) ^ 2 / (A + B) := div_le_div_of_nonneg_left (sq_nonneg _) hAB hC
    _ ≤ u ^ 2 / A + v ^ 2 / B := by
        rw [div_add_div _ _ hA.ne' hB.ne', div_le_div_iff₀ hAB (mul_pos hA hB)]
        nlinarith [sq_nonneg (u * B - v * A)]

private theorem esymmFintype_div_add_ge_of_pos (k : ℕ) :
    ∀ {ι : Type*} [Fintype ι] {x y : ι → ℝ},
      (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      esymmFintype (k + 1) x / esymmFintype k x +
        esymmFintype (k + 1) y / esymmFintype k y ≤
      esymmFintype (k + 1) (x + y) / esymmFintype k (x + y) := by
  induction k with
  | zero =>
    intro ι _ x y _ _; simp [esymmFintype_zero, esymmFintype_one, Finset.sum_add_distrib]
  | succ k ih =>
    intro ι _ x y hx hy
    classical
    by_cases hcard : Fintype.card ι < k + 2
    · simp [esymmFintype_of_card_lt hcard]
    · push Not at hcard
      have hxy : ∀ i, 0 < (x + y) i := fun i ↦ add_pos (hx i) (hy i)
      have hid_x := marcus_lopes_ratio_identity hcard hx
      have hid_y := marcus_lopes_ratio_identity hcard hy
      have hid_xy := marcus_lopes_ratio_identity hcard hxy
      have hterm_le : ∀ i : ι, ((x + y) i) ^ 2 / mlDenom k (x + y) i ≤
          (x i) ^ 2 / mlDenom k x i + (y i) ^ 2 / mlDenom k y i := by
        intro i
        have hih := ih (x := eraseVec x i) (y := eraseVec y i) (fun j ↦ hx j.1) (fun j ↦ hy j.1)
        have hsum_xy : eraseVec (x + y) i = eraseVec x i + eraseVec y i := rfl
        exact sq_div_le_add_sq_div (mlDenom_pos hcard hx i).2 (mlDenom_pos hcard hy i).2
          (by dsimp [mlDenom, Pi.add_apply]; rw [hsum_xy]; linarith)
      have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_le i
      rw [Finset.sum_add_distrib] at hsum_le
      have hsum_lin : ∑ i : ι, (x + y) i = (∑ i : ι, x i) + ∑ i : ι, y i := by
        simp [Pi.add_apply, Finset.sum_add_distrib]
      have hscaled : (((k + 1 : ℕ) : ℝ) + 1) *
            (esymmFintype (k + 2) x / esymmFintype (k + 1) x +
              esymmFintype (k + 2) y / esymmFintype (k + 1) y) ≤
          (((k + 1 : ℕ) : ℝ) + 1) *
            (esymmFintype (k + 2) (x + y) / esymmFintype (k + 1) (x + y)) := by
        linarith [hid_x, hid_y, hid_xy, hsum_le, hsum_lin]
      exact le_of_mul_le_mul_left hscaled (by positivity)

private noncomputable def shiftHalfPow {n : ℕ} (v : Fin n → ℝ) (c : ℝ) (m : ℕ) : Fin n → ℝ :=
  fun i ↦ v i + c * (1 / 2 : ℝ) ^ m

private theorem continuous_esymmVec_shift {n : ℕ} (m : ℕ) (v : Fin n → ℝ) (c : ℝ) :
    Continuous (fun t : ℝ ↦ esymmVec m (fun i ↦ v i + c * t)) := by
  simp only [esymmVec_eq_sum_powersetCard]; fun_prop

private theorem tendsto_esymmVec_ratio_half_pow {n k : ℕ} (v : Fin n → ℝ) (c : ℝ)
    (hv : esymmVec k v ≠ 0) :
    Filter.Tendsto
      (fun m : ℕ ↦ esymmVec (k + 1) (shiftHalfPow v c m) / esymmVec k (shiftHalfPow v c m))
      Filter.atTop (nhds (esymmVec (k + 1) v / esymmVec k v)) := by
  have hv0 : (fun i : Fin n ↦ v i + c * (0 : ℝ)) = v := by ext i; simp
  have hcont : ContinuousAt
      (fun t : ℝ ↦ esymmVec (k + 1) (fun i ↦ v i + c * t) / esymmVec k (fun i ↦ v i + c * t)) 0 :=
    (continuous_esymmVec_shift (k + 1) v c).continuousAt.div
      (continuous_esymmVec_shift k v c).continuousAt (by rw [hv0]; exact hv)
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcomp := hcont.tendsto.comp hlim
  rw [hv0] at hcomp
  exact hcomp

/-- Marcus–Lopes superadditivity of consecutive elementary symmetric polynomial ratios on
nonnegative vectors `lam, mu : Fin n → ℝ` with `esymmVec k lam > 0` and `esymmVec k mu > 0`. -/
theorem esymmVec_div_add_ge {n k : ℕ} {lam mu : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i)
    (hel : 0 < esymmVec k lam) (hem : 0 < esymmVec k mu) :
    esymmVec (k + 1) lam / esymmVec k lam + esymmVec (k + 1) mu / esymmVec k mu ≤
      esymmVec (k + 1) (lam + mu) / esymmVec k (lam + mu) := by
  have hel_add : 0 < esymmVec k (lam + mu) :=
    lt_of_lt_of_le hel (esymmVec_mono k hlam fun i ↦ le_add_of_nonneg_right (hmu i))
  have hstep : ∀ m : ℕ,
      esymmVec (k + 1) (shiftHalfPow lam 1 m) / esymmVec k (shiftHalfPow lam 1 m) +
        esymmVec (k + 1) (shiftHalfPow mu 1 m) / esymmVec k (shiftHalfPow mu 1 m) ≤
      esymmVec (k + 1) (shiftHalfPow (lam + mu) 2 m) /
        esymmVec k (shiftHalfPow (lam + mu) 2 m) := by
    intro m
    have heq : shiftHalfPow (lam + mu) 2 m = shiftHalfPow lam 1 m + shiftHalfPow mu 1 m := by
      ext i; simp [shiftHalfPow, Pi.add_apply]; ring
    rw [heq]
    have hpos_eps : 0 < (1 / 2 : ℝ) ^ m := by positivity
    have hml := esymmFintype_div_add_ge_of_pos k
      (x := shiftHalfPow lam 1 m) (y := shiftHalfPow mu 1 m)
      (fun i ↦ by dsimp [shiftHalfPow]; linarith [hlam i])
      (fun i ↦ by dsimp [shiftHalfPow]; linarith [hmu i])
    simpa only [esymmFintype, ← esymmVec_eq_sum_powersetCard] using hml
  exact le_of_tendsto_of_tendsto
    ((tendsto_esymmVec_ratio_half_pow lam 1 hel.ne').add
      (tendsto_esymmVec_ratio_half_pow mu 1 hem.ne'))
    (tendsto_esymmVec_ratio_half_pow (lam + mu) 2 hel_add.ne')
    (Filter.Eventually.of_forall hstep)

/-- Componentwise monotonicity of `esymmVec (k + 1) / esymmVec k` for `0 < lam ≤ mu` and
`k ≤ n`, deduced directly from Marcus–Lopes superadditivity. -/
theorem esymmVec_div_mono {n k : ℕ} (hk : k ≤ n) {lam mu : Fin n → ℝ}
    (hpos : ∀ i, 0 < lam i) (hle : ∀ i, lam i ≤ mu i) :
    esymmVec (k + 1) lam / esymmVec k lam ≤ esymmVec (k + 1) mu / esymmVec k mu := by
  have hel : 0 < esymmVec k lam := esymmVec_pos_of_pos hk hpos
  have hem : 0 < esymmVec k mu :=
    lt_of_lt_of_le hel (esymmVec_mono k (fun i ↦ (hpos i).le) hle)
  have hstep : ∀ m : ℕ, esymmVec (k + 1) lam / esymmVec k lam ≤
      esymmVec (k + 1) (shiftHalfPow mu 1 m) / esymmVec k (shiftHalfPow mu 1 m) := by
    intro m
    let nu : Fin n → ℝ := shiftHalfPow (mu - lam) 1 m
    have hnu_pos : ∀ i, 0 < nu i := fun i ↦ by
      have hpos_eps : 0 < (1 / 2 : ℝ) ^ m := by positivity
      dsimp [nu, shiftHalfPow, Pi.sub_apply]; linarith [hle i]
    have henu : 0 < esymmVec k nu := esymmVec_pos_of_pos hk hnu_pos
    have hq_nn : 0 ≤ esymmVec (k + 1) nu / esymmVec k nu :=
      div_nonneg (esymmVec_nonneg (k + 1) fun i ↦ (hnu_pos i).le) henu.le
    have hml := esymmVec_div_add_ge (fun i ↦ (hpos i).le) (fun i ↦ (hnu_pos i).le) hel henu
    have hsum : lam + nu = shiftHalfPow mu 1 m := by
      ext i; simp [nu, shiftHalfPow, Pi.add_apply, Pi.sub_apply]; ring
    rw [hsum] at hml; linarith
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_esymmVec_ratio_half_pow mu 1 hem.ne') (Filter.Eventually.of_forall hstep)

/-! ### Inverse-square spectrum and dyadic piecewise-constant upper bound (`main.tex:203-206`) -/

/-- Inverse-square eigenvalue profile `1 / (i + 1)^2` on `Fin n` (`1, 1/4, 1/9, …, 1/n^2`). -/
noncomputable def invSqEigenvalues (n : ℕ) : Fin n → ℝ := fun i ↦ 1 / ((i : ℝ) + 1) ^ 2

theorem invSqEigenvalues_def (n : ℕ) :
    invSqEigenvalues n = fun i : Fin n ↦ 1 / ((i : ℝ) + 1) ^ 2 := by rfl

@[simp]
theorem invSqEigenvalues_apply (n : ℕ) (i : Fin n) :
    invSqEigenvalues n i = 1 / ((i : ℝ) + 1) ^ 2 := by rfl

/-- Dyadic piecewise-constant upper bound `1 / 4^{⌊log_2(i + 1)⌋}` on `Fin n`. -/
noncomputable def dyadicPiecewiseUpper (n : ℕ) : Fin n → ℝ :=
  fun i ↦ 1 / (4 : ℝ) ^ Nat.log 2 ((i : ℕ) + 1)

theorem dyadicPiecewiseUpper_def (n : ℕ) :
    dyadicPiecewiseUpper n = fun i : Fin n ↦ 1 / (4 : ℝ) ^ Nat.log 2 ((i : ℕ) + 1) := by rfl

@[simp]
theorem dyadicPiecewiseUpper_apply (n : ℕ) (i : Fin n) :
    dyadicPiecewiseUpper n i = 1 / (4 : ℝ) ^ Nat.log 2 ((i : ℕ) + 1) := by rfl

/-- Every positive integer `i` with `1 ≤ i ≤ 2^lmax - 1` decomposes uniquely as `i = 2^l + j`
with `l < lmax` and `j < 2^l`, namely `l = Nat.log 2 i` and `j = i - 2^l`. -/
theorem dyadic_decomp_unique {lmax i : ℕ} (hi1 : 1 ≤ i) (himax : i ≤ 2 ^ lmax - 1) :
    ∃! p : ℕ × ℕ, p.1 < lmax ∧ p.2 < 2 ^ p.1 ∧ i = 2 ^ p.1 + p.2 := by
  have hpow_pos : 0 < 2 ^ lmax := by positivity
  have hilt : i < 2 ^ lmax := by omega
  let l₀ := Nat.log 2 i
  let j₀ := i - 2 ^ l₀
  have hle_self : 2 ^ l₀ ≤ i := Nat.pow_log_le_self 2 (by omega)
  have hlt_succ : i < 2 ^ (l₀ + 1) := Nat.lt_pow_succ_log_self (by decide) i
  have hl₀_lt : l₀ < lmax := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hilt
  have hj₀_lt : j₀ < 2 ^ l₀ := by
    have h2 : 2 ^ (l₀ + 1) = 2 ^ l₀ + 2 ^ l₀ := by ring
    omega
  refine ⟨(l₀, j₀), ?_, ?_⟩
  · dsimp; exact ⟨hl₀_lt, hj₀_lt, by omega⟩
  · rintro ⟨l, j⟩ ⟨_, hj, hi_eq⟩
    dsimp at hj hi_eq
    have hi_lt : i < 2 ^ (l + 1) := by
      have h2 : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by ring
      omega
    have hl_le : l ≤ l₀ := Nat.le_log_of_pow_le (by decide) (by omega)
    have hl₀_lt_succ : l₀ < l + 1 := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hi_lt
    have hleq : l = l₀ := by omega
    subst hleq
    exact Prod.ext rfl (by dsimp [j₀]; omega)

/-- Concrete disproof showing that the printed dyadic block offset range `1 ≤ j ≤ 2^l - 1` omits
the index `1` for every `lmax : ℕ` (and more generally every power-of-two index `2^l`). -/
theorem counterexample_dyadic_index_line204 (lmax : ℕ) :
    1 ∉ {m : ℕ | ∃ l < lmax, ∃ j ∈ Finset.Icc 1 (2 ^ l - 1), m = 2 ^ l + j} := by
  rintro ⟨l, _, j, hj, h1⟩
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have h2l : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  omega

/-- Every entry of `invSqEigenvalues n` is strictly positive. -/
theorem invSqEigenvalues_pos {n : ℕ} (i : Fin n) : 0 < invSqEigenvalues n i := by
  rw [invSqEigenvalues_apply]; positivity

/-- The dyadic piecewise-constant profile `dyadicPiecewiseUpper n` dominates `invSqEigenvalues n`
componentwise. -/
theorem invSqEigenvalues_le_dyadicPiecewiseUpper {n : ℕ} (i : Fin n) :
    invSqEigenvalues n i ≤ dyadicPiecewiseUpper n i := by
  rw [invSqEigenvalues_apply, dyadicPiecewiseUpper_apply]
  let l := Nat.log 2 ((i : ℕ) + 1)
  have hreal : (2 : ℝ) ^ l ≤ (i : ℝ) + 1 := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hsq : (4 : ℝ) ^ l ≤ ((i : ℝ) + 1) ^ 2 := by
    rw [show (4 : ℝ) ^ l = ((2 : ℝ) ^ l) ^ 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]]
    exact pow_le_pow_left₀ (by positivity) hreal 2
  exact one_div_le_one_div_of_le (by positivity) hsq

/-- Consecutive elementary symmetric ratio bound for the inverse-square spectrum via its dyadic
piecewise-constant upper bound. -/
theorem esymmVec_invSqEigenvalues_div_le {n k : ℕ} (hk : k ≤ n) :
    esymmVec (k + 1) (invSqEigenvalues n) / esymmVec k (invSqEigenvalues n) ≤
      esymmVec (k + 1) (dyadicPiecewiseUpper n) / esymmVec k (dyadicPiecewiseUpper n) :=
  esymmVec_div_mono hk (fun i ↦ invSqEigenvalues_pos i)
    (fun i ↦ invSqEigenvalues_le_dyadicPiecewiseUpper i)

end Papers.arxiv_2011_14626
