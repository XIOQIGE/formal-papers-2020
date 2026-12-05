module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Satoshi Takabe,
   "Acceleration of Cooperative Least Mean Square via Chebyshev Periodical Successive
   Over-Relaxation", arXiv:2011.11927 (v1), https://arxiv.org/abs/2011.11927. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2011_11927.ChebyshevPSOR
public import Papers.arxiv_2011_11927.SpectralAnalysis

/-!
# Formalization Notes Counterexamples and Concrete Graph Benchmarks for Cooperative LMS

This module formalizes compiling counterexamples on genuine carriers for the mathematical
discrepancies in `arXiv:2011.11927v1`, together with intended-domain joint non-vacuity
witnesses and concrete benchmarks from Section VI under standard Lean axioms:

1. **Counterexamples to Theorem 1 and its proof (`arXiv:2011.11927v1`, Section IV-B)**:
   - `symm_posDef_mul_not_quadPosDef`: the product of two real symmetric positive definite
     matrices need not have a positive definite quadratic form.
   - `coopLmsMatrix_not_quadPosDef_counterexample`: on the connected graph `K₂` (`m = 1 < N = 2`)
     with `0 < η < 1 / λ_max(L)`, `0 < μ`, `λ_max(H_kᵀ H_k) < 1 / μ`, and trivial stacked
     kernel, `coopLmsMatrix G H η μ` fails standard quadratic-form positive definiteness.
2. **Counterexample to Lemma 1 under spectral positive definiteness (`arXiv:2011.11927v1`,
   Section IV-A)**:
   - `coopLms_lemma1_spectralPosDef_counterexample`: on `K₂` (`m = 1 < N = 2`) with `η = 3`,
     `μ = 1`, and trivial stacked kernel, every real eigenvalue of `coopLmsMatrix G H η μ` is
     strictly positive (`4` or `10`), yet the single-step L2 error ratio strictly exceeds
     `λ_max(D) = 1`.
3. **Counterexamples to Theorem 2 and `λ_max(D) < 1` (`arXiv:2011.11927v1`,
   Section IV-A & IV-B)**:
   - `maxEigenvalue_coopLmsBlockDiag_eq_one_witness`: under `m < N`, `λ_max(D) = 1` (never `< 1`).
   - `coopLmsMatrix_eigenvalue_one_counterexample`: when `⋂_k ker(H_k) ≠ {0}`, `1 ∉ (0, 1)` is an
     eigenvalue of `coopLmsMatrix G H η μ` even when all step-size inequalities hold.
4. **Chebyshev PSOR minimax benchmarks and small-graph witnesses (Section II-C & Section VI)**:
   - Exact minimax polynomial bounds on `[0.1, 1.0]` for `T = 1, 2, 4` (`9/11`, `81/161`,
     `6561/45281`) and on `[0.15, 1.0]` for `T = 1, 2` (`17/23`, `289/769`).
   - Concrete realizations of the Krackhardt kite (`|V| = 10, |E| = 18`), Chvátal (`|V| = 12,
     |E| = 24`), and Pappus (`|V| = 18, |E| = 27`) graphs from Table I, plus joint
     intended-domain witnesses on the Krackhardt kite graph (`m = 2 < N = 3`) and `K₂`
     (`m = 1 < N = 2`, Chebyshev period `T = 2` contraction factor `9/41`).
-/

@[expose] public section

namespace Papers.arxiv_2011_11927

open Finset Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Counterexamples to Section IV-A and IV-B Claims -/

/-- Counterexample to the matrix-product claim in the proof of Theorem 1
(`arXiv:2011.11927v1`, Section IV-B): `X = diag(1, 100)` and `Y = [[1, 1], [1, 2]]` are both real
symmetric positive definite, yet `v ⬝ᵥ ((X * Y) *ᵥ v) = -710 < 0` at `v = (10, -1)`. -/
theorem symm_posDef_mul_not_quadPosDef :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      X.PosDef ∧ Y.PosDef ∧ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ v ⬝ᵥ ((X * Y) *ᵥ v) < 0 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else 100) else 0
  let Y : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 1
  have hX_herm : X.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hY_herm : Y.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y]
  have hX : X.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hX_herm fun x hx ↦ ?_
    rw [star_trivial, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, X, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> tauto)
    rcases hne with h0 | h1
    · have hp : 0 < x 0 * x 0 := mul_self_pos.mpr h0
      nlinarith [mul_self_nonneg (x 1)]
    · have hp : 0 < x 1 * x 1 := mul_self_pos.mpr h1
      nlinarith [mul_self_nonneg (x 0)]
  have hY : Y.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hY_herm fun x hx ↦ ?_
    rw [star_trivial, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Y, Matrix.of_apply,
      Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false, false_and, one_ne_zero]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> tauto)
    have hid :
        x 0 * (1 * x 0 + 1 * x 1) + x 1 * (1 * x 0 + 2 * x 1) =
          (x 0 + x 1) ^ 2 + x 1 ^ 2 := by ring
    rw [hid]
    rcases hne with h0 | h1
    · by_cases h1' : x 1 = 0
      · rw [h1']; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (x 0 + x 1), sq_pos_of_ne_zero h1']
    · nlinarith [sq_nonneg (x 0 + x 1), sq_pos_of_ne_zero h1]
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 10 else -1
  have hv : v ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 0
    simp [v] at h
  have hneg : v ⬝ᵥ ((X * Y) *ᵥ v) < 0 := by
    rw [dotProduct, Fin.sum_univ_two]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, X, Y, v,
      Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_false,
      false_and]
    norm_num
  exact ⟨X, Y, hX, hY, v, hv, hneg⟩

private lemma maxEigenvalue_rankOne_le_one {N : ℕ} [NeZero N] (u : Fin N → ℝ)
    (hu : u ⬝ᵥ u ≤ 1) :
    let H : Matrix (Fin 1) (Fin N) ℝ := Matrix.of fun _ j ↦ u j
    maxEigenvalue (isHermitian_agentGramMatrix H) ≤ 1 := by
  intro H
  set hA := isHermitian_agentGramMatrix H
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_eigenvector_maxEigenvalue hA
  have hvv : 0 < v ⬝ᵥ v := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
    simpa [dotProduct, sq] using
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  have hquad : v ⬝ᵥ (agentGramMatrix H *ᵥ v) = (u ⬝ᵥ u) * (v ⬝ᵥ v) -
      ∑ i : Fin N, ∑ j : Fin N, (u i * v j - u j * v i) ^ 2 / 2 := by
    have h1 : v ⬝ᵥ (agentGramMatrix H *ᵥ v) = (u ⬝ᵥ v) ^ 2 := by
      rw [agentGramMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
      have hHv : (H *ᵥ v) 0 = u ⬝ᵥ v := by simp [H, Matrix.mulVec, dotProduct]
      simp [dotProduct, sq, hHv]
    have hlag : (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, (u i * v j - u j * v i) ^ 2 / 2 := by
      simp only [dotProduct]
      have hprod : (∑ i : Fin N, u i * u i) * (∑ j : Fin N, v j * v j) =
          ∑ i : Fin N, ∑ j : Fin N, (u i * u i) * (v j * v j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
      have hsq : (∑ i : Fin N, u i * v i) ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N, (u i * v i) * (u j * v j) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
      have hswap : (∑ i : Fin N, ∑ j : Fin N, u i * u i * (v j * v j)) =
          ∑ i : Fin N, ∑ j : Fin N,
            (u i * u i * (v j * v j) + u j * u j * (v i * v i)) / 2 := by
        have hcomm : (∑ i : Fin N, ∑ j : Fin N, u i * u i * (v j * v j)) =
            ∑ i : Fin N, ∑ j : Fin N, u j * u j * (v i * v i) := by
          rw [Finset.sum_comm]
        calc (∑ i : Fin N, ∑ j : Fin N, u i * u i * (v j * v j))
            = ((∑ i : Fin N, ∑ j : Fin N, u i * u i * (v j * v j)) +
                (∑ i : Fin N, ∑ j : Fin N, u j * u j * (v i * v i))) / 2 := by
              rw [← hcomm]; ring
          _ = ∑ i : Fin N, ∑ j : Fin N,
                (u i * u i * (v j * v j) + u j * u j * (v i * v i)) / 2 := by
              rw [← Finset.sum_add_distrib, Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_add_distrib, Finset.sum_div]
      rw [hprod, hsq, hswap, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith
  have hcs : v ⬝ᵥ (agentGramMatrix H *ᵥ v) ≤ v ⬝ᵥ v := by
    have hnn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (u i * v j - u j * v i) ^ 2 / 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hmul : (u ⬝ᵥ u) * (v ⬝ᵥ v) ≤ 1 * (v ⬝ᵥ v) :=
      mul_le_mul_of_nonneg_right hu hvv.le
    linarith
  have heig : v ⬝ᵥ (agentGramMatrix H *ᵥ v) = maxEigenvalue hA * (v ⬝ᵥ v) := by
    rw [hv_eig, dotProduct_smul, smul_eq_mul]
  exact le_of_mul_le_mul_right (by simpa [heig] using hcs) hvv

/-- Counterexample to Theorem 1 (`arXiv:2011.11927v1`, Section IV-B) under standard
quadratic-form positive definiteness: on `K₂` (`m = 1 < N = 2`) with `η = 49/100`,
`μ = 999/1000`, `H 0 = (0, 1)`, and `H 1 = (1, 0)`, all standing assumptions and step-size
conditions hold (including trivial stacked kernel), yet `χ ⬝ᵥ (coopLmsMatrix G H η μ *ᵥ χ) < 0`
for `χ = ((1, 0), (-100, 0))`. -/
theorem coopLmsMatrix_not_quadPosDef_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let H : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun k ↦
      Matrix.of fun _ j ↦ if k ≠ j then 1 else 0
    let η : ℝ := 49 / 100
    let μ : ℝ := 999 / 1000
    G.Connected ∧
      1 < 2 ∧
      (∀ x : Fin 2 → ℝ, (∀ k : Fin 2, H k *ᵥ x = 0) → x = 0) ∧
      (0 < η ∧ η < 1 / G.maxLapEigenvalue) ∧
      (0 < μ ∧ ∀ k : Fin 2, maxEigenvalue (isHermitian_agentGramMatrix (H k)) < 1 / μ) ∧
      ∃ χ : Fin 2 × Fin 2 → ℝ, χ ≠ 0 ∧ χ ⬝ᵥ (coopLmsMatrix G H η μ *ᵥ χ) < 0 := by
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊤
  set H : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun k ↦
    Matrix.of fun _ j ↦ if k ≠ j then 1 else 0
  set η : ℝ := 49 / 100
  set μ : ℝ := 999 / 1000
  have hG : G.Connected := SimpleGraph.connected_top
  have hker : ∀ x : Fin 2 → ℝ, (∀ k : Fin 2, H k *ᵥ x = 0) → x = 0 := by
    intro x hx
    have h0 := congr_fun (hx 0) 0
    have h1 := congr_fun (hx 1) 0
    simp only [H, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Pi.zero_apply]
      at h0 h1
    ext j
    fin_cases j
    · simpa using h1
    · simpa using h0
  have hL : G.maxLapEigenvalue = 2 := SimpleGraph.maxLapEigenvalue_top_fin_two
  have hη : 0 < η ∧ η < 1 / G.maxLapEigenvalue := by
    rw [hL]
    constructor <;> norm_num [η]
  have hμ : 0 < μ ∧
      ∀ k : Fin 2, maxEigenvalue (isHermitian_agentGramMatrix (H k)) < 1 / μ := by
    refine ⟨by norm_num [μ], fun k ↦ ?_⟩
    let u : Fin 2 → ℝ := fun j ↦ if k ≠ j then 1 else 0
    have hu : u ⬝ᵥ u ≤ 1 := by
      fin_cases k <;> simp [u, dotProduct]
    have hle : maxEigenvalue (isHermitian_agentGramMatrix (H k)) ≤ 1 :=
      maxEigenvalue_rankOne_le_one u hu
    have h1 : (1 : ℝ) < 1 / μ := by norm_num [μ]
    exact lt_of_le_of_lt hle h1
  let χ : Fin 2 × Fin 2 → ℝ := fun p ↦
    if p.2 = 0 then (if p.1 = 0 then 1 else -100) else 0
  have hχ : χ ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 (0, 0)
    simp [χ] at h
  have hneg : χ ⬝ᵥ (coopLmsMatrix G H η μ *ᵥ χ) < 0 := by
    have hval : χ ⬝ᵥ (coopLmsMatrix G H η μ *ᵥ χ) = -(43439 / 1000 : ℝ) := by
      simp only [coopLmsMatrix_def, consensusMatrix_def, coopLmsBlockDiag_def,
        agentBlockDiag_apply, localGradMatrix_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Matrix.kronecker_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.ofNat_apply,
        Nat.cast_ofNat, Matrix.smul_apply, Matrix.transpose_apply, SimpleGraph.lapMatrix_top,
        Fintype.card_fin, H, χ, G, η, μ, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
      norm_num
    rw [hval]
    norm_num
  exact ⟨hG, by decide, hker, hη, hμ, χ, hχ, hneg⟩

/-- Counterexample to Lemma 1 (`arXiv:2011.11927v1`, Section IV-A) when positive definiteness of `Q`
is interpreted spectrally (all eigenvalues real and strictly positive): on `K₂` (`m = 1 < N = 2`)
with `η = 3`, `μ = 1`, `H 0 = (3, 0)`, and `H 1 = (0, 3)`, every real eigenvalue of
`coopLmsMatrix G H η μ` is `4` or `10` (strictly positive), yet for the eigenvector
`v = ((1, 0), (-2, 0))` (and along the Algorithm 1 trajectory from `0` for `y 0 = -5/3, y 1 = 0`),
the single-step L2 error ratio strictly exceeds `λ_max(D) = 1`. -/
theorem coopLms_lemma1_spectralPosDef_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let H : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun k ↦
      Matrix.of fun _ j ↦ if k = j then 3 else 0
    let η : ℝ := 3
    let μ : ℝ := 1
    let Q := coopLmsMatrix G H η μ
    G.Connected ∧
      1 < 2 ∧
      (∀ x : Fin 2 → ℝ, (∀ k : Fin 2, H k *ᵥ x = 0) → x = 0) ∧
      (∀ (w : Fin 2 × Fin 2 → ℝ) (lam : ℝ), w ≠ 0 → Q *ᵥ w = lam • w → 0 < lam) ∧
      maxEigenvalue (isHermitian_coopLmsBlockDiag H μ) = 1 ∧
      (∃ v : Fin 2 × Fin 2 → ℝ, v ≠ 0 ∧
        maxEigenvalue (isHermitian_coopLmsBlockDiag H μ) * ‖WithLp.toLp 2 v‖ <
          ‖WithLp.toLp 2 (Q *ᵥ v)‖) ∧
      (∃ (y : Fin 2 → Fin 1 → ℝ) (χStar : Fin 2 × Fin 2 → ℝ),
        IsCoopLmsFixedPoint G H y η μ χStar ∧
        maxEigenvalue (isHermitian_coopLmsBlockDiag H μ) *
          ‖WithLp.toLp 2 (coopLmsGlobalIter G H y η μ 0 - χStar)‖ <
          ‖WithLp.toLp 2 (coopLmsGlobalIter G H y η μ 1 - χStar)‖) := by
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊤
  set H : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun k ↦
    Matrix.of fun _ j ↦ if k = j then 3 else 0
  set η : ℝ := 3
  set μ : ℝ := 1
  set Q := coopLmsMatrix G H η μ
  have hG : G.Connected := SimpleGraph.connected_top
  have hker : ∀ x : Fin 2 → ℝ, (∀ k : Fin 2, H k *ᵥ x = 0) → x = 0 := by
    intro x hx
    ext j
    have hj := congr_fun (hx j) 0
    simp only [H, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Pi.zero_apply]
      at hj
    fin_cases j <;> simp at hj <;> simpa using hj
  have hQ_apply : ∀ w : Fin 2 × Fin 2 → ℝ,
      (Q *ᵥ w) (0, 0) = 16 * w (0, 0) + 3 * w (1, 0) ∧
      (Q *ᵥ w) (1, 0) = -24 * w (0, 0) - 2 * w (1, 0) ∧
      (Q *ᵥ w) (0, 1) = -2 * w (0, 1) - 24 * w (1, 1) ∧
      (Q *ᵥ w) (1, 1) = 3 * w (0, 1) + 16 * w (1, 1) := by
    intro w
    simp_rw [sub_eq_add_neg]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [Q, coopLmsMatrix_def, consensusMatrix_def, coopLmsBlockDiag_def,
        agentBlockDiag_apply, localGradMatrix_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.kronecker_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.ofNat_apply,
        Nat.cast_ofNat, Matrix.smul_apply, Matrix.transpose_apply, SimpleGraph.lapMatrix_top,
        Fintype.card_fin, H, G, η, μ, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
      norm_num
  have heig_pos :
      ∀ (w : Fin 2 × Fin 2 → ℝ) (lam : ℝ), w ≠ 0 → Q *ᵥ w = lam • w → 0 < lam := by
    intro w lam hw heig
    obtain ⟨h00, h10, h01, h11⟩ := hQ_apply w
    have e00 : 16 * w (0, 0) + 3 * w (1, 0) = lam * w (0, 0) := by
      simpa [h00] using congr_fun heig (0, 0)
    have e10 : -24 * w (0, 0) - 2 * w (1, 0) = lam * w (1, 0) := by
      simpa [h10] using congr_fun heig (1, 0)
    have e01 : -2 * w (0, 1) - 24 * w (1, 1) = lam * w (0, 1) := by
      simpa [h01] using congr_fun heig (0, 1)
    have e11 : 3 * w (0, 1) + 16 * w (1, 1) = lam * w (1, 1) := by
      simpa [h11] using congr_fun heig (1, 1)
    have hpoly0 : (lam - 4) * (lam - 10) * w (0, 0) = 0 := by
      linear_combination (lam + 2) * e00.symm + 3 * e10.symm
    have hpoly1 : (lam - 4) * (lam - 10) * w (1, 1) = 0 := by
      linear_combination (lam + 2) * e11.symm + 3 * e01.symm
    have hroot : (lam - 4) * (lam - 10) = 0 := by
      by_cases hw00 : w (0, 0) ≠ 0
      · exact (mul_eq_zero.mp hpoly0).resolve_right hw00
      · push Not at hw00
        rw [hw00, mul_zero, zero_add, mul_zero] at e00
        have hw10 : w (1, 0) = 0 := by linarith
        by_cases hw11 : w (1, 1) ≠ 0
        · exact (mul_eq_zero.mp hpoly1).resolve_right hw11
        · push Not at hw11
          rw [hw11, mul_zero, add_zero, mul_zero] at e11
          have hw01 : w (0, 1) = 0 := by linarith
          exfalso
          apply hw
          ext ⟨i, j⟩
          fin_cases i <;> fin_cases j <;> assumption
    rcases mul_eq_zero.mp hroot with h4 | h10'
    · linarith
    · linarith
  have hDmax : maxEigenvalue (isHermitian_coopLmsBlockDiag H μ) = 1 := by
    simpa using maxEigenvalue_coopLmsBlockDiag_eq_one_of_lt (V := Fin 2) (by decide : 1 < 2) H
      (by norm_num [μ])
  let v : Fin 2 × Fin 2 → ℝ := fun p ↦
    if p.2 = 0 then (if p.1 = 0 then 1 else -2) else 0
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 (0, 0)
    simp [v] at h
  have hv_eig : Q *ᵥ v = (10 : ℝ) • v := by
    obtain ⟨h00, h10, h01, h11⟩ := hQ_apply v
    have h00' : (Q *ᵥ v) (0, 0) = ((10 : ℝ) • v) (0, 0) := by
      rw [h00]; simp [v]; norm_num
    have h01' : (Q *ᵥ v) (0, 1) = ((10 : ℝ) • v) (0, 1) := by
      rw [h01]; simp [v]
    have h10' : (Q *ᵥ v) (1, 0) = ((10 : ℝ) • v) (1, 0) := by
      rw [h10]; simp [v]; norm_num
    have h11' : (Q *ᵥ v) (1, 1) = ((10 : ℝ) • v) (1, 1) := by
      rw [h11]; simp [v]
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · exact h00'
    · exact h01'
    · exact h10'
    · exact h11'
  have hv_norm :
      maxEigenvalue (isHermitian_coopLmsBlockDiag H μ) * ‖WithLp.toLp 2 v‖ <
        ‖WithLp.toLp 2 (Q *ᵥ v)‖ := by
    have hvec : WithLp.toLp 2 (Q *ᵥ v) = (10 : ℝ) • WithLp.toLp 2 v := by
      ext p; simp [hv_eig]
    have hv_pos : 0 < ‖WithLp.toLp 2 v‖ :=
      norm_pos_iff.mpr fun h ↦ hv_ne (congrArg WithLp.ofLp h)
    rw [hDmax, one_mul, hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
  let y : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then -(5 / 3 : ℝ) else 0
  let χStar : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then -(5 / 9 : ℝ) else 0
  have hStar : IsCoopLmsFixedPoint G H y η μ χStar := by
    rw [isCoopLmsFixedPoint_iff]
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
    · simp only [coopLmsMatrix_def, consensusMatrix_def, coopLmsBlockDiag_def,
        agentBlockDiag_apply, localGradMatrix_def, coopLmsOffset_def, localGradOffset_def,
        Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.kronecker_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.ofNat_apply, Nat.cast_ofNat, Matrix.smul_apply,
        Matrix.transpose_apply, SimpleGraph.lapMatrix_top, Fintype.card_fin, H, y, χStar, G, η,
        μ, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero]
      norm_num
  have htraj :
      maxEigenvalue (isHermitian_coopLmsBlockDiag H μ) *
        ‖WithLp.toLp 2 (coopLmsGlobalIter G H y η μ 0 - χStar)‖ <
        ‖WithLp.toLp 2 (coopLmsGlobalIter G H y η μ 1 - χStar)‖ := by
    rw [hDmax, one_mul]
    have h0 : coopLmsGlobalIter G H y η μ 0 - χStar = -χStar := by
      simp [coopLmsGlobalIter_zero]
    have h1 : coopLmsGlobalIter G H y η μ 1 - χStar = Q *ᵥ (-χStar) := by
      simpa [Q] using coopLmsGlobalIter_sub_fixedPoint G hStar 0
    rw [h0, h1]
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hsq0 : (-χStar) (0, 0) ^ 2 + (-χStar) (0, 1) ^ 2 +
        ((-χStar) (1, 0) ^ 2 + (-χStar) (1, 1) ^ 2) = 50 / 81 := by
      simp [χStar]; norm_num
    obtain ⟨hq00, hq10, hq01, hq11⟩ := hQ_apply (-χStar)
    have hsq1 : (Q *ᵥ (-χStar)) (0, 0) ^ 2 + (Q *ᵥ (-χStar)) (0, 1) ^ 2 +
        ((Q *ᵥ (-χStar)) (1, 0) ^ 2 + (Q *ᵥ (-χStar)) (1, 1) ^ 2) = 25925 / 81 := by
      rw [hq00, hq01, hq10, hq11]
      simp [χStar]
      norm_num
    rw [hsq0, hsq1]
    norm_num
  exact ⟨hG, by decide, hker, heig_pos, hDmax, ⟨v, hv_ne, hv_norm⟩, ⟨y, χStar, hStar, htraj⟩⟩

/-- Witness showing that under `m < N` (`1 < 2`), `λ_max(D) = 1` (never `< 1`, contradicting
Section IV-A & IV-B of `arXiv:2011.11927v1`). -/
theorem maxEigenvalue_coopLmsBlockDiag_eq_one_witness :
    let H : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦
      Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let μ : ℝ := 1 / 2
    1 < 2 ∧
      (0 < μ ∧ ∀ k : Fin 2, maxEigenvalue (isHermitian_agentGramMatrix (H k)) < 1 / μ) ∧
      maxEigenvalue (isHermitian_coopLmsBlockDiag H μ) = 1 := by
  dsimp only
  set H : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦
    Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  set μ : ℝ := 1 / 2
  have hμ : 0 < μ ∧
      ∀ k : Fin 2, maxEigenvalue (isHermitian_agentGramMatrix (H k)) < 1 / μ := by
    refine ⟨by norm_num [μ], fun k ↦ ?_⟩
    let u : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
    have hu : u ⬝ᵥ u ≤ 1 := by simp [u, dotProduct]
    have hle := maxEigenvalue_rankOne_le_one u hu
    have h1 : (1 : ℝ) < 1 / μ := by norm_num [μ]
    exact lt_of_le_of_lt hle h1
  have hmax : maxEigenvalue (isHermitian_coopLmsBlockDiag H μ) = 1 := by
    simpa using maxEigenvalue_coopLmsBlockDiag_eq_one_of_lt (V := Fin 2) (by decide : 1 < 2) H
      (by norm_num [μ])
  exact ⟨by decide, hμ, hmax⟩

/-- Counterexample to Theorem 2 (`arXiv:2011.11927v1`, Section IV-B):
when `⋂_k ker(H_k) ≠ {0}` (e.g., `H 0 = H 1 = (1, 0)` on `K₂` with `η = 1/4`, `μ = 1/2`), all
step-size conditions hold, yet `1 ∉ (0, 1)` is an eigenvalue of `coopLmsMatrix G H η μ`. -/
theorem coopLmsMatrix_eigenvalue_one_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let H : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦
      Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let η : ℝ := 1 / 4
    let μ : ℝ := 1 / 2
    G.Connected ∧
      1 < 2 ∧
      (0 < η ∧ η < 1 / G.maxLapEigenvalue) ∧
      (0 < μ ∧ ∀ k : Fin 2, maxEigenvalue (isHermitian_agentGramMatrix (H k)) < 1 / μ) ∧
      ∃ v : Fin 2 × Fin 2 → ℝ, v ≠ 0 ∧
        coopLmsMatrix G H η μ *ᵥ v = (1 : ℝ) • v ∧ (1 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := by
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊤
  set H : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦
    Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  set η : ℝ := 1 / 4
  set μ : ℝ := 1 / 2
  have hG : G.Connected := SimpleGraph.connected_top
  have hL : G.maxLapEigenvalue = 2 := SimpleGraph.maxLapEigenvalue_top_fin_two
  have hη : 0 < η ∧ η < 1 / G.maxLapEigenvalue := by
    rw [hL]
    constructor <;> norm_num [η]
  have hμ : 0 < μ ∧
      ∀ k : Fin 2, maxEigenvalue (isHermitian_agentGramMatrix (H k)) < 1 / μ := by
    refine ⟨by norm_num [μ], fun k ↦ ?_⟩
    let u : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
    have hu : u ⬝ᵥ u ≤ 1 := by simp [u, dotProduct]
    have hle := maxEigenvalue_rankOne_le_one u hu
    have h1 : (1 : ℝ) < 1 / μ := by norm_num [μ]
    exact lt_of_le_of_lt hle h1
  let v : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.2 = 1 then 1 else 0
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 (0, 1)
    simp [v] at h
  have hv_eig : coopLmsMatrix G H η μ *ᵥ v = (1 : ℝ) • v := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
    · simp only [coopLmsMatrix_def, consensusMatrix_def, coopLmsBlockDiag_def,
        agentBlockDiag_apply, localGradMatrix_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.kronecker_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.ofNat_apply,
        Nat.cast_ofNat, Matrix.smul_apply, Matrix.transpose_apply, SimpleGraph.lapMatrix_top,
        Fintype.card_fin, H, v, G, η, μ, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero]
      norm_num
  have hnot : (1 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := by simp
  exact ⟨hG, by decide, hη, hμ, v, hv_ne, hv_eig, hnot⟩

/-! ### 2. Chebyshev PSOR Minimax Benchmarks (Section II-C & Section VI) -/

/-- Uniform Chebyshev PSOR minimax polynomial bounds for `[a, b] = [0.1, 1.0]` (Section II-C,
Fig. 1) at periods `T = 1` (`9/11`), `T = 2` (`81/161`), and `T = 4` (`6561/45281`). -/
theorem chebyshev_beta_benchmarks_fig1 :
    (∀ lam ∈ Set.Icc (1 / 10 : ℝ) 1,
      |(psorBetaPoly (chebyshevPsorFactor 1 (1 / 10) 1) 1).eval lam| ≤ 9 / 11) ∧
    (∀ lam ∈ Set.Icc (1 / 10 : ℝ) 1,
      |(psorBetaPoly (chebyshevPsorFactor 2 (1 / 10) 1) 2).eval lam| ≤ 81 / 161) ∧
    (∀ lam ∈ Set.Icc (1 / 10 : ℝ) 1,
      |(psorBetaPoly (chebyshevPsorFactor 4 (1 / 10) 1) 4).eval lam| ≤ 6561 / 45281) := by
  have ha : (0 : ℝ) < 1 / 10 := by norm_num
  have hab : (1 / 10 : ℝ) < 1 := by norm_num
  have hT1 : ((Polynomial.Chebyshev.T ℝ 1).eval ((1 + 1 / 10 : ℝ) / (1 - 1 / 10)))⁻¹ = 9 / 11 := by
    rw [Polynomial.Chebyshev.T_one]
    norm_num
  have hT2 : ((Polynomial.Chebyshev.T ℝ 2).eval ((1 + 1 / 10 : ℝ) / (1 - 1 / 10)))⁻¹ =
      81 / 161 := by
    rw [Polynomial.Chebyshev.T_two]
    norm_num
  have hT4 : ((Polynomial.Chebyshev.T ℝ 4).eval ((1 + 1 / 10 : ℝ) / (1 - 1 / 10)))⁻¹ =
      6561 / 45281 := by
    rw [show (4 : ℤ) = 2 * 2 by rfl, Polynomial.Chebyshev.T_mul, Polynomial.Chebyshev.T_two]
    simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  refine ⟨fun lam hlam ↦ ?_, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · exact (abs_eval_psorBetaPoly_chebyshev_le (by decide : 1 ≤ 1) ha hab hlam).trans_eq hT1
  · exact (abs_eval_psorBetaPoly_chebyshev_le (by decide : 1 ≤ 2) ha hab hlam).trans_eq hT2
  · exact (abs_eval_psorBetaPoly_chebyshev_le (by decide : 1 ≤ 4) ha hab hlam).trans_eq hT4

/-- Uniform Chebyshev PSOR minimax polynomial bounds for `[a, b] = [0.15, 1.0]` (Section VI-A &
VI-B) at periods `T = 1` (`17/23`) and `T = 2` (`289/769`). -/
theorem chebyshev_beta_benchmarks_sec6 :
    (∀ lam ∈ Set.Icc (3 / 20 : ℝ) 1,
      |(psorBetaPoly (chebyshevPsorFactor 1 (3 / 20) 1) 1).eval lam| ≤ 17 / 23) ∧
    (∀ lam ∈ Set.Icc (3 / 20 : ℝ) 1,
      |(psorBetaPoly (chebyshevPsorFactor 2 (3 / 20) 1) 2).eval lam| ≤ 289 / 769) := by
  have ha : (0 : ℝ) < 3 / 20 := by norm_num
  have hab : (3 / 20 : ℝ) < 1 := by norm_num
  have hT1 : ((Polynomial.Chebyshev.T ℝ 1).eval ((1 + 3 / 20 : ℝ) / (1 - 3 / 20)))⁻¹ = 17 / 23 := by
    rw [Polynomial.Chebyshev.T_one]
    norm_num
  have hT2 : ((Polynomial.Chebyshev.T ℝ 2).eval ((1 + 3 / 20 : ℝ) / (1 - 3 / 20)))⁻¹ =
      289 / 769 := by
    rw [Polynomial.Chebyshev.T_two]
    norm_num
  refine ⟨fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · exact (abs_eval_psorBetaPoly_chebyshev_le (by decide : 1 ≤ 1) ha hab hlam).trans_eq hT1
  · exact (abs_eval_psorBetaPoly_chebyshev_le (by decide : 1 ≤ 2) ha hab hlam).trans_eq hT2

/-! ### 3. Concrete Small-Graph Benchmarks and Intended-Domain Non-Vacuity (Section VI) -/

/-- Boolean adjacency predicate for the 10-vertex Krackhardt kite graph. -/
def krackhardtAdj (u v : Fin 10) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 1 || b == 2 || b == 3 || b == 5)) ||
  (a == 1 && (b == 3 || b == 4 || b == 6)) ||
  (a == 2 && (b == 3 || b == 5 || b == 7)) ||
  (a == 3 && (b == 4 || b == 5 || b == 6)) ||
  (a == 4 && b == 6) ||
  (a == 5 && b == 7) ||
  (a == 6 && b == 7) ||
  (a == 7 && b == 8) ||
  (a == 8 && b == 9)

/-- The 10-vertex, 18-edge Krackhardt kite graph from Table I (`arXiv:2011.11927v1`, Section VI-B).
-/
def krackhardtKiteGraph : SimpleGraph (Fin 10) where
  Adj u v := krackhardtAdj u v = true
  symm := ⟨fun {u v} h ↦ by
    simpa [krackhardtAdj, Nat.min_comm u.val v.val, Nat.max_comm u.val v.val] using h⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

instance : DecidableRel krackhardtKiteGraph.Adj := by
  unfold krackhardtKiteGraph; infer_instance

/-- The Krackhardt kite graph is connected, has `10` vertices, `18` edges, and degree sequence
`[4, 4, 4, 6, 3, 4, 4, 4, 2, 1]`. -/
theorem krackhardtKiteGraph_properties :
    krackhardtKiteGraph.Connected ∧
      Fintype.card (Fin 10) = 10 ∧
      krackhardtKiteGraph.edgeFinset.card = 18 ∧
      (∀ v : Fin 10, krackhardtKiteGraph.degree v = ![4, 4, 4, 6, 3, 4, 4, 4, 2, 1] v) := by
  have hreach : ∀ v : Fin 10, krackhardtKiteGraph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact (by decide : krackhardtKiteGraph.Adj 0 1).reachable
    · exact (by decide : krackhardtKiteGraph.Adj 0 2).reachable
    · exact (by decide : krackhardtKiteGraph.Adj 0 3).reachable
    · exact (by decide : krackhardtKiteGraph.Adj 0 1).reachable.trans
        (by decide : krackhardtKiteGraph.Adj 1 4).reachable
    · exact (by decide : krackhardtKiteGraph.Adj 0 5).reachable
    · exact (by decide : krackhardtKiteGraph.Adj 0 1).reachable.trans
        (by decide : krackhardtKiteGraph.Adj 1 6).reachable
    · exact (by decide : krackhardtKiteGraph.Adj 0 2).reachable.trans
        (by decide : krackhardtKiteGraph.Adj 2 7).reachable
    · exact ((by decide : krackhardtKiteGraph.Adj 0 2).reachable.trans
        (by decide : krackhardtKiteGraph.Adj 2 7).reachable).trans
        (by decide : krackhardtKiteGraph.Adj 7 8).reachable
    · exact (((by decide : krackhardtKiteGraph.Adj 0 2).reachable.trans
        (by decide : krackhardtKiteGraph.Adj 2 7).reachable).trans
        (by decide : krackhardtKiteGraph.Adj 7 8).reachable).trans
        (by decide : krackhardtKiteGraph.Adj 8 9).reachable
  have hconn : krackhardtKiteGraph.Connected :=
    ⟨fun u v ↦ (krackhardtKiteGraph.reachable_comm.mp (hreach u)).trans (hreach v)⟩
  have hedges : krackhardtKiteGraph.edgeFinset.card = 18 := by decide
  have hdeg : ∀ v : Fin 10,
      krackhardtKiteGraph.degree v = ![4, 4, 4, 6, 3, 4, 4, 4, 2, 1] v := by
    intro v
    fin_cases v <;> decide
  exact ⟨hconn, Fintype.card_fin 10, hedges, hdeg⟩

/-- Boolean adjacency predicate for the 12-vertex Chvátal graph. -/
def chvatalAdj (u v : Fin 12) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 1 || b == 4 || b == 5 || b == 6)) ||
  (a == 1 && (b == 2 || b == 7 || b == 8)) ||
  (a == 2 && (b == 3 || b == 5 || b == 6)) ||
  (a == 3 && (b == 4 || b == 7 || b == 9)) ||
  (a == 4 && (b == 8 || b == 10)) ||
  (a == 5 && (b == 9 || b == 11)) ||
  (a == 6 && (b == 10 || b == 11)) ||
  (a == 7 && (b == 10 || b == 11)) ||
  (a == 8 && (b == 9 || b == 11)) ||
  (a == 9 && b == 10)

/-- The 12-vertex, 24-edge 4-regular triangle-free 4-chromatic Chvátal graph from Table I
(`arXiv:2011.11927v1`, Section VI-B). -/
def chvatalGraph : SimpleGraph (Fin 12) where
  Adj u v := chvatalAdj u v = true
  symm := ⟨fun {u v} h ↦ by
    simpa [chvatalAdj, Nat.min_comm u.val v.val, Nat.max_comm u.val v.val] using h⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

instance : DecidableRel chvatalGraph.Adj := by
  unfold chvatalGraph; infer_instance

/-- The Chvátal graph is connected, 4-regular, triangle-free, non-3-colorable (`χ = 4`), and has
`12` vertices and `24` edges. -/
theorem chvatalGraph_properties :
    chvatalGraph.Connected ∧
      chvatalGraph.IsRegularOfDegree 4 ∧
      chvatalGraph.CliqueFree 3 ∧
      IsEmpty (chvatalGraph.Coloring (Fin 3)) ∧
      Fintype.card (Fin 12) = 12 ∧
      chvatalGraph.edgeFinset.card = 24 := by
  have hreach : ∀ v : Fin 12, chvatalGraph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact (by decide : chvatalGraph.Adj 0 1).reachable
    · exact (by decide : chvatalGraph.Adj 0 1).reachable.trans
        (by decide : chvatalGraph.Adj 1 2).reachable
    · exact (by decide : chvatalGraph.Adj 0 4).reachable.trans
        (by decide : chvatalGraph.Adj 4 3).reachable
    · exact (by decide : chvatalGraph.Adj 0 4).reachable
    · exact (by decide : chvatalGraph.Adj 0 5).reachable
    · exact (by decide : chvatalGraph.Adj 0 6).reachable
    · exact (by decide : chvatalGraph.Adj 0 1).reachable.trans
        (by decide : chvatalGraph.Adj 1 7).reachable
    · exact (by decide : chvatalGraph.Adj 0 1).reachable.trans
        (by decide : chvatalGraph.Adj 1 8).reachable
    · exact (by decide : chvatalGraph.Adj 0 5).reachable.trans
        (by decide : chvatalGraph.Adj 5 9).reachable
    · exact (by decide : chvatalGraph.Adj 0 4).reachable.trans
        (by decide : chvatalGraph.Adj 4 10).reachable
    · exact (by decide : chvatalGraph.Adj 0 5).reachable.trans
        (by decide : chvatalGraph.Adj 5 11).reachable
  have hconn : chvatalGraph.Connected :=
    ⟨fun u v ↦ (chvatalGraph.reachable_comm.mp (hreach u)).trans (hreach v)⟩
  have hreg : chvatalGraph.IsRegularOfDegree 4 := by
    intro v
    fin_cases v <;> decide
  have hno_tri : ∀ a : Fin 12,
      ∀ b ∈ chvatalGraph.neighborFinset a,
      ∀ c ∈ chvatalGraph.neighborFinset a,
      ¬chvatalGraph.Adj b c := by
    intro a
    fin_cases a <;> decide
  have htri : chvatalGraph.CliqueFree 3 := by
    rw [SimpleGraph.cliqueFree_iff_isEmpty_copy_top_fin]
    refine ⟨fun f ↦ hno_tri (f 0) (f 1)
      ((chvatalGraph.mem_neighborFinset _ _).mpr
        (f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)))
      (f 2)
      ((chvatalGraph.mem_neighborFinset _ _).mpr
        (f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)))
      (f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2))⟩
  have hnot3 : IsEmpty (chvatalGraph.Coloring (Fin 3)) := by
    refine ⟨fun c ↦ ?_⟩
    have hlt : ∀ u : Fin 12, (c u).val < 3 := fun u ↦ (c u).isLt
    have hadj : ∀ u v : Fin 12, chvatalGraph.Adj u v → (c u).val ≠ (c v).val :=
      fun u v h ↦ Fin.val_ne_of_ne (c.valid h)
    have e01 := hadj 0 1 (by decide)
    have e04 := hadj 0 4 (by decide)
    have e05 := hadj 0 5 (by decide)
    have e06 := hadj 0 6 (by decide)
    have e12 := hadj 1 2 (by decide)
    have e17 := hadj 1 7 (by decide)
    have e18 := hadj 1 8 (by decide)
    have e23 := hadj 2 3 (by decide)
    have e25 := hadj 2 5 (by decide)
    have e26 := hadj 2 6 (by decide)
    have e34 := hadj 3 4 (by decide)
    have e37 := hadj 3 7 (by decide)
    have e39 := hadj 3 9 (by decide)
    have e48 := hadj 4 8 (by decide)
    have e410 := hadj 4 10 (by decide)
    have e59 := hadj 5 9 (by decide)
    have e511 := hadj 5 11 (by decide)
    have e610 := hadj 6 10 (by decide)
    have e611 := hadj 6 11 (by decide)
    have e710 := hadj 7 10 (by decide)
    have e711 := hadj 7 11 (by decide)
    have e89 := hadj 8 9 (by decide)
    have e811 := hadj 8 11 (by decide)
    have e910 := hadj 9 10 (by decide)
    have h0 := hlt 0; have h1 := hlt 1; have h2 := hlt 2; have h3 := hlt 3
    have h4 := hlt 4; have h5 := hlt 5; have h6 := hlt 6; have h7 := hlt 7
    have h8 := hlt 8; have h9 := hlt 9; have h10 := hlt 10; have h11 := hlt 11
    omega
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges chvatalGraph
  simp_rw [hreg _] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  exact ⟨hconn, hreg, htri, hnot3, Fintype.card_fin 12, by omega⟩

/-- Boolean adjacency predicate for the 18-vertex Pappus graph. -/
def pappusAdj (u v : Fin 18) : Bool :=
  let d1 := (u.val + 18 - v.val) % 18
  let d2 := (v.val + 18 - u.val) % 18
  (d1 == 1 || (u.val % 6 == 0 && d1 == 13) ||
      (u.val % 6 == 1 && d1 == 11) || (u.val % 6 == 3 && d1 == 11)) ||
   (d2 == 1 || (v.val % 6 == 0 && d2 == 13) ||
      (v.val % 6 == 1 && d2 == 11) || (v.val % 6 == 3 && d2 == 11))

/-- The 18-vertex, 27-edge 3-regular Pappus graph (LCF `[5, 7, -7, 7, -7, -5]^3`) from Table I
(`arXiv:2011.11927v1`, Section VI-B). -/
def pappusGraph : SimpleGraph (Fin 18) where
  Adj u v := pappusAdj u v = true
  symm := ⟨fun {u v} h ↦ by
    simp only [pappusAdj, Bool.or_eq_true] at h ⊢
    exact h.symm⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

instance : DecidableRel pappusGraph.Adj := by
  unfold pappusGraph; infer_instance

/-- The Pappus graph is connected, 3-regular, and has `18` vertices and `27` edges. -/
theorem pappusGraph_properties :
    pappusGraph.Connected ∧
      pappusGraph.IsRegularOfDegree 3 ∧
      Fintype.card (Fin 18) = 18 ∧
      pappusGraph.edgeFinset.card = 27 := by
  have hstep : ∀ k : Fin 17,
      pappusGraph.Adj ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ := by
    intro k
    fin_cases k <;> decide
  have hreach_nat : ∀ k : ℕ, (hk : k < 18) → pappusGraph.Reachable 0 ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact SimpleGraph.Reachable.refl 0
    | succ k ih =>
      intro hk
      have hk18 : k < 18 := by omega
      have hk17 : k < 17 := by omega
      exact (ih hk18).trans (hstep ⟨k, hk17⟩).reachable
  have hreach : ∀ v : Fin 18, pappusGraph.Reachable 0 v := fun ⟨k, hk⟩ ↦ hreach_nat k hk
  have hconn : pappusGraph.Connected :=
    ⟨fun u v ↦ (pappusGraph.reachable_comm.mp (hreach u)).trans (hreach v)⟩
  have hreg : pappusGraph.IsRegularOfDegree 3 := by
    intro v
    fin_cases v <;> decide
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges pappusGraph
  simp_rw [hreg _] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  exact ⟨hconn, hreg, Fintype.card_fin 18, by omega⟩

/-- Intended-domain joint inhabitation witness on the Krackhardt kite graph (`|V| = 10`,
underdetermined observations `m = 2 < N = 3`, `eps = 0.05` as in Section VI-B): all hypotheses of
the centralized LMS, regularized cooperative LMS, spectral localization, linear convergence, and
Chebyshev PSOR convergence theorems are simultaneously satisfied without vacuity. -/
theorem intended_domain_krackhardt_witness :
    let G := krackhardtKiteGraph
    let H : Fin 10 → Matrix (Fin 2) (Fin 3) ℝ := fun k ↦
      Matrix.of fun i j ↦
        if k.val % 3 = 0 then (if i.val = j.val then 1 else 0)
        else if k.val % 3 = 1 then (if i.val + 1 = j.val then 1 else 0)
        else (if (i.val == 0 && j.val == 2) || (i.val == 1 && j.val == 0) then 1 else 0)
    let y : Fin 10 → Fin 2 → ℝ := fun k i ↦ (k.val : ℝ) + (i.val : ℝ) + 1
    let η := optimalEta G (1 / 20)
    let μ := optimalMu H (1 / 20)
    G.Connected ∧
      2 < 3 ∧
      (∀ x : Fin 3 → ℝ, (∀ k : Fin 10, H k *ᵥ x = 0) → x = 0) ∧
      (0 < η ∧ η < 1 / G.maxLapEigenvalue) ∧
      (0 < μ ∧ ∀ k : Fin 10, maxEigenvalue (isHermitian_agentGramMatrix (H k)) < 1 / μ) ∧
      (consensusMatrix G 3 η).PosDef ∧
      (coopLmsBlockDiag H μ).PosDef ∧
      (∃! xStar : Fin 3 → ℝ, IsLmsMinimizer H y xStar) ∧
      (∃! χStar : Fin 10 × Fin 3 → ℝ, IsCoopLmsMinimizer G H y η χStar) ∧
      (∃! χStar : Fin 10 × Fin 3 → ℝ, IsCoopLmsFixedPoint G H y η μ χStar) := by
  dsimp only
  set G := krackhardtKiteGraph
  set H : Fin 10 → Matrix (Fin 2) (Fin 3) ℝ := fun k ↦
    Matrix.of fun i j ↦
      if k.val % 3 = 0 then (if i.val = j.val then 1 else 0)
      else if k.val % 3 = 1 then (if i.val + 1 = j.val then 1 else 0)
      else (if (i.val == 0 && j.val == 2) || (i.val == 1 && j.val == 0) then 1 else 0)
  set y : Fin 10 → Fin 2 → ℝ := fun k i ↦ (k.val : ℝ) + (i.val : ℝ) + 1
  set η := optimalEta G (1 / 20)
  set μ := optimalMu H (1 / 20)
  have hG : G.Connected := krackhardtKiteGraph_properties.1
  have hker : ∀ x : Fin 3 → ℝ, (∀ k : Fin 10, H k *ᵥ x = 0) → x = 0 := by
    intro x hx
    have hx00 := congr_fun (hx 0) 0
    have hx01 := congr_fun (hx 0) 1
    have hx11 := congr_fun (hx 1) 1
    simp only [H, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
      Fin.isValue, Fin.val_zero, Nat.zero_mod, ↓reduceIte, Fin.val_one, Fin.val_two,
      zero_ne_one, Nat.reduceEqDiff, one_ne_zero, Nat.one_mod, Nat.reduceAdd,
      one_mul, zero_mul, add_zero, zero_add, Pi.zero_apply] at hx00 hx01 hx11
    ext j
    fin_cases j
    · exact hx00
    · exact hx01
    · exact hx11
  have hη : 0 < η ∧ η < 1 / G.maxLapEigenvalue :=
    optimalEta_pos_and_lt hG (by simp) (by norm_num) (by norm_num)
  have hH_ne : ∃ k : Fin 10, H k ≠ 0 := by
    refine ⟨0, fun h0 ↦ ?_⟩
    have h := congr_fun (congr_fun h0 0) 0
    simp [H] at h
  have hμ : 0 < μ ∧
      ∀ k : Fin 10, maxEigenvalue (isHermitian_agentGramMatrix (H k)) < 1 / μ :=
    optimalMu_pos_and_lt hH_ne (by norm_num) (by norm_num)
  have hM : (consensusMatrix G 3 η).PosDef :=
    posDef_consensusMatrix_of_connected_lt_inv hG 3 hη.2
  have hD : (coopLmsBlockDiag H μ).PosDef :=
    posDef_coopLmsBlockDiag_of_lt_inv H hμ.1 hμ.2
  refine ⟨hG, by decide, hker, hη, hμ, hM, hD,
    existsUnique_isLmsMinimizer H hker y,
    existsUnique_isCoopLmsMinimizer hG H hker y hη.1,
    existsUnique_isCoopLmsFixedPoint hG H y hη.1
      ((lt_div_iff₀ (maxLapEigenvalue_pos_of_connected hG)).mp hη.2) hμ.1 hD hker⟩

/-- Concrete Chebyshev PSOR acceleration witness on `K₂` (`m = 1 < N = 2`, `H 0 = (1, 0)`,
`H 1 = (0, 1)`, `η = 1/3`, `μ = 1/2`): all eigenvalues of `coopLmsErrorMatrix G H η μ` lie in
`[1/5, 4/5]`, and `chebCoopLms_weighted_error_le_of_eigenvalues` and
`chebCoopLms_euclidean_error_le_of_eigenvalues` yield a period-2 contraction factor of `9/41`. -/
theorem chebyshev_psor_k2_period2_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let H : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun k ↦
      Matrix.of fun _ j ↦ if k = j then 1 else 0
    let y : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else 2
    let η : ℝ := 1 / 3
    let μ : ℝ := 1 / 2
    let χStar : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 1 else 2
    have hM : (consensusMatrix G 2 η).PosDef :=
      posDef_consensusMatrix_of_connected_lt_inv SimpleGraph.connected_top 2
        (by rw [SimpleGraph.maxLapEigenvalue_top_fin_two]; norm_num [η])
    IsCoopLmsFixedPoint G H y η μ χStar ∧
      ∀ ℓ : ℕ,
        let e : ℕ → Fin 2 × Fin 2 → ℝ :=
          fun t p ↦ chebCoopLmsIter G H y η μ 2 (1 / 5) (4 / 5) t p.1 p.2 - χStar p
        let C : ℝ := ‖sqrtMatrix hM.posSemidef‖ * ‖invSqrtMatrix hM‖
        ‖WithLp.toLp 2 (invSqrtMatrix hM *ᵥ e (ℓ * 2))‖ ≤
            (9 / 41 : ℝ) ^ ℓ * ‖WithLp.toLp 2 (invSqrtMatrix hM *ᵥ e 0)‖ ∧
          ‖WithLp.toLp 2 (e (ℓ * 2))‖ ≤
            C * (9 / 41 : ℝ) ^ ℓ * ‖WithLp.toLp 2 (e 0)‖ := by
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊤
  set H : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun k ↦
    Matrix.of fun _ j ↦ if k = j then 1 else 0
  set y : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else 2
  set η : ℝ := 1 / 3
  set μ : ℝ := 1 / 2
  set χStar : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 1 else 2
  have hM : (consensusMatrix G 2 η).PosDef :=
    posDef_consensusMatrix_of_connected_lt_inv SimpleGraph.connected_top 2
      (by rw [SimpleGraph.maxLapEigenvalue_top_fin_two]; norm_num [η])
  have hStar : IsCoopLmsFixedPoint G H y η μ χStar := by
    rw [isCoopLmsFixedPoint_iff]
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
    · simp only [coopLmsMatrix_def, consensusMatrix_def, coopLmsBlockDiag_def,
        agentBlockDiag_apply, localGradMatrix_def, coopLmsOffset_def, localGradOffset_def,
        Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.kronecker_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.ofNat_apply, Nat.cast_ofNat, Matrix.smul_apply,
        Matrix.transpose_apply, SimpleGraph.lapMatrix_top, Fintype.card_fin, H, y, χStar, G, η,
        μ, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero]
      norm_num
  have hB_apply : ∀ w : Fin 2 × Fin 2 → ℝ,
      (coopLmsErrorMatrix G H η μ *ᵥ w) (0, 0) = 2 / 3 * w (0, 0) - 1 / 3 * w (1, 0) ∧
      (coopLmsErrorMatrix G H η μ *ᵥ w) (1, 0) = -(1 / 6) * w (0, 0) + 1 / 3 * w (1, 0) ∧
      (coopLmsErrorMatrix G H η μ *ᵥ w) (0, 1) = 1 / 3 * w (0, 1) - 1 / 6 * w (1, 1) ∧
      (coopLmsErrorMatrix G H η μ *ᵥ w) (1, 1) = -(1 / 3) * w (0, 1) + 2 / 3 * w (1, 1) := by
    intro w
    simp_rw [sub_eq_add_neg]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [coopLmsErrorMatrix_def, coopLmsMatrix_def, consensusMatrix_def,
        coopLmsBlockDiag_def, agentBlockDiag_apply, localGradMatrix_def, Matrix.mulVec,
        dotProduct, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.ofNat_apply, Nat.cast_ofNat, Matrix.smul_apply, Matrix.transpose_apply,
        SimpleGraph.lapMatrix_top, Fintype.card_fin, H, G, η, μ, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, ↓reduceIte, zero_ne_one,
        one_ne_zero]
      norm_num
  have hSpec : ∀ lam : ℝ,
      (∃ v : Fin 2 × Fin 2 → ℝ, v ≠ 0 ∧ coopLmsErrorMatrix G H η μ *ᵥ v = lam • v) →
      lam ∈ Set.Icc (1 / 5 : ℝ) (4 / 5) := by
    intro lam ⟨w, hw, heig⟩
    obtain ⟨h00, h10, h01, h11⟩ := hB_apply w
    have e00 : 2 / 3 * w (0, 0) - 1 / 3 * w (1, 0) = lam * w (0, 0) := by
      simpa [h00] using congr_fun heig (0, 0)
    have e10 : -(1 / 6) * w (0, 0) + 1 / 3 * w (1, 0) = lam * w (1, 0) := by
      simpa [h10] using congr_fun heig (1, 0)
    have e01 : 1 / 3 * w (0, 1) - 1 / 6 * w (1, 1) = lam * w (0, 1) := by
      simpa [h01] using congr_fun heig (0, 1)
    have e11 : -(1 / 3) * w (0, 1) + 2 / 3 * w (1, 1) = lam * w (1, 1) := by
      simpa [h11] using congr_fun heig (1, 1)
    have hpoly0 : (lam ^ 2 - lam + 1 / 6) * w (0, 0) = 0 := by
      linear_combination (lam - 1 / 3) * e00.symm - (1 / 3) * e10.symm
    have hpoly1 : (lam ^ 2 - lam + 1 / 6) * w (1, 1) = 0 := by
      linear_combination (lam - 1 / 3) * e11.symm - (1 / 3) * e01.symm
    have hquad : lam ^ 2 - lam + 1 / 6 = 0 := by
      by_cases hw00 : w (0, 0) ≠ 0
      · exact (mul_eq_zero.mp hpoly0).resolve_right hw00
      · push Not at hw00
        rw [hw00, mul_zero, zero_sub, mul_zero] at e00
        have hw10 : w (1, 0) = 0 := by linarith
        by_cases hw11 : w (1, 1) ≠ 0
        · exact (mul_eq_zero.mp hpoly1).resolve_right hw11
        · push Not at hw11
          rw [hw11, mul_zero, add_zero, mul_zero] at e11
          have hw01 : w (0, 1) = 0 := by linarith
          exfalso
          apply hw
          ext ⟨i, j⟩
          fin_cases i <;> fin_cases j <;> assumption
    rw [Set.mem_Icc]
    constructor <;> nlinarith
  have hT2 :
      ((Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval
        (((4 / 5 : ℝ) + 1 / 5) / (4 / 5 - 1 / 5)))⁻¹ = 9 / 41 := by
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl, Polynomial.Chebyshev.T_two]
    norm_num
  refine ⟨hStar, fun ℓ ↦ ?_⟩
  have hw := (chebCoopLms_weighted_error_le_of_eigenvalues G hStar hM (by decide : 1 ≤ 2)
    (by norm_num) (by norm_num) hSpec ℓ).2
  have he := chebCoopLms_euclidean_error_le_of_eigenvalues G hStar hM (by decide : 1 ≤ 2)
    (by norm_num) (by norm_num) hSpec ℓ
  rw [hT2] at hw he
  exact ⟨hw, he⟩

end Papers.arxiv_2011_11927
