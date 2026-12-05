module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanling Deng, Victor M. Calo, "A boundary
   penalization technique to remove outliers from isogeometric analysis on tensor-product
   meshes", arXiv:2010.08159 (v1), https://arxiv.org/abs/2010.08159v1, DOI:
   https://doi.org/10.1016/j.cma.2021.113907. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2010_08159.DispersionDefs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Bloch-Wave Dispersion Relations and Taylor Error Asymptotics

Global mass-symbol positivity, Bloch-wave row dispersion relations for unpenalized $C^2$ cubic
Dirichlet and $C^1$ quadratic Neumann matrices, Taylor error asymptotics as $\theta \to 0$ and
$\Lambda \to 0^+$, and refutation of the fourth-row constant (`arXiv:2010.08159v1`).

## Main declarations

* `Papers.arxiv_2010_08159.cubicMassDenom_ge`, `...cubicRow1Denom_ge`, `...quadMassDenom_ge`,
  `...quadRow1Denom_ge`, `...cubicBoundaryDispersionRow4Sin_eq_row4`, and `*_zero` lemmas.
* `Papers.arxiv_2010_08159.cubicBlochWave`, `...quadBlochWave`, `...cubicInternalDispersion_row`,
  `...cubicBoundaryDispersionRow1_row`..`Row4Sin_row`, `...quadInternalDispersion_row`,
  `...quadBoundaryDispersionSecond_row`, `...First_row`, `..._right_row_dispersion`.
* `Papers.arxiv_2010_08159.cubicInternalDispersion_isBigO`..`...Row4_lambda_isBigO`,
  `...quadInternalDispersion_isBigO`..`...Second_lambda_isBigO`,
  `...cubicBoundaryRow4_const_ne_printed`, `...not_cubicBoundaryDispersionRow4_printed_isBigO`.

## Source correspondence

* `or4IGArev.tex` (`arXiv:2010.08159v1`): Subsections 5.1–5.2.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2010_08159/README.md` for $42 / 40319$ vs
$14 / 13439$ in .
-/

public section
namespace Papers.arxiv_2010_08159
open scoped Matrix

/-! ### 1. Multiple-Angle Identities, Symbol Positivity, and Values at Zero -/

private def cosCheb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, c => c
  | k + 2, c => 2 * c * cosCheb (k + 1) c - cosCheb k c
private def sinCheb : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | k + 2, c => 2 * c * sinCheb (k + 1) c - sinCheb k c
private theorem cos_nat_mul : ∀ k : ℕ, ∀ θ : ℝ, Real.cos ((k : ℝ) * θ) = cosCheb k (Real.cos θ)
  | 0, _ => by simp [cosCheb]
  | 1, _ => by simp [cosCheb]
  | k + 2, θ => by
    have ha := Real.cos_add (((k + 1 : ℕ) : ℝ) * θ) θ
    have hs := Real.cos_sub (((k + 1 : ℕ) : ℝ) * θ) θ
    rw [show ((k + 1 : ℕ) : ℝ) * θ + θ = ((k + 2 : ℕ) : ℝ) * θ by push_cast; ring] at ha
    rw [show ((k + 1 : ℕ) : ℝ) * θ - θ = (k : ℝ) * θ by push_cast; ring] at hs
    rw [cosCheb, ← cos_nat_mul (k + 1), ← cos_nat_mul k]; linarith
private theorem sin_nat_mul :
    ∀ k : ℕ, ∀ θ : ℝ, Real.sin ((k : ℝ) * θ) = Real.sin θ * sinCheb k (Real.cos θ)
  | 0, _ => by simp [sinCheb]
  | 1, _ => by simp [sinCheb]
  | k + 2, θ => by
    have ha := Real.sin_add (((k + 1 : ℕ) : ℝ) * θ) θ
    have hs := Real.sin_sub (((k + 1 : ℕ) : ℝ) * θ) θ
    rw [show ((k + 1 : ℕ) : ℝ) * θ + θ = ((k + 2 : ℕ) : ℝ) * θ by push_cast; ring] at ha
    rw [show ((k + 1 : ℕ) : ℝ) * θ - θ = (k : ℝ) * θ by push_cast; ring] at hs
    have hrec : Real.sin (((k + 2 : ℕ) : ℝ) * θ) =
        2 * Real.cos θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) - Real.sin ((k : ℝ) * θ) := by linarith
    rw [hrec, sin_nat_mul (k + 1), sin_nat_mul k, sinCheb]; ring
private theorem cos_ofNat_mul (n : ℕ) [n.AtLeastTwo] (θ : ℝ) :
    Real.cos (no_index (OfNat.ofNat n) * θ) = cosCheb n (Real.cos θ) := by
  rw [← Nat.cast_ofNat, cos_nat_mul]; rfl
private theorem sin_ofNat_mul (n : ℕ) [n.AtLeastTwo] (θ : ℝ) :
    Real.sin (no_index (OfNat.ofNat n) * θ) = Real.sin θ * sinCheb n (Real.cos θ) := by
  rw [← Nat.cast_ofNat, sin_nat_mul]; rfl

/-- Uniform lower bound $136 \le 1208 + 1191\cos\theta + 120\cos(2\theta) + \cos(3\theta)$ on the
interior $C^2$ cubic mass symbol denominator. -/
theorem cubicMassDenom_ge (θ : ℝ) :
    136 ≤ 1208 + 1191 * Real.cos θ + 120 * Real.cos (2 * θ) + Real.cos (3 * θ) := by
  rw [Real.cos_two_mul, Real.cos_three_mul]
  have hc : 0 ≤ Real.cos θ + 1 := by linarith [Real.neg_one_le_cos θ]
  nlinarith [sq_nonneg (Real.cos θ + 1), mul_nonneg hc (sq_nonneg (Real.cos θ + 1))]
/-- Uniform lower bound $19 \le 430 + 526\cos\theta + 116\cos(2\theta) + \cos(3\theta)$ on the
first-row $C^2$ cubic boundary mass denominator. -/
theorem cubicRow1Denom_ge (θ : ℝ) :
    19 ≤ 430 + 526 * Real.cos θ + 116 * Real.cos (2 * θ) + Real.cos (3 * θ) := by
  rw [Real.cos_two_mul, Real.cos_three_mul]
  have hc : 0 ≤ Real.cos θ + 1 := by linarith [Real.neg_one_le_cos θ]
  nlinarith [sq_nonneg (Real.cos θ + 1), mul_nonneg hc (sq_nonneg (Real.cos θ + 1))]
/-- Uniform lower bound $8 \le 33 + 26\cos\theta + \cos(2\theta)$ on the interior $C^1$ quadratic
mass symbol denominator. -/
theorem quadMassDenom_ge (θ : ℝ) : 8 ≤ 33 + 26 * Real.cos θ + Real.cos (2 * θ) := by
  rw [Real.cos_two_mul]; nlinarith [Real.neg_one_le_cos θ]
/-- Uniform lower bound $8 \le 9 + \cos\theta$ on the first-row $C^1$ quadratic Neumann boundary
mass denominator. -/
theorem quadRow1Denom_ge (θ : ℝ) : 8 ≤ 9 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
private theorem cubicRow4Sin_den_eq (θ : ℝ) :
    3 * Real.sin θ + 239 * Real.sin (2 * θ) + 2382 * Real.sin (3 * θ) + 4832 * Real.sin (4 * θ) +
      2382 * Real.sin (5 * θ) + 240 * Real.sin (6 * θ) + 2 * Real.sin (7 * θ) =
    Real.sin θ * (4769 + 10622 * Real.cos θ + 9532 * Real.cos (2 * θ) + 10144 * Real.cos (3 * θ) +
      4768 * Real.cos (4 * θ) + 480 * Real.cos (5 * θ) + 4 * Real.cos (6 * θ)) := by
  simp only [sin_ofNat_mul, cos_ofNat_mul]; dsimp [cosCheb, sinCheb]; ring
/-- Whenever $\sin\theta \ne 0$, `cubicBoundaryDispersionRow4Sin` coincides with its smooth
cosine-factored extension `cubicBoundaryDispersionRow4`. -/
theorem cubicBoundaryDispersionRow4Sin_eq_row4 {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    cubicBoundaryDispersionRow4Sin θ = cubicBoundaryDispersionRow4 θ := by
  have hnum : 84 * (96 * Real.sin (2 * θ) + 1176 * Real.sin (3 * θ) + 2496 * Real.sin (4 * θ) +
      1176 * Real.sin (5 * θ) + 96 * Real.sin (6 * θ)) = Real.sin θ *
    (2016 * (98 + 224 * Real.cos θ + 196 * Real.cos (2 * θ) + 216 * Real.cos (3 * θ) +
      98 * Real.cos (4 * θ) + 8 * Real.cos (5 * θ))) := by
    simp only [sin_ofNat_mul, cos_ofNat_mul]; dsimp [cosCheb, sinCheb]; ring
  rw [cubicBoundaryDispersionRow4Sin_def, cubicBoundaryDispersionRow4_def, hnum,
    cubicRow4Sin_den_eq, mul_div_mul_left _ _ hθ]
/-- Exact value $\Lambda^h(0) = 0$ of `cubicInternalDispersion` at $\theta = 0$. -/
@[simp] theorem cubicInternalDispersion_zero : cubicInternalDispersion 0 = 0 := by
  rw [cubicInternalDispersion_def]; norm_num
/-- Exact value $\Lambda^h(0) = 0$ of `quadInternalDispersion` at $\theta = 0$. -/
@[simp] theorem quadInternalDispersion_zero : quadInternalDispersion 0 = 0 := by
  rw [quadInternalDispersion_def]; norm_num
/-- Exact value $0$ of `quadBoundaryDispersionFirst` at $\theta = 0$. -/
@[simp] theorem quadBoundaryDispersionFirst_zero : quadBoundaryDispersionFirst 0 = 0 := by
  rw [quadBoundaryDispersionFirst_def]; norm_num
/-- Exact value $0$ of `quadBoundaryDispersionSecond` at $\theta = 0$. -/
@[simp] theorem quadBoundaryDispersionSecond_zero : quadBoundaryDispersionSecond 0 = 0 := by
  rw [quadBoundaryDispersionSecond_def]; norm_num
/-- Exact limit $1302 / 1073$ of `cubicBoundaryDispersionRow1` at $\theta = 0$. -/
@[simp] theorem cubicBoundaryDispersionRow1_zero : cubicBoundaryDispersionRow1 0 = 1302 / 1073 := by
  rw [cubicBoundaryDispersionRow1_def]; norm_num
/-- Exact limit $518 / 1769$ of `cubicBoundaryDispersionRow2` at $\theta = 0$. -/
@[simp] theorem cubicBoundaryDispersionRow2_zero : cubicBoundaryDispersionRow2 0 = 518 / 1769 := by
  rw [cubicBoundaryDispersionRow2_def]; norm_num
/-- Exact limit $42 / 941$ of `cubicBoundaryDispersionRow3` at $\theta = 0$. -/
@[simp] theorem cubicBoundaryDispersionRow3_zero : cubicBoundaryDispersionRow3 0 = 42 / 941 := by
  rw [cubicBoundaryDispersionRow3_def]; norm_num
/-- Exact limit $42 / 40319$ of `cubicBoundaryDispersionRow4` at $\theta = 0$. -/
@[simp] theorem cubicBoundaryDispersionRow4_zero : cubicBoundaryDispersionRow4 0 = 42 / 40319 := by
  rw [cubicBoundaryDispersionRow4_def]; norm_num

/-! ### 2. Row-Wise Bloch-Wave Dispersion Relations and Boundary Symmetry -/

/-- Discrete sine Bloch-wave ansatz $U_k(\theta) = \sin((k + 1)\theta)$ on $\mathrm{Fin}\,(N + 1)$
for the unpenalized $C^2$ cubic Dirichlet problem. -/
noncomputable def cubicBlochWave (N : ℕ) (θ : ℝ) : Fin (N + 1) → ℝ :=
  fun k ↦ Real.sin (((k.1 + 1 : ℕ) : ℝ) * θ)
theorem cubicBlochWave_def (N : ℕ) (θ : ℝ) :
    cubicBlochWave N θ = fun k ↦ Real.sin (((k.1 + 1 : ℕ) : ℝ) * θ) := by rfl
@[simp, grind =] theorem cubicBlochWave_apply (N : ℕ) (θ : ℝ) (k : Fin (N + 1)) :
    cubicBlochWave N θ k = Real.sin (((k.1 + 1 : ℕ) : ℝ) * θ) := by rfl
/-- Half-shifted discrete cosine Bloch-wave ansatz $U_k(\theta) = \cos((k - 1/2)\theta)$ on
$\mathrm{Fin}\,(N + 2)$ for the unpenalized $C^1$ quadratic Neumann problem. -/
noncomputable def quadBlochWave (N : ℕ) (θ : ℝ) : Fin (N + 2) → ℝ :=
  fun k ↦ Real.cos (((k.1 : ℝ) - 1 / 2) * θ)
theorem quadBlochWave_def (N : ℕ) (θ : ℝ) :
    quadBlochWave N θ = fun k ↦ Real.cos (((k.1 : ℝ) - 1 / 2) * θ) := by rfl
@[simp, grind =] theorem quadBlochWave_apply (N : ℕ) (θ : ℝ) (k : Fin (N + 2)) :
    quadBlochWave N θ k = Real.cos (((k.1 : ℝ) - 1 / 2) * θ) := by rfl

private theorem eq_mul_add_div {L A N D M s : ℝ} (hD : D ≠ 0)
    (h : L * D = s * (A * D + N) * M) : L = (s * (A + N / D)) * M := by
  field_simp; linear_combination h
private theorem cubicCorrK_eq_zero {a b : ℕ} (h : 4 ≤ a ∨ 4 ≤ b) : cubicLeftStiffnessCorr a b = 0 :=
  by rw [cubicLeftStiffnessCorr_eq]; split_ifs <;> first | rfl | omega
private theorem cubicCorrM_eq_zero {a b : ℕ} (h : 4 ≤ a ∨ 4 ≤ b) : cubicLeftMassCorr a b = 0 := by
  rw [cubicLeftMassCorr_eq]; split_ifs <;> first | rfl | omega
private theorem quadCorrK_eq_zero {a b : ℕ} (h : 3 ≤ a ∨ 3 ≤ b) : quadLeftStiffnessCorr a b = 0 :=
  by rw [quadLeftStiffnessCorr_eq]; split_ifs <;> first | rfl | omega
private theorem quadCorrM_eq_zero {a b : ℕ} (h : 3 ≤ a ∨ 3 ≤ b) : quadLeftMassCorr a b = 0 := by
  rw [quadLeftMassCorr_eq]; split_ifs <;> first | rfl | omega
private theorem formula_mulVec_interior {M m L : ℕ} (ξ : ℕ → ℝ) (c : ℝ) (corr : ℕ → ℕ → ℝ)
    (v : Fin M → ℝ) (i : Fin M) (h1 : ∀ k, corr i.1 k = 0) (h2 : ∀ k, corr (L - i.1) k = 0) :
    ((bandedToeplitz M m ξ +
        c • Matrix.of fun a b : Fin M ↦ corr a.1 b.1 + corr (L - a.1) (L - b.1)) *ᵥ v) i =
      (bandedToeplitz M m ξ *ᵥ v) i := by simp [Matrix.mulVec, dotProduct, h1, h2]
private theorem natAbs_window {i m d : ℕ} (hi : m ≤ i) :
    (((i - m + d : ℕ) : ℤ) - i).natAbs = ((d : ℤ) - m).natAbs := by omega
private theorem sum_fin_window {M w s : ℕ} (hs : s + w ≤ M) (f : Fin M → ℝ)
    (hf : ∀ k : Fin M, k.1 < s ∨ s + w ≤ k.1 → f k = 0) :
    ∑ k : Fin M, f k = ∑ j : Fin w, f ⟨s + j.1, by omega⟩ := by
  rw [← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.filter fun k : Fin M ↦ s ≤ k.1 ∧ k.1 < s + w))
    (fun k _ hk ↦ hf k (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega))]
  exact (Finset.sum_bij (fun (j : Fin w) _ ↦ (⟨s + j.1, by omega⟩ : Fin M)) (fun _ _ ↦ by simp)
    (fun a _ b _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.1 - s, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun _ _ ↦ rfl)).symm

private theorem bandedToeplitz3_mulVec_sin {N : ℕ} (ξ : ℕ → ℝ) (θ : ℝ) {i : Fin (N + 1)}
    (hi₁ : 3 ≤ i.1) (hi₂ : i.1 + 3 ≤ N) :
    (bandedToeplitz (N + 1) 3 ξ *ᵥ cubicBlochWave N θ) i = Real.sin (((i.1 + 1 : ℕ) : ℝ) * θ) *
      (ξ 0 + 2 * ξ 1 * Real.cos θ + 2 * ξ 2 * Real.cos (2 * θ) + 2 * ξ 3 * Real.cos (3 * θ)) := by
  have hsh (d : ℕ) : (((i.1 - 3 + d + 1 : ℕ) : ℝ) * θ) =
      ((i.1 + 1 : ℕ) : ℝ) * θ + ((d : ℝ) - 3) * θ := by push_cast [hi₁]; ring
  rw [Matrix.mulVec, dotProduct, sum_fin_window (s := i.1 - 3) (w := 7) (by omega)]
  · simp only [bandedToeplitz_apply, cubicBlochWave_apply, natAbs_window hi₁, hsh,
      Fin.sum_univ_seven, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 7).1 = 3 from rfl, show (4 : Fin 7).1 = 4 from rfl,
      show (5 : Fin 7).1 = 5 from rfl, show (6 : Fin 7).1 = 6 from rfl]
    norm_num only [Int.reduceNeg, Int.reduceSub, Int.reduceAbs, Nat.reduceLeDiff, ↓reduceIte,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    simp only [neg_mul, one_mul, zero_mul, Real.sin_add, Real.sin_neg, Real.cos_neg,
      Real.sin_zero, Real.cos_zero]; ring
  · intro k hk; have hlt : ¬ ((k : ℤ) - (i : ℤ)).natAbs ≤ 3 := by omega
    simp [bandedToeplitz_apply, hlt]
/-- Interior row dispersion relation for unpenalized $C^2$ cubic Dirichlet matrices ($4 \le i$,
$i + 4 \le N$). -/
theorem cubicInternalDispersion_row {N : ℕ} (θ : ℝ) {i : Fin (N + 1)}
    (hi₁ : 4 ≤ i.1) (hi₂ : i.1 + 4 ≤ N) :
    (cubicDirichletKFormula N *ᵥ cubicBlochWave N θ) i =
      ((N : ℝ) ^ 2 * cubicInternalDispersion θ) *
        (cubicDirichletMFormula N *ᵥ cubicBlochWave N θ) i := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); rw [cubicInternalDispersion_def]
  refine eq_mul_add_div (by linarith [cubicMassDenom_ge θ]) ?_
  rw [cubicDirichletKFormula_def, cubicDirichletMFormula_def,
    formula_mulVec_interior _ _ _ _ _ (fun _ ↦ cubicCorrK_eq_zero (Or.inl hi₁))
      (fun _ ↦ cubicCorrK_eq_zero (Or.inl (by omega))),
    formula_mulVec_interior _ _ _ _ _ (fun _ ↦ cubicCorrM_eq_zero (Or.inl hi₁))
      (fun _ ↦ cubicCorrM_eq_zero (Or.inl (by omega))),
    bandedToeplitz3_mulVec_sin _ θ (by omega) (by omega),
    bandedToeplitz3_mulVec_sin _ θ (by omega) (by omega)]
  norm_num [one_div_one_div]; field_simp; ring

private def cubicRowEntry (ξ : ℕ → ℝ) (c : ℝ) (corr : ℕ → ℕ → ℝ) (r j : ℕ) : ℝ :=
  (if ((j : ℤ) - (r : ℤ)).natAbs ≤ 3 then ξ ((j : ℤ) - (r : ℤ)).natAbs else 0) + c * corr r j
private def cubicSinSumPoly (f : ℕ → ℝ) (c : ℝ) : ℝ :=
  f 0 * sinCheb 1 c + f 1 * sinCheb 2 c + f 2 * sinCheb 3 c + f 3 * sinCheb 4 c +
    f 4 * sinCheb 5 c + f 5 * sinCheb 6 c + f 6 * sinCheb 7 c
private theorem cubicBoundary_eval {N : ℕ} (hN : 7 ≤ N) (ξ : ℕ → ℝ) (corr : ℕ → ℕ → ℝ)
    (hz : ∀ a b, 4 ≤ a ∨ 4 ≤ b → corr a b = 0) (c θ : ℝ) (r : ℕ) (hr : r ≤ 3) :
    ((bandedToeplitz (N + 1) 3 ξ +
        c • Matrix.of fun a b : Fin (N + 1) ↦ corr a.1 b.1 + corr (N - a.1) (N - b.1)) *ᵥ
      cubicBlochWave N θ) ⟨r, by omega⟩ =
      Real.sin θ * cubicSinSumPoly (cubicRowEntry ξ c corr r) (Real.cos θ) := by
  rw [Matrix.mulVec, dotProduct, sum_fin_window (s := 0) (w := 7) (by omega)]
  · simp only [Nat.zero_add, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      bandedToeplitz_apply, cubicBlochWave_apply, hz (N - r) _ (Or.inl (by omega)), add_zero,
      sin_nat_mul, Fin.sum_univ_seven, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 7).1 = 3 from rfl, show (4 : Fin 7).1 = 4 from rfl,
      show (5 : Fin 7).1 = 5 from rfl, show (6 : Fin 7).1 = 6 from rfl]
    dsimp [cubicSinSumPoly, cubicRowEntry]; ring
  · intro k hk; have hlt : ¬ ((k.1 : ℤ) - (r : ℤ)).natAbs ≤ 3 := by omega
    simp [Matrix.add_apply, Matrix.of_apply, smul_eq_mul, bandedToeplitz_apply, hlt,
      hz r k.1 (Or.inr (by omega)), hz (N - r) _ (Or.inl (by omega))]
private theorem cubicBoundary_row_expand {N : ℕ} (hN : 7 ≤ N) (θ : ℝ) (r : ℕ)
    {f : ℝ → ℝ} {A Num Den : ℝ} (hf : f θ = A + Num / Den) (hden : Den ≠ 0)
    (hr : r ≤ 3 := by omega) (hgoal :
      cubicSinSumPoly (cubicRowEntry (cubicStiffnessStencil (1 / (N : ℝ))) (N : ℝ)
          cubicLeftStiffnessCorr r) (Real.cos θ) * Den =
        (N : ℝ) ^ 2 * (A * Den + Num) *
          cubicSinSumPoly (cubicRowEntry (cubicMassStencil (1 / (N : ℝ))) (1 / (N : ℝ))
            cubicLeftMassCorr r) (Real.cos θ) := by
      have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [cos_ofNat_mul]
      norm_num [cubicSinSumPoly, cubicRowEntry, cubicLeftStiffnessCorr_eq, cubicLeftMassCorr_eq,
        cosCheb, sinCheb]
      field_simp; ring) :
    (cubicDirichletKFormula N *ᵥ cubicBlochWave N θ) ⟨r, by omega⟩ =
      ((N : ℝ) ^ 2 * f θ) *
        (cubicDirichletMFormula N *ᵥ cubicBlochWave N θ) ⟨r, by omega⟩ := by
  rw [hf]; refine eq_mul_add_div hden ?_
  rw [cubicDirichletKFormula_def, cubicDirichletMFormula_def,
    cubicBoundary_eval hN _ _ (fun _ _ ↦ cubicCorrK_eq_zero) _ θ r hr,
    cubicBoundary_eval hN _ _ (fun _ _ ↦ cubicCorrM_eq_zero) _ θ r hr]
  linear_combination Real.sin θ * hgoal

/-- First-row (`i = 0`) boundary dispersion relation for unpenalized $C^2$ cubic Dirichlet matrices
with $7 \le N$. -/
theorem cubicBoundaryDispersionRow1_row {N : ℕ} (hN : 7 ≤ N) (θ : ℝ) :
    (cubicDirichletKFormula N *ᵥ cubicBlochWave N θ) ⟨0, by omega⟩ =
      ((N : ℝ) ^ 2 * cubicBoundaryDispersionRow1 θ) *
        (cubicDirichletMFormula N *ᵥ cubicBlochWave N θ) ⟨0, by omega⟩ :=
  cubicBoundary_row_expand hN θ 0 (cubicBoundaryDispersionRow1_def θ)
    (by linarith [cubicRow1Denom_ge θ])
/-- Second-row (`i = 1`) boundary dispersion relation for unpenalized $C^2$ cubic Dirichlet
matrices with $7 \le N$ and nonvanishing second-row mass denominator. -/
theorem cubicBoundaryDispersionRow2_row {N : ℕ} (hN : 7 ≤ N) {θ : ℝ}
    (hden : 3841 + 7066 * Real.cos θ + 4532 * Real.cos (2 * θ) + 478 * Real.cos (3 * θ) +
      4 * Real.cos (4 * θ) ≠ 0) :
    (cubicDirichletKFormula N *ᵥ cubicBlochWave N θ) ⟨1, by omega⟩ =
      ((N : ℝ) ^ 2 * cubicBoundaryDispersionRow2 θ) *
        (cubicDirichletMFormula N *ᵥ cubicBlochWave N θ) ⟨1, by omega⟩ :=
  cubicBoundary_row_expand hN θ 1 (cubicBoundaryDispersionRow2_def θ) hden
/-- Third-row (`i = 2`) boundary dispersion relation for unpenalized $C^2$ cubic Dirichlet matrices
with $7 \le N$ and nonvanishing third-row mass denominator. -/
theorem cubicBoundaryDispersionRow3_row {N : ℕ} (hN : 7 ≤ N) {θ : ℝ}
    (hden : 1355 + 2324 * Real.cos θ + 2536 * Real.cos (2 * θ) + 1192 * Real.cos (3 * θ) +
      120 * Real.cos (4 * θ) + Real.cos (5 * θ) ≠ 0) :
    (cubicDirichletKFormula N *ᵥ cubicBlochWave N θ) ⟨2, by omega⟩ =
      ((N : ℝ) ^ 2 * cubicBoundaryDispersionRow3 θ) *
        (cubicDirichletMFormula N *ᵥ cubicBlochWave N θ) ⟨2, by omega⟩ :=
  cubicBoundary_row_expand hN θ 2 (cubicBoundaryDispersionRow3_def θ) hden
/-- Fourth-row (`i = 3`) boundary dispersion relation in smooth cosine-factored form for $7 \le N$
and nonvanishing cosine denominator. -/
theorem cubicBoundaryDispersionRow4_row {N : ℕ} (hN : 7 ≤ N) {θ : ℝ}
    (hden : 4769 + 10622 * Real.cos θ + 9532 * Real.cos (2 * θ) + 10144 * Real.cos (3 * θ) +
      4768 * Real.cos (4 * θ) + 480 * Real.cos (5 * θ) + 4 * Real.cos (6 * θ) ≠ 0) :
    (cubicDirichletKFormula N *ᵥ cubicBlochWave N θ) ⟨3, by omega⟩ =
      ((N : ℝ) ^ 2 * cubicBoundaryDispersionRow4 θ) *
        (cubicDirichletMFormula N *ᵥ cubicBlochWave N θ) ⟨3, by omega⟩ :=
  cubicBoundary_row_expand hN θ 3 (cubicBoundaryDispersionRow4_def θ) hden
/-- Fourth-row (`i = 3`) boundary dispersion relation in sine-sum ratio form for $7 \le N$ and
nonvanishing sine-sum denominator. -/
theorem cubicBoundaryDispersionRow4Sin_row {N : ℕ} (hN : 7 ≤ N) {θ : ℝ}
    (hden : 3 * Real.sin θ + 239 * Real.sin (2 * θ) + 2382 * Real.sin (3 * θ) +
      4832 * Real.sin (4 * θ) + 2382 * Real.sin (5 * θ) + 240 * Real.sin (6 * θ) +
      2 * Real.sin (7 * θ) ≠ 0) :
    (cubicDirichletKFormula N *ᵥ cubicBlochWave N θ) ⟨3, by omega⟩ =
      ((N : ℝ) ^ 2 * cubicBoundaryDispersionRow4Sin θ) *
        (cubicDirichletMFormula N *ᵥ cubicBlochWave N θ) ⟨3, by omega⟩ := by
  rw [cubicRow4Sin_den_eq] at hden; rcases mul_ne_zero_iff.mp hden with ⟨hsin, hcos⟩
  rw [cubicBoundaryDispersionRow4Sin_eq_row4 hsin]; exact cubicBoundaryDispersionRow4_row hN hcos

private theorem bandedToeplitz2_mulVec_cos {N : ℕ} (ξ : ℕ → ℝ) (θ : ℝ) {i : Fin (N + 2)}
    (hi₁ : 2 ≤ i.1) (hi₂ : i.1 + 1 ≤ N) :
    (bandedToeplitz (N + 2) 2 ξ *ᵥ quadBlochWave N θ) i = Real.cos (((i.1 : ℝ) - 1 / 2) * θ) *
      (ξ 0 + 2 * ξ 1 * Real.cos θ + 2 * ξ 2 * Real.cos (2 * θ)) := by
  have hsh (d : ℕ) : (((i.1 - 2 + d : ℕ) : ℝ) - 1 / 2) * θ =
      ((i.1 : ℝ) - 1 / 2) * θ + ((d : ℝ) - 2) * θ := by push_cast [hi₁]; ring
  rw [Matrix.mulVec, dotProduct, sum_fin_window (s := i.1 - 2) (w := 5) (by omega)]
  · simp only [bandedToeplitz_apply, quadBlochWave_apply, natAbs_window hi₁, hsh,
      Fin.sum_univ_five, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl]
    norm_num only [Int.reduceNeg, Int.reduceSub, Int.reduceAbs, Nat.reduceLeDiff, ↓reduceIte,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    simp only [neg_mul, one_mul, zero_mul, Real.cos_add, Real.sin_neg, Real.cos_neg,
      Real.sin_zero, Real.cos_zero]; ring
  · intro k hk; have hlt : ¬ ((k : ℤ) - (i : ℤ)).natAbs ≤ 2 := by omega
    simp [bandedToeplitz_apply, hlt]
/-- Interior row dispersion relation for unpenalized $C^1$ quadratic Neumann matrices ($3 \le i$,
$i + 2 \le N$). -/
theorem quadInternalDispersion_row {N : ℕ} (θ : ℝ) {i : Fin (N + 2)}
    (hi₁ : 3 ≤ i.1) (hi₂ : i.1 + 2 ≤ N) :
    (quadNeumannKFormula N *ᵥ quadBlochWave N θ) i =
      ((N : ℝ) ^ 2 * quadInternalDispersion θ) *
        (quadNeumannMFormula N *ᵥ quadBlochWave N θ) i := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); rw [quadInternalDispersion_def]
  refine eq_mul_add_div (by linarith [quadMassDenom_ge θ]) ?_
  rw [quadNeumannKFormula_def, quadNeumannMFormula_def,
    formula_mulVec_interior _ _ _ _ _ (fun _ ↦ quadCorrK_eq_zero (Or.inl hi₁))
      (fun _ ↦ quadCorrK_eq_zero (Or.inl (by omega))),
    formula_mulVec_interior _ _ _ _ _ (fun _ ↦ quadCorrM_eq_zero (Or.inl hi₁))
      (fun _ ↦ quadCorrM_eq_zero (Or.inl (by omega))),
    bandedToeplitz2_mulVec_cos _ θ (by omega) (by omega),
    bandedToeplitz2_mulVec_cos _ θ (by omega) (by omega)]
  norm_num [one_div_one_div]; field_simp; ring

private def quadRowEntry (ξ : ℕ → ℝ) (c : ℝ) (corr : ℕ → ℕ → ℝ) (r j : ℕ) : ℝ :=
  (if ((j : ℤ) - (r : ℤ)).natAbs ≤ 2 then ξ ((j : ℤ) - (r : ℤ)).natAbs else 0) + c * corr r j
private def quadCosSumPoly (f : ℕ → ℝ) (c : ℝ) : ℝ :=
  f 0 + f 1 + f 2 * (2 * c - 1) + f 3 * (4 * c ^ 2 - 2 * c - 1)
private theorem quadBoundary_eval {N : ℕ} (hN : 3 ≤ N) (ξ : ℕ → ℝ) (corr : ℕ → ℕ → ℝ)
    (hz : ∀ a b, 3 ≤ a ∨ 3 ≤ b → corr a b = 0) (c θ : ℝ) (r : ℕ) (hr : r ≤ 1) :
    ((bandedToeplitz (N + 2) 2 ξ +
        c • Matrix.of fun a b : Fin (N + 2) ↦ corr a.1 b.1 + corr (N + 1 - a.1) (N + 1 - b.1)) *ᵥ
      quadBlochWave N θ) ⟨r, by omega⟩ =
      Real.cos (1 / 2 * θ) * quadCosSumPoly (quadRowEntry ξ c corr r) (Real.cos θ) := by
  have hcu : Real.cos θ = 2 * Real.cos (1 / 2 * θ) ^ 2 - 1 := by
    simpa [← mul_assoc] using Real.cos_two_mul (1 / 2 * θ)
  rw [Matrix.mulVec, dotProduct, sum_fin_window (s := 0) (w := 4) (by omega)]
  · simp only [Nat.zero_add, Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, bandedToeplitz_apply, quadBlochWave_apply,
      hz (N + 1 - r) _ (Or.inl (by omega)), add_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [show ((0 : ℝ) - 1 / 2) * θ = -(1 / 2 * θ) by ring, Real.cos_neg,
      show ((1 : ℝ) - 1 / 2) * θ = 1 / 2 * θ by ring,
      show ((2 : ℝ) - 1 / 2) * θ = ((3 : ℕ) : ℝ) * (1 / 2 * θ) by norm_num; ring,
      show ((3 : ℝ) - 1 / 2) * θ = ((5 : ℕ) : ℝ) * (1 / 2 * θ) by norm_num; ring,
      cos_nat_mul 3, cos_nat_mul 5]
    dsimp [quadCosSumPoly, quadRowEntry, cosCheb]; rw [hcu]; ring
  · intro k hk; have hlt : ¬ ((k.1 : ℤ) - (r : ℤ)).natAbs ≤ 2 := by omega
    simp [Matrix.add_apply, Matrix.of_apply, smul_eq_mul, bandedToeplitz_apply, hlt,
      hz r k.1 (Or.inr (by omega)), hz (N + 1 - r) _ (Or.inl (by omega))]
/-- First-row (`i = 0`) boundary dispersion relation for unpenalized $C^1$ quadratic Neumann
matrices with $3 \le N$, matching `quadBoundaryDispersionSecond` for all $\theta \in \mathbb{R}$. -/
theorem quadBoundaryDispersionSecond_row {N : ℕ} (hN : 3 ≤ N) (θ : ℝ) :
    (quadNeumannKFormula N *ᵥ quadBlochWave N θ) ⟨0, by omega⟩ =
      ((N : ℝ) ^ 2 * quadBoundaryDispersionSecond θ) *
        (quadNeumannMFormula N *ᵥ quadBlochWave N θ) ⟨0, by omega⟩ := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); rw [quadBoundaryDispersionSecond_def]
  refine eq_mul_add_div (by linarith [quadRow1Denom_ge θ]) ?_
  rw [quadNeumannKFormula_def, quadNeumannMFormula_def,
    quadBoundary_eval hN _ _ (fun _ _ ↦ quadCorrK_eq_zero) _ θ 0 (by omega),
    quadBoundary_eval hN _ _ (fun _ _ ↦ quadCorrM_eq_zero) _ θ 0 (by omega)]
  norm_num [quadCosSumPoly, quadRowEntry, quadLeftStiffnessCorr_eq, quadLeftMassCorr_eq]
  field_simp; ring
/-- Second-row (`i = 1`) boundary dispersion relation for unpenalized $C^1$ quadratic Neumann
matrices with $3 \le N$ whenever $15 + 24\cos\theta + \cos(2\theta) \ne 0$. -/
theorem quadBoundaryDispersionFirst_row {N : ℕ} (hN : 3 ≤ N) {θ : ℝ}
    (hden : 15 + 24 * Real.cos θ + Real.cos (2 * θ) ≠ 0) :
    (quadNeumannKFormula N *ᵥ quadBlochWave N θ) ⟨1, by omega⟩ =
      ((N : ℝ) ^ 2 * quadBoundaryDispersionFirst θ) *
        (quadNeumannMFormula N *ᵥ quadBlochWave N θ) ⟨1, by omega⟩ := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [quadBoundaryDispersionFirst_def, ← zero_add (_ / _)]; refine eq_mul_add_div hden ?_
  rw [quadNeumannKFormula_def, quadNeumannMFormula_def,
    quadBoundary_eval hN _ _ (fun _ _ ↦ quadCorrK_eq_zero) _ θ 1 (by omega),
    quadBoundary_eval hN _ _ (fun _ _ ↦ quadCorrM_eq_zero) _ θ 1 (by omega)]
  norm_num [quadCosSumPoly, quadRowEntry, quadLeftStiffnessCorr_eq, quadLeftMassCorr_eq]
  rw [hsin, Real.cos_two_mul]; field_simp; ring

private theorem formula_rev_apply {M m : ℕ} (ξ : ℕ → ℝ) (c : ℝ) (corr : ℕ → ℕ → ℝ)
    (a b : Fin (M + 1)) :
    (bandedToeplitz (M + 1) m ξ +
        c • Matrix.of fun i k : Fin (M + 1) ↦ corr i.1 k.1 + corr (M - i.1) (M - k.1))
      (Fin.rev a) (Fin.rev b) =
    (bandedToeplitz (M + 1) m ξ +
        c • Matrix.of fun i k : Fin (M + 1) ↦ corr i.1 k.1 + corr (M - i.1) (M - k.1)) a b := by
  have ha : (Fin.rev a).1 = M - a.1 := by simp [Fin.val_rev]
  have hb : (Fin.rev b).1 = M - b.1 := by simp [Fin.val_rev]
  have habs : (((Fin.rev b : Fin (M + 1)) : ℤ) - (Fin.rev a : Fin (M + 1))).natAbs =
      ((b : ℤ) - a).natAbs := by simp only [ha, hb]; omega
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [bandedToeplitz_apply, bandedToeplitz_apply, habs]
  simp only [ha, hb, show M - (M - a.1) = a.1 by omega, show M - (M - b.1) = b.1 by omega]; ring
private theorem mulVec_rev_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i k : Fin n, A (Fin.rev i) (Fin.rev k) = A i k) (v : Fin n → ℝ) (i : Fin n) :
    (A *ᵥ (v ∘ Fin.rev)) (Fin.rev i) = (A *ᵥ v) i := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    ← Equiv.sum_comp Fin.revPerm (fun k ↦ A (Fin.rev i) k * (v ∘ Fin.rev) k)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.revPerm_apply, Fin.rev_rev, hA]
/-- Centrosymmetry of `cubicDirichletKFormula` and `cubicDirichletMFormula` transfers row-wise
dispersion identities from row $i$ on $v$ to `Fin.rev i` on $v \circ \mathrm{Fin.rev}$. -/
theorem cubicDirichlet_right_row_dispersion {N : ℕ} {v : Fin (N + 1) → ℝ} {c : ℝ} {i : Fin (N + 1)}
    (h : (cubicDirichletKFormula N *ᵥ v) i = c * (cubicDirichletMFormula N *ᵥ v) i) :
    (cubicDirichletKFormula N *ᵥ (v ∘ Fin.rev)) (Fin.rev i) =
      c * (cubicDirichletMFormula N *ᵥ (v ∘ Fin.rev)) (Fin.rev i) := by
  rw [cubicDirichletKFormula_def, cubicDirichletMFormula_def] at h ⊢
  rw [mulVec_rev_eq (formula_rev_apply _ _ _), mulVec_rev_eq (formula_rev_apply _ _ _), h]
/-- Centrosymmetry of `quadNeumannKFormula` and `quadNeumannMFormula` transfers row-wise dispersion
identities from row $i$ on $v$ to `Fin.rev i` on $v \circ \mathrm{Fin.rev}$. -/
theorem quadNeumann_right_row_dispersion {N : ℕ} {v : Fin (N + 2) → ℝ} {c : ℝ} {i : Fin (N + 2)}
    (h : (quadNeumannKFormula N *ᵥ v) i = c * (quadNeumannMFormula N *ᵥ v) i) :
    (quadNeumannKFormula N *ᵥ (v ∘ Fin.rev)) (Fin.rev i) =
      c * (quadNeumannMFormula N *ᵥ (v ∘ Fin.rev)) (Fin.rev i) := by
  rw [quadNeumannKFormula_def, quadNeumannMFormula_def] at h ⊢
  rw [mulVec_rev_eq (formula_rev_apply (M := N + 1) _ _ _),
    mulVec_rev_eq (formula_rev_apply (M := N + 1) _ _ _), h]

/-! ### 3. Taylor Dispersion Error Asymptotics and Row-4 Discrepancy Refutation -/

private theorem abs_le_pow_succ_of_deriv (g g' : ℝ → ℝ) (k : ℕ) (hg0 : g 0 = 0)
    (hd : ∀ t : ℝ, HasDerivAt g (g' t) t) (hb : ∀ t : ℝ, 0 ≤ t → |g' t| ≤ t ^ k)
    {x : ℝ} (hx : 0 ≤ x) : |g x| ≤ x ^ (k + 1) := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc 0 x)
    (f := g) (f' := g') (C := x ^ k) (fun t _ ↦ (hd t).hasDerivWithinAt)
    (fun t ht ↦ by rw [Real.norm_eq_abs]; exact (hb t ht.1).trans (pow_le_pow_left₀ ht.1 ht.2 k))
    (convex_Icc 0 x) ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩
  rwa [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx,
    ← pow_succ] at hmv
private def evenPoly (a2 a4 a6 a8 x : ℝ) : ℝ :=
  1 + a2 * x ^ 2 + a4 * x ^ 4 + a6 * x ^ 6 + a8 * x ^ 8
private def oddPoly (b1 b3 b5 b7 x : ℝ) : ℝ :=
  b1 * x + b3 * x ^ 3 + b5 * x ^ 5 + b7 * x ^ 7
private noncomputable def cosTaylor8 (x : ℝ) : ℝ :=
  evenPoly (-1 / 2) (1 / 24) (-1 / 720) (1 / 40320) x
private theorem cos_evenPoly_step {a2 a4 a6 : ℝ} {k : ℕ}
    (hc : ∀ t, 0 ≤ t → |Real.cos t - evenPoly a2 a4 a6 0 t| ≤ t ^ k) {x : ℝ} (hx : 0 ≤ x) :
    |Real.cos x - evenPoly (-1 / 2) (-a2 / 12) (-a4 / 30) (-a6 / 56) x| ≤ x ^ (k + 2) := by
  have hdO (u : ℝ) : HasDerivAt (oddPoly 1 (a2 / 3) (a4 / 5) (a6 / 7))
      (evenPoly a2 a4 a6 0 u) u :=
    (((((hasDerivAt_id' u).const_mul 1).add ((hasDerivAt_pow 3 u).const_mul (a2 / 3))).add
      ((hasDerivAt_pow 5 u).const_mul (a4 / 5))).add
      ((hasDerivAt_pow 7 u).const_mul (a6 / 7))).congr_deriv (by unfold evenPoly; ring)
  have hdE (u : ℝ) : HasDerivAt (evenPoly (-1 / 2) (-a2 / 12) (-a4 / 30) (-a6 / 56))
      (-oddPoly 1 (a2 / 3) (a4 / 5) (a6 / 7) u) u :=
    (((((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).const_mul (-1 / 2))).add
      ((hasDerivAt_pow 4 u).const_mul (-a2 / 12))).add
      ((hasDerivAt_pow 6 u).const_mul (-a4 / 30))).add
      ((hasDerivAt_pow 8 u).const_mul (-a6 / 56))).congr_deriv (by unfold oddPoly; ring)
  have hs : ∀ t, 0 ≤ t → |Real.sin t - oddPoly 1 (a2 / 3) (a4 / 5) (a6 / 7) t| ≤ t ^ (k + 1) :=
    fun t ht ↦ abs_le_pow_succ_of_deriv _ _ k (by norm_num [oddPoly])
      (fun u ↦ (Real.hasDerivAt_sin u).sub (hdO u)) hc ht
  exact abs_le_pow_succ_of_deriv
    (fun u ↦ Real.cos u - evenPoly (-1 / 2) (-a2 / 12) (-a4 / 30) (-a6 / 56) u)
    (fun u ↦ -(Real.sin u - oddPoly 1 (a2 / 3) (a4 / 5) (a6 / 7) u)) (k + 1)
    (by norm_num [evenPoly]) (fun u ↦ ((Real.hasDerivAt_cos u).sub (hdE u)).congr_deriv (by ring))
    (fun u hu ↦ by rw [abs_neg]; exact hs u hu) hx
private theorem isBigO_cos_taylor8 {m : ℕ} (hm : m ≤ 10) (k : ℝ) :
    (fun θ : ℝ ↦ Real.cos (k * θ) - cosTaylor8 (k * θ)) =O[nhds 0] (fun θ ↦ θ ^ m) := by
  have hc0 : ∀ t, 0 ≤ t → |Real.cos t - evenPoly 0 0 0 0 t| ≤ t ^ 2 := fun t ht ↦ by
    simpa [evenPoly] using abs_le_pow_succ_of_deriv (fun u ↦ Real.cos u - 1) (fun u ↦ -Real.sin u)
      1 (by norm_num) (fun u ↦ (Real.hasDerivAt_cos u).sub_const 1) (fun u hu ↦ by
        rw [abs_neg, pow_one]; exact Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hu)) ht
  have hc2 : ∀ t, 0 ≤ t → |Real.cos t - evenPoly (-1 / 2) 0 0 0 t| ≤ t ^ 4 := fun t ht ↦ by
    convert cos_evenPoly_step hc0 ht using 2; unfold evenPoly; ring
  have hc4 : ∀ t, 0 ≤ t → |Real.cos t - evenPoly (-1 / 2) (1 / 24) 0 0 t| ≤ t ^ 6 := fun t ht ↦ by
    convert cos_evenPoly_step hc2 ht using 2; unfold evenPoly; ring
  have hc6 : ∀ t, 0 ≤ t → |Real.cos t - evenPoly (-1 / 2) (1 / 24) (-1 / 720) 0 t| ≤ t ^ 8 :=
    fun t ht ↦ by convert cos_evenPoly_step hc4 ht using 2; unfold evenPoly; ring
  have hc8 : ∀ t, 0 ≤ t → |Real.cos t - cosTaylor8 t| ≤ t ^ 10 := fun t ht ↦ by
    convert cos_evenPoly_step hc6 ht using 2; unfold cosTaylor8 evenPoly; ring
  have hev10 : Even 10 := by decide
  refine Asymptotics.isBigO_iff.mpr ⟨k ^ 10, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with θ hθ
  have h1 : |Real.cos (k * θ) - cosTaylor8 (k * θ)| ≤ (k * θ) ^ 10 := by
    rcases le_total 0 (k * θ) with hx | hx
    · exact hc8 (k * θ) hx
    · have hev : cosTaylor8 (-(k * θ)) = cosTaylor8 (k * θ) := by unfold cosTaylor8 evenPoly; ring
      have hneg := hc8 (-(k * θ)) (by linarith); rwa [Real.cos_neg, hev, hev10.neg_pow] at hneg
  have hlt1 : |θ| ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hθ)
  have hpow : |θ| ^ 10 ≤ |θ| ^ m := by
    rw [show 10 = m + (10 - m) by omega, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg θ) hlt1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  calc |Real.cos (k * θ) - cosTaylor8 (k * θ)|
      ≤ k ^ 10 * |θ| ^ 10 := by rwa [mul_pow, ← hev10.pow_abs θ] at h1
    _ ≤ k ^ 10 * |θ| ^ m := mul_le_mul_of_nonneg_left hpow (hev10.pow_nonneg k)

private noncomputable def cosLin6 (c0 c1 c2 c3 c4 c5 c6 θ : ℝ) : ℝ :=
  c0 + c1 * Real.cos θ + c2 * Real.cos (2 * θ) + c3 * Real.cos (3 * θ) +
    c4 * Real.cos (4 * θ) + c5 * Real.cos (5 * θ) + c6 * Real.cos (6 * θ)
private noncomputable def cosLin6T (c0 c1 c2 c3 c4 c5 c6 θ : ℝ) : ℝ :=
  c0 + c1 * cosTaylor8 θ + c2 * cosTaylor8 (2 * θ) + c3 * cosTaylor8 (3 * θ) +
    c4 * cosTaylor8 (4 * θ) + c5 * cosTaylor8 (5 * θ) + c6 * cosTaylor8 (6 * θ)
private theorem isBigO_rat_cos6 {f : ℝ → ℝ}
    (n0 n1 n2 n3 n4 n5 d0 d1 d2 d3 d4 d5 d6 A : ℝ) (P Q : ℝ → ℝ) (m : ℕ)
    (hm : m ≤ 10 := by omega) (hd : d0 + d1 + d2 + d3 + d4 + d5 + d6 ≠ 0 := by norm_num)
    (hP : Continuous P := by fun_prop) (hQ : Continuous Q := by fun_prop)
    (hid : ∀ θ, cosLin6T n0 n1 n2 n3 n4 n5 0 θ -
      (P θ - A) * cosLin6T d0 d1 d2 d3 d4 d5 d6 θ = Q θ * θ ^ m := by
      intro _; unfold cosLin6T cosTaylor8 evenPoly; ring)
    (hf : ∀ θ, f θ = A + cosLin6 n0 n1 n2 n3 n4 n5 0 θ / cosLin6 d0 d1 d2 d3 d4 d5 d6 θ := by
      intro _; simp only [cubicInternalDispersion_def, cubicBoundaryDispersionRow1_def,
        cubicBoundaryDispersionRow2_def, cubicBoundaryDispersionRow3_def,
        cubicBoundaryDispersionRow4_def, quadInternalDispersion_def,
        quadBoundaryDispersionSecond_def, cosLin6, one_mul, zero_mul, add_zero] <;> ring) :
    (fun θ ↦ f θ - P θ) =O[nhds 0] (fun θ ↦ θ ^ m) := by
  have mulC {g : ℝ → ℝ} (F : ℝ → ℝ) (hF : Continuous F) (hg : g =O[nhds 0] fun θ ↦ θ ^ m) :
      (fun θ ↦ F θ * g θ) =O[nhds 0] (fun θ ↦ θ ^ m) := by
    simpa [one_mul] using (hF.continuousAt.isBigO (F := ℝ)).mul hg
  have term (k nk dk : ℝ) : (fun θ ↦ (nk - (P θ - A) * dk) *
      (Real.cos (k * θ) - cosTaylor8 (k * θ))) =O[nhds 0] (fun θ ↦ θ ^ m) :=
    mulC _ (by fun_prop) (isBigO_cos_taylor8 hm k)
  have hD : ContinuousAt (cosLin6 d0 d1 d2 d3 d4 d5 d6) 0 := by unfold cosLin6; fun_prop
  have hD0 : cosLin6 d0 d1 d2 d3 d4 d5 d6 0 ≠ 0 := by simpa [cosLin6, add_assoc] using hd
  have hR : (fun θ ↦ cosLin6 n0 n1 n2 n3 n4 n5 0 θ -
      (P θ - A) * cosLin6 d0 d1 d2 d3 d4 d5 d6 θ) =O[nhds 0] (fun θ ↦ θ ^ m) :=
    (((((((term 1 n1 d1).add (term 2 n2 d2)).add (term 3 n3 d3)).add (term 4 n4 d4)).add
      (term 5 n5 d5)).add (term 6 0 d6)).add (mulC Q hQ (Asymptotics.isBigO_refl _ _))).congr'
      (Filter.Eventually.of_forall fun θ ↦ by simp only [cosLin6, cosLin6T, one_mul, ← hid θ]; ring)
      Filter.EventuallyEq.rfl
  have hprod : (fun θ ↦ (cosLin6 n0 n1 n2 n3 n4 n5 0 θ -
      (P θ - A) * cosLin6 d0 d1 d2 d3 d4 d5 d6 θ) *
      (cosLin6 d0 d1 d2 d3 d4 d5 d6 θ)⁻¹) =O[nhds 0] (fun θ ↦ θ ^ m) := by
    simpa [mul_one] using hR.mul ((hD.inv₀ hD0).isBigO (F := ℝ))
  refine hprod.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hD.eventually_ne hD0] with θ hne; rw [hf θ]; field_simp; ring
private theorem isBigO_lambda_of_theta {f P Q : ℝ → ℝ} {k : ℕ}
    (h : (fun θ ↦ f θ - Q θ) =O[nhds 0] (fun θ ↦ θ ^ (2 * k)))
    (hPQ : ∀ θ, P (θ ^ 2) = Q θ := by intro _; ring) :
    (fun Λ ↦ f (Real.sqrt Λ) - P Λ) =O[nhdsWithin 0 (Set.Ioi 0)] (fun Λ ↦ Λ ^ k) := by
  have htend : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds
  refine (h.comp_tendsto htend).congr' ?_ ?_ <;> filter_upwards [self_mem_nhdsWithin] with Λ hΛ
  · dsimp only [Function.comp_apply]; rw [← hPQ (Real.sqrt Λ), Real.sq_sqrt (le_of_lt hΛ)]
  · dsimp only [Function.comp_apply]; rw [pow_mul, Real.sq_sqrt (le_of_lt hΛ)]
private theorem isBigO_lambda_const {f : ℝ → ℝ} {c : ℝ}
    (h : (fun θ ↦ f θ - c) =O[nhds 0] (fun θ ↦ θ ^ 2)) :
    (fun Λ ↦ f (Real.sqrt Λ) - c) =O[nhdsWithin 0 (Set.Ioi 0)] (fun Λ ↦ Λ) :=
  (isBigO_lambda_of_theta (P := fun _ ↦ c) (k := 1) h).congr_right fun _ ↦ pow_one _

/-- Eighth-order interior $C^2$ cubic Dirichlet dispersion asymptotic
$\Lambda^h(\theta) = \theta^2 + \frac{1}{30240}\theta^8 + O(\theta^{10})$ as $\theta \to 0$. -/
theorem cubicInternalDispersion_isBigO :
    (fun θ ↦ cubicInternalDispersion θ - (θ ^ 2 + (1 / 30240) * θ ^ 8)) =O[nhds 0]
      (fun θ ↦ θ ^ 10) :=
  isBigO_rat_cos6 52416 49392 4032 0 0 0 1208 1191 120 1 0 0 0 (-42)
    (fun θ ↦ θ ^ 2 + (1 / 30240) * θ ^ 8)
    (fun θ ↦ -667 / 720 - 19 / 4320 * θ ^ 2 + 1 / 2268 * θ ^ 4 - 229 / 7257600 * θ ^ 6) 10
/-- Interior $C^2$ cubic Dirichlet dispersion asymptotic
$\Lambda^h(\sqrt{\Lambda}) = \Lambda + \frac{1}{30240}\Lambda^4 + O(\Lambda^5)$. -/
theorem cubicInternalDispersion_lambda_isBigO :
    (fun Λ ↦ cubicInternalDispersion (Real.sqrt Λ) - (Λ + (1 / 30240) * Λ ^ 4)) =O[
      nhdsWithin 0 (Set.Ioi 0)] (fun Λ ↦ Λ ^ 5) :=
  isBigO_lambda_of_theta cubicInternalDispersion_isBigO
/-- First-row $C^2$ cubic boundary dispersion asymptotic $1302 / 1073 + O(\theta^2)$. -/
theorem cubicBoundaryDispersionRow1_isBigO :
    (fun θ ↦ cubicBoundaryDispersionRow1 θ - 1302 / 1073) =O[nhds 0] (fun θ ↦ θ ^ 2) :=
  isBigO_rat_cos6 20160 22176 4032 0 0 0 430 526 116 1 0 0 0 (-42) (fun _ ↦ 1302 / 1073)
    (fun θ ↦ 70560 / 29 - 882840 / 1073 * θ ^ 2 + 141316 / 1073 * θ ^ 4 - 28483 / 2146 * θ ^ 6) 2
/-- Second-row $C^2$ cubic boundary dispersion asymptotic $518 / 1769 + O(\theta^2)$. -/
theorem cubicBoundaryDispersionRow2_isBigO :
    (fun θ ↦ cubicBoundaryDispersionRow2 θ - 518 / 1769) =O[nhds 0] (fun θ ↦ θ ^ 2) :=
  isBigO_rat_cos6 161280 306432 189504 16128 0 0 3841 7066 4532 478 4 0 0 (-42)
    (fun _ ↦ 518 / 1769) (fun θ ↦ 35889280 / 1769 - 88785088 / 5307 * θ ^ 2 +
      84119392 / 15921 * θ ^ 4 - 75923164 / 79605 * θ ^ 6) 2
/-- Third-row $C^2$ cubic boundary dispersion asymptotic $42 / 941 + O(\theta^2)$. -/
theorem cubicBoundaryDispersionRow3_isBigO :
    (fun θ ↦ cubicBoundaryDispersionRow3 θ - 42 / 941) =O[nhds 0] (fun θ ↦ θ ^ 2) :=
  isBigO_rat_cos6 57456 96768 108864 49392 4032 0 1355 2324 2536 1192 120 1 0 (-42)
    (fun _ ↦ 42 / 941) (fun θ ↦ 7424550 / 941 - 24274761 / 1882 * θ ^ 2 +
      27153007 / 3764 * θ ^ 4 - 324946901 / 150560 * θ ^ 6) 2
/-- Fourth-row $C^2$ cubic boundary dispersion asymptotic $42 / 40319 + O(\theta^2)$. -/
theorem cubicBoundaryDispersionRow4_isBigO :
    (fun θ ↦ cubicBoundaryDispersionRow4 θ - 42 / 40319) =O[nhds 0] (fun θ ↦ θ ^ 2) :=
  isBigO_rat_cos6 197568 451584 395136 435456 197568 16128 4769 10622 9532 10144 4768 480 4 (-42)
    (fun _ ↦ 42 / 40319) (fun θ ↦ 1628766720 / 40319 - 4610294976 / 40319 * θ ^ 2 +
      183466976 / 1753 * θ ^ 4 - 9867444556 / 201595 * θ ^ 6) 2
/-- Fourth-row $C^2$ cubic boundary dispersion asymptotic $42 / 40319 + O(\theta^2)$ on the
punctured neighborhood $\mathcal{N}(0) \setminus \{0\}$. -/
theorem cubicBoundaryDispersionRow4Sin_isBigO :
    (fun θ ↦ cubicBoundaryDispersionRow4Sin θ - 42 / 40319) =O[nhdsWithin 0 ({0}ᶜ)]
      (fun θ ↦ θ ^ 2) := by
  refine (cubicBoundaryDispersionRow4_isBigO.mono nhdsWithin_le_nhds).congr' ?_
    Filter.EventuallyEq.rfl
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) Real.pi_pos] with θ hθ hne
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hθ
  rw [cubicBoundaryDispersionRow4Sin_eq_row4
    ((Real.sin_eq_zero_iff_of_lt_of_lt hθ.1 hθ.2).not.mpr hne)]
/-- First-row $C^2$ cubic boundary dispersion asymptotic $1302 / 1073 + O(\Lambda)$. -/
theorem cubicBoundaryDispersionRow1_lambda_isBigO :
    (fun Λ ↦ cubicBoundaryDispersionRow1 (Real.sqrt Λ) - 1302 / 1073) =O[
      nhdsWithin 0 (Set.Ioi 0)] (fun Λ ↦ Λ) :=
  isBigO_lambda_const cubicBoundaryDispersionRow1_isBigO
/-- Second-row $C^2$ cubic boundary dispersion asymptotic $518 / 1769 + O(\Lambda)$. -/
theorem cubicBoundaryDispersionRow2_lambda_isBigO :
    (fun Λ ↦ cubicBoundaryDispersionRow2 (Real.sqrt Λ) - 518 / 1769) =O[
      nhdsWithin 0 (Set.Ioi 0)] (fun Λ ↦ Λ) :=
  isBigO_lambda_const cubicBoundaryDispersionRow2_isBigO
/-- Third-row $C^2$ cubic boundary dispersion asymptotic $42 / 941 + O(\Lambda)$. -/
theorem cubicBoundaryDispersionRow3_lambda_isBigO :
    (fun Λ ↦ cubicBoundaryDispersionRow3 (Real.sqrt Λ) - 42 / 941) =O[
      nhdsWithin 0 (Set.Ioi 0)] (fun Λ ↦ Λ) :=
  isBigO_lambda_const cubicBoundaryDispersionRow3_isBigO
/-- Fourth-row $C^2$ cubic boundary dispersion asymptotic $42 / 40319 + O(\Lambda)$. -/
theorem cubicBoundaryDispersionRow4_lambda_isBigO :
    (fun Λ ↦ cubicBoundaryDispersionRow4 (Real.sqrt Λ) - 42 / 40319) =O[
      nhdsWithin 0 (Set.Ioi 0)] (fun Λ ↦ Λ) :=
  isBigO_lambda_const cubicBoundaryDispersionRow4_isBigO

/-- Arithmetic discrepancy between the exact fourth-row constant $42 / 40319$ and the printed
fraction $14 / 13439$ ($3 \times 13439 = 40317 \ne 40319$). -/
theorem cubicBoundaryRow4_const_ne_printed : (42 / 40319 : ℝ) ≠ 14 / 13439 := by norm_num
private theorem not_isBigO_of_tendsto_zero {f g : ℝ → ℝ} {l : Filter ℝ}
    (hl : nhdsWithin 0 (Set.Ioi 0) ≤ l)
    (hg : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) {a b : ℝ} (hab : a ≠ b)
    (ha : (fun x ↦ f x - a) =O[l] g) : ¬ ((fun x ↦ f x - b) =O[l] g) := fun hb ↦ by
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have hc : (fun _ : ℝ ↦ b - a) =O[nhdsWithin 0 (Set.Ioi 0)] g :=
    ((ha.sub hb).mono hl).congr' (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
      Filter.EventuallyEq.rfl
  exact sub_ne_zero.mpr hab.symm (tendsto_nhds_unique tendsto_const_nhds (hc.trans_tendsto hg))
/-- Refutation of the printed fourth-row constant $14 / 13439$ for `cubicBoundaryDispersionRow4`. -/
theorem not_cubicBoundaryDispersionRow4_printed_isBigO :
    ¬ ((fun θ ↦ cubicBoundaryDispersionRow4 θ - 14 / 13439) =O[nhds 0] (fun θ ↦ θ ^ 2)) :=
  not_isBigO_of_tendsto_zero nhdsWithin_le_nhds
    (((continuous_pow 2).tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds)
    cubicBoundaryRow4_const_ne_printed cubicBoundaryDispersionRow4_isBigO
/-- Refutation of the printed fourth-row constant $14 / 13439$ for `cubicBoundaryDispersionRow4Sin`
on $\mathcal{N}(0) \setminus \{0\}$. -/
theorem not_cubicBoundaryDispersionRow4Sin_printed_isBigO :
    ¬ ((fun θ ↦ cubicBoundaryDispersionRow4Sin θ - 14 / 13439) =O[nhdsWithin 0 ({0}ᶜ)]
      (fun θ ↦ θ ^ 2)) :=
  not_isBigO_of_tendsto_zero
    (nhdsWithin_mono 0 (by intro x (hx : 0 < x) (h0 : x = 0); linarith : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ))
    (((continuous_pow 2).tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds)
    cubicBoundaryRow4_const_ne_printed cubicBoundaryDispersionRow4Sin_isBigO
/-- Refutation of the printed fourth-row constant $14 / 13439$ as $\Lambda \to 0^+$. -/
theorem not_cubicBoundaryDispersionRow4_printed_lambda_isBigO :
    ¬ ((fun Λ ↦ cubicBoundaryDispersionRow4 (Real.sqrt Λ) - 14 / 13439) =O[
      nhdsWithin 0 (Set.Ioi 0)] (fun Λ ↦ Λ)) :=
  not_isBigO_of_tendsto_zero le_rfl (continuous_id.continuousAt.mono_left nhdsWithin_le_nhds)
    cubicBoundaryRow4_const_ne_printed cubicBoundaryDispersionRow4_lambda_isBigO

/-- Sixth-order interior $C^1$ quadratic Neumann dispersion asymptotic
$\Lambda^h(\theta) = \theta^2 + \frac{1}{720}\theta^6 + O(\theta^8)$ as $\theta \to 0$. -/
theorem quadInternalDispersion_isBigO :
    (fun θ ↦ quadInternalDispersion θ - (θ ^ 2 + (1 / 720) * θ ^ 6)) =O[nhds 0]
      (fun θ ↦ θ ^ 8) :=
  isBigO_rat_cos6 720 480 0 0 0 0 33 26 1 0 0 0 0 (-20) (fun θ ↦ θ ^ 2 + (1 / 720) * θ ^ 6)
    (fun θ ↦ 1 / 56 - 19 / 2016 * θ ^ 2 + 1 / 5760 * θ ^ 4 - 47 / 4838400 * θ ^ 6) 8
/-- Interior $C^1$ quadratic Neumann dispersion asymptotic
$\Lambda^h(\sqrt{\Lambda}) = \Lambda + \frac{1}{720}\Lambda^3 + O(\Lambda^4)$. -/
theorem quadInternalDispersion_lambda_isBigO :
    (fun Λ ↦ quadInternalDispersion (Real.sqrt Λ) - (Λ + (1 / 720) * Λ ^ 3)) =O[
      nhdsWithin 0 (Set.Ioi 0)] (fun Λ ↦ Λ ^ 4) :=
  isBigO_lambda_of_theta quadInternalDispersion_isBigO
/-- Second-row $C^1$ quadratic Neumann boundary dispersion asymptotic
$\theta^2 + \frac{1}{60}\theta^4 + O(\theta^6)$. -/
theorem quadBoundaryDispersionFirst_isBigO :
    (fun θ ↦ quadBoundaryDispersionFirst θ - (θ ^ 2 + (1 / 60) * θ ^ 4)) =O[nhds 0]
      (fun θ ↦ θ ^ 6) :=
  isBigO_rat_cos6 20 0 (-20) 0 0 0 15 24 1 0 0 0 0 0 (fun θ ↦ θ ^ 2 + (1 / 60) * θ ^ 4)
    (fun θ ↦ 31 / 90 - 41 / 1260 * θ ^ 2 - 53 / 10800 * θ ^ 4 - 1 / 8640 * θ ^ 6) 6
    (hf := fun θ ↦ by
      simp only [quadBoundaryDispersionFirst_def, cosLin6, zero_add, zero_mul, one_mul, add_zero]
      congr 1; rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq θ])
/-- First-row $C^1$ quadratic Neumann boundary dispersion asymptotic
$\theta^2 - \frac{1}{30}\theta^4 + O(\theta^6)$. -/
theorem quadBoundaryDispersionSecond_isBigO :
    (fun θ ↦ quadBoundaryDispersionSecond θ - (θ ^ 2 - (1 / 30) * θ ^ 4)) =O[nhds 0]
      (fun θ ↦ θ ^ 6) :=
  isBigO_rat_cos6 200 0 0 0 0 0 9 1 0 0 0 0 0 (-20) (fun θ ↦ θ ^ 2 - (1 / 30) * θ ^ 4)
    (fun θ ↦ -11 / 360 + 23 / 10080 * θ ^ 2 - 43 / 604800 * θ ^ 4 + 1 / 1209600 * θ ^ 6) 6
/-- Second-row $C^1$ quadratic Neumann boundary dispersion asymptotic in $\Lambda = \theta^2$. -/
theorem quadBoundaryDispersionFirst_lambda_isBigO :
    (fun Λ ↦ quadBoundaryDispersionFirst (Real.sqrt Λ) - (Λ + (1 / 60) * Λ ^ 2)) =O[
      nhdsWithin 0 (Set.Ioi 0)] (fun Λ ↦ Λ ^ 3) :=
  isBigO_lambda_of_theta quadBoundaryDispersionFirst_isBigO
/-- First-row $C^1$ quadratic Neumann boundary dispersion asymptotic in $\Lambda = \theta^2$. -/
theorem quadBoundaryDispersionSecond_lambda_isBigO :
    (fun Λ ↦ quadBoundaryDispersionSecond (Real.sqrt Λ) - (Λ - (1 / 30) * Λ ^ 2)) =O[
      nhdsWithin 0 (Set.Ioi 0)] (fun Λ ↦ Λ ^ 3) :=
  isBigO_lambda_of_theta quadBoundaryDispersionSecond_isBigO

end Papers.arxiv_2010_08159
