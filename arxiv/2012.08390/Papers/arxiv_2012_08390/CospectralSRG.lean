module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Ihringer, "Switching for Small
   Strongly Regular Graphs", arXiv:2012.08390 (source file paper_all_srgs_v16.tex, 2022 revision),
   https://arxiv.org/abs/2012.08390. Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular

/-!
# Cospectral Strongly Regular Graphs and Iterative Switching Closure

This module formalizes the foundational spectral invariance and iterative switching closure
results from Sections 1 and 2 of Ferdinand Ihringer, *Switching for Small Strongly Regular Graphs*
(`arXiv:2012.08390`), proved under standard Lean axioms on top of
`PaperLib.Combinatorics.SpectralGraph.StronglyRegular` and
`PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral`:

1. **Parameter equality for cospectral strongly regular graphs**:
   - `Papers.«arxiv-2012.08390».isSRGWith_param_eq_of_areCospectral`: if `G.IsSRGWith n₁ k₁ ℓ₁ μ₁`,
     `H.IsSRGWith n₂ k₂ ℓ₂ μ₂`, and `G.AreCospectral H`, then `n₁ = n₂`, `0 < n₁ → k₁ = k₂`,
     `0 < n₁ → 0 < k₁ → ℓ₁ = ℓ₂`, and `0 < k₁ → k₁ + 1 < n₁ → μ₁ = μ₂` (via vertex counts,
     traces of `A ^ 2` and `A ^ 3`, and the SRG parameter relation).
   - `Papers.«arxiv-2012.08390».isSRGWith_params_eq_of_areCospectral`: bundled parameter equality
     when `0 < k₁` and `k₁ + 1 < n₁`.
2. **Cospectrality preserves strong regularity**:
   - `Papers.«arxiv-2012.08390».isSRGWith_of_areCospectral`: any finite simple graph `H`
     cospectral with a primitive strongly regular graph `G` (`0 < μ` and `k + 1 < n`) is itself
     strongly regular with the same parameters `(n, k, ℓ, μ)`.
3. **Iterative switching closure (Algorithm 1, Section 2)**:
   - `Papers.«arxiv-2012.08390».iterSwitchState`, `Papers.«arxiv-2012.08390».iterSwitchClosure`,
     and `Papers.«arxiv-2012.08390».iterSwitchFrontier` model the `(T, C)` state machine of
     Algorithm 1.
   - `Papers.«arxiv-2012.08390».mem_iterSwitchClosure_iff_reachable`: exact equivalence between
     membership in `iterSwitchClosure step G₀ m` and reachability from `G₀` in at most `m` steps.
   - `Papers.«arxiv-2012.08390».isSRGWith_of_mem_iterSwitchClosure`: every graph produced by
     Algorithm 1 from a primitive strongly regular seed graph under a cospectrality-preserving
     switching step is strongly regular with the same parameters.
-/

@[expose] public section

namespace Papers.arxiv_2012_08390

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Trace Identities and Parameter Invariance of Cospectral SRGs -/

section ParameterEquality

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private lemma trace_adjMatrix_sq_of_isSRGWith {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) :
    ((G.adjMatrix ℕ) ^ 2).trace = n * k := by
  rw [trace_adjMatrix_sq_nat, ← G.sum_degrees_eq_twice_card_edges]
  simp only [hG.regular.degree_eq, sum_const, card_univ, hG.card, smul_eq_mul]

private lemma trace_adjMatrix_cube_of_isSRGWith {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) :
    ((G.adjMatrix ℕ) ^ 3).trace = n * k * ℓ := by
  rw [Matrix.trace]
  have hdiag : ∀ u : V, ((G.adjMatrix ℕ) ^ 3) u u = k * ℓ := fun u ↦ by
    rw [pow_succ, Matrix.mul_apply]
    have hterm : ∀ v : V, ((G.adjMatrix ℕ) ^ 2) u v * G.adjMatrix ℕ v u =
        if G.Adj u v then ℓ else 0 := fun v ↦ by
      by_cases huv : G.Adj u v
      · have hsq : ((G.adjMatrix ℕ) ^ 2) u v = ℓ := by
          rw [adjMatrix_pow_apply_eq_card_walk]
          exact_mod_cast
            (Fintype.card_congr (G.walkLengthTwoEquivCommonNeighbors u v)).trans
              (hG.of_adj u v huv)
        simp [adjMatrix_apply, huv, huv.symm, hsq]
      · simp [adjMatrix_apply, huv, show ¬ G.Adj v u from fun h ↦ huv h.symm]
    simp only [hterm, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
    have hcard : (univ.filter fun v ↦ G.Adj u v).card = k := by
      simpa [← G.card_neighborFinset_eq_degree, neighborFinset_def] using hG.regular u
    rw [hcard]
  simp_rw [Matrix.diag_apply, hdiag, sum_const, card_univ, hG.card, smul_eq_mul, mul_assoc]

/-- If `G` and `H` are cospectral strongly regular graphs with parameters `(n₁, k₁, ℓ₁, μ₁)` and
`(n₂, k₂, ℓ₂, μ₂)` respectively, then `n₁ = n₂`, `k₁ = k₂` (when `0 < n₁`), `ℓ₁ = ℓ₂` (when
`0 < n₁` and `0 < k₁`), and `μ₁ = μ₂` (when `0 < k₁` and `k₁ + 1 < n₁`). -/
theorem isSRGWith_param_eq_of_areCospectral {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {n₁ k₁ ℓ₁ μ₁ n₂ k₂ ℓ₂ μ₂ : ℕ}
    (hG : G.IsSRGWith n₁ k₁ ℓ₁ μ₁) (hH : H.IsSRGWith n₂ k₂ ℓ₂ μ₂) (hGH : G.AreCospectral H) :
    n₁ = n₂ ∧
      (0 < n₁ → k₁ = k₂) ∧
      (0 < n₁ → 0 < k₁ → ℓ₁ = ℓ₂) ∧
      (0 < k₁ → k₁ + 1 < n₁ → μ₁ = μ₂) := by
  have hn : n₁ = n₂ := by
    rw [← hG.card, ← hH.card]
    exact hGH.card_eq
  have hk : 0 < n₁ → k₁ = k₂ := fun hn₁ ↦ by
    have htr2 := hGH.trace_adjMatrix_pow_nat_eq 2
    rw [trace_adjMatrix_sq_of_isSRGWith hG, trace_adjMatrix_sq_of_isSRGWith hH, ← hn] at htr2
    exact Nat.eq_of_mul_eq_mul_left hn₁ htr2
  have hℓ : 0 < n₁ → 0 < k₁ → ℓ₁ = ℓ₂ := fun hn₁ hk₁ ↦ by
    have hk_eq := hk hn₁
    have htr3 := hGH.trace_adjMatrix_pow_nat_eq 3
    rw [trace_adjMatrix_cube_of_isSRGWith hG, trace_adjMatrix_cube_of_isSRGWith hH,
      ← hn, ← hk_eq] at htr3
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hn₁ hk₁) htr3
  have hμ : 0 < k₁ → k₁ + 1 < n₁ → μ₁ = μ₂ := fun hk₁ hkn ↦ by
    have hn₁ : 0 < n₁ := by omega
    have hk_eq := hk hn₁
    have hℓ_eq := hℓ hn₁ hk₁
    have hpG := IsSRGWith.param_eq G hG hn₁
    have hpH := IsSRGWith.param_eq H hH (hn ▸ hn₁)
    rw [← hn, ← hk_eq, ← hℓ_eq] at hpH
    have hmul : (n₁ - k₁ - 1) * μ₁ = (n₁ - k₁ - 1) * μ₂ := hpG.symm.trans hpH
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  exact ⟨hn, hk, hℓ, hμ⟩

/-- Bundled parameter equality for cospectral non-trivial strongly regular graphs: when `0 < k₁`
and `k₁ + 1 < n₁`, any cospectral strongly regular graph `H` has the exact same parameter tuple
`(n₁, k₁, ℓ₁, μ₁)`. -/
theorem isSRGWith_params_eq_of_areCospectral {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {n₁ k₁ ℓ₁ μ₁ n₂ k₂ ℓ₂ μ₂ : ℕ}
    (hG : G.IsSRGWith n₁ k₁ ℓ₁ μ₁) (hH : H.IsSRGWith n₂ k₂ ℓ₂ μ₂) (hGH : G.AreCospectral H)
    (hk : 0 < k₁) (hkn : k₁ + 1 < n₁) :
    n₁ = n₂ ∧ k₁ = k₂ ∧ ℓ₁ = ℓ₂ ∧ μ₁ = μ₂ := by
  obtain ⟨hn, hk', hℓ', hμ'⟩ := isSRGWith_param_eq_of_areCospectral hG hH hGH
  have hn₁ : 0 < n₁ := by omega
  exact ⟨hn, hk' hn₁, hℓ' hn₁ hk, hμ' hk hkn⟩

end ParameterEquality

/-! ### 2. Cospectrality Preserves Strong Regularity -/

section CospectralSRG

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private lemma abs_le_k_of_mem_spectrumMultiset_srg {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) {θ : ℝ}
    (hθ : θ ∈ G.spectrumMultiset) :
    |θ| ≤ (k : ℝ) := by
  obtain ⟨v, hv_ne, hv_mem⟩ := (G.mem_spectrumMultiset_iff_exists_eigenvector θ).mp hθ
  have hv_eig : G.adjMatrix ℝ *ᵥ v = θ • v := (G.mem_eigenspace_iff θ v).mp hv_mem
  have hle : |θ| ≤ G.adjSpectralRadius := by
    simpa [adjSpectralRadius_def] using
      Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hv_ne hv_eig
  rwa [(hG.hasThreeEigenvalues hμ hkn).adjSpectralRadius_eq] at hle

private lemma sum_degree_real_eq_of_areCospectral {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ)
    (hGH : G.AreCospectral H) :
    ∑ x : W, (H.degree x : ℝ) = (n : ℝ) * (k : ℝ) := by
  have hnat : ∑ x : W, H.degree x = n * k := by
    rw [H.sum_degrees_eq_twice_card_edges, ← trace_adjMatrix_sq_nat,
      ← hGH.trace_adjMatrix_pow_nat_eq 2, trace_adjMatrix_sq_of_isSRGWith hG]
  exact_mod_cast hnat

private lemma sum_degree_sq_real_le_of_areCospectral {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) (hGH : G.AreCospectral H) :
    ∑ x : W, (H.degree x : ℝ) ^ 2 ≤ (n : ℝ) * (k : ℝ) ^ 2 := by
  have hspec : H.spectrumMultiset = G.spectrumMultiset :=
    ((areCospectral_iff_spectrumMultiset_eq G H).mp hGH).symm
  have hcardW : (Fintype.card W : ℝ) = (n : ℝ) := by
    exact_mod_cast hGH.card_eq.symm.trans hG.card
  have hwalk2 : ∑ x : W, (H.degree x : ℝ) ^ 2 = (H.adjWalkCount 2 : ℝ) := by
    rw [H.adjWalkCount_two, Nat.cast_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    simp
  rw [hwalk2, H.adjWalkCount_cast_eq_sum_mainAngleWeight 2]
  calc ∑ θ ∈ H.spectrumMultiset.toFinset, H.mainAngleWeight θ * θ ^ 2
      ≤ ∑ θ ∈ H.spectrumMultiset.toFinset, H.mainAngleWeight θ * (k : ℝ) ^ 2 := by
        refine sum_le_sum fun θ hθ ↦ ?_
        have hθG : θ ∈ G.spectrumMultiset := hspec ▸ Multiset.mem_toFinset.mp hθ
        have habs : |θ| ≤ |(k : ℝ)| := by
          rw [abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
          exact abs_le_k_of_mem_spectrumMultiset_srg hG hμ hkn hθG
        exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr habs) (H.mainAngleWeight_nonneg θ)
    _ = (∑ θ ∈ H.spectrumMultiset.toFinset, H.mainAngleWeight θ) * (k : ℝ) ^ 2 := by
        rw [sum_mul]
    _ = (n : ℝ) * (k : ℝ) ^ 2 := by
        rw [H.sum_mainAngleWeight_eq_card, hcardW]

private lemma isRegularOfDegree_of_areCospectral_srg {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) (hGH : G.AreCospectral H) :
    H.IsRegularOfDegree k := by
  have hcardW : (Fintype.card W : ℝ) = (n : ℝ) := by
    exact_mod_cast hGH.card_eq.symm.trans hG.card
  have hsum1 := sum_degree_real_eq_of_areCospectral hG hGH
  have hsum2 := sum_degree_sq_real_le_of_areCospectral hG hμ hkn hGH
  have hvar : ∑ x : W, ((H.degree x : ℝ) - (k : ℝ)) ^ 2 = 0 := by
    have hexp : ∑ x : W, ((H.degree x : ℝ) - (k : ℝ)) ^ 2 =
        (∑ x : W, (H.degree x : ℝ) ^ 2) - 2 * (k : ℝ) * (∑ x : W, (H.degree x : ℝ)) +
          (Fintype.card W : ℝ) * (k : ℝ) ^ 2 := by
      have hterm : ∀ x : W, ((H.degree x : ℝ) - (k : ℝ)) ^ 2 =
          (H.degree x : ℝ) ^ 2 - 2 * (k : ℝ) * (H.degree x : ℝ) + (k : ℝ) ^ 2 := fun x ↦ by ring
      simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul]
    have hle : ∑ x : W, ((H.degree x : ℝ) - (k : ℝ)) ^ 2 ≤ 0 := by
      rw [hexp, hsum1, hcardW]
      linarith
    exact le_antisymm hle (sum_nonneg fun _ _ ↦ sq_nonneg _)
  intro x
  have hx0 : ((H.degree x : ℝ) - (k : ℝ)) ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hvar x (mem_univ x)
  exact Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hx0))

private lemma spectralProj_k_of_areCospectral_srg {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) (hGH : G.AreCospectral H) :
    H.spectralProj (k : ℝ) = (1 / (n : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  have hreg := isRegularOfDegree_of_areCospectral_srg hG hμ hkn hGH
  have hcardW : Fintype.card W = n := hGH.card_eq.symm.trans hG.card
  have hcnt : ((H.adjMatrix ℝ).charpoly).roots.count (k : ℝ) = 1 := by
    simpa [eigenvalueMultiplicity_def, spectrumMultiset_def] using
      (hGH.eigenvalueMultiplicity_eq (k : ℝ)).symm.trans (hG.eigenvalueMultiplicity_k hμ hkn)
  let ones : W → ℝ := Function.const W 1
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card W by omega)
  have hones_ne : ones ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 x₀)
  have hones_eig : H.adjMatrix ℝ *ᵥ ones = (k : ℝ) • ones := by
    ext x
    simp [ones, hreg x]
  have hdot : ones ⬝ᵥ ones = (n : ℝ) := by
    simp [ones, dotProduct, hcardW]
  ext u v
  rw [H.spectralProj_apply_of_count_roots_eq_one hcnt hones_ne hones_eig u v, hdot]
  simp [ones]

private lemma adjMatrix_quad_of_areCospectral_srg {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) (hGH : G.AreCospectral H) :
    (H.adjMatrix ℝ) ^ 2 + ((μ : ℝ) - (ℓ : ℝ)) • H.adjMatrix ℝ + ((μ : ℝ) - (k : ℝ)) • 1 =
      (μ : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  open scoped Polynomial in
  let r : ℝ := srgEigPos k ℓ μ
  let s : ℝ := srgEigNeg k ℓ μ
  have hthree := hG.hasThreeEigenvalues hμ hkn
  have hkr : (k : ℝ) ≠ r := hthree.lt_right.ne'
  have hks : (k : ℝ) ≠ s := (hthree.lt_left.trans hthree.lt_right).ne'
  have hrs : r ≠ s := hthree.lt_left.ne'
  have hroots : ((H.adjMatrix ℝ).charpoly).roots.toFinset = {(k : ℝ), r, s} := by
    rw [← (areCospectral_def G H).mp hGH, ← G.spectrumMultiset_def]
    ext θ
    simp only [Multiset.mem_toFinset, mem_insert, mem_singleton]
    exact ⟨hthree.mem_spectrum_imp θ, fun hθ ↦ by
      rcases hθ with rfl | rfl | rfl <;> [exact hthree.mem_θ₀; exact hthree.mem_θ₁;
        exact hthree.mem_θ₂]⟩
  let P : ℝ[X] := (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C s)
  have haev := H.aeval_eq_sum_eval_smul_spectralProj P
  rw [hroots, sum_insert (by simp [hkr, hks]), sum_insert (by simp [hrs]), sum_singleton] at haev
  have hPr : P.eval r = 0 := by simp [P]
  have hPs : P.eval s = 0 := by simp [P]
  have hPk : P.eval (k : ℝ) = (n : ℝ) * (μ : ℝ) := by
    have hsum : r + s = (ℓ : ℝ) - (μ : ℝ) := srgEigPos_add_srgEigNeg k ℓ μ
    have hmul : r * s = (μ : ℝ) - (k : ℝ) :=
      srgEigPos_mul_srgEigNeg (hG.srgDiscriminant_pos hμ hkn).le
    have hpar := hG.param_eq_real hμ hkn
    have hev : P.eval (k : ℝ) = ((k : ℝ) - r) * ((k : ℝ) - s) := by simp [P]
    rw [hev]
    linear_combination -((k : ℝ) * hsum) + hmul + hpar
  have hEk := spectralProj_k_of_areCospectral_srg hG hμ hkn hGH
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hLHS : Polynomial.aeval (H.adjMatrix ℝ) P =
      (H.adjMatrix ℝ) ^ 2 + ((μ : ℝ) - (ℓ : ℝ)) • H.adjMatrix ℝ + ((μ : ℝ) - (k : ℝ)) • 1 := by
    have hsum : r + s = (ℓ : ℝ) - (μ : ℝ) := srgEigPos_add_srgEigNeg k ℓ μ
    have hmul : r * s = (μ : ℝ) - (k : ℝ) :=
      srgEigPos_mul_srgEigNeg (hG.srgDiscriminant_pos hμ hkn).le
    simp only [P, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul, ← sq, Polynomial.aeval_X_pow]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -((H.adjMatrix ℝ u v) * hsum) + ((1 : Matrix W W ℝ) u v) * hmul
  simp only [hLHS, hPr, hPs, zero_smul, add_zero, hPk, hEk, smul_smul] at haev
  rwa [show (n : ℝ) * (μ : ℝ) * (1 / (n : ℝ)) = (μ : ℝ) by field_simp [hn_ne]] at haev

/-- Any finite simple graph `H` cospectral with a primitive strongly regular graph `G` (`0 < μ`
and `k + 1 < n`) is itself strongly regular with the exact same parameters `(n, k, ℓ, μ)`. -/
theorem isSRGWith_of_areCospectral {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    (hGH : G.AreCospectral H) :
    H.IsSRGWith n k ℓ μ := by
  have hquad := adjMatrix_quad_of_areCospectral_srg hG hμ hkn hGH
  have hwalks : ∀ v w : W, ((H.adjMatrix ℝ) ^ 2) v w = (Fintype.card (H.commonNeighbors v w) : ℝ) :=
    fun v w ↦ by
      rw [adjMatrix_pow_apply_eq_card_walk]
      exact_mod_cast Fintype.card_congr (H.walkLengthTwoEquivCommonNeighbors v w)
  refine
    { card := hGH.card_eq.symm.trans hG.card
      regular := isRegularOfDegree_of_areCospectral_srg hG hμ hkn hGH
      of_adj := fun v w hadj ↦ ?_
      of_not_adj := fun v w hne hnadj ↦ ?_ }
  · have hent := congrArg (fun M : Matrix W W ℝ ↦ M v w) hquad
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
      hwalks v w, Matrix.one_apply_ne hadj.ne, adjMatrix_apply, hadj, ↓reduceIte,
      mul_zero, add_zero] at hent
    exact Nat.cast_injective (by linarith : (Fintype.card (H.commonNeighbors v w) : ℝ) = (ℓ : ℝ))
  · have hent := congrArg (fun M : Matrix W W ℝ ↦ M v w) hquad
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
      hwalks v w, Matrix.one_apply_ne hne, adjMatrix_apply, hnadj, ↓reduceIte,
      mul_zero, add_zero] at hent
    exact Nat.cast_injective (by linarith : (Fintype.card (H.commonNeighbors v w) : ℝ) = (μ : ℝ))

end CospectralSRG

/-! ### 3. Iterative Switching Closure (Section 2, Algorithm 1) -/

section IterativeSwitching

/-- One outer-loop iteration `(T, C) ↦ (T ∪ (N \ T), N \ T)` of Algorithm 1, where
`N = C.biUnion step` collects the graphs generated from the current frontier `C`. -/
noncomputable def iterSwitchStep {V : Type*} (step : SimpleGraph V → Finset (SimpleGraph V))
    (st : Finset (SimpleGraph V) × Finset (SimpleGraph V)) :
    Finset (SimpleGraph V) × Finset (SimpleGraph V) := by
  classical
  let next := st.2.biUnion step
  let frontier := next \ st.1
  exact (st.1 ∪ frontier, frontier)

/-- Definitional expansion of `iterSwitchStep`. -/
theorem iterSwitchStep_def {V : Type*} (step : SimpleGraph V → Finset (SimpleGraph V))
    (st : Finset (SimpleGraph V) × Finset (SimpleGraph V)) :
    iterSwitchStep step st = by
      classical
      exact (st.1 ∪ (st.2.biUnion step \ st.1), st.2.biUnion step \ st.1) := by
  rfl

/-- The `(T_j, C_j)` state of Algorithm 1 after `j` outer-loop iterations starting from `G₀`,
tracking the total set `T_j` of discovered graphs and the frontier `C_j` of newly discovered
graphs. -/
noncomputable def iterSwitchState {V : Type*} (step : SimpleGraph V → Finset (SimpleGraph V))
    (G₀ : SimpleGraph V) : ℕ → Finset (SimpleGraph V) × Finset (SimpleGraph V)
  | 0 => ({G₀}, {G₀})
  | m + 1 => iterSwitchStep step (iterSwitchState step G₀ m)

/-- Base case `j = 0` of `iterSwitchState`. -/
@[simp]
theorem iterSwitchState_zero {V : Type*} (step : SimpleGraph V → Finset (SimpleGraph V))
    (G₀ : SimpleGraph V) :
    iterSwitchState step G₀ 0 = ({G₀}, {G₀}) := rfl

/-- Recursive step `j + 1` of `iterSwitchState`. -/
@[simp]
theorem iterSwitchState_succ {V : Type*} (step : SimpleGraph V → Finset (SimpleGraph V))
    (G₀ : SimpleGraph V) (m : ℕ) :
    iterSwitchState step G₀ (m + 1) = iterSwitchStep step (iterSwitchState step G₀ m) := rfl

/-- The total set `T_m` of graphs obtained from `G₀` by applying `step` up to `m` times via
Algorithm 1. -/
noncomputable def iterSwitchClosure {V : Type*} (step : SimpleGraph V → Finset (SimpleGraph V))
    (G₀ : SimpleGraph V) (m : ℕ) : Finset (SimpleGraph V) :=
  (iterSwitchState step G₀ m).1

/-- The frontier `C_m` of newly discovered graphs at iteration `m` of Algorithm 1. -/
noncomputable def iterSwitchFrontier {V : Type*} (step : SimpleGraph V → Finset (SimpleGraph V))
    (G₀ : SimpleGraph V) (m : ℕ) : Finset (SimpleGraph V) :=
  (iterSwitchState step G₀ m).2

/-- Definitional expansion of `iterSwitchClosure`. -/
theorem iterSwitchClosure_def {V : Type*} (step : SimpleGraph V → Finset (SimpleGraph V))
    (G₀ : SimpleGraph V) (m : ℕ) :
    iterSwitchClosure step G₀ m = (iterSwitchState step G₀ m).1 := rfl

/-- Definitional expansion of `iterSwitchFrontier`. -/
theorem iterSwitchFrontier_def {V : Type*} (step : SimpleGraph V → Finset (SimpleGraph V))
    (G₀ : SimpleGraph V) (m : ℕ) :
    iterSwitchFrontier step G₀ m = (iterSwitchState step G₀ m).2 := rfl

/-- At `m = 0`, `iterSwitchClosure` consists solely of the seed graph `G₀`. -/
@[simp]
theorem iterSwitchClosure_zero {V : Type*} (step : SimpleGraph V → Finset (SimpleGraph V))
    (G₀ : SimpleGraph V) :
    iterSwitchClosure step G₀ 0 = {G₀} := rfl

/-- At `m = 0`, `iterSwitchFrontier` consists solely of the seed graph `G₀`. -/
@[simp]
theorem iterSwitchFrontier_zero {V : Type*} (step : SimpleGraph V → Finset (SimpleGraph V))
    (G₀ : SimpleGraph V) :
    iterSwitchFrontier step G₀ 0 = {G₀} := rfl

/-- `ReachableInSteps step G₀ m G` holds if `G` can be reached from `G₀` in at most `m` steps of
`step`. -/
def ReachableInSteps {V : Type*} (step : SimpleGraph V → Finset (SimpleGraph V))
    (G₀ : SimpleGraph V) : ℕ → SimpleGraph V → Prop
  | 0, G => G = G₀
  | m + 1, G =>
      ReachableInSteps step G₀ m G ∨ ∃ G', ReachableInSteps step G₀ m G' ∧ G ∈ step G'

/-- Zero-step reachability characterizes equality with `G₀`. -/
@[simp]
theorem reachableInSteps_zero {V : Type*} (step : SimpleGraph V → Finset (SimpleGraph V))
    (G₀ G : SimpleGraph V) :
    ReachableInSteps step G₀ 0 G ↔ G = G₀ := Iff.rfl

/-- `(m + 1)`-step reachability unfolds into reachability in at most `m` steps or one additional
step from a graph reachable in at most `m` steps. -/
@[simp]
theorem reachableInSteps_succ {V : Type*} (step : SimpleGraph V → Finset (SimpleGraph V))
    (G₀ : SimpleGraph V) (m : ℕ) (G : SimpleGraph V) :
    ReachableInSteps step G₀ (m + 1) G ↔
      ReachableInSteps step G₀ m G ∨ ∃ G', ReachableInSteps step G₀ m G' ∧ G ∈ step G' := Iff.rfl

private lemma iterSwitchState_invariant {V : Type*}
    (step : SimpleGraph V → Finset (SimpleGraph V)) (G₀ : SimpleGraph V) (m : ℕ) :
    iterSwitchFrontier step G₀ m ⊆ iterSwitchClosure step G₀ m ∧
      ∀ G ∈ iterSwitchClosure step G₀ m, G ∉ iterSwitchFrontier step G₀ m →
        ∀ G' ∈ step G, G' ∈ iterSwitchClosure step G₀ m := by
  classical
  induction m with
  | zero =>
    refine ⟨subset_rfl, fun G hG hnot _ _ ↦ ?_⟩
    exact absurd hG hnot
  | succ m ih =>
    obtain ⟨hsub, hexp⟩ := ih
    have hT : iterSwitchClosure step G₀ (m + 1) =
        iterSwitchClosure step G₀ m ∪
          (iterSwitchFrontier step G₀ m).biUnion step := by
      ext G
      simp only [iterSwitchClosure_def, iterSwitchFrontier_def, iterSwitchState_succ,
        iterSwitchStep_def, mem_union, mem_sdiff]
      tauto
    have hC : iterSwitchFrontier step G₀ (m + 1) =
        (iterSwitchFrontier step G₀ m).biUnion step \ iterSwitchClosure step G₀ m := by
      simp [iterSwitchFrontier_def, iterSwitchClosure_def, iterSwitchState_succ,
        iterSwitchStep_def]
    refine ⟨?_, ?_⟩
    · intro G hG
      rw [hC, mem_sdiff] at hG
      rw [hT, mem_union]
      exact Or.inr hG.1
    · intro G hG hnot G' hG'
      rw [hT, mem_union] at hG
      rw [hC, mem_sdiff] at hnot
      have hGm : G ∈ iterSwitchClosure step G₀ m := by
        rcases hG with h1 | h2
        · exact h1
        · by_contra hnm
          exact hnot ⟨h2, hnm⟩
      rw [hT, mem_union]
      by_cases hGC : G ∈ iterSwitchFrontier step G₀ m
      · exact Or.inr (mem_biUnion.mpr ⟨G, hGC, hG'⟩)
      · exact Or.inl (hexp G hGm hGC G' hG')

/-- Membership characterization for one outer-loop step of Algorithm 1: `T_{m+1}` consists of `T_m`
together with all one-step neighbors of graphs in `T_m`. -/
theorem mem_iterSwitchClosure_succ_iff {V : Type*}
    (step : SimpleGraph V → Finset (SimpleGraph V)) (G₀ : SimpleGraph V) (m : ℕ)
    (G : SimpleGraph V) :
    G ∈ iterSwitchClosure step G₀ (m + 1) ↔
      G ∈ iterSwitchClosure step G₀ m ∨
        ∃ G' ∈ iterSwitchClosure step G₀ m, G ∈ step G' := by
  classical
  obtain ⟨hsub, hexp⟩ := iterSwitchState_invariant step G₀ m
  have hT : iterSwitchClosure step G₀ (m + 1) =
      iterSwitchClosure step G₀ m ∪
        (iterSwitchFrontier step G₀ m).biUnion step := by
    ext H
    simp only [iterSwitchClosure_def, iterSwitchFrontier_def, iterSwitchState_succ,
      iterSwitchStep_def, mem_union, mem_sdiff]
    tauto
  rw [hT, mem_union, mem_biUnion]
  refine ⟨fun h ↦ h.imp_right fun ⟨G', hG'C, hG⟩ ↦ ⟨G', hsub hG'C, hG⟩, fun h ↦ ?_⟩
  rcases h with h1 | ⟨G', hG'T, hG⟩
  · exact Or.inl h1
  · by_cases hG'C : G' ∈ iterSwitchFrontier step G₀ m
    · exact Or.inr ⟨G', hG'C, hG⟩
    · exact Or.inl (hexp G' hG'T hG'C G hG)

/-- **Correctness of Algorithm 1**: a graph `G` belongs to `iterSwitchClosure step G₀ m` if and only
if `G` is reachable from `G₀` in at most `m` applications of `step`. -/
theorem mem_iterSwitchClosure_iff_reachable {V : Type*}
    (step : SimpleGraph V → Finset (SimpleGraph V)) (G₀ : SimpleGraph V) (m : ℕ)
    (G : SimpleGraph V) :
    G ∈ iterSwitchClosure step G₀ m ↔ ReachableInSteps step G₀ m G := by
  induction m generalizing G with
  | zero =>
    simp [iterSwitchClosure_zero, reachableInSteps_zero]
  | succ m ih =>
    rw [mem_iterSwitchClosure_succ_iff, reachableInSteps_succ]
    simp only [ih]

/-- **Invariance of strong regularity under Algorithm 1**: if `G₀` is a primitive strongly regular
graph (`0 < μ` and `k + 1 < n`) and every transition `G' ∈ step G` is cospectral with `G`, then
every graph `G ∈ iterSwitchClosure step G₀ m` is strongly regular with the same parameters
`(n, k, ℓ, μ)`. -/
theorem isSRGWith_of_mem_iterSwitchClosure {V : Type*} [Fintype V] [DecidableEq V]
    {step : SimpleGraph V → Finset (SimpleGraph V)} {G₀ : SimpleGraph V} [DecidableRel G₀.Adj]
    {n k ℓ μ : ℕ} (hG₀ : G₀.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    (hstep : ∀ G : SimpleGraph V, ∀ [DecidableRel G.Adj],
      ∀ G' ∈ step G, ∀ [DecidableRel G'.Adj], G.AreCospectral G')
    {m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ∈ iterSwitchClosure step G₀ m) :
    G.IsSRGWith n k ℓ μ := by
  have hreach := (mem_iterSwitchClosure_iff_reachable step G₀ m G).mp hG
  clear hG
  revert hreach
  induction m generalizing G with
  | zero =>
    intro hreach
    rw [reachableInSteps_zero] at hreach
    subst hreach
    convert hG₀
  | succ m ih =>
    intro hreach
    rw [reachableInSteps_succ] at hreach
    rcases hreach with hprev | ⟨G', hreach', hmem⟩
    · exact ih hprev
    · classical
      exact isSRGWith_of_areCospectral (ih hreach') hμ hkn (hstep G' G hmem)

end IterativeSwitching

end Papers.arxiv_2012_08390
