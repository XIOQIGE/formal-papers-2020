module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Andrei Bobu,
   Maximilien Dreveton, "Higher-Order Spectral Clustering for Geometric Graphs",
   arXiv:2009.11353 (accepted author version, Journal of Fourier Analysis and Applications 27:22,
   2021), https://arxiv.org/abs/2009.11353, DOI:
   https://doi.org/10.1007/s00041-021-09825-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_11353.FourierTorus
public import Mathlib.Topology.ContinuousMap.Weierstrass

import all Papers.arxiv_2009_11353.Defs
import PaperLib.Probability.Moments.Hamburger
import TauCeti.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Trace Lipschitz Bounds and Moment Convergence of Spectral Measures

Formalizes Lemma 5 (Appendix A.5, `lemma:appendix_Tr_1_lischitz`) and Lemma 1 (Appendix A.1,
`lemma:moment_problem_mu`) of `arXiv:2009.11353`:

* Lemma 5: Hamming Lipschitz bound for matrix trace powers `Tr(A^m)` and the normalized
  moment functional `Q_m(A) = Tr(A^m) / n^{m - 1}` (using `Matrix.IsAdjMatrix`).
* Empirical spectral measure of `(1 / n) • A`, limiting spectral measure `μ`, single-kernel
  spectral measure `fourierSpectralMeasure`, Carleman's moment bound
  (`carleman_bound_single_fourier`), weighted moment uniqueness
  (`fourierSpectralMeasure_unique_off_zero`), and convergence of boundedly supported Borel measures
  from moments of order `m ≥ 2` or `m ≥ 4`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2009_11353

open scoped Papers.arxiv_2009_11353

/-! ### Lemma 5 (Appendix A.5): Trace Hamming Lipschitz Bound -/

private def walkHead {n r : ℕ} (a : Fin n) (β : Fin r → Fin n) (s : Fin (r + 1)) : Fin n :=
  if h : s.1 = 0 then a else β ⟨s.1 - 1, by omega⟩

private def walkTail {n r : ℕ} (b : Fin n) (β : Fin r → Fin n) (s : Fin (r + 1)) : Fin n :=
  if h : s.1 < r then β ⟨s.1, h⟩ else b

private lemma matrix_pow_apply_eq_sum_walks {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (r : ℕ) (a b : Fin n),
      (A ^ (r + 1)) a b =
        ∑ β : Fin r → Fin n, ∏ s : Fin (r + 1), A (walkHead a β s) (walkTail b β s)
  | 0, a, b => by
      simp [walkHead, walkTail]
  | r + 1, a, b => by
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [matrix_pow_apply_eq_sum_walks A r a, Finset.sum_mul]
      rw [← Fintype.sum_prod_type']
      let e : Fin n × (Fin r → Fin n) ≃ (Fin (r + 1) → Fin n) :=
        { toFun := fun p ↦ walkTail p.1 p.2
          invFun := fun γ ↦ (γ (Fin.last r), fun i : Fin r ↦ γ i.castSucc)
          left_inv := fun ⟨l, β⟩ ↦ Prod.ext
            (by simp [walkTail])
            (funext fun i ↦ by simp [walkTail, i.2])
          right_inv := fun γ ↦ funext fun s ↦ by
            by_cases hs : s.1 < r
            · simp [walkTail, hs]
            · have hlast : s = Fin.last r := by
                ext; simp only [Fin.val_last]; omega
              subst hlast
              simp [walkTail] }
      refine Fintype.sum_equiv e _ _ fun ⟨l, β⟩ ↦ ?_
      change (∏ s : Fin (r + 1), A (walkHead a β s) (walkTail l β s)) * A l b =
        ∏ s : Fin (r + 2), A (walkHead a (walkTail l β) s) (walkTail b (walkTail l β) s)
      rw [Fin.prod_univ_castSucc (M := ℝ) (n := r + 1)]
      congr 1
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hh : walkHead a (walkTail l β) s.castSucc = walkHead a β s := by
          by_cases hs0 : s.1 = 0
          · simp [walkHead, hs0]
          · simp [walkHead, walkTail, hs0, show s.1 - 1 < r by omega]
        have ht : walkTail b (walkTail l β) s.castSucc = walkTail l β s := by
          by_cases hsr : s.1 < r
          · simp [walkTail, hsr, show s.1 < r + 1 by omega]
          · have hlast : s = Fin.last r := by
              ext; simp only [Fin.val_last]; omega
            subst hlast
            simp [walkTail]
        rw [hh, ht]
      · simp [walkHead, walkTail]

/-- Closed-walk expansion of `Tr(A^m)` for any `m ≥ 1` and `n × n` matrix `A`. -/
theorem trace_pow_eq_sum_walks {n m : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (A ^ m) =
      ∑ α : Fin m → Fin n,
        ∏ j : Fin m, A (α j) (α ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Matrix.trace]
  simp_rw [Matrix.diag, matrix_pow_apply_eq_sum_walks A k]
  rw [← Fintype.sum_prod_type']
  let e : Fin n × (Fin k → Fin n) ≃ (Fin (k + 1) → Fin n) :=
    { toFun := fun p ↦ walkHead p.1 p.2
      invFun := fun α ↦ (α 0, fun i : Fin k ↦ α i.succ)
      left_inv := fun ⟨a, β⟩ ↦ Prod.ext
        (by simp [walkHead])
        (funext fun i ↦ by simp [walkHead])
      right_inv := fun α ↦ funext fun s ↦ by
        by_cases hs0 : s.1 = 0
        · have hz : s = 0 := Fin.ext hs0
          subst hz
          simp [walkHead]
        · simp only [walkHead, hs0, ↓reduceDIte]
          congr 1; ext; dsimp; omega }
  refine Fintype.sum_equiv e _ _ fun ⟨a, β⟩ ↦ ?_
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  change A (walkHead a β s) (walkTail a β s) =
    A (walkHead a β s) (walkHead a β ⟨(s.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)
  congr 1
  by_cases hsk : s.1 < k
  · have hmod : (s.1 + 1) % (k + 1) = s.1 + 1 := Nat.mod_eq_of_lt (by omega)
    simp [walkTail, walkHead, hsk, hmod]
  · have hlast : s = Fin.last k := by
      ext; simp only [Fin.val_last]; omega
    subst hlast
    simp [walkTail, walkHead]

private lemma prod_walk_mem_zero_one {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsAdjMatrix) (α : Fin m → Fin n) (hm : 1 ≤ m) :
    (∏ j : Fin m, A (α j) (α ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩)) = 0 ∨
      (∏ j : Fin m, A (α j) (α ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩)) = 1 := by
  refine Finset.prod_induction
    (fun j ↦ A (α j) (α ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩))
    (fun x ↦ x = 0 ∨ x = 1) ?_ (Or.inr rfl) fun j _ ↦
      hA.zero_or_one (α j) (α ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩)
  rintro x y (rfl | rfl) (rfl | rfl) <;> simp

private lemma abs_prod_walk_sub_le_sum {n m : ℕ} (hm : 1 ≤ m)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsAdjMatrix) (hB : B.IsAdjMatrix)
    (α : Fin m → Fin n) :
    |∏ j : Fin m, A (α j) (α ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩) -
        ∏ j : Fin m, B (α j) (α ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩)| ≤
      ∑ j : Fin m,
        if A (α j) (α ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩) ≠
            B (α j) (α ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩) then (1 : ℝ) else 0 := by
  set pA := ∏ j : Fin m, A (α j) (α ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩)
  set pB := ∏ j : Fin m, B (α j) (α ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩)
  by_cases hp : pA = pB
  · rw [hp, sub_self, abs_zero]
    exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
  · have hle1 : |pA - pB| ≤ 1 := by
      obtain h0 | h1 := prod_walk_mem_zero_one hA α hm <;>
        obtain k0 | k1 := prod_walk_mem_zero_one hB α hm
      · exact False.elim (hp (h0.trans k0.symm))
      · dsimp only [pA, pB]; rw [h0, k1]; norm_num
      · dsimp only [pA, pB]; rw [h1, k0]; norm_num
      · exact False.elim (hp (h1.trans k1.symm))
    have hex : ∃ j₀ : Fin m,
        A (α j₀) (α ⟨(j₀.1 + 1) % m, Nat.mod_lt _ hm⟩) ≠
          B (α j₀) (α ⟨(j₀.1 + 1) % m, Nat.mod_lt _ hm⟩) := by
      by_contra hall
      push Not at hall
      exact hp (Finset.prod_congr rfl fun j _ ↦ hall j)
    obtain ⟨j₀, hj₀⟩ := hex
    refine hle1.trans ?_
    have hterm : (1 : ℝ) ≤
        if A (α j₀) (α ⟨(j₀.1 + 1) % m, Nat.mod_lt _ hm⟩) ≠
            B (α j₀) (α ⟨(j₀.1 + 1) % m, Nat.mod_lt _ hm⟩) then (1 : ℝ) else 0 := by
      simp [hj₀]
    exact hterm.trans (Finset.single_le_sum
      (f := fun j : Fin m ↦
        if A (α j) (α ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩) ≠
            B (α j) (α ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩) then (1 : ℝ) else 0)
      (fun j _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ j₀))

private lemma sum_walk_edge_ne_eq {n m : ℕ} (hm : 2 ≤ m)
    (A B : Matrix (Fin n) (Fin n) ℝ) (j : Fin m) :
    (∑ α : Fin m → Fin n,
        if A (α j) (α ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) ≠
            B (α j) (α ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) then (1 : ℝ) else 0) =
      (n : ℝ) ^ (m - 2) * (hammingDist A B : ℝ) := by
  classical
  let j' : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hjj' : j ≠ j' := by
    intro h
    have hval : j.1 = (j.1 + 1) % m := congrArg Fin.val h
    have hlt : j.1 + 1 < m ∨ j.1 + 1 = m := by omega
    rcases hlt with h1 | h2
    · rw [Nat.mod_eq_of_lt h1] at hval; omega
    · rw [h2, Nat.mod_self] at hval; omega
  let proj : (Fin m → Fin n) → Fin n × Fin n := fun α ↦ (α j, α j')
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfiber : ∀ p : Fin n × Fin n,
      (Finset.univ.filter fun α : Fin m → Fin n ↦ proj α = p).card = n ^ (m - 2) := by
    intro p
    let Rest := {s : Fin m // s ≠ j ∧ s ≠ j'}
    let emb : (Rest → Fin n) ↪ (Fin m → Fin n) :=
      { toFun := fun γ s ↦
          if h1 : s = j then p.1
          else if h2 : s = j' then p.2
          else γ ⟨s, ⟨h1, h2⟩⟩
        inj' := fun γ₁ γ₂ h ↦ by
          funext ⟨s, hs1, hs2⟩
          have hs := congrFun h s
          simp only [hs1, hs2, ↓reduceDIte] at hs
          exact hs }
    have hset : (Finset.univ.filter fun α : Fin m → Fin n ↦ proj α = p) =
        Finset.univ.map emb := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hp
        refine ⟨fun r ↦ α r.1, ?_⟩
        funext s
        by_cases h1 : s = j
        · subst h1; simp [emb, ← hp, proj]
        · by_cases h2 : s = j'
          · subst h2; simp [emb, h1, ← hp, proj]
          · simp [emb, h1, h2]
      · rintro ⟨γ, rfl⟩
        exact Prod.ext (by simp [proj, emb]) (by simp [proj, emb, Ne.symm hjj'])
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    congr 1
    have hcard_pair : ({j, j'} : Finset (Fin m)).card = 2 := Finset.card_pair hjj'
    calc Fintype.card Rest
        = (Finset.univ \ ({j, j'} : Finset (Fin m))).card := by
          rw [Fintype.card_subtype]
          congr 1; ext s; simp [not_or]
      _ = (Finset.univ : Finset (Fin m)).card -
            (({j, j'} : Finset (Fin m)) ∩ Finset.univ).card := Finset.card_sdiff
      _ = m - 2 := by simp [hcard_pair]
  have hsum_p : ∀ p : Fin n × Fin n,
      (∑ α ∈ Finset.univ.filter fun α : Fin m → Fin n ↦ proj α = p,
        if A (α j) (α j') ≠ B (α j) (α j') then (1 : ℝ) else 0) =
      (n : ℝ) ^ (m - 2) * (if A p.1 p.2 ≠ B p.1 p.2 then (1 : ℝ) else 0) := by
    intro p
    have hcongr : ∀ α ∈ Finset.univ.filter fun α : Fin m → Fin n ↦ proj α = p,
        (if A (α j) (α j') ≠ B (α j) (α j') then (1 : ℝ) else 0) =
          if A p.1 p.2 ≠ B p.1 p.2 then (1 : ℝ) else 0 := by
      intro α hα
      rw [Finset.mem_filter] at hα
      have h1 : α j = p.1 := congrArg Prod.fst hα.2
      have h2 : α j' = p.2 := congrArg Prod.snd hα.2
      rw [h1, h2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hfiber p, nsmul_eq_mul, Nat.cast_pow]
  rw [Finset.sum_congr rfl (fun p _ ↦ hsum_p p), ← Finset.mul_sum]
  congr 1
  rw [hammingDist_def, Finset.sum_boole, Finset.univ_product_univ]

/-- Lemma 5 (Appendix A.5, `lemma:appendix_Tr_1_lischitz`): trace powers of adjacency matrices are
Lipschitz with respect to the Hamming distance. -/
theorem abs_trace_pow_sub_le_hammingDist {n m : ℕ} (hm : 1 ≤ m)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsAdjMatrix) (hB : B.IsAdjMatrix) :
    |Matrix.trace (A ^ m) - Matrix.trace (B ^ m)| ≤
      (m : ℝ) * (n : ℝ) ^ ((m : ℤ) - 2) * (hammingDist A B : ℝ) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have htrA : Matrix.trace (A ^ 1) = 0 := by
      rw [pow_one, Matrix.trace]
      exact Finset.sum_eq_zero fun i _ ↦ hA.apply_diag i
    have htrB : Matrix.trace (B ^ 1) = 0 := by
      rw [pow_one, Matrix.trace]
      exact Finset.sum_eq_zero fun i _ ↦ hB.apply_diag i
    rw [htrA, htrB, sub_self, abs_zero]
    positivity
  · rw [trace_pow_eq_sum_walks hm A, trace_pow_eq_sum_walks hm B, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun α _ ↦ abs_prod_walk_sub_le_sum hm hA hB α).trans ?_
    rw [Finset.sum_comm]
    simp_rw [sum_walk_edge_ne_eq hm2 A B]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    have hz : ((m : ℤ) - 2) = ((m - 2 : ℕ) : ℤ) := by omega
    rw [hz, zpow_natCast]

/-- Normalized `m`-th trace moment functional `Q_m(A) = Tr(A^m) / n^{m - 1}`. -/
@[expose] def qmFunctional {n : ℕ} (m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (A ^ m) / (n : ℝ) ^ (m - 1)

theorem qmFunctional_def {n : ℕ} (m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    qmFunctional m A = Matrix.trace (A ^ m) / (n : ℝ) ^ (m - 1) := rfl

/-- Eq. (7) (`in_proof_eq_Qm_lipshitz`, `hosc_main_text_modified_after_reviews.tex:284`): `Q_m` is
`(m / n)`-Lipschitz with respect to the Hamming distance on `n × n` adjacency matrices. -/
theorem abs_qmFunctional_sub_le {n m : ℕ} (hm : 1 ≤ m) (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsAdjMatrix) (hB : B.IsAdjMatrix) :
    |qmFunctional m A - qmFunctional m B| ≤ ((m : ℝ) / (n : ℝ)) * (hammingDist A B : ℝ) := by
  rw [qmFunctional_def, qmFunctional_def, ← sub_div,
    abs_div (Matrix.trace (A ^ m) - Matrix.trace (B ^ m)) ((n : ℝ) ^ (m - 1)),
    abs_of_pos (a := (n : ℝ) ^ (m - 1)) (pow_pos (Nat.cast_pos.mpr hn) (m - 1))]
  have htr := abs_trace_pow_sub_le_hammingDist hm hA hB
  refine (div_le_div_of_nonneg_right htr (pow_nonneg (Nat.cast_nonneg n) (m - 1))).trans ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpow : (n : ℝ) ^ ((m : ℤ) - 2) / (n : ℝ) ^ (m - 1) = (n : ℝ)⁻¹ := by
    rw [← zpow_natCast (n : ℝ) (m - 1), ← zpow_sub₀ hn0]
    have hexp : (m : ℤ) - 2 - ((m - 1 : ℕ) : ℤ) = (-1 : ℤ) := by omega
    rw [hexp, zpow_neg_one]
  exact le_of_eq <| by
    calc ((m : ℝ) * (n : ℝ) ^ ((m : ℤ) - 2) * (hammingDist A B : ℝ)) / (n : ℝ) ^ (m - 1)
        = (m : ℝ) * ((n : ℝ) ^ ((m : ℤ) - 2) / (n : ℝ) ^ (m - 1)) * (hammingDist A B : ℝ) := by ring
      _ = ((m : ℝ) / (n : ℝ)) * (hammingDist A B : ℝ) := by rw [hpow, div_eq_mul_inv]

/-! ### Spectral Measures & Lemma 1 (Appendix A.1): Carleman Uniqueness and Convergence -/

/-- Empirical spectral measure `μ_n = ∑_{i=1}^n δ_{λ_i / n}` of the scaled matrix `(1 / n) • A`. -/
@[expose] def empiricalSpectralMeasure {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) : Measure ℝ :=
  ∑ i : Fin n, Measure.dirac (hA.eigenvalues i / (n : ℝ))

theorem empiricalSpectralMeasure_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) :
    empiricalSpectralMeasure A hA = ∑ i : Fin n, Measure.dirac (hA.eigenvalues i / (n : ℝ)) := rfl

@[simp]
theorem empiricalSpectralMeasure_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) {B : Set ℝ} (hB : MeasurableSet B) :
    empiricalSpectralMeasure A hA B =
      ∑ i : Fin n, Measure.dirac (hA.eigenvalues i / (n : ℝ)) B := by
  rw [empiricalSpectralMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ hB, tsum_fintype]

/-- Limiting spectral measure `μ = ∑_{k ∈ ℤ^d} (δ_{(\widehat{F_in}(k) + \widehat{F_out}(k))/2} +
δ_{(\widehat{F_in}(k) - \widehat{F_out}(k))/2})` of Theorem 1. -/
@[expose] def limitingSpectralMeasure {d : ℕ} (FIn FOut : Torus d → ℝ) : Measure ℝ :=
  Measure.sum fun k : Fin d → ℤ ↦
    (Measure.dirac ((torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2) +
      Measure.dirac ((torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2))

theorem limitingSpectralMeasure_def {d : ℕ} (FIn FOut : Torus d → ℝ) :
    limitingSpectralMeasure FIn FOut =
      Measure.sum fun k : Fin d → ℤ ↦
        (Measure.dirac ((torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2) +
          Measure.dirac ((torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2)) := rfl

@[simp]
theorem limitingSpectralMeasure_apply {d : ℕ} (FIn FOut : Torus d → ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    limitingSpectralMeasure FIn FOut B =
      ∑' k : Fin d → ℤ,
        (Measure.dirac ((torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2) B +
          Measure.dirac ((torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2) B) := by
  rw [limitingSpectralMeasure_def, Measure.sum_apply _ hB]
  rfl

/-- Spectral measure `μ_F = ∑_{k ∈ ℤ^d} δ_{\widehat{F}(k)}` associated with a connectivity
kernel `F : 𝕋^d → ℝ` in Lemma 1 (Appendix A.1, `lemma:moment_problem_mu`). -/
@[expose] def fourierSpectralMeasure {d : ℕ} (F : Torus d → ℝ) : Measure ℝ :=
  Measure.sum fun k : Fin d → ℤ ↦ Measure.dirac (torusFourierCoeff F k)

theorem fourierSpectralMeasure_def {d : ℕ} (F : Torus d → ℝ) :
    fourierSpectralMeasure F =
      Measure.sum fun k : Fin d → ℤ ↦ Measure.dirac (torusFourierCoeff F k) := rfl

@[simp]
theorem fourierSpectralMeasure_apply {d : ℕ} (F : Torus d → ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    fourierSpectralMeasure F B =
      ∑' k : Fin d → ℤ, Measure.dirac (torusFourierCoeff F k) B := by
  rw [fourierSpectralMeasure_def, Measure.sum_apply _ hB]

theorem fourierSpectralMeasure_compl_Icc_eq_zero {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) :
    fourierSpectralMeasure F (Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [fourierSpectralMeasure_apply F measurableSet_Icc.compl, tsum_eq_zero_iff]
  intro k
  have hk : torusFourierCoeff F k ∉ (Icc (-1 : ℝ) 1)ᶜ := by
    rw [Set.notMem_compl_iff, Set.mem_Icc]
    exact abs_le.mp (abs_torusFourierCoeff_le_one hF k)
  simp [Measure.dirac_apply' _ measurableSet_Icc.compl, hk]

theorem fourierSpectralMeasure_lintegral_sq_lt_top {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) :
    ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂(fourierSpectralMeasure F) < ∞ := by
  rw [fourierSpectralMeasure_def, lintegral_sum_measure]
  have hs := summable_sq_torusFourierCoeff hF
  have hlt : (∑' k : Fin d → ℤ, ENNReal.ofReal ((torusFourierCoeff F k) ^ 2)) < ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ sq_nonneg _) hs]
    exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (le_of_eq ?_) hlt
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_dirac]

private lemma summable_fourierSpectralMeasure_pow {d m : ℕ} (hm : 2 ≤ m)
    {F : Torus d → ℝ} (hF : IsValidConnectivity F) :
    Summable (fun k : Fin d → ℤ ↦ |(torusFourierCoeff F k) ^ m|) := by
  refine (summable_sq_torusFourierCoeff hF).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ ?_
  rw [abs_pow, ← sq_abs]
  exact pow_le_pow_of_le_one (abs_nonneg _) (abs_torusFourierCoeff_le_one hF k) hm

theorem fourierSpectralMeasure_integrable_pow {d m : ℕ} (hm : 2 ≤ m)
    {F : Torus d → ℝ} (hF : IsValidConnectivity F) :
    Integrable (fun t : ℝ ↦ t ^ m) (fourierSpectralMeasure F) := by
  rw [fourierSpectralMeasure_def]
  refine integrable_sum_measure (fun k ↦ integrable_dirac (by simp)) ?_
  refine (summable_fourierSpectralMeasure_pow hm hF).of_nonneg_of_le
    (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [integral_dirac, Real.norm_eq_abs]

theorem integral_fourierSpectralMeasure_pow {d m : ℕ} (hm : 2 ≤ m)
    {F : Torus d → ℝ} (hF : IsValidConnectivity F) :
    ∫ t : ℝ, t ^ m ∂(fourierSpectralMeasure F) =
      ∑' k : Fin d → ℤ, (torusFourierCoeff F k) ^ m := by
  have hint := fourierSpectralMeasure_integrable_pow hm hF
  rw [fourierSpectralMeasure_def] at hint ⊢
  rw [integral_sum_measure hint]
  exact tsum_congr fun k ↦ integral_dirac (fun t : ℝ ↦ t ^ m) _

/-- Lemma 1 (Appendix A.1, `lemma:moment_problem_mu`): Carleman moment bound for
`μ_F = ∑_k δ_{\widehat{F}(k)}` for any valid connectivity function `F` (`0 ≤ F ≤ 1`, measurable,
even). Uses `|\widehat{F}(k)| ≤ 1` so `(torusFourierCoeff F k)^{2n} ≤ (torusFourierCoeff F k)^2`,
bounded by Parseval's identity `∑_k \widehat{F}(k)^2 = ∫ F^2 ≤ 1` (without requiring
`\widehat{F}(k) ≥ 0` or `HasFourierSeriesAtZero`).
-/
theorem carleman_bound_single_fourier {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) {n : ℕ} (hn : 1 ≤ n) :
    let M2n : ℝ := ∑' k : Fin d → ℤ, (torusFourierCoeff F k) ^ (2 * n)
    0 ≤ M2n ∧ M2n ≤ 1 ∧ (0 < M2n → 1 ≤ M2n ^ (-(1 : ℝ) / (2 * (n : ℝ)))) := by
  intro M2n
  have hsq_sum := hasSum_sq_norm_torusFourierCoeffC_of_bdd hF.measurable hF.abs_le_one
  have hterm_le : ∀ k : Fin d → ℤ,
      (torusFourierCoeff F k) ^ (2 * n) ≤ ‖torusFourierCoeffC F k‖ ^ 2 := fun k ↦ by
    have habs : |torusFourierCoeff F k| ≤ 1 := abs_torusFourierCoeff_le_one hF k
    have hpow_le : (torusFourierCoeff F k) ^ (2 * n) ≤ (torusFourierCoeff F k) ^ 2 := by
      have hev1 : (torusFourierCoeff F k) ^ (2 * n) = |torusFourierCoeff F k| ^ (2 * n) :=
        ((even_two_mul n).pow_abs _).symm
      have hev2 : (torusFourierCoeff F k) ^ 2 = |torusFourierCoeff F k| ^ 2 :=
        (sq_abs _).symm
      rw [hev1, hev2]
      exact pow_le_pow_of_le_one (abs_nonneg _) habs (by omega)
    refine hpow_le.trans ?_
    rw [torusFourierCoeff_def, ← sq_abs (torusFourierCoeffC F k).re]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hterm_nonneg : ∀ k : Fin d → ℤ, 0 ≤ (torusFourierCoeff F k) ^ (2 * n) :=
    fun k ↦ (even_two_mul n).pow_nonneg _
  have hsum : Summable (fun k : Fin d → ℤ ↦ (torusFourierCoeff F k) ^ (2 * n)) :=
    hsq_sum.summable.of_nonneg_of_le hterm_nonneg hterm_le
  have h0 : 0 ≤ M2n := tsum_nonneg hterm_nonneg
  have hle1 : M2n ≤ 1 := by
    calc M2n ≤ ∑' k : Fin d → ℤ, ‖torusFourierCoeffC F k‖ ^ 2 :=
          hsum.tsum_le_tsum hterm_le hsq_sum.summable
      _ = ∫ x : Torus d, (F x) ^ 2 := hsq_sum.tsum_eq
      _ ≤ ∫ _ : Torus d, (1 : ℝ) := by
          refine integral_mono ?_ (integrable_const 1) fun x ↦ ?_
          · exact Integrable.of_mem_Icc 0 1 (hF.measurable.pow_const 2).aemeasurable
              (Filter.Eventually.of_forall fun y ↦
                ⟨sq_nonneg _, by nlinarith [hF.nonneg y, hF.le_one y]⟩)
          · dsimp only; nlinarith [hF.nonneg x, hF.le_one x]
      _ = 1 := by simp
  refine ⟨h0, hle1, fun hpos ↦ ?_⟩
  have hexp_nonpos : -(1 : ℝ) / (2 * (n : ℝ)) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg (by norm_num)
    positivity
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos hle1 hexp_nonpos

private lemma tendsto_integral_continuous_of_moments_ge_two_mul
    (p : ℕ) {ν : ℕ → Measure ℝ} {μ : Measure ℝ}
    (hν_supp : ∀ k, ν k (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hμ_supp : μ (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hν_fin : ∀ k, ∫⁻ t : ℝ, ENNReal.ofReal (t ^ (2 * p)) ∂(ν k) < ∞)
    (hμ_fin : ∫⁻ t : ℝ, ENNReal.ofReal (t ^ (2 * p)) ∂μ < ∞)
    (hmom : ∀ m : ℕ, 2 * p ≤ m →
      Tendsto (fun k ↦ ∫ t : ℝ, t ^ m ∂(ν k)) atTop (𝓝 (∫ t : ℝ, t ^ m ∂μ)))
    (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun k ↦ ∫ t : ℝ, g t * t ^ (2 * p) ∂(ν k)) atTop
      (𝓝 (∫ t : ℝ, g t * t ^ (2 * p) ∂μ)) := by
  let w : Measure ℝ → Measure ℝ :=
    fun ρ ↦ ρ.withDensity (fun t ↦ ENNReal.ofReal (t ^ (2 * p)))
  have hw_univ : ∀ ρ : Measure ℝ,
      ∫⁻ t, ENNReal.ofReal (t ^ (2 * p)) ∂ρ < ∞ → IsFiniteMeasure (w ρ) := by
    intro ρ hfin
    refine ⟨?_⟩
    simpa [w, withDensity_apply _ MeasurableSet.univ] using hfin
  have hw_int : ∀ (ρ : Measure ℝ), ∫⁻ t, ENNReal.ofReal (t ^ (2 * p)) ∂ρ < ∞ →
      ∀ h : ℝ → ℝ, ∫ t, h t ∂(w ρ) = ∫ t, h t * t ^ (2 * p) ∂ρ := by
    intro ρ _ h
    dsimp only [w]
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * p)))
      (measurable_id.pow_const (2 * p)).ennreal_ofReal
      (Filter.Eventually.of_forall fun t ↦ ENNReal.ofReal_lt_top) h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal ((even_two_mul p).pow_nonneg t), smul_eq_mul, mul_comm]
  have hw_null : ∀ ρ : Measure ℝ, ρ (Icc (-1 : ℝ) 1)ᶜ = 0 → w ρ (Icc (-1 : ℝ) 1)ᶜ = 0 := by
    intro ρ hsupp
    rw [withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_eq_zero.mpr hsupp, lintegral_zero_measure]
  have hw_integrable : ∀ (ρ : Measure ℝ), ∫⁻ t, ENNReal.ofReal (t ^ (2 * p)) ∂ρ < ∞ →
      ρ (Icc (-1 : ℝ) 1)ᶜ = 0 → ∀ (h : ℝ → ℝ), Continuous h → Integrable h (w ρ) := by
    intro ρ hfin hsupp h hh
    have : IsFiniteMeasure (w ρ) := hw_univ ρ hfin
    refine Integrable.of_bound hh.aestronglyMeasurable
      ‖ContinuousMap.restrict (Icc (-1 : ℝ) 1) ⟨h, hh⟩‖ ?_
    rw [ae_iff]
    refine measure_mono_null (s := {t | ¬ ‖h t‖ ≤
        ‖ContinuousMap.restrict (Icc (-1 : ℝ) 1) ⟨h, hh⟩‖})
      (t := (Icc (-1 : ℝ) 1)ᶜ) (fun t ht hmem ↦ ht ?_) (hw_null ρ hsupp)
    exact ContinuousMap.norm_coe_le_norm
      (ContinuousMap.restrict (Icc (-1 : ℝ) 1) ⟨h, hh⟩) ⟨t, hmem⟩
  have hpoly : ∀ q : Polynomial ℝ,
      Tendsto (fun k ↦ ∫ t : ℝ, Polynomial.eval t q * t ^ (2 * p) ∂(ν k)) atTop
        (𝓝 (∫ t : ℝ, Polynomial.eval t q * t ^ (2 * p) ∂μ)) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ihp ihq =>
        have heq : ∀ (ρ : Measure ℝ), ∫⁻ t, ENNReal.ofReal (t ^ (2 * p)) ∂ρ < ∞ →
            ρ (Icc (-1 : ℝ) 1)ᶜ = 0 →
            ∫ t, Polynomial.eval t (q₁ + q₂) * t ^ (2 * p) ∂ρ =
              (∫ t, Polynomial.eval t q₁ * t ^ (2 * p) ∂ρ) +
                (∫ t, Polynomial.eval t q₂ * t ^ (2 * p) ∂ρ) := by
          intro ρ hfin hsupp
          rw [← hw_int ρ hfin _, ← hw_int ρ hfin _, ← hw_int ρ hfin _]
          simp only [Polynomial.eval_add]
          exact integral_add
            (hw_integrable ρ hfin hsupp _ q₁.continuous)
            (hw_integrable ρ hfin hsupp _ q₂.continuous)
        simp_rw [fun k ↦ heq (ν k) (hν_fin k) (hν_supp k), heq μ hμ_fin hμ_supp]
        exact ihp.add ihq
    | monomial n a =>
        have hmon : ∀ ρ : Measure ℝ,
            ∫ t : ℝ, Polynomial.eval t (Polynomial.monomial n a) * t ^ (2 * p) ∂ρ =
              a * ∫ t : ℝ, t ^ (n + 2 * p) ∂ρ := by
          intro ρ
          calc ∫ t : ℝ, Polynomial.eval t (Polynomial.monomial n a) * t ^ (2 * p) ∂ρ
              = ∫ t : ℝ, a * t ^ (n + 2 * p) ∂ρ := by
                refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
                simp only [Polynomial.eval_monomial, mul_assoc, ← pow_add]
            _ = a * ∫ t : ℝ, t ^ (n + 2 * p) ∂ρ := integral_const_mul a _
        simp_rw [hmon]
        exact (hmom (n + 2 * p) (by omega)).const_mul a
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM_tendsto : Tendsto (fun k ↦ ∫ t : ℝ, (1 : ℝ) * t ^ (2 * p) ∂(ν k)) atTop
      (𝓝 (∫ t : ℝ, (1 : ℝ) * t ^ (2 * p) ∂μ)) := by
    simpa only [one_mul] using hmom (2 * p) (by omega)
  set Mμ : ℝ := ∫ t : ℝ, (1 : ℝ) * t ^ (2 * p) ∂μ
  have hM_pos : 0 < Mμ + 2 := by
    have hnn : 0 ≤ Mμ := integral_nonneg fun t ↦ by
      dsimp only
      exact mul_nonneg zero_le_one ((even_two_mul p).pow_nonneg t)
    linarith
  set δ : ℝ := ε / (4 * (Mμ + 2))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg.continuousOn δ hδ
  have hbound : ∀ (ρ : Measure ℝ), ∫⁻ t, ENNReal.ofReal (t ^ (2 * p)) ∂ρ < ∞ →
      ρ (Icc (-1 : ℝ) 1)ᶜ = 0 →
      |∫ t, Polynomial.eval t q * t ^ (2 * p) ∂ρ - ∫ t, g t * t ^ (2 * p) ∂ρ| ≤
        δ * ∫ t, (1 : ℝ) * t ^ (2 * p) ∂ρ := by
    intro ρ hfin hsupp
    have : IsFiniteMeasure (w ρ) := hw_univ ρ hfin
    rw [← hw_int ρ hfin _, ← hw_int ρ hfin _, ← hw_int ρ hfin _]
    have hq_int := hw_integrable ρ hfin hsupp _ q.continuous
    have hg_int := hw_integrable ρ hfin hsupp g hg
    rw [← integral_sub hq_int hg_int, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono_ae (hq_int.sub hg_int).abs ((integrable_const (1 : ℝ)).const_mul δ) ?_
    rw [Filter.EventuallyLE, ae_iff]
    refine measure_mono_null (t := (Icc (-1 : ℝ) 1)ᶜ) (fun t ht hmem ↦ ht ?_) (hw_null ρ hsupp)
    simpa only [Pi.abs_apply, Pi.sub_apply, mul_one] using (hq t hmem).le
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hM_tendsto 1 zero_lt_one
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hpoly q) (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hk1 : dist (∫ t : ℝ, (1 : ℝ) * t ^ (2 * p) ∂(ν k)) Mμ < 1 := hN₁ k (le_of_max_le_left hk)
  have hk_mass : ∫ t : ℝ, (1 : ℝ) * t ^ (2 * p) ∂(ν k) ≤ Mμ + 1 := by
    rw [Real.dist_eq, abs_lt] at hk1; linarith
  have hk2 : dist (∫ t : ℝ, Polynomial.eval t q * t ^ (2 * p) ∂(ν k))
      (∫ t : ℝ, Polynomial.eval t q * t ^ (2 * p) ∂μ) < ε / 2 := hN₂ k (le_of_max_le_right hk)
  rw [Real.dist_eq] at hk2 ⊢
  have hb_k := hbound (ν k) (hν_fin k) (hν_supp k)
  have hb_μ := hbound μ hμ_fin hμ_supp
  have htri : |∫ t, g t * t ^ (2 * p) ∂(ν k) - ∫ t, g t * t ^ (2 * p) ∂μ| ≤
      |∫ t, Polynomial.eval t q * t ^ (2 * p) ∂(ν k) - ∫ t, g t * t ^ (2 * p) ∂(ν k)| +
      |∫ t, Polynomial.eval t q * t ^ (2 * p) ∂(ν k) -
        ∫ t, Polynomial.eval t q * t ^ (2 * p) ∂μ| +
      |∫ t, Polynomial.eval t q * t ^ (2 * p) ∂μ - ∫ t, g t * t ^ (2 * p) ∂μ| := by
    set a1 := ∫ t, g t * t ^ (2 * p) ∂(ν k)
    set a2 := ∫ t, Polynomial.eval t q * t ^ (2 * p) ∂(ν k)
    set b2 := ∫ t, Polynomial.eval t q * t ^ (2 * p) ∂μ
    set b1 := ∫ t, g t * t ^ (2 * p) ∂μ
    have h12 : |a1 - a2| = |a2 - a1| := abs_sub_comm a1 a2
    have htri1 : |a1 - b1| ≤ |a1 - b2| + |b2 - b1| := abs_sub_le a1 b2 b1
    have htri2 : |a1 - b2| ≤ |a1 - a2| + |a2 - b2| := abs_sub_le a1 a2 b2
    linarith
  have hsum_δ : δ * (Mμ + 1) + ε / 2 + δ * Mμ < ε := by
    have h1 : δ * (2 * Mμ + 1) < δ * (2 * (Mμ + 2)) :=
      mul_lt_mul_of_pos_left (by linarith) hδ
    have h2 : δ * (2 * (Mμ + 2)) = ε / 2 := by
      dsimp [δ]
      have hne : Mμ + 2 ≠ 0 := ne_of_gt hM_pos
      field_simp [hne]; ring
    linarith
  calc |∫ t, g t * t ^ (2 * p) ∂(ν k) - ∫ t, g t * t ^ (2 * p) ∂μ|
      ≤ δ * ∫ t, (1 : ℝ) * t ^ (2 * p) ∂(ν k) +
          |∫ t, Polynomial.eval t q * t ^ (2 * p) ∂(ν k) -
            ∫ t, Polynomial.eval t q * t ^ (2 * p) ∂μ| +
          δ * Mμ := by linarith [htri, hb_k, hb_μ]
    _ ≤ δ * (Mμ + 1) +
          |∫ t, Polynomial.eval t q * t ^ (2 * p) ∂(ν k) -
            ∫ t, Polynomial.eval t q * t ^ (2 * p) ∂μ| +
          δ * Mμ := by
        gcongr
    _ < δ * (Mμ + 1) + ε / 2 + δ * Mμ := by linarith [hk2]
    _ < ε := hsum_δ

private lemma tendsto_measure_of_tendsto_moments_ge_two_mul
    (p : ℕ) {ν : ℕ → Measure ℝ} {μ : Measure ℝ}
    (hν_supp : ∀ k, ν k (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hμ_supp : μ (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hν_fin : ∀ k, ∫⁻ t : ℝ, ENNReal.ofReal (t ^ (2 * p)) ∂(ν k) < ∞)
    (hμ_fin : ∫⁻ t : ℝ, ENNReal.ofReal (t ^ (2 * p)) ∂μ < ∞)
    (hmom : ∀ m : ℕ, 2 * p ≤ m →
      Tendsto (fun k ↦ ∫ t : ℝ, t ^ m ∂(ν k)) atTop (𝓝 (∫ t : ℝ, t ^ m ∂μ)))
    {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfr : μ (frontier B) = 0) :
    μ B ≠ ⊤ ∧ Tendsto (fun k ↦ (ν k B).toReal) atTop (𝓝 (μ B).toReal) := by
  let wν : ℕ → FiniteMeasure ℝ := fun k ↦
    ⟨(ν k).withDensity (fun t ↦ ENNReal.ofReal (t ^ (2 * p))),
      ⟨by simpa [withDensity_apply _ MeasurableSet.univ] using hν_fin k⟩⟩
  let wμ : FiniteMeasure ℝ :=
    ⟨μ.withDensity (fun t ↦ ENNReal.ofReal (t ^ (2 * p))),
      ⟨by simpa [withDensity_apply _ MeasurableSet.univ] using hμ_fin⟩⟩
  have hw_tendsto : Tendsto wν atTop (𝓝 wμ) := by
    rw [FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto]
    intro f
    have hcont : Continuous (fun t : ℝ ↦ (f t : ℝ)) :=
      NNReal.continuous_coe.comp f.continuous
    have hlim := tendsto_integral_continuous_of_moments_ge_two_mul p hν_supp hμ_supp hν_fin hμ_fin
      hmom (fun t ↦ (f t : ℝ)) hcont
    have heq : ∀ (ρ : Measure ℝ) (hfin : ∫⁻ t, ENNReal.ofReal (t ^ (2 * p)) ∂ρ < ∞),
        (FiniteMeasure.testAgainstNN
          (⟨ρ.withDensity (fun t ↦ ENNReal.ofReal (t ^ (2 * p))),
            ⟨by simpa [withDensity_apply _ MeasurableSet.univ] using hfin⟩⟩ :
              FiniteMeasure ℝ) f : ℝ) =
          ∫ t : ℝ, (f t : ℝ) * t ^ (2 * p) ∂ρ := by
      intro ρ hfin
      let wρ : FiniteMeasure ℝ :=
        ⟨ρ.withDensity (fun t ↦ ENNReal.ofReal (t ^ (2 * p))),
          ⟨by simpa [withDensity_apply _ MeasurableSet.univ] using hfin⟩⟩
      change (∫⁻ t, (f t : ℝ≥0∞) ∂(wρ : Measure ℝ)).toReal = _
      have hlint : ∫⁻ t, (f t : ℝ≥0∞) ∂(wρ : Measure ℝ) =
          ENNReal.ofReal (∫ t, (f t : ℝ) ∂(wρ : Measure ℝ)) := by
        obtain ⟨C, hC⟩ := f.map_bounded'
        have hf_int : Integrable (fun t ↦ (f t : ℝ)) (wρ : Measure ℝ) := by
          refine Integrable.of_bound hcont.aestronglyMeasurable
            (C + (f 0 : ℝ)) (Filter.Eventually.of_forall fun t ↦ ?_)
          have hd := hC t 0
          rw [NNReal.dist_eq, abs_le] at hd
          rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
          have hd2 : (f t : ℝ) - (f 0 : ℝ) ≤ C := hd.2
          linarith
        have hcongr : ∫⁻ t, (f t : ℝ≥0∞) ∂(wρ : Measure ℝ) =
            ∫⁻ t, ENNReal.ofReal (f t : ℝ) ∂(wρ : Measure ℝ) := by
          refine lintegral_congr fun t ↦ ?_
          rw [ENNReal.ofReal_coe_nnreal]
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hf_int
          (Filter.Eventually.of_forall fun t ↦ NNReal.coe_nonneg _)]
      rw [hlint, ENNReal.toReal_ofReal (integral_nonneg fun t ↦ NNReal.coe_nonneg _)]
      rw [show (wρ : Measure ℝ) = ρ.withDensity (fun t ↦ ENNReal.ofReal (t ^ (2 * p))) from rfl]
      rw [integral_withDensity_eq_integral_toReal_smul
        (f := fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * p)))
        (measurable_id.pow_const (2 * p)).ennreal_ofReal
        (Filter.Eventually.of_forall fun t ↦ ENNReal.ofReal_lt_top) (fun t ↦ (f t : ℝ))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal ((even_two_mul p).pow_nonneg t), smul_eq_mul, mul_comm]
    rw [← NNReal.tendsto_coe]
    have hfun : (fun k ↦ (FiniteMeasure.testAgainstNN (wν k) f : ℝ)) =
        fun k ↦ ∫ t : ℝ, (f t : ℝ) * t ^ (2 * p) ∂(ν k) := funext fun k ↦ heq (ν k) (hν_fin k)
    rw [hfun, heq μ hμ_fin]
    exact hlim
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 h0
  have hr2 : 0 < r / 2 := half_pos hr_pos
  have hr2_pow_pos : 0 < (r / 2) ^ (2 * p) := pow_pos hr2 (2 * p)
  let gInv : ℝ → ℝ := fun t ↦ (max (t ^ (2 * p)) ((r / 2) ^ (2 * p)))⁻¹
  have hgInv_cont : Continuous gInv := by
    refine Continuous.inv₀ (continuous_id.pow (2 * p) |>.max continuous_const) fun t ↦ ?_
    exact ne_of_gt (lt_of_lt_of_le hr2_pow_pos (le_max_right _ _))
  have hgInv_bdd : ∀ t : ℝ, 0 ≤ gInv t ∧ gInv t ≤ ((r / 2) ^ (2 * p))⁻¹ := fun t ↦ by
    refine ⟨inv_nonneg.mpr (le_trans hr2_pow_pos.le (le_max_right _ _)), ?_⟩
    exact inv_anti₀ hr2_pow_pos (le_max_right _ _)
  let gInvBCF : BoundedContinuousFunction ℝ ℝ≥0 :=
    { toFun := fun t ↦ ⟨gInv t, (hgInv_bdd t).1⟩
      continuous_toFun := Continuous.subtype_mk hgInv_cont fun t ↦ (hgInv_bdd t).1
      map_bounded' := ⟨((r / 2) ^ (2 * p))⁻¹, fun x y ↦ by
        change |gInv x - gInv y| ≤ ((r / 2) ^ (2 * p))⁻¹
        rw [abs_le]
        exact ⟨by linarith [(hgInv_bdd x).1, (hgInv_bdd y).2],
          by linarith [(hgInv_bdd x).2, (hgInv_bdd y).1]⟩⟩ }
  let uν : ℕ → FiniteMeasure ℝ := fun k ↦
    ⟨(wν k : Measure ℝ).withDensity (fun t ↦ (gInvBCF t : ℝ≥0∞)),
      ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        refine lt_of_le_of_lt
          (lintegral_mono fun t ↦ ENNReal.coe_le_coe.mpr
            (show gInvBCF t ≤ ⟨((r / 2) ^ (2 * p))⁻¹, inv_nonneg.mpr hr2_pow_pos.le⟩ from
              Subtype.mk_le_mk.mpr (hgInv_bdd t).2)) ?_
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top (wν k : Measure ℝ) univ)⟩⟩
  let uμ : FiniteMeasure ℝ :=
    ⟨(wμ : Measure ℝ).withDensity (fun t ↦ (gInvBCF t : ℝ≥0∞)),
      ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        refine lt_of_le_of_lt
          (lintegral_mono fun t ↦ ENNReal.coe_le_coe.mpr
            (show gInvBCF t ≤ ⟨((r / 2) ^ (2 * p))⁻¹, inv_nonneg.mpr hr2_pow_pos.le⟩ from
              Subtype.mk_le_mk.mpr (hgInv_bdd t).2)) ?_
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top (wμ : Measure ℝ) univ)⟩⟩
  have hu_tendsto : Tendsto uν atTop (𝓝 uμ) := by
    rw [FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto]
    intro f
    have hprod_tendsto :=
      (FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp hw_tendsto) (f * gInvBCF)
    have hu_eq : ∀ (m : FiniteMeasure ℝ),
        FiniteMeasure.testAgainstNN
          (⟨(m : Measure ℝ).withDensity (fun t ↦ (gInvBCF t : ℝ≥0∞)),
            ⟨by
              rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
              refine lt_of_le_of_lt
                (lintegral_mono fun t ↦ ENNReal.coe_le_coe.mpr
                  (show gInvBCF t ≤ ⟨((r / 2) ^ (2 * p))⁻¹, inv_nonneg.mpr hr2_pow_pos.le⟩ from
                    Subtype.mk_le_mk.mpr (hgInv_bdd t).2)) ?_
              rw [lintegral_const]
              exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top (m : Measure ℝ) univ)⟩⟩ :
            FiniteMeasure ℝ) f = FiniteMeasure.testAgainstNN m (f * gInvBCF) := by
      intro m
      apply NNReal.coe_injective
      change (∫⁻ t, (f t : ℝ≥0∞) ∂((m : Measure ℝ).withDensity
          fun t ↦ (gInvBCF t : ℝ≥0∞))).toReal =
        (∫⁻ t, ((f * gInvBCF) t : ℝ≥0∞) ∂(m : Measure ℝ)).toReal
      congr 1
      rw [lintegral_withDensity_eq_lintegral_mul₀
        (gInvBCF.measurable_coe_ennreal_comp.aemeasurable)
        (f.measurable_coe_ennreal_comp.aemeasurable)]
      refine lintegral_congr fun t ↦ ?_
      change (gInvBCF t : ℝ≥0∞) * (f t : ℝ≥0∞) = ((f t * gInvBCF t : ℝ≥0) : ℝ≥0∞)
      rw [ENNReal.coe_mul, mul_comm]
    have hfun : (fun k ↦ FiniteMeasure.testAgainstNN (uν k) f) =
        fun k ↦ FiniteMeasure.testAgainstNN (wν k) (f * gInvBCF) :=
      funext fun k ↦ hu_eq (wν k)
    rw [hfun, hu_eq wμ]
    exact hprod_tendsto
  have hu_B_eq : ∀ (ρ : Measure ℝ),
      ((ρ.withDensity fun t ↦ ENNReal.ofReal (t ^ (2 * p))).withDensity
        fun t ↦ (gInvBCF t : ℝ≥0∞)) B = ρ B := by
    intro ρ
    rw [withDensity_apply _ hB, ← lintegral_indicator hB,
      lintegral_withDensity_eq_lintegral_mul₀
        (f := fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * p)))
        (measurable_id.pow_const (2 * p)).ennreal_ofReal.aemeasurable
        (gInvBCF.measurable_coe_ennreal_comp.indicator hB).aemeasurable]
    have hind : ∀ t : ℝ,
        ((fun x ↦ ENNReal.ofReal (x ^ (2 * p))) * B.indicator (fun x ↦ (gInvBCF x : ℝ≥0∞))) t =
          B.indicator 1 t := by
      intro t
      dsimp only [Pi.mul_apply]
      by_cases htB : t ∈ B
      · rw [Set.indicator_of_mem htB, Set.indicator_of_mem htB, Pi.one_apply]
        have ht_cl : t ∈ closure B := subset_closure htB
        have hdist : r ≤ |t| := by
          by_contra hlt
          push Not at hlt
          have hball : t ∈ Metric.ball (0 : ℝ) r := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hlt
          exact hr_sub hball ht_cl
        have hpow_ge : (r / 2) ^ (2 * p) ≤ t ^ (2 * p) := by
          have hr_le : r / 2 ≤ |t| := by linarith
          have hev : t ^ (2 * p) = |t| ^ (2 * p) := ((even_two_mul p).pow_abs t).symm
          rw [hev]
          exact pow_le_pow_left₀ hr2.le hr_le (2 * p)
        have hpos_tp : 0 < t ^ (2 * p) := lt_of_lt_of_le hr2_pow_pos hpow_ge
        have hg_eq : (gInvBCF t : ℝ≥0∞) = ENNReal.ofReal ((t ^ (2 * p))⁻¹) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          congr 1
          change (max (t ^ (2 * p)) ((r / 2) ^ (2 * p)))⁻¹ = (t ^ (2 * p))⁻¹
          rw [max_eq_left hpow_ge]
        rw [hg_eq, ← ENNReal.ofReal_mul hpos_tp.le, mul_inv_cancel₀ hpos_tp.ne',
          ENNReal.ofReal_one]
      · rw [Set.indicator_of_notMem htB, Set.indicator_of_notMem htB, mul_zero]
    simp_rw [hind]
    rw [lintegral_indicator_one hB]
  have huμ_fr : (uμ : Measure ℝ) (frontier B) = 0 := by
    have hfr_m : MeasurableSet (frontier B) := isClosed_frontier.measurableSet
    change ((μ.withDensity fun t ↦ ENNReal.ofReal (t ^ (2 * p))).withDensity
      fun t ↦ (gInvBCF t : ℝ≥0∞)) (frontier B) = 0
    rw [withDensity_apply _ hfr_m, ← lintegral_indicator hfr_m,
      lintegral_withDensity_eq_lintegral_mul₀
        (f := fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * p)))
        (measurable_id.pow_const (2 * p)).ennreal_ofReal.aemeasurable
        (gInvBCF.measurable_coe_ennreal_comp.indicator hfr_m).aemeasurable]
    have hfr_eq : (frontier B).indicator
        (fun x ↦ ENNReal.ofReal (x ^ (2 * p)) * (gInvBCF x : ℝ≥0∞)) =
        ((fun x ↦ ENNReal.ofReal (x ^ (2 * p))) *
          (frontier B).indicator (fun x ↦ (gInvBCF x : ℝ≥0∞))) := by
      funext x
      dsimp only [Pi.mul_apply]
      by_cases hx : x ∈ frontier B
      · simp [hx]
      · simp [hx]
    rw [← hfr_eq, lintegral_indicator hfr_m, Measure.restrict_eq_zero.mpr hfr,
      lintegral_zero_measure]
  have hport := FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto hu_tendsto huμ_fr
  have hμB_ne_top : μ B ≠ ⊤ := by
    rw [← hu_B_eq μ]
    exact measure_ne_top (uμ : Measure ℝ) B
  refine ⟨hμB_ne_top, ?_⟩
  have hport_real : Tendsto (fun k ↦ ((uν k : Measure ℝ) B).toReal) atTop
      (𝓝 (((uμ : Measure ℝ) B).toReal)) :=
    (ENNReal.tendsto_toReal (measure_ne_top (uμ : Measure ℝ) B)).comp hport
  have hfun_real : (fun k ↦ ((uν k : Measure ℝ) B).toReal) = fun k ↦ (ν k B).toReal :=
    funext fun k ↦ by
      change (((ν k).withDensity fun t ↦ ENNReal.ofReal (t ^ (2 * p))).withDensity
        (fun t ↦ (gInvBCF t : ℝ≥0∞)) B).toReal = (ν k B).toReal
      rw [hu_B_eq]
  rw [hfun_real, show ((uμ : Measure ℝ) B).toReal = (μ B).toReal by
    change ((μ.withDensity fun t ↦ ENNReal.ofReal (t ^ (2 * p))).withDensity
      (fun t ↦ (gInvBCF t : ℝ≥0∞)) B).toReal = (μ B).toReal
    rw [hu_B_eq]] at hport_real
  exact hport_real

/-- Convergence of moments of order `m ≥ 2` for Borel measures supported on `[-1, 1]` implies
convergence on every measurable continuity set `B` with `0 ∉ closure B`. -/
theorem tendsto_measure_of_tendsto_moments_ge_two
    {ν : ℕ → Measure ℝ} {μ : Measure ℝ}
    (hν_supp : ∀ k, ν k (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hμ_supp : μ (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hν_fin : ∀ k, ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂(ν k) < ∞)
    (hμ_fin : ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂μ < ∞)
    (hmom : ∀ m : ℕ, 2 ≤ m →
      Tendsto (fun k ↦ ∫ t : ℝ, t ^ m ∂(ν k)) atTop (𝓝 (∫ t : ℝ, t ^ m ∂μ)))
    {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfr : μ (frontier B) = 0) :
    μ B ≠ ⊤ ∧ Tendsto (fun k ↦ (ν k B).toReal) atTop (𝓝 (μ B).toReal) :=
  tendsto_measure_of_tendsto_moments_ge_two_mul 1 hν_supp hμ_supp hν_fin hμ_fin hmom hB h0 hfr

/-- Convergence of moments of order `m ≥ 4` for Borel measures supported on `[-1, 1]` implies
convergence on every measurable continuity set `B` with `0 ∉ closure B`. -/
theorem tendsto_measure_of_tendsto_moments_ge_four
    {ν : ℕ → Measure ℝ} {μ : Measure ℝ}
    (hν_supp : ∀ k, ν k (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hμ_supp : μ (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hν_fin : ∀ k, ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 4) ∂(ν k) < ∞)
    (hμ_fin : ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 4) ∂μ < ∞)
    (hmom : ∀ m : ℕ, 4 ≤ m →
      Tendsto (fun k ↦ ∫ t : ℝ, t ^ m ∂(ν k)) atTop (𝓝 (∫ t : ℝ, t ^ m ∂μ)))
    {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfr : μ (frontier B) = 0) :
    μ B ≠ ⊤ ∧ Tendsto (fun k ↦ (ν k B).toReal) atTop (𝓝 (μ B).toReal) :=
  tendsto_measure_of_tendsto_moments_ge_two_mul 2 hν_supp hμ_supp hν_fin hμ_fin hmom hB h0 hfr

/-- If two Borel measures `ν, μ : Measure ℝ` with finite second moments have identical moments
of all orders `m ≥ 2`, and `μ` has finite moments of order `m ≥ 2` satisfying Carleman-type
even moment growth `∫ t^{2(n+1)} ∂μ ≤ C * R^{2n} * (2n)!`, then their `t^2`-weighted finite
measures are equal on all of `ℝ`. -/
theorem eq_withDensity_sq_of_eq_moments_ge_two {ν μ : Measure ℝ}
    (hν_fin : ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂ν < ∞)
    (hμ_fin : ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂μ < ∞)
    (hμ_int : ∀ m : ℕ, 2 ≤ m → Integrable (fun t : ℝ ↦ t ^ m) μ)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hμ_bd : ∀ n : ℕ,
      ∫ t : ℝ, t ^ (2 * (n + 1)) ∂μ ≤ C * R ^ (2 * n) * ((2 * n).factorial : ℝ))
    (hmom : ∀ m : ℕ, 2 ≤ m → ∫ t : ℝ, t ^ m ∂ν = ∫ t : ℝ, t ^ m ∂μ) :
    ν.withDensity (fun t ↦ ENNReal.ofReal (t ^ 2)) =
      μ.withDensity (fun t ↦ ENNReal.ofReal (t ^ 2)) := by
  have hν_sq_int : Integrable (fun t : ℝ ↦ t ^ 2) ν := by
    refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
    change ∫⁻ t : ℝ, ‖t ^ 2‖ₑ ∂ν < ∞
    have heq : (fun t : ℝ ↦ ‖t ^ 2‖ₑ) = fun t : ℝ ↦ ENNReal.ofReal (t ^ 2) := funext fun t ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg t)]
    rwa [heq]
  by_cases hM2 : ∫ t : ℝ, t ^ 2 ∂μ = 0
  · have hμ_ae : (fun t : ℝ ↦ t ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun t ↦ sq_nonneg t) (hμ_int 2 le_rfl)).mp hM2
    have hν_ae : (fun t : ℝ ↦ t ^ 2) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun t ↦ sq_nonneg t) hν_sq_int).mp
        ((hmom 2 le_rfl).trans hM2)
    have hwd_zero : ∀ ρ : Measure ℝ, (fun t : ℝ ↦ t ^ 2) =ᵐ[ρ] 0 →
        ρ.withDensity (fun t ↦ ENNReal.ofReal (t ^ 2)) = 0 := fun ρ hρ ↦ by
      refine (withDensity_eq_zero_iff
        (measurable_id.pow_const 2).ennreal_ofReal.aemeasurable).mpr ?_
      filter_upwards [hρ] with t ht
      simp [ht]
    rw [hwd_zero ν hν_ae, hwd_zero μ hμ_ae]
  · have hμ_even_pos : ∀ n : ℕ, 0 < ∫ t : ℝ, t ^ (2 * (n + 1)) ∂μ := by
      intro n
      have hnn : 0 ≤ ∫ t : ℝ, t ^ (2 * (n + 1)) ∂μ :=
        integral_nonneg fun t ↦ (even_two_mul (n + 1)).pow_nonneg t
      refine lt_of_le_of_ne' hnn fun hzero ↦ hM2 ?_
      have hae_pow : (fun t : ℝ ↦ t ^ (2 * (n + 1))) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun t ↦ (even_two_mul (n + 1)).pow_nonneg t)
          (hμ_int (2 * (n + 1)) (by omega))).mp hzero
      have hae_sq : (fun t : ℝ ↦ t ^ 2) =ᵐ[μ] 0 := by
        filter_upwards [hae_pow] with t ht
        have ht0 : t = 0 := eq_zero_of_pow_eq_zero ht
        simp [ht0]
      exact integral_eq_zero_of_ae hae_sq
    have hν_even_int : ∀ n : ℕ, Integrable (fun t : ℝ ↦ t ^ (2 * (n + 1))) ν := by
      intro n
      have hne : ∫ t : ℝ, t ^ (2 * (n + 1)) ∂ν ≠ 0 := by
        rw [hmom (2 * (n + 1)) (by omega)]
        exact (hμ_even_pos n).ne'
      by_contra hnot
      exact hne (integral_undef hnot)
    have hν_int : ∀ m : ℕ, 2 ≤ m → Integrable (fun t : ℝ ↦ t ^ m) ν := by
      intro m hm
      refine Integrable.mono' (hν_sq_int.add (hν_even_int m))
        (measurable_id.pow_const m).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow]
      have hpow_sq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      have hpow_2m : t ^ (2 * (m + 1)) = |t| ^ (2 * (m + 1)) :=
        ((even_two_mul (m + 1)).pow_abs t).symm
      by_cases ht1 : |t| ≤ 1
      · have hle : |t| ^ m ≤ t ^ 2 := by
          rw [hpow_sq]
          exact pow_le_pow_of_le_one (abs_nonneg t) ht1 hm
        exact hle.trans (le_add_of_nonneg_right ((even_two_mul (m + 1)).pow_nonneg t))
      · have h1 : 1 ≤ |t| := (not_le.mp ht1).le
        have hle : |t| ^ m ≤ t ^ (2 * (m + 1)) := by
          rw [hpow_2m]
          exact pow_le_pow_right₀ h1 (by omega)
        exact hle.trans (le_add_of_nonneg_left (sq_nonneg t))
    let s : ℕ → ℝ := fun n ↦ ∫ t : ℝ, t ^ (n + 2) ∂μ
    have hw_rep : ∀ ρ : Measure ℝ,
        ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂ρ < ∞ →
        (∀ m : ℕ, 2 ≤ m → Integrable (fun t : ℝ ↦ t ^ m) ρ) →
        (∀ m : ℕ, 2 ≤ m → ∫ t : ℝ, t ^ m ∂ρ = s (m - 2)) →
        MeasureTheory.RepresentsHamburgerMoment
          (ρ.withDensity fun t ↦ ENNReal.ofReal (t ^ 2)) s := by
      intro ρ hfin hρ_int hρ_mom
      have hfSq : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ 2)) :=
        (measurable_id.pow_const 2).ennreal_ofReal
      refine MeasureTheory.representsHamburgerMoment_iff.mpr
        ⟨⟨by simpa [withDensity_apply _ MeasurableSet.univ] using hfin⟩, fun n ↦ ⟨?_, ?_⟩⟩
      · rw [integrable_withDensity_iff hfSq
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        have heq : (fun t : ℝ ↦ t ^ n * (ENNReal.ofReal (t ^ 2)).toReal) =
            fun t : ℝ ↦ t ^ (n + 2) := funext fun t ↦ by
          rw [ENNReal.toReal_ofReal (sq_nonneg t), ← pow_add]
        rw [heq]
        exact hρ_int (n + 2) (by omega)
      · rw [integral_withDensity_eq_integral_toReal_smul hfSq
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        have heq : (fun t : ℝ ↦ (ENNReal.ofReal (t ^ 2)).toReal • t ^ n) =
            fun t : ℝ ↦ t ^ (n + 2) := funext fun t ↦ by
          rw [ENNReal.toReal_ofReal (sq_nonneg t), smul_eq_mul, mul_comm, ← pow_add]
        rw [heq]
        simpa only [Nat.add_sub_cancel] using hρ_mom (n + 2) (by omega)
    have hwν := hw_rep ν hν_fin hν_int fun m hm ↦ by
      rw [hmom m hm]
      simp [s, Nat.sub_add_cancel hm]
    have hwμ := hw_rep μ hμ_fin hμ_int fun m hm ↦ by
      simp [s, Nat.sub_add_cancel hm]
    have hs_bd : ∀ n : ℕ, s (2 * n) ≤ C * R ^ (2 * n) * ((2 * n).factorial : ℝ) := fun n ↦ by
      simpa only [s, show 2 * n + 2 = 2 * (n + 1) by omega] using hμ_bd n
    exact MeasureTheory.eq_of_representsHamburgerMoment_of_even_moment_le hwν hwμ hC hR hs_bd

/-- Two Borel measures `ν, μ : Measure ℝ` with finite second moments and identical moments of all
orders `m ≥ 2` (with Carleman-type even moment growth on `μ`) agree on every measurable set `B`
avoiding `0`. -/
theorem eq_on_notMem_zero_of_eq_moments_ge_two {ν μ : Measure ℝ}
    (hν_fin : ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂ν < ∞)
    (hμ_fin : ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂μ < ∞)
    (hμ_int : ∀ m : ℕ, 2 ≤ m → Integrable (fun t : ℝ ↦ t ^ m) μ)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hμ_bd : ∀ n : ℕ,
      ∫ t : ℝ, t ^ (2 * (n + 1)) ∂μ ≤ C * R ^ (2 * n) * ((2 * n).factorial : ℝ))
    (hmom : ∀ m : ℕ, 2 ≤ m → ∫ t : ℝ, t ^ m ∂ν = ∫ t : ℝ, t ^ m ∂μ)
    {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ B) :
    ν B = μ B := by
  let invSq : ℝ → ℝ≥0∞ := fun t ↦ if t = 0 then 0 else ENNReal.ofReal ((t ^ 2)⁻¹)
  have hinv_m : Measurable invSq :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      ((measurable_inv.comp (measurable_id.pow_const 2)).ennreal_ofReal)
  have hrec : ∀ ρ : Measure ℝ,
      ((ρ.withDensity (fun t ↦ ENNReal.ofReal (t ^ 2))).withDensity invSq) B = ρ B := by
    intro ρ
    rw [withDensity_apply _ hB, ← lintegral_indicator hB,
      lintegral_withDensity_eq_lintegral_mul₀
        (f := fun t : ℝ ↦ ENNReal.ofReal (t ^ 2))
        (measurable_id.pow_const 2).ennreal_ofReal.aemeasurable
        (hinv_m.indicator hB).aemeasurable]
    have hind : ∀ t : ℝ,
        ((fun x ↦ ENNReal.ofReal (x ^ 2)) * B.indicator invSq) t = B.indicator 1 t := by
      intro t
      dsimp only [Pi.mul_apply]
      by_cases htB : t ∈ B
      · have ht0 : t ≠ 0 := fun ht ↦ h0 (ht ▸ htB)
        have hpos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
        rw [Set.indicator_of_mem htB, Set.indicator_of_mem htB, Pi.one_apply]
        simp only [invSq, ht0, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (sq_nonneg t), mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]
      · rw [Set.indicator_of_notMem htB, Set.indicator_of_notMem htB, mul_zero]
    simp_rw [hind]
    rw [lintegral_indicator_one hB]
  rw [← hrec ν, ← hrec μ,
    eq_withDensity_sq_of_eq_moments_ge_two hν_fin hμ_fin hμ_int hC hR hμ_bd hmom]

/-- Two Borel measures `ν, μ : Measure ℝ` with finite second moments and identical moments of all
orders `m ≥ 2` (with Carleman-type even moment growth on `μ`) agree on `ℝ \ {0}`. -/
theorem restrict_compl_zero_eq_of_eq_moments_ge_two {ν μ : Measure ℝ}
    (hν_fin : ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂ν < ∞)
    (hμ_fin : ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂μ < ∞)
    (hμ_int : ∀ m : ℕ, 2 ≤ m → Integrable (fun t : ℝ ↦ t ^ m) μ)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hμ_bd : ∀ n : ℕ,
      ∫ t : ℝ, t ^ (2 * (n + 1)) ∂μ ≤ C * R ^ (2 * n) * ((2 * n).factorial : ℝ))
    (hmom : ∀ m : ℕ, 2 ≤ m → ∫ t : ℝ, t ^ m ∂ν = ∫ t : ℝ, t ^ m ∂μ) :
    ν.restrict ({0} : Set ℝ)ᶜ = μ.restrict ({0} : Set ℝ)ᶜ := by
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  exact eq_on_notMem_zero_of_eq_moments_ge_two hν_fin hμ_fin hμ_int hC hR hμ_bd hmom
    (hB.inter (measurableSet_singleton 0).compl) (fun h ↦ h.2 rfl)

/-- Repaired Lemma 1 (Appendix A.1, `lemma:moment_problem_mu`): for any valid connectivity
function `F` on `𝕋^d`, any Borel measure `ν : Measure ℝ` with finite second moment whose moments of
order `m ≥ 2` agree with `μ_F = ∑_k δ_{\widehat{F}(k)}` equals `μ_F` on the `t^2`-weighted finite
measure, on `{0}ᶜ`, and on every measurable set `B` avoiding `0` (proved globally on `ℝ` via
Hamburger Carleman determinacy and `carleman_bound_single_fourier`, avoiding the unrepairable
mass-at-zero ambiguity of `F ≡ 0`). -/
theorem fourierSpectralMeasure_unique_off_zero {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) {ν : Measure ℝ}
    (hν_fin : ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂ν < ∞)
    (hmom : ∀ m : ℕ, 2 ≤ m →
      ∫ t : ℝ, t ^ m ∂ν = ∫ t : ℝ, t ^ m ∂(fourierSpectralMeasure F)) :
    ν.withDensity (fun t ↦ ENNReal.ofReal (t ^ 2)) =
        (fourierSpectralMeasure F).withDensity (fun t ↦ ENNReal.ofReal (t ^ 2)) ∧
      ν.restrict ({0} : Set ℝ)ᶜ = (fourierSpectralMeasure F).restrict ({0} : Set ℝ)ᶜ ∧
      ∀ {B : Set ℝ}, MeasurableSet B → (0 : ℝ) ∉ B → ν B = fourierSpectralMeasure F B := by
  have hμ_int : ∀ m : ℕ, 2 ≤ m → Integrable (fun t : ℝ ↦ t ^ m) (fourierSpectralMeasure F) :=
    fun m hm ↦ fourierSpectralMeasure_integrable_pow hm hF
  have hμ_bd : ∀ n : ℕ,
      ∫ t : ℝ, t ^ (2 * (n + 1)) ∂(fourierSpectralMeasure F) ≤
        1 * (1 : ℝ) ^ (2 * n) * ((2 * n).factorial : ℝ) := fun n ↦ by
    rw [integral_fourierSpectralMeasure_pow (by omega : 2 ≤ 2 * (n + 1)) hF]
    have hcar := (carleman_bound_single_fourier hF (by omega : 1 ≤ n + 1)).2.1
    have hfact : (1 : ℝ) ≤ ((2 * n).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (2 * n))
    simpa only [one_mul, one_pow] using hcar.trans hfact
  exact
    ⟨eq_withDensity_sq_of_eq_moments_ge_two hν_fin (fourierSpectralMeasure_lintegral_sq_lt_top hF)
        hμ_int zero_le_one zero_lt_one hμ_bd hmom,
      restrict_compl_zero_eq_of_eq_moments_ge_two hν_fin
        (fourierSpectralMeasure_lintegral_sq_lt_top hF) hμ_int zero_le_one zero_lt_one hμ_bd hmom,
      fun hB h0 ↦ eq_on_notMem_zero_of_eq_moments_ge_two hν_fin
        (fourierSpectralMeasure_lintegral_sq_lt_top hF) hμ_int zero_le_one zero_lt_one hμ_bd
        hmom hB h0⟩

/-! ### Moments and Support of Empirical and Limiting Spectral Measures -/

private lemma trace_pow_eq_sum_eigenvalues_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (m : ℕ) :
    Matrix.trace (A ^ m) = ∑ i : Fin n, (hA.eigenvalues i) ^ m := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hA.eigenvalues
  have hspec : A = U * D * star U := by
    simpa [U, D] using hA.spectral_theorem
  have hunit : star U * U = 1 := by
    simp [U]
  have hpow : ∀ r : ℕ, A ^ r = U * (D ^ r) * star U := by
    intro r
    induction r with
    | zero =>
        simp only [pow_zero, mul_one]
        simp [U]
    | succ r ih =>
        calc A ^ (r + 1) = A ^ r * A := pow_succ A r
          _ = (U * D ^ r * star U) * (U * D * star U) := by rw [ih, ← hspec]
          _ = U * D ^ r * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
          _ = U * (D ^ r * D) * star U := by
              rw [hunit, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
          _ = U * D ^ (r + 1) * star U := by rw [← pow_succ]
  rw [hpow m, Matrix.trace_mul_cycle, hunit, Matrix.one_mul]
  simp [D, Matrix.diagonal_pow, Matrix.trace]

/-- The `m`-th moment of the empirical spectral measure `μ_n` equals `Tr(A^m) / n^m`. -/
theorem integral_empiricalSpectralMeasure_pow {n m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    ∫ t : ℝ, t ^ m ∂(empiricalSpectralMeasure A hA) = Matrix.trace (A ^ m) / (n : ℝ) ^ m := by
  have hm0 : m ≠ 0 := by omega
  rw [empiricalSpectralMeasure_def, ← Measure.sum_fintype]
  have hint : Integrable (fun t : ℝ ↦ t ^ m)
      (Measure.sum fun i : Fin n ↦ Measure.dirac (hA.eigenvalues i / (n : ℝ))) :=
    integrable_sum_measure (fun i ↦ integrable_dirac (by simp)) (Summable.of_finite)
  rw [integral_sum_measure hint, tsum_fintype]
  simp_rw [integral_dirac, div_pow, ← Finset.sum_div, trace_pow_eq_sum_eigenvalues_pow A hA m]

private lemma abs_eigenvalue_div_le_one {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA_adj : A.IsAdjMatrix) (hA : A.IsHermitian)
    (i : Fin n) :
    |hA.eigenvalues i / (n : ℝ)| ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
  let v : EuclideanSpace ℝ (Fin n) := hA.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hv_ne : v ≠ 0 := by intro h; rw [h, norm_zero] at hv_norm; norm_num at hv_norm
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n ↦ |v.ofLp j|)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hv_pos : 0 < |v.ofLp j₀| := by
    by_contra hle
    push Not at hle
    have hv0 : v = 0 := by
      ext j
      have hj := hj₀ j (Finset.mem_univ j)
      have habs0 : |v.ofLp j| = 0 := le_antisymm (hj.trans hle) (abs_nonneg _)
      exact abs_eq_zero.mp habs0
    exact hv_ne hv0
  have hmul : Matrix.mulVec A v.ofLp = hA.eigenvalues i • v.ofLp := hA.mulVec_eigenvectorBasis i
  have hcoord : Matrix.mulVec A v.ofLp j₀ = hA.eigenvalues i * v.ofLp j₀ := congrFun hmul j₀
  have hle_sum : |hA.eigenvalues i| * |v.ofLp j₀| ≤ (n : ℝ) * |v.ofLp j₀| := by
    rw [← abs_mul, ← hcoord, Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Fin n, |A j₀ k * v.ofLp k|
        ≤ ∑ _ : Fin n, |v.ofLp j₀| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          have hA_le : |A j₀ k| ≤ 1 := by
            rcases hA_adj.zero_or_one j₀ k with h0 | h1
            · simp [h0]
            · simp [h1]
          simpa only [one_mul] using
            mul_le_mul hA_le (hj₀ k (Finset.mem_univ k)) (abs_nonneg _) zero_le_one
      _ = (n : ℝ) * |v.ofLp j₀| := by simp
  exact le_of_mul_le_mul_right hle_sum hv_pos

/-- Support and fourth-moment finiteness property for spectral measures. -/
theorem empiricalSpectralMeasure_compl_Icc_eq_zero {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA_adj : A.IsAdjMatrix) (hA : A.IsHermitian) :
    empiricalSpectralMeasure A hA (Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [empiricalSpectralMeasure_apply A hA measurableSet_Icc.compl]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem]
  rw [Set.notMem_compl_iff, Set.mem_Icc]
  exact abs_le.mp (abs_eigenvalue_div_le_one hn hA_adj hA i)

/-- Support and fourth-moment finiteness property for spectral measures. -/
theorem empiricalSpectralMeasure_lintegral_pow_four_lt_top {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 4) ∂(empiricalSpectralMeasure A hA) < ∞ := by
  rw [empiricalSpectralMeasure_def, ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ ↦ by simp

/-- Support and fourth-moment finiteness property for spectral measures. -/
theorem limitingSpectralMeasure_compl_Icc_eq_zero {d : ℕ}
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut) :
    limitingSpectralMeasure FIn FOut (Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [limitingSpectralMeasure_apply FIn FOut measurableSet_Icc.compl, tsum_eq_zero_iff]
  intro k
  have h1 : |torusFourierCoeff FIn k| ≤ 1 := abs_torusFourierCoeff_le_one hIn k
  have h2 : |torusFourierCoeff FOut k| ≤ 1 := abs_torusFourierCoeff_le_one hOut k
  rw [abs_le] at h1 h2
  have hm1 : (torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2 ∉ (Icc (-1 : ℝ) 1)ᶜ := by
    rw [Set.notMem_compl_iff, Set.mem_Icc]
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hm2 : (torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2 ∉ (Icc (-1 : ℝ) 1)ᶜ := by
    rw [Set.notMem_compl_iff, Set.mem_Icc]
    exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  simp [Measure.dirac_apply' _ measurableSet_Icc.compl, hm1, hm2]

private lemma summable_limiting_atom_pow {d m : ℕ} (hm : 2 ≤ m)
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut) :
    Summable (fun k : Fin d → ℤ ↦
      |((torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2) ^ m| +
        |((torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2) ^ m|) := by
  have hs1 := summable_sq_torusFourierCoeff hIn
  have hs2 := summable_sq_torusFourierCoeff hOut
  refine ((hs1.add hs2).mul_left 2).of_nonneg_of_le
    (fun k ↦ by positivity) fun k ↦ ?_
  have h1 : |torusFourierCoeff FIn k| ≤ 1 := abs_torusFourierCoeff_le_one hIn k
  have h2 : |torusFourierCoeff FOut k| ≤ 1 := abs_torusFourierCoeff_le_one hOut k
  rw [abs_le] at h1 h2
  have ha_le1 : |(torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2| ≤ 1 :=
    abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hb_le1 : |(torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2| ≤ 1 :=
    abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have ha_pow : |((torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2) ^ m| ≤
      ((torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2) ^ 2 := by
    rw [abs_pow, ← sq_abs]
    exact pow_le_pow_of_le_one (abs_nonneg _) ha_le1 hm
  have hb_pow : |((torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2) ^ m| ≤
      ((torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2) ^ 2 := by
    rw [abs_pow, ← sq_abs]
    exact pow_le_pow_of_le_one (abs_nonneg _) hb_le1 hm
  nlinarith [sq_nonneg (torusFourierCoeff FIn k - torusFourierCoeff FOut k),
    sq_nonneg (torusFourierCoeff FIn k + torusFourierCoeff FOut k)]

/-- For `m ≥ 2`, the `m`-th moment of the limiting spectral measure `μ` equals the Fourier series
`∑' k, (((\widehat{F_in}(k) + \widehat{F_out}(k)) / 2)^m +
((\widehat{F_in}(k) - \widehat{F_out}(k)) / 2)^m)`. -/
theorem integral_limitingSpectralMeasure_pow {d m : ℕ} (hm : 2 ≤ m)
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut) :
    ∫ t : ℝ, t ^ m ∂(limitingSpectralMeasure FIn FOut) =
      ∑' k : Fin d → ℤ,
        (((torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2) ^ m +
          ((torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2) ^ m) := by
  rw [limitingSpectralMeasure_def]
  have hs := summable_limiting_atom_pow hm hIn hOut
  have hint : Integrable (fun t : ℝ ↦ t ^ m)
      (Measure.sum fun k : Fin d → ℤ ↦
        (Measure.dirac ((torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2) +
          Measure.dirac ((torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2))) := by
    refine integrable_sum_measure
      (fun k ↦ (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))) ?_
    refine hs.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [integral_sum_measure hint]
  refine tsum_congr fun k ↦ ?_
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]

/-- Support and fourth-moment finiteness property for spectral measures. -/
theorem limitingSpectralMeasure_lintegral_pow_four_lt_top {d : ℕ}
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut) :
    ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 4) ∂(limitingSpectralMeasure FIn FOut) < ∞ := by
  rw [limitingSpectralMeasure_def, lintegral_sum_measure]
  have hs := summable_limiting_atom_pow (m := 4) (by omega) hIn hOut
  have hlt : (∑' k : Fin d → ℤ,
      ENNReal.ofReal (|((torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2) ^ 4| +
        |((torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2) ^ 4|)) < ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs]
    exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (tsum_le_tsum fun k ↦ ?_) hlt
  simp only [lintegral_add_measure, lintegral_dirac]
  have h1 : (0 : ℝ) ≤
      ((torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2) ^ 4 := by positivity
  have h2 : (0 : ℝ) ≤
      ((torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2) ^ 4 := by positivity
  rw [← ENNReal.ofReal_add h1 h2, abs_of_nonneg h1, abs_of_nonneg h2]


end Papers.arxiv_2009_11353
