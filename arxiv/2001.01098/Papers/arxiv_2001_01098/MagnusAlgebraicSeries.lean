module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2001_01098.BakerSpectralAndCoeffs

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Pointwise Recursive Magnus Operators and Bivariate Taylor-Remainder Bounds

This module formalizes the pointwise algebraic core of Section 2.2 (`\label{sec:formal_expansion}`,
lines 1412–1560) of Kamm, Pagliarani, and Pascucci, *On the Stochastic Magnus Expansion and Its
Application to SPDEs* (`arXiv:2001.01098v5`):

1. **Pointwise nested-commutator operators and recursive algebraic coefficients**
   (`magnusSOpPt`, `magnusSigmaAlg`, `magnusQAlg`, `magnusMuAlg`): recursive definition of
   `S^{p₁, p₂, i}_s(M)`, exact equivalence with the multi-index tuple sum
   (`magnusSOpPt_eq_tuple_sum`), degree vanishing (`p₁ + p₂ < i`), and strict lower-order
   dependency of `σ^{a,b,j}`, `Q^{q₁,q₂,j}`, and `μ^{a,b}` on `(Y^{(j,k)})_{1 ≤ j + k < a + b}`.
2. **Bivariate homogeneous grouping and uniform Taylor-remainder estimates**
   (`summable_and_tsum_hom_of_summable_norm`,
   `exists_magnusAlg_taylor_remainder_bound_of_norm_le`, `exists_magnusAlg_taylor_remainder_bound`):
   homogeneous re-indexing of absolutely summable `ℕ × ℕ` series together with quantitative
   `O((|ε| + |δ|)^{N+1})` remainder bounds matching `magnusSigmaCoeff` and `magnusMuCoeff` up to
   total degree `N`, uniform over all coefficient families sharing the same majorant and
   spectral-norm bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace Set
open scoped Topology Matrix.Norms.L2Operator

/-! ### 1. Pointwise Recursive Magnus Operators and Algebraic Coefficients -/

section AlgebraicOperators

variable {d q : ℕ}

/-- Pointwise nested-commutator operator `S^{p₁, p₂, i}(M)` (`magnus_final.tex`, lines 1538–1560)
associated to a bivariate matrix family `Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ`. -/
def magnusSOpPt (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ
  | p₁, p₂, 0, M => if p₁ = 0 ∧ p₂ = 0 then M else 0
  | p₁, p₂, i + 1, M => ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ k₁ ∈ Finset.range (p₂ + 1),
      if j₁ + k₁ = 0 then 0 else adOp ℝ (Y j₁ k₁) (magnusSOpPt Y (p₁ - j₁) (p₂ - k₁) i M)

@[simp, grind =] theorem magnusSOpPt_zero (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (p₁ p₂ : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    magnusSOpPt Y p₁ p₂ 0 M = if p₁ = 0 ∧ p₂ = 0 then M else 0 := by rw [magnusSOpPt]

theorem magnusSOpPt_succ (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ) (p₁ p₂ i : ℕ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    magnusSOpPt Y p₁ p₂ (i + 1) M = ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ k₁ ∈ Finset.range (p₂ + 1),
      if j₁ + k₁ = 0 then 0 else adOp ℝ (Y j₁ k₁) (magnusSOpPt Y (p₁ - j₁) (p₂ - k₁) i M) :=
  by rw [magnusSOpPt]

@[simp, grind =]
theorem magnusSOpPt_zero_right (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ) (p₁ p₂ i : ℕ) :
    magnusSOpPt Y p₁ p₂ i 0 = 0 := by
  induction i generalizing p₁ p₂ with
  | zero => simp
  | succ i ih =>
    rw [magnusSOpPt_succ]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp [ih]

theorem magnusSOpPt_add_right (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ) (p₁ p₂ i : ℕ)
    (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ) :
    magnusSOpPt Y p₁ p₂ i (M₁ + M₂) = magnusSOpPt Y p₁ p₂ i M₁ + magnusSOpPt Y p₁ p₂ i M₂ := by
  induction i generalizing p₁ p₂ with
  | zero => simp only [magnusSOpPt_zero]; split_ifs <;> simp
  | succ i ih =>
    simp only [magnusSOpPt_succ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by split_ifs <;> simp [ih, map_add]

theorem magnusSOpPt_smul_right (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ) (p₁ p₂ i : ℕ) (c : ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    magnusSOpPt Y p₁ p₂ i (c • M) = c • magnusSOpPt Y p₁ p₂ i M := by
  induction i generalizing p₁ p₂ with
  | zero => simp only [magnusSOpPt_zero]; split_ifs <;> simp
  | succ i ih =>
    simp only [magnusSOpPt_succ, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by split_ifs <;> simp [ih, _root_.map_smul]

/-- `magnusSOpPt Y p₁ p₂ i M` vanishes whenever `p₁ + p₂ < i`. -/
theorem magnusSOpPt_eq_zero_of_lt (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ) {p₁ p₂ i : ℕ}
    (hlt : p₁ + p₂ < i) (M : Matrix (Fin d) (Fin d) ℝ) : magnusSOpPt Y p₁ p₂ i M = 0 := by
  induction i generalizing p₁ p₂ with
  | zero => omega
  | succ i ih =>
    rw [magnusSOpPt_succ]; refine Finset.sum_eq_zero fun j₁ hj₁ ↦ Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
    rw [Finset.mem_range] at hj₁ hk₁; split_ifs <;> [rfl; rw [ih (by omega), map_zero]]

/-- `magnusSOpPt Y p₁ p₂ i M` depends only on `Y j k` with `1 ≤ j + k ≤ p₁ + p₂`. -/
theorem magnusSOpPt_congr {Y₁ Y₂ : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ} {p₁ p₂ : ℕ} (i : ℕ)
    (M : Matrix (Fin d) (Fin d) ℝ)
    (hY : ∀ j k, 1 ≤ j + k → j + k ≤ p₁ + p₂ → Y₁ j k = Y₂ j k) :
    magnusSOpPt Y₁ p₁ p₂ i M = magnusSOpPt Y₂ p₁ p₂ i M := by
  induction i generalizing p₁ p₂ with
  | zero => rfl
  | succ i ih =>
    simp only [magnusSOpPt_succ]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [Finset.mem_range] at hj₁ hk₁
    split_ifs with h0
    · rfl
    · rw [hY j₁ k₁ (by omega) (by omega), ih fun j k hj1 hjk ↦ hY j k hj1 (by omega)]

/-- Equivalence between the recursive definition of `magnusSOpPt` and the multi-index tuple sum
(`magnus_final.tex`, lines 1546–1560) whenever `Y 0 0 = 0`. -/
theorem magnusSOpPt_eq_tuple_sum {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ} (hY0 : Y 0 0 = 0)
    (p₁ p₂ i : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    magnusSOpPt Y p₁ p₂ i M =
      ∑ u ∈ (Fintype.piFinset fun _ : Fin i ↦ Finset.range (p₁ + 1) ×ˢ Finset.range (p₂ + 1)).filter
          (fun u ↦ (∑ l : Fin i, (u l).1) = p₁ ∧ (∑ l : Fin i, (u l).2) = p₂),
        (List.ofFn fun l : Fin i ↦ adOp ℝ (Y (u l).1 (u l).2)).foldr (fun L X ↦ L X) M := by
  induction i generalizing p₁ p₂ with
  | zero =>
    rw [magnusSOpPt_zero]
    have huniq : (Fintype.piFinset fun _ : Fin 0 ↦
        Finset.range (p₁ + 1) ×ˢ Finset.range (p₂ + 1)) = {Fin.elim0} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Fintype.mem_piFinset.mpr fun l ↦ l.elim0, fun u _ ↦ Subsingleton.elim u Fin.elim0⟩
    rw [huniq, Finset.filter_singleton]
    by_cases hp : p₁ = 0 ∧ p₂ = 0
    · rcases hp with ⟨rfl, rfl⟩; simp
    · simp [hp, show ¬ ((0 = p₁) ∧ (0 = p₂)) from fun h ↦ hp ⟨h.1.symm, h.2.symm⟩]
  | succ i ih =>
    rw [magnusSOpPt_succ]
    have hterm : ∀ j₁ ∈ Finset.range (p₁ + 1), ∀ k₁ ∈ Finset.range (p₂ + 1),
        (if j₁ + k₁ = 0 then 0 else adOp ℝ (Y j₁ k₁) (magnusSOpPt Y (p₁ - j₁) (p₂ - k₁) i M)) =
          ∑ v ∈ (Fintype.piFinset fun _ : Fin i ↦
              Finset.range (p₁ + 1) ×ˢ Finset.range (p₂ + 1)).filter
              (fun v ↦ (∑ l : Fin i, (v l).1) = p₁ - j₁ ∧ (∑ l : Fin i, (v l).2) = p₂ - k₁),
            adOp ℝ (Y j₁ k₁) ((List.ofFn fun l : Fin i ↦ adOp ℝ (Y (v l).1 (v l).2)).foldr
              (fun L X ↦ L X) M) := by
      intro j₁ hj₁ k₁ hk₁; rw [Finset.mem_range] at hj₁ hk₁
      have hsub : (Fintype.piFinset fun _ : Fin i ↦
            Finset.range (p₁ - j₁ + 1) ×ˢ Finset.range (p₂ - k₁ + 1)).filter
            (fun v ↦ (∑ l : Fin i, (v l).1) = p₁ - j₁ ∧ (∑ l : Fin i, (v l).2) = p₂ - k₁) =
          (Fintype.piFinset fun _ : Fin i ↦
            Finset.range (p₁ + 1) ×ˢ Finset.range (p₂ + 1)).filter
            (fun v ↦ (∑ l : Fin i, (v l).1) = p₁ - j₁ ∧ (∑ l : Fin i, (v l).2) = p₂ - k₁) := by
        ext v
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product, Finset.mem_range]
        refine ⟨fun ⟨hv, hs⟩ ↦
            ⟨fun l ↦ ⟨by have := (hv l).1; omega, by have := (hv l).2; omega⟩, hs⟩,
          fun ⟨_, hs⟩ ↦ ⟨fun l ↦ ?_, hs⟩⟩
        have h1 := Finset.single_le_sum (f := fun m : Fin i ↦ (v m).1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ l)
        have h2 := Finset.single_le_sum (f := fun m : Fin i ↦ (v m).2) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ l)
        omega
      split_ifs with h0
      · have hjk : j₁ = 0 ∧ k₁ = 0 := ⟨by omega, by omega⟩; simp [hjk.1, hjk.2, hY0]
      · rw [ih (p₁ - j₁) (p₂ - k₁), map_sum, hsub]
    rw [Finset.sum_congr rfl fun j₁ hj₁ ↦ Finset.sum_congr rfl (hterm j₁ hj₁),
      ← Finset.sum_product', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x ↦ Fin.cons x.1 x.2) (fun u ↦ ⟨u 0, Fin.tail u⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨j₁, k₁⟩, v⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
        Fintype.mem_piFinset] at hx ⊢
      rcases hx with ⟨⟨hj₁, hk₁⟩, hv, hs₁, hs₂⟩
      refine ⟨fun l ↦ Fin.cases ⟨hj₁, hk₁⟩ hv l,
        by rw [Fin.sum_univ_succ]; simp [hs₁]; omega,
        by rw [Fin.sum_univ_succ]; simp [hs₂]; omega⟩
    · intro u hu
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product, Finset.mem_range,
        Finset.mem_sigma] at hu ⊢
      rcases hu with ⟨hu_mem, hs₁, hs₂⟩
      refine ⟨hu_mem 0, ⟨fun l ↦ hu_mem l.succ,
        by rw [Fin.sum_univ_succ] at hs₁; simp only [Fin.tail]; omega,
        by rw [Fin.sum_univ_succ] at hs₂; simp only [Fin.tail]; omega⟩⟩
    · rintro ⟨p, v⟩ _; ext <;> simp
    · intro u _; exact Fin.cons_self_tail u
    · rintro ⟨⟨j₁, k₁⟩, v⟩ _; rw [List.ofFn_succ]; simp

/-- Pointwise recursive diffusion coefficient `σ^{a, b, j}` (`\label{eq:sigma_general}`,
`magnus_final.tex`, line 1512), guarded by `a = 0` so `a - 1` never underflows in `ℕ`. -/
def magnusSigmaAlg (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (a b : ℕ) (j : Fin q) :
    Matrix (Fin d) (Fin d) ℝ :=
  if a = 0 then 0
  else ∑ i ∈ Finset.range (a + b),
    ((bernoulli i : ℝ) / (i.factorial : ℝ)) • magnusSOpPt Y (a - 1) b i (A_pt j)

theorem magnusSigmaAlg_def (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (a b : ℕ) (j : Fin q) :
    magnusSigmaAlg Y A_pt a b j = if a = 0 then 0
      else ∑ i ∈ Finset.range (a + b),
        ((bernoulli i : ℝ) / (i.factorial : ℝ)) • magnusSOpPt Y (a - 1) b i (A_pt j) := by
  unfold magnusSigmaAlg; rfl

@[simp, grind =]
theorem magnusSigmaAlg_zero_left (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (b : ℕ) (j : Fin q) :
    magnusSigmaAlg Y A_pt 0 b j = 0 := by simp [magnusSigmaAlg_def]

theorem magnusSigmaAlg_of_pos (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) {a : ℕ} (ha : 0 < a) (b : ℕ) (j : Fin q) :
    magnusSigmaAlg Y A_pt a b j = ∑ i ∈ Finset.range (a + b),
      ((bernoulli i : ℝ) / (i.factorial : ℝ)) • magnusSOpPt Y (a - 1) b i (A_pt j) := by
  rw [magnusSigmaAlg_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha.ne']

/-- Strict lower-order dependency of `magnusSigmaAlg`: `σ^{a,b,j}` depends only on `Y j' k'` with
`1 ≤ j' + k' < a + b`. -/
theorem magnusSigmaAlg_congr {Y₁ Y₂ : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ}
    (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (a b : ℕ) (j : Fin q)
    (hY : ∀ j' k', 1 ≤ j' + k' → j' + k' < a + b → Y₁ j' k' = Y₂ j' k') :
    magnusSigmaAlg Y₁ A_pt a b j = magnusSigmaAlg Y₂ A_pt a b j := by
  rw [magnusSigmaAlg_def, magnusSigmaAlg_def]; split_ifs
  · rfl
  · exact Finset.sum_congr rfl fun i _ ↦ congrArg _ <|
      magnusSOpPt_congr i (A_pt j) fun j' k' hj1 hjk ↦ hY j' k' hj1 (by omega)

/-- Pointwise quadratic Itô-correction coefficient `Q^{q₁, q₂, j}` (`magnus_final.tex`,
lines 1519–1531). -/
def magnusQAlg (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (q₁ q₂ : ℕ) (j : Fin q) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i₁ ∈ Finset.Icc 2 q₁, ∑ i₂ ∈ Finset.range (q₂ + 1),
    ∑ h₁ ∈ Finset.Icc 1 (i₁ - 1), ∑ h₂ ∈ Finset.range (i₂ + 1),
      ∑ p₁ ∈ Finset.range (q₁ - i₁ + 1), ∑ p₂ ∈ Finset.range (q₂ - i₂ + 1),
        ∑ m₁ ∈ Finset.range (p₁ + p₂ + 1), ∑ m₂ ∈ Finset.range (q₁ - i₁ - p₁ + q₂ - i₂ - p₂ + 1),
          (((1 / ((m₁ + 1).factorial : ℝ)) •
              magnusSOpPt Y p₁ p₂ m₁ (magnusSigmaAlg Y A_pt h₁ h₂ j)) *
            ((1 / ((m₂ + 1).factorial : ℝ)) • magnusSOpPt Y (q₁ - i₁ - p₁) (q₂ - i₂ - p₂) m₂
              (magnusSigmaAlg Y A_pt (i₁ - h₁) (i₂ - h₂) j)) +
            (1 / (((m₁ + m₂ + 2) * (m₁ + 1).factorial * m₂.factorial : ℕ) : ℝ)) •
              matComm (magnusSOpPt Y p₁ p₂ m₁ (magnusSigmaAlg Y A_pt (i₁ - h₁) (i₂ - h₂) j))
                (magnusSOpPt Y (q₁ - i₁ - p₁) (q₂ - i₂ - p₂) m₂ (magnusSigmaAlg Y A_pt h₁ h₂ j)))

theorem magnusQAlg_def (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (q₁ q₂ : ℕ) (j : Fin q) :
    magnusQAlg Y A_pt q₁ q₂ j =
      ∑ i₁ ∈ Finset.Icc 2 q₁, ∑ i₂ ∈ Finset.range (q₂ + 1),
        ∑ h₁ ∈ Finset.Icc 1 (i₁ - 1), ∑ h₂ ∈ Finset.range (i₂ + 1),
          ∑ p₁ ∈ Finset.range (q₁ - i₁ + 1), ∑ p₂ ∈ Finset.range (q₂ - i₂ + 1),
            ∑ m₁ ∈ Finset.range (p₁ + p₂ + 1),
              ∑ m₂ ∈ Finset.range (q₁ - i₁ - p₁ + q₂ - i₂ - p₂ + 1),
                (((1 / ((m₁ + 1).factorial : ℝ)) •
                    magnusSOpPt Y p₁ p₂ m₁ (magnusSigmaAlg Y A_pt h₁ h₂ j)) *
                  ((1 / ((m₂ + 1).factorial : ℝ)) • magnusSOpPt Y (q₁ - i₁ - p₁) (q₂ - i₂ - p₂) m₂
                    (magnusSigmaAlg Y A_pt (i₁ - h₁) (i₂ - h₂) j)) +
                  (1 / (((m₁ + m₂ + 2) * (m₁ + 1).factorial * m₂.factorial : ℕ) : ℝ)) •
                    matComm (magnusSOpPt Y p₁ p₂ m₁ (magnusSigmaAlg Y A_pt (i₁ - h₁) (i₂ - h₂) j))
                      (magnusSOpPt Y (q₁ - i₁ - p₁) (q₂ - i₂ - p₂) m₂
                        (magnusSigmaAlg Y A_pt h₁ h₂ j))) := by unfold magnusQAlg; rfl

/-- `magnusQAlg Y A_pt q₁ q₂ j` vanishes whenever `q₁ < 2`. -/
@[simp]
theorem magnusQAlg_eq_zero_of_lt_two (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) {q₁ : ℕ} (hq₁ : q₁ < 2) (q₂ : ℕ) (j : Fin q) :
    magnusQAlg Y A_pt q₁ q₂ j = 0 := by
  rw [magnusQAlg_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Strict lower-order dependency of `magnusQAlg`: `Q^{q₁,q₂,j}` depends only on `Y j' k'` with
`1 ≤ j' + k' ≤ q₁ + q₂ - 2`. -/
theorem magnusQAlg_congr {Y₁ Y₂ : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ}
    (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (q₁ q₂ : ℕ) (j : Fin q)
    (hY : ∀ j' k', 1 ≤ j' + k' → j' + k' ≤ q₁ + q₂ - 2 → Y₁ j' k' = Y₂ j' k') :
    magnusQAlg Y₁ A_pt q₁ q₂ j = magnusQAlg Y₂ A_pt q₁ q₂ j := by
  rw [magnusQAlg_def, magnusQAlg_def]
  refine Finset.sum_congr rfl fun i₁ hi₁ ↦ Finset.sum_congr rfl fun i₂ hi₂ ↦
    Finset.sum_congr rfl fun h₁ hh₁ ↦ Finset.sum_congr rfl fun h₂ hh₂ ↦
      Finset.sum_congr rfl fun p₁ hp₁ ↦ Finset.sum_congr rfl fun p₂ hp₂ ↦
        Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
  rw [Finset.mem_Icc] at hi₁ hh₁; rw [Finset.mem_range] at hi₂ hh₂ hp₁ hp₂
  have hσ₁ := magnusSigmaAlg_congr A_pt h₁ h₂ j fun j' k' hj1 hjk ↦ hY j' k' hj1 (by omega)
  have hσ₂ := magnusSigmaAlg_congr A_pt (i₁ - h₁) (i₂ - h₂) j
    fun j' k' hj1 hjk ↦ hY j' k' hj1 (by omega)
  have hS₁ (M) := magnusSOpPt_congr (Y₁ := Y₁) (Y₂ := Y₂) (p₁ := p₁) (p₂ := p₂) m₁ M
    fun j' k' hj1 hjk ↦ hY j' k' hj1 (by omega)
  have hS₂ (M) := magnusSOpPt_congr (Y₁ := Y₁) (Y₂ := Y₂) (p₁ := q₁ - i₁ - p₁)
    (p₂ := q₂ - i₂ - p₂) m₂ M fun j' k' hj1 hjk ↦ hY j' k' hj1 (by omega)
  rw [hσ₁, hσ₂, hS₁, hS₂, hS₁, hS₂]

/-- Pointwise recursive drift coefficient `μ^{a, b}` (`\label{eq:mu_general}`, `magnus_final.tex`,
lines 1513–1516), with explicit `b = 0` and `a < 2` guards preventing `ℕ` subtraction underflow. -/
def magnusMuAlg (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (B_pt : Matrix (Fin d) (Fin d) ℝ) (a b : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (if b = 0 then 0 else ∑ i ∈ Finset.range (a + b),
      ((bernoulli i : ℝ) / (i.factorial : ℝ)) • magnusSOpPt Y a (b - 1) i B_pt) -
    (if a < 2 then 0 else (2⁻¹ : ℝ) • ∑ j : Fin q, ∑ i ∈ Finset.range (a + b - 1),
      ((bernoulli i : ℝ) / (i.factorial : ℝ)) • ∑ q₁ ∈ Finset.Icc 2 a,
        ∑ q₂ ∈ Finset.range (b + 1),
          magnusSOpPt Y (a - q₁) (b - q₂) i (magnusQAlg Y A_pt q₁ q₂ j))

theorem magnusMuAlg_def (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (B_pt : Matrix (Fin d) (Fin d) ℝ) (a b : ℕ) :
    magnusMuAlg Y A_pt B_pt a b =
      (if b = 0 then 0 else ∑ i ∈ Finset.range (a + b),
          ((bernoulli i : ℝ) / (i.factorial : ℝ)) • magnusSOpPt Y a (b - 1) i B_pt) -
        (if a < 2 then 0 else (2⁻¹ : ℝ) • ∑ j : Fin q, ∑ i ∈ Finset.range (a + b - 1),
          ((bernoulli i : ℝ) / (i.factorial : ℝ)) • ∑ q₁ ∈ Finset.Icc 2 a,
            ∑ q₂ ∈ Finset.range (b + 1),
              magnusSOpPt Y (a - q₁) (b - q₂) i (magnusQAlg Y A_pt q₁ q₂ j)) := by
  unfold magnusMuAlg; rfl

@[simp, grind =]
theorem magnusMuAlg_zero_zero (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (B_pt : Matrix (Fin d) (Fin d) ℝ) :
    magnusMuAlg Y A_pt B_pt 0 0 = 0 := by simp [magnusMuAlg_def]

/-- Strict lower-order dependency of `magnusMuAlg`: `μ^{a,b}` depends only on `Y j' k'` with
`1 ≤ j' + k' < a + b`. -/
theorem magnusMuAlg_congr {Y₁ Y₂ : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ}
    (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (B_pt : Matrix (Fin d) (Fin d) ℝ) (a b : ℕ)
    (hY : ∀ j' k', 1 ≤ j' + k' → j' + k' < a + b → Y₁ j' k' = Y₂ j' k') :
    magnusMuAlg Y₁ A_pt B_pt a b = magnusMuAlg Y₂ A_pt B_pt a b := by
  rw [magnusMuAlg_def, magnusMuAlg_def]; congr 1
  · split_ifs
    · rfl
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg _ <|
        magnusSOpPt_congr i B_pt fun j' k' hj1 hjk ↦ hY j' k' hj1 (by omega)
  · split_ifs
    · rfl
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
      refine Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
      rw [Finset.mem_Icc] at hq₁; rw [Finset.mem_range] at hq₂
      rw [magnusQAlg_congr A_pt q₁ q₂ j fun j' k' hj1 hjk ↦ hY j' k' hj1 (by omega)]
      exact magnusSOpPt_congr i _ fun j' k' hj1 hjk ↦ hY j' k' hj1 (by omega)

end AlgebraicOperators

/-! ### 2. Homogeneous Grouping and Uniform Algebraic Power-Series Taylor Remainder Bounds -/

section PowerSeriesTaylorRemainder

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private def homIndexEquiv : ℕ × ℕ ≃ Σ n : ℕ, Fin (n + 1) where
  toFun p := ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
  invFun s := (s.2.1, s.1 - s.2.1)
  left_inv p := by ext <;> dsimp; omega
  right_inv := fun ⟨n, r, hr⟩ ↦ Sigma.ext (by dsimp; omega)
    ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)

/-- Grouping an absolutely summable `ℕ × ℕ` series by total homogeneous degree `n = a + b`. -/
theorem summable_and_tsum_hom_of_summable_norm {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → ℕ → E} (hf : Summable (fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖)) :
    Summable (fun n : ℕ ↦ ∑ r ∈ Finset.range (n + 1), f r (n - r)) ∧
      (∑' p : ℕ × ℕ, f p.1 p.2) = ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), f r (n - r) := by
  have hcomp : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ f s.2.1 (s.1 - s.2.1)) :=
    homIndexEquiv.symm.summable_iff.mpr hf.of_norm
  have houter : Summable (fun n : ℕ ↦ ∑ r : Fin (n + 1), f r.1 (n - r.1)) := by
    simpa [tsum_fintype] using hcomp.sigma
  have hsum_eq (n : ℕ) : (∑ r : Fin (n + 1), f r.1 (n - r.1)) =
      ∑ r ∈ Finset.range (n + 1), f r (n - r) := Fin.sum_univ_eq_sum_range (fun r ↦ f r (n - r)) _
  refine ⟨by simpa only [hsum_eq] using houter, ?_⟩
  rw [← homIndexEquiv.symm.tsum_eq (fun p : ℕ × ℕ ↦ f p.1 p.2)]
  change (∑' s : Σ n : ℕ, Fin (n + 1), f s.2.1 (s.1 - s.2.1)) = _
  rw [hcomp.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  exact tsum_congr fun n ↦ by simpa [tsum_fintype] using hsum_eq n

private def HasGradedBound {d : ℕ} (u : ℝ) (F : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (α : ℕ → ℝ) (A_tot : ℝ) : Prop :=
  (∀ n, 0 ≤ α n) ∧ Summable α ∧ (∑' n, α n ≤ A_tot) ∧ ∀ n, ‖F n‖ ≤ α n * u ^ n

private lemma HasGradedBound.summable_norm {d : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {F : ℕ → Matrix (Fin d) (Fin d) ℝ} {α : ℕ → ℝ} {A_tot : ℝ} (hF : HasGradedBound u F α A_tot) :
    Summable (fun n ↦ ‖F n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ (hF.2.2.2 n).trans (mul_le_of_le_one_right (hF.1 n) (pow_le_one₀ hu0 hu1))) hF.2.1

private lemma HasGradedBound.norm_tsum_le {d : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {F : ℕ → Matrix (Fin d) (Fin d) ℝ} {α : ℕ → ℝ} {A_tot : ℝ} (hF : HasGradedBound u F α A_tot) :
    ‖∑' n, F n‖ ≤ A_tot :=
  (norm_tsum_le_tsum_norm (hF.summable_norm hu0 hu1)).trans <|
    (Summable.tsum_le_tsum (fun n ↦ (hF.2.2.2 n).trans
      (mul_le_of_le_one_right (hF.1 n) (pow_le_one₀ hu0 hu1)))
      (hF.summable_norm hu0 hu1) hF.2.1).trans hF.2.2.1

private lemma HasGradedBound.norm_tsum_le_mul_of_zero {d : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {F : ℕ → Matrix (Fin d) (Fin d) ℝ} {α : ℕ → ℝ} {A_tot : ℝ}
    (hF : HasGradedBound u F α A_tot) (h0 : α 0 = 0) : ‖∑' n, F n‖ ≤ u * A_tot := by
  refine (norm_tsum_le_tsum_norm (hF.summable_norm hu0 hu1)).trans ?_
  have hle (n : ℕ) : ‖F n‖ ≤ u * α n := by
    rcases n with _ | k
    · have := hF.2.2.2 0; simp [h0] at this; simp [this, h0]
    · have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := k) hu0 hu1)
        (mul_nonneg (hF.1 (k + 1)) hu0)
      exact (hF.2.2.2 (k + 1)).trans (by rw [pow_succ]; linarith)
  refine (Summable.tsum_le_tsum hle (hF.summable_norm hu0 hu1) (hF.2.1.mul_left u)).trans ?_
  rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hF.2.2.1 hu0

private lemma HasGradedBound.tail_le {d : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {F : ℕ → Matrix (Fin d) (Fin d) ℝ} {α : ℕ → ℝ} {A_tot : ℝ}
    (hF : HasGradedBound u F α A_tot) (N : ℕ) :
    ‖(∑' n, F n) - ∑ n ∈ Finset.range (N + 1), F n‖ ≤ A_tot * u ^ (N + 1) := by
  rw [sub_eq_of_eq_add' ((hF.summable_norm hu0 hu1).of_norm.sum_add_tsum_nat_add (N + 1)).symm]
  have hs_norm := (summable_nat_add_iff (N + 1)).mpr (hF.summable_norm hu0 hu1)
  refine (norm_tsum_le_tsum_norm hs_norm).trans <| (Summable.tsum_le_tsum
    (fun k ↦ ((hF.2.2.2 _).trans_eq (by rw [pow_add]; ring)).trans <| mul_le_of_le_one_right
      (mul_nonneg (hF.1 _) (pow_nonneg hu0 _)) (pow_le_one₀ (n := k) hu0 hu1))
    hs_norm (((summable_nat_add_iff (N + 1)).mpr hF.2.1).mul_right (u ^ (N + 1)))).trans ?_
  rw [tsum_mul_right]; refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu0 _)
  have hsum_α := (hF.2.1.sum_add_tsum_nat_add (N + 1)).symm
  have hnonneg_pre : 0 ≤ ∑ i ∈ Finset.range (N + 1), α i := Finset.sum_nonneg fun i _ ↦ hF.1 i
  linarith [hF.2.2.1]

private lemma hasGradedBound_hom_Y {d : ℕ} {R K_maj ε δ : ℝ} (hR : 0 < R)
    {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hY_sum : Summable (fun p : ℕ × ℕ ↦ ‖Y p.1 p.2‖ * R ^ (p.1 + p.2)))
    (hY_le : (∑' p : ℕ × ℕ, ‖Y p.1 p.2‖ * R ^ (p.1 + p.2)) ≤ K_maj) :
    HasGradedBound (max (|ε| / R) (|δ| / R))
      (fun k ↦ ∑ r ∈ Finset.range (k + 1), (ε ^ r * δ ^ (k - r)) • Y r (k - r))
      (fun k ↦ ∑ r ∈ Finset.range (k + 1), ‖Y r (k - r)‖ * R ^ k) K_maj := by
  set u := max (|ε| / R) (|δ| / R)
  have hhom := summable_and_tsum_hom_of_summable_norm (f := fun a b ↦ ‖Y a b‖ * R ^ (a + b))
    (hY_sum.congr fun p ↦ (Real.norm_of_nonneg (by positivity)).symm)
  have hα_eq (k : ℕ) : (∑ r ∈ Finset.range (k + 1), ‖Y r (k - r)‖ * R ^ k) =
      ∑ r ∈ Finset.range (k + 1), ‖Y r (k - r)‖ * R ^ (r + (k - r)) :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [Finset.mem_range] at hr; rw [Nat.add_sub_of_le (by omega)]
  refine ⟨fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity, by simpa only [← hα_eq] using hhom.1,
    by rw [tsum_congr hα_eq, ← hhom.2]; exact hY_le, fun k ↦ ?_⟩
  refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r hr ↦ ?_; rw [Finset.mem_range] at hr
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have hεu : |ε| ≤ R * u := ((div_le_iff₀ hR).mp (le_max_left _ _)).trans_eq (mul_comm _ _)
  have hδu : |δ| ≤ R * u := ((div_le_iff₀ hR).mp (le_max_right _ _)).trans_eq (mul_comm _ _)
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hεu _)
    (pow_le_pow_left₀ (abs_nonneg _) hδu _) (by positivity) (by positivity)).trans_eq
    (by rw [← pow_add, Nat.add_sub_of_le (by omega), mul_pow])) (norm_nonneg _)).trans_eq (by ring)

private lemma hasGradedBound_single_one {d : ℕ} {u R c M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hc : |c| ≤ R * u) {X : Matrix (Fin d) (Fin d) ℝ} (hX : ‖X‖ ≤ M) :
    HasGradedBound u (fun m ↦ if m = 1 then c • X else 0)
      (fun m ↦ if m = 1 then R * M else 0) (R * M) := by
  refine ⟨fun m ↦ by dsimp only; split_ifs <;> [exact mul_nonneg hR.le hM; exact le_rfl],
    summable_of_ne_finset_zero (s := {1}) fun m hm ↦ by simp_all, by simp [tsum_ite_eq], fun m ↦ ?_⟩
  dsimp only; split_ifs with hm
  · subst hm; rw [pow_one, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hc hX (norm_nonneg _) ((abs_nonneg c).trans hc)).trans_eq (by ring)
  · simp

private lemma bilinear_conv_graded_and_tsum {d : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
    {C_L : ℝ} (hCL : 0 ≤ C_L) (hL : ∀ U V, ‖L U V‖ ≤ C_L * ‖U‖ * ‖V‖)
    {F G : ℕ → Matrix (Fin d) (Fin d) ℝ} {α β : ℕ → ℝ} {A_tot B_tot : ℝ}
    (hA0 : 0 ≤ A_tot) (hF : HasGradedBound u F α A_tot) (hG : HasGradedBound u G β B_tot) :
    ∃ γ : ℕ → ℝ, HasGradedBound u (fun n ↦ ∑ k ∈ Finset.range (n + 1), L (F k) (G (n - k)))
        γ (C_L * A_tot * B_tot) ∧
      (∑' n, ∑ k ∈ Finset.range (n + 1), L (F k) (G (n - k))) = L (∑' n, F n) (∑' n, G n) := by
  let γ : ℕ → ℝ := fun n ↦ C_L * ∑ k ∈ Finset.range (n + 1), α k * β (n - k)
  have hprod_αβ : Summable (fun p : ℕ × ℕ ↦ α p.1 * β p.2) :=
    hF.2.1.mul_of_nonneg hG.2.1 hF.1 hG.1
  have hhom_αβ := summable_and_tsum_hom_of_summable_norm (f := fun j k ↦ α j * β k)
    (hprod_αβ.congr fun p ↦ (Real.norm_of_nonneg (mul_nonneg (hF.1 p.1) (hG.1 p.2))).symm)
  have hγ_tot : ∑' n, γ n ≤ C_L * A_tot * B_tot := by
    dsimp only [γ]; rw [tsum_mul_left, ← hhom_αβ.2, hprod_αβ.tsum_prod]
    simp_rw [tsum_mul_left]; rw [tsum_mul_right, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hF.2.2.1 hG.2.2.1 (tsum_nonneg hG.1) hA0) hCL
  have hconv_bound (n : ℕ) : ‖∑ k ∈ Finset.range (n + 1), L (F k) (G (n - k))‖ ≤ γ n * u ^ n := by
    refine (norm_sum_le _ _).trans ?_; dsimp only [γ]; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ (hL _ _).trans ?_
    have hkn : k + (n - k) = n := Nat.add_sub_of_le (by rw [Finset.mem_range] at hk; omega)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hF.2.2.2 k) (hG.2.2.2 (n - k))
      (norm_nonneg _) (mul_nonneg (hF.1 k) (pow_nonneg hu0 k))) hCL).trans_eq
      (by rw [show C_L * (α k * u ^ k * (β (n - k) * u ^ (n - k))) =
        C_L * (α k * β (n - k)) * (u ^ k * u ^ (n - k)) by ring, ← pow_add, hkn])
  have hFG_norm : Summable (fun p : ℕ × ℕ ↦ ‖L (F p.1) (G p.2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ (hL _ _).trans_eq (mul_assoc _ _ _))
      (((hF.summable_norm hu0 hu1).mul_of_nonneg (hG.summable_norm hu0 hu1)
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_left C_L)
  have hFG_hom := summable_and_tsum_hom_of_summable_norm (f := fun j k ↦ L (F j) (G k)) hFG_norm
  refine ⟨γ, ⟨fun n ↦ mul_nonneg hCL (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hF.1 k) (hG.1 _)),
    hhom_αβ.1.mul_left C_L, hγ_tot, hconv_bound⟩, ?_⟩
  rw [← hFG_hom.2, hFG_norm.of_norm.tsum_prod]
  simp_rw [fun k ↦ ((L (F k)).map_tsum (hG.summable_norm hu0 hu1).of_norm).symm]
  exact ((L.flip (∑' l, G l)).map_tsum (hF.summable_norm hu0 hu1).of_norm).symm

private def adOpBilin {d : ℕ} :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun U ↦ (adOp ℝ U).toLinearMap
      map_add' := fun U₁ U₂ ↦ by ext V i j; simp [adOp_apply, matComm_add_left]
      map_smul' := fun c U ↦ by ext V i j; simp [adOp_apply, matComm_smul_left] }
    2 (fun U V ↦ norm_matComm_le U V)

private def qTermBilin {d : ℕ} (m₁ m₂ : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  (((m₁ + 1).factorial : ℝ)⁻¹ * ((m₂ + 1).factorial : ℝ)⁻¹) •
      ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) +
    (((m₁ + m₂ + 2) * (m₁ + 1).factorial * m₂.factorial : ℕ) : ℝ)⁻¹ • adOpBilin

private lemma qTermBilin_apply {d : ℕ} (m₁ m₂ : ℕ) (U V : Matrix (Fin d) (Fin d) ℝ) :
    qTermBilin m₁ m₂ U V =
      (((m₁ + 1).factorial : ℝ)⁻¹ • U) * (((m₂ + 1).factorial : ℝ)⁻¹ • V) +
        (((m₁ + m₂ + 2) * (m₁ + 1).factorial * m₂.factorial : ℕ) : ℝ)⁻¹ • matComm U V := by
  have had : adOpBilin U V = matComm U V := rfl
  simp only [qTermBilin, add_apply, smul_apply, ContinuousLinearMap.mul_apply',
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, had, mul_comm]

private lemma norm_qTermBilin_le {d : ℕ} (m₁ m₂ : ℕ) (U V : Matrix (Fin d) (Fin d) ℝ) :
    ‖qTermBilin m₁ m₂ U V‖ ≤ 3 * ‖U‖ * ‖V‖ := by
  have h1 : (((m₁ + 1).factorial : ℝ)⁻¹) ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (m₁ + 1))
  have h2 : (((m₂ + 1).factorial : ℝ)⁻¹) ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (m₂ + 1))
  have h3 : ((((m₁ + m₂ + 2) * (m₁ + 1).factorial * m₂.factorial : ℕ) : ℝ)⁻¹) ≤ 1 :=
    inv_le_one_of_one_le₀ (by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _))
        (Nat.factorial_pos _))
  rw [qTermBilin_apply]
  have ha : ‖(((m₁ + 1).factorial : ℝ)⁻¹ • U) * (((m₂ + 1).factorial : ℝ)⁻¹ • V)‖ ≤ ‖U‖ * ‖V‖ :=
    (norm_mul_le _ _).trans <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) h1)
        (mul_le_of_le_one_left (norm_nonneg _) h2) (by positivity) (norm_nonneg _)
  have hb : ‖(((m₁ + m₂ + 2) * (m₁ + 1).factorial * m₂.factorial : ℕ) : ℝ)⁻¹ • matComm U V‖ ≤
      2 * ‖U‖ * ‖V‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans (norm_matComm_le U V)
  linarith [norm_add_le
    ((((m₁ + 1).factorial : ℝ)⁻¹ • U) * (((m₂ + 1).factorial : ℝ)⁻¹ • V))
    ((((m₁ + m₂ + 2) * (m₁ + 1).factorial * m₂.factorial : ℕ) : ℝ)⁻¹ • matComm U V)]

private def adConv {d : ℕ} (Y_h : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → (ℕ → Matrix (Fin d) (Fin d) ℝ) → ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0, G, n => G n
  | i + 1, G, n => ∑ k ∈ Finset.range (n + 1), adOp ℝ (Y_h k) (adConv Y_h i G (n - k))

private lemma adConv_graded_and_tsum {d : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {Y_h : ℕ → Matrix (Fin d) (Fin d) ℝ} {α_Y : ℕ → ℝ} {K_maj : ℝ} (hK : 0 ≤ K_maj)
    (hY : HasGradedBound u Y_h α_Y K_maj) {G : ℕ → Matrix (Fin d) (Fin d) ℝ} {β : ℕ → ℝ}
    {B_tot : ℝ} (hG : HasGradedBound u G β B_tot) (i : ℕ) :
    ∃ γ : ℕ → ℝ, HasGradedBound u (adConv Y_h i G) γ ((2 * K_maj) ^ i * B_tot) ∧
      (∑' n, adConv Y_h i G n) = adPow ℝ (∑' n, Y_h n) i (∑' n, G n) := by
  induction i with
  | zero => exact ⟨β, by simpa [adConv] using hG, by simp [adConv]⟩
  | succ i ih =>
    rcases ih with ⟨γ_i, hγ_i, hsum_i⟩
    obtain ⟨γ_next, hnext, htsum⟩ := bilinear_conv_graded_and_tsum hu0 hu1 adOpBilin
      (by norm_num : (0 : ℝ) ≤ 2) (fun U V ↦ norm_matComm_le U V) hK hY hγ_i
    refine ⟨γ_next, (show 2 * K_maj * ((2 * K_maj) ^ i * B_tot) =
      (2 * K_maj) ^ (i + 1) * B_tot by rw [pow_succ']; ring) ▸ hnext, ?_⟩
    change (∑' n, ∑ k ∈ Finset.range (n + 1), adOpBilin (Y_h k) (adConv Y_h i G (n - k))) = _
    rw [htsum, hsum_i, adPow_succ_apply]; rfl

private lemma adConv_eq_zero_of_lt {d : ℕ} {Y_h : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hY0 : Y_h 0 = 0) {G : ℕ → Matrix (Fin d) (Fin d) ℝ} {m₀ : ℕ}
    (hG0 : ∀ m < m₀, G m = 0) (i : ℕ) {n : ℕ} (hn : n < i + m₀) : adConv Y_h i G n = 0 := by
  induction i generalizing n with
  | zero => exact hG0 n (by omega)
  | succ i ih =>
    dsimp only [adConv]; refine Finset.sum_eq_zero fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rcases eq_or_ne k 0 with rfl | hk0 <;> [simp [hY0]; rw [ih (by omega), map_zero]]

private lemma hom_magnusSOpPt_succ {d : ℕ} {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hY0 : Y 0 0 = 0) (ε δ : ℝ) (i p : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (∑ r ∈ Finset.range (p + 1), (ε ^ r * δ ^ (p - r)) • magnusSOpPt Y r (p - r) (i + 1) M) =
      ∑ k ∈ Finset.range (p + 1),
        adOp ℝ (∑ j₁ ∈ Finset.range (k + 1), (ε ^ j₁ * δ ^ (k - j₁)) • Y j₁ (k - j₁))
          (∑ j₂ ∈ Finset.range (p - k + 1),
            (ε ^ j₂ * δ ^ (p - k - j₂)) • magnusSOpPt Y j₂ (p - k - j₂) i M) := by
  have hdrop (j₁ k₁ : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) :
      (if j₁ + k₁ = 0 then 0 else adOp ℝ (Y j₁ k₁) X) = adOp ℝ (Y j₁ k₁) X := by
    split_ifs with h0
    · have : j₁ = 0 ∧ k₁ = 0 := ⟨by omega, by omega⟩; simp [this.1, this.2, hY0]
    · rfl
  simp_rw [magnusSOpPt_succ, hdrop, Finset.smul_sum]
  let T (j₁ k₁ j₂ : ℕ) := (ε ^ (j₁ + j₂) * δ ^ (p - j₂ - j₁)) •
    adOp ℝ (Y j₁ k₁) (magnusSOpPt Y j₂ (p - k₁ - j₁ - j₂) i M)
  have hLHS : (∑ r ∈ Finset.range (p + 1), ∑ x ∈ Finset.range (r + 1),
        ∑ k₁ ∈ Finset.range (p - r + 1), (ε ^ r * δ ^ (p - r)) •
          adOp ℝ (Y x k₁) (magnusSOpPt Y (r - x) (p - r - k₁) i M)) =
      ∑ s ∈ ((Finset.range (p + 1)).sigma fun r ↦
          (Finset.range (r + 1)) ×ˢ (Finset.range (p - r + 1))), T s.2.1 s.2.2 (s.1 - s.2.1) := by
    simp_rw [← Finset.sum_product', Finset.sum_sigma']
    refine Finset.sum_congr rfl fun ⟨r, j₁, k₁⟩ hs ↦ ?_
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hs; dsimp only [T]
    rw [show j₁ + (r - j₁) = r by omega, show p - (r - j₁) - j₁ = p - r by omega,
      show p - k₁ - j₁ - (r - j₁) = p - r - k₁ by omega]
  have hRHS : (∑ k ∈ Finset.range (p + 1),
        adOp ℝ (∑ j₁ ∈ Finset.range (k + 1), (ε ^ j₁ * δ ^ (k - j₁)) • Y j₁ (k - j₁))
          (∑ j₂ ∈ Finset.range (p - k + 1),
            (ε ^ j₂ * δ ^ (p - k - j₂)) • magnusSOpPt Y j₂ (p - k - j₂) i M)) =
      ∑ t ∈ ((Finset.range (p + 1)).sigma fun k ↦
          (Finset.range (k + 1)) ×ˢ (Finset.range (p - k + 1))), T t.2.1 (t.1 - t.2.1) t.2.2 := by
    have hexp (k : ℕ) (hk : k ≤ p) :
        adOp ℝ (∑ j₁ ∈ Finset.range (k + 1), (ε ^ j₁ * δ ^ (k - j₁)) • Y j₁ (k - j₁))
            (∑ j₂ ∈ Finset.range (p - k + 1),
              (ε ^ j₂ * δ ^ (p - k - j₂)) • magnusSOpPt Y j₂ (p - k - j₂) i M) =
          ∑ j₁ ∈ Finset.range (k + 1), ∑ j₂ ∈ Finset.range (p - k + 1), T j₁ (k - j₁) j₂ := by
      have h1 : adOpBilin (∑ j₁ ∈ Finset.range (k + 1), (ε ^ j₁ * δ ^ (k - j₁)) • Y j₁ (k - j₁)) =
          ∑ j₁ ∈ Finset.range (k + 1), (ε ^ j₁ * δ ^ (k - j₁)) • adOpBilin (Y j₁ (k - j₁)) :=
        (map_sum adOpBilin _ _).trans (Finset.sum_congr rfl fun _ _ ↦ map_smul adOpBilin _ _)
      change adOpBilin _ _ = _; rw [h1, sum_apply]
      refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_; rw [Finset.mem_range] at hj₁
      simp only [smul_apply, map_sum, _root_.map_smul]
      refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_; rw [Finset.mem_range] at hj₂
      rw [smul_smul]; dsimp only [T]
      have had : adOpBilin (Y j₁ (k - j₁)) = adOp ℝ (Y j₁ (k - j₁)) := rfl
      rw [had, show p - (k - j₁) - j₁ - j₂ = p - k - j₂ by omega,
        show (ε ^ j₂ * δ ^ (p - k - j₂)) * (ε ^ j₁ * δ ^ (k - j₁)) =
          ε ^ (j₁ + j₂) * δ ^ (k - j₁ + (p - k - j₂)) by rw [pow_add, pow_add]; ring,
        show k - j₁ + (p - k - j₂) = p - j₂ - j₁ by omega]
    rw [Finset.sum_congr rfl fun k hk ↦ hexp k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    simp_rw [← Finset.sum_product', Finset.sum_sigma']
  rw [hLHS, hRHS]
  refine Finset.sum_nbij' (fun s ↦ ⟨s.2.1 + s.2.2, s.2.1, s.1 - s.2.1⟩)
    (fun t ↦ ⟨t.2.1 + t.2.2, t.2.1, t.1 - t.2.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, j₁, k₁⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hs ⊢; omega
  · rintro ⟨k, j₁, j₂⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at ht ⊢; omega
  · rintro ⟨r, j₁, k₁⟩ hs; simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hs
    exact Sigma.ext (by dsimp; omega) (heq_of_eq (Prod.ext rfl (by dsimp; omega)))
  · rintro ⟨k, j₁, j₂⟩ ht; simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at ht
    exact Sigma.ext (by dsimp; omega) (heq_of_eq (Prod.ext rfl (by dsimp; omega)))
  · rintro ⟨r, j₁, k₁⟩ hs; simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hs
    dsimp only; rw [show j₁ + k₁ - j₁ = k₁ by omega]

private lemma adConv_eq_sum_magnusSOpPt {d : ℕ} {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hY0 : Y 0 0 = 0) (ε δ : ℝ) (G : ℕ → Matrix (Fin d) (Fin d) ℝ) (i n : ℕ) :
    adConv (fun k ↦ ∑ j₁ ∈ Finset.range (k + 1), (ε ^ j₁ * δ ^ (k - j₁)) • Y j₁ (k - j₁)) i G n =
      ∑ p ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (p + 1),
        (ε ^ r * δ ^ (p - r)) • magnusSOpPt Y r (p - r) i (G (n - p)) := by
  induction i generalizing n with
  | zero =>
    dsimp only [adConv]; rw [Finset.sum_eq_single 0]
    · simp
    · exact fun p _ hp0 ↦ Finset.sum_eq_zero fun r hr ↦ by
        rw [Finset.mem_range] at hr
        simp [magnusSOpPt_zero, show ¬ (r = 0 ∧ p - r = 0) by omega]
    · simp
  | succ i ih =>
    dsimp only [adConv]; simp_rw [ih, hom_magnusSOpPt_succ hY0 ε δ i]
    have hlin (k : ℕ) :
        adOp ℝ (∑ j₁ ∈ Finset.range (k + 1), (ε ^ j₁ * δ ^ (k - j₁)) • Y j₁ (k - j₁))
            (∑ p' ∈ Finset.range (n - k + 1), ∑ r ∈ Finset.range (p' + 1),
              (ε ^ r * δ ^ (p' - r)) • magnusSOpPt Y r (p' - r) i (G (n - k - p'))) =
          ∑ p' ∈ Finset.range (n - k + 1),
            adOp ℝ (∑ j₁ ∈ Finset.range (k + 1), (ε ^ j₁ * δ ^ (k - j₁)) • Y j₁ (k - j₁))
              (∑ r ∈ Finset.range (p' + 1),
                (ε ^ r * δ ^ (p' - r)) • magnusSOpPt Y r (p' - r) i (G (n - k - p'))) :=
      map_sum _ _ _
    simp_rw [hlin, Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x ↦ ⟨x.1 + x.2, x.1⟩) (fun y ↦ ⟨y.2, y.1 - y.2⟩)
      (fun ⟨k, p'⟩ hx ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega)
      (fun ⟨p, k⟩ hy ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hy ⊢; omega)
      (fun ⟨k, p'⟩ hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        exact Sigma.ext rfl (heq_of_eq (by dsimp; omega)))
      (fun ⟨p, k⟩ hy ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hy
        exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
      (fun ⟨k, p'⟩ hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hx; dsimp only
        rw [show k + p' - k = p' by omega, show n - (k + p') = n - k - p' by omega])

private lemma dExpInvOp_graded_approx {d : ℕ} {u K_maj r_max B_tot : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hK : 0 ≤ K_maj) (hr_pi : r_max < Real.pi)
    {Y_h : ℕ → Matrix (Fin d) (Fin d) ℝ} {α_Y : ℕ → ℝ} (hY : HasGradedBound u Y_h α_Y K_maj)
    (hY0 : α_Y 0 = 0) (hY_rmax : ‖∑' n, Y_h n‖ ≤ r_max)
    {G : ℕ → Matrix (Fin d) (Fin d) ℝ} {β : ℕ → ℝ} (hB : 0 ≤ B_tot)
    (hG : HasGradedBound u G β B_tot) (N : ℕ) :
    ‖dExpInvOp ℝ (∑' n, Y_h n) (∑' n, G n) -
        ∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1),
          ((bernoulli i : ℝ) / (i.factorial : ℝ)) • adConv Y_h i G n‖ ≤
      ((∑ i ∈ Finset.range (N + 1), (|(bernoulli i : ℝ)| / i.factorial) * (2 * K_maj) ^ i) +
        (2 * K_maj) ^ (N + 1) *
          (∑' k : ℕ, (|(bernoulli k : ℝ)| / k.factorial) * (max (2 * r_max) 1) ^ k)) *
        B_tot * u ^ (N + 1) := by
  set Y_sum := ∑' n, Y_h n; set G_sum := ∑' n, G n
  have hY_lt : ‖Y_sum‖ < Real.pi := hY_rmax.trans_lt hr_pi
  have hY_u : ‖Y_sum‖ ≤ u * K_maj := hY.norm_tsum_le_mul_of_zero hu0 hu1 hY0
  have hG_norm : ‖G_sum‖ ≤ B_tot := hG.norm_tsum_le hu0 hu1
  have hsum_inv := summable_dExpInvOp_apply (𝕜 := ℝ) hY_lt G_sum
  rw [dExpInvOp_apply_eq_tsum hY_lt G_sum, ← hsum_inv.sum_add_tsum_nat_add (N + 1), Finset.sum_comm]
  rw [show (∑ x ∈ Finset.range (N + 1), ((bernoulli x : ℝ) / x.factorial) • adPow ℝ Y_sum x G_sum) +
      (∑' k : ℕ, ((bernoulli (k + (N + 1)) : ℝ) / (k + (N + 1)).factorial) •
        adPow ℝ Y_sum (k + (N + 1)) G_sum) -
      (∑ x ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        ((bernoulli x : ℝ) / x.factorial) • adConv Y_h x G n) =
      (∑ x ∈ Finset.range (N + 1), ((bernoulli x : ℝ) / x.factorial) •
        (adPow ℝ Y_sum x G_sum - ∑ n ∈ Finset.range (N + 1), adConv Y_h x G n)) +
      ∑' k : ℕ, ((bernoulli (k + (N + 1)) : ℝ) / (k + (N + 1)).factorial) •
        adPow ℝ Y_sum (k + (N + 1)) G_sum by
    simp only [← Finset.smul_sum, smul_sub, Finset.sum_sub_distrib]; abel]
  refine (norm_add_le _ _).trans ?_
  have hpre : ‖∑ x ∈ Finset.range (N + 1), ((bernoulli x : ℝ) / x.factorial) •
        (adPow ℝ Y_sum x G_sum - ∑ n ∈ Finset.range (N + 1), adConv Y_h x G n)‖ ≤
      (∑ i ∈ Finset.range (N + 1), (|(bernoulli i : ℝ)| / i.factorial) * (2 * K_maj) ^ i) *
        B_tot * u ^ (N + 1) := by
    refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨γ_i, hγ_i, hsum_i⟩ := adConv_graded_and_tsum hu0 hu1 hK hY hG i
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (i.factorial : ℝ)),
      ← hsum_i]
    exact (mul_le_mul_of_nonneg_left (hγ_i.tail_le hu0 hu1 N) (by positivity)).trans_eq (by ring)
  set ρ := max (2 * r_max) 1
  have hbern_ρ := summable_abs_bernoulli_div_factorial_mul_pow (by positivity : 0 ≤ ρ)
    (max_lt (by linarith) (by linarith [Real.pi_gt_three]))
  have htail_norm := (summable_nat_add_iff (N + 1)).mpr hsum_inv.norm
  have htail : ‖∑' k : ℕ, ((bernoulli (k + (N + 1)) : ℝ) / (k + (N + 1)).factorial) •
        adPow ℝ Y_sum (k + (N + 1)) G_sum‖ ≤
      (2 * K_maj) ^ (N + 1) * (∑' k : ℕ, (|(bernoulli k : ℝ)| / k.factorial) * ρ ^ k) *
        B_tot * u ^ (N + 1) := by
    refine (norm_tsum_le_tsum_norm htail_norm).trans ?_
    refine (Summable.tsum_le_tsum (fun k ↦ ?_) htail_norm
      (((summable_nat_add_iff (N + 1)).mpr hbern_ρ).mul_right
        ((2 * K_maj) ^ (N + 1) * B_tot * u ^ (N + 1)))).trans ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity : 0 < ((k + (N + 1)).factorial : ℝ))]
      have h1 : (2 * ‖Y_sum‖) ^ (N + 1) ≤ (2 * K_maj) ^ (N + 1) * u ^ (N + 1) :=
        (pow_le_pow_left₀ (by positivity) (by linarith : 2 * ‖Y_sum‖ ≤ 2 * (u * K_maj))
          (N + 1)).trans_eq (by rw [← mul_pow]; ring)
      have h2 : (2 * ‖Y_sum‖) ^ k ≤ ρ ^ (k + (N + 1)) :=
        (pow_le_pow_left₀ (by positivity) ((show 2 * ‖Y_sum‖ ≤ 2 * r_max by linarith).trans
          (le_max_left _ _)) k).trans (pow_le_pow_right₀ (le_max_right _ _) (Nat.le_add_right k _))
      exact (mul_le_mul_of_nonneg_left ((((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (norm_adPow_le Y_sum _) hG_norm (norm_nonneg _) (by positivity))).trans_eq
        (by rw [pow_add]; ring)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h2 (by positivity) (by positivity)) hB))
        (by positivity)).trans_eq (by ring)
    · rw [tsum_mul_right]
      have hsplit := (hbern_ρ.sum_add_tsum_nat_add (N + 1)).symm
      have hnn : 0 ≤ ∑ i ∈ Finset.range (N + 1), (|(bernoulli i : ℝ)| / i.factorial) * ρ ^ i :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      exact (mul_le_mul_of_nonneg_right (by linarith :
        (∑' i : ℕ, (|(bernoulli (i + (N + 1)) : ℝ)| / (i + (N + 1)).factorial) *
          ρ ^ (i + (N + 1))) ≤ ∑' k : ℕ, (|(bernoulli k : ℝ)| / k.factorial) * ρ ^ k)
        (by positivity)).trans_eq (by ring)
  linarith

private lemma hom_magnusQAlg_eq {d q : ℕ} {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hY0 : Y 0 0 = 0) (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (ε δ : ℝ) (N : ℕ)
    {n : ℕ} (hn : n ≤ N) (j : Fin q) :
    (∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) • magnusQAlg Y A_pt r (n - r) j) =
      let Y_h := fun k ↦ ∑ r ∈ Finset.range (k + 1), (ε ^ r * δ ^ (k - r)) • Y r (k - r)
      let σ_trunc := fun m ↦ if m ≤ N then
          ∑ r ∈ Finset.range (m + 1), (ε ^ r * δ ^ (m - r)) • magnusSigmaAlg Y A_pt r (m - r) j
        else 0
      ∑ m₁ ∈ Finset.range (N + 1), ∑ m₂ ∈ Finset.range (N + 1), ∑ d₁ ∈ Finset.range (n + 1),
        qTermBilin m₁ m₂ (adConv Y_h m₁ σ_trunc d₁) (adConv Y_h m₂ σ_trunc (n - d₁)) := by
  dsimp only
  let S := magnusSOpPt Y; let σ := fun a b ↦ magnusSigmaAlg Y A_pt a b j
  set Y_h := fun k ↦ ∑ r ∈ Finset.range (k + 1), (ε ^ r * δ ^ (k - r)) • Y r (k - r)
  set σ_trunc := fun m ↦
    if m ≤ N then ∑ r ∈ Finset.range (m + 1), (ε ^ r * δ ^ (m - r)) • σ r (m - r) else 0
  let Term (m₁ m₂ h₁ h₂ h'₁ h'₂ p₁ p₂ p'₁ p'₂ : ℕ) :=
    (ε ^ (h₁ + h'₁ + p₁ + p'₁) * δ ^ (h₂ + h'₂ + p₂ + p'₂)) •
      qTermBilin m₁ m₂ (S p₁ p₂ m₁ (σ h₁ h₂)) (S p'₁ p'₂ m₂ (σ h'₁ h'₂))
  have hQ_sym (q₁ q₂ : ℕ) (hq_le : q₁ + q₂ ≤ N) :
      magnusQAlg Y A_pt q₁ q₂ j =
        ∑ i₁ ∈ Finset.Icc 2 q₁, ∑ i₂ ∈ Finset.range (q₂ + 1),
          ∑ h₁ ∈ Finset.Icc 1 (i₁ - 1), ∑ h₂ ∈ Finset.range (i₂ + 1),
            ∑ p₁ ∈ Finset.range (q₁ - i₁ + 1), ∑ p₂ ∈ Finset.range (q₂ - i₂ + 1),
              ∑ m₁ ∈ Finset.range (N + 1), ∑ m₂ ∈ Finset.range (N + 1),
                qTermBilin m₁ m₂ (S p₁ p₂ m₁ (σ h₁ h₂))
                  (S (q₁ - i₁ - p₁) (q₂ - i₂ - p₂) m₂ (σ (i₁ - h₁) (i₂ - h₂))) := by
    rw [magnusQAlg_def]
    refine Finset.sum_congr rfl fun i₁ hi₁ ↦ Finset.sum_congr rfl fun i₂ hi₂ ↦ ?_
    rw [Finset.mem_Icc] at hi₁; rw [Finset.mem_range] at hi₂
    let fP (h₁ h₂ : ℕ) := ∑ p₁ ∈ Finset.range (q₁ - i₁ + 1), ∑ p₂ ∈ Finset.range (q₂ - i₂ + 1),
      ∑ m₁ ∈ Finset.range (N + 1), ∑ m₂ ∈ Finset.range (N + 1),
        (((m₁ + 1).factorial : ℝ)⁻¹ • S p₁ p₂ m₁ (σ h₁ h₂)) *
          (((m₂ + 1).factorial : ℝ)⁻¹ •
            S (q₁ - i₁ - p₁) (q₂ - i₂ - p₂) m₂ (σ (i₁ - h₁) (i₂ - h₂)))
    let fC (h₁ h₂ h'₁ h'₂ : ℕ) := ∑ p₁ ∈ Finset.range (q₁ - i₁ + 1),
      ∑ p₂ ∈ Finset.range (q₂ - i₂ + 1), ∑ m₁ ∈ Finset.range (N + 1), ∑ m₂ ∈ Finset.range (N + 1),
        (((m₁ + m₂ + 2) * (m₁ + 1).factorial * m₂.factorial : ℕ) : ℝ)⁻¹ •
          matComm (S p₁ p₂ m₁ (σ h₁ h₂)) (S (q₁ - i₁ - p₁) (q₂ - i₂ - p₂) m₂ (σ h'₁ h'₂))
    have hinner (h₁ h₂ : ℕ) : (∑ p₁ ∈ Finset.range (q₁ - i₁ + 1),
          ∑ p₂ ∈ Finset.range (q₂ - i₂ + 1), ∑ m₁ ∈ Finset.range (p₁ + p₂ + 1),
          ∑ m₂ ∈ Finset.range (q₁ - i₁ - p₁ + q₂ - i₂ - p₂ + 1),
            (((1 / ((m₁ + 1).factorial : ℝ)) • S p₁ p₂ m₁ (σ h₁ h₂)) *
              ((1 / ((m₂ + 1).factorial : ℝ)) •
                S (q₁ - i₁ - p₁) (q₂ - i₂ - p₂) m₂ (σ (i₁ - h₁) (i₂ - h₂))) +
              (1 / (((m₁ + m₂ + 2) * (m₁ + 1).factorial * m₂.factorial : ℕ) : ℝ)) •
                matComm (S p₁ p₂ m₁ (σ (i₁ - h₁) (i₂ - h₂)))
                  (S (q₁ - i₁ - p₁) (q₂ - i₂ - p₂) m₂ (σ h₁ h₂)))) =
        fP h₁ h₂ + fC (i₁ - h₁) (i₂ - h₂) h₁ h₂ := by
      dsimp only [fP, fC]; simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ hp₁ ↦ Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
      rw [Finset.mem_range] at hp₁ hp₂; simp only [one_div]
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun m₁ _ hm₁ ↦ ?_).trans
        (Finset.sum_congr rfl fun m₁ _ ↦
          Finset.sum_subset (Finset.range_mono (by omega)) fun m₂ _ hm₂ ↦ ?_)
      · rw [Finset.mem_range, not_lt] at hm₁
        exact Finset.sum_eq_zero fun _ _ ↦ by
          dsimp only [S]
          rw [magnusSOpPt_eq_zero_of_lt Y (p₁ := p₁) (p₂ := p₂) (i := m₁) (by omega),
            magnusSOpPt_eq_zero_of_lt Y (p₁ := p₁) (p₂ := p₂) (i := m₁) (by omega)]; simp
      · rw [Finset.mem_range, not_lt] at hm₂; dsimp only [S]
        rw [magnusSOpPt_eq_zero_of_lt Y (p₁ := q₁ - i₁ - p₁) (p₂ := q₂ - i₂ - p₂) (i := m₂)
          (by omega), magnusSOpPt_eq_zero_of_lt Y (p₁ := q₁ - i₁ - p₁) (p₂ := q₂ - i₂ - p₂)
          (i := m₂) (by omega)]; simp
    have hrhs (h₁ h₂ : ℕ) : (∑ p₁ ∈ Finset.range (q₁ - i₁ + 1), ∑ p₂ ∈ Finset.range (q₂ - i₂ + 1),
          ∑ m₁ ∈ Finset.range (N + 1), ∑ m₂ ∈ Finset.range (N + 1),
            qTermBilin m₁ m₂ (S p₁ p₂ m₁ (σ h₁ h₂))
              (S (q₁ - i₁ - p₁) (q₂ - i₂ - p₂) m₂ (σ (i₁ - h₁) (i₂ - h₂)))) =
        fP h₁ h₂ + fC h₁ h₂ (i₁ - h₁) (i₂ - h₂) := by
      simp_rw [qTermBilin_apply, Finset.sum_add_distrib]; rfl
    dsimp only [S, σ] at hinner; simp_rw [hinner, hrhs, Finset.sum_add_distrib]
    refine congrArg (_ + ·) ?_; simp_rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun h : ℕ × ℕ ↦ (i₁ - h.1, i₂ - h.2))
      (fun h : ℕ × ℕ ↦ (i₁ - h.1, i₂ - h.2))
      (fun ⟨h₁, h₂⟩ hh ↦ by
        simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hh ⊢; omega)
      (fun ⟨h₁, h₂⟩ hh ↦ by
        simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hh ⊢; omega)
      (fun ⟨h₁, h₂⟩ hh ↦ by
        simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hh
        ext <;> dsimp <;> omega)
      (fun ⟨h₁, h₂⟩ hh ↦ by
        simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hh
        ext <;> dsimp <;> omega)
      (fun ⟨h₁, h₂⟩ hh ↦ by
        simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hh; dsimp only
        rw [show i₁ - (i₁ - h₁) = h₁ by omega, show i₂ - (i₂ - h₂) = h₂ by omega])
  let L_idx := (((((((Finset.range (n + 1)).sigma fun r ↦ Finset.Icc 2 r).sigma
      fun x ↦ Finset.range (n - x.1 + 1)).sigma fun x ↦ Finset.Icc 1 (x.1.2 - 1)).sigma
      fun x ↦ Finset.range (x.1.2 + 1)).sigma
      fun x ↦ Finset.range (x.1.1.1.1 - x.1.1.1.2 + 1)).sigma
      fun x ↦ Finset.range (n - x.1.1.1.1.1 - x.1.1.1.2 + 1))
  have hLHS : (∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) • magnusQAlg Y A_pt r (n - r) j) =
      ∑ m₁ ∈ Finset.range (N + 1), ∑ m₂ ∈ Finset.range (N + 1), ∑ x ∈ L_idx,
        Term m₁ m₂ x.1.1.1.2 x.1.1.2 (x.1.1.1.1.1.2 - x.1.1.1.2) (x.1.1.1.1.2 - x.1.1.2)
          x.1.2 x.2 (x.1.1.1.1.1.1 - x.1.1.1.1.1.2 - x.1.2)
          (n - x.1.1.1.1.1.1 - x.1.1.1.1.2 - x.2) := by
    have h1 : (∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) • magnusQAlg Y A_pt r (n - r) j) =
        ∑ r ∈ Finset.range (n + 1), ∑ i₁ ∈ Finset.Icc 2 r, ∑ i₂ ∈ Finset.range (n - r + 1),
          ∑ h₁ ∈ Finset.Icc 1 (i₁ - 1), ∑ h₂ ∈ Finset.range (i₂ + 1),
            ∑ p₁ ∈ Finset.range (r - i₁ + 1), ∑ p₂ ∈ Finset.range (n - r - i₂ + 1),
              ∑ m ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
                Term m.1 m.2 h₁ h₂ (i₁ - h₁) (i₂ - h₂) p₁ p₂ (r - i₁ - p₁) (n - r - i₂ - p₂) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
      rw [hQ_sym r (n - r) (by omega)]; simp_rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i₁ hi₁ ↦ Finset.sum_congr rfl fun i₂ hi₂ ↦
        Finset.sum_congr rfl fun h₁ hh₁ ↦ Finset.sum_congr rfl fun h₂ hh₂ ↦
          Finset.sum_congr rfl fun p₁ hp₁ ↦ Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
      rw [← Finset.sum_product']; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mem_Icc] at hi₁ hh₁; rw [Finset.mem_range] at hi₂ hh₂ hp₁ hp₂; dsimp only [Term]
      rw [show h₁ + (i₁ - h₁) + p₁ + (r - i₁ - p₁) = r by omega,
        show h₂ + (i₂ - h₂) + p₂ + (n - r - i₂ - p₂) = n - r by omega]
    rw [h1, Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma',
      Finset.sum_sigma', Finset.sum_sigma', Finset.sum_comm, Finset.sum_product]
  have hadConv_exp (m d_deg : ℕ) (hd : d_deg ≤ n) :
      adConv Y_h m σ_trunc d_deg =
        ∑ p ∈ Finset.range (d_deg + 1), ∑ p₁ ∈ Finset.range (p + 1),
          ∑ h₁ ∈ Finset.range (d_deg - p + 1),
            ((ε ^ p₁ * δ ^ (p - p₁)) * (ε ^ h₁ * δ ^ (d_deg - p - h₁))) •
              S p₁ (p - p₁) m (σ h₁ (d_deg - p - h₁)) := by
    rw [adConv_eq_sum_magnusSOpPt hY0 ε δ σ_trunc m d_deg]
    refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_range] at hp
    dsimp only [σ_trunc]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : d_deg - p ≤ N) h]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      { toFun := magnusSOpPt Y p₁ (p - p₁) m, map_add' := magnusSOpPt_add_right Y p₁ (p - p₁) m,
        map_smul' := magnusSOpPt_smul_right Y p₁ (p - p₁) m }
    rw [show magnusSOpPt Y p₁ (p - p₁) m (∑ h₁ ∈ Finset.range (d_deg - p + 1), _) =
        ∑ h₁ ∈ Finset.range (d_deg - p + 1), (ε ^ h₁ * δ ^ (d_deg - p - h₁)) •
          S p₁ (p - p₁) m (σ h₁ (d_deg - p - h₁)) from
      (map_sum L _ _).trans (Finset.sum_congr rfl fun _ _ ↦ L.map_smul _ _), Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _
  let R_idx := (((((((Finset.range (n + 1)).sigma fun d₁ ↦ Finset.range (d₁ + 1)).sigma
      fun x ↦ Finset.range (x.2 + 1)).sigma fun x ↦ Finset.range (x.1.1 - x.1.2 + 1)).sigma
      fun x ↦ Finset.range (n - x.1.1.1 + 1)).sigma fun x ↦ Finset.range (x.2 + 1)).sigma
      fun x ↦ Finset.range (n - x.1.1.1.1.1 - x.1.2 + 1))
  have hRHS (m₁ m₂ : ℕ) : (∑ d₁ ∈ Finset.range (n + 1),
        qTermBilin m₁ m₂ (adConv Y_h m₁ σ_trunc d₁) (adConv Y_h m₂ σ_trunc (n - d₁))) =
      ∑ y ∈ R_idx.filter (fun y ↦ y.1.1.1.2 ≠ 0 ∧ y.2 ≠ 0),
        Term m₁ m₂ y.1.1.1.2 (y.1.1.1.1.1.1 - y.1.1.1.1.1.2 - y.1.1.1.2)
          y.2 (n - y.1.1.1.1.1.1 - y.1.1.2 - y.2)
          y.1.1.1.1.2 (y.1.1.1.1.1.2 - y.1.1.1.1.2) y.1.2 (y.1.1.2 - y.1.2) := by
    have hexp : (∑ d₁ ∈ Finset.range (n + 1),
          qTermBilin m₁ m₂ (adConv Y_h m₁ σ_trunc d₁) (adConv Y_h m₂ σ_trunc (n - d₁))) =
        ∑ d₁ ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (d₁ + 1), ∑ p₁ ∈ Finset.range (p + 1),
          ∑ h₁ ∈ Finset.range (d₁ - p + 1), ∑ q' ∈ Finset.range (n - d₁ + 1),
            ∑ p'₁ ∈ Finset.range (q' + 1), ∑ h'₁ ∈ Finset.range (n - d₁ - q' + 1),
              Term m₁ m₂ h₁ (d₁ - p - h₁) h'₁ (n - d₁ - q' - h'₁) p₁ (p - p₁) p'₁ (q' - p'₁) := by
      refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_; rw [Finset.mem_range] at hd₁
      rw [hadConv_exp m₁ d₁ (by omega), hadConv_exp m₂ (n - d₁) (by omega)]
      simp only [map_sum (qTermBilin m₁ m₂), sum_apply,
        _root_.map_smul (qTermBilin m₁ m₂), smul_apply]
      simp only [map_sum, _root_.map_smul, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun p₁ _ ↦
        Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_congr rfl fun q' _ ↦
          Finset.sum_congr rfl fun p'₁ _ ↦ Finset.sum_congr rfl fun h'₁ _ ↦ by
            dsimp only [Term]; congr 1; simp only [pow_add]; ring
    rw [hexp, Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma',
      Finset.sum_sigma', Finset.sum_sigma']; symm
    refine Finset.sum_filter_of_ne fun y _ hne ↦ ⟨fun h ↦ hne ?_, fun h ↦ hne ?_⟩
    · dsimp only [Term, S, σ]
      rw [h, magnusSigmaAlg_zero_left, magnusSOpPt_zero_right, map_zero, zero_apply, smul_zero]
    · dsimp only [Term, S, σ]
      rw [h, magnusSigmaAlg_zero_left, magnusSOpPt_zero_right, map_zero, smul_zero]
  rw [hLHS]; refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
  rw [hRHS m₁ m₂]
  refine Finset.sum_nbij'
    (fun x ↦ ⟨⟨⟨⟨⟨⟨x.1.1.1.2 + x.1.1.2 + x.1.2 + x.2, x.1.2 + x.2⟩, x.1.2⟩, x.1.1.1.2⟩,
      (x.1.1.1.1.1.1 - x.1.1.1.1.1.2 - x.1.2) + (n - x.1.1.1.1.1.1 - x.1.1.1.1.2 - x.2)⟩,
      x.1.1.1.1.1.1 - x.1.1.1.1.1.2 - x.1.2⟩, x.1.1.1.1.1.2 - x.1.1.1.2⟩)
    (fun y ↦ ⟨⟨⟨⟨⟨⟨y.1.1.1.2 + y.2 + y.1.1.1.1.2 + y.1.2, y.1.1.1.2 + y.2⟩,
      (y.1.1.1.1.1.1 - y.1.1.1.1.1.2 - y.1.1.1.2) + (n - y.1.1.1.1.1.1 - y.1.1.2 - y.2)⟩,
      y.1.1.1.2⟩, y.1.1.1.1.1.1 - y.1.1.1.1.1.2 - y.1.1.1.2⟩, y.1.1.1.1.2⟩,
      y.1.1.1.1.1.2 - y.1.1.1.1.2⟩)
    (fun ⟨⟨⟨⟨⟨⟨r, i₁⟩, i₂⟩, h₁⟩, h₂⟩, p₁⟩, p₂⟩ hx ↦ by
      simp only [L_idx, R_idx, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
        Finset.mem_Icc] at hx ⊢; omega)
    (fun ⟨⟨⟨⟨⟨⟨d₁, p⟩, p₁⟩, h₁⟩, q'⟩, p'₁⟩, h'₁⟩ hy ↦ by
      simp only [L_idx, R_idx, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
        Finset.mem_Icc] at hy ⊢; omega)
    (fun ⟨⟨⟨⟨⟨⟨r, i₁⟩, i₂⟩, h₁⟩, h₂⟩, p₁⟩, p₂⟩ hx ↦ by
      simp only [L_idx, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx; dsimp only
      repeat first | refine Sigma.ext ?_ (heq_of_eq ?_) | (dsimp only; omega) | rfl)
    (fun ⟨⟨⟨⟨⟨⟨d₁, p⟩, p₁⟩, h₁⟩, q'⟩, p'₁⟩, h'₁⟩ hy ↦ by
      simp only [R_idx, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hy; dsimp only
      repeat first | refine Sigma.ext ?_ (heq_of_eq ?_) | (dsimp only; omega) | rfl)
    (fun ⟨⟨⟨⟨⟨⟨r, i₁⟩, i₂⟩, h₁⟩, h₂⟩, p₁⟩, p₂⟩ hx ↦ by
      simp only [L_idx, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx; dsimp only
      rw [show h₁ + h₂ + p₁ + p₂ - (p₁ + p₂) - h₁ = h₂ by omega,
        show n - (h₁ + h₂ + p₁ + p₂) - (r - i₁ - p₁ + (n - r - i₂ - p₂)) - (i₁ - h₁) =
          i₂ - h₂ by omega, show p₁ + p₂ - p₁ = p₂ by omega,
        show r - i₁ - p₁ + (n - r - i₂ - p₂) - (r - i₁ - p₁) = n - r - i₂ - p₂ by omega])

private lemma adConv_single_one {d : ℕ} {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ} (hY0 : Y 0 0 = 0)
    (ε δ c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (i m : ℕ) :
    adConv (fun k ↦ ∑ r ∈ Finset.range (k + 1), (ε ^ r * δ ^ (k - r)) • Y r (k - r)) i
        (fun k ↦ if k = 1 then c • M else 0) (m + 1) =
      ∑ r ∈ Finset.range (m + 1), (c * (ε ^ r * δ ^ (m - r))) • magnusSOpPt Y r (m - r) i M := by
  rw [adConv_eq_sum_magnusSOpPt hY0 ε δ _ i (m + 1), Finset.sum_eq_single m]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show m + 1 - m = 1 by omega]; simp only [↓reduceIte, magnusSOpPt_smul_right, smul_smul]
    congr 1; ring
  · intro p hp hpm; rw [Finset.mem_range] at hp
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [show m + 1 - p ≠ 1 by omega]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h

private lemma hom_magnusSigmaAlg_eq {d q : ℕ} {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hY0 : Y 0 0 = 0) (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (ε δ : ℝ) (N : ℕ)
    {n : ℕ} (hn : n ≤ N) (j : Fin q) :
    (∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) • magnusSigmaAlg Y A_pt r (n - r) j) =
      ∑ i ∈ Finset.range (N + 1), ((bernoulli i : ℝ) / (i.factorial : ℝ)) •
        adConv (fun k ↦ ∑ r ∈ Finset.range (k + 1), (ε ^ r * δ ^ (k - r)) • Y r (k - r)) i
          (fun m ↦ if m = 1 then ε • A_pt j else 0) n := by
  cases n with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, magnusSigmaAlg_zero_left, smul_zero]; symm
    refine Finset.sum_eq_zero fun i _ ↦ by
      rw [adConv_eq_zero_of_lt (by simp [hY0]) (m₀ := 1)
        (fun m hm ↦ by cases m with | zero => simp | succ _ => omega) i (by omega), smul_zero]
  | succ m =>
    simp_rw [adConv_single_one hY0 ε δ ε (A_pt j) _ m, Finset.smul_sum]
    rw [Finset.sum_comm, Finset.sum_range_succ']
    simp only [magnusSigmaAlg_zero_left, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    rw [magnusSigmaAlg_of_pos Y A_pt (Nat.succ_pos r), Finset.smul_sum,
      show r + 1 - 1 = r by omega, show r + 1 + (m + 1 - (r + 1)) = m + 1 by omega,
      show m + 1 - (r + 1) = m - r by omega]
    have hε : ε ^ (r + 1) * δ ^ (m - r) = ε * (ε ^ r * δ ^ (m - r)) := by rw [pow_succ]; ring
    refine (Finset.sum_congr rfl fun i _ ↦ by rw [smul_comm, hε]).trans ?_
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [magnusSOpPt_eq_zero_of_lt Y (by omega), smul_zero, smul_zero]

private lemma hom_magnusMuAlg_B_eq {d : ℕ} {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hY0 : Y 0 0 = 0) (B_pt : Matrix (Fin d) (Fin d) ℝ) (ε δ : ℝ) (N : ℕ)
    {n : ℕ} (hn : n ≤ N) :
    (∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) •
        (if n - r = 0 then 0 else ∑ i ∈ Finset.range (r + (n - r)),
            ((bernoulli i : ℝ) / (i.factorial : ℝ)) • magnusSOpPt Y r (n - r - 1) i B_pt)) =
      ∑ i ∈ Finset.range (N + 1), ((bernoulli i : ℝ) / (i.factorial : ℝ)) •
        adConv (fun k ↦ ∑ r ∈ Finset.range (k + 1), (ε ^ r * δ ^ (k - r)) • Y r (k - r)) i
          (fun m ↦ if m = 1 then δ • B_pt else 0) n := by
  cases n with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, ↓reduceIte, smul_zero]; symm
    refine Finset.sum_eq_zero fun i _ ↦ by
      rw [adConv_eq_zero_of_lt (by simp [hY0]) (m₀ := 1)
        (fun m hm ↦ by cases m with | zero => simp | succ _ => omega) i (by omega), smul_zero]
  | succ m =>
    simp_rw [adConv_single_one hY0 ε δ δ B_pt _ m, Finset.smul_sum]
    rw [Finset.sum_comm, Finset.sum_range_succ]
    simp only [Nat.sub_self, ↓reduceIte, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), show r + (m + 1 - r) = m + 1 by omega,
      show m + 1 - r - 1 = m - r by omega, Finset.smul_sum]
    have hδ : ε ^ r * δ ^ (m + 1 - r) = δ * (ε ^ r * δ ^ (m - r)) := by
      rw [show m + 1 - r = (m - r) + 1 by omega, pow_succ]; ring
    refine (Finset.sum_congr rfl fun i _ ↦ by rw [smul_comm, hδ]).trans ?_
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [magnusSOpPt_eq_zero_of_lt Y (by omega), smul_zero, smul_zero]

private lemma hom_magnusMuAlg_Q_eq {d q : ℕ} {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hY0 : Y 0 0 = 0) (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (ε δ : ℝ) (N : ℕ)
    {n : ℕ} (hn : n ≤ N) (j : Fin q) :
    (∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) •
        (if r < 2 then 0 else ∑ i ∈ Finset.range (r + (n - r) - 1),
          ((bernoulli i : ℝ) / (i.factorial : ℝ)) • ∑ q₁ ∈ Finset.Icc 2 r,
            ∑ q₂ ∈ Finset.range (n - r + 1),
              magnusSOpPt Y (r - q₁) (n - r - q₂) i (magnusQAlg Y A_pt q₁ q₂ j))) =
      ∑ i ∈ Finset.range (N + 1), ((bernoulli i : ℝ) / (i.factorial : ℝ)) •
        adConv (fun k ↦ ∑ r ∈ Finset.range (k + 1), (ε ^ r * δ ^ (k - r)) • Y r (k - r)) i
          (fun m ↦ ∑ q₁ ∈ Finset.range (m + 1),
            (ε ^ q₁ * δ ^ (m - q₁)) • magnusQAlg Y A_pt q₁ (m - q₁) j) n := by
  let S := magnusSOpPt Y; let Q := fun a b ↦ magnusQAlg Y A_pt a b j
  set Q_h := fun m ↦ ∑ q₁ ∈ Finset.range (m + 1), (ε ^ q₁ * δ ^ (m - q₁)) • Q q₁ (m - q₁)
  have hLHS : (∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) •
        (if r < 2 then 0 else ∑ i ∈ Finset.range (r + (n - r) - 1),
          ((bernoulli i : ℝ) / (i.factorial : ℝ)) • ∑ q₁ ∈ Finset.Icc 2 r,
            ∑ q₂ ∈ Finset.range (n - r + 1), S (r - q₁) (n - r - q₂) i (Q q₁ q₂))) =
      ∑ i ∈ Finset.range (N + 1), ((bernoulli i : ℝ) / (i.factorial : ℝ)) •
        ∑ r ∈ Finset.Icc 2 n, ∑ q₁ ∈ Finset.Icc 2 r, ∑ q₂ ∈ Finset.range (n - r + 1),
          (ε ^ r * δ ^ (n - r)) • S (r - q₁) (n - r - q₂) i (Q q₁ q₂) := by
    have h1 : (∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) •
          (if r < 2 then 0 else ∑ i ∈ Finset.range (r + (n - r) - 1),
            ((bernoulli i : ℝ) / (i.factorial : ℝ)) • ∑ q₁ ∈ Finset.Icc 2 r,
              ∑ q₂ ∈ Finset.range (n - r + 1), S (r - q₁) (n - r - q₂) i (Q q₁ q₂))) =
        ∑ r ∈ Finset.Icc 2 n, ∑ i ∈ Finset.range (N + 1),
          ((bernoulli i : ℝ) / (i.factorial : ℝ)) • (ε ^ r * δ ^ (n - r)) •
            ∑ q₁ ∈ Finset.Icc 2 r, ∑ q₂ ∈ Finset.range (n - r + 1),
              S (r - q₁) (n - r - q₂) i (Q q₁ q₂) := by
      rw [← Finset.sum_subset (show Finset.Icc 2 n ⊆ Finset.range (n + 1) from
        fun r hr ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega)]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_Icc] at hr
        rw [ite_eq_right_iff.mpr (by omega), Finset.smul_sum]
        refine (Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _).trans ?_
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
        rw [Finset.mem_range, not_lt] at hi
        rw [Finset.sum_eq_zero fun q₁ hq₁ ↦ Finset.sum_eq_zero fun q₂ hq₂ ↦ by
          rw [Finset.mem_Icc] at hq₁; rw [Finset.mem_range] at hq₂
          exact magnusSOpPt_eq_zero_of_lt Y (by omega) _, smul_zero, smul_zero]
      · intro r hr hnot; simp only [Finset.mem_range, Finset.mem_Icc] at hr hnot
        simp [show r < 2 by omega]
    rw [h1, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.smul_sum]
  rw [hLHS]; refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  rw [adConv_eq_sum_magnusSOpPt hY0 ε δ Q_h i n]
  have hRHS_exp : (∑ p ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (p + 1),
        (ε ^ s * δ ^ (p - s)) • S s (p - s) i (Q_h (n - p))) =
      ∑ p ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (p + 1),
        ∑ q₁ ∈ Finset.Icc 2 (n - p), (ε ^ (s + q₁) * δ ^ (n - (s + q₁))) •
          S s (p - s) i (Q q₁ (n - p - q₁)) := by
    refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hp hs
    let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      { toFun := S s (p - s) i, map_add' := magnusSOpPt_add_right Y s (p - s) i,
        map_smul' := magnusSOpPt_smul_right Y s (p - s) i }
    rw [show S s (p - s) i (Q_h (n - p)) = ∑ q₁ ∈ Finset.range (n - p + 1),
        (ε ^ q₁ * δ ^ (n - p - q₁)) • S s (p - s) i (Q q₁ (n - p - q₁)) from
      (map_sum L _ _).trans (Finset.sum_congr rfl fun _ _ ↦ L.map_smul _ _), Finset.smul_sum,
      ← Finset.sum_subset (show Finset.Icc 2 (n - p) ⊆ Finset.range (n - p + 1) from
        fun q₁ hq₁ ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hq₁ ⊢; omega)]
    · refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_; rw [Finset.mem_Icc] at hq₁; rw [smul_smul]
      congr 1; rw [show n - (s + q₁) = (p - s) + (n - p - q₁) by omega, pow_add, pow_add]; ring
    · intro q₁ hq₁ hnot; simp only [Finset.mem_range, Finset.mem_Icc] at hq₁ hnot; dsimp only [S, Q]
      rw [magnusQAlg_eq_zero_of_lt_two Y A_pt (by omega), magnusSOpPt_zero_right, smul_zero,
        smul_zero]
  rw [hRHS_exp, Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨⟨(x.1.1 - x.1.2) + (n - x.1.1 - x.2), x.1.1 - x.1.2⟩, x.1.2⟩)
    (fun y ↦ ⟨⟨y.1.2 + y.2, y.2⟩, n - y.1.1 - y.2⟩)
    (fun ⟨⟨r, q₁⟩, q₂⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega)
    (fun ⟨⟨p, s⟩, q₁⟩ hy ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hy ⊢; omega)
    (fun ⟨⟨r, q₁⟩, q₂⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx; dsimp only
      repeat first | refine Sigma.ext ?_ (heq_of_eq ?_) | (dsimp only; omega) | rfl)
    (fun ⟨⟨p, s⟩, q₁⟩ hy ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hy; dsimp only
      repeat first | refine Sigma.ext ?_ (heq_of_eq ?_) | (dsimp only; omega) | rfl)
    (fun ⟨⟨r, q₁⟩, q₂⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx; dsimp only
      rw [show r - q₁ + q₁ = r by omega,
        show r - q₁ + (n - r - q₂) - (r - q₁) = n - r - q₂ by omega,
        show n - (r - q₁ + (n - r - q₂)) - q₁ = q₂ by omega])

private lemma ddExpOp_trunc_tail_le {d : ℕ} {u K_maj r_max B_U : ℝ}
    (hu0 : 0 ≤ u) (hK : 0 ≤ K_maj) (hB : 0 ≤ B_U) {Y_sum U : Matrix (Fin d) (Fin d) ℝ}
    (hY_u : ‖Y_sum‖ ≤ u * K_maj) (hY_r : ‖Y_sum‖ ≤ r_max) (hU : ‖U‖ ≤ B_U) (N : ℕ) :
    ‖ddExpOp ℝ Y_sum U U - ∑ m₁ ∈ Finset.range (N + 1), ∑ m₂ ∈ Finset.range (N + 1),
        qTermBilin m₁ m₂ (adPow ℝ Y_sum m₁ U) (adPow ℝ Y_sum m₂ U)‖ ≤
      3 * (2 * K_maj) ^ (N + 1) * Real.exp (2 * max (2 * r_max) 1) * B_U ^ 2 * u ^ (N + 1) := by
  set ρ := max (2 * r_max) 1
  have h2Yr : 2 * ‖Y_sum‖ ≤ ρ := (show 2 * ‖Y_sum‖ ≤ 2 * r_max by linarith).trans (le_max_left _ _)
  have ha (k : ℕ) : ‖adPow ℝ Y_sum k U‖ ≤ (2 * ‖Y_sum‖) ^ k * B_U :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (norm_adPow_le Y_sum k) hU (norm_nonneg _) (by positivity))
  have hf_le (k : ℕ) : ((k + 1).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))
  let termA (m₁ m₂ : ℕ) := (((m₁ + 1).factorial : ℝ)⁻¹ • adPow ℝ Y_sum m₁ U) *
    (((m₂ + 1).factorial : ℝ)⁻¹ • adPow ℝ Y_sum m₂ U)
  let termB (m₁ m₂ : ℕ) := (((m₁ + m₂ + 2) * (m₁ + 1).factorial * m₂.factorial : ℕ) : ℝ)⁻¹ •
    matComm (adPow ℝ Y_sum m₁ U) (adPow ℝ Y_sum m₂ U)
  have hA_le (m₁ m₂ : ℕ) : ‖termA m₁ m₂‖ ≤
      ((2 * ‖Y_sum‖) ^ (m₁ + m₂) / ((m₁.factorial : ℝ) * (m₂.factorial : ℝ))) * B_U ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul (mul_le_mul (hf_le m₁) (ha m₁) (norm_nonneg _) (by positivity))
      (mul_le_mul (hf_le m₂) (ha m₂) (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans_eq (by rw [pow_add]; field_simp)
  have hB_le (m₁ m₂ : ℕ) : ‖termB m₁ m₂‖ ≤
      2 * ((2 * ‖Y_sum‖) ^ (m₁ + m₂) / ((m₁.factorial : ℝ) * (m₂.factorial : ℝ))) * B_U ^ 2 := by
    have hfac3 : (m₁.factorial : ℝ) * (m₂.factorial : ℝ) ≤
        (((m₁ + m₂ + 2) * (m₁ + 1).factorial * m₂.factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right _
        ((Nat.factorial_le (Nat.le_succ m₁)).trans (Nat.le_mul_of_pos_left _ (by omega)))
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul (inv_anti₀ (by positivity) hfac3)
      ((norm_matComm_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (ha m₁) zero_le_two)
        (ha m₂) (norm_nonneg _) (by positivity)))
      (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; field_simp)
  let q_pt (p : ℕ × ℕ) := qTermBilin p.1 p.2 (adPow ℝ Y_sum p.1 U) (adPow ℝ Y_sum p.2 U)
  have hterm_le (m₁ m₂ : ℕ) : ‖q_pt (m₁, m₂)‖ ≤
      3 * ((2 * ‖Y_sum‖) ^ (m₁ + m₂) / ((m₁.factorial : ℝ) * (m₂.factorial : ℝ))) * B_U ^ 2 := by
    dsimp only [q_pt]; rw [qTermBilin_apply]
    linarith [norm_add_le (termA m₁ m₂) (termB m₁ m₂), hA_le m₁ m₂, hB_le m₁ m₂]
  have hmaj_sum :
      Summable (fun p : ℕ × ℕ ↦ (ρ ^ p.1 / p.1.factorial) * (ρ ^ p.2 / p.2.factorial)) :=
    (Real.summable_pow_div_factorial ρ).mul_of_nonneg (Real.summable_pow_div_factorial ρ)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hpow_fac (c : ℝ) (hc : 0 ≤ c) (p : ℕ × ℕ) :
      c * ((2 * ‖Y_sum‖) ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * B_U ^ 2 ≤
        c * B_U ^ 2 * ((ρ ^ p.1 / p.1.factorial) * (ρ ^ p.2 / p.2.factorial)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h2Yr (p.1 + p.2)) (by positivity)) hc)
      (by positivity)).trans_eq (by rw [pow_add ρ p.1 p.2]; field_simp)
  have h1_sum : Summable (fun p : ℕ × ℕ ↦ termA p.1 p.2) :=
    Summable.of_norm_bounded (hmaj_sum.mul_left (1 * B_U ^ 2)) fun p ↦
      (hA_le p.1 p.2).trans (by simpa using hpow_fac 1 zero_le_one p)
  have h2_sum : Summable (fun p : ℕ × ℕ ↦ termB p.1 p.2) :=
    Summable.of_norm_bounded (hmaj_sum.mul_left (2 * B_U ^ 2)) fun p ↦
      (hB_le p.1 p.2).trans (hpow_fac 2 zero_le_two p)
  have hq_norm_sum : Summable (fun p : ℕ × ℕ ↦ ‖q_pt p‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ (hterm_le p.1 p.2).trans (hpow_fac 3 (by positivity) p))
      (hmaj_sum.mul_left (3 * B_U ^ 2))
  rw [show ddExpOp ℝ Y_sum U U = ∑' p : ℕ × ℕ, q_pt p by
    rw [ddExpOp_apply_eq_tsum, ← h1_sum.tsum_prod, ← h2_sum.tsum_prod, ← h1_sum.tsum_add h2_sum]
    exact tsum_congr fun p ↦ (qTermBilin_apply p.1 p.2 _ _).symm, ← Finset.sum_product']
  set S : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hfin : Summable (fun p : ℕ × ℕ ↦ if p ∈ S then q_pt p else 0) :=
    summable_of_ne_finset_zero fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp
  rw [show (∑ p ∈ S, qTermBilin p.1 p.2 (adPow ℝ Y_sum p.1 U) (adPow ℝ Y_sum p.2 U)) =
      ∑' p : ℕ × ℕ, if p ∈ S then q_pt p else 0 from ((tsum_eq_sum fun p hp ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hp).trans (Finset.sum_congr rfl fun p hp ↦ by
          simp [hp, q_pt])).symm, ← hq_norm_sum.of_norm.tsum_sub hfin,
    tsum_congr (fun p ↦ show q_pt p - (if p ∈ S then q_pt p else 0) =
      if p ∈ S then 0 else q_pt p by split_ifs <;> simp)]
  have htail_norm : Summable (fun p : ℕ × ℕ ↦ ‖if p ∈ S then 0 else q_pt p‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ by split_ifs <;> simp) hq_norm_sum
  refine (norm_tsum_le_tsum_norm htail_norm).trans ?_
  set C_tail := 3 * (2 * K_maj) ^ (N + 1) * B_U ^ 2 * u ^ (N + 1)
  have hle_p (p : ℕ × ℕ) : ‖if p ∈ S then 0 else q_pt p‖ ≤
      C_tail * ((ρ ^ p.1 / p.1.factorial) * (ρ ^ p.2 / p.2.factorial)) := by
    split_ifs with hp
    · simp only [norm_zero]; positivity
    · have hge : N + 1 ≤ p.1 + p.2 := by
        simp only [S, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp; omega
      have hpow : (2 * ‖Y_sum‖) ^ (p.1 + p.2) ≤
          (2 * K_maj) ^ (N + 1) * u ^ (N + 1) * ρ ^ (p.1 + p.2) := by
        nth_rw 1 [← Nat.add_sub_of_le hge, pow_add]
        exact mul_le_mul ((pow_le_pow_left₀ (by positivity)
            (by linarith : 2 * ‖Y_sum‖ ≤ 2 * (u * K_maj)) _).trans_eq (by rw [← mul_pow]; ring))
          ((pow_le_pow_left₀ (by positivity) h2Yr _).trans
            (pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le _ _))) (by positivity) (by positivity)
      refine (hterm_le p.1 p.2).trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hpow (by positivity)) (by positivity))
        (by positivity)).trans_eq ?_
      dsimp only [C_tail]; rw [pow_add ρ p.1 p.2]; field_simp
  refine (Summable.tsum_le_tsum hle_p htail_norm (hmaj_sum.mul_left C_tail)).trans ?_
  rw [tsum_mul_left, hmaj_sum.tsum_prod]; simp_rw [tsum_mul_left]; rw [tsum_mul_right]
  rw [show (∑' k : ℕ, ρ ^ k / (k.factorial : ℝ)) = Real.exp ρ by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div], ← Real.exp_add,
    show ρ + ρ = 2 * ρ by ring]; dsimp only [C_tail]; exact le_of_eq (by ring)

/-- Uniform bivariate Taylor-remainder bound matching `magnusSigmaCoeff` and `magnusMuCoeff` up to
total degree `N`: the constant `C` depends only on `(q, R, K_maj, r_max, M_A, M_B, N)` and holds
uniformly over all coefficient families `(Y, A_pt, B_pt)` satisfying the majorant bound on
`|ε|, |δ| ≤ R` and spectral-norm bound `‖Y_sum‖ ≤ r_max < π`. -/
theorem exists_magnusAlg_taylor_remainder_bound_of_norm_le {d q : ℕ} {R K_maj r_max M_A M_B : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K_maj) (hr0 : 0 ≤ r_max) (hr_pi : r_max < Real.pi)
    (hMA : 0 ≤ M_A) (hMB : 0 ≤ M_B) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
        (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (B_pt : Matrix (Fin d) (Fin d) ℝ),
        Y 0 0 = 0 →
        Summable (fun p : ℕ × ℕ ↦ ‖Y p.1 p.2‖ * R ^ (p.1 + p.2)) →
        (∑' p : ℕ × ℕ, ‖Y p.1 p.2‖ * R ^ (p.1 + p.2)) ≤ K_maj →
        (∀ j, ‖A_pt j‖ ≤ M_A) → ‖B_pt‖ ≤ M_B →
        ∀ ε δ : ℝ, |ε| ≤ R → |δ| ≤ R →
          let Y_sum := ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) • Y r (n - r)
          ‖Y_sum‖ ≤ r_max →
          (∀ j : Fin q,
            ‖magnusSigmaCoeff ℝ ε (A_pt j) Y_sum -
              ∑ n ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (n + 1),
                (ε ^ r * δ ^ (n - r)) • magnusSigmaAlg Y A_pt r (n - r) j‖ ≤
              C * (|ε| + |δ|) ^ (N + 1)) ∧
          ‖magnusMuCoeff ℝ ε δ A_pt B_pt Y_sum -
            ∑ n ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (n + 1),
              (ε ^ r * δ ^ (n - r)) • magnusMuAlg Y A_pt B_pt r (n - r)‖ ≤
            C * (|ε| + |δ|) ^ (N + 1) := by
  set ρ := max (2 * r_max) 1
  set C_inv : ℝ := ∑' k : ℕ, (|(bernoulli k : ℝ)| / k.factorial) * (2 * r_max) ^ k
  set C_bern_N : ℝ :=
    ∑ i ∈ Finset.range (N + 1), (|(bernoulli i : ℝ)| / i.factorial) * (2 * K_maj) ^ i
  set C_approx : ℝ :=
    C_bern_N + (2 * K_maj) ^ (N + 1) * (∑' k : ℕ, (|(bernoulli k : ℝ)| / k.factorial) * ρ ^ k)
  set B_σ : ℝ := C_bern_N * (R * M_A); set M_σ : ℝ := R * C_inv * M_A
  set C_σ : ℝ := C_approx * (R * M_A)
  set B_Q : ℝ := ∑ m₁ ∈ Finset.range (N + 1), ∑ m₂ ∈ Finset.range (N + 1),
    3 * ((2 * K_maj) ^ m₁ * B_σ) * ((2 * K_maj) ^ m₂ * B_σ)
  set C_Q_tail : ℝ := 3 * (2 * K_maj) ^ (N + 1) * Real.exp (2 * ρ) * B_σ ^ 2
  set C_Q_diff : ℝ := 3 * Real.exp (4 * r_max) * (M_σ + B_σ) * C_σ
  set C_u : ℝ := max C_σ (C_approx * (R * M_B) +
    (2⁻¹ : ℝ) * (q : ℝ) * (C_inv * (C_Q_diff + C_Q_tail) + C_approx * B_Q))
  have hC_inv : 0 ≤ C_inv := tsum_nonneg fun _ ↦ by positivity
  have hC_bern : 0 ≤ C_bern_N := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC_approx : 0 ≤ C_approx :=
    add_nonneg hC_bern (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))
  have ⟨hB_σ, hC_σ⟩ : 0 ≤ B_σ ∧ 0 ≤ C_σ := ⟨by positivity, by positivity⟩
  have hB_Q : 0 ≤ B_Q := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC_u : 0 ≤ C_u := hC_σ.trans (le_max_left _ _)
  refine ⟨C_u / R ^ (N + 1), by positivity, ?_⟩
  intro Y A_pt B_pt hY0 hY_sum hY_le hA_le hB_le ε δ hε hδ Y_sum hY_rmax
  set u : ℝ := max (|ε| / R) (|δ| / R)
  have hu0 : 0 ≤ u := le_trans (by positivity) (le_max_left _ _)
  have hu1 : u ≤ 1 := max_le ((div_le_one hR).mpr hε) ((div_le_one hR).mpr hδ)
  have hεu : |ε| ≤ R * u := ((div_le_iff₀ hR).mp (le_max_left _ _)).trans_eq (mul_comm _ _)
  have hδu : |δ| ≤ R * u := ((div_le_iff₀ hR).mp (le_max_right _ _)).trans_eq (mul_comm _ _)
  have hC_step (x : ℝ) (hx : x ≤ C_u * u ^ (N + 1)) :
      x ≤ C_u / R ^ (N + 1) * (|ε| + |δ|) ^ (N + 1) := by
    have hu_le : u ≤ (|ε| + |δ|) / R := max_le
      (div_le_div_of_nonneg_right (by linarith [abs_nonneg δ]) hR.le)
      (div_le_div_of_nonneg_right (by linarith [abs_nonneg ε]) hR.le)
    exact hx.trans ((mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hu0 hu_le (N + 1)).trans_eq (div_pow _ _ _)) hC_u).trans_eq (by ring))
  set Y_h := fun k ↦ ∑ r ∈ Finset.range (k + 1), (ε ^ r * δ ^ (k - r)) • Y r (k - r)
  set α_Y := fun k ↦ ∑ r ∈ Finset.range (k + 1), ‖Y r (k - r)‖ * R ^ k
  have hY_graded : HasGradedBound u Y_h α_Y K_maj := hasGradedBound_hom_Y hR hY_sum hY_le
  have hα0 : α_Y 0 = 0 := by simp [α_Y, hY0]
  have hY_u : ‖Y_sum‖ ≤ u * K_maj := hY_graded.norm_tsum_le_mul_of_zero hu0 hu1 hα0
  have hσ_all (j : Fin q) :
      ‖magnusSigmaCoeff ℝ ε (A_pt j) Y_sum -
        ∑ n ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (n + 1),
          (ε ^ r * δ ^ (n - r)) • magnusSigmaAlg Y A_pt r (n - r) j‖ ≤ C_σ * u ^ (N + 1) ∧
      ∃ β_σ : ℕ → ℝ, HasGradedBound u (fun m ↦ if m ≤ N then
          ∑ r ∈ Finset.range (m + 1), (ε ^ r * δ ^ (m - r)) • magnusSigmaAlg Y A_pt r (m - r) j
        else 0) β_σ B_σ := by
    let G_A : ℕ → Matrix (Fin d) (Fin d) ℝ := fun m ↦ if m = 1 then ε • A_pt j else 0
    have hGA_gr := hasGradedBound_single_one hR hMA hεu (hA_le j)
    have happrox := dExpInvOp_graded_approx hu0 hu1 hK hr_pi hY_graded hα0 hY_rmax
      (by positivity : 0 ≤ R * M_A) hGA_gr N
    rw [show (∑' m, G_A m) = ε • A_pt j by simp [G_A, tsum_ite_eq], _root_.map_smul,
      Finset.sum_congr rfl fun n hn ↦ (hom_magnusSigmaAlg_eq hY0 A_pt ε δ N
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) j).symm] at happrox
    refine ⟨happrox, ?_⟩
    choose γ hγ _ using fun i ↦ adConv_graded_and_tsum hu0 hu1 hK hY_graded hGA_gr i
    let β_σ : ℕ → ℝ := fun m ↦ if m ≤ N then
      ∑ i ∈ Finset.range (N + 1), (|(bernoulli i : ℝ)| / i.factorial) * γ i m else 0
    have hβ_zero : ∀ m ∉ Finset.range (N + 1), β_σ m = 0 := fun m hm ↦ by
      simp only [Finset.mem_range, not_lt] at hm; simp [β_σ, show ¬ m ≤ N by omega]
    refine ⟨β_σ, fun m ↦ by dsimp only [β_σ]; split_ifs <;>
        [exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) ((hγ i).1 m); exact le_rfl],
      summable_of_ne_finset_zero hβ_zero, ?_, ?_⟩
    · rw [tsum_eq_sum hβ_zero, Finset.sum_congr rfl fun m hm ↦ show β_σ m =
          ∑ i ∈ Finset.range (N + 1), (|(bernoulli i : ℝ)| / i.factorial) * γ i m by
          simp [β_σ, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)], Finset.sum_comm]
      rw [Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm,
        show B_σ = ∑ i ∈ Finset.range (N + 1), (|(bernoulli i : ℝ)| / i.factorial) *
          ((2 * K_maj) ^ i * (R * M_A)) by
          dsimp only [B_σ, C_bern_N]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (((hγ i).2.1.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ (hγ i).1 _).trans (hγ i).2.2.1)
        (by positivity)
    · intro m; dsimp only [β_σ]; split_ifs with hm
      · rw [hom_magnusSigmaAlg_eq hY0 A_pt ε δ N hm j, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (by positivity : 0 < (i.factorial : ℝ)), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hγ i).2.2.2 m) (by positivity)
      · simp
  refine ⟨fun j ↦ hC_step _ ((hσ_all j).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by positivity))), hC_step _ ?_⟩
  let B_poly := ∑ n ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) •
    (if n - r = 0 then 0 else ∑ i ∈ Finset.range (r + (n - r)),
      ((bernoulli i : ℝ) / (i.factorial : ℝ)) • magnusSOpPt Y r (n - r - 1) i B_pt)
  let Q_poly (j : Fin q) := ∑ n ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (n + 1),
    (ε ^ r * δ ^ (n - r)) • (if r < 2 then 0 else ∑ i ∈ Finset.range (r + (n - r) - 1),
      ((bernoulli i : ℝ) / (i.factorial : ℝ)) • ∑ q₁ ∈ Finset.Icc 2 r,
        ∑ q₂ ∈ Finset.range (n - r + 1),
          magnusSOpPt Y (r - q₁) (n - r - q₂) i (magnusQAlg Y A_pt q₁ q₂ j))
  have hB_approx :
      ‖dExpInvOp ℝ Y_sum (δ • B_pt) - B_poly‖ ≤ C_approx * (R * M_B) * u ^ (N + 1) := by
    have happrox := dExpInvOp_graded_approx hu0 hu1 hK hr_pi hY_graded hα0 hY_rmax
      (by positivity : 0 ≤ R * M_B) (hasGradedBound_single_one hR hMB hδu hB_le) N
    rw [show (∑' m : ℕ, if m = 1 then δ • B_pt else 0) = δ • B_pt by simp [tsum_ite_eq],
      Finset.sum_congr rfl fun n hn ↦ (hom_magnusMuAlg_B_eq hY0 B_pt ε δ N
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).symm] at happrox; exact happrox
  have hQj_approx (j : Fin q) : ‖dExpInvOp ℝ Y_sum (ddExpOp ℝ Y_sum
        (magnusSigmaCoeff ℝ ε (A_pt j) Y_sum) (magnusSigmaCoeff ℝ ε (A_pt j) Y_sum)) - Q_poly j‖ ≤
      (C_inv * (C_Q_diff + C_Q_tail) + C_approx * B_Q) * u ^ (N + 1) := by
    set σ_ex := magnusSigmaCoeff ℝ ε (A_pt j) Y_sum
    let σ_tr : ℕ → Matrix (Fin d) (Fin d) ℝ := fun m ↦ if m ≤ N then
      ∑ r ∈ Finset.range (m + 1), (ε ^ r * δ ^ (m - r)) • magnusSigmaAlg Y A_pt r (m - r) j else 0
    set σ_po := ∑' m, σ_tr m
    have hσ_po_eq : σ_po = ∑ m ∈ Finset.range (N + 1),
        ∑ r ∈ Finset.range (m + 1), (ε ^ r * δ ^ (m - r)) • magnusSigmaAlg Y A_pt r (m - r) j := by
      dsimp only [σ_po]
      rw [tsum_eq_sum (s := Finset.range (N + 1)) fun m hm ↦ by
        simp only [Finset.mem_range, not_lt] at hm; simp [σ_tr, show ¬ m ≤ N by omega]]
      exact Finset.sum_congr rfl fun m hm ↦ by
        simp [σ_tr, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)]
    obtain ⟨hσ_rem, β_σ, hσ_gr⟩ := hσ_all j; rw [← hσ_po_eq] at hσ_rem
    have hσ_po_le : ‖σ_po‖ ≤ B_σ := hσ_gr.norm_tsum_le hu0 hu1
    have hσ_ex_le : ‖σ_ex‖ ≤ M_σ :=
      (norm_magnusSigmaCoeff_le_of_norm_le ε (A_pt j) hY_rmax hr_pi).trans <| by
        rw [Real.norm_eq_abs]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hε hC_inv) (hA_le j) (norm_nonneg _)
          (by positivity)
    have hdd_diff : ‖ddExpOp ℝ Y_sum σ_ex σ_ex - ddExpOp ℝ Y_sum σ_po σ_po‖ ≤
        C_Q_diff * u ^ (N + 1) := by
      rw [show ddExpOp ℝ Y_sum σ_ex σ_ex - ddExpOp ℝ Y_sum σ_po σ_po =
          ddExpOp ℝ Y_sum (σ_ex - σ_po) σ_ex + ddExpOp ℝ Y_sum σ_po (σ_ex - σ_po) by
        simp only [map_sub, sub_apply]; abel]
      have hexp : Real.exp (4 * ‖Y_sum‖) ≤ Real.exp (4 * r_max) := Real.exp_le_exp.mpr (by linarith)
      refine (norm_add_le _ _).trans ((add_le_add
        ((norm_ddExpOp_apply_le Y_sum (σ_ex - σ_po) σ_ex).trans <| mul_le_mul (mul_le_mul
          (mul_le_mul_of_nonneg_left hexp (by positivity)) hσ_rem (norm_nonneg _) (by positivity))
          hσ_ex_le (norm_nonneg _) (by positivity))
        ((norm_ddExpOp_apply_le Y_sum σ_po (σ_ex - σ_po)).trans <| mul_le_mul (mul_le_mul
          (mul_le_mul_of_nonneg_left hexp (by positivity)) hσ_po_le (norm_nonneg _) (by positivity))
          hσ_rem (norm_nonneg _) (by positivity))).trans_eq ?_); dsimp only [C_Q_diff]; ring
    have hdd_tail := ddExpOp_trunc_tail_le hu0 hK hB_σ hY_u hY_rmax hσ_po_le N
    choose γ_ad hγ_ad hsum_ad using fun m ↦ adConv_graded_and_tsum hu0 hu1 hK hY_graded hσ_gr m
    choose γ_q hγ_q hsum_q using fun m₁ m₂ ↦
      bilinear_conv_graded_and_tsum hu0 hu1 (qTermBilin m₁ m₂) (by norm_num : (0 : ℝ) ≤ 3)
        (norm_qTermBilin_le m₁ m₂) (by positivity : 0 ≤ (2 * K_maj) ^ m₁ * B_σ)
        (hγ_ad m₁) (hγ_ad m₂)
    let Q_conv : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n ↦
      ∑ m₁ ∈ Finset.range (N + 1), ∑ m₂ ∈ Finset.range (N + 1), ∑ d₁ ∈ Finset.range (n + 1),
        qTermBilin m₁ m₂ (adConv Y_h m₁ σ_tr d₁) (adConv Y_h m₂ σ_tr (n - d₁))
    let β_Q : ℕ → ℝ := fun n ↦ ∑ m₁ ∈ Finset.range (N + 1), ∑ m₂ ∈ Finset.range (N + 1), γ_q m₁ m₂ n
    have hQ_conv_gr : HasGradedBound u Q_conv β_Q B_Q := by
      refine ⟨fun n ↦ Finset.sum_nonneg fun m₁ _ ↦ Finset.sum_nonneg fun m₂ _ ↦ (hγ_q m₁ m₂).1 n,
        summable_sum fun m₁ _ ↦ summable_sum fun m₂ _ ↦ (hγ_q m₁ m₂).2.1, ?_, fun n ↦ ?_⟩
      · rw [Summable.tsum_finsetSum fun m₁ _ ↦ summable_sum fun m₂ _ ↦ (hγ_q m₁ m₂).2.1]
        exact Finset.sum_le_sum fun m₁ _ ↦ by
          rw [Summable.tsum_finsetSum fun m₂ _ ↦ (hγ_q m₁ m₂).2.1]
          exact Finset.sum_le_sum fun m₂ _ ↦ (hγ_q m₁ m₂).2.2.1
      · refine (norm_sum_le _ _).trans ?_; dsimp only [β_Q]; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun m₁ _ ↦ (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun m₂ _ ↦ (hγ_q m₁ m₂).2.2.2 n
    have hQ_conv_tsum : (∑' n, Q_conv n) = ∑ m₁ ∈ Finset.range (N + 1), ∑ m₂ ∈ Finset.range (N + 1),
        qTermBilin m₁ m₂ (adPow ℝ Y_sum m₁ σ_po) (adPow ℝ Y_sum m₂ σ_po) := by
      rw [Summable.tsum_finsetSum fun m₁ _ ↦
          summable_sum fun m₂ _ ↦ ((hγ_q m₁ m₂).summable_norm hu0 hu1).of_norm]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Summable.tsum_finsetSum fun m₂ _ ↦ ((hγ_q m₁ m₂).summable_norm hu0 hu1).of_norm]
      exact Finset.sum_congr rfl fun m₂ _ ↦ by rw [hsum_q m₁ m₂, hsum_ad m₁, hsum_ad m₂]
    have hQ_inv := dExpInvOp_graded_approx hu0 hu1 hK hr_pi hY_graded hα0 hY_rmax hB_Q hQ_conv_gr N
    rw [show (∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1),
        ((bernoulli i : ℝ) / (i.factorial : ℝ)) • adConv Y_h i Q_conv n) = Q_poly j by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [hom_magnusMuAlg_Q_eq hY0 A_pt ε δ N (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) j]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
      rw [adConv_eq_sum_magnusSOpPt hY0 ε δ Q_conv i n, adConv_eq_sum_magnusSOpPt hY0 ε δ _ i n]
      refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mem_range] at hp hn; dsimp only [Q_conv]
      rw [← hom_magnusQAlg_eq hY0 A_pt ε δ N (by omega) j]] at hQ_inv
    rw [show dExpInvOp ℝ Y_sum (ddExpOp ℝ Y_sum σ_ex σ_ex) - Q_poly j =
        dExpInvOp ℝ Y_sum ((ddExpOp ℝ Y_sum σ_ex σ_ex - ddExpOp ℝ Y_sum σ_po σ_po) +
          (ddExpOp ℝ Y_sum σ_po σ_po - ∑' n, Q_conv n)) +
        (dExpInvOp ℝ Y_sum (∑' n, Q_conv n) - Q_poly j) by simp only [map_add, map_sub]; abel]
    have hsum_dd : ‖(ddExpOp ℝ Y_sum σ_ex σ_ex - ddExpOp ℝ Y_sum σ_po σ_po) +
          (ddExpOp ℝ Y_sum σ_po σ_po - ∑' n, Q_conv n)‖ ≤
        (C_Q_diff + C_Q_tail) * u ^ (N + 1) :=
      (norm_add_le _ _).trans (by
        rw [hQ_conv_tsum]
        have hdd_tail' : ‖ddExpOp ℝ Y_sum σ_po σ_po - ∑ m₁ ∈ Finset.range (N + 1),
            ∑ m₂ ∈ Finset.range (N + 1), qTermBilin m₁ m₂ (adPow ℝ Y_sum m₁ σ_po)
              (adPow ℝ Y_sum m₂ σ_po)‖ ≤ C_Q_tail * u ^ (N + 1) := hdd_tail
        linarith [hdd_diff, hdd_tail'])
    have hfirst : ‖dExpInvOp ℝ Y_sum ((ddExpOp ℝ Y_sum σ_ex σ_ex - ddExpOp ℝ Y_sum σ_po σ_po) +
          (ddExpOp ℝ Y_sum σ_po σ_po - ∑' n, Q_conv n))‖ ≤
        C_inv * (C_Q_diff + C_Q_tail) * u ^ (N + 1) :=
      (norm_dExpInvOp_apply_le_of_norm_le hY_rmax hr_pi _).trans
        ((mul_le_mul_of_nonneg_left hsum_dd hC_inv).trans_eq (by ring))
    linarith [norm_add_le (dExpInvOp ℝ Y_sum ((ddExpOp ℝ Y_sum σ_ex σ_ex - ddExpOp ℝ Y_sum σ_po
      σ_po) + (ddExpOp ℝ Y_sum σ_po σ_po - ∑' n, Q_conv n)))
      (dExpInvOp ℝ Y_sum (∑' n, Q_conv n) - Q_poly j), hfirst, hQ_inv]
  have hmu_split : magnusMuCoeff ℝ ε δ A_pt B_pt Y_sum -
        (∑ n ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (n + 1),
          (ε ^ r * δ ^ (n - r)) • magnusMuAlg Y A_pt B_pt r (n - r)) =
      (dExpInvOp ℝ Y_sum (δ • B_pt) - B_poly) - (2⁻¹ : ℝ) • ∑ j : Fin q,
        (dExpInvOp ℝ Y_sum (ddExpOp ℝ Y_sum (magnusSigmaCoeff ℝ ε (A_pt j) Y_sum)
            (magnusSigmaCoeff ℝ ε (A_pt j) Y_sum)) - Q_poly j) := by
    rw [magnusMuCoeff_def, map_sub, _root_.map_smul (dExpInvOp ℝ Y_sum) (2⁻¹ : ℝ), map_sum]
    simp_rw [magnusMuAlg_def, smul_sub, Finset.sum_sub_distrib]
    rw [show (∑ n ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) •
          (if r < 2 then 0 else (2⁻¹ : ℝ) • ∑ j : Fin q, ∑ i ∈ Finset.range (r + (n - r) - 1),
            ((bernoulli i : ℝ) / (i.factorial : ℝ)) • ∑ q₁ ∈ Finset.Icc 2 r,
              ∑ q₂ ∈ Finset.range (n - r + 1),
                magnusSOpPt Y (r - q₁) (n - r - q₂) i (magnusQAlg Y A_pt q₁ q₂ j))) =
        (2⁻¹ : ℝ) • ∑ j : Fin q, Q_poly j by
      symm; dsimp only [Q_poly]; simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs
      · simp
      · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_comm]; simp_rw [Finset.smul_sum], smul_sub]; dsimp only [B_poly]; abel
  rw [hmu_split]; refine (norm_sub_le _ _).trans ?_
  have hQ_sum_le : ‖(2⁻¹ : ℝ) • ∑ j : Fin q, (dExpInvOp ℝ Y_sum (ddExpOp ℝ Y_sum
        (magnusSigmaCoeff ℝ ε (A_pt j) Y_sum) (magnusSigmaCoeff ℝ ε (A_pt j) Y_sum)) - Q_poly j)‖ ≤
      (2⁻¹ : ℝ) * (q : ℝ) * (C_inv * (C_Q_diff + C_Q_tail) + C_approx * B_Q) * u ^ (N + 1) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hQj_approx j)) (by positivity)).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  exact (add_le_add hB_approx hQ_sum_le).trans <|
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Pointwise bivariate Taylor-remainder bound for a fixed convergent power-series family `Y` with
`Y 0 0 = 0`: there exist `ρ ∈ (0, R]` and `C ≥ 0` such that `‖Y_sum‖ < π` and both
`magnusSigmaCoeff` and `magnusMuCoeff` match their degree-`N` algebraic expansions up to
`C * (|ε| + |δ|) ^ (N + 1)` on `|ε| ≤ ρ, |δ| ≤ ρ`. -/
theorem exists_magnusAlg_taylor_remainder_bound {d q : ℕ}
    {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ} (hY0 : Y 0 0 = 0)
    (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (B_pt : Matrix (Fin d) (Fin d) ℝ)
    {R : ℝ} (hR : 0 < R) (hY_sum : Summable (fun p : ℕ × ℕ ↦ ‖Y p.1 p.2‖ * R ^ (p.1 + p.2)))
    (N : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ R ∧ 0 ≤ C ∧ ∀ ε δ : ℝ, |ε| ≤ ρ → |δ| ≤ ρ →
      let Y_sum := ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) • Y r (n - r)
      ‖Y_sum‖ < Real.pi ∧ (∀ j : Fin q,
        ‖magnusSigmaCoeff ℝ ε (A_pt j) Y_sum - ∑ n ∈ Finset.range (N + 1),
          ∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) • magnusSigmaAlg Y A_pt r (n - r) j‖ ≤
          C * (|ε| + |δ|) ^ (N + 1)) ∧
      ‖magnusMuCoeff ℝ ε δ A_pt B_pt Y_sum - ∑ n ∈ Finset.range (N + 1),
        ∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) • magnusMuAlg Y A_pt B_pt r (n - r)‖ ≤
        C * (|ε| + |δ|) ^ (N + 1) := by
  set K_maj := ∑' p : ℕ × ℕ, ‖Y p.1 p.2‖ * R ^ (p.1 + p.2); set M_A := ∑ j : Fin q, ‖A_pt j‖
  have hK : 0 ≤ K_maj := tsum_nonneg fun _ ↦ by positivity
  have hA_le : ∀ j, ‖A_pt j‖ ≤ M_A := fun j ↦
    Finset.single_le_sum (f := fun j ↦ ‖A_pt j‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
  obtain ⟨C, hC0, hC⟩ := exists_magnusAlg_taylor_remainder_bound_of_norm_le (d := d) (q := q)
    hR hK (by positivity : (0 : ℝ) ≤ Real.pi / 2) (by linarith [Real.pi_pos])
    (Finset.sum_nonneg (s := Finset.univ) (f := fun j ↦ ‖A_pt j‖) fun _ _ ↦ norm_nonneg _)
    (norm_nonneg B_pt) N
  set ρ := min R (R * (Real.pi / 2) / (K_maj + 1))
  refine ⟨ρ, C, lt_min hR (by positivity), min_le_left _ _, hC0, fun ε δ hε hδ ↦ ?_⟩
  have hεR : |ε| ≤ R := hε.trans (min_le_left _ _); have hδR : |δ| ≤ R := hδ.trans (min_le_left _ _)
  set u := max (|ε| / R) (|δ| / R)
  have hu0 : 0 ≤ u := le_trans (by positivity) (le_max_left _ _)
  have hu1 : u ≤ 1 := max_le ((div_le_one hR).mpr hεR) ((div_le_one hR).mpr hδR)
  have hu_le : u ≤ (Real.pi / 2) / (K_maj + 1) := by
    have hρK : ρ ≤ R * (Real.pi / 2) / (K_maj + 1) := min_le_right _ _
    refine max_le ?_ ?_ <;>
      exact (div_le_iff₀ hR).mpr (by linarith [mul_div_assoc R (Real.pi / 2) (K_maj + 1)])
  have hY_rmax : ‖∑' n, ∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) • Y r (n - r)‖ ≤
      Real.pi / 2 :=
    ((hasGradedBound_hom_Y hR hY_sum le_rfl).norm_tsum_le_mul_of_zero hu0 hu1 (by simp [hY0])).trans
      ((mul_le_mul_of_nonneg_right hu_le hK).trans <| (mul_le_mul_of_nonneg_left
        (by linarith : K_maj ≤ K_maj + 1) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by linarith)))
  have hres := hC Y A_pt B_pt hY0 hY_sum le_rfl hA_le le_rfl ε δ hεR hδR hY_rmax
  exact ⟨hY_rmax.trans_lt (by linarith [Real.pi_pos]), hres.1, hres.2⟩

end PowerSeriesTaylorRemainder
end Papers.arxiv_2001_01098
end
end
