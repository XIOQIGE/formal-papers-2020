module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yao Xuan, Robert Balkin, Jiequn Han, Ruimeng Hu, Hector D. Ceniceros,
"Optimal Policies for a Pandemic: A Stochastic Game Approach and a Deep Learning Algorithm",
arXiv:2012.06745 (v1), https://arxiv.org/abs/2012.06745v1. Original paper copyright (c) 2020
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.Basic
public import PaperLib.Probability.StochasticCalculus.StochasticExponential
public import Papers.arxiv_2012_06745.Transmission

import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
import PaperLib.Probability.StochasticCalculus.StochasticExpSDE
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Region Stochastic SEIR Differential Game Model

Formalizes Section 2 and Appendix A.1 of
Xuan–Balkin–Han–Hu–Ceniceros (arXiv:2012.06745v1): state/noise indexing, model parameters and
admissibility, vector SDE drift/diffusion and running cost, componentwise and vector SEIR SDE
processes on `MultiWienerSpace (Fin (2 * N))` with exact equivalence, the compartment conservation
law and `R^n` redundancy, expected costs, admissible Markovian strategies, Markovian Nash
equilibria via `GameTheory.IsNashEquilibriumOn`, and concrete intended-domain witnesses.

## Main declarations

- **State and noise indexing**:
  `Papers.arxiv_2012_06745.sStateIdx`, `Papers.arxiv_2012_06745.eStateIdx`,
  `Papers.arxiv_2012_06745.iStateIdx`, `Papers.arxiv_2012_06745.sNoiseIdx`,
  `Papers.arxiv_2012_06745.eNoiseIdx`, `Papers.arxiv_2012_06745.packState`,
  `Papers.arxiv_2012_06745.sum_univ_three_mul`, `Papers.arxiv_2012_06745.sum_univ_two_mul`.
- **Parameters and admissibility**:
  `Papers.arxiv_2012_06745.SeirParams`, `Papers.arxiv_2012_06745.SeirParams.ofTravel`,
  `Papers.arxiv_2012_06745.IsAdmissibleSeirParams`,
  `Papers.arxiv_2012_06745.isAdmissibleSeirParams_ofTravel`.
- **Vector SDE coefficients and running cost**:
  `Papers.arxiv_2012_06745.seirDrift`, `Papers.arxiv_2012_06745.seirDiffusion`,
  `Papers.arxiv_2012_06745.seirRunningCost`.
- **Componentwise and vector SEIR processes**:
  `Papers.arxiv_2012_06745.IsSeirComponentProcess`,
  `Papers.arxiv_2012_06745.IsSeirVectorProcess`,
  `Papers.arxiv_2012_06745.isSeirVectorProcess_of_component`,
  `Papers.arxiv_2012_06745.isSeirComponentProcess_of_vector`,
  `Papers.arxiv_2012_06745.exists_removed_isSeirComponentProcess_of_vector`.
- **Conservation law and `R^n` redundancy**:
  `Papers.arxiv_2012_06745.isMultiLocalItoProcess_eq_initial_of_zero_drift_diff`,
  `Papers.arxiv_2012_06745.seir_conservation_law`,
  `Papers.arxiv_2012_06745.seir_conservation_one`,
  `Papers.arxiv_2012_06745.seir_removed_redundant`,
  `Papers.arxiv_2012_06745.seir_assumption4_false_of_ne_one`.
- **Expected cost, Markovian strategies, and Nash equilibrium**:
  `Papers.arxiv_2012_06745.MarkovStrategy`,
  `Papers.arxiv_2012_06745.admissibleMarkovStrategySet`,
  `Papers.arxiv_2012_06745.lockdownControls`, `Papers.arxiv_2012_06745.healthControls`,
  `Papers.arxiv_2012_06745.seirExpectedCostFrom`, `Papers.arxiv_2012_06745.seirExpectedCost`,
  `Papers.arxiv_2012_06745.IsSeirMarkovianNashEquilibrium`.
- **Concrete non-degenerate witnesses**:
  `Papers.arxiv_2012_06745.seirWitness_infectiveDecay`,
  `Papers.arxiv_2012_06745.seirWitness_stochasticExp`.

## Source correspondence

- `main.tex` (arXiv:2012.06745v1):
  - Section 2, `\eqref{def:St}`–`\eqref{def:Rt}` (lines 203–209):
    `Papers.arxiv_2012_06745.IsSeirComponentProcess`.
  - Section 2, `\eqref{def:J}` and cost description (lines 211–236):
    `Papers.arxiv_2012_06745.SeirParams`, `Papers.arxiv_2012_06745.IsAdmissibleSeirParams`,
    `Papers.arxiv_2012_06745.seirRunningCost`, `Papers.arxiv_2012_06745.seirExpectedCost`,
    `Papers.arxiv_2012_06745.seirExpectedCostFrom`.
  - Section 2, Assumption 4 (line 243):
    `Papers.arxiv_2012_06745.seir_conservation_law`,
    `Papers.arxiv_2012_06745.seir_conservation_one`,
    `Papers.arxiv_2012_06745.seir_removed_redundant`,
    `Papers.arxiv_2012_06745.seir_assumption4_false_of_ne_one`.
  - Section 2, Definition 2.1 and Markovian Nash equilibrium (lines 255–276):
    `Papers.arxiv_2012_06745.MarkovStrategy`,
    `Papers.arxiv_2012_06745.admissibleMarkovStrategySet`,
    `Papers.arxiv_2012_06745.IsSeirMarkovianNashEquilibrium`.
  - Section 2, `\eqref{def:Xt}`–`\eqref{def:cost}` and Appendix A.1, ,
    `\eqref{app:Xt}` (lines 278–289, 531–566):
    `Papers.arxiv_2012_06745.seirDrift`, `Papers.arxiv_2012_06745.seirDiffusion`,
    `Papers.arxiv_2012_06745.IsSeirVectorProcess`,
    `Papers.arxiv_2012_06745.isSeirVectorProcess_of_component`,
    `Papers.arxiv_2012_06745.isSeirComponentProcess_of_vector`.

## Formalization Notes

- **Section 2, Assumption 4 (line 243 of `arXiv:2012.06745v1`)**: The source states the
  conservation law as $S^n_t + E^n_t + I^n_t + R^n_t = P^n$, whereas line 203 defines
  $S^n_t, E^n_t, I^n_t, R^n_t$ as population *proportions* (and `\eqref{def:J}` multiplies
  them by $P^n$). The SDE `\eqref{def:St}`–`\eqref{def:Rt}` preserves the initial sum
  $S^n_0 + E^n_0 + I^n_0 + R^n_0$ (`Papers.arxiv_2012_06745.seir_conservation_law`), which
  remains $1$ when initialized as proportions (`Papers.arxiv_2012_06745.seir_conservation_one`)
  and therefore disagrees with $P^n$ whenever $P^n \neq 1$
  (`Papers.arxiv_2012_06745.seir_assumption4_false_of_ne_one`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal

namespace Papers.arxiv_2012_06745

/-! ### 1. State and Noise Indexing -/

/-- Index of region `n`'s susceptible proportion `S^n` inside `Fin (3 * N)`. -/
def sStateIdx {N : ℕ} (n : Fin N) : Fin (3 * N) := ⟨n.1, by omega⟩

/-- Index of region `n`'s exposed proportion `E^n` inside `Fin (3 * N)`. -/
def eStateIdx {N : ℕ} (n : Fin N) : Fin (3 * N) := ⟨N + n.1, by omega⟩

/-- Index of region `n`'s infectious proportion `I^n` inside `Fin (3 * N)`. -/
def iStateIdx {N : ℕ} (n : Fin N) : Fin (3 * N) := ⟨2 * N + n.1, by omega⟩

/-- Index of region `n`'s transmission-noise Brownian coordinate `W^{s_n}` inside `Fin (2 * N)`. -/
def sNoiseIdx {N : ℕ} (n : Fin N) : Fin (2 * N) := ⟨n.1, by omega⟩

/-- Index of region `n`'s progression-noise Brownian coordinate `W^{e_n}` inside `Fin (2 * N)`. -/
def eNoiseIdx {N : ℕ} (n : Fin N) : Fin (2 * N) := ⟨N + n.1, by omega⟩

@[simp] theorem sStateIdx_val {N : ℕ} (n : Fin N) : (sStateIdx n : ℕ) = n.1 := rfl
@[simp] theorem eStateIdx_val {N : ℕ} (n : Fin N) : (eStateIdx n : ℕ) = N + n.1 := rfl
@[simp] theorem iStateIdx_val {N : ℕ} (n : Fin N) : (iStateIdx n : ℕ) = 2 * N + n.1 := rfl
@[simp] theorem sNoiseIdx_val {N : ℕ} (n : Fin N) : (sNoiseIdx n : ℕ) = n.1 := rfl
@[simp] theorem eNoiseIdx_val {N : ℕ} (n : Fin N) : (eNoiseIdx n : ℕ) = N + n.1 := rfl

@[simp] theorem sStateIdx_ne_eStateIdx {N : ℕ} (n k : Fin N) : sStateIdx n ≠ eStateIdx k := by
  intro h; have hv := congrArg Fin.val h; simp at hv; omega
@[simp] theorem eStateIdx_ne_sStateIdx {N : ℕ} (n k : Fin N) : eStateIdx n ≠ sStateIdx k :=
  (sStateIdx_ne_eStateIdx k n).symm
@[simp] theorem sStateIdx_ne_iStateIdx {N : ℕ} (n k : Fin N) : sStateIdx n ≠ iStateIdx k := by
  intro h; have hv := congrArg Fin.val h; simp at hv; omega
@[simp] theorem iStateIdx_ne_sStateIdx {N : ℕ} (n k : Fin N) : iStateIdx n ≠ sStateIdx k :=
  (sStateIdx_ne_iStateIdx k n).symm
@[simp] theorem eStateIdx_ne_iStateIdx {N : ℕ} (n k : Fin N) : eStateIdx n ≠ iStateIdx k := by
  intro h; have hv := congrArg Fin.val h; simp at hv; omega
@[simp] theorem iStateIdx_ne_eStateIdx {N : ℕ} (n k : Fin N) : iStateIdx n ≠ eStateIdx k :=
  (eStateIdx_ne_iStateIdx k n).symm
@[simp] theorem sNoiseIdx_ne_eNoiseIdx {N : ℕ} (n k : Fin N) : sNoiseIdx n ≠ eNoiseIdx k := by
  intro h; have hv := congrArg Fin.val h; simp at hv; omega
@[simp] theorem eNoiseIdx_ne_sNoiseIdx {N : ℕ} (n k : Fin N) : eNoiseIdx n ≠ sNoiseIdx k :=
  (sNoiseIdx_ne_eNoiseIdx k n).symm

/-- Injectivity of `Papers.arxiv_2012_06745.sStateIdx`. -/
theorem sStateIdx_injective {N : ℕ} : Function.Injective (@sStateIdx N) := fun _ _ h ↦
  Fin.ext (by simpa using congrArg Fin.val h)
/-- Injectivity of `Papers.arxiv_2012_06745.eStateIdx`. -/
theorem eStateIdx_injective {N : ℕ} : Function.Injective (@eStateIdx N) := fun _ _ h ↦ by
  have hv := congrArg Fin.val h; simp only [eStateIdx_val] at hv; exact Fin.ext (by omega)
/-- Injectivity of `Papers.arxiv_2012_06745.iStateIdx`. -/
theorem iStateIdx_injective {N : ℕ} : Function.Injective (@iStateIdx N) := fun _ _ h ↦ by
  have hv := congrArg Fin.val h; simp only [iStateIdx_val] at hv; exact Fin.ext (by omega)
/-- Injectivity of `Papers.arxiv_2012_06745.sNoiseIdx`. -/
theorem sNoiseIdx_injective {N : ℕ} : Function.Injective (@sNoiseIdx N) := fun _ _ h ↦
  Fin.ext (by simpa using congrArg Fin.val h)
/-- Injectivity of `Papers.arxiv_2012_06745.eNoiseIdx`. -/
theorem eNoiseIdx_injective {N : ℕ} : Function.Injective (@eNoiseIdx N) := fun _ _ h ↦ by
  have hv := congrArg Fin.val h; simp only [eNoiseIdx_val] at hv; exact Fin.ext (by omega)

@[simp] theorem sStateIdx_inj {N : ℕ} {n k : Fin N} : sStateIdx n = sStateIdx k ↔ n = k :=
  sStateIdx_injective.eq_iff
@[simp] theorem eStateIdx_inj {N : ℕ} {n k : Fin N} : eStateIdx n = eStateIdx k ↔ n = k :=
  eStateIdx_injective.eq_iff
@[simp] theorem iStateIdx_inj {N : ℕ} {n k : Fin N} : iStateIdx n = iStateIdx k ↔ n = k :=
  iStateIdx_injective.eq_iff
@[simp] theorem sNoiseIdx_inj {N : ℕ} {n k : Fin N} : sNoiseIdx n = sNoiseIdx k ↔ n = k :=
  sNoiseIdx_injective.eq_iff
@[simp] theorem eNoiseIdx_inj {N : ℕ} {n k : Fin N} : eNoiseIdx n = eNoiseIdx k ↔ n = k :=
  eNoiseIdx_injective.eq_iff

/-- Decomposition of any index `j : Fin (3 * N)` into susceptible, exposed, or infectious blocks. -/
theorem finThreeMul_cases {N : ℕ} (j : Fin (3 * N)) :
    (∃ n : Fin N, j = sStateIdx n) ∨ (∃ n : Fin N, j = eStateIdx n) ∨
      (∃ n : Fin N, j = iStateIdx n) := by
  by_cases h1 : j.1 < N
  · exact Or.inl ⟨⟨j.1, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : j.1 < 2 * N
    · exact Or.inr (Or.inl ⟨⟨j.1 - N, by omega⟩, Fin.ext (by simp; omega)⟩)
    · exact Or.inr (Or.inr ⟨⟨j.1 - 2 * N, by omega⟩, Fin.ext (by simp; omega)⟩)

/-- Decomposition of any noise index `k : Fin (2 * N)` into `S`-channel or `E`-channel blocks. -/
theorem finTwoMul_cases {N : ℕ} (k : Fin (2 * N)) :
    (∃ n : Fin N, k = sNoiseIdx n) ∨ (∃ n : Fin N, k = eNoiseIdx n) := by
  by_cases h1 : k.1 < N
  · exact Or.inl ⟨⟨k.1, h1⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨k.1 - N, by omega⟩, Fin.ext (by simp; omega)⟩

/-- Packs compartment vectors `(s, e, i)` into a stacked vector in `Fin (3 * N) → ℝ`. -/
def packState {N : ℕ} (s e i : Fin N → ℝ) (j : Fin (3 * N)) : ℝ :=
  if h1 : j.1 < N then s ⟨j.1, h1⟩
  else if h2 : j.1 < 2 * N then e ⟨j.1 - N, by omega⟩
  else i ⟨j.1 - 2 * N, by omega⟩

/-- Definitional unfolding of `Papers.arxiv_2012_06745.packState`. -/
theorem packState_def {N : ℕ} (s e i : Fin N → ℝ) :
    packState s e i = fun j ↦
      if h1 : j.1 < N then s ⟨j.1, h1⟩
      else if h2 : j.1 < 2 * N then e ⟨j.1 - N, by omega⟩
      else i ⟨j.1 - 2 * N, by omega⟩ := rfl

@[simp, grind =]
theorem packState_sStateIdx {N : ℕ} (s e i : Fin N → ℝ) (n : Fin N) :
    packState s e i (sStateIdx n) = s n := by
  have h1 : (sStateIdx n).1 < N := n.isLt
  dsimp only [packState]; rw [dite_eq_left h1]; rfl

@[simp, grind =]
theorem packState_eStateIdx {N : ℕ} (s e i : Fin N → ℝ) (n : Fin N) :
    packState s e i (eStateIdx n) = e n := by
  have h1 : ¬ (eStateIdx n).1 < N := by dsimp [eStateIdx]; omega
  have h2 : (eStateIdx n).1 < 2 * N := by dsimp [eStateIdx]; omega
  dsimp only [packState]; rw [dite_eq_right h1, dite_eq_left h2]
  congr 1; exact Fin.ext (by dsimp [eStateIdx]; omega)

@[simp, grind =]
theorem packState_iStateIdx {N : ℕ} (s e i : Fin N → ℝ) (n : Fin N) :
    packState s e i (iStateIdx n) = i n := by
  have h1 : ¬ (iStateIdx n).1 < N := by dsimp [iStateIdx]; omega
  have h2 : ¬ (iStateIdx n).1 < 2 * N := by dsimp [iStateIdx]; omega
  dsimp only [packState]; rw [dite_eq_right h1, dite_eq_right h2]
  congr 1; exact Fin.ext (by dsimp [iStateIdx]; omega)

@[simp]
theorem packState_extract {N : ℕ} (x : Fin (3 * N) → ℝ) :
    packState (fun n ↦ x (sStateIdx n)) (fun n ↦ x (eStateIdx n))
      (fun n ↦ x (iStateIdx n)) = x := by
  ext j; rcases finThreeMul_cases j with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> simp

private def finTwoMulEquiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) where
  toFun | Sum.inl n => sNoiseIdx n | Sum.inr n => eNoiseIdx n
  invFun k := if h : k.1 < N then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - N, by omega⟩
  left_inv
    | Sum.inl n => by
      have h : (sNoiseIdx n).1 < N := n.isLt; dsimp only; rw [dite_eq_left h]; rfl
    | Sum.inr n => by
      have h : ¬ (eNoiseIdx n).1 < N := by dsimp [eNoiseIdx]; omega
      dsimp only; rw [dite_eq_right h]; congr 1; exact Fin.ext (by dsimp [eNoiseIdx]; omega)
  right_inv k := by
    by_cases h : k.1 < N
    · dsimp only; rw [dite_eq_left h]; exact Fin.ext rfl
    · dsimp only; rw [dite_eq_right h]; exact Fin.ext (by dsimp; omega)

private def finThreeMulEquiv (N : ℕ) : (Fin N ⊕ Fin N) ⊕ Fin N ≃ Fin (3 * N) where
  toFun
    | Sum.inl (Sum.inl n) => sStateIdx n
    | Sum.inl (Sum.inr n) => eStateIdx n
    | Sum.inr n => iStateIdx n
  invFun j :=
    if h1 : j.1 < N then Sum.inl (Sum.inl ⟨j.1, h1⟩)
    else if h2 : j.1 < 2 * N then Sum.inl (Sum.inr ⟨j.1 - N, by omega⟩)
    else Sum.inr ⟨j.1 - 2 * N, by omega⟩
  left_inv
    | Sum.inl (Sum.inl n) => by
      have h1 : (sStateIdx n).1 < N := n.isLt; dsimp only; rw [dite_eq_left h1]; rfl
    | Sum.inl (Sum.inr n) => by
      have h1 : ¬ (eStateIdx n).1 < N := by dsimp [eStateIdx]; omega
      have h2 : (eStateIdx n).1 < 2 * N := by dsimp [eStateIdx]; omega
      dsimp only; rw [dite_eq_right h1, dite_eq_left h2]
      congr 2; exact Fin.ext (by dsimp [eStateIdx]; omega)
    | Sum.inr n => by
      have h1 : ¬ (iStateIdx n).1 < N := by dsimp [iStateIdx]; omega
      have h2 : ¬ (iStateIdx n).1 < 2 * N := by dsimp [iStateIdx]; omega
      dsimp only; rw [dite_eq_right h1, dite_eq_right h2]
      congr 1; exact Fin.ext (by dsimp [iStateIdx]; omega)
  right_inv j := by
    by_cases h1 : j.1 < N
    · dsimp only; rw [dite_eq_left h1]; exact Fin.ext rfl
    · by_cases h2 : j.1 < 2 * N
      · dsimp only; rw [dite_eq_right h1, dite_eq_left h2]; exact Fin.ext (by dsimp; omega)
      · dsimp only; rw [dite_eq_right h1, dite_eq_right h2]; exact Fin.ext (by dsimp; omega)

/-- Splits a finite sum over `Fin (3 * N)` into sums over `sStateIdx`, `eStateIdx`, and
`iStateIdx`. -/
theorem sum_univ_three_mul {N : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (3 * N) → M) :
    ∑ j : Fin (3 * N), f j =
      (∑ n : Fin N, f (sStateIdx n)) + (∑ n : Fin N, f (eStateIdx n)) +
        (∑ n : Fin N, f (iStateIdx n)) := by
  have heq := (Fintype.sum_equiv (finThreeMulEquiv N)
    (fun x ↦ f (finThreeMulEquiv N x)) f (fun _ ↦ rfl)).symm
  rw [heq, Fintype.sum_sum_type, Fintype.sum_sum_type]; rfl

/-- Splits a finite sum over `Fin (2 * N)` into sums over `sNoiseIdx` and `eNoiseIdx`. -/
theorem sum_univ_two_mul {N : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (2 * N) → M) :
    ∑ k : Fin (2 * N), f k =
      (∑ n : Fin N, f (sNoiseIdx n)) + (∑ n : Fin N, f (eNoiseIdx n)) := by
  have heq := (Fintype.sum_equiv (finTwoMulEquiv N)
    (fun x ↦ f (finTwoMulEquiv N x)) f (fun _ ↦ rfl)).symm
  rw [heq, Fintype.sum_sum_type]; rfl

/-! ### 2. SEIR Parameters and Admissibility -/

/-- Parameter record for the `N`-region stochastic differential SEIR game. -/
@[ext]
structure SeirParams (N : ℕ) where
  /-- Planning horizon `T`. -/
  horizon : ℝ≥0
  /-- Inter-region baseline transmission rates `β^{nk}` from region `k` to region `n`. -/
  beta : Fin N → Fin N → ℝ
  /-- Lockdown policy effectiveness `θ ∈ [0, 1]`. -/
  theta : ℝ
  /-- Vaccination availability rate `v(h)` under health policy `h`. -/
  vacc : ℝ → ℝ
  /-- Recovery/removal rate `λ(h)` under health policy `h`. -/
  recov : ℝ → ℝ
  /-- Latent progression rate `γ > 0` from exposed to infectious. -/
  gamma : ℝ
  /-- Volatility `σ_{s_n}` on the `S^n ↔ E^n` noise channel. -/
  sigmaS : Fin N → ℝ
  /-- Volatility `σ_{e_n}` on the `E^n ↔ I^n` noise channel. -/
  sigmaE : Fin N → ℝ
  /-- Risk-free discount rate `r ≥ 0`. -/
  discount : ℝ
  /-- Total population `P^n > 0` of region `n`. -/
  pop : Fin N → ℝ
  /-- Economic productivity rate `w ≥ 0` per individual per unit time. -/
  wage : ℝ
  /-- Constant death rate `κ ≥ 0` among infectious individuals. -/
  deathRate : ℝ
  /-- Cost `χ ≥ 0` per death. -/
  deathCost : ℝ
  /-- Hospitalization rate `p ≥ 0` among infectious individuals. -/
  hospRate : ℝ
  /-- Inpatient cost `c ≥ 0` per day. -/
  hospCost : ℝ
  /-- Weight `a ≥ 0` on death and hospitalization costs relative to lockdown cost. -/
  deathWeight : ℝ
  /-- Quadratic health-policy grant coefficient `η ≥ 0`. -/
  healthCost : ℝ

/-- Constructs `SeirParams N` from a baseline transmission rate `β₀` and travel-fraction matrix
`f` via `Papers.arxiv_2012_06745.effectiveTransmissionRate`. -/
def SeirParams.ofTravel (N : ℕ) (horizon : ℝ≥0) (β₀ : ℝ) (f : Fin N → Fin N → ℝ)
    (theta : ℝ) (vacc recov : ℝ → ℝ) (gamma : ℝ) (sigmaS sigmaE : Fin N → ℝ)
    (discount : ℝ) (pop : Fin N → ℝ) (wage deathRate deathCost hospRate hospCost
    deathWeight healthCost : ℝ) : SeirParams N where
  horizon := horizon; beta := effectiveTransmissionRate N β₀ f pop; theta := theta
  vacc := vacc; recov := recov; gamma := gamma; sigmaS := sigmaS; sigmaE := sigmaE
  discount := discount; pop := pop; wage := wage; deathRate := deathRate
  deathCost := deathCost; hospRate := hospRate; hospCost := hospCost
  deathWeight := deathWeight; healthCost := healthCost

@[simp]
theorem SeirParams.ofTravel_horizon (N : ℕ) (horizon : ℝ≥0) (β₀ : ℝ) (f : Fin N → Fin N → ℝ)
    (theta : ℝ) (vacc recov : ℝ → ℝ) (gamma : ℝ) (sigmaS sigmaE : Fin N → ℝ)
    (discount : ℝ) (pop : Fin N → ℝ) (wage deathRate deathCost hospRate hospCost
    deathWeight healthCost : ℝ) :
    (SeirParams.ofTravel N horizon β₀ f theta vacc recov gamma sigmaS sigmaE discount pop
      wage deathRate deathCost hospRate hospCost deathWeight healthCost).horizon = horizon := rfl

@[simp]
theorem SeirParams.ofTravel_beta (N : ℕ) (horizon : ℝ≥0) (β₀ : ℝ) (f : Fin N → Fin N → ℝ)
    (theta : ℝ) (vacc recov : ℝ → ℝ) (gamma : ℝ) (sigmaS sigmaE : Fin N → ℝ)
    (discount : ℝ) (pop : Fin N → ℝ) (wage deathRate deathCost hospRate hospCost
    deathWeight healthCost : ℝ) :
    (SeirParams.ofTravel N horizon β₀ f theta vacc recov gamma sigmaS sigmaE discount pop
      wage deathRate deathCost hospRate hospCost deathWeight healthCost).beta =
      effectiveTransmissionRate N β₀ f pop := rfl

/-- Admissibility conditions on `SeirParams N` ensuring well-posedness and positivity of rates. -/
def IsAdmissibleSeirParams {N : ℕ} (p : SeirParams N) : Prop :=
  0 < N ∧ 0 < p.horizon ∧ (∀ n k, 0 < p.beta n k) ∧ p.theta ∈ Set.Icc 0 1 ∧
  (MonotoneOn p.vacc (Set.Icc 0 1) ∧ ∀ h ∈ Set.Icc 0 1, 0 ≤ p.vacc h) ∧
  (∀ h ∈ Set.Icc 0 1, 0 < p.recov h) ∧ 0 < p.gamma ∧
  (∀ n, 0 < p.sigmaS n ∧ 0 < p.sigmaE n) ∧ 0 ≤ p.discount ∧ (∀ n, 0 < p.pop n) ∧
  0 ≤ p.wage ∧ 0 ≤ p.deathRate ∧ 0 ≤ p.deathCost ∧ 0 ≤ p.hospRate ∧ 0 ≤ p.hospCost ∧
  0 ≤ p.deathWeight ∧ 0 ≤ p.healthCost

/-- Definitional unfolding of `Papers.arxiv_2012_06745.IsAdmissibleSeirParams`. -/
theorem isAdmissibleSeirParams_def {N : ℕ} (p : SeirParams N) :
    IsAdmissibleSeirParams p =
      (0 < N ∧ 0 < p.horizon ∧ (∀ n k, 0 < p.beta n k) ∧ p.theta ∈ Set.Icc 0 1 ∧
      (MonotoneOn p.vacc (Set.Icc 0 1) ∧ ∀ h ∈ Set.Icc 0 1, 0 ≤ p.vacc h) ∧
      (∀ h ∈ Set.Icc 0 1, 0 < p.recov h) ∧ 0 < p.gamma ∧
      (∀ n, 0 < p.sigmaS n ∧ 0 < p.sigmaE n) ∧ 0 ≤ p.discount ∧ (∀ n, 0 < p.pop n) ∧
      0 ≤ p.wage ∧ 0 ≤ p.deathRate ∧ 0 ≤ p.deathCost ∧ 0 ≤ p.hospRate ∧ 0 ≤ p.hospCost ∧
      0 ≤ p.deathWeight ∧ 0 ≤ p.healthCost) := rfl

@[simp, grind =]
theorem isAdmissibleSeirParams_iff {N : ℕ} {p : SeirParams N} :
    IsAdmissibleSeirParams p ↔
      0 < N ∧ 0 < p.horizon ∧ (∀ n k, 0 < p.beta n k) ∧ p.theta ∈ Set.Icc 0 1 ∧
      (MonotoneOn p.vacc (Set.Icc 0 1) ∧ ∀ h ∈ Set.Icc 0 1, 0 ≤ p.vacc h) ∧
      (∀ h ∈ Set.Icc 0 1, 0 < p.recov h) ∧ 0 < p.gamma ∧
      (∀ n, 0 < p.sigmaS n ∧ 0 < p.sigmaE n) ∧ 0 ≤ p.discount ∧ (∀ n, 0 < p.pop n) ∧
      0 ≤ p.wage ∧ 0 ≤ p.deathRate ∧ 0 ≤ p.deathCost ∧ 0 ≤ p.hospRate ∧ 0 ≤ p.hospCost ∧
      0 ≤ p.deathWeight ∧ 0 ≤ p.healthCost := Iff.rfl

/-- Travel-derived parameters `SeirParams.ofTravel` are admissible whenever baseline transmission
`β₀`, travel fractions `f`, populations `pop`, volatilities, and epidemiological rates satisfy
positivity and monotonicity conditions. -/
theorem isAdmissibleSeirParams_ofTravel {N : ℕ} {horizon : ℝ≥0} {β₀ : ℝ}
    {f : Fin N → Fin N → ℝ} {theta : ℝ} {vacc recov : ℝ → ℝ} {gamma : ℝ}
    {sigmaS sigmaE : Fin N → ℝ} {discount : ℝ} {pop : Fin N → ℝ}
    {wage deathRate deathCost hospRate hospCost deathWeight healthCost : ℝ}
    (hN : 0 < N) (hT : 0 < horizon) (hβ₀ : 0 < β₀) (hf : ∀ n k, 0 < f n k)
    (hθ : theta ∈ Set.Icc 0 1)
    (hvacc : MonotoneOn vacc (Set.Icc 0 1) ∧ ∀ h ∈ Set.Icc 0 1, 0 ≤ vacc h)
    (hrecov : ∀ h ∈ Set.Icc 0 1, 0 < recov h) (hγ : 0 < gamma)
    (hσ : ∀ n, 0 < sigmaS n ∧ 0 < sigmaE n) (hr : 0 ≤ discount) (hP : ∀ n, 0 < pop n)
    (hw : 0 ≤ wage) (hκ : 0 ≤ deathRate) (hχ : 0 ≤ deathCost)
    (hp : 0 ≤ hospRate) (hc : 0 ≤ hospCost) (ha : 0 ≤ deathWeight) (hη : 0 ≤ healthCost) :
    IsAdmissibleSeirParams
      (SeirParams.ofTravel N horizon β₀ f theta vacc recov gamma sigmaS sigmaE discount pop
        wage deathRate deathCost hospRate hospCost deathWeight healthCost) :=
  ⟨hN, hT, effectiveTransmissionRate_pos hβ₀ hP hf, hθ, hvacc, hrecov, hγ, hσ, hr, hP,
    hw, hκ, hχ, hp, hc, ha, hη⟩

/-! ### 3. Vector SDE Drift, Diffusion, and Running Cost -/

/-- Deterministic vector drift `b(·, x, ℓ, h) ∈ ℝ^{3N}` for the stacked state `x = (S, E, I)`. -/
def seirDrift {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (ℓ h : Fin N → ℝ) (j : Fin (3 * N)) : ℝ :=
  if hj1 : j.1 < N then
    let n : Fin N := ⟨j.1, hj1⟩;
    -(∑ k : Fin N, effectiveLockdownRate (p.beta n k) p.theta (ℓ n) (ℓ k) *
        x (sStateIdx n) * x (iStateIdx k)) - p.vacc (h n) * x (sStateIdx n)
  else if hj2 : j.1 < 2 * N then
    let n : Fin N := ⟨j.1 - N, by omega⟩;
    (∑ k : Fin N, effectiveLockdownRate (p.beta n k) p.theta (ℓ n) (ℓ k) *
        x (sStateIdx n) * x (iStateIdx k)) - p.gamma * x (eStateIdx n)
  else
    let n : Fin N := ⟨j.1 - 2 * N, by omega⟩;
    p.gamma * x (eStateIdx n) - p.recov (h n) * x (iStateIdx n)

/-- Definitional unfolding of `Papers.arxiv_2012_06745.seirDrift`. -/
theorem seirDrift_def {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ) (ℓ h : Fin N → ℝ) :
    seirDrift p x ℓ h = fun j ↦
      if hj1 : j.1 < N then
        let n : Fin N := ⟨j.1, hj1⟩;
        -(∑ k : Fin N, effectiveLockdownRate (p.beta n k) p.theta (ℓ n) (ℓ k) *
            x (sStateIdx n) * x (iStateIdx k)) - p.vacc (h n) * x (sStateIdx n)
      else if hj2 : j.1 < 2 * N then
        let n : Fin N := ⟨j.1 - N, by omega⟩;
        (∑ k : Fin N, effectiveLockdownRate (p.beta n k) p.theta (ℓ n) (ℓ k) *
            x (sStateIdx n) * x (iStateIdx k)) - p.gamma * x (eStateIdx n)
      else
        let n : Fin N := ⟨j.1 - 2 * N, by omega⟩;
        p.gamma * x (eStateIdx n) - p.recov (h n) * x (iStateIdx n) := rfl

@[simp, grind =]
theorem seirDrift_sStateIdx {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (ℓ h : Fin N → ℝ) (n : Fin N) :
    seirDrift p x ℓ h (sStateIdx n) =
      -(∑ k : Fin N, effectiveLockdownRate (p.beta n k) p.theta (ℓ n) (ℓ k) *
          x (sStateIdx n) * x (iStateIdx k)) - p.vacc (h n) * x (sStateIdx n) := by
  have h1 : (sStateIdx n).1 < N := n.isLt
  dsimp only [seirDrift]; rw [dite_eq_left h1]; rfl

@[simp, grind =]
theorem seirDrift_eStateIdx {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (ℓ h : Fin N → ℝ) (n : Fin N) :
    seirDrift p x ℓ h (eStateIdx n) =
      (∑ k : Fin N, effectiveLockdownRate (p.beta n k) p.theta (ℓ n) (ℓ k) *
          x (sStateIdx n) * x (iStateIdx k)) - p.gamma * x (eStateIdx n) := by
  have h1 : ¬ (eStateIdx n).1 < N := by dsimp [eStateIdx]; omega
  have h2 : (eStateIdx n).1 < 2 * N := by dsimp [eStateIdx]; omega
  dsimp only [seirDrift]; rw [dite_eq_right h1, dite_eq_left h2]
  have hn : (⟨(eStateIdx n).1 - N, by dsimp [eStateIdx]; omega⟩ : Fin N) = n :=
    Fin.ext (by dsimp [eStateIdx]; omega)
  simp only [hn]

@[simp, grind =]
theorem seirDrift_iStateIdx {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (ℓ h : Fin N → ℝ) (n : Fin N) :
    seirDrift p x ℓ h (iStateIdx n) =
      p.gamma * x (eStateIdx n) - p.recov (h n) * x (iStateIdx n) := by
  have h1 : ¬ (iStateIdx n).1 < N := by dsimp [iStateIdx]; omega
  have h2 : ¬ (iStateIdx n).1 < 2 * N := by dsimp [iStateIdx]; omega
  dsimp only [seirDrift]; rw [dite_eq_right h1, dite_eq_right h2]
  have hn : (⟨(iStateIdx n).1 - 2 * N, by dsimp [iStateIdx]; omega⟩ : Fin N) = n :=
    Fin.ext (by dsimp [iStateIdx]; omega)
  simp only [hn]

/-- Diffusion matrix `Σ(x) ∈ ℝ^{3N × 2N}` for the stacked SEIR vector SDE. -/
def seirDiffusion {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (j : Fin (3 * N)) (k : Fin (2 * N)) : ℝ :=
  if hk : k.1 < N then
    let n : Fin N := ⟨k.1, hk⟩
    if j = sStateIdx n then -p.sigmaS n * x (sStateIdx n)
    else if j = eStateIdx n then p.sigmaS n * x (sStateIdx n) else 0
  else
    let n : Fin N := ⟨k.1 - N, by omega⟩
    if j = eStateIdx n then -p.sigmaE n * x (eStateIdx n)
    else if j = iStateIdx n then p.sigmaE n * x (eStateIdx n) else 0

/-- Definitional unfolding of `Papers.arxiv_2012_06745.seirDiffusion`. -/
theorem seirDiffusion_def {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ) :
    seirDiffusion p x = fun j k ↦
      if hk : k.1 < N then
        let n : Fin N := ⟨k.1, hk⟩
        if j = sStateIdx n then -p.sigmaS n * x (sStateIdx n)
        else if j = eStateIdx n then p.sigmaS n * x (sStateIdx n) else 0
      else
        let n : Fin N := ⟨k.1 - N, by omega⟩
        if j = eStateIdx n then -p.sigmaE n * x (eStateIdx n)
        else if j = iStateIdx n then p.sigmaE n * x (eStateIdx n) else 0 := rfl

@[simp, grind =]
theorem seirDiffusion_sStateIdx_sNoiseIdx {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (n m : Fin N) :
    seirDiffusion p x (sStateIdx n) (sNoiseIdx m) =
      if m = n then -p.sigmaS n * x (sStateIdx n) else 0 := by
  have hlt : (sNoiseIdx m).1 < N := m.isLt
  dsimp only [seirDiffusion]; rw [dite_eq_left hlt]
  have hm : (⟨(sNoiseIdx m).1, hlt⟩ : Fin N) = m := Fin.ext rfl
  rw [hm]; by_cases hmn : m = n <;> simp [hmn, Ne.symm]

@[simp, grind =]
theorem seirDiffusion_sStateIdx_eNoiseIdx {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (n m : Fin N) :
    seirDiffusion p x (sStateIdx n) (eNoiseIdx m) = 0 := by
  have hnlt : ¬ (eNoiseIdx m).1 < N := by dsimp [eNoiseIdx]; omega
  dsimp only [seirDiffusion]; rw [dite_eq_right hnlt]; simp

@[simp, grind =]
theorem seirDiffusion_eStateIdx_sNoiseIdx {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (n m : Fin N) :
    seirDiffusion p x (eStateIdx n) (sNoiseIdx m) =
      if m = n then p.sigmaS n * x (sStateIdx n) else 0 := by
  have hlt : (sNoiseIdx m).1 < N := m.isLt
  dsimp only [seirDiffusion]; rw [dite_eq_left hlt]
  have hm : (⟨(sNoiseIdx m).1, hlt⟩ : Fin N) = m := Fin.ext rfl
  rw [hm]; by_cases hmn : m = n <;> simp [hmn, Ne.symm]

@[simp, grind =]
theorem seirDiffusion_eStateIdx_eNoiseIdx {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (n m : Fin N) :
    seirDiffusion p x (eStateIdx n) (eNoiseIdx m) =
      if m = n then -p.sigmaE n * x (eStateIdx n) else 0 := by
  have hnlt : ¬ (eNoiseIdx m).1 < N := by dsimp [eNoiseIdx]; omega
  dsimp only [seirDiffusion]; rw [dite_eq_right hnlt]
  have hm : (⟨(eNoiseIdx m).1 - N, by dsimp [eNoiseIdx]; omega⟩ : Fin N) = m :=
    Fin.ext (by dsimp [eNoiseIdx]; omega)
  rw [hm]; by_cases hmn : m = n <;> simp [hmn, Ne.symm]

@[simp, grind =]
theorem seirDiffusion_iStateIdx_sNoiseIdx {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (n m : Fin N) :
    seirDiffusion p x (iStateIdx n) (sNoiseIdx m) = 0 := by
  have hlt : (sNoiseIdx m).1 < N := m.isLt
  dsimp only [seirDiffusion]; rw [dite_eq_left hlt]; simp

@[simp, grind =]
theorem seirDiffusion_iStateIdx_eNoiseIdx {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (n m : Fin N) :
    seirDiffusion p x (iStateIdx n) (eNoiseIdx m) =
      if m = n then p.sigmaE n * x (eStateIdx n) else 0 := by
  have hnlt : ¬ (eNoiseIdx m).1 < N := by dsimp [eNoiseIdx]; omega
  dsimp only [seirDiffusion]; rw [dite_eq_right hnlt]
  have hm : (⟨(eNoiseIdx m).1 - N, by dsimp [eNoiseIdx]; omega⟩ : Fin N) = m :=
    Fin.ext (by dsimp [eNoiseIdx]; omega)
  rw [hm]; by_cases hmn : m = n <;> simp [hmn, Ne.symm]

/-- Discounted running cost `f^n(t, x, ℓ^n, h^n)` for region `n`. -/
def seirRunningCost {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓn hn : ℝ) : ℝ :=
  Real.exp (-p.discount * t) * p.pop n *
      ((x (sStateIdx n) + x (eStateIdx n) + x (iStateIdx n)) * ℓn * p.wage +
        p.deathWeight * (p.deathRate * x (iStateIdx n) * p.deathCost +
          p.hospRate * x (iStateIdx n) * p.hospCost)) +
    Real.exp (-p.discount * t) * p.healthCost * hn ^ 2

/-- Definitional unfolding of `Papers.arxiv_2012_06745.seirRunningCost`. -/
theorem seirRunningCost_def {N : ℕ} (p : SeirParams N) (n : Fin N) :
    seirRunningCost p n = fun t x ℓn hn ↦
      Real.exp (-p.discount * t) * p.pop n *
          ((x (sStateIdx n) + x (eStateIdx n) + x (iStateIdx n)) * ℓn * p.wage +
            p.deathWeight * (p.deathRate * x (iStateIdx n) * p.deathCost +
              p.hospRate * x (iStateIdx n) * p.hospCost)) +
        Real.exp (-p.discount * t) * p.healthCost * hn ^ 2 := rfl

@[simp, grind =]
theorem seirRunningCost_apply {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓn hn : ℝ) :
    seirRunningCost p n t x ℓn hn =
      Real.exp (-p.discount * t) * p.pop n *
          ((x (sStateIdx n) + x (eStateIdx n) + x (iStateIdx n)) * ℓn * p.wage +
            p.deathWeight * (p.deathRate * x (iStateIdx n) * p.deathCost +
              p.hospRate * x (iStateIdx n) * p.hospCost)) +
        Real.exp (-p.discount * t) * p.healthCost * hn ^ 2 := rfl

/-- Nonnegativity of `Papers.arxiv_2012_06745.seirRunningCost` under admissible parameters and
nonnegative compartment proportions and lockdown controls. -/
theorem seirRunningCost_nonneg {N : ℕ} {p : SeirParams N} (hp : IsAdmissibleSeirParams p)
    (n : Fin N) (t : ℝ) {x : Fin (3 * N) → ℝ} (hs : 0 ≤ x (sStateIdx n))
    (he : 0 ≤ x (eStateIdx n)) (hi : 0 ≤ x (iStateIdx n)) {ℓn : ℝ} (hℓ : 0 ≤ ℓn) (hn : ℝ) :
    0 ≤ seirRunningCost p n t x ℓn hn := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hpop, hw, hκ, hχ, hpr, hc, ha, hη⟩ := hp
  have hpn := hpop n; rw [seirRunningCost_apply]; positivity

/-! ### 4. Componentwise and Vector Stochastic SEIR Processes -/

/-- Componentwise localized multi-Brownian SEIR SDE system for `(S, E, I, R)` on
`MultiWienerSpace (Fin (2 * N))` under Markovian policies `(ℓ, h)`. -/
def IsSeirComponentProcess {N : ℕ} (p : SeirParams N)
    (ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ)
    (S E I R : Fin N → ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ) : Prop :=
  let xOf (t : ℝ≥0) ω := packState (fun m ↦ S m t ω) (fun m ↦ E m t ω) (fun m ↦ I m t ω)
  (∀ n, IsMultiLocalItoProcess (S n) (fun ω ↦ S n 0 ω)
    (fun t ω ↦ -(∑ k, effectiveLockdownRate (p.beta n k) p.theta (ℓ n (t : ℝ) (xOf t ω))
      (ℓ k (t : ℝ) (xOf t ω)) * S n t ω * I k t ω) - p.vacc (h n (t : ℝ) (xOf t ω)) * S n t ω)
    (fun k t ω ↦ if k = sNoiseIdx n then -p.sigmaS n * S n t ω else 0)) ∧
  (∀ n, IsMultiLocalItoProcess (E n) (fun ω ↦ E n 0 ω)
    (fun t ω ↦ (∑ k, effectiveLockdownRate (p.beta n k) p.theta (ℓ n (t : ℝ) (xOf t ω))
      (ℓ k (t : ℝ) (xOf t ω)) * S n t ω * I k t ω) - p.gamma * E n t ω)
    (fun k t ω ↦ if k = sNoiseIdx n then p.sigmaS n * S n t ω
      else if k = eNoiseIdx n then -p.sigmaE n * E n t ω else 0)) ∧
  (∀ n, IsMultiLocalItoProcess (I n) (fun ω ↦ I n 0 ω)
    (fun t ω ↦ p.gamma * E n t ω - p.recov (h n (t : ℝ) (xOf t ω)) * I n t ω)
    (fun k t ω ↦ if k = eNoiseIdx n then p.sigmaE n * E n t ω else 0)) ∧
  (∀ n, IsMultiLocalItoProcess (R n) (fun ω ↦ R n 0 ω)
    (fun t ω ↦ p.recov (h n (t : ℝ) (xOf t ω)) * I n t ω +
      p.vacc (h n (t : ℝ) (xOf t ω)) * S n t ω) (fun _ _ _ ↦ 0))

/-- Definitional unfolding of `Papers.arxiv_2012_06745.IsSeirComponentProcess`. -/
theorem isSeirComponentProcess_def {N : ℕ} (p : SeirParams N)
    (ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ)
    (S E I R : Fin N → ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ) :
    IsSeirComponentProcess p ℓ h S E I R =
      let xOf (t : ℝ≥0) ω := packState (fun m ↦ S m t ω) (fun m ↦ E m t ω) (fun m ↦ I m t ω)
      ((∀ n, IsMultiLocalItoProcess (S n) (fun ω ↦ S n 0 ω)
        (fun t ω ↦ -(∑ k, effectiveLockdownRate (p.beta n k) p.theta (ℓ n (t : ℝ) (xOf t ω))
          (ℓ k (t : ℝ) (xOf t ω)) * S n t ω * I k t ω) - p.vacc (h n (t : ℝ) (xOf t ω)) * S n t ω)
        (fun k t ω ↦ if k = sNoiseIdx n then -p.sigmaS n * S n t ω else 0)) ∧
      (∀ n, IsMultiLocalItoProcess (E n) (fun ω ↦ E n 0 ω)
        (fun t ω ↦ (∑ k, effectiveLockdownRate (p.beta n k) p.theta (ℓ n (t : ℝ) (xOf t ω))
          (ℓ k (t : ℝ) (xOf t ω)) * S n t ω * I k t ω) - p.gamma * E n t ω)
        (fun k t ω ↦ if k = sNoiseIdx n then p.sigmaS n * S n t ω
          else if k = eNoiseIdx n then -p.sigmaE n * E n t ω else 0)) ∧
      (∀ n, IsMultiLocalItoProcess (I n) (fun ω ↦ I n 0 ω)
        (fun t ω ↦ p.gamma * E n t ω - p.recov (h n (t : ℝ) (xOf t ω)) * I n t ω)
        (fun k t ω ↦ if k = eNoiseIdx n then p.sigmaE n * E n t ω else 0)) ∧
      (∀ n, IsMultiLocalItoProcess (R n) (fun ω ↦ R n 0 ω)
        (fun t ω ↦ p.recov (h n (t : ℝ) (xOf t ω)) * I n t ω +
          p.vacc (h n (t : ℝ) (xOf t ω)) * S n t ω) (fun _ _ _ ↦ 0))) := rfl

@[simp, grind =]
theorem isSeirComponentProcess_iff {N : ℕ} {p : SeirParams N}
    {ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ}
    {S E I R : Fin N → ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ} :
    IsSeirComponentProcess p ℓ h S E I R ↔
      let xOf (t : ℝ≥0) ω := packState (fun m ↦ S m t ω) (fun m ↦ E m t ω) (fun m ↦ I m t ω)
      (∀ n, IsMultiLocalItoProcess (S n) (fun ω ↦ S n 0 ω)
        (fun t ω ↦ -(∑ k, effectiveLockdownRate (p.beta n k) p.theta (ℓ n (t : ℝ) (xOf t ω))
          (ℓ k (t : ℝ) (xOf t ω)) * S n t ω * I k t ω) - p.vacc (h n (t : ℝ) (xOf t ω)) * S n t ω)
        (fun k t ω ↦ if k = sNoiseIdx n then -p.sigmaS n * S n t ω else 0)) ∧
      (∀ n, IsMultiLocalItoProcess (E n) (fun ω ↦ E n 0 ω)
        (fun t ω ↦ (∑ k, effectiveLockdownRate (p.beta n k) p.theta (ℓ n (t : ℝ) (xOf t ω))
          (ℓ k (t : ℝ) (xOf t ω)) * S n t ω * I k t ω) - p.gamma * E n t ω)
        (fun k t ω ↦ if k = sNoiseIdx n then p.sigmaS n * S n t ω
          else if k = eNoiseIdx n then -p.sigmaE n * E n t ω else 0)) ∧
      (∀ n, IsMultiLocalItoProcess (I n) (fun ω ↦ I n 0 ω)
        (fun t ω ↦ p.gamma * E n t ω - p.recov (h n (t : ℝ) (xOf t ω)) * I n t ω)
        (fun k t ω ↦ if k = eNoiseIdx n then p.sigmaE n * E n t ω else 0)) ∧
      (∀ n, IsMultiLocalItoProcess (R n) (fun ω ↦ R n 0 ω)
        (fun t ω ↦ p.recov (h n (t : ℝ) (xOf t ω)) * I n t ω +
          p.vacc (h n (t : ℝ) (xOf t ω)) * S n t ω) (fun _ _ _ ↦ 0)) := Iff.rfl

/-- Vector-form localized multi-Brownian SEIR SDE system for `X_t ∈ ℝ^{3N}` on
`MultiWienerSpace (Fin (2 * N))` under Markovian policies `(ℓ, h)`. -/
def IsSeirVectorProcess {N : ℕ} (p : SeirParams N)
    (ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ) : Prop :=
  ∀ j : Fin (3 * N),
    IsMultiLocalItoProcess (fun t ω ↦ X t ω j) (fun ω ↦ X 0 ω j)
      (fun t ω ↦ seirDrift p (X t ω)
        (fun k ↦ ℓ k (t : ℝ) (X t ω)) (fun k ↦ h k (t : ℝ) (X t ω)) j)
      (fun k t ω ↦ seirDiffusion p (X t ω) j k)

/-- Definitional unfolding of `Papers.arxiv_2012_06745.IsSeirVectorProcess`. -/
theorem isSeirVectorProcess_def {N : ℕ} (p : SeirParams N)
    (ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ) :
    IsSeirVectorProcess p ℓ h X =
      (∀ j : Fin (3 * N),
        IsMultiLocalItoProcess (fun t ω ↦ X t ω j) (fun ω ↦ X 0 ω j)
          (fun t ω ↦ seirDrift p (X t ω)
            (fun k ↦ ℓ k (t : ℝ) (X t ω)) (fun k ↦ h k (t : ℝ) (X t ω)) j)
          (fun k t ω ↦ seirDiffusion p (X t ω) j k)) := rfl

@[simp, grind =]
theorem isSeirVectorProcess_iff {N : ℕ} {p : SeirParams N}
    {ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ}
    {X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ} :
    IsSeirVectorProcess p ℓ h X ↔
      ∀ j : Fin (3 * N),
        IsMultiLocalItoProcess (fun t ω ↦ X t ω j) (fun ω ↦ X 0 ω j)
          (fun t ω ↦ seirDrift p (X t ω)
            (fun k ↦ ℓ k (t : ℝ) (X t ω)) (fun k ↦ h k (t : ℝ) (X t ω)) j)
          (fun k t ω ↦ seirDiffusion p (X t ω) j k) := Iff.rfl

/-- Packing a componentwise SEIR solution `(S, E, I, R)` into `X = (S, E, I)` yields a solution of
the vector SDE. -/
theorem isSeirVectorProcess_of_component {N : ℕ} {p : SeirParams N}
    {ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ}
    {S E I R : Fin N → ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ}
    (hSEIR : IsSeirComponentProcess p ℓ h S E I R) :
    IsSeirVectorProcess p ℓ h
      (fun t ω ↦ packState (fun n ↦ S n t ω) (fun n ↦ E n t ω) (fun n ↦ I n t ω)) := by
  rcases isSeirComponentProcess_iff.mp hSEIR with ⟨hS, hE, hI, _⟩
  rw [isSeirVectorProcess_iff]; intro j
  rcases finThreeMul_cases j with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · convert hS n using 1 <;> [ext t ω; ext ω; ext t ω;
      (ext k t ω; rcases finTwoMul_cases k with ⟨m, rfl⟩ | ⟨m, rfl⟩)] <;> simp
  · convert hE n using 1 <;> [ext t ω; ext ω; ext t ω;
      (ext k t ω; rcases finTwoMul_cases k with ⟨m, rfl⟩ | ⟨m, rfl⟩)] <;> simp
  · convert hI n using 1 <;> [ext t ω; ext ω; ext t ω;
      (ext k t ω; rcases finTwoMul_cases k with ⟨m, rfl⟩ | ⟨m, rfl⟩)] <;> simp

/-- Unpacking a vector SEIR solution `X` together with a removed-compartment process `R` solving
the removal equation yields a full componentwise solution `IsSeirComponentProcess`. -/
theorem isSeirComponentProcess_of_vector {N : ℕ} {p : SeirParams N}
    {ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ}
    {X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ}
    {R : Fin N → ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ}
    (hX : IsSeirVectorProcess p ℓ h X)
    (hR : ∀ n : Fin N, IsMultiLocalItoProcess (R n) (fun ω ↦ R n 0 ω)
      (fun t ω ↦ p.recov (h n (t : ℝ) (X t ω)) * X t ω (iStateIdx n) +
        p.vacc (h n (t : ℝ) (X t ω)) * X t ω (sStateIdx n))
      (fun _ _ _ ↦ 0)) :
    IsSeirComponentProcess p ℓ h
      (fun n t ω ↦ X t ω (sStateIdx n))
      (fun n t ω ↦ X t ω (eStateIdx n))
      (fun n t ω ↦ X t ω (iStateIdx n)) R := by
  rw [isSeirVectorProcess_iff] at hX
  rw [isSeirComponentProcess_iff]; simp only [packState_extract]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, hR⟩
  · convert hX (sStateIdx n) using 1 <;>
      [ext t ω; (ext k t ω; rcases finTwoMul_cases k with ⟨m, rfl⟩ | ⟨m, rfl⟩)] <;> simp
  · convert hX (eStateIdx n) using 1 <;>
      [ext t ω; (ext k t ω; rcases finTwoMul_cases k with ⟨m, rfl⟩ | ⟨m, rfl⟩)] <;> simp
  · convert hX (iStateIdx n) using 1 <;>
      [ext t ω; (ext k t ω; rcases finTwoMul_cases k with ⟨m, rfl⟩ | ⟨m, rfl⟩)] <;> simp

private lemma ae_multiWienerLocalItoIntegral_zero {κ : Type*} [Fintype κ] :
    ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0,
      multiWienerLocalItoIntegral (κ := κ) (fun _ _ _ ↦ 0) t ω = 0 := by
  filter_upwards [ae_all_iff.mpr fun k : κ ↦
    (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k).localItoIntegral_zero_indist
      (.of_forall (continuous_multiWienerCoord k))] with ω hω t
  simp only [multiWienerLocalItoIntegral_apply]
  exact Finset.sum_eq_zero fun k _ ↦ hω k t

/-- Reconstructs a canonical removed-compartment process `R` from any vector SEIR solution `X` and
`ℱ₀`-measurable initial proportions `R₀` whenever the removal flux is strongly predictable and
pathwise locally integrable. -/
theorem exists_removed_isSeirComponentProcess_of_vector {N : ℕ} {p : SeirParams N}
    {ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ}
    {X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ}
    (hX : IsSeirVectorProcess p ℓ h X)
    (R₀ : Fin N → MultiWienerSpace (Fin (2 * N)) → ℝ)
    (hR₀ : ∀ n, StronglyMeasurable[multiWienerFiltration (Fin (2 * N)) 0] (R₀ n))
    (haR_pred : ∀ n, IsStronglyPredictable (multiWienerFiltration (Fin (2 * N)))
      (fun t ω ↦ p.recov (h n (t : ℝ) (X t ω)) * X t ω (iStateIdx n) +
        p.vacc (h n (t : ℝ) (X t ω)) * X t ω (sStateIdx n)))
    (haR_int : ∀ n, ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), ∀ T : ℝ≥0,
      IntegrableOn (fun (s : ℝ≥0) ↦ p.recov (h n (s : ℝ) (X s ω)) * X s ω (iStateIdx n) +
        p.vacc (h n (s : ℝ) (X s ω)) * X s ω (sStateIdx n)) (Set.Ioc 0 T) nnvolume) :
    ∃ R : Fin N → ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ,
      (∀ n ω, R n 0 ω = R₀ n ω) ∧
      IsSeirComponentProcess p ℓ h
        (fun n t ω ↦ X t ω (sStateIdx n))
        (fun n t ω ↦ X t ω (eStateIdx n))
        (fun n t ω ↦ X t ω (iStateIdx n)) R := by
  let P := multiWienerMeasure (Fin (2 * N))
  let ℱ := multiWienerFiltration (Fin (2 * N))
  let aR (n : Fin N) (t : ℝ≥0) (ω : MultiWienerSpace (Fin (2 * N))) : ℝ :=
    p.recov (h n (t : ℝ) (X t ω)) * X t ω (iStateIdx n) +
      p.vacc (h n (t : ℝ) (X t ω)) * X t ω (sStateIdx n)
  let R (n : Fin N) (t : ℝ≥0) (ω : MultiWienerSpace (Fin (2 * N))) : ℝ :=
    R₀ n ω + ∫ s in Set.Ioc 0 t, aR n s ω ∂nnvolume
  refine ⟨R, fun n ω ↦ by simp [R], isSeirComponentProcess_of_vector hX fun n ↦ ?_⟩
  have hR0_pred : IsStronglyPredictable ℱ (fun _ ω ↦ R₀ n ω) :=
    ((locallyBrownianIntegrable_const_iff (P := P)).mpr (hR₀ n)).isStronglyPredictable
  refine ⟨hR0_pred.add (isStronglyPredictable_integral_Ioc (haR_pred n)),
    (haR_int n).mono fun _ hω ↦
      continuous_const.add (continuous_integral_Ioc_of_forall_integrable hω),
    haR_pred n, haR_int n,
    fun _ ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [ae_multiWienerLocalItoIntegral_zero (κ := Fin (2 * N))] with ω hz t
  rw [hz t, add_zero]
  simp only [R, aR, Set.Ioc_self, MeasureTheory.setIntegral_empty, add_zero]

/-! ### 5. Conservation Law, Removed-Compartment Redundancy, and Assumption 4 -/

/-- Any localized multi-Brownian Itô process with zero drift and zero diffusions is
`multiWienerMeasure κ`-indistinguishable from its time-constant initial value `X₀`. -/
theorem isMultiLocalItoProcess_eq_initial_of_zero_drift_diff {κ : Type*} [Fintype κ]
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ (fun _ _ ↦ 0) (fun _ _ _ ↦ 0)) :
    X ≡ᵐ[multiWienerMeasure κ] fun _ ω ↦ X₀ ω := by
  filter_upwards [hX.eq_indist, ae_multiWienerLocalItoIntegral_zero (κ := κ)] with ω hω hz t
  have ht := hω t; rw [hz t, integral_zero, add_zero, add_zero] at ht; exact ht

/-- **SEIR conservation law**: for any componentwise SEIR solution `(S, E, I, R)`, the sum of the
four compartment proportions in each region `n` is almost surely constant in time and equal to its
initial sum. -/
theorem seir_conservation_law {N : ℕ} {p : SeirParams N}
    {ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ}
    {S E I R : Fin N → ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ}
    (hSEIR : IsSeirComponentProcess p ℓ h S E I R) (n : Fin N) :
    (fun t ω ↦ S n t ω + E n t ω + I n t ω + R n t ω) ≡ᵐ[multiWienerMeasure (Fin (2 * N))]
      fun _ ω ↦ S n 0 ω + E n 0 ω + I n 0 ω + R n 0 ω := by
  rcases isSeirComponentProcess_iff.mp hSEIR with ⟨hS, hE, hI, hR⟩
  have hsum := ((hS n).add (hE n)).add ((hI n).add (hR n))
  have hproc : (fun t ω ↦ S n t ω + E n t ω + I n t ω + R n t ω) =
      (S n + E n) + (I n + R n) := by ext t ω; simp only [Pi.add_apply]; ring
  have hzero_proc : IsMultiLocalItoProcess
      (fun t ω ↦ S n t ω + E n t ω + I n t ω + R n t ω)
      (fun ω ↦ S n 0 ω + E n 0 ω + I n 0 ω + R n 0 ω)
      (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) :=
    hsum.congr_ae (hproc ▸ hsum.isStronglyPredictable_X)
      stronglyMeasurable_const (fun _ ↦ stronglyMeasurable_const)
      (.of_forall fun ω t ↦ by rw [hproc])
      (.of_forall fun ω ↦ by simp only [Pi.add_apply]; ring)
      (fun _ ↦ .of_forall fun ω ↦ .of_forall fun t ↦ by simp only [Pi.add_apply]; ring)
      (fun k _ ↦ .of_forall fun ω ↦ .of_forall fun t ↦ by
        rcases finTwoMul_cases k with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
          by_cases hmn : m = n <;> simp [hmn])
  exact isMultiLocalItoProcess_eq_initial_of_zero_drift_diff hzero_proc

/-- When region `n`'s initial compartment proportions sum to `1` a.s., the total proportion
`S^n_t + E^n_t + I^n_t + R^n_t` remains `1` simultaneously for all `t ≥ 0` a.s. -/
theorem seir_conservation_one {N : ℕ} {p : SeirParams N}
    {ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ}
    {S E I R : Fin N → ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ}
    (hSEIR : IsSeirComponentProcess p ℓ h S E I R) {n : Fin N}
    (hinit : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))),
      S n 0 ω + E n 0 ω + I n 0 ω + R n 0 ω = 1) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))),
      ∀ t : ℝ≥0, S n t ω + E n t ω + I n t ω + R n t ω = 1 := by
  filter_upwards [seir_conservation_law hSEIR n, hinit] with ω hcons h0 t
  exact (hcons t).trans h0

/-- Redundancy of the removed compartment `R^n`: `R^n_t` is determined pathwise by the initial sum
and `(S^n_t, E^n_t, I^n_t)`. -/
theorem seir_removed_redundant {N : ℕ} {p : SeirParams N}
    {ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ}
    {S E I R : Fin N → ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ}
    (hSEIR : IsSeirComponentProcess p ℓ h S E I R) (n : Fin N) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))),
      ∀ t : ℝ≥0, R n t ω =
        (S n 0 ω + E n 0 ω + I n 0 ω + R n 0 ω) - (S n t ω + E n t ω + I n t ω) := by
  filter_upwards [seir_conservation_law hSEIR n] with ω hcons t
  linarith [hcons t]

/-- Counterexample to Assumption 4 (`S^n_t + E^n_t + I^n_t + R^n_t = P^n`): whenever initial
compartment proportions sum to `1` a.s. and `P^n ≠ 1`, the conservation law `= P^n` fails. -/
theorem seir_assumption4_false_of_ne_one {N : ℕ} {p : SeirParams N}
    {ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ}
    {S E I R : Fin N → ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ}
    (hSEIR : IsSeirComponentProcess p ℓ h S E I R) {n : Fin N}
    (hinit : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))),
      S n 0 ω + E n 0 ω + I n 0 ω + R n 0 ω = 1)
    (hP : p.pop n ≠ 1) :
    ¬ (∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))),
      ∀ t : ℝ≥0, S n t ω + E n t ω + I n t ω + R n t ω = p.pop n) := by
  intro hpop
  have hae : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), (1 : ℝ) = p.pop n := by
    filter_upwards [seir_conservation_one hSEIR hinit, hpop] with ω h1 hp
    exact (h1 0).symm.trans (hp 0)
  obtain ⟨_, h1P⟩ := hae.exists
  exact hP h1P.symm

/-! ### 6. Expected Cost, Admissible Markovian Strategies, and Nash Equilibrium -/

/-- Markovian feedback strategy `(ℓ^n, h^n) : ℝ → (Fin (3 * N) → ℝ) → ℝ × ℝ` for a single
region planner. -/
abbrev MarkovStrategy (N : ℕ) : Type := ℝ → (Fin (3 * N) → ℝ) → ℝ × ℝ

/-- Admissible Markovian strategy set `𝔸` for each region planner: Borel measurable feedback maps
`α` with values in `[0, 1] × [0, 1]` on `[0, p.horizon] × ℝ^{3N}`. -/
def admissibleMarkovStrategySet {N : ℕ} (p : SeirParams N) : Set (MarkovStrategy N) :=
  {α | Measurable (Function.uncurry α) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) (p.horizon : ℝ), ∀ x : Fin (3 * N) → ℝ,
      (α t x).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (α t x).2 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `Papers.arxiv_2012_06745.admissibleMarkovStrategySet`. -/
theorem admissibleMarkovStrategySet_def {N : ℕ} (p : SeirParams N) :
    admissibleMarkovStrategySet p =
      {α | Measurable (Function.uncurry α) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) (p.horizon : ℝ), ∀ x : Fin (3 * N) → ℝ,
          (α t x).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (α t x).2 ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_admissibleMarkovStrategySet_iff {N : ℕ} {p : SeirParams N}
    {α : MarkovStrategy N} :
    α ∈ admissibleMarkovStrategySet p ↔
      Measurable (Function.uncurry α) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) (p.horizon : ℝ), ∀ x : Fin (3 * N) → ℝ,
          (α t x).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (α t x).2 ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Extracts the regional lockdown feedback policies `ℓ^n(t, x)` from a strategy profile `α`. -/
def lockdownControls {N : ℕ} (α : Fin N → MarkovStrategy N)
    (n : Fin N) (t : ℝ) (x : Fin (3 * N) → ℝ) : ℝ := (α n t x).1
/-- Definitional unfolding of `Papers.arxiv_2012_06745.lockdownControls`. -/
theorem lockdownControls_def {N : ℕ} (α : Fin N → MarkovStrategy N) :
    lockdownControls α = fun n t x ↦ (α n t x).1 := rfl
@[simp, grind =] theorem lockdownControls_apply {N : ℕ} (α : Fin N → MarkovStrategy N)
    (n : Fin N) (t : ℝ) (x : Fin (3 * N) → ℝ) :
    lockdownControls α n t x = (α n t x).1 := rfl

/-- Extracts the regional health-effort feedback policies `h^n(t, x)` from a profile `α`. -/
def healthControls {N : ℕ} (α : Fin N → MarkovStrategy N)
    (n : Fin N) (t : ℝ) (x : Fin (3 * N) → ℝ) : ℝ := (α n t x).2
/-- Definitional unfolding of `Papers.arxiv_2012_06745.healthControls`. -/
theorem healthControls_def {N : ℕ} (α : Fin N → MarkovStrategy N) :
    healthControls α = fun n t x ↦ (α n t x).2 := rfl
@[simp, grind =] theorem healthControls_apply {N : ℕ} (α : Fin N → MarkovStrategy N)
    (n : Fin N) (t : ℝ) (x : Fin (3 * N) → ℝ) :
    healthControls α n t x = (α n t x).2 := rfl

/-- Expected cumulative discounted cost from initial time `t₀` to `p.horizon` for region `n`. -/
def seirExpectedCostFrom {N : ℕ} (p : SeirParams N) (t₀ : ℝ≥0)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ) (n : Fin N) : ℝ :=
  ∫ ω, (∫ s in Set.Ioc t₀ p.horizon,
      seirRunningCost p n (s : ℝ) (X s ω) (ℓ n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω))
        ∂nnvolume) ∂(multiWienerMeasure (Fin (2 * N)))
/-- Definitional unfolding of `Papers.arxiv_2012_06745.seirExpectedCostFrom`. -/
theorem seirExpectedCostFrom_def {N : ℕ} (p : SeirParams N) (t₀ : ℝ≥0)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ) (n : Fin N) :
    seirExpectedCostFrom p t₀ X ℓ h n = ∫ ω, (∫ s in Set.Ioc t₀ p.horizon,
      seirRunningCost p n (s : ℝ) (X s ω) (ℓ n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω))
        ∂nnvolume) ∂(multiWienerMeasure (Fin (2 * N))) := rfl
@[simp, grind =] theorem seirExpectedCostFrom_apply {N : ℕ} (p : SeirParams N) (t₀ : ℝ≥0)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ) (n : Fin N) :
    seirExpectedCostFrom p t₀ X ℓ h n = ∫ ω, (∫ s in Set.Ioc t₀ p.horizon,
      seirRunningCost p n (s : ℝ) (X s ω) (ℓ n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω))
        ∂nnvolume) ∂(multiWienerMeasure (Fin (2 * N))) := rfl

/-- Total expected cumulative discounted cost `J^n` over `[0, p.horizon]` for region `n`. -/
def seirExpectedCost {N : ℕ} (p : SeirParams N)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ) (n : Fin N) : ℝ :=
  seirExpectedCostFrom p 0 X ℓ h n
/-- Definitional unfolding of `Papers.arxiv_2012_06745.seirExpectedCost`. -/
theorem seirExpectedCost_def {N : ℕ} (p : SeirParams N)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ) (n : Fin N) :
    seirExpectedCost p X ℓ h n = seirExpectedCostFrom p 0 X ℓ h n := rfl
@[simp, grind =] theorem seirExpectedCost_apply {N : ℕ} (p : SeirParams N)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ) (n : Fin N) :
    seirExpectedCost p X ℓ h n = ∫ ω, (∫ s in Set.Ioc 0 p.horizon,
      seirRunningCost p n (s : ℝ) (X s ω) (ℓ n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω))
        ∂nnvolume) ∂(multiWienerMeasure (Fin (2 * N))) := rfl

/-- Markovian Nash equilibrium predicate for the `N`-region SEIR differential game under state
response map `XOf`, defined via `GameTheory.IsNashEquilibriumOn` with negated cost payoffs. -/
def IsSeirMarkovianNashEquilibrium {N : ℕ} (p : SeirParams N)
    (XOf : (Fin N → MarkovStrategy N) →
      ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (αStar : Fin N → MarkovStrategy N) : Prop :=
  GameTheory.IsNashEquilibriumOn (fun _ : Fin N ↦ admissibleMarkovStrategySet p)
    (fun n α ↦ -seirExpectedCost p (XOf α) (lockdownControls α) (healthControls α) n) αStar

/-- Definitional unfolding of `Papers.arxiv_2012_06745.IsSeirMarkovianNashEquilibrium`. -/
theorem isSeirMarkovianNashEquilibrium_def {N : ℕ} (p : SeirParams N)
    (XOf : (Fin N → MarkovStrategy N) →
      ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (αStar : Fin N → MarkovStrategy N) :
    IsSeirMarkovianNashEquilibrium p XOf αStar =
      GameTheory.IsNashEquilibriumOn (fun _ : Fin N ↦ admissibleMarkovStrategySet p)
        (fun n α ↦ -seirExpectedCost p (XOf α) (lockdownControls α) (healthControls α) n)
        αStar := rfl

/-- Characterization of `Papers.arxiv_2012_06745.IsSeirMarkovianNashEquilibrium` matching the
cost-minimization unilateral deviation inequality. -/
@[simp, grind =]
theorem isSeirMarkovianNashEquilibrium_iff {N : ℕ} {p : SeirParams N}
    {XOf : (Fin N → MarkovStrategy N) →
      ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ}
    {αStar : Fin N → MarkovStrategy N} :
    IsSeirMarkovianNashEquilibrium p XOf αStar ↔
      (∀ n : Fin N, αStar n ∈ admissibleMarkovStrategySet p) ∧
        ∀ n : Fin N, ∀ αn ∈ admissibleMarkovStrategySet p,
          seirExpectedCost p (XOf αStar) (lockdownControls αStar) (healthControls αStar) n ≤
            seirExpectedCost p (XOf (Function.update αStar n αn))
              (lockdownControls (Function.update αStar n αn))
              (healthControls (Function.update αStar n αn)) n := by
  simp only [IsSeirMarkovianNashEquilibrium, GameTheory.isNashEquilibriumOn_iff, neg_le_neg_iff]

/-! ### 7. Concrete Non-Degenerate Domain Witnesses -/

section Witnesses

private def witnessTravelMatrix (n k : Fin 2) : ℝ := if n = k then 0.9 else 0.1
private def witnessPopulations (n : Fin 2) : ℝ := if n = 0 then 19.54 else 8.91

private def witnessParams : SeirParams 2 :=
  SeirParams.ofTravel 2 10 (2.2 / 13) witnessTravelMatrix 0.9
    (fun _ ↦ 0) (fun _ ↦ 1 / 13) (1 / 5) (fun _ ↦ 0.0002) (fun _ ↦ 0.05)
    0.01 witnessPopulations 172.6 0.0005 1950000 0.002287 (73300 / 13) 100 1000

private lemma isAdmissibleSeirParams_witnessParams : IsAdmissibleSeirParams witnessParams :=
  isAdmissibleSeirParams_ofTravel (by norm_num) (by norm_num) (by norm_num)
    (fun n k ↦ by fin_cases n <;> fin_cases k <;> simp [witnessTravelMatrix] <;> norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
    (fun _ _ ↦ by norm_num) (by norm_num) (fun _ ↦ ⟨by norm_num, by norm_num⟩) (by norm_num)
    (fun n ↦ by fin_cases n <;> simp [witnessPopulations] <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

private lemma witnessParams_pop_ne_one (n : Fin 2) : witnessParams.pop n ≠ 1 := by
  fin_cases n <;> simp [witnessParams, SeirParams.ofTravel, witnessPopulations] <;> norm_num

private lemma isStronglyPredictable_const_val {κ : Type*} (c : ℝ) :
    IsStronglyPredictable (multiWienerFiltration κ) (fun _ _ ↦ c) :=
  stronglyMeasurable_const

private lemma isStronglyPredictable_time_fun {κ : Type*} {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    IsStronglyPredictable (multiWienerFiltration κ) (fun t _ ↦ f t) :=
  (hf.comp (multiWienerFiltration κ).measurable_fst_predictable).stronglyMeasurable

private lemma integrableOn_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    IntegrableOn f (Set.Ioc 0 T) nnvolume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T) hf.continuousOn
  refine (integrableOn_const (by simp [nnvolume_Ioc] : nnvolume (Set.Ioc 0 T) ≠ ⊤)
    (C := C)).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hC s ⟨zero_le, hs.2⟩

private lemma isMultiLocalItoProcess_exp_decay {κ : Type*} [Fintype κ] (c r : ℝ) :
    IsMultiLocalItoProcess (κ := κ)
      (fun t _ ↦ c * Real.exp (-r * (t : ℝ))) (fun _ ↦ c)
      (fun t _ ↦ -r * (c * Real.exp (-r * (t : ℝ)))) (fun _ _ _ ↦ 0) := by
  have hbase := (IsMultiLocalItoProcess.const (κ := κ)
    (ξ := fun _ ↦ c) stronglyMeasurable_const).exp_mul (-r)
  have hpred : IsStronglyPredictable (multiWienerFiltration κ)
      (fun t _ ↦ c * Real.exp (-r * (t : ℝ))) :=
    isStronglyPredictable_time_fun
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul NNReal.continuous_coe))).measurable
  refine hbase.congr_ae hpred (hpred.const_mul (-r)) (fun _ ↦ isStronglyPredictable_const_val 0)
    (.of_forall fun _ _ ↦ by ring) (.of_forall fun _ ↦ rfl)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by ring)

private lemma witness_integrableOn_alt (n : Fin 2) {αn : MarkovStrategy 2}
    (hαn : αn ∈ admissibleMarkovStrategySet witnessParams) :
    let xDet (s : ℝ≥0) : Fin (3 * 2) → ℝ :=
      packState (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1 * Real.exp (-(1 / 13 : ℝ) * (s : ℝ)))
    IntegrableOn (fun s : ℝ≥0 ↦
      seirRunningCost witnessParams n (s : ℝ) (xDet s)
        (αn (s : ℝ) (xDet s)).1 (αn (s : ℝ) (xDet s)).2)
      (Set.Ioc 0 witnessParams.horizon) nnvolume := by
  intro xDet
  obtain ⟨_, _, _, _, _, _, _, _, hr, hpop, hw, hκ, hχ, hpr, hc, ha, hη⟩ :=
    isAdmissibleSeirParams_witnessParams
  have hxDet_cont : Continuous xDet := by
    refine continuous_pi fun j ↦ ?_
    rcases finThreeMul_cases j with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [xDet, continuous_const]
    · simp [xDet, continuous_const]
    · simp only [xDet, packState_iStateIdx]
      exact continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul NNReal.continuous_coe))
  have hpair_meas : Measurable (fun s : ℝ≥0 ↦ αn (s : ℝ) (xDet s)) :=
    hαn.1.comp (NNReal.continuous_coe.measurable.prodMk hxDet_cont.measurable)
  have hgAlt_meas : Measurable (fun s : ℝ≥0 ↦ seirRunningCost witnessParams n (s : ℝ) (xDet s)
      (αn (s : ℝ) (xDet s)).1 (αn (s : ℝ) (xDet s)).2) := by
    simp only [seirRunningCost_apply, xDet, packState_sStateIdx, packState_eStateIdx,
      packState_iStateIdx]
    have hdisc : Measurable (fun s : ℝ≥0 ↦ Real.exp (-witnessParams.discount * (s : ℝ))) :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable
    have hexp : Measurable (fun s : ℝ≥0 ↦ 1 * Real.exp (-(1 / 13 : ℝ) * (s : ℝ))) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul NNReal.continuous_coe))).measurable
    exact ((hdisc.mul_const _).mul
      ((((measurable_const.add measurable_const).add hexp).mul
        (measurable_fst.comp hpair_meas) |>.mul_const _).add
        ((((hexp.const_mul _).mul_const _).add
          ((hexp.const_mul _).mul_const _)).const_mul _))).add
      ((hdisc.mul_const _).mul ((measurable_snd.comp hpair_meas).pow_const 2))
  let C : ℝ := witnessParams.pop n * (1 * 1 * witnessParams.wage +
    witnessParams.deathWeight * (witnessParams.deathRate * 1 * witnessParams.deathCost +
      witnessParams.hospRate * 1 * witnessParams.hospCost)) + witnessParams.healthCost * 1 ^ 2
  refine (integrableOn_const
    (by simp [nnvolume_Ioc] : nnvolume (Set.Ioc 0 witnessParams.horizon) ≠ ⊤)
    (C := C)).mono' hgAlt_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hαs := hαn.2 (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩ (xDet s)
  have hnn : 0 ≤ seirRunningCost witnessParams n (s : ℝ) (xDet s)
      (αn (s : ℝ) (xDet s)).1 (αn (s : ℝ) (xDet s)).2 := by
    refine seirRunningCost_nonneg isAdmissibleSeirParams_witnessParams n (s : ℝ) ?_ ?_ ?_
      hαs.1.1 _
    · simp [xDet]
    · simp [xDet]
    · simp only [xDet, packState_iStateIdx]; positivity
  have hdisc_le : Real.exp (-witnessParams.discount * (s : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg])
  have hexp_le : 1 * Real.exp (-(1 / 13 : ℝ) * (s : ℝ)) ≤ 1 := by
    rw [one_mul]; exact Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg])
  have hexp_nn : 0 ≤ 1 * Real.exp (-(1 / 13 : ℝ) * (s : ℝ)) := by positivity
  have hsq_le : (αn (s : ℝ) (xDet s)).2 ^ 2 ≤ 1 ^ 2 := by nlinarith [hαs.2.1, hαs.2.2]
  have hpn := (hpop n).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  simp only [seirRunningCost_apply, xDet, packState_sStateIdx, packState_eStateIdx,
    packState_iStateIdx, zero_add]
  have ht1 : Real.exp (-witnessParams.discount * (s : ℝ)) * witnessParams.pop n *
      (1 * Real.exp (-(1 / 13 : ℝ) * (s : ℝ)) * (αn (s : ℝ) (xDet s)).1 * witnessParams.wage +
        witnessParams.deathWeight * (witnessParams.deathRate *
          (1 * Real.exp (-(1 / 13 : ℝ) * (s : ℝ))) * witnessParams.deathCost +
          witnessParams.hospRate * (1 * Real.exp (-(1 / 13 : ℝ) * (s : ℝ))) *
            witnessParams.hospCost)) ≤
      1 * witnessParams.pop n * (1 * 1 * witnessParams.wage +
        witnessParams.deathWeight * (witnessParams.deathRate * 1 * witnessParams.deathCost +
          witnessParams.hospRate * 1 * witnessParams.hospCost)) := by
    have hℓ0 := hαs.1.1; have hℓ1 := hαs.1.2
    have hmul : 1 * Real.exp (-(1 / 13 : ℝ) * (s : ℝ)) * (αn (s : ℝ) (xDet s)).1 ≤ 1 * 1 := by
      gcongr
    gcongr
  have ht2 : Real.exp (-witnessParams.discount * (s : ℝ)) * witnessParams.healthCost *
      (αn (s : ℝ) (xDet s)).2 ^ 2 ≤ 1 * witnessParams.healthCost * 1 ^ 2 := by gcongr
  linarith

/-- **Non-degenerate infective-decay witness** on `SeirParams 2`: with strict parameter
admissibility (`β > 0, γ > 0, λ > 0, σs > 0, σe > 0, P > 1`), zero initial susceptible/exposed
proportions, and full initial infectiousness (`I₀ = 1`), the exponential decay solution satisfies
`IsSeirComponentProcess`, `IsSeirVectorProcess`, proportion conservation `= 1` (falsifying
Assumption 4), and `IsSeirMarkovianNashEquilibrium` at `α* = 0`. -/
theorem seirWitness_infectiveDecay :
    ∃ (p : SeirParams 2)
      (S E I R : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin (2 * 2)) → ℝ)
      (XOf : (Fin 2 → MarkovStrategy 2) →
        ℝ≥0 → MultiWienerSpace (Fin (2 * 2)) → Fin (3 * 2) → ℝ)
      (αStar : Fin 2 → MarkovStrategy 2),
      IsAdmissibleSeirParams p ∧
      (∀ n, p.pop n ≠ 1) ∧
      (∀ α, IsSeirComponentProcess p (lockdownControls α) (healthControls α) S E I R) ∧
      (∀ α, IsSeirVectorProcess p (lockdownControls α) (healthControls α) (XOf α)) ∧
      (∀ n, ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * 2))),
        ∀ t : ℝ≥0, S n t ω + E n t ω + I n t ω + R n t ω = 1) ∧
      (∀ n, ¬ (∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * 2))),
        ∀ t : ℝ≥0, S n t ω + E n t ω + I n t ω + R n t ω = p.pop n)) ∧
      IsSeirMarkovianNashEquilibrium p XOf αStar := by
  let p := witnessParams; let lam : ℝ := 1 / 13
  let S : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin (2 * 2)) → ℝ := fun _ _ _ ↦ 0
  let E : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin (2 * 2)) → ℝ := fun _ _ _ ↦ 0
  let I : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin (2 * 2)) → ℝ :=
    fun _ t _ ↦ 1 * Real.exp (-lam * (t : ℝ))
  let R : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin (2 * 2)) → ℝ :=
    fun _ t _ ↦ 1 - 1 * Real.exp (-lam * (t : ℝ))
  let X : ℝ≥0 → MultiWienerSpace (Fin (2 * 2)) → Fin (3 * 2) → ℝ :=
    fun t ω ↦ packState (fun n ↦ S n t ω) (fun n ↦ E n t ω) (fun n ↦ I n t ω)
  let XOf : (Fin 2 → MarkovStrategy 2) →
      ℝ≥0 → MultiWienerSpace (Fin (2 * 2)) → Fin (3 * 2) → ℝ := fun _ ↦ X
  let αStar : Fin 2 → MarkovStrategy 2 := fun _ _ _ ↦ (0, 0)
  have hcomp : ∀ α, IsSeirComponentProcess p (lockdownControls α) (healthControls α) S E I R := by
    intro α; rw [isSeirComponentProcess_iff]
    have hpv : p.vacc = fun _ ↦ 0 := rfl; have hpr : p.recov = fun _ ↦ lam := rfl
    simp only [hpv, hpr]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
    · have h0 := IsMultiLocalItoProcess.const (κ := Fin (2 * 2)) (ξ := fun _ ↦ (0 : ℝ))
        stronglyMeasurable_const
      simpa [S] using h0
    · have h0 := IsMultiLocalItoProcess.const (κ := Fin (2 * 2)) (ξ := fun _ ↦ (0 : ℝ))
        stronglyMeasurable_const
      simpa [S, E] using h0
    · have hId := isMultiLocalItoProcess_exp_decay (κ := Fin (2 * 2)) 1 lam
      have h0p : IsStronglyPredictable (multiWienerFiltration (Fin (2 * 2))) (E n) :=
        isStronglyPredictable_const_val 0
      refine hId.congr_ae hId.isStronglyPredictable_X
        ((h0p.const_mul p.gamma).sub (hId.isStronglyPredictable_X.const_mul lam))
        (fun k ↦ by
          by_cases hk : k = eNoiseIdx n
          · simpa only [hk, ↓reduceIte] using h0p.const_mul (p.sigmaE n)
          · simpa only [hk, ↓reduceIte] using isStronglyPredictable_const_val 0)
        (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp [I])
        (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [E, I])
        (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
          by_cases hk : k = eNoiseIdx n <;> simp [E, hk])
    · have hRd := (IsMultiLocalItoProcess.const (κ := Fin (2 * 2)) (ξ := fun _ ↦ (1 : ℝ))
        stronglyMeasurable_const).sub (isMultiLocalItoProcess_exp_decay (κ := Fin (2 * 2)) 1 lam)
      have hId := isMultiLocalItoProcess_exp_decay (κ := Fin (2 * 2)) 1 lam
      have h0p : IsStronglyPredictable (multiWienerFiltration (Fin (2 * 2))) (S n) :=
        isStronglyPredictable_const_val 0
      refine hRd.congr_ae hRd.isStronglyPredictable_X
        ((hId.isStronglyPredictable_X.const_mul lam).add (h0p.const_mul 0))
        (fun _ ↦ isStronglyPredictable_const_val 0) (.of_forall fun _ _ ↦ rfl)
        (.of_forall fun _ ↦ by simp [R])
        (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [S, I])
        (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
  have hinit : ∀ n, ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * 2))),
      S n 0 ω + E n 0 ω + I n 0 ω + R n 0 ω = 1 := fun _ ↦ .of_forall fun _ ↦ by simp [S, E, I, R]
  refine ⟨p, S, E, I, R, XOf, αStar, isAdmissibleSeirParams_witnessParams, witnessParams_pop_ne_one,
    hcomp, fun α ↦ isSeirVectorProcess_of_component (hcomp α),
    fun n ↦ seir_conservation_one (n := n) (hcomp αStar) (hinit n),
    fun n ↦ seir_assumption4_false_of_ne_one (n := n) (hcomp αStar) (hinit n)
      (witnessParams_pop_ne_one n),
    ?_⟩
  rw [isSeirMarkovianNashEquilibrium_iff]
  refine ⟨fun n ↦ ⟨measurable_const, fun _ _ _ ↦ ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩,
    fun n αn hαn ↦ ?_⟩
  let xDet (s : ℝ≥0) : Fin (3 * 2) → ℝ :=
    packState (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1 * Real.exp (-lam * (s : ℝ)))
  let gStar (s : ℝ≥0) : ℝ := seirRunningCost p n (s : ℝ) (xDet s) 0 0
  let gAlt (s : ℝ≥0) : ℝ :=
    seirRunningCost p n (s : ℝ) (xDet s) (αn (s : ℝ) (xDet s)).1 (αn (s : ℝ) (xDet s)).2
  have hgStar_int : IntegrableOn gStar (Set.Ioc 0 p.horizon) nnvolume := by
    refine integrableOn_of_continuous ?_ p.horizon
    have hcomp1 : Continuous (fun s : ℝ≥0 ↦ Real.exp (-lam * (s : ℝ))) :=
      Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
    have hcomp2 : Continuous (fun s : ℝ≥0 ↦ Real.exp (-p.discount * (s : ℝ))) :=
      Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
    simp only [gStar, seirRunningCost_apply, xDet, packState_sStateIdx, packState_eStateIdx,
      packState_iStateIdx]; fun_prop
  have hgAlt_int : IntegrableOn gAlt (Set.Ioc 0 p.horizon) nnvolume :=
    witness_integrableOn_alt n hαn
  have hLHS : seirExpectedCost p (XOf αStar) (lockdownControls αStar)
      (healthControls αStar) n = ∫ s in Set.Ioc 0 p.horizon, gStar s ∂nnvolume := by
    simp only [seirExpectedCost_apply, XOf, X, lockdownControls_apply, healthControls_apply, αStar]
    rw [show (fun ω : MultiWienerSpace (Fin (2 * 2)) ↦ ∫ s in Set.Ioc 0 p.horizon,
        seirRunningCost p n (s : ℝ) (packState (fun n ↦ S n s ω) (fun n ↦ E n s ω)
          (fun n ↦ I n s ω)) 0 0 ∂nnvolume) =
        fun _ ↦ ∫ s in Set.Ioc 0 p.horizon, gStar s ∂nnvolume from rfl,
      integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  have hRHS : seirExpectedCost p (XOf (Function.update αStar n αn))
      (lockdownControls (Function.update αStar n αn))
      (healthControls (Function.update αStar n αn)) n =
      ∫ s in Set.Ioc 0 p.horizon, gAlt s ∂nnvolume := by
    simp only [seirExpectedCost_apply, XOf, X, lockdownControls_apply, healthControls_apply,
      Function.update_self]
    rw [show (fun ω : MultiWienerSpace (Fin (2 * 2)) ↦ ∫ s in Set.Ioc 0 p.horizon,
        seirRunningCost p n (s : ℝ) (packState (fun n ↦ S n s ω) (fun n ↦ E n s ω)
          (fun n ↦ I n s ω)) (αn (s : ℝ) (packState (fun n ↦ S n s ω) (fun n ↦ E n s ω)
            (fun n ↦ I n s ω))).1 (αn (s : ℝ) (packState (fun n ↦ S n s ω) (fun n ↦ E n s ω)
            (fun n ↦ I n s ω))).2 ∂nnvolume) =
        fun _ ↦ ∫ s in Set.Ioc 0 p.horizon, gAlt s ∂nnvolume from rfl,
      integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  rw [hLHS, hRHS]
  refine setIntegral_mono_on hgStar_int hgAlt_int measurableSet_Ioc fun s hs ↦ ?_
  have hαs := hαn.2 (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩ (xDet s)
  obtain ⟨_, _, _, _, _, _, _, _, _, hpop, hw, _, _, _, _, _, hη⟩ :=
    isAdmissibleSeirParams_witnessParams
  have hpn := (hpop n).le
  simp only [gStar, gAlt, seirRunningCost_apply, xDet, packState_sStateIdx, packState_eStateIdx,
    packState_iStateIdx]
  have h1 : 0 ≤ Real.exp (-p.discount * (s : ℝ)) * p.pop n *
      ((0 + 0 + 1 * Real.exp (-lam * (s : ℝ))) * (αn (s : ℝ) (xDet s)).1 * p.wage) := by
    have hℓ0 := hαs.1.1; positivity
  have h2 : 0 ≤ Real.exp (-p.discount * (s : ℝ)) * p.healthCost *
      (αn (s : ℝ) (xDet s)).2 ^ 2 := by positivity
  linarith [mul_add (Real.exp (-p.discount * (s : ℝ)) * p.pop n)
    ((0 + 0 + 1 * Real.exp (-lam * (s : ℝ))) * (αn (s : ℝ) (xDet s)).1 * p.wage)
    (p.deathWeight * (p.deathRate * (1 * Real.exp (-lam * (s : ℝ))) * p.deathCost +
      p.hospRate * (1 * Real.exp (-lam * (s : ℝ))) * p.hospCost))]

/-- **Genuinely noisy stochastic-exponential SEIR witness** on `SeirParams 2`: with strict
parameter admissibility (`β > 0, γ > 0, λ > 0, σs > 0, σe > 0, P > 1`), `S = 0`, and strictly
positive noisy exposed compartment
`E n t ω = E₀ n * exp (-γ t) * stochasticExp (-σ_{e_n}) t ω`, there exist `I, R` solving
`IsSeirComponentProcess` and `IsSeirVectorProcess` with strictly negative `E`-channel diffusion
and conserved proportion sum `= 1 ≠ P^n`. -/
theorem seirWitness_stochasticExp :
    ∃ (p : SeirParams 2) (E₀ : Fin 2 → ℝ)
      (S E I R : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin (2 * 2)) → ℝ)
      (ℓ h : Fin 2 → ℝ → (Fin (3 * 2) → ℝ) → ℝ),
      IsAdmissibleSeirParams p ∧ (∀ n, 0 < E₀ n) ∧ (∀ n, p.pop n ≠ 1) ∧
      (∀ n t ω, S n t ω = 0) ∧
      (∀ n t ω, E n t ω = E₀ n * Real.exp (-p.gamma * (t : ℝ)) *
        (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin (2 * 2)) (eNoiseIdx n)).stochasticExp
          (fun _ _ ↦ -p.sigmaE n) t ω) ∧
      (∀ n t ω, seirDiffusion p
        (packState (fun m ↦ S m t ω) (fun m ↦ E m t ω) (fun m ↦ I m t ω))
        (eStateIdx n) (eNoiseIdx n) < 0) ∧
      IsSeirComponentProcess p ℓ h S E I R ∧
      IsSeirVectorProcess p ℓ h
        (fun t ω ↦ packState (fun n ↦ S n t ω) (fun n ↦ E n t ω) (fun n ↦ I n t ω)) ∧
      (∀ n, ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * 2))),
        ∀ t : ℝ≥0, S n t ω + E n t ω + I n t ω + R n t ω = 1) ∧
      (∀ n, ¬ (∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * 2))),
        ∀ t : ℝ≥0, S n t ω + E n t ω + I n t ω + R n t ω = p.pop n)) := by
  classical
  let p := witnessParams; let lam : ℝ := 1 / 13
  let E₀ : Fin 2 → ℝ := fun _ ↦ 0.1; let I₀ : Fin 2 → ℝ := fun _ ↦ 0.1
  let R₀ : Fin 2 → ℝ := fun _ ↦ 0.8
  let P := multiWienerMeasure (Fin (2 * 2)); let ℱ := multiWienerFiltration (Fin (2 * 2))
  let S : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin (2 * 2)) → ℝ := fun _ _ _ ↦ 0
  let Z (n : Fin 2) : ℝ≥0 → MultiWienerSpace (Fin (2 * 2)) → ℝ :=
    (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin (2 * 2)) (eNoiseIdx n)).stochasticExp
      (fun _ _ ↦ -p.sigmaE n)
  let E (n : Fin 2) (t : ℝ≥0) (ω : MultiWienerSpace (Fin (2 * 2))) : ℝ :=
    E₀ n * Real.exp (-p.gamma * (t : ℝ)) * Z n t ω
  let A (n : Fin 2) (t : ℝ≥0) (ω : MultiWienerSpace (Fin (2 * 2))) : ℝ :=
    ∫ s in Set.Ioc 0 t, Real.exp (lam * (s : ℝ)) * E n s ω ∂nnvolume
  let U (n : Fin 2) (t : ℝ≥0) (ω : MultiWienerSpace (Fin (2 * 2))) : ℝ :=
    Real.exp (-lam * (t : ℝ)) * ((E₀ n + I₀ n) + lam * A n t ω)
  let I (n : Fin 2) (t : ℝ≥0) (ω : MultiWienerSpace (Fin (2 * 2))) : ℝ := U n t ω - E n t ω
  let R (n : Fin 2) (t : ℝ≥0) (ω : MultiWienerSpace (Fin (2 * 2))) : ℝ :=
    (E₀ n + I₀ n + R₀ n) - U n t ω
  let ℓ : Fin 2 → ℝ → (Fin (3 * 2) → ℝ) → ℝ := fun _ _ _ ↦ 0
  let h : Fin 2 → ℝ → (Fin (3 * 2) → ℝ) → ℝ := fun _ _ _ ↦ 0
  have hZ (n : Fin 2) : IsMultiLocalItoProcess (Z n) (fun _ ↦ 1) (fun _ _ ↦ 0)
      (fun k t ω ↦ if k = eNoiseIdx n then -p.sigmaE n * Z n t ω else 0) := by
    let hW := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin (2 * 2)) (eNoiseIdx n)
    have hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ multiWienerCoord (eNoiseIdx n) t ω :=
      .of_forall (continuous_multiWienerCoord (eNoiseIdx n))
    let H : ℝ≥0 → MultiWienerSpace (Fin (2 * 2)) → ℝ := fun _ _ ↦ -p.sigmaE n
    have hH_loc : LocallyBrownianIntegrable ℱ P H :=
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
    have hb_loc (k : Fin (2 * 2)) : LocallyBrownianIntegrable ℱ P
        (fun t ω ↦ if k = eNoiseIdx n then -p.sigmaE n * Z n t ω else 0) := by
      by_cases hk : k = eNoiseIdx n
      · subst hk; simpa only [↓reduceIte, mul_comm (-p.sigmaE n)] using
          hW.locallyBrownianIntegrable_stochasticExp_mul hcW hH_loc
      · simp only [hk, ↓reduceIte]
        exact (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
    refine ⟨hW.isStronglyPredictable_stochasticExp stronglyMeasurable_const,
      hW.ae_continuous_stochasticExp hcW hH_loc, stronglyMeasurable_const,
      .of_forall fun _ _ ↦ integrableOn_zero, hb_loc, ?_⟩
    have hzero_other : ∀ k : Fin (2 * 2), ∀ᵐ ω ∂P, ∀ t : ℝ≥0, k ≠ eNoiseIdx n →
        (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin (2 * 2)) k).localItoIntegral
          (fun t ω ↦ if k = eNoiseIdx n then -p.sigmaE n * Z n t ω else 0) t ω = 0 := by
      intro k; by_cases hk : k = eNoiseIdx n
      · exact .of_forall fun _ _ hne ↦ absurd hk hne
      · rw [show (fun t ω ↦ if k = eNoiseIdx n then -p.sigmaE n * Z n t ω else 0) = 0 from
          funext₂ fun _ _ ↦ ite_eq_right hk]
        exact ((isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral_zero_indist
          (.of_forall (continuous_multiWienerCoord k))).mono fun _ hω t _ ↦ hω t
    have hself : hW.localItoIntegral
        (fun t ω ↦ if eNoiseIdx n = eNoiseIdx n then -p.sigmaE n * Z n t ω else 0) =
        hW.localItoIntegral (fun t ω ↦ Z n t ω * H t ω) := by
      congr 1; ext (t : ℝ≥0) ω; simp [H, mul_comm]
    filter_upwards [hW.stochasticExp_eq_one_add_localItoIntegral_indist hcW hH_loc,
      ae_all_iff.mpr hzero_other] with ω hsde hother t
    have hsum_eq : multiWienerLocalItoIntegral
        (fun k s ω' ↦ if k = eNoiseIdx n then -p.sigmaE n * Z n s ω' else 0) t ω =
        hW.localItoIntegral (fun s ω' ↦ Z n s ω' * H s ω') t ω := by
      simp only [multiWienerLocalItoIntegral_apply]
      rw [Finset.sum_eq_single (eNoiseIdx n)
        (fun k _ hk ↦ hother k t hk) (fun hm ↦ absurd (Finset.mem_univ (eNoiseIdx n)) hm),
        ← hself]
    rw [integral_zero, add_zero, hsum_eq]; exact hsde t
  have hE_aux (n : Fin 2) : IsMultiLocalItoProcess (E n) (fun _ ↦ E₀ n)
      (fun t ω ↦ -p.gamma * E n t ω)
      (fun k t ω ↦ if k = eNoiseIdx n then -p.sigmaE n * E n t ω else 0) := by
    have hstep := ((hZ n).exp_mul (-p.gamma)).smul (E₀ n)
    have hE_eq : E n = fun (t : ℝ≥0) ω ↦ E₀ n * (Real.exp (-p.gamma * (t : ℝ)) * Z n t ω) := by
      ext (t : ℝ≥0) ω; dsimp only [E]
      exact mul_assoc (E₀ n) (Real.exp (-p.gamma * (t : ℝ))) (Z n t ω)
    have hE_pred : IsStronglyPredictable ℱ (E n) := hE_eq ▸ hstep.isStronglyPredictable_X
    refine hstep.congr_ae hE_pred (hE_pred.const_mul (-p.gamma))
      (fun k ↦ by
        by_cases hk : k = eNoiseIdx n
        · simpa only [hk, ↓reduceIte] using hE_pred.const_mul (-p.sigmaE n)
        · simpa only [hk, ↓reduceIte] using isStronglyPredictable_const_val (κ := Fin (2 * 2)) 0)
      (.of_forall fun ω (t : ℝ≥0) ↦
        (mul_assoc (E₀ n) (Real.exp (-p.gamma * (t : ℝ))) (Z n t ω)).symm)
      (.of_forall fun _ ↦ mul_one _)
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun (t : ℝ≥0) ↦ by dsimp [E]; ring)
      (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun (t : ℝ≥0) ↦ by
        dsimp [E]; by_cases hk : k = eNoiseIdx n <;> simp [hk]; ring)
  have hA_aux (n : Fin 2) : IsMultiLocalItoProcess (A n) (fun _ ↦ 0)
      (fun t ω ↦ Real.exp (lam * (t : ℝ)) * E n t ω) (fun _ _ _ ↦ 0) := by
    have hfA_pred : IsStronglyPredictable ℱ (fun t ω ↦ Real.exp (lam * (t : ℝ)) * E n t ω) :=
      (isStronglyPredictable_time_fun (Real.continuous_exp.comp
        (continuous_const.mul NNReal.continuous_coe)).measurable).mul
        (hE_aux n).isStronglyPredictable_X
    have hfA_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        IntegrableOn (fun (s : ℝ≥0) ↦ Real.exp (lam * (s : ℝ)) * E n s ω)
          (Set.Ioc 0 T) nnvolume :=
      (hE_aux n).ae_continuous_X.mono fun ω hcE T ↦ integrableOn_of_continuous
        ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul hcE) T
    refine ⟨isStronglyPredictable_integral_Ioc hfA_pred,
      hfA_int.mono fun _ hi ↦ continuous_integral_Ioc_of_forall_integrable hi,
      hfA_pred, hfA_int,
      fun _ ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [ae_multiWienerLocalItoIntegral_zero (κ := Fin (2 * 2))] with ω hz t
    rw [hz t, add_zero]; dsimp only [A]; rw [zero_add]
  have hU_aux (n : Fin 2) : IsMultiLocalItoProcess (U n) (fun _ ↦ E₀ n + I₀ n)
      (fun t ω ↦ -lam * U n t ω + lam * E n t ω) (fun _ _ _ ↦ 0) := by
    have hB := (IsMultiLocalItoProcess.const (κ := Fin (2 * 2))
      (ξ := fun _ ↦ E₀ n + I₀ n) stronglyMeasurable_const).add ((hA_aux n).smul lam)
    have hstep := hB.exp_mul (-lam)
    have hU_eq : U n = fun (t : ℝ≥0) ω ↦
        Real.exp (-lam * (t : ℝ)) * ((E₀ n + I₀ n) + lam * A n t ω) := rfl
    have hU_pred : IsStronglyPredictable ℱ (U n) := hU_eq ▸ hstep.isStronglyPredictable_X
    refine hstep.congr_ae hU_pred
      ((hU_pred.const_mul (-lam)).add ((hE_aux n).isStronglyPredictable_X.const_mul lam))
      (fun _ ↦ isStronglyPredictable_const_val 0) (.of_forall fun _ _ ↦ rfl)
      (.of_forall fun _ ↦ by simp)
      (fun _ ↦ .of_forall fun ω ↦ .of_forall fun (t : ℝ≥0) ↦ by
        simp only [Pi.add_apply, zero_add]
        have hexp1 : Real.exp (-lam * (t : ℝ)) * Real.exp (lam * (t : ℝ)) = 1 := by
          rw [← Real.exp_add, show -lam * (t : ℝ) + lam * (t : ℝ) = 0 by ring, Real.exp_zero]
        dsimp [U]
        calc Real.exp (-lam * (t : ℝ)) *
              (-lam * (E₀ n + I₀ n + lam * A n t ω) + lam * (Real.exp (lam * (t : ℝ)) * E n t ω))
            = -lam * (Real.exp (-lam * (t : ℝ)) * (E₀ n + I₀ n + lam * A n t ω)) +
                lam * ((Real.exp (-lam * (t : ℝ)) * Real.exp (lam * (t : ℝ))) * E n t ω) := by
              ring
          _ = -lam * (Real.exp (-lam * (t : ℝ)) * (E₀ n + I₀ n + lam * A n t ω)) +
                lam * E n t ω := by rw [hexp1, one_mul])
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
  have hcomp : IsSeirComponentProcess p ℓ h S E I R := by
    rw [isSeirComponentProcess_iff]
    have hpv : p.vacc = fun _ ↦ 0 := rfl; have hpr : p.recov = fun _ ↦ lam := rfl
    simp only [hpv, hpr]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
    · have h0 := IsMultiLocalItoProcess.const (κ := Fin (2 * 2)) (ξ := fun _ ↦ (0 : ℝ))
        stronglyMeasurable_const
      simpa [S] using h0
    · have hE_loc := hE_aux n
      refine hE_loc.congr_ae hE_loc.isStronglyPredictable_X
        (by
          simp only [S, mul_zero, zero_mul, Finset.sum_const_zero]
          exact (isStronglyPredictable_const_val 0).sub
            (hE_loc.isStronglyPredictable_X.const_mul p.gamma))
        (fun k ↦ by
          by_cases hk : k = eNoiseIdx n
          · subst hk
            simp only [S, mul_zero, ite_eq_right (eNoiseIdx_ne_sNoiseIdx n n), ↓reduceIte]
            exact hE_loc.isStronglyPredictable_X.const_mul (-p.sigmaE n)
          · by_cases hsk : k = sNoiseIdx n
            · subst hsk; simp only [S, mul_zero, ↓reduceIte]
              exact isStronglyPredictable_const_val 0
            · simp only [hsk, hk, ↓reduceIte]; exact isStronglyPredictable_const_val 0)
        (.of_forall fun _ _ ↦ rfl) hE_loc.zero_ae_eq.symm
        (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [S])
        (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
          by_cases hk : k = eNoiseIdx n
          · subst hk; simp only [S, mul_zero, ite_eq_right (eNoiseIdx_ne_sNoiseIdx n n), ↓reduceIte]
          · by_cases hsk : k = sNoiseIdx n
            · subst hsk; simp [S, ite_eq_right (sNoiseIdx_ne_eNoiseIdx n n)]
            · simp [hsk, hk])
    · have hI_loc := (hU_aux n).sub (hE_aux n)
      have hI_pred : IsStronglyPredictable ℱ (I n) := hI_loc.isStronglyPredictable_X
      refine hI_loc.congr_ae hI_pred
        (((hE_aux n).isStronglyPredictable_X.const_mul p.gamma).sub (hI_pred.const_mul lam))
        (fun k ↦ by
          by_cases hk : k = eNoiseIdx n
          · simpa only [hk, ↓reduceIte] using
              (hE_aux n).isStronglyPredictable_X.const_mul (p.sigmaE n)
          · simpa only [hk, ↓reduceIte] using isStronglyPredictable_const_val 0)
        (.of_forall fun _ _ ↦ rfl) hI_loc.zero_ae_eq.symm
        (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp only [Pi.sub_apply, I]; ring)
        (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
          by_cases hk : k = eNoiseIdx n <;> simp [hk])
    · have hR_loc := (IsMultiLocalItoProcess.const (κ := Fin (2 * 2))
        (ξ := fun _ ↦ E₀ n + I₀ n + R₀ n) stronglyMeasurable_const).sub (hU_aux n)
      have hI_pred : IsStronglyPredictable ℱ (I n) :=
        ((hU_aux n).sub (hE_aux n)).isStronglyPredictable_X
      have hS_pred : IsStronglyPredictable ℱ (S n) := isStronglyPredictable_const_val 0
      refine hR_loc.congr_ae hR_loc.isStronglyPredictable_X
        ((hI_pred.const_mul lam).add (hS_pred.const_mul 0))
        (fun _ ↦ isStronglyPredictable_const_val 0)
        (.of_forall fun _ _ ↦ rfl) hR_loc.zero_ae_eq.symm
        (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp only [Pi.sub_apply, S, I]; ring)
        (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
  have hinit : ∀ n, ∀ᵐ ω ∂P, S n 0 ω + E n 0 ω + I n 0 ω + R n 0 ω = 1 := fun n ↦
    .of_forall fun ω ↦ by
      have hsum1 : E₀ n + I₀ n + R₀ n = 1 := by norm_num [E₀, I₀, R₀]
      simp only [S, I, R]; linarith
  refine ⟨p, E₀, S, E, I, R, ℓ, h, isAdmissibleSeirParams_witnessParams,
    fun _ ↦ by norm_num [E₀], witnessParams_pop_ne_one, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun n t ω ↦ ?_, hcomp, isSeirVectorProcess_of_component hcomp,
    fun n ↦ seir_conservation_one hcomp (hinit n),
    fun n ↦ seir_assumption4_false_of_ne_one hcomp (hinit n) (witnessParams_pop_ne_one n)⟩
  simp only [seirDiffusion_eStateIdx_eNoiseIdx, ↓reduceIte, packState_eStateIdx]
  have hσ : 0 < p.sigmaE n := (isAdmissibleSeirParams_witnessParams.2.2.2.2.2.2.2.1 n).2
  have hE0 : 0 < E₀ n := by norm_num [E₀]
  have hZpos : 0 < Z n t ω :=
    (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin (2 * 2)) (eNoiseIdx n)).stochasticExp_pos
      _ t ω
  have hEpos : 0 < E n t ω := mul_pos (mul_pos hE0 (Real.exp_pos _)) hZpos
  nlinarith

end Witnesses

end Papers.arxiv_2012_06745

end
end
