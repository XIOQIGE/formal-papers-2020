/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Adriano Festa, Luciano
   Marzufero, "A hybrid control framework for an optimal visiting problem", arXiv:2012.07705v1,
   https://arxiv.org/abs/2012.07705, DOI: https://doi.org/10.1016/j.ifacol.2021.08.505. Original
   paper copyright (c) 2020 Fabio Bagagiolo, Adriano Festa, Luciano Marzufero, licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2012_07705.HybridSwitching
public import «Papers».arxiv_2012_07705.OptimalStoppingUniqueness

/-!
# Coupled Optimal-Stopping Hamilton–Jacobi System (Theorems 2.4 and 2.5)

Formalization of Section 2.5 (`arXiv:2012.07705`, lines 1109–1148) characterizing the hierarchical
value functions `V_p` and the full family `V = \{V_p : p \in \mathcal{I}\}` via the coupled system
of time-dependent optimal-stopping Hamilton–Jacobi variational inequalities, together with formal
`\mathrm{BUC}` nonexistence counterexamples for unbounded `targetDistanceSwitchingCost` and planar
two-target (`d = 2, m = 2, N = 2`) witnesses:
1. **Mode-dependent Hamiltonian (`H^p(x, t, \xi)`, lines 1110–1113)**:
   `modeHamiltonian A f ℓ x t p ξ = \sup_{a \in A} \{-f(x, a, p) \cdot \xi - \ell(x, a, p, t)\}`.
2. **Repaired mode-wise viscosity characterization (`Theorem 2.4`, `Eq. (25)`, lines 1115–1128)**:
   under explicit spatial boundedness `hC_bdd` of `C`,
   `isStoppingHJViscositySolution_hierarchicalStoppingValue` and
   `eq_hierarchicalStoppingValue_of_isStoppingHJViscositySolution`.
3. **Repaired coupled HJB well-posedness (`Theorem 2.5`, `Eq. (26)`, lines 1130–1148)**:
   `coupledObstacle`, `isCoupledHJViscositySolution_hierarchicalStoppingValue`, and
   `eq_hierarchicalStoppingValue_of_isCoupledHJViscositySolution`.
4. **Unbounded-cost counterexamples to Theorems 2.4 and 2.5**:
   `not_exists_buc_isStoppingHJViscositySolution_targetDistanceSwitchingCost` and
   `not_exists_buc_isCoupledHJViscositySolution_targetDistanceSwitchingCost`.
5. **Planar two-target (`d = 2, m = 2, N = 2`) witnesses**:
   un-truncated `targetDistanceSwitchingCost` equivalence (`planarTwoTargets_prop4_untruncated`) and
   `\mathrm{BUC}` counterexample (`planarTwoTargets_counterexample_not_buc`), plus bounded-cost
   coupled HJB witness (`planarTwoTargetWitness_main`).

## Main declarations

* `modeHamiltonian`, `modeHamiltonian_def`, `coupledObstacle`
* `isStoppingHJViscositySolution_hierarchicalStoppingValue`,
  `eq_hierarchicalStoppingValue_of_isStoppingHJViscositySolution`
* `isCoupledHJViscositySolution_hierarchicalStoppingValue`,
  `eq_hierarchicalStoppingValue_of_isCoupledHJViscositySolution`
* `not_exists_buc_isStoppingHJViscositySolution_targetDistanceSwitchingCost`,
  `not_exists_buc_isCoupledHJViscositySolution_targetDistanceSwitchingCost`
* `planarTwoTargets`, `planarTwoTargets_disjoint_compact_nonempty`,
  `planarTwoTargets_untruncated_cost_hypotheses`, `planarTwoTargets_prop4_untruncated`,
  `planarTwoTargets_counterexample_not_buc`
* `planarTwoTargetSwitchingCost`, `planarTwoTargetWitness_dynamics_hypotheses`,
  `planarTwoTargetWitness_cost_hypotheses`, `planarTwoTargetWitness_main`

## Source correspondence

From `IFACProc_definitiva.tex` (`arXiv:2012.07705`, Section 2.5):
* Mode Hamiltonian `H^p(x, t, \xi)` (lines 1110–1113): `modeHamiltonian`.
* Theorem 2.4 (Eq. (25), lines 1115–1128): repaired under bounded `C` by
  `isStoppingHJViscositySolution_hierarchicalStoppingValue` and
  `eq_hierarchicalStoppingValue_of_isStoppingHJViscositySolution`; refuted without bounded `C` by
  `not_exists_buc_isStoppingHJViscositySolution_targetDistanceSwitchingCost`.
* Theorem 2.5 (Eq. (26), lines 1130–1148): repaired under bounded `C` by
  `coupledObstacle`, `isCoupledHJViscositySolution_hierarchicalStoppingValue`, and
  `eq_hierarchicalStoppingValue_of_isCoupledHJViscositySolution`; refuted without bounded `C` by
  `not_exists_buc_isCoupledHJViscositySolution_targetDistanceSwitchingCost`.

## Formalization notes

Without spatial boundedness of `C(\cdot, p, p')` on `\mathbb{R}^d` (omitted in Section 2.1, lines
267–273), for the paper's target-distance switching cost
`C(x, p, p') = \sum_j \chi_j(p, p') d(x, \mathcal{T}_j)` (line 268) the terminal obstacle
`\psi_p(x, T)` grows linearly as `\|x\| \to \infty`, so no function in
`\mathrm{BUC}(\mathbb{R}^d \times [0, T])` solves Eq. (25) or Eq. (26). Both Theorems 2.4 and
2.5 hold once spatial boundedness `hC_bdd` of `C` is included. See
`README.md#formalization-notes`.
-/

@[expose] public section

open Bornology Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2012_07705

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Mode Hamiltonian and Coupled HJB System (Theorems 2.4 and 2.5) -/

section CoupledHJB

/-- Mode-dependent Hamiltonian
`H^p(x, t, \xi) = \sup_{a \in A} \{-f(x, a, p) \cdot \xi - \ell(x, a, p, t)\}` (line 1112). -/
noncomputable def modeHamiltonian {d m N : ℕ} (A : Set (Euc m))
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    (x : Euc d) (t : ℝ) (p : Fin N → Fin 2) (ξ : Euc d) : ℝ :=
  stoppingHamiltonian A (fun z a ↦ f z a p) (fun z a s ↦ ℓ z a p s) x t ξ

theorem modeHamiltonian_def {d m N : ℕ} (A : Set (Euc m))
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    (x : Euc d) (t : ℝ) (p : Fin N → Fin 2) (ξ : Euc d) :
    modeHamiltonian A f ℓ x t p ξ =
      sSup ((fun a ↦ -inner ℝ (f x a p) ξ - ℓ x a p t) '' A) := by
  rw [modeHamiltonian, stoppingHamiltonian_def]

/-- Coupled obstacle `\psi_p^U(x, t) = \inf_{p' \in \mathcal{I}_p}(C(x, p, p') + u_{p'}(x, t))`
for a candidate solution family `U = \{u_p : p \in \mathcal{I}\}` (Eq. (26), line 1139). -/
noncomputable def coupledObstacle {d N : ℕ}
    (C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ)
    (u : (Fin N → Fin 2) → Euc d → ℝ → ℝ)
    (p : Fin N → Fin 2) (x : Euc d) (t : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ p' ∈ switchingSuccessors p, v = C x p p' + u p' x t}

theorem coupledObstacle_hierarchicalStoppingValue_eq {d m N : ℕ} (A : Set (Euc m))
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    (C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ)
    (T «λ» : ℝ) (p : Fin N → Fin 2) (x : Euc d) (t : ℝ) :
    coupledObstacle C (hierarchicalStoppingValue A f ℓ C T «λ») p x t =
      switchingObstacle A f ℓ C T «λ» p x t := rfl

variable {d m N : ℕ} {A : Set (Euc m)}
  {f : Euc d → Euc m → (Fin N → Fin 2) → Euc d}
  {ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ}
  {C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ}
  {T «λ» : ℝ}

/-- **Theorem 2.4 (Eq. (25), Existence, repaired under bounded `C`)**: Under explicit spatial
boundedness `hC_bdd` of `C`, for every non-terminal mode `p ≠ terminalMode N`,
`V_p = hierarchicalStoppingValue A f ℓ C T «λ» p` is a bounded uniformly continuous viscosity
solution of the mode-`p` optimal-stopping Hamilton–Jacobi variational inequality Eq. (25). -/
theorem isStoppingHJViscositySolution_hierarchicalStoppingValue
    (hT : 0 < T) (hlam : 0 ≤ «λ») (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m ↦ f q.1 q.2 p) (Set.univ ×ˢ A))
    (hf_bdd : ∀ p, Bornology.IsBounded ((fun q : Euc d × Euc m ↦ f q.1 q.2 p) '' (Set.univ ×ˢ A)))
    (hf_lip : ∀ p, ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a p - f y a p‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 p q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hℓ_bdd : ∀ p, Bornology.IsBounded
      ((fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 p q.2.2) '' (Set.univ ×ˢ A ×ˢ Set.Icc 0 T)))
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    (hℓ_uc_x : ∀ ε > 0, ∃ δ > 0, ∀ x y, ‖x - y‖ < δ →
      ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, |ℓ x a p s - ℓ y a p s| < ε)
    (hC_bdd : ∀ p, ∀ p' ∈ switchingSuccessors p,
      Bornology.IsBounded ((fun x : Euc d ↦ C x p p') '' Set.univ))
    (hC_uc : ∀ p, ∀ p' ∈ switchingSuccessors p, UniformContinuous (fun x : Euc d ↦ C x p p'))
    (hC_nonneg : ∀ x p, ∀ p' ∈ switchingSuccessors p, 0 ≤ C x p p')
    {p : Fin N → Fin 2} (hp : p ≠ terminalMode N) :
    IsStoppingHJViscositySolution A (fun z a ↦ f z a p) (fun z a s ↦ ℓ z a p s)
      (switchingObstacle A f ℓ C T «λ» p) T «λ»
      (hierarchicalStoppingValue A f ℓ C T «λ» p) := by
  have hreg := isBoundedUniformContinuousOn_hierarchicalStoppingValue hT.le hlam hA_comp hA_ne
    hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hℓ_uc_x hC_bdd hC_uc hC_nonneg p
  have hVp_eq : hierarchicalStoppingValue A f ℓ C T «λ» p =
      stoppingValue A (fun z a ↦ f z a p) (fun z a s ↦ ℓ z a p s)
        (switchingObstacle A f ℓ C T «λ» p) T «λ» := by
    ext x t; exact hierarchicalStoppingValue_of_ne A f ℓ C T «λ» hp x t
  rw [hVp_eq]
  exact isStoppingHJViscositySolution_stoppingValue hT hlam hA_comp hA_ne
    (hf_cont p) (hf_bdd p) (hf_lip p) (hℓ_cont p) (hℓ_bdd p)
    (fun z a ha s hs ↦ hℓ_nonneg z a ha p s hs)
    (fun ε hε ↦ by
      obtain ⟨δ, hδ, hδ_uc⟩ := hℓ_uc_x ε hε
      exact ⟨δ, hδ, fun x y hxy a ha s hs ↦ hδ_uc x y hxy a ha p s hs⟩)
    ((hreg.2.2 hp).1) ((hreg.2.2 hp).2)

/-- **Theorem 2.4 (Eq. (25), Uniqueness, repaired under bounded `C`)**: Under explicit spatial
boundedness `hC_bdd` of `C`, for every non-terminal mode `p ≠ terminalMode N`, any bounded
uniformly continuous viscosity solution `u` of Eq. (25) agrees with `V_p` on
`\mathbb{R}^d \times [0, T]`. -/
theorem eq_hierarchicalStoppingValue_of_isStoppingHJViscositySolution
    (hT : 0 < T) (hlam : 0 ≤ «λ») (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m ↦ f q.1 q.2 p) (Set.univ ×ˢ A))
    (hf_bdd : ∀ p, Bornology.IsBounded ((fun q : Euc d × Euc m ↦ f q.1 q.2 p) '' (Set.univ ×ˢ A)))
    (hf_lip : ∀ p, ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a p - f y a p‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 p q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hℓ_bdd : ∀ p, Bornology.IsBounded
      ((fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 p q.2.2) '' (Set.univ ×ˢ A ×ˢ Set.Icc 0 T)))
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    (hℓ_uc_x : ∀ ε > 0, ∃ δ > 0, ∀ x y, ‖x - y‖ < δ →
      ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, |ℓ x a p s - ℓ y a p s| < ε)
    (hC_bdd : ∀ p, ∀ p' ∈ switchingSuccessors p,
      Bornology.IsBounded ((fun x : Euc d ↦ C x p p') '' Set.univ))
    (hC_uc : ∀ p, ∀ p' ∈ switchingSuccessors p, UniformContinuous (fun x : Euc d ↦ C x p p'))
    (hC_nonneg : ∀ x p, ∀ p' ∈ switchingSuccessors p, 0 ≤ C x p p')
    {p : Fin N → Fin 2} (hp : p ≠ terminalMode N)
    {u : Euc d → ℝ → ℝ}
    (hu_buc : IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T) (Function.uncurry u))
    (hu_sol : IsStoppingHJViscositySolution A (fun z a ↦ f z a p) (fun z a s ↦ ℓ z a p s)
      (switchingObstacle A f ℓ C T «λ» p) T «λ» u) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, u x t = hierarchicalStoppingValue A f ℓ C T «λ» p x t := by
  have hreg := isBoundedUniformContinuousOn_hierarchicalStoppingValue hT.le hlam hA_comp hA_ne
    hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hℓ_uc_x hC_bdd hC_uc hC_nonneg p
  intro x t ht
  rw [hierarchicalStoppingValue_of_ne A f ℓ C T «λ» hp x t]
  exact eq_stoppingValue_of_isStoppingHJViscositySolution hT hlam hA_comp hA_ne
    (hf_cont p) (hf_bdd p) (hf_lip p) (hℓ_cont p) (hℓ_bdd p)
    (fun z a ha s hs ↦ hℓ_nonneg z a ha p s hs)
    (fun ε hε ↦ by
      obtain ⟨δ, hδ, hδ_uc⟩ := hℓ_uc_x ε hε
      exact ⟨δ, hδ, fun x y hxy a ha s hs ↦ hδ_uc x y hxy a ha p s hs⟩)
    ((hreg.2.2 hp).1) ((hreg.2.2 hp).2) hu_buc hu_sol x t ht

/-- **Theorem 2.5 (Eq. (26), Existence, repaired under bounded `C`)**: Under explicit spatial
boundedness `hC_bdd` of `C`, the hierarchical value family `V = \{V_p : p \in \mathcal{I}\}` is a
bounded uniformly continuous solution of the coupled optimal-stopping Hamilton–Jacobi system
Eq. (26). -/
theorem isCoupledHJViscositySolution_hierarchicalStoppingValue
    (hT : 0 < T) (hlam : 0 ≤ «λ») (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m ↦ f q.1 q.2 p) (Set.univ ×ˢ A))
    (hf_bdd : ∀ p, Bornology.IsBounded ((fun q : Euc d × Euc m ↦ f q.1 q.2 p) '' (Set.univ ×ˢ A)))
    (hf_lip : ∀ p, ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a p - f y a p‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 p q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hℓ_bdd : ∀ p, Bornology.IsBounded
      ((fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 p q.2.2) '' (Set.univ ×ˢ A ×ˢ Set.Icc 0 T)))
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    (hℓ_uc_x : ∀ ε > 0, ∃ δ > 0, ∀ x y, ‖x - y‖ < δ →
      ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, |ℓ x a p s - ℓ y a p s| < ε)
    (hC_bdd : ∀ p, ∀ p' ∈ switchingSuccessors p,
      Bornology.IsBounded ((fun x : Euc d ↦ C x p p') '' Set.univ))
    (hC_uc : ∀ p, ∀ p' ∈ switchingSuccessors p, UniformContinuous (fun x : Euc d ↦ C x p p'))
    (hC_nonneg : ∀ x p, ∀ p' ∈ switchingSuccessors p, 0 ≤ C x p p') :
    (∀ p : Fin N → Fin 2, IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T)
      (Function.uncurry (hierarchicalStoppingValue A f ℓ C T «λ» p))) ∧
    (∀ x, ∀ t ∈ Set.Icc 0 T, hierarchicalStoppingValue A f ℓ C T «λ» (terminalMode N) x t = 0) ∧
    (∀ p ≠ terminalMode N,
      IsStoppingHJViscositySolution A (fun z a ↦ f z a p) (fun z a s ↦ ℓ z a p s)
        (coupledObstacle C (hierarchicalStoppingValue A f ℓ C T «λ») p) T «λ»
        (hierarchicalStoppingValue A f ℓ C T «λ» p)) := by
  have hreg := isBoundedUniformContinuousOn_hierarchicalStoppingValue hT.le hlam hA_comp hA_ne
    hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hℓ_uc_x hC_bdd hC_uc hC_nonneg
  refine ⟨fun p ↦ (hreg p).1, fun x _ _ ↦ hierarchicalStoppingValue_terminalMode A f ℓ C T «λ» x _,
    fun p hp ↦ ?_⟩
  have hobs : coupledObstacle C (hierarchicalStoppingValue A f ℓ C T «λ») p =
      switchingObstacle A f ℓ C T «λ» p := by
    ext x t; rfl
  rw [hobs]
  exact isStoppingHJViscositySolution_hierarchicalStoppingValue hT hlam hA_comp hA_ne
    hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hℓ_uc_x hC_bdd hC_uc hC_nonneg hp

private lemma isStoppingHJViscositySolution_congr_obstacle
    {A : Set (Euc m)} {f : Euc d → Euc m → Euc d} {ℓ : Euc d → Euc m → ℝ → ℝ}
    {ψ₁ ψ₂ u : Euc d → ℝ → ℝ} {T «λ» : ℝ} (hT : 0 ≤ T)
    (hψ : ∀ x, ∀ t ∈ Set.Icc 0 T, ψ₁ x t = ψ₂ x t)
    (hsol : IsStoppingHJViscositySolution A f ℓ ψ₁ T «λ» u) :
    IsStoppingHJViscositySolution A f ℓ ψ₂ T «λ» u := by
  rcases hsol with ⟨hcont, ⟨hsub_c, hsub⟩, ⟨hsup_c, hsup⟩, hterm⟩
  refine ⟨hcont, ⟨hsub_c, fun x hx t ht φ hφ hmax ↦ ?_⟩,
    ⟨hsup_c, fun x hx t ht φ hφ hmin ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [← hψ x t (Set.Ico_subset_Icc_self ht)]
    exact hsub x hx t ht φ hφ hmax
  · rw [← hψ x t (Set.Ico_subset_Icc_self ht)]
    exact hsup x hx t ht φ hφ hmin
  · rw [← hψ x T (right_mem_Icc.mpr hT)]
    exact hterm x

/-- **Theorem 2.5 (Eq. (26), Uniqueness, repaired under bounded `C`)**: Under explicit spatial
boundedness `hC_bdd` of `C`, the family `V = \{V_p : p \in \mathcal{I}\}` is the unique family of
bounded uniformly continuous functions `U = \{u_p : p \in \mathcal{I}\}` solving the coupled system
Eq. (26) on `\mathbb{R}^d \times [0, T]`. -/
theorem eq_hierarchicalStoppingValue_of_isCoupledHJViscositySolution
    (hT : 0 < T) (hlam : 0 ≤ «λ») (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m ↦ f q.1 q.2 p) (Set.univ ×ˢ A))
    (hf_bdd : ∀ p, Bornology.IsBounded ((fun q : Euc d × Euc m ↦ f q.1 q.2 p) '' (Set.univ ×ˢ A)))
    (hf_lip : ∀ p, ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a p - f y a p‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 p q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hℓ_bdd : ∀ p, Bornology.IsBounded
      ((fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 p q.2.2) '' (Set.univ ×ˢ A ×ˢ Set.Icc 0 T)))
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    (hℓ_uc_x : ∀ ε > 0, ∃ δ > 0, ∀ x y, ‖x - y‖ < δ →
      ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, |ℓ x a p s - ℓ y a p s| < ε)
    (hC_bdd : ∀ p, ∀ p' ∈ switchingSuccessors p,
      Bornology.IsBounded ((fun x : Euc d ↦ C x p p') '' Set.univ))
    (hC_uc : ∀ p, ∀ p' ∈ switchingSuccessors p, UniformContinuous (fun x : Euc d ↦ C x p p'))
    (hC_nonneg : ∀ x p, ∀ p' ∈ switchingSuccessors p, 0 ≤ C x p p')
    {u : (Fin N → Fin 2) → Euc d → ℝ → ℝ}
    (hu_buc : ∀ p, IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T) (Function.uncurry (u p)))
    (hu_term : ∀ x, ∀ t ∈ Set.Icc 0 T, u (terminalMode N) x t = 0)
    (hu_sol : ∀ p ≠ terminalMode N,
      IsStoppingHJViscositySolution A (fun z a ↦ f z a p) (fun z a s ↦ ℓ z a p s)
        (coupledObstacle C u p) T «λ» (u p)) :
    ∀ (p : Fin N → Fin 2) (x : Euc d), ∀ t ∈ Set.Icc 0 T,
      u p x t = hierarchicalStoppingValue A f ℓ C T «λ» p x t := by
  suffices hmain : ∀ k : ℕ, ∀ (p : Fin N → Fin 2), remainingTargets p = k →
      ∀ (x : Euc d), ∀ t ∈ Set.Icc 0 T,
        u p x t = hierarchicalStoppingValue A f ℓ C T «λ» p x t from
    fun p x t ht ↦ hmain (remainingTargets p) p rfl x t ht
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro p hrem x t ht
    by_cases hp : p = terminalMode N
    · subst hp
      rw [hu_term x t ht, hierarchicalStoppingValue_terminalMode]
    · have hobs_eq : ∀ z, ∀ s ∈ Set.Icc 0 T,
          coupledObstacle C u p z s = switchingObstacle A f ℓ C T «λ» p z s := by
        intro z s hs
        rw [coupledObstacle, switchingObstacle]
        congr 1; ext v; constructor
        · rintro ⟨p', hp', rfl⟩
          have hlt_k : remainingTargets p' < k :=
            hrem ▸ remainingTargets_lt_of_mem_switchingSuccessors hp'
          exact ⟨p', hp', by rw [ih (remainingTargets p') hlt_k p' rfl z s hs]⟩
        · rintro ⟨p', hp', rfl⟩
          have hlt_k : remainingTargets p' < k :=
            hrem ▸ remainingTargets_lt_of_mem_switchingSuccessors hp'
          exact ⟨p', hp', by rw [← ih (remainingTargets p') hlt_k p' rfl z s hs]⟩
      have hu_sol' : IsStoppingHJViscositySolution A (fun z a ↦ f z a p) (fun z a s ↦ ℓ z a p s)
          (switchingObstacle A f ℓ C T «λ» p) T «λ» (u p) :=
        isStoppingHJViscositySolution_congr_obstacle hT.le hobs_eq (hu_sol p hp)
      exact eq_hierarchicalStoppingValue_of_isStoppingHJViscositySolution hT hlam hA_comp hA_ne
        hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hℓ_uc_x hC_bdd hC_uc hC_nonneg
        hp (hu_buc p) hu_sol' x t ht

/-- **Counterexample to Theorem 2.4 (Eq. (25), lines 1115–1128)**: Under Section 2.1's
target-distance switching cost `C = targetDistanceSwitchingCost targets`, for every `d \ge 1`,
nonempty compact targets `\mathcal{T}_j \subset \mathbb{R}^d`, and non-terminal mode
`p \neq \bar{p}`, **no** function `u \in \mathrm{BUC}(\mathbb{R}^d \times [0, T])` solves the
mode-`p` variational inequality Eq. (25). -/
theorem not_exists_buc_isStoppingHJViscositySolution_targetDistanceSwitchingCost
    {d m N : ℕ} {A : Set (Euc m)}
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    {T «λ» : ℝ} (hd : 0 < d) (hT : 0 ≤ T) (hA_ne : A.Nonempty)
    {targets : Fin N → Set (Euc d)}
    (htargets_comp : ∀ j, IsCompact (targets j))
    (htargets_ne : ∀ j, (targets j).Nonempty)
    {p : Fin N → Fin 2} (hp : p ≠ terminalMode N) :
    ¬ ∃ u : Euc d → ℝ → ℝ,
      IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T) (Function.uncurry u) ∧
      IsStoppingHJViscositySolution A (fun z a ↦ f z a p) (fun z a s ↦ ℓ z a p s)
        (switchingObstacle A f ℓ (targetDistanceSwitchingCost targets) T «λ» p) T «λ» u := by
  rintro ⟨u, hu_buc, _, _, _, hu_term⟩
  obtain ⟨l, hpl, _⟩ := (terminalMode_mem_switchingSuccessors hp).2
  obtain ⟨R, hR⟩ := hu_buc.isBounded.subset_closedBall 0
  obtain ⟨x, hx⟩ := exists_infDist_gt_of_isBounded hd (htargets_comp l).isBounded
    (htargets_ne l) (max R 0 + 1)
  have hge : Metric.infDist x (targets l) ≤ u x T := by
    rw [hu_term x]
    exact infDist_le_switchingObstacle_terminal f ℓ T «λ» hA_ne targets hpl x
  have hmem := hR ⟨(x, T), ⟨trivial, hT, le_rfl⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  have hle : u x T ≤ max R 0 := (le_abs_self _).trans (hmem.trans (le_max_left R 0))
  linarith only [hx, hge, hle]

/-- **Counterexample to Theorem 2.5 (Eq. (26), lines 1130–1148)**: Under Section 2.1's
target-distance switching cost `C = targetDistanceSwitchingCost targets`, for every `d \ge 1`,
`N \ge 1`, and nonempty compact targets `\mathcal{T}_j \subset \mathbb{R}^d`, **no** family
`U = \{u_p : p \in \mathcal{I}\}` in `\mathrm{BUC}(\mathbb{R}^d \times [0, T])` solves the coupled
optimal-stopping Hamilton–Jacobi system Eq. (26). -/
theorem not_exists_buc_isCoupledHJViscositySolution_targetDistanceSwitchingCost
    {d m N : ℕ} (A : Set (Euc m))
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    {T «λ» : ℝ} (hd : 0 < d) (hN : 0 < N) (hT : 0 ≤ T)
    {targets : Fin N → Set (Euc d)}
    (htargets_comp : ∀ j, IsCompact (targets j))
    (htargets_ne : ∀ j, (targets j).Nonempty) :
    ¬ ∃ u : (Fin N → Fin 2) → Euc d → ℝ → ℝ,
      (∀ p, IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T) (Function.uncurry (u p))) ∧
      (∀ x, ∀ t ∈ Set.Icc 0 T, u (terminalMode N) x t = 0) ∧
      (∀ p ≠ terminalMode N,
        IsStoppingHJViscositySolution A (fun z a ↦ f z a p) (fun z a s ↦ ℓ z a p s)
          (coupledObstacle (targetDistanceSwitchingCost targets) u p) T «λ» (u p)) := by
  classical
  rintro ⟨u, hu_buc, hu_term, hu_sol⟩
  let i₀ : Fin N := ⟨0, hN⟩
  let p₀ : Fin N → Fin 2 := Function.update (terminalMode N) i₀ 0
  have hp₀_i₀ : p₀ i₀ = 0 := by simp [p₀]
  have hp₀_ne : p₀ ≠ terminalMode N := fun h ↦ by
    have := congr_fun h i₀
    simp [hp₀_i₀] at this
  have hsucc_eq : ∀ q ∈ switchingSuccessors p₀, q = terminalMode N := by
    rintro q ⟨hpres, l, hpl, hql⟩
    funext i
    by_cases hi : i = i₀
    · subst hi
      by_cases hl : l = i₀
      · subst hl; rw [hql, terminalMode_apply]
      · have hp₀l : p₀ l = 1 := by simp [p₀, Function.update_of_ne hl]
        rw [hp₀l] at hpl; exact absurd hpl (by decide)
    · rw [hpres i (by simp [p₀, Function.update_of_ne hi]), terminalMode_apply]
  obtain ⟨R, hR⟩ := (hu_buc p₀).isBounded.subset_closedBall 0
  obtain ⟨x, hx⟩ := exists_infDist_gt_of_isBounded hd (htargets_comp i₀).isBounded
    (htargets_ne i₀) (max R 0 + 1)
  have hobs_eq : coupledObstacle (targetDistanceSwitchingCost targets) u p₀ x T =
      targetDistanceSwitchingCost targets x p₀ (terminalMode N) := by
    have hset : {v : ℝ | ∃ q ∈ switchingSuccessors p₀,
        v = targetDistanceSwitchingCost targets x p₀ q + u q x T} =
        {targetDistanceSwitchingCost targets x p₀ (terminalMode N)} := by
      ext v; simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨q, hq, rfl⟩
        rw [hsucc_eq q hq, hu_term x T ⟨hT, le_rfl⟩, add_zero]
      · rintro rfl
        exact ⟨terminalMode N, terminalMode_mem_switchingSuccessors hp₀_ne,
          by rw [hu_term x T ⟨hT, le_rfl⟩, add_zero]⟩
    rw [coupledObstacle, hset, csInf_singleton]
  have hind : targetSwitchIndicator p₀ (terminalMode N) i₀ = 1 := by
    simp [targetSwitchIndicator, hp₀_i₀]
  have hC_ge : Metric.infDist x (targets i₀) ≤
      targetDistanceSwitchingCost targets x p₀ (terminalMode N) := by
    calc Metric.infDist x (targets i₀)
        = targetSwitchIndicator p₀ (terminalMode N) i₀ * Metric.infDist x (targets i₀) := by
          rw [hind, one_mul]
      _ ≤ ∑ j : Fin N, targetSwitchIndicator p₀ (terminalMode N) j *
            Metric.infDist x (targets j) :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg
          (by rw [targetSwitchIndicator]; split_ifs <;> norm_num) Metric.infDist_nonneg)
          (Finset.mem_univ i₀)
  have hu_ge : Metric.infDist x (targets i₀) ≤ u p₀ x T := by
    rw [(hu_sol p₀ hp₀_ne).2.2.2 x, hobs_eq]
    exact hC_ge
  have hmem := hR ⟨(x, T), ⟨trivial, hT, le_rfl⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  have hle : u p₀ x T ≤ max R 0 := (le_abs_self _).trans (hmem.trans (le_max_left R 0))
  linarith only [hx, hu_ge, hle]

end CoupledHJB

/-! ### Section 2: Concrete 2D Two-Target Witnesses (Un-Truncated and Bounded Switching Cost) -/

section PlanarTwoTargetWitness

/-- Two disjoint compact point targets `\{(-1, 0)\}` and `\{(1, 0)\}` in `\mathbb{R}^2`. -/
noncomputable def planarTwoTargets : Fin 2 → Set (Euc 2)
  | ⟨0, _⟩ => {WithLp.toLp 2 ![-1, 0]}
  | ⟨1, _⟩ => {WithLp.toLp 2 ![1, 0]}

/-- `planarTwoTargets` consists of `N = 2` pairwise disjoint nonempty compact target sets in
`\mathbb{R}^2` (standing target assumptions of Section 2, line 208). -/
theorem planarTwoTargets_disjoint_compact_nonempty :
    (∀ j : Fin 2, IsCompact (planarTwoTargets j)) ∧
    (∀ j : Fin 2, (planarTwoTargets j).Nonempty) ∧
    Pairwise (Disjoint on planarTwoTargets) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases j <;> exact isCompact_singleton
  · fin_cases j <;> exact ⟨_, Set.mem_singleton _⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [Function.onFun, planarTwoTargets, planarTwoTargets, Set.disjoint_singleton]
      intro h
      have h0 := congr_fun (congrArg WithLp.ofLp h) 0
      norm_num at h0
    · rw [Function.onFun, planarTwoTargets, planarTwoTargets, Set.disjoint_singleton]
      intro h
      have h0 := congr_fun (congrArg WithLp.ofLp h) 0
      norm_num at h0
    · exact absurd rfl hij

/-- The un-truncated `targetDistanceSwitchingCost planarTwoTargets` satisfies Section 2.1's exact
switching-cost hypotheses (nonnegative and globally uniformly continuous in `x \in \mathbb{R}^2`,
lines 268–273). -/
theorem planarTwoTargets_untruncated_cost_hypotheses :
    (∀ p p' : Fin 2 → Fin 2,
      UniformContinuous (fun x : Euc 2 ↦ targetDistanceSwitchingCost planarTwoTargets x p p')) ∧
    (∀ (x : Euc 2) (p p' : Fin 2 → Fin 2),
      0 ≤ targetDistanceSwitchingCost planarTwoTargets x p p') :=
  ⟨fun p p' ↦ (lipschitzWith_targetDistanceSwitchingCost
    planarTwoTargets_disjoint_compact_nonempty.2.1 p p').uniformContinuous,
   fun x p p' ↦ targetDistanceSwitchingCost_nonneg planarTwoTargets x p p'⟩

/-- Standing dynamics and control-set hypotheses on the concrete planar visiting problem
(`d = 2, m = 2, N = 2`, `A = \overline{B}(0, 1)`, `f(x, a, p) = a`, `T = 1`, `\lambda = 1`). -/
theorem planarTwoTargetWitness_dynamics_hypotheses :
    (0 < (1 : ℝ)) ∧
    IsCompact (Metric.closedBall (0 : Euc 2) 1) ∧
    (Metric.closedBall (0 : Euc 2) 1).Nonempty ∧
    (∀ _p : Fin 2 → Fin 2, ContinuousOn (fun q : Euc 2 × Euc 2 ↦ q.2)
      (Set.univ ×ˢ Metric.closedBall (0 : Euc 2) 1)) ∧
    (∀ _p : Fin 2 → Fin 2, Bornology.IsBounded
      ((fun q : Euc 2 × Euc 2 ↦ q.2) '' (Set.univ ×ˢ Metric.closedBall (0 : Euc 2) 1))) ∧
    (∀ _p : Fin 2 → Fin 2, ∃ L > 0, ∀ x y : Euc 2,
      ∀ a ∈ Metric.closedBall (0 : Euc 2) 1, ‖a - a‖ ≤ L * ‖x - y‖) :=
  ⟨zero_lt_one, isCompact_closedBall 0 1, ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    fun _ ↦ continuousOn_snd,
    fun _ ↦ (isBounded_closedBall (x := (0 : Euc 2)) (r := 1)).subset
      (by rintro _ ⟨⟨_, a⟩, ⟨_, ha⟩, rfl⟩; exact ha),
    fun _ ↦ ⟨1, zero_lt_one, fun x y _ _ ↦ by simp [norm_nonneg]⟩⟩

/-- **Proposition 4 on un-truncated `targetDistanceSwitchingCost`**: On the concrete planar
two-target optimal visiting instance (`A = \overline{B}(0, 1)`, `f(x, a, p) = a`, `\ell = 1`,
`T = 1`, `\lambda = 1`), `switchingValue` coincides with `hierarchicalStoppingValue` directly for
the unbounded switching cost `targetDistanceSwitchingCost planarTwoTargets`. -/
theorem planarTwoTargets_prop4_untruncated (p : Fin 2 → Fin 2) (x : Euc 2) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    switchingValue (Metric.closedBall (0 : Euc 2) 1)
      (fun _ a _ ↦ a) (fun _ _ _ _ ↦ 1) (targetDistanceSwitchingCost planarTwoTargets) 1 1 x t p =
    hierarchicalStoppingValue (Metric.closedBall (0 : Euc 2) 1)
      (fun _ a _ ↦ a) (fun _ _ _ _ ↦ 1) (targetDistanceSwitchingCost planarTwoTargets) 1 1 p x t :=
  let ⟨_, _, hA_ne, hf_cont, hf_bdd, hf_lip⟩ := planarTwoTargetWitness_dynamics_hypotheses
  switchingValue_eq_hierarchicalStoppingValue zero_le_one hA_ne hf_cont hf_bdd hf_lip
    (fun _ _ _ _ _ _ ↦ zero_le_one)
    (fun z q q' _ ↦ planarTwoTargets_untruncated_cost_hypotheses.2 z q q') p x t ht

/-- **Concrete planar non-vacuity counterexample to Proposition 3, Theorem 2.4, and Theorem 2.5
without boundedness of `C`**: On the planar two-target Section 2.1 instance with un-truncated
`targetDistanceSwitchingCost planarTwoTargets`, for every `p ≠ terminalMode 2`, neither
`switchingValue` nor `hierarchicalStoppingValue` lies in `\mathrm{BUC}(\mathbb{R}^2 \times [0, 1])`,
and no `\mathrm{BUC}` family solves Eq. (26). -/
theorem planarTwoTargets_counterexample_not_buc {p : Fin 2 → Fin 2} (hp : p ≠ terminalMode 2) :
    ¬ IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)
      (fun q : Euc 2 × ℝ ↦ switchingValue (Metric.closedBall (0 : Euc 2) 1)
        (fun _ a _ ↦ a) (fun _ _ _ _ ↦ 1) (targetDistanceSwitchingCost planarTwoTargets)
        1 1 q.1 q.2 p) ∧
    ¬ IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)
      (Function.uncurry (hierarchicalStoppingValue (Metric.closedBall (0 : Euc 2) 1)
        (fun _ a _ ↦ a) (fun _ _ _ _ ↦ 1) (targetDistanceSwitchingCost planarTwoTargets) 1 1 p)) ∧
    ¬ ∃ u : (Fin 2 → Fin 2) → Euc 2 → ℝ → ℝ,
      (∀ q, IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)
        (Function.uncurry (u q))) ∧
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, u (terminalMode 2) x t = 0) ∧
      (∀ q ≠ terminalMode 2,
        IsStoppingHJViscositySolution (Metric.closedBall (0 : Euc 2) 1)
          (fun _ a ↦ a) (fun _ _ _ ↦ 1)
          (coupledObstacle (targetDistanceSwitchingCost planarTwoTargets) u q) 1 1 (u q)) := by
  obtain ⟨_, _, hA_ne, hf_cont, hf_bdd, hf_lip⟩ := planarTwoTargetWitness_dynamics_hypotheses
  obtain ⟨ht_comp, ht_ne, _⟩ := planarTwoTargets_disjoint_compact_nonempty
  exact ⟨not_isBoundedUniformContinuousOn_switchingValue_targetDistanceSwitchingCost
      (by decide) zero_le_one zero_le_one hA_ne hf_cont hf_bdd hf_lip
      (fun _ _ _ _ _ _ ↦ zero_le_one) ht_comp ht_ne hp,
    not_isBoundedUniformContinuousOn_hierarchicalStoppingValue_targetDistanceSwitchingCost
      (by decide) zero_le_one zero_le_one hA_ne hf_cont hf_bdd hf_lip
      (fun _ _ _ _ _ _ ↦ zero_le_one) ht_comp ht_ne hp,
    not_exists_buc_isCoupledHJViscositySolution_targetDistanceSwitchingCost
      (Metric.closedBall (0 : Euc 2) 1) (fun _ a _ ↦ a) (fun _ _ _ _ ↦ 1)
      (by decide) (by decide) zero_le_one ht_comp ht_ne⟩

/-- Bounded target-distance switching cost
`C(x, p, p') = \min\{\sum_{j=0}^1 \chi_j(p, p') d(x, \mathcal{T}_j), 10\}` in `\mathbb{R}^2`,
witnessing the repaired bounded-`C` hypotheses of Proposition 3 and Theorems 2.4–2.5. -/
noncomputable def planarTwoTargetSwitchingCost
    (x : Euc 2) (p p' : Fin 2 → Fin 2) : ℝ :=
  min (targetDistanceSwitchingCost planarTwoTargets x p p') 10

/-- Running-cost and bounded switching-cost hypotheses on the concrete planar two-target witness. -/
theorem planarTwoTargetWitness_cost_hypotheses :
    (∀ _p : Fin 2 → Fin 2, ContinuousOn (fun _ : Euc 2 × Euc 2 × ℝ ↦ (1 : ℝ))
      (Set.univ ×ˢ Metric.closedBall (0 : Euc 2) 1 ×ˢ Set.Icc 0 1)) ∧
    (∀ _p : Fin 2 → Fin 2, Bornology.IsBounded
      ((fun _ : Euc 2 × Euc 2 × ℝ ↦ (1 : ℝ)) ''
        (Set.univ ×ˢ Metric.closedBall (0 : Euc 2) 1 ×ˢ Set.Icc 0 1))) ∧
    (∀ (_x : Euc 2), ∀ a ∈ Metric.closedBall (0 : Euc 2) 1,
      ∀ (_p : Fin 2 → Fin 2), ∀ s ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ 1) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x y : Euc 2, ‖x - y‖ < δ →
      ∀ a ∈ Metric.closedBall (0 : Euc 2) 1,
      ∀ (_p : Fin 2 → Fin 2), ∀ s ∈ Set.Icc (0 : ℝ) 1, |(1 : ℝ) - 1| < ε) ∧
    (∀ p : Fin 2 → Fin 2, ∀ p' ∈ switchingSuccessors p,
      Bornology.IsBounded ((fun x : Euc 2 ↦ planarTwoTargetSwitchingCost x p p') '' Set.univ)) ∧
    (∀ p : Fin 2 → Fin 2, ∀ p' ∈ switchingSuccessors p,
      UniformContinuous (fun x : Euc 2 ↦ planarTwoTargetSwitchingCost x p p')) ∧
    (∀ (x : Euc 2) (p : Fin 2 → Fin 2), ∀ p' ∈ switchingSuccessors p,
      0 ≤ planarTwoTargetSwitchingCost x p p') := by
  have hne_t := planarTwoTargets_disjoint_compact_nonempty.2.1
  refine ⟨fun _ ↦ continuousOn_const,
    fun _ ↦ (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr
      ⟨1, by rintro _ ⟨_, _, rfl⟩; simp⟩,
    fun _ _ _ _ _ _ ↦ zero_le_one,
    fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ ↦ by simpa using hε⟩,
    fun p p' _ ↦ (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨10, by
      rintro _ ⟨x, _, rfl⟩
      dsimp only [planarTwoTargetSwitchingCost]
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (le_min (targetDistanceSwitchingCost_nonneg planarTwoTargets x p p')
          (by norm_num))]
      exact min_le_right _ _⟩,
    fun p p' _ ↦ ?_,
    fun x p p' _ ↦ le_min (targetDistanceSwitchingCost_nonneg planarTwoTargets x p p')
      (by norm_num)⟩
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp
    (LipschitzWith.uniformContinuous (lipschitzWith_targetDistanceSwitchingCost hne_t p p')) ε hε
  refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
  rw [Real.dist_eq] at *
  have h1 : |targetDistanceSwitchingCost planarTwoTargets x p p' -
      targetDistanceSwitchingCost planarTwoTargets y p p'| < ε := by
    simpa [Real.dist_eq] using hδ_uc hxy
  dsimp only [planarTwoTargetSwitchingCost]
  rcases le_total (targetDistanceSwitchingCost planarTwoTargets x p p') 10 with hx | hx <;>
    rcases le_total (targetDistanceSwitchingCost planarTwoTargets y p p') 10 with hy | hy
  · simpa [min_eq_left hx, min_eq_left hy] using h1
  · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]
    rw [abs_of_nonpos (sub_nonpos.mpr (hx.trans hy)), neg_sub] at h1
    linarith only [hy, h1]
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (sub_nonneg.mpr hy)]
    rw [abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))] at h1
    linarith only [hx, h1]
  · simpa [min_eq_right hx, min_eq_right hy] using hε

/-- **End-to-end bounded-cost planar two-target theorem**: With `planarTwoTargetSwitchingCost`,
`V(x, t, p)` coincides with `V_p(x, t)`, belongs to `\mathrm{BUC}(\mathbb{R}^2 \times [0, 1])`, and
solves the coupled HJB system Eq. (26). -/
theorem planarTwoTargetWitness_main :
    (∀ (p : Fin 2 → Fin 2) (x : Euc 2), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      switchingValue (Metric.closedBall (0 : Euc 2) 1)
        (fun _ a _ ↦ a) (fun _ _ _ _ ↦ 1) planarTwoTargetSwitchingCost 1 1 x t p =
      hierarchicalStoppingValue (Metric.closedBall (0 : Euc 2) 1)
        (fun _ a _ ↦ a) (fun _ _ _ _ ↦ 1) planarTwoTargetSwitchingCost 1 1 p x t) ∧
    (∀ p : Fin 2 → Fin 2, IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)
      (Function.uncurry (hierarchicalStoppingValue (Metric.closedBall (0 : Euc 2) 1)
        (fun _ a _ ↦ a) (fun _ _ _ _ ↦ 1) planarTwoTargetSwitchingCost 1 1 p))) ∧
    (∀ p ≠ terminalMode 2,
      IsStoppingHJViscositySolution (Metric.closedBall (0 : Euc 2) 1)
        (fun _ a ↦ a) (fun _ _ _ ↦ 1)
        (coupledObstacle planarTwoTargetSwitchingCost
          (hierarchicalStoppingValue (Metric.closedBall (0 : Euc 2) 1)
            (fun _ a _ ↦ a) (fun _ _ _ _ ↦ 1) planarTwoTargetSwitchingCost 1 1) p)
        1 1
        (hierarchicalStoppingValue (Metric.closedBall (0 : Euc 2) 1)
          (fun _ a _ ↦ a) (fun _ _ _ _ ↦ 1) planarTwoTargetSwitchingCost 1 1 p)) := by
  obtain ⟨hT, hA_comp, hA_ne, hf_cont, hf_bdd, hf_lip⟩ := planarTwoTargetWitness_dynamics_hypotheses
  obtain ⟨hℓ_cont, hℓ_bdd, hℓ_nn, hℓ_uc, hC_bdd, hC_uc, hC_nn⟩ :=
    planarTwoTargetWitness_cost_hypotheses
  have hsol := isCoupledHJViscositySolution_hierarchicalStoppingValue hT zero_le_one hA_comp hA_ne
    hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nn hℓ_uc hC_bdd hC_uc hC_nn
  exact ⟨switchingValue_eq_hierarchicalStoppingValue zero_le_one hA_ne hf_cont hf_bdd hf_lip
    hℓ_nn hC_nn, hsol.1, hsol.2.2⟩

end PlanarTwoTargetWitness

end Papers.arxiv_2012_07705
