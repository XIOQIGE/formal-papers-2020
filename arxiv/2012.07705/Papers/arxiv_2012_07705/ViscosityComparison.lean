/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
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

public import PaperLib.Analysis.Viscosity.HamiltonJacobi
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Optimal-Stopping Hamilton–Jacobi Viscosity Theory and Comparison Principle

Viscosity-solution framework, obstacle and continuation-region properties, and
Crandall–Ishii–Lions doubling-of-variables comparison and uniqueness theorems (`arXiv:2012.07705`)
for finite-horizon evolutionary Hamilton–Jacobi variational inequalities on
$\mathbb{R}^d \times [0, T]$:

$$\max\!\big\{u(x, t) - \psi(x, t),\; -\partial_t u(x, t) + \lambda u(x, t)
  + H(x, t, \nabla_x u(x, t))\big\} = 0, \qquad u(x, T) = \psi(x, T),$$

where $H(x, t, \xi) = \sup_{a \in A} \{-\langle f(x, a), \xi \rangle - \ell(x, a, t)\}$.

## Main declarations

* `stoppingHamiltonian`, `le_stoppingHamiltonian`, `stoppingHamiltonian_le_iff`,
  `exists_mem_eq_stoppingHamiltonian`, `stoppingHamiltonian_sub_le`,
  `continuousOn_stoppingHamiltonian`.
* `IsDriftHJSubsolutionOn`, `IsDriftHJSupersolutionOn`, `continuationSet`,
  `IsSpaceTimeDriftHJSolutionOn`, `IsStoppingHJSubsolutionOn`, `IsStoppingHJSupersolutionOn`,
  `IsStoppingHJViscositySolution`, and bridges to `TauCeti.PDE.TouchesEvoFromAboveOn` and
  `TauCeti.PDE.TouchesEvoFromBelowOn`.
* `le_obstacle_of_isStoppingHJSubsolution`, `isDriftHJSubsolutionOn_of_isStoppingHJSubsolutionOn`,
  `isSpaceTimeDriftHJSolutionOn_continuationSet`.
* `le_of_isStoppingHJSubsolution_isStoppingHJSupersolution`, `eq_of_isStoppingHJViscositySolution`.

## Source correspondence

From `IFACProc_definitiva.tex` (`arXiv:2012.07705`, Section 2.3):
* Optimal-stopping Hamiltonian: `stoppingHamiltonian`, `continuousOn_stoppingHamiltonian`,
  `stoppingHamiltonian_sub_le`.
* Drift and obstacle Hamilton–Jacobi viscosity predicates: `IsDriftHJSubsolutionOn`,
  `IsDriftHJSupersolutionOn`, `continuationSet`,
  `IsSpaceTimeDriftHJSolutionOn`, `IsStoppingHJSubsolutionOn`, `IsStoppingHJSupersolutionOn`,
  `IsStoppingHJViscositySolution`.
* Structural obstacle bound, drift subsolution property, and continuation-region equation:
  `le_obstacle_of_isStoppingHJSubsolution`,
  `isDriftHJSubsolutionOn_of_isStoppingHJSubsolutionOn`,
  `isSpaceTimeDriftHJSolutionOn_continuationSet`.
* Doubling-of-variables comparison and viscosity uniqueness on
  $\mathrm{BUC}(\mathbb{R}^d \times [0, T])$:
  `le_of_isStoppingHJSubsolution_isStoppingHJSupersolution`,
  `eq_of_isStoppingHJViscositySolution`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace Papers.arxiv_2012_07705

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Optimal-Stopping Hamiltonian -/

/-- The optimal-stopping Hamiltonian
$H(x, t, \xi) = \sup_{a \in A} \{-\langle f(x, a), \xi \rangle - \ell(x, a, t)\}$
on $\mathbb{R}^d \times \mathbb{R} \times \mathbb{R}^d$. -/
noncomputable def stoppingHamiltonian {d m : ℕ} (A : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun a ↦ -inner ℝ (f x a) ξ - ℓ x a t) '' A)

/-- Definitional unfolding of `stoppingHamiltonian`. -/
theorem stoppingHamiltonian_def {d m : ℕ} (A : Set (Euc m)) (f : Euc d → Euc m → Euc d)
    (ℓ : Euc d → Euc m → ℝ → ℝ) (x : Euc d) (t : ℝ) (ξ : Euc d) :
    stoppingHamiltonian A f ℓ x t ξ = sSup ((fun a ↦ -inner ℝ (f x a) ξ - ℓ x a t) '' A) := by
  rw [stoppingHamiltonian]

section HamiltonianAPI

variable {d m : ℕ} {A : Set (Euc m)} {f : Euc d → Euc m → Euc d} {ℓ : Euc d → Euc m → ℝ → ℝ}

private lemma continuousOn_hamiltonianIntegrand {x ξ : Euc d} {t : ℝ}
    (hf : ContinuousOn (fun a ↦ f x a) A) (hℓ : ContinuousOn (fun a ↦ ℓ x a t) A) :
    ContinuousOn (fun a ↦ -inner ℝ (f x a) ξ - ℓ x a t) A :=
  (hf.inner continuousOn_const).neg.sub hℓ

private lemma bddAbove_hamiltonianImage {x ξ : Euc d} {t : ℝ} (hA_comp : IsCompact A)
    (hf : ContinuousOn (fun a ↦ f x a) A) (hℓ : ContinuousOn (fun a ↦ ℓ x a t) A) :
    BddAbove ((fun a ↦ -inner ℝ (f x a) ξ - ℓ x a t) '' A) :=
  (hA_comp.image_of_continuousOn (continuousOn_hamiltonianIntegrand hf hℓ)).bddAbove

/-- Each control `a ∈ A` bounds `stoppingHamiltonian A f ℓ x t ξ` from below when `A` is compact
and `a ↦ f x a`, `a ↦ ℓ x a t` are continuous on `A`. -/
theorem le_stoppingHamiltonian {x : Euc d} {t : ℝ} {ξ : Euc d} {a : Euc m} (hA_comp : IsCompact A)
    (hf : ContinuousOn (fun a ↦ f x a) A) (hℓ : ContinuousOn (fun a ↦ ℓ x a t) A) (ha : a ∈ A) :
    -inner ℝ (f x a) ξ - ℓ x a t ≤ stoppingHamiltonian A f ℓ x t ξ := by
  rw [stoppingHamiltonian_def]
  exact le_csSup (bddAbove_hamiltonianImage hA_comp hf hℓ) (Set.mem_image_of_mem _ ha)

/-- Upper-bound characterization of `stoppingHamiltonian` on a compact nonempty control set `A`. -/
theorem stoppingHamiltonian_le_iff {x : Euc d} {t : ℝ} {ξ : Euc d} {c : ℝ} (hA_comp : IsCompact A)
    (hA_ne : A.Nonempty) (hf : ContinuousOn (fun a ↦ f x a) A)
    (hℓ : ContinuousOn (fun a ↦ ℓ x a t) A) :
    stoppingHamiltonian A f ℓ x t ξ ≤ c ↔ ∀ a ∈ A, -inner ℝ (f x a) ξ - ℓ x a t ≤ c := by
  rw [stoppingHamiltonian_def,
    csSup_le_iff (bddAbove_hamiltonianImage hA_comp hf hℓ) (hA_ne.image _), Set.forall_mem_image]

/-- On a compact nonempty control set `A`, the supremum defining `stoppingHamiltonian` is attained
at some control `a ∈ A`. -/
theorem exists_mem_eq_stoppingHamiltonian {x : Euc d} {t : ℝ} {ξ : Euc d} (hA_comp : IsCompact A)
    (hA_ne : A.Nonempty) (hf : ContinuousOn (fun a ↦ f x a) A)
    (hℓ : ContinuousOn (fun a ↦ ℓ x a t) A) :
    ∃ a ∈ A, -inner ℝ (f x a) ξ - ℓ x a t = stoppingHamiltonian A f ℓ x t ξ := by
  obtain ⟨a, ha, hmax⟩ := hA_comp.exists_isMaxOn hA_ne (continuousOn_hamiltonianIntegrand hf hℓ)
  exact ⟨a, ha, le_antisymm (le_stoppingHamiltonian hA_comp hf hℓ ha)
    ((stoppingHamiltonian_le_iff hA_comp hA_ne hf hℓ).mpr fun _ hb ↦ hmax hb)⟩

/-- Quantitative upper bound on differences of `stoppingHamiltonian` across two state-time-momentum
triples `(x, t, ξ₁)` and `(y, s, ξ₂)`. -/
theorem stoppingHamiltonian_sub_le {x y : Euc d} {t s : ℝ} {ξ₁ ξ₂ : Euc d} (hA_comp : IsCompact A)
    (hA_ne : A.Nonempty) (hfx : ContinuousOn (fun a ↦ f x a) A)
    (hfy : ContinuousOn (fun a ↦ f y a) A) (hℓx : ContinuousOn (fun a ↦ ℓ x a t) A)
    (hℓy : ContinuousOn (fun a ↦ ℓ y a s) A) :
    stoppingHamiltonian A f ℓ y s ξ₂ - stoppingHamiltonian A f ℓ x t ξ₁ ≤
      sSup ((fun a ↦ (inner ℝ (f x a) ξ₁ - inner ℝ (f y a) ξ₂) + (ℓ x a t - ℓ y a s)) '' A) := by
  obtain ⟨a, ha, ha_eq⟩ := exists_mem_eq_stoppingHamiltonian hA_comp hA_ne hfy hℓy
  have hle_x := le_stoppingHamiltonian (ξ := ξ₁) hA_comp hfx hℓx ha
  have hdiff_cont : ContinuousOn
      (fun b ↦ (inner ℝ (f x b) ξ₁ - inner ℝ (f y b) ξ₂) + (ℓ x b t - ℓ y b s)) A :=
    ((hfx.inner continuousOn_const).sub (hfy.inner continuousOn_const)).add (hℓx.sub hℓy)
  calc stoppingHamiltonian A f ℓ y s ξ₂ - stoppingHamiltonian A f ℓ x t ξ₁
      ≤ (-inner ℝ (f y a) ξ₂ - ℓ y a s) - (-inner ℝ (f x a) ξ₁ - ℓ x a t) := by
        rw [← ha_eq]; linarith
    _ = (inner ℝ (f x a) ξ₁ - inner ℝ (f y a) ξ₂) + (ℓ x a t - ℓ y a s) := by ring
    _ ≤ sSup ((fun b ↦ (inner ℝ (f x b) ξ₁ - inner ℝ (f y b) ξ₂) + (ℓ x b t - ℓ y b s)) '' A) :=
        le_csSup (hA_comp.image_of_continuousOn hdiff_cont).bddAbove (Set.mem_image_of_mem _ ha)

private lemma continuousOn_f_slice (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (x : Euc d) : ContinuousOn (fun a ↦ f x a) A :=
  hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ha ↦ ⟨trivial, ha⟩

private lemma continuousOn_ℓ_slice {T : ℝ}
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (x : Euc d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ContinuousOn (fun a ↦ ℓ x a t) A :=
  hℓ_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
    fun _ ha ↦ ⟨trivial, ha, ht⟩

/-- Joint continuity of `(x, t, ξ) ↦ stoppingHamiltonian A f ℓ x t ξ` on
`Set.univ ×ˢ Set.Icc 0 T ×ˢ Set.univ` when `A` is compact and nonempty and `f`, `ℓ` are continuous
on `Set.univ ×ˢ A` and `Set.univ ×ˢ A ×ˢ Set.Icc 0 T`. -/
theorem continuousOn_stoppingHamiltonian {T : ℝ} (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun p : Euc d × ℝ × Euc d ↦ stoppingHamiltonian A f ℓ p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.Icc 0 T ×ˢ Set.univ) := by
  let S : Set (Euc d × ℝ × Euc d) := Set.univ ×ˢ Set.Icc 0 T ×ˢ Set.univ
  have hS_closed : IsClosed S := isClosed_univ.prod (isClosed_Icc.prod isClosed_univ)
  let G : (Euc d × ℝ × Euc d) × Euc m → ℝ :=
    fun r ↦ -inner ℝ (f r.1.1 r.2) r.1.2.2 - ℓ r.1.1 r.2 r.1.2.1
  have hG_cont : ContinuousOn G (S ×ˢ A) := by
    have hf_c := hf_cont.comp ((continuous_fst.comp continuous_fst).prodMk
      continuous_snd).continuousOn (s := S ×ˢ A) fun _ hr ↦ ⟨trivial, hr.2⟩
    have hξ_c : ContinuousOn (fun r : (Euc d × ℝ × Euc d) × Euc m ↦ r.1.2.2) (S ×ˢ A) :=
      (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousOn
    have hℓ_c := hℓ_cont.comp (((continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_fst))))).continuousOn
      (s := S ×ˢ A) fun _ hr ↦ ⟨trivial, hr.2, hr.1.2.1⟩
    exact (hf_c.inner hξ_c).neg.sub hℓ_c
  intro p₀ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let K := Metric.closedBall p₀ 1 ∩ S
  have hKA_comp : IsCompact (K ×ˢ A) :=
    ((isCompact_closedBall p₀ 1).inter_right hS_closed).prod hA_comp
  have hG_uc : UniformContinuousOn G (K ×ˢ A) := hKA_comp.uniformContinuousOn_of_continuous
    (hG_cont.mono (Set.prod_mono Set.inter_subset_right Subset.rfl))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hG_uc (ε / 2) (half_pos hε)
  refine ⟨min 1 δ₁, lt_min one_pos hδ₁_pos, fun p hp_S hp_dist ↦ ?_⟩
  have hp_K : p ∈ K := ⟨Metric.mem_closedBall.mpr (hp_dist.le.trans (min_le_left 1 δ₁)), hp_S⟩
  have hp₀_K : p₀ ∈ K := ⟨Metric.mem_closedBall_self zero_le_one, hp₀⟩
  have hfx := continuousOn_f_slice hf_cont p.1
  have hfx₀ := continuousOn_f_slice hf_cont p₀.1
  have hℓx := continuousOn_ℓ_slice hℓ_cont p.1 hp_S.2.1
  have hℓx₀ := continuousOn_ℓ_slice hℓ_cont p₀.1 hp₀.2.1
  have hclose_a : ∀ a ∈ A, |G (p, a) - G (p₀, a)| < ε / 2 := fun a ha ↦ by
    have hd : dist (p, a) (p₀, a) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hp_dist.trans_le (min_le_right 1 δ₁)
    simpa [Real.dist_eq] using hδ₁ (p, a) ⟨hp_K, ha⟩ (p₀, a) ⟨hp₀_K, ha⟩ hd
  have hle1 : stoppingHamiltonian A f ℓ p.1 p.2.1 p.2.2 ≤
      stoppingHamiltonian A f ℓ p₀.1 p₀.2.1 p₀.2.2 + ε / 2 :=
    (stoppingHamiltonian_le_iff hA_comp hA_ne hfx hℓx).mpr fun a ha ↦ by
      linarith [(abs_lt.mp (hclose_a a ha)).2,
        le_stoppingHamiltonian (ξ := p₀.2.2) hA_comp hfx₀ hℓx₀ ha]
  have hle2 : stoppingHamiltonian A f ℓ p₀.1 p₀.2.1 p₀.2.2 ≤
      stoppingHamiltonian A f ℓ p.1 p.2.1 p.2.2 + ε / 2 :=
    (stoppingHamiltonian_le_iff hA_comp hA_ne hfx₀ hℓx₀).mpr fun a ha ↦ by
      linarith [(abs_lt.mp (hclose_a a ha)).1,
        le_stoppingHamiltonian (ξ := p.2.2) hA_comp hfx hℓx ha]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end HamiltonianAPI

/-! ### Section 2: Viscosity Subsolution, Supersolution, and Solution Predicates -/

/-- Viscosity subsolution of the discounted drift Hamilton–Jacobi equation
$-\partial_t u + \lambda u + H(x, t, \nabla_x u) = 0$ on $\Omega \times I$. -/
def IsDriftHJSubsolutionOn {d m : ℕ} (A : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ)
    («λ» : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
    ∀ x₀ ∈ Ω, ∀ t₀ ∈ I, ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
      IsLocalMaxOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (Ω ×ˢ I) (x₀, t₀) →
      -deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
        stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀) ≤ 0

/-- Viscosity supersolution of $\partial_t u - \lambda u - H(x, t, \nabla_x u) = 0$ on
$\Omega \times I$ (tested at local minima of $u - \varphi$). -/
def IsDriftHJSupersolutionOn {d m : ℕ} (A : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ)
    («λ» : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
    ∀ x₀ ∈ Ω, ∀ t₀ ∈ I, ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
      IsLocalMinOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (Ω ×ˢ I) (x₀, t₀) →
      0 ≤ deriv (fun t ↦ φ x₀ t) t₀ - «λ» * u x₀ t₀ -
        stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀)

/-- Space-time continuation region
$\mathcal{C} = \{(x, t) \in \mathbb{R}^d \times [0, T) : u(x, t) < \psi(x, t)\}$. -/
def continuationSet {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {q ∈ Set.univ ×ˢ Set.Ico 0 T | u q.1 q.2 < ψ q.1 q.2}

/-- Viscosity solution of the discounted drift Hamilton–Jacobi equation
$-\partial_t u + \lambda u + H(x, t, \nabla_x u) = 0$ on an arbitrary space-time subset $S$. -/
def IsSpaceTimeDriftHJSolutionOn {d m : ℕ} (A : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ)
    («λ» : ℝ) (S : Set (EuclideanSpace ℝ (Fin d) × ℝ))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) S ∧
    (∀ x₀ t₀, (x₀, t₀) ∈ S → ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
      IsLocalMaxOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) S (x₀, t₀) →
      -deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
        stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀) ≤ 0) ∧
    (∀ x₀ t₀, (x₀, t₀) ∈ S → ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
      IsLocalMinOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) S (x₀, t₀) →
      0 ≤ -deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
        stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀))

/-- Viscosity subsolution of the optimal-stopping variational inequality
$\max\{u - \psi, -\partial_t u + \lambda u + H(x, t, \nabla_x u)\} = 0$ on $\Omega \times I$. -/
def IsStoppingHJSubsolutionOn {d m : ℕ} (A : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) («λ» : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
    ∀ x₀ ∈ Ω, ∀ t₀ ∈ I, ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
      IsLocalMaxOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (Ω ×ˢ I) (x₀, t₀) →
      max (u x₀ t₀ - ψ x₀ t₀) (-deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
        stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀)) ≤ 0

/-- Viscosity supersolution of the optimal-stopping variational inequality
$\max\{u - \psi, -\partial_t u + \lambda u + H(x, t, \nabla_x u)\} = 0$ on $\Omega \times I$. -/
def IsStoppingHJSupersolutionOn {d m : ℕ} (A : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) («λ» : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
    ∀ x₀ ∈ Ω, ∀ t₀ ∈ I, ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
      IsLocalMinOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (Ω ×ˢ I) (x₀, t₀) →
      0 ≤ max (u x₀ t₀ - ψ x₀ t₀) (-deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
        stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀))

/-- Viscosity solution of the finite-horizon optimal-stopping variational inequality on
$\mathbb{R}^d \times [0, T]$ with terminal condition $u(\cdot, T) = \psi(\cdot, T)$. -/
def IsStoppingHJViscositySolution {d m : ℕ} (A : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T «λ» : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T) ∧
    IsStoppingHJSubsolutionOn A f ℓ ψ «λ» Set.univ (Set.Ico 0 T) u ∧
    IsStoppingHJSupersolutionOn A f ℓ ψ «λ» Set.univ (Set.Ico 0 T) u ∧
    ∀ x, u x T = ψ x T

section ViscosityAPI

variable {d m : ℕ}

/-- Definitional unfolding of `IsDriftHJSubsolutionOn`. -/
theorem isDriftHJSubsolutionOn_def (A : Set (Euc m)) (f : Euc d → Euc m → Euc d)
    (ℓ : Euc d → Euc m → ℝ → ℝ) («λ» : ℝ) (Ω : Set (Euc d)) (I : Set ℝ) (u : Euc d → ℝ → ℝ) :
    IsDriftHJSubsolutionOn A f ℓ «λ» Ω I u = (ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
      ∀ x₀ ∈ Ω, ∀ t₀ ∈ I, ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
        IsLocalMaxOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (Ω ×ˢ I) (x₀, t₀) →
        -deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
          stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀) ≤ 0) := by
  rw [IsDriftHJSubsolutionOn]

/-- Definitional unfolding of `IsDriftHJSupersolutionOn`. -/
theorem isDriftHJSupersolutionOn_def (A : Set (Euc m)) (f : Euc d → Euc m → Euc d)
    (ℓ : Euc d → Euc m → ℝ → ℝ) («λ» : ℝ) (Ω : Set (Euc d)) (I : Set ℝ) (u : Euc d → ℝ → ℝ) :
    IsDriftHJSupersolutionOn A f ℓ «λ» Ω I u = (ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
      ∀ x₀ ∈ Ω, ∀ t₀ ∈ I, ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
        IsLocalMinOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (Ω ×ˢ I) (x₀, t₀) →
        0 ≤ deriv (fun t ↦ φ x₀ t) t₀ - «λ» * u x₀ t₀ -
          stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀)) := by
  rw [IsDriftHJSupersolutionOn]

/-- Definitional unfolding of `continuationSet`. -/
theorem continuationSet_def (ψ : Euc d → ℝ → ℝ) (T : ℝ) (u : Euc d → ℝ → ℝ) :
    continuationSet ψ T u = {q ∈ Set.univ ×ˢ Set.Ico 0 T | u q.1 q.2 < ψ q.1 q.2} := by
  rw [continuationSet]

/-- Definitional unfolding of `IsSpaceTimeDriftHJSolutionOn`. -/
theorem isSpaceTimeDriftHJSolutionOn_def (A : Set (Euc m)) (f : Euc d → Euc m → Euc d)
    (ℓ : Euc d → Euc m → ℝ → ℝ) («λ» : ℝ) (S : Set (Euc d × ℝ)) (u : Euc d → ℝ → ℝ) :
    IsSpaceTimeDriftHJSolutionOn A f ℓ «λ» S u = (ContinuousOn (Function.uncurry u) S ∧
      (∀ x₀ t₀, (x₀, t₀) ∈ S → ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
        IsLocalMaxOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) S (x₀, t₀) →
        -deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
          stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀) ≤ 0) ∧
      (∀ x₀ t₀, (x₀, t₀) ∈ S → ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
        IsLocalMinOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) S (x₀, t₀) →
        0 ≤ -deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
          stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀))) := by
  rw [IsSpaceTimeDriftHJSolutionOn]

/-- Definitional unfolding of `IsStoppingHJSubsolutionOn`. -/
theorem isStoppingHJSubsolutionOn_def (A : Set (Euc m)) (f : Euc d → Euc m → Euc d)
    (ℓ : Euc d → Euc m → ℝ → ℝ) (ψ : Euc d → ℝ → ℝ) («λ» : ℝ) (Ω : Set (Euc d)) (I : Set ℝ)
    (u : Euc d → ℝ → ℝ) :
    IsStoppingHJSubsolutionOn A f ℓ ψ «λ» Ω I u = (ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
      ∀ x₀ ∈ Ω, ∀ t₀ ∈ I, ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
        IsLocalMaxOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (Ω ×ˢ I) (x₀, t₀) →
        max (u x₀ t₀ - ψ x₀ t₀) (-deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
          stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀)) ≤ 0) := by
  rw [IsStoppingHJSubsolutionOn]

/-- Definitional unfolding of `IsStoppingHJSupersolutionOn`. -/
theorem isStoppingHJSupersolutionOn_def (A : Set (Euc m)) (f : Euc d → Euc m → Euc d)
    (ℓ : Euc d → Euc m → ℝ → ℝ) (ψ : Euc d → ℝ → ℝ) («λ» : ℝ) (Ω : Set (Euc d)) (I : Set ℝ)
    (u : Euc d → ℝ → ℝ) :
    IsStoppingHJSupersolutionOn A f ℓ ψ «λ» Ω I u = (ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
      ∀ x₀ ∈ Ω, ∀ t₀ ∈ I, ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
        IsLocalMinOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (Ω ×ˢ I) (x₀, t₀) →
        0 ≤ max (u x₀ t₀ - ψ x₀ t₀) (-deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
          stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀))) := by
  rw [IsStoppingHJSupersolutionOn]

/-- Definitional unfolding of `IsStoppingHJViscositySolution`. -/
theorem isStoppingHJViscositySolution_def (A : Set (Euc m)) (f : Euc d → Euc m → Euc d)
    (ℓ : Euc d → Euc m → ℝ → ℝ) (ψ : Euc d → ℝ → ℝ) (T «λ» : ℝ) (u : Euc d → ℝ → ℝ) :
    IsStoppingHJViscositySolution A f ℓ ψ T «λ» u =
      (ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T) ∧
        IsStoppingHJSubsolutionOn A f ℓ ψ «λ» Set.univ (Set.Ico 0 T) u ∧
        IsStoppingHJSupersolutionOn A f ℓ ψ «λ» Set.univ (Set.Ico 0 T) u ∧
        ∀ x, u x T = ψ x T) := by
  rw [IsStoppingHJViscositySolution]

@[simp, grind =]
theorem mem_continuationSet_iff {ψ u : Euc d → ℝ → ℝ} {T : ℝ} {q : Euc d × ℝ} :
    q ∈ continuationSet ψ T u ↔ q.2 ∈ Set.Ico 0 T ∧ u q.1 q.2 < ψ q.1 q.2 := by
  simp [continuationSet_def]

variable {A : Set (Euc m)} {f : Euc d → Euc m → Euc d} {ℓ : Euc d → Euc m → ℝ → ℝ}
  {ψ : Euc d → ℝ → ℝ} {«λ» : ℝ} {Ω Ω' : Set (Euc d)} {I I' : Set ℝ} {u : Euc d → ℝ → ℝ}

@[simp, grind =]
theorem isDriftHJSubsolutionOn_iff :
    IsDriftHJSubsolutionOn A f ℓ «λ» Ω I u ↔ ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
      ∀ x₀ ∈ Ω, ∀ t₀ ∈ I, ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
        IsLocalMaxOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (Ω ×ˢ I) (x₀, t₀) →
        -deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
          stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀) ≤ 0 := by
  rw [isDriftHJSubsolutionOn_def]

@[simp, grind =]
theorem isDriftHJSupersolutionOn_iff :
    IsDriftHJSupersolutionOn A f ℓ «λ» Ω I u ↔ ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
      ∀ x₀ ∈ Ω, ∀ t₀ ∈ I, ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
        IsLocalMinOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (Ω ×ˢ I) (x₀, t₀) →
        0 ≤ deriv (fun t ↦ φ x₀ t) t₀ - «λ» * u x₀ t₀ -
          stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀) := by
  rw [isDriftHJSupersolutionOn_def]

@[simp, grind =]
theorem isSpaceTimeDriftHJSolutionOn_iff {S : Set (Euc d × ℝ)} :
    IsSpaceTimeDriftHJSolutionOn A f ℓ «λ» S u ↔ ContinuousOn (Function.uncurry u) S ∧
      (∀ x₀ t₀, (x₀, t₀) ∈ S → ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
        IsLocalMaxOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) S (x₀, t₀) →
        -deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
          stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀) ≤ 0) ∧
      (∀ x₀ t₀, (x₀, t₀) ∈ S → ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
        IsLocalMinOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) S (x₀, t₀) →
        0 ≤ -deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
          stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀)) := by
  rw [isSpaceTimeDriftHJSolutionOn_def]

@[simp, grind =]
theorem isStoppingHJSubsolutionOn_iff :
    IsStoppingHJSubsolutionOn A f ℓ ψ «λ» Ω I u ↔ ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
      ∀ x₀ ∈ Ω, ∀ t₀ ∈ I, ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
        IsLocalMaxOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (Ω ×ˢ I) (x₀, t₀) →
        max (u x₀ t₀ - ψ x₀ t₀) (-deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
          stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀)) ≤ 0 := by
  rw [isStoppingHJSubsolutionOn_def]

@[simp, grind =]
theorem isStoppingHJSupersolutionOn_iff :
    IsStoppingHJSupersolutionOn A f ℓ ψ «λ» Ω I u ↔ ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
      ∀ x₀ ∈ Ω, ∀ t₀ ∈ I, ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
        IsLocalMinOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (Ω ×ˢ I) (x₀, t₀) →
        0 ≤ max (u x₀ t₀ - ψ x₀ t₀) (-deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
          stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀)) := by
  rw [isStoppingHJSupersolutionOn_def]

@[simp, grind =]
theorem isStoppingHJViscositySolution_iff {T : ℝ} :
    IsStoppingHJViscositySolution A f ℓ ψ T «λ» u ↔
      ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T) ∧
        IsStoppingHJSubsolutionOn A f ℓ ψ «λ» Set.univ (Set.Ico 0 T) u ∧
        IsStoppingHJSupersolutionOn A f ℓ ψ «λ» Set.univ (Set.Ico 0 T) u ∧
        ∀ x, u x T = ψ x T := by
  rw [isStoppingHJViscositySolution_def]

/-! ### Touching Bridges to `TauCeti.PDE` and Subdomain Monotonicity -/

private lemma forall_isLocalMaxOn_iff_touchesEvoFromAboveOn
    {P : Euc d → ℝ → ℝ → Euc d → Prop} :
    (∀ x₀ ∈ Ω, ∀ t₀ ∈ I, ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
      IsLocalMaxOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (Ω ×ˢ I) (x₀, t₀) →
      P x₀ t₀ (deriv (fun t ↦ φ x₀ t) t₀) (gradient (fun x ↦ φ x t₀) x₀)) ↔
    (∀ x₀ t₀ (φ : Euc d → ℝ → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
      TauCeti.PDE.TouchesEvoFromAboveOn I Ω (Function.swap u) (Function.swap φ) t₀ x₀ →
      P x₀ t₀ (deriv (fun t ↦ φ x₀ t) t₀) (gradient (fun x ↦ φ x t₀) x₀)) := by
  constructor
  · intro h x₀ t₀ φ hφ ht
    rcases TauCeti.PDE.touchesEvoFromAboveOn_iff.mp ht with ⟨ht₀, hx₀, heq, hle⟩
    have hswap : Tendsto Prod.swap (𝓝[Ω ×ˢ I] (x₀, t₀)) (𝓝[I ×ˢ Ω] (t₀, x₀)) :=
      continuous_swap.continuousWithinAt.tendsto_nhdsWithin fun _ hq ↦ ⟨hq.2, hq.1⟩
    refine h x₀ hx₀ t₀ ht₀ φ hφ ?_
    filter_upwards [hswap.eventually hle] with q hq
    dsimp [Function.swap] at heq hq; linarith
  · intro h x₀ hx₀ t₀ ht₀ φ hφ hmax
    let c : ℝ := u x₀ t₀ - φ x₀ t₀
    have hswap : Tendsto Prod.swap (𝓝[I ×ˢ Ω] (t₀, x₀)) (𝓝[Ω ×ˢ I] (x₀, t₀)) :=
      continuous_swap.continuousWithinAt.tendsto_nhdsWithin fun _ hq ↦ ⟨hq.2, hq.1⟩
    have ht : TauCeti.PDE.TouchesEvoFromAboveOn I Ω (Function.swap u)
        (Function.swap fun x t ↦ φ x t + c) t₀ x₀ := by
      refine TauCeti.PDE.touchesEvoFromAboveOn_iff.mpr ⟨ht₀, hx₀, by simp [Function.swap, c], ?_⟩
      filter_upwards [hswap.eventually hmax] with q hq
      dsimp [Function.swap, c] at hq ⊢; linarith
    have hres := h x₀ t₀ (fun x t ↦ φ x t + c) (hφ.add (contDiffAt_const (c := c))) ht
    rwa [deriv_add_const, show gradient (fun x ↦ φ x t₀ + c) x₀ = gradient (fun x ↦ φ x t₀) x₀ by
      simp only [gradient, fderiv_add_const]] at hres

private lemma forall_isLocalMinOn_iff_touchesEvoFromBelowOn
    {P : Euc d → ℝ → ℝ → Euc d → Prop} :
    (∀ x₀ ∈ Ω, ∀ t₀ ∈ I, ∀ φ : Euc d → ℝ → ℝ, ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
      IsLocalMinOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (Ω ×ˢ I) (x₀, t₀) →
      P x₀ t₀ (deriv (fun t ↦ φ x₀ t) t₀) (gradient (fun x ↦ φ x t₀) x₀)) ↔
    (∀ x₀ t₀ (φ : Euc d → ℝ → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
      TauCeti.PDE.TouchesEvoFromBelowOn I Ω (Function.swap u) (Function.swap φ) t₀ x₀ →
      P x₀ t₀ (deriv (fun t ↦ φ x₀ t) t₀) (gradient (fun x ↦ φ x t₀) x₀)) := by
  constructor
  · intro h x₀ t₀ φ hφ ht
    rcases TauCeti.PDE.touchesEvoFromBelowOn_iff.mp ht with ⟨ht₀, hx₀, heq, hle⟩
    have hswap : Tendsto Prod.swap (𝓝[Ω ×ˢ I] (x₀, t₀)) (𝓝[I ×ˢ Ω] (t₀, x₀)) :=
      continuous_swap.continuousWithinAt.tendsto_nhdsWithin fun _ hq ↦ ⟨hq.2, hq.1⟩
    refine h x₀ hx₀ t₀ ht₀ φ hφ ?_
    filter_upwards [hswap.eventually hle] with q hq
    dsimp [Function.swap] at heq hq; linarith
  · intro h x₀ hx₀ t₀ ht₀ φ hφ hmin
    let c : ℝ := u x₀ t₀ - φ x₀ t₀
    have hswap : Tendsto Prod.swap (𝓝[I ×ˢ Ω] (t₀, x₀)) (𝓝[Ω ×ˢ I] (x₀, t₀)) :=
      continuous_swap.continuousWithinAt.tendsto_nhdsWithin fun _ hq ↦ ⟨hq.2, hq.1⟩
    have ht : TauCeti.PDE.TouchesEvoFromBelowOn I Ω (Function.swap u)
        (Function.swap fun x t ↦ φ x t + c) t₀ x₀ := by
      refine TauCeti.PDE.touchesEvoFromBelowOn_iff.mpr ⟨ht₀, hx₀, by simp [Function.swap, c], ?_⟩
      filter_upwards [hswap.eventually hmin] with q hq
      dsimp [Function.swap, c] at hq ⊢; linarith
    have hres := h x₀ t₀ (fun x t ↦ φ x t + c) (hφ.add (contDiffAt_const (c := c))) ht
    rwa [deriv_add_const, show gradient (fun x ↦ φ x t₀ + c) x₀ = gradient (fun x ↦ φ x t₀) x₀ by
      simp only [gradient, fderiv_add_const]] at hres

/-- Equivalence between `IsDriftHJSubsolutionOn` and testing against `C¹` functions satisfying
`TauCeti.PDE.TouchesEvoFromAboveOn`. -/
theorem isDriftHJSubsolutionOn_iff_touchesEvoFromAboveOn :
    IsDriftHJSubsolutionOn A f ℓ «λ» Ω I u ↔ ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
      ∀ x₀ t₀ (φ : Euc d → ℝ → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn I Ω (Function.swap u) (Function.swap φ) t₀ x₀ →
        -deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
          stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀) ≤ 0 :=
  isDriftHJSubsolutionOn_iff.trans (and_congr_right fun _ ↦
    forall_isLocalMaxOn_iff_touchesEvoFromAboveOn
      (P := fun x₀ t₀ dt g ↦ -dt + «λ» * u x₀ t₀ + stoppingHamiltonian A f ℓ x₀ t₀ g ≤ 0))

/-- Equivalence between `IsDriftHJSupersolutionOn` and testing against `C¹` functions satisfying
`TauCeti.PDE.TouchesEvoFromBelowOn`. -/
theorem isDriftHJSupersolutionOn_iff_touchesEvoFromBelowOn :
    IsDriftHJSupersolutionOn A f ℓ «λ» Ω I u ↔ ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
      ∀ x₀ t₀ (φ : Euc d → ℝ → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn I Ω (Function.swap u) (Function.swap φ) t₀ x₀ →
        0 ≤ deriv (fun t ↦ φ x₀ t) t₀ - «λ» * u x₀ t₀ -
          stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀) :=
  isDriftHJSupersolutionOn_iff.trans (and_congr_right fun _ ↦
    forall_isLocalMinOn_iff_touchesEvoFromBelowOn
      (P := fun x₀ t₀ dt g ↦ 0 ≤ dt - «λ» * u x₀ t₀ - stoppingHamiltonian A f ℓ x₀ t₀ g))

/-- Equivalence between `IsStoppingHJSubsolutionOn` and testing against `C¹` functions satisfying
`TauCeti.PDE.TouchesEvoFromAboveOn`. -/
theorem isStoppingHJSubsolutionOn_iff_touchesEvoFromAboveOn :
    IsStoppingHJSubsolutionOn A f ℓ ψ «λ» Ω I u ↔ ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
      ∀ x₀ t₀ (φ : Euc d → ℝ → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn I Ω (Function.swap u) (Function.swap φ) t₀ x₀ →
        max (u x₀ t₀ - ψ x₀ t₀) (-deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
          stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀)) ≤ 0 :=
  isStoppingHJSubsolutionOn_iff.trans (and_congr_right fun _ ↦
    forall_isLocalMaxOn_iff_touchesEvoFromAboveOn (P := fun x₀ t₀ dt g ↦
      max (u x₀ t₀ - ψ x₀ t₀) (-dt + «λ» * u x₀ t₀ + stoppingHamiltonian A f ℓ x₀ t₀ g) ≤ 0))

/-- Equivalence between `IsStoppingHJSupersolutionOn` and testing against `C¹` functions satisfying
`TauCeti.PDE.TouchesEvoFromBelowOn`. -/
theorem isStoppingHJSupersolutionOn_iff_touchesEvoFromBelowOn :
    IsStoppingHJSupersolutionOn A f ℓ ψ «λ» Ω I u ↔ ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
      ∀ x₀ t₀ (φ : Euc d → ℝ → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn I Ω (Function.swap u) (Function.swap φ) t₀ x₀ →
        0 ≤ max (u x₀ t₀ - ψ x₀ t₀) (-deriv (fun t ↦ φ x₀ t) t₀ + «λ» * u x₀ t₀ +
          stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀)) :=
  isStoppingHJSupersolutionOn_iff.trans (and_congr_right fun _ ↦
    forall_isLocalMinOn_iff_touchesEvoFromBelowOn (P := fun x₀ t₀ dt g ↦
      0 ≤ max (u x₀ t₀ - ψ x₀ t₀) (-dt + «λ» * u x₀ t₀ + stoppingHamiltonian A f ℓ x₀ t₀ g)))

private lemma nhdsWithin_prod_eq_of_isOpen_right {x₀ : Euc d} {t₀ : ℝ}
    (hI' : IsOpen I') (hsub : I' ⊆ I) (ht₀ : t₀ ∈ I') :
    𝓝[Ω ×ˢ I'] (x₀, t₀) = 𝓝[Ω ×ˢ I] (x₀, t₀) := by
  have hmem : Set.univ ×ˢ I' ∈ 𝓝[Ω ×ˢ I] (x₀, t₀) :=
    nhdsWithin_le_nhds ((isOpen_univ.prod hI').mem_nhds ⟨trivial, ht₀⟩)
  have hinter : (Set.univ ×ˢ I') ∩ (Ω ×ˢ I) = Ω ×ˢ I' := by
    rw [Set.prod_inter_prod, Set.univ_inter, Set.inter_eq_self_of_subset_left hsub]
  rw [← hinter]; exact nhdsWithin_inter_of_mem hmem

/-- Open-subdomain monotonicity for `IsDriftHJSubsolutionOn`. -/
theorem IsDriftHJSubsolutionOn.mono (h : IsDriftHJSubsolutionOn A f ℓ «λ» Ω I u)
    (hopen : IsOpen (Ω' ×ˢ I')) (hΩ : Ω' ⊆ Ω) (hI : I' ⊆ I) :
    IsDriftHJSubsolutionOn A f ℓ «λ» Ω' I' u := by
  refine ⟨h.1.mono (Set.prod_mono hΩ hI), fun x₀ hx₀ t₀ ht₀ φ hφ hmax ↦ ?_⟩
  rw [IsLocalMaxOn, nhdsWithin_eq_nhds.mpr (hopen.mem_nhds ⟨hx₀, ht₀⟩)] at hmax
  exact h.2 x₀ (hΩ hx₀) t₀ (hI ht₀) φ hφ (hmax.filter_mono nhdsWithin_le_nhds)

/-- Open-subdomain monotonicity for `IsDriftHJSupersolutionOn`. -/
theorem IsDriftHJSupersolutionOn.mono (h : IsDriftHJSupersolutionOn A f ℓ «λ» Ω I u)
    (hopen : IsOpen (Ω' ×ˢ I')) (hΩ : Ω' ⊆ Ω) (hI : I' ⊆ I) :
    IsDriftHJSupersolutionOn A f ℓ «λ» Ω' I' u := by
  refine ⟨h.1.mono (Set.prod_mono hΩ hI), fun x₀ hx₀ t₀ ht₀ φ hφ hmin ↦ ?_⟩
  rw [IsLocalMinOn, nhdsWithin_eq_nhds.mpr (hopen.mem_nhds ⟨hx₀, ht₀⟩)] at hmin
  exact h.2 x₀ (hΩ hx₀) t₀ (hI ht₀) φ hφ (hmin.filter_mono nhdsWithin_le_nhds)

/-- Open-subdomain monotonicity for `IsStoppingHJSubsolutionOn`. -/
theorem IsStoppingHJSubsolutionOn.mono (h : IsStoppingHJSubsolutionOn A f ℓ ψ «λ» Ω I u)
    (hopen : IsOpen (Ω' ×ˢ I')) (hΩ : Ω' ⊆ Ω) (hI : I' ⊆ I) :
    IsStoppingHJSubsolutionOn A f ℓ ψ «λ» Ω' I' u := by
  refine ⟨h.1.mono (Set.prod_mono hΩ hI), fun x₀ hx₀ t₀ ht₀ φ hφ hmax ↦ ?_⟩
  rw [IsLocalMaxOn, nhdsWithin_eq_nhds.mpr (hopen.mem_nhds ⟨hx₀, ht₀⟩)] at hmax
  exact h.2 x₀ (hΩ hx₀) t₀ (hI ht₀) φ hφ (hmax.filter_mono nhdsWithin_le_nhds)

/-- Open-subdomain monotonicity for `IsStoppingHJSupersolutionOn`. -/
theorem IsStoppingHJSupersolutionOn.mono (h : IsStoppingHJSupersolutionOn A f ℓ ψ «λ» Ω I u)
    (hopen : IsOpen (Ω' ×ˢ I')) (hΩ : Ω' ⊆ Ω) (hI : I' ⊆ I) :
    IsStoppingHJSupersolutionOn A f ℓ ψ «λ» Ω' I' u := by
  refine ⟨h.1.mono (Set.prod_mono hΩ hI), fun x₀ hx₀ t₀ ht₀ φ hφ hmin ↦ ?_⟩
  rw [IsLocalMinOn, nhdsWithin_eq_nhds.mpr (hopen.mem_nhds ⟨hx₀, ht₀⟩)] at hmin
  exact h.2 x₀ (hΩ hx₀) t₀ (hI ht₀) φ hφ (hmin.filter_mono nhdsWithin_le_nhds)

/-- Restriction of `IsDriftHJSubsolutionOn` from `Set.Ico 0 T` to `Set.Ioo 0 T` for any `Ω`. -/
theorem IsDriftHJSubsolutionOn.mono_Ioo {T : ℝ}
    (h : IsDriftHJSubsolutionOn A f ℓ «λ» Ω (Set.Ico 0 T) u) :
    IsDriftHJSubsolutionOn A f ℓ «λ» Ω (Set.Ioo 0 T) u := by
  refine ⟨h.1.mono (Set.prod_mono Subset.rfl Set.Ioo_subset_Ico_self),
    fun x₀ hx₀ t₀ ht₀ φ hφ hmax ↦ ?_⟩
  rw [IsLocalMaxOn, nhdsWithin_prod_eq_of_isOpen_right isOpen_Ioo Set.Ioo_subset_Ico_self ht₀]
    at hmax
  exact h.2 x₀ hx₀ t₀ (Set.Ioo_subset_Ico_self ht₀) φ hφ hmax

/-- Restriction of `IsDriftHJSupersolutionOn` from `Set.Ico 0 T` to `Set.Ioo 0 T` for any `Ω`. -/
theorem IsDriftHJSupersolutionOn.mono_Ioo {T : ℝ}
    (h : IsDriftHJSupersolutionOn A f ℓ «λ» Ω (Set.Ico 0 T) u) :
    IsDriftHJSupersolutionOn A f ℓ «λ» Ω (Set.Ioo 0 T) u := by
  refine ⟨h.1.mono (Set.prod_mono Subset.rfl Set.Ioo_subset_Ico_self),
    fun x₀ hx₀ t₀ ht₀ φ hφ hmin ↦ ?_⟩
  rw [IsLocalMinOn, nhdsWithin_prod_eq_of_isOpen_right isOpen_Ioo Set.Ioo_subset_Ico_self ht₀]
    at hmin
  exact h.2 x₀ hx₀ t₀ (Set.Ioo_subset_Ico_self ht₀) φ hφ hmin

/-- Restriction of `IsStoppingHJSubsolutionOn` from `Set.Ico 0 T` to `Set.Ioo 0 T` for any `Ω`. -/
theorem IsStoppingHJSubsolutionOn.mono_Ioo {T : ℝ}
    (h : IsStoppingHJSubsolutionOn A f ℓ ψ «λ» Ω (Set.Ico 0 T) u) :
    IsStoppingHJSubsolutionOn A f ℓ ψ «λ» Ω (Set.Ioo 0 T) u := by
  refine ⟨h.1.mono (Set.prod_mono Subset.rfl Set.Ioo_subset_Ico_self),
    fun x₀ hx₀ t₀ ht₀ φ hφ hmax ↦ ?_⟩
  rw [IsLocalMaxOn, nhdsWithin_prod_eq_of_isOpen_right isOpen_Ioo Set.Ioo_subset_Ico_self ht₀]
    at hmax
  exact h.2 x₀ hx₀ t₀ (Set.Ioo_subset_Ico_self ht₀) φ hφ hmax

/-- Restriction of `IsStoppingHJSupersolutionOn` from `Set.Ico 0 T` to `Set.Ioo 0 T` for any
spatial set `Ω`. -/
theorem IsStoppingHJSupersolutionOn.mono_Ioo {T : ℝ}
    (h : IsStoppingHJSupersolutionOn A f ℓ ψ «λ» Ω (Set.Ico 0 T) u) :
    IsStoppingHJSupersolutionOn A f ℓ ψ «λ» Ω (Set.Ioo 0 T) u := by
  refine ⟨h.1.mono (Set.prod_mono Subset.rfl Set.Ioo_subset_Ico_self),
    fun x₀ hx₀ t₀ ht₀ φ hφ hmin ↦ ?_⟩
  rw [IsLocalMinOn, nhdsWithin_prod_eq_of_isOpen_right isOpen_Ioo Set.Ioo_subset_Ico_self ht₀]
    at hmin
  exact h.2 x₀ hx₀ t₀ (Set.Ioo_subset_Ico_self ht₀) φ hφ hmin

end ViscosityAPI

/-! ### Section 3: Obstacle Bound, Drift Subsolution, and Continuation-Region Equation -/

section StructuralProperties

variable {d m : ℕ} {A : Set (Euc m)} {f : Euc d → Euc m → Euc d} {ℓ : Euc d → Euc m → ℝ → ℝ}
  {ψ u : Euc d → ℝ → ℝ} {T «λ» : ℝ}

private lemma exists_cylinder_pt_le_obstacle
    (hu_sub : IsStoppingHJSubsolutionOn A f ℓ ψ «λ» Set.univ (Set.Ico 0 T) u)
    (x₀ : Euc d) (t₀ : ℝ) {r : ℝ} (hr_pos : 0 < r) (ht_lo : 0 ≤ t₀ - r) (ht_hi : t₀ + r < T) :
    ∃ q ∈ Metric.closedBall x₀ r ×ˢ Set.Icc (t₀ - r) (t₀ + r), u q.1 q.2 ≤ ψ q.1 q.2 := by
  let K : Set (Euc d × ℝ) := Metric.closedBall x₀ r ×ˢ Set.Icc (t₀ - r) (t₀ + r)
  have hK_sub : K ⊆ Set.univ ×ˢ Set.Ico 0 T := fun q hq ↦
    ⟨trivial, le_trans ht_lo hq.2.1, lt_of_le_of_lt hq.2.2 ht_hi⟩
  have hK_comp : IsCompact K := (isCompact_closedBall x₀ r).prod isCompact_Icc
  have hq₀_K : (x₀, t₀) ∈ K := ⟨Metric.mem_closedBall_self hr_pos.le, by linarith, by linarith⟩
  obtain ⟨q_max, _, hq_max⟩ := hK_comp.exists_isMaxOn ⟨(x₀, t₀), hq₀_K⟩ (hu_sub.1.mono hK_sub)
  have hD_nonneg : 0 ≤ u q_max.1 q_max.2 - u x₀ t₀ := sub_nonneg.mpr (hq_max hq₀_K)
  let C : ℝ := (u q_max.1 q_max.2 - u x₀ t₀ + 1) / (r ^ 2)
  have hC_pos : 0 < C := div_pos (by linarith) (sq_pos_of_pos hr_pos)
  let φ : Euc d → ℝ → ℝ := fun x t ↦ C * (‖x - x₀‖ ^ 2 + (t - t₀) ^ 2)
  have hφ_cd : ContDiff ℝ ⊤ (Function.uncurry φ) :=
    contDiff_const.mul (((contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_const)).add
      ((contDiff_snd.sub contDiff_const).pow 2))
  obtain ⟨q_r, hq_r_K, hq_r_max⟩ := hK_comp.exists_isMaxOn ⟨(x₀, t₀), hq₀_K⟩
    ((hu_sub.1.mono hK_sub).sub hφ_cd.continuous.continuousOn)
  have hq_r_int : q_r ∈ Metric.ball x₀ r ×ˢ Set.Ioo (t₀ - r) (t₀ + r) := by
    by_contra hnot
    have hsq_ge : r ^ 2 ≤ ‖q_r.1 - x₀‖ ^ 2 + (q_r.2 - t₀) ^ 2 := by
      by_cases hx_ball : q_r.1 ∈ Metric.ball x₀ r
      · have ht_not : q_r.2 ∉ Set.Ioo (t₀ - r) (t₀ + r) := fun ht_in ↦ hnot ⟨hx_ball, ht_in⟩
        have habs_ge : r ≤ |q_r.2 - t₀| := by
          rcases hq_r_K.2 with ⟨h1, h2⟩
          rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht_not
          rcases ht_not with hle | hge
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        have hsq_t : r ^ 2 ≤ (q_r.2 - t₀) ^ 2 := by
          simpa [sq, sq_abs] using mul_self_le_mul_self hr_pos.le habs_ge
        linarith [sq_nonneg ‖q_r.1 - x₀‖]
      · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx_ball
        have hsq_x : r ^ 2 ≤ ‖q_r.1 - x₀‖ ^ 2 := by
          simpa [sq] using mul_self_le_mul_self hr_pos.le hx_ball
        linarith [sq_nonneg (q_r.2 - t₀)]
    have hC_mul : u q_max.1 q_max.2 - u x₀ t₀ + 1 ≤ φ q_r.1 q_r.2 := by
      calc u q_max.1 q_max.2 - u x₀ t₀ + 1 = C * r ^ 2 := by dsimp [C]; field_simp [hr_pos.ne']
        _ ≤ C * (‖q_r.1 - x₀‖ ^ 2 + (q_r.2 - t₀) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_ge hC_pos.le
    have hu_le : u q_r.1 q_r.2 ≤ u q_max.1 q_max.2 := hq_max hq_r_K
    have hval₀ : u x₀ t₀ - φ x₀ t₀ = u x₀ t₀ := by simp [φ]
    have hmax₀ : u x₀ t₀ - φ x₀ t₀ ≤ u q_r.1 q_r.2 - φ q_r.1 q_r.2 := hq_r_max hq₀_K
    linarith
  have hloc_max : IsLocalMaxOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2)
      (Set.univ ×ˢ Set.Ico 0 T) q_r := by
    filter_upwards [nhdsWithin_le_nhds
      ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds hq_r_int)] with q hq
    exact hq_r_max (Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self hq)
  exact ⟨q_r, hq_r_K, sub_nonpos.mp (max_le_iff.mp (hu_sub.2 q_r.1 trivial q_r.2
    (hK_sub hq_r_K).2 φ (hφ_cd.contDiffAt.of_le (by simp)) hloc_max)).1⟩

/-- Every continuous viscosity subsolution of the optimal-stopping variational inequality on
`ℝ^d × [0, T)` satisfying `u(·, T) ≤ ψ(·, T)` lies below `ψ` everywhere on `ℝ^d × [0, T]`. -/
theorem le_obstacle_of_isStoppingHJSubsolution (hT : 0 < T)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T))
    (hψ_cont : ContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ Set.Icc 0 T))
    (hu_sub : IsStoppingHJSubsolutionOn A f ℓ ψ «λ» Set.univ (Set.Ico 0 T) u)
    (hu_T : ∀ x, u x T ≤ ψ x T) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, u x t ≤ ψ x t := by
  have h_Ioo : ∀ x₀, ∀ t₀ ∈ Set.Ioo 0 T, u x₀ t₀ ≤ ψ x₀ t₀ := fun x₀ t₀ ht₀ ↦ by
    let r₀ : ℝ := min (t₀ / 2) ((T - t₀) / 2)
    have hr₀_pos : 0 < r₀ := lt_min (half_pos ht₀.1) (half_pos (sub_pos.mpr ht₀.2))
    let r : ℕ → ℝ := fun n ↦ r₀ / ((n : ℝ) + 1)
    have hr_pos : ∀ n, 0 < r n := fun n ↦ div_pos hr₀_pos (by positivity)
    have hr_le : ∀ n, r n ≤ r₀ := fun n ↦
      div_le_self hr₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    choose qs hqs_mem hqs_le using fun n : ℕ ↦
      exists_cylinder_pt_le_obstacle hu_sub x₀ t₀ (hr_pos n)
        (by linarith [hr_le n, min_le_left (t₀ / 2) ((T - t₀) / 2)])
        (by linarith [hr_le n, min_le_right (t₀ / 2) ((T - t₀) / 2)])
    have hr_lim : Tendsto r atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hqs_lim : Tendsto qs atTop (𝓝 (x₀, t₀)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hr_lim.eventually (Iio_mem_nhds hε)] with n hn
      rcases hqs_mem n with ⟨hx_mem, ht_lo, ht_hi⟩
      rw [Prod.dist_eq]
      refine max_lt (lt_of_le_of_lt (Metric.mem_closedBall.mp hx_mem) hn) ?_
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [Set.mem_Iio.mp hn], by linarith [Set.mem_Iio.mp hn]⟩
    have hqs_S : ∀ n, qs n ∈ Set.univ ×ˢ Set.Icc 0 T := fun n ↦ by
      rcases hqs_mem n with ⟨_, ht_lo, ht_hi⟩
      exact ⟨trivial, by linarith [hr_le n, min_le_left (t₀ / 2) ((T - t₀) / 2)],
        by linarith [hr_le n, min_le_right (t₀ / 2) ((T - t₀) / 2)]⟩
    have hqs_within := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqs_lim
      (.of_forall hqs_S)
    have hmem₀ : (x₀, t₀) ∈ Set.univ ×ˢ Set.Icc 0 T := ⟨trivial, Set.Ioo_subset_Icc_self ht₀⟩
    exact le_of_tendsto_of_tendsto ((hu_cont (x₀, t₀) hmem₀).tendsto.comp hqs_within)
      ((hψ_cont (x₀, t₀) hmem₀).tendsto.comp hqs_within) (.of_forall hqs_le)
  intro x t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · let s : ℕ → ℝ := fun n ↦ T / ((n : ℝ) + 2)
    have hs_Ioo : ∀ n, s n ∈ Set.Ioo 0 T := fun n ↦
      ⟨div_pos hT (by positivity), div_lt_self hT (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have hs_within : Tendsto (fun n ↦ (x, s n)) atTop (𝓝[Set.univ ×ˢ Set.Icc 0 T] (x, 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
        (.of_forall fun n ↦ ⟨trivial, Set.Ioo_subset_Icc_self (hs_Ioo n)⟩)
    have hmem₀ : (x, (0 : ℝ)) ∈ Set.univ ×ˢ Set.Icc 0 T := ⟨trivial, le_rfl, hT.le⟩
    exact le_of_tendsto_of_tendsto ((hu_cont (x, 0) hmem₀).tendsto.comp hs_within)
      ((hψ_cont (x, 0) hmem₀).tendsto.comp hs_within) (.of_forall fun n ↦ h_Ioo x (s n) (hs_Ioo n))
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · exact hu_T x
    · exact h_Ioo x t ⟨ht_pos, ht_lt⟩

/-- Every viscosity subsolution of the optimal-stopping variational inequality on `Ω ×ˢ I` is a
viscosity subsolution of the discounted drift Hamilton–Jacobi equation on `Ω ×ˢ I`. -/
theorem isDriftHJSubsolutionOn_of_isStoppingHJSubsolutionOn {Ω : Set (Euc d)} {I : Set ℝ}
    (hu : IsStoppingHJSubsolutionOn A f ℓ ψ «λ» Ω I u) :
    IsDriftHJSubsolutionOn A f ℓ «λ» Ω I u :=
  ⟨hu.1, fun x₀ hx₀ t₀ ht₀ φ hφ hmax ↦ (max_le_iff.mp (hu.2 x₀ hx₀ t₀ ht₀ φ hφ hmax)).2⟩

/-- On the continuation region `continuationSet ψ T u`, any function `u` that is both a stopping
subsolution and a stopping supersolution on `ℝ^d × [0, T)` (with continuous obstacle `ψ`) satisfies
`-\partial_t u + λ u + H(x, t, \nabla_x u) = 0` in the viscosity sense. -/
theorem isSpaceTimeDriftHJSolutionOn_continuationSet
    (hψ_cont : ContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ Set.Ico 0 T))
    (hu_sub : IsStoppingHJSubsolutionOn A f ℓ ψ «λ» Set.univ (Set.Ico 0 T) u)
    (hu_sup : IsStoppingHJSupersolutionOn A f ℓ ψ «λ» Set.univ (Set.Ico 0 T) u) :
    IsSpaceTimeDriftHJSolutionOn A f ℓ «λ» (continuationSet ψ T u) u := by
  have hC_sub : continuationSet ψ T u ⊆ Set.univ ×ˢ Set.Ico 0 T := fun _ hq ↦ hq.1
  have hnhds_eq : ∀ q ∈ continuationSet ψ T u,
      𝓝[continuationSet ψ T u] q = 𝓝[Set.univ ×ˢ Set.Ico 0 T] q := fun q hq ↦ by
    have hdiff_cont : ContinuousWithinAt (fun p : Euc d × ℝ ↦ ψ p.1 p.2 - u p.1 p.2)
        (Set.univ ×ˢ Set.Ico 0 T) q := (hψ_cont q hq.1).sub (hu_sub.1 q hq.1)
    have hmem : continuationSet ψ T u ∈ 𝓝[Set.univ ×ˢ Set.Ico 0 T] q := by
      filter_upwards [self_mem_nhdsWithin,
        hdiff_cont.eventually (Ioi_mem_nhds (sub_pos.mpr hq.2))] with p hp_S hp_lt
      exact ⟨hp_S, sub_pos.mp hp_lt⟩
    rw [← Set.inter_eq_self_of_subset_left hC_sub]
    exact nhdsWithin_inter_of_mem hmem
  refine ⟨hu_sub.1.mono hC_sub, ?_, ?_⟩
  · intro x₀ t₀ hq₀ φ hφ hmax
    rw [IsLocalMaxOn, hnhds_eq (x₀, t₀) hq₀] at hmax
    exact (max_le_iff.mp (hu_sub.2 x₀ trivial t₀ hq₀.1.2 φ hφ hmax)).2
  · intro x₀ t₀ hq₀ φ hφ hmin
    rw [IsLocalMinOn, hnhds_eq (x₀, t₀) hq₀] at hmin
    rcases le_max_iff.mp (hu_sup.2 x₀ trivial t₀ hq₀.1.2 φ hφ hmin) with hobs | hpde
    · linarith [hq₀.2]
    · exact hpde

end StructuralProperties

/-! ### Section 4: Crandall–Ishii–Lions Doubling-of-Variables Comparison and Uniqueness -/

section DoublingComparisonHelpers

private noncomputable def coerciveBump {d : ℕ} (x : Euc d) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

private lemma one_le_coerciveBump {d : ℕ} (x : Euc d) : 1 ≤ coerciveBump x := by
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x‖])

private lemma coerciveBump_pos {d : ℕ} (x : Euc d) : 0 < coerciveBump x :=
  lt_of_lt_of_le one_pos (one_le_coerciveBump x)

private lemma norm_le_coerciveBump {d : ℕ} (x : Euc d) : ‖x‖ ≤ coerciveBump x := by
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)

private lemma contDiff_coerciveBump {d : ℕ} : ContDiff ℝ ⊤ (coerciveBump (d := d)) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    ((contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt).sqrt (by positivity)

private lemma hasGradientAt_coerciveBump {d : ℕ} (x : Euc d) :
    HasGradientAt coerciveBump ((coerciveBump x)⁻¹ • x) x := by
  have hquad : HasGradientAt (fun y : Euc d ↦ 1 + ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    have h0 := TauCeti.hasGradientAt_mul_norm_sq_add (2 : ℝ) 1 x
    rwa [show (fun y : Euc d ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + 1) = fun y ↦ 1 + ‖y‖ ^ 2
      from funext fun _ ↦ by ring] at h0
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * coerciveBump x)) (1 + ‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt (by positivity)
  have hcomp := HasDerivAt.comp_hasGradientAt (g := fun y ↦ 1 + ‖y‖ ^ 2) hsqrt hquad
  have hne : coerciveBump x ≠ 0 := (coerciveBump_pos x).ne'
  rwa [smul_smul, show 1 / (2 * coerciveBump x) * 2 = (coerciveBump x)⁻¹ by field_simp [hne]]
    at hcomp

private lemma norm_inv_coerciveBump_smul_le_one {d : ℕ} (x : Euc d) :
    ‖(coerciveBump x)⁻¹ • x‖ ≤ 1 := by
  have hpos := coerciveBump_pos x
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  exact (inv_mul_le_iff₀ hpos).mpr (by simpa using norm_le_coerciveBump x)

private noncomputable def subTest {d : ℕ} (γ T ε β : ℝ) (yb : Euc d) (sb : ℝ)
    (x : Euc d) (t : ℝ) : ℝ :=
  γ * (T - t) + (‖x - yb‖ ^ 2 + (t - sb) ^ 2) / (2 * ε) + β * coerciveBump x

private noncomputable def supTest {d : ℕ} (ε β : ℝ) (xb : Euc d) (tb : ℝ)
    (y : Euc d) (s : ℝ) : ℝ :=
  -((‖xb - y‖ ^ 2 + (tb - s) ^ 2) / (2 * ε)) - β * coerciveBump y

private lemma contDiff_subTest {d : ℕ} (γ T ε β : ℝ) (yb : Euc d) (sb : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (subTest γ T ε β yb sb)) := by
  change ContDiff ℝ ⊤ (fun q : Euc d × ℝ ↦
    γ * (T - q.2) + (‖q.1 - yb‖ ^ 2 + (q.2 - sb) ^ 2) * (2 * ε)⁻¹ + β * coerciveBump q.1)
  exact ((contDiff_const.mul (contDiff_const.sub contDiff_snd)).add
    ((((contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_const)).add
      ((contDiff_snd.sub contDiff_const).pow 2)).mul contDiff_const)).add
    (contDiff_const.mul (contDiff_coerciveBump.comp contDiff_fst))

private lemma contDiff_supTest {d : ℕ} (ε β : ℝ) (xb : Euc d) (tb : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (supTest ε β xb tb)) := by
  have heq : Function.uncurry (supTest ε β xb tb) = fun q : Euc d × ℝ ↦
      -(‖q.1 - xb‖ ^ 2 + (q.2 - tb) ^ 2) * (2 * ε)⁻¹ - β * coerciveBump q.1 := by
    ext q; simp only [Function.uncurry, supTest, norm_sub_rev xb q.1, div_eq_mul_inv]; ring
  rw [heq]
  exact (((((contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_const)).add
    ((contDiff_snd.sub contDiff_const).pow 2)).neg).mul contDiff_const).sub
    (contDiff_const.mul (contDiff_coerciveBump.comp contDiff_fst))

private lemma deriv_subTest {d : ℕ} {γ T ε β : ℝ} (hε : 0 < ε) (yb x : Euc d) (sb t₀ : ℝ) :
    deriv (fun t ↦ subTest γ T ε β yb sb x t) t₀ = -γ + (t₀ - sb) / ε := by
  have h1 : HasDerivAt (fun t : ℝ ↦ γ * (T - t)) (γ * (0 - 1)) t₀ :=
    ((hasDerivAt_const t₀ T).sub (hasDerivAt_id t₀)).const_mul γ
  have h2 : HasDerivAt (fun t : ℝ ↦ (‖x - yb‖ ^ 2 + (t - sb) ^ 2) * (2 * ε)⁻¹)
      (((2 : ℕ) * (t₀ - sb) ^ (2 - 1) * 1) * (2 * ε)⁻¹) t₀ :=
    ((((hasDerivAt_id t₀).sub_const sb).pow 2).const_add (‖x - yb‖ ^ 2)).mul_const (2 * ε)⁻¹
  have htot : HasDerivAt (fun t ↦ subTest γ T ε β yb sb x t)
      (γ * (0 - 1) + ((2 : ℕ) * (t₀ - sb) ^ (2 - 1) * 1) * (2 * ε)⁻¹) t₀ := by
    simpa only [subTest, Pi.add_apply, div_eq_mul_inv] using
      (h1.add h2).add_const (β * coerciveBump x)
  rw [htot.deriv]; field_simp [hε.ne']; ring

private lemma deriv_supTest {d : ℕ} {ε β : ℝ} (hε : 0 < ε) (xb y : Euc d) (tb s₀ : ℝ) :
    deriv (fun s ↦ supTest ε β xb tb y s) s₀ = (tb - s₀) / ε := by
  have heq : (fun s ↦ supTest ε β xb tb y s) =
      fun s ↦ (‖xb - y‖ ^ 2 + (s - tb) ^ 2) * (-(2 * ε)⁻¹) - β * coerciveBump y := by
    ext s; simp only [supTest, div_eq_mul_inv]; ring
  have htot : HasDerivAt
      (fun s ↦ (‖xb - y‖ ^ 2 + (s - tb) ^ 2) * (-(2 * ε)⁻¹) - β * coerciveBump y)
      (((2 : ℕ) * (s₀ - tb) ^ (2 - 1) * 1) * (-(2 * ε)⁻¹)) s₀ := by
    simpa only [id_eq, Pi.pow_apply] using ((((((hasDerivAt_id s₀).sub_const tb).pow 2).const_add
      (‖xb - y‖ ^ 2)).mul_const (-(2 * ε)⁻¹)).sub_const (β * coerciveBump y))
  rw [heq, htot.deriv]; field_simp [hε.ne']; ring

private lemma gradient_subTest {d : ℕ} {γ T ε β : ℝ} (hε : 0 < ε) (yb x₀ : Euc d) (sb t : ℝ) :
    gradient (fun x ↦ subTest γ T ε β yb sb x t) x₀ =
      ε⁻¹ • (x₀ - yb) + (β * (coerciveBump x₀)⁻¹) • x₀ := by
  let g₁ : Euc d → ℝ := fun y ↦ γ * (T - t) + (‖y - yb‖ ^ 2 + (t - sb) ^ 2) * (2 * ε)⁻¹
  let g₂ : Euc d → ℝ := fun y ↦ β * coerciveBump y
  have haff₁ : HasDerivAt (fun r : ℝ ↦ γ * (T - t) + (r + (t - sb) ^ 2) * (2 * ε)⁻¹)
      ((2 * ε)⁻¹) (‖x₀ - yb‖ ^ 2) := by
    simpa using (((hasDerivAt_id (‖x₀ - yb‖ ^ 2)).add_const ((t - sb) ^ 2)).mul_const
      (2 * ε)⁻¹).const_add (γ * (T - t))
  have hg₁ : HasGradientAt g₁ ((2 * ε)⁻¹ • ((2 : ℝ) • (x₀ - yb))) x₀ :=
    HasDerivAt.comp_hasGradientAt (g := fun y ↦ ‖y - yb‖ ^ 2) haff₁
      (TauCeti.hasGradientAt_norm_sq_sub yb x₀)
  have hg₂ : HasGradientAt g₂ ((β * 1) • ((coerciveBump x₀)⁻¹ • x₀)) x₀ :=
    HasDerivAt.comp_hasGradientAt (g := coerciveBump)
      ((hasDerivAt_id (coerciveBump x₀)).const_mul β) (hasGradientAt_coerciveBump x₀)
  have heq : (fun x ↦ subTest γ T ε β yb sb x t) = g₁ + g₂ := by
    ext y; simp [subTest, g₁, g₂, div_eq_mul_inv]
  rw [heq, TauCeti.gradient_add hg₁.differentiableAt hg₂.differentiableAt,
    hg₁.gradient, hg₂.gradient, smul_smul, smul_smul]
  congr 1
  · congr 1; field_simp [hε.ne']
  · ring_nf

private lemma gradient_supTest {d : ℕ} {ε β : ℝ} (hε : 0 < ε) (xb y₀ : Euc d) (tb s : ℝ) :
    gradient (fun y ↦ supTest ε β xb tb y s) y₀ =
      ε⁻¹ • (xb - y₀) - (β * (coerciveBump y₀)⁻¹) • y₀ := by
  let g₁ : Euc d → ℝ := fun y ↦ (‖y - xb‖ ^ 2 + (tb - s) ^ 2) * (-(2 * ε)⁻¹)
  let g₂ : Euc d → ℝ := fun y ↦ (-β) * coerciveBump y
  have haff₁ : HasDerivAt (fun r : ℝ ↦ (r + (tb - s) ^ 2) * (-(2 * ε)⁻¹))
      (-(2 * ε)⁻¹) (‖y₀ - xb‖ ^ 2) := by
    simpa using ((hasDerivAt_id (‖y₀ - xb‖ ^ 2)).add_const ((tb - s) ^ 2)).mul_const (-(2 * ε)⁻¹)
  have hg₁ : HasGradientAt g₁ ((-(2 * ε)⁻¹) • ((2 : ℝ) • (y₀ - xb))) y₀ :=
    HasDerivAt.comp_hasGradientAt (g := fun y ↦ ‖y - xb‖ ^ 2) haff₁
      (TauCeti.hasGradientAt_norm_sq_sub xb y₀)
  have hg₂ : HasGradientAt g₂ (((-β) * 1) • ((coerciveBump y₀)⁻¹ • y₀)) y₀ :=
    HasDerivAt.comp_hasGradientAt (g := coerciveBump)
      ((hasDerivAt_id (coerciveBump y₀)).const_mul (-β)) (hasGradientAt_coerciveBump y₀)
  have heq : (fun y ↦ supTest ε β xb tb y s) = g₁ + g₂ := by
    ext y; simp only [supTest, g₁, g₂, Pi.add_apply, norm_sub_rev xb y, div_eq_mul_inv]; ring
  rw [heq, TauCeti.gradient_add hg₁.differentiableAt hg₂.differentiableAt,
    hg₁.gradient, hg₂.gradient, smul_smul, smul_smul]
  have hterm₁ : (-(2 * ε)⁻¹ * 2) • (y₀ - xb) = ε⁻¹ • (xb - y₀) := by
    rw [show -(2 * ε)⁻¹ * 2 = -ε⁻¹ by field_simp [hε.ne'], neg_smul, ← smul_neg, neg_sub]
  have hterm₂ : (-β * 1 * (coerciveBump y₀)⁻¹) • y₀ = -((β * (coerciveBump y₀)⁻¹) • y₀) := by
    rw [mul_one, neg_mul, neg_smul]
  rw [hterm₁, hterm₂, ← sub_eq_add_neg]

private lemma norm_scaled_coerciveBump_le {d : ℕ} {M β : ℝ} (hβ : 0 < β) (hM : 0 < M)
    {w z : Euc d} (hw : ‖w‖ ≤ M) : inner ℝ w ((β * (coerciveBump z)⁻¹) • z) ≤ M * β := by
  calc inner ℝ w ((β * (coerciveBump z)⁻¹) • z)
      ≤ ‖w‖ * ‖β • ((coerciveBump z)⁻¹ • z)‖ := by rw [← smul_smul]; exact real_inner_le_norm _ _
    _ = ‖w‖ * (β * ‖(coerciveBump z)⁻¹ • z‖) := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
    _ ≤ M * (β * 1) := mul_le_mul hw
        (mul_le_mul_of_nonneg_left (norm_inv_coerciveBump_smul_le_one z) hβ.le)
        (by positivity) hM.le
    _ = M * β := by ring

private lemma hamiltonian_diff_integrand_le {d m : ℕ} {f : Euc d → Euc m → Euc d}
    {xb yb : Euc d} {a : Euc m} {ε β M L : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hM : 0 < M)
    (hf_x : ‖f xb a‖ ≤ M) (hf_y : ‖f yb a‖ ≤ M) (hf_lip : ‖f xb a - f yb a‖ ≤ L * ‖xb - yb‖) :
    inner ℝ (f xb a) (ε⁻¹ • (xb - yb) + (β * (coerciveBump xb)⁻¹) • xb) -
      inner ℝ (f yb a) (ε⁻¹ • (xb - yb) - (β * (coerciveBump yb)⁻¹) • yb) ≤
      L * (‖xb - yb‖ ^ 2 / ε) + 2 * M * β := by
  have hexp : inner ℝ (f xb a) (ε⁻¹ • (xb - yb) + (β * (coerciveBump xb)⁻¹) • xb) -
        inner ℝ (f yb a) (ε⁻¹ • (xb - yb) - (β * (coerciveBump yb)⁻¹) • yb) =
      inner ℝ (f xb a - f yb a) (ε⁻¹ • (xb - yb)) +
        inner ℝ (f xb a) ((β * (coerciveBump xb)⁻¹) • xb) +
        inner ℝ (f yb a) ((β * (coerciveBump yb)⁻¹) • yb) := by
    rw [inner_add_right, inner_sub_right, inner_sub_left]; ring
  have hb₁ : inner ℝ (f xb a - f yb a) (ε⁻¹ • (xb - yb)) ≤ L * (‖xb - yb‖ ^ 2 / ε) := by
    calc inner ℝ (f xb a - f yb a) (ε⁻¹ • (xb - yb))
        ≤ ‖f xb a - f yb a‖ * ‖ε⁻¹ • (xb - yb)‖ := real_inner_le_norm _ _
      _ = ‖f xb a - f yb a‖ * (ε⁻¹ * ‖xb - yb‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
      _ ≤ (L * ‖xb - yb‖) * (ε⁻¹ * ‖xb - yb‖) :=
          mul_le_mul_of_nonneg_right hf_lip (mul_nonneg (inv_nonneg.mpr hε.le) (norm_nonneg _))
      _ = L * (‖xb - yb‖ ^ 2 / ε) := by rw [div_eq_mul_inv]; ring
  linarith [norm_scaled_coerciveBump_le hβ hM (z := xb) hf_x,
    norm_scaled_coerciveBump_le hβ hM (z := yb) hf_y]

private lemma exists_pos_norm_le_of_isBounded {E : Type*} [NormedAddCommGroup E] {s : Set E}
    (hs : Bornology.IsBounded s) : ∃ C > 0, ∀ z ∈ s, ‖z‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp hs
  exact ⟨max C₀ 1, lt_of_lt_of_le one_pos (le_max_right C₀ 1),
    fun z hz ↦ (hC₀ z hz).trans (le_max_left C₀ 1)⟩

private lemma tendsto_sub_zero_of_uniformContinuousOn {α : Type*} [PseudoMetricSpace α]
    {S : Set α} {g : α → ℝ} {ps qs : ℕ → α} (hg : UniformContinuousOn g S)
    (hps : ∀ n, ps n ∈ S) (hqs : ∀ n, qs n ∈ S)
    (hdist : Tendsto (fun n ↦ dist (ps n) (qs n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ g (ps n) - g (qs n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hg ε hε
  filter_upwards [hdist.eventually (Iio_mem_nhds hδ_pos)] with n hn
  simpa [Real.dist_eq] using hδ (ps n) (hps n) (qs n) (hqs n) hn

private lemma uniformContinuousOn_time_tilt {d : ℕ} {u : Euc d → ℝ → ℝ} {T γ : ℝ} (hγ_pos : 0 < γ)
    (hu_uc : UniformContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T)) :
    UniformContinuousOn (Function.uncurry fun x t ↦ u x t - γ * (T - t))
      (Set.univ ×ˢ Set.Icc 0 T) := by
  rw [Metric.uniformContinuousOn_iff]
  intro δ hδ
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hu_uc (δ / 2) (half_pos hδ)
  refine ⟨min δ₁ (δ / (2 * γ)), lt_min hδ₁_pos (div_pos hδ (by positivity)),
    fun p hp q hq hpq ↦ ?_⟩
  have hu_d : |u p.1 p.2 - u q.1 q.2| < δ / 2 := by
    simpa [Real.dist_eq, Function.uncurry] using hδ₁ p hp q hq (hpq.trans_le (min_le_left _ _))
  have ht_d : |p.2 - q.2| < δ / (2 * γ) := by
    have hlt := hpq.trans_le (min_le_right _ _)
    rw [Prod.dist_eq] at hlt
    simpa [Real.dist_eq] using (le_max_right _ _).trans_lt hlt
  have hγt_d : |γ * (T - p.2) - γ * (T - q.2)| < δ / 2 := by
    rw [show γ * (T - p.2) - γ * (T - q.2) = -(γ * (p.2 - q.2)) by ring, abs_neg,
      abs_mul, abs_of_pos hγ_pos]
    calc γ * |p.2 - q.2| < γ * (δ / (2 * γ)) := mul_lt_mul_of_pos_left ht_d hγ_pos
      _ = δ / 2 := by field_simp [hγ_pos.ne']
  rw [Real.dist_eq, Function.uncurry, Function.uncurry, abs_lt]
  rw [abs_lt] at hu_d hγt_d
  exact ⟨by linarith, by linarith⟩

private noncomputable def doublingObj {d : ℕ} (u_tilde v : Euc d → ℝ → ℝ) (ε β : ℝ)
    (r : (Euc d × ℝ) × (Euc d × ℝ)) : ℝ :=
  u_tilde r.1.1 r.1.2 - v r.2.1 r.2.2 - (‖r.1.1 - r.2.1‖ ^ 2 + (r.1.2 - r.2.2) ^ 2) / (2 * ε) -
    β * (coerciveBump r.1.1 + coerciveBump r.2.1)

private lemma exists_global_doubling_max {d : ℕ} {u_tilde v : Euc d → ℝ → ℝ}
    {x_star : Euc d} {t_star T C_up η β ε R : ℝ}
    (ht_star : t_star ∈ Set.Icc 0 T) (hη_pos : 0 < η) (hβ_pos : 0 < β) (hε_pos : 0 < ε)
    (hR₁ : ‖x_star‖ ≤ R) (hR₂ : (C_up + 1) / β ≤ R)
    (hu_c : ContinuousOn (Function.uncurry u_tilde) (Set.univ ×ˢ Set.Icc 0 T))
    (hv_c : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hpair_up : ∀ p ∈ Set.univ ×ˢ Set.Icc 0 T, ∀ q ∈ Set.univ ×ˢ Set.Icc 0 T,
      u_tilde p.1 p.2 - v q.1 q.2 ≤ C_up)
    (hstar_gap : η / 2 ≤ u_tilde x_star t_star - v x_star t_star)
    (hβ_star : 2 * β * coerciveBump x_star ≤ η / 4) :
    ∃ r₀ ∈ (Metric.closedBall (0 : Euc d) R ×ˢ Set.Icc 0 T) ×ˢ
        (Metric.closedBall (0 : Euc d) R ×ˢ Set.Icc 0 T),
      η / 4 ≤ doublingObj u_tilde v ε β r₀ ∧
      ∀ r ∈ (Set.univ ×ˢ Set.Icc 0 T) ×ˢ (Set.univ ×ˢ Set.Icc 0 T),
        doublingObj u_tilde v ε β r ≤ doublingObj u_tilde v ε β r₀ := by
  let S : Set (Euc d × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  let K : Set (Euc d × ℝ) := Metric.closedBall 0 R ×ˢ Set.Icc 0 T
  have hK_sub : K ⊆ S := Set.prod_mono (Set.subset_univ _) Subset.rfl
  have hKK_comp : IsCompact (K ×ˢ K) :=
    ((isCompact_closedBall 0 R).prod isCompact_Icc).prod
      ((isCompact_closedBall 0 R).prod isCompact_Icc)
  have hstar_K : (x_star, t_star) ∈ K :=
    ⟨Metric.mem_closedBall.mpr (by rwa [dist_zero_right]), ht_star⟩
  have hΦ_cont : ContinuousOn (doublingObj u_tilde v ε β) (S ×ˢ S) := by
    have h1 := hu_c.comp continuous_fst.continuousOn (s := S ×ˢ S) fun _ hr ↦ hr.1
    have h2 := hv_c.comp continuous_snd.continuousOn (s := S ×ˢ S) fun _ hr ↦ hr.2
    have hpen₁ : Continuous (fun r : (Euc d × ℝ) × (Euc d × ℝ) ↦
        (‖r.1.1 - r.2.1‖ ^ 2 + (r.1.2 - r.2.2) ^ 2) / (2 * ε)) :=
      ((((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).norm.pow
        2).add (((continuous_snd.comp continuous_fst).sub
          (continuous_snd.comp continuous_snd)).pow 2)).div_const (2 * ε)
    have hpen₂ : Continuous (fun r : (Euc d × ℝ) × (Euc d × ℝ) ↦
        β * (coerciveBump r.1.1 + coerciveBump r.2.1)) :=
      continuous_const.mul
        ((contDiff_coerciveBump.continuous.comp (continuous_fst.comp continuous_fst)).add
          (contDiff_coerciveBump.continuous.comp (continuous_fst.comp continuous_snd)))
    exact ((h1.sub h2).sub hpen₁.continuousOn).sub hpen₂.continuousOn
  obtain ⟨r₀, hr₀_K, hr₀_max⟩ := hKK_comp.exists_isMaxOn
    ⟨((x_star, t_star), (x_star, t_star)), ⟨hstar_K, hstar_K⟩⟩
    (hΦ_cont.mono (Set.prod_mono hK_sub hK_sub))
  have hstar_Φ : η / 4 ≤ doublingObj u_tilde v ε β r₀ := by
    have hle_star : doublingObj u_tilde v ε β ((x_star, t_star), (x_star, t_star)) ≤
        doublingObj u_tilde v ε β r₀ := hr₀_max ⟨hstar_K, hstar_K⟩
    have h0 : doublingObj u_tilde v ε β ((x_star, t_star), (x_star, t_star)) =
        u_tilde x_star t_star - v x_star t_star - 2 * β * coerciveBump x_star := by
      simp only [doublingObj, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, zero_div, sub_zero]; ring
    rw [h0] at hle_star; linarith
  refine ⟨r₀, hr₀_K, hstar_Φ, fun r hr ↦ ?_⟩
  by_cases hr_K : r ∈ K ×ˢ K
  · exact hr₀_max hr_K
  · have hnorm_gt : R < ‖r.1.1‖ ∨ R < ‖r.2.1‖ := by
      by_contra hle; push Not at hle
      exact hr_K ⟨⟨by simpa [Metric.mem_closedBall] using hle.1, hr.1.2⟩,
        ⟨by simpa [Metric.mem_closedBall] using hle.2, hr.2.2⟩⟩
    have hsum_gt : R < coerciveBump r.1.1 + coerciveBump r.2.1 := by
      rcases hnorm_gt with h1 | h2
      · linarith [norm_le_coerciveBump r.1.1, coerciveBump_pos r.2.1]
      · linarith [norm_le_coerciveBump r.2.1, coerciveBump_pos r.1.1]
    have hβ_pen : C_up + 1 < β * (coerciveBump r.1.1 + coerciveBump r.2.1) := by
      have hstrict := mul_lt_mul_of_pos_left (lt_of_le_of_lt hR₂ hsum_gt) hβ_pos
      have hcancel : β * ((C_up + 1) / β) = C_up + 1 := by field_simp [hβ_pos.ne']
      linarith
    have hquad_nn : 0 ≤ (‖r.1.1 - r.2.1‖ ^ 2 + (r.1.2 - r.2.2) ^ 2) / (2 * ε) :=
      div_nonneg (by positivity) (by positivity)
    have hΦ_neg : doublingObj u_tilde v ε β r < 0 := by
      dsimp [doublingObj]; linarith [hpair_up r.1 hr.1 r.2 hr.2]
    linarith [hη_pos]

private lemma exists_doubling_maximizers {d : ℕ} {u_tilde v : Euc d → ℝ → ℝ}
    {x_star : Euc d} {t_star T C_up η β : ℝ}
    (ht_star : t_star ∈ Set.Icc 0 T) (hη_pos : 0 < η) (hβ_pos : 0 < β)
    (hu_tilde_uc : UniformContinuousOn (Function.uncurry u_tilde) (Set.univ ×ˢ Set.Icc 0 T))
    (hv_uc : UniformContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hpair_up : ∀ p ∈ Set.univ ×ˢ Set.Icc 0 T, ∀ q ∈ Set.univ ×ˢ Set.Icc 0 T,
      u_tilde p.1 p.2 - v q.1 q.2 ≤ C_up)
    (hstar_gap : η / 2 ≤ u_tilde x_star t_star - v x_star t_star)
    (hβ_star : 2 * β * coerciveBump x_star ≤ η / 4) :
    ∃ (R : ℝ) (ps qs : ℕ → Euc d × ℝ),
      (∀ n, ps n ∈ Metric.closedBall 0 R ×ˢ Set.Icc 0 T) ∧
      (∀ n, qs n ∈ Metric.closedBall 0 R ×ˢ Set.Icc 0 T) ∧
      (∀ n : ℕ, ∀ r ∈ (Set.univ ×ˢ Set.Icc 0 T) ×ˢ (Set.univ ×ˢ Set.Icc 0 T),
        doublingObj u_tilde v (1 / ((n : ℝ) + 1)) β r ≤
          doublingObj u_tilde v (1 / ((n : ℝ) + 1)) β (ps n, qs n)) ∧
      (∀ n, η / 4 ≤ u_tilde (ps n).1 (ps n).2 - v (qs n).1 (qs n).2) ∧
      Tendsto (fun n ↦ dist (ps n) (qs n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (‖(ps n).1 - (qs n).1‖ ^ 2 + ((ps n).2 - (qs n).2) ^ 2) /
        (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  let S : Set (Euc d × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  let R : ℝ := max ‖x_star‖ ((C_up + 1) / β)
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  choose rs hrs_K hstar_Φ hrs_max_S using fun n : ℕ ↦ exists_global_doubling_max
    ht_star hη_pos hβ_pos (hε_pos n) (le_max_left _ _) (le_max_right _ _)
    hu_tilde_uc.continuousOn hv_uc.continuousOn hpair_up hstar_gap hβ_star
  let ps : ℕ → Euc d × ℝ := fun n ↦ (rs n).1
  let qs : ℕ → Euc d × ℝ := fun n ↦ (rs n).2
  have hps_S : ∀ n, ps n ∈ S := fun n ↦ ⟨trivial, (hrs_K n).1.2⟩
  have hqs_S : ∀ n, qs n ∈ S := fun n ↦ ⟨trivial, (hrs_K n).2.2⟩
  let D : ℕ → ℝ := fun n ↦ ‖(ps n).1 - (qs n).1‖ ^ 2 + ((ps n).2 - (qs n).2) ^ 2
  have hD_nonneg : ∀ n, 0 ≤ D n := fun n ↦ by positivity
  have hgap : ∀ n, η / 4 ≤ u_tilde (ps n).1 (ps n).2 - v (qs n).1 (qs n).2 := fun n ↦ by
    have hmax_star := hstar_Φ n
    have hpen_nn : 0 ≤ D n / (2 * ε n) := div_nonneg (hD_nonneg n) (by positivity [hε_pos n])
    have hcoer_nn : 0 ≤ β * (coerciveBump (ps n).1 + coerciveBump (qs n).1) :=
      mul_nonneg hβ_pos.le (add_nonneg (coerciveBump_pos _).le (coerciveBump_pos _).le)
    dsimp [doublingObj, ps, qs, D] at hmax_star; linarith
  have hD_lim : Tendsto D atTop (𝓝 0) := by
    have hε_lim : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hε_lim.const_mul (2 * C_up)) hD_nonneg fun n ↦ ?_
    have hmax_star := hstar_Φ n
    have hcoer_nn : 0 ≤ β * (coerciveBump (ps n).1 + coerciveBump (qs n).1) :=
      mul_nonneg hβ_pos.le (add_nonneg (coerciveBump_pos _).le (coerciveBump_pos _).le)
    have hdiv_le : D n / (2 * ε n) ≤ C_up := by
      dsimp [doublingObj, ps, qs, D] at hmax_star
      linarith [hpair_up (ps n) (hps_S n) (qs n) (hqs_S n)]
    linarith [(div_le_iff₀ (by positivity [hε_pos n] : 0 < 2 * ε n)).mp hdiv_le]
  have hdist_x_lim : Tendsto (fun n ↦ ‖(ps n).1 - (qs n).1‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hD_lim.sqrt) (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((ps n).2 - (qs n).2)])
  have hdist_t_lim : Tendsto (fun n ↦ |(ps n).2 - (qs n).2|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hD_lim.sqrt) (fun _ ↦ abs_nonneg _) fun n ↦ ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(ps n).1 - (qs n).1‖])
  have hdist_pq_lim : Tendsto (fun n ↦ dist (ps n) (qs n)) atTop (𝓝 0) := by
    have heq : (fun n ↦ dist (ps n) (qs n)) =
        fun n ↦ max ‖(ps n).1 - (qs n).1‖ |(ps n).2 - (qs n).2| := by
      ext n; rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq]
    rw [heq]; simpa using hdist_x_lim.max hdist_t_lim
  have hD_div_ε_lim : Tendsto (fun n ↦ D n / ε n) atTop (𝓝 0) := by
    have hcoer_diff_lim := tendsto_sub_zero_of_uniformContinuousOn
      ((isCompact_closedBall 0 R).uniformContinuousOn_of_continuous
        contDiff_coerciveBump.continuous.continuousOn)
      (fun n ↦ (hrs_K n).2.1) (fun n ↦ (hrs_K n).1.1)
      (by simpa [dist_comm, dist_eq_norm] using hdist_x_lim)
    have hu_diff_lim := tendsto_sub_zero_of_uniformContinuousOn hu_tilde_uc hps_S hqs_S hdist_pq_lim
    have hhalf_lim : Tendsto (fun n ↦ D n / (2 * ε n)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hu_diff_lim.add (hcoer_diff_lim.const_mul β))
        (fun n ↦ div_nonneg (hD_nonneg n) (by positivity [hε_pos n])) fun n ↦ ?_
      have hcmp := hrs_max_S n (qs n, qs n) ⟨hqs_S n, hqs_S n⟩
      have h0 : doublingObj u_tilde v (ε n) β (qs n, qs n) =
          u_tilde (qs n).1 (qs n).2 - v (qs n).1 (qs n).2 - 2 * β * coerciveBump (qs n).1 := by
        simp only [doublingObj, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, zero_div, sub_zero]; ring
      rw [h0] at hcmp
      dsimp [doublingObj, Function.uncurry, ps, qs, D] at hcmp ⊢; linarith
    have heq : (fun n ↦ D n / ε n) = fun n ↦ 2 * (D n / (2 * ε n)) := by
      ext n; field_simp [(hε_pos n).ne']
    rw [heq]; simpa using hhalf_lim.const_mul 2
  exact ⟨R, ps, qs, fun n ↦ (hrs_K n).1, fun n ↦ (hrs_K n).2, hrs_max_S, hgap,
    hdist_pq_lim, hD_div_ε_lim⟩

end DoublingComparisonHelpers

section DoublingComparison

variable {d m : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
  {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
  {ψ u v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {T «λ» : ℝ}

/-- **Crandall–Ishii–Lions doubling-of-variables comparison principle** for bounded uniformly
continuous viscosity subsolutions and supersolutions of the finite-horizon optimal-stopping
Hamilton–Jacobi variational inequality on `ℝ^d × [0, T]`. -/
theorem le_of_isStoppingHJSubsolution_isStoppingHJSupersolution
    (hT : 0 < T) (hlam : 0 ≤ «λ») (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hψ_uc : UniformContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ Set.Icc 0 T))
    (hu_bdd : Bornology.IsBounded (Function.uncurry u '' (Set.univ ×ˢ Set.Icc 0 T)))
    (hu_uc : UniformContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T))
    (hv_bdd : Bornology.IsBounded (Function.uncurry v '' (Set.univ ×ˢ Set.Icc 0 T)))
    (hv_uc : UniformContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hu_sub : IsStoppingHJSubsolutionOn A f ℓ ψ «λ» Set.univ (Set.Ico 0 T) u)
    (hv_sup : IsStoppingHJSupersolutionOn A f ℓ ψ «λ» Set.univ (Set.Ico 0 T) v)
    (hu_T : ∀ x, u x T ≤ ψ x T) (hv_T : ∀ x, ψ x T ≤ v x T) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, u x t ≤ v x t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x_star, t_star, ht_star, hlt_star⟩ := hnot
  let S : Set (Euc d × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  have hu_le_ψ := le_obstacle_of_isStoppingHJSubsolution hT hu_uc.continuousOn hψ_uc.continuousOn
    hu_sub hu_T
  obtain ⟨M, hM_pos, hM_f⟩ := exists_pos_norm_le_of_isBounded hf_bdd
  obtain ⟨Bu, _, hBu⟩ := exists_pos_norm_le_of_isBounded hu_bdd
  obtain ⟨Bv, _, hBv⟩ := exists_pos_norm_le_of_isBounded hv_bdd
  obtain ⟨L, hL_pos, hL_lip⟩ := hf_lip
  let B : ℝ := max Bu Bv
  let η : ℝ := u x_star t_star - v x_star t_star
  have hη_pos : 0 < η := sub_pos.mpr hlt_star
  let γ : ℝ := η / (2 * T)
  have hγ_pos : 0 < γ := div_pos hη_pos (by positivity)
  let u_tilde : Euc d → ℝ → ℝ := fun x t ↦ u x t - γ * (T - t)
  have hu_tilde_le_u : ∀ q ∈ S, u_tilde q.1 q.2 ≤ u q.1 q.2 := fun q hq ↦ by
    dsimp [u_tilde]; linarith [mul_nonneg hγ_pos.le (sub_nonneg.mpr hq.2.2)]
  have hpair_up : ∀ p ∈ S, ∀ q ∈ S, u_tilde p.1 p.2 - v q.1 q.2 ≤ 2 * B + η / 2 :=
    fun p hp q hq ↦ by
      have hu_b : u p.1 p.2 ≤ B :=
        (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hBu _ ⟨p, hp, rfl⟩).trans (le_max_left _ _))
      have hv_b : -B ≤ v q.1 q.2 := neg_le_of_abs_le
        ((Real.norm_eq_abs _ ▸ hBv _ ⟨q, hq, rfl⟩).trans (le_max_right _ _))
      dsimp [u_tilde]; linarith [mul_nonneg hγ_pos.le (sub_nonneg.mpr hp.2.2)]
  have hstar_gap : η / 2 ≤ u_tilde x_star t_star - v x_star t_star := by
    have hγT : γ * (T - t_star) ≤ η / 2 := by
      calc γ * (T - t_star) ≤ γ * T := mul_le_mul_of_nonneg_left (by linarith [ht_star.1]) hγ_pos.le
        _ = η / 2 := by dsimp [γ]; field_simp [hT.ne']
    dsimp [u_tilde, η]; linarith
  let β : ℝ := min (η / (8 * coerciveBump x_star)) (γ / (8 * M))
  have hβ_pos : 0 < β :=
    lt_min (div_pos hη_pos (mul_pos (by positivity) (coerciveBump_pos x_star)))
      (div_pos hγ_pos (by positivity))
  have hβ_star : 2 * β * coerciveBump x_star ≤ η / 4 := by
    have hc_pos := coerciveBump_pos x_star
    calc 2 * β * coerciveBump x_star
        ≤ 2 * (η / (8 * coerciveBump x_star)) * coerciveBump x_star :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)
            hc_pos.le
      _ = η / 4 := by field_simp [hc_pos.ne']; ring
  have hβ_M : 2 * M * β ≤ γ / 4 := by
    calc 2 * M * β ≤ 2 * M * (γ / (8 * M)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = γ / 4 := by field_simp [hM_pos.ne']; ring
  obtain ⟨R, ps, qs, hps_K, hqs_K, hrs_max_S, htilde_gap, hdist_pq_lim, hD_div_ε_lim⟩ :=
    exists_doubling_maximizers ht_star hη_pos hβ_pos (uniformContinuousOn_time_tilt hγ_pos hu_uc)
      hv_uc hpair_up hstar_gap hβ_star
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hps_S : ∀ n, ps n ∈ S := fun n ↦ ⟨trivial, (hps_K n).2⟩
  have hqs_S : ∀ n, qs n ∈ S := fun n ↦ ⟨trivial, (hqs_K n).2⟩
  have huv_gap : ∀ n, η / 4 ≤ u (ps n).1 (ps n).2 - v (qs n).1 (qs n).2 := fun n ↦ by
    linarith [htilde_gap n, hu_tilde_le_u (ps n) (hps_S n)]
  have hℓ_uc : UniformContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Metric.closedBall 0 R ×ˢ A ×ˢ Set.Icc 0 T) :=
    ((isCompact_closedBall 0 R).prod (hA_comp.prod isCompact_Icc)).uniformContinuousOn_of_continuous
      (hℓ_cont.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl))
  obtain ⟨δ_ℓ, hδ_ℓ_pos, hδ_ℓ⟩ :=
    Metric.uniformContinuousOn_iff.mp hℓ_uc (γ / 4) (by positivity)
  have hev_u := (tendsto_sub_zero_of_uniformContinuousOn hu_uc hps_S hqs_S hdist_pq_lim).eventually
    (Iio_mem_nhds (by positivity : 0 < η / 4))
  have hev_v := (tendsto_sub_zero_of_uniformContinuousOn hv_uc hps_S hqs_S hdist_pq_lim).eventually
    (Iio_mem_nhds (by positivity : 0 < η / 4))
  have hev_ψ := (tendsto_sub_zero_of_uniformContinuousOn hψ_uc hps_S hqs_S hdist_pq_lim).eventually
    (Iio_mem_nhds (by positivity : 0 < η / 4))
  have hev_Dε : ∀ᶠ n : ℕ in atTop, L * ((‖(ps n).1 - (qs n).1‖ ^ 2 +
      ((ps n).2 - (qs n).2) ^ 2) / ε n) < γ / 4 := by
    have hL0 : Tendsto (fun n : ℕ ↦ L * ((‖(ps n).1 - (qs n).1‖ ^ 2 +
        ((ps n).2 - (qs n).2) ^ 2) / ε n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hD_div_ε_lim.const_mul L
    exact hL0.eventually (Iio_mem_nhds (by positivity : 0 < γ / 4))
  obtain ⟨n, hn_u, hn_v, hn_ψ, hn_δ, hn_Dε⟩ :=
    (hev_u.and (hev_v.and (hev_ψ.and ((hdist_pq_lim.eventually
      (Iio_mem_nhds hδ_ℓ_pos)).and hev_Dε)))).exists
  have htp_Ico : (ps n).2 ∈ Set.Ico 0 T := ⟨(hps_S n).2.1, by
    rcases eq_or_lt_of_le (hps_S n).2.2 with htp_eq | hlt
    · have : u (ps n).1 (ps n).2 ≤ v (ps n).1 (ps n).2 := by
        rw [htp_eq]; exact (hu_T _).trans (hv_T _)
      have hn_v' : v (ps n).1 (ps n).2 - v (qs n).1 (qs n).2 < η / 4 := hn_v
      linarith [huv_gap n]
    · exact hlt⟩
  have htq_Ico : (qs n).2 ∈ Set.Ico 0 T := ⟨(hqs_S n).2.1, by
    rcases eq_or_lt_of_le (hqs_S n).2.2 with htq_eq | hlt
    · have : u (qs n).1 (qs n).2 ≤ v (qs n).1 (qs n).2 := by
        rw [htq_eq]; exact (hu_T _).trans (hv_T _)
      have hn_u' : u (ps n).1 (ps n).2 - u (qs n).1 (qs n).2 < η / 4 := hn_u
      linarith [huv_gap n]
    · exact hlt⟩
  let φ₁ := subTest γ T (ε n) β (qs n).1 (qs n).2
  let φ₂ := supTest (ε n) β (ps n).1 (ps n).2
  have hmax_u : IsLocalMaxOn (fun p : Euc d × ℝ ↦ u p.1 p.2 - φ₁ p.1 p.2)
      (Set.univ ×ˢ Set.Ico 0 T) (ps n) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hcmp := hrs_max_S n (p, qs n) ⟨⟨trivial, Set.Ico_subset_Icc_self hp.2⟩, hqs_S n⟩
    dsimp [doublingObj, φ₁, subTest, u_tilde] at hcmp ⊢; linarith
  have hmin_v : IsLocalMinOn (fun q : Euc d × ℝ ↦ v q.1 q.2 - φ₂ q.1 q.2)
      (Set.univ ×ˢ Set.Ico 0 T) (qs n) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hcmp := hrs_max_S n (ps n, q) ⟨hps_S n, ⟨trivial, Set.Ico_subset_Icc_self hq.2⟩⟩
    dsimp [doublingObj, φ₂, supTest, u_tilde] at hcmp ⊢; linarith
  have hsub_raw := (max_le_iff.mp (hu_sub.2 (ps n).1 trivial (ps n).2 htp_Ico φ₁
    ((contDiff_subTest γ T (ε n) β (qs n).1 (qs n).2).contDiffAt.of_le (by simp)) hmax_u)).2
  rw [deriv_subTest (hε_pos n), gradient_subTest (hε_pos n)] at hsub_raw
  have hv_lt_ψ : v (qs n).1 (qs n).2 - ψ (qs n).1 (qs n).2 < 0 := by
    have hn_ψ' : ψ (ps n).1 (ps n).2 - ψ (qs n).1 (qs n).2 < η / 4 := hn_ψ
    linarith [hu_le_ψ (ps n).1 (ps n).2 (hps_S n).2, huv_gap n]
  have hsup_raw : 0 ≤ -deriv (fun s ↦ φ₂ (qs n).1 s) (qs n).2 + «λ» * v (qs n).1 (qs n).2 +
      stoppingHamiltonian A f ℓ (qs n).1 (qs n).2 (gradient (fun y ↦ φ₂ y (qs n).2) (qs n).1) := by
    rcases le_max_iff.mp (hv_sup.2 (qs n).1 trivial (qs n).2 htq_Ico φ₂
      ((contDiff_supTest (ε n) β (ps n).1 (ps n).2).contDiffAt.of_le (by simp)) hmin_v) with
      hobs | hpde
    · linarith
    · exact hpde
  rw [deriv_supTest (hε_pos n), gradient_supTest (hε_pos n)] at hsup_raw
  let ξ₁ := (ε n)⁻¹ • ((ps n).1 - (qs n).1) + (β * (coerciveBump (ps n).1)⁻¹) • (ps n).1
  let ξ₂ := (ε n)⁻¹ • ((ps n).1 - (qs n).1) - (β * (coerciveBump (qs n).1)⁻¹) • (qs n).1
  have hlam_nn : 0 ≤ «λ» * (u (ps n).1 (ps n).2 - v (qs n).1 (qs n).2) :=
    mul_nonneg hlam (by linarith [huv_gap n, hη_pos])
  have hγ_le_Hdiff : γ ≤ stoppingHamiltonian A f ℓ (qs n).1 (qs n).2 ξ₂ -
      stoppingHamiltonian A f ℓ (ps n).1 (ps n).2 ξ₁ := by dsimp [ξ₁, ξ₂]; linarith
  have hH_sub_le := stoppingHamiltonian_sub_le hA_comp hA_ne
    (continuousOn_f_slice hf_cont (ps n).1) (continuousOn_f_slice hf_cont (qs n).1)
    (continuousOn_ℓ_slice hℓ_cont (ps n).1 (hps_S n).2)
    (continuousOn_ℓ_slice hℓ_cont (qs n).1 (hqs_S n).2) (ξ₁ := ξ₁) (ξ₂ := ξ₂)
  have hsSup_bound :
      sSup ((fun a ↦ (inner ℝ (f (ps n).1 a) ξ₁ - inner ℝ (f (qs n).1 a) ξ₂) +
        (ℓ (ps n).1 a (ps n).2 - ℓ (qs n).1 a (qs n).2)) '' A) ≤ 3 * γ / 4 := by
    refine csSup_le (hA_ne.image _) (Set.forall_mem_image.mpr fun a ha ↦ ?_)
    have hinner_le := hamiltonian_diff_integrand_le (hε_pos n) hβ_pos hM_pos
      (hM_f _ ⟨((ps n).1, a), ⟨trivial, ha⟩, rfl⟩)
      (hM_f _ ⟨((qs n).1, a), ⟨trivial, ha⟩, rfl⟩) (hL_lip (ps n).1 (qs n).1 a ha)
    have hLD_le : L * (‖(ps n).1 - (qs n).1‖ ^ 2 / ε n) ≤ γ / 4 := by
      have hsq_le := div_le_div_of_nonneg_right
        (show ‖(ps n).1 - (qs n).1‖ ^ 2 ≤ ‖(ps n).1 - (qs n).1‖ ^ 2 + ((ps n).2 - (qs n).2) ^ 2 by
          linarith [sq_nonneg ((ps n).2 - (qs n).2)]) (hε_pos n).le
      have hn_Dε' : L * ((‖(ps n).1 - (qs n).1‖ ^ 2 + ((ps n).2 - (qs n).2) ^ 2) / ε n) < γ / 4 :=
        hn_Dε
      exact (mul_le_mul_of_nonneg_left hsq_le hL_pos.le).trans hn_Dε'.le
    have hdist_ℓ : dist ((ps n).1, a, (ps n).2) ((qs n).1, a, (qs n).2) < δ_ℓ := by
      have hpq_lt : dist (ps n) (qs n) < δ_ℓ := hn_δ
      rw [Prod.dist_eq] at hpq_lt ⊢
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hpq_lt
    have hℓ_close := hδ_ℓ ((ps n).1, a, (ps n).2) ⟨(hps_K n).1, ha, (hps_S n).2⟩
      ((qs n).1, a, (qs n).2) ⟨(hqs_K n).1, ha, (hqs_S n).2⟩ hdist_ℓ
    rw [Real.dist_eq] at hℓ_close
    dsimp [ξ₁, ξ₂] at *
    linarith [(abs_lt.mp hℓ_close).2]
  linarith

/-- **Uniqueness of bounded uniformly continuous viscosity solutions** of the finite-horizon
optimal-stopping Hamilton–Jacobi variational inequality on `ℝ^d × [0, T]`. -/
theorem eq_of_isStoppingHJViscositySolution
    (hT : 0 < T) (hlam : 0 ≤ «λ») (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hψ_uc : UniformContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ Set.Icc 0 T))
    (hu_bdd : Bornology.IsBounded (Function.uncurry u '' (Set.univ ×ˢ Set.Icc 0 T)))
    (hu_uc : UniformContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T))
    (hv_bdd : Bornology.IsBounded (Function.uncurry v '' (Set.univ ×ˢ Set.Icc 0 T)))
    (hv_uc : UniformContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hu_sol : IsStoppingHJViscositySolution A f ℓ ψ T «λ» u)
    (hv_sol : IsStoppingHJViscositySolution A f ℓ ψ T «λ» v) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, u x t = v x t := by
  rcases hu_sol with ⟨_, hu_sub, hu_sup, hu_T⟩
  rcases hv_sol with ⟨_, hv_sub, hv_sup, hv_T⟩
  have huv := le_of_isStoppingHJSubsolution_isStoppingHJSupersolution
    hT hlam hA_comp hA_ne hf_cont hf_bdd hf_lip hℓ_cont hψ_uc
    hu_bdd hu_uc hv_bdd hv_uc hu_sub hv_sup (fun x ↦ (hu_T x).le) (fun x ↦ (hv_T x).ge)
  have hvu := le_of_isStoppingHJSubsolution_isStoppingHJSupersolution
    hT hlam hA_comp hA_ne hf_cont hf_bdd hf_lip hℓ_cont hψ_uc
    hv_bdd hv_uc hu_bdd hu_uc hv_sub hu_sup (fun x ↦ (hv_T x).le) (fun x ↦ (hu_T x).ge)
  exact fun x t ht ↦ le_antisymm (huv x t ht) (hvu x t ht)

end DoublingComparison

end Papers.arxiv_2012_07705
