module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Meng and Xiuxian Li, "Aug-PDG: Linear Convergence of Convex Optimization with Inequality
Constraints", arXiv:2011.08569 (v1), https://arxiv.org/abs/2011.08569. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2011_08569.AugmentedLagrangian
public import Mathlib.Analysis.Normed.Lp.ProdLp

import Mathlib.Tactic.Linarith

/-!
# Aug-PDG Algorithm, Dual Nonnegativity, KKT Equilibria, and Stability Definitions

Discrete-time augmented primal-dual gradient (`Aug-PDG`) update and trajectory, invariance of
the nonnegative dual orthant, equivalence between equilibrium points and Karush–Kuhn–Tucker
points, and discrete-time semi-global and global linear stability definitions:

1. **Aug-PDG iteration**: `Papers.arxiv_2011_08569.augPdgStep`,
   `Papers.arxiv_2011_08569.augPdgMap`, and `Papers.arxiv_2011_08569.augPdgSeq`, together with
   the gradient identity `Papers.arxiv_2011_08569.augPdgStep_eq_grad_augLagrangian`.
2. **Invariance of dual nonnegativity**: `Papers.arxiv_2011_08569.augPdgSeq_dual_nonneg`.
3. **Equilibrium–KKT equivalence**: `Papers.arxiv_2011_08569.isFixedPoint_augPdgStep_iff_isKKT`.
4. **Discrete-time linear stability**: `Papers.arxiv_2011_08569.IsSemiGlobalLinearStableOn`,
   `Papers.arxiv_2011_08569.IsSemiGlobalLinearStable`,
   `Papers.arxiv_2011_08569.IsGlobalLinearStableOn`, and
   `Papers.arxiv_2011_08569.IsGlobalLinearStable`.

## Main declarations

- `Papers.arxiv_2011_08569.augPdgStep`, `Papers.arxiv_2011_08569.augPdgStep_def`,
  `Papers.arxiv_2011_08569.augPdgStep_fst`, `Papers.arxiv_2011_08569.augPdgStep_snd`,
  `Papers.arxiv_2011_08569.augPdgStep_snd_apply`,
  `Papers.arxiv_2011_08569.augPdgStep_snd_apply_eq`,
  `Papers.arxiv_2011_08569.augPdgStep_eq_grad_augLagrangian`.
- `Papers.arxiv_2011_08569.augPdgMap`, `Papers.arxiv_2011_08569.augPdgMap_def`,
  `Papers.arxiv_2011_08569.augPdgMap_apply`.
- `Papers.arxiv_2011_08569.augPdgSeq`, `Papers.arxiv_2011_08569.augPdgSeq_def`,
  `Papers.arxiv_2011_08569.augPdgSeq_zero`, `Papers.arxiv_2011_08569.augPdgSeq_succ`,
  `Papers.arxiv_2011_08569.augPdgSeq_eq_iterate`.
- `Papers.arxiv_2011_08569.augPdgSeq_dual_nonneg`,
  `Papers.arxiv_2011_08569.isFixedPoint_augPdgStep_iff_isKKT`.
- `Papers.arxiv_2011_08569.IsSemiGlobalLinearStableOn`,
  `Papers.arxiv_2011_08569.IsSemiGlobalLinearStable`,
  `Papers.arxiv_2011_08569.IsGlobalLinearStableOn`,
  `Papers.arxiv_2011_08569.IsGlobalLinearStable`,
  `Papers.arxiv_2011_08569.IsGlobalLinearStableOn.isSemiGlobalLinearStableOn`.

## Source correspondence

Anchored to `Linear_Convergence_Nonlinear_Constriants.tex` (`arXiv:2011.08569v1`):

- Section 2, equations (7a)–(7b): `augPdgStep`, `augPdgSeq`, `augPdgStep_eq_grad_augLagrangian`.
- Section 2, Lemma 1: `augPdgSeq_dual_nonneg`.
- Section 2, Lemma 2: `isFixedPoint_augPdgStep_iff_isKKT`.
- Section 3.1, Definition 1: `IsSemiGlobalLinearStableOn`,
  `IsSemiGlobalLinearStable`, `IsGlobalLinearStableOn`, `IsGlobalLinearStable`.

## Formalization notes

See `README.md` (`## Formalization Notes`). No adjustments in this module.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2011_08569

/-! ### 1. Discrete-Time Aug-PDG Step and Sequence -/

section Iteration

variable {n m : ℕ}

/-- One step of the discrete-time augmented primal-dual gradient (`Aug-PDG`) algorithm (7a)–(7b)
with penalty parameter `ρ` and stepsize `α`. -/
def augPdgStep (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ α : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (z.1 - α • (∇ f z.1 + ∑ i : Fin m, max (ρ * g i z.1 + z.2 i) 0 • ∇ (g i) z.1),
   z.2 + α • ∑ i : Fin m, ((max (ρ * g i z.1 + z.2 i) 0 - z.2 i) / ρ) •
     EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2011_08569.augPdgStep`. -/
theorem augPdgStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ α : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    augPdgStep f g ρ α z =
      (z.1 - α • (∇ f z.1 + ∑ i : Fin m, max (ρ * g i z.1 + z.2 i) 0 • ∇ (g i) z.1),
       z.2 + α • ∑ i : Fin m, ((max (ρ * g i z.1 + z.2 i) 0 - z.2 i) / ρ) •
         EuclideanSpace.single i (1 : ℝ)) := rfl

@[simp, grind =] theorem augPdgStep_fst (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ α : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (augPdgStep f g ρ α z).1 =
      z.1 - α • (∇ f z.1 + ∑ i : Fin m, max (ρ * g i z.1 + z.2 i) 0 • ∇ (g i) z.1) := rfl

@[simp, grind =] theorem augPdgStep_snd (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ α : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (augPdgStep f g ρ α z).2 =
      z.2 + α • ∑ i : Fin m, ((max (ρ * g i z.1 + z.2 i) 0 - z.2 i) / ρ) •
        EuclideanSpace.single i (1 : ℝ) := rfl

/-- Dual coordinate evaluation for `augPdgStep`. -/
theorem augPdgStep_snd_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ α : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (augPdgStep f g ρ α z).2 i =
      z.2 i + α * ((max (ρ * g i z.1 + z.2 i) 0 - z.2 i) / ρ) := by
  rw [augPdgStep_snd]
  simp [Pi.single_apply]

/-- Convex-combination rewrite of the dual coordinate update when `ρ ≠ 0`. -/
theorem augPdgStep_snd_apply_eq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (α : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (augPdgStep f g ρ α z).2 i =
      (1 - α / ρ) * z.2 i + (α / ρ) * max (ρ * g i z.1 + z.2 i) 0 := by
  rw [augPdgStep_snd_apply]
  field_simp [hρ]
  ring

/-- Equivalence of `augPdgStep` with primal-dual gradient descent-ascent on `augLagrangian`. -/
theorem augPdgStep_eq_grad_augLagrangian {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ f z.1) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) z.1) :
    augPdgStep f g ρ α z =
      (z.1 - α • ∇ (fun y ↦ augLagrangian f g ρ y z.2) z.1,
       z.2 + α • ∇ (fun l ↦ augLagrangian f g ρ z.1 l) z.2) := by
  rw [augPdgStep_def, gradient_augLagrangian_primal hρ z.2 hf hg,
    gradient_augLagrangian_dual f g hρ z.1 z.2]

/-- The `Aug-PDG` update operator viewed on the `L²` Euclidean product space
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`. -/
def augPdgMap (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ α : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2 (augPdgStep f g ρ α (WithLp.ofLp z))

/-- Definitional unfolding of `Papers.arxiv_2011_08569.augPdgMap`. -/
theorem augPdgMap_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ α : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    augPdgMap f g ρ α z = WithLp.toLp 2 (augPdgStep f g ρ α (WithLp.ofLp z)) := rfl

@[simp, grind =] theorem augPdgMap_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ α : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    WithLp.ofLp (augPdgMap f g ρ α z) = augPdgStep f g ρ α (WithLp.ofLp z) := rfl

/-- The `Aug-PDG` iterate sequence `(x_k, λ_k)` initialized at `(x₀, lam₀)`. -/
def augPdgSeq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  | 0 => (x₀, lam₀)
  | k + 1 => augPdgStep f g ρ α (augPdgSeq f g ρ α x₀ lam₀ k)

/-- Definitional unfolding of `Papers.arxiv_2011_08569.augPdgSeq`. -/
theorem augPdgSeq_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : EuclideanSpace ℝ (Fin m)) :
    augPdgSeq f g ρ α x₀ lam₀ = fun k ↦
      Nat.rec (x₀, lam₀) (fun _ z ↦ augPdgStep f g ρ α z) k := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [augPdgSeq, ih]

@[simp, grind =] theorem augPdgSeq_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : EuclideanSpace ℝ (Fin m)) :
    augPdgSeq f g ρ α x₀ lam₀ 0 = (x₀, lam₀) := rfl

@[simp, grind =] theorem augPdgSeq_succ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    augPdgSeq f g ρ α x₀ lam₀ (k + 1) =
      augPdgStep f g ρ α (augPdgSeq f g ρ α x₀ lam₀ k) := rfl

/-- Identification of `augPdgSeq` with iterated application of `augPdgMap`. -/
theorem augPdgSeq_eq_iterate (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ρ α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    WithLp.toLp 2 (augPdgSeq f g ρ α x₀ lam₀ k) =
      (augPdgMap f g ρ α)^[k] (WithLp.toLp 2 (x₀, lam₀)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

end Iteration

/-! ### 2. Invariance of Dual Nonnegativity (Lemma 1) -/

section DualNonnegativity

variable {n m : ℕ}

/-- **Lemma 1 (`\label{lem2}`)**: if `0 < ρ`, `0 ≤ α ≤ ρ`, and `lam₀ ≥ 0` entrywise, then every
`Aug-PDG` dual iterate `λ_k` remains nonnegative entrywise. -/
theorem augPdgSeq_dual_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {ρ α : ℝ} (hρ : 0 < ρ)
    (hα₀ : 0 ≤ α) (hαρ : α ≤ ρ) (x₀ : EuclideanSpace ℝ (Fin n))
    {lam₀ : EuclideanSpace ℝ (Fin m)} (hlam₀ : ∀ i : Fin m, 0 ≤ lam₀ i) (k : ℕ) :
    ∀ i : Fin m, 0 ≤ (augPdgSeq f g ρ α x₀ lam₀ k).2 i := by
  induction k with
  | zero => exact hlam₀
  | succ k ih =>
    intro i
    rw [augPdgSeq_succ, augPdgStep_snd_apply_eq f g hρ.ne' α]
    have h1 : 0 ≤ 1 - α / ρ := sub_nonneg.mpr ((div_le_one hρ).mpr hαρ)
    have h2 : 0 ≤ α / ρ := div_nonneg hα₀ hρ.le
    exact add_nonneg (mul_nonneg h1 (ih i)) (mul_nonneg h2 (le_max_right _ 0))

end DualNonnegativity

/-! ### 3. Equilibrium Points and KKT Points (Lemma 2) -/

section EquilibriumKKT

variable {n m : ℕ}

/-- **Lemma 2 (unlabeled)**: for `0 < ρ` and `0 < α`, a primal-dual pair `(x*, λ*)` is a fixed
point of `Aug-PDG` (7) if and only if `(x*, λ*)` is a KKT point of problem (1). -/
theorem isFixedPoint_augPdgStep_iff_isKKT (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m)) :
    augPdgStep f g ρ α (xStar, lamStar) = (xStar, lamStar) ↔ IsKKT f g xStar lamStar := by
  rw [Prod.ext_iff, augPdgStep_fst, augPdgStep_snd, isKKT_iff]
  have hfst : (xStar - α • (∇ f xStar + ∑ i : Fin m, max (ρ * g i xStar + lamStar i) 0 •
      ∇ (g i) xStar) = xStar) ↔
      ∇ f xStar + ∑ i : Fin m, max (ρ * g i xStar + lamStar i) 0 • ∇ (g i) xStar = 0 := by
    constructor
    · intro h
      exact (smul_eq_zero.mp (sub_eq_self.mp h)).resolve_left hα.ne'
    · intro h
      rw [h, smul_zero, sub_zero]
  have hsnd : (lamStar + α • ∑ i : Fin m, ((max (ρ * g i xStar + lamStar i) 0 - lamStar i) / ρ) •
      EuclideanSpace.single i (1 : ℝ) = lamStar) ↔
      ∀ i : Fin m, max (ρ * g i xStar + lamStar i) 0 = lamStar i := by
    constructor
    · intro h i
      have hi : lamStar i + α * ((max (ρ * g i xStar + lamStar i) 0 - lamStar i) / ρ) =
          lamStar i := by
        simpa [Pi.single_apply] using congrArg (fun l : EuclideanSpace ℝ (Fin m) ↦ l i) h
      have hterm : α * ((max (ρ * g i xStar + lamStar i) 0 - lamStar i) / ρ) = 0 := by linarith
      have hdiv : (max (ρ * g i xStar + lamStar i) 0 - lamStar i) / ρ = 0 :=
        (mul_eq_zero.mp hterm).resolve_left hα.ne'
      have hsub : max (ρ * g i xStar + lamStar i) 0 - lamStar i = 0 :=
        (div_eq_zero_iff.mp hdiv).resolve_right hρ.ne'
      linarith
    · intro h
      have hsum : ∑ i : Fin m, ((max (ρ * g i xStar + lamStar i) 0 - lamStar i) / ρ) •
          EuclideanSpace.single i (1 : ℝ) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [h i, sub_self, zero_div, zero_smul]
      rw [hsum, smul_zero, add_zero]
  have hmax_iff : (∀ i : Fin m, max (ρ * g i xStar + lamStar i) 0 = lamStar i) ↔
      IsFeasible g xStar ∧ (∀ i : Fin m, 0 ≤ lamStar i) ∧
        (∀ i : Fin m, lamStar i * g i xStar = 0) := by
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · have hle := le_max_left (ρ * g i xStar + lamStar i) 0
        rw [h i] at hle
        exact nonpos_of_mul_nonpos_right (by linarith) hρ
      · exact (h i) ▸ le_max_right _ 0
      · rcases max_choice (ρ * g i xStar + lamStar i) 0 with hL | hR
        · have heq : ρ * g i xStar + lamStar i = lamStar i := hL.symm.trans (h i)
          have hg0 : g i xStar = 0 :=
            (mul_eq_zero.mp (by linarith : ρ * g i xStar = 0)).resolve_left hρ.ne'
          rw [hg0, mul_zero]
        · have hl0 : lamStar i = 0 := (hR.symm.trans (h i)).symm
          rw [hl0, zero_mul]
    · rintro ⟨hfeas, hlam, hcomp⟩ i
      rcases eq_or_lt_of_le (hlam i) with hl0 | hlpos
      · rw [← hl0, add_zero]
        exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hρ.le (hfeas i))
      · have hg0 : g i xStar = 0 := (mul_eq_zero.mp (hcomp i)).resolve_left hlpos.ne'
        rw [hg0, mul_zero, zero_add]
        exact max_eq_left (hlam i)
  rw [hfst, hsnd]
  constructor
  · rintro ⟨hstat, hmax⟩
    obtain ⟨hfeas, hlam, hcomp⟩ := hmax_iff.mp hmax
    have hsum : ∑ i : Fin m, max (ρ * g i xStar + lamStar i) 0 • ∇ (g i) xStar =
        ∑ i : Fin m, lamStar i • ∇ (g i) xStar :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hmax i]
    exact ⟨hfeas, hlam, hcomp, by rwa [← hsum]⟩
  · rintro ⟨hfeas, hlam, hcomp, hstat⟩
    have hmax := hmax_iff.mpr ⟨hfeas, hlam, hcomp⟩
    have hsum : ∑ i : Fin m, max (ρ * g i xStar + lamStar i) 0 • ∇ (g i) xStar =
        ∑ i : Fin m, lamStar i • ∇ (g i) xStar :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hmax i]
    exact ⟨by rwa [hsum], hmax⟩

end EquilibriumKKT

/-! ### 4. Semi-Global and Global Linear Stability (Definition 1) -/

section LinearStability

/-- **Definition 1 (semi-global linear stability on a subset `S`)**: `ze` is a fixed point of `φ`
and for every radius `h > 0`, there exist `c > 0` and `γ ∈ (0, 1)` such that
`‖φ^[t] z₀ - ze‖ ≤ c * γ ^ t * ‖z₀ - ze‖` for all `z₀ ∈ S` with `‖z₀ - ze‖ ≤ h` and `t : ℕ`. -/
def IsSemiGlobalLinearStableOn {E : Type*} [NormedAddCommGroup E] (φ : E → E) (S : Set E)
    (ze : E) : Prop :=
  φ ze = ze ∧ ∀ h : ℝ, 0 < h →
    ∃ c > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ z₀ ∈ S, ‖z₀ - ze‖ ≤ h → ∀ t : ℕ, ‖φ^[t] z₀ - ze‖ ≤ c * γ ^ t * ‖z₀ - ze‖

/-- Definitional unfolding of `Papers.arxiv_2011_08569.IsSemiGlobalLinearStableOn`. -/
theorem isSemiGlobalLinearStableOn_def {E : Type*} [NormedAddCommGroup E] (φ : E → E) (S : Set E)
    (ze : E) :
    IsSemiGlobalLinearStableOn φ S ze = (φ ze = ze ∧ ∀ h : ℝ, 0 < h →
      ∃ c > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ z₀ ∈ S, ‖z₀ - ze‖ ≤ h → ∀ t : ℕ, ‖φ^[t] z₀ - ze‖ ≤ c * γ ^ t * ‖z₀ - ze‖) := rfl

@[simp, grind =] theorem isSemiGlobalLinearStableOn_iff {E : Type*} [NormedAddCommGroup E]
    (φ : E → E) (S : Set E) (ze : E) :
    IsSemiGlobalLinearStableOn φ S ze ↔ (φ ze = ze ∧ ∀ h : ℝ, 0 < h →
      ∃ c > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ z₀ ∈ S, ‖z₀ - ze‖ ≤ h → ∀ t : ℕ, ‖φ^[t] z₀ - ze‖ ≤ c * γ ^ t * ‖z₀ - ze‖) := Iff.rfl

/-- **Definition 1 (unrestricted semi-global linear stability)**: `IsSemiGlobalLinearStableOn`
over `Set.univ`. -/
def IsSemiGlobalLinearStable {E : Type*} [NormedAddCommGroup E] (φ : E → E) (ze : E) : Prop :=
  IsSemiGlobalLinearStableOn φ univ ze

/-- Definitional unfolding of `Papers.arxiv_2011_08569.IsSemiGlobalLinearStable`. -/
theorem isSemiGlobalLinearStable_def {E : Type*} [NormedAddCommGroup E] (φ : E → E) (ze : E) :
    IsSemiGlobalLinearStable φ ze = IsSemiGlobalLinearStableOn φ univ ze := rfl

@[simp, grind =] theorem isSemiGlobalLinearStable_iff {E : Type*} [NormedAddCommGroup E]
    (φ : E → E) (ze : E) :
    IsSemiGlobalLinearStable φ ze ↔ IsSemiGlobalLinearStableOn φ univ ze := Iff.rfl

/-- **Definition 1 (global linear stability on `S`)**: `ze` is a fixed point of `φ` and there exist
constants `c > 0` and `γ ∈ (0, 1)` independent of the initial point `z₀ ∈ S` such that
`‖φ^[t] z₀ - ze‖ ≤ c * γ ^ t * ‖z₀ - ze‖` for all `z₀ ∈ S` and `t : ℕ`. -/
def IsGlobalLinearStableOn {E : Type*} [NormedAddCommGroup E] (φ : E → E) (S : Set E)
    (ze : E) : Prop :=
  φ ze = ze ∧ ∃ c > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ z₀ ∈ S, ∀ t : ℕ, ‖φ^[t] z₀ - ze‖ ≤ c * γ ^ t * ‖z₀ - ze‖

/-- Definitional unfolding of `Papers.arxiv_2011_08569.IsGlobalLinearStableOn`. -/
theorem isGlobalLinearStableOn_def {E : Type*} [NormedAddCommGroup E] (φ : E → E) (S : Set E)
    (ze : E) :
    IsGlobalLinearStableOn φ S ze = (φ ze = ze ∧ ∃ c > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ z₀ ∈ S, ∀ t : ℕ, ‖φ^[t] z₀ - ze‖ ≤ c * γ ^ t * ‖z₀ - ze‖) := rfl

@[simp, grind =] theorem isGlobalLinearStableOn_iff {E : Type*} [NormedAddCommGroup E]
    (φ : E → E) (S : Set E) (ze : E) :
    IsGlobalLinearStableOn φ S ze ↔ (φ ze = ze ∧ ∃ c > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ z₀ ∈ S, ∀ t : ℕ, ‖φ^[t] z₀ - ze‖ ≤ c * γ ^ t * ‖z₀ - ze‖) := Iff.rfl

/-- **Definition 1 (unrestricted global linear stability)**: `IsGlobalLinearStableOn` over
`Set.univ`. -/
def IsGlobalLinearStable {E : Type*} [NormedAddCommGroup E] (φ : E → E) (ze : E) : Prop :=
  IsGlobalLinearStableOn φ univ ze

/-- Definitional unfolding of `Papers.arxiv_2011_08569.IsGlobalLinearStable`. -/
theorem isGlobalLinearStable_def {E : Type*} [NormedAddCommGroup E] (φ : E → E) (ze : E) :
    IsGlobalLinearStable φ ze = IsGlobalLinearStableOn φ univ ze := rfl

@[simp, grind =] theorem isGlobalLinearStable_iff {E : Type*} [NormedAddCommGroup E]
    (φ : E → E) (ze : E) :
    IsGlobalLinearStable φ ze ↔ IsGlobalLinearStableOn φ univ ze := Iff.rfl

/-- Every globally linear stable equilibrium on `S` is semi-globally linear stable on `S`. -/
theorem IsGlobalLinearStableOn.isSemiGlobalLinearStableOn {E : Type*} [NormedAddCommGroup E]
    {φ : E → E} {S : Set E} {ze : E} (h : IsGlobalLinearStableOn φ S ze) :
    IsSemiGlobalLinearStableOn φ S ze := by
  obtain ⟨hfix, c, hc, γ, hγ, hbound⟩ := h
  exact ⟨hfix, fun _ _ ↦ ⟨c, hc, γ, hγ, fun z₀ hz₀ _ t ↦ hbound z₀ hz₀ t⟩⟩

end LinearStability

end Papers.arxiv_2011_08569

end
