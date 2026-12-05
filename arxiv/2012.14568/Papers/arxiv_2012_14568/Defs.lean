module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace

import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Foundations for Symmetric Quasi-Convex Polynomials and Unlinking

This module provides the foundational definitions and basic APIs used in the formalization of
He-Jing Hong and Ze-Chun Hu, *Unlinking Theorem for Symmetric Quasi-convex Polynomials*
(`arXiv:2012.14568`, `main.tex`), built on `Mathlib` and `TauCeti`.

## Main declarations

- `MvPolynomial.evalEuclidean`: evaluation of a real multivariate polynomial on
  `EuclideanSpace ℝ (Fin n)` via `TauCeti.polynomialEvalₗ`, with algebraic `@[simp]` lemmas,
  measurability, continuity, and finite `Lᵖ` moment membership under `stdGaussian` and
  standard Gaussian random vectors.
- `quasiconvexOn_univ_iff_Icc` and `QuasiconvexOn.apply_zero_le_of_even`: equivalence of
  Mathlib's `QuasiconvexOn ℝ Set.univ` with the convex-combination maximum inequality and the
  global minimum at `0` for symmetric quasi-convex functions.
- `ProbabilityTheory.DependsOnlyOn` and `ProbabilityTheory.AreUnlinked`: formalization of
  unlinked functions under orthogonal coordinate transformations on `EuclideanSpace ℝ (Fin n)`.
- `ProbabilityTheory.UConjectureAt` and `ProbabilityTheory.KaganLinnikRaoUConjecture`: the
  open Kagan--Linnik--Rao U-conjecture (1973) for independent polynomials of a standard Gaussian
  random vector.

## Source correspondence

- `main.tex`:
  - Abstract & Section 1 (unlinked polynomials & U-conjecture, lines 57–65, 83–92):
    `ProbabilityTheory.AreUnlinked`, `ProbabilityTheory.UConjectureAt`,
    `ProbabilityTheory.KaganLinnikRaoUConjecture`.
  - Section 2 (definition of quasi-convexity, lines 121–126): `quasiconvexOn_univ_iff_Icc`.
  - Section 2 (minimum at zero for even quasi-convex functions, lines 374–375 & Remark 2.7,
    lines 454–455): `QuasiconvexOn.apply_zero_le_of_even`.

-/

public section

noncomputable section

open MeasureTheory MvPolynomial ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.«arxiv_2012_14568»

namespace MvPolynomial

variable {n : ℕ}

/-- Evaluate a real multivariate polynomial in `n` variables as a function on
`EuclideanSpace ℝ (Fin n)`, backed by `TauCeti.polynomialEvalₗ`. -/
@[expose]
def evalEuclidean (p : MvPolynomial (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  TauCeti.polynomialEvalₗ (Fin n) p

theorem evalEuclidean_def (p : MvPolynomial (Fin n) ℝ) :
    evalEuclidean p = TauCeti.polynomialEvalₗ (Fin n) p :=
  rfl

@[simp, grind =]
theorem evalEuclidean_apply (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean p x = MvPolynomial.eval (fun i ↦ x i) p :=
  TauCeti.polynomialEvalₗ_apply (Fin n) p x

@[simp]
theorem evalEuclidean_zero :
    evalEuclidean (0 : MvPolynomial (Fin n) ℝ) = 0 := by
  ext x
  simp

@[simp]
theorem evalEuclidean_one :
    evalEuclidean (1 : MvPolynomial (Fin n) ℝ) = 1 := by
  ext x
  simp

@[simp]
theorem evalEuclidean_C (c : ℝ) :
    evalEuclidean (_root_.MvPolynomial.C c : MvPolynomial (Fin n) ℝ) = fun _ ↦ c := by
  ext x
  simp

@[simp]
theorem evalEuclidean_X (i : Fin n) :
    evalEuclidean (_root_.MvPolynomial.X i : MvPolynomial (Fin n) ℝ) = fun x ↦ x i := by
  ext x
  simp

@[simp]
theorem evalEuclidean_add (p q : MvPolynomial (Fin n) ℝ) :
    evalEuclidean (p + q) = evalEuclidean p + evalEuclidean q := by
  ext x
  simp

@[simp]
theorem evalEuclidean_sub (p q : MvPolynomial (Fin n) ℝ) :
    evalEuclidean (p - q) = evalEuclidean p - evalEuclidean q := by
  ext x
  simp

@[simp]
theorem evalEuclidean_neg (p : MvPolynomial (Fin n) ℝ) :
    evalEuclidean (-p) = -evalEuclidean p := by
  ext x
  simp

@[simp]
theorem evalEuclidean_mul (p q : MvPolynomial (Fin n) ℝ) :
    evalEuclidean (p * q) = evalEuclidean p * evalEuclidean q := by
  ext x
  simp

@[simp]
theorem evalEuclidean_smul (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    evalEuclidean (c • p) = c • evalEuclidean p := by
  ext x
  simp

@[simp]
theorem evalEuclidean_pow (p : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    evalEuclidean (p ^ k) = evalEuclidean p ^ k := by
  ext x
  simp

@[simp]
theorem evalEuclidean_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ) :
    evalEuclidean (∑ i ∈ s, f i) = ∑ i ∈ s, evalEuclidean (f i) := by
  ext x
  simp [Finset.sum_apply]

@[simp]
theorem evalEuclidean_injective :
    Function.Injective (evalEuclidean (n := n)) :=
  TauCeti.polynomialEvalₗ_injective (Fin n)

@[fun_prop]
theorem continuous_evalEuclidean (p : MvPolynomial (Fin n) ℝ) :
    Continuous (evalEuclidean p) := by
  induction p using _root_.MvPolynomial.induction_on with
  | C a =>
    rw [evalEuclidean_C]
    exact continuous_const
  | add p q hp hq =>
    rw [evalEuclidean_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [evalEuclidean_mul, evalEuclidean_X]
    exact hp.mul (PiLp.continuous_apply 2 _ i)

@[fun_prop]
theorem measurable_evalEuclidean (p : MvPolynomial (Fin n) ℝ) :
    Measurable (evalEuclidean p) :=
  (continuous_evalEuclidean p).measurable

@[fun_prop]
theorem aemeasurable_evalEuclidean (p : MvPolynomial (Fin n) ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    AEMeasurable (evalEuclidean p) μ :=
  (measurable_evalEuclidean p).aemeasurable

/-- Every multivariate polynomial evaluated on `EuclideanSpace ℝ (Fin n)` belongs to `L^q` for
every finite exponent `q < ⊤` under the standard Gaussian measure `stdGaussian`. -/
theorem memLp_evalEuclidean_stdGaussian (p : MvPolynomial (Fin n) ℝ) {q : ℝ≥0∞}
    (hq : q ≠ ⊤) :
    MemLp (evalEuclidean p) q (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  classical
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hmem : ∀ (r : ℝ≥0∞), r ≠ ⊤ → 0 < r → MemLp (evalEuclidean p) r μ := by
    intro r hr hpos
    rw [p.as_sum]
    simp only [evalEuclidean_sum]
    have hterm : ∀ d ∈ p.support,
        MemLp (evalEuclidean (_root_.MvPolynomial.monomial d (p.coeff d))) r μ := by
      intro d _
      have hconst : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦
          p.coeff d * ∏ i : Fin n, (x i) ^ (d i)) r μ →
          MemLp (evalEuclidean (_root_.MvPolynomial.monomial d (p.coeff d))) r μ := by
        refine fun h ↦ h.ae_eq (.of_forall fun x ↦ ?_)
        simp [evalEuclidean_apply, _root_.MvPolynomial.eval_monomial,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
      apply hconst
      refine MemLp.const_mul ?_ _
      have hprod : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦
          ∏ k : Σ i : Fin n, Fin (d i), x k.1) r μ := by
        let s : Finset (Σ i : Fin n, Fin (d i)) := Finset.univ
        by_cases hs : s.Nonempty
        · have hcard : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
          have hcard_top : (s.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          have hcoord : ∀ k ∈ s, MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x k.1)
              ((s.card : ℝ≥0∞) * r) μ := fun k _ ↦ by
            have hL := IsGaussian.memLp_dual μ (EuclideanSpace.proj k.1)
              ((s.card : ℝ≥0∞) * r) (ENNReal.mul_ne_top hcard_top hr)
            simpa using hL
          have hp := MemLp.fun_prod hcoord
          have hexp : (∑ _k ∈ s, ((s.card : ℝ≥0∞) * r)⁻¹)⁻¹ = r := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv (Or.inl hcard) (Or.inl hcard_top),
              inv_inv, ← mul_assoc, ENNReal.inv_mul_cancel hcard hcard_top, one_mul]
          rwa [hexp] at hp
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          have : IsEmpty (Σ i : Fin n, Fin (d i)) := ⟨fun k ↦ by
            have := Finset.eq_empty_iff_forall_notMem.mp hs k
            exact this (Finset.mem_univ k)⟩
          simpa [Fintype.prod_empty] using (memLp_const (1 : ℝ))
      refine hprod.ae_eq (.of_forall fun x ↦ ?_)
      simp [Fintype.prod_sigma, Finset.prod_const]
    have hsum : MemLp
        (∑ d ∈ p.support, evalEuclidean (_root_.MvPolynomial.monomial d (p.coeff d))) r μ := by
      refine Finset.sum_induction _ (fun g ↦ MemLp g r μ) (fun _ _ ha hb ↦ ha.add hb)
        MemLp.zero (fun d hd ↦ hterm d hd)
    refine hsum.ae_eq (.of_forall fun x ↦ ?_)
    simp [Finset.sum_apply, evalEuclidean_apply]
  rcases eq_or_ne q 0 with rfl | hq0
  · exact (hmem 1 ENNReal.one_ne_top one_pos).mono_exponent zero_le_one
  · exact hmem q hq (pos_iff_ne_zero.mpr hq0)

/-- Every multivariate polynomial evaluated on `EuclideanSpace ℝ (Fin n)` is integrable under
`stdGaussian`. -/
theorem integrable_evalEuclidean_stdGaussian (p : MvPolynomial (Fin n) ℝ) :
    Integrable (evalEuclidean p) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  memLp_one_iff_integrable.mp (memLp_evalEuclidean_stdGaussian p ENNReal.one_ne_top)

/-- Every multivariate polynomial evaluated on `EuclideanSpace ℝ (Fin n)` is square-integrable
under `stdGaussian`. -/
theorem memLp_two_evalEuclidean_stdGaussian (p : MvPolynomial (Fin n) ℝ) :
    MemLp (evalEuclidean p) 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  memLp_evalEuclidean_stdGaussian p ENNReal.ofNat_ne_top

/-- Any random vector with standard Gaussian law composed with a multivariate polynomial belongs
to `L^q` for every finite exponent `q < ⊤`. -/
theorem memLp_evalEuclidean_comp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (p : MvPolynomial (Fin n) ℝ) {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    MemLp (evalEuclidean p ∘ X) q P := by
  have hmap : MemLp (evalEuclidean p) q (P.map X) := by
    rw [hX.map_eq]
    exact memLp_evalEuclidean_stdGaussian p hq
  exact (memLp_map_measure_iff (measurable_evalEuclidean p).aestronglyMeasurable
    hX.aemeasurable).mp hmap

/-- Any random vector with standard Gaussian law composed with a multivariate polynomial is
integrable. -/
theorem integrable_evalEuclidean_comp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (p : MvPolynomial (Fin n) ℝ) :
    Integrable (evalEuclidean p ∘ X) P :=
  memLp_one_iff_integrable.mp (memLp_evalEuclidean_comp_of_hasLaw hX p ENNReal.one_ne_top)

/-- Any random vector with standard Gaussian law composed with a multivariate polynomial is
square-integrable. -/
theorem memLp_two_evalEuclidean_comp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (p : MvPolynomial (Fin n) ℝ) :
    MemLp (evalEuclidean p ∘ X) 2 P :=
  memLp_evalEuclidean_comp_of_hasLaw hX p ENNReal.ofNat_ne_top

end MvPolynomial

section Quasiconvex

/-- Equivalence between Mathlib's `QuasiconvexOn ℝ Set.univ f` and the convex-combination maximum
condition `f (α • x + (1 - α) • y) ≤ max (f x) (f y)` for `α ∈ [0, 1]`. -/
theorem quasiconvexOn_univ_iff_Icc {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ} :
    QuasiconvexOn ℝ Set.univ f ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x y : E, f (α • x + (1 - α) • y) ≤ max (f x) (f y) := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨fun h α hα x y ↦ h.2 trivial trivial hα.1 (sub_nonneg.mpr hα.2) (add_sub_cancel α 1),
    fun h ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  rw [hb_eq]
  exact h a ⟨ha, hab ▸ le_add_of_nonneg_right hb⟩ x y

/-- An even quasi-convex function on a real vector space attains its global minimum at `0`. -/
theorem QuasiconvexOn.apply_zero_le_of_even {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : QuasiconvexOn ℝ Set.univ f) (heven : Function.Even f) (x : E) :
    f 0 ≤ f x := by
  have h := (quasiconvexOn_univ_iff_Icc.mp hf) (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩ x (-x)
  have hmid : (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • (-x) = 0 := by
    norm_num
  rw [hmid, heven x, max_self] at h
  exact h

end Quasiconvex

namespace ProbabilityTheory

/-- A function `f : EuclideanSpace ℝ (Fin n) → ℝ` depends only on the coordinates in `s` if it
takes equal values on vectors that agree on `s`. -/
def DependsOnlyOn {n : ℕ} (s : Set (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin n), (∀ i ∈ s, x i = y i) → f x = f y

theorem dependsOnlyOn_def {n : ℕ} (s : Set (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    DependsOnlyOn s f ↔ ∀ x y : EuclideanSpace ℝ (Fin n), (∀ i ∈ s, x i = y i) → f x = f y :=
  Iff.rfl

/-- Two functions `f, g : EuclideanSpace ℝ (Fin n) → ℝ` are **unlinked** if there exist an
orthogonal transformation `L` of `EuclideanSpace ℝ (Fin n)` and an integer `k ≤ n` such that
`f ∘ L` is a function of `(x₁, ..., xₖ)` and `g ∘ L` is a function of `(xₖ₊₁, ..., xₙ)`. -/
def AreUnlinked {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (k : ℕ) (hk : k ≤ n),
    (∃ φ : (Fin k → ℝ) → ℝ, ∀ x, f (L x) = φ (fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)) ∧
      (∃ ψ : (Fin (n - k) → ℝ) → ℝ, ∀ x, g (L x) = ψ (fun j ↦ x ⟨k + j.1, by omega⟩))

theorem areUnlinked_def {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    AreUnlinked f g ↔
      ∃ (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (k : ℕ) (hk : k ≤ n),
        (∃ φ : (Fin k → ℝ) → ℝ,
            ∀ x, f (L x) = φ (fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)) ∧
          (∃ ψ : (Fin (n - k) → ℝ) → ℝ, ∀ x, g (L x) = ψ (fun j ↦ x ⟨k + j.1, by omega⟩)) :=
  Iff.rfl

private noncomputable def revLinearIsometryEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fin.revPerm)

@[simp]
private lemma revLinearIsometryEquiv_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    revLinearIsometryEquiv n x i = x i.rev := rfl

private lemma dependsOnlyOn_iff_exists_head {n k : ℕ} (hk : k ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    DependsOnlyOn {i : Fin n | i.1 < k} f ↔
      ∃ φ : (Fin k → ℝ) → ℝ,
        ∀ x, f x = φ (fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) := by
  classical
  constructor
  · intro hf
    let extHead : (Fin k → ℝ) → EuclideanSpace ℝ (Fin n) :=
      fun u ↦ WithLp.toLp 2 fun i ↦ if hi : i.1 < k then u ⟨i.1, hi⟩ else 0
    refine ⟨fun u ↦ f (extHead u), fun x ↦ ?_⟩
    exact hf x (extHead fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) fun i hi ↦ by
      simp only [extHead, Set.mem_ofPred_eq] at hi ⊢
      simp [hi]
  · rintro ⟨φ, hφ⟩ x y hxy
    rw [hφ x, hφ y]
    congr 1
    funext i
    exact hxy ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ i.2

private lemma dependsOnlyOn_iff_exists_tail {n k : ℕ} (hk : k ≤ n)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    DependsOnlyOn {i : Fin n | k ≤ i.1} g ↔
      ∃ ψ : (Fin (n - k) → ℝ) → ℝ,
        ∀ x, g x = ψ (fun j ↦ x ⟨k + j.1, by omega⟩) := by
  classical
  constructor
  · intro hg
    let extTail : (Fin (n - k) → ℝ) → EuclideanSpace ℝ (Fin n) :=
      fun v ↦ WithLp.toLp 2 fun i ↦ if hi : k ≤ i.1 then v ⟨i.1 - k, by omega⟩ else 0
    refine ⟨fun v ↦ g (extTail v), fun x ↦ ?_⟩
    exact hg x (extTail fun j ↦ x ⟨k + j.1, by omega⟩) fun i hi ↦ by
      simp only [extTail, Set.mem_ofPred_eq] at hi ⊢
      change x i = if h : k ≤ i.1 then x ⟨k + (i.1 - k), by omega⟩ else 0
      split_ifs
      have hfin : (⟨k + (i.1 - k), by omega⟩ : Fin n) = i :=
        Fin.ext (Nat.add_sub_cancel' hi)
      rw [hfin]
  · rintro ⟨ψ, hψ⟩ x y hxy
    rw [hψ x, hψ y]
    congr 1
    funext j
    exact hxy ⟨k + j.1, by omega⟩ (Nat.le_add_right k j.1)

/-- `AreUnlinked f g` holds iff there exist an orthogonal transformation `L` and a split index
`k ≤ n` such that `f ∘ L` depends only on coordinates `< k` and `g ∘ L` depends only on
coordinates `≥ k`. -/
theorem areUnlinked_iff_dependsOnlyOn {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    AreUnlinked f g ↔
      ∃ (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (k : ℕ),
        k ≤ n ∧ DependsOnlyOn {i : Fin n | i.1 < k} (f ∘ L) ∧
          DependsOnlyOn {i : Fin n | k ≤ i.1} (g ∘ L) := by
  rw [areUnlinked_def]
  refine exists_congr fun L ↦ exists_congr fun k ↦ ?_
  constructor
  · rintro ⟨hk, hf, hg⟩
    exact ⟨hk, (dependsOnlyOn_iff_exists_head hk (f ∘ L)).mpr hf,
      (dependsOnlyOn_iff_exists_tail hk (g ∘ L)).mpr hg⟩
  · rintro ⟨hk, hf, hg⟩
    exact ⟨hk, (dependsOnlyOn_iff_exists_head hk (f ∘ L)).mp hf,
      (dependsOnlyOn_iff_exists_tail hk (g ∘ L)).mp hg⟩

/-- Symmetry of the unlinked relation. -/
theorem AreUnlinked.symm {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : AreUnlinked f g) :
    AreUnlinked g f := by
  rw [areUnlinked_iff_dependsOnlyOn] at h ⊢
  obtain ⟨L, k, hk, hf, hg⟩ := h
  refine ⟨(revLinearIsometryEquiv n).trans L, n - k, Nat.sub_le n k, ?_, ?_⟩
  · intro x y hxy
    apply hg
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi
    have hi_lt : i.1 < n := i.isLt
    have hrev : i.rev.1 < n - k := by
      simp only [Fin.val_rev]
      omega
    simpa [revLinearIsometryEquiv_apply] using hxy i.rev hrev
  · intro x y hxy
    apply hf
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi
    have hi_lt : i.1 < n := i.isLt
    have hrev : n - k ≤ i.rev.1 := by
      simp only [Fin.val_rev]
      omega
    simpa [revLinearIsometryEquiv_apply] using hxy i.rev hrev

/-- Adding constants to two unlinked functions preserves the unlinked property. -/
theorem AreUnlinked.add_const {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : AreUnlinked f g)
    (c₁ c₂ : ℝ) :
    AreUnlinked (fun x ↦ f x + c₁) (fun x ↦ g x + c₂) := by
  obtain ⟨L, k, hk, ⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩ := h
  exact ⟨L, k, hk, ⟨fun u ↦ φ u + c₁, fun x ↦ by simp [hφ x]⟩,
    ⟨fun v ↦ ψ v + c₂, fun x ↦ by simp [hψ x]⟩⟩

/-- Subtracting constants from two unlinked functions preserves the unlinked property. -/
theorem AreUnlinked.sub_const {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : AreUnlinked f g)
    (c₁ c₂ : ℝ) :
    AreUnlinked (fun x ↦ f x - c₁) (fun x ↦ g x - c₂) := by
  simpa only [sub_eq_add_neg] using h.add_const (-c₁) (-c₂)

/-- Constructing `AreUnlinked f g` from an orthogonal matrix `M ∈ Matrix.orthogonalGroup (Fin n) ℝ`
and factorizations in coordinates `< k` and `≥ k`. -/
theorem areUnlinked_of_orthogonalGroup {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (M : Matrix.orthogonalGroup (Fin n) ℝ) (k : ℕ) (hk : k ≤ n)
    (hf : ∃ φ : (Fin k → ℝ) → ℝ,
      ∀ x : EuclideanSpace ℝ (Fin n),
        f ((M : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x) =
          φ (fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩))
    (hg : ∃ ψ : (Fin (n - k) → ℝ) → ℝ,
      ∀ x : EuclideanSpace ℝ (Fin n),
        g ((M : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x) =
          ψ (fun j ↦ x ⟨k + j.1, by omega⟩)) :
    AreUnlinked f g := by
  have hM : Matrix.transpose (M : Matrix (Fin n) (Fin n) ℝ) *
      (M : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp M.2
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖(M : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x‖ = ‖x‖ := by
    intro x
    have hsq : ‖(M : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change ((M : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) ⬝ᵥ
          ((M : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hM,
        Matrix.one_mulVec]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq
  let L_iso : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ⟨(M : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin, hnorm⟩
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    L_iso.toLinearIsometryEquiv rfl
  refine ⟨L, k, hk, ?_, ?_⟩
  · simpa [L, L_iso] using hf
  · simpa [L, L_iso] using hg

/-- The Kagan--Linnik--Rao U-conjecture in dimension `n`: any two multivariate polynomials on
`ℝⁿ` that are independent with respect to the standard Gaussian measure `stdGaussian` are
unlinked. -/
def UConjectureAt (n : ℕ) : Prop :=
  ∀ f g : MvPolynomial (Fin n) ℝ,
    IndepFun (MvPolynomial.evalEuclidean f) (MvPolynomial.evalEuclidean g)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) →
    AreUnlinked (MvPolynomial.evalEuclidean f) (MvPolynomial.evalEuclidean g)

theorem uConjectureAt_def (n : ℕ) :
    UConjectureAt n ↔
      ∀ f g : MvPolynomial (Fin n) ℝ,
        IndepFun (MvPolynomial.evalEuclidean f) (MvPolynomial.evalEuclidean g)
          (stdGaussian (EuclideanSpace ℝ (Fin n))) →
        AreUnlinked (MvPolynomial.evalEuclidean f) (MvPolynomial.evalEuclidean g) :=
  Iff.rfl

/-- The open **Kagan--Linnik--Rao U-conjecture** (1973): for every `n ≥ 2`, two polynomials on
`ℝⁿ` that are independent under the standard Gaussian measure are unlinked. -/
def KaganLinnikRaoUConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → UConjectureAt n

theorem kaganLinnikRaoUConjecture_def :
    KaganLinnikRaoUConjecture ↔ ∀ n : ℕ, 2 ≤ n → UConjectureAt n :=
  Iff.rfl

end ProbabilityTheory

end Papers.«arxiv_2012_14568»
