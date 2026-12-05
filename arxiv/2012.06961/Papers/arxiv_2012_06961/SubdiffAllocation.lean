module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Xiaocheng Li, Jiawei Zhang,
   "Online Stochastic Optimization with Wasserstein Based Non-stationarity", arXiv:2012.06961,
   https://arxiv.org/abs/2012.06961. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2012_06961.DualAndWasserstein

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Subdifferential Budget Allocation and Proposition `uppernew2`

Formalizes the optimal per-period budget allocation `IsOptimalAllocation`, proves its unconditional
existence via the Moreau–Rockafellar subdifferential sum rule on the nonnegative orthant, connects
it to the paper's Lagrangian argmax prescription `\eqref{new2007}` under KKT or differentiability
of the dual objective `L`, and proves Proposition `\ref{uppernew2}` for `arXiv:2012.06961`.

## Main declarations

* `IsOptimalAllocation`, `isOptimalAllocation_def`, `isOptimalAllocation_iff`, and accessors
  `IsOptimalAllocation.gamma_nonneg`, `IsOptimalAllocation.gamma_le_one`,
  `IsOptimalAllocation.sum_gamma_le`, `IsOptimalAllocation.sum_mul_eq`,
  `IsOptimalAllocation.isMinOn_dualLt`, `IsOptimalAllocation.dualL_eq_sum_dualLt`.
* `exists_optimalAllocation`, `exists_dualL_minimizer_and_optimalAllocation`: unconditional
  existence of an optimal budget allocation via Moreau–Rockafellar subdifferential decomposition.
* `isOptimalAllocation_of_argmax_kkt`, `isOptimalAllocation_of_argmax_differentiableAt`:
  connection to `\eqref{new2007}` when KKT complementary slackness or differentiability of `dualL`
  holds at `p*`.
* `sInf_dualLt_eq`, `prop_uppernew2`: Proposition `\ref{uppernew2}` establishing the shared
  minimizer `p*` across all `L_t` and the dual decomposition upper bound on `E[R_T^*]`.

## Source correspondence

Formalizes Section 3.1 (`\eqref{new p_star}`, `\eqref{new2007}`, Proposition `\ref{uppernew2}`)
and Appendix A.2 (proof of Proposition `\ref{uppernew2}`) of `arXiv:2012.06961`.

## Formalization Notes

Equations `\eqref{new2007}` and `\eqref{2007}` in `arXiv:2012.06961` define `γ_t` using an
arbitrary pointwise Lagrangian maximizer `x*(θ)` and implicitly differentiate `L` at `p*`. When
`L` is non-differentiable at `p*`, an arbitrary maximizer can violate complementary slackness
`cᵀ p* = ∑ t, γ_tᵀ p*`. Here `exists_optimalAllocation` repairs this unconditionally via convex
subdifferential decomposition, while `isOptimalAllocation_of_argmax_differentiableAt` recovers
the exact `\eqref{new2007}` formula whenever `dualL` is differentiable at `p*`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2012_06961

/-! ### 1. Optimal Budget Allocation Predicate -/

/-- A per-period budget allocation `γ : Fin T → Fin m → ℝ` is optimal relative to a dual solution
`pStar` when each `γ t i ∈ [0, 1]`, total allocations do not exceed `c`, complementary slackness
`cᵀ p* = ∑ t, γ_tᵀ p*` holds, and `p*` minimizes every decomposed dual function `dualLt (γ t) (P t)`
over the nonnegative orthant. -/
def IsOptimalAllocation {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (P : Fin T → Measure Θ) (pStar : Fin m → ℝ) (γ : Fin T → Fin m → ℝ) : Prop :=
  (∀ t i, 0 ≤ γ t i ∧ γ t i ≤ 1) ∧
  (∀ i, ∑ t : Fin T, γ t i ≤ c i) ∧
  (∑ i : Fin m, c i * pStar i = ∑ t : Fin T, ∑ i : Fin m, γ t i * pStar i) ∧
  (∀ t : Fin T, IsMinOn (dualLt X f g (γ t) (P t)) {p | ∀ i, 0 ≤ p i} pStar)

lemma isOptimalAllocation_def {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (P : Fin T → Measure Θ) (pStar : Fin m → ℝ) (γ : Fin T → Fin m → ℝ) :
    IsOptimalAllocation X f g c P pStar γ =
      ((∀ t i, 0 ≤ γ t i ∧ γ t i ≤ 1) ∧
       (∀ i, ∑ t : Fin T, γ t i ≤ c i) ∧
       (∑ i : Fin m, c i * pStar i = ∑ t : Fin T, ∑ i : Fin m, γ t i * pStar i) ∧
       (∀ t : Fin T, IsMinOn (dualLt X f g (γ t) (P t)) {p | ∀ i, 0 ≤ p i} pStar)) := by rfl

@[simp]
lemma isOptimalAllocation_iff {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
    {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {c : Fin m → ℝ}
    {P : Fin T → Measure Θ} {pStar : Fin m → ℝ} {γ : Fin T → Fin m → ℝ} :
    IsOptimalAllocation X f g c P pStar γ ↔
      (∀ t i, 0 ≤ γ t i ∧ γ t i ≤ 1) ∧
      (∀ i, ∑ t : Fin T, γ t i ≤ c i) ∧
      (∑ i : Fin m, c i * pStar i = ∑ t : Fin T, ∑ i : Fin m, γ t i * pStar i) ∧
      (∀ t : Fin T, IsMinOn (dualLt X f g (γ t) (P t)) {p | ∀ i, 0 ≤ p i} pStar) := Iff.rfl

section OptimalAllocationAccessors

variable {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {c : Fin m → ℝ}
  {P : Fin T → Measure Θ} {pStar : Fin m → ℝ} {γ : Fin T → Fin m → ℝ}

lemma IsOptimalAllocation.gamma_nonneg (hγ : IsOptimalAllocation X f g c P pStar γ)
    (t : Fin T) (i : Fin m) : 0 ≤ γ t i :=
  ((isOptimalAllocation_iff.mp hγ).1 t i).1

lemma IsOptimalAllocation.gamma_le_one (hγ : IsOptimalAllocation X f g c P pStar γ)
    (t : Fin T) (i : Fin m) : γ t i ≤ 1 :=
  ((isOptimalAllocation_iff.mp hγ).1 t i).2

lemma IsOptimalAllocation.sum_gamma_le (hγ : IsOptimalAllocation X f g c P pStar γ)
    (i : Fin m) : ∑ t : Fin T, γ t i ≤ c i :=
  (isOptimalAllocation_iff.mp hγ).2.1 i

lemma IsOptimalAllocation.sum_mul_eq (hγ : IsOptimalAllocation X f g c P pStar γ) :
    ∑ i : Fin m, c i * pStar i = ∑ t : Fin T, ∑ i : Fin m, γ t i * pStar i :=
  (isOptimalAllocation_iff.mp hγ).2.2.1

lemma IsOptimalAllocation.isMinOn_dualLt (hγ : IsOptimalAllocation X f g c P pStar γ)
    (t : Fin T) : IsMinOn (dualLt X f g (γ t) (P t)) {p | ∀ i, 0 ≤ p i} pStar :=
  (isOptimalAllocation_iff.mp hγ).2.2.2 t

/-- Under an optimal allocation `γ`, the total dual objective at `p*` decomposes as the sum of the
per-period dual functions: `L(p*) = ∑ t, L_t(p*)`. -/
theorem IsOptimalAllocation.dualL_eq_sum_dualLt (hγ : IsOptimalAllocation X f g c P pStar γ) :
    dualL X f g c P pStar = ∑ t : Fin T, dualLt X f g (γ t) (P t) pStar := by
  simp only [dualL_def, dualLt_def, Finset.sum_add_distrib, hγ.sum_mul_eq]

end OptimalAllocationAccessors

/-! ### 2. Subdifferential Helpers and Unconditional Existence via Moreau–Rockafellar -/

section SubdiffHelpers

private lemma pi_eq_sum_single {m : ℕ} (p : Fin m → ℝ) :
    p = ∑ i : Fin m, p i • Pi.single i (1 : ℝ) := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma strongDual_apply_eq_sum {m : ℕ} (ℓ : StrongDual ℝ (Fin m → ℝ)) (p : Fin m → ℝ) :
    ℓ p = ∑ i : Fin m, p i * ℓ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_single p]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma convex_nonnegOrthant (m : ℕ) :
    Convex ℝ {p : Fin m → ℝ | ∀ i, 0 ≤ p i} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hp₁ i)) (mul_nonneg hb (hp₂ i))

private lemma erealIndicator_add_coe_eq_ite {E : Type*} (K : Set E) [DecidablePred (· ∈ K)]
    (u : E → ℝ) (z : E) :
    TauCeti.erealIndicator K z + (u z : EReal) = if z ∈ K then (u z : EReal) else ⊤ := by
  by_cases hz : z ∈ K
  · simp [hz]
  · simp [hz, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]

private lemma isProper_erealIndicator_add_coe {E : Type*} {K : Set E} (hK : K.Nonempty)
    (u : E → ℝ) :
    TauCeti.IsProper (fun z ↦ TauCeti.erealIndicator K z + (u z : EReal)) := by
  classical
  have heq : (fun z ↦ TauCeti.erealIndicator K z + (u z : EReal)) =
      fun z ↦ if z ∈ K then (u z : EReal) else ⊤ :=
    funext fun z ↦ erealIndicator_add_coe_eq_ite K u z
  rw [heq, TauCeti.isProper_iff]
  refine ⟨fun z ↦ TauCeti.ite_ne_bot z, ?_⟩
  obtain ⟨z₀, hz₀⟩ := hK
  exact ⟨z₀, by simp [hz₀]⟩

private lemma convex_epigraph_erealIndicator_add_coe {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {K : Set E} (hK : Convex ℝ K) {u : E → ℝ} (hu : ConvexOn ℝ Set.univ u) :
    Convex ℝ {p : E × ℝ | TauCeti.erealIndicator K p.1 + (u p.1 : EReal) ≤ p.2} := by
  classical
  have heq : {p : E × ℝ | TauCeti.erealIndicator K p.1 + (u p.1 : EReal) ≤ p.2} =
      {p : E × ℝ | (if p.1 ∈ K then (u p.1 : EReal) else ⊤) ≤ p.2} := by
    ext p
    simp [erealIndicator_add_coe_eq_ite]
  rw [heq]
  exact TauCeti.convexOn_iff_convex_epigraph_ite.mp (hu.subset (Set.subset_univ K) hK)

private lemma convexOn_finsetSum {E ι : Type*} [AddCommMonoid E] [SMul ℝ E]
    {s : Finset ι} {u : ι → E → ℝ} (hu : ∀ t ∈ s, ConvexOn ℝ Set.univ (u t)) :
    ConvexOn ℝ Set.univ (fun z ↦ ∑ t ∈ s, u t z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t ht ↦ (hu t ht).2 (mem_univ x) (mem_univ y) ha hb hab

private lemma mem_subdifferential_erealIndicator_add_finsetSum {E ι : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    (s : Finset ι) (u : ι → E → ℝ)
    (hu_conv : ∀ t ∈ s, ConvexOn ℝ Set.univ (u t))
    (hu_cont : ∀ t ∈ s, Continuous (u t))
    {x : E} {ℓ : StrongDual ℝ E}
    (hℓ : ℓ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
      (fun z ↦ TauCeti.erealIndicator K z + ((∑ t ∈ s, u t z : ℝ) : EReal)) x) :
    ∃ (ℓ₀ : StrongDual ℝ E) (η : ι → StrongDual ℝ E),
      ℓ₀ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (TauCeti.erealIndicator K) x ∧
      (∀ t ∈ s, η t ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ (u t z : EReal)) x) ∧
      ℓ = ℓ₀ + ∑ t ∈ s, η t := by
  classical
  induction s using Finset.induction_on generalizing ℓ with
  | empty =>
    refine ⟨ℓ, 0, ?_, by simp, by simp⟩
    simpa only [Finset.sum_empty, EReal.coe_zero, add_zero] using hℓ
  | @insert a s ha ih =>
    have hfun : (fun z ↦ TauCeti.erealIndicator K z + ((∑ t ∈ insert a s, u t z : ℝ) : EReal)) =
        fun z ↦ (TauCeti.erealIndicator K z + ((∑ t ∈ s, u t z : ℝ) : EReal)) +
          (u a z : EReal) := by
      ext z
      rw [Finset.sum_insert ha, EReal.coe_add, add_assoc, add_comm (u a z : EReal), ← add_assoc]
    rw [hfun] at hℓ
    have hs_conv : ConvexOn ℝ Set.univ (fun z ↦ ∑ t ∈ s, u t z) :=
      convexOn_finsetSum fun t ht ↦ hu_conv t (Finset.mem_insert_of_mem ht)
    have hsum := TauCeti.subdifferential_add_coe_of_continuous
      (isProper_erealIndicator_add_coe hK_ne (fun z ↦ ∑ t ∈ s, u t z))
      (convex_epigraph_erealIndicator_add_coe hK_conv hs_conv)
      (hu_conv a (Finset.mem_insert_self a s))
      (hu_cont a (Finset.mem_insert_self a s)) x
    rw [hsum] at hℓ
    rcases Set.mem_add.mp hℓ with ⟨ℓ₁, hℓ₁, ηa, hηa, rfl⟩
    obtain ⟨ℓ₀, η, hℓ₀, hη, rfl⟩ := ih
      (fun t ht ↦ hu_conv t (Finset.mem_insert_of_mem ht))
      (fun t ht ↦ hu_cont t (Finset.mem_insert_of_mem ht)) hℓ₁
    refine ⟨ℓ₀, Function.update η a ηa, hℓ₀, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | hts
      · simpa using hηa
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hts ha)]
        exact hη t hts
    · rw [Finset.sum_insert ha, Function.update_self]
      have hcongr : ∑ t ∈ s, Function.update η a ηa t = ∑ t ∈ s, η t :=
        Finset.sum_congr rfl fun t ht ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem ht ha)]
      rw [hcongr]
      abel

private lemma subdifferential_linear_coord {m : ℕ} (c pStar : Fin m → ℝ)
    {ℓ : StrongDual ℝ (Fin m → ℝ)}
    (hℓ : ℓ ∈ TauCeti.subdifferential (topDualPairing ℝ (Fin m → ℝ)).flip
      (fun p : Fin m → ℝ ↦ ((∑ i : Fin m, c i * p i : ℝ) : EReal)) pStar) (i : Fin m) :
    ℓ (Pi.single i 1) = c i := by
  classical
  have hineq := (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ (Fin m → ℝ)).flip
    (fun p : Fin m → ℝ ↦ ∑ j : Fin m, c j * p j)).mp hℓ
  let e : Fin m → ℝ := Pi.single i (1 : ℝ)
  have h1 := hineq (pStar + e)
  have h2 := hineq (pStar - e)
  simp only [add_sub_cancel_left, sub_sub_cancel_left, map_neg, LinearMap.neg_apply,
    LinearMap.flip_apply, topDualPairing_apply] at h1 h2
  have hadd : ∑ j : Fin m, c j * (pStar + e) j = (∑ j : Fin m, c j * pStar j) + c i := by
    have hpt : ∀ j : Fin m, c j * (pStar + e) j = c j * pStar j + c j * e j := fun j ↦ by
      simp [Pi.add_apply, mul_add]
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hji; simp [e, Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsub : ∑ j : Fin m, c j * (pStar - e) j = (∑ j : Fin m, c j * pStar j) - c i := by
    have hpt : ∀ j : Fin m, c j * (pStar - e) j = c j * pStar j - c j * e j := fun j ↦ by
      simp [Pi.sub_apply, mul_sub]
    simp_rw [hpt, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hji; simp [e, Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  change ℓ e = c i
  linarith

private lemma normalCone_nonnegOrthant {m : ℕ} {pStar : Fin m → ℝ}
    (hpStar : ∀ i, 0 ≤ pStar i) {ℓ₀ : StrongDual ℝ (Fin m → ℝ)}
    (hℓ₀ : ℓ₀ ∈ TauCeti.subdifferential (topDualPairing ℝ (Fin m → ℝ)).flip
      (TauCeti.erealIndicator {p : Fin m → ℝ | ∀ i, 0 ≤ p i}) pStar) :
    (∀ i, ℓ₀ (Pi.single i 1) ≤ 0) ∧ ∑ i : Fin m, pStar i * ℓ₀ (Pi.single i 1) = 0 := by
  classical
  have hsub := fun p' ↦ TauCeti.add_le_of_mem_subdifferential
    (topDualPairing ℝ (Fin m → ℝ)).flip hℓ₀ p'
  have hle_zero : ∀ i : Fin m, ℓ₀ (Pi.single i 1) ≤ 0 := fun i ↦ by
    have hmem : pStar + Pi.single i (1 : ℝ) ∈ {p : Fin m → ℝ | ∀ j, 0 ≤ p j} := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [add_nonneg (hpStar j) zero_le_one]
      · simp [Pi.single_eq_of_ne hji, hpStar j]
    have h1 := hsub (pStar + Pi.single i 1)
    rw [TauCeti.erealIndicator_of_mem hpStar, TauCeti.erealIndicator_of_mem hmem, zero_add] at h1
    simp only [LinearMap.flip_apply, topDualPairing_apply, add_sub_cancel_left] at h1
    exact EReal.coe_le_coe_iff.mp (by simpa using h1)
  have hzero_ge : 0 ≤ ∑ i : Fin m, pStar i * ℓ₀ (Pi.single i 1) := by
    have hmem0 : (0 : Fin m → ℝ) ∈ {p : Fin m → ℝ | ∀ j, 0 ≤ p j} := fun _ ↦ le_rfl
    have h1 := hsub 0
    rw [TauCeti.erealIndicator_of_mem hpStar, TauCeti.erealIndicator_of_mem hmem0, zero_add] at h1
    simp only [zero_sub, map_neg, LinearMap.neg_apply, LinearMap.flip_apply,
      topDualPairing_apply] at h1
    have hneg : -ℓ₀ pStar ≤ 0 := EReal.coe_le_coe_iff.mp (by simpa using h1)
    rw [strongDual_apply_eq_sum] at hneg
    linarith
  have hzero_le : ∑ i : Fin m, pStar i * ℓ₀ (Pi.single i 1) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hpStar i) (hle_zero i)
  exact ⟨hle_zero, le_antisymm hzero_le hzero_ge⟩

end SubdiffHelpers

section AllocationExistence

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ} {c : Fin m → ℝ}

/-- **Unconditional existence of an optimal budget allocation** (repairing Erratum 2 in the
non-differentiable case): for any dual minimizer `p* ≥ 0` of `dualL X f g c P`, Moreau–Rockafellar
subdifferential calculus yields `γ : Fin T → Fin m → ℝ` satisfying `IsOptimalAllocation`. -/
theorem exists_optimalAllocation (h : AssumptionOne X f g q)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {pStar : Fin m → ℝ} (hpStar : ∀ i, 0 ≤ pStar i)
    (hmin : IsMinOn (dualL X f g c P) {p | ∀ i, 0 ≤ p i} pStar) :
    ∃ γ : Fin T → Fin m → ℝ, IsOptimalAllocation X f g c P pStar γ := by
  classical
  let K : Set (Fin m → ℝ) := {p | ∀ i, 0 ≤ p i}
  have hK_ne : K.Nonempty := ⟨0, fun _ ↦ le_rfl⟩
  have hK_conv : Convex ℝ K := convex_nonnegOrthant m
  have hpStar_mem : pStar ∈ K := hpStar
  let uc : (Fin m → ℝ) → ℝ := fun p ↦ ∑ i : Fin m, c i * p i
  have huc_cont : Continuous uc :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have huc_conv : ConvexOn ℝ Set.univ uc := by
    refine ⟨convex_univ, fun p₁ _ p₂ _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [uc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  let Φ : (Fin m → ℝ) → EReal :=
    fun p ↦ (TauCeti.erealIndicator K p + ((∑ t : Fin T, dualLQ X f g (P t) p : ℝ) : EReal)) +
      (uc p : EReal)
  have h0_mem : (0 : StrongDual ℝ (Fin m → ℝ)) ∈
      TauCeti.subdifferential (topDualPairing ℝ (Fin m → ℝ)).flip Φ pStar := by
    rw [TauCeti.mem_subdifferential_iff]
    have hΦ_star : Φ pStar = (dualL X f g c P pStar : EReal) := by
      dsimp only [Φ, uc]
      rw [TauCeti.erealIndicator_of_mem hpStar_mem, zero_add, ← EReal.coe_add, dualL_def, add_comm]
    refine ⟨hΦ_star ▸ EReal.coe_ne_bot _, hΦ_star ▸ EReal.coe_ne_top _, fun p ↦ ?_⟩
    simp only [LinearMap.flip_apply, topDualPairing_apply, zero_apply, EReal.coe_zero, add_zero,
      hΦ_star]
    by_cases hp : p ∈ K
    · have hΦ_p : Φ p = (dualL X f g c P p : EReal) := by
        dsimp only [Φ, uc]
        rw [TauCeti.erealIndicator_of_mem hp, zero_add, ← EReal.coe_add, dualL_def, add_comm]
      rw [hΦ_p, EReal.coe_le_coe_iff]
      exact hmin hp
    · simp only [Φ, TauCeti.erealIndicator_of_notMem hp,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hsum_conv : ConvexOn ℝ Set.univ (fun p ↦ ∑ t : Fin T, dualLQ X f g (P t) p) :=
    convexOn_finsetSum fun t _ ↦ dualLQ_convex h (P t)
  have hsplit := TauCeti.subdifferential_add_coe_of_continuous
    (isProper_erealIndicator_add_coe hK_ne (fun p ↦ ∑ t : Fin T, dualLQ X f g (P t) p))
    (convex_epigraph_erealIndicator_add_coe hK_conv hsum_conv) huc_conv huc_cont pStar
  change (0 : StrongDual ℝ (Fin m → ℝ)) ∈
      TauCeti.subdifferential (topDualPairing ℝ (Fin m → ℝ)).flip
        (fun p ↦ (TauCeti.erealIndicator K p + ((∑ t : Fin T, dualLQ X f g (P t) p : ℝ) : EReal)) +
          (uc p : EReal)) pStar at h0_mem
  rw [hsplit] at h0_mem
  rcases Set.mem_add.mp h0_mem with ⟨ℓ₁, hℓ₁, ℓc, hℓc, hsum0⟩
  obtain ⟨ℓ₀, η, hℓ₀, hη, rfl⟩ := mem_subdifferential_erealIndicator_add_finsetSum
    hK_ne hK_conv Finset.univ (fun t ↦ dualLQ X f g (P t))
    (fun t _ ↦ dualLQ_convex h (P t)) (fun t _ ↦ continuous_dualLQ h (P t)) hℓ₁
  have hℓc_coord : ∀ i : Fin m, ℓc (Pi.single i 1) = c i :=
    subdifferential_linear_coord c pStar hℓc
  obtain ⟨hℓ₀_nonpos, hℓ₀_slack⟩ := normalCone_nonnegOrthant hpStar hℓ₀
  let γ : Fin T → Fin m → ℝ := fun t i ↦ -η t (Pi.single i 1)
  have hbalance : ∀ i : Fin m, c i - ∑ t : Fin T, γ t i = -ℓ₀ (Pi.single i 1) := fun i ↦ by
    have h0i : (ℓ₀ + (∑ t : Fin T, η t) + ℓc) (Pi.single i 1) = 0 := by
      rw [hsum0]; rfl
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, hℓc_coord i] at h0i
    simp only [γ, Finset.sum_neg_distrib]
    linarith
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · intro t i
    have hηt := (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ (Fin m → ℝ)).flip
      (dualLQ X f g (P t))).mp (hη t (Finset.mem_univ t))
    constructor
    · have h1 := hηt (pStar + Pi.single i 1)
      simp only [LinearMap.flip_apply, topDualPairing_apply, add_sub_cancel_left] at h1
      have hant : dualLQ X f g (P t) (pStar + Pi.single i 1) ≤ dualLQ X f g (P t) pStar :=
        dualLQ_antitone h (P t) fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp
          · simp [Pi.single_eq_of_ne hji]
      dsimp only [γ]
      linarith
    · have hupd : pStar - Pi.single i 1 = Function.update pStar i (pStar i - 1) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji, Function.update_of_ne hji]
      have h1 := hηt (pStar - Pi.single i 1)
      simp only [sub_sub_cancel_left, map_neg, LinearMap.neg_apply, LinearMap.flip_apply,
        topDualPairing_apply] at h1
      rw [hupd] at h1
      have hstep := dualLQ_update_sub_le_add h (P t) pStar i zero_le_one
      dsimp only [γ]
      linarith
  · intro i
    have hb := hbalance i
    have hnp := hℓ₀_nonpos i
    linarith
  · have hdiff : (∑ i : Fin m, c i * pStar i) - ∑ t : Fin T, ∑ i : Fin m, γ t i * pStar i = 0 := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin m,
          c i * pStar i - ∑ t : Fin T, γ t i * pStar i = -(pStar i * ℓ₀ (Pi.single i 1)) :=
        fun i ↦ by
          rw [← Finset.sum_mul, ← sub_mul, hbalance i]
          ring
      simp_rw [hterm, Finset.sum_neg_distrib, hℓ₀_slack, neg_zero]
    linarith
  · intro t p _
    have hηt := (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ (Fin m → ℝ)).flip
      (dualLQ X f g (P t))).mp (hη t (Finset.mem_univ t)) p
    rw [LinearMap.flip_apply, topDualPairing_apply, strongDual_apply_eq_sum] at hηt
    simp only [Pi.sub_apply] at hηt
    have hlin : ∑ i : Fin m, (p i - pStar i) * η t (Pi.single i 1) =
        (∑ i : Fin m, γ t i * pStar i) - ∑ i : Fin m, γ t i * p i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [γ]
      ring
    change dualLt X f g (γ t) (P t) pStar ≤ dualLt X f g (γ t) (P t) p
    simp only [dualLt_def]
    linarith

/-- Combined existence of a bounded dual minimizer `p* ∈ [0, q]^m` and an optimal budget
allocation `γ` for `dualL X f g c P`. -/
theorem exists_dualL_minimizer_and_optimalAllocation (h : AssumptionOne X f g q)
    (hf0 : ZeroActionNonneg f) (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] :
    ∃ (pStar : Fin m → ℝ) (γ : Fin T → Fin m → ℝ),
      (∀ i, pStar i ∈ Icc 0 q) ∧
      IsMinOn (dualL X f g c P) {p | ∀ i, 0 ≤ p i} pStar ∧
      IsOptimalAllocation X f g c P pStar γ := by
  obtain ⟨pStar, hpStar_box, hpStar_min⟩ := exists_dualL_minimizer_in_box h hf0 hc P
  have hpStar_nn : ∀ i, 0 ≤ pStar i := fun i ↦ (hpStar_box i).1
  have hmin : IsMinOn (dualL X f g c P) {p | ∀ i, 0 ≤ p i} pStar := fun p hp ↦ hpStar_min p hp
  obtain ⟨γ, hγ⟩ := exists_optimalAllocation h P hpStar_nn hmin
  exact ⟨pStar, γ, hpStar_box, hmin, hγ⟩

end AllocationExistence

/-! ### 3. Connection to the Paper's Argmax Prescription `\eqref{new2007}` -/

section ArgmaxSpecialization

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ} {c : Fin m → ℝ}

private lemma integrable_g_comp (h : AssumptionOne X f g q) (Q : Measure Θ)
    [IsProbabilityMeasure Q] {xStar : Θ → Fin k → ℝ} (hx_meas : Measurable xStar)
    (hx_mem : ∀ θ, xStar θ ∈ X) (i : Fin m) :
    Integrable (fun θ ↦ g (xStar θ) θ i) Q := by
  have := h.secondCountableTopology
  exact Integrable.of_bound
    (measurable_comp_continuousOn_closed (h.continuousOn_g_prod i)
      (hx_meas.prodMk measurable_id) fun θ ↦ ⟨hx_mem θ, mem_univ _⟩).aestronglyMeasurable 1
    (Eventually.of_forall fun θ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h.g_nonneg _ (hx_mem θ) θ i)]
      exact h.g_le_one _ (hx_mem θ) θ i)

/-- Any measurable pointwise Lagrangian maximizer `x*` at `p*` automatically defines a subgradient
`-γ_t ∈ ∂L_{P_t}(p*)`, so `p*` globally minimizes `dualLt (γ_t) (P_t)` and `γ_t ∈ [0, 1]^m`. -/
theorem dualLt_le_of_argmax (h : AssumptionOne X f g q) (Q : Measure Θ) [IsProbabilityMeasure Q]
    (pStar : Fin m → ℝ) {xStar : Θ → Fin k → ℝ} (hx_meas : Measurable xStar)
    (hx_mem : ∀ θ, xStar θ ∈ X)
    (hx_opt : ∀ θ, f (xStar θ) θ - ∑ i : Fin m, pStar i * g (xStar θ) θ i =
      dualH X f g pStar θ) (p : Fin m → ℝ) :
    dualLt X f g (fun i ↦ ∫ θ, g (xStar θ) θ i ∂Q) Q pStar ≤
      dualLt X f g (fun i ↦ ∫ θ, g (xStar θ) θ i ∂Q) Q p := by
  have hpt : ∀ θ, dualH X f g pStar θ + ∑ i : Fin m, (pStar i - p i) * g (xStar θ) θ i ≤
      dualH X f g p θ := fun θ ↦ by
    have hlb := le_dualH h (hx_mem θ) p θ
    have hdiff : ∑ i : Fin m, (pStar i - p i) * g (xStar θ) θ i =
        (∑ i : Fin m, pStar i * g (xStar θ) θ i) - ∑ i : Fin m, p i * g (xStar θ) θ i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hx_opt θ]
  have hint_g : ∀ i : Fin m, Integrable (fun θ ↦ (pStar i - p i) * g (xStar θ) θ i) Q := fun i ↦
    (integrable_g_comp h Q hx_meas hx_mem i).const_mul _
  have hint_sum : Integrable (fun θ ↦ ∑ i : Fin m, (pStar i - p i) * g (xStar θ) θ i) Q :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_g i
  have hint : ∫ θ, (dualH X f g pStar θ + ∑ i : Fin m, (pStar i - p i) * g (xStar θ) θ i) ∂Q ≤
      ∫ θ, dualH X f g p θ ∂Q :=
    integral_mono ((integrable_dualH h pStar Q).add hint_sum) (integrable_dualH h p Q) hpt
  rw [integral_add (integrable_dualH h pStar Q) hint_sum,
    integral_finsetSum Finset.univ fun i _ ↦ hint_g i] at hint
  simp only [integral_const_mul] at hint
  have hsplit : ∑ i : Fin m, (pStar i - p i) * ∫ θ, g (xStar θ) θ i ∂Q =
      (∑ i : Fin m, (∫ θ, g (xStar θ) θ i ∂Q) * pStar i) -
        ∑ i : Fin m, (∫ θ, g (xStar θ) θ i ∂Q) * p i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [dualLt_def, dualLQ_def]
  linarith

/-- If `γ_t = E_{P_t}[g(x*(θ); θ)]` (equation `\eqref{new2007}`) satisfies primal feasibility and
complementary slackness at `p*`, then `γ` is an optimal budget allocation. -/
theorem isOptimalAllocation_of_argmax_kkt (h : AssumptionOne X f g q)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (pStar : Fin m → ℝ) {xStar : Θ → Fin k → ℝ} (hx_meas : Measurable xStar)
    (hx_mem : ∀ θ, xStar θ ∈ X)
    (hx_opt : ∀ θ, f (xStar θ) θ - ∑ i : Fin m, pStar i * g (xStar θ) θ i =
      dualH X f g pStar θ)
    (hcap : ∀ i : Fin m, ∑ t : Fin T, ∫ θ, g (xStar θ) θ i ∂(P t) ≤ c i)
    (hslack : ∀ i : Fin m, (c i - ∑ t : Fin T, ∫ θ, g (xStar θ) θ i ∂(P t)) * pStar i = 0) :
    IsOptimalAllocation X f g c P pStar (fun t i ↦ ∫ θ, g (xStar θ) θ i ∂(P t)) := by
  refine ⟨fun t i ↦ ⟨?_, ?_⟩, hcap, ?_, fun t p _ ↦ dualLt_le_of_argmax h (P t) pStar hx_meas
    hx_mem hx_opt p⟩
  · exact integral_nonneg fun θ ↦ h.g_nonneg _ (hx_mem θ) θ i
  · have := integral_mono (integrable_g_comp h (P t) hx_meas hx_mem i)
      (integrable_const (μ := P t) (1 : ℝ)) fun θ ↦ h.g_le_one _ (hx_mem θ) θ i
    simpa using this
  · have hdiff : (∑ i : Fin m, c i * pStar i) -
        ∑ t : Fin T, ∑ i : Fin m, (∫ θ, g (xStar θ) θ i ∂(P t)) * pStar i = 0 := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_mul, ← sub_mul]
      exact hslack i
    linarith

private lemma fderiv_nonneg_of_eventually_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {D : E →L[ℝ] ℝ} {x v : E} (hF : HasFDerivAt F D x)
    {L₀ : ℝ} (hge : ∀ᶠ t : ℝ in 𝓝[>] 0, L₀ ≤ t⁻¹ * (F (x + t • v) - F x)) :
    L₀ ≤ D v := by
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hF0 : HasFDerivAt F D (x + (0 : ℝ) • v) := by simpa using hF
  have hcomp : HasDerivAt (F ∘ fun t : ℝ ↦ x + t • v) (D v) 0 := hF0.comp_hasDerivAt 0 hpath
  have htend := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
  have htend_pos : Tendsto (fun t : ℝ ↦ t⁻¹ * (F (x + t • v) - F x)) (𝓝[>] 0) (𝓝 (D v)) := by
    have hmono := htend.mono_left (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ ht ↦ ne_of_gt ht)
    simpa [Function.comp_apply, smul_eq_mul] using hmono
  exact ge_of_tendsto htend_pos hge

/-- **Differentiable recovery of `\eqref{new2007}`**: when `dualL X f g c P` is differentiable at
a dual minimizer `p* ≥ 0`, every measurable pointwise Lagrangian maximizer `x*` yields an
`IsOptimalAllocation` via the exact paper formula `γ_t = E_{P_t}[g(x*(θ); θ)]`. -/
theorem isOptimalAllocation_of_argmax_differentiableAt (h : AssumptionOne X f g q)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {pStar : Fin m → ℝ} (hpStar : ∀ i, 0 ≤ pStar i)
    (hmin : IsMinOn (dualL X f g c P) {p | ∀ i, 0 ≤ p i} pStar)
    (hdiff : DifferentiableAt ℝ (dualL X f g c P) pStar)
    {xStar : Θ → Fin k → ℝ} (hx_meas : Measurable xStar)
    (hx_mem : ∀ θ, xStar θ ∈ X)
    (hx_opt : ∀ θ, f (xStar θ) θ - ∑ i : Fin m, pStar i * g (xStar θ) θ i =
      dualH X f g pStar θ) :
    IsOptimalAllocation X f g c P pStar (fun t i ↦ ∫ θ, g (xStar θ) θ i ∂(P t)) := by
  classical
  let γ : Fin T → Fin m → ℝ := fun t i ↦ ∫ θ, g (xStar θ) θ i ∂(P t)
  set D := fderiv ℝ (dualL X f g c P) pStar
  have hD : HasFDerivAt (dualL X f g c P) D pStar := hdiff.hasFDerivAt
  have hsubgrad : ∀ p : Fin m → ℝ,
      dualL X f g c P pStar + ∑ i : Fin m, (p i - pStar i) * (c i - ∑ t : Fin T, γ t i) ≤
        dualL X f g c P p := fun p ↦ by
    have hsum : ∑ t : Fin T, dualLt X f g (γ t) (P t) pStar ≤
        ∑ t : Fin T, dualLt X f g (γ t) (P t) p :=
      Finset.sum_le_sum fun t _ ↦ dualLt_le_of_argmax h (P t) pStar hx_meas hx_mem hx_opt p
    simp only [dualLt_def, Finset.sum_add_distrib] at hsum
    have hswap1 : ∑ t : Fin T, ∑ i : Fin m, γ t i * p i =
        ∑ i : Fin m, (∑ t : Fin T, γ t i) * p i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul ..).symm
    have hswap2 : ∑ t : Fin T, ∑ i : Fin m, γ t i * pStar i =
        ∑ i : Fin m, (∑ t : Fin T, γ t i) * pStar i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul ..).symm
    have halg : ∑ i : Fin m, (p i - pStar i) * (c i - ∑ t : Fin T, γ t i) =
        ((∑ i : Fin m, c i * p i) - ∑ i : Fin m, c i * pStar i) -
          ((∑ t : Fin T, ∑ i : Fin m, γ t i * p i) -
            ∑ t : Fin T, ∑ i : Fin m, γ t i * pStar i) := by
      rw [hswap1, hswap2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [dualL_def]
    linarith
  have hD_le : ∀ v : Fin m → ℝ, ∑ i : Fin m, v i * (c i - ∑ t : Fin T, γ t i) ≤ D v := fun v ↦
    fderiv_nonneg_of_eventually_ge hD <|
      eventually_nhdsWithin_of_forall fun s hs ↦ by
        have h1 := hsubgrad (pStar + s • v)
        have hlin : ∑ i : Fin m, ((pStar + s • v) i - pStar i) * (c i - ∑ t : Fin T, γ t i) =
            s * ∑ i : Fin m, v i * (c i - ∑ t : Fin T, γ t i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
          ring
        rw [hlin] at h1
        have hpos : 0 < s := hs
        calc ∑ i : Fin m, v i * (c i - ∑ t : Fin T, γ t i)
            = s⁻¹ * (s * ∑ i : Fin m, v i * (c i - ∑ t : Fin T, γ t i)) := by
              field_simp [hpos.ne']
          _ ≤ s⁻¹ * (dualL X f g c P (pStar + s • v) - dualL X f g c P pStar) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpos.le)
  have hD_eq : ∀ v : Fin m → ℝ, D v = ∑ i : Fin m, v i * (c i - ∑ t : Fin T, γ t i) := fun v ↦ by
    have h1 := hD_le v
    have h2 := hD_le (-v)
    simp only [map_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h2
    linarith
  have hD_single : ∀ i : Fin m, D (Pi.single i 1) = c i - ∑ t : Fin T, γ t i := fun i ↦ by
    rw [hD_eq, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hcap : ∀ i : Fin m, ∑ t : Fin T, γ t i ≤ c i := fun i ↦ by
    have hge : 0 ≤ D (Pi.single i 1) :=
      fderiv_nonneg_of_eventually_ge hD <|
        eventually_nhdsWithin_of_forall fun s hs ↦ by
          have hpos : 0 < s := hs
          have hmem : pStar + s • Pi.single i (1 : ℝ) ∈ {p : Fin m → ℝ | ∀ j, 0 ≤ p j} :=
            fun j ↦ by
              by_cases hji : j = i
              · subst hji; simp [add_nonneg (hpStar j) hpos.le]
              · simp [Pi.single_eq_of_ne hji, hpStar j]
          exact mul_nonneg (inv_nonneg.mpr hpos.le) (sub_nonneg.mpr (hmin hmem))
    linarith [hD_single i]
  have hslack : ∀ i : Fin m, (c i - ∑ t : Fin T, γ t i) * pStar i = 0 := fun i ↦ by
    rcases (hpStar i).eq_or_lt with h0 | hpos_p
    · simp [← h0]
    · have hge_neg : 0 ≤ D (-Pi.single i 1) :=
        fderiv_nonneg_of_eventually_ge hD <| by
          filter_upwards [Ioo_mem_nhdsGT hpos_p] with s hs
          have hmem : pStar + s • (-Pi.single i (1 : ℝ)) ∈ {p : Fin m → ℝ | ∀ j, 0 ≤ p j} :=
            fun j ↦ by
              by_cases hji : j = i
              · subst hji; simp; linarith [hs.2]
              · simp [Pi.single_eq_of_ne hji, hpStar j]
          exact mul_nonneg (inv_nonneg.mpr hs.1.le) (sub_nonneg.mpr (hmin hmem))
      rw [map_neg, hD_single i] at hge_neg
      have hzero : c i - ∑ t : Fin T, γ t i = 0 := le_antisymm (by linarith) (by linarith [hcap i])
      simp [hzero]
  exact isOptimalAllocation_of_argmax_kkt h P pStar hx_meas hx_mem hx_opt hcap hslack

end ArgmaxSpecialization

/-! ### 4. Proposition `uppernew2` -/

section PropUpperNew2

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ} {c : Fin m → ℝ}

omit [MetricSpace Θ] [BorelSpace Θ] in
/-- For an optimal allocation `γ`, the infimum of `dualLt (γ t) (P t)` on the nonnegative orthant
is attained at `p*`. -/
theorem sInf_dualLt_eq {P : Fin T → Measure Θ} {pStar : Fin m → ℝ} (hpStar : ∀ i, 0 ≤ pStar i)
    {γ : Fin T → Fin m → ℝ} (hγ : IsOptimalAllocation X f g c P pStar γ) (t : Fin T) :
    sInf (dualLt X f g (γ t) (P t) '' {p | ∀ i, 0 ≤ p i}) = dualLt X f g (γ t) (P t) pStar :=
  (show IsLeast (dualLt X f g (γ t) (P t) '' {p | ∀ i, 0 ≤ p i})
      (dualLt X f g (γ t) (P t) pStar) from
    ⟨⟨pStar, hpStar, rfl⟩, by
      rintro _ ⟨p, hp, rfl⟩
      exact hγ.isMinOn_dualLt t hp⟩).csInf_eq

/-- **Proposition `uppernew2`** (Section 3.1, Appendix A.2): given a dual minimizer `p* ≥ 0` and an
optimal budget allocation `γ`, every decomposed dual function `L_t` is minimized at `p*`,
`L(p*) = ∑ t, L_t(p*)`, and
`E[R_T^*] ≤ inf_{p ≥ 0} ∑ t, L_t(p) = ∑ t, inf_{p_t ≥ 0} L_t(p_t) = ∑ t, L_t(p*)`. -/
theorem prop_uppernew2 (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {pStar : Fin m → ℝ} (hpStar : ∀ i, 0 ≤ pStar i)
    {γ : Fin T → Fin m → ℝ} (hγ : IsOptimalAllocation X f g c P pStar γ) :
    (∀ t : Fin T, IsMinOn (dualLt X f g (γ t) (P t)) {p | ∀ i, 0 ≤ p i} pStar) ∧
    (dualL X f g c P pStar = ∑ t : Fin T, dualLt X f g (γ t) (P t) pStar) ∧
    (∫ H, offlineOptVal X f g c H ∂(Measure.pi P) ≤
      sInf ((fun p ↦ ∑ t : Fin T, dualLt X f g (γ t) (P t) p) '' {p | ∀ i, 0 ≤ p i})) ∧
    (sInf ((fun p ↦ ∑ t : Fin T, dualLt X f g (γ t) (P t) p) '' {p | ∀ i, 0 ≤ p i}) =
      ∑ t : Fin T, sInf (dualLt X f g (γ t) (P t) '' {p | ∀ i, 0 ≤ p i})) ∧
    (∑ t : Fin T, sInf (dualLt X f g (γ t) (P t) '' {p | ∀ i, 0 ≤ p i}) =
      ∑ t : Fin T, dualLt X f g (γ t) (P t) pStar) := by
  have hsum_sInf :
      sInf ((fun p ↦ ∑ t : Fin T, dualLt X f g (γ t) (P t) p) '' {p | ∀ i, 0 ≤ p i}) =
        ∑ t : Fin T, dualLt X f g (γ t) (P t) pStar :=
    (show IsLeast ((fun p ↦ ∑ t : Fin T, dualLt X f g (γ t) (P t) p) '' {p | ∀ i, 0 ≤ p i})
        (∑ t : Fin T, dualLt X f g (γ t) (P t) pStar) from
      ⟨⟨pStar, hpStar, rfl⟩, by
        rintro _ ⟨p, hp, rfl⟩
        exact Finset.sum_le_sum fun t _ ↦ hγ.isMinOn_dualLt t hp⟩).csInf_eq
  have hterm_sInf :
      ∑ t : Fin T, sInf (dualLt X f g (γ t) (P t) '' {p | ∀ i, 0 ≤ p i}) =
        ∑ t : Fin T, dualLt X f g (γ t) (P t) pStar :=
    Finset.sum_congr rfl fun t _ ↦ sInf_dualLt_eq hpStar hγ t
  have hub : ∫ H, offlineOptVal X f g c H ∂(Measure.pi P) ≤
      ∑ t : Fin T, dualLt X f g (γ t) (P t) pStar := by
    rw [← hγ.dualL_eq_sum_dualLt]
    exact expected_offlineOptVal_le_dualL h hc P hpStar
  exact ⟨hγ.isMinOn_dualLt, hγ.dualL_eq_sum_dualLt, hsum_sInf.symm ▸ hub,
    hsum_sInf.trans hterm_sInf.symm, hterm_sInf⟩

end PropUpperNew2

end Papers.arxiv_2012_06961
