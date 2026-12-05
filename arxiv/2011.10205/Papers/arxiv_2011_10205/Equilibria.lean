module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Gaitonde, Eva Tardos, "Virtues of
   Patience in Strategic Queuing Systems", arXiv:2011.10205 (v1),
   https://arxiv.org/abs/2011.10205. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.LocalExtr
public import PaperLib.Optimization.GameTheory.Kakutani
public import Papers.arxiv_2011_10205.RateProperties

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quasiconvexity Along Simplex Lines, Existence of Nash Equilibria, and Strategic Patience

This module establishes the game-theoretic equilibrium structure of the patient queuing game and
formalizes the canonical two-queue, two-server motivating instance showing how strategic patience
strictly outperforms myopic server selection, all proved under standard Lean axioms.

## Main declarations

* `mixSimplex`, `mixSimplexClamped`, `lineProfile`, `lineRate`: convex combinations on
  `Convexity.StdSimplex ℝ (Fin m)` and unilateral line restrictions of queue aging rates.
* `simplexCoordSet`, `simplexCoordHomeo`, `profileCoordSet`, `profileCoordHomeo`: compact convex
  coordinate simplex subsets and homeomorphisms with `Convexity.StdSimplex` and `StrategyProfile`.
* `exists_piecewise_affine_lineRate`, `exists_antitoneOn_strictMonoOn_lineRate`,
  `lineRate_strict_increase_persists`, `lineRate_le_max_endpoints`, `quasiconvexOn_lineRate`,
  `not_isStrictLocalMax_lineRate`, `isGlobalMinOn_of_isLocalMax_lineRate`: piecewise linearity,
  slope persistence, quasiconvexity, and absence of interior peaks along simplex lines.
* `bestResponseSimplexSet`, `bestResponseCoordSet`, `nonempty_bestResponseCoordSet`,
  `isClosed_bestResponseCoordSet`, `convex_bestResponseCoordSet`: nonemptiness, closedness,
  compactness, and convexity of each queue's global best-response set.
* `exists_isPatientRateNash`, `IsValidSystemParams.exists_isPatientRateNash`: existence of pure
  Nash equilibria in the patient queuing game via Kakutani's fixed-point theorem.
* `ex1Arrival`, `ex1Service`, `ex1MyopicProfile`, `ex1PatientProfile`,
  `patientRate_ex1MyopicProfile`, `not_isPatientRateNash_ex1MyopicProfile`,
  `patientRate_ex1PatientProfile`, `isPatientRateNash_ex1PatientProfile`: centrally feasible
  two-queue, two-server witness contrasting myopic play against patient unilateral deviation.

## Source correspondence

* Motivating patience example (`arXiv:2011.10205v1`, Example 1.1): `ex1Arrival`, `ex1Service`,
  `isValidSystemParams_ex1`, `isCentrallyFeasible_ex1`, `ex1MyopicProfile`,
  `ex1_symmetric_myopic_oneStep_strict`, `patientRate_ex1MyopicProfile`,
  `not_isPatientRateNash_ex1MyopicProfile`, `ex1PatientProfile`, `patientRate_ex1PatientProfile`,
  `isPatientRateNash_ex1PatientProfile`.
* Existence of equilibria (Section 3.3): line restriction (`mixSimplex`,
  `lineRate`), Lemma 3.4 (`exists_piecewise_affine_lineRate`,
  `quasiconvexOn_lineRate`, `not_isStrictLocalMax_lineRate`,
  `isGlobalMinOn_of_isLocalMax_lineRate`), Corollary 3.2 (`bestResponseSimplexSet`,
  `bestResponseCoordSet`), and Theorem 3.3 (`exists_isPatientRateNash`,
  `IsValidSystemParams.exists_isPatientRateNash`).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2011_10205

open Filter Set
open scoped Topology

/-! ### Simplex convex combinations, unilateral line profiles, and coordinate simplex bridge -/

/-- Convex combination `t • q₁ + (1 - t) • q₂` in `Convexity.StdSimplex ℝ (Fin m)` for
`t ∈ [0, 1]`, evaluating to `q₂` at `t = 0` and `q₁` at `t = 1`. -/
noncomputable def mixSimplex {m : ℕ} (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Convexity.StdSimplex ℝ (Fin m) :=
  Convexity.convexCombPair t (1 - t) ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1) q₁ q₂

theorem mixSimplex_def {m : ℕ} (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    mixSimplex q₁ q₂ t ht =
      Convexity.convexCombPair t (1 - t) ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1) q₁ q₂ := by
  rfl

@[simp] theorem mixSimplex_weights {m : ℕ} (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (j : Fin m) :
    (mixSimplex q₁ q₂ t ht).weights j = t * q₁.weights j + (1 - t) * q₂.weights j := by
  rw [mixSimplex_def, Convexity.StdSimplex.weights_convexCombPair]; simp

@[simp] theorem mixSimplex_zero {m : ℕ} (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m))
    (h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩) :
    mixSimplex q₁ q₂ 0 h0 = q₂ := by ext j; simp

@[simp] theorem mixSimplex_one {m : ℕ} (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m))
    (h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩) :
    mixSimplex q₁ q₂ 1 h1 = q₁ := by ext j; simp

@[simp] theorem mixSimplex_self {m : ℕ} (q : Convexity.StdSimplex ℝ (Fin m)) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : mixSimplex q q t ht = q := by ext j; simp; ring

theorem mixSimplex_symm {m : ℕ} (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    mixSimplex q₂ q₁ (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩ =
      mixSimplex q₁ q₂ t ht := by
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  apply Convexity.StdSimplex.ext; apply Finsupp.ext; intro j
  rw [mixSimplex_weights q₂ q₁ (1 - t) ht' j, mixSimplex_weights q₁ q₂ t ht j]; ring

/-- Clamped convex combination on `Convexity.StdSimplex ℝ (Fin m)` defined for all `t : ℝ`. -/
noncomputable def mixSimplexClamped {m : ℕ} (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) (t : ℝ) :
    Convexity.StdSimplex ℝ (Fin m) :=
  mixSimplex q₁ q₂ (max 0 (min 1 t)) ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

theorem mixSimplexClamped_def {m : ℕ} (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) (t : ℝ) :
    mixSimplexClamped q₁ q₂ t = mixSimplex q₁ q₂ (max 0 (min 1 t))
      ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩ := by rfl

@[simp] theorem mixSimplexClamped_weights {m : ℕ} (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m))
    (t : ℝ) (j : Fin m) :
    (mixSimplexClamped q₁ q₂ t).weights j =
      max 0 (min 1 t) * q₁.weights j + (1 - max 0 (min 1 t)) * q₂.weights j := by
  have hmem : max (0 : ℝ) (min 1 t) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  exact mixSimplex_weights q₁ q₂ (max 0 (min 1 t)) hmem j

theorem mixSimplexClamped_of_mem_Icc {m : ℕ} (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : mixSimplexClamped q₁ q₂ t = mixSimplex q₁ q₂ t ht := by
  ext j; simp [min_eq_right ht.2, max_eq_right ht.1]

theorem mixSimplexClamped_weights_of_mem_Icc {m : ℕ}
    (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (j : Fin m) :
    (mixSimplexClamped q₁ q₂ t).weights j = t * q₁.weights j + (1 - t) * q₂.weights j := by
  rw [mixSimplexClamped_of_mem_Icc q₁ q₂ ht, mixSimplex_weights]

@[simp] theorem mixSimplexClamped_zero {m : ℕ} (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) :
    mixSimplexClamped q₁ q₂ 0 = q₂ := by
  rw [mixSimplexClamped_of_mem_Icc q₁ q₂ ⟨le_rfl, zero_le_one⟩, mixSimplex_zero]

@[simp] theorem mixSimplexClamped_one {m : ℕ} (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) :
    mixSimplexClamped q₁ q₂ 1 = q₁ := by
  rw [mixSimplexClamped_of_mem_Icc q₁ q₂ ⟨zero_le_one, le_rfl⟩, mixSimplex_one]

theorem continuous_mixSimplexClamped {m : ℕ} (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) :
    Continuous (mixSimplexClamped q₁ q₂) := by
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).continuous_iff,
    continuous_pi_iff]
  intro j; change Continuous fun t ↦ (mixSimplexClamped q₁ q₂ t).weights j
  simp_rw [mixSimplexClamped_weights]
  have hc : Continuous (fun t : ℝ ↦ max (0 : ℝ) (min 1 t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact (hc.mul continuous_const).add ((continuous_const.sub hc).mul continuous_const)

/-- Unilateral line strategy profile updating queue `i` to `mixSimplexClamped q₁ q₂ t`. -/
noncomputable def lineProfile {n m : ℕ} (p : StrategyProfile n m) (i : Fin n)
    (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) (t : ℝ) : StrategyProfile n m :=
  Function.update p i (mixSimplexClamped q₁ q₂ t)

theorem lineProfile_def {n m : ℕ} (p : StrategyProfile n m) (i : Fin n)
    (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) (t : ℝ) :
    lineProfile p i q₁ q₂ t = Function.update p i (mixSimplexClamped q₁ q₂ t) := by rfl

@[simp] theorem lineProfile_zero {n m : ℕ} (p : StrategyProfile n m) (i : Fin n)
    (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) :
    lineProfile p i q₁ q₂ 0 = Function.update p i q₂ := by simp [lineProfile_def]

@[simp] theorem lineProfile_one {n m : ℕ} (p : StrategyProfile n m) (i : Fin n)
    (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) :
    lineProfile p i q₁ q₂ 1 = Function.update p i q₁ := by simp [lineProfile_def]

theorem continuous_lineProfile {n m : ℕ} (p : StrategyProfile n m) (i : Fin n)
    (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) : Continuous (lineProfile p i q₁ q₂) := by
  refine continuous_pi fun l ↦ ?_
  by_cases hli : l = i
  · subst hli; simpa [lineProfile_def] using continuous_mixSimplexClamped q₁ q₂
  · simpa [lineProfile_def, Function.update_of_ne hli] using continuous_const

/-- Queue `i`'s aging rate along the unilateral line segment from `q₂` (`t = 0`) to `q₁`
(`t = 1`), holding other queues' strategies fixed at `p_{-i}`. -/
noncomputable def lineRate {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) (t : ℝ) : ℝ :=
  patientRate (Function.update p i (mixSimplexClamped q₁ q₂ t)) μ lam i

theorem lineRate_def {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    (i : Fin n) (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) (t : ℝ) :
    lineRate p μ lam i q₁ q₂ t =
      patientRate (Function.update p i (mixSimplexClamped q₁ q₂ t)) μ lam i := by rfl

@[simp] theorem lineRate_zero {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) :
    lineRate p μ lam i q₁ q₂ 0 = patientRate (Function.update p i q₂) μ lam i := by
  simp [lineRate_def]

@[simp] theorem lineRate_one {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) :
    lineRate p μ lam i q₁ q₂ 1 = patientRate (Function.update p i q₁) μ lam i := by
  simp [lineRate_def]

theorem lineRate_symm {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    (i : Fin n) (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    lineRate p μ lam i q₂ q₁ (1 - t) = lineRate p μ lam i q₁ q₂ t := by
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  rw [lineRate_def, lineRate_def, mixSimplexClamped_of_mem_Icc q₂ q₁ ht',
    mixSimplexClamped_of_mem_Icc q₁ q₂ ht, mixSimplex_symm q₁ q₂ ht]

theorem continuous_lineRate {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n)
    (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) : Continuous (lineRate p μ lam i q₁ q₂) :=
  (continuous_patientRate_coord hμ hlam i).comp (continuous_lineProfile p i q₁ q₂)

/-- Coordinate probability simplex in `Fin m → ℝ` obtained as the weight range of
`Convexity.StdSimplex ℝ (Fin m)`. -/
def simplexCoordSet (m : ℕ) : Set (Fin m → ℝ) :=
  Set.range (fun q : Convexity.StdSimplex ℝ (Fin m) ↦ (q.weights : Fin m → ℝ))

theorem simplexCoordSet_def (m : ℕ) : simplexCoordSet m =
    Set.range (fun q : Convexity.StdSimplex ℝ (Fin m) ↦ (q.weights : Fin m → ℝ)) := by rfl

@[simp] theorem mem_simplexCoordSet_iff {m : ℕ} {x : Fin m → ℝ} :
    x ∈ simplexCoordSet m ↔ (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 := by
  rw [simplexCoordSet_def, Convexity.StdSimplex.range_toFun_comp_weights]; simp

theorem isCompact_simplexCoordSet (m : ℕ) : IsCompact (simplexCoordSet m) := by
  rw [simplexCoordSet_def]
  exact isCompact_range (continuous_pi fun j ↦ Convexity.StdSimplex.continuous_weights_apply ℝ j)

theorem isClosed_simplexCoordSet (m : ℕ) : IsClosed (simplexCoordSet m) :=
  (isCompact_simplexCoordSet m).isClosed

theorem convex_simplexCoordSet (m : ℕ) : Convex ℝ (simplexCoordSet m) := by
  rintro x₁ ⟨q₁, rfl⟩ x₂ ⟨q₂, rfl⟩ a b ha hb hab
  refine ⟨Convexity.convexCombPair a b ha hb hab q₁ q₂, funext fun j ↦ ?_⟩
  change (Convexity.convexCombPair a b ha hb hab q₁ q₂).weights j =
    a * q₁.weights j + b * q₂.weights j
  rw [Convexity.StdSimplex.weights_convexCombPair]; simp

theorem nonempty_simplexCoordSet {m : ℕ} (hm : 0 < m) : (simplexCoordSet m).Nonempty :=
  ⟨_, ⟨Convexity.StdSimplex.single ⟨0, hm⟩, rfl⟩⟩

/-- Construct an element of `Convexity.StdSimplex ℝ (Fin m)` from coordinate weights. -/
noncomputable def simplexOfCoord {m : ℕ} (x : Fin m → ℝ) (hx : x ∈ simplexCoordSet m) :
    Convexity.StdSimplex ℝ (Fin m) where
  weights := Finsupp.equivFunOnFinite.symm x
  nonneg j := by simpa using (mem_simplexCoordSet_iff.mp hx).1 j
  total := by simpa [Finsupp.sum_fintype] using (mem_simplexCoordSet_iff.mp hx).2

@[simp] theorem simplexOfCoord_weights {m : ℕ} (x : Fin m → ℝ) (hx : x ∈ simplexCoordSet m)
    (j : Fin m) : (simplexOfCoord x hx).weights j = x j := by rfl

/-- Canonical homeomorphism between `Convexity.StdSimplex ℝ (Fin m)` and `↥(simplexCoordSet m)`. -/
noncomputable def simplexCoordHomeo (m : ℕ) :
    Convexity.StdSimplex ℝ (Fin m) ≃ₜ ↥(simplexCoordSet m) :=
  Continuous.homeoOfEquivCompactToT2
    (f := { toFun := fun q ↦ ⟨fun j ↦ q.weights j, ⟨q, rfl⟩⟩
            invFun := fun x ↦ simplexOfCoord x.1 x.2
            left_inv := fun q ↦ by ext j; rfl
            right_inv := fun x ↦ Subtype.ext (funext fun j ↦ rfl) })
    ((continuous_pi fun j ↦ Convexity.StdSimplex.continuous_weights_apply ℝ j).subtype_mk _)

/-- Product of coordinate simplices in `Fin n → Fin m → ℝ` for `StrategyProfile n m`. -/
def profileCoordSet (n m : ℕ) : Set (Fin n → Fin m → ℝ) :=
  Set.pi Set.univ (fun _ : Fin n ↦ simplexCoordSet m)

theorem profileCoordSet_def (n m : ℕ) :
    profileCoordSet n m = Set.pi Set.univ (fun _ : Fin n ↦ simplexCoordSet m) := by rfl

@[simp] theorem mem_profileCoordSet_iff {n m : ℕ} {x : Fin n → Fin m → ℝ} :
    x ∈ profileCoordSet n m ↔ ∀ i : Fin n, x i ∈ simplexCoordSet m := by simp [profileCoordSet_def]

/-- Canonical homeomorphism between `StrategyProfile n m` and `↥(profileCoordSet n m)`. -/
noncomputable def profileCoordHomeo (n m : ℕ) :
    StrategyProfile n m ≃ₜ ↥(profileCoordSet n m) :=
  Continuous.homeoOfEquivCompactToT2
    (f := { toFun := fun p ↦ ⟨fun i j ↦ (p i).weights j, fun i _ ↦ ⟨p i, rfl⟩⟩
            invFun := fun x ↦ fun i ↦ simplexOfCoord (x.1 i) (x.2 i (Set.mem_univ i))
            left_inv := fun p ↦ funext fun i ↦ by ext j; rfl
            right_inv := fun x ↦ Subtype.ext (funext fun i ↦ funext fun j ↦ rfl) })
    ((continuous_pi fun i ↦ continuous_pi fun j ↦
      (Convexity.StdSimplex.continuous_weights_apply ℝ j).comp (continuous_apply i)).subtype_mk _)

/-! ### Piecewise linearity, slope persistence, quasiconvexity, and interior local extrema -/

private noncomputable def lineClearSlope {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m))
    (S' S : Finset (Fin n)) : ℝ :=
  clearRatio (Function.update p i q₁) μ lam S' S - clearRatio (Function.update p i q₂) μ lam S' S

private noncomputable def lineClearIntercept {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) (q₂ : Convexity.StdSimplex ℝ (Fin m))
    (S' S : Finset (Fin n)) : ℝ :=
  clearRatio (Function.update p i q₂) μ lam S' S

private lemma prod_one_sub_eq_of_notMem {n m : ℕ} {p p' : StrategyProfile n m} {i : Fin n}
    (hp' : ∀ k ≠ i, p' k = p k) {A : Finset (Fin n)} (hiA : i ∉ A) (j : Fin m) :
    ∏ k ∈ A, (1 - (p' k).weights j) = ∏ k ∈ A, (1 - (p k).weights j) :=
  Finset.prod_congr rfl fun k hk ↦ by rw [hp' k (fun hki ↦ hiA (hki ▸ hk))]

private lemma prod_one_sub_eq_of_mem {n m : ℕ} {p p' : StrategyProfile n m} {i : Fin n}
    (hp' : ∀ k ≠ i, p' k = p k) {A : Finset (Fin n)} (hiA : i ∈ A) (j : Fin m) :
    ∏ k ∈ A, (1 - (p' k).weights j) =
      (1 - (p' i).weights j) * ∏ k ∈ A.erase i, (1 - (p k).weights j) := by
  conv_lhs => rw [← Finset.insert_erase hiA]
  rw [Finset.prod_insert (Finset.notMem_erase i A)]; congr 1
  exact Finset.prod_congr rfl fun k hk ↦ by rw [hp' k (Finset.ne_of_mem_erase hk)]

private lemma clearRatio_lineProfile_affine {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m))
    {S' S : Finset (Fin n)} (hdisj : Disjoint S' S) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    clearRatio (lineProfile p i q₁ q₂ t) μ lam S' S =
      lineClearSlope p μ lam i q₁ q₂ S' S * t + lineClearIntercept p μ lam i q₂ S' S := by
  have hupd_l : ∀ k ≠ i, lineProfile p i q₁ q₂ t k = p k := fun _ hk ↦ Function.update_of_ne hk _ _
  have hupd₁ : ∀ k ≠ i, Function.update p i q₁ k = p k := fun _ hk ↦ Function.update_of_ne hk _ _
  have hupd₂ : ∀ k ≠ i, Function.update p i q₂ k = p k := fun _ hk ↦ Function.update_of_ne hk _ _
  have hexp : expectedCleared (lineProfile p i q₁ q₂ t) μ S' S =
      t * expectedCleared (Function.update p i q₁) μ S' S +
        (1 - t) * expectedCleared (Function.update p i q₂) μ S' S := by
    simp only [expectedCleared_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hiS' : i ∈ S'
    · have hiS : i ∉ S := Finset.disjoint_left.mp hdisj hiS'
      rw [prod_one_sub_eq_of_notMem hupd_l hiS j, prod_one_sub_eq_of_notMem hupd₁ hiS j,
        prod_one_sub_eq_of_notMem hupd₂ hiS j, prod_one_sub_eq_of_mem hupd_l hiS' j,
        prod_one_sub_eq_of_mem hupd₁ hiS' j, prod_one_sub_eq_of_mem hupd₂ hiS' j]
      simp only [lineProfile_def, Function.update_self,
        mixSimplexClamped_weights_of_mem_Icc q₁ q₂ ht]; ring
    · rw [prod_one_sub_eq_of_notMem hupd_l hiS' j, prod_one_sub_eq_of_notMem hupd₁ hiS' j,
        prod_one_sub_eq_of_notMem hupd₂ hiS' j]
      by_cases hiS : i ∈ S
      · rw [prod_one_sub_eq_of_mem hupd_l hiS j, prod_one_sub_eq_of_mem hupd₁ hiS j,
          prod_one_sub_eq_of_mem hupd₂ hiS j]
        simp only [lineProfile_def, Function.update_self,
          mixSimplexClamped_weights_of_mem_Icc q₁ q₂ ht]; ring
      · rw [prod_one_sub_eq_of_notMem hupd_l hiS j, prod_one_sub_eq_of_notMem hupd₁ hiS j,
          prod_one_sub_eq_of_notMem hupd₂ hiS j]; ring
  simp only [lineClearSlope, lineClearIntercept, clearRatio_apply, hexp, div_eq_mul_inv]; ring

private lemma lineClearSlope_eq_zero_of_notMem {n m : ℕ} (p : StrategyProfile n m)
    (μ : Fin m → ℝ) (lam : Fin n → ℝ) (i : Fin n) (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m))
    {S' S : Finset (Fin n)} (hiS' : i ∉ S') (hiS : i ∉ S) :
    lineClearSlope p μ lam i q₁ q₂ S' S = 0 := by
  have hupd : ∀ q : Convexity.StdSimplex ℝ (Fin m),
      clearRatio (Function.update p i q) μ lam S' S = clearRatio p μ lam S' S := fun q ↦ by
    have hq : ∀ k ≠ i, Function.update p i q k = p k := fun _ hk ↦ Function.update_of_ne hk _ _
    simp only [clearRatio_apply, expectedCleared_apply]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [prod_one_sub_eq_of_notMem hq hiS' j, prod_one_sub_eq_of_notMem hq hiS j]
  rw [lineClearSlope, hupd q₁, hupd q₂, sub_self]

private lemma affine_sign_const_on_Ioo {a b u v s t : ℝ}
    (hroot : a ≠ 0 → -b / a ∉ Set.Ioo u v) (hs : s ∈ Set.Ioo u v) (ht : t ∈ Set.Ioo u v) :
    (a * s + b < 0 ↔ a * t + b < 0) ∧ (a * s + b ≤ 0 ↔ a * t + b ≤ 0) := by
  by_cases ha : a = 0
  · subst ha; simp
  · set r := -b / a
    have hb : b = -a * r := by dsimp [r]; field_simp
    have hfac : ∀ x : ℝ, a * x + b = a * (x - r) := fun x ↦ by rw [hb]; ring
    rw [hfac s, hfac t]
    have hside : r ≤ u ∨ v ≤ r := by by_contra h; push Not at h; exact hroot ha ⟨h.1, h.2⟩
    rcases hside with hru | hvr
    · have hp : 0 < s - r ∧ 0 < t - r := ⟨by linarith [hs.1], by linarith [ht.1]⟩
      exact ⟨⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
        ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩⟩
    · have hn : s - r < 0 ∧ t - r < 0 := ⟨by linarith [hs.2], by linarith [ht.2]⟩
      exact ⟨⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
        ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩⟩

private lemma eqOn_Icc_of_eqOn_Ioo {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {u v : ℝ} (huv : u < v) (heq : ∀ t ∈ Set.Ioo u v, f t = g t) :
    ∀ t ∈ Set.Icc u v, f t = g t := by
  have hsub : closure (Set.Ioo u v) ⊆ {t : ℝ | f t = g t} :=
    (isClosed_eq hf hg).closure_subset_iff.mpr heq
  rwa [closure_Ioo huv.ne] at hsub

private noncomputable def sortedListOfFinset (T : Finset ℝ) : List ℝ :=
  if hT : T.Nonempty then T.min' hT :: sortedListOfFinset (T.erase (T.min' hT)) else []
termination_by T.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.min'_mem T hT)

private lemma mem_sortedListOfFinset {T : Finset ℝ} {x : ℝ} :
    x ∈ sortedListOfFinset T ↔ x ∈ T := by
  induction hc : T.card using Nat.strong_induction_on generalizing T with
  | _ c ih =>
    rw [sortedListOfFinset]; split_ifs with hT
    · have hm : T.min' hT ∈ T := Finset.min'_mem T hT
      rw [List.mem_cons, ih _ (hc ▸ Finset.card_erase_lt_of_mem hm) rfl, Finset.mem_erase]
      by_cases hxm : x = T.min' hT <;> simp [hxm, hm]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

private lemma pairwise_lt_sortedListOfFinset (T : Finset ℝ) :
    (sortedListOfFinset T).Pairwise (· < ·) := by
  induction hc : T.card using Nat.strong_induction_on generalizing T with
  | _ c ih =>
    rw [sortedListOfFinset]; split_ifs with hT
    · have hm : T.min' hT ∈ T := Finset.min'_mem T hT
      refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_,
        ih _ (hc ▸ Finset.card_erase_lt_of_mem hm) (T.erase (T.min' hT)) rfl⟩
      rw [mem_sortedListOfFinset, Finset.mem_erase] at hy
      exact lt_of_le_of_ne (Finset.min'_le T y hy.2) (Ne.symm hy.1)
    · simp

private lemma exists_sorted_partition_of_finset (C : Finset ℝ)
    (hC : ∀ x ∈ C, x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ pts : List ℝ, 2 ≤ pts.length ∧
      (∀ (h0 : 0 < pts.length), pts[0] = 0) ∧
      (∀ (hlast : pts.length - 1 < pts.length), pts[pts.length - 1] = 1) ∧
      pts.Pairwise (· < ·) ∧
      (∀ r (hr : r + 1 < pts.length),
        pts[r] ∈ Set.Icc (0 : ℝ) 1 ∧ pts[r + 1] ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ r (hr : r + 1 < pts.length) x, x ∈ C → x ∉ Set.Ioo pts[r] pts[r + 1]) := by
  classical
  let T : Finset ℝ := insert 0 (insert 1 C)
  have hT_Icc : ∀ x ∈ T, x ∈ Set.Icc (0 : ℝ) 1 := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases Finset.mem_insert.mp hx1 with rfl | hxC
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hC x hxC
  let pts := sortedListOfFinset T
  have hpair := pairwise_lt_sortedListOfFinset T
  have h0_mem : (0 : ℝ) ∈ pts := mem_sortedListOfFinset.mpr (Finset.mem_insert_self 0 _)
  have h1_mem : (1 : ℝ) ∈ pts :=
    mem_sortedListOfFinset.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 C))
  have hlen : 2 ≤ pts.length := by
    rcases List.getElem_of_mem h0_mem with ⟨i0, _, hg0⟩
    rcases List.getElem_of_mem h1_mem with ⟨i1, _, hg1⟩
    have : i0 ≠ i1 := fun h ↦ by subst h; linarith [hg0.symm.trans hg1]
    omega
  have hpts_Icc : ∀ k (hk : k < pts.length), pts[k] ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ hk ↦ hT_Icc _ (mem_sortedListOfFinset.mp (List.getElem_mem hk))
  have hmono : ∀ {a b : ℕ} (ha : a < pts.length) (hb : b < pts.length), a < b → pts[a] < pts[b] :=
    fun ha hb hab ↦ List.pairwise_iff_getElem.mp hpair _ _ ha hb hab
  refine ⟨pts, hlen, ?_, ?_, hpair,
    fun r hr ↦ ⟨hpts_Icc r (Nat.lt_of_succ_lt hr), hpts_Icc (r + 1) hr⟩, ?_⟩
  · intro h0; rcases List.getElem_of_mem h0_mem with ⟨k, hk, hgk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkp; · exact hgk
    linarith [hmono h0 hk hkp, (hpts_Icc 0 h0).1, hgk]
  · intro hl; rcases List.getElem_of_mem h1_mem with ⟨k, hk, hgk⟩
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with rfl | hkl; · exact hgk
    linarith [hmono hk hl hkl, (hpts_Icc (pts.length - 1) hl).2, hgk]
  · intro r hr x hxC hx_in
    rcases List.getElem_of_mem (mem_sortedListOfFinset.mpr
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxC))) with ⟨k, hk, hgk⟩
    rw [← hgk] at hx_in
    rcases lt_trichotomy k r with hkr | rfl | hrk
    · linarith [hmono hk (Nat.lt_of_succ_lt hr) hkr, hx_in.1]
    · linarith [hx_in.1]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hrk) with rfl | hrk'
      · linarith [hx_in.2]
      · linarith [hmono hr hk hrk', hx_in.2]

private lemma mem_foldl_union_iff {n : ℕ} :
    ∀ (L : List (Finset (Fin n))) (A : Finset (Fin n)) {x : Fin n},
      x ∈ L.foldl (· ∪ ·) A ↔ x ∈ A ∨ ∃ S ∈ L, x ∈ S
  | [], _, _ => by simp
  | S :: rest, A, _ => by
      rw [List.foldl_cons, mem_foldl_union_iff rest (A ∪ S), Finset.mem_union]
      simp only [List.mem_cons]
      exact ⟨fun h ↦ h.elim (fun hAS ↦ hAS.elim Or.inl (fun hxS ↦ Or.inr ⟨S, Or.inl rfl, hxS⟩))
        (fun ⟨T, hT, hxT⟩ ↦ Or.inr ⟨T, Or.inr hT, hxT⟩),
        fun h ↦ h.elim (fun hxA ↦ Or.inl (Or.inl hxA)) fun ⟨T, hT, hxT⟩ ↦
          hT.elim (fun hTS ↦ Or.inl (Or.inr (hTS ▸ hxT))) (fun hTr ↦ Or.inr ⟨T, hTr, hxT⟩)⟩

private lemma foldl_union_empty_eq_foldr {n : ℕ} :
    ∀ (L : List (Finset (Fin n))), L.foldl (· ∪ ·) ∅ = L.foldr (· ∪ ·) ∅
  | [] => rfl
  | S :: rest => by
      ext x; simp only [List.foldr_cons, Finset.mem_union, ← foldl_union_empty_eq_foldr rest,
        mem_foldl_union_iff, Finset.notMem_empty, false_or, List.mem_cons]
      exact ⟨fun ⟨T, hT, hxT⟩ ↦ hT.elim (fun h ↦ Or.inl (h ▸ hxT)) (fun h ↦ Or.inr ⟨T, h, hxT⟩),
        fun h ↦ h.elim (fun hxS ↦ ⟨S, Or.inl rfl, hxS⟩) (fun ⟨T, hT, hxT⟩ ↦ ⟨T, Or.inr hT, hxT⟩)⟩

/-- Piecewise linearity and positive-slope persistence of `lineRate` on `[0, 1]`: there exist
strictly increasing breakpoints `0 = pts[0] < pts[1] < ... < pts[K] = 1` and affine pieces
`(slopes r, intercepts r)` such that on each `(pts[r], pts[r + 1])`, `fullGroups` is constant, on
each `[pts[r], pts[r + 1]]`, `lineRate` agrees with `t ↦ slopes r * t + intercepts r`, and strictly
positive slope on one subinterval persists to the next (`0 < slopes r → 0 < slopes (r + 1)`). -/
theorem exists_piecewise_affine_lineRate {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n)
    (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) :
    ∃ (pts : List ℝ) (slopes intercepts : ℕ → ℝ),
      2 ≤ pts.length ∧ pts.Pairwise (· < ·) ∧
      (∀ (h0 : 0 < pts.length), pts[0] = 0) ∧
      (∀ (hl : pts.length - 1 < pts.length), pts[pts.length - 1] = 1) ∧
      (∀ r (hr : r + 1 < pts.length),
        (∀ t ∈ Set.Ioo pts[r] pts[r + 1],
          fullGroups (lineProfile p i q₁ q₂ t) μ lam =
            fullGroups (lineProfile p i q₁ q₂ ((pts[r] + pts[r + 1]) / 2)) μ lam) ∧
        (∀ t ∈ Set.Icc pts[r] pts[r + 1],
          lineRate p μ lam i q₁ q₂ t = slopes r * t + intercepts r)) ∧
      (∀ r, r + 2 < pts.length → 0 < slopes r → 0 < slopes (r + 1)) := by
  classical
  let disjPairs := ((Finset.univ : Finset (Fin n)).powerset ×ˢ
    (Finset.univ : Finset (Fin n)).powerset).filter fun P ↦ Disjoint P.1 P.2
  let crossRoots : Finset ℝ := (disjPairs ×ˢ disjPairs).biUnion fun Q ↦
    let m₁ := lineClearSlope p μ lam i q₁ q₂ Q.1.1 Q.1.2
    let b₁ := lineClearIntercept p μ lam i q₂ Q.1.1 Q.1.2
    let m₂ := lineClearSlope p μ lam i q₁ q₂ Q.2.1 Q.2.2
    let b₂ := lineClearIntercept p μ lam i q₂ Q.2.1 Q.2.2
    if m₁ = m₂ then ∅
    else if (b₂ - b₁) / (m₁ - m₂) ∈ Set.Ioo (0 : ℝ) 1 then {(b₂ - b₁) / (m₁ - m₂)} else ∅
  let unitRoots : Finset ℝ := disjPairs.biUnion fun P ↦
    let m₁ := lineClearSlope p μ lam i q₁ q₂ P.1 P.2
    let b₁ := lineClearIntercept p μ lam i q₂ P.1 P.2
    if m₁ = 0 then ∅ else if (1 - b₁) / m₁ ∈ Set.Ioo (0 : ℝ) 1 then {(1 - b₁) / m₁} else ∅
  have hC_Icc : ∀ x ∈ crossRoots ∪ unitRoots, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx; rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_biUnion.mp hx1 with ⟨Q, _, hQ⟩; dsimp only at hQ
      split_ifs at hQ with _ h2 <;> simp only [Finset.notMem_empty, Finset.mem_singleton] at hQ
      exact hQ ▸ ⟨h2.1.le, h2.2.le⟩
    · rcases Finset.mem_biUnion.mp hx2 with ⟨P, _, hP⟩; dsimp only at hP
      split_ifs at hP with _ h2 <;> simp only [Finset.notMem_empty, Finset.mem_singleton] at hP
      exact hP ▸ ⟨h2.1.le, h2.2.le⟩
  obtain ⟨pts, hlen, hhead, hlast, hpair, hpts_Icc, hno_root⟩ :=
    exists_sorted_partition_of_finset (crossRoots ∪ unitRoots) hC_Icc
  have hget_lt : ∀ r (hr : r + 1 < pts.length), pts[r] < pts[r + 1] := fun r hr ↦
    List.pairwise_iff_getElem.mp hpair r (r + 1) (Nat.lt_of_succ_lt hr) hr (Nat.lt_succ_self r)
  have hmid_mem : ∀ r (hr : r + 1 < pts.length),
      (pts[r] + pts[r + 1]) / 2 ∈ Set.Ioo pts[r] pts[r + 1] :=
    fun r hr ↦ ⟨by linarith [hget_lt r hr], by linarith [hget_lt r hr]⟩
  have hsub_Icc : ∀ r (hr : r + 1 < pts.length) {t : ℝ},
      t ∈ Set.Icc pts[r] pts[r + 1] → t ∈ Set.Icc (0 : ℝ) 1 :=
    fun r hr _ ht ↦ ⟨(hpts_Icc r hr).1.1.trans ht.1, ht.2.trans (hpts_Icc r hr).2.2⟩
  have horder_const : ∀ r (hr : r + 1 < pts.length) {S'₁ S₁ S'₂ S₂ : Finset (Fin n)}
      (hd₁ : Disjoint S'₁ S₁) (hd₂ : Disjoint S'₂ S₂) {s t : ℝ}
      (hs : s ∈ Set.Ioo pts[r] pts[r + 1]) (ht : t ∈ Set.Ioo pts[r] pts[r + 1]),
      clearRatio (lineProfile p i q₁ q₂ s) μ lam S'₁ S₁ ≤
          clearRatio (lineProfile p i q₁ q₂ s) μ lam S'₂ S₂ ↔
        clearRatio (lineProfile p i q₁ q₂ t) μ lam S'₁ S₁ ≤
          clearRatio (lineProfile p i q₁ q₂ t) μ lam S'₂ S₂ := by
    intro r hr S'₁ S₁ S'₂ S₂ hd₁ hd₂ s t hs ht
    rw [clearRatio_lineProfile_affine p μ lam i q₁ q₂ hd₁ (hsub_Icc r hr ⟨hs.1.le, hs.2.le⟩),
      clearRatio_lineProfile_affine p μ lam i q₁ q₂ hd₂ (hsub_Icc r hr ⟨hs.1.le, hs.2.le⟩),
      clearRatio_lineProfile_affine p μ lam i q₁ q₂ hd₁ (hsub_Icc r hr ⟨ht.1.le, ht.2.le⟩),
      clearRatio_lineProfile_affine p μ lam i q₁ q₂ hd₂ (hsub_Icc r hr ⟨ht.1.le, ht.2.le⟩)]
    set m₁ := lineClearSlope p μ lam i q₁ q₂ S'₁ S₁
    set b₁ := lineClearIntercept p μ lam i q₂ S'₁ S₁
    set m₂ := lineClearSlope p μ lam i q₁ q₂ S'₂ S₂
    set b₂ := lineClearIntercept p μ lam i q₂ S'₂ S₂
    have hiff : ∀ x : ℝ, (m₁ * x + b₁ ≤ m₂ * x + b₂) ↔ ((m₁ - m₂) * x + (b₁ - b₂) ≤ 0) :=
      fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hiff s, hiff t]; refine (affine_sign_const_on_Ioo ?_ hs ht).2; intro hne hmem_sub
    have hne' : m₁ ≠ m₂ := fun heq ↦ hne (sub_eq_zero.mpr heq)
    rw [show -(b₁ - b₂) / (m₁ - m₂) = (b₂ - b₁) / (m₁ - m₂) by ring] at hmem_sub
    have hr01 : (b₂ - b₁) / (m₁ - m₂) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (hpts_Icc r hr).1.1 hmem_sub.1, lt_of_lt_of_le hmem_sub.2 (hpts_Icc r hr).2.2⟩
    exact hno_root r hr _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨((S'₁, S₁), (S'₂, S₂)), by simp [disjPairs, hd₁, hd₂],
        by simp [m₁, b₁, m₂, b₂, hne', hr01]⟩)) hmem_sub
  have hone_const : ∀ r (hr : r + 1 < pts.length) {S' S : Finset (Fin n)} (hd : Disjoint S' S)
      {s t : ℝ} (hs : s ∈ Set.Ioo pts[r] pts[r + 1]) (ht : t ∈ Set.Ioo pts[r] pts[r + 1]),
      clearRatio (lineProfile p i q₁ q₂ s) μ lam S' S < 1 ↔
        clearRatio (lineProfile p i q₁ q₂ t) μ lam S' S < 1 := by
    intro r hr S' S hd s t hs ht
    rw [clearRatio_lineProfile_affine p μ lam i q₁ q₂ hd (hsub_Icc r hr ⟨hs.1.le, hs.2.le⟩),
      clearRatio_lineProfile_affine p μ lam i q₁ q₂ hd (hsub_Icc r hr ⟨ht.1.le, ht.2.le⟩)]
    set m₁ := lineClearSlope p μ lam i q₁ q₂ S' S
    set b₁ := lineClearIntercept p μ lam i q₂ S' S
    have hiff : ∀ x : ℝ, (m₁ * x + b₁ < 1) ↔ (m₁ * x + (b₁ - 1) < 0) :=
      fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hiff s, hiff t]; refine (affine_sign_const_on_Ioo ?_ hs ht).1; intro hne hmem_sub
    rw [show -(b₁ - 1) / m₁ = (1 - b₁) / m₁ by ring] at hmem_sub
    have hr01 : (1 - b₁) / m₁ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (hpts_Icc r hr).1.1 hmem_sub.1, lt_of_lt_of_le hmem_sub.2 (hpts_Icc r hr).2.2⟩
    exact hno_root r hr _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(S', S), by simp [disjPairs, hd], by simp [m₁, b₁, hne, hr01]⟩)) hmem_sub
  have hpart_const : ∀ r (hr : r + 1 < pts.length) {s t : ℝ}
      (hs : s ∈ Set.Ioo pts[r] pts[r + 1]) (ht : t ∈ Set.Ioo pts[r] pts[r + 1])
      (S' I : Finset (Fin n)), Disjoint S' I →
      fullBottleneckPartition (lineProfile p i q₁ q₂ s) μ lam S' I =
        fullBottleneckPartition (lineProfile p i q₁ q₂ t) μ lam S' I := by
    intro r hr s t hs ht S' I
    induction hc : I.card using Nat.strong_induction_on generalizing S' I with
    | _ c ih =>
      intro hdisj; by_cases hI : I.Nonempty
      · have hnb_eq : nextBottleneckSet (lineProfile p i q₁ q₂ s) μ lam S' I =
            nextBottleneckSet (lineProfile p i q₁ q₂ t) μ lam S' I := by
          rw [nextBottleneckSet_apply, nextBottleneckSet_apply]; congr 1; ext S
          simp only [mem_minimizerFamily, isRatioMinimizer_iff]
          exact and_congr_right fun _ ↦ and_congr_right fun hSI ↦
            forall_congr' fun T ↦ imp_congr_right fun _ ↦ imp_congr_right fun hTI ↦
              horder_const r hr (Disjoint.mono_right hSI hdisj) (Disjoint.mono_right hTI hdisj)
                hs ht
        rw [fullBottleneckPartition_of_nonempty _ μ lam S' hI,
          fullBottleneckPartition_of_nonempty _ μ lam S' hI, hnb_eq]
        exact congrArg _ (ih _ (hc ▸ card_sdiff_nextBottleneckSet_lt _ μ lam S' hI) _ _ rfl
          (Finset.disjoint_union_left.mpr ⟨Disjoint.mono_right Finset.sdiff_subset hdisj,
            disjoint_sdiff_self_right⟩))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; simp
  have hfg_const : ∀ r (hr : r + 1 < pts.length) {t : ℝ},
      t ∈ Set.Ioo pts[r] pts[r + 1] → fullGroups (lineProfile p i q₁ q₂ t) μ lam =
        fullGroups (lineProfile p i q₁ q₂ ((pts[r] + pts[r + 1]) / 2)) μ lam := fun r hr _ ht ↦ by
    rw [fullGroups_apply, fullGroups_apply]
    exact hpart_const r hr ht (hmid_mem r hr) ∅ Finset.univ (Finset.disjoint_empty_left _)
  have hmem_group : ∀ prof : StrategyProfile n m,
      ∃ (k : ℕ) (hk : k < (fullGroups prof μ lam).length),
        i ∈ (fullGroups prof μ lam)[k] ∧
        Disjoint (prefixUnion (fullGroups prof μ lam) k) (fullGroups prof μ lam)[k] := fun prof ↦ by
    have hsup_g : (fullGroups prof μ lam).foldr (· ∪ ·) ∅ = Finset.univ := by
      simpa [← fullGroups_apply] using
        (pairwise_disjoint_and_sup_fullBottleneckPartition prof μ lam ∅ Finset.univ).2
    have hmem_u : i ∈ (fullGroups prof μ lam).foldl (· ∪ ·) ∅ := by
      rw [foldl_union_empty_eq_foldr, hsup_g]; exact Finset.mem_univ i
    rcases (mem_foldl_union_iff _ _).mp hmem_u with h0 | ⟨S, hS, hiS⟩
    · exact absurd h0 (Finset.notMem_empty i)
    · rcases List.getElem_of_mem hS with ⟨k, hk, rfl⟩
      rcases groupClearRatio_fullGroups_eq_minClearRatio prof hμ hlam hk with ⟨_, hget, _⟩
      exact ⟨k, hk, hiS, Disjoint.mono_right
        (hget ▸ nextBottleneckSet_subset _ μ lam _ _) disjoint_sdiff_self_right⟩
  let pieceAt : StrategyProfile n m → ℝ × ℝ := fun prof ↦
    let k := (hmem_group prof).choose
    let S' := prefixUnion (fullGroups prof μ lam) k
    let S := (fullGroups prof μ lam)[k]'(hmem_group prof).choose_spec.1
    if clearRatio prof μ lam S' S < 1 then
      (-lineClearSlope p μ lam i q₁ q₂ S' S, 1 - lineClearIntercept p μ lam i q₂ S' S)
    else (0, 0)
  let piecePair : ℕ → ℝ × ℝ := fun r ↦
    if hr : r + 1 < pts.length then pieceAt (lineProfile p i q₁ q₂ ((pts[r] + pts[r + 1]) / 2))
    else (0, 0)
  let slopes : ℕ → ℝ := fun r ↦ (piecePair r).1
  let intercepts : ℕ → ℝ := fun r ↦ (piecePair r).2
  have hpiece_Icc : ∀ r (hr : r + 1 < pts.length), ∀ t ∈ Set.Icc pts[r] pts[r + 1],
      lineRate p μ lam i q₁ q₂ t = slopes r * t + intercepts r := by
    intro r hr
    refine eqOn_Icc_of_eqOn_Ioo (continuous_lineRate p hμ hlam i q₁ q₂)
      ((continuous_const.mul continuous_id).add continuous_const) (hget_lt r hr) fun t ht ↦ ?_
    set prof_m := lineProfile p i q₁ q₂ ((pts[r] + pts[r + 1]) / 2)
    set k := (hmem_group prof_m).choose
    have hdisj_k := (hmem_group prof_m).choose_spec.2.2
    have hfg_t : fullGroups (lineProfile p i q₁ q₂ t) μ lam = fullGroups prof_m μ lam :=
      hfg_const r hr ht
    have hk_t : k < (fullGroups (lineProfile p i q₁ q₂ t) μ lam).length :=
      hfg_t ▸ (hmem_group prof_m).choose_spec.1
    have hik_t : i ∈ (fullGroups (lineProfile p i q₁ q₂ t) μ lam)[k] := by
      simpa [hfg_t] using (hmem_group prof_m).choose_spec.2.1
    rw [lineRate_def]
    change patientRate (lineProfile p i q₁ q₂ t) μ lam i = slopes r * t + intercepts r
    rw [patientRate_eq_groupRate_fullGroups (lineProfile p i q₁ q₂ t) hμ hlam hk_t hik_t,
      groupRate_apply, groupClearRatio_of_lt _ μ lam _ hk_t]
    have hpref_eq : prefixUnion (fullGroups (lineProfile p i q₁ q₂ t) μ lam) k =
        prefixUnion (fullGroups prof_m μ lam) k := by rw [hfg_t]
    have hset_eq : (fullGroups (lineProfile p i q₁ q₂ t) μ lam)[k] =
        (fullGroups prof_m μ lam)[k]'(hmem_group prof_m).choose_spec.1 := by simp only [hfg_t]
    rw [hpref_eq, hset_eq]
    have hlt_iff := hone_const r hr hdisj_k ht (hmid_mem r hr)
    simp only [slopes, intercepts, piecePair, hr, ↓reduceDIte, pieceAt]
    split_ifs with hlt_m
    · rw [max_eq_right (by linarith [hlt_iff.mpr hlt_m]),
        clearRatio_lineProfile_affine p μ lam i q₁ q₂ hdisj_k (hsub_Icc r hr ⟨ht.1.le, ht.2.le⟩)]
      ring
    · rw [max_eq_left (by linarith [not_lt.mp (mt hlt_iff.mp hlt_m)])]; ring
  refine ⟨pts, slopes, intercepts, hlen, hpair, hhead, hlast,
    fun r hr ↦ ⟨fun _ ht ↦ hfg_const r hr ht, hpiece_Icc r hr⟩, ?_⟩
  intro r hr2 hm_pos
  have hr0 : r + 1 < pts.length := Nat.lt_of_succ_lt hr2
  set t_star := pts[r + 1]
  set t_minus := (pts[r] + pts[r + 1]) / 2
  set t_plus := (pts[r + 1] + pts[r + 2]) / 2
  have ht_m_mem := hmid_mem r hr0
  have ht_p_mem := hmid_mem (r + 1) hr2
  have ht_m_01 := hsub_Icc r hr0 ⟨ht_m_mem.1.le, ht_m_mem.2.le⟩
  have ht_p_01 := hsub_Icc (r + 1) hr2 ⟨ht_p_mem.1.le, ht_p_mem.2.le⟩
  have hr_star_pos : 0 < lineRate p μ lam i q₁ q₂ t_star := by
    have h0 : 0 ≤ lineRate p μ lam i q₁ q₂ t_minus := patientRate_nonneg _ μ lam i
    have hm1 := hpiece_Icc r hr0 t_minus ⟨ht_m_mem.1.le, ht_m_mem.2.le⟩
    have hm2 := hpiece_Icc r hr0 t_star ⟨(hget_lt r hr0).le, le_rfl⟩
    have hlt_ms : t_minus < t_star := ht_m_mem.2
    linarith [mul_lt_mul_of_pos_left hlt_ms hm_pos]
  set prof_m := lineProfile p i q₁ q₂ t_minus
  set prof_p := lineProfile p i q₁ q₂ t_plus
  set gs_m := fullGroups prof_m μ lam
  set gs_p := fullGroups prof_p μ lam
  set k_m := (hmem_group prof_m).choose
  have hk_m : k_m < gs_m.length := (hmem_group prof_m).choose_spec.1
  have hik_m : i ∈ gs_m[k_m] := (hmem_group prof_m).choose_spec.2.1
  set k_p := (hmem_group prof_p).choose
  have hk_p : k_p < gs_p.length := (hmem_group prof_p).choose_spec.1
  have hik_p : i ∈ gs_p[k_p] := (hmem_group prof_p).choose_spec.2.1
  have hslope_m_eq : slopes r =
      -lineClearSlope p μ lam i q₁ q₂ (prefixUnion gs_m k_m) gs_m[k_m] := by
    simp only [slopes, piecePair, hr0, ↓reduceDIte, pieceAt] at hm_pos ⊢
    split_ifs at hm_pos ⊢
    · rfl
    · dsimp only at hm_pos; exact absurd hm_pos (lt_irrefl 0)
  have hslope_p_eq : slopes (r + 1) =
      -lineClearSlope p μ lam i q₁ q₂ (prefixUnion gs_p k_p) gs_p[k_p] := by
    have hs1 := hpiece_Icc (r + 1) hr2 t_star ⟨le_rfl, (hget_lt (r + 1) hr2).le⟩
    simp only [slopes, intercepts, piecePair, hr2, ↓reduceDIte, pieceAt] at hs1 ⊢
    split_ifs at hs1 ⊢
    · rfl
    · dsimp only at hs1; linarith
  have hpair_gm : gs_m.Pairwise Disjoint := by
    simpa [gs_m, ← fullGroups_apply] using
      (pairwise_disjoint_and_sup_fullBottleneckPartition prof_m μ lam ∅ Finset.univ).1
  have hpair_gp : gs_p.Pairwise Disjoint := by
    simpa [gs_p, ← fullGroups_apply] using
      (pairwise_disjoint_and_sup_fullBottleneckPartition prof_p μ lam ∅ Finset.univ).1
  have hsup_gp : gs_p.foldr (· ∪ ·) ∅ = Finset.univ := by
    simpa [gs_p, ← fullGroups_apply] using
      (pairwise_disjoint_and_sup_fullBottleneckPartition prof_p μ lam ∅ Finset.univ).2
  have huniq_idx : ∀ {L : List (Finset (Fin n))}, L.Pairwise Disjoint →
      ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length), i ∈ L[a] → i ∈ L[b] → a = b := by
    intro L hL a b ha hb hia hib; by_contra hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hL a b ha hb hlt) hia hib
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hL b a hb ha hgt) hib hia
  have htake_of_eq : ∀ u (hu : u ≤ gs_m.length),
      (∀ j (hj : j < u), ∃ hj_p : j < gs_p.length,
        gs_m[j]'(Nat.lt_of_lt_of_le hj hu) = gs_p[j]'hj_p) → gs_m.take u = gs_p.take u := by
    intro u hu hpre; by_cases hu0 : u = 0; · simp [hu0]
    rcases hpre (u - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hu0) Nat.one_pos) with ⟨hp_len, _⟩
    refine List.ext_getElem (by simp [hu, (by omega : u ≤ gs_p.length)]) fun j hj1 _ ↦ ?_
    have hj_lt : j < u := by simpa [hu] using hj1
    rcases hpre j hj_lt with ⟨_, hgj⟩; simpa using hgj
  by_cases hall : ∀ ℓ (hℓ : ℓ ≤ k_m), ∃ (hℓ_p : ℓ < gs_p.length),
      gs_m[ℓ]'(Nat.lt_of_le_of_lt hℓ hk_m) = gs_p[ℓ]'hℓ_p
  · rcases hall k_m le_rfl with ⟨hk_mp, hset_eq_k⟩
    have hkp_eq : k_p = k_m := huniq_idx hpair_gp hk_p hk_mp hik_p (hset_eq_k ▸ hik_m)
    have htake_eq := htake_of_eq k_m hk_m.le fun j hj ↦ hall j hj.le
    rw [hslope_p_eq, show prefixUnion gs_p k_p = prefixUnion gs_m k_m by
      simp [hkp_eq, prefixUnion_apply, htake_eq],
      show gs_p[k_p] = gs_m[k_m] by simp [hkp_eq, hset_eq_k], ← hslope_m_eq]
    exact hm_pos
  · push Not at hall
    let P_diff : ℕ → Prop := fun ℓ ↦ ∃ (hℓ : ℓ ≤ k_m),
      ∀ (hℓ_p : ℓ < gs_p.length), gs_m[ℓ]'(Nat.lt_of_le_of_lt hℓ hk_m) ≠ gs_p[ℓ]'hℓ_p
    have hex_diff : ∃ ℓ, P_diff ℓ := let ⟨ℓ₀, hℓ₀, hn₀⟩ := hall; ⟨ℓ₀, hℓ₀, hn₀⟩
    set ℓ := Nat.find hex_diff
    rcases Nat.find_spec hex_diff with ⟨hℓ_le, hℓ_ne⟩
    have hℓ_m : ℓ < gs_m.length := Nat.lt_of_le_of_lt hℓ_le hk_m
    have htake_eq := htake_of_eq ℓ hℓ_m.le fun j hj ↦ by
      have hnot := Nat.find_min hex_diff hj
      dsimp only [P_diff] at hnot; push Not at hnot; exact hnot (hj.le.trans hℓ_le)
    set S' := prefixUnion gs_m ℓ
    have hS'_eq_p : prefixUnion gs_p ℓ = S' := by simp [S', prefixUnion_apply, htake_eq]
    have hi_notMem_S' : i ∉ S' := by
      dsimp only [S']; rw [prefixUnion_apply, mem_foldl_union_iff]
      rintro (h0 | ⟨T, hT, hiT⟩); · exact Finset.notMem_empty i h0
      rcases List.getElem_of_mem hT with ⟨j, hj_take, rfl⟩
      have hj_lt_ℓ : j < ℓ :=
        lt_of_lt_of_le (by rwa [List.length_take] at hj_take) (Nat.min_le_left _ _)
      rw [List.getElem_take] at hiT
      exact (Nat.ne_of_lt (lt_of_lt_of_le hj_lt_ℓ hℓ_le))
        (huniq_idx hpair_gm (Nat.lt_trans hj_lt_ℓ hℓ_m) hk_m hiT hik_m)
    have hℓ_p : ℓ < gs_p.length := by
      by_contra hge
      have hS'_univ : S' = Finset.univ := by
        rw [← hS'_eq_p, prefixUnion_apply, List.take_of_length_le (not_lt.mp hge),
          foldl_union_empty_eq_foldr, hsup_gp]
      exact hi_notMem_S' (hS'_univ ▸ Finset.mem_univ i)
    have hne_sets : gs_m[ℓ] ≠ gs_p[ℓ] := hℓ_ne hℓ_p
    set I := (Finset.univ : Finset (Fin n)) \ S'
    set S'' := gs_m[ℓ]
    set W := gs_p[ℓ]
    rcases groupClearRatio_fullGroups_eq_minClearRatio prof_m hμ hlam hℓ_m with ⟨_, hget_m, _⟩
    rcases groupClearRatio_fullGroups_eq_minClearRatio prof_p hμ hlam hℓ_p with ⟨_, hget_p, _⟩
    have hget_m' : S'' = nextBottleneckSet prof_m μ lam S' I := hget_m
    have hget_p' : W = nextBottleneckSet prof_p μ lam S' I := by
      dsimp only [W, gs_p, I]; rw [← hS'_eq_p]; exact hget_p
    have hI_ne : I.Nonempty := ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_notMem_S'⟩⟩
    rcases isRatioMinimizer_iff.mp (hget_m' ▸ isRatioMinimizer_nextBottleneckSet prof_m hμ hlam
      S' hI_ne) with ⟨hS''_ne, hS''_sub, hS''_opt⟩
    rcases isRatioMinimizer_iff.mp (hget_p' ▸ isRatioMinimizer_nextBottleneckSet prof_p hμ hlam
      S' hI_ne) with ⟨hW_ne, hW_sub, hW_opt⟩
    have hdisj_S'' : Disjoint S' S'' := Disjoint.mono_right hS''_sub disjoint_sdiff_self_right
    have hdisj_W : Disjoint S' W := Disjoint.mono_right hW_sub disjoint_sdiff_self_right
    have hle_m := hS''_opt W hW_ne hW_sub
    have hle_p := hW_opt S'' hS''_ne hS''_sub
    rw [clearRatio_lineProfile_affine p μ lam i q₁ q₂ hdisj_S'' ht_m_01,
      clearRatio_lineProfile_affine p μ lam i q₁ q₂ hdisj_W ht_m_01] at hle_m
    rw [clearRatio_lineProfile_affine p μ lam i q₁ q₂ hdisj_W ht_p_01,
      clearRatio_lineProfile_affine p μ lam i q₁ q₂ hdisj_S'' ht_p_01] at hle_p
    set α_W := lineClearSlope p μ lam i q₁ q₂ S' W
    set β_W := lineClearIntercept p μ lam i q₂ S' W
    set α_S'' := lineClearSlope p μ lam i q₁ q₂ S' S''
    set β_S'' := lineClearIntercept p μ lam i q₂ S' S''
    change α_S'' * t_minus + β_S'' ≤ α_W * t_minus + β_W at hle_m
    change α_W * t_plus + β_W ≤ α_S'' * t_plus + β_S'' at hle_p
    have hα_le : α_W ≤ α_S'' := by
      by_contra hgt
      have ht_mp : t_minus < t_plus := lt_trans
        (show t_minus < pts[r + 1] from ht_m_mem.2) (show pts[r + 1] < t_plus from ht_p_mem.1)
      have hp := mul_pos (sub_pos.mpr (not_le.mp hgt)) (sub_pos.mpr ht_mp)
      linarith
    have hα_lt : α_W < α_S'' := by
      refine lt_of_le_of_ne hα_le fun heq_α ↦ hne_sets ?_
      rw [heq_α] at hle_m hle_p
      have heq_β : β_W = β_S'' := by linarith
      have hf_eq_m : clearRatio prof_m μ lam S' W = clearRatio prof_m μ lam S' S'' := by
        rw [clearRatio_lineProfile_affine p μ lam i q₁ q₂ hdisj_W ht_m_01,
          clearRatio_lineProfile_affine p μ lam i q₁ q₂ hdisj_S'' ht_m_01]
        change α_W * t_minus + β_W = α_S'' * t_minus + β_S''; rw [heq_α, heq_β]
      have hf_eq_p : clearRatio prof_p μ lam S' S'' = clearRatio prof_p μ lam S' W := by
        rw [clearRatio_lineProfile_affine p μ lam i q₁ q₂ hdisj_S'' ht_p_01,
          clearRatio_lineProfile_affine p μ lam i q₁ q₂ hdisj_W ht_p_01]
        change α_S'' * t_plus + β_S'' = α_W * t_plus + β_W; rw [heq_α, heq_β]
      exact Finset.Subset.antisymm
        (hget_p' ▸ subset_nextBottleneckSet_of_isRatioMinimizer
          (isRatioMinimizer_iff.mpr ⟨hS''_ne, hS''_sub, fun T hT hTI ↦ hf_eq_p ▸ hW_opt T hT hTI⟩))
        (hget_m' ▸ subset_nextBottleneckSet_of_isRatioMinimizer
          (isRatioMinimizer_iff.mpr ⟨hW_ne, hW_sub, fun T hT hTI ↦ hf_eq_m ▸ hS''_opt T hT hTI⟩))
    have hα_S''_nonpos : α_S'' ≤ 0 := by
      by_cases hiS'' : i ∈ S''
      · have hℓ_eq : ℓ = k_m := huniq_idx hpair_gm hℓ_m hk_m hiS'' hik_m
        have hS''_eq : α_S'' = lineClearSlope p μ lam i q₁ q₂ (prefixUnion gs_m k_m) gs_m[k_m] := by
          simp [α_S'', S', S'', hℓ_eq]
        linarith
      · exact (lineClearSlope_eq_zero_of_notMem p μ lam i q₁ q₂ hi_notMem_S' hiS'').le
    have hα_W_neg : α_W < 0 := hα_lt.trans_le hα_S''_nonpos
    have hiW : i ∈ W := by
      by_contra hiW
      exact hα_W_neg.ne (lineClearSlope_eq_zero_of_notMem p μ lam i q₁ q₂ hi_notMem_S' hiW)
    have hkp_eq : k_p = ℓ := huniq_idx hpair_gp hk_p hℓ_p hik_p hiW
    have hα_W_eq : lineClearSlope p μ lam i q₁ q₂ (prefixUnion gs_p k_p) gs_p[k_p] = α_W := by
      simp [α_W, W, hkp_eq, hS'_eq_p]
    linarith

/-- Valley decomposition of `lineRate` on `[0, 1]`: there exists a breakpoint `t_min ∈ [0, 1]`
such that `lineRate` is nonincreasing (`AntitoneOn`) on `[0, t_min]` and strictly increasing
(`StrictMonoOn`) on `[t_min, 1]`. -/
theorem exists_antitoneOn_strictMonoOn_lineRate {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n)
    (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) :
    ∃ t_min ∈ Set.Icc (0 : ℝ) 1,
      AntitoneOn (lineRate p μ lam i q₁ q₂) (Set.Icc 0 t_min) ∧
      StrictMonoOn (lineRate p μ lam i q₁ q₂) (Set.Icc t_min 1) := by
  classical
  obtain ⟨pts, slopes, intercepts, hlen, hpair, hhead, hlast, hpieces, hpersist⟩ :=
    exists_piecewise_affine_lineRate p hμ hlam i q₁ q₂
  set h := lineRate p μ lam i q₁ q₂
  have h0_lt : 0 < pts.length := by omega
  have hlast_lt : pts.length - 1 < pts.length := by omega
  have hpts0 : pts[0]'h0_lt = 0 := hhead h0_lt
  have hpts_last : pts[pts.length - 1]'hlast_lt = 1 := hlast hlast_lt
  have hget_le : ∀ {a b : ℕ} (ha : a < pts.length) (hb : b < pts.length),
      a ≤ b → pts[a] ≤ pts[b] := fun ha hb hab ↦
    (eq_or_lt_of_le hab).elim (fun heq ↦ by simp [heq])
      (fun hlt ↦ (List.pairwise_iff_getElem.mp hpair _ _ ha hb hlt).le)
  have hpts_Icc : ∀ k (hk : k < pts.length), pts[k] ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨hpts0 ▸ hget_le h0_lt hk (Nat.zero_le k),
      hpts_last ▸ hget_le hk hlast_lt (Nat.le_sub_one_of_lt hk)⟩
  have hpersist_le : ∀ {a b : ℕ}, a ≤ b → b + 1 < pts.length → 0 < slopes a → 0 < slopes b := by
    intro a b hab; induction b with
    | zero => rcases Nat.eq_zero_of_le_zero hab with rfl; exact fun _ hp ↦ hp
    | succ b ih =>
      intro hb1 hp; rcases Nat.of_le_succ hab with hle | rfl
      · exact hpersist b hb1 (ih hle (Nat.lt_of_succ_lt hb1) hp)
      · exact hp
  have hanti_prefix : ∀ k (hk : k < pts.length),
      (∀ r < k, slopes r ≤ 0) → AntitoneOn h (Set.Icc 0 pts[k]) := by
    intro k; induction k with
    | zero =>
      intro _ _ x hx y hy _; rw [hpts0] at hx hy
      rw [le_antisymm hx.2 hx.1, le_antisymm hy.2 hy.1]
    | succ k ih =>
      intro hk1 hneg x hx y hy hxy
      have hk : k < pts.length := Nat.lt_of_succ_lt hk1
      have hih := ih hk fun r hr ↦ hneg r (Nat.lt_succ_of_lt hr)
      have hseg : AntitoneOn h (Set.Icc pts[k] pts[k + 1]) := fun u hu v hv huv ↦ by
        rw [(hpieces k hk1).2 u hu, (hpieces k hk1).2 v hv]
        linarith [mul_le_mul_of_nonpos_left huv (hneg k (Nat.lt_succ_self k))]
      by_cases hyk : y ≤ pts[k]
      · exact hih ⟨hx.1, hxy.trans hyk⟩ ⟨hy.1, hyk⟩ hxy
      · by_cases hxk : pts[k] ≤ x
        · exact hseg ⟨hxk, hx.2⟩ ⟨(not_le.mp hyk).le, hy.2⟩ hxy
        · exact (hseg ⟨le_rfl, hget_le hk hk1 (Nat.le_succ k)⟩
            ⟨(not_le.mp hyk).le, hy.2⟩ (not_le.mp hyk).le).trans
            (hih ⟨hx.1, (not_le.mp hxk).le⟩ ⟨(hpts_Icc k hk).1, le_rfl⟩ (not_le.mp hxk).le)
  have hmono_suffix : ∀ d (k : ℕ) (hk : k < pts.length), pts.length - 1 - k = d →
      (∀ r, k ≤ r → r + 1 < pts.length → 0 < slopes r) → StrictMonoOn h (Set.Icc pts[k] 1) := by
    intro d; induction d with
    | zero =>
      intro k hk hd _ x hx y hy hxy; have hk_eq : k = pts.length - 1 := by omega
      subst hk_eq; rw [hpts_last] at hx hy; linarith [hx.1, hy.2]
    | succ d ih =>
      intro k hk hd hpos x hx y hy hxy
      have hk1 : k + 1 < pts.length := by omega
      have hih := ih (k + 1) hk1 (by omega) fun r hr ↦ hpos r (Nat.le_of_succ_le hr)
      have hseg : StrictMonoOn h (Set.Icc pts[k] pts[k + 1]) := fun u hu v hv huv ↦ by
        rw [(hpieces k hk1).2 u hu, (hpieces k hk1).2 v hv]
        linarith [mul_lt_mul_of_pos_left huv (hpos k le_rfl hk1)]
      by_cases hyk1 : y ≤ pts[k + 1]
      · exact hseg ⟨hx.1, hxy.le.trans hyk1⟩ ⟨hx.1.trans hxy.le, hyk1⟩ hxy
      · by_cases hxk1 : pts[k + 1] ≤ x
        · exact hih ⟨hxk1, hx.2⟩ ⟨(not_le.mp hyk1).le, hy.2⟩ hxy
        · exact (hseg ⟨hx.1, (not_le.mp hxk1).le⟩
            ⟨hget_le hk hk1 (Nat.le_succ k), le_rfl⟩ (not_le.mp hxk1)).trans
            (hih ⟨le_rfl, (hpts_Icc (k + 1) hk1).2⟩ ⟨(not_le.mp hyk1).le, hy.2⟩ (not_le.mp hyk1))
  by_cases hex : ∃ r, r + 1 < pts.length ∧ 0 < slopes r
  · set r_star := Nat.find hex
    rcases Nat.find_spec hex with ⟨hr_s1, hr_sp⟩
    have hr_s : r_star < pts.length := Nat.lt_of_succ_lt hr_s1
    refine ⟨pts[r_star], hpts_Icc r_star hr_s,
      hanti_prefix r_star hr_s fun r hr ↦ not_lt.mp fun hp ↦
        Nat.find_min hex hr ⟨Nat.lt_trans (Nat.succ_lt_succ hr) hr_s1, hp⟩,
      hmono_suffix _ r_star hr_s rfl fun r hr hr1 ↦ hpersist_le hr hr1 hr_sp⟩
  · push Not at hex
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_, fun _ hx _ hy hxy ↦ by linarith [hx.1, hy.2]⟩
    have hanti := hanti_prefix (pts.length - 1) hlast_lt fun r _ ↦ hex r (by omega)
    rwa [hpts_last] at hanti

/-- Persistence of strict increase along a unilateral simplex line: if `lineRate` increases
between `t₁ < t₂` in `[0, 1]`, it strictly increases from `t₂` to every `t₃ ∈ (t₂, 1]`. -/
theorem lineRate_strict_increase_persists {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n)
    (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) {t₁ t₂ t₃ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) (ht₃ : t₃ ∈ Set.Icc (0 : ℝ) 1)
    (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (hinc : lineRate p μ lam i q₁ q₂ t₁ < lineRate p μ lam i q₁ q₂ t₂) :
    lineRate p μ lam i q₁ q₂ t₂ < lineRate p μ lam i q₁ q₂ t₃ := by
  obtain ⟨t_min, _, hanti, hmono⟩ := exists_antitoneOn_strictMonoOn_lineRate p hμ hlam i q₁ q₂
  have ht_min_lt : t_min < t₂ := by
    by_contra hle
    linarith [hanti ⟨ht₁.1, h12.le.trans (not_lt.mp hle)⟩ ⟨ht₂.1, not_lt.mp hle⟩ h12.le]
  exact hmono ⟨ht_min_lt.le, ht₂.2⟩ ⟨(ht_min_lt.trans h23).le, ht₃.2⟩ h23

/-- Symmetric persistence of strict decrease backward along `[0, 1]`. -/
theorem lineRate_strict_decrease_precedes {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n)
    (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) {t₁ t₂ t₃ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) (ht₃ : t₃ ∈ Set.Icc (0 : ℝ) 1)
    (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (hdec : lineRate p μ lam i q₁ q₂ t₃ < lineRate p μ lam i q₁ q₂ t₂) :
    lineRate p μ lam i q₁ q₂ t₂ < lineRate p μ lam i q₁ q₂ t₁ := by
  rw [← lineRate_symm p μ lam i q₁ q₂ ht₃, ← lineRate_symm p μ lam i q₁ q₂ ht₂] at hdec
  rw [← lineRate_symm p μ lam i q₁ q₂ ht₂, ← lineRate_symm p μ lam i q₁ q₂ ht₁]
  exact lineRate_strict_increase_persists p hμ hlam i q₂ q₁
    ⟨sub_nonneg.mpr ht₃.2, sub_le_self 1 ht₃.1⟩ ⟨sub_nonneg.mpr ht₂.2, sub_le_self 1 ht₂.1⟩
    ⟨sub_nonneg.mpr ht₁.2, sub_le_self 1 ht₁.1⟩ (by linarith) (by linarith) hdec

/-- Endpoint maximum bound along any unilateral simplex line: `lineRate t ≤ max (lineRate 0)
(lineRate 1)` for all `t ∈ [0, 1]`. -/
theorem lineRate_le_max_endpoints {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n)
    (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    lineRate p μ lam i q₁ q₂ t ≤
      max (lineRate p μ lam i q₁ q₂ 0) (lineRate p μ lam i q₁ q₂ 1) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · exact le_max_left _ _
  rcases eq_or_lt_of_le ht.2 with rfl | ht1; · exact le_max_right _ _
  by_contra hgt; rcases max_lt_iff.mp (not_le.mp hgt) with ⟨h0, h1⟩
  linarith [lineRate_strict_increase_persists p hμ hlam i q₁ q₂
    ⟨le_rfl, zero_le_one⟩ ht ⟨zero_le_one, le_rfl⟩ ht0 ht1 h0]

/-- Quasiconvexity of `lineRate` on `[0, 1]`. -/
theorem quasiconvexOn_lineRate {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n)
    (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) :
    QuasiconvexOn ℝ (Set.Icc (0 : ℝ) 1) (lineRate p μ lam i q₁ q₂) := by
  obtain ⟨t_min, _, hanti, hmono⟩ := exists_antitoneOn_strictMonoOn_lineRate p hμ hlam i q₁ q₂
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hw01 : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc 0 1) hx hy ha hb hab
  have hw_mm : a • x + b • y ∈ Set.Icc (min x y) (max x y) :=
    (convex_Icc (min x y) (max x y)) ⟨min_le_left x y, le_max_left x y⟩
      ⟨min_le_right x y, le_max_right x y⟩ ha hb hab
  rcases le_total (a • x + b • y) t_min with hle | hge
  · have h1 := hanti ⟨le_min hx.1 hy.1, hw_mm.1.trans hle⟩ ⟨hw01.1, hle⟩ hw_mm.1
    rcases min_choice x y with hmin | hmin <;> rw [hmin] at h1
    · exact h1.trans (le_max_left _ _)
    · exact h1.trans (le_max_right _ _)
  · have h1 := hmono.monotoneOn ⟨hge, hw01.2⟩ ⟨hge.trans hw_mm.2, max_le hx.2 hy.2⟩ hw_mm.2
    rcases max_choice x y with hmax | hmax <;> rw [hmax] at h1
    · exact h1.trans (le_max_left _ _)
    · exact h1.trans (le_max_right _ _)

private lemma exists_step_in_Ioo {t ε : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ δ > 0, t - δ ∈ Set.Icc (0 : ℝ) 1 ∧ t + δ ∈ Set.Icc (0 : ℝ) 1 ∧
      dist (t - δ) t < ε ∧ dist (t + δ) t < ε := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (ε / 2) (min (t / 2) ((1 - t) / 2)) := ⟨_, rfl⟩
  have hp : 0 < δ := by
    rw [hδ]; exact lt_min (by linarith) (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
  have hε' : δ < ε := by rw [hδ]; exact (min_le_left _ _).trans_lt (by linarith)
  have ht1 : δ ≤ t / 2 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ht2 : δ ≤ (1 - t) / 2 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hp, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
  · rw [Real.dist_eq, show t - δ - t = -δ by ring, abs_neg, abs_of_pos hp]; exact hε'
  · rw [Real.dist_eq, show t + δ - t = δ by ring, abs_of_pos hp]; exact hε'

/-- `lineRate` admits no strict interior local maximum on `(0, 1)`. -/
theorem not_isStrictLocalMax_lineRate {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n)
    (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∀ᶠ s in 𝓝[≠] t, lineRate p μ lam i q₁ q₂ s < lineRate p μ lam i q₁ q₂ t := by
  intro hmax
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmax) with ⟨ε, hε, hball⟩
  obtain ⟨δ, hδ, ht_sub, ht_add, hd1, hd2⟩ := exists_step_in_Ioo ht hε
  have hl := hball hd1 (Set.mem_compl_singleton_iff.mpr (by linarith))
  have hr := hball hd2 (Set.mem_compl_singleton_iff.mpr (by linarith))
  linarith [lineRate_strict_increase_persists p hμ hlam i q₁ q₂ ht_sub ⟨ht.1.le, ht.2.le⟩ ht_add
    (by linarith) (by linarith) hl]

/-- Any weak local maximum of `lineRate` at an interior point `t ∈ (0, 1)` is a global minimum of
`lineRate` across the entire closed segment `[0, 1]`. -/
theorem isGlobalMinOn_of_isLocalMax_lineRate {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n)
    (q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : IsLocalMax (lineRate p μ lam i q₁ q₂) t) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, lineRate p μ lam i q₁ q₂ t ≤ lineRate p μ lam i q₁ q₂ s := by
  rcases Metric.eventually_nhds_iff.mp hmax with ⟨ε, hε, hball⟩
  obtain ⟨δ, hδ, ht_sub, ht_add, hd1, hd2⟩ := exists_step_in_Ioo ht hε
  have hl := hball hd1
  have hr := hball hd2
  intro s hs; by_contra hlt; push Not at hlt
  rcases lt_trichotomy s t with hst | rfl | hts
  · linarith [lineRate_strict_increase_persists p hμ hlam i q₁ q₂ hs ⟨ht.1.le, ht.2.le⟩ ht_add
      hst (by linarith) hlt]
  · exact lt_irrefl _ hlt
  · linarith [lineRate_strict_decrease_precedes p hμ hlam i q₁ q₂ ht_sub ⟨ht.1.le, ht.2.le⟩ hs
      (by linarith) hts hlt]

/-! ### Nonempty, closed, compact, convex global best-response sets -/

/-- Global best-response strategies in `Convexity.StdSimplex ℝ (Fin m)` for queue `i`. -/
def bestResponseSimplexSet {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) : Set (Convexity.StdSimplex ℝ (Fin m)) :=
  {q | ∀ q' : Convexity.StdSimplex ℝ (Fin m),
    patientRate (Function.update p i q) μ lam i ≤ patientRate (Function.update p i q') μ lam i}

theorem bestResponseSimplexSet_def {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) : bestResponseSimplexSet p μ lam i =
      {q | ∀ q' : Convexity.StdSimplex ℝ (Fin m),
        patientRate (Function.update p i q) μ lam i ≤
          patientRate (Function.update p i q') μ lam i} := by rfl

@[simp] theorem mem_bestResponseSimplexSet_iff {n m : ℕ} {p : StrategyProfile n m}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} {i : Fin n} {q : Convexity.StdSimplex ℝ (Fin m)} :
    q ∈ bestResponseSimplexSet p μ lam i ↔ ∀ q' : Convexity.StdSimplex ℝ (Fin m),
      patientRate (Function.update p i q) μ lam i ≤
        patientRate (Function.update p i q') μ lam i := by rfl

theorem isPatientRateNash_iff_forall_mem_bestResponseSimplexSet {n m : ℕ} (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (p : StrategyProfile n m) :
    IsPatientRateNash μ lam p ↔ ∀ i : Fin n, p i ∈ bestResponseSimplexSet p μ lam i := by
  simp [isPatientRateNash_iff, Function.update_eq_self]

private lemma continuous_unilateral_patientRate {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n) :
    Continuous (fun q : Convexity.StdSimplex ℝ (Fin m) ↦
      patientRate (Function.update p i q) μ lam i) := by
  refine (continuous_patientRate_coord hμ hlam i).comp (continuous_pi fun l ↦ ?_)
  by_cases hli : l = i
  · subst hli; simp_rw [Function.update_self]; exact continuous_id'
  · simp_rw [Function.update_of_ne hli]; exact continuous_const

/-- For `0 < m`, queue `i`'s global best-response set in `Convexity.StdSimplex` is nonempty. -/
theorem nonempty_bestResponseSimplexSet {n m : ℕ} (hm : 0 < m) (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n) :
    (bestResponseSimplexSet p μ lam i).Nonempty := by
  obtain ⟨q, -, hmin⟩ := isCompact_univ.exists_isMinOn
    ⟨Convexity.StdSimplex.single ⟨0, hm⟩, Set.mem_univ _⟩
    (continuous_unilateral_patientRate p hμ hlam i).continuousOn
  exact ⟨q, mem_bestResponseSimplexSet_iff.mpr fun q' ↦ isMinOn_iff.mp hmin q' (Set.mem_univ q')⟩

/-- Queue `i`'s global best-response set in `Convexity.StdSimplex ℝ (Fin m)` is closed. -/
theorem isClosed_bestResponseSimplexSet {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n) :
    IsClosed (bestResponseSimplexSet p μ lam i) := by
  have heq : bestResponseSimplexSet p μ lam i = ⋂ q' : Convexity.StdSimplex ℝ (Fin m),
      {q | patientRate (Function.update p i q) μ lam i ≤
        patientRate (Function.update p i q') μ lam i} := by ext q; simp
  rw [heq]; exact isClosed_iInter fun _ ↦
    isClosed_le (continuous_unilateral_patientRate p hμ hlam i) continuous_const

/-- Queue `i`'s global best-response set in `Convexity.StdSimplex ℝ (Fin m)` is compact. -/
theorem isCompact_bestResponseSimplexSet {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n) :
    IsCompact (bestResponseSimplexSet p μ lam i) :=
  (isClosed_bestResponseSimplexSet p hμ hlam i).isCompact

/-- Convexity of `bestResponseSimplexSet` under `mixSimplex`. -/
theorem mixSimplex_mem_bestResponseSimplexSet {n m : ℕ} {p : StrategyProfile n m}
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) {i : Fin n}
    {q₁ q₂ : Convexity.StdSimplex ℝ (Fin m)}
    (hq₁ : q₁ ∈ bestResponseSimplexSet p μ lam i) (hq₂ : q₂ ∈ bestResponseSimplexSet p μ lam i)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    mixSimplex q₁ q₂ t ht ∈ bestResponseSimplexSet p μ lam i := by
  rw [mem_bestResponseSimplexSet_iff] at hq₁ hq₂ ⊢; intro q'
  have hle := lineRate_le_max_endpoints p hμ hlam i q₁ q₂ ht
  rw [lineRate_def, mixSimplexClamped_of_mem_Icc q₁ q₂ ht, lineRate_zero, lineRate_one] at hle
  exact hle.trans (max_le (hq₂ q') (hq₁ q'))

/-- Coordinate representation of queue `i`'s global best-response set in `Fin m → ℝ`. -/
def bestResponseCoordSet {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) : Set (Fin m → ℝ) :=
  (fun q : Convexity.StdSimplex ℝ (Fin m) ↦ (q.weights : Fin m → ℝ)) ''
    bestResponseSimplexSet p μ lam i

theorem bestResponseCoordSet_def {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) : bestResponseCoordSet p μ lam i =
      (fun q : Convexity.StdSimplex ℝ (Fin m) ↦ (q.weights : Fin m → ℝ)) ''
        bestResponseSimplexSet p μ lam i := by rfl

theorem bestResponseCoordSet_subset {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) : bestResponseCoordSet p μ lam i ⊆ simplexCoordSet m := by
  rw [bestResponseCoordSet_def, simplexCoordSet_def]; rintro _ ⟨q, -, rfl⟩; exact ⟨q, rfl⟩

/-- For `0 < m`, queue `i`'s coordinate best-response set in `Fin m → ℝ` is nonempty. -/
theorem nonempty_bestResponseCoordSet {n m : ℕ} (hm : 0 < m) (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n) :
    (bestResponseCoordSet p μ lam i).Nonempty := by
  rw [bestResponseCoordSet_def]; exact (nonempty_bestResponseSimplexSet hm p hμ hlam i).image _

/-- Queue `i`'s coordinate best-response set in `Fin m → ℝ` is compact. -/
theorem isCompact_bestResponseCoordSet {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n) :
    IsCompact (bestResponseCoordSet p μ lam i) := by
  rw [bestResponseCoordSet_def]; exact (isCompact_bestResponseSimplexSet p hμ hlam i).image
    (continuous_pi fun j ↦ Convexity.StdSimplex.continuous_weights_apply ℝ j)

/-- Queue `i`'s coordinate best-response set in `Fin m → ℝ` is closed. -/
theorem isClosed_bestResponseCoordSet {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n) :
    IsClosed (bestResponseCoordSet p μ lam i) :=
  (isCompact_bestResponseCoordSet p hμ hlam i).isClosed

/-- Queue `i`'s coordinate best-response set in `Fin m → ℝ` is convex. -/
theorem convex_bestResponseCoordSet {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n) :
    Convex ℝ (bestResponseCoordSet p μ lam i) := by
  rw [bestResponseCoordSet_def]; rintro x₁ ⟨q₁, hq₁, rfl⟩ x₂ ⟨q₂, hq₂, rfl⟩ a b ha hb hab
  have ha_Icc : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  refine ⟨mixSimplex q₁ q₂ a ha_Icc,
    mixSimplex_mem_bestResponseSimplexSet hμ hlam hq₁ hq₂ ha_Icc, ?_⟩
  ext j; simp [show b = 1 - a by linarith]

/-! ### Existence of pure Nash equilibria via Kakutani's fixed-point theorem -/

private noncomputable def coordToSimplex {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) :
    Convexity.StdSimplex ℝ (Fin m) := by
  classical
  exact if hx : x ∈ simplexCoordSet m then simplexOfCoord x hx
    else Convexity.StdSimplex.single ⟨0, hm⟩

private lemma coordToSimplex_of_mem {m : ℕ} (hm : 0 < m) {x : Fin m → ℝ}
    (hx : x ∈ simplexCoordSet m) : coordToSimplex hm x = simplexOfCoord x hx := by
  classical simp [coordToSimplex, hx]

private lemma continuousOn_coordToSimplex {m : ℕ} (hm : 0 < m) :
    ContinuousOn (coordToSimplex hm) (simplexCoordSet m) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (simplexCoordSet m).domRestrict (coordToSimplex hm) = (simplexCoordHomeo m).symm := by
    ext x j; rw [Set.domRestrict_apply, coordToSimplex_of_mem hm x.2]; rfl
  rw [heq]; exact (simplexCoordHomeo m).continuous_symm

private noncomputable def coordNegRate {n m : ℕ} (hm : 0 < m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) (x : Fin n → Fin m → ℝ) (y : Fin m → ℝ) : ℝ :=
  -patientRate (Function.update (fun l ↦ coordToSimplex hm (x l)) i (coordToSimplex hm y)) μ lam i

private lemma argmaxOn_coordNegRate_eq_bestResponseCoordSet {n m : ℕ} (hm : 0 < m)
    (μ : Fin m → ℝ) (lam : Fin n → ℝ) (i : Fin n) (x : Fin n → Fin m → ℝ) :
    GameTheory.argmaxOn (simplexCoordSet m) (coordNegRate hm μ lam i) x =
      bestResponseCoordSet (fun l ↦ coordToSimplex hm (x l)) μ lam i := by
  have hq_id : ∀ q : Convexity.StdSimplex ℝ (Fin m),
      (fun j ↦ q.weights j) ∈ simplexCoordSet m ∧
        coordToSimplex hm (fun j ↦ q.weights j) = q := fun q ↦ by
    have hq : (fun j ↦ q.weights j) ∈ simplexCoordSet m := by
      rw [simplexCoordSet_def]; exact ⟨q, rfl⟩
    exact ⟨hq, by rw [coordToSimplex_of_mem hm hq]; ext j; simp⟩
  ext y; rw [GameTheory.mem_argmaxOn_iff, bestResponseCoordSet_def, Set.mem_image]
  constructor
  · rintro ⟨hy, hmax⟩
    refine ⟨coordToSimplex hm y, mem_bestResponseSimplexSet_iff.mpr fun q' ↦ ?_,
      by rw [coordToSimplex_of_mem hm hy]; ext j; simp⟩
    have hle := hmax (fun j ↦ q'.weights j) (hq_id q').1
    dsimp only [coordNegRate] at hle; rwa [(hq_id q').2, neg_le_neg_iff] at hle
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(hq_id q).1, fun z _ ↦ ?_⟩
    dsimp only [coordNegRate]; rw [(hq_id q).2, neg_le_neg_iff]
    exact mem_bestResponseSimplexSet_iff.mp hq (coordToSimplex hm z)

/-- **Existence of pure Nash equilibria**: for `0 < m`, nonnegative server success rates, and
strictly positive queue arrival rates, the patient queuing game admits a pure Nash equilibrium
`p : StrategyProfile n m`. -/
theorem exists_isPatientRateNash {n m : ℕ} (hm : 0 < m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    ∃ p : StrategyProfile n m, IsPatientRateNash μ lam p := by
  let K : Set (Fin n → Fin m → ℝ) := profileCoordSet n m
  let F : (Fin n → Fin m → ℝ) → Set (Fin n → Fin m → ℝ) := fun x ↦ Set.pi Set.univ fun i : Fin n ↦
    GameTheory.argmaxOn (simplexCoordSet m) (coordNegRate hm μ lam i) x
  have hK_ne : K.Nonempty :=
    ⟨fun _ ↦ (nonempty_simplexCoordSet hm).choose,
      fun _ _ ↦ (nonempty_simplexCoordSet hm).choose_spec⟩
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_simplexCoordSet m
  have hK_conv : Convex ℝ K := convex_pi fun _ _ ↦ convex_simplexCoordSet m
  have hF_sub : ∀ x ∈ K, F x ⊆ K := fun _ _ _ hy i hi ↦ GameTheory.argmaxOn_subset (hy i hi)
  have hF_ne : ∀ x ∈ K, (F x).Nonempty := fun x _ ↦ by
    have hc : ∀ i : Fin n,
        (GameTheory.argmaxOn (simplexCoordSet m) (coordNegRate hm μ lam i) x).Nonempty := fun i ↦ by
      rw [argmaxOn_coordNegRate_eq_bestResponseCoordSet]
      exact nonempty_bestResponseCoordSet hm _ hμ hlam i
    exact ⟨fun i ↦ (hc i).choose, fun i _ ↦ (hc i).choose_spec⟩
  have hF_conv : ∀ x ∈ K, Convex ℝ (F x) := fun x _ ↦ convex_pi fun i _ ↦ by
    rw [argmaxOn_coordNegRate_eq_bestResponseCoordSet]
    exact convex_bestResponseCoordSet _ hμ hlam i
  have hF_closed : GameTheory.HasClosedGraphOn K K F := by
    refine GameTheory.HasClosedGraphOn.pi fun i ↦ GameTheory.hasClosedGraphOn_argmaxOn ?_
    refine (continuous_patientRate_coord hμ hlam i).neg.comp_continuousOn
      (continuousOn_pi.mpr fun l ↦ ?_)
    by_cases hli : l = i
    · subst hli; simp_rw [Function.update_self]
      exact (continuousOn_coordToSimplex hm).comp continuous_snd.continuousOn fun _ hxy ↦ hxy.2
    · simp_rw [Function.update_of_ne hli]
      exact (continuousOn_coordToSimplex hm).comp
        ((continuous_apply l).comp continuous_fst).continuousOn
        fun _ hxy ↦ (mem_profileCoordSet_iff.mp hxy.1) l
  obtain ⟨x, hxK, hxF⟩ :=
    GameTheory.kakutani_fixed_point hK_ne hK_comp hK_conv hF_sub hF_ne hF_conv hF_closed
  let p : StrategyProfile n m := fun l ↦ coordToSimplex hm (x l)
  refine ⟨p, (isPatientRateNash_iff_forall_mem_bestResponseSimplexSet μ lam p).mpr fun i ↦ ?_⟩
  have hxi : x i ∈ bestResponseCoordSet p μ lam i := by
    rw [← argmaxOn_coordNegRate_eq_bestResponseCoordSet]; exact hxF i (Set.mem_univ i)
  rcases (bestResponseCoordSet_def p μ lam i ▸ hxi) with ⟨q, hq, hq_eq⟩
  have hpeq : p i = q := by
    dsimp only [p]; rw [coordToSimplex_of_mem hm ((mem_profileCoordSet_iff.mp hxK) i)]
    ext j; simp [← congrFun hq_eq j]
  rwa [hpeq]

/-- Variant of `exists_isPatientRateNash` covering `n = 0` alongside `0 < m`. -/
theorem exists_isPatientRateNash_of_or {n m : ℕ} (hnm : n = 0 ∨ 0 < m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    ∃ p : StrategyProfile n m, IsPatientRateNash μ lam p := by
  rcases hnm with rfl | hm
  · exact ⟨fun i ↦ Fin.elim0 i, isPatientRateNash_iff.mpr fun i ↦ Fin.elim0 i⟩
  · exact exists_isPatientRateNash hm hμ hlam

/-- Under standing system parameter validity and `0 < m`, the patient queuing game admits a pure
Nash equilibrium. -/
theorem IsValidSystemParams.exists_isPatientRateNash {n m : ℕ} (hm : 0 < m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam) :
    ∃ p : StrategyProfile n m, IsPatientRateNash μ lam p :=
  Papers.arxiv_2011_10205.exists_isPatientRateNash hm hvalid.μ_nonneg hvalid.lam_pos

/-! ### Strategic patience beats myopic server selection on a 2-queue, 2-server instance -/

/-- Arrival rate vector `(0.51, 0.51)` for the two-queue motivating patience instance. -/
noncomputable def ex1Arrival : Fin 2 → ℝ := ![51 / 100, 51 / 100]
theorem ex1Arrival_def : ex1Arrival = ![51 / 100, 51 / 100] := by rfl
@[simp] theorem ex1Arrival_apply (i : Fin 2) : ex1Arrival i = 51 / 100 := by fin_cases i <;> rfl

/-- Server success rate vector `(1, 0.49)` for the two-server motivating patience instance. -/
noncomputable def ex1Service : Fin 2 → ℝ := ![1, 49 / 100]
theorem ex1Service_def : ex1Service = ![1, 49 / 100] := by rfl
@[simp] theorem ex1Service_zero : ex1Service 0 = 1 := by rfl
@[simp] theorem ex1Service_one : ex1Service 1 = 49 / 100 := by rfl

private lemma nonempty_finset_fin2_cases {T : Finset (Fin 2)} (hT : T.Nonempty) :
    T = {0} ∨ T = {1} ∨ T = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ T <;> by_cases h1 : (1 : Fin 2) ∈ T
  · right; right; ext x; fin_cases x <;> simp [h0, h1]
  · left; ext x; fin_cases x <;> simp [h0, h1]
  · right; left; ext x; fin_cases x <;> simp [h0, h1]
  · rcases hT with ⟨x, hx⟩; fin_cases x <;> contradiction

/-- `(ex1Service, ex1Arrival)` satisfies `IsValidSystemParams`. -/
theorem isValidSystemParams_ex1 : IsValidSystemParams ex1Service ex1Arrival := by
  rw [isValidSystemParams_iff]
  refine ⟨fun _ ↦ by simp; norm_num, fun _ _ _ ↦ by simp, fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases j <;> simp; norm_num
  · fin_cases i <;> fin_cases j <;> simp [ex1Service_def] at hij ⊢; norm_num

/-- `(ex1Service, ex1Arrival)` is centrally feasible (`0.51 < 1` and `1.02 < 1.49`). -/
theorem isCentrallyFeasible_ex1 : IsCentrallyFeasible ex1Service ex1Arrival := by
  rw [isCentrallyFeasible_iff]; intro k hk1 hkn
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl <;>
    · rw [arrivalPrefixSum_apply, serverPrefixSum_apply, Finset.sum_filter, Finset.sum_filter,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [ex1Service_def]; norm_num

/-- Myopic strategy profile in which both queues send probability `1` to the top server `0`. -/
noncomputable def ex1MyopicProfile : StrategyProfile 2 2 := fun _ ↦ Convexity.StdSimplex.single 0
theorem ex1MyopicProfile_def :
    ex1MyopicProfile = fun _ : Fin 2 ↦ Convexity.StdSimplex.single 0 := by rfl
@[simp] theorem ex1MyopicProfile_weights (i j : Fin 2) :
    (ex1MyopicProfile i).weights j = if j = 0 then 1 else 0 := by
  fin_cases j <;> simp [ex1MyopicProfile_def]

/-- Under symmetric one-step tie-breaking on server `0` against an opponent committed to server
`0`, sending mass `1` to server `0` achieves expected clearance `1 / 2 > 49 / 100 = ex1Service 1`
and strictly beats every mixed strategy placing positive weight on server `1`. -/
theorem ex1_symmetric_myopic_oneStep_strict (q : Convexity.StdSimplex ℝ (Fin 2))
    (hq : 0 < q.weights 1) :
    q.weights 0 * (ex1Service 0 / 2) + q.weights 1 * ex1Service 1 < ex1Service 0 / 2 := by
  have hsum : q.weights 0 + q.weights 1 = 1 := q.total_fin_two
  simp only [ex1Service_zero, ex1Service_one]; linarith

/-- Under `ex1MyopicProfile`, the total system clearance ratio is `50 / 51 = 100 / 102 < 1`. -/
theorem clearRatio_ex1MyopicProfile_univ :
    clearRatio ex1MyopicProfile ex1Service ex1Arrival ∅ Finset.univ = 50 / 51 := by
  simp [Fin.sum_univ_two]; norm_num

/-- Under `ex1MyopicProfile`, both queues experience positive linear aging at rate `1 / 51`. -/
theorem patientRate_ex1MyopicProfile (i : Fin 2) :
    patientRate ex1MyopicProfile ex1Service ex1Arrival i = 1 / 51 := by
  have h0 : clearRatio ex1MyopicProfile ex1Service ex1Arrival ∅ {0} = 100 / 51 := by
    simp [clearRatio_apply, expectedCleared_apply]
  have h1 : clearRatio ex1MyopicProfile ex1Service ex1Arrival ∅ {1} = 100 / 51 := by
    simp [clearRatio_apply, expectedCleared_apply]
  have huniv := clearRatio_ex1MyopicProfile_univ
  have hmin_univ : IsRatioMinimizer ex1MyopicProfile ex1Service ex1Arrival ∅
      Finset.univ Finset.univ := by
    rw [isRatioMinimizer_iff]; refine ⟨Finset.univ_nonempty, le_rfl, fun T hT _ ↦ ?_⟩
    rcases nonempty_finset_fin2_cases hT with rfl | rfl | rfl <;> linarith
  have hnb : nextBottleneckSet ex1MyopicProfile ex1Service ex1Arrival ∅ Finset.univ =
      Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _)
    (subset_nextBottleneckSet_of_isRatioMinimizer hmin_univ)
  have hnot_ge : ¬ ∀ T : Finset (Fin 2), T.Nonempty → T ⊆ Finset.univ →
      1 ≤ clearRatio ex1MyopicProfile ex1Service ex1Arrival ∅ T :=
    fun hge ↦ by linarith [hge Finset.univ Finset.univ_nonempty le_rfl]
  rw [patientRate_apply, algRate_of_not_forall_one_le _ _ _ ∅ Finset.univ_nonempty hnot_ge,
    hnb, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ i) h), huniv]
  norm_num

/-- Patient mixed strategy `(9 / 10, 1 / 10)` shifting `1 / 10` probability mass to server `1`. -/
noncomputable def ex1DevStrategy : Convexity.StdSimplex ℝ (Fin 2) :=
  Convexity.StdSimplex.duple 0 1 (s := 9 / 10) (t := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num)

theorem ex1DevStrategy_def : ex1DevStrategy = Convexity.StdSimplex.duple 0 1 (s := 9 / 10)
    (t := 1 / 10) (by norm_num) (by norm_num) (by norm_num) := by rfl
@[simp] theorem ex1DevStrategy_weights_zero : ex1DevStrategy.weights 0 = 9 / 10 := by
  simp [ex1DevStrategy_def]
@[simp] theorem ex1DevStrategy_weights_one : ex1DevStrategy.weights 1 = 1 / 10 := by
  simp [ex1DevStrategy_def]

/-- Patient strategy profile obtained when queue `0` unilaterally deviates from `ex1MyopicProfile`
to `ex1DevStrategy = (9 / 10, 1 / 10)` while queue `1` remains on server `0`. -/
noncomputable def ex1PatientProfile : StrategyProfile 2 2 :=
  Function.update ex1MyopicProfile 0 ex1DevStrategy

theorem ex1PatientProfile_def :
    ex1PatientProfile = Function.update ex1MyopicProfile 0 ex1DevStrategy := by rfl

/-- Under `ex1PatientProfile`, every nonempty subset of queues has clearance ratio `> 1`. -/
theorem one_lt_clearRatio_ex1PatientProfile {T : Finset (Fin 2)} (hT : T.Nonempty) :
    1 < clearRatio ex1PatientProfile ex1Service ex1Arrival ∅ T := by
  rcases nonempty_finset_fin2_cases hT with rfl | rfl | rfl
  · simp [ex1PatientProfile_def, Fin.sum_univ_two]; norm_num
  · simp [ex1PatientProfile_def]; norm_num
  · simp [ex1PatientProfile_def, Fin.sum_univ_two]; norm_num

/-- Under `ex1PatientProfile`, both queues achieve zero long-run aging rate (`patientRate = 0`). -/
theorem patientRate_ex1PatientProfile (i : Fin 2) :
    patientRate ex1PatientProfile ex1Service ex1Arrival i = 0 := by
  rw [patientRate_apply]
  exact algRate_of_forall_one_le _ _ _ ∅ Finset.univ
    (fun T hT _ ↦ (one_lt_clearRatio_ex1PatientProfile hT).le) i

/-- `ex1MyopicProfile` is NOT a pure Nash equilibrium of the patient queuing game. -/
theorem not_isPatientRateNash_ex1MyopicProfile :
    ¬ IsPatientRateNash ex1Service ex1Arrival ex1MyopicProfile := by
  intro hnash
  have hle := isPatientRateNash_iff.mp hnash 0 ex1DevStrategy
  rw [patientRate_ex1MyopicProfile 0, ← ex1PatientProfile_def,
    patientRate_ex1PatientProfile 0] at hle
  norm_num at hle

/-- `ex1PatientProfile` IS a pure Nash equilibrium of the patient queuing game with zero aging
rate for both queues. -/
theorem isPatientRateNash_ex1PatientProfile :
    IsPatientRateNash ex1Service ex1Arrival ex1PatientProfile := by
  rw [isPatientRateNash_iff]; intro i _
  rw [patientRate_ex1PatientProfile i]; exact patientRate_nonneg _ _ _ i

end Papers.arxiv_2011_10205
