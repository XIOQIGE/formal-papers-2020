module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Bassilakis, Andrew Drucker, Mika Göös,
   Lunjia Hu, Weiyun Ma, and Li-Yang Tan, "The Power of Many Samples in Query Complexity",
   lipics-icalp-2020-9, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.9. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2020_9.Defs
public import Mathlib.Data.Set.Card
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query Algorithms as Likelihood Boosters (Section 2 & Section 3)

This module formalizes partial assignments along decision tree paths, probability masses of
consistent input sets, likelihood ratios, and the three likelihood booster notions of Section 3:

- **Definition 3.1** (`IsLikelihoodBooster`): single-sample `(δ, M)`-likelihood boosters.
- **Definition 3.2** (`IsOverallLikelihoodBooster`): multi-sample `(δ, M)`-overall likelihood
  boosters.
- **Definition 3.3** (`IsUniformLikelihoodBooster`): multi-sample `(δ, ε, M)`-uniform likelihood
  boosters.
- **Lemma 3.4** (`lemma_3_4_distinguisher_of_likelihoodBooster`): every `(δ, M)`-likelihood
  booster yields a same-depth distinguishing tree with completeness `≥ 1 - δ` and soundness
  `≤ 1 / M`.
- **Lemma 3.5** (`lemma_3_5_likelihoodBooster_of_distinguisher`): every distinguishing tree with
  type-I error `≤ δ₀` and type-II error `≤ δ₁` is a `(M * δ₀ + δ₁, M)`-likelihood booster.
- **Corollary 3.6** (`corollary_3_6_overallLikelihoodBooster_of_distinguisher`): multi-sample
  specialization of Lemma 3.5.
- **Lemma 3.7** (`lemma_3_7_likelihoodBooster_of_uniform`): every `(δ, ε, M)`-uniform likelihood
  booster on `k` samples induces a `(δ + ε + 1 / C, M)`-likelihood booster on a single sample of
  depth `≤ C * depth(T) / k`.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.lipics_icalp_2020_9

/-! ## Helper for Outer Measure to Finite Sum -/

/-- Express the real outer-measure probability of a predicate on a finite type as a finite sum. -/
theorem toOuterMeasure_toReal_eq_sum {α : Type*} [Fintype α] (d : PMF α) (P : α → Prop)
    [DecidablePred P] :
    (d.toOuterMeasure {x : α | P x}).toReal = ∑ x : α, if P x then (d x).toReal else 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ => by
      by_cases hx : P x <;> simp [Set.indicator, hx, PMF.apply_ne_top]]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : P x <;> simp [Set.indicator, hx]

/-- Indicator-product variant of `toOuterMeasure_toReal_eq_sum`. -/
theorem toOuterMeasure_toReal_eq_sum_mul {α : Type*} [Fintype α] (d : PMF α) (P : α → Prop)
    [DecidablePred P] :
    (d.toOuterMeasure {x : α | P x}).toReal =
      ∑ x : α, (d x).toReal * if P x then 1 else 0 := by
  rw [toOuterMeasure_toReal_eq_sum]
  refine Finset.sum_congr rfl fun x _ => by by_cases hx : P x <;> simp [hx]

/-! ## Partial Assignments, Consistent Input Sets, and Leaf Masses -/

/-- A partial assignment recording queried coordinate values in `A`. -/
abbrev PartialAssign (ι A : Type*) : Type _ := ι → Option A

namespace PartialAssign

variable {ι A : Type*}

/-- The empty partial assignment (no coordinates queried). -/
@[expose] def empty : PartialAssign ι A := fun _ => none

/-- Input `x` agrees with partial assignment `ρ` on every assigned coordinate. -/
@[expose] def Agrees (ρ : PartialAssign ι A) (x : ι → A) : Prop :=
  ∀ i s, ρ i = some s → x i = s

@[simp] theorem agrees_empty (x : ι → A) : (empty : PartialAssign ι A).Agrees x :=
  fun _ _ h => nomatch h

/-- Updating a partial assignment at `i` with `some s` requires `x i = s` and agreement elsewhere.
-/
theorem agrees_update_iff [DecidableEq ι] (ρ : PartialAssign ι A) (i : ι) (s : A)
    (x : ι → A) :
    Agrees (Function.update ρ i (some s)) x ↔
      x i = s ∧ ∀ j t, j ≠ i → ρ j = some t → x j = t := by
  constructor
  · intro h
    refine ⟨h i s (by simp), fun j t hji hj => h j t (by simp [hji, hj])⟩
  · rintro ⟨hxi, hrest⟩ j t hj
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, Option.some.injEq] at hj
      exact hj ▸ hxi
    · simp only [Function.update_of_ne hji] at hj
      exact hrest j t hji hj

/-- When `ρ i = none`, `Function.update ρ i (some s)` agrees with `x` iff `ρ` agrees with `x`
and `x i = s`. -/
theorem agrees_update_of_none [DecidableEq ι] {ρ : PartialAssign ι A} {i : ι}
    (hnone : ρ i = none) (s : A) (x : ι → A) :
    Agrees (Function.update ρ i (some s)) x ↔ ρ.Agrees x ∧ x i = s := by
  rw [agrees_update_iff]
  constructor
  · rintro ⟨hxi, hrest⟩
    refine ⟨fun j t hj => ?_, hxi⟩
    by_cases hji : j = i
    · subst hji; rw [hnone] at hj; exact nomatch hj
    · exact hrest j t hji hj
  · rintro ⟨hx, hxi⟩
    exact ⟨hxi, fun j t _ hj => hx j t hj⟩

/-- Probability mass `d(ρ) = ∑_{x agrees with ρ} d(x)` of the inputs consistent with `ρ`. -/
@[expose] noncomputable def mass (d : PMF (ι → A)) (ρ : PartialAssign ι A) : ℝ :=
  (d.toOuterMeasure {x : ι → A | ρ.Agrees x}).toReal

/-- Sum formula for `PartialAssign.mass` on finite domains. -/
theorem mass_eq_sum [Fintype ι] [DecidableEq ι] [Fintype A] (d : PMF (ι → A))
    (ρ : PartialAssign ι A) [DecidablePred fun x => ρ.Agrees x] :
    mass d ρ = ∑ x : ι → A, if ρ.Agrees x then (d x).toReal else 0 :=
  toOuterMeasure_toReal_eq_sum d (fun x => ρ.Agrees x)

theorem mass_nonneg (d : PMF (ι → A)) (ρ : PartialAssign ι A) :
    0 ≤ mass d ρ :=
  ENNReal.toReal_nonneg

theorem mass_le_one (d : PMF (ι → A)) (ρ : PartialAssign ι A) : mass d ρ ≤ 1 := by
  unfold mass
  have h1 : d.toOuterMeasure {x : ι → A | ρ.Agrees x} ≤ 1 := by
    calc d.toOuterMeasure {x : ι → A | ρ.Agrees x}
        ≤ d.toOuterMeasure Set.univ := d.toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := by simp [PMF.toOuterMeasure_apply, d.tsum_coe]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)

@[simp] theorem mass_empty (d : PMF (ι → A)) :
    mass d (empty : PartialAssign ι A) = 1 := by
  unfold mass
  have huniv : {x : ι → A | (empty : PartialAssign ι A).Agrees x} = Set.univ := by
    ext x; simp
  rw [huniv, PMF.toOuterMeasure_apply]
  simp [d.tsum_coe]

/-- Splitting `mass d ρ` across all outcomes `s : A` at an unassigned coordinate `i`. -/
theorem sum_mass_update [Finite ι] [DecidableEq ι] [Fintype A]
    (d : PMF (ι → A)) (ρ : PartialAssign ι A) (i : ι) (hnone : ρ i = none) :
    ∑ s : A, mass d (Function.update ρ i (some s)) = mass d ρ := by
  classical
  have := Fintype.ofFinite ι
  simp_rw [mass_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (x i)]
  · simp [agrees_update_of_none hnone]
  · intro s _ hs
    exact ite_eq_right fun h => absurd ((agrees_update_of_none hnone s x).mp h).2.symm hs
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For a product partial assignment on `Fin k × Fin n`, mass under `sampleProd d k` factors as
the product of per-sample masses. -/
theorem mass_sampleProd {n k : ℕ} [Fintype A] (d : PMF (Fin n → A))
    (ρ : PartialAssign (Fin k × Fin n) A) :
    mass (sampleProd d k) ρ = ∏ j : Fin k, mass d (fun i => ρ (j, i)) := by
  classical
  simp_rw [mass_eq_sum, sampleProd_apply_toReal]
  let e : (Fin k × Fin n → A) ≃ (Fin k → Fin n → A) := Equiv.curry (Fin k) (Fin n) A
  rw [← Equiv.sum_comp e.symm, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hag : ρ.Agrees (e.symm y) ↔ ∀ j : Fin k, Agrees (fun i => ρ (j, i)) (y j) := by
    constructor
    · intro h j i s hs; exact h (j, i) s hs
    · intro h ⟨j, i⟩ s hs; exact h j i s hs
  by_cases hy : ∀ j : Fin k, Agrees (fun i => ρ (j, i)) (y j)
  · simp only [hag.mpr hy, ↓reduceIte]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [hy j, ↓reduceIte]
    rfl
  · rw [ite_eq_right (mt hag.mp hy)]
    push Not at hy
    obtain ⟨j, hj⟩ := hy
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

end PartialAssign

/-! ## Tree Leaf Partial Assignments and Likelihood Ratios -/

namespace AlphabetDecisionTree

variable {ι A β : Type*}

/-- The partial assignment accumulated from starting state `ρ` along the path taken by `x` in `t`.
-/
@[expose] def leafAssignFrom [DecidableEq ι] :
    AlphabetDecisionTree ι A β → PartialAssign ι A → (ι → A) → PartialAssign ι A
  | leaf _, ρ, _ => ρ
  | node i children, ρ, x =>
      (children (x i)).leafAssignFrom (Function.update ρ i (some (x i))) x

/-- The partial assignment of all queries made by `t` on input `x`. -/
@[expose] def leafAssign [DecidableEq ι] (t : AlphabetDecisionTree ι A β) (x : ι → A) :
    PartialAssign ι A :=
  t.leafAssignFrom PartialAssign.empty x

/-- For a multi-sample tree on `Fin k × Fin n`, the partial assignment of queries made to sample
`j` along input `x`'s path. -/
@[expose] def sampleAssign {n k : ℕ} (t : AlphabetDecisionTree (Fin k × Fin n) A β)
    (x : Fin k × Fin n → A) (j : Fin k) : PartialAssign (Fin n) A :=
  fun i => t.leafAssign x (j, i)

/-- Relabeling leaves of `t` with a predicate `P` depending on the leaf's partial assignment. -/
@[expose] def relabelByAssign [DecidableEq ι] {γ : Type*}
    (P : PartialAssign ι A → γ) :
    AlphabetDecisionTree ι A β → PartialAssign ι A → AlphabetDecisionTree ι A γ
  | leaf _, ρ => leaf (P ρ)
  | node i children, ρ =>
      node i fun s => (children s).relabelByAssign P (Function.update ρ i (some s))

@[simp] theorem eval_relabelByAssign [DecidableEq ι] {γ : Type*}
    (P : PartialAssign ι A → γ) (t : AlphabetDecisionTree ι A β)
    (ρ : PartialAssign ι A) (x : ι → A) :
    (t.relabelByAssign P ρ).eval x = P (t.leafAssignFrom ρ x) := by
  induction t generalizing ρ with
  | leaf _ => rfl
  | node i children ih => exact ih (x i) (Function.update ρ i (some (x i)))

@[simp] theorem depth_relabelByAssign [DecidableEq ι] [Fintype A] {γ : Type*}
    (P : PartialAssign ι A → γ) (t : AlphabetDecisionTree ι A β) (ρ : PartialAssign ι A) :
    (t.relabelByAssign P ρ).depth = t.depth := by
  induction t generalizing ρ with
  | leaf _ => rfl
  | node i children ih =>
    simp only [relabelByAssign, depth_node]
    congr 1; exact Finset.sup_congr rfl fun s _ => ih s _

/-- Number of queries `t` makes to sample `j` on input `x`. -/
@[expose] def sampleQueryCount {n k : ℕ} :
    AlphabetDecisionTree (Fin k × Fin n) A β → Fin k → (Fin k × Fin n → A) → ℕ
  | leaf _, _, _ => 0
  | node (j', i) children, j, x =>
      (if j' = j then 1 else 0) + (children (x (j', i))).sampleQueryCount j x

/-- The total number of queries across all `k` samples on any input is at most `t.depth`. -/
theorem sum_sampleQueryCount_le_depth {n k : ℕ} [Fintype A]
    (t : AlphabetDecisionTree (Fin k × Fin n) A β) (x : Fin k × Fin n → A) :
    ∑ j : Fin k, t.sampleQueryCount j x ≤ t.depth := by
  induction t with
  | leaf _ => simp [sampleQueryCount]
  | node p children ih =>
    rcases p with ⟨j', i⟩
    simp only [sampleQueryCount, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have h1 := ih (x (j', i))
    have h2 := depth_child_add_one_le (j', i) children (x (j', i))
    omega

end AlphabetDecisionTree

/-! ## Likelihood Boosters (Definitions 3.1, 3.2, 3.3) -/

/-- Likelihood ratio condition `LR(ρ) ≥ M`, formulated without division as
`M * d0(ρ) ≤ d1(ρ)` (so `d0(ρ) = 0` corresponds to infinite likelihood ratio). -/
@[expose] def HasLRAtLeast {ι A : Type*}
    (d0 d1 : PMF (ι → A)) (M : ℝ) (ρ : PartialAssign ι A) : Prop :=
  M * PartialAssign.mass d0 ρ ≤ PartialAssign.mass d1 ρ

/-- **Definition 3.1**: `t` is a `(δ, M)`-likelihood booster for `(d0, d1)` if with probability
at least `1 - δ` under `d1`, the reached leaf `ℓ` satisfies `LR(ℓ) ≥ M`. -/
@[expose] def IsLikelihoodBooster {ι A : Type*} [DecidableEq ι]
    {β : Type*} (d0 d1 : PMF (ι → A)) (δ M : ℝ)
    (t : AlphabetDecisionTree ι A β) : Prop :=
  1 - δ ≤ (d1.toOuterMeasure {x : ι → A | HasLRAtLeast d0 d1 M (t.leafAssign x)}).toReal

/-- **Definition 3.2**: `t` is a `(δ, M)`-overall likelihood booster for `(d0^k, d1^k)` if with
probability at least `1 - δ` under `d1^k`, the reached leaf `ℓ` satisfies `OLR(ℓ) ≥ M`. -/
@[expose] def IsOverallLikelihoodBooster {n k : ℕ} {A β : Type*} [Fintype A]
    (d0 d1 : PMF (Fin n → A)) (δ M : ℝ)
    (t : AlphabetDecisionTree (Fin k × Fin n) A β) : Prop :=
  IsLikelihoodBooster (sampleProd d0 k) (sampleProd d1 k) δ M t

/-- **Definition 3.3**: `t` is a `(δ, ε, M)`-uniform likelihood booster for `(d0^k, d1^k)` if
with probability at least `1 - δ` under `d1^k`, the reached leaf `ℓ = ℓ₁ × ⋯ × ℓ_k` has at least
`(1 - ε) k` coordinates `j` satisfying `LR(ℓ_j) ≥ M`. -/
@[expose] def IsUniformLikelihoodBooster {n k : ℕ} {A β : Type*} [Fintype A]
    (d0 d1 : PMF (Fin n → A)) (δ ε M : ℝ)
    (t : AlphabetDecisionTree (Fin k × Fin n) A β) : Prop :=
  1 - δ ≤ ((sampleProd d1 k).toOuterMeasure
    {x : Fin k × Fin n → A |
      (1 - ε) * (k : ℝ) ≤
        (Set.ncard {j : Fin k | HasLRAtLeast d0 d1 M (t.sampleAssign x j)} : ℝ)}).toReal

/-! ## Equivalence Between Boosters and Distinguishers (Lemmas 3.4, 3.5, Corollary 3.6) -/

/-- Tree-induction mass comparison: if every leaf assignment satisfying `P` obeys
`μ(ρ) ≤ c * ν(ρ)`, then the total `μ`-mass of inputs reaching `P`-leaves is at most `c` times
their total `ν`-mass. -/
theorem sum_le_of_leaf_bound {ι A β : Type*} [Finite ι] [DecidableEq ι] [Finite A]
    (μ ν : PMF (ι → A)) (c : ℝ) (P : PartialAssign ι A → Prop)
    (hP : ∀ ρ, P ρ → PartialAssign.mass μ ρ ≤ c * PartialAssign.mass ν ρ)
    (t : AlphabetDecisionTree ι A β) (ρ : PartialAssign ι A) :
    (μ.toOuterMeasure {x : ι → A | ρ.Agrees x ∧ P (t.leafAssignFrom ρ x)}).toReal ≤
      c * (ν.toOuterMeasure {x : ι → A | ρ.Agrees x ∧ P (t.leafAssignFrom ρ x)}).toReal := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite A
  simp_rw [toOuterMeasure_toReal_eq_sum]
  induction t generalizing ρ with
  | leaf _ =>
    simp only [AlphabetDecisionTree.leafAssignFrom]
    by_cases hρ : P ρ
    · have hle := hP ρ hρ
      rw [PartialAssign.mass_eq_sum, PartialAssign.mass_eq_sum] at hle
      simpa [hρ] using hle
    · simp [hρ]
  | node i children ih =>
    cases hρi : ρ i with
    | some s₀ =>
      have hupd : Function.update ρ i (some s₀) = ρ := Function.update_eq_self_iff.mpr hρi.symm
      have hcongr (d : PMF (ι → A)) :
          (∑ x : ι → A, if ρ.Agrees x ∧
              P ((AlphabetDecisionTree.node i children).leafAssignFrom ρ x)
            then (d x).toReal else 0) =
          ∑ x : ι → A, if ρ.Agrees x ∧ P ((children s₀).leafAssignFrom ρ x)
            then (d x).toReal else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : ρ.Agrees x
        · have hxi : x i = s₀ := hx i s₀ hρi
          simp [AlphabetDecisionTree.leafAssignFrom, hx, hxi, hupd]
        · simp [hx]
      rw [hcongr μ, hcongr ν]
      exact ih s₀ ρ
    | none =>
      have hsplit (d : PMF (ι → A)) :
          (∑ x : ι → A, if ρ.Agrees x ∧
              P ((AlphabetDecisionTree.node i children).leafAssignFrom ρ x)
            then (d x).toReal else 0) =
          ∑ s : A, ∑ x : ι → A,
            if PartialAssign.Agrees (Function.update ρ i (some s)) x ∧
                P ((children s).leafAssignFrom (Function.update ρ i (some s)) x)
            then (d x).toReal else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (x i)]
        · simp only [PartialAssign.agrees_update_of_none hρi, AlphabetDecisionTree.leafAssignFrom,
            and_true]
          exact if_congr Iff.rfl rfl rfl
        · intro s _ hs
          exact ite_eq_right fun h =>
            absurd ((PartialAssign.agrees_update_of_none hρi s x).mp h.1).2.symm hs
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsplit μ, hsplit ν, Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => ih s (Function.update ρ i (some s))

/-- **Lemma 3.4**: Suppose `t` is a `(δ, M)`-likelihood booster for `(d0, d1)` with `M > 0`.
Relabeling each leaf `ℓ` of `t` to accept iff `LR(ℓ) ≥ M` produces a same-depth tree `t'` that:
1. (Completeness) accepts `x ∼ d1` with probability at least `1 - δ`;
2. (Soundness) accepts `x ∼ d0` with probability at most `1 / M`. -/
theorem lemma_3_4_distinguisher_of_likelihoodBooster {ι A β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype A]
    {d0 d1 : PMF (ι → A)} {δ M : ℝ} (hM : 0 < M)
    {t : AlphabetDecisionTree ι A β} (ht : IsLikelihoodBooster d0 d1 δ M t) :
    ∃ t' : AlphabetDecisionTree ι A Bool,
      t'.depth = t.depth ∧ 1 - δ ≤ acceptProb t' d1 ∧ acceptProb t' d0 ≤ 1 / M := by
  classical
  let t' : AlphabetDecisionTree ι A Bool :=
    t.relabelByAssign (fun ρ => decide (HasLRAtLeast d0 d1 M ρ)) PartialAssign.empty
  refine ⟨t', by simp [t'], ?_, ?_⟩
  · unfold IsLikelihoodBooster at ht
    rw [toOuterMeasure_toReal_eq_sum_mul] at ht
    refine ht.trans_eq (Finset.sum_congr rfl fun x _ => ?_)
    by_cases h : HasLRAtLeast d0 d1 M (t.leafAssign x) <;>
      simp [t', AlphabetDecisionTree.leafAssign] at h ⊢ <;> simp [h]
  · have hbound := sum_le_of_leaf_bound d0 d1 (1 / M) (HasLRAtLeast d0 d1 M)
      (fun ρ hρ => by
        unfold HasLRAtLeast at hρ
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hM]
        linarith)
      t PartialAssign.empty
    have hacc (d : PMF (ι → A)) :
        acceptProb t' d =
          (d.toOuterMeasure {x : ι → A | PartialAssign.empty.Agrees x ∧
              HasLRAtLeast d0 d1 M (t.leafAssignFrom PartialAssign.empty x)}).toReal := by
      rw [toOuterMeasure_toReal_eq_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : HasLRAtLeast d0 d1 M (t.leafAssignFrom PartialAssign.empty x) <;>
        simp [t', h]
    rw [hacc d0]
    calc (d0.toOuterMeasure {x : ι → A | PartialAssign.empty.Agrees x ∧
            HasLRAtLeast d0 d1 M (t.leafAssignFrom PartialAssign.empty x)}).toReal
        ≤ (1 / M) * acceptProb t' d1 := by rwa [← hacc d1] at hbound
      _ ≤ (1 / M) * 1 := mul_le_mul_of_nonneg_left (acceptProb_le_one t' d1) (by positivity)
      _ = 1 / M := mul_one _

/-- Tree-induction bound for Lemma 3.5: total `d1`-mass of leaves with `LR < M` is bounded by
`M * Pr_{d0}[accept] + Pr_{d1}[reject]`. -/
private theorem sum_low_lr_le {ι A : Type*} [Finite ι] [DecidableEq ι] [Finite A]
    (d0 d1 : PMF (ι → A)) {M : ℝ} (hM : 0 ≤ M)
    (t : AlphabetDecisionTree ι A Bool) (ρ : PartialAssign ι A) :
    (d1.toOuterMeasure {x : ι → A |
        ρ.Agrees x ∧ ¬ HasLRAtLeast d0 d1 M (t.leafAssignFrom ρ x)}).toReal ≤
      M * (d0.toOuterMeasure {x : ι → A | ρ.Agrees x ∧ t.eval x = true}).toReal +
        (d1.toOuterMeasure {x : ι → A | ρ.Agrees x ∧ t.eval x = false}).toReal := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite A
  simp_rw [toOuterMeasure_toReal_eq_sum]
  induction t generalizing ρ with
  | leaf b =>
    simp only [AlphabetDecisionTree.leafAssignFrom, AlphabetDecisionTree.eval_leaf]
    by_cases hlr : HasLRAtLeast d0 d1 M ρ
    · simp only [hlr, not_true_eq_false, and_false, ↓reduceIte, Finset.sum_const_zero]
      exact add_nonneg
        (mul_nonneg hM (Finset.sum_nonneg fun x _ => by
          by_cases hx : ρ.Agrees x ∧ b = true <;> simp [hx, ENNReal.toReal_nonneg]))
        (Finset.sum_nonneg fun x _ => by
          by_cases hx : ρ.Agrees x ∧ b = false <;> simp [hx, ENNReal.toReal_nonneg])
    · have hlt : PartialAssign.mass d1 ρ < M * PartialAssign.mass d0 ρ := not_le.mp hlr
      rw [PartialAssign.mass_eq_sum, PartialAssign.mass_eq_sum] at hlt
      cases b
      · simp only [hlr, not_false_eq_true, and_true, Bool.false_eq_true, and_false, ↓reduceIte,
          Finset.sum_const_zero, mul_zero, zero_add, le_refl]
      · simp only [hlr, not_false_eq_true, and_true, Bool.true_eq_false, and_false, ↓reduceIte,
          Finset.sum_const_zero, add_zero]
        exact hlt.le
  | node i children ih =>
    cases hρi : ρ i with
    | some s₀ =>
      have hupd : Function.update ρ i (some s₀) = ρ := Function.update_eq_self_iff.mpr hρi.symm
      have h1 : (∑ x : ι → A, if ρ.Agrees x ∧
            ¬ HasLRAtLeast d0 d1 M ((AlphabetDecisionTree.node i children).leafAssignFrom ρ x)
          then (d1 x).toReal else 0) =
          ∑ x : ι → A, if ρ.Agrees x ∧ ¬ HasLRAtLeast d0 d1 M ((children s₀).leafAssignFrom ρ x)
            then (d1 x).toReal else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : ρ.Agrees x
        · simp [AlphabetDecisionTree.leafAssignFrom, hx, hx i s₀ hρi, hupd]
        · simp [hx]
      have h2 (d : PMF (ι → A)) (b : Bool) :
          (∑ x : ι → A, if ρ.Agrees x ∧ (AlphabetDecisionTree.node i children).eval x = b
            then (d x).toReal else 0) =
          ∑ x : ι → A, if ρ.Agrees x ∧ (children s₀).eval x = b then (d x).toReal else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : ρ.Agrees x
        · simp [AlphabetDecisionTree.eval_node, hx, hx i s₀ hρi]
        · simp [hx]
      rw [h1, h2 d0 true, h2 d1 false]
      exact ih s₀ ρ
    | none =>
      have hsplitL :
          (∑ x : ι → A, if ρ.Agrees x ∧
              ¬ HasLRAtLeast d0 d1 M ((AlphabetDecisionTree.node i children).leafAssignFrom ρ x)
            then (d1 x).toReal else 0) =
          ∑ s : A, ∑ x : ι → A,
            if PartialAssign.Agrees (Function.update ρ i (some s)) x ∧
                ¬ HasLRAtLeast d0 d1 M
                  ((children s).leafAssignFrom (Function.update ρ i (some s)) x)
            then (d1 x).toReal else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (x i)]
        · simp only [PartialAssign.agrees_update_of_none hρi, AlphabetDecisionTree.leafAssignFrom,
            and_true]
          exact if_congr Iff.rfl rfl rfl
        · intro s _ hs
          exact ite_eq_right fun h =>
            absurd ((PartialAssign.agrees_update_of_none hρi s x).mp h.1).2.symm hs
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsplitR (d : PMF (ι → A)) (b : Bool) :
          (∑ x : ι → A, if ρ.Agrees x ∧ (AlphabetDecisionTree.node i children).eval x = b
            then (d x).toReal else 0) =
          ∑ s : A, ∑ x : ι → A,
            if PartialAssign.Agrees (Function.update ρ i (some s)) x ∧ (children s).eval x = b
            then (d x).toReal else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (x i)]
        · simp only [PartialAssign.agrees_update_of_none hρi, AlphabetDecisionTree.eval_node,
            and_true]
          exact if_congr Iff.rfl rfl rfl
        · intro s _ hs
          exact ite_eq_right fun h =>
            absurd ((PartialAssign.agrees_update_of_none hρi s x).mp h.1).2.symm hs
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsplitL, hsplitR d0 true, hsplitR d1 false, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun s _ => ih s (Function.update ρ i (some s))

/-- **Lemma 3.5**: If a deterministic decision tree `t` accepts `x ∼ d0` with probability at most
`δ₀` and accepts `x ∼ d1` with probability at least `1 - δ₁`, then `t` is an
`(M * δ₀ + δ₁, M)`-likelihood booster for `(d0, d1)` for any `M > 0`. -/
theorem lemma_3_5_likelihoodBooster_of_distinguisher {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype A]
    {d0 d1 : PMF (ι → A)} {δ₀ δ₁ M : ℝ} (hM : 0 < M)
    {t : AlphabetDecisionTree ι A Bool}
    (h0 : acceptProb t d0 ≤ δ₀) (h1 : 1 - δ₁ ≤ acceptProb t d1) :
    IsLikelihoodBooster d0 d1 (M * δ₀ + δ₁) M t := by
  classical
  have hlow := sum_low_lr_le d0 d1 hM.le t PartialAssign.empty
  simp_rw [toOuterMeasure_toReal_eq_sum] at hlow
  have hacc0 : (∑ x : ι → A, if PartialAssign.empty.Agrees x ∧ t.eval x = true
      then (d0 x).toReal else 0) = acceptProb t d0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  have hrej1 : (∑ x : ι → A, if PartialAssign.empty.Agrees x ∧ t.eval x = false
      then (d1 x).toReal else 0) = 1 - acceptProb t d1 := by
    rw [← rejectProb_eq_one_sub]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  have hpart : (∑ x : ι → A, (d1 x).toReal *
        if HasLRAtLeast d0 d1 M (t.leafAssign x) then 1 else 0) +
      (∑ x : ι → A, if PartialAssign.empty.Agrees x ∧
          ¬ HasLRAtLeast d0 d1 M (t.leafAssignFrom PartialAssign.empty x)
        then (d1 x).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    conv_rhs => rw [← Cslib.Probability.PMF.sum_toReal d1]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [PartialAssign.agrees_empty, true_and, AlphabetDecisionTree.leafAssign]
    by_cases h : HasLRAtLeast d0 d1 M (t.leafAssignFrom PartialAssign.empty x) <;> simp [h]
  rw [hacc0, hrej1] at hlow
  unfold IsLikelihoodBooster
  rw [toOuterMeasure_toReal_eq_sum_mul]
  nlinarith

/-- **Corollary 3.6**: If `t` accepts `x ∼ d0^k` with probability at most `δ₀` and accepts
`x ∼ d1^k` with probability at least `1 - δ₁`, then `t` is an `(M * δ₀ + δ₁, M)`-overall
likelihood booster for `(d0^k, d1^k)` for any `M > 0`. -/
theorem corollary_3_6_overallLikelihoodBooster_of_distinguisher {n k : ℕ} {A : Type*} [Fintype A]
    {d0 d1 : PMF (Fin n → A)} {δ₀ δ₁ M : ℝ} (hM : 0 < M)
    {t : AlphabetDecisionTree (Fin k × Fin n) A Bool}
    (h0 : acceptProb t (sampleProd d0 k) ≤ δ₀)
    (h1 : 1 - δ₁ ≤ acceptProb t (sampleProd d1 k)) :
    IsOverallLikelihoodBooster d0 d1 (M * δ₀ + δ₁) M t :=
  lemma_3_5_likelihoodBooster_of_distinguisher hM h0 h1

/-! ## From Uniform Booster to Single-Sample Booster (Lemma 3.7) -/

/-- Replace sample `j` of a tuple `u : Fin k → Fin n → A` with `x : Fin n → A`, uncurried. -/
@[expose] def replaceSample {n k : ℕ} {A : Type*} (j : Fin k) (u : Fin k → Fin n → A)
    (x : Fin n → A) : Fin k × Fin n → A :=
  fun p => if p.1 = j then x p.2 else u p.1 p.2

/-- Shrink a multi-sample tree `T` to sample `j` by answering all other samples using `u` and
halting early after at most `q` queries to sample `j`. -/
@[expose] def shrinkTruncate {n k : ℕ} {A β : Type*} :
    ℕ → Fin k → (Fin k → Fin n → A) → AlphabetDecisionTree (Fin k × Fin n) A β →
      AlphabetDecisionTree (Fin n) A Unit
  | _, _, _, .leaf _ => .leaf ()
  | q, j, u, .node (j', i) children =>
    if j' = j then
      match q with
      | 0 => .leaf ()
      | q' + 1 => .node i fun s => shrinkTruncate q' j u (children s)
    else
      shrinkTruncate q j u (children (u j' i))

theorem depth_shrinkTruncate_le {n k : ℕ} {A β : Type*} [Fintype A]
    (q : ℕ) (j : Fin k) (u : Fin k → Fin n → A)
    (T : AlphabetDecisionTree (Fin k × Fin n) A β) :
    (shrinkTruncate q j u T).depth ≤ q := by
  induction T generalizing q with
  | leaf _ => simp [shrinkTruncate]
  | node p children ih =>
    rcases p with ⟨j', i⟩
    unfold shrinkTruncate
    split_ifs with hj
    · cases q with
      | zero => simp
      | succ q' =>
        simp only [AlphabetDecisionTree.depth_node]
        exact Nat.add_le_add_right (Finset.sup_le fun s _ => ih s q') 1
    · exact ih (u j' i) q

/-- Whenever `T` makes at most `q` queries to sample `j` on `replaceSample j u x`, shrinking and
truncating does not alter the partial assignment accumulated on sample `j`. -/
theorem leafAssignFrom_shrinkTruncate {n k : ℕ} {A β : Type*}
    (q : ℕ) (j : Fin k) (u : Fin k → Fin n → A) (x : Fin n → A)
    (T : AlphabetDecisionTree (Fin k × Fin n) A β)
    (ρ₀ : PartialAssign (Fin k × Fin n) A)
    (hq : T.sampleQueryCount j (replaceSample j u x) ≤ q) :
    (shrinkTruncate q j u T).leafAssignFrom (fun i => ρ₀ (j, i)) x =
      fun i => T.leafAssignFrom ρ₀ (replaceSample j u x) (j, i) := by
  induction T generalizing q ρ₀ with
  | leaf _ => rfl
  | node p children ih =>
    rcases p with ⟨j', i⟩
    by_cases hj : j' = j
    · subst hj
      simp only [AlphabetDecisionTree.sampleQueryCount, ↓reduceIte, replaceSample] at hq
      cases q with
      | zero => omega
      | succ q' =>
        unfold shrinkTruncate
        simp only [↓reduceIte, AlphabetDecisionTree.leafAssignFrom, replaceSample]
        have hupd : Function.update (fun l : Fin n => ρ₀ (j', l)) i (some (x i)) =
            fun l : Fin n => Function.update ρ₀ (j', i) (some (x i)) (j', l) := by
          funext l
          by_cases hli : l = i
          · subst hli; simp
          · simp [hli]
        rw [hupd]
        exact ih (x i) q' (Function.update ρ₀ (j', i) (some (x i))) (by omega)
    · unfold shrinkTruncate
      simp only [hj, ↓reduceIte, AlphabetDecisionTree.leafAssignFrom, replaceSample]
      have hupd : (fun l : Fin n => ρ₀ (j, l)) =
          fun l : Fin n => Function.update ρ₀ (j', i) (some (u j' i)) (j, l) := by
        funext l
        have hne : (j, l) ≠ (j', i) := fun h => hj (congrArg Prod.fst h).symm
        simp [hne]
      rw [hupd]
      simp only [AlphabetDecisionTree.sampleQueryCount, hj, ↓reduceIte, zero_add,
        replaceSample] at hq
      exact ih (u j' i) q (Function.update ρ₀ (j', i) (some (u j' i))) hq

/-- Replacing sample `j` of an i.i.d. tuple `u ∼ d^k` with an independent draw `x ∼ d` yields
the exact same expectation as drawing a fresh `y ∼ d^k`. -/
theorem sum_replaceSample_eq {n k : ℕ} {A : Type*} [Fintype A]
    (d : PMF (Fin n → A)) (j : Fin k) (F : (Fin k × Fin n → A) → ℝ) :
    (∑ u : Fin k → Fin n → A, (Cslib.Probability.PMF.pi (fun _ : Fin k => d) u).toReal *
        ∑ x : Fin n → A, (d x).toReal * F (replaceSample j u x)) =
      ∑ y : Fin k × Fin n → A, (sampleProd d k y).toReal * F y := by
  classical
  let e : (Fin k × Fin n → A) ≃ (Fin k → Fin n → A) := Equiv.curry (Fin k) (Fin n) A
  have h1 : (∑ y : Fin k × Fin n → A, (sampleProd d k y).toReal * F y) =
      ∑ y : Fin k → Fin n → A,
        (Cslib.Probability.PMF.pi (fun _ : Fin k => d) y).toReal * F (e.symm y) := by
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [sampleProd_apply_toReal, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, e]
  rw [h1]
  simp_rw [Finset.mul_sum]
  let swapEquiv : (Fin k → Fin n → A) × (Fin n → A) ≃ (Fin k → Fin n → A) × (Fin n → A) :=
    { toFun := fun p => (Function.update p.1 j p.2, p.1 j)
      invFun := fun p => (Function.update p.1 j p.2, p.1 j)
      left_inv := fun ⟨u, x⟩ => by
        ext q i
        · by_cases hqj : q = j <;> simp [hqj]
        · simp
      right_inv := fun ⟨u, x⟩ => by
        ext q i
        · by_cases hqj : q = j <;> simp [hqj]
        · simp }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp swapEquiv, Fintype.sum_prod_type]
  have hterm (u : Fin k → Fin n → A) (x : Fin n → A) :
      (Cslib.Probability.PMF.pi (fun _ : Fin k => d) (Function.update u j x)).toReal *
        ((d (u j)).toReal * F (replaceSample j (Function.update u j x) (u j))) =
      (Cslib.Probability.PMF.pi (fun _ : Fin k => d) u).toReal * (d x).toReal * F (e.symm u) := by
    have hrep : replaceSample j (Function.update u j x) (u j) = e.symm u := by
      funext ⟨q, i⟩
      by_cases hqj : q = j <;> simp [replaceSample, hqj, e]
    rw [hrep, ← mul_assoc]
    congr 1
    simp only [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun q => (d (Function.update u j x q)).toReal)
        (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun q => (d (u q)).toReal) (Finset.mem_univ j)]
    have hprod : (∏ q ∈ Finset.univ.erase j, (d (Function.update u j x q)).toReal) =
        ∏ q ∈ Finset.univ.erase j, (d (u q)).toReal :=
      Finset.prod_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.mem_erase.mp hq).1]
    rw [Function.update_self, hprod]
    ring
  simp_rw [swapEquiv, Equiv.coe_fn_mk, hterm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hsum_x : (∑ x : Fin n → A,
      (Cslib.Probability.PMF.pi (fun _ : Fin k => d) u).toReal * (d x).toReal * F (e.symm u)) =
      (Cslib.Probability.PMF.pi (fun _ : Fin k => d) u).toReal *
        (∑ x : Fin n → A, (d x).toReal) * F (e.symm u) := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hsum_x, Cslib.Probability.PMF.sum_toReal d, mul_one]

/-- **Lemma 3.7**: For any `(δ, ε, M)`-uniform likelihood booster `T` for `(d0^k, d1^k)` (with
`1 ≤ k`, `0 ≤ ε`) and any `C > 0`, there is a `(δ + ε + 1 / C, M)`-likelihood booster `T'` for
`(d0, d1)` with `depth(T') ≤ C * depth(T) / k`. -/
theorem lemma_3_7_likelihoodBooster_of_uniform {n k : ℕ} {A β : Type*} [Fintype A]
    (hk : 1 ≤ k) {d0 d1 : PMF (Fin n → A)} {δ ε M C : ℝ} (hε : 0 ≤ ε) (hC : 0 < C)
    {T : AlphabetDecisionTree (Fin k × Fin n) A β}
    (hT : IsUniformLikelihoodBooster d0 d1 δ ε M T) :
    ∃ T' : AlphabetDecisionTree (Fin n) A Unit,
      (T'.depth : ℝ) ≤ C * (T.depth : ℝ) / (k : ℝ) ∧
        IsLikelihoodBooster d0 d1 (δ + ε + 1 / C) M T' := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let Q : ℝ := C * (T.depth : ℝ) / (k : ℝ)
  have hQ0 : 0 ≤ Q := by positivity
  let q : ℕ := Nat.floor Q
  have hqQ : (q : ℝ) ≤ Q := Nat.floor_le hQ0
  let pU : PMF (Fin k → Fin n → A) := Cslib.Probability.PMF.pi fun _ : Fin k => d1
  let score (j : Fin k) (u : Fin k → Fin n → A) : ℝ :=
    ∑ x : Fin n → A, (d1 x).toReal *
      if HasLRAtLeast d0 d1 M ((shrinkTruncate q j u T).leafAssign x) then 1 else 0
  have hTsum : 1 - δ ≤ ∑ y : Fin k × Fin n → A, (sampleProd d1 k y).toReal *
      if (1 - ε) * (k : ℝ) ≤ ((Finset.univ.filter fun j : Fin k =>
        HasLRAtLeast d0 d1 M (T.sampleAssign y j)).card : ℝ) then 1 else 0 := by
    unfold IsUniformLikelihoodBooster at hT
    rw [toOuterMeasure_toReal_eq_sum_mul] at hT
    refine hT.trans_eq (Finset.sum_congr rfl fun y _ => ?_)
    have hcard : Set.ncard {j : Fin k | HasLRAtLeast d0 d1 M (T.sampleAssign y j)} =
        (Finset.univ.filter fun j : Fin k => HasLRAtLeast d0 d1 M (T.sampleAssign y j)).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext j
      simp
    simp only [hcard]
  -- Step 1: Lower-bound the average of `score j u` over uniform `j` and `u ∼ d1^k`.
  have havg : 1 - (δ + ε + 1 / C) ≤
      ((1 : ℝ) / k) * ∑ j : Fin k, ∑ u : Fin k → Fin n → A, (pU u).toReal * score j u := by
    have hgood (j : Fin k) (u : Fin k → Fin n → A) (x : Fin n → A) :
        (if HasLRAtLeast d0 d1 M (T.sampleAssign (replaceSample j u x) j) then (1 : ℝ) else 0) -
          (if q < T.sampleQueryCount j (replaceSample j u x) then (1 : ℝ) else 0) ≤
        if HasLRAtLeast d0 d1 M ((shrinkTruncate q j u T).leafAssign x) then 1 else 0 := by
      by_cases hq' : q < T.sampleQueryCount j (replaceSample j u x)
      · simp only [hq', ↓reduceIte]
        split_ifs <;> norm_num
      · have hle : T.sampleQueryCount j (replaceSample j u x) ≤ q := not_lt.mp hq'
        have hass : (shrinkTruncate q j u T).leafAssign x =
            T.sampleAssign (replaceSample j u x) j :=
          leafAssignFrom_shrinkTruncate q j u x T PartialAssign.empty hle
        simp only [hq', ↓reduceIte, hass, sub_zero, le_refl]
    have hstep1 (j : Fin k) :
        (∑ y : Fin k × Fin n → A, (sampleProd d1 k y).toReal *
            ((if HasLRAtLeast d0 d1 M (T.sampleAssign y j) then (1 : ℝ) else 0) -
              (if q < T.sampleQueryCount j y then (1 : ℝ) else 0))) ≤
          ∑ u : Fin k → Fin n → A, (pU u).toReal * score j u := by
      rw [← sum_replaceSample_eq d1 j]
      refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hgood j u x) ENNReal.toReal_nonneg
    -- Bound the uniform-booster success term.
    have htermA : 1 - (δ + ε) ≤
        ((1 : ℝ) / k) * ∑ j : Fin k, ∑ y : Fin k × Fin n → A, (sampleProd d1 k y).toReal *
          if HasLRAtLeast d0 d1 M (T.sampleAssign y j) then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      have hpoint (y : Fin k × Fin n → A) :
          (if (1 - ε) * (k : ℝ) ≤ ((Finset.univ.filter fun j : Fin k =>
              HasLRAtLeast d0 d1 M (T.sampleAssign y j)).card : ℝ) then (1 : ℝ) else 0) - ε ≤
          ((1 : ℝ) / k) * ∑ j : Fin k,
            if HasLRAtLeast d0 d1 M (T.sampleAssign y j) then (1 : ℝ) else 0 := by
        have hsum_card : (∑ j : Fin k,
            if HasLRAtLeast d0 d1 M (T.sampleAssign y j) then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun j : Fin k =>
              HasLRAtLeast d0 d1 M (T.sampleAssign y j)).card : ℝ) := by
          rw [Finset.sum_boole]
        rw [hsum_card]
        split_ifs with hcard
        · have h1 : (1 - ε) ≤ ((1 : ℝ) / k) * ((Finset.univ.filter fun j : Fin k =>
              HasLRAtLeast d0 d1 M (T.sampleAssign y j)).card : ℝ) := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hkR]
            exact hcard
          exact h1
        · have hnn : 0 ≤ ((1 : ℝ) / k) * ((Finset.univ.filter fun j : Fin k =>
              HasLRAtLeast d0 d1 M (T.sampleAssign y j)).card : ℝ) := by positivity
          linarith
      calc 1 - (δ + ε) = (1 - δ) - ε := by ring
        _ ≤ (∑ y : Fin k × Fin n → A, (sampleProd d1 k y).toReal *
              if (1 - ε) * (k : ℝ) ≤ ((Finset.univ.filter fun j : Fin k =>
                HasLRAtLeast d0 d1 M (T.sampleAssign y j)).card : ℝ) then 1 else 0) - ε := by
            linarith [hTsum]
        _ = ∑ y : Fin k × Fin n → A, (sampleProd d1 k y).toReal *
              ((if (1 - ε) * (k : ℝ) ≤ ((Finset.univ.filter fun j : Fin k =>
                HasLRAtLeast d0 d1 M (T.sampleAssign y j)).card : ℝ) then 1 else 0) - ε) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
              Cslib.Probability.PMF.sum_toReal, one_mul]
        _ ≤ ∑ y : Fin k × Fin n → A, (sampleProd d1 k y).toReal *
              (((1 : ℝ) / k) * ∑ j : Fin k,
                if HasLRAtLeast d0 d1 M (T.sampleAssign y j) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hpoint y) ENNReal.toReal_nonneg
        _ = ∑ y : Fin k × Fin n → A, ((1 : ℝ) / k) *
              ∑ j : Fin k, (sampleProd d1 k y).toReal *
                if HasLRAtLeast d0 d1 M (T.sampleAssign y j) then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum]; ring
    -- Bound the early-halting Markov term.
    have htermB :
        ((1 : ℝ) / k) * ∑ j : Fin k, ∑ y : Fin k × Fin n → A, (sampleProd d1 k y).toReal *
          (if q < T.sampleQueryCount j y then (1 : ℝ) else 0) ≤ 1 / C := by
      rw [Finset.sum_comm]
      have hpoint (y : Fin k × Fin n → A) :
          (∑ j : Fin k, if q < T.sampleQueryCount j y then (1 : ℝ) else 0) ≤ (k : ℝ) / C := by
        rcases Nat.eq_zero_or_pos T.depth with hd0 | hdpos
        · have hzero : ∀ j : Fin k, T.sampleQueryCount j y = 0 := fun j => by
            have hle := T.sum_sampleQueryCount_le_depth y
            rw [hd0] at hle
            have := Finset.single_le_sum (f := fun j => T.sampleQueryCount j y)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega
          have : ∑ j : Fin k, (if q < T.sampleQueryCount j y then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [hzero j]
          rw [this]
          positivity
        · have hQpos : 0 < Q := by
            dsimp [Q]; positivity
          have hmarkov (j : Fin k) :
              (if q < T.sampleQueryCount j y then (1 : ℝ) else 0) ≤
                (T.sampleQueryCount j y : ℝ) / Q := by
            split_ifs with hlt
            · have hlt' : Q < (T.sampleQueryCount j y : ℝ) := by
                have hfloor := Nat.lt_floor_add_one Q
                have hsucc : (q + 1 : ℕ) ≤ T.sampleQueryCount j y := hlt
                have hcast : ((q : ℝ) + 1) ≤ (T.sampleQueryCount j y : ℝ) := by
                  exact_mod_cast hsucc
                linarith
              rw [le_div_iff₀ hQpos]; linarith
            · positivity
          calc ∑ j : Fin k, (if q < T.sampleQueryCount j y then (1 : ℝ) else 0)
              ≤ ∑ j : Fin k, (T.sampleQueryCount j y : ℝ) / Q :=
                Finset.sum_le_sum fun j _ => hmarkov j
            _ = (∑ j : Fin k, (T.sampleQueryCount j y : ℝ)) / Q := (Finset.sum_div _ _ _).symm
            _ ≤ (T.depth : ℝ) / Q := by
                apply div_le_div_of_nonneg_right _ hQpos.le
                exact_mod_cast T.sum_sampleQueryCount_le_depth y
            _ = (k : ℝ) / C := by
                dsimp [Q]
                have hTd : (T.depth : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
                field_simp
      calc ((1 : ℝ) / k) * ∑ y : Fin k × Fin n → A, ∑ j : Fin k, (sampleProd d1 k y).toReal *
              (if q < T.sampleQueryCount j y then (1 : ℝ) else 0)
          = ((1 : ℝ) / k) * ∑ y : Fin k × Fin n → A, (sampleProd d1 k y).toReal *
              ∑ j : Fin k, (if q < T.sampleQueryCount j y then (1 : ℝ) else 0) := by
            congr 1; exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ((1 : ℝ) / k) * ∑ y : Fin k × Fin n → A,
              (sampleProd d1 k y).toReal * ((k : ℝ) / C) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hpoint y) ENNReal.toReal_nonneg
        _ = 1 / C := by
            rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
            field_simp
    have hcomb :
        ((1 : ℝ) / k) * ∑ j : Fin k, ∑ y : Fin k × Fin n → A, (sampleProd d1 k y).toReal *
            ((if HasLRAtLeast d0 d1 M (T.sampleAssign y j) then (1 : ℝ) else 0) -
              (if q < T.sampleQueryCount j y then (1 : ℝ) else 0)) ≤
          ((1 : ℝ) / k) * ∑ j : Fin k, ∑ u : Fin k → Fin n → A, (pU u).toReal * score j u :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hstep1 j) (by positivity)
    have hsplit_sub :
        ((1 : ℝ) / k) * ∑ j : Fin k, ∑ y : Fin k × Fin n → A, (sampleProd d1 k y).toReal *
            ((if HasLRAtLeast d0 d1 M (T.sampleAssign y j) then (1 : ℝ) else 0) -
              (if q < T.sampleQueryCount j y then (1 : ℝ) else 0)) =
        (((1 : ℝ) / k) * ∑ j : Fin k, ∑ y : Fin k × Fin n → A, (sampleProd d1 k y).toReal *
            if HasLRAtLeast d0 d1 M (T.sampleAssign y j) then (1 : ℝ) else 0) -
        (((1 : ℝ) / k) * ∑ j : Fin k, ∑ y : Fin k × Fin n → A, (sampleProd d1 k y).toReal *
            if q < T.sampleQueryCount j y then (1 : ℝ) else 0) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
    rw [hsplit_sub] at hcomb
    linarith
  -- Step 2: Derandomize by picking `(j₀, u₀)` attaining at least the average score.
  have hex : ∃ (j₀ : Fin k) (u₀ : Fin k → Fin n → A), 1 - (δ + ε + 1 / C) ≤ score j₀ u₀ := by
    by_contra hnone
    push Not at hnone
    have hlt_u (j : Fin k) :
        (∑ u : Fin k → Fin n → A, (pU u).toReal * score j u) < 1 - (δ + ε + 1 / C) := by
      obtain ⟨u₀, hu₀⟩ := pU.support_nonempty
      have hpos : 0 < (pU u₀).toReal :=
        ENNReal.toReal_pos ((pU.mem_support_iff u₀).mp hu₀) (pU.apply_ne_top u₀)
      have hstrict : ∑ u : Fin k → Fin n → A, (pU u).toReal * score j u <
          ∑ u : Fin k → Fin n → A, (pU u).toReal * (1 - (δ + ε + 1 / C)) :=
        Finset.sum_lt_sum (fun u _ => mul_le_mul_of_nonneg_left (hnone j u).le
          ENNReal.toReal_nonneg)
          ⟨u₀, Finset.mem_univ u₀, mul_lt_mul_of_pos_left (hnone j u₀) hpos⟩
      simpa [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal] using hstrict
    have hlt_sum : ∑ j : Fin k, ∑ u : Fin k → Fin n → A, (pU u).toReal * score j u <
        ∑ _j : Fin k, (1 - (δ + ε + 1 / C)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun j _ => hlt_u j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt_sum
    have hlt_avg : ((1 : ℝ) / k) * ∑ j : Fin k, ∑ u : Fin k → Fin n → A,
        (pU u).toReal * score j u < 1 - (δ + ε + 1 / C) := by
      calc ((1 : ℝ) / k) * ∑ j : Fin k, ∑ u : Fin k → Fin n → A, (pU u).toReal * score j u
          < ((1 : ℝ) / k) * ((k : ℝ) * (1 - (δ + ε + 1 / C))) :=
            mul_lt_mul_of_pos_left hlt_sum (by positivity)
        _ = 1 - (δ + ε + 1 / C) := by field_simp
    linarith
  obtain ⟨j₀, u₀, hscore⟩ := hex
  refine ⟨shrinkTruncate q j₀ u₀ T, ?_, ?_⟩
  · exact (Nat.cast_le.mpr (depth_shrinkTruncate_le q j₀ u₀ T)).trans hqQ
  · unfold IsLikelihoodBooster
    rw [toOuterMeasure_toReal_eq_sum_mul]
    exact hscore

/-! ## Public Characterization Lemmas -/

/-- `PartialAssign.empty` assigns `none` to every coordinate. -/
theorem PartialAssign.empty_apply {ι A : Type*} (i : ι) :
    (PartialAssign.empty : PartialAssign ι A) i = none := rfl

/-- Agreement with a partial assignment written coordinatewise. -/
theorem PartialAssign.agrees_iff {ι A : Type*} (ρ : PartialAssign ι A) (x : ι → A) :
    ρ.Agrees x ↔ ∀ i a, ρ i = some a → x i = a := Iff.rfl

/-- Leaf assignment from a leaf returns the current partial assignment. -/
theorem AlphabetDecisionTree.leafAssignFrom_leaf {ι A β : Type*} [DecidableEq ι] (b : β)
    (ρ : PartialAssign ι A) (x : ι → A) :
    (AlphabetDecisionTree.leaf b : AlphabetDecisionTree ι A β).leafAssignFrom ρ x = ρ := rfl

/-- Leaf assignment from an internal node updates the queried coordinate and recurses. -/
theorem AlphabetDecisionTree.leafAssignFrom_node {ι A β : Type*} [DecidableEq ι] (i : ι)
    (ch : A → AlphabetDecisionTree ι A β) (ρ : PartialAssign ι A) (x : ι → A) :
    (AlphabetDecisionTree.node i ch).leafAssignFrom ρ x =
      (ch (x i)).leafAssignFrom (Function.update ρ i (some (x i))) x := rfl

/-- `leafAssign` starts from `PartialAssign.empty`. -/
theorem AlphabetDecisionTree.leafAssign_eq {ι A β : Type*} [DecidableEq ι]
    (t : AlphabetDecisionTree ι A β) (x : ι → A) :
    t.leafAssign x = t.leafAssignFrom PartialAssign.empty x := rfl

/-- Characterization of `HasLRAtLeast`. -/
theorem hasLRAtLeast_iff {ι A : Type*} (d0 d1 : PMF (ι → A)) (M : ℝ) (ρ : PartialAssign ι A) :
    HasLRAtLeast d0 d1 M ρ ↔ M * PartialAssign.mass d0 ρ ≤ PartialAssign.mass d1 ρ := Iff.rfl

/-- Characterization of `IsLikelihoodBooster`. -/
theorem isLikelihoodBooster_iff {ι A : Type*} [DecidableEq ι] {β : Type*}
    (d0 d1 : PMF (ι → A)) (δ M : ℝ) (t : AlphabetDecisionTree ι A β) :
    IsLikelihoodBooster d0 d1 δ M t ↔
      1 - δ ≤ (d1.toOuterMeasure {x : ι → A | HasLRAtLeast d0 d1 M (t.leafAssign x)}).toReal :=
  Iff.rfl

/-- Characterization of `IsOverallLikelihoodBooster`. -/
theorem isOverallLikelihoodBooster_iff {n k : ℕ} {A β : Type*} [Fintype A]
    (d0 d1 : PMF (Fin n → A)) (δ M : ℝ) (t : AlphabetDecisionTree (Fin k × Fin n) A β) :
    IsOverallLikelihoodBooster d0 d1 δ M t ↔
      IsLikelihoodBooster (sampleProd d0 k) (sampleProd d1 k) δ M t := Iff.rfl

/-- Characterization of `IsUniformLikelihoodBooster`. -/
theorem isUniformLikelihoodBooster_iff {n k : ℕ} {A β : Type*} [Fintype A]
    (d0 d1 : PMF (Fin n → A)) (δ ε M : ℝ) (t : AlphabetDecisionTree (Fin k × Fin n) A β) :
    IsUniformLikelihoodBooster d0 d1 δ ε M t ↔
      1 - δ ≤ ((sampleProd d1 k).toOuterMeasure
        {x : Fin k × Fin n → A |
          (1 - ε) * (k : ℝ) ≤
            (Set.ncard {j : Fin k | HasLRAtLeast d0 d1 M (t.sampleAssign x j)} : ℝ)}).toReal :=
  Iff.rfl

end Papers.lipics_icalp_2020_9
