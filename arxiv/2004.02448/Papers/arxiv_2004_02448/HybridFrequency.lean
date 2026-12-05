module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "A limitation on the KPT
   interpolation", arXiv:2004.02448, https://arxiv.org/abs/2004.02448, DOI:
   https://doi.org/10.23638/lmcs-16(3:9)2020. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.Defs.Basic
public import PaperLib.Computability.Circuit.Defs.Combinators
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Finset.Defs

import PaperLib.Computability.Circuit.Grafting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slice Hardness, Hybrid Distributions, Claim 2, and Coordinate Averaging

Probabilistic and circuit-complexity foundations for Krajíček's limitation on KPT interpolation
(`arXiv:2004.02448`, `limitation-lmcs.tex`): slices `langSlice`, finite probabilities `pmfProb`,
circuit separation `circuitSepProb`, slice/pair hardness (`IsHardSliceDist`,
`IsHardDisjointNPPair`), balance and `condPMF`, hybrid sets `hybridSet`/`hybridUnion`,
`partialHybridPMF`, `hybridPMF`, `prodSliceCondPMF`, single- and multi-step indistinguishability,
Claim 2 (`claim_second_hybrid_bound`), pigeonhole and coordinate averaging
(`exists_fix_prefix_ge_avg`, `exists_fix_suffix_ge_avg`), and an unconditional finite
`(n = 2, c = 1)` witness (`exists_finite_hardSliceDist_witness`), proved under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2004_02448

open BooleanCircuit ProbabilityTheory Computability
open scoped BigOperators ENNReal

/-! ## Slices, PMF Event Probabilities, and Hardness Assumptions -/

/-- The length-`n` slice $U_n = \{x \in \{0,1\}^n \mid x \in U\}$ on `Fin n → Bool`. -/
def langSlice (U : Set (List Bool)) (n : ℕ) : Set (Fin n → Bool) := {x | List.ofFn x ∈ U}
/-- Definitional unfolding of `langSlice`. -/
lemma langSlice_def (U : Set (List Bool)) (n : ℕ) :
    langSlice U n = {x | List.ofFn x ∈ U} := by rfl
/-- Membership characterization for `langSlice`. -/
@[simp, grind =] lemma mem_langSlice_iff {U : Set (List Bool)} {n : ℕ} {x : Fin n → Bool} :
    x ∈ langSlice U n ↔ List.ofFn x ∈ U := by rfl

/-- Disjoint languages have disjoint length-`n` slices. -/
lemma disjoint_langSlice {U V : Set (List Bool)} (n : ℕ) (hUV : Disjoint U V) :
    Disjoint (langSlice U n) (langSlice V n) :=
  Set.disjoint_left.mpr fun _ hxU hxV ↦ Set.disjoint_left.mp hUV hxU hxV

/-- Real-valued event probability $\Pr_{x \sim D}[x \in S]$ on a finite type. -/
noncomputable def pmfProb {α : Type*} [Fintype α] (D : PMF α) (S : Set α) : ℝ :=
  let _ := Classical.propDecidable; ∑ x : α, if x ∈ S then (D x).toReal else 0
/-- Definitional unfolding of `pmfProb`. -/
lemma pmfProb_def {α : Type*} [Fintype α] (D : PMF α) (S : Set α) : pmfProb D S =
    let _ := Classical.propDecidable; ∑ x : α, if x ∈ S then (D x).toReal else 0 := by rfl
/-- Rewrites `pmfProb D S` using any decidable membership predicate on `S`. -/
lemma pmfProb_eq_sum_ite {α : Type*} [Fintype α] (D : PMF α) (S : Set α)
    [DecidablePred (· ∈ S)] : pmfProb D S = ∑ x : α, if x ∈ S then (D x).toReal else 0 := by
  rw [pmfProb_def]; exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]
/-- Every event probability `pmfProb D S` is nonnegative. -/
lemma pmfProb_nonneg {α : Type*} [Fintype α] (D : PMF α) (S : Set α) : 0 ≤ pmfProb D S := by
  rw [pmfProb_def]
  exact Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
/-- Every event probability `pmfProb D S` is at most `1`. -/
lemma pmfProb_le_one {α : Type*} [Fintype α] (D : PMF α) (S : Set α) : pmfProb D S ≤ 1 := by
  rw [pmfProb_def, ← D.isProbDist_toProbDist.sum_eq_one]
  exact Finset.sum_le_sum fun x _ ↦ by
    rw [PMF.toProbDist_apply]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
/-- The probability of `Set.univ` is `1`. -/
@[simp, grind =] lemma pmfProb_univ {α : Type*} [Fintype α] (D : PMF α) :
    pmfProb D Set.univ = 1 := by
  rw [pmfProb_def]; simpa [PMF.toProbDist_apply] using D.isProbDist_toProbDist.sum_eq_one
/-- The probability of `∅` is `0`. -/
@[simp, grind =] lemma pmfProb_empty {α : Type*} [Fintype α] (D : PMF α) : pmfProb D ∅ = 0 := by
  rw [pmfProb_def]; simp
/-- Two events agreeing on `D.support` have equal probabilities under `D`. -/
lemma pmfProb_congr_support {α : Type*} [Fintype α] (D : PMF α) {S T : Set α}
    (hST : ∀ x ∈ D.support, x ∈ S ↔ x ∈ T) : pmfProb D S = pmfProb D T := by
  rw [pmfProb_def, pmfProb_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ D.support
  · split_ifs with h1 h2 h2 <;>
      first | rfl | exact absurd ((hST x hx).mp h1) h2 | exact absurd ((hST x hx).mpr h2) h1
  · simp [show D x = 0 by simpa [PMF.mem_support_iff] using hx]
/-- Monotonicity of `pmfProb` with respect to event membership on `D.support`. -/
lemma pmfProb_mono_of_support {α : Type*} [Fintype α] (D : PMF α) {S T : Set α}
    (hST : ∀ x ∈ D.support, x ∈ S → x ∈ T) : pmfProb D S ≤ pmfProb D T := by
  rw [pmfProb_def, pmfProb_def]; refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ D.support
  · split_ifs with hS hT hT <;>
      first | exact le_rfl | exact absurd (hST x hx hS) hT | exact ENNReal.toReal_nonneg
  · simp [show D x = 0 by simpa [PMF.mem_support_iff] using hx]
/-- Monotonicity of `pmfProb` under set inclusion. -/
lemma pmfProb_mono {α : Type*} [Fintype α] (D : PMF α) {S T : Set α} (hST : S ⊆ T) :
    pmfProb D S ≤ pmfProb D T := pmfProb_mono_of_support D fun _ _ hx ↦ hST hx
/-- Finite additivity of `pmfProb` on disjoint events. -/
lemma pmfProb_disjoint_union {α : Type*} [Fintype α] (D : PMF α) {S T : Set α}
    (hST : Disjoint S T) : pmfProb D (S ∪ T) = pmfProb D S + pmfProb D T := by
  rw [pmfProb_def, pmfProb_def, pmfProb_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T
  · exact absurd hxT (Set.disjoint_left.mp hST hxS)
  all_goals simp [hxS, hxT]
/-- Complementary event probabilities sum to `1`. -/
lemma pmfProb_add_compl {α : Type*} [Fintype α] (D : PMF α) (S : Set α) :
    pmfProb D S + pmfProb D Sᶜ = 1 := by
  rw [← pmfProb_disjoint_union D disjoint_compl_right, Set.union_compl_self, pmfProb_univ]
/-- Probability of the complement event. -/
lemma pmfProb_compl {α : Type*} [Fintype α] (D : PMF α) (S : Set α) :
    pmfProb D Sᶜ = 1 - pmfProb D S := by linarith [pmfProb_add_compl D S]
/-- Probability of set difference `S \ T` in terms of `S` and `S ∩ T`. -/
lemma pmfProb_sdiff_inter {α : Type*} [Fintype α] (D : PMF α) (S T : Set α) :
    pmfProb D (S \ T) = pmfProb D S - pmfProb D (S ∩ T) := by
  have h := pmfProb_disjoint_union D
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2 : Disjoint (S \ T) (S ∩ T))
  rw [Set.sdiff_union_inter] at h; linarith
/-- Probability of set difference `S \ T` when `T ⊆ S`. -/
lemma pmfProb_sdiff {α : Type*} [Fintype α] (D : PMF α) {S T : Set α} (hTS : T ⊆ S) :
    pmfProb D (S \ T) = pmfProb D S - pmfProb D T := by
  rw [pmfProb_sdiff_inter, Set.inter_eq_right.mpr hTS]
/-- Total-variation bound on `|pmfProb D₁ S - pmfProb D₂ S|`. -/
lemma pmfProb_abs_sub_le {α : Type*} [Fintype α] (D₁ D₂ : PMF α) (S : Set α) :
    |pmfProb D₁ S - pmfProb D₂ S| ≤ ∑ x : α, |(D₁ x).toReal - (D₂ x).toReal| := by
  rw [pmfProb_def, pmfProb_def, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x _ ↦ by split_ifs <;> simp [abs_nonneg])
/-- Uniform bound `|pmfProb D₁ S - pmfProb D₂ T| ≤ 1`. -/
lemma abs_pmfProb_sub_le_one {α : Type*} [Fintype α] (D₁ D₂ : PMF α) (S T : Set α) :
    |pmfProb D₁ S - pmfProb D₂ T| ≤ 1 :=
  abs_le.mpr ⟨by linarith [pmfProb_nonneg D₁ S, pmfProb_le_one D₂ T],
    by linarith [pmfProb_le_one D₁ S, pmfProb_nonneg D₂ T]⟩
/-- Symmetric-difference bound on `|pmfProb D S - pmfProb D T|`. -/
lemma abs_pmfProb_sub_events_le {α : Type*} [Fintype α] (D : PMF α) (S T : Set α) :
    |pmfProb D S - pmfProb D T| ≤ pmfProb D (S \ T) + pmfProb D (T \ S) := by
  have h1 := pmfProb_sdiff_inter D S T; have h2 := pmfProb_sdiff_inter D T S
  rw [Set.inter_comm T S] at h2
  exact abs_le.mpr ⟨by linarith [pmfProb_nonneg D (S \ T), pmfProb_nonneg D (T \ S)],
    by linarith [pmfProb_nonneg D (S \ T), pmfProb_nonneg D (T \ S)]⟩
/-- Finite additivity of `pmfProb` over pairwise-disjoint indexed unions. -/
lemma pmfProb_biUnion {α ι : Type*} [Fintype α] (D : PMF α) (s : Finset ι)
    (T : ι → Set α) (hdisj : (s : Set ι).PairwiseDisjoint T) :
    pmfProb D (⋃ i ∈ s, T i) = ∑ i ∈ s, pmfProb D (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hda : Disjoint (T a) (⋃ i ∈ s, T i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (by simp) (by simp [hi]) (ne_of_mem_of_not_mem hi ha).symm
    rw [Finset.set_biUnion_insert, pmfProb_disjoint_union D hda,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))), Finset.sum_insert ha]

/-- Weighted average of probabilities in `[0, 1]` stays in `[0, 1]`. -/
lemma sum_weights_prob_mem_Icc {ι : Type*} (s : Finset ι) (w p : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1) :
    0 ≤ (∑ i ∈ s, w i * p i) ∧ (∑ i ∈ s, w i * p i) ≤ 1 :=
  ⟨Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw0 i hi) (hp0 i hi),
    (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hp1 i hi) (hw0 i hi)).trans
      (by simpa using hw1.le)⟩
/-- Weighted deviation bound for convex combinations. -/
lemma abs_sum_weights_prob_sub_le {ι : Type*} (s : Finset ι) (w p : ι → ℝ) (q ε : ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hpq : ∀ i ∈ s, |p i - q| ≤ ε) :
    |(∑ i ∈ s, w i * p i) - q| ≤ ε := by
  rw [show q = ∑ i ∈ s, w i * q by rw [← Finset.sum_mul, hw1, one_mul], ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans
    (by rw [← Finset.sum_mul, hw1, one_mul]))
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 i hi)]
  exact mul_le_mul_of_nonneg_left (hpq i hi) (hw0 i hi)

/-- Event probability under a Dirac point mass `PMF.pure a` when `a ∈ S`. -/
lemma pmfProb_pure_of_mem {α : Type*} [Fintype α] {a : α} {S : Set α} (ha : a ∈ S) :
    pmfProb (PMF.pure a) S = 1 := by
  classical
  rw [pmfProb_eq_sum_ite, Finset.sum_eq_single a (fun _ _ hx ↦ by simp [PMF.pure_apply, hx])
    (by simp)]; simp [ha]
/-- Event probability under a Dirac point mass `PMF.pure a` when `a ∉ S`. -/
lemma pmfProb_pure_of_not_mem {α : Type*} [Fintype α] {a : α} {S : Set α} (ha : a ∉ S) :
    pmfProb (PMF.pure a) S = 0 := by
  classical
  rw [pmfProb_eq_sum_ite]; exact Finset.sum_eq_zero fun x _ ↦ by
    by_cases hx : x = a <;> [subst hx; skip] <;> simp [PMF.pure_apply, *]
/-- Pushforward event probability under `PMF.map`. -/
lemma pmfProb_map {α β : Type*} [Fintype α] [Fintype β] (D : PMF α) (f : α → β) (S : Set β) :
    pmfProb (D.map f) S = pmfProb D (f ⁻¹' S) := by
  classical
  rw [pmfProb_eq_sum_ite, pmfProb_eq_sum_ite]
  simp_rw [PMF.map_apply, tsum_fintype, show ∀ y : β,
      (∑ x : α, if y = f x then D x else 0).toReal =
      ∑ x : α, if f x = y then (D x).toReal else 0 from fun y ↦ by
    rw [ENNReal.toReal_sum fun x _ ↦ by split_ifs; exacts [D.apply_ne_top x, by simp]]
    exact Finset.sum_congr rfl fun x _ ↦ by
      split_ifs <;> first | rfl | exact absurd ‹_› (Ne.symm ‹_›)]
  rw [show (∑ y : β, if y ∈ S then ∑ x : α, (if f x = y then (D x).toReal else 0) else 0) =
      ∑ y : β, ∑ x : α, if y ∈ S ∧ f x = y then (D x).toReal else 0 from
    Finset.sum_congr rfl fun y _ ↦ by split_ifs with hy <;> simp [hy], Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Finset.sum_eq_single (f x)] <;> simp +contextual [eq_comm]
/-- `0 < pmfProb D S` holds iff `S` intersects `D.support`. -/
lemma pmfProb_pos_iff_exists_mem_support {α : Type*} [Fintype α] (D : PMF α) (S : Set α) :
    0 < pmfProb D S ↔ ∃ x ∈ D.support, x ∈ S := by
  classical
  rw [pmfProb_eq_sum_ite]; refine ⟨fun hpos ↦ ?_, fun ⟨x, hxs, hxS⟩ ↦ ?_⟩
  · by_contra! hn
    have h0 : (∑ x : α, if x ∈ S then (D x).toReal else 0) = 0 := Finset.sum_eq_zero fun x _ ↦ by
      split_ifs with hx
      · simp [show D x = 0 by by_contra h; exact hn x ((PMF.mem_support_iff D x).mpr h) hx]
      · rfl
    linarith
  · exact lt_of_lt_of_le (ENNReal.toReal_pos ((PMF.mem_support_iff D x).mp hxs)
      (D.apply_ne_top x)) (by simpa [hxS] using (Finset.single_le_sum
      (f := fun y ↦ if y ∈ S then (D y).toReal else 0)
      (fun y _ ↦ by split_ifs <;> positivity) (Finset.mem_univ x)))
/-- Product event probability under `prodPMF` factors as the product of marginal probabilities. -/
lemma pmfProb_prodPMF_pi {I : Type*} {Θ : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (Θ i)] (P : ∀ i, PMF (Θ i)) (S : ∀ i, Set (Θ i)) :
    pmfProb (prodPMF P) {w | ∀ i, w i ∈ S i} = ∏ i : I, pmfProb (P i) (S i) := by
  classical
  rw [pmfProb_eq_sum_ite]; simp_rw [pmfProb_eq_sum_ite, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [toReal_prodPMF_apply]; split_ifs with hw
  · exact (Finset.prod_congr rfl fun i _ ↦ by simp [hw i]).symm
  · simp only [Set.mem_ofPred_eq] at hw; push Not at hw; obtain ⟨i₀, hi₀⟩ := hw
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm

/-- Separation event for circuit `C` on length-`n` strings: `C` accepts `U_n` or rejects `V_n`. -/
def circuitSepEvent (U V : Set (List Bool)) (n : ℕ) (C : Circuit (Fin n)) : Set (Fin n → Bool) :=
  {x | (List.ofFn x ∈ U ∧ C.eval x = true) ∨ (List.ofFn x ∈ V ∧ C.eval x = false)}
/-- Definitional unfolding of `circuitSepEvent`. -/
lemma circuitSepEvent_def (U V : Set (List Bool)) (n : ℕ) (C : Circuit (Fin n)) :
    circuitSepEvent U V n C = {x |
      (List.ofFn x ∈ U ∧ C.eval x = true) ∨ (List.ofFn x ∈ V ∧ C.eval x = false)} := by rfl
/-- Membership characterization for `circuitSepEvent`. -/
@[simp, grind =] lemma mem_circuitSepEvent_iff {U V : Set (List Bool)} {n : ℕ}
    {C : Circuit (Fin n)} {x : Fin n → Bool} : x ∈ circuitSepEvent U V n C ↔
      (List.ofFn x ∈ U ∧ C.eval x = true) ∨ (List.ofFn x ∈ V ∧ C.eval x = false) := by rfl
/-- `Circuit.const true` separates exactly `langSlice U n`. -/
@[simp, grind =] lemma circuitSepEvent_const_true (U V : Set (List Bool)) (n : ℕ) :
    circuitSepEvent U V n (.const true) = langSlice U n := by ext x; simp
/-- `Circuit.const false` separates exactly `langSlice V n`. -/
@[simp, grind =] lemma circuitSepEvent_const_false (U V : Set (List Bool)) (n : ℕ) :
    circuitSepEvent U V n (.const false) = langSlice V n := by ext x; simp
/-- Decomposition of `circuitSepEvent` into disjoint `U_n` and `V_n` parts. -/
lemma circuitSepEvent_eq_union (U V : Set (List Bool)) (n : ℕ) (C : Circuit (Fin n)) :
    circuitSepEvent U V n C =
      (langSlice U n ∩ {x | C.eval x = true}) ∪ (langSlice V n ∩ {x | C.eval x = false}) := by
  ext x; simp [circuitSepEvent_def, Set.mem_union, Set.mem_inter_iff]

/-- Probability under `D` that `C` separates `U_n` from `V_n`. -/
noncomputable def circuitSepProb (U V : Set (List Bool)) (n : ℕ) (D : PMF (Fin n → Bool))
    (C : Circuit (Fin n)) : ℝ := pmfProb D (circuitSepEvent U V n C)
/-- Definitional unfolding of `circuitSepProb`. -/
lemma circuitSepProb_def (U V : Set (List Bool)) (n : ℕ) (D : PMF (Fin n → Bool))
    (C : Circuit (Fin n)) :
    circuitSepProb U V n D C = pmfProb D (circuitSepEvent U V n C) := by rfl
/-- `Circuit.const true` has separation probability `pmfProb D (langSlice U n)`. -/
@[simp, grind =] lemma circuitSepProb_const_true (U V : Set (List Bool)) (n : ℕ)
    (D : PMF (Fin n → Bool)) :
    circuitSepProb U V n D (.const true) = pmfProb D (langSlice U n) := by
  rw [circuitSepProb_def, circuitSepEvent_const_true]
/-- `Circuit.const false` has separation probability `pmfProb D (langSlice V n)`. -/
@[simp, grind =] lemma circuitSepProb_const_false (U V : Set (List Bool)) (n : ℕ)
    (D : PMF (Fin n → Bool)) :
    circuitSepProb U V n D (.const false) = pmfProb D (langSlice V n) := by
  rw [circuitSepProb_def, circuitSepEvent_const_false]
/-- Additive decomposition of `circuitSepProb` into `U_n` and `V_n` parts. -/
lemma circuitSepProb_eq_add (U V : Set (List Bool)) (n : ℕ) (D : PMF (Fin n → Bool))
    (C : Circuit (Fin n)) : circuitSepProb U V n D C =
      pmfProb D (langSlice U n ∩ {x | C.eval x = true}) +
        pmfProb D (langSlice V n ∩ {x | C.eval x = false}) := by
  have hdisj : Disjoint (langSlice U n ∩ {x | C.eval x = true})
      (langSlice V n ∩ {x | C.eval x = false}) :=
    Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Bool.false_ne_true (h2.symm.trans h1)
  rw [circuitSepProb_def, circuitSepEvent_eq_union, pmfProb_disjoint_union D hdisj]

/-- Slice hardness at length `n` and parameter `c`. -/
def IsHardSliceDist (U V : Set (List Bool)) (n c : ℕ) (D : PMF (Fin n → Bool)) : Prop :=
  (∀ x ∈ D.support, List.ofFn x ∈ U ∨ List.ofFn x ∈ V) ∧
    ∀ C : Circuit (Fin n), C.size ≤ n ^ c → circuitSepProb U V n D C < 1 / 2 + (n : ℝ)⁻¹ ^ c
/-- Definitional unfolding of `IsHardSliceDist`. -/
lemma isHardSliceDist_def (U V : Set (List Bool)) (n c : ℕ) (D : PMF (Fin n → Bool)) :
    IsHardSliceDist U V n c D =
      ((∀ x ∈ D.support, List.ofFn x ∈ U ∨ List.ofFn x ∈ V) ∧ ∀ C : Circuit (Fin n),
        C.size ≤ n ^ c → circuitSepProb U V n D C < 1 / 2 + (n : ℝ)⁻¹ ^ c) := by rfl
/-- Equivalence characterization of `IsHardSliceDist`. -/
@[simp, grind =] lemma isHardSliceDist_iff {U V : Set (List Bool)} {n c : ℕ}
    {D : PMF (Fin n → Bool)} : IsHardSliceDist U V n c D ↔
      (∀ x ∈ D.support, List.ofFn x ∈ U ∨ List.ofFn x ∈ V) ∧ ∀ C : Circuit (Fin n),
        C.size ≤ n ^ c → circuitSepProb U V n D C < 1 / 2 + (n : ℝ)⁻¹ ^ c := by rfl
/-- Exact support `D.support = langSlice U n ∪ langSlice V n` satisfies `IsHardSliceDist`. -/
lemma IsHardSliceDist.of_support_eq {U V : Set (List Bool)} {n c : ℕ} {D : PMF (Fin n → Bool)}
    (hsupp : D.support = langSlice U n ∪ langSlice V n) (hcirc : ∀ C : Circuit (Fin n),
      C.size ≤ n ^ c → circuitSepProb U V n D C < 1 / 2 + (n : ℝ)⁻¹ ^ c) :
    IsHardSliceDist U V n c D :=
  isHardSliceDist_iff.mpr ⟨fun x hx ↦ by rw [hsupp] at hx; exact hx, hcirc⟩

/-- Hardness assumption for a disjoint NP pair `(U, V)` (`limitation-lmcs.tex`, Theorem 2). -/
def IsHardDisjointNPPair (U V : Set (List Bool)) : Prop :=
  InNP (id : List Bool → List Bool) U ∧ InNP (id : List Bool → List Bool) V ∧ Disjoint U V ∧
    ∀ c : ℕ, 1 ≤ c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ D : PMF (Fin n → Bool), IsHardSliceDist U V n c D
/-- Definitional unfolding of `IsHardDisjointNPPair`. -/
lemma isHardDisjointNPPair_def (U V : Set (List Bool)) :
    IsHardDisjointNPPair U V =
      (InNP (id : List Bool → List Bool) U ∧ InNP (id : List Bool → List Bool) V ∧ Disjoint U V ∧
        ∀ c : ℕ, 1 ≤ c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∃ D : PMF (Fin n → Bool), IsHardSliceDist U V n c D) := by rfl
/-- Equivalence characterization of `IsHardDisjointNPPair`. -/
@[simp, grind =] lemma isHardDisjointNPPair_iff {U V : Set (List Bool)} :
    IsHardDisjointNPPair U V ↔
      InNP (id : List Bool → List Bool) U ∧ InNP (id : List Bool → List Bool) V ∧ Disjoint U V ∧
        ∀ c : ℕ, 1 ≤ c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∃ D : PMF (Fin n → Bool), IsHardSliceDist U V n c D := by rfl

/-! ## Balance Lemma and Conditional Distributions -/

/-- For disjoint `U, V` and `D` supported on `U_n ∪ V_n`, slice probabilities sum to `1`. -/
lemma pmfProb_langSlice_add_eq_one {U V : Set (List Bool)} {n : ℕ} {D : PMF (Fin n → Bool)}
    (hUV : Disjoint U V) (hsupp : ∀ x ∈ D.support, List.ofFn x ∈ U ∨ List.ofFn x ∈ V) :
    pmfProb D (langSlice U n) + pmfProb D (langSlice V n) = 1 := by
  rw [← pmfProb_disjoint_union D (disjoint_langSlice n hUV), pmfProb_congr_support D
    (T := Set.univ) fun x hx ↦ by simpa [mem_langSlice_iff] using hsupp x hx, pmfProb_univ]
/-- Balance lemma: under `IsHardSliceDist`, `U_n` and `V_n` have `D`-mass within `n⁻¹ ^ c` of
`1 / 2`. -/
lemma abs_pmfProb_langSlice_sub_half_lt {U V : Set (List Bool)} {n c : ℕ}
    {D : PMF (Fin n → Bool)} (_hn : 1 ≤ n) (_hc : 1 ≤ c) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) :
    |pmfProb D (langSlice U n) - 1 / 2| < (n : ℝ)⁻¹ ^ c ∧
      |pmfProb D (langSlice V n) - 1 / 2| < (n : ℝ)⁻¹ ^ c := by
  have hsum := pmfProb_langSlice_add_eq_one hUV hD.1
  have hU : pmfProb D (langSlice U n) < 1 / 2 + (n : ℝ)⁻¹ ^ c := by
    simpa [circuitSepProb_const_true] using hD.2 (.const true) (by simp)
  have hV : pmfProb D (langSlice V n) < 1 / 2 + (n : ℝ)⁻¹ ^ c := by
    simpa [circuitSepProb_const_false] using hD.2 (.const false) (by simp)
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
/-- When `2 ≤ n` and `1 ≤ c`, both slices `U_n` and `V_n` carry strictly positive `D`-mass. -/
lemma pmfProb_langSlice_pos_of_two_le {U V : Set (List Bool)} {n c : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 2 ≤ n) (hc : 1 ≤ c) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) :
    0 < pmfProb D (langSlice U n) ∧ 0 < pmfProb D (langSlice V n) := by
  have hbal := abs_pmfProb_langSlice_sub_half_lt (by omega) hc hUV hD
  have hinv : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hn)
  have heps : (n : ℝ)⁻¹ ^ c ≤ 1 / 2 := (pow_le_pow_left₀ (by positivity) hinv c).trans
    (by simpa using pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hc)
  rw [abs_lt, abs_lt] at hbal; exact ⟨by linarith, by linarith⟩

/-- Conditional weights `(D x).toReal / pmfProb D S` on `S` form a probability distribution. -/
lemma isProbDist_condWeights {α : Type*} [Fintype α] (D : PMF α) (S : Set α)
    (hS : 0 < pmfProb D S) :
    IsProbDist (let _ := Classical.propDecidable;
      fun x ↦ if x ∈ S then (D x).toReal / pmfProb D S else 0) :=
  isProbDist_iff.mpr ⟨fun x ↦ by split_ifs <;> [exact div_nonneg ENNReal.toReal_nonneg hS.le;
    exact le_rfl], by rw [show (∑ x : α, let _ := Classical.propDecidable;
      if x ∈ S then (D x).toReal / pmfProb D S else 0) = pmfProb D S / pmfProb D S by
      rw [pmfProb_def, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp, div_self hS.ne']⟩

/-- Conditional PMF restricting `D` to `S` (defaulting to `D` when `pmfProb D S = 0`). -/
noncomputable def condPMF {α : Type*} [Fintype α] (D : PMF α) (S : Set α) : PMF α :=
  if hS : 0 < pmfProb D S then (isProbDist_condWeights D S hS).toPMF else D
/-- Definitional unfolding of `condPMF`. -/
lemma condPMF_def {α : Type*} [Fintype α] (D : PMF α) (S : Set α) : condPMF D S =
    if hS : 0 < pmfProb D S then (isProbDist_condWeights D S hS).toPMF else D := by rfl
/-- When `pmfProb D S = 0`, `condPMF D S` falls back to `D`. -/
lemma condPMF_of_eq_zero {α : Type*} [Fintype α] (D : PMF α) (S : Set α)
    (h0 : pmfProb D S = 0) : condPMF D S = D := by rw [condPMF_def]; split_ifs <;> [linarith; rfl]
/-- When `0 < pmfProb D S`, `condPMF D S` equals `(isProbDist_condWeights D S hS).toPMF`. -/
lemma condPMF_of_pos {α : Type*} [Fintype α] (D : PMF α) (S : Set α)
    (hS : 0 < pmfProb D S) : condPMF D S = (isProbDist_condWeights D S hS).toPMF := by
  rw [condPMF_def]; split_ifs; rfl
/-- Pointwise real mass of `condPMF D S` when `0 < pmfProb D S`. -/
lemma condPMF_apply_toReal {α : Type*} [Fintype α] (D : PMF α) (S : Set α)
    (hS : 0 < pmfProb D S) (x : α) : (condPMF D S x).toReal =
      let _ := Classical.propDecidable; if x ∈ S then (D x).toReal / pmfProb D S else 0 := by
  rw [condPMF_of_pos D S hS, IsProbDist.toReal_toPMF_apply]
/-- Pointwise real mass of `condPMF D S` on `x ∈ S` when `0 < pmfProb D S`. -/
lemma condPMF_apply_toReal_mem {α : Type*} [Fintype α] (D : PMF α) (S : Set α)
    (hS : 0 < pmfProb D S) {x : α} (hx : x ∈ S) :
    (condPMF D S x).toReal = (D x).toReal / pmfProb D S := by
  rw [condPMF_apply_toReal D S hS x]; dsimp only; simp only [hx, ↓reduceIte]
/-- Pointwise real mass of `condPMF D S` outside `S` when `0 < pmfProb D S`. -/
lemma condPMF_apply_toReal_not_mem {α : Type*} [Fintype α] (D : PMF α) (S : Set α)
    (hS : 0 < pmfProb D S) {x : α} (hx : x ∉ S) : (condPMF D S x).toReal = 0 := by
  rw [condPMF_apply_toReal D S hS x]; dsimp only; simp only [hx, ↓reduceIte]
/-- Support of `condPMF D S` lies in `D.support ∩ S` whenever `0 < pmfProb D S`. -/
lemma mem_support_condPMF_imp {α : Type*} [Fintype α] (D : PMF α) (S : Set α)
    (hS : 0 < pmfProb D S) {x : α} (hx : x ∈ (condPMF D S).support) : x ∈ D.support ∧ x ∈ S := by
  have hpos := ENNReal.toReal_pos ((PMF.mem_support_iff _ x).mp hx) ((condPMF D S).apply_ne_top x)
  rw [condPMF_apply_toReal D S hS x] at hpos; split_ifs at hpos with hxS
  · exact ⟨(PMF.mem_support_iff D x).mpr fun h ↦ by simp [h] at hpos, hxS⟩
  · exact absurd hpos (lt_irrefl 0)
/-- Event probability under `condPMF D S` equals `pmfProb D (E ∩ S) / pmfProb D S`. -/
lemma pmfProb_condPMF {α : Type*} [Fintype α] (D : PMF α) (S E : Set α)
    (hS : 0 < pmfProb D S) : pmfProb (condPMF D S) E = pmfProb D (E ∩ S) / pmfProb D S := by
  rw [pmfProb_def, pmfProb_def, Finset.sum_div]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxE : x ∈ E <;> by_cases hxS : x ∈ S
  · simp [hxE, hxS, condPMF_apply_toReal_mem D S hS hxS]
  · simp [hxE, hxS, condPMF_apply_toReal_not_mem D S hS hxS]
  all_goals simp [hxE, hxS]
/-- Conditioning on `S` gives probability `1` to `S` when `0 < pmfProb D S`. -/
lemma pmfProb_condPMF_self {α : Type*} [Fintype α] (D : PMF α) (S : Set α)
    (hS : 0 < pmfProb D S) : pmfProb (condPMF D S) S = 1 := by
  rw [pmfProb_condPMF D S S hS, Set.inter_self, div_self hS.ne']

/-! ## Hybrid Sets, Hybrid Distributions, and Conditioned Product Slices -/

/-- The `i`-th hybrid block set $W_i[m] = U_n^i \times V_n^{m - i}$ on `Fin m → Fin n → Bool`. -/
def hybridSet (U V : Set (List Bool)) (n m i : ℕ) : Set (Fin m → Fin n → Bool) :=
  {w | (∀ k : Fin m, k.val < i → List.ofFn (w k) ∈ U) ∧
       (∀ k : Fin m, i ≤ k.val → List.ofFn (w k) ∈ V)}
/-- Definitional unfolding of `hybridSet`. -/
lemma hybridSet_def (U V : Set (List Bool)) (n m i : ℕ) : hybridSet U V n m i =
    {w | (∀ k : Fin m, k.val < i → List.ofFn (w k) ∈ U) ∧
         (∀ k : Fin m, i ≤ k.val → List.ofFn (w k) ∈ V)} := by rfl
/-- Membership characterization for `hybridSet`. -/
@[simp, grind =] lemma mem_hybridSet_iff {U V : Set (List Bool)} {n m i : ℕ}
    {w : Fin m → Fin n → Bool} :
    w ∈ hybridSet U V n m i ↔ (∀ k : Fin m, k.val < i → List.ofFn (w k) ∈ U) ∧
      (∀ k : Fin m, i ≤ k.val → List.ofFn (w k) ∈ V) := by rfl

/-- Union of hybrid sets $W[m] = \bigcup_{1 \le i < m} W_i[m]$. -/
def hybridUnion (U V : Set (List Bool)) (n m : ℕ) : Set (Fin m → Fin n → Bool) :=
  ⋃ i ∈ Finset.Ico 1 m, hybridSet U V n m i
/-- Definitional unfolding of `hybridUnion`. -/
lemma hybridUnion_def (U V : Set (List Bool)) (n m : ℕ) :
    hybridUnion U V n m = ⋃ i ∈ Finset.Ico 1 m, hybridSet U V n m i := by rfl
/-- Membership characterization for `hybridUnion`. -/
@[simp, grind =] lemma mem_hybridUnion_iff {U V : Set (List Bool)} {n m : ℕ}
    {w : Fin m → Fin n → Bool} :
    w ∈ hybridUnion U V n m ↔ ∃ i ∈ Finset.Ico 1 m, w ∈ hybridSet U V n m i := by
  rw [hybridUnion_def]; simp only [Set.mem_iUnion, exists_prop]
/-- Disjointness of distinct hybrid sets `W_i[m]` and `W_j[m]` (`i < j ≤ m`) for `U ∩ V = ∅`. -/
lemma disjoint_hybridSet_of_lt {U V : Set (List Bool)} {n m i j : ℕ} (hUV : Disjoint U V)
    (hij : i < j) (hjm : j ≤ m) : Disjoint (hybridSet U V n m i) (hybridSet U V n m j) :=
  Set.disjoint_left.mpr fun _ hwi hwj ↦
    Set.disjoint_left.mp hUV (hwj.1 ⟨i, lt_of_lt_of_le hij hjm⟩ hij) (hwi.2 _ le_rfl)
/-- Pairwise disjointness of `hybridSet U V n m` over `Finset.Iic m`. -/
lemma pairwiseDisjoint_hybridSet_Iic {U V : Set (List Bool)} {n m : ℕ} (hUV : Disjoint U V) :
    ((Finset.Iic m : Finset ℕ) : Set ℕ).PairwiseDisjoint (hybridSet U V n m) :=
  fun i hi j hj hne ↦ (lt_or_gt_of_ne hne).elim
    (fun h ↦ disjoint_hybridSet_of_lt hUV h (by simpa using hj))
    (fun h ↦ (disjoint_hybridSet_of_lt hUV h (by simpa using hi)).symm)
/-- Pairwise disjointness of `hybridSet U V n m` over `Finset.Ico 1 m`. -/
lemma pairwiseDisjoint_hybridSet {U V : Set (List Bool)} {n m : ℕ} (hUV : Disjoint U V) :
    ((Finset.Ico 1 m : Finset ℕ) : Set ℕ).PairwiseDisjoint (hybridSet U V n m) :=
  (pairwiseDisjoint_hybridSet_Iic hUV).subset fun _ hi ↦ by
    simp only [Finset.coe_Ico, Set.mem_Ico, Finset.coe_Iic, Set.mem_Iic] at hi ⊢; omega

/-- Marginals for `partialHybridPMF`: `fixed` outside `[L, R)`, `D_U` `[L, j)`, `D_V` `[j, R)`. -/
noncomputable def partialHybridMarginals {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) (L R j : ℕ) (k : Fin m) : PMF (Fin n → Bool) :=
  if k.val < L ∨ R ≤ k.val then PMF.pure (fixed k) else if k.val < j then D_U else D_V
/-- Definitional unfolding of `partialHybridMarginals`. -/
lemma partialHybridMarginals_def {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) (L R j : ℕ) (k : Fin m) :
    partialHybridMarginals fixed D_U D_V L R j k =
      if k.val < L ∨ R ≤ k.val then PMF.pure (fixed k) else
      if k.val < j then D_U else D_V := by rfl
/-- Marginal of `partialHybridMarginals` on `[L, R)` when `k.val < j`. -/
@[simp, grind =] lemma partialHybridMarginals_of_lt {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) {L R j : ℕ} {k : Fin m}
    (hkL : L ≤ k.val) (hkR : k.val < R) (hkj : k.val < j) :
    partialHybridMarginals fixed D_U D_V L R j k = D_U := by
  rw [partialHybridMarginals_def]; simp [show ¬ (k.val < L ∨ R ≤ k.val) by omega, hkj]
/-- Marginal of `partialHybridMarginals` on `[L, R)` when `j ≤ k.val`. -/
@[simp, grind =] lemma partialHybridMarginals_of_ge {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) {L R j : ℕ} {k : Fin m}
    (hkL : L ≤ k.val) (hkR : k.val < R) (hjk : j ≤ k.val) :
    partialHybridMarginals fixed D_U D_V L R j k = D_V := by
  rw [partialHybridMarginals_def]
  simp [show ¬ (k.val < L ∨ R ≤ k.val) by omega, show ¬ k.val < j by omega]
/-- Marginal of `partialHybridMarginals` outside `[L, R)`. -/
lemma partialHybridMarginals_of_not_mem {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) {L R j : ℕ} {k : Fin m} (hk : k.val < L ∨ R ≤ k.val) :
    partialHybridMarginals fixed D_U D_V L R j k = PMF.pure (fixed k) := by
  rw [partialHybridMarginals_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- Hybrid PMF fixing `fixed` outside `[L, R)`, `D_U` on `[L, j)`, and `D_V` on `[j, R)`. -/
noncomputable def partialHybridPMF {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) (L R j : ℕ) : PMF (Fin m → Fin n → Bool) :=
  prodPMF (partialHybridMarginals fixed D_U D_V L R j)
/-- Definitional unfolding of `partialHybridPMF`. -/
lemma partialHybridPMF_def {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) (L R j : ℕ) :
    partialHybridPMF fixed D_U D_V L R j =
      prodPMF (partialHybridMarginals fixed D_U D_V L R j) := by rfl
/-- Pointwise evaluation of `partialHybridPMF`. -/
@[simp, grind =] lemma partialHybridPMF_apply {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) (L R j : ℕ) (w : Fin m → Fin n → Bool) :
    partialHybridPMF fixed D_U D_V L R j w =
      ∏ k : Fin m, partialHybridMarginals fixed D_U D_V L R j k (w k) := by
  rw [partialHybridPMF_def, prodPMF_apply]

/-- Full `i`-th hybrid distribution `D_U^i × D_V^{m - i}` on `Fin m → Fin n → Bool`. -/
noncomputable def hybridPMF (m : ℕ) {n : ℕ} (D_U D_V : PMF (Fin n → Bool)) (i : ℕ) :
    PMF (Fin m → Fin n → Bool) := partialHybridPMF (fun _ _ ↦ false) D_U D_V 0 m i
/-- Definitional unfolding of `hybridPMF`. -/
lemma hybridPMF_def (m : ℕ) {n : ℕ} (D_U D_V : PMF (Fin n → Bool)) (i : ℕ) :
    hybridPMF m D_U D_V i = partialHybridPMF (fun _ _ ↦ false) D_U D_V 0 m i := by rfl
/-- Marginals of `hybridPMF m D_U D_V i` equal `if k.val < i then D_U else D_V`. -/
lemma partialHybridMarginals_hybridPMF {m n : ℕ} (D_U D_V : PMF (Fin n → Bool)) (i : ℕ)
    (k : Fin m) : partialHybridMarginals (fun _ _ ↦ false) D_U D_V 0 m i k =
      if k.val < i then D_U else D_V := by
  rw [partialHybridMarginals_def]; simp only [show ¬ (k.val < 0 ∨ m ≤ k.val) by omega, ↓reduceIte]
/-- Pointwise evaluation of `hybridPMF`. -/
@[simp, grind =] lemma hybridPMF_apply (m : ℕ) {n : ℕ} (D_U D_V : PMF (Fin n → Bool)) (i : ℕ)
    (w : Fin m → Fin n → Bool) :
    hybridPMF m D_U D_V i w = ∏ k : Fin m, (if k.val < i then D_U else D_V) (w k) := by
  rw [hybridPMF_def, partialHybridPMF_apply]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [partialHybridMarginals_hybridPMF]

/-- Support membership characterization for `partialHybridPMF`. -/
lemma mem_support_partialHybridPMF_imp {m n : ℕ} {fixed : Fin m → Fin n → Bool}
    {D_U D_V : PMF (Fin n → Bool)} {L R j : ℕ} {w : Fin m → Fin n → Bool}
    (hw : w ∈ (partialHybridPMF fixed D_U D_V L R j).support) (k : Fin m) :
    (k.val < L ∨ R ≤ k.val → w k = fixed k) ∧
    (L ≤ k.val → k.val < R → k.val < j → w k ∈ D_U.support) ∧
    (L ≤ k.val → k.val < R → j ≤ k.val → w k ∈ D_V.support) := by
  have hk0 : partialHybridMarginals fixed D_U D_V L R j k (w k) ≠ 0 := fun h0 ↦
    (PMF.mem_support_iff _ w).mp hw
      (by rw [partialHybridPMF_apply]; exact Finset.prod_eq_zero (Finset.mem_univ k) h0)
  refine ⟨fun hk ↦ ?_, fun hkL hkR hkj ↦ (PMF.mem_support_iff D_U _).mpr ?_,
    fun hkL hkR hjk ↦ (PMF.mem_support_iff D_V _).mpr ?_⟩
  · rw [partialHybridMarginals_of_not_mem _ _ _ hk, PMF.pure_apply] at hk0
    by_contra hne; simp [hne] at hk0
  · rwa [partialHybridMarginals_of_lt _ _ _ hkL hkR hkj] at hk0
  · rwa [partialHybridMarginals_of_ge _ _ _ hkL hkR hjk] at hk0
/-- `(hybridPMF m D_U D_V i).support ⊆ W_i[m]` whenever `D_U.support ⊆ U_n, D_V.support ⊆ V_n`. -/
lemma mem_support_hybridPMF_imp_mem_hybridSet {U V : Set (List Bool)} {m n i : ℕ}
    {D_U D_V : PMF (Fin n → Bool)} (hDU : ∀ x ∈ D_U.support, List.ofFn x ∈ U)
    (hDV : ∀ x ∈ D_V.support, List.ofFn x ∈ V) {w : Fin m → Fin n → Bool}
    (hw : w ∈ (hybridPMF m D_U D_V i).support) : w ∈ hybridSet U V n m i := by
  rw [hybridPMF_def] at hw
  exact ⟨fun k hki ↦ hDU _ ((mem_support_partialHybridPMF_imp hw k).2.1 (Nat.zero_le _) k.isLt
    hki), fun k hik ↦ hDV _ ((mem_support_partialHybridPMF_imp hw k).2.2 (Nat.zero_le _) k.isLt
    hik)⟩

/-- Product distribution $D^{\otimes m}$ conditioned on the hybrid union $W[m]$. -/
noncomputable def prodSliceCondPMF (U V : Set (List Bool)) (n m : ℕ)
    (D : PMF (Fin n → Bool)) : PMF (Fin m → Fin n → Bool) :=
  condPMF (prodPMF (fun _ : Fin m ↦ D)) (hybridUnion U V n m)
/-- Definitional unfolding of `prodSliceCondPMF`. -/
lemma prodSliceCondPMF_def (U V : Set (List Bool)) (n m : ℕ) (D : PMF (Fin n → Bool)) :
    prodSliceCondPMF U V n m D =
      condPMF (prodPMF (fun _ : Fin m ↦ D)) (hybridUnion U V n m) := by rfl

/-- Exact product probability of `hybridSet U V n m i` under `D^{\otimes m}`. -/
lemma pmfProb_prodPMF_hybridSet (U V : Set (List Bool)) (n m i : ℕ) (D : PMF (Fin n → Bool)) :
    pmfProb (prodPMF (fun _ : Fin m ↦ D)) (hybridSet U V n m i) = ∏ k : Fin m,
      if k.val < i then pmfProb D (langSlice U n) else pmfProb D (langSlice V n) := by
  rw [show hybridSet U V n m i = {w : Fin m → Fin n → Bool |
      ∀ k : Fin m, w k ∈ if k.val < i then langSlice U n else langSlice V n} by
    ext w; simp only [mem_hybridSet_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hU, hV⟩ k ↦ by split_ifs with hk; exacts [hU k hk, hV k (Nat.not_lt.mp hk)],
      fun h ↦ ⟨fun k hk ↦ by simpa [hk] using h k,
        fun k hk ↦ by simpa [Nat.not_lt.mpr hk] using h k⟩⟩, pmfProb_prodPMF_pi]
  exact Finset.prod_congr rfl fun k _ ↦ by split_ifs <;> rfl
/-- Under `2 ≤ m` and positive `U_n`/`V_n` mass, `W[m]` has positive `D^{\otimes m}` mass. -/
lemma pmfProb_prodPMF_hybridUnion_pos {U V : Set (List Bool)} {n m : ℕ} {D : PMF (Fin n → Bool)}
    (hm : 2 ≤ m) (hU : 0 < pmfProb D (langSlice U n)) (hV : 0 < pmfProb D (langSlice V n)) :
    0 < pmfProb (prodPMF (fun _ : Fin m ↦ D)) (hybridUnion U V n m) :=
  lt_of_lt_of_le (by
      rw [pmfProb_prodPMF_hybridSet]
      exact Finset.prod_pos fun k _ ↦ by split_ifs <;> assumption)
    (pmfProb_mono _ fun _ hw ↦ mem_hybridUnion_iff.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hm⟩, hw⟩)
/-- Product probability of `E ∩ W_i[m]` under `D^{\otimes m}` factors via `hybridPMF`. -/
lemma pmfProb_prodPMF_inter_hybridSet {U V : Set (List Bool)} {n m i : ℕ}
    {D : PMF (Fin n → Bool)} (hU : 0 < pmfProb D (langSlice U n))
    (hV : 0 < pmfProb D (langSlice V n)) (E : Set (Fin m → Fin n → Bool)) :
    pmfProb (prodPMF (fun _ : Fin m ↦ D)) (E ∩ hybridSet U V n m i) =
      pmfProb (prodPMF (fun _ : Fin m ↦ D)) (hybridSet U V n m i) *
        pmfProb (hybridPMF m (condPMF D (langSlice U n)) (condPMF D (langSlice V n)) i) E := by
  let D_U := condPMF D (langSlice U n); let D_V := condPMF D (langSlice V n)
  let Q := prodPMF (fun _ : Fin m ↦ D); let c_i := pmfProb Q (hybridSet U V n m i)
  have hc_pos : 0 < c_i := by
    simp only [c_i, Q, pmfProb_prodPMF_hybridSet]
    exact Finset.prod_pos fun k _ ↦ by split_ifs <;> assumption
  rw [pmfProb_def Q, pmfProb_def (hybridPMF m D_U D_V i) E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_; by_cases hwW : w ∈ hybridSet U V n m i
  · have hprod : (hybridPMF m D_U D_V i w).toReal = (Q w).toReal / c_i := by
      rw [hybridPMF_def, partialHybridPMF_def, toReal_prodPMF_apply, toReal_prodPMF_apply,
        show c_i = _ from pmfProb_prodPMF_hybridSet U V n m i D, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [partialHybridMarginals_hybridPMF]
      split_ifs with hk
      · exact condPMF_apply_toReal_mem D (langSlice U n) hU (hwW.1 k hk)
      · exact condPMF_apply_toReal_mem D (langSlice V n) hV (hwW.2 k (Nat.not_lt.mp hk))
    by_cases hwE : w ∈ E
    · simp only [Set.mem_inter_iff, hwE, hwW, and_self, ↓reduceIte]
      change (Q w).toReal = c_i * (hybridPMF m D_U D_V i w).toReal
      rw [hprod, mul_div_cancel₀ _ hc_pos.ne']
    · simp [hwE, hwW]
  · have h0 : hybridPMF m D_U D_V i w = 0 := by_contra fun hne ↦ hwW
      (mem_support_hybridPMF_imp_mem_hybridSet (fun _ hx ↦ (mem_support_condPMF_imp D _ hU hx).2)
        (fun _ hx ↦ (mem_support_condPMF_imp D _ hV hx).2) ((PMF.mem_support_iff _ w).mpr hne))
    by_cases hwE : w ∈ E <;> simp [hwE, hwW, h0]

/-- `prodSliceCondPMF` probabilities form a convex combination of `hybridPMF` over `Ico 1 m`. -/
theorem pmfProb_prodSliceCondPMF_eq_convex {U V : Set (List Bool)} {n m : ℕ}
    {D : PMF (Fin n → Bool)} (hm : 2 ≤ m) (hUV : Disjoint U V)
    (hU : 0 < pmfProb D (langSlice U n)) (hV : 0 < pmfProb D (langSlice V n))
    (E : Set (Fin m → Fin n → Bool)) :
    let Q := prodPMF (fun _ : Fin m ↦ D); let Z := pmfProb Q (hybridUnion U V n m)
    let w : ℕ → ℝ := fun i ↦ pmfProb Q (hybridSet U V n m i) / Z
    (∀ i ∈ Finset.Ico 1 m, 0 ≤ w i) ∧ (∑ i ∈ Finset.Ico 1 m, w i = 1) ∧
      pmfProb (prodSliceCondPMF U V n m D) E = ∑ i ∈ Finset.Ico 1 m, w i *
        pmfProb (hybridPMF m (condPMF D (langSlice U n)) (condPMF D (langSlice V n)) i) E := by
  intro Q Z w; have hZpos := pmfProb_prodPMF_hybridUnion_pos hm hU hV
  have hdisj := pairwiseDisjoint_hybridSet (n := n) (m := m) hUV
  have hZ_sum : Z = ∑ i ∈ Finset.Ico 1 m, pmfProb Q (hybridSet U V n m i) := by
    dsimp only [Z]; rw [hybridUnion_def, pmfProb_biUnion Q (Finset.Ico 1 m) _ hdisj]
  refine ⟨fun i _ ↦ div_nonneg (pmfProb_nonneg Q _) hZpos.le,
    by dsimp only [w]; rw [← Finset.sum_div, ← hZ_sum, div_self hZpos.ne'], ?_⟩
  rw [prodSliceCondPMF_def, pmfProb_condPMF Q (hybridUnion U V n m) E hZpos,
    show E ∩ hybridUnion U V n m = ⋃ i ∈ Finset.Ico 1 m, (E ∩ hybridSet U V n m i) by
      rw [hybridUnion_def, Set.inter_iUnion₂], pmfProb_biUnion Q (Finset.Ico 1 m) _
      (fun i hi j hj hne ↦ (hdisj hi hj hne).mono Set.inter_subset_right Set.inter_subset_right),
    Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [pmfProb_prodPMF_inter_hybridSet hU hV E]; dsimp only [w]; ring
/-- Convex-combination theorem for `prodSliceCondPMF` under `IsHardSliceDist`. -/
theorem pmfProb_prodSliceCondPMF_eq_convex_of_hard {U V : Set (List Bool)} {n c m : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 2 ≤ n) (hc : 1 ≤ c) (hm : 2 ≤ m) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) (E : Set (Fin m → Fin n → Bool)) :
    let Q := prodPMF (fun _ : Fin m ↦ D); let Z := pmfProb Q (hybridUnion U V n m)
    let w : ℕ → ℝ := fun i ↦ pmfProb Q (hybridSet U V n m i) / Z
    (∀ i ∈ Finset.Ico 1 m, 0 ≤ w i) ∧ (∑ i ∈ Finset.Ico 1 m, w i = 1) ∧
      pmfProb (prodSliceCondPMF U V n m D) E = ∑ i ∈ Finset.Ico 1 m, w i *
        pmfProb (hybridPMF m (condPMF D (langSlice U n)) (condPMF D (langSlice V n)) i) E :=
  let ⟨hU, hV⟩ := pmfProb_langSlice_pos_of_two_le hn hc hUV hD
  pmfProb_prodSliceCondPMF_eq_convex hm hUV hU hV E

/-! ## Flattening, Single-Step Indistinguishability, and Claim 2 -/

/-- Flattens `m` blocks of `n` bits into an `(m * n)`-bit string via `finProdFinEquiv`. -/
def flattenCoords {m n : ℕ} (w : Fin m → Fin n → Bool) : Fin (m * n) → Bool :=
  fun p ↦ w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
/-- Definitional unfolding of `flattenCoords`. -/
lemma flattenCoords_def {m n : ℕ} (w : Fin m → Fin n → Bool) : flattenCoords w =
    fun p ↦ w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by rfl
/-- Pointwise evaluation of `flattenCoords`. -/
@[simp, grind =] lemma flattenCoords_apply {m n : ℕ} (w : Fin m → Fin n → Bool)
    (p : Fin (m * n)) :
    flattenCoords w p = w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by rfl
/-- Evaluating `flattenCoords w` at `finProdFinEquiv (k, j)` returns `w k j`. -/
lemma flattenCoords_finProdFinEquiv {m n : ℕ} (w : Fin m → Fin n → Bool) (k : Fin m)
    (j : Fin n) : flattenCoords w (finProdFinEquiv (k, j)) = w k j := by simp

/-- Acceptance event `{w | C.eval (flattenCoords w) = true}` on `Fin m → Fin n → Bool`. -/
def circuitBlockEvent {m n : ℕ} (C : Circuit (Fin (m * n))) : Set (Fin m → Fin n → Bool) :=
  {w | C.eval (flattenCoords w) = true}
/-- Definitional unfolding of `circuitBlockEvent`. -/
lemma circuitBlockEvent_def {m n : ℕ} (C : Circuit (Fin (m * n))) :
    circuitBlockEvent C = {w | C.eval (flattenCoords w) = true} := by rfl
/-- Membership characterization for `circuitBlockEvent`. -/
@[simp, grind =] lemma mem_circuitBlockEvent_iff {m n : ℕ} {C : Circuit (Fin (m * n))}
    {w : Fin m → Fin n → Bool} :
    w ∈ circuitBlockEvent C ↔ C.eval (flattenCoords w) = true := by rfl

private def fixBlockCircuit {m n : ℕ} (C : Circuit (Fin (m * n))) (t₀ : Fin m)
    (wo : OtherTypes (fun _ : Fin m ↦ Fin n → Bool) t₀) : Circuit (Fin n) :=
  C.fixInputs fun p ↦ let kp := finProdFinEquiv.symm p
    if h : kp.1 = t₀ then .inr kp.2 else .inl (wo ⟨kp.1, h⟩ kp.2)
private lemma eval_fixBlockCircuit {m n : ℕ} (C : Circuit (Fin (m * n))) (t₀ : Fin m)
    (wo : OtherTypes (fun _ : Fin m ↦ Fin n → Bool) t₀) (x : Fin n → Bool) :
    (fixBlockCircuit C t₀ wo).eval x = C.eval (flattenCoords (extendProfile t₀ x wo)) := by
  dsimp only [fixBlockCircuit]; rw [Circuit.eval_fixInputs]
  refine Circuit.eval_congr C fun p ↦ ?_; rw [flattenCoords_apply]
  split_ifs with h <;> [rw [h, extendProfile_self]; rw [extendProfile_ne h]]

private lemma circuitSepProb_eq_cond_weights {U V : Set (List Bool)} {n c : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 2 ≤ n) (hc : 1 ≤ c) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) (C : Circuit (Fin n)) : circuitSepProb U V n D C =
      pmfProb D (langSlice U n) * pmfProb (condPMF D (langSlice U n)) {x | C.eval x = true} +
        pmfProb D (langSlice V n) *
          (1 - pmfProb (condPMF D (langSlice V n)) {x | C.eval x = true}) := by
  obtain ⟨hU, hV⟩ := pmfProb_langSlice_pos_of_two_le hn hc hUV hD
  have hf : {x : Fin n → Bool | C.eval x = false} = {x | C.eval x = true}ᶜ := by
    ext x; cases C.eval x <;> simp
  rw [circuitSepProb_eq_add, hf, ← pmfProb_compl (condPMF D _), pmfProb_condPMF D _ _ hU,
    pmfProb_condPMF D _ _ hV, Set.inter_comm _ (langSlice U n), Set.inter_comm _ (langSlice V n),
    mul_div_cancel₀ _ hU.ne', mul_div_cancel₀ _ hV.ne']
private lemma balance_comb_lt (α u v C k eps : ℝ) (hbal : |α - 1 / 2| < eps)
    (hdiff : |u - v| ≤ 1) (hcomb : α * u + (1 - α) * v < C / 2 + k * eps) :
    u + v - C < 2 * (k + 1) * eps := by
  have hterm : -(α - 1 / 2) * (u - v) < eps := lt_of_le_of_lt (((le_abs_self _).trans
    (by rw [abs_mul, abs_neg])).trans (mul_le_of_le_one_right (abs_nonneg _) hdiff)) hbal
  linarith [show (1 / 2 : ℝ) * (u + v - C) = (α * u + (1 - α) * v - C / 2) - (α - 1 / 2) *
    (u - v) by ring]
private lemma pmfProb_cond_eval_sub_lt_four {U V : Set (List Bool)} {n c : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 2 ≤ n) (hc : 1 ≤ c) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) (C : Circuit (Fin n)) (hC : C.size ≤ n ^ c) :
    pmfProb (condPMF D (langSlice U n)) {x | C.eval x = true} -
        pmfProb (condPMF D (langSlice V n)) {x | C.eval x = true} < 4 * (n : ℝ)⁻¹ ^ c := by
  let D_U := condPMF D (langSlice U n); let D_V := condPMF D (langSlice V n)
  let α := pmfProb D (langSlice U n); let E := {x : Fin n → Bool | C.eval x = true}
  have hβ : pmfProb D (langSlice V n) = 1 - α := by
    linarith [pmfProb_langSlice_add_eq_one hUV hD.1]
  have hsep := hD.2 C hC; rw [circuitSepProb_eq_cond_weights hn hc hUV hD C, hβ] at hsep
  have hdiff1 : |pmfProb D_U E - (1 - pmfProb D_V E)| ≤ 1 := abs_le.mpr
    ⟨by linarith [pmfProb_nonneg D_U E, pmfProb_nonneg D_V E],
     by linarith [pmfProb_le_one D_U E, pmfProb_le_one D_V E]⟩
  linarith [balance_comb_lt α (pmfProb D_U E) (1 - pmfProb D_V E) 1 1 ((n : ℝ)⁻¹ ^ c)
    (abs_pmfProb_langSlice_sub_half_lt (by omega) hc hUV hD).1 hdiff1 (by linarith)]
private lemma eval_sub_lt_eight_of_three {U V : Set (List Bool)} {n c : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 2 ≤ n) (hc : 1 ≤ c) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) (C C₁ C₂ C₃ : Circuit (Fin n)) (hC₁ : C₁.size ≤ n ^ c)
    (hC₂ : C₂.size ≤ n ^ c) (hC₃ : C₃.size ≤ n ^ c)
    (hsum : ∀ S, S = langSlice U n ∨ S = langSlice V n →
      pmfProb (condPMF D S) {x | C₁.eval x = true} +
        pmfProb (condPMF D S) {x | C₂.eval x = true} +
        pmfProb (condPMF D S) {x | C₃.eval x = true} =
        2 - pmfProb (condPMF D S) {x | C.eval x = true}) :
    pmfProb (condPMF D (langSlice V n)) {x | C.eval x = true} -
        pmfProb (condPMF D (langSlice U n)) {x | C.eval x = true} < 8 * (n : ℝ)⁻¹ ^ c := by
  let D_U := condPMF D (langSlice U n); let D_V := condPMF D (langSlice V n)
  let α := pmfProb D (langSlice U n); let E := {x : Fin n → Bool | C.eval x = true}
  have hβ : pmfProb D (langSlice V n) = 1 - α := by
    linarith [pmfProb_langSlice_add_eq_one hUV hD.1]
  have hs1 := hD.2 C₁ hC₁; have hs2 := hD.2 C₂ hC₂; have hs3 := hD.2 C₃ hC₃
  rw [circuitSepProb_eq_cond_weights hn hc hUV hD, hβ] at hs1 hs2 hs3
  have hcomb : α * (2 - pmfProb D_U E) + (1 - α) * (1 + pmfProb D_V E) <
      3 / 2 + 3 * (n : ℝ)⁻¹ ^ c := by
    rw [← hsum _ (.inl rfl), show 1 + pmfProb D_V E = 3 - (2 - pmfProb D_V E) by ring,
      ← hsum _ (.inr rfl)]; linarith
  have hdiff1 : |(2 - pmfProb D_U E) - (1 + pmfProb D_V E)| ≤ 1 := abs_le.mpr
    ⟨by linarith [pmfProb_le_one D_U E, pmfProb_le_one D_V E],
     by linarith [pmfProb_nonneg D_U E, pmfProb_nonneg D_V E]⟩
  linarith [balance_comb_lt α (2 - pmfProb D_U E) (1 + pmfProb D_V E) 3 3 ((n : ℝ)⁻¹ ^ c)
    (abs_pmfProb_langSlice_sub_half_lt (by omega) hc hUV hD).1 hdiff1 hcomb]

private def prefixSubcircuit {α : Type*} (C : Circuit α) (k : Fin C.size) (w : Wire α k.val) :
    Circuit α := ⟨k.val, fun j ↦ C.gates ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩, w⟩
private def prefixTopGate {α : Type*} (C : Circuit α) (k : Fin C.size) (g : Gate α k.val) :
    Circuit α :=
  ⟨k.val + 1, fun j ↦ if hj : j.val < k.val then C.gates ⟨j.val, Nat.lt_trans hj k.isLt⟩
    else g.castLE (Nat.not_lt.mp hj), .gate (Fin.last k.val)⟩
private lemma eval_prefixSubcircuit {α : Type*} (C : Circuit α) (k : Fin C.size)
    (w : Wire α k.val) (v : α → Bool) :
    (prefixSubcircuit C k w).eval v = C.wireVal v k.isLt.le w := by
  dsimp only [prefixSubcircuit]; rw [Circuit.eval_def, Circuit.wireVal_def, Circuit.wireVal_def]
  congr 1; ext j; exact Circuit.gateVal_congr_prefix (C₁ := prefixSubcircuit C k w) (C₂ := C)
    le_rfl k.isLt.le (fun _ _ ↦ rfl) v j.val j.isLt
private lemma eval_prefixTopGate {α : Type*} (C : Circuit α) (k : Fin C.size)
    (g : Gate α k.val) (v : α → Bool) : (prefixTopGate C k g).eval v =
      g.evalVal v (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
  change (prefixTopGate C k g).gateVal v (Fin.last k.val) = _
  dsimp only [prefixTopGate]; rw [Circuit.gateVal_eq, show (⟨k.val + 1, fun j : Fin (k.val + 1) ↦
      if hj : j.val < k.val then C.gates ⟨j.val, Nat.lt_trans hj k.isLt⟩
      else g.castLE (Nat.not_lt.mp hj), .gate (Fin.last k.val)⟩ : Circuit α).gates
    (Fin.last k.val) = g by simp]
  congr 1; ext j; exact Circuit.gateVal_congr_prefix (C₁ := prefixTopGate C k g) (C₂ := C)
    (Nat.le_succ k.val) k.isLt.le (fun i hi ↦ by simp [prefixTopGate, hi]) v j.val j.isLt
private lemma pmfProb_sum_three_eq_two_sub {α : Type*} [Fintype α] (P : PMF α)
    (A B E C3 : Set α) (hrel : (E = A ∩ B ∧ C3 = A ∪ B) ∨ (E = A ∪ B ∧ C3 = A ∩ B)) :
    pmfProb P Aᶜ + pmfProb P Bᶜ + pmfProb P C3 = 2 - pmfProb P E := by
  have hdisj : Disjoint (A \ B) B := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2
  have hui : pmfProb P (A ∪ B) + pmfProb P (A ∩ B) = pmfProb P A + pmfProb P B := by
    rw [← Set.sdiff_union_self (s := A) (t := B), pmfProb_disjoint_union P hdisj,
      pmfProb_sdiff_inter P A B]; ring
  rw [pmfProb_compl, pmfProb_compl]; rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

private lemma abs_pmfProb_cond_eval_lt_eight {U V : Set (List Bool)} {n c : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 2 ≤ n) (hc : 1 ≤ c) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) (C : Circuit (Fin n)) (hC : C.size ≤ n ^ c) :
    |pmfProb (condPMF D (langSlice U n)) {x | C.eval x = true} -
        pmfProb (condPMF D (langSlice V n)) {x | C.eval x = true}| < 8 * (n : ℝ)⁻¹ ^ c := by
  let D_U := condPMF D (langSlice U n); let D_V := condPMF D (langSlice V n)
  have hfwd : pmfProb D_U {x | C.eval x = true} - pmfProb D_V {x | C.eval x = true} <
      8 * (n : ℝ)⁻¹ ^ c := (pmfProb_cond_eval_sub_lt_four hn hc hUV hD C hC).trans
    (by linarith [show (0 : ℝ) < (n : ℝ)⁻¹ ^ c by positivity])
  have hrev : pmfProb D_V {x | C.eval x = true} - pmfProb D_U {x | C.eval x = true} <
      8 * (n : ℝ)⁻¹ ^ c := by
    cases hout : C.output with
    | const b =>
      rw [show {x : Fin n → Bool | C.eval x = true} = if b then Set.univ else ∅ by
        ext x; cases b <;> simp [Circuit.eval_def, hout]]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, pmfProb_univ, pmfProb_empty,
        sub_self] <;> positivity
    | input y =>
      let C₁ : Circuit (Fin n) := (Circuit.var y).compl
      have hev : {x : Fin n → Bool | C₁.eval x = true} = {x | C.eval x = true}ᶜ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, C₁]
        rw [Circuit.eval_compl, Circuit.eval_var, Circuit.eval_def, hout, Circuit.wireVal_input]
        cases x y <;> decide
      have h1 := pmfProb_cond_eval_sub_lt_four hn hc hUV hD C₁ (one_le_pow₀ (by omega : 1 ≤ n))
      rw [hev, pmfProb_compl, pmfProb_compl] at h1; linarith
    | gate k =>
      have hk_size : k.val + 1 ≤ n ^ c := le_trans k.isLt hC
      let prev (x : Fin n → Bool) : Fin k.val → Bool :=
        fun j ↦ C.gateVal x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
      have hCeq (x : Fin n → Bool) : C.eval x = (C.gates k).evalVal x (prev x) := by
        rw [Circuit.eval_def, hout, Circuit.wireVal_gate]; exact Circuit.gateVal_eq C x k
      have hw (w) (x) : (prefixSubcircuit C k w).eval x = w.evalVal x (prev x) :=
        eval_prefixSubcircuit C k w x
      have hbin (w₁ w₂ : Wire (Fin n) k.val) (isInf : Bool)
          (hgk : C.gates k = if isInf then .inf w₁ w₂ else .sup w₁ w₂) :
          pmfProb D_V {x | C.eval x = true} - pmfProb D_U {x | C.eval x = true} <
            8 * (n : ℝ)⁻¹ ^ c := by
        let C₁ := prefixSubcircuit C k w₁; let C₂ := prefixSubcircuit C k w₂
        let C₃ := prefixTopGate C k (if isInf then .sup w₁ w₂ else .inf w₁ w₂)
        refine eval_sub_lt_eight_of_three hn hc hUV hD C C₁.compl C₂.compl C₃
          hk_size hk_size hk_size fun S _ ↦ ?_
        simp_rw [show ∀ D' : Circuit (Fin n), {x | D'.compl.eval x = true} =
            {x | D'.eval x = true}ᶜ from fun D' ↦ by ext x; simp]
        refine pmfProb_sum_three_eq_two_sub _ {x | C₁.eval x = true} {x | C₂.eval x = true}
          {x | C.eval x = true} {x | C₃.eval x = true} ?_
        have hC' (x) : C.eval x = (if isInf then Gate.inf w₁ w₂ else Gate.sup w₁ w₂).evalVal
            x (prev x) := (hCeq x).trans (congrArg (Gate.evalVal x (prev x)) hgk)
        have h3' (x) : C₃.eval x = (if isInf then Gate.sup w₁ w₂ else Gate.inf w₁ w₂).evalVal
            x (prev x) := eval_prefixTopGate C k _ x
        cases isInf <;> [right; left] <;> constructor <;> ext x <;>
          simp [C₁, C₂, hC' x, h3' x, hw w₁ x, hw w₂ x, Gate.evalVal_inf, Gate.evalVal_sup]
      cases hgk : C.gates k with
      | compl w =>
        let Cw := prefixSubcircuit C k w
        have hev : {x | C.eval x = true} = {x | Cw.eval x = true}ᶜ := by
          ext x; simp [Cw, hCeq x, hgk, Gate.evalVal_compl, hw w x]
        have h1 := pmfProb_cond_eval_sub_lt_four hn hc hUV hD Cw (by change k.val ≤ n ^ c; omega)
        rw [hev, pmfProb_compl, pmfProb_compl]
        linarith [show (0 : ℝ) < (n : ℝ)⁻¹ ^ c by positivity]
      | inf w₁ w₂ => exact hbin w₁ w₂ true hgk
      | sup w₁ w₂ => exact hbin w₁ w₂ false hgk
  dsimp only [D_U, D_V] at hfwd hrev; rw [abs_lt]; exact ⟨by linarith, by linarith⟩
private lemma abs_pmfProb_cond_eval_lt_four {U V : Set (List Bool)} {n c : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 2 ≤ n) (hc : 1 ≤ c) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) (C : Circuit (Fin n)) (hC : C.size + 1 ≤ n ^ c) :
    |pmfProb (condPMF D (langSlice U n)) {x | C.eval x = true} -
        pmfProb (condPMF D (langSlice V n)) {x | C.eval x = true}| < 4 * (n : ℝ)⁻¹ ^ c := by
  have h1 := pmfProb_cond_eval_sub_lt_four hn hc hUV hD C (le_trans (Nat.le_succ _) hC)
  have h2 := pmfProb_cond_eval_sub_lt_four hn hc hUV hD C.compl (by simpa using hC)
  rw [show {x : Fin n → Bool | C.compl.eval x = true} = {x | C.eval x = true}ᶜ by ext x; simp,
    pmfProb_compl, pmfProb_compl] at h2
  rw [abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma pmfProb_prodPMF_eq_sum_otherTypes {m n : ℕ} (P : Fin m → PMF (Fin n → Bool))
    (t₀ : Fin m) (E : Set (Fin m → Fin n → Bool)) : pmfProb (prodPMF P) E =
      ∑ wo : OtherTypes (fun _ : Fin m ↦ Fin n → Bool) t₀,
        otherTypeDist (fun k ↦ (P k).toProbDist) t₀ wo *
          pmfProb (P t₀) {x | extendProfile t₀ x wo ∈ E} := by
  classical
  rw [pmfProb_eq_sum_ite, sum_typeProfile_eq_sum_otherTypes t₀, Finset.sum_comm]
  refine Finset.sum_congr rfl fun wo _ ↦ ?_; rw [pmfProb_eq_sum_ite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hp : (prodPMF P (extendProfile t₀ x wo)).toReal =
      (P t₀ x).toReal * otherTypeDist (fun k ↦ (P k).toProbDist) t₀ wo := by
    change (prodPMF P).toProbDist (extendProfile t₀ x wo) = _
    rw [toProbDist_prodPMF, prodTypeDist_extendProfile]; rfl
  simp only [Set.mem_ofPred_eq]; split_ifs <;> [ (rw [hp]; ring); ring ]
private lemma pmfProb_prodPMF_blockEvent_eq_sum_otherTypes {m n : ℕ}
    (P : Fin m → PMF (Fin n → Bool)) (t₀ : Fin m) (C : Circuit (Fin (m * n))) :
    pmfProb (prodPMF P) (circuitBlockEvent C) =
      ∑ wo : OtherTypes (fun _ : Fin m ↦ Fin n → Bool) t₀,
        otherTypeDist (fun k ↦ (P k).toProbDist) t₀ wo *
          pmfProb (P t₀) {x | (fixBlockCircuit C t₀ wo).eval x = true} := by
  simpa only [circuitBlockEvent_def, Set.mem_ofPred_eq, eval_fixBlockCircuit] using
    pmfProb_prodPMF_eq_sum_otherTypes P t₀ {w | C.eval (flattenCoords w) = true}
private lemma sum_weights_abs_lt_of_lt {ι : Type*} [Fintype ι] (w d : ι → ℝ) (B : ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) (hd : ∀ i, |d i| < B) :
    |∑ i : ι, w i * d i| < B := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, 0 < w i₀ := by
    by_contra! hle; have h0 : ∑ i : ι, w i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle i; linarith
  have hlt := Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hd i).le (hw0 i))
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hd i₀) hi₀⟩
  rw [← Finset.sum_mul, hw1, one_mul] at hlt
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul, abs_of_nonneg (hw0 i)]).trans_lt hlt)
private lemma abs_pmfProb_partialHybrid_succ_sub_lt_aux {U V : Set (List Bool)} {n m L R t : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 1 ≤ n) (fixed : Fin m → Fin n → Bool) (hLt : L ≤ t)
    (htR : t < R) (hRm : R ≤ m) (C : Circuit (Fin (m * n))) (B : ℝ)
    (hstep : 2 ≤ n → ∀ C' : Circuit (Fin n), C'.size = C.size →
      |pmfProb (condPMF D (langSlice U n)) {x | C'.eval x = true} -
          pmfProb (condPMF D (langSlice V n)) {x | C'.eval x = true}| < B)
    (hB1 : n = 1 → 1 < B) : |pmfProb (partialHybridPMF fixed (condPMF D (langSlice U n))
        (condPMF D (langSlice V n)) L R (t + 1)) (circuitBlockEvent C) -
      pmfProb (partialHybridPMF fixed (condPMF D (langSlice U n))
        (condPMF D (langSlice V n)) L R t) (circuitBlockEvent C)| < B := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn1
  · exact lt_of_le_of_lt (abs_pmfProb_sub_le_one _ _ _ _) (hB1 rfl)
  · let D_U := condPMF D (langSlice U n); let D_V := condPMF D (langSlice V n)
    let t₀ : Fin m := ⟨t, lt_of_lt_of_le htR hRm⟩
    let P₁ := partialHybridMarginals fixed D_U D_V L R (t + 1)
    let P₂ := partialHybridMarginals fixed D_U D_V L R t
    have hdist_eq (wo) : otherTypeDist (fun k ↦ (P₁ k).toProbDist) t₀ wo =
        otherTypeDist (fun k ↦ (P₂ k).toProbDist) t₀ wo := Finset.prod_congr rfl fun k _ ↦ by
      have hne : k.1.val ≠ t := fun h ↦ k.2 (Fin.ext h)
      dsimp only; rw [show P₁ k.1 = P₂ k.1 by
        dsimp only [P₁, P₂, partialHybridMarginals]; split_ifs <;> first | rfl | omega]
    have hP1 : P₁ t₀ = D_U := partialHybridMarginals_of_lt _ _ _ hLt htR (Nat.lt_succ_self t)
    have hP2 : P₂ t₀ = D_V := partialHybridMarginals_of_ge _ _ _ hLt htR le_rfl
    rw [partialHybridPMF_def, partialHybridPMF_def,
      pmfProb_prodPMF_blockEvent_eq_sum_otherTypes P₁ t₀ C,
      pmfProb_prodPMF_blockEvent_eq_sum_otherTypes P₂ t₀ C]
    simp_rw [← hdist_eq, hP1, hP2, ← Finset.sum_sub_distrib, ← mul_sub]
    exact sum_weights_abs_lt_of_lt (otherTypeDist (fun k ↦ (P₁ k).toProbDist) t₀) _ B
      (otherTypeDist_nonneg (F := fun k ↦ (P₁ k).toProbDist) (fun _ _ ↦ ENNReal.toReal_nonneg) t₀)
      (sum_otherTypeDist (fun k ↦ (P₁ k).isProbDist_toProbDist) t₀)
      fun wo ↦ hstep hn1 (fixBlockCircuit C t₀ wo) (Circuit.size_fixInputs C _)

/-- Single-step hybrid indistinguishability for circuits of size `≤ n ^ c` (`< 8 * n⁻¹ ^ c`). -/
theorem abs_pmfProb_partialHybrid_succ_sub_lt {U V : Set (List Bool)} {n c m L R t : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 1 ≤ n) (hc : 1 ≤ c) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) (fixed : Fin m → Fin n → Bool) (hLt : L ≤ t) (htR : t < R)
    (hRm : R ≤ m) (C : Circuit (Fin (m * n))) (hC : C.size ≤ n ^ c) :
    |pmfProb (partialHybridPMF fixed (condPMF D (langSlice U n))
        (condPMF D (langSlice V n)) L R (t + 1)) (circuitBlockEvent C) -
      pmfProb (partialHybridPMF fixed (condPMF D (langSlice U n))
        (condPMF D (langSlice V n)) L R t) (circuitBlockEvent C)| < 8 * (n : ℝ)⁻¹ ^ c :=
  abs_pmfProb_partialHybrid_succ_sub_lt_aux hn fixed hLt htR hRm C (8 * (n : ℝ)⁻¹ ^ c)
    (fun hn2 C' hsz ↦ abs_pmfProb_cond_eval_lt_eight hn2 hc hUV hD C' (hsz ▸ hC))
    (fun h1 ↦ by subst h1; norm_num)
/-- Single-step hybrid indistinguishability with `< 4 * n⁻¹ ^ c` when `C.size + 1 ≤ n ^ c`. -/
theorem abs_pmfProb_partialHybrid_succ_sub_lt_of_add_one {U V : Set (List Bool)} {n c m L R t : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 1 ≤ n) (hc : 1 ≤ c) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) (fixed : Fin m → Fin n → Bool) (hLt : L ≤ t) (htR : t < R)
    (hRm : R ≤ m) (C : Circuit (Fin (m * n))) (hC : C.size + 1 ≤ n ^ c) :
    |pmfProb (partialHybridPMF fixed (condPMF D (langSlice U n))
        (condPMF D (langSlice V n)) L R (t + 1)) (circuitBlockEvent C) -
      pmfProb (partialHybridPMF fixed (condPMF D (langSlice U n))
        (condPMF D (langSlice V n)) L R t) (circuitBlockEvent C)| < 4 * (n : ℝ)⁻¹ ^ c :=
  abs_pmfProb_partialHybrid_succ_sub_lt_aux hn fixed hLt htR hRm C (4 * (n : ℝ)⁻¹ ^ c)
    (fun hn2 C' hsz ↦ abs_pmfProb_cond_eval_lt_four hn2 hc hUV hD C' (hsz ▸ hC))
    (fun h1 ↦ by subst h1; norm_num)

private lemma abs_partialHybrid_chain_le_mul {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) {L R i j : ℕ} (E : Set (Fin m → Fin n → Bool)) (B : ℝ)
    (hB : 0 ≤ B) (hLi : L ≤ i) (hiR : i ≤ R) (hLj : L ≤ j) (hjR : j ≤ R) (hRm : R ≤ m)
    (hstep : ∀ t, L ≤ t → t < R → |pmfProb (partialHybridPMF fixed D_U D_V L R (t + 1)) E -
        pmfProb (partialHybridPMF fixed D_U D_V L R t) E| ≤ B) :
    |pmfProb (partialHybridPMF fixed D_U D_V L R i) E -
      pmfProb (partialHybridPMF fixed D_U D_V L R j) E| ≤ (m : ℝ) * B := by
  have hmono (a d : ℕ) (ha : L ≤ a) (had : a + d ≤ R) :
      |pmfProb (partialHybridPMF fixed D_U D_V L R (a + d)) E -
        pmfProb (partialHybridPMF fixed D_U D_V L R a) E| ≤ (d : ℝ) * B := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, show ((d + 1 : ℕ) : ℝ) * B = B + (d : ℝ) * B by push_cast; ring]
      exact (abs_sub_le _ (pmfProb (partialHybridPMF fixed D_U D_V L R (a + d)) E) _).trans
        (add_le_add (hstep (a + d) (by omega) (by omega)) (ih (by omega)))
  wlog hij : i ≤ j generalizing i j with H
  · rw [abs_sub_comm]; exact H hLj hjR hLi hiR (le_of_not_ge hij)
  have hle : |pmfProb (partialHybridPMF fixed D_U D_V L R j) E -
      pmfProb (partialHybridPMF fixed D_U D_V L R i) E| ≤ ((j - i : ℕ) : ℝ) * B := by
    simpa [Nat.add_sub_of_le hij] using hmono i (j - i) hLi (by omega)
  rw [abs_sub_comm]
  exact hle.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j - i ≤ m)) hB)

/-- Multi-step hybrid indistinguishability on `[L, R]` (`≤ 8 * m * n⁻¹ ^ c`). -/
theorem abs_pmfProb_partialHybrid_sub_le {U V : Set (List Bool)} {n c m L R i j : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 1 ≤ n) (hc : 1 ≤ c) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) (fixed : Fin m → Fin n → Bool) (hLi : L ≤ i) (hiR : i ≤ R)
    (hLj : L ≤ j) (hjR : j ≤ R) (hRm : R ≤ m) (C : Circuit (Fin (m * n))) (hC : C.size ≤ n ^ c) :
    |pmfProb (partialHybridPMF fixed (condPMF D (langSlice U n))
        (condPMF D (langSlice V n)) L R i) (circuitBlockEvent C) -
      pmfProb (partialHybridPMF fixed (condPMF D (langSlice U n))
        (condPMF D (langSlice V n)) L R j) (circuitBlockEvent C)| ≤
      8 * (m : ℝ) * (n : ℝ)⁻¹ ^ c := by
  simpa [mul_left_comm, mul_assoc] using abs_partialHybrid_chain_le_mul fixed _ _ _
    (8 * (n : ℝ)⁻¹ ^ c) (by positivity) hLi hiR hLj hjR hRm fun t hLt htR ↦
      (abs_pmfProb_partialHybrid_succ_sub_lt hn hc hUV hD fixed hLt htR hRm C hC).le
/-- Multi-step hybrid indistinguishability on `[L, R]` (`≤ 4 * m * n⁻¹ ^ c`). -/
theorem abs_pmfProb_partialHybrid_sub_le_of_add_one {U V : Set (List Bool)} {n c m L R i j : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 1 ≤ n) (hc : 1 ≤ c) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) (fixed : Fin m → Fin n → Bool) (hLi : L ≤ i) (hiR : i ≤ R)
    (hLj : L ≤ j) (hjR : j ≤ R) (hRm : R ≤ m) (C : Circuit (Fin (m * n)))
    (hC : C.size + 1 ≤ n ^ c) : |pmfProb (partialHybridPMF fixed (condPMF D (langSlice U n))
        (condPMF D (langSlice V n)) L R i) (circuitBlockEvent C) -
      pmfProb (partialHybridPMF fixed (condPMF D (langSlice U n))
        (condPMF D (langSlice V n)) L R j) (circuitBlockEvent C)| ≤
      4 * (m : ℝ) * (n : ℝ)⁻¹ ^ c := by
  simpa [mul_left_comm, mul_assoc] using abs_partialHybrid_chain_le_mul fixed _ _ _
    (4 * (n : ℝ)⁻¹ ^ c) (by positivity) hLi hiR hLj hjR hRm fun t hLt htR ↦
      (abs_pmfProb_partialHybrid_succ_sub_lt_of_add_one hn hc hUV hD fixed hLt htR hRm C hC).le
/-- Hybrid indistinguishability between `hybridPMF m D_U D_V i` and `hybridPMF m D_U D_V j`. -/
theorem abs_pmfProb_hybrid_sub_le {U V : Set (List Bool)} {n c m i j : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 1 ≤ n) (hc : 1 ≤ c) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) (him : i ≤ m) (hjm : j ≤ m) (C : Circuit (Fin (m * n)))
    (hC : C.size ≤ n ^ c) :
    |pmfProb (hybridPMF m (condPMF D (langSlice U n)) (condPMF D (langSlice V n)) i)
        (circuitBlockEvent C) -
      pmfProb (hybridPMF m (condPMF D (langSlice U n)) (condPMF D (langSlice V n)) j)
        (circuitBlockEvent C)| ≤ 8 * (m : ℝ) * (n : ℝ)⁻¹ ^ c :=
  abs_pmfProb_partialHybrid_sub_le hn hc hUV hD _ (Nat.zero_le _) him
    (Nat.zero_le _) hjm le_rfl C hC

/-- Claim 2 (convex-combination form on `partialHybridPMF`): within `8 * m * n⁻¹ ^ c`. -/
theorem abs_pmfProb_partialHybrid_convex_sub_le {U V : Set (List Bool)} {n c m L R i₁ : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 1 ≤ n) (hc : 1 ≤ c) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) (fixed : Fin m → Fin n → Bool) (hLi₁ : L ≤ i₁)
    (hi₁R : i₁ ≤ R) (hRm : R ≤ m) (s : Finset ℕ) (hs : ∀ i ∈ s, L ≤ i ∧ i ≤ R) (w : ℕ → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (C : Circuit (Fin (m * n)))
    (hC : C.size ≤ n ^ c) :
    |pmfProb (partialHybridPMF fixed (condPMF D (langSlice U n))
        (condPMF D (langSlice V n)) L R i₁) (circuitBlockEvent C) -
      ∑ i ∈ s, w i * pmfProb (partialHybridPMF fixed (condPMF D (langSlice U n))
        (condPMF D (langSlice V n)) L R i) (circuitBlockEvent C)| ≤
      8 * (m : ℝ) * (n : ℝ)⁻¹ ^ c := by
  rw [abs_sub_comm]
  exact abs_sum_weights_prob_sub_le s w _ _ (8 * (m : ℝ) * (n : ℝ)⁻¹ ^ c) hw0 hw1 fun i hi ↦
    abs_pmfProb_partialHybrid_sub_le hn hc hUV hD fixed (hs i hi).1 (hs i hi).2 hLi₁ hi₁R hRm C hC
/-- Claim 2 (`limitation-lmcs.tex`, Claim 2) on `hybridPMF` over `s ⊆ [0, m]`. -/
theorem claim_second_hybrid_bound {U V : Set (List Bool)} {n c m i₁ : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 1 ≤ n) (hc : 1 ≤ c) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) (hi₁ : i₁ ≤ m) (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ m)
    (w : ℕ → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (C : Circuit (Fin (m * n)))
    (hC : C.size ≤ n ^ c) :
    |pmfProb (hybridPMF m (condPMF D (langSlice U n)) (condPMF D (langSlice V n)) i₁)
        (circuitBlockEvent C) -
      ∑ i ∈ s, w i * pmfProb (hybridPMF m (condPMF D (langSlice U n))
        (condPMF D (langSlice V n)) i) (circuitBlockEvent C)| ≤ 8 * (m : ℝ) * (n : ℝ)⁻¹ ^ c :=
  abs_pmfProb_partialHybrid_convex_sub_le hn hc hUV hD _ (Nat.zero_le _) hi₁ le_rfl s
    (fun i hi ↦ ⟨Nat.zero_le _, hs i hi⟩) w hw0 hw1 C hC
/-- Claim 2 specialization to `prodSliceCondPMF` (`D^{\otimes m}` conditioned on `W[m]`). -/
theorem claim_second_hybrid_bound_prodSlice {U V : Set (List Bool)} {n c m i₁ : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 1 ≤ n) (hc : 1 ≤ c) (hm : 2 ≤ m) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) (hi₁ : i₁ ≤ m) (C : Circuit (Fin (m * n)))
    (hC : C.size ≤ n ^ c) :
    |pmfProb (hybridPMF m (condPMF D (langSlice U n)) (condPMF D (langSlice V n)) i₁)
        (circuitBlockEvent C) - pmfProb (prodSliceCondPMF U V n m D) (circuitBlockEvent C)| ≤
      8 * (m : ℝ) * (n : ℝ)⁻¹ ^ c := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn1
  · exact (abs_pmfProb_sub_le_one _ _ _ _).trans (by
      simp only [Nat.cast_one, inv_one, one_pow, mul_one]; exact_mod_cast (by omega : 1 ≤ 8 * m))
  · obtain ⟨hw0, hw1, hconv⟩ :=
      pmfProb_prodSliceCondPMF_eq_convex_of_hard hn1 hc hm hUV hD (circuitBlockEvent C)
    rw [hconv]; exact claim_second_hybrid_bound hn hc hUV hD hi₁ (Finset.Ico 1 m)
      (fun i hi ↦ (Finset.mem_Ico.mp hi).2.le) _ hw0 hw1 C hC
/-- Claim 2 specialization to uniform averages over `I ⊆ Finset.Icc L R`. -/
theorem claim_second_hybrid_bound_uniform {U V : Set (List Bool)} {n c m L R i₁ : ℕ}
    {D : PMF (Fin n → Bool)} (hn : 1 ≤ n) (hc : 1 ≤ c) (hUV : Disjoint U V)
    (hD : IsHardSliceDist U V n c D) (fixed : Fin m → Fin n → Bool) (hLi₁ : L ≤ i₁)
    (hi₁R : i₁ ≤ R) (hRm : R ≤ m) {I : Finset ℕ} (hIne : I.Nonempty)
    (hI : ∀ i ∈ I, L ≤ i ∧ i ≤ R) (C : Circuit (Fin (m * n))) (hC : C.size ≤ n ^ c) :
    |pmfProb (partialHybridPMF fixed (condPMF D (langSlice U n))
        (condPMF D (langSlice V n)) L R i₁) (circuitBlockEvent C) -
      (I.card : ℝ)⁻¹ * ∑ i ∈ I, pmfProb (partialHybridPMF fixed (condPMF D (langSlice U n))
        (condPMF D (langSlice V n)) L R i) (circuitBlockEvent C)| ≤
      8 * (m : ℝ) * (n : ℝ)⁻¹ ^ c := by
  have hcard : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hIne.card_pos.ne'
  simpa [Finset.mul_sum] using abs_pmfProb_partialHybrid_convex_sub_le hn hc hUV hD fixed hLi₁
    hi₁R hRm I hI (fun _ ↦ (I.card : ℝ)⁻¹) (fun _ _ ↦ by positivity) (by simp [hcard]) C hC

/-! ## Most-Frequent-Value Pigeonhole and Coordinate-Block Averaging -/

/-- By averaging over a nonempty `Finset`, some element achieves at least `c / s.card`. -/
lemma exists_ge_div_card_of_sum_ge {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    {c : ℝ} (hsum : c ≤ ∑ i ∈ s, f i) : ∃ i ∈ s, c / (s.card : ℝ) ≤ f i := by
  obtain ⟨i₀, hi₀, hm⟩ := Finset.exists_max_image s f hs
  exact ⟨i₀, hi₀, (div_le_iff₀ (Nat.cast_pos.mpr hs.card_pos)).mpr
    (hsum.trans ((Finset.sum_le_sum fun i hi ↦ hm i hi).trans (by simp [mul_comm])))⟩
/-- Most-frequent-value pigeonhole on any nonempty finite value cover `B`. -/
theorem exists_mostFrequent_value {α β : Type*} [Fintype α] (D : PMF α) (E : Set α)
    (f : α → β) (B : Finset β) (hB : B.Nonempty) (hcover : ∀ x ∈ D.support, x ∈ E → f x ∈ B) :
    ∃ b ∈ B, pmfProb D E / (B.card : ℝ) ≤ pmfProb D (E ∩ f ⁻¹' {b}) := by
  refine exists_ge_div_card_of_sum_ge B hB _ (le_of_eq ?_)
  rw [← pmfProb_biUnion D B (fun b ↦ E ∩ f ⁻¹' {b})
    (fun _ _ _ _ h ↦ Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h (h1.symm.trans h2))]
  exact pmfProb_congr_support D fun x hx ↦
    ⟨fun hxE ↦ Set.mem_iUnion₂.mpr ⟨f x, hcover x hx hxE, hxE, rfl⟩,
     fun h ↦ let ⟨_, _, hxE, _⟩ := Set.mem_iUnion₂.mp h; hxE⟩
/-- Most-frequent-value pigeonhole over a nonempty finite codomain `β`. -/
theorem exists_mostFrequent_value_univ {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (D : PMF α) (E : Set α) (f : α → β) :
    ∃ b : β, pmfProb D E / (Fintype.card β : ℝ) ≤ pmfProb D (E ∩ f ⁻¹' {b}) :=
  let ⟨b, _, hb⟩ := exists_mostFrequent_value D E f Finset.univ Finset.univ_nonempty
    fun _ _ _ ↦ Finset.mem_univ _
  ⟨b, by simpa using hb⟩

/-- Support of `partialHybridPMF` lies in `W_j[m]` when `fixed` and `D_U, D_V` match slices. -/
lemma mem_support_partialHybridPMF_mem_hybridSet {U V : Set (List Bool)} {m n L R j : ℕ}
    {fixed : Fin m → Fin n → Bool} {D_U D_V : PMF (Fin n → Bool)}
    (hfixL : ∀ k : Fin m, k.val < L → List.ofFn (fixed k) ∈ U)
    (hfixR : ∀ k : Fin m, R ≤ k.val → List.ofFn (fixed k) ∈ V)
    (hDU : ∀ x ∈ D_U.support, List.ofFn x ∈ U) (hDV : ∀ x ∈ D_V.support, List.ofFn x ∈ V)
    (hLj : L ≤ j) (hjR : j ≤ R) {w : Fin m → Fin n → Bool}
    (hw : w ∈ (partialHybridPMF fixed D_U D_V L R j).support) : w ∈ hybridSet U V n m j :=
  ⟨fun k hk ↦ if hkL : k.val < L then (mem_support_partialHybridPMF_imp hw k).1 (.inl hkL) ▸
      hfixL k hkL else hDU _ ((mem_support_partialHybridPMF_imp hw k).2.1
      (Nat.not_lt.mp hkL) (hk.trans_le hjR) hk),
   fun k hk ↦ if hkR : R ≤ k.val then (mem_support_partialHybridPMF_imp hw k).1 (.inr hkR) ▸
      hfixR k hkR else hDV _ ((mem_support_partialHybridPMF_imp hw k).2.2
      (hLj.trans hk) (Nat.not_le.mp hkR) hk)⟩
/-- When `L = R`, `partialHybridPMF fixed D_U D_V L L j` reduces to `PMF.pure fixed`. -/
lemma partialHybridPMF_diag {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) (L j : ℕ) :
    partialHybridPMF fixed D_U D_V L L j = PMF.pure fixed := by
  ext w; simp only [partialHybridPMF_apply, PMF.pure_apply]
  rw [Finset.prod_congr rfl fun k _ ↦ by
    rw [partialHybridMarginals_of_not_mem _ _ _ (lt_or_ge k.val L), PMF.pure_apply]]
  split_ifs with hw
  · subst hw; simp
  · obtain ⟨k, hk⟩ : ∃ k : Fin m, w k ≠ fixed k := by by_contra! h; exact hw (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private lemma exists_mem_support_ge_of_convex {α : Type*} [Fintype α] (D : PMF α) (f : α → ℝ) :
    ∃ x₀ ∈ D.support, ∑ x : α, (D x).toReal * f x ≤ f x₀ := by
  classical
  let S := Finset.univ.filter (· ∈ D.support); obtain ⟨x, hx⟩ := D.support_nonempty
  obtain ⟨x₀, hx₀, hm⟩ :=
    Finset.exists_max_image S f ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  refine ⟨x₀, (Finset.mem_filter.mp hx₀).2,
    (Finset.sum_le_sum (g := fun y ↦ (D y).toReal * f x₀) fun y _ ↦ ?_).trans_eq ?_⟩
  · by_cases hy : y ∈ D.support
    · exact mul_le_mul_of_nonneg_left (hm y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩))
        ENNReal.toReal_nonneg
    · simp [show D y = 0 by simpa [PMF.mem_support_iff] using hy]
  · rw [← Finset.sum_mul, show ∑ y : α, (D y).toReal = 1 by
      simpa [PMF.toProbDist_apply] using D.isProbDist_toProbDist.sum_eq_one, one_mul]
private lemma pmfProb_prodPMF_split_coord {m n : ℕ} (P : Fin m → PMF (Fin n → Bool))
    (t₀ : Fin m) (E : Set (Fin m → Fin n → Bool)) : pmfProb (prodPMF P) E =
      ∑ x : Fin n → Bool, (P t₀ x).toReal *
        pmfProb (prodPMF (Function.update P t₀ (PMF.pure x))) E := by
  classical
  rw [pmfProb_prodPMF_eq_sum_otherTypes P t₀ E]
  simp_rw [pmfProb_prodPMF_eq_sum_otherTypes _ t₀ E, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun wo _ ↦ ?_; rw [pmfProb_eq_sum_ite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show otherTypeDist (fun k ↦ (Function.update P t₀ (PMF.pure x) k).toProbDist) t₀ wo =
      otherTypeDist (fun k ↦ (P k).toProbDist) t₀ wo from by
    simp only [otherTypeDist_apply]
    exact Finset.prod_congr rfl fun k _ ↦ by simp [Function.update_of_ne k.2],
    Function.update_self]
  by_cases hx : extendProfile t₀ x wo ∈ E
  · rw [pmfProb_pure_of_mem (S := {y | extendProfile t₀ y wo ∈ E}) hx]
    simp only [Set.mem_ofPred_eq, hx, ↓reduceIte]; ring
  · rw [pmfProb_pure_of_not_mem (S := {y | extendProfile t₀ y wo ∈ E}) hx]
    simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, mul_zero]
private lemma exists_fix_coord_ge_avg {m n : ℕ} (I : Finset ℕ) (t₀ : Fin m)
    (M : PMF (Fin n → Bool)) (Q₁ : ℕ → Fin m → PMF (Fin n → Bool))
    (Q₂ : ℕ → (Fin n → Bool) → Fin m → PMF (Fin n → Bool)) (hQ₁ : ∀ j ∈ I, Q₁ j t₀ = M)
    (hQ₂ : ∀ j ∈ I, ∀ x, Function.update (Q₁ j) t₀ (PMF.pure x) = Q₂ j x)
    (E : Set (Fin m → Fin n → Bool)) : ∃ x₀ ∈ M.support,
      ∑ j ∈ I, pmfProb (prodPMF (Q₁ j)) E ≤ ∑ j ∈ I, pmfProb (prodPMF (Q₂ j x₀)) E := by
  have hsum : ∑ j ∈ I, pmfProb (prodPMF (Q₁ j)) E =
      ∑ x : Fin n → Bool, (M x).toReal * ∑ j ∈ I, pmfProb (prodPMF (Q₂ j x)) E := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [pmfProb_prodPMF_split_coord (Q₁ j) t₀ E]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hQ₁ j hj, hQ₂ j hj x]
  let ⟨x₀, hx₀, hle⟩ := exists_mem_support_ge_of_convex M
    (fun x ↦ ∑ j ∈ I, pmfProb (prodPMF (Q₂ j x)) E)
  exact ⟨x₀, hx₀, hsum.le.trans hle⟩
private lemma partialHybridMarginals_update_eq {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) {L₁ R₁ L₂ R₂ j : ℕ} {t₀ : Fin m} (x : Fin n → Bool)
    (ht : t₀.val < L₂ ∨ R₂ ≤ t₀.val)
    (hother : ∀ k : Fin m, k ≠ t₀ → (k.val < L₁ ∨ R₁ ≤ k.val ↔ k.val < L₂ ∨ R₂ ≤ k.val)) :
    Function.update (partialHybridMarginals fixed D_U D_V L₁ R₁ j) t₀ (PMF.pure x) =
      partialHybridMarginals (Function.update fixed t₀ x) D_U D_V L₂ R₂ j := by
  funext k; by_cases hk : k = t₀
  · subst hk; rw [Function.update_self, partialHybridMarginals_of_not_mem _ _ _ ht,
      Function.update_self]
  · rw [Function.update_of_ne hk]; simp only [partialHybridMarginals, hother k hk,
      Function.update_of_ne hk]

/-- Prefix coordinate averaging: fixing `[L, L')` inside `D_U.support` preserves sum over `I`. -/
theorem exists_fix_prefix_ge_avg {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) {L L' R : ℕ} (hLL' : L ≤ L') (hL'R : L' ≤ R) (hRm : R ≤ m)
    (I : Finset ℕ) (hI : ∀ j ∈ I, L' ≤ j ∧ j ≤ R) (E : Set (Fin m → Fin n → Bool)) :
    ∃ fixed' : Fin m → Fin n → Bool,
      (∀ k : Fin m, (k.val < L ∨ L' ≤ k.val) → fixed' k = fixed k) ∧
      (∀ k : Fin m, L ≤ k.val → k.val < L' → fixed' k ∈ D_U.support) ∧
      (∑ j ∈ I, pmfProb (partialHybridPMF fixed D_U D_V L R j) E ≤
        ∑ j ∈ I, pmfProb (partialHybridPMF fixed' D_U D_V L' R j) E) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLL'
  induction d generalizing L fixed with
  | zero => exact ⟨fixed, fun _ _ ↦ rfl, fun _ _ _ ↦ absurd ‹_› (by omega), le_rfl⟩
  | succ d ih =>
    let t₀ : Fin m := ⟨L, by omega⟩
    obtain ⟨x₀, hx₀, hstep⟩ := exists_fix_coord_ge_avg I t₀ D_U
      (fun j ↦ partialHybridMarginals fixed D_U D_V L R j)
      (fun j x ↦ partialHybridMarginals (Function.update fixed t₀ x) D_U D_V (L + 1) R j)
      (fun j hj ↦ partialHybridMarginals_of_lt fixed D_U D_V le_rfl (show L < R by omega)
        (lt_of_lt_of_le (show L < L + (d + 1) by omega) (hI j hj).1))
      (fun _ _ x ↦ partialHybridMarginals_update_eq fixed D_U D_V x (.inl (Nat.lt_succ_self L))
        fun k hk ↦ by have : k.val ≠ L := fun h ↦ hk (Fin.ext h); omega) E
    obtain ⟨fixed', hp, hs, ht⟩ := ih (Function.update fixed t₀ x₀) (L := L + 1)
      (by omega) (by omega) (fun j hj ↦ ⟨by have := (hI j hj).1; omega, (hI j hj).2⟩)
    simp_rw [← partialHybridPMF_def] at hstep
    refine ⟨fixed', fun k hk ↦ ?_, fun k hkL hkU ↦ ?_,
      hstep.trans (by simpa [Nat.add_assoc, Nat.add_comm 1 d] using ht)⟩
    · rw [hp k (by omega), Function.update_of_ne (fun h ↦ by subst h; dsimp [t₀] at hk; omega)]
    · by_cases hk0 : k.val = L
      · rw [hp k (.inl (hk0 ▸ Nat.lt_succ_self L)), show k = t₀ from Fin.ext hk0,
          Function.update_self]; exact hx₀
      · exact hs k (by omega) (by omega)
/-- Divided-average form of `exists_fix_prefix_ge_avg`. -/
theorem exists_fix_prefix_ge_avg_div {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) {L L' R : ℕ} (hLL' : L ≤ L') (hL'R : L' ≤ R) (hRm : R ≤ m)
    (I : Finset ℕ) (hI : ∀ j ∈ I, L' ≤ j ∧ j ≤ R) (E : Set (Fin m → Fin n → Bool)) :
    ∃ fixed' : Fin m → Fin n → Bool,
      (∀ k : Fin m, (k.val < L ∨ L' ≤ k.val) → fixed' k = fixed k) ∧
      (∀ k : Fin m, L ≤ k.val → k.val < L' → fixed' k ∈ D_U.support) ∧
      ((I.card : ℝ)⁻¹ * ∑ j ∈ I, pmfProb (partialHybridPMF fixed D_U D_V L R j) E ≤
        (I.card : ℝ)⁻¹ * ∑ j ∈ I, pmfProb (partialHybridPMF fixed' D_U D_V L' R j) E) :=
  let ⟨fixed', h1, h2, h3⟩ := exists_fix_prefix_ge_avg fixed D_U D_V hLL' hL'R hRm I hI E
  ⟨fixed', h1, h2, mul_le_mul_of_nonneg_left h3 (by positivity)⟩

/-- Suffix coordinate averaging: fixing `[R', R)` inside `D_V.support` preserves sum over `I`. -/
theorem exists_fix_suffix_ge_avg {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) {L R' R : ℕ} (hLR' : L ≤ R') (hR'R : R' ≤ R) (hRm : R ≤ m)
    (I : Finset ℕ) (hI : ∀ j ∈ I, L ≤ j ∧ j ≤ R') (E : Set (Fin m → Fin n → Bool)) :
    ∃ fixed' : Fin m → Fin n → Bool,
      (∀ k : Fin m, (k.val < R' ∨ R ≤ k.val) → fixed' k = fixed k) ∧
      (∀ k : Fin m, R' ≤ k.val → k.val < R → fixed' k ∈ D_V.support) ∧
      (∑ j ∈ I, pmfProb (partialHybridPMF fixed D_U D_V L R j) E ≤
        ∑ j ∈ I, pmfProb (partialHybridPMF fixed' D_U D_V L R' j) E) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hR'R
  induction d generalizing fixed with
  | zero => exact ⟨fixed, fun _ _ ↦ rfl, fun _ _ _ ↦ absurd ‹_› (by omega), le_rfl⟩
  | succ d ih =>
    let t₀ : Fin m := ⟨R' + d, by omega⟩
    obtain ⟨x₀, hx₀, hstep⟩ := exists_fix_coord_ge_avg I t₀ D_V
      (fun j ↦ partialHybridMarginals fixed D_U D_V L (R' + (d + 1)) j)
      (fun j x ↦ partialHybridMarginals (Function.update fixed t₀ x) D_U D_V L (R' + d) j)
      (fun j hj ↦ partialHybridMarginals_of_ge fixed D_U D_V (show L ≤ R' + d by omega)
        (show R' + d < R' + (d + 1) by omega) ((hI j hj).2.trans (Nat.le_add_right R' d)))
      (fun _ _ x ↦ partialHybridMarginals_update_eq fixed D_U D_V x (.inr le_rfl)
        fun k hk ↦ by have : k.val ≠ R' + d := fun h ↦ hk (Fin.ext h); omega) E
    obtain ⟨fixed', hp, hs, ht⟩ := ih (Function.update fixed t₀ x₀) (by omega) (by omega)
    simp_rw [← partialHybridPMF_def] at hstep
    refine ⟨fixed', fun k hk ↦ ?_, fun k hkL hkU ↦ ?_, hstep.trans ht⟩
    · rw [hp k (by omega), Function.update_of_ne (fun h ↦ by subst h; dsimp [t₀] at hk; omega)]
    · by_cases hkR : k.val = R' + d
      · rw [hp k (.inr (hkR ▸ le_rfl)), show k = t₀ from Fin.ext hkR, Function.update_self]
        exact hx₀
      · exact hs k hkL (by omega)
/-- Divided-average form of `exists_fix_suffix_ge_avg`. -/
theorem exists_fix_suffix_ge_avg_div {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) {L R' R : ℕ} (hLR' : L ≤ R') (hR'R : R' ≤ R) (hRm : R ≤ m)
    (I : Finset ℕ) (hI : ∀ j ∈ I, L ≤ j ∧ j ≤ R') (E : Set (Fin m → Fin n → Bool)) :
    ∃ fixed' : Fin m → Fin n → Bool,
      (∀ k : Fin m, (k.val < R' ∨ R ≤ k.val) → fixed' k = fixed k) ∧
      (∀ k : Fin m, R' ≤ k.val → k.val < R → fixed' k ∈ D_V.support) ∧
      ((I.card : ℝ)⁻¹ * ∑ j ∈ I, pmfProb (partialHybridPMF fixed D_U D_V L R j) E ≤
        (I.card : ℝ)⁻¹ * ∑ j ∈ I, pmfProb (partialHybridPMF fixed' D_U D_V L R' j) E) :=
  let ⟨fixed', h1, h2, h3⟩ := exists_fix_suffix_ge_avg fixed D_U D_V hLR' hR'R hRm I hI E
  ⟨fixed', h1, h2, mul_le_mul_of_nonneg_left h3 (by positivity)⟩

/-! ## Unconditional Finite `(n = 2, c = 1)` Non-Vacuity Witness -/

/-- Language of Boolean strings of length at least `2` whose first two bits have `xor = true`. -/
def xorPrefixU : Set (List Bool) :=
  {s | match s with | b₀ :: b₁ :: _ => xor b₀ b₁ = true | _ => False}
/-- Definitional unfolding of `xorPrefixU`. -/
lemma xorPrefixU_def :
    xorPrefixU = {s | match s with | b₀ :: b₁ :: _ => xor b₀ b₁ = true | _ => False} := by rfl
/-- Membership characterization for `xorPrefixU`. -/
@[simp, grind =] lemma mem_xorPrefixU_iff {s : List Bool} :
    s ∈ xorPrefixU ↔ match s with | b₀ :: b₁ :: _ => xor b₀ b₁ = true | _ => False := by rfl
/-- Language of Boolean strings of length at least `2` whose first two bits have `xor = false`. -/
def xorPrefixV : Set (List Bool) :=
  {s | match s with | b₀ :: b₁ :: _ => xor b₀ b₁ = false | _ => False}
/-- Definitional unfolding of `xorPrefixV`. -/
lemma xorPrefixV_def :
    xorPrefixV = {s | match s with | b₀ :: b₁ :: _ => xor b₀ b₁ = false | _ => False} := by rfl
/-- Membership characterization for `xorPrefixV`. -/
@[simp, grind =] lemma mem_xorPrefixV_iff {s : List Bool} :
    s ∈ xorPrefixV ↔ match s with | b₀ :: b₁ :: _ => xor b₀ b₁ = false | _ => False := by rfl
/-- `xorPrefixU` and `xorPrefixV` are disjoint. -/
lemma disjoint_xorPrefix : Disjoint xorPrefixU xorPrefixV :=
  Set.disjoint_left.mpr fun s hsU hsV ↦ match s with
    | _ :: _ :: _ =>
      Bool.false_ne_true ((mem_xorPrefixV_iff.mp hsV).symm.trans (mem_xorPrefixU_iff.mp hsU))
    | [] | [_] => hsU
/-- Uniform weight `1 / 4` on `Fin 2 → Bool` is a probability distribution. -/
lemma isProbDist_uniformFinTwo : IsProbDist (fun _ : Fin 2 → Bool ↦ (1 / 4 : ℝ)) :=
  isProbDist_iff.mpr ⟨fun _ ↦ by positivity, by norm_num [Fintype.card_fun]⟩
/-- Uniform probability mass function on `Fin 2 → Bool`. -/
noncomputable def uniformFinTwoPMF : PMF (Fin 2 → Bool) := isProbDist_uniformFinTwo.toPMF
/-- Definitional unfolding of `uniformFinTwoPMF`. -/
lemma uniformFinTwoPMF_def : uniformFinTwoPMF = isProbDist_uniformFinTwo.toPMF := by rfl
/-- Real mass of `uniformFinTwoPMF` at every `x : Fin 2 → Bool` is `1 / 4`. -/
@[simp, grind =] lemma uniformFinTwoPMF_apply_toReal (x : Fin 2 → Bool) :
    (uniformFinTwoPMF x).toReal = 1 / 4 := IsProbDist.toReal_toPMF_apply _ x
/-- Every `2`-bit string belongs to `uniformFinTwoPMF.support`. -/
lemma mem_support_uniformFinTwoPMF (x : Fin 2 → Bool) : x ∈ uniformFinTwoPMF.support :=
  (PMF.mem_support_iff _ x).mpr fun h ↦ by simpa [h] using uniformFinTwoPMF_apply_toReal x

private def xorPrefixDec (target : Bool) : List Bool → Bool
  | b₀ :: b₁ :: _ => decide (xor b₀ b₁ = target)
  | _ => false
private def xorPrefixProg (target : Bool) :
    Fin 3 → Turing.TM2.Stmt (fun _ : Bool ↦ Bool) (Fin 3) (Bool × Bool)
  | 0 => .pop false (fun _ o ↦ (o.isSome, o.getD false)) (.branch Prod.fst (.goto fun _ ↦ 1)
    (.push true (fun _ ↦ false) (.load (fun _ ↦ (false, false)) .halt)))
  | 1 => .pop false (fun s o ↦ (o.isSome, xor s.2 (o.getD false))) (.branch Prod.fst
    (.push true (fun s ↦ decide (s.2 = target)) (.goto fun _ ↦ 2))
    (.push true (fun _ ↦ false) (.load (fun _ ↦ (false, false)) .halt)))
  | 2 => .pop false (fun _ o ↦ (o.isSome, false))
    (.branch Prod.fst (.goto fun _ ↦ 2) (.load (fun _ ↦ (false, false)) .halt))
private def xorCfg (l : Option (Fin 3)) (v : Bool × Bool) (u vout : List Bool) :
    Turing.TM2.Cfg (fun _ : Bool ↦ Bool) (Fin 3) (Bool × Bool) :=
  ⟨l, v, fun | false => u | true => vout⟩
private abbrev xorPrefixTM2 (target : Bool) : Turing.FinTM2 :=
  { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Fin 3, main := 0,
    σ := Bool × Bool, initialState := (false, false), m := xorPrefixProg target }
private lemma xorCfg_ext {l₁ l₂ : Option (Fin 3)} {v₁ v₂ : Bool × Bool}
    {s₁ s₂ : Bool → List Bool} (hl : l₁ = l₂) (hv : v₁ = v₂) (hs : ∀ k, s₁ k = s₂ k) :
    (⟨l₁, v₁, s₁⟩ : Turing.TM2.Cfg (fun _ : Bool ↦ Bool) (Fin 3) (Bool × Bool)) =
      ⟨l₂, v₂, s₂⟩ := by cases hl; cases hv; cases funext hs; rfl
private lemma xor_step {target : Bool} {l₁ : Option (Fin 3)} {v₁ : Bool × Bool}
    {u₁ vo₁ : List Bool} (l₂ : Option (Fin 3)) (v₂ : Bool × Bool) (u₂ vo₂ : List Bool)
    {d : Option (xorPrefixTM2 target).Cfg} {m k : ℕ} (hm : m + 1 ≤ k)
    (h2 : ∃ j ≤ m, (flip bind (Turing.TM2.step (xorPrefixProg target)))^[j]
      (some (xorCfg l₂ v₂ u₂ vo₂)) = d)
    (h1 : Turing.TM2.step (xorPrefixProg target) (xorCfg l₁ v₁ u₁ vo₁) =
      some (xorCfg l₂ v₂ u₂ vo₂) := by
      exact congrArg some (xorCfg_ext rfl rfl fun b ↦ by cases b <;> rfl)) :
    ∃ j ≤ k, (flip bind (Turing.TM2.step (xorPrefixProg target)))^[j]
      (some (xorCfg l₁ v₁ u₁ vo₁)) = d :=
  let ⟨j, _, he⟩ := h2; ⟨j + 1, by omega, by
    rw [Function.iterate_succ_apply]
    exact (congrArg ((flip bind (Turing.TM2.step (xorPrefixProg target)))^[j]) h1).trans he⟩
private lemma inP_xorPrefix (target : Bool) :
    InP (id : List Bool → List Bool) (if target then xorPrefixU else xorPrefixV) := by
  refine inP_iff.mpr ⟨xorPrefixDec target, fun s ↦ ?_, computableInPolyTime_iff.mpr
    ⟨⟨⟨xorPrefixTM2 target, Equiv.refl Bool, Equiv.refl Bool⟩, Polynomial.X + Polynomial.C 1,
      fun s ↦ ?_⟩⟩⟩
  · rcases s with _ | ⟨b₀, _ | ⟨b₁, xs⟩⟩ <;> cases target <;> simp [xorPrefixDec]
  · have hdrain (u : List Bool) (v : Bool × Bool) (res : Bool) : ∃ k ≤ u.length + 1,
        (flip bind (Turing.TM2.step (xorPrefixProg target)))^[k]
          (some (xorCfg (some 2) v u [res])) = some (xorCfg none (false, false) [] [res]) := by
      induction u generalizing v with
      | nil => exact ⟨1, le_rfl, congrArg some (xorCfg_ext rfl rfl fun b ↦ by cases b <;> rfl)⟩
      | cons _ as ih => exact xor_step (some 2) (true, false) as [res] le_rfl (ih (true, false))
    have hrun : ∃ k ≤ Polynomial.eval s.length (Polynomial.X + Polynomial.C 1),
        (flip bind (Turing.TM2.step (xorPrefixProg target)))^[k]
          (some (xorCfg (some 0) (false, false) s [])) =
          some (xorCfg none (false, false) [] [xorPrefixDec target s]) := by
      rcases s with _ | ⟨b₀, _ | ⟨b₁, xs⟩⟩
      · exact ⟨1, by simp, congrArg some (xorCfg_ext rfl rfl fun b ↦ by cases b <;> rfl)⟩
      · exact xor_step (some 1) (true, b₀) [] [] (by simp)
          (xor_step none (false, false) [] [false] le_rfl ⟨0, le_rfl, rfl⟩)
      · exact xor_step (some 1) (true, b₀) (b₁ :: xs) [] (by simp)
          (xor_step (some 2) (true, xor b₀ b₁) xs [xorPrefixDec target (b₀ :: b₁ :: xs)]
            le_rfl (hdrain xs (true, xor b₀ b₁) _))
    refine ⟨⟨Classical.choose hrun, ?_⟩, (Classical.choose_spec hrun).1⟩
    change (flip bind (Turing.TM2.step (xorPrefixProg target)))^[Classical.choose hrun]
      (some (Turing.initList (xorPrefixTM2 target) (List.map id s))) =
      some (Turing.haltList (xorPrefixTM2 target) (List.map id (encodeBool _)))
    rw [List.map_id, List.map_id,
      show Turing.initList (xorPrefixTM2 target) s = xorCfg (some 0) (false, false) s [] from
        xorCfg_ext rfl rfl fun b ↦ by cases b <;> rfl,
      show Turing.haltList (xorPrefixTM2 target) (encodeBool (xorPrefixDec target s)) =
        xorCfg none (false, false) [] [xorPrefixDec target s] from
        xorCfg_ext rfl rfl fun b ↦ by cases b <;> rfl]
    exact (Classical.choose_spec hrun).2

private abbrev TT := Bool × Bool × Bool × Bool
private def ttOf (f : (Fin 2 → Bool) → Bool) : TT :=
  (f ![false, false], f ![false, true], f ![true, false], f ![true, true])
private def ttNot (a : TT) : TT := (!a.1, !a.2.1, !a.2.2.1, !a.2.2.2)
private def ttOp (op : Bool → Bool → Bool) (a b : TT) : TT :=
  (op a.1 b.1, op a.2.1 b.2.1, op a.2.2.1 b.2.2.1, op a.2.2.2 b.2.2.2)
private def stageList : ℕ → List TT
  | 0 => [(false, false, false, false), (true, true, true, true),
          (false, false, true, true), (false, true, false, true)]
  | k + 1 => let L := stageList k
    (L ++ L.map ttNot ++ L.flatMap fun a ↦
      L.map (ttOp (· && ·) a) ++ L.map (ttOp (· || ·) a)).eraseDups
private lemma stageList_mono {a b : ℕ} (hab : a ≤ b) : ∀ t ∈ stageList a, t ∈ stageList b := by
  induction hab with
  | refl => exact fun _ h ↦ h
  | step _ ih => exact fun t ht ↦
      List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_append_left _ (ih t ht)))
private lemma ttOf_wire_mem_of_le (C : Circuit (Fin 2)) (m k : ℕ) (hkm : k ≤ m) (hk : k ≤ C.size)
    (hgate : ∀ j : Fin C.size, j.val < m → ttOf (fun x ↦ C.gateVal x j) ∈ stageList m)
    (w : Wire (Fin 2) k) : ttOf (fun x ↦ Wire.evalVal (B := Bool) x
      (fun j ↦ C.gateVal x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) w) ∈ stageList m := by
  cases w with
  | const b =>
    cases b <;> exact stageList_mono (Nat.zero_le m) _
      (by simp only [ttOf, Wire.evalVal_const_bool]; decide)
  | input y =>
    fin_cases y <;> exact stageList_mono (Nat.zero_le m) _
      (by simp only [ttOf, Wire.evalVal_input]; decide)
  | gate j => exact hgate ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ (lt_of_lt_of_le j.isLt hkm)
private lemma ttOf_gateVal_mem (C : Circuit (Fin 2)) (m : ℕ) (hm : m ≤ C.size) :
    ∀ j : Fin C.size, j.val < m → ttOf (fun x ↦ C.gateVal x j) ∈ stageList m := by
  induction m with
  | zero => exact fun j hj ↦ absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    intro j hj; have ih' := ih (Nat.le_of_succ_le hm)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact stageList_mono (Nat.le_succ m) _ (ih' j hlt)
    · let prev (x : Fin 2 → Bool) : Fin j.val → Bool :=
        fun i ↦ C.gateVal x ⟨i.val, lt_trans i.isLt j.isLt⟩
      have hgm (w) : ttOf (fun x ↦ Wire.evalVal (B := Bool) x (prev x) w) ∈ stageList m :=
        ttOf_wire_mem_of_le C m j.val heq.le j.isLt.le ih' w
      rw [show (fun x ↦ C.gateVal x j) = fun x ↦ Gate.evalVal (B := Bool) x (prev x)
        (C.gates j) from funext fun x ↦ Circuit.gateVal_eq C x j]
      refine List.mem_eraseDups.mpr ?_; cases C.gates j with
      | compl w => exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, hgm w, by simp [ttOf, ttNot, Gate.evalVal_compl]⟩))
      | inf w₁ w₂ => exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hgm w₁,
          List.mem_append_left _ (List.mem_map.mpr ⟨_, hgm w₂, by simp [ttOf, ttOp]⟩)⟩)
      | sup w₁ w₂ => exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hgm w₁,
          List.mem_append_right _ (List.mem_map.mpr ⟨_, hgm w₂, by simp [ttOf, ttOp]⟩)⟩)

/-- No Boolean circuit on `2` inputs with at most `2` gates computes `xor (x 0) (x 1)`. -/
theorem not_eval_eq_xor_of_size_le_two (C : Circuit (Fin 2)) (hC : C.size ≤ 2) :
    ∃ x : Fin 2 → Bool, C.eval x ≠ xor (x 0) (x 1) := by
  have htt : ttOf C.eval ∈ stageList 2 := stageList_mono hC _ <| by
    simpa [show (fun x ↦ Wire.evalVal (B := Bool) x (fun j ↦ C.gateVal x j) C.output) = C.eval
      from funext fun x ↦ by rw [Circuit.eval_def, Circuit.wireVal_def]] using
      ttOf_wire_mem_of_le C C.size C.size le_rfl le_rfl
        (ttOf_gateVal_mem C C.size le_rfl) C.output
  by_contra! hall; exact (by decide : (false, true, true, false) ∉ stageList 2)
    ((show ttOf C.eval = (false, true, true, false) by simp only [ttOf, hall]; decide) ▸ htt)

/-- Unconditional finite `(n = 2, c = 1)` witness satisfying `IsHardSliceDist`. -/
theorem exists_finite_hardSliceDist_witness : ∃ (U V : Set (List Bool)) (D : PMF (Fin 2 → Bool)),
    InNP (id : List Bool → List Bool) U ∧ InNP (id : List Bool → List Bool) V ∧ Disjoint U V ∧
      IsHardSliceDist U V 2 1 D := by
  refine ⟨xorPrefixU, xorPrefixV, uniformFinTwoPMF, (inP_xorPrefix true).inNP,
    (inP_xorPrefix false).inNP, disjoint_xorPrefix, fun x _ ↦ ?_, fun C hC ↦ ?_⟩
  · rw [show List.ofFn x = [x 0, x 1] from rfl, mem_xorPrefixU_iff, mem_xorPrefixV_iff]
    cases x 0 <;> cases x 1 <;> decide
  · obtain ⟨x₀, hx₀⟩ := not_eval_eq_xor_of_size_le_two C (by simpa using hC)
    have hnot : x₀ ∉ circuitSepEvent xorPrefixU xorPrefixV 2 C := by
      rw [mem_circuitSepEvent_iff, show List.ofFn x₀ = [x₀ 0, x₀ 1] from rfl]
      simp only [mem_xorPrefixU_iff, mem_xorPrefixV_iff]
      rintro (⟨hU, hC0⟩ | ⟨hV, hC0⟩) <;>
        exact hx₀ (hC0.trans (by first | exact hU.symm | exact hV.symm))
    have hsing : pmfProb uniformFinTwoPMF {x₀} = 1 / 4 := by
      classical
      rw [pmfProb_eq_sum_ite, Finset.sum_eq_single x₀ (fun _ _ hy ↦ by simp [hy]) (by simp)]
      simp
    have hmono := hsing ▸ pmfProb_mono uniformFinTwoPMF
      (Set.singleton_subset_iff.mpr hnot : {x₀} ⊆ (circuitSepEvent xorPrefixU xorPrefixV 2 C)ᶜ)
    have hcompl := pmfProb_add_compl uniformFinTwoPMF (circuitSepEvent xorPrefixU xorPrefixV 2 C)
    rw [circuitSepProb_def]; norm_num at hcompl hmono ⊢; linarith

end Papers.arxiv_2004_02448
