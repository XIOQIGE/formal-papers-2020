module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongxin Li, Bo Sun, Yue Chen, Zixin Ye,
   Steven H. Low, Adam Wierman, "Learning-Based Predictive Control via Real-Time Aggregate
   Flexibility", arXiv:2012.11261 (updated 2022-05-31), https://arxiv.org/abs/2012.11261, DOI:
   https://doi.org/10.1109/TSG.2021.3094719. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Core Definitions for Real-Time Aggregate Flexibility and Penalized Predictive Control

Core mathematical definitions and measure-splitting primitives for the aggregator–operator
closed-loop control framework, maximum entropy feedback (MEF), and penalized predictive control
(PPC).

## Main declarations

- Prefix/suffix decompositions (`prefixVec`, `suffixVec`, `joinVec`) and volume-preserving
  measurable equivalences (`splitEquiv`, `splitStepEquiv`, `prefixStepEquiv`).
- Aggregator state trajectory (`stateTraj`) and feasible action trajectory sets (`feasibleSet`,
  `feasibleSetOffline`, `subsequentSet`), together with measurability and Tonelli recursion for
  subsequent-set Lebesgue measures (`measurableSet_subsequentSet`,
  `measurable_volume_subsequentSet`, `lintegral_volume_subsequentSet_snoc`).
- Explicit MEF conditional density (`mefDensity`), joint and prefix densities
  (`prefixJointDensity`, `jointDensity`, `jointMeasure`), valid conditional density families
  (`IsValidCondDensity`), differential conditional entropy (`condDiffEntropy`), and positive-section
  core (`positiveCore`).
- Extended-real PPC stage and total penalized objectives (`ppcStageObj`, `penalizedTotalObj`,
  `IsPPCTrajectory`), negative log-volume barrier (`negLogSubVol`), and optimal cost-to-go
  (`costToGo`, `costToGoReal`).

## Source correspondence

Formalizes the core definitions from `bare_jrnl.tex`
(`arXiv:2012.11261`), Sections II, III, and V (`eq:system`, `eq:offline`, `sec:def_of_feedback`,
`eq:af1`–`eq:af3`, `def:MEF`, `eq:optimal`, `eq:unconstrained`, `eq:PPC`, `alg:PPC`, eq. (19)
`eq:sc1`).

## Formalization notes

In Section III-A, continuous flexibility feedback densities are required to map into `[0, ∞)`
rather than `[0, 1]` (since densities on subsets of measure `< 1` necessarily take values `> 1`);
see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2012_11261

open MeasureTheory ENNReal

public section

/-! ### Prefix, suffix, and concatenation maps on finite trajectories -/

/-- The length-`k` prefix `(u_0, …, u_{k-1})` of a length-`T` trajectory `u`. -/
def prefixVec {α : Type*} {T : ℕ} (k : ℕ) (hk : k ≤ T) (u : Fin T → α) : Fin k → α :=
  fun i ↦ u ⟨i.1, lt_of_lt_of_le i.2 hk⟩

/-- Unfolding lemma for `prefixVec`. -/
theorem prefixVec_def {α : Type*} {T : ℕ} (k : ℕ) (hk : k ≤ T) (u : Fin T → α) :
    prefixVec k hk u = fun i ↦ u ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := by rfl

@[simp]
theorem prefixVec_apply {α : Type*} {T : ℕ} (k : ℕ) (hk : k ≤ T) (u : Fin T → α) (i : Fin k) :
    prefixVec k hk u i = u ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := by rfl

/-- The length-`(T - k)` suffix `(u_k, …, u_{T-1})` of a length-`T` trajectory `u`. -/
def suffixVec {α : Type*} {T : ℕ} (k : ℕ) (hk : k ≤ T) (u : Fin T → α) : Fin (T - k) → α :=
  fun i ↦ u ⟨k + i.1, by omega⟩

/-- Unfolding lemma for `suffixVec`. -/
theorem suffixVec_def {α : Type*} {T : ℕ} (k : ℕ) (hk : k ≤ T) (u : Fin T → α) :
    suffixVec k hk u = fun i ↦ u ⟨k + i.1, by omega⟩ := by rfl

@[simp]
theorem suffixVec_apply {α : Type*} {T : ℕ} (k : ℕ) (hk : k ≤ T) (u : Fin T → α)
    (i : Fin (T - k)) :
    suffixVec k hk u i = u ⟨k + i.1, by omega⟩ := by rfl

/-- Concatenate a length-`k` prefix and a length-`(T - k)` suffix into a length-`T` trajectory. -/
def joinVec {α : Type*} {T : ℕ} (k : ℕ) (hk : k ≤ T)
    (p : (Fin k → α) × (Fin (T - k) → α)) : Fin T → α :=
  fun i ↦ if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩

/-- Unfolding lemma for `joinVec`. -/
theorem joinVec_def {α : Type*} {T : ℕ} (k : ℕ) (hk : k ≤ T)
    (p : (Fin k → α) × (Fin (T - k) → α)) :
    joinVec k hk p = fun i ↦ if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩ := by
  rfl

theorem joinVec_apply_lt {α : Type*} {T : ℕ} (k : ℕ) (hk : k ≤ T)
    (x : Fin k → α) (y : Fin (T - k) → α) {i : Fin T} (hi : i.1 < k) :
    joinVec k hk (x, y) i = x ⟨i.1, hi⟩ := by
  simp [joinVec_def, hi]

theorem joinVec_apply_ge {α : Type*} {T : ℕ} (k : ℕ) (hk : k ≤ T)
    (x : Fin k → α) (y : Fin (T - k) → α) {i : Fin T} (hi : k ≤ i.1) :
    joinVec k hk (x, y) i = y ⟨i.1 - k, by omega⟩ := by
  have hnot : ¬ i.1 < k := Nat.not_lt.mpr hi
  simp [joinVec_def, hnot]

@[simp]
theorem prefixVec_joinVec {α : Type*} {T : ℕ} (k : ℕ) (hk : k ≤ T)
    (x : Fin k → α) (y : Fin (T - k) → α) :
    prefixVec k hk (joinVec k hk (x, y)) = x := by
  funext i
  exact joinVec_apply_lt k hk x y i.2

@[simp]
theorem suffixVec_joinVec {α : Type*} {T : ℕ} (k : ℕ) (hk : k ≤ T)
    (x : Fin k → α) (y : Fin (T - k) → α) :
    suffixVec k hk (joinVec k hk (x, y)) = y := by
  funext i
  rw [suffixVec_apply, joinVec_apply_ge k hk x y (Nat.le_add_right k i.1)]
  congr 1
  ext
  simp

@[simp]
theorem joinVec_prefixVec_suffixVec {α : Type*} {T : ℕ} (k : ℕ) (hk : k ≤ T) (u : Fin T → α) :
    joinVec k hk (prefixVec k hk u, suffixVec k hk u) = u := by
  funext i
  by_cases hi : i.1 < k
  · rw [joinVec_apply_lt k hk _ _ hi, prefixVec_apply]
  · rw [joinVec_apply_ge k hk _ _ (Nat.le_of_not_lt hi), suffixVec_apply]
    congr 1
    ext
    dsimp
    omega

@[simp]
theorem prefixVec_prefixVec {α : Type*} {T : ℕ} {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ T)
    (u : Fin T → α) :
    prefixVec j hjk (prefixVec k hk u) = prefixVec j (le_trans hjk hk) u := by rfl

@[simp]
theorem prefixVec_snoc {α : Type*} {k : ℕ} (uPrev : Fin k → α) (a : α) :
    prefixVec k (Nat.le_succ k) (Fin.snoc uPrev a) = uPrev := by
  funext i
  have hcast : (⟨i.1, lt_of_lt_of_le i.2 (Nat.le_succ k)⟩ : Fin (k + 1)) = i.castSucc := by
    ext; rfl
  rw [prefixVec_apply, hcast, Fin.snoc_castSucc]

@[simp]
theorem snoc_last_eq {α : Type*} {k : ℕ} (uPrev : Fin k → α) (a : α) :
    (Fin.snoc uPrev a : Fin (k + 1) → α) ⟨k, Nat.lt_succ_self k⟩ = a := by
  have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := by ext; rfl
  rw [hlast]
  exact Fin.snoc_last (α := fun _ ↦ α) a uPrev

@[simp]
theorem snoc_prefixVec_apply {α : Type*} {T : ℕ} (t : Fin T) (u : Fin T → α) :
    Fin.snoc (prefixVec t.1 t.2.le u) (u t) = prefixVec (t.1 + 1) t.2 u := by
  funext i
  by_cases hi : i.1 < t.1
  · have hcast : i = Fin.castSucc ⟨i.1, hi⟩ := by ext; rfl
    rw [hcast, Fin.snoc_castSucc, prefixVec_apply, prefixVec_apply]
    rfl
  · have heq : i = Fin.last t.1 := by ext; dsimp; omega
    rw [heq, Fin.snoc_last, prefixVec_apply]
    rfl

/-- Prefix projection `prefixVec k hk` is measurable. -/
theorem measurable_prefixVec {α : Type*} [MeasurableSpace α] {T : ℕ} (k : ℕ) (hk : k ≤ T) :
    Measurable (prefixVec (α := α) k hk) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin T)

/-- Suffix projection `suffixVec k hk` is measurable. -/
theorem measurable_suffixVec {α : Type*} [MeasurableSpace α] {T : ℕ} (k : ℕ) (hk : k ≤ T) :
    Measurable (suffixVec (α := α) k hk) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨k + i.1, by omega⟩ : Fin T)

/-- Concatenation `joinVec k hk` is measurable. -/
theorem measurable_joinVec {α : Type*} [MeasurableSpace α] {T : ℕ} (k : ℕ) (hk : k ≤ T) :
    Measurable (joinVec (α := α) k hk) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i.1 < k
  · have hfun : (fun p : (Fin k → α) × (Fin (T - k) → α) ↦ joinVec k hk p i) =
        fun p ↦ p.1 ⟨i.1, hi⟩ := funext fun p ↦ joinVec_apply_lt k hk p.1 p.2 hi
    rw [hfun]
    exact (measurable_pi_apply (⟨i.1, hi⟩ : Fin k)).comp measurable_fst
  · have hfun : (fun p : (Fin k → α) × (Fin (T - k) → α) ↦ joinVec k hk p i) =
        fun p ↦ p.2 ⟨i.1 - k, by omega⟩ :=
      funext fun p ↦ joinVec_apply_ge k hk p.1 p.2 (Nat.le_of_not_lt hi)
    rw [hfun]
    exact (measurable_pi_apply (⟨i.1 - k, by omega⟩ : Fin (T - k))).comp measurable_snd

/-- Measurable equivalence splitting `Fin T → α` into `(Fin k → α) × (Fin (T - k) → α)`. -/
def splitEquiv {α : Type*} [MeasurableSpace α] {T : ℕ} (k : ℕ) (hk : k ≤ T) :
    (Fin T → α) ≃ᵐ (Fin k → α) × (Fin (T - k) → α) where
  toFun u := (prefixVec k hk u, suffixVec k hk u)
  invFun := joinVec k hk
  left_inv := joinVec_prefixVec_suffixVec k hk
  right_inv p := Prod.ext (prefixVec_joinVec k hk p.1 p.2) (suffixVec_joinVec k hk p.1 p.2)
  measurable_toFun := (measurable_prefixVec k hk).prodMk (measurable_suffixVec k hk)
  measurable_invFun := measurable_joinVec k hk

@[simp]
theorem splitEquiv_apply {α : Type*} [MeasurableSpace α] {T : ℕ} (k : ℕ) (hk : k ≤ T)
    (u : Fin T → α) :
    splitEquiv k hk u = (prefixVec k hk u, suffixVec k hk u) := by rfl

@[simp]
theorem splitEquiv_symm_apply {α : Type*} [MeasurableSpace α] {T : ℕ} (k : ℕ) (hk : k ≤ T)
    (p : (Fin k → α) × (Fin (T - k) → α)) :
    (splitEquiv k hk).symm p = joinVec k hk p := by rfl

/-- Measurable equivalence peeling off the first coordinate of a suffix `Fin (T - t) → α`. -/
def splitStepEquiv {α : Type*} [MeasurableSpace α] {T : ℕ} (t : Fin T) :
    (Fin (T - t.1) → α) ≃ᵐ α × (Fin (T - (t.1 + 1)) → α) where
  toFun v := (v ⟨0, by omega⟩, fun i ↦ v ⟨i.1 + 1, by omega⟩)
  invFun p i := if h : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
  left_inv v := by
    funext i
    by_cases h : i.1 = 0
    · simp only [h, dite_true]
      congr 1
      ext
      exact h.symm
    · simp only [h, dite_false]
      congr 1
      ext
      dsimp
      omega
  right_inv p := by
    ext
    · simp
    · rename_i i
      simp
  measurable_toFun :=
    (measurable_pi_apply (⟨0, by omega⟩ : Fin (T - t.1))).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1 + 1, by omega⟩ : Fin (T - t.1)))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    change Measurable fun p : α × (Fin (T - (t.1 + 1)) → α) ↦
      if h : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
    by_cases h : i.1 = 0
    · have hfun : (fun p : α × (Fin (T - (t.1 + 1)) → α) ↦
          if h' : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩) = Prod.fst :=
        funext fun p ↦ by simp [h]
      rw [hfun]
      exact measurable_fst
    · have hfun : (fun p : α × (Fin (T - (t.1 + 1)) → α) ↦
          if h' : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩) =
          fun p ↦ p.2 ⟨i.1 - 1, by omega⟩ :=
        funext fun p ↦ by simp [h]
      rw [hfun]
      exact (measurable_pi_apply (⟨i.1 - 1, by omega⟩ : Fin (T - (t.1 + 1)))).comp measurable_snd

@[simp]
theorem splitStepEquiv_apply {α : Type*} [MeasurableSpace α] {T : ℕ} (t : Fin T)
    (v : Fin (T - t.1) → α) :
    splitStepEquiv t v = (v ⟨0, by omega⟩, fun i ↦ v ⟨i.1 + 1, by omega⟩) := by rfl

@[simp]
theorem splitStepEquiv_symm_apply {α : Type*} [MeasurableSpace α] {T : ℕ} (t : Fin T)
    (p : α × (Fin (T - (t.1 + 1)) → α)) (i : Fin (T - t.1)) :
    (splitStepEquiv t).symm p i = if h : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩ := by rfl

/-- Appending `u` to the prefix `uPrev` before joining with `w` agrees with prepending `u` to `w`
via `(splitStepEquiv t).symm` before joining with `uPrev`. -/
theorem joinVec_snoc_eq {α : Type*} [MeasurableSpace α] {T : ℕ} (t : Fin T)
    (uPrev : Fin t.1 → α) (u : α) (w : Fin (T - (t.1 + 1)) → α) :
    joinVec (t.1 + 1) t.2 (Fin.snoc uPrev u, w) =
      joinVec t.1 t.2.le (uPrev, (splitStepEquiv t).symm (u, w)) := by
  funext i
  by_cases h1 : i.1 < t.1
  · rw [joinVec_apply_lt (t.1 + 1) t.2 _ _ (by omega), joinVec_apply_lt t.1 t.2.le _ _ h1]
    have hcast : (⟨i.1, by omega⟩ : Fin (t.1 + 1)) = Fin.castSucc ⟨i.1, h1⟩ := by ext; rfl
    rw [hcast, Fin.snoc_castSucc]
  · by_cases h2 : i.1 = t.1
    · rw [joinVec_apply_lt (t.1 + 1) t.2 _ _ (by omega),
        joinVec_apply_ge t.1 t.2.le _ _ (by omega)]
      have hlast : (⟨i.1, by omega⟩ : Fin (t.1 + 1)) = Fin.last t.1 := by ext; exact h2
      rw [hlast, Fin.snoc_last, splitStepEquiv_symm_apply]
      have hsub : i.1 - t.1 = 0 := by omega
      simp [hsub]
    · rw [joinVec_apply_ge (t.1 + 1) t.2 _ _ (by omega),
        joinVec_apply_ge t.1 t.2.le _ _ (by omega), splitStepEquiv_symm_apply]
      have hsub : i.1 - t.1 ≠ 0 := by omega
      simp only [hsub, ↓reduceDIte]
      congr 1

/-- Measurable equivalence splitting `Fin (k + 1) → α` into `(Fin k → α) × α`. -/
def prefixStepEquiv {α : Type*} [MeasurableSpace α] (k : ℕ) :
    (Fin (k + 1) → α) ≃ᵐ (Fin k → α) × α where
  toFun u := (prefixVec k (Nat.le_succ k) u, u ⟨k, Nat.lt_succ_self k⟩)
  invFun p := Fin.snoc p.1 p.2
  left_inv u := by
    funext i
    dsimp only
    by_cases hi : i.1 < k
    · have hcast : i = Fin.castSucc ⟨i.1, hi⟩ := by ext; rfl
      rw [hcast, Fin.snoc_castSucc, prefixVec_apply]
      rfl
    · have hlast : i = Fin.last k := by ext; dsimp; omega
      rw [hlast, Fin.snoc_last]
      rfl
  right_inv p := Prod.ext (prefixVec_snoc p.1 p.2) (snoc_last_eq p.1 p.2)
  measurable_toFun :=
    (measurable_prefixVec k (Nat.le_succ k)).prodMk
      (measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    change Measurable fun p : (Fin k → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (k + 1) → α) i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hfun : (fun p : (Fin k → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (k + 1) → α) (Fin.last k)) =
          Prod.snd := funext fun p ↦ Fin.snoc_last (α := fun _ ↦ α) p.2 p.1
      rw [hfun]
      exact measurable_snd
    · have hfun : (fun p : (Fin k → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (k + 1) → α) j.castSucc) =
          fun p ↦ p.1 j := funext fun p ↦ Fin.snoc_castSucc (α := fun _ ↦ α) p.2 p.1 j
      rw [hfun]
      exact (measurable_pi_apply j).comp measurable_fst

@[simp]
theorem prefixStepEquiv_apply {α : Type*} [MeasurableSpace α] (k : ℕ) (u : Fin (k + 1) → α) :
    prefixStepEquiv k u = (prefixVec k (Nat.le_succ k) u, u ⟨k, Nat.lt_succ_self k⟩) := by rfl

@[simp]
theorem prefixStepEquiv_symm_apply {α : Type*} [MeasurableSpace α] (k : ℕ)
    (p : (Fin k → α) × α) :
    (prefixStepEquiv k).symm p = Fin.snoc p.1 p.2 := by rfl

/-- `splitEquiv k hk` preserves Lebesgue product measure `volume`. -/
theorem volume_preserving_splitEquiv {T : ℕ} (k : ℕ) (hk : k ≤ T) :
    MeasurePreserving (splitEquiv (α := ℝ) k hk) volume (volume.prod volume) := by
  let e : Fin k ⊕ Fin (T - k) ≃ Fin T :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin T ↦ ℝ) e).symm volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin T ↦ ℝ) e).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (T - k) ↦ ℝ))
      volume (volume.prod volume) :=
    volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (T - k) ↦ ℝ)
  have hcomp := h2.comp h1
  have hfun : (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (T - k) ↦ ℝ) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : Fin T ↦ ℝ) e).symm) =
      splitEquiv (α := ℝ) k hk := by
    funext u
    ext i
    · change u (e (Sum.inl i)) = u ⟨i.1, _⟩
      rfl
    · change u (e (Sum.inr i)) = u ⟨k + i.1, _⟩
      rfl
  rwa [hfun] at hcomp

/-- `splitStepEquiv t` preserves Lebesgue product measure `volume`. -/
theorem volume_preserving_splitStepEquiv {T : ℕ} (t : Fin T) :
    MeasurePreserving (splitStepEquiv (α := ℝ) t) volume (volume.prod volume) := by
  have hsub : (T - (t.1 + 1)) + 1 = T - t.1 := by omega
  let e : Fin ((T - (t.1 + 1)) + 1) ≃ Fin (T - t.1) := finCongr hsub
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (T - t.1) ↦ ℝ) e).symm volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (T - t.1) ↦ ℝ) e).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((T - (t.1 + 1)) + 1) ↦ ℝ) 0)
      volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin ((T - (t.1 + 1)) + 1) ↦ ℝ) 0
  have hcomp := h2.comp h1
  have hfun : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((T - (t.1 + 1)) + 1) ↦ ℝ) 0 ∘
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (T - t.1) ↦ ℝ) e).symm) =
      splitStepEquiv (α := ℝ) t := by
    funext v
    ext
    · change v (e 0) = v ⟨0, _⟩
      rfl
    · rename_i i
      change v (e (Fin.succ i)) = v ⟨i.1 + 1, _⟩
      rfl
  rwa [hfun] at hcomp

/-- `prefixStepEquiv k` preserves Lebesgue product measure `volume`. -/
theorem volume_preserving_prefixStepEquiv (k : ℕ) :
    MeasurePreserving (prefixStepEquiv (α := ℝ) k) volume (volume.prod volume) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k))
      volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
  have h2 : MeasurePreserving (Prod.swap : ℝ × (Fin k → ℝ) → (Fin k → ℝ) × ℝ)
      (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have hcomp := h2.comp h1
  have hfun : ((Prod.swap : ℝ × (Fin k → ℝ) → (Fin k → ℝ) × ℝ) ∘
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)) =
      prefixStepEquiv (α := ℝ) k := by
    funext u
    ext
    · rename_i i
      change u ((Fin.last k).succAbove i) = u ⟨i.1, _⟩
      simp [Fin.succAbove_last]
      rfl
    · rfl
  rwa [hfun] at hcomp

/-! ### Aggregator dynamics and feasible action trajectories -/

/-- The aggregator state trajectory `x_0, x_1, …, x_T` induced by initial state `x₀`,
transition maps `f_t`, and action trajectory `u`. -/
def stateTraj {T m : ℕ}
    (f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : Fin m → ℝ) (u : Fin T → ℝ) : Fin (T + 1) → (Fin m → ℝ) :=
  Fin.induction x₀ (fun t x ↦ f t x (u t))

/-- Unfolding lemma for `stateTraj`. -/
theorem stateTraj_def {T m : ℕ}
    (f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : Fin m → ℝ) (u : Fin T → ℝ) :
    stateTraj f x₀ u = Fin.induction x₀ (fun t x ↦ f t x (u t)) := by rfl

@[simp]
theorem stateTraj_zero {T m : ℕ}
    (f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : Fin m → ℝ) (u : Fin T → ℝ) :
    stateTraj f x₀ u 0 = x₀ := by
  rw [stateTraj_def, Fin.induction_zero]

@[simp]
theorem stateTraj_succ {T m : ℕ}
    (f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : Fin m → ℝ) (u : Fin T → ℝ) (t : Fin T) :
    stateTraj f x₀ u t.succ = f t (stateTraj f x₀ u t.castSucc) (u t) := by
  exact Fin.induction_succ (motive := fun _ ↦ Fin m → ℝ) x₀ (fun s x ↦ f s x (u s)) t

/-- The set `S ⊆ U^T` of feasible action trajectories under time-varying, time-coupling
state constraints `X_t(x_{<t}, u_{<t})` (for `t : Fin (T + 1)`) and action constraints
`U_t(x_{<t}, u_{<t})` (for `t : Fin T`). -/
def feasibleSet {T m : ℕ} (U : Set ℝ)
    (f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : Fin m → ℝ)
    (X : (t : Fin (T + 1)) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set (Fin m → ℝ))
    (Uc : (t : Fin T) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set ℝ) :
    Set (Fin T → ℝ) :=
  { u | (∀ t : Fin T, u t ∈ U) ∧
    (∀ t : Fin (T + 1),
      stateTraj f x₀ u t ∈
        X t (prefixVec t.1 (Nat.le_of_lt t.2) (stateTraj f x₀ u))
            (prefixVec t.1 (Nat.lt_succ_iff.mp t.2) u)) ∧
    (∀ t : Fin T,
      u t ∈ Uc t (prefixVec t.1 (Nat.le_succ_of_le t.2.le) (stateTraj f x₀ u))
                 (prefixVec t.1 t.2.le u)) }

/-- Unfolding lemma for `feasibleSet`. -/
theorem feasibleSet_def {T m : ℕ} (U : Set ℝ)
    (f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : Fin m → ℝ)
    (X : (t : Fin (T + 1)) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set (Fin m → ℝ))
    (Uc : (t : Fin T) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set ℝ) :
    feasibleSet U f x₀ X Uc =
      { u | (∀ t : Fin T, u t ∈ U) ∧
        (∀ t : Fin (T + 1),
          stateTraj f x₀ u t ∈
            X t (prefixVec t.1 (Nat.le_of_lt t.2) (stateTraj f x₀ u))
                (prefixVec t.1 (Nat.lt_succ_iff.mp t.2) u)) ∧
        (∀ t : Fin T,
          u t ∈ Uc t (prefixVec t.1 (Nat.le_succ_of_le t.2.le) (stateTraj f x₀ u))
                     (prefixVec t.1 t.2.le u)) } := by rfl

@[simp]
theorem mem_feasibleSet_iff {T m : ℕ} {U : Set ℝ}
    {f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ)}
    {x₀ : Fin m → ℝ}
    {X : (t : Fin (T + 1)) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set (Fin m → ℝ)}
    {Uc : (t : Fin T) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set ℝ}
    {u : Fin T → ℝ} :
    u ∈ feasibleSet U f x₀ X Uc ↔
      (∀ t : Fin T, u t ∈ U) ∧
      (∀ t : Fin (T + 1),
        stateTraj f x₀ u t ∈
          X t (prefixVec t.1 (Nat.le_of_lt t.2) (stateTraj f x₀ u))
              (prefixVec t.1 (Nat.lt_succ_iff.mp t.2) u)) ∧
      (∀ t : Fin T,
        u t ∈ Uc t (prefixVec t.1 (Nat.le_succ_of_le t.2.le) (stateTraj f x₀ u))
                   (prefixVec t.1 t.2.le u)) := by exact Iff.rfl

/-- Exact offline feasible set with state constraints indexed by `t : Fin T` (leaving the
terminal state `x_{T+1}` unconstrained). -/
def feasibleSetOffline {T m : ℕ} (U : Set ℝ)
    (f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : Fin m → ℝ)
    (X : (t : Fin T) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set (Fin m → ℝ))
    (Uc : (t : Fin T) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set ℝ) :
    Set (Fin T → ℝ) :=
  { u | (∀ t : Fin T, u t ∈ U) ∧
    (∀ t : Fin T,
      stateTraj f x₀ u t.castSucc ∈
        X t (prefixVec t.1 (Nat.le_succ_of_le t.2.le) (stateTraj f x₀ u))
            (prefixVec t.1 t.2.le u)) ∧
    (∀ t : Fin T,
      u t ∈ Uc t (prefixVec t.1 (Nat.le_succ_of_le t.2.le) (stateTraj f x₀ u))
                 (prefixVec t.1 t.2.le u)) }

/-- Unfolding lemma for `feasibleSetOffline`. -/
theorem feasibleSetOffline_def {T m : ℕ} (U : Set ℝ)
    (f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : Fin m → ℝ)
    (X : (t : Fin T) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set (Fin m → ℝ))
    (Uc : (t : Fin T) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set ℝ) :
    feasibleSetOffline U f x₀ X Uc =
      { u | (∀ t : Fin T, u t ∈ U) ∧
        (∀ t : Fin T,
          stateTraj f x₀ u t.castSucc ∈
            X t (prefixVec t.1 (Nat.le_succ_of_le t.2.le) (stateTraj f x₀ u))
                (prefixVec t.1 t.2.le u)) ∧
        (∀ t : Fin T,
          u t ∈ Uc t (prefixVec t.1 (Nat.le_succ_of_le t.2.le) (stateTraj f x₀ u))
                     (prefixVec t.1 t.2.le u)) } := by rfl

@[simp]
theorem mem_feasibleSetOffline_iff {T m : ℕ} {U : Set ℝ}
    {f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ)}
    {x₀ : Fin m → ℝ}
    {X : (t : Fin T) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set (Fin m → ℝ)}
    {Uc : (t : Fin T) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set ℝ}
    {u : Fin T → ℝ} :
    u ∈ feasibleSetOffline U f x₀ X Uc ↔
      (∀ t : Fin T, u t ∈ U) ∧
      (∀ t : Fin T,
        stateTraj f x₀ u t.castSucc ∈
          X t (prefixVec t.1 (Nat.le_succ_of_le t.2.le) (stateTraj f x₀ u))
              (prefixVec t.1 t.2.le u)) ∧
      (∀ t : Fin T,
        u t ∈ Uc t (prefixVec t.1 (Nat.le_succ_of_le t.2.le) (stateTraj f x₀ u))
                   (prefixVec t.1 t.2.le u)) := by exact Iff.rfl

/-! ### Subsequent feasible trajectories and Tonelli recursion -/

/-- The set `S(uPrev) ⊆ ℝ^{T - k}` of subsequent feasible action suffixes given prefix `uPrev`. -/
def subsequentSet {T : ℕ} (S : Set (Fin T → ℝ)) (k : ℕ) (hk : k ≤ T)
    (uPrev : Fin k → ℝ) : Set (Fin (T - k) → ℝ) :=
  { v | joinVec k hk (uPrev, v) ∈ S }

/-- Unfolding lemma for `subsequentSet`. -/
theorem subsequentSet_def {T : ℕ} (S : Set (Fin T → ℝ)) (k : ℕ) (hk : k ≤ T)
    (uPrev : Fin k → ℝ) :
    subsequentSet S k hk uPrev = { v | joinVec k hk (uPrev, v) ∈ S } := by rfl

@[simp]
theorem mem_subsequentSet_iff {T : ℕ} {S : Set (Fin T → ℝ)} {k : ℕ} {hk : k ≤ T}
    {uPrev : Fin k → ℝ} {v : Fin (T - k) → ℝ} :
    v ∈ subsequentSet S k hk uPrev ↔ joinVec k hk (uPrev, v) ∈ S := by exact Iff.rfl

/-- At `k = 0`, the Lebesgue measure of `subsequentSet S 0 _ ![]` equals `volume S`. -/
theorem volume_subsequentSet_zero {T : ℕ} (S : Set (Fin T → ℝ)) (u₀ : Fin 0 → ℝ) :
    volume (subsequentSet S 0 (Nat.zero_le T) u₀) = volume S := by
  have hsub : subsequentSet S 0 (Nat.zero_le T) u₀ = S := by
    ext v
    simp only [mem_subsequentSet_iff]
    have heq : joinVec 0 (Nat.zero_le T) (u₀, v) = v := by
      funext i
      rw [joinVec_apply_ge 0 (Nat.zero_le T) u₀ v (Nat.zero_le i.1)]
      rfl
    rw [heq]
  rw [hsub]

/-- At `k = T`, `subsequentSet S T le_rfl u = Set.univ` when `u ∈ S`. -/
theorem subsequentSet_top_of_mem {T : ℕ} {S : Set (Fin T → ℝ)} {u : Fin T → ℝ} (hu : u ∈ S) :
    subsequentSet S T le_rfl u = Set.univ := by
  ext v
  simp only [mem_subsequentSet_iff, Set.mem_univ, iff_true]
  have heq : joinVec T le_rfl (u, v) = u := by
    funext i
    exact joinVec_apply_lt T le_rfl u v i.2
  rwa [heq]

/-- At `k = T`, `subsequentSet S T le_rfl u = ∅` when `u ∉ S`. -/
theorem subsequentSet_top_of_not_mem {T : ℕ} {S : Set (Fin T → ℝ)} {u : Fin T → ℝ} (hu : u ∉ S) :
    subsequentSet S T le_rfl u = ∅ := by
  ext v
  simp only [mem_subsequentSet_iff, Set.mem_empty_iff_false, iff_false]
  have heq : joinVec T le_rfl (u, v) = u := by
    funext i
    exact joinVec_apply_lt T le_rfl u v i.2
  rwa [heq]

/-- At `k = T`, `volume (subsequentSet S T le_rfl u) = 1` when `u ∈ S`. -/
theorem volume_subsequentSet_top_of_mem {T : ℕ} {S : Set (Fin T → ℝ)} {u : Fin T → ℝ}
    (hu : u ∈ S) :
    volume (subsequentSet S T le_rfl u) = 1 := by
  rw [subsequentSet_top_of_mem hu]
  have hpi : (Set.univ : Set (Fin (T - T) → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) := by
    ext; simp
  rw [hpi, volume_pi_pi]
  have hempty : IsEmpty (Fin (T - T)) := by
    rw [Nat.sub_self]
    infer_instance
  exact Finset.prod_eq_one fun i _ ↦ (hempty.false i).elim

/-- At `k = T`, `volume (subsequentSet S T le_rfl u) = 0` when `u ∉ S`. -/
theorem volume_subsequentSet_top_of_not_mem {T : ℕ} {S : Set (Fin T → ℝ)} {u : Fin T → ℝ}
    (hu : u ∉ S) :
    volume (subsequentSet S T le_rfl u) = 0 := by
  rw [subsequentSet_top_of_not_mem hu, measure_empty]

/-- Every section `subsequentSet S k hk uPrev` of a Borel measurable set `S` is Borel measurable. -/
theorem measurableSet_subsequentSet {T : ℕ} {S : Set (Fin T → ℝ)} (hS : MeasurableSet S)
    (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → ℝ) :
    MeasurableSet (subsequentSet S k hk uPrev) :=
  hS.preimage ((measurable_joinVec k hk).comp (measurable_const.prodMk measurable_id))

/-- The map `uPrev ↦ volume (subsequentSet S k hk uPrev)` is Borel measurable. -/
theorem measurable_volume_subsequentSet {T : ℕ} {S : Set (Fin T → ℝ)} (hS : MeasurableSet S)
    (k : ℕ) (hk : k ≤ T) :
    Measurable (fun uPrev : Fin k → ℝ ↦ volume (subsequentSet S k hk uPrev)) := by
  have hpre : MeasurableSet ((splitEquiv (α := ℝ) k hk).symm ⁻¹' S) :=
    hS.preimage (splitEquiv (α := ℝ) k hk).symm.measurable
  have hfun : (fun uPrev : Fin k → ℝ ↦ volume (subsequentSet S k hk uPrev)) =
      fun x ↦ volume (Prod.mk x ⁻¹' ((splitEquiv (α := ℝ) k hk).symm ⁻¹' S)) := by
    funext uPrev
    rfl
  rw [hfun]
  exact measurable_measure_prodMk_left (ν := (volume : Measure (Fin (T - k) → ℝ))) hpre

/-- Tonelli integral over prefixes equals total Lebesgue measure `volume S`. -/
theorem lintegral_volume_subsequentSet {T : ℕ} {S : Set (Fin T → ℝ)} (hS : MeasurableSet S)
    (k : ℕ) (hk : k ≤ T) :
    ∫⁻ uPrev : Fin k → ℝ, volume (subsequentSet S k hk uPrev) = volume S := by
  have hmp := (volume_preserving_splitEquiv k hk).symm
  have hpre : MeasurableSet ((splitEquiv (α := ℝ) k hk).symm ⁻¹' S) :=
    hS.preimage (splitEquiv (α := ℝ) k hk).symm.measurable
  rw [← hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply hpre]
  rfl

/-- One-step Tonelli recursion: integrating `volume (S(uPrev, u))` over `u : ℝ` recovers
`volume (S(uPrev))`. -/
theorem lintegral_volume_subsequentSet_snoc {T : ℕ} {S : Set (Fin T → ℝ)} (hS : MeasurableSet S)
    (t : Fin T) (uPrev : Fin t.1 → ℝ) :
    ∫⁻ u : ℝ, volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) =
      volume (subsequentSet S t.1 t.2.le uPrev) := by
  have hmp := (volume_preserving_splitStepEquiv t).symm
  have hsub : MeasurableSet (subsequentSet S t.1 t.2.le uPrev) :=
    measurableSet_subsequentSet hS t.1 t.2.le uPrev
  have hpre : MeasurableSet ((splitStepEquiv (α := ℝ) t).symm ⁻¹'
      subsequentSet S t.1 t.2.le uPrev) :=
    hsub.preimage (splitStepEquiv (α := ℝ) t).symm.measurable
  rw [← hmp.measure_preimage hsub.nullMeasurableSet, Measure.prod_apply hpre]
  congr 1
  funext u
  congr 1
  ext w
  simp only [Set.mem_preimage, mem_subsequentSet_iff, joinVec_snoc_eq]

/-- If `S ⊆ U^T`, then `volume (subsequentSet S k hk uPrev) ≤ (volume U) ^ (T - k)`. -/
theorem volume_subsequentSet_le_pow {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U) (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → ℝ) :
    volume (subsequentSet S k hk uPrev) ≤ (volume U) ^ (T - k) := by
  have hsub : subsequentSet S k hk uPrev ⊆ Set.univ.pi fun _ : Fin (T - k) ↦ U := by
    intro v hv i _
    have hmem := hSU hv ⟨k + i.1, by omega⟩ (Set.mem_univ _)
    rwa [joinVec_apply_ge k hk uPrev v (Nat.le_add_right k i.1),
      show (⟨k + i.1 - k, by omega⟩ : Fin (T - k)) = i from by ext; simp] at hmem
  calc volume (subsequentSet S k hk uPrev)
      ≤ volume (Set.univ.pi fun _ : Fin (T - k) ↦ U) := measure_mono hsub
    _ = ∏ _ : Fin (T - k), volume U := volume_pi_pi (fun _ ↦ U)
    _ = (volume U) ^ (T - k) := by simp

/-! ### Maximum entropy feedback (MEF) densities and conditional entropy -/

/-- Explicit maximum entropy feedback conditional density `p_t^*(u | u_{<t})`, defined as the
ratio of subsequent feasible volumes `μ(S(uPrev, u)) / μ(S(uPrev))` and `0` when
`volume (S(uPrev))` is `0` or `∞`. -/
noncomputable def mefDensity {T : ℕ} (S : Set (Fin T → ℝ)) (t : Fin T)
    (uPrev : Fin t.1 → ℝ) (u : ℝ) : ℝ :=
  if volume (subsequentSet S t.1 t.2.le uPrev) = 0 ∨
      volume (subsequentSet S t.1 t.2.le uPrev) = ⊤ then
    0
  else
    (volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u))).toReal /
      (volume (subsequentSet S t.1 t.2.le uPrev)).toReal

/-- Unfolding lemma for `mefDensity`. -/
theorem mefDensity_def {T : ℕ} (S : Set (Fin T → ℝ)) (t : Fin T)
    (uPrev : Fin t.1 → ℝ) (u : ℝ) :
    mefDensity S t uPrev u =
      if volume (subsequentSet S t.1 t.2.le uPrev) = 0 ∨
          volume (subsequentSet S t.1 t.2.le uPrev) = ⊤ then
        0
      else
        (volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u))).toReal /
          (volume (subsequentSet S t.1 t.2.le uPrev)).toReal := by rfl

/-- Explicit ratio formula for `mefDensity` when the prefix section has positive finite measure. -/
theorem mefDensity_of_pos_ne_top {T : ℕ} {S : Set (Fin T → ℝ)} {t : Fin T}
    {uPrev : Fin t.1 → ℝ} (hpos : 0 < volume (subsequentSet S t.1 t.2.le uPrev))
    (htop : volume (subsequentSet S t.1 t.2.le uPrev) ≠ ⊤) (u : ℝ) :
    mefDensity S t uPrev u =
      (volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u))).toReal /
        (volume (subsequentSet S t.1 t.2.le uPrev)).toReal := by
  have hne : volume (subsequentSet S t.1 t.2.le uPrev) ≠ 0 := hpos.ne'
  simp [mefDensity_def, hne, htop]

/-- `mefDensity` vanishes whenever the prefix subsequent set has measure zero. -/
theorem mefDensity_eq_zero_of_eq_zero {T : ℕ} {S : Set (Fin T → ℝ)} {t : Fin T}
    {uPrev : Fin t.1 → ℝ} (hz : volume (subsequentSet S t.1 t.2.le uPrev) = 0) (u : ℝ) :
    mefDensity S t uPrev u = 0 := by
  simp [mefDensity_def, hz]

/-- `mefDensity` is everywhere nonnegative. -/
theorem mefDensity_nonneg {T : ℕ} (S : Set (Fin T → ℝ)) (t : Fin T)
    (uPrev : Fin t.1 → ℝ) (u : ℝ) :
    0 ≤ mefDensity S t uPrev u := by
  rw [mefDensity_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Prefix joint density `∏_{ℓ < k} p_ℓ(u_ℓ | u_{<ℓ})` of a conditional density family `p`. -/
def prefixJointDensity {T : ℕ}
    (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) (k : ℕ) (hk : k ≤ T)
    (uPrev : Fin k → ℝ) : ℝ :=
  ∏ l : Fin k, p ⟨l.1, lt_of_lt_of_le l.2 hk⟩ (prefixVec l.1 l.2.le uPrev) (uPrev l)

/-- Unfolding lemma for `prefixJointDensity`. -/
theorem prefixJointDensity_def {T : ℕ}
    (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) (k : ℕ) (hk : k ≤ T)
    (uPrev : Fin k → ℝ) :
    prefixJointDensity p k hk uPrev =
      ∏ l : Fin k, p ⟨l.1, lt_of_lt_of_le l.2 hk⟩ (prefixVec l.1 l.2.le uPrev) (uPrev l) := by rfl

@[simp]
theorem prefixJointDensity_zero {T : ℕ}
    (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) (u₀ : Fin 0 → ℝ) :
    prefixJointDensity p 0 (Nat.zero_le T) u₀ = 1 := by
  simp [prefixJointDensity_def]

/-- One-step factorization of `prefixJointDensity` on `Fin.snoc uPrev u`. -/
theorem prefixJointDensity_snoc {T : ℕ}
    (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) (t : Fin T)
    (uPrev : Fin t.1 → ℝ) (u : ℝ) :
    prefixJointDensity p (t.1 + 1) t.2 (Fin.snoc uPrev u) =
      prefixJointDensity p t.1 t.2.le uPrev * p t uPrev u := by
  rw [prefixJointDensity_def, Fin.prod_univ_castSucc, prefixJointDensity_def]
  congr 1
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hpref : prefixVec l.1 (Nat.le_of_lt (lt_trans l.2 (Nat.lt_succ_self t.1)))
        (Fin.snoc uPrev u) = prefixVec l.1 l.2.le uPrev := by
      funext i
      have hcast : (⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt (lt_trans l.2 (Nat.lt_succ_self t.1)))⟩ :
          Fin (t.1 + 1)) = Fin.castSucc ⟨i.1, lt_of_lt_of_le i.2 l.2.le⟩ := by ext; rfl
      rw [prefixVec_apply, hcast, Fin.snoc_castSucc, prefixVec_apply]
    simp [hpref, Fin.snoc_castSucc]
  · simp [Fin.snoc_last]

/-- Full joint density `∏_{t=0}^{T-1} p_t(u_t | u_{<t})` on `Fin T → ℝ`. -/
def jointDensity {T : ℕ} (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) (u : Fin T → ℝ) : ℝ :=
  ∏ t : Fin T, p t (prefixVec t.1 t.2.le u) (u t)

/-- Unfolding lemma for `jointDensity`. -/
theorem jointDensity_def {T : ℕ} (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) (u : Fin T → ℝ) :
    jointDensity p u = ∏ t : Fin T, p t (prefixVec t.1 t.2.le u) (u t) := by rfl

/-- At the full horizon `k = T`, `prefixJointDensity` coincides with `jointDensity`. -/
theorem prefixJointDensity_top {T : ℕ}
    (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) (u : Fin T → ℝ) :
    prefixJointDensity p T le_rfl u = jointDensity p u := by rfl

/-- The measure on `Fin T → ℝ` with Lebesgue density `jointDensity p`. -/
noncomputable def jointMeasure {T : ℕ}
    (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) : Measure (Fin T → ℝ) :=
  volume.withDensity fun u ↦ ENNReal.ofReal (jointDensity p u)

/-- Unfolding lemma for `jointMeasure`. -/
theorem jointMeasure_def {T : ℕ} (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) :
    jointMeasure p = volume.withDensity fun u ↦ ENNReal.ofReal (jointDensity p u) := by rfl

/-- Predicate specifying that `p = (p_0, …, p_{T-1})` is a valid causal conditional density family
on action space `U` whose induced joint trajectory is supported on `S` (allowing `p_t(· | u_{<t})`
to vanish identically on unreachable prefixes where the prefix joint density is `0`). -/
def IsValidCondDensity {T : ℕ} (U : Set ℝ) (S : Set (Fin T → ℝ))
    (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) : Prop :=
  (∀ t : Fin T, Measurable fun q : (Fin t.1 → ℝ) × ℝ ↦ p t q.1 q.2) ∧
  (∀ (t : Fin T) (uPrev : Fin t.1 → ℝ) (u : ℝ), 0 ≤ p t uPrev u) ∧
  (∀ (t : Fin T) (uPrev : Fin t.1 → ℝ) (u : ℝ), u ∉ U → p t uPrev u = 0) ∧
  (∀ (t : Fin T) (uPrev : Fin t.1 → ℝ),
    (0 < prefixJointDensity p t.1 t.2.le uPrev →
      Integrable (p t uPrev) volume ∧ ∫ u : ℝ, p t uPrev u = 1) ∧
    (prefixJointDensity p t.1 t.2.le uPrev = 0 →
      (∫ u : ℝ, p t uPrev u = 1 ∧ Integrable (p t uPrev) volume) ∨
      (∀ u : ℝ, p t uPrev u = 0))) ∧
  (∀ᵐ u ∂volume, u ∉ S → jointDensity p u = 0)

/-- Unfolding lemma for `IsValidCondDensity`. -/
theorem isValidCondDensity_def {T : ℕ} (U : Set ℝ) (S : Set (Fin T → ℝ))
    (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) :
    IsValidCondDensity U S p ↔
      (∀ t : Fin T, Measurable fun q : (Fin t.1 → ℝ) × ℝ ↦ p t q.1 q.2) ∧
      (∀ (t : Fin T) (uPrev : Fin t.1 → ℝ) (u : ℝ), 0 ≤ p t uPrev u) ∧
      (∀ (t : Fin T) (uPrev : Fin t.1 → ℝ) (u : ℝ), u ∉ U → p t uPrev u = 0) ∧
      (∀ (t : Fin T) (uPrev : Fin t.1 → ℝ),
        (0 < prefixJointDensity p t.1 t.2.le uPrev →
          Integrable (p t uPrev) volume ∧ ∫ u : ℝ, p t uPrev u = 1) ∧
        (prefixJointDensity p t.1 t.2.le uPrev = 0 →
          (∫ u : ℝ, p t uPrev u = 1 ∧ Integrable (p t uPrev) volume) ∨
          (∀ u : ℝ, p t uPrev u = 0))) ∧
      (∀ᵐ u ∂volume, u ∉ S → jointDensity p u = 0) := by exact Iff.rfl

/-- Differential conditional entropy `H(U_t | U_{<t}) = -∫ q_{≤t}(u_{≤t}) log p_t(u_t | u_{<t})`. -/
noncomputable def condDiffEntropy {T : ℕ}
    (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) (t : Fin T) : ℝ :=
  ∫ uLe : Fin (t.1 + 1) → ℝ,
    -(prefixJointDensity p (t.1 + 1) t.2 uLe) *
      Real.log (p t (prefixVec t.1 (Nat.le_succ t.1) uLe) (uLe ⟨t.1, Nat.lt_succ_self t.1⟩))

/-- Unfolding lemma for `condDiffEntropy`. -/
theorem condDiffEntropy_def {T : ℕ}
    (p : (t : Fin T) → (Fin t.1 → ℝ) → ℝ → ℝ) (t : Fin T) :
    condDiffEntropy p t =
      ∫ uLe : Fin (t.1 + 1) → ℝ,
        -(prefixJointDensity p (t.1 + 1) t.2 uLe) *
          Real.log (p t (prefixVec t.1 (Nat.le_succ t.1) uLe)
            (uLe ⟨t.1, Nat.lt_succ_self t.1⟩)) := by rfl

/-- The positive-section core of `S`: trajectories `u ∈ S` whose strict prefixes all have
strictly positive and finite subsequent Lebesgue measure. -/
def positiveCore {T : ℕ} (S : Set (Fin T → ℝ)) : Set (Fin T → ℝ) :=
  { u ∈ S | ∀ t : Fin T,
    0 < volume (subsequentSet S t.1 t.2.le (prefixVec t.1 t.2.le u)) ∧
    volume (subsequentSet S t.1 t.2.le (prefixVec t.1 t.2.le u)) ≠ ⊤ }

/-- Unfolding lemma for `positiveCore`. -/
theorem positiveCore_def {T : ℕ} (S : Set (Fin T → ℝ)) :
    positiveCore S =
      { u ∈ S | ∀ t : Fin T,
        0 < volume (subsequentSet S t.1 t.2.le (prefixVec t.1 t.2.le u)) ∧
        volume (subsequentSet S t.1 t.2.le (prefixVec t.1 t.2.le u)) ≠ ⊤ } := by rfl

@[simp]
theorem mem_positiveCore_iff {T : ℕ} {S : Set (Fin T → ℝ)} {u : Fin T → ℝ} :
    u ∈ positiveCore S ↔
      u ∈ S ∧ ∀ t : Fin T,
        0 < volume (subsequentSet S t.1 t.2.le (prefixVec t.1 t.2.le u)) ∧
        volume (subsequentSet S t.1 t.2.le (prefixVec t.1 t.2.le u)) ≠ ⊤ := by exact Iff.rfl

/-- The positive-section core `positiveCore S` is contained in `S`. -/
theorem positiveCore_subset {T : ℕ} (S : Set (Fin T → ℝ)) : positiveCore S ⊆ S :=
  fun _ hu ↦ hu.1

/-! ### Penalized predictive control (PPC) objectives and cost-to-go -/

/-- Extended-real single-stage PPC objective `c_t(u) - β_t log p_t(u)` with `log p_t(u) = -∞`
whenever `p_t(u) ≤ 0`, so the penalty evaluates to `+∞` for `β_t > 0`, `0` for `β_t = 0`, and `-∞`
for `β_t < 0`. -/
noncomputable def ppcStageObj (c_t : ℝ → ℝ) (β_t : ℝ) (p_t : ℝ → ℝ) (u : ℝ) : EReal :=
  ((c_t u : ℝ) : EReal) - ((β_t : ℝ) : EReal) *
    (if 0 < p_t u then ((Real.log (p_t u) : ℝ) : EReal) else ⊥)

/-- Unfolding lemma for `ppcStageObj`. -/
theorem ppcStageObj_def (c_t : ℝ → ℝ) (β_t : ℝ) (p_t : ℝ → ℝ) (u : ℝ) :
    ppcStageObj c_t β_t p_t u =
      ((c_t u : ℝ) : EReal) - ((β_t : ℝ) : EReal) *
        (if 0 < p_t u then ((Real.log (p_t u) : ℝ) : EReal) else ⊥) := by rfl

/-- Evaluation of `ppcStageObj` when `0 < p_t u`. -/
theorem ppcStageObj_of_pos {c_t : ℝ → ℝ} {β_t : ℝ} {p_t : ℝ → ℝ} {u : ℝ} (hp : 0 < p_t u) :
    ppcStageObj c_t β_t p_t u = ((c_t u - β_t * Real.log (p_t u) : ℝ) : EReal) := by
  simp [ppcStageObj_def, hp, ← EReal.coe_mul, ← EReal.coe_sub]

/-- Evaluation of `ppcStageObj` when `0 < β_t` and `p_t u ≤ 0`: the logarithmic barrier sends the
stage objective to `⊤`. -/
theorem ppcStageObj_of_nonpos {c_t : ℝ → ℝ} {β_t : ℝ} {p_t : ℝ → ℝ} {u : ℝ}
    (hβ : 0 < β_t) (hp : p_t u ≤ 0) :
    ppcStageObj c_t β_t p_t u = ⊤ := by
  rw [ppcStageObj_def, ite_eq_right (not_lt.mpr hp), EReal.mul_bot_of_pos (by exact_mod_cast hβ),
    sub_eq_add_neg, EReal.neg_bot, EReal.coe_add_top]

/-- Evaluation of `ppcStageObj` when `β_t = 0`: the penalty vanishes even when `p_t u ≤ 0`. -/
theorem ppcStageObj_of_zero {c_t : ℝ → ℝ} {p_t : ℝ → ℝ} {u : ℝ} :
    ppcStageObj c_t 0 p_t u = ((c_t u : ℝ) : EReal) := by
  simp [ppcStageObj_def]

/-- Evaluation of `ppcStageObj` when `β_t < 0` and `p_t u ≤ 0`: the inverted barrier evaluates to
`⊥`. -/
theorem ppcStageObj_of_neg_of_nonpos {c_t : ℝ → ℝ} {β_t : ℝ} {p_t : ℝ → ℝ} {u : ℝ}
    (hβ : β_t < 0) (hp : p_t u ≤ 0) :
    ppcStageObj c_t β_t p_t u = ⊥ := by
  rw [ppcStageObj_def, ite_eq_right (not_lt.mpr hp), EReal.mul_bot_of_neg (by exact_mod_cast hβ),
    sub_eq_add_neg, EReal.neg_top, EReal.add_bot]

/-- Whenever `0 ≤ β_t`, `ppcStageObj` never attains `⊥`. -/
theorem ppcStageObj_ne_bot {c_t : ℝ → ℝ} {β_t : ℝ} {p_t : ℝ → ℝ} {u : ℝ} (hβ : 0 ≤ β_t) :
    ppcStageObj c_t β_t p_t u ≠ ⊥ := by
  by_cases hp : 0 < p_t u
  · rw [ppcStageObj_of_pos hp]; exact EReal.coe_ne_bot _
  · rcases eq_or_lt_of_le hβ with rfl | hpos
    · rw [ppcStageObj_of_zero]; exact EReal.coe_ne_bot _
    · rw [ppcStageObj_of_nonpos hpos (not_lt.mp hp)]; exact top_ne_bot

/-- Extended-real total MEF-penalized objective
`∑_{t=1}^T (c_t(u_t) - β log p_t^*(u_t | u_{<t}))`. -/
noncomputable def penalizedTotalObj {T : ℕ} (c : Fin T → ℝ → ℝ) (β : ℝ)
    (S : Set (Fin T → ℝ)) (u : Fin T → ℝ) : EReal :=
  ∑ t : Fin T, ppcStageObj (c t) β (mefDensity S t (prefixVec t.1 t.2.le u)) (u t)

/-- Unfolding lemma for `penalizedTotalObj`. -/
theorem penalizedTotalObj_def {T : ℕ} (c : Fin T → ℝ → ℝ) (β : ℝ)
    (S : Set (Fin T → ℝ)) (u : Fin T → ℝ) :
    penalizedTotalObj c β S u =
      ∑ t : Fin T, ppcStageObj (c t) β (mefDensity S t (prefixVec t.1 t.2.le u)) (u t) := by rfl

/-- Predicate specifying that `u` is a trajectory generated by penalized predictive control
with exact MEF conditional densities `mefDensity S` and stage tuning parameters `β`. -/
def IsPPCTrajectory {T : ℕ} (U : Set ℝ) (c : Fin T → ℝ → ℝ) (β : Fin T → ℝ)
    (S : Set (Fin T → ℝ)) (u : Fin T → ℝ) : Prop :=
  ∀ t : Fin T, u t ∈ U ∧
    IsMinOn (ppcStageObj (c t) (β t) (mefDensity S t (prefixVec t.1 t.2.le u))) U (u t)

/-- Unfolding lemma for `IsPPCTrajectory`. -/
theorem isPPCTrajectory_def {T : ℕ} (U : Set ℝ) (c : Fin T → ℝ → ℝ) (β : Fin T → ℝ)
    (S : Set (Fin T → ℝ)) (u : Fin T → ℝ) :
    IsPPCTrajectory U c β S u ↔
      ∀ t : Fin T, u t ∈ U ∧
        IsMinOn (ppcStageObj (c t) (β t) (mefDensity S t (prefixVec t.1 t.2.le u))) U (u t) := by
  exact Iff.rfl

/-- Negative log-volume barrier `g_t(u) = -log μ(S(uPrev, u))`. -/
noncomputable def negLogSubVol {T : ℕ} (S : Set (Fin T → ℝ)) (t : Fin T)
    (uPrev : Fin t.1 → ℝ) (u : ℝ) : ℝ :=
  -Real.log (volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u))).toReal

/-- Unfolding lemma for `negLogSubVol`. -/
theorem negLogSubVol_def {T : ℕ} (S : Set (Fin T → ℝ)) (t : Fin T)
    (uPrev : Fin t.1 → ℝ) (u : ℝ) :
    negLogSubVol S t uPrev u =
      -Real.log (volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u))).toReal := by rfl

/-- Optimal future cost-to-go `f_t(u) = inf_{v ∈ S(uPrev, u)} ∑_{τ > t} c_τ(v_τ)` in `EReal`. -/
noncomputable def costToGo {T : ℕ} (c : Fin T → ℝ → ℝ) (S : Set (Fin T → ℝ))
    (t : Fin T) (uPrev : Fin t.1 → ℝ) (u : ℝ) : EReal :=
  ⨅ v ∈ subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u),
    ((∑ τ : Fin (T - (t.1 + 1)), c ⟨t.1 + 1 + τ.1, by omega⟩ (v τ) : ℝ) : EReal)

/-- Unfolding lemma for `costToGo`. -/
theorem costToGo_def {T : ℕ} (c : Fin T → ℝ → ℝ) (S : Set (Fin T → ℝ))
    (t : Fin T) (uPrev : Fin t.1 → ℝ) (u : ℝ) :
    costToGo c S t uPrev u =
      ⨅ v ∈ subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u),
        ((∑ τ : Fin (T - (t.1 + 1)), c ⟨t.1 + 1 + τ.1, by omega⟩ (v τ) : ℝ) : EReal) := by rfl

/-- Real-valued optimal future cost-to-go
`f_t(u) = sInf { ∑_{τ > t} c_τ(v_τ) | v ∈ S(uPrev, u) }`. -/
noncomputable def costToGoReal {T : ℕ} (c : Fin T → ℝ → ℝ) (S : Set (Fin T → ℝ))
    (t : Fin T) (uPrev : Fin t.1 → ℝ) (u : ℝ) : ℝ :=
  sInf ((fun v : Fin (T - (t.1 + 1)) → ℝ ↦
      ∑ τ : Fin (T - (t.1 + 1)), c ⟨t.1 + 1 + τ.1, by omega⟩ (v τ)) ''
    subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u))

/-- Unfolding lemma for `costToGoReal`. -/
theorem costToGoReal_def {T : ℕ} (c : Fin T → ℝ → ℝ) (S : Set (Fin T → ℝ))
    (t : Fin T) (uPrev : Fin t.1 → ℝ) (u : ℝ) :
    costToGoReal c S t uPrev u =
      sInf ((fun v : Fin (T - (t.1 + 1)) → ℝ ↦
          ∑ τ : Fin (T - (t.1 + 1)), c ⟨t.1 + 1 + τ.1, by omega⟩ (v τ)) ''
        subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) := by rfl

end

end Papers.arxiv_2012_11261
