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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2012_11261.Defs
public import Papers.arxiv_2012_11261.MaxEntropyFeedback
public import Papers.arxiv_2012_11261.Measurability

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Disk Slice-Volume API and Compiling Errata Counterexamples

Reusable 2D closed unit-disk and sheared-disk slice-volume and log-volume barrier API, together
with compiling counterexamples refuting five unguarded statements in `arXiv:2012.11261`, all
proved under standard Lean axioms.

## Main declarations

- Reusable 2D disk and sheared-disk API: `unitDisk2D`, `shearedDisk2D`, closedness, compactness,
  measurability, convexity, exact 1D slice formulas and volumes, positive finite 2D volumes,
  MEF densities, and `HasDerivAt`/`DifferentiableOn`/`StrictConvexOn` for `negLogSubVol`.
- Erratum 1 (`ass:1` / `lemma:measurability`): `erratum_slicewise_borel_not_measurable`.
- Erratum 2 (`sec:def_of_feedback`): `erratum_density_exceeds_one`.
- Note 3 (Remark 4 & Corollary III.1(2)): `spikeSet3D`,
  `erratum_zero_denom_nonzero_numer_and_coro1`.
- Note 4 (`lemma:connection`): `isolatedPointSet2D`, `erratum_lemma_connection_isolated_point`.
- Note 5 (`thm:optimality`, Theorem V.1): `erratum_thm_optimality_stationary_flexibility`,
  `erratum_thm_optimality_opposite_sign`, `erratum_thm_optimality_boundary_optimum`, and
  `erratum_terminal_not_strictly_log_concave`.

## Source correspondence

Formalizes counterexamples to `bare_jrnl.tex` (`arXiv:2012.11261`),
Sections II-A, III-A, III-C, V-A, and V-D (`ass:1`, `lemma:measurability`, `sec:def_of_feedback`,
Remark 4 L1138–1139, `coro:property`, `lemma:connection`, `ass:2`, `thm:optimality`); see
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2012_11261

open MeasureTheory ENNReal

public section

/-! ### Reusable 2D unit-disk and sheared-disk slice-volume API -/

/-- The closed unit disk `{ (u_0, u_1) ∈ ℝ² | u_0² + u_1² ≤ 1 }`. -/
def unitDisk2D : Set (Fin 2 → ℝ) :=
  { u | (u 0) ^ 2 + (u 1) ^ 2 ≤ 1 }

/-- Unfolding lemma for `unitDisk2D`. -/
theorem unitDisk2D_def : unitDisk2D = { u | (u 0) ^ 2 + (u 1) ^ 2 ≤ 1 } := by rfl

@[simp]
theorem mem_unitDisk2D_iff {u : Fin 2 → ℝ} :
    u ∈ unitDisk2D ↔ (u 0) ^ 2 + (u 1) ^ 2 ≤ 1 := by exact Iff.rfl

/-- The sheared closed unit disk `{ (u_0, u_1) ∈ ℝ² | u_0² + (u_1 - u_0)² ≤ 1 }`. -/
def shearedDisk2D : Set (Fin 2 → ℝ) :=
  { u | (u 0) ^ 2 + (u 1 - u 0) ^ 2 ≤ 1 }

/-- Unfolding lemma for `shearedDisk2D`. -/
theorem shearedDisk2D_def : shearedDisk2D = { u | (u 0) ^ 2 + (u 1 - u 0) ^ 2 ≤ 1 } := by rfl

@[simp]
theorem mem_shearedDisk2D_iff {u : Fin 2 → ℝ} :
    u ∈ shearedDisk2D ↔ (u 0) ^ 2 + (u 1 - u 0) ^ 2 ≤ 1 := by exact Iff.rfl

private lemma convex_sq_identity (x y a b : ℝ) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 = a * x ^ 2 + b * y ^ 2 - a * b * (x - y) ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb
  ring

/-- `unitDisk2D` is closed in `Fin 2 → ℝ`. -/
theorem isClosed_unitDisk2D : IsClosed unitDisk2D :=
  isClosed_le (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const

/-- `unitDisk2D` is Borel measurable. -/
theorem measurableSet_unitDisk2D : MeasurableSet unitDisk2D :=
  isClosed_unitDisk2D.measurableSet

/-- `unitDisk2D` is convex. -/
theorem convex_unitDisk2D : Convex ℝ unitDisk2D := by
  intro x hx y hy a b ha hb hab
  simp only [mem_unitDisk2D_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  rw [convex_sq_identity (x 0) (y 0) a b hab, convex_sq_identity (x 1) (y 1) a b hab]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), mul_nonneg ha hb]

/-- `unitDisk2D` is contained in `[-1, 1]²`. -/
theorem unitDisk2D_subset_box :
    unitDisk2D ⊆ Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1 := by
  intro u hu i _
  rw [mem_unitDisk2D_iff] at hu
  fin_cases i <;> dsimp
  · exact ⟨by nlinarith [sq_nonneg (u 1)], by nlinarith [sq_nonneg (u 1)]⟩
  · exact ⟨by nlinarith [sq_nonneg (u 0)], by nlinarith [sq_nonneg (u 0)]⟩

/-- `unitDisk2D` is compact. -/
theorem isCompact_unitDisk2D : IsCompact unitDisk2D :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    isClosed_unitDisk2D unitDisk2D_subset_box

/-- `shearedDisk2D` is closed in `Fin 2 → ℝ`. -/
theorem isClosed_shearedDisk2D : IsClosed shearedDisk2D :=
  isClosed_le
    (((continuous_apply 0).pow 2).add (((continuous_apply 1).sub (continuous_apply 0)).pow 2))
    continuous_const

/-- `shearedDisk2D` is Borel measurable. -/
theorem measurableSet_shearedDisk2D : MeasurableSet shearedDisk2D :=
  isClosed_shearedDisk2D.measurableSet

/-- `shearedDisk2D` is convex. -/
theorem convex_shearedDisk2D : Convex ℝ shearedDisk2D := by
  intro x hx y hy a b ha hb hab
  simp only [mem_shearedDisk2D_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  have hsub : a * x 1 + b * y 1 - (a * x 0 + b * y 0) =
      a * (x 1 - x 0) + b * (y 1 - y 0) := by ring
  rw [hsub, convex_sq_identity (x 0) (y 0) a b hab,
    convex_sq_identity (x 1 - x 0) (y 1 - y 0) a b hab]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg ((x 1 - x 0) - (y 1 - y 0)), mul_nonneg ha hb]

/-- `shearedDisk2D` is contained in `[-2, 2]²`. -/
theorem shearedDisk2D_subset_box :
    shearedDisk2D ⊆ Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-2 : ℝ) 2 := by
  intro u hu i _
  rw [mem_shearedDisk2D_iff] at hu
  have hx : -1 ≤ u 0 ∧ u 0 ≤ 1 :=
    ⟨by nlinarith [sq_nonneg (u 1 - u 0)], by nlinarith [sq_nonneg (u 1 - u 0)]⟩
  have hz : -1 ≤ u 1 - u 0 ∧ u 1 - u 0 ≤ 1 :=
    ⟨by nlinarith [sq_nonneg (u 0)], by nlinarith [sq_nonneg (u 0)]⟩
  fin_cases i <;> dsimp <;> exact ⟨by linarith, by linarith⟩

/-- `shearedDisk2D` is compact. -/
theorem isCompact_shearedDisk2D : IsCompact shearedDisk2D :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    isClosed_shearedDisk2D shearedDisk2D_subset_box

/-- `shearedDisk2D` is realizable as `feasibleSet` of a 2D Borel dynamical system with initial
state `x₀ = 0` and Borel time-varying state constraints. -/
theorem shearedDisk2D_realizable_by_borel_dynamics :
    ∃ (f : Fin 2 → (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
      (X : Fin 3 → Set (Fin 2 → ℝ)),
      (∀ t : Fin 2, Measurable fun p : (Fin 2 → ℝ) × ℝ ↦ f t p.1 p.2) ∧
      (∀ t : Fin 3, MeasurableSet (X t)) ∧
      feasibleSet Set.univ f 0 (fun t _ _ ↦ X t) (fun _ _ _ ↦ Set.univ) = shearedDisk2D := by
  let f : Fin 2 → (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun t x u ↦
    match t with
    | ⟨0, _⟩ => ![u, u ^ 2]
    | ⟨1, _⟩ => ![x 0, x 1 + (u - x 0) ^ 2]
  let X : Fin 3 → Set (Fin 2 → ℝ) := fun _ ↦ { x | x 1 ≤ 1 }
  refine ⟨f, X, ?_, fun _ ↦ measurableSet_le (measurable_pi_apply (1 : Fin 2)) measurable_const,
    ?_⟩
  · intro t
    rcases t with ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
      refine measurable_pi_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact measurable_snd
      · exact measurable_snd.pow_const 2
    | 1, _ =>
      refine measurable_pi_iff.mpr fun i ↦ ?_
      fin_cases i
      · change Measurable fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0
        exact (measurable_pi_apply (0 : Fin 2)).comp measurable_fst
      · change Measurable fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 1 + (p.2 - p.1 0) ^ 2
        exact ((measurable_pi_apply (1 : Fin 2)).comp measurable_fst).add
          ((measurable_snd.sub ((measurable_pi_apply (0 : Fin 2)).comp measurable_fst)).pow_const 2)
  · ext u
    rw [mem_feasibleSet_iff, mem_shearedDisk2D_iff]
    have hx0 : stateTraj f 0 u 0 = 0 := stateTraj_zero f 0 u
    have hx1 : stateTraj f 0 u 1 = ![u 0, (u 0) ^ 2] := by
      have h1 : (1 : Fin 3) = Fin.succ (0 : Fin 2) := rfl
      rw [h1, stateTraj_succ]
    have hx2 : stateTraj f 0 u 2 = ![u 0, (u 0) ^ 2 + (u 1 - u 0) ^ 2] := by
      have h2 : (2 : Fin 3) = Fin.succ (1 : Fin 2) := rfl
      rw [h2, stateTraj_succ]
      change f 1 (stateTraj f 0 u 1) (u 1) = _
      rw [hx1]
      funext i; fin_cases i <;> simp [f]
    constructor
    · rintro ⟨_, hX, _⟩
      have h2 := hX 2
      rw [hx2] at h2
      simpa [X] using h2
    · intro hu
      refine ⟨fun _ ↦ Set.mem_univ _, fun t ↦ ?_, fun _ ↦ Set.mem_univ _⟩
      fin_cases t
      · change stateTraj f 0 u 0 ∈ X 0
        rw [hx0]; simp [X]
      · change stateTraj f 0 u 1 ∈ X 1
        rw [hx1]; simp only [X, Set.mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (u 1 - u 0)]
      · change stateTraj f 0 u 2 ∈ X 2
        rw [hx2]; simpa [X] using hu

private lemma snoc_empty_eq (u : ℝ) : Fin.snoc (![] : Fin 0 → ℝ) u = ![u] := by
  funext i; fin_cases i; simp

private lemma fin1_eq_singleton (u : Fin 1 → ℝ) : u = ![u 0] := by
  funext i; fin_cases i; rfl

private lemma prefixVec_fin_zero {T : ℕ} [NeZero T] (u : Fin T → ℝ) :
    prefixVec (0 : Fin T).1 (0 : Fin T).2.le u = ![] :=
  funext fun i ↦ Fin.elim0 (i.cast (Fin.val_zero T))

private lemma prefixVec_fin2_one (u : Fin 2 → ℝ) :
    prefixVec (1 : Fin 2).1 (1 : Fin 2).2.le u = ![u 0] := by
  funext i; fin_cases i; exact prefixVec_apply 1 (by omega) u 0

private lemma volume_subsequentSet_fin_zero {T : ℕ} [NeZero T]
    (S : Set (Fin T → ℝ)) (u₀ : Fin (0 : Fin T).1 → ℝ) :
    volume (subsequentSet S (0 : Fin T).1 (0 : Fin T).2.le u₀) = volume S :=
  volume_subsequentSet_zero S u₀

private lemma subsequentSet_fin2_zero_snoc (S : Set (Fin 2 → ℝ)) (u₁ : ℝ) :
    subsequentSet S ((0 : Fin 2).1 + 1) (0 : Fin 2).2 (Fin.snoc ![] u₁) =
      subsequentSet S 1 (by omega) ![u₁] := by
  congr 1; exact snoc_empty_eq u₁

private lemma joinVec_two_one_zero (u₁ : ℝ) (v : Fin (2 - 1) → ℝ) :
    joinVec (T := 2) 1 (by omega) (![u₁], v) 0 = u₁ := by
  rw [joinVec_apply_lt 1 (by omega) _ _ (by omega)]; rfl

private lemma joinVec_two_one_one (u₁ : ℝ) (v : Fin (2 - 1) → ℝ) :
    joinVec (T := 2) 1 (by omega) (![u₁], v) 1 = v 0 := by
  rw [joinVec_apply_ge 1 (by omega) _ _ (by omega)]; rfl

private lemma volume_fin1_Icc (a b : ℝ) :
    volume { v : Fin 1 → ℝ | v 0 ∈ Set.Icc a b } = ENNReal.ofReal (b - a) := by
  have hpi : { v : Fin 1 → ℝ | v 0 ∈ Set.Icc a b } = Set.univ.pi fun _ : Fin 1 ↦ Set.Icc a b := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_one]
  rw [hpi, volume_pi_pi]
  simp [Real.volume_Icc]

private lemma measure_union_eq_of_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (ht : μ t = 0) : μ (s ∪ t) = μ s :=
  le_antisymm ((measure_union_le s t).trans (by rw [ht, add_zero]))
    (measure_mono Set.subset_union_left)

private lemma sq_le_one_sub_sq_iff {u₁ w : ℝ} (hu : |u₁| ≤ 1) :
    u₁ ^ 2 + w ^ 2 ≤ 1 ↔ -Real.sqrt (1 - u₁ ^ 2) ≤ w ∧ w ≤ Real.sqrt (1 - u₁ ^ 2) := by
  have hnonneg : 0 ≤ 1 - u₁ ^ 2 := by nlinarith [abs_le.mp hu]
  rw [← abs_le]
  constructor
  · intro h
    have hsq : w ^ 2 ≤ (Real.sqrt (1 - u₁ ^ 2)) ^ 2 := by rw [Real.sq_sqrt hnonneg]; linarith
    rwa [sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _)] at hsq
  · intro h
    have hsq : w ^ 2 ≤ (Real.sqrt (1 - u₁ ^ 2)) ^ 2 := by
      rwa [sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sq_sqrt hnonneg] at hsq
    linarith

/-- For `|u₁| ≤ 1`, the `u₁`-slice of `unitDisk2D` is `[-√(1 - u₁²), √(1 - u₁²)]`. -/
theorem subsequentSet_unitDisk2D_of_abs_le {u₁ : ℝ} (hu : |u₁| ≤ 1) :
    subsequentSet unitDisk2D 1 (by omega) ![u₁] =
      { v | v 0 ∈ Set.Icc (-Real.sqrt (1 - u₁ ^ 2)) (Real.sqrt (1 - u₁ ^ 2)) } := by
  ext v
  simp only [mem_subsequentSet_iff, mem_unitDisk2D_iff, joinVec_two_one_zero,
    joinVec_two_one_one, Set.mem_ofPred_eq, Set.mem_Icc]
  exact sq_le_one_sub_sq_iff hu

/-- For `1 < |u₁|`, the `u₁`-slice of `unitDisk2D` is empty. -/
theorem subsequentSet_unitDisk2D_of_one_lt_abs {u₁ : ℝ} (hu : 1 < |u₁|) :
    subsequentSet unitDisk2D 1 (by omega) ![u₁] = ∅ := by
  ext v
  simp only [mem_subsequentSet_iff, mem_unitDisk2D_iff, joinVec_two_one_zero,
    joinVec_two_one_one, Set.mem_empty_iff_false, iff_false, not_le]
  have hsq : 1 < u₁ ^ 2 := by rcases lt_abs.mp hu with h | h <;> nlinarith
  nlinarith [sq_nonneg (v 0)]

/-- For `|u₁| ≤ 1`, the 1D slice volume of `unitDisk2D` at `u₁` is `2 √(1 - u₁²)`. -/
theorem volume_subsequentSet_unitDisk2D_of_abs_le {u₁ : ℝ} (hu : |u₁| ≤ 1) :
    volume (subsequentSet unitDisk2D 1 (by omega) ![u₁]) =
      ENNReal.ofReal (2 * Real.sqrt (1 - u₁ ^ 2)) := by
  rw [subsequentSet_unitDisk2D_of_abs_le hu, volume_fin1_Icc, sub_neg_eq_add, two_mul]

/-- For `1 < |u₁|`, the 1D slice volume of `unitDisk2D` at `u₁` is `0`. -/
theorem volume_subsequentSet_unitDisk2D_of_one_lt_abs {u₁ : ℝ} (hu : 1 < |u₁|) :
    volume (subsequentSet unitDisk2D 1 (by omega) ![u₁]) = 0 := by
  rw [subsequentSet_unitDisk2D_of_one_lt_abs hu, measure_empty]

/-- Unified 1D slice-volume formula for `unitDisk2D` for all `u₁ : ℝ`. -/
theorem volume_subsequentSet_unitDisk2D (u₁ : ℝ) :
    volume (subsequentSet unitDisk2D 1 (by omega) ![u₁]) =
      ENNReal.ofReal (2 * Real.sqrt (1 - u₁ ^ 2)) := by
  by_cases hu : |u₁| ≤ 1
  · exact volume_subsequentSet_unitDisk2D_of_abs_le hu
  · have hlt : 1 < |u₁| := lt_of_not_ge hu
    have hle : 1 - u₁ ^ 2 ≤ 0 := by rcases lt_abs.mp hlt with h | h <;> nlinarith
    rw [volume_subsequentSet_unitDisk2D_of_one_lt_abs hlt, Real.sqrt_eq_zero_of_nonpos hle,
      mul_zero, ENNReal.ofReal_zero]

/-- For `|u₁| ≤ 1`, the `u₁`-slice of `shearedDisk2D` is
`[u₁ - √(1 - u₁²), u₁ + √(1 - u₁²)]`. -/
theorem subsequentSet_shearedDisk2D_of_abs_le {u₁ : ℝ} (hu : |u₁| ≤ 1) :
    subsequentSet shearedDisk2D 1 (by omega) ![u₁] =
      { v | v 0 ∈ Set.Icc (u₁ - Real.sqrt (1 - u₁ ^ 2)) (u₁ + Real.sqrt (1 - u₁ ^ 2)) } := by
  ext v
  simp only [mem_subsequentSet_iff, mem_shearedDisk2D_iff, joinVec_two_one_zero,
    joinVec_two_one_one, Set.mem_ofPred_eq, Set.mem_Icc]
  rw [sq_le_one_sub_sq_iff hu]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- For `1 < |u₁|`, the `u₁`-slice of `shearedDisk2D` is empty. -/
theorem subsequentSet_shearedDisk2D_of_one_lt_abs {u₁ : ℝ} (hu : 1 < |u₁|) :
    subsequentSet shearedDisk2D 1 (by omega) ![u₁] = ∅ := by
  ext v
  simp only [mem_subsequentSet_iff, mem_shearedDisk2D_iff, joinVec_two_one_zero,
    joinVec_two_one_one, Set.mem_empty_iff_false, iff_false, not_le]
  have hsq : 1 < u₁ ^ 2 := by rcases lt_abs.mp hu with h | h <;> nlinarith
  nlinarith [sq_nonneg (v 0 - u₁)]

/-- For `|u₁| ≤ 1`, the 1D slice volume of `shearedDisk2D` at `u₁` is `2 √(1 - u₁²)`. -/
theorem volume_subsequentSet_shearedDisk2D_of_abs_le {u₁ : ℝ} (hu : |u₁| ≤ 1) :
    volume (subsequentSet shearedDisk2D 1 (by omega) ![u₁]) =
      ENNReal.ofReal (2 * Real.sqrt (1 - u₁ ^ 2)) := by
  rw [subsequentSet_shearedDisk2D_of_abs_le hu, volume_fin1_Icc]
  congr 1; ring

/-- For `1 < |u₁|`, the 1D slice volume of `shearedDisk2D` at `u₁` is `0`. -/
theorem volume_subsequentSet_shearedDisk2D_of_one_lt_abs {u₁ : ℝ} (hu : 1 < |u₁|) :
    volume (subsequentSet shearedDisk2D 1 (by omega) ![u₁]) = 0 := by
  rw [subsequentSet_shearedDisk2D_of_one_lt_abs hu, measure_empty]

/-- Unified 1D slice-volume formula for `shearedDisk2D` for all `u₁ : ℝ`. -/
theorem volume_subsequentSet_shearedDisk2D (u₁ : ℝ) :
    volume (subsequentSet shearedDisk2D 1 (by omega) ![u₁]) =
      ENNReal.ofReal (2 * Real.sqrt (1 - u₁ ^ 2)) := by
  by_cases hu : |u₁| ≤ 1
  · exact volume_subsequentSet_shearedDisk2D_of_abs_le hu
  · have hlt : 1 < |u₁| := lt_of_not_ge hu
    have hle : 1 - u₁ ^ 2 ≤ 0 := by rcases lt_abs.mp hlt with h | h <;> nlinarith
    rw [volume_subsequentSet_shearedDisk2D_of_one_lt_abs hlt, Real.sqrt_eq_zero_of_nonpos hle,
      mul_zero, ENNReal.ofReal_zero]

/-- `unitDisk2D` has strictly positive and finite 2D Lebesgue measure. -/
theorem volume_unitDisk2D_pos_ne_top :
    0 < volume unitDisk2D ∧ volume unitDisk2D ≠ ⊤ := by
  have hsub_in : Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ⊆ unitDisk2D := by
    intro u hu
    rw [mem_unitDisk2D_iff]
    have h0 := hu 0 (Set.mem_univ _)
    have h1 := hu 1 (Set.mem_univ _)
    nlinarith [h0.1, h0.2, h1.1, h1.2]
  have hbox_in : volume (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)) = 1 := by
    rw [volume_pi_pi]; simp [Real.volume_Icc]; norm_num
  have hbox_out : volume (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) ≠ ⊤ := by
    rw [volume_pi_pi]; simp [Real.volume_Icc]
  exact ⟨lt_of_lt_of_le (by rw [hbox_in]; exact zero_lt_one) (measure_mono hsub_in),
    ne_top_of_le_ne_top hbox_out (measure_mono unitDisk2D_subset_box)⟩

/-- `shearedDisk2D` and `unitDisk2D` have equal 2D Lebesgue measure (via Tonelli slice volumes). -/
theorem volume_shearedDisk2D_eq_unitDisk2D :
    volume shearedDisk2D = volume unitDisk2D := by
  rw [← lintegral_volume_subsequentSet measurableSet_shearedDisk2D 1 (by omega),
    ← lintegral_volume_subsequentSet measurableSet_unitDisk2D 1 (by omega)]
  refine lintegral_congr fun uPrev ↦ ?_
  rw [fin1_eq_singleton uPrev, volume_subsequentSet_shearedDisk2D,
    volume_subsequentSet_unitDisk2D]

/-- `shearedDisk2D` has strictly positive and finite 2D Lebesgue measure. -/
theorem volume_shearedDisk2D_pos_ne_top :
    0 < volume shearedDisk2D ∧ volume shearedDisk2D ≠ ⊤ := by
  rw [volume_shearedDisk2D_eq_unitDisk2D]
  exact volume_unitDisk2D_pos_ne_top

/-- Explicit first-stage MEF density for `unitDisk2D`. -/
theorem mefDensity_unitDisk2D (u₁ : ℝ) :
    mefDensity unitDisk2D 0 ![] u₁ =
      (2 * Real.sqrt (1 - u₁ ^ 2)) / (volume unitDisk2D).toReal := by
  have hpos := volume_unitDisk2D_pos_ne_top
  rw [mefDensity_of_pos_ne_top (by rw [volume_subsequentSet_fin_zero]; exact hpos.1)
    (by rw [volume_subsequentSet_fin_zero]; exact hpos.2), volume_subsequentSet_fin_zero,
    subsequentSet_fin2_zero_snoc, volume_subsequentSet_unitDisk2D,
    ENNReal.toReal_ofReal (by positivity)]

/-- Explicit first-stage MEF density for `shearedDisk2D` (identical to `unitDisk2D`). -/
theorem mefDensity_shearedDisk2D (u₁ : ℝ) :
    mefDensity shearedDisk2D 0 ![] u₁ =
      (2 * Real.sqrt (1 - u₁ ^ 2)) / (volume shearedDisk2D).toReal := by
  have hpos := volume_shearedDisk2D_pos_ne_top
  rw [mefDensity_of_pos_ne_top (by rw [volume_subsequentSet_fin_zero]; exact hpos.1)
    (by rw [volume_subsequentSet_fin_zero]; exact hpos.2), volume_subsequentSet_fin_zero,
    subsequentSet_fin2_zero_snoc, volume_subsequentSet_shearedDisk2D,
    ENNReal.toReal_ofReal (by positivity)]

/-- The first-stage MEF density of `unitDisk2D` is strictly positive on `(-1, 1)`. -/
theorem mefDensity_unitDisk2D_pos {u₁ : ℝ} (hu : u₁ ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < mefDensity unitDisk2D 0 ![] u₁ := by
  rw [mefDensity_unitDisk2D]
  have h1 : 0 < 1 - u₁ ^ 2 := by nlinarith [hu.1, hu.2]
  have hV : 0 < (volume unitDisk2D).toReal :=
    ENNReal.toReal_pos volume_unitDisk2D_pos_ne_top.1.ne' volume_unitDisk2D_pos_ne_top.2
  exact div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr h1)) hV

/-- The first-stage MEF density of `shearedDisk2D` is strictly positive on `(-1, 1)`. -/
theorem mefDensity_shearedDisk2D_pos {u₁ : ℝ} (hu : u₁ ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < mefDensity shearedDisk2D 0 ![] u₁ := by
  rw [mefDensity_shearedDisk2D, volume_shearedDisk2D_eq_unitDisk2D, ← mefDensity_unitDisk2D]
  exact mefDensity_unitDisk2D_pos hu

/-- Explicit formula for the negative log-volume barrier of `unitDisk2D`. -/
theorem negLogSubVol_unitDisk2D (u₁ : ℝ) :
    negLogSubVol unitDisk2D 0 ![] u₁ = -Real.log (2 * Real.sqrt (1 - u₁ ^ 2)) := by
  rw [negLogSubVol_def, subsequentSet_fin2_zero_snoc, volume_subsequentSet_unitDisk2D,
    ENNReal.toReal_ofReal (by positivity)]

/-- The negative log-volume barriers of `shearedDisk2D` and `unitDisk2D` coincide everywhere. -/
theorem negLogSubVol_shearedDisk2D_eq (u₁ : ℝ) :
    negLogSubVol shearedDisk2D 0 ![] u₁ = negLogSubVol unitDisk2D 0 ![] u₁ := by
  rw [negLogSubVol_def, negLogSubVol_def, subsequentSet_fin2_zero_snoc,
    subsequentSet_fin2_zero_snoc, volume_subsequentSet_shearedDisk2D,
    volume_subsequentSet_unitDisk2D]

/-- Exact derivative of the negative log-volume barrier `g(u₁) = -log(2 √(1 - u₁²))` on `(-1, 1)`
for `unitDisk2D`. -/
theorem hasDerivAt_negLogSubVol_unitDisk2D {u₁ : ℝ} (hu : u₁ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (negLogSubVol unitDisk2D 0 ![]) (u₁ / (1 - u₁ ^ 2)) u₁ := by
  have h1 : 0 < 1 - u₁ ^ 2 := by nlinarith [hu.1, hu.2]
  have heq : negLogSubVol unitDisk2D 0 ![] =ᶠ[nhds u₁]
      fun x : ℝ ↦ -(Real.log 2 + Real.log (1 - x ^ 2) / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
    have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [negLogSubVol_unitDisk2D, Real.log_mul two_ne_zero (Real.sqrt_pos.mpr hx1).ne',
      Real.log_sqrt hx1.le]
  have hd_inner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (0 - (2 : ℕ) * u₁ ^ (2 - 1)) u₁ :=
    (hasDerivAt_const u₁ (1 : ℝ)).sub (hasDerivAt_pow 2 u₁)
  have hd_full : HasDerivAt (fun x : ℝ ↦ -(Real.log 2 + Real.log (1 - x ^ 2) / 2))
      (-(0 + ((0 - (2 : ℕ) * u₁ ^ (2 - 1)) / (1 - u₁ ^ 2)) / 2)) u₁ :=
    ((hasDerivAt_const u₁ (Real.log 2)).add ((hd_inner.log h1.ne').div_const 2)).neg
  have hval : -(0 + ((0 - (2 : ℕ) * u₁ ^ (2 - 1)) / (1 - u₁ ^ 2)) / 2) =
      u₁ / (1 - u₁ ^ 2) := by push_cast; ring
  rw [hval] at hd_full
  exact hd_full.congr_of_eventuallyEq heq

/-- Exact derivative of the negative log-volume barrier on `(-1, 1)` for `shearedDisk2D`. -/
theorem hasDerivAt_negLogSubVol_shearedDisk2D {u₁ : ℝ} (hu : u₁ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (negLogSubVol shearedDisk2D 0 ![]) (u₁ / (1 - u₁ ^ 2)) u₁ := by
  rw [show negLogSubVol shearedDisk2D 0 ![] = negLogSubVol unitDisk2D 0 ![] from
    funext negLogSubVol_shearedDisk2D_eq]
  exact hasDerivAt_negLogSubVol_unitDisk2D hu

/-- The negative log-volume barrier of `unitDisk2D` is differentiable on `(-1, 1)`. -/
theorem differentiableOn_negLogSubVol_unitDisk2D :
    DifferentiableOn ℝ (negLogSubVol unitDisk2D 0 ![]) (Set.Ioo (-1) 1) :=
  fun _ hu ↦ (hasDerivAt_negLogSubVol_unitDisk2D hu).differentiableAt.differentiableWithinAt

/-- The negative log-volume barrier of `shearedDisk2D` is differentiable on `(-1, 1)`. -/
theorem differentiableOn_negLogSubVol_shearedDisk2D :
    DifferentiableOn ℝ (negLogSubVol shearedDisk2D 0 ![]) (Set.Ioo (-1) 1) :=
  fun _ hu ↦ (hasDerivAt_negLogSubVol_shearedDisk2D hu).differentiableAt.differentiableWithinAt

/-- The negative log-volume barrier of `unitDisk2D` is strictly convex on `(-1, 1)`. -/
theorem strictConvexOn_negLogSubVol_unitDisk2D :
    StrictConvexOn ℝ (Set.Ioo (-1) 1) (negLogSubVol unitDisk2D 0 ![]) := by
  have hmono :
      StrictMonoOn (deriv (negLogSubVol unitDisk2D 0 ![])) (interior (Set.Ioo (-1) 1)) := by
    rw [interior_Ioo]
    intro a ha b hb hab
    rw [(hasDerivAt_negLogSubVol_unitDisk2D ha).deriv,
      (hasDerivAt_negLogSubVol_unitDisk2D hb).deriv]
    have ha1 : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
    have hb1 : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
    rw [div_lt_div_iff₀ ha1 hb1]
    have hab_prod : 0 < 1 + a * b := by nlinarith [ha.1, ha.2, hb.1, hb.2]
    nlinarith [mul_pos (sub_pos.mpr hab) hab_prod]
  exact hmono.strictConvexOn_of_deriv (convex_Ioo (-1) 1)
    differentiableOn_negLogSubVol_unitDisk2D.continuousOn

/-- The negative log-volume barrier of `shearedDisk2D` is strictly convex on `(-1, 1)`. -/
theorem strictConvexOn_negLogSubVol_shearedDisk2D :
    StrictConvexOn ℝ (Set.Ioo (-1) 1) (negLogSubVol shearedDisk2D 0 ![]) := by
  rw [show negLogSubVol shearedDisk2D 0 ![] = negLogSubVol unitDisk2D 0 ![] from
    funext negLogSubVol_shearedDisk2D_eq]
  exact strictConvexOn_negLogSubVol_unitDisk2D

/-! ### Erratum 1 (`ass:1` / `lemma:measurability`): slicewise-Borel constraints -/

private lemma exists_not_measurableSet_subset_Icc :
    ∃ V : Set ℝ, V ⊆ Set.Icc (0 : ℝ) 1 ∧ ¬ MeasurableSet V := by
  have hborel : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (Set.range (Set.Iio : ℝ → Set ℝ)) :=
    (BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iio ℝ)
  have hcard_gen : Cardinal.mk (Set.range (Set.Iio : ℝ → Set ℝ)) ≤ Cardinal.continuum :=
    Cardinal.mk_range_le.trans (by rw [Cardinal.mk_real])
  have hcard_meas : Cardinal.mk { t : Set ℝ | MeasurableSet t } ≤ Cardinal.continuum := by
    have hset : { t : Set ℝ | MeasurableSet t } =
        { t : Set ℝ | @MeasurableSet ℝ
          (MeasurableSpace.generateFrom (Set.range (Set.Iio : ℝ → Set ℝ))) t } := by
      ext t
      exact Eq.to_iff (congrFun (congrArg (@MeasurableSet ℝ) hborel) t)
    rw [hset]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum hcard_gen
  have hex : ∃ W : Set ℝ, ¬ MeasurableSet W := by
    by_contra hall
    push Not at hall
    have huniv : { t : Set ℝ | MeasurableSet t } = Set.univ := Set.eq_univ_of_forall hall
    rw [huniv, Cardinal.mk_univ, Cardinal.mk_set, Cardinal.mk_real] at hcard_meas
    exact not_lt_of_ge hcard_meas (Cardinal.cantor Cardinal.continuum)
  rcases hex with ⟨W, hW⟩
  have hex_int : ∃ n : ℤ, ¬ MeasurableSet (W ∩ Set.Icc (n : ℝ) (n + 1)) := by
    by_contra hall
    push Not at hall
    have hEq : W = ⋃ n : ℤ, W ∩ Set.Icc (n : ℝ) (n + 1) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun hx ↦ ⟨Int.floor x, hx, Int.floor_le x, (Int.lt_floor_add_one x).le⟩,
        fun ⟨_, hx, _⟩ ↦ hx⟩
    rw [hEq] at hW
    exact hW (MeasurableSet.iUnion hall)
  rcases hex_int with ⟨n, hn⟩
  refine ⟨(fun x : ℝ ↦ x + (n : ℝ)) ⁻¹' (W ∩ Set.Icc (n : ℝ) (n + 1)), ?_, ?_⟩
  · intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  · intro hV
    have hmeas : MeasurableSet
        ((fun y : ℝ ↦ y - (n : ℝ)) ⁻¹'
          ((fun x : ℝ ↦ x + (n : ℝ)) ⁻¹' (W ∩ Set.Icc (n : ℝ) (n + 1)))) :=
      hV.preimage (measurable_id.sub measurable_const)
    have hpre : ((fun y : ℝ ↦ y - (n : ℝ)) ⁻¹'
          ((fun x : ℝ ↦ x + (n : ℝ)) ⁻¹' (W ∩ Set.Icc (n : ℝ) (n + 1)))) =
        W ∩ Set.Icc (n : ℝ) (n + 1) := by
      ext y; simp [add_comm]
    rw [hpre] at hmeas
    exact hn hmeas

/-- Counterexample for slicewise-Borel time-coupling constraints: on the compact action space
`U = [0, 1]` with `x₀ = 0`, Borel transition maps preserving the state constraints, fiberwise Borel
time-coupling constraints with `Uc ⊆ U`, and nonempty feasible set, neither `feasibleSet` nor
`feasibleSetOffline` is Borel measurable. -/
theorem erratum_slicewise_borel_not_measurable :
    ∃ (U : Set ℝ)
      (f : (t : Fin 2) → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ))
      (x₀ : Fin 1 → ℝ)
      (X : (t : Fin 3) → (Fin t.1 → (Fin 1 → ℝ)) → (Fin t.1 → ℝ) → Set (Fin 1 → ℝ))
      (Uc : (t : Fin 2) → (Fin t.1 → (Fin 1 → ℝ)) → (Fin t.1 → ℝ) → Set ℝ),
      IsClosed U ∧ Bornology.IsBounded U ∧ x₀ = 0 ∧
      (∀ t : Fin 2, Measurable fun p : (Fin 1 → ℝ) × ℝ ↦ f t p.1 p.2) ∧
      (∀ (t : Fin 3) (xPrev : Fin t.1 → (Fin 1 → ℝ)) (uPrev : Fin t.1 → ℝ),
        MeasurableSet (X t xPrev uPrev)) ∧
      (∀ (t : Fin 2) (xPrev : Fin t.1 → (Fin 1 → ℝ)) (uPrev : Fin t.1 → ℝ),
        MeasurableSet (Uc t xPrev uPrev) ∧ Uc t xPrev uPrev ⊆ U) ∧
      (∀ (t : Fin 2) (xPrev : Fin t.1 → (Fin 1 → ℝ)) (uPrev : Fin t.1 → ℝ)
        (x : Fin 1 → ℝ) (u : ℝ),
        x ∈ X t.castSucc xPrev uPrev → u ∈ Uc t xPrev uPrev →
          f t x u ∈ X t.succ (Fin.snoc xPrev x) (Fin.snoc uPrev u)) ∧
      (feasibleSet U f x₀ X Uc).Nonempty ∧
      ¬ MeasurableSet (feasibleSet U f x₀ X Uc) ∧
      ¬ MeasurableSet (feasibleSetOffline U f x₀ (fun t ↦ X t.castSucc) Uc) := by
  rcases exists_not_measurableSet_subset_Icc with ⟨V, hVsub, hVnot⟩
  have hVne : V.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hVnot (hemp ▸ MeasurableSet.empty)
  let U : Set ℝ := Set.Icc (0 : ℝ) 1
  let f : (t : Fin 2) → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ x _ ↦ x
  let x₀ : Fin 1 → ℝ := 0
  let X : (t : Fin 3) → (Fin t.1 → (Fin 1 → ℝ)) → (Fin t.1 → ℝ) → Set (Fin 1 → ℝ) :=
    fun _ _ _ ↦ Set.univ
  let Uc : (t : Fin 2) → (Fin t.1 → (Fin 1 → ℝ)) → (Fin t.1 → ℝ) → Set ℝ :=
    fun t ↦ match t with
      | ⟨0, _⟩ => fun _ _ ↦ Set.Icc (0 : ℝ) 1
      | ⟨1, _⟩ => fun _ uPrev ↦ { y : ℝ | uPrev 0 ∈ V ∧ y ∈ Set.Icc (0 : ℝ) 1 }
  have hfeq : feasibleSet U f x₀ X Uc =
      feasibleSetOffline U f x₀ (fun t ↦ X t.castSucc) Uc := by
    ext u
    simp [mem_feasibleSet_iff, mem_feasibleSetOffline_iff, X]
  have hnot : ¬ MeasurableSet (feasibleSet U f x₀ X Uc) := by
    intro hS
    let g : ℝ → (Fin 2 → ℝ) := fun x ↦ ![x, 0]
    have hg : Measurable g :=
      measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> [exact measurable_id; exact measurable_const]
    have hpre : g ⁻¹' feasibleSet U f x₀ X Uc = V := by
      ext x
      simp only [Set.mem_preimage, mem_feasibleSet_iff]
      constructor
      · rintro ⟨_, _, hUc⟩
        have h1 := hUc 1
        dsimp only [Uc, g, Set.mem_ofPred_eq] at h1
        simpa [prefixVec_apply] using h1.1
      · intro hxV
        refine ⟨fun t ↦ ?_, fun _ ↦ Set.mem_univ _, fun t ↦ ?_⟩
        · fin_cases t <;> [exact hVsub hxV; exact ⟨le_rfl, zero_le_one⟩]
        · rcases t with ⟨k, hk⟩
          match k, hk with
          | 0, _ => exact hVsub hxV
          | 1, _ =>
            dsimp only [Uc, g, Set.mem_ofPred_eq]
            exact ⟨by simpa [prefixVec_apply] using hxV, le_rfl, zero_le_one⟩
    rw [← hpre] at hVnot
    exact hVnot (hS.preimage hg)
  refine ⟨U, f, x₀, X, Uc, isClosed_Icc, Metric.isBounded_Icc 0 1, rfl,
    fun _ ↦ measurable_fst, fun _ _ _ ↦ MeasurableSet.univ, ?_, fun _ _ _ _ _ _ _ ↦ Set.mem_univ _,
    ?_, hnot, hfeq ▸ hnot⟩
  · intro t _ uPrev
    rcases t with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact ⟨measurableSet_Icc, Set.Subset.rfl⟩
    | 1, _ =>
      dsimp only [Uc]
      refine ⟨?_, fun y hy ↦ hy.2⟩
      by_cases h : uPrev 0 ∈ V
      · have hEq : { y : ℝ | uPrev 0 ∈ V ∧ y ∈ Set.Icc (0 : ℝ) 1 } = Set.Icc 0 1 := by
          ext y; simp [h]
        rw [hEq]; exact measurableSet_Icc
      · have hEq : { y : ℝ | uPrev 0 ∈ V ∧ y ∈ Set.Icc (0 : ℝ) 1 } = ∅ := by
          ext y; simp [h]
        rw [hEq]; exact MeasurableSet.empty
  · rcases hVne with ⟨v₀, hv₀⟩
    refine ⟨![v₀, 0], mem_feasibleSet_iff.mpr ⟨fun t ↦ ?_, fun _ ↦ Set.mem_univ _, fun t ↦ ?_⟩⟩
    · fin_cases t <;> [exact hVsub hv₀; exact ⟨le_rfl, zero_le_one⟩]
    · rcases t with ⟨k, hk⟩
      match k, hk with
      | 0, _ => exact hVsub hv₀
      | 1, _ =>
        dsimp only [Uc, Set.mem_ofPred_eq]
        exact ⟨by simpa [prefixVec_apply] using hv₀, le_rfl, zero_le_one⟩

/-! ### Continuous density codomain `[0, ∞)` vs. `[0, 1]` -/

/-- Counterexample for bounded continuous densities: on the closed bounded action space
`U = [0, 1/2]` (`T = 1`, `S = U^1`), the explicit MEF density takes value `2 > 1` on `U`, and no
function `p : ℝ → ℝ` supported on `U` with `0 ≤ p u ≤ 1` can integrate to `1`. -/
theorem erratum_density_exceeds_one :
    let U : Set ℝ := Set.Icc (0 : ℝ) (1 / 2)
    let S : Set (Fin 1 → ℝ) := Set.univ.pi fun _ : Fin 1 ↦ U
    IsClosed U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧
    0 < volume S ∧ volume S ≠ ⊤ ∧
    mefDensity S 0 ![] (1 / 4) = 2 ∧
    1 < mefDensity S 0 ![] (1 / 4) ∧
    (∀ p : ℝ → ℝ, (∀ u, 0 ≤ p u ∧ p u ≤ 1) → (∀ u, u ∉ U → p u = 0) → ∫ u, p u ≠ 1) := by
  intro U S
  have hvolU : volume U = ENNReal.ofReal (1 / 2) := by simp [U, Real.volume_Icc]
  have hvolS : volume S = ENNReal.ofReal (1 / 2) := by rw [volume_pi_pi]; simp [hvolU]
  have hSpos : 0 < volume S := by rw [hvolS]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hStop : volume S ≠ ⊤ := by rw [hvolS]; exact ENNReal.ofReal_ne_top
  have hmef : mefDensity S 0 ![] (1 / 4) = 2 := by
    rw [mefDensity_of_pos_ne_top (by rwa [volume_subsequentSet_fin_zero])
      (by rwa [volume_subsequentSet_fin_zero]), volume_subsequentSet_fin_zero]
    have hmem : Fin.snoc (![] : Fin 0 → ℝ) (1 / 4) ∈ S := by
      intro i _; fin_cases i; simp [U]; norm_num
    have hnum : volume (subsequentSet S ((0 : Fin 1).1 + 1) (0 : Fin 1).2 (Fin.snoc ![] (1 / 4))) =
        1 := volume_subsequentSet_top_of_mem hmem
    rw [hnum, ENNReal.toReal_one, hvolS, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  refine ⟨isClosed_Icc, Metric.isBounded_Icc 0 (1 / 2), ⟨0, le_rfl, by norm_num⟩,
    hSpos, hStop, hmef, by linarith, ?_⟩
  intro p hp01 hpsupp
  by_cases hint : Integrable p volume
  · have hbound : Integrable (U.indicator fun _ : ℝ ↦ (1 : ℝ)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (hs := by rw [hvolU]; exact ENNReal.ofReal_ne_top))
    have hle : ∫ u, p u ≤ ∫ u, U.indicator (fun _ : ℝ ↦ (1 : ℝ)) u := by
      refine integral_mono hint hbound fun u ↦ ?_
      by_cases hu : u ∈ U
      · rw [Set.indicator_of_mem hu]; exact (hp01 u).2
      · rw [Set.indicator_of_notMem hu, hpsupp u hu]
    have hind : ∫ u, U.indicator (fun _ : ℝ ↦ (1 : ℝ)) u = 1 / 2 := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, hvolU, ENNReal.toReal_ofReal (by norm_num)]
    linarith
  · rw [integral_undef hint]; norm_num

/-! ### Zero-measure prefix slice in 3D -/

/-- Compact 3D set consisting of the unit cube `[0, 1]³` together with the 1D segment
`{2} × {0} × [0, 1]`, whose `u_0 = 2` slice has 2D Lebesgue measure `0` even though its
`(u_0, u_1) = (2, 0)` slice has 1D Lebesgue measure `1`. -/
def spikeSet3D : Set (Fin 3 → ℝ) :=
  (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) ∪
    { u | u 0 = 2 ∧ u 1 = 0 ∧ u 2 ∈ Set.Icc (0 : ℝ) 1 }

/-- Unfolding lemma for `spikeSet3D`. -/
theorem spikeSet3D_def :
    spikeSet3D = (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) ∪
      { u | u 0 = 2 ∧ u 1 = 0 ∧ u 2 ∈ Set.Icc (0 : ℝ) 1 } := by rfl

@[simp]
theorem mem_spikeSet3D_iff {u : Fin 3 → ℝ} :
    u ∈ spikeSet3D ↔
      (∀ i : Fin 3, u i ∈ Set.Icc (0 : ℝ) 1) ∨
        (u 0 = 2 ∧ u 1 = 0 ∧ u 2 ∈ Set.Icc (0 : ℝ) 1) := by
  simp only [spikeSet3D_def, Set.mem_union, Set.mem_univ_pi, Set.mem_ofPred_eq]

/-- Counterexample for zero-measure prefix slices: `spikeSet3D` is compact, Borel measurable,
contained in `[0, 2]³`, and has volume `1`, yet at `uPrev = ![2]` we have `volume (S(![2])) = 0`
while `volume (S(![2, 0])) = 1 > 0`, and
`mefDensity spikeSet3D 1 ![2] 0 ≤ mefDensity spikeSet3D 1 ![2] 1` while
`volume (S(![2, 1])) < volume (S(![2, 0]))`. -/
theorem erratum_zero_denom_nonzero_numer_and_coro1 :
    IsCompact spikeSet3D ∧
    MeasurableSet spikeSet3D ∧
    spikeSet3D ⊆ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 2) ∧
    volume spikeSet3D = 1 ∧
    0 < volume spikeSet3D ∧ volume spikeSet3D ≠ ⊤ ∧
    volume (subsequentSet spikeSet3D 1 (by omega) ![2]) = 0 ∧
    volume (subsequentSet spikeSet3D 2 (by omega) ![2, 0]) = 1 ∧
    0 < volume (subsequentSet spikeSet3D 2 (by omega) ![2, 0]) ∧
    mefDensity spikeSet3D 1 ![2] 0 ≤ mefDensity spikeSet3D 1 ![2] 1 ∧
    volume (subsequentSet spikeSet3D 2 (by omega) ![2, 1]) <
      volume (subsequentSet spikeSet3D 2 (by omega) ![2, 0]) := by
  let spike : Set (Fin 3 → ℝ) := { u | u 0 = 2 ∧ u 1 = 0 ∧ u 2 ∈ Set.Icc (0 : ℝ) 1 }
  have hspike_pi : spike = Set.univ.pi ![({2} : Set ℝ), {0}, Set.Icc (0 : ℝ) 1] := by
    ext u
    constructor
    · rintro ⟨h0, h1, h2⟩ i _
      fin_cases i <;> [exact h0; exact h1; exact h2]
    · intro h
      exact ⟨h 0 (Set.mem_univ _), h 1 (Set.mem_univ _), h 2 (Set.mem_univ _)⟩
  have hcomp_spike : IsCompact spike := by
    rw [hspike_pi]
    refine isCompact_univ_pi fun i ↦ ?_
    fin_cases i
    · exact isCompact_singleton
    · exact isCompact_singleton
    · exact isCompact_Icc
  have hcomp : IsCompact spikeSet3D :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).union hcomp_spike
  have hvol_spike : volume spike = 0 := by
    rw [hspike_pi, volume_pi_pi, Fin.prod_univ_three]; simp
  have hvol_cube : volume (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [volume_pi_pi]; simp [Real.volume_Icc]
  have hvol_total : volume spikeSet3D = 1 := by
    rw [spikeSet3D_def]
    exact (measure_union_eq_of_null hvol_spike).trans hvol_cube
  have hsub_box : spikeSet3D ⊆ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 2) := by
    intro u hu i _
    rw [mem_spikeSet3D_iff] at hu
    rcases hu with hcube | ⟨h0, h1, h2⟩
    · exact ⟨(hcube i).1, (hcube i).2.trans (by norm_num)⟩
    · fin_cases i <;> dsimp
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨h2.1, h2.2.trans (by norm_num)⟩
  have hslice1 : subsequentSet spikeSet3D 1 (by omega) ![2] =
      Set.univ.pi ![({0} : Set ℝ), Set.Icc (0 : ℝ) 1] := by
    ext v
    simp only [mem_subsequentSet_iff, mem_spikeSet3D_iff, Set.mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_singleton_iff]
    have h0 : joinVec (T := 3) 1 (by omega) (![2], v) 0 = 2 := by
      rw [joinVec_apply_lt 1 (by omega) _ _ (by omega)]; rfl
    have h1 : joinVec (T := 3) 1 (by omega) (![2], v) 1 = v 0 := by
      rw [joinVec_apply_ge 1 (by omega) _ _ (by omega)]; rfl
    have h2 : joinVec (T := 3) 1 (by omega) (![2], v) 2 = v 1 := by
      rw [joinVec_apply_ge 1 (by omega) _ _ (by omega)]; rfl
    rw [h0, h1, h2]
    constructor
    · rintro (hcube | ⟨_, hv0, hv1⟩)
      · have h0' := hcube 0; rw [h0] at h0'; linarith [h0'.2]
      · exact ⟨hv0, hv1⟩
    · rintro ⟨hv0, hv1⟩; exact Or.inr ⟨rfl, hv0, hv1⟩
  have hvol1 : volume (subsequentSet spikeSet3D 1 (by omega) ![2]) = 0 := by
    rw [hslice1, volume_pi_pi, Fin.prod_univ_two]; simp
  have hslice20 : subsequentSet spikeSet3D 2 (by omega) ![2, 0] =
      Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1 := by
    ext v
    simp only [mem_subsequentSet_iff, mem_spikeSet3D_iff, Set.mem_univ_pi, Fin.forall_fin_one]
    have h0 : joinVec (T := 3) 2 (by omega) (![2, 0], v) 0 = 2 := by
      rw [joinVec_apply_lt 2 (by omega) _ _ (by omega)]; rfl
    have h1 : joinVec (T := 3) 2 (by omega) (![2, 0], v) 1 = 0 := by
      rw [joinVec_apply_lt 2 (by omega) _ _ (by omega)]; rfl
    have h2 : joinVec (T := 3) 2 (by omega) (![2, 0], v) 2 = v 0 := by
      rw [joinVec_apply_ge 2 (by omega) _ _ (by omega)]; rfl
    rw [h0, h1, h2]
    constructor
    · rintro (hcube | ⟨_, _, hv⟩)
      · have h0' := hcube 0; rw [h0] at h0'; linarith [h0'.2]
      · exact hv
    · intro hv; exact Or.inr ⟨rfl, rfl, hv⟩
  have hvol20 : volume (subsequentSet spikeSet3D 2 (by omega) ![2, 0]) = 1 := by
    rw [hslice20, volume_pi_pi]; simp [Real.volume_Icc]
  have hslice21 : subsequentSet spikeSet3D 2 (by omega) ![2, 1] = ∅ := by
    ext v
    simp only [mem_subsequentSet_iff, mem_spikeSet3D_iff, Set.mem_empty_iff_false, iff_false]
    have h0 : joinVec (T := 3) 2 (by omega) (![2, 1], v) 0 = 2 := by
      rw [joinVec_apply_lt 2 (by omega) _ _ (by omega)]; rfl
    have h1 : joinVec (T := 3) 2 (by omega) (![2, 1], v) 1 = 1 := by
      rw [joinVec_apply_lt 2 (by omega) _ _ (by omega)]; rfl
    rw [h0, h1]
    rintro (hcube | ⟨_, h10, _⟩)
    · have h0' := hcube 0; rw [h0] at h0'; linarith [h0'.2]
    · norm_num at h10
  have hvol21 : volume (subsequentSet spikeSet3D 2 (by omega) ![2, 1]) = 0 := by
    rw [hslice21, measure_empty]
  have hmef0 : mefDensity spikeSet3D 1 ![2] 0 = 0 := mefDensity_eq_zero_of_eq_zero hvol1 0
  have hmef1 : mefDensity spikeSet3D 1 ![2] 1 = 0 := mefDensity_eq_zero_of_eq_zero hvol1 1
  refine ⟨hcomp, hcomp.measurableSet, hsub_box, hvol_total,
    by rw [hvol_total]; exact zero_lt_one, by rw [hvol_total]; exact one_ne_top,
    hvol1, hvol20, by rw [hvol20]; exact zero_lt_one,
    by rw [hmef0, hmef1], by rw [hvol21, hvol20]; exact zero_lt_one⟩

/-! ### Erratum 4 (`lemma:connection`): isolated zero-measure minimizer -/

/-- Compact 2D set `[0, 1]² ∪ {(2, 2)}` with an isolated zero-measure feasible point. -/
def isolatedPointSet2D : Set (Fin 2 → ℝ) :=
  (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) ∪ {![(2 : ℝ), 2]}

/-- Unfolding lemma for `isolatedPointSet2D`. -/
theorem isolatedPointSet2D_def :
    isolatedPointSet2D = (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) ∪ {![(2 : ℝ), 2]} := by
  rfl

@[simp]
theorem mem_isolatedPointSet2D_iff {u : Fin 2 → ℝ} :
    u ∈ isolatedPointSet2D ↔
      (∀ i : Fin 2, u i ∈ Set.Icc (0 : ℝ) 1) ∨ u = ![(2 : ℝ), 2] := by
  simp only [isolatedPointSet2D_def, Set.mem_union, Set.mem_univ_pi, Set.mem_singleton_iff]

/-- Counterexample with an isolated feasible optimum:
on `isolatedPointSet2D = [0, 1]² ∪ {(2, 2)}` with smooth strictly convex costs
`c_t(u) = (u - 2)²`, the offline constrained infimum is `0` (attained at `(2, 2)`), whereas for
every `β > 0` the unconstrained MEF-penalized infimum over `[0, 2]²` equals `2`, strictly above
`0 + β log (volume.real isolatedPointSet2D) = 0`. -/
theorem erratum_lemma_connection_isolated_point :
    let U : Set ℝ := Set.Icc (0 : ℝ) 2
    let c : Fin 2 → ℝ → ℝ := fun _ u ↦ (u - 2) ^ 2
    IsCompact isolatedPointSet2D ∧
    MeasurableSet isolatedPointSet2D ∧
    isolatedPointSet2D ⊆ Set.univ.pi (fun _ : Fin 2 ↦ U) ∧
    volume isolatedPointSet2D = 1 ∧
    (⨅ u ∈ isolatedPointSet2D, ((∑ t : Fin 2, c t (u t) : ℝ) : EReal)) = 0 ∧
    (∀ β : ℝ, 0 < β →
      (⨅ u ∈ Set.univ.pi (fun _ : Fin 2 ↦ U),
        penalizedTotalObj c β isolatedPointSet2D u) = (2 : EReal) ∧
      ((0 + β * Real.log (volume.real isolatedPointSet2D) : ℝ) : EReal) <
        ⨅ u ∈ Set.univ.pi (fun _ : Fin 2 ↦ U),
          penalizedTotalObj c β isolatedPointSet2D u) := by
  intro U c
  have hcomp : IsCompact isolatedPointSet2D :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).union isCompact_singleton
  have hsub : isolatedPointSet2D ⊆ Set.univ.pi (fun _ : Fin 2 ↦ U) := by
    intro u hu i _
    rw [mem_isolatedPointSet2D_iff] at hu
    rcases hu with hcube | rfl
    · exact ⟨(hcube i).1, (hcube i).2.trans (by norm_num)⟩
    · fin_cases i <;> exact ⟨by norm_num, le_rfl⟩
  have hvol : volume isolatedPointSet2D = 1 := by
    rw [isolatedPointSet2D_def, measure_union_eq_of_null (measure_singleton _), volume_pi_pi]
    simp [Real.volume_Icc]
  have hoff : (⨅ u ∈ isolatedPointSet2D, ((∑ t : Fin 2, c t (u t) : ℝ) : EReal)) = 0 := by
    refine le_antisymm ?_ ?_
    · refine iInf₂_le_of_le ![(2 : ℝ), 2] (mem_isolatedPointSet2D_iff.mpr (Or.inr rfl)) ?_
      simp [c, Fin.sum_univ_two]
    · refine le_iInf₂ fun u _ ↦ ?_
      have hnn : (0 : ℝ) ≤ ∑ t : Fin 2, c t (u t) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact_mod_cast hnn
  have hslice_in : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      volume (subsequentSet isolatedPointSet2D 1 (by omega) ![x]) = 1 := by
    intro x hx
    have heq : subsequentSet isolatedPointSet2D 1 (by omega) ![x] =
        { v : Fin 1 → ℝ | v 0 ∈ Set.Icc (0 : ℝ) 1 } := by
      ext v
      simp only [mem_subsequentSet_iff, mem_isolatedPointSet2D_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (hcube | hpt)
        · have h1 := hcube 1; rwa [joinVec_two_one_one] at h1
        · have h0 := congrFun hpt 0; rw [joinVec_two_one_zero] at h0; simp at h0; linarith [hx.2]
      · intro hv
        refine Or.inl fun i ↦ ?_
        fin_cases i <;> dsimp
        · rwa [joinVec_two_one_zero]
        · rwa [joinVec_two_one_one]
    rw [heq, volume_fin1_Icc]; simp
  have hslice_out : ∀ x ∉ Set.Icc (0 : ℝ) 1,
      volume (subsequentSet isolatedPointSet2D 1 (by omega) ![x]) = 0 := by
    intro x hx
    have hsub_sing : subsequentSet isolatedPointSet2D 1 (by omega) ![x] ⊆ {![(2 : ℝ)]} := by
      intro v hv
      rw [mem_subsequentSet_iff, mem_isolatedPointSet2D_iff] at hv
      rcases hv with hcube | hpt
      · have h0 := hcube 0; rw [joinVec_two_one_zero] at h0; exact (hx h0).elim
      · have h1 := congrFun hpt 1
        rw [joinVec_two_one_one] at h1
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
        exact Set.mem_singleton_iff.mpr (by rw [fin1_eq_singleton v, h1])
    exact measure_mono_null hsub_sing (measure_singleton _)
  have hmef0_in : ∀ x ∈ Set.Icc (0 : ℝ) 1, mefDensity isolatedPointSet2D 0 ![] x = 1 := by
    intro x hx
    rw [mefDensity_of_pos_ne_top (by rw [volume_subsequentSet_fin_zero, hvol]; exact zero_lt_one)
      (by rw [volume_subsequentSet_fin_zero, hvol]; exact one_ne_top),
      volume_subsequentSet_fin_zero, hvol, subsequentSet_fin2_zero_snoc, hslice_in x hx,
      ENNReal.toReal_one, div_one]
  have hmef0_out : ∀ x ∉ Set.Icc (0 : ℝ) 1, mefDensity isolatedPointSet2D 0 ![] x = 0 := by
    intro x hx
    rw [mefDensity_of_pos_ne_top (by rw [volume_subsequentSet_fin_zero, hvol]; exact zero_lt_one)
      (by rw [volume_subsequentSet_fin_zero, hvol]; exact one_ne_top),
      volume_subsequentSet_fin_zero, hvol, subsequentSet_fin2_zero_snoc, hslice_out x hx,
      ENNReal.toReal_zero, zero_div]
  have hmef1_in : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      mefDensity isolatedPointSet2D 1 ![x] y = 1 := by
    intro x hx y hy
    have hden : volume (subsequentSet isolatedPointSet2D (1 : Fin 2).1 (1 : Fin 2).2.le ![x]) = 1 :=
      hslice_in x hx
    have hmem : Fin.snoc ![x] y ∈ isolatedPointSet2D := by
      rw [mem_isolatedPointSet2D_iff]
      refine Or.inl fun i ↦ ?_
      fin_cases i <;> [simpa using hx; simpa using hy]
    have hnum : volume (subsequentSet isolatedPointSet2D ((1 : Fin 2).1 + 1) (1 : Fin 2).2
        (Fin.snoc ![x] y)) = 1 := volume_subsequentSet_top_of_mem hmem
    rw [mefDensity_of_pos_ne_top (by rw [hden]; exact zero_lt_one)
      (by rw [hden]; exact one_ne_top), hden, hnum, ENNReal.toReal_one, div_one]
  have hmef1_not_y : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∉ Set.Icc (0 : ℝ) 1,
      mefDensity isolatedPointSet2D 1 ![x] y = 0 := by
    intro x hx y hy
    have hden : volume (subsequentSet isolatedPointSet2D (1 : Fin 2).1 (1 : Fin 2).2.le ![x]) = 1 :=
      hslice_in x hx
    have hnmem : Fin.snoc ![x] y ∉ isolatedPointSet2D := by
      rw [mem_isolatedPointSet2D_iff]
      rintro (hcube | hpt)
      · exact hy (by simpa using hcube 1)
      · have h0 := congrFun hpt 0; simp at h0; linarith [hx.2]
    have hnum : volume (subsequentSet isolatedPointSet2D ((1 : Fin 2).1 + 1) (1 : Fin 2).2
        (Fin.snoc ![x] y)) = 0 := volume_subsequentSet_top_of_not_mem hnmem
    rw [mefDensity_of_pos_ne_top (by rw [hden]; exact zero_lt_one)
      (by rw [hden]; exact one_ne_top), hden, hnum, ENNReal.toReal_zero, zero_div]
  refine ⟨hcomp, hcomp.measurableSet, hsub, hvol, hoff, fun β hβ ↦ ?_⟩
  have hinf : (⨅ u ∈ Set.univ.pi (fun _ : Fin 2 ↦ U),
      penalizedTotalObj c β isolatedPointSet2D u) = (2 : EReal) := by
    refine le_antisymm ?_ ?_
    · have h11 : (![(1 : ℝ), 1] : Fin 2 → ℝ) ∈ Set.univ.pi (fun _ : Fin 2 ↦ U) := by
        intro i _; fin_cases i <;> exact ⟨by norm_num, by norm_num⟩
      refine iInf₂_le_of_le ![1, 1] h11 ?_
      rw [penalizedTotalObj_def, Fin.sum_univ_two, prefixVec_fin_zero, prefixVec_fin2_one]
      have h1in : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [ppcStageObj_of_pos (by rw [hmef0_in 1 h1in]; exact zero_lt_one),
        ppcStageObj_of_pos (by rw [hmef1_in 1 h1in 1 h1in]; exact zero_lt_one),
        hmef0_in 1 h1in, hmef1_in 1 h1in 1 h1in, Real.log_one]
      norm_num [c]
    · refine le_iInf₂ fun u _ ↦ ?_
      rw [penalizedTotalObj_def, Fin.sum_univ_two, prefixVec_fin_zero, prefixVec_fin2_one]
      by_cases hu0 : u 0 ∈ Set.Icc (0 : ℝ) 1
      · by_cases hu1 : u 1 ∈ Set.Icc (0 : ℝ) 1
        · rw [ppcStageObj_of_pos (by rw [hmef0_in (u 0) hu0]; exact zero_lt_one),
            ppcStageObj_of_pos (by rw [hmef1_in (u 0) hu0 (u 1) hu1]; exact zero_lt_one),
            hmef0_in (u 0) hu0, hmef1_in (u 0) hu0 (u 1) hu1, Real.log_one, mul_zero, sub_zero]
          change ((2 : ℝ) : EReal) ≤ _
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]
          dsimp only [c]
          nlinarith [hu0.2, hu1.2]
        · rw [ppcStageObj_of_pos (by rw [hmef0_in (u 0) hu0]; exact zero_lt_one),
            ppcStageObj_of_nonpos hβ (by rw [hmef1_not_y (u 0) hu0 (u 1) hu1]), EReal.coe_add_top]
          exact le_top
      · rw [ppcStageObj_of_nonpos hβ (by rw [hmef0_out (u 0) hu0]),
          ppcStageObj_of_nonpos hβ (by rw [mefDensity_eq_zero_of_eq_zero (hslice_out (u 0) hu0)]),
          EReal.top_add_top]
        exact le_top
  refine ⟨hinf, ?_⟩
  rw [hinf, measureReal_def, hvol, ENNReal.toReal_one, Real.log_one]
  norm_num

/-! ### Erratum 5 (`thm:optimality`): obstructions to PPC tuning parameter existence -/

private lemma strictConvexOn_sq_sub (a : ℝ) :
    StrictConvexOn ℝ Set.univ (fun u : ℝ ↦ (u - a) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hshift : α * x + β * y - a = α * (x - a) + β * (y - a) := by
    have hb : β = 1 - α := by linarith
    subst hb; ring
  rw [hshift, convex_sq_identity (x - a) (y - a) α β hαβ]
  have hdiff : x - a - (y - a) = x - y := by ring
  rw [hdiff]
  nlinarith [mul_pos (mul_pos hα hβ) hsq]

private lemma differentiable_sq_sub (a : ℝ) :
    Differentiable ℝ (fun u : ℝ ↦ (u - a) ^ 2) :=
  (differentiable_id.sub (differentiable_const a)).pow 2

private lemma mem_positiveCore_shearedDisk2D {u : Fin 2 → ℝ}
    (hu : u ∈ shearedDisk2D) (hu0 : u 0 ∈ Set.Ioo (-1 : ℝ) 1) :
    u ∈ positiveCore shearedDisk2D := by
  rw [mem_positiveCore_iff]
  refine ⟨hu, fun t ↦ ?_⟩
  fin_cases t
  · rw [volume_subsequentSet_zero]
    exact volume_shearedDisk2D_pos_ne_top
  · have hpref : prefixVec 1 (by omega) u = ![u 0] := by
      funext i; fin_cases i; simp [prefixVec_apply]
    rw [hpref, volume_subsequentSet_shearedDisk2D]
    have hpos : 0 < 2 * Real.sqrt (1 - (u 0) ^ 2) :=
      mul_pos two_pos (Real.sqrt_pos.mpr (by nlinarith [hu0.1, hu0.2]))
    exact ⟨ENNReal.ofReal_pos.mpr hpos, ENNReal.ofReal_ne_top⟩

private lemma hasDerivAt_ppcReal_shearedDisk2D {c₀ : ℝ → ℝ} {c₀' b₀ u₀ : ℝ}
    (hu₀ : u₀ ∈ Set.Ioo (-1 : ℝ) 1) (hc₀ : HasDerivAt c₀ c₀' u₀) :
    HasDerivAt
      (fun u ↦ c₀ u - b₀ * Real.log (mefDensity shearedDisk2D 0 ![] u))
      (c₀' + b₀ * (u₀ / (1 - u₀ ^ 2))) u₀ := by
  have hVpos : 0 < (volume shearedDisk2D).toReal :=
    ENNReal.toReal_pos volume_shearedDisk2D_pos_ne_top.1.ne' volume_shearedDisk2D_pos_ne_top.2
  have heq : (fun u ↦ c₀ u - b₀ * Real.log (mefDensity shearedDisk2D 0 ![] u)) =ᶠ[nhds u₀]
      fun u ↦ c₀ u + b₀ * negLogSubVol shearedDisk2D 0 ![] u +
        b₀ * Real.log (volume shearedDisk2D).toReal := by
    filter_upwards [isOpen_Ioo.mem_nhds hu₀] with u hu
    have h1 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hnum : 0 < 2 * Real.sqrt (1 - u ^ 2) := mul_pos zero_lt_two (Real.sqrt_pos.mpr h1)
    rw [mefDensity_shearedDisk2D, Real.log_div hnum.ne' hVpos.ne',
      negLogSubVol_shearedDisk2D_eq, negLogSubVol_unitDisk2D]
    ring
  have hd : HasDerivAt
      (fun u ↦ c₀ u + b₀ * negLogSubVol shearedDisk2D 0 ![] u +
        b₀ * Real.log (volume shearedDisk2D).toReal)
      (c₀' + b₀ * (u₀ / (1 - u₀ ^ 2)) + 0) u₀ :=
    (hc₀.add ((hasDerivAt_negLogSubVol_shearedDisk2D hu₀).const_mul b₀)).add
      (hasDerivAt_const u₀ _)
  rw [add_zero] at hd
  exact hd.congr_of_eventuallyEq heq

private lemma deriv_eq_zero_of_isMinOn_ppcStageObj_shearedDisk2D {U : Set ℝ}
    {c₀ : ℝ → ℝ} {c₀' b₀ u₀ : ℝ}
    (hU : Set.Ioo (-1 : ℝ) 1 ⊆ U) (hu₀ : u₀ ∈ Set.Ioo (-1 : ℝ) 1)
    (hc₀ : HasDerivAt c₀ c₀' u₀)
    (hmin : IsMinOn (ppcStageObj c₀ b₀ (mefDensity shearedDisk2D 0 ![])) U u₀) :
    c₀' + b₀ * (u₀ / (1 - u₀ ^ 2)) = 0 := by
  let F : ℝ → ℝ := fun u ↦ c₀ u - b₀ * Real.log (mefDensity shearedDisk2D 0 ![] u)
  have hloc : IsLocalMin F u₀ := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu₀) fun u hu ↦ ?_
    have hle : ppcStageObj c₀ b₀ (mefDensity shearedDisk2D 0 ![]) u₀ ≤
        ppcStageObj c₀ b₀ (mefDensity shearedDisk2D 0 ![]) u := hmin (hU hu)
    rw [ppcStageObj_of_pos (mefDensity_shearedDisk2D_pos hu₀),
      ppcStageObj_of_pos (mefDensity_shearedDisk2D_pos hu)] at hle
    exact EReal.coe_le_coe_iff.mp hle
  exact hloc.hasDerivAt_eq_zero (hasDerivAt_ppcReal_shearedDisk2D hu₀ hc₀)

/-- Obstruction from stationary flexibility (`g_0'(u_0^*) = 0`, `c_0'(u_0^*) ≠ 0`):
on `shearedDisk2D` with differentiable, strictly convex nonnegative quadratic costs
`c_0(u) = (u + 2)²`, `c_1(u) = (u - 3)²`, the trajectory `u^* = (0, 1) ∈ positiveCore shearedDisk2D`
is the unique offline global minimizer, yet no tuning parameter vector `b : Fin 2 → ℝ` (of any
sign) realizes `u^*` as a PPC trajectory on `Set.univ` (or on any action space `U ⊇ (-1, 1)`). -/
theorem erratum_thm_optimality_stationary_flexibility :
    let c : Fin 2 → ℝ → ℝ := ![fun u ↦ (u + 2) ^ 2, fun u ↦ (u - 3) ^ 2]
    let uStar : Fin 2 → ℝ := ![0, 1]
    (∀ t u, 0 ≤ c t u) ∧
    (∀ t, Differentiable ℝ (c t)) ∧
    (∀ t, StrictConvexOn ℝ Set.univ (c t)) ∧
    uStar ∈ positiveCore shearedDisk2D ∧
    (∀ u ∈ shearedDisk2D,
      ∑ t : Fin 2, c t (uStar t) ≤ ∑ t : Fin 2, c t (u t) ∧
      (∑ t : Fin 2, c t (u t) = ∑ t : Fin 2, c t (uStar t) → u = uStar)) ∧
    (∀ U : Set ℝ, Set.Ioo (-1 : ℝ) 1 ⊆ U → ∀ b : Fin 2 → ℝ,
      ¬ IsPPCTrajectory U c b shearedDisk2D uStar) := by
  intro c uStar
  have hmin : ∀ u ∈ shearedDisk2D,
      ∑ t : Fin 2, c t (uStar t) ≤ ∑ t : Fin 2, c t (u t) ∧
      (∑ t : Fin 2, c t (u t) = ∑ t : Fin 2, c t (uStar t) → u = uStar) := by
    intro u hu
    rw [mem_shearedDisk2D_iff] at hu
    simp only [Fin.sum_univ_two, c, uStar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hz : u 1 - u 0 ≤ 1 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 - u 0 - 1)]
    have hdiff : (u 0 + 2) ^ 2 + (u 1 - 3) ^ 2 - ((0 + 2) ^ 2 + (1 - 3) ^ 2) =
        (u 1 - 1) ^ 2 + (u 0) ^ 2 + 4 * (1 - (u 1 - u 0)) := by ring
    refine ⟨by nlinarith [sq_nonneg (u 1 - 1), sq_nonneg (u 0)], fun heq ↦ ?_⟩
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 1 - 1), sq_nonneg (u 0)]
    have h1 : u 1 = 1 := by nlinarith [sq_nonneg (u 1 - 1), sq_nonneg (u 0)]
    funext i; fin_cases i <;> [exact h0; exact h1]
  have hmem : uStar ∈ shearedDisk2D := by simp [uStar]
  refine ⟨fun t u ↦ by fin_cases t <;> exact sq_nonneg _,
    fun t ↦ ?_, fun t ↦ ?_,
    mem_positiveCore_shearedDisk2D hmem ⟨by norm_num [uStar], by norm_num [uStar]⟩, hmin, ?_⟩
  · fin_cases t
    · convert differentiable_sq_sub (-2) using 1; funext u; simp [c, sub_neg_eq_add]
    · exact differentiable_sq_sub 3
  · fin_cases t
    · convert strictConvexOn_sq_sub (-2) using 1; funext u; simp [c, sub_neg_eq_add]
    · exact strictConvexOn_sq_sub 3
  · intro U hU b hppc
    have hstage := ((isPPCTrajectory_def U c b shearedDisk2D uStar).mp hppc 0).2
    rw [prefixVec_fin_zero] at hstage
    have hc0 : HasDerivAt (c 0) 4 0 := by
      have hd := ((hasDerivAt_id (0 : ℝ)).add_const (2 : ℝ)).fun_pow 2
      have hval : ((2 : ℕ) : ℝ) * ((0 : ℝ) + 2) ^ (2 - 1) * 1 = 4 := by norm_num
      simpa only [c, Matrix.cons_val_zero, id_eq, hval] using hd
    have hstat := deriv_eq_zero_of_isMinOn_ppcStageObj_shearedDisk2D hU
      ⟨by norm_num, by norm_num⟩ hc0 (by simpa [uStar] using hstage)
    norm_num at hstat

/-- Obstruction from an opposite-sign gradient ratio (`f_0'(u_0^*) / g_0'(u_0^*) < 0`):
on `shearedDisk2D` with differentiable, strictly convex nonnegative quadratic costs
`c_0(u) = (u - 1/5)²`, `c_1(u) = (u - 3)²`, the trajectory
`u^* = (3/5, 7/5) ∈ positiveCore shearedDisk2D` is the unique offline global minimizer, yet no
tuning parameter vector `b : Fin 2 → ℝ` (positive, zero, or negative) realizes `u^*` as a PPC
trajectory on `Set.univ` (or any `U ⊇ (-1, 1)`). -/
theorem erratum_thm_optimality_opposite_sign :
    let c : Fin 2 → ℝ → ℝ := ![fun u ↦ (u - 1 / 5) ^ 2, fun u ↦ (u - 3) ^ 2]
    let uStar : Fin 2 → ℝ := ![3 / 5, 7 / 5]
    (∀ t u, 0 ≤ c t u) ∧
    (∀ t, Differentiable ℝ (c t)) ∧
    (∀ t, StrictConvexOn ℝ Set.univ (c t)) ∧
    uStar ∈ positiveCore shearedDisk2D ∧
    (∀ u ∈ shearedDisk2D,
      ∑ t : Fin 2, c t (uStar t) ≤ ∑ t : Fin 2, c t (u t) ∧
      (∑ t : Fin 2, c t (u t) = ∑ t : Fin 2, c t (uStar t) → u = uStar)) ∧
    (∀ U : Set ℝ, Set.Ioo (-1 : ℝ) 1 ⊆ U → ∀ b : Fin 2 → ℝ,
      ¬ IsPPCTrajectory U c b shearedDisk2D uStar) := by
  intro c uStar
  have hmin : ∀ u ∈ shearedDisk2D,
      ∑ t : Fin 2, c t (uStar t) ≤ ∑ t : Fin 2, c t (u t) ∧
      (∑ t : Fin 2, c t (u t) = ∑ t : Fin 2, c t (uStar t) → u = uStar) := by
    intro u hu
    rw [mem_shearedDisk2D_iff] at hu
    simp only [Fin.sum_univ_two, c, uStar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hdiff : (u 0 - 1 / 5) ^ 2 + (u 1 - 3) ^ 2 - ((3 / 5 - 1 / 5) ^ 2 + (7 / 5 - 3) ^ 2) =
        3 * (u 0 - 3 / 5) ^ 2 + (u 1 - 7 / 5) ^ 2 + 2 * (u 1 - u 0 - 4 / 5) ^ 2 +
          2 * (1 - (u 0) ^ 2 - (u 1 - u 0) ^ 2) := by ring
    refine ⟨by nlinarith [sq_nonneg (u 0 - 3 / 5), sq_nonneg (u 1 - 7 / 5),
      sq_nonneg (u 1 - u 0 - 4 / 5)], fun heq ↦ ?_⟩
    have h0 : u 0 = 3 / 5 := by
      nlinarith [sq_nonneg (u 0 - 3 / 5), sq_nonneg (u 1 - 7 / 5), sq_nonneg (u 1 - u 0 - 4 / 5)]
    have h1 : u 1 = 7 / 5 := by
      nlinarith [sq_nonneg (u 0 - 3 / 5), sq_nonneg (u 1 - 7 / 5), sq_nonneg (u 1 - u 0 - 4 / 5)]
    funext i; fin_cases i <;> [exact h0; exact h1]
  have hmem : uStar ∈ shearedDisk2D := by rw [mem_shearedDisk2D_iff]; norm_num [uStar]
  refine ⟨fun t u ↦ by fin_cases t <;> exact sq_nonneg _,
    fun t ↦ by fin_cases t <;> [exact differentiable_sq_sub (1 / 5); exact differentiable_sq_sub 3],
    fun t ↦ by fin_cases t <;> [exact strictConvexOn_sq_sub (1 / 5); exact strictConvexOn_sq_sub 3],
    mem_positiveCore_shearedDisk2D hmem ⟨by norm_num [uStar], by norm_num [uStar]⟩, hmin, ?_⟩
  intro U hU b hppc
  have hstage := ((isPPCTrajectory_def U c b shearedDisk2D uStar).mp hppc 0).2
  rw [prefixVec_fin_zero] at hstage
  have huStar0 : uStar 0 = 3 / 5 := rfl
  rw [huStar0] at hstage
  by_cases hb : 0 ≤ b 0
  · have hc0 : HasDerivAt (c 0) (4 / 5) (3 / 5) := by
      have hd := ((hasDerivAt_id (3 / 5 : ℝ)).sub_const (1 / 5 : ℝ)).fun_pow 2
      have hval : ((2 : ℕ) : ℝ) * ((3 : ℝ) / 5 - 1 / 5) ^ (2 - 1) * 1 = 4 / 5 := by norm_num
      simpa only [c, Matrix.cons_val_zero, id_eq, hval] using hd
    have hstat := deriv_eq_zero_of_isMinOn_ppcStageObj_shearedDisk2D hU
      ⟨by norm_num, by norm_num⟩ hc0 hstage
    have hval : (3 / 5 : ℝ) / (1 - (3 / 5) ^ 2) = 15 / 16 := by norm_num
    rw [hval] at hstat
    linarith
  · have hmb_pos : 0 < -b 0 := neg_pos.mpr (lt_of_not_ge hb)
    set V : ℝ := (volume shearedDisk2D).toReal
    have hV_pos : 0 < V :=
      ENNReal.toReal_pos volume_shearedDisk2D_pos_ne_top.1.ne' volume_shearedDisk2D_pos_ne_top.2
    set M : ℝ := c 0 (3 / 5) - b 0 * Real.log (mefDensity shearedDisk2D 0 ![] (3 / 5))
    set R : ℝ := (M - 1) / (-b 0)
    set δ : ℝ := min (1 / 2) ((V * Real.exp R / 4) ^ 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (sq_pos_of_pos (by positivity))
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_sq : δ ≤ (V * Real.exp R / 4) ^ 2 := min_le_right _ _
    set u₁ : ℝ := Real.sqrt (1 - δ)
    have hu₁_pos : 0 < u₁ := Real.sqrt_pos.mpr (by linarith)
    have hu₁_lt : u₁ < 1 := by
      have hlt : 1 - δ < 1 ^ 2 := by linarith
      simpa using (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr hlt
    have hu₁_Ioo : u₁ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hu₁_lt⟩
    have hc_le : c 0 u₁ ≤ 1 := by simp only [c, Matrix.cons_val_zero]; nlinarith
    have h1sub : 1 - u₁ ^ 2 = δ := by rw [Real.sq_sqrt (by linarith)]; ring
    have hsqrt_le : Real.sqrt (1 - u₁ ^ 2) ≤ V * Real.exp R / 4 := by
      rw [h1sub]
      calc Real.sqrt δ ≤ Real.sqrt ((V * Real.exp R / 4) ^ 2) := Real.sqrt_le_sqrt hδ_le_sq
        _ = V * Real.exp R / 4 := Real.sqrt_sq (by positivity)
    have hdens_lt : mefDensity shearedDisk2D 0 ![] u₁ < Real.exp R := by
      rw [mefDensity_shearedDisk2D]
      have hpos_e : 0 < V * Real.exp R := by positivity
      exact (div_lt_iff₀ hV_pos).mpr (by linarith)
    have hlog_lt : Real.log (mefDensity shearedDisk2D 0 ![] u₁) < R :=
      (Real.log_lt_iff_lt_exp (mefDensity_shearedDisk2D_pos hu₁_Ioo)).mpr hdens_lt
    have hobj_lt : c 0 u₁ - b 0 * Real.log (mefDensity shearedDisk2D 0 ![] u₁) < M := by
      have hmul : -b 0 * Real.log (mefDensity shearedDisk2D 0 ![] u₁) < -b 0 * R :=
        mul_lt_mul_of_pos_left hlog_lt hmb_pos
      have hcancel : -b 0 * R = M - 1 := mul_div_cancel₀ (M - 1) hmb_pos.ne'
      linarith
    have hle : ppcStageObj (c 0) (b 0) (mefDensity shearedDisk2D 0 ![]) (3 / 5) ≤
        ppcStageObj (c 0) (b 0) (mefDensity shearedDisk2D 0 ![]) u₁ := hstage (hU hu₁_Ioo)
    rw [ppcStageObj_of_pos (mefDensity_shearedDisk2D_pos ⟨by norm_num, by norm_num⟩),
      ppcStageObj_of_pos (mefDensity_shearedDisk2D_pos hu₁_Ioo)] at hle
    exact not_lt_of_ge (EReal.coe_le_coe_iff.mp hle) hobj_lt

/-- Obstruction from a boundary optimum with zero slice measure (`volume (S(u_0^*)) = 0`):
on `unitDisk2D` with differentiable, strictly convex nonnegative quadratic costs
`c_0(u) = (u - 2)²`, `c_1(u) = u²`, the boundary trajectory `u^* = (1, 0)` is the unique offline
global minimizer, yet `mefDensity unitDisk2D 0 ![] 1 = 0` sends the first-stage PPC barrier to
`+∞` for every positive tuning parameter `b 0 > 0` (and at `b 0 = 0` on `U = ℝ`, `c_0(2) = 0 < 1`),
so no positive tuning parameter vector `b : Fin 2 → ℝ` realizes `u^*` as a PPC trajectory on any
action space `U ⊇ (-1, 1)` (nor does `b 0 = 0` on `Set.univ`). -/
theorem erratum_thm_optimality_boundary_optimum :
    let c : Fin 2 → ℝ → ℝ := ![fun u ↦ (u - 2) ^ 2, fun u ↦ u ^ 2]
    let uStar : Fin 2 → ℝ := ![1, 0]
    (∀ t u, 0 ≤ c t u) ∧
    (∀ t, Differentiable ℝ (c t)) ∧
    (∀ t, StrictConvexOn ℝ Set.univ (c t)) ∧
    uStar ∈ unitDisk2D ∧
    (∀ u ∈ unitDisk2D,
      ∑ t : Fin 2, c t (uStar t) ≤ ∑ t : Fin 2, c t (u t) ∧
      (∑ t : Fin 2, c t (u t) = ∑ t : Fin 2, c t (uStar t) → u = uStar)) ∧
    mefDensity unitDisk2D 0 ![] 1 = 0 ∧
    (∀ U : Set ℝ, Set.Ioo (-1 : ℝ) 1 ⊆ U → ∀ b : Fin 2 → ℝ, 0 < b 0 →
      ¬ IsPPCTrajectory U c b unitDisk2D uStar) ∧
    (∀ b : Fin 2 → ℝ, 0 ≤ b 0 → ¬ IsPPCTrajectory Set.univ c b unitDisk2D uStar) := by
  intro c uStar
  have hmin : ∀ u ∈ unitDisk2D,
      ∑ t : Fin 2, c t (uStar t) ≤ ∑ t : Fin 2, c t (u t) ∧
      (∑ t : Fin 2, c t (u t) = ∑ t : Fin 2, c t (uStar t) → u = uStar) := by
    intro u hu
    rw [mem_unitDisk2D_iff] at hu
    simp only [Fin.sum_univ_two, c, uStar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hdiff : (u 0 - 2) ^ 2 + (u 1) ^ 2 - ((1 - 2) ^ 2 + 0 ^ 2) =
        (1 - (u 0) ^ 2 - (u 1) ^ 2) + 2 * (u 0 - 1) ^ 2 + 2 * (u 1) ^ 2 := by ring
    refine ⟨by nlinarith [sq_nonneg (u 0 - 1), sq_nonneg (u 1)], fun heq ↦ ?_⟩
    have h0 : u 0 = 1 := by nlinarith [sq_nonneg (u 0 - 1), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0 - 1), sq_nonneg (u 1)]
    funext i; fin_cases i <;> [exact h0; exact h1]
  have hmef1 : mefDensity unitDisk2D 0 ![] 1 = 0 := by rw [mefDensity_unitDisk2D]; simp
  have hpos_no : ∀ U : Set ℝ, Set.Ioo (-1 : ℝ) 1 ⊆ U → ∀ b : Fin 2 → ℝ, 0 < b 0 →
      ¬ IsPPCTrajectory U c b unitDisk2D uStar := by
    intro U hU b hb hppc
    have hstage := ((isPPCTrajectory_def U c b unitDisk2D uStar).mp hppc 0).2
    rw [prefixVec_fin_zero] at hstage
    have hle : ppcStageObj (c 0) (b 0) (mefDensity unitDisk2D 0 ![]) (uStar 0) ≤
        ppcStageObj (c 0) (b 0) (mefDensity unitDisk2D 0 ![]) 0 :=
      hstage (hU ⟨by norm_num, by norm_num⟩)
    have huStar0 : uStar 0 = 1 := rfl
    rw [huStar0, ppcStageObj_of_nonpos hb (by rw [hmef1]),
      ppcStageObj_of_pos (mefDensity_unitDisk2D_pos ⟨by norm_num, by norm_num⟩)] at hle
    exact not_lt_of_ge hle (EReal.coe_lt_top _)
  refine ⟨fun t u ↦ by fin_cases t <;> exact sq_nonneg _,
    fun t ↦ ?_, fun t ↦ ?_, by simp [uStar], hmin, hmef1, hpos_no, ?_⟩
  · fin_cases t
    · exact differentiable_sq_sub 2
    · convert differentiable_sq_sub 0 using 1; funext u; simp [c]
  · fin_cases t
    · exact strictConvexOn_sq_sub 2
    · convert strictConvexOn_sq_sub 0 using 1; funext u; simp [c]
  · intro b hb hppc
    rcases eq_or_lt_of_le hb with hb0 | hbpos
    · have hstage := ((isPPCTrajectory_def Set.univ c b unitDisk2D uStar).mp hppc 0).2
      rw [prefixVec_fin_zero] at hstage
      have hle : ppcStageObj (c 0) (b 0) (mefDensity unitDisk2D 0 ![]) (uStar 0) ≤
          ppcStageObj (c 0) (b 0) (mefDensity unitDisk2D 0 ![]) 2 := hstage (Set.mem_univ 2)
      rw [← hb0, ppcStageObj_of_zero, ppcStageObj_of_zero, EReal.coe_le_coe_iff] at hle
      norm_num [c, uStar] at hle
    · exact hpos_no Set.univ (Set.subset_univ _) b hbpos hppc

/-- The terminal slice volume is never strictly log-concave:
for any `T ≥ 1` and any set `S ⊆ ℝ^T`, the terminal slice volume
`u ↦ (volume (subsequentSet S T le_rfl u)).toReal` equals `1` on `S` and `0` off `S`, its negative
logarithm vanishes on `S` (and `negLogSubVol S ⟨T - 1, _⟩ uPrev u = 0` on feasible terminal pairs),
`Real.log (volume (subsequentSet S T le_rfl ·)).toReal` is never strictly concave on any subset
`D ⊆ S` containing two distinct points `u ≠ v`, and the multiplicative strict log-concavity
inequality fails for every pair of distinct points `u, v ∈ S`. -/
theorem erratum_terminal_not_strictly_log_concave {T : ℕ} (hT : 1 ≤ T) (S : Set (Fin T → ℝ)) :
    (∀ u : Fin T → ℝ,
      (u ∈ S → (volume (subsequentSet S T le_rfl u)).toReal = 1) ∧
      (u ∉ S → (volume (subsequentSet S T le_rfl u)).toReal = 0)) ∧
    (∀ u ∈ S,
      -Real.log (volume (subsequentSet S T le_rfl u)).toReal = 0) ∧
    (∀ (uPrev : Fin (T - 1) → ℝ) (u : ℝ),
      (fun i : Fin T ↦ (Fin.snoc uPrev u : Fin ((T - 1) + 1) → ℝ) ⟨i.1, by have := i.2; omega⟩)
          ∈ S →
        negLogSubVol S ⟨T - 1, by omega⟩ uPrev u = 0) ∧
    (∀ (D : Set (Fin T → ℝ)) (u v : Fin T → ℝ),
      D ⊆ S → u ∈ D → v ∈ D → u ≠ v →
      ¬ StrictConcaveOn ℝ D (fun w ↦ Real.log (volume (subsequentSet S T le_rfl w)).toReal)) ∧
    (∀ (u v : Fin T → ℝ), u ∈ S → v ∈ S →
      ∀ (a b : ℝ), 0 < a → 0 < b → a + b = 1 →
        ¬ ((volume (subsequentSet S T le_rfl u)).toReal ^ a *
            (volume (subsequentSet S T le_rfl v)).toReal ^ b <
          (volume (subsequentSet S T le_rfl (a • u + b • v))).toReal)) := by
  have hval_mem : ∀ u ∈ S, (volume (subsequentSet S T le_rfl u)).toReal = 1 :=
    fun u hu ↦ by rw [volume_subsequentSet_top_of_mem hu, ENNReal.toReal_one]
  have hval_not : ∀ u ∉ S, (volume (subsequentSet S T le_rfl u)).toReal = 0 :=
    fun u hu ↦ by rw [volume_subsequentSet_top_of_not_mem hu, ENNReal.toReal_zero]
  have hlog_mem : ∀ u ∈ S, Real.log (volume (subsequentSet S T le_rfl u)).toReal = 0 :=
    fun u hu ↦ by rw [hval_mem u hu, Real.log_one]
  refine ⟨fun u ↦ ⟨hval_mem u, hval_not u⟩, fun u hu ↦ by rw [hlog_mem u hu, neg_zero], ?_, ?_, ?_⟩
  · intro uPrev u hw
    rw [negLogSubVol_def]
    let w : Fin T → ℝ := fun i ↦
      (Fin.snoc uPrev u : Fin ((T - 1) + 1) → ℝ) ⟨i.1, by have := i.2; omega⟩
    have hjoin : ∀ v : Fin (T - ((T - 1) + 1)) → ℝ,
        joinVec ((T - 1) + 1) (by omega) (Fin.snoc uPrev u, v) = w := fun v ↦ by
      funext i
      exact joinVec_apply_lt ((T - 1) + 1) (by omega) _ _ (i := i) (by have := i.2; omega)
    have huniv : subsequentSet S ((T - 1) + 1) (by omega) (Fin.snoc uPrev u) = Set.univ := by
      ext v; simp only [mem_subsequentSet_iff, Set.mem_univ, iff_true, hjoin v]; exact hw
    have hvol : volume (subsequentSet S ((T - 1) + 1) (by omega) (Fin.snoc uPrev u)) = 1 := by
      rw [huniv, show (Set.univ : Set (Fin (T - ((T - 1) + 1)) → ℝ)) =
          Set.univ.pi (fun _ ↦ Set.univ) from by ext; simp, volume_pi_pi]
      have hempty : IsEmpty (Fin (T - ((T - 1) + 1))) := by
        rw [show T - ((T - 1) + 1) = 0 from by omega]; infer_instance
      exact Finset.prod_eq_one fun i _ ↦ (hempty.false i).elim
    rw [hvol, ENNReal.toReal_one, Real.log_one, neg_zero]
  · intro D u v hDS huD hvD huv hsc
    have hmidD : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v ∈ D :=
      hsc.1 huD hvD (by norm_num) (by norm_num) (by norm_num)
    have hlt := hsc.2 huD hvD huv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    dsimp only at hlt
    rw [hlog_mem u (hDS huD), hlog_mem v (hDS hvD), hlog_mem _ (hDS hmidD)] at hlt
    simp only [smul_eq_mul, mul_zero, add_zero] at hlt
    exact lt_irrefl 0 hlt
  · intro u v hu hv a b _ _ _ hlt
    rw [hval_mem u hu, hval_mem v hv, Real.one_rpow, Real.one_rpow, one_mul] at hlt
    by_cases hm : a • u + b • v ∈ S
    · rw [hval_mem _ hm] at hlt; exact lt_irrefl 1 hlt
    · rw [hval_not _ hm] at hlt; norm_num at hlt

end

end Papers.arxiv_2012_11261
