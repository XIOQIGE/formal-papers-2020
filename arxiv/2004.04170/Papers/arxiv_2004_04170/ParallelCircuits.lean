module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kianna Wan, "Exponentially faster
   implementations of Select(H) for fermionic Hamiltonians", arXiv:2004.04170,
   https://arxiv.org/abs/2004.04170, DOI: https://doi.org/10.22331/q-2021-01-12-380. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_04170.CliffordT
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Parallel Layer Merging and Single-Gate Ket Evaluation

This module proves commutativity of wire-disjoint quantum gates, defines parallel circuit
merging (`parZip2` and `parCopies`) preserving Clifford/`T` depth, and provides computational-basis
evaluation lemmas for elementary Clifford+`T` gates.

## Main definitions

* `Papers.arxiv_2004_04170.Layer.parCopies`, `LayeredCircuit.parCopies`: parallel execution of
  multiple disjoint copies of a template layered circuit without increasing Clifford- or `T`-depth.
* `Papers.arxiv_2004_04170.LayeredCircuit.parZip2`: parallel layer-by-layer merge of two
  wire-disjoint circuits with matching Clifford/`T` profiles.

## Main results

* `Papers.arxiv_2004_04170.PlacedGate.comm_of_disjoint`, `Circuit.comm_of_disjoint`:
  wire-disjoint gates and circuits commute.
* `Papers.arxiv_2004_04170.LayeredCircuit.matrix_parCopies`: parallel disjoint copies match
  sequential execution while keeping Clifford-depth and `T`-depth unchanged.
* `Papers.arxiv_2004_04170.eval_single1_pauliX`, `eval_single1_pauliY`, `eval_single1_pauliZ`,
  `eval_single1_phaseS`, `eval_single1_phaseSdg`, `eval_single1_phaseT`, `eval_single1_phaseTdg`,
  `eval_single1_hadamard`, `eval_single2_cnot`, `eval_single2_cz`: exact ket action formulas.
-/

public section

namespace Papers.arxiv_2004_04170

open Cslib.Quantum Matrix Finset Real

private lemma fin1_eq_iff (y x : Fin 1 → Bool) : (y = x) ↔ y 0 = x 0 :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩

/-! ### Commutativity of wire-disjoint gates and parallel layer merging (`parCopies`) -/

/-- Two placed gates acting on disjoint qubit sets commute. -/
theorem PlacedGate.comm_of_disjoint {N : ℕ} (g₁ g₂ : PlacedGate N)
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  classical
  apply Subtype.ext
  ext y x
  change (g₁.matrix.1 * g₂.matrix.1) y x = (g₂.matrix.1 * g₁.matrix.1) y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let z₁ : Fin N → Bool := fun j ↦ if ∃ i, g₂.wires i = j then y j else x j
  let z₂ : Fin N → Bool := fun j ↦ if ∃ i, g₁.wires i = j then y j else x j
  have h1 : (∑ z, g₁.matrix.1 y z * g₂.matrix.1 z x) = g₁.matrix.1 y z₁ * g₂.matrix.1 z₁ x := by
    refine Finset.sum_eq_single z₁ (fun z _ hz ↦ ?_) (fun h ↦ absurd (mem_univ _) h)
    rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
    split_ifs with hA hB
    · exfalso; apply hz; funext j
      by_cases hj2 : ∃ i, g₂.wires i = j
      · obtain ⟨i₂, rfl⟩ := hj2
        have hnot1 : ¬∃ i₁, g₁.wires i₁ = g₂.wires i₂ := fun ⟨i₁, h⟩ ↦ hdisj i₁ i₂ h
        have hz1 : z₁ (g₂.wires i₂) = y (g₂.wires i₂) := ite_eq_left ⟨i₂, rfl⟩
        rw [hz1]
        exact (hA _ hnot1).symm
      · have hz1 : z₁ j = x j := ite_eq_right hj2
        rw [hz1]
        exact hB _ hj2
    · simp
    · simp
    · simp
  have h2 : (∑ z, g₂.matrix.1 y z * g₁.matrix.1 z x) = g₂.matrix.1 y z₂ * g₁.matrix.1 z₂ x := by
    refine Finset.sum_eq_single z₂ (fun z _ hz ↦ ?_) (fun h ↦ absurd (mem_univ _) h)
    rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
    split_ifs with hA hB
    · exfalso; apply hz; funext j
      by_cases hj1 : ∃ i, g₁.wires i = j
      · obtain ⟨i₁, rfl⟩ := hj1
        have hnot2 : ¬∃ i₂, g₂.wires i₂ = g₁.wires i₁ := fun ⟨i₂, h⟩ ↦ hdisj i₁ i₂ h.symm
        have hz2 : z₂ (g₁.wires i₁) = y (g₁.wires i₁) := ite_eq_left ⟨i₁, rfl⟩
        rw [hz2]
        exact (hA _ hnot2).symm
      · have hz2 : z₂ j = x j := ite_eq_right hj1
        rw [hz2]
        exact hB _ hj1
    · simp
    · simp
    · simp
  rw [h1, h2, PlacedGate.matrix_apply, PlacedGate.matrix_apply,
    PlacedGate.matrix_apply, PlacedGate.matrix_apply]
  have hz1_w1 : z₁ ∘ g₁.wires = x ∘ g₁.wires := funext fun i ↦ by
    simp only [Function.comp_apply, z₁]
    exact ite_eq_right fun ⟨j, hj⟩ ↦ hdisj i j hj.symm
  have hz1_w2 : z₁ ∘ g₂.wires = y ∘ g₂.wires := funext fun i ↦ by
    simp only [Function.comp_apply, z₁]
    exact ite_eq_left ⟨i, rfl⟩
  have hz2_w1 : z₂ ∘ g₁.wires = y ∘ g₁.wires := funext fun i ↦ by
    simp only [Function.comp_apply, z₂]
    exact ite_eq_left ⟨i, rfl⟩
  have hz2_w2 : z₂ ∘ g₂.wires = x ∘ g₂.wires := funext fun i ↦ by
    simp only [Function.comp_apply, z₂]
    exact ite_eq_right fun ⟨j, hj⟩ ↦ hdisj j i hj
  have hcond1 :
      ((∀ j, (¬∃ i, g₁.wires i = j) → y j = z₁ j) ∧
       (∀ j, (¬∃ i, g₂.wires i = j) → z₁ j = x j)) ↔
      ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j := by
    constructor
    · intro ⟨hA, hB⟩ j hj1 hj2
      exact (hA j hj1).trans (hB j hj2)
    · intro h
      refine ⟨fun j hj1 ↦ ?_, fun j hj2 ↦ ?_⟩
      · by_cases hj2 : ∃ i, g₂.wires i = j
        · simp [z₁, hj2]
        · simp [z₁, hj2, h j hj1 hj2]
      · simp [z₁, hj2]
  have hcond2 :
      ((∀ j, (¬∃ i, g₂.wires i = j) → y j = z₂ j) ∧
       (∀ j, (¬∃ i, g₁.wires i = j) → z₂ j = x j)) ↔
      ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j := by
    constructor
    · intro ⟨hA, hB⟩ j hj1 hj2
      exact (hA j hj2).trans (hB j hj1)
    · intro h
      refine ⟨fun j hj2 ↦ ?_, fun j hj1 ↦ ?_⟩
      · by_cases hj1 : ∃ i, g₁.wires i = j
        · simp [z₂, hj1]
        · simp [z₂, hj1, h j hj1 hj2]
      · simp [z₂, hj1]
  simp only [hz1_w1, hz1_w2, hz2_w1, hz2_w2]
  by_cases hall : ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j
  · have ⟨h1a, h1b⟩ := hcond1.mpr hall
    have ⟨h2a, h2b⟩ := hcond2.mpr hall
    rw [ite_eq_left h1a, ite_eq_left h1b, ite_eq_left h2a, ite_eq_left h2b, mul_comm]
  · have hn1 : ¬((∀ j, (¬∃ i, g₁.wires i = j) → y j = z₁ j) ∧
        (∀ j, (¬∃ i, g₂.wires i = j) → z₁ j = x j)) := mt hcond1.mp hall
    have hn2 : ¬((∀ j, (¬∃ i, g₂.wires i = j) → y j = z₂ j) ∧
        (∀ j, (¬∃ i, g₁.wires i = j) → z₂ j = x j)) := mt hcond2.mp hall
    split_ifs <;> first | (exfalso; exact hn1 ⟨‹_›, ‹_›⟩) | (exfalso; exact hn2 ⟨‹_›, ‹_›⟩) | simp

/-- Two circuits acting on disjoint qubit sets commute. -/
theorem Circuit.comm_of_disjoint {N : ℕ} (C₁ C₂ : Circuit N)
    (hdisj : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i j, g₁.wires i ≠ g₂.wires j) :
    Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ := by
  induction C₁ with
  | nil => simp
  | cons g₁ C₁ ih =>
    have h1 : Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ :=
      ih fun a ha b hb ↦ hdisj a (List.mem_cons_of_mem _ ha) b hb
    have h2 : g₁.matrix * Circuit.matrix C₂ = Circuit.matrix C₂ * g₁.matrix := by
      clear ih h1
      induction C₂ with
      | nil => simp
      | cons g₂ C₂ ih2 =>
        have hstep : g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix :=
          PlacedGate.comm_of_disjoint g₁ g₂
            (hdisj g₁ List.mem_cons_self g₂ List.mem_cons_self)
        have ih' := ih2 fun a ha b hb ↦
          hdisj a ha b (List.mem_cons_of_mem _ hb)
        simp only [Circuit.matrix_cons]
        calc
          g₁.matrix * (Circuit.matrix C₂ * g₂.matrix)
            = (g₁.matrix * Circuit.matrix C₂) * g₂.matrix := by group
          _ = (Circuit.matrix C₂ * g₁.matrix) * g₂.matrix := by rw [ih']
          _ = Circuit.matrix C₂ * (g₁.matrix * g₂.matrix) := by group
          _ = Circuit.matrix C₂ * (g₂.matrix * g₁.matrix) := by rw [hstep]
          _ = (Circuit.matrix C₂ * g₂.matrix) * g₁.matrix := by group
    simp only [Circuit.matrix_cons]
    calc
      Circuit.matrix C₁ * g₁.matrix * Circuit.matrix C₂
        = Circuit.matrix C₁ * (g₁.matrix * Circuit.matrix C₂) := by group
      _ = Circuit.matrix C₁ * (Circuit.matrix C₂ * g₁.matrix) := by rw [h2]
      _ = (Circuit.matrix C₁ * Circuit.matrix C₂) * g₁.matrix := by group
      _ = (Circuit.matrix C₂ * Circuit.matrix C₁) * g₁.matrix := by rw [h1]
      _ = Circuit.matrix C₂ * (Circuit.matrix C₁ * g₁.matrix) := by group

private def parZipLayers {N : ℕ} :
    (ls₁ ls₂ : List (Layer N)) →
    (ls₁.map Layer.isTLayer = ls₂.map Layer.isTLayer) →
    (∀ L₁ ∈ ls₁, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ ls₂, ∀ g₂ ∈ L₂.gates, ∀ i j, g₁.wires i ≠ g₂.wires j) →
    List (Layer N)
  | [], [], _, _ => []
  | L₁ :: ls₁, L₂ :: ls₂, hprof, hdisj =>
    let hk : L₁.isTLayer = L₂.isTLayer := by
      simpa using congrArg List.head? hprof
    let hprof' : ls₁.map Layer.isTLayer = ls₂.map Layer.isTLayer := by
      simpa using congrArg List.tail hprof
    L₁.merge L₂ hk (fun g₁ hg₁ g₂ hg₂ ↦
      hdisj L₁ List.mem_cons_self g₁ hg₁ L₂ List.mem_cons_self g₂ hg₂) ::
      parZipLayers ls₁ ls₂ hprof' (fun A hA g₁ hg₁ B hB g₂ hg₂ ↦
        hdisj A (List.mem_cons_of_mem _ hA) g₁ hg₁ B (List.mem_cons_of_mem _ hB) g₂ hg₂)
  | [], _ :: _, hprof, _ => absurd hprof (by simp)
  | _ :: _, [], hprof, _ => absurd hprof (by simp)

/-- Parallel-merge two wire-disjoint layered circuits with identical Clifford/`T` layer profile. -/
def LayeredCircuit.parZip2 {N : ℕ} (C₁ C₂ : LayeredCircuit N)
    (hprof : C₁.layers.map Layer.isTLayer = C₂.layers.map Layer.isTLayer)
    (hdisj : ∀ L₁ ∈ C₁.layers, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ C₂.layers, ∀ g₂ ∈ L₂.gates,
      ∀ i j, g₁.wires i ≠ g₂.wires j) : LayeredCircuit N :=
  ⟨parZipLayers C₁.layers C₂.layers hprof hdisj⟩

/-- `parZip2` preserves the layer-kind profile. -/
theorem LayeredCircuit.parZip2_profile {N : ℕ} (C₁ C₂ : LayeredCircuit N)
    (hprof : C₁.layers.map Layer.isTLayer = C₂.layers.map Layer.isTLayer)
    (hdisj : ∀ L₁ ∈ C₁.layers, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ C₂.layers, ∀ g₂ ∈ L₂.gates,
      ∀ i j, g₁.wires i ≠ g₂.wires j) :
    (parZip2 C₁ C₂ hprof hdisj).layers.map Layer.isTLayer = C₁.layers.map Layer.isTLayer := by
  rcases C₁ with ⟨ls₁⟩; rcases C₂ with ⟨ls₂⟩
  induction ls₁ generalizing ls₂ with
  | nil =>
    cases ls₂ with
    | nil => rfl
    | cons _ _ => exact absurd hprof (by simp)
  | cons L₁ ls₁ ih =>
    cases ls₂ with
    | nil => exact absurd hprof (by simp)
    | cons L₂ ls₂ =>
      simp only [parZip2, parZipLayers, List.map_cons, Layer.isTLayer_merge]
      exact congrArg (L₁.isTLayer :: ·) (ih ls₂ _ _)

/-- `parZip2` preserves `cliffordDepth`. -/
theorem LayeredCircuit.cliffordDepth_parZip2 {N : ℕ} (C₁ C₂ : LayeredCircuit N)
    (hprof : C₁.layers.map Layer.isTLayer = C₂.layers.map Layer.isTLayer)
    (hdisj : ∀ L₁ ∈ C₁.layers, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ C₂.layers, ∀ g₂ ∈ L₂.gates,
      ∀ i j, g₁.wires i ≠ g₂.wires j) :
    (parZip2 C₁ C₂ hprof hdisj).cliffordDepth = C₁.cliffordDepth := by
  have h := parZip2_profile C₁ C₂ hprof hdisj
  have hlen : ∀ (A : LayeredCircuit N),
      A.cliffordDepth = ((A.layers.map Layer.isTLayer).filter (!·)).length := fun A ↦ by
    simp only [cliffordDepth, List.filter_map, List.length_map, Function.comp_def]
  rw [hlen, hlen, h]

/-- `parZip2` preserves `tDepth`. -/
theorem LayeredCircuit.tDepth_parZip2 {N : ℕ} (C₁ C₂ : LayeredCircuit N)
    (hprof : C₁.layers.map Layer.isTLayer = C₂.layers.map Layer.isTLayer)
    (hdisj : ∀ L₁ ∈ C₁.layers, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ C₂.layers, ∀ g₂ ∈ L₂.gates,
      ∀ i j, g₁.wires i ≠ g₂.wires j) :
    (parZip2 C₁ C₂ hprof hdisj).tDepth = C₁.tDepth := by
  have h := parZip2_profile C₁ C₂ hprof hdisj
  have hlen : ∀ (A : LayeredCircuit N),
      A.tDepth = ((A.layers.map Layer.isTLayer).filter id).length := fun A ↦ by
    simp only [tDepth, List.filter_map, List.length_map, Function.comp_def, id_eq]
  rw [hlen, hlen, h]

/-- `parZip2` sums `cliffordCount`. -/
theorem LayeredCircuit.cliffordCount_parZip2 {N : ℕ} (C₁ C₂ : LayeredCircuit N)
    (hprof : C₁.layers.map Layer.isTLayer = C₂.layers.map Layer.isTLayer)
    (hdisj : ∀ L₁ ∈ C₁.layers, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ C₂.layers, ∀ g₂ ∈ L₂.gates,
      ∀ i j, g₁.wires i ≠ g₂.wires j) :
    (parZip2 C₁ C₂ hprof hdisj).cliffordCount = C₁.cliffordCount + C₂.cliffordCount := by
  rcases C₁ with ⟨ls₁⟩; rcases C₂ with ⟨ls₂⟩
  induction ls₁ generalizing ls₂ with
  | nil =>
    cases ls₂ with
    | nil => rfl
    | cons _ _ => exact absurd hprof (by simp)
  | cons L₁ ls₁ ih =>
    cases ls₂ with
    | nil => exact absurd hprof (by simp)
    | cons L₂ ls₂ =>
      change (L₁.merge L₂ _ _).cliffordCount +
        (parZip2 ⟨ls₁⟩ ⟨ls₂⟩ _ _).cliffordCount =
        L₁.cliffordCount + (⟨ls₁⟩ : LayeredCircuit N).cliffordCount +
        (L₂.cliffordCount + (⟨ls₂⟩ : LayeredCircuit N).cliffordCount)
      rw [Layer.cliffordCount_merge, ih ls₂ _ _]
      omega

/-- `parZip2` sums `tCount`. -/
theorem LayeredCircuit.tCount_parZip2 {N : ℕ} (C₁ C₂ : LayeredCircuit N)
    (hprof : C₁.layers.map Layer.isTLayer = C₂.layers.map Layer.isTLayer)
    (hdisj : ∀ L₁ ∈ C₁.layers, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ C₂.layers, ∀ g₂ ∈ L₂.gates,
      ∀ i j, g₁.wires i ≠ g₂.wires j) :
    (parZip2 C₁ C₂ hprof hdisj).tCount = C₁.tCount + C₂.tCount := by
  rcases C₁ with ⟨ls₁⟩; rcases C₂ with ⟨ls₂⟩
  induction ls₁ generalizing ls₂ with
  | nil =>
    cases ls₂ with
    | nil => rfl
    | cons _ _ => exact absurd hprof (by simp)
  | cons L₁ ls₁ ih =>
    cases ls₂ with
    | nil => exact absurd hprof (by simp)
    | cons L₂ ls₂ =>
      change (L₁.merge L₂ _ _).tCount +
        (parZip2 ⟨ls₁⟩ ⟨ls₂⟩ _ _).tCount =
        L₁.tCount + (⟨ls₁⟩ : LayeredCircuit N).tCount +
        (L₂.tCount + (⟨ls₂⟩ : LayeredCircuit N).tCount)
      rw [Layer.tCount_merge, ih ls₂ _ _]
      omega

/-- Parallel merging of wire-disjoint circuits implements the sequential product unitary. -/
theorem LayeredCircuit.matrix_parZip2 {N : ℕ} (C₁ C₂ : LayeredCircuit N)
    (hprof : C₁.layers.map Layer.isTLayer = C₂.layers.map Layer.isTLayer)
    (hdisj : ∀ L₁ ∈ C₁.layers, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ C₂.layers, ∀ g₂ ∈ L₂.gates,
      ∀ i j, g₁.wires i ≠ g₂.wires j) :
    (parZip2 C₁ C₂ hprof hdisj).matrix = C₂.matrix * C₁.matrix := by
  rcases C₁ with ⟨ls₁⟩; rcases C₂ with ⟨ls₂⟩
  induction ls₁ generalizing ls₂ with
  | nil =>
    cases ls₂ with
    | nil =>
      change (empty : LayeredCircuit N).matrix =
        (empty : LayeredCircuit N).matrix * (empty : LayeredCircuit N).matrix
      simp
    | cons _ _ => exact absurd hprof (by simp)
  | cons L₁ ls₁ ih =>
    cases ls₂ with
    | nil => exact absurd hprof (by simp)
    | cons L₂ ls₂ =>
      have hL : parZip2 ⟨L₁ :: ls₁⟩ ⟨L₂ :: ls₂⟩ hprof hdisj =
          cons (L₁.merge L₂ _ _) (parZip2 ⟨ls₁⟩ ⟨ls₂⟩ _ _) := rfl
      rw [hL, matrix_cons, Layer.matrix_merge, ih ls₂ _ _]
      have h1 : (⟨L₁ :: ls₁⟩ : LayeredCircuit N) = cons L₁ ⟨ls₁⟩ := rfl
      have h2 : (⟨L₂ :: ls₂⟩ : LayeredCircuit N) = cons L₂ ⟨ls₂⟩ := rfl
      rw [h1, h2, matrix_cons, matrix_cons]
      have hcomm : (⟨ls₁⟩ : LayeredCircuit N).matrix * L₂.matrix =
          L₂.matrix * (⟨ls₁⟩ : LayeredCircuit N).matrix := by
        rw [matrix_eq_circuit_matrix, Layer.matrix_eq_circuit_matrix]
        apply Circuit.comm_of_disjoint
        intro p₁ hp₁ p₂ hp₂
        rw [toCircuit_eq_flatten] at hp₁
        simp only [List.mem_flatten, List.mem_map] at hp₁
        obtain ⟨c, ⟨A, hA, rfl⟩, hpA⟩ := hp₁
        rw [Layer.toCircuit_eq_map] at hpA hp₂
        simp only [List.mem_map] at hpA hp₂
        obtain ⟨g₁, hg₁, rfl⟩ := hpA
        obtain ⟨g₂, hg₂, rfl⟩ := hp₂
        rw [PlacedElemGate.toPlacedGate_eq, PlacedElemGate.toPlacedGate_eq]
        exact hdisj A (List.mem_cons_of_mem _ hA) g₁ hg₁ L₂ List.mem_cons_self g₂ hg₂
      calc
        (⟨ls₂⟩ : LayeredCircuit N).matrix * (⟨ls₁⟩ : LayeredCircuit N).matrix *
            (L₂.matrix * L₁.matrix)
          = (⟨ls₂⟩ : LayeredCircuit N).matrix *
              ((⟨ls₁⟩ : LayeredCircuit N).matrix * L₂.matrix) * L₁.matrix := by group
        _ = (⟨ls₂⟩ : LayeredCircuit N).matrix *
              (L₂.matrix * (⟨ls₁⟩ : LayeredCircuit N).matrix) * L₁.matrix := by rw [hcomm]
        _ = (⟨ls₂⟩ : LayeredCircuit N).matrix * L₂.matrix *
              ((⟨ls₁⟩ : LayeredCircuit N).matrix * L₁.matrix) := by group

/-- Parallel execution of copies of a single layer `L : Layer m` across pairwise disjoint
wire embeddings `es : List (Fin m ↪ Fin N)`. -/
def Layer.parCopies {m N : ℕ} (L : Layer m) (es : List (Fin m ↪ Fin N))
    (hpair : es.Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j) : Layer N where
  isTLayer := L.isTLayer
  gates := es.flatMap fun e ↦ (L.mapWires e).gates
  kind_ok := by
    intro g hg
    obtain ⟨e, _, hge⟩ := List.mem_flatMap.mp hg
    exact (L.mapWires e).kind_ok g hge
  disjoint := by
    rw [List.pairwise_flatMap]
    refine ⟨fun e _ ↦ (L.mapWires e).disjoint, hpair.imp fun {e₁ e₂} hdisj g₁ hg₁ g₂ hg₂ i j ↦ ?_⟩
    simp only [Layer.gates_mapWires, List.mem_map] at hg₁ hg₂
    obtain ⟨a₁, _, rfl⟩ := hg₁
    obtain ⟨a₂, _, rfl⟩ := hg₂
    exact hdisj (a₁.wires i) (a₂.wires j)

/-- Parallel execution of copies of a template layered circuit `C : LayeredCircuit m` across
pairwise disjoint wire embeddings `es : List (Fin m ↪ Fin N)`. -/
def LayeredCircuit.parCopies {m N : ℕ} (C : LayeredCircuit m)
    (es : List (Fin m ↪ Fin N)) (hpair : es.Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j) :
    LayeredCircuit N :=
  if es.isEmpty then empty else ⟨C.layers.map fun L ↦ L.parCopies es hpair⟩

/-- `parCopies` executes all copies independently, matching `Circuit.matrix_flatMap_mapWires`. -/
theorem LayeredCircuit.matrix_parCopies {m N : ℕ} (C : LayeredCircuit m)
    (es : List (Fin m ↪ Fin N)) (hpair : es.Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j) :
    (parCopies C es hpair).matrix =
      Circuit.matrix (es.flatMap fun e ↦ Circuit.mapWires e C.toCircuit) := by
  induction es with
  | nil =>
    simp [parCopies]
  | cons e es ih =>
    cases es with
    | nil =>
      have hEq : parCopies C [e] hpair = C.mapWires e := by
        ext1
        simp only [parCopies, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, mapWires]
        refine List.map_congr_left fun L _ ↦ ?_
        ext1
        · rfl
        · simp [Layer.parCopies]
      rw [hEq, matrix_eq_circuit_matrix, toCircuit_mapWires]
      simp
    | cons e' es' =>
      have hpair' : (e' :: es').Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j :=
        (List.pairwise_cons.mp hpair).2
      have hprof : (C.mapWires e).layers.map Layer.isTLayer =
          (parCopies C (e' :: es') hpair').layers.map Layer.isTLayer := by
        simp [parCopies, layers_mapWires, Layer.isTLayer_mapWires, Layer.parCopies, List.map_map,
          Function.comp_def]
      have hdisj : ∀ L₁ ∈ (C.mapWires e).layers, ∀ g₁ ∈ L₁.gates,
          ∀ L₂ ∈ (parCopies C (e' :: es') hpair').layers, ∀ g₂ ∈ L₂.gates,
          ∀ i j, g₁.wires i ≠ g₂.wires j := by
        intro L₁ hL₁ g₁ hg₁ L₂ hL₂ g₂ hg₂ i j
        simp only [layers_mapWires, List.mem_map] at hL₁
        obtain ⟨A₁, _, rfl⟩ := hL₁
        simp only [Layer.gates_mapWires, List.mem_map] at hg₁
        obtain ⟨a₁, _, rfl⟩ := hg₁
        simp only [parCopies, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.mem_map] at hL₂
        obtain ⟨A₂, _, rfl⟩ := hL₂
        simp only [Layer.parCopies, List.mem_flatMap] at hg₂
        obtain ⟨e₀, he₀, hg₂'⟩ := hg₂
        simp only [Layer.gates_mapWires, List.mem_map] at hg₂'
        obtain ⟨a₂, _, rfl⟩ := hg₂'
        exact (List.pairwise_cons.mp hpair).1 e₀ he₀ (a₁.wires i) (a₂.wires j)
      have hEq : parCopies C (e :: e' :: es') hpair =
          parZip2 (C.mapWires e) (parCopies C (e' :: es') hpair') hprof hdisj := by
        ext1
        have haux : ∀ (ls : List (Layer m))
            (hp : (ls.map (Layer.mapWires e)).map Layer.isTLayer =
              (ls.map fun L ↦ L.parCopies (e' :: es') hpair').map Layer.isTLayer)
            (hd : ∀ L₁ ∈ ls.map (Layer.mapWires e), ∀ g₁ ∈ L₁.gates,
              ∀ L₂ ∈ ls.map (fun L ↦ L.parCopies (e' :: es') hpair'), ∀ g₂ ∈ L₂.gates,
              ∀ i j, g₁.wires i ≠ g₂.wires j),
            ls.map (fun L ↦ L.parCopies (e :: e' :: es') hpair) =
              parZipLayers (ls.map (Layer.mapWires e))
                (ls.map fun L ↦ L.parCopies (e' :: es') hpair') hp hd := by
          intro ls
          induction ls with
          | nil => intro _ _; rfl
          | cons L ls ihL =>
            intro hp hd
            simp only [List.map_cons, parZipLayers]
            refine congrArg₂ List.cons ?_ (ihL _ _)
            ext1
            · rfl
            · simp [Layer.parCopies, Layer.gates_merge]
        simpa [parCopies, parZip2, layers_mapWires] using haux C.layers hprof hdisj
      rw [hEq, matrix_parZip2, ih hpair', matrix_eq_circuit_matrix, toCircuit_mapWires]
      simp [List.flatMap_cons, Circuit.matrix_append]

/-- Entry formula for `parCopies` on disjoint blocks. -/
theorem LayeredCircuit.matrix_parCopies_apply {m N : ℕ} (C : LayeredCircuit m)
    (es : List (Fin m ↪ Fin N)) (hpair : es.Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j)
    (y x : Fin N → Bool) :
    (parCopies C es hpair).matrix.1 y x =
      if ∀ j, (∀ e ∈ es, ∀ i, e i ≠ j) → y j = x j then
        (es.map fun e : Fin m ↪ Fin N ↦ C.matrix.1 (y ∘ e) (x ∘ e)).prod
      else 0 := by
  rw [matrix_parCopies, matrix_eq_circuit_matrix]
  exact Circuit.matrix_flatMap_mapWires C.toCircuit es hpair y x

/-- `parCopies` on the empty list is the empty circuit. -/
@[simp]
theorem LayeredCircuit.parCopies_nil {m N : ℕ} (C : LayeredCircuit m)
    (hpair : ([] : List (Fin m ↪ Fin N)).Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j) :
    parCopies C [] hpair = LayeredCircuit.empty := by
  rfl

/-- `parCopies` on a nonempty list preserves `cliffordDepth` exactly. -/
theorem LayeredCircuit.cliffordDepth_parCopies_of_cons {m N : ℕ} (C : LayeredCircuit m)
    (e : Fin m ↪ Fin N) (es : List (Fin m ↪ Fin N))
    (hpair : (e :: es).Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j) :
    (parCopies C (e :: es) hpair).cliffordDepth = C.cliffordDepth := by
  simp [parCopies, cliffordDepth, Layer.parCopies, List.filter_map, Function.comp_def]

/-- `parCopies` on a nonempty list preserves `tDepth` exactly. -/
theorem LayeredCircuit.tDepth_parCopies_of_cons {m N : ℕ} (C : LayeredCircuit m)
    (e : Fin m ↪ Fin N) (es : List (Fin m ↪ Fin N))
    (hpair : (e :: es).Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j) :
    (parCopies C (e :: es) hpair).tDepth = C.tDepth := by
  simp [parCopies, tDepth, Layer.parCopies, List.filter_map, Function.comp_def]

/-- Composing two `mapWires` embeddings on a `LayeredCircuit`. -/
theorem LayeredCircuit.mapWires_mapWires {K M N : ℕ} (e₁ : Fin K ↪ Fin M) (e₂ : Fin M ↪ Fin N)
    (C : LayeredCircuit K) :
    (C.mapWires e₁).mapWires e₂ = C.mapWires (e₁.trans e₂) := by
  ext1
  simp only [mapWires, List.map_map]
  refine List.map_congr_left fun L _ ↦ ?_
  ext1
  · rfl
  · simp only [Function.comp_apply, Layer.gates_mapWires, List.map_map]
    refine List.map_congr_left fun g _ ↦ ?_
    cases g; rfl

/-- Mapping wires of a single 1-qubit gate circuit. -/
theorem LayeredCircuit.single1_mapWires {M N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin M)
    (e : Fin M ↪ Fin N) :
    (single1 g hg w).mapWires e = single1 g hg (e w) := by
  ext1
  simp only [layers_mapWires, layers_single1, List.map_cons, List.map_nil]
  rfl

/-- Mapping wires of a single 2-qubit gate circuit. -/
theorem LayeredCircuit.single2_mapWires {M N : ℕ} (g : ElemGate) (hg : g.arity = 2)
    (w₀ w₁ : Fin M) (hne : w₀ ≠ w₁) (e : Fin M ↪ Fin N) :
    (single2 g hg w₀ w₁ hne).mapWires e =
      single2 g hg (e w₀) (e w₁) (fun h ↦ hne (e.injective h)) := by
  ext1
  simp only [layers_mapWires, layers_single2, List.map_cons, List.map_nil]
  congr 1; ext1
  · simp
  · simp only [Layer.gates_mapWires, Layer.gates_singleton, List.map_cons, List.map_nil]
    congr 1; ext1
    · rfl
    · apply heq_of_eq; apply Function.Embedding.ext; intro i
      change e (if i.val = 0 then w₀ else w₁) = if i.val = 0 then e w₀ else e w₁
      split_ifs <;> rfl

/-- `parCopies` preserves `cliffordDepth` (bounded by `C.cliffordDepth`). -/
theorem LayeredCircuit.cliffordDepth_parCopies_le {m N : ℕ} (C : LayeredCircuit m)
    (es : List (Fin m ↪ Fin N)) (hpair : es.Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j) :
    (parCopies C es hpair).cliffordDepth ≤ C.cliffordDepth := by
  cases es with
  | nil => simp [parCopies]
  | cons e es' =>
    have hEq : (parCopies C (e :: es') hpair).cliffordDepth = C.cliffordDepth := by
      simp [parCopies, cliffordDepth, Layer.parCopies, List.filter_map, Function.comp_def]
    exact hEq.le

/-- `parCopies` preserves `tDepth` (bounded by `C.tDepth`). -/
theorem LayeredCircuit.tDepth_parCopies_le {m N : ℕ} (C : LayeredCircuit m)
    (es : List (Fin m ↪ Fin N)) (hpair : es.Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j) :
    (parCopies C es hpair).tDepth ≤ C.tDepth := by
  cases es with
  | nil => simp [parCopies]
  | cons e es' =>
    have hEq : (parCopies C (e :: es') hpair).tDepth = C.tDepth := by
      simp [parCopies, tDepth, Layer.parCopies, List.filter_map, Function.comp_def]
    exact hEq.le

/-- `parCopies` multiplies `cliffordCount` by `es.length`. -/
theorem LayeredCircuit.cliffordCount_parCopies {m N : ℕ} (C : LayeredCircuit m)
    (es : List (Fin m ↪ Fin N)) (hpair : es.Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j) :
    (parCopies C es hpair).cliffordCount = es.length * C.cliffordCount := by
  cases es with
  | nil => simp [parCopies]
  | cons e es' =>
    have hlayer : ∀ L : Layer m,
        (L.parCopies (e :: es') hpair).cliffordCount = (e :: es').length * L.cliffordCount := by
      intro L
      have hlen : (L.parCopies (e :: es') hpair).gates.length =
          (e :: es').length * L.gates.length := by
        simp only [Layer.parCopies, List.length_flatMap, Layer.gates_mapWires, List.length_map,
          List.map_cons, List.sum_cons, List.map_const', List.sum_replicate, smul_eq_mul,
          List.length_cons]
        ring
      cases hT : L.isTLayer
      · rw [Layer.cliffordCount_of_not_isTLayer (L.parCopies (e :: es') hpair) hT,
          Layer.cliffordCount_of_not_isTLayer L hT, hlen]
      · rw [Layer.cliffordCount_of_isTLayer (L.parCopies (e :: es') hpair) hT,
          Layer.cliffordCount_of_isTLayer L hT, mul_zero]
    simp only [parCopies, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, cliffordCount,
      List.map_map]
    have hcongr : List.map (Layer.cliffordCount ∘ fun L ↦ L.parCopies (e :: es') hpair) C.layers =
        List.map (fun L ↦ (e :: es').length * L.cliffordCount) C.layers :=
      List.map_congr_left fun L _ ↦ hlayer L
    rw [hcongr]
    induction C.layers with
    | nil => simp
    | cons L ls ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, mul_add]

/-- `parCopies` multiplies `tCount` by `es.length`. -/
theorem LayeredCircuit.tCount_parCopies {m N : ℕ} (C : LayeredCircuit m)
    (es : List (Fin m ↪ Fin N)) (hpair : es.Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j) :
    (parCopies C es hpair).tCount = es.length * C.tCount := by
  cases es with
  | nil => simp [parCopies]
  | cons e es' =>
    have hlayer : ∀ L : Layer m,
        (L.parCopies (e :: es') hpair).tCount = (e :: es').length * L.tCount := by
      intro L
      have hlen : (L.parCopies (e :: es') hpair).gates.length =
          (e :: es').length * L.gates.length := by
        simp only [Layer.parCopies, List.length_flatMap, Layer.gates_mapWires, List.length_map,
          List.map_cons, List.sum_cons, List.map_const', List.sum_replicate, smul_eq_mul,
          List.length_cons]
        ring
      cases hT : L.isTLayer
      · rw [Layer.tCount_of_not_isTLayer (L.parCopies (e :: es') hpair) hT,
          Layer.tCount_of_not_isTLayer L hT, mul_zero]
      · rw [Layer.tCount_of_isTLayer (L.parCopies (e :: es') hpair) hT,
          Layer.tCount_of_isTLayer L hT, hlen]
    simp only [parCopies, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, tCount,
      List.map_map]
    have hcongr : List.map (Layer.tCount ∘ fun L ↦ L.parCopies (e :: es') hpair) C.layers =
        List.map (fun L ↦ (e :: es').length * L.tCount) C.layers :=
      List.map_congr_left fun L _ ↦ hlayer L
    rw [hcongr]
    induction C.layers with
    | nil => simp
    | cons L ls ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, mul_add]

/-! ### Helper lemmas for evaluating elementary gates on computational basis kets -/

/-- Matrix entry of a placed 1-qubit gate on wire `w`. -/
theorem matrix_single1 {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N)
    (y x : Fin N → Bool) :
    (LayeredCircuit.single1 g hg w).matrix.1 y x =
      if ∀ j, j ≠ w → y j = x j then
        g.toGate.1 (fun _ ↦ y w) (fun _ ↦ x w)
      else 0 := by
  change (LayeredCircuit.single (PlacedElemGate.mk1 g hg w)).matrix.1 y x = _
  rw [LayeredCircuit.matrix_single, PlacedElemGate.toPlacedGate_eq, PlacedGate.matrix_apply]
  have hiff : (∀ j : Fin N, (¬∃ i : Fin g.arity, w = j) → y j = x j) ↔
      ∀ j : Fin N, j ≠ w → y j = x j := by
    have hne : Nonempty (Fin g.arity) := ⟨⟨0, by omega⟩⟩
    constructor
    · intro h j hj; exact h j fun ⟨_, h'⟩ ↦ hj h'.symm
    · intro h j hj; exact h j fun h' ↦ hj ⟨Classical.arbitrary _, h'.symm⟩
  change (if ∀ j : Fin N, (¬∃ i : Fin g.arity, w = j) → y j = x j then
      g.toGate.1 (fun _ ↦ y w) (fun _ ↦ x w) else 0) = _
  rw [if_congr hiff rfl rfl]

/-- Evaluation of a placed 1-qubit diagonal gate on `ket x`. -/
theorem eval_single1_diag {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N)
    (φ : Bool → ℂ)
    (hdiag : ∀ y x : Fin g.arity → Bool,
      g.toGate.1 y x = if y = x then φ (x ⟨0, by omega⟩) else 0)
    (x : Fin N → Bool) :
    (LayeredCircuit.single1 g hg w).eval (ket x) = φ (x w) • ket x := by
  ext y
  rw [LayeredCircuit.eval_ket_apply, matrix_single1, hdiag]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  have hfun : ((fun _ : Fin g.arity ↦ y w) = fun _ ↦ x w) ↔ y w = x w := by
    constructor
    · intro h; exact congrFun h ⟨0, by omega⟩
    · intro h; exact funext fun _ ↦ h
  rw [if_congr hfun rfl rfl]
  by_cases hyx : y = x
  · subst hyx; simp
  · have hnot : ¬((∀ j, j ≠ w → y j = x j) ∧ y w = x w) := by
      intro ⟨h1, h2⟩
      apply hyx; funext j
      by_cases hj : j = w
      · subst hj; exact h2
      · exact h1 j hj
    split_ifs <;> simp_all

/-- Evaluation of a placed Pauli-`X` gate on `ket x`. -/
theorem eval_single1_pauliX {N : ℕ} (w : Fin N) (x : Fin N → Bool) :
    (LayeredCircuit.single1 .gX rfl w).eval (ket x) = ket (Function.update x w (!x w)) := by
  ext y
  rw [LayeredCircuit.eval_ket_apply, matrix_single1 .gX rfl w, ElemGate.toGate_gX,
    Gate.not_apply, ket_apply]
  have hiff : ((∀ j, j ≠ w → y j = x j) ∧ (fun _ : Fin 1 ↦ y w) = fun _ ↦ !x w) ↔
      y = Function.update x w (!x w) := by
    constructor
    · intro ⟨h1, h2⟩; funext j
      by_cases hj : j = w
      · subst hj; simp [congrFun h2 0]
      · simp [hj, h1 j hj]
    · intro h; subst h
      refine ⟨fun j hj ↦ by simp [hj], funext fun _ ↦ by simp⟩
  rw [← ite_and, if_congr hiff rfl rfl]

/-- Evaluation of a placed Pauli-`Y` gate on `ket x`. -/
theorem eval_single1_pauliY {N : ℕ} (w : Fin N) (x : Fin N → Bool) :
    (LayeredCircuit.single1 .gY rfl w).eval (ket x) =
      (if x w then -Complex.I else Complex.I) • ket (Function.update x w (!x w)) := by
  ext y
  rw [LayeredCircuit.eval_ket_apply, matrix_single1 .gY rfl w, ElemGate.toGate_gY, pauliY_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  have hiff : ((∀ j, j ≠ w → y j = x j) ∧ y w = !x w) ↔ y = Function.update x w (!x w) := by
    constructor
    · intro ⟨h1, h2⟩; funext j
      by_cases hj : j = w
      · subst hj; simp [h2]
      · simp [hj, h1 j hj]
    · intro h; subst h
      exact ⟨fun j hj ↦ by simp [hj], by simp⟩
  rw [← ite_and, if_congr hiff rfl rfl]
  by_cases hy : y = Function.update x w (!x w)
  · rw [ite_eq_left hy, ite_eq_left hy, mul_one]
  · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]

/-- Evaluation of a placed Pauli-`Z` gate on `ket x`. -/
theorem eval_single1_pauliZ {N : ℕ} (w : Fin N) (x : Fin N → Bool) :
    (LayeredCircuit.single1 .gZ rfl w).eval (ket x) =
      (if x w then (-1 : ℂ) else 1) • ket x := by
  refine eval_single1_diag .gZ rfl w (fun b ↦ if b then -1 else 1) (fun y x ↦ ?_) x
  rw [ElemGate.toGate_gZ]
  change Gate.pauliZ.1 y x = if y = x then (if x 0 then -1 else 1) else 0
  rw [Gate.pauliZ_apply, if_congr (fin1_eq_iff y x) rfl rfl]
  split_ifs with h1 <;> simp_all

/-- Evaluation of a placed `S` gate on `ket x`. -/
theorem eval_single1_phaseS {N : ℕ} (w : Fin N) (x : Fin N → Bool) :
    (LayeredCircuit.single1 .gS rfl w).eval (ket x) =
      (if x w then Complex.I else 1) • ket x :=
  eval_single1_diag .gS rfl w (fun b ↦ if b then Complex.I else 1)
    (fun y x ↦ by rw [ElemGate.toGate_gS]; exact phaseS_apply y x) x

/-- Evaluation of a placed `S†` gate on `ket x`. -/
theorem eval_single1_phaseSdg {N : ℕ} (w : Fin N) (x : Fin N → Bool) :
    (LayeredCircuit.single1 .gSdg rfl w).eval (ket x) =
      (if x w then -Complex.I else 1) • ket x :=
  eval_single1_diag .gSdg rfl w (fun b ↦ if b then -Complex.I else 1)
    (fun y x ↦ by rw [ElemGate.toGate_gSdg]; exact phaseSdg_apply y x) x

/-- Evaluation of a placed `T` gate on `ket x`. -/
theorem eval_single1_phaseT {N : ℕ} (w : Fin N) (x : Fin N → Bool) :
    (LayeredCircuit.single1 .gT rfl w).eval (ket x) =
      (if x w then Complex.exp (Complex.I * (π / 4)) else 1) • ket x :=
  eval_single1_diag .gT rfl w (fun b ↦ if b then Complex.exp (Complex.I * (π / 4)) else 1)
    (fun y x ↦ by
      rw [ElemGate.toGate_gT]
      change Gate.phaseT.1 y x = if y =
        x then (if x 0 then Complex.exp (Complex.I * (π / 4)) else 1) else 0
      rw [Gate.phaseT_apply, if_congr (fin1_eq_iff y x) rfl rfl]) x

/-- Evaluation of a placed `T†` gate on `ket x`. -/
theorem eval_single1_phaseTdg {N : ℕ} (w : Fin N) (x : Fin N → Bool) :
    (LayeredCircuit.single1 .gTdg rfl w).eval (ket x) =
      (if x w then Complex.exp (-(Complex.I * (π / 4))) else 1) • ket x :=
  eval_single1_diag .gTdg rfl w (fun b ↦ if b then Complex.exp (-(Complex.I * (π / 4))) else 1)
    (fun y x ↦ by rw [ElemGate.toGate_gTdg]; exact phaseTdg_apply y x) x

/-- Evaluation of a placed `H` gate on `ket x`. -/
theorem eval_single1_hadamard {N : ℕ} (w : Fin N) (x : Fin N → Bool) :
    (LayeredCircuit.single1 .gH rfl w).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update x w false) +
          (if x w then (-1 : ℂ) else 1) • ket (Function.update x w true)) := by
  ext y
  rw [LayeredCircuit.eval_ket_apply, matrix_single1 .gH rfl w, ElemGate.toGate_gH,
    Gate.hadamard_apply]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply]
  by_cases hrest : ∀ j, j ≠ w → y j = x j
  · rw [ite_eq_left hrest]
    have hfalse : y = Function.update x w false ↔ y w = false := by
      constructor
      · intro h; simp [h]
      · intro h; funext j; by_cases hj : j = w
        · subst hj; simp [h]
        · simp [hj, hrest j hj]
    have htrue : y = Function.update x w true ↔ y w = true := by
      constructor
      · intro h; simp [h]
      · intro h; funext j; by_cases hj : j = w
        · subst hj; simp [h]
        · simp [hj, hrest j hj]
    rw [if_congr hfalse rfl rfl, if_congr htrue rfl rfl]
    cases y w <;> cases x w <;> simp [mul_comm]
  · rw [ite_eq_right hrest]
    have hn1 : y ≠ Function.update x w false := fun h ↦ hrest fun j hj ↦ by simp [h, hj]
    have hn2 : y ≠ Function.update x w true := fun h ↦ hrest fun j hj ↦ by simp [h, hj]
    simp [hn1, hn2]

/-- Evaluation of a placed `CNOT` gate on `ket x`. -/
theorem eval_single2_cnot {N : ℕ} (c t : Fin N) (hne : c ≠ t) (x : Fin N → Bool) :
    (LayeredCircuit.single2 .gCNOT rfl c t hne).eval (ket x) =
      ket (Function.update x t (x t ^^ x c)) := by
  ext y
  rw [LayeredCircuit.eval_ket_apply]
  change (LayeredCircuit.single (PlacedElemGate.mk2 .gCNOT rfl c t hne)).matrix.1 y x = _
  rw [LayeredCircuit.matrix_single, PlacedElemGate.toPlacedGate_eq, PlacedGate.matrix_apply,
    ket_apply]
  change (if ∀ j, (¬∃ i : Fin 2, (if i.val = 0 then c else t) = j) → y j = x j then
      ElemGate.gCNOT.toGate.1 (fun i : Fin 2 ↦ y (if i.val = 0 then c else t))
        (fun i : Fin 2 ↦ x (if i.val = 0 then c else t)) else 0) = _
  rw [ElemGate.toGate_gCNOT, Gate.cnot_apply]
  have hiff : ((∀ j, (¬∃ i : Fin 2, (if i.val = 0 then c else t) = j) → y j = x j) ∧
      (fun i : Fin 2 ↦ y (if i.val = 0 then c else t)) =
        Function.update (fun i : Fin 2 ↦ x (if i.val = 0 then c else t)) 1
          (x t ^^ x c)) ↔
      y = Function.update x t (x t ^^ x c) := by
    constructor
    · intro ⟨h1, h2⟩; funext j
      by_cases hjt : j = t
      · subst hjt
        have := congrFun h2 1
        simpa using this
      · by_cases hjc : j = c
        · subst hjc
          have := congrFun h2 0
          simpa [hne] using this
        · have hnot : ¬∃ i : Fin 2, (if i.val = 0 then c else t) = j := by
            rintro ⟨i, hi⟩; fin_cases i <;> simp_all
          simp [hjt, h1 j hnot]
    · intro h; subst h
      refine ⟨fun j hj ↦ ?_, funext fun i ↦ ?_⟩
      · have hjt : j ≠ t := fun h' ↦ hj ⟨1, by simp [h']⟩
        simp [hjt]
      · fin_cases i <;> simp [hne]
  change (if ∀ j, (¬∃ i : Fin 2, (if i.val = 0 then c else t) = j) → y j = x j then
      if (fun i : Fin 2 ↦ y (if i.val = 0 then c else t)) =
        Function.update (fun i : Fin 2 ↦ x (if i.val = 0 then c else t)) 1 (x t ^^ x c)
      then 1 else 0 else 0) = _
  rw [← ite_and, if_congr hiff rfl rfl]

/-- Evaluation of a placed `CZ` gate on `ket x`. -/
theorem eval_single2_cz {N : ℕ} (c t : Fin N) (hne : c ≠ t) (x : Fin N → Bool) :
    (LayeredCircuit.single2 .gCZ rfl c t hne).eval (ket x) =
      (if x c && x t then (-1 : ℂ) else 1) • ket x := by
  ext y
  rw [LayeredCircuit.eval_ket_apply]
  change (LayeredCircuit.single (PlacedElemGate.mk2 .gCZ rfl c t hne)).matrix.1 y x = _
  rw [LayeredCircuit.matrix_single, PlacedElemGate.toPlacedGate_eq, PlacedGate.matrix_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  change (if ∀ j, (¬∃ i : Fin 2, (if i.val = 0 then c else t) = j) → y j = x j then
      ElemGate.gCZ.toGate.1 (fun i : Fin 2 ↦ y (if i.val = 0 then c else t))
        (fun i : Fin 2 ↦ x (if i.val = 0 then c else t)) else 0) = _
  rw [ElemGate.toGate_gCZ, ctrlZ_apply]
  have hiff : ((∀ j, (¬∃ i : Fin 2, (if i.val = 0 then c else t) = j) → y j = x j) ∧
      (fun i : Fin 2 ↦ y (if i.val = 0 then c else t)) =
        (fun i : Fin 2 ↦ x (if i.val = 0 then c else t))) ↔ y = x := by
    constructor
    · intro ⟨h1, h2⟩; funext j
      by_cases hjc : j = c
      · subst hjc; exact congrFun h2 0
      · by_cases hjt : j = t
        · subst hjt; exact congrFun h2 1
        · exact h1 j fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all
    · intro h; subst h; exact ⟨fun _ _ ↦ rfl, rfl⟩
  change (if ∀ j, (¬∃ i : Fin 2, (if i.val = 0 then c else t) = j) → y j = x j then
      if (fun i : Fin 2 ↦ y (if i.val = 0 then c else t)) =
        (fun i : Fin 2 ↦ x (if i.val = 0 then c else t))
      then (if x c && x t then (-1 : ℂ) else 1) else 0 else 0) = _
  rw [← ite_and, if_congr hiff rfl rfl]
  by_cases hyx : y = x
  · rw [ite_eq_left hyx, ite_eq_left hyx, mul_one]
  · rw [ite_eq_right hyx, ite_eq_right hyx, mul_zero]

/-- Equality of two unitaries checked on all computational basis states `ket x`. -/
theorem unitary_eq_of_eval_ket {N : ℕ} {U V : unitaryGroup (Fin N → Bool) ℂ}
    (h : ∀ x : Fin N → Bool, unitaryEquiv U (ket x) = unitaryEquiv V (ket x)) : U = V := by
  apply Subtype.ext
  ext y x
  have hx := congrArg (fun ψ : Qubits N ↦ ψ.ofLp y) (h x)
  simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using hx

/-- Equality of a layered circuit unitary with `U` checked on all computational basis kets. -/
theorem LayeredCircuit.matrix_eq_of_eval_ket {N : ℕ} {C : LayeredCircuit N}
    {U : unitaryGroup (Fin N → Bool) ℂ}
    (h : ∀ x : Fin N → Bool, C.eval (ket x) = unitaryEquiv U (ket x)) :
    C.matrix = U := by
  apply unitary_eq_of_eval_ket
  intro x
  rw [← LayeredCircuit.eval_eq_unitaryEquiv]
  exact h x

end Papers.arxiv_2004_04170
