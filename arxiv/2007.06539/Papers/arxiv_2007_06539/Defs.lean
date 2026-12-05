module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Gwinner, Marcin Briański, Wojciech
   Burkot, Łukasz Czerwiński, Vladyslav Hlembotskyi, "Benchmarking 16-element quantum search
   algorithms on superconducting quantum processors", arXiv:2007.06539,
   https://arxiv.org/abs/2007.06539. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.ActiveSplit
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Combinatorics.SimpleGraph.Basic

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for 16-Element Quantum Search Benchmarks (`arXiv:2007.06539`)

This module defines the quantum states, phase oracles, local diffusion operators, the recursive
`D_j` quantum search circuit family (Definition 1, `def:Drzewker`, `main.tex:795-808`),
elementary single- and multi-qubit gates (`T†`, `U₃`, `R_y`, `SWAP`, `CZ`, `CCZ`, `CCCZ`,
Margolus), the IBM Q Vigo 5-qubit hardware coupling graph (`fig:figa_zmakiem`,
`main.tex:960-966`), topology-aware circuit predicates, and marginal measurement probabilities
on top of the canonical `Cslib.Quantum` circuit framework.

## Main definitions

* `Papers.arxiv_2007_06539.uniformState`: uniform `n`-qubit superposition `|s⟩ = H^{⊗n} |0^n⟩`.
* `Papers.arxiv_2007_06539.phaseOracleGate`,
  `Papers.arxiv_2007_06539.singlePhaseOracle`: general and single-element phase oracles.
* `Papers.arxiv_2007_06539.diffusionGate`: `k`-qubit Grover diffusion operator
  `G_k = 2 |+⟩⟨+| - I`.
* `Papers.arxiv_2007_06539.bitFlipGate`: bitwise Pauli-`X` shift `X^{⊗z}` for XOR alignment.
* `Papers.arxiv_2007_06539.drzewkerUnitary`,
  `Papers.arxiv_2007_06539.drzewkerSchedule`: recursive `D_j` circuit family (`def:Drzewker`).
* `Papers.arxiv_2007_06539.phaseTdagGate`, `Papers.arxiv_2007_06539.u3Gate`,
  `Papers.arxiv_2007_06539.ryGate`, `Papers.arxiv_2007_06539.swapGate`,
  `Papers.arxiv_2007_06539.czGate`, `Papers.arxiv_2007_06539.cczGate`,
  `Papers.arxiv_2007_06539.ccczGate`, `Papers.arxiv_2007_06539.margolusGate`: elementary
  unitary gates used in the circuit decompositions.
* `Papers.arxiv_2007_06539.vigoGraph`, `Papers.arxiv_2007_06539.IsTopologyAware`,
  `Papers.arxiv_2007_06539.IsNativeCnotTopologyAware`: IBM Q Vigo coupling graph and
  topology-aware circuit predicates.
* `Papers.arxiv_2007_06539.marginalProb`: marginal computational-basis measurement probability
  on a qubit subregister.

## Main results

* `Papers.arxiv_2007_06539.hadamardLayer_eval_ket_zero`: `H^{⊗n} |0^n⟩ = uniformState n`.
* `Papers.arxiv_2007_06539.unitaryEquiv_place_diffusionGate_apply`: exact amplitude action of a
  placed local diffusion operator `G_k[e]`.
* `Papers.arxiv_2007_06539.bitFlipGate_comm_place_diffusion`,
  `Papers.arxiv_2007_06539.bitFlipGate_conj_singlePhaseOracle`: XOR covariance primitives.
* `Papers.arxiv_2007_06539.evalSearchSchedule_drzewkerSchedule`,
  `Papers.arxiv_2007_06539.length_drzewkerSchedule`: exact schedule and `2^j - 1` query count
  of `D_j`.
-/

public section

namespace Papers.arxiv_2007_06539

open Matrix Finset Cslib.Quantum Cslib.Circuits.Frontier

/-! ### Internal finite-sum helpers -/

private theorem sum_fin1_bool (f : (Fin 1 → Bool) → ℂ) :
    ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ true) + f (fun _ ↦ false) := by
  let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [Fintype.sum_equiv eqv1 f (fun b ↦ f (fun _ ↦ b)) (fun z ↦
    congrArg f (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)), Fintype.sum_bool]

private theorem sum_fin3_bool (f : (Fin 3 → Bool) → ℂ) :
    ∑ z : Fin 3 → Bool, f z =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        f (fun i ↦ match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c) := by
  let eqv3 : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun z ↦ (z 0, z 1, z 2)
      invFun := fun p i ↦ match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
      left_inv := fun z ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv eqv3 f
    (fun p : Bool × Bool × Bool ↦
      f (fun i ↦ match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2))
    (fun z ↦ congrArg f (funext fun i ↦ by fin_cases i <;> rfl)),
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private theorem fin3_fun_eq_iff (y x : Fin 3 → Bool) :
    y = x ↔ y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩,
    fun ⟨h0, h1, h2⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩

private theorem bool_xor_eq_iff (a b c : Bool) : (a = xor b c) ↔ b = xor a c := by
  cases a <;> cases b <;> cases c <;> decide

/-! ### Helper wire embeddings -/

/-- Embedding of a single wire `i : Fin n` as `Fin 1 ↪ Fin n`. -/
def wire1 {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Embedding of two distinct wires `i ≠ j` as `Fin 2 ↪ Fin n`. -/
def wire2 {n : ℕ} (i j : Fin n) (h : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨fun k ↦ if k = 0 then i else j, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h
    · exact absurd hab.symm h
    · rfl⟩

/-- Embedding of three pairwise distinct wires as `Fin 3 ↪ Fin n`. -/
def wire3 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Fin 3 ↪ Fin n :=
  ⟨fun idx ↦ match idx with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hij
    · exact absurd hab hik
    · exact absurd hab.symm hij
    · rfl
    · exact absurd hab hjk
    · exact absurd hab.symm hik
    · exact absurd hab.symm hjk
    · rfl⟩

/-- Placing a 1-qubit gate on wire `i`. -/
noncomputable def placed1 {n : ℕ} (U : Gate 1) (i : Fin n) : PlacedGate n :=
  ⟨1, U, wire1 i⟩

/-- Placing a 2-qubit gate on distinct wires `i, j`. -/
noncomputable def placed2 {n : ℕ} (U : Gate 2) (i j : Fin n) (h : i ≠ j) : PlacedGate n :=
  ⟨2, U, wire2 i j h⟩

/-- Placing a 3-qubit gate on pairwise distinct wires `i, j, k`. -/
noncomputable def placed3 {n : ℕ} (U : Gate 3) (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : PlacedGate n :=
  ⟨3, U, wire3 i j k hij hik hjk⟩

/-- `wire1` evaluation. -/
theorem wire1_apply {n : ℕ} (i : Fin n) (a : Fin 1) : wire1 i a = i := by rfl

/-- `wire2` evaluation at `0`. -/
theorem wire2_zero {n : ℕ} (i j : Fin n) (h : i ≠ j) : wire2 i j h 0 = i := by rfl

/-- `wire2` evaluation at `1`. -/
theorem wire2_one {n : ℕ} (i j : Fin n) (h : i ≠ j) : wire2 i j h 1 = j := by rfl

/-- `wire3` evaluation at `0`. -/
theorem wire3_zero {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 0 = i := by rfl

/-- `wire3` evaluation at `1`. -/
theorem wire3_one {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 1 = j := by rfl

/-- `wire3` evaluation at `2`. -/
theorem wire3_two {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 2 = k := by rfl

/-- Arity of a single-qubit placed gate is `1`. -/
theorem placed1_arity {n : ℕ} (U : Gate 1) (i : Fin n) : (placed1 U i).arity = 1 := by rfl

/-- Arity of a two-qubit placed gate is `2`. -/
theorem placed2_arity {n : ℕ} (U : Gate 2) (i j : Fin n) (h : i ≠ j) :
    (placed2 U i j h).arity = 2 := by rfl

/-- Matrix entry of `placed1 U i`. -/
theorem placed1_matrix_apply {n : ℕ} (U : Gate 1) (i : Fin n) (y x : Fin n → Bool) :
    ((placed1 U i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j, j ≠ i → y j = x j then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (y ∘ wire1 i) (x ∘ wire1 i)
      else 0 := by
  rw [PlacedGate.matrix_apply]
  have hiff : (∀ j, (¬ ∃ a, wire1 i a = j) → y j = x j) ↔ (∀ j, j ≠ i → y j = x j) := by
    constructor <;> intro h j hj
    · exact h j fun ⟨a, ha⟩ ↦ hj (by simpa [wire1_apply] using ha.symm)
    · exact h j fun hji ↦ hj ⟨0, by rw [wire1_apply, hji]⟩
  exact if_congr hiff rfl rfl

/-- Matrix entry of `placed2 U i j h`. -/
theorem placed2_matrix_apply {n : ℕ} (U : Gate 2) (i j : Fin n) (h : i ≠ j)
    (y x : Fin n → Bool) :
    ((placed2 U i j h).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ k, k ≠ i → k ≠ j → y k = x k then
        (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (y ∘ wire2 i j h) (x ∘ wire2 i j h)
      else 0 := by
  rw [PlacedGate.matrix_apply]
  have hiff :
      (∀ k, (¬ ∃ a, wire2 i j h a = k) → y k = x k) ↔ (∀ k, k ≠ i → k ≠ j → y k = x k) := by
    constructor <;> intro hk k h1
    · intro h2
      exact hk k fun ⟨a, ha⟩ ↦ by
        fin_cases a
        · exact h1 (by simpa [wire2_zero] using ha.symm)
        · exact h2 (by simpa [wire2_one] using ha.symm)
    · exact hk k (fun hki ↦ h1 ⟨0, by rw [wire2_zero, hki]⟩)
        (fun hkj ↦ h1 ⟨1, by rw [wire2_one, hkj]⟩)
  exact if_congr hiff rfl rfl

/-- Mapping wires of `placed1 U i` along `e` yields `placed1 U (e i)`. -/
theorem placed1_mapWires {m n : ℕ} (e : Fin m ↪ Fin n) (U : Gate 1) (i : Fin m) :
    (placed1 U i).mapWires e = placed1 U (e i) := by
  simp only [placed1, PlacedGate.mapWires]
  congr 1

/-- Mapping wires of `placed2 U i j h` along `e` yields `placed2 U (e i) (e j) _`. -/
theorem placed2_mapWires {m n : ℕ} (e : Fin m ↪ Fin n) (U : Gate 2) (i j : Fin m) (h : i ≠ j) :
    (placed2 U i j h).mapWires e = placed2 U (e i) (e j) (e.injective.ne h) := by
  simp only [placed2, PlacedGate.mapWires]
  congr 1
  ext a
  fin_cases a
  · simp [wire2_zero]
  · simp [wire2_one]

/-- Two-qubit count of a single-qubit placed gate is `0`. -/
theorem twoQubitCount_placed1_cons {n : ℕ} (U : Gate 1) (i : Fin n) (C : Circuit n) :
    twoQubitCount (placed1 U i :: C) = twoQubitCount C := by
  simp [twoQubitCount_cons, placed1]

/-- Two-qubit count of a two-qubit placed gate adds `1`. -/
theorem twoQubitCount_placed2_cons {n : ℕ} (U : Gate 2) (i j : Fin n) (h : i ≠ j)
    (C : Circuit n) :
    twoQubitCount (placed2 U i j h :: C) = 1 + twoQubitCount C := by
  simp [twoQubitCount_cons, placed2]

/-! ### Uniform superposition and Hadamard layer -/

/-- The uniform `n`-qubit superposition `|s⟩ = 2^{-n/2} ∑_{x ∈ {0,1}^n} |x⟩`. -/
noncomputable def uniformState (n : ℕ) : Qubits n :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ)

/-- Coordinate value of `uniformState n`. -/
theorem uniformState_apply (n : ℕ) (x : Fin n → Bool) :
    (uniformState n).ofLp x = (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) := by
  rfl

/-- `uniformState n` is a unit vector. -/
theorem norm_uniformState (n : ℕ) : ‖uniformState n‖ = 1 := by
  have hpos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have hsq : ‖uniformState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, sum_const,
      card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hpos.le]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (uniformState n)]

/-- Circuit applying a Hadamard gate to every qubit of an `n`-qubit register. -/
noncomputable def hadamardLayer (n : ℕ) : Circuit n :=
  (List.finRange n).map (placed1 Gate.hadamard)

/-- Explicit gate-list characterization of `hadamardLayer n`. -/
theorem hadamardLayer_eq_map (n : ℕ) :
    hadamardLayer n = (List.finRange n).map (placed1 Gate.hadamard) := by
  rfl

/-- The Hadamard layer contains zero two-qubit gates. -/
theorem twoQubitCount_hadamardLayer (n : ℕ) : twoQubitCount (hadamardLayer n) = 0 := by
  suffices ∀ l : List (Fin n), twoQubitCount (l.map (placed1 Gate.hadamard)) = 0 from
    this (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, twoQubitCount_placed1_cons, ih]

/-- Action of a single-qubit Hadamard gate placed on wire `a`. -/
theorem placed1_hadamard_eval_apply {n : ℕ} (a : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((placed1 Gate.hadamard a).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y a false) +
          (if y a then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y a true)) := by
  rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  have hterm (x : Fin n → Bool) :
      ((placed1 Gate.hadamard a).matrix : Matrix _ _ ℂ) y x * ψ.ofLp x =
        if AgreeOff (wire1 a) x y then
          ((if y a && x a then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * ψ.ofLp x
        else 0 := by
    rw [PlacedGate.matrix_apply]
    have hiff : (∀ j, (¬ ∃ i, (placed1 Gate.hadamard a).wires i = j) → y j = x j) ↔
        AgreeOff (wire1 a) x y := by
      simp only [placed1, AgreeOff, not_exists]
      exact ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩
    rw [if_congr hiff rfl rfl]
    by_cases ha : AgreeOff (wire1 a) x y
    · simp only [ha, ↓reduceIte]
      rfl
    · simp only [ha, ↓reduceIte, zero_mul]
  simp_rw [hterm]
  rw [sum_agreeOff (wire1 a) y
    (fun x ↦ ((if y a && x a then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * ψ.ofLp x),
    sum_fin1_bool]
  have hglue (b : Bool) : glue (wire1 a) (fun _ ↦ b) y = Function.update y a b := by
    funext j
    by_cases hja : j = a
    · subst hja
      rw [Function.update_self]
      have h0 := glue_apply_emb (wire1 j) (fun _ ↦ b) y 0
      rwa [wire1_apply] at h0
    · rw [Function.update_of_ne hja]
      exact glue_of_not (wire1 a) (fun _ ↦ b) y fun i ↦ by
        rw [wire1_apply]; exact Ne.symm hja
  simp only [hglue, Function.update_self, Bool.and_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, one_mul]
  ring

private theorem hadamard_list_eval_apply {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (s : Finset (Fin n)) (hs : ∀ j ∈ l, j ∉ s) (c : ℂ) (ψ : Qubits n)
    (hψ : ∀ y, ψ.ofLp y = if ∀ j, j ∉ s → y j = false then c else 0)
    (y : Fin n → Bool) :
    (Circuit.eval (l.map (placed1 Gate.hadamard)) ψ).ofLp y =
      if ∀ j, j ∉ s ∧ j ∉ l → y j = false then
        (((Real.sqrt (2 ^ l.length : ℕ))⁻¹ : ℝ) : ℂ) * c
      else 0 := by
  induction l generalizing s c ψ y with
  | nil =>
    simp [hψ]
  | cons a l ih =>
    have ha_not_l : a ∉ l := (List.nodup_cons.mp hl).1
    have hl_nd : l.Nodup := (List.nodup_cons.mp hl).2
    have ha_not_s : a ∉ s := hs a List.mem_cons_self
    have hs' : ∀ j ∈ l, j ∉ insert a s := by
      intro j hjl hjins
      rcases Finset.mem_insert.mp hjins with rfl | hjs
      · exact ha_not_l hjl
      · exact hs j (List.mem_cons_of_mem _ hjl) hjs
    rw [List.map_cons, Circuit.eval_cons]
    have hψ' : ∀ u, ((placed1 Gate.hadamard a).eval ψ).ofLp u =
        if ∀ j, j ∉ insert a s → u j = false then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * c
        else 0 := by
      intro u
      rw [placed1_hadamard_eval_apply, hψ, hψ]
      have hT : ¬ ∀ j, j ∉ s → Function.update u a true j = false := fun h ↦ by
        have := h a ha_not_s
        simp at this
      have hF : (∀ j, j ∉ s → Function.update u a false j = false) ↔
          (∀ j, j ∉ insert a s → u j = false) := by
        constructor
        · intro h j hj
          have hja : j ≠ a := fun h' ↦ hj (h' ▸ Finset.mem_insert_self a s)
          have hjs : j ∉ s := fun h' ↦ hj (Finset.mem_insert_of_mem h')
          simpa [Function.update_of_ne hja] using h j hjs
        · intro h j hjs
          by_cases hja : j = a
          · subst hja; simp
          · rw [Function.update_of_ne hja]
            exact h j (by simp [hja, hjs])
      rw [if_congr hF rfl rfl]
      simp only [hT, ↓reduceIte, mul_zero, add_zero]
      split_ifs <;> ring
    rw [ih hl_nd (insert a s) hs' ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * c) _ hψ' y]
    have hcond : (∀ j, j ∉ insert a s ∧ j ∉ l → y j = false) ↔
        (∀ j, j ∉ s ∧ j ∉ a :: l → y j = false) := by
      constructor
      · intro h j ⟨h1, h2⟩
        refine h j ⟨?_, fun hjl ↦ h2 (List.mem_cons_of_mem _ hjl)⟩
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hjs
        · exact h2 List.mem_cons_self
        · exact h1 hjs
      · intro h j ⟨h1, h2⟩
        refine h j ⟨fun hjs ↦ h1 (Finset.mem_insert_of_mem hjs), ?_⟩
        intro hja
        rcases List.mem_cons.mp hja with h' | hjl
        · exact h1 (h' ▸ Finset.mem_insert_self a s)
        · exact h2 hjl
    have hsqrt :
        (((Real.sqrt (2 ^ l.length : ℕ))⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * c) =
          (((Real.sqrt (2 ^ (a :: l).length : ℕ))⁻¹ : ℝ) : ℂ) * c := by
      rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by positivity)]
      congr 3
      simp only [List.length_cons, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [if_congr hcond hsqrt rfl]

/-- Applying `hadamardLayer n` to `|0^n⟩` prepares `uniformState n`. -/
theorem hadamardLayer_eval_ket_zero (n : ℕ) :
    (hadamardLayer n).eval (ket (fun _ ↦ false)) = uniformState n := by
  ext y
  rw [hadamardLayer,
    hadamard_list_eval_apply (List.finRange n) (List.nodup_finRange n) ∅ (by simp) 1
      (ket (fun _ ↦ false)) (fun z ↦ by simp [ket_apply, funext_iff]) y]
  simp [uniformState_apply]

/-! ### Phase oracles and local diffusion operators -/

/-- The `n`-qubit diagonal phase oracle negating amplitudes of basis states with `P x = true`
(`main.tex:158`). -/
noncomputable def phaseOracleGate {n : ℕ} (P : (Fin n → Bool) → Bool) : Gate n :=
  ⟨Matrix.diagonal fun x ↦ if P x then (-1 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [Finset.sum_eq_single y]
      · cases P y <;> simp
      · intro z _ hzy; simp [Ne.symm hzy]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · simp only [hyx, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hyz : y = z
      · subst hyz; simp [Ne.symm hyx]
      · simp [hyz]⟩

/-- Matrix entry of `phaseOracleGate`. -/
theorem phaseOracleGate_apply {n : ℕ} (P : (Fin n → Bool) → Bool) (y x : Fin n → Bool) :
    (phaseOracleGate P : Matrix _ _ ℂ) y x =
      if y = x then (if P x then (-1 : ℂ) else 1) else 0 := by
  by_cases h : y = x
  · subst h; simp [phaseOracleGate]
  · simp [phaseOracleGate, h]

/-- Action of `phaseOracleGate` on an `n`-qubit state. -/
theorem unitaryEquiv_phaseOracleGate_apply {n : ℕ} (P : (Fin n → Bool) → Bool) (ψ : Qubits n)
    (y : Fin n → Bool) :
    (unitaryEquiv (phaseOracleGate P) ψ).ofLp y = (if P y then (-1 : ℂ) else 1) * ψ.ofLp y := by
  simp only [unitaryEquiv_apply, mulVec, dotProduct, phaseOracleGate_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single y (fun z _ hzy ↦ ite_eq_right (Ne.symm hzy))
    (fun hy ↦ absurd (mem_univ y) hy)]
  simp

/-- `phaseOracleGate` is self-inverse. -/
theorem phaseOracleGate_mul_self {n : ℕ} (P : (Fin n → Bool) → Bool) :
    phaseOracleGate P * phaseOracleGate P = 1 := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, phaseOracleGate_apply,
    Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [Finset.sum_eq_single y (fun z _ hzy ↦ by simp [Ne.symm hzy])
      (fun hy ↦ absurd (mem_univ y) hy)]
    cases P y <;> simp
  · simp only [hyx, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hyz : y = z
    · subst hyz; simp [hyx]
    · simp [hyz]

/-- Phase oracle marking a single element `z : Fin n → Bool`. -/
noncomputable def singlePhaseOracle {n : ℕ} (z : Fin n → Bool) : Gate n :=
  phaseOracleGate (fun x ↦ decide (x = z))

/-- Matrix entry of `singlePhaseOracle`. -/
theorem singlePhaseOracle_apply {n : ℕ} (z y x : Fin n → Bool) :
    (singlePhaseOracle z : Matrix _ _ ℂ) y x =
      if y = x then (if x = z then (-1 : ℂ) else 1) else 0 := by
  simp [singlePhaseOracle, phaseOracleGate_apply]

/-- Action of `singlePhaseOracle z` on an `n`-qubit state. -/
theorem unitaryEquiv_singlePhaseOracle_apply {n : ℕ} (z : Fin n → Bool) (ψ : Qubits n)
    (y : Fin n → Bool) :
    (unitaryEquiv (singlePhaseOracle z) ψ).ofLp y =
      (if y = z then (-1 : ℂ) else 1) * ψ.ofLp y := by
  simp [singlePhaseOracle, unitaryEquiv_phaseOracleGate_apply]

/-- The `k`-qubit Grover diffusion operator `G_k = 2 |+⟩⟨+| - I_{2^k}`. -/
noncomputable def diffusionGate (k : ℕ) : Gate k :=
  ⟨Matrix.of fun y x ↦ (2 : ℂ) / (2 ^ k : ℂ) - if y = x then 1 else 0, by
    have hcard : (Fintype.card (Fin k → Bool) : ℂ) = (2 ^ k : ℂ) := by
      simp
    have h2k : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero k (by norm_num)
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    have hstar (a b : Fin k → Bool) :
        star ((2 : ℂ) / (2 ^ k : ℂ) - if a = b then 1 else 0) =
          (2 : ℂ) / (2 ^ k : ℂ) - if a = b then 1 else 0 := by
      split_ifs <;> simp
    simp_rw [hstar]
    have hexpand :
        (∑ z : Fin k → Bool,
          ((2 : ℂ) / (2 ^ k : ℂ) - if y = z then 1 else 0) *
          ((2 : ℂ) / (2 ^ k : ℂ) - if x = z then 1 else 0)) =
        (∑ _z : Fin k → Bool, ((2 : ℂ) / (2 ^ k : ℂ)) ^ 2) -
        ((2 : ℂ) / (2 ^ k : ℂ)) * (∑ z : Fin k → Bool, if x = z then (1 : ℂ) else 0) -
        ((2 : ℂ) / (2 ^ k : ℂ)) * (∑ z : Fin k → Bool, if y = z then (1 : ℂ) else 0) +
        (∑ z : Fin k → Bool, (if y = z then (1 : ℂ) else 0) * (if x = z then (1 : ℂ) else 0)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      ring
    rw [hexpand, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hsum_x : (∑ z : Fin k → Bool, if x = z then (1 : ℂ) else 0) = 1 := by simp
    have hsum_y : (∑ z : Fin k → Bool, if y = z then (1 : ℂ) else 0) = 1 := by simp
    have hsum_xy :
        (∑ z : Fin k → Bool, (if y = z then (1 : ℂ) else 0) * (if x = z then (1 : ℂ) else 0)) =
          if y = x then 1 else 0 := by
      rw [Finset.sum_eq_single x]
      · by_cases hyx : y = x <;> simp [hyx]
      · intro z _ hzx; simp [Ne.symm hzx]
      · intro hx; exact absurd (mem_univ x) hx
    rw [hsum_x, hsum_y, hsum_xy]
    field_simp
    ring⟩

/-- Matrix entry of `diffusionGate k`. -/
theorem diffusionGate_apply (k : ℕ) (y x : Fin k → Bool) :
    (diffusionGate k : Matrix _ _ ℂ) y x = (2 : ℂ) / (2 ^ k : ℂ) - if y = x then 1 else 0 := by
  rfl

/-- `diffusionGate k` is self-inverse (`G_k^2 = I`). -/
theorem diffusionGate_mul_self (k : ℕ) : diffusionGate k * diffusionGate k = 1 := by
  have hstar : star (diffusionGate k).val = (diffusionGate k).val := by
    ext y x
    simp only [Matrix.star_apply, diffusionGate_apply]
    by_cases h : y = x <;> simp [h, eq_comm]
  apply Subtype.ext
  have hu := Matrix.mem_unitaryGroup_iff.mp (diffusionGate k).2
  simpa [hstar] using hu

/-- Exact action of a placed local diffusion operator `G_k[e]` on an `n`-qubit state: on each
coset agreeing off `e`, it inverts amplitudes about the coset mean. -/
theorem unitaryEquiv_place_diffusionGate_apply {n k : ℕ} (e : Fin k ↪ Fin n) (ψ : Qubits n)
    (y : Fin n → Bool) :
    (unitaryEquiv (place e (diffusionGate k)) ψ).ofLp y =
      ((2 : ℂ) / (2 ^ k : ℂ)) * (∑ b : Fin k → Bool, ψ.ofLp (glue e b y)) - ψ.ofLp y := by
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  have hterm (x : Fin n → Bool) :
      (place e (diffusionGate k) : Matrix _ _ ℂ) y x * ψ.ofLp x =
        if AgreeOff e x y then
          ((2 : ℂ) / (2 ^ k : ℂ) - if y ∘ e = x ∘ e then 1 else 0) * ψ.ofLp x
        else 0 := by
    rw [place_apply, diffusionGate_apply]
    have hiff : (∀ j, (¬ ∃ i, e i = j) → y j = x j) ↔ AgreeOff e x y := by
      simp only [AgreeOff, not_exists]
      exact ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩
    rw [if_congr hiff rfl rfl]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [sum_agreeOff e y
    (fun x ↦ ((2 : ℂ) / (2 ^ k : ℂ) - if y ∘ e = x ∘ e then 1 else 0) * ψ.ofLp x)]
  have hsimp :
      (∑ b : Fin k → Bool,
        ((2 : ℂ) / (2 ^ k : ℂ) - if y ∘ e = (glue e b y) ∘ e then 1 else 0) *
          ψ.ofLp (glue e b y)) =
      ((2 : ℂ) / (2 ^ k : ℂ)) * (∑ b : Fin k → Bool, ψ.ofLp (glue e b y)) -
        ∑ b : Fin k → Bool, (if y ∘ e = b then (1 : ℂ) else 0) * ψ.ofLp (glue e b y) := by
    simp only [glue_comp, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsimp]
  congr 1
  rw [Finset.sum_eq_single (y ∘ e)]
  · simp [glue_comp_of_agreeOff (AgreeOff.refl e y)]
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (mem_univ _) h

/-! ### Bitwise XOR shift gate for oracle alignment (`main.tex:303`) -/

/-- Bitwise Pauli-`X` shift gate `X^{⊗z} : |x⟩ ↦ |x ⊕ z⟩`. -/
noncomputable def bitFlipGate {n : ℕ} (z : Fin n → Bool) : Gate n :=
  Gate.ofInvolutive (fun x i ↦ xor (x i) (z i)) fun x ↦ by
    funext i
    dsimp only
    cases x i <;> cases z i <;> rfl

/-- Matrix entry of `bitFlipGate`. -/
theorem bitFlipGate_apply {n : ℕ} (z y x : Fin n → Bool) :
    (bitFlipGate z : Matrix _ _ ℂ) y x =
      if y = (fun i ↦ xor (x i) (z i)) then 1 else 0 :=
  Gate.ofPerm_apply _ y x

/-- Action of `bitFlipGate z` on an `n`-qubit state. -/
theorem unitaryEquiv_bitFlipGate_apply {n : ℕ} (z : Fin n → Bool) (ψ : Qubits n)
    (y : Fin n → Bool) :
    (unitaryEquiv (bitFlipGate z) ψ).ofLp y = ψ.ofLp (fun i ↦ xor (y i) (z i)) := by
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  have hiff (x : Fin n → Bool) :
      (y = fun i ↦ xor (x i) (z i)) ↔ x = fun i ↦ xor (y i) (z i) := by
    simp only [funext_iff, bool_xor_eq_iff]
  simp_rw [bitFlipGate_apply, hiff, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (fun i ↦ xor (y i) (z i))
    (fun x _ hx ↦ ite_eq_right hx) (fun h ↦ absurd (mem_univ _) h)]
  simp

/-- `bitFlipGate z` is self-inverse. -/
theorem bitFlipGate_mul_self {n : ℕ} (z : Fin n → Bool) :
    bitFlipGate z * bitFlipGate z = 1 := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, bitFlipGate_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (fun i ↦ xor (x i) (z i))]
  · have hx : (fun i ↦ xor (xor (x i) (z i)) (z i)) = x := by
      funext i; cases x i <;> cases z i <;> rfl
    simp only [↓reduceIte, mul_one, hx]
  · intro w _ hw; simp [hw]
  · intro h; exact absurd (mem_univ _) h

/-- `bitFlipGate z` fixes the uniform superposition `|s⟩`. -/
theorem bitFlipGate_fixes_uniformState {n : ℕ} (z : Fin n → Bool) :
    unitaryEquiv (bitFlipGate z) (uniformState n) = uniformState n := by
  ext y
  rw [unitaryEquiv_bitFlipGate_apply, uniformState_apply, uniformState_apply]

/-- `bitFlipGate z` commutes with every placed local diffusion operator `G_k[e]`. -/
theorem bitFlipGate_comm_place_diffusion {n k : ℕ} (e : Fin k ↪ Fin n) (z : Fin n → Bool) :
    bitFlipGate z * place e (diffusionGate k) = place e (diffusionGate k) * bitFlipGate z := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, bitFlipGate_apply]
  have h1 :
      (∑ w : Fin n → Bool,
        (if y = fun i ↦ xor (w i) (z i) then (1 : ℂ) else 0) *
          (place e (diffusionGate k) : Matrix _ _ ℂ) w x) =
      (place e (diffusionGate k) : Matrix _ _ ℂ) (fun i ↦ xor (y i) (z i)) x := by
    have hiff (w : Fin n → Bool) :
        (y = fun i ↦ xor (w i) (z i)) ↔ w = fun i ↦ xor (y i) (z i) := by
      simp only [funext_iff, bool_xor_eq_iff]
    simp_rw [hiff, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (fun i ↦ xor (y i) (z i))
      (fun w _ hw ↦ ite_eq_right hw) (fun h ↦ absurd (mem_univ _) h)]
    simp
  have h2 :
      (∑ w : Fin n → Bool,
        (place e (diffusionGate k) : Matrix _ _ ℂ) y w *
          (if w = fun i ↦ xor (x i) (z i) then (1 : ℂ) else 0)) =
      (place e (diffusionGate k) : Matrix _ _ ℂ) y (fun i ↦ xor (x i) (z i)) := by
    rw [Finset.sum_eq_single (fun i ↦ xor (x i) (z i))
      (fun w _ hw ↦ by simp [hw]) (fun h ↦ absurd (mem_univ _) h)]
    simp
  rw [h1, h2, place_apply, place_apply, diffusionGate_apply, diffusionGate_apply]
  have hoff :
      (∀ j, (¬ ∃ i, e i = j) → xor (y j) (z j) = x j) ↔
        (∀ j, (¬ ∃ i, e i = j) → y j = xor (x j) (z j)) := by
    constructor <;> intro h j hj
    · exact (bool_xor_eq_iff (x j) (y j) (z j)).mp (h j hj).symm
    · exact ((bool_xor_eq_iff (x j) (y j) (z j)).mpr (h j hj)).symm
  have hcomp :
      ((fun i ↦ xor (y i) (z i)) ∘ e = x ∘ e) ↔ (y ∘ e = (fun i ↦ xor (x i) (z i)) ∘ e) := by
    simp only [funext_iff, Function.comp_apply]
    constructor <;> intro h i
    · exact (bool_xor_eq_iff (x (e i)) (y (e i)) (z (e i))).mp (h i).symm
    · exact ((bool_xor_eq_iff (x (e i)) (y (e i)) (z (e i))).mpr (h i)).symm
  rw [if_congr hoff (by rw [if_congr hcomp rfl rfl]) rfl]

/-- Conjugating the all-zero phase oracle by `bitFlipGate z` produces `singlePhaseOracle z`. -/
theorem bitFlipGate_conj_singlePhaseOracle {n : ℕ} (z : Fin n → Bool) :
    bitFlipGate z * singlePhaseOracle (fun _ ↦ false) * bitFlipGate z =
      singlePhaseOracle z := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, bitFlipGate_apply, singlePhaseOracle_apply]
  rw [Finset.sum_eq_single (fun i ↦ xor (x i) (z i))
    (fun w _ hw ↦ by simp [hw]) (fun h ↦ absurd (mem_univ _) h)]
  simp only [↓reduceIte, mul_one]
  rw [Finset.sum_eq_single (fun i ↦ xor (x i) (z i))
    (fun w _ hw ↦ by simp [hw]) (fun h ↦ absurd (mem_univ _) h)]
  have hx : (fun i ↦ xor (xor (x i) (z i)) (z i)) = x := by
    funext i; cases x i <;> cases z i <;> rfl
  have h2 : ((fun i ↦ xor (x i) (z i)) = fun _ ↦ false) ↔ x = z := by
    simp only [funext_iff]
    constructor <;> intro h i
    · have hi := h i; cases hx : x i <;> cases hz : z i <;> simp_all
    · rw [h i]; cases z i <;> rfl
  simp only [↓reduceIte, hx, h2]
  by_cases hyx : y = x <;> by_cases hxz : x = z <;> simp_all

/-! ### Definition 1 (`def:Drzewker`, `main.tex:795-808`): Recursive `D_j` circuit family -/

/-- Starting qubit index `k₁ + ⋯ + k_j` of block `j` in a partition `ks`. -/
def blockOffset (ks : List ℕ) (j : ℕ) : ℕ :=
  (ks.take j).sum

/-- Block `j` of `ks` fits inside `Fin ks.sum`. -/
theorem blockOffset_add_le (ks : List ℕ) (j : ℕ) (hj : j < ks.length) :
    blockOffset ks j + ks[j] ≤ ks.sum := by
  have hsplit : ks = ks.take j ++ ks[j] :: ks.drop (j + 1) := by
    have h1 := (List.take_append_drop j ks).symm
    have h2 : ks.drop j = ks[j] :: ks.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [h2] at h1
    exact h1
  conv_rhs => rw [hsplit]
  simp only [blockOffset, List.sum_append, List.sum_cons]
  omega

/-- Wire embedding `Fin k_{j+1} ↪ Fin n` placing the `(j+1)`-th diffusion block `G_{k_{j+1}}`
after the first `k₁ + ⋯ + k_j` qubits. -/
def blockEmbOfPartition (ks : List ℕ) (j : ℕ) (hj : j < ks.length) :
    Fin ks[j] ↪ Fin ks.sum :=
  blockEmb (blockOffset ks j) (blockOffset_add_le ks j hj)

/-- Numeric wire index of `blockEmbOfPartition ks j hj i`. -/
theorem blockEmbOfPartition_apply_val (ks : List ℕ) (j : ℕ) (hj : j < ks.length)
    (i : Fin ks[j]) :
    (blockEmbOfPartition ks j hj i : ℕ) = i.val + (ks.take j).sum := by
  change (blockEmb (blockOffset ks j) (blockOffset_add_le ks j hj) i : ℕ) = _
  rw [blockEmb_apply_val]
  rfl

/-- Placed block diffusion operator `Id_{k₁+⋯+k_j} ⊗ G_{k_{j+1}} ⊗ Id_{k_{j+2}+⋯+k_m}`. -/
noncomputable def drzewkerBlockDiff (ks : List ℕ) (j : ℕ) (hj : j < ks.length) :
    Gate ks.sum :=
  place (blockEmbOfPartition ks j hj) (diffusionGate ks[j])

/-- **Definition 1 (`def:Drzewker`, `main.tex:795-808`)**: for a sequence of block sizes
`ks = (k₁, …, k_m)` with `n = ∑ k_i` and oracle `O : Gate n`, the recursive unitary `D_j`
satisfies `D_0 = Id_n` and
`D_{j+1} = D_j (Id_{k₁+⋯+k_j} ⊗ G_{k_{j+1}} ⊗ Id_{k_{j+2}+⋯+k_m}) O D_j`. -/
noncomputable def drzewkerUnitary (ks : List ℕ) (O : Gate ks.sum) :
    (j : ℕ) → j ≤ ks.length → Gate ks.sum
  | 0, _ => 1
  | j + 1, hj =>
    drzewkerUnitary ks O j (Nat.le_of_succ_le hj) *
      drzewkerBlockDiff ks j hj * O *
      drzewkerUnitary ks O j (Nat.le_of_succ_le hj)

/-- Base case `D_0 = Id_n` of Definition 1 (`main.tex:805`). -/
theorem drzewkerUnitary_zero (ks : List ℕ) (O : Gate ks.sum) :
    drzewkerUnitary ks O 0 (Nat.zero_le _) = 1 := by
  rfl

/-- Recursive step `D_{j+1} = D_j (Id ⊗ G_{k_{j+1}} ⊗ Id) O D_j` of Definition 1
(`main.tex:806`). -/
theorem drzewkerUnitary_succ (ks : List ℕ) (O : Gate ks.sum) (j : ℕ) (hj : j + 1 ≤ ks.length) :
    drzewkerUnitary ks O (j + 1) hj =
      drzewkerUnitary ks O j (Nat.le_of_succ_le hj) *
        drzewkerBlockDiff ks j hj * O *
        drzewkerUnitary ks O j (Nat.le_of_succ_le hj) := by
  rfl

/-- A single step of a local-diffusion search schedule: apply oracle `O`, then `G_k[e]`. -/
abbrev SearchStep (n : ℕ) := Σ k : ℕ, Fin k ↪ Fin n

/-- Unitary of a sequence of `(oracle, local diffusion)` search steps, applied first-to-last. -/
noncomputable def evalSearchSchedule {n : ℕ} (O : Gate n) : List (SearchStep n) → Gate n
  | [] => 1
  | ⟨k, e⟩ :: rest => evalSearchSchedule O rest * place e (diffusionGate k) * O

/-- Schedule evaluation on `[]`. -/
theorem evalSearchSchedule_nil {n : ℕ} (O : Gate n) :
    evalSearchSchedule O ([] : List (SearchStep n)) = 1 := by
  rfl

/-- Schedule evaluation on `s :: rest`. -/
theorem evalSearchSchedule_cons {n : ℕ} (O : Gate n) (s : SearchStep n)
    (rest : List (SearchStep n)) :
    evalSearchSchedule O (s :: rest) =
      evalSearchSchedule O rest * place s.2 (diffusionGate s.1) * O := by
  rfl

/-- Appending two search schedules multiplies their unitaries in reverse order. -/
theorem evalSearchSchedule_append {n : ℕ} (O : Gate n) (s₁ s₂ : List (SearchStep n)) :
    evalSearchSchedule O (s₁ ++ s₂) = evalSearchSchedule O s₂ * evalSearchSchedule O s₁ := by
  induction s₁ with
  | nil => simp [evalSearchSchedule]
  | cons a s₁ ih =>
    simp only [List.cons_append, evalSearchSchedule_cons, ih, mul_assoc]

/-- The explicit ordered sequence of `(oracle, block diffusion)` steps executing `D_j`. -/
def drzewkerSchedule (ks : List ℕ) : (j : ℕ) → j ≤ ks.length → List (SearchStep ks.sum)
  | 0, _ => []
  | j + 1, hj =>
    drzewkerSchedule ks j (Nat.le_of_succ_le hj) ++
      [⟨ks[j], blockEmbOfPartition ks j hj⟩] ++
      drzewkerSchedule ks j (Nat.le_of_succ_le hj)

/-- Base case `drzewkerSchedule ks 0 = []`. -/
theorem drzewkerSchedule_zero (ks : List ℕ) :
    drzewkerSchedule ks 0 (Nat.zero_le _) = [] := by
  rfl

/-- Recursive step of `drzewkerSchedule`. -/
theorem drzewkerSchedule_succ (ks : List ℕ) (j : ℕ) (hj : j + 1 ≤ ks.length) :
    drzewkerSchedule ks (j + 1) hj =
      drzewkerSchedule ks j (Nat.le_of_succ_le hj) ++
        [⟨ks[j], blockEmbOfPartition ks j hj⟩] ++
        drzewkerSchedule ks j (Nat.le_of_succ_le hj) := by
  rfl

/-- Evaluating `drzewkerSchedule ks j hj` reproduces `drzewkerUnitary ks O j hj` identically. -/
theorem evalSearchSchedule_drzewkerSchedule (ks : List ℕ) (O : Gate ks.sum) (j : ℕ)
    (hj : j ≤ ks.length) :
    evalSearchSchedule O (drzewkerSchedule ks j hj) = drzewkerUnitary ks O j hj := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [drzewkerSchedule, evalSearchSchedule_append, evalSearchSchedule_cons,
      evalSearchSchedule_nil, one_mul, ih (Nat.le_of_succ_le hj), drzewkerUnitary_succ,
      drzewkerBlockDiff, mul_assoc]

/-- `D_j` performs exactly `2^j - 1` oracle queries and `2^j - 1` local diffusion steps. -/
theorem length_drzewkerSchedule (ks : List ℕ) (j : ℕ) (hj : j ≤ ks.length) :
    (drzewkerSchedule ks j hj).length = 2 ^ j - 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    simp only [drzewkerSchedule, List.length_append, List.length_singleton,
      ih (Nat.le_of_succ_le hj)]
    rw [pow_succ']
    omega

/-! ### Additional elementary gates (`T†`, `U₃`, `R_y`, `SWAP`, `CZ`, `CCZ`, `CCCZ`, Margolus) -/

/-- Single-qubit `T†` (`-π / 4` phase) gate, the adjoint/inverse of `Gate.phaseT`. -/
noncomputable def phaseTdagGate : Gate 1 :=
  star Gate.phaseT

/-- Matrix entry of `phaseTdagGate`. -/
theorem phaseTdagGate_apply (y x : Fin 1 → Bool) :
    (phaseTdagGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (-Complex.I * (Real.pi / 4)) else 1) else 0 := by
  change star ((Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) x y) = _
  rw [Gate.phaseT_apply]
  cases hy : y 0 <;> cases hx : x 0
  · simp
  · simp
  · simp
  · simp only [↓reduceIte, RCLike.star_def, ← Complex.exp_conj, map_mul, map_div₀, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat]

/-- `T * T† = 1`. -/
theorem phaseT_mul_phaseTdag : Gate.phaseT * phaseTdagGate = 1 :=
  Subtype.ext (Matrix.mem_unitaryGroup_iff.mp Gate.phaseT.2)

private noncomputable def u3Matrix (θ φ lam : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun y x ↦
    match y 0, x 0 with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true => -Complex.exp (Complex.I * lam) * (Real.sin (θ / 2) : ℂ)
    | true, false => Complex.exp (Complex.I * φ) * (Real.sin (θ / 2) : ℂ)
    | true, true => Complex.exp (Complex.I * ((φ : ℂ) + (lam : ℂ))) * (Real.cos (θ / 2) : ℂ)

private theorem u3Matrix_mem_unitary (θ φ lam : ℝ) :
    u3Matrix θ φ lam ∈ unitaryGroup (Fin 1 → Bool) ℂ := by
  have hexp_norm (α : ℝ) :
      Complex.exp (Complex.I * α) * star (Complex.exp (Complex.I * α)) = 1 := by
    rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have h0 : Complex.I * (α : ℂ) + (starRingEnd ℂ) (Complex.I * (α : ℂ)) = 0 := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [h0, Complex.exp_zero]
  have hexp_split :
      Complex.exp (Complex.I * ((φ : ℂ) + (lam : ℂ))) =
        Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (lam : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hcs : ((Real.cos (θ / 2) : ℂ)) ^ 2 + ((Real.sin (θ / 2) : ℂ)) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hsc : star (Real.cos (θ / 2) : ℂ) = (Real.cos (θ / 2) : ℂ) := Complex.conj_ofReal _
  have hss : star (Real.sin (θ / 2) : ℂ) = (Real.sin (θ / 2) : ℂ) := Complex.conj_ofReal _
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply, sum_fin1_bool]
  have heq_iff : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  rw [if_congr heq_iff rfl rfl]
  simp only [Matrix.star_apply, u3Matrix, Matrix.of_apply, hexp_split]
  cases y 0 <;> cases x 0
  · simp only [↓reduceIte, star_mul', star_neg, hsc, hss]
    linear_combination hcs + (Real.sin (θ / 2) : ℂ) ^ 2 * hexp_norm lam
  · simp only [Bool.false_eq_true, ↓reduceIte, star_mul', hsc, hss]
    linear_combination -(Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) *
      star (Complex.exp (Complex.I * (φ : ℂ))) * hexp_norm lam
  · simp only [Bool.true_eq_false, ↓reduceIte, star_mul', star_neg, hsc, hss]
    linear_combination -(Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) *
      Complex.exp (Complex.I * (φ : ℂ)) * hexp_norm lam
  · simp only [↓reduceIte, star_mul', hsc, hss]
    have hnorm_fl :
        Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (lam : ℂ)) *
          (star (Complex.exp (Complex.I * (lam : ℂ))) *
            star (Complex.exp (Complex.I * (φ : ℂ)))) = 1 := by
      calc
        _ = (Complex.exp (Complex.I * (φ : ℂ)) * star (Complex.exp (Complex.I * (φ : ℂ)))) *
              (Complex.exp (Complex.I * (lam : ℂ)) *
                star (Complex.exp (Complex.I * (lam : ℂ)))) := by ring
        _ = 1 * 1 := by rw [hexp_norm φ, hexp_norm lam]
        _ = 1 := one_mul 1
    linear_combination hcs + (Real.sin (θ / 2) : ℂ) ^ 2 * hexp_norm φ +
      (Real.cos (θ / 2) : ℂ) ^ 2 * hnorm_fl

/-- Single-qubit Qiskit `U₃(θ, φ, λ)` gate (`fig:margolus`, `main.tex:990`). -/
noncomputable def u3Gate (θ φ lam : ℝ) : Gate 1 :=
  ⟨u3Matrix θ φ lam, u3Matrix_mem_unitary θ φ lam⟩

/-- Single-qubit `R_y(θ) = U₃(θ, 0, 0)` rotation gate (`fig:margolus`, `main.tex:990`). -/
noncomputable def ryGate (θ : ℝ) : Gate 1 :=
  u3Gate θ 0 0

/-- Matrix entry of `ryGate θ`. -/
theorem ryGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (ryGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      match y 0, x 0 with
      | false, false => (Real.cos (θ / 2) : ℂ)
      | false, true => -(Real.sin (θ / 2) : ℂ)
      | true, false => (Real.sin (θ / 2) : ℂ)
      | true, true => (Real.cos (θ / 2) : ℂ) := by
  change u3Matrix θ 0 0 y x = _
  cases hy : y 0 <;> cases hx : x 0 <;> simp [u3Matrix, hy, hx]

/-- `R_y(α) * R_y(β) = R_y(α + β)`. -/
theorem ryGate_mul (α β : ℝ) : ryGate α * ryGate β = ryGate (α + β) := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool]
  have hhalf : (α + β) / 2 = α / 2 + β / 2 := by ring
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp only [ryGate_apply, hy, hx, hhalf, Real.cos_add, Real.sin_add] <;> push_cast <;> ring

/-- `R_y(0) = 1`. -/
theorem ryGate_zero : ryGate 0 = 1 := by
  apply Subtype.ext
  ext y x
  have heq : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  rw [ryGate_apply, Submonoid.coe_one, Matrix.one_apply, if_congr heq rfl rfl]
  cases hy : y 0 <;> cases hx : x 0 <;> simp

private theorem gate_not_apply_bit (y x : Fin 1 → Bool) :
    (Gate.not : Matrix _ _ ℂ) y x = if y 0 = !x 0 then 1 else 0 := by
  rw [Gate.not_apply]
  have hiff : (y = fun _ ↦ !x 0) ↔ y 0 = !x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  exact if_congr hiff rfl rfl

/-- `R_y(θ) * X * R_y(θ) = X` for every angle `θ`. -/
theorem ryGate_mul_not_mul_ryGate (θ : ℝ) : ryGate θ * Gate.not * ryGate θ = Gate.not := by
  have hcs : ((Real.cos (θ / 2) : ℂ)) ^ 2 + ((Real.sin (θ / 2) : ℂ)) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool]
  simp only [Matrix.mul_apply, sum_fin1_bool, gate_not_apply_bit, ryGate_apply]
  cases hy : y 0 <;> cases hx : x 0
  · simp only [Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    linear_combination hcs
  · simp only [Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    linear_combination hcs
  · simp only [Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    ring

/-- `X * R_y(θ) * X = R_y(-θ)`. -/
theorem not_mul_ryGate_mul_not (θ : ℝ) : Gate.not * ryGate θ * Gate.not = ryGate (-θ) := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool]
  simp only [Matrix.mul_apply, sum_fin1_bool, gate_not_apply_bit, ryGate_apply]
  have hneg : -θ / 2 = -(θ / 2) := by ring
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [hneg, Real.cos_neg, Real.sin_neg]

/-- `X * R_y(π) = Z`. -/
theorem not_mul_ryGate_pi : Gate.not * ryGate Real.pi = Gate.pauliZ := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool]
  simp only [gate_not_apply_bit, ryGate_apply, Gate.pauliZ_apply, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  cases hy : y 0 <;> cases hx : x 0 <;> simp

/-- The two-qubit `SWAP` gate `|a, b⟩ ↦ |b, a⟩`. -/
noncomputable def swapGate : Gate 2 :=
  Gate.ofInvolutive (fun x i ↦ if i = 0 then x 1 else x 0) fun x ↦ by
    funext i; fin_cases i <;> rfl

/-- Matrix entry of `swapGate`. -/
theorem swapGate_apply (y x : Fin 2 → Bool) :
    (swapGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = x 1 ∧ y 1 = x 0 then 1 else 0 := by
  change ((Gate.ofPerm _ : Gate 2) : Matrix _ _ ℂ) y x = _
  rw [Gate.ofPerm_apply]
  have hiff : (y = fun i : Fin 2 ↦ if i = 0 then x 1 else x 0) ↔ y 0 = x 1 ∧ y 1 = x 0 := by
    simp [funext_iff, Fin.forall_fin_two]
  exact if_congr hiff rfl rfl

/-- The two-qubit controlled-`Z` gate `CZ = diag(1, 1, 1, -1)`. -/
noncomputable def czGate : Gate 2 :=
  Gate.controlled Gate.pauliZ

/-- Matrix entry of `czGate`. -/
theorem czGate_apply (y x : Fin 2 → Bool) :
    (czGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 then (-1 : ℂ) else 1) else 0 := by
  rw [czGate, Gate.controlled_apply]
  have heq : (y = x) ↔ y 0 = x 0 ∧ y 1 = x 1 := by
    simp [funext_iff, Fin.forall_fin_two]
  rw [if_congr heq rfl rfl]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;> cases hy1 : y 1 <;> cases hx1 : x 1 <;>
    simp [Gate.pauliZ_apply]

/-- The three-qubit `CCZ` gate `|a, b, c⟩ ↦ (-1)^{a ∧ b ∧ c} |a, b, c⟩`. -/
noncomputable def cczGate : Gate 3 :=
  phaseOracleGate fun x ↦ x 0 && x 1 && x 2

/-- Matrix entry of `cczGate`. -/
theorem cczGate_apply (y x : Fin 3 → Bool) :
    (cczGate : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) else 0 :=
  phaseOracleGate_apply _ y x

/-- The four-qubit `CCCZ` gate `|a, b, c, d⟩ ↦ (-1)^{a ∧ b ∧ c ∧ d} |a, b, c, d⟩`. -/
noncomputable def ccczGate : Gate 4 :=
  phaseOracleGate fun x ↦ x 0 && x 1 && x 2 && x 3

/-- Matrix entry of `ccczGate`. -/
theorem ccczGate_apply (y x : Fin 4 → Bool) :
    (ccczGate : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 && x 2 && x 3 then (-1 : ℂ) else 1) else 0 :=
  phaseOracleGate_apply _ y x

private noncomputable def margolusMatrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  Matrix.of fun y x ↦
    if y 0 = x 0 ∧ y 2 = x 2 then
      if x 0 && x 2 then
        if y 1 = !x 1 then 1 else 0
      else if y 1 = x 1 then
        if x 0 && x 1 then (-1 : ℂ) else 1
      else 0
    else 0

private theorem margolusMatrix_isHermitian : margolusMatrix.IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, margolusMatrix, Matrix.of_apply]
  cases y 0 <;> cases y 1 <;> cases y 2 <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> simp

private theorem margolusMatrix_mul_self : margolusMatrix * margolusMatrix = 1 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply, sum_fin3_bool, if_congr (fin3_fun_eq_iff y x) rfl rfl]
  simp only [margolusMatrix, Matrix.of_apply, Fintype.sum_bool]
  cases y 0 <;> cases y 1 <;> cases y 2 <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> simp

/-- The three-qubit Margolus (relative-phase Toffoli) gate on `(q_0, q_1, q_2)` with target
wire `q_1` (`fig:margolus`, `main.tex:982-992`): applies `I` when `(q_0, q_2) ∈ {(0,0),(0,1)}`,
`Z` when `(q_0, q_2) = (1,0)`, and `X` when `(q_0, q_2) = (1,1)`. -/
noncomputable def margolusGate : Gate 3 :=
  ⟨margolusMatrix, margolusMatrix_isHermitian.mem_unitaryGroup_of_mul_self margolusMatrix_mul_self⟩

/-- Matrix entry of `margolusGate`. -/
theorem margolusGate_apply (y x : Fin 3 → Bool) :
    (margolusGate : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y 0 = x 0 ∧ y 2 = x 2 then
        if x 0 && x 2 then
          if y 1 = !x 1 then 1 else 0
        else if y 1 = x 1 then
          if x 0 && x 1 then (-1 : ℂ) else 1
        else 0
      else 0 := by
  rfl

/-- `margolusGate` is Hermitian and self-inverse (`Margolus² = I`). -/
theorem margolusGate_mul_self : margolusGate * margolusGate = 1 :=
  Subtype.ext margolusMatrix_mul_self

/-- On any basis state with target/ancilla qubit `q_1 = |0⟩`, `margolusGate` acts identically to
the Toffoli gate (`|a, 0, c⟩ ↦ |a, a ∧ c, c⟩`) with zero relative phase. -/
theorem margolusGate_eval_ket_ancilla_zero (a c : Bool) :
    unitaryEquiv margolusGate
        (ket (fun i : Fin 3 ↦ match i with | 0 => a | 1 => false | 2 => c)) =
      ket (fun i : Fin 3 ↦ match i with | 0 => a | 1 => a && c | 2 => c) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  let inp : Fin 3 → Bool := fun i ↦ match i with | 0 => a | 1 => false | 2 => c
  have hterm (z : Fin 3 → Bool) :
      (margolusGate : Matrix _ _ ℂ) y z * (ket inp).ofLp z =
        if z = inp then (margolusGate : Matrix _ _ ℂ) y z else 0 := by
    rw [ket_apply]; split_ifs <;> simp
  change (∑ z : Fin 3 → Bool, (margolusGate : Matrix _ _ ℂ) y z * (ket inp).ofLp z) = _
  simp_rw [hterm]
  rw [Finset.sum_eq_single inp (fun z _ hz ↦ ite_eq_right hz) (fun h ↦ absurd (mem_univ _) h)]
  simp only [↓reduceIte, margolusGate_apply, ket_apply, inp]
  rw [if_congr (fin3_fun_eq_iff y _) rfl rfl]
  cases a <;> cases c <;> cases y 0 <;> cases y 1 <;> cases y 2 <;> simp

/-! ### IBM Q Vigo hardware topology and marginal measurement (`appendix:b`) -/

/-- Coupling graph of the IBM Q Vigo 5-qubit processor (and Valencia, Ourense, Essex;
`fig:figa_zmakiem`, `main.tex:959-966`): the T-tree with edges `{0,1}, {1,2}, {1,3}, {3,4}`. -/
def vigoGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

/-- Explicit edge characterization of `vigoGraph`. -/
theorem vigoGraph_adj_iff (u v : Fin 5) :
    vigoGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by
  rfl

/-- Decidability of adjacency in `vigoGraph`. -/
instance instDecidableRelVigoGraphAdj : DecidableRel vigoGraph.Adj := fun u v ↦
  decidable_of_iff' _ (vigoGraph_adj_iff u v)

/-- The 4-qubit data register `(q_0, q_2, q_3, q_4)` on IBM Q Vigo (`fig:topology`,
`main.tex:944`). -/
def vigoDataEmb : Fin 4 ↪ Fin 5 :=
  ⟨fun i ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 4, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

/-- The ancilla qubit `q_1` on IBM Q Vigo (`fig:topology`, `main.tex:939, 969`). -/
def vigoAncilla : Fin 5 := 1

/-- The ancilla qubit `q_1` does not lie in the 4-qubit search register `vigoDataEmb`. -/
theorem vigoAncilla_not_mem_range : ∀ i : Fin 4, vigoDataEmb i ≠ vigoAncilla := by
  intro i
  fin_cases i <;> decide

/-- A circuit `C` is topology-aware for coupling graph `G` when every gate acts on at most two
qubits and every two-qubit gate acts on an adjacent pair in `G` (`main.tex:959`). -/
def IsTopologyAware {n : ℕ} (G : SimpleGraph (Fin n)) (C : Circuit n) : Prop :=
  ∀ g ∈ C, g.arity ≤ 2 ∧
    ∀ h : g.arity = 2, G.Adj (g.wires ⟨0, by omega⟩) (g.wires ⟨1, by omega⟩)

/-- A circuit `C` is native-CNOT topology-aware for coupling graph `G` when every gate has arity
at most `2` and every two-qubit gate is literally `Gate.cnot` placed on an edge of `G`
(`main.tex:959`). -/
def IsNativeCnotTopologyAware {n : ℕ} (G : SimpleGraph (Fin n)) (C : Circuit n) : Prop :=
  ∀ g ∈ C, g.arity ≤ 2 ∧
    ∀ h : g.arity = 2,
      (h ▸ g.gate) = Gate.cnot ∧ G.Adj (g.wires ⟨0, by omega⟩) (g.wires ⟨1, by omega⟩)

/-- Native-CNOT topology-awareness implies general topology-awareness. -/
theorem IsNativeCnotTopologyAware.isTopologyAware {n : ℕ} {G : SimpleGraph (Fin n)}
    {C : Circuit n} (hC : IsNativeCnotTopologyAware G C) : IsTopologyAware G C :=
  fun g hg ↦ ⟨(hC g hg).1, fun h2 ↦ ((hC g hg).2 h2).2⟩

/-- Native-CNOT topology-awareness implies `Cslib.Circuits.Frontier.TwoLocal`. -/
theorem IsNativeCnotTopologyAware.twoLocal {n : ℕ} {G : SimpleGraph (Fin n)}
    {C : Circuit n} (hC : IsNativeCnotTopologyAware G C) : TwoLocal C :=
  fun g hg ↦ (hC g hg).1

/-- Native-CNOT topology-awareness implies `Cslib.Circuits.Frontier.AllBondRankTwo`. -/
theorem IsNativeCnotTopologyAware.allBondRankTwo {n : ℕ} {G : SimpleGraph (Fin n)}
    {C : Circuit n} (hC : IsNativeCnotTopologyAware G C) : AllBondRankTwo C := by
  intro g hg
  refine ⟨(hC g hg).1, fun h2 ↦ ?_⟩
  rw [((hC g hg).2 h2).1]
  exact cnot_hasBondRankTwo

/-- Appending two native-CNOT topology-aware circuits preserves the property. -/
theorem IsNativeCnotTopologyAware.append {n : ℕ} {G : SimpleGraph (Fin n)}
    {C D : Circuit n} (hC : IsNativeCnotTopologyAware G C)
    (hD : IsNativeCnotTopologyAware G D) : IsNativeCnotTopologyAware G (C ++ D) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hC g h
  · exact hD g h

/-- Adding a 1-qubit gate preserves native-CNOT topology-awareness. -/
theorem IsNativeCnotTopologyAware.cons_placed1 {n : ℕ} {G : SimpleGraph (Fin n)}
    (U : Gate 1) (i : Fin n) {C : Circuit n} (hC : IsNativeCnotTopologyAware G C) :
    IsNativeCnotTopologyAware G (placed1 U i :: C) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | h
  · exact ⟨by simp [placed1], fun h2 ↦ by cases h2⟩
  · exact hC g h

/-- Adding a `CNOT` on an edge of `G` preserves native-CNOT topology-awareness. -/
theorem IsNativeCnotTopologyAware.cons_cnot {n : ℕ} {G : SimpleGraph (Fin n)}
    (i j : Fin n) (hne : i ≠ j) (hadj : G.Adj i j) {C : Circuit n}
    (hC : IsNativeCnotTopologyAware G C) :
    IsNativeCnotTopologyAware G (placed2 Gate.cnot i j hne :: C) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | h
  · exact ⟨by simp [placed2], fun _ ↦ ⟨rfl, hadj⟩⟩
  · exact hC g h

/-- Empty circuit is native-CNOT topology-aware. -/
theorem isNativeCnotTopologyAware_nil {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsNativeCnotTopologyAware G ([] : Circuit n) :=
  fun _ h ↦ absurd h List.not_mem_nil

/-- Every single-qubit circuit is native-CNOT topology-aware for every coupling graph `G`. -/
theorem isNativeCnotTopologyAware_of_arity_le_one {n : ℕ} (G : SimpleGraph (Fin n))
    {C : Circuit n} (hC : ∀ g ∈ C, g.arity ≤ 1) : IsNativeCnotTopologyAware G C := by
  intro g hg
  have h1 := hC g hg
  exact ⟨by omega, fun h2 ↦ by omega⟩

/-- Lifting a native-`CNOT` topology-aware circuit along a graph homomorphism preserves
native-`CNOT` topology-awareness. -/
theorem IsNativeCnotTopologyAware.mapWires {m n : ℕ} {G : SimpleGraph (Fin m)}
    {H : SimpleGraph (Fin n)} (e : Fin m ↪ Fin n)
    (he : ∀ u v, G.Adj u v → H.Adj (e u) (e v))
    {C : Circuit m} (hC : IsNativeCnotTopologyAware G C) :
    IsNativeCnotTopologyAware H (Circuit.mapWires e C) := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
  obtain ⟨har, hcnot⟩ := hC g₀ hg₀
  refine ⟨har, fun h2 ↦ ?_⟩
  obtain ⟨hg_eq, hadj⟩ := hcnot h2
  exact ⟨hg_eq, he _ _ hadj⟩

/-- Every gate in `hadamardLayer n` has arity at most `1`. -/
theorem hadamardLayer_arity_le_one (n : ℕ) : ∀ g ∈ hadamardLayer n, g.arity ≤ 1 := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
  simp [placed1]

/-- `hadamardLayer n` is native-`CNOT` topology-aware for every coupling graph `G`. -/
theorem hadamardLayer_topologyAware {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsNativeCnotTopologyAware G (hadamardLayer n) :=
  isNativeCnotTopologyAware_of_arity_le_one G (hadamardLayer_arity_le_one n)

/-- Wire indices of `vigoDataEmb`. -/
theorem vigoDataEmb_zero : vigoDataEmb 0 = 0 := by rfl

/-- Wire index `1` of `vigoDataEmb` is `2`. -/
theorem vigoDataEmb_one : vigoDataEmb 1 = 2 := by rfl

/-- Wire index `2` of `vigoDataEmb` is `3`. -/
theorem vigoDataEmb_two : vigoDataEmb 2 = 3 := by rfl

/-- Wire index `3` of `vigoDataEmb` is `4`. -/
theorem vigoDataEmb_three : vigoDataEmb 3 = 4 := by rfl

/-- `vigoAncilla` is wire `1`. -/
theorem vigoAncilla_eq : vigoAncilla = 1 := by rfl

/-- Embedding a 5-qubit basis string from `(data : Fin 4 → Bool)` and `(anc : Bool)`. -/
def vigoStateBits (x : Fin 4 → Bool) (a : Bool) : Fin 5 → Bool
  | ⟨0, _⟩ => x 0
  | ⟨1, _⟩ => a
  | ⟨2, _⟩ => x 1
  | ⟨3, _⟩ => x 2
  | ⟨4, _⟩ => x 3

/-- Coordinate `0` of `vigoStateBits x a` is `x 0`. -/
theorem vigoStateBits_zero (x : Fin 4 → Bool) (a : Bool) : vigoStateBits x a 0 = x 0 := by rfl

/-- Coordinate `1` of `vigoStateBits x a` is `a`. -/
theorem vigoStateBits_one (x : Fin 4 → Bool) (a : Bool) : vigoStateBits x a 1 = a := by rfl

/-- Coordinate `2` of `vigoStateBits x a` is `x 1`. -/
theorem vigoStateBits_two (x : Fin 4 → Bool) (a : Bool) : vigoStateBits x a 2 = x 1 := by rfl

/-- Coordinate `3` of `vigoStateBits x a` is `x 2`. -/
theorem vigoStateBits_three (x : Fin 4 → Bool) (a : Bool) : vigoStateBits x a 3 = x 2 := by rfl

/-- Coordinate `4` of `vigoStateBits x a` is `x 3`. -/
theorem vigoStateBits_four (x : Fin 4 → Bool) (a : Bool) : vigoStateBits x a 4 = x 3 := by rfl

/-- Restriction of `vigoStateBits x a` to `vigoDataEmb` recovers `x`. -/
theorem vigoStateBits_comp_vigoDataEmb (x : Fin 4 → Bool) (a : Bool) :
    vigoStateBits x a ∘ vigoDataEmb = x := by
  funext i
  fin_cases i <;> rfl

/-- Ancilla bit of `vigoStateBits x a` is `a`. -/
theorem vigoStateBits_vigoAncilla (x : Fin 4 → Bool) (a : Bool) :
    vigoStateBits x a vigoAncilla = a := by
  rfl

/-- Every 5-qubit bitstring equals `vigoStateBits (y ∘ vigoDataEmb) (y vigoAncilla)`. -/
theorem vigoStateBits_eta (y : Fin 5 → Bool) :
    vigoStateBits (y ∘ vigoDataEmb) (y vigoAncilla) = y := by
  funext i
  fin_cases i <;> rfl

/-- Marginal computational-basis measurement probability of observing `x : Fin m → Bool` on the
subregister `e : Fin m ↪ Fin n`. -/
noncomputable def marginalProb {n m : ℕ} (e : Fin m ↪ Fin n) (ψ : Qubits n)
    (x : Fin m → Bool) : ℝ :=
  measureProb ψ (Finset.univ.filter fun y ↦ y ∘ e = x)

/-- Marginal probability on IBM Q Vigo's 4 search qubits equals the sum of squared amplitudes
over both ancilla values `false` and `true`. -/
theorem marginalProb_vigoDataEmb (ψ : Qubits 5) (x : Fin 4 → Bool) :
    marginalProb vigoDataEmb ψ x =
      ‖ψ.ofLp (vigoStateBits x false)‖ ^ 2 + ‖ψ.ofLp (vigoStateBits x true)‖ ^ 2 := by
  rw [marginalProb, measureProb]
  have hset :
      (Finset.univ.filter fun y : Fin 5 → Bool ↦ y ∘ vigoDataEmb = x) =
        {vigoStateBits x false, vigoStateBits x true} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      cases hy1 : y vigoAncilla
      · left; rw [← vigoStateBits_eta y, h, hy1]
      · right; rw [← vigoStateBits_eta y, h, hy1]
    · rintro (rfl | rfl) <;> exact vigoStateBits_comp_vigoDataEmb x _
  have hne : vigoStateBits x false ≠ vigoStateBits x true := by
    intro h
    have := congrFun h vigoAncilla
    simp [vigoStateBits_vigoAncilla] at this
  rw [hset, Finset.sum_pair hne]

/-- Global phase `-1` preserves marginal measurement probabilities. -/
theorem marginalProb_smul_neg_one {n m : ℕ} (e : Fin m ↪ Fin n) (ψ : Qubits n)
    (x : Fin m → Bool) :
    marginalProb e ((-1 : ℂ) • ψ) x = marginalProb e ψ x := by
  simp only [marginalProb, measureProb, PiLp.smul_apply, smul_eq_mul, norm_mul, norm_neg,
    norm_one, one_mul]

/-- Hardware efficiency ratio `R = p_exp / p_theo` (`main.tex:780`). -/
noncomputable def efficiencyRatio (pExp pTheo : ℝ) : ℝ :=
  pExp / pTheo

/-- Classical uniform random guess success probability `1 / 2^n` (`1 / 16 = 6.25%` for `n = 4`,
`main.tex:169`). -/
noncomputable def classicalRandomProb (n : ℕ) : ℝ :=
  (1 : ℝ) / (2 ^ n : ℕ)

/-- For `16` elements (`n = 4`), classical random search succeeds with probability `1 / 16 = 6.25%`
(`main.tex:169`). -/
theorem classicalRandomProb_four : classicalRandomProb 4 = 1 / 16 := by
  norm_num [classicalRandomProb]

end Papers.arxiv_2007_06539
