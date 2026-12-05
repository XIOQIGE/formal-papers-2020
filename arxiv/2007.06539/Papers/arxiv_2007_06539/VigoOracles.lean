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

public import Papers.arxiv_2007_06539.Diffusors

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# IBM Q Vigo 4-Qubit Oracles and Partial Uncompute (`arXiv:2007.06539`, §3 & Appendix B)

This module constructs and verifies the hardware-topology-aware 5-qubit phase oracle circuits on
IBM Q Vigo (`vigoGraph`, `fig:figa_zmakiem`, edges `{0,1}, {1,2}, {1,3}, {3,4}`, search register
`(q_0, q_2, q_3, q_4)`, ancilla `q_1`):

- `ccczWithAncillaCircuit` (`14` `CNOT`s): ancilla-assisted `CCCZ` via Margolus + simplified `CCZ`
  + Margolus.
- `oracleWithAncillaCircuit z` (`14` `CNOT`s, oracle-independent): full uncomputed 4-qubit oracle
  (`fig:moracle` B, `fig:topology`).
- `oraclePartialCircuit z` (`11` `CNOT`s) and `oracleSecondCallUncomputeCircuit z` (`11` `CNOT`s):
  partial-uncompute oracles (`fig:moracle` C, `main.tex:730, 815`).
- `partialUncompute_marginal_eq_full`: proves exact marginal measurement equivalence between
  uncomputed and partially uncomputed oracles before any `(q_3, q_4)` gate (`11 < 14`).
- `twoCall_partialUncompute_cnot_savings`: proves `6`-`CNOT` reduction (`22` vs. `28`) across
  two oracle calls while restoring `q_1 = |0⟩`.
-/

public section

namespace Papers.arxiv_2007_06539

open Matrix Finset Cslib.Quantum Cslib.Circuits.Frontier

/-! ### 1. IBM Q Vigo wire embeddings and graph homomorphisms -/

/-- Embedding of `(q_0, q_1, q_2)` into `Fin 5` for the Margolus gate and separated diffusor. -/
def vigoMargolusEmb : Fin 3 ↪ Fin 5 :=
  wire3 0 1 2 (by decide) (by decide) (by decide)

/-- Coordinate `0` of `vigoMargolusEmb` is `0`. -/
theorem vigoMargolusEmb_zero : vigoMargolusEmb 0 = 0 :=
  wire3_zero (0 : Fin 5) 1 2 (by decide) (by decide) (by decide)

/-- Coordinate `1` of `vigoMargolusEmb` is `1`. -/
theorem vigoMargolusEmb_one : vigoMargolusEmb 1 = 1 :=
  wire3_one (0 : Fin 5) 1 2 (by decide) (by decide) (by decide)

/-- Coordinate `2` of `vigoMargolusEmb` is `2`. -/
theorem vigoMargolusEmb_two : vigoMargolusEmb 2 = 2 :=
  wire3_two (0 : Fin 5) 1 2 (by decide) (by decide) (by decide)

/-- Embedding of `(q_1, q_3, q_4)` into `Fin 5` for the simplified line-topology `CCZ` gate. -/
def vigoCczEmb : Fin 3 ↪ Fin 5 :=
  wire3 1 3 4 (by decide) (by decide) (by decide)

/-- Coordinate `0` of `vigoCczEmb` is `1`. -/
theorem vigoCczEmb_zero : vigoCczEmb 0 = 1 :=
  wire3_zero (1 : Fin 5) 3 4 (by decide) (by decide) (by decide)

/-- Coordinate `1` of `vigoCczEmb` is `3`. -/
theorem vigoCczEmb_one : vigoCczEmb 1 = 3 :=
  wire3_one (1 : Fin 5) 3 4 (by decide) (by decide) (by decide)

/-- Coordinate `2` of `vigoCczEmb` is `4`. -/
theorem vigoCczEmb_two : vigoCczEmb 2 = 4 :=
  wire3_two (1 : Fin 5) 3 4 (by decide) (by decide) (by decide)

/-- Embedding of adjacent qubits `(q_3, q_4)` into `Fin 5` for the `1`-`CNOT` diffusor. -/
def vigoAdjDiffEmb : Fin 2 ↪ Fin 5 :=
  wire2 3 4 (by decide)

/-- Coordinate `0` of `vigoAdjDiffEmb` is `3`. -/
theorem vigoAdjDiffEmb_zero : vigoAdjDiffEmb 0 = 3 :=
  wire2_zero (3 : Fin 5) 4 (by decide)

/-- Coordinate `1` of `vigoAdjDiffEmb` is `4`. -/
theorem vigoAdjDiffEmb_one : vigoAdjDiffEmb 1 = 4 :=
  wire2_one (3 : Fin 5) 4 (by decide)

/-- Embedding of the 4-qubit line `(q_0, q_1, q_3, q_4)` into `Fin 5` for the `10`-`CNOT`
3-qubit diffusor. -/
def vigoDiff3Emb : Fin 4 ↪ Fin 5 :=
  ⟨fun i ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 4, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

/-- Coordinate `0` of `vigoDiff3Emb` is `0`. -/
theorem vigoDiff3Emb_zero : vigoDiff3Emb 0 = 0 := by rfl

/-- Coordinate `1` of `vigoDiff3Emb` is `1`. -/
theorem vigoDiff3Emb_one : vigoDiff3Emb 1 = 1 := by rfl

/-- Coordinate `2` of `vigoDiff3Emb` is `3`. -/
theorem vigoDiff3Emb_two : vigoDiff3Emb 2 = 3 := by rfl

/-- Coordinate `3` of `vigoDiff3Emb` is `4`. -/
theorem vigoDiff3Emb_three : vigoDiff3Emb 3 = 4 := by rfl

/-- `vigoMargolusEmb` embeds `lineGraph3` into `vigoGraph`. -/
theorem vigoMargolus_hom :
    ∀ u v, lineGraph3.Adj u v → vigoGraph.Adj (vigoMargolusEmb u) (vigoMargolusEmb v) := by
  intro u v huv
  fin_cases u <;> fin_cases v <;>
    simp_all [lineGraph3_adj_iff, vigoGraph_adj_iff, vigoMargolusEmb_zero, vigoMargolusEmb_one,
      vigoMargolusEmb_two]

/-- `vigoCczEmb` embeds `lineGraph3` into `vigoGraph`. -/
theorem vigoCcz_hom :
    ∀ u v, lineGraph3.Adj u v → vigoGraph.Adj (vigoCczEmb u) (vigoCczEmb v) := by
  intro u v huv
  fin_cases u <;> fin_cases v <;>
    simp_all [lineGraph3_adj_iff, vigoGraph_adj_iff, vigoCczEmb_zero, vigoCczEmb_one,
      vigoCczEmb_two]

/-- `vigoAdjDiffEmb` embeds `edgeGraph2` into `vigoGraph`. -/
theorem vigoAdjDiff_hom :
    ∀ u v, edgeGraph2.Adj u v → vigoGraph.Adj (vigoAdjDiffEmb u) (vigoAdjDiffEmb v) := by
  intro u v huv
  fin_cases u <;> fin_cases v <;>
    simp_all [edgeGraph2_adj_iff, vigoGraph_adj_iff, vigoAdjDiffEmb_zero, vigoAdjDiffEmb_one]

/-- `vigoDiff3Emb` embeds `lineGraph4` into `vigoGraph`. -/
theorem vigoDiff3_hom :
    ∀ u v, lineGraph4.Adj u v → vigoGraph.Adj (vigoDiff3Emb u) (vigoDiff3Emb v) := by
  intro u v huv
  fin_cases u <;> fin_cases v <;>
    simp_all [lineGraph4_adj_iff, vigoGraph_adj_iff, vigoDiff3Emb_zero, vigoDiff3Emb_one,
      vigoDiff3Emb_two, vigoDiff3Emb_three]

/-- Any single-qubit circuit mapped onto `vigoDataEmb` is native-`CNOT` topology-aware. -/
theorem mapWires_data_1q_topologyAware {C : Circuit 4} (hC : ∀ g ∈ C, g.arity ≤ 1) :
    IsNativeCnotTopologyAware vigoGraph (Circuit.mapWires vigoDataEmb C) := by
  refine isNativeCnotTopologyAware_of_arity_le_one vigoGraph fun g hg ↦ ?_
  rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
  exact hC g₀ hg₀

/-! ### 2. Ancilla-entangled state lifting on IBM Q Vigo -/

/-- Lift a 4-qubit data state `φ` onto IBM Q Vigo `(q_0, q_2, q_3, q_4)` with ancilla `q_1`
entangled to the Boolean predicate `anc : (Fin 4 → Bool) → Bool`:
`∑_x φ(x) |vigoStateBits x (anc x)⟩`. -/
noncomputable def liftVigoAnc (anc : (Fin 4 → Bool) → Bool) (φ : Qubits 4) : Qubits 5 :=
  WithLp.toLp 2 fun y ↦
    if y vigoAncilla = anc (y ∘ vigoDataEmb) then φ.ofLp (y ∘ vigoDataEmb) else 0

/-- Lift a 4-qubit data state `φ` onto IBM Q Vigo with ancilla `q_1` initialized in `|0⟩`. -/
noncomputable def liftVigoZero (φ : Qubits 4) : Qubits 5 :=
  liftVigoAnc (fun _ ↦ false) φ

/-- Partial-uncompute ancilla predicate `(x 0 == z 0) && (x 1 == z 1)` stored on `q_1` after the
first Margolus gate of an oracle for marked element `z`. -/
def ancPrefix (z x : Fin 4 → Bool) : Bool :=
  (x 0 == z 0) && (x 1 == z 1)

/-- Coordinate value of `liftVigoAnc anc φ`. -/
theorem liftVigoAnc_apply (anc : (Fin 4 → Bool) → Bool) (φ : Qubits 4) (y : Fin 5 → Bool) :
    (liftVigoAnc anc φ).ofLp y =
      if y vigoAncilla = anc (y ∘ vigoDataEmb) then φ.ofLp (y ∘ vigoDataEmb) else 0 := by
  rfl

/-- `liftVigoZero φ` equals `liftVigoAnc (fun _ ↦ false) φ`. -/
theorem liftVigoZero_eq (φ : Qubits 4) : liftVigoZero φ = liftVigoAnc (fun _ ↦ false) φ := by
  rfl

/-- Coordinate value of `liftVigoZero φ`. -/
theorem liftVigoZero_apply (φ : Qubits 4) (y : Fin 5 → Bool) :
    (liftVigoZero φ).ofLp y =
      if y vigoAncilla = false then φ.ofLp (y ∘ vigoDataEmb) else 0 := by
  rfl

/-- `ancPrefix z x` depends only on the first two data bits `(x 0, x 1)`. -/
theorem ancPrefix_eq_of_eq (z x x' : Fin 4 → Bool) (h0 : x 0 = x' 0) (h1 : x 1 = x' 1) :
    ancPrefix z x = ancPrefix z x' := by
  simp [ancPrefix, h0, h1]

/-- `liftVigoAnc` expands as a finite sum of basis vectors `|vigoStateBits x (anc x)⟩`. -/
theorem liftVigoAnc_eq_sum (anc : (Fin 4 → Bool) → Bool) (φ : Qubits 4) :
    liftVigoAnc anc φ = ∑ x : Fin 4 → Bool, φ.ofLp x • ket (vigoStateBits x (anc x)) := by
  have hsum (s : Finset (Fin 4 → Bool)) (y : Fin 5 → Bool) :
      (∑ x ∈ s, φ.ofLp x • ket (vigoStateBits x (anc x))).ofLp y =
        ∑ x ∈ s, (φ.ofLp x • ket (vigoStateBits x (anc x))).ofLp y := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  ext y
  rw [liftVigoAnc_apply, hsum]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  have heq (x : Fin 4 → Bool) :
      (y = vigoStateBits x (anc x)) ↔ (x = y ∘ vigoDataEmb ∧ y vigoAncilla = anc x) := by
    constructor
    · rintro rfl
      exact ⟨(vigoStateBits_comp_vigoDataEmb x (anc x)).symm, vigoStateBits_vigoAncilla x (anc x)⟩
    · rintro ⟨rfl, ha⟩
      rw [← ha]
      exact (vigoStateBits_eta y).symm
  simp_rw [heq]
  rw [Finset.sum_eq_single (y ∘ vigoDataEmb)
    (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (mem_univ _) h)]
  simp only [true_and]
  split_ifs <;> simp

/-- Marginal measurement probability on IBM Q Vigo's 4 search qubits is completely independent of
any classical ancilla predicate `anc` entangled onto `q_1`. -/
theorem marginalProb_vigoDataEmb_liftVigoAnc (anc : (Fin 4 → Bool) → Bool) (φ : Qubits 4)
    (x : Fin 4 → Bool) :
    marginalProb vigoDataEmb (liftVigoAnc anc φ) x = ‖φ.ofLp x‖ ^ 2 := by
  rw [marginalProb_vigoDataEmb, liftVigoAnc_apply, liftVigoAnc_apply,
    vigoStateBits_vigoAncilla, vigoStateBits_vigoAncilla,
    vigoStateBits_comp_vigoDataEmb, vigoStateBits_comp_vigoDataEmb]
  cases anc x <;> simp

/-- The 5-qubit computational basis state `|00000⟩` is `liftVigoZero (ket 0)`. -/
theorem ket_zero_eq_liftVigoZero :
    (ket (fun _ : Fin 5 ↦ false)) = liftVigoZero (ket (fun _ : Fin 4 ↦ false)) := by
  ext y
  rw [liftVigoZero_apply, ket_apply, ket_apply]
  have hiff :
      (y = fun _ : Fin 5 ↦ false) ↔
        (y vigoAncilla = false ∧ y ∘ vigoDataEmb = fun _ : Fin 4 ↦ false) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨ha, hd⟩
      funext i
      fin_cases i
      · simpa [vigoDataEmb_zero] using congrFun hd 0
      · simpa [vigoAncilla_eq] using ha
      · simpa [vigoDataEmb_one] using congrFun hd 1
      · simpa [vigoDataEmb_two] using congrFun hd 2
      · simpa [vigoDataEmb_three] using congrFun hd 3
  by_cases ha : y vigoAncilla = false
  · by_cases hd : y ∘ vigoDataEmb = fun _ : Fin 4 ↦ false
    · rw [ite_eq_left ha, ite_eq_left hd, ite_eq_left (hiff.mpr ⟨ha, hd⟩)]
    · have hy : y ≠ fun _ : Fin 5 ↦ false := fun h ↦ hd (hiff.mp h).2
      rw [ite_eq_left ha, ite_eq_right hd, ite_eq_right hy]
  · have hy : y ≠ fun _ : Fin 5 ↦ false := fun h ↦ ha (hiff.mp h).1
    rw [ite_eq_right ha, ite_eq_right hy]

/-- Any 4-qubit gate placed on `vigoDataEmb` acts directly inside `liftVigoZero`. -/
theorem eval_place_vigoDataEmb_liftVigoZero (U : Gate 4) (φ : Qubits 4) :
    unitaryEquiv (place vigoDataEmb U) (liftVigoZero φ) = liftVigoZero (unitaryEquiv U φ) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, liftVigoZero_apply, unitaryEquiv_apply, mulVec,
    dotProduct]
  have hterm (z : Fin 5 → Bool) :
      (place vigoDataEmb U : Matrix _ _ ℂ) y z * (liftVigoZero φ).ofLp z =
        if z vigoAncilla = false ∧ y vigoAncilla = false then
          (U : Matrix _ _ ℂ) (y ∘ vigoDataEmb) (z ∘ vigoDataEmb) * φ.ofLp (z ∘ vigoDataEmb)
        else 0 := by
    rw [place_apply, liftVigoZero_apply]
    have hoff : (∀ j : Fin 5, (¬ ∃ i, vigoDataEmb i = j) → y j = z j) ↔
        y vigoAncilla = z vigoAncilla := by
      constructor
      · intro h
        exact h vigoAncilla fun ⟨i, hi⟩ ↦ vigoAncilla_not_mem_range i hi
      · intro h j hj
        fin_cases j
        · exact absurd ⟨0, vigoDataEmb_zero⟩ hj
        · simpa [vigoAncilla_eq] using h
        · exact absurd ⟨1, vigoDataEmb_one⟩ hj
        · exact absurd ⟨2, vigoDataEmb_two⟩ hj
        · exact absurd ⟨3, vigoDataEmb_three⟩ hj
    rw [if_congr hoff rfl rfl]
    cases hy : y vigoAncilla <;> cases hz : z vigoAncilla <;> simp
  change (∑ z : Fin 5 → Bool, _) = _
  simp_rw [hterm]
  by_cases hy : y vigoAncilla = false
  · rw [ite_eq_left hy]
    simp only [hy, and_true]
    let eqv : (Fin 5 → Bool) ≃ (Fin 4 → Bool) × Bool :=
      { toFun := fun z ↦ (z ∘ vigoDataEmb, z vigoAncilla)
        invFun := fun p ↦ vigoStateBits p.1 p.2
        left_inv := fun z ↦ vigoStateBits_eta z
        right_inv := fun p ↦ Prod.ext (vigoStateBits_comp_vigoDataEmb p.1 p.2)
          (vigoStateBits_vigoAncilla p.1 p.2) }
    rw [Fintype.sum_equiv eqv
      (fun z ↦ if z vigoAncilla = false then
        (U : Matrix _ _ ℂ) (y ∘ vigoDataEmb) (z ∘ vigoDataEmb) * φ.ofLp (z ∘ vigoDataEmb) else 0)
      (fun p ↦ if p.2 = false then (U : Matrix _ _ ℂ) (y ∘ vigoDataEmb) p.1 * φ.ofLp p.1 else 0)
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_bool]
    simp
  · rw [ite_eq_right hy]
    simp [hy]

/-- Any 2-qubit gate on `(q_3, q_4)` acts directly on data wires `(2, 3)` inside `liftVigoAnc`
whenever `anc` depends only on the first two data bits `(x 0, x 1)`. -/
theorem eval_place_vigoAdjDiff_liftVigoAnc (anc : (Fin 4 → Bool) → Bool)
    (hanc : ∀ x x' : Fin 4 → Bool, x 0 = x' 0 → x 1 = x' 1 → anc x = anc x')
    (U : Gate 2) (φ : Qubits 4) :
    unitaryEquiv (place vigoAdjDiffEmb U) (liftVigoAnc anc φ) =
      liftVigoAnc anc (unitaryEquiv (place (wire2 (2 : Fin 4) 3 (by decide)) U) φ) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, liftVigoAnc_apply, unitaryEquiv_apply, mulVec,
    dotProduct]
  have hoff5 (z : Fin 5 → Bool) :
      (∀ j : Fin 5, (¬ ∃ i, vigoAdjDiffEmb i = j) → y j = z j) ↔
        (y 0 = z 0 ∧ y 1 = z 1 ∧ y 2 = z 2) := by
    constructor
    · intro h
      refine ⟨h 0 fun ⟨i, hi⟩ ↦ by
          fin_cases i <;> simp [vigoAdjDiffEmb_zero, vigoAdjDiffEmb_one] at hi,
        h 1 fun ⟨i, hi⟩ ↦ by
          fin_cases i <;> simp [vigoAdjDiffEmb_zero, vigoAdjDiffEmb_one] at hi,
        h 2 fun ⟨i, hi⟩ ↦ by
          fin_cases i <;> simp [vigoAdjDiffEmb_zero, vigoAdjDiffEmb_one] at hi⟩
    · rintro ⟨h0, h1, h2⟩ j hj
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · exact absurd ⟨0, vigoAdjDiffEmb_zero⟩ hj
      · exact absurd ⟨1, vigoAdjDiffEmb_one⟩ hj
  have hoff4 (x : Fin 4 → Bool) :
      (∀ j : Fin 4, (¬ ∃ i, wire2 (2 : Fin 4) 3 (by decide) i = j) → (y ∘ vigoDataEmb) j = x j) ↔
        (y 0 = x 0 ∧ y 2 = x 1) := by
    constructor
    · intro h
      have h0 : y 0 = x 0 := by
        simpa [vigoDataEmb_zero] using
          h 0 fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [wire2_zero, wire2_one] at hi
      have h2 : y 2 = x 1 := by
        simpa [vigoDataEmb_one] using
          h 1 fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [wire2_zero, wire2_one] at hi
      exact ⟨h0, h2⟩
    · rintro ⟨h0, h2⟩ j hj
      fin_cases j
      · simpa [vigoDataEmb_zero] using h0
      · simpa [vigoDataEmb_one] using h2
      · exact absurd ⟨0, wire2_zero (2 : Fin 4) 3 (by decide)⟩ hj
      · exact absurd ⟨1, wire2_one (2 : Fin 4) 3 (by decide)⟩ hj
  let eqv : (Fin 5 → Bool) ≃ (Fin 4 → Bool) × Bool :=
    { toFun := fun z ↦ (z ∘ vigoDataEmb, z vigoAncilla)
      invFun := fun p ↦ vigoStateBits p.1 p.2
      left_inv := fun z ↦ vigoStateBits_eta z
      right_inv := fun p ↦ Prod.ext (vigoStateBits_comp_vigoDataEmb p.1 p.2)
        (vigoStateBits_vigoAncilla p.1 p.2) }
  change (∑ z : Fin 5 → Bool, (place vigoAdjDiffEmb U : Matrix _ _ ℂ) y z *
    (liftVigoAnc anc φ).ofLp z) = _
  rw [Fintype.sum_equiv eqv
    (fun z ↦ (place vigoAdjDiffEmb U : Matrix _ _ ℂ) y z * (liftVigoAnc anc φ).ofLp z)
    (fun p ↦ (place vigoAdjDiffEmb U : Matrix _ _ ℂ) y (vigoStateBits p.1 p.2) *
      (liftVigoAnc anc φ).ofLp (vigoStateBits p.1 p.2))
    (fun z ↦ by dsimp only [eqv, Equiv.coe_fn_mk]; rw [vigoStateBits_eta]), Fintype.sum_prod_type]
  by_cases hy : y vigoAncilla = anc (y ∘ vigoDataEmb)
  · rw [ite_eq_left hy]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_bool, place_apply, place_apply, place_apply, liftVigoAnc_apply,
      liftVigoAnc_apply, vigoStateBits_vigoAncilla, vigoStateBits_vigoAncilla,
      vigoStateBits_comp_vigoDataEmb, vigoStateBits_comp_vigoDataEmb,
      if_congr (hoff5 _) rfl rfl, if_congr (hoff5 _) rfl rfl, if_congr (hoff4 _) rfl rfl]
    have hcomp_y : y ∘ vigoAdjDiffEmb = (y ∘ vigoDataEmb) ∘ wire2 (2 : Fin 4) 3 (by decide) := by
      funext i; fin_cases i <;>
        simp [vigoAdjDiffEmb_zero, vigoAdjDiffEmb_one, wire2_zero, wire2_one,
          vigoDataEmb_two, vigoDataEmb_three]
    have hcomp_x (a : Bool) :
        vigoStateBits x a ∘ vigoAdjDiffEmb = x ∘ wire2 (2 : Fin 4) 3 (by decide) := by
      funext i; fin_cases i <;>
        simp [vigoAdjDiffEmb_zero, vigoAdjDiffEmb_one, wire2_zero, wire2_one,
          vigoStateBits_three, vigoStateBits_four]
    rw [hcomp_y, hcomp_x true, hcomp_x false]
    simp only [vigoStateBits_zero, vigoStateBits_one, vigoStateBits_two]
    by_cases h02 : y 0 = x 0 ∧ y 2 = x 1
    · have hanc_eq : anc x = anc (y ∘ vigoDataEmb) := by
        refine (hanc (y ∘ vigoDataEmb) x ?_ ?_).symm
        · simpa [vigoDataEmb_zero] using h02.1
        · simpa [vigoDataEmb_one] using h02.2
      have hy1 : y 1 = anc x := by simpa [vigoAncilla_eq, hanc_eq] using hy
      cases hax : anc x <;> simp [h02, hy1, hax]
    · have h02' : ¬ (y 0 = x 0 ∧ y 1 = true ∧ y 2 = x 1) := fun h ↦ h02 ⟨h.1, h.2.2⟩
      have h02'' : ¬ (y 0 = x 0 ∧ y 1 = false ∧ y 2 = x 1) := fun h ↦ h02 ⟨h.1, h.2.2⟩
      simp [h02, h02', h02'']
  · rw [ite_eq_right hy]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Fintype.sum_bool, place_apply, place_apply, liftVigoAnc_apply, liftVigoAnc_apply,
      vigoStateBits_vigoAncilla, vigoStateBits_vigoAncilla,
      vigoStateBits_comp_vigoDataEmb, vigoStateBits_comp_vigoDataEmb,
      if_congr (hoff5 _) rfl rfl, if_congr (hoff5 _) rfl rfl]
    simp only [vigoStateBits_zero, vigoStateBits_one, vigoStateBits_two]
    by_cases h02 : y 0 = x 0 ∧ y 2 = x 1
    · have hanc_eq : anc x = anc (y ∘ vigoDataEmb) := by
        refine (hanc (y ∘ vigoDataEmb) x ?_ ?_).symm
        · simpa [vigoDataEmb_zero] using h02.1
        · simpa [vigoDataEmb_one] using h02.2
      have hy1 : y 1 ≠ anc x := by simpa [vigoAncilla_eq, hanc_eq] using hy
      cases hax : anc x <;> simp_all
    · have h02' : ¬ (y 0 = x 0 ∧ y 1 = true ∧ y 2 = x 1) := fun h ↦ h02 ⟨h.1, h.2.2⟩
      have h02'' : ¬ (y 0 = x 0 ∧ y 1 = false ∧ y 2 = x 1) := fun h ↦ h02 ⟨h.1, h.2.2⟩
      simp [h02', h02'']

/-! ### 3. Basis-action helpers for Vigo oracle building blocks -/

private theorem unitaryEquiv_ket_apply (U : Gate 5) (x y : Fin 5 → Bool) :
    (unitaryEquiv U (ket x)).ofLp y = (U : Matrix _ _ ℂ) y x := by
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  have ht (z : Fin 5 → Bool) :
      (U : Matrix _ _ ℂ) y z * (ket x).ofLp z = if z = x then (U : Matrix _ _ ℂ) y z else 0 := by
    rw [ket_apply]; split_ifs <;> simp
  change (∑ z : Fin 5 → Bool, _) = _
  simp_rw [ht]
  rw [Finset.sum_eq_single x (fun z _ hz ↦ ite_eq_right hz) (fun h ↦ absurd (mem_univ _) h)]
  simp

private theorem eval_place_vigoMargolus_ket (x : Fin 4 → Bool) (a : Bool)
    (ha : a = false ∨ a = (x 0 && x 1)) :
    unitaryEquiv (place vigoMargolusEmb margolusGate) (ket (vigoStateBits x a)) =
      ket (vigoStateBits x (if a then false else x 0 && x 1)) := by
  ext y
  rw [unitaryEquiv_ket_apply, ket_apply]
  simp only [place_apply, margolusGate_apply, Function.comp_apply,
    vigoMargolusEmb_zero, vigoMargolusEmb_one, vigoMargolusEmb_two,
    vigoStateBits_zero, vigoStateBits_one, vigoStateBits_two]
  have hoff :
      (∀ j : Fin 5, (¬ ∃ i, vigoMargolusEmb i = j) → y j = vigoStateBits x a j) ↔
        (y 3 = x 2 ∧ y 4 = x 3) := by
    constructor
    · intro h
      have h3 : y 3 = x 2 := by
        simpa [vigoStateBits_three] using
          h 3 fun ⟨i, hi⟩ ↦ by
            fin_cases i <;>
              simp [vigoMargolusEmb_zero, vigoMargolusEmb_one, vigoMargolusEmb_two] at hi
      have h4 : y 4 = x 3 := by
        simpa [vigoStateBits_four] using
          h 4 fun ⟨i, hi⟩ ↦ by
            fin_cases i <;>
              simp [vigoMargolusEmb_zero, vigoMargolusEmb_one, vigoMargolusEmb_two] at hi
      exact ⟨h3, h4⟩
    · rintro ⟨h3, h4⟩ j hj
      fin_cases j
      · exact absurd ⟨0, vigoMargolusEmb_zero⟩ hj
      · exact absurd ⟨1, vigoMargolusEmb_one⟩ hj
      · exact absurd ⟨2, vigoMargolusEmb_two⟩ hj
      · simpa [vigoStateBits_three] using h3
      · simpa [vigoStateBits_four] using h4
  have hy_eq :
      (y = vigoStateBits x (if a then false else x 0 && x 1)) ↔
        (y 0 = x 0 ∧ y 1 = (if a then false else x 0 && x 1) ∧
          y 2 = x 1 ∧ y 3 = x 2 ∧ y 4 = x 3) := by
    constructor
    · rintro rfl
      exact ⟨vigoStateBits_zero _ _, vigoStateBits_one _ _, vigoStateBits_two _ _,
        vigoStateBits_three _ _, vigoStateBits_four _ _⟩
    · rintro ⟨h0, h1, h2, h3, h4⟩
      funext i
      fin_cases i
      · simpa [vigoStateBits_zero] using h0
      · simpa [vigoStateBits_one] using h1
      · simpa [vigoStateBits_two] using h2
      · simpa [vigoStateBits_three] using h3
      · simpa [vigoStateBits_four] using h4
  rw [if_congr hoff rfl rfl, if_congr hy_eq rfl rfl]
  rcases ha with rfl | rfl
  · cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
      cases hy2 : y 2 <;> by_cases h34 : y 3 = x 2 ∧ y 4 = x 3 <;> simp [h34]
  · cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
      cases hy2 : y 2 <;> by_cases h34 : y 3 = x 2 ∧ y 4 = x 3 <;> simp [h34]

private theorem eval_place_vigoCcz_ket (x : Fin 4 → Bool) (a : Bool) :
    unitaryEquiv (place vigoCczEmb cczGate) (ket (vigoStateBits x a)) =
      (if a && x 2 && x 3 then (-1 : ℂ) else 1) • ket (vigoStateBits x a) := by
  ext y
  rw [unitaryEquiv_ket_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  simp only [place_apply, cczGate_apply, Function.comp_apply,
    vigoCczEmb_zero, vigoCczEmb_one, vigoCczEmb_two,
    vigoStateBits_one, vigoStateBits_three, vigoStateBits_four]
  have hall :
      ((∀ j : Fin 5, (¬ ∃ i, vigoCczEmb i = j) → y j = vigoStateBits x a j) ∧
        y ∘ vigoCczEmb = vigoStateBits x a ∘ vigoCczEmb) ↔ y = vigoStateBits x a := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hj : ∃ i, vigoCczEmb i = j
      · rcases hj with ⟨i, rfl⟩; exact congrFun hon i
      · exact hoff j hj
    · rintro rfl; exact ⟨fun _ _ ↦ rfl, rfl⟩
  by_cases h1 : ∀ j : Fin 5, (¬ ∃ i, vigoCczEmb i = j) → y j = vigoStateBits x a j
  · by_cases h2 : y ∘ vigoCczEmb = vigoStateBits x a ∘ vigoCczEmb
    · have hy := hall.mp ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hy, mul_one]
    · have hy : y ≠ vigoStateBits x a := fun h' ↦ h2 (hall.mpr h').2
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hy, mul_zero]
  · have hy : y ≠ vigoStateBits x a := fun h' ↦ h1 (hall.mpr h').1
    rw [ite_eq_right h1, ite_eq_right hy, mul_zero]

private theorem eval_place_vigoData_bitFlip_ket (mask x : Fin 4 → Bool) (a : Bool) :
    unitaryEquiv (place vigoDataEmb (bitFlipGate mask)) (ket (vigoStateBits x a)) =
      ket (vigoStateBits (fun i ↦ xor (x i) (mask i)) a) := by
  ext y
  rw [unitaryEquiv_ket_apply, ket_apply]
  simp only [place_apply, bitFlipGate_apply, vigoStateBits_comp_vigoDataEmb]
  have hoff : (∀ j : Fin 5, (¬ ∃ i, vigoDataEmb i = j) → y j = vigoStateBits x a j) ↔
      y vigoAncilla = a := by
    constructor
    · intro h
      have h1 := h vigoAncilla fun ⟨i, hi⟩ ↦ vigoAncilla_not_mem_range i hi
      rwa [vigoStateBits_vigoAncilla] at h1
    · intro h j hj
      fin_cases j
      · exact absurd ⟨0, vigoDataEmb_zero⟩ hj
      · simpa [vigoAncilla_eq, vigoStateBits_one] using h
      · exact absurd ⟨1, vigoDataEmb_one⟩ hj
      · exact absurd ⟨2, vigoDataEmb_two⟩ hj
      · exact absurd ⟨3, vigoDataEmb_three⟩ hj
  have hy_eq :
      (y = vigoStateBits (fun i ↦ xor (x i) (mask i)) a) ↔
        (y vigoAncilla = a ∧ y ∘ vigoDataEmb = fun i ↦ xor (x i) (mask i)) := by
    constructor
    · rintro rfl; exact ⟨vigoStateBits_vigoAncilla _ _, vigoStateBits_comp_vigoDataEmb _ _⟩
    · rintro ⟨ha, hd⟩; rw [← ha, ← hd]; exact (vigoStateBits_eta y).symm
  rw [if_congr hoff rfl rfl, if_congr hy_eq rfl rfl]
  by_cases h1 : y vigoAncilla = a <;> by_cases h2 : y ∘ vigoDataEmb = fun i ↦ xor (x i) (mask i) <;>
    simp [h1, h2]

/-! ### 4. IBM Q Vigo 4-qubit oracles & partial uncompute (`fig:moracle`) -/

/-- Topology-aware ancilla-assisted `CCCZ` circuit on IBM Q Vigo (`3 + 8 + 3 = 14` `CNOT`s,
`fig:moracle` B, `fig:topology`, `main.tex:815, 969-974`). -/
noncomputable def ccczWithAncillaCircuit : Circuit 5 :=
  Circuit.mapWires vigoMargolusEmb margolusCircuit ++
  Circuit.mapWires vigoCczEmb cczSimplifiedCircuit ++
  Circuit.mapWires vigoMargolusEmb margolusCircuit

/-- `ccczWithAncillaCircuit` uses `14` two-qubit (`CNOT`) gates (`3 + 8 + 3 = 14`). -/
theorem ccczWithAncillaCircuit_twoQubitCount : twoQubitCount ccczWithAncillaCircuit = 14 := by
  simp [ccczWithAncillaCircuit, twoQubitCount_append, twoQubitCount_mapWires,
    margolusCircuit_twoQubitCount, cczSimplifiedCircuit_twoQubitCount]

/-- `ccczWithAncillaCircuit` is native-`CNOT` topology-aware for `vigoGraph`. -/
theorem ccczWithAncillaCircuit_topologyAware :
    IsNativeCnotTopologyAware vigoGraph ccczWithAncillaCircuit :=
  ((margolusCircuit_topologyAware.mapWires vigoMargolusEmb vigoMargolus_hom).append
      (cczSimplifiedCircuit_topologyAware.mapWires vigoCczEmb vigoCcz_hom)).append
    (margolusCircuit_topologyAware.mapWires vigoMargolusEmb vigoMargolus_hom)

/-- `ccczWithAncillaCircuit` implements `ccczGate` on `vigoDataEmb` while restoring `q_1 = |0⟩`. -/
theorem ccczWithAncillaCircuit_eval (φ : Qubits 4) :
    ccczWithAncillaCircuit.eval (liftVigoZero φ) =
      liftVigoZero (unitaryEquiv ccczGate φ) := by
  rw [liftVigoZero_eq, liftVigoZero_eq, liftVigoAnc_eq_sum, map_sum, liftVigoAnc_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul]
  have hval :
      (unitaryEquiv ccczGate φ).ofLp x =
        (if x 0 && x 1 && x 2 && x 3 then (-1 : ℂ) else 1) * φ.ofLp x := by
    rw [unitaryEquiv_apply, mulVec, dotProduct]
    have ht (z : Fin 4 → Bool) :
        (ccczGate : Matrix _ _ ℂ) x z * φ.ofLp z =
          if z = x then (if x 0 && x 1 && x 2 && x 3 then (-1 : ℂ) else 1) * φ.ofLp x else 0 := by
      rw [ccczGate_apply]; by_cases hxz : x = z
      · subst hxz; simp
      · have hzx : z ≠ x := Ne.symm hxz; simp [hxz, hzx]
    change (∑ z : Fin 4 → Bool, _) = _
    simp_rw [ht]
    rw [Finset.sum_eq_single x (fun z _ hz ↦ ite_eq_right hz) (fun h ↦ absurd (mem_univ _) h)]
    simp
  rw [hval, mul_comm, mul_smul]
  congr 1
  simp only [ccczWithAncillaCircuit, Circuit.eval_append]
  change unitaryEquiv (Circuit.mapWires vigoMargolusEmb margolusCircuit).matrix
      (unitaryEquiv (Circuit.mapWires vigoCczEmb cczSimplifiedCircuit).matrix
        (unitaryEquiv (Circuit.mapWires vigoMargolusEmb margolusCircuit).matrix
          (ket (vigoStateBits x false)))) = _
  rw [circuit_mapWires_matrix, circuit_mapWires_matrix, margolusCircuit_matrix,
    cczSimplifiedCircuit_matrix, eval_place_vigoMargolus_ket x false (Or.inl rfl)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [eval_place_vigoCcz_ket x (x 0 && x 1), map_smul,
    eval_place_vigoMargolus_ket x (x 0 && x 1) (Or.inr rfl)]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> simp

/-- Full uncomputed 4-qubit phase oracle circuit for marked element `z : Fin 4 → Bool` on IBM Q
Vigo (`14` `CNOT`s, oracle-independent; `fig:moracle` B, `fig:topology`, `main.tex:730, 815`). -/
noncomputable def oracleWithAncillaCircuit (z : Fin 4 → Bool) : Circuit 5 :=
  Circuit.mapWires vigoDataEmb (xMaskCircuit fun i ↦ !z i) ++
  ccczWithAncillaCircuit ++
  Circuit.mapWires vigoDataEmb (xMaskCircuit fun i ↦ !z i)

/-- Every 4-qubit full oracle on IBM Q Vigo uses exactly `14` `CNOT`s (independent of `z`). -/
theorem oracleWithAncillaCircuit_twoQubitCount (z : Fin 4 → Bool) :
    twoQubitCount (oracleWithAncillaCircuit z) = 14 := by
  simp [oracleWithAncillaCircuit, twoQubitCount_append, twoQubitCount_mapWires,
    twoQubitCount_xMaskCircuit, ccczWithAncillaCircuit_twoQubitCount]

/-- `oracleWithAncillaCircuit z` is native-`CNOT` topology-aware for `vigoGraph`. -/
theorem oracleWithAncillaCircuit_topologyAware (z : Fin 4 → Bool) :
    IsNativeCnotTopologyAware vigoGraph (oracleWithAncillaCircuit z) :=
  ((mapWires_data_1q_topologyAware (xMaskCircuit_arity_le_one _)).append
      ccczWithAncillaCircuit_topologyAware).append
    (mapWires_data_1q_topologyAware (xMaskCircuit_arity_le_one _))

/-- `oracleWithAncillaCircuit z` implements `singlePhaseOracle z` on `vigoDataEmb` and restores
ancilla `q_1 = |0⟩`. -/
theorem oracleWithAncillaCircuit_eval (z : Fin 4 → Bool) (φ : Qubits 4) :
    (oracleWithAncillaCircuit z).eval (liftVigoZero φ) =
      liftVigoZero (unitaryEquiv (singlePhaseOracle z) φ) := by
  have hcccz_eq : ccczGate = singlePhaseOracle (fun _ : Fin 4 ↦ true) := by
    apply Subtype.ext; ext y x
    rw [ccczGate_apply, singlePhaseOracle_apply]
    have hiff : (x = fun _ : Fin 4 ↦ true) ↔ (x 0 && x 1 && x 2 && x 3) = true := by
      constructor
      · rintro rfl; rfl
      · intro h; simp only [Bool.and_eq_true] at h
        funext i; fin_cases i <;> tauto
    by_cases hyx : y = x
    · simp only [hyx, ↓reduceIte]; exact if_congr hiff.symm rfl rfl
    · simp [hyx]
  have hconj :
      bitFlipGate (fun i ↦ !z i) * ccczGate * bitFlipGate (fun i ↦ !z i) =
        singlePhaseOracle z := by
    rw [hcccz_eq]
    apply Subtype.ext; ext y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, bitFlipGate_apply, singlePhaseOracle_apply]
    rw [Finset.sum_eq_single (fun i ↦ xor (x i) (!z i))
      (fun w _ hw ↦ by rw [ite_eq_right hw, mul_zero]) (fun h ↦ absurd (mem_univ _) h)]
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (fun i ↦ xor (x i) (!z i))
      (fun w _ hw ↦ by rw [ite_eq_right hw, mul_zero]) (fun h ↦ absurd (mem_univ _) h)]
    have hx : (fun i ↦ xor (xor (x i) (!z i)) (!z i)) = x := by
      funext i; cases x i <;> cases z i <;> rfl
    have h2 : ((fun i ↦ xor (x i) (!z i)) = fun _ ↦ true) ↔ x = z := by
      simp only [funext_iff]
      constructor <;> intro h i
      · have hi := h i; cases hx : x i <;> cases hz : z i <;> simp_all
      · rw [h i]; cases z i <;> rfl
    simp only [↓reduceIte, hx, h2]
    by_cases hyx : y = x <;> by_cases hxz : x = z <;> simp_all
  simp only [oracleWithAncillaCircuit, Circuit.eval_append]
  change unitaryEquiv (Circuit.mapWires vigoDataEmb (xMaskCircuit fun i ↦ !z i)).matrix
      (ccczWithAncillaCircuit.eval
        (unitaryEquiv (Circuit.mapWires vigoDataEmb (xMaskCircuit fun i ↦ !z i)).matrix
          (liftVigoZero φ))) = _
  rw [circuit_mapWires_matrix, xMaskCircuit_matrix,
    eval_place_vigoDataEmb_liftVigoZero, ccczWithAncillaCircuit_eval,
    eval_place_vigoDataEmb_liftVigoZero, ← unitaryEquiv_mul, ← unitaryEquiv_mul, hconj]

/-- Partial-uncompute 4-qubit oracle circuit on IBM Q Vigo (`3 + 8 = 11` `CNOT`s, `fig:moracle` C,
`main.tex:730, 815, 916-924`): omits the uncomputing Margolus gate, leaving
`q_1 = (x 0 == z 0) && (x 1 == z 1)`. -/
noncomputable def oraclePartialCircuit (z : Fin 4 → Bool) : Circuit 5 :=
  Circuit.mapWires vigoDataEmb (xMaskCircuit fun i ↦ !z i) ++
  Circuit.mapWires vigoMargolusEmb margolusCircuit ++
  Circuit.mapWires vigoCczEmb cczSimplifiedCircuit ++
  Circuit.mapWires vigoDataEmb (xMaskCircuit fun i ↦ !z i)

/-- `oraclePartialCircuit z` uses `11` `CNOT`s (`3` fewer than `oracleWithAncillaCircuit z`). -/
theorem oraclePartialCircuit_twoQubitCount (z : Fin 4 → Bool) :
    twoQubitCount (oraclePartialCircuit z) = 11 := by
  simp [oraclePartialCircuit, twoQubitCount_append, twoQubitCount_mapWires,
    twoQubitCount_xMaskCircuit, margolusCircuit_twoQubitCount, cczSimplifiedCircuit_twoQubitCount]

/-- `oraclePartialCircuit z` is native-`CNOT` topology-aware for `vigoGraph`. -/
theorem oraclePartialCircuit_topologyAware (z : Fin 4 → Bool) :
    IsNativeCnotTopologyAware vigoGraph (oraclePartialCircuit z) :=
  (((mapWires_data_1q_topologyAware (xMaskCircuit_arity_le_one _)).append
      (margolusCircuit_topologyAware.mapWires vigoMargolusEmb vigoMargolus_hom)).append
      (cczSimplifiedCircuit_topologyAware.mapWires vigoCczEmb vigoCcz_hom)).append
    (mapWires_data_1q_topologyAware (xMaskCircuit_arity_le_one _))

/-- `oraclePartialCircuit z` applies `singlePhaseOracle z` on `vigoDataEmb` while setting ancilla
`q_1` to `ancPrefix z x = (x 0 == z 0) && (x 1 == z 1)`. -/
theorem oraclePartialCircuit_eval (z : Fin 4 → Bool) (φ : Qubits 4) :
    (oraclePartialCircuit z).eval (liftVigoZero φ) =
      liftVigoAnc (ancPrefix z) (unitaryEquiv (singlePhaseOracle z) φ) := by
  rw [liftVigoZero_eq, liftVigoAnc_eq_sum, map_sum, liftVigoAnc_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, unitaryEquiv_singlePhaseOracle_apply, mul_comm, mul_smul]
  congr 1
  simp only [oraclePartialCircuit, Circuit.eval_append]
  change unitaryEquiv (Circuit.mapWires vigoDataEmb (xMaskCircuit fun i ↦ !z i)).matrix
      (unitaryEquiv (Circuit.mapWires vigoCczEmb cczSimplifiedCircuit).matrix
        (unitaryEquiv (Circuit.mapWires vigoMargolusEmb margolusCircuit).matrix
          (unitaryEquiv (Circuit.mapWires vigoDataEmb (xMaskCircuit fun i ↦ !z i)).matrix
            (ket (vigoStateBits x false))))) = _
  rw [circuit_mapWires_matrix, circuit_mapWires_matrix, circuit_mapWires_matrix,
    xMaskCircuit_matrix, margolusCircuit_matrix, cczSimplifiedCircuit_matrix,
    eval_place_vigoData_bitFlip_ket,
    eval_place_vigoMargolus_ket _ false (Or.inl rfl),
    eval_place_vigoCcz_ket, map_smul, eval_place_vigoData_bitFlip_ket]
  have hbit (i : Fin 4) : xor (x i) (!z i) = (x i == z i) := by
    cases x i <;> cases z i <;> rfl
  have hback : (fun i ↦ xor (xor (x i) (!z i)) (!z i)) = x := by
    funext i; cases x i <;> cases z i <;> rfl
  have hanc : (xor (x 0) (!z 0) && xor (x 1) (!z 1)) = ancPrefix z x := by
    simp only [ancPrefix, hbit]
  have hcond :
      (ancPrefix z x && xor (x 2) (!z 2) && xor (x 3) (!z 3)) = true ↔ x = z := by
    simp only [ancPrefix, hbit, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩; funext i; fin_cases i <;> assumption
    · rintro rfl; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  simp only [Bool.false_eq_true, ↓reduceIte, hback, hanc]
  rw [if_congr hcond rfl rfl]

/-- Second-call partial-uncompute oracle circuit on IBM Q Vigo (`8 + 3 = 11` `CNOT`s,
`main.tex:730, 815`): reuses `q_1 = (x 0 == z 0) && (x 1 == z 1)` directly as the `CCZ` control,
then uncomputes `q_1` back to `|0⟩` with a single Margolus gate. -/
noncomputable def oracleSecondCallUncomputeCircuit (z : Fin 4 → Bool) : Circuit 5 :=
  Circuit.mapWires vigoDataEmb (xMaskCircuit fun i ↦ !z i) ++
  Circuit.mapWires vigoCczEmb cczSimplifiedCircuit ++
  Circuit.mapWires vigoMargolusEmb margolusCircuit ++
  Circuit.mapWires vigoDataEmb (xMaskCircuit fun i ↦ !z i)

/-- `oracleSecondCallUncomputeCircuit z` uses only `11` `CNOT`s. -/
theorem oracleSecondCallUncomputeCircuit_twoQubitCount (z : Fin 4 → Bool) :
    twoQubitCount (oracleSecondCallUncomputeCircuit z) = 11 := by
  simp [oracleSecondCallUncomputeCircuit, twoQubitCount_append, twoQubitCount_mapWires,
    twoQubitCount_xMaskCircuit, margolusCircuit_twoQubitCount, cczSimplifiedCircuit_twoQubitCount]

/-- `oracleSecondCallUncomputeCircuit z` is native-`CNOT` topology-aware for `vigoGraph`. -/
theorem oracleSecondCallUncomputeCircuit_topologyAware (z : Fin 4 → Bool) :
    IsNativeCnotTopologyAware vigoGraph (oracleSecondCallUncomputeCircuit z) :=
  (((mapWires_data_1q_topologyAware (xMaskCircuit_arity_le_one _)).append
      (cczSimplifiedCircuit_topologyAware.mapWires vigoCczEmb vigoCcz_hom)).append
      (margolusCircuit_topologyAware.mapWires vigoMargolusEmb vigoMargolus_hom)).append
    (mapWires_data_1q_topologyAware (xMaskCircuit_arity_le_one _))

/-- `oracleSecondCallUncomputeCircuit z` applies `singlePhaseOracle z` on `vigoDataEmb` while
uncomputing `q_1 = ancPrefix z x` back to `|0⟩` with zero relative phase. -/
theorem oracleSecondCallUncomputeCircuit_eval (z : Fin 4 → Bool) (φ : Qubits 4) :
    (oracleSecondCallUncomputeCircuit z).eval (liftVigoAnc (ancPrefix z) φ) =
      liftVigoZero (unitaryEquiv (singlePhaseOracle z) φ) := by
  rw [liftVigoZero_eq, liftVigoAnc_eq_sum, map_sum, liftVigoAnc_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, unitaryEquiv_singlePhaseOracle_apply, mul_comm, mul_smul]
  congr 1
  simp only [oracleSecondCallUncomputeCircuit, Circuit.eval_append]
  change unitaryEquiv (Circuit.mapWires vigoDataEmb (xMaskCircuit fun i ↦ !z i)).matrix
      (unitaryEquiv (Circuit.mapWires vigoMargolusEmb margolusCircuit).matrix
        (unitaryEquiv (Circuit.mapWires vigoCczEmb cczSimplifiedCircuit).matrix
          (unitaryEquiv (Circuit.mapWires vigoDataEmb (xMaskCircuit fun i ↦ !z i)).matrix
            (ket (vigoStateBits x (ancPrefix z x)))))) = _
  have hbit (i : Fin 4) : xor (x i) (!z i) = (x i == z i) := by
    cases x i <;> cases z i <;> rfl
  have hanc_eq : ancPrefix z x = (xor (x 0) (!z 0) && xor (x 1) (!z 1)) := by
    simp only [ancPrefix, hbit]
  rw [circuit_mapWires_matrix, circuit_mapWires_matrix, circuit_mapWires_matrix,
    xMaskCircuit_matrix, margolusCircuit_matrix, cczSimplifiedCircuit_matrix,
    eval_place_vigoData_bitFlip_ket, eval_place_vigoCcz_ket, map_smul,
    eval_place_vigoMargolus_ket _ (ancPrefix z x) (Or.inr hanc_eq), map_smul,
    eval_place_vigoData_bitFlip_ket]
  have hback : (fun i ↦ xor (xor (x i) (!z i)) (!z i)) = x := by
    funext i; cases x i <;> cases z i <;> rfl
  have hcond :
      (ancPrefix z x && xor (x 2) (!z 2) && xor (x 3) (!z 3)) = true ↔ x = z := by
    simp only [ancPrefix, hbit, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩; funext i; fin_cases i <;> assumption
    · rintro rfl; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  have hzero :
      (if ancPrefix z x = true then false else xor (x 0) (!z 0) && xor (x 1) (!z 1)) = false := by
    rw [hanc_eq]; cases (xor (x 0) (!z 0) && xor (x 1) (!z 1)) <;> rfl
  rw [hback, hzero, if_congr hcond rfl rfl]

/-- **Theorem (`fig:moracle` B vs. C, `main.tex:730, 815, 885-935`)**: omitting the uncomputing
Margolus gate before any `(q_3, q_4)` circuit `D : Circuit 2` preserves every marginal measurement
probability on the 4 search qubits identically while reducing `CNOT` count from `14` to `11`. -/
theorem partialUncompute_marginal_eq_full (z : Fin 4 → Bool) (D : Circuit 2) (φ : Qubits 4)
    (y : Fin 4 → Bool) :
    marginalProb vigoDataEmb
        ((oraclePartialCircuit z ++ Circuit.mapWires vigoAdjDiffEmb D).eval (liftVigoZero φ)) y =
      marginalProb vigoDataEmb
        ((oracleWithAncillaCircuit z ++ Circuit.mapWires vigoAdjDiffEmb D).eval
          (liftVigoZero φ)) y ∧
      twoQubitCount (oraclePartialCircuit z) < twoQubitCount (oracleWithAncillaCircuit z) := by
  have hzero_dep : ∀ x x' : Fin 4 → Bool, x 0 = x' 0 → x 1 = x' 1 →
      (fun _ : Fin 4 → Bool ↦ false) x = (fun _ ↦ false) x' := fun _ _ _ _ ↦ rfl
  refine ⟨?_, ?_⟩
  · simp only [Circuit.eval_append, oraclePartialCircuit_eval, oracleWithAncillaCircuit_eval]
    change marginalProb vigoDataEmb
        (unitaryEquiv (Circuit.mapWires vigoAdjDiffEmb D).matrix _) y =
      marginalProb vigoDataEmb
        (unitaryEquiv (Circuit.mapWires vigoAdjDiffEmb D).matrix _) y
    rw [circuit_mapWires_matrix, eval_place_vigoAdjDiff_liftVigoAnc (ancPrefix z)
        (ancPrefix_eq_of_eq z),
      liftVigoZero_eq, eval_place_vigoAdjDiff_liftVigoAnc (fun _ ↦ false) hzero_dep,
      marginalProb_vigoDataEmb_liftVigoAnc, marginalProb_vigoDataEmb_liftVigoAnc]
  · rw [oraclePartialCircuit_twoQubitCount, oracleWithAncillaCircuit_twoQubitCount]
    norm_num

/-- **Theorem (`main.tex:730, 815`)**: across two oracle calls separated by a `(q_3, q_4)` gate,
partial uncompute (`oraclePartialCircuit z` + `oracleSecondCallUncomputeCircuit z`) uses `22`
`CNOT`s instead of `28` (saving `6` `CNOT`s) and restores ancilla `q_1 = |0⟩`. -/
theorem twoCall_partialUncompute_cnot_savings (z : Fin 4 → Bool) :
    twoQubitCount (oraclePartialCircuit z) + twoQubitCount (oracleSecondCallUncomputeCircuit z) =
      22 ∧
    twoQubitCount (oracleWithAncillaCircuit z) + twoQubitCount (oracleWithAncillaCircuit z) = 28 ∧
    twoQubitCount (oraclePartialCircuit z) + twoQubitCount (oracleSecondCallUncomputeCircuit z) +
      6 = twoQubitCount (oracleWithAncillaCircuit z) +
        twoQubitCount (oracleWithAncillaCircuit z) := by
  rw [oraclePartialCircuit_twoQubitCount, oracleSecondCallUncomputeCircuit_twoQubitCount,
    oracleWithAncillaCircuit_twoQubitCount]
  norm_num

end Papers.arxiv_2007_06539
