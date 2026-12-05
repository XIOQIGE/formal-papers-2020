module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Bordg, Hanna Lachnitt, Yijun He,
   "Certified Quantum Computation in Isabelle/HOL", arXiv:2012.13925v1,
   https://arxiv.org/abs/2012.13925v1, DOI: https://doi.org/10.1007/s10817-020-09584-7. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Teleportation
public import Papers.arxiv_2012_13925.StatesGates

/-!
# Quantum Teleportation

Formalization of Section 5.2 (*Quantum Teleportation*) of Anthony Bordg, Hanna Lachnitt, and
Yijun He, *"Certified Quantum Computation in Isabelle/HOL"* (`arXiv:2012.13925`,
`main.tex`, lines 451–490), built directly on
`CslibFrontier.Computability.Circuit.Quantum.Teleportation` under standard Lean axioms.

## Main definitions

- `teleportInitialState`, `alicePreMeasState`, `bobCorrection`: direct abbreviations for
  `Cslib.Quantum.teleportInput`, `Cslib.Quantum.teleportState`, and
  `Cslib.Quantum.teleportCorrection`.
- `bobDecode`: the full 3-qubit state after Alice measures `(a, b)` and Bob applies `Z^a X^b`
  to his qubit (`def_bob`, `main.tex:481-486`).

## Main results

- `bobCorrection_cases`: explicit verification that Bob applies `I`, `X`, `Z`, and `Z X` on
  classical bit pairs `00`, `01`, `10`, and `11` (`main.tex:454`).
- `teleportation_alice_uniform`: each outcome `(a, b)` occurs with probability `1/4`.
- `teleportation_bob_qubit`: Bob recovers `|φ⟩` on his qubit for every outcome `(a, b)`.
- `teleportation_full_state`, `teleportation_exists_factor`: the 3-qubit post-decoding state
  equals `|a, b⟩ ⊗ |φ⟩`, establishing the existential factorization in Figure `fig:teleportation`
  (`lem_teleportation`, `main.tex:470-488`).
- `teleportation_protocol`: combined teleportation theorem recalled directly from
  `Cslib.Quantum.teleportation`.
-/

public section

namespace Papers.arxiv_2012_13925

open Matrix Cslib.Quantum
open scoped Kronecker

/-- Initial 3-qubit state `|φ⟩ ⊗ |β₀₀⟩` of the quantum teleportation protocol. -/
noncomputable abbrev teleportInitialState (φ : EuclideanSpace ℂ Bool) :
    EuclideanSpace ℂ ((Bool × Bool) × Bool) :=
  teleportInput φ

/-- Joint 3-qubit state after Alice applies `cNOT` and `H` to her two qubits, before measurement. -/
noncomputable abbrev alicePreMeasState (φ : EuclideanSpace ℂ Bool) :
    EuclideanSpace ℂ ((Bool × Bool) × Bool) :=
  teleportState φ

/-- Bob's conditional single-qubit decoding unitary `Z^a X^b` given Alice's classical bits
`(a, b)`. -/
noncomputable abbrev bobCorrection (a b : Bool) : unitaryGroup Bool ℂ :=
  teleportCorrection a b

/-- Explicit matrix table of Bob's decoding operations (`main.tex:454`): `00 ↦ I`, `01 ↦ X`,
`10 ↦ Z`, `11 ↦ Z X` (`X` followed by `Z`). -/
theorem bobCorrection_cases :
    (bobCorrection false false : Matrix Bool Bool ℂ) = 1 ∧
      (bobCorrection false true : Matrix Bool Bool ℂ) = pauliX ∧
      (bobCorrection true false : Matrix Bool Bool ℂ) = pauliZ ∧
      (bobCorrection true true : Matrix Bool Bool ℂ) = pauliZ * pauliX := by
  have heq : ∀ (A B : Matrix Bool Bool ℂ),
      (∀ v c, (A *ᵥ v) c = (B *ᵥ v) c) → A = B := by
    intro A B h
    ext a b
    have := h (Pi.single b 1) a
    simpa [Matrix.mulVec_single_one] using this
  refine ⟨heq _ _ fun v c => ?_, heq _ _ fun v c => ?_,
    heq _ _ fun v c => ?_, heq _ _ fun v c => ?_⟩
  · rw [bobCorrection, teleportCorrection_mulVec, Matrix.one_mulVec]; cases c <;> simp
  · rw [bobCorrection, teleportCorrection_mulVec, pauliX_mulVec]; cases c <;> simp
  · rw [bobCorrection, teleportCorrection_mulVec, pauliZ_mulVec]; cases c <;> simp
  · rw [bobCorrection, teleportCorrection_mulVec, ← Matrix.mulVec_mulVec, pauliZ_mulVec,
      pauliX_mulVec]
    cases c <;> simp

/-- Bob's decoding function producing the 3-qubit post-protocol state whose first two qubits hold
Alice's post-measurement bits `(a, b)` and whose third qubit has been decoded by `Z^a X^b`
(`def_bob`, `main.tex:481-486`). -/
noncomputable def bobDecode (a b : Bool) (φ : EuclideanSpace ℂ Bool) :
    EuclideanSpace ℂ ((Bool × Bool) × Bool) :=
  unitaryEquiv (onSecond (bobCorrection a b))
    (prodState (ket (a, b)) (postMeasure (a, b) (alicePreMeasState φ)))

/-- Each of Alice's four classical measurement outcomes `(0,0), (0,1), (1,0), (1,1)` occurs with
uniform probability `1/4`, independent of the unknown state `|φ⟩`. -/
theorem teleportation_alice_uniform (φ : EuclideanSpace ℂ Bool) (hφ : ‖φ‖ = 1) :
    (measure (alicePreMeasState φ) ((norm_teleportState φ).trans hφ)).map Prod.fst =
      Cslib.Probability.PMF.uniformOfFintype (Bool × Bool) :=
  measure_teleportState_map_fst φ hφ

/-- After Alice obtains classical bits `(a, b)` and Bob applies `Z^a X^b`, Bob's qubit equals the
teleported state `|φ⟩`. -/
theorem teleportation_bob_qubit (φ : EuclideanSpace ℂ Bool) (hφ : ‖φ‖ = 1) (a b : Bool) :
    unitaryEquiv (bobCorrection a b) (postMeasure (a, b) (alicePreMeasState φ)) = φ :=
  teleportCorrection_postMeasure φ hφ a b

/-- The full 3-qubit state after Alice's measurement `(a, b)` and Bob's decoding equals
`|a, b⟩ ⊗ |φ⟩` (`lem_teleportation`, `main.tex:470-488`). -/
theorem teleportation_full_state (φ : EuclideanSpace ℂ Bool) (hφ : ‖φ‖ = 1) (a b : Bool) :
    bobDecode a b φ = prodState (ket (a, b)) φ := by
  ext ⟨p, c⟩
  rw [bobDecode, unitaryEquiv_apply, coe_onSecond, kronecker_mulVec_prodState, prodState_apply,
    Matrix.one_mulVec]
  dsimp only
  have hbob := congrArg (fun v : EuclideanSpace ℂ Bool => v.ofLp c)
    (teleportation_bob_qubit φ hφ a b)
  rw [unitaryEquiv_apply] at hbob
  rw [hbob]

/-- Existential factorization form of `lem_teleportation` (`main.tex:488`): for every outcome
`(a, b)` of Alice's measurement, the final 3-qubit state factors as `u ⊗ |φ⟩` for a normalized
2-qubit state `u`. -/
theorem teleportation_exists_factor (φ : EuclideanSpace ℂ Bool) (hφ : ‖φ‖ = 1) (a b : Bool) :
    ∃ u : EuclideanSpace ℂ (Bool × Bool), ‖u‖ = 1 ∧ bobDecode a b φ = prodState u φ :=
  ⟨ket (a, b), norm_ket (a, b), teleportation_full_state φ hφ a b⟩

/-- Combined quantum teleportation theorem recalled directly from `Cslib.Quantum.teleportation`. -/
theorem teleportation_protocol (φ : EuclideanSpace ℂ Bool) (hφ : ‖φ‖ = 1) :
    (measure (alicePreMeasState φ) ((norm_teleportState φ).trans hφ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype (Bool × Bool) ∧
      ∀ a b : Bool,
        unitaryEquiv (bobCorrection a b) (postMeasure (a, b) (alicePreMeasState φ)) = φ :=
  Cslib.Quantum.teleportation φ hφ

end Papers.arxiv_2012_13925
