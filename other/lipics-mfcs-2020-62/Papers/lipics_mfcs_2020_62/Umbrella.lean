module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Laplante, Reza Naserasr, and Anupa
   Sunny, "Sensitivity Lower Bounds from Linear Dependencies", lipics-mfcs-2020-62, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2020.62. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2020_62.BooleanSensitivity
public import Papers.lipics_mfcs_2020_62.Chakraborty
public import Papers.lipics_mfcs_2020_62.FurtherDiscussion
public import Papers.lipics_mfcs_2020_62.LinearDependencies
public import Papers.lipics_mfcs_2020_62.SignedHypercube
import Papers.lipics_mfcs_2020_62.Zaslavsky
import Mathlib.Tactic.NormNum

/-!
# Sensitivity Lower Bounds from Linear Dependencies

Formalization of Sophie Laplante, Reza Naserasr, and Anupa Sunny, *Sensitivity Lower Bounds
from Linear Dependencies* (LIPIcs MFCS 2020, `lipics-mfcs-2020-62`, DOI:
`10.4230/LIPIcs.MFCS.2020.62`).

## Modules

- `Papers.lipics_mfcs_2020_62.Zaslavsky`: Zaslavsky's switching theorem (`Theorem 12`).
- `Papers.lipics_mfcs_2020_62.SignedHypercube`: hypercube bipartition, negative-4-cycle
  signatures, eigenspace vectors `V⁺` and `V⁻` (`Proposition 11`, `Proposition 13`,
  `Corollary 14`, `Proposition 15`), signed adjacency matrix identity, `Observation 10`, and
  Huang's theorem (`Theorem 1`).
- `Papers.lipics_mfcs_2020_62.LinearDependencies`: linear dependency relations in `V⁺`,
  `Lemma 18`, `Theorem 16`, `Corollary 17`, `Corollary 19`, `Theorem 2`, and `Corollary 3`.
- `Papers.lipics_mfcs_2020_62.BooleanSensitivity`: `Definition 5`, multilinear degree and
  Yao–Shi characterization, `Theorem 7` (`bs(f) ≤ deg(f)²`), `Problem 6` (`bs(f) ≤ s(f)⁴`),
  `Theorem 8` (Gotsman–Linial), `Corollary 4` (`deg(f) ≤ s₀(f) * s₁(f)`), and `Corollary 20`.
- `Papers.lipics_mfcs_2020_62.Chakraborty`: `Definition 21` (`f_{n,k}`), exact `6k - 2`
  formulas on `n = k²` (`k ≥ 8`), refutations of literal `Proposition 22` and `Proposition 23(1)`,
  repaired `O(k)`, `O(n / k²)`, and `O(n / k)` upper bounds via `Corollary 4`, and unconditional
  `Proposition 23(2)` (`deg(f_{n,k}) ≥ √(n / k)`).
- `Papers.lipics_mfcs_2020_62.FurtherDiscussion`: weighted hypercubes (`Theorem 24`),
  tightness and `AND-of-ORs` witness (`Theorem 25`), minimal linear dependencies, and bases of
  `V⁺` (Section 6.3).
-/

public section

namespace Papers.lipics_mfcs_2020_62

open Cslib Cslib.BitString Cslib.QueryComplexity Finset

/-- Combined non-vacuity and intended-domain witness across the hypercube linear-dependency,
tightness, Boolean-sensitivity, and Chakraborty-function modules. -/
theorem joint_nonvacuity_witness :
    (∃ (S : Finset (BitString 4)),
      #S = 2 ^ (4 - 1) + 1 ∧
      (∀ x ∈ S, inducedDegree S x ≤ 2) ∧
      ∃ (F : LinearRelation (HypercubeSignature.canonicalSignature 4)),
        F.Nontrivial ∧ F.support ⊆ S ∧
        (∀ x ∈ F.support, inducedDegree F.support x = 2) ∧
        #(F.support) = 8) ∧
    (∃ n k : ℕ, 8 ≤ k ∧ k * k ≤ n ∧ k * k ∣ n ∧
      sensitivityFor (chakrabortyFn n k) false ≠ n / (k * k)) ∧
    (8 : ℝ) ≤ (degree (chakrabortyFn 64 8) : ℝ) ^ 2 ∧
    (∀ f : BooleanFunction 4,
      degree f ≤ sensitivityFor f false * sensitivityFor f true) :=
  ⟨andOfOrs_witness_tight, proposition22_part1_s0_refuted,
    by
      have h := proposition23_part2 (n := 64) (k := 8) (by omega) (by omega)
      norm_num at h
      exact h,
    fun f => corollary4_degree_le_sensitivityFor_mul f⟩

end Papers.lipics_mfcs_2020_62

end
