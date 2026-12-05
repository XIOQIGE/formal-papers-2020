module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lewis Nkenyereye, S. M. Riazul Islam,
   Mahmud Hossain, M. Abdullah-Al-Wadud, Atif Alamri, "Fog based Secure Framework for Personal
   Health Records Systems", arXiv:2011.06211, https://arxiv.org/abs/2011.06211. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06211.Correctness

import Cslib.Probability.PMF
import CslibFrontier.Languages.Probabilistic.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Source Discrepancy Disproofs and Non-Degenerate Protocol Witnesses

This module proves exact characterizations and concrete counterexamples for the four literal
mathematical discrepancies in Nkenyereye et al., *Fog based Secure Framework for Personal Health
Records Systems* (`arXiv:2011.06211`), together with an unconditional non-degenerate
joint-hypothesis witness for the full repaired protocol:

1. **Algorithm 2 / Equation (6) exponent (`paper.md:154,229-235`)**: using the literal printed
   component `D = g₁^{α + r/β₁}` instead of `D = g₁^{(α + r)/β₁}`, `e(h₁^s, D) / e(g₁, g₁)^{rs}`
   evaluates to `e(g₁, g₁)^{β₁ α s}` (`recoverKey_literal_eq`), which equals `e(g₁, g₁)^{αs}`
   iff `β₁ = 1 ∨ α = 0 ∨ s = 0` (`recoverKey_literal_eq_symmetricKey_iff`), refuted concretely by
   `counterexample_literal_eq6`.
2. **Equation (1) `h₂` typo in Equation (5) (`paper.md:131,218-224`)**: using the literal printed
   `h₂ = g₁^{β₁}` instead of `h₂ = g₁^{β₂}`, `F_{v_k}` evaluates to
   `e(g₁, g₁)^{r · q_{v_k}(0) · (β₁ / β₂)}` (`computeFvk_literal_h2_eq`), which equals
   `e(g₁, g₁)^{r · q_{v_k}(0)}` iff `r = 0 ∨ q_{v_k}(0) = 0` under `β₁ ≠ β₂`
   (`computeFvk_literal_h2_eq_target_iff`), refuted concretely by `counterexample_literal_eq1_eq5`.
3. **Section 3.3.2 downward-closed monotonicity (`paper.md:103`)**: refuted on a multi-level
   hospital threshold policy by `counterexample_downwardClosed_policy`.
4. **Algorithm 3 `K = e(g₁, g₂)^{αs}` (`paper.md:170`)**: agrees with Equation (6)'s
   `e(g₁, g₁)^{αs}` iff `g₂ = g₁ ∨ α = 0 ∨ s = 0` (`key_g2_eq_key_g1_iff`), illustrated by
   `counterexample_literal_g2_key`.
5. **Unconditional non-degenerate witness (`blsSignatureScheme`, `blsSignatureScheme_correct`,
   `protocol_nonvacuity_witness`)**: instantiates the full repaired protocol over `ZMod 7` with a
   pairing-based BLS signature scheme (`Cslib.Crypto.Signature.Scheme`), a 2-level hospital
   AND/OR access tree over `Fin 4`, non-constant degree-1 Shamir polynomials, and a 3-slot time
   cover set, simultaneously verifying authorized key recovery and rejection of unauthorized
   attributes, expired times, and forged signatures.

## Main results

* `Papers.arxiv_2011_06211.recoverKey_literal_eq`
* `Papers.arxiv_2011_06211.recoverKey_literal_eq_symmetricKey_iff`
* `Papers.arxiv_2011_06211.counterexample_literal_eq6`
* `Papers.arxiv_2011_06211.computeFvk_literal_h2_eq`
* `Papers.arxiv_2011_06211.computeFvk_literal_h2_eq_target_iff`
* `Papers.arxiv_2011_06211.counterexample_literal_eq1_eq5`
* `Papers.arxiv_2011_06211.counterexample_downwardClosed_policy`
* `Papers.arxiv_2011_06211.key_g2_eq_key_g1_iff`
* `Papers.arxiv_2011_06211.counterexample_literal_g2_key`
* `Papers.arxiv_2011_06211.blsSignatureScheme`
* `Papers.arxiv_2011_06211.blsSignatureScheme_correct`
* `Papers.arxiv_2011_06211.protocol_nonvacuity_witness`
-/

public section

namespace Papers.arxiv_2011_06211

open Polynomial

section LiteralDiscrepancyGeneral

variable {p : ℕ} {G₁ G₂ Attr VK Time : Type*} [Fact p.Prime] [CommGroup G₁] [CommGroup G₂]

/-- Exact closed form of Equation (6) under the literal Algorithm 2 component
`D = g₁^{α + r / β₁}` (`paper.md:154,229`): `e(h₁^s, D) / e(g₁, g₁)^{rs} = e(g₁, g₁)^{β₁ α s}`. -/
theorem recoverKey_literal_eq (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time)
    (r s : ZMod p) (rAttr : Attr → ZMod p) :
    recoverKey bp
        (gpow p (setup bp sec hashAttr hashVK).1.h₁ s)
        (keyGenLiteral bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
          attrs validTimes r rAttr).D
        (gpow p (bp.pair bp.gen bp.gen) (r * s)) =
      gpow p (bp.pair bp.gen bp.gen) (sec.β₁ * sec.α * s) := by
  rw [recoverKey_eq_div, setup_fst_h₁, keyGenLiteral_D_eq_gpow,
    ← gpow_mul (bp.pow_prime_eq_one_G₁ _), bp.bilinear,
    ← gpow_sub (bp.pow_prime_eq_one_G₂ _)]
  congr 1
  have hβ₁ : sec.β₁ ≠ 0 := sec.β₁_ne_zero
  field_simp [hβ₁]
  ring

/-- The literal Equation (6) computation with `D = g₁^{α + r / β₁}` (`paper.md:154,229-235`)
recovers `K = e(g₁, g₁)^{αs}` if and only if `β₁ = 1 ∨ α = 0 ∨ s = 0`. -/
theorem recoverKey_literal_eq_symmetricKey_iff (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time)
    (r s : ZMod p) (rAttr : Attr → ZMod p) :
    recoverKey bp
        (gpow p (setup bp sec hashAttr hashVK).1.h₁ s)
        (keyGenLiteral bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
          attrs validTimes r rAttr).D
        (gpow p (bp.pair bp.gen bp.gen) (r * s)) =
      symmetricKey (setup bp sec hashAttr hashVK).1 s ↔
      sec.β₁ = 1 ∨ sec.α = 0 ∨ s = 0 := by
  rw [recoverKey_literal_eq, symmetricKey_setup, bp.pair_gen_gpow_eq_iff]
  have hsub : sec.β₁ * sec.α * s = sec.α * s ↔ (sec.β₁ - 1) * sec.α * s = 0 := by
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  rw [hsub, mul_eq_zero, mul_eq_zero, sub_eq_zero, or_assoc]

/-- Exact closed form of Equation (5) under the literal Equation (1) public parameter
`h₂ = g₁^{β₁}` (`paper.md:131,218-224`): `F_{v_k} = e(g₁, g₁)^{r · q_{v_k}(0) · (β₁ / β₂)}`. -/
theorem computeFvk_literal_h2_eq (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time)
    (r qVK0 : ZMod p) (rAttr : Attr → ZMod p) (vk : VK) :
    computeFvk bp (setupLiteral bp sec hashAttr hashVK).1
        (keyGen bp (setupLiteral bp sec hashAttr hashVK).1 (setupLiteral bp sec hashAttr hashVK).2
          attrs validTimes r rAttr).E
        (gpow p (setupLiteral bp sec hashAttr hashVK).1.h₂ qVK0)
        (gpow p ((setupLiteral bp sec hashAttr hashVK).1.hashVK vk) qVK0) vk =
      gpow p (bp.pair bp.gen bp.gen) (r * qVK0 * (sec.β₁ / sec.β₂)) := by
  rw [computeFvk_eq_div]
  simp only [setupLiteral_fst_h₂, setupLiteral_fst_hashVK, setupLiteral_snd_β₂, keyGen_E]
  rw [bp.pair_mul_right,
    bp.pair_gpow_left (gpow p bp.gen sec.β₁) (hashVK vk) qVK0,
    bp.pair_gpow_left (hashVK vk) (gpow p bp.gen sec.β₁) qVK0,
    bp.pair_symm (hashVK vk) (gpow p bp.gen sec.β₁)]
  have hcancel :
      gpow p (bp.pair (gpow p bp.gen sec.β₁) (hashVK vk)) qVK0 *
          bp.pair (gpow p (gpow p bp.gen sec.β₁) qVK0) (gpow p bp.gen (r / sec.β₂)) /
        gpow p (bp.pair (gpow p bp.gen sec.β₁) (hashVK vk)) qVK0 =
      bp.pair (gpow p (gpow p bp.gen sec.β₁) qVK0) (gpow p bp.gen (r / sec.β₂)) := by
    rw [mul_div_cancel_left]
  rw [hcancel, ← gpow_mul (bp.pow_prime_eq_one_G₁ _), bp.bilinear]
  congr 1
  have hβ₂ : sec.β₂ ≠ 0 := sec.β₂_ne_zero
  field_simp [hβ₂]

/-- Under Algorithm 1's standing constraint `β₁ ≠ β₂` (`paper.md:126`), using the literal Eq. (1)
parameter `h₂ = g₁^{β₁}` causes Eq. (5) to hold if and only if `r = 0 ∨ q_{v_k}(0) = 0`. -/
theorem computeFvk_literal_h2_eq_target_iff (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time)
    (r qVK0 : ZMod p) (rAttr : Attr → ZMod p) (vk : VK) :
    computeFvk bp (setupLiteral bp sec hashAttr hashVK).1
        (keyGen bp (setupLiteral bp sec hashAttr hashVK).1 (setupLiteral bp sec hashAttr hashVK).2
          attrs validTimes r rAttr).E
        (gpow p (setupLiteral bp sec hashAttr hashVK).1.h₂ qVK0)
        (gpow p ((setupLiteral bp sec hashAttr hashVK).1.hashVK vk) qVK0) vk =
      gpow p (bp.pair bp.gen bp.gen) (r * qVK0) ↔
      r = 0 ∨ qVK0 = 0 := by
  rw [computeFvk_literal_h2_eq, bp.pair_gen_gpow_eq_iff]
  have hratio : sec.β₁ / sec.β₂ - 1 ≠ 0 := by
    intro h
    have hdiv : sec.β₁ / sec.β₂ = 1 := sub_eq_zero.mp h
    have heq : sec.β₁ = sec.β₂ := (div_eq_one_iff_eq sec.β₂_ne_zero).mp hdiv
    exact sec.β₁_ne_β₂ heq
  have hsub : r * qVK0 * (sec.β₁ / sec.β₂) = r * qVK0 ↔
      r * qVK0 * (sec.β₁ / sec.β₂ - 1) = 0 := by
    constructor <;> intro h <;> linear_combination h
  rw [hsub, mul_eq_zero, or_iff_left hratio, mul_eq_zero]

/-- Comparing Algorithm 3's `K = e(g₁, g₂)^{αs}` (`paper.md:170`) against Equation (6)'s
`e(g₁, g₁)^{αs}` (`paper.md:234`): for `g₂ = g₁^c`, they agree iff `c = 1 ∨ α = 0 ∨ s = 0`. -/
theorem key_g2_eq_key_g1_iff (bp : BilinearPairing p G₁ G₂) (c α s : ZMod p) :
    gpow p (bp.pair bp.gen (gpow p bp.gen c)) (α * s) =
      gpow p (bp.pair bp.gen bp.gen) (α * s) ↔
      c = 1 ∨ α = 0 ∨ s = 0 := by
  rw [bp.pair_gpow_right, ← gpow_mul (bp.pow_prime_eq_one_G₂ _), bp.pair_gen_gpow_eq_iff]
  have hsub : c * (α * s) = α * s ↔ (c - 1) * α * s = 0 := by
    constructor <;> intro h <;> linear_combination h
  rw [hsub, mul_eq_zero, mul_eq_zero, sub_eq_zero, or_assoc]

end LiteralDiscrepancyGeneral

section ConcreteCounterexamples

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private def secFive : SetupSecrets 5 where
  α := 1
  β₁ := 2
  β₂ := 3
  β₁_ne_zero := by decide
  β₂_ne_zero := by decide
  β₁_ne_β₂ := by decide

/-- **Concrete counterexample to literal Equation (6) (`paper.md:154,229-235`)**:
over the prime-order bilinear pairing `canonicalPairing 5` (`p = 5`), there exist valid
`SetupSecrets 5` (`α = 1, β₁ = 2, β₂ = 3`, satisfying `β₁ ≠ 0`, `β₂ ≠ 0`, `β₁ ≠ β₂`) and nonzero
exponents `r = 1, s = 1` for which the literal Algorithm 2 component `D = g₁^{α + r/β₁}` fails to
recover `K = e(g₁, g₁)^{αs}`. -/
theorem counterexample_literal_eq6 :
    ∃ (sec : SetupSecrets 5) (r s : ZMod 5)
      (hashAttr : Fin 2 → Multiplicative (ZMod 5))
      (hashVK : Unit → Multiplicative (ZMod 5)),
      recoverKey (canonicalPairing 5)
          (gpow 5 (setup (canonicalPairing 5) sec hashAttr hashVK).1.h₁ s)
          (keyGenLiteral (canonicalPairing 5)
            (setup (canonicalPairing 5) sec hashAttr hashVK).1
            (setup (canonicalPairing 5) sec hashAttr hashVK).2
            {0} ({0} : Finset ℕ) r (fun _ => 1)).D
          (gpow 5 ((canonicalPairing 5).pair (canonicalPairing 5).gen (canonicalPairing 5).gen)
            (r * s)) ≠
        symmetricKey (setup (canonicalPairing 5) sec hashAttr hashVK).1 s := by
  refine ⟨secFive, 1, 1, fun i => Multiplicative.ofAdd (i.1 + 1),
    fun _ => Multiplicative.ofAdd 1, ?_⟩
  intro h
  rw [recoverKey_literal_eq_symmetricKey_iff] at h
  exact absurd h (by decide)

/-- **Concrete counterexample to literal Equation (1) in Equation (5) (`paper.md:131,218-224`)**:
over `canonicalPairing 5`, there exist valid `SetupSecrets 5` (`β₁ = 2 ≠ 3 = β₂`) and nonzero
`r = 1, q_{v_k}(0) = 1` for which the literal Eq. (1) choice `h₂ = g₁^{β₁}` makes
`F_{v_k} ≠ e(g₁, g₁)^{r · q_{v_k}(0)}`. -/
theorem counterexample_literal_eq1_eq5 :
    ∃ (sec : SetupSecrets 5) (r qVK0 : ZMod 5)
      (hashAttr : Fin 2 → Multiplicative (ZMod 5))
      (hashVK : Unit → Multiplicative (ZMod 5)),
      computeFvk (canonicalPairing 5)
          (setupLiteral (canonicalPairing 5) sec hashAttr hashVK).1
          (keyGen (canonicalPairing 5)
            (setupLiteral (canonicalPairing 5) sec hashAttr hashVK).1
            (setupLiteral (canonicalPairing 5) sec hashAttr hashVK).2
            {0} ({0} : Finset ℕ) r (fun _ => 1)).E
          (gpow 5 (setupLiteral (canonicalPairing 5) sec hashAttr hashVK).1.h₂ qVK0)
          (gpow 5 ((setupLiteral (canonicalPairing 5) sec hashAttr hashVK).1.hashVK ()) qVK0) () ≠
        gpow 5 ((canonicalPairing 5).pair (canonicalPairing 5).gen (canonicalPairing 5).gen)
          (r * qVK0) := by
  refine ⟨secFive, 1, 1, fun i => Multiplicative.ofAdd (i.1 + 1),
    fun _ => Multiplicative.ofAdd 1, ?_⟩
  intro h
  rw [computeFvk_literal_h2_eq_target_iff] at h
  exact absurd h (by decide)

/-- **Concrete counterexample to Algorithm 3's `K = e(g₁, g₂)^{αs}` (`paper.md:170`)**:
over `canonicalPairing 5`, there exists a generator `g₂ ≠ 1` (`g₂ = g₁^2 ≠ g₁`) with
`e(g₁, g₂)^{1 · 1} ≠ e(g₁, g₁)^{1 · 1}`. -/
theorem counterexample_literal_g2_key :
    ∃ g₂ : Multiplicative (ZMod 5),
      g₂ ≠ 1 ∧
      gpow 5 ((canonicalPairing 5).pair (canonicalPairing 5).gen g₂) (1 * 1) ≠
        gpow 5 ((canonicalPairing 5).pair (canonicalPairing 5).gen (canonicalPairing 5).gen)
          (1 * 1) := by
  refine ⟨gpow 5 (canonicalPairing 5).gen 2, ?_, ?_⟩
  · intro h
    have h' : gpow 5 (canonicalPairing 5).gen 2 = gpow 5 (canonicalPairing 5).gen 0 := by
      simpa using h
    have h0 : (2 : ZMod 5) = 0 := (canonicalPairing 5).gpow_gen_injective h'
    exact absurd h0 (by decide)
  · intro h
    rw [key_g2_eq_key_g1_iff] at h
    exact absurd h (by decide)

/-- Two-level hospital access policy over `Fin 4` (`0 = doctor`, `1 = radiography`,
`2 = pediatry`, `3 = location`): `doctor ∧ (radiography ∨ pediatry)`. -/
def hospitalPolicy : AccessTree (Fin 4) (ZMod 7) :=
  .gate 2
    [ (1, .leaf 0),
      (2, .gate 1 [(1, .leaf 1), (2, .leaf 2)]) ]

/-- `hospitalPolicy` is well-formed and assigns nonzero sibling indices. -/
theorem hospitalPolicy_wellFormed :
    hospitalPolicy.WellFormed ∧ hospitalPolicy.HasNonzeroIndices := by
  constructor
  · rw [hospitalPolicy, AccessTree.wellFormed_gate_iff]
    refine ⟨by omega, by simp, by decide, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact AccessTree.wellFormed_leaf 0
    · rw [AccessTree.wellFormed_gate_iff]
      refine ⟨by omega, by simp, by decide, ?_⟩
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> exact AccessTree.wellFormed_leaf _
  · rw [hospitalPolicy, AccessTree.hasNonzeroIndices_gate_iff]
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨by decide, AccessTree.hasNonzeroIndices_leaf 0⟩
    · refine ⟨by decide, ?_⟩
      rw [AccessTree.hasNonzeroIndices_gate_iff]
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> exact ⟨by decide, AccessTree.hasNonzeroIndices_leaf _⟩

/-- Exact satisfaction characterization for `hospitalPolicy`. -/
theorem hospitalPolicy_satisfies_iff (S : Finset (Fin 4)) :
    hospitalPolicy.Satisfies S ↔ (0 : Fin 4) ∈ S ∧ ((1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S) := by
  have h := AccessTree.satisfies_and_gate_iff S
    ([(1, AccessTree.leaf (0 : Fin 4)),
      (2, AccessTree.gate (Idx := ZMod 7) 1 [(1, .leaf 1), (2, .leaf 2)])])
  simpa [hospitalPolicy, AccessTree.satisfies_or_gate_iff] using h

/-- **Concrete counterexample to literal Section 3.3.2 downward-closed monotonicity
(`paper.md:103`)**: `hospitalPolicy` is well-formed, upward-closed (`Monotone`), satisfied by
`{0, 1}`, and violates `IsDownwardClosed`. -/
theorem counterexample_downwardClosed_policy :
    hospitalPolicy.WellFormed ∧
      Monotone hospitalPolicy.Satisfies ∧
      hospitalPolicy.Satisfies {0, 1} ∧
      ¬ IsDownwardClosed hospitalPolicy.Satisfies := by
  have hsat : hospitalPolicy.Satisfies {0, 1} := by
    rw [hospitalPolicy_satisfies_iff]
    decide
  exact ⟨hospitalPolicy_wellFormed.1, fun _ _ hsub h => hospitalPolicy.satisfies_mono hsub h, hsat,
    not_isDownwardClosed_of_wellFormed hospitalPolicy_wellFormed.1 hsat⟩

end ConcreteCounterexamples

section BLSSignatureAndNonVacuity

/-- **Pairing-based BLS signature scheme** instantiated as a canonical
`Cslib.Crypto.Signature.Scheme` on any finite prime-order `BilinearPairing`:
* `keyGen`: sample uniform `x ∈ ZMod p` and output `(vk = g₁^x, sk = x)`.
* `sign x m`: output `σ = H_msg(m)^x`.
* `verify vk m σ`: check `e(σ, g₁) == e(H_msg(m), vk)`. -/
noncomputable def blsSignatureScheme {p : ℕ} {G₁ G₂ Msg : Type}
    [Fact p.Prime] [CommGroup G₁] [CommGroup G₂] [DecidableEq G₂]
    (bp : BilinearPairing p G₁ G₂) (hashMsg : Msg → G₁) :
    Cslib.Crypto.Signature.Scheme G₁ (ZMod p) Msg G₁ where
  keyGen := do
    let x ← Cslib.ProbComp.uniform (ZMod p)
    pure (gpow p bp.gen x, x)
  sign x m := pure (gpow p (hashMsg m) x)
  verify vk m σ := decide (bp.pair σ bp.gen = bp.pair (hashMsg m) vk)

/-- Verification correctness of `blsSignatureScheme`: every honest signature passes `verify`. -/
theorem blsSignatureScheme_correct {p : ℕ} {G₁ G₂ Msg : Type}
    [Fact p.Prime] [CommGroup G₁] [CommGroup G₂] [DecidableEq G₂]
    (bp : BilinearPairing p G₁ G₂) (hashMsg : Msg → G₁) :
    (blsSignatureScheme bp hashMsg).Correct := by
  intro keys hkeys m σ hσ
  simp only [blsSignatureScheme, Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_uniform,
    Cslib.ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hσ
  rcases hkeys with ⟨x, _, hkx⟩
  subst hkx
  subst hσ
  simp only [blsSignatureScheme, decide_eq_true_eq]
  rw [bp.pair_gpow_left, bp.pair_gpow_right]

/-- Unique-signature soundness of `blsSignatureScheme`: for a key pair `(g₁^x, x)`, verification
accepts `σ` if and only if `σ = H_msg(m)^x`. -/
theorem blsSignatureScheme_verify_iff {p : ℕ} {G₁ G₂ Msg : Type}
    [Fact p.Prime] [CommGroup G₁] [CommGroup G₂] [DecidableEq G₂]
    (bp : BilinearPairing p G₁ G₂) (hashMsg : Msg → G₁) (x : ZMod p) (m : Msg) (σ : G₁) :
    (blsSignatureScheme bp hashMsg).verify (gpow p bp.gen x) m σ = true ↔
      σ = gpow p (hashMsg m) x := by
  simp only [blsSignatureScheme, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := bp.exists_gpow_gen σ
    obtain ⟨b, hb⟩ := bp.exists_gpow_gen (hashMsg m)
    rw [← hb, bp.pair_gpow_left, bp.pair_gpow_left, bp.pair_gpow_right,
      ← gpow_mul (bp.pow_prime_eq_one_G₂ _), bp.pair_gen_gpow_eq_iff] at h
    rw [← hb, ← gpow_mul (bp.pow_prime_eq_one_G₁ _), h, mul_comm]
  · rintro rfl
    rw [bp.pair_gpow_left, bp.pair_gpow_right]

/-- Every key pair `(g₁^x, x)` lies in the support of `(blsSignatureScheme bp hashMsg).keyGen`. -/
theorem mem_support_blsKeyGen {p : ℕ} {G₁ G₂ Msg : Type}
    [Fact p.Prime] [CommGroup G₁] [CommGroup G₂] [DecidableEq G₂]
    (bp : BilinearPairing p G₁ G₂) (hashMsg : Msg → G₁) (x : ZMod p) :
    (gpow p bp.gen x, x) ∈
      (Cslib.ProbComp.eval (blsSignatureScheme bp hashMsg).keyGen).support := by
  simp only [blsSignatureScheme, Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_uniform,
    Cslib.ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  refine ⟨x, ?_, rfl⟩
  rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply]
  simp

/-- The deterministic signature `H_msg(m)^x` lies in the support of `sign x m`. -/
theorem mem_support_blsSign {p : ℕ} {G₁ G₂ Msg : Type}
    [Fact p.Prime] [CommGroup G₁] [CommGroup G₂] [DecidableEq G₂]
    (bp : BilinearPairing p G₁ G₂) (hashMsg : Msg → G₁) (x : ZMod p) (m : Msg) :
    gpow p (hashMsg m) x ∈
      (Cslib.ProbComp.eval ((blsSignatureScheme bp hashMsg).sign x m)).support := by
  simp [blsSignatureScheme, Cslib.ProbComp.eval_pure]

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private def secSeven : SetupSecrets 7 where
  α := 3
  β₁ := 2
  β₂ := 5
  β₁_ne_zero := by decide
  β₂_ne_zero := by decide
  β₁_ne_β₂ := by decide

private noncomputable def witnessQTop : (ZMod 7)[X] :=
  Polynomial.C 6 + Polynomial.C 2 * Polynomial.X

private noncomputable def witnessQRoot : (ZMod 7)[X] :=
  Polynomial.C 1 + Polynomial.C 4 * Polynomial.X

private noncomputable def witnessShareTree : ShareTree 7 (Fin 4) :=
  .gate 2 witnessQRoot
    [ (1, .leaf 0 (Polynomial.C 5)),
      (2, .gate 1 (Polynomial.C 2)
        [ (1, .leaf 1 (Polynomial.C 2)),
          (2, .leaf 2 (Polynomial.C 2)) ]) ]

private theorem degree_linear_lt_two {a b : ZMod 7} :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).degree < (2 : WithBot ℕ) := by
  have h1 : (Polynomial.C a).degree < (2 : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have h2 : (Polynomial.C b * Polynomial.X).degree < (2 : WithBot ℕ) := by
    calc
      (Polynomial.C b * Polynomial.X).degree ≤ (Polynomial.C b).degree + Polynomial.X.degree :=
        Polynomial.degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + (1 : WithBot ℕ) :=
        add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
      _ < (2 : WithBot ℕ) := by decide
  exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt h1 h2)

private theorem witnessShareTree_toAccessTree :
    witnessShareTree.toAccessTree = hospitalPolicy := by
  rw [witnessShareTree, ShareTree.toAccessTree_gate, hospitalPolicy]
  simp [ShareTree.toAccessTree_gate]

private theorem witnessShareTree_valid : witnessShareTree.Valid := by
  rw [witnessShareTree, ShareTree.valid_gate_iff]
  refine ⟨by omega, by simp, by decide, degree_linear_lt_two, ?_⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨?_, ?_⟩
    · rw [ShareTree.valid_leaf_iff]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    · simp only [witnessQRoot, ShareTree.rootSecret_leaf, eval_C, eval_add, eval_mul, eval_X]
      decide
  · refine ⟨?_, ?_⟩
    · rw [ShareTree.valid_gate_iff]
      refine ⟨by omega, by simp, by decide,
        lt_of_le_of_lt Polynomial.degree_C_le (by decide), ?_⟩
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · refine ⟨?_, by simp⟩
        rw [ShareTree.valid_leaf_iff]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      · refine ⟨?_, by simp⟩
        rw [ShareTree.valid_leaf_iff]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    · simp only [witnessQRoot, ShareTree.rootSecret_gate, eval_C, eval_add, eval_mul, eval_X]
      decide

/-- **Unconditional Non-Degenerate Joint-Hypothesis Witness**:
over `canonicalPairing 7` (`p = 7`), there exist valid `SetupSecrets 7` (`α = 3, β₁ = 2, β₂ = 5`),
a pairing-based `Cslib.Crypto.Signature.Scheme` (`blsSignatureScheme`), a valid non-constant
`ShareTree` realizing the 2-level hospital policy `doctor ∧ (radiography ∨ pediatry)`, an honest
signed ciphertext `ct` encrypting nontrivial key `K ≠ 1`, a tampered signature `σBad`, an
authorized doctor key (`{0, 1}`, valid times `{1, 2, 3}`), and an unauthorized key (`{1, 2}`),
such that simultaneously:
1. `sigScheme.Correct` and `st.Valid` and `st.toAccessTree = hospitalPolicy`.
2. `K = symmetricKey pk 6 ≠ 1`.
3. Authorized decryption at valid time `2 ∈ {1, 2, 3}` returns `some K`.
4. Unauthorized decryption with `{1, 2}` returns `none` (`⊥`).
5. Expired-time decryption at `4 ∉ {1, 2, 3}` returns `none` (`⊥`).
6. Tampered-signature decryption returns `none` (`⊥`). -/
theorem protocol_nonvacuity_witness :
    ∃ (sec : SetupSecrets 7)
      (hashAttr : Fin 4 → Multiplicative (ZMod 7))
      (hashVK : Multiplicative (ZMod 7) → Multiplicative (ZMod 7))
      (sigScheme : Cslib.Crypto.Signature.Scheme (Multiplicative (ZMod 7)) (ZMod 7)
        (CiphertextBody 7 (Multiplicative (ZMod 7)) (Fin 4)) (Multiplicative (ZMod 7)))
      (st : ShareTree 7 (Fin 4))
      (ct ctBad : SignedCiphertext 7 (Multiplicative (ZMod 7)) (Fin 4)
        (Multiplicative (ZMod 7)) (Multiplicative (ZMod 7)))
      (skAuth skUnauth : SecretKey (Multiplicative (ZMod 7)) (Fin 4) ℕ),
      sigScheme.Correct ∧
      st.Valid ∧
      st.toAccessTree = hospitalPolicy ∧
      symmetricKey (setup (canonicalPairing 7) sec hashAttr hashVK).1 (6 : ZMod 7) ≠ 1 ∧
      decrypt (canonicalPairing 7) sigScheme
        (setup (canonicalPairing 7) sec hashAttr hashVK).1 skAuth ct 2 =
        some (symmetricKey (setup (canonicalPairing 7) sec hashAttr hashVK).1 (6 : ZMod 7)) ∧
      decrypt (canonicalPairing 7) sigScheme
        (setup (canonicalPairing 7) sec hashAttr hashVK).1 skUnauth ct 2 = none ∧
      decrypt (canonicalPairing 7) sigScheme
        (setup (canonicalPairing 7) sec hashAttr hashVK).1 skAuth ct 4 = none ∧
      decrypt (canonicalPairing 7) sigScheme
        (setup (canonicalPairing 7) sec hashAttr hashVK).1 skAuth ctBad 2 = none := by
  set bp := canonicalPairing 7
  set hashAttr : Fin 4 → Multiplicative (ZMod 7) := fun i => Multiplicative.ofAdd (i.1 + 1)
  set hashVK : Multiplicative (ZMod 7) → Multiplicative (ZMod 7) := fun v => v
  set hashMsg : CiphertextBody 7 (Multiplicative (ZMod 7)) (Fin 4) → Multiplicative (ZMod 7) :=
    fun b => b.C₁ * Multiplicative.ofAdd 1
  set sigScheme := blsSignatureScheme bp hashMsg
  set pk := (setup bp secSeven hashAttr hashVK).1
  set mk := (setup bp secSeven hashAttr hashVK).2
  set xSig : ZMod 7 := 3
  set vk := gpow 7 bp.gen xSig
  set body := encryptBody bp pk vk 6 (witnessQTop.eval 2) 1 2 witnessShareTree
  set σ := gpow 7 (hashMsg body) xSig
  set σBad := σ * bp.gen
  set validTimes : Finset ℕ := {1, 2, 3}
  set skAuth := keyGen bp pk mk {0, 1} validTimes 4 (fun i => (i.1 : ZMod 7) + 1)
  set skUnauth := keyGen bp pk mk {1, 2} validTimes 5 (fun i => (i.1 : ZMod 7) + 2)
  refine ⟨secSeven, hashAttr, hashVK, sigScheme, witnessShareTree,
    ⟨body, vk, σ⟩, ⟨body, vk, σBad⟩, skAuth, skUnauth, ?_, witnessShareTree_valid,
    witnessShareTree_toAccessTree, ?_, ?_, ?_, ?_, ?_⟩
  · exact blsSignatureScheme_correct bp hashMsg
  · rw [symmetricKey_setup]
    intro h
    have h0 : secSeven.α * (6 : ZMod 7) = 0 := by
      have h' : gpow 7 (bp.pair bp.gen bp.gen) (secSeven.α * 6) =
          gpow 7 (bp.pair bp.gen bp.gen) 0 := by
        simpa using h
      exact bp.pair_gen_gpow_injective h'
    exact absurd h0 (by decide)
  · have hsatAuth : witnessShareTree.toAccessTree.Satisfies {0, 1} := by
      rw [witnessShareTree_toAccessTree, hospitalPolicy_satisfies_iff]
      decide
    exact decrypt_honest_signed_eq_some bp sigScheme (blsSignatureScheme_correct bp hashMsg)
      secSeven hashAttr hashVK {0, 1} validTimes 4 6 (fun i => (i.1 : ZMod 7) + 1)
      vk xSig σ 2 1 2 (by decide) witnessQTop degree_linear_lt_two (by simp [witnessQTop])
      witnessShareTree witnessShareTree_valid
      (by
        simp only [witnessShareTree, ShareTree.rootSecret_gate, witnessQRoot, witnessQTop,
          eval_add, eval_mul, eval_C, eval_X]
        decide)
      (mem_support_blsKeyGen bp hashMsg xSig) (mem_support_blsSign bp hashMsg xSig body)
      (by decide) hsatAuth
  · have hunsat : ¬ witnessShareTree.toAccessTree.Satisfies {1, 2} := by
      rw [witnessShareTree_toAccessTree, hospitalPolicy_satisfies_iff]
      decide
    exact decrypt_eq_none_of_not_satisfies bp sigScheme secSeven hashAttr hashVK
      {1, 2} validTimes 5 6 (witnessQTop.eval 2) (fun i => (i.1 : ZMod 7) + 2)
      vk σ 2 1 2 witnessShareTree witnessShareTree_valid hunsat
  · exact decrypt_eq_none_of_not_mem_validTimes bp sigScheme pk skAuth ⟨body, vk, σ⟩ 4
      (by simp [skAuth, validTimes])
  · have hbadSig : sigScheme.verify vk body σBad = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      rw [blsSignatureScheme_verify_iff] at h
      have hgen : bp.gen = 1 := by
        have h1 : σ * bp.gen = σ * 1 := by
          rw [mul_one]
          exact h
        exact mul_left_cancel h1
      exact bp.gen_ne_one hgen
    exact decrypt_eq_none_of_verify_false bp sigScheme pk skAuth ⟨body, vk, σBad⟩ 2 hbadSig

end BLSSignatureAndNonVacuity

end Papers.arxiv_2011_06211
