module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Lemonnier, John van de Wetering,
   Aleks Kissinger, "Hypergraph Simplification: Linking the Path-sum Approach to the
   ZH-calculus", arXiv:2003.13564, https://arxiv.org/abs/2003.13564, DOI:
   https://doi.org/10.4204/EPTCS.340.10. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2003_13564.ZHDiagram
public import Papers.arxiv_2003_13564.HypergraphNormalForm
public import Papers.arxiv_2003_13564.Bijection
public import Papers.arxiv_2003_13564.GraphOps
public import Papers.arxiv_2003_13564.HyperPivot
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix B Toffoli–CNOT Example and Joint Non-Vacuity Witness

This module formalizes the Appendix B (`sec:example-hpivot`, `main.tex:1170-1189`) Toffoli–CNOT
identity circuit simplification example—both as a `Cslib.Quantum.Circuit` built directly from
`Cslib.Quantum.Gate.toffoli` and `Cslib.Quantum.Gate.cnot`, and as a hypergraph-like ZH-diagram
reduced via `(HS2)`, `(RHP)`, and `(M)`—together with a non-degenerate intended-domain
non-vacuity witness inhabiting the main structures and theorems of the paper simultaneously.

## Main definitions

* `Papers.arxiv_2003_13564.toffoliCnotCircuit`:
  4-qubit Toffoli–CNOT circuit on `Cslib.Quantum.Gate.{toffoli,cnot}`.
* `Papers.arxiv_2003_13564.toffoliCnotZHDiag`:
  Corresponding hypergraph-like ZH-diagram after `(HS2)` cancellation on the target qubit.

## Main results

* `Papers.arxiv_2003_13564.toffoli_cnot_zh_reduces_to_id`:
  The Toffoli–CNOT ZH-diagram reduces via `(RHP)`, `(M)`, and `(HS2)` to the 4-qubit identity.
* `Papers.arxiv_2003_13564.toffoliCnotCircuit_run_eq_ket`:
  The `Cslib.Quantum.Circuit` evaluates to the identity on every computational basis state `ket x`.
* `Papers.arxiv_2003_13564.nonvacuity_witness_hyper_pivot`:
  Joint non-degenerate witness inhabiting `HypergraphZHData`, `SimpleGraph` pivoting, and
  `thm_fourier_hyper_pivot` simultaneously.
-/

public section

namespace Papers.arxiv_2003_13564

open Cslib Finset BigOperators Matrix

/-! ### Appendix B (`sec:example-hpivot`, `main.tex:1170-1189`):
Toffoli–CNOT Identity Circuit Simplified via `(HS2)`, `(RHP)`, and `(M)` -/

/-- A 4-qubit Toffoli–CNOT circuit `CX(1→2) ∘ CCX(0,2→3) ∘ CX(1→2) ∘ CCX(0,2→3) ∘ CCX(0,1→3)`
constructed directly from `Cslib.Quantum.Gate.toffoli` and `Cslib.Quantum.Gate.cnot`
(illustrating Appendix B `sec:example-hpivot`). -/
@[expose] noncomputable def toffoliCnotCircuit : Cslib.Quantum.Circuit 4 :=
  [ Cslib.Quantum.PlacedGate.mk 3 Cslib.Quantum.Gate.toffoli
      ⟨![(0 : Fin 4), 1, 3], by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢⟩,
    Cslib.Quantum.PlacedGate.mk 3 Cslib.Quantum.Gate.toffoli
      ⟨![(0 : Fin 4), 2, 3], by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢⟩,
    Cslib.Quantum.PlacedGate.mk 2 Cslib.Quantum.Gate.cnot
      ⟨![(1 : Fin 4), 2], by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢⟩,
    Cslib.Quantum.PlacedGate.mk 3 Cslib.Quantum.Gate.toffoli
      ⟨![(0 : Fin 4), 2, 3], by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢⟩,
    Cslib.Quantum.PlacedGate.mk 2 Cslib.Quantum.Gate.cnot
      ⟨![(1 : Fin 4), 2], by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢⟩ ]

/-- Hypergraph-like ZH-diagram of `toffoliCnotCircuit` (after `(HS2)` cancels adjacent Hadamards
on target qubit 3), with 4 input spiders `(a, b, c, d)`, 2 output spiders `(c_out, d_out)`, and
3 internal spiders `(u_1, c_1, u_2)` (scalar `1/4`, matching the two internal Hadamard sums
plus the normalized X-spider for the second CNOT). -/
@[expose] noncomputable def toffoliCnotZHDiag : ZHDiagram 4 4 where
  numWires := 9
  -- Wires: 0=a, 1=b, 2=c, 3=d, 4=u1 (H on d), 5=c1 (mid c after CX), 6=u2 (mid CX),
  --        7=c2 (out c after 2nd CX), 8=d_out (after final H on d).
  inWire := ![0, 1, 2, 3]
  outWire := ![0, 1, 7, 8]
  nodes := [
    .hBox (1 / 4 : ℂ) [],
    -- CCX(0,1→3) and CCX(0,2→3) share H on d (wire 4) after (HS2) cancellation.
    .hBox (-1) [3, 4],
    .hBox (-1) [0, 1, 4],
    .hBox (-1) [0, 2, 4],
    -- CX(1→2): internal spider u2=6 between c=2 and c1=5 with control b=1.
    .hBox (-1) [2, 6],
    .hBox (-1) [1, 6],
    .hBox (-1) [5, 6],
    -- Third CCX(0,2→3) uses c1=5 on the same wire 4 (after (HS2)), then H to d_out=8.
    .hBox (-1) [0, 5, 4],
    .hBox (-1) [4, 8],
    -- Second CX(1→2): represented via an X-spider on `(c1=5, b=1, c2=7)`.
    .xSpider [5, 1, 7]
  ]

private theorem forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Appendix B (`sec:example-hpivot`, `main.tex:1170-1189`):
the Toffoli–CNOT ZH-diagram reduces via `(RHP)`, `(M)`, and `(HS2)` (eliminating internal spider
pairs `(u_2, c_1)` and `(u_1, d_out)`) to the 4-qubit identity matrix, matching
`toffoliCnotCircuit`. -/
theorem toffoli_cnot_zh_reduces_to_id :
    toffoliCnotZHDiag.eval = (1 : Matrix (BitString 4) (BitString 4) ℂ) := by
  classical
  ext out inp
  dsimp only [toffoliCnotZHDiag]
  rw [ZHDiagram.eval_apply]
  rw [Matrix.one_apply]
  have hEq : (out = inp) ↔ out 0 = inp 0 ∧ out 1 = inp 1 ∧ out 2 = inp 2 ∧ out 3 = inp 3 := by
    rw [funext_iff, forall_fin_four]
  simp_rw [hEq]
  by_cases h01 : out 0 = inp 0 ∧ out 1 = inp 1
  · -- Fix boundary wires `0, 1, 2, 3, 7, 8`; sum over internal wires `4 (u1), 5 (c1), 6 (u2)`.
    let mk9 (u1 c1 u2 : Bool) : BitString 9 :=
      ![inp 0, inp 1, inp 2, inp 3, u1, c1, u2, out 2, out 3]
    have hfilt : ∀ a : BitString 9,
        ((∀ i : Fin 4, a (![0, 1, 2, 3] i) = inp i) ∧
         (∀ j : Fin 4, a (![0, 1, 7, 8] j) = out j)) ↔
        a = mk9 (a 4) (a 5) (a 6) := by
      intro a
      rw [forall_fin_four, forall_fin_four, funext_iff]
      constructor
      · rintro ⟨⟨hi0, hi1, hi2, hi3⟩, ⟨_, _, ho2, ho3⟩⟩ w
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val] at hi0 hi1 hi2 hi3 ho2 ho3
        fin_cases w <;> simp [mk9, hi0, hi1, hi2, hi3, ho2, ho3]
      · intro h
        exact ⟨⟨by simpa [mk9] using h 0, by simpa [mk9] using h 1,
                by simpa [mk9] using h 2, by simpa [mk9] using h 3⟩,
               ⟨by simpa [mk9, h01.1] using h 0, by simpa [mk9, h01.2] using h 1,
                by simpa [mk9] using h 7, by simpa [mk9] using h 8⟩⟩
    have hbi :
        (∑ a : BitString 9,
          if (∀ i : Fin 4, a (![0, 1, 2, 3] i) = inp i) ∧
             (∀ j : Fin 4, a (![0, 1, 7, 8] j) = out j)
          then (toffoliCnotZHDiag.nodes.map fun v ↦ v.weight a).prod
          else 0) =
        ∑ p : Bool × Bool × Bool,
          (toffoliCnotZHDiag.nodes.map fun v ↦ v.weight (mk9 p.1 p.2.1 p.2.2)).prod := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_nbij (fun p : Bool × Bool × Bool ↦ mk9 p.1 p.2.1 p.2.2) ?_ ?_ ?_ ?_
      · intro p _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hfilt]; funext w; fin_cases w <;> rfl
      · intro p₁ _ p₂ _ h
        ext
        · simpa [mk9] using congrFun h 4
        · simpa [mk9] using congrFun h 5
        · simpa [mk9] using congrFun h 6
      · intro a ha
        rw [Finset.mem_coe, Finset.mem_filter] at ha
        exact ⟨(a 4, a 5, a 6), Finset.mem_coe.mpr (Finset.mem_univ _), ((hfilt a).mp ha.2).symm⟩
      · intro _ _; rfl
    change (∑ a : BitString 9,
        if (∀ i : Fin 4, a (![0, 1, 2, 3] i) = inp i) ∧
           (∀ j : Fin 4, a (![0, 1, 7, 8] j) = out j)
        then (toffoliCnotZHDiag.nodes.map fun v ↦ v.weight a).prod
        else 0) = _
    rw [hbi, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    -- Step 1: factor node weights cleanly into `u1`-, `u2`-, and X-spider parts.
    have hstep : ∀ u1 c1 u2 : Bool,
        (toffoliCnotZHDiag.nodes.map fun v ↦ v.weight (mk9 u1 c1 u2)).prod =
        ((1 / 4 : ℂ) *
         (negOneBit (u1 && inp 3) * negOneBit (u1 && out 3)) *
         (negOneBit (u1 && inp 0 && inp 1) * negOneBit (u1 && inp 2 && inp 0) *
          negOneBit (u1 && c1 && inp 0)) *
         (if Bool.xor (Bool.xor c1 (inp 1)) (out 2) = false then 1 else 0)) *
        (negOneBit (u2 && inp 2) * negOneBit (u2 && inp 1) * negOneBit (u2 && c1)) := by
      intro u1 c1 u2
      have hm0 : mk9 u1 c1 u2 0 = inp 0 := rfl
      have hm1 : mk9 u1 c1 u2 1 = inp 1 := rfl
      have hm2 : mk9 u1 c1 u2 2 = inp 2 := rfl
      have hm3 : mk9 u1 c1 u2 3 = inp 3 := rfl
      have hm4 : mk9 u1 c1 u2 4 = u1 := rfl
      have hm5 : mk9 u1 c1 u2 5 = c1 := rfl
      have hm6 : mk9 u1 c1 u2 6 = u2 := rfl
      have hm7 : mk9 u1 c1 u2 7 = out 2 := rfl
      have hm8 : mk9 u1 c1 u2 8 = out 3 := rfl
      simp only [toffoliCnotZHDiag, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one]
      have hw0 : (ZHNode.hBox (1 / 4 : ℂ) []).weight (mk9 u1 c1 u2) = 1 / 4 := by
        simp [ZHNode.weight_hBox]
      have hw1 : (ZHNode.hBox (-1) [3, 4]).weight (mk9 u1 c1 u2) = negOneBit (u1 && inp 3) := by
        simp only [ZHNode.weight_hBox, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, hm3, hm4]
        cases u1 <;> cases inp 3 <;> simp
      have hw2 : (ZHNode.hBox (-1) [0, 1, 4]).weight (mk9 u1 c1 u2) =
          negOneBit (u1 && inp 0 && inp 1) := by
        simp only [ZHNode.weight_hBox, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, hm0, hm1, hm4]
        cases u1 <;> cases inp 0 <;> cases inp 1 <;> simp
      have hw3 : (ZHNode.hBox (-1) [0, 2, 4]).weight (mk9 u1 c1 u2) =
          negOneBit (u1 && inp 2 && inp 0) := by
        simp only [ZHNode.weight_hBox, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, hm0, hm2, hm4]
        cases u1 <;> cases inp 0 <;> cases inp 2 <;> simp
      have hw4 : (ZHNode.hBox (-1) [2, 6]).weight (mk9 u1 c1 u2) = negOneBit (u2 && inp 2) := by
        simp only [ZHNode.weight_hBox, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, hm2, hm6]
        cases u2 <;> cases inp 2 <;> simp
      have hw5 : (ZHNode.hBox (-1) [1, 6]).weight (mk9 u1 c1 u2) = negOneBit (u2 && inp 1) := by
        simp only [ZHNode.weight_hBox, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, hm1, hm6]
        cases u2 <;> cases inp 1 <;> simp
      have hw6 : (ZHNode.hBox (-1) [5, 6]).weight (mk9 u1 c1 u2) = negOneBit (u2 && c1) := by
        simp only [ZHNode.weight_hBox, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, hm5, hm6]
        cases u2 <;> cases c1 <;> simp
      have hw7 : (ZHNode.hBox (-1) [0, 5, 4]).weight (mk9 u1 c1 u2) =
          negOneBit (u1 && c1 && inp 0) := by
        simp only [ZHNode.weight_hBox, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, hm0, hm5, hm4]
        cases u1 <;> cases c1 <;> cases inp 0 <;> simp
      have hw8 : (ZHNode.hBox (-1) [4, 8]).weight (mk9 u1 c1 u2) = negOneBit (u1 && out 3) := by
        simp only [ZHNode.weight_hBox, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, hm4, hm8]
        cases u1 <;> cases out 3 <;> simp
      have hw9 : (ZHNode.xSpider [5, 1, 7]).weight (mk9 u1 c1 u2) =
          if Bool.xor (Bool.xor c1 (inp 1)) (out 2) = false then 1 else 0 := by
        simp only [ZHNode.weight_xSpider, List.foldl_cons, List.foldl_nil, Bool.false_xor, hm5, hm1,
          hm7]
      rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9]
      ring
    simp_rw [hstep, ← Finset.mul_sum]
    -- Step 2: evaluate the `u2` sum (RHP forces `c1 = inp 2 ^^ inp 1`, scalar `2`).
    have hu2 : ∀ c1 : Bool,
        (∑ u2 : Bool, negOneBit (u2 && inp 2) * negOneBit (u2 && inp 1) * negOneBit (u2 && c1)) =
        if c1 = Bool.xor (inp 2) (inp 1) then 2 else 0 := by
      intro c1
      rw [Fintype.sum_bool]
      cases c1 <;> cases inp 1 <;> cases inp 2 <;> simp <;> norm_num
    -- Step 3: cancel the three `inp 0` hyperedges (`(M)`) and simplify the X-spider condition.
    have hcancel : ∀ u1 : Bool,
        negOneBit (u1 && inp 0 && inp 1) * negOneBit (u1 && inp 2 && inp 0) *
          negOneBit (u1 && Bool.xor (inp 2) (inp 1) && inp 0) = 1 := by
      intro u1
      cases u1 <;> cases inp 0 <;> cases inp 1 <;> cases inp 2 <;> simp
    have hxor : (Bool.xor (Bool.xor (Bool.xor (inp 2) (inp 1)) (inp 1)) (out 2) = false) ↔
        out 2 = inp 2 := by
      cases inp 1 <;> cases inp 2 <;> cases out 2 <;> decide
    have hsum_c1 : ∀ u1 : Bool,
        (∑ c1 : Bool,
          ((1 / 4 : ℂ) *
           (negOneBit (u1 && inp 3) * negOneBit (u1 && out 3)) *
           (negOneBit (u1 && inp 0 && inp 1) * negOneBit (u1 && inp 2 && inp 0) *
            negOneBit (u1 && c1 && inp 0)) *
           (if Bool.xor (Bool.xor c1 (inp 1)) (out 2) = false then 1 else 0)) *
          (∑ u2 : Bool,
            negOneBit (u2 && inp 2) * negOneBit (u2 && inp 1) * negOneBit (u2 && c1))) =
        ((1 / 4 : ℂ) * (if out 2 = inp 2 then 1 else 0) * 2) *
          (negOneBit (u1 && inp 3) * negOneBit (u1 && out 3)) := by
      intro u1
      simp_rw [hu2]
      rw [Finset.sum_eq_single (Bool.xor (inp 2) (inp 1))]
      · simp only [↓reduceIte, hcancel u1, mul_one, if_congr hxor rfl rfl]
        ring
      · intro c1 _ hc1
        simp [hc1]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum_c1, ← Finset.mul_sum]
    -- Step 4: evaluate the `u1` sum (`(HS2)` forces `out 3 = inp 3`, scalar `2`).
    have hu1 : (∑ u1 : Bool, negOneBit (u1 && inp 3) * negOneBit (u1 && out 3)) =
        if out 3 = inp 3 then 2 else 0 := by
      rw [Fintype.sum_bool]
      cases inp 3 <;> cases out 3 <;> simp <;> norm_num
    rw [hu1]
    by_cases h2 : out 2 = inp 2 <;> by_cases h3 : out 3 = inp 3 <;>
      simp [h01.1, h01.2, h2, h3]
    norm_num
  · have hzero : ∀ a : BitString 9,
        ¬((∀ i : Fin 4, a (![0, 1, 2, 3] i) = inp i) ∧
          (∀ j : Fin 4, a (![0, 1, 7, 8] j) = out j)) := by
      intro a ⟨hi, ho⟩
      exact h01 ⟨(ho 0).symm.trans (hi 0), (ho 1).symm.trans (hi 1)⟩
    have hnot : ¬(out 0 = inp 0 ∧ out 1 = inp 1 ∧ out 2 = inp 2 ∧ out 3 = inp 3) :=
      fun ⟨h0, h1, _, _⟩ ↦ h01 ⟨h0, h1⟩
    simp [hzero, hnot]

private theorem placed_toffoli_eval_ket {n : ℕ} (f : Fin 3 → Fin n) (hf : Function.Injective f)
    (x : BitString n) :
    (Cslib.Quantum.PlacedGate.mk 3 Cslib.Quantum.Gate.toffoli ⟨f, hf⟩).eval
      (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x (f 2) (x (f 2) ^^ (x (f 0) && x (f 1)))) := by
  dsimp only [Cslib.Quantum.Gate.toffoli, Cslib.Quantum.Gate.ofInvolutive]
  rw [Cslib.Quantum.PlacedGate.eval_ofPerm_ket]
  congr 1
  apply (Cslib.Quantum.splitEquiv ⟨f, hf⟩).injective
  apply Prod.ext
  · rw [Equiv.apply_symm_apply]
    funext i
    rw [Cslib.Quantum.splitEquiv_apply_fst]
    dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, Function.comp_apply]
    fin_cases i
    · simp [hf.ne (by decide : (0 : Fin 3) ≠ 2)]
    · simp [hf.ne (by decide : (1 : Fin 3) ≠ 2)]
    · simp
  · rw [Equiv.apply_symm_apply]
    funext ⟨j, hj⟩
    rw [Cslib.Quantum.splitEquiv_apply_snd, Cslib.Quantum.splitEquiv_apply_snd]
    have hne : j ≠ f 2 := fun h ↦ hj ⟨2, h.symm⟩
    simp [hne]

private theorem placed_cnot_eval_ket {n : ℕ} (f : Fin 2 → Fin n) (hf : Function.Injective f)
    (x : BitString n) :
    (Cslib.Quantum.PlacedGate.mk 2 Cslib.Quantum.Gate.cnot ⟨f, hf⟩).eval
      (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x (f 1) (x (f 1) ^^ x (f 0))) := by
  dsimp only [Cslib.Quantum.Gate.cnot, Cslib.Quantum.Gate.ofInvolutive]
  rw [Cslib.Quantum.PlacedGate.eval_ofPerm_ket]
  congr 1
  apply (Cslib.Quantum.splitEquiv ⟨f, hf⟩).injective
  apply Prod.ext
  · rw [Equiv.apply_symm_apply]
    funext i
    rw [Cslib.Quantum.splitEquiv_apply_fst]
    dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, Function.comp_apply]
    fin_cases i
    · simp [hf.ne (by decide : (0 : Fin 2) ≠ 1)]
    · simp
  · rw [Equiv.apply_symm_apply]
    funext ⟨j, hj⟩
    rw [Cslib.Quantum.splitEquiv_apply_snd, Cslib.Quantum.splitEquiv_apply_snd]
    have hne : j ≠ f 1 := fun h ↦ hj ⟨1, h.symm⟩
    simp [hne]

/-- The 4-qubit Toffoli–CNOT circuit `toffoliCnotCircuit` evaluates to the identity on every
computational basis state `ket x` (`Cslib.Quantum.Circuit.run`). -/
theorem toffoliCnotCircuit_run_eq_ket (x : BitString 4) :
    Cslib.Quantum.Circuit.run toffoliCnotCircuit x = Cslib.Quantum.ket x := by
  simp only [Cslib.Quantum.Circuit.run, toffoliCnotCircuit, Cslib.Quantum.Circuit.eval_cons,
    Cslib.Quantum.Circuit.eval_nil, placed_toffoli_eval_ket, placed_cnot_eval_ket]
  congr 1
  refine funext (forall_fin_four.mpr ⟨?_, ?_, ?_, ?_⟩)
  · simp
  · simp
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Function.update_apply, Fin.reduceEq, ↓reduceIte]
    cases x 1 <;> cases x 2 <;> rfl
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Function.update_apply, Fin.reduceEq, ↓reduceIte]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl

/-! ### Non-Degenerate Intended-Domain Non-Vacuity Witnesses -/

/-- Non-degenerate witness inhabiting `HypergraphZHData`, `SimpleGraph` pivoting, and
`thm_fourier_hyper_pivot` simultaneously on `4` boundary spiders with overlapping hyperedges
and non-trivial phases $\pi/4, \pi/3$. -/
theorem nonvacuity_witness_hyper_pivot :
    ∃ (D : HypergraphZHData 2 2) (G : SimpleGraph (Fin 4)),
      D.spiders = 4 ∧ D.hboxes = 2 ∧ D.toZHDiagram.IsHypergraphLike ∧
      G.Adj 0 1 ∧ pivot G 0 1 = pivot G 1 0 ∧
      (fhpLHS 4 2 2 ![({0, 1} : Finset (Fin 4)), {1, 2}] ![({2, 3} : Finset (Fin 4)), {0, 3}]
        (fun j ↦ Complex.exp (Complex.I * (![Real.pi / 4, Real.pi / 3] j)))).eval =
      (fhpRHS 4 2 2 ![({0, 1} : Finset (Fin 4)), {1, 2}] ![({2, 3} : Finset (Fin 4)), {0, 3}]
        (fun j b ↦ ZHDiagram.chiExp (![Real.pi / 4, Real.pi / 3] j) b)).eval := by
  let D : HypergraphZHData 2 2 :=
    { spiders := 4
      hboxes := 2
      conn := ![({0, 1, 2} : Finset (Fin 4)), {1, 2, 3}]
      phase := ![Real.pi / 4, Real.pi / 3]
      inFn := ![0, 1]
      outFn := ![2, 3]
      conn_injective := by
        intro i j h
        fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
      phase_pos := fun j ↦ by
        fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          positivity
      phase_lt_two_pi := fun j ↦ by
        fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          linarith [Real.pi_pos] }
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b : Fin 4 ↦
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3)
  have hadj : G.Adj 0 1 := by
    rw [SimpleGraph.fromRel_adj]
    exact ⟨by decide, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  refine ⟨D, G, rfl, rfl, D.toZHDiagram_isHypergraphLike, hadj, pivot_symm G hadj, ?_⟩
  exact thm_fourier_hyper_pivot 4 2 2 ![({0, 1} : Finset (Fin 4)), {1, 2}]
    ![({2, 3} : Finset (Fin 4)), {0, 3}] ![Real.pi / 4, Real.pi / 3]

end Papers.arxiv_2003_13564
