module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Al-Najjar, Walid Ben-Ameur, Jeremie
   Leguay, "On the Approximability of Robust Network Design", arXiv:2009.12291,
   https://arxiv.org/abs/2009.12291, DOI: https://doi.org/10.1016/j.tcs.2021.01.026. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_12291.RecursiveGadgetDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Certificates for the Recursive Gadget `G_γ` (`arXiv:2009.12291`)

This module proves uniform encoding-size bounds and `ComputableInPolyTime` certificates for
`compact3CNFOfCNF`, `stepGadget`, `toEncodedInstance`, and `gadgetReduction γ`, as well as the
universal `O(|V(G_γ)|^7)` polytope encoding-size bound for fixed `γ ≥ 1`.

## Main results

* `Papers.«arxiv-2009.12291».length_encGadgetState_iterate_le`: uniform encoding-size bound across
  all iterates `k ≤ γ`, yielding both `polytopeEncodingSize ≤ C * |V(G_γ)| ^ 7` and the
  `O((3m+1)^(3γ+4))` bound for variable `γ(m)`.
* `Papers.«arxiv-2009.12291».computableInPolyTime_compact3CNFOfCNF`,
  `Papers.«arxiv-2009.12291».computableInPolyTime_stepGadget`,
  `Papers.«arxiv-2009.12291».computableInPolyTime_toEncodedInstance`,
  `Papers.«arxiv-2009.12291».computableInPolyTime_gadgetReduction`: polynomial-time certificates.
* `Papers.«arxiv-2009.12291».polytopeEncodingSize_gadgetReduction_le`: `O(|V(G_γ)|^7)` polytope
  encoding-size bound.
-/

public section

namespace Papers.arxiv_2009_12291

open PaperLib PaperLib.RobustNetwork Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

private theorem listCons' {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {hd : γ → α} {tl : γ → List α}
    (hhd : ComputableInPolyTime hd encIn encA)
    (htl : ComputableInPolyTime tl encIn (encList encA)) :
    ComputableInPolyTime (fun x => hd x :: tl x) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (hhd.prod htl)

private theorem listAppend' {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l1 l2 : γ → List α}
    (hl1 : ComputableInPolyTime l1 encIn (encList encA))
    (hl2 : ComputableInPolyTime l2 encIn (encList encA)) :
    ComputableInPolyTime (fun x => l1 x ++ l2 x) encIn (encList encA) :=
  (ComputableInPolyTime.listAppend encA).comp (hl1.prod hl2)

theorem length_encIntBin_le (z : ℤ) :
    (encIntBin z).length ≤ 2 * z.natAbs.size + 4 := by
  have h1 := length_encIntBin z
  omega

/-- Growth bound on every field and the full binary encoding of `iterateGadget F k` for `k ≤ γ`,
with an explicit universal constant `100000`. -/
theorem length_encGadgetState_iterate_le (F : Compact3CNF) (hm : 2 ≤ F.clauses.length)
    (hr : F.numVars ≤ 3 * F.clauses.length) (γ : ℕ) :
    ∀ k ≤ γ,
      (encGadgetState (iterateGadget F k)).length ≤
        100000 * (3 * F.clauses.length + 1) ^ (3 * γ + 4) := by
  set m := F.clauses.length
  set r := F.numVars
  set B := 3 * m + 1
  have hB_pos : 1 ≤ B := by omega
  have hsizes : ∀ k,
      let G := iterateGadget F k
      G.commodities.length ≤ B ^ k ∧
      G.numAux ≤ (6 * m + 1) * B ^ k ∧
      G.constraints.length ≤ (18 * m + 1) * B ^ k ∧
      (∀ c ∈ G.constraints, ∀ z ∈ c.coeffs, z.natAbs ≤ max pcpGapDen (m ^ k)) := by
    intro k
    induction k with
    | zero =>
        refine ⟨by simp, by simp, by simp, ?_⟩
        intro c hc z hz
        simp only [iterateGadget_zero, baseGadget_constraints, List.mem_singleton] at hc
        subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> (rw [pcpGapDen_eq]; omega)
    | succ k ih =>
        obtain ⟨hH, hA, hC, hZ⟩ := ih
        set G := iterateGadget F k
        have hstep_eq : iterateGadget F (k + 1) = stepGadget F G := iterateGadget_succ F k
        rw [hstep_eq]
        have hH' : (stepGadget F G).commodities.length = 1 + 3 * m * G.commodities.length :=
          stepGadget_commodities_length F G
        have hA' : (stepGadget F G).numAux = 1 + 2 * r + 3 * m * G.numAux := rfl
        have hC' : (stepGadget F G).constraints.length ≤
          1 + 18 * m + 3 * m * G.constraints.length := by
          rw [stepGadget_constraints]
          simp only [List.length_cons, List.length_nil, List.length_append, List.length_map,
            List.length_range, List.length_flatMap]
          have hlit : ((List.range r).map fun _ => 2).sum = 2 * r := by
            rw [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]; ring
          have hbind : ((List.range m).map fun _ => ((List.range 3).map fun _ => 2).sum).sum =
            6 * m := by
            simp [List.map_const', List.sum_replicate]; ring
          have hlift : ((List.range (3 * m)).map fun _ => G.constraints.length).sum =
              3 * m * G.constraints.length := by
            rw [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
          change 2 * r + ((List.range r).map fun _ => 2).sum +
              ((List.range m).map fun _ => ((List.range 3).map fun _ => 2).sum).sum +
              ((List.range (3 * m)).map fun _ => G.constraints.length).sum + 1 ≤
              1 + 18 * m + 3 * m * G.constraints.length
          rw [hlit, hbind, hlift]; omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hH', pow_succ, mul_comm (B ^ k) B]
          have : 1 + 3 * m * B ^ k ≤ (3 * m + 1) * B ^ k := by
            have := Nat.one_le_pow k B hB_pos; nlinarith
          exact (Nat.add_le_add_left (Nat.mul_le_mul_left (3 * m) hH) 1).trans this
        · rw [hA', pow_succ, mul_comm (B ^ k) B]
          have h1 : 1 + 2 * r ≤ 6 * m + 1 := by omega
          have h2 : (6 * m + 1) + 3 * m * ((6 * m + 1) * B ^ k) ≤
            (6 * m + 1) * ((3 * m + 1) * B ^ k) := by
            have := Nat.one_le_pow k B hB_pos; nlinarith
          exact (Nat.add_le_add h1 (Nat.mul_le_mul_left (3 * m) hA)).trans h2
        · refine hC'.trans ?_
          rw [pow_succ, mul_comm (B ^ k) B]
          have h1 : 1 + 18 * m + 3 * m * ((18 * m + 1) * B ^ k) ≤
            (18 * m + 1) * ((3 * m + 1) * B ^ k) := by
            have := Nat.one_le_pow k B hB_pos; nlinarith
          exact (Nat.add_le_add_left (Nat.mul_le_mul_left (3 * m) hC) _).trans h1
        · intro c hc z hz
          have hsparse_bound : ∀ len (ents : List (ℕ × ℤ)) (M : ℕ),
              (ents.map fun p => p.2.natAbs).sum ≤ M →
              ∀ w ∈ sparseRow len ents, w.natAbs ≤ M := by
            intro len ents M hM w hw
            rw [sparseRow_eq] at hw
            simp only [List.mem_map] at hw
            obtain ⟨col, _, rfl⟩ := hw
            have hgen : ∀ (es : List (ℕ × ℤ)) (acc : ℤ),
                (es.foldl (fun a p => if p.1 = col then a + p.2 else a) acc).natAbs ≤
                acc.natAbs + (es.map fun p => p.2.natAbs).sum := by
              intro es
              induction es with
              | nil => intro acc; simp
              | cons p ps ihs =>
                  intro acc
                  simp only [List.foldl_cons, List.map_cons, List.sum_cons]
                  refine (ihs _).trans ?_
                  split_ifs
                  · have := Int.natAbs_add_le acc p.2; omega
                  · omega
            simpa using (hgen ents 0).trans (by omega)
          have hmpow_eq : G.mPow = m ^ k := (iterateGadget_invariants F k).2.2.1
          rw [stepGadget_constraints] at hc
          simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
            List.mem_range, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | (((⟨t, _, rfl⟩ | ⟨t, _, rfl | rfl⟩) | ⟨i, _, j, _, rfl | rfl⟩) |
              ⟨idx, _, c0, hc0, rfl⟩)
          · rw [sparseRow_eq] at hz
            simp only [List.mem_map] at hz
            obtain ⟨col, _, rfl⟩ := hz
            have hne0 : (0 : ℕ) ≠ 1 + 3 * m * G.commodities.length := by omega
            simp only [List.foldl_cons, List.foldl_nil, zero_add]
            split_ifs with h1 h2
            · exact absurd (h2.trans h1.symm) hne0
            · simp only [zero_add, Int.natAbs_neg, Int.natAbs_natCast, hmpow_eq,
                pow_succ, mul_comm (m ^ k) m]
              exact le_max_right pcpGapDen (m * m ^ k)
            · simp only [Int.natAbs_natCast]; exact le_max_left pcpGapDen (m ^ (k + 1))
            · simp
          · refine hsparse_bound _ _ _ ?_ z hz; simp [pcpGapDen_eq]
          · refine hsparse_bound _ _ _ ?_ z hz; simp [pcpGapDen_eq]
          · refine hsparse_bound _ _ _ ?_ z hz; simp [pcpGapDen_eq]
          · refine hsparse_bound _ _ _ ?_ z hz; simp [pcpGapDen_eq]
          · refine hsparse_bound _ _ _ ?_ z hz; simp [pcpGapDen_eq]
          · rw [liftConstraint_eq] at hz
            simp only [List.mem_append, List.mem_cons, List.mem_replicate,
              List.not_mem_nil, or_false] at hz
            have hle_pow : m ^ k ≤ m ^ (k + 1) := by
              rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
            have h0 : (0 : ℤ).natAbs ≤ max pcpGapDen (m ^ (k + 1)) := Nat.zero_le _
            rcases hz with (((((rfl | ⟨_, rfl⟩) | hz1) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | hz2) | ⟨_, rfl⟩
            · exact h0
            · exact h0
            · rcases hz1 with hz1 | ⟨_, rfl⟩
              · exact (hZ c0 hc0 z (List.mem_of_mem_take hz1)).trans (max_le_max_left _ hle_pow)
              · exact h0
            · exact h0
            · exact h0
            · rcases hz2 with hz2 | ⟨_, rfl⟩
              · exact (hZ c0 hc0 z (List.mem_of_mem_drop (List.mem_of_mem_take hz2))).trans
                  (max_le_max_left _ hle_pow)
              · exact h0
            · exact h0
  -- Assemble the universal constant `100000` using `length_encList_le`.
  intro k hk
  obtain ⟨hH, hA, hC, hZ⟩ := hsizes k
  obtain ⟨_, hE_eq, hM_eq, he_v, hh_v, _, hc_len⟩ := iterateGadget_invariants F k
  set G := iterateGadget F k
  have hBk : B ^ k ≤ B ^ γ := Nat.pow_le_pow_right hB_pos hk
  have hB1 : 1 ≤ B ^ (γ + 1) := Nat.one_le_pow _ _ hB_pos
  have hV_le : G.numVertices ≤ B ^ (γ + 1) := by
    by_cases hk0 : k = 0
    · subst hk0
      have h0v : G.numVertices = 2 := by simp [G]
      have h2B : 2 ≤ B := by omega
      calc G.numVertices = 2 := h0v
        _ ≤ B ^ 1 := by simpa using h2B
        _ ≤ B ^ (γ + 1) := Nat.pow_le_pow_right hB_pos (by omega)
    · have h1 := ((numVertices_iterateGadget_le F hm k).2.1 (by omega)).2
      exact (h1.trans (Nat.pow_le_pow_left (by omega) k)).trans
        (Nat.pow_le_pow_right hB_pos (by omega))
  have hE_le : G.edges.length ≤ B ^ k := by
    rw [hE_eq]; exact Nat.pow_le_pow_left (by omega) k
  have hmp_le : G.mPow ≤ B ^ k := by
    rw [hM_eq]; exact Nat.pow_le_pow_left (by omega) k
  have hsz_pow : ∀ n, (B ^ n).size ≤ n * B.size + 1 := by
    intro n
    induction n with
    | zero => simp
    | succ t iht =>
        rw [pow_succ]
        exact (Nat.size_mul_le _ _).trans (by nlinarith only [iht])
  have hsz_B : B.size ≤ B := Nat.size_le_self B
  have hcoeff_enc : ∀ c ∈ G.constraints, ∀ z ∈ c.coeffs,
      (encIntBin z).length ≤ 83 + γ * B := by
    intro c hc z hz
    have hz_le := hZ c hc z hz
    have hmax_le : max pcpGapDen (m ^ k) ≤ 2 ^ 80 * B ^ γ := by
      have h1 : pcpGapDen ≤ 2 ^ 80 := pcpGapDen_le_two_pow_80
      have h2 : m ^ k ≤ B ^ γ := (Nat.pow_le_pow_left (by omega) k).trans hBk
      have h3 : 1 ≤ 2 ^ 80 := by norm_num
      have h4 : 1 ≤ B ^ γ := Nat.one_le_pow _ _ hB_pos
      refine max_le ?_ ?_
      · calc pcpGapDen ≤ 2 ^ 80 := h1
          _ = 2 ^ 80 * 1 := (mul_one _).symm
          _ ≤ 2 ^ 80 * B ^ γ := Nat.mul_le_mul_left _ h4
      · calc m ^ k ≤ B ^ γ := h2
          _ = 1 * B ^ γ := (one_mul _).symm
          _ ≤ 2 ^ 80 * B ^ γ := Nat.mul_le_mul_right _ h3
    have hsz : z.natAbs.size ≤ 80 + γ * B + 2 := by
      refine (Nat.size_le_size (hz_le.trans hmax_le)).trans ?_
      have hmul := Nat.size_mul_le (2 ^ 80) (B ^ γ)
      have hp1 : (2 ^ 80 : ℕ).size = 81 := Nat.size_pow
      have hp2 : (B ^ γ).size ≤ γ * B + 1 :=
        (hsz_pow γ).trans (by nlinarith only [hsz_B])
      omega
    rw [length_encIntBin z]; omega
  -- Bound each field encoding length by `O(B ^ (3 * γ + 4))`.
  have hlen_V : (encNat G.numVertices).length ≤ B ^ (γ + 1) + 4 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    have := Nat.size_le_self G.numVertices
    omega
  have hlen_E : (encList (encPair encNat encNat) G.edges).length ≤ 10 * B ^ (2 * γ + 2) := by
    refine (length_encList_le _ G.edges (b := 4 * B ^ (γ + 1)) fun e he => ?_).trans ?_
    · rw [length_encPair]
      have h1 : (encNat e.1).length ≤ B ^ (γ + 1) := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_self _).trans ((he_v e he).1.le.trans hV_le)
      have h2 : (encNat e.2).length ≤ B ^ (γ + 1) := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_self _).trans ((he_v e he).2.1.le.trans hV_le)
      omega
    · have h1 : G.edges.length ≤ B ^ (γ + 1) :=
        hE_le.trans (Nat.pow_le_pow_right hB_pos (by omega))
      have h3 : B ^ (γ + 1) * B ^ (γ + 1) = B ^ (2 * γ + 2) := by rw [← pow_add]; congr 1; omega
      nlinarith only [h1, hB1, h3]
  have hlen_H : (encList (encPair encNat encNat) G.commodities).length ≤ 10 * B ^ (2 * γ + 2) := by
    refine (length_encList_le _ G.commodities (b := 4 * B ^ (γ + 1)) fun h hh => ?_).trans ?_
    · rw [length_encPair]
      have h1 : (encNat h.1).length ≤ B ^ (γ + 1) := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_self _).trans ((hh_v h hh).1.le.trans hV_le)
      have h2 : (encNat h.2).length ≤ B ^ (γ + 1) := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_self _).trans ((hh_v h hh).2.1.le.trans hV_le)
      omega
    · have h1 : G.commodities.length ≤ B ^ (γ + 1) :=
        hH.trans (Nat.pow_le_pow_right hB_pos (by omega))
      have h3 : B ^ (γ + 1) * B ^ (γ + 1) = B ^ (2 * γ + 2) := by rw [← pow_add]; congr 1; omega
      nlinarith only [h1, hB1, h3]
  have hlen_A : (encUnary G.numAux).length ≤ 2 * B ^ (γ + 1) := by
    simp only [encUnary_apply, List.length_replicate]
    have : 6 * m + 1 ≤ 2 * B := by omega
    calc G.numAux ≤ (6 * m + 1) * B ^ k := hA
      _ ≤ (2 * B) * B ^ γ := Nat.mul_le_mul this hBk
      _ = 2 * B ^ (γ + 1) := by rw [pow_succ]; ring
  have hlen_C : (encList encLinearInequality G.constraints).length ≤ 16000 * B ^ (3 * γ + 4) := by
    have hrow_le : ∀ c ∈ G.constraints,
        (encLinearInequality c).length ≤ 1300 * B ^ (2 * γ + 2) := by
      intro c hc
      have hcl : c.coeffs.length ≤ 3 * B ^ (γ + 1) := by
        have h1 : G.commodities.length ≤ B ^ (γ + 1) :=
          hH.trans (Nat.pow_le_pow_right hB_pos (by omega))
        have h2 : G.numAux ≤ 2 * B ^ (γ + 1) := by
          have : 6 * m + 1 ≤ 2 * B := by omega
          calc G.numAux ≤ (6 * m + 1) * B ^ k := hA
            _ ≤ (2 * B) * B ^ γ := Nat.mul_le_mul this hBk
            _ = 2 * B ^ (γ + 1) := by rw [pow_succ]; ring
        rw [(hc_len c hc).1]; omega
      have hB12 : B ^ (γ + 1) ≤ B ^ (2 * γ + 2) := Nat.pow_le_pow_right hB_pos (by omega)
      have hcoeffs_len : (encList encIntBin c.coeffs).length ≤ 600 * B ^ (2 * γ + 2) := by
        refine (length_encList_le encIntBin c.coeffs (b := 83 + γ * B) (hcoeff_enc c hc)).trans ?_
        have hγB : γ * B ≤ B ^ (γ + 1) := by
          have h1 : γ ≤ B ^ γ := by
            have hB2 : 2 ≤ B := by omega
            exact (Nat.lt_two_pow_self (n := γ)).le.trans (Nat.pow_le_pow_left hB2 γ)
          calc γ * B ≤ B ^ γ * B := Nat.mul_le_mul_right B h1
            _ = B ^ (γ + 1) := by rw [pow_succ]
        have hsq : B ^ (γ + 1) * B ^ (γ + 1) = B ^ (2 * γ + 2) := by rw [← pow_add]; congr 1; omega
        nlinarith only [hcl, hγB, hB1, hB12, hsq]
      have hbound_len : (encIntBin c.bound).length ≤ 4 := by
        rw [(hc_len c hc).2]; exact (length_encIntBin_le 0).trans (by simp)
      simp only [encLinearInequality_apply, encLinearInequalityFields, length_encPair]
      have hB2 : 1 ≤ B ^ (2 * γ + 2) := Nat.one_le_pow _ _ hB_pos
      omega
    refine (length_encList_le encLinearInequality G.constraints (b :=
      1300 * B ^ (2 * γ + 2)) hrow_le).trans ?_
    have hClen : G.constraints.length ≤ 6 * B ^ (γ + 1) := by
      have : 18 * m + 1 ≤ 6 * B := by omega
      calc G.constraints.length ≤ (18 * m + 1) * B ^ k := hC
        _ ≤ (6 * B) * B ^ γ := Nat.mul_le_mul this hBk
        _ = 6 * B ^ (γ + 1) := by rw [pow_succ]; ring
    have hpow : B ^ (γ + 1) * B ^ (2 * γ + 2) = B ^ (3 * γ + 3) := by rw [← pow_add]; congr 1; omega
    have hstep_pow : B ^ (3 * γ + 3) ≤ B ^ (3 * γ + 4) := Nat.pow_le_pow_right hB_pos (by omega)
    have hstep1 : B ^ (γ + 1) ≤ B ^ (3 * γ + 4) := Nat.pow_le_pow_right hB_pos (by omega)
    nlinarith only [hClen, hpow, hstep_pow, hstep1, hB1]
  have hlen_M : (encNat G.mPow).length ≤ B ^ (γ + 1) + 4 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    have := Nat.size_le_self G.mPow
    have : B ^ k ≤ B ^ (γ + 1) := Nat.pow_le_pow_right hB_pos (by omega)
    omega
  simp only [encGadgetState_apply, encGadgetStateFields, length_encPair]
  have hp1 : B ^ (γ + 1) ≤ B ^ (3 * γ + 4) := Nat.pow_le_pow_right hB_pos (by omega)
  have hp2 : B ^ (2 * γ + 2) ≤ B ^ (3 * γ + 4) := Nat.pow_le_pow_right hB_pos (by omega)
  have hp0 : 1 ≤ B ^ (3 * γ + 4) := Nat.one_le_pow _ _ hB_pos
  omega

/-- Polynomial-time certificate for `compact3CNFOfCNF`. -/
@[fun_prop]
theorem computableInPolyTime_compact3CNFOfCNF :
    ComputableInPolyTime compact3CNFOfCNF encCNF encCompact3CNF := by
  have hnorm : ComputableInPolyTime normCNF encCNF encCNF := by
    have hEq : normCNF = fun φ =>
        if φ.length = 0 then sat2CNF else if φ.length = 1 then φ ++ φ else φ :=
      funext normCNF_eq_ite
    rw [hEq]
    have hlen := (length_list (encList (encPair encNat encBool))).comp id'
    have h0 : ComputableInPolyTime (fun φ : CNF ℕ => decide (φ.length = 0)) encCNF encBool :=
      (unary_le' hlen (const 0)).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp))
    have h1 : ComputableInPolyTime (fun φ : CNF ℕ => decide (φ.length = 1)) encCNF encBool := by
      exact (bool_and' (unary_le' hlen (const 1)) (unary_le' (const 1) hlen)).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))
    exact (h0.ite' (const sat2CNF) (h1.ite' (listAppend' id' id') id')).of_enc_eq fun _ => by
      simp only [decide_eq_true_eq]; rfl
  have hvars : ComputableInPolyTime (fun φ : CNF ℕ => (normCNF φ).vars.length) encCNF encUnary := by
    unfold CNF.vars
    have hflat : ComputableInPolyTime (fun φ : CNF ℕ => (normCNF φ).flatten)
        encCNF (encList (encPair encNat encBool)) :=
      (ComputableInPolyTime.flatten _).comp hnorm
    exact (length_list encNat).comp
      (mapWithInput (encA := encPair encNat encBool) (encB := encNat) hflat
        ((fst encNat encBool).comp (snd _ _)))
  have hcomp : ComputableInPolyTime (fun φ : CNF ℕ => (normCNF φ).compact)
      encCNF (encCNFOver encUnary) :=
    (CNF.isPolyTime_compact encNat).comp hnorm
  have hcl : ComputableInPolyTime
      (fun φ : CNF ℕ => (normCNF φ).compact.map fun c =>
        (c.getD 0 (0, true), c.getD 1 (0, true), c.getD 2 (0, true)))
      encCNF (encList (encPair (encPair encUnary encBool)
        (encPair (encPair encUnary encBool) (encPair encUnary encBool)))) := by
    refine mapWithInput (encA := encClause encUnary) hcomp ?_
    have hg0 := listGetDWithInput (encA := encPair encUnary encBool)
      (snd encCNF (encClause encUnary)) (const 0) (0, true)
    have hg1 := listGetDWithInput (encA := encPair encUnary encBool)
      (snd encCNF (encClause encUnary)) (const 1) (0, true)
    have hg2 := listGetDWithInput (encA := encPair encUnary encBool)
      (snd encCNF (encClause encUnary)) (const 2) (0, true)
    exact hg0.prod (hg1.prod hg2)
  exact encCompact3CNF_mk_polyTime hvars hcl

/-- Polynomial-time certificate for the autonomous one-step operator `stepGadget`. -/
@[fun_prop]
theorem computableInPolyTime_stepGadget :
    ComputableInPolyTime (fun p : Compact3CNF × GadgetState => stepGadget p.1 p.2)
      (encPair encCompact3CNF encGadgetState) encGadgetState := by
  let encP := encPair encCompact3CNF encGadgetState
  have hF : ComputableInPolyTime (fun p : Compact3CNF × GadgetState => p.1) encP encCompact3CNF :=
    fst _ _
  have hG : ComputableInPolyTime (fun p : Compact3CNF × GadgetState => p.2) encP encGadgetState :=
    snd _ _
  have hm : ComputableInPolyTime (fun p : Compact3CNF × GadgetState => p.1.clauses.length)
      encP encUnary :=
    (length_list _).comp (encCompact3CNF_clauses_polyTime hF)
  have hr : ComputableInPolyTime (fun p : Compact3CNF × GadgetState => p.1.numVars) encP encUnary :=
    encCompact3CNF_numVars_polyTime hF
  have hPrev : ComputableInPolyTime (fun p : Compact3CNF × GadgetState => p.2.commodities.length)
      encP encUnary :=
    (length_list _).comp (encGadgetState_commodities_polyTime hG)
  have aPrev : ComputableInPolyTime (fun p : Compact3CNF × GadgetState => p.2.numAux)
      encP encUnary :=
    encGadgetState_numAux_polyTime hG
  have hV : ComputableInPolyTime (fun p : Compact3CNF × GadgetState => p.2.numVertices)
      encP encNat :=
    encGadgetState_numVertices_polyTime hG
  have hE : ComputableInPolyTime (fun p : Compact3CNF × GadgetState => p.2.edges)
      encP (encList (encPair encNat encNat)) :=
    encGadgetState_edges_polyTime hG
  have hCom : ComputableInPolyTime (fun p : Compact3CNF × GadgetState => p.2.commodities)
      encP (encList (encPair encNat encNat)) :=
    encGadgetState_commodities_polyTime hG
  have hCon : ComputableInPolyTime (fun p : Compact3CNF × GadgetState => p.2.constraints)
      encP (encList encLinearInequality) :=
    encGadgetState_constraints_polyTime hG
  have hMP : ComputableInPolyTime (fun p : Compact3CNF × GadgetState => p.2.mPow) encP encNat :=
    encGadgetState_mPow_polyTime hG
  have hm_bin : ComputableInPolyTime (fun p : Compact3CNF × GadgetState => p.1.clauses.length)
      encP encNat :=
    unary_to_binary.comp hm
  have hvNew : ComputableInPolyTime
      (fun p : Compact3CNF × GadgetState =>
        2 + 2 * p.1.clauses.length +
          3 * p.1.clauses.length * (p.2.numVertices - 2)) encP encNat := by
    fun_prop
  have hhNew : ComputableInPolyTime
      (fun p : Compact3CNF × GadgetState => 1 + 3 * p.1.clauses.length * p.2.commodities.length)
      encP encUnary := by fun_prop
  have haNew : ComputableInPolyTime
      (fun p : Compact3CNF × GadgetState => 1 + 2 * p.1.numVars +
        3 * p.1.clauses.length * p.2.numAux)
      encP encUnary := by fun_prop
  have htotCols : ComputableInPolyTime
      (fun p : Compact3CNF × GadgetState =>
        (1 + 3 * p.1.clauses.length * p.2.commodities.length) +
        (1 + 2 * p.1.numVars + 3 * p.1.clauses.length * p.2.numAux)) encP encUnary := by fun_prop
  have hmPowNew : ComputableInPolyTime
      (fun p : Compact3CNF × GadgetState => p.1.clauses.length * p.2.mPow) encP encNat := by
        fun_prop
  -- `mapGadgetVert` on binary `v`, unary `m, i, j`, binary `vPrev`.
  have hmapV : ∀ {α : Type} {encA : α ↪ List Bool} {fm fi fj : α → ℕ} {fvP fv : α → ℕ},
      ComputableInPolyTime fm encA encUnary →
      ComputableInPolyTime fvP encA encNat →
      ComputableInPolyTime fi encA encUnary →
      ComputableInPolyTime fj encA encUnary →
      ComputableInPolyTime fv encA encNat →
      ComputableInPolyTime (fun x => mapGadgetVert (fm x) (fvP x) (fi x) (fj x) (fv x))
        encA encNat := by
    intro α encA fm fi fj fvP fv hfm hfvP hfi hfj hfv
    simp only [mapGadgetVert_eq]
    have hmB := unary_to_binary.comp hfm
    have hiB := unary_to_binary.comp hfi
    have hjB := unary_to_binary.comp hfj
    have hv0 : ComputableInPolyTime (fun x => decide (fv x = 0)) encA encBool :=
      ((binary_pos.comp hfv).ite' (const false) (const true)).of_enc_eq fun x =>
        congrArg encBool (by by_cases h : 0 < fv x <;> simp [h] <;> omega)
    have hv1 : ComputableInPolyTime (fun x => decide (fv x = 1)) encA encBool :=
      (bool_and' (binary_pos.comp hfv) (binary_lt' hfv (const 2))).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp; omega))
    have hj0 : ComputableInPolyTime (fun x => decide (fj x = 0)) encA encBool :=
      (unary_le' hfj (const 0)).of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.2 (by simp))
    have hj1 : ComputableInPolyTime (fun x => decide (fj x = 1)) encA encBool :=
      (bool_and' (unary_le' hfj (const 1)) (unary_le' (const 1) hfj)).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))
    have h22i : ComputableInPolyTime (fun x => 2 + 2 * fi x) encA encNat := by fun_prop
    have h22i1 : ComputableInPolyTime (fun x => 2 + 2 * fi x + 1) encA encNat := by fun_prop
    have hint : ComputableInPolyTime
        (fun x => 2 + 2 * fm x + (3 * fi x + fj x) * (fvP x - 2) + (fv x - 2)) encA encNat := by
      fun_prop
    exact (hv0.ite'
      (hj0.ite' (const 0) (hj1.ite' h22i h22i1))
      (hv1.ite'
        (hj0.ite' h22i (hj1.ite' h22i1 (const 1)))
        hint)).of_enc_eq fun _ => by simp only [decide_eq_true_eq]
  have hcopy : ComputableInPolyTime
      (fun p : Compact3CNF × GadgetState =>
        (List.range p.1.clauses.length).flatMap fun i => [(i, 0), (i, 1), (i, 2)])
      encP (encList (encPair encUnary encUnary)) := by
    refine flatMapWithInput (encA := encUnary) (encB :=
      encPair encUnary encUnary) (range.comp hm) ?_
    have h0 := (snd encP encUnary).prod (const (encOut := encUnary) 0)
    have h1 := (snd encP encUnary).prod (const (encOut := encUnary) 1)
    have h2 := (snd encP encUnary).prod (const (encOut := encUnary) 2)
    exact listCons' h0 (listCons' h1 (listCons' h2 (const [])))
  have hedgesNew : ComputableInPolyTime
      (fun p : Compact3CNF × GadgetState =>
        ((List.range p.1.clauses.length).flatMap fun i => [(i, 0), (i, 1), (i,
          2)]).flatMap fun ij =>
          p.2.edges.map fun e =>
            (mapGadgetVert p.1.clauses.length p.2.numVertices ij.1 ij.2 e.1,
             mapGadgetVert p.1.clauses.length p.2.numVertices ij.1 ij.2 e.2))
      encP (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (encA := encPair encUnary encUnary) (encB := encPair encNat encNat)
      hcopy ?_
    refine mapWithInput (encA := encPair encNat encNat) (encB := encPair encNat encNat)
      (hE.comp (fst _ _)) ?_
    let encQ := encPair (encPair encP (encPair encUnary encUnary)) (encPair encNat encNat)
    have hQ1 : ComputableInPolyTime _ encQ encP := ((fst _ _).fst')
    have hQ2 : ComputableInPolyTime _ encQ (encPair encUnary encUnary) := ((fst _ _).snd')
    have hQ3 : ComputableInPolyTime _ encQ (encPair encNat encNat) := snd _ _
    exact (hmapV (hm.comp hQ1) (hV.comp hQ1) hQ2.fst' hQ2.snd' hQ3.fst').prod
      (hmapV (hm.comp hQ1) (hV.comp hQ1) hQ2.fst' hQ2.snd' hQ3.snd')
  have hcommsNew : ComputableInPolyTime
      (fun p : Compact3CNF × GadgetState =>
        (0, 1) :: ((List.range p.1.clauses.length).flatMap fun i => [(i, 0), (i, 1), (i,
          2)]).flatMap fun ij =>
          p.2.commodities.map fun h =>
            (mapGadgetVert p.1.clauses.length p.2.numVertices ij.1 ij.2 h.1,
             mapGadgetVert p.1.clauses.length p.2.numVertices ij.1 ij.2 h.2))
      encP (encList (encPair encNat encNat)) := by
    refine listCons' (const (0, 1)) (flatMapWithInput (encA := encPair encUnary encUnary)
      (encB := encPair encNat encNat) hcopy ?_)
    refine mapWithInput (encA := encPair encNat encNat) (encB := encPair encNat encNat)
      (hCom.comp (fst _ _)) ?_
    let encQ := encPair (encPair encP (encPair encUnary encUnary)) (encPair encNat encNat)
    have hQ1 : ComputableInPolyTime _ encQ encP := ((fst _ _).fst')
    have hQ2 : ComputableInPolyTime _ encQ (encPair encUnary encUnary) := ((fst _ _).snd')
    have hQ3 : ComputableInPolyTime _ encQ (encPair encNat encNat) := snd _ _
    exact (hmapV (hm.comp hQ1) (hV.comp hQ1) hQ2.fst' hQ2.snd' hQ3.fst').prod
      (hmapV (hm.comp hQ1) (hV.comp hQ1) hQ2.fst' hQ2.snd' hQ3.snd')
  -- Helper for 1-, 2-, and 3-entry `sparseRow`:
  have hsparse1 : ∀ {α : Type} {encA : α ↪ List Bool} {flen f0 : α → ℕ} {fv0 : α → ℤ},
      ComputableInPolyTime flen encA encUnary →
      ComputableInPolyTime f0 encA encUnary →
      ComputableInPolyTime fv0 encA encIntBin →
      ComputableInPolyTime (fun x => sparseRow (flen x) [(f0 x, fv0 x)])
        encA (encList encIntBin) := by
    intro α encA flen f0 fv0 hflen hf0 hfv0
    have heq : ComputableInPolyTime (fun q : α × ℕ => decide (f0 q.1 = q.2))
        (encPair encA encUnary) encBool :=
      (bool_and' (unary_le' (hf0.comp (fst _ _)) (snd _ _))
        (unary_le' (snd _ _) (hf0.comp (fst _ _)))).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))
    let bodyFn : α → ℕ → ℤ := fun x col => if f0 x = col then fv0 x else 0
    have hbody : ComputableInPolyTime (fun q : α × ℕ => bodyFn q.1 q.2)
        (encPair encA encUnary) encIntBin :=
      (heq.ite' (hfv0.comp (fst _ _)) (const 0)).of_enc_eq fun q => by
        dsimp only [bodyFn, Function.comp_def]; simp only [decide_eq_true_eq]
    exact (mapWithInput (encA := encUnary) (encB := encIntBin) (f := bodyFn)
      (range.comp hflen) hbody).of_enc_eq fun x => congrArg (encList encIntBin) (by
        rw [sparseRow_eq]
        exact List.map_congr_left fun col _ => by
          simp only [List.foldl_cons, List.foldl_nil, zero_add, bodyFn])
  have hsparse2 : ∀ {α : Type} {encA : α ↪ List Bool} {flen f0 f1 : α → ℕ} {fv0 fv1 : α → ℤ},
      ComputableInPolyTime flen encA encUnary →
      ComputableInPolyTime f0 encA encUnary → ComputableInPolyTime fv0 encA encIntBin →
      ComputableInPolyTime f1 encA encUnary → ComputableInPolyTime fv1 encA encIntBin →
      ComputableInPolyTime (fun x => sparseRow (flen x) [(f0 x, fv0 x), (f1 x, fv1 x)])
        encA (encList encIntBin) := by
    intro α encA flen f0 f1 fv0 fv1 hflen hf0 hfv0 hf1 hfv1
    have heq0 : ComputableInPolyTime (fun q : α × ℕ => decide (f0 q.1 = q.2))
        (encPair encA encUnary) encBool :=
      (bool_and' (unary_le' (hf0.comp (fst _ _)) (snd _ _))
        (unary_le' (snd _ _) (hf0.comp (fst _ _)))).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))
    have heq1 : ComputableInPolyTime (fun q : α × ℕ => decide (f1 q.1 = q.2))
        (encPair encA encUnary) encBool :=
      (bool_and' (unary_le' (hf1.comp (fst _ _)) (snd _ _))
        (unary_le' (snd _ _) (hf1.comp (fst _ _)))).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))
    let bodyFn : α → ℕ → ℤ := fun x col =>
      let a := if f0 x = col then fv0 x else 0
      if f1 x = col then a + fv1 x else a
    have hs0 := heq0.ite' (hfv0.comp (fst _ _)) (const 0)
    have hbody : ComputableInPolyTime (fun q : α × ℕ => bodyFn q.1 q.2)
        (encPair encA encUnary) encIntBin :=
      (heq1.ite' (intBin_add' hs0 (hfv1.comp (fst _ _))) hs0).of_enc_eq fun q => by
        dsimp only [bodyFn, Function.comp_def]; simp only [decide_eq_true_eq]
    exact (mapWithInput (encA := encUnary) (encB := encIntBin) (f := bodyFn)
      (range.comp hflen) hbody).of_enc_eq fun x => congrArg (encList encIntBin) (by
        rw [sparseRow_eq]
        exact List.map_congr_left fun col _ => by
          simp only [List.foldl_cons, List.foldl_nil, zero_add, bodyFn])
  have hsparse3 : ∀ {α : Type} {encA : α ↪ List Bool} {flen f0 f1 f2 : α → ℕ}
      {fv0 fv1 fv2 : α → ℤ},
      ComputableInPolyTime flen encA encUnary →
      ComputableInPolyTime f0 encA encUnary → ComputableInPolyTime fv0 encA encIntBin →
      ComputableInPolyTime f1 encA encUnary → ComputableInPolyTime fv1 encA encIntBin →
      ComputableInPolyTime f2 encA encUnary → ComputableInPolyTime fv2 encA encIntBin →
      ComputableInPolyTime (fun x => sparseRow (flen x) [(f0 x, fv0 x), (f1 x, fv1 x), (f2 x,
        fv2 x)])
        encA (encList encIntBin) := by
    intro α encA flen f0 f1 f2 fv0 fv1 fv2 hflen hf0 hfv0 hf1 hfv1 hf2 hfv2
    have mkEq : ∀ {g : α → ℕ}, ComputableInPolyTime g encA encUnary →
        ComputableInPolyTime (fun q : α × ℕ => decide (g q.1 = q.2))
          (encPair encA encUnary) encBool := fun hg =>
      (bool_and' (unary_le' (hg.comp (fst _ _)) (snd _ _))
        (unary_le' (snd _ _) (hg.comp (fst _ _)))).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))
    let bodyFn : α → ℕ → ℤ := fun x col =>
      let a := if f0 x = col then fv0 x else 0
      let b := if f1 x = col then a + fv1 x else a
      if f2 x = col then b + fv2 x else b
    have hs0 := (mkEq hf0).ite' (hfv0.comp (fst _ _)) (const 0)
    have hs1 := (mkEq hf1).ite' (intBin_add' hs0 (hfv1.comp (fst _ _))) hs0
    have hbody : ComputableInPolyTime (fun q : α × ℕ => bodyFn q.1 q.2)
        (encPair encA encUnary) encIntBin :=
      ((mkEq hf2).ite' (intBin_add' hs1 (hfv2.comp (fst _ _))) hs1).of_enc_eq fun q => by
        dsimp only [bodyFn, Function.comp_def]; simp only [decide_eq_true_eq]
    exact (mapWithInput (encA := encUnary) (encB := encIntBin) (f := bodyFn)
      (range.comp hflen) hbody).of_enc_eq fun x => congrArg (encList encIntBin) (by
        rw [sparseRow_eq]
        exact List.map_congr_left fun col _ => by
          simp only [List.foldl_cons, List.foldl_nil, zero_add, bodyFn])
  -- All 5 constraint blocks:
  have htopRow : ComputableInPolyTime
      (fun p : Compact3CNF × GadgetState =>
        (⟨sparseRow ((1 + 3 * p.1.clauses.length * p.2.commodities.length) +
            (1 + 2 * p.1.numVars + 3 * p.1.clauses.length * p.2.numAux))
            [(0, (pcpGapDen : ℤ)),
             (1 + 3 * p.1.clauses.length * p.2.commodities.length,
              -((p.1.clauses.length * p.2.mPow : ℕ) : ℤ))], 0⟩ : LinearInequality))
      encP encLinearInequality :=
    encLinearInequality_mk_polyTime
      (hsparse2 htotCols (const 0) (const (pcpGapDen : ℤ)) hhNew
        (intBin_neg.comp (intBin_natCast.comp hmPowNew))) (const 0)
  have hlitNN : ComputableInPolyTime
      (fun p : Compact3CNF × GadgetState =>
        (List.range (2 * p.1.numVars)).map fun k =>
          (⟨sparseRow ((1 + 3 * p.1.clauses.length * p.2.commodities.length) +
              (1 + 2 * p.1.numVars + 3 * p.1.clauses.length * p.2.numAux))
              [(1 + 3 * p.1.clauses.length * p.2.commodities.length + 1 + k, -1)], 0⟩ :
            LinearInequality))
      encP (encList encLinearInequality) := by
    refine mapWithInput (encA := encUnary) (encB := encLinearInequality)
      (range.comp (by fun_prop : ComputableInPolyTime
        (fun p : Compact3CNF × GadgetState => 2 * p.1.numVars) encP encUnary)) ?_
    exact encLinearInequality_mk_polyTime
      (hsparse1 (htotCols.comp (fst _ _)) (by fun_prop) (const (-1))) (const 0)
  have hlitSum : ComputableInPolyTime
      (fun p : Compact3CNF × GadgetState =>
        (List.range p.1.numVars).flatMap fun k =>
          [⟨sparseRow ((1 + 3 * p.1.clauses.length * p.2.commodities.length) +
              (1 + 2 * p.1.numVars + 3 * p.1.clauses.length * p.2.numAux))
              [(1 + 3 * p.1.clauses.length * p.2.commodities.length + 1 + k, 1),
               (1 + 3 * p.1.clauses.length * p.2.commodities.length + 1 + p.1.numVars + k, 1),
               (1 + 3 * p.1.clauses.length * p.2.commodities.length, -1)], 0⟩,
           ⟨sparseRow ((1 + 3 * p.1.clauses.length * p.2.commodities.length) +
              (1 + 2 * p.1.numVars + 3 * p.1.clauses.length * p.2.numAux))
              [(1 + 3 * p.1.clauses.length * p.2.commodities.length + 1 + k, -1),
               (1 + 3 * p.1.clauses.length * p.2.commodities.length + 1 + p.1.numVars + k, -1),
               (1 + 3 * p.1.clauses.length * p.2.commodities.length, 1)], 0⟩])
      encP (encList encLinearInequality) := by
    refine flatMapWithInput (encA := encUnary) (encB := encLinearInequality) (range.comp hr) ?_
    have hk1 : ComputableInPolyTime
        (fun q : (Compact3CNF × GadgetState) × ℕ =>
          1 + 3 * q.1.1.clauses.length * q.1.2.commodities.length + 1 + q.2)
        (encPair encP encUnary) encUnary := by
      have := hhNew.comp (fst encP encUnary); fun_prop
    have hk2 : ComputableInPolyTime
        (fun q : (Compact3CNF × GadgetState) × ℕ =>
          1 + 3 * q.1.1.clauses.length * q.1.2.commodities.length + 1 + q.1.1.numVars + q.2)
        (encPair encP encUnary) encUnary := by
      have := hhNew.comp (fst encP encUnary); have := hr.comp (fst encP encUnary); fun_prop
    have hr1 := encLinearInequality_mk_polyTime
      (hsparse3 (htotCols.comp (fst _ _)) hk1 (const 1) hk2 (const 1)
        (hhNew.comp (fst _ _)) (const (-1))) (const 0)
    have hr2 := encLinearInequality_mk_polyTime
      (hsparse3 (htotCols.comp (fst _ _)) hk1 (const (-1)) hk2 (const (-1))
        (hhNew.comp (fst _ _)) (const 1)) (const 0)
    exact listCons' hr1 (listCons' hr2 (const []))
  have hbind : ComputableInPolyTime
      (fun p : Compact3CNF × GadgetState =>
        (List.range p.1.clauses.length).flatMap fun i =>
          let cl := p.1.clauses.getD i ((0, true), (0, true), (0, true))
          (List.range 3).flatMap fun j =>
            let idx := 3 * i + j
            let l := clauseLit cl j
            let colCopy := (1 + 3 * p.1.clauses.length * p.2.commodities.length) + 1 +
              2 * p.1.numVars + idx * p.2.numAux
            let colLit := (1 + 3 * p.1.clauses.length * p.2.commodities.length) +
              litAuxIdx p.1.numVars l
            [⟨sparseRow ((1 + 3 * p.1.clauses.length * p.2.commodities.length) +
                (1 + 2 * p.1.numVars + 3 * p.1.clauses.length * p.2.numAux))
                [(colCopy, 1), (colLit, -1)], 0⟩,
             ⟨sparseRow ((1 + 3 * p.1.clauses.length * p.2.commodities.length) +
                (1 + 2 * p.1.numVars + 3 * p.1.clauses.length * p.2.numAux))
                [(colCopy, -1), (colLit, 1)], 0⟩])
      encP (encList encLinearInequality) := by
    refine flatMapWithInput (encA := encUnary) (encB := encLinearInequality) (range.comp hm) ?_
    refine flatMapWithInput (encA := encUnary) (encB :=
      encLinearInequality) (const (List.range 3)) ?_
    let encPIJ := encPair (encPair encP encUnary) encUnary
    have hP' : ComputableInPolyTime _ encPIJ encP := (fst _ _).fst'
    have hI' : ComputableInPolyTime _ encPIJ encUnary := (fst _ _).snd'
    have hJ' : ComputableInPolyTime _ encPIJ encUnary := snd _ _
    have hcl : ComputableInPolyTime
        (fun q : (Compact3CNF × GadgetState) × ℕ × ℕ =>
          q.1.1.clauses.getD q.2.1 ((0, true), (0, true), (0, true)))
        (encPair encP (encPair encUnary encUnary))
        (encPair (encPair encUnary encBool)
          (encPair (encPair encUnary encBool) (encPair encUnary encBool))) := by
      exact listGetDWithInput (encCompact3CNF_clauses_polyTime (hF.comp (fst _ _)))
        ((snd _ _).fst') ((0, true), (0, true), (0, true))
    have hlit : ComputableInPolyTime
        (fun r : ((Compact3CNF × GadgetState) × ℕ) × ℕ =>
          clauseLit (r.1.1.1.clauses.getD r.1.2 ((0, true), (0, true), (0, true))) r.2)
        encPIJ (encPair encUnary encBool) := by
      have hcl' := hcl.comp (hP'.prod (hI'.prod hJ'))
      have hj0 : ComputableInPolyTime
          (fun r : ((Compact3CNF × GadgetState) × ℕ) × ℕ => decide (r.2 = 0))
          encPIJ encBool :=
        (unary_le' hJ' (const 0)).of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.2 (by simp))
      have hj1 : ComputableInPolyTime
          (fun r : ((Compact3CNF × GadgetState) × ℕ) × ℕ => decide (r.2 = 1))
          encPIJ encBool :=
        (bool_and' (unary_le' hJ' (const 1)) (unary_le' (const 1) hJ')).of_enc_eq fun _ =>
          congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))
      exact (hj0.ite' hcl'.fst' (hj1.ite' (hcl'.snd').fst' (hcl'.snd').snd')).of_enc_eq fun r => by
        rw [clauseLit_eq]; cases h : r.2 with
        | zero => simp
        | succ n => cases n <;> simp
    have hcolCopy : ComputableInPolyTime
        (fun r : ((Compact3CNF × GadgetState) × ℕ) × ℕ =>
          (1 + 3 * r.1.1.1.clauses.length * r.1.1.2.commodities.length) + 1 +
            2 * r.1.1.1.numVars + (3 * r.1.2 + r.2) * r.1.1.2.numAux) encPIJ encUnary := by
      have := hhNew.comp hP'; have := hr.comp hP'; have := aPrev.comp hP'
      fun_prop
    have hcolLit : ComputableInPolyTime
        (fun r : ((Compact3CNF × GadgetState) × ℕ) × ℕ =>
          (1 + 3 * r.1.1.1.clauses.length * r.1.1.2.commodities.length) +
            litAuxIdx r.1.1.1.numVars
              (clauseLit (r.1.1.1.clauses.getD r.1.2 ((0, true), (0, true), (0, true))) r.2))
        encPIJ encUnary := by
      have hlitIdx : ComputableInPolyTime
          (fun r : ((Compact3CNF × GadgetState) × ℕ) × ℕ =>
            litAuxIdx r.1.1.1.numVars
              (clauseLit (r.1.1.1.clauses.getD r.1.2 ((0, true), (0, true), (0, true))) r.2))
          encPIJ encUnary := by
        simp only [litAuxIdx_eq]
        have := hr.comp hP'
        exact hlit.snd'.ite' (by fun_prop) (by fun_prop)
      have := hhNew.comp hP'
      fun_prop
    have hr1 := encLinearInequality_mk_polyTime
      (hsparse2 (htotCols.comp hP') hcolCopy (const 1) hcolLit (const (-1))) (const 0)
    have hr2 := encLinearInequality_mk_polyTime
      (hsparse2 (htotCols.comp hP') hcolCopy (const (-1)) hcolLit (const 1)) (const 0)
    exact listCons' hr1 (listCons' hr2 (const []))
  have hlifted : ComputableInPolyTime
      (fun p : Compact3CNF × GadgetState =>
        (List.range (3 * p.1.clauses.length)).flatMap fun idx =>
          p.2.constraints.map (liftConstraint p.1.clauses.length p.1.numVars
            p.2.commodities.length p.2.numAux idx))
      encP (encList encLinearInequality) := by
    refine flatMapWithInput (encA := encUnary) (encB := encLinearInequality)
      (range.comp (by fun_prop : ComputableInPolyTime
        (fun p : Compact3CNF × GadgetState => 3 * p.1.clauses.length) encP encUnary)) ?_
    refine mapWithInput (encA := encLinearInequality) (encB := encLinearInequality)
      (hCon.comp (fst _ _)) ?_
    let encQ := encPair (encPair encP encUnary) encLinearInequality
    have hP' : ComputableInPolyTime _ encQ encP := (fst _ _).fst'
    have hIdx : ComputableInPolyTime _ encQ encUnary := (fst _ _).snd'
    have hC' : ComputableInPolyTime _ encQ encLinearInequality := snd _ _
    have hCoeffs : ComputableInPolyTime _ encQ (encList encIntBin) :=
      encLinearInequality_coeffs_polyTime hC'
    have hdPart := listTakeWithInput hCoeffs (hPrev.comp hP')
    have haPart := listTakeWithInput (listDropWithInput hCoeffs (hPrev.comp hP')) (aPrev.comp hP')
    have hdPad := listAppend' hdPart
      (replicate (unary_sub' (hPrev.comp hP') ((length_list encIntBin).comp hdPart))
        (const (0 : ℤ)))
    have haPad := listAppend' haPart
      (replicate (unary_sub' (aPrev.comp hP') ((length_list encIntBin).comp haPart))
        (const (0 : ℤ)))
    have hm' := hm.comp hP'
    have hr' := hr.comp hP'
    have hH' := hPrev.comp hP'
    have hA' := aPrev.comp hP'
    have hpre1 : ComputableInPolyTime _ encQ (encList encIntBin) :=
      replicate
        (by fun_prop : ComputableInPolyTime
          (fun q : ((Compact3CNF × GadgetState) × ℕ) × LinearInequality =>
            q.1.2 * q.1.1.2.commodities.length) encQ encUnary)
        (const (0 : ℤ))
    have hpost1 : ComputableInPolyTime _ encQ (encList encIntBin) :=
      replicate
        (by fun_prop : ComputableInPolyTime
          (fun q : ((Compact3CNF × GadgetState) × ℕ) × LinearInequality =>
            (3 * q.1.1.1.clauses.length - 1 - q.1.2) * q.1.1.2.commodities.length) encQ encUnary)
        (const (0 : ℤ))
    have hpre2 : ComputableInPolyTime _ encQ (encList encIntBin) :=
      replicate
        (by fun_prop : ComputableInPolyTime
          (fun q : ((Compact3CNF × GadgetState) × ℕ) × LinearInequality =>
            1 + 2 * q.1.1.1.numVars + q.1.2 * q.1.1.2.numAux) encQ encUnary)
        (const (0 : ℤ))
    have hpost2 : ComputableInPolyTime _ encQ (encList encIntBin) :=
      replicate
        (by fun_prop : ComputableInPolyTime
          (fun q : ((Compact3CNF × GadgetState) × ℕ) × LinearInequality =>
            (3 * q.1.1.1.clauses.length - 1 - q.1.2) * q.1.1.2.numAux) encQ encUnary)
        (const (0 : ℤ))
    have hfull := listAppend' (listAppend' (listAppend' (listAppend' (listAppend'
      (listAppend' (const [(0 : ℤ)]) hpre1) hdPad) hpost1) hpre2) haPad) hpost2
    exact (encLinearInequality_mk_polyTime hfull (const 0)).of_enc_eq fun q => by
      dsimp only [Function.comp_def]; rw [liftConstraint_eq]
  have hconsNew := listCons' htopRow
    (listAppend' (listAppend' (listAppend' hlitNN hlitSum) hbind) hlifted)
  exact encGadgetState_mk_polyTime hvNew hedgesNew hcommsNew haNew hconsNew hmPowNew

/-- Polynomial-time certificate for `toEncodedInstance`. -/
@[fun_prop]
theorem computableInPolyTime_toEncodedInstance :
    ComputableInPolyTime toEncodedInstance encGadgetState encEncodedCongestionInstance := by
  have hV := encGadgetState_numVertices_polyTime id'
  have hE := encGadgetState_edges_polyTime id'
  have hH := encGadgetState_commodities_polyTime id'
  have hA := encGadgetState_numAux_polyTime id'
  have hC := encGadgetState_constraints_polyTime id'
  have hHlen : ComputableInPolyTime (fun G : GadgetState => G.commodities.length)
      encGadgetState encUnary :=
    (length_list _).comp hH
  have htot : ComputableInPolyTime (fun G : GadgetState => G.commodities.length + G.numAux)
      encGadgetState encUnary := by fun_prop
  have hN := encEncodedNetwork_mk_polyTime hV hE hH
  have hcaps := replicate (encA := encRat) ((length_list _).comp hE) (const (1 : ℚ))
  have hpin (v : ℤ) (b : ℤ) : ComputableInPolyTime
      (fun G : GadgetState => (⟨sparseRow (G.commodities.length +
        G.numAux) [(G.commodities.length, v)], b⟩ : LinearInequality))
      encGadgetState encLinearInequality := by
    refine encLinearInequality_mk_polyTime ?_ (const b)
    have heq : ComputableInPolyTime (fun q : GadgetState × ℕ => decide (q.1.commodities.length =
      q.2))
        (encPair encGadgetState encUnary) encBool :=
      (bool_and' (unary_le' (hHlen.comp (fst _ _)) (snd _ _))
        (unary_le' (snd _ _) (hHlen.comp (fst _ _)))).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))
    let bodyFn : GadgetState → ℕ → ℤ := fun G col =>
      if G.commodities.length = col then v else 0
    have hbody : ComputableInPolyTime (fun q : GadgetState × ℕ => bodyFn q.1 q.2)
        (encPair encGadgetState encUnary) encIntBin :=
      (heq.ite' (const (encOut := encIntBin) v) (const (encOut := encIntBin) 0)).of_enc_eq fun q =>
        by dsimp only [bodyFn]; simp only [decide_eq_true_eq]
    exact (mapWithInput (encA := encUnary) (encB := encIntBin) (f := bodyFn)
      (range.comp htot) hbody).of_enc_eq fun G => congrArg (encList encIntBin) (by
        rw [sparseRow_eq]
        exact List.map_congr_left fun col _ => by
          simp only [List.foldl_cons, List.foldl_nil, zero_add, bodyFn])
  have hP := encEncodedPolytope_mk_polyTime (unary_to_binary.comp hHlen) (unary_to_binary.comp hA)
    (listAppend' hC (listCons' (hpin 1 1) (listCons' (hpin (-1) (-1)) (const []))))
  exact encEncodedCongestionInstance_mk_polyTime hN hcaps hP

/-- For every fixed `γ : ℕ`, `gadgetReduction γ` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_gadgetReduction (γ : ℕ) :
    ComputableInPolyTime (gadgetReduction γ) encCNF encEncodedCongestionInstance := by
  have hiter : ComputableInPolyTime (fun F : Compact3CNF => iterateGadget F γ)
      encCompact3CNF encGadgetState := by
    induction γ with
    | zero => exact const baseGadget
    | succ γ ih =>
        have hpair : ComputableInPolyTime (fun F : Compact3CNF => (F, iterateGadget F γ))
            encCompact3CNF (encPair encCompact3CNF encGadgetState) :=
          (id' (encIn := encCompact3CNF)).prod ih
        exact (computableInPolyTime_stepGadget.comp' hpair).of_enc_eq fun F => by
          rw [iterateGadget_succ]
  have hred : gadgetReduction γ =
      fun φ => toEncodedInstance (iterateGadget (compact3CNFOfCNF φ) γ) :=
    funext (gadgetReduction_eq γ)
  rw [hred]
  exact computableInPolyTime_toEncodedInstance.comp
    (hiter.comp computableInPolyTime_compact3CNFOfCNF)

/-- Universal `O(|V(G_γ)| ^ 7)` polytope encoding size bound for any fixed `γ ≥ 1` and exact-3-CNF
`φ` (stronger than the `O(m ^ (c γ))` bound of Lemma 2.1). -/
theorem polytopeEncodingSize_gadgetReduction_le (γ : ℕ) (hγ : 1 ≤ γ) :
    ∃ C : ℕ, ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length = 3) →
      polytopeEncodingSize (gadgetReduction γ φ).polytope ≤
        C * ((gadgetReduction γ φ).network.numVertices) ^ 7 := by
  refine ⟨9000000 * 4 ^ (3 * γ + 4), fun φ h3 => ?_⟩
  set F := compact3CNFOfCNF φ
  have hFp := compact3CNFOfCNF_props h3
  have hm : 2 ≤ F.clauses.length := hFp.1
  have hr : F.numVars ≤ 3 * F.clauses.length := hFp.2.1.le
  set G := iterateGadget F γ
  set B := 3 * F.clauses.length + 1
  have hB_pos : 1 ≤ B := by omega
  have hG_enc : (encGadgetState G).length ≤ 100000 * B ^ (3 * γ + 4) :=
    length_encGadgetState_iterate_le F hm hr γ γ le_rfl
  have hV_ge_m : F.clauses.length ^ γ ≤ G.numVertices :=
    ((numVertices_iterateGadget_le F hm γ).2.1 hγ).1
  have hm_le_V : F.clauses.length ≤ G.numVertices := by
    have h1 : F.clauses.length ≤ F.clauses.length ^ γ := by
      calc F.clauses.length = F.clauses.length ^ 1 := (pow_one _).symm
        _ ≤ F.clauses.length ^ γ := Nat.pow_le_pow_right (by omega) hγ
    exact h1.trans hV_ge_m
  have h4m : B ≤ 4 * F.clauses.length := by dsimp [B]; omega
  have hpow_le : B ^ (3 * γ + 4) ≤ 4 ^ (3 * γ + 4) * G.numVertices ^ 7 := by
    calc B ^ (3 * γ + 4)
        ≤ (4 * F.clauses.length) ^ (3 * γ + 4) := Nat.pow_le_pow_left h4m _
      _ = 4 ^ (3 * γ + 4) * F.clauses.length ^ (3 * γ + 4) := mul_pow _ _ _
      _ = 4 ^ (3 * γ + 4) * ((F.clauses.length ^ γ) ^ 3 * F.clauses.length ^ 4) := by
          rw [← pow_mul, ← pow_add]; congr 2; omega
      _ ≤ 4 ^ (3 * γ + 4) * (G.numVertices ^ 3 * G.numVertices ^ 4) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hV_ge_m 3)
            (Nat.pow_le_pow_left hm_le_V 4))
      _ = 4 ^ (3 * γ + 4) * G.numVertices ^ 7 := by rw [← pow_add]
  -- Relate `polytopeEncodingSize` to `(encGadgetState G).length` plus the two pin rows.
  set h := G.commodities.length
  set tot := h + G.numAux
  have hH_le : h ≤ (encGadgetState G).length := by
    have h1 := SizedListEncoding.length_le (encA := encPair encNat encNat)
      (encL := encList (encPair encNat encNat)) G.commodities
    have h2 := encGadgetState_commodities_length_le G
    omega
  have hA_le : G.numAux ≤ (encGadgetState G).length := by
    have h2 := encGadgetState_numAux_length_le G
    simp only [encUnary_apply, List.length_replicate] at h2
    exact h2
  have hC_le : (encList encLinearInequality G.constraints).length ≤ (encGadgetState G).length :=
    encGadgetState_constraints_length_le G
  have hpin_le (v b : ℤ) (hv : v.natAbs ≤ 1) (hb : b.natAbs ≤ 1) :
      (encLinearInequality ⟨sparseRow tot [(h, v)], b⟩).length ≤ 10 * tot + 20 := by
    have hrow : (encList encIntBin (sparseRow tot [(h, v)])).length ≤ 5 * tot := by
      refine (length_encList_le encIntBin _ (b := 2) fun z hz => ?_).trans ?_
      · rw [sparseRow_eq] at hz
        simp only [List.mem_map] at hz
        obtain ⟨col, _, rfl⟩ := hz
        simp only [List.foldl_cons, List.foldl_nil, zero_add]
        split_ifs
        · rw [length_encIntBin v]
          have : v.natAbs.size ≤ 1 := Nat.size_le.mpr (by omega)
          omega
        · rw [length_encIntBin 0]; simp
      · rw [sparseRow_length]; omega
    have hb_len : (encIntBin b).length ≤ 2 := by
      rw [length_encIntBin b]
      have : b.natAbs.size ≤ 1 := Nat.size_le.mpr (by omega)
      omega
    simp only [encLinearInequality_apply, encLinearInequalityFields, length_encPair]
    omega
  have henc_app : ∀ (l1 l2 : List LinearInequality),
      (encList encLinearInequality (l1 ++ l2)).length =
        (encList encLinearInequality l1).length + (encList encLinearInequality l2).length := by
    intro l1 l2
    induction l1 with
    | nil => simp [encList_nil]
    | cons x xs ih => simp only [List.cons_append, encList_cons, List.length_append, ih]; omega
  have hcons_app :
      (encList encLinearInequality (G.constraints ++
        [⟨sparseRow tot [(h, 1)], 1⟩, ⟨sparseRow tot [(h, -1)], -1⟩])).length ≤
      (encList encLinearInequality G.constraints).length + 40 * tot + 84 := by
    rw [henc_app]
    have h1 := hpin_le 1 1 (by decide) (by decide)
    have h2 := hpin_le (-1) (-1) (by decide) (by decide)
    simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil]
    omega
  have hnat_h : (encNat h).length ≤ h + 2 := by
    rw [encNat_apply, Nat.size_eq_bits_len]; have := Nat.size_le_self h; omega
  have hnat_a : (encNat G.numAux).length ≤ G.numAux + 2 := by
    rw [encNat_apply, Nat.size_eq_bits_len]; have := Nat.size_le_self G.numAux; omega
  have hpoly_le : polytopeEncodingSize (gadgetReduction γ φ).polytope ≤
      5 * (encGadgetState G).length + 40 * tot + 110 := by
    rw [polytopeEncodingSize_eq, gadgetReduction_eq]
    simp only [encEncodedPolytope_apply, encEncodedPolytopeFields, length_encPair,
      toEncodedInstance_polytope_numDemands, toEncodedInstance_polytope_numAux,
      toEncodedInstance_polytope_constraints]
    change 2 * (encNat h).length + 1 + (2 * (encNat G.numAux).length + 1 +
      (encList encLinearInequality (G.constraints ++
        [⟨sparseRow tot [(h, 1)], 1⟩, ⟨sparseRow tot [(h, -1)], -1⟩])).length) ≤ _
    omega
  have hV_pos : 1 ≤ G.numVertices ^ 7 := Nat.one_le_pow _ _ (by omega)
  have hB_ge : 1 ≤ B ^ (3 * γ + 4) := Nat.one_le_pow _ _ hB_pos
  have htot_le : tot ≤ 2 * (encGadgetState G).length := by dsimp only [tot]; omega
  calc polytopeEncodingSize (gadgetReduction γ φ).polytope
      ≤ 5 * (encGadgetState G).length + 40 * (2 * (encGadgetState G).length) + 110 := by omega
    _ = 85 * (encGadgetState G).length + 110 := by ring
    _ ≤ 85 * (100000 * B ^ (3 * γ + 4)) + 110 * B ^ (3 * γ + 4) := by nlinarith
    _ ≤ 9000000 * (4 ^ (3 * γ + 4) * G.numVertices ^ 7) := by
        have h4 : 1 ≤ 4 ^ (3 * γ + 4) := Nat.one_le_pow _ _ (by omega)
        nlinarith
    _ = (9000000 * 4 ^ (3 * γ + 4)) * (gadgetReduction γ φ).network.numVertices ^ 7 := by
        rw [gadgetReduction_eq, toEncodedInstance_network]; ring

end Papers.arxiv_2009_12291
