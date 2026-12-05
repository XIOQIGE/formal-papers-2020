module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toniann Pitassi, Morgan Shirley, and Thomas
   Watson, "Nondeterministic and Randomized Boolean Hierarchies in Communication Complexity",
   lipics-icalp-2020-92, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.92. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2020_92.TotalCollapse
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Total-Function Separation: Lemma 12 and Theorem 1

Formalizes Section 3.1 of `lipics-icalp-2020-92`:

* **Lemma 12 (`lemma12_bipartite_common_neighbors`)**: In any bipartite graph on `(U, V)` with
  `1 ≥ ε ≥ 2 / |U|` and at least an `ε`-fraction of edges present, there exist distinct
  `u, u' ∈ U` with at least `(ε² / 2) · |V|` common neighbors.
* **Upper bound**: `RP^cc(NonEq) ≤ 2` and `RP(q)^cc(⊕_q NonEq) = O_q(1)`.
* **Lower bound**: `NP(q)^cc(¬(⊕_q NonEq)) = Ω_q(n)` via the inductive rectangle-shrinking
  argument using Lemma 12 and Lemma 8.
* **Theorem 1 (`theorem1`)**: For total two-party Boolean functions and every constant `q : ℕ`,
  `coRP(q)^cc ⊈ NP(q)^cc`, together with the strictness corollaries for the total `NP` and `RP`
  Boolean hierarchies.
-/

public section

namespace Papers.lipics_icalp_2020_92

open Cslib Cslib.Communication Cslib.Probability Finset
open scoped ENNReal

/-! ### Lemma 12: Common neighbors in dense bipartite graphs -/

/-- **Lemma 12**: In a bipartite graph between finite sets `U` and `V` with `2 / |U| ≤ ε ≤ 1`
and at least `ε · |U| · |V|` edges, there exist distinct `u, u' ∈ U` having at least
`(ε² / 2) · |V|` common neighbors. -/
theorem lemma12_bipartite_common_neighbors {U V : Type*} [Fintype U] [Fintype V]
    (E : U → V → Prop) [DecidableRel E] {ε : ℝ}
    (hUpos : 0 < Fintype.card U)
    (hε_lo : 2 / (Fintype.card U : ℝ) ≤ ε)
    (hε_hi : ε ≤ 1)
    (hE : ε * (Fintype.card U : ℝ) * (Fintype.card V : ℝ) ≤
      (#(Finset.univ.filter fun p : U × V => E p.1 p.2) : ℝ)) :
    ∃ u u' : U, u ≠ u' ∧
      (ε ^ 2 / 2) * (Fintype.card V : ℝ) ≤
        (#(Finset.univ.filter fun v : V => E u v ∧ E u' v) : ℝ) := by
  classical
  have hU_rpos : (0 : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast hUpos
  have hU_ge2_r : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by
    have h1 : (2 : ℝ) ≤ ε * (Fintype.card U : ℝ) := (div_le_iff₀ hU_rpos).mp hε_lo
    nlinarith
  have hU_ge2 : 2 ≤ Fintype.card U := by exact_mod_cast hU_ge2_r
  by_cases hV0 : Fintype.card V = 0
  · obtain ⟨u, u', hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card U)
    refine ⟨u, u', hne, ?_⟩
    simp [hV0]
  · have hVpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hV0
    have hV_rpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hVpos
    let edges : Finset (U × V) := Finset.univ.filter fun p : U × V => E p.1 p.2
    let dV (v : V) : ℕ := #(Finset.univ.filter fun u : U => E u v)
    let dU (u : U) : ℕ := #(Finset.univ.filter fun v : V => E u v)
    let common (u u' : U) : ℕ := #(Finset.univ.filter fun v : V => E u v ∧ E u' v)
    let ε' : ℝ := (#edges : ℝ) / ((Fintype.card U : ℝ) * (Fintype.card V : ℝ))
    have hUV_rpos : (0 : ℝ) < (Fintype.card U : ℝ) * (Fintype.card V : ℝ) :=
      mul_pos hU_rpos hV_rpos
    have hε_le : ε ≤ ε' := by
      rw [le_div_iff₀ hUV_rpos]
      simpa [mul_assoc] using hE
    have hε'_lo : 2 / (Fintype.card U : ℝ) ≤ ε' := hε_lo.trans hε_le
    have hε_nonneg : 0 ≤ ε := le_trans (by positivity) hε_lo
    have hε'_nonneg : 0 ≤ ε' := hε_nonneg.trans hε_le
    have hsum_dV : ∑ v : V, dV v = #edges := by
      have h1 : #edges = ∑ v : V, #(edges.filter fun p => p.2 = v) := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ⟨u, v⟩; simp
        · intro v₁ _ v₂ _ hne
          exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
            hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      rw [h1]
      refine Finset.sum_congr rfl fun v _ => ?_
      refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
      · intro u hu
        simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact ⟨hu, trivial⟩
      · intro u₁ _ u₂ _ h; exact (Prod.mk.inj h).1
      · intro p hp
        simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases p with ⟨u, v'⟩
        rcases hp with ⟨hEuv, rfl⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEuv⟩, rfl⟩
    have hsum_dU : ∑ u : U, dU u = #edges := by
      have h1 : #edges = ∑ u : U, #(edges.filter fun p => p.1 = u) := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ⟨u, v⟩; simp
        · intro u₁ _ u₂ _ hne
          exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
            hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      rw [h1]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.card_bij (fun v _ => (u, v)) ?_ ?_ ?_
      · intro v hv
        simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨hv, trivial⟩
      · intro v₁ _ v₂ _ h; exact (Prod.mk.inj h).2
      · intro p hp
        simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases p with ⟨u', v⟩
        rcases hp with ⟨hEuv, rfl⟩
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEuv⟩, rfl⟩
    have hsum_common : ∑ u : U, ∑ u' : U, common u u' = ∑ v : V, (dV v) ^ 2 := by
      have hlhs : ∑ u : U, ∑ u' : U, common u u' =
          ∑ u : U, ∑ u' : U, ∑ v : V, if E u v ∧ E u' v then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        dsimp only [common]; rw [Finset.card_filter]
      rw [hlhs]
      calc ∑ u : U, ∑ u' : U, ∑ v : V, (if E u v ∧ E u' v then 1 else 0)
          = ∑ u : U, ∑ v : V, ∑ u' : U, (if E u v ∧ E u' v then 1 else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ v : V, ∑ u : U, ∑ u' : U, (if E u v ∧ E u' v then 1 else 0) := Finset.sum_comm
        _ = ∑ v : V, (dV v) ^ 2 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have hinner : ∀ u : U,
                ∑ u' : U, (if E u v ∧ E u' v then 1 else 0) =
                  (if E u v then 1 else 0) * dV v := fun u => by
              by_cases huv : E u v
              · simp only [huv, true_and, ↓reduceIte, one_mul]
                dsimp only [dV]; rw [Finset.card_filter]
              · simp [huv]
            simp_rw [hinner, ← Finset.sum_mul]
            rw [sq]
            congr 1
            dsimp only [dV]; rw [Finset.card_filter]
    have hcs : ((#edges : ℝ) ^ 2) ≤ (Fintype.card V : ℝ) * ∑ v : V, (dV v : ℝ) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
        (f := fun v : V => (dV v : ℝ))
      have hsum_r : ∑ v : V, (dV v : ℝ) = (#edges : ℝ) := by exact_mod_cast hsum_dV
      simpa [hsum_r, Finset.card_univ] using h
    have hedges_eq : (#edges : ℝ) = ε' * (Fintype.card U : ℝ) * (Fintype.card V : ℝ) := by
      dsimp only [ε']
      field_simp [hU_rpos.ne', hV_rpos.ne']
    have hsq_lb :
        ε' ^ 2 * (Fintype.card U : ℝ) ^ 2 * (Fintype.card V : ℝ) ≤
          ∑ v : V, (dV v : ℝ) ^ 2 := by
      have hmul : (Fintype.card V : ℝ) *
            (ε' ^ 2 * (Fintype.card U : ℝ) ^ 2 * (Fintype.card V : ℝ)) ≤
          (Fintype.card V : ℝ) * ∑ v : V, (dV v : ℝ) ^ 2 := by
        calc (Fintype.card V : ℝ) *
              (ε' ^ 2 * (Fintype.card U : ℝ) ^ 2 * (Fintype.card V : ℝ))
            = (ε' * (Fintype.card U : ℝ) * (Fintype.card V : ℝ)) ^ 2 := by ring
          _ = (#edges : ℝ) ^ 2 := by rw [hedges_eq]
          _ ≤ (Fintype.card V : ℝ) * ∑ v : V, (dV v : ℝ) ^ 2 := hcs
      exact le_of_mul_le_mul_left hmul hV_rpos
    let offDiag : Finset (U × U) := Finset.univ.filter fun p : U × U => p.1 ≠ p.2
    have hsplit : ∑ p ∈ offDiag, (common p.1 p.2 : ℝ) + (#edges : ℝ) =
        ∑ v : V, (dV v : ℝ) ^ 2 := by
      have hnat : ∑ p ∈ offDiag, common p.1 p.2 + #edges = ∑ v : V, (dV v) ^ 2 := by
        rw [← hsum_common, ← hsum_dU]
        have hdiag : ∑ u : U, dU u = ∑ u : U, common u u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp [dU, common]
        rw [hdiag]
        have hpair : ∑ u : U, ∑ u' : U, common u u' =
            ∑ p : U × U, common p.1 p.2 :=
          (Fintype.sum_prod_type fun p : U × U => common p.1 p.2).symm
        rw [hpair, ← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (U × U)))
          (p := fun p : U × U => p.1 ≠ p.2)]
        congr 1
        refine Finset.sum_bij (fun u _ => (u, u)) ?_ ?_ ?_ ?_
        · intro u _; simp
        · intro u₁ _ u₂ _ h; exact (Prod.mk.inj h).1
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
          exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp⟩
        · intro u _; rfl
      exact_mod_cast hnat
    have hoff_card : #offDiag = Fintype.card U * Fintype.card U - Fintype.card U := by
      have hcompl : #(Finset.univ.filter fun p : U × U => p.1 = p.2) = Fintype.card U := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h
          have h1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext h (h1.symm.trans (h.trans h2))
        · intro u _; exact ⟨(u, u), by simp, rfl⟩
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (U × U)))
        (p := fun p : U × U => p.1 ≠ p.2)
      simp only [Finset.card_univ, Fintype.card_prod, not_not, hcompl] at htot
      dsimp only [offDiag]
      omega
    have hoff_ne : offDiag.Nonempty := by
      rw [← Finset.card_pos, hoff_card]
      have hmul : Fintype.card U < Fintype.card U * Fintype.card U := by nlinarith
      omega
    have hoff_le_sq : (#offDiag : ℝ) ≤ (Fintype.card U : ℝ) ^ 2 := by
      have hnat : #offDiag ≤ Fintype.card U * Fintype.card U := by rw [hoff_card]; omega
      have hreal : (#offDiag : ℝ) ≤ (Fintype.card U : ℝ) * (Fintype.card U : ℝ) := by
        exact_mod_cast hnat
      simpa [sq] using hreal
    have hhalf : (ε' ^ 2 / 2) * (Fintype.card U : ℝ) ^ 2 * (Fintype.card V : ℝ) ≤
        ∑ p ∈ offDiag, (common p.1 p.2 : ℝ) := by
      have h1 : (2 : ℝ) ≤ ε' * (Fintype.card U : ℝ) := (div_le_iff₀ hU_rpos).mp hε'_lo
      have h2 : ε' * (Fintype.card U : ℝ) * (Fintype.card V : ℝ) ≤
          (ε' ^ 2 / 2) * (Fintype.card U : ℝ) ^ 2 * (Fintype.card V : ℝ) := by
        have h3 : (2 : ℝ) * ε' * (Fintype.card U : ℝ) ≤ ε' ^ 2 * (Fintype.card U : ℝ) ^ 2 := by
          nlinarith
        nlinarith
      linarith
    have havg : (#offDiag : ℝ) * ((ε' ^ 2 / 2) * (Fintype.card V : ℝ)) ≤
        ∑ p ∈ offDiag, (common p.1 p.2 : ℝ) := by
      have hnn : 0 ≤ (ε' ^ 2 / 2) * (Fintype.card V : ℝ) :=
        mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (Nat.cast_nonneg _)
      calc (#offDiag : ℝ) * ((ε' ^ 2 / 2) * (Fintype.card V : ℝ))
          ≤ (Fintype.card U : ℝ) ^ 2 * ((ε' ^ 2 / 2) * (Fintype.card V : ℝ)) :=
            mul_le_mul_of_nonneg_right hoff_le_sq hnn
        _ = (ε' ^ 2 / 2) * (Fintype.card U : ℝ) ^ 2 * (Fintype.card V : ℝ) := by ring
        _ ≤ ∑ p ∈ offDiag, (common p.1 p.2 : ℝ) := hhalf
    by_contra hnone
    push Not at hnone
    have hlt : ∑ p ∈ offDiag, (common p.1 p.2 : ℝ) <
        ∑ _p ∈ offDiag, (ε ^ 2 / 2) * (Fintype.card V : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty hoff_ne fun p hp => ?_
      exact hnone p.1 p.2 (Finset.mem_filter.mp hp).2
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hε_sq : (ε ^ 2 / 2) * (Fintype.card V : ℝ) ≤ (ε' ^ 2 / 2) * (Fintype.card V : ℝ) := by
      have hsq : ε ^ 2 ≤ ε' ^ 2 := by nlinarith
      nlinarith
    have hle : (#offDiag : ℝ) * ((ε ^ 2 / 2) * (Fintype.card V : ℝ)) ≤
        (#offDiag : ℝ) * ((ε' ^ 2 / 2) * (Fintype.card V : ℝ)) :=
      mul_le_mul_of_nonneg_left hε_sq (Nat.cast_nonneg _)
    linarith

/-! ### `NonEq` and `⊕_q NonEq`: `RP^cc` upper bound -/

/-- The total non-equality function `NonEq_n : {0,1}^n × {0,1}^n → {0,1}`. -/
@[expose] def nonEq (n : ℕ) (x y : BitString n) : Bool :=
  decide (x ≠ y)

/-- The `q`-block parity of non-equality `⊕_q NonEq : ({0,1}^n)^q × ({0,1}^n)^q → {0,1}`. -/
@[expose] def parityNonEq (q n : ℕ) (x y : Fin q → BitString n) : Bool :=
  parityVec q fun i => nonEq n (x i) (y i)

/-- Modulo-2 inner product of two `n`-bit strings. -/
private def bitInnerProd {n : ℕ} (x r : BitString n) : Bool :=
  parityVec n fun j => x j && r j

private theorem bitInnerProd_update_not {n : ℕ} (x r : BitString n) (j₀ : Fin n) :
    bitInnerProd x (Function.update r j₀ (!r j₀)) =
      xor (bitInnerProd x r) (x j₀) := by
  classical
  let S₁ : Finset (Fin n) := Finset.univ.filter fun j : Fin n => (x j && r j) = true
  let S₂ : Finset (Fin n) := Finset.univ.filter fun j : Fin n =>
    (x j && Function.update r j₀ (!r j₀) j) = true
  change decide (Odd #S₂) = xor (decide (Odd #S₁)) (x j₀)
  by_cases hx : x j₀ = false
  · have hEq : S₂ = S₁ := by
      ext j
      by_cases hj : j = j₀
      · subst hj; simp [S₁, S₂, hx]
      · simp [S₁, S₂, hj]
    rw [hx, Bool.xor_false, hEq]
  · have hxt : x j₀ = true := Bool.eq_true_of_not_eq_false hx
    rw [hxt, Bool.xor_true]
    by_cases hr : r j₀ = false
    · have hS2 : S₂ = insert j₀ S₁ := by
        ext j
        by_cases hj : j = j₀
        · subst hj; simp [S₁, S₂, hxt, hr]
        · simp [S₁, S₂, hj]
      have hnot : j₀ ∉ S₁ := by simp [S₁, hr]
      have hcard : #S₂ = #S₁ + 1 := by rw [hS2, Finset.card_insert_of_notMem hnot]
      rw [hcard]
      by_cases ho : Odd #S₁ <;> simp [Nat.odd_add_one, ho]
    · have hrt : r j₀ = true := Bool.eq_true_of_not_eq_false hr
      have hS1 : S₁ = insert j₀ S₂ := by
        ext j
        by_cases hj : j = j₀
        · subst hj; simp [S₁, S₂, hxt, hrt]
        · simp [S₁, S₂, hj]
      have hnot : j₀ ∉ S₂ := by simp [S₂, hrt]
      have hcard : #S₁ = #S₂ + 1 := by rw [hS1, Finset.card_insert_of_notMem hnot]
      rw [hcard]
      by_cases ho : Odd #S₂ <;> simp [Nat.odd_add_one, ho]

/-- Standard 2-bit public-coin `RP^cc` protocol for `NonEq_n`. -/
private noncomputable def nonEqRPcc (n : ℕ) : RPcc (BitString n) (BitString n) :=
  (PMF.uniformOfFintype (BitString n)).map fun r =>
    .alice (fun x => bitInnerProd x r)
      (.bob (fun y => bitInnerProd y r) (.output false) (.output true))
      (.bob (fun y => bitInnerProd y r) (.output true) (.output false))

private theorem nonEqRPcc_depth (n : ℕ) : PublicCoin.depth (nonEqRPcc n) ≤ 2 := by
  rw [PublicCoin.depth_le_iff]
  intro p hp
  simp only [nonEqRPcc, PMF.mem_support_map_iff] at hp
  obtain ⟨r, _, rfl⟩ := hp
  simp [Protocol.depth]

private theorem nonEqRPcc_computes (n : ℕ) :
    RPcc.Computes (nonEqRPcc n) (ofTotalComm (nonEq n)) := by
  intro x y b hF
  have hb : b = nonEq n x y := Option.some.inj hF.symm
  subst hb
  let step (r : BitString n) : Protocol (BitString n) (BitString n) Bool :=
    .alice (fun x => bitInnerProd x r)
      (.bob (fun y => bitInnerProd y r) (.output false) (.output true))
      (.bob (fun y => bitInnerProd y r) (.output true) (.output false))
  have hrun : ∀ r, (step r).run x y = decide (bitInnerProd x r ≠ bitInnerProd y r) := fun r => by
    simp only [step, Protocol.run_alice, Protocol.run_bob]
    cases bitInnerProd x r <;> cases bitInnerProd y r <;> rfl
  by_cases hxy : x = y
  · subst hxy
    have hne : nonEq n x x = false := by simp [nonEq]
    rw [hne]
    intro p hp
    simp only [nonEqRPcc, PMF.mem_support_map_iff] at hp
    obtain ⟨r, _, rfl⟩ := hp
    change (step r).run x x = false; rw [hrun]; simp
  · have hne : nonEq n x y = true := by simp [nonEq, hxy]
    rw [hne]
    have hdiff : ∃ j₀ : Fin n, x j₀ ≠ y j₀ := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨j₀, hj₀⟩ := hdiff
    let flip (r : BitString n) : BitString n := Function.update r j₀ (!r j₀)
    have hflip_inv : ∀ r, flip (flip r) = r := fun r => by
      funext j
      by_cases hj : j = j₀
      · subst hj; simp [flip]
      · simp [flip, Function.update_of_ne hj]
    have hflip_iff : ∀ r,
        bitInnerProd x (flip r) ≠ bitInnerProd y (flip r) ↔
          bitInnerProd x r = bitInnerProd y r := fun r => by
      rw [bitInnerProd_update_not, bitInnerProd_update_not]
      cases hx : x j₀ <;> cases hy : y j₀ <;>
        cases h1 : bitInnerProd x r <;> cases h2 : bitInnerProd y r <;> simp_all
    let good : Finset (BitString n) :=
      Finset.univ.filter fun r => bitInnerProd x r ≠ bitInnerProd y r
    let bad : Finset (BitString n) :=
      Finset.univ.filter fun r => bitInnerProd x r = bitInnerProd y r
    have hcard_eq : #good = #bad := by
      refine Finset.card_bij (fun r _ => flip r) ?_ ?_ ?_
      · intro r hr
        simp only [good, bad, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        by_contra hne'
        exact hr ((hflip_iff r).mp hne')
      · intro r₁ _ r₂ _ h
        calc r₁ = flip (flip r₁) := (hflip_inv r₁).symm
          _ = flip (flip r₂) := by rw [h]
          _ = r₂ := hflip_inv r₂
      · intro r hr
        refine ⟨flip r, ?_, hflip_inv r⟩
        simp only [good, bad, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact (hflip_iff r).mpr hr
    have hcard_sum : #good + #bad = Fintype.card (BitString n) := by
      simpa [good, bad, not_not] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (BitString n)))
        (p := fun r => bitInnerProd x r ≠ bitInnerProd y r)
    have hgood_double : 2 * #good = Fintype.card (BitString n) := by omega
    change (1 / 2 : ℝ) ≤ ((nonEqRPcc n).toOuterMeasure {p | p.run x y = true}).toReal
    have hsum : ((nonEqRPcc n).toOuterMeasure {p | p.run x y = true}).toReal =
        (#good : ℝ) / (Fintype.card (BitString n) : ℝ) := by
      rw [nonEqRPcc, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_toReal]
      trans ∑ _r ∈ good, (1 : ℝ) / (Fintype.card (BitString n) : ℝ)
      · rw [← Finset.sum_subset (Finset.subset_univ good)]
        · refine Finset.sum_congr rfl fun r hr => ?_
          have hmem : r ∈ step ⁻¹' {p | p.run x y = true} := by
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, hrun, decide_eq_true_eq]
            exact (Finset.mem_filter.mp hr).2
          split_ifs with h
          · simp [PMF.uniformOfFintype_apply]
          · exact absurd hmem h
        · intro r _ hr
          have hnot : r ∉ step ⁻¹' {p | p.run x y = true} := by
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, hrun, decide_eq_true_eq]
            simpa [good] using hr
          split_ifs with h
          · exact absurd h hnot
          · rfl
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hsum]
    have hpos : (0 : ℝ) < (Fintype.card (BitString n) : ℝ) := by
      have : 0 < Fintype.card (BitString n) := Fintype.card_pos
      exact_mod_cast this
    have hreal : (2 : ℝ) * (#good : ℝ) = (Fintype.card (BitString n) : ℝ) := by
      exact_mod_cast hgood_double
    rw [le_div_iff₀ hpos]
    linarith

/-- `RP^cc(NonEq_n) ≤ 2`. -/
theorem rpCcComplexity_nonEq_le (n : ℕ) :
    rpCcComplexity (ofTotalComm (nonEq n)) ≤ 2 :=
  (rpCcComplexity_le_of_computes (nonEqRPcc_computes n)).trans (nonEqRPcc_depth n)

/-- Pulling back a communication function does not increase `RP(q)^cc` complexity. -/
theorem rpqCcComplexity_comap_le (q : ℕ) {X Y X' Y' : Type*} (f : X' → X) (g : Y' → Y)
    (F : PartialCommFun X Y) :
    rpqCcComplexity q (fun x' y' => F (f x') (g y')) ≤ rpqCcComplexity q F := by
  refine le_rpqCcComplexity_iff.mpr fun P hP => ?_
  let P' : RPqCc q X' Y' := fun i => (P i).map fun p => p.comap f g
  have hcomp : RPqCc.Computes P' (fun x' y' => F (f x') (g y')) := by
    intro x' y' b hF
    obtain ⟨v, hv, hvb⟩ := hP (f x') (g y') b hF
    refine ⟨v, fun i => ?_, hvb⟩
    cases hvi : v i
    · intro p hp
      simp only [P', PMF.mem_support_map_iff] at hp
      obtain ⟨p₀, hp₀, rfl⟩ := hp
      rw [Protocol.run_comap]
      have h0 := hv i
      rw [hvi] at h0
      exact h0 p₀ hp₀
    · change (1 / 2 : ℝ) ≤
        ((P' i).toOuterMeasure {p | p.run x' y' = true}).toReal
      rw [show P' i = (P i).map fun p => p.comap f g from rfl, PMF.toOuterMeasure_map_apply]
      have hpre : (fun p : Protocol X Y Bool => p.comap f g) ⁻¹' {p | p.run x' y' = true} =
          {p₀ | p₀.run (f x') (g y') = true} := by
        ext p₀; simp
      rw [hpre]
      have h1 := hv i
      rw [hvi] at h1
      exact h1
  refine (rpqCcComplexity_le_of_computes hcomp).trans ?_
  rw [RPqCc.cost_eq_sum, RPqCc.cost_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [PublicCoin.depth_le_iff]
  intro p hp
  simp only [P', PMF.mem_support_map_iff] at hp
  obtain ⟨p₀, hp₀, rfl⟩ := hp
  simpa using PublicCoin.depth_le_depth hp₀

/-- Pulling back a communication function does not increase `NP(q)^cc` complexity. -/
theorem npqCcComplexity_comap_le (q : ℕ) {X Y X' Y' : Type*} (f : X' → X) (g : Y' → Y)
    (F : PartialCommFun X Y) :
    npqCcComplexity q (fun x' y' => F (f x') (g y')) ≤ npqCcComplexity q F := by
  refine le_npqCcComplexity_iff.mpr fun P hP => ?_
  let P' : NPqCc q X' Y' := fun i => (P i).map fun r => (f ⁻¹' r.1, g ⁻¹' r.2)
  have hcomp : NPqCc.Computes P' (fun x' y' => F (f x') (g y')) := by
    intro x' y' b hF
    have hev : NPqCc.eval P' x' y' = NPqCc.eval P (f x') (g y') := by
      simp only [NPqCc.eval_eq_delta]
      congr 1
      funext i
      rw [Bool.eq_iff_iff, NPcc.eval_eq_true_iff, NPcc.eval_eq_true_iff]
      simp [P', NPcc.accepts_iff]
    rw [hev]
    exact hP (f x') (g y') b hF
  refine (npqCcComplexity_le_of_computes hcomp).trans ?_
  have hcost : NPqCc.cost P' ≤ NPqCc.cost P := by
    rw [NPqCc.cost_eq_sum, NPqCc.cost_eq_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp [NPcc.cost_eq_clog, P']
  exact_mod_cast hcost

/-- Constant `RP(q)^cc` upper bound for `⊕_q NonEq`. -/
theorem rpqCcComplexity_parityNonEq_le (q n : ℕ) :
    rpqCcComplexity q (ofTotalComm (parityNonEq q n)) ≤
      (max 1 (q * max 1 q) * (2 * q) : ℕ) := by
  have hpar : rpqCcParityComplexity q (ofTotalComm (parityNonEq q n)) ≤ (2 * q : ℕ) := by
    let P : RPqCc q (Fin q → BitString n) (Fin q → BitString n) :=
      fun i => (nonEqRPcc n).map fun p => p.comap (fun x => x i) (fun y => y i)
    have hcomp : RPqCc.ComputesParity P (ofTotalComm (parityNonEq q n)) := by
      intro x y b hF
      have hb : b = parityNonEq q n x y := Option.some.inj hF.symm
      subst hb
      refine ⟨fun i => nonEq n (x i) (y i), fun i => ?_, rfl⟩
      have hvalid := nonEqRPcc_computes n (x i) (y i) (nonEq n (x i) (y i)) rfl
      dsimp only
      cases hv : nonEq n (x i) (y i)
      · intro p hp
        simp only [P, PMF.mem_support_map_iff] at hp
        obtain ⟨p₀, hp₀, rfl⟩ := hp
        rw [Protocol.run_comap]
        rw [hv] at hvalid
        exact hvalid p₀ hp₀
      · change (1 / 2 : ℝ) ≤
          ((P i).toOuterMeasure {p | p.run x y = true}).toReal
        rw [show P i = (nonEqRPcc n).map fun p => p.comap (fun x => x i) (fun y => y i) from rfl,
          PMF.toOuterMeasure_map_apply]
        have hpre : (fun p : Protocol (BitString n) (BitString n) Bool =>
              p.comap (fun x : Fin q → BitString n => x i)
                (fun y : Fin q → BitString n => y i)) ⁻¹' {p | p.run x y = true} =
            {p₀ | p₀.run (x i) (y i) = true} := by ext p₀; simp
        rw [hpre]
        rw [hv] at hvalid
        exact hvalid
    refine (rpqCcParityComplexity_le_of_computes hcomp).trans ?_
    rw [RPqCc.cost_eq_sum]
    calc ∑ i : Fin q, PublicCoin.depth (P i)
        ≤ ∑ _i : Fin q, (2 : ℕ∞) := Finset.sum_le_sum fun i _ => by
          rw [PublicCoin.depth_le_iff]
          intro p hp
          simp only [P, PMF.mem_support_map_iff] at hp
          obtain ⟨p₀, hp₀, rfl⟩ := hp
          simpa using (PublicCoin.depth_le_depth hp₀).trans (nonEqRPcc_depth n)
      _ = ((2 * q : ℕ) : ℕ∞) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc rpqCcComplexity q (ofTotalComm (parityNonEq q n))
      ≤ ((max 1 (q * max 1 q) : ℕ) : ℕ∞) *
          rpqCcParityComplexity q (ofTotalComm (parityNonEq q n)) := (lemma8_rpCc q _).2
    _ ≤ ((max 1 (q * max 1 q) : ℕ) : ℕ∞) * ((2 * q : ℕ) : ℕ∞) := mul_le_mul_right hpar _
    _ = ((max 1 (q * max 1 q) * (2 * q) : ℕ) : ℕ∞) := by push_cast; rfl

/-! ### `Ω_q(n)` lower bound on `NP(q)^cc(¬(⊕_q NonEq))` -/

/-- Concatenate a `j`-block prefix `a` and a `(q - j)`-block suffix `s` into a `q`-block tuple. -/
private def joinBlocks {q j n : ℕ} (hj : j ≤ q) (a : Fin j → BitString n)
    (s : Fin (q - j) → BitString n) : Fin q → BitString n :=
  fun i => if h : (i : ℕ) < j then a ⟨i, h⟩ else s ⟨(i : ℕ) - j, by omega⟩

private theorem joinBlocks_lt {q j n : ℕ} (hj : j ≤ q) (a : Fin j → BitString n)
    (s : Fin (q - j) → BitString n) (i : Fin q) (h : (i : ℕ) < j) :
    joinBlocks hj a s i = a ⟨i, h⟩ := by
  simp [joinBlocks, h]

private theorem joinBlocks_ge {q j n : ℕ} (hj : j ≤ q) (a : Fin j → BitString n)
    (s : Fin (q - j) → BitString n) (i : Fin q) (h : ¬(i : ℕ) < j) :
    joinBlocks hj a s i = s ⟨(i : ℕ) - j, by omega⟩ := by
  simp [joinBlocks, h]

private theorem parityNonEq_joinBlocks_diag {q j n : ℕ} (hj : j ≤ q)
    {a b : Fin j → BitString n} (hab : ∀ t : Fin j, a t ≠ b t)
    (s : Fin (q - j) → BitString n) :
    parityNonEq q n (joinBlocks hj a s) (joinBlocks hj b s) = decide (Odd j) := by
  simp only [parityNonEq, parityVec_eq_decide_odd]
  congr 2
  have hcard : (Finset.univ.filter fun i : Fin q =>
      nonEq n (joinBlocks hj a s i) (joinBlocks hj b s i) = true).card = j := by
    have hbij : (Finset.univ.filter fun i : Fin q =>
          nonEq n (joinBlocks hj a s i) (joinBlocks hj b s i) = true).card =
        (Finset.univ : Finset (Fin j)).card := by
      refine Finset.card_bij (fun i hi => ⟨(i : ℕ), ?_⟩) ?_ ?_ ?_
      · have hne : joinBlocks hj a s i ≠ joinBlocks hj b s i := by
          simpa [nonEq] using (Finset.mem_filter.mp hi).2
        by_contra hge
        rw [joinBlocks_ge hj a s i hge, joinBlocks_ge hj b s i hge] at hne
        exact hne rfl
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro t _
        refine ⟨⟨t, by omega⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonEq, decide_eq_true_eq]
        rw [joinBlocks_lt hj a s _ t.isLt, joinBlocks_lt hj b s _ t.isLt]
        exact hab t
    simpa using hbij
  exact hcard

/-- Prepend a single block `u` onto a `(q - (j + 1))`-block suffix `v` to form a `(q - j)`-block
suffix. -/
private def consBlock {q j n : ℕ} (hj : j < q) (u : BitString n)
    (v : Fin (q - (j + 1)) → BitString n) : Fin (q - j) → BitString n :=
  fun t => if h : (t : ℕ) = 0 then u else v ⟨(t : ℕ) - 1, by omega⟩

private theorem joinBlocks_snoc_eq_consBlock {q j n : ℕ} (hj : j < q)
    (a : Fin j → BitString n) (u : BitString n) (v : Fin (q - (j + 1)) → BitString n) :
    joinBlocks (Nat.succ_le_of_lt hj) (Fin.snoc a u) v =
      joinBlocks hj.le a (consBlock hj u v) := by
  funext i
  by_cases h1 : (i : ℕ) < j
  · have h2 : (i : ℕ) < j + 1 := by omega
    rw [joinBlocks_lt _ _ _ i h2, joinBlocks_lt _ _ _ i h1]
    have hcast : (⟨(i : ℕ), h2⟩ : Fin (j + 1)) = (⟨(i : ℕ), h1⟩ : Fin j).castSucc := rfl
    rw [hcast, Fin.snoc_castSucc]
  · by_cases h2 : (i : ℕ) = j
    · have hlt : (i : ℕ) < j + 1 := by omega
      rw [joinBlocks_lt _ _ _ i hlt, joinBlocks_ge _ _ _ i h1]
      have hlast : (⟨(i : ℕ), hlt⟩ : Fin (j + 1)) = Fin.last j := Fin.ext h2
      rw [hlast, Fin.snoc_last]
      simp [consBlock, h2]
    · have hge : ¬(i : ℕ) < j + 1 := by omega
      rw [joinBlocks_ge _ _ _ i hge, joinBlocks_ge _ _ _ i h1]
      have hne0 : ¬((i : ℕ) - j = 0) := by omega
      simp only [consBlock, dite_false, hne0]
      congr 1

/-- Core lower bound for parity-form `NP(q)^cc` protocols computing `¬(⊕_q NonEq)`:
any protocol of cost `k` must satisfy `n < (2 ^ q - 1) * k + 2 ^ (q - 1)` when `q ≥ 1`. -/
theorem not_computesParity_neg_parityNonEq_of_le {q n : ℕ} (hq : 1 ≤ q)
    (P : NPqCc q (Fin q → BitString n) (Fin q → BitString n))
    (hP : NPqCc.ComputesParity P (ofTotalComm fun x y => !parityNonEq q n x y))
    (hbound : (2 ^ q - 1) * NPqCc.cost P + 2 ^ (q - 1) ≤ n) :
    False := by
  classical
  set k := NPqCc.cost P
  have htotal_rects : ∑ i : Fin q, (P i).length ≤ 2 ^ k := by
    calc ∑ i : Fin q, (P i).length
        ≤ 1 + ∑ i : Fin q, (P i).length := Nat.le_add_left _ 1
      _ ≤ ∏ i : Fin q, ((P i).length + 1) := one_add_sum_le_prod_add_one _
      _ ≤ ∏ i : Fin q, 2 ^ NPcc.cost (P i) :=
          Finset.prod_le_prod fun i _ => NPcc.length_add_one_le_two_pow_cost (P i)
      _ = 2 ^ k := by
          change ∏ i : Fin q, 2 ^ NPcc.cost (P i) = 2 ^ ∑ i : Fin q, NPcc.cost (P i)
          rw [Finset.prod_pow_eq_pow_sum]
  have hinv : ∀ j : ℕ, (hj : j ≤ q) →
      ∃ (I : Finset (Fin q)) (a b : Fin j → BitString n)
        (S : Finset (Fin (q - j) → BitString n)),
        #I = j ∧
        (∀ t : Fin j, a t ≠ b t) ∧
        2 ^ (n * (q - j)) ≤ #S * 2 ^ ((2 ^ j - 1) * (2 * k + 1)) ∧
        (∀ i ∈ I, ∃ r ∈ P i, ∀ s ∈ S, ∀ s' ∈ S,
          joinBlocks hj a s ∈ r.1 ∧ joinBlocks hj b s' ∈ r.2) := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨∅, Fin.elim0, Fin.elim0, Finset.univ, rfl, fun t => t.elim0, ?_,
        fun _ hi => by cases hi⟩
      have hcard : #(Finset.univ : Finset (Fin (q - 0) → BitString n)) = 2 ^ (n * (q - 0)) := by
        simp [Fintype.card_pi, ← pow_mul]
      simp [hcard]
    | succ j ih =>
      intro hj1
      have hj : j < q := Nat.lt_of_succ_le hj1
      obtain ⟨I, a, b, S, hIcard, hab, hSsize, hIrect⟩ := ih hj.le
      -- Every diagonal input `(a s, b s)` must be covered by some `r ∈ P i` with `i ∉ I`.
      have hcover : ∀ s ∈ S, ∃ i : Fin q, i ∉ I ∧ ∃ r ∈ P i,
          joinBlocks hj.le a s ∈ r.1 ∧ joinBlocks hj.le b s ∈ r.2 := by
        intro s hs
        by_contra hnone
        push Not at hnone
        have heval_i : ∀ i : Fin q,
            NPcc.eval (P i) (joinBlocks hj.le a s) (joinBlocks hj.le b s) = decide (i ∈ I) := by
          intro i
          by_cases hi : i ∈ I
          · obtain ⟨r, hr, hrect⟩ := hIrect i hi
            have hacc : NPcc.Accepts (P i) (joinBlocks hj.le a s) (joinBlocks hj.le b s) :=
              ⟨r, hr, hrect s hs s hs⟩
            simp [hi, (NPcc.eval_eq_true_iff _ _ _).mpr hacc]
          · simp only [hi, decide_false]
            rw [NPcc.eval_eq_false_iff]
            rintro ⟨r, hr, hxr, hyr⟩
            exact hnone i hi r hr hxr hyr
        have hPval : NPqCc.evalParity P (joinBlocks hj.le a s) (joinBlocks hj.le b s) =
            decide (Odd j) := by
          simp only [NPqCc.evalParity_eq_parityVec, parityVec_eq_decide_odd, heval_i,
            decide_eq_true_eq]
          congr 2
          have hflt : (Finset.univ.filter fun i : Fin q => i ∈ I) = I := by ext i; simp
          rw [hflt, hIcard]
        have hcorr := hP (joinBlocks hj.le a s) (joinBlocks hj.le b s)
          (!parityNonEq q n (joinBlocks hj.le a s) (joinBlocks hj.le b s)) rfl
        rw [hPval, parityNonEq_joinBlocks_diag hj.le hab s] at hcorr
        cases decide (Odd j) <;> simp at hcorr
      -- Collect all candidate pairs `(i, r)` with `i ∉ I` and `r ∈ P i`.
      let cands : List (Fin q × (Set (Fin q → BitString n) × Set (Fin q → BitString n))) :=
        ((List.finRange q).filter fun i => decide (i ∉ I)).flatMap fun i =>
          (P i).map fun r => (i, r)
      have hcands_len : cands.length ≤ 2 ^ k := by
        have hlen_le : cands.length ≤ ∑ i : Fin q, (P i).length := by
          simp only [cands, List.length_flatMap, List.length_map]
          have hnodup : ((List.finRange q).filter fun i => decide (i ∉ I)).Nodup :=
            (List.nodup_finRange q).filter _
          rw [← List.sum_toFinset _ hnodup]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        exact hlen_le.trans htotal_rects
      have hS_sub : S ⊆ cands.toFinset.biUnion fun c =>
          S.filter fun s => joinBlocks hj.le a s ∈ c.2.1 ∧ joinBlocks hj.le b s ∈ c.2.2 := by
        intro s hs
        obtain ⟨i, hi, r, hr, hxr, hyr⟩ := hcover s hs
        refine Finset.mem_biUnion.mpr ⟨(i, r), ?_, Finset.mem_filter.mpr ⟨hs, hxr, hyr⟩⟩
        rw [List.mem_toFinset]
        simp only [cands, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, List.mem_map]
        exact ⟨i, hi, r, hr, rfl⟩
      have hS_le_sum : #S ≤ ∑ c ∈ cands.toFinset,
          #(S.filter fun s => joinBlocks hj.le a s ∈ c.2.1 ∧ joinBlocks hj.le b s ∈ c.2.2) :=
        (Finset.card_le_card hS_sub).trans Finset.card_biUnion_le
      have hcands_ne : cands.toFinset.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty] at hS_le_sum
        have hS0 : #S = 0 := Nat.le_zero.mp hS_le_sum
        rw [hS0, zero_mul] at hSsize
        have hpos : 0 < 2 ^ (n * (q - j)) := Nat.two_pow_pos _
        omega
      obtain ⟨c_star, hc_mem, hc_max⟩ := Finset.exists_max_image cands.toFinset
        (fun c => #(S.filter fun s =>
          joinBlocks hj.le a s ∈ c.2.1 ∧ joinBlocks hj.le b s ∈ c.2.2)) hcands_ne
      set S' := S.filter fun s =>
        joinBlocks hj.le a s ∈ c_star.2.1 ∧ joinBlocks hj.le b s ∈ c_star.2.2
      have hS_le_S' : #S ≤ 2 ^ k * #S' := by
        calc #S
            ≤ ∑ c ∈ cands.toFinset, #(S.filter fun s =>
                joinBlocks hj.le a s ∈ c.2.1 ∧ joinBlocks hj.le b s ∈ c.2.2) := hS_le_sum
          _ ≤ ∑ _c ∈ cands.toFinset, #S' := Finset.sum_le_sum fun c hc => hc_max c hc
          _ = #cands.toFinset * #S' := by simp
          _ ≤ cands.length * #S' := Nat.mul_le_mul_right _ (List.toFinset_card_le _)
          _ ≤ 2 ^ k * #S' := Nat.mul_le_mul_right _ hcands_len
      have hS'size : 2 ^ (n * (q - j)) ≤ #S' * 2 ^ ((2 ^ j - 1) * (2 * k + 1) + k) := by
        calc 2 ^ (n * (q - j))
            ≤ #S * 2 ^ ((2 ^ j - 1) * (2 * k + 1)) := hSsize
          _ ≤ (2 ^ k * #S') * 2 ^ ((2 ^ j - 1) * (2 * k + 1)) :=
              Nat.mul_le_mul_right _ hS_le_S'
          _ = #S' * 2 ^ ((2 ^ j - 1) * (2 * k + 1) + k) := by rw [pow_add]; ring
      -- Apply Lemma 12 between `BitString n` and `(Fin (q - (j + 1)) → BitString n)`.
      let d : ℕ := (2 ^ j - 1) * (2 * k + 1) + k
      have hd_le : d + 1 ≤ n := by
        have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
        have h3 : 2 ^ (j + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hj1
        have h4 : 2 ^ j ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hd_eq : d + 1 = (2 ^ (j + 1) - 1) * k + 2 ^ j := by
          dsimp only [d]
          zify [h1, show 1 ≤ 2 ^ (j + 1) from Nat.one_le_two_pow]
          rw [pow_succ]; ring
        have hmul : (2 ^ (j + 1) - 1) * k ≤ (2 ^ q - 1) * k :=
          Nat.mul_le_mul_right k (Nat.sub_le_sub_right h3 1)
        omega
      let E (u : BitString n) (v : Fin (q - (j + 1)) → BitString n) : Prop :=
        consBlock hj u v ∈ S'
      have hE_card : #(Finset.univ.filter fun p : BitString n × (Fin (q - (j + 1)) → BitString n) =>
          E p.1 p.2) = #S' := by
        refine Finset.card_bij (fun p _ => consBlock hj p.1 p.2) ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_filter.mp hp).2
        · intro p₁ _ p₂ _ h
          have h1 : p₁.1 = p₂.1 := by
            have := congrFun h ⟨0, by omega⟩
            simpa [consBlock] using this
          have h2 : p₁.2 = p₂.2 := by
            funext t
            have := congrFun h ⟨(t : ℕ) + 1, by omega⟩
            simpa [consBlock] using this
          exact Prod.ext h1 h2
        · intro s hs
          let u : BitString n := s ⟨0, by omega⟩
          let v : Fin (q - (j + 1)) → BitString n := fun t => s ⟨(t : ℕ) + 1, by omega⟩
          have hcs : consBlock hj u v = s := by
            funext t
            by_cases ht : (t : ℕ) = 0
            · simp only [consBlock, dite_true, ht, u]
              congr 1; exact Fin.ext ht.symm
            · simp only [consBlock, dite_false, ht, v]
              congr 1; exact Fin.ext (by dsimp only; omega)
          exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [E, hcs] using hs⟩, hcs⟩
      have hU_card : Fintype.card (BitString n) = 2 ^ n := BitString.card
      have hV_card : Fintype.card (Fin (q - (j + 1)) → BitString n) = 2 ^ (n * (q - (j + 1))) := by
        simp [Fintype.card_pi, ← pow_mul]
      have hUV_eq : Fintype.card (BitString n) *
          Fintype.card (Fin (q - (j + 1)) → BitString n) = 2 ^ (n * (q - j)) := by
        rw [hU_card, hV_card, ← pow_add]
        congr 1
        have : q - j = 1 + (q - (j + 1)) := by omega
        rw [this, mul_add, mul_one]
      let ε : ℝ := (1 : ℝ) / ((2 ^ d : ℕ) : ℝ)
      have hε_lo : 2 / (Fintype.card (BitString n) : ℝ) ≤ ε := by
        rw [hU_card]
        dsimp only [ε]
        have hpos1 : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
        have hpos2 : (0 : ℝ) < (2 ^ d : ℕ) := by positivity
        rw [div_le_div_iff₀ hpos1 hpos2, one_mul]
        have hnat : 2 * 2 ^ d ≤ 2 ^ n := by
          calc 2 * 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ']
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hd_le
        exact_mod_cast hnat
      have hε_hi : ε ≤ 1 := by
        dsimp only [ε]
        have h1 : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        exact div_le_one_of_le₀ h1 (by positivity)
      have hE_lb : ε * (Fintype.card (BitString n) : ℝ) *
            (Fintype.card (Fin (q - (j + 1)) → BitString n) : ℝ) ≤
          (#(Finset.univ.filter fun p : BitString n × (Fin (q - (j + 1)) → BitString n) =>
            E p.1 p.2) : ℝ) := by
        rw [hE_card]
        dsimp only [ε]
        have hpos2 : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
        rw [mul_assoc, one_div_mul_eq_div, div_le_iff₀ hpos2]
        have hreal : ((2 ^ (n * (q - j)) : ℕ) : ℝ) ≤ (#S' : ℝ) * ((2 ^ d : ℕ) : ℝ) := by
          exact_mod_cast hS'size
        have hUV_r : (Fintype.card (BitString n) : ℝ) *
            (Fintype.card (Fin (q - (j + 1)) → BitString n) : ℝ) =
            ((2 ^ (n * (q - j)) : ℕ) : ℝ) := by exact_mod_cast hUV_eq
        rw [hUV_r]
        exact hreal
      obtain ⟨a_new, b_new, hne_ab, hcommon⟩ :=
        lemma12_bipartite_common_neighbors E Fintype.card_pos hε_lo hε_hi hE_lb
      set S_next := Finset.univ.filter fun v : Fin (q - (j + 1)) → BitString n =>
        E a_new v ∧ E b_new v
      have hSnext_size : 2 ^ (n * (q - (j + 1))) ≤
          #S_next * 2 ^ ((2 ^ (j + 1) - 1) * (2 * k + 1)) := by
        have hexp : 2 * d + 1 = (2 ^ (j + 1) - 1) * (2 * k + 1) := by
          dsimp only [d]
          have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          have h2 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
          have h3 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
          zify [h1, h2]
          rw [pow_succ]; ring
        rw [← hexp]
        have hreal : ((2 ^ (n * (q - (j + 1)) : ℕ) : ℕ) : ℝ) ≤
            (#S_next : ℝ) * ((2 ^ (2 * d + 1) : ℕ) : ℝ) := by
          rw [hV_card] at hcommon
          have hε2 : ε ^ 2 / 2 = (1 : ℝ) / ((2 ^ (2 * d + 1) : ℕ) : ℝ) := by
            dsimp only [ε]
            rw [div_pow, one_pow, div_div]
            congr 1
            have hpow : (2 ^ d : ℕ) ^ 2 * 2 = 2 ^ (2 * d + 1) := by
              rw [← pow_mul, mul_comm d 2, pow_succ]
            exact_mod_cast hpow
          rw [hε2, one_div_mul_eq_div, div_le_iff₀ (by positivity)] at hcommon
          exact hcommon
        exact_mod_cast hreal
      -- Extract `i_star ∉ I` and `r_star ∈ P i_star` from `c_star ∈ cands`.
      have hc_list := List.mem_toFinset.mp hc_mem
      simp only [cands, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, List.mem_map] at hc_list
      obtain ⟨i_star, hi_not, r_star, hr_star, hc_eq⟩ := hc_list
      refine ⟨insert i_star I, Fin.snoc a a_new, Fin.snoc b b_new, S_next, ?_, ?_,
        hSnext_size, ?_⟩
      · rw [Finset.card_insert_of_notMem hi_not, hIcard]
      · intro t
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · simpa using hne_ab
        · simpa using hab t'
      · intro i hi
        have hSnext_in_S' : ∀ s ∈ S_next, consBlock hj a_new s ∈ S' ∧ consBlock hj b_new s ∈ S' :=
          fun s hs => (Finset.mem_filter.mp hs).2
        rcases Finset.mem_insert.mp hi with rfl | hiI
        · refine ⟨r_star, hr_star, fun s hs s' hs' => ?_⟩
          rw [joinBlocks_snoc_eq_consBlock hj, joinBlocks_snoc_eq_consBlock hj]
          have h1 := (Finset.mem_filter.mp (hSnext_in_S' s hs).1).2
          have h2 := (Finset.mem_filter.mp (hSnext_in_S' s' hs').2).2
          rw [← hc_eq] at h1 h2
          exact ⟨h1.1, h2.2⟩
        · obtain ⟨r, hr, hrect⟩ := hIrect i hiI
          refine ⟨r, hr, fun s hs s' hs' => ?_⟩
          rw [joinBlocks_snoc_eq_consBlock hj, joinBlocks_snoc_eq_consBlock hj]
          have h1 := (Finset.mem_filter.mp (hSnext_in_S' s hs).1).1
          have h2 := (Finset.mem_filter.mp (hSnext_in_S' s' hs').2).1
          exact hrect _ h1 _ h2
  -- Evaluate the invariant at `j = q` to derive the contradiction.
  obtain ⟨I, a, b, S, hIcard, hab, hSsize, hIrect⟩ := hinv q le_rfl
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have hS0 : #S = 0 := by omega
    rw [hS0, zero_mul] at hSsize
    simp at hSsize
  obtain ⟨s, hs⟩ := hSne
  have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hIcard)
  have hall_true : ∀ i : Fin q,
      NPcc.eval (P i) (joinBlocks le_rfl a s) (joinBlocks le_rfl b s) = true := by
    intro i
    obtain ⟨r, hr, hrect⟩ := hIrect i (hIuniv ▸ Finset.mem_univ i)
    exact (NPcc.eval_eq_true_iff _ _ _).mpr ⟨r, hr, hrect s hs s hs⟩
  have hPval : NPqCc.evalParity P (joinBlocks le_rfl a s) (joinBlocks le_rfl b s) =
      decide (Odd q) := by
    simp [NPqCc.evalParity_eq_parityVec, parityVec_eq_decide_odd, hall_true]
  have hcorr := hP (joinBlocks le_rfl a s) (joinBlocks le_rfl b s)
    (!parityNonEq q n (joinBlocks le_rfl a s) (joinBlocks le_rfl b s)) rfl
  rw [hPval, parityNonEq_joinBlocks_diag le_rfl hab s] at hcorr
  cases decide (Odd q) <;> simp at hcorr

/-- Quantitative `Ω_q(n)` lower bound on `NP(q)^cc(¬(⊕_q NonEq))` for every `q ≥ 1`. -/
theorem npqCcComplexity_neg_parityNonEq_lb {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (n : ℕ∞) <
      ((2 ^ q - 1) * max 1 (q * (q + 2)) : ℕ) *
        npqCcComplexity q (ofTotalComm fun x y => !parityNonEq q n x y) +
      (2 ^ (q - 1) : ℕ) := by
  have hpar : (n : ℕ∞) <
      ((2 ^ q - 1 : ℕ) : ℕ∞) *
        npqCcParityComplexity q (ofTotalComm fun x y => !parityNonEq q n x y) +
      (2 ^ (q - 1) : ℕ) := by
    by_contra hle
    push Not at hle
    have hfin : npqCcParityComplexity q (ofTotalComm fun x y => !parityNonEq q n x y) ≠ ⊤ := by
      intro htop
      rw [htop, ENat.mul_top (by
        have : 2 ^ 1 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
        exact_mod_cast (by omega : 2 ^ q - 1 ≠ 0)), top_add] at hle
      exact ENat.natCast_ne_top n (top_le_iff.mp hle)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
    have hP_ex : ∃ P : NPqCc q (Fin q → BitString n) (Fin q → BitString n),
        NPqCc.ComputesParity P (ofTotalComm fun x y => !parityNonEq q n x y) ∧
        NPqCc.cost P ≤ k :=
      npqCcParityComplexity_le_iff.mp hk.symm.le
    obtain ⟨P, hP, hcost⟩ := hP_ex
    rw [← hk] at hle
    have hnat : (2 ^ q - 1) * k + 2 ^ (q - 1) ≤ n := by exact_mod_cast hle
    have hbound : (2 ^ q - 1) * NPqCc.cost P + 2 ^ (q - 1) ≤ n :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcost) _).trans hnat
    exact not_computesParity_neg_parityNonEq_of_le hq P hP hbound
  have hlem8 := (lemma8_npCc q (ofTotalComm fun x y => !parityNonEq q n x y)).1
  calc (n : ℕ∞)
      < ((2 ^ q - 1 : ℕ) : ℕ∞) *
          npqCcParityComplexity q (ofTotalComm fun x y => !parityNonEq q n x y) +
        (2 ^ (q - 1) : ℕ) := hpar
    _ ≤ ((2 ^ q - 1 : ℕ) : ℕ∞) *
          (((max 1 (q * (q + 2)) : ℕ) : ℕ∞) *
            npqCcComplexity q (ofTotalComm fun x y => !parityNonEq q n x y)) +
        (2 ^ (q - 1) : ℕ) := add_le_add_left (mul_le_mul_right hlem8 _) _
    _ = (((2 ^ q - 1) * max 1 (q * (q + 2)) : ℕ) : ℕ∞) *
          npqCcComplexity q (ofTotalComm fun x y => !parityNonEq q n x y) +
        (2 ^ (q - 1) : ℕ) := by push_cast; ring

/-! ### Super-polylogarithmic growth and Theorem 1 -/

/-- For every `C d : ℕ`, there exists `m : ℕ` with `C * (m + 1) ^ d < 2 ^ m`. -/
theorem exists_mul_pow_lt_two_pow (C d : ℕ) : ∃ m : ℕ, C * (m + 1) ^ d < 2 ^ m := by
  have htend : Filter.Tendsto (fun m : ℕ => ((m : ℝ) ^ d) / ((2 : ℝ) ^ m))
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  have hshift : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ d) / ((2 : ℝ) ^ (m + 1)))
      Filter.atTop (nhds 0) :=
    htend.comp (Filter.tendsto_add_atTop_nat 1)
  have hpos : (0 : ℝ) < 1 / (2 * (C : ℝ) + 2) := by positivity
  obtain ⟨m, hm'⟩ := Metric.tendsto_atTop.mp hshift _ hpos
  have hm : (((m + 1 : ℕ) : ℝ) ^ d) / ((2 : ℝ) ^ (m + 1)) < 1 / (2 * (C : ℝ) + 2) := by
    have := hm' m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  refine ⟨m, ?_⟩
  have hreal : (C : ℝ) * (((m + 1 : ℕ) : ℝ) ^ d) < (2 : ℝ) ^ m := by
    have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, hpow] at hm
    have hnn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ d := by positivity
    nlinarith
  exact_mod_cast hreal

/-- Any cost sequence `c : ℕ → ℕ∞` satisfying `A * c n + B ≥ n / D` (with `A, D ≥ 1`)
is not polylogarithmic. -/
theorem not_isPolyLog_of_linear_lb {c : ℕ → ℕ∞} {A B D : ℕ} (hD : 1 ≤ D)
    (hlb : ∀ n, ((n / D : ℕ) : ℕ∞) ≤ (A : ℕ∞) * c n + (B : ℕ∞)) :
    ¬IsPolyLog c := by
  rintro ⟨C, d, hC⟩
  obtain ⟨m, hm⟩ := exists_mul_pow_lt_two_pow (D * (A * C + B + 1)) d
  let N : ℕ := 2 ^ m
  have hlog : Nat.log 2 (N + 2) ≤ m + 1 := by
    by_cases hm0 : m = 0
    · subst hm0; dsimp only [N]; decide
    · have hlt : N + 2 < 2 ^ (m + 2) := by
        dsimp only [N]
        have h1 : 2 ≤ 2 ^ m := Nat.le_self_pow hm0 2
        have h2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
        omega
      exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt)
  have h1 : ((N / D : ℕ) : ℕ∞) ≤ (A : ℕ∞) * c N + (B : ℕ∞) := hlb N
  have h2 : (A : ℕ∞) * c N + (B : ℕ∞) ≤
      ((A * (C * (Nat.log 2 (N + 2)) ^ d) + B : ℕ) : ℕ∞) := by
    have hmul : (A : ℕ∞) * c N ≤ (A : ℕ∞) * ((C * (Nat.log 2 (N + 2)) ^ d : ℕ) : ℕ∞) :=
      mul_le_mul_right (hC N) _
    exact (add_le_add_left hmul _).trans_eq (by push_cast; rfl)
  have hnat : N / D ≤ A * (C * (Nat.log 2 (N + 2)) ^ d) + B := by
    exact_mod_cast h1.trans h2
  have hpow_le : (Nat.log 2 (N + 2)) ^ d ≤ (m + 1) ^ d := Nat.pow_le_pow_left hlog d
  have hge1 : 1 ≤ (m + 1) ^ d := Nat.one_le_pow d (m + 1) (Nat.succ_pos m)
  have hN_le : N < D * (N / D + 1) := by
    have hmod := Nat.div_add_mod N D
    have hlt := Nat.mod_lt N (by omega : 0 < D)
    have : D * (N / D + 1) = D * (N / D) + D := by ring
    omega
  have hrhs : N / D + 1 ≤ (A * C + B + 1) * (m + 1) ^ d := by
    calc N / D + 1
        ≤ A * (C * (m + 1) ^ d) + B + 1 := by
          have := Nat.mul_le_mul_left A (Nat.mul_le_mul_left C hpow_le)
          omega
      _ = A * C * (m + 1) ^ d + (B + 1) := by ring
      _ ≤ A * C * (m + 1) ^ d + (B + 1) * (m + 1) ^ d :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hge1) _
      _ = (A * C + B + 1) * (m + 1) ^ d := by ring
  have hcontra : N < D * (A * C + B + 1) * (m + 1) ^ d := by
    calc N < D * (N / D + 1) := hN_le
      _ ≤ D * ((A * C + B + 1) * (m + 1) ^ d) := Nat.mul_le_mul_left D hrhs
      _ = D * (A * C + B + 1) * (m + 1) ^ d := by ring
  omega

/-- Extract `q` blocks of length `N / q` from an `N`-bit string. -/
private def extractBlocks (q N : ℕ) (x : BitString N) : Fin q → BitString (N / q) :=
  fun i j =>
    x ⟨(i : ℕ) * (N / q) + (j : ℕ), by
      have h1 : (i : ℕ) + 1 ≤ q := i.isLt
      have h2 : (i : ℕ) * (N / q) + (j : ℕ) < ((i : ℕ) + 1) * (N / q) := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left j.isLt _
      have h3 : ((i : ℕ) + 1) * (N / q) ≤ q * (N / q) := Nat.mul_le_mul_right _ h1
      exact lt_of_lt_of_le h2 (h3.trans (Nat.mul_div_le N q))⟩

/-- Pack `q` blocks of length `N / q` into an `N`-bit string (zero-padded on the tail). -/
private def packBlocks (q N : ℕ) (x : Fin q → BitString (N / q)) : BitString N :=
  fun k =>
    if h1 : 0 < N / q then
      if h2 : (k : ℕ) / (N / q) < q then
        x ⟨(k : ℕ) / (N / q), h2⟩ ⟨(k : ℕ) % (N / q), Nat.mod_lt _ h1⟩
      else false
    else false

private theorem extractBlocks_packBlocks (q N : ℕ) (x : Fin q → BitString (N / q)) :
    extractBlocks q N (packBlocks q N x) = x := by
  funext i j
  have hpos : 0 < N / q := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hdiv : ((i : ℕ) * (N / q) + (j : ℕ)) / (N / q) = (i : ℕ) := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : ((i : ℕ) * (N / q) + (j : ℕ)) % (N / q) = (j : ℕ) := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [extractBlocks, packBlocks, hpos, ↓reduceDIte, hdiv, i.isLt, hmod]

/-- The explicit separating total-function family for Theorem 1:
for `q = 0` the constant-`true` function, and for `q ≥ 1` the padded negation of `⊕_q NonEq`. -/
def theorem1Family (q : ℕ) : TotalCommFamily :=
  if q = 0 then
    fun _ _ _ => true
  else
    fun N x y => !parityNonEq q (N / q) (extractBlocks q N x) (extractBlocks q N y)

/-- `theorem1Family q` lies in `coRP(q)^cc` for total functions. -/
theorem theorem1Family_mem_coRP (q : ℕ) : theorem1Family q ∈ coRP_cc_total q := by
  by_cases hq : q = 0
  · subst hq
    refine (isPolyLog_const 0).mono fun N => ?_
    have hcomp : RPqCc.Computes (Fin.elim0 : RPqCc 0 (BitString N) (BitString N))
        (ofTotalComm fun x y => !theorem1Family 0 N x y) := by
      intro x y b hF
      have hb : b = false := by
        simpa [ofTotalComm_eq_some, theorem1Family] using Option.some.inj hF.symm
      subst hb
      exact ⟨Fin.elim0, fun i => i.elim0, rfl⟩
    exact (rpqCcComplexity_le_of_computes hcomp).trans (by simp [RPqCc.cost_eq_sum])
  · refine (isPolyLog_const (max 1 (q * max 1 q) * (2 * q))).mono fun N => ?_
    have hfun : ofTotalComm (negTotalFamily (theorem1Family q) N) =
        (fun x y => ofTotalComm (parityNonEq q (N / q))
          (extractBlocks q N x) (extractBlocks q N y)) := by
      funext x y
      simp [ofTotalComm_eq_some, negTotalFamily_eq_not, theorem1Family, hq]
    rw [hfun]
    exact (rpqCcComplexity_comap_le q (extractBlocks q N) (extractBlocks q N) _).trans
      (rpqCcComplexity_parityNonEq_le q (N / q))

/-- `theorem1Family q` does not lie in `NP(q)^cc` for total functions. -/
theorem theorem1Family_not_mem_NP (q : ℕ) : theorem1Family q ∉ NP_cc_total q := by
  by_cases hq : q = 0
  · subst hq
    intro ⟨C, d, hC⟩
    have htop : npqCcComplexity 0 (ofTotalComm (theorem1Family 0 0)) = ⊤ := by
      refine top_le_iff.mp (le_npqCcComplexity_iff.mpr fun P hP => ?_)
      have hbad := hP (fun i => i.elim0) (fun i => i.elim0) true
        (by simp [ofTotalComm_eq_some, theorem1Family])
      simp [NPqCc.eval_eq_delta] at hbad
    have hle := hC 0
    dsimp only at hle
    rw [htop] at hle
    exact ENat.natCast_ne_top _ (top_le_iff.mp hle)
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
    refine not_isPolyLog_of_linear_lb (A := (2 ^ q - 1) * max 1 (q * (q + 2)))
      (B := 2 ^ (q - 1)) (D := q) hq1 fun N => ?_
    have hcomp_le :
        npqCcComplexity q (ofTotalComm fun x y => !parityNonEq q (N / q) x y) ≤
          npqCcComplexity q (ofTotalComm (theorem1Family q N)) := by
      have hfun : (ofTotalComm fun x y => !parityNonEq q (N / q) x y) =
          (fun x y => ofTotalComm (theorem1Family q N) (packBlocks q N x) (packBlocks q N y)) := by
        funext x y
        simp [ofTotalComm_eq_some, theorem1Family, hq, extractBlocks_packBlocks]
      rw [hfun]
      exact npqCcComplexity_comap_le q (packBlocks q N) (packBlocks q N) _
    have hlt := npqCcComplexity_neg_parityNonEq_lb hq1 (N / q)
    exact le_trans hlt.le (add_le_add_left (mul_le_mul_right hcomp_le _) _)

/-- **Theorem 1**: For total two-party Boolean functions and every constant `q : ℕ`,
`coRP(q)^cc ⊈ NP(q)^cc`. -/
theorem theorem1 (q : ℕ) : ¬(coRP_cc_total q ⊆ NP_cc_total q) := fun hsub =>
  theorem1Family_not_mem_NP q (hsub (theorem1Family_mem_coRP q))

/-! ### Strictness corollaries for the total Boolean hierarchies -/

/-- `coNP(q)^cc ⊈ NP(q)^cc` for total functions. -/
theorem coNP_cc_total_not_subset_NP (q : ℕ) : ¬(coNP_cc_total q ⊆ NP_cc_total q) := fun hsub =>
  theorem1 q ((coRP_cc_total_subset_coNP_cc_total q).trans hsub)

/-- `coRP(q)^cc ⊈ RP(q)^cc` for total functions. -/
theorem coRP_cc_total_not_subset_RP (q : ℕ) : ¬(coRP_cc_total q ⊆ RP_cc_total q) := fun hsub =>
  theorem1 q (hsub.trans (RP_cc_total_subset_NP_cc_total q))

/-- Strict inclusion `NP(q)^cc ⊊ P_‖^{NP[q]cc}` for total functions. -/
theorem NP_cc_total_ssubset_PPar (q : ℕ) : NP_cc_total q ⊂ PPar_NP_cc_total q :=
  ⟨NP_cc_total_subset_PPar q, fun hsub =>
    coNP_cc_total_not_subset_NP q ((coNP_cc_total_subset_PPar q).trans hsub)⟩

/-- Strict inclusion `RP(q)^cc ⊊ P_‖^{RP[q]cc}` for total functions. -/
theorem RP_cc_total_ssubset_PPar (q : ℕ) : RP_cc_total q ⊂ PPar_RP_cc_total q :=
  ⟨RP_cc_total_subset_PPar q, fun hsub =>
    coRP_cc_total_not_subset_RP q ((coRP_cc_total_subset_PPar q).trans hsub)⟩

/-- Strict inclusion `P_‖^{NP[q]cc} ⊊ NP(q+1)^cc` for total functions (combining Theorems 1 & 2). -/
theorem PPar_NP_cc_total_ssubset_NP_succ (q : ℕ) :
    PPar_NP_cc_total q ⊂ NP_cc_total (q + 1) := by
  refine ⟨PPar_NP_cc_total_subset_NP_succ q, fun hsub => ?_⟩
  have hco : NP_cc_total (q + 1) ⊆ coNP_cc_total (q + 1) :=
    hsub.trans (PPar_NP_cc_total_subset_coNP_succ q)
  have hflip : coNP_cc_total (q + 1) ⊆ NP_cc_total (q + 1) := by
    intro F hF
    have hmem : (fun n x y => !F n x y) ∈ NP_cc_total (q + 1) := hF
    have hco' := hco hmem
    have hneg_neg : negTotalFamily (fun n x y => !F n x y) = F := by
      funext n x y; simp [negTotalFamily_eq_not]
    change IsPolyLog fun n => npqCcComplexity (q + 1)
      (ofTotalComm (negTotalFamily (fun n x y => !F n x y) n)) at hco'
    rw [hneg_neg] at hco'
    exact hco'
  exact coNP_cc_total_not_subset_NP (q + 1) hflip

/-- Strict inclusion `P_‖^{RP[q]cc} ⊊ RP(q+1)^cc` for total functions (combining Theorems 1 & 2). -/
theorem PPar_RP_cc_total_ssubset_RP_succ (q : ℕ) :
    PPar_RP_cc_total q ⊂ RP_cc_total (q + 1) := by
  refine ⟨PPar_RP_cc_total_subset_RP_succ q, fun hsub => ?_⟩
  have hco : RP_cc_total (q + 1) ⊆ coRP_cc_total (q + 1) :=
    hsub.trans (PPar_RP_cc_total_subset_coRP_succ q)
  have hflip : coRP_cc_total (q + 1) ⊆ RP_cc_total (q + 1) := by
    intro F hF
    have hmem : (fun n x y => !F n x y) ∈ RP_cc_total (q + 1) := hF
    have hco' := hco hmem
    have hneg_neg : negTotalFamily (fun n x y => !F n x y) = F := by
      funext n x y; simp [negTotalFamily_eq_not]
    change IsPolyLog fun n => rpqCcComplexity (q + 1)
      (ofTotalComm (negTotalFamily (fun n x y => !F n x y) n)) at hco'
    rw [hneg_neg] at hco'
    exact hco'
  exact coRP_cc_total_not_subset_RP (q + 1) hflip

end Papers.lipics_icalp_2020_92
