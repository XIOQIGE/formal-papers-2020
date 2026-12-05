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

public import Papers.lipics_icalp_2020_92.GapOr
public import Papers.lipics_icalp_2020_92.Theorem1
import Cslib.Probability.PMF
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial-Function Hierarchy Separation (Theorem 3)

This file completes Section 3.2 of Pitassi, Shirley, and Watson (ICALP 2020):

* `Which ⊕_{q+1} GapOR` (`whichParityGapOr`) with `RP(q+1)^dt` and `coRP(q+1)^dt` upper bounds
  of `O_q(1)` (`rpqDtComplexity_whichParityGapOr_le`, `rpqDtComplexity_neg_whichParityGapOr_le`)
  and `P_‖^{NP[q]dt}` lower bound of `Ω_q(n)` by reduction from Lemma 14
  (`pOneNpqDtComplexity_whichParityGapOr_lb`, `pParNpDtComplexity_whichParityGapOr_lb`).
* **Theorem 3**: For partial two-party Boolean functions and every constant `q : ℕ`,
  `RP(q+1)^cc ∩ coRP(q+1)^cc ⊈ P_‖^{NP[q]cc}` (`theorem3`), proved via `Which ⊕_{q+1} GapOR`
  composed with the `N ^ 20`-pointer index gadget and Theorem 4.(ii), together with
  partial-hierarchy strictness corollaries and unconditional non-degenerate model witnesses.
-/

public section

namespace Papers.lipics_icalp_2020_92

open Cslib Cslib.Communication Cslib.Communication.Lifting Cslib.Logic.PL Cslib.Probability Finset

/-! ### `Which ⊕_{q+1} GapOR`: query upper and lower bounds -/

/-- Canonical bijection `Fin 2 × Fin (q + 1) × Fin (2 * n) ≃ Fin (4 * (q + 1) * n)`. -/
@[expose] def whichEquiv (q n : ℕ) : Fin 2 × Fin (q + 1) × Fin (2 * n) ≃ Fin (4 * (q + 1) * n) :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

/-- Promise predicate for a block of `2n` bits in `Which ⊕_{q+1} GapOR`: either all zeros or at
least a quarter ones (`2n ≤ 4s`, equivalently `n ≤ 2s`). -/
@[expose] def quarterGapOrValid (n : ℕ) (w : Fin (2 * n) → Bool) : Prop :=
  (∀ j : Fin (2 * n), w j = false) ∨
    n ≤ 2 * #(Finset.univ.filter fun j : Fin (2 * n) => w j = true)

/-- Structured version of `Which ⊕_{q+1} GapOR` on `Fin 2 × Fin (q + 1) × Fin (2 * n)`. -/
@[expose] noncomputable def whichParityGapOrCore (q n : ℕ) :
    PartialQueryFun (Fin 2 × Fin (q + 1) × Fin (2 * n)) := fun z =>
  let validBlocks := ∀ h : Fin 2, ∀ i : Fin (q + 1), quarterGapOrValid n fun j => z (h, i, j)
  let c0 := #(Finset.univ.filter fun i : Fin (q + 1) => ∃ j : Fin (2 * n), z (0, i, j) = true)
  let c1 := #(Finset.univ.filter fun i : Fin (q + 1) => ∃ j : Fin (2 * n), z (1, i, j) = true)
  @ite _ (validBlocks ∧ decide (Odd c0) ≠ decide (Odd c1)) (Classical.dec _)
    (some (decide (Odd c0))) none

/-- `Which ⊕_{q+1} GapOR` on `N = 4(q + 1)n` bits (`Fin (4 * (q + 1) * n)`). -/
@[expose] noncomputable def whichParityGapOr (q n : ℕ) :
    PartialQueryFun (Fin (4 * (q + 1) * n)) :=
  fun z => whichParityGapOrCore q n (z ∘ whichEquiv q n)

/-- 3-query `RP^dt` decision tree for a single `2n`-bit block with quarter-ones promise. -/
private noncomputable def quarterGapOrRPdt (n : ℕ) : RPdt (Fin (2 * n)) :=
  if hn : 0 < 2 * n then
    have : Nonempty (Fin (2 * n)) := ⟨⟨0, hn⟩⟩
    (PMF.uniformOfFintype (Fin (2 * n) × Fin (2 * n) × Fin (2 * n))).map fun j =>
      DecisionTree.node j.1
        (DecisionTree.node j.2.1
          (DecisionTree.node j.2.2 (.leaf false) (.leaf true))
          (.leaf true))
        (.leaf true)
  else
    PMF.pure (.leaf false)

private theorem cost_quarterGapOrRPdt_le (n : ℕ) : RPdt.cost (quarterGapOrRPdt n) ≤ 3 := by
  rw [RPdt.cost_le_iff]
  intro t ht
  simp only [quarterGapOrRPdt] at ht
  split_ifs at ht with hn
  · simp only [PMF.mem_support_map_iff] at ht
    obtain ⟨j, _, rfl⟩ := ht
    simp
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at ht
    subst ht; simp

private theorem validAt_quarterGapOrRPdt (n : ℕ) (w : Fin (2 * n) → Bool)
    (hval : quarterGapOrValid n w) :
    RPdt.ValidAt (quarterGapOrRPdt n) w (decide (∃ j : Fin (2 * n), w j = true)) := by
  classical
  by_cases hn : 0 < 2 * n
  · have : Nonempty (Fin (2 * n)) := ⟨⟨0, hn⟩⟩
    by_cases hex : ∃ j : Fin (2 * n), w j = true
    · have hnotall : ¬∀ j : Fin (2 * n), w j = false := by
        obtain ⟨j, hj⟩ := hex
        intro hall; exact Bool.false_ne_true ((hall j).symm.trans hj)
      have hqtr : n ≤ 2 * #(Finset.univ.filter fun j : Fin (2 * n) => w j = true) :=
        hval.resolve_left hnotall
      simp only [hex, decide_true]
      change (1 / 2 : ℝ) ≤ ((quarterGapOrRPdt n).toOuterMeasure {t | t.eval w = true}).toReal
      simp only [quarterGapOrRPdt, hn, ↓reduceDIte]
      rw [PMF.toOuterMeasure_map_apply]
      let f3 : Fin (2 * n) × Fin (2 * n) × Fin (2 * n) → DecisionTree (Fin (2 * n)) Bool :=
        fun j =>
          DecisionTree.node j.1
            (DecisionTree.node j.2.1
              (DecisionTree.node j.2.2 (.leaf false) (.leaf true)) (.leaf true))
            (.leaf true)
      have hpre : f3 ⁻¹' {t | t.eval w = true} =
          {j : Fin (2 * n) × Fin (2 * n) × Fin (2 * n) |
            w j.1 = true ∨ w j.2.1 = true ∨ w j.2.2 = true} := by
        ext ⟨j₁, j₂, j₃⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, f3, DecisionTree.eval_node,
          DecisionTree.eval_leaf]
        cases w j₁ <;> cases w j₂ <;> cases w j₃ <;> simp
      rw [hpre, PMF.toOuterMeasure_apply_fintype]
      simp only [PMF.uniformOfFintype_apply, Set.indicator]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
        ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
      set A : Finset (Fin (2 * n) × Fin (2 * n) × Fin (2 * n)) :=
        Finset.univ.filter fun j => w j.1 = true ∨ w j.2.1 = true ∨ w j.2.2 = true
      have hfiltA : (Finset.univ.filter fun a : Fin (2 * n) × Fin (2 * n) × Fin (2 * n) =>
          a ∈ {j : Fin (2 * n) × Fin (2 * n) × Fin (2 * n) |
            w j.1 = true ∨ w j.2.1 = true ∨ w j.2.2 = true}) = A := by
        ext j; simp [A]
      rw [hfiltA]
      set Z : Finset (Fin (2 * n)) := Finset.univ.filter fun j : Fin (2 * n) => w j = false
      set O : Finset (Fin (2 * n)) := Finset.univ.filter fun j : Fin (2 * n) => w j = true
      have hZO : #Z + #O = 2 * n := by
        have hdisj : Disjoint Z O := Finset.disjoint_left.mpr fun j hjZ hjO =>
          Bool.false_ne_true ((Finset.mem_filter.mp hjZ).2.symm.trans (Finset.mem_filter.mp hjO).2)
        have hunion : Z ∪ O = Finset.univ := by
          ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Z, O, Finset.mem_filter,
            true_and]; cases w j <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hcompl_card : #A + #Z ^ 3 = (2 * n) ^ 3 := by
        let B := Z ×ˢ (Z ×ˢ Z)
        have hBcard : #B = #Z ^ 3 := by
          simp only [B, Finset.card_product]; ring
        have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun ⟨j₁, j₂, j₃⟩ hA hB => by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hA
          simp only [B, Finset.mem_product, Z, Finset.mem_filter, Finset.mem_univ, true_and] at hB
          rcases hA with h1 | h2 | h3
          · exact Bool.false_ne_true (hB.1.symm.trans h1)
          · exact Bool.false_ne_true (hB.2.1.symm.trans h2)
          · exact Bool.false_ne_true (hB.2.2.symm.trans h3)
        have hunion : A ∪ B = Finset.univ := by
          ext ⟨j₁, j₂, j₃⟩
          simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, B, Finset.mem_product, Z,
            Finset.mem_filter, true_and]
          cases w j₁ <;> cases w j₂ <;> cases w j₃ <;> simp
        rw [← hBcard, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
        simp [Fintype.card_prod]; ring
      have hZ_bound : 2 * #Z ≤ 3 * n := by omega
      have h2Z3 : 2 * #Z ^ 3 ≤ (2 * n) ^ 3 := by
        have h1 : 16 * #Z ^ 3 ≤ 54 * n ^ 3 := by
          have hcube : (2 * #Z) ^ 3 ≤ (3 * n) ^ 3 := Nat.pow_le_pow_left hZ_bound 3
          have hc1 : (2 * #Z) ^ 3 = 8 * #Z ^ 3 := by ring
          have hc2 : (3 * n) ^ 3 = 27 * n ^ 3 := by ring
          omega
        have h2 : (2 * n) ^ 3 = 8 * n ^ 3 := by ring
        omega
      have hA_ge : (2 * n) ^ 3 ≤ 2 * #A := by omega
      have hcardT3 : Fintype.card (Fin (2 * n) × Fin (2 * n) × Fin (2 * n)) = (2 * n) ^ 3 := by
        simp [Fintype.card_prod]; ring
      rw [hcardT3, div_le_div_iff₀ (by norm_num) (by positivity)]
      have hreal : (((2 * n) ^ 3 : ℕ) : ℝ) ≤ 2 * (#A : ℝ) := by exact_mod_cast hA_ge
      linarith
    · have hall : ∀ j : Fin (2 * n), w j = false := fun j =>
        Bool.eq_false_iff.mpr fun h => hex ⟨j, h⟩
      simp only [hex, decide_false]
      intro t ht
      simp only [quarterGapOrRPdt, hn, ↓reduceDIte, PMF.mem_support_map_iff] at ht
      obtain ⟨⟨j₁, j₂, j₃⟩, _, rfl⟩ := ht
      simp [hall j₁, hall j₂, hall j₃]
  · have hex : ¬∃ j : Fin (2 * n), w j = true := fun ⟨j, _⟩ => absurd j.isLt (by omega)
    simp only [hex, decide_false]
    intro t ht
    simp only [quarterGapOrRPdt, hn, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at ht
    subst ht; rfl

/-- `RP(q+1)^dt(Which ⊕_{q+1} GapOR) = O_q(1)` (focusing on half `h = 0`). -/
theorem rpqDtComplexity_whichParityGapOr_le (q n : ℕ) :
    rpqDtComplexity (q + 1) (whichParityGapOr q n) ≤
      (max 1 ((q + 1) * max 1 (q + 1)) * (3 * (q + 1)) : ℕ) := by
  classical
  let μ : RPqDt (q + 1) (Fin (4 * (q + 1) * n)) := fun i =>
    mapRPdt (fun j => whichEquiv q n (0, i, j)) (quarterGapOrRPdt n)
  have hpar_comp : RPqDt.ComputesParity μ (whichParityGapOr q n) := by
    intro z b hz
    simp only [whichParityGapOr, whichParityGapOrCore] at hz
    split_ifs at hz with hval
    have hb := (Option.some.inj hz).symm
    subst hb
    refine ⟨fun i => decide (∃ j : Fin (2 * n), z (whichEquiv q n (0, i, j)) = true), ?_, ?_⟩
    · intro i
      exact validAt_mapRPdt (fun j => whichEquiv q n (0, i, j)) (quarterGapOrRPdt n) z _
        (validAt_quarterGapOrRPdt n _ (hval.1 0 i))
    · simp only [parityVec_eq_decide_odd, Function.comp_apply, decide_eq_true_eq]
  have hpar_cost : RPqDt.cost μ ≤ (3 * (q + 1) : ℕ) := by
    calc ∑ i : Fin (q + 1), RPdt.cost (μ i)
        ≤ ∑ _i : Fin (q + 1), (3 : ℕ∞) :=
          Finset.sum_le_sum fun i _ => (cost_mapRPdt_le _ _).trans (cost_quarterGapOrRPdt_le n)
      _ = ((3 * (q + 1) : ℕ) : ℕ∞) := by simp [mul_comm]
  calc rpqDtComplexity (q + 1) (whichParityGapOr q n)
      ≤ (max 1 ((q + 1) * max 1 (q + 1)) : ℕ) *
          rpqDtParityComplexity (q + 1) (whichParityGapOr q n) :=
        (lemma8_rpDt (q + 1) (whichParityGapOr q n)).2
    _ ≤ (max 1 ((q + 1) * max 1 (q + 1)) : ℕ) * ((3 * (q + 1) : ℕ) : ℕ∞) :=
        mul_le_mul_right (iInf_le_of_le ⟨μ, hpar_comp⟩ hpar_cost) _
    _ = ((max 1 ((q + 1) * max 1 (q + 1)) * (3 * (q + 1)) : ℕ) : ℕ∞) := by push_cast; rfl

/-- `RP(q+1)^dt(¬(Which ⊕_{q+1} GapOR)) = O_q(1)` (by symmetry, focusing on half `h = 1`). -/
theorem rpqDtComplexity_neg_whichParityGapOr_le (q n : ℕ) :
    rpqDtComplexity (q + 1) (negPartialQuery (whichParityGapOr q n)) ≤
      (max 1 ((q + 1) * max 1 (q + 1)) * (3 * (q + 1)) : ℕ) := by
  classical
  let μ : RPqDt (q + 1) (Fin (4 * (q + 1) * n)) := fun i =>
    mapRPdt (fun j => whichEquiv q n (1, i, j)) (quarterGapOrRPdt n)
  have hpar_comp : RPqDt.ComputesParity μ (negPartialQuery (whichParityGapOr q n)) := by
    intro z b hz
    simp only [negPartialQuery_eq_map, whichParityGapOr, whichParityGapOrCore] at hz
    split_ifs at hz with hval
    · have hb : b = !decide (Odd #(Finset.univ.filter fun i : Fin (q + 1) =>
          ∃ j : Fin (2 * n), z (whichEquiv q n (0, i, j)) = true)) := (Option.some.inj hz).symm
      have hflip : decide (Odd #(Finset.univ.filter fun i : Fin (q + 1) =>
            ∃ j : Fin (2 * n), z (whichEquiv q n (1, i, j)) = true)) =
          !decide (Odd #(Finset.univ.filter fun i : Fin (q + 1) =>
            ∃ j : Fin (2 * n), z (whichEquiv q n (0, i, j)) = true)) := by
        have hne := hval.2
        cases h0 : decide (Odd #(Finset.univ.filter fun i : Fin (q + 1) =>
            ∃ j : Fin (2 * n), z (whichEquiv q n (0, i, j)) = true)) <;>
          cases h1 : decide (Odd #(Finset.univ.filter fun i : Fin (q + 1) =>
            ∃ j : Fin (2 * n), z (whichEquiv q n (1, i, j)) = true)) <;>
          simp_all
      refine ⟨fun i => decide (∃ j : Fin (2 * n), z (whichEquiv q n (1, i, j)) = true), ?_, ?_⟩
      · intro i
        exact validAt_mapRPdt (fun j => whichEquiv q n (1, i, j)) (quarterGapOrRPdt n) z _
          (validAt_quarterGapOrRPdt n _ (hval.1 1 i))
      · rw [hb, ← hflip]
        simp only [parityVec_eq_decide_odd, decide_eq_true_eq]
    · simp at hz
  have hpar_cost : RPqDt.cost μ ≤ (3 * (q + 1) : ℕ) := by
    calc ∑ i : Fin (q + 1), RPdt.cost (μ i)
        ≤ ∑ _i : Fin (q + 1), (3 : ℕ∞) :=
          Finset.sum_le_sum fun i _ => (cost_mapRPdt_le _ _).trans (cost_quarterGapOrRPdt_le n)
      _ = ((3 * (q + 1) : ℕ) : ℕ∞) := by simp [mul_comm]
  calc rpqDtComplexity (q + 1) (negPartialQuery (whichParityGapOr q n))
      ≤ (max 1 ((q + 1) * max 1 (q + 1)) : ℕ) *
          rpqDtParityComplexity (q + 1) (negPartialQuery (whichParityGapOr q n)) :=
        (lemma8_rpDt (q + 1) (negPartialQuery (whichParityGapOr q n))).2
    _ ≤ (max 1 ((q + 1) * max 1 (q + 1)) : ℕ) * ((3 * (q + 1) : ℕ) : ℕ∞) :=
        mul_le_mul_right (iInf_le_of_le ⟨μ, hpar_comp⟩ hpar_cost) _
    _ = ((max 1 ((q + 1) * max 1 (q + 1)) * (3 * (q + 1)) : ℕ) : ℕ∞) := by push_cast; rfl

/-! ### Substituting constants and variables into DNFs (width-nonincreasing) -/

/-- A variable-or-constant substitution `ι → Sum Bool κ`. -/
private def evalSubst {ι κ : Type*} (s : ι → Sum Bool κ) (z' : κ → Bool) : ι → Bool :=
  fun i => match s i with
    | .inl b => b
    | .inr v => z' v

/-- Substitute constants and variables into a single conjunction `t : Term ι`, returning `none` if
a literal contradicts a constant and `some t'` otherwise (with `t'.length ≤ t.length`). -/
private def substTerm {ι κ : Type*} (s : ι → Sum Bool κ) : Term ι → Option (Term κ)
  | [] => some []
  | (i, pol) :: rest =>
    match s i with
    | .inl b => if b = pol then substTerm s rest else none
    | .inr v => (substTerm s rest).map fun t' => (v, pol) :: t'

private theorem substTerm_spec {ι κ : Type*} (s : ι → Sum Bool κ) (t : Term ι) :
    (∀ t', substTerm s t = some t' → t'.length ≤ t.length) ∧
    (∀ z' : κ → Bool,
      t.eval (evalSubst s z') = true ↔ ∃ t', substTerm s t = some t' ∧ t'.eval z' = true) := by
  induction t with
  | nil => simp [substTerm]
  | cons l rest ih =>
    rcases l with ⟨i, pol⟩
    constructor
    · intro t' ht'
      simp only [substTerm] at ht'
      cases hs : s i with
      | inl b =>
        simp only [hs] at ht'
        split_ifs at ht' with hbp
        exact (ih.1 t' ht').trans (Nat.le_succ _)
      | inr v =>
        simp only [hs, Option.map_eq_some_iff] at ht'
        obtain ⟨r', hr', rfl⟩ := ht'
        exact Nat.succ_le_succ (ih.1 r' hr')
    · intro z'
      simp only [Term.eval_cons, Bool.and_eq_true, Literal.eval, evalSubst, substTerm]
      cases hs : s i with
      | inl b =>
        dsimp only
        split_ifs with hbp
        · subst hbp
          simpa using ih.2 z'
        · simp [hbp]
      | inr v =>
        simp only [Option.map_eq_some_iff]
        constructor
        · rintro ⟨hv, hrest⟩
          obtain ⟨r', hr', hr'eval⟩ := (ih.2 z').mp hrest
          exact ⟨(v, pol) :: r', ⟨r', hr', rfl⟩, by simp [Literal.eval, hv, hr'eval]⟩
        · rintro ⟨t', ⟨r', hr', rfl⟩, hteval⟩
          simp only [Term.eval_cons, Bool.and_eq_true, Literal.eval] at hteval
          exact ⟨hteval.1, (ih.2 z').mpr ⟨r', hr', hteval.2⟩⟩

/-- Substitute constants and variables into a DNF `Φ` without increasing its width. -/
private def substDNF {ι κ : Type*} (s : ι → Sum Bool κ) (Φ : DNF ι) : DNF κ :=
  Φ.filterMap (substTerm s)

private theorem eval_substDNF {ι κ : Type*} (s : ι → Sum Bool κ) (Φ : DNF ι) (z' : κ → Bool) :
    (substDNF s Φ).eval z' = Φ.eval (evalSubst s z') := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
  simp only [substDNF, List.mem_filterMap]
  constructor
  · rintro ⟨t', ⟨t, htΦ, hst⟩, ht'eval⟩
    exact ⟨t, htΦ, ((substTerm_spec s t).2 z').mpr ⟨t', hst, ht'eval⟩⟩
  · rintro ⟨t, htΦ, hteval⟩
    obtain ⟨t', hst, ht'eval⟩ := ((substTerm_spec s t).2 z').mp hteval
    exact ⟨t', ⟨t, htΦ, hst⟩, ht'eval⟩

private theorem dnfWidth_substDNF_le {ι κ : Type*} (s : ι → Sum Bool κ) (Φ : DNF ι) :
    dnfWidth (substDNF s Φ) ≤ dnfWidth Φ := by
  rw [dnfWidth_le_iff]
  intro t' ht'
  simp only [substDNF, List.mem_filterMap] at ht'
  obtain ⟨t, htΦ, hst⟩ := ht'
  exact ((substTerm_spec s t).1 t' hst).trans (dnfWidth_le_iff.mp le_rfl t htΦ)

/-! ### Reduction from Lemma 14 to `P_‖^{NP[q]dt}(Which ⊕_{q+1} GapOR)` -/

/-- Query lower bound for `P^{NP(q)[1]dt}(Which ⊕_{q+1} GapOR)` by reduction from Lemma 14. -/
theorem pOneNpqDtComplexity_whichParityGapOr_lb (q n : ℕ) :
    (n : ℕ∞) ≤ (2 * max 1 (q * q) : ℕ) * pOneNpqDtComplexity q (whichParityGapOr q n) := by
  classical
  refine le_natCast_mul_pOneNpqDtComplexity (by have := le_max_left 1 (q * q); omega)
    fun T hT => ?_
  by_cases htop : POneNPqDt.cost T = ⊤
  · have hne0 : (2 * max 1 (q * q) : ℕ) ≠ 0 := by have := le_max_left 1 (q * q); omega
    rw [htop, ENat.mul_top (by exact_mod_cast hne0)]
    exact le_top
  · lift POneNPqDt.cost T to ℕ using htop with k hk
    by_cases hkn : n ≤ k
    · have h1 : 1 ≤ 2 * max 1 (q * q) := by have := le_max_left 1 (q * q); omega
      exact_mod_cast hkn.trans (Nat.le_mul_of_pos_left k (by omega))
    · push Not at hkn
      have hdepth_le : T.depth ≤ k := by
        have h1 : (T.depth : ℕ∞) ≤ POneNPqDt.cost T := le_self_add
        rw [← hk] at h1
        exact_mod_cast h1
      -- Follow the all-`false` root-to-leaf path of `T`.
      let z₀ : Fin (4 * (q + 1) * n) → Bool := fun _ => false
      let Q : Finset (Fin (4 * (q + 1) * n)) := T.queries z₀
      have hQ_le : #Q ≤ k := (DecisionTree.card_queries_le_depth T z₀).trans hdepth_le
      let leaf := DecisionTree.eval T z₀
      have hleaf_cost : NPqDt.cost leaf.query ≤ k := by
        have h1 : (NPqDt.cost leaf.query : ℕ∞) ≤ POneNPqDt.cost T :=
          (le_iSup (fun z => (NPqDt.cost (DecisionTree.eval T z).query : ℕ∞)) z₀).trans
            le_add_self
        rw [← hk] at h1
        exact_mod_cast h1
      -- Each block `(h, i)` has at least `n` unqueried positions (`2n - #Q ≥ n`).
      let freeSet (h : Fin 2) (i : Fin (q + 1)) : Finset (Fin (2 * n)) :=
        Finset.univ.filter fun j : Fin (2 * n) => whichEquiv q n (h, i, j) ∉ Q
      have hfree_card : ∀ h i, n ≤ #(freeSet h i) := by
        intro h i
        let qSet : Finset (Fin (2 * n)) :=
          Finset.univ.filter fun j : Fin (2 * n) => whichEquiv q n (h, i, j) ∈ Q
        have hqSet_le : #qSet ≤ #Q := by
          have hinj : Set.InjOn (fun j : Fin (2 * n) => whichEquiv q n (h, i, j))
              (qSet : Set (Fin (2 * n))) := fun j₁ _ j₂ _ heq => by
            have := (whichEquiv q n).injective heq
            exact (Prod.mk.inj (Prod.mk.inj this).2).2
          rw [← Finset.card_image_of_injOn hinj]
          refine Finset.card_le_card fun p hp => ?_
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
          exact (Finset.mem_filter.mp hj).2
        have hcompl : freeSet h i = Finset.univ \ qSet := by
          ext j; simp [freeSet, qSet]
        rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]
        omega
      let pos (h : Fin 2) (i : Fin (q + 1)) (a : Fin n) : Fin (2 * n) :=
        (freeSet h i).toList[a.val]'(lt_of_lt_of_le a.isLt (by simpa using hfree_card h i))
      have hpos_inj : ∀ h i, Function.Injective (pos h i) := by
        intro h i a₁ a₂ heq
        have hnd : (freeSet h i).toList.Nodup := Finset.nodup_toList _
        have hval := (List.Nodup.getElem_inj_iff hnd).mp heq
        exact Fin.ext hval
      have hpos_notQ : ∀ h i a, whichEquiv q n (h, i, pos h i a) ∉ Q := by
        intro h i a
        have hmem : pos h i a ∈ freeSet h i :=
          Finset.mem_toList.mp (List.getElem_mem _)
        exact (Finset.mem_filter.mp hmem).2
      -- Build the substitution `s : Fin (4*(q+1)*n) → Sum Bool (Fin q × Fin n)`.
      let oneHalf : Fin 2 := if leaf.negate then 1 else 0
      let s : Fin (4 * (q + 1) * n) → Sum Bool (Fin q × Fin n) := fun idx =>
        let p := (whichEquiv q n).symm idx
        let h := p.1
        let i := p.2.1
        let j := p.2.2
        if hex : ∃ a : Fin n, pos h i a = j then
          if hi : i.val < q then
            Sum.inr (⟨i.val, hi⟩, hex.choose)
          else
            Sum.inl (decide (h = oneHalf))
        else
          Sum.inl false
      -- Construct `T' : NPqDt q (Fin q × Fin n)` by substituting `s` into `leaf.query`.
      let T' : NPqDt q (Fin q × Fin n) := fun r => substDNF s (leaf.query r)
      have hT'_cost : NPqDt.cost T' ≤ k := by
        calc ∑ r : Fin q, dnfWidth (substDNF s (leaf.query r))
            ≤ ∑ r : Fin q, dnfWidth (leaf.query r) :=
              Finset.sum_le_sum fun r _ => dnfWidth_substDNF_le s (leaf.query r)
          _ = NPqDt.cost leaf.query := rfl
          _ ≤ k := hleaf_cost
      have hT'_comp : NPqDt.Computes T' (negPartialQuery (parityGapOr q n)) := by
        intro z' b hz'
        rw [negPartialQuery_eq_some_iff, parityGapOr_eq_some_iff] at hz'
        obtain ⟨hval', hb'⟩ := hz'
        have hb : b = !decide (Odd #(Finset.univ.filter fun i : Fin q =>
            ∃ a : Fin n, z' (i, a) = true)) := by
          simpa using congrArg (!·) hb'
        set z := evalSubst s z'
        -- (1) `z` agrees with `z₀` on all queries in `Q`, so `T.eval z = leaf`.
        have hz_Q : ∀ idx ∈ Q, z idx = z₀ idx := by
          intro idx hidxQ
          by_cases hex : ∃ a : Fin n,
              pos ((whichEquiv q n).symm idx).1 ((whichEquiv q n).symm idx).2.1 a =
                ((whichEquiv q n).symm idx).2.2
          · exfalso
            obtain ⟨a, ha⟩ := hex
            have hnotQ :=
              hpos_notQ ((whichEquiv q n).symm idx).1 ((whichEquiv q n).symm idx).2.1 a
            rw [ha, Equiv.apply_symm_apply] at hnotQ
            exact hnotQ hidxQ
          · simp [z, evalSubst, s, z₀, hex]
        have hTeval_z : DecisionTree.eval T z = leaf :=
          DecisionTree.eval_eq_of_forall_mem_queries T hz_Q
        -- (2) Compute `z` on each block `(h, i)`.
        have hz_pos : ∀ h i a,
            z (whichEquiv q n (h, i, pos h i a)) =
              if hi : i.val < q then z' (⟨i.val, hi⟩, a) else decide (h = oneHalf) := by
          intro h i a
          have hex : ∃ a' : Fin n, pos h i a' = pos h i a := ⟨a, rfl⟩
          have hchoose : hex.choose = a := hpos_inj h i hex.choose_spec
          simp only [z, evalSubst, s, Equiv.symm_apply_apply, hex, ↓reduceDIte]
          split_ifs with hi
          · simp [hchoose]
          · rfl
        have hz_nonpos : ∀ h i j, (∀ a : Fin n, pos h i a ≠ j) →
            z (whichEquiv q n (h, i, j)) = false := by
          intro h i j hnone
          have hnex : ¬∃ a : Fin n, pos h i a = j := fun ⟨a, ha⟩ => hnone a ha
          simp [z, evalSubst, s, Equiv.symm_apply_apply, hnex]
        -- (3) Verify every block satisfies `quarterGapOrValid n` and count nonzero blocks.
        have hvalid_z : ∀ h : Fin 2, ∀ i : Fin (q + 1),
            quarterGapOrValid n fun j => z (whichEquiv q n (h, i, j)) := by
          intro h i
          by_cases hi : i.val < q
          · rcases hval' ⟨i.val, hi⟩ with hall | hhalf
            · left
              intro j
              by_cases hex : ∃ a : Fin n, pos h i a = j
              · obtain ⟨a, rfl⟩ := hex
                simp [hz_pos h i a, hi, hall a]
              · exact hz_nonpos h i j fun a ha => hex ⟨a, ha⟩
            · right
              have hcard_le :
                  #(Finset.univ.filter fun a : Fin n => z' (⟨i.val, hi⟩, a) = true) ≤
                    #(Finset.univ.filter fun j : Fin (2 * n) =>
                      z (whichEquiv q n (h, i, j)) = true) := by
                have hinj : Set.InjOn (pos h i)
                    ((Finset.univ.filter fun a : Fin n =>
                      z' (⟨i.val, hi⟩, a) = true) : Set _) :=
                  fun _ _ _ _ heq => hpos_inj h i heq
                rw [← Finset.card_image_of_injOn hinj]
                refine Finset.card_le_card fun j hj => ?_
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simp [hz_pos h i a, hi, (Finset.mem_filter.mp ha).2]
              dsimp only at hhalf ⊢
              omega
          · by_cases hh : h = oneHalf
            · right
              have hcard_le : n ≤ #(Finset.univ.filter fun j : Fin (2 * n) =>
                  z (whichEquiv q n (h, i, j)) = true) := by
                have h1 : #(Finset.univ.image (pos h i)) = n := by
                  rw [Finset.card_image_of_injective _ (hpos_inj h i), Finset.card_univ,
                    Fintype.card_fin]
                calc n = #(Finset.univ.image (pos h i)) := h1.symm
                  _ ≤ #(Finset.univ.filter fun j : Fin (2 * n) =>
                      z (whichEquiv q n (h, i, j)) = true) := by
                    refine Finset.card_le_card fun j hj => ?_
                    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    rw [hz_pos h i a]
                    simp [hi, hh]
              dsimp only
              omega
            · left
              intro j
              by_cases hex : ∃ a : Fin n, pos h i a = j
              · obtain ⟨a, rfl⟩ := hex
                simp [hz_pos h i a, hi, hh]
              · exact hz_nonpos h i j fun a ha => hex ⟨a, ha⟩
        set ℓ := #(Finset.univ.filter fun i : Fin q => ∃ a : Fin n, z' (i, a) = true)
        have hcnt : ∀ h : Fin 2,
            #(Finset.univ.filter fun i : Fin (q + 1) =>
                ∃ j : Fin (2 * n), z (whichEquiv q n (h, i, j)) = true) =
              ℓ + if h = oneHalf then 1 else 0 := by
          intro h
          have hn_pos : 0 < n := by omega
          have hcast_iff : ∀ i : Fin q,
              (∃ j : Fin (2 * n), z (whichEquiv q n (h, i.castSucc, j)) = true) ↔
                (∃ a : Fin n, z' (i, a) = true) := by
            intro i
            constructor
            · rintro ⟨j, hj⟩
              by_cases hex : ∃ a : Fin n, pos h i.castSucc a = j
              · obtain ⟨a, rfl⟩ := hex
                rw [hz_pos h i.castSucc a] at hj
                simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte] at hj
                exact ⟨a, hj⟩
              · have := hz_nonpos h i.castSucc j fun a ha => hex ⟨a, ha⟩
                exact absurd (this.symm.trans hj) Bool.false_ne_true
            · rintro ⟨a, ha⟩
              refine ⟨pos h i.castSucc a, ?_⟩
              rw [hz_pos h i.castSucc a]
              simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
              exact ha
          have hlast_iff : (∃ j : Fin (2 * n), z (whichEquiv q n (h, Fin.last q, j)) = true) ↔
              h = oneHalf := by
            constructor
            · rintro ⟨j, hj⟩
              by_cases hex : ∃ a : Fin n, pos h (Fin.last q) a = j
              · obtain ⟨a, rfl⟩ := hex
                rw [hz_pos h (Fin.last q) a] at hj
                simpa using hj
              · have := hz_nonpos h (Fin.last q) j fun a ha => hex ⟨a, ha⟩
                exact absurd (this.symm.trans hj) Bool.false_ne_true
            · intro hh
              refine ⟨pos h (Fin.last q) ⟨0, hn_pos⟩, ?_⟩
              rw [hz_pos h (Fin.last q) ⟨0, hn_pos⟩]
              simp [hh]
          let S_h := Finset.univ.filter fun i : Fin (q + 1) =>
            ∃ j : Fin (2 * n), z (whichEquiv q n (h, i, j)) = true
          let S_init := (Finset.univ.filter fun i : Fin q =>
            ∃ a : Fin n, z' (i, a) = true).image Fin.castSucc
          have hcard_init : #S_init = ℓ :=
            Finset.card_image_of_injective _ (Fin.castSucc_injective q)
          have hlast_not : Fin.last q ∉ S_init := by
            intro hmem
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
            exact (Fin.castSucc_lt_last i).ne hi
          change #S_h = ℓ + if h = oneHalf then 1 else 0
          by_cases hh : h = oneHalf
          · have hSeq : S_h = insert (Fin.last q) S_init := by
              ext i
              cases i using Fin.lastCases with
              | last =>
                simp only [S_h, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  true_or, iff_true]
                exact hlast_iff.mpr hh
              | cast i =>
                simp only [S_h, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert, (Fin.castSucc_lt_last i).ne, false_or, S_init,
                  Finset.mem_image]
                rw [hcast_iff i]
                exact ⟨fun h => ⟨i, h, rfl⟩,
                  fun ⟨i', hi', heq⟩ => Fin.castSucc_injective q heq ▸ hi'⟩
            rw [hSeq, Finset.card_insert_of_notMem hlast_not, hcard_init]
            simp [hh]
          · have hSeq : S_h = S_init := by
              ext i
              cases i using Fin.lastCases with
              | last =>
                simp only [S_h, Finset.mem_filter, Finset.mem_univ, true_and, hlast_iff, hh,
                  hlast_not]
              | cast i =>
                simp only [S_h, Finset.mem_filter, Finset.mem_univ, true_and, S_init,
                  Finset.mem_image]
                rw [hcast_iff i]
                exact ⟨fun h => ⟨i, h, rfl⟩,
                  fun ⟨i', hi', heq⟩ => Fin.castSucc_injective q heq ▸ hi'⟩
            rw [hSeq, hcard_init]
            simp [hh]
        have hcnt0 := hcnt 0
        have hcnt1 := hcnt 1
        have hne_par : decide (Odd (ℓ + if (0 : Fin 2) = oneHalf then 1 else 0)) ≠
            decide (Odd (ℓ + if (1 : Fin 2) = oneHalf then 1 else 0)) := by
          cases hneg : leaf.negate <;>
            simp only [oneHalf, hneg, ↓reduceIte, Bool.false_eq_true, Fin.zero_ne_one, add_zero]
          · by_cases hodd : Odd ℓ <;> simp [Nat.odd_add, hodd]
          · by_cases hodd : Odd ℓ <;> simp [Nat.odd_add, hodd]
        have hwhich_z : whichParityGapOr q n z =
            some (decide (Odd (ℓ + if (0 : Fin 2) = oneHalf then 1 else 0))) := by
          simp only [whichParityGapOr, whichParityGapOrCore, Function.comp_apply, hcnt0, hcnt1]
          exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hvalid_z, hne_par⟩)
        have hTz := hT z _ hwhich_z
        have hT'eval : NPqDt.eval T' z' = NPqDt.eval leaf.query z := by
          simp only [NPqDt.eval_eq_delta, T']
          congr 1
          funext r
          exact eval_substDNF s (leaf.query r) z'
        simp only [POneNPqDt.eval_eq_xor, hTeval_z] at hTz
        rw [hT'eval, hb]
        cases hneg : leaf.negate <;>
          simp only [oneHalf, hneg, ↓reduceIte, Bool.false_eq_true, Bool.false_xor,
            Bool.true_xor, Fin.zero_ne_one, add_zero] at hTz ⊢
        · rw [hTz]
          by_cases hodd : Odd ℓ <;> simp [Nat.odd_add, hodd]
        · have := congrArg (!·) hTz
          simpa using this
      -- Apply Lemma 14 to `T'`!
      have h14 := lemma14_neg_parityGapOr_lb q n
      have hnp_le : npqDtComplexity q (negPartialQuery (parityGapOr q n)) ≤ k :=
        npqDtComplexity_le_iff.mpr ⟨T', hT'_comp, hT'_cost⟩
      exact h14.trans (mul_le_mul_right hnp_le _)

/-- Query lower bound for `P_‖^{NP[q]dt}(Which ⊕_{q+1} GapOR)`. -/
theorem pParNpDtComplexity_whichParityGapOr_lb (q n : ℕ) :
    (n : ℕ∞) ≤ (2 * max 1 (q * q) * max 1 q : ℕ) *
      pParNpDtComplexity q (whichParityGapOr q n) := by
  calc (n : ℕ∞)
      ≤ (2 * max 1 (q * q) : ℕ) * pOneNpqDtComplexity q (whichParityGapOr q n) :=
        pOneNpqDtComplexity_whichParityGapOr_lb q n
    _ ≤ (2 * max 1 (q * q) : ℕ) *
          ((max 1 q : ℕ) * pParNpDtComplexity q (whichParityGapOr q n)) :=
        mul_le_mul_right (lemma11_npDt q (whichParityGapOr q n)).2 _
    _ = ((2 * max 1 (q * q) * max 1 q : ℕ) : ℕ∞) *
          pParNpDtComplexity q (whichParityGapOr q n) := by push_cast; ring

/-- Lifted communication lower bound for `P_‖^{NP[q]cc}(Which ⊕_{q+1} GapOR ∘ g^N)` via
Theorem 4.(ii). -/
theorem pParNpCcComplexity_lift_whichParityGapOr_lb (q : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℕ∞) * (Nat.log 2 (4 * (q + 1) * n) : ℕ∞) ≤
      (2 * max 1 (q * q) * max 1 q * (84 * max 1 q * max 1 (q * (q + 2))) : ℕ) *
        pParNpCcComplexity q (liftPartial (whichParityGapOr q n) ((4 * (q + 1) * n) ^ 20)) := by
  have hN2 : 2 ≤ 4 * (q + 1) * n := by
    have : 4 ≤ 4 * (q + 1) * n := by nlinarith
    omega
  have hdt := pParNpDtComplexity_whichParityGapOr_lb q n
  have h4 := (theorem4_ii hN2 q (whichParityGapOr q n)).1
  calc (n : ℕ∞) * (Nat.log 2 (4 * (q + 1) * n) : ℕ∞)
      ≤ ((2 * max 1 (q * q) * max 1 q : ℕ) *
            pParNpDtComplexity q (whichParityGapOr q n)) *
          (Nat.log 2 (4 * (q + 1) * n) : ℕ∞) := mul_le_mul_left hdt _
    _ = (2 * max 1 (q * q) * max 1 q : ℕ) *
          (pParNpDtComplexity q (whichParityGapOr q n) *
            (Nat.log 2 (4 * (q + 1) * n) : ℕ∞)) := by rw [mul_assoc]
    _ ≤ (2 * max 1 (q * q) * max 1 q : ℕ) *
          ((84 * max 1 q * max 1 (q * (q + 2)) : ℕ) *
            pParNpCcComplexity q
              (liftPartial (whichParityGapOr q n) ((4 * (q + 1) * n) ^ 20))) :=
        mul_le_mul_right h4 _
    _ = ((2 * max 1 (q * q) * max 1 q * (84 * max 1 q * max 1 (q * (q + 2))) : ℕ) : ℕ∞) *
          pParNpCcComplexity q (liftPartial (whichParityGapOr q n) ((4 * (q + 1) * n) ^ 20)) := by
        push_cast; ring

/-! ### Comap monotonicity for `P_‖^{NP[q]cc}` and padded family for Theorem 3 -/

private def comapPPar {q : ℕ} {X Y X' Y' : Type*} (φ : X' → X) (ψ : Y' → Y) :
    PParNPcc q X Y → PParNPcc q X' Y'
  | .output l =>
    .output ⟨l.out, fun i => (l.queries i).map fun r => (φ ⁻¹' r.1, ψ ⁻¹' r.2)⟩
  | .alice send p₀ p₁ => .alice (send ∘ φ) (comapPPar φ ψ p₀) (comapPPar φ ψ p₁)
  | .bob send p₀ p₁ => .bob (send ∘ ψ) (comapPPar φ ψ p₀) (comapPPar φ ψ p₁)

private theorem run_comapPPar {q : ℕ} {X Y X' Y' : Type*} (φ : X' → X) (ψ : Y' → Y)
    (P : PParNPcc q X Y) (x' : X') (y' : Y') :
    (comapPPar φ ψ P).run x' y' =
      ⟨(P.run (φ x') (ψ y')).out,
        fun i => ((P.run (φ x') (ψ y')).queries i).map fun r => (φ ⁻¹' r.1, ψ ⁻¹' r.2)⟩ := by
  induction P with
  | output l => rfl
  | alice send p₀ p₁ ih₀ ih₁ => cases h : send (φ x') <;> simp [comapPPar, h, ih₀, ih₁]
  | bob send p₀ p₁ ih₀ ih₁ => cases h : send (ψ y') <;> simp [comapPPar, h, ih₀, ih₁]

private theorem depth_comapPPar {q : ℕ} {X Y X' Y' : Type*} (φ : X' → X) (ψ : Y' → Y)
    (P : PParNPcc q X Y) : (comapPPar φ ψ P).depth = P.depth := by
  induction P with
  | output l => rfl
  | alice _ _ _ ih₀ ih₁ => simp [comapPPar, Protocol.depth, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [comapPPar, Protocol.depth, ih₀, ih₁]

/-- Precomposing inputs cannot increase `P_‖^{NP[q]cc}` communication complexity. -/
theorem pParNpCcComplexity_comap_le (q : ℕ) {X Y X' Y' : Type*}
    (φ : X' → X) (ψ : Y' → Y) (F : PartialCommFun X Y) :
    pParNpCcComplexity q (fun x' y' => F (φ x') (ψ y')) ≤ pParNpCcComplexity q F := by
  refine le_pParNpCcComplexity_iff.mpr fun P hP => ?_
  let P' : PParNPcc q X' Y' := comapPPar φ ψ P
  have hcomp : PParNPcc.Computes P' (fun x' y' => F (φ x') (ψ y')) := by
    intro x' y' b hF
    have hev : PParNPcc.eval P' x' y' = PParNPcc.eval P (φ x') (ψ y') := by
      simp only [PParNPcc.eval_eq_run, P', run_comapPPar]
      congr 1
      funext i
      rw [Bool.eq_iff_iff, NPcc.eval_eq_true_iff, NPcc.eval_eq_true_iff]
      simp [NPcc.accepts_iff]
    rw [hev]
    exact hP (φ x') (ψ y') b hF
  refine (pParNpCcComplexity_le_of_computes hcomp).trans ?_
  have hdepth : P'.depth = P.depth := depth_comapPPar φ ψ P
  have hsup : (⨆ x' : X', ⨆ y' : Y', (NPqCc.cost (Protocol.run P' x' y').queries : ℕ∞)) ≤
      ⨆ x : X, ⨆ y : Y, (NPqCc.cost (Protocol.run P x y).queries : ℕ∞) := by
    refine iSup_le fun x' => iSup_le fun y' => ?_
    have hcost : NPqCc.cost (Protocol.run P' x' y').queries =
        NPqCc.cost (Protocol.run P (φ x') (ψ y')).queries := by
      simp [P', run_comapPPar, NPqCc.cost_eq_sum, NPcc.cost_eq_clog]
    rw [hcost]
    exact le_iSup_of_le (φ x') (le_iSup (fun y =>
      (NPqCc.cost (Protocol.run P (φ x') y).queries : ℕ∞)) (ψ y'))
  simp only [PParNPcc.cost_eq_add_iSup, hdepth]
  exact add_le_add le_rfl hsup

/-- Largest block-half parameter `n ≤ L` such that `(4 * (q + 1) * n) ^ 21 ≤ L`. -/
private def paramN (q L : ℕ) : ℕ :=
  ((Finset.range (L + 1)).filter fun n => (4 * (q + 1) * n) ^ 21 ≤ L).sup id

private theorem paramN_pow_le (q L : ℕ) : (4 * (q + 1) * paramN q L) ^ 21 ≤ L := by
  let S := (Finset.range (L + 1)).filter fun n => (4 * (q + 1) * n) ^ 21 ≤ L
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos L), by simp⟩
  obtain ⟨m, hmS, hmsup⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ id
  have : paramN q L = m := hmsup
  rw [this]
  exact (Finset.mem_filter.mp hmS).2

private theorem le_paramN_of_pow_le {q L n₀ : ℕ} (h : (4 * (q + 1) * n₀) ^ 21 ≤ L) :
    n₀ ≤ paramN q L := by
  have hn0L : n₀ ≤ L := by
    have h1 : n₀ ≤ 4 * (q + 1) * n₀ := by nlinarith
    have h2 : 4 * (q + 1) * n₀ ≤ (4 * (q + 1) * n₀) ^ 21 :=
      Nat.le_self_pow (by norm_num : 21 ≠ 0) _
    omega
  refine Finset.le_sup (f := id) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn0L), h⟩

/-- Decode Alice's `L`-bit string to `Fin N → Fin (N ^ 20)` when `N ^ 21 ≤ L` (`1 ≤ N`). -/
private def decodeAlice {N L : ℕ} (hN : 1 ≤ N) (hL : N ^ 21 ≤ L) (x : BitString L) :
    Fin N → Fin (N ^ 20) := fun i =>
  let b := Nat.clog 2 (N ^ 20)
  have hb_le : b ≤ N ^ 20 :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hNb : N * b ≤ L := by
    calc N * b ≤ N * N ^ 20 := Nat.mul_le_mul_left N hb_le
      _ = N ^ 21 := by ring
      _ ≤ L := hL
  let chunk : BitString b := fun k =>
    x ⟨i.val * b + k.val, by
      have h1 : i.val * b + k.val < (i.val + 1) * b := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left k.isLt _
      have h2 : (i.val + 1) * b ≤ N * b := Nat.mul_le_mul_right b i.isLt
      omega⟩
  ⟨(BitString.equivFin b chunk).val % (N ^ 20), Nat.mod_lt _ (by positivity)⟩

/-- Encode Alice's pointer vector `Fin N → Fin (N ^ 20)` into `BitString L`. -/
private def encodeAlice {N L : ℕ} (x : Fin N → Fin (N ^ 20)) : BitString L := fun idx =>
  let b := Nat.clog 2 (N ^ 20)
  if h0 : 0 < b then
    if h1 : idx.val / b < N then
      BitString.indexBits (x ⟨idx.val / b, h1⟩) ⟨idx.val % b, Nat.mod_lt _ h0⟩
    else false
  else false

private theorem decodeAlice_encodeAlice {N L : ℕ} (hN : 2 ≤ N) (hL : N ^ 21 ≤ L)
    (x : Fin N → Fin (N ^ 20)) :
    decodeAlice (by omega : 1 ≤ N) hL (encodeAlice (L := L) x) = x := by
  funext i
  have hb_pos : 0 < Nat.clog 2 (N ^ 20) := by
    refine Nat.clog_pos (by norm_num) ?_
    exact Nat.one_lt_pow (by norm_num) (by omega)
  have hchunk : (fun k : Fin (Nat.clog 2 (N ^ 20)) =>
      encodeAlice (L := L) x ⟨i.val * Nat.clog 2 (N ^ 20) + k.val, by
        have hb_le : Nat.clog 2 (N ^ 20) ≤ N ^ 20 :=
          (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr Nat.lt_two_pow_self.le
        have hNb : N * Nat.clog 2 (N ^ 20) ≤ L := by
          calc N * Nat.clog 2 (N ^ 20) ≤ N * N ^ 20 := Nat.mul_le_mul_left N hb_le
            _ = N ^ 21 := by ring
            _ ≤ L := hL
        have h1 : i.val * Nat.clog 2 (N ^ 20) + k.val < (i.val + 1) * Nat.clog 2 (N ^ 20) := by
          rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left k.isLt _
        have h2 : (i.val + 1) * Nat.clog 2 (N ^ 20) ≤ N * Nat.clog 2 (N ^ 20) :=
          Nat.mul_le_mul_right _ i.isLt
        omega⟩) = BitString.indexBits (x i) := by
    funext k
    have hdiv : (i.val * Nat.clog 2 (N ^ 20) + k.val) / Nat.clog 2 (N ^ 20) = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt k.isLt, add_zero]
    have hmod : (i.val * Nat.clog 2 (N ^ 20) + k.val) % Nat.clog 2 (N ^ 20) = k.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    simp only [encodeAlice, hb_pos, ↓reduceDIte, hdiv, i.isLt, hmod]
  ext
  simp only [decodeAlice, hchunk, BitString.indexBits, Equiv.apply_symm_apply, Fin.val_castLE,
    Nat.mod_eq_of_lt (x i).isLt]

/-- Decode Bob's `L`-bit string to `Fin N → Fin (N ^ 20) → Bool` when `N ^ 21 ≤ L`. -/
private def decodeBob {N L : ℕ} (hL : N ^ 21 ≤ L) (y : BitString L) :
    Fin N → Fin (N ^ 20) → Bool := fun i a =>
  y ⟨i.val * N ^ 20 + a.val, by
    have h1 : i.val * N ^ 20 + a.val < (i.val + 1) * N ^ 20 := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left a.isLt _
    have h2 : (i.val + 1) * N ^ 20 ≤ N * N ^ 20 := Nat.mul_le_mul_right _ i.isLt
    have h3 : N * N ^ 20 = N ^ 21 := by ring
    omega⟩

/-- Encode Bob's blocks `Fin N → Fin (N ^ 20) → Bool` into `BitString L`. -/
private def encodeBob {N L : ℕ} (hN : 1 ≤ N) (y : Fin N → Fin (N ^ 20) → Bool) :
    BitString L := fun idx =>
  if h : idx.val / N ^ 20 < N then
    y ⟨idx.val / N ^ 20, h⟩ ⟨idx.val % N ^ 20, Nat.mod_lt _ (by positivity)⟩
  else false

private theorem decodeBob_encodeBob {N L : ℕ} (hN : 1 ≤ N) (hL : N ^ 21 ≤ L)
    (y : Fin N → Fin (N ^ 20) → Bool) :
    decodeBob hL (encodeBob (L := L) hN y) = y := by
  funext i a
  have hm_pos : 0 < N ^ 20 := by positivity
  have hdiv : (i.val * N ^ 20 + a.val) / N ^ 20 = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt a.isLt, add_zero]
  have hmod : (i.val * N ^ 20 + a.val) % N ^ 20 = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  simp only [decodeBob, encodeBob, hdiv, i.isLt, ↓reduceDIte, hmod]

/-- The explicit separating partial-function family for Theorem 3: at input bit-length `L`,
`Which ⊕_{q+1} GapOR ∘ g^N` at parameter `n = paramN q L`, `N = 4(q+1)n`, `m = N ^ 20` (and
empty domain when `paramN q L = 0`). -/
noncomputable def theorem3Family (q : ℕ) : PartialCommFamily := fun L x y =>
  if hn : 1 ≤ paramN q L then
    let N := 4 * (q + 1) * paramN q L
    have hN1 : 1 ≤ N := by dsimp only [N]; nlinarith
    liftPartial (whichParityGapOr q (paramN q L)) (N ^ 20)
      (decodeAlice hN1 (paramN_pow_le q L) x) (decodeBob (paramN_pow_le q L) y)
  else none

private theorem clog_pow20_add_one_le {N L : ℕ} (hNL : N ≤ L) :
    Nat.clog 2 (N ^ 20) + 1 ≤ 46 * Nat.log 2 (L + 2) := by
  have hlog1 : 1 ≤ Nat.log 2 (L + 2) := Nat.log_pos (by norm_num) (by omega)
  have hN_le : N ≤ 2 ^ (2 * Nat.log 2 (L + 2)) := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (L + 2)
    have hNlt : N ≤ L + 2 := by omega
    exact (hNlt.trans hlt.le).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm_le : N ^ 20 ≤ 2 ^ (40 * Nat.log 2 (L + 2)) := by
    calc N ^ 20 ≤ (2 ^ (2 * Nat.log 2 (L + 2))) ^ 20 := Nat.pow_le_pow_left hN_le 20
      _ = 2 ^ (40 * Nat.log 2 (L + 2)) := by rw [← pow_mul]; congr 1; ring
  have hc40 : Nat.clog 2 (N ^ 20) ≤ 40 * Nat.log 2 (L + 2) :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hm_le
  omega

private theorem rpqCcComplexity_none_le (q : ℕ) {X Y : Type*} :
    rpqCcComplexity q (fun (_ : X) (_ : Y) => (none : Option Bool)) ≤ 0 := by
  let μ0 : RPqCc q X Y := fun _ => PMF.pure (.output false)
  have hcomp0 : RPqCc.Computes μ0 (fun _ _ => none) := fun _ _ _ h => by cases h
  exact (rpqCcComplexity_le_of_computes hcomp0).trans (by simp [RPqCc.cost_eq_sum, μ0,
    PublicCoin.depth])

/-- `theorem3Family q` lies in `RP(q+1)^cc` for partial functions. -/
theorem theorem3Family_mem_RP (q : ℕ) : theorem3Family q ∈ RP_cc_partial (q + 1) := by
  set C_q : ℕ := max 1 ((q + 1) * max 1 (q + 1)) * (3 * (q + 1))
  refine ((isPolyLog_log.const_mul (C_q * 46))).mono fun L => ?_
  by_cases hn : 1 ≤ paramN q L
  · set n := paramN q L
    set N := 4 * (q + 1) * n
    have hN1 : 1 ≤ N := by dsimp only [N]; nlinarith
    have hNL : N ≤ L :=
      (Nat.le_self_pow (by norm_num : 21 ≠ 0) N).trans (paramN_pow_le q L)
    have hfun : theorem3Family q L =
        fun x y => liftPartial (whichParityGapOr q n) (N ^ 20)
          (decodeAlice hN1 (paramN_pow_le q L) x) (decodeBob (paramN_pow_le q L) y) := by
      funext x y; simp [theorem3Family, hn, n, N]
    rw [hfun]
    calc rpqCcComplexity (q + 1) _
        ≤ rpqCcComplexity (q + 1) (liftPartial (whichParityGapOr q n) (N ^ 20)) :=
          rpqCcComplexity_comap_le (q + 1) _ _ _
      _ ≤ rpqDtComplexity (q + 1) (whichParityGapOr q n) * ((Nat.clog 2 (N ^ 20) + 1 : ℕ) : ℕ∞) :=
          rpqCcComplexity_lift_le (q + 1) _
      _ ≤ (C_q : ℕ∞) * ((46 * Nat.log 2 (L + 2) : ℕ) : ℕ∞) :=
          mul_le_mul' (rpqDtComplexity_whichParityGapOr_le q n)
            (by exact_mod_cast clog_pow20_add_one_le hNL)
      _ = ((C_q * 46 : ℕ) : ℕ∞) * (Nat.log 2 (L + 2) : ℕ∞) := by push_cast; ring
  · have hnone : theorem3Family q L = fun _ _ => none := by
      funext x y; simp [theorem3Family, hn]
    rw [hnone]
    exact (rpqCcComplexity_none_le (q + 1)).trans bot_le

/-- `theorem3Family q` lies in `coRP(q+1)^cc` for partial functions. -/
theorem theorem3Family_mem_coRP (q : ℕ) : theorem3Family q ∈ coRP_cc_partial (q + 1) := by
  set C_q : ℕ := max 1 ((q + 1) * max 1 (q + 1)) * (3 * (q + 1))
  refine ((isPolyLog_log.const_mul (C_q * 46))).mono fun L => ?_
  by_cases hn : 1 ≤ paramN q L
  · set n := paramN q L
    set N := 4 * (q + 1) * n
    have hN1 : 1 ≤ N := by dsimp only [N]; nlinarith
    have hNL : N ≤ L :=
      (Nat.le_self_pow (by norm_num : 21 ≠ 0) N).trans (paramN_pow_le q L)
    have hfun : negPartialFamily (theorem3Family q) L =
        fun x y => liftPartial (negPartialQuery (whichParityGapOr q n)) (N ^ 20)
          (decodeAlice hN1 (paramN_pow_le q L) x) (decodeBob (paramN_pow_le q L) y) := by
      funext x y; simp [negPartialFamily_eq_neg, negPartialComm_eq_map, theorem3Family, hn, n, N,
        liftPartial_eq_ind, negPartialQuery_eq_map]
    rw [hfun]
    calc rpqCcComplexity (q + 1) _
        ≤ rpqCcComplexity (q + 1) (liftPartial (negPartialQuery (whichParityGapOr q n)) (N ^ 20)) :=
          rpqCcComplexity_comap_le (q + 1) _ _ _
      _ ≤ rpqDtComplexity (q + 1) (negPartialQuery (whichParityGapOr q n)) *
            ((Nat.clog 2 (N ^ 20) + 1 : ℕ) : ℕ∞) := rpqCcComplexity_lift_le (q + 1) _
      _ ≤ (C_q : ℕ∞) * ((46 * Nat.log 2 (L + 2) : ℕ) : ℕ∞) :=
          mul_le_mul' (rpqDtComplexity_neg_whichParityGapOr_le q n)
            (by exact_mod_cast clog_pow20_add_one_le hNL)
      _ = ((C_q * 46 : ℕ) : ℕ∞) * (Nat.log 2 (L + 2) : ℕ∞) := by push_cast; ring
  · have hnone : negPartialFamily (theorem3Family q) L = fun _ _ => none := by
      funext x y; simp [negPartialFamily_eq_neg, negPartialComm_eq_map, theorem3Family, hn]
    rw [hnone]
    exact (rpqCcComplexity_none_le (q + 1)).trans bot_le

/-- `theorem3Family q` does not lie in `P_‖^{NP[q]cc}` for partial functions. -/
theorem theorem3Family_not_mem_PPar_NP (q : ℕ) :
    theorem3Family q ∉ PPar_NP_cc_partial q := by
  rintro ⟨C, d, hC⟩
  set A_q : ℕ := 2 * max 1 (q * q) * max 1 q * (84 * max 1 q * max 1 (q * (q + 2)))
  set B_q : ℕ := 21 * (Nat.clog 2 (4 * (q + 1)) + 2)
  obtain ⟨m, hm⟩ := exists_mul_pow_lt_two_pow (A_q * C * B_q ^ d + 1) d
  let L : ℕ := (4 * (q + 1) * 2 ^ m) ^ 21
  have hn_ge : 2 ^ m ≤ paramN q L := le_paramN_of_pow_le le_rfl
  have hn1 : 1 ≤ paramN q L := (Nat.one_le_two_pow).trans hn_ge
  set n := paramN q L
  set N := 4 * (q + 1) * n
  have hN1 : 1 ≤ N := by dsimp only [N]; nlinarith
  have hN2 : 2 ≤ N := by dsimp only [N]; nlinarith
  have hcomap : pParNpCcComplexity q (liftPartial (whichParityGapOr q n) (N ^ 20)) ≤
      pParNpCcComplexity q (theorem3Family q L) := by
    have hfun : liftPartial (whichParityGapOr q n) (N ^ 20) =
        fun x y => theorem3Family q L
          (encodeAlice (L := L) x) (encodeBob (L := L) hN1 y) := by
      funext x y
      simp only [theorem3Family, hn1, ↓reduceDIte, n, N]
      rw [decodeAlice_encodeAlice hN2 (paramN_pow_le q L),
        decodeBob_encodeBob hN1 (paramN_pow_le q L)]
    rw [hfun]
    exact pParNpCcComplexity_comap_le q _ _ _
  have hlb := pParNpCcComplexity_lift_whichParityGapOr_lb q hn1
  have hlogN : 1 ≤ Nat.log 2 N := Nat.log_pos (by norm_num) hN2
  have hn_le_cost : (n : ℕ∞) ≤ (A_q : ℕ∞) * pParNpCcComplexity q (theorem3Family q L) := by
    calc (n : ℕ∞) = (n : ℕ∞) * 1 := (mul_one _).symm
      _ ≤ (n : ℕ∞) * (Nat.log 2 N : ℕ∞) := mul_le_mul_right (by exact_mod_cast hlogN) _
      _ ≤ (A_q : ℕ∞) * pParNpCcComplexity q (liftPartial (whichParityGapOr q n) (N ^ 20)) := hlb
      _ ≤ (A_q : ℕ∞) * pParNpCcComplexity q (theorem3Family q L) := mul_le_mul_right hcomap _
  have hub : (A_q : ℕ∞) * pParNpCcComplexity q (theorem3Family q L) ≤
      ((A_q * (C * (Nat.log 2 (L + 2)) ^ d) : ℕ) : ℕ∞) := by
    have := mul_le_mul_right (hC L) (A_q : ℕ∞)
    exact this.trans_eq (by push_cast; rfl)
  have hnat : n ≤ A_q * (C * (Nat.log 2 (L + 2)) ^ d) := by
    exact_mod_cast hn_le_cost.trans hub
  have hlogL : Nat.log 2 (L + 2) ≤ B_q * (m + 1) := by
    have h4q : 4 * (q + 1) ≤ 2 ^ Nat.clog 2 (4 * (q + 1)) :=
      Nat.le_pow_clog (by norm_num) (4 * (q + 1))
    have hbase : 4 * (q + 1) * 2 ^ m ≤ 2 ^ (Nat.clog 2 (4 * (q + 1)) + m) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ h4q
    have hL_le : L ≤ 2 ^ (21 * (Nat.clog 2 (4 * (q + 1)) + m)) := by
      calc L = (4 * (q + 1) * 2 ^ m) ^ 21 := rfl
        _ ≤ (2 ^ (Nat.clog 2 (4 * (q + 1)) + m)) ^ 21 := Nat.pow_le_pow_left hbase 21
        _ = 2 ^ (21 * (Nat.clog 2 (4 * (q + 1)) + m)) := by rw [← pow_mul, mul_comm]
    have hexp_le : 21 * (Nat.clog 2 (4 * (q + 1)) + m) + 1 ≤ B_q * (m + 1) := by
      dsimp only [B_q]
      have : 21 * (Nat.clog 2 (4 * (q + 1)) + 2) * (m + 1) =
          21 * (Nat.clog 2 (4 * (q + 1)) + m) +
            (21 * m * (Nat.clog 2 (4 * (q + 1)) + 1) + 21 * 2) := by ring
      omega
    have hL2_lt : L + 2 < 2 ^ (B_q * (m + 1) + 1) := by
      have hge2 : 2 ≤ 2 ^ (21 * (Nat.clog 2 (4 * (q + 1)) + m)) := by
        have hpos : 1 ≤ 21 * (Nat.clog 2 (4 * (q + 1)) + m) := by
          have : 1 ≤ Nat.clog 2 (4 * (q + 1)) := Nat.clog_pos (by norm_num) (by omega)
          omega
        exact (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by norm_num) hpos)
      calc L + 2 < 2 ^ (21 * (Nat.clog 2 (4 * (q + 1)) + m)) +
            2 ^ (21 * (Nat.clog 2 (4 * (q + 1)) + m)) + 1 := by omega
        _ = 2 ^ (21 * (Nat.clog 2 (4 * (q + 1)) + m) + 1) + 1 := by rw [pow_succ]; ring
        _ ≤ 2 ^ (B_q * (m + 1)) + 1 :=
            Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) hexp_le) 1
        _ ≤ 2 ^ (B_q * (m + 1) + 1) := by
            have h1 : 1 ≤ 2 ^ (B_q * (m + 1)) := Nat.one_le_two_pow
            rw [pow_succ]; omega
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hL2_lt)
  have hcontra : 2 ^ m ≤ (A_q * C * B_q ^ d) * (m + 1) ^ d := by
    calc 2 ^ m ≤ n := hn_ge
      _ ≤ A_q * (C * (Nat.log 2 (L + 2)) ^ d) := hnat
      _ ≤ A_q * (C * (B_q * (m + 1)) ^ d) :=
          Nat.mul_le_mul_left A_q (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlogL d))
      _ = (A_q * C * B_q ^ d) * (m + 1) ^ d := by rw [mul_pow]; ring
  have h1 : (A_q * C * B_q ^ d) * (m + 1) ^ d ≤ (A_q * C * B_q ^ d + 1) * (m + 1) ^ d :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  omega

/-- **Theorem 3**: For partial two-party Boolean functions and every constant `q : ℕ`,
`RP(q+1)^cc ∩ coRP(q+1)^cc ⊈ P_‖^{NP[q]cc}`. -/
theorem theorem3 (q : ℕ) :
    ¬(RP_cc_partial (q + 1) ∩ coRP_cc_partial (q + 1) ⊆ PPar_NP_cc_partial q) := fun hsub =>
  theorem3Family_not_mem_PPar_NP q (hsub ⟨theorem3Family_mem_RP q, theorem3Family_mem_coRP q⟩)

/-! ### Partial-hierarchy strictness corollaries -/

/-- Strict inclusion `P_‖^{NP[q]cc} ⊊ NP(q+1)^cc ∩ coNP(q+1)^cc` for partial functions. -/
theorem PPar_NP_cc_partial_ssubset_inter_succ (q : ℕ) :
    PPar_NP_cc_partial q ⊂ NP_cc_partial (q + 1) ∩ coNP_cc_partial (q + 1) := by
  refine ⟨Set.subset_inter (PPar_NP_cc_partial_subset_NP_succ q)
      (PPar_NP_cc_partial_subset_coNP_succ q), fun hsub => ?_⟩
  exact theorem3 q ((Set.inter_subset_inter (RP_cc_partial_subset_NP_cc_partial (q + 1))
    (coRP_cc_partial_subset_coNP_cc_partial (q + 1))).trans hsub)

/-- Strict inclusion `P_‖^{RP[q]cc} ⊊ RP(q+1)^cc ∩ coRP(q+1)^cc` for partial functions. -/
theorem PPar_RP_cc_partial_ssubset_inter_succ (q : ℕ) :
    PPar_RP_cc_partial q ⊂ RP_cc_partial (q + 1) ∩ coRP_cc_partial (q + 1) := by
  refine ⟨Set.subset_inter (PPar_RP_cc_partial_subset_RP_succ q)
      (PPar_RP_cc_partial_subset_coRP_succ q), fun hsub => ?_⟩
  exact theorem3 q (hsub.trans (PPar_RP_cc_partial_subset_PPar_NP_cc_partial q))

/-- Strict inclusion `P_‖^{NP[q]cc} ⊊ NP(q+1)^cc` for partial functions. -/
theorem PPar_NP_cc_partial_ssubset_NP_succ (q : ℕ) :
    PPar_NP_cc_partial q ⊂ NP_cc_partial (q + 1) :=
  ⟨PPar_NP_cc_partial_subset_NP_succ q, fun hsub =>
    theorem3 q (Set.inter_subset_left.trans
      ((RP_cc_partial_subset_NP_cc_partial (q + 1)).trans hsub))⟩

/-- Strict inclusion `P_‖^{RP[q]cc} ⊊ RP(q+1)^cc` for partial functions. -/
theorem PPar_RP_cc_partial_ssubset_RP_succ (q : ℕ) :
    PPar_RP_cc_partial q ⊂ RP_cc_partial (q + 1) :=
  ⟨PPar_RP_cc_partial_subset_RP_succ q, fun hsub =>
    theorem3 q (Set.inter_subset_left.trans
      (hsub.trans (PPar_RP_cc_partial_subset_PPar_NP_cc_partial q)))⟩

/-! ### Unconditional non-degenerate model witnesses -/

/-- Non-vacuity witness for total-function models (`parityNonEq`, `theorem1Family`, `coRP_cc_total`,
and `PPar_RP_cc_total`): `parityNonEq 1 2` is non-constant on non-trivial inputs, and
`theorem1Family 1` lies in `coRP(1)^cc ⊆ P_‖^{RP[1]cc}`. -/
theorem nonvacuity_total_models :
    (∃ x₁ y₁ x₂ y₂ : Fin 1 → BitString 2,
      parityNonEq 1 2 x₁ y₁ = false ∧ parityNonEq 1 2 x₂ y₂ = true) ∧
    theorem1Family 1 ∈ coRP_cc_total 1 ∧
    theorem1Family 1 ∈ PPar_RP_cc_total 1 := by
  refine ⟨⟨fun _ _ => false, fun _ _ => false, fun _ _ => false, fun _ _ => true, ?_, ?_⟩,
    theorem1Family_mem_coRP 1,
    coRP_cc_total_subset_PPar 1 (theorem1Family_mem_coRP 1)⟩
  · decide
  · decide

/-- Non-vacuity witness for partial-function models (`whichParityGapOr`, `AltConjDL`, and
`theorem3Family`): `whichParityGapOr 1 2` genuinely takes `some true`, `some false`, and `none`
on `Fin 16 → Bool`, `gapOr 2` has a finite `AltConjDL 1`, and `theorem3Family 1` lies in
`RP(2)^cc ∩ coRP(2)^cc`. -/
theorem nonvacuity_partial_models :
    (∃ z₁ z₂ z₃ : Fin (4 * (1 + 1) * 2) → Bool,
      whichParityGapOr 1 2 z₁ = some true ∧
      whichParityGapOr 1 2 z₂ = some false ∧
      whichParityGapOr 1 2 z₃ = none) ∧
    (∃ LC : AltConjDL 1 (Fin 2), LC.Computes (gapOr 2) ∧ LC.cost ≤ 2) ∧
    (theorem3Family 1 ∈ RP_cc_partial 2 ∩ coRP_cc_partial 2) := by
  classical
  refine ⟨?_, ?_, ⟨theorem3Family_mem_RP 1, theorem3Family_mem_coRP 1⟩⟩
  · let z₁ : Fin (4 * (1 + 1) * 2) → Bool := fun idx =>
      let p := (whichEquiv 1 2).symm idx
      decide (p.1 = 0 ∧ p.2.1 = 0)
    let z₂ : Fin (4 * (1 + 1) * 2) → Bool := fun idx =>
      let p := (whichEquiv 1 2).symm idx
      decide (p.1 = 1 ∧ p.2.1 = 0)
    let z₃ : Fin (4 * (1 + 1) * 2) → Bool := fun _ => false
    refine ⟨z₁, z₂, z₃, ?_, ?_, ?_⟩
    · have hv : ∀ h : Fin 2, ∀ i : Fin 2,
          quarterGapOrValid 2 fun j : Fin 4 => (z₁ ∘ whichEquiv 1 2) (h, i, j) := by
        intro h i
        have hsimp : (fun j : Fin 4 => (z₁ ∘ whichEquiv 1 2) (h, i, j)) =
            fun _ => decide (h = 0 ∧ i = 0) := by
          funext j; simp [z₁, Equiv.symm_apply_apply]
        rw [hsimp]
        fin_cases h <;> fin_cases i <;> simp [quarterGapOrValid]
      have hc0 : #(Finset.univ.filter fun i : Fin 2 =>
          ∃ j : Fin 4, (z₁ ∘ whichEquiv 1 2) (0, i, j) = true) = 1 := by
        have h1 : (Finset.univ.filter fun i : Fin 2 =>
            ∃ j : Fin 4, (z₁ ∘ whichEquiv 1 2) (0, i, j) = true) = {0} := by
          ext i; simp [z₁, Equiv.symm_apply_apply]
        rw [h1]; simp
      have hc1 : #(Finset.univ.filter fun i : Fin 2 =>
          ∃ j : Fin 4, (z₁ ∘ whichEquiv 1 2) (1, i, j) = true) = 0 := by
        have h1 : (Finset.univ.filter fun i : Fin 2 =>
            ∃ j : Fin 4, (z₁ ∘ whichEquiv 1 2) (1, i, j) = true) = ∅ := by
          ext i; simp [z₁, Equiv.symm_apply_apply]
        rw [h1]; simp
      rw [whichParityGapOr, whichParityGapOrCore]
      rw [hc0, hc1]
      split_ifs with h
      · decide
      · exact absurd ⟨hv, by decide⟩ h
    · have hv : ∀ h : Fin 2, ∀ i : Fin 2,
          quarterGapOrValid 2 fun j : Fin 4 => (z₂ ∘ whichEquiv 1 2) (h, i, j) := by
        intro h i
        have hsimp : (fun j : Fin 4 => (z₂ ∘ whichEquiv 1 2) (h, i, j)) =
            fun _ => decide (h = 1 ∧ i = 0) := by
          funext j; simp [z₂, Equiv.symm_apply_apply]
        rw [hsimp]
        fin_cases h <;> fin_cases i <;> simp [quarterGapOrValid]
      have hc0 : #(Finset.univ.filter fun i : Fin 2 =>
          ∃ j : Fin 4, (z₂ ∘ whichEquiv 1 2) (0, i, j) = true) = 0 := by
        have h1 : (Finset.univ.filter fun i : Fin 2 =>
            ∃ j : Fin 4, (z₂ ∘ whichEquiv 1 2) (0, i, j) = true) = ∅ := by
          ext i; simp [z₂, Equiv.symm_apply_apply]
        rw [h1]; simp
      have hc1 : #(Finset.univ.filter fun i : Fin 2 =>
          ∃ j : Fin 4, (z₂ ∘ whichEquiv 1 2) (1, i, j) = true) = 1 := by
        have h1 : (Finset.univ.filter fun i : Fin 2 =>
            ∃ j : Fin 4, (z₂ ∘ whichEquiv 1 2) (1, i, j) = true) = {0} := by
          ext i; simp [z₂, Equiv.symm_apply_apply]
        rw [h1]; simp
      rw [whichParityGapOr, whichParityGapOrCore]
      rw [hc0, hc1]
      split_ifs with h
      · decide
      · exact absurd ⟨hv, by decide⟩ h
    · simp [whichParityGapOr, whichParityGapOrCore, z₃]
  · exact exists_altConjDL_cost_le_n (gapOr 2) (by omega)

end Papers.lipics_icalp_2020_92
