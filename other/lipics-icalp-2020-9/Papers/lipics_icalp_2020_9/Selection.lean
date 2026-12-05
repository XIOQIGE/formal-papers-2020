module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Bassilakis, Andrew Drucker, Mika Göös,
   Lunjia Hu, Weiyun Ma, and Li-Yang Tan, "The Power of Many Samples in Query Complexity",
   lipics-icalp-2020-9, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.9. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2020_9.Defs
public import Papers.lipics_icalp_2020_9.ErrorReduction
public import Papers.lipics_icalp_2020_9.Bootstrap
public import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Selection vs. Correlated Samples: Lemma 5.1, Claim 5.2, Theorem 1.3, and Corollary 1.4

This module formalizes Section 5 of *The Power of Many Samples in Query Complexity* (ICALP 2020):

- **Lemma 5.1** (`lemma_5_1_corr_eq_theta_biCorr`): `Corr_{1/3}(f, P) = Θ(biCorr_{1/3}(f, P))`.
- **Claim 5.2** (`claim_5_2_biCorr_le_sel`): `biCorr_ε(f, P) ≤ Sel_ε(f, (P.d0 + P.d1)/2)`.
- **Theorem 1.3** (`theorem_1_3_item1`, `theorem_1_3_item2`, `theorem_1_3_item3`):
  1. For every `P : DistPair f`, `Corr_{1/3}(f, P) ≤ 144 * Sel_{1/3}(f, mix P.d0 P.d1)`.
  2. For `XOR_n` (`n ≥ 3`), there is an explicit balanced distribution pair `xorSelectionDist n hn`
     with `Corr_{1/3}(XOR_n, P) ≤ 40000` and `Sel_{1/3}(XOR_n, mix P.d0 P.d1) ≥ n - 2`.
  3. Failure of error reduction for `Sel`: for the same distribution,
     `Sel_{1/2 - 1/200}(XOR_n, D) ≤ 1` while `Sel_{1/3}(XOR_n, D) ≥ n - 2`.
- **Corollary 1.4** (`corollary_1_4_sel_eq_theta_randomized`, `corollary_1_4_total`):
  `Sel_{1/3}(f) = Θ(R_{1/3}(f))`.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.lipics_icalp_2020_9

/-! ## Basic Attainment Lemmas for `biCorr` and `Sel` -/

/-- Querying all `n` coordinates of sample `(0, false)` solves `k`-bi-correlated samples with
`0` error. -/
theorem exists_zero_error_kBiCorr {n k : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} (P : DistPair f) (hk : 1 ≤ k) :
    ∃ t : AlphabetDecisionTree (Fin k × Bool × Fin n) A Bool,
      t.depth ≤ n ∧ distinguishError t (pairProd P.d0 P.d1 k) (pairProd P.d1 P.d0 k) = 0 := by
  obtain ⟨t0, ht0, hd0⟩ := AlphabetDecisionTree.exists_eval_eq_depth_le (ι := Fin n) (A := A)
    (fun x => (f x).getD false)
  let j0 : Fin k := ⟨0, hk⟩
  let t := t0.mapQueries (fun i : Fin n => (j0, false, i))
  refine ⟨t, by simpa [t, Fintype.card_fin] using hd0, ?_⟩
  have hacc (dA dB : PMF (Fin n → A)) (b : Bool) (hsuppA : ∀ x ∈ dA.support, f x = some b) :
      acceptProb t (pairProd dA dB k) = if b = true then 1 else 0 := by
    rw [acceptProb_eq_sum]
    by_cases hb : b = true
    · subst hb
      simp only [↓reduceIte]
      trans (∑ x : Fin k × Bool × Fin n → A, (pairProd dA dB k x).toReal)
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ (pairProd dA dB k).support
        · rw [PMF.mem_support_iff, pairProd_apply] at hx
          have h0 : (fun i => x (j0, false, i)) ∈ dA.support := by
            rw [PMF.mem_support_iff]
            simpa using Finset.prod_ne_zero_iff.mp hx (j0, false) (Finset.mem_univ _)
          have hev : t.eval x = true := by
            have hcomp : (x ∘ fun i => (j0, false, i)) = fun i => x (j0, false, i) := rfl
            rw [AlphabetDecisionTree.eval_mapQueries, hcomp, ht0, hsuppA _ h0]
            rfl
          simp [hev]
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
      · exact Cslib.Probability.PMF.sum_toReal (pairProd dA dB k)
    · simp only [hb]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x ∈ (pairProd dA dB k).support
      · rw [PMF.mem_support_iff, pairProd_apply] at hx
        have h0 : (fun i => x (j0, false, i)) ∈ dA.support := by
          rw [PMF.mem_support_iff]
          simpa using Finset.prod_ne_zero_iff.mp hx (j0, false) (Finset.mem_univ _)
        have hb' : b = false := by cases b <;> simp_all
        have hev : t.eval x = false := by
          have hcomp : (x ∘ fun i => (j0, false, i)) = fun i => x (j0, false, i) := rfl
          rw [AlphabetDecisionTree.eval_mapQueries, hcomp, ht0, hsuppA _ h0, hb']
          rfl
        simp [hev]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
  have ha0 := hacc P.d0 P.d1 false P.supp_d0
  have ha1 := hacc P.d1 P.d0 true P.supp_d1
  simp [distinguishError_eq, ha0, ha1]

theorem kBiCorrComplexity_le_iff {n k : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {ε : ℝ} (hε : 0 ≤ ε) (P : DistPair f) (hk : 1 ≤ k) (d : ℕ) :
    kBiCorrComplexity ε P k ≤ d ↔
      ∃ t : AlphabetDecisionTree (Fin k × Bool × Fin n) A Bool,
        t.depth ≤ d ∧ distinguishError t (pairProd P.d0 P.d1 k) (pairProd P.d1 P.d0 k) ≤ ε := by
  obtain ⟨t0, hd0, herr0⟩ := exists_zero_error_kBiCorr P hk
  have hne : {m : ℕ | ∃ t : AlphabetDecisionTree (Fin k × Bool × Fin n) A Bool,
      t.depth ≤ m ∧ distinguishError t (pairProd P.d0 P.d1 k) (pairProd P.d1 P.d0 k) ≤
        ε}.Nonempty :=
    ⟨n, t0, hd0, herr0.le.trans hε⟩
  constructor
  · intro h
    obtain ⟨t, ht, herr⟩ := Nat.sInf_mem hne
    exact ⟨t, ht.trans h, herr⟩
  · intro h
    exact Nat.sInf_le h

theorem kBiCorrComplexity_le_n {n k : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {ε : ℝ} (hε : 0 ≤ ε) (P : DistPair f) (hk : 1 ≤ k) :
    kBiCorrComplexity ε P k ≤ n := by
  obtain ⟨t0, hd0, herr0⟩ := exists_zero_error_kBiCorr P hk
  exact (kBiCorrComplexity_le_iff hε P hk n).mpr ⟨t0, hd0, herr0.le.trans hε⟩

theorem biCorrComplexityAt_le_iff {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {ε : ℝ} (hε : 0 ≤ ε) (P : DistPair f) (d : ℕ) :
    biCorrComplexityAt ε P ≤ d ↔
      ∃ k ≥ 1, ∃ t : AlphabetDecisionTree (Fin k × Bool × Fin n) A Bool,
        t.depth ≤ d ∧ distinguishError t (pairProd P.d0 P.d1 k) (pairProd P.d1 P.d0 k) ≤ ε := by
  have hne : {m : ℕ | ∃ k ≥ 1, kBiCorrComplexity ε P k ≤ m}.Nonempty :=
    ⟨n, 1, le_rfl, kBiCorrComplexity_le_n hε P le_rfl⟩
  constructor
  · intro h
    obtain ⟨k, hk, hk_le⟩ := Nat.sInf_mem hne
    exact ⟨k, hk, (kBiCorrComplexity_le_iff hε P hk d).mp (hk_le.trans h)⟩
  · rintro ⟨k, hk, t, ht, herr⟩
    exact Nat.sInf_le ⟨k, hk, (kBiCorrComplexity_le_iff hε P hk d).mpr ⟨t, ht, herr⟩⟩

theorem biCorrComplexityAt_le_n {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {ε : ℝ} (hε : 0 ≤ ε) (P : DistPair f) :
    biCorrComplexityAt ε P ≤ n :=
  Nat.sInf_le ⟨1, le_rfl, kBiCorrComplexity_le_n hε P le_rfl⟩

theorem biCorrComplexity_le_iff {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {ε : ℝ} (hε : 0 ≤ ε) (d : ℕ) :
    biCorrComplexity ε f ≤ d ↔ ∀ P : DistPair f, biCorrComplexityAt ε P ≤ d := by
  have hbdd : BddAbove {m : ℕ | ∃ P : DistPair f, biCorrComplexityAt ε P = m} :=
    ⟨n, by rintro _ ⟨P, rfl⟩; exact biCorrComplexityAt_le_n hε P⟩
  constructor
  · intro h P
    exact (le_csSup hbdd ⟨P, rfl⟩).trans h
  · intro h
    by_cases hne : {m : ℕ | ∃ P : DistPair f, biCorrComplexityAt ε P = m}.Nonempty
    · exact csSup_le hne (by rintro _ ⟨P, rfl⟩; exact h P)
    · rw [biCorrComplexity_eq_sSup, Set.not_nonempty_iff_eq_empty.mp hne]
      simp

/-- Querying all `n` coordinates of sample `0` solves `k`-selection with `0` error for any
distribution `D` supported on `f`'s domain. -/
theorem exists_zero_error_kSel {n k : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {D : PMF (Fin n → A)} (hD : ∀ x ∈ D.support, (f x).isSome)
    (hk : 1 ≤ k) :
    ∃ t : AlphabetDecisionTree (Fin k × Fin n) A (Fin k × Bool),
      t.depth ≤ n ∧ selectionError f t D = 0 := by
  obtain ⟨t0, ht0, hd0⟩ := AlphabetDecisionTree.exists_eval_eq_depth_le (ι := Fin n) (A := A)
    (fun x => (f x).getD false)
  let j0 : Fin k := ⟨0, hk⟩
  let t : AlphabetDecisionTree (Fin k × Fin n) A (Fin k × Bool) :=
    (t0.mapQueries (fun i : Fin n => (j0, i))).map (fun b => (j0, b))
  refine ⟨t, by simpa [t, Fintype.card_fin] using hd0, ?_⟩
  rw [selectionError_eq]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x ∈ (sampleProd D k).support
  · rw [PMF.mem_support_iff, sampleProd_apply] at hx
    have h0 : (fun i => x (j0, i)) ∈ D.support :=
      (PMF.mem_support_iff _ _).mpr (Finset.prod_ne_zero_iff.mp hx j0 (Finset.mem_univ _))
    have hsome := hD _ h0
    have hev : t.eval x = (j0, (f (fun i => x (j0, i))).getD false) := by
      have hcomp : (x ∘ fun i => (j0, i)) = fun i => x (j0, i) := rfl
      simp [t, AlphabetDecisionTree.eval_map, AlphabetDecisionTree.eval_mapQueries, hcomp,
        ht0]
    rw [hev]
    cases hfx : f (fun i => x (j0, i)) with
    | none => simp [hfx] at hsome
    | some b => simp
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]

theorem kSelComplexity_le_iff {n k : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {D : PMF (Fin n → A)} (hD : ∀ x ∈ D.support, (f x).isSome)
    {ε : ℝ} (hε : 0 ≤ ε) (hk : 1 ≤ k) (d : ℕ) :
    kSelComplexity ε f D k ≤ d ↔
      ∃ t : AlphabetDecisionTree (Fin k × Fin n) A (Fin k × Bool),
        t.depth ≤ d ∧ selectionError f t D ≤ ε := by
  obtain ⟨t0, hd0, herr0⟩ := exists_zero_error_kSel hD hk
  have hne : {m : ℕ | ∃ t : AlphabetDecisionTree (Fin k × Fin n) A (Fin k × Bool),
      t.depth ≤ m ∧ selectionError f t D ≤ ε}.Nonempty :=
    ⟨n, t0, hd0, herr0.le.trans hε⟩
  constructor
  · intro h
    obtain ⟨t, ht, herr⟩ := Nat.sInf_mem hne
    exact ⟨t, ht.trans h, herr⟩
  · intro h
    exact Nat.sInf_le h

theorem kSelComplexity_le_n {n k : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {D : PMF (Fin n → A)} (hD : ∀ x ∈ D.support, (f x).isSome)
    {ε : ℝ} (hε : 0 ≤ ε) (hk : 1 ≤ k) :
    kSelComplexity ε f D k ≤ n := by
  obtain ⟨t0, hd0, herr0⟩ := exists_zero_error_kSel hD hk
  exact (kSelComplexity_le_iff hD hε hk n).mpr ⟨t0, hd0, herr0.le.trans hε⟩

theorem selComplexityAt_le_iff {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {D : PMF (Fin n → A)} (hD : ∀ x ∈ D.support, (f x).isSome)
    {ε : ℝ} (hε : 0 ≤ ε) (d : ℕ) :
    selComplexityAt ε f D ≤ d ↔
      ∃ k ≥ 1, ∃ t : AlphabetDecisionTree (Fin k × Fin n) A (Fin k × Bool),
        t.depth ≤ d ∧ selectionError f t D ≤ ε := by
  have hne : {m : ℕ | ∃ k ≥ 1, kSelComplexity ε f D k ≤ m}.Nonempty :=
    ⟨n, 1, le_rfl, kSelComplexity_le_n hD hε le_rfl⟩
  constructor
  · intro h
    obtain ⟨k, hk, hk_le⟩ := Nat.sInf_mem hne
    exact ⟨k, hk, (kSelComplexity_le_iff hD hε hk d).mp (hk_le.trans h)⟩
  · rintro ⟨k, hk, t, ht, herr⟩
    exact Nat.sInf_le ⟨k, hk, (kSelComplexity_le_iff hD hε hk d).mpr ⟨t, ht, herr⟩⟩

theorem selComplexityAt_le_n {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {D : PMF (Fin n → A)} (hD : ∀ x ∈ D.support, (f x).isSome)
    {ε : ℝ} (hε : 0 ≤ ε) :
    selComplexityAt ε f D ≤ n :=
  Nat.sInf_le ⟨1, le_rfl, kSelComplexity_le_n hD hε le_rfl⟩

theorem selComplexity_le_iff {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {ε : ℝ} (hε : 0 ≤ ε) (d : ℕ) :
    selComplexity ε f ≤ d ↔
      ∀ D : PMF (Fin n → A), (∀ x ∈ D.support, (f x).isSome) → selComplexityAt ε f D ≤ d := by
  have hbdd : BddAbove {m : ℕ | ∃ D : PMF (Fin n → A), (∀ x ∈ D.support, (f x).isSome) ∧
      selComplexityAt ε f D = m} :=
    ⟨n, by rintro _ ⟨D, hD, rfl⟩; exact selComplexityAt_le_n hD hε⟩
  constructor
  · intro h D hD
    exact (le_csSup hbdd ⟨D, hD, rfl⟩).trans h
  · intro h
    by_cases hne : {m : ℕ | ∃ D : PMF (Fin n → A), (∀ x ∈ D.support, (f x).isSome) ∧
        selComplexityAt ε f D = m}.Nonempty
    · exact csSup_le hne (by rintro _ ⟨D, hD, rfl⟩; exact h D hD)
    · rw [selComplexity_eq_sSup, Set.not_nonempty_iff_eq_empty.mp hne]
      simp

/-- Easy direction of Corollary 1.4: `Sel_ε(f) ≤ R_ε(f)` for every partial Boolean function `f`. -/
theorem selComplexity_le_partialRandomizedComplexity {n : ℕ} (ε : ℝ≥0) (f : PartialBoolFun n) :
    selComplexity (ε : ℝ) f ≤ partialRandomizedComplexity ε f := by
  rw [selComplexity_le_iff ε.coe_nonneg]
  intro D hD
  obtain ⟨t, hd, herr⟩ := (partialRandomizedComplexity_le_iff_forall_dist ε f _).mp le_rfl D hD
  let t1 : AlphabetDecisionTree (Fin 1 × Fin n) Bool (Fin 1 × Bool) :=
    ((AlphabetDecisionTree.ofDecisionTree t).mapQueries (fun i : Fin n => ((0 : Fin 1),
      i))).map
      (fun b => ((0 : Fin 1), b))
  refine (selComplexityAt_le_iff hD ε.coe_nonneg _).mpr ⟨1, le_rfl, t1, by simpa [t1] using hd, ?_⟩
  rw [randomizedCost_distributionalError_eq_sum] at herr
  have hsel : selectionError f t1 D =
      ∑ x : Cslib.BitString n, (D x).toReal * if f x = some (t.eval x) then 0 else 1 := by
    rw [selectionError_eq]
    let e : (Fin 1 × Fin n → Bool) ≃ Cslib.BitString n :=
      { toFun := fun y i => y (0, i)
        invFun := fun x p => x p.2
        left_inv := fun y => by funext ⟨j, i⟩; rw [Fin.eq_zero j]
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsp : (sampleProd D 1 (e.symm x)).toReal = (D x).toReal := by
      rw [sampleProd_apply_toReal]
      simp [e]
    have hev : t1.eval (e.symm x) = (0, t.eval x) := by
      simp [t1, e, AlphabetDecisionTree.eval_map, AlphabetDecisionTree.eval_mapQueries,
        AlphabetDecisionTree.eval_ofDecisionTree]
      rfl
    rw [hsp, hev]
    rfl
  linarith

/-! ## Lemma 5.1: `Corr_{1/3}(f, P) = Θ(biCorr_{1/3}(f, P))` -/

/-- Fix one boolean slot (`false` or `true`) of a bi-correlated tree to a fixed `k`-tuple `u`. -/
def fixBoolSlot {n k : ℕ} {A β : Type*} (slot : Bool) (u : Fin k × Fin n → A) :
    AlphabetDecisionTree (Fin k × Bool × Fin n) A β → AlphabetDecisionTree (Fin k × Fin n) A β
  | .leaf b => .leaf b
  | .node (j, b, i) ch =>
      if b = slot then
        fixBoolSlot slot u (ch (u (j, i)))
      else
        .node (j, i) fun a => fixBoolSlot slot u (ch a)

theorem depth_fixBoolSlot_le {n k : ℕ} {A β : Type*} [Fintype A] (slot : Bool)
    (u : Fin k × Fin n → A) (t : AlphabetDecisionTree (Fin k × Bool × Fin n) A β) :
    (fixBoolSlot slot u t).depth ≤ t.depth := by
  induction t with
  | leaf _ => simp [fixBoolSlot]
  | node p ch ih =>
    rcases p with ⟨j, b, i⟩
    simp only [fixBoolSlot]
    split_ifs with hb
    · exact (ih (u (j, i))).trans (by
        simp only [AlphabetDecisionTree.depth_node]
        exact (Finset.le_sup (f := fun a => (ch a).depth) (Finset.mem_univ (u (j, i)))).trans
          (Nat.le_succ _))
    · simp only [AlphabetDecisionTree.depth_node]
      refine Nat.add_le_add_right (Finset.sup_le fun a _ => ?_) 1
      exact (ih a).trans (Finset.le_sup (f := fun a => (ch a).depth) (Finset.mem_univ a))

theorem eval_fixBoolSlot {n k : ℕ} {A β : Type*} (slot : Bool) (u v : Fin k × Fin n → A)
    (t : AlphabetDecisionTree (Fin k × Bool × Fin n) A β) :
    (fixBoolSlot slot u t).eval v =
      t.eval (fun p : Fin k × Bool × Fin n => if p.2.1 =
        slot then u (p.1, p.2.2) else v (p.1, p.2.2)) := by
  induction t with
  | leaf _ => rfl
  | node p ch ih =>
    rcases p with ⟨j, b, i⟩
    simp only [fixBoolSlot, AlphabetDecisionTree.eval_node]
    split_ifs with hb
    · exact ih (u (j, i))
    · exact ih (v (j, i))

/-- Splitting a bi-correlated acceptance probability by fixing slot `true` (`dB`) or
`false` (`dA`). -/
theorem acceptProb_pairProd_eq_sum_fixBoolSlot_true {n k : ℕ} {A : Type*} [Fintype A]
    (dA dB : PMF (Fin n → A)) (t : AlphabetDecisionTree (Fin k × Bool × Fin n) A Bool) :
    acceptProb t (pairProd dA dB k) =
      ∑ u : Fin k × Fin n → A, (sampleProd dB k u).toReal *
        acceptProb (fixBoolSlot true u t) (sampleProd dA k) := by
  let e : (Fin k × Fin n → A) × (Fin k × Fin n → A) ≃ (Fin k × Bool × Fin n → A) :=
    { toFun := fun p q => if q.2.1 = true then p.2 (q.1, q.2.2) else p.1 (q.1, q.2.2)
      invFun := fun x => (fun p => x (p.1, false, p.2), fun p => x (p.1, true, p.2))
      left_inv := fun ⟨a, b⟩ => by ext ⟨j, i⟩ <;> simp
      right_inv := fun x => by
        funext ⟨j, b, i⟩
        cases b <;> simp }
  simp only [acceptProb_eq_sum]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hprob : (pairProd dA dB k (e (v, u))).toReal =
      (sampleProd dB k u).toReal * (sampleProd dA k v).toReal := by
    rw [pairProd_apply_toReal, Fintype.prod_prod_type, sampleProd_apply_toReal,
      sampleProd_apply_toReal, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.prod_bool]
    rfl
  rw [hprob, eval_fixBoolSlot true u v t]
  have he : (fun p : Fin k × Bool × Fin n =>
      if p.2.1 = true then u (p.1, p.2.2) else v (p.1, p.2.2)) = e (v, u) := rfl
  rw [he, mul_assoc]

theorem acceptProb_pairProd_eq_sum_fixBoolSlot_false {n k : ℕ} {A : Type*} [Fintype A]
    (dA dB : PMF (Fin n → A)) (t : AlphabetDecisionTree (Fin k × Bool × Fin n) A Bool) :
    acceptProb t (pairProd dA dB k) =
      ∑ u : Fin k × Fin n → A, (sampleProd dA k u).toReal *
        acceptProb (fixBoolSlot false u t) (sampleProd dB k) := by
  let e : (Fin k × Fin n → A) × (Fin k × Fin n → A) ≃ (Fin k × Bool × Fin n → A) :=
    { toFun := fun p q => if q.2.1 = false then p.1 (q.1, q.2.2) else p.2 (q.1, q.2.2)
      invFun := fun x => (fun p => x (p.1, false, p.2), fun p => x (p.1, true, p.2))
      left_inv := fun ⟨a, b⟩ => by ext ⟨j, i⟩ <;> simp
      right_inv := fun x => by
        funext ⟨j, b, i⟩
        cases b <;> simp }
  simp only [acceptProb_eq_sum]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hprob : (pairProd dA dB k (e (u, v))).toReal =
      (sampleProd dA k u).toReal * (sampleProd dB k v).toReal := by
    rw [pairProd_apply_toReal, Fintype.prod_prod_type, sampleProd_apply_toReal,
      sampleProd_apply_toReal, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.prod_bool, mul_comm]
    rfl
  rw [hprob, eval_fixBoolSlot false u v t]
  have he : (fun p : Fin k × Bool × Fin n =>
      if p.2.1 = false then u (p.1, p.2.2) else v (p.1, p.2.2)) = e (u, v) := rfl
  rw [he, mul_assoc]

/-- Easy direction of Lemma 5.1: `biCorr_ε(f, P) ≤ Corr_ε(f, P)`. -/
theorem biCorrComplexityAt_le_corrComplexityAt {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {ε : ℝ} (hε : 0 ≤ ε) (P : DistPair f) :
    biCorrComplexityAt ε P ≤ corrComplexityAt ε P := by
  obtain ⟨k, hk, t, hd, herr⟩ := (corrComplexityAt_le_iff hε P _).mp le_rfl
  let t' : AlphabetDecisionTree (Fin k × Bool × Fin n) A Bool :=
    t.mapQueries fun p : Fin k × Fin n => (p.1, false, p.2)
  refine (biCorrComplexityAt_le_iff hε P _).mpr ⟨k, hk, t', by simpa [t'] using hd, ?_⟩
  have hacc (dA dB : PMF (Fin n → A)) :
      acceptProb t' (pairProd dA dB k) = acceptProb t (sampleProd dA k) := by
    rw [acceptProb_pairProd_eq_sum_fixBoolSlot_true]
    have hfix (u : Fin k × Fin n → A) : fixBoolSlot true u t' = t := by
      clear herr hd
      induction t with
      | leaf _ => rfl
      | node p ch ih =>
        rcases p with ⟨j, i⟩
        simp only [t', AlphabetDecisionTree.mapQueries_node, fixBoolSlot]
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        funext a
        exact ih a
    simp_rw [hfix, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  simpa [distinguishError_eq, hacc P.d0 P.d1, hacc P.d1 P.d0] using herr

/-- Hard direction of Lemma 5.1: `Corr_{1/3}(f, P) ≤ 144 * biCorr_{1/3}(f, P)`. -/
theorem corrComplexityAt_le_mul_biCorrComplexityAt {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} (P : DistPair f) :
    corrComplexityAt (1 / 3 : ℝ) P ≤ 144 * biCorrComplexityAt (1 / 3 : ℝ) P := by
  obtain ⟨k, hk, t, hd, herr⟩ :=
    (biCorrComplexityAt_le_iff (ε := 1 / 3) (by norm_num) P _).mp le_rfl
  -- From `distinguishError ≤ 1/3`, we have `p10 - p01 ≥ 1/3`.
  set p10 := acceptProb t (pairProd P.d1 P.d0 k)
  set p00 := acceptProb t (pairProd P.d0 P.d0 k)
  set p01 := acceptProb t (pairProd P.d0 P.d1 k)
  have hgap : (1 / 3 : ℝ) ≤ p10 - p01 := by
    rw [distinguishError_eq] at herr
    linarith
  -- Hybrid argument: either `p10 - p00 ≥ 1/6` or `p00 - p01 ≥ 1/6`, yielding a `k`-sample
  -- distinguisher of depth `≤ biCorr` and error `≤ 1/2 - 1/12`.
  have hweak : ∃ t' : AlphabetDecisionTree (Fin k × Fin n) A Bool,
      t'.depth ≤ biCorrComplexityAt (1 / 3 : ℝ) P ∧
        distinguishError t' (sampleProd P.d0 k) (sampleProd P.d1 k) ≤ 1 / 2 - 1 / 12 := by
    rcases le_or_gt (1 / 6 : ℝ) (p10 - p00) with hcase | hcase
    · -- Fix slot `true` to `u ∼ P.d0^k`.
      have havg : (1 / 6 : ℝ) ≤ ∑ u : Fin k × Fin n → A, (sampleProd P.d0 k u).toReal *
          (acceptProb (fixBoolSlot true u t) (sampleProd P.d1 k) -
            acceptProb (fixBoolSlot true u t) (sampleProd P.d0 k)) := by
        have h1 := acceptProb_pairProd_eq_sum_fixBoolSlot_true P.d1 P.d0 t
        have h2 := acceptProb_pairProd_eq_sum_fixBoolSlot_true P.d0 P.d0 t
        have hdiff : p10 - p00 = ∑ u : Fin k × Fin n → A, (sampleProd P.d0 k u).toReal *
            (acceptProb (fixBoolSlot true u t) (sampleProd P.d1 k) -
              acceptProb (fixBoolSlot true u t) (sampleProd P.d0 k)) := by
          dsimp [p10, p00]
          rw [h1, h2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => by ring
        linarith
      have hex : ∃ u : Fin k × Fin n → A, (1 / 6 : ℝ) ≤
          acceptProb (fixBoolSlot true u t) (sampleProd P.d1 k) -
            acceptProb (fixBoolSlot true u t) (sampleProd P.d0 k) := by
        by_contra hnone
        push Not at hnone
        have hlt : ∑ u : Fin k × Fin n → A, (sampleProd P.d0 k u).toReal *
            (acceptProb (fixBoolSlot true u t) (sampleProd P.d1 k) -
              acceptProb (fixBoolSlot true u t) (sampleProd P.d0 k)) <
            ∑ u : Fin k × Fin n → A, (sampleProd P.d0 k u).toReal * (1 / 6 : ℝ) := by
          obtain ⟨u0, hu0⟩ := (sampleProd P.d0 k).support_nonempty
          have hu0_pos : 0 < (sampleProd P.d0 k u0).toReal :=
            ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hu0) (PMF.apply_ne_top _ _)
          exact Finset.sum_lt_sum
            (fun u _ => mul_le_mul_of_nonneg_left (hnone u).le ENNReal.toReal_nonneg)
            ⟨u0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hnone u0) hu0_pos⟩
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul] at hlt
        linarith
      obtain ⟨u0, hu0⟩ := hex
      refine ⟨fixBoolSlot true u0 t, (depth_fixBoolSlot_le true u0 t).trans hd, ?_⟩
      rw [distinguishError_eq]
      linarith
    · -- `p00 - p01 ≥ 1/6`: fix slot `false` to `u ∼ P.d0^k` and negate the output!
      have hcase' : (1 / 6 : ℝ) ≤ p00 - p01 := by linarith
      have havg : (1 / 6 : ℝ) ≤ ∑ u : Fin k × Fin n → A, (sampleProd P.d0 k u).toReal *
          (acceptProb (fixBoolSlot false u t) (sampleProd P.d0 k) -
            acceptProb (fixBoolSlot false u t) (sampleProd P.d1 k)) := by
        have h1 := acceptProb_pairProd_eq_sum_fixBoolSlot_false P.d0 P.d0 t
        have h2 := acceptProb_pairProd_eq_sum_fixBoolSlot_false P.d0 P.d1 t
        have hdiff : p00 - p01 = ∑ u : Fin k × Fin n → A, (sampleProd P.d0 k u).toReal *
            (acceptProb (fixBoolSlot false u t) (sampleProd P.d0 k) -
              acceptProb (fixBoolSlot false u t) (sampleProd P.d1 k)) := by
          dsimp [p00, p01]
          rw [h1, h2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => by ring
        linarith
      have hex : ∃ u : Fin k × Fin n → A, (1 / 6 : ℝ) ≤
          acceptProb (fixBoolSlot false u t) (sampleProd P.d0 k) -
            acceptProb (fixBoolSlot false u t) (sampleProd P.d1 k) := by
        by_contra hnone
        push Not at hnone
        have hlt : ∑ u : Fin k × Fin n → A, (sampleProd P.d0 k u).toReal *
            (acceptProb (fixBoolSlot false u t) (sampleProd P.d0 k) -
              acceptProb (fixBoolSlot false u t) (sampleProd P.d1 k)) <
            ∑ u : Fin k × Fin n → A, (sampleProd P.d0 k u).toReal * (1 / 6 : ℝ) := by
          obtain ⟨u0, hu0⟩ := (sampleProd P.d0 k).support_nonempty
          have hu0_pos : 0 < (sampleProd P.d0 k u0).toReal :=
            ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hu0) (PMF.apply_ne_top _ _)
          exact Finset.sum_lt_sum
            (fun u _ => mul_le_mul_of_nonneg_left (hnone u).le ENNReal.toReal_nonneg)
            ⟨u0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hnone u0) hu0_pos⟩
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul] at hlt
        linarith
      obtain ⟨u0, hu0⟩ := hex
      let tNeg := (fixBoolSlot false u0 t).map (!·)
      have hacc_neg (d : PMF (Fin k × Fin n → A)) :
          acceptProb tNeg d = 1 - acceptProb (fixBoolSlot false u0 t) d := by
        rw [← rejectProb_eq_one_sub, acceptProb_eq_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [tNeg, AlphabetDecisionTree.eval_map]
        cases (fixBoolSlot false u0 t).eval x <;> simp
      refine ⟨tNeg, by simpa [tNeg] using (depth_fixBoolSlot_le false u0 t).trans hd, ?_⟩
      rw [distinguishError_eq, hacc_neg, hacc_neg]
      linarith
  obtain ⟨t', ht'_d, ht'_err⟩ := hweak
  -- Amplify from error `1/2 - 1/12` to `exp (-2 * 144 / 144) = exp (-2) ≤ 1/3` via Fact 1.1!
  obtain ⟨T, hTd, hTerr⟩ := exists_amplified_kCorr (m := 144) (δ := 1 / 12) t' (by norm_num) ht'_err
  have hexp_le : Real.exp (-2 * (144 : ℝ) * (1 / 12 : ℝ) ^ 2) ≤ 1 / 3 := by
    have heq : (-2 : ℝ) * (144 : ℝ) * (1 / 12 : ℝ) ^ 2 = -2 := by norm_num
    rw [heq, Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    linarith
  refine (corrComplexityAt_le_iff (by norm_num) P _).mpr ⟨144 * k, by omega, T, ?_,
    hTerr.trans hexp_le⟩
  exact hTd.trans (Nat.mul_le_mul_left 144 ht'_d)

/-- **Lemma 5.1**: For every balanced distribution pair `P : DistPair f`,
`biCorr_{1/3}(f, P) ≤ Corr_{1/3}(f, P) ≤ 144 * biCorr_{1/3}(f, P)`. -/
theorem lemma_5_1_corr_eq_theta_biCorr {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} (P : DistPair f) :
    biCorrComplexityAt (1 / 3 : ℝ) P ≤ corrComplexityAt (1 / 3 : ℝ) P ∧
      corrComplexityAt (1 / 3 : ℝ) P ≤ 144 * biCorrComplexityAt (1 / 3 : ℝ) P :=
  ⟨biCorrComplexityAt_le_corrComplexityAt (by norm_num) P,
   corrComplexityAt_le_mul_biCorrComplexityAt P⟩

/-- Distribution-free form of Lemma 5.1:
`biCorr_{1/3}(f) ≤ Corr_{1/3}(f) ≤ 144 * biCorr_{1/3}(f)`. -/
theorem lemma_5_1_dist_free {n : ℕ} {A : Type*} [Fintype A] [Nonempty A] (f : PartialFun n A) :
    biCorrComplexity (1 / 3 : ℝ) f ≤ corrComplexity (1 / 3 : ℝ) f ∧
      corrComplexity (1 / 3 : ℝ) f ≤ 144 * biCorrComplexity (1 / 3 : ℝ) f := by
  constructor
  · rw [biCorrComplexity_le_iff (by norm_num)]
    intro P
    exact (biCorrComplexityAt_le_corrComplexityAt (by norm_num) P).trans
      ((corrComplexity_le_iff (by norm_num) _).mp le_rfl P)
  · rw [corrComplexity_le_iff (by norm_num)]
    intro P
    exact (corrComplexityAt_le_mul_biCorrComplexityAt P).trans
      (Nat.mul_le_mul_left 144 ((biCorrComplexity_le_iff (by norm_num) _).mp le_rfl P))

/-! ## Claim 5.2: `biCorr_ε(f, P) ≤ Sel_ε(f, (P.d0 + P.d1)/2)` -/

/-- Marginal of `pairProd dA dB k` along a fixed selector `z : Fin k → Bool`. -/
private theorem map_select_pairProd {n k : ℕ} {A : Type*} [Fintype A]
    (dA dB : PMF (Fin n → A)) (z : Fin k → Bool) :
    (pairProd dA dB k).map (fun (x : Fin k × Bool × Fin n → A) (p : Fin k × Fin n) =>
      x (p.1, z p.1, p.2)) =
      (Cslib.Probability.PMF.pi fun j : Fin k => if z j then dB else dA).map Function.uncurry := by
  classical
  let proj : (Fin k × Bool × Fin n → A) → (Fin k × Fin n → A) := fun x p => x (p.1, z p.1, p.2)
  let e : (Fin k × Bool × Fin n → A) ≃ (Fin k × Fin n → A) × (Fin k × Fin n → A) :=
    { toFun := fun x => (fun p => x (p.1, z p.1, p.2), fun p => x (p.1, !z p.1, p.2))
      invFun := fun p q => if q.2.1 = z q.1 then p.1 (q.1, q.2.2) else p.2 (q.1, q.2.2)
      left_inv := fun x => by
        funext ⟨j, b, i⟩
        by_cases h : b = z j
        · subst h; simp
        · have hb : b = !z j := by cases hz : z j <;> cases b <;> simp_all
          subst hb; simp [h]
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext ?_ ?_
        · funext ⟨j, i⟩; simp
        · funext ⟨j, i⟩; simp }
  ext w
  rw [PMF.map_apply, tsum_fintype, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hproj : ∀ a b, proj (e.symm (a, b)) = a := fun a b => congrArg Prod.fst (e.right_inv (a, b))
  have hterm : ∀ a b,
      (if w = proj (e.symm (a, b)) then pairProd dA dB k (e.symm (a, b)) else 0) =
      if w = a then
        (∏ j : Fin k, (if z j then dB else dA) (fun i => a (j, i))) *
        (∏ j : Fin k, (if z j then dA else dB) (fun i => b (j, i)))
      else 0 := by
    intro a b
    rw [hproj]
    split_ifs with hwa
    · rw [pairProd_apply, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fintype.prod_bool]
      cases hz : z j <;> simp [e, hz, mul_comm]
    · rfl
  trans (∑ a : Fin k × Fin n → A, ∑ b : Fin k × Fin n → A,
      if w = a then
        (∏ j : Fin k, (if z j then dB else dA) (fun i => a (j, i))) *
        (∏ j : Fin k, (if z j then dA else dB) (fun i => b (j, i)))
      else 0)
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by convert hterm a b
  rw [Finset.sum_eq_single w]
  · simp only [↓reduceIte, ← Finset.mul_sum]
    have hsum1 : ∑ b : Fin k × Fin n → A,
        ∏ j : Fin k, (if z j then dA else dB) (fun i => b (j, i)) = 1 := by
      let eB : (Fin k → Fin n → A) ≃ (Fin k × Fin n → A) := Equiv.curry _ _ _ |>.symm
      have hrew : ∀ y : Fin k → Fin n → A,
          (∏ j : Fin k, (if z j then dA else dB) (fun i => eB y (j, i))) =
          ∏ j : Fin k, (if z j then dA else dB) (y j) := fun _ => rfl
      rw [← Equiv.sum_comp eB]
      simp_rw [hrew]
      rw [← Fintype.prod_sum]
      refine Finset.prod_eq_one fun j _ => ?_
      simpa [tsum_fintype] using (if z j then dA else dB).tsum_coe
    rw [hsum1, mul_one, PMF.map_apply]
    let w' : Fin k → Fin n → A := fun j i => w (j, i)
    rw [tsum_eq_single w']
    · simp only [Cslib.Probability.PMF.pi_apply]
      have hw : w = Function.uncurry w' := rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
    · intro y hy
      refine ite_eq_right fun h => hy ?_
      funext j i
      exact (congrFun h (j, i)).symm
  · intro a _ hne
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hne h.symm
  · intro h; exact absurd (Finset.mem_univ w) h

/-- **Claim 5.2**: For every balanced distribution pair `P : DistPair f` and every `ε ≥ 0`,
`biCorr_ε(f, P) ≤ Sel_ε(f, (P.d0 + P.d1) / 2)`. -/
theorem claim_5_2_biCorr_le_sel {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {ε : ℝ} (hε : 0 ≤ ε) (P : DistPair f) :
    biCorrComplexityAt ε P ≤ selComplexityAt ε f (mix P.d0 P.d1) := by
  classical
  have hmix_supp : ∀ x ∈ (mix P.d0 P.d1).support, (f x).isSome := by
    intro x hx
    rcases (mem_support_mix_iff P.d0 P.d1 x).mp hx with h0 | h1
    · simp [P.supp_d0 x h0]
    · simp [P.supp_d1 x h1]
  obtain ⟨k, hk, t, hd, herr⟩ := (selComplexityAt_le_iff hmix_supp hε _).mp le_rfl
  -- For each `z : Fin k → Bool`, build the `k`-bi-correlated tree `t_z`.
  let tZ (z : Fin k → Bool) : AlphabetDecisionTree (Fin k × Bool × Fin n) A Bool :=
    (t.mapQueries fun p : Fin k × Fin n => (p.1, z p.1, p.2)).map fun out =>
      !(z out.1 == out.2)
  -- Express `acceptProb (tZ z) (pairProd P.d0 P.d1 k)` and `1 - acceptProb (tZ z) (pairProd P.d1
  -- P.d0 k)`
  -- as selection errors under the `z`-selected product distribution.
  have hacc0 (z : Fin k → Bool) :
      acceptProb (tZ z) (pairProd P.d0 P.d1 k) =
        ∑ w : Fin k × Fin n → A,
          (∏ j : Fin k, ((if z j then P.d1 else P.d0) (fun i => w (j, i))).toReal) *
            if f (fun i => w ((t.eval w).1, i)) = some (t.eval w).2 then 0 else 1 := by
    let proj : (Fin k × Bool × Fin n → A) → (Fin k × Fin n → A) := fun x p => x (p.1, z p.1, p.2)
    have hmap := map_select_pairProd P.d0 P.d1 z
    have hLHS : acceptProb (tZ z) (pairProd P.d0 P.d1 k) =
        ∑ w : Fin k × Fin n → A, (((pairProd P.d0 P.d1 k).map proj) w).toReal *
          if !(z (t.eval w).1 == (t.eval w).2) = true then 1 else 0 := by
      rw [acceptProb_eq_toOuterMeasure]
      have hset : {x : Fin k × Bool × Fin n → A | (tZ z).eval x = true} =
          proj ⁻¹' {w : Fin k × Fin n → A | !(z (t.eval w).1 == (t.eval w).2) = true} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, tZ, AlphabetDecisionTree.eval_map,
          AlphabetDecisionTree.eval_mapQueries, proj]
        rfl
      rw [hset, ← PMF.toOuterMeasure_map_apply, toOuterMeasure_toReal_eq_sum_mul]
    rw [hLHS, hmap]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hprob : (((Cslib.Probability.PMF.pi fun j : Fin k => if z j then P.d1 else P.d0).map
          Function.uncurry) w).toReal =
        ∏ j : Fin k, ((if z j then P.d1 else P.d0) (fun i => w (j, i))).toReal := by
      rw [PMF.map_apply]
      let w' : Fin k → Fin n → A := fun j i => w (j, i)
      rw [tsum_eq_single w']
      · have hw : w = Function.uncurry w' := rfl
        rw [ite_eq_left_of_eq_true _ _ (eq_true hw), Cslib.Probability.PMF.pi_apply,
          ENNReal.toReal_prod]
      · intro y hy
        refine ite_eq_right fun h => hy ?_
        funext j i
        exact (congrFun h (j, i)).symm
    rw [hprob]
    by_cases hp : ∏ j : Fin k, ((if z j then P.d1 else P.d0) (fun i => w (j, i))).toReal = 0
    · simp [hp]
    · have hne : ((if z (t.eval w).1 then P.d1 else P.d0) (fun i => w ((t.eval w).1, i))).toReal ≠
      0 :=
        Finset.prod_ne_zero_iff.mp hp (t.eval w).1 (Finset.mem_univ _)
      have hsupp : (fun i => w ((t.eval w).1,
        i)) ∈ (if z (t.eval w).1 then P.d1 else P.d0).support := by
        rw [PMF.mem_support_iff]
        intro h0; exact hne (by simp [h0])
      have hfval : f (fun i => w ((t.eval w).1, i)) = some (z (t.eval w).1) := by
        cases hz : z (t.eval w).1
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hsupp
          exact P.supp_d0 _ hsupp
        · simp only [hz, ↓reduceIte] at hsupp
          exact P.supp_d1 _ hsupp
      rw [hfval]
      cases z (t.eval w).1 <;> cases (t.eval w).2 <;> simp
  have hrej1 (z : Fin k → Bool) :
      1 - acceptProb (tZ z) (pairProd P.d1 P.d0 k) =
        ∑ w : Fin k × Fin n → A,
          (∏ j : Fin k, ((if z j then P.d0 else P.d1) (fun i => w (j, i))).toReal) *
            if f (fun i => w ((t.eval w).1, i)) = some (t.eval w).2 then 0 else 1 := by
    let proj : (Fin k × Bool × Fin n → A) → (Fin k × Fin n → A) := fun x p => x (p.1, z p.1, p.2)
    have hmap := map_select_pairProd P.d1 P.d0 z
    have hLHS : 1 - acceptProb (tZ z) (pairProd P.d1 P.d0 k) =
        ∑ w : Fin k × Fin n → A, (((pairProd P.d1 P.d0 k).map proj) w).toReal *
          if !(z (t.eval w).1 == (t.eval w).2) = false then 1 else 0 := by
      rw [← rejectProb_eq_one_sub]
      have hrej_om : (∑ x : Fin k × Bool × Fin n → A, (pairProd P.d1 P.d0 k x).toReal *
          if (tZ z).eval x = false then 1 else 0) =
          ((pairProd P.d1 P.d0 k).toOuterMeasure {x | (tZ z).eval x = false}).toReal := by
        rw [toOuterMeasure_toReal_eq_sum_mul]
      rw [hrej_om]
      have hset : {x : Fin k × Bool × Fin n → A | (tZ z).eval x = false} =
          proj ⁻¹' {w : Fin k × Fin n → A | !(z (t.eval w).1 == (t.eval w).2) = false} := by
        ext x
        change ((tZ z).eval x = false) ↔
          (!(z (t.eval (proj x)).1 == (t.eval (proj x)).2) = false)
        simp only [tZ, AlphabetDecisionTree.eval_map, AlphabetDecisionTree.eval_mapQueries]
        have hcomp : (x ∘ fun p : Fin k × Fin n => (p.1, z p.1, p.2)) = proj x := rfl
        rw [hcomp]
        cases z (t.eval (proj x)).1 <;> cases (t.eval (proj x)).2 <;> simp
      rw [hset, ← PMF.toOuterMeasure_map_apply, toOuterMeasure_toReal_eq_sum_mul]
    rw [hLHS, hmap]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hprob : (((Cslib.Probability.PMF.pi fun j : Fin k => if z j then P.d0 else P.d1).map
          Function.uncurry) w).toReal =
        ∏ j : Fin k, ((if z j then P.d0 else P.d1) (fun i => w (j, i))).toReal := by
      rw [PMF.map_apply]
      let w' : Fin k → Fin n → A := fun j i => w (j, i)
      rw [tsum_eq_single w']
      · have hw : w = Function.uncurry w' := rfl
        rw [ite_eq_left_of_eq_true _ _ (eq_true hw), Cslib.Probability.PMF.pi_apply,
          ENNReal.toReal_prod]
      · intro y hy
        refine ite_eq_right fun h => hy ?_
        funext j i
        exact (congrFun h (j, i)).symm
    rw [hprob]
    by_cases hp : ∏ j : Fin k, ((if z j then P.d0 else P.d1) (fun i => w (j, i))).toReal = 0
    · simp [hp]
    · have hne : ((if z (t.eval w).1 then P.d0 else P.d1) (fun i => w ((t.eval w).1, i))).toReal ≠
      0 :=
        Finset.prod_ne_zero_iff.mp hp (t.eval w).1 (Finset.mem_univ _)
      have hsupp : (fun i => w ((t.eval w).1,
        i)) ∈ (if z (t.eval w).1 then P.d0 else P.d1).support := by
        rw [PMF.mem_support_iff]
        intro h0; exact hne (by simp [h0])
      have hfval : f (fun i => w ((t.eval w).1, i)) = some (!z (t.eval w).1) := by
        cases hz : z (t.eval w).1
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hsupp
          exact P.supp_d1 _ hsupp
        · simp only [hz, ↓reduceIte] at hsupp
          exact P.supp_d0 _ hsupp
      rw [hfval]
      cases z (t.eval w).1 <;> cases (t.eval w).2 <;> simp
  -- Average over all `2^k` vectors `z : Fin k → Bool`.
  have hsum_z (dA dB : PMF (Fin n → A)) (w : Fin k × Fin n → A) :
      (∑ z : Fin k → Bool, ∏ j : Fin k, ((if z j then dB else dA) (fun i => w (j, i))).toReal) =
        (2 : ℝ) ^ k * (sampleProd (mix dA dB) k w).toReal := by
    have hps := Fintype.prod_sum
      (fun (j : Fin k) (b : Bool) => ((if b then dB else dA) (fun i => w (j, i))).toReal)
    have h2k : (2 : ℝ) ^ k = ∏ _j : Fin k, (2 : ℝ) := by simp
    rw [← hps, sampleProd_apply_toReal, h2k, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool, mix_apply_toReal]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  have hmix_symm : mix P.d1 P.d0 = mix P.d0 P.d1 := mix_comm P.d1 P.d0
  have havg_err :
      ∑ z : Fin k → Bool, distinguishError (tZ z) (pairProd P.d0 P.d1 k) (pairProd P.d1 P.d0 k) =
        (2 : ℝ) ^ k * selectionError f t (mix P.d0 P.d1) := by
    have hswap (dA dB : PMF (Fin n → A)) :
        (∑ z : Fin k → Bool, ∑ w : Fin k × Fin n → A,
          (∏ j : Fin k, ((if z j then dB else dA) (fun i => w (j, i))).toReal) *
            if f (fun i => w ((t.eval w).1, i)) = some (t.eval w).2 then 0 else 1) =
        (2 : ℝ) ^ k * selectionError f t (mix dA dB) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hsum_z]
      rw [selectionError_eq]
      simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [distinguishError_eq, hacc0, hrej1]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hswap P.d0 P.d1, hswap P.d1 P.d0, hmix_symm]
    ring
  have hex_z : ∃ z : Fin k → Bool,
      distinguishError (tZ z) (pairProd P.d0 P.d1 k) (pairProd P.d1 P.d0 k) ≤ ε := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ _z : Fin k → Bool, ε <
        ∑ z : Fin k → Bool,
          distinguishError (tZ z) (pairProd P.d0 P.d1 k) (pairProd P.d1 P.d0 k) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ => hnone z
    have hcard : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by simp
    simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hlt
    rw [havg_err] at hlt
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    nlinarith
  obtain ⟨z0, hz0⟩ := hex_z
  refine (biCorrComplexityAt_le_iff hε P _).mpr ⟨k, hk, tZ z0, ?_, hz0⟩
  simpa [tZ] using hd

/-! ## Theorem 1.3 (Item 1) and Corollary 1.4 -/

/-- **Theorem 1.3 (Item 1)**: For every partial function `f` and balanced distribution pair `P`,
`Corr_{1/3}(f, P) ≤ 144 * Sel_{1/3}(f, mix P.d0 P.d1)`. -/
theorem theorem_1_3_item1 {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} (P : DistPair f) :
    corrComplexityAt (1 / 3 : ℝ) P ≤ 144 * selComplexityAt (1 / 3 : ℝ) f (mix P.d0 P.d1) :=
  (corrComplexityAt_le_mul_biCorrComplexityAt P).trans
    (Nat.mul_le_mul_left 144 (claim_5_2_biCorr_le_sel (by norm_num) P))

/-- **Corollary 1.4 (`Sel(f) = Θ(R(f))`)**: For every partial Boolean function `f`,
`Sel_{1/3}(f) ≤ R_{1/3}(f) ≤ (144 * corrToRandConst) * Sel_{1/3}(f)`. -/
theorem corollary_1_4_sel_eq_theta_randomized {n : ℕ} (f : PartialBoolFun n) :
    selComplexity (1 / 3 : ℝ) f ≤ partialRandomizedComplexity ((1 : ℝ≥0) / 3) f ∧
      partialRandomizedComplexity ((1 : ℝ≥0) / 3) f ≤
        (corrToRandConst * 144) * selComplexity (1 / 3 : ℝ) f := by
  have h13 : (((1 : ℝ≥0) / 3 : ℝ≥0) : ℝ) = 1 / 3 := by push_cast; norm_num
  constructor
  · simpa [h13] using selComplexity_le_partialRandomizedComplexity ((1 : ℝ≥0) / 3) f
  · have hcorr_le_sel : corrComplexity (1 / 3 : ℝ) f ≤ 144 * selComplexity (1 / 3 : ℝ) f := by
      rw [corrComplexity_le_iff (by norm_num)]
      intro P
      have hmix_supp : ∀ x ∈ (mix P.d0 P.d1).support, (f x).isSome := by
        intro x hx
        rcases (mem_support_mix_iff P.d0 P.d1 x).mp hx with h0 | h1
        · simp [P.supp_d0 x h0]
        · simp [P.supp_d1 x h1]
      exact (theorem_1_3_item1 P).trans
        (Nat.mul_le_mul_left 144 ((selComplexity_le_iff (by norm_num) _).mp le_rfl _ hmix_supp))
    calc partialRandomizedComplexity ((1 : ℝ≥0) / 3) f
        ≤ corrToRandConst * corrComplexity (1 / 3 : ℝ) f :=
          partialRandomizedComplexity_le_mul_corrComplexity f
      _ ≤ corrToRandConst * (144 * selComplexity (1 / 3 : ℝ) f) :=
          Nat.mul_le_mul_left corrToRandConst hcorr_le_sel
      _ = (corrToRandConst * 144) * selComplexity (1 / 3 : ℝ) f := by ring

/-- **Corollary 1.4 (Total Boolean functions)**: Stated directly with
`Cslib.QueryComplexity.randomizedComplexity`. -/
theorem corollary_1_4_total {n : ℕ} (f : Cslib.BooleanFunction n) :
    selComplexity (1 / 3 : ℝ) (ofTotal f) ≤
        Cslib.QueryComplexity.randomizedComplexity ((1 : ℝ≥0) / 3) f ∧
      Cslib.QueryComplexity.randomizedComplexity ((1 : ℝ≥0) / 3) f ≤
        (corrToRandConst * 144) * selComplexity (1 / 3 : ℝ) (ofTotal f) := by
  rw [← partialRandomizedComplexity_ofTotal_eq]
  exact corollary_1_4_sel_eq_theta_randomized (ofTotal f)

/-! ## Shaltiel Parity Distribution and Theorem 1.3 (Items 2 & 3) -/

end Papers.lipics_icalp_2020_9
