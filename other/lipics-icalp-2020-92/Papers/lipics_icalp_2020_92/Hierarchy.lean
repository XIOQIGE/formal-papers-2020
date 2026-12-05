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

public import Papers.lipics_icalp_2020_92.Monotone
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Computability.DecisionTree.NormalForm
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hierarchy Equivalences: Lemmas 8, 11, and 19

Proves the three structural equivalences of `lipics-icalp-2020-92`:

* **Lemma 8**: Constant-factor equivalence of the `Δ_q` and `⊕_q` definitions of `NP(q)^cc`,
  `NP(q)^dt`, `RP(q)^cc`, and `RP(q)^dt`.
* **Lemma 11**: Beigel's mind-change equivalence `P_‖^{C[q]} = Θ(P^{C(q)[1]})` for
  `C ∈ {NP, RP}` in both communication and query complexity.
* **Lemma 19**: Equivalence `DL(q)^cc = Θ(NP(q)^cc)` and `DL(q)^dt = Θ(NP(q)^dt)` for
  `q`-alternating rectangle and conjunction decision lists.
-/

public section

namespace Papers.lipics_icalp_2020_92

open Cslib Cslib.Communication Cslib.Logic.PL Cslib.Probability
open scoped ENNReal

/-! ### Lemma 8: Constant-factor equivalence of `Δ_q` and `⊕_q` (§2.1) -/

/-- Suffix-OR transformation `v ↦ (⋁_{j ≥ i} v_j)_i`: turns `Δ_q` into `⊕_q`. -/
private def suffixOr {q : ℕ} (i : Fin q) (v : Fin q → Bool) : Bool :=
  decide (∃ j : Fin q, i ≤ j ∧ v j = true)

private theorem isMonotone_suffixOr {q : ℕ} (i : Fin q) : IsMonotoneBool (suffixOr i) := by
  intro u v hle hu
  simp only [suffixOr, decide_eq_true_eq] at hu ⊢
  obtain ⟨j, hij, huj⟩ := hu
  exact ⟨j, hij, hle j huj⟩

private theorem suffixOr_zero {q : ℕ} (i : Fin q) : suffixOr i (fun _ => false) = false := by
  simp [suffixOr]

private theorem parityVec_suffixOr {q : ℕ} (v : Fin q → Bool) :
    parityVec q (fun i => suffixOr i v) = delta q v := by
  rw [← delta_eq_parityVec_of_antitone]
  · rw [delta_eq_odd_maxIndex, delta_eq_odd_maxIndex]
    congr 1
    have hsup : (Finset.univ.filter fun i : Fin q => suffixOr i v = true).sup
          (fun i => (i : ℕ) + 1) =
        (Finset.univ.filter fun i : Fin q => v i = true).sup (fun i => (i : ℕ) + 1) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, suffixOr, decide_eq_true_eq] at hi
        obtain ⟨j, hij, hvj⟩ := hi
        have hle : (i : ℕ) + 1 ≤ (j : ℕ) + 1 := Nat.add_le_add_right hij 1
        exact hle.trans (Finset.le_sup (f := fun k : Fin q => (k : ℕ) + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩))
      · refine Finset.sup_le fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.le_sup (f := fun k : Fin q => (k : ℕ) + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp only [suffixOr, decide_eq_true_eq]; exact ⟨i, le_rfl, hi⟩⟩)
    rw [hsup]
  · intro i j hij hj
    simp only [suffixOr, decide_eq_true_eq] at hj ⊢
    obtain ⟨k, hjk, hvk⟩ := hj
    exact ⟨k, hij.trans hjk, hvk⟩

/-- Threshold transformation `v ↦ (|v| ≥ i + 1)_i`: turns `⊕_q` into `Δ_q`. -/
private def weightGe {q : ℕ} (i : Fin q) (v : Fin q → Bool) : Bool :=
  decide ((i : ℕ) + 1 ≤ hammingWeight v)

private theorem isMonotone_weightGe {q : ℕ} (i : Fin q) : IsMonotoneBool (weightGe i) := by
  intro u v hle hu
  simp only [weightGe, decide_eq_true_eq] at hu ⊢
  have hw : hammingWeight u ≤ hammingWeight v := by
    refine Finset.card_le_card fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hle j hj
  omega

private theorem weightGe_zero {q : ℕ} (i : Fin q) : weightGe i (fun _ => false) = false := by
  simp [weightGe, hammingWeight_eq_card_filter]

private theorem delta_weightGe {q : ℕ} (v : Fin q → Bool) :
    delta q (fun i => weightGe i v) = parityVec q v := by
  rw [delta_eq_parityVec_of_antitone]
  · simp only [parityVec_eq_decide_odd]
    congr 2
    have hcard : (Finset.univ.filter fun i : Fin q => weightGe i v = true).card =
        hammingWeight v := by
      have hw : hammingWeight v ≤ q := hammingWeight_le v
      have hbij : (Finset.univ.filter fun i : Fin q => weightGe i v = true).card =
          (Finset.range (hammingWeight v)).card := by
        refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, weightGe,
            decide_eq_true_eq] at hi
          simp only [Finset.mem_range]; omega
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          simp only [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, weightGe, decide_eq_true_eq]
          omega
      simpa using hbij
    exact hcard
  · intro i j hij hj
    simp only [weightGe, decide_eq_true_eq] at hj ⊢
    omega

/-- **Lemma 8 (`NP^cc`)**: `Δ_q` and `⊕_q` complexities of `NP(q)^cc` agree up to a
`q`-dependent constant factor. -/
theorem lemma8_npCc (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) :
    npqCcParityComplexity q F ≤ (max 1 (q * (q + 2)) : ℕ) * npqCcComplexity q F ∧
      npqCcComplexity q F ≤ (max 1 (q * (q + 2)) : ℕ) * npqCcParityComplexity q F := by
  constructor
  · refine le_natCast_mul_npqCcComplexity (by omega) fun P hP => ?_
    let P' : NPqCc q X Y := fun i => monotoneNPcc (suffixOr i) P
    have hcomp : NPqCc.ComputesParity P' F := by
      intro x y b hF
      have heval : NPqCc.evalParity P' x y = NPqCc.eval P x y := by
        simp only [NPqCc.evalParity_eq_parityVec, NPqCc.eval_eq_delta, P']
        simp_rw [eval_monotoneNPcc (isMonotone_suffixOr _) P x y]
        exact parityVec_suffixOr _
      rw [heval]
      exact hP x y b hF
    refine (npqCcParityComplexity_le_of_computes hcomp).trans ?_
    have hcost : NPqCc.cost P' ≤ q * (q + 2) * NPqCc.cost P := by
      calc ∑ i : Fin q, NPcc.cost (monotoneNPcc (suffixOr i) P)
          ≤ ∑ _i : Fin q, (q + 2) * NPqCc.cost P :=
            Finset.sum_le_sum fun i _ => cost_monotoneNPcc_le (suffixOr_zero i) P
        _ = q * ((q + 2) * NPqCc.cost P) := by simp
        _ = q * (q + 2) * NPqCc.cost P := by ring
    exact_mod_cast hcost.trans (Nat.mul_le_mul_right _ (le_max_right 1 _))
  · refine le_natCast_mul_npqCcParityComplexity (by omega) fun P hP => ?_
    let P' : NPqCc q X Y := fun i => monotoneNPcc (weightGe i) P
    have hcomp : NPqCc.Computes P' F := by
      intro x y b hF
      have heval : NPqCc.eval P' x y = NPqCc.evalParity P x y := by
        simp only [NPqCc.eval_eq_delta, NPqCc.evalParity_eq_parityVec, P']
        simp_rw [eval_monotoneNPcc (isMonotone_weightGe _) P x y]
        exact delta_weightGe _
      rw [heval]
      exact hP x y b hF
    refine (npqCcComplexity_le_of_computes hcomp).trans ?_
    have hcost : NPqCc.cost P' ≤ q * (q + 2) * NPqCc.cost P := by
      calc ∑ i : Fin q, NPcc.cost (monotoneNPcc (weightGe i) P)
          ≤ ∑ _i : Fin q, (q + 2) * NPqCc.cost P :=
            Finset.sum_le_sum fun i _ => cost_monotoneNPcc_le (weightGe_zero i) P
        _ = q * ((q + 2) * NPqCc.cost P) := by simp
        _ = q * (q + 2) * NPqCc.cost P := by ring
    exact_mod_cast hcost.trans (Nat.mul_le_mul_right _ (le_max_right 1 _))

/-- **Lemma 8 (`NP^dt`)**: `Δ_q` and `⊕_q` complexities of `NP(q)^dt` agree up to a factor `q`. -/
theorem lemma8_npDt (q : ℕ) {ι : Type*} (f : PartialQueryFun ι) :
    npqDtParityComplexity q f ≤ (max 1 q : ℕ) * npqDtComplexity q f ∧
      npqDtComplexity q f ≤ (max 1 q : ℕ) * npqDtParityComplexity q f := by
  constructor
  · refine le_natCast_mul_npqDtComplexity (by omega) fun T hT => ?_
    let T' : NPqDt q ι := fun i => monotoneDNF (suffixOr i) T
    have hcomp : NPqDt.ComputesParity T' f := by
      intro z b hf
      have heval : NPqDt.evalParity T' z = NPqDt.eval T z := by
        simp only [NPqDt.evalParity_eq_parityVec, NPqDt.eval_eq_delta, T']
        simp_rw [eval_monotoneDNF (isMonotone_suffixOr _) T z]
        exact parityVec_suffixOr _
      rw [heval]
      exact hT z b hf
    refine (npqDtParityComplexity_le_of_computes hcomp).trans ?_
    have hcost : NPqDt.cost T' ≤ q * NPqDt.cost T := by
      calc ∑ i : Fin q, dnfWidth (monotoneDNF (suffixOr i) T)
          ≤ ∑ _i : Fin q, NPqDt.cost T :=
            Finset.sum_le_sum fun i _ => dnfWidth_monotoneDNF_le (suffixOr i) T
        _ = q * NPqDt.cost T := by simp
    exact_mod_cast hcost.trans (Nat.mul_le_mul_right _ (le_max_right 1 _))
  · refine le_natCast_mul_npqDtParityComplexity (by omega) fun T hT => ?_
    let T' : NPqDt q ι := fun i => monotoneDNF (weightGe i) T
    have hcomp : NPqDt.Computes T' f := by
      intro z b hf
      have heval : NPqDt.eval T' z = NPqDt.evalParity T z := by
        simp only [NPqDt.eval_eq_delta, NPqDt.evalParity_eq_parityVec, T']
        simp_rw [eval_monotoneDNF (isMonotone_weightGe _) T z]
        exact delta_weightGe _
      rw [heval]
      exact hT z b hf
    refine (npqDtComplexity_le_of_computes hcomp).trans ?_
    have hcost : NPqDt.cost T' ≤ q * NPqDt.cost T := by
      calc ∑ i : Fin q, dnfWidth (monotoneDNF (weightGe i) T)
          ≤ ∑ _i : Fin q, NPqDt.cost T :=
            Finset.sum_le_sum fun i _ => dnfWidth_monotoneDNF_le (weightGe i) T
        _ = q * NPqDt.cost T := by simp
    exact_mod_cast hcost.trans (Nat.mul_le_mul_right _ (le_max_right 1 _))

/-- **Lemma 8 (`RP^cc`)**: `Δ_q` and `⊕_q` complexities of `RP(q)^cc` agree up to a
`q`-dependent constant factor. -/
theorem lemma8_rpCc (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) :
    rpqCcParityComplexity q F ≤ (max 1 (q * max 1 q) : ℕ) * rpqCcComplexity q F ∧
      rpqCcComplexity q F ≤ (max 1 (q * max 1 q) : ℕ) * rpqCcParityComplexity q F := by
  constructor
  · refine le_natCast_mul_rpqCcComplexity (by omega) fun P hP => ?_
    let P' : RPqCc q X Y := fun i => monotoneRPcc (suffixOr i) P
    have hcomp : RPqCc.ComputesParity P' F := by
      intro x y b hF
      obtain ⟨v, hv, hvb⟩ := hP x y b hF
      exact ⟨fun i => suffixOr i v,
        fun i => validAt_monotoneRPcc (isMonotone_suffixOr i) P hv,
        (parityVec_suffixOr v).trans hvb⟩
    refine (rpqCcParityComplexity_le_of_computes hcomp).trans ?_
    rw [RPqCc.cost_eq_sum]
    calc ∑ i : Fin q, PublicCoin.depth (monotoneRPcc (suffixOr i) P)
        ≤ ∑ _i : Fin q, ((max 1 q : ℕ) : ℕ∞) * RPqCc.cost P :=
          Finset.sum_le_sum fun i _ => depth_monotoneRPcc_le (suffixOr i) P
      _ = ((q * max 1 q : ℕ) : ℕ∞) * RPqCc.cost P := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ((max 1 (q * max 1 q) : ℕ) : ℕ∞) * RPqCc.cost P :=
          mul_le_mul_left (by exact_mod_cast le_max_right 1 _) _
  · refine le_natCast_mul_rpqCcParityComplexity (by omega) fun P hP => ?_
    let P' : RPqCc q X Y := fun i => monotoneRPcc (weightGe i) P
    have hcomp : RPqCc.Computes P' F := by
      intro x y b hF
      obtain ⟨v, hv, hvb⟩ := hP x y b hF
      exact ⟨fun i => weightGe i v,
        fun i => validAt_monotoneRPcc (isMonotone_weightGe i) P hv,
        (delta_weightGe v).trans hvb⟩
    refine (rpqCcComplexity_le_of_computes hcomp).trans ?_
    rw [RPqCc.cost_eq_sum]
    calc ∑ i : Fin q, PublicCoin.depth (monotoneRPcc (weightGe i) P)
        ≤ ∑ _i : Fin q, ((max 1 q : ℕ) : ℕ∞) * RPqCc.cost P :=
          Finset.sum_le_sum fun i _ => depth_monotoneRPcc_le (weightGe i) P
      _ = ((q * max 1 q : ℕ) : ℕ∞) * RPqCc.cost P := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ((max 1 (q * max 1 q) : ℕ) : ℕ∞) * RPqCc.cost P :=
          mul_le_mul_left (by exact_mod_cast le_max_right 1 _) _

/-- **Lemma 8 (`RP^dt`)**: `Δ_q` and `⊕_q` complexities of `RP(q)^dt` agree up to a
`q`-dependent constant factor. -/
theorem lemma8_rpDt (q : ℕ) {ι : Type*} (f : PartialQueryFun ι) :
    rpqDtParityComplexity q f ≤ (max 1 (q * max 1 q) : ℕ) * rpqDtComplexity q f ∧
      rpqDtComplexity q f ≤ (max 1 (q * max 1 q) : ℕ) * rpqDtParityComplexity q f := by
  constructor
  · refine le_natCast_mul_rpqDtComplexity (by omega) fun T hT => ?_
    let T' : RPqDt q ι := fun i => monotoneRPdt (suffixOr i) T
    have hcomp : RPqDt.ComputesParity T' f := by
      intro z b hf
      obtain ⟨v, hv, hvb⟩ := hT z b hf
      exact ⟨fun i => suffixOr i v,
        fun i => validAt_monotoneRPdt (isMonotone_suffixOr i) T hv,
        (parityVec_suffixOr v).trans hvb⟩
    refine (rpqDtParityComplexity_le_of_computes hcomp).trans ?_
    rw [RPqDt.cost_eq_sum]
    calc ∑ i : Fin q, RPdt.cost (monotoneRPdt (suffixOr i) T)
        ≤ ∑ _i : Fin q, ((max 1 q : ℕ) : ℕ∞) * RPqDt.cost T :=
          Finset.sum_le_sum fun i _ => cost_monotoneRPdt_le (suffixOr i) T
      _ = ((q * max 1 q : ℕ) : ℕ∞) * RPqDt.cost T := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ((max 1 (q * max 1 q) : ℕ) : ℕ∞) * RPqDt.cost T :=
          mul_le_mul_left (by exact_mod_cast le_max_right 1 _) _
  · refine le_natCast_mul_rpqDtParityComplexity (by omega) fun T hT => ?_
    let T' : RPqDt q ι := fun i => monotoneRPdt (weightGe i) T
    have hcomp : RPqDt.Computes T' f := by
      intro z b hf
      obtain ⟨v, hv, hvb⟩ := hT z b hf
      exact ⟨fun i => weightGe i v,
        fun i => validAt_monotoneRPdt (isMonotone_weightGe i) T hv,
        (delta_weightGe v).trans hvb⟩
    refine (rpqDtComplexity_le_of_computes hcomp).trans ?_
    rw [RPqDt.cost_eq_sum]
    calc ∑ i : Fin q, RPdt.cost (monotoneRPdt (weightGe i) T)
        ≤ ∑ _i : Fin q, ((max 1 q : ℕ) : ℕ∞) * RPqDt.cost T :=
          Finset.sum_le_sum fun i _ => cost_monotoneRPdt_le (weightGe i) T
      _ = ((q * max 1 q : ℕ) : ℕ∞) * RPqDt.cost T := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ((max 1 (q * max 1 q) : ℕ) : ℕ∞) * RPqDt.cost T :=
          mul_le_mul_left (by exact_mod_cast le_max_right 1 _) _

/-! ### Lemma 11: Mind-change equivalence `P_‖^{C[q]} = Θ(P^{C(q)[1]})` (§2.2) -/

/-- Monotone threshold predicate `i + 1 ≤ mindChange out v` for Beigel's mind-change reduction. -/
private def mcGe {q : ℕ} (out : (Fin q → Bool) → Bool) (i : Fin q) (v : Fin q → Bool) : Bool :=
  decide ((i : ℕ) + 1 ≤ mindChange out v)

private theorem isMonotone_mcGe {q : ℕ} (out : (Fin q → Bool) → Bool) (i : Fin q) :
    IsMonotoneBool (mcGe out i) := by
  intro u v hle hu
  simp only [mcGe, decide_eq_true_eq] at hu ⊢
  exact hu.trans (mindChange_mono out hle)

private theorem mcGe_zero {q : ℕ} (out : (Fin q → Bool) → Bool) (i : Fin q) :
    mcGe out i (fun _ => false) = false := by
  simp [mcGe, mindChange_zero]

private theorem xor_delta_mcGe {q : ℕ} (out : (Fin q → Bool) → Bool) (v : Fin q → Bool) :
    xor (out fun _ => false) (delta q (fun i => mcGe out i v)) = out v := by
  rw [delta_eq_parityVec_of_antitone]
  · have hcard : (Finset.univ.filter fun i : Fin q => mcGe out i v = true).card =
        mindChange out v := by
      have hle : mindChange out v ≤ q := mindChange_le out v
      have hbij : (Finset.univ.filter fun i : Fin q => mcGe out i v = true).card =
          (Finset.range (mindChange out v)).card := by
        refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mcGe, decide_eq_true_eq] at hi
          simp only [Finset.mem_range]; omega
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          simp only [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mcGe, decide_eq_true_eq]
          omega
      simpa using hbij
    simp only [parityVec_eq_decide_odd, hcard]
    exact (out_eq_xor_mindChange out v).symm
  · intro i j hij hj
    simp only [mcGe, decide_eq_true_eq] at hj ⊢
    omega

/-- **Lemma 11 (`NP^cc`)**: `P_‖^{NP[q]cc}(F) = Θ(P^{NP(q)[1]cc}(F))`. -/
theorem lemma11_npCc (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) :
    pParNpCcComplexity q F ≤ pOneNpqCcComplexity q F ∧
      pOneNpqCcComplexity q F ≤ (max 1 (q * (q + 2)) : ℕ) * pParNpCcComplexity q F := by
  constructor
  · refine le_pOneNpqCcComplexity_iff.mpr fun P hP => ?_
    let P' : PParNPcc q X Y :=
      P.map fun l => ⟨fun v => xor l.negate (delta q v), l.query⟩
    have hcomp : PParNPcc.Computes P' F := by
      intro x y b hF
      simpa [PParNPcc.eval_eq_run, P', POneNPqCc.eval_eq_xor, NPqCc.eval_eq_delta] using
        hP x y b hF
    refine (pParNpCcComplexity_le_of_computes hcomp).trans ?_
    simp [PParNPcc.cost_eq_add_iSup, POneNPqCc.cost_eq_add_iSup, P']
  · refine le_natCast_mul_pParNpCcComplexity (by omega) fun P hP => ?_
    let P' : POneNPqCc q X Y :=
      P.map fun l => ⟨l.out fun _ => false, fun i => monotoneNPcc (mcGe l.out i) l.queries⟩
    have hcomp : POneNPqCc.Computes P' F := by
      intro x y b hF
      have heval : POneNPqCc.eval P' x y = PParNPcc.eval P x y := by
        simp only [POneNPqCc.eval_eq_xor, PParNPcc.eval_eq_run, P', Protocol.run_map,
          NPqCc.eval_eq_delta]
        simp_rw [eval_monotoneNPcc (isMonotone_mcGe _ _) _ x y]
        exact xor_delta_mcGe _ _
      rw [heval]
      exact hP x y b hF
    refine (pOneNpqCcComplexity_le_of_computes hcomp).trans ?_
    set c : ℕ := max 1 (q * (q + 2))
    have hc1 : 1 ≤ c := le_max_left _ _
    have hcq : q * (q + 2) ≤ c := le_max_right _ _
    have hsup : (⨆ x : X, ⨆ y : Y, (NPqCc.cost (Protocol.run P' x y).query : ℕ∞)) ≤
        (c : ℕ∞) * (⨆ x : X, ⨆ y : Y, (NPqCc.cost (Protocol.run P x y).queries : ℕ∞)) := by
      refine iSup_le fun x => iSup_le fun y => ?_
      have hleaf : NPqCc.cost (Protocol.run P' x y).query ≤
          c * NPqCc.cost (Protocol.run P x y).queries := by
        simp only [P', Protocol.run_map, NPqCc.cost_eq_sum]
        calc ∑ i : Fin q, NPcc.cost (monotoneNPcc (mcGe (Protocol.run P x y).out i)
              (Protocol.run P x y).queries)
            ≤ ∑ _i : Fin q, (q + 2) * NPqCc.cost (Protocol.run P x y).queries :=
              Finset.sum_le_sum fun i _ => cost_monotoneNPcc_le (mcGe_zero _ i) _
          _ = q * (q + 2) * NPqCc.cost (Protocol.run P x y).queries := by
              simp [Finset.sum_const, mul_assoc]
          _ ≤ c * NPqCc.cost (Protocol.run P x y).queries := Nat.mul_le_mul_right _ hcq
      calc (NPqCc.cost (Protocol.run P' x y).query : ℕ∞)
          ≤ (c : ℕ∞) * (NPqCc.cost (Protocol.run P x y).queries : ℕ∞) := by exact_mod_cast hleaf
        _ ≤ (c : ℕ∞) * (⨆ x' : X, ⨆ y' : Y, (NPqCc.cost (Protocol.run P x' y').queries : ℕ∞)) :=
            mul_le_mul_right
              (le_iSup_of_le x (le_iSup (fun y' : Y =>
                (NPqCc.cost (Protocol.run P x y').queries : ℕ∞)) y)) _
    have hdepth : (P'.depth : ℕ∞) ≤ (c : ℕ∞) * (P.depth : ℕ∞) := by
      simp only [P', Protocol.depth_map]
      exact_mod_cast Nat.le_mul_of_pos_left P.depth (by omega : 0 < c)
    calc POneNPqCc.cost P'
        ≤ (c : ℕ∞) * (P.depth : ℕ∞) +
            (c : ℕ∞) * (⨆ x : X, ⨆ y : Y, (NPqCc.cost (Protocol.run P x y).queries : ℕ∞)) :=
          add_le_add hdepth hsup
      _ = (c : ℕ∞) * PParNPcc.cost P := by rw [← mul_add]; rfl

/-- **Lemma 11 (`RP^cc`)**: `P_‖^{RP[q]cc}(F) = Θ(P^{RP(q)[1]cc}(F))`. -/
theorem lemma11_rpCc (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) :
    pParRpCcComplexity q F ≤ pOneRpqCcComplexity q F ∧
      pOneRpqCcComplexity q F ≤ (max 1 (q * max 1 q) : ℕ) * pParRpCcComplexity q F := by
  constructor
  · refine le_pOneRpqCcComplexity_iff.mpr fun P hP => ?_
    let P' : PParRPcc q X Y :=
      P.map fun l => ⟨fun v => xor l.negate (delta q v), l.query⟩
    have hcomp : PParRPcc.Computes P' F := by
      intro x y b hF
      simpa [P'] using hP x y b hF
    refine (pParRpCcComplexity_le_of_computes hcomp).trans ?_
    simp [PParRPcc.cost_eq_add_iSup, POneRPqCc.cost_eq_add_iSup, P']
  · refine le_natCast_mul_pParRpCcComplexity (by omega) fun P hP => ?_
    let P' : POneRPqCc q X Y :=
      P.map fun l => ⟨l.out fun _ => false, fun i => monotoneRPcc (mcGe l.out i) l.queries⟩
    have hcomp : POneRPqCc.Computes P' F := by
      intro x y b hF
      obtain ⟨v, hv, hvb⟩ := hP x y b hF
      refine ⟨fun i => mcGe (Protocol.run P x y).out i v, ?_, ?_⟩
      · intro i
        simpa [P', Protocol.run_map] using
          validAt_monotoneRPcc (isMonotone_mcGe (Protocol.run P x y).out i) _ hv
      · simpa [P', Protocol.run_map, xor_delta_mcGe] using hvb
    refine (pOneRpqCcComplexity_le_of_computes hcomp).trans ?_
    set c : ℕ := max 1 (q * max 1 q)
    have hc1 : 1 ≤ c := le_max_left _ _
    have hcq : q * max 1 q ≤ c := le_max_right _ _
    have hsup : (⨆ x : X, ⨆ y : Y, RPqCc.cost (Protocol.run P' x y).query) ≤
        (c : ℕ∞) * (⨆ x : X, ⨆ y : Y, RPqCc.cost (Protocol.run P x y).queries) := by
      refine iSup_le fun x => iSup_le fun y => ?_
      have hleaf : RPqCc.cost (Protocol.run P' x y).query ≤
          (c : ℕ∞) * RPqCc.cost (Protocol.run P x y).queries := by
        simp only [P', Protocol.run_map, RPqCc.cost_eq_sum]
        calc ∑ i : Fin q, PublicCoin.depth (monotoneRPcc (mcGe (Protocol.run P x y).out i)
              (Protocol.run P x y).queries)
            ≤ ∑ _i : Fin q, ((max 1 q : ℕ) : ℕ∞) * RPqCc.cost (Protocol.run P x y).queries :=
              Finset.sum_le_sum fun i _ => depth_monotoneRPcc_le _ _
          _ = ((q * max 1 q : ℕ) : ℕ∞) * RPqCc.cost (Protocol.run P x y).queries := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          _ ≤ (c : ℕ∞) * RPqCc.cost (Protocol.run P x y).queries :=
              mul_le_mul_left (by exact_mod_cast hcq) _
      exact hleaf.trans (mul_le_mul_right
        (le_iSup_of_le x (le_iSup (fun y' : Y =>
          RPqCc.cost (Protocol.run P x y').queries) y)) _)
    have hdepth : (P'.depth : ℕ∞) ≤ (c : ℕ∞) * (P.depth : ℕ∞) := by
      simp only [P', Protocol.depth_map]
      exact_mod_cast Nat.le_mul_of_pos_left P.depth (by omega : 0 < c)
    calc POneRPqCc.cost P'
        ≤ (c : ℕ∞) * (P.depth : ℕ∞) +
            (c : ℕ∞) * (⨆ x : X, ⨆ y : Y, RPqCc.cost (Protocol.run P x y).queries) :=
          add_le_add hdepth hsup
      _ = (c : ℕ∞) * PParRPcc.cost P := by rw [← mul_add]; rfl

/-- **Lemma 11 (`NP^dt`)**: `P_‖^{NP[q]dt}(f) = Θ(P^{NP(q)[1]dt}(f))`. -/
theorem lemma11_npDt (q : ℕ) {ι : Type*} (f : PartialQueryFun ι) :
    pParNpDtComplexity q f ≤ pOneNpqDtComplexity q f ∧
      pOneNpqDtComplexity q f ≤ (max 1 q : ℕ) * pParNpDtComplexity q f := by
  constructor
  · refine le_pOneNpqDtComplexity_iff.mpr fun T hT => ?_
    let T' : PParNPdt q ι :=
      T.map fun l => ⟨fun v => xor l.negate (delta q v), l.query⟩
    have hcomp : PParNPdt.Computes T' f := by
      intro z b hf
      simpa [PParNPdt.eval_eq_eval, T', POneNPqDt.eval_eq_xor, NPqDt.eval_eq_delta] using
        hT z b hf
    refine (pParNpDtComplexity_le_of_computes hcomp).trans ?_
    simp [PParNPdt.cost_eq_add_iSup, POneNPqDt.cost_eq_add_iSup, T']
  · refine le_natCast_mul_pParNpDtComplexity (by omega) fun T hT => ?_
    let T' : POneNPqDt q ι :=
      T.map fun l => ⟨l.out fun _ => false, fun i => monotoneDNF (mcGe l.out i) l.queries⟩
    have hcomp : POneNPqDt.Computes T' f := by
      intro z b hf
      have heval : POneNPqDt.eval T' z = PParNPdt.eval T z := by
        simp only [POneNPqDt.eval_eq_xor, PParNPdt.eval_eq_eval, T', DecisionTree.eval_map,
          NPqDt.eval_eq_delta]
        simp_rw [eval_monotoneDNF (isMonotone_mcGe _ _) _ z]
        exact xor_delta_mcGe _ _
      rw [heval]
      exact hT z b hf
    refine (pOneNpqDtComplexity_le_of_computes hcomp).trans ?_
    set c : ℕ := max 1 q
    have hc1 : 1 ≤ c := le_max_left _ _
    have hcq : q ≤ c := le_max_right _ _
    have hsup : (⨆ z : ι → Bool, (NPqDt.cost (DecisionTree.eval T' z).query : ℕ∞)) ≤
        (c : ℕ∞) * (⨆ z : ι → Bool, (NPqDt.cost (DecisionTree.eval T z).queries : ℕ∞)) := by
      refine iSup_le fun z => ?_
      have hleaf : NPqDt.cost (DecisionTree.eval T' z).query ≤
          c * NPqDt.cost (DecisionTree.eval T z).queries := by
        simp only [T', DecisionTree.eval_map, NPqDt.cost_eq_sum]
        calc ∑ i : Fin q, dnfWidth (monotoneDNF (mcGe (DecisionTree.eval T z).out i)
              (DecisionTree.eval T z).queries)
            ≤ ∑ _i : Fin q, NPqDt.cost (DecisionTree.eval T z).queries :=
              Finset.sum_le_sum fun i _ => dnfWidth_monotoneDNF_le _ _
          _ = q * NPqDt.cost (DecisionTree.eval T z).queries := by simp
          _ ≤ c * NPqDt.cost (DecisionTree.eval T z).queries := Nat.mul_le_mul_right _ hcq
      calc (NPqDt.cost (DecisionTree.eval T' z).query : ℕ∞)
          ≤ (c : ℕ∞) * (NPqDt.cost (DecisionTree.eval T z).queries : ℕ∞) := by exact_mod_cast hleaf
        _ ≤ (c : ℕ∞) * (⨆ z' : ι → Bool, (NPqDt.cost (DecisionTree.eval T z').queries : ℕ∞)) :=
            mul_le_mul_right
              (le_iSup (fun z' : ι → Bool =>
                (NPqDt.cost (DecisionTree.eval T z').queries : ℕ∞)) z) _
    have hdepth : (T'.depth : ℕ∞) ≤ (c : ℕ∞) * (T.depth : ℕ∞) := by
      simp only [T', DecisionTree.depth_map]
      exact_mod_cast Nat.le_mul_of_pos_left T.depth (by omega : 0 < c)
    calc POneNPqDt.cost T'
        ≤ (c : ℕ∞) * (T.depth : ℕ∞) +
            (c : ℕ∞) * (⨆ z : ι → Bool, (NPqDt.cost (DecisionTree.eval T z).queries : ℕ∞)) :=
          add_le_add hdepth hsup
      _ = (c : ℕ∞) * PParNPdt.cost T := by rw [← mul_add]; rfl

/-- **Lemma 11 (`RP^dt`)**: `P_‖^{RP[q]dt}(f) = Θ(P^{RP(q)[1]dt}(f))`. -/
theorem lemma11_rpDt (q : ℕ) {ι : Type*} (f : PartialQueryFun ι) :
    pParRpDtComplexity q f ≤ pOneRpqDtComplexity q f ∧
      pOneRpqDtComplexity q f ≤ (max 1 (q * max 1 q) : ℕ) * pParRpDtComplexity q f := by
  constructor
  · refine le_pOneRpqDtComplexity_iff.mpr fun T hT => ?_
    let T' : PParRPdt q ι :=
      T.map fun l => ⟨fun v => xor l.negate (delta q v), l.query⟩
    have hcomp : PParRPdt.Computes T' f := by
      intro z b hf
      simpa [T'] using hT z b hf
    refine (pParRpDtComplexity_le_of_computes hcomp).trans ?_
    simp [PParRPdt.cost_eq_add_iSup, POneRPqDt.cost_eq_add_iSup, T']
  · refine le_natCast_mul_pParRpDtComplexity (by omega) fun T hT => ?_
    let T' : POneRPqDt q ι :=
      T.map fun l => ⟨l.out fun _ => false, fun i => monotoneRPdt (mcGe l.out i) l.queries⟩
    have hcomp : POneRPqDt.Computes T' f := by
      intro z b hf
      obtain ⟨v, hv, hvb⟩ := hT z b hf
      refine ⟨fun i => mcGe (DecisionTree.eval T z).out i v, ?_, ?_⟩
      · intro i
        simpa [T', DecisionTree.eval_map] using
          validAt_monotoneRPdt (isMonotone_mcGe (DecisionTree.eval T z).out i) _ hv
      · simpa [T', DecisionTree.eval_map, xor_delta_mcGe] using hvb
    refine (pOneRpqDtComplexity_le_of_computes hcomp).trans ?_
    set c : ℕ := max 1 (q * max 1 q)
    have hc1 : 1 ≤ c := le_max_left _ _
    have hcq : q * max 1 q ≤ c := le_max_right _ _
    have hsup : (⨆ z : ι → Bool, RPqDt.cost (DecisionTree.eval T' z).query) ≤
        (c : ℕ∞) * (⨆ z : ι → Bool, RPqDt.cost (DecisionTree.eval T z).queries) := by
      refine iSup_le fun z => ?_
      have hleaf : RPqDt.cost (DecisionTree.eval T' z).query ≤
          (c : ℕ∞) * RPqDt.cost (DecisionTree.eval T z).queries := by
        simp only [T', DecisionTree.eval_map, RPqDt.cost_eq_sum]
        calc ∑ i : Fin q, RPdt.cost (monotoneRPdt (mcGe (DecisionTree.eval T z).out i)
              (DecisionTree.eval T z).queries)
            ≤ ∑ _i : Fin q, ((max 1 q : ℕ) : ℕ∞) * RPqDt.cost (DecisionTree.eval T z).queries :=
              Finset.sum_le_sum fun i _ => cost_monotoneRPdt_le _ _
          _ = ((q * max 1 q : ℕ) : ℕ∞) * RPqDt.cost (DecisionTree.eval T z).queries := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          _ ≤ (c : ℕ∞) * RPqDt.cost (DecisionTree.eval T z).queries :=
              mul_le_mul_left (by exact_mod_cast hcq) _
      exact hleaf.trans (mul_le_mul_right
        (le_iSup (fun z' : ι → Bool => RPqDt.cost (DecisionTree.eval T z').queries) z) _)
    have hdepth : (T'.depth : ℕ∞) ≤ (c : ℕ∞) * (T.depth : ℕ∞) := by
      simp only [T', DecisionTree.depth_map]
      exact_mod_cast Nat.le_mul_of_pos_left T.depth (by omega : 0 < c)
    calc POneRPqDt.cost T'
        ≤ (c : ℕ∞) * (T.depth : ℕ∞) +
            (c : ℕ∞) * (⨆ z : ι → Bool, RPqDt.cost (DecisionTree.eval T z).queries) :=
          add_le_add hdepth hsup
      _ = (c : ℕ∞) * PParRPdt.cost T := by rw [← mul_add]; rfl

/-! ### Lemma 19: Equivalence of `DL(q)` and `NP(q)` (§5.1) -/

/-- Auxiliary lemma: `1 + ∑ a_i ≤ ∏ (a_i + 1)` for any finite tuple of naturals. -/
theorem one_add_sum_le_prod_add_one {q : ℕ} (a : Fin q → ℕ) :
    1 + ∑ i : Fin q, a i ≤ ∏ i : Fin q, (a i + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have h := ih (Fin.tail a)
    dsimp [Fin.tail] at h
    have h1 : 1 ≤ ∏ i : Fin q, (a i.succ + 1) :=
      Finset.one_le_prod fun _ _ => Nat.succ_pos _
    nlinarith

/-- Convert an `NP(q)^cc` protocol into a `q`-alternating rectangle decision list of at most the
same cost. -/
def npqCcToAltRectDL {q : ℕ} {X Y : Type*} (P : NPqCc q X Y) : AltRectDL q X Y where
  entries := ((List.finRange q).reverse).flatMap fun i =>
    (P i).map fun r => (r, ⟨(i : ℕ) + 1, by omega⟩)
  pos_level := by
    intro e he
    simp only [List.mem_flatMap, List.mem_map] at he
    obtain ⟨i, _, _, _, rfl⟩ := he
    exact Nat.succ_pos _
  antitone_level := by
    rw [List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      rw [List.pairwise_map]
      exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => le_rfl
    · have hrev : ((List.finRange q).reverse).Pairwise (fun i j : Fin q => (j : ℕ) < (i : ℕ)) := by
        rw [List.pairwise_reverse]
        exact List.pairwise_lt_finRange q
      refine hrev.imp fun {i j} hij => ?_
      intro e₁ he₁ e₂ he₂
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he₁
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he₂
      dsimp only
      omega

private theorem foldl_max_snd_le {α : Type*} {q : ℕ} (M : List (α × Fin (q + 1))) (b : ℕ)
    (hb : ∀ e ∈ M, (e.2 : ℕ) ≤ b) :
    M.foldl (fun acc e => max acc (e.2 : ℕ)) 0 ≤ b := by
  suffices h : ∀ (K : List (α × Fin (q + 1))) (a : ℕ),
      a ≤ b → (∀ e ∈ K, (e.2 : ℕ) ≤ b) → K.foldl (fun acc e => max acc (e.2 : ℕ)) a ≤ b from
    h M 0 (Nat.zero_le _) hb
  intro K
  induction K with
  | nil => intro a ha _; exact ha
  | cons d K ihK =>
    intro a ha hK
    exact ihK (max a d.2) (max_le ha (hK d List.mem_cons_self))
      (fun e he => hK e (List.mem_cons_of_mem _ he))

private theorem le_foldl_max_snd {α : Type*} {q : ℕ} (M : List (α × Fin (q + 1))) :
    ∀ e ∈ M, (e.2 : ℕ) ≤ M.foldl (fun acc d => max acc (d.2 : ℕ)) 0 := by
  suffices h : ∀ (K : List (α × Fin (q + 1))) (a : ℕ),
      a ≤ K.foldl (fun acc d => max acc (d.2 : ℕ)) a ∧
        ∀ e ∈ K, (e.2 : ℕ) ≤ K.foldl (fun acc d => max acc (d.2 : ℕ)) a from
    (h M 0).2
  intro K
  induction K with
  | nil => intro a; exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons d K ihK =>
    intro a
    obtain ⟨h1, h2⟩ := ihK (max a d.2)
    refine ⟨(le_max_left _ _).trans h1, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact (le_max_right _ _).trans h1
    · exact h2 e he

private theorem altRectDL_evalLevelAux_eq_max {q : ℕ} {X Y : Type*}
    {L : List ((Set X × Set Y) × Fin (q + 1))}
    (hanti : L.Pairwise (fun e₁ e₂ => (e₂.2 : ℕ) ≤ (e₁.2 : ℕ)))
    (x : X) (y : Y) :
    ((AltRectDL.evalLevelAux L x y : Fin (q + 1)) : ℕ) =
      (L.filter fun e => @decide (x ∈ e.1.1 ∧ y ∈ e.1.2) (Classical.dec _)).foldl
        (fun acc e => max acc (e.2 : ℕ)) 0 := by
  induction L with
  | nil => simp [AltRectDL.evalLevelAux_nil]
  | cons e rest ih =>
    obtain ⟨he, hrest⟩ := List.pairwise_cons.mp hanti
    rcases e with ⟨r, l⟩
    have hfold_max : ∀ (M : List ((Set X × Set Y) × Fin (q + 1))) (a : ℕ),
        M.foldl (fun acc d => max acc (d.2 : ℕ)) a =
          max a (M.foldl (fun acc d => max acc (d.2 : ℕ)) 0) := by
      intro M
      induction M with
      | nil => intro a; simp
      | cons d M ihM =>
        intro a
        simp only [List.foldl_cons, Nat.zero_max]
        rw [ihM (max a d.2), ihM d.2, max_assoc]
    simp only [AltRectDL.evalLevelAux_cons, List.filter_cons]
    split_ifs with h1 h2 h3
    · simp only [List.foldl_cons, Nat.zero_max]
      rw [hfold_max]
      have hle : (rest.filter fun d => @decide (x ∈ d.1.1 ∧ y ∈ d.1.2) (Classical.dec _)).foldl
          (fun acc d => max acc (d.2 : ℕ)) 0 ≤ (l : ℕ) :=
        foldl_max_snd_le _ _ fun d hd => he d (List.mem_filter.mp hd).1
      exact (max_eq_left hle).symm
    · exact absurd (@decide_eq_true _ (Classical.dec _) h1) h2
    · exact absurd (@of_decide_eq_true _ (Classical.dec _) h3) h1
    · exact ih hrest

private theorem evalLevel_npqCcToAltRectDL {q : ℕ} {X Y : Type*} (P : NPqCc q X Y)
    (x : X) (y : Y) :
    (npqCcToAltRectDL P).eval x y = NPqCc.eval P x y := by
  simp only [AltRectDL.eval_eq_decide_odd, NPqCc.eval_eq_delta, delta_eq_odd_maxIndex]
  congr 2
  rw [altRectDL_evalLevelAux_eq_max (npqCcToAltRectDL P).antitone_level]
  set M := ((npqCcToAltRectDL P).entries.filter fun e =>
    @decide (x ∈ e.1.1 ∧ y ∈ e.1.2) (Classical.dec _))
  set S := Finset.univ.filter fun i : Fin q => NPcc.eval (P i) x y = true
  refine le_antisymm ?_ ?_
  · refine foldl_max_snd_le M _ fun e he => ?_
    obtain ⟨heL, hxy⟩ := List.mem_filter.mp he
    have hxy' : x ∈ e.1.1 ∧ y ∈ e.1.2 := @of_decide_eq_true _ (Classical.dec _) hxy
    simp only [npqCcToAltRectDL, List.mem_flatMap, List.mem_map] at heL
    obtain ⟨i, _, r, hr, rfl⟩ := heL
    have hiS : i ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, NPcc.eval_eq_true_iff]
      exact ⟨r, hr, hxy'.1, hxy'.2⟩
    exact Finset.le_sup (f := fun k : Fin q => (k : ℕ) + 1) hiS
  · refine Finset.sup_le fun i hiS => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, NPcc.eval_eq_true_iff] at hiS
    obtain ⟨r, hr, hxr, hyr⟩ := hiS
    have hmem : (r, (⟨(i : ℕ) + 1, by omega⟩ : Fin (q + 1))) ∈ M := by
      refine List.mem_filter.mpr ⟨?_, @decide_eq_true _ (Classical.dec _) ⟨hxr, hyr⟩⟩
      simp only [npqCcToAltRectDL, List.mem_flatMap, List.mem_reverse, List.mem_finRange,
        true_and, List.mem_map]
      exact ⟨i, r, hr, rfl⟩
    exact le_foldl_max_snd M _ hmem

/-- Convert a `q`-alternating rectangle decision list into an `NP(q)^cc` protocol. -/
def altRectDLToNPqCc {q : ℕ} {X Y : Type*} (L : AltRectDL q X Y) : NPqCc q X Y :=
  fun i => (L.entries.filter fun e => (e.2 : ℕ) == (i : ℕ) + 1).map Prod.fst

private theorem eval_altRectDLToNPqCc {q : ℕ} {X Y : Type*} (L : AltRectDL q X Y)
    (x : X) (y : Y) :
    NPqCc.eval (altRectDLToNPqCc L) x y = L.eval x y := by
  simp only [NPqCc.eval_eq_delta, AltRectDL.eval_eq_decide_odd, delta_eq_odd_maxIndex]
  congr 2
  rw [altRectDL_evalLevelAux_eq_max L.antitone_level]
  set M := L.entries.filter fun e => @decide (x ∈ e.1.1 ∧ y ∈ e.1.2) (Classical.dec _)
  set S := Finset.univ.filter fun i : Fin q => NPcc.eval (altRectDLToNPqCc L i) x y = true
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun i hiS => ?_
    have hhi := (Finset.mem_filter.mp hiS).2
    simp only [NPcc.eval_eq_true_iff, NPcc.accepts_iff, altRectDLToNPqCc, List.mem_map,
      List.mem_filter, beq_iff_eq] at hhi
    obtain ⟨r, ⟨e, ⟨heL, helev⟩, rfl⟩, hxr, hyr⟩ := hhi
    have heM : e ∈ M := List.mem_filter.mpr ⟨heL, @decide_eq_true _ (Classical.dec _) ⟨hxr, hyr⟩⟩
    exact helev ▸ le_foldl_max_snd M e heM
  · refine foldl_max_snd_le M _ fun e he => ?_
    obtain ⟨heL, hxy⟩ := List.mem_filter.mp he
    have hxy' : x ∈ e.1.1 ∧ y ∈ e.1.2 := @of_decide_eq_true _ (Classical.dec _) hxy
    have hpos : 0 < (e.2 : ℕ) := L.pos_level e heL
    let i : Fin q := ⟨(e.2 : ℕ) - 1, by omega⟩
    have hiS : i ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [NPcc.eval_eq_true_iff, NPcc.accepts_iff, altRectDLToNPqCc, List.mem_map,
        List.mem_filter, beq_iff_eq]
      exact ⟨e.1, ⟨e, ⟨heL, by simp [i]; omega⟩, rfl⟩, hxy'.1, hxy'.2⟩
    have hle := Finset.le_sup (f := fun k : Fin q => (k : ℕ) + 1) hiS
    simpa [i, Nat.sub_add_cancel hpos] using hle

/-- **Lemma 19 (communication)**: `DL(q)^cc(F) ≤ NP(q)^cc(F) ≤ q · DL(q)^cc(F)`. -/
theorem lemma19_cc (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) :
    dlqCcComplexity q F ≤ npqCcComplexity q F ∧
      npqCcComplexity q F ≤ (max 1 q : ℕ) * dlqCcComplexity q F := by
  constructor
  · refine le_npqCcComplexity_iff.mpr fun P hP => ?_
    have hcomp : (npqCcToAltRectDL P).Computes F := by
      intro x _ y _ b hF
      rw [evalLevel_npqCcToAltRectDL]
      exact hP x y b hF
    refine (dlqCcComplexity_le_of_computes hcomp).trans ?_
    have hlen : (npqCcToAltRectDL P).length ≤ 2 ^ NPqCc.cost P := by
      have h1 : (npqCcToAltRectDL P).entries.length = ∑ i : Fin q, (P i).length := by
        simp only [npqCcToAltRectDL, List.length_flatMap, List.map_reverse, List.sum_reverse,
          List.length_map]
        exact (Fin.sum_univ_def fun i : Fin q => (P i).length).symm
      calc (npqCcToAltRectDL P).length
          = 1 + ∑ i : Fin q, (P i).length := by simp [AltRectDL.length_eq_succ, h1, Nat.add_comm]
        _ ≤ ∏ i : Fin q, ((P i).length + 1) := one_add_sum_le_prod_add_one _
        _ ≤ ∏ i : Fin q, 2 ^ NPcc.cost (P i) :=
            Finset.prod_le_prod fun i _ => NPcc.length_add_one_le_two_pow_cost (P i)
        _ = 2 ^ NPqCc.cost P := by
            change ∏ i : Fin q, 2 ^ NPcc.cost (P i) = 2 ^ ∑ i : Fin q, NPcc.cost (P i)
            rw [Finset.prod_pow_eq_pow_sum]
    exact_mod_cast Nat.clog_le_of_le_pow hlen
  · refine le_natCast_mul_dlqCcComplexity (by omega) fun L hL => ?_
    have hcomp : NPqCc.Computes (altRectDLToNPqCc L) F := by
      intro x y b hF
      rw [eval_altRectDLToNPqCc]
      exact hL x trivial y trivial b hF
    refine (npqCcComplexity_le_of_computes hcomp).trans ?_
    have hcost : NPqCc.cost (altRectDLToNPqCc L) ≤ q * L.cost := by
      calc ∑ i : Fin q, NPcc.cost (altRectDLToNPqCc L i)
          ≤ ∑ _i : Fin q, L.cost := Finset.sum_le_sum fun i _ => by
            rw [NPcc.cost_le_iff]
            have hle : (altRectDLToNPqCc L i).length ≤ L.entries.length := by
              simp only [altRectDLToNPqCc, List.length_map]
              exact List.length_filter_le _ _
            exact (Nat.add_le_add_right hle 1).trans L.length_le_two_pow_cost
        _ = q * L.cost := by simp
    exact_mod_cast hcost.trans (Nat.mul_le_mul_right _ (le_max_right 1 _))

/-- Convert an `NP(q)^dt` decision tree into a `q`-alternating conjunction decision list. -/
def npqDtToAltConjDL {q : ℕ} {ι : Type*} (T : NPqDt q ι) : AltConjDL q ι where
  entries := ((List.finRange q).reverse).flatMap fun i =>
    (T i).map fun t => (t, ⟨(i : ℕ) + 1, by omega⟩)
  pos_level := by
    intro e he
    simp only [List.mem_flatMap, List.mem_map] at he
    obtain ⟨i, _, _, _, rfl⟩ := he
    exact Nat.succ_pos _
  antitone_level := by
    rw [List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      rw [List.pairwise_map]
      exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => le_rfl
    · have hrev : ((List.finRange q).reverse).Pairwise (fun i j : Fin q => (j : ℕ) < (i : ℕ)) := by
        rw [List.pairwise_reverse]
        exact List.pairwise_lt_finRange q
      refine hrev.imp fun {i j} hij => ?_
      intro e₁ he₁ e₂ he₂
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he₁
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he₂
      dsimp only
      omega

/-- Convert a `q`-alternating conjunction decision list into an `NP(q)^dt` decision tree. -/
def altConjDLToNPqDt {q : ℕ} {ι : Type*} (L : AltConjDL q ι) : NPqDt q ι :=
  fun i => (L.entries.filter fun e => (e.2 : ℕ) == (i : ℕ) + 1).map Prod.fst

private theorem altConjDL_evalLevelAux_eq_max {q : ℕ} {ι : Type*}
    {L : List (Term ι × Fin (q + 1))}
    (hanti : L.Pairwise (fun e₁ e₂ => (e₂.2 : ℕ) ≤ (e₁.2 : ℕ)))
    (z : ι → Bool) :
    ((AltConjDL.evalLevelAux L z : Fin (q + 1)) : ℕ) =
      (L.filter fun e => e.1.eval z).foldl (fun acc e => max acc (e.2 : ℕ)) 0 := by
  induction L with
  | nil => simp [AltConjDL.evalLevelAux_nil]
  | cons e rest ih =>
    obtain ⟨he, hrest⟩ := List.pairwise_cons.mp hanti
    rcases e with ⟨c, l⟩
    have hfold_max : ∀ (M : List (Term ι × Fin (q + 1))) (a : ℕ),
        M.foldl (fun acc d => max acc (d.2 : ℕ)) a =
          max a (M.foldl (fun acc d => max acc (d.2 : ℕ)) 0) := by
      intro M
      induction M with
      | nil => intro a; simp
      | cons d M ihM =>
        intro a
        simp only [List.foldl_cons, Nat.zero_max]
        rw [ihM (max a d.2), ihM d.2, max_assoc]
    simp only [AltConjDL.evalLevelAux_cons, List.filter_cons]
    cases hz : c.eval z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hrest
    · simp only [↓reduceIte, List.foldl_cons, Nat.zero_max]
      rw [hfold_max]
      have hle : (rest.filter fun d => d.1.eval z).foldl
          (fun acc d => max acc (d.2 : ℕ)) 0 ≤ (l : ℕ) :=
        foldl_max_snd_le _ _ fun d hd => he d (List.mem_filter.mp hd).1
      exact (max_eq_left hle).symm

/-- Evaluation equivalence for `npqDtToAltConjDL`. -/
theorem eval_npqDtToAltConjDL {q : ℕ} {ι : Type*} (T : NPqDt q ι) (z : ι → Bool) :
    (npqDtToAltConjDL T).eval z = NPqDt.eval T z := by
  simp only [AltConjDL.eval_eq_decide_odd, NPqDt.eval_eq_delta, delta_eq_odd_maxIndex]
  congr 2
  rw [altConjDL_evalLevelAux_eq_max (npqDtToAltConjDL T).antitone_level]
  set M := (npqDtToAltConjDL T).entries.filter fun e => e.1.eval z
  set S := Finset.univ.filter fun i : Fin q => (T i).eval z = true
  refine le_antisymm ?_ ?_
  · refine foldl_max_snd_le M _ fun e he => ?_
    obtain ⟨heL, htz⟩ := List.mem_filter.mp he
    simp only [npqDtToAltConjDL, List.mem_flatMap, List.mem_map] at heL
    obtain ⟨i, _, t, ht, rfl⟩ := heL
    have hiS : i ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, DNF.eval_eq_true_iff]
      exact ⟨t, ht, htz⟩
    exact Finset.le_sup (f := fun k : Fin q => (k : ℕ) + 1) hiS
  · refine Finset.sup_le fun i hiS => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, DNF.eval_eq_true_iff] at hiS
    obtain ⟨t, ht, htz⟩ := hiS
    have hmem : (t, (⟨(i : ℕ) + 1, by omega⟩ : Fin (q + 1))) ∈ M := by
      refine List.mem_filter.mpr ⟨?_, htz⟩
      simp only [npqDtToAltConjDL, List.mem_flatMap, List.mem_reverse, List.mem_finRange,
        true_and, List.mem_map]
      exact ⟨i, t, ht, rfl⟩
    exact le_foldl_max_snd M _ hmem

/-- Evaluation equivalence for `altConjDLToNPqDt`. -/
theorem eval_altConjDLToNPqDt {q : ℕ} {ι : Type*} (L : AltConjDL q ι) (z : ι → Bool) :
    NPqDt.eval (altConjDLToNPqDt L) z = L.eval z := by
  simp only [NPqDt.eval_eq_delta, AltConjDL.eval_eq_decide_odd, delta_eq_odd_maxIndex]
  congr 2
  rw [altConjDL_evalLevelAux_eq_max L.antitone_level]
  set M := L.entries.filter fun e => e.1.eval z
  set S := Finset.univ.filter fun i : Fin q => (altConjDLToNPqDt L i).eval z = true
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun i hiS => ?_
    have hhi := (Finset.mem_filter.mp hiS).2
    simp only [DNF.eval_eq_true_iff, altConjDLToNPqDt, List.mem_map, List.mem_filter,
      beq_iff_eq] at hhi
    obtain ⟨t, ⟨e, ⟨heL, helev⟩, rfl⟩, htz⟩ := hhi
    have heM : e ∈ M := List.mem_filter.mpr ⟨heL, htz⟩
    exact helev ▸ le_foldl_max_snd M e heM
  · refine foldl_max_snd_le M _ fun e he => ?_
    obtain ⟨heL, htz⟩ := List.mem_filter.mp he
    have hpos : 0 < (e.2 : ℕ) := L.pos_level e heL
    let i : Fin q := ⟨(e.2 : ℕ) - 1, by omega⟩
    have hiS : i ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [DNF.eval_eq_true_iff, altConjDLToNPqDt, List.mem_map, List.mem_filter,
        beq_iff_eq]
      exact ⟨e.1, ⟨e, ⟨heL, by simp [i]; omega⟩, rfl⟩, htz⟩
    have hle := Finset.le_sup (f := fun k : Fin q => (k : ℕ) + 1) hiS
    simpa [i, Nat.sub_add_cancel hpos] using hle

/-- **Lemma 19 (query)**: `DL(q)^dt(f) ≤ NP(q)^dt(f) ≤ q · DL(q)^dt(f)`. -/
theorem lemma19_dt (q : ℕ) {ι : Type*} (f : PartialQueryFun ι) :
    dlqDtComplexity q f ≤ npqDtComplexity q f ∧
      npqDtComplexity q f ≤ (max 1 q : ℕ) * dlqDtComplexity q f := by
  constructor
  · refine le_npqDtComplexity_iff.mpr fun T hT => ?_
    have hcomp : (npqDtToAltConjDL T).Computes f := by
      intro z b hf
      rw [eval_npqDtToAltConjDL]
      exact hT z b hf
    refine (dlqDtComplexity_le_of_computes hcomp).trans ?_
    have hcost : (npqDtToAltConjDL T).cost ≤ NPqDt.cost T := by
      rw [AltConjDL.cost_le_iff]
      intro e he
      simp only [npqDtToAltConjDL, List.mem_flatMap, List.mem_map] at he
      obtain ⟨i, _, t, ht, rfl⟩ := he
      have ht_le : t.length ≤ dnfWidth (T i) := dnfWidth_le_iff.mp le_rfl t ht
      exact ht_le.trans (Finset.single_le_sum (f := fun j : Fin q => dnfWidth (T j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact_mod_cast hcost
  · refine le_natCast_mul_dlqDtComplexity (by omega) fun L hL => ?_
    have hcomp : NPqDt.Computes (altConjDLToNPqDt L) f := by
      intro z b hf
      rw [eval_altConjDLToNPqDt]
      exact hL z b hf
    refine (npqDtComplexity_le_of_computes hcomp).trans ?_
    have hcost : NPqDt.cost (altConjDLToNPqDt L) ≤ q * L.cost := by
      calc ∑ i : Fin q, dnfWidth (altConjDLToNPqDt L i)
          ≤ ∑ _i : Fin q, L.cost := Finset.sum_le_sum fun i _ => by
            rw [dnfWidth_le_iff]
            intro t ht
            simp only [altConjDLToNPqDt, List.mem_map, List.mem_filter] at ht
            obtain ⟨e, ⟨heL, _⟩, rfl⟩ := ht
            exact AltConjDL.cost_le_iff.mp le_rfl e heL
        _ = q * L.cost := by simp
    exact_mod_cast hcost.trans (Nat.mul_le_mul_right _ (le_max_right 1 _))

/-- Class equality `DL(q)^cc = NP(q)^cc` for partial functions (Lemma 19). -/
theorem dlq_cc_partial_eq_np_cc_partial (q : ℕ) :
    DLq_cc_partial q = NP_cc_partial q := by
  ext F
  constructor
  · intro hF
    exact (hF.const_mul (max 1 q)).mono fun n => (lemma19_cc q (F n)).2
  · intro hF
    exact hF.mono fun n => (lemma19_cc q (F n)).1

/-- Class equality `DL(q)^dt = NP(q)^dt` for partial functions (Lemma 19). -/
theorem dlq_dt_partial_eq_npq_dt_partial (q : ℕ) :
    DLq_dt_partial q = NPq_dt_partial q := by
  ext f
  constructor
  · intro hf
    exact (hf.const_mul (max 1 q)).mono fun n => (lemma19_dt q (f n)).2
  · intro hf
    exact hf.mono fun n => (lemma19_dt q (f n)).1


end Papers.lipics_icalp_2020_92
