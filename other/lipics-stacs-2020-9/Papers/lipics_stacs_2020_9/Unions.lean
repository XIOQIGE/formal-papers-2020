module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titus Dose and Christian Glaßer,
   "NP-Completeness, Proof Systems, and Disjoint NP-Pairs", lipics-stacs-2020-9, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.9. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_9.ProofSystems
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.ProofSystem.Exhaustive
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Unions of NP-Complete Sets with Disjoint NP Sets (Section 3)

This module formalizes Section 3 of Dose and Glaßer (STACS 2020):

* **Theorem 8** (`theorem_8_tfae`, Section 3.1): equivalence between length-increasing
  completeness of `SAT ∪ B`, length-increasing completeness of `A ∪ B` for disjoint
  `A, B ∈ NPC_{m,li}^p`, and p-producibility of `hardSet f q` for every proof system `f` for
  `TAUT` and polynomial `q`.
* **Theorem 9** (`theorem_9_tfae`, Section 3.2): equivalence between `SAT ∪ B ∈ NPC_m^p`,
  `A ∪ B ∈ NPC_m^p` for disjoint `A, B ∈ NPC_m^p`, `H_union` (`A ∪ B ∈ NPC_m^p` for `A ∈ NPC_m^p`,
  `B ∈ NP` disjoint), and `coNP`-completeness of `hardSet f q` for every proof system `f` for
  `TAUT` and polynomial `q`.
* **Theorem 10** (`theorem_10_tfae`, Section 3.3): equivalence between
  `SAT ∪ B ∈ NPC_m^{io-p/poly}`, `A ∪ B ∈ NPC_m^{io-p/poly}` for disjoint `A, B ∈ NPC_m^p`, and
  `NP ≠ coNP`.
* The hierarchy of implications between Subsections 3.1, 3.2, and 3.3
  (`section3_1_imp_section3_2`, `section3_2_imp_section3_3`).
-/

public section

namespace Papers.lipics_stacs_2020_9

open Cslib Cslib.Complexity Cslib.Logic.PL Turing Turing.MultiTapeTM

/-! ### Shared helper constructions for Section 3 -/

/-- The `NP` set `B_{f,q} = {x | ∃ y, |y| ≤ q(|¬x|) ∧ f y = ¬x}` of formulas whose negation has a
short proof in `f`. -/
private def shortNegProofSet (f : ProofSystem encBits BoolTAUT) (q : Polynomial ℕ) :
    Set (List Bool) :=
  {x | ∃ y : List Bool, y.length ≤ q.eval (negWord x).length ∧ f y = negWord x}

private theorem shortNegProofSet_mem_NP (f : ProofSystem encBits BoolTAUT) (q : Polynomial ℕ) :
    shortNegProofSet f q ∈ NP encBits := by
  obtain ⟨q', hq'⟩ := computableInPolyTime_negWord.exists_polynomial_eval_length_le q
  have hlen : ComputableInPolyTime
      (fun p : List Bool × List Bool => decide (p.2.length ≤ q.eval (negWord p.1).length))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encBits encBits)).prod
        ((ComputableInPolyTime.unary_eval q).comp
          (ComputableInPolyTime.length_bits.comp
            (computableInPolyTime_negWord.comp (ComputableInPolyTime.fst encBits encBits)))))
  have heq : ComputableInPolyTime
      (fun p : List Bool × List Bool => decide (f p.2 = negWord p.1))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.decide_eq'
      (f.computable.comp (ComputableInPolyTime.snd encBits encBits))
      (computableInPolyTime_negWord.comp (ComputableInPolyTime.fst encBits encBits))
  refine mem_NP_of_check (p := q') Decoder.bits (ComputableInPolyTime.bool_and' hlen heq) ?_ ?_
  · intro x y hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
    exact ⟨y, hy.1, hy.2⟩
  · rintro x ⟨y, hyl, hfy⟩
    exact ⟨y, by simp [hyl, hfy], hyl.trans (hq' x)⟩

private theorem disjoint_BoolSAT_shortNegProofSet (f : ProofSystem encBits BoolTAUT)
    (q : Polynomial ℕ) : Disjoint BoolSAT (shortNegProofSet f q) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨y, -, hfy⟩
  have htaut : negWord x ∈ BoolTAUT := hfy ▸ f.mem y
  exact (negWord_mem_BoolTAUT_iff.mp htaut) hx

/-- The disjunction-padded set `B' = {x | x ∈ B ∨ ∃ z, |z| ≤ |x| ∧ (x ∨ z) ∈ B}` used in
Theorems 8 and 10. -/
private def orPadSet (B : Set (List Bool)) : Set (List Bool) :=
  {x | x ∈ B ∨ ∃ z : List Bool, z.length ≤ x.length ∧ orWord x z ∈ B}

private theorem orPadSet_mem_NP {B : Set (List Bool)} (hB : B ∈ NP encBits) :
    orPadSet B ∈ NP encBits := by
  have hB' : orPadSet B = B ∪ {x | ∃ z : List Bool, z.length ≤ x.length ∧ orWord x z ∈ B} := rfl
  rw [hB']
  refine NP_union hB ?_
  obtain ⟨pB, VB, hVB, hLB⟩ := hB
  obtain ⟨qB, hqB⟩ := computableInPolyTime_orWord.exists_polynomial_eval_length_le pB
  let qPair : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 1
  let qTot : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + qB.comp qPair
  have hunf : ComputableInPolyTime (fun p : List Bool × List Bool => unframe p.2)
      (encPair encBits encBits) encBits :=
    ComputableInPolyTime.unframe.comp (ComputableInPolyTime.snd encBits encBits)
  have hdrop : ComputableInPolyTime (fun p : List Bool × List Bool => dropFrame p.2)
      (encPair encBits encBits) encBits :=
    ComputableInPolyTime.dropFrame.comp (ComputableInPolyTime.snd encBits encBits)
  have hor : ComputableInPolyTime (fun p : List Bool × List Bool => orWord p.1 (unframe p.2))
      (encPair encBits encBits) encBits :=
    (computableInPolyTime_orWord.comp
      ((ComputableInPolyTime.fst encBits encBits).prod hunf)).of_enc_eq fun _ => rfl
  have hzle : ComputableInPolyTime
      (fun p : List Bool × List Bool => decide ((unframe p.2).length ≤ p.1.length))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.length_bits.comp hunf).prod
        (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encBits)))
  have hwlen : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        decide ((dropFrame p.2).length = pB.eval (orWord p.1 (unframe p.2)).length))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.length_bits.comp hdrop)
      ((ComputableInPolyTime.unary_eval pB).comp (ComputableInPolyTime.length_bits.comp hor))
  have hcheck := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hzle hwlen)
    (hVB.comp (hor.prod hdrop))
  refine mem_NP_of_check (p := qTot) Decoder.bits hcheck ?_ ?_
  · intro x u hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
    exact ⟨unframe u, hu.1.1, (hLB (orWord x (unframe u))).mpr ⟨dropFrame u, hu.1.2, hu.2⟩⟩
  · rintro x ⟨z, hzl, hxz⟩
    obtain ⟨w, hw, hVw⟩ := (hLB (orWord x z)).mp hxz
    refine ⟨frame z ++ w, by
      simp [unframe_frame_append, dropFrame_frame_append, hzl, hw, hVw], ?_⟩
    have hfl : (frame z).length = 2 * z.length + 1 := by
      simp [frame, List.length_flatMap]; omega
    have hfx : (frame x).length = 2 * x.length + 1 := by
      simp [frame, List.length_flatMap]; omega
    have hpair_len : (encPair encBits encBits (x, z)).length ≤ qPair.eval x.length := by
      simp only [encPair_apply, encBits_apply, List.length_append, hfx, qPair,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    have hwb : w.length ≤ (qB.comp qPair).eval x.length := by
      rw [hw, Polynomial.eval_comp]
      exact (hqB (x, z)).trans (qB.eval_mono hpair_len)
    simp only [List.length_append, hfl, encBits_apply, qTot, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

private theorem disjoint_BoolSAT_orPadSet {B : Set (List Bool)} (hdisj : Disjoint BoolSAT B) :
    Disjoint BoolSAT (orPadSet B) := by
  rw [Set.disjoint_left]
  rintro x hx (hxB | ⟨z, -, hxz⟩)
  · exact Set.disjoint_left.mp hdisj hx hxB
  · exact Set.disjoint_left.mp hdisj (orWord_mem_BoolSAT_iff.mpr (Or.inl hx)) hxz

/-- The tagged pair `0·S₀ ∪ 1·S₁` used in Theorems 8 and 9. -/
private def taggedUnion (S₀ S₁ : Set (List Bool)) : Set (List Bool) :=
  {w | match w with | [] => False | false :: u => u ∈ S₀ | true :: u => u ∈ S₁}

private theorem taggedUnion_mem_NP {S₀ S₁ : Set (List Bool)}
    (h₀ : S₀ ∈ NP encBits) (h₁ : S₁ ∈ NP encBits) : taggedUnion S₀ S₁ ∈ NP encBits := by
  have hsub₀ : {w : List Bool | match w with | false :: u => u ∈ S₀ | _ => False} ∈ NP encBits := by
    obtain ⟨p₀, V₀, hV₀, hL₀⟩ := h₀
    refine mem_NP_of_check (p := p₀) Decoder.bits
      (check := fun p : List Bool × List Bool =>
        decide (p.1 ≠ []) && !p.1.headD true &&
          decide (p.2.length = p₀.eval p.1.tail.length) && V₀ (p.1.tail, p.2)) ?_ ?_ ?_
    · have hne : ComputableInPolyTime (fun p : List Bool × List Bool => decide (p.1 ≠ []))
          (encPair encBits encBits) encBool := by fun_prop
      have hhd : ComputableInPolyTime (fun p : List Bool × List Bool => !p.1.headD true)
          (encPair encBits encBits) encBool := by fun_prop
      have htl : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.tail)
          (encPair encBits encBits) encBits := by fun_prop
      have hlen : ComputableInPolyTime
          (fun p : List Bool × List Bool => decide (p.2.length = p₀.eval p.1.tail.length))
          (encPair encBits encBits) encBool :=
        ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encBits encBits))
          ((ComputableInPolyTime.unary_eval p₀).comp (ComputableInPolyTime.length_bits.comp htl))
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hne hhd) hlen)
        (hV₀.comp (htl.prod (ComputableInPolyTime.snd encBits encBits)))
    · intro w c hc
      cases w with
      | nil => simp at hc
      | cons b u =>
        cases b
        · simp only [List.headD_cons, Bool.not_false, List.tail_cons, Bool.and_eq_true,
            decide_eq_true_eq] at hc
          exact (hL₀ u).mpr ⟨c, of_decide_eq_true hc.1.2, hc.2⟩
        · simp at hc
    · intro w hw
      cases w with
      | nil => exact hw.elim
      | cons b u =>
        cases b
        · obtain ⟨c, hc, hVc⟩ := (hL₀ u).mp hw
          exact ⟨c, by simp [hc, hVc], hc.le.trans (p₀.eval_mono (by simp))⟩
        · exact hw.elim
  have hsub₁ : {w : List Bool | match w with | true :: u => u ∈ S₁ | _ => False} ∈ NP encBits := by
    obtain ⟨p₁, V₁, hV₁, hL₁⟩ := h₁
    refine mem_NP_of_check (p := p₁) Decoder.bits
      (check := fun p : List Bool × List Bool =>
        decide (p.1 ≠ []) && p.1.headD false &&
          decide (p.2.length = p₁.eval p.1.tail.length) && V₁ (p.1.tail, p.2)) ?_ ?_ ?_
    · have hne : ComputableInPolyTime (fun p : List Bool × List Bool => decide (p.1 ≠ []))
          (encPair encBits encBits) encBool := by fun_prop
      have hhd : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.headD false)
          (encPair encBits encBits) encBool := by fun_prop
      have htl : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.tail)
          (encPair encBits encBits) encBits := by fun_prop
      have hlen : ComputableInPolyTime
          (fun p : List Bool × List Bool => decide (p.2.length = p₁.eval p.1.tail.length))
          (encPair encBits encBits) encBool :=
        ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encBits encBits))
          ((ComputableInPolyTime.unary_eval p₁).comp (ComputableInPolyTime.length_bits.comp htl))
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hne hhd) hlen)
        (hV₁.comp (htl.prod (ComputableInPolyTime.snd encBits encBits)))
    · intro w c hc
      cases w with
      | nil => simp at hc
      | cons b u =>
        cases b
        · simp at hc
        · simp only [List.headD_cons, List.tail_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
          exact (hL₁ u).mpr ⟨c, of_decide_eq_true hc.1.2, hc.2⟩
    · intro w hw
      cases w with
      | nil => exact hw.elim
      | cons b u =>
        cases b
        · exact hw.elim
        · obtain ⟨c, hc, hVc⟩ := (hL₁ u).mp hw
          exact ⟨c, by simp [hc, hVc], hc.le.trans (p₁.eval_mono (by simp))⟩
  have heq : taggedUnion S₀ S₁ =
      {w : List Bool | match w with | false :: u => u ∈ S₀ | _ => False} ∪
      {w : List Bool | match w with | true :: u => u ∈ S₁ | _ => False} := by
    ext w
    cases w with
    | nil => simp [taggedUnion]
    | cons b u => cases b <;> simp [taggedUnion]
  rw [heq]
  exact NP_union hsub₀ hsub₁

/-- Every polynomial `q` is eventually strictly smaller than `2 ^ n`. -/
private theorem exists_forall_eval_lt_two_pow (q : Polynomial ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, q.eval n < 2 ^ n := by
  have hlim : Filter.Tendsto (fun n : ℕ => (((q.eval n : ℕ) : ℝ) / (2 : ℝ) ^ n))
      Filter.atTop (nhds 0) := by
    have hbound : ∃ C : ℕ, ∀ n : ℕ, q.eval n ≤ C * (n + 1) ^ q.natDegree := by
      refine ⟨q.sum (fun _ a => a), fun n => ?_⟩
      rw [Polynomial.eval_eq_sum, Polynomial.sum, Polynomial.sum]
      calc ∑ i ∈ q.support, q.coeff i * n ^ i
          ≤ ∑ i ∈ q.support, q.coeff i * (n + 1) ^ q.natDegree := by
            refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
            have hdeg : i ≤ q.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
            exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
              (Nat.pow_le_pow_right (Nat.succ_pos n) hdeg)
        _ = (∑ i ∈ q.support, q.coeff i) * (n + 1) ^ q.natDegree := by rw [Finset.sum_mul]
    obtain ⟨C, hC⟩ := hbound
    have h0 : Filter.Tendsto (fun n : ℕ => ((C : ℝ) * ((n + 1 : ℕ) : ℝ) ^ q.natDegree) /
        (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ q.natDegree) / (2 : ℝ) ^ n)
          Filter.atTop (nhds 0) :=
        tendsto_pow_const_div_const_pow_of_one_lt q.natDegree (by norm_num : (1 : ℝ) < 2)
      have hshift : Filter.Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ q.natDegree) /
          (2 : ℝ) ^ (n + 1)) Filter.atTop (nhds 0) :=
        h1.comp (Filter.tendsto_add_atTop_nat 1)
      have hmul : Filter.Tendsto (fun n : ℕ => ((2 * C : ℝ)) *
          ((((n + 1 : ℕ) : ℝ) ^ q.natDegree) / (2 : ℝ) ^ (n + 1))) Filter.atTop (nhds 0) := by
        simpa using hshift.const_mul (2 * C : ℝ)
      refine hmul.congr fun n => ?_
      rw [pow_succ]
      ring
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h0
    gcongr
    exact_mod_cast hC n
  have hev := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_lt_one hpos] at h1
  exact_mod_cast h1

/-- Auxiliary proof system for `BoolTAUT` combining short `NP`-proofs of `¬x ∈ C` (for a set
`C ∈ NP` disjoint from `BoolSAT`) with an exponentially-padded exhaustive fallback. -/
private theorem combinedTautProofSystem {C : Set (List Bool)} (hdisj : Disjoint BoolSAT C)
    {pM : Polynomial ℕ} {VM : List Bool × List Bool → Bool}
    (hVM : ComputableInPolyTime VM (encPair encBits encBits) encBool)
    (hLM : IsVerifier encBits pM VM C) :
    ∃ f : ProofSystem encBits BoolTAUT,
      (∀ x y, y.length = pM.eval (negWord x).length → VM (negWord x, y) = true →
        f (false :: (frame x ++ y)) = x) ∧
      (∀ w, f (true :: w) = encQBF .top ∨
        (f (true :: w) = unframe w ∧ (unframe w).length ≤ Nat.log 2 w.length)) ∧
      f [] = encQBF .top ∧
      (∀ u, f (false :: u) = encQBF .top ∨
        (f (false :: u) = unframe u ∧
          (dropFrame u).length = pM.eval (negWord (unframe u)).length ∧
          VM (negWord (unframe u), dropFrame u) = true)) := by
  have htop : encQBF .top ∈ BoolTAUT := ⟨.top, by rw [mem_TAUTOLOGY]; simp, rfl⟩
  obtain ⟨pT, VT, hVT, hLT⟩ := mem_coNP.mp BoolTAUT_mem_coNP
  -- Pad the certificate length of `BoolTAUTᶜ` to `pT' = pT + X` so exhaustive proofs have length
  -- at least `2 ^ |x|`.
  let pT' : Polynomial ℕ := pT + Polynomial.X
  let VT' : List Bool × List Bool → Bool := fun p => VT (p.1, p.2.take (pT.eval p.1.length))
  have hVT' : ComputableInPolyTime VT' (encPair encBits encBits) encBool :=
    hVT.comp ((ComputableInPolyTime.fst encBits encBits).prod
      (by fun_prop : ComputableInPolyTime
        (fun p : List Bool × List Bool => p.2.take (pT.eval p.1.length))
        (encPair encBits encBits) encBits))
  have hLT' : IsVerifier encBits pT' VT' BoolTAUTᶜ := by
    intro x
    rw [hLT x]
    constructor
    · rintro ⟨w, hw, hVw⟩
      simp only [encBits_apply] at hw
      refine ⟨w ++ List.replicate x.length false, by
        simp [pT', Polynomial.eval_add, hw], ?_⟩
      simp [VT', List.take_left' hw, hVw]
    · rintro ⟨w, hw, hVw⟩
      refine ⟨w.take (pT.eval x.length), ?_, hVw⟩
      simp only [List.length_take, encBits_apply]
      simp only [pT', encBits_apply, Polynomial.eval_add, Polynomial.eval_X] at hw
      omega
  let e : ProofSystem encBits BoolTAUT :=
    ProofSystem.exhaustive Decoder.bits hVT' hLT' htop
  let fFun : List Bool → List Bool := fun z =>
    match z with
    | [] => encQBF .top
    | false :: u =>
      if decide ((dropFrame u).length = pM.eval (negWord (unframe u)).length) &&
          VM (negWord (unframe u), dropFrame u) then
        unframe u
      else
        encQBF .top
    | true :: w =>
      if decide (e w = unframe w) && decide ((unframe w).length ≤ Nat.log 2 w.length) then
        unframe w
      else
        encQBF .top
  have hfComp : ComputableInPolyTime fFun encBits encBits := by
    have hnil : ComputableInPolyTime (fun z : List Bool => decide (z = [])) encBits encBool := by
      fun_prop
    have hhd : ComputableInPolyTime (fun z : List Bool => z.headD true) encBits encBool := by
      fun_prop
    have htl : ComputableInPolyTime (fun z : List Bool => z.tail) encBits encBits := by fun_prop
    have hunf : ComputableInPolyTime (fun z : List Bool => unframe z.tail) encBits encBits :=
      ComputableInPolyTime.unframe.comp htl
    have hdrop : ComputableInPolyTime (fun z : List Bool => dropFrame z.tail) encBits encBits :=
      ComputableInPolyTime.dropFrame.comp htl
    have hneg : ComputableInPolyTime (fun z : List Bool => negWord (unframe z.tail))
        encBits encBits := computableInPolyTime_negWord.comp hunf
    have hlen : ComputableInPolyTime
        (fun z : List Bool =>
          decide ((dropFrame z.tail).length = pM.eval (negWord (unframe z.tail)).length))
        encBits encBool :=
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits.comp hdrop)
        ((ComputableInPolyTime.unary_eval pM).comp (ComputableInPolyTime.length_bits.comp hneg))
    have hfalseB : ComputableInPolyTime
        (fun z : List Bool =>
          if decide ((dropFrame z.tail).length = pM.eval (negWord (unframe z.tail)).length) &&
              VM (negWord (unframe z.tail), dropFrame z.tail) then
            unframe z.tail
          else encQBF .top) encBits encBits :=
      (ComputableInPolyTime.bool_and' hlen (hVM.comp (hneg.prod hdrop))).ite' hunf
        (ComputableInPolyTime.const (encQBF .top))
    have heq_e : ComputableInPolyTime
        (fun z : List Bool => decide (e z.tail = unframe z.tail)) encBits encBool :=
      ComputableInPolyTime.decide_eq' (e.computable.comp htl) hunf
    have hlog : ComputableInPolyTime
        (fun z : List Bool => decide ((unframe z.tail).length ≤ Nat.log 2 z.tail.length))
        encBits encBool :=
      ComputableInPolyTime.unary_le.comp
        ((ComputableInPolyTime.length_bits.comp hunf).prod
          (ComputableInPolyTime.unary_log_two.comp (ComputableInPolyTime.length_bits.comp htl)))
    have htrueB : ComputableInPolyTime
        (fun z : List Bool =>
          if decide (e z.tail = unframe z.tail) &&
              decide ((unframe z.tail).length ≤ Nat.log 2 z.tail.length) then
            unframe z.tail
          else encQBF .top) encBits encBits :=
      (ComputableInPolyTime.bool_and' heq_e hlog).ite' hunf
        (ComputableInPolyTime.const (encQBF .top))
    have hcomb := hnil.ite' (ComputableInPolyTime.const (encQBF .top)) (hhd.ite' htrueB hfalseB)
    refine hcomb.of_enc_eq fun z => congrArg encBits ?_
    cases z with
    | nil => simp [fFun]
    | cons b u =>
      cases b
      · by_cases h1 : (dropFrame u).length = pM.eval (negWord (unframe u)).length <;>
          simp [fFun, h1]
      · by_cases h1 : e u = unframe u <;> by_cases h2 : (unframe u).length ≤ Nat.log 2 u.length <;>
          simp [fFun, h1, h2]
  have hfRange : Set.range fFun = BoolTAUT := by
    refine Set.Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨z, rfl⟩
      cases z with
      | nil => exact htop
      | cons b u =>
        cases b
        · dsimp only [fFun]
          split_ifs with h
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            have hC : negWord (unframe u) ∈ C := (hLM _).mpr ⟨dropFrame u, h.1, h.2⟩
            have hnsat : negWord (unframe u) ∉ BoolSAT := Set.disjoint_right.mp hdisj hC
            exact mem_BoolTAUT_of_negWord_notMem_BoolSAT hnsat
          · exact htop
        · dsimp only [fFun]
          split_ifs with h
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact h.1 ▸ e.mem u
          · exact htop
    · let w : List Bool := frame x ++ List.replicate (2 ^ pT'.eval x.length) false
      have hew : e w = x :=
        ProofSystem.exhaustive_frame_append_replicate Decoder.bits hVT' hLT' htop hx
      have hunfw : unframe w = x := unframe_frame_append _ _
      have hlogw : x.length ≤ Nat.log 2 w.length := by
        have hle1 : x.length ≤ pT'.eval x.length := by
          simp [pT', Polynomial.eval_add]
        have hle2 : 2 ^ pT'.eval x.length ≤ w.length := by
          simp [w]
        exact hle1.trans (Nat.le_log_of_pow_le (by decide) hle2)
      refine ⟨true :: w, ?_⟩
      simp [fFun, hew, hunfw, hlogw]
  refine ⟨⟨fFun, hfComp, hfRange⟩, ?_, ?_, rfl, ?_⟩
  · intro x y hy hVy
    simp [fFun, unframe_frame_append, dropFrame_frame_append, hy, hVy]
  · intro w
    dsimp only [fFun]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact Or.inr ⟨rfl, h.2⟩
    · exact Or.inl rfl
  · intro u
    dsimp only [fFun]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact Or.inr ⟨rfl, h.1, h.2⟩
    · exact Or.inl rfl

/-- If `NP = coNP` on binary strings, then `BoolSATᶜ` is `NP`-complete. -/
private theorem BoolSAT_compl_npComplete_of_NP_eq_coNP (heq : NP encBits = coNP encBits) :
    NPComplete encBits BoolSATᶜ := by
  have hmem : BoolSATᶜ ∈ NP encBits := by
    have hco : BoolSATᶜ ∈ coNP encBits := by
      rw [mem_coNP, compl_compl]
      exact BoolSAT_mem_NP
    exact heq ▸ hco
  refine ⟨hmem, fun α enc L hL => ?_⟩
  have h1 : PolyTimeReducible enc encBits L BoolSAT := BoolSAT_npComplete.2 enc L hL
  have hsat_co : BoolSAT ∈ coNP encBits := heq ▸ BoolSAT_mem_NP
  have h2 : PolyTimeReducible encBits encBits BoolSAT BoolSATᶜ := by
    have hsat_co_comp : coNPComplete encBits BoolSATᶜ := BoolSAT_npComplete.compl
    exact hsat_co_comp.2 encBits BoolSAT hsat_co
  exact h1.trans h2

/-- `Set.univ` is not `NP`-hard even under `IoPPolyReducible`. -/
private theorem not_NPHardIoPPoly_univ : ¬ NPHardIoPPoly encBits (Set.univ : Set (List Bool)) := by
  intro h
  have hemp : (∅ : Set (List Bool)) ∈ NP encBits := by
    refine ⟨0, fun _ => false, ComputableInPolyTime.const false, fun _ => by simp⟩
  obtain ⟨f, -, hf⟩ := h encBits ∅ hemp
  have hbad := (hf []).mpr trivial
  exact hbad

/-- `∅` is not `coNP`-hard under `PolyTimeReducible`. -/
private theorem not_coNPHard_empty : ¬ coNPHard encBits (∅ : Set (List Bool)) := by
  intro h
  have huniv : (Set.univ : Set (List Bool)) ∈ coNP encBits := by
    rw [mem_coNP, Set.compl_univ]
    exact ⟨0, fun _ => false, ComputableInPolyTime.const false, fun _ => by simp⟩
  obtain ⟨f, -, hf⟩ := h encBits Set.univ huniv
  exact (hf []).mp trivial

/-! ### Section 3.1: Length-Increasing Polynomial-Time Reducibility (Theorem 8) -/

private lemma disjoint_preimage_of_reduction {A B : Set (List Bool)} {f : List Bool → List Bool}
    (hdisj : Disjoint A B) (hfa : ∀ x, x ∈ BoolSAT ↔ f x ∈ A) :
    Disjoint BoolSAT (f ⁻¹' B) := by
  rw [Set.disjoint_left]
  intro x hx hxB'
  exact Set.disjoint_left.mp hdisj ((hfa x).mp hx) hxB'

/-- **Theorem 8** (Dose–Glaßer, Section 3.1): the following three statements are equivalent:
1. For all `B ∈ NP` disjoint from `BoolSAT`, `BoolSAT ∪ B` is `≤_{m,li}^p`-complete for `NP`.
2. For all disjoint `A, B ∈ NPC_{m,li}^p`, `A ∪ B` is `≤_{m,li}^p`-complete for `NP`.
3. For every proof system `f` for `BoolTAUT` and polynomial `q`, `hardSet f q` is p-producible. -/
theorem theorem_8_tfae :
    List.TFAE [
      (∀ B ∈ NP encBits, Disjoint BoolSAT B → NPCompleteLengthIncreasing encBits (BoolSAT ∪ B)),
      (∀ A B : Set (List Bool), NPCompleteLengthIncreasing encBits A →
        NPCompleteLengthIncreasing encBits B → Disjoint A B →
        NPCompleteLengthIncreasing encBits (A ∪ B)),
      (∀ (f : ProofSystem encBits BoolTAUT) (q : Polynomial ℕ),
        IsPProducible encBits (hardSet f q))
    ] := by
  tfae_have 1 → 2 := by
    intro h1 A B hA hB hdisj
    obtain ⟨f, hf, hflen, hfa⟩ := hA.2 encBits BoolSAT BoolSAT_mem_NP
    let B' : Set (List Bool) := f ⁻¹' B
    have hB' : B' ∈ NP encBits :=
      PolyTimeReducible.mem_NP ⟨f, hf, fun _ => Iff.rfl⟩ hB.1
    have hcomp := h1 B' hB' (disjoint_preimage_of_reduction hdisj hfa)
    refine ⟨NP_union hA.1 hB.1,
      NPHardLengthIncreasing.trans hcomp.2 ⟨f, hf, hflen, fun x => ?_⟩⟩
    simp only [Set.mem_union, B', Set.mem_preimage, hfa x]
  tfae_have 2 → 3 := by
    intro h2 f q
    let B := shortNegProofSet f q
    have hB : B ∈ NP encBits := shortNegProofSet_mem_NP f q
    have hdisj : Disjoint BoolSAT B := disjoint_BoolSAT_shortNegProofSet f q
    let A' := taggedUnion BoolSAT B
    let B' := taggedUnion B BoolSAT
    have hA'_comp : NPCompleteLengthIncreasing encBits A' := by
      refine ⟨taggedUnion_mem_NP BoolSAT_mem_NP hB,
        NPHardLengthIncreasing.trans BoolSAT_npCompleteLengthIncreasing.2
        ⟨fun w => false :: w, by fun_prop, fun w => by simp, fun w => by simp [A', taggedUnion]⟩⟩
    have hB'_comp : NPCompleteLengthIncreasing encBits B' := by
      refine ⟨taggedUnion_mem_NP hB BoolSAT_mem_NP,
        NPHardLengthIncreasing.trans BoolSAT_npCompleteLengthIncreasing.2
        ⟨fun w => true :: w, by fun_prop, fun w => by simp, fun w => by simp [B', taggedUnion]⟩⟩
    have hdisj' : Disjoint A' B' := by
      rw [Set.disjoint_left]
      intro w hwA hwB
      cases w with
      | nil => exact hwA
      | cons b u =>
        cases b
        · exact Set.disjoint_left.mp hdisj hwA hwB
        · exact Set.disjoint_left.mp hdisj hwB hwA
    have hunion := h2 A' B' hA'_comp hB'_comp hdisj'
    obtain ⟨h₀, hh₀, hh₀len, hh₀mem⟩ := hunion.2 encBits BoolSAT BoolSAT_mem_NP
    let h₁ : List Bool → List Bool := fun x => (h₀ x).tail
    have hh₁ : ComputableInPolyTime h₁ encBits encBits :=
      (by fun_prop : ComputableInPolyTime List.tail encBits encBits).comp hh₀
    have hh₁len : ∀ x, x.length ≤ (h₁ x).length := by
      intro x
      have hgt := hh₀len x
      simp only [encBits_apply] at hgt
      have hne : h₀ x ≠ [] := List.ne_nil_of_length_pos (by omega)
      have htl : (h₀ x).tail.length + 1 = (h₀ x).length := by
        cases h : h₀ x with
        | nil => exact absurd h hne
        | cons b u => simp
      simp only [h₁]
      omega
    have hh₁mem : ∀ x, x ∈ BoolSAT ↔ h₁ x ∈ BoolSAT ∪ B := by
      intro x
      rw [hh₀mem x]
      have hgt := hh₀len x
      simp only [encBits_apply] at hgt
      cases h : h₀ x with
      | nil => simp [h] at hgt
      | cons b u =>
        cases b <;> simp [h₁, h, A', B', taggedUnion, or_comm]
    let g : List Bool → List Bool := fun x => negWord (h₁ (andNegWord x))
    have hg : ComputableInPolyTime g encBits encBits :=
      computableInPolyTime_negWord.comp (hh₁.comp computableInPolyTime_andNegWord)
    refine ⟨g, hg, fun x => ?_⟩
    have hnot : h₁ (andNegWord x) ∉ BoolSAT ∪ B := by
      rw [← hh₁mem]
      exact andNegWord_notMem_BoolSAT x
    have hlen : x.length ≤ (g x).length := by
      have h1 := length_lt_andNegWord x
      have h2 := hh₁len (andNegWord x)
      have h3 := length_lt_negWord (h₁ (andNegWord x))
      simp only [g]
      omega
    refine ⟨hlen, negWord_mem_BoolTAUT_iff.mpr fun hsat => hnot (Or.inl hsat),
      fun y hylen hfy => ?_⟩
    exact hnot (Or.inr ⟨y, hylen, hfy⟩)
  tfae_have 3 → 1 := by
    intro h3 B hB hdisj
    let B' := orPadSet B
    have hB' : B' ∈ NP encBits := orPadSet_mem_NP hB
    have hdisj' : Disjoint BoolSAT B' := disjoint_BoolSAT_orPadSet hdisj
    obtain ⟨pM, VM, hVM, hLM⟩ := hB'
    obtain ⟨f, hf_acc, -, -, -⟩ := combinedTautProofSystem hdisj' hVM hLM
    obtain ⟨q', hq'⟩ := computableInPolyTime_negWord.exists_polynomial_eval_length_le pM
    let r : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + q'
    obtain ⟨g, hg, hgprod⟩ := h3 f r
    let h : List Bool → List Bool := fun x => orWord (negWord (g x)) x
    have hh : ComputableInPolyTime h encBits encBits :=
      (computableInPolyTime_orWord.comp
        ((computableInPolyTime_negWord.comp hg).prod ComputableInPolyTime.id')).of_enc_eq
          fun _ => rfl
    refine ⟨NP_union BoolSAT_mem_NP hB,
      NPHardLengthIncreasing.trans BoolSAT_npCompleteLengthIncreasing.2
      ⟨h, hh, fun x => length_lt_orWord_right (negWord (g x)) x, fun x => ?_⟩⟩
    have hgx := (hgprod x).2
    have hgx_len := (hgprod x).1
    simp only [encBits_apply] at hgx_len
    have hneg_nsat : negWord (g x) ∉ BoolSAT :=
      negWord_notMem_BoolSAT_of_mem_BoolTAUT hgx.1
    constructor
    · intro hx
      exact Or.inl (orWord_mem_BoolSAT_iff.mpr (Or.inr hx))
    · rintro (hsat | hmemB)
      · exact (orWord_mem_BoolSAT_iff.mp hsat).resolve_left hneg_nsat
      · exfalso
        have hxle : x.length ≤ (negWord (g x)).length :=
          hgx_len.trans (length_lt_negWord (g x)).le
        have hB'mem : negWord (g x) ∈ B' := Or.inr ⟨x, hxle, hmemB⟩
        obtain ⟨z, hzlen, hVz⟩ := (hLM (negWord (g x))).mp hB'mem
        let π : List Bool := false :: (frame (g x) ++ z)
        have hfπ : f π = g x := hf_acc (g x) z hzlen hVz
        have hπlen : π.length ≤ r.eval (g x).length := by
          have hfl : (frame (g x)).length = 2 * (g x).length + 1 := by
            simp [frame, List.length_flatMap]; omega
          have hzle := hq' (g x)
          simp only [encBits_apply] at hzlen hzle
          simp only [π, List.length_cons, List.length_append, hfl, r, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega
        exact hgx.2 π hπlen hfπ
  tfae_finish

/-! ### Section 3.2: Polynomial-Time Reducibility (Theorem 9) -/

/-- **Theorem 9** (Dose–Glaßer, Section 3.2): the following four statements are equivalent
(with condition 3 being the hypothesis `H_union`):
1. For all `B ∈ NP` disjoint from `BoolSAT`, `BoolSAT ∪ B` is `≤_m^p`-complete for `NP`.
2. For all disjoint `A, B ∈ NPC_m^p`, `A ∪ B` is `≤_m^p`-complete for `NP`.
3. For all `A ∈ NPC_m^p` and `B ∈ NP` disjoint from `A`, `A ∪ B` is `≤_m^p`-complete for `NP`.
4. For every proof system `f` for `BoolTAUT` and polynomial `q`, `hardSet f q` is `≤_m^p`-complete
   for `coNP`. -/
theorem theorem_9_tfae :
    List.TFAE [
      (∀ B ∈ NP encBits, Disjoint BoolSAT B → NPComplete encBits (BoolSAT ∪ B)),
      (∀ A B : Set (List Bool), NPComplete encBits A → NPComplete encBits B →
        Disjoint A B → NPComplete encBits (A ∪ B)),
      (∀ A B : Set (List Bool), NPComplete encBits A → B ∈ NP encBits →
        Disjoint A B → NPComplete encBits (A ∪ B)),
      (∀ (f : ProofSystem encBits BoolTAUT) (q : Polynomial ℕ),
        coNPComplete encBits (hardSet f q))
    ] := by
  tfae_have 1 → 3 := by
    intro h1 A B hA hB hdisj
    obtain ⟨f, hf, hfa⟩ := hA.2 encBits BoolSAT BoolSAT_mem_NP
    let B' : Set (List Bool) := f ⁻¹' B
    have hB' : B' ∈ NP encBits :=
      PolyTimeReducible.mem_NP ⟨f, hf, fun _ => Iff.rfl⟩ hB
    have hcomp := h1 B' hB' (disjoint_preimage_of_reduction hdisj hfa)
    refine ⟨NP_union hA.1 hB, hcomp.2.trans ⟨f, hf, fun x => ?_⟩⟩
    simp only [Set.mem_union, B', Set.mem_preimage, hfa x]
  tfae_have 3 → 2 := fun h3 A B hA hB hdisj => h3 A B hA hB.1 hdisj
  tfae_have 2 → 1 := by
    intro h2 B hB hdisj
    -- First show `NP ≠ coNP`, hence `BoolSAT ∪ B ≠ univ`.
    have hne_co : NP encBits ≠ coNP encBits := by
      intro heq
      have hcomp := BoolSAT_compl_npComplete_of_NP_eq_coNP heq
      have huniv := h2 BoolSAT BoolSATᶜ BoolSAT_npComplete hcomp disjoint_compl_right
      rw [Set.union_compl_self] at huniv
      have hemp : (∅ : Set (List Bool)) ∈ NP encBits :=
        ⟨0, fun _ => false, ComputableInPolyTime.const false, fun _ => by simp⟩
      obtain ⟨f, -, hf⟩ := huniv.2 encBits ∅ hemp
      exact (hf []).mpr trivial
    have hne_univ : ∃ z₀ : List Bool, z₀ ∉ BoolSAT ∪ B := by
      by_contra hall
      push Not at hall
      have hcompl_eq : BoolSATᶜ = B := by
        ext x
        constructor
        · intro hx
          exact (hall x).resolve_left hx
        · intro hxB hxS
          exact Set.disjoint_left.mp hdisj hxS hxB
      have hsat_co : BoolSAT ∈ coNP encBits := by
        rw [mem_coNP, hcompl_eq]
        exact hB
      apply hne_co
      refine Set.Subset.antisymm (fun L hL => ?_) (fun L hL => ?_)
      · rw [mem_coNP]
        have hred := BoolSAT_npComplete.2 encBits L hL
        exact hred.compl.mem_NP (mem_coNP.mp hsat_co)
      · have hco_comp : coNPComplete encBits BoolSATᶜ := BoolSAT_npComplete.compl
        have hred := hco_comp.2 encBits L hL
        exact hred.mem_NP (hcompl_eq ▸ hB)
    obtain ⟨z₀, hz₀⟩ := hne_univ
    let A' := taggedUnion BoolSAT B
    let B' := taggedUnion B BoolSAT
    have hA'_comp : NPComplete encBits A' :=
      ⟨taggedUnion_mem_NP BoolSAT_mem_NP hB, BoolSAT_npComplete.2.trans
        ⟨fun w => false :: w, by fun_prop, fun w => by simp [A', taggedUnion]⟩⟩
    have hB'_comp : NPComplete encBits B' :=
      ⟨taggedUnion_mem_NP hB BoolSAT_mem_NP, BoolSAT_npComplete.2.trans
        ⟨fun w => true :: w, by fun_prop, fun w => by simp [B', taggedUnion]⟩⟩
    have hdisj' : Disjoint A' B' := by
      rw [Set.disjoint_left]
      intro w hwA hwB
      cases w with
      | nil => exact hwA
      | cons b u =>
        cases b
        · exact Set.disjoint_left.mp hdisj hwA hwB
        · exact Set.disjoint_left.mp hdisj hwB hwA
    have hunion := h2 A' B' hA'_comp hB'_comp hdisj'
    have hred : PolyTimeReducible encBits encBits (A' ∪ B') (BoolSAT ∪ B) := by
      refine ⟨fun w => if w = [] then z₀ else w.tail, ?_, fun w => ?_⟩
      · have hnil : ComputableInPolyTime (fun w : List Bool => decide (w = []))
            encBits encBool := by fun_prop
        have htl : ComputableInPolyTime (fun w : List Bool => w.tail) encBits encBits := by
          fun_prop
        exact (hnil.ite' (ComputableInPolyTime.const z₀) htl).of_enc_eq fun w =>
          congrArg encBits (by simp)
      · cases w with
        | nil => simp [A', B', taggedUnion, hz₀]
        | cons b u => cases b <;> simp [A', B', taggedUnion, or_comm]
    exact ⟨NP_union BoolSAT_mem_NP hB, hunion.2.trans hred⟩
  tfae_have 1 → 4 := by
    intro h1 f q
    have hmem : hardSet f q ∈ coNP encBits := hardSet_mem_coNP BoolTAUT_mem_coNP f q
    let B := shortNegProofSet f q
    have hcomp := (h1 B (shortNegProofSet_mem_NP f q) (disjoint_BoolSAT_shortNegProofSet f q)).compl
    refine ⟨hmem, hcomp.2.trans ⟨negWord, computableInPolyTime_negWord, fun x => ?_⟩⟩
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, mem_hardSet, B, shortNegProofSet,
      Set.mem_ofPred_eq, not_exists, not_and, encBits_apply]
    rw [negWord_mem_BoolTAUT_iff]
  tfae_have 4 → 1 := by
    intro h4 B hB hdisj
    -- First show `NP ≠ coNP`, hence `(BoolSAT ∪ B)ᶜ` is nonempty.
    have hne_co : NP encBits ≠ coNP encBits := by
      intro heq
      obtain ⟨f', q', hq'⟩ := NP_eq_coNP_iff_exists_polynomiallyBounded_BoolTAUT.mp heq
      have hemp : hardSet f' q' = ∅ := by
        ext x
        simp only [mem_hardSet, Set.mem_empty_iff_false, iff_false, not_and, not_forall, not_not]
        intro hx
        obtain ⟨π, hπ, hπlen⟩ := hq' x hx
        exact ⟨π, hπlen, hπ⟩
      have hcomp := h4 f' q'
      rw [hemp] at hcomp
      exact not_coNPHard_empty hcomp.2
    have hne_compl : ∃ z₀ : List Bool, z₀ ∈ (BoolSAT ∪ B)ᶜ := by
      by_contra hall
      push Not at hall
      have hcompl_eq : BoolSATᶜ = B := by
        ext x
        constructor
        · intro hx
          have hmem : x ∈ BoolSAT ∪ B := by
            by_contra hn; exact hall x hn
          exact hmem.resolve_left hx
        · intro hxB hxS
          exact Set.disjoint_left.mp hdisj hxS hxB
      have hsat_co : BoolSAT ∈ coNP encBits := by
        rw [mem_coNP, hcompl_eq]; exact hB
      apply hne_co
      refine Set.Subset.antisymm (fun L hL => ?_) (fun L hL => ?_)
      · rw [mem_coNP]
        exact (BoolSAT_npComplete.2 encBits L hL).compl.mem_NP (mem_coNP.mp hsat_co)
      · exact (BoolSAT_npComplete.compl.2 encBits L hL).mem_NP (hcompl_eq ▸ hB)
    obtain ⟨z₀, hz₀⟩ := hne_compl
    have htop_sat : encQBF .top ∈ BoolSAT := ⟨.top, by simp, ⟨fun _ => true, rfl⟩, rfl⟩
    have ⟨pM, VM, hVM, hLM⟩ := hB
    obtain ⟨f, hf_acc, hf_true, hf_nil, hf_false⟩ := combinedTautProofSystem hdisj hVM hLM
    obtain ⟨q', hq'⟩ := computableInPolyTime_negWord.exists_polynomial_eval_length_le pM
    let q : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + q'
    have hf_hard := h4 f q
    obtain ⟨N₀, hN₀⟩ := exists_forall_eval_lt_two_pow q
    let N : ℕ := max N₀ ((encQBF .top).length + 1)
    -- For all `x` of length `≥ N`, `x ∈ hardSet f q ↔ negWord x ∈ (BoolSAT ∪ B)ᶜ`.
    have hlong : ∀ x : List Bool, N ≤ x.length →
        (x ∈ hardSet f q ↔ negWord x ∈ (BoolSAT ∪ B)ᶜ) := by
      intro x hxN
      have hxne : x ≠ encQBF .top := by
        intro heq
        have : x.length = (encQBF .top).length := congrArg List.length heq
        omega
      have hqlt : q.eval x.length < 2 ^ x.length := hN₀ x.length (le_trans (le_max_left _ _) hxN)
      constructor
      · intro hxh
        rw [Set.mem_compl_iff, Set.mem_union, not_or]
        refine ⟨negWord_notMem_BoolSAT_of_mem_BoolTAUT hxh.1, fun hBmem => ?_⟩
        obtain ⟨y, hylen, hVy⟩ := (hLM (negWord x)).mp hBmem
        let π : List Bool := false :: (frame x ++ y)
        have hfl : (frame x).length = 2 * x.length + 1 := by
          simp [frame, List.length_flatMap]; omega
        have hyle := hq' x
        simp only [encBits_apply] at hylen hyle
        have hπlen : π.length ≤ q.eval x.length := by
          simp only [π, List.length_cons, List.length_append, hfl, q, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega
        exact hxh.2 π hπlen (hf_acc x y hylen hVy)
      · intro hnot
        rw [Set.mem_compl_iff, Set.mem_union, not_or] at hnot
        refine ⟨mem_BoolTAUT_of_negWord_notMem_BoolSAT hnot.1, fun π hπlen hfπ => ?_⟩
        cases π with
        | nil =>
          rw [hf_nil] at hfπ
          exact hxne hfπ.symm
        | cons b u =>
          cases b
          · rcases hf_false u with htop' | ⟨hunf, hdrop, hVu⟩
            · rw [htop'] at hfπ
              exact hxne hfπ.symm
            · have hux : unframe u = x := hunf.symm.trans hfπ
              rw [hux] at hdrop hVu
              exact hnot.2 ((hLM (negWord x)).mpr ⟨dropFrame u, hdrop, hVu⟩)
          · rcases hf_true u with htop' | ⟨hunf, hlog⟩
            · rw [htop'] at hfπ
              exact hxne hfπ.symm
            · have hux : unframe u = x := hunf.symm.trans hfπ
              rw [hux] at hlog
              have hpow : 2 ^ x.length ≤ u.length := by
                have hpos : u.length ≠ 0 := by
                  intro h0
                  have : x.length = 0 := by
                    simp [h0] at hlog; simp [hlog]
                  omega
                exact Nat.pow_log_le_self 2 hpos |> le_trans (Nat.pow_le_pow_right (by decide) hlog)
              simp only [List.length_cons, encBits_apply] at hπlen
              omega
    -- Collect the finite table of small words (`length < N`) in `hardSet f q`.
    classical
    let allSmall : List (List Bool) := (List.range N).flatMap BitString.enumList
    let smallHard : List (List Bool) := allSmall.filter (fun w => decide (w ∈ hardSet f q))
    have hmem_small : ∀ x : List Bool, x.length < N → (x ∈ smallHard ↔ x ∈ hardSet f q) := by
      intro x hx
      simp only [smallHard, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
      intro _
      simp only [allSmall, List.mem_flatMap, List.mem_range]
      exact ⟨x.length, hx, BitString.mem_enumList.mpr rfl⟩
    let r : List Bool → List Bool := fun x =>
      if x.length < N then (if smallHard.contains x then z₀ else encQBF .top) else negWord x
    have hr : ComputableInPolyTime r encBits encBits := by
      have hlt : ComputableInPolyTime (fun x : List Bool => decide (x.length < N))
          encBits encBool := by fun_prop
      have hcont : ComputableInPolyTime (fun x : List Bool => smallHard.contains x)
          encBits encBool := by fun_prop
      exact (hlt.ite' (hcont.ite' (ComputableInPolyTime.const z₀)
        (ComputableInPolyTime.const (encQBF .top))) computableInPolyTime_negWord).of_enc_eq
          fun x => congrArg encBits (by simp [r])
    have hred : PolyTimeReducible encBits encBits (hardSet f q) (BoolSAT ∪ B)ᶜ := by
      refine ⟨r, hr, fun x => ?_⟩
      by_cases hx : x.length < N
      · simp only [r, hx, ↓reduceIte]
        by_cases hxs : x ∈ hardSet f q
        · have hct : smallHard.contains x = true :=
            List.contains_iff_mem.mpr ((hmem_small x hx).mpr hxs)
          simp only [hct, ↓reduceIte]
          exact ⟨fun _ => hz₀, fun _ => hxs⟩
        · have hct : smallHard.contains x = false := by
            rw [Bool.eq_false_iff]
            intro hc
            exact hxs ((hmem_small x hx).mp (List.contains_iff_mem.mp hc))
          simp only [hct, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun h => absurd h hxs, fun h => absurd (Or.inl htop_sat) h⟩
      · simp only [r, hx, ↓reduceIte]
        exact hlong x (Nat.le_of_not_lt hx)
    have hcompl_comp : coNPComplete encBits (BoolSAT ∪ B)ᶜ :=
      ⟨by rw [mem_coNP, compl_compl]; exact NP_union BoolSAT_mem_NP hB,
        hf_hard.2.trans hred⟩
    have hunion_comp := hcompl_comp.compl
    simpa [compl_compl] using hunion_comp
  tfae_finish

/-! ### Section 3.3: Infinitely Often `P/poly` Reducibility (Theorem 10) -/

/-- **Theorem 10** (Dose–Glaßer, Section 3.3): the following three statements are equivalent:
1. For all `B ∈ NP` disjoint from `BoolSAT`, `BoolSAT ∪ B` is `≤_m^{io-p/poly}`-complete for `NP`.
2. For all disjoint `A, B ∈ NPC_m^p`, `A ∪ B` is `≤_m^{io-p/poly}`-complete for `NP`.
3. `NP ≠ coNP` (on binary strings, equivalently no propositional proof system is polynomially
   bounded). -/
theorem theorem_10_tfae :
    List.TFAE [
      (∀ B ∈ NP encBits, Disjoint BoolSAT B → NPCompleteIoPPoly encBits (BoolSAT ∪ B)),
      (∀ A B : Set (List Bool), NPComplete encBits A → NPComplete encBits B →
        Disjoint A B → NPCompleteIoPPoly encBits (A ∪ B)),
      (NP encBits ≠ coNP encBits)
    ] := by
  tfae_have 1 → 2 := by
    intro h1 A B hA hB hdisj
    obtain ⟨f, hf, hfa⟩ := hA.2 encBits BoolSAT BoolSAT_mem_NP
    let B' : Set (List Bool) := f ⁻¹' B
    have hB' : B' ∈ NP encBits := PolyTimeReducible.mem_NP ⟨f, hf, fun _ => Iff.rfl⟩ hB.1
    have hcomp := h1 B' hB' (disjoint_preimage_of_reduction hdisj hfa)
    refine ⟨NP_union hA.1 hB.1, fun α enc L hL => ?_⟩
    exact (hcomp.2 enc L hL).trans_polyTime ⟨f, hf, fun x => by
      simp only [Set.mem_union, B', Set.mem_preimage, hfa x]⟩
  tfae_have 2 → 3 := by
    intro h2 heq
    have hcomp := BoolSAT_compl_npComplete_of_NP_eq_coNP heq
    have huniv := h2 BoolSAT BoolSATᶜ BoolSAT_npComplete hcomp disjoint_compl_right
    rw [Set.union_compl_self] at huniv
    exact not_NPHardIoPPoly_univ huniv.2
  tfae_have 3 → 1 := by
    classical
    intro hne B hB hdisj
    refine ⟨NP_union BoolSAT_mem_NP hB, fun α enc L hL => ?_⟩
    let B' := orPadSet B
    have hB' : B' ∈ NP encBits := orPadSet_mem_NP hB
    have hdisj' : Disjoint BoolSAT B' := disjoint_BoolSAT_orPadSet hdisj
    -- `(BoolSAT ∪ B')ᶜ` must be infinite; otherwise `BoolSATᶜ ∈ NP` and `NP = coNP`.
    have hinf : ∀ M : ℕ, ∃ u : List Bool, M ≤ u.length ∧ u ∈ (BoolSAT ∪ B')ᶜ := by
      intro M
      by_contra hall
      push Not at hall
      let allSmall : List (List Bool) := (List.range M).flatMap BitString.enumList
      let finCompl : List (List Bool) := allSmall.filter (fun w => decide (w ∈ (BoolSAT ∪ B')ᶜ))
      have hfin_mem_NP : (BoolSAT ∪ B')ᶜ ∈ NP encBits := by
        refine ⟨0, fun aw => finCompl.contains aw.1,
          (by fun_prop : ComputableInPolyTime (fun aw : List Bool × List Bool =>
            finCompl.contains aw.1) (encPair encBits encBits) encBool), fun w => ?_⟩
        simp only [Polynomial.eval_zero, List.length_eq_zero_iff, exists_eq_left,
          List.contains_iff_mem, finCompl, List.mem_filter, decide_eq_true_eq]
        refine ⟨fun hw => ⟨?_, hw⟩, And.right⟩
        have hlt : w.length < M := by
          by_contra hge
          exact hall w (Nat.le_of_not_lt hge) hw
        simp only [allSmall, List.mem_flatMap, List.mem_range]
        exact ⟨w.length, hlt, BitString.mem_enumList.mpr rfl⟩
      have hsat_compl : BoolSATᶜ = B' ∪ (BoolSAT ∪ B')ᶜ := by
        ext x
        constructor
        · intro hx
          by_cases h : x ∈ B'
          · exact Or.inl h
          · exact Or.inr (by simp [hx, h])
        · rintro (h | h)
          · exact Set.disjoint_right.mp hdisj' h
          · exact fun hx => h (Or.inl hx)
      have hsat_co : BoolSAT ∈ coNP encBits := by
        rw [mem_coNP, hsat_compl]
        exact NP_union hB' hfin_mem_NP
      apply hne
      refine Set.Subset.antisymm (fun S hS => ?_) (fun S hS => ?_)
      · rw [mem_coNP]
        exact (BoolSAT_npComplete.2 encBits S hS).compl.mem_NP (mem_coNP.mp hsat_co)
      · exact (BoolSAT_npComplete.compl.2 encBits S hS).mem_NP (mem_coNP.mp hsat_co)
    obtain ⟨u₀, -, hu₀⟩ := hinf 0
    have hu₀_not : u₀ ∉ BoolSAT ∪ B := fun h =>
      hu₀ (h.elim Or.inl fun hBmem => Or.inr (Or.inl hBmem))
    have htop_sat : encQBF .top ∈ BoolSAT := ⟨.top, by simp, ⟨fun _ => true, rfl⟩, rfl⟩
    obtain ⟨r, hr, hrmem⟩ := BoolSAT_npComplete.2 enc L hL
    obtain ⟨c, d, hrlen⟩ := hr.polyBounded_length.exists_le
    -- Strictly increasing polynomial bounding `(r a).length`.
    let p : Polynomial ℕ := Polynomial.C (c + 1) * (Polynomial.X + 1) ^ (d + 1)
    have hp_bound : ∀ a : α, (r a).length ≤ p.eval (enc a).length := by
      intro a
      have h1 := hrlen a
      simp only [encBits_apply] at h1
      have hpow : ((enc a).length + 1) ^ d ≤ ((enc a).length + 1) ^ (d + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d)
      have hmul : c * ((enc a).length + 1) ^ d ≤ (c + 1) * ((enc a).length + 1) ^ (d + 1) :=
        Nat.mul_le_mul (Nat.le_succ c) hpow
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      exact h1.trans hmul
    have hp_strict : ∀ n, p.eval n < p.eval (n + 1) := by
      intro n
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have hlt : (n + 1) ^ (d + 1) < (n + 1 + 1) ^ (d + 1) :=
        Nat.pow_lt_pow_left (by omega) (Nat.succ_ne_zero d)
      exact Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos c)
    have hp_unbdd : ∀ M, ∃ n, M < p.eval n := by
      intro M
      refine ⟨M + 1, ?_⟩
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have h1 : M + 1 + 1 ≤ (M + 1 + 1) ^ (d + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero d) _
      have h2 : (M + 1 + 1) ^ (d + 1) ≤ (c + 1) * (M + 1 + 1) ^ (d + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos c)
      omega
    -- Good lengths: lengths `n` having a witness `u ∈ (BoolSAT ∪ B')ᶜ` in `[p(n), p(n+1)]`.
    let Good (n : ℕ) : Prop :=
      ∃ u : List Bool, u ∈ (BoolSAT ∪ B')ᶜ ∧ p.eval n ≤ u.length ∧ u.length ≤ p.eval (n + 1)
    have hgood_inf : ∀ N : ℕ, ∃ n ≥ N, Good n := by
      intro N
      obtain ⟨u, hulen, hu⟩ := hinf (p.eval N)
      have hex : ∃ k, u.length < p.eval k := hp_unbdd u.length
      let k := Nat.find hex
      have hk_gt : u.length < p.eval k := Nat.find_spec hex
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0] at hk_gt
        have hle : p.eval 0 ≤ p.eval N := p.eval_mono (Nat.zero_le N)
        omega
      let n := k - 1
      have hn_succ : n + 1 = k := Nat.sub_add_cancel hk_pos
      have hn_le : p.eval n ≤ u.length := by
        have hlt : n < k := by omega
        exact Nat.le_of_not_lt (Nat.find_min hex hlt)
      have hn_ge : N ≤ n := by
        by_contra hlt
        have hle1 : n + 1 ≤ N := by omega
        have hle2 : p.eval (n + 1) ≤ p.eval N := p.eval_mono hle1
        rw [hn_succ] at hle2
        omega
      refine ⟨n, hn_ge, u, hu, hn_le, by rw [hn_succ]; exact hk_gt.le⟩
    -- Advice function `h : ℕ → List Bool` bounded by `p(n + 1)`.
    let h : ℕ → List Bool := fun n =>
      if hG : Good n then Classical.choose hG else []
    have hh_len : ∀ n, (h n).length ≤ (p.comp (Polynomial.X + 1)).eval n := by
      intro n
      simp only [h, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      split_ifs with hG
      · exact (Classical.choose_spec hG).2.2
      · simp
    let g : α × List Bool → List Bool := fun p => orWord p.2 (r p.1)
    have hg : ComputableInPolyTime g (encPair enc encBits) encBits :=
      (computableInPolyTime_orWord.comp
        ((ComputableInPolyTime.snd enc encBits).prod
          (hr.comp (ComputableInPolyTime.fst enc encBits)))).of_enc_eq fun _ => rfl
    let f' : α → List Bool := fun a => g (a, h (enc a).length)
    have hf'_mem : f' ∈ FPPoly enc encBits := ⟨g, h, p.comp (Polynomial.X + 1), hg, hh_len,
      fun _ => rfl⟩
    let f : α → List Bool := fun a =>
      if Good (enc a).length then f' a else if a ∈ L then encQBF .top else u₀
    refine ⟨f, ⟨f', hf'_mem, fun N => ?_⟩, fun a => ?_⟩
    · obtain ⟨n, hn, hGn⟩ := hgood_inf N
      exact ⟨n, hn, fun a ha => by simp only [f, ha, hGn, ↓reduceIte]⟩
    · by_cases hG : Good (enc a).length
      · have hfa : f a = orWord (Classical.choose hG) (r a) := by
          simp only [f, hG, ↓reduceIte, f', g, h, ↓reduceDIte]
        rw [hfa]
        have hspec := Classical.choose_spec hG
        set u := Classical.choose hG
        have hu_nsat : u ∉ BoolSAT := fun hs => hspec.1 (Or.inl hs)
        have hralen : (r a).length ≤ u.length := (hp_bound a).trans hspec.2.1
        constructor
        · intro ha
          exact Or.inl (orWord_mem_BoolSAT_iff.mpr (Or.inr ((hrmem a).mp ha)))
        · rintro (hsat | hBmem)
          · exact (hrmem a).mpr ((orWord_mem_BoolSAT_iff.mp hsat).resolve_left hu_nsat)
          · exfalso
            exact hspec.1 (Or.inr (Or.inr ⟨r a, hralen, hBmem⟩))
      · have hfa : f a = if a ∈ L then encQBF .top else u₀ := by
          simp only [f, hG, ↓reduceIte]
        rw [hfa]
        by_cases ha : a ∈ L
        · simp only [ha, ↓reduceIte, true_iff]
          exact Or.inl htop_sat
        · simp only [ha, ↓reduceIte, false_iff]
          exact hu₀_not
  tfae_finish

/-! ### Hierarchy between Subsections 3.1, 3.2, and 3.3 -/

/-- Subsection 3.1 implies Subsection 3.2 (`H_union`). -/
theorem section3_1_imp_section3_2
    (h : ∀ B ∈ NP encBits, Disjoint BoolSAT B → NPCompleteLengthIncreasing encBits (BoolSAT ∪ B)) :
    ∀ B ∈ NP encBits, Disjoint BoolSAT B → NPComplete encBits (BoolSAT ∪ B) := fun B hB hdisj =>
  let hcomp := h B hB hdisj
  ⟨hcomp.1, fun _ enc L hL => (hcomp.2 enc L hL).polyTimeReducible⟩

/-- Subsection 3.2 (`H_union`) implies Subsection 3.3 (`NP ≠ coNP`). -/
theorem section3_2_imp_section3_3
    (h : ∀ B ∈ NP encBits, Disjoint BoolSAT B → NPComplete encBits (BoolSAT ∪ B)) :
    NP encBits ≠ coNP encBits := by
  have h10 := theorem_10_tfae.out 1 3
  refine h10.mp fun B hB hdisj => ?_
  have h9 := h B hB hdisj
  refine ⟨h9.1, fun α enc L hL => ?_⟩
  obtain ⟨f, hf, hmem⟩ := h9.2 enc L hL
  refine ⟨f, ⟨f, ⟨fun p => f p.1, fun _ => [], 0,
    hf.comp (ComputableInPolyTime.fst enc encBits), fun _ => by simp, fun _ => rfl⟩,
    fun N => ⟨N, le_refl N, fun _ _ => rfl⟩⟩, hmem⟩

end Papers.lipics_stacs_2020_9
