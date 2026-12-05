module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marshall Ball, Elette Boyle, Akshay Degwekar,
   Apoorvaa Deshpande, Alon Rosen, Vinod Vaikuntanathan, and Prashant Nalini Vasudevan,
   "Cryptography from information loss", lipics-itcs-2020-81, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2020.81. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2020_81.Basic
import Papers.lipics_itcs_2020_81.OWFExtraction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collision-Resistant Hash Functions from Compressing Reductions (Section 5)

This module proves **Theorem 32** and **Corollary 33** (both parts) of Section 5:
any perfect compressing reduction from `OR_m ∘ L`, `MAJ_m ∘ L`, or `AND_m ∘ L` to a promise
problem `L'` combined with strong one-sided average-case hardness (with perfect sampling) yields a
non-uniform collision-resistant hash function family (`CRHFExists`).

## Main results

* `theorem32_of_bound`: General collision-resistant hash construction for any `t`-compressing
  perfect `OR_m`-reduction with `t n + 1 < m n`.
* `theorem32`: **Theorem 32** (`t n = m n / 100`, `100 < m n`).
* `corollary33_maj`: **Corollary 33 (Part 1)** for compressing `MAJ_m`-reductions.
* `corollary33_and`: **Corollary 33 (Part 2)** for compressing `AND_m`-reductions on `Lᶜ`.
-/

open Filter Topology
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF
open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability Cslib.ProbComp Cslib.BitString
open Turing.MultiTapeTM

public section

namespace Papers.lipics_itcs_2020_81

/-! ### Helper lemmas on support, modular sampling, and pair-list selection -/

private theorem mem_of_toOuterMeasure_compl_eq_zero {α : Type*} {μ : PMF α} {S : Set α}
    (h0 : (μ.toOuterMeasure Sᶜ).toReal = 0) {a : α} (ha : a ∈ μ.support) : a ∈ S := by
  by_contra hnot
  have hle : μ a ≤ μ.toOuterMeasure Sᶜ := by
    rw [← PMF.toOuterMeasure_apply_singleton]
    exact μ.toOuterMeasure.mono (Set.singleton_subset_iff.mpr hnot)
  have hpos : (0 : ℝ) < (μ a).toReal := ENNReal.toReal_pos ha (μ.apply_ne_top a)
  have hle_r : (μ a).toReal ≤ (μ.toOuterMeasure Sᶜ).toReal :=
    ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hle
  linarith

private theorem sampleModNat_apply_ge {m i : ℕ} (hm : 1 ≤ m) (hi : i < m) :
    (1 : ℝ) / (2 * (m : ℝ)) ≤ (ProbComp.eval (sampleModNat (m + 2) m) i).toReal := by
  rw [eval_sampleModNat, PMF.map_apply, tsum_fintype]
  have hcard : 2 ^ (m + 2) / m ≤
      (Finset.univ.filter fun x : Fin (2 ^ (m + 2)) => i = x.val % m).card := by
    let f : Fin (2 ^ (m + 2) / m) → Fin (2 ^ (m + 2)) := fun q =>
      ⟨q.val * m + i, by
        have hq : q.val + 1 ≤ 2 ^ (m + 2) / m := q.isLt
        have hmul : (q.val + 1) * m ≤ (2 ^ (m + 2) / m) * m := Nat.mul_le_mul_right m hq
        have hdiv : (2 ^ (m + 2) / m) * m ≤ 2 ^ (m + 2) := Nat.div_mul_le_self _ _
        nlinarith⟩
    have hf_inj : Function.Injective f := fun q₁ q₂ heq => by
      have hv : q₁.val * m + i = q₂.val * m + i := congrArg Fin.val heq
      have hmul : q₁.val * m = q₂.val * m := Nat.add_right_cancel hv
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) hmul)
    have hf_mem : ∀ q : Fin (2 ^ (m + 2) / m),
        f q ∈ Finset.univ.filter fun x : Fin (2 ^ (m + 2)) => i = x.val % m := fun q => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
    calc 2 ^ (m + 2) / m = (Finset.univ : Finset (Fin (2 ^ (m + 2) / m))).card := by simp
      _ = ((Finset.univ : Finset (Fin (2 ^ (m + 2) / m))).image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (Finset.univ.filter fun x : Fin (2 ^ (m + 2)) => i = x.val % m).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr fun q _ => hf_mem q)
  have hsum_eq :
      (∑ b : Fin (2 ^ (m + 2)),
        @ite ℝ≥0∞ (i = b.val % m) (Classical.propDecidable _)
          (PMF.uniformOfFintype (Fin (2 ^ (m + 2))) b) 0) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ (m + 2)) => i = x.val % m),
        PMF.uniformOfFintype (Fin (2 ^ (m + 2))) x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
  rw [hsum_eq]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv]
  rw [← div_eq_mul_inv]
  have h2pow_gt : 2 * m ≤ 2 ^ (m + 2) := by
    have hlt : m < 2 ^ m := Nat.lt_two_pow_self
    have hpow : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
    omega
  have hnat_ineq : 2 ^ (m + 2) ≤ 2 * m * (2 ^ (m + 2) / m) := by
    have hmod : 2 ^ (m + 2) % m < m := Nat.mod_lt _ (by omega)
    have hdm : m * (2 ^ (m + 2) / m) + 2 ^ (m + 2) % m = 2 ^ (m + 2) := Nat.div_add_mod _ _
    nlinarith
  have hpos1 : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ((2 ^ (m + 2) : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hpos1 hpos2, one_mul]
  have h1 : ((2 ^ (m + 2) : ℕ) : ℝ) ≤ (2 * (m : ℝ)) * ((2 ^ (m + 2) / m : ℕ) : ℝ) := by
    exact_mod_cast hnat_ineq
  have h2 : ((2 ^ (m + 2) / m : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun x : Fin (2 ^ (m + 2)) => i = x.val % m).card : ℝ) := by
    exact_mod_cast hcard
  nlinarith

private def selectPairs (pairs : List (List Bool × List Bool)) (y : List Bool) : List Bool :=
  (List.range y.length).flatMap fun i =>
    let p := pairs.getD i ([], [])
    if y.getD i false then p.2 else p.1

private theorem computable_selectPairs :
    ComputableInPolyTime (fun p : List (List Bool × List Bool) × List Bool => selectPairs p.1 p.2)
      (encPair (encList (encPair encBits encBits)) encBits) encBits := by
  let eIn := encPair (encList (encPair encBits encBits)) encBits
  have hpairs : ComputableInPolyTime
      (fun p : List (List Bool × List Bool) × List Bool => p.1) eIn
      (encList (encPair encBits encBits)) := ComputableInPolyTime.fst _ _
  have hy : ComputableInPolyTime
      (fun p : List (List Bool × List Bool) × List Bool => p.2) eIn encBits :=
    ComputableInPolyTime.snd _ _
  have hrange : ComputableInPolyTime
      (fun p : List (List Bool × List Bool) × List Bool => List.range p.2.length) eIn
      (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.length_bits_comp hy)
  let eStep := encPair eIn encUnary
  have hsp : ComputableInPolyTime
      (fun q : (List (List Bool × List Bool) × List Bool) × ℕ => q.1.1) eStep
      (encList (encPair encBits encBits)) := hpairs.comp (ComputableInPolyTime.fst _ _)
  have hsy : ComputableInPolyTime
      (fun q : (List (List Bool × List Bool) × List Bool) × ℕ => q.1.2) eStep encBits :=
    hy.comp (ComputableInPolyTime.fst _ _)
  have hsi : ComputableInPolyTime
      (fun q : (List (List Bool × List Bool) × List Bool) × ℕ => q.2) eStep encUnary :=
    ComputableInPolyTime.snd _ _
  have hpair_get : ComputableInPolyTime
      (fun q : (List (List Bool × List Bool) × List Bool) × ℕ => q.1.1.getD q.2 ([], []))
      eStep (encPair encBits encBits) :=
    (ComputableInPolyTime.listGetD ([], [])).comp (hsp.prod hsi)
  have hbit_get : ComputableInPolyTime
      (fun q : (List (List Bool × List Bool) × List Bool) × ℕ => q.1.2.getD q.2 false)
      eStep encBool :=
    (ComputableInPolyTime.bitsGetD false).comp (hsy.prod hsi)
  have hstep : ComputableInPolyTime
      (fun q : (List (List Bool × List Bool) × List Bool) × ℕ =>
        let p := q.1.1.getD q.2 ([], [])
        if q.1.2.getD q.2 false then p.2 else p.1) eStep encBits :=
    ComputableInPolyTime.ite' hbit_get
      ((ComputableInPolyTime.snd encBits encBits).comp hpair_get)
      ((ComputableInPolyTime.fst encBits encBits).comp hpair_get)
  exact ComputableInPolyTime.flatMapToBitsWithInput hrange hstep

private theorem selectPairs_eq_flattenTuple {m n : ℕ}
    (pairs : List (List Bool × List Bool)) (hp_len : pairs.length = m)
    (hlen : ∀ p ∈ pairs, p.1.length = n ∧ p.2.length = n)
    (y : List Bool) (hy : y.length = m) :
    selectPairs pairs y =
      flattenTuple (fun i : Fin m =>
        BitString.ofList n (if y.getD i.val false then (pairs.getD i.val ([], [])).2
          else (pairs.getD i.val ([], [])).1)) := by
  dsimp only [selectPairs]; rw [flattenTuple_eq_flatMap]
  rw [hy]
  have hrange : List.range m = List.ofFn (fun i : Fin m => i.val) :=
    List.ext_getElem (by simp) fun j hj1 hj2 => by simp
  have hfm : ∀ {α : Type} (l : List α) (f : α → List Bool), l.flatMap f = (l.map f).flatten :=
    fun l f => by induction l <;> simp [*]
  rw [hrange, hfm, hfm, List.map_ofFn, List.map_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
  simp only [Function.comp_def]
  have hget_mem : pairs.getD i.val ([], []) ∈ pairs := by
    have hi : i.val < pairs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  cases hyi : y.getD i.val false
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (BitString.ofFn_ofList (hlen _ hget_mem).1).symm
  · simp only [↓reduceIte]
    exact (BitString.ofFn_ofList (hlen _ hget_mem).2).symm

private def overwritePair (pairs : List (List Bool × List Bool)) (i : ℕ) (b : Bool)
    (x : List Bool) : List (List Bool × List Bool) :=
  let old := pairs.getD i ([], [])
  pairs.take i ++ (if b then (old.1, x) else (x, old.2)) :: pairs.drop (i + 1)

private theorem computable_overwritePair :
    ComputableInPolyTime
      (fun p : (List (List Bool × List Bool) × ℕ) × (Bool × List Bool) =>
        overwritePair p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList (encPair encBits encBits)) encUnary) (encPair encBool encBits))
      (encList (encPair encBits encBits)) := by
  let eL := encList (encPair encBits encBits)
  let eIn := encPair (encPair eL encUnary) (encPair encBool encBits)
  have hp : ComputableInPolyTime
      (fun p : (List (List Bool × List Bool) × ℕ) × (Bool × List Bool) => p.1.1) eIn eL :=
    (ComputableInPolyTime.fst eL encUnary).comp (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime
      (fun p : (List (List Bool × List Bool) × ℕ) × (Bool × List Bool) => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd eL encUnary).comp (ComputableInPolyTime.fst _ _)
  have hb : ComputableInPolyTime
      (fun p : (List (List Bool × List Bool) × ℕ) × (Bool × List Bool) => p.2.1) eIn encBool :=
    (ComputableInPolyTime.fst encBool encBits).comp (ComputableInPolyTime.snd _ _)
  have hx : ComputableInPolyTime
      (fun p : (List (List Bool × List Bool) × ℕ) × (Bool × List Bool) => p.2.2) eIn encBits :=
    (ComputableInPolyTime.snd encBool encBits).comp (ComputableInPolyTime.snd _ _)
  have hold : ComputableInPolyTime
      (fun p : (List (List Bool × List Bool) × ℕ) × (Bool × List Bool) =>
        p.1.1.getD p.1.2 ([], [])) eIn (encPair encBits encBits) :=
    (ComputableInPolyTime.listGetD ([], [])).comp (hp.prod hi)
  have hnew : ComputableInPolyTime
      (fun p : (List (List Bool × List Bool) × ℕ) × (Bool × List Bool) =>
        let old := p.1.1.getD p.1.2 ([], [])
        if p.2.1 then (old.1, p.2.2) else (p.2.2, old.2)) eIn (encPair encBits encBits) :=
    ComputableInPolyTime.ite' hb
      (((ComputableInPolyTime.fst encBits encBits).comp hold).prod hx)
      (hx.prod ((ComputableInPolyTime.snd encBits encBits).comp hold))
  have htake : ComputableInPolyTime
      (fun p : (List (List Bool × List Bool) × ℕ) × (Bool × List Bool) => p.1.1.take p.1.2)
      eIn eL :=
    ComputableInPolyTime.listTakeWithInput hp hi
  have hsucc : ComputableInPolyTime
      (fun p : (List (List Bool × List Bool) × ℕ) × (Bool × List Bool) => p.1.2 + 1)
      eIn encUnary :=
    ComputableInPolyTime.unary_add' hi (.const 1)
  have hdrop : ComputableInPolyTime
      (fun p : (List (List Bool × List Bool) × ℕ) × (Bool × List Bool) =>
        p.1.1.drop (p.1.2 + 1)) eIn eL :=
    ComputableInPolyTime.listDropWithInput hp hsucc
  exact ComputableInPolyTime.listAppend' htake (ComputableInPolyTime.cons' hnew hdrop)

private theorem overwritePair_length {pairs : List (List Bool × List Bool)} {i : ℕ}
    (hi : i < pairs.length) (b : Bool) (x : List Bool) :
    (overwritePair pairs i b x).length = pairs.length := by
  simp only [overwritePair, List.length_append, List.length_take, List.length_cons,
    List.length_drop]
  omega

private theorem overwritePair_getD_eq {pairs : List (List Bool × List Bool)} {i : ℕ}
    (hi : i < pairs.length) (b : Bool) (x : List Bool) :
    (overwritePair pairs i b x).getD i ([], []) =
      if b then ((pairs.getD i ([], [])).1, x) else (x, (pairs.getD i ([], [])).2) := by
  have hlen_t : (pairs.take i).length = i := by simp [hi.le]
  have hidx : i < (overwritePair pairs i b x).length := by
    rw [overwritePair_length hi]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
  simp only [overwritePair]
  rw [List.getElem_append_right (by omega)]
  simp [hlen_t]

private theorem overwritePair_getD_ne {pairs : List (List Bool × List Bool)} {i j : ℕ}
    (hi : i < pairs.length) (hj : j < pairs.length) (hne : j ≠ i) (b : Bool) (x : List Bool) :
    (overwritePair pairs i b x).getD j ([], []) = pairs.getD j ([], []) := by
  have hlen_t : (pairs.take i).length = i := by simp [hi.le]
  have hidx : j < (overwritePair pairs i b x).length := by rw [overwritePair_length hi]; exact hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  simp only [overwritePair]
  by_cases hlt : j < i
  · rw [List.getElem_append_left (by omega), List.getElem_take]
  · rw [List.getElem_append_right (by omega)]
    simp only [hlen_t]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j - i ≠ 0) with ⟨k, hk⟩
    simp only [hk, List.getElem_cons_succ, List.getElem_drop]
    congr 1; omega

private theorem support_eval_replicate_pair (m : ℕ) (prog : ProbComp (List Bool)) :
    let pairProg : ProbComp (List Bool × List Bool) := do
      let x0 ← prog; let x1 ← prog; pure (x0, x1)
    ∀ pairs ∈ (ProbComp.eval (OracleComp.replicate m pairProg)).support,
      pairs.length = m ∧
        ∀ p ∈ pairs, p.1 ∈ (ProbComp.eval prog).support ∧ p.2 ∈ (ProbComp.eval prog).support := by
  intro pairProg
  induction m with
  | zero =>
    intro pairs hp
    simp only [OracleComp.replicate_zero, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
    subst hp; simp
  | succ m' ih =>
    intro pairs hp
    rw [OracleComp.replicate_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hp
    rcases hp with ⟨hd, hhd, htl⟩
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at htl
    rcases htl with ⟨tl, htl, rfl⟩
    have ⟨htl_len, htl_mem⟩ := ih tl htl
    simp only [pairProg, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hhd
    rcases hhd with ⟨x0, hx0, x1, hx1, rfl⟩
    refine ⟨by simp [htl_len], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp_tl
    · exact ⟨hx0, hx1⟩
    · exact htl_mem p hp_tl

private theorem eval_replicate_pair_bind_overwrite (m : ℕ) (prog : ProbComp (List Bool))
    (i : ℕ) (hi : i < m) (b : Bool) :
    let pairProg : ProbComp (List Bool × List Bool) := do
      let x0 ← prog; let x1 ← prog; pure (x0, x1)
    ((ProbComp.eval (OracleComp.replicate m pairProg)).bind fun pairs =>
        (ProbComp.eval prog).map fun x => overwritePair pairs i b x) =
      ProbComp.eval (OracleComp.replicate m pairProg) := by
  intro pairProg
  induction m generalizing i with
  | zero => omega
  | succ m' ih =>
    rw [OracleComp.replicate_succ, ProbComp.eval_bind]
    simp_rw [ProbComp.eval_map]
    rw [PMF.bind_bind]
    cases i with
    | zero =>
      simp only [PMF.bind_map, Function.comp_def]
      have hhead :
          ((ProbComp.eval pairProg).bind fun hd =>
            (ProbComp.eval (OracleComp.replicate m' pairProg)).bind fun tl =>
              (ProbComp.eval prog).map fun x => overwritePair (hd :: tl) 0 b x) =
          ((ProbComp.eval pairProg).bind fun hd =>
            (ProbComp.eval prog).bind fun x =>
              (ProbComp.eval (OracleComp.replicate m' pairProg)).map fun tl =>
                (if b then (hd.1, x) else (x, hd.2)) :: tl) := by
        refine congrArg (PMF.bind _) (funext fun hd => ?_)
        simp only [PMF.map]
        rw [PMF.bind_comm]
        rfl
      rw [hhead]
      have hpair_eq :
          ((ProbComp.eval pairProg).bind fun hd =>
            (ProbComp.eval prog).map fun x => if b then (hd.1, x) else (x, hd.2)) =
          ProbComp.eval pairProg := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, pairProg, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
          rw [PMF.bind_comm]
          conv_rhs => rw [PMF.bind_comm]
          refine congrArg (PMF.bind _) (funext fun x1 => ?_)
          rw [PMF.bind_const]
          rfl
        · simp only [↓reduceIte, pairProg, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
            PMF.pure_bind]
          refine congrArg (PMF.bind _) (funext fun x0 => ?_)
          rw [PMF.bind_const]
          rfl
      have hrew :
          ((ProbComp.eval pairProg).bind fun hd =>
            (ProbComp.eval prog).bind fun x =>
              (ProbComp.eval (OracleComp.replicate m' pairProg)).map fun tl =>
                (if b then (hd.1, x) else (x, hd.2)) :: tl) =
          (((ProbComp.eval pairProg).bind fun hd =>
            (ProbComp.eval prog).map fun x => if b then (hd.1, x) else (x, hd.2)).bind fun hd' =>
              (ProbComp.eval (OracleComp.replicate m' pairProg)).map fun tl => hd' :: tl) := by
        rw [PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun hd => ?_)
        rw [PMF.bind_map]
        rfl
      rw [hrew, hpair_eq]
    | succ k =>
      refine congrArg (PMF.bind _) (funext fun hd => ?_)
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      have hstep :
          ((ProbComp.eval (OracleComp.replicate m' pairProg)).bind fun tl =>
            (ProbComp.eval prog).map fun x => overwritePair (hd :: tl) (k + 1) b x) =
          (((ProbComp.eval (OracleComp.replicate m' pairProg)).bind fun tl =>
            (ProbComp.eval prog).map fun x => overwritePair tl k b x).map fun tl' => hd :: tl')
              := by
        rw [PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun tl => ?_)
        rw [PMF.map_comp]
        refine congrArg (fun g => PMF.map g _) (funext fun x => ?_)
        simp [overwritePair]
      rw [hstep, ih k (by omega)]

private theorem exists_diff_index_of_ne {m : ℕ} {y y' : List Bool}
    (hy : y.length = m) (hy' : y'.length = m) (hne : y ≠ y') :
    ∃ i < m, y.getD i false ≠ y'.getD i false := by
  by_contra hall
  push Not at hall
  apply hne
  refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
  have h1 := hall i (by omega)
  simpa [List.getD_eq_getElem?_getD, hi1, hi2] using h1

/-! ### Theorem 32: Collision-resistant hash functions from compressing `OR_m`-reductions -/

/-- General version of **Theorem 32**: any perfect `t`-compressing `OR_m`-reduction from `L` to
`L'` with `t(n) + 1 < m(n)` (for all large enough `n`), where `L` is strongly one-sided
average-case hard with perfect sampling, yields a non-uniform collision-resistant hash function
family. -/
theorem theorem32_of_bound {m t : ℕ → ℕ}
    (hm_poly : PolynomiallyBounded m) (ht_poly : PolynomiallyBounded t)
    (ht_lt : ∀ᶠ n in atTop, t n + 1 < m n)
    {L L' : BitPromiseProblem} {R : NonuniformAlgorithm}
    (hR_perf : IsPerfectFReduction R m (orFamily m) L L')
    (hR_comp : IsCompressingFReduction R m t)
    (hL : StrongOneSidedAverageCaseHardPerfect L) :
    CRHFExists := by
  classical
  obtain ⟨N, hN_supp, hN_hard⟩ := hL
  obtain ⟨_, _, evalR, hevalR_pt, hsuppR, _⟩ := R.ppt.exists_total_seeded_evaluator
  let R_det (n : ℕ) (w : List Bool) : List Bool := evalR ((n, R.advice n), w) []
  have hR_det_supp : ∀ n w, R_det n w ∈ (R.dist n w).support := fun n w =>
    hsuppR ((n, R.advice n), w) []
  -- Step 1: Key generation `Gen(1ⁿ)` samples `m n` pairs of independent NO-instances from `N(1ⁿ)`.
  let decGenAdv := Decoder.pair Decoder.unary Decoder.bits
  let genPairProg : (ℕ × List Bool) → ProbComp (List Bool × List Bool) := fun p => do
    let x0 ← N.prog p
    let x1 ← N.prog p
    pure (x0, x1)
  have hgenPair_ppt : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits) genPairProg := by
    refine IsPPTOn.bind_with N.ppt ?_
    refine IsPPTOn.bind_with (N.ppt.preprocess (ComputableInPolyTime.fst _ _)) ?_
    refine ComputableInPolyTime.isPPTOn ?_
    exact ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)
  let genProg : ℕ × List Bool → ProbComp (List Bool) := fun p => do
    let dec := decGenAdv.decode p.2
    let pairs ← OracleComp.replicate dec.1 (genPairProg (p.1, dec.2))
    pure (encList (encPair encBits encBits) pairs)
  have hgen_ppt : IsPPTOn (encPair encUnary encBits) encBits genProg := by
    let e0 := encPair encUnary encBits
    have hdec : ComputableInPolyTime (fun p : ℕ × List Bool => decGenAdv.decode p.2) e0
        (encPair encUnary encBits) :=
      decGenAdv.computableInPolyTime.comp (ComputableInPolyTime.snd encUnary encBits)
    have hm_c : ComputableInPolyTime (fun p : ℕ × List Bool => (decGenAdv.decode p.2).1)
        e0 encUnary := (ComputableInPolyTime.fst encUnary encBits).comp hdec
    have hna_c : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, (decGenAdv.decode p.2).2))
        e0 (encPair encUnary encBits) :=
      (ComputableInPolyTime.fst encUnary encBits).prod
        ((ComputableInPolyTime.snd encUnary encBits).comp hdec)
    have hrep : IsPPTOn e0 (encList (encPair encBits encBits))
        (fun p => OracleComp.replicate (decGenAdv.decode p.2).1
          (genPairProg (p.1, (decGenAdv.decode p.2).2))) :=
      (hgenPair_ppt.preprocess hna_c).replicate hm_c
    have henc : ComputableInPolyTime (encList (encPair encBits encBits))
        (encList (encPair encBits encBits)) encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact hrep.bind henc.isPPTOn
  let genAdv (n : ℕ) : List Bool := encPair encUnary encBits (m n, N.advice n)
  have hgenAdv_poly : PolynomiallyBounded (fun n => (genAdv n).length) := by
    have hlen : (fun n => (genAdv n).length) = fun n => 2 * m n + 1 + (N.advice n).length := by
      funext n; simp [genAdv, encUnary_apply, encBits_apply]
    rw [hlen]
    exact (((PolynomiallyBounded.const 2).mul hm_poly).add (.const 1)).add N.advicePoly
  let Gen : NonuniformSampler :=
    { prog := genProg, advice := genAdv, ppt := hgen_ppt, advicePoly := hgenAdv_poly }
  have hGen_dist : ∀ n, Gen.dist n =
      (ProbComp.eval (OracleComp.replicate (m n) (genPairProg (n, N.advice n)))).map
        (encList (encPair encBits encBits)) := fun n => by
    simp only [Gen, NonuniformSampler.dist_eq_eval, genProg, genAdv,
      decGenAdv.decode_enc, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  -- Step 2: Deterministic evaluation `Eval(1ⁿ, s, y) = padWord (t n) (R_det n (selectPairs s y))`.
  let decEvalAdv := Decoder.pair Decoder.unary Decoder.bits
  let decPairs := Decoder.list (Decoder.pair Decoder.bits Decoder.bits)
  let evalFn : (ℕ × List Bool) × (List Bool × List Bool) → List Bool := fun p =>
    let dec := decEvalAdv.decode p.1.2
    let pairs := decPairs.decode p.2.1
    padWord dec.1 (evalR ((p.1.1, dec.2), selectPairs pairs p.2.2) [])
  have hevalFn_pt : ComputableInPolyTime evalFn
      (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBits := by
    let e0 := encPair (encPair encUnary encBits) (encPair encBits encBits)
    have hn : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) => p.1.1) e0 encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)
    have hadv : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) => decEvalAdv.decode p.1.2) e0
        (encPair encUnary encBits) :=
      decEvalAdv.computableInPolyTime.comp
        ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _))
    have ht_c : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) => (decEvalAdv.decode p.1.2).1)
        e0 encUnary := (ComputableInPolyTime.fst encUnary encBits).comp hadv
    have hra : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) => (decEvalAdv.decode p.1.2).2)
        e0 encBits := (ComputableInPolyTime.snd encUnary encBits).comp hadv
    have hpairs : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) => decPairs.decode p.2.1) e0
        (encList (encPair encBits encBits)) :=
      decPairs.computableInPolyTime.comp
        ((ComputableInPolyTime.fst encBits encBits).comp (ComputableInPolyTime.snd _ _))
    have hy : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) => p.2.2) e0 encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp (ComputableInPolyTime.snd _ _)
    have hsel : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) =>
          selectPairs (decPairs.decode p.2.1) p.2.2) e0 encBits :=
      computable_selectPairs.comp (hpairs.prod hy)
    have hR : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) =>
          evalR ((p.1.1, (decEvalAdv.decode p.1.2).2),
            selectPairs (decPairs.decode p.2.1) p.2.2) []) e0 encBits :=
      hevalR_pt.comp (((hn.prod hra).prod hsel).prod (.const []))
    exact computable_padWord.comp (ht_c.prod hR)
  let evalAdv (n : ℕ) : List Bool := encPair encUnary encBits (t n, R.advice n)
  have hevalAdv_poly : PolynomiallyBounded (fun n => (evalAdv n).length) := by
    have hlen : (fun n => (evalAdv n).length) = fun n => 2 * t n + 1 + (R.advice n).length := by
      funext n; simp [evalAdv, encUnary_apply, encBits_apply]
    rw [hlen]
    exact (((PolynomiallyBounded.const 2).mul ht_poly).add (.const 1)).add R.advicePoly
  let Eval : NonuniformPolyTime (List Bool × List Bool) (List Bool)
      (encPair encBits encBits) encBits :=
    { eval := evalFn, advice := evalAdv, polyTime := hevalFn_pt, advicePoly := hevalAdv_poly }
  have hEval_run : ∀ n (pairs : List (List Bool × List Bool)) (y : List Bool),
      Eval.run n (encList (encPair encBits encBits) pairs, y) =
        padWord (t n) (R_det n (selectPairs pairs y)) := fun n pairs y => by
    simp only [Eval, NonuniformPolyTime.run_eq_eval, evalFn, evalAdv, decEvalAdv.decode_enc,
      decPairs.decode_enc, R_det]
  -- Step 3: Verify output length `t n + 1` on keys in `Gen.dist n` and inputs `y` of length `m n`.
  have heval_length : ∀ᶠ n in atTop, ∀ s ∈ (Gen.dist n).support, ∀ y : List Bool,
      y.length = m n → (Eval.run n (s, y)).length = t n + 1 := by
    filter_upwards [hN_supp] with n hNn s hs y hy
    rw [hGen_dist n, PMF.support_map] at hs
    rcases hs with ⟨pairs, hpairs, rfl⟩
    rw [hEval_run]
    obtain ⟨hp_len, hp_mem⟩ :=
      support_eval_replicate_pair (m n) (N.prog (n, N.advice n)) pairs hpairs
    have hp_lens : ∀ p ∈ pairs, p.1.length = n ∧ p.2.length = n := fun p hp =>
      ⟨(hNn p.1 (hp_mem p hp).1).2, (hNn p.2 (hp_mem p hp).2).2⟩
    let xs : Fin (m n) → BitString n := fun i =>
      BitString.ofList n (if y.getD i.val false then (pairs.getD i.val ([], [])).2
        else (pairs.getD i.val ([], [])).1)
    rw [selectPairs_eq_flattenTuple pairs hp_len hp_lens y hy]
    have hcomp := hR_comp n (fun p : Fin (m n * n) => xs (Fin.divNat p) (Fin.modNat p))
      (R_det n (flattenTuple xs))
      (by rw [← flattenTuple_eq_ofFn]; exact hR_det_supp n _)
    exact length_padWord_of_le hcomp
  -- Step 4: Construct the CRHF family and prove collision resistance via Algorithm 1 (`A'`).
  refine ⟨⟨m, fun n => t n + 1, hm_poly, ht_poly.add (.const 1), ht_lt, Gen, Eval,
    heval_length, fun A => ?_⟩⟩
  let decA'Adv := Decoder.pair (Decoder.pair Decoder.unary Decoder.bits)
    (Decoder.pair Decoder.bits Decoder.bits)
  let a'Prog : (ℕ × List Bool) × List Bool → ProbComp Bool := fun p => do
    let dec := decA'Adv.decode p.1.2
    let mVal := dec.1.1
    let advN := dec.1.2
    let advEval := dec.2.1
    let advA := dec.2.2
    if p.2.length == p.1.1 then
      let iRaw ← sampleModNat (mVal + 2) mVal
      let iStar := min mVal iRaw
      let bBits ← BitString.sampleList 1
      let bStar := bBits.headD false
      let pairs ← OracleComp.replicate mVal (genPairProg (p.1.1, advN))
      let pairs' := overwritePair pairs iStar bStar p.2
      let s := encList (encPair encBits encBits) pairs'
      let yy ← A.prog ((p.1.1, advA), s)
      pure (yy.1.length == mVal && yy.2.length == mVal && !(yy.1 == yy.2) &&
        evalFn ((p.1.1, advEval), (s, yy.1)) == evalFn ((p.1.1, advEval), (s, yy.2)) &&
        !(yy.1.getD iStar false == yy.2.getD iStar false))
    else
      pure false
  have ha'_ppt : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBool a'Prog := by
    let e0 := encPair (encPair encUnary encBits) encBits
    let eAdv := encPair (encPair encUnary encBits) (encPair encBits encBits)
    have hn0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) e0 encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)
    have hx0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
      ComputableInPolyTime.snd _ _
    have hdec0 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => decA'Adv.decode p.1.2) e0 eAdv :=
      decA'Adv.computableInPolyTime.comp
        ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _))
    have hm0 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => (decA'Adv.decode p.1.2).1.1) e0 encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp
        ((ComputableInPolyTime.fst _ _).comp hdec0)
    have hcond : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => p.2.length == p.1.1) e0 encBool :=
      ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_bits_comp hx0) hn0
    refine IsPPTOn.ite hcond ?_ (ComputableInPolyTime.const false).isPPTOn
    have hmod_ppt : IsPPTOn e0 encNat
        (fun p => sampleModNat ((decA'Adv.decode p.1.2).1.1 + 2) (decA'Adv.decode p.1.2).1.1) :=
      isPPTOn_sampleModNat (ComputableInPolyTime.unary_add' hm0 (.const 2))
        (ComputableInPolyTime.unary_to_binary.comp hm0)
    refine IsPPTOn.bind_with hmod_ppt ?_
    let e1 := encPair e0 encNat
    have hbit_ppt : IsPPTOn e1 encBits (fun _ => BitString.sampleList 1) :=
      isPPTOn_sampleList.preprocess (.const 1)
    refine IsPPTOn.bind_with hbit_ppt ?_
    let e2 := encPair e1 encBits
    have hto0_2 : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool => q.1.1) e2 e0 :=
      (ComputableInPolyTime.fst e0 encNat).comp (ComputableInPolyTime.fst e1 encBits)
    have hm2 : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool =>
          (decA'Adv.decode q.1.1.1.2).1.1) e2 encUnary := hm0.comp hto0_2
    have hna2 : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool =>
          (q.1.1.1.1, (decA'Adv.decode q.1.1.1.2).1.2)) e2 (encPair encUnary encBits) :=
      (hn0.comp hto0_2).prod
        (((ComputableInPolyTime.snd encUnary encBits).comp
          ((ComputableInPolyTime.fst _ _).comp hdec0)).comp hto0_2)
    have hrep2 : IsPPTOn e2 (encList (encPair encBits encBits))
        (fun q => OracleComp.replicate (decA'Adv.decode q.1.1.1.2).1.1
          (genPairProg (q.1.1.1.1, (decA'Adv.decode q.1.1.1.2).1.2))) :=
      (hgenPair_ppt.preprocess hna2).replicate hm2
    refine IsPPTOn.bind_with hrep2 ?_
    let e3 := encPair e2 (encList (encPair encBits encBits))
    have hto2_3 : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) ×
            List (List Bool × List Bool) => q.1) e3 e2 :=
      ComputableInPolyTime.fst _ _
    have hto0_3 := hto0_2.comp hto2_3
    have hiRaw3 : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) ×
            List (List Bool × List Bool) => q.1.1.2) e3 encNat :=
      (ComputableInPolyTime.snd e0 encNat).comp
        ((ComputableInPolyTime.fst e1 encBits).comp hto2_3)
    have hiStar3 : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) ×
            List (List Bool × List Bool) =>
          min (decA'Adv.decode q.1.1.1.1.2).1.1 q.1.1.2) e3 encUnary :=
      ComputableInPolyTime.binary_min_unary' (hm0.comp hto0_3) hiRaw3
    have hbStar3 : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) ×
            List (List Bool × List Bool) => q.1.2.headD false) e3 encBool := by
      have hbb : ComputableInPolyTime
          (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) ×
              List (List Bool × List Bool) => q.1.2) e3 encBits :=
        (ComputableInPolyTime.snd e1 encBits).comp hto2_3
      have hget := (ComputableInPolyTime.bitsGetD false).comp (hbb.prod (.const 0))
      exact ComputableInPolyTime.of_enc_eq hget fun q => by cases hq : q.1.2 <;> simp [hq]
    have hpairs'3 : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) ×
            List (List Bool × List Bool) =>
          overwritePair q.2 (min (decA'Adv.decode q.1.1.1.1.2).1.1 q.1.1.2)
            (q.1.2.headD false) q.1.1.1.2) e3 (encList (encPair encBits encBits)) :=
      computable_overwritePair.comp
        (((ComputableInPolyTime.snd _ _).prod hiStar3).prod (hbStar3.prod (hx0.comp hto0_3)))
    have hs3 : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) ×
            List (List Bool × List Bool) =>
          encList (encPair encBits encBits)
            (overwritePair q.2 (min (decA'Adv.decode q.1.1.1.1.2).1.1 q.1.1.2)
              (q.1.2.headD false) q.1.1.1.2)) e3 encBits :=
      (ComputableInPolyTime.of_eq (fun _ => rfl) :
        ComputableInPolyTime (encList (encPair encBits encBits))
          (encList (encPair encBits encBits)) encBits).comp hpairs'3
    have hadvA3 : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) ×
            List (List Bool × List Bool) => (decA'Adv.decode q.1.1.1.1.2).2.2) e3 encBits :=
      ((ComputableInPolyTime.snd encBits encBits).comp
        ((ComputableInPolyTime.snd _ _).comp hdec0)).comp hto0_3
    have hA_ppt3 : IsPPTOn e3 (encPair encBits encBits)
        (fun q => A.prog ((q.1.1.1.1.1, (decA'Adv.decode q.1.1.1.1.2).2.2),
          encList (encPair encBits encBits)
            (overwritePair q.2 (min (decA'Adv.decode q.1.1.1.1.2).1.1 q.1.1.2)
              (q.1.2.headD false) q.1.1.1.2))) :=
      A.ppt.preprocess (((hn0.comp hto0_3).prod hadvA3).prod hs3)
    refine IsPPTOn.bind_with hA_ppt3 ?_
    let e4 := encPair e3 (encPair encBits encBits)
    have hto3_4 : ComputableInPolyTime
        (fun q : (((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) ×
            List (List Bool × List Bool)) × (List Bool × List Bool) => q.1) e4 e3 :=
      ComputableInPolyTime.fst _ _
    have hto0_4 := hto0_3.comp hto3_4
    have hy1 : ComputableInPolyTime
        (fun q : (((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) ×
            List (List Bool × List Bool)) × (List Bool × List Bool) => q.2.1) e4 encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp (ComputableInPolyTime.snd _ _)
    have hy2 : ComputableInPolyTime
        (fun q : (((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) ×
            List (List Bool × List Bool)) × (List Bool × List Bool) => q.2.2) e4 encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp (ComputableInPolyTime.snd _ _)
    have hm4 := hm0.comp hto0_4
    have hiStar4 := hiStar3.comp hto3_4
    have hs4 := hs3.comp hto3_4
    have hadvEv4 : ComputableInPolyTime
        (fun q : (((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) ×
            List (List Bool × List Bool)) × (List Bool × List Bool) =>
          (decA'Adv.decode q.1.1.1.1.1.2).2.1) e4 encBits :=
      ((ComputableInPolyTime.fst encBits encBits).comp
        ((ComputableInPolyTime.snd _ _).comp hdec0)).comp hto0_4
    have hlen1 := ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_bits_comp hy1) hm4
    have hlen2 := ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_bits_comp hy2) hm4
    have hne := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq hy1 hy2)
    have hev1 := hevalFn_pt.comp (((hn0.comp hto0_4).prod hadvEv4).prod (hs4.prod hy1))
    have hev2 := hevalFn_pt.comp (((hn0.comp hto0_4).prod hadvEv4).prod (hs4.prod hy2))
    have hcoll := ComputableInPolyTime.beq hev1 hev2
    have hdiff := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq
      ((ComputableInPolyTime.bitsGetD false).comp (hy1.prod hiStar4))
      ((ComputableInPolyTime.bitsGetD false).comp (hy2.prod hiStar4)))
    refine ComputableInPolyTime.isPPTOn ?_
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlen1 hlen2) hne)
        hcoll) hdiff
  let a'Adv (n : ℕ) : List Bool :=
    encPair (encPair encUnary encBits) (encPair encBits encBits)
      ((m n, N.advice n), (evalAdv n, A.advice n))
  have ha'Adv_poly : PolynomiallyBounded (fun n => (a'Adv n).length) := by
    have hlen : (fun n => (a'Adv n).length) =
        fun n => 2 * (2 * m n + 1 + (N.advice n).length) + 1 +
          (2 * (evalAdv n).length + 1 + (A.advice n).length) := by
      funext n; simp [a'Adv, encUnary_apply, encBits_apply]
    rw [hlen]
    exact (((PolynomiallyBounded.const 2).mul
        ((((PolynomiallyBounded.const 2).mul hm_poly).add (.const 1)).add N.advicePoly)).add
      (.const 1)).add
      ((((PolynomiallyBounded.const 2).mul hevalAdv_poly).add (.const 1)).add A.advicePoly)
  let A' : NonuniformDistinguisher :=
    { prog := a'Prog, advice := a'Adv, ppt := ha'_ppt, advicePoly := ha'Adv_poly }
  obtain ⟨Y, hY_supp, hY_neg⟩ := hN_hard A'
  -- Step 5: Claim 2 (`Pr_{x ← Y(1ⁿ)}[A'(x) = 1] = 0`) for all large enough `n`.
  have hClaim2 : ∀ᶠ n in atTop, (((Y n).bind (A'.dist n)) true).toReal = 0 := by
    filter_upwards [hN_supp, hY_supp, hR_perf, ht_lt] with n hNn hYn ⟨hRyes, hRno⟩ htm
    have hm1 : 1 ≤ m n := by omega
    suffices hzero : ((Y n).bind (A'.dist n)) true = 0 by simp [hzero]
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    intro x
    by_cases hx : Y n x = 0
    · simp [hx]
    · suffices hA'0 : A'.dist n x true = 0 by simp [hA'0]
      simp only [A', NonuniformPPT.dist_eq_eval, a'Prog, a'Adv, decA'Adv.decode_enc]
      by_cases hxlen : x.length = n
      · simp only [hxlen, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
        rw [PMF.bind_apply, tsum_eq_zero_iff]
        intro iRaw
        by_cases hiRaw : (ProbComp.eval (sampleModNat (m n + 2) (m n))) iRaw = 0
        · simp [hiRaw]
        · have hi' : iRaw ∈ (ProbComp.eval (sampleModNat (m n + 2) (m n))).support := hiRaw
          rw [eval_sampleModNat, PMF.mem_support_map_iff] at hi'
          rcases hi' with ⟨rVal, _, rfl⟩
          have hiLt : rVal.val % m n < m n := Nat.mod_lt _ (by omega)
          have hmin : min (m n) (rVal.val % m n) = rVal.val % m n := min_eq_right hiLt.le
          rw [mul_eq_zero]; right
          rw [PMF.bind_apply, tsum_eq_zero_iff]
          intro bBits
          rw [mul_eq_zero]; right
          rw [PMF.bind_apply, tsum_eq_zero_iff]
          intro pairs
          by_cases hpairs : (ProbComp.eval (OracleComp.replicate (m n)
              (genPairProg (n, N.advice n)))) pairs = 0
          · simp [hpairs]
          · rw [mul_eq_zero]; right
            obtain ⟨hp_len, hp_mem⟩ := support_eval_replicate_pair (m n)
              (N.prog (n, N.advice n)) pairs hpairs
            have hp_no : ∀ p ∈ pairs, p.1 ∈ noSlice L n ∧ p.2 ∈ noSlice L n := fun p hp =>
              ⟨hNn p.1 (hp_mem p hp).1, hNn p.2 (hp_mem p hp).2⟩
            have hi_pairs : rVal.val % m n < pairs.length := by omega
            let bStar : Bool := bBits.headD false
            let pairs' := overwritePair pairs (rVal.val % m n) bStar x
            have hp'_len : pairs'.length = m n := by
              rw [overwritePair_length hi_pairs, hp_len]
            have hp'_lens : ∀ p ∈ pairs', p.1.length = n ∧ p.2.length = n := fun p hp => by
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
              have hget : pairs'[j] = pairs'.getD j ([], []) := by
                simp [List.getD_eq_getElem?_getD, hj]
              rw [hget]
              have hjm : j < pairs.length := by omega
              by_cases hji : j = rVal.val % m n
              · subst hji
                rw [overwritePair_getD_eq hi_pairs]
                have hmem_i : pairs.getD (rVal.val % m n) ([], []) ∈ pairs := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_pairs,
                    Option.getD_some]
                  exact List.getElem_mem hi_pairs
                have hl1 : (pairs.getD (rVal.val % m n) ([], [])).1.length = n :=
                  (hp_no _ hmem_i).1.2
                have hl2 : (pairs.getD (rVal.val % m n) ([], [])).2.length = n :=
                  (hp_no _ hmem_i).2.2
                cases bStar <;> simp only [↓reduceIte, Bool.false_eq_true, hxlen, hl1, hl2,
                  and_self]
              · rw [overwritePair_getD_ne hi_pairs hjm hji]
                have hmem_j : pairs.getD j ([], []) ∈ pairs := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm, Option.getD_some]
                  exact List.getElem_mem hjm
                exact ⟨(hp_no _ hmem_j).1.2, (hp_no _ hmem_j).2.2⟩
            rw [PMF.bind_apply, tsum_eq_zero_iff]
            intro yy
            rw [mul_eq_zero]; right
            rw [PMF.pure_apply]
            split_ifs with htrue
            · exfalso
              have hcond_eq :
                  (yy.1.length == m n && yy.2.length == m n && !(yy.1 == yy.2) &&
                    evalFn ((n, evalAdv n),
                      (encList (encPair encBits encBits) pairs', yy.1)) ==
                    evalFn ((n, evalAdv n),
                      (encList (encPair encBits encBits) pairs', yy.2)) &&
                    !(yy.1.getD (rVal.val % m n) false ==
                      yy.2.getD (rVal.val % m n) false)) = true := by
                simpa only [pairs', hmin] using htrue.symm
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
                beq_eq_false_iff_ne] at hcond_eq
              rcases hcond_eq with ⟨⟨⟨⟨hy1_len, hy2_len⟩, _⟩, heval_eq⟩, hdiff_bit⟩
              have hpad_eq :
                  padWord (t n) (R_det n (selectPairs pairs' yy.1)) =
                  padWord (t n) (R_det n (selectPairs pairs' yy.2)) := by
                change Eval.run n (encList (encPair encBits encBits) pairs', yy.1) =
                  Eval.run n (encList (encPair encBits encBits) pairs', yy.2) at heval_eq
                simpa only [hEval_run] using heval_eq
              let xs1 : Fin (m n) → BitString n := fun j =>
                BitString.ofList n (if yy.1.getD j.val false then (pairs'.getD j.val ([], [])).2
                  else (pairs'.getD j.val ([], [])).1)
              let xs2 : Fin (m n) → BitString n := fun j =>
                BitString.ofList n (if yy.2.getD j.val false then (pairs'.getD j.val ([], [])).2
                  else (pairs'.getD j.val ([], [])).1)
              have hsel1 : selectPairs pairs' yy.1 = flattenTuple xs1 :=
                selectPairs_eq_flattenTuple pairs' hp'_len hp'_lens yy.1 hy1_len
              have hsel2 : selectPairs pairs' yy.2 = flattenTuple xs2 :=
                selectPairs_eq_flattenTuple pairs' hp'_len hp'_lens yy.2 hy2_len
              rw [hsel1, hsel2] at hpad_eq
              have hlenR1 : (R_det n (flattenTuple xs1)).length ≤ t n := by
                have h := hR_comp n (fun p => xs1 p.divNat p.modNat) _
                  (by rw [← flattenTuple_eq_ofFn]; exact hR_det_supp n _)
                simpa only [← flattenTuple_eq_ofFn] using h
              have hlenR2 : (R_det n (flattenTuple xs2)).length ≤ t n := by
                have h := hR_comp n (fun p => xs2 p.divNat p.modNat) _
                  (by rw [← flattenTuple_eq_ofFn]; exact hR_det_supp n _)
                simpa only [← flattenTuple_eq_ofFn] using h
              have hR_eq : R_det n (flattenTuple xs1) = R_det n (flattenTuple xs2) :=
                padWord_inj_of_le hlenR1 hlenR2 hpad_eq
              let iFin : Fin (m n) := ⟨rVal.val % m n, hiLt⟩
              have hclassify : ∀ (y : List Bool),
                  let xs : Fin (m n) → BitString n := fun j =>
                    BitString.ofList n (if y.getD j.val false then (pairs'.getD j.val ([], [])).2
                      else (pairs'.getD j.val ([], [])).1)
                  if y.getD iFin.val false = bStar then xs ∈ (composeSlice m (orFamily m) L n).yes
                  else xs ∈ (composeSlice m (orFamily m) L n).no := fun y => by
                dsimp only
                have hp'_j_len : ∀ j : Fin (m n),
                    (pairs'.getD j.val ([], [])).1.length = n ∧
                    (pairs'.getD j.val ([], [])).2.length = n := fun j => by
                  have hj : j.val < pairs'.length := by rw [hp'_len]; exact j.isLt
                  have hmem : pairs'.getD j.val ([], []) ∈ pairs' := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                    exact List.getElem_mem hj
                  exact hp'_lens _ hmem
                have hno_j : ∀ j : Fin (m n), j ≠ iFin →
                    (pairs'.getD j.val ([], [])).1 ∈ L.no ∧
                    (pairs'.getD j.val ([], [])).2 ∈ L.no := fun j hne => by
                  have hj_p : j.val < pairs.length := by rw [hp_len]; exact j.isLt
                  have hne_v : j.val ≠ rVal.val % m n := fun h => hne (Fin.ext h)
                  rw [overwritePair_getD_ne hi_pairs hj_p hne_v]
                  have hmem : pairs.getD j.val ([], []) ∈ pairs := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_p, Option.getD_some]
                    exact List.getElem_mem hj_p
                  exact ⟨(hp_no _ hmem).1.1, (hp_no _ hmem).2.1⟩
                have hno_i : (pairs.getD (rVal.val % m n) ([], [])).1 ∈ L.no ∧
                    (pairs.getD (rVal.val % m n) ([], [])).2 ∈ L.no := by
                  have hmem : pairs.getD (rVal.val % m n) ([], []) ∈ pairs := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_pairs,
                      Option.getD_some]
                    exact List.getElem_mem hi_pairs
                  exact ⟨(hp_no _ hmem).1.1, (hp_no _ hmem).2.1⟩
                by_cases hmatch : y.getD iFin.val false = bStar
                · simp only [hmatch, ↓reduceIte]
                  refine ⟨fun j => decide (j = iFin), fun j => ?_,
                    by rw [orFamily_eq_some_true]; exact ⟨iFin, by simp⟩⟩
                  have hlenj : (if y.getD j.val false then (pairs'.getD j.val ([], [])).2
                      else (pairs'.getD j.val ([], [])).1).length = n := by
                    have hl1 := (hp'_j_len j).1
                    have hl2 := (hp'_j_len j).2
                    cases y.getD j.val false <;> simpa using (by first | exact hl1 | exact hl2)
                  rw [BitString.ofFn_ofList hlenj]
                  by_cases hji : j = iFin
                  · subst hji
                    simp only [decide_true, ↓reduceIte, hmatch]
                    have hov := overwritePair_getD_eq hi_pairs bStar x
                    change (if bStar = true then
                        (overwritePair pairs (rVal.val % m n) bStar x).getD (rVal.val % m n) ([],
                          []) |>.2
                      else
                        (overwritePair pairs (rVal.val % m n) bStar x).getD (rVal.val % m n) ([],
                          []) |>.1) ∈ L.yes
                    rw [hov]
                    cases bStar <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact hYn x hx
                  · simp only [hji, decide_false, Bool.false_eq_true, ↓reduceIte]
                    split_ifs
                    · exact (hno_j j hji).2
                    · exact (hno_j j hji).1
                · simp only [hmatch, ↓reduceIte]
                  refine ⟨fun _ => false, fun j => ?_,
                    by rw [orFamily_eq_some_false]; intro _ h; exact Bool.false_ne_true h⟩
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hlenj : (if y.getD j.val false then (pairs'.getD j.val ([], [])).2
                      else (pairs'.getD j.val ([], [])).1).length = n := by
                    have hl1 := (hp'_j_len j).1
                    have hl2 := (hp'_j_len j).2
                    cases y.getD j.val false <;> simpa using (by first | exact hl1 | exact hl2)
                  rw [BitString.ofFn_ofList hlenj]
                  by_cases hji : j = iFin
                  · subst hji
                    have hov := overwritePair_getD_eq hi_pairs bStar x
                    change (if y.getD iFin.val false = true then
                        (overwritePair pairs (rVal.val % m n) bStar x).getD (rVal.val % m n) ([],
                          []) |>.2
                      else
                        (overwritePair pairs (rVal.val % m n) bStar x).getD (rVal.val % m n) ([],
                          []) |>.1) ∈ L.no
                    rw [hov]
                    cases hb : bStar <;> cases hyb : y.getD iFin.val false
                    · exact absurd (hyb.trans hb.symm) hmatch
                    · simp only [↓reduceIte, Bool.false_eq_true]; exact hno_i.2
                    · simp only [↓reduceIte, Bool.false_eq_true]; exact hno_i.1
                    · exact absurd (hyb.trans hb.symm) hmatch
                  · split_ifs
                    · exact (hno_j j hji).2
                    · exact (hno_j j hji).1
              have hc1 := hclassify yy.1
              have hc2 := hclassify yy.2
              by_cases h1 : yy.1.getD iFin.val false = bStar
              · have h2 : yy.2.getD iFin.val false ≠ bStar := fun h => hdiff_bit (h1.trans h.symm)
                simp only [h1, ↓reduceIte] at hc1
                simp only [h2, ↓reduceIte] at hc2
                have hinY : R_det n (flattenTuple xs1) ∈ L'.yes :=
                  mem_of_toOuterMeasure_compl_eq_zero
                    (le_antisymm (hRyes xs1 hc1) ENNReal.toReal_nonneg) (hR_det_supp n _)
                have hinN : R_det n (flattenTuple xs2) ∈ L'.no :=
                  mem_of_toOuterMeasure_compl_eq_zero
                    (le_antisymm (hRno xs2 hc2) ENNReal.toReal_nonneg) (hR_det_supp n _)
                rw [hR_eq] at hinY
                exact Set.disjoint_left.mp L'.disjoint hinY hinN
              · have h2 : yy.2.getD iFin.val false = bStar := by
                  cases hb : bStar <;> cases h1b : yy.1.getD iFin.val false <;>
                    cases h2b : yy.2.getD iFin.val false <;>
                    first | rfl | exact absurd (h1b.trans hb.symm) h1 |
                      exact absurd (h1b.trans h2b.symm) hdiff_bit
                simp only [h1, ↓reduceIte] at hc1
                simp only [h2, ↓reduceIte] at hc2
                have hinN : R_det n (flattenTuple xs1) ∈ L'.no :=
                  mem_of_toOuterMeasure_compl_eq_zero
                    (le_antisymm (hRno xs1 hc1) ENNReal.toReal_nonneg) (hR_det_supp n _)
                have hinY : R_det n (flattenTuple xs2) ∈ L'.yes :=
                  mem_of_toOuterMeasure_compl_eq_zero
                    (le_antisymm (hRyes xs2 hc2) ENNReal.toReal_nonneg) (hR_det_supp n _)
                rw [hR_eq] at hinN
                exact Set.disjoint_left.mp L'.disjoint hinY hinN
            · rfl
      · have hne : (x.length == n) = false := beq_false_of_ne hxlen
        simp [hne]
  -- Step 6: Claim 1 (`Pr_{x ← N(1ⁿ)}[A'(x) = 1] ≥ ε / (2 * m n)`).
  have hClaim1 : ∀ᶠ n in atTop,
      (((Gen.dist n).bind fun s =>
        (A.dist n s).map fun yy =>
          decide (yy.1.length = m n ∧ yy.2.length = m n ∧ yy.1 ≠ yy.2 ∧
            Eval.run n (s, yy.1) = Eval.run n (s, yy.2))) true).toReal ≤
        (2 * (m n : ℝ)) * (((N.dist n).bind (A'.dist n)) true).toReal := by
    filter_upwards [hN_supp, ht_lt] with n hNn htm
    have hm1 : 1 ≤ m n := by omega
    have hlaw_A' : (N.dist n).bind (A'.dist n) =
        (ProbComp.eval (sampleModNat (m n + 2) (m n))).bind fun iRaw =>
          (Gen.dist n).bind fun s =>
            (A.dist n s).map fun yy =>
              (yy.1.length == m n && yy.2.length == m n && !(yy.1 == yy.2) &&
                Eval.run n (s, yy.1) == Eval.run n (s, yy.2) &&
                !(yy.1.getD (min (m n) iRaw) false == yy.2.getD (min (m n) iRaw) false)) := by
      have hguard : (N.dist n).bind (A'.dist n) =
          (N.dist n).bind fun x =>
            (ProbComp.eval (sampleModNat (m n + 2) (m n))).bind fun iRaw =>
              (BitString.uniformList 1).bind fun bBits =>
                (ProbComp.eval (OracleComp.replicate (m n) (genPairProg (n, N.advice n)))).bind
                  fun pairs =>
                    let s := encList (encPair encBits encBits)
                      (overwritePair pairs (min (m n) iRaw) (bBits.headD false) x)
                    (A.dist n s).map fun yy =>
                      (yy.1.length == m n && yy.2.length == m n && !(yy.1 == yy.2) &&
                        Eval.run n (s, yy.1) == Eval.run n (s, yy.2) &&
                        !(yy.1.getD (min (m n) iRaw) false ==
                          yy.2.getD (min (m n) iRaw) false)) := by
        ext b
        simp only [PMF.bind_apply]
        refine tsum_congr fun x => ?_
        by_cases hx : N.dist n x = 0
        · simp [hx]
        · have hxlen : x.length = n := (hNn x hx).2
          congr 1
          simp only [A', NonuniformPPT.dist_eq_eval, a'Prog, a'Adv, decA'Adv.decode_enc,
            hxlen, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            BitString.eval_sampleList, Eval, NonuniformPolyTime.run_eq_eval]
          rfl
      rw [hguard, PMF.bind_comm]
      ext b
      simp only [PMF.bind_apply]
      refine tsum_congr fun iRaw => ?_
      by_cases hi0 : (ProbComp.eval (sampleModNat (m n + 2) (m n))) iRaw = 0
      · simp [hi0]
      · congr 1
        have hiLt : iRaw < m n := by
          have hi' : iRaw ∈ (ProbComp.eval (sampleModNat (m n + 2) (m n))).support := hi0
          rw [eval_sampleModNat, PMF.mem_support_map_iff] at hi'
          rcases hi' with ⟨rVal, _, rfl⟩
          exact Nat.mod_lt _ (by omega)
        have hmin : min (m n) iRaw = iRaw := min_eq_right hiLt.le
        have hcomm :
            ((N.dist n).bind fun x =>
              (BitString.uniformList 1).bind fun bBits =>
                (ProbComp.eval (OracleComp.replicate (m n) (genPairProg (n, N.advice n)))).bind
                  fun pairs =>
                    let s := encList (encPair encBits encBits)
                      (overwritePair pairs (min (m n) iRaw) (bBits.headD false) x)
                    (A.dist n s).map fun yy =>
                      (yy.1.length == m n && yy.2.length == m n && !(yy.1 == yy.2) &&
                        Eval.run n (s, yy.1) == Eval.run n (s, yy.2) &&
                        !(yy.1.getD (min (m n) iRaw) false ==
                          yy.2.getD (min (m n) iRaw) false))) =
            (Gen.dist n).bind fun s =>
              (A.dist n s).map fun yy =>
                (yy.1.length == m n && yy.2.length == m n && !(yy.1 == yy.2) &&
                  Eval.run n (s, yy.1) == Eval.run n (s, yy.2) &&
                  !(yy.1.getD (min (m n) iRaw) false ==
                    yy.2.getD (min (m n) iRaw) false)) := by
          rw [PMF.bind_comm]
          have hinner : ∀ bBits : List Bool,
              ((N.dist n).bind fun x =>
                (ProbComp.eval (OracleComp.replicate (m n) (genPairProg (n, N.advice n)))).bind
                  fun pairs =>
                    let s := encList (encPair encBits encBits)
                      (overwritePair pairs (min (m n) iRaw) (bBits.headD false) x)
                    (A.dist n s).map fun yy =>
                      (yy.1.length == m n && yy.2.length == m n && !(yy.1 == yy.2) &&
                        Eval.run n (s, yy.1) == Eval.run n (s, yy.2) &&
                        !(yy.1.getD (min (m n) iRaw) false ==
                          yy.2.getD (min (m n) iRaw) false))) =
              (Gen.dist n).bind fun s =>
                (A.dist n s).map fun yy =>
                  (yy.1.length == m n && yy.2.length == m n && !(yy.1 == yy.2) &&
                    Eval.run n (s, yy.1) == Eval.run n (s, yy.2) &&
                    !(yy.1.getD (min (m n) iRaw) false ==
                      yy.2.getD (min (m n) iRaw) false)) := fun bBits => by
            rw [PMF.bind_comm]
            have hstep :
                ((ProbComp.eval (OracleComp.replicate (m n) (genPairProg (n, N.advice n)))).bind
                  fun pairs =>
                    (N.dist n).bind fun x =>
                      let s := encList (encPair encBits encBits)
                        (overwritePair pairs (min (m n) iRaw) (bBits.headD false) x)
                      (A.dist n s).map fun yy =>
                        (yy.1.length == m n && yy.2.length == m n && !(yy.1 == yy.2) &&
                          Eval.run n (s, yy.1) == Eval.run n (s, yy.2) &&
                          !(yy.1.getD (min (m n) iRaw) false ==
                            yy.2.getD (min (m n) iRaw) false))) =
                (((ProbComp.eval (OracleComp.replicate (m n) (genPairProg (n, N.advice n)))).bind
                  fun pairs =>
                    (N.dist n).map fun x =>
                      overwritePair pairs iRaw (bBits.headD false) x).bind fun pairs' =>
                    let s := encList (encPair encBits encBits) pairs'
                    (A.dist n s).map fun yy =>
                      (yy.1.length == m n && yy.2.length == m n && !(yy.1 == yy.2) &&
                        Eval.run n (s, yy.1) == Eval.run n (s, yy.2) &&
                        !(yy.1.getD (min (m n) iRaw) false ==
                          yy.2.getD (min (m n) iRaw) false))) := by
              rw [PMF.bind_bind]
              refine congrArg (PMF.bind _) (funext fun pairs => ?_)
              rw [PMF.bind_map, hmin]
              rfl
            rw [hstep]
            have hov_law := eval_replicate_pair_bind_overwrite (m n) (N.prog (n, N.advice n))
              iRaw hiLt (bBits.headD false)
            dsimp only at hov_law
            change (((ProbComp.eval (OracleComp.replicate (m n) (genPairProg (n, N.advice n)))).bind
              fun pairs => (ProbComp.eval (N.prog (n, N.advice n))).map
                fun x => overwritePair pairs iRaw (bBits.headD false) x).bind _) = _
            rw [hov_law]
            change (ProbComp.eval (OracleComp.replicate (m n) (genPairProg (n, N.advice n)))).bind
              _ = _
            rw [hGen_dist n, PMF.bind_map]
            rfl
          simp_rw [hinner]
          exact PMF.bind_const _ _
        exact congrArg (fun p : PMF Bool => p b) hcomm
    rw [hlaw_A', PMF.bind_comm]
    have hcomm_inner :
        (((Gen.dist n).bind fun s =>
          (ProbComp.eval (sampleModNat (m n + 2) (m n))).bind fun iRaw =>
            (A.dist n s).map fun yy =>
              (yy.1.length == m n && yy.2.length == m n && !(yy.1 == yy.2) &&
                Eval.run n (s, yy.1) == Eval.run n (s, yy.2) &&
                !(yy.1.getD (min (m n) iRaw) false ==
                  yy.2.getD (min (m n) iRaw) false))) true) =
        ((Gen.dist n).bind fun s =>
          (A.dist n s).bind fun yy =>
            (ProbComp.eval (sampleModNat (m n + 2) (m n))).map fun iRaw =>
              (yy.1.length == m n && yy.2.length == m n && !(yy.1 == yy.2) &&
                Eval.run n (s, yy.1) == Eval.run n (s, yy.2) &&
                !(yy.1.getD (min (m n) iRaw) false ==
                  yy.2.getD (min (m n) iRaw) false))) true := by
      refine congrArg (fun p : PMF Bool => p true) (congrArg (PMF.bind _) (funext fun s => ?_))
      simp only [PMF.map]
      rw [PMF.bind_comm]
      rfl
    rw [hcomm_inner]
    have hinv_enn :
        ENNReal.ofReal (1 / (2 * (m n : ℝ))) *
          ((Gen.dist n).bind fun s =>
            (A.dist n s).map fun yy =>
              decide (yy.1.length = m n ∧ yy.2.length = m n ∧ yy.1 ≠ yy.2 ∧
                Eval.run n (s, yy.1) = Eval.run n (s, yy.2))) true ≤
        ((Gen.dist n).bind fun s =>
          (A.dist n s).bind fun yy =>
            (ProbComp.eval (sampleModNat (m n + 2) (m n))).map fun iRaw =>
              (yy.1.length == m n && yy.2.length == m n && !(yy.1 == yy.2) &&
                Eval.run n (s, yy.1) == Eval.run n (s, yy.2) &&
                !(yy.1.getD (min (m n) iRaw) false ==
                  yy.2.getD (min (m n) iRaw) false))) true := by
      simp only [PMF.bind_apply, PMF.map_apply]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun s => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun yy => ?_
      by_cases hcoll : yy.1.length = m n ∧ yy.2.length = m n ∧ yy.1 ≠ yy.2 ∧
          Eval.run n (s, yy.1) = Eval.run n (s, yy.2)
      · rcases hcoll with ⟨hy1, hy2, hne, hev⟩
        obtain ⟨i₀, hi₀, hdiff⟩ := exists_diff_index_of_ne hy1 hy2 hne
        have htrue_dec : decide (yy.1.length = m n ∧ yy.2.length = m n ∧ yy.1 ≠ yy.2 ∧
            Eval.run n (s, yy.1) = Eval.run n (s, yy.2)) = true := by simp [hy1, hy2, hne, hev]
        simp only [htrue_dec, ↓reduceIte]
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        have hprob_i₀ :
            ENNReal.ofReal (1 / (2 * (m n : ℝ))) ≤
              ProbComp.eval (sampleModNat (m n + 2) (m n)) i₀ := by
          rw [ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)]
          exact sampleModNat_apply_ge hm1 hi₀
        refine hprob_i₀.trans (le_trans ?_ (le_tsum _ i₀))
        have hmin0 : min (m n) i₀ = i₀ := min_eq_right hi₀.le
        have hne_b : (yy.1 == yy.2) = false := beq_false_of_ne hne
        have hdiff_b : (yy.1.getD i₀ false == yy.2.getD i₀ false) = false := beq_false_of_ne hdiff
        have hcond_t : (yy.1.length == m n && yy.2.length == m n && !(yy.1 == yy.2) &&
            Eval.run n (s, yy.1) == Eval.run n (s, yy.2) &&
            !(yy.1.getD (min (m n) i₀) false == yy.2.getD (min (m n) i₀) false)) = true := by
          rw [hy1, hy2, beq_self_eq_true, hne_b, hev, beq_self_eq_true, hmin0, hdiff_b]
          rfl
        simp only [hcond_t, ↓reduceIte, le_rfl]
      · simp [hcoll]
    have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hinv_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    have hm_pos : (0 : ℝ) < 2 * (m n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hreal hm_pos.le
    rw [← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul] at hmul
    exact hmul
  -- Step 7: Combine Claims 1–2 with `hY_neg` via `Negligible.mul_polynomiallyBounded`.
  have hneg_mul := hY_neg.mul_polynomiallyBounded ((PolynomiallyBounded.const 2).mul hm_poly)
  refine negligible_of_eventually_le hneg_mul ?_
  filter_upwards [hClaim1, hClaim2] with n hc1 hc2
  rw [hc2, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [← NNReal.coe_le_coe]
  change (((Gen.dist n).bind fun s => (A.dist n s).map fun yy =>
    decide (yy.1.length = m n ∧ yy.2.length = m n ∧ yy.1 ≠ yy.2 ∧
      Eval.run n (s, yy.1) = Eval.run n (s, yy.2))) true).toReal ≤ _
  simp only [NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_mul, Nat.cast_ofNat,
    Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  push_cast
  linarith

/-- **Theorem 32**: Suppose, for a polynomially bounded `m` with `m(n) > 100` for all large enough
`n`, there is a perfect `(m / 100)`-compressing reduction from `OR_m ∘ L` to `L'`, and `L` is
strongly one-sided average-case hard with perfect sampling. Then Collision-Resistant Hash Functions
exist. -/
theorem theorem32 {m : ℕ → ℕ} (hm_poly : PolynomiallyBounded m)
    (hm_gt : ∀ᶠ n in atTop, 100 < m n)
    {L L' : BitPromiseProblem} {R : NonuniformAlgorithm}
    (hR_perf : IsPerfectFReduction R m (orFamily m) L L')
    (hR_comp : IsCompressingFReduction R m (fun n => m n / 100))
    (hL : StrongOneSidedAverageCaseHardPerfect L) :
    CRHFExists :=
  theorem32_of_bound hm_poly (hm_poly.mono_of_le fun n => Nat.div_le_self (m n) 100)
    (hm_gt.mono fun n hn => by omega) hR_perf hR_comp hL

/-! ### Corollary 33: Collision resistance from compressing `MAJ_m`- and `AND_m`-reductions -/

private theorem eventually_nonempty_yesSlice_of_strongOneSided {L : BitPromiseProblem}
    (hL : StrongOneSidedAverageCaseHardPerfect L) :
    ∀ᶠ n in atTop, (yesSlice L n).Nonempty := by
  obtain ⟨N, hN_supp, hN_hard⟩ := hL
  let e0 := encPair (encPair encUnary encBits) encBits
  have hn0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) e0 encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)
  have hx0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
    ComputableInPolyTime.snd _ _
  let A_len : NonuniformDistinguisher :=
    { prog := fun p => pure (p.2.length == p.1.1)
      advice := fun _ => []
      ppt :=
        (ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_bits_comp hx0) hn0).isPPTOn
      advicePoly := PolynomiallyBounded.const 0 }
  obtain ⟨Y, hY_supp, hY_neg⟩ := hN_hard A_len
  have hlt1 : ∀ᶠ (n : ℕ) in atTop,
      ((n : ℝ≥0) ^ 1) * Real.toNNReal |(((N.dist n).bind (A_len.dist n)) true).toReal -
        (((Y n).bind (A_len.dist n)) true).toReal| < 1 :=
    (hY_neg 1).eventually (gt_mem_nhds (by positivity : (0 : ℝ≥0) < 1))
  filter_upwards [hN_supp, hY_supp, hlt1, eventually_ge_atTop 2] with n hNn hYn hlt hn2
  have hN1 : (((N.dist n).bind (A_len.dist n)) true).toReal = 1 := by
    have hbind : (N.dist n).bind (A_len.dist n) = PMF.pure true := by
      ext b
      simp only [PMF.bind_apply, PMF.pure_apply]
      have hterm : ∀ x : List Bool,
          N.dist n x * A_len.dist n x b = N.dist n x * (if b = true then 1 else 0) := fun x => by
        by_cases hx : N.dist n x = 0
        · simp [hx]
        · have hxlen : x.length = n := (hNn x hx).2
          simp [A_len, NonuniformPPT.dist_eq_eval, hxlen]
      simp_rw [hterm, ENNReal.tsum_mul_right, (N.dist n).tsum_coe, one_mul]
      split_ifs <;> rfl
    simp [hbind]
  have hlt_r : (n : ℝ) * |(((N.dist n).bind (A_len.dist n)) true).toReal -
      (((Y n).bind (A_len.dist n)) true).toReal| < 1 := by
    have h1 : (((n : ℝ≥0) ^ 1 * Real.toNNReal |(((N.dist n).bind (A_len.dist n)) true).toReal -
        (((Y n).bind (A_len.dist n)) true).toReal|) : ℝ) < (1 : ℝ) := by
      exact_mod_cast hlt
    simpa [Real.coe_toNNReal _ (abs_nonneg _)] using h1
  rw [hN1] at hlt_r
  have hpos_Y : (0 : ℝ) < (((Y n).bind (A_len.dist n)) true).toReal := by
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have habs_lt : |1 - (((Y n).bind (A_len.dist n)) true).toReal| < 1 := by
      nlinarith [abs_nonneg (1 - (((Y n).bind (A_len.dist n)) true).toReal)]
    linarith [(abs_lt.mp habs_lt).2]
  have hne0 : true ∈ ((Y n).bind (A_len.dist n)).support := fun h0 => by simp [h0] at hpos_Y
  rw [PMF.mem_support_bind_iff] at hne0
  rcases hne0 with ⟨x, hxY, hAx⟩
  simp only [A_len, NonuniformPPT.dist_eq_eval, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hAx
  exact ⟨x, hYn x hxY, beq_iff_eq.mp hAx.symm⟩

/-- **Corollary 33 (Part 1)**: If there is a perfect `(m / 100)`-compressing reduction from
`MAJ_m ∘ L` to `L'` (with `m` polynomially bounded and `m(n) > 100` for all large enough `n`) and
`L` is strongly one-sided average-case hard with perfect sampling, then Collision-Resistant Hash
Functions exist. -/
theorem corollary33_maj {m : ℕ → ℕ} (hm_poly : PolynomiallyBounded m)
    (hm_gt : ∀ᶠ n in atTop, 100 < m n)
    {L L' : BitPromiseProblem} {R : NonuniformAlgorithm}
    (hR_perf : IsPerfectFReduction R m (majFamily m) L L')
    (hR_comp : IsCompressingFReduction R m (fun n => m n / 100))
    (hL : StrongOneSidedAverageCaseHardPerfect L) :
    CRHFExists := by
  classical
  have hyes_ne := eventually_nonempty_yesSlice_of_strongOneSided hL
  let m' (n : ℕ) : ℕ := m n - m n / 2
  let y₀ (n : ℕ) : List Bool :=
    if h : (yesSlice L n).Nonempty then Classical.choose h else List.replicate n false
  have hy₀_len : ∀ n, (y₀ n).length = n := fun n => by
    dsimp only [y₀]
    split_ifs with h
    · exact (Classical.choose_spec h).2
    · simp
  have hy₀_yes : ∀ᶠ n in atTop, y₀ n ∈ yesSlice L n := by
    filter_upwards [hyes_ne] with n h
    simp only [y₀, h, ↓reduceDIte]
    exact Classical.choose_spec h
  let prefixYes (n : ℕ) : List Bool := (List.replicate (m n / 2) (y₀ n)).flatten
  have hprefix_len : ∀ n, (prefixYes n).length = (m n / 2) * n := fun n => by
    simp [prefixYes, List.length_flatten, List.map_replicate, List.sum_replicate, hy₀_len n]
  let decAdv := Decoder.pair Decoder.bits Decoder.bits
  let r'Prog : (ℕ × List Bool) × List Bool → ProbComp (List Bool) := fun p =>
    let dec := decAdv.decode p.1.2
    R.prog ((p.1.1, dec.1), dec.2 ++ p.2)
  have hr'_ppt : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBits r'Prog := by
    let e0 := encPair (encPair encUnary encBits) encBits
    have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) e0 encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)
    have hx : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
      ComputableInPolyTime.snd _ _
    have hdec : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => decAdv.decode p.1.2) e0
        (encPair encBits encBits) :=
      decAdv.computableInPolyTime.comp
        ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _))
    have hadvR := (ComputableInPolyTime.fst encBits encBits).comp hdec
    have hpref := (ComputableInPolyTime.snd encBits encBits).comp hdec
    exact R.ppt.preprocess ((hn.prod hadvR).prod (ComputableInPolyTime.bitsAppend hpref hx))
  let r'Adv (n : ℕ) : List Bool := encPair encBits encBits (R.advice n, prefixYes n)
  have hr'Adv_poly : PolynomiallyBounded (fun n => (r'Adv n).length) := by
    have hpref_poly : PolynomiallyBounded (fun n => (prefixYes n).length) := by
      have hlen : (fun n => (prefixYes n).length) = fun n => (m n / 2) * n :=
        funext hprefix_len
      rw [hlen]
      exact (hm_poly.mono_of_le fun n => Nat.div_le_self (m n) 2).mul PolynomiallyBounded.id
    exact polynomiallyBounded_encPair_advice R.advicePoly hpref_poly
  let R' : NonuniformAlgorithm :=
    { prog := r'Prog, advice := r'Adv, ppt := hr'_ppt, advicePoly := hr'Adv_poly }
  have hR'_dist : ∀ n w, R'.dist n w = R.dist n (prefixYes n ++ w) := fun n w => by
    simp only [R', NonuniformPPT.dist_eq_eval, r'Prog, r'Adv, decAdv.decode_enc]
  let embed (n : ℕ) (xs : Fin (m' n) → BitString n) : Fin (m n) → BitString n :=
    fun i => if h : i.val < m n / 2 then BitString.ofList n (y₀ n)
      else xs ⟨i.val - m n / 2, by dsimp only [m']; omega⟩
  have hflat_embed : ∀ n (xs : Fin (m' n) → BitString n),
      prefixYes n ++ flattenTuple xs = flattenTuple (embed n xs) := fun n xs => by
    have hsplit : (List.ofFn (embed n xs)) =
        List.replicate (m n / 2) (BitString.ofList n (y₀ n)) ++ List.ofFn xs := by
      refine List.ext_getElem (by simp [m']; omega) fun j hj1 hj2 => ?_
      rw [List.getElem_ofFn]
      by_cases hlt : j < m n / 2
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
        simp [embed, hlt]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, List.getElem_ofFn, embed, hlt, ↓reduceDIte]
    simp_rw [flattenTuple_eq_flatMap]; dsimp only [prefixYes]
    rw [hsplit, List.flatMap_append, List.flatMap_replicate, BitString.ofFn_ofList (hy₀_len n)]
  have hR'_perf : IsPerfectFReduction R' m' (orFamily m') L L' := by
    filter_upwards [hR_perf, hy₀_yes, hm_gt] with n ⟨hRy, hRn⟩ hy₀ hmn
    have hcard_pref : (Finset.univ.filter fun j : Fin (m n) => j.val < m n / 2).card =
        m n / 2 := by
      refine (Finset.card_bij (fun (j : Fin (m n)) hj =>
          (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (m n / 2)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩,
          Fin.ext rfl⟩)).trans (Fintype.card_fin _)
    constructor
    · intro xs hxs
      rw [hR'_dist, hflat_embed]
      refine hRy (embed n xs) ?_
      rcases hxs with ⟨b, hmem, hor⟩
      rw [orFamily_eq_some_true] at hor
      obtain ⟨i₀, hi₀⟩ := hor
      let b' : Fin (m n) → Bool := fun j =>
        if h : j.val < m n / 2 then true else b ⟨j.val - m n / 2, by dsimp only [m']; omega⟩
      refine ⟨b', fun j => ?_, ?_⟩
      · by_cases h : j.val < m n / 2
        · simp only [b', embed, h, ↓reduceDIte, ↓reduceIte, BitString.ofFn_ofList (hy₀_len n)]
          exact hy₀.1
        · simp only [b', embed, h, ↓reduceDIte]
          exact hmem ⟨j.val - m n / 2, by dsimp only [m']; omega⟩
      · rw [majFamily_eq_some_true]
        have hi₀_lt : i₀.val < m n - m n / 2 := i₀.isLt
        let S : Finset (Fin (m n)) :=
          (Finset.univ.filter fun j : Fin (m n) => j.val < m n / 2) ∪
            {⟨m n / 2 + i₀.val, by omega⟩}
        have hS_sub : S ⊆ Finset.univ.filter fun j : Fin (m n) => b' j = true := by
          intro j hj
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, S] at hj ⊢
          rcases hj with hlt | rfl
          · simp [b', hlt]
          · simp only [b', show ¬ (m n / 2 + i₀.val < m n / 2) by omega, ↓reduceDIte]
            simpa [show m n / 2 + i₀.val - m n / 2 = i₀.val by omega] using hi₀
        have hnotmem : (⟨m n / 2 + i₀.val, by omega⟩ : Fin (m n)) ∉
            Finset.univ.filter fun j : Fin (m n) => j.val < m n / 2 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega
        have hS_card : S.card = m n / 2 + 1 := by
          rw [show S = insert ⟨m n / 2 + i₀.val, by omega⟩
            (Finset.univ.filter fun j : Fin (m n) => j.val < m n / 2) from by
              simp only [S, Finset.union_singleton]]
          rw [Finset.card_insert_of_notMem hnotmem, hcard_pref]
        have hle := Finset.card_le_card hS_sub
        rw [hS_card] at hle
        omega
    · intro xs hxs
      rw [hR'_dist, hflat_embed]
      refine hRn (embed n xs) ?_
      rcases hxs with ⟨b, hmem, hor⟩
      rw [orFamily_eq_some_false] at hor
      let b' : Fin (m n) → Bool := fun j =>
        if h : j.val < m n / 2 then true else b ⟨j.val - m n / 2, by dsimp only [m']; omega⟩
      refine ⟨b', fun j => ?_, ?_⟩
      · by_cases h : j.val < m n / 2
        · simp only [b', embed, h, ↓reduceDIte, ↓reduceIte, BitString.ofFn_ofList (hy₀_len n)]
          exact hy₀.1
        · simp only [b', embed, h, ↓reduceDIte]
          exact hmem ⟨j.val - m n / 2, by dsimp only [m']; omega⟩
      · rw [majFamily_eq_some_false]
        have hsub : (Finset.univ.filter fun j : Fin (m n) => b' j = true) ⊆
            Finset.univ.filter fun j : Fin (m n) => j.val < m n / 2 := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, b'] at hj ⊢
          by_contra hnot
          simp only [hnot, ↓reduceDIte] at hj
          exact hor ⟨j.val - m n / 2, by dsimp only [m']; omega⟩ hj
        have hle := Finset.card_le_card hsub
        rw [hcard_pref] at hle
        omega
  have hR'_comp : IsCompressingFReduction R' m' (fun n => m n / 100) := by
    intro n w y hy
    let xs : Fin (m' n) → BitString n := unflattenTuple (m' n) n (List.ofFn w)
    have hflat_w : flattenTuple xs = List.ofFn w := by
      rw [flattenTuple_eq_ofFn]
      refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
      rw [List.getElem_ofFn, List.getElem_ofFn]
      have hk : k < m' n * n := by simpa using hk1
      simp only [xs, unflattenTuple_coord, List.getD_eq_getElem?_getD, List.getElem?_drop,
        List.getElem?_ofFn]
      have hidx : (⟨k, hk⟩ : Fin (m' n * n)).divNat.val * n +
          (⟨k, hk⟩ : Fin (m' n * n)).modNat.val = k := by
        simp only [Fin.divNat, Fin.modNat]
        have := Nat.div_add_mod k n
        linarith
      simp only [hidx, hk, ↓reduceDIte, Option.getD_some]
    rw [hR'_dist, ← hflat_w, hflat_embed] at hy
    exact hR_comp n (fun p => embed n xs p.divNat p.modNat) y (by rwa [← flattenTuple_eq_ofFn])
  exact theorem32_of_bound (hm_poly.mono_of_le fun n => Nat.sub_le (m n) (m n / 2))
    (hm_poly.mono_of_le fun n => Nat.div_le_self (m n) 100)
    (hm_gt.mono fun n hn => by omega) hR'_perf hR'_comp hL

/-- **Corollary 33 (Part 2)**: If there is a perfect `(m / 100)`-compressing reduction from
`AND_m ∘ L` to `L'` (with `m` polynomially bounded and `m(n) > 100` for all large enough `n`) and
the complement problem `Lᶜ` is strongly one-sided average-case hard with perfect sampling, then
Collision-Resistant Hash Functions exist. -/
theorem corollary33_and {m : ℕ → ℕ} (hm_poly : PolynomiallyBounded m)
    (hm_gt : ∀ᶠ n in atTop, 100 < m n)
    {L L' : BitPromiseProblem} {R : NonuniformAlgorithm}
    (hR_perf : IsPerfectFReduction R m (andFamily m) L L')
    (hR_comp : IsCompressingFReduction R m (fun n => m n / 100))
    (hLc : StrongOneSidedAverageCaseHardPerfect Lᶜ) :
    CRHFExists := by
  have hR_or : IsPerfectFReduction R m (orFamily m) Lᶜ L'ᶜ := by
    filter_upwards [hR_perf] with n ⟨hRy, hRn⟩
    constructor
    · intro xs ⟨b, hmem, hor⟩
      rw [orFamily_eq_some_true] at hor
      obtain ⟨i₀, hi₀⟩ := hor
      refine hRn xs ⟨fun i => !(b i), fun i => ?_, ?_⟩
      · specialize hmem i
        cases hbi : b i <;> simpa [hbi] using hmem
      · rw [andFamily_eq_some_false]
        exact ⟨i₀, by simp [hi₀]⟩
    · intro xs ⟨b, hmem, hor⟩
      rw [orFamily_eq_some_false] at hor
      refine hRy xs ⟨fun _ => true, fun i => ?_, ?_⟩
      · have hbi : b i = false := by
          cases h : b i
          · rfl
          · exact absurd h (hor i)
        simpa [hbi] using hmem i
      · rw [andFamily_eq_some_true]; intro _; rfl
  exact theorem32 hm_poly hm_gt hR_or hR_comp hLc

end Papers.lipics_itcs_2020_81
