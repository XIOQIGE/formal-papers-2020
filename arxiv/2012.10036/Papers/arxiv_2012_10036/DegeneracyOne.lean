module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Suman Kalyan Maity, Sourav
   Medya, Arlei Silva, "Network Robustness via Global k-cores", arXiv:2012.10036,
   https://arxiv.org/abs/2012.10036. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import Papers.arxiv_2012_10036.Defs
public import Papers.arxiv_2012_10036.ForestDP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Solvability of TMCV on Forests (`arXiv:2012.10036`, Theorem 4)

Formalizes **Theorem 4** (`\label{lemma:np_hard_d_1_2}`, `main.tex:573-620`) of Palash Dey, Suman
Kalyan Maity, Sourav Medya, and Arlei Silva, *Network Robustness via Global k-cores*
(`arXiv:2012.10036`):

- **`computableInPolyTime_forestDP`**: proves that the bottom-up leaf-peeling forest dynamic
  program `forestDP` (`ForestDP.lean`) runs in polynomial time on all `TMCVInstance` inputs.
- **`tmcv_degeneracy_le_one_mem_P`** and **`tmcv_degeneracy_one_mem_P`**: proves that `TMCV`
  restricted to graphs of degeneracy `D(G) ≤ 1` (acyclic forests) or `D(G) = 1` (nonempty-edge
  forests) belongs to `P` (and `PromiseP`).
- **`tmcv_degeneracy_one_nonvacuous`**: exhibits a concrete path `P₃` witness of degeneracy `1`
  with `x.inst.opt = 2`, `x ∈ TMCV`, and `forestDP x.inst = 2`.
-/

public section

namespace Papers.arxiv_2012_10036

open Finset SimpleGraph Cslib.Complexity Turing.MultiTapeTM

section Theorem4

/-! ### Encoding and Unconditional State-Size Bounds -/

private abbrev encVec : List ℕ ↪ List Bool := encList encUnary

private abbrev encNodeTbl : DPNodeTable ↪ List Bool :=
  encPair encVec (encPair encVec encVec)

private abbrev encDPState : DPState ↪ List Bool :=
  encPair (encList encUnary) (encPair (encList encNodeTbl) encVec)

private lemma foldl_max_le_bound {l : List ℕ} {a B : ℕ} (ha : a ≤ B) (hl : ∀ x ∈ l, x ≤ B) :
    l.foldl max a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (max_le ha (hl x List.mem_cons_self)) (fun y hy => hl y (List.mem_cons_of_mem x hy))

private lemma length_encList_le_of_forall {α : Type*} (enc : α ↪ List Bool) (l : List α)
    {M : ℕ} (hM : ∀ a ∈ l, (enc a).length ≤ M) :
    (encList enc l).length ≤ l.length * (2 * M + 1) := by
  rw [Turing.MultiTapeTM.length_encList]
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hM a List.mem_cons_self
    have hxs := ih fun b hb => hM b (List.mem_cons_of_mem a hb)
    have hadd : (xs.length + 1) * (2 * M + 1) = (2 * M + 1) + xs.length * (2 * M + 1) := by ring
    omega

private def dpStateBound (n : ℕ) : ℕ :=
  let b1 := (n + 1) * (2 * (n + 1) + 1)
  let b2 := 5 * b1 + 2
  2 * (n * (2 * n + 1)) + 1 + (2 * (n * (2 * b2 + 1)) + 1 + b1)

private lemma length_encVec_le {n : ℕ} {v : List ℕ} (hv : DPVecBounded n v) :
    (encVec v).length ≤ (n + 1) * (2 * (n + 1) + 1) := by
  have h1 := length_encList_le_of_forall encUnary v (M := n + 1) fun a ha => by
    simp only [encUnary_apply, List.length_replicate]
    exact hv.2 a ha
  rwa [hv.1] at h1

private lemma length_encNodeTbl_le {n : ℕ} {e : DPNodeTable} (he : DPNodeBounded n e) :
    (encNodeTbl e).length ≤ 5 * ((n + 1) * (2 * (n + 1) + 1)) + 2 := by
  simp only [encNodeTbl, Turing.MultiTapeTM.length_encPair]
  have h1 := length_encVec_le he.1
  have h2 := length_encVec_le he.2.1
  have h3 := length_encVec_le he.2.2
  omega

private lemma length_encDPState_le {n : ℕ} {st : DPState} (h : DPStateBounded n st) :
    (encDPState st).length ≤ dpStateBound n := by
  simp only [encDPState, dpStateBound, Turing.MultiTapeTM.length_encPair]
  have hrem : (encList encUnary st.1).length ≤ n * (2 * n + 1) := by
    have h1 := length_encList_le_of_forall encUnary st.1 (M := n) fun u hu => by
      simp only [encUnary_apply, List.length_replicate]
      exact h.2.1 u hu
    exact h1.trans (Nat.mul_le_mul_right _ h.1)
  have htbl : (encList encNodeTbl st.2.1).length ≤
      n * (2 * (5 * ((n + 1) * (2 * (n + 1) + 1)) + 2) + 1) := by
    have h1 := length_encList_le_of_forall encNodeTbl st.2.1
      (M := 5 * ((n + 1) * (2 * (n + 1) + 1)) + 2) fun e he =>
        length_encNodeTbl_le (h.2.2.2.1 e he)
    rwa [h.2.2.1] at h1
  have hacc := length_encVec_le h.2.2.2.2
  omega

/-! ### Polynomial-Time Computability of `forestDP` -/

private lemma computableInPolyTime_unaryMax :
    ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2) (encPair encUnary encUnary) encUnary := by
  have heq : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if decide (p.1 ≤ p.2) then p.2 else p.1 := by
    funext ⟨a, b⟩; simp [max_def]
  rw [heq]
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_le' (ComputableInPolyTime.fst encUnary encUnary)
      (ComputableInPolyTime.snd encUnary encUnary))
    (ComputableInPolyTime.snd encUnary encUnary) (ComputableInPolyTime.fst encUnary encUnary)

private lemma computableInPolyTime_unaryMin :
    ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2) (encPair encUnary encUnary) encUnary := by
  have heq : (fun p : ℕ × ℕ => min p.1 p.2) = fun p => if decide (p.1 ≤ p.2) then p.1 else p.2 := by
    funext ⟨a, b⟩; simp [min_def]
  rw [heq]
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_le' (ComputableInPolyTime.fst encUnary encUnary)
      (ComputableInPolyTime.snd encUnary encUnary))
    (ComputableInPolyTime.fst encUnary encUnary) (ComputableInPolyTime.snd encUnary encUnary)

private lemma computableInPolyTime_dpOptAdd :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => dpOptAdd p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  have hcap : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp' (ComputableInPolyTime.fst _ _)
  have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp' (ComputableInPolyTime.fst _ _)
  have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hcond := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.unary_beq ha (ComputableInPolyTime.const (encOut := encUnary) 0))
    (ComputableInPolyTime.unary_beq hb (ComputableInPolyTime.const (encOut := encUnary) 0))
  have hsum := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_add' ha hb) (ComputableInPolyTime.const (encOut := encUnary) 1)
  exact (ComputableInPolyTime.ite' hcond (ComputableInPolyTime.const (encOut := encUnary) 0)
    (computableInPolyTime_unaryMin.comp' (hcap.prod hsum))).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_dpOptAdd1 :
    ComputableInPolyTime (fun p : ℕ × ℕ => dpOptAdd1 p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hcap := ComputableInPolyTime.fst encUnary encUnary
  have ha := ComputableInPolyTime.snd encUnary encUnary
  have hcond := ComputableInPolyTime.unary_beq ha
    (ComputableInPolyTime.const (encOut := encUnary) 0)
  have hinc := ComputableInPolyTime.unary_add' ha
    (ComputableInPolyTime.const (encOut := encUnary) 1)
  exact (ComputableInPolyTime.ite' hcond (ComputableInPolyTime.const (encOut := encUnary) 0)
    (computableInPolyTime_unaryMin.comp' (hcap.prod hinc))).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_dpMaxVec :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => dpMaxVec p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encVec) encVec) encVec := by
  have hn : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.1)
      (encPair (encPair encUnary encVec) encVec) encUnary :=
    (ComputableInPolyTime.fst encUnary encVec).comp' (ComputableInPolyTime.fst _ _)
  have hf : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.2)
      (encPair (encPair encUnary encVec) encVec) encVec :=
    (ComputableInPolyTime.snd encUnary encVec).comp' (ComputableInPolyTime.fst _ _)
  have hg : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.2)
      (encPair (encPair encUnary encVec) encVec) encVec :=
    ComputableInPolyTime.snd _ _
  have hbody : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ =>
        (List.range (p.1.1 + 1)).map fun c => max (p.1.2.getD c 0) (p.2.getD c 0))
      (encPair (encPair encUnary encVec) encVec) encVec := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp'
        (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const (encOut := encUnary) 1))) ?_
    have hfc := (ComputableInPolyTime.listGetD (encA := encUnary) (encL := encVec) 0).comp'
      ((hf.comp' (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    have hgc := (ComputableInPolyTime.listGetD (encA := encUnary) (encL := encVec) 0).comp'
      ((hg.comp' (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    exact computableInPolyTime_unaryMax.comp' (hfc.prod hgc)
  exact hbody.of_enc_eq fun _ => rfl

private lemma computableInPolyTime_dpAdd1Vec :
    ComputableInPolyTime (fun p : ℕ × List ℕ => dpAdd1Vec p.1 p.2)
      (encPair encUnary encVec) encVec := by
  have hn := ComputableInPolyTime.fst encUnary encVec
  have hf := ComputableInPolyTime.snd encUnary encVec
  have hbody : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        (List.range (p.1 + 1)).map fun c => dpOptAdd1 (p.1 + 1) (p.2.getD c 0))
      (encPair encUnary encVec) encVec := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp'
        (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const (encOut := encUnary) 1))) ?_
    have hcap := ComputableInPolyTime.unary_add'
      (hn.comp' (ComputableInPolyTime.fst (encPair encUnary encVec) encUnary))
      (ComputableInPolyTime.const (encOut := encUnary) 1)
    have hfc := (ComputableInPolyTime.listGetD (encA := encUnary) (encL := encVec) 0).comp'
      ((hf.comp' (ComputableInPolyTime.fst (encPair encUnary encVec) encUnary)).prod
        (ComputableInPolyTime.snd (encPair encUnary encVec) encUnary))
    exact computableInPolyTime_dpOptAdd1.comp' (hcap.prod hfc)
  exact hbody.of_enc_eq fun _ => rfl

private lemma computableInPolyTime_foldlMax :
    ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) encVec encUnary := by
  refine ComputableInPolyTime.foldl' (ComputableInPolyTime.id' (encIn := encVec))
    (ComputableInPolyTime.const (encOut := encUnary) 0) computableInPolyTime_unaryMax
    (B := fun l => (encVec l).length)
    (ComputableInPolyTime.id' (encIn := encVec)).polyBounded_length ?_
  intro l i _
  simp only [encUnary_apply, List.length_replicate]
  refine foldl_max_le_bound (Nat.zero_le _) fun a ha => ?_
  have hal : a ∈ l := List.mem_of_mem_take ha
  have hle : a ≤ (l.map fun z => (encUnary z).length).sum := by
    have h1 : (encUnary a).length ∈ l.map fun z => (encUnary z).length :=
      List.mem_map.mpr ⟨a, hal, rfl⟩
    have h2 := List.le_sum_of_mem h1
    simpa [encUnary_apply] using h2
  exact hle.trans (Turing.MultiTapeTM.sum_length_le_length_encList (enc := encUnary) l)

private lemma computableInPolyTime_dpConv :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => dpConv p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encVec) encVec) encVec := by
  have hn : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.1)
      (encPair (encPair encUnary encVec) encVec) encUnary :=
    (ComputableInPolyTime.fst encUnary encVec).comp' (ComputableInPolyTime.fst _ _)
  have hf : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.2)
      (encPair (encPair encUnary encVec) encVec) encVec :=
    (ComputableInPolyTime.snd encUnary encVec).comp' (ComputableInPolyTime.fst _ _)
  have hg : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.2)
      (encPair (encPair encUnary encVec) encVec) encVec :=
    ComputableInPolyTime.snd _ _
  have hbody : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ =>
        (List.range (p.1.1 + 1)).map fun c =>
          ((List.range (c + 1)).map fun i =>
            dpOptAdd (p.1.1 + 1) (p.1.2.getD i 0) (p.2.getD (c - i) 0)).foldl max 0)
      (encPair (encPair encUnary encVec) encVec) encVec := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp'
        (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const (encOut := encUnary) 1))) ?_
    have hinner : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ =>
          (List.range (q.2 + 1)).map fun i =>
            dpOptAdd (q.1.1.1 + 1) (q.1.1.2.getD i 0) (q.1.2.getD (q.2 - i) 0))
        (encPair (encPair (encPair encUnary encVec) encVec) encUnary) encVec := by
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd _ _)
            (ComputableInPolyTime.const (encOut := encUnary) 1))) ?_
      let encQ := encPair (encPair (encPair encUnary encVec) encVec) encUnary
      have hq := ComputableInPolyTime.fst encQ encUnary
      have hp := (ComputableInPolyTime.fst (encPair (encPair encUnary encVec) encVec)
        encUnary).comp' hq
      have hc := (ComputableInPolyTime.snd (encPair (encPair encUnary encVec) encVec)
        encUnary).comp' hq
      have hi := ComputableInPolyTime.snd encQ encUnary
      have hcap := ComputableInPolyTime.unary_add' (hn.comp' hp)
        (ComputableInPolyTime.const (encOut := encUnary) 1)
      have hfi := (ComputableInPolyTime.listGetD (encA := encUnary) (encL := encVec) 0).comp'
        ((hf.comp' hp).prod hi)
      have hgi := (ComputableInPolyTime.listGetD (encA := encUnary) (encL := encVec) 0).comp'
        ((hg.comp' hp).prod (ComputableInPolyTime.unary_sub' hc hi))
      exact computableInPolyTime_dpOptAdd.comp' ((hcap.prod hfi).prod hgi)
    exact computableInPolyTime_foldlMax.comp' hinner
  exact hbody.of_enc_eq fun _ => rfl

private lemma computableInPolyTime_dpZeroNode :
    ComputableInPolyTime dpZeroNode encUnary encNodeTbl := by
  have hz : ComputableInPolyTime (fun n : ℕ => (List.range (n + 1)).map fun _ => 0)
      encUnary encVec :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
          (ComputableInPolyTime.const (encOut := encUnary) 1)))
      (ComputableInPolyTime.const (encOut := encUnary) 0)
  exact (hz.prod (hz.prod hz)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_dpInitNode :
    ComputableInPolyTime (fun p : ℕ × Bool => dpInitNode p.1 p.2)
      (encPair encUnary encBool) encNodeTbl := by
  have hn := ComputableInPolyTime.fst encUnary encBool
  have hb := ComputableInPolyTime.snd encUnary encBool
  have hrng := ComputableInPolyTime.range.comp'
    (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hdel : ComputableInPolyTime
      (fun p : ℕ × Bool => (List.range (p.1 + 1)).map fun c => if p.2 && (c == 1) then 1 else 0)
      (encPair encUnary encBool) encVec := by
    refine ComputableInPolyTime.mapWithInput hrng ?_
    have hcond := ComputableInPolyTime.bool_and' (hb.comp' (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const (encOut := encUnary) 1))
    exact ComputableInPolyTime.ite' hcond (ComputableInPolyTime.const (encOut := encUnary) 1)
      (ComputableInPolyTime.const (encOut := encUnary) 0)
  have hall : ComputableInPolyTime
      (fun p : ℕ × Bool => (List.range (p.1 + 1)).map fun c => if c == 0 then 1 else 0)
      (encPair encUnary encBool) encVec := by
    refine ComputableInPolyTime.mapWithInput hrng ?_
    exact ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const (encOut := encUnary) 0))
      (ComputableInPolyTime.const (encOut := encUnary) 1)
      (ComputableInPolyTime.const (encOut := encUnary) 0)
  have hhas : ComputableInPolyTime
      (fun p : ℕ × Bool => (List.range (p.1 + 1)).map fun _ => 0)
      (encPair encUnary encBool) encVec :=
    ComputableInPolyTime.mapWithInput hrng (ComputableInPolyTime.const (encOut := encUnary) 0)
  exact (hdel.prod (hall.prod hhas)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_dpFoldChild :
    ComputableInPolyTime (fun p : (ℕ × DPNodeTable) × DPNodeTable => dpFoldChild p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNodeTbl) encNodeTbl) encNodeTbl := by
  have hn : ComputableInPolyTime (fun p : (ℕ × DPNodeTable) × DPNodeTable => p.1.1)
      (encPair (encPair encUnary encNodeTbl) encNodeTbl) encUnary :=
    (ComputableInPolyTime.fst encUnary encNodeTbl).comp' (ComputableInPolyTime.fst _ _)
  have hp : ComputableInPolyTime (fun p : (ℕ × DPNodeTable) × DPNodeTable => p.1.2)
      (encPair (encPair encUnary encNodeTbl) encNodeTbl) encNodeTbl :=
    (ComputableInPolyTime.snd encUnary encNodeTbl).comp' (ComputableInPolyTime.fst _ _)
  have hu : ComputableInPolyTime (fun p : (ℕ × DPNodeTable) × DPNodeTable => p.2)
      (encPair (encPair encUnary encNodeTbl) encNodeTbl) encNodeTbl :=
    ComputableInPolyTime.snd _ _
  have hp1 := (ComputableInPolyTime.fst encVec (encPair encVec encVec)).comp' hp
  have hp21 := (ComputableInPolyTime.fst encVec encVec).comp'
    ((ComputableInPolyTime.snd encVec (encPair encVec encVec)).comp' hp)
  have hp22 := (ComputableInPolyTime.snd encVec encVec).comp'
    ((ComputableInPolyTime.snd encVec (encPair encVec encVec)).comp' hp)
  have hu1 := (ComputableInPolyTime.fst encVec (encPair encVec encVec)).comp' hu
  have hu21 := (ComputableInPolyTime.fst encVec encVec).comp'
    ((ComputableInPolyTime.snd encVec (encPair encVec encVec)).comp' hu)
  have hu22 := (ComputableInPolyTime.snd encVec encVec).comp'
    ((ComputableInPolyTime.snd encVec (encPair encVec encVec)).comp' hu)
  have hu21_add1 := computableInPolyTime_dpAdd1Vec.comp' (hn.prod hu21)
  have hbest := computableInPolyTime_dpMaxVec.comp'
    ((hn.prod hu1).prod (computableInPolyTime_dpMaxVec.comp' ((hn.prod hu21_add1).prod hu22)))
  have huAl := computableInPolyTime_dpMaxVec.comp' ((hn.prod hu21).prod hu22)
  have huAny := computableInPolyTime_dpMaxVec.comp' ((hn.prod hu1).prod huAl)
  have hnewDel := computableInPolyTime_dpConv.comp' ((hn.prod hp1).prod hbest)
  have hnewAll := computableInPolyTime_dpConv.comp' ((hn.prod hp21).prod hu1)
  have hnewHas := computableInPolyTime_dpMaxVec.comp'
    ((hn.prod (computableInPolyTime_dpConv.comp' ((hn.prod hp22).prod huAny))).prod
      (computableInPolyTime_dpConv.comp' ((hn.prod hp21).prod huAl)))
  exact (hnewDel.prod (hnewAll.prod hnewHas)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_dpFinishComp :
    ComputableInPolyTime (fun p : (ℕ × Bool) × DPNodeTable => dpFinishComp p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBool) encNodeTbl) encVec := by
  have hn : ComputableInPolyTime (fun p : (ℕ × Bool) × DPNodeTable => p.1.1)
      (encPair (encPair encUnary encBool) encNodeTbl) encUnary :=
    (ComputableInPolyTime.fst encUnary encBool).comp' (ComputableInPolyTime.fst _ _)
  have hb : ComputableInPolyTime (fun p : (ℕ × Bool) × DPNodeTable => p.1.2)
      (encPair (encPair encUnary encBool) encNodeTbl) encBool :=
    (ComputableInPolyTime.snd encUnary encBool).comp' (ComputableInPolyTime.fst _ _)
  have hr : ComputableInPolyTime (fun p : (ℕ × Bool) × DPNodeTable => p.2)
      (encPair (encPair encUnary encBool) encNodeTbl) encNodeTbl :=
    ComputableInPolyTime.snd _ _
  have hr1 := (ComputableInPolyTime.fst encVec (encPair encVec encVec)).comp' hr
  have hr21 := (ComputableInPolyTime.fst encVec encVec).comp'
    ((ComputableInPolyTime.snd encVec (encPair encVec encVec)).comp' hr)
  have hr22 := (ComputableInPolyTime.snd encVec encVec).comp'
    ((ComputableInPolyTime.snd encVec (encPair encVec encVec)).comp' hr)
  have hmid := ComputableInPolyTime.ite' hb
    (computableInPolyTime_dpAdd1Vec.comp' (hn.prod hr21)) hr21
  exact (computableInPolyTime_dpMaxVec.comp'
    ((hn.prod hr1).prod
      (computableInPolyTime_dpMaxVec.comp' ((hn.prod hmid).prod hr22)))).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_forestDPInit :
    ComputableInPolyTime forestDPInit encTMCVInstance encDPState := by
  have hG : ComputableInPolyTime (fun x : TMCVInstance => x.graph) encTMCVInstance encGraph :=
    encTMCVInstance_graph_polyTime .id'
  have hΓ : ComputableInPolyTime (fun x : TMCVInstance => x.candidates)
      encTMCVInstance (encList encNat) := encTMCVInstance_candidates_polyTime .id'
  have hV : ComputableInPolyTime (fun x : TMCVInstance => x.graph.distinctVertices)
      encTMCVInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp' hG
  have hn : ComputableInPolyTime (fun x : TMCVInstance => x.graph.distinctVertices.length)
      encTMCVInstance encUnary := (ComputableInPolyTime.length_list encNat).comp' hV
  have hrem := ComputableInPolyTime.range.comp' hn
  have htbl : ComputableInPolyTime
      (fun x : TMCVInstance =>
        (List.range x.graph.distinctVertices.length).map fun u =>
          dpInitNode x.graph.distinctVertices.length
            (decide (x.graph.distinctVertices.getD u 0 ∈ x.candidates)))
      encTMCVInstance (encList encNodeTbl) := by
    refine ComputableInPolyTime.mapWithInput hrem ?_
    have hx := ComputableInPolyTime.fst encTMCVInstance encUnary
    have hu := ComputableInPolyTime.snd encTMCVInstance encUnary
    have hvu := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp'
      ((hV.comp' hx).prod hu)
    have hcand := ComputableInPolyTime.decide_mem (hΓ.comp' hx) hvu
    exact (computableInPolyTime_dpInitNode.comp' ((hn.comp' hx).prod hcand)).of_enc_eq fun p => by
      congr 1
  have hacc : ComputableInPolyTime
      (fun x : TMCVInstance =>
        (List.range (x.graph.distinctVertices.length + 1)).map fun c => if c == 0 then 1 else 0)
      encTMCVInstance encVec := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp'
        (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const (encOut := encUnary) 1))) ?_
    exact ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const (encOut := encUnary) 0))
      (ComputableInPolyTime.const (encOut := encUnary) 1)
      (ComputableInPolyTime.const (encOut := encUnary) 0)
  exact (hrem.prod (htbl.prod hacc)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_listIsEmpty {α : Type} {encA : α ↪ List Bool} :
    ComputableInPolyTime (fun l : List α => l.isEmpty) (encList encA) encBool := by
  have heq : (fun l : List α => l.isEmpty) = fun l => (l.length == 0) := by
    funext l; cases l <;> rfl
  rw [heq]
  exact ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_list encA)
    (ComputableInPolyTime.const (encOut := encUnary) 0)

private def stepLeaves (p : TMCVInstance × DPState) : List ℕ :=
  p.2.1.filter fun u =>
    decide ((p.2.1.filter fun w =>
      p.1.graph.adjBool (p.1.graph.distinctVertices.getD u 0)
        (p.1.graph.distinctVertices.getD w 0)).length ≤ 1)

private def stepU (p : TMCVInstance × DPState) : ℕ :=
  (stepLeaves p).headD 0

private def stepRem' (p : TMCVInstance × DPState) : List ℕ :=
  p.2.1.filter fun w => !(w == stepU p)

private def stepNbrs (p : TMCVInstance × DPState) : List ℕ :=
  (stepRem' p).filter fun w =>
    p.1.graph.adjBool (p.1.graph.distinctVertices.getD (stepU p) 0)
      (p.1.graph.distinctVertices.getD w 0)

private def stepHasEdge (p : TMCVInstance × DPState) : Bool :=
  !(p.1.graph.distinctVertices.filter fun w =>
    p.1.graph.adjBool (p.1.graph.distinctVertices.getD (stepU p) 0) w).isEmpty

private lemma computableInPolyTime_getNode :
    ComputableInPolyTime
      (fun q : (List DPNodeTable × ℕ) × DPNodeTable => q.1.1.getD q.1.2 q.2)
      (encPair (encPair (encList encNodeTbl) encUnary) encNodeTbl) encNodeTbl := by
  let encL := encPair (encList encNodeTbl) encUnary
  have h1 := ComputableInPolyTime.listGetD (encA := encNodeTbl) (encL := encList encNodeTbl)
    (dpZeroNode 0)
  have hlen := (ComputableInPolyTime.length_list encNodeTbl).comp'
    ((ComputableInPolyTime.fst (encList encNodeTbl) encUnary).comp'
      (ComputableInPolyTime.fst encL encNodeTbl))
  have hidx := (ComputableInPolyTime.snd (encList encNodeTbl) encUnary).comp'
    (ComputableInPolyTime.fst encL encNodeTbl)
  have hlt := ComputableInPolyTime.unary_lt' hidx hlen
  exact (ComputableInPolyTime.ite' hlt (h1.comp' (ComputableInPolyTime.fst encL encNodeTbl))
    (ComputableInPolyTime.snd encL encNodeTbl)).of_enc_eq fun q => by
      by_cases h : q.1.2 < q.1.1.length
      · simp [h]
      · simp [h]

private lemma computableInPolyTime_stepLeaves :
    ComputableInPolyTime stepLeaves (encPair encTMCVInstance encDPState) (encList encUnary) := by
  unfold stepLeaves
  have hx := ComputableInPolyTime.fst encTMCVInstance encDPState
  have hst := ComputableInPolyTime.snd encTMCVInstance encDPState
  have hG := encTMCVInstance_graph_polyTime hx
  have hV := Graph.computableInPolyTime_distinctVertices.comp' hG
  have hrem := (ComputableInPolyTime.fst (encList encUnary)
    (encPair (encList encNodeTbl) encVec)).comp' hst
  refine ComputableInPolyTime.filterWithInput hrem ?_
  have hnb : ComputableInPolyTime
      (fun q : (TMCVInstance × DPState) × ℕ =>
        q.1.2.1.filter fun w =>
          q.1.1.graph.adjBool (q.1.1.graph.distinctVertices.getD q.2 0)
            (q.1.1.graph.distinctVertices.getD w 0))
      (encPair (encPair encTMCVInstance encDPState) encUnary) (encList encUnary) := by
    let encP := encPair encTMCVInstance encDPState
    refine ComputableInPolyTime.filterWithInput
      (hrem.comp' (ComputableInPolyTime.fst encP encUnary)) ?_
    have hq := ComputableInPolyTime.fst (encPair encP encUnary) encUnary
    have hp := (ComputableInPolyTime.fst encP encUnary).comp' hq
    have hu := (ComputableInPolyTime.snd encP encUnary).comp' hq
    have hw := ComputableInPolyTime.snd (encPair encP encUnary) encUnary
    have hvu := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp'
      ((hV.comp' hp).prod hu)
    have hvw := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp'
      ((hV.comp' hp).prod hw)
    exact Graph.computableInPolyTime_adjBool.comp' (((hG.comp' hp).prod hvu).prod hvw)
  exact ComputableInPolyTime.unary_le' ((ComputableInPolyTime.length_list encUnary).comp' hnb)
    (ComputableInPolyTime.const (encOut := encUnary) 1)

private lemma computableInPolyTime_stepU :
    ComputableInPolyTime stepU (encPair encTMCVInstance encDPState) encUnary :=
  (ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp'
    computableInPolyTime_stepLeaves

private lemma computableInPolyTime_stepRem' :
    ComputableInPolyTime stepRem' (encPair encTMCVInstance encDPState) (encList encUnary) := by
  unfold stepRem'
  have hst := ComputableInPolyTime.snd encTMCVInstance encDPState
  have hrem := (ComputableInPolyTime.fst (encList encUnary)
    (encPair (encList encNodeTbl) encVec)).comp' hst
  refine ComputableInPolyTime.filterWithInput hrem ?_
  have hp := ComputableInPolyTime.fst (encPair encTMCVInstance encDPState) encUnary
  have hw := ComputableInPolyTime.snd (encPair encTMCVInstance encDPState) encUnary
  exact ComputableInPolyTime.bool_not.comp'
    (ComputableInPolyTime.unary_beq hw (computableInPolyTime_stepU.comp' hp))

private lemma computableInPolyTime_stepNbrs :
    ComputableInPolyTime stepNbrs (encPair encTMCVInstance encDPState) (encList encUnary) := by
  unfold stepNbrs
  have hx := ComputableInPolyTime.fst encTMCVInstance encDPState
  have hG := encTMCVInstance_graph_polyTime hx
  have hV := Graph.computableInPolyTime_distinctVertices.comp' hG
  refine ComputableInPolyTime.filterWithInput computableInPolyTime_stepRem' ?_
  have hp := ComputableInPolyTime.fst (encPair encTMCVInstance encDPState) encUnary
  have hw := ComputableInPolyTime.snd (encPair encTMCVInstance encDPState) encUnary
  have hvu := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp'
    ((hV.comp' hp).prod (computableInPolyTime_stepU.comp' hp))
  have hvw := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp'
    ((hV.comp' hp).prod hw)
  exact Graph.computableInPolyTime_adjBool.comp' (((hG.comp' hp).prod hvu).prod hvw)

private lemma computableInPolyTime_stepHasEdge :
    ComputableInPolyTime stepHasEdge (encPair encTMCVInstance encDPState) encBool := by
  unfold stepHasEdge
  have hx := ComputableInPolyTime.fst encTMCVInstance encDPState
  have hG := encTMCVInstance_graph_polyTime hx
  have hV := Graph.computableInPolyTime_distinctVertices.comp' hG
  refine ComputableInPolyTime.bool_not.comp'
    ((computableInPolyTime_listIsEmpty (encA := encNat)).comp' ?_)
  refine ComputableInPolyTime.filterWithInput hV ?_
  have hp := ComputableInPolyTime.fst (encPair encTMCVInstance encDPState) encNat
  have hw := ComputableInPolyTime.snd (encPair encTMCVInstance encDPState) encNat
  have hvu := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp'
    ((hV.comp' hp).prod (computableInPolyTime_stepU.comp' hp))
  exact Graph.computableInPolyTime_adjBool.comp' (((hG.comp' hp).prod hvu).prod hw)

private lemma computableInPolyTime_forestDPStep :
    ComputableInPolyTime (fun p : TMCVInstance × DPState => forestDPStep p.1 p.2)
      (encPair encTMCVInstance encDPState) encDPState := by
  have hx := ComputableInPolyTime.fst encTMCVInstance encDPState
  have hst := ComputableInPolyTime.snd encTMCVInstance encDPState
  have hG := encTMCVInstance_graph_polyTime hx
  have hV := Graph.computableInPolyTime_distinctVertices.comp' hG
  have hn := (ComputableInPolyTime.length_list encNat).comp' hV
  have htbl := (ComputableInPolyTime.fst (encList encNodeTbl) encVec).comp'
    ((ComputableInPolyTime.snd (encList encUnary) (encPair (encList encNodeTbl) encVec)).comp' hst)
  have hacc := (ComputableInPolyTime.snd (encList encNodeTbl) encVec).comp'
    ((ComputableInPolyTime.snd (encList encUnary) (encPair (encList encNodeTbl) encVec)).comp' hst)
  have hzero := computableInPolyTime_dpZeroNode.comp' hn
  have huTbl := computableInPolyTime_getNode.comp'
    ((htbl.prod computableInPolyTime_stepU).prod hzero)
  have hcomp := computableInPolyTime_dpFinishComp.comp'
    ((hn.prod computableInPolyTime_stepHasEdge).prod huTbl)
  have hbranch1 := computableInPolyTime_stepRem'.prod
    (htbl.prod (computableInPolyTime_dpConv.comp' ((hn.prod hacc).prod hcomp)))
  have hpIdx := (ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp'
    computableInPolyTime_stepNbrs
  have hpTbl := computableInPolyTime_getNode.comp' ((htbl.prod hpIdx).prod hzero)
  have hnewP := computableInPolyTime_dpFoldChild.comp' ((hn.prod hpTbl).prod huTbl)
  have htbl' : ComputableInPolyTime
      (fun p : TMCVInstance × DPState =>
        (List.range p.1.graph.distinctVertices.length).map fun i =>
          if i == (stepNbrs p).headD 0 then
            dpFoldChild p.1.graph.distinctVertices.length
              (p.2.2.1.getD ((stepNbrs p).headD 0) (dpZeroNode p.1.graph.distinctVertices.length))
              (p.2.2.1.getD (stepU p) (dpZeroNode p.1.graph.distinctVertices.length))
          else p.2.2.1.getD i (dpZeroNode p.1.graph.distinctVertices.length))
      (encPair encTMCVInstance encDPState) (encList encNodeTbl) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hn) ?_
    have hq := ComputableInPolyTime.fst (encPair encTMCVInstance encDPState) encUnary
    have hi := ComputableInPolyTime.snd (encPair encTMCVInstance encDPState) encUnary
    exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hi (hpIdx.comp' hq))
      (hnewP.comp' hq)
      (computableInPolyTime_getNode.comp' (((htbl.comp' hq).prod hi).prod (hzero.comp' hq)))
  have hbranch2 := computableInPolyTime_stepRem'.prod (htbl'.prod hacc)
  have hinner := ComputableInPolyTime.ite'
    (computableInPolyTime_listIsEmpty.comp' computableInPolyTime_stepNbrs) hbranch1 hbranch2
  have htotal := ComputableInPolyTime.ite'
    (computableInPolyTime_listIsEmpty.comp' computableInPolyTime_stepLeaves) hst hinner
  exact htotal.of_enc_eq fun _ => rfl

private lemma stateBounded_iterate (x : TMCVInstance) (i : ℕ) :
    DPStateBounded x.graph.distinctVertices.length ((forestDPStep x)^[i] (forestDPInit x)) := by
  induction i with
  | zero => exact dpStateBounded_init x
  | succ i ih => rw [Function.iterate_succ_apply']; exact dpStateBounded_step x ih

/-- `forestDP` is computable in polynomial time (unary output) on all `TMCVInstance` inputs. -/
theorem computableInPolyTime_forestDP :
    ComputableInPolyTime forestDP encTMCVInstance encUnary := by
  have hG : ComputableInPolyTime (fun x : TMCVInstance => x.graph) encTMCVInstance encGraph :=
    encTMCVInstance_graph_polyTime .id'
  have hV : ComputableInPolyTime (fun x : TMCVInstance => x.graph.distinctVertices)
      encTMCVInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp' hG
  have hn : ComputableInPolyTime (fun x : TMCVInstance => x.graph.distinctVertices.length)
      encTMCVInstance encUnary := (ComputableInPolyTime.length_list encNat).comp' hV
  have hbud : ComputableInPolyTime (fun x : TMCVInstance => x.budget) encTMCVInstance encNat :=
    encTMCVInstance_budget_polyTime .id'
  have hpolyN : PolyBounded (fun x : TMCVInstance => (encTMCVInstance x).length)
      (fun x => x.graph.distinctVertices.length) := hn.polyBounded
  have hpolyBound : PolyBounded (fun x : TMCVInstance => (encTMCVInstance x).length)
      (fun x => dpStateBound x.graph.distinctVertices.length) := by
    unfold dpStateBound
    have hc1 := PolyBounded.const (size := fun x : TMCVInstance => (encTMCVInstance x).length) 1
    have hc2 := PolyBounded.const (size := fun x : TMCVInstance => (encTMCVInstance x).length) 2
    have hc5 := PolyBounded.const (size := fun x : TMCVInstance => (encTMCVInstance x).length) 5
    have hn1 := hpolyN.add hc1
    have hb1 := hn1.mul ((hc2.mul hn1).add hc1)
    have hb2 := (hc5.mul hb1).add hc2
    exact ((hc2.mul (hpolyN.mul ((hc2.mul hpolyN).add hc1))).add hc1).add
      (((hc2.mul (hpolyN.mul ((hc2.mul hb2).add hc1))).add hc1).add hb1)
  have hfinal : ComputableInPolyTime
      (fun x : TMCVInstance => (forestDPStep x)^[x.graph.distinctVertices.length] (forestDPInit x))
      encTMCVInstance encDPState := by
    refine ComputableInPolyTime.iterateWith .id' hn computableInPolyTime_forestDPInit
      computableInPolyTime_forestDPStep hpolyBound ?_
    intro x i _
    exact length_encDPState_le (stateBounded_iterate x i)
  have hacc := (ComputableInPolyTime.snd (encList encNodeTbl) encVec).comp'
    ((ComputableInPolyTime.snd (encList encUnary) (encPair (encList encNodeTbl) encVec)).comp'
      hfinal)
  have hvals : ComputableInPolyTime
      (fun x : TMCVInstance =>
        ((List.range (x.graph.distinctVertices.length + 1)).filter fun c =>
          decide (c ≤ x.budget)).map fun c =>
            ((forestDPStep x)^[x.graph.distinctVertices.length] (forestDPInit x)).2.2.getD c 0)
      encTMCVInstance encVec := by
    have hfilt : ComputableInPolyTime
        (fun x : TMCVInstance =>
          (List.range (x.graph.distinctVertices.length + 1)).filter fun c => decide (c ≤ x.budget))
        encTMCVInstance (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp'
          (ComputableInPolyTime.unary_add' hn
            (ComputableInPolyTime.const (encOut := encUnary) 1))) ?_
      exact ComputableInPolyTime.binary_le'
        (ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd _ _))
        (hbud.comp' (ComputableInPolyTime.fst _ _))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact (ComputableInPolyTime.listGetD (encA := encUnary) (encL := encVec) 0).comp'
      ((hacc.comp' (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hres := ComputableInPolyTime.unary_sub' (computableInPolyTime_foldlMax.comp' hvals)
    (ComputableInPolyTime.const (encOut := encUnary) 1)
  exact hres.of_enc_eq fun _ => rfl

/-! ### Polynomial-Time Degeneracy Recognition and Main Theorem 4 -/

private def kCoreVertsList (G : Cslib.Complexity.Graph) (k : ℕ) : List ℕ :=
  G.distinctVertices.filter fun v => decide (v ∈ kCoreListOn G G.distinctVertices k)

private lemma computableInPolyTime_kCoreVertsList (k : ℕ) :
    ComputableInPolyTime (fun G : Cslib.Complexity.Graph => kCoreVertsList G k)
      encGraph (encList encNat) := by
  unfold kCoreVertsList
  have hV := Graph.computableInPolyTime_distinctVertices
  have hK : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => kCoreListOn G G.distinctVertices k)
      encGraph (encList encNat) :=
    computableInPolyTime_kCoreListOn.comp'
      ((ComputableInPolyTime.id'.prod hV).prod (ComputableInPolyTime.const (encOut := encUnary) k))
  refine ComputableInPolyTime.filterWithInput hV ?_
  exact ComputableInPolyTime.decide_mem (hK.comp' (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _)

private lemma kCoreVertsList_isEmpty_iff_degeneracy_lt (x : TMCVInstance) (k : ℕ) (hk : 1 ≤ k) :
    (kCoreVertsList x.graph k).isEmpty = true ↔ x.degeneracy < k := by
  let V := x.graph.distinctVertices
  let G := x.graph.induced
  let e : (⟨V, x.graph.edges⟩ : Cslib.Complexity.Graph).induced ≃g G :=
    { toFun := fun z => ⟨z.1, Graph.mem_distinctVertices.mp z.2⟩
      invFun := fun z => ⟨z.1, Graph.mem_distinctVertices.mpr z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [TMCVInstance.degeneracy_eq, List.isEmpty_iff]
  by_cases hneV : Nonempty {w : ℕ // w ∈ x.graph.vertices}
  · have hiff := kCoreVerts_nonempty_iff_le_degeneracy G k
    constructor
    · intro hnil
      by_contra hge
      have hle : k ≤ G.degeneracy := Nat.le_of_not_lt hge
      obtain ⟨v, hv⟩ := hiff.mpr hle
      have hvV : v.1 ∈ V := Graph.mem_distinctVertices.mpr v.2
      have hmem : v.1 ∈ kCoreVertsList x.graph k :=
        List.mem_filter.mpr ⟨hvV, decide_eq_true
          ((mem_kCoreListOn_iff (G := x.graph) x.graph.nodup_distinctVertices k ⟨v.1, hvV⟩).mpr
            ((Iso.mem_kCoreVerts_iff e k ⟨v.1, hvV⟩).mp hv))⟩
      rw [hnil] at hmem
      exact List.not_mem_nil hmem
    · intro hlt
      by_contra hne
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
      rcases List.mem_filter.mp hv with ⟨hvV, hvK⟩
      have hmem : e ⟨v, hvV⟩ ∈ kCoreVerts G k :=
        (Iso.mem_kCoreVerts_iff e k ⟨v, hvV⟩).mpr
          ((mem_kCoreListOn_iff (G := x.graph) x.graph.nodup_distinctVertices k ⟨v, hvV⟩).mp
            (of_decide_eq_true hvK))
      have hge := hiff.mp ⟨e ⟨v, hvV⟩, hmem⟩
      dsimp only [G] at hge
      omega
  · have : IsEmpty {w : ℕ // w ∈ x.graph.vertices} := not_nonempty_iff.mp hneV
    have hbot : G = ⊥ := Subsingleton.elim _ _
    have hV0 : V = [] := by
      cases hV : V with
      | nil => rfl
      | cons a as =>
        have haV : a ∈ V := by rw [hV]; exact List.mem_cons_self
        have ha : a ∈ x.graph.vertices := Graph.mem_distinctVertices.mp haV
        exact absurd ⟨⟨a, ha⟩⟩ hneV
    change kCoreVertsList x.graph k = [] ↔ G.degeneracy < k
    rw [hbot, SimpleGraph.degeneracy_bot]
    constructor
    · intro _; omega
    · intro _; simp [kCoreVertsList, V, hV0]

private lemma mem_TMCV_iff_le_opt (x : TMCVDecisionInstance) :
    x ∈ TMCV ↔ x.threshold ≤ x.inst.opt := by
  rw [mem_TMCV_iff, ← le_tmcvOpt_iff, ← TMCVInstance.opt_eq]

/-- **Theorem 4 (`D(G) ≤ 1`, `main.tex:573-620`)**: `TMCV` restricted to graphs of degeneracy at
most `1` (forests) is decidable in polynomial time (`P`). -/
theorem tmcv_degeneracy_le_one_mem_P :
    {x : TMCVDecisionInstance | x.inst.degeneracy ≤ 1 ∧ x ∈ TMCV} ∈ P encTMCVDecisionInstance := by
  let decider : TMCVDecisionInstance → Bool := fun x =>
    (kCoreVertsList x.inst.graph 2).isEmpty && decide (x.threshold ≤ forestDP x.inst)
  refine ⟨decider, ?_, ?_⟩
  · have hinst : ComputableInPolyTime (fun x : TMCVDecisionInstance => x.inst)
        encTMCVDecisionInstance encTMCVInstance := encTMCVDecisionInstance_inst_polyTime .id'
    have hthr : ComputableInPolyTime (fun x : TMCVDecisionInstance => x.threshold)
        encTMCVDecisionInstance encNat := encTMCVDecisionInstance_threshold_polyTime .id'
    have hG : ComputableInPolyTime (fun x : TMCVDecisionInstance => x.inst.graph)
        encTMCVDecisionInstance encGraph := encTMCVInstance_graph_polyTime hinst
    have hdeg1 := computableInPolyTime_listIsEmpty.comp'
      ((computableInPolyTime_kCoreVertsList 2).comp' hG)
    have hdp := ComputableInPolyTime.unary_to_binary.comp'
      (computableInPolyTime_forestDP.comp' hinst)
    exact ComputableInPolyTime.bool_and' hdeg1 (ComputableInPolyTime.binary_le' hthr hdp)
  · intro x
    simp only [decider, Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq,
      kCoreVertsList_isEmpty_iff_degeneracy_lt x.inst 2 (by omega)]
    constructor
    · rintro ⟨hdeg, hmem⟩
      have hlt2 : x.inst.degeneracy < 2 := by omega
      have hopt : x.threshold ≤ x.inst.opt := (mem_TMCV_iff_le_opt x).mp hmem
      exact ⟨hlt2, by rwa [forestDP_eq_opt hdeg]⟩
    · rintro ⟨hlt2, hle⟩
      have hdeg : x.inst.degeneracy ≤ 1 := by omega
      rw [forestDP_eq_opt hdeg] at hle
      exact ⟨hdeg, (mem_TMCV_iff_le_opt x).mpr hle⟩

/-- **Theorem 4 (`D(G) = 1`, `main.tex:573-620`)**: `TMCV` restricted to graphs of exact
degeneracy `1` (nonempty-edge forests) is decidable in polynomial time (`P`). -/
theorem tmcv_degeneracy_one_mem_P :
    {x : TMCVDecisionInstance | x.inst.degeneracy = 1 ∧ x ∈ TMCV} ∈ P encTMCVDecisionInstance := by
  let decider : TMCVDecisionInstance → Bool := fun x =>
    (kCoreVertsList x.inst.graph 2).isEmpty &&
      !(kCoreVertsList x.inst.graph 1).isEmpty &&
      decide (x.threshold ≤ forestDP x.inst)
  refine ⟨decider, ?_, ?_⟩
  · have hinst : ComputableInPolyTime (fun x : TMCVDecisionInstance => x.inst)
        encTMCVDecisionInstance encTMCVInstance := encTMCVDecisionInstance_inst_polyTime .id'
    have hthr : ComputableInPolyTime (fun x : TMCVDecisionInstance => x.threshold)
        encTMCVDecisionInstance encNat := encTMCVDecisionInstance_threshold_polyTime .id'
    have hG : ComputableInPolyTime (fun x : TMCVDecisionInstance => x.inst.graph)
        encTMCVDecisionInstance encGraph := encTMCVInstance_graph_polyTime hinst
    have hlt2 := computableInPolyTime_listIsEmpty.comp'
      ((computableInPolyTime_kCoreVertsList 2).comp' hG)
    have hge1 := ComputableInPolyTime.bool_not.comp'
      (computableInPolyTime_listIsEmpty.comp' ((computableInPolyTime_kCoreVertsList 1).comp' hG))
    have hdp := ComputableInPolyTime.unary_to_binary.comp'
      (computableInPolyTime_forestDP.comp' hinst)
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlt2 hge1)
      (ComputableInPolyTime.binary_le' hthr hdp)
  · intro x
    simp only [decider, Set.mem_ofPred_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    have h2 := kCoreVertsList_isEmpty_iff_degeneracy_lt x.inst 2 (by omega)
    have h1 := kCoreVertsList_isEmpty_iff_degeneracy_lt x.inst 1 (by omega)
    constructor
    · rintro ⟨hdeg, hmem⟩
      have hlt2 : (kCoreVertsList x.inst.graph 2).isEmpty = true := h2.mpr (by omega)
      have hne1 : (kCoreVertsList x.inst.graph 1).isEmpty = false := by
        cases hc : (kCoreVertsList x.inst.graph 1).isEmpty with
        | false => rfl
        | true => have := h1.mp hc; omega
      have hopt : x.threshold ≤ x.inst.opt := (mem_TMCV_iff_le_opt x).mp hmem
      exact ⟨⟨hlt2, hne1⟩, by rwa [forestDP_eq_opt hdeg.le]⟩
    · rintro ⟨⟨hlt2, hne1⟩, hle⟩
      have hlt2' := h2.mp hlt2
      have hge1 : ¬(x.inst.degeneracy < 1) := fun h => by
        have := h1.mpr h; rw [hne1] at this; exact Bool.false_ne_true this
      have hdeg : x.inst.degeneracy = 1 := by omega
      rw [forestDP_eq_opt hdeg.le] at hle
      exact ⟨hdeg, (mem_TMCV_iff_le_opt x).mpr hle⟩

/-- Promise-problem formulation of Theorem 4 on forests (`D(G) ≤ 1`). -/
theorem tmcv_degeneracy_le_one_mem_PromiseP :
    PromiseProblem.restrict (PromiseProblem.ofSet TMCV) {x | x.inst.degeneracy ≤ 1} ∈
      PromiseP encTMCVDecisionInstance := by
  obtain ⟨d, hd, hiff⟩ := tmcv_degeneracy_le_one_mem_P
  rw [mem_PromiseP_iff]
  refine ⟨d, hd, ?_, ?_⟩
  · intro x hx
    rw [PromiseProblem.yes_restrict, PromiseProblem.yes_ofSet] at hx
    exact (hiff x).mp ⟨hx.2, hx.1⟩
  · intro x hx
    rw [PromiseProblem.no_restrict, PromiseProblem.no_ofSet] at hx
    cases hd' : d x with
    | false => rfl
    | true => exact absurd ((hiff x).mpr hd').2 hx.1

/-- Promise-problem formulation of Theorem 4 on exact degeneracy `D(G) = 1`. -/
theorem tmcv_degeneracy_one_mem_PromiseP :
    PromiseProblem.restrict (PromiseProblem.ofSet TMCV) {x | x.inst.degeneracy = 1} ∈
      PromiseP encTMCVDecisionInstance := by
  obtain ⟨d, hd, hiff⟩ := tmcv_degeneracy_one_mem_P
  rw [mem_PromiseP_iff]
  refine ⟨d, hd, ?_, ?_⟩
  · intro x hx
    rw [PromiseProblem.yes_restrict, PromiseProblem.yes_ofSet] at hx
    exact (hiff x).mp ⟨hx.2, hx.1⟩
  · intro x hx
    rw [PromiseProblem.no_restrict, PromiseProblem.no_ofSet] at hx
    cases hd' : d x with
    | false => rfl
    | true => exact absurd ((hiff x).mpr hd').2 hx.1

/-- Intended-domain non-vacuity witness for Theorem 4: the 3-vertex path `0 - 1 - 2` with center
candidate `[1]` and budget `1` has exact degeneracy `1`, optimal TMCV objective `2`, and
`forestDP = 2`. -/
theorem tmcv_degeneracy_one_nonvacuous :
    ∃ x : TMCVDecisionInstance,
      x.inst.degeneracy = 1 ∧ x.inst.opt = 2 ∧ x ∈ TMCV ∧ forestDP x.inst = 2 := by
  let G : Cslib.Complexity.Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
  let inst : TMCVInstance := ⟨G, [1], 1⟩
  let x : TMCVDecisionInstance := ⟨inst, 2⟩
  let v0 : {w : ℕ // w ∈ G.vertices} := ⟨0, by simp [G]⟩
  let v1 : {w : ℕ // w ∈ G.vertices} := ⟨1, by simp [G]⟩
  let v2 : {w : ℕ // w ∈ G.vertices} := ⟨2, by simp [G]⟩
  have hadj01 : G.induced.Adj v0 v1 := by
    rw [Graph.induced_adj, ← Graph.adjBool_eq_true_iff]; decide
  have hadj_v0 : ∀ w : {z : ℕ // z ∈ G.vertices}, G.induced.Adj v0 w → w = v1 := by
    intro ⟨w, hw⟩ hadj
    have hw' : w = 0 ∨ w = 1 ∨ w = 2 := by simpa [G] using hw
    rw [Graph.induced_adj, ← Graph.adjBool_eq_true_iff] at hadj
    dsimp only [v0] at hadj
    rcases hw' with rfl | rfl | rfl
    · exact absurd hadj (by decide)
    · rfl
    · exact absurd hadj (by decide)
  have hadj_v2 : ∀ w : {z : ℕ // z ∈ G.vertices}, G.induced.Adj v2 w → w = v1 := by
    intro ⟨w, hw⟩ hadj
    have hw' : w = 0 ∨ w = 1 ∨ w = 2 := by simpa [G] using hw
    rw [Graph.induced_adj, ← Graph.adjBool_eq_true_iff] at hadj
    dsimp only [v2] at hadj
    rcases hw' with rfl | rfl | rfl
    · exact absurd hadj (by decide)
    · rfl
    · exact absurd hadj (by decide)
  have hdeg_le1 : inst.degeneracy ≤ 1 := by
    rw [TMCVInstance.degeneracy_eq, SimpleGraph.degeneracy_le_iff_of_finite,
      SimpleGraph.isSubgraphDegenerate_iff_forall_induce]
    dsimp only [inst]
    intro S hSne
    by_cases h0 : v0 ∈ S
    · refine ⟨⟨v0, h0⟩, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      by_cases h1 : v1 ∈ S
      · have hsub : (G.induced.induce (S : Set _)).neighborFinset ⟨v0, h0⟩ ⊆ {⟨v1, h1⟩} := by
          intro w hw
          have hadj : G.induced.Adj v0 w.1 := by simpa [SimpleGraph.mem_neighborFinset] using hw
          exact Finset.mem_singleton.mpr (Subtype.ext (hadj_v0 w.1 hadj))
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hempty : (G.induced.induce (S : Set _)).neighborFinset ⟨v0, h0⟩ = ∅ := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
          intro hadj
          exact h1 (hadj_v0 w.1 hadj ▸ w.2)
        rw [hempty]; simp
    · by_cases h2 : v2 ∈ S
      · refine ⟨⟨v2, h2⟩, ?_⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        by_cases h1 : v1 ∈ S
        · have hsub : (G.induced.induce (S : Set _)).neighborFinset ⟨v2, h2⟩ ⊆ {⟨v1, h1⟩} := by
            intro w hw
            have hadj : G.induced.Adj v2 w.1 := by simpa [SimpleGraph.mem_neighborFinset] using hw
            exact Finset.mem_singleton.mpr (Subtype.ext (hadj_v2 w.1 hadj))
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hempty : (G.induced.induce (S : Set _)).neighborFinset ⟨v2, h2⟩ = ∅ := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
            intro hadj
            exact h1 (hadj_v2 w.1 hadj ▸ w.2)
          rw [hempty]; simp
      · obtain ⟨w, hwS⟩ := hSne
        have hw1 : w = v1 := by
          rcases w with ⟨u, hu⟩
          have hu' : u = 0 ∨ u = 1 ∨ u = 2 := by simpa [G] using hu
          rcases hu' with rfl | rfl | rfl
          · exact absurd hwS h0
          · rfl
          · exact absurd hwS h2
        have h1 : v1 ∈ S := hw1 ▸ hwS
        refine ⟨⟨v1, h1⟩, ?_⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hempty : (G.induced.induce (S : Set _)).neighborFinset ⟨v1, h1⟩ = ∅ := by
          ext z
          simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
          intro hadj
          rcases z with ⟨⟨u, hu⟩, huS⟩
          have hu' : u = 0 ∨ u = 1 ∨ u = 2 := by simpa [G] using hu
          rcases hu' with rfl | rfl | rfl
          · exact h0 huS
          · exact G.induced.irrefl hadj
          · exact h2 huS
        rw [hempty]; simp
  have hdeg_ge1 : 1 ≤ inst.degeneracy := by
    by_contra hlt
    have h0 : inst.degeneracy ≤ 0 := by omega
    rw [TMCVInstance.degeneracy_eq, SimpleGraph.degeneracy_le_iff_of_finite,
      SimpleGraph.isSubgraphDegenerate_iff_forall_induce] at h0
    dsimp only [inst] at h0
    let S : Finset {w : ℕ // w ∈ G.vertices} := {v0, v1}
    obtain ⟨⟨w, hwS⟩, hwdeg⟩ := h0 S (Finset.insert_nonempty v0 {v1})
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hwdeg
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hwS) with rfl | hw1
    · have hmem : (⟨v1, Finset.mem_coe.mpr (by simp [S])⟩ : (S : Set _)) ∈
          (G.induced.induce (S : Set _)).neighborFinset ⟨v0, hwS⟩ :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj01
      have hpos : 0 < ((G.induced.induce (S : Set _)).neighborFinset ⟨v0, hwS⟩).card :=
        Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    · have hw1' : w = v1 := Finset.mem_singleton.mp hw1
      subst hw1'
      have hmem : (⟨v0, Finset.mem_coe.mpr (by simp [S])⟩ : (S : Set _)) ∈
          (G.induced.induce (S : Set _)).neighborFinset ⟨v1, hwS⟩ :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj01.symm
      have hpos : 0 < ((G.induced.induce (S : Set _)).neighborFinset ⟨v1, hwS⟩).card :=
        Finset.card_pos.mpr ⟨_, hmem⟩
      omega
  have hdeg1 : inst.degeneracy = 1 := by omega
  have hdp2 : forestDP inst = 2 := by decide
  have hopt2 : inst.opt = 2 := (forestDP_eq_opt hdeg1.le).symm.trans hdp2
  exact ⟨x, hdeg1, hopt2, (mem_TMCV_iff_le_opt x).mpr (le_of_eq hopt2.symm), hdp2⟩

end Theorem4

end Papers.arxiv_2012_10036
