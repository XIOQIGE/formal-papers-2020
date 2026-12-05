module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Garg, Mika Göös, Pritish Kamath,
   Dmitry Sokolov, "Monotone Circuit Lower Bounds from Resolution", toc-v016a013, DOI:
   https://doi.org/10.4086/toc.2020.v016a013. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v016a013.Defs
public import Papers.toc_v016a013.Models
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof-system equivalences: Resolution and Cutting Planes (Sections 2.2 and 3.1)

This module formalizes the proof-complexity model bridges of Sections 2.2 and 3.1 of
*Monotone Circuit Lower Bounds from Resolution*:

* **Conjunction-DAGs ↔ Resolution** (`clauseOfPartialAssign`, `exists_conjDAG_of_resolution`,
  `exists_resolution_of_conjDAG`, `refutableInWidth_iff_exists_conjDAG`,
  `refutableInSize_iff_exists_conjDAG`, `paper.md:81`).
* **Linear-threshold `L`-DAGs and Cutting Planes → triangle-DAGs** (`LinearThreshold`,
  `FDAG.ofLinearThreshold`, `exists_triDAG_of_cuttingPlanes`,
  `triDAG_bipartition_le_of_cuttingPlanes`, `paper.md:128`).
-/

public section

namespace Papers.toc_v016a013

open Finset Cslib.Logic.PL

/-! ### Conjunction-DAGs ↔ Resolution (`paper.md:81`) -/

/-- The clause whose falsifying assignments form the subcube `ρ.subcube`:
`∨_{i ∈ fix ρ} (x_i ≠ ρ(i))`. -/
noncomputable def clauseOfPartialAssign {n : ℕ} (ρ : PartialAssign n) : Clause (Fin n) :=
  (ρ.fix.toList).map fun i => (i, !((ρ i).getD false))

theorem width_clauseOfPartialAssign {n : ℕ} (ρ : PartialAssign n) :
    (clauseOfPartialAssign ρ).width ≤ ρ.width := by
  calc (clauseOfPartialAssign ρ).width
      ≤ (clauseOfPartialAssign ρ).length := List.toFinset_card_le _
    _ = ρ.width := by rw [PartialAssign.width_eq_card_fix]; simp [clauseOfPartialAssign]

private theorem clause_eval_eq_false_iff {V : Type*} (z : V → Bool) (c : Clause V) :
    c.eval z = false ↔ ∀ l ∈ c, z l.1 = !l.2 := by
  rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff]
  push Not
  refine forall₂_congr fun l _ => ?_
  cases z l.1 <;> cases l.2 <;> decide

theorem eval_clauseOfPartialAssign_eq_false_iff {n : ℕ} (ρ : PartialAssign n)
    (z : Fin n → Bool) :
    (clauseOfPartialAssign ρ).eval z = false ↔ z ∈ ρ.subcube := by
  rw [clause_eval_eq_false_iff]
  simp only [clauseOfPartialAssign, List.mem_map, mem_toList, PartialAssign.mem_fix,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h i b hρi
    have h1 := h i (by simp [hρi])
    simpa [hρi] using h1
  · intro h i hi
    cases hρi : ρ i with
    | none => simp [hρi] at hi
    | some b =>
      have hzi := h i b hρi
      simp [hzi]

theorem mem_clauseOfPartialAssign_iff {n : ℕ} (ρ : PartialAssign n) (l : Literal (Fin n)) :
    l ∈ clauseOfPartialAssign ρ ↔ ρ l.1 = some (!l.2) := by
  simp only [clauseOfPartialAssign, List.mem_map, mem_toList, PartialAssign.mem_fix]
  constructor
  · rintro ⟨i, hi, heq⟩
    rcases l with ⟨j, b⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hb⟩
    cases hρi : ρ i with
    | none => simp [hρi] at hi
    | some c =>
      simp only [hρi, Option.getD_some] at hb
      have : c = !b := by cases c <;> cases b <;> simp_all
      simp [this]
  · intro h
    refine ⟨l.1, by simp [h], ?_⟩
    rcases l with ⟨j, b⟩
    simp [h]

/-- **Conjunction-DAGs ↔ Resolution (forward: Resolution proof → conjunction-DAG)** (`paper.md:81`):
a Resolution refutation `ls` of `F` yields a conjunction-DAG of size `ls.length` and width
at most `w` (whenever every clause has width `≤ w`, or `n ≤ w`). -/
theorem exists_conjDAG_of_resolution {n w : ℕ} {F : CNF (Fin n)} {ls : List (Clause (Fin n))}
    (hproof : F.IsProof ls) (hnil : [] ∈ ls) (hwidth : ∀ c ∈ ls, c.width ≤ w ∨ n ≤ w) :
    ∃ D : FDAG (ConjunctionsOfWidth n w) (cnfSearch F), D.size = ls.length := by
  classical
  let rev := ls.reverse
  have hrev_len : rev.length = ls.length := List.length_reverse
  have hnil_rev : [] ∈ rev := List.mem_reverse.mpr hnil
  obtain ⟨i_root, hi_root⟩ := List.mem_iff_get.mp hnil_rev
  have hstep : ∀ (j : Fin rev.length),
      (rev.get j ∈ F) ∨
        ∃ (l r : Fin j.val) (v : Fin n),
          (v, true) ∈ rev.get ⟨l.val, l.isLt.trans j.isLt⟩ ∧
          (v, false) ∈ rev.get ⟨r.val, r.isLt.trans j.isLt⟩ ∧
          rev.get j = (rev.get ⟨l.val, l.isLt.trans j.isLt⟩).resolvent
            (rev.get ⟨r.val, r.isLt.trans j.isLt⟩) v := by
    suffices h : ∀ (M : List (Clause (Fin n))), F.IsProof M →
        ∀ (j : Fin M.reverse.length),
          (M.reverse.get j ∈ F) ∨
            ∃ (l r : Fin j.val) (v : Fin n),
              (v, true) ∈ M.reverse.get ⟨l.val, l.isLt.trans j.isLt⟩ ∧
              (v, false) ∈ M.reverse.get ⟨r.val, r.isLt.trans j.isLt⟩ ∧
              M.reverse.get j = (M.reverse.get ⟨l.val, l.isLt.trans j.isLt⟩).resolvent
                (M.reverse.get ⟨r.val, r.isLt.trans j.isLt⟩) v from h ls hproof
    intro M hM
    induction hM with
    | nil => intro j; exact Fin.elim0 j
    | @mem M c _ hc ih =>
      intro j
      by_cases hlast : j.val < M.reverse.length
      · have hj_eq : (c :: M).reverse.get j = M.reverse.get ⟨j.val, hlast⟩ := by
          simp [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left hlast]
        rw [hj_eq]
        rcases ih ⟨j.val, hlast⟩ with hF | ⟨l, r, v, hv1, hv2, hres⟩
        · exact .inl hF
        · right
          refine ⟨l, r, v, ?_, ?_, ?_⟩
          · simpa [List.reverse_cons, List.get_eq_getElem,
              List.getElem_append_left (l.isLt.trans hlast)] using hv1
          · simpa [List.reverse_cons, List.get_eq_getElem,
              List.getElem_append_left (r.isLt.trans hlast)] using hv2
          · simpa [List.reverse_cons, List.get_eq_getElem,
              List.getElem_append_left (l.isLt.trans hlast),
              List.getElem_append_left (r.isLt.trans hlast)] using hres
      · have hjeq : j.val = M.reverse.length := by
          have := j.isLt
          simp only [List.length_reverse, List.length_cons] at this hlast ⊢
          omega
        have hget : (c :: M).reverse.get j = c := by
          simp [List.reverse_cons, List.get_eq_getElem, hjeq]
        rw [hget]; exact .inl hc
    | @resolvent M c₁ c₂ v _ h1 h2 hv1 hv2 ih =>
      intro j
      by_cases hlast : j.val < M.reverse.length
      · have hj_eq : (c₁.resolvent c₂ v :: M).reverse.get j = M.reverse.get ⟨j.val, hlast⟩ := by
          simp [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left hlast]
        rw [hj_eq]
        rcases ih ⟨j.val, hlast⟩ with hF | ⟨l, r, u, hu1, hu2, hres⟩
        · exact .inl hF
        · right
          refine ⟨l, r, u, ?_, ?_, ?_⟩
          · simpa [List.reverse_cons, List.get_eq_getElem,
              List.getElem_append_left (l.isLt.trans hlast)] using hu1
          · simpa [List.reverse_cons, List.get_eq_getElem,
              List.getElem_append_left (r.isLt.trans hlast)] using hu2
          · simpa [List.reverse_cons, List.get_eq_getElem,
              List.getElem_append_left (l.isLt.trans hlast),
              List.getElem_append_left (r.isLt.trans hlast)] using hres
      · have hjeq : j.val = M.reverse.length := by
          have := j.isLt
          simp only [List.length_reverse, List.length_cons] at this hlast ⊢
          omega
        have hget : (c₁.resolvent c₂ v :: M).reverse.get j = c₁.resolvent c₂ v := by
          simp [List.reverse_cons, List.get_eq_getElem, hjeq]
        obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp (List.mem_reverse.mpr h1)
        obtain ⟨i2, hi2⟩ := List.mem_iff_get.mp (List.mem_reverse.mpr h2)
        have hi1_lt : i1.val < (c₁.resolvent c₂ v :: M).reverse.length :=
          (by omega : i1.val < j.val).trans j.isLt
        have hi2_lt : i2.val < (c₁.resolvent c₂ v :: M).reverse.length :=
          (by omega : i2.val < j.val).trans j.isLt
        have heq1 : (c₁.resolvent c₂ v :: M).reverse.get ⟨i1.val, hi1_lt⟩ = c₁ := by
          simp only [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left i1.isLt]
          simpa [List.get_eq_getElem] using hi1
        have heq2 : (c₁.resolvent c₂ v :: M).reverse.get ⟨i2.val, hi2_lt⟩ = c₂ := by
          simp only [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left i2.isLt]
          simpa [List.get_eq_getElem] using hi2
        right
        refine ⟨⟨i1.val, by omega⟩, ⟨i2.val, by omega⟩, v, ?_, ?_, ?_⟩
        · rw [heq1]; exact hv1
        · rw [heq2]; exact hv2
        · rw [hget, heq1, heq2]
  have hmem_conj (c : Clause (Fin n)) (hcw : c.width ≤ w ∨ n ≤ w) :
      {z : Fin n → Bool | c.eval z = false} ∈ ConjunctionsOfWidth n w := by
    let negc : List (Literal (Fin n)) := c.map fun l => (l.1, !l.2)
    have hset : conjunctionSet negc = {z | c.eval z = false} := by
      ext z
      simp only [mem_conjunctionSet_iff, negc, Set.mem_ofPred_eq, List.mem_map, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂, clause_eval_eq_false_iff, Literal.eval_eq_true_iff]
    rw [← hset]
    rcases hcw with hcw | hnw
    · have hwid : conjunctionLitWidth negc ≤ w := by
        have hsub : negc.toFinset = c.toFinset.image (fun l => (l.1, !l.2)) := by
          ext l; simp [negc]
        exact (hsub ▸ card_image_le).trans hcw
      exact conjunctionSet_mem_conjunctionsOfWidth negc hwid
    · exact conjunctionsOfWidth_mono hnw
        (conjunctionsOfWidth_subset_conjunctions n (conjunctionLitWidth negc)
          (conjunctionSet_mem_conjunctionsOfWidth negc le_rfl))
  let knd : (j : Fin rev.length) → NodeKind (Clause (Fin n)) j.val := fun j =>
    if hF : rev.get j ∈ F then .leaf (rev.get j)
    else
      let hex := (hstep j).resolve_left hF
      .internal hex.choose hex.choose_spec.choose
  refine ⟨{
    size := rev.length
    root := i_root
    feasible := fun j => {z | (rev.get j).eval z = false}
    mem_family := fun j => hmem_conj _ (hwidth _ (List.mem_reverse.mp (List.get_mem rev j)))
    root_eq := by rw [hi_root]; ext z; simp
    kind := knd
    internal_subset := fun j l r hk z hz => by
      by_cases hF : rev.get j ∈ F
      · simp only [knd, hF, ↓reduceDIte] at hk; cases hk
      · simp only [knd, hF, ↓reduceDIte, NodeKind.internal.injEq] at hk
        rcases hk with ⟨rfl, rfl⟩
        let hex := (hstep j).resolve_left hF
        let li : Fin rev.length := ⟨hex.choose.val, hex.choose.isLt.trans j.isLt⟩
        let ri : Fin rev.length :=
          ⟨hex.choose_spec.choose.val, hex.choose_spec.choose.isLt.trans j.isLt⟩
        obtain ⟨v, _, _, hres⟩ := hex.choose_spec.choose_spec
        rw [Set.mem_ofPred_eq, hres] at hz
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        have h1 : (rev.get li).eval z = true := by
          cases he : (rev.get li).eval z
          · exact absurd he hnot.1
          · rfl
        have h2 : (rev.get ri).eval z = true := by
          cases he : (rev.get ri).eval z
          · exact absurd he hnot.2
          · rfl
        have h3 := Clause.eval_resolvent v h1 h2
        rw [hz] at h3; cases h3
    leaf_subset := fun j c hk z hz => by
      by_cases hF : rev.get j ∈ F
      · simp only [knd, hF, ↓reduceDIte, NodeKind.leaf.injEq] at hk
        subst hk; exact ⟨hF, hz⟩
      · simp only [knd, hF, ↓reduceDIte] at hk; cases hk
  }, hrev_len⟩

/-- **Conjunction-DAGs ↔ Resolution (backward: conjunction-DAG → Resolution refutation)**
(`paper.md:81`): a width-`w` conjunction-DAG `D` solving `cnfSearch F` yields a Resolution
refutation of `F` of size at most `D.size` and width at most `w`. -/
theorem exists_resolution_of_conjDAG {n w : ℕ} {F : CNF (Fin n)}
    (D : FDAG (ConjunctionsOfWidth n w) (cnfSearch F)) :
    ∃ ls : List (Clause (Fin n)),
      F.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ D.size ∧ ∀ c ∈ ls, c.width ≤ w := by
  classical
  have hbuild : ∀ (t : ℕ) (ht : t ≤ D.size),
      ∃ ls : List (Clause (Fin n)),
        F.IsProof ls ∧ ls.length ≤ t ∧ (∀ c ∈ ls, c.width ≤ w) ∧
        ∀ (v : Fin D.size), v.val < t → ∀ (ρ : PartialAssign n),
          ρ.width ≤ w → D.feasible v = ρ.subcube →
          ∃ c ∈ ls, ∀ l ∈ c, l ∈ clauseOfPartialAssign ρ := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨[], .nil, le_rfl, by simp, fun _ hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro ht
      obtain ⟨ls, hproof, hlen, hwid, hhas⟩ := ih (Nat.le_of_succ_le ht)
      let v : Fin D.size := ⟨t, ht⟩
      rcases D.mem_family v with hv_emp | ⟨ρv, hwv, hfeas_v⟩
      · refine ⟨ls, hproof, hlen.trans (Nat.le_succ t), hwid, fun v' hv' ρ hρ hfv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv' with hlt | heq
        · exact hhas v' hlt ρ hρ hfv
        · have hv_eq : v' = v := Fin.ext heq; subst hv_eq
          rw [hv_emp] at hfv
          obtain ⟨z, hz⟩ := ρ.subcube_nonempty
          rw [← hfv] at hz; exact hz.elim
      · have hstep : ∃ ls' : List (Clause (Fin n)),
            F.IsProof ls' ∧ ls'.length ≤ ls.length + 1 ∧ (∀ c ∈ ls, c ∈ ls') ∧
            (∀ c ∈ ls', c.width ≤ w) ∧
            ∃ c ∈ ls', ∀ l ∈ c, l ∈ clauseOfPartialAssign ρv := by
          cases hkv : D.kind v with
          | leaf Dcl =>
            have hleaf := D.leaf_subset v Dcl hkv
            rw [hfeas_v] at hleaf
            obtain ⟨z₀, hz₀⟩ := ρv.subcube_nonempty
            have hDclF : Dcl ∈ F := (hleaf hz₀).1
            have hsub : ∀ l ∈ Dcl, l ∈ clauseOfPartialAssign ρv := by
              rintro ⟨i, b⟩ hl
              rw [mem_clauseOfPartialAssign_iff]
              by_contra hne
              let z : Fin n → Bool := fun j => if j = i then b else (ρv j).getD false
              have hz : z ∈ ρv.subcube := by
                intro j c hj
                by_cases hji : j = i
                · subst hji
                  have hcb : c = b := by cases c <;> cases b <;> simp_all
                  simp [z, hcb]
                · simp [z, hji, hj]
              have htrue : Dcl.eval z = true :=
                (Clause.eval_eq_true_iff z Dcl).mpr ⟨(i, b), hl, by simp [z]⟩
              have hfalse := (hleaf hz).2
              rw [htrue] at hfalse; cases hfalse
            have hDcl_w : Dcl.width ≤ w :=
              (Clause.width_le_width hsub).trans ((width_clauseOfPartialAssign ρv).trans hwv)
            refine ⟨Dcl :: ls, hproof.mem hDclF, by simp, fun c hc => List.mem_cons_of_mem _ hc,
              List.forall_mem_cons.mpr ⟨hDcl_w, hwid⟩, ⟨Dcl, List.mem_cons_self, hsub⟩⟩
          | internal l r =>
            let lv : Fin D.size := ⟨l.val, l.isLt.trans v.isLt⟩
            let rv : Fin D.size := ⟨r.val, r.isLt.trans v.isLt⟩
            have hcov := D.internal_subset v l r hkv
            rw [hfeas_v] at hcov
            have hweak (cv : Fin D.size) (hcv : cv.val < t) (ρc : PartialAssign n)
                (hwc : ρc.width ≤ w) (hfc : D.feasible cv = ρc.subcube)
                (hsub_c : ρv.subcube ⊆ ρc.subcube) :
                ∃ ls' : List (Clause (Fin n)),
                  F.IsProof ls' ∧ ls'.length ≤ ls.length + 1 ∧ (∀ c ∈ ls, c ∈ ls') ∧
                  (∀ c ∈ ls', c.width ≤ w) ∧
                  ∃ c ∈ ls', ∀ l ∈ c, l ∈ clauseOfPartialAssign ρv := by
              obtain ⟨c, hc, hcsub⟩ := hhas cv hcv ρc hwc hfc
              have hext : PartialAssign.Extends ρc ρv :=
                PartialAssign.subcube_subset_iff.mp hsub_c
              refine ⟨ls, hproof, Nat.le_succ _, fun _ h => h, hwid, ⟨c, hc, fun lit hlit => ?_⟩⟩
              rw [mem_clauseOfPartialAssign_iff]
              exact hext _ _ ((mem_clauseOfPartialAssign_iff ρc lit).mp (hcsub lit hlit))
            rcases D.mem_family lv with hle | ⟨ρl, hwl, hfl⟩
            · rw [hle, Set.empty_union] at hcov
              rcases D.mem_family rv with hre | ⟨ρr, hwr, hfr⟩
              · rw [hre] at hcov
                obtain ⟨z, hz⟩ := ρv.subcube_nonempty
                exact False.elim (hcov hz)
              · exact hweak rv r.isLt ρr hwr hfr (hfr ▸ hcov)
            · rcases D.mem_family rv with hre | ⟨ρr, hwr, hfr⟩
              · rw [hre, Set.union_empty] at hcov
                exact hweak lv l.isLt ρl hwl hfl (hfl ▸ hcov)
              · rw [hfl, hfr] at hcov
                rcases PartialAssign.subcube_subset_union_subcube hcov with h1 | h2 |
                    ⟨i, b, hi, hi1, hi2, hall1, hall2⟩
                · exact hweak lv l.isLt ρl hwl hfl h1
                · exact hweak rv r.isLt ρr hwr hfr h2
                · obtain ⟨cl, hcl, hcl_sub⟩ := hhas lv l.isLt ρl hwl hfl
                  obtain ⟨cr, hcr, hcr_sub⟩ := hhas rv r.isLt ρr hwr hfr
                  have hcl_or : ∀ lit ∈ cl, lit ∈ clauseOfPartialAssign ρv ∨ lit = (i, !b) := by
                    intro lit hlit
                    have hm := (mem_clauseOfPartialAssign_iff ρl lit).mp (hcl_sub lit hlit)
                    by_cases hji : lit.1 = i
                    · right
                      rcases lit with ⟨j, c⟩; simp only at hji; subst hji
                      rw [hi1] at hm
                      have hc : c = !b := by cases b <;> cases c <;> simp_all
                      simp [hc]
                    · left; rw [mem_clauseOfPartialAssign_iff]; exact hall1 lit.1 (!lit.2) hji hm
                  have hcr_or : ∀ lit ∈ cr, lit ∈ clauseOfPartialAssign ρv ∨ lit = (i, b) := by
                    intro lit hlit
                    have hm := (mem_clauseOfPartialAssign_iff ρr lit).mp (hcr_sub lit hlit)
                    by_cases hji : lit.1 = i
                    · right
                      rcases lit with ⟨j, c⟩; simp only at hji; subst hji
                      rw [hi2] at hm
                      have hc : c = b := by cases b <;> cases c <;> simp_all
                      simp [hc]
                    · left; rw [mem_clauseOfPartialAssign_iff]; exact hall2 lit.1 (!lit.2) hji hm
                  by_cases hmem_l : (i, !b) ∈ cl
                  · by_cases hmem_r : (i, b) ∈ cr
                    · cases b with
                      | false =>
                        have hres_sub : ∀ lit ∈ cl.resolvent cr i,
                          lit ∈ clauseOfPartialAssign ρv := by
                          intro lit hlit
                          rcases Clause.mem_resolvent.mp hlit with ⟨hl1, hne1⟩ | ⟨hl2, hne2⟩
                          · exact (hcl_or lit hl1).resolve_right (by simpa using hne1)
                          · exact (hcr_or lit hl2).resolve_right (by simpa using hne2)
                        have hres_w : (cl.resolvent cr i).width ≤ w :=
                          (Clause.width_le_width hres_sub).trans
                            ((width_clauseOfPartialAssign ρv).trans hwv)
                        refine ⟨cl.resolvent cr i :: ls,
                          hproof.resolvent i hcl hcr (by simpa using hmem_l) hmem_r, by simp,
                          fun c hc => List.mem_cons_of_mem _ hc,
                          List.forall_mem_cons.mpr ⟨hres_w, hwid⟩,
                          ⟨cl.resolvent cr i, List.mem_cons_self, hres_sub⟩⟩
                      | true =>
                        have hres_sub : ∀ lit ∈ cr.resolvent cl i,
                          lit ∈ clauseOfPartialAssign ρv := by
                          intro lit hlit
                          rcases Clause.mem_resolvent.mp hlit with ⟨hl1, hne1⟩ | ⟨hl2, hne2⟩
                          · exact (hcr_or lit hl1).resolve_right (by simpa using hne1)
                          · exact (hcl_or lit hl2).resolve_right (by simpa using hne2)
                        have hres_w : (cr.resolvent cl i).width ≤ w :=
                          (Clause.width_le_width hres_sub).trans
                            ((width_clauseOfPartialAssign ρv).trans hwv)
                        refine ⟨cr.resolvent cl i :: ls,
                          hproof.resolvent i hcr hcl hmem_r (by simpa using hmem_l), by simp,
                          fun c hc => List.mem_cons_of_mem _ hc,
                          List.forall_mem_cons.mpr ⟨hres_w, hwid⟩,
                          ⟨cr.resolvent cl i, List.mem_cons_self, hres_sub⟩⟩
                    · refine ⟨ls, hproof, Nat.le_succ _, fun _ h => h, hwid,
                        ⟨cr, hcr, fun lit hlit => (hcr_or lit hlit).resolve_right
                          fun h => hmem_r (h ▸ hlit)⟩⟩
                  · refine ⟨ls, hproof, Nat.le_succ _, fun _ h => h, hwid,
                      ⟨cl, hcl, fun lit hlit => (hcl_or lit hlit).resolve_right
                        fun h => hmem_l (h ▸ hlit)⟩⟩
        obtain ⟨ls', hproof', hlen', hsub_ls, hwid', ⟨cv, hcv_mem, hcv_sub⟩⟩ := hstep
        refine ⟨ls', hproof', by omega, hwid', fun v' hv' ρ hρ hfv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv' with hlt | heq
        · obtain ⟨c, hc, hcsub⟩ := hhas v' hlt ρ hρ hfv
          exact ⟨c, hsub_ls c hc, hcsub⟩
        · have hv_eq : v' = v := Fin.ext heq; subst hv_eq
          have hρeq : ρ = ρv := PartialAssign.subcube_injective (hfv.symm.trans hfeas_v)
          subst hρeq
          exact ⟨cv, hcv_mem, hcv_sub⟩
  obtain ⟨ls, hproof, hlen, hwid, hhas⟩ := hbuild D.size le_rfl
  obtain ⟨c_root, hc_root, hsub_root⟩ := hhas D.root D.root.isLt (PartialAssign.empty n) (by simp)
    (by rw [D.root_eq, PartialAssign.subcube_empty])
  have hc_nil : c_root = [] := by
    cases c_root with
    | nil => rfl
    | cons l tl =>
      have hl := hsub_root l List.mem_cons_self
      simp [clauseOfPartialAssign] at hl
  subst hc_nil
  exact ⟨ls, hproof, hc_root, hlen, hwid⟩

/-- **Exact equivalence of Resolution width and conjunction-DAG width** (`paper.md:81`):
`F` has a Resolution refutation of width `≤ w` iff `cnfSearch F` has a width-`w` conjunction-DAG. -/
theorem refutableInWidth_iff_exists_conjDAG {n w : ℕ} {F : CNF (Fin n)} :
    F.RefutableInWidth w ↔ Nonempty (FDAG (ConjunctionsOfWidth n w) (cnfSearch F)) := by
  constructor
  · rintro ⟨ls, hproof, hnil, hwid⟩
    obtain ⟨D, _⟩ := exists_conjDAG_of_resolution hproof hnil fun c hc => .inl (hwid c hc)
    exact ⟨D⟩
  · rintro ⟨D⟩
    obtain ⟨ls, hproof, hnil, _, hwid⟩ := exists_resolution_of_conjDAG D
    exact ⟨ls, hproof, hnil, hwid⟩

/-- **Exact equivalence of Resolution size and conjunction-DAG size** (`paper.md:81`):
`F` has a Resolution refutation of size `≤ s` iff `cnfSearch F` has a conjunction-DAG
of size `≤ s`. -/
theorem refutableInSize_iff_exists_conjDAG {n s : ℕ} {F : CNF (Fin n)} :
    F.RefutableInSize s ↔ ∃ D : FDAG (Conjunctions n) (cnfSearch F), D.size ≤ s := by
  constructor
  · rintro ⟨ls, hproof, hnil, hlen⟩
    obtain ⟨D, hDsize⟩ := exists_conjDAG_of_resolution (w := n) hproof hnil fun _ _ => .inr le_rfl
    exact ⟨D, hDsize.le.trans hlen⟩
  · rintro ⟨D, hDsize⟩
    obtain ⟨ls, hproof, hnil, hlen, _⟩ := exists_resolution_of_conjDAG D
    exact ⟨ls, hproof, hnil, hlen.trans hDsize⟩

/-! ### Linear-threshold `L`-DAGs and Cutting Planes → triangle-DAGs (`paper.md:128`) -/

/-- The family `L` of linear threshold functions on `{0, 1}^n`: sets of the form
`{z | ∑ i, a i * z_i > b}` (`paper.md:128`). -/
@[expose] def LinearThreshold (n : ℕ) : Set (Set (Fin n → Bool)) :=
  {A | ∃ (a : Fin n → ℝ) (b : ℝ), A = {z | b < ∑ i : Fin n, a i * (if z i then 1 else 0)}}

/-- Pulling back any linear threshold set along a variable bipartition yields a combinatorial
triangle. -/
theorem linearThreshold_preimage_mem_triangles {n n₁ n₂ : ℕ} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    {A : Set (Fin n → Bool)} (hA : A ∈ LinearThreshold n) :
    (bipartitionEquiv e) ⁻¹' A ∈ Triangles (Fin n₁ → Bool) (Fin n₂ → Bool) := by
  rcases hA with ⟨a, b, rfl⟩
  refine ⟨fun x => b - ∑ i : Fin n₁, a (e (.inl i)) * (if x i then 1 else 0),
    fun y => ∑ j : Fin n₂, a (e (.inr j)) * (if y j then 1 else 0), ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hsum :
      ∑ k : Fin n, a k * (if bipartitionEquiv e (x, y) k then (1 : ℝ) else 0) =
        (∑ i : Fin n₁, a (e (.inl i)) * (if x i then 1 else 0)) +
        (∑ j : Fin n₂, a (e (.inr j)) * (if y j then 1 else 0)) := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1 <;> refine sum_congr rfl fun _ _ => ?_ <;> simp
  rw [hsum]
  constructor <;> intro h <;> linarith

/-- Any linear-threshold (`L`-)DAG of size `s` solving `S` yields a triangle-DAG of size `s`
solving `bipartitionSearch e S` (`paper.md:128`). -/
def FDAG.ofLinearThreshold {n n₁ n₂ : ℕ} {O : Type*} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    {S : SearchProblem (Fin n → Bool) O} (D : FDAG (LinearThreshold n) S) :
    FDAG (Triangles (Fin n₁ → Bool) (Fin n₂ → Bool)) (bipartitionSearch e S) :=
  D.comap (bipartitionEquiv e) id (fun _ hA => linearThreshold_preimage_mem_triangles e hA)
    (fun _ _ h => h)

/-- The negated satisfying set `{z | ¬ I.Holds z}` of an integer linear inequality
`I : Ineq (Fin n)` is a linear threshold function. -/
theorem not_holds_mem_linearThreshold {n : ℕ} (I : Ineq (Fin n)) :
    {z : Fin n → Bool | ¬ I.Holds z} ∈ LinearThreshold n := by
  refine ⟨fun i => - (I.coeff i : ℝ), - (I.bound : ℝ), ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, Ineq.Holds, not_le]
  rw [Ineq.lhs_eq_sum]
  have hcast : (∑ v : Fin n, I.coeff v * (z v).toInt : ℤ) < I.bound ↔
      ((∑ v : Fin n, I.coeff v * (z v).toInt : ℤ) : ℝ) < (I.bound : ℝ) := by
    exact_mod_cast Iff.rfl
  rw [hcast]
  have hsum : ∑ i : Fin n, -(I.coeff i : ℝ) * (if z i then (1 : ℝ) else 0) =
      -((∑ v : Fin n, I.coeff v * (z v).toInt : ℤ) : ℝ) := by
    push_cast
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    cases z v <;> simp
  rw [hsum]
  constructor <;> intro h <;> linarith

/-- **Cutting Planes refutations → triangle-DAGs** (`paper.md:128`): any Cutting Planes refutation
of `F.toIneqs` of size `≤ s` yields, for every variable bipartition `e : Fin n₁ ⊕ Fin n₂ ≃ Fin n`,
a triangle-DAG solving `bipartitionSearch e (cnfSearch F)` of size `≤ s`. -/
theorem exists_triDAG_of_cuttingPlanes {n n₁ n₂ s : ℕ} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    {F : CNF (Fin n)} (hcp : CuttingPlanes.RefutableInSize F.toIneqs s) :
    ∃ D : FDAG (Triangles (Fin n₁ → Bool) (Fin n₂ → Bool)) (bipartitionSearch e (cnfSearch F)),
      D.size ≤ s := by
  classical
  have hunsat : ¬ F.Satisfiable := hcp.not_satisfiable
  obtain ⟨c₀, hc₀F, _⟩ := isTotal_cnfSearch hunsat (fun _ => false)
  obtain ⟨ls, hproof, hcontra, hlen⟩ := hcp
  let rev := ls.reverse
  have hrev_len : rev.length = ls.length := List.length_reverse
  obtain ⟨i_root, hi_root⟩ := List.mem_iff_get.mp (List.mem_reverse.mpr hcontra)
  have hkind_all : ∀ (M : List (Ineq (Fin n))), CuttingPlanes.IsProof F.toIneqs M →
      ∀ (j : Fin M.reverse.length),
        ∃ knd : NodeKind (Clause (Fin n)) j.val,
          (∀ l r, knd = .internal l r →
            {z | ¬ (M.reverse.get j).Holds z} ⊆
              {z | ¬ (M.reverse.get ⟨l.val, l.isLt.trans j.isLt⟩).Holds z} ∪
              {z | ¬ (M.reverse.get ⟨r.val, r.isLt.trans j.isLt⟩).Holds z}) ∧
          (∀ cl, knd = .leaf cl →
            {z | ¬ (M.reverse.get j).Holds z} ⊆ {z | cnfSearch F z cl}) := by
    have hshift : ∀ (I : Ineq (Fin n)) (M : List (Ineq (Fin n)))
        (ih : ∀ j : Fin M.reverse.length,
          ∃ knd : NodeKind (Clause (Fin n)) j.val,
            (∀ l r, knd = .internal l r →
              {z | ¬ (M.reverse.get j).Holds z} ⊆
                {z | ¬ (M.reverse.get ⟨l.val, l.isLt.trans j.isLt⟩).Holds z} ∪
                {z | ¬ (M.reverse.get ⟨r.val, r.isLt.trans j.isLt⟩).Holds z}) ∧
            (∀ cl, knd = .leaf cl →
              {z | ¬ (M.reverse.get j).Holds z} ⊆ {z | cnfSearch F z cl}))
        (j : Fin (I :: M).reverse.length) (hlast : j.val < M.reverse.length),
        ∃ knd : NodeKind (Clause (Fin n)) j.val,
          (∀ l r, knd = .internal l r →
            {z | ¬ ((I :: M).reverse.get j).Holds z} ⊆
              {z | ¬ ((I :: M).reverse.get ⟨l.val, l.isLt.trans j.isLt⟩).Holds z} ∪
              {z | ¬ ((I :: M).reverse.get ⟨r.val, r.isLt.trans j.isLt⟩).Holds z}) ∧
          (∀ cl, knd = .leaf cl →
            {z | ¬ ((I :: M).reverse.get j).Holds z} ⊆ {z | cnfSearch F z cl}) := by
      intro I M ih j hlast
      obtain ⟨knd, hint, hleaf⟩ := ih ⟨j.val, hlast⟩
      refine ⟨knd, fun l r hk => ?_, fun cl hk => ?_⟩
      · simpa [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left hlast,
          List.getElem_append_left (l.isLt.trans hlast),
          List.getElem_append_left (r.isLt.trans hlast)] using hint l r hk
      · simpa [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left hlast]
          using hleaf cl hk
    intro M hM
    induction hM with
    | nil => intro j; exact Fin.elim0 j
    | @hyp M I _ hI ih =>
      intro j
      by_cases hlast : j.val < M.reverse.length
      · exact hshift I M ih j hlast
      · have hjeq : j.val = M.reverse.length := by
          have := j.isLt
          simp only [List.length_reverse, List.length_cons] at this hlast ⊢
          omega
        have hget : (I :: M).reverse.get j = I := by
          simp [List.reverse_cons, List.get_eq_getElem, hjeq]
        obtain ⟨cl, hclF, hcleq⟩ := hI
        refine ⟨.leaf cl, ⟨fun _ _ h => (by cases h), fun cl' h => ?_⟩⟩
        cases h
        intro z hz
        rw [Set.mem_ofPred_eq, hget, ← hcleq, Clause.holds_toIneq_iff] at hz
        refine ⟨hclF, ?_⟩
        cases hcz : cl.eval z
        · rfl
        · exact absurd hcz hz
    | @nonneg M _ v ih =>
      intro j
      by_cases hlast : j.val < M.reverse.length
      · exact hshift (Ineq.nonneg v) M ih j hlast
      · have hjeq : j.val = M.reverse.length := by
          have := j.isLt
          simp only [List.length_reverse, List.length_cons] at this hlast ⊢
          omega
        have hget : (Ineq.nonneg v :: M).reverse.get j = Ineq.nonneg v := by
          simp [List.reverse_cons, List.get_eq_getElem, hjeq]
        refine ⟨.leaf c₀, ⟨fun _ _ h => (by cases h), fun _ h => ?_⟩⟩
        cases h
        intro z hz
        rw [Set.mem_ofPred_eq, hget] at hz
        exact absurd (Ineq.holds_nonneg z v) hz
    | @leOne M _ v ih =>
      intro j
      by_cases hlast : j.val < M.reverse.length
      · exact hshift (Ineq.leOne v) M ih j hlast
      · have hjeq : j.val = M.reverse.length := by
          have := j.isLt
          simp only [List.length_reverse, List.length_cons] at this hlast ⊢
          omega
        have hget : (Ineq.leOne v :: M).reverse.get j = Ineq.leOne v := by
          simp [List.reverse_cons, List.get_eq_getElem, hjeq]
        refine ⟨.leaf c₀, ⟨fun _ _ h => (by cases h), fun _ h => ?_⟩⟩
        cases h
        intro z hz
        rw [Set.mem_ofPred_eq, hget] at hz
        exact absurd (Ineq.holds_leOne z v) hz
    | @add M I J _ hI hJ ih =>
      intro j
      by_cases hlast : j.val < M.reverse.length
      · exact hshift (I + J) M ih j hlast
      · have hjeq : j.val = M.reverse.length := by
          have := j.isLt
          simp only [List.length_reverse, List.length_cons] at this hlast ⊢
          omega
        have hget : ((I + J) :: M).reverse.get j = I + J := by
          simp [List.reverse_cons, List.get_eq_getElem, hjeq]
        obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp (List.mem_reverse.mpr hI)
        obtain ⟨i2, hi2⟩ := List.mem_iff_get.mp (List.mem_reverse.mpr hJ)
        have hi1_lt : i1.val < ((I + J) :: M).reverse.length :=
          (by omega : i1.val < j.val).trans j.isLt
        have hi2_lt : i2.val < ((I + J) :: M).reverse.length :=
          (by omega : i2.val < j.val).trans j.isLt
        refine ⟨.internal ⟨i1.val, by omega⟩ ⟨i2.val, by omega⟩, ⟨fun l r hk => ?_,
          fun _ h => by cases h⟩⟩
        simp only [NodeKind.internal.injEq] at hk; rcases hk with ⟨rfl, rfl⟩
        intro z hz
        rw [Set.mem_ofPred_eq, hget] at hz
        have h1 : ((I + J) :: M).reverse.get ⟨i1.val, hi1_lt⟩ = I := by
          simp only [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left i1.isLt]
          simpa [List.get_eq_getElem] using hi1
        have h2 : ((I + J) :: M).reverse.get ⟨i2.val, hi2_lt⟩ = J := by
          simp only [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left i2.isLt]
          simpa [List.get_eq_getElem] using hi2
        rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, h1, h2]
        by_contra hnot; rw [not_or] at hnot
        exact hz ((not_not.mp hnot.1).add (not_not.mp hnot.2))
    | @smul M I _ c _ hI ih =>
      intro j
      by_cases hlast : j.val < M.reverse.length
      · exact hshift (c • I) M ih j hlast
      · have hjeq : j.val = M.reverse.length := by
          have := j.isLt
          simp only [List.length_reverse, List.length_cons] at this hlast ⊢
          omega
        have hget : ((c • I) :: M).reverse.get j = c • I := by
          simp [List.reverse_cons, List.get_eq_getElem, hjeq]
        obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp (List.mem_reverse.mpr hI)
        have hi1_lt : i1.val < ((c • I) :: M).reverse.length :=
          (by omega : i1.val < j.val).trans j.isLt
        refine ⟨.internal ⟨i1.val, by omega⟩ ⟨i1.val, by omega⟩, ⟨fun l r hk => ?_,
          fun _ h => by cases h⟩⟩
        simp only [NodeKind.internal.injEq] at hk; rcases hk with ⟨rfl, rfl⟩
        intro z hz
        rw [Set.mem_ofPred_eq, hget] at hz
        have h1 : ((c • I) :: M).reverse.get ⟨i1.val, hi1_lt⟩ = I := by
          simp only [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left i1.isLt]
          simpa [List.get_eq_getElem] using hi1
        left; rw [Set.mem_ofPred_eq, h1]
        exact fun h => hz (h.nsmul c)
    | @div M I _ c _ hdvd hI ih =>
      intro j
      by_cases hlast : j.val < M.reverse.length
      · exact hshift (I.div c) M ih j hlast
      · have hjeq : j.val = M.reverse.length := by
          have := j.isLt
          simp only [List.length_reverse, List.length_cons] at this hlast ⊢
          omega
        have hget : (I.div c :: M).reverse.get j = I.div c := by
          simp [List.reverse_cons, List.get_eq_getElem, hjeq]
        obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp (List.mem_reverse.mpr hI)
        have hi1_lt : i1.val < (I.div c :: M).reverse.length :=
          (by omega : i1.val < j.val).trans j.isLt
        refine ⟨.internal ⟨i1.val, by omega⟩ ⟨i1.val, by omega⟩, ⟨fun l r hk => ?_,
          fun _ h => by cases h⟩⟩
        simp only [NodeKind.internal.injEq] at hk; rcases hk with ⟨rfl, rfl⟩
        intro z hz
        rw [Set.mem_ofPred_eq, hget] at hz
        have h1 : (I.div c :: M).reverse.get ⟨i1.val, hi1_lt⟩ = I := by
          simp only [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left i1.isLt]
          simpa [List.get_eq_getElem] using hi1
        left; rw [Set.mem_ofPred_eq, h1]
        exact fun h => hz (h.div hdvd)
  have hkind_ex := hkind_all ls hproof
  let Dlin : FDAG (LinearThreshold n) (cnfSearch F) := {
    size := rev.length
    root := i_root
    feasible := fun j => {z | ¬ (rev.get j).Holds z}
    mem_family := fun j => not_holds_mem_linearThreshold (rev.get j)
    root_eq := by
      rw [hi_root]; ext z; simp [Ineq.not_holds_contra]
    kind := fun j => (hkind_ex j).choose
    internal_subset := fun j => (hkind_ex j).choose_spec.1
    leaf_subset := fun j => (hkind_ex j).choose_spec.2
  }
  exact ⟨Dlin.ofLinearThreshold e, by
    change rev.length ≤ s
    rw [hrev_len]
    exact hlen⟩

/-- Corollary: `triDAG (bipartitionSearch e (cnfSearch F)) ≤ s` whenever `F.toIneqs` has a
Cutting Planes refutation of length `≤ s` (`paper.md:128`). -/
theorem triDAG_bipartition_le_of_cuttingPlanes {n n₁ n₂ s : ℕ} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    {F : CNF (Fin n)} (hcp : CuttingPlanes.RefutableInSize F.toIneqs s) :
    triDAG (bipartitionSearch e (cnfSearch F)) ≤ s := by
  obtain ⟨D, hD⟩ := exists_triDAG_of_cuttingPlanes e hcp
  exact (triDAG_le_of_dag D).trans hD

end Papers.toc_v016a013
