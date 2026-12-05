module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gidon Ernst, "A Complete Approach to Loop
   Verification with Invariants and Summaries", arXiv:2010.05812,
   https://arxiv.org/abs/2010.05812. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_05812.Syntax
import Mathlib.Data.Set.Basic

/-!
# Summaries in Hoare Logic: Proof Rules `SPEC`, `SUMMARY`, and Tuerk's Rule

This module formalizes Section 5.2 (`main.tex:1082-1109, 1170-1268`) of Gidon Ernst, "A Complete
Approach to Loop Verification with Invariants and Summaries" (`arXiv:2010.05812`): Tuerk's
higher-order loop induction rule (`eq:tuerk`), the counterexample and repair for Rule `SPEC`
(`main.tex:1173-1182`), soundness of Rule `SUMMARY` (`main.tex:1195-1208`) and its trailing
command extension (Footnote 2, `main.tex:1216-1219`), and the syntactic Hoare calculus
`HoareDeriv`.

## Main definitions

- `Papers.arxiv_2010_05812.loopSemBound`: bounded-iteration loop semantics used to prove
  Tuerk's rule.
- `Papers.arxiv_2010_05812.HoareDeriv`: syntactic Hoare logic including `skip`, `assign`,
  `seq`, `ite`, `conseq`, `frame`, `auxVar`, `spec`, and `summary`.

## Main results

- `Papers.arxiv_2010_05812.tuerk_rule_sound`: soundness of Tuerk's higher-order loop induction
  rule (Equation `eq:tuerk`, `main.tex:1091-1099`).
- `Papers.arxiv_2010_05812.spec_rule_literal_unsound`: counterexample showing that omitting
  `xs = xs₀` from the precondition of Rule `SPEC` (`main.tex:1173-1177`) is unsound.
- `Papers.arxiv_2010_05812.spec_rule_sound` and
  `Papers.arxiv_2010_05812.spec_rule_strong_sound`: soundness of repaired Rule `SPEC` and its
  strengthened postcondition variant (`main.tex:1181`).
- `Papers.arxiv_2010_05812.summary_rule_trail_sound`,
  `Papers.arxiv_2010_05812.summary_rule_sound`, and
  `Papers.arxiv_2010_05812.hoareDeriv_sound`: soundness of Rule `SUMMARY`, its trailing
  command extension, and the full syntactic Hoare calculus `HoareDeriv`.
- `Papers.arxiv_2010_05812.hoareDeriv_summary_relational`,
  `Papers.arxiv_2010_05812.hoareDeriv_summary_unary`, and
  `Papers.arxiv_2010_05812.hoareDeriv_summary_prem1` / `prem2` / `prem3`: specializations and
  compositional premise derivations for Rule `SUMMARY`.
-/

public section

namespace Papers.arxiv_2010_05812

universe u v w

section TuerkRule

variable {S : Type u}

/-- Bounded-iteration approximation of `LoopSem t B` (for bodies without `break`) used to prove
soundness of Tuerk's higher-order loop induction rule (`main.tex:1091-1099`). -/
def loopSemBound (t : S → Prop) (B : S → Outcome S → Prop) : ℕ → S → Outcome S → Prop
  | 0, _, _ => False
  | n + 1, s, o => (¬ t s ∧ o = .ok s) ∨ (t s ∧ seqSem B (loopSemBound t B n) s o)

private theorem loopSem_exists_bound {t : S → Prop} {B : S → Outcome S → Prop}
    (hnoBrk : ∀ s s', ¬ B s (.brk s')) {s : S} {o : Outcome S} (hW : LoopSem t B s o) :
    ∃ n, loopSemBound t B n s o := by
  induction hW with
  | exit hnt => exact ⟨1, Or.inl ⟨hnt, rfl⟩⟩
  | err ht hB => exact ⟨1, Or.inr ⟨ht, seqSem.err hB⟩⟩
  | brk _ hB => exact False.elim (hnoBrk _ _ hB)
  | step ht hB _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, Or.inr ⟨ht, seqSem.step hB hn⟩⟩

/-- Soundness of Tuerk's higher-order loop induction rule (Equation `eq:tuerk`,
`main.tex:1091-1099`): for a loop body `B` without `break`, if exit states satisfy `Q x` and
every arbitrary command `C` satisfying the family `{P y} C {Q y}` makes `{t ∧ P x} B; C {Q x}`
valid, then `{P x} W(t, B) {Q x}` is valid for all `x`. -/
theorem tuerk_rule_sound {α : Type w} {t : S → Prop} {B : S → Outcome S → Prop}
    {P Q : α → S → Prop} (hnoBrk : ∀ s s', ¬ B s (.brk s'))
    (hexit : ∀ x s, P x s → ¬ t s → Q x s)
    (hstep : ∀ (x : α) (C : S → Outcome S → Prop),
      (∀ y, HoareValid (P y) C (Q y)) →
      HoareValid (fun s ↦ t s ∧ P x s) (seqSem B C) (Q x)) :
    ∀ x, HoareValid (P x) (LoopSem t B) (Q x) := by
  have hbound : ∀ n x, HoareValid (P x) (loopSemBound t B n) (Q x) := by
    intro n
    induction n with
    | zero =>
      intro x
      exact hoareValid_iff.mpr fun _ _ _ h ↦ False.elim h
    | succ n ih =>
      intro x
      refine hoareValid_iff.mpr fun s o hP h ↦ ?_
      rcases h with ⟨hnt, rfl⟩ | ⟨ht, hseq⟩
      · exact Outcome.holds_ok.mpr (hexit x s hP hnt)
      · exact hoareValid_iff.mp (hstep x (loopSemBound t B n) ih) s o ⟨ht, hP⟩ hseq
  intro x
  refine hoareValid_iff.mpr fun s o hP hW ↦ ?_
  rcases loopSem_exists_bound hnoBrk hW with ⟨n, hn⟩
  exact hoareValid_iff.mp (hbound n x) s o hP hn

end TuerkRule

section ProofRules

variable {V : Type u} {D : Type v}

/-- Counterexample showing that the literal Rule `SPEC` printed in `main.tex:1173-1177`
(omitting `xs = xs₀` from the precondition) is semantically unsound: for `P = true`, `xs = [0]`,
`xs₀ = [1]`, and `Q = (x = old(x))`, a state with `s 0 = 0` and `s 1 = 1` satisfies the
precondition and specification transition while violating `x = x₀`. -/
theorem spec_rule_literal_unsound :
    let xs : Fin 1 → Fin 2 := fun _ ↦ 0
    let xs₀ : Fin 1 → Fin 2 := fun _ ↦ 1
    let P : StateForm (Fin 2) ℕ := Form.tt
    let Q : RelForm (Fin 2) ℕ := Form.eq (.cur 0) (.old 0)
    Function.Injective xs ∧ Disjoint (Set.range xs) (Set.range xs₀) ∧
      ¬ HoareValid P.eval (Cmd.spec xs P Q).sem (substOld xs xs₀ Q).eval := by
  intro xs xs₀ P Q
  refine ⟨fun a b _ ↦ Subsingleton.elim a b, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro v ⟨_, rfl⟩ ⟨_, h⟩
    exact absurd h (by decide)
  · intro hvalid
    let s : Fin 2 → ℕ := fun i ↦ i.val
    have hPs : P.eval s := (Form.eval_tt s).mpr trivial
    have hQss : Q.evalRel s s := by
      rw [RelForm.evalRel_iff, Form.eval_eq, VarRef.evalState_cur, VarRef.evalState_old]
    have hspec : (Cmd.spec xs P Q).sem s (.ok s) :=
      (Cmd.sem_spec xs P Q s (.ok s)).mpr (SpecSem.ok hPs (fun _ _ ↦ rfl) hQss)
    have hpost : (substOld xs xs₀ Q).eval s := hoareValid_ok hvalid hPs hspec
    rw [eval_substOld_state, RelForm.evalRel_iff] at hpost
    have hren : renameVar xs xs₀ 0 = 1 :=
      renameVar_apply_eq (fun a b _ ↦ Subsingleton.elim a b) 0
    rw [Form.eval_eq, VarRef.evalState_cur, VarRef.evalState_old, hren] at hpost
    exact absurd hpost (by decide)

/-- Soundness of the repaired Rule `SPEC` (`main.tex:1173-1177` with `xs = xs₀` in the
precondition): `⊨ {P ∧ xs = xs₀} xs:[P, Q] {Q[old(xs) ↦ xs₀]}`. -/
theorem spec_rule_sound [DecidableEq V] {n : ℕ} {xs xs₀ : Fin n → V}
    (hxs : Function.Injective xs) (hdisj : Disjoint (Set.range xs) (Set.range xs₀))
    (P : StateForm V D) (Q : RelForm V D) :
    HoareValid (P.and (vecEq xs xs₀)).eval (Cmd.spec xs P Q).sem (substOld xs xs₀ Q).eval := by
  refine hoareValid_iff.mpr fun s o hpre hsem ↦ ?_
  rw [Form.eval_and, vecEq_eval] at hpre
  rw [Cmd.sem_spec] at hsem
  cases hsem with
  | err hnP => exact False.elim (hnP hpre.1)
  | ok _ hframe hQ =>
    exact Outcome.holds_ok.mpr ((eval_substOld hxs hdisj hpre.2 hframe).mpr hQ)

/-- Soundness of the strengthened Rule `SPEC` remark (`main.tex:1181`), retaining `P[xs ↦ xs₀]`
in the postcondition. -/
theorem spec_rule_strong_sound [DecidableEq V] {n : ℕ} {xs xs₀ : Fin n → V}
    (hxs : Function.Injective xs) (hdisj : Disjoint (Set.range xs) (Set.range xs₀))
    (P : StateForm V D) (Q : RelForm V D) :
    HoareValid (P.and (vecEq xs xs₀)).eval (Cmd.spec xs P Q).sem
      ((substOld xs xs₀ Q).and (renameVec xs xs₀ P)).eval := by
  refine hoareValid_iff.mpr fun s o hpre hsem ↦ ?_
  rw [Form.eval_and, vecEq_eval] at hpre
  rw [Cmd.sem_spec] at hsem
  cases hsem with
  | err hnP => exact False.elim (hnP hpre.1)
  | ok _ hframe hQ =>
    refine Outcome.holds_ok.mpr ((Form.eval_and ..).mpr ⟨?_, ?_⟩)
    · exact (eval_substOld hxs hdisj hpre.2 hframe).mpr hQ
    · exact (eval_renameVec hxs hdisj hpre.2 hframe).mpr hpre.1

/-- Soundness of Footnote 2's trailing-command extension of Rule `SUMMARY`
(`main.tex:1216-1219`): replacing `skip` by a trailing command `C` in Premise 2 yields soundness
for `while t do B; C` with `mod(B) ∪ mod(C) ⊆ xs`. -/
theorem summary_rule_trail_sound [DecidableEq V] {n : ℕ} {xs xs_n xs_i : Fin n → V}
    {t I P' Q' : StateForm V D} {R : RelForm V D} {B C : Cmd V D}
    (hxs : Function.Injective xs)
    (hmodB : B.modVars ⊆ Set.range xs) (hmodC : C.modVars ⊆ Set.range xs)
    (hxs_n : Function.Injective xs_n)
    (hdisj_n : Disjoint (Set.range xs ∪ I.fv ∪ t.fv ∪ R.usedVars ∪ C.usedVars) (Set.range xs_n))
    (hxs_i : Function.Injective xs_i)
    (hdisj_i : Disjoint (Set.range xs ∪ I.fv ∪ t.fv ∪ R.usedVars ∪ B.usedVars) (Set.range xs_i))
    (hprem1 : HoareValid P'.eval (Cmd.spec xs I R).sem Q'.eval)
    (hprem2 : HoareValid ((I.and t.not).and (vecEq xs xs_n)).eval C.sem
      (substOld xs xs_n R).eval)
    (hprem3 : HoareValid ((I.and t).and (vecEq xs xs_i)).eval
      (Cmd.seq B (Cmd.spec xs I R)).sem (substOld xs xs_i R).eval) :
    HoareValid P'.eval (Cmd.seq (Cmd.whileLoop t B) C).sem Q'.eval := by
  have hxs_dn : Disjoint (Set.range xs) (Set.range xs_n) :=
    hdisj_n.mono_left (Set.subset_union_left.trans (Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left)))
  have hI_dn : Disjoint I.fv (Set.range xs_n) :=
    hdisj_n.mono_left (Set.subset_union_right.trans (Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left)))
  have ht_dn : Disjoint t.fv (Set.range xs_n) :=
    hdisj_n.mono_left (Set.subset_union_right.trans (Set.subset_union_left.trans
      Set.subset_union_left))
  have hR_dn : Disjoint R.usedVars (Set.range xs_n) :=
    hdisj_n.mono_left (Set.subset_union_right.trans Set.subset_union_left)
  have hC_dn : Disjoint C.usedVars (Set.range xs_n) :=
    hdisj_n.mono_left Set.subset_union_right
  have hxs_di : Disjoint (Set.range xs) (Set.range xs_i) :=
    hdisj_i.mono_left (Set.subset_union_left.trans (Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left)))
  have hI_di : Disjoint I.fv (Set.range xs_i) :=
    hdisj_i.mono_left (Set.subset_union_right.trans (Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left)))
  have ht_di : Disjoint t.fv (Set.range xs_i) :=
    hdisj_i.mono_left (Set.subset_union_right.trans (Set.subset_union_left.trans
      Set.subset_union_left))
  have hR_di : Disjoint R.usedVars (Set.range xs_i) :=
    hdisj_i.mono_left (Set.subset_union_right.trans Set.subset_union_left)
  have hB_di : Disjoint B.usedVars (Set.range xs_i) :=
    hdisj_i.mono_left Set.subset_union_right
  have hrefine : ∀ s o, I.eval s → LoopSem t.eval B.sem s o →
      (o = .err → False) ∧
      (∀ s_mid o_fin, o = .ok s_mid → C.sem s_mid o_fin → SpecSem xs I R s o_fin) := by
    intro s₀ o₀ hIs₀ hW
    induction hW with
    | @exit s hnt =>
      refine ⟨(fun h ↦ by cases h), fun s_mid o_fin ho hC ↦ ?_⟩
      cases ho
      let s₁ := copyVec xs xs_n s s
      have hag : ∀ v, v ∉ Set.range xs_n → s₁ v = s v := fun _ hv ↦ copyVec_not_mem s s hv
      have hpre2 : ((I.and t.not).and (vecEq xs xs_n)).eval s₁ := by
        rw [Form.eval_and, Form.eval_and, Form.eval_not, vecEq_eval]
        refine ⟨⟨?_, ?_⟩, fun k ↦ ?_⟩
        · exact (Form.eval_congr fun v hv ↦ (hag v (Set.disjoint_left.mp hI_dn hv)).symm).mp hIs₀
        · intro ht₁
          exact hnt ((Form.eval_congr fun v hv ↦ hag v (Set.disjoint_left.mp ht_dn hv)).mp ht₁)
        · rw [hag (xs k) (Set.disjoint_left.mp hxs_dn ⟨k, rfl⟩)]
          exact (copyVec_eq hxs_n s s k).symm
      cases o_fin with
      | err =>
        have hC₁ : C.sem s₁ .err :=
          Cmd.sem_indep_err hC_dn (fun v hv ↦ (hag v hv).symm) hC
        exact False.elim (hoareValid_no_err hprem2 hpre2 hC₁)
      | brk s_fin => exact False.elim (C.sem_no_brk _ _ hC)
      | ok s_fin =>
        rcases Cmd.sem_indep_ok hC_dn (fun v hv ↦ (hag v hv).symm) hC with
          ⟨s₁', hag', hU', hC₁⟩
        have hpost2 : (substOld xs xs_n R).eval s₁' := hoareValid_ok hprem2 hpre2 hC₁
        have hframeC : ∀ v, v ∉ Set.range xs → s_fin v = s v :=
          fun v hv ↦ C.sem_modVars hC v fun hm ↦ hv (hmodC hm)
        have hframe₁ : ∀ v, v ∉ Set.range xs → s₁' v = s₁ v := by
          intro v hv
          classical
          by_cases hvn : v ∈ Set.range xs_n
          · exact hU' v hvn
          · rw [hag' v hvn, hframeC v hv, (hag v hvn).symm]
        have hvec2 : ∀ k, s₁ (xs k) = s₁ (xs_n k) :=
          (vecEq_eval xs xs_n s₁).mp ((Form.eval_and ..).mp hpre2).2
        have hRs₁ : R.evalRel s₁ s₁' :=
          (eval_substOld hxs hxs_dn hvec2 hframe₁).mp hpost2
        have hRs : R.evalRel s s_fin :=
          (RelForm.evalRel_congr fun v hv ↦
            ⟨hag v (Set.disjoint_left.mp hR_dn hv),
              hag' v (Set.disjoint_left.mp hR_dn hv)⟩).mp hRs₁
        exact SpecSem.ok hIs₀ hframeC hRs
    | @err s ht hB =>
      refine ⟨fun _ ↦ ?_, (fun _ _ h _ ↦ by cases h)⟩
      let s₁ := copyVec xs xs_i s s
      have hag : ∀ v, v ∉ Set.range xs_i → s₁ v = s v := fun _ hv ↦ copyVec_not_mem s s hv
      have hpre3 : ((I.and t).and (vecEq xs xs_i)).eval s₁ := by
        rw [Form.eval_and, Form.eval_and, vecEq_eval]
        refine ⟨⟨?_, ?_⟩, fun k ↦ ?_⟩
        · exact (Form.eval_congr fun v hv ↦ (hag v (Set.disjoint_left.mp hI_di hv)).symm).mp hIs₀
        · exact (Form.eval_congr fun v hv ↦ (hag v (Set.disjoint_left.mp ht_di hv)).symm).mp ht
        · rw [hag (xs k) (Set.disjoint_left.mp hxs_di ⟨k, rfl⟩)]
          exact (copyVec_eq hxs_i s s k).symm
      exact hoareValid_no_err hprem3 hpre3
        ((Cmd.sem_seq ..).mpr
          (seqSem.err (Cmd.sem_indep_err hB_di (fun v hv ↦ (hag v hv).symm) hB)))
    | brk _ hB => exact False.elim (B.sem_no_brk _ _ hB)
    | @step s s' o ht hB _ ih =>
      let s₁ := copyVec xs xs_i s s
      have hag : ∀ v, v ∉ Set.range xs_i → s₁ v = s v := fun _ hv ↦ copyVec_not_mem s s hv
      have hpre3 : ((I.and t).and (vecEq xs xs_i)).eval s₁ := by
        rw [Form.eval_and, Form.eval_and, vecEq_eval]
        refine ⟨⟨?_, ?_⟩, fun k ↦ ?_⟩
        · exact (Form.eval_congr fun v hv ↦ (hag v (Set.disjoint_left.mp hI_di hv)).symm).mp hIs₀
        · exact (Form.eval_congr fun v hv ↦ (hag v (Set.disjoint_left.mp ht_di hv)).symm).mp ht
        · rw [hag (xs k) (Set.disjoint_left.mp hxs_di ⟨k, rfl⟩)]
          exact (copyVec_eq hxs_i s s k).symm
      rcases Cmd.sem_indep_ok hB_di (fun v hv ↦ (hag v hv).symm) hB with
        ⟨s₁', hag', hU', hB₁⟩
      have hIs' : I.eval s' := by
        classical
        by_contra hnIs'
        have hnIs₁' : ¬ I.eval s₁' := fun h ↦
          hnIs' ((Form.eval_congr fun v hv ↦ hag' v (Set.disjoint_left.mp hI_di hv)).mp h)
        exact hoareValid_no_err hprem3 hpre3
          ((Cmd.sem_seq ..).mpr (seqSem.step hB₁ ((Cmd.sem_spec ..).mpr (SpecSem.err hnIs₁'))))
      rcases ih hIs' with ⟨ihe, iho⟩
      refine ⟨ihe, fun s_mid o_fin ho hC ↦ ?_⟩
      have hspec' : SpecSem xs I R s' o_fin := iho s_mid o_fin ho hC
      cases hspec' with
      | err hn => exact False.elim (hn hIs')
      | @ok s_n _ hframe' hRs' =>
        let s₁n := copyVec xs xs_i s s_n
        have hagn : ∀ v, v ∉ Set.range xs_i → s₁n v = s_n v :=
          fun _ hv ↦ copyVec_not_mem s s_n hv
        have hIs₁' : I.eval s₁' :=
          (Form.eval_congr fun v hv ↦ (hag' v (Set.disjoint_left.mp hI_di hv)).symm).mp hIs'
        have hframe₁' : ∀ v, v ∉ Set.range xs → s₁n v = s₁' v := by
          intro v hv
          classical
          by_cases hvi : v ∈ Set.range xs_i
          · rcases hvi with ⟨k, rfl⟩
            change copyVec xs xs_i s s_n (xs_i k) = s₁' (xs_i k)
            rw [copyVec_eq hxs_i s s_n k, hU' (xs_i k) ⟨k, rfl⟩]
            exact (copyVec_eq hxs_i s s k).symm
          · rw [hagn v hvi, hframe' v hv, (hag' v hvi).symm]
        have hRs₁' : R.evalRel s₁' s₁n :=
          (RelForm.evalRel_congr fun v hv ↦
            ⟨(hag' v (Set.disjoint_left.mp hR_di hv)).symm,
              (hagn v (Set.disjoint_left.mp hR_di hv)).symm⟩).mp hRs'
        have hpost3 : (substOld xs xs_i R).eval s₁n :=
          hoareValid_ok hprem3 hpre3
            ((Cmd.sem_seq ..).mpr (seqSem.step hB₁
              ((Cmd.sem_spec ..).mpr (SpecSem.ok hIs₁' hframe₁' hRs₁'))))
        have hframeB : ∀ v, v ∉ Set.range xs → s' v = s v :=
          fun v hv ↦ B.sem_modVars hB v fun hm ↦ hv (hmodB hm)
        have hframeAll : ∀ v, v ∉ Set.range xs → s_n v = s v :=
          fun v hv ↦ (hframe' v hv).trans (hframeB v hv)
        have hframe₁All : ∀ v, v ∉ Set.range xs → s₁n v = s₁ v := by
          intro v hv
          classical
          by_cases hvi : v ∈ Set.range xs_i
          · rcases hvi with ⟨k, rfl⟩
            change copyVec xs xs_i s s_n (xs_i k) = copyVec xs xs_i s s (xs_i k)
            rw [copyVec_eq hxs_i s s_n k, copyVec_eq hxs_i s s k]
          · rw [hagn v hvi, hframeAll v hv, (hag v hvi).symm]
        have hvec3 : ∀ k, s₁ (xs k) = s₁ (xs_i k) :=
          (vecEq_eval xs xs_i s₁).mp ((Form.eval_and ..).mp hpre3).2
        have hRs₁ : R.evalRel s₁ s₁n :=
          (eval_substOld hxs hxs_di hvec3 hframe₁All).mp hpost3
        have hRs : R.evalRel s s_n :=
          (RelForm.evalRel_congr fun v hv ↦
            ⟨hag v (Set.disjoint_left.mp hR_di hv),
              hagn v (Set.disjoint_left.mp hR_di hv)⟩).mp hRs₁
        exact SpecSem.ok hIs₀ hframeAll hRs
  refine hoareValid_iff.mpr fun s₀ o hP₀ hseq ↦ ?_
  rw [Cmd.sem_seq] at hseq
  have hIs₀ : I.eval s₀ := by
    classical
    by_contra hnI
    exact hoareValid_no_err hprem1 hP₀ ((Cmd.sem_spec ..).mpr (SpecSem.err hnI))
  cases hseq with
  | err hW =>
    rw [Cmd.sem_whileLoop] at hW
    exact False.elim ((hrefine s₀ .err hIs₀ hW).1 rfl)
  | brk hW =>
    rw [Cmd.sem_whileLoop] at hW
    exact False.elim (loopSem_not_brk hW)
  | step hW hC =>
    rw [Cmd.sem_whileLoop] at hW
    exact hoareValid_iff.mp hprem1 s₀ o hP₀
      ((Cmd.sem_spec ..).mpr ((hrefine s₀ (.ok _) hIs₀ hW).2 _ o rfl hC))

/-- Semantic soundness of Rule `SUMMARY` (`main.tex:1195-1208`):
given any single-state pre/post pair `(P', Q')` satisfying the specification statement
`xs:[I, R]` together with the exit and inductive-step premises, the loop `while t do B` satisfies
`⊨ {P'} while t do B {Q'}`. -/
theorem summary_rule_sound [DecidableEq V] {n : ℕ} {xs xs_n xs_i : Fin n → V}
    {t I P' Q' : StateForm V D} {R : RelForm V D} {B : Cmd V D}
    (hxs : Function.Injective xs) (hmod : B.modVars ⊆ Set.range xs)
    (hxs_n : Function.Injective xs_n)
    (hdisj_n : Disjoint (Set.range xs ∪ I.fv ∪ t.fv ∪ R.usedVars) (Set.range xs_n))
    (hxs_i : Function.Injective xs_i)
    (hdisj_i : Disjoint (Set.range xs ∪ I.fv ∪ t.fv ∪ R.usedVars ∪ B.usedVars) (Set.range xs_i))
    (hprem1 : HoareValid P'.eval (Cmd.spec xs I R).sem Q'.eval)
    (hprem2 : HoareValid ((I.and t.not).and (vecEq xs xs_n)).eval Cmd.skip.sem
      (substOld xs xs_n R).eval)
    (hprem3 : HoareValid ((I.and t).and (vecEq xs xs_i)).eval
      (Cmd.seq B (Cmd.spec xs I R)).sem (substOld xs xs_i R).eval) :
    HoareValid P'.eval (Cmd.whileLoop t B).sem Q'.eval := by
  have hdisj_n' :
      Disjoint (Set.range xs ∪ I.fv ∪ t.fv ∪ R.usedVars ∪ (Cmd.skip : Cmd V D).usedVars)
        (Set.range xs_n) := by
    rw [Cmd.usedVars_skip, Set.union_empty]
    exact hdisj_n
  have hmodSkip : (Cmd.skip : Cmd V D).modVars ⊆ Set.range xs := by
    rw [Cmd.modVars_skip]
    exact Set.empty_subset _
  have htrail := summary_rule_trail_sound hxs hmod hmodSkip hxs_n hdisj_n' hxs_i
    hdisj_i hprem1 hprem2 hprem3
  refine hoareValid_iff.mpr fun s₀ o hP₀ hW ↦ ?_
  cases o with
  | ok s_n =>
    exact hoareValid_iff.mp htrail s₀ (.ok s_n) hP₀
      ((Cmd.sem_seq ..).mpr (seqSem.step hW ((Cmd.sem_skip ..).mpr rfl)))
  | err =>
    exact hoareValid_iff.mp htrail s₀ .err hP₀ ((Cmd.sem_seq ..).mpr (seqSem.err hW))
  | brk s_n =>
    rw [Cmd.sem_whileLoop] at hW
    exact False.elim (loopSem_not_brk hW)

/-- Syntactic Hoare logic derivability `⊢ {P} c {Q}` (`main.tex:1120, 1173-1208`) with rules for
`skip`, `assign`, `seq`, `ite`, consequence, frame/invariance, fresh auxiliary-variable snapshot,
specification statements (`SPEC`), and loop summaries (`SUMMARY`). -/
inductive HoareDeriv [DecidableEq V] : StateForm V D → Cmd V D → StateForm V D → Prop where
  /-- Rule for `skip`. -/
  | skip (P : StateForm V D) : HoareDeriv P Cmd.skip P
  /-- Rule for variable assignment. -/
  | assign {P Q : StateForm V D} (x : V) {k : ℕ} (f : (Fin k → D) → D) (args : Fin k → V)
      (h : ∀ s, P.eval s → Q.eval (Function.update s x (f (fun j ↦ s (args j))))) :
      HoareDeriv P (Cmd.assign x f args) Q
  /-- Rule for sequential composition `c₁ ; c₂`. -/
  | seq {P M Q : StateForm V D} {c₁ c₂ : Cmd V D}
      (h₁ : HoareDeriv P c₁ M) (h₂ : HoareDeriv M c₂ Q) : HoareDeriv P (Cmd.seq c₁ c₂) Q
  /-- Rule for conditional branching. -/
  | ite {P Q b : StateForm V D} {c₁ c₂ : Cmd V D}
      (h₁ : HoareDeriv (P.and b) c₁ Q) (h₂ : HoareDeriv (P.and b.not) c₂ Q) :
      HoareDeriv P (Cmd.ite b c₁ c₂) Q
  /-- Rule of consequence (relative to semantic entailment). -/
  | conseq {P P' Q Q' : StateForm V D} {c : Cmd V D}
      (hP : ∀ s, P'.eval s → P.eval s) (hc : HoareDeriv P c Q)
      (hQ : ∀ s, Q.eval s → Q'.eval s) : HoareDeriv P' c Q'
  /-- Standard Hoare invariance (frame) rule for formulas disjoint from `mod(c)`. -/
  | frame {P Q F : StateForm V D} {c : Cmd V D}
      (hdisj : Disjoint F.fv c.modVars) (hc : HoareDeriv P c Q) :
      HoareDeriv (P.and F) c (Q.and F)
  /-- Standard fresh logical-variable snapshot introduction (`main.tex:1260`): introducing a
  fresh vector `xs_f` initialized to `xs` when `xs_f` does not occur in `P`, `Q`, `xs`, or `c`. -/
  | auxVar {n : ℕ} (xs xs_f : Fin n → V) {P Q : StateForm V D} {c : Cmd V D}
      (hxs_f : Function.Injective xs_f)
      (hdisj : Disjoint (Set.range xs ∪ P.fv ∪ Q.fv ∪ c.usedVars) (Set.range xs_f))
      (hc : HoareDeriv (P.and (vecEq xs xs_f)) c Q) :
      HoareDeriv P c Q
  /-- Repaired Rule `SPEC` (`main.tex:1173-1177` with `xs = xs₀` in the precondition). -/
  | spec {n : ℕ} (xs xs₀ : Fin n → V) (hxs : Function.Injective xs)
      (hdisj : Disjoint (Set.range xs) (Set.range xs₀))
      (P : StateForm V D) (Q : RelForm V D) :
      HoareDeriv (P.and (vecEq xs xs₀)) (Cmd.spec xs P Q) (substOld xs xs₀ Q)
  /-- Rule `SUMMARY` (`main.tex:1195-1208`). -/
  | summary {n : ℕ} (xs xs_n xs_i : Fin n → V) {t I P' Q' : StateForm V D}
      {R : RelForm V D} {B : Cmd V D}
      (hxs : Function.Injective xs) (hmod : B.modVars ⊆ Set.range xs)
      (hxs_n : Function.Injective xs_n)
      (hdisj_n : Disjoint (Set.range xs ∪ I.fv ∪ t.fv ∪ R.usedVars) (Set.range xs_n))
      (hxs_i : Function.Injective xs_i)
      (hdisj_i : Disjoint (Set.range xs ∪ I.fv ∪ t.fv ∪ R.usedVars ∪ B.usedVars) (Set.range xs_i))
      (hprem1 : HoareDeriv P' (Cmd.spec xs I R) Q')
      (hprem2 : HoareDeriv ((I.and t.not).and (vecEq xs xs_n)) Cmd.skip (substOld xs xs_n R))
      (hprem3 : HoareDeriv ((I.and t).and (vecEq xs xs_i)) (Cmd.seq B (Cmd.spec xs I R))
        (substOld xs xs_i R)) :
      HoareDeriv P' (Cmd.whileLoop t B) Q'

/-- Relational specialization of Rule `SUMMARY` (`main.tex:1195-1208`) for a relational
postcondition `Q : RelForm V D`, with `P ∧ xs = xs₀` and `Q[old(xs) ↦ xs₀]` in both Premise 1
and the conclusion. -/
theorem hoareDeriv_summary_relational [DecidableEq V] {n : ℕ}
    (xs xs₀ xs_n xs_i : Fin n → V) {t I P : StateForm V D} {Q R : RelForm V D} {B : Cmd V D}
    (hxs : Function.Injective xs) (hmod : B.modVars ⊆ Set.range xs)
    (hxs_n : Function.Injective xs_n)
    (hdisj_n : Disjoint (Set.range xs ∪ I.fv ∪ t.fv ∪ R.usedVars) (Set.range xs_n))
    (hxs_i : Function.Injective xs_i)
    (hdisj_i : Disjoint (Set.range xs ∪ I.fv ∪ t.fv ∪ R.usedVars ∪ B.usedVars) (Set.range xs_i))
    (hprem1 : HoareDeriv (P.and (vecEq xs xs₀)) (Cmd.spec xs I R) (substOld xs xs₀ Q))
    (hprem2 : HoareDeriv ((I.and t.not).and (vecEq xs xs_n)) Cmd.skip (substOld xs xs_n R))
    (hprem3 : HoareDeriv ((I.and t).and (vecEq xs xs_i)) (Cmd.seq B (Cmd.spec xs I R))
      (substOld xs xs_i R)) :
    HoareDeriv (P.and (vecEq xs xs₀)) (Cmd.whileLoop t B) (substOld xs xs₀ Q) :=
  HoareDeriv.summary xs xs_n xs_i hxs hmod hxs_n hdisj_n hxs_i hdisj_i hprem1 hprem2 hprem3

/-- Unary-postcondition specialization of Rule `SUMMARY` matching the literal Premise 1
`⊢ {P} xs:[I, R] {Q}` of `main.tex:1200` when `Q` is a single-state formula. -/
theorem hoareDeriv_summary_unary [DecidableEq V] {n : ℕ}
    (xs xs₀ xs_n xs_i : Fin n → V) {t I P Q : StateForm V D} {R : RelForm V D} {B : Cmd V D}
    (hxs : Function.Injective xs) (hmod : B.modVars ⊆ Set.range xs)
    (hxs_n : Function.Injective xs_n)
    (hdisj_n : Disjoint (Set.range xs ∪ I.fv ∪ t.fv ∪ R.usedVars) (Set.range xs_n))
    (hxs_i : Function.Injective xs_i)
    (hdisj_i : Disjoint (Set.range xs ∪ I.fv ∪ t.fv ∪ R.usedVars ∪ B.usedVars) (Set.range xs_i))
    (hprem1 : HoareDeriv P (Cmd.spec xs I R) Q)
    (hprem2 : HoareDeriv ((I.and t.not).and (vecEq xs xs_n)) Cmd.skip (substOld xs xs_n R))
    (hprem3 : HoareDeriv ((I.and t).and (vecEq xs xs_i)) (Cmd.seq B (Cmd.spec xs I R))
      (substOld xs xs_i R)) :
    HoareDeriv (P.and (vecEq xs xs₀)) (Cmd.whileLoop t B) Q :=
  HoareDeriv.conseq (fun _ h ↦ ((Form.eval_and ..).mp h).1)
    (HoareDeriv.summary xs xs_n xs_i hxs hmod hxs_n hdisj_n hxs_i hdisj_i hprem1 hprem2 hprem3)
    (fun _ h ↦ h)

/-- Soundness of the syntactic Hoare proof system `HoareDeriv` including `SPEC` and `SUMMARY`. -/
theorem hoareDeriv_sound [DecidableEq V] {P Q : StateForm V D} {c : Cmd V D}
    (h : HoareDeriv P c Q) : HoareValid P.eval c.sem Q.eval := by
  induction h with
  | skip _ =>
    refine hoareValid_iff.mpr fun _ _ hP ho ↦ ?_
    rw [Cmd.sem_skip] at ho
    cases ho
    exact Outcome.holds_ok.mpr hP
  | assign _ _ _ h =>
    refine hoareValid_iff.mpr fun s _ hP ho ↦ ?_
    rw [Cmd.sem_assign] at ho
    cases ho
    exact Outcome.holds_ok.mpr (h s hP)
  | seq _ _ ih₁ ih₂ =>
    refine hoareValid_iff.mpr fun s o hP hseq ↦ ?_
    rw [Cmd.sem_seq] at hseq
    cases hseq with
    | err h₁ => exact False.elim (hoareValid_no_err ih₁ hP h₁)
    | brk h₁ => exact False.elim (hoareValid_no_brk ih₁ hP h₁)
    | step h₁ h₂ => exact hoareValid_iff.mp ih₂ _ o (hoareValid_ok ih₁ hP h₁) h₂
  | ite _ _ ih₁ ih₂ =>
    refine hoareValid_iff.mpr fun s o hP hite ↦ ?_
    rw [Cmd.sem_ite] at hite
    rcases hite with ⟨hb, h₁⟩ | ⟨hnb, h₂⟩
    · exact hoareValid_iff.mp ih₁ s o ((Form.eval_and ..).mpr ⟨hP, hb⟩) h₁
    · exact hoareValid_iff.mp ih₂ s o
        ((Form.eval_and ..).mpr ⟨hP, (Form.eval_not ..).mpr hnb⟩) h₂
  | conseq hP _ hQ ih => exact hoareValid_conseq hP ih hQ
  | @frame P Q F c hdisj _ ih =>
    refine hoareValid_iff.mpr fun s o hPF hc ↦ ?_
    rw [Form.eval_and] at hPF
    have hQ := hoareValid_iff.mp ih s o hPF.1 hc
    rcases Outcome.holds_iff.mp hQ with ⟨s', rfl, hQs'⟩
    refine Outcome.holds_ok.mpr ((Form.eval_and ..).mpr ⟨hQs', ?_⟩)
    exact (Form.eval_congr fun v hv ↦
      (c.sem_modVars hc v (Set.disjoint_left.mp hdisj hv)).symm).mp hPF.2
  | @auxVar n xs xs_f P Q c hxs_f hdisj _ ih =>
    have hxs_df : Disjoint (Set.range xs) (Set.range xs_f) :=
      hdisj.mono_left (Set.subset_union_left.trans (Set.subset_union_left.trans
        Set.subset_union_left))
    have hP_df : Disjoint P.fv (Set.range xs_f) :=
      hdisj.mono_left (Set.subset_union_right.trans (Set.subset_union_left.trans
        Set.subset_union_left))
    have hQ_df : Disjoint Q.fv (Set.range xs_f) :=
      hdisj.mono_left (Set.subset_union_right.trans Set.subset_union_left)
    have hc_df : Disjoint c.usedVars (Set.range xs_f) :=
      hdisj.mono_left Set.subset_union_right
    refine hoareValid_iff.mpr fun s o hP hc ↦ ?_
    let s₁ := copyVec xs xs_f s s
    have hag : ∀ v, v ∉ Set.range xs_f → s₁ v = s v := fun _ hv ↦ copyVec_not_mem s s hv
    have hpre₁ : (P.and (vecEq xs xs_f)).eval s₁ := by
      rw [Form.eval_and, vecEq_eval]
      refine ⟨?_, fun k ↦ ?_⟩
      · exact (Form.eval_congr fun v hv ↦ (hag v (Set.disjoint_left.mp hP_df hv)).symm).mp hP
      · rw [hag (xs k) (Set.disjoint_left.mp hxs_df ⟨k, rfl⟩)]
        exact (copyVec_eq hxs_f s s k).symm
    cases o with
    | err =>
      exact False.elim (hoareValid_no_err ih hpre₁
        (Cmd.sem_indep_err hc_df (fun v hv ↦ (hag v hv).symm) hc))
    | brk _ => exact False.elim (c.sem_no_brk _ _ hc)
    | ok s' =>
      rcases Cmd.sem_indep_ok hc_df (fun v hv ↦ (hag v hv).symm) hc with ⟨s₁', hag', _, hc₁⟩
      have hQ₁ := hoareValid_ok ih hpre₁ hc₁
      exact Outcome.holds_ok.mpr
        ((Form.eval_congr fun v hv ↦ hag' v (Set.disjoint_left.mp hQ_df hv)).mp hQ₁)
  | spec xs xs₀ hxs hdisj P Q => exact spec_rule_sound hxs hdisj P Q
  | summary xs xs_n xs_i hxs hmod hxs_n hdisj_n hxs_i hdisj_i _ _ _ ih₁ ih₂ ih₃ =>
    exact summary_rule_sound hxs hmod hxs_n hdisj_n hxs_i hdisj_i ih₁ ih₂ ih₃

/-- Deriving Premise 1 of Rule `SUMMARY` from Rule `SPEC` and consequence (`main.tex:1210-1211`):
whenever `P ∧ xs = xs₀` implies `I` and `R[old(xs) ↦ xs₀]` implies `Q'`,
`⊢ {P ∧ xs = xs₀} xs:[I, R] {Q'}` is derivable in `HoareDeriv`. -/
theorem hoareDeriv_summary_prem1 [DecidableEq V] {n : ℕ} (xs xs₀ : Fin n → V)
    {P I Q' : StateForm V D} {R : RelForm V D}
    (hxs : Function.Injective xs) (hdisj : Disjoint (Set.range xs) (Set.range xs₀))
    (hinit : ∀ s, (P.and (vecEq xs xs₀)).eval s → I.eval s)
    (hpost : ∀ s, (substOld xs xs₀ R).eval s → Q'.eval s) :
    HoareDeriv (P.and (vecEq xs xs₀)) (Cmd.spec xs I R) Q' :=
  HoareDeriv.conseq
    (fun s h ↦ (Form.eval_and ..).mpr ⟨hinit s h, ((Form.eval_and ..).mp h).2⟩)
    (HoareDeriv.spec xs xs₀ hxs hdisj I R)
    hpost

/-- Deriving Premise 2 of Rule `SUMMARY` from `I ∧ ¬ t → R[old(xs) ↦ xs]` (`main.tex:1220`). -/
theorem hoareDeriv_summary_prem2 [DecidableEq V] {n : ℕ} (xs xs_n : Fin n → V)
    {t I : StateForm V D} {R : RelForm V D}
    (hxs : Function.Injective xs) (hdisj : Disjoint (Set.range xs) (Set.range xs_n))
    (hexit : ∀ s, I.eval s → ¬ t.eval s → R.evalRel s s) :
    HoareDeriv ((I.and t.not).and (vecEq xs xs_n)) Cmd.skip (substOld xs xs_n R) := by
  refine HoareDeriv.conseq (fun _ h ↦ h) (HoareDeriv.skip _) fun s h ↦ ?_
  rw [Form.eval_and, Form.eval_and, Form.eval_not, vecEq_eval] at h
  exact (eval_substOld hxs hdisj h.2 (fun _ _ ↦ rfl)).mpr (hexit s h.1.1 h.1.2)

/-- Deriving Premise 3 of Rule `SUMMARY` from a body triple, fresh post-body snapshot `xs_j`,
frame formula `F`, and Rule `SPEC` (`main.tex:1257-1267`). -/
theorem hoareDeriv_summary_prem3 [DecidableEq V] {n : ℕ} (xs xs_i xs_j : Fin n → V)
    {t I : StateForm V D} {R : RelForm V D} {B : Cmd V D}
    (hxs : Function.Injective xs) (hxs_j : Function.Injective xs_j)
    (M F : StateForm V D)
    (hdisj_j :
      Disjoint (Set.range xs ∪ M.fv ∪ (substOld xs xs_i R).fv ∪ (Cmd.spec xs I R).usedVars)
        (Set.range xs_j))
    (hframe : Disjoint F.fv (Set.range xs))
    (hB : HoareDeriv ((I.and t).and (vecEq xs xs_i)) B M)
    (hMF : ∀ s, (M.and (vecEq xs xs_j)).eval s → ((I.and (vecEq xs xs_j)).and F).eval s)
    (hstep : ∀ s, ((substOld xs xs_j R).and F).eval s → (substOld xs xs_i R).eval s) :
    HoareDeriv ((I.and t).and (vecEq xs xs_i)) (Cmd.seq B (Cmd.spec xs I R))
      (substOld xs xs_i R) := by
  have hdisj_xsj : Disjoint (Set.range xs) (Set.range xs_j) :=
    hdisj_j.mono_left (Set.subset_union_left.trans (Set.subset_union_left.trans
      Set.subset_union_left))
  have hframe' : Disjoint F.fv (Cmd.spec xs I R).modVars := by
    rw [Cmd.modVars_spec]
    exact hframe
  have hspec : HoareDeriv M (Cmd.spec xs I R) (substOld xs xs_i R) :=
    HoareDeriv.auxVar xs xs_j hxs_j hdisj_j
      (HoareDeriv.conseq hMF
        (HoareDeriv.frame (c := Cmd.spec xs I R) hframe'
          (HoareDeriv.spec xs xs_j hxs hdisj_xsj I R))
        hstep)
  exact HoareDeriv.seq hB hspec

end ProofRules

end Papers.arxiv_2010_05812
