module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Liu, "The combinatorial equivalence of a
   computability theoretic question", arXiv:2012.13588, https://arxiv.org/abs/2012.13588.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13588.VariableWord
public import TauCeti.Computability.Approximation.Jump
public import TauCeti.Computability.TuringDegree

/-!
# Variable-Word Color Reduction and Jump Promotion

This module formalizes the composition of strict $\omega$-variable words, the iterative
color-reduction equivalence between $k$ and $k + 1$ colors ($k \ge 2$) for $\mathrm{VWI}(d, k)$,
$\mathrm{VW}(d, k)$, and $\mathrm{OVW}(d, k)$, and the Turing-jump promotion from any
$Z$-computable $\mathrm{VW}$ solution to a $Z'$-computable $\mathrm{OVW}$ solution, all under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_13588.compInfVarWord`: substitution composition of infinite variable words
  and its evaluation identity $(v \circ w)(\vec{a}) = v(w(\vec{a}))$.
* `Papers.arxiv_2012_13588.everyVwiAdmitsComputableSolution_succ_iff`,
  `Papers.arxiv_2012_13588.everyVwAdmitsComputableSolution_succ_iff`,
  `Papers.arxiv_2012_13588.everyOvwAdmitsComputableSolution_succ_iff`: equivalence between
  $k$-color and $(k + 1)$-color problems for $k \ge 2$.
* `Papers.arxiv_2012_13588.exists_ovwSolution_computableIn_jump_of_vwSolution`: promotion of any
  $Z$-computable $\mathrm{VW}(d, k)$ solution to a $Z'$-computable $\mathrm{OVW}(d, k)$ solution.

## Source correspondence

* Section 2, iterative color reduction
  (`combequiv2.tex`, lines 458–471): `compInfVarWord`,
  `everyVwiAdmitsComputableSolution_succ_iff`, `everyVwAdmitsComputableSolution_succ_iff`,
  `everyOvwAdmitsComputableSolution_succ_iff`.
* Section 2, jump promotion $\mathrm{VW} \to \mathrm{OVW}$ (lines 478–481):
  `exists_ovwSolution_computableIn_jump_of_vwSolution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13588

private def varSymRight {d : ℕ} : VarSym d → ℕ
  | Sum.inl _ => 0
  | Sum.inr m => m

private theorem primrec_varSymRight {d : ℕ} : Primrec (varSymRight (d := d)) :=
  (Primrec.sumCasesOn Primrec.id (Primrec.const 0).to₂ Primrec.snd.to₂).of_eq fun s => by
    cases s <;> rfl

/-! ### Composition of strict $\omega$-variable words and iterative color reduction -/

/-- Substitution composition of two infinite variable words. -/
def compInfVarWord {d : ℕ} (v w : InfVarWord d) : InfVarWord d :=
  fun t =>
    match v t with
    | Sum.inl c => Sum.inl c
    | Sum.inr i => w i

theorem compInfVarWord_def {d : ℕ} (v w : InfVarWord d) (t : ℕ) :
    compInfVarWord v w t =
      match v t with
      | Sum.inl c => Sum.inl c
      | Sum.inr i => w i := by rfl

theorem mem_varPosInf_compInfVarWord {d : ℕ} {v w : InfVarWord d} {m t : ℕ} :
    t ∈ varPosInf (compInfVarWord v w) m ↔ ∃ i ∈ varPosInf w m, t ∈ varPosInf v i := by
  simp only [mem_varPosInf, compInfVarWord_def]; cases v t <;> simp

theorem IsStrictOmegaVarWord.varOccursInf_all_compInfVarWord {d : ℕ} {v w : InfVarWord d}
    (hv : IsStrictOmegaVarWord d v) (hw : IsStrictOmegaVarWord d w) (m : ℕ) :
    varOccursInf (compInfVarWord v w) m :=
  varOccursInf_of_mem <| mem_varPosInf_compInfVarWord.mpr
    ⟨firstOccInf w m, firstOccInf_mem (hw.varOccursInf_all m),
      firstOccInf_mem (hv.varOccursInf_all (firstOccInf w m))⟩

theorem IsStrictOmegaVarWord.firstOccInf_compInfVarWord {d : ℕ} {v w : InfVarWord d}
    (hv : IsStrictOmegaVarWord d v) (hw : IsStrictOmegaVarWord d w) (m : ℕ) :
    firstOccInf (compInfVarWord v w) m = firstOccInf v (firstOccInf w m) := by
  refine le_antisymm (firstOccInf_le ?_) ?_
  · simp [compInfVarWord_def, apply_firstOccInf (hv.varOccursInf_all _),
      apply_firstOccInf (hw.varOccursInf_all m)]
  · refine le_firstOccInf (hv.varOccursInf_all_compInfVarWord hw m) fun t ht => ?_
    obtain ⟨i, hiw, htv⟩ := mem_varPosInf_compInfVarWord.mp ht
    exact (hv.strictMono_firstOccInf.monotone (firstOccInf_le (mem_varPosInf.mp hiw))).trans
      (firstOccInf_le (mem_varPosInf.mp htv))

theorem IsStrictOmegaVarWord.comp {d : ℕ} {v w : InfVarWord d}
    (hv : IsStrictOmegaVarWord d v) (hw : IsStrictOmegaVarWord d w) :
    IsStrictOmegaVarWord d (compInfVarWord v w) := by
  refine isStrictOmegaVarWord_intro (hv.varOccursInf_all_compInfVarWord hw) fun m₁ m₂ hlt => ?_
  rw [hv.firstOccInf_compInfVarWord hw m₁, hv.firstOccInf_compInfVarWord hw m₂]
  exact hv.strictMono_firstOccInf (hw.strictMono_firstOccInf hlt)

/-- Evaluation of a composite strict $\omega$-variable word satisfies
$(v \circ w)(\vec{a}) = v(w(\vec{a}))$. -/
theorem IsStrictOmegaVarWord.evalInf_compInfVarWord {d : ℕ} {v w : InfVarWord d}
    (hv : IsStrictOmegaVarWord d v) (hw : IsStrictOmegaVarWord d w) (a : List (Fin d)) :
    evalInf (compInfVarWord v w) a = evalInf v (evalInf w a) := by
  have hcomp := hv.comp hw
  apply List.ext_getElem
  · rw [hcomp.length_evalInf, hv.firstOccInf_compInfVarWord hw,
      hv.length_evalInf, hw.length_evalInf]
  · intro t ht₁ ht₂
    cases hvt : v t with
    | inl c =>
      have hct : compInfVarWord v w t = Sum.inl c := by simp [compInfVarWord_def, hvt]
      rw [hcomp.getElem_evalInf_of_inl a ht₁ hct,
        hv.getElem_evalInf_of_inl (evalInf w a) ht₂ hvt]
    | inr i =>
      have hi_lt : i < (evalInf w a).length :=
        hv.lt_of_lt_firstOccInf (hv.length_evalInf (evalInf w a) ▸ ht₂) hvt
      rw [hv.getElem_evalInf_of_inr (evalInf w a) ht₂ hvt]
      cases hwi : w i with
      | inl c =>
        have hct : compInfVarWord v w t = Sum.inl c := by simp [compInfVarWord_def, hvt, hwi]
        rw [hcomp.getElem_evalInf_of_inl a ht₁ hct, hw.getElem_evalInf_of_inl a hi_lt hwi]
      | inr m =>
        have hct : compInfVarWord v w t = Sum.inr m := by simp [compInfVarWord_def, hvt, hwi]
        rw [hcomp.getElem_evalInf_of_inr a ht₁ hct, hw.getElem_evalInf_of_inr a hi_lt hwi]

theorem finite_varPosInf_compInfVarWord {d : ℕ} {v w : InfVarWord d}
    (hv : ∀ i, (varPosInf v i).Finite) (hw : ∀ m, (varPosInf w m).Finite) (m : ℕ) :
    (varPosInf (compInfVarWord v w) m).Finite :=
  ((hw m).biUnion fun i _ => hv i).subset fun _ ht => by
    simpa using mem_varPosInf_compInfVarWord.mp ht

theorem setLt_varPosInf_compInfVarWord {d : ℕ} {v w : InfVarWord d}
    (hv : ∀ i₁ i₂, i₁ < i₂ → SetLt (varPosInf v i₁) (varPosInf v i₂))
    (hw : ∀ m₁ m₂, m₁ < m₂ → SetLt (varPosInf w m₁) (varPosInf w m₂))
    {m₁ m₂ : ℕ} (hlt : m₁ < m₂) :
    SetLt (varPosInf (compInfVarWord v w) m₁) (varPosInf (compInfVarWord v w) m₂) := by
  refine setLt_intro fun t₁ ht₁ t₂ ht₂ => ?_
  obtain ⟨i₁, hi₁, ht₁'⟩ := mem_varPosInf_compInfVarWord.mp ht₁
  obtain ⟨i₂, hi₂, ht₂'⟩ := mem_varPosInf_compInfVarWord.mp ht₂
  exact (hv i₁ i₂ ((hw m₁ m₂ hlt).lt hi₁ hi₂)).lt ht₁' ht₂'

/-- Composition of oracle-computable infinite variable words remains oracle-computable. -/
theorem computableIn_compInfVarWord {d : ℕ} {O : Set (ℕ →. ℕ)} {v w : InfVarWord d}
    (hv : ComputableIn O v) (hw : ComputableIn O w) :
    ComputableIn O (compInfVarWord v w) := by
  have hcomb : Primrec fun p : VarSym d × VarSym d =>
      match p.1 with
      | Sum.inl c => (Sum.inl c : VarSym d)
      | Sum.inr _ => p.2 :=
    (Primrec.sumCasesOn Primrec.fst (Primrec.sumInl.comp Primrec.snd).to₂
      (Primrec.snd.comp Primrec.fst).to₂).of_eq fun p => by cases p.1 <;> rfl
  refine RecursiveIn.of_eq
    (hcomb.computableIn.comp (hv.pair (hw.comp (primrec_varSymRight.computableIn.comp hv))))
    fun t => congrArg Part.some ?_
  cases hvt : v t <;> simp [compInfVarWord, varSymRight, hvt]

private theorem everySolution_of_le {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (P : ∀ {m}, TreeColoring d m → InfVarWord d → Prop)
    (hP_vwi : ∀ {m} {c : TreeColoring d m} {v}, P c v → IsVwiSolution c v)
    (hP_recolor : ∀ {c₁ : TreeColoring d k₁} {c₂ : TreeColoring d k₂} {v},
      P c₂ v → IsMonoInf c₁ v → P c₁ v)
    (h : ∀ c : TreeColoring d k₂, ∃ v, P c v ∧ IsComputableFromColoring c v) :
    ∀ c : TreeColoring d k₁, ∃ v, P c v ∧ IsComputableFromColoring c v := by
  intro c
  let c' : TreeColoring d k₂ := fun a => (c a).castLE hk
  have hc' : ComputableIn {coloringOracle c} c' :=
    (Primrec.fin_val_iff.mp Primrec.fin_val).computableIn.comp (computableIn_self_coloringOracle c)
  obtain ⟨v, hv, hvc'⟩ := h c'
  refine ⟨v, hP_recolor hv (isMonoInf_intro fun a b => ?_),
    isComputableFromColoring_of_computableIn (hvc'.computableIn hc')⟩
  exact Fin.ext (by simpa [c'] using congrArg Fin.val ((hP_vwi hv).isMonoInf.eq a b))

theorem everyVwiAdmitsComputableSolution_of_le {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : EveryVwiAdmitsComputableSolution d k₂) : EveryVwiAdmitsComputableSolution d k₁ :=
  (everyVwiAdmitsComputableSolution_def d k₁).mpr <|
    everySolution_of_le hk IsVwiSolution id
      (fun hv hmono => isVwiSolution_intro hv.isOmegaVarWord hmono)
      ((everyVwiAdmitsComputableSolution_def d k₂).mp h)

theorem everyVwAdmitsComputableSolution_of_le {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : EveryVwAdmitsComputableSolution d k₂) : EveryVwAdmitsComputableSolution d k₁ :=
  (everyVwAdmitsComputableSolution_def d k₁).mpr <|
    everySolution_of_le hk IsVwSolution IsVwSolution.isVwiSolution
      (fun hv hmono =>
        isVwSolution_intro (isVwiSolution_intro hv.isVwiSolution.isOmegaVarWord hmono)
          hv.finite_varPosInf)
      ((everyVwAdmitsComputableSolution_def d k₂).mp h)

theorem everyOvwAdmitsComputableSolution_of_le {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : EveryOvwAdmitsComputableSolution d k₂) : EveryOvwAdmitsComputableSolution d k₁ :=
  (everyOvwAdmitsComputableSolution_def d k₁).mpr <|
    everySolution_of_le hk IsOvwSolution IsOvwSolution.isVwiSolution
      (fun hv hmono => isOvwSolution_intro
        (isVwiSolution_intro hv.isVwiSolution.isOmegaVarWord hmono)
        fun _ _ h₁ h₂ hlt => hv.setLt h₁ h₂ hlt)
      ((everyOvwAdmitsComputableSolution_def d k₂).mp h)

private def mergeTopColor {k : ℕ} (j : Fin (k + 1)) : Fin 2 := if j.val < k then 0 else 1

private theorem primrec_mergeTopColor {k : ℕ} : Primrec (mergeTopColor (k := k)) :=
  Primrec.fin_val_iff.mp <|
    (Primrec.ite (Primrec.nat_lt.comp Primrec.fin_val (Primrec.const k))
      (Primrec.const 0) (Primrec.const 1)).of_eq fun _ => by
      simp only [mergeTopColor]; split_ifs <;> rfl

private def clampColor {k : ℕ} (hk : 0 < k) (j : Fin (k + 1)) : Fin k :=
  ⟨min j.val (k - 1), by omega⟩

private theorem primrec_clampColor {k : ℕ} (hk : 0 < k) : Primrec (clampColor hk) :=
  Primrec.fin_val_iff.mp (Primrec.nat_min.comp Primrec.fin_val (Primrec.const (k - 1)))

private theorem exists_colorReduction_step {d k : ℕ} (hk : 2 ≤ k)
    (P : ∀ {m}, TreeColoring d m → InfVarWord d → Prop)
    (hP_vwi : ∀ {m} {c : TreeColoring d m} {v}, P c v → IsVwiSolution c v)
    (hP_norm : ∀ {m} {c : TreeColoring d m} {v}, P c v → P c (normalizeInfVarWord v))
    (hP_recolor : ∀ {c₁ : TreeColoring d 2} {c₂ : TreeColoring d (k + 1)} {v},
      P c₁ v → IsMonoInf c₂ v → P c₂ v)
    (hP_comp : ∀ {c₁ : TreeColoring d 2} {c₂ : TreeColoring d k}
      {c₃ : TreeColoring d (k + 1)} {v w : InfVarWord d},
      IsStrictOmegaVarWord d v → IsStrictOmegaVarWord d w →
      P c₁ v → P c₂ w → IsMonoInf c₃ (compInfVarWord v w) → P c₃ (compInfVarWord v w))
    (h2_sol : ∀ c : TreeColoring d 2, ∃ v, P c v ∧ IsComputableFromColoring c v)
    (hk_sol : ∀ c : TreeColoring d k, ∃ v, P c v ∧ IsComputableFromColoring c v)
    (c : TreeColoring d (k + 1)) :
    ∃ u : InfVarWord d, P c u ∧ IsComputableFromColoring c u := by
  let cHat : TreeColoring d 2 := fun a => mergeTopColor (c a)
  have hcHat : ComputableIn {coloringOracle c} cHat :=
    primrec_mergeTopColor.computableIn.comp (computableIn_self_coloringOracle c)
  obtain ⟨v₀, hv₀, hv₀_comp⟩ := h2_sol cHat
  let v := normalizeInfVarWord v₀
  have hv_strict : IsStrictOmegaVarWord d v :=
    (hP_vwi hv₀).isOmegaVarWord.isStrictOmegaVarWord_normalizeInfVarWord
  have hv_P : P cHat v := hP_norm hv₀
  have hv_comp : ComputableIn {coloringOracle c} v :=
    computableIn_normalizeInfVarWord (hv₀_comp.computableIn hcHat)
  by_cases htop : cHat (evalInf v []) = 1
  · refine ⟨v, hP_recolor hv_P (isMonoInf_intro fun a b => ?_),
      isComputableFromColoring_of_computableIn hv_comp⟩
    have hval_k : ∀ x, cHat x = 1 → (c x).val = k := fun x hx => by
      simp only [cHat, mergeTopColor] at hx
      split_ifs at hx
      · exact absurd hx (by decide)
      · have := (c x).isLt; omega
    exact Fin.ext ((hval_k _ (((hP_vwi hv_P).isMonoInf.eq a []).trans htop)).trans
      (hval_k _ (((hP_vwi hv_P).isMonoInf.eq b []).trans htop)).symm)
  · have hlt_k : ∀ a, (c (evalInf v a)).val < k := fun a => by
      have ha : cHat (evalInf v a) ≠ 1 := fun h => htop (((hP_vwi hv_P).isMonoInf.eq [] a).trans h)
      simp only [cHat, mergeTopColor] at ha
      by_contra hge; exact ha (ite_eq_right_iff.mpr fun hlt => absurd hlt hge)
    have hk_pos : 0 < k := by omega
    let cTilde : TreeColoring d k := fun a => clampColor hk_pos (c (evalInf v a))
    have hcTilde : ComputableIn {coloringOracle c} cTilde :=
      (primrec_clampColor hk_pos).computableIn.comp
        ((computableIn_self_coloringOracle c).comp (hv_strict.computableIn_evalInf hv_comp))
    obtain ⟨w₀, hw₀, hw₀_comp⟩ := hk_sol cTilde
    let w := normalizeInfVarWord w₀
    have hw_strict : IsStrictOmegaVarWord d w :=
      (hP_vwi hw₀).isOmegaVarWord.isStrictOmegaVarWord_normalizeInfVarWord
    have hw_P : P cTilde w := hP_norm hw₀
    have hw_comp : ComputableIn {coloringOracle c} w :=
      computableIn_normalizeInfVarWord (hw₀_comp.computableIn hcTilde)
    refine ⟨compInfVarWord v w,
      hP_comp hv_strict hw_strict hv_P hw_P (isMonoInf_intro fun a b => ?_),
      isComputableFromColoring_of_computableIn (computableIn_compInfVarWord hv_comp hw_comp)⟩
    rw [hv_strict.evalInf_compInfVarWord hw_strict a,
      hv_strict.evalInf_compInfVarWord hw_strict b]
    have hcab := congrArg Fin.val ((hP_vwi hw_P).isMonoInf.eq a b)
    have hmin_eq : ∀ x, (cTilde x).val = (c (evalInf v x)).val := fun x => by
      have := hlt_k x; simp only [cTilde, clampColor]; omega
    exact Fin.ext ((hmin_eq (evalInf w a)).symm.trans (hcab.trans (hmin_eq (evalInf w b))))

/-- Iterative color-reduction equivalence for $\mathrm{VWI}$ ($k \ge 2$). -/
theorem everyVwiAdmitsComputableSolution_succ_iff (d : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    EveryVwiAdmitsComputableSolution d (k + 1) ↔ EveryVwiAdmitsComputableSolution d k :=
  ⟨everyVwiAdmitsComputableSolution_of_le (Nat.le_succ k), fun hsol =>
    (everyVwiAdmitsComputableSolution_def d (k + 1)).mpr <|
      exists_colorReduction_step hk IsVwiSolution id IsVwiSolution.normalizeInfVarWord
        (fun hv hmono => isVwiSolution_intro hv.isOmegaVarWord hmono)
        (fun hv_s hw_s _ _ hmono => isVwiSolution_intro (hv_s.comp hw_s).isOmegaVarWord hmono)
        ((everyVwiAdmitsComputableSolution_def d 2).mp
          (everyVwiAdmitsComputableSolution_of_le hk hsol))
        ((everyVwiAdmitsComputableSolution_def d k).mp hsol)⟩

/-- Iterative color-reduction equivalence for $\mathrm{VW}$ ($k \ge 2$). -/
theorem everyVwAdmitsComputableSolution_succ_iff (d : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    EveryVwAdmitsComputableSolution d (k + 1) ↔ EveryVwAdmitsComputableSolution d k :=
  ⟨everyVwAdmitsComputableSolution_of_le (Nat.le_succ k), fun hsol =>
    (everyVwAdmitsComputableSolution_def d (k + 1)).mpr <|
      exists_colorReduction_step hk IsVwSolution IsVwSolution.isVwiSolution
        IsVwSolution.normalizeInfVarWord
        (fun hv hmono => isVwSolution_intro
          (isVwiSolution_intro hv.isVwiSolution.isOmegaVarWord hmono) hv.finite_varPosInf)
        (fun hv_s hw_s hv hw hmono =>
          isVwSolution_intro (isVwiSolution_intro (hv_s.comp hw_s).isOmegaVarWord hmono)
            (finite_varPosInf_compInfVarWord hv.finite_varPosInf hw.finite_varPosInf))
        ((everyVwAdmitsComputableSolution_def d 2).mp
          (everyVwAdmitsComputableSolution_of_le hk hsol))
        ((everyVwAdmitsComputableSolution_def d k).mp hsol)⟩

/-- Iterative color-reduction equivalence for $\mathrm{OVW}$ ($k \ge 2$). -/
theorem everyOvwAdmitsComputableSolution_succ_iff (d : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    EveryOvwAdmitsComputableSolution d (k + 1) ↔ EveryOvwAdmitsComputableSolution d k :=
  ⟨everyOvwAdmitsComputableSolution_of_le (Nat.le_succ k), fun hsol =>
    (everyOvwAdmitsComputableSolution_def d (k + 1)).mpr <|
      exists_colorReduction_step hk IsOvwSolution IsOvwSolution.isVwiSolution
        IsOvwSolution.normalizeInfVarWord
        (fun hv hmono => isOvwSolution_intro
          (isVwiSolution_intro hv.isVwiSolution.isOmegaVarWord hmono)
          fun _ _ h₁ h₂ hlt => hv.setLt h₁ h₂ hlt)
        (fun hv_s hw_s hv hw hmono =>
          isOvwSolution_intro (isVwiSolution_intro (hv_s.comp hw_s).isOmegaVarWord hmono)
            fun _ _ _ _ hlt =>
              setLt_varPosInf_compInfVarWord
                (fun i₁ i₂ hi => hv.setLt (hv_s.varOccursInf_all i₁) (hv_s.varOccursInf_all i₂) hi)
                (fun j₁ j₂ hj => hw.setLt (hw_s.varOccursInf_all j₁) (hw_s.varOccursInf_all j₂) hj)
                hlt)
        ((everyOvwAdmitsComputableSolution_def d 2).mp
          (everyOvwAdmitsComputableSolution_of_le hk hsol))
        ((everyOvwAdmitsComputableSolution_def d k).mp hsol)⟩

/-! ### Turing-jump promotion from VW solutions to OVW solutions -/

private def approxLastOcc {d : ℕ} (v : InfVarWord d) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, m => if v (s + 1) = Sum.inr m then s + 1 else approxLastOcc v s m

private theorem computableIn₂_approxLastOcc {d : ℕ} {O : Set (ℕ →. ℕ)} {v : InfVarWord d}
    (hv : ComputableIn O v) : ComputableIn₂ O (approxLastOcc v) := by
  have hstep : ComputableIn₂ O (fun (p : ℕ × ℕ) (q : ℕ × ℕ) =>
      if v (q.1 + 1) = Sum.inr p.2 then q.1 + 1 else q.2) := by
    have hcond : Primrec fun r : VarSym d × ℕ × ℕ × ℕ =>
        if r.1 = Sum.inr r.2.1 then r.2.2.1 + 1 else r.2.2.2 :=
      Primrec.ite
        (Primrec.eq.comp Primrec.fst (Primrec.sumInr.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact hcond.computableIn.comp
      ((hv.comp (ComputableIn.succ.comp (ComputableIn.fst.comp ComputableIn.snd))).pair
        ((ComputableIn.snd.comp ComputableIn.fst).pair
          ((ComputableIn.fst.comp ComputableIn.snd).pair
            (ComputableIn.snd.comp ComputableIn.snd))))
  refine RecursiveIn.of_eq
    (ComputableIn.nat_rec ComputableIn.fst (ComputableIn.const 0) hstep) fun ⟨s, m⟩ => ?_
  congr 1; induction s with
  | zero => rfl
  | succ s ih => simp [approxLastOcc, ih]

private theorem approxLastOcc_eq_max_of_ge {d : ℕ} {v : InfVarWord d} {m M : ℕ}
    (hM : v M = Sum.inr m) (hmax : ∀ t, v t = Sum.inr m → t ≤ M) :
    ∀ s ≥ M, approxLastOcc v s m = M := by
  intro s hs
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs; clear hs
  induction r with
  | zero => cases M <;> simp [approxLastOcc, hM]
  | succ r ih =>
    have hne : v (M + r + 1) ≠ Sum.inr m := fun h => by have := hmax _ h; omega
    rw [← Nat.add_assoc, approxLastOcc, ite_eq_right hne, ih]

/-- **Jump promotion from $\mathrm{VW}$ to $\mathrm{OVW}$.** Given any set $Z \subseteq \mathbb{N}$
and any $Z$-computable $\mathrm{VW}(d, k)$-solution $v_0$ to $c$, the Turing jump $Z'$ computes an
$\mathrm{OVW}(d, k)$-solution $w$ to $c$. -/
theorem exists_ovwSolution_computableIn_jump_of_vwSolution {d k : ℕ}
    (Z : Set ℕ) (c : TreeColoring d k) {v₀ : InfVarWord d}
    (hv₀_comp : ComputableIn {Z.oracle} v₀) (hv₀_vw : IsVwSolution c v₀) :
    ∃ w : InfVarWord d, IsOvwSolution c w ∧ ComputableIn {Z.jump.oracle} w := by
  by_cases hd0 : d = 0
  · subst hd0
    let w : InfVarWord 0 := Sum.inr
    have hw_strict : IsStrictOmegaVarWord 0 w := by
      have hocc : ∀ m, varOccursInf w m := fun m => varOccursInf_iff_exists.mpr ⟨m, rfl⟩
      have hfirst : ∀ m, firstOccInf w m = m := fun m =>
        (firstOccInf_eq_iff (hocc m)).mpr ⟨rfl, fun _ hs h => by cases Sum.inr.inj h; omega⟩
      exact isStrictOmegaVarWord_intro hocc fun m₁ m₂ hlt => by
        rw [hfirst m₁, hfirst m₂]; exact hlt
    have hw_mono : IsMonoInf c w := isMonoInf_intro fun a₁ a₂ => by
      have hnil : ∀ l : List (Fin 0), l = []
        | [] => rfl
        | x :: _ => Fin.elim0 x
      rw [hnil a₁, hnil a₂]
    refine ⟨w, (hw_strict.isOvwSolution_iff_forall_succ).mpr
      ⟨isVwiSolution_intro hw_strict.isOmegaVarWord hw_mono, fun r => setLt_intro ?_⟩,
      Primrec.sumInr.computableIn⟩
    intro x hx y hy
    have hx' : x = r := Sum.inr.inj (mem_varPosInf.mp hx)
    have hy' : y = r + 1 := Sum.inr.inj (mem_varPosInf.mp hy)
    omega
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  let v := normalizeInfVarWord v₀
  have hv_strict : IsStrictOmegaVarWord d v :=
    hv₀_vw.isVwiSolution.isOmegaVarWord.isStrictOmegaVarWord_normalizeInfVarWord
  have hv_vw : IsVwSolution c v := hv₀_vw.normalizeInfVarWord
  have hv_comp : ComputableIn {Z.oracle} v := computableIn_normalizeInfVarWord hv₀_comp
  have hv_compJ : ComputableIn {Z.jump.oracle} v :=
    Nat.RecursiveIn.subst hv_comp fun _ hg =>
      Set.mem_singleton_iff.mp hg ▸ RecursiveIn.iff_nat.mp Z.turingReducible_jump
  let lastOcc : ℕ → ℕ := fun m =>
    ((hv_vw.finite_varPosInf m).toFinset).max'
      ((Set.Finite.toFinset_nonempty _).mpr (varOccursInf_nonempty (hv_strict.varOccursInf_all m)))
  have hlast_mem : ∀ m, v (lastOcc m) = Sum.inr m := fun m =>
    mem_varPosInf.mp ((Set.Finite.mem_toFinset (hv_vw.finite_varPosInf m)).mp
      (Finset.max'_mem ((hv_vw.finite_varPosInf m).toFinset) _))
  have hlast_ge : ∀ m t, v t = Sum.inr m → t ≤ lastOcc m := fun m t ht =>
    Finset.le_max' _ t ((Set.Finite.mem_toFinset _).mpr (mem_varPosInf.mpr ht))
  have hconv : TauCeti.Approximation.Converges (approxLastOcc v) lastOcc :=
    TauCeti.Approximation.converges_iff_eventually.mpr fun m =>
      (Filter.eventually_ge_atTop (lastOcc m)).mono
        (approxLastOcc_eq_max_of_ge (hlast_mem m) (hlast_ge m))
  have hlast_compJ : ComputableIn {Z.jump.oracle} lastOcc :=
    hconv.computableIn_jump (computableIn₂_approxLastOcc hv_comp)
  let sel : ℕ → ℕ := fun r => Nat.rec 0 (fun _ prev => lastOcc prev + 1) r
  have hsel_succ : ∀ r, sel (r + 1) = lastOcc (sel r) + 1 := fun _ => rfl
  have hsel_strict : StrictMono sel :=
    strictMono_nat_of_lt_succ fun r => by
      have := (hv_strict.id_le_firstOccInf (sel r)).trans
        (hlast_ge (sel r) _ (apply_firstOccInf (hv_strict.varOccursInf_all (sel r))))
      rw [hsel_succ]; omega
  have hsel_compJ : ComputableIn {Z.jump.oracle} sel := by
    have hstep : ComputableIn₂ {Z.jump.oracle} (fun (_ : ℕ) (q : ℕ × ℕ) => lastOcc q.2 + 1) :=
      ComputableIn.succ.comp (hlast_compJ.comp (ComputableIn.snd.comp ComputableIn.snd))
    exact ComputableIn.nat_rec ComputableIn.id (ComputableIn.const 0) hstep
  let z0 : Fin d := ⟨0, hd⟩
  let selIdx : ℕ → ℕ := fun m => ((List.range (m + 1)).map sel).idxOf m
  have hselIdx_eq : ∀ m, selIdx m < m + 1 → sel (selIdx m) = m := fun m hr => by
    have hr' : ((List.range (m + 1)).map sel).idxOf m < ((List.range (m + 1)).map sel).length :=
      by simpa using hr
    have h1 : ((List.range (m + 1)).map sel)[selIdx m]'hr' = m := List.getElem_idxOf hr'
    have h2 : ((List.range (m + 1)).map sel)[selIdx m]'hr' = sel (selIdx m) := by simp
    exact h2.symm.trans h1
  let w : InfVarWord d := fun t =>
    match v t with
    | Sum.inl x => Sum.inl x
    | Sum.inr m => if selIdx m < m + 1 then Sum.inr (selIdx m) else Sum.inl z0
  have hw_compJ : ComputableIn {Z.jump.oracle} w := by
    have hm_of_t : ComputableIn {Z.jump.oracle} (fun t => varSymRight (v t)) :=
      primrec_varSymRight.computableIn.comp hv_compJ
    have hlist : ComputableIn {Z.jump.oracle} (fun t : ℕ =>
        (List.range (varSymRight (v t) + 1)).map sel) :=
      (ComputableIn₂.list_range_map (f := fun (_ : Unit) r => sel r)
        (hsel_compJ.comp ComputableIn.snd)).comp
        ((ComputableIn.const ()).pair (ComputableIn.succ.comp hm_of_t))
    have hbuild : Primrec fun p : VarSym d × List ℕ =>
        match p.1 with
        | Sum.inl x => (Sum.inl x : VarSym d)
        | Sum.inr m => if p.2.idxOf m < m + 1 then Sum.inr (p.2.idxOf m) else Sum.inl z0 := by
      have hidx : Primrec fun q : (VarSym d × List ℕ) × ℕ => q.1.2.idxOf q.2 :=
        Primrec.list_idxOf.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
      have hinr : Primrec₂ fun (p : VarSym d × List ℕ) (m : ℕ) =>
          if p.2.idxOf m < m + 1 then (Sum.inr (p.2.idxOf m) : VarSym d) else Sum.inl z0 :=
        (Primrec.ite (Primrec.nat_lt.comp hidx (Primrec.succ.comp Primrec.snd))
          (Primrec.sumInr.comp hidx) (Primrec.const (Sum.inl z0))).to₂
      exact (Primrec.sumCasesOn Primrec.fst (Primrec.sumInl.comp Primrec.snd).to₂ hinr).of_eq
        fun p => by cases p.1 <;> rfl
    refine RecursiveIn.of_eq (hbuild.computableIn.comp (hv_compJ.pair hlist))
      fun t => congrArg Part.some ?_
    cases hvt : v t <;> simp [w, varSymRight, selIdx, hvt]
  have hvarPos_w : ∀ r, varPosInf w r = varPosInf v (sel r) := by
    intro r; ext t; simp only [mem_varPosInf, w]
    cases hvt : v t with
    | inl _ => simp
    | inr m =>
      simp only []; constructor
      · intro hw_eq
        split_ifs at hw_eq with hlt
        simp only [Sum.inr.injEq] at hw_eq; rw [← hw_eq, hselIdx_eq m hlt]
      · intro hm_eq
        simp only [Sum.inr.injEq] at hm_eq; subst hm_eq
        have hr_lt : r < sel r + 1 := Nat.lt_succ_of_le (hsel_strict.id_le r)
        have hl_nodup : ((List.range (sel r + 1)).map sel).Nodup :=
          List.nodup_range.map hsel_strict.injective
        have hidx_eq : selIdx (sel r) = r := by
          have h := hl_nodup.idxOf_getElem r (by simpa using hr_lt)
          simpa [selIdx] using h
        simp [hidx_eq, hr_lt]
  have hw_strict : IsStrictOmegaVarWord d w :=
    isStrictOmegaVarWord_intro
      (fun r => varOccursInf_of_mem
        (hvarPos_w r ▸ firstOccInf_mem (hv_strict.varOccursInf_all (sel r))))
      fun r₁ r₂ hlt => by
        rw [firstOccInf_congr_varPosInf (hvarPos_w r₁),
          firstOccInf_congr_varPosInf (hvarPos_w r₂)]
        exact hv_strict.strictMono_firstOccInf (hsel_strict hlt)
  have hw_eval_eq : ∀ a : List (Fin d), ∃ b : List (Fin d), evalInf w a = evalInf v b := by
    intro a
    let b : List (Fin d) := List.ofFn (fun i : Fin (sel a.length) =>
      if hr : selIdx i.val < i.val + 1 then
        a[selIdx i.val]'(hsel_strict.lt_iff_lt.mp ((hselIdx_eq i.val hr).symm ▸ i.isLt))
      else z0)
    refine ⟨b, ?_⟩
    have hb_len : b.length = sel a.length := List.length_ofFn
    have hfirst_w : firstOccInf w a.length = firstOccInf v (sel a.length) :=
      firstOccInf_congr_varPosInf (hvarPos_w a.length)
    apply List.ext_getElem
    · rw [hw_strict.length_evalInf, hfirst_w, hv_strict.length_evalInf, hb_len]
    · intro t ht₁ ht₂
      cases hvt : v t with
      | inl x =>
        have hwt : w t = Sum.inl x := by simp [w, hvt]
        rw [hw_strict.getElem_evalInf_of_inl a ht₁ hwt,
          hv_strict.getElem_evalInf_of_inl b ht₂ hvt]
      | inr m =>
        have hm_lt : m < sel a.length :=
          hv_strict.lt_of_lt_firstOccInf (by simpa [hv_strict.length_evalInf, hb_len] using ht₂) hvt
        rw [hv_strict.getElem_evalInf_of_inr b ht₂ hvt, List.getElem_ofFn]
        dsimp only []
        by_cases hr : selIdx m < m + 1
        · have hwt : w t = Sum.inr (selIdx m) := by simp [w, hvt, Nat.lt_add_one_iff.mp hr]
          rw [hw_strict.getElem_evalInf_of_inr a ht₁ hwt, dite_eq_left hr]
        · have hwt : w t = Sum.inl z0 := by simp [w, hvt, show m < selIdx m by omega]
          rw [hw_strict.getElem_evalInf_of_inl a ht₁ hwt, dite_eq_right hr]
  have hw_mono : IsMonoInf c w := isMonoInf_intro fun a₁ a₂ => by
    obtain ⟨b₁, hb₁⟩ := hw_eval_eq a₁
    obtain ⟨b₂, hb₂⟩ := hw_eval_eq a₂
    rw [hb₁, hb₂]; exact hv_vw.isVwiSolution.isMonoInf.eq b₁ b₂
  refine ⟨w, (hw_strict.isOvwSolution_iff_forall_succ).mpr
    ⟨isVwiSolution_intro hw_strict.isOmegaVarWord hw_mono, fun r => setLt_intro ?_⟩, hw_compJ⟩
  rw [hvarPos_w r, hvarPos_w (r + 1)]
  intro x hx y hy
  have hx_le : x ≤ lastOcc (sel r) := hlast_ge (sel r) x (mem_varPosInf.mp hx)
  have hy_ge : firstOccInf v (sel (r + 1)) ≤ y := firstOccInf_le (mem_varPosInf.mp hy)
  have hmid : lastOcc (sel r) < firstOccInf v (sel (r + 1)) := by
    have := hv_strict.id_le_firstOccInf (sel (r + 1))
    rw [hsel_succ] at this ⊢; omega
  exact (hx_le.trans_lt hmid).trans_le hy_ge

end Papers.arxiv_2012_13588
