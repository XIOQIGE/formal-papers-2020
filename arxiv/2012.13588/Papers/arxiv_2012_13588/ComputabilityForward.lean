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

public import Papers.arxiv_2012_13588.EnshProperty
public import TauCeti.Computability.Approximation.Jump
public import TauCeti.Computability.TuringDegree
import TauCeti.Computability.Jump.Basic
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.Code
import TauCeti.Computability.SingleOracle.Evaln
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Relative

/-!
# Forward Direction: From $\mathrm{Ensh}_k^d$ Sequences to Unsolvable Colorings

This module formalizes the forward computability-theoretic construction from sequences in
$\mathrm{Ensh}_k^d$ to tree colorings $c : d^{<\omega} \to k$ admitting no $c$-computable
$\mathrm{VWI}(d, k)$-solution, both in relativized form for jump-computable sequences and in
unrelativized form, using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_13588.exists_computableIn_treeColoring_without_computableIn_vwiSolution`:
  if $D'$ computes some $X \in \mathrm{Ensh}_k^d$, there exists a $D$-computable coloring
  $c : d^{<\omega} \to k$ admitting no $D$-computable $\mathrm{VWI}(d, k)$-solution.
* `Papers.arxiv_2012_13588.exists_computableIn_treeColoring_without_vwiSolution`:
  if $D'$ computes some $X \in \mathrm{Ensh}_k^d$, there exists a $D$-computable coloring
  $c : d^{<\omega} \to k$ admitting no $c$-computable $\mathrm{VWI}(d, k)$-solution.
* `Papers.arxiv_2012_13588.exists_treeColoring_without_computable_vwiSolution_of_ensh`:
  if there exists $X \in \mathrm{Ensh}_k^d$, there exists a coloring $c : d^{<\omega} \to k$
  admitting no $c$-computable $\mathrm{VWI}(d, k)$-solution.

## Source correspondence

* Section 3, Theorem 3.4, forward direction
  `(1) => (2)` (`combequiv2.tex`, lines 741–923):
  `exists_computableIn_treeColoring_without_computableIn_vwiSolution`,
  `exists_treeColoring_without_computable_vwiSolution_of_ensh`.
* Section 3, Theorem 3.5, forward inclusion (lines 906–922, 1074–1091):
  `exists_computableIn_treeColoring_without_vwiSolution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13588

open TauCeti.Approximation TauCeti.Oracle.Single

/-! ### Step A: Primitive-recursive canonical witnesses for `EnshFin` -/
private theorem primrec₂_list_idxOf {α : Type*} [Primcodable α] [BEq α] [LawfulBEq α] :
    Primrec₂ (fun (a : α) (l : List α) => l.idxOf a) := by
  classical
  refine Primrec.list_idxOf.of_eq fun a l => ?_
  have hbeq : (instBEqOfDecidableEq : BEq α) = ‹BEq α› := by
    ext x y; exact Bool.eq_iff_iff.mpr ((@beq_iff_eq _ instBEqOfDecidableEq _ x y).trans
      (@beq_iff_eq _ ‹BEq α› _ x y).symm)
  rw [hbeq]
private theorem primrec₂_firstOccFin {d : ℕ} : Primrec₂ (firstOccFin (d := d)) :=
  (primrec₂_list_idxOf.comp (Primrec.sumInr.comp Primrec.snd) Primrec.fst).to₂.of_eq
    fun v m => (firstOccFin_def v m).symm
private theorem foldl_add_eq_sum : ∀ (l : List ℕ) (acc : ℕ), l.foldl (· + ·) acc = acc + l.sum
  | [], acc => by simp
  | x :: xs, acc => by rw [List.foldl_cons, foldl_add_eq_sum xs, List.sum_cons]; omega
private theorem primrec_sectionTotal : Primrec sectionTotal :=
  (Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ => by
    simp [foldl_add_eq_sum, sectionTotal_def]
private theorem primrec₂_sectionOffset : Primrec₂ sectionOffset :=
  ((Primrec.list_foldl (Primrec.list_take.comp Primrec.snd Primrec.fst) (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).to₂).of_eq fun _ _ => by
    simp [foldl_add_eq_sum, sectionOffset_def]
private def allVecs (m : ℕ) : ℕ → List (List (Fin m))
  | 0 => [[]]
  | N + 1 => (allVecs m N).flatMap fun tail => (List.finRange m).map (· :: tail)
private theorem mem_allVecs {m N : ℕ} {v : List (Fin m)} : v ∈ allVecs m N ↔ v.length = N := by
  induction N generalizing v with
  | zero => simp only [allVecs, List.mem_singleton]; exact
      ⟨by rintro rfl; rfl, List.eq_nil_of_length_eq_zero⟩
  | succ N ih =>
    simp only [allVecs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    refine ⟨by rintro ⟨tail, htail, a, rfl⟩; simp [ih.mp htail], fun hv => ?_⟩
    cases v with | nil => simp at hv | cons a tail =>
      exact ⟨tail, ih.mpr (by simpa using hv), a, rfl⟩
private theorem primrec_allVecs (m : ℕ) : Primrec (allVecs m) := by
  have hstep : Primrec₂ fun (_ : ℕ) (acc : List (List (Fin m))) =>
      acc.flatMap fun tail => (List.finRange m).map (· :: tail) :=
    (Primrec.list_flatMap Primrec.snd (Primrec.list_map (Primrec.const (List.finRange m))
      (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂).to₂
  exact (Primrec.nat_rec₁ [[]] hstep).of_eq fun N => by
    induction N with | zero => rfl | succ N ih => simp [allVecs, ← ih]
private def allCanonWords (d n : ℕ) : ℕ → List (FinVarWord d)
  | 0 => [[]]
  | N + 1 => ((allCanonWords d n N).flatMap fun tail =>
      (((List.finRange d).map Sum.inl ++ (List.range n).map Sum.inr : List (VarSym d)).map
        (· :: tail)))
private theorem mem_allCanonWords {d n N : ℕ} {v : FinVarWord d} :
    v ∈ allCanonWords d n N ↔ v.length = N ∧ ∀ m ∈ occurringVarsFin v, m < n := by
  induction N generalizing v with
  | zero => simp only [allCanonWords, List.mem_singleton]; exact
      ⟨by rintro rfl; simp, fun ⟨hlen, _⟩ => List.eq_nil_of_length_eq_zero hlen⟩
  | succ N ih =>
    simp only [allCanonWords, List.mem_flatMap, List.mem_map, List.mem_append,
      List.mem_finRange, List.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨tail, htail, sym, hsym, rfl⟩; obtain ⟨htlen, htvar⟩ := ih.mp htail
      refine ⟨by simp [htlen], fun m hm => ?_⟩
      rw [mem_occurringVarsFin, varOccursFin_iff_mem, List.mem_cons] at hm
      rcases hm with heq | hmem
      · rcases hsym with ⟨_, _, rfl⟩ | ⟨j, hj, rfl⟩
        · simp at heq
        · exact Sum.inr.inj heq ▸ hj
      · exact htvar m (mem_occurringVarsFin.mpr (varOccursFin_iff_mem.mpr hmem))
    · rintro ⟨hlen, hvar⟩; cases v with
      | nil => simp at hlen
      | cons sym tail =>
        refine ⟨tail, ih.mpr ⟨by simpa using hlen, fun m hm => hvar m (by
          rw [mem_occurringVarsFin, varOccursFin_iff_mem] at hm ⊢
          exact List.mem_cons_of_mem _ hm)⟩, sym, ?_, rfl⟩
        cases sym with | inl c => exact Or.inl ⟨c, trivial, rfl⟩ | inr m =>
          exact Or.inr ⟨m, hvar m (mem_occurringVarsFin.mpr
            (varOccursFin_iff_mem.mpr List.mem_cons_self)), rfl⟩
private theorem primrec₂_allCanonWords (d : ℕ) : Primrec₂ (allCanonWords d) := by
  have hsyms : Primrec fun n : ℕ =>
      ((List.finRange d).map Sum.inl ++ (List.range n).map Sum.inr : List (VarSym d)) :=
    Primrec.list_append.comp (Primrec.const ((List.finRange d).map Sum.inl))
      (Primrec.list_map Primrec.list_range (Primrec.sumInr.comp Primrec.snd).to₂)
  have hstep : Primrec₂ fun (n : ℕ) (q : ℕ × List (FinVarWord d)) => q.2.flatMap fun tail =>
      (((List.finRange d).map Sum.inl ++ (List.range n).map Sum.inr : List (VarSym d)).map
        (· :: tail)) :=
    (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
      (Primrec.list_map (hsyms.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂).to₂
  exact (Primrec.nat_rec (Primrec.const [[]]) hstep).of_eq fun n N => by
    induction N with | zero => rfl | succ N ih => simp [allCanonWords, ← ih]
private def tabLookup (d : ℕ) {k : ℕ} (hk : 0 < k) (N : ℕ) (tab : List (Fin k))
    (vec : List (Fin d)) : Fin k := (tab[(allVecs d N).idxOf vec]?).getD ⟨0, hk⟩
private def tabToColoring (d : ℕ) {k : ℕ} (hk : 0 < k) (N : ℕ) (tab : List (Fin k)) :
    CubeColoring d k N := fun x => tabLookup d hk N tab (List.ofFn x)
private theorem primrec_tabLookup (d : ℕ) {k : ℕ} (hk : 0 < k) :
    Primrec fun p : ℕ × List (Fin k) × List (Fin d) => tabLookup d hk p.1 p.2.1 p.2.2 :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd)
    (primrec₂_list_idxOf.comp (Primrec.snd.comp Primrec.snd)
      ((primrec_allVecs d).comp Primrec.fst))) (Primrec.const (⟨0, hk⟩ : Fin k))
private def isHomTab (d : ℕ) {k : ℕ} (hk : 0 < k) (seq : List ℕ) (tab : List (Fin k)) : Prop :=
  ∃ s < seq.length, ∃ v ∈ allCanonWords d ((seq[s]?).getD 0) (sectionTotal seq),
    (∀ m < (seq[s]?).getD 0, firstOccFin v m = sectionOffset seq s + m) ∧
    ∀ vec₁ ∈ allVecs d ((seq[s]?).getD 0), ∀ vec₂ ∈ allVecs d ((seq[s]?).getD 0),
      tabLookup d hk (sectionTotal seq) tab (evalFin v vec₁) =
        tabLookup d hk (sectionTotal seq) tab (evalFin v vec₂)
private instance instDecidableRelIsHomTab (d : ℕ) {k : ℕ} (hk : 0 < k) :
    DecidableRel (isHomTab d hk) := fun _ _ => by unfold isHomTab; infer_instance
private theorem primrecRel_isHomTab (d : ℕ) {k : ℕ} (hk : 0 < k) :
    PrimrecRel (isHomTab d hk) := by
  let S := List ℕ × List (Fin k)
  have hns : Primrec fun q : S × ℕ => (q.1.1[q.2]?).getD 0 := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const 0)
  have htot : Primrec fun q : S × ℕ => sectionTotal q.1.1 :=
    primrec_sectionTotal.comp (Primrec.fst.comp Primrec.fst)
  have hoff : Primrec fun q : S × ℕ => sectionOffset q.1.1 q.2 :=
    primrec₂_sectionOffset.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hwords : Primrec fun q : S × ℕ =>
      allCanonWords d ((q.1.1[q.2]?).getD 0) (sectionTotal q.1.1) :=
    (primrec₂_allCanonWords d).comp hns htot
  have heq_rel : PrimrecRel fun (m : ℕ) (r : FinVarWord d × (S × ℕ)) =>
      firstOccFin r.1 m = sectionOffset r.2.1.1 r.2.2 + m :=
    Primrec.eq.comp (primrec₂_firstOccFin.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (Primrec.nat_add.comp (hoff.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)
  have hfirst_cond : PrimrecPred fun r : FinVarWord d × (S × ℕ) =>
      ∀ m < (r.2.1.1[r.2.2]?).getD 0, firstOccFin r.1 m = sectionOffset r.2.1.1 r.2.2 + m :=
    (heq_rel.forall_mem_list.comp (Primrec.list_range.comp (hns.comp Primrec.snd))
      Primrec.id).of_eq fun _ => by simp
  let pRest : Primrec
      (fun u : List (Fin d) × (List (Fin d) × (FinVarWord d × (S × ℕ))) => u.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hlup1 := (primrec_tabLookup d hk).comp ((htot.comp pRest).pair
    ((Primrec.snd.comp (Primrec.fst.comp pRest)).pair
      (primrec₂_evalFin.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd))))
  have hlup2 := (primrec_tabLookup d hk).comp ((htot.comp pRest).pair
    ((Primrec.snd.comp (Primrec.fst.comp pRest)).pair
      (primrec₂_evalFin.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)))
  have hvec2 := ((Primrec.eq.comp hlup1 hlup2).primrecRel.forall_mem_list.comp
    ((primrec_allVecs d).comp (hns.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.fst.pair Primrec.snd)).primrecRel
  have hmono_cond : PrimrecPred fun r : FinVarWord d × (S × ℕ) =>
      ∀ vec₁ ∈ allVecs d ((r.2.1.1[r.2.2]?).getD 0),
        ∀ vec₂ ∈ allVecs d ((r.2.1.1[r.2.2]?).getD 0),
          tabLookup d hk (sectionTotal r.2.1.1) r.2.1.2 (evalFin r.1 vec₁) =
            tabLookup d hk (sectionTotal r.2.1.1) r.2.1.2 (evalFin r.1 vec₂) :=
    hvec2.forall_mem_list.comp ((primrec_allVecs d).comp (hns.comp Primrec.snd))
      (Primrec.fst.pair Primrec.snd)
  have hv_rel := (hfirst_cond.and hmono_cond).primrecRel
  have hs_rel := (hv_rel.exists_mem_list.comp (hwords.comp (Primrec.snd.pair Primrec.fst))
    (Primrec.snd.pair Primrec.fst)).primrecRel
  exact (hs_rel.exists_mem_list.comp
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) Primrec.id).of_eq
    fun _ => by simp [isHomTab]
private theorem ofFn_evalFinToCube_eq_evalFin {d n N : ℕ} (hd : 0 < d) {v : FinVarWord d}
    (hvlen : v.length = N) (hN : IsNVarWord d n v) (a : Fin n → Fin d) :
    List.ofFn (evalFinToCube (N := N) hd v a) = evalFin v (List.ofFn a) := by
  apply List.ext_getElem (by rw [List.length_ofFn, hN.length_evalFin (by simp), hvlen])
  intro i hi₁ _
  rw [List.getElem_ofFn, evalFinToCube_eq_getElem hd hvlen hN a ⟨i, by simpa using hi₁⟩]
private theorem canonSectionWord_props {d : ℕ} {seq : List ℕ} {s : ℕ} (hs : s < seq.length)
    {v : FinVarWord d} (hvlen : v.length = sectionTotal seq)
    (hvsub : ∀ m ∈ occurringVarsFin v, m < seq[s])
    (hfirst_m : ∀ m < seq[s], firstOccFin v m = sectionOffset seq s + m) :
    occurringVarsFin v = Finset.range seq[s] ∧ IsVarOrderedFin v ∧
      firstOccSetFin v = sectionInterval seq s ∧ IsNVarWord d seq[s] v := by
  have hv_occ : ∀ m < seq[s], varOccursFin v m := fun m hm => by
    rw [← firstOccFin_lt_length_iff, hvlen, hfirst_m m hm]
    exact (Nat.add_lt_add_left hm _).trans_le
      ((sectionOffset_succ_of_lt seq hs).symm ▸ sectionOffset_le_sectionTotal seq (s + 1))
  have hvrange : occurringVarsFin v = Finset.range seq[s] := by
    ext m; rw [mem_occurringVarsFin, Finset.mem_range]
    exact ⟨fun hm => hvsub m (mem_occurringVarsFin.mpr hm), hv_occ m⟩
  have hvord : IsVarOrderedFin v := isVarOrderedFin_intro fun m₁ m₂ h₁ h₂ hlt => by
    rw [hfirst_m m₁ (Finset.mem_range.mp (hvrange ▸ mem_occurringVarsFin.mpr h₁)),
      hfirst_m m₂ (Finset.mem_range.mp (hvrange ▸ mem_occurringVarsFin.mpr h₂))]; omega
  refine ⟨hvrange, hvord, ?_, isNVarWord_intro (by rw [hvrange, Finset.card_range]) hvord⟩
  ext t; rw [mem_firstOccSetFin, mem_sectionInterval, sectionOffset_succ_of_lt seq hs]
  refine ⟨?_, fun ⟨h1, h2⟩ => ⟨t - sectionOffset seq s, hv_occ _ (by omega),
    by rw [hfirst_m _ (by omega)]; omega⟩⟩
  rintro ⟨m, hm, rfl⟩; have hm_lt := Finset.mem_range.mp (hvrange ▸ mem_occurringVarsFin.mpr hm)
  rw [hfirst_m m hm_lt]; exact ⟨Nat.le_add_right _ _, by omega⟩
private theorem isSectionallyHomogeneous_tabToColoring_iff {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (seq : List ℕ) (tab : List (Fin k)) :
    IsSectionallyHomogeneous seq (tabToColoring d hk (sectionTotal seq) tab) ↔
      isHomTab d hk seq tab := by
  rw [isSectionallyHomogeneous_iff_canon hd, isSectionallyHomogeneousCanon_def]; refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, v, hvlen, hvrange, hvord, hfirst, hmono⟩
    have hget : (seq[s]?).getD 0 = seq[s] := by simp [List.getElem?_eq_getElem hs]
    refine ⟨s, hs, v, ?_, fun m hm => firstOccFin_eq_sectionOffset_add hs hvrange hvord hfirst
      (hget ▸ hm), fun vec₁ hvec₁ vec₂ hvec₂ => ?_⟩
    · rw [hget, mem_allCanonWords]; exact ⟨hvlen, fun m hm => Finset.mem_range.mp (hvrange ▸ hm)⟩
    · rw [hget, mem_allVecs] at hvec₁ hvec₂
      let a : Fin seq[s] → Fin d := fun i => vec₁[i.val]'(by rw [hvec₁]; exact i.isLt)
      let b : Fin seq[s] → Fin d := fun i => vec₂[i.val]'(by rw [hvec₂]; exact i.isLt)
      have ha : List.ofFn a = vec₁ := List.ext_getElem (by simp [hvec₁]) fun _ _ _ => by simp [a]
      have hb : List.ofFn b = vec₂ := List.ext_getElem (by simp [hvec₂]) fun _ _ _ => by simp [b]
      have hN := isNVarWord_intro (d := d) (by rw [hvrange, Finset.card_range]) hvord
      simpa [tabToColoring, ofFn_evalFinToCube_eq_evalFin hd hvlen hN, ha, hb] using hmono a b
  · rintro ⟨s, hs, v, hvmem, hfirst_m, hmono_vec⟩
    have hget : (seq[s]?).getD 0 = seq[s] := by simp [List.getElem?_eq_getElem hs]
    rw [hget, mem_allCanonWords] at hvmem; rw [hget] at hfirst_m hmono_vec
    obtain ⟨hvlen, hvsub⟩ := hvmem
    obtain ⟨hvrange, hvord, hfirst, hN⟩ := canonSectionWord_props hs hvlen hvsub hfirst_m
    refine ⟨s, hs, v, hvlen, hvrange, hvord, hfirst, fun a b => ?_⟩
    simp only [tabToColoring, ofFn_evalFinToCube_eq_evalFin hd hvlen hN]
    exact hmono_vec _ (mem_allVecs.mpr List.length_ofFn) _ (mem_allVecs.mpr List.length_ofFn)
private theorem exists_tab_tabToColoring_eq {d k N : ℕ} (hd : 0 < d) (hk : 0 < k)
    (f : CubeColoring d k N) :
    ∃ tab ∈ allVecs k (allVecs d N).length, tabToColoring d hk N tab = f := by
  let tab : List (Fin k) := (allVecs d N).map fun vec => f fun i => (vec[i.val]?).getD ⟨0, hd⟩
  refine ⟨tab, mem_allVecs.mpr (by simp [tab]), funext fun x => ?_⟩
  have hidx_lt := List.idxOf_lt_length_of_mem (mem_allVecs.mpr (List.length_ofFn (f := x)))
  have htab_lt : (allVecs d N).idxOf (List.ofFn x) < tab.length := by simpa [tab] using hidx_lt
  simp only [tabToColoring, tabLookup, List.getElem?_eq_getElem htab_lt, Option.getD_some, tab,
    List.getElem_map, List.getElem_idxOf hidx_lt]
  congr 1; funext i; simp
private def findWitnessTabOpt (d : ℕ) {k : ℕ} (hk : 0 < k) (seq : List ℕ) :
    Option (List (Fin k)) :=
  (allVecs k (allVecs d (sectionTotal seq)).length).find? fun tab =>
    decide (¬ isHomTab d hk seq tab)
private theorem primrec_findWitnessTabOpt (d : ℕ) {k : ℕ} (hk : 0 < k) :
    Primrec (findWitnessTabOpt d hk) :=
  (Primrec.list_find? ((primrec_allVecs k).comp
      (Primrec.list_length.comp ((primrec_allVecs d).comp primrec_sectionTotal)))
    (primrecRel_isHomTab d hk).not.decide).of_eq fun _ => rfl
private theorem findWitnessTabOpt_isSome_iff_enshFin {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (seq : List ℕ) : (findWitnessTabOpt d hk seq).isSome = true ↔ EnshFin d k seq := by
  rw [enshFin_def]; refine ⟨fun hsome => ?_, ?_⟩
  · obtain ⟨tab, hfind⟩ := Option.isSome_iff_exists.mp hsome; rw [findWitnessTabOpt] at hfind
    exact ⟨tabToColoring d hk (sectionTotal seq) tab,
      mt (isSectionallyHomogeneous_tabToColoring_iff hd hk seq tab).mp
        (of_decide_eq_true (List.find?_eq_some_iff_append.mp hfind).1)⟩
  · rintro ⟨f, hf⟩; obtain ⟨tab, hmem, rfl⟩ := exists_tab_tabToColoring_eq hd hk f
    have hnot := mt (isSectionallyHomogeneous_tabToColoring_iff hd hk seq tab).mpr hf
    by_contra hfalse
    rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
      findWitnessTabOpt, List.find?_eq_none] at hfalse
    exact absurd (decide_eq_true hnot) (hfalse tab hmem)
private def canonicalWitness (d : ℕ) {k : ℕ} (hk : 0 < k) (seq : List ℕ) :
    CubeColoring d k (sectionTotal seq) :=
  tabToColoring d hk (sectionTotal seq) ((findWitnessTabOpt d hk seq).getD [])
private theorem not_isSectionallyHomogeneous_canonicalWitness {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {seq : List ℕ} (hensh : EnshFin d k seq) :
    ¬ IsSectionallyHomogeneous seq (canonicalWitness d hk seq) := by
  obtain ⟨tab, hfind⟩ :=
    Option.isSome_iff_exists.mp ((findWitnessTabOpt_isSome_iff_enshFin hd hk seq).mpr hensh)
  have hfind' := hfind; rw [findWitnessTabOpt] at hfind'
  simp only [canonicalWitness, hfind, Option.getD_some]
  exact mt (isSectionallyHomogeneous_tabToColoring_iff hd hk seq tab).mp
    (of_decide_eq_true (List.find?_eq_some_iff_append.mp hfind').1)
private def canonicalWitnessOnVec (d : ℕ) {k : ℕ} (hk : 0 < k) (seq : List ℕ)
    (vec : List (Fin d)) : Fin k :=
  tabLookup d hk (sectionTotal seq) ((findWitnessTabOpt d hk seq).getD []) vec
private theorem canonicalWitnessOnVec_ofFn (d : ℕ) {k : ℕ} (hk : 0 < k) (seq : List ℕ)
    (x : Fin (sectionTotal seq) → Fin d) :
    canonicalWitnessOnVec d hk seq (List.ofFn x) = canonicalWitness d hk seq x := rfl
private theorem primrec₂_canonicalWitnessOnVec (d : ℕ) {k : ℕ} (hk : 0 < k) :
    Primrec₂ (canonicalWitnessOnVec d hk) :=
  ((primrec_tabLookup d hk).comp ((primrec_sectionTotal.comp Primrec.fst).pair
    ((Primrec.option_getD.comp ((primrec_findWitnessTabOpt d hk).comp Primrec.fst)
      (Primrec.const [])).pair Primrec.snd))).to₂

/-! ### Step B: Monotone stagewise enumeration of oracle-computable variable words -/
private def takeSomePrefix {α : Type*} : List (Option α) → List α
  | [] | none :: _ => []
  | some a :: xs => a :: takeSomePrefix xs
private theorem takeSomePrefix_eq_takeWhile {α : Type*} :
    ∀ l : List (Option α), takeSomePrefix l = (l.takeWhile Option.isSome).filterMap id
  | [] | none :: _ => rfl
  | some a :: xs => by simp [takeSomePrefix, takeSomePrefix_eq_takeWhile xs]
private theorem primrec_takeSomePrefix {α : Type*} [Primcodable α] :
    Primrec (takeSomePrefix (α := α)) :=
  (Primrec.listFilterMap (Primrec.list_takeWhile Primrec.option_isSome) Primrec.snd.to₂).of_eq
    fun l => (takeSomePrefix_eq_takeWhile l).symm
private theorem length_takeSomePrefix_le {α : Type*} :
    ∀ l : List (Option α), (takeSomePrefix l).length ≤ l.length
  | [] => le_rfl | none :: _ => Nat.zero_le _
  | some _ :: xs => Nat.succ_le_succ (length_takeSomePrefix_le xs)
private theorem getElem_of_lt_length_takeSomePrefix {α : Type*} :
    ∀ (l : List (Option α)) {i : ℕ} (hi : i < (takeSomePrefix l).length),
      l[i]'(hi.trans_le (length_takeSomePrefix_le l)) = some ((takeSomePrefix l)[i]'hi)
  | [], _, hi | none :: _, _, hi => by simp [takeSomePrefix] at hi
  | some _ :: _, 0, _ => rfl
  | some _ :: xs, i + 1, hi =>
    getElem_of_lt_length_takeSomePrefix xs (Nat.lt_of_succ_lt_succ hi)
private theorem le_length_takeSomePrefix_of_forall_lt {α : Type*} :
    ∀ (l : List (Option α)) {k : ℕ} (hk : k ≤ l.length),
      (∀ i (hi : i < k), (l[i]'(hi.trans_le hk)).isSome = true) → k ≤ (takeSomePrefix l).length
  | _, 0, _, _ => Nat.zero_le _
  | [], k + 1, hk, _ => by simp at hk
  | none :: _, k + 1, _, hall => by have := hall 0 (Nat.zero_lt_succ k); simp at this
  | some _ :: xs, k + 1, hk, hall => Nat.succ_le_succ <|
    le_length_takeSomePrefix_of_forall_lt xs (Nat.le_of_succ_le_succ hk)
      fun i hi => hall (i + 1) (Nat.succ_lt_succ hi)
private theorem takeSomePrefix_prefix {α : Type*} {l₁ l₂ : List (Option α)}
    (hlen : l₁.length ≤ l₂.length)
    (hext : ∀ i (hi : i < l₁.length) (a : α),
      l₁[i]'hi = some a → l₂[i]'(hi.trans_le hlen) = some a) :
    takeSomePrefix l₁ <+: takeSomePrefix l₂ := by
  have hle : (takeSomePrefix l₁).length ≤ (takeSomePrefix l₂).length :=
    le_length_takeSomePrefix_of_forall_lt l₂ ((length_takeSomePrefix_le l₁).trans hlen)
      fun i hi => by simp [hext i (hi.trans_le (length_takeSomePrefix_le l₁)) _
        (getElem_of_lt_length_takeSomePrefix l₁ hi)]
  rw [List.prefix_iff_eq_take]; apply List.ext_getElem (by rw [List.length_take_of_le hle])
  intro i hi₁ _; rw [List.getElem_take]
  exact Option.some.inj ((hext i (hi₁.trans_le (length_takeSomePrefix_le l₁)) _
    (getElem_of_lt_length_takeSomePrefix l₁ hi₁)).symm.trans
    (getElem_of_lt_length_takeSomePrefix l₂ (hi₁.trans_le hle)))
private noncomputable def stageSym (d : ℕ) (D : Set ℕ) (t w x : ℕ) : Option (VarSym d) :=
  (Code.evaln (Code.setAnswers D) t (Denumerable.ofNat Code w) x).bind fun h =>
    Encodable.decode (α := VarSym d) h.output
private noncomputable def stageWord (d : ℕ) (D : Set ℕ) (t w : ℕ) : FinVarWord d :=
  takeSomePrefix ((List.range (t - 1)).map (stageSym d D t w))
private theorem length_stageWord_lt (d : ℕ) (D : Set ℕ) {t : ℕ} (ht : 0 < t) (w : ℕ) :
    (stageWord d D t w).length < t := by
  have hle := length_takeSomePrefix_le ((List.range (t - 1)).map (stageSym d D t w))
  simp only [List.length_map, List.length_range] at hle; unfold stageWord; omega
private theorem stageWord_prefix_of_le (d : ℕ) (D : Set ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (w : ℕ) :
    stageWord d D t₁ w <+: stageWord d D t₂ w := by
  refine takeSomePrefix_prefix (by simp; omega) fun i hi sym hsym => ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, stageSym, Option.bind_eq_some_iff] at hsym ⊢
  obtain ⟨h, heval, hdec⟩ := hsym; exact ⟨h, Code.evaln_mono ht heval, hdec⟩
private theorem computableIn₂_stageWord (d : ℕ) (D : Set ℕ) :
    ComputableIn₂ {D.oracle} (stageWord d D) := by
  have hσ : ComputableIn₂ {D.oracle} (fun (_ : ℕ) (z : ℕ) => D.indicator 1 z) :=
    D.computableIn_indicator.comp ComputableIn.snd
  have htuple : Primrec fun q : (ℕ × ℕ) × ℕ => (0, q.1.1, Denumerable.ofNat Code q.1.2, q.2) :=
    (Primrec.const 0).pair ((Primrec.fst.comp Primrec.fst).pair
      (((Primrec.ofNat Code).comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
  have hdec : Primrec fun o : Option Code.Halt =>
      o.bind fun h => Encodable.decode (α := VarSym d) h.output :=
    Primrec.option_bind₁ (Primrec.decode.comp Code.Halt.primrec_output)
  have hsym : ComputableIn₂ {D.oracle} (fun (p : ℕ × ℕ) (x : ℕ) => stageSym d D p.1 p.2 x) :=
    RecursiveIn.of_eq (hdec.computableIn.comp ((Code.computableIn_evaln hσ).comp
      htuple.computableIn)) fun ⟨⟨t, w⟩, x⟩ => congrArg Part.some <| by
        have hset : (fun z => some (D.indicator 1 z)) = Code.setAnswers D :=
          funext fun z => (Code.setAnswers_apply D z).symm
        simp [stageSym, hset]
  exact primrec_takeSomePrefix.computableIn.comp
    ((ComputableIn₂.list_range_map hsym).comp (ComputableIn.id.pair
      (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).computableIn))
private theorem exists_code_stageWord_of_computableIn {d : ℕ} {D : Set ℕ} {ψ : InfVarWord d}
    (hψ : ComputableIn {D.oracle} ψ) :
    ∃ w : ℕ, (∀ t, stageWord d D t w = (List.range (stageWord d D t w).length).map ψ) ∧
      (∀ L, ∃ t, L ≤ (stageWord d D t w).length) := by
  obtain ⟨c₀, hc₀⟩ := Code.exists_code_of_recursiveIn
    (RecursiveIn.iff_nat.mp (Primrec.encode.computableIn.comp hψ))
  let w : ℕ := Encodable.encode c₀
  have hofNat : Denumerable.ofNat Code w = c₀ := Denumerable.ofNat_encode c₀
  refine ⟨w, fun t => List.ext_getElem (by simp) fun i hi _ => ?_, fun L => ?_⟩
  · have hsym := getElem_of_lt_length_takeSomePrefix
      ((List.range (t - 1)).map (stageSym d D t w)) hi
    simp only [List.getElem_map, List.getElem_range] at hsym ⊢
    simp only [stageSym, hofNat, Option.bind_eq_some_iff] at hsym
    obtain ⟨h, heval, hdec⟩ := hsym
    have hsound : h.output ∈ Code.eval D.oracle c₀ i := Code.evaln_sound heval fun z _ y hy => by
      rw [Code.setAnswers_apply, Option.some.injEq] at hy
      rw [D.oracle_apply, ← hy]; exact Part.mem_some _
    rw [hc₀, Part.mem_some_iff] at hsound
    rw [hsound, Encodable.encodek] at hdec; exact (Option.some.inj hdec).symm
  · induction L with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ L ih =>
      obtain ⟨t₀, ht₀⟩ := ih
      obtain ⟨kL, dL, hevalL, houtL⟩ := Code.exists_evaln_eq_some_of_mem_eval
        (σ := Code.setAnswers D) (fun z y hy => by
          rw [D.oracle_apply, Part.mem_some_iff] at hy; rw [Code.setAnswers_apply, hy])
        (by rw [hc₀]; exact Part.mem_some _ : Encodable.encode (ψ L) ∈ Code.eval D.oracle c₀ L)
      let t := max (max t₀ kL) (L + 2)
      refine ⟨t, le_length_takeSomePrefix_of_forall_lt _ (by simp; omega) fun i hi => ?_⟩
      simp only [List.getElem_map, List.getElem_range]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · have hsym₀ := getElem_of_lt_length_takeSomePrefix
          ((List.range (t₀ - 1)).map (stageSym d D t₀ w)) (hlt.trans_le ht₀)
        simp only [List.getElem_map, List.getElem_range, stageSym,
          Option.bind_eq_some_iff] at hsym₀
        obtain ⟨h, heval₀, hdec₀⟩ := hsym₀
        have heval_t : Code.evaln (Code.setAnswers D) t (Denumerable.ofNat Code w) i = some h :=
          Code.evaln_mono (le_trans (le_max_left t₀ kL) (le_max_left _ (L + 2))) heval₀
        simp only [stageSym, heval_t, Option.bind_some, hdec₀, Option.isSome_some]
      · have heval_t : Code.evaln (Code.setAnswers D) t (Denumerable.ofNat Code w) i = some dL :=
          hofNat.symm ▸ Code.evaln_mono (le_trans (le_max_right t₀ kL) (le_max_left _ _)) hevalL
        simp only [stageSym, heval_t, Option.bind_some, houtL, Encodable.encodek,
          Option.isSome_some]

/-! ### Step C: Stagewise greedy section selection and oracle-computable coloring -/

private def varsAfter {d : ℕ} (prevLen : ℕ) (p : FinVarWord d) : Finset ℕ :=
  (occurringVarsFin p).filter fun m => prevLen ≤ firstOccFin p m
private def firstOccAfter {d : ℕ} (prevLen : ℕ) (p : FinVarWord d) : Finset ℕ :=
  (varsAfter prevLen p).image (firstOccFin p)
private theorem card_firstOccAfter {d : ℕ} (prevLen : ℕ) (p : FinVarWord d) :
    (firstOccAfter prevLen p).card = (varsAfter prevLen p).card :=
  Finset.card_image_of_injOn fun _ hm₁ _ hm₂ h => firstOccFin_injOn p
    (mem_occurringVarsFin.mp (Finset.mem_of_mem_filter _ hm₁))
    (mem_occurringVarsFin.mp (Finset.mem_of_mem_filter _ hm₂)) h
private theorem mem_firstOccAfter_bounds {d : ℕ} {prevLen x : ℕ} {p : FinVarWord d}
    (hx : x ∈ firstOccAfter prevLen p) : prevLen ≤ x ∧ x < p.length := by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨hocc, hge⟩ := Finset.mem_filter.mp hm
  exact ⟨hge, firstOccFin_lt_length (mem_occurringVarsFin.mp hocc)⟩
private theorem firstOccFin_take_eq {d : ℕ} {u : FinVarWord d} {L m : ℕ}
    (hL : L ≤ u.length) (hocc : varOccursFin (u.take L) m) :
    firstOccFin (u.take L) m = firstOccFin u m := by
  obtain ⟨i, hi, hui⟩ := varOccursFin_exists hocc
  rw [List.length_take_of_le hL] at hi; rw [List.getElem_take] at hui
  have hmem_u : varOccursFin u m := varOccursFin_intro (hi.trans_le hL) hui
  have hfu_lt : firstOccFin u m < L :=
    (firstOccFin_le_of_mem_varPosFin (varPosFin_intro (hi.trans_le hL) hui)).trans_lt hi
  refine le_antisymm (firstOccFin_le_of_mem_varPosFin (varPosFin_intro
    (by rwa [List.length_take_of_le hL])
    (by rw [List.getElem_take]; exact getElem_firstOccFin hmem_u))) ?_
  have hf := firstOccFin_mem_varPosFin hocc
  have hflt : firstOccFin (u.take L) m < L := by
    have := varPosFin_lt_length hf; rwa [List.length_take_of_le hL] at this
  have hfget := varPosFin_getElem hf; rw [List.getElem_take] at hfget
  exact firstOccFin_le_of_mem_varPosFin (varPosFin_intro (hflt.trans_le hL) hfget)
private theorem mem_varsAfter_take_iff {d : ℕ} {prevLen L m : ℕ} {u : FinVarWord d}
    (hL : L ≤ u.length) : m ∈ varsAfter prevLen (u.take L) ↔
      varOccursFin u m ∧ prevLen ≤ firstOccFin u m ∧ firstOccFin u m < L := by
  simp only [varsAfter, Finset.mem_filter, mem_occurringVarsFin]; refine ⟨?_, ?_⟩
  · rintro ⟨hocc, hge⟩; have heq := firstOccFin_take_eq hL hocc
    have hlt := firstOccFin_lt_length hocc; rw [List.length_take_of_le hL] at hlt
    obtain ⟨i, hi, hui⟩ := varOccursFin_exists hocc
    rw [List.length_take_of_le hL] at hi; rw [List.getElem_take] at hui
    exact ⟨varOccursFin_intro (hi.trans_le hL) hui, heq ▸ hge, heq ▸ hlt⟩
  · rintro ⟨hocc_u, hge, hlt⟩
    have hocc_t : varOccursFin (u.take L) m := varOccursFin_intro
      (by rw [List.length_take_of_le hL]; exact hlt)
      (by rw [List.getElem_take]; exact getElem_firstOccFin hocc_u)
    exact ⟨hocc_t, (firstOccFin_take_eq hL hocc_t).symm ▸ hge⟩
private theorem card_varsAfter_take_eq_zero_of_le {d : ℕ} {prevLen L : ℕ} {u : FinVarWord d}
    (hL : L ≤ u.length) (hle : L ≤ prevLen) : (varsAfter prevLen (u.take L)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro m hm; obtain ⟨_, hge, hlt⟩ := (mem_varsAfter_take_iff hL).mp hm; omega
private theorem card_varsAfter_take_succ_le {d : ℕ} {prevLen L : ℕ} {u : FinVarWord d}
    (hL : L + 1 ≤ u.length) :
    (varsAfter prevLen (u.take (L + 1))).card ≤ (varsAfter prevLen (u.take L)).card + 1 := by
  rw [← card_firstOccAfter, ← card_firstOccAfter]
  refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_insert_le L _)
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx; have hmem := (mem_varsAfter_take_iff hL).mp hm
  rw [firstOccFin_take_eq hL (mem_occurringVarsFin.mp (Finset.mem_of_mem_filter _ hm)),
    Finset.mem_insert]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hmem.2.2 with hlt | heq
  · have hm' : m ∈ varsAfter prevLen (u.take L) :=
      (mem_varsAfter_take_iff (Nat.le_of_succ_le hL)).mpr ⟨hmem.1, hmem.2.1, hlt⟩
    exact Or.inr <| Finset.mem_image.mpr ⟨m, hm', firstOccFin_take_eq (Nat.le_of_succ_le hL)
      (mem_occurringVarsFin.mp (Finset.mem_of_mem_filter _ hm'))⟩
  · exact Or.inl heq
private theorem card_varsAfter_eq_length_filter {d : ℕ} (prevLen : ℕ) (p : FinVarWord d) :
    (varsAfter prevLen p).card =
      ((sortedVarsFin p).filter fun m => decide (prevLen ≤ firstOccFin p m)).length := by
  have hset : ((sortedVarsFin p).filter fun m => decide (prevLen ≤ firstOccFin p m)).toFinset =
      varsAfter prevLen p := by ext m; simp [varsAfter]
  rw [← hset, List.toFinset_card_of_nodup ((sortedVarsFin_nodup p).filter _)]
private theorem primrec₂_card_varsAfter {d : ℕ} :
    Primrec₂ fun (prevLen : ℕ) (p : FinVarWord d) => (varsAfter prevLen p).card := by
  have hrel : PrimrecRel fun (m : ℕ) (q : ℕ × FinVarWord d) => q.1 ≤ firstOccFin q.2 m :=
    Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
      (primrec₂_firstOccFin.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  exact (Primrec.list_length.comp (hrel.listFilter.comp (primrec_sortedVarsFin.comp Primrec.snd)
    (Primrec.fst.pair Primrec.snd))).to₂.of_eq fun prevLen p =>
      (card_varsAfter_eq_length_filter prevLen p).symm
private theorem find?_range_eq_some_iff {N L : ℕ} {p : ℕ → Bool} :
    (List.range N).find? p = some L ↔ L < N ∧ p L = true ∧ ∀ j < L, p j = false := by
  induction N generalizing L with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.find?_append]; cases hfind : (List.range N).find? p with
    | some k =>
      obtain ⟨hkN, hpk, hmin⟩ := ih.mp hfind; simp only [Option.or, Option.some.injEq]
      exact ⟨by rintro rfl; exact ⟨by omega, hpk, hmin⟩, fun ⟨_, hpL, hminL⟩ => by
        rcases lt_trichotomy k L with hlt | rfl | hgt
        · rw [hminL k hlt] at hpk; cases hpk
        · rfl
        · rw [hmin L hgt] at hpL; cases hpL⟩
    | none =>
      have hnone : ∀ j < N, p j = false := fun j hj =>
        Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfind j (List.mem_range.mpr hj))
      simp only [Option.or, List.find?_singleton]; cases hpN : p N
      · simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨hLN, hpL, _⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hLN with hlt | rfl
        · rw [hnone L hlt] at hpL; cases hpL
        · rw [hpN] at hpL; cases hpL
      · simp only [↓reduceIte, Option.some.injEq]
        exact ⟨by rintro rfl; exact ⟨Nat.lt_succ_self N, hpN, hnone⟩, fun ⟨hLN, hpL, _⟩ => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hLN with hlt | rfl
          · rw [hnone L hlt] at hpL; cases hpL
          · rfl⟩
private def firstValidPrefix {d : ℕ} (prevLen target : ℕ) (u : FinVarWord d) :
    Option (FinVarWord d) :=
  ((List.range (u.length + 1)).find? fun L =>
    decide (target ≤ (varsAfter prevLen (u.take L)).card)).map fun L => u.take L
private theorem primrec_firstValidPrefix {d : ℕ} :
    Primrec fun q : ℕ × ℕ × FinVarWord d => firstValidPrefix q.1 q.2.1 q.2.2 := by
  have hpred : Primrec₂ fun (q : ℕ × ℕ × FinVarWord d) (L : ℕ) =>
      decide (q.2.1 ≤ (varsAfter q.1 (q.2.2.take L)).card) :=
    (Primrec.nat_le.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (primrec₂_card_varsAfter.comp (Primrec.fst.comp Primrec.fst) (Primrec.list_take.comp
        Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).primrecRel.decide
  exact (Primrec.option_map (Primrec.list_find? (Primrec.list_range.comp
    (Primrec.succ.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))) hpred)
    (Primrec.list_take.comp Primrec.snd
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂).of_eq fun _ => rfl
private theorem firstValidPrefix_spec {d : ℕ} {prevLen target : ℕ} (htarget : 0 < target)
    {u p : FinVarWord d} (hfp : firstValidPrefix prevLen target u = some p) :
    p <+: u ∧ prevLen < p.length ∧ p.length ≤ u.length ∧
      (varsAfter prevLen p).card = target ∧ (firstOccAfter prevLen p).card = target := by
  simp only [firstValidPrefix, Option.map_eq_some_iff] at hfp; obtain ⟨L, hfind, rfl⟩ := hfp
  obtain ⟨hLu, hge_dec, hmin⟩ := find?_range_eq_some_iff.mp hfind
  have hLu_le : L ≤ u.length := Nat.lt_succ_iff.mp hLu
  have hge : target ≤ (varsAfter prevLen (u.take L)).card := of_decide_eq_true hge_dec
  have hprev_lt : prevLen < L := by
    by_contra! hle; have := card_varsAfter_take_eq_zero_of_le hLu_le hle; omega
  have hpred_lt : (varsAfter prevLen (u.take (L - 1))).card < target :=
    not_le.mp (of_decide_eq_false (hmin (L - 1) (by omega)))
  have hstep : (varsAfter prevLen (u.take L)).card ≤
      (varsAfter prevLen (u.take (L - 1))).card + 1 := by
    rw [show L = (L - 1) + 1 by omega]; exact card_varsAfter_take_succ_le (by omega)
  have hcard : (varsAfter prevLen (u.take L)).card = target := by omega
  have hlen : (u.take L).length = L := List.length_take_of_le hLu_le
  exact ⟨List.take_prefix L u, hlen.symm ▸ hprev_lt, hlen.symm ▸ hLu_le, hcard,
    (card_firstOccAfter prevLen (u.take L)).trans hcard⟩
private theorem firstValidPrefix_of_prefix {d : ℕ} {prevLen target : ℕ}
    {u₁ u₂ p : FinVarWord d} (hpref : u₁ <+: u₂)
    (hfp : firstValidPrefix prevLen target u₁ = some p) :
    firstValidPrefix prevLen target u₂ = some p := by
  obtain ⟨sfx, rfl⟩ := hpref; simp only [firstValidPrefix, Option.map_eq_some_iff] at hfp ⊢
  obtain ⟨L, hfind₁, rfl⟩ := hfp; obtain ⟨hLu₁, hge₁, hmin₁⟩ := find?_range_eq_some_iff.mp hfind₁
  have hL_le : L ≤ u₁.length := Nat.lt_succ_iff.mp hLu₁
  exact ⟨L, find?_range_eq_some_iff.mpr ⟨by simp; omega,
    by rwa [List.take_append_of_le_length hL_le], fun j hj => by
      rw [List.take_append_of_le_length (hj.le.trans hL_le)]; exact hmin₁ j hj⟩,
    List.take_append_of_le_length hL_le⟩
private theorem firstValidPrefix_isSome_of_le_card {d : ℕ} {prevLen target : ℕ}
    {u : FinVarWord d} (hle : target ≤ (varsAfter prevLen u).card) :
    (firstValidPrefix prevLen target u).isSome = true := by
  rw [firstValidPrefix, Option.isSome_map]; by_contra hfalse
  rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
    List.find?_eq_none] at hfalse
  have h := hfalse u.length (List.mem_range.mpr (Nat.lt_succ_self _))
  rw [List.take_length] at h; exact h (decide_eq_true hle)
private def sectionCoords {d : ℕ} (prevLen : ℕ) (p : FinVarWord d) : List ℕ :=
  (List.range p.length).filter fun x => decide (x ∈ firstOccAfter prevLen p)
private theorem mem_sectionCoords_iff {d : ℕ} {prevLen x : ℕ} {p : FinVarWord d} :
    x ∈ sectionCoords prevLen p ↔ x ∈ firstOccAfter prevLen p := by
  simp only [sectionCoords, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun hx => ⟨(mem_firstOccAfter_bounds hx).2, hx⟩⟩
private theorem pairwise_lt_sectionCoords {d : ℕ} (prevLen : ℕ) (p : FinVarWord d) :
    List.Pairwise (· < ·) (sectionCoords prevLen p) := List.pairwise_lt_range.filter _
private theorem length_sectionCoords {d : ℕ} (prevLen : ℕ) (p : FinVarWord d) :
    (sectionCoords prevLen p).length = (firstOccAfter prevLen p).card := by
  have hset : (sectionCoords prevLen p).toFinset = firstOccAfter prevLen p := by
    ext x; simp [mem_sectionCoords_iff]
  rw [← hset, List.toFinset_card_of_nodup ((pairwise_lt_sectionCoords prevLen p).imp ne_of_lt)]
private theorem primrec₂_sectionCoords {d : ℕ} : Primrec₂ (sectionCoords (d := d)) := by
  have hin : PrimrecRel fun (m : ℕ) (r : ℕ × (ℕ × FinVarWord d)) =>
      r.2.1 ≤ firstOccFin r.2.2 m ∧ firstOccFin r.2.2 m = r.1 :=
    (Primrec.nat_le.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (primrec₂_firstOccFin.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)
      |>.and <| Primrec.eq.comp
        (primrec₂_firstOccFin.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)
        (Primrec.fst.comp Primrec.snd)).primrecRel
  have hmem : PrimrecRel fun (x : ℕ) (q : ℕ × FinVarWord d) => x ∈ firstOccAfter q.1 q.2 :=
    (hin.exists_mem_list.comp (primrec_sortedVarsFin.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.pair Primrec.snd)).primrecRel.of_eq fun _ _ => by
      simp [firstOccAfter, varsAfter, and_assoc]
  exact (hmem.listFilter.comp (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
    (Primrec.fst.pair Primrec.snd)).to₂
private def prevEnd {d : ℕ} (recs : List (ℕ × FinVarWord d)) : ℕ × ℕ :=
  match recs.reverse.head? with | none => (0, 0) | some wp => (wp.1 + 1, wp.2.length)
private def recPrevW {d : ℕ} (recs : List (ℕ × FinVarWord d)) (s : ℕ) : ℕ :=
  if s = 0 then 0 else (((recs[s - 1]?).map Prod.fst).getD 0) + 1
private def recPrevLen {d : ℕ} (recs : List (ℕ × FinVarWord d)) (s : ℕ) : ℕ :=
  if s = 0 then 0 else (((recs[s - 1]?).map Prod.snd).getD []).length
private theorem primrec_prevEnd {d : ℕ} : Primrec (prevEnd (d := d)) :=
  (Primrec.option_casesOn (Primrec.list_head?.comp Primrec.list_reverse) (Primrec.const (0, 0))
    ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun recs => by
    simp only [prevEnd]; cases recs.reverse.head? <;> rfl
private def findNextRec {d : ℕ} (we : ℕ × ℕ) (target : ℕ) (wList : List (FinVarWord d)) :
    Option (ℕ × FinVarWord d) :=
  (((List.range wList.length).drop we.1).filterMap fun w =>
    (firstValidPrefix we.2 target ((wList[w]?).getD [])).map (w, ·)).head?
private def stepRecords (d : ℕ) {k : ℕ} (hk : 0 < k) (xList : List ℕ)
    (wList : List (FinVarWord d)) (s : ℕ) (recs : List (ℕ × FinVarWord d)) :
    List (ℕ × FinVarWord d) :=
  if recs.length = s ∧ s < xList.length ∧
      (findWitnessTabOpt d hk (xList.take (s + 1))).isSome = true then
    match findNextRec (prevEnd recs) ((xList[s]?).getD 0) wList with
    | some wp => recs ++ [wp] | none => recs
  else recs
private def recordsUpTo (d : ℕ) {k : ℕ} (hk : 0 < k) (xList : List ℕ)
    (wList : List (FinVarWord d)) : ℕ → List (ℕ × FinVarWord d)
  | 0 => []
  | s + 1 => stepRecords d hk xList wList s (recordsUpTo d hk xList wList s)
private def recordsFromLists (d : ℕ) {k : ℕ} (hk : 0 < k) (xList : List ℕ)
    (wList : List (FinVarWord d)) : List (ℕ × FinVarWord d) :=
  recordsUpTo d hk xList wList xList.length
private theorem primrec₂_recordsFromLists (d : ℕ) {k : ℕ} (hk : 0 < k) :
    Primrec₂ (recordsFromLists d hk) := by
  let Ctx := List ℕ × List (FinVarWord d)
  let St := ℕ × List (ℕ × FinVarWord d)
  have hcond : PrimrecPred fun q : Ctx × St => q.2.2.length = q.2.1 ∧ q.2.1 < q.1.1.length ∧
      (findWitnessTabOpt d hk (q.1.1.take (q.2.1 + 1))).isSome = true :=
    (Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)).and
      ((Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))).and
        (Primrec.eq.comp (Primrec.option_isSome.comp ((primrec_findWitnessTabOpt d hk).comp
          (Primrec.list_take.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
            (Primrec.fst.comp Primrec.fst)))) (Primrec.const true)))
  have hwe : Primrec fun q : Ctx × St => prevEnd q.2.2 :=
    primrec_prevEnd.comp (Primrec.snd.comp Primrec.snd)
  have hcand_item : Primrec₂ fun (q : Ctx × St) (w : ℕ) =>
      (firstValidPrefix (prevEnd q.2.2).2 ((q.1.1[q.2.1]?).getD 0)
        ((q.1.2[w]?).getD [])).map (w, ·) := by
    have hfvp := primrec_firstValidPrefix.comp ((Primrec.snd.comp (hwe.comp Primrec.fst)).pair
      ((Primrec.option_getD.comp (Primrec.list_getElem?.comp
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) (Primrec.const 0)).pair
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd) (Primrec.const []))))
    exact (Primrec.option_map hfvp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂
  have hcand : Primrec fun q : Ctx × St =>
      findNextRec (prevEnd q.2.2) ((q.1.1[q.2.1]?).getD 0) q.1.2 :=
    Primrec.list_head?.comp (Primrec.listFilterMap (Primrec.list_drop.comp (Primrec.fst.comp hwe)
      (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))))
      hcand_item)
  have hthen : Primrec fun q : Ctx × St =>
      match findNextRec (prevEnd q.2.2) ((q.1.1[q.2.1]?).getD 0) q.1.2 with
      | some wp => q.2.2 ++ [wp] | none => q.2.2 :=
    (Primrec.option_casesOn hcand (Primrec.snd.comp Primrec.snd)
      (Primrec.list_concat.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        Primrec.snd).to₂).of_eq fun q => by
      cases findNextRec (prevEnd q.2.2) ((q.1.1[q.2.1]?).getD 0) q.1.2 <;> rfl
  have hstep : Primrec₂ fun (ctx : Ctx) (st : St) => stepRecords d hk ctx.1 ctx.2 st.1 st.2 :=
    (Primrec.ite hcond hthen (Primrec.snd.comp Primrec.snd)).to₂.of_eq fun _ _ => rfl
  exact (Primrec.nat_rec' (Primrec.list_length.comp Primrec.fst) (Primrec.const [])
    hstep).to₂.of_eq fun xList wList => by
      change Nat.rec [] (fun s ih => stepRecords d hk xList wList s ih) xList.length =
        recordsUpTo d hk xList wList xList.length
      generalize xList.length = n
      induction n with | zero => rfl | succ n ih => simp [recordsUpTo, ← ih]
private def allCoordsFromRecs {d : ℕ} (recs : List (ℕ × FinVarWord d)) : List ℕ :=
  (List.range recs.length).flatMap fun s =>
    sectionCoords (recPrevLen recs s) (((recs[s]?).map Prod.snd).getD [])
private theorem primrec_allCoordsFromRecs {d : ℕ} : Primrec (allCoordsFromRecs (d := d)) := by
  have hprev : Primrec fun q : List (ℕ × FinVarWord d) × ℕ => recPrevLen q.1 q.2 :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
      (Primrec.list_length.comp (Primrec.option_getD.comp
        ((Primrec.option_map₁ Primrec.snd).comp (Primrec.list_getElem?.comp Primrec.fst
          (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))) (Primrec.const [])))
  have hps : Primrec fun q : List (ℕ × FinVarWord d) × ℕ => ((q.1[q.2]?).map Prod.snd).getD [] :=
    Primrec.option_getD.comp ((Primrec.option_map₁ Primrec.snd).comp
      (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)) (Primrec.const [])
  exact Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length)
    (primrec₂_sectionCoords.comp hprev hps).to₂
private def colorFromStageData (d : ℕ) {k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (a : List (Fin d)) (xList : List ℕ) (wList : List (FinVarWord d)) : Fin k :=
  let recs := recordsFromLists d hk xList wList
  if recs.isEmpty then ⟨0, hk⟩
  else canonicalWitnessOnVec d hk (xList.take recs.length)
    ((allCoordsFromRecs recs).map fun x => (a[x]?).getD ⟨0, hd⟩)
private theorem primrec_colorFromStageData (d : ℕ) {k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    Primrec fun q : List (Fin d) × List ℕ × List (FinVarWord d) =>
      colorFromStageData d hd hk q.1 q.2.1 q.2.2 := by
  let Q := List (Fin d) × List ℕ × List (FinVarWord d)
  have hrecs : Primrec fun q : Q => recordsFromLists d hk q.2.1 q.2.2 :=
    (primrec₂_recordsFromLists d hk).comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
  have hempty : PrimrecPred fun q : Q => (recordsFromLists d hk q.2.1 q.2.2).length = 0 :=
    Primrec.eq.comp (Primrec.list_length.comp hrecs) (Primrec.const 0)
  have hseq := Primrec.list_take.comp (Primrec.list_length.comp hrecs)
    (Primrec.fst.comp Primrec.snd)
  have hvec := Primrec.list_map (primrec_allCoordsFromRecs.comp hrecs)
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const (⟨0, hd⟩ : Fin d))).to₂
  exact (Primrec.ite hempty (Primrec.const (⟨0, hk⟩ : Fin k))
    ((primrec₂_canonicalWitnessOnVec d hk).comp hseq hvec)).of_eq fun _ => by
    simp [colorFromStageData]

/-! ### Invariants of `recordsUpTo` and `recordsFromLists` -/
private theorem mem_drop_range_iff {N a w : ℕ} :
    w ∈ (List.range N).drop a ↔ a ≤ w ∧ w < N := by
  by_cases ha : a ≤ N
  · have h : List.range N = List.range a ++ (List.range N).drop a := by
      have h1 := (List.take_append_drop a (List.range N)).symm
      rwa [List.take_range, min_eq_left ha] at h1
    refine ⟨fun hw => ⟨?_, List.mem_range.mp (List.mem_of_mem_drop hw)⟩, fun ⟨hle, hlt⟩ => ?_⟩
    · have hpw : List.Pairwise (· < ·) (List.range a ++ (List.range N).drop a) :=
        h ▸ List.pairwise_lt_range
      by_contra! hlt
      exact (lt_irrefl w) ((List.pairwise_append.mp hpw).2.2 w (List.mem_range.mpr hlt) w hw)
    · rcases List.mem_append.mp (h ▸ List.mem_range.mpr hlt) with h1 | h2
      · exact absurd (List.mem_range.mp h1) (not_lt.mpr hle)
      · exact h2
  · rw [List.drop_eq_nil_of_le (by simp; omega)]; simp; omega
private theorem prevEnd_eq_recPrev {d : ℕ} (recs : List (ℕ × FinVarWord d)) {s : ℕ}
    (hs : s ≤ recs.length) :
    prevEnd (recs.take s) = (recPrevW recs s, recPrevLen recs s) := by
  rw [prevEnd, ← List.getLast?_eq_head?_reverse]
  by_cases hs0 : s = 0
  · subst hs0; simp [recPrevW, recPrevLen]
  · have hlen : (recs.take s).length = s := List.length_take_of_le hs
    have hne : recs.take s ≠ [] := fun he => hs0 (by simpa [he] using hlen.symm)
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne]
    simp only [hlen, List.getElem_take, recPrevW, recPrevLen,
      ite_eq_right_iff.mpr fun h => absurd h hs0,
      List.getElem?_eq_getElem (show s - 1 < recs.length by omega), Option.map_some,
      Option.getD_some]
private theorem stepRecords_prefix_and_len (d : ℕ) {k : ℕ} (hk : 0 < k) (xList : List ℕ)
    (wList : List (FinVarWord d)) (s : ℕ) (recs : List (ℕ × FinVarWord d))
    (hle : recs.length ≤ s) :
    recs <+: stepRecords d hk xList wList s recs ∧
      (stepRecords d hk xList wList s recs).length ≤ s + 1 ∧
      (recs.length < s → stepRecords d hk xList wList s recs = recs) := by
  unfold stepRecords; split_ifs with hcond
  · refine ⟨by split <;> [exact List.prefix_append _ _; exact List.prefix_refl _],
      by split <;> simp [hcond.1], fun hlt => absurd hcond.1 hlt.ne⟩
  · exact ⟨List.prefix_refl _, by omega, fun _ => rfl⟩
private theorem recordsUpTo_len_le (d : ℕ) {k : ℕ} (hk : 0 < k) (xList : List ℕ)
    (wList : List (FinVarWord d)) :
    ∀ s, (recordsUpTo d hk xList wList s).length ≤ s ∧
      (recordsUpTo d hk xList wList s).length ≤ xList.length
  | 0 => by simp [recordsUpTo]
  | s + 1 => by
    obtain ⟨hs, hx⟩ := recordsUpTo_len_le d hk xList wList s
    refine ⟨(stepRecords_prefix_and_len d hk xList wList s _ hs).2.1, ?_⟩
    simp only [recordsUpTo, stepRecords]; split_ifs with hcond
    · have := hcond.2.1; split <;> simp [hcond.1] <;> omega
    · exact hx
private theorem recordsUpTo_prefix (d : ℕ) {k : ℕ} (hk : 0 < k) (xList : List ℕ)
    (wList : List (FinVarWord d)) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    recordsUpTo d hk xList wList s₁ <+: recordsUpTo d hk xList wList s₂ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction r with
  | zero => exact List.prefix_refl _
  | succ r ih => exact ih.trans (stepRecords_prefix_and_len d hk xList wList (s₁ + r) _
      (recordsUpTo_len_le d hk xList wList (s₁ + r)).1).1
private theorem recordsUpTo_eq_of_len_lt (d : ℕ) {k : ℕ} (hk : 0 < k) (xList : List ℕ)
    (wList : List (FinVarWord d)) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂)
    (hlt : (recordsUpTo d hk xList wList s₁).length < s₁) :
    recordsUpTo d hk xList wList s₂ = recordsUpTo d hk xList wList s₁ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ, recordsUpTo, ih]
    exact (stepRecords_prefix_and_len d hk xList wList (s₁ + r) _ (by omega)).2.2 (by omega)
private theorem recordsUpTo_take_eq (d : ℕ) {k : ℕ} (hk : 0 < k) (xList : List ℕ)
    (wList : List (FinVarWord d)) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    (recordsUpTo d hk xList wList s₂).take s₁ = recordsUpTo d hk xList wList s₁ := by
  have hlen₁ := (recordsUpTo_len_le d hk xList wList s₁).1
  rcases hlen₁.eq_or_lt with heq | hlt
  · obtain ⟨sfx, hsfx⟩ := recordsUpTo_prefix d hk xList wList hle
    rw [← hsfx, List.take_append_of_le_length (by omega), List.take_of_length_le hlen₁]
  · rw [recordsUpTo_eq_of_len_lt d hk xList wList hle hlt, List.take_of_length_le hlt.le]
private theorem recordsFromLists_take_eq (d : ℕ) {k : ℕ} (hk : 0 < k) (xList : List ℕ)
    (wList : List (FinVarWord d)) {s : ℕ} (hs : s ≤ xList.length) :
    (recordsFromLists d hk xList wList).take s = recordsUpTo d hk xList wList s :=
  recordsUpTo_take_eq d hk xList wList hs
private theorem recordsFromLists_entry_spec {d k : ℕ} (hk : 0 < k) (xList : List ℕ)
    (wList : List (FinVarWord d)) {s : ℕ}
    (hs : s < (recordsFromLists d hk xList wList).length) :
    let recs := recordsFromLists d hk xList wList
    s < xList.length ∧ (findWitnessTabOpt d hk (xList.take (s + 1))).isSome = true ∧
      recPrevW recs s ≤ (recs[s]'hs).1 ∧ (recs[s]'hs).1 < wList.length ∧
      firstValidPrefix (recPrevLen recs s) ((xList[s]?).getD 0)
        ((wList[(recs[s]'hs).1]?).getD []) = some (recs[s]'hs).2 ∧
      ∀ w, recPrevW recs s ≤ w → w < (recs[s]'hs).1 →
        firstValidPrefix (recPrevLen recs s) ((xList[s]?).getD 0)
          ((wList[w]?).getD []) = none := by
  dsimp only; set recs := recordsFromLists d hk xList wList
  have hs_x : s < xList.length := hs.trans_le (recordsUpTo_len_le d hk xList wList xList.length).2
  have htake_s : recs.take s = recordsUpTo d hk xList wList s :=
    recordsFromLists_take_eq d hk xList wList hs_x.le
  have hlen_s : (recordsUpTo d hk xList wList s).length = s := by
    rw [← htake_s, List.length_take_of_le hs.le]
  have hprevEnd : prevEnd (recordsUpTo d hk xList wList s) =
      (recPrevW recs s, recPrevLen recs s) := htake_s ▸ prevEnd_eq_recPrev recs hs.le
  have hstep_eq : stepRecords d hk xList wList s (recordsUpTo d hk xList wList s) =
      recs.take (s + 1) := (recordsFromLists_take_eq d hk xList wList hs_x).symm
  unfold stepRecords at hstep_eq; split_ifs at hstep_eq with hcond
  · rw [hprevEnd] at hstep_eq
    cases hcand : findNextRec (recPrevW recs s, recPrevLen recs s) ((xList[s]?).getD 0) wList with
    | none =>
      rw [hcand] at hstep_eq; have := congrArg List.length hstep_eq
      rw [hlen_s, List.length_take_of_le hs] at this; omega
    | some wp =>
      rw [hcand] at hstep_eq; have hwp_eq : wp = recs[s]'hs := by
        have h1 : (recordsUpTo d hk xList wList s ++ [wp])[s]? = some wp := by
          rw [List.getElem?_eq_getElem (by rw [List.length_append, hlen_s]; simp),
            List.getElem_append_right (by rw [hlen_s])]; simp [hlen_s]
        have h2 : (recs.take (s + 1))[s]? = some (recs[s]'hs) := by
          rw [List.getElem?_take_of_lt (Nat.lt_succ_self s), List.getElem?_eq_getElem hs]
        exact Option.some.inj (h1.symm.trans ((congrArg (·[s]?) hstep_eq).trans h2))
      subst hwp_eq; rw [findNextRec] at hcand
      obtain ⟨rest, hfm_cons⟩ : ∃ rest,
          (((List.range wList.length).drop (recPrevW recs s)).filterMap fun w =>
            (firstValidPrefix (recPrevLen recs s) ((xList[s]?).getD 0)
              ((wList[w]?).getD [])).map (w, ·)) = recs[s] :: rest := by
        cases h : ((List.range wList.length).drop (recPrevW recs s)).filterMap fun w =>
            (firstValidPrefix (recPrevLen recs s) ((xList[s]?).getD 0)
              ((wList[w]?).getD [])).map (w, ·) with
        | nil => simp [h] at hcand
        | cons x rest => exact ⟨rest, (by simpa [h] using hcand : x = recs[s]) ▸ rfl⟩
      obtain ⟨ys, wChosen, zs, hdrop_eq, hys_none, hf_some, _⟩ :=
        List.filterMap_eq_cons_iff.mp hfm_cons
      have hw_bounds : recPrevW recs s ≤ wChosen ∧ wChosen < wList.length := by
        rw [← mem_drop_range_iff, hdrop_eq]; simp
      obtain ⟨pChosen, hfvp_eq, hpair_eq⟩ := Option.map_eq_some_iff.mp hf_some
      have hw_fst : wChosen = (recs[s]).1 := congrArg Prod.fst hpair_eq
      have hp_snd : pChosen = (recs[s]).2 := congrArg Prod.snd hpair_eq
      subst hw_fst; subst hp_snd
      refine ⟨hcond.2.1, hcond.2.2, hw_bounds.1, hw_bounds.2, hfvp_eq, fun w hw_ge hw_lt => ?_⟩
      have hw_mem_drop : w ∈ ys ++ (recs[s]).1 :: zs :=
        hdrop_eq ▸ mem_drop_range_iff.mpr ⟨hw_ge, hw_lt.trans hw_bounds.2⟩
      have hpw_drop : List.Pairwise (· < ·) (ys ++ (recs[s]).1 :: zs) :=
        hdrop_eq ▸ List.pairwise_lt_range.drop
      rcases List.mem_append.mp hw_mem_drop with hin | hcons
      · simpa using hys_none w hin
      · rcases List.mem_cons.mp hcons with rfl | hin_zs
        · exact absurd hw_lt (lt_irrefl _)
        · exact absurd (hw_lt.trans
            (List.rel_of_pairwise_cons (List.pairwise_append.mp hpw_drop).2.1 hin_zs))
            (lt_irrefl _)
  · have := congrArg List.length hstep_eq; rw [hlen_s, List.length_take_of_le hs] at this; omega

/-! ### Coordinate properties of `allCoordsFromRecs` -/
private theorem flatMap_range_len {seq : List ℕ} {sec : ℕ → List ℕ}
    (hsec_len : ∀ s (hs : s < seq.length), (sec s).length = seq[s]) :
    ∀ r ≤ seq.length, ((List.range r).flatMap sec).length = sectionOffset seq r
  | 0, _ => by simp
  | r + 1, hr => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      flatMap_range_len hsec_len r (Nat.le_of_succ_le hr), hsec_len r hr,
      sectionOffset_succ_of_lt seq hr]
private theorem flatMap_range_getElem? {seq : List ℕ} {sec : ℕ → List ℕ}
    (hsec_len : ∀ s (hs : s < seq.length), (sec s).length = seq[s])
    {s : ℕ} (hs : s < seq.length) {i : ℕ} (hi : i < seq[s]) :
    ∀ r, s < r → r ≤ seq.length →
      ((List.range r).flatMap sec)[sectionOffset seq s + i]? = (sec s)[i]? := by
  intro r hsr hr; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hsr; clear hsr; induction k with
  | zero =>
    rw [show s + 0 + 1 = s + 1 by omega, List.range_succ, List.flatMap_append,
      List.flatMap_singleton,
      List.getElem?_append_right (by rw [flatMap_range_len hsec_len s hs.le]; omega),
      flatMap_range_len hsec_len s hs.le, Nat.add_sub_cancel_left]
  | succ k ih =>
    have hr' : s + k + 1 ≤ seq.length := by omega
    have hlt : sectionOffset seq s + i < ((List.range (s + k + 1)).flatMap sec).length := by
      rw [flatMap_range_len hsec_len (s + k + 1) hr']
      have := sectionOffset_succ_of_lt seq hs
      have := sectionOffset_le_of_le seq (s₁ := s + 1) (s₂ := s + k + 1) (by omega); omega
    rw [show s + (k + 1) + 1 = (s + k + 1) + 1 by omega, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.getElem?_append_left hlt, ih hr']
private theorem recordsFromLists_len_mono {d k : ℕ} (hk : 0 < k) (xList : List ℕ)
    (wList : List (FinVarWord d)) (hxpos : ∀ s (hs : s < xList.length), 0 < xList[s])
    {s₁ s₂ : ℕ} (hs₁ : s₁ < (recordsFromLists d hk xList wList).length)
    (hs₂ : s₂ < (recordsFromLists d hk xList wList).length) (hle : s₁ ≤ s₂) :
    ((recordsFromLists d hk xList wList)[s₁]'hs₁).2.length ≤
      ((recordsFromLists d hk xList wList)[s₂]'hs₂).2.length := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle; induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have hsj : s₁ + j < (recordsFromLists d hk xList wList).length := by omega
    have hsp := recordsFromLists_entry_spec hk xList wList hs₂
    have hpos : 0 < ((xList[s₁ + (j + 1)]?).getD 0) := by
      rw [List.getElem?_eq_getElem hsp.1, Option.getD_some]; exact hxpos _ hsp.1
    have hprev : recPrevLen (recordsFromLists d hk xList wList) (s₁ + (j + 1)) =
        ((recordsFromLists d hk xList wList)[s₁ + j]'hsj).2.length := by
      simp [recPrevLen, show s₁ + (j + 1) - 1 = s₁ + j by omega, List.getElem?_eq_getElem hsj]
    exact (ih hsj).trans (hprev ▸ (firstValidPrefix_spec hpos hsp.2.2.2.2.1).2.1.le)
private theorem allCoordsFromRecs_props {d k : ℕ} (hk : 0 < k) (xList : List ℕ)
    (wList : List (FinVarWord d)) (hxpos : ∀ s (hs : s < xList.length), 0 < xList[s]) :
    let recs := recordsFromLists d hk xList wList
    let seq := xList.take recs.length
    (allCoordsFromRecs recs).length = sectionTotal seq ∧
      List.Pairwise (· < ·) (allCoordsFromRecs recs) ∧
      (∀ x ∈ allCoordsFromRecs recs, ∃ w < wList.length, x < ((wList[w]?).getD []).length) ∧
      ∀ s (hs : s < recs.length) (i : ℕ),
        i < seq[s]'(by
          simp only [seq, List.length_take]
          exact lt_min hs (hs.trans_le (recordsUpTo_len_le d hk xList wList xList.length).2)) →
        (allCoordsFromRecs recs)[sectionOffset seq s + i]? =
          (sectionCoords (recPrevLen recs s) (recs[s]'hs).2)[i]? := by
  dsimp only; set recs := recordsFromLists d hk xList wList; set seq := xList.take recs.length
  have hseq_len : seq.length = recs.length :=
    List.length_take_of_le (recordsUpTo_len_le d hk xList wList xList.length).2
  let sec : ℕ → List ℕ := fun s =>
    sectionCoords (recPrevLen recs s) (((recs[s]?).map Prod.snd).getD [])
  have hsec_eq : ∀ s (hs : s < recs.length),
      sec s = sectionCoords (recPrevLen recs s) (recs[s]'hs).2 := fun s hs => by
    simp [sec, List.getElem?_eq_getElem hs]
  have hsec_len : ∀ s (hs : s < seq.length), (sec s).length = seq[s] := fun s hs => by
    have hsr : s < recs.length := hseq_len ▸ hs
    have hspec := recordsFromLists_entry_spec hk xList wList hsr
    have hpos_s : 0 < (xList[s]?).getD 0 := by
      rw [List.getElem?_eq_getElem hspec.1, Option.getD_some]; exact hxpos s hspec.1
    rw [hsec_eq s hsr, length_sectionCoords,
      (firstValidPrefix_spec hpos_s hspec.2.2.2.2.1).2.2.2.2]
    simp [seq, List.getElem?_eq_getElem hspec.1]
  have hlen_tot : (allCoordsFromRecs recs).length = sectionTotal seq := by
    change ((List.range recs.length).flatMap sec).length = sectionTotal seq
    rw [← hseq_len, flatMap_range_len hsec_len seq.length le_rfl]
    simp [sectionOffset_def, sectionTotal_def]
  have hpw : ∀ r ≤ recs.length, List.Pairwise (· < ·) ((List.range r).flatMap sec) := by
    intro r hr; induction r with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.pairwise_append]
      refine ⟨ih (Nat.le_of_succ_le hr), pairwise_lt_sectionCoords _ _, fun x hx y hy => ?_⟩
      obtain ⟨s', hs'_mem, hxs'⟩ := List.mem_flatMap.mp hx
      have hs'_r : s' < r := List.mem_range.mp hs'_mem
      have hs'_rec : s' < recs.length := hs'_r.trans hr
      rw [hsec_eq s' hs'_rec, mem_sectionCoords_iff] at hxs'
      rw [hsec_eq r hr, mem_sectionCoords_iff] at hy
      have hx_lt : x < (recs[s']'hs'_rec).2.length := (mem_firstOccAfter_bounds hxs').2
      have hrm1 : r - 1 < recs.length := by omega
      have hmono : (recs[s']'hs'_rec).2.length ≤ (recs[r - 1]'hrm1).2.length :=
        recordsFromLists_len_mono hk xList wList hxpos hs'_rec hrm1 (by omega)
      have hprev_r : recPrevLen recs r = (recs[r - 1]'hrm1).2.length := by
        simp [recPrevLen, show r ≠ 0 by omega, List.getElem?_eq_getElem hrm1]
      have hy_ge : recPrevLen recs r ≤ y := (mem_firstOccAfter_bounds hy).1
      omega
  refine ⟨hlen_tot, hpw recs.length le_rfl, fun x hx => ?_, fun s hs i hi => ?_⟩
  · obtain ⟨s, hs_mem, hxs⟩ := List.mem_flatMap.mp hx
    have hsr : s < recs.length := List.mem_range.mp hs_mem
    change x ∈ sec s at hxs; rw [hsec_eq s hsr, mem_sectionCoords_iff] at hxs
    have hspec := recordsFromLists_entry_spec hk xList wList hsr
    have hpos_s : 0 < (xList[s]?).getD 0 := by
      rw [List.getElem?_eq_getElem hspec.1, Option.getD_some]; exact hxpos s hspec.1
    exact ⟨(recs[s]'hsr).1, hspec.2.2.2.1, (mem_firstOccAfter_bounds hxs).2.trans_le
      (firstValidPrefix_spec hpos_s hspec.2.2.2.2.1).2.2.1⟩
  · have hss : s < seq.length := hseq_len.symm ▸ hs
    change ((List.range recs.length).flatMap sec)[sectionOffset seq s + i]? = _
    rw [← hseq_len, flatMap_range_getElem? hsec_len hss hi seq.length hss le_rfl, hsec_eq s hs]

/-! ### Step D: Stabilization and diagonalization -/
private theorem filterMap_drop_range_head? {α : Type*} {N a b : ℕ} (hab : a ≤ b) (hbN : b < N)
    {f : ℕ → Option α} {val : α} (hnone : ∀ w, a ≤ w → w < b → f w = none)
    (hsome : f b = some val) :
    (((List.range N).drop a).filterMap f).head? = some val := by
  have hsplit : List.range N = List.range b ++ (b :: (List.range N).drop (b + 1)) := by
    have h1 := (List.take_append_drop (b + 1) (List.range N)).symm
    rwa [List.take_range, min_eq_left (Nat.succ_le_of_lt hbN), List.range_succ,
      List.append_assoc] at h1
  have hdrop := congrArg (List.drop a) hsplit
  rw [List.drop_append_of_le_length (by simp [hab])] at hdrop
  have hnil : (((List.range b).drop a).filterMap f) = [] := List.filterMap_eq_nil_iff.mpr
    fun w hw => hnone w (mem_drop_range_iff.mp hw).1 (mem_drop_range_iff.mp hw).2
  rw [hdrop, List.filterMap_append, hnil, List.nil_append, List.filterMap_cons_some hsome]; rfl
private theorem strictOmega_varsAfter_interval {d : ℕ} {ψ : InfVarWord d}
    (hψ : IsStrictOmegaVarWord d ψ) {prevLen L K : ℕ} (hK : 0 < K)
    (hcard : (varsAfter prevLen ((List.range L).map ψ)).card = K) :
    ∃ m₀ : ℕ, varsAfter prevLen ((List.range L).map ψ) = Finset.Ico m₀ (m₀ + K) ∧
      sectionCoords prevLen ((List.range L).map ψ) =
        (List.range K).map fun i => firstOccInf ψ (m₀ + i) := by
  let p := (List.range L).map ψ
  have hmem_S : ∀ m, m ∈ varsAfter prevLen p ↔
      prevLen ≤ firstOccInf ψ m ∧ firstOccInf ψ m < L := fun m => by
    simp only [varsAfter, Finset.mem_filter, mem_occurringVarsFin, p]
    refine ⟨fun ⟨hocc, hge⟩ => ?_, fun ⟨hge, hlt⟩ => ?_⟩
    · obtain ⟨t, htL, hψt⟩ := (varOccursFin_map_range_iff ψ L m).mp hocc
      exact ⟨firstOccFin_map_range_eq_firstOccInf hocc ▸ hge, (firstOccInf_le hψt).trans_lt htL⟩
    · have hocc : varOccursFin p m := (varOccursFin_map_range_iff ψ L m).mpr
        ⟨firstOccInf ψ m, hlt, apply_firstOccInf (hψ.varOccursInf_all m)⟩
      exact ⟨hocc, (firstOccFin_map_range_eq_firstOccInf hocc).symm ▸ hge⟩
  have hne : (varsAfter prevLen p).Nonempty := Finset.card_pos.mp (hcard ▸ hK)
  let m₀ := (varsAfter prevLen p).min' hne; let m₁ := (varsAfter prevLen p).max' hne
  have hm₀_mem := (hmem_S m₀).mp (Finset.min'_mem _ hne)
  have hm₁_mem := (hmem_S m₁).mp (Finset.max'_mem _ hne)
  have hIco : varsAfter prevLen p = Finset.Ico m₀ (m₁ + 1) := by
    ext m; rw [Finset.mem_Ico]
    refine ⟨fun hm => ⟨Finset.min'_le _ _ hm, Nat.lt_succ_of_le (Finset.le_max' _ _ hm)⟩,
      fun ⟨h1, h2⟩ => (hmem_S m).mpr ⟨hm₀_mem.1.trans (hψ.strictMono_firstOccInf.monotone h1),
        (hψ.strictMono_firstOccInf.monotone (Nat.le_of_lt_succ h2)).trans_lt hm₁_mem.2⟩⟩
  have hlen_eq : m₁ + 1 = m₀ + K := by
    have hc := congrArg Finset.card hIco; rw [hcard, Nat.card_Ico] at hc; omega
  rw [hlen_eq] at hIco; refine ⟨m₀, hIco, ?_⟩
  apply List.SortedLT.eq_of_mem_iff
    (List.sortedLT_iff_pairwise.mpr (pairwise_lt_sectionCoords prevLen p))
  · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun hlt => hψ.strictMono_firstOccInf (by omega)
  · intro x; rw [mem_sectionCoords_iff, firstOccAfter, Finset.mem_image, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨m, hm, rfl⟩
      have hocc : varOccursFin p m := mem_occurringVarsFin.mp (Finset.mem_of_mem_filter _ hm)
      rw [hIco, Finset.mem_Ico] at hm; exact ⟨m - m₀, List.mem_range.mpr (by omega), by
        rw [show m₀ + (m - m₀) = m by omega, firstOccFin_map_range_eq_firstOccInf hocc]⟩
    · rintro ⟨i, hi, rfl⟩
      have hm_in : m₀ + i ∈ varsAfter prevLen p := by
        rw [hIco, Finset.mem_Ico]; have := List.mem_range.mp hi; omega
      exact ⟨m₀ + i, hm_in, firstOccFin_map_range_eq_firstOccInf
        (mem_occurringVarsFin.mp (Finset.mem_of_mem_filter _ hm_in))⟩
private def xListAt (Xapprox : ℕ → ℕ → ℕ) (t : ℕ) : List ℕ := (List.range t).map (Xapprox t)
private noncomputable def wListAt (d : ℕ) (D : Set ℕ) (t : ℕ) : List (FinVarWord d) :=
  (List.range t).map (stageWord d D t)
private theorem xListAt_getD_of_lt (Xapprox : ℕ → ℕ → ℕ) {t s : ℕ} (hs : s < t) :
    ((xListAt Xapprox t)[s]?).getD 0 = Xapprox t s := by
  rw [xListAt, List.getElem?_eq_getElem (by simp [hs])]; simp
private theorem wListAt_getD_of_lt (d : ℕ) (D : Set ℕ) {t w : ℕ} (hw : w < t) :
    ((wListAt d D t)[w]?).getD [] = stageWord d D t w := by
  rw [wListAt, List.getElem?_eq_getElem (by simp [hw])]; simp
private noncomputable def stageTreeColoring (d : ℕ) {k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (D : Set ℕ) (Xapprox : ℕ → ℕ → ℕ) : TreeColoring d k := fun a =>
  colorFromStageData d hd hk a (xListAt Xapprox a.length) (wListAt d D a.length)
private theorem computableIn_stageTreeColoring {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {D : Set ℕ} {Xapprox : ℕ → ℕ → ℕ} (hXapprox : ComputableIn₂ {D.oracle} Xapprox) :
    ComputableIn {D.oracle} (stageTreeColoring d hd hk D Xapprox) := by
  have hxList :=
    (ComputableIn₂.list_range_map hXapprox).comp (ComputableIn.id.pair ComputableIn.id)
  have hwList := (ComputableIn₂.list_range_map (computableIn₂_stageWord d D)).comp
    (ComputableIn.id.pair ComputableIn.id)
  exact (primrec_colorFromStageData d hd hk).computableIn.comp
    (ComputableIn.id.pair ((hxList.comp Primrec.list_length.computableIn).pair
      (hwList.comp Primrec.list_length.computableIn)))
private theorem take_succ_entry_and_prevLen {d : ℕ} {recs recs_r : List (ℕ × FinVarWord d)}
    {r : ℕ} (hlen_r : recs_r.length = r + 1) (htake : recs.take (r + 1) = recs_r) :
    ∃ hr : r < recs.length,
      recs[r]'hr = recs_r[r]'(by omega) ∧ recPrevLen recs r = recPrevLen recs_r r := by
  have hr : r < recs.length := by
    have := congrArg List.length htake; rw [hlen_r, List.length_take] at this; omega
  refine ⟨hr, Option.some.inj ?_, ?_⟩
  · have := congrArg (·[r]?) htake
    rwa [List.getElem?_take_of_lt (Nat.lt_succ_self r), List.getElem?_eq_getElem hr,
      List.getElem?_eq_getElem (by omega)] at this
  · by_cases hr_z : r = 0
    · simp [recPrevLen, hr_z]
    · have hm := congrArg (·[r - 1]?) htake; rw [List.getElem?_take_of_lt (by omega)] at hm
      rw [recPrevLen, recPrevLen, ite_eq_right hr_z, ite_eq_right hr_z, hm]
private theorem exists_stabilized_record_for_code {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {D : Set ℕ} {X : ℕ → ℕ} {Xapprox : ℕ → ℕ → ℕ} (hX : Ensh d k X)
    (hXapprox_conv : ∀ r, ∃ t₀, ∀ t ≥ t₀, Xapprox t r = X r)
    {ψ : InfVarWord d} (hψ_strict : IsStrictOmegaVarWord d ψ) {wStar : ℕ}
    (hwStar_pref : ∀ t, stageWord d D t wStar = (List.range (stageWord d D t wStar).length).map ψ)
    (hwStar_unbd : ∀ L, ∃ t, L ≤ (stageWord d D t wStar).length) :
    ∃ (r : ℕ) (recs_r : List (ℕ × FinVarWord d)) (tStar : ℕ),
      ∃ hlen_r : recs_r.length = r + 1,
        (recs_r[r]'(by omega)).2 = (List.range (recs_r[r]'(by omega)).2.length).map ψ ∧
        (varsAfter (recPrevLen recs_r r) (recs_r[r]'(by omega)).2).card = X r ∧
        (∀ n ≥ tStar, ∀ j < r + 1, Xapprox n j = X j) ∧
        ∀ n ≥ tStar,
          (recordsFromLists d hk (xListAt Xapprox n) (wListAt d D n)).take (r + 1) = recs_r := by
  classical
  have hXapprox_fin_conv : ∀ S, ∃ T, ∀ t ≥ T, ∀ j < S, Xapprox t j = X j := fun S => by
    induction S with
    | zero => exact ⟨0, fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ S ih =>
      obtain ⟨T₁, hT₁⟩ := ih; obtain ⟨T₂, hT₂⟩ := hXapprox_conv S
      refine ⟨max T₁ T₂, fun t ht j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hT₁ t ((le_max_left _ _).trans ht) j hlt
      · exact hT₂ t ((le_max_right _ _).trans ht)
  have hψ_qualifies : ∀ prevLen target,
      ∃ t₁, (firstValidPrefix prevLen target (stageWord d D t₁ wStar)).isSome = true := by
    intro prevLen target; obtain ⟨t₁, ht₁⟩ := hwStar_unbd (firstOccInf ψ (prevLen + target) + 1)
    refine ⟨t₁, firstValidPrefix_isSome_of_le_card ?_⟩
    have hsub : (Finset.range target).image (prevLen + ·) ⊆
        varsAfter prevLen (stageWord d D t₁ wStar) := fun m hm => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      have hi_lt : i < target := Finset.mem_range.mp hi
      have hf_lt : firstOccInf ψ (prevLen + i) < (stageWord d D t₁ wStar).length :=
        (hψ_strict.strictMono_firstOccInf (by omega)).trans_le (Nat.le_of_succ_le ht₁)
      have hocc : varOccursFin (stageWord d D t₁ wStar) (prevLen + i) := by
        rw [hwStar_pref t₁, varOccursFin_map_range_iff]
        exact ⟨firstOccInf ψ (prevLen + i), hf_lt,
          apply_firstOccInf (hψ_strict.varOccursInf_all _)⟩
      have hocc' : varOccursFin ((List.range (stageWord d D t₁ wStar).length).map ψ)
          (prevLen + i) := by rwa [← hwStar_pref t₁]
      have hfirst : firstOccFin (stageWord d D t₁ wStar) (prevLen + i) =
          firstOccInf ψ (prevLen + i) := by
        conv_lhs => rw [hwStar_pref t₁]
        exact firstOccFin_map_range_eq_firstOccInf hocc'
      exact Finset.mem_filter.mpr ⟨mem_occurringVarsFin.mpr hocc,
        hfirst ▸ (Nat.le_add_right prevLen i).trans (hψ_strict.id_le_firstOccInf _)⟩
    have hcard_img : ((Finset.range target).image (prevLen + ·)).card = target := by
      rw [Finset.card_image_of_injective _ (add_right_injective prevLen), Finset.card_range]
    exact hcard_img ▸ Finset.card_le_card hsub
  have hstab : ∀ s,
      (∃ recs_s : List (ℕ × FinVarWord d), ∃ hlen_s : recs_s.length = s,
        (∀ i (hi : i < s), (recs_s[i]'(hlen_s ▸ hi)).1 < wStar) ∧
        (∀ i (hi : i + 1 < s), (recs_s[i]'(by omega)).1 < (recs_s[i + 1]'(by omega)).1) ∧
        ∃ t_s, ∀ t ≥ t_s, recordsUpTo d hk (xListAt Xapprox t) (wListAt d D t) s = recs_s) ∨
      (∃ r, ∃ recs_r : List (ℕ × FinVarWord d), ∃ hlen_r : recs_r.length = r + 1,
        (recs_r[r]'(by omega)).1 = wStar ∧ ∃ t_r, ∀ t ≥ t_r,
          recordsUpTo d hk (xListAt Xapprox t) (wListAt d D t) (r + 1) = recs_r) := by
    intro s; induction s with
    | zero => exact Or.inl ⟨[], rfl, by simp, by simp, 0, fun _ _ => rfl⟩
    | succ s ih =>
      rcases ih with ⟨recs_s, hlen_s, hlt_w, hmono_w, t_s, hstab_s⟩ | hdone
      · obtain ⟨T₀, hT₀⟩ := hXapprox_fin_conv (s + 1)
        obtain ⟨T₁, hT₁_ts, hT₁_T₀, hT₁_s, hT₁_w⟩ :
            ∃ T₁, t_s ≤ T₁ ∧ T₀ ≤ T₁ ∧ s + 1 ≤ T₁ ∧ wStar + 1 ≤ T₁ :=
          ⟨max (max t_s T₀) (max (s + 1) (wStar + 1)),
            (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
            (le_max_left _ _).trans (le_max_right _ _),
            (le_max_right _ _).trans (le_max_right _ _)⟩
        have hwe_le : (prevEnd recs_s).1 ≤ wStar := by
          have hp := prevEnd_eq_recPrev recs_s (s := s) hlen_s.ge
          rw [List.take_of_length_le hlen_s.le] at hp; rw [hp]; by_cases hs0 : s = 0
          · simp [recPrevW, hs0]
          · have hsm1 : s - 1 < s := by omega
            have hlt1 := hlt_w (s - 1) hsm1
            have hget : recs_s[s - 1]? = some (recs_s[s - 1]'(hlen_s ▸ hsm1)) :=
              List.getElem?_eq_getElem _
            rw [recPrevW, ite_eq_right hs0, hget]; simp only [Option.map_some, Option.getD_some]
            omega
        obtain ⟨tq, htq⟩ := hψ_qualifies (prevEnd recs_s).2 (X s)
        obtain ⟨p₀, hp₀⟩ := Option.isSome_iff_exists.mp htq
        have htq' : (firstValidPrefix (prevEnd recs_s).2 (X s)
            (stageWord d D (max T₁ tq) wStar)).isSome = true := Option.isSome_iff_exists.mpr
          ⟨p₀, firstValidPrefix_of_prefix
            (stageWord_prefix_of_le d D (le_max_right _ _) wStar) hp₀⟩
        have hex : ∃ w, (prevEnd recs_s).1 ≤ w ∧ ∃ t ≥ T₁,
            (firstValidPrefix (prevEnd recs_s).2 (X s) (stageWord d D t w)).isSome = true :=
          ⟨wStar, hwe_le, max T₁ tq, le_max_left _ _, htq'⟩
        obtain ⟨ws, hws_le, ⟨hwe_ws, t₂, ht₂_T₁, hsome_t₂⟩, hws_min⟩ :
            ∃ ws ≤ wStar, ((prevEnd recs_s).1 ≤ ws ∧ ∃ t₂ ≥ T₁,
              (firstValidPrefix (prevEnd recs_s).2 (X s) (stageWord d D t₂ ws)).isSome = true) ∧
              ∀ w < ws, ¬ ((prevEnd recs_s).1 ≤ w ∧ ∃ t ≥ T₁,
                (firstValidPrefix (prevEnd recs_s).2 (X s) (stageWord d D t w)).isSome = true) :=
          ⟨Nat.find hex, Nat.find_min' hex ⟨hwe_le, max T₁ tq, le_max_left _ _, htq'⟩,
            Nat.find_spec hex, fun _ hw => Nat.find_min hex hw⟩
        obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp hsome_t₂
        have hstep_t : ∀ t ≥ t₂, recordsUpTo d hk (xListAt Xapprox t) (wListAt d D t) (s + 1) =
            recs_s ++ [(ws, ps)] := fun t ht => by
          have ht_T₁ : T₁ ≤ t := ht₂_T₁.trans ht
          have hs_lt_t : s < t := by omega
          have hws_lt_t : ws < t := by omega
          rw [recordsUpTo, hstab_s t (hT₁_ts.trans ht_T₁)]
          have htake_X : (xListAt Xapprox t).take (s + 1) = (List.range (s + 1)).map X := by
            apply List.ext_getElem (by simp [xListAt]; omega)
            intro j hj₁ _; have hj_s : j < s + 1 := by simp [xListAt] at hj₁; omega
            simp [xListAt, hT₀ t (hT₁_T₀.trans ht_T₁) j hj_s]
          have hcond : recs_s.length = s ∧ s < (xListAt Xapprox t).length ∧
              (findWitnessTabOpt d hk ((xListAt Xapprox t).take (s + 1))).isSome = true :=
            ⟨hlen_s, by simp [xListAt, hs_lt_t], htake_X ▸
              (findWitnessTabOpt_isSome_iff_enshFin hd hk _).mpr (hX.enshFin (Nat.succ_pos s))⟩
          have hx_s : ((xListAt Xapprox t)[s]?).getD 0 = X s := by
            rw [xListAt_getD_of_lt Xapprox hs_lt_t,
              hT₀ t (hT₁_T₀.trans ht_T₁) s (Nat.lt_succ_self s)]
          unfold stepRecords; rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
          have hhead : findNextRec (prevEnd recs_s) (((xListAt Xapprox t)[s]?).getD 0)
              (wListAt d D t) = some (ws, ps) := by
            refine filterMap_drop_range_head? hwe_ws (by simp [wListAt, hws_lt_t])
              (fun w hw_ge hw_lt => ?_) ?_
            · have hfvp_none : firstValidPrefix (prevEnd recs_s).2 (X s)
                  (stageWord d D t w) = none := by
                cases hf : firstValidPrefix (prevEnd recs_s).2 (X s) (stageWord d D t w) with
                | none => rfl
                | some p => exact False.elim (hws_min w hw_lt ⟨hw_ge, t, ht_T₁, by simp [hf]⟩)
              rw [hx_s, wListAt_getD_of_lt d D (hw_lt.trans hws_lt_t), hfvp_none]; rfl
            · rw [hx_s, wListAt_getD_of_lt d D hws_lt_t,
                firstValidPrefix_of_prefix (stageWord_prefix_of_le d D ht ws) hps]; rfl
          rw [hhead]
        rcases hws_le.eq_or_lt with rfl | hws_lt
        · refine Or.inr ⟨s, recs_s ++ [(ws, ps)], by simp [hlen_s], ?_, t₂, hstep_t⟩
          rw [List.getElem_append_right (by rw [hlen_s])]; simp [hlen_s]
        · refine Or.inl ⟨recs_s ++ [(ws, ps)], by simp [hlen_s], fun i hi => ?_,
            fun i hi => ?_, t₂, hstep_t⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getElem_append_left (hlen_s ▸ hlt)]; exact hlt_w i hlt
            · rw [List.getElem_append_right (by rw [hlen_s])]; simpa [hlen_s] using hws_lt
          · rcases (by omega : i + 1 < s ∨ s = i + 1) with hlt | rfl
            · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
              exact hmono_w i hlt
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by rw [hlen_s])]
              have hp := prevEnd_eq_recPrev recs_s (s := i + 1) (by omega)
              rw [List.take_of_length_le (by omega)] at hp
              have hwe_i : (prevEnd recs_s).1 = (recs_s[i]'(by omega)).1 + 1 := by
                rw [hp]; simp [recPrevW,
                  List.getElem?_eq_getElem (show i < recs_s.length by omega)]
              simp only [hlen_s, Nat.sub_self, List.getElem_singleton]; omega
      · exact Or.inr hdone
  obtain ⟨r, recs_r, hlen_r, hr_wStar, t_r, hstab_r⟩ :
      ∃ r, ∃ recs_r : List (ℕ × FinVarWord d), ∃ hlen_r : recs_r.length = r + 1,
        (recs_r[r]'(by omega)).1 = wStar ∧ ∃ t_r, ∀ t ≥ t_r,
          recordsUpTo d hk (xListAt Xapprox t) (wListAt d D t) (r + 1) = recs_r := by
    rcases hstab (wStar + 1) with ⟨recs_w, hlen_w, hlt_w, hmono_w, _⟩ | hdone
    · exfalso
      have hge_id : ∀ i (hi : i < wStar + 1), i ≤ (recs_w[i]'(hlen_w ▸ hi)).1 := fun i hi => by
        induction i with
        | zero => exact Nat.zero_le _
        | succ i ih => have := ih (Nat.lt_of_succ_lt hi); have := hmono_w i hi; omega
      exact (hlt_w wStar (Nat.lt_succ_self wStar)).not_ge (hge_id wStar (Nat.lt_succ_self wStar))
    · exact hdone
  obtain ⟨T_r, hT_r⟩ := hXapprox_fin_conv (r + 1)
  obtain ⟨tStar, ht_tr, ht_Tr, ht_r2⟩ : ∃ tStar, t_r ≤ tStar ∧ T_r ≤ tStar ∧ r + 2 ≤ tStar :=
    ⟨max (max t_r T_r) (r + 2), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  have htStar_recs : ∀ n ≥ tStar,
      (recordsFromLists d hk (xListAt Xapprox n) (wListAt d D n)).take (r + 1) = recs_r :=
    fun n hn => (recordsFromLists_take_eq d hk _ _ (by simp [xListAt]; omega)).trans
      (hstab_r n (ht_tr.trans hn))
  set recs0 := recordsFromLists d hk (xListAt Xapprox tStar) (wListAt d D tStar)
  obtain ⟨hr0, hentry0, hprev0⟩ := take_succ_entry_and_prevLen hlen_r (htStar_recs tStar le_rfl)
  have hsp := recordsFromLists_entry_spec hk (xListAt Xapprox tStar) (wListAt d D tStar) hr0
  have hw0_lt : wStar < tStar := by
    have hlt := hsp.2.2.2.1; change (recs0[r]'hr0).1 < (wListAt d D tStar).length at hlt
    rw [hentry0, hr_wStar] at hlt; simpa [wListAt] using hlt
  have hfvp := hsp.2.2.2.2.1
  change firstValidPrefix (recPrevLen recs0 r) (((xListAt Xapprox tStar)[r]?).getD 0)
      (((wListAt d D tStar)[(recs0[r]'hr0).1]?).getD []) = some (recs0[r]'hr0).2 at hfvp
  rw [hprev0, xListAt_getD_of_lt Xapprox (by omega), hT_r tStar ht_Tr r (Nat.lt_succ_self r),
    hentry0, hr_wStar, wListAt_getD_of_lt d D hw0_lt] at hfvp
  obtain ⟨⟨sfx, hsfx⟩, _, _, hcard_pr, _⟩ := firstValidPrefix_spec (hX.pos r) hfvp
  have hlen_le : (recs_r[r]'(by omega)).2.length ≤ (stageWord d D tStar wStar).length := by
    rw [← hsfx, List.length_append]; exact Nat.le_add_right _ _
  have h1 := congrArg (List.take (recs_r[r]'(by omega)).2.length) (hsfx.trans (hwStar_pref tStar))
  rw [List.take_append_of_le_length le_rfl, List.take_length, ← List.map_take,
    List.take_range, min_eq_left hlen_le] at h1
  exact ⟨r, recs_r, tStar, hlen_r, h1, hcard_pr, fun n hn j hj => hT_r n (ht_Tr.trans hn) j hj,
    htStar_recs⟩
private def symSubst (d : ℕ) (hd : 0 < d) (m₀ len : ℕ) : VarSym d → VarSym d
  | Sum.inl c₀ => Sum.inl c₀
  | Sum.inr m => if m₀ ≤ m ∧ m < m₀ + len then Sum.inr (m - m₀) else Sum.inl ⟨0, hd⟩
private theorem not_isMonoInf_stageTreeColoring {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {D : Set ℕ} {X : ℕ → ℕ} {Xapprox : ℕ → ℕ → ℕ} (hX : Ensh d k X)
    (hXapprox_pos : ∀ t r, 0 < Xapprox t r) {ψ : InfVarWord d}
    (hψ_strict : IsStrictOmegaVarWord d ψ) {r : ℕ} {recs_r : List (ℕ × FinVarWord d)}
    {tStar : ℕ} (hlen_r : recs_r.length = r + 1)
    (hpr_map : (recs_r[r]'(by omega)).2 = (List.range (recs_r[r]'(by omega)).2.length).map ψ)
    (hpr_card : (varsAfter (recPrevLen recs_r r) (recs_r[r]'(by omega)).2).card = X r)
    (hT_r : ∀ n ≥ tStar, ∀ j < r + 1, Xapprox n j = X j)
    (htStar_recs : ∀ n ≥ tStar,
      (recordsFromLists d hk (xListAt Xapprox n) (wListAt d D n)).take (r + 1) = recs_r) :
    ¬ IsMonoInf (stageTreeColoring d hd hk D Xapprox) ψ := by
  intro hmono_ψ; obtain ⟨m₀, _, hsec_pr⟩ :=
    strictOmega_varsAfter_interval hψ_strict (hX.pos r) (hpr_map ▸ hpr_card)
  rw [← hpr_map] at hsec_pr
  obtain ⟨M, _, hM_tStar⟩ : ∃ M, m₀ + X r ≤ M ∧ tStar ≤ M :=
    ⟨max (m₀ + X r) tStar, le_max_left _ _, le_max_right _ _⟩
  set n := firstOccInf ψ M with hn_def
  have hn_ge : tStar ≤ n := hM_tStar.trans (hψ_strict.id_le_firstOccInf M)
  set recs_n := recordsFromLists d hk (xListAt Xapprox n) (wListAt d D n)
  set seq_n := (xListAt Xapprox n).take recs_n.length
  obtain ⟨hr_n, hentry_n, hprev_n⟩ := take_succ_entry_and_prevLen hlen_r (htStar_recs n hn_ge)
  have hrecs_n_le : recs_n.length ≤ n := by
    have h :=
      (recordsUpTo_len_le d hk (xListAt Xapprox n) (wListAt d D n) (xListAt Xapprox n).length).2
    change recs_n.length ≤ (xListAt Xapprox n).length at h; simpa [xListAt] using h
  have hseq_n_len : seq_n.length = recs_n.length := by simp [seq_n, xListAt, hrecs_n_le]
  have hr_seq : r < seq_n.length := hseq_n_len ▸ hr_n
  have hseq_n_r : seq_n[r]'hr_seq = X r := by
    simp only [seq_n, xListAt, List.getElem_take, List.getElem_map, List.getElem_range]
    exact hT_r n hn_ge r (Nat.lt_succ_self r)
  have hensh_seq_n : EnshFin d k seq_n := by
    have hm1 : recs_n.length - 1 < recs_n.length := by omega
    have hsp := (recordsFromLists_entry_spec hk (xListAt Xapprox n) (wListAt d D n) hm1).2.1
    rw [show recs_n.length - 1 + 1 = recs_n.length by omega] at hsp
    exact (findWitnessTabOpt_isSome_iff_enshFin hd hk seq_n).mp hsp
  have hnot_hom := not_isSectionallyHomogeneous_canonicalWitness hd hk hensh_seq_n
  obtain ⟨hcoords_len_raw, hcoords_pw, hcoords_ub, hcoords_get⟩ :=
    allCoordsFromRecs_props hk (xListAt Xapprox n) (wListAt d D n) fun _ _ => by
      simp [xListAt, hXapprox_pos]
  set coords_n := allCoordsFromRecs recs_n
  have hcoords_len : coords_n.length = sectionTotal seq_n := hcoords_len_raw
  have hcoords_lt_n : ∀ j (hj : j < coords_n.length), coords_n[j]'hj < n := fun j hj => by
    obtain ⟨w, hw_len, hx_lt⟩ := hcoords_ub (coords_n[j]'hj) (List.getElem_mem hj)
    rw [wListAt_getD_of_lt d D (by simpa [wListAt] using hw_len)] at hx_lt
    exact hx_lt.trans (length_stageWord_lt d D (by have := hX.pos r; omega) w)
  set vHat : FinVarWord d := coords_n.map fun x => symSubst d hd m₀ seq_n[r] (ψ x)
  have hvHat_len : vHat.length = sectionTotal seq_n := by simp [vHat, hcoords_len]
  have hvHat_first_i : ∀ i (hi : i < seq_n[r]),
      let j_i := sectionOffset seq_n r + i
      ∃ hj_i : j_i < vHat.length,
        vHat[j_i]'hj_i = Sum.inr i ∧ ∀ j (hj : j < j_i), vHat[j]'(hj.trans hj_i) ≠ Sum.inr i := by
    intro i hi j_i
    have hj_i_tot : j_i < sectionTotal seq_n := by
      have := sectionOffset_succ_of_lt seq_n hr_seq
      have := sectionOffset_le_sectionTotal seq_n (r + 1); omega
    have hj_i : j_i < vHat.length := hvHat_len ▸ hj_i_tot
    have hj_c : j_i < coords_n.length := hcoords_len ▸ hj_i_tot
    have hc_eq : coords_n[j_i]'hj_c = firstOccInf ψ (m₀ + i) := by
      have h1 := hcoords_get r hr_n i hi
      change coords_n[sectionOffset seq_n r + i]? =
        (sectionCoords (recPrevLen recs_n r) (recs_n[r]'hr_n).2)[i]? at h1
      rw [List.getElem?_eq_getElem hj_c, hprev_n, hentry_n, hsec_pr,
        List.getElem?_eq_getElem (by simp [hseq_n_r ▸ hi])] at h1
      simpa using Option.some.inj h1
    refine ⟨hj_i, ?_, fun j hj => ?_⟩
    · simp only [vHat, List.getElem_map, hc_eq,
        apply_firstOccInf (hψ_strict.varOccursInf_all (m₀ + i)), symSubst]
      rw [ite_eq_left_iff.mpr fun h => absurd ⟨Nat.le_add_right _ _, by omega⟩ h]; simp
    · have hj_c' : j < coords_n.length := hj.trans hj_c
      have hne_ψ : ψ (coords_n[j]'hj_c') ≠ Sum.inr (m₀ + i) := ne_of_lt_firstOccInf
        (hc_eq ▸ List.pairwise_iff_getElem.mp hcoords_pw j j_i hj_c' hj_c hj)
      simp only [vHat, List.getElem_map]; cases hψj : ψ (coords_n[j]'hj_c') with
      | inl _ => simp [symSubst]
      | inr m =>
        simp only [symSubst]; split_ifs with hm
        · intro heq
          exact hne_ψ (hψj.trans (congrArg Sum.inr (by have := Sum.inr.inj heq; omega)))
        · simp
  have hvHat_sub : ∀ i ∈ occurringVarsFin vHat, i < seq_n[r] := fun i hi => by
    obtain ⟨j, hj, hvj⟩ := varOccursFin_exists (mem_occurringVarsFin.mp hi)
    simp only [vHat, List.getElem_map] at hvj
    cases hψj : ψ (coords_n[j]'(by simpa [vHat] using hj)) with
    | inl _ => simp [symSubst, hψj] at hvj
    | inr m =>
      simp only [symSubst, hψj] at hvj; split_ifs at hvj with hm
      have := Sum.inr.inj hvj; omega
  have hvHat_first : ∀ i < seq_n[r], firstOccFin vHat i = sectionOffset seq_n r + i :=
    fun i hi => by
      obtain ⟨hj_i, hv_eq, hno_lt⟩ := hvHat_first_i i hi
      refine le_antisymm (firstOccFin_le_of_mem_varPosFin (varPosFin_intro hj_i hv_eq)) ?_
      by_contra! hlt; exact hno_lt _ hlt (getElem_firstOccFin (varOccursFin_intro hj_i hv_eq))
  obtain ⟨hvHat_range, hvHat_ord, hvHat_firstSet, hN_vHat⟩ :=
    canonSectionWord_props hr_seq hvHat_len hvHat_sub hvHat_first
  let bTuple : (Fin seq_n[r] → Fin d) → List (Fin d) := fun y => List.ofFn fun j : Fin M =>
    if hj : m₀ ≤ j.val ∧ j.val < m₀ + seq_n[r] then y ⟨j.val - m₀, by omega⟩ else ⟨0, hd⟩
  have hc_eval : ∀ y : Fin seq_n[r] → Fin d,
      stageTreeColoring d hd hk D Xapprox (evalInf ψ (bTuple y)) =
        canonicalWitness d hk seq_n (evalFinToCube hd vHat y) := fun y => by
    have hlen_eval : (evalInf ψ (bTuple y)).length = n := by
      rw [hψ_strict.length_evalInf]; simp [bTuple, hn_def]
    have hne_recs : recs_n.isEmpty = false := by
      rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff_length_eq_zero]; omega
    rw [stageTreeColoring, hlen_eval, colorFromStageData, ← canonicalWitnessOnVec_ofFn]
    simp only [show recordsFromLists d hk (xListAt Xapprox n) (wListAt d D n) = recs_n from rfl,
      show (xListAt Xapprox n).take recs_n.length = seq_n from rfl,
      show allCoordsFromRecs recs_n = coords_n from rfl, hne_recs, Bool.false_eq_true, ↓reduceIte]
    congr 1; apply List.ext_getElem (by simp [hcoords_len]); intro j _ hj₂
    have hj_tot : j < sectionTotal seq_n := by simpa using hj₂
    have hj_c : j < coords_n.length := hcoords_len ▸ hj_tot
    have hj_v : j < vHat.length := hvHat_len ▸ hj_tot
    have hx_lt_n : coords_n[j]'hj_c < n := hcoords_lt_n j hj_c
    have hx_eval : coords_n[j]'hj_c < (evalInf ψ (bTuple y)).length := hlen_eval ▸ hx_lt_n
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem?_eq_getElem hx_eval,
      Option.getD_some]
    cases hψx : ψ (coords_n[j]'hj_c) with
    | inl c₀ =>
      have hv_inl : vHat[j]'hj_v = Sum.inl c₀ := by simp [vHat, symSubst, hψx]
      rw [hψ_strict.getElem_evalInf_of_inl (bTuple y) hx_eval hψx,
        evalFinToCube_of_inl hd hvHat_len hN_vHat y ⟨j, hj_tot⟩ hv_inl]
    | inr m =>
      have hm_lt_M : m < M := hψ_strict.lt_of_lt_firstOccInf (hn_def ▸ hx_lt_n) hψx
      rw [hψ_strict.getElem_evalInf_of_inr (bTuple y) hx_eval hψx]
      simp only [bTuple, List.getElem_ofFn]; by_cases hm : m₀ ≤ m ∧ m < m₀ + seq_n[r]
      · have hv_inr : vHat[j]'hj_v = Sum.inr (m - m₀) := by simp [vHat, symSubst, hψx, hm]
        rw [dite_eq_left hm,
          evalFinToCube_of_inr_range hd hvHat_len hN_vHat hvHat_range y ⟨j, hj_tot⟩ hv_inr]
      · have hv_inl : vHat[j]'hj_v = Sum.inl ⟨0, hd⟩ := by
          simp only [vHat, List.getElem_map, symSubst, hψx, ite_eq_right_iff]
          exact fun h => absurd h hm
        rw [dite_eq_right hm, evalFinToCube_of_inl hd hvHat_len hN_vHat y ⟨j, hj_tot⟩ hv_inl]
  exact hnot_hom <| isSectionallyHomogeneous_canon_intro hd seq_n hr_seq hvHat_len hvHat_range
    hvHat_ord hvHat_firstSet fun y₁ y₂ => by
      rw [← hc_eval y₁, ← hc_eval y₂]; exact hmono_ψ.eq (bTuple y₁) (bTuple y₂)

/-- If the Turing jump $D'$ computes a sequence $X \in \mathrm{Ensh}_k^d$, then there exists a
$D$-computable tree coloring $c : d^{<\omega} \to k$ admitting no $D$-computable
$\mathrm{VWI}(d, k)$-solution. -/
theorem exists_computableIn_treeColoring_without_computableIn_vwiSolution
    {d k : ℕ} {D : Set ℕ} {X : ℕ → ℕ}
    (hX : Ensh d k X) (hXcomp : ComputableIn {D.jump.oracle} X) :
    ∃ c : TreeColoring d k,
      ComputableIn {D.oracle} c ∧
      ¬ ∃ v : InfVarWord d, IsVwiSolution c v ∧ ComputableIn {D.oracle} v := by
  obtain ⟨hd2, hk2⟩ := hX.two_le_d_and_k
  have hd : 0 < d := by omega
  have hk : 0 < k := by omega
  obtain ⟨Xapprox₀, hX₀_comp, hX₀_conv⟩ :=
    exists_computableIn_converges_of_computableIn_jump hXcomp
  let Xapprox : ℕ → ℕ → ℕ := fun t r => max 1 (Xapprox₀ t r)
  have hXapprox_pos : ∀ t r, 0 < Xapprox t r := fun _ _ => by simp [Xapprox]
  have hXapprox_comp : ComputableIn₂ {D.oracle} Xapprox :=
    Primrec.nat_max.computableIn.comp ((ComputableIn.const 1).pair hX₀_comp)
  have hXapprox_conv : ∀ r, ∃ t₀, ∀ t ≥ t₀, Xapprox t r = X r := fun r => by
    obtain ⟨t₀, ht₀⟩ := (converges_iff_forall_exists.mp hX₀_conv) r
    exact ⟨t₀, fun t ht => by have := hX.pos r; simp only [Xapprox, ht₀ t ht]; omega⟩
  refine ⟨stageTreeColoring d hd hk D Xapprox,
    computableIn_stageTreeColoring hd hk hXapprox_comp, fun ⟨v₀, hv₀_sol, hv₀_comp⟩ => ?_⟩
  obtain ⟨wStar, hwStar_pref, hwStar_unbd⟩ :=
    exists_code_stageWord_of_computableIn (computableIn_normalizeInfVarWord hv₀_comp)
  obtain ⟨r, recs_r, tStar, hlen_r, hpr_map, hpr_card, hT_r, htStar_recs⟩ :=
    exists_stabilized_record_for_code hd hk hX hXapprox_conv
      hv₀_sol.isOmegaVarWord.isStrictOmegaVarWord_normalizeInfVarWord hwStar_pref hwStar_unbd
  exact not_isMonoInf_stageTreeColoring hd hk hX hXapprox_pos
    hv₀_sol.isOmegaVarWord.isStrictOmegaVarWord_normalizeInfVarWord hlen_r hpr_map hpr_card
    hT_r htStar_recs hv₀_sol.normalizeInfVarWord.isMonoInf

/-- If the Turing jump $D'$ computes a sequence $X \in \mathrm{Ensh}_k^d$, then there exists a
$D$-computable tree coloring $c : d^{<\omega} \to k$ admitting no $c$-computable
$\mathrm{VWI}(d, k)$-solution. -/
theorem exists_computableIn_treeColoring_without_vwiSolution
    {d k : ℕ} {D : Set ℕ} {X : ℕ → ℕ}
    (hX : Ensh d k X) (hXcomp : ComputableIn {D.jump.oracle} X) :
    ∃ c : TreeColoring d k,
      ComputableIn {D.oracle} c ∧
      ¬ ∃ v : InfVarWord d, IsVwiSolution c v ∧ IsComputableFromColoring c v := by
  obtain ⟨c, hc, hno⟩ :=
    exists_computableIn_treeColoring_without_computableIn_vwiSolution hX hXcomp
  exact ⟨c, hc, fun ⟨v, hv, hvc⟩ => hno ⟨v, hv, hvc.computableIn hc⟩⟩

/-- If there exists a sequence $X \in \mathrm{Ensh}_k^d$, then there exists a tree coloring
$c : d^{<\omega} \to k$ admitting no $c$-computable $\mathrm{VWI}(d, k)$-solution. -/
theorem exists_treeColoring_without_computable_vwiSolution_of_ensh
    {d k : ℕ} {X : ℕ → ℕ} (hX : Ensh d k X) :
    ∃ c : TreeColoring d k,
      ¬ ∃ v : InfVarWord d, IsVwiSolution c v ∧ IsComputableFromColoring c v := by
  let D : Set ℕ := {p : ℕ | p.unpair.2 = X p.unpair.1}
  let test : ℕ → ℕ → ℕ := fun r y => 1 - D.indicator 1 (Nat.pair r y)
  have htest_comp : ComputableIn₂ {D.oracle} test :=
    (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id).computableIn.comp
      (D.computableIn_indicator.comp Primrec₂.natPair.computableIn)
  have hXD : ComputableIn {D.oracle} X :=
    RecursiveIn.iff_nat.mpr ((ComputableIn₂.iff_nat.1 htest_comp).rfind.of_eq_tot fun r => by
      apply Nat.mem_rfind.2; refine ⟨by simp [test, D], fun {m} hm => ?_⟩
      have hnot : Nat.pair r m ∉ D := by simp [D, hm.ne]
      simp [test, Set.indicator_of_notMem hnot])
  have hXJ : ComputableIn {D.jump.oracle} X :=
    Nat.RecursiveIn.subst hXD fun _ hg =>
      Set.mem_singleton_iff.mp hg ▸ RecursiveIn.iff_nat.mp D.turingReducible_jump
  obtain ⟨c, _, hno⟩ := exists_computableIn_treeColoring_without_vwiSolution hX hXJ
  exact ⟨c, hno⟩

end Papers.arxiv_2012_13588
