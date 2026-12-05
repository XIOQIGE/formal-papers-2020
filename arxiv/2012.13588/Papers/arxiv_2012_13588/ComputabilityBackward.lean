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
import Mathlib.Basic.Finite.Prod
import TauCeti.Computability.Primrec.List

/-!
# Greedy Variable-Word Algorithms and Construction of $\mathrm{Ensh}_k^d$ Sequences

This module formalizes the degenerate alphabet and color cases ($d \le 1$ and $k \le 1$) of
$\mathrm{VWI}(d, k)$ together with the stagewise greedy variable-word algorithms $\Phi_r^c$
showing that any tree coloring $c : d^{<\omega} \to k$ admitting no $c$-computable
$\mathrm{VWI}(d, k)$ solution yields a $c$-computably approximable (hence $c'$-computable)
sequence in $\mathrm{Ensh}_k^d$, all in Lean with standard Lean axioms.

## Main declarations
* `Papers.arxiv_2012_13588.everyVwiAdmitsComputableSolution_of_le_one_d`: every
  $\mathrm{VWI}(d, k)$ instance with $d \le 1$ admits a $c$-computable solution.
* `Papers.arxiv_2012_13588.everyVwiAdmitsComputableSolution_of_le_one_k`: every
  $\mathrm{VWI}(d, k)$ instance with $k \le 1$ admits a $c$-computable solution.
* `Papers.arxiv_2012_13588.exists_ensh_converges_of_no_computable_vwiSolution`: constructs
  $X \in \mathrm{Ensh}_k^d$ as the pointwise limit of a $c$-computable approximation.
* `Papers.arxiv_2012_13588.exists_ensh_computableIn_jump_of_no_computable_vwiSolution`: if $D$
  computes $c$ with no $c$-computable $\mathrm{VWI}(d, k)$ solution, $D'$ computes a member of
  $\mathrm{Ensh}_k^d$.
* `Papers.arxiv_2012_13588.exists_ensh_of_no_computable_vwiSolution`: nonemptiness of
  $\mathrm{Ensh}_k^d$ from a coloring admitting no $c$-computable $\mathrm{VWI}(d, k)$ solution.

## Source correspondence
* Section 3, Theorem 3.4, direction `(2) => (1)`
  (`combequiv2.tex`, lines 927–1069), and Theorem 3.5
  (`\label{combth1}`, lines 1058–1091), inclusion `(2) ⊆ (1)`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2012_13588

/-! ### Oracle-computability helpers -/
private theorem primrec_list_replicate {α : Type*} [Primcodable α] (x : α) :
    Primrec (fun n : ℕ => List.replicate n x) :=
  (Primrec.list_map Primrec.list_range (Primrec.const x).to₂).of_eq fun n => by simp
private theorem computableIn_list_map {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {O : Set (ℕ →. ℕ)} (dflt : β) {l : α → List β} {g : α → β → γ}
    (hl : ComputableIn O l) (hg : ComputableIn₂ O g) :
    ComputableIn O (fun a => (l a).map (g a)) := by
  have hget : ComputableIn₂ O (fun (a : α) (i : ℕ) => g a ((l a).getD i dflt)) :=
    hg.comp (ComputableIn.fst.pair ((Primrec.list_getD dflt).computableIn.comp
      ((hl.comp ComputableIn.fst).pair ComputableIn.snd)))
  refine RecursiveIn.of_eq ((ComputableIn₂.list_range_map hget).comp
    (ComputableIn.id.pair (Primrec.list_length.computableIn.comp hl))) fun a =>
      congrArg Part.some (List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_)
  dsimp only [id] at hi₁ ⊢; simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi₂), Option.getD_some]
private theorem computableIn_nat_find {O : Set (ℕ →. ℕ)} {P : ℕ → ℕ → Bool}
    (hP : ComputableIn₂ O P) (hex : ∀ a, ∃ n, P a n = true) :
    ComputableIn O (fun a => Nat.find (hex a)) := by
  classical
  let test : ℕ → ℕ → ℕ := fun a n => if P a n = true then 0 else 1
  have hite : Primrec fun b : Bool => if b = true then (0 : ℕ) else 1 :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
      (Primrec.const 0) (Primrec.const 1)
  have htest : ComputableIn₂ O test := hite.computableIn.comp hP
  refine RecursiveIn.iff_nat.mpr
    ((ComputableIn₂.iff_nat.1 htest).rfind.of_eq_tot fun a => Nat.mem_rfind.2
      ⟨by simp [test, Nat.find_spec (hex a)], fun {_} hs =>
        by simp [test, Bool.eq_false_iff.mpr (Nat.find_min (hex a) hs)]⟩)
private theorem exists_strictMono_computableIn_of_infinite {O : Set (ℕ →. ℕ)} {P : ℕ → Bool}
    (hP : ComputableIn O P) (hinf : {n : ℕ | P n = true}.Infinite) :
    ∃ enum : ℕ → ℕ, StrictMono enum ∧ (∀ m, P (enum m) = true) ∧ ComputableIn O enum := by
  classical
  have hex : ∀ s : ℕ, ∃ d, P (s + d) = true := fun s =>
    let ⟨x, hxP, hxs⟩ := hinf.exists_gt s
    ⟨x - s, by rw [Nat.add_sub_of_le hxs.le]; exact hxP⟩
  let nextFrom : ℕ → ℕ := fun s => s + Nat.find (hex s)
  have hP2 : ComputableIn₂ O (fun s d : ℕ => P (s + d)) := hP.comp Primrec.nat_add.computableIn
  have hnext_comp : ComputableIn O nextFrom := Primrec.nat_add.computableIn.comp
    (ComputableIn.id.pair (computableIn_nat_find hP2 hex))
  let enum : ℕ → ℕ := fun m => Nat.rec (nextFrom 0) (fun _ prev => nextFrom (prev + 1)) m
  have henum_strict : StrictMono enum := strictMono_nat_of_lt_succ fun m => by
    have : enum m + 1 ≤ nextFrom (enum m + 1) := Nat.le_add_right _ _
    change enum m < nextFrom (enum m + 1); omega
  have henum_true : ∀ m, P (enum m) = true
    | 0 => Nat.find_spec (hex 0) | m + 1 => Nat.find_spec (hex (enum m + 1))
  have hstep : ComputableIn₂ O (fun (_ : ℕ) (q : ℕ × ℕ) => nextFrom (q.2 + 1)) :=
    hnext_comp.comp (ComputableIn.succ.comp (ComputableIn.snd.comp ComputableIn.snd))
  exact ⟨enum, henum_strict, henum_true,
    ComputableIn.nat_rec ComputableIn.id (ComputableIn.const (nextFrom 0)) hstep⟩

/-! ### Degenerate alphabet and color cases ($d \le 1$ and $k \le 1$) -/
private theorem isStrictOmegaVarWord_sumInr (d : ℕ) :
    IsStrictOmegaVarWord d (Sum.inr : InfVarWord d) := by
  have hocc : ∀ m, varOccursInf (Sum.inr : InfVarWord d) m :=
    fun m => varOccursInf_iff_exists.mpr ⟨m, rfl⟩
  have hfirst : ∀ m, firstOccInf (Sum.inr : InfVarWord d) m = m := fun m =>
    (firstOccInf_eq_iff (hocc m)).mpr ⟨rfl, fun _ _ h => by cases Sum.inr.inj h; omega⟩
  exact isStrictOmegaVarWord_intro hocc fun m₁ m₂ hlt => by rw [hfirst m₁, hfirst m₂]; exact hlt

/-- Every $\mathrm{VWI}(d, k)$ instance with at most one color ($k \le 1$) admits a $c$-computable
solution. -/
theorem everyVwiAdmitsComputableSolution_of_le_one_k {d k : ℕ} (hk : k ≤ 1) :
    EveryVwiAdmitsComputableSolution d k := by
  rw [everyVwiAdmitsComputableSolution_def]; intro c
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact Fin.elim0 (c [])
  · exact ⟨Sum.inr, isVwiSolution_intro (isStrictOmegaVarWord_sumInr d).isOmegaVarWord
      (isMonoInf_intro fun _ _ => Subsingleton.elim _ _),
      isComputableFromColoring_of_computableIn Primrec.sumInr.computableIn⟩

/-- Every $\mathrm{VWI}(d, k)$ instance over an alphabet of size at most one ($d \le 1$) admits a
$c$-computable solution. -/
theorem everyVwiAdmitsComputableSolution_of_le_one_d {d k : ℕ} (hd : d ≤ 1) :
    EveryVwiAdmitsComputableSolution d k := by
  by_cases hk0 : k = 0
  · subst hk0; exact everyVwiAdmitsComputableSolution_of_le_one_k (Nat.zero_le 1)
  have _hk : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩
  rw [everyVwiAdmitsComputableSolution_def]; intro c
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · have hnil : ∀ a : List (Fin 0), a = [] | [] => rfl | x :: _ => Fin.elim0 x
    exact ⟨Sum.inr, isVwiSolution_intro (isStrictOmegaVarWord_sumInr 0).isOmegaVarWord
      (isMonoInf_intro fun a b => by rw [hnil a, hnil b]),
      isComputableFromColoring_of_computableIn Primrec.sumInr.computableIn⟩
  · obtain ⟨col, hinf⟩ := Finite.exists_infinite_fiber (fun t : ℕ => c (List.replicate t 0))
    let P : ℕ → Bool := fun t => decide (c (List.replicate t 0) = col)
    have hP_comp : ComputableIn {coloringOracle c} P :=
      ((Primrec.eq.comp Primrec.id (Primrec.const col)).decide).computableIn.comp
        ((computableIn_self_coloringOracle c).comp
          (primrec_list_replicate (0 : Fin 1)).computableIn)
    have hP_inf : {t : ℕ | P t = true}.Infinite := (Set.infinite_coe_iff.mp hinf).mono fun t ht =>
      by simp only [Set.mem_preimage, Set.mem_singleton_iff] at ht; simp [P, ht]
    obtain ⟨enum, henum_strict, henum_true, henum_comp⟩ :=
      exists_strictMono_computableIn_of_infinite hP_comp hP_inf
    let idx : ℕ → ℕ := fun t => ((List.range (t + 1)).map enum).idxOf t
    have hidx_eq : ∀ t, idx t < t + 1 → enum (idx t) = t := fun t ht => by
      have ht' : idx t < ((List.range (t + 1)).map enum).length := by simpa [idx] using ht
      exact (by simp : ((List.range (t + 1)).map enum)[idx t]'ht' = enum (idx t)).symm.trans
        (List.getElem_idxOf ht')
    let v : InfVarWord 1 := fun t => if idx t < t + 1 then Sum.inr (idx t) else Sum.inl 0
    have hv_comp : ComputableIn {coloringOracle c} v := by
      have hlist := (ComputableIn₂.list_range_map (f := fun (_ : Unit) m => enum m)
        (henum_comp.comp ComputableIn.snd)).comp
        ((ComputableIn.const ()).pair (ComputableIn.succ.comp ComputableIn.id))
      have hbuild : Primrec fun p : ℕ × List ℕ =>
          if p.2.idxOf p.1 < p.1 + 1 then (Sum.inr (p.2.idxOf p.1) : VarSym 1) else Sum.inl 0 :=
        Primrec.ite (Primrec.nat_lt.comp (Primrec.list_idxOf.comp Primrec.fst Primrec.snd)
          (Primrec.succ.comp Primrec.fst))
          (Primrec.sumInr.comp (Primrec.list_idxOf.comp Primrec.fst Primrec.snd))
          (Primrec.const (Sum.inl 0))
      exact RecursiveIn.of_eq (hbuild.computableIn.comp (ComputableIn.id.pair hlist)) fun _ => rfl
    have hvarPos : ∀ m, varPosInf v m = {enum m} := fun m => by
      ext t; simp only [mem_varPosInf, Set.mem_singleton_iff, v]
      refine ⟨fun hvt => ?_, ?_⟩
      · split_ifs at hvt with hlt
        exact (hidx_eq t hlt).symm.trans (congrArg enum (Sum.inr.inj hvt))
      · rintro rfl
        have hm_lt : m < enum m + 1 := Nat.lt_succ_of_le (henum_strict.id_le m)
        have hidx_m := (List.nodup_range.map henum_strict.injective).idxOf_getElem m
          (by simp only [List.length_map, List.length_range]; exact hm_lt)
        simp only [List.getElem_map, List.getElem_range] at hidx_m
        simp [idx, hidx_m, hm_lt]
    have hocc : ∀ m, varOccursInf v m := fun m =>
      varOccursInf_of_mem (by rw [hvarPos m]; exact Set.mem_singleton _)
    have hfirst : ∀ m, firstOccInf v m = enum m := fun m => by
      rw [firstOccInf_def, hvarPos m, csInf_singleton]
    have hv_strict : IsStrictOmegaVarWord 1 v :=
      isStrictOmegaVarWord_intro hocc fun m₁ m₂ hlt => by
        rw [hfirst m₁, hfirst m₂]; exact henum_strict hlt
    have heval_rep : ∀ a : List (Fin 1), evalInf v a = List.replicate (enum a.length) 0 :=
      fun a => List.ext_getElem (by rw [hv_strict.length_evalInf, hfirst, List.length_replicate])
        fun _ _ _ => Subsingleton.elim _ _
    have hcol : ∀ m, c (List.replicate (enum m) 0) = col := fun m => by
      simpa [P] using henum_true m
    refine ⟨v, isVwiSolution_intro hv_strict.isOmegaVarWord (isMonoInf_intro fun a b => ?_),
      isComputableFromColoring_of_computableIn hv_comp⟩
    rw [heval_rep a, heval_rep b, hcol a.length, hcol b.length]

/-! ### Prefix replacement and greedy variable-word state machine -/

private def replacePrefix {d : ℕ} (a : List (Fin d)) (u : FinVarWord d) : FinVarWord d :=
  a.map Sum.inl ++ u.drop a.length

private theorem primrec₂_replacePrefix {d : ℕ} : Primrec₂ (replacePrefix (d := d)) :=
  (Primrec.list_append.comp (Primrec.list_map Primrec.fst (Primrec.sumInl.comp Primrec.snd).to₂)
    (Primrec.list_drop.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)).to₂

private theorem length_replacePrefix {d : ℕ} {a : List (Fin d)} {u : FinVarWord d}
    (ha : a.length ≤ u.length) : (replacePrefix a u).length = u.length := by
  simp [replacePrefix, Nat.add_sub_of_le ha]
private theorem getElem_replacePrefix_lt {d : ℕ} {a : List (Fin d)} {u : FinVarWord d}
    {t : ℕ} (ht : t < a.length) (htu : t < (replacePrefix a u).length) :
    (replacePrefix a u)[t]'htu = Sum.inl a[t] := by
  simp only [replacePrefix]; rw [List.getElem_append_left (by simpa using ht)]; simp
private theorem getElem_replacePrefix_ge {d : ℕ} {a : List (Fin d)} {u : FinVarWord d}
    (ha : a.length ≤ u.length) {t : ℕ} (ht : a.length ≤ t) (htu : t < u.length) :
    (replacePrefix a u)[t]'(by rwa [length_replacePrefix ha]) = u[t] := by
  simp only [replacePrefix]
  rw [List.getElem_append_right (by simpa using ht)]; simp [Nat.add_sub_of_le ht]
private theorem replacePrefix_replacePrefix {d : ℕ} {a b : List (Fin d)} {u : FinVarWord d}
    (hab : b.length = a.length) : replacePrefix b (replacePrefix a u) = replacePrefix b u := by
  simp only [replacePrefix, hab]; congr 1
  have hlen : (a.map (Sum.inl : Fin d → VarSym d)).length = a.length := List.length_map _
  rw [← hlen, List.drop_left]

private theorem varPosFin_replacePrefix {d : ℕ} {a : List (Fin d)} {u : FinVarWord d}
    (ha : a.length ≤ u.length)
    (hnovar : ∀ t (ht : t < a.length) m, u[t]'(ht.trans_le ha) ≠ Sum.inr m) (m : ℕ) :
    varPosFin (replacePrefix a u) m = varPosFin u m := by
  ext t; simp only [mem_varPosFin]; refine ⟨fun ⟨ht, hget⟩ => ?_, fun ⟨htu, hget⟩ => ?_⟩
  · have htu : t < u.length := by rwa [length_replacePrefix ha] at ht
    by_cases hta : t < a.length
    · rw [getElem_replacePrefix_lt hta ht] at hget; cases hget
    · rw [getElem_replacePrefix_ge ha (Nat.le_of_not_lt hta) htu] at hget; exact ⟨htu, hget⟩
  · by_cases hta : t < a.length
    · exact absurd hget (hnovar t hta m)
    · exact ⟨by rwa [length_replacePrefix ha],
        (getElem_replacePrefix_ge ha (Nat.le_of_not_lt hta) htu).trans hget⟩
private theorem occurringVarsFin_replacePrefix {d : ℕ} {a : List (Fin d)} {u : FinVarWord d}
    (ha : a.length ≤ u.length)
    (hnovar : ∀ t (ht : t < a.length) m, u[t]'(ht.trans_le ha) ≠ Sum.inr m) :
    occurringVarsFin (replacePrefix a u) = occurringVarsFin u := by
  ext m; simp only [mem_occurringVarsFin, varOccursFin_def, varPosFin_replacePrefix ha hnovar m]
private theorem firstOccFin_replacePrefix {d : ℕ} {a : List (Fin d)} {u : FinVarWord d}
    (ha : a.length ≤ u.length)
    (hnovar : ∀ t (ht : t < a.length) m, u[t]'(ht.trans_le ha) ≠ Sum.inr m) (m : ℕ) :
    firstOccFin (replacePrefix a u) m = firstOccFin u m := by
  have hpos := varPosFin_replacePrefix ha hnovar m
  by_cases hm : varOccursFin u m
  · rw [firstOccFin_eq_sInf ((varOccursFin_def _ m).mpr (hpos ▸ (varOccursFin_def u m).mp hm)),
      firstOccFin_eq_sInf hm, hpos]
  · have hm' : ¬ varOccursFin (replacePrefix a u) m := by
      rw [varOccursFin_def, hpos]; exact mt (varOccursFin_def u m).mpr hm
    rw [firstOccFin_eq_length_of_not_occurs hm', firstOccFin_eq_length_of_not_occurs hm,
      length_replacePrefix ha]
private theorem isVarOrderedFin_replacePrefix_iff {d : ℕ} {a : List (Fin d)} {u : FinVarWord d}
    (ha : a.length ≤ u.length)
    (hnovar : ∀ t (ht : t < a.length) m, u[t]'(ht.trans_le ha) ≠ Sum.inr m) :
    IsVarOrderedFin (replacePrefix a u) ↔ IsVarOrderedFin u := by
  simp only [isVarOrderedFin_def, varOccursFin_def, varPosFin_replacePrefix ha hnovar,
    firstOccFin_replacePrefix ha hnovar]

private def allTuples (d : ℕ) : ℕ → List (List (Fin d))
  | 0 => [[]] | n + 1 => (allTuples d n).flatMap fun tl => (List.finRange d).map (· :: tl)
private theorem mem_allTuples {d n : ℕ} {b : List (Fin d)} :
    b ∈ allTuples d n ↔ b.length = n := by
  induction n generalizing b with
  | zero => simp only [allTuples, List.mem_singleton]
            exact ⟨by rintro rfl; rfl, List.eq_nil_of_length_eq_zero⟩
  | succ n ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    refine ⟨fun ⟨tl, htl, x, h⟩ => by subst h; simp [ih.mp htl], fun hlen => ?_⟩
    cases b with
    | nil => simp at hlen | cons x tl => exact ⟨tl, ih.mpr (Nat.succ.inj hlen), x, rfl⟩
private theorem primrec_allTuples (d : ℕ) : Primrec (allTuples d) := by
  have hinner : Primrec₂ fun (_ : ℕ × List (List (Fin d))) (tl : List (Fin d)) =>
      (List.finRange d).map (· :: tl) :=
    (Primrec.list_map (Primrec.const (List.finRange d))
      (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂
  exact (Primrec.nat_rec₁ [[]] (Primrec.list_flatMap Primrec.snd hinner).to₂).of_eq fun n => by
    induction n with | zero => rfl | succ n ih => simp [allTuples, ih]

private theorem primrec₂_firstOccFin {d : ℕ} : Primrec₂ (firstOccFin (d := d)) := by
  have h1 : Primrec₂ fun (v : FinVarWord d) (m : ℕ) =>
      @List.idxOf (Fin d ⊕ ℕ) instBEqOfDecidableEq (Sum.inr m) v :=
    (Primrec.list_idxOf.comp (Primrec.sumInr.comp Primrec.snd) Primrec.fst).to₂
  refine h1.of_eq fun v m => ?_
  have hbeq : (instBEqOfDecidableEq : BEq (Fin d ⊕ ℕ)) = Sum.instBEq := by
    ext x y; exact Bool.eq_iff_iff.mpr
      ((@beq_iff_eq _ instBEqOfDecidableEq _ x y).trans (@beq_iff_eq _ Sum.instBEq _ x y).symm)
  rw [firstOccFin_def, hbeq]

private def isValidGeomB {d : ℕ} (L j : ℕ) (v u : FinVarWord d) (a : List (Fin d)) : Bool :=
  let vhat := v ++ [Sum.inr j]
  decide (a.length = L) && decide (vhat.length ≤ u.length ∧ u.take vhat.length = vhat) &&
    decide (sortedVarsFin u = List.range (j + 1)) &&
    decide (∀ m ∈ List.range j, firstOccFin u m < firstOccFin u (m + 1))

private theorem isValidGeomB_eq_true_iff {d : ℕ} {L j : ℕ} {v u : FinVarWord d}
    {a : List (Fin d)} : isValidGeomB L j v u a = true ↔ a.length = L ∧ (v ++ [Sum.inr j]) <+: u ∧
      occurringVarsFin u = Finset.range (j + 1) ∧ IsVarOrderedFin u := by
  simp only [isValidGeomB, Bool.and_eq_true, decide_eq_true_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨ha, _, htake⟩, hsort⟩, hstep⟩
    have hr : occurringVarsFin u = Finset.range (j + 1) := by
      ext m
      rw [mem_occurringVarsFin, ← mem_sortedVarsFin, hsort, List.mem_range, Finset.mem_range]
    have hmono : ∀ a b, b < j + 1 → a < b → firstOccFin u a < firstOccFin u b := by
      intro a b; induction b with
      | zero => intro _ hab; omega
      | succ b ih =>
        intro hb hab; rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt' | rfl
        · exact (ih (by omega) hlt').trans (hstep b (List.mem_range.mpr (by omega)))
        · exact hstep a (List.mem_range.mpr (by omega))
    refine ⟨ha, htake ▸ List.take_prefix _ _, hr, isVarOrderedFin_intro fun m₁ m₂ _ hm₂ hlt => ?_⟩
    exact hmono m₁ m₂ (Finset.mem_range.mp (hr ▸ mem_occurringVarsFin.mpr hm₂)) hlt
  · rintro ⟨ha, ⟨w, rfl⟩, hr, hord⟩
    refine ⟨⟨⟨ha, by simp, List.take_left⟩, sortedVarsFin_of_occurringVarsFin_eq_range hr⟩,
      fun m hm => ?_⟩
    have hm_lt : m < j := List.mem_range.mp hm
    exact hord.lt (mem_occurringVarsFin.mp (hr.symm ▸ Finset.mem_range.mpr (by omega)))
      (mem_occurringVarsFin.mp (hr.symm ▸ Finset.mem_range.mpr (by omega))) (Nat.lt_succ_self m)

private theorem primrec₂_isValidGeomB {d : ℕ} :
    Primrec₂ fun (p : ℕ × ℕ × FinVarWord d) (q : FinVarWord d × List (Fin d)) =>
      isValidGeomB p.1 p.2.1 p.2.2 q.1 q.2 := by
  let Dom := (ℕ × ℕ × FinVarWord d) × (FinVarWord d × List (Fin d))
  have hL : Primrec fun x : Dom => x.1.1 := Primrec.fst.comp Primrec.fst
  have hj : Primrec fun x : Dom => x.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hv : Primrec fun x : Dom => x.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hu : Primrec fun x : Dom => x.2.1 := Primrec.fst.comp Primrec.snd
  have ha : Primrec fun x : Dom => x.2.2 := Primrec.snd.comp Primrec.snd
  have hvhat := Primrec.list_concat.comp hv (Primrec.sumInr.comp hj)
  have hc1 := (Primrec.eq.comp (Primrec.list_length.comp ha) hL).decide
  have hc2 :=
    ((Primrec.nat_le.comp (Primrec.list_length.comp hvhat) (Primrec.list_length.comp hu)).and
      (Primrec.eq.comp (Primrec.list_take.comp (Primrec.list_length.comp hvhat) hu) hvhat)).decide
  have hc3 := (Primrec.eq.comp (primrec_sortedVarsFin.comp hu)
    (Primrec.list_range.comp (Primrec.succ.comp hj))).decide
  have hrel : PrimrecRel fun (m : ℕ) (u : FinVarWord d) =>
      firstOccFin u m < firstOccFin u (m + 1) :=
    Primrec.nat_lt.comp (primrec₂_firstOccFin.comp Primrec.snd Primrec.fst)
      (primrec₂_firstOccFin.comp Primrec.snd (Primrec.succ.comp Primrec.fst))
  have hc4 := (hrel.forall_mem_list.comp (Primrec.list_range.comp hj) hu).decide
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3) hc4).to₂

private def isMonoCube {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k)
    (w : FinVarWord d) (n : ℕ) : Bool :=
  let col0 := c (evalFin w (List.replicate n ⟨0, hd⟩))
  decide (∀ col ∈ (allTuples d n).map (fun b => c (evalFin w b)), col = col0)
private theorem computableIn₂_isMonoCube {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k) :
    ComputableIn₂ {coloringOracle c} (isMonoCube hd c) := by
  have hc_oracle := computableIn_self_coloringOracle c
  have hcol0 : ComputableIn {coloringOracle c} (fun p : FinVarWord d × ℕ =>
      c (evalFin p.1 (List.replicate p.2 ⟨0, hd⟩))) :=
    hc_oracle.comp (primrec₂_evalFin.computableIn.comp
      (ComputableIn.fst.pair ((primrec_list_replicate ⟨0, hd⟩).comp Primrec.snd).computableIn))
  have hts : ComputableIn {coloringOracle c} (fun p : FinVarWord d × ℕ => allTuples d p.2) :=
    ((primrec_allTuples d).comp Primrec.snd).computableIn
  have heval_b : ComputableIn₂ {coloringOracle c}
      (fun (p : FinVarWord d × ℕ) (b : List (Fin d)) => c (evalFin p.1 b)) :=
    hc_oracle.comp (primrec₂_evalFin.computableIn.comp
      ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd))
  have hall_eq : Primrec fun q : List (Fin k) × Fin k => decide (∀ col ∈ q.1, col = q.2) :=
    (Primrec.eq.forall_mem_list.comp Primrec.fst Primrec.snd).decide
  exact hall_eq.computableIn.comp ((computableIn_list_map [] hts heval_b).pair hcol0)

private def isValidStepB {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k)
    (L j : ℕ) (v u : FinVarWord d) (a : List (Fin d)) : Bool :=
  isValidGeomB L j v u a && isMonoCube hd c (replacePrefix a u) (j + 1)
private theorem isValidStepB_eq_true_iff {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k)
    {L j : ℕ} {v u : FinVarWord d} {a : List (Fin d)} :
    isValidStepB hd c L j v u a = true ↔
      a.length = L ∧ (v ++ [Sum.inr j]) <+: u ∧
      occurringVarsFin u = Finset.range (j + 1) ∧ IsVarOrderedFin u ∧
      ∀ b₁ b₂ : List (Fin d), b₁.length = j + 1 → b₂.length = j + 1 →
        c (evalFin (replacePrefix a u) b₁) = c (evalFin (replacePrefix a u) b₂) := by
  simp only [isValidStepB, isMonoCube, Bool.and_eq_true, isValidGeomB_eq_true_iff,
    decide_eq_true_eq, List.mem_map, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun hall b₁ b₂ hb₁ hb₂ =>
      (hall (c (evalFin (replacePrefix a u) b₁)) ⟨b₁, mem_allTuples.mpr hb₁, rfl⟩).trans
        (hall (c (evalFin (replacePrefix a u) b₂)) ⟨b₂, mem_allTuples.mpr hb₂, rfl⟩).symm,
      fun hmono _ ⟨b, hb, hcol⟩ => hcol ▸ hmono b _ (mem_allTuples.mp hb) List.length_replicate⟩

private def entryBound {d : ℕ} (st : List (FinVarWord d × ℕ)) : ℕ → ℕ
  | 0 => 0 | r + 1 => match st[r]? with | some (vPrev, _) => vPrev.length + 1 | none => 0
private theorem primrec₂_entryBound {d : ℕ} : Primrec₂ (entryBound (d := d)) := by
  have hget : Primrec fun q : List (FinVarWord d × ℕ) × ℕ => q.1[q.2]? :=
    Primrec.list_getElem?.comp Primrec.fst Primrec.snd
  have hsome : Primrec₂ fun (_ : List (FinVarWord d × ℕ) × ℕ) (p : FinVarWord d × ℕ) =>
      p.1.length + 1 :=
    (Primrec.succ.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))).to₂
  have hpos := (Primrec.option_casesOn hget (Primrec.const 0) hsome).to₂
  refine (Primrec.nat_casesOn Primrec.snd (Primrec.const 0)
    (hpos.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂.of_eq fun st r => ?_
  cases r with | zero => rfl | succ r => dsimp only [entryBound]; cases st[r]? <;> rfl
private theorem entryBound_append_of_le {d : ℕ} (st₁ st₂ : List (FinVarWord d × ℕ)) {r : ℕ}
    (hr : r ≤ st₁.length) : entryBound (st₁ ++ st₂) r = entryBound st₁ r := by
  cases r with
  | zero => rfl
  | succ r => simp only [entryBound, List.getElem?_append_left (Nat.lt_of_succ_le hr)]

private def appendDefaults {d : ℕ} (z0 : Fin d) (pref : List (FinVarWord d × ℕ)) :
    ℕ → List (FinVarWord d × ℕ)
  | 0 => pref
  | m + 1 => let prev := appendDefaults z0 pref m
    prev ++ [(List.replicate (entryBound prev prev.length) (Sum.inl z0), 0)]
private theorem primrec₂_appendDefaults {d : ℕ} (z0 : Fin d) : Primrec₂ (appendDefaults z0) := by
  have hprev := Primrec.snd.comp (Primrec.snd (α := List (FinVarWord d × ℕ))
    (β := ℕ × List (FinVarWord d × ℕ)))
  have hlen := primrec₂_entryBound.comp hprev (Primrec.list_length.comp hprev)
  have hrep :=
    ((primrec_list_replicate (Sum.inl z0 : VarSym d)).comp hlen).pair (Primrec.const 0)
  refine (Primrec.nat_rec Primrec.id (Primrec.list_concat.comp hprev hrep).to₂).of_eq
    fun pref m => ?_
  induction m with | zero => rfl | succ m ih => dsimp only [id] at ih ⊢; rw [ih]; rfl
private theorem length_appendDefaults {d : ℕ} (z0 : Fin d) (pref : List (FinVarWord d × ℕ))
    (m : ℕ) : (appendDefaults z0 pref m).length = pref.length + m := by
  induction m with
  | zero => simp [appendDefaults] | succ m ih => simp [appendDefaults, ih, Nat.add_assoc]
private theorem prefix_appendDefaults {d : ℕ} (z0 : Fin d) (pref : List (FinVarWord d × ℕ))
    (m : ℕ) : pref <+: appendDefaults z0 pref m := by
  induction m with
  | zero => exact List.prefix_refl _ | succ m ih => exact ih.trans (List.prefix_append _ _)

private def candInfo {d : ℕ} (st' : List (FinVarWord d × ℕ)) (p : ℕ × ℕ) :
    Bool × (FinVarWord d × ℕ) :=
  match st'[p.1]?, Encodable.decode (α := FinVarWord d × List (Fin d)) p.2 with
  | some (v, j), some (u, a) =>
    (isValidGeomB (entryBound st' p.1) j v u a, (replacePrefix a u, j + 1))
  | _, _ => (false, ([], 0))
private def checkCand {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k)
    (st' : List (FinVarWord d × ℕ)) (p : ℕ × ℕ) : Bool :=
  match st'[p.1]?, Encodable.decode (α := FinVarWord d × List (Fin d)) p.2 with
  | some (v, j), some (u, a) => isValidStepB hd c (entryBound st' p.1) j v u a
  | _, _ => false
private theorem primrec₂_candInfo {d : ℕ} : Primrec₂ (candInfo (d := d)) := by
  let Dom := List (FinVarWord d × ℕ) × (ℕ × ℕ)
  have hp1_nat : Primrec fun q : Dom => q.2.1 := Primrec.fst.comp Primrec.snd
  have hp2_nat : Primrec fun q : Dom => q.2.2 := Primrec.snd.comp Primrec.snd
  have hget1 := Primrec.list_getElem?.comp Primrec.fst hp1_nat
  have hdec2 := (Primrec.decode (α := FinVarWord d × List (Fin d))).comp hp2_nat
  have hL := primrec₂_entryBound.comp Primrec.fst hp1_nat
  have hp1 := Primrec.option_getD.comp hget1 (Primrec.const (([], 0) : FinVarWord d × ℕ))
  have hp2 := Primrec.option_getD.comp hdec2
    (Primrec.const (([], []) : FinVarWord d × List (Fin d)))
  have hboth := Primrec.and.comp (Primrec.option_isSome.comp hget1)
    (Primrec.option_isSome.comp hdec2)
  have hgeom := primrec₂_isValidGeomB.comp
    (hL.pair ((Primrec.snd.comp hp1).pair (Primrec.fst.comp hp1))) hp2
  have hargs := (primrec₂_replacePrefix.comp (Primrec.snd.comp hp2) (Primrec.fst.comp hp2)).pair
    (Primrec.succ.comp (Primrec.snd.comp hp1))
  refine (Primrec.ite (Primrec.eq.comp hboth (Primrec.const true)) (hgeom.pair hargs)
    (Primrec.const (false, ([], 0)))).to₂.of_eq fun st' p => ?_
  dsimp only [candInfo]; cases st'[p.1]? with
  | none => simp
  | some _ => cases Encodable.decode (α := FinVarWord d × List (Fin d)) p.2 <;> simp
private theorem computableIn₂_checkCand {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k) :
    ComputableIn₂ {coloringOracle c} (checkCand hd c) := by
  have hmono := (computableIn₂_isMonoCube hd c).comp
    (Primrec.snd.comp primrec₂_candInfo).computableIn
  refine RecursiveIn.of_eq
    (Primrec.and.computableIn.comp ((Primrec.fst.comp primrec₂_candInfo).computableIn.pair hmono))
    fun ⟨st', p⟩ => congrArg Part.some ?_
  dsimp only [checkCand, candInfo, isValidStepB]; cases st'[p.1]? with
  | none => simp
  | some _ => cases Encodable.decode (α := FinVarWord d × List (Fin d)) p.2 <;> simp

private def applyStepChoice {d : ℕ} (z0 : Fin d) (t : ℕ) (st' : List (FinVarWord d × ℕ))
    (flags : List Bool) : List (FinVarWord d × ℕ) :=
  let M := (t + 1) * (t + 1); let best := flags.idxOf true
  if best < M then
    let r := best / (t + 1); let e := best % (t + 1)
    match st'[r]?, Encodable.decode (α := FinVarWord d × List (Fin d)) e with
    | some (_, j), some (u, _) => appendDefaults z0 (st'.take r ++ [(u, j + 1)]) (t + 1 - r)
    | _, _ => st'
  else st'
private theorem primrec_applyStepChoice {d : ℕ} (z0 : Fin d) :
    Primrec fun q : (ℕ × List (FinVarWord d × ℕ)) × List Bool =>
      applyStepChoice z0 q.1.1 q.1.2 q.2 := by
  let Dom := (ℕ × List (FinVarWord d × ℕ)) × List Bool
  have ht1 : Primrec fun q : Dom => q.1.1 + 1 := Primrec.succ.comp (Primrec.fst.comp Primrec.fst)
  have hst' : Primrec fun q : Dom => q.1.2 := Primrec.snd.comp Primrec.fst
  have hM := Primrec.nat_mul.comp ht1 ht1
  have hbest : Primrec fun q : Dom => q.2.idxOf true :=
    Primrec.list_idxOf.comp (Primrec.const true) Primrec.snd
  have hr := Primrec.nat_div.comp hbest ht1; have he := Primrec.nat_mod.comp hbest ht1
  have hget_r := Primrec.list_getElem?.comp hst' hr
  have hdec_e := (Primrec.decode (α := FinVarWord d × List (Fin d))).comp he
  have hp1 := Primrec.option_getD.comp hget_r (Primrec.const (([], 0) : FinVarWord d × ℕ))
  have hp2 := Primrec.option_getD.comp hdec_e
    (Primrec.const (([], []) : FinVarWord d × List (Fin d)))
  have hupd := (primrec₂_appendDefaults z0).comp
    (Primrec.list_concat.comp (Primrec.list_take.comp hr hst')
      ((Primrec.fst.comp hp2).pair (Primrec.succ.comp (Primrec.snd.comp hp1))))
    (Primrec.nat_sub.comp ht1 hr)
  have hcond := Primrec.and.comp
    (Primrec.and.comp (Primrec.nat_lt.comp hbest hM).decide (Primrec.option_isSome.comp hget_r))
    (Primrec.option_isSome.comp hdec_e)
  refine (Primrec.ite (Primrec.eq.comp hcond (Primrec.const true)) hupd hst').of_eq fun q => ?_
  dsimp only [applyStepChoice]
  by_cases hlt : q.2.idxOf true < (q.1.1 + 1) * (q.1.1 + 1)
  · simp only [hlt, decide_true, Bool.true_and, ↓reduceIte]
    cases q.1.2[q.2.idxOf true / (q.1.1 + 1)]? with
    | none => simp
    | some _ =>
      cases Encodable.decode (α := FinVarWord d × List (Fin d))
          (q.2.idxOf true % (q.1.1 + 1)) <;> simp
  · simp [hlt]

private def stepState {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k) (t : ℕ)
    (st : List (FinVarWord d × ℕ)) : List (FinVarWord d × ℕ) :=
  let z0 : Fin d := ⟨0, hd⟩; let st' := appendDefaults z0 st 1; let M := (t + 1) * (t + 1)
  applyStepChoice z0 t st'
    ((List.range M).map (fun idx => checkCand hd c st' (idx / (t + 1), idx % (t + 1))))
private def decodeStepInput {d : ℕ} (code : ℕ) : ℕ × List (FinVarWord d × ℕ) :=
  (Encodable.decode (α := ℕ × List (FinVarWord d × ℕ)) code).getD (0, [])
private theorem primrec_decodeStepInput {d : ℕ} : Primrec (decodeStepInput (d := d)) :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const (0, []))
private theorem computableIn₂_stepState {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k) :
    ComputableIn₂ {coloringOracle c} (stepState hd c) := by
  let z0 : Fin d := ⟨0, hd⟩
  have hs : Primrec fun q : ℕ × ℕ => decodeStepInput (d := d) q.1 :=
    (primrec_decodeStepInput (d := d)).comp Primrec.fst
  have hargs :=
    ((primrec₂_appendDefaults z0).comp (Primrec.snd.comp hs) (Primrec.const 1)).pair
      ((Primrec.nat_div.comp Primrec.snd (Primrec.succ.comp (Primrec.fst.comp hs))).pair
        (Primrec.nat_mod.comp Primrec.snd (Primrec.succ.comp (Primrec.fst.comp hs))))
  have hcand_nat : ComputableIn₂ {coloringOracle c} fun (code idx : ℕ) =>
      checkCand hd c (appendDefaults z0 (decodeStepInput (d := d) code).2 1)
        (idx / ((decodeStepInput (d := d) code).1 + 1),
          idx % ((decodeStepInput (d := d) code).1 + 1)) :=
    RecursiveIn.of_eq ((computableIn₂_checkCand hd c).comp hargs.computableIn) fun ⟨_, _⟩ => rfl
  have ht1 := Primrec.succ.comp (Primrec.fst.comp (primrec_decodeStepInput (d := d)))
  have hflags := ((ComputableIn₂.list_range_map hcand_nat).comp
    (ComputableIn.id.pair (Primrec.nat_mul.comp ht1 ht1).computableIn)).comp
    (Primrec.encode (α := ℕ × List (FinVarWord d × ℕ))).computableIn
  have hhead : Primrec fun s : ℕ × List (FinVarWord d × ℕ) => (s.1, appendDefaults z0 s.2 1) :=
    Primrec.fst.pair ((primrec₂_appendDefaults z0).comp Primrec.snd (Primrec.const 1))
  refine RecursiveIn.of_eq
    ((primrec_applyStepChoice z0).computableIn.comp (hhead.computableIn.pair hflags))
    fun ⟨t, st⟩ => congrArg Part.some ?_
  have hdec : decodeStepInput (d := d) (Encodable.encode (t, st)) = (t, st) := by
    rw [decodeStepInput, Encodable.encodek]; rfl
  dsimp only [id, stepState]; rw [hdec]

private def state {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k) : ℕ → List (FinVarWord d × ℕ)
  | 0 => [([], 0)] | t + 1 => stepState hd c t (state hd c t)
private theorem computableIn_state {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k) :
    ComputableIn {coloringOracle c} (state hd c) := by
  have hstep : ComputableIn₂ {coloringOracle c}
      (fun (_ : ℕ) (q : ℕ × List (FinVarWord d × ℕ)) => stepState hd c q.1 q.2) :=
    (computableIn₂_stepState hd c).comp ComputableIn.snd
  refine RecursiveIn.of_eq
    (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const [([], 0)]) hstep)
    fun t => congrArg Part.some ?_
  induction t with | zero => rfl | succ t ih => dsimp only [id] at ih ⊢; rw [ih]; rfl
private def stateAt {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k) (t r : ℕ) : FinVarWord d × ℕ :=
  (state hd c t).getD r ([], 0)
private def approxSeq {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k) (t r : ℕ) : ℕ :=
  (stateAt hd c t r).2 + 1
private theorem computableIn₂_approxSeq {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k) :
    ComputableIn₂ {coloringOracle c} (approxSeq hd c) :=
  RecursiveIn.of_eq ((Primrec.succ.comp Primrec.snd).computableIn.comp
    ((Primrec.list_getD (([], 0) : FinVarWord d × ℕ)).computableIn.comp
      (((computableIn_state hd c).comp ComputableIn.fst).pair ComputableIn.snd)))
    fun ⟨_, _⟩ => rfl

/-! ### State invariants and priority-step semantics -/
private theorem firstOccFin_of_prefix_of_occurs {d : ℕ} {w u : FinVarWord d} (hpref : w <+: u)
    {m : ℕ} (hm : varOccursFin w m) : firstOccFin u m = firstOccFin w m := by
  obtain ⟨tail, rfl⟩ := hpref; have hfw := firstOccFin_lt_length hm
  have hfu : firstOccFin w m < (w ++ tail).length := by simp only [List.length_append]; omega
  have hget_u : (w ++ tail)[firstOccFin w m]'hfu = Sum.inr m := by
    rw [List.getElem_append_left hfw]; exact getElem_firstOccFin hm
  refine le_antisymm (firstOccFin_le_of_mem_varPosFin (varPosFin_intro hfu hget_u)) ?_
  by_contra! hlt; have hf := firstOccFin_mem_varPosFin (varOccursFin_intro hfu hget_u)
  have hfget := varPosFin_getElem hf
  rw [show (w ++ tail)[firstOccFin (w ++ tail) m]'(varPosFin_lt_length hf) =
      w[firstOccFin (w ++ tail) m]'(hlt.trans hfw) from List.getElem_append_left _] at hfget
  exact hlt.not_ge (firstOccFin_le_of_mem_varPosFin (varPosFin_intro (hlt.trans hfw) hfget))
private theorem firstOccFin_concat_of_not_occurs {d : ℕ} {v : FinVarWord d} {j : ℕ}
    (hj : ¬ varOccursFin v j) : firstOccFin (v ++ [Sum.inr j]) j = v.length := by
  have hlt_u : v.length < (v ++ [Sum.inr j]).length := by simp
  have hget_j : (v ++ [Sum.inr j])[v.length]'hlt_u = Sum.inr j := by simp
  refine le_antisymm (firstOccFin_le_of_mem_varPosFin (varPosFin_intro hlt_u hget_j)) ?_
  by_contra! hlt; have hf := firstOccFin_mem_varPosFin (varOccursFin_intro hlt_u hget_j)
  have hfget := varPosFin_getElem hf
  rw [show (v ++ [Sum.inr j])[firstOccFin (v ++ [Sum.inr j]) j]'(varPosFin_lt_length hf) =
      v[firstOccFin (v ++ [Sum.inr j]) j]'hlt from List.getElem_append_left hlt] at hfget
  exact hj (varOccursFin_intro hlt hfget)
private structure GoodEntry {d : ℕ} (z0 : Fin d) (L : ℕ) (v : FinVarWord d) (j : ℕ) : Prop where
  le_len : L ≤ v.length
  take_eq : v.take L = List.replicate L (Sum.inl z0)
  occ_eq : occurringVarsFin v = Finset.range j
  var_ord : IsVarOrderedFin v
private theorem goodEntry_replicate {d : ℕ} (z0 : Fin d) (L : ℕ) :
    GoodEntry z0 L (List.replicate L (Sum.inl z0)) 0 := by
  have hno : ∀ m, ¬ varOccursFin (List.replicate L (Sum.inl z0 : VarSym d)) m :=
    fun m hm => by simp [varOccursFin_iff_mem] at hm
  refine ⟨by simp, by simp, ?_, isVarOrderedFin_intro fun m _ hm => (hno m hm).elim⟩
  ext m; simp only [mem_occurringVarsFin, Finset.mem_range, not_lt_zero, iff_false]; exact hno m
private theorem GoodEntry.getElem_lt {d : ℕ} {z0 : Fin d} {L j : ℕ} {v : FinVarWord d}
    (hg : GoodEntry z0 L v j) {t : ℕ} (ht : t < L) :
    v[t]'(ht.trans_le hg.le_len) = Sum.inl z0 := by
  have htk : (v.take L)[t]'(by simp [hg.le_len, ht]) = v[t]'(ht.trans_le hg.le_len) :=
    List.getElem_take
  rw [← htk]; simp [hg.take_eq]
private theorem GoodEntry.no_var_lt {d : ℕ} {z0 : Fin d} {L j : ℕ} {v : FinVarWord d}
    (hg : GoodEntry z0 L v j) : ∀ t (ht : t < L) m, v[t]'(ht.trans_le hg.le_len) ≠ Sum.inr m := by
  intro t ht m; rw [hg.getElem_lt ht]; simp
private theorem GoodEntry.not_occurs_self {d : ℕ} {z0 : Fin d} {L j : ℕ} {v : FinVarWord d}
    (hg : GoodEntry z0 L v j) : ¬ varOccursFin v j := fun h => by
  have := mem_occurringVarsFin.mpr h; rw [hg.occ_eq, Finset.mem_range] at this; omega
private theorem GoodEntry.step {d : ℕ} {z0 : Fin d} {L j : ℕ} {v u : FinVarWord d}
    (hg : GoodEntry z0 L v j) (hpref : (v ++ [Sum.inr j]) <+: u)
    (hocc : occurringVarsFin u = Finset.range (j + 1)) (hord : IsVarOrderedFin u) :
    GoodEntry z0 L u (j + 1) ∧ firstOccFin u j = v.length := by
  have ⟨w, hwu⟩ := hpref
  have hlen : L ≤ u.length := by
    rw [← hwu]; have := hg.le_len; simp only [List.length_append, List.length_singleton]; omega
  have htake : u.take L = List.replicate L (Sum.inl z0) := by
    rw [← hwu, List.append_assoc, List.take_append_of_le_length hg.le_len]; exact hg.take_eq
  refine ⟨⟨hlen, htake, hocc, hord⟩, ?_⟩
  rw [firstOccFin_of_prefix_of_occurs hpref (varOccursFin_iff_mem.mpr (by simp))]
  exact firstOccFin_concat_of_not_occurs hg.not_occurs_self
private theorem GoodEntry.concat_inr {d : ℕ} {z0 : Fin d} {L j : ℕ} {v : FinVarWord d}
    (hg : GoodEntry z0 L v j) : GoodEntry z0 L (v ++ [Sum.inr j]) (j + 1) := by
  let vHat := v ++ [Sum.inr j]
  have hocc : occurringVarsFin vHat = Finset.range (j + 1) := by
    ext m; rw [mem_occurringVarsFin, Finset.mem_range, varOccursFin_iff_mem]
    simp only [vHat, List.mem_append, List.mem_singleton, Sum.inr.injEq]
    rw [← varOccursFin_iff_mem, ← mem_occurringVarsFin, hg.occ_eq, Finset.mem_range]; omega
  refine (hg.step (List.prefix_refl _) hocc (isVarOrderedFin_intro fun m₁ m₂ _ hm₂ hlt => ?_)).1
  have hm₂_lt : m₂ < j + 1 := Finset.mem_range.mp (hocc ▸ mem_occurringVarsFin.mpr hm₂)
  have hm₁_occ : varOccursFin v m₁ :=
    mem_occurringVarsFin.mp (hg.occ_eq.symm ▸ Finset.mem_range.mpr (by omega))
  rw [firstOccFin_of_prefix_of_occurs (List.prefix_append _ _) hm₁_occ]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm₂_lt with hm₂_v | rfl
  · have hm₂_occ : varOccursFin v m₂ :=
      mem_occurringVarsFin.mp (hg.occ_eq.symm ▸ Finset.mem_range.mpr hm₂_v)
    rw [firstOccFin_of_prefix_of_occurs (List.prefix_append _ _) hm₂_occ]
    exact hg.var_ord.lt hm₁_occ hm₂_occ hlt
  · rw [firstOccFin_concat_of_not_occurs hg.not_occurs_self]; exact firstOccFin_lt_length hm₁_occ
private def StateInv {d : ℕ} (z0 : Fin d) (st : List (FinVarWord d × ℕ)) : Prop :=
  ∀ r (hr : r < st.length), GoodEntry z0 (entryBound st r) (st[r]'hr).1 (st[r]'hr).2
private theorem stateInv_appendDefaults {d : ℕ} {z0 : Fin d} {pref : List (FinVarWord d × ℕ)}
    (hinv : StateInv z0 pref) (m : ℕ) : StateInv z0 (appendDefaults z0 pref m) := by
  induction m with
  | zero => exact hinv
  | succ m ih =>
    dsimp only [appendDefaults]; set prev := appendDefaults z0 pref m
    intro r hr; rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hr : r < prev.length + 1) with
      hlt | rfl
    · rw [entryBound_append_of_le prev _ hlt.le, List.getElem_append_left hlt]; exact ih r hlt
    · rw [entryBound_append_of_le prev _ le_rfl, List.getElem_append_right le_rfl]
      simpa using goodEntry_replicate z0 (entryBound prev prev.length)
private theorem getD_appendDefaults_of_lt {d : ℕ} (z0 : Fin d) (pref : List (FinVarWord d × ℕ))
    (m : ℕ) {i : ℕ} (hi : i < pref.length) :
    (appendDefaults z0 pref m).getD i ([], 0) = pref[i]'hi := by
  obtain ⟨_, htl⟩ := prefix_appendDefaults z0 pref m
  rw [← htl, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    List.getElem?_eq_getElem hi, Option.getD_some]
private theorem update_props {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k) {t r : ℕ}
    {st' : List (FinVarWord d × ℕ)} (hlen' : st'.length = t + 2) (hinv' : StateInv ⟨0, hd⟩ st')
    (hr_lt : r < t + 1) {u : FinVarWord d} {a : List (Fin d)}
    (hvalid : isValidStepB hd c (entryBound st' r) (st'[r]'(by omega)).2
      (st'[r]'(by omega)).1 u a = true) :
    let z0 : Fin d := ⟨0, hd⟩
    let res := appendDefaults z0 (st'.take r ++ [(u, (st'[r]'(by omega)).2 + 1)]) (t + 1 - r)
    res.length = t + 2 ∧ StateInv z0 res ∧ res.getD r ([], 0) = (u, (st'[r]'(by omega)).2 + 1) ∧
      ∀ i (hi : i < r), res.getD i ([], 0) = st'[i]'(by omega) := by
  let z0 : Fin d := ⟨0, hd⟩; have hr_st' : r < st'.length := by omega
  obtain ⟨_, hpref, hocc, hord, _⟩ := (isValidStepB_eq_true_iff hd c).mp hvalid
  have hgu := ((hinv' r hr_st').step hpref hocc hord).1
  let pref := st'.take r ++ [(u, (st'[r]'hr_st').2 + 1)]
  have htake_len : (st'.take r).length = r := List.length_take_of_le hr_st'.le
  have hpref_len : pref.length = r + 1 := by simp [pref, htake_len]
  have heb_eq : ∀ i ≤ r, entryBound pref i = entryBound st' i := fun i hi => by
    have hi' : i ≤ (st'.take r).length := by omega
    have h2 := entryBound_append_of_le (st'.take r) (st'.drop r) hi'
    rw [List.take_append_drop] at h2
    exact (entryBound_append_of_le (st'.take r) _ hi').trans h2.symm
  have hpref_inv : StateInv z0 pref := fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hpref_len ▸ hi) with hi_lt | rfl
    · rw [heb_eq i hi_lt.le, show pref[i]'hi = st'[i]'(hi_lt.trans hr_st') by
        simp [pref, List.getElem_append_left (show i < (st'.take r).length by omega)]]
      exact hinv' i (hi_lt.trans hr_st')
    · rw [heb_eq i le_rfl, show pref[i]'hi = (u, (st'[i]'hr_st').2 + 1) by simp [pref, htake_len]]
      exact hgu
  refine ⟨by rw [length_appendDefaults, hpref_len]; omega, stateInv_appendDefaults hpref_inv _,
    ?_, fun i hi => ?_⟩
  · rw [getD_appendDefaults_of_lt z0 pref _ (by omega)]; simp [pref, htake_len]
  · rw [getD_appendDefaults_of_lt z0 pref _ (by omega)]
    dsimp only [pref]; rw [List.getElem_append_left (by omega), List.getElem_take]
private theorem stepState_spec {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k) {t : ℕ}
    {st : List (FinVarWord d × ℕ)} (hst_len : st.length = t + 1)
    (hst_inv : StateInv ⟨0, hd⟩ st) :
    let res := stepState hd c t st
    (res.length = t + 2 ∧ StateInv ⟨0, hd⟩ res) ∧ ∀ r (hrt : r ≤ t),
      (∀ s (hs : s < r), res.getD s ([], 0) = st[s]'(by omega)) →
      let L := entryBound st r; let vj := st[r]'(by omega)
      (res.getD r ([], 0) = vj ∧ ∀ e ≤ t, ∀ u a, Encodable.decode e = some (u, a) →
        isValidStepB hd c L vj.2 vj.1 u a = false) ∨
      (∃ u a, res.getD r ([], 0) = (u, vj.2 + 1) ∧ isValidStepB hd c L vj.2 vj.1 u a = true) := by
  let z0 : Fin d := ⟨0, hd⟩; let st' := appendDefaults z0 st 1
  have hst'_len : st'.length = t + 2 := by rw [length_appendDefaults, hst_len]
  have hinv' : StateInv z0 st' := stateInv_appendDefaults hst_inv 1
  have hst'_eq : ∀ i (hi : i ≤ t), st'[i]'(by omega) = st[i]'(by omega) := fun i hi =>
    List.getElem_append_left (by change i < st.length; omega)
  have heb_eq : ∀ i ≤ t + 1, entryBound st' i = entryBound st i := fun i hi =>
    entryBound_append_of_le st _ (by omega)
  let M := (t + 1) * (t + 1)
  let flags := (List.range M).map (fun idx => checkCand hd c st' (idx / (t + 1), idx % (t + 1)))
  have hflags_len : flags.length = M := by simp [flags]
  let best := flags.idxOf true
  have hflag_false : ∀ r (hrt : r ≤ t) e, e ≤ t → ∀ u a, Encodable.decode e = some (u, a) →
      r * (t + 1) + e < best → isValidStepB hd c (entryBound st r)
        (st[r]'(by omega)).2 (st[r]'(by omega)).1 u a = false := by
    intro r hrt e he u a hdec hidx_lt; let idx := r * (t + 1) + e
    have hidx_M : idx < M := lt_of_lt_of_le (by dsimp [idx]; rw [Nat.succ_mul]; omega)
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ hrt))
    have hidx_len : idx < flags.length := hflags_len ▸ hidx_M
    have hfalse : flags[idx]'hidx_len = false := Bool.eq_false_iff.mpr fun htr => by
      have hmem : true ∈ flags := htr ▸ List.getElem_mem hidx_len
      have htk : true ∈ flags.take (idx + 1) := List.mem_take_iff_getElem.mpr ⟨idx, by omega, htr⟩
      have := (List.mem_take_iff_idxOf_lt hmem).mp htk; omega
    have hdiv : idx / (t + 1) = r := by
      rw [show idx = e + r * (t + 1) by dsimp [idx]; omega,
        Nat.add_mul_div_right _ _ (Nat.succ_pos t), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod : idx % (t + 1) = e := by
      rw [show idx = e + r * (t + 1) by dsimp [idx]; omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simpa only [flags, List.getElem_map, List.getElem_range, hdiv, hmod, checkCand,
      List.getElem?_eq_getElem (show r < st'.length by omega), hdec, heb_eq r (by omega),
      hst'_eq r hrt] using hfalse
  by_cases hlt : best < M
  · have hlt_len : best < flags.length := hflags_len ▸ hlt
    have htrue : flags[best]'hlt_len = true := List.getElem_idxOf hlt_len
    simp only [flags, List.getElem_map, List.getElem_range] at htrue
    let r' := best / (t + 1); let e' := best % (t + 1)
    have hr'_lt : r' < t + 1 := Nat.div_lt_of_lt_mul (by simpa [M, Nat.mul_comm] using hlt)
    have hr'_st' : r' < st'.length := by omega
    change checkCand hd c st' (r', e') = true at htrue
    rw [checkCand, List.getElem?_eq_getElem hr'_st'] at htrue
    cases hdec' : Encodable.decode (α := FinVarWord d × List (Fin d)) e' with
    | none => rw [hdec'] at htrue; cases htrue
    | some ua' =>
      rw [hdec'] at htrue; have hup := update_props hd c hst'_len hinv' hr'_lt htrue
      have hsucc_eq : stepState hd c t st =
          appendDefaults z0 (st'.take r' ++ [(ua'.1, (st'[r']'hr'_st').2 + 1)]) (t + 1 - r') := by
        change applyStepChoice z0 t st' flags = _
        dsimp only [applyStepChoice]; rw [ite_eq_left hlt]
        change (match st'[r']?, Encodable.decode (α := FinVarWord d × List (Fin d)) e' with
          | some (_, j), some (u, _) =>
            appendDefaults z0 (st'.take r' ++ [(u, j + 1)]) (t + 1 - r')
          | _, _ => st') = _
        rw [List.getElem?_eq_getElem hr'_st', hdec']
      refine ⟨by rw [hsucc_eq]; exact ⟨hup.1, hup.2.1⟩, fun r hrt hprev => ?_⟩
      have hget_r' : (stepState hd c t st).getD r' ([], 0) =
          (ua'.1, (st[r']'(by omega)).2 + 1) := by
        rw [hsucc_eq, hup.2.2.1, hst'_eq r' (by omega)]
      have hr'_ge : r ≤ r' := by
        by_contra! hlt_r
        have := congrArg Prod.snd ((hprev r' hlt_r).symm.trans hget_r'); dsimp only at this; omega
      rcases hr'_ge.eq_or_lt with rfl | hgt_r
      · exact Or.inr ⟨ua'.1, ua'.2, hget_r',
          by simpa [heb_eq r' (by omega), hst'_eq r' hrt] using htrue⟩
      · refine Or.inl ⟨by rw [hsucc_eq, hup.2.2.2 r hgt_r, hst'_eq r hrt],
          fun e he u a hdec => hflag_false r hrt e he u a hdec ?_⟩
        have hdm : r' * (t + 1) + e' = best := by
          simpa [r', e', Nat.mul_comm] using Nat.div_add_mod best (t + 1)
        have h1 : r * (t + 1) + e < (r + 1) * (t + 1) := by rw [Nat.succ_mul]; omega
        have h2 : (r + 1) * (t + 1) ≤ r' * (t + 1) := Nat.mul_le_mul_right _ hgt_r; omega
  · have hsucc_eq : stepState hd c t st = st' := by
      change applyStepChoice z0 t st' flags = st'
      dsimp only [applyStepChoice]; exact ite_eq_right hlt
    refine ⟨by rw [hsucc_eq]; exact ⟨hst'_len, hinv'⟩, fun r hrt _ => Or.inl ⟨?_, ?_⟩⟩
    · rw [hsucc_eq, getD_appendDefaults_of_lt z0 st 1 (by omega)]
    · intro e he u a hdec; refine hflag_false r hrt e he u a hdec ?_
      have h1 : r * (t + 1) + e < (r + 1) * (t + 1) := by rw [Nat.succ_mul]; omega
      have h2 : (r + 1) * (t + 1) ≤ M := Nat.mul_le_mul_right _ (Nat.succ_le_succ hrt); omega
private theorem state_length_and_inv {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k) (t : ℕ) :
    (state hd c t).length = t + 1 ∧ StateInv ⟨0, hd⟩ (state hd c t) := by
  induction t with
  | zero =>
    refine ⟨rfl, fun r hr => ?_⟩; have hr0 : r = 0 := by simpa [state] using hr
    subst hr0; simpa [state, entryBound] using goodEntry_replicate ⟨0, hd⟩ 0
  | succ t ih => exact (stepState_spec hd c ih.1 ih.2).1
private theorem length_state {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k) (t : ℕ) :
    (state hd c t).length = t + 1 := (state_length_and_inv hd c t).1
private theorem stateInv_state {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k) (t : ℕ) :
    StateInv ⟨0, hd⟩ (state hd c t) := (state_length_and_inv hd c t).2
private theorem stateAt_eq_getElem {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k)
    {t r : ℕ} (hrt : r ≤ t) :
    stateAt hd c t r = (state hd c t)[r]'(by rw [length_state]; omega) := by
  have hr : r < (state hd c t).length := by rw [length_state]; omega
  rw [stateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
private theorem goodEntry_stateAt {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k)
    {t r : ℕ} (hrt : r ≤ t) : GoodEntry ⟨0, hd⟩ (entryBound (state hd c t) r)
      (stateAt hd c t r).1 (stateAt hd c t r).2 := by
  rw [stateAt_eq_getElem hd c hrt]; exact stateInv_state hd c t r (by rw [length_state]; omega)
private theorem stepState_trichotomy {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k) {r t : ℕ}
    (hrt : r ≤ t) (hprev : ∀ s < r, stateAt hd c (t + 1) s = stateAt hd c t s) :
    let L := entryBound (state hd c t) r; let vj := stateAt hd c t r
    (stateAt hd c (t + 1) r = vj ∧ ∀ e ≤ t, ∀ u a, Encodable.decode e = some (u, a) →
      isValidStepB hd c L vj.2 vj.1 u a = false) ∨
    (∃ u a, stateAt hd c (t + 1) r = (u, vj.2 + 1) ∧
      isValidStepB hd c L vj.2 vj.1 u a = true) := by
  have hprev' : ∀ s (hs : s < r), (stepState hd c t (state hd c t)).getD s ([], 0) =
      (state hd c t)[s]'(by rw [length_state]; omega) := fun s hs => by
    rw [← stateAt_eq_getElem hd c (hs.le.trans hrt)]; exact hprev s hs
  have htri := (stepState_spec hd c (length_state hd c t) (stateInv_state hd c t)).2 r hrt hprev'
  dsimp only at htri ⊢; rw [stateAt_eq_getElem hd c hrt]; exact htri
/-! ### Stabilization of every greedy algorithm $\Phi_r^c$ -/
private def varSymRight {d : ℕ} : VarSym d → ℕ | Sum.inl _ => 0 | Sum.inr m => m
private theorem primrec_varSymRight {d : ℕ} : Primrec (varSymRight (d := d)) :=
  (Primrec.sumCasesOn Primrec.id (Primrec.const 0).to₂ Primrec.snd.to₂).of_eq fun s => by
    cases s <;> rfl
private theorem entryBound_const_of_prefix_const {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k)
    {r t₀ : ℕ} (hrt₀ : r ≤ t₀)
    (hprev : ∀ t ≥ t₀, ∀ s < r, stateAt hd c (t + 1) s = stateAt hd c t s) :
    ∀ t ≥ t₀, entryBound (state hd c t) r = entryBound (state hd c t₀) r := by
  intro t ht; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, ← ih]
    cases r with
    | zero => rfl
    | succ r' =>
      have h1 : r' < (state hd c (t₀ + m + 1)).length := by rw [length_state]; omega
      have h2 : r' < (state hd c (t₀ + m)).length := by rw [length_state]; omega
      have hprev_eq := hprev (t₀ + m) (Nat.le_add_right _ _) r' (Nat.lt_succ_self r')
      rw [stateAt_eq_getElem hd c (by omega), stateAt_eq_getElem hd c (by omega)] at hprev_eq
      simp only [entryBound, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, hprev_eq]
private theorem state_mono_of_prefix_const {d k : ℕ} (hd : 0 < d) (c : TreeColoring d k)
    {r t₀ : ℕ} (hrt₀ : r ≤ t₀)
    (hprev : ∀ t ≥ t₀, ∀ s < r, stateAt hd c (t + 1) s = stateAt hd c t s)
    {t₁ t₂ : ℕ} (ht₁ : t₀ ≤ t₁) (ht₂ : t₁ ≤ t₂) :
    let e₁ := stateAt hd c t₁ r; let e₂ := stateAt hd c t₂ r
    e₁.2 ≤ e₂.2 ∧ e₁.1 <+: e₂.1 ∧ (e₁.2 = e₂.2 → e₁ = e₂) ∧
      (e₁.2 < e₂.2 → (e₁.1 ++ [Sum.inr e₁.2]) <+: e₂.1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht₂; clear ht₂
  induction m with
  | zero => exact ⟨le_rfl, List.prefix_refl _, fun _ => rfl, fun h => (lt_irrefl _ h).elim⟩
  | succ m ih =>
    obtain ⟨hle, hpref, heq_imp, hlt_imp⟩ := ih; rw [← Nat.add_assoc]
    rcases stepState_trichotomy hd c (by omega : r ≤ t₁ + m) (hprev (t₁ + m) (by omega)) with
      ⟨hunch, _⟩ | ⟨u, a, hupd, hvalid⟩
    · rw [hunch]; exact ⟨hle, hpref, heq_imp, hlt_imp⟩
    · obtain ⟨_, hvhat_pref, _, _, _⟩ := (isValidStepB_eq_true_iff hd c).mp hvalid; rw [hupd]
      refine ⟨by dsimp only; omega, hpref.trans ((List.prefix_append _ _).trans hvhat_pref),
        fun heq => by dsimp only at heq; omega, fun _ => ?_⟩
      rcases hle.eq_or_lt with heq_mid | hlt_mid
      · rw [heq_imp heq_mid]; exact hvhat_pref
      · exact (hlt_imp hlt_mid).trans ((List.prefix_append _ _).trans hvhat_pref)
private theorem block_count_props {M : ℕ → ℕ} (hM_strict : StrictMono M) (hM_gt : ∀ i, i < M i) :
    let cnt : ℕ → ℕ := fun m =>
      (((List.range (m + 1)).map M).filter (fun v => decide (v ≤ m))).length
    (∀ i, cnt (M i) = i + 1) ∧ (∀ m, cnt m ≠ 0 → M (cnt m - 1) ≤ m ∧ m < M (cnt m)) := by
  intro cnt
  have hcnt_card : ∀ m, cnt m = ((Finset.range (m + 1)).filter (fun j => M j ≤ m)).card :=
    fun m => by
      have h1 : cnt m = ((List.range (m + 1)).filter (fun j => decide (M j ≤ m))).length := by
        dsimp only [cnt]; rw [List.filter_map, List.length_map]; rfl
      have h2 : (Finset.range (m + 1)).filter (fun j => M j ≤ m) =
          ((List.range (m + 1)).filter (fun j => decide (M j ≤ m))).toFinset := by ext j; simp
      rw [h2, List.toFinset_card_of_nodup (List.nodup_range.filter _)]; exact h1
  have hcnt_interval : ∀ i m, M i ≤ m → m < M (i + 1) → cnt m = i + 1 := fun i m hlo hhi => by
    rw [hcnt_card]
    have hset : (Finset.range (m + 1)).filter (fun j => M j ≤ m) = Finset.range (i + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨_, hMj⟩ => ?_, fun hj => ?_⟩
      · by_contra! hge; exact (hhi.trans_le (hM_strict.monotone hge)).not_ge hMj
      · have := (hM_gt i).trans_le hlo
        exact ⟨by omega, (hM_strict.monotone (Nat.lt_succ_iff.mp hj)).trans hlo⟩
    rw [hset, Finset.card_range]
  refine ⟨fun i => hcnt_interval i (M i) le_rfl (hM_strict (Nat.lt_succ_self i)), fun m hne => ?_⟩
  have hge0 : M 0 ≤ m := by
    by_contra! hlt; apply hne; rw [hcnt_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j _ hMj => (hlt.trans_le ((hM_strict.monotone (Nat.zero_le j)).trans hMj)).false
  let S := (Finset.range (m + 1)).filter (fun j => M j ≤ m)
  have hSne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), hge0⟩⟩
  let i := S.max' hSne; obtain ⟨_, hMi_le⟩ := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  have hhi : m < M (i + 1) := by
    by_contra! hle; have := hM_gt (i + 1)
    have := Finset.le_max' S (i + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
    omega
  rw [hcnt_interval i m hMi_le hhi]; exact ⟨hMi_le, hhi⟩

private theorem entry_stabilizes_of_prefix_const {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {c : TreeColoring d k}
    (hc : ¬ ∃ v : InfVarWord d, IsVwiSolution c v ∧ IsComputableFromColoring c v) {r t₀ : ℕ}
    (hrt₀ : r ≤ t₀) (hprev : ∀ t ≥ t₀, ∀ s < r, stateAt hd c (t + 1) s = stateAt hd c t s) :
    ∃ t_r ≥ t₀, ∀ t ≥ t_r, stateAt hd c t r = stateAt hd c t_r r := by
  classical
  let z0 : Fin d := ⟨0, hd⟩; let L := entryBound (state hd c t₀) r
  let jVal : ℕ → ℕ := fun d' => (stateAt hd c (t₀ + d') r).2
  have hj_step : ∀ d', jVal (d' + 1) = jVal d' ∨ jVal (d' + 1) = jVal d' + 1 := fun d' => by
    rcases stepState_trichotomy hd c (by omega : r ≤ t₀ + d')
      (hprev (t₀ + d') (Nat.le_add_right _ _)) with ⟨hunch, _⟩ | ⟨_, _, hupd, _⟩
    · exact Or.inl (by dsimp only [jVal]; rw [← Nat.add_assoc, hunch])
    · exact Or.inr (by dsimp only [jVal]; rw [← Nat.add_assoc, hupd])
  by_cases hbdd : ∃ B, ∀ d', jVal d' ≤ B
  · obtain ⟨B, hB⟩ := hbdd
    have hmax : ∀ rem d₁, B - jVal d₁ ≤ rem → ∃ d₂ ≥ d₁, ∀ d' ≥ d₂, jVal d' = jVal d₂ := by
      intro rem; induction rem with
      | zero => exact fun d₁ _ => ⟨d₁, le_rfl, fun d' hd' => le_antisymm (by have := hB d'; omega)
          (state_mono_of_prefix_const hd c hrt₀ hprev
            (Nat.le_add_right _ _) (Nat.add_le_add_left hd' t₀)).1⟩
      | succ rem ih =>
        intro d₁ hrem; by_cases hconst : ∀ d' ≥ d₁, jVal d' = jVal d₁
        · exact ⟨d₁, le_rfl, hconst⟩
        · push Not at hconst; obtain ⟨d₂, hd₂, hne⟩ := hconst
          have hgt : jVal d₁ < jVal d₂ := lt_of_le_of_ne (state_mono_of_prefix_const hd c hrt₀
            hprev (Nat.le_add_right _ _) (Nat.add_le_add_left hd₂ t₀)).1 hne.symm
          obtain ⟨d₃, hd₃, hconst₃⟩ := ih d₂ (by omega); exact ⟨d₃, hd₂.trans hd₃, hconst₃⟩
    obtain ⟨d_r, _, hd_const⟩ := hmax (B - jVal 0) 0 le_rfl
    refine ⟨t₀ + d_r, Nat.le_add_right _ _, fun t ht => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hj_eq : (stateAt hd c (t₀ + d_r) r).2 = (stateAt hd c (t₀ + d_r + m) r).2 := by
      simpa [jVal, Nat.add_assoc] using (hd_const (d_r + m) (Nat.le_add_right _ _)).symm
    exact ((state_mono_of_prefix_const hd c hrt₀ hprev
      (Nat.le_add_right t₀ d_r) (Nat.le_add_right _ _)).2.2.1 hj_eq).symm
  · push Not at hbdd; let j₀ := jVal 0
    have hex : ∀ q : ℕ, ∃ d', decide ((stateAt hd c (t₀ + d') r).2 = j₀ + q + 1) = true := by
      intro q; obtain ⟨D, hD⟩ := hbdd (j₀ + q)
      have hit : ∀ D', j₀ + q + 1 ≤ jVal D' → ∃ d' ≤ D', jVal d' = j₀ + q + 1 := by
        intro D'; induction D' with
        | zero => intro h; change j₀ + q + 1 ≤ j₀ at h; omega
        | succ D' ih =>
          intro h; rcases (by omega : j₀ + q + 1 ≤ jVal D' ∨ jVal D' < j₀ + q + 1) with hle | hlt
          · obtain ⟨d', hd', heq⟩ := ih hle; exact ⟨d', Nat.le_succ_of_le hd', heq⟩
          · rcases hj_step D' with h0 | h1 <;> [omega; exact ⟨D' + 1, le_rfl, by omega⟩]
      obtain ⟨d', _, hd'⟩ := hit D hD; exact ⟨d', decide_eq_true hd'⟩
    have hPhit_comp : ComputableIn₂ {coloringOracle c}
        (fun q d' : ℕ => decide ((stateAt hd c (t₀ + d') r).2 = j₀ + q + 1)) := by
      have hadd : Primrec fun p : ℕ × ℕ => t₀ + p.2 :=
        Primrec.nat_add.comp (Primrec.const t₀) Primrec.snd
      have hlhs := Primrec.snd.computableIn.comp
        ((Primrec.list_getD (([], 0) : FinVarWord d × ℕ)).computableIn.comp
          (((computableIn_state hd c).comp hadd.computableIn).pair (ComputableIn.const r)))
      have hrhs : Primrec fun p : ℕ × ℕ => j₀ + p.1 + 1 :=
        Primrec.succ.comp (Primrec.nat_add.comp (Primrec.const j₀) Primrec.fst)
      exact RecursiveIn.of_eq
        (((Primrec.eq.comp Primrec.fst Primrec.snd).decide).computableIn.comp
          (hlhs.pair hrhs.computableIn)) fun ⟨_, _⟩ => rfl
    let delta : ℕ → ℕ := fun q => Nat.find (hex q); let tau : ℕ → ℕ := fun q => t₀ + delta q
    have htau_comp : ComputableIn {coloringOracle c} tau :=
      (Primrec.nat_add.comp (Primrec.const t₀) Primrec.id).computableIn.comp
        (computableIn_nat_find hPhit_comp hex)
    let wSeq : ℕ → FinVarWord d := fun q => (stateAt hd c (tau q) r).1
    have hwSeq_comp : ComputableIn {coloringOracle c} wSeq :=
      RecursiveIn.of_eq (Primrec.fst.computableIn.comp
        ((Primrec.list_getD (([], 0) : FinVarWord d × ℕ)).computableIn.comp
          (((computableIn_state hd c).comp htau_comp).pair (ComputableIn.const r)))) fun _ => rfl
    have htau_ge : ∀ q, t₀ ≤ tau q := fun _ => Nat.le_add_right _ _
    have hj_tau : ∀ q, (stateAt hd c (tau q) r).2 = j₀ + q + 1 := fun q =>
      of_decide_eq_true (Nat.find_spec (hex q))
    have hgood_q : ∀ q, GoodEntry z0 L (wSeq q) (j₀ + q + 1) := fun q => by
      have hinv := goodEntry_stateAt hd c (hrt₀.trans (htau_ge q))
      rwa [entryBound_const_of_prefix_const hd c hrt₀ hprev (tau q) (htau_ge q), hj_tau q] at hinv
    have htau_le : ∀ q₁ q₂, q₁ ≤ q₂ → tau q₁ ≤ tau q₂ := fun q₁ q₂ hq => by
      rcases hq.eq_or_lt with rfl | _; · exact le_rfl
      by_contra! hgt
      have hle_j := (state_mono_of_prefix_const hd c hrt₀ hprev (htau_ge q₂) hgt.le).1
      rw [hj_tau q₂, hj_tau q₁] at hle_j; omega
    have hwSeq_step : ∀ q, (wSeq q ++ [Sum.inr (j₀ + q + 1)]) <+: wSeq (q + 1) := fun q => by
      have hmono := (state_mono_of_prefix_const hd c hrt₀ hprev
        (htau_ge q) (htau_le q (q + 1) (Nat.le_succ q))).2.2.2
      rw [hj_tau q, hj_tau (q + 1)] at hmono; exact hmono (by omega)
    have hwSeq_pref : ∀ q₁ q₂, q₁ ≤ q₂ → wSeq q₁ <+: wSeq q₂ := fun q₁ q₂ hq =>
      (state_mono_of_prefix_const hd c hrt₀ hprev (htau_ge q₁) (htau_le q₁ q₂ hq)).2.1
    have hwSeq_mono_exists : ∀ q, ∃ a : List (Fin d), a.length = L ∧
        isMonoCube hd c (replacePrefix a (wSeq q)) (j₀ + q + 1) = true := fun q => by
      have hdelta_pos : 0 < delta q := by
        by_contra h0; have := hj_tau q; dsimp only [tau] at this
        rw [show delta q = 0 by omega, Nat.add_zero] at this
        change j₀ = j₀ + q + 1 at this; omega
      let dPrev := delta q - 1
      have hj_ne : jVal dPrev ≠ j₀ + q + 1 := fun heq =>
        Nat.find_min (hex q) (show dPrev < delta q by omega) (decide_eq_true heq)
      have htau_succ : tau q = t₀ + dPrev + 1 := by dsimp only [tau]; omega
      rcases stepState_trichotomy hd c (by omega : r ≤ t₀ + dPrev)
        (hprev (t₀ + dPrev) (Nat.le_add_right _ _)) with ⟨hunch, _⟩ | ⟨u, a, hupd, hvalid⟩
      · exfalso; apply hj_ne; have := hj_tau q; rwa [htau_succ, hunch] at this
      · have heq_pair : stateAt hd c (tau q) r = (u, jVal dPrev + 1) := by
          simpa [htau_succ] using hupd
        have hu_eq : wSeq q = u := congrArg Prod.fst heq_pair
        have hj_prev : jVal dPrev = j₀ + q := by
          have := (hj_tau q).symm.trans (congrArg Prod.snd heq_pair); dsimp only at this; omega
        rw [entryBound_const_of_prefix_const hd c hrt₀ hprev (t₀ + dPrev) (Nat.le_add_right _ _)]
          at hvalid
        change isValidStepB hd c L (jVal dPrev) _ u a = true at hvalid
        rw [hj_prev, ← hu_eq] at hvalid
        simp only [isValidStepB, Bool.and_eq_true, isValidGeomB_eq_true_iff] at hvalid
        exact ⟨a, hvalid.1.1, hvalid.2⟩
    have hlen_gt : ∀ x, x < (wSeq x).length := fun x => by
      induction x with
      | zero => exact (Nat.zero_le _).trans_lt (firstOccFin_lt_length (mem_occurringVarsFin.mp
          ((hgood_q 0).occ_eq.symm ▸ Finset.mem_range.mpr (Nat.succ_pos _))))
      | succ x ih =>
        obtain ⟨_, htl⟩ := hwSeq_step x
        have : (wSeq x).length + 1 ≤ (wSeq (x + 1)).length := by rw [← htl]; simp
        omega
    let U : InfVarWord d := fun x => (wSeq x).getD x (Sum.inl z0)
    have hU_comp : ComputableIn {coloringOracle c} U :=
      RecursiveIn.of_eq ((Primrec.list_getD (Sum.inl z0 : VarSym d)).computableIn.comp
        (hwSeq_comp.pair ComputableIn.id)) fun _ => rfl
    have hU_at : ∀ q x (hx : x < (wSeq q).length), U x = (wSeq q)[x]'hx := fun q x hx => by
      have h1 : U x = (wSeq x)[x]'(hlen_gt x) := by
        simp [U, List.getD_eq_getElem?_getD, hlen_gt x]
      rw [h1]; rcases le_total x q with hxq | hqx
      · obtain ⟨_, ht⟩ := hwSeq_pref x q hxq; simp only [← ht]
        exact (List.getElem_append_left (hlen_gt x)).symm
      · obtain ⟨_, ht⟩ := hwSeq_pref q x hqx; simp only [← ht]; exact List.getElem_append_left hx
    have htsL_pos : 0 < (allTuples d L).length :=
      List.length_pos_of_mem (mem_allTuples.mpr (List.length_replicate (n := L) (a := z0)))
    have _hne_finL : Nonempty (Fin (allTuples d L).length) := ⟨⟨0, htsL_pos⟩⟩
    have _hne_fink : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let aOf : ℕ → List (Fin d) := fun q => Classical.choose (hwSeq_mono_exists q)
    let fiberFn : ℕ → Fin (allTuples d L).length × Fin k := fun q =>
      (⟨(allTuples d L).idxOf (aOf q), List.idxOf_lt_length_of_mem
          (mem_allTuples.mpr (Classical.choose_spec (hwSeq_mono_exists q)).1)⟩,
        c (evalFin (replacePrefix (aOf q) (wSeq q)) (List.replicate (j₀ + q + 1) z0)))
    obtain ⟨⟨iStar, colStar⟩, hinf_fib⟩ := Finite.exists_infinite_fiber fiberFn
    let aStar : List (Fin d) := (allTuples d L).getD iStar.val []
    have haStar_len : aStar.length = L := by
      have hget : aStar = (allTuples d L)[iStar.val]'iStar.isLt := by
        simp [aStar, List.getD_eq_getElem?_getD, iStar.isLt]
      rw [hget]; exact mem_allTuples.mp (List.getElem_mem iStar.isLt)
    let P_Q : ℕ → Bool := fun q => decide (∀ col ∈ (allTuples d (j₀ + q + 1)).map
      (fun b => c (evalFin (replacePrefix aStar (wSeq q)) b)), col = colStar)
    have hPQ_comp : ComputableIn {coloringOracle c} P_Q := by
      have hn := Primrec.succ.comp (Primrec.nat_add.comp (Primrec.const j₀) Primrec.id)
      have hts_q := ((primrec_allTuples d).comp hn).computableIn (O := {coloringOracle c})
      have hw_q := primrec₂_replacePrefix.computableIn.comp
        ((ComputableIn.const aStar).pair hwSeq_comp)
      have heval_qb : ComputableIn₂ {coloringOracle c}
          (fun (q : ℕ) (b : List (Fin d)) => c (evalFin (replacePrefix aStar (wSeq q)) b)) :=
        (computableIn_self_coloringOracle c).comp (primrec₂_evalFin.computableIn.comp
          ((hw_q.comp ComputableIn.fst).pair ComputableIn.snd))
      have hall_col : Primrec fun cols : List (Fin k) => decide (∀ col ∈ cols, col = colStar) :=
        (Primrec.eq.forall_mem_list.comp Primrec.id (Primrec.const colStar)).decide
      exact RecursiveIn.of_eq
        (hall_col.computableIn.comp (computableIn_list_map [] hts_q heval_qb)) fun _ => rfl
    have hPQ_inf : {q : ℕ | P_Q q = true}.Infinite := (Set.infinite_coe_iff.mp hinf_fib).mono
      fun q hq => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, Fin.ext_iff, fiberFn]
          at hq
        obtain ⟨ha_q, hmono_q⟩ := Classical.choose_spec (hwSeq_mono_exists q)
        have hlt_a := List.idxOf_lt_length_of_mem (mem_allTuples.mpr ha_q)
        have ha_eq : aOf q = aStar := by
          dsimp only [aStar]; rw [← hq.1, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt_a, Option.getD_some, List.getElem_idxOf hlt_a]
        change isMonoCube hd c (replacePrefix (aOf q) (wSeq q)) (j₀ + q + 1) = true at hmono_q
        rw [ha_eq] at hmono_q hq
        simp only [isMonoCube, Set.mem_ofPred_eq, P_Q, decide_eq_true_eq, List.mem_map]
          at hmono_q ⊢
        rintro _ ⟨b, hb, rfl⟩; exact (hmono_q _ ⟨b, hb, rfl⟩).trans (Fin.ext hq.2)
    obtain ⟨qEnum, hq_strict, hq_true, hq_comp⟩ :=
      exists_strictMono_computableIn_of_infinite hPQ_comp hPQ_inf
    let M : ℕ → ℕ := fun i => j₀ + qEnum i + 1
    have hM_strict : StrictMono M := fun _ _ hlt => by
      have := hq_strict hlt; dsimp only [M]; omega
    have hM_gt : ∀ i, i < M i := fun i => by
      have hle_q : i ≤ qEnum i := hq_strict.id_le i; dsimp only [M]; omega
    have hM_comp : ComputableIn {coloringOracle c} M :=
      (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.const j₀) Primrec.id)).computableIn.comp
        hq_comp
    let UStar : InfVarWord d := fun x => ((aStar.map Sum.inl)[x]?).getD (U x)
    have hUStar_comp : ComputableIn {coloringOracle c} UStar := by
      have hconst : Primrec fun _ : ℕ => aStar.map (Sum.inl : Fin d → VarSym d) := Primrec.const _
      exact RecursiveIn.of_eq (Primrec.option_getD.computableIn.comp
        (((Primrec.list_getElem?.comp hconst Primrec.id).computableIn).pair hU_comp)) fun _ => rfl
    have hUStar_at : ∀ q x (hx : x < (wSeq q).length),
        UStar x = (replacePrefix aStar (wSeq q))[x]'(by
          rw [length_replacePrefix (haStar_len ▸ (hgood_q q).le_len)]; exact hx) :=
      fun q x hx => by
        have ha_le : aStar.length ≤ (wSeq q).length := haStar_len ▸ (hgood_q q).le_len
        by_cases hxa : x < aStar.length
        · rw [show UStar x = Sum.inl (aStar[x]'hxa) by simp [UStar, hxa],
            getElem_replacePrefix_lt hxa]
        · rw [show UStar x = U x by
              simp [UStar, List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hxa)],
            hU_at q x hx, getElem_replacePrefix_ge ha_le (Nat.le_of_not_lt hxa) hx]
    have hUStar_varPos : ∀ m, varPosInf UStar m = varPosInf U m := fun m => by
      ext x; simp only [mem_varPosInf]; by_cases hxa : x < aStar.length
      · have h2 := (hU_at 0 x ((haStar_len ▸ hxa).trans_le (hgood_q 0).le_len)).trans
          ((hgood_q 0).getElem_lt (haStar_len ▸ hxa))
        simp [UStar, hxa, h2]
      · simp [UStar, List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hxa)]
    have hU_occ : ∀ m, varOccursInf U m := fun m => by
      obtain ⟨x, hx, hget⟩ := varOccursFin_exists (mem_occurringVarsFin.mp
        ((hgood_q m).occ_eq.symm ▸ Finset.mem_range.mpr (by omega : m < j₀ + m + 1)))
      exact varOccursInf_iff_exists.mpr ⟨x, (hU_at m x hx).trans hget⟩
    have hU_first_eq_fin : ∀ q m, m < j₀ + q + 1 →
        firstOccInf U m = firstOccFin (wSeq q) m := fun q m hm => by
      have hmap : (List.range (wSeq q).length).map U = wSeq q :=
        List.ext_getElem (by simp) fun x _ hx₂ => by simp [hU_at q x hx₂]
      have hm_occ : varOccursFin (wSeq q) m :=
        mem_occurringVarsFin.mp ((hgood_q q).occ_eq.symm ▸ Finset.mem_range.mpr hm)
      rw [← hmap] at hm_occ ⊢; exact (firstOccFin_map_range_eq_firstOccInf hm_occ).symm
    have hUStar_strict : IsStrictOmegaVarWord d UStar := by
      refine isStrictOmegaVarWord_intro (fun m => by
          rw [varOccursInf_def, hUStar_varPos, ← varOccursInf_def]; exact hU_occ m)
        fun m₁ m₂ hlt => ?_
      rw [firstOccInf_congr_varPosInf (hUStar_varPos m₁),
        firstOccInf_congr_varPosInf (hUStar_varPos m₂),
        hU_first_eq_fin m₂ m₁ (by omega), hU_first_eq_fin m₂ m₂ (by omega)]
      exact (hgood_q m₂).var_ord.lt
        (mem_occurringVarsFin.mp ((hgood_q m₂).occ_eq.symm ▸ Finset.mem_range.mpr (by omega)))
        (mem_occurringVarsFin.mp ((hgood_q m₂).occ_eq.symm ▸ Finset.mem_range.mpr (by omega))) hlt
    have hUStar_first_step : ∀ q, firstOccInf UStar (j₀ + q + 1) = (wSeq q).length := fun q => by
      rw [firstOccInf_congr_varPosInf (hUStar_varPos _),
        hU_first_eq_fin (q + 1) (j₀ + q + 1) (by omega)]
      exact ((hgood_q q).step (hwSeq_step q) (hgood_q (q + 1)).occ_eq (hgood_q (q + 1)).var_ord).2
    have hUStar_eval : ∀ q (b : List (Fin d)), b.length = j₀ + q + 1 →
        evalInf UStar b = evalFin (replacePrefix aStar (wSeq q)) b := fun q b hb => by
      let w := replacePrefix aStar (wSeq q)
      have ha_le : aStar.length ≤ (wSeq q).length := haStar_len ▸ (hgood_q q).le_len
      have hnovar : ∀ t (ht : t < aStar.length) m, (wSeq q)[t]'(ht.trans_le ha_le) ≠ Sum.inr m :=
        fun t ht m => (hgood_q q).no_var_lt t (haStar_len ▸ ht) m
      have hw_occ : occurringVarsFin w = Finset.range (j₀ + q + 1) := by
        rw [occurringVarsFin_replacePrefix ha_le hnovar, (hgood_q q).occ_eq]
      have hw_N : IsNVarWord d (j₀ + q + 1) w := isNVarWord_intro
        (by rw [hw_occ, Finset.card_range])
        ((isVarOrderedFin_replacePrefix_iff ha_le hnovar).mpr (hgood_q q).var_ord)
      have hw_len : w.length = (wSeq q).length := length_replacePrefix ha_le
      refine List.ext_getElem (by rw [hUStar_strict.length_evalInf, hb, hUStar_first_step q,
        hw_N.length_evalFin hb.symm.le, hw_len]) fun x hx₁ _ => ?_
      have hxq : x < (wSeq q).length := by
        rwa [hUStar_strict.length_evalInf, hb, hUStar_first_step q] at hx₁
      have hsym := hUStar_at q x hxq
      cases hux : UStar x with
      | inl _ => rw [hUStar_strict.getElem_evalInf_of_inl b hx₁ hux,
          hw_N.getElem_evalFin_of_inl hb.symm.le (hw_len ▸ hxq) (hsym.symm.trans hux)]
      | inr _ =>
        rw [hUStar_strict.getElem_evalInf_of_inr b hx₁ hux,
          hw_N.getElem_evalFin_of_inr_range hw_occ hb.symm.le (hw_len ▸ hxq)
            (hsym.symm.trans hux)]
    let cnt : ℕ → ℕ := fun m =>
      (((List.range (m + 1)).map M).filter (fun v => decide (v ≤ m))).length
    obtain ⟨hcnt_Mi, hcnt_bounds⟩ := block_count_props hM_strict hM_gt
    have hcnt_comp : ComputableIn {coloringOracle c} cnt := by
      have hms := (ComputableIn₂.list_range_map (f := fun (_ : Unit) i => M i)
        (hM_comp.comp ComputableIn.snd)).comp
        ((ComputableIn.const ()).pair (ComputableIn.succ.comp ComputableIn.id))
      have hfilt : Primrec fun p : List ℕ × ℕ =>
          (p.1.filter (fun v => decide (v ≤ p.2))).length :=
        Primrec.list_length.comp (Primrec.nat_le.listFilter.comp Primrec.fst Primrec.snd)
      exact RecursiveIn.of_eq (hfilt.computableIn.comp (hms.pair ComputableIn.id)) fun _ => rfl
    let W : InfVarWord d := fun x => match UStar x with
      | Sum.inl ch => Sum.inl ch
      | Sum.inr m => if cnt m = 0 then Sum.inl z0 else Sum.inr (cnt m - 1)
    have hW_comp : ComputableIn {coloringOracle c} W := by
      have hcnt_at := hcnt_comp.comp (primrec_varSymRight.computableIn.comp hUStar_comp)
      have hinr : Primrec₂ fun (p : VarSym d × ℕ) (_ : ℕ) =>
          if p.2 = 0 then (Sum.inl z0 : VarSym d) else Sum.inr (p.2 - 1) :=
        (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0))
          (Primrec.const (Sum.inl z0)) (Primrec.sumInr.comp
            (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)))).to₂
      have hcomb := Primrec.sumCasesOn Primrec.fst (Primrec.sumInl.comp Primrec.snd).to₂ hinr
      refine RecursiveIn.of_eq (hcomb.computableIn.comp (hUStar_comp.pair hcnt_at))
        fun x => congrArg Part.some ?_
      cases hux : UStar x <;> simp [W, varSymRight, hux]
    have hW_at_Mi : ∀ i, W (firstOccInf UStar (M i)) = Sum.inr i := fun i => by
      have hcM : cnt (M i) = i + 1 := hcnt_Mi i
      simp [W, apply_firstOccInf (hUStar_strict.varOccursInf_all (M i)), hcM]
    have hW_occ : ∀ i, varOccursInf W i := fun i =>
      varOccursInf_iff_exists.mpr ⟨firstOccInf UStar (M i), hW_at_Mi i⟩
    have hW_first : ∀ i, firstOccInf W i = firstOccInf UStar (M i) := fun i => by
      refine le_antisymm (firstOccInf_le (hW_at_Mi i)) (le_firstOccInf (hW_occ i) fun x hx => ?_)
      rw [mem_varPosInf] at hx; cases hux : UStar x with
      | inl _ => simp [W, hux] at hx
      | inr m =>
        simp only [W, hux] at hx; split_ifs at hx with h0; simp only [Sum.inr.injEq] at hx
        exact (hUStar_strict.strictMono_firstOccInf.monotone
          (hx ▸ (hcnt_bounds m h0).1)).trans (firstOccInf_le hux)
    have hW_strict : IsStrictOmegaVarWord d W :=
      isStrictOmegaVarWord_intro hW_occ fun i₁ i₂ hlt => by
        rw [hW_first i₁, hW_first i₂]; exact hUStar_strict.strictMono_firstOccInf (hM_strict hlt)
    have hW_col : ∀ e : List (Fin d), c (evalInf W e) = colStar := fun e => by
      let b : List (Fin d) := List.ofFn fun m : Fin (M e.length) =>
        if h0 : cnt m.val = 0 then z0
        else e[cnt m.val - 1]'(hM_strict.lt_iff_lt.mp ((hcnt_bounds m.val h0).1.trans_lt m.isLt))
      have hb_len : b.length = M e.length := List.length_ofFn
      have heval_eq : evalInf W e = evalInf UStar b := by
        refine List.ext_getElem
          (by rw [hW_strict.length_evalInf, hW_first, hUStar_strict.length_evalInf, hb_len])
          fun x hx₁ hx₂ => ?_
        cases hux : UStar x with
        | inl ch =>
          rw [hW_strict.getElem_evalInf_of_inl e hx₁ (show W x = Sum.inl ch by simp [W, hux]),
            hUStar_strict.getElem_evalInf_of_inl b hx₂ hux]
        | inr m =>
          rw [hUStar_strict.getElem_evalInf_of_inr b hx₂ hux, List.getElem_ofFn]; dsimp only []
          by_cases h0 : cnt m = 0
          · rw [hW_strict.getElem_evalInf_of_inl e hx₁
                (show W x = Sum.inl z0 by simp [W, hux, h0]),
              dite_eq_left_of_eq_true (eq_true h0)]
          · rw [hW_strict.getElem_evalInf_of_inr e hx₁
                (show W x = Sum.inr (cnt m - 1) by simp [W, hux, h0]),
              dite_eq_right_of_eq_false (eq_false h0)]
      rw [heval_eq, hUStar_eval (qEnum e.length) b hb_len]
      have hPq := hq_true e.length; simp only [P_Q, decide_eq_true_eq, List.mem_map] at hPq
      exact hPq _ ⟨b, mem_allTuples.mpr hb_len, rfl⟩
    exact False.elim (hc ⟨W, isVwiSolution_intro hW_strict.isOmegaVarWord
      (isMonoInf_intro fun e₁ e₂ => by rw [hW_col e₁, hW_col e₂]),
      isComputableFromColoring_of_computableIn hW_comp⟩)

/-! ### Construction of $\mathrm{Ensh}_k^d$ sequences from stabilized greedy states -/

private theorem exists_section_of_strictMono {L : ℕ → ℕ} (h0 : L 0 = 0) {r p : ℕ} (hp : p < L r) :
    ∃ s < r, L s ≤ p ∧ p < L (s + 1) := by
  induction r with
  | zero => rw [h0] at hp; exact (Nat.not_lt_zero _ hp).elim
  | succ r ih =>
    rcases lt_or_ge p (L r) with hlt | hge
    · obtain ⟨s, hs, h1, h2⟩ := ih hlt; exact ⟨s, Nat.lt_succ_of_lt hs, h1, h2⟩
    · exact ⟨r, Nat.lt_succ_self r, hge, hp⟩

/-- If `c : TreeColoring d k` admits no `c`-computable $\mathrm{VWI}(d, k)$ solution, then there
exists a sequence `X : ℕ → ℕ` in $\mathrm{Ensh}_k^d$ obtained as the pointwise limit of a
`c`-computable approximation `Xapprox`. -/
theorem exists_ensh_converges_of_no_computable_vwiSolution {d k : ℕ} {c : TreeColoring d k}
    (hc : ¬ ∃ v : InfVarWord d, IsVwiSolution c v ∧ IsComputableFromColoring c v) :
    ∃ (X : ℕ → ℕ) (Xapprox : ℕ → ℕ → ℕ),
      Ensh d k X ∧ ComputableIn₂ {coloringOracle c} Xapprox ∧
      TauCeti.Approximation.Converges Xapprox X := by
  classical
  have hd : 0 < d := by
    by_contra! hd0; exact hc ((everyVwiAdmitsComputableSolution_def d k).mp
      (everyVwiAdmitsComputableSolution_of_le_one_d (by omega)) c)
  have hk : 0 < k := by
    by_contra! hk0; exact hc ((everyVwiAdmitsComputableSolution_def d k).mp
      (everyVwiAdmitsComputableSolution_of_le_one_k (by omega)) c)
  let z0 : Fin d := ⟨0, hd⟩
  have hstab_all : ∀ r : ℕ, ∃ t_r ≥ r, ∀ t ≥ t_r, ∀ s ≤ r,
      stateAt hd c t s = stateAt hd c t_r s := by
    intro r; induction r with
    | zero =>
      obtain ⟨t₀, _, ht₀⟩ := entry_stabilizes_of_prefix_const hd hk hc (Nat.zero_le 0)
        (fun _ _ _ hs => (Nat.not_lt_zero _ hs).elim)
      exact ⟨t₀, Nat.zero_le _, fun t ht s hs => Nat.eq_zero_of_le_zero hs ▸ ht₀ t ht⟩
    | succ r ih =>
      obtain ⟨t₀, _, ht₀⟩ := ih
      have hprev : ∀ t ≥ max t₀ (r + 1), ∀ s < r + 1,
          stateAt hd c (t + 1) s = stateAt hd c t s := fun t ht s hs =>
        (ht₀ (t + 1) (by omega) s (by omega)).trans (ht₀ t (by omega) s (by omega)).symm
      obtain ⟨t₁, ht₁_ge, ht₁⟩ :=
        entry_stabilizes_of_prefix_const hd hk hc (le_max_right t₀ (r + 1)) hprev
      refine ⟨t₁, (le_max_right _ _).trans ht₁_ge, fun t ht s hs => ?_⟩
      rcases hs.lt_or_eq with hslt | rfl
      · exact (ht₀ t (by omega) s (by omega)).trans (ht₀ t₁ (by omega) s (by omega)).symm
      · exact ht₁ t ht
  let tStab : ℕ → ℕ := fun r => Classical.choose (hstab_all r)
  have htStab_ge : ∀ r, r ≤ tStab r := fun r => (Classical.choose_spec (hstab_all r)).1
  have htStab_eq : ∀ r t, tStab r ≤ t → ∀ s ≤ r, stateAt hd c t s = stateAt hd c (tStab s) s := by
    intro r t ht s hsr; let T := max t (tStab s)
    exact ((Classical.choose_spec (hstab_all r)).2 t ht s hsr).trans
      (((Classical.choose_spec (hstab_all r)).2 T (ht.trans (le_max_left _ _)) s hsr).symm.trans
        ((Classical.choose_spec (hstab_all s)).2 T (le_max_right _ _) s le_rfl))
  let vStab : ℕ → FinVarWord d := fun s => (stateAt hd c (tStab s) s).1
  let jStab : ℕ → ℕ := fun s => (stateAt hd c (tStab s) s).2
  let X : ℕ → ℕ := fun s => jStab s + 1
  let vHat : ℕ → FinVarWord d := fun s => vStab s ++ [Sum.inr (jStab s)]
  let L : ℕ → ℕ := fun | 0 => 0 | s + 1 => (vHat s).length
  have heb_stab : ∀ s t, tStab s ≤ t → entryBound (state hd c t) s = L s
    | 0, _, _ => rfl
    | s + 1, t, ht => by
      have hs_t : s ≤ t := by have := htStab_ge (s + 1); omega
      have hget := (stateAt_eq_getElem hd c hs_t).symm.trans (htStab_eq (s + 1) t ht s (by omega))
      rw [entryBound, List.getElem?_eq_getElem (by rw [length_state]; omega), hget]
      simp [L, vHat, vStab]
  have hgood_v : ∀ s, GoodEntry z0 (L s) (vStab s) (jStab s) := fun s => by
    have hinv := goodEntry_stateAt hd c (htStab_ge s); rwa [heb_stab s (tStab s) le_rfl] at hinv
  have hgood_hat : ∀ s, GoodEntry z0 (L s) (vHat s) (X s) := fun s => (hgood_v s).concat_inr
  have hL_strict : StrictMono L := strictMono_nat_of_lt_succ fun s => by
    change L s < (vHat s).length; have := (hgood_v s).le_len
    simp only [vHat, List.length_append, List.length_singleton]; omega
  have hstuck : ∀ s u a, isValidStepB hd c (L s) (jStab s) (vStab s) u a = false := by
    intro s u a; let e := Encodable.encode (u, a); let t := max (tStab s) e
    have hst : s ≤ t := (htStab_ge s).trans (le_max_left _ _)
    have hprev : ∀ s' < s, stateAt hd c (t + 1) s' = stateAt hd c t s' := fun s' hs' =>
      (htStab_eq s (t + 1) (by omega) s' hs'.le).trans (htStab_eq s t (by omega) s' hs'.le).symm
    have hconst_s : stateAt hd c (t + 1) s = stateAt hd c t s :=
      (htStab_eq s (t + 1) (by omega) s le_rfl).trans (htStab_eq s t (by omega) s le_rfl).symm
    rcases stepState_trichotomy hd c hst hprev with ⟨_, hfalse⟩ | ⟨_, _, hupd, _⟩
    · have hf := hfalse e (le_max_right _ _) u a (Encodable.encodek _)
      rwa [heb_stab s t (le_max_left _ _), htStab_eq s t (le_max_left _ _) s le_rfl] at hf
    · exfalso; rw [hconst_s] at hupd; have := congrArg Prod.snd hupd; dsimp only at this; omega
  have hconv : TauCeti.Approximation.Converges (approxSeq hd c) X :=
    TauCeti.Approximation.converges_iff_forall_exists.mpr fun s => ⟨tStab s, fun t ht => by
      dsimp only [approxSeq, X, jStab]; rw [htStab_eq s t ht s le_rfl]⟩
  refine ⟨X, approxSeq hd c, ensh_intro (fun _ => Nat.succ_pos _) fun r hr => ?_,
    computableIn₂_approxSeq hd c, hconv⟩
  let seq := (List.range r).map X; let N := sectionTotal seq
  have hseq_len : seq.length = r := by simp [seq]
  have hseq_get : ∀ s (hs : s < seq.length), seq[s]'hs = X s := fun _ _ => by simp [seq]
  let s_p : ℕ → ℕ := fun t =>
    if ht : t < L r then Classical.choose (exists_section_of_strictMono rfl ht) else 0
  have hs_p : ∀ {t : ℕ}, t < L r → s_p t < r ∧ L (s_p t) ≤ t ∧ t < L (s_p t + 1) :=
    fun {t} ht => by
      simp only [s_p, dite_eq_left ht]
      exact Classical.choose_spec (exists_section_of_strictMono rfl ht)
  have hs_p_eq : ∀ {t s : ℕ}, t < L r → L s ≤ t → t < L (s + 1) → s_p t = s := by
    intro t s ht hlo hhi; obtain ⟨_, h1, h2⟩ := hs_p ht
    rcases lt_trichotomy (s_p t) s with hlt | heq | hgt
    · exact ((h2.trans_le (hL_strict.monotone (Nat.succ_le_of_lt hlt))).trans_le hlo).false.elim
    · exact heq
    · exact ((hhi.trans_le (hL_strict.monotone (Nat.succ_le_of_lt hgt))).trans_le h1).false.elim
  have hq_lt : ∀ {t m : ℕ}, t < L r → (vHat (s_p t)).getD t (Sum.inl z0) = Sum.inr m →
      m < X (s_p t) ∧ sectionOffset seq (s_p t) + m < sectionOffset seq (s_p t + 1) := by
    intro t m ht hsym; have hp_v : t < (vHat (s_p t)).length := (hs_p ht).2.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_v, Option.getD_some] at hsym
    have hm : m < X (s_p t) := Finset.mem_range.mp
      ((hgood_hat (s_p t)).occ_eq ▸ mem_occurringVarsFin.mpr (varOccursFin_intro hp_v hsym))
    have hs_seq : s_p t < seq.length := hseq_len ▸ (hs_p ht).1
    exact ⟨hm, by rw [sectionOffset_succ_of_lt seq hs_seq, hseq_get _ hs_seq]; omega⟩
  let h : (Fin N → Fin d) → List (Fin d) := fun a => List.ofFn fun p : Fin (L r) =>
    match (vHat (s_p p.val)).getD p.val (Sum.inl z0) with
    | Sum.inl ch => ch
    | Sum.inr m => if hq : sectionOffset seq (s_p p.val) + m < N then
        a ⟨sectionOffset seq (s_p p.val) + m, hq⟩ else z0
  let f : CubeColoring d k N := fun a => c (h a)
  refine enshFin_intro f fun hhom => ?_
  obtain ⟨s, hs, vTilde, hvT_len, hvT_occ, hvT_ord, hvT_first, hvT_mono⟩ :=
    (isSectionallyHomogeneousCanon_def hd seq f).mp
      ((isSectionallyHomogeneous_iff_canon hd seq f).mp hhom)
  have hs_r : s < r := hseq_len ▸ hs; have hseq_s : seq[s]'hs = X s := hseq_get s hs
  have hvT_fo : ∀ m (hm : m < X s), firstOccFin vTilde m = sectionOffset seq s + m :=
    fun m hm => firstOccFin_eq_sectionOffset_add hs hvT_occ hvT_ord hvT_first (hseq_s.symm ▸ hm)
  have hvT_sec_s : ∀ m (hm : m < X s),
      vTilde.getD (sectionOffset seq s + m) (Sum.inl z0) = Sum.inr m := fun m hm => by
    have hm_occ : varOccursFin vTilde m :=
      mem_occurringVarsFin.mp (hvT_occ.symm ▸ Finset.mem_range.mpr (hseq_s.symm ▸ hm))
    have hlt := hvT_fo m hm ▸ firstOccFin_lt_length hm_occ
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    simpa [hvT_fo m hm] using getElem_firstOccFin hm_occ
  have hvT_lt_sec_s : ∀ q, q < sectionOffset seq s → ∀ k,
      vTilde.getD q (Sum.inl z0) ≠ Sum.inr k := fun q hq k hget => by
    have hq_len : q < vTilde.length :=
      hvT_len.symm ▸ hq.trans_le (sectionOffset_le_sectionTotal seq s)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_len, Option.getD_some] at hget
    have hk : k < X s := hseq_s ▸ Finset.mem_range.mp
      (hvT_occ ▸ mem_occurringVarsFin.mpr (varOccursFin_intro hq_len hget))
    have hle := firstOccFin_le_of_mem_varPosFin (varPosFin_intro hq_len hget)
    rw [hvT_fo k hk] at hle; omega
  let vHatExt : FinVarWord d := List.ofFn fun p : Fin (L r) =>
    match (vHat (s_p p.val)).getD p.val (Sum.inl z0) with
    | Sum.inl ch => Sum.inl ch
    | Sum.inr m => vTilde.getD (sectionOffset seq (s_p p.val) + m) (Sum.inl z0)
  have hvHE_len : vHatExt.length = L r := List.length_ofFn
  have hLs_le : L s ≤ L r := hL_strict.monotone hs_r.le
  have hLs1_le : L (s + 1) ≤ L r := hL_strict.monotone (Nat.succ_le_of_lt hs_r)
  have hvHE_novar_lt : ∀ t (ht : t < L s) k,
      vHatExt[t]'(hvHE_len ▸ ht.trans_le hLs_le) ≠ Sum.inr k := fun t ht k => by
    have ht_Lr : t < L r := ht.trans_le hLs_le
    have hsp_lt : s_p t < s := by
      by_contra! hge; exact (ht.trans_le ((hL_strict.monotone hge).trans (hs_p ht_Lr).2.1)).false
    simp only [vHatExt, List.getElem_ofFn]; cases hsym : (vHat (s_p t)).getD t (Sum.inl z0) with
    | inl _ => simp
    | inr m => exact hvT_lt_sec_s _ ((hq_lt ht_Lr hsym).2.trans_le
        (sectionOffset_le_of_le seq (Nat.succ_le_of_lt hsp_lt))) k
  have hvHE_mid : ∀ t (hlo : L s ≤ t) (hhi : t < L (s + 1)),
      vHatExt[t]'(hvHE_len ▸ hhi.trans_le hLs1_le) = (vHat s)[t]'hhi := fun t hlo hhi => by
    simp only [vHatExt, List.getElem_ofFn]; rw [hs_p_eq (hhi.trans_le hLs1_le) hlo hhi]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhi, Option.getD_some]
    cases hvt : (vHat s)[t]'hhi with
    | inl _ => rfl
    | inr m => exact hvT_sec_s m (Finset.mem_range.mp
        ((hgood_hat s).occ_eq ▸ mem_occurringVarsFin.mpr (varOccursFin_intro hhi hvt)))
  have hvHE_vars : ∀ k ∈ occurringVarsFin vHatExt, k < X s := fun k hk => by
    obtain ⟨t, ht, hget⟩ := varOccursFin_exists (mem_occurringVarsFin.mp hk)
    have ht_Lr : t < L r := hvHE_len ▸ ht; simp only [vHatExt, List.getElem_ofFn] at hget
    cases hsym : (vHat (s_p t)).getD t (Sum.inl z0) with
    | inl _ => rw [hsym] at hget; cases hget
    | inr m =>
      rw [hsym] at hget; dsimp only at hget
      have hq_N : sectionOffset seq (s_p t) + m < vTilde.length :=
        hvT_len.symm ▸ (hq_lt ht_Lr hsym).2.trans_le (sectionOffset_le_sectionTotal seq _)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_N, Option.getD_some] at hget
      exact hseq_s ▸ Finset.mem_range.mp
        (hvT_occ ▸ mem_occurringVarsFin.mpr (varOccursFin_intro hq_N hget))
  let c₀ : List (Fin d) := List.ofFn fun i : Fin (L s) =>
    match vHatExt[i.val]'(hvHE_len ▸ i.isLt.trans_le hLs_le) with
    | Sum.inl ch => ch | Sum.inr _ => z0
  have hc₀_len : c₀.length = L s := List.length_ofFn; let zRep := List.replicate (L s) z0
  have hzRep_le : zRep.length ≤ vHatExt.length := by simp [zRep, hvHE_len, hLs_le]
  let u := replacePrefix zRep vHatExt
  have hu_len : u.length = L r := (length_replacePrefix hzRep_le).trans hvHE_len
  have hc₀_u : replacePrefix c₀ u = vHatExt := by
    rw [replacePrefix_replacePrefix (by simp [hc₀_len, zRep])]
    have hc₀_le : c₀.length ≤ vHatExt.length := by simp [hc₀_len, hvHE_len, hLs_le]
    refine List.ext_getElem (length_replacePrefix hc₀_le) fun t ht₁ ht₂ => ?_
    by_cases ht : t < c₀.length
    · rw [getElem_replacePrefix_lt ht ht₁]; simp only [c₀, List.getElem_ofFn]
      cases hvx : vHatExt[t]'ht₂ with
      | inl _ => rfl | inr k => exact (hvHE_novar_lt t (hc₀_len ▸ ht) k hvx).elim
    · exact getElem_replacePrefix_ge hc₀_le (Nat.le_of_not_lt ht) ht₂
  have hu_pref : vHat s <+: u := by
    suffices u.take (vHat s).length = vHat s from this ▸ List.take_prefix _ _
    refine List.ext_getElem (List.length_take_of_le (by change L (s + 1) ≤ u.length; omega))
      fun t ht₁ ht₂ => ?_
    rw [List.getElem_take]; by_cases ht_Ls : t < L s
    · rw [getElem_replacePrefix_lt (by simpa [zRep] using ht_Ls), (hgood_hat s).getElem_lt ht_Ls]
      simp [zRep]
    · rw [getElem_replacePrefix_ge hzRep_le (by simpa [zRep] using Nat.le_of_not_lt ht_Ls)
        (hvHE_len ▸ ht₂.trans_le hLs1_le), hvHE_mid t (Nat.le_of_not_lt ht_Ls) ht₂]
  have hnovar_z : ∀ t (ht : t < zRep.length) k, vHatExt[t]'(ht.trans_le hzRep_le) ≠ Sum.inr k :=
    fun t ht k => hvHE_novar_lt t (by simpa [zRep] using ht) k
  have hu_occ : occurringVarsFin u = Finset.range (X s) := by
    ext k; refine ⟨fun hk => Finset.mem_range.mpr (hvHE_vars k
      (occurringVarsFin_replacePrefix hzRep_le hnovar_z ▸ hk)), fun hk => ?_⟩
    obtain ⟨_, hw⟩ := hu_pref
    exact mem_occurringVarsFin.mpr (varOccursFin_iff_mem.mpr (hw ▸ List.mem_append_left _
      (varOccursFin_iff_mem.mp (mem_occurringVarsFin.mp ((hgood_hat s).occ_eq.symm ▸ hk)))))
  have hvHE_occ : occurringVarsFin vHatExt = Finset.range (X s) :=
    (occurringVarsFin_replacePrefix hzRep_le hnovar_z).symm.trans hu_occ
  have hu_ord : IsVarOrderedFin u := isVarOrderedFin_intro fun m₁ m₂ hm₁ hm₂ hlt => by
    have hm₁_hat : varOccursFin (vHat s) m₁ :=
      mem_occurringVarsFin.mp ((hgood_hat s).occ_eq.symm ▸ hu_occ ▸ mem_occurringVarsFin.mpr hm₁)
    have hm₂_hat : varOccursFin (vHat s) m₂ :=
      mem_occurringVarsFin.mp ((hgood_hat s).occ_eq.symm ▸ hu_occ ▸ mem_occurringVarsFin.mpr hm₂)
    rw [firstOccFin_of_prefix_of_occurs hu_pref hm₁_hat,
      firstOccFin_of_prefix_of_occurs hu_pref hm₂_hat]
    exact (hgood_hat s).var_ord.lt hm₁_hat hm₂_hat hlt
  have hvHE_ord : IsVarOrderedFin vHatExt :=
    (isVarOrderedFin_replacePrefix_iff hzRep_le hnovar_z).mp hu_ord
  have hnot_valid : ¬ isValidStepB hd c (L s) (jStab s) (vStab s) u c₀ = true := by
    rw [hstuck s u c₀]; decide
  rw [isValidStepB_eq_true_iff hd c] at hnot_valid
  have hnot_mono : ∃ b₁ b₂ : List (Fin d), b₁.length = seq[s] ∧ b₂.length = seq[s] ∧
      c (evalFin vHatExt b₁) ≠ c (evalFin vHatExt b₂) := by
    by_contra! hmono; exact hnot_valid ⟨hc₀_len, hu_pref, hu_occ, hu_ord, fun b₁ b₂ hb₁ hb₂ => by
      rw [hc₀_u]; exact hmono b₁ b₂ (hseq_s.symm ▸ hb₁) (hseq_s.symm ▸ hb₂)⟩
  obtain ⟨b₁, b₂, hb₁, hb₂, hne_col⟩ := hnot_mono
  let hvHE_N : IsNVarWord d seq[s] vHatExt :=
    isNVarWord_intro (by rw [hvHE_occ, hseq_s, Finset.card_range]) hvHE_ord
  let hvT_N : IsNVarWord d seq[s] vTilde :=
    isNVarWord_intro (by rw [hvT_occ, Finset.card_range]) hvT_ord
  have heval_comm : ∀ β : Fin seq[s] → Fin d,
      evalFin vHatExt (List.ofFn β) = h (evalFinToCube hd vTilde β) := fun β => by
    refine List.ext_getElem
      (by rw [hvHE_N.length_evalFin (by simp), hvHE_len]; simp [h]) fun t ht₁ ht₂ => ?_
    have ht_Lr : t < L r := by simpa [h] using ht₂
    have ht_vHE : t < vHatExt.length := hvHE_len ▸ ht_Lr; simp only [h, List.getElem_ofFn]
    cases hsym : (vHat (s_p t)).getD t (Sum.inl z0) with
    | inl ch =>
      exact hvHE_N.getElem_evalFin_of_inl (by simp) ht_vHE
        (by simp only [vHatExt, List.getElem_ofFn]; rw [hsym])
    | inr m =>
      dsimp only
      have hq_N : sectionOffset seq (s_p t) + m < N :=
        (hq_lt ht_Lr hsym).2.trans_le (sectionOffset_le_sectionTotal seq _)
      rw [dite_eq_left hq_N]; let q : Fin N := ⟨sectionOffset seq (s_p t) + m, hq_N⟩
      have hq_vT : q.val < vTilde.length := hvT_len ▸ hq_N
      have hvx_eq : vHatExt[t]'ht_vHE = vTilde[q.val]'hq_vT := by
        simp only [vHatExt, List.getElem_ofFn]; rw [hsym]; dsimp only
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_vT, Option.getD_some]
      cases hvq : vTilde[q.val]'hq_vT with
      | inl _ => rw [hvHE_N.getElem_evalFin_of_inl (by simp) ht_vHE (hvx_eq.trans hvq),
          evalFinToCube_of_inl hd hvT_len hvT_N β q hvq]
      | inr _ => rw [hvHE_N.getElem_evalFin_of_inr_range (hseq_s ▸ hvHE_occ) (by simp) ht_vHE
          (hvx_eq.trans hvq), List.getElem_ofFn,
          evalFinToCube_of_inr_range hd hvT_len hvT_N hvT_occ β q hvq]
  let β₁ : Fin seq[s] → Fin d := fun i => b₁[i.val]'(by omega)
  let β₂ : Fin seq[s] → Fin d := fun i => b₂[i.val]'(by omega)
  have h₁ : List.ofFn β₁ = b₁ := List.ext_getElem (by simp [hb₁]) fun _ _ _ => by simp [β₁]
  have h₂ : List.ofFn β₂ = b₂ := List.ext_getElem (by simp [hb₂]) fun _ _ _ => by simp [β₂]
  rw [← h₁, ← h₂, heval_comm β₁, heval_comm β₂] at hne_col; exact hne_col (hvT_mono β₁ β₂)

/-- If `D : Set ℕ` computes a coloring `c : TreeColoring d k` admitting no `c`-computable
$\mathrm{VWI}(d, k)$ solution, then the Turing jump `D.jump` computes a sequence in
$\mathrm{Ensh}_k^d$. -/
theorem exists_ensh_computableIn_jump_of_no_computable_vwiSolution
    {d k : ℕ} {D : Set ℕ} {c : TreeColoring d k} (hc_comp : ComputableIn {D.oracle} c)
    (hc_nosol : ¬ ∃ v : InfVarWord d, IsVwiSolution c v ∧ IsComputableFromColoring c v) :
    ∃ X : ℕ → ℕ, Ensh d k X ∧ ComputableIn {D.jump.oracle} X :=
  let ⟨X, _, hensh, hcomp, hconv⟩ := exists_ensh_converges_of_no_computable_vwiSolution hc_nosol
  ⟨X, hensh, hconv.computableIn_jump (ComputableIn.of_coloringOracle hc_comp hcomp)⟩

/-- If some coloring `c : TreeColoring d k` admits no `c`-computable $\mathrm{VWI}(d, k)$
solution, then $\mathrm{Ensh}_k^d$ is nonempty. -/
theorem exists_ensh_of_no_computable_vwiSolution {d k : ℕ} {c : TreeColoring d k}
    (hc : ¬ ∃ v : InfVarWord d, IsVwiSolution c v ∧ IsComputableFromColoring c v) :
    ∃ X : ℕ → ℕ, Ensh d k X :=
  let ⟨X, _, hensh, _, _⟩ := exists_ensh_converges_of_no_computable_vwiSolution hc
  ⟨X, hensh⟩

end Papers.arxiv_2012_13588
