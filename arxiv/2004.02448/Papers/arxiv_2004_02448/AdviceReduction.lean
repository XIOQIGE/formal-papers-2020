module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "A limitation on the KPT
   interpolation", arXiv:2004.02448, https://arxiv.org/abs/2004.02448, DOI:
   https://doi.org/10.23638/lmcs-16(3:9)2020. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2004_02448.InductionClaim
public import PaperLib.Computability.Complexity.NPFormula
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-Search Advice Reduction and Separating-Circuit Synthesis

Formalizes the interactive-to-advice binary-search reduction (`limitation-lmcs.tex`, lines
274–326) converting a `k`-round KPT Student strategy `f_0, ..., f_{k-1}` and polynomial-size proof
`π` of `kptInductionFormula` (Claim 1) on an `IsHardSliceDist` instance `(U, Vset, n, c, D)` into
a single small separating circuit `C_U : Circuit (Fin n)` with `pmfProb D_V {x | C_U.eval x = true}
= 0` and non-negligible acceptance `Ω((m + 1)^{-(k-1)}) - O(m k n^{-c})` on `D_U`.
-/

public section

namespace Papers.arxiv_2004_02448

open BooleanCircuit BooleanCircuit.Formula Computability ProofComplexity ProbabilityTheory
open scoped BigOperators

/-! ## Block Fixing and Single-Coordinate Hybrid Marginal Probability -/

/-- Fixes all `m`-block coordinates except `t₀` to `fixed`, routing block `t₀` to `Fin n`. -/
def blockWireMap {m n : ℕ} (fixed : Fin m → Fin n → Bool) (t₀ : Fin m) :
    Fin (m * n) → Bool ⊕ Fin n :=
  fun p ↦ let kp := finProdFinEquiv.symm p
    if kp.1 = t₀ then .inr kp.2 else .inl (fixed kp.1 kp.2)

/-- Evaluating `C.fixInputs (blockWireMap fixed t₀)` on `x` matches `C` on
`flattenCoords (Function.update fixed t₀ x)`. -/
theorem eval_fixInputs_blockWireMap {m n : ℕ} (C : Circuit (Fin (m * n)))
    (fixed : Fin m → Fin n → Bool) (t₀ : Fin m) (x : Fin n → Bool) :
    (C.fixInputs (blockWireMap fixed t₀)).eval x =
      C.eval (flattenCoords (Function.update fixed t₀ x)) := by
  rw [Circuit.eval_fixInputs]
  refine Circuit.eval_congr C fun p ↦ ?_
  rw [blockWireMap, flattenCoords_apply]
  split_ifs with h
  · rw [h, Function.update_self]
  · rw [Function.update_of_ne h]

private lemma partialHybridPMF_singleton_eq_map {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) {L j : ℕ} (hLm : L < m) (hj : j = L ∨ j = L + 1) :
    partialHybridPMF fixed D_U D_V L (L + 1) j =
      (if j = L + 1 then D_U else D_V).map (Function.update fixed ⟨L, hLm⟩) := by
  classical
  let t₀ : Fin m := ⟨L, hLm⟩
  let M : PMF (Fin n → Bool) := if j = L + 1 then D_U else D_V
  have ht₀ : partialHybridMarginals fixed D_U D_V L (L + 1) j t₀ = M := by
    rcases hj with hjL | hjL1
    · rw [hjL]
      have hne : L ≠ L + 1 := by omega
      simp only [M, hjL, hne, ↓reduceIte]
      exact partialHybridMarginals_of_ge fixed D_U D_V le_rfl (Nat.lt_succ_self L) le_rfl
    · rw [hjL1]
      simp only [M, hjL1, ↓reduceIte]
      exact partialHybridMarginals_of_lt fixed D_U D_V le_rfl (Nat.lt_succ_self L)
        (by simp [t₀])
  ext w
  rw [partialHybridPMF_apply, PMF.map_apply, tsum_fintype]
  by_cases hother : ∀ k : Fin m, k ≠ t₀ → w k = fixed k
  · have hw : w = Function.update fixed t₀ (w t₀) := funext fun k ↦ by
      by_cases hk : k = t₀
      · subst hk; simp
      · simp [hk, hother k hk]
    have hprod :
        (∏ k : Fin m, partialHybridMarginals fixed D_U D_V L (L + 1) j k (w k)) = M (w t₀) := by
      rw [Finset.prod_eq_single t₀]
      · rw [ht₀]
      · intro k _ hk
        have hkt : k.val < L ∨ L + 1 ≤ k.val := by
          have : k.val ≠ L := fun h ↦ hk (Fin.ext h)
          omega
        rw [partialHybridMarginals_of_not_mem _ _ _ hkt, PMF.pure_apply, hother k hk]
        simp
      · intro h; exact absurd (Finset.mem_univ t₀) h
    have hsum : (∑ a : Fin n → Bool, if w = Function.update fixed t₀ a then M a else 0) =
        M (w t₀) := by
      rw [Finset.sum_eq_single (w t₀)]
      · split_ifs
        rfl
      · intro a _ ha
        have hne : w ≠ Function.update fixed t₀ a := fun h ↦
          ha (by have := congrFun h t₀; simpa using this.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ (w t₀)) h
    convert hprod.trans hsum.symm
  · push Not at hother
    obtain ⟨k₀, hk₀, hne⟩ := hother
    have hkt : k₀.val < L ∨ L + 1 ≤ k₀.val := by
      have : k₀.val ≠ L := fun h ↦ hk₀ (Fin.ext h)
      omega
    have hL0 :
        (∏ k : Fin m, partialHybridMarginals fixed D_U D_V L (L + 1) j k (w k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k₀) (by
        rw [partialHybridMarginals_of_not_mem _ _ _ hkt, PMF.pure_apply]
        simp [hne])
    have hR0 : (∑ a : Fin n → Bool, if w = Function.update fixed t₀ a then M a else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        have hne' : w ≠ Function.update fixed t₀ a := fun h ↦
          hne (by have := congrFun h k₀; simpa [hk₀] using this)
        simp [hne']
    convert hL0.trans hR0.symm

/-- Evaluating `partialHybridPMF fixed D_U D_V L (L + 1) (L + 1)` on an event `S` reduces to
evaluating `D_U` on the single-coordinate update `Function.update fixed ⟨L, hLm⟩`. -/
theorem pmfProb_partialHybrid_succ_eq_map {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) {L : ℕ} (hLm : L < m)
    (S : Set (Fin m → Fin n → Bool)) :
    pmfProb (partialHybridPMF fixed D_U D_V L (L + 1) (L + 1)) S =
      pmfProb D_U {x | Function.update fixed ⟨L, hLm⟩ x ∈ S} := by
  simp [partialHybridPMF_singleton_eq_map fixed D_U D_V hLm (.inr rfl), pmfProb_map]
  rfl

/-- Evaluating `partialHybridPMF fixed D_U D_V L (L + 1) L` on an event `S` reduces to
evaluating `D_V` on the single-coordinate update `Function.update fixed ⟨L, hLm⟩`. -/
theorem pmfProb_partialHybrid_self_eq_map {m n : ℕ} (fixed : Fin m → Fin n → Bool)
    (D_U D_V : PMF (Fin n → Bool)) {L : ℕ} (hLm : L < m)
    (S : Set (Fin m → Fin n → Bool)) :
    pmfProb (partialHybridPMF fixed D_U D_V L (L + 1) L) S =
      pmfProb D_V {x | Function.update fixed ⟨L, hLm⟩ x ∈ S} := by
  simp [partialHybridPMF_singleton_eq_map fixed D_U D_V hLm (.inl rfl), pmfProb_map]
  rfl

/-! ## Segment Prefix Slicing and Polynomial-Time Round Simulation -/

/-- Extracts the first `r` segments of a self-delimiting bit-list encoding `L`. -/
def takeSegList (r : ℕ) (L : List Bool) : List (List Bool) :=
  (List.range r).map (segGet L)

/-- Re-encodes the first `r` segments of `L` using `encodeBoolList`. -/
def sliceSegEnc (L : List Bool) (r : ℕ) : List Bool :=
  (List.range r).flatMap fun i ↦ encodeBoolList (segGet L i)

private lemma sliceSegEnc_eq_encodeBoolListList (L : List Bool) (r : ℕ) :
    sliceSegEnc L r = encodeBoolListList (takeSegList r L) := by
  rw [sliceSegEnc, encodeBoolListList_def, takeSegList, List.flatMap_map]

private lemma takeSegList_encodeBoolListList {r : ℕ} {hs : List (List Bool)}
    (hr : r ≤ hs.length) :
    takeSegList r (encodeBoolListList hs) = hs.take r := by
  rw [takeSegList]
  refine List.ext_getElem (by simp [hr]) fun i hi1 _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi1
  simp only [List.getElem_map, List.getElem_range, segGet_encodeBoolListList, List.getElem_take]
  exact List.getD_eq_getElem hs [] (by omega)

private lemma computableInPolyTime_sliceSegEnc (r : ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ sliceSegEnc L r) := by
  have h1 := computableInPolyTime_const (id : List Bool → List Bool) unaryUnit r
  have h2 := computableInPolyTime_segGet.comp computableInPolyTime_encodeBoolList
  exact h1.build_flatMap_bool h2

private lemma computableInPolyTime_of_reencode_slice
    {g : List Bool × List Bool × List (List Bool) → ℕ}
    (hg : ComputableInPolyTime
      (encodeProdList id (encodeProdList id encodeBoolListList)) natToBitsLSB g) (r : ℕ) :
    ComputableInPolyTime (encodeProdList id (encodeProdList id id)) (id : List Bool → List Bool)
      (fun p : List Bool × List Bool × List Bool ↦
        natToBitsLSB (g (p.1, p.2.1, takeSegList r p.2.2))) := by
  let idB : List Bool → List Bool := id
  let ea₁ := encodeProdList idB (encodeProdList idB encodeBoolListList)
  let ea₂ := encodeProdList idB (encodeProdList idB idB)
  have hψ : ComputableInPolyTime ea₂ ea₂
      (fun p : List Bool × List Bool × List Bool ↦ (p.1, p.2.1, sliceSegEnc p.2.2 r)) :=
    (computableInPolyTime_fst idB _).prodMk
      (((computableInPolyTime_snd idB (encodeProdList idB idB)).comp
          (computableInPolyTime_fst idB idB)).prodMk
        (((computableInPolyTime_snd idB (encodeProdList idB idB)).comp
            (computableInPolyTime_snd idB idB)).comp
          (computableInPolyTime_sliceSegEnc r)))
  rcases computableInPolyTime_iff.mp hψ with ⟨Mψ⟩
  rcases computableInPolyTime_iff.mp hg with ⟨Mg⟩
  have henc : ∀ p : List Bool × List Bool × List Bool,
      ea₁ (p.1, p.2.1, takeSegList r p.2.2) = ea₂ (p.1, p.2.1, sliceSegEnc p.2.2 r) := fun p ↦ by
    simp [ea₁, ea₂, idB, encodeProdList_apply, sliceSegEnc_eq_encodeBoolListList]
  let M₁ : Turing.TM2ComputableInPolyTime ea₂ ea₁
      (fun p : List Bool × List Bool × List Bool ↦ (p.1, p.2.1, takeSegList r p.2.2)) :=
    { tm := Mψ.tm
      inputAlphabet := Mψ.inputAlphabet
      outputAlphabet := Mψ.outputAlphabet
      time := Mψ.time
      outputsFun := fun p ↦ by
        have ho := Mψ.outputsFun p
        rw [← henc p] at ho
        exact ho }
  let M₂ : Turing.TM2ComputableInPolyTime ea₁ idB (fun q ↦ natToBitsLSB (g q)) :=
    { tm := Mg.tm
      inputAlphabet := Mg.inputAlphabet
      outputAlphabet := Mg.outputAlphabet
      time := Mg.time
      outputsFun := fun q ↦ Mg.outputsFun q }
  exact (computableInPolyTime_iff.mpr ⟨M₁⟩).comp (computableInPolyTime_iff.mpr ⟨M₂⟩)

/-- Uniform round-prefix matching decider: given `(a, adv)` where `adv` encodes
`[π, encodeBoolListList (js.map natToBitsLSB), encodeBoolListList hist, List.replicate r true]`,
checks `f s (a, π, hist.take s) = js[s]` for every `s < min r k`. -/
def kptRoundMatchDec (k : ℕ) (f : Fin k → List Bool × List Bool × List (List Bool) → ℕ)
    (p : List Bool × List Bool) : Bool :=
  let a := p.1
  let adv := p.2
  let π := segGet adv 0
  let jEnc := segGet adv 1
  let histEnc := segGet adv 2
  let r := (segGet adv 3).length
  (List.range k).all fun s ↦
    if hs : s < k then
      if s < r then
        listBeq (natToBitsLSB (f ⟨s, hs⟩ (a, π, takeSegList s histEnc))) (segGet jEnc s)
      else true
    else true

private lemma kptRoundMatchDec_polyTime (k : ℕ)
    (f : Fin k → List Bool × List Bool × List (List Bool) → ℕ)
    (hf : ∀ r : Fin k, ComputableInPolyTime
      (encodeProdList id (encodeProdList id encodeBoolListList)) natToBitsLSB (f r)) :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (kptRoundMatchDec k f) := by
  let idB : List Bool → List Bool := id
  let enc := encodeProdList idB idB
  let stepPred : ℕ → List Bool × List Bool → Bool := fun s p ↦
    if hs : s < k then
      if s < (segGet p.2 3).length then
        listBeq (natToBitsLSB (f ⟨s, hs⟩ (p.1, segGet p.2 0, takeSegList s (segGet p.2 2))))
          (segGet (segGet p.2 1) s)
      else true
    else true
  have hstep : ∀ s : ℕ, ComputableInPolyTime enc encodeBool (stepPred s) := by
    intro s
    by_cases hs : s < k
    · have hπ : ComputableInPolyTime enc idB (fun p : List Bool × List Bool ↦ segGet p.2 0) :=
        ((computableInPolyTime_snd idB idB).prodMk
          (computableInPolyTime_const enc unaryUnit 0)).comp computableInPolyTime_segGet
      have hjEnc : ComputableInPolyTime enc idB
          (fun p : List Bool × List Bool ↦ segGet p.2 1) :=
        ((computableInPolyTime_snd idB idB).prodMk
          (computableInPolyTime_const enc unaryUnit 1)).comp computableInPolyTime_segGet
      have hhEnc : ComputableInPolyTime enc idB
          (fun p : List Bool × List Bool ↦ segGet p.2 2) :=
        ((computableInPolyTime_snd idB idB).prodMk
          (computableInPolyTime_const enc unaryUnit 2)).comp computableInPolyTime_segGet
      have hr : ComputableInPolyTime enc unaryUnit
          (fun p : List Bool × List Bool ↦ (segGet p.2 3).length) :=
        (((computableInPolyTime_snd idB idB).prodMk
          (computableInPolyTime_const enc unaryUnit 3)).comp computableInPolyTime_segGet).comp
          (computableInPolyTime_length idB)
      have hcond : ComputableInPolyTime enc encodeBool
          (fun p : List Bool × List Bool ↦ decide (s < (segGet p.2 3).length)) :=
        ((computableInPolyTime_const enc unaryUnit s).prodMk hr).comp
          computableInPolyTime_lt_unary
      have harg : ComputableInPolyTime enc (encodeProdList idB (encodeProdList idB idB))
          (fun p : List Bool × List Bool ↦ (p.1, segGet p.2 0, segGet p.2 2)) :=
        (computableInPolyTime_fst idB idB).prodMk (hπ.prodMk hhEnc)
      have hfval : ComputableInPolyTime enc idB
          (fun p : List Bool × List Bool ↦
            natToBitsLSB (f ⟨s, hs⟩ (p.1, segGet p.2 0, takeSegList s (segGet p.2 2)))) :=
        harg.comp (computableInPolyTime_of_reencode_slice (hf ⟨s, hs⟩) s)
      have hjs : ComputableInPolyTime enc idB
          (fun p : List Bool × List Bool ↦ segGet (segGet p.2 1) s) :=
        (hjEnc.prodMk (computableInPolyTime_const enc unaryUnit s)).comp computableInPolyTime_segGet
      have hbeq : ComputableInPolyTime enc encodeBool
          (fun p : List Bool × List Bool ↦
            listBeq (natToBitsLSB (f ⟨s, hs⟩ (p.1, segGet p.2 0, takeSegList s (segGet p.2 2))))
              (segGet (segGet p.2 1) s)) :=
        (hfval.prodMk hjs).comp computableInPolyTime_listBeq
      exact (ComputableInPolyTime.ite hcond hbeq
        (computableInPolyTime_const enc encodeBool true)).of_eq fun p ↦ by
          dsimp only [stepPred]
          simp only [hs, ↓reduceDIte]
          by_cases hsr : s < (segGet p.2 3).length <;> simp [hsr]
    · exact (computableInPolyTime_const enc encodeBool true).of_eq fun p ↦ by
        simp [stepPred, hs]
  have hall : ∀ m₀ : ℕ, ComputableInPolyTime enc encodeBool
      (fun p : List Bool × List Bool ↦ (List.range m₀).all fun s ↦ stepPred s p) := by
    intro m₀
    induction m₀ with
    | zero => exact (computableInPolyTime_const enc encodeBool true).of_eq fun _ ↦ rfl
    | succ m₀ ih =>
      exact (ih.and (hstep m₀)).of_eq fun p ↦ by
        simp [List.range_succ, List.all_append]
  exact (hall k).of_eq fun p ↦ rfl

private lemma kptRoundMatchDec_eq_true_iff {k r : ℕ}
    (f : Fin k → List Bool × List Bool × List (List Bool) → ℕ)
    (a π : List Bool) (js : List ℕ) (hist : List (List Bool))
    (hrk : r ≤ k) (hrj : r ≤ js.length) (hrh : r ≤ hist.length) :
    kptRoundMatchDec k f (a, encodeBoolListList
        [π, encodeBoolListList (js.map natToBitsLSB), encodeBoolListList hist,
          List.replicate r true]) = true ↔
      ∀ (s : ℕ) (hs : s < r),
        f ⟨s, lt_of_lt_of_le hs hrk⟩ (a, π, hist.take s) = js[s]'(lt_of_lt_of_le hs hrj) := by
  let adv := encodeBoolListList
    [π, encodeBoolListList (js.map natToBitsLSB), encodeBoolListList hist, List.replicate r true]
  have h0 : segGet adv 0 = π := by
    dsimp only [adv]; rw [segGet_encodeBoolListList]; rfl
  have h1 : segGet adv 1 = encodeBoolListList (js.map natToBitsLSB) := by
    dsimp only [adv]; rw [segGet_encodeBoolListList]; rfl
  have h2 : segGet adv 2 = encodeBoolListList hist := by
    dsimp only [adv]; rw [segGet_encodeBoolListList]; rfl
  have h3 : (segGet adv 3).length = r := by
    dsimp only [adv]; rw [segGet_encodeBoolListList]; simp
  rw [kptRoundMatchDec]
  dsimp only
  rw [h0, h1, h2, h3, List.all_eq_true]
  constructor
  · intro h s hs
    have hsl := h s (List.mem_range.mpr (lt_of_lt_of_le hs hrk))
    simp only [lt_of_lt_of_le hs hrk, ↓reduceDIte, hs, ↓reduceIte, listBeq_iff,
      takeSegList_encodeBoolListList (le_trans hs.le hrh),
      segGet_encodeBoolListList] at hsl
    rw [List.getD_eq_getElem (js.map natToBitsLSB) [] (by simp; omega), List.getElem_map] at hsl
    exact natToBitsLSB_injective hsl
  · intro h s hs
    have hsk : s < k := List.mem_range.mp hs
    simp only [hsk, ↓reduceDIte]
    by_cases hsr : s < r
    · simp only [hsr, ↓reduceIte, listBeq_iff,
        takeSegList_encodeBoolListList (le_trans hsr.le hrh),
        segGet_encodeBoolListList]
      rw [List.getD_eq_getElem (js.map natToBitsLSB) [] (by simp; omega), List.getElem_map, h s hsr]
    · simp [hsr]

private lemma leafSize_le_gateSize_add_one {α : Type*} (φ : Formula α) :
    φ.leafSize ≤ φ.gateSize + 1 := by
  induction φ <;> simp <;> omega

private lemma gateSize_mapInput {α β : Type*} (f : α → β) (φ : Formula α) :
    (φ.mapInput f).gateSize = φ.gateSize := by
  induction φ <;> simp [*]

private lemma length_yVarsList_kptDisj_le {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) {n m j : ℕ} (hm : 1 ≤ m)
    (hj : j < (kptInductionDisjuncts W_U W_V n m).length) :
    (yVarsList (m * n) (kptInductionDisjuncts W_U W_V n m)[j]).length ≤
      W_U.sizePoly.eval n + W_V.sizePoly.eval n + 4 := by
  have hlen : (kptInductionDisjuncts W_U W_V n m).length = m + 1 :=
    length_kptInductionDisjuncts W_U W_V n m hm
  have hjm : j ≤ m := by omega
  have hle : (yVarsList (m * n) (kptInductionDisjuncts W_U W_V n m)[j]).length ≤
      (kptInductionDisjuncts W_U W_V n m)[j].gateSize + 1 :=
    (length_yVarsList_le_varOccCount _ _).trans
      ((varOccCount_le_leafSize _).trans (leafSize_le_gateSize_add_one _))
  refine hle.trans ?_
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [getElem_kptInductionDisjuncts_zero W_U W_V n m]
    simp only [kptUFormula_def, gateSize_compl, gateSize_mapInput]
    have := W_U.gateSize_formula_le n
    omega
  · rcases Nat.lt_or_eq_of_le hjm with hjlt | hjmEq
    · rw [getElem_kptInductionDisjuncts_mid W_U W_V n m j hjpos hjlt]
      simp only [kptVFormula_def, kptUFormula_def, gateSize_inf, gateSize_compl, gateSize_mapInput]
      have := W_U.gateSize_formula_le n
      have := W_V.gateSize_formula_le n
      omega
    · simp only [hjmEq, getElem_kptInductionDisjuncts_last W_U W_V n m hm,
        kptVFormula_def, gateSize_compl, gateSize_mapInput]
      have := W_V.gateSize_formula_le n
      omega

private lemma length_encodeBoolListList_le_of_all {Ls : List (List Bool)} {B : ℕ}
    (hB : ∀ x ∈ Ls, x.length ≤ B) :
    (encodeBoolListList Ls).length ≤ Ls.length * (2 * B + 2) := by
  induction Ls with
  | nil => simp
  | cons x xs ih =>
    have hx := hB x List.mem_cons_self
    have hxs := ih fun y hy ↦ hB y (List.mem_cons_of_mem _ hy)
    calc (encodeBoolListList (x :: xs)).length
        = 2 * x.length + 2 + (encodeBoolListList xs).length := by
          simp [encodeBoolListList_cons, length_encodeBoolList]
      _ ≤ 2 * B + 2 + xs.length * (2 * B + 2) := by omega
      _ = (x :: xs).length * (2 * B + 2) := by simp [Nat.add_one_mul, Nat.add_comm]

private lemma exists_advice_poly_bound {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (k m : ℕ) (hm : 1 ≤ m)
    (qπ : Polynomial ℕ) :
    ∃ qAdv : Polynomial ℕ, ∀ (n r : ℕ) (π : List Bool) (js : List ℕ)
      (hist : List (List Bool)),
      r ≤ k → js.length ≤ k → (∀ j ∈ js, j ≤ m) →
      hist.length ≤ k → (∀ b ∈ hist, b.length ≤ W_U.sizePoly.eval n + W_V.sizePoly.eval n + 4) →
      π.length ≤ qπ.eval n →
      (encodeBoolListList
        [π, encodeBoolListList (js.map natToBitsLSB), encodeBoolListList hist,
          List.replicate r true]).length ≤ qAdv.eval (m * n) := by
  let S : Polynomial ℕ := W_U.sizePoly + W_V.sizePoly + Polynomial.C 4
  let Bjs : ℕ := k * (2 * m + 2)
  let qHist : Polynomial ℕ := Polynomial.C k * (Polynomial.C 2 * S + Polynomial.C 2)
  let qAdv : Polynomial ℕ :=
    Polynomial.C 2 * qπ + Polynomial.C (2 * Bjs + 2 * k + 8) + Polynomial.C 2 * qHist
  refine ⟨qAdv, fun n r π js hist hrk hjlen hjs hhistlen hhist hπ ↦ ?_⟩
  have hnmn : n ≤ m * n := Nat.le_mul_of_pos_left n hm
  have hπ' : π.length ≤ qπ.eval (m * n) := hπ.trans (qπ.monotone_eval_nat hnmn)
  have hjsLen : (encodeBoolListList (js.map natToBitsLSB)).length ≤ Bjs := by
    have hmem : ∀ x ∈ js.map natToBitsLSB, x.length ≤ m := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact (length_natToBitsLSB_le j).trans (hjs j hj)
    exact (length_encodeBoolListList_le_of_all hmem).trans
      (Nat.mul_le_mul_right _ (by simpa using hjlen))
  have hhistLen : (encodeBoolListList hist).length ≤ qHist.eval (m * n) := by
    have hmem : ∀ b ∈ hist, b.length ≤ S.eval (m * n) := fun b hb ↦ by
      have hb' := hhist b hb
      have hS1 := W_U.sizePoly.monotone_eval_nat hnmn
      have hS2 := W_V.sizePoly.monotone_eval_nat hnmn
      dsimp only at hS1 hS2
      simp only [S, Polynomial.eval_add, Polynomial.eval_C]
      omega
    refine (length_encodeBoolListList_le_of_all hmem).trans ?_
    simp only [qHist, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    exact Nat.mul_le_mul_right _ hhistlen
  simp only [encodeBoolListList_cons, encodeBoolListList_nil, List.append_nil,
    List.length_append, length_encodeBoolList, List.length_replicate]
  simp only [qAdv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  omega

/-! ## Canonical Falsification Witnesses and `KPTWinAt` Prefix Propagation -/

private noncomputable def uCanonWitness {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m j : ℕ) (hjm : j < m)
    (x : Fin n → Bool) : List Bool :=
  @dite _ _ (Classical.propDecidable _)
    (fun hx : List.ofFn x ∈ U ↦
      Classical.choose (exists_falsify_kptDisj_of_mem_U W_U W_V hjm hx))
    (fun _ ↦ List.replicate (yVarsList (m * n) ((kptInductionDisjuncts W_U W_V n m)[j]'(by
      rw [length_kptInductionDisjuncts _ _ _ _
        (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le j) hjm))]
      exact Nat.lt_succ_of_lt hjm))).length false)

private noncomputable def vCanonWitness {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) (him : i < m)
    (x : Fin n → Bool) : List Bool :=
  @dite _ _ (Classical.propDecidable _)
    (fun hx : List.ofFn x ∈ Vset ↦
      Classical.choose (exists_falsify_kptDisj_of_mem_V W_U W_V him hx))
    (fun _ ↦ List.replicate (yVarsList (m * n) ((kptInductionDisjuncts W_U W_V n m)[i + 1]'(by
      rw [length_kptInductionDisjuncts _ _ _ _
        (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i) him))]
      exact Nat.add_lt_add_right him 1))).length false)

private noncomputable def canonDisjB {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) (hm : 1 ≤ m)
    (fixed : Fin m → Fin n → Bool) (j : Fin (kptInductionDisjuncts W_U W_V n m).length) :
    List Bool :=
  @dite _ (∃ hjlt : j.val < m, List.ofFn (fixed ⟨j.val, hjlt⟩) ∈ U)
    (Classical.propDecidable _)
    (fun hjm ↦ uCanonWitness W_U W_V n m j.val hjm.1 (fixed ⟨j.val, hjm.1⟩))
    (fun _ ↦ if hj1 : 1 ≤ j.val then
      have hlt : j.val < m + 1 := (length_kptInductionDisjuncts W_U W_V n m hm) ▸ j.isLt
      have hjm1 : j.val - 1 < m := Nat.sub_lt_left_of_lt_add hj1 (Nat.add_comm m 1 ▸ hlt)
      vCanonWitness W_U W_V n m (j.val - 1) hjm1 (fixed ⟨j.val - 1, hjm1⟩)
    else
      List.replicate (yVarsList (m * n) (kptInductionDisjuncts W_U W_V n m)[j]).length false)

private lemma length_canonDisjB {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) (hm : 1 ≤ m)
    (fixed : Fin m → Fin n → Bool) (j : Fin (kptInductionDisjuncts W_U W_V n m).length) :
    (canonDisjB W_U W_V n m hm fixed j).length =
      (yVarsList (m * n) (kptInductionDisjuncts W_U W_V n m)[j]).length := by
  classical
  dsimp only [canonDisjB]
  split_ifs with h1 h2
  · simp only [uCanonWitness, h1.2, ↓reduceDIte]
    exact (Classical.choose_spec (exists_falsify_kptDisj_of_mem_U W_U W_V h1.1 h1.2)).1
  · dsimp only [vCanonWitness]
    split_ifs with hV
    · have hjm1 : j.val - 1 < m := by
        have hlen := length_kptInductionDisjuncts W_U W_V n m hm
        have := j.isLt
        omega
      have hspec := (Classical.choose_spec (exists_falsify_kptDisj_of_mem_V W_U W_V hjm1 hV)).1
      have hjEq : j.val - 1 + 1 = j.val := Nat.sub_add_cancel h2
      have hidxEq : (kptInductionDisjuncts W_U W_V n m)[j.val - 1 + 1]'(by
          have := j.isLt; omega) =
          (kptInductionDisjuncts W_U W_V n m)[j] := by
        simp only [hjEq]
        rfl
      rw [hspec, hidxEq]
    · have hjEq : j.val - 1 + 1 = j.val := Nat.sub_add_cancel h2
      simp only [List.length_replicate, hjEq]
      rfl
  · simp

private lemma canonDisjB_eq_of_lt {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) {n m L : ℕ} (hm : 1 ≤ m) (hLm : L ≤ m)
    {fixed fixed' : Fin m → Fin n → Bool}
    (hU : ∀ k : Fin m, k.val < L → List.ofFn (fixed k) ∈ U)
    (hfix : ∀ k : Fin m, k.val < L → fixed' k = fixed k)
    (j : Fin (kptInductionDisjuncts W_U W_V n m).length) (hjL : j.val < L) :
    canonDisjB W_U W_V n m hm fixed' j = canonDisjB W_U W_V n m hm fixed j := by
  classical
  have hjm : j.val < m := lt_of_lt_of_le hjL hLm
  have hmem : List.ofFn (fixed ⟨j.val, hjm⟩) ∈ U := hU ⟨j.val, hjm⟩ hjL
  have hxeq : fixed' ⟨j.val, hjm⟩ = fixed ⟨j.val, hjm⟩ := hfix ⟨j.val, hjm⟩ hjL
  have hmem' : List.ofFn (fixed' ⟨j.val, hjm⟩) ∈ U := hxeq ▸ hmem
  have hcond : ∃ hjlt : j.val < m, List.ofFn (fixed ⟨j.val, hjlt⟩) ∈ U := ⟨hjm, hmem⟩
  have hcond' : ∃ hjlt : j.val < m, List.ofFn (fixed' ⟨j.val, hjlt⟩) ∈ U := ⟨hjm, hmem'⟩
  rw [canonDisjB, canonDisjB, dite_eq_left_of_eq_true (eq_true hcond'),
    dite_eq_left_of_eq_true (eq_true hcond)]
  rw [hxeq]

private lemma canonDisjB_eq_of_ge {U Vset : Set (List Bool)} (hUV : Disjoint U Vset)
    (W_U : NPWitness U) (W_V : NPWitness Vset) {n m R : ℕ} (hm : 1 ≤ m)
    {fixed fixed' : Fin m → Fin n → Bool}
    (hV : ∀ k : Fin m, R ≤ k.val → List.ofFn (fixed k) ∈ Vset)
    (hfix : ∀ k : Fin m, R ≤ k.val → fixed' k = fixed k)
    (j : Fin (kptInductionDisjuncts W_U W_V n m).length) (hj1 : 1 ≤ j.val)
    (hjR : R ≤ j.val - 1) :
    canonDisjB W_U W_V n m hm fixed' j = canonDisjB W_U W_V n m hm fixed j := by
  classical
  have hlen : (kptInductionDisjuncts W_U W_V n m).length = m + 1 :=
    length_kptInductionDisjuncts W_U W_V n m hm
  have hjm : j.val - 1 < m := by have := j.isLt; omega
  have hnotU : ¬ ∃ hjlt : j.val < m, List.ofFn (fixed ⟨j.val, hjlt⟩) ∈ U := by
    rintro ⟨hjlt, hjU⟩
    exact Set.disjoint_left.mp hUV hjU (hV ⟨j.val, hjlt⟩ (Nat.le_trans hjR (Nat.sub_le _ 1)))
  have hnotU' : ¬ ∃ hjlt : j.val < m, List.ofFn (fixed' ⟨j.val, hjlt⟩) ∈ U := by
    rintro ⟨hjlt, hjU⟩
    have hjV := hV ⟨j.val, hjlt⟩ (Nat.le_trans hjR (Nat.sub_le _ 1))
    rw [← hfix ⟨j.val, hjlt⟩ (Nat.le_trans hjR (Nat.sub_le _ 1))] at hjV
    exact Set.disjoint_left.mp hUV hjU hjV
  have hxeq : fixed' ⟨j.val - 1, hjm⟩ = fixed ⟨j.val - 1, hjm⟩ := hfix ⟨j.val - 1, hjm⟩ hjR
  rw [canonDisjB, canonDisjB, dite_eq_right_of_eq_false (eq_false hnotU'),
    dite_eq_right_of_eq_false (eq_false hnotU), dite_eq_left_of_eq_true (eq_true hj1),
    dite_eq_left_of_eq_true (eq_true hj1)]
  dsimp only
  rw [hxeq]

private lemma canonDisjB_falsifies {U Vset : Set (List Bool)} (hUV : Disjoint U Vset)
    (W_U : NPWitness U) (W_V : NPWitness Vset) {n m L R : ℕ} (hm : 1 ≤ m) (hLm : L ≤ m)
    {fixed : Fin m → Fin n → Bool}
    (hU : ∀ k : Fin m, k.val < L → List.ofFn (fixed k) ∈ U)
    (hV : ∀ k : Fin m, R ≤ k.val → List.ofFn (fixed k) ∈ Vset)
    {j : Fin (kptInductionDisjuncts W_U W_V n m).length}
    (hjLoc : j.val < L ∨ (1 ≤ j.val ∧ R ≤ j.val - 1))
    {w : Fin m → Fin n → Bool} (hw : ∀ k : Fin m, k.val < L ∨ R ≤ k.val → w k = fixed k) :
    (((kptInductionDisjuncts W_U W_V n m)[j]).substPrefix
      (List.ofFn (flattenCoords w))).eval
        (envOfList (yVarsList (m * n) (kptInductionDisjuncts W_U W_V n m)[j])
          (canonDisjB W_U W_V n m hm fixed j)) = false := by
  classical
  have hlen : (kptInductionDisjuncts W_U W_V n m).length = m + 1 :=
    length_kptInductionDisjuncts W_U W_V n m hm
  rcases hjLoc with hjL | ⟨hj1, hjR⟩
  · have hjm : j.val < m := lt_of_lt_of_le hjL hLm
    have hmem : List.ofFn (fixed ⟨j.val, hjm⟩) ∈ U := hU ⟨j.val, hjm⟩ hjL
    have hcond : ∃ hjlt : j.val < m, List.ofFn (fixed ⟨j.val, hjlt⟩) ∈ U := ⟨hjm, hmem⟩
    have heq : canonDisjB W_U W_V n m hm fixed j =
        Classical.choose (exists_falsify_kptDisj_of_mem_U W_U W_V hjm hmem) := by
      rw [canonDisjB, dite_eq_left_of_eq_true (eq_true hcond), uCanonWitness,
        dite_eq_left_of_eq_true (eq_true hmem)]
    rw [heq]
    exact (Classical.choose_spec (exists_falsify_kptDisj_of_mem_U W_U W_V hjm hmem)).2 w
      (hw ⟨j.val, hjm⟩ (.inl hjL))
  · have hjm : j.val - 1 < m := by have := j.isLt; omega
    have hmem : List.ofFn (fixed ⟨j.val - 1, hjm⟩) ∈ Vset := hV ⟨j.val - 1, hjm⟩ hjR
    have hnotU : ¬ ∃ hjlt : j.val < m, List.ofFn (fixed ⟨j.val, hjlt⟩) ∈ U := by
      rintro ⟨hjlt, hjU⟩
      exact Set.disjoint_left.mp hUV hjU (hV ⟨j.val, hjlt⟩ (Nat.le_trans hjR (Nat.sub_le _ 1)))
    have heq : canonDisjB W_U W_V n m hm fixed j =
        Classical.choose (exists_falsify_kptDisj_of_mem_V W_U W_V hjm hmem) := by
      rw [canonDisjB, dite_eq_right_of_eq_false (eq_false hnotU),
        dite_eq_left_of_eq_true (eq_true hj1),
        vCanonWitness, dite_eq_left_of_eq_true (eq_true hmem)]
    have hspec := (Classical.choose_spec (exists_falsify_kptDisj_of_mem_V W_U W_V hjm hmem)).2 w
      (hw ⟨j.val - 1, hjm⟩ (.inr hjR))
    have hjEq : j.val - 1 + 1 = j.val := Nat.sub_add_cancel hj1
    simpa [heq, hjEq] using hspec

private lemma kptWinAt_of_prefix_match {V : List Bool × List Bool → Bool}
    {U Vset : Set (List Bool)} (hUV : Disjoint U Vset)
    (W_U : NPWitness U) (W_V : NPWitness Vset) {n m L R k : ℕ} (hm : 1 ≤ m) (hLm : L ≤ m)
    {f : Fin k → List Bool × List Bool × List (List Bool) → ℕ}
    (hKPT : ∀ (Ds : List (Formula ℕ)) (π a : List Bool),
      Proves V (disjList Ds) π → DisjointYVars a.length Ds →
      ∀ b : Fin Ds.length → List Bool,
        (∀ j : Fin Ds.length, (b j).length = (yVarsList a.length Ds[j]).length) →
        KPTWinAt Ds k f a π b 0 [])
    {π : List Bool} (hπ : Proves V (kptInductionFormula W_U W_V n m) π)
    {fixed : Fin m → Fin n → Bool}
    (hU : ∀ p : Fin m, p.val < L → List.ofFn (fixed p) ∈ U)
    (hV : ∀ p : Fin m, R ≤ p.val → List.ofFn (fixed p) ∈ Vset)
    {r : ℕ} (hrk : r < k) (js : List ℕ) (hist : List (List Bool))
    (hjsLen : js.length = r) (hhistLen : hist.length = r)
    (hHistSpec : ∀ (s : ℕ) (hs : s < r),
      ∃ hjs : js[s]'(hs.trans_eq hjsLen.symm) < (kptInductionDisjuncts W_U W_V n m).length,
        hist[s]'(hs.trans_eq hhistLen.symm) =
          canonDisjB W_U W_V n m hm fixed ⟨js[s]'(hs.trans_eq hjsLen.symm), hjs⟩ ∧
        (js[s]'(hs.trans_eq hjsLen.symm) < L ∨ (1 ≤ js[s]'(hs.trans_eq hjsLen.symm) ∧
          R ≤ js[s]'(hs.trans_eq hjsLen.symm) - 1)))
    {w : Fin m → Fin n → Bool} (hw : ∀ p : Fin m, p.val < L ∨ R ≤ p.val → w p = fixed p)
    (hMatch : ∀ (s : ℕ) (hs : s < r),
      f ⟨s, lt_trans hs hrk⟩ (List.ofFn (flattenCoords w), π, hist.take s) =
        js[s]'(hs.trans_eq hjsLen.symm)) :
    ∀ (t : ℕ) (_htr : t ≤ r),
      KPTWinAt (kptInductionDisjuncts W_U W_V n m) k f (List.ofFn (flattenCoords w)) π
        (canonDisjB W_U W_V n m hm fixed) t (hist.take t) := by
  let Ds := kptInductionDisjuncts W_U W_V n m
  let a := List.ofFn (flattenCoords w)
  have haLen : a.length = m * n := List.length_ofFn
  have hWin0 : KPTWinAt Ds k f a π (canonDisjB W_U W_V n m hm fixed) 0 [] :=
    hKPT Ds π a (by simpa [kptInductionFormula_def] using hπ)
      (by simpa [haLen] using disjointYVars_kptInductionDisjuncts W_U W_V n m hm)
      (canonDisjB W_U W_V n m hm fixed)
      (fun j ↦ by simpa [haLen] using length_canonDisjB W_U W_V n m hm fixed j)
  intro t
  induction t with
  | zero => intro _; simpa using hWin0
  | succ t ih =>
    intro htr
    have htl : t < r := Nat.lt_of_succ_le htr
    have ht1k : t + 1 < k := lt_of_le_of_lt htr hrk
    obtain ⟨hjs, hhistEq, hjLoc⟩ := hHistSpec t htl
    have hfEq := hMatch t htl
    have hFals0 := canonDisjB_falsifies hUV W_U W_V hm hLm hU hV
      (j := ⟨js[t]'(htl.trans_eq hjsLen.symm), hjs⟩) hjLoc hw
    have hFals : ((Ds[js[t]'(htl.trans_eq hjsLen.symm)]).substPrefix a).eval
        (envOfList (yVarsList a.length Ds[js[t]'(htl.trans_eq hjsLen.symm)])
          (canonDisjB W_U W_V n m hm fixed ⟨js[t]'(htl.trans_eq hjsLen.symm), hjs⟩)) =
        false := by
      simpa [Ds, a, haLen] using hFals0
    have hStep := kptWinAt_step_of_eval_false ht1k (ih (Nat.le_of_lt htl)) hfEq hjs hFals
    have htake : hist.take (t + 1) =
        hist.take t ++ [canonDisjB W_U W_V n m hm fixed
          ⟨js[t]'(htl.trans_eq hjsLen.symm), hjs⟩] := by
      rw [List.take_succ_eq_append_getElem (by omega : t < hist.length), hhistEq]
    rwa [htake]

/-! ## Binary-Search Reduction Loop and Final Separating Circuit -/

/-- Multi-round binary-search advice reduction (`limitation-lmcs.tex`, lines 274–326): given a
`k`-round KPT strategy `f` and Claim 1 polynomial-size proofs `π` for `m = 3 * 2 ^ (k - 1)`,
constructs a single polynomial `pC : Polynomial ℕ` such that at any hard slice `(n, c, D)` with
`2 ≤ n`, `1 ≤ c`, and `pC.eval n ≤ n ^ c`, there exists a circuit `C_U : Circuit (Fin n)` of size
at most `pC.eval n` accepting `0` mass on `D_V` and at least
`(m + 1) ^ (-(k - 1)) - 16 * m * k * n ^ (-c)` mass on `D_U`. -/
theorem exists_kpt_sepCircuit {V : List Bool × List Bool → Bool} {k : ℕ} (hk : 1 ≤ k)
    (f : Fin k → List Bool × List Bool × List (List Bool) → ℕ)
    (hf : ∀ r : Fin k, ComputableInPolyTime
      (encodeProdList id (encodeProdList id encodeBoolListList)) natToBitsLSB (f r))
    (hKPT : ∀ (Ds : List (Formula ℕ)) (π a : List Bool),
      Proves V (disjList Ds) π → DisjointYVars a.length Ds →
      ∀ b : Fin Ds.length → List Bool,
        (∀ j : Fin Ds.length, (b j).length = (yVarsList a.length Ds[j]).length) →
        KPTWinAt Ds k f a π b 0 [])
    {U Vset : Set (List Bool)} (hUV : Disjoint U Vset)
    (W_U : NPWitness U) (W_V : NPWitness Vset) (qπ : Polynomial ℕ)
    (hqπ : ∀ n : ℕ, ∃ π : List Bool,
      π.length ≤ qπ.eval n ∧ Proves V (kptInductionFormula W_U W_V n (3 * 2 ^ (k - 1))) π) :
    ∃ pC : Polynomial ℕ, ∀ (c n : ℕ) (D : PMF (Fin n → Bool)),
      2 ≤ n → 1 ≤ c → IsHardSliceDist U Vset n c D → pC.eval n ≤ n ^ c →
      ∃ C_U : Circuit (Fin n), C_U.size ≤ pC.eval n ∧
        pmfProb (condPMF D (langSlice Vset n)) {x | C_U.eval x = true} = 0 ∧
        ((3 * 2 ^ (k - 1) + 1 : ℝ) ^ (k - 1))⁻¹ -
            16 * ((3 * 2 ^ (k - 1) : ℕ) : ℝ) * (k : ℝ) * (n : ℝ)⁻¹ ^ c ≤
          pmfProb (condPMF D (langSlice U n)) {x | C_U.eval x = true} := by
  let m : ℕ := 3 * 2 ^ (k - 1)
  have hm3 : 3 ≤ m := by
    have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    dsimp only [m]
    omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨qAdv, hqAdv⟩ := exists_advice_poly_bound W_U W_V k m hm1 qπ
  obtain ⟨pRaw, hpRaw⟩ := (kptRoundMatchDec_polyTime k f hf).exists_circuit_of_advice qAdv
  refine ⟨pRaw.comp (Polynomial.C m * Polynomial.X), fun c n D hn hc hD hpC ↦ ?_⟩
  have hpRaw_le : pRaw.eval (m * n) ≤ n ^ c := by
    simpa [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      using hpC
  have hpC_eq : (pRaw.comp (Polynomial.C m * Polynomial.X)).eval n = pRaw.eval (m * n) := by
    simp [Polynomial.eval_comp]
  obtain ⟨π, hπlen, hπ⟩ := hqπ n
  let D_U := condPMF D (langSlice U n)
  let D_V := condPMF D (langSlice Vset n)
  obtain ⟨hUpos, hVpos⟩ := pmfProb_langSlice_pos_of_two_le hn hc hUV hD
  have hDU_supp : ∀ x ∈ D_U.support, List.ofFn x ∈ U := fun x hx ↦
    mem_langSlice_iff.mp (mem_support_condPMF_imp D (langSlice U n) hUpos hx).2
  have hDV_supp : ∀ x ∈ D_V.support, List.ofFn x ∈ Vset := fun x hx ↦
    mem_langSlice_iff.mp (mem_support_condPMF_imp D (langSlice Vset n) hVpos hx).2
  obtain ⟨u₀, hu₀⟩ := (pmfProb_pos_iff_exists_mem_support D (langSlice U n)).mp hUpos
  obtain ⟨v₀, hv₀⟩ := (pmfProb_pos_iff_exists_mem_support D (langSlice Vset n)).mp hVpos
  have hu₀U : List.ofFn u₀ ∈ U := mem_langSlice_iff.mp hu₀.2
  have hv₀V : List.ofFn v₀ ∈ Vset := mem_langSlice_iff.mp hv₀.2
  let fixed₀ : Fin m → Fin n → Bool := fun p ↦ if p.val < 1 then u₀ else v₀
  have hU₀ : ∀ p : Fin m, p.val < 1 → List.ofFn (fixed₀ p) ∈ U := fun p hp ↦ by
    simp only [fixed₀, hp, ↓reduceIte]
    exact hu₀U
  have hV₀ : ∀ p : Fin m, m - 1 ≤ p.val → List.ofFn (fixed₀ p) ∈ Vset := fun p hp ↦ by
    have hnot : ¬ (p.val < 1) := by omega
    simp only [fixed₀, hnot, ↓reduceIte]
    exact hv₀V
  let Ds := kptInductionDisjuncts W_U W_V n m
  have hDsLen : Ds.length = m + 1 := length_kptInductionDisjuncts W_U W_V n m hm1
  have hSynth : ∀ (r : ℕ) (js : List ℕ) (hist : List (List Bool))
      (hrk : r ≤ k) (hrj : r ≤ js.length) (_hjlen : js.length ≤ k) (_hjs : ∀ j ∈ js, j ≤ m)
      (hrh : r ≤ hist.length) (_hhistlen : hist.length ≤ k)
      (_hhist : ∀ b ∈ hist, b.length ≤ W_U.sizePoly.eval n + W_V.sizePoly.eval n + 4),
      ∃ C : Circuit (Fin (m * n)), C.size ≤ pRaw.eval (m * n) ∧
        ∀ w : Fin m → Fin n → Bool, w ∈ circuitBlockEvent C ↔
          ∀ (s : ℕ) (hs : s < r),
            f ⟨s, lt_of_lt_of_le hs hrk⟩ (List.ofFn (flattenCoords w), π, hist.take s) =
              js[s]'(lt_of_lt_of_le hs hrj) := by
    intro r js hist hrk hrj hjlen hjs hrh hhistlen hhist
    let adv := encodeBoolListList
      [π, encodeBoolListList (js.map natToBitsLSB), encodeBoolListList hist, List.replicate r true]
    have hadv : adv.length ≤ qAdv.eval (m * n) :=
      hqAdv n r π js hist hrk hjlen hjs hhistlen hhist hπlen
    obtain ⟨C, hCsz, hCev⟩ := hpRaw (m * n) adv hadv
    refine ⟨C, hCsz, fun w ↦ ?_⟩
    rw [mem_circuitBlockEvent_iff, hCev (flattenCoords w)]
    exact kptRoundMatchDec_eq_true_iff f (List.ofFn (flattenCoords w)) π js hist hrk hrj hrh
  have hLoop : ∀ r : ℕ, r ≤ k - 1 → ∃ (L R : ℕ) (fixed : Fin m → Fin n → Bool)
      (js : List ℕ) (hist : List (List Bool)) (C : Circuit (Fin (m * n))),
      1 ≤ L ∧ R ≤ m - 1 ∧ 3 * 2 ^ (k - 1 - r) - 2 ≤ R - L ∧
      (∀ p : Fin m, p.val < L → List.ofFn (fixed p) ∈ U) ∧
      (∀ p : Fin m, R ≤ p.val → List.ofFn (fixed p) ∈ Vset) ∧
      js.length = r ∧ hist.length = r ∧
      (∀ j ∈ js, j ≤ m) ∧
      (∀ b ∈ hist, b.length ≤ W_U.sizePoly.eval n + W_V.sizePoly.eval n + 4) ∧
      (∀ (s : ℕ), s < r → ∀ (hsj : s < js.length) (hsh : s < hist.length),
        ∃ hjs : js[s] < Ds.length,
          hist[s] = canonDisjB W_U W_V n m hm1 fixed ⟨js[s], hjs⟩ ∧
          (js[s] < L ∨ (1 ≤ js[s] ∧ R ≤ js[s] - 1))) ∧
      C.size ≤ pRaw.eval (m * n) ∧
      (∀ w : Fin m → Fin n → Bool, w ∈ circuitBlockEvent C ↔
        ∀ (s : ℕ), s < r → ∀ (hsk : s < k) (hsj : s < js.length),
          f ⟨s, hsk⟩ (List.ofFn (flattenCoords w), π, hist.take s) = js[s]) ∧
      ((m + 1 : ℝ) ^ r)⁻¹ - 8 * (m : ℝ) * (r : ℝ) * (n : ℝ)⁻¹ ^ c ≤
        ((Finset.Icc L R).card : ℝ)⁻¹ * ∑ i ∈ Finset.Icc L R,
          pmfProb (partialHybridPMF fixed D_U D_V L R i) (circuitBlockEvent C) := by
    intro r
    induction r with
    | zero =>
      intro _
      obtain ⟨C₀, hC₀sz, hC₀ev⟩ := hSynth 0 [] [] (Nat.zero_le k) le_rfl (Nat.zero_le k)
        (by simp) le_rfl (Nat.zero_le k) (by simp)
      refine ⟨1, m - 1, fixed₀, [], [], C₀, le_rfl, le_rfl, ?_, hU₀, hV₀, rfl, rfl, by simp,
        by simp, fun _ hs ↦ absurd hs (Nat.not_lt_zero _), hC₀sz,
        fun w ↦ ⟨fun hw s hs _ _ ↦ absurd hs (Nat.not_lt_zero _),
          fun _ ↦ (hC₀ev w).mpr fun s hs ↦ absurd hs (Nat.not_lt_zero _)⟩, ?_⟩
      · rw [Nat.sub_zero]
        dsimp only [m]
        omega
      · have hI : (Finset.Icc 1 (m - 1)).Nonempty :=
          Finset.nonempty_Icc.mpr (by omega)
        have heq1 : ∀ i ∈ Finset.Icc 1 (m - 1),
            pmfProb (partialHybridPMF fixed₀ D_U D_V 1 (m - 1) i) (circuitBlockEvent C₀) = 1 :=
          fun i _ ↦ by
            rw [pmfProb_congr_support _ (T := Set.univ) fun w _ ↦ by
              simp [hC₀ev w], pmfProb_univ]
        rw [Finset.sum_congr rfl heq1, Finset.sum_const, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hI.card_pos.ne')]
        simp
    | succ r ih =>
      intro hr1
      obtain ⟨L, R, fixed, js, hist, C, hL1, hRm1, hgap, hU, hV, hjsLen, hhistLen,
        hjsBd, hhistBd, hHistSpec, hCsz, hCev, hAvg⟩ := ih (by omega)
      let a := k - 1 - (r + 1)
      have ha1 : k - 1 - r = a + 1 := by omega
      have ha2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have hgap' : 6 * 2 ^ a - 2 ≤ R - L := by
        rw [ha1, pow_succ'] at hgap
        omega
      have hI : (Finset.Icc L R).Nonempty := Finset.nonempty_Icc.mpr (by omega)
      have hcard_pos : (0 : ℝ) < (Finset.Icc L R).card := Nat.cast_pos.mpr hI.card_pos
      have hsum_ge : (Finset.Icc L R).card *
          (((m + 1 : ℝ) ^ r)⁻¹ - 8 * (m : ℝ) * (r : ℝ) * (n : ℝ)⁻¹ ^ c) ≤
          ∑ i ∈ Finset.Icc L R,
            pmfProb (partialHybridPMF fixed D_U D_V L R i) (circuitBlockEvent C) := by
        rw [mul_comm]
        exact (le_div_iff₀ hcard_pos).mp (by simpa [div_eq_inv_mul] using hAvg)
      obtain ⟨i₀, hi₀mem, hi₀⟩ := exists_ge_div_card_of_sum_ge (Finset.Icc L R) hI _ hsum_ge
      rw [mul_div_cancel_left₀ _ hcard_pos.ne'] at hi₀
      have hi₀LR := Finset.mem_Icc.mp hi₀mem
      let D₀ := partialHybridPMF fixed D_U D_V L R i₀
      have hcover : ∀ w ∈ D₀.support, w ∈ circuitBlockEvent C →
          f ⟨r, by omega⟩ (List.ofFn (flattenCoords w), π, hist) ∈ Finset.range (m + 1) := by
        intro w hwSupp hwC
        have hwMatch : ∀ (s : ℕ) (hs : s < r), f ⟨s, by omega⟩
            (List.ofFn (flattenCoords w), π, hist.take s) = js[s]'(by omega) := fun s hs ↦
          (hCev w).mp hwC s hs (by omega) (by omega)
        have hwFix : ∀ p : Fin m, p.val < L ∨ R ≤ p.val → w p = fixed p := fun p hp ↦
          (mem_support_partialHybridPMF_imp hwSupp p).1 hp
        have hHistSpec' : ∀ (s : ℕ) (hs : s < r),
            ∃ hjs : js[s]'(hs.trans_eq hjsLen.symm) < Ds.length,
              hist[s]'(hs.trans_eq hhistLen.symm) =
                canonDisjB W_U W_V n m hm1 fixed ⟨js[s]'(hs.trans_eq hjsLen.symm), hjs⟩ ∧
              (js[s]'(hs.trans_eq hjsLen.symm) < L ∨
                (1 ≤ js[s]'(hs.trans_eq hjsLen.symm) ∧
                  R ≤ js[s]'(hs.trans_eq hjsLen.symm) - 1)) := fun s hs ↦
          hHistSpec s hs (hs.trans_eq hjsLen.symm) (hs.trans_eq hhistLen.symm)
        have hWin := kptWinAt_of_prefix_match hUV W_U W_V hm1 (by omega) hKPT hπ hU hV (by omega)
          js hist hjsLen hhistLen hHistSpec' hwFix hwMatch r le_rfl
        have htake : hist.take r = hist := List.take_of_length_le hhistLen.le
        rw [htake] at hWin
        obtain ⟨hidx, _⟩ := (kptWinAt_of_lt (by omega : r < k)).mp hWin
        rw [Finset.mem_range]
        simpa [Ds, hDsLen] using hidx
      obtain ⟨j_r, hj_r_mem, hj_r⟩ := exists_mostFrequent_value D₀ (circuitBlockEvent C)
        (fun w ↦ f ⟨r, by omega⟩ (List.ofFn (flattenCoords w), π, hist))
        (Finset.range (m + 1)) (Finset.nonempty_range_iff.mpr (by omega)) hcover
      have hj_r_lt : j_r < m + 1 := Finset.mem_range.mp hj_r_mem
      have hj_r_le : j_r ≤ m := by omega
      have hj_r_ds : j_r < Ds.length := hDsLen ▸ hj_r_lt
      let js' := js ++ [j_r]
      have hjs'Len : js'.length = r + 1 := by simp [js', hjsLen]
      have hjs'Bd : ∀ j ∈ js', j ≤ m := by
        intro j hj
        rcases List.mem_append.mp hj with h1 | h2
        · exact hjsBd j h1
        · rw [List.mem_singleton.mp h2]; exact hj_r_le
      have hhistPadBd : ∀ b ∈ hist ++ [[]],
          b.length ≤ W_U.sizePoly.eval n + W_V.sizePoly.eval n + 4 := by
        intro b hb
        rcases List.mem_append.mp hb with h1 | h2
        · exact hhistBd b h1
        · rw [List.mem_singleton.mp h2]; simp
      obtain ⟨C', hC'sz, hC'ev⟩ := hSynth (r + 1) js' (hist ++ [[]]) (by omega)
        hjs'Len.ge (by omega) hjs'Bd (by simp [hhistLen]) (by simp [hhistLen]; omega) hhistPadBd
      have hC'eq : ∀ w : Fin m → Fin n → Bool, w ∈ circuitBlockEvent C' ↔
          w ∈ circuitBlockEvent C ∧
            f ⟨r, by omega⟩ (List.ofFn (flattenCoords w), π, hist) = j_r := by
        intro w
        rw [hC'ev w, hCev w]
        constructor
        · intro h
          refine ⟨fun s hs hsk hsj ↦ ?_, ?_⟩
          · have hs' := h s (by omega)
            have htake : (hist ++ [[]]).take s = hist.take s :=
              List.take_append_of_le_length (by omega)
            have hjsGet : js'[s]'(by simp [js', hjsLen]; omega) = js[s]'hsj := by
              simp [js', List.getElem_append_left, hjsLen, hs]
            simpa [htake, hjsGet] using hs'
          · have hr' := h r (Nat.lt_succ_self r)
            have htake : (hist ++ [[]]).take r = hist := by
              rw [List.take_append_of_le_length hhistLen.ge, List.take_of_length_le hhistLen.le]
            have hjsGet : js'[r]'(by simp [js', hjsLen]) = j_r := by
              dsimp only [js']
              rw [List.getElem_append_right hjsLen.le]
              simp only [hjsLen, Nat.sub_self, List.getElem_singleton]
            simpa [htake, hjsGet] using hr'
        · rintro ⟨hprev, hlast⟩ s hs
          have htake : (hist ++ [[]]).take s = hist.take s :=
            List.take_append_of_le_length (by omega)
          rw [htake]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
          · have hjsGet : js'[s]'(by simp [js', hjsLen]; omega) = js[s]'(by omega) := by
              simp [js', List.getElem_append_left, hjsLen, hlt]
            rw [hjsGet]
            exact hprev s hlt (by omega) (by omega)
          · subst s
            have htake' : hist.take r = hist := List.take_of_length_le hhistLen.le
            have hjsGet : js'[r]'(by simp [js', hjsLen]) = j_r := by
              dsimp only [js']
              rw [List.getElem_append_right hjsLen.le]
              simp only [hjsLen, Nat.sub_self, List.getElem_singleton]
            rw [htake', hjsGet]
            exact hlast
      have hprob_C' : ((m + 1 : ℝ) ^ (r + 1))⁻¹ - 8 * (m : ℝ) * (r : ℝ) * (n : ℝ)⁻¹ ^ c ≤
          pmfProb D₀ (circuitBlockEvent C') := by
        have hm1pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
        have hdiv_le : (m + 1 : ℝ)⁻¹ * (8 * (m : ℝ) * (r : ℝ) * (n : ℝ)⁻¹ ^ c) ≤
            8 * (m : ℝ) * (r : ℝ) * (n : ℝ)⁻¹ ^ c :=
          mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by linarith))
        have hpow_eq : ((m + 1 : ℝ) ^ r)⁻¹ / (m + 1 : ℝ) = ((m + 1 : ℝ) ^ (r + 1))⁻¹ := by
          rw [pow_succ, mul_inv, div_eq_mul_inv]
        have hstep := (div_le_div_of_nonneg_right hi₀ hm1pos.le).trans (by
          simpa [Finset.card_range] using hj_r)
        rw [sub_div, hpow_eq, div_eq_inv_mul] at hstep
        have heqEv : pmfProb D₀ (circuitBlockEvent C') = pmfProb D₀ (circuitBlockEvent C ∩
            (fun w ↦ f ⟨r, by omega⟩ (List.ofFn (flattenCoords w), π, hist)) ⁻¹' {j_r}) :=
          pmfProb_congr_support D₀ fun w _ ↦ by simpa [Set.mem_inter_iff] using hC'eq w
        rw [heqEv]
        linarith
      let mid := (L + R) / 2
      have hStepAux : ∃ L' R' : ℕ, L ≤ L' ∧ L' < R' ∧ R' ≤ R ∧ 3 * 2 ^ a - 2 ≤ R' - L' ∧
          (j_r < L' ∨ (1 ≤ j_r ∧ R' ≤ j_r - 1)) ∧
          ∃ fixed' : Fin m → Fin n → Bool,
            (∀ p : Fin m, p.val < L ∨ R ≤ p.val → fixed' p = fixed p) ∧
            (∀ p : Fin m, p.val < L' → List.ofFn (fixed' p) ∈ U) ∧
            (∀ p : Fin m, R' ≤ p.val → List.ofFn (fixed' p) ∈ Vset) ∧
            ((m + 1 : ℝ) ^ (r + 1))⁻¹ - 8 * (m : ℝ) * ((r + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ ^ c ≤
              ((Finset.Icc L' R').card : ℝ)⁻¹ * ∑ i ∈ Finset.Icc L' R',
                pmfProb (partialHybridPMF fixed' D_U D_V L' R' i) (circuitBlockEvent C') := by
        by_cases hjmid : j_r ≤ mid
        · have hgap1 : 3 * 2 ^ a - 2 ≤ R - (mid + 1) := by omega
          have hLR' : mid + 1 < R := by omega
          let I' := Finset.Icc (mid + 1) R
          have hI'ne : I'.Nonempty := Finset.nonempty_Icc.mpr hLR'.le
          have hcl2 := claim_second_hybrid_bound_uniform (by omega : 1 ≤ n) hc hUV hD fixed
            hi₀LR.1 hi₀LR.2 (by omega) hI'ne
            (fun i hi ↦ by have := Finset.mem_Icc.mp hi; omega) C' (hC'sz.trans hpRaw_le)
          obtain ⟨fixed', hfix', hsupp', havg'⟩ := exists_fix_prefix_ge_avg_div fixed D_U D_V
            (L := L) (L' := mid + 1) (R := R) (by omega) hLR'.le (by omega) I'
            (fun i hi ↦ Finset.mem_Icc.mp hi) (circuitBlockEvent C')
          refine ⟨mid + 1, R, by omega, hLR', le_rfl, hgap1, .inl (by omega), fixed',
            fun p hp ↦
              hfix' p (by rcases hp with h1 | h2 <;> [exact .inl h1; exact .inr (by omega)]),
            fun p hp ↦ ?_,
            fun p hp ↦ by rw [hfix' p (.inr (le_trans hLR'.le hp))]; exact hV p hp, ?_⟩
          · by_cases hpL : p.val < L
            · rw [hfix' p (.inl hpL)]; exact hU p hpL
            · exact hDU_supp _ (hsupp' p (Nat.not_lt.mp hpL) hp)
          · have h1 := (abs_sub_le_iff.mp hcl2).1
            have hr1_cast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
            rw [hr1_cast]
            dsimp only [D₀] at hprob_C'
            linarith [hprob_C', h1, havg']
        · have hgap2 : 3 * 2 ^ a - 2 ≤ mid - L := by omega
          have hLR' : L < mid := by omega
          let I' := Finset.Icc L mid
          have hI'ne : I'.Nonempty := Finset.nonempty_Icc.mpr hLR'.le
          have hcl2 := claim_second_hybrid_bound_uniform (by omega : 1 ≤ n) hc hUV hD fixed
            hi₀LR.1 hi₀LR.2 (by omega) hI'ne
            (fun i hi ↦ by have := Finset.mem_Icc.mp hi; omega) C' (hC'sz.trans hpRaw_le)
          obtain ⟨fixed', hfix', hsupp', havg'⟩ := exists_fix_suffix_ge_avg_div fixed D_U D_V
            (L := L) (R' := mid) (R := R) hLR'.le (by omega) (by omega) I'
            (fun i hi ↦ Finset.mem_Icc.mp hi) (circuitBlockEvent C')
          refine ⟨L, mid, le_rfl, hLR', by omega, hgap2, .inr ⟨by omega, by omega⟩, fixed',
            fun p hp ↦
              hfix' p (by rcases hp with h1 | h2 <;> [exact .inl (by omega); exact .inr h2]),
            fun p hp ↦ by rw [hfix' p (.inl (lt_trans hp hLR'))]; exact hU p hp,
            fun p hp ↦ ?_, ?_⟩
          · by_cases hpR : R ≤ p.val
            · rw [hfix' p (.inr hpR)]; exact hV p hpR
            · exact hDV_supp _ (hsupp' p hp (Nat.not_le.mp hpR))
          · have h1 := (abs_sub_le_iff.mp hcl2).1
            have hr1_cast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
            rw [hr1_cast]
            dsimp only [D₀] at hprob_C'
            linarith [hprob_C', h1, havg']
      obtain ⟨L', R', hLL', hLR', hR'R, hgap', hjLoc', fixed', hfix', hU', hV', havg'⟩ := hStepAux
      let b_r := canonDisjB W_U W_V n m hm1 fixed' ⟨j_r, hj_r_ds⟩
      let hist' := hist ++ [b_r]
      have hhist'Len : hist'.length = r + 1 := by simp [hist', hhistLen]
      have hhist'Bd : ∀ b ∈ hist', b.length ≤ W_U.sizePoly.eval n + W_V.sizePoly.eval n + 4 := by
        intro b hb
        rcases List.mem_append.mp hb with h1 | h2
        · exact hhistBd b h1
        · rw [List.mem_singleton.mp h2]
          exact (length_canonDisjB W_U W_V n m hm1 fixed' ⟨j_r, hj_r_ds⟩).le.trans
            (length_yVarsList_kptDisj_le W_U W_V hm1 hj_r_ds)
      have hHistSpec' : ∀ (s : ℕ), s < r + 1 → ∀ (hsj : s < js'.length) (hsh : s < hist'.length),
          ∃ hjs : js'[s] < Ds.length,
            hist'[s] = canonDisjB W_U W_V n m hm1 fixed' ⟨js'[s], hjs⟩ ∧
            (js'[s] < L' ∨ (1 ≤ js'[s] ∧ R' ≤ js'[s] - 1)) := by
        intro s hs hsj hsh
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
        · obtain ⟨hjs, hhistEq, hjLoc⟩ :=
            hHistSpec s hlt (hlt.trans_eq hjsLen.symm) (hlt.trans_eq hhistLen.symm)
          have hjsGet : js'[s] = js[s]'(hlt.trans_eq hjsLen.symm) := by
            simp [js', List.getElem_append_left, hjsLen, hlt]
          have hhistGet : hist'[s] = hist[s]'(hlt.trans_eq hhistLen.symm) := by
            simp [hist', List.getElem_append_left, hhistLen, hlt]
          refine ⟨by rw [hjsGet]; exact hjs, ?_, ?_⟩
          · rw [hhistGet, hhistEq]
            rcases hjLoc with hjl | ⟨hj1, hjr⟩
            · exact (canonDisjB_eq_of_lt W_U W_V hm1 (by omega) hU
                (fun p hp ↦ hfix' p (.inl hp)) ⟨js[s]'(hlt.trans_eq hjsLen.symm), hjs⟩
                hjl).symm.trans (by simp [hjsGet])
            · exact (canonDisjB_eq_of_ge hUV W_U W_V hm1 hV
                (fun p hp ↦ hfix' p (.inr hp)) ⟨js[s]'(hlt.trans_eq hjsLen.symm), hjs⟩
                hj1 hjr).symm.trans (by simp [hjsGet])
          · rw [hjsGet]
            rcases hjLoc with hjl | ⟨hj1, hjr⟩
            · exact .inl (lt_of_lt_of_le hjl hLL')
            · exact .inr ⟨hj1, le_trans hR'R hjr⟩
        · subst s
          have hjsGet : js'[r] = j_r := by
            dsimp only [js']
            rw [List.getElem_append_right hjsLen.le]
            simp only [hjsLen, Nat.sub_self, List.getElem_singleton]
          have hhistGet : hist'[r] = b_r := by
            dsimp only [hist']
            rw [List.getElem_append_right hhistLen.le]
            simp only [hhistLen, Nat.sub_self, List.getElem_singleton]
          refine ⟨by rw [hjsGet]; exact hj_r_ds, ?_, ?_⟩
          · rw [hhistGet]; simp [b_r, hjsGet]
          · rw [hjsGet]; exact hjLoc'
      have hC'ev' : ∀ w : Fin m → Fin n → Bool, w ∈ circuitBlockEvent C' ↔
          ∀ (s : ℕ), s < r + 1 → ∀ (hsk : s < k) (hsj : s < js'.length),
            f ⟨s, hsk⟩ (List.ofFn (flattenCoords w), π, hist'.take s) = js'[s] := fun w ↦ by
        rw [hC'ev w]
        constructor
        · intro h s hs hsk hsj
          have htake : (hist ++ [[]]).take s = hist'.take s := by
            rw [List.take_append_of_le_length (by omega),
              List.take_append_of_le_length (by omega)]
          simpa [htake] using h s hs
        · intro h s hs
          have htake : (hist ++ [[]]).take s = hist'.take s := by
            rw [List.take_append_of_le_length (by omega),
              List.take_append_of_le_length (by omega)]
          simpa [htake] using h s hs (by omega) (by omega)
      exact ⟨L', R', fixed', js', hist', C', by omega, by omega, hgap', hU', hV', hjs'Len,
        hhist'Len, hjs'Bd, hhist'Bd, hHistSpec', hC'sz, hC'ev', havg'⟩
  obtain ⟨L, R, fixed, js, hist, C, hL1, hRm1, hgap, hU, hV, hjsLen, hhistLen,
    hjsBd, hhistBd, hHistSpec, hCsz, hCev, hAvg⟩ := hLoop (k - 1) le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at hgap
  have hLR_succ : L + 1 ≤ R := by omega
  have hLm : L < m := by omega
  have hI : (Finset.Icc L R).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  have hcard_pos : (0 : ℝ) < (Finset.Icc L R).card := Nat.cast_pos.mpr hI.card_pos
  have hsum_ge : (Finset.Icc L R).card *
      (((m + 1 : ℝ) ^ (k - 1))⁻¹ - 8 * (m : ℝ) * ((k - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ ^ c) ≤
      ∑ i ∈ Finset.Icc L R,
        pmfProb (partialHybridPMF fixed D_U D_V L R i) (circuitBlockEvent C) := by
    rw [mul_comm]
    exact (le_div_iff₀ hcard_pos).mp (by simpa [div_eq_inv_mul] using hAvg)
  obtain ⟨i₀, hi₀mem, hi₀⟩ := exists_ge_div_card_of_sum_ge (Finset.Icc L R) hI _ hsum_ge
  rw [mul_div_cancel_left₀ _ hcard_pos.ne'] at hi₀
  have hi₀LR := Finset.mem_Icc.mp hi₀mem
  let I₂ := Finset.Icc L (L + 1)
  have hI₂ne : I₂.Nonempty := Finset.nonempty_Icc.mpr (by omega)
  have hI₂sub : ∀ i ∈ I₂, L ≤ i ∧ i ≤ R := fun i hi ↦ by
    have := Finset.mem_Icc.mp hi; omega
  have hcl2a := claim_second_hybrid_bound_uniform (by omega : 1 ≤ n) hc hUV hD fixed
    hi₀LR.1 hi₀LR.2 (by omega) hI₂ne hI₂sub C (hCsz.trans hpRaw_le)
  obtain ⟨fixed', hfix', hsupp', havg2⟩ := exists_fix_suffix_ge_avg_div fixed D_U D_V
    (L := L) (R' := L + 1) (R := R) (by omega) hLR_succ (by omega) I₂
    (fun i hi ↦ Finset.mem_Icc.mp hi) (circuitBlockEvent C)
  have hU' : ∀ p : Fin m, p.val < L → List.ofFn (fixed' p) ∈ U := fun p hp ↦ by
    rw [hfix' p (.inl (by omega))]; exact hU p hp
  have hV' : ∀ p : Fin m, L + 1 ≤ p.val → List.ofFn (fixed' p) ∈ Vset := fun p hp ↦ by
    by_cases hpR : R ≤ p.val
    · rw [hfix' p (.inr hpR)]; exact hV p hpR
    · exact hDV_supp _ (hsupp' p hp (Nat.not_le.mp hpR))
  have hHistSpec' : ∀ (s : ℕ) (hs : s < k - 1),
      ∃ hjs : js[s]'(hs.trans_eq hjsLen.symm) < Ds.length,
        hist[s]'(hs.trans_eq hhistLen.symm) =
          canonDisjB W_U W_V n m hm1 fixed' ⟨js[s]'(hs.trans_eq hjsLen.symm), hjs⟩ ∧
        (js[s]'(hs.trans_eq hjsLen.symm) < L ∨
          (1 ≤ js[s]'(hs.trans_eq hjsLen.symm) ∧ L + 1 ≤ js[s]'(hs.trans_eq hjsLen.symm) - 1)) := by
    intro s hs
    obtain ⟨hjs, hhistEq, hjLoc⟩ :=
      hHistSpec s hs (hs.trans_eq hjsLen.symm) (hs.trans_eq hhistLen.symm)
    refine ⟨hjs, ?_, ?_⟩
    · rw [hhistEq]
      rcases hjLoc with hjl | ⟨hj1, hjr⟩
      · exact (canonDisjB_eq_of_lt W_U W_V hm1 (by omega) hU
          (fun p hp ↦ hfix' p (.inl (by omega)))
          ⟨js[s]'(hs.trans_eq hjsLen.symm), hjs⟩ hjl).symm
      · exact (canonDisjB_eq_of_ge hUV W_U W_V hm1 hV
          (fun p hp ↦ hfix' p (.inr hp))
          ⟨js[s]'(hs.trans_eq hjsLen.symm), hjs⟩ hj1 hjr).symm
    · rcases hjLoc with hjl | ⟨hj1, hjr⟩
      · exact .inl hjl
      · exact .inr ⟨hj1, by omega⟩
  have hcl2b := claim_second_hybrid_bound_uniform (by omega : 1 ≤ n) hc hUV hD fixed'
    (by omega : L ≤ L + 1) le_rfl (by omega) hI₂ne (fun i hi ↦ Finset.mem_Icc.mp hi) C
    (hCsz.trans hpRaw_le)
  have hC_succ_bound : ((m + 1 : ℝ) ^ (k - 1))⁻¹ - 16 * (m : ℝ) * (k : ℝ) * (n : ℝ)⁻¹ ^ c ≤
      pmfProb (partialHybridPMF fixed' D_U D_V L (L + 1) (L + 1)) (circuitBlockEvent C) := by
    have h1 := (abs_sub_le_iff.mp hcl2a).1
    have h2 := (abs_sub_le_iff.mp hcl2b).2
    have hkeq : ((k - 1 : ℕ) : ℝ) + 2 ≤ 2 * (k : ℝ) := by
      have : (k - 1) + 2 ≤ 2 * k := by omega
      exact_mod_cast this
    have hmul : 8 * (m : ℝ) * (((k - 1 : ℕ) : ℝ) + 2) * (n : ℝ)⁻¹ ^ c ≤
        16 * (m : ℝ) * (k : ℝ) * (n : ℝ)⁻¹ ^ c := by
      have hmul1 : 8 * (m : ℝ) * (((k - 1 : ℕ) : ℝ) + 2) * (n : ℝ)⁻¹ ^ c ≤
          8 * (m : ℝ) * (2 * (k : ℝ)) * (n : ℝ)⁻¹ ^ c :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkeq (by positivity)) (by positivity)
      exact hmul1.trans_eq (by ring)
    linarith [hi₀, h1, havg2, h2, hmul]
  let jsA := js ++ [L + 1]
  have hjsABd : ∀ j ∈ jsA, j ≤ m := fun j hj ↦ by
    rcases List.mem_append.mp hj with h1 | h2
    · exact hjsBd j h1
    · rw [List.mem_singleton.mp h2]; omega
  have hhistPadBd : ∀ b ∈ hist ++ [[]],
      b.length ≤ W_U.sizePoly.eval n + W_V.sizePoly.eval n + 4 := fun b hb ↦ by
    rcases List.mem_append.mp hb with h1 | h2
    · exact hhistBd b h1
    · rw [List.mem_singleton.mp h2]; simp
  obtain ⟨C_acc, hCaccSz, hCaccEv⟩ := hSynth k jsA (hist ++ [[]]) le_rfl
    (by simp [jsA, hjsLen]; omega) (by simp [jsA, hjsLen]; omega) hjsABd
    (by simp [hhistLen]; omega) (by simp [hhistLen]; omega) hhistPadBd
  have hCacc_iff : ∀ w : Fin m → Fin n → Bool, w ∈ circuitBlockEvent C_acc ↔
      w ∈ circuitBlockEvent C ∧
        f ⟨k - 1, by omega⟩ (List.ofFn (flattenCoords w), π, hist) = L + 1 := by
    intro w
    rw [hCaccEv w, hCev w]
    constructor
    · intro h
      refine ⟨fun s hs hsk hsj ↦ ?_, ?_⟩
      · have hs' := h s (by omega)
        have htake : (hist ++ [[]]).take s = hist.take s :=
          List.take_append_of_le_length (by omega)
        have hjsGet : jsA[s]'(by simp [jsA, hjsLen]; omega) = js[s]'hsj := by
          simp [jsA, List.getElem_append_left, hjsLen, hs]
        simpa [htake, hjsGet] using hs'
      · have hr' := h (k - 1) (by omega)
        have htake : (hist ++ [[]]).take (k - 1) = hist := by
          rw [List.take_append_of_le_length hhistLen.ge, List.take_of_length_le hhistLen.le]
        have hjsGet : jsA[k - 1]'(by simp [jsA, hjsLen]) = L + 1 := by
          dsimp only [jsA]
          rw [List.getElem_append_right hjsLen.le]
          simp only [hjsLen, Nat.sub_self, List.getElem_singleton]
        simpa [htake, hjsGet] using hr'
    · rintro ⟨hprev, hlast⟩ s hs
      have htake : (hist ++ [[]]).take s = hist.take s :=
        List.take_append_of_le_length (by omega)
      rw [htake]
      rcases lt_trichotomy s (k - 1) with hlt | heq | hgt
      · have hjsGet : jsA[s]'(by simp [jsA, hjsLen]; omega) = js[s]'(by omega) := by
          simp [jsA, List.getElem_append_left, hjsLen, hlt]
        rw [hjsGet]
        exact hprev s hlt (by omega) (by omega)
      · subst s
        have htake' : hist.take (k - 1) = hist := List.take_of_length_le hhistLen.le
        have hjsGet : jsA[k - 1]'(by simp [jsA, hjsLen]) = L + 1 := by
          dsimp only [jsA]
          rw [List.getElem_append_right hjsLen.le]
          simp only [hjsLen, Nat.sub_self, List.getElem_singleton]
        rw [htake', hjsGet]
        exact hlast
      · omega
  have hLastRound : ∀ (j : ℕ) (_hjL : L ≤ j) (_hjR : j ≤ L + 1)
      (w : Fin m → Fin n → Bool),
      w ∈ (partialHybridPMF fixed' D_U D_V L (L + 1) j).support →
      w ∈ circuitBlockEvent C →
      f ⟨k - 1, by omega⟩ (List.ofFn (flattenCoords w), π, hist) = j := by
    intro j hjL hjR w hwSupp hwC
    have hwHyb : w ∈ hybridSet U Vset n m j :=
      mem_support_partialHybridPMF_mem_hybridSet hU' hV' hDU_supp hDV_supp hjL hjR hwSupp
    have hwFix : ∀ p : Fin m, p.val < L ∨ L + 1 ≤ p.val → w p = fixed' p := fun p hp ↦
      (mem_support_partialHybridPMF_imp hwSupp p).1 hp
    have hwMatch : ∀ (s : ℕ) (hs : s < k - 1), f ⟨s, by omega⟩
        (List.ofFn (flattenCoords w), π, hist.take s) = js[s]'(by omega) := fun s hs ↦
      (hCev w).mp hwC s hs (by omega) (by omega)
    have hWin := kptWinAt_of_prefix_match hUV W_U W_V hm1 (by omega) hKPT hπ hU' hV'
      (by omega : k - 1 < k) js hist hjsLen hhistLen hHistSpec' hwFix hwMatch (k - 1) le_rfl
    have htake : hist.take (k - 1) = hist := List.take_of_length_le hhistLen.le
    rw [htake] at hWin
    obtain ⟨hidx, htaut⟩ := kptWinAt_last (by omega : k - 1 < k) (by omega : ¬ (k - 1 + 1 < k)) hWin
    have hidxM : f ⟨k - 1, by omega⟩ (List.ofFn (flattenCoords w), π, hist) < m + 1 := by
      simpa [Ds, hDsLen] using hidx
    have haLen : (List.ofFn (flattenCoords w)).length = m * n := List.length_ofFn
    exact (isTautology_kptInductionDisjunct_iff_of_hybridSet hUV W_U W_V
      (by omega : 1 ≤ j) (by omega : j < m) hidxM hwHyb).mp htaut
  let t₀ : Fin m := ⟨L, hLm⟩
  let C_U : Circuit (Fin n) := C_acc.fixInputs (blockWireMap fixed' t₀)
  have hCU_set :
      {x | C_U.eval x = true} = {x | Function.update fixed' t₀ x ∈ circuitBlockEvent C_acc} :=
    Set.ext fun x ↦ by
      simp only [Set.mem_ofPred_eq, C_U]
      rw [eval_fixInputs_blockWireMap, mem_circuitBlockEvent_iff]
  refine ⟨C_U, ?_, ?_, ?_⟩
  · rw [hpC_eq]
    simpa [C_U, Circuit.size_fixInputs] using hCaccSz
  · rw [hCU_set, ← pmfProb_partialHybrid_self_eq_map fixed' D_U D_V hLm (circuitBlockEvent C_acc)]
    rw [pmfProb_congr_support _ (T := ∅) fun w hwSupp ↦ ?_, pmfProb_empty]
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hwAcc
    obtain ⟨hwC, hfeq⟩ := (hCacc_iff w).mp hwAcc
    have hL := hLastRound L le_rfl (by omega) w hwSupp hwC
    omega
  · rw [hCU_set, ← pmfProb_partialHybrid_succ_eq_map fixed' D_U D_V hLm (circuitBlockEvent C_acc)]
    have heqProb : pmfProb (partialHybridPMF fixed' D_U D_V L (L + 1) (L + 1))
        (circuitBlockEvent C_acc) =
        pmfProb (partialHybridPMF fixed' D_U D_V L (L + 1) (L + 1)) (circuitBlockEvent C) :=
      pmfProb_congr_support _ fun w hwSupp ↦ by
        rw [hCacc_iff w]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hLastRound (L + 1) (by omega) le_rfl w hwSupp h⟩⟩
    rw [heqProb]
    simpa [m] using hC_succ_bound

end Papers.arxiv_2004_02448
