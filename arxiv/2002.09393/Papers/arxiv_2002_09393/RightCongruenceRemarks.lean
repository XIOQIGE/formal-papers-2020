module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Bojańczyk, Edon Kelmendi, Rafał
   Stefański, Georg Zetzsche, "Extensions of $\omega$-Regular Languages", arXiv:2002.09393,
   https://arxiv.org/abs/2002.09393. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09393.Defs
public import Papers.arxiv_2002_09393.Congruences
public import Papers.arxiv_2002_09393.BuchiMSO
public import Papers.arxiv_2002_09393.MSOPlusU
public import Papers.arxiv_2002_09393.FiniteFullTriosBase
public import Papers.arxiv_2002_09393.OmegaFullTrios

import Papers.arxiv_2002_09393.IntroExamples
import Cslib.Computability.Automata.DA.Basic
import Cslib.Computability.Automata.DA.Buchi
import Cslib.Computability.Automata.NA.Basic
import Cslib.Computability.Languages.OmegaRegularLanguage
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Computability.Primrec.List
import Mathlib.Basic.Finite.Set
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Right-Congruence Remarks and Non-Vacuity Witnesses

Formalization of the two right-congruence invariance remarks from `arXiv:2002.09393` (Section 3
and Section 5), together with unconditional non-degenerate joint-hypothesis non-vacuity witnesses
for all main theorems of the paper.

## Main definitions

* `leOmegaRightCongruence`: right congruence on finite prefixes for languages in `LangLeOmega α`.
* `finRightCongrLeOmegaClass`: the class of `LangLeOmega` languages whose right congruence has
  finite index (`main.tex` Section 5).
* `finRightCongrOmegaClass`: the pure `ω`-language class of languages with finite-index right
  congruence.

## Main results

* `finite_quotient_omegaRightCongruence_of_msoPlusLDefinable`: if `L` has finite-index right
  congruence, then every `MSO+L`-definable language has finite-index right congruence
  (`main.tex` Section 3).
* `isFullTrioLeOmega_finRightCongrLeOmegaClass`,
  `isBooleanClosedLeOmega_finRightCongrLeOmegaClass`,
  `langU_mem_finRightCongrLeOmegaClass`,
  `isRegular_finPart_of_mem_finRightCongrLeOmegaClass`,
  `eqLenLang_notMem_finRightCongrLeOmegaClass`: `finRightCongrLeOmegaClass` is a proper
  Boolean-closed full trio containing `langU` in which every language has a regular finite-word
  part (`main.tex` Section 5).
* `nonvacuity_thm_1_4`, `nonvacuity_thm_2_1`, `nonvacuity_thm_3_1`, `nonvacuity_lem_3_2`,
  `nonvacuity_lem_4_2`, `nonvacuity_cor_4_3`, `nonvacuity_thm_5_1`, `nonvacuity_thm_5_1_omega`:
  non-degenerate joint-hypothesis witnesses for all headline theorems.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib Cslib.Automata Filter

/-! ### Helper lemmas for finite quotients and `NA.Buchi` runs -/

private theorem finite_quotient_of_factor {α Q : Type*} [Finite Q]
    {r : Setoid α} (φ : α → Q) (hφ : ∀ x y, φ x = φ y → r.r x y) :
    Finite (Quotient r) :=
  Finite.of_injective (fun q : Quotient r ↦ φ q.out) fun q₁ q₂ h ↦ by
    have hr : r.r q₁.out q₂.out := hφ _ _ h
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    exact Quotient.sound hr

private theorem prepend_mem_langU_iff_aux (u : List Bool) (w : ωSequence Bool) :
    u ++ω w ∈ langU ↔ w ∈ langU := by
  rw [mem_langU_iff_forall_ge, mem_langU_iff_forall_ge]
  constructor
  · intro h M N
    obtain ⟨l, hl, htrue⟩ := h (u.length + M) N
    refine ⟨l - u.length, by omega, fun j hj ↦ ?_⟩
    have h1 := htrue j hj
    rw [ωSequence.get_append_right' (by omega)] at h1
    simpa [show l + j - u.length = (l - u.length) + j by omega] using h1
  · intro h M N
    obtain ⟨l, hl, htrue⟩ := h M N
    refine ⟨u.length + l, by omega, fun j hj ↦ ?_⟩
    rw [ωSequence.get_append_right' (by omega)]
    simpa [show u.length + l + j - u.length = l + j by omega] using htrue j hj

/-- Every two finite prefixes are right-congruent with respect to `langU`. -/
theorem omegaRightCongruence_langU_trivial (u v : List Bool) :
    (omegaRightCongruence langU).r u v := by
  rw [omegaRightCongruence_r_iff]
  intro w
  rw [prepend_mem_langU_iff_aux, prepend_mem_langU_iff_aux]

/-- `langU` has finite-index (in fact, trivial) right congruence (`main.tex` Section 3). -/
theorem finite_quotient_omegaRightCongruence_langU :
    Finite (Quotient (omegaRightCongruence langU)) :=
  finite_quotient_of_factor (fun _ ↦ ()) fun u v _ ↦ omegaRightCongruence_langU_trivial u v

private theorem naBuchi_accepts_append_iff {σ α : Type} (na : NA.Buchi σ α)
    (u : List α) (w : ωSequence α) :
    u ++ω w ∈ ωAcceptor.language na ↔
      ∃ s : σ, (∃ s₀ ∈ na.start, na.MTr s₀ u s) ∧
        (∃ ss : ωSequence σ, ss 0 = s ∧ na.OmegaExecution ss w ∧
          ∃ᶠ k in atTop, ss k ∈ na.accept) := by
  rw [ωAcceptor.mem_language]
  change (∃ ss, na.Run (u ++ω w) ss ∧ ∃ᶠ k in atTop, ss k ∈ na.accept) ↔ _
  constructor
  · rintro ⟨ss, hrun, hacc⟩
    have hMtr : ∀ m ≤ u.length, na.MTr (ss 0) (u.take m) (ss m) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := hrun.trans m
        rw [ωSequence.get_append_left (h := by omega)] at hstep
        rw [List.take_succ_eq_append_getElem (by omega)]
        exact LTS.MTr.stepR na.toLTS (ih (by omega)) hstep
    refine ⟨ss u.length, ⟨ss 0, hrun.start, by simpa [List.take_length] using hMtr u.length le_rfl⟩,
      ωSequence.mk (fun k ↦ ss (u.length + k)), by simp, fun k ↦ ?_, ?_⟩
    · have hstep := hrun.trans (u.length + k)
      rw [ωSequence.get_append_right' (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hstep
      simpa [Nat.add_assoc] using hstep
    · rw [Filter.frequently_atTop] at hacc ⊢
      intro M
      obtain ⟨n, hn, hnAcc⟩ := hacc (u.length + M)
      exact ⟨n - u.length, by omega, by
        simpa [Nat.add_sub_of_le (by omega : u.length ≤ n)] using hnAcc⟩
  · rintro ⟨s, ⟨s₀, hs₀, hMtr⟩, ss', hss'0, hss'Exec, hss'Acc⟩
    have hRunOfMTr : ∀ {v : List α} {q₁ q₂ : σ}, na.MTr q₁ v q₂ →
        ∃ ss : ωSequence σ, ss 0 = q₁ ∧ ss v.length = q₂ ∧
          ∀ k (hk : k < v.length), na.Tr (ss k) v[k] (ss (k + 1)) := by
      intro v q₁ q₂ hM
      induction hM with
      | refl => exact ⟨ωSequence.const _, rfl, rfl, fun k hk ↦ by simp at hk⟩
      | @stepL q₁ a qMid rest q₂ hTr _ ih =>
        obtain ⟨ssRest, h0, hEnd, hSteps⟩ := ih
        refine ⟨ωSequence.mk (fun k ↦ match k with | 0 => q₁ | k + 1 => ssRest k),
          rfl, by simpa using hEnd, fun k hk ↦ ?_⟩
        cases k with
        | zero => simpa [h0] using hTr
        | succ k => simpa using hSteps k (by simp at hk; omega)
    obtain ⟨ssPre, hPre0, hPreEnd, hPreSteps⟩ := hRunOfMTr hMtr
    let ss : ωSequence σ := ωSequence.mk fun k ↦
      if k < u.length then ssPre k else ss' (k - u.length)
    refine ⟨ss, ⟨?_, fun k ↦ ?_⟩, ?_⟩
    · cases hu : u with
      | nil =>
        simp only [ss, ωSequence.get_fun, hu, List.length_nil, lt_irrefl, ↓reduceIte,
          Nat.sub_zero, hss'0]
        have hEqS : s₀ = s := (hu ▸ hMtr).nil_eq
        rwa [← hEqS]
      | cons _ _ =>
        simp only [ss, ωSequence.get_fun, hu, List.length_cons, Nat.zero_lt_succ, ↓reduceIte, hPre0]
        exact hs₀
    · by_cases hk : k < u.length
      · rw [ωSequence.get_append_left (h := hk)]
        simp only [ss, ωSequence.get_fun, hk, ↓reduceIte]
        by_cases hk1 : k + 1 < u.length
        · simp only [hk1, ↓reduceIte]; exact hPreSteps k hk
        · have hkEq : k + 1 = u.length := by omega
          simp only [hk1, ↓reduceIte]
          rw [hkEq, Nat.sub_self, hss'0, ← hPreEnd]
          simpa [hkEq] using hPreSteps k hk
      · have hk' : ¬ k < u.length := hk
        push Not at hk
        have hk1 : ¬ k + 1 < u.length := by omega
        rw [ωSequence.get_append_right' hk]
        simp only [ss, ωSequence.get_fun, hk', hk1, ↓reduceIte]
        rw [show k + 1 - u.length = (k - u.length) + 1 by omega]
        exact hss'Exec (k - u.length)
    · rw [Filter.frequently_atTop] at hss'Acc ⊢
      intro M
      obtain ⟨j, hj, hjAcc⟩ := hss'Acc M
      refine ⟨u.length + j, by omega, ?_⟩
      simp only [ss, ωSequence.get_fun, show ¬ u.length + j < u.length by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      exact hjAcc

/-- Every `ω`-regular language has finite-index right congruence. -/
theorem finite_quotient_omegaRightCongruence_of_isRegular {α : Type} {K : ωLanguage α}
    (hReg : K.IsRegular) :
    Finite (Quotient (omegaRightCongruence K)) := by
  rw [ωLanguage.isRegular_iff.{0, 0}] at hReg
  obtain ⟨σ, hFinσ, na, rfl⟩ := hReg
  refine finite_quotient_of_factor
    (fun u : List α ↦ ({s : σ | ∃ s₀ ∈ na.start, na.MTr s₀ u s} : Set σ)) fun u v hEq ↦ ?_
  rw [omegaRightCongruence_r_iff]
  intro w
  rw [naBuchi_accepts_append_iff, naBuchi_accepts_append_iff]
  have hMem : ∀ s, (∃ s₀ ∈ na.start, na.MTr s₀ u s) ↔ (∃ s₀ ∈ na.start, na.MTr s₀ v s) :=
    fun s ↦ by simpa using Set.ext_iff.1 hEq s
  simp only [hMem]

/-! ### Section 3 remark (`main.tex` line 269) -/

/-- **Section 3 remark (`main.tex` line 269)**: if an `ω`-language `L` has finite-index right
congruence, then every language `K` definable in `MSO+L` also has finite-index right congruence. -/
theorem finite_quotient_omegaRightCongruence_of_msoPlusLDefinable
    {α : Type} [Fintype α] {L : ωLanguage α}
    (hFin : Finite (Quotient (omegaRightCongruence L)))
    {β : Type} [Fintype β] {K : ωLanguage β} (hK : MSOPlusLDefinable L K) :
    Finite (Quotient (omegaRightCongruence K)) := by
  have hCl := msoPlusLClosure_of_msoPlusLDefinable hK
  clear hK
  induction hCl with
  | base => exact hFin
  | regular hReg => exact finite_quotient_omegaRightCongruence_of_isRegular hReg
  | @compl γ _ M _ ih =>
    refine finite_quotient_of_factor (Quotient.mk (omegaRightCongruence M)) fun u v h ↦ ?_
    have hr := (omegaRightCongruence_r_iff M u v).1 (Quotient.exact h)
    rw [omegaRightCongruence_r_iff]
    intro w
    change ¬ (u ++ω w ∈ M) ↔ ¬ (v ++ω w ∈ M)
    rw [hr w]
  | @sup γ _ M₁ M₂ _ _ ih₁ ih₂ =>
    refine finite_quotient_of_factor
      (fun u ↦ (Quotient.mk (omegaRightCongruence M₁) u,
        Quotient.mk (omegaRightCongruence M₂) u)) fun u v h ↦ ?_
    have h₁ := (omegaRightCongruence_r_iff M₁ u v).1 (Quotient.exact (Prod.mk.inj h).1)
    have h₂ := (omegaRightCongruence_r_iff M₂ u v).1 (Quotient.exact (Prod.mk.inj h).2)
    rw [omegaRightCongruence_r_iff]
    intro w
    change (u ++ω w ∈ M₁ ∨ u ++ω w ∈ M₂) ↔ (v ++ω w ∈ M₁ ∨ v ++ω w ∈ M₂)
    rw [h₁ w, h₂ w]
  | @map γ δ _ _ f M _ ih =>
    let Q := Quotient (omegaRightCongruence M)
    let φ : List δ → Set Q := fun y ↦ {q | ∃ x : List γ, Quotient.mk _ x = q ∧ x.map f = y}
    have hDir : ∀ y₁ y₂, φ y₁ ⊆ φ y₂ → ∀ w : ωSequence δ,
        y₁ ++ω w ∈ M.map f → y₂ ++ω w ∈ M.map f := by
      intro y₁ y₂ hSub w hMem
      obtain ⟨u, huM, huEq⟩ := (mem_omegaMap_iff f M _).1 hMem
      let x₁ : List γ := u.take y₁.length
      let u' : ωSequence γ := u.drop y₁.length
      have huSplit : x₁ ++ω u' = u := by
        apply ωSequence.ext; intro n
        by_cases hn : n < y₁.length
        · rw [ωSequence.get_append_left (h := by simpa [x₁] using hn)]; simp [x₁]
        · push Not at hn
          rw [ωSequence.get_append_right' (by simpa [x₁] using hn)]
          simp [x₁, u', ωSequence.get_drop, Nat.add_sub_of_le hn]
      have hx₁Map : x₁.map f = y₁ := by
        apply List.ext_getElem
        · simp [x₁]
        · intro i hi1 hi2
          have hget := congrArg (fun s : ωSequence δ ↦ s i) huEq
          rw [ωSequence.get_map, ωSequence.get_append_left (h := hi2)] at hget
          simpa [x₁] using hget
      have hu'Map : u'.map f = w := by
        apply ωSequence.ext; intro n
        have hget := congrArg (fun s : ωSequence δ ↦ s (y₁.length + n)) huEq
        rw [ωSequence.get_map, ωSequence.get_append_right' (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left] at hget
        simpa [u', ωSequence.get_map, ωSequence.get_drop] using hget
      have hqMem : Quotient.mk (omegaRightCongruence M) x₁ ∈ φ y₂ :=
        hSub ⟨x₁, rfl, hx₁Map⟩
      obtain ⟨x₂, hx₂Eq, hx₂Map⟩ := hqMem
      have hr : (omegaRightCongruence M).r x₁ x₂ := Quotient.exact hx₂Eq.symm
      rw [omegaRightCongruence_r_iff] at hr
      rw [← huSplit] at huM
      have hx₂M : x₂ ++ω u' ∈ M := (hr u').1 huM
      refine (mem_omegaMap_iff f M _).2 ⟨x₂ ++ω u', hx₂M, ?_⟩
      apply ωSequence.ext; intro n
      rw [ωSequence.get_map]
      by_cases hn : n < y₂.length
      · have hn2 : n < x₂.length := by simpa [← hx₂Map] using hn
        rw [ωSequence.get_append_left (h := hn2), ωSequence.get_append_left (h := hn)]
        have hget := congrArg (fun l : List δ ↦ l[n]?) hx₂Map
        simp only [List.getElem?_map, List.getElem?_eq_getElem hn2, List.getElem?_eq_getElem hn,
          Option.map_some, Option.some.injEq] at hget
        exact hget
      · push Not at hn
        have hn2 : x₂.length ≤ n := by simpa [← hx₂Map] using hn
        rw [ωSequence.get_append_right' hn2, ωSequence.get_append_right' hn]
        have hlen : x₂.length = y₂.length := by simpa using congrArg List.length hx₂Map
        rw [hlen]
        have hget := congrArg (fun s : ωSequence δ ↦ s (n - y₂.length)) hu'Map
        simpa [ωSequence.get_map] using hget
    refine finite_quotient_of_factor φ fun y₁ y₂ hEq ↦ ?_
    rw [omegaRightCongruence_r_iff]
    intro w
    exact ⟨hDir y₁ y₂ (hEq ▸ Set.Subset.rfl) w, hDir y₂ y₁ (hEq.symm ▸ Set.Subset.rfl) w⟩
  | @preimage γ δ _ _ f M _ ih =>
    refine finite_quotient_of_factor
      (fun u : List γ ↦ Quotient.mk (omegaRightCongruence M) (u.map f)) fun u v h ↦ ?_
    have hr := (omegaRightCongruence_r_iff M (u.map f) (v.map f)).1 (Quotient.exact h)
    have hMapApp : ∀ (a : List γ) (w : ωSequence γ), (a ++ω w).map f = a.map f ++ω w.map f := by
      intro a w; apply ωSequence.ext; intro n; rw [ωSequence.get_map]
      by_cases hn : n < a.length
      · rw [ωSequence.get_append_left (h := hn), ωSequence.get_append_left (h := by simpa using hn)]
        simp
      · push Not at hn
        rw [ωSequence.get_append_right' hn, ωSequence.get_append_right' (by simpa using hn),
          ωSequence.get_map]
        simp
    rw [omegaRightCongruence_r_iff]
    intro w
    rw [mem_omegaPreimage, mem_omegaPreimage, hMapApp, hMapApp]
    exact hr (w.map f)

/-! ### Section 5 remark (`main.tex` lines 477–483): finite right-congruence full trios -/

/-- Right congruence on finite prefixes for a language `L : LangLeOmega α` of words of length
`≤ ω`: `u ~ u'` iff appending any finite or infinite suffix preserves membership in `L`. -/
def leOmegaRightCongruence {α : Type} (L : LangLeOmega α) : Setoid (List α) where
  r u u' :=
    (∀ v : List α, WordLeOmega.fin (u ++ v) ∈ L ↔ WordLeOmega.fin (u' ++ v) ∈ L) ∧
    (∀ w : ωSequence α, WordLeOmega.inf (u ++ω w) ∈ L ↔ WordLeOmega.inf (u' ++ω w) ∈ L)
  iseqv :=
    { refl := fun _ ↦ ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
      symm := fun h ↦ ⟨fun v ↦ (h.1 v).symm, fun w ↦ (h.2 w).symm⟩
      trans := fun h₁ h₂ ↦
        ⟨fun v ↦ (h₁.1 v).trans (h₂.1 v), fun w ↦ (h₁.2 w).trans (h₂.2 w)⟩ }

/-- Semantic characterization of the relation of `leOmegaRightCongruence`. -/
theorem leOmegaRightCongruence_r_iff {α : Type} (L : LangLeOmega α) (u u' : List α) :
    (leOmegaRightCongruence L).r u u' ↔
      (∀ v : List α, WordLeOmega.fin (u ++ v) ∈ L ↔ WordLeOmega.fin (u' ++ v) ∈ L) ∧
      (∀ w : ωSequence α, WordLeOmega.inf (u ++ω w) ∈ L ↔ WordLeOmega.inf (u' ++ω w) ∈ L) :=
  Iff.rfl

/-- The class of languages in `LangLeOmega` whose right congruence has finite index
(`main.tex` Section 5 remark). -/
def finRightCongrLeOmegaClass (α : Type) : Set (LangLeOmega α) :=
  {L | Finite (Quotient (leOmegaRightCongruence L))}

/-- Membership characterization of `finRightCongrLeOmegaClass`. -/
theorem mem_finRightCongrLeOmegaClass_iff {α : Type} (L : LangLeOmega α) :
    L ∈ finRightCongrLeOmegaClass α ↔ Finite (Quotient (leOmegaRightCongruence L)) :=
  Iff.rfl

/-- Every language in `finRightCongrLeOmegaClass` has a regular finite-word part
(`main.tex` Section 5 remark). -/
theorem isRegular_finPart_of_mem_finRightCongrLeOmegaClass {α : Type}
    {L : LangLeOmega α} (hL : L ∈ finRightCongrLeOmegaClass α) :
    L.finPart.IsRegular := by
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  have hFin : Finite (Quotient (leOmegaRightCongruence L)) := hL
  let ψ : Quotient (leOmegaRightCongruence L) → Language α :=
    Quotient.lift (fun u ↦ Language.leftQuotient L.finPart u) fun u u' h ↦ by
      ext v
      simp only [Language.mem_leftQuotient, LangLeOmega.mem_finPart]
      exact ((leOmegaRightCongruence_r_iff L u u').1 h).1 v
  have hSub : Set.range (Language.leftQuotient L.finPart) ⊆ Set.range ψ := by
    rintro _ ⟨u, rfl⟩
    exact ⟨Quotient.mk _ u, rfl⟩
  exact (Set.finite_range ψ).subset hSub

private theorem flatMap_eq_append_cases {α β : Type*} (f : α → List β)
    (x : List α) (y v : List β) (h : x.flatMap f = y ++ v) :
    (∃ x₁ x₂, x = x₁ ++ x₂ ∧ x₁.flatMap f = y ∧ x₂.flatMap f = v) ∨
    (∃ x₁ a x₂ k, k < (f a).length ∧ x = x₁ ++ a :: x₂ ∧
      x₁.flatMap f ++ (f a).take k = y ∧ (f a).drop k ++ x₂.flatMap f = v) := by
  induction x generalizing y with
  | nil =>
    simp only [List.flatMap_nil] at h
    have hy : y = [] := (List.append_eq_nil_iff.1 h.symm).1
    have hv : v = [] := (List.append_eq_nil_iff.1 h.symm).2
    exact Or.inl ⟨[], [], rfl, hy.symm, hv.symm⟩
  | cons a rest ih =>
    simp only [List.flatMap_cons] at h
    by_cases hle : (f a).length ≤ y.length
    · have hTake : y.take (f a).length = f a := by
        have h1 := congrArg (List.take (f a).length) h
        rw [List.take_left, List.take_append_of_le_length hle] at h1
        exact h1.symm
      have hDrop : rest.flatMap f = y.drop (f a).length ++ v := by
        have h1 := congrArg (List.drop (f a).length) h
        rw [List.drop_left, List.drop_append_of_le_length hle] at h1
        exact h1
      have hSplit : f a ++ y.drop (f a).length = y := by
        have h1 := List.take_append_drop (f a).length y
        rwa [hTake] at h1
      rcases ih (y.drop (f a).length) hDrop with
          ⟨x₁, x₂, rfl, hx₁, hx₂⟩ | ⟨x₁, b, x₂, k, hk, rfl, hx₁, hx₂⟩
      · refine Or.inl ⟨a :: x₁, x₂, rfl, ?_, hx₂⟩
        rw [List.flatMap_cons, hx₁, hSplit]
      · refine Or.inr ⟨a :: x₁, b, x₂, k, hk, rfl, ?_, hx₂⟩
        rw [List.flatMap_cons, List.append_assoc, hx₁, hSplit]
    · push Not at hle
      refine Or.inr ⟨[], a, rest, y.length, hle, rfl, ?_, ?_⟩
      · simp only [List.flatMap_nil, List.nil_append]
        have h1 := congrArg (List.take y.length) h
        rw [List.take_append_of_le_length (le_of_lt hle), List.take_left] at h1
        exact h1
      · have h1 := congrArg (List.drop y.length) h
        rw [List.drop_append_of_le_length (le_of_lt hle), List.drop_left] at h1
        exact h1

private theorem prefixConcat_fun_eq_take_flatMap_aux {α β : Type*} (f : α → List β)
    (u : ωSequence α) (N : ℕ) :
    prefixConcat (fun n ↦ f (u n)) N = (u.take N).flatMap f := by
  have htake_succ : ∀ (s : ωSequence α) (M : ℕ), s.take (M + 1) = s.take M ++ [s M] := by
    intro s M
    induction M generalizing s with
    | zero => simp [ωSequence.take]
    | succ M ih =>
      simp only [ωSequence.take, List.cons_append]
      congr 1; exact ih s.tail
  induction N with
  | zero => simp [ωSequence.take]
  | succ N ih =>
    rw [prefixConcat_succ, ih, htake_succ u N, List.flatMap_append, List.flatMap_singleton]

private theorem omegaSeq_take_append_drop_aux {α : Type*} (u : ωSequence α) (N : ℕ) :
    u.take N ++ω u.drop N = u := by
  apply ωSequence.ext; intro n
  by_cases hn : n < N
  · rw [ωSequence.get_append_left (h := by simpa using hn)]; simp
  · push Not at hn
    rw [ωSequence.get_append_right' (by simpa using hn)]
    simp [ωSequence.get_drop, Nat.add_sub_of_le hn]

/-- `finRightCongrLeOmegaClass` is Boolean-closed (`main.tex` Section 5 remark). -/
theorem isBooleanClosedLeOmega_finRightCongrLeOmegaClass :
    IsBooleanClosedLeOmega (fun α _ ↦ finRightCongrLeOmegaClass α) where
  union := by
    intro α _ L₁ L₂ h₁ h₂
    have _ : Finite (Quotient (leOmegaRightCongruence L₁)) := h₁
    have _ : Finite (Quotient (leOmegaRightCongruence L₂)) := h₂
    refine finite_quotient_of_factor
      (fun u ↦ (Quotient.mk (leOmegaRightCongruence L₁) u,
        Quotient.mk (leOmegaRightCongruence L₂) u)) fun u u' h ↦ ?_
    have hr₁ := (leOmegaRightCongruence_r_iff L₁ u u').1 (Quotient.exact (Prod.mk.inj h).1)
    have hr₂ := (leOmegaRightCongruence_r_iff L₂ u u').1 (Quotient.exact (Prod.mk.inj h).2)
    rw [leOmegaRightCongruence_r_iff]
    exact ⟨fun v ↦ by simp [hr₁.1 v, hr₂.1 v], fun w ↦ by simp [hr₁.2 w, hr₂.2 w]⟩
  compl := by
    intro α _ L hL
    have _ : Finite (Quotient (leOmegaRightCongruence L)) := hL
    refine finite_quotient_of_factor (Quotient.mk (leOmegaRightCongruence L)) fun u u' h ↦ ?_
    have hr := (leOmegaRightCongruence_r_iff L u u').1 (Quotient.exact h)
    rw [leOmegaRightCongruence_r_iff]
    exact ⟨fun v ↦ by simp [hr.1 v], fun w ↦ by simp [hr.2 w]⟩

/-- Every regular language in `LangLeOmega` has finite-index right congruence. -/
theorem mem_finRightCongrLeOmegaClass_of_isRegular {α : Type}
    {R : LangLeOmega α} (hR : R.IsRegular) :
    R ∈ finRightCongrLeOmegaClass α := by
  obtain ⟨hFin, hInf⟩ := (LangLeOmega.isRegular_iff R).1 hR
  have hFinQ : Finite (Set.range (Language.leftQuotient R.finPart)) :=
    (Language.isRegular_iff_finite_range_leftQuotient.1 hFin).to_subtype
  have _ : Finite (Quotient (omegaRightCongruence R.infPart)) :=
    finite_quotient_omegaRightCongruence_of_isRegular hInf
  refine finite_quotient_of_factor
    (fun u : List α ↦
      ((⟨Language.leftQuotient R.finPart u, ⟨u, rfl⟩⟩ :
          Set.range (Language.leftQuotient R.finPart)),
        Quotient.mk (omegaRightCongruence R.infPart) u)) fun u u' h ↦ ?_
  have h1 : Language.leftQuotient R.finPart u = Language.leftQuotient R.finPart u' :=
    congrArg Subtype.val (Prod.mk.inj h).1
  have h2 := (omegaRightCongruence_r_iff R.infPart u u').1 (Quotient.exact (Prod.mk.inj h).2)
  rw [leOmegaRightCongruence_r_iff]
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · have hv : v ∈ R.finPart.leftQuotient u ↔ v ∈ R.finPart.leftQuotient u' := by rw [h1]
    rw [Language.mem_leftQuotient, Language.mem_leftQuotient, LangLeOmega.mem_finPart,
      LangLeOmega.mem_finPart] at hv
    exact hv
  · simpa [LangLeOmega.mem_infPart] using h2 w

/-- `finRightCongrLeOmegaClass` is a full trio (`main.tex` Section 5 remark). -/
theorem isFullTrioLeOmega_finRightCongrLeOmegaClass :
    IsFullTrioLeOmega (fun α _ ↦ finRightCongrLeOmegaClass α) where
  inter_reg := by
    intro α _ L R hL hR
    have _ : Finite (Quotient (leOmegaRightCongruence L)) := hL
    have _ : Finite (Quotient (leOmegaRightCongruence R)) :=
      mem_finRightCongrLeOmegaClass_of_isRegular hR
    refine finite_quotient_of_factor
      (fun u ↦ (Quotient.mk (leOmegaRightCongruence L) u,
        Quotient.mk (leOmegaRightCongruence R) u)) fun u u' h ↦ ?_
    have hr₁ := (leOmegaRightCongruence_r_iff L u u').1 (Quotient.exact (Prod.mk.inj h).1)
    have hr₂ := (leOmegaRightCongruence_r_iff R u u').1 (Quotient.exact (Prod.mk.inj h).2)
    rw [leOmegaRightCongruence_r_iff]
    exact ⟨fun v ↦ by simp [hr₁.1 v, hr₂.1 v], fun w ↦ by simp [hr₁.2 w, hr₂.2 w]⟩
  preimage := by
    intro α β _ _ f L hL
    have _ : Finite (Quotient (leOmegaRightCongruence L)) := hL
    refine finite_quotient_of_factor
      (fun u : List α ↦ Quotient.mk (leOmegaRightCongruence L) (u.flatMap f)) fun u u' h ↦ ?_
    have hr := (leOmegaRightCongruence_r_iff L (u.flatMap f) (u'.flatMap f)).1 (Quotient.exact h)
    rw [leOmegaRightCongruence_r_iff]
    refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
    · simp only [LangLeOmega.mem_preimage, homLeOmega_fin, List.flatMap_append]
      exact hr.1 (v.flatMap f)
    · simp only [LangLeOmega.mem_preimage, homLeOmega_inf_append]
      cases homLeOmega f (.inf w) with
      | fin s => exact hr.1 s
      | inf w' => exact hr.2 w'
  image := by
    intro α β _ _ f L hL
    let Q := Quotient (leOmegaRightCongruence L)
    have _ : Finite Q := hL
    let S₁ : List β → Set Q := fun y ↦ {q | ∃ x₁ : List α, Quotient.mk _ x₁ = q ∧ x₁.flatMap f = y}
    let S₂ : List β → Set (Q × Σ a : α, Fin (f a).length) := fun y ↦
      {p | ∃ x₁ : List α, Quotient.mk _ x₁ = p.1 ∧ x₁.flatMap f ++ (f p.2.1).take p.2.2.1 = y}
    have hDirFin : ∀ y₁ y₂, S₁ y₁ ⊆ S₁ y₂ → S₂ y₁ ⊆ S₂ y₂ → ∀ v : List β,
        WordLeOmega.fin (y₁ ++ v) ∈ L.image f → WordLeOmega.fin (y₂ ++ v) ∈ L.image f := by
      intro y₁ y₂ hSub₁ hSub₂ v hMem
      obtain ⟨x, hxL, hxEq⟩ := (LangLeOmega.mem_image_iff f L _).1 hMem
      cases x with
      | fin x₀ =>
        rw [homLeOmega_fin] at hxEq
        have hFlat : x₀.flatMap f = y₁ ++ v := WordLeOmega.fin.inj hxEq
        rcases flatMap_eq_append_cases f x₀ y₁ v hFlat with
            ⟨x₁, x₂, rfl, hx₁, hx₂⟩ | ⟨x₁, a, x₂, k, hk, rfl, hx₁, hx₂⟩
        · obtain ⟨x₁', hx₁'Eq, hx₁'Map⟩ := hSub₁ ⟨x₁, rfl, hx₁⟩
          have hr := (leOmegaRightCongruence_r_iff L x₁ x₁').1 (Quotient.exact hx₁'Eq.symm)
          refine (LangLeOmega.mem_image_iff f L _).2 ⟨.fin (x₁' ++ x₂), (hr.1 x₂).1 hxL, ?_⟩
          rw [homLeOmega_fin, List.flatMap_append, hx₁'Map, hx₂]
        · obtain ⟨x₁', hx₁'Eq, hx₁'Map⟩ := hSub₂ (⟨x₁, rfl, hx₁⟩ :
            (Quotient.mk _ x₁, ⟨a, ⟨k, hk⟩⟩) ∈ S₂ y₁)
          dsimp only at hx₁'Eq hx₁'Map
          have hr := (leOmegaRightCongruence_r_iff L x₁ x₁').1 (Quotient.exact hx₁'Eq.symm)
          refine (LangLeOmega.mem_image_iff f L _).2
            ⟨.fin (x₁' ++ a :: x₂), (hr.1 (a :: x₂)).1 hxL, ?_⟩
          rw [homLeOmega_fin, List.flatMap_append, List.flatMap_cons,
            ← List.take_append_drop k (f a)]
          have hW : x₁'.flatMap f ++ ((f a).take k ++ (f a).drop k ++ x₂.flatMap f) = y₂ ++ v := by
            rw [← List.append_assoc, ← List.append_assoc, hx₁'Map, List.append_assoc, hx₂]
          rw [hW]
      | inf u =>
        rw [homLeOmega_inf, concatSeq_eq_fin_iff] at hxEq
        obtain ⟨N, hN, hPref⟩ := hxEq
        rw [prefixConcat_fun_eq_take_flatMap_aux] at hPref
        have hTailFin : homLeOmega f (.inf (u.drop N)) = .fin [] := by
          rw [homLeOmega_inf, concatSeq_eq_fin_iff]
          exact ⟨0, fun n _ ↦ by simpa [ωSequence.get_drop] using hN (N + n) (by omega),
            prefixConcat_zero _⟩
        have huSplit : u.take N ++ω u.drop N = u := omegaSeq_take_append_drop_aux u N
        rcases flatMap_eq_append_cases f (u.take N) y₁ v hPref with
            ⟨x₁, x₂, hTakeEq, hx₁, hx₂⟩ | ⟨x₁, a, x₂, k, hk, hTakeEq, hx₁, hx₂⟩
        · obtain ⟨x₁', hx₁'Eq, hx₁'Map⟩ := hSub₁ ⟨x₁, rfl, hx₁⟩
          have hr := (leOmegaRightCongruence_r_iff L x₁ x₁').1 (Quotient.exact hx₁'Eq.symm)
          have huL' : WordLeOmega.inf (x₁ ++ω (x₂ ++ω u.drop N)) ∈ L := by
            rwa [← ωSequence.append_append_ωSequence, ← hTakeEq, huSplit]
          refine (LangLeOmega.mem_image_iff f L _).2
            ⟨.inf (x₁' ++ω (x₂ ++ω u.drop N)), (hr.2 _).1 huL', ?_⟩
          rw [homLeOmega_inf_append, homLeOmega_inf_append, hTailFin]
          dsimp only
          rw [List.append_nil, hx₁'Map, hx₂]
        · obtain ⟨x₁', hx₁'Eq, hx₁'Map⟩ := hSub₂ (⟨x₁, rfl, hx₁⟩ :
            (Quotient.mk _ x₁, ⟨a, ⟨k, hk⟩⟩) ∈ S₂ y₁)
          dsimp only at hx₁'Eq hx₁'Map
          have hr := (leOmegaRightCongruence_r_iff L x₁ x₁').1 (Quotient.exact hx₁'Eq.symm)
          have huL' : WordLeOmega.inf (x₁ ++ω ((a :: x₂) ++ω u.drop N)) ∈ L := by
            rwa [← ωSequence.append_append_ωSequence, ← hTakeEq, huSplit]
          refine (LangLeOmega.mem_image_iff f L _).2
            ⟨.inf (x₁' ++ω ((a :: x₂) ++ω u.drop N)), (hr.2 _).1 huL', ?_⟩
          rw [homLeOmega_inf_append, homLeOmega_inf_append, hTailFin]
          dsimp only
          rw [List.append_nil, List.flatMap_cons, ← List.take_append_drop k (f a)]
          have hW : x₁'.flatMap f ++ ((f a).take k ++ (f a).drop k ++ x₂.flatMap f) = y₂ ++ v := by
            rw [← List.append_assoc, ← List.append_assoc, hx₁'Map, List.append_assoc, hx₂]
          rw [hW]
    have hDirInf : ∀ y₁ y₂, S₁ y₁ ⊆ S₁ y₂ → S₂ y₁ ⊆ S₂ y₂ → ∀ w : ωSequence β,
        WordLeOmega.inf (y₁ ++ω w) ∈ L.image f → WordLeOmega.inf (y₂ ++ω w) ∈ L.image f := by
      intro y₁ y₂ hSub₁ hSub₂ w hMem
      obtain ⟨x, hxL, hxEq⟩ := (LangLeOmega.mem_image_iff f L _).1 hMem
      cases x with
      | fin x₀ => rw [homLeOmega_fin] at hxEq; cases hxEq
      | inf u =>
        have hInf := (concatSeq_eq_inf_iff).1 (homLeOmega_inf f u ▸ hxEq)
        obtain ⟨N, hN⟩ := exists_lt_length_prefixConcat hInf.1 y₁.length
        rw [prefixConcat_fun_eq_take_flatMap_aux] at hN
        have hTakeLen : y₁.length ≤ ((u.take N).flatMap f).length := le_of_lt hN
        have hPrefEq : (u.take N).flatMap f = (y₁ ++ω w).take ((u.take N).flatMap f).length := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            have h1 := hInf.2 N i (by rwa [prefixConcat_fun_eq_take_flatMap_aux])
            have h2 : ((y₁ ++ω w).take ((u.take N).flatMap f).length)[i]'hi2 = (y₁ ++ω w) i := by
              simp
            rw [h2, h1]
            congr 1; exact (prefixConcat_fun_eq_take_flatMap_aux f u N).symm
        let v' : List β := w.take (((u.take N).flatMap f).length - y₁.length)
        have hFlatSplit : (u.take N).flatMap f = y₁ ++ v' := by
          rw [hPrefEq]
          apply List.ext_getElem
          · simp only [v', List.length_append, ωSequence.length_take]; omega
          · intro i hi1 hi2
            have h2 : ((y₁ ++ω w).take ((u.take N).flatMap f).length)[i]'hi1 = (y₁ ++ω w) i := by
              simp
            rw [h2]
            by_cases hi : i < y₁.length
            · rw [List.getElem_append_left hi, ωSequence.get_append_left (h := hi)]
            · push Not at hi
              rw [List.getElem_append_right hi, ωSequence.get_append_right' hi]
              simp [v']
        have huSplit : u.take N ++ω u.drop N = u := omegaSeq_take_append_drop_aux u N
        have hDropEq : homLeOmega f (.inf (u.drop N)) = .inf (w.drop v'.length) := by
          have hApp := homLeOmega_inf_append f (u.take N) (u.drop N)
          rw [huSplit, hxEq] at hApp
          cases hd : homLeOmega f (.inf (u.drop N)) with
          | fin s => rw [hd] at hApp; cases hApp
          | inf t =>
            rw [hd] at hApp
            have hSeq : y₁ ++ω w = (u.take N).flatMap f ++ω t := WordLeOmega.inf.inj hApp
            congr 1; apply ωSequence.ext; intro n
            have hget := congrArg (fun s : ωSequence β ↦ s (((u.take N).flatMap f).length + n)) hSeq
            rw [ωSequence.get_append_right' (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hget
            rw [← hget, ωSequence.get_append_right' (by omega)]
            have hIdx : ((u.take N).flatMap f).length + n - y₁.length =
                (((u.take N).flatMap f).length - y₁.length) + n := by omega
            rw [hIdx]
            simp [v', ωSequence.get_drop]
        have hv'Drop : v' ++ω w.drop v'.length = w := by simp [v']
        rcases flatMap_eq_append_cases f (u.take N) y₁ v' hFlatSplit with
            ⟨x₁, x₂, hTakeEq, hx₁, hx₂⟩ | ⟨x₁, a, x₂, k, hk, hTakeEq, hx₁, hx₂⟩
        · obtain ⟨x₁', hx₁'Eq, hx₁'Map⟩ := hSub₁ ⟨x₁, rfl, hx₁⟩
          have hr := (leOmegaRightCongruence_r_iff L x₁ x₁').1 (Quotient.exact hx₁'Eq.symm)
          have huL' : WordLeOmega.inf (x₁ ++ω (x₂ ++ω u.drop N)) ∈ L := by
            rwa [← ωSequence.append_append_ωSequence, ← hTakeEq, huSplit]
          refine (LangLeOmega.mem_image_iff f L _).2
            ⟨.inf (x₁' ++ω (x₂ ++ω u.drop N)), (hr.2 _).1 huL', ?_⟩
          rw [homLeOmega_inf_append, homLeOmega_inf_append, hDropEq]
          dsimp only
          rw [hx₁'Map, hx₂, hv'Drop]
        · obtain ⟨x₁', hx₁'Eq, hx₁'Map⟩ := hSub₂ (⟨x₁, rfl, hx₁⟩ :
            (Quotient.mk _ x₁, ⟨a, ⟨k, hk⟩⟩) ∈ S₂ y₁)
          dsimp only at hx₁'Eq hx₁'Map
          have hr := (leOmegaRightCongruence_r_iff L x₁ x₁').1 (Quotient.exact hx₁'Eq.symm)
          have huL' : WordLeOmega.inf (x₁ ++ω ((a :: x₂) ++ω u.drop N)) ∈ L := by
            rwa [← ωSequence.append_append_ωSequence, ← hTakeEq, huSplit]
          refine (LangLeOmega.mem_image_iff f L _).2
            ⟨.inf (x₁' ++ω ((a :: x₂) ++ω u.drop N)), (hr.2 _).1 huL', ?_⟩
          rw [homLeOmega_inf_append, homLeOmega_inf_append, hDropEq]
          dsimp only
          congr 1
          rw [← ωSequence.append_append_ωSequence, List.flatMap_cons,
            ← List.take_append_drop k (f a)]
          have hW : x₁'.flatMap f ++ ((f a).take k ++ (f a).drop k ++ x₂.flatMap f) = y₂ ++ v' := by
            rw [← List.append_assoc, ← List.append_assoc, hx₁'Map, List.append_assoc, hx₂]
          rw [hW, ωSequence.append_append_ωSequence, hv'Drop]
    refine finite_quotient_of_factor (fun y ↦ (S₁ y, S₂ y)) fun y₁ y₂ hEq ↦ ?_
    have h₁ : S₁ y₁ = S₁ y₂ := (Prod.mk.inj hEq).1
    have h₂ : S₂ y₁ = S₂ y₂ := (Prod.mk.inj hEq).2
    rw [leOmegaRightCongruence_r_iff]
    exact ⟨fun v ↦ ⟨hDirFin y₁ y₂ (h₁ ▸ Set.Subset.rfl) (h₂ ▸ Set.Subset.rfl) v,
        hDirFin y₂ y₁ (h₁.symm ▸ Set.Subset.rfl) (h₂.symm ▸ Set.Subset.rfl) v⟩,
      fun w ↦ ⟨hDirInf y₁ y₂ (h₁ ▸ Set.Subset.rfl) (h₂ ▸ Set.Subset.rfl) w,
        hDirInf y₂ y₁ (h₁.symm ▸ Set.Subset.rfl) (h₂.symm ▸ Set.Subset.rfl) w⟩⟩

/-- `langU` (viewed in `LangLeOmega Bool`) belongs to `finRightCongrLeOmegaClass`. -/
theorem langU_mem_finRightCongrLeOmegaClass :
    (WordLeOmega.inf '' langU.toSet : LangLeOmega Bool) ∈ finRightCongrLeOmegaClass Bool := by
  refine finite_quotient_of_factor (fun _ ↦ ()) fun u u' _ ↦ ?_
  rw [leOmegaRightCongruence_r_iff]
  refine ⟨fun v ↦ by simp, fun w ↦ ?_⟩
  simp only [Set.mem_image, WordLeOmega.inf.injEq, exists_eq_right]
  exact (omegaRightCongruence_r_iff langU u u').1 (omegaRightCongruence_langU_trivial u u') w

/-- `eqLenLang = {false^n true^n | 1 ≤ n}` is not a regular finite-word language. -/
theorem not_isRegular_eqLenLang : ¬ eqLenLang.IsRegular := by
  intro hReg
  rw [Language.isRegular_iff_finite_range_leftQuotient] at hReg
  have hInj : Function.Injective (fun n : ℕ ↦
      Language.leftQuotient eqLenLang (List.replicate (n + 1) false)) := by
    intro m n hEq
    dsimp only at hEq
    have hMem : List.replicate (m + 1) true ∈
        Language.leftQuotient eqLenLang (List.replicate (m + 1) false) := by
      rw [Language.mem_leftQuotient, mem_eqLenLang_iff]
      exact ⟨m + 1, by omega, rfl⟩
    rw [hEq, Language.mem_leftQuotient, mem_eqLenLang_iff] at hMem
    obtain ⟨k, _, hk⟩ := hMem
    have hF := congrArg (List.count false) hk
    have hT := congrArg (List.count true) hk
    simp [List.count_append, List.count_replicate] at hF hT
    omega
  exact Set.infinite_range_of_injective hInj
    (hReg.subset (by rintro _ ⟨n, rfl⟩; exact ⟨_, rfl⟩))

/-- `eqLenLang` belongs to `InArithmeticHierarchy` (it is primitive recursive, hence RE). -/
theorem inArithmeticHierarchy_eqLenLang : InArithmeticHierarchy eqLenLang := by
  have hRep : ∀ b : Bool, Primrec (fun n : ℕ ↦ List.replicate n b) := fun b ↦ by
    have hEq : (fun n : ℕ ↦ List.replicate n b) =
        fun n ↦ (fun l : List Bool ↦ b :: l)^[n] [] := by
      funext n; induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ← ih, List.replicate_succ]
    rw [hEq]
    exact Primrec.nat_iterate Primrec.id (Primrec.const ([] : List Bool))
      (Primrec.list_cons.comp (Primrec.const b) Primrec.snd)
  have hPrim : Primrec (fun w : List Bool ↦
      List.replicate (w.length / 2) false ++ List.replicate (w.length / 2) true) :=
    Primrec.list_append.comp
      ((hRep false).comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)))
      ((hRep true).comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)))
  have hDec : ComputablePred (fun w : List Bool ↦
      w = List.replicate (w.length / 2) false ++ List.replicate (w.length / 2) true ∧
        1 ≤ w.length) := by
    have h1 : PrimrecPred (fun w : List Bool ↦
        w = List.replicate (w.length / 2) false ++ List.replicate (w.length / 2) true) :=
      Primrec.eq.comp Primrec.id hPrim
    have h2 : PrimrecPred (fun w : List Bool ↦ 1 ≤ w.length) :=
      Primrec.nat_le.comp (Primrec.const 1) Primrec.list_length
    obtain ⟨hdec, hpr⟩ := h1.and h2
    exact ⟨hdec, hpr.to_comp⟩
  have hRE : REPred (fun w : List Bool ↦ w ∈ eqLenLang) := by
    refine (ComputablePred.of_eq hDec fun w ↦ ?_).to_re
    rw [mem_eqLenLang_iff]
    constructor
    · rintro ⟨hEq, hLen⟩
      refine ⟨w.length / 2, ?_, hEq⟩
      have hEven := congrArg List.length hEq
      simp only [List.length_append, List.length_replicate] at hEven
      omega
    · rintro ⟨n, hn, rfl⟩
      have hHalf : (List.replicate n false ++ List.replicate n true).length / 2 = n := by
        simp; omega
      refine ⟨?_, by simp; omega⟩
      rw [hHalf]
  exact InArithmeticHierarchy.of_re hRE

/-- **Section 5 remark (`main.tex` lines 477–483)**: `eqLenLang` (viewed in `LangLeOmega Bool`)
does NOT belong to `finRightCongrLeOmegaClass`, so closing `{langU}` under Boolean-closed full
trio operations never yields the finite-word arithmetic hierarchy directly. -/
theorem eqLenLang_notMem_finRightCongrLeOmegaClass :
    (WordLeOmega.fin '' eqLenLang.toSet : LangLeOmega Bool) ∉ finRightCongrLeOmegaClass Bool := by
  intro hMem
  have hReg := isRegular_finPart_of_mem_finRightCongrLeOmegaClass hMem
  have hEq : LangLeOmega.finPart (WordLeOmega.fin '' eqLenLang.toSet) = eqLenLang := by
    ext w
    rw [LangLeOmega.mem_finPart]
    exact ⟨fun ⟨_, h, he⟩ ↦ WordLeOmega.fin.inj he ▸ h, fun h ↦ ⟨w, h, rfl⟩⟩
  rw [hEq] at hReg
  exact not_isRegular_eqLenLang hReg

/-- The pure `ω`-language class of languages whose right congruence has finite index. -/
def finRightCongrOmegaClass (α : Type) : Set (ωLanguage α) :=
  {K | Finite (Quotient (omegaRightCongruence K))}

/-- Membership characterization of `finRightCongrOmegaClass`. -/
theorem mem_finRightCongrOmegaClass_iff {α : Type} (K : ωLanguage α) :
    K ∈ finRightCongrOmegaClass α ↔ Finite (Quotient (omegaRightCongruence K)) :=
  Iff.rfl

private theorem leOmegaRightCongruence_infImage_iff {α : Type} (K : ωLanguage α) (u u' : List α) :
    (leOmegaRightCongruence (WordLeOmega.inf '' K.toSet)).r u u' ↔
      (omegaRightCongruence K).r u u' := by
  rw [leOmegaRightCongruence_r_iff, omegaRightCongruence_r_iff]
  simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, WordLeOmega.inf.injEq,
    exists_eq_right]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ trivial, h⟩⟩

private theorem finite_quotient_omegaRightCongruence_of_leOmega {α : Type} {L : LangLeOmega α}
    (hFin : Finite (Quotient (leOmegaRightCongruence L))) :
    Finite (Quotient (omegaRightCongruence L.infPart)) :=
  finite_quotient_of_factor (Quotient.mk (leOmegaRightCongruence L)) fun u u' h ↦ by
    have hr := (leOmegaRightCongruence_r_iff L u u').1 (Quotient.exact h)
    rw [omegaRightCongruence_r_iff]
    intro w
    simpa [LangLeOmega.mem_infPart] using hr.2 w

/-- `finRightCongrOmegaClass` is a Boolean-closed full trio of pure `ω`-languages. -/
theorem isBooleanClosedOmega_finRightCongrOmegaClass :
    IsBooleanClosedOmega (fun α _ ↦ finRightCongrOmegaClass α) where
  sup := by
    intro α _ K₁ K₂ h₁ h₂
    have _ : Finite (Quotient (omegaRightCongruence K₁)) := h₁
    have _ : Finite (Quotient (omegaRightCongruence K₂)) := h₂
    have h₁' : (WordLeOmega.inf '' K₁.toSet : LangLeOmega α) ∈ finRightCongrLeOmegaClass α :=
      finite_quotient_of_factor (Quotient.mk (omegaRightCongruence K₁)) fun u u' h ↦
        (leOmegaRightCongruence_infImage_iff K₁ u u').2 (Quotient.exact h)
    have h₂' : (WordLeOmega.inf '' K₂.toSet : LangLeOmega α) ∈ finRightCongrLeOmegaClass α :=
      finite_quotient_of_factor (Quotient.mk (omegaRightCongruence K₂)) fun u u' h ↦
        (leOmegaRightCongruence_infImage_iff K₂ u u').2 (Quotient.exact h)
    have hU := isBooleanClosedLeOmega_finRightCongrLeOmegaClass.union h₁' h₂'
    have hEq : ((WordLeOmega.inf '' K₁.toSet) ∪ (WordLeOmega.inf '' K₂.toSet) :
        LangLeOmega α).infPart = K₁ ⊔ K₂ :=
      ωLanguage.mem_ext fun u ↦ by
        rw [LangLeOmega.mem_infPart]
        simp only [Set.mem_union, Set.mem_image, WordLeOmega.inf.injEq, exists_eq_right]
        exact Iff.rfl
    rw [← hEq]
    exact finite_quotient_omegaRightCongruence_of_leOmega hU
  compl := by
    intro α _ K hK
    have _ : Finite (Quotient (omegaRightCongruence K)) := hK
    refine finite_quotient_of_factor (Quotient.mk (omegaRightCongruence K)) fun u u' h ↦ ?_
    have hr := (omegaRightCongruence_r_iff K u u').1 (Quotient.exact h)
    rw [omegaRightCongruence_r_iff]
    intro w
    change ¬ (u ++ω w ∈ K) ↔ ¬ (u' ++ω w ∈ K)
    rw [hr w]

/-- `finRightCongrOmegaClass` is a full trio of pure `ω`-languages. -/
theorem isFullTrioOmega_finRightCongrOmegaClass :
    IsFullTrioOmega (fun α _ ↦ finRightCongrOmegaClass α) where
  image := by
    intro α β _ _ f K hK
    have _ : Finite (Quotient (omegaRightCongruence K)) := hK
    have hK' : (WordLeOmega.inf '' K.toSet : LangLeOmega α) ∈ finRightCongrLeOmegaClass α :=
      finite_quotient_of_factor (Quotient.mk (omegaRightCongruence K)) fun u u' h ↦
        (leOmegaRightCongruence_infImage_iff K u u').2 (Quotient.exact h)
    have hImg := isFullTrioLeOmega_finRightCongrLeOmegaClass.image f hK'
    have hEq : (LangLeOmega.image f (WordLeOmega.inf '' K.toSet)).infPart = omegaHomImage f K := by
      refine ωLanguage.mem_ext fun v ↦ ?_
      rw [LangLeOmega.mem_infPart, LangLeOmega.mem_image_iff, mem_omegaHomImage_iff]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩; exact ⟨u, hu, h⟩
      · rintro ⟨u, hu, h⟩; exact ⟨.inf u, ⟨u, hu, rfl⟩, h⟩
    rw [← hEq]
    exact finite_quotient_omegaRightCongruence_of_leOmega hImg
  preimage := by
    intro α β _ _ f K hK
    have _ : Finite (Quotient (omegaRightCongruence K)) := hK
    have hK' : (WordLeOmega.inf '' K.toSet : LangLeOmega β) ∈ finRightCongrLeOmegaClass β :=
      finite_quotient_of_factor (Quotient.mk (omegaRightCongruence K)) fun u u' h ↦
        (leOmegaRightCongruence_infImage_iff K u u').2 (Quotient.exact h)
    have hPre := isFullTrioLeOmega_finRightCongrLeOmegaClass.preimage f hK'
    have hEq : (LangLeOmega.preimage f (WordLeOmega.inf '' K.toSet)).infPart =
        omegaHomPreimage f K := by
      refine ωLanguage.mem_ext fun u ↦ ?_
      rw [LangLeOmega.mem_infPart, LangLeOmega.mem_preimage, mem_omegaHomPreimage_iff]
      simp only [Set.mem_image, eq_comm]
      exact Iff.rfl
    rw [← hEq]
    exact finite_quotient_omegaRightCongruence_of_leOmega hPre
  inter_reg := by
    intro α _ K R hK hR
    have _ : Finite (Quotient (omegaRightCongruence K)) := hK
    have _ : Finite (Quotient (omegaRightCongruence R)) :=
      finite_quotient_omegaRightCongruence_of_isRegular hR
    refine finite_quotient_of_factor
      (fun u ↦ (Quotient.mk (omegaRightCongruence K) u,
        Quotient.mk (omegaRightCongruence R) u)) fun u u' h ↦ ?_
    have h₁ := (omegaRightCongruence_r_iff K u u').1 (Quotient.exact (Prod.mk.inj h).1)
    have h₂ := (omegaRightCongruence_r_iff R u u').1 (Quotient.exact (Prod.mk.inj h).2)
    rw [omegaRightCongruence_r_iff]
    intro w
    change (u ++ω w ∈ K ∧ u ++ω w ∈ R) ↔ (u' ++ω w ∈ K ∧ u' ++ω w ∈ R)
    rw [h₁ w, h₂ w]

/-- An `ω`-language (`{false^n true^n false^ω | n ≥ 1}`) outside `finRightCongrOmegaClass`. -/
def eqLenOmegaLang : ωLanguage Bool :=
  ωLanguage.ofSet {u : ωSequence Bool |
    ∃ n ≥ 1, u = (List.replicate n false ++ List.replicate n true) ++ω ωSequence.const false}

/-- `eqLenOmegaLang` has infinite-index right congruence, witnessing properness of
`finRightCongrOmegaClass`. -/
theorem eqLenOmegaLang_notMem_finRightCongrOmegaClass :
    eqLenOmegaLang ∉ finRightCongrOmegaClass Bool := by
  intro hFin
  have hInj : Function.Injective (fun n : ℕ ↦
      Quotient.mk (omegaRightCongruence eqLenOmegaLang) (List.replicate (n + 1) false)) := by
    intro m n hEq
    have hr := (omegaRightCongruence_r_iff eqLenOmegaLang _ _).1 (Quotient.exact hEq)
    have hMem : List.replicate (m + 1) false ++ω
        (List.replicate (m + 1) true ++ω ωSequence.const false) ∈ eqLenOmegaLang := by
      refine ⟨m + 1, by omega, ?_⟩
      rw [ωSequence.append_append_ωSequence]
    have hMem' := (hr (List.replicate (m + 1) true ++ω ωSequence.const false)).1 hMem
    obtain ⟨k, _, hk⟩ := hMem'
    rw [← ωSequence.append_append_ωSequence] at hk
    have hFirstT : ∀ {a b : ℕ} (hb : 1 ≤ b),
        (∀ i < a, ((List.replicate a false ++ List.replicate b true) ++ω
            ωSequence.const false) i = false) ∧
        ((List.replicate a false ++ List.replicate b true) ++ω ωSequence.const false) a = true := by
      intro a b hb
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · rw [ωSequence.get_append_left (h := by simp; omega),
          List.getElem_append_left (by simp [hi]), List.getElem_replicate]
      · rw [ωSequence.get_append_left (h := by simp; omega),
          List.getElem_append_right (by simp)]
        simp
    have hLastT : ∀ {a b : ℕ},
        ((List.replicate a false ++ List.replicate b true) ++ω ωSequence.const false) (a + b) =
          false ∧
        (∀ j < b, ((List.replicate a false ++ List.replicate b true) ++ω
            ωSequence.const false) (a + j) = true) := by
      intro a b
      refine ⟨?_, fun j hj ↦ ?_⟩
      · rw [ωSequence.get_append_right' (by simp)]; rfl
      · rw [ωSequence.get_append_left (h := by simp; omega),
          List.getElem_append_right (by simp)]
        simp
    have hkn : n + 1 = k := by
      rcases lt_trichotomy (n + 1) k with hlt | heq | hgt
      · have h1 := (hFirstT (a := n + 1) (b := m + 1) (by omega)).2
        have h2 := (hFirstT (a := k) (b := k) (by omega)).1 (n + 1) hlt
        rw [hk] at h1; rw [h2] at h1; exact False.elim (Bool.noConfusion h1)
      · exact heq
      · have h1 := (hFirstT (a := k) (b := k) (by omega)).2
        have h2 := (hFirstT (a := n + 1) (b := m + 1) (by omega)).1 k hgt
        rw [← hk] at h1; rw [h2] at h1; exact False.elim (Bool.noConfusion h1)
    have hkm : m + 1 = k := by
      rcases lt_trichotomy (m + 1) k with hlt | heq | hgt
      · have h1 := (hLastT (a := n + 1) (b := m + 1)).1
        have h2 := (hLastT (a := k) (b := k)).2 (m + 1) hlt
        rw [hk, hkn] at h1; rw [h2] at h1; exact False.elim (Bool.noConfusion h1)
      · exact heq
      · have h1 := (hLastT (a := k) (b := k)).1
        have h2 := (hLastT (a := n + 1) (b := m + 1)).2 k hgt
        rw [← hk] at h1
        have hIdx : k + k = n + 1 + k := by omega
        rw [hIdx, h2] at h1
        exact False.elim (Bool.noConfusion h1)
    omega
  have _ : Finite (Quotient (omegaRightCongruence eqLenOmegaLang)) := hFin
  exact (Set.infinite_range_of_injective hInj) (Set.toFinite _)

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

private theorem not_isRegular_langU'_aux : ¬ langU'.IsRegular := by
  intro hReg
  have hEq : langU = omegaPreimage some langU' := by
    refine ωLanguage.mem_ext fun u ↦ ?_
    rw [mem_omegaPreimage, mem_langU'_iff, concatInL_iff_of_eq_inf]
    simpa [ωSequence.get_map] using concatSeq_singleton u
  exact not_isRegular_langU (hEq ▸ isRegular_omegaPreimage some hReg)

/-- Joint-hypothesis non-vacuity witness for **Theorem 1.4 (`th:mso el`)**:
`langU'` is non-regular, has neutral letter `none`, and is neither empty nor universal. -/
theorem nonvacuity_thm_1_4 :
    ¬ langU'.IsRegular ∧ HasNeutralLetter langU' none ∧
      (∃ u, u ∈ langU') ∧ (∃ u, u ∉ langU') := by
  refine ⟨not_isRegular_langU'_aux, hasNeutralLetter_langU',
    ⟨ωSequence.const (some true), ?_⟩, ⟨ωSequence.const (some false), ?_⟩⟩
  · rw [mem_langU'_iff]
    change concatInL langU (fun n ↦ [(ωSequence.const true) n])
    rw [concatInL_iff_of_eq_inf (concatSeq_singleton (ωSequence.const true))]
    exact const_true_mem_langU
  · rw [mem_langU'_iff]
    change ¬ concatInL langU (fun n ↦ [(ωSequence.const false) n])
    rw [concatInL_iff_of_eq_inf (concatSeq_singleton (ωSequence.const false))]
    intro h
    obtain ⟨l, hl⟩ := (mem_langU_iff.1 h) 1
    exact Bool.noConfusion (hl 0 (by omega))

/-- Joint-hypothesis non-vacuity witness for **Theorem 2.1 (`thm:finite`)**:
there exists a Boolean-closed full trio containing a non-regular language (`eqLenLang`),
and `eqLenLang` is a non-regular language in `InArithmeticHierarchy`. -/
theorem nonvacuity_thm_2_1 :
    ∃ (ℒ : ∀ (α : Type) [Finite α], Set (Language α)),
      IsFullTrio ℒ ∧ IsBooleanClosed ℒ ∧
        eqLenLang ∈ ℒ Bool ∧ ¬ eqLenLang.IsRegular ∧ InArithmeticHierarchy eqLenLang :=
  ⟨fun _ _ ↦ Set.univ,
    ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩,
    ⟨fun _ _ ↦ trivial, fun _ ↦ trivial⟩,
    trivial, not_isRegular_eqLenLang, inArithmeticHierarchy_eqLenLang⟩

/-- Joint-hypothesis non-vacuity witness for **Theorem 3.1 (`thm:omega-congruence`)**:
the non-trivial `ω`-language `{u : ωSequence Bool | u 0 = true}` is `ω`-regular (and neither empty
nor universal), while `langU` is non-regular. -/
theorem nonvacuity_thm_3_1 :
    ∃ K : ωLanguage Bool, K.IsRegular ∧ (∃ u, u ∈ K) ∧ (∃ u, u ∉ K) ∧ ¬ langU.IsRegular := by
  let K : ωLanguage Bool := ωLanguage.ofSet {u : ωSequence Bool | u 0 = true}
  let na : NA.Buchi (Option Bool) Bool :=
    { Tr := fun s b s' ↦ match s with
        | none => s' = some b
        | some c => s' = some c
      start := {none}
      accept := {some true} }
  have hReg : K.IsRegular := by
    rw [ωLanguage.isRegular_iff.{0, 0}]
    refine ⟨Option Bool, inferInstance, na, ωLanguage.mem_ext fun u ↦ ?_⟩
    rw [ωAcceptor.mem_language]
    change (∃ ss, na.Run u ss ∧ ∃ᶠ k in atTop, ss k ∈ ({some true} : Set (Option Bool))) ↔
      u 0 = true
    constructor
    · rintro ⟨ss, hrun, hacc⟩
      have h0 : ss 0 = none := hrun.start
      have h1 : ss 1 = some (u 0) := by have := hrun.trans 0; rwa [h0] at this
      have hall : ∀ k, ss (k + 1) = some (u 0) := fun k ↦ by
        induction k with
        | zero => exact h1
        | succ k ih => have := hrun.trans (k + 1); rwa [ih] at this
      rw [Filter.frequently_atTop] at hacc
      obtain ⟨k, hk, hkAcc⟩ := hacc 1
      cases k with
      | zero => omega
      | succ k => rw [hall k] at hkAcc; exact Option.some.inj hkAcc
    · intro hu0
      let ss : ωSequence (Option Bool) := ωSequence.mk fun k ↦ if k = 0 then none else some true
      refine ⟨ss, ⟨rfl, fun k ↦ ?_⟩, ?_⟩
      · cases k with
        | zero => change some true = some (u 0); rw [hu0]
        | succ k => rfl
      · rw [Filter.frequently_atTop]
        intro M
        exact ⟨M + 1, by omega, rfl⟩
  exact ⟨K, hReg, ⟨ωSequence.const true, rfl⟩, ⟨ωSequence.const false, Bool.noConfusion⟩,
    not_isRegular_langU⟩

/-- Joint-hypothesis non-vacuity witness for **Lemma 3.2 (`lem:congruence`)**:
a non-trivial finite-index relation recognizing the proper, nonempty `ω`-language
`{u : ωSequence Bool | ∃ n, u n = false}`. -/
theorem nonvacuity_lem_3_2 :
    ∃ (L : ωLanguage Bool) (r : Setoid (List Bool)),
      Finite (Quotient r) ∧ RecognizesOmegaLang r L ∧
        (∃ u, u ∈ L) ∧ (∃ u, u ∉ L) ∧ ¬ r.r [] [false] := by
  let L : ωLanguage Bool := ωLanguage.ofSet {u : ωSequence Bool | ∃ n, u n = false}
  let r : Setoid (List Bool) :=
    { r := fun u v ↦ (u = [] ↔ v = []) ∧ (false ∈ u ↔ false ∈ v)
      iseqv :=
        { refl := fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩
          symm := fun h ↦ ⟨h.1.symm, h.2.symm⟩
          trans := fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩ } }
  have hFin : Finite (Quotient r) :=
    finite_quotient_of_factor (fun u : List Bool ↦ (decide (u = []), decide (false ∈ u)))
      fun u v h ↦ by
        have h1 := (Prod.mk.inj h).1
        have h2 := (Prod.mk.inj h).2
        simp only [decide_eq_decide] at h1 h2
        exact ⟨h1, h2⟩
  have hRec : RecognizesOmegaLang r L := by
    rw [recognizesOmegaLang_iff]
    intro u v huv
    have hHasF : ∀ (w : ℕ → List Bool), concatInL L w ↔
        HasInfNonempty w ∧ ∃ n, false ∈ w n := fun w ↦ by
      rw [concatInL_iff]
      constructor
      · rintro ⟨z, hz, n, hzn⟩
        have hz' := (concatSeq_eq_inf_iff).1 hz
        refine ⟨hz'.1, ?_⟩
        obtain ⟨N, hN⟩ := exists_lt_length_prefixConcat hz'.1 n
        have hMemPref : false ∈ prefixConcat w N := by
          rw [← hzn, hz'.2 N n hN]; exact List.getElem_mem _
        have hFlat : prefixConcat w N = (List.range N).flatMap w := by
          clear hMemPref hN; induction N with
          | zero => exact prefixConcat_zero _
          | succ N ih => rw [prefixConcat_succ, ih, List.range_succ, List.flatMap_append,
              List.flatMap_singleton]
        rw [hFlat, List.mem_flatMap] at hMemPref
        obtain ⟨k, _, hfk⟩ := hMemPref
        exact ⟨k, hfk⟩
      · rintro ⟨hInf, k, hfk⟩
        obtain ⟨z, hz⟩ := exists_concatSeq_eq_inf hInf
        refine ⟨z, hz, ?_⟩
        have hz' := (concatSeq_eq_inf_iff).1 hz
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hfk
        have hlt : (prefixConcat w k).length + j < (prefixConcat w (k + 1)).length := by
          rw [prefixConcat_succ, List.length_append]; omega
        refine ⟨(prefixConcat w k).length + j, ?_⟩
        rw [hz'.2 (k + 1) _ hlt]
        have h1 : (prefixConcat w (k + 1))[(prefixConcat w k).length + j]'hlt =
            (prefixConcat w k ++ w k)[(prefixConcat w k).length + j]'(by
              rw [← prefixConcat_succ]; exact hlt) := by congr 1; exact prefixConcat_succ w k
        rw [h1, List.getElem_append_right (Nat.le_add_right _ _)]
        simpa using hget
    rw [hHasF u, hHasF v, hasInfNonempty_iff, hasInfNonempty_iff]
    constructor
    · rintro ⟨hInf, k, hfk⟩
      exact ⟨fun m ↦ by obtain ⟨n, hn, hne⟩ := hInf m; exact ⟨n, hn, mt (huv n).1.2 hne⟩,
        k, (huv k).2.1 hfk⟩
    · rintro ⟨hInf, k, hfk⟩
      exact ⟨fun m ↦ by obtain ⟨n, hn, hne⟩ := hInf m; exact ⟨n, hn, mt (huv n).1.1 hne⟩,
        k, (huv k).2.2 hfk⟩
  refine ⟨L, r, hFin, hRec, ⟨ωSequence.const false, 0, rfl⟩,
    ⟨ωSequence.const true, fun ⟨_, h⟩ ↦ Bool.noConfusion h⟩, ?_⟩
  intro h
  exact List.cons_ne_nil false [] (h.1.1 rfl)

/-- Joint-hypothesis non-vacuity witness for **Lemma 4.2 (`lem:congruence-game`)**:
`langU` is non-regular, excludes `ωSequence.const false`, and contains `ωSequence.const true`. -/
theorem nonvacuity_lem_4_2 :
    ¬ langU.IsRegular ∧ ωSequence.const false ∉ langU ∧ ωSequence.const true ∈ langU := by
  refine ⟨not_isRegular_langU, fun h ↦ ?_, const_true_mem_langU⟩
  obtain ⟨l, hl⟩ := (mem_langU_iff.1 h) 1
  exact Bool.noConfusion (hl 0 (by omega))

/-- Joint-hypothesis non-vacuity witness for **Corollary 4.3 (`cor:u`)**:
`langU'` is non-regular with neutral letter `none`, and `langU` is a non-regular `MSO+U`-definable
language. -/
theorem nonvacuity_cor_4_3 :
    ¬ langU'.IsRegular ∧ HasNeutralLetter langU' none ∧
      MSOPlusUDefinable langU ∧ ¬ langU.IsRegular :=
  ⟨not_isRegular_langU'_aux, hasNeutralLetter_langU',
    (msoPlusUDefinable_iff_msoPlusLangUDefinable langU).2
      ((msoPlusLDefinable_iff_closure langU langU).2 MSOPlusLClosure.base),
    not_isRegular_langU⟩

/-- Joint-hypothesis non-vacuity witness for **Theorem 5.1 (`thm:full trios`)**:
`finRightCongrLeOmegaClass` is a genuine proper Boolean-closed full trio of `LangLeOmega`
containing non-regular `langU` (and excluding `eqLenLang`), while `eqLenLang` is in
`InArithmeticHierarchy`. -/
theorem nonvacuity_thm_5_1 :
    IsFullTrioLeOmega (fun α _ ↦ finRightCongrLeOmegaClass α) ∧
      IsBooleanClosedLeOmega (fun α _ ↦ finRightCongrLeOmegaClass α) ∧
      (WordLeOmega.inf '' langU.toSet : LangLeOmega Bool) ∈ finRightCongrLeOmegaClass Bool ∧
      ¬ LangLeOmega.IsRegular (WordLeOmega.inf '' langU.toSet) ∧
      InArithmeticHierarchy eqLenLang ∧
      (WordLeOmega.fin '' eqLenLang.toSet : LangLeOmega Bool) ∉ finRightCongrLeOmegaClass Bool := by
  refine ⟨isFullTrioLeOmega_finRightCongrLeOmegaClass,
    isBooleanClosedLeOmega_finRightCongrLeOmegaClass,
    langU_mem_finRightCongrLeOmegaClass, ?_,
    inArithmeticHierarchy_eqLenLang,
    eqLenLang_notMem_finRightCongrLeOmegaClass⟩
  intro hReg
  have hInf := ((LangLeOmega.isRegular_iff _).1 hReg).2
  have hEq : LangLeOmega.infPart (WordLeOmega.inf '' langU.toSet) = langU :=
    ωLanguage.mem_ext fun u ↦ by
      rw [LangLeOmega.mem_infPart]
      simp only [Set.mem_image, WordLeOmega.inf.injEq, exists_eq_right]
      exact Iff.rfl
  exact not_isRegular_langU (hEq ▸ hInf)

/-- Joint-hypothesis non-vacuity witness for the pure `ω`-language analog of **Theorem 5.1**:
`finRightCongrOmegaClass` is a genuine proper Boolean-closed full trio of `ω`-languages containing
non-regular `langU` (and excluding `eqLenOmegaLang`), while `eqLenLang` is in
`InArithmeticHierarchy`. -/
theorem nonvacuity_thm_5_1_omega :
    IsFullTrioOmega (fun α _ ↦ finRightCongrOmegaClass α) ∧
      IsBooleanClosedOmega (fun α _ ↦ finRightCongrOmegaClass α) ∧
      langU ∈ finRightCongrOmegaClass Bool ∧
      ¬ langU.IsRegular ∧
      InArithmeticHierarchy eqLenLang ∧
      eqLenOmegaLang ∉ finRightCongrOmegaClass Bool :=
  ⟨isFullTrioOmega_finRightCongrOmegaClass,
    isBooleanClosedOmega_finRightCongrOmegaClass,
    finite_quotient_omegaRightCongruence_langU,
    not_isRegular_langU,
    inArithmeticHierarchy_eqLenLang,
    eqLenOmegaLang_notMem_finRightCongrOmegaClass⟩

end Papers.arxiv_2002_09393
