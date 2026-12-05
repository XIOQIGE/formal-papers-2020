module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toniann Pitassi, Morgan Shirley, and Thomas
   Watson, "Nondeterministic and Randomized Boolean Hierarchies in Communication Complexity",
   lipics-icalp-2020-92, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.92. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2020_92.LiftingPPar
import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `⊕_q GapOR`, Lemma 14, and Easy-Direction `RP(q)` Lifting

This file formalizes Definition 13, Lemma 14, and the easy direction of `RP(q)` lifting from
Section 3.2 of Pitassi, Shirley, and Watson (ICALP 2020):

* **Definition 13**: `GapOR` and `⊕_q GapOR` (`gapOr`, `parityGapOr`), together with
  `RP^dt(GapOR) ≤ 1` (`rpDtComplexity_gapOr_le_one`) and `RP(q)^dt(⊕_q GapOR) = O_q(1)`
  (`rpqDtComplexity_parityGapOr_le`).
* **Lemma 14**: `NP(q)^dt(¬(⊕_q GapOR)) = Ω_q(n)` (`lemma14_neg_parityGapOr_lb`), proved by an
  adversary argument on parity-form `NP(q)^dt` decision trees.
* **Easy direction of `RP(q)` lifting**: `RP(q)^cc(f ∘ g^N) ≤ RP(q)^dt(f) · (⌈log₂ m⌉ + 1)`
  (`rpqCcComplexity_lift_le`).
-/

public section

namespace Papers.lipics_icalp_2020_92

open Cslib Cslib.Communication Cslib.Communication.Lifting Cslib.Logic.PL Cslib.Probability Finset

/-! ### Definition 13: `GapOR` and `⊕_q GapOR` -/

/-- Promise predicate for `GapOR` on `n` bits: either all zeros or at least half ones (`n ≤ 2s`). -/
@[expose] def gapOrValid (n : ℕ) (w : Fin n → Bool) : Prop :=
  (∀ j : Fin n, w j = false) ∨ n ≤ 2 * #(Finset.univ.filter fun j : Fin n => w j = true)

/-- The partial query function `GapOR` on `n` bits: `0` on `0^n`, `1` on strings with at least
`n / 2` ones (`n ≤ 2 · |w|`), undefined elsewhere. -/
@[expose] noncomputable def gapOr (n : ℕ) : PartialQueryFun (Fin n) := fun w =>
  @ite _ (∀ j : Fin n, w j = false) (Classical.dec _) (some false)
    (@ite _ (n ≤ 2 * #(Finset.univ.filter fun j : Fin n => w j = true)) (Classical.dec _)
      (some true) none)

/-- **Definition 13**: `⊕_q GapOR : ({0,1}^n)^q → {0,1}`, defined on inputs where every block is
either all zeros or at least half ones, outputting `1` iff an odd number of blocks are nonzero. -/
@[expose] noncomputable def parityGapOr (q n : ℕ) : PartialQueryFun (Fin q × Fin n) := fun z =>
  @ite _ (∀ i : Fin q, gapOrValid n fun j => z (i, j)) (Classical.dec _)
    (some (decide (Odd #(Finset.univ.filter fun i : Fin q => ∃ j : Fin n, z (i, j) = true))))
    none

/-- Characterization of defined outputs of `parityGapOr`. -/
theorem parityGapOr_eq_some_iff (q n : ℕ) (z : Fin q × Fin n → Bool) (b : Bool) :
    parityGapOr q n z = some b ↔
      (∀ i : Fin q, gapOrValid n fun j => z (i, j)) ∧
        b = decide (Odd #(Finset.univ.filter fun i : Fin q => ∃ j : Fin n, z (i, j) = true)) := by
  simp only [parityGapOr]
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun hb => ⟨h, hb.symm⟩, fun ⟨_, hb⟩ => hb.symm⟩
  · simp [h]

/-- `RP^dt(GapOR) ≤ 1`: sampling a uniformly random coordinate gives a 1-query `RP^dt` decision
tree for `GapOR`. -/
theorem rpDtComplexity_gapOr_le_one (n : ℕ) : rpDtComplexity (gapOr n) ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine rpDtComplexity_le_iff.mpr ⟨PMF.pure (.leaf false), ?_, ?_⟩
    · intro w b hw
      have hb : b = false := by
        have h0 : ∀ j : Fin 0, w j = false := fun j => j.elim0
        simp only [gapOr] at hw
        split_ifs at hw
        exact (Option.some.inj hw).symm
      subst hb
      intro t ht
      simp only [PMF.support_pure, Set.mem_singleton_iff] at ht
      subst ht; rfl
    · rw [RPdt.cost_le_iff]
      intro t ht
      simp only [PMF.support_pure, Set.mem_singleton_iff] at ht
      subst ht; simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let μ : RPdt (Fin n) :=
      (PMF.uniformOfFintype (Fin n)).map fun j => DecisionTree.node j (.leaf false) (.leaf true)
    refine rpDtComplexity_le_iff.mpr ⟨μ, ?_, ?_⟩
    · intro w b hw
      simp only [gapOr] at hw
      split_ifs at hw with hall hhalf
      · have hb : b = false := (Option.some.inj hw).symm
        subst hb
        intro t ht
        simp only [μ, PMF.mem_support_map_iff] at ht
        obtain ⟨j, _, rfl⟩ := ht
        simp [hall j]
      · have hb : b = true := (Option.some.inj hw).symm
        subst hb
        change (1 / 2 : ℝ) ≤ (μ.toOuterMeasure {t | t.eval w = true}).toReal
        have hpre : (fun j : Fin n => DecisionTree.node j (.leaf false) (.leaf true)) ⁻¹'
            {t | t.eval w = true} = {j : Fin n | w j = true} := by
          ext j; simp [DecisionTree.eval_node]
        rw [PMF.toOuterMeasure_map_apply, hpre]
        have hmeas : (PMF.uniformOfFintype (Fin n)).toOuterMeasure {j : Fin n | w j = true} =
            (#(Finset.univ.filter fun j : Fin n => w j = true) : ENNReal) / (n : ENNReal) := by
          rw [PMF.toOuterMeasure_apply_fintype]
          simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Set.indicator, Set.mem_ofPred_eq]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        rw [hmeas, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hnat : (n : ℝ) ≤ 2 * (#(Finset.univ.filter fun j : Fin n => w j = true) : ℝ) := by
          exact_mod_cast hhalf
        linarith
    · rw [RPdt.cost_le_iff]
      intro t ht
      simp only [μ, PMF.mem_support_map_iff] at ht
      obtain ⟨j, _, rfl⟩ := ht
      simp

/-- Relabel query coordinates of an `RP^dt` decision tree via `f : ι → κ`. -/
noncomputable def mapRPdt {ι κ : Type*} (f : ι → κ) (μ : RPdt ι) : RPdt κ :=
  μ.map (DecisionTree.mapQueries f)

/-- Relabeling query coordinates preserves `RPdt.ValidAt`. -/
theorem validAt_mapRPdt {ι κ : Type*} (f : ι → κ) (μ : RPdt ι) (z : κ → Bool) (b : Bool)
    (h : RPdt.ValidAt μ (z ∘ f) b) : RPdt.ValidAt (mapRPdt f μ) z b := by
  cases b
  · intro t ht
    simp only [mapRPdt, PMF.mem_support_map_iff] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := ht
    simpa [DecisionTree.eval_mapQueries] using h t₀ ht₀
  · change (1 / 2 : ℝ) ≤ ((mapRPdt f μ).toOuterMeasure {t | t.eval z = true}).toReal
    rw [mapRPdt, PMF.toOuterMeasure_map_apply]
    have hpre : DecisionTree.mapQueries f ⁻¹' {t | t.eval z = true} =
        {t | t.eval (z ∘ f) = true} := by
      ext t; simp [DecisionTree.eval_mapQueries]
    rw [hpre]
    exact h

/-- Relabeling query coordinates does not increase `RPdt.cost`. -/
theorem cost_mapRPdt_le {ι κ : Type*} (f : ι → κ) (μ : RPdt ι) :
    RPdt.cost (mapRPdt f μ) ≤ RPdt.cost μ := by
  rw [RPdt.cost_le_iff]
  intro t ht
  simp only [mapRPdt, PMF.mem_support_map_iff] at ht
  obtain ⟨t₀, ht₀, rfl⟩ := ht
  simpa [DecisionTree.depth_mapQueries] using RPdt.cost_le_iff.mp le_rfl t₀ ht₀

/-- `RP(q)^dt(⊕_q GapOR) = O_q(1)` (combining `rpDtComplexity_gapOr_le_one` with Lemma 8). -/
theorem rpqDtComplexity_parityGapOr_le (q n : ℕ) :
    rpqDtComplexity q (parityGapOr q n) ≤ (max 1 (q * max 1 q) * q : ℕ) := by
  classical
  obtain ⟨μ₀, hμ₀_comp, hμ₀_cost⟩ := rpDtComplexity_le_iff.mp (rpDtComplexity_gapOr_le_one n)
  let μ : RPqDt q (Fin q × Fin n) := fun i => mapRPdt (fun j => (i, j)) μ₀
  have hpar_comp : RPqDt.ComputesParity μ (parityGapOr q n) := by
    intro z b hz
    simp only [parityGapOr] at hz
    split_ifs at hz with hval
    have hb := (Option.some.inj hz).symm
    subst hb
    refine ⟨fun i => decide (∃ j : Fin n, z (i, j) = true), ?_, ?_⟩
    · intro i
      refine validAt_mapRPdt (fun j => (i, j)) μ₀ z _ ?_
      have hvi := hval i
      by_cases hex : ∃ j : Fin n, z (i, j) = true
      · have hnotall : ¬∀ j : Fin n, z (i, j) = false := by
          obtain ⟨j, hj⟩ := hex
          intro hall; exact Bool.false_ne_true ((hall j).symm.trans hj)
        have hhalf : n ≤ 2 * #(Finset.univ.filter fun j : Fin n => z (i, j) = true) :=
          hvi.resolve_left hnotall
        have hgap : gapOr n (z ∘ fun j => (i, j)) = some true := by
          simp only [gapOr, Function.comp_apply]
          split_ifs
          rfl
        simpa [hex] using hμ₀_comp (z ∘ fun j => (i, j)) true hgap
      · have hall : ∀ j : Fin n, z (i, j) = false := fun j =>
          Bool.eq_false_iff.mpr fun h => hex ⟨j, h⟩
        have hgap : gapOr n (z ∘ fun j => (i, j)) = some false := by
          simp only [gapOr, Function.comp_apply]
          split_ifs
          rfl
        simpa [hex] using hμ₀_comp (z ∘ fun j => (i, j)) false hgap
    · simp only [parityVec_eq_decide_odd, decide_eq_true_eq]
  have hpar_cost : RPqDt.cost μ ≤ q := by
    calc ∑ i : Fin q, RPdt.cost (μ i)
        ≤ ∑ _i : Fin q, (1 : ℕ∞) :=
          Finset.sum_le_sum fun i _ => (cost_mapRPdt_le _ _).trans hμ₀_cost
      _ = (q : ℕ∞) := by simp
  calc rpqDtComplexity q (parityGapOr q n)
      ≤ (max 1 (q * max 1 q) : ℕ) * rpqDtParityComplexity q (parityGapOr q n) :=
        (lemma8_rpDt q (parityGapOr q n)).2
    _ ≤ (max 1 (q * max 1 q) : ℕ) * (q : ℕ∞) :=
        mul_le_mul_right (iInf_le_of_le ⟨μ, hpar_comp⟩ hpar_cost) _
    _ = ((max 1 (q * max 1 q) * q : ℕ) : ℕ∞) := by push_cast; rfl

/-! ### Lemma 14: `NP(q)^dt(¬(⊕_q GapOR)) = Ω_q(n)` -/

/-- Adversary input `z(J, S)`: coordinate `(i, a)` is `1` iff block `i ∈ J` and `(i, a) ∉ S`. -/
private noncomputable def advInput {q n : ℕ} (J : Finset (Fin q)) (S : Finset (Fin q × Fin n)) :
    Fin q × Fin n → Bool :=
  fun p => @decide (p.1 ∈ J ∧ p ∉ S) (Classical.dec _)

/-- Parity-form lower bound for Lemma 14: any parity-form `NP(q)^dt` decision tree computing
`¬(⊕_q GapOR)` (`q ≥ 1`) has cost at least `n / (2q)`. -/
private theorem lemma14_parity_lb {q n : ℕ}
    (T : NPqDt q (Fin q × Fin n))
    (hT : NPqDt.ComputesParity T (negPartialQuery (parityGapOr q n))) :
    n ≤ 2 * q * NPqDt.cost T := by
  classical
  set k := NPqDt.cost T
  by_contra hlt
  push Not at hlt
  have h2qk : 2 * (q * k) < n := by linarith
  have hvalid_of : ∀ (J : Finset (Fin q)) (S : Finset (Fin q × Fin n)), #S ≤ q * k →
      negPartialQuery (parityGapOr q n) (advInput J S) = some (!decide (Odd #J)) := by
    intro J S hS
    have hblock_ones : ∀ i ∈ J,
        n - #S ≤ #(Finset.univ.filter fun a : Fin n => advInput J S (i, a) = true) := by
      intro i hi
      let bad : Finset (Fin n) := Finset.univ.filter fun a : Fin n => (i, a) ∈ S
      have hbad_le : #bad ≤ #S := by
        have hinj : Set.InjOn (fun a : Fin n => (i, a)) (bad : Set (Fin n)) :=
          fun _ _ _ _ h => (Prod.mk.inj h).2
        rw [← Finset.card_image_of_injOn hinj]
        refine Finset.card_le_card fun p hp => ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
        exact (Finset.mem_filter.mp ha).2
      have hcompl : (Finset.univ.filter fun a : Fin n => advInput J S (i, a) = true) =
          Finset.univ \ bad := by
        ext a
        simp [advInput, bad, hi]
      rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
      omega
    have hval : ∀ i : Fin q, gapOrValid n fun a => advInput J S (i, a) := by
      intro i
      by_cases hi : i ∈ J
      · right
        have h1 := hblock_ones i hi
        dsimp only
        omega
      · left
        intro a
        simp [advInput, hi]
    have hnz :
        (Finset.univ.filter fun i : Fin q => ∃ a : Fin n, advInput J S (i, a) = true) = J := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha⟩
        simp only [advInput, decide_eq_true_eq] at ha
        exact ha.1
      · intro hi
        have hpos : 0 < #(Finset.univ.filter fun a : Fin n => advInput J S (i, a) = true) := by
          have := hblock_ones i hi
          omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        exact ⟨a, (Finset.mem_filter.mp ha).2⟩
    simp only [negPartialQuery_eq_map, parityGapOr]
    split_ifs
    simp [hnz]
  have hadv : ∀ j ≤ q,
      ∃ (J I : Finset (Fin q)) (S : Finset (Fin q × Fin n)),
        #J = j ∧ #I = j ∧ #S ≤ j * k ∧
        ∀ r ∈ I, ∃ t ∈ T r, t.eval (advInput J S) = true ∧
          ∀ l ∈ t, l.1.1 ∈ J ∨ (l.1 ∈ S ∧ l.2 = false) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨∅, ∅, ∅, by simp, by simp, by simp, fun _ h => by cases h⟩
    | succ j ih =>
      intro hjq
      obtain ⟨J, I, S, hJ, hI, hS, hsat⟩ := ih (by omega)
      have hSqk : #S ≤ q * k := hS.trans (Nat.mul_le_mul_right k (by omega))
      have hpar := hT (advInput J S) (!decide (Odd #J)) (hvalid_of J S hSqk)
      have hex_r : ∃ r : Fin q, r ∉ I ∧ (T r).eval (advInput J S) = true := by
        by_contra hall
        push Not at hall
        have hfilt :
            (Finset.univ.filter fun r : Fin q => (T r).eval (advInput J S) = true) = I := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hr
            by_contra hrI
            exact hall r hrI hr
          · intro hrI
            obtain ⟨t, ht, hteval, _⟩ := hsat r hrI
            exact (DNF.eval_eq_true_iff _ _).mpr ⟨t, ht, hteval⟩
        simp only [NPqDt.evalParity_eq_parityVec, parityVec_eq_decide_odd, hfilt, hI, hJ] at hpar
        cases hodd : decide (Odd j) <;> simp [hodd] at hpar
      obtain ⟨r₀, hr₀I, hr₀_eval⟩ := hex_r
      obtain ⟨t₀, ht₀, ht₀_eval⟩ := (DNF.eval_eq_true_iff _ _).mp hr₀_eval
      let S_new : Finset (Fin q × Fin n) :=
        ((t₀.filter fun l => @decide (l.1.1 ∉ J) (Classical.dec _)).map Prod.fst).toFinset
      have hSnew_card : #S_new ≤ k := by
        have hlen : t₀.length ≤ dnfWidth (T r₀) := dnfWidth_le_iff.mp le_rfl t₀ ht₀
        have hw : dnfWidth (T r₀) ≤ k :=
          Finset.single_le_sum (f := fun r : Fin q => dnfWidth (T r))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r₀)
        have h1 : #S_new ≤ (t₀.filter fun l => @decide (l.1.1 ∉ J) (Classical.dec _)).length :=
          (List.toFinset_card_le _).trans (by simp)
        exact h1.trans ((List.length_filter_le _ _).trans (hlen.trans hw))
      have hSnew_out : ∀ p ∈ S_new, p.1 ∉ J := by
        intro p hp
        simp only [S_new, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
        obtain ⟨l, ⟨_, hl⟩, rfl⟩ := hp
        exact hl
      have hex_i : ∃ i₀ : Fin q, i₀ ∉ J := by
        by_contra hall
        push Not at hall
        have hJu : J = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        have : #J = q := by simp [hJu]
        omega
      obtain ⟨i₀, hi₀J⟩ := hex_i
      let J' := insert i₀ J
      let I' := insert r₀ I
      let S' := S ∪ S_new
      have hagree : ∀ p : Fin q × Fin n, p.1 ∈ J → advInput J' S' p = advInput J S p := by
        intro p hpJ
        have hp_not_new : p ∉ S_new := fun h => hSnew_out p h hpJ
        simp [advInput, J', S', hpJ, hp_not_new]
      refine ⟨J', I', S', ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi₀J, hJ]
      · rw [Finset.card_insert_of_notMem hr₀I, hI]
      · calc #(S ∪ S_new) ≤ #S + #S_new := Finset.card_union_le _ _
          _ ≤ j * k + k := Nat.add_le_add hS hSnew_card
          _ = (j + 1) * k := by ring
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hrI
        · refine ⟨t₀, ht₀, ?_, ?_⟩
          · rw [Term.eval_eq_true_iff]
            intro l hl
            have hle := (Term.eval_eq_true_iff _ _).mp ht₀_eval l hl
            by_cases hlJ : l.1.1 ∈ J
            · rw [hagree l.1 hlJ, hle]
            · have hlSnew : l.1 ∈ S_new := by
                simp only [S_new, List.mem_toFinset, List.mem_map, List.mem_filter,
                  decide_eq_true_eq]
                exact ⟨l, ⟨hl, hlJ⟩, rfl⟩
              have hlfalse : l.2 = false := by
                simpa [advInput, hlJ] using hle.symm
              simp [advInput, S', hlSnew, hlfalse]
          · intro l hl
            by_cases hlJ : l.1.1 ∈ J
            · exact Or.inl (Finset.mem_insert_of_mem hlJ)
            · have hle := (Term.eval_eq_true_iff _ _).mp ht₀_eval l hl
              have hlfalse : l.2 = false := by simpa [advInput, hlJ] using hle.symm
              have hlSnew : l.1 ∈ S_new := by
                simp only [S_new, List.mem_toFinset, List.mem_map, List.mem_filter,
                  decide_eq_true_eq]
                exact ⟨l, ⟨hl, hlJ⟩, rfl⟩
              exact Or.inr ⟨Finset.mem_union_right _ hlSnew, hlfalse⟩
        · obtain ⟨t, ht, hteval, htspec⟩ := hsat r hrI
          refine ⟨t, ht, ?_, ?_⟩
          · rw [Term.eval_eq_true_iff]
            intro l hl
            have hle := (Term.eval_eq_true_iff _ _).mp hteval l hl
            rcases htspec l hl with hlJ | ⟨hlS, hlfalse⟩
            · rw [hagree l.1 hlJ, hle]
            · simp [advInput, S', hlS, hlfalse]
          · intro l hl
            rcases htspec l hl with hlJ | ⟨hlS, hlfalse⟩
            · exact Or.inl (Finset.mem_insert_of_mem hlJ)
            · exact Or.inr ⟨Finset.mem_union_left _ hlS, hlfalse⟩
  obtain ⟨J, I, S, hJ, hI, hS, hsat⟩ := hadv q le_rfl
  have hIu : I = Finset.univ := Finset.eq_univ_of_card I (by simp [hI])
  have hpar := hT (advInput J S) (!decide (Odd #J)) (hvalid_of J S hS)
  have hfilt : (Finset.univ.filter fun r : Fin q => (T r).eval (advInput J S) = true) =
      Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨t, ht, hteval, _⟩ := hsat r (hIu ▸ Finset.mem_univ r)
    exact (DNF.eval_eq_true_iff _ _).mpr ⟨t, ht, hteval⟩
  simp only [NPqDt.evalParity_eq_parityVec, parityVec_eq_decide_odd, hfilt, Finset.card_univ,
    Fintype.card_fin, hJ] at hpar
  cases hodd : decide (Odd q) <;> simp [hodd] at hpar

/-- **Lemma 14**: For every constant `q : ℕ` and every `n : ℕ`,
`n ≤ 2 · max 1 (q ^ 2) · NP(q)^dt(¬(⊕_q GapOR))`. -/
theorem lemma14_neg_parityGapOr_lb (q n : ℕ) :
    (n : ℕ∞) ≤ (2 * max 1 (q * q) : ℕ) * npqDtComplexity q (negPartialQuery (parityGapOr q n)) := by
  by_cases hq : q = 0
  · subst hq
    have htop : npqDtComplexity 0 (negPartialQuery (parityGapOr 0 n)) = ⊤ := by
      refine top_le_iff.mp (le_npqDtComplexity_iff.mpr fun T hT => ?_)
      have h0 : negPartialQuery (parityGapOr 0 n) (fun p => p.1.elim0) = some true := by
        simp [negPartialQuery_eq_map, parityGapOr]
      have hbad := hT (fun p => p.1.elim0) true h0
      simp [NPqDt.eval_eq_delta] at hbad
    rw [htop, ENat.mul_top (by simp)]
    exact le_top
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
    have hpar_lb : (n : ℕ∞) ≤
        (2 * q : ℕ) * npqDtParityComplexity q (negPartialQuery (parityGapOr q n)) := by
      refine le_natCast_mul_npqDtParityComplexity (by omega) fun T hT => ?_
      exact_mod_cast lemma14_parity_lb T hT
    have hlem8 := (lemma8_npDt q (negPartialQuery (parityGapOr q n))).1
    have hmax1 : max 1 q = q := max_eq_right hq1
    have hmax2 : max 1 (q * q) = q * q := max_eq_right (Nat.mul_pos hq1 hq1)
    calc (n : ℕ∞)
        ≤ (2 * q : ℕ) * npqDtParityComplexity q (negPartialQuery (parityGapOr q n)) := hpar_lb
      _ ≤ (2 * q : ℕ) *
            ((max 1 q : ℕ) * npqDtComplexity q (negPartialQuery (parityGapOr q n))) :=
          mul_le_mul_right hlem8 _
      _ = ((2 * max 1 (q * q) : ℕ) : ℕ∞) *
            npqDtComplexity q (negPartialQuery (parityGapOr q n)) := by
          rw [hmax1, hmax2]; push_cast; ring

/-! ### Easy direction of `RP(q)` lifting -/

private noncomputable def liftRPdt {N : ℕ} (m : ℕ) (μ : RPdt (Fin N)) :
    RPcc (Fin N → Fin m) (Fin N → Fin m → Bool) :=
  μ.map (Lifting.ofDecisionTree (m := m))

private theorem validAt_liftRPdt {N : ℕ} (m : ℕ) (μ : RPdt (Fin N))
    (x : Fin N → Fin m) (y : Fin N → Fin m → Bool) (b : Bool)
    (h : RPdt.ValidAt μ (Lifting.ind x y) b) :
    RPcc.ValidAt (liftRPdt m μ) x y b := by
  cases b
  · intro p hp
    simp only [liftRPdt, PMF.mem_support_map_iff] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    simpa [Lifting.run_ofDecisionTree] using h t ht
  · change (1 / 2 : ℝ) ≤ ((liftRPdt m μ).toOuterMeasure {p | p.run x y = true}).toReal
    rw [liftRPdt, PMF.toOuterMeasure_map_apply]
    have hpre : Lifting.ofDecisionTree (m := m) ⁻¹' {p | p.run x y = true} =
        {t | t.eval (Lifting.ind x y) = true} := by
      ext t; simp [Lifting.run_ofDecisionTree]
    rw [hpre]
    exact h

private theorem depth_liftRPdt_le {N : ℕ} (m : ℕ) (μ : RPdt (Fin N)) :
    PublicCoin.depth (liftRPdt m μ) ≤ RPdt.cost μ * ((Nat.clog 2 m + 1 : ℕ) : ℕ∞) := by
  rw [PublicCoin.depth_le_iff]
  intro p hp
  simp only [liftRPdt, PMF.mem_support_map_iff] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  have hd : (t.depth : ℕ∞) ≤ RPdt.cost μ := RPdt.cost_le_iff.mp le_rfl t ht
  calc ((Lifting.ofDecisionTree (m := m) t).depth : ℕ∞)
      ≤ ((t.depth * (Nat.clog 2 m + 1) : ℕ) : ℕ∞) := by
        exact_mod_cast Lifting.depth_ofDecisionTree_le t
    _ = (t.depth : ℕ∞) * ((Nat.clog 2 m + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ RPdt.cost μ * ((Nat.clog 2 m + 1 : ℕ) : ℕ∞) := mul_le_mul_left hd _

/-- **Easy direction of `RP(q)` lifting**:
`RP(q)^cc(f ∘ g^N) ≤ RP(q)^dt(f) · (⌈log₂ m⌉ + 1)`. -/
theorem rpqCcComplexity_lift_le {N m : ℕ} (q : ℕ) (f : PartialQueryFun (Fin N)) :
    rpqCcComplexity q (liftPartial f m) ≤
      rpqDtComplexity q f * ((Nat.clog 2 m + 1 : ℕ) : ℕ∞) := by
  rw [mul_comm (rpqDtComplexity q f)]
  refine le_natCast_mul_rpqDtComplexity (by omega) fun μ hμ => ?_
  let ν : RPqCc q (Fin N → Fin m) (Fin N → Fin m → Bool) := fun i => liftRPdt m (μ i)
  have hcomp : RPqCc.Computes ν (liftPartial f m) := by
    intro x y b hf
    obtain ⟨v, hv, hvb⟩ := hμ (Lifting.ind x y) b hf
    exact ⟨v, fun i => validAt_liftRPdt m (μ i) x y (v i) (hv i), hvb⟩
  refine (rpqCcComplexity_le_of_computes hcomp).trans ?_
  rw [mul_comm, RPqCc.cost_eq_sum, RPqDt.cost_eq_sum]
  calc ∑ i : Fin q, PublicCoin.depth (ν i)
      ≤ ∑ i : Fin q, RPdt.cost (μ i) * ((Nat.clog 2 m + 1 : ℕ) : ℕ∞) :=
        Finset.sum_le_sum fun i _ => depth_liftRPdt_le m (μ i)
    _ = (∑ i : Fin q, RPdt.cost (μ i)) * ((Nat.clog 2 m + 1 : ℕ) : ℕ∞) := by
        rw [Finset.sum_mul]

end Papers.lipics_icalp_2020_92
