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

public import Papers.lipics_icalp_2020_92.Defs
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Monotone Boolean Combinations and Beigel's Mind-Change Function

Proves closure of `NP^dt`, `NP^cc`, `RP^dt`, and `RP^cc` under arbitrary monotone Boolean
combinations (via Cartesian products of DNFs/rectangles and one-sided-error amplification
followed by sequential evaluation), together with Beigel's mind-change function on Boolean
vectors.
-/

public section

namespace Papers.lipics_icalp_2020_92

open Cslib Cslib.Communication Cslib.Logic.PL Cslib.Probability
open scoped ENNReal

/-! ### Monotone Boolean functions and Beigel's mind-change function -/

/-- Coordinatewise monotonicity on Boolean vectors `Fin q → Bool`. -/
@[expose] def IsMonotoneBool {q : ℕ} (g : (Fin q → Bool) → Bool) : Prop :=
  ∀ u v : Fin q → Bool, (∀ i, u i = true → v i = true) → g u = true → g v = true

/-- Hamming weight of a Boolean vector `v : Fin q → Bool`. -/
@[expose] def hammingWeight {q : ℕ} (v : Fin q → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin q => v i = true).card

theorem hammingWeight_le {q : ℕ} (v : Fin q → Bool) : hammingWeight v ≤ q := by
  simpa [hammingWeight] using Finset.card_le_univ (Finset.univ.filter fun i : Fin q => v i = true)

theorem hammingWeight_eq_zero_iff {q : ℕ} {v : Fin q → Bool} :
    hammingWeight v = 0 ↔ v = fun _ => false := by
  simp only [hammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, Bool.not_eq_true]
  exact ⟨fun h => funext h, fun h i => by simp [h]⟩

private theorem hammingWeight_lt_of_le_ne {q : ℕ} {u v : Fin q → Bool}
    (hle : ∀ i, u i = true → v i = true) (hne : u ≠ v) :
    hammingWeight u < hammingWeight v := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hle i hi
  · intro heq
    apply hne
    funext i
    have hmem : (u i = true) ↔ (v i = true) := by
      have := Finset.ext_iff.mp heq i
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
    cases hu : u i <;> cases hv : v i <;> simp_all

/-- Strictly smaller Boolean vectors below `v` in the coordinatewise order. -/
def strictBelow {q : ℕ} (v : Fin q → Bool) : Finset (Fin q → Bool) :=
  Finset.univ.filter fun u => (∀ i, u i = true → v i = true) ∧ u ≠ v

/-- Explicit cardinality formula for `hammingWeight`. -/
theorem hammingWeight_eq_card_filter {q : ℕ} (v : Fin q → Bool) :
    hammingWeight v = (Finset.univ.filter fun i : Fin q => v i = true).card :=
  rfl

/-- Beigel's mind-change number `mc out v`: maximum number of output flips along a strictly
increasing chain from `0` to `v`. -/
def mindChange {q : ℕ} (out : (Fin q → Bool) → Bool) (v : Fin q → Bool) : ℕ :=
  (strictBelow v).attach.sup fun u =>
    have hlt : hammingWeight u.1 < hammingWeight v := by
      have hu := (Finset.mem_filter.mp u.2).2
      exact hammingWeight_lt_of_le_ne hu.1 hu.2
    mindChange out u.1 + if out u.1 ≠ out v then 1 else 0
termination_by hammingWeight v

theorem mindChange_zero {q : ℕ} (out : (Fin q → Bool) → Bool) :
    mindChange out (fun _ => false) = 0 := by
  rw [mindChange]
  have hempty : strictBelow (fun _ : Fin q => false) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨hle, hne⟩ := (Finset.mem_filter.mp hu).2
    apply hne
    funext i
    cases hui : u i
    · rfl
    · exact absurd (hle i hui) Bool.false_ne_true
  simp [hempty]

/-- `mindChange out v ≤ hammingWeight v`. -/
theorem mindChange_le_weight {q : ℕ} (out : (Fin q → Bool) → Bool) (v : Fin q → Bool) :
    mindChange out v ≤ hammingWeight v := by
  induction hw : hammingWeight v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rw [mindChange]
    refine Finset.sup_le fun u _ => ?_
    obtain ⟨hle, hne⟩ := (Finset.mem_filter.mp u.2).2
    have hlt : hammingWeight u.1 < k := hw ▸ hammingWeight_lt_of_le_ne hle hne
    have ihu := ih (hammingWeight u.1) hlt u.1 rfl
    dsimp only
    split_ifs <;> omega

/-- `mindChange out v ≤ q`. -/
theorem mindChange_le {q : ℕ} (out : (Fin q → Bool) → Bool) (v : Fin q → Bool) :
    mindChange out v ≤ q :=
  (mindChange_le_weight out v).trans (hammingWeight_le v)

/-- `mindChange out` is monotone in the coordinatewise order. -/
theorem mindChange_mono {q : ℕ} (out : (Fin q → Bool) → Bool) {u v : Fin q → Bool}
    (hle : ∀ i, u i = true → v i = true) :
    mindChange out u ≤ mindChange out v := by
  by_cases heq : u = v
  · subst heq; exact le_rfl
  · have hmem : u ∈ strictBelow v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, heq⟩
    conv_rhs => rw [mindChange]
    have hsup := Finset.le_sup (s := (strictBelow v).attach)
      (f := fun w => mindChange out w.1 + if out w.1 ≠ out v then 1 else 0)
      (Finset.mem_attach _ ⟨u, hmem⟩)
    exact le_trans (Nat.le_add_right _ _) hsup

/-- Fundamental parity invariant of Beigel's mind-change function:
`out v = xor (out 0) (decide (Odd (mindChange out v)))`. -/
theorem out_eq_xor_mindChange {q : ℕ} (out : (Fin q → Bool) → Bool) (v : Fin q → Bool) :
    out v = xor (out fun _ => false) (decide (Odd (mindChange out v))) := by
  induction hw : hammingWeight v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    by_cases hv0 : v = fun _ => false
    · subst hv0
      simp [mindChange_zero]
    · have h0mem : (fun _ : Fin q => false) ∈ strictBelow v := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Ne.symm hv0⟩
        intro i hi
        cases hi
      have hne : (strictBelow v).attach.Nonempty := ⟨⟨_, h0mem⟩, Finset.mem_attach _ _⟩
      let f : {u // u ∈ strictBelow v} → ℕ :=
        fun u => mindChange out u.1 + if out u.1 ≠ out v then 1 else 0
      obtain ⟨u, _, hmax⟩ := Finset.exists_max_image (strictBelow v).attach f hne
      have hsup : mindChange out v = f u := by
        conv_lhs => rw [mindChange]
        exact le_antisymm (Finset.sup_le fun w hw => hmax w hw)
          (Finset.le_sup (f := f) (Finset.mem_attach _ u))
      obtain ⟨hle, hune⟩ := (Finset.mem_filter.mp u.2).2
      have hlt : hammingWeight u.1 < k := hw ▸ hammingWeight_lt_of_le_ne hle hune
      have ihu := ih (hammingWeight u.1) hlt u.1 rfl
      rw [hsup]
      dsimp only [f]
      by_cases hdiff : out u.1 ≠ out v
      · simp only [hdiff, ne_eq, not_false_eq_true, ite_true, Nat.odd_add_one]
        have hnot : out v = !out u.1 := by
          cases hu : out u.1 <;> cases hv : out v <;> simp_all
        rw [hnot, ihu]
        cases out (fun _ => false) <;>
          by_cases ho : Odd (mindChange out u.1) <;> simp [ho]
      · push Not at hdiff
        simp only [hdiff, ne_eq, not_true_eq_false, ite_false, add_zero]
        exact hdiff.symm.trans ihu

/-! ### Monotone combinations for `NP^dt` and `NP^cc` -/

/-- Cartesian product of two DNFs computing their conjunction. -/
private def dnfAnd {ι : Type*} (Φ Ψ : DNF ι) : DNF ι :=
  Φ.flatMap fun t => Ψ.map fun s => t ++ s

private theorem eval_dnfAnd {ι : Type*} (Φ Ψ : DNF ι) (z : ι → Bool) :
    (dnfAnd Φ Ψ).eval z = (Φ.eval z && Ψ.eval z) := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, Bool.and_eq_true, DNF.eval_eq_true_iff,
    DNF.eval_eq_true_iff]
  simp only [dnfAnd, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨t, ht, s, hs, rfl⟩, hts⟩
    rw [Term.eval_eq_true_iff] at hts
    exact ⟨⟨t, ht, (Term.eval_eq_true_iff z t).mpr fun l hl => hts l (List.mem_append_left _ hl)⟩,
      ⟨s, hs, (Term.eval_eq_true_iff z s).mpr fun l hl => hts l (List.mem_append_right _ hl)⟩⟩
  · rintro ⟨⟨t, ht, htz⟩, ⟨s, hs, hsz⟩⟩
    refine ⟨t ++ s, ⟨t, ht, s, hs, rfl⟩, ?_⟩
    rw [Term.eval_eq_true_iff] at htz hsz ⊢
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact htz l hl
    · exact hsz l hl

private theorem dnfWidth_dnfAnd_le {ι : Type*} (Φ Ψ : DNF ι) :
    dnfWidth (dnfAnd Φ Ψ) ≤ dnfWidth Φ + dnfWidth Ψ := by
  rw [dnfWidth_le_iff]
  intro r hr
  simp only [dnfAnd, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨t, ht, s, hs, rfl⟩ := hr
  have h1 := dnfWidth_le_iff.mp le_rfl t ht
  have h2 := dnfWidth_le_iff.mp le_rfl s hs
  simp only [List.length_append]
  omega

/-- Conjunction of a list of DNF formulas. -/
private def dnfAndList {ι : Type*} : List (DNF ι) → DNF ι
  | [] => [[]]
  | Φ :: rest => dnfAnd Φ (dnfAndList rest)

private theorem eval_dnfAndList {ι : Type*} (L : List (DNF ι)) (z : ι → Bool) :
    (dnfAndList L).eval z = true ↔ ∀ Φ ∈ L, Φ.eval z = true := by
  induction L with
  | nil => simp [dnfAndList, DNF.eval, Term.eval]
  | cons Φ rest ih =>
    simp only [dnfAndList, eval_dnfAnd, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, ih]

private theorem dnfWidth_dnfAndList_le {ι : Type*} (L : List (DNF ι)) :
    dnfWidth (dnfAndList L) ≤ (L.map dnfWidth).sum := by
  induction L with
  | nil => simp [dnfAndList]
  | cons Φ rest ih =>
    simp only [dnfAndList, List.map_cons, List.sum_cons]
    exact (dnfWidth_dnfAnd_le Φ (dnfAndList rest)).trans (Nat.add_le_add_left ih _)

/-- Construct a DNF formula computing `g (T_1(z), ..., T_q(z))` for any monotone `g`. -/
noncomputable def monotoneDNF {q : ℕ} {ι : Type*} (g : (Fin q → Bool) → Bool) (T : NPqDt q ι) :
    DNF ι :=
  ((Finset.univ.filter fun w : Fin q → Bool => g w = true).toList).flatMap fun w =>
    dnfAndList (((List.finRange q).filter fun i => w i = true).map T)

/-- Evaluation of `monotoneDNF` matches `g` applied to the component DNFs. -/
theorem eval_monotoneDNF {q : ℕ} {ι : Type*} {g : (Fin q → Bool) → Bool} (hg : IsMonotoneBool g)
    (T : NPqDt q ι) (z : ι → Bool) :
    (monotoneDNF g T).eval z = g (fun i => (T i).eval z) := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff]
  simp only [monotoneDNF, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨t, ⟨w, hgw, ht⟩, htz⟩
    have hand : (dnfAndList (((List.finRange q).filter fun i => w i = true).map T)).eval z = true :=
      (DNF.eval_eq_true_iff z _).mpr ⟨t, ht, htz⟩
    rw [eval_dnfAndList] at hand
    refine hg w (fun i => (T i).eval z) ?_ hgw
    intro i hwi
    exact hand (T i) (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hwi]⟩,
      rfl⟩)
  · intro hgz
    set w : Fin q → Bool := fun i => (T i).eval z
    have hand :
        (dnfAndList (((List.finRange q).filter fun i => w i = true).map T)).eval z = true := by
      rw [eval_dnfAndList]
      intro Φ hΦ
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hΦ
      exact of_decide_eq_true (List.mem_filter.mp hi).2
    obtain ⟨t, ht, htz⟩ := (DNF.eval_eq_true_iff z _).mp hand
    exact ⟨t, ⟨w, hgz, ht⟩, htz⟩

/-- Width of `monotoneDNF g T` is bounded by `NPqDt.cost T`. -/
theorem dnfWidth_monotoneDNF_le {q : ℕ} {ι : Type*} (g : (Fin q → Bool) → Bool) (T : NPqDt q ι) :
    dnfWidth (monotoneDNF g T) ≤ NPqDt.cost T := by
  rw [dnfWidth_le_iff]
  intro t ht
  simp only [monotoneDNF, List.mem_flatMap] at ht
  obtain ⟨w, _, htw⟩ := ht
  have h1 := dnfWidth_le_iff.mp (dnfWidth_dnfAndList_le
    (((List.finRange q).filter fun i => w i = true).map T)) t htw
  refine h1.trans ?_
  rw [List.map_map]
  have hsub : ((List.finRange q).filter fun i => w i = true).toFinset ⊆ Finset.univ :=
    Finset.subset_univ _
  have hnodup : ((List.finRange q).filter fun i => w i = true).Nodup :=
    (List.nodup_finRange q).filter _
  have hsum : (((List.finRange q).filter fun i => w i = true).map (dnfWidth ∘ T)).sum =
      ∑ i ∈ ((List.finRange q).filter fun i => w i = true).toFinset, dnfWidth (T i) := by
    rw [List.sum_toFinset _ hnodup]
    rfl
  rw [hsum]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- Pairwise intersection of two rectangle lists (`NP^cc` conjunction). -/
private def npCcAnd {X Y : Type*} (R S : NPcc X Y) : NPcc X Y :=
  R.flatMap fun r => S.map fun s => (r.1 ∩ s.1, r.2 ∩ s.2)

private theorem accepts_npCcAnd {X Y : Type*} (R S : NPcc X Y) (x : X) (y : Y) :
    NPcc.Accepts (npCcAnd R S) x y ↔ NPcc.Accepts R x y ∧ NPcc.Accepts S x y := by
  simp only [NPcc.accepts_iff, npCcAnd, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨r, hr, s, hs, rfl⟩, hx, hy⟩
    exact ⟨⟨r, hr, hx.1, hy.1⟩, ⟨s, hs, hx.2, hy.2⟩⟩
  · rintro ⟨⟨r, hr, hxr, hyr⟩, ⟨s, hs, hxs, hys⟩⟩
    exact ⟨(r.1 ∩ s.1, r.2 ∩ s.2), ⟨r, hr, s, hs, rfl⟩, ⟨hxr, hxs⟩, ⟨hyr, hys⟩⟩

private theorem length_npCcAnd {X Y : Type*} (R S : NPcc X Y) :
    (npCcAnd R S).length = R.length * S.length := by
  induction R with
  | nil => simp [npCcAnd]
  | cons r R ih =>
    simp only [npCcAnd, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons] at ih ⊢
    rw [ih]
    ring

/-- Intersection of a list of `NP^cc` rectangle protocols. -/
private def npCcAndList {X Y : Type*} : List (NPcc X Y) → NPcc X Y
  | [] => [(Set.univ, Set.univ)]
  | R :: rest => npCcAnd R (npCcAndList rest)

private theorem accepts_npCcAndList {X Y : Type*} (L : List (NPcc X Y)) (x : X) (y : Y) :
    NPcc.Accepts (npCcAndList L) x y ↔ ∀ R ∈ L, NPcc.Accepts R x y := by
  induction L with
  | nil =>
    simp only [npCcAndList, NPcc.accepts_iff, List.mem_singleton, exists_eq_left, Set.mem_univ,
      and_self, List.not_mem_nil, false_implies, implies_true]
  | cons R rest ih =>
    simp only [npCcAndList, accepts_npCcAnd, List.mem_cons, forall_eq_or_imp, ih]

private theorem length_npCcAndList {X Y : Type*} (L : List (NPcc X Y)) :
    (npCcAndList L).length = (L.map List.length).prod := by
  induction L with
  | nil => simp [npCcAndList]
  | cons R rest ih =>
    simp only [npCcAndList, length_npCcAnd, List.map_cons, List.prod_cons, ih]

/-- Construct an `NP^cc` protocol computing `g (P_1(x,y), ..., P_q(x,y))` for monotone `g`. -/
noncomputable def monotoneNPcc {q : ℕ} {X Y : Type*} (g : (Fin q → Bool) → Bool)
    (P : NPqCc q X Y) : NPcc X Y :=
  ((Finset.univ.filter fun w : Fin q → Bool => g w = true).toList).flatMap fun w =>
    npCcAndList (((List.finRange q).filter fun i => w i = true).map P)

/-- Evaluation of `monotoneNPcc` matches `g` applied to the component `NP^cc` protocols. -/
theorem eval_monotoneNPcc {q : ℕ} {X Y : Type*} {g : (Fin q → Bool) → Bool} (hg : IsMonotoneBool g)
    (P : NPqCc q X Y) (x : X) (y : Y) :
    NPcc.eval (monotoneNPcc g P) x y = g (fun i => NPcc.eval (P i) x y) := by
  rw [Bool.eq_iff_iff, NPcc.eval_eq_true_iff]
  simp only [NPcc.accepts_iff, monotoneNPcc, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, ⟨w, hgw, hr⟩, hxr, hyr⟩
    have hand : NPcc.Accepts (npCcAndList (((List.finRange q).filter fun i => w i = true).map P))
        x y := ⟨r, hr, hxr, hyr⟩
    rw [accepts_npCcAndList] at hand
    refine hg w (fun i => NPcc.eval (P i) x y) ?_ hgw
    intro i hwi
    rw [NPcc.eval_eq_true_iff]
    exact hand (P i) (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hwi]⟩,
      rfl⟩)
  · intro hgz
    set w : Fin q → Bool := fun i => NPcc.eval (P i) x y
    have hand : NPcc.Accepts (npCcAndList (((List.finRange q).filter fun i => w i = true).map P))
        x y := by
      rw [accepts_npCcAndList]
      intro R hR
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hR
      exact (NPcc.eval_eq_true_iff (P i) x y).mp (of_decide_eq_true (List.mem_filter.mp hi).2)
    obtain ⟨r, hr, hxr, hyr⟩ := hand
    exact ⟨r, ⟨w, hgz, hr⟩, hxr, hyr⟩

/-- Cost of `monotoneNPcc g P` is at most `(q + 2) * NPqCc.cost P` whenever `g 0 = false`. -/
theorem cost_monotoneNPcc_le {q : ℕ} {X Y : Type*} {g : (Fin q → Bool) → Bool}
    (hg0 : g (fun _ => false) = false) (P : NPqCc q X Y) :
    NPcc.cost (monotoneNPcc g P) ≤ (q + 2) * NPqCc.cost P := by
  by_cases hcost0 : NPqCc.cost P = 0
  · have hall0 : ∀ i : Fin q, (P i).length = 0 := by
      intro i
      have hi : NPcc.cost (P i) = 0 := by
        have hle : NPcc.cost (P i) ≤ ∑ j : Fin q, NPcc.cost (P j) :=
          Finset.single_le_sum (f := fun j : Fin q => NPcc.cost (P j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        change ∑ j : Fin q, NPcc.cost (P j) = 0 at hcost0
        omega
      have hlen := NPcc.length_add_one_le_two_pow_cost (P i)
      rw [hi, pow_zero] at hlen
      omega
    have hempty : (monotoneNPcc g P).length = 0 := by
      simp only [monotoneNPcc, List.length_flatMap]
      rw [List.sum_eq_zero_iff]
      intro m hm
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
      have hgw : g w = true := (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).2
      have hwne : ∃ i : Fin q, w i = true := by
        by_contra h
        push Not at h
        have hw0 : w = fun _ => false := funext fun i => Bool.eq_false_iff.mpr (h i)
        rw [hw0, hg0] at hgw
        exact Bool.false_ne_true hgw
      obtain ⟨i, hwi⟩ := hwne
      rw [length_npCcAndList, List.prod_eq_zero_iff]
      refine List.mem_map.mpr ⟨P i, List.mem_map.mpr ⟨i, ?_, rfl⟩, hall0 i⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hwi]⟩
    simp [NPcc.cost_eq_clog, hempty]
  · have hpos : 1 ≤ NPqCc.cost P := Nat.pos_of_ne_zero hcost0
    have hprod_le : ∀ w : Fin q → Bool,
        (npCcAndList (((List.finRange q).filter fun i => w i = true).map P)).length ≤
          2 ^ NPqCc.cost P := by
      intro w
      rw [length_npCcAndList, List.map_map]
      have hnodup : ((List.finRange q).filter fun i => w i = true).Nodup :=
        (List.nodup_finRange q).filter _
      have hprod_eq : (((List.finRange q).filter fun i => w i = true).map (List.length ∘ P)).prod =
          ∏ i ∈ ((List.finRange q).filter fun i => w i = true).toFinset, (P i).length := by
        rw [List.prod_toFinset _ hnodup]
        rfl
      rw [hprod_eq]
      calc ∏ i ∈ ((List.finRange q).filter fun i => w i = true).toFinset, (P i).length
          ≤ ∏ i ∈ ((List.finRange q).filter fun i => w i = true).toFinset, ((P i).length + 1) :=
            Finset.prod_le_prod fun i _ => Nat.le_succ _
        _ ≤ ∏ i : Fin q, ((P i).length + 1) :=
            Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
              fun i _ _ => Nat.succ_pos _
        _ ≤ ∏ i : Fin q, 2 ^ NPcc.cost (P i) :=
            Finset.prod_le_prod fun i _ => NPcc.length_add_one_le_two_pow_cost (P i)
        _ = 2 ^ NPqCc.cost P := by
            change ∏ i : Fin q, 2 ^ NPcc.cost (P i) = 2 ^ ∑ i : Fin q, NPcc.cost (P i)
            rw [Finset.prod_pow_eq_pow_sum]
    have hlen : (monotoneNPcc g P).length ≤ 2 ^ q * 2 ^ NPqCc.cost P := by
      simp only [monotoneNPcc, List.length_flatMap]
      calc ((Finset.univ.filter fun w : Fin q → Bool => g w = true).toList.map fun w =>
              (npCcAndList (((List.finRange q).filter fun i => w i = true).map P)).length).sum
          ≤ ((Finset.univ.filter fun w : Fin q → Bool => g w = true).toList.map fun _ =>
              2 ^ NPqCc.cost P).sum :=
            List.sum_le_sum fun w _ => hprod_le w
        _ = (Finset.univ.filter fun w : Fin q → Bool => g w = true).card * 2 ^ NPqCc.cost P := by
            simp
        _ ≤ Fintype.card (Fin q → Bool) * 2 ^ NPqCc.cost P :=
            Nat.mul_le_mul_right _ (Finset.card_le_univ _)
        _ = 2 ^ q * 2 ^ NPqCc.cost P := by simp
    rw [NPcc.cost_le_iff]
    have h1 : (monotoneNPcc g P).length + 1 ≤ 2 ^ (q + NPqCc.cost P + 1) := by
      have hpow :
          2 ^ (q + NPqCc.cost P + 1) =
            2 ^ q * 2 ^ NPqCc.cost P + 2 ^ q * 2 ^ NPqCc.cost P := by
        rw [pow_succ, pow_add]; ring
      have hge1 : 1 ≤ 2 ^ q * 2 ^ NPqCc.cost P := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have hexp : q + NPqCc.cost P + 1 ≤ (q + 2) * NPqCc.cost P := by
      have : (q + 2) * NPqCc.cost P = q * NPqCc.cost P + 2 * NPqCc.cost P := by ring
      have hq : q ≤ q * NPqCc.cost P := Nat.le_mul_of_pos_right q hpos
      omega
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) hexp)

/-! ### Monotone combinations for `RP^cc` and `RP^dt` via one-sided amplification -/

private theorem two_mul_le_two_pow_max_one (q : ℕ) : 2 * q ≤ 2 ^ max 1 q := by
  induction q with
  | zero => simp
  | succ q ih =>
    cases q with
    | zero => simp
    | succ q =>
      have h1 : max 1 (q + 2) = (max 1 (q + 1)) + 1 := by omega
      have h2 : 2 ≤ 2 ^ max 1 (q + 1) := by
        have : 1 ≤ max 1 (q + 1) := le_max_left _ _
        exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) this)
      rw [h1, pow_succ]
      omega

/-- Amplify an `RP^cc` protocol by taking the OR of `r` independent runs. -/
noncomputable def amplifyRPcc {X Y : Type*} : ℕ → RPcc X Y → RPcc X Y
  | 0, _ => PMF.pure (.output false)
  | r + 1, μ =>
    μ.bind fun p₁ => (amplifyRPcc r μ).map fun p₂ =>
      p₁.bind fun b => if b then .output true else p₂

private theorem depth_amplifyRPcc_le {X Y : Type*} (r : ℕ) (μ : RPcc X Y) :
    PublicCoin.depth (amplifyRPcc r μ) ≤ r * PublicCoin.depth μ := by
  induction r with
  | zero => simp [amplifyRPcc]
  | succ r ih =>
    rw [PublicCoin.depth_le_iff]
    intro p hp
    simp only [amplifyRPcc, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := hp
    have hd1 : (p₁.depth : ℕ∞) ≤ PublicCoin.depth μ := PublicCoin.depth_le_depth hp₁
    have hd2 : (p₂.depth : ℕ∞) ≤ PublicCoin.depth (amplifyRPcc r μ) := PublicCoin.depth_le_depth hp₂
    have hbind : (p₁.bind fun b => if b then .output true else p₂).depth ≤ p₁.depth + p₂.depth :=
      Protocol.depth_bind_le fun b => by cases b <;> simp
    calc ((p₁.bind fun b => if b then .output true else p₂).depth : ℕ∞)
        ≤ (p₁.depth : ℕ∞) + (p₂.depth : ℕ∞) := by exact_mod_cast hbind
      _ ≤ PublicCoin.depth μ + (r : ℕ∞) * PublicCoin.depth μ := add_le_add hd1 (hd2.trans ih)
      _ = ((r + 1 : ℕ) : ℕ∞) * PublicCoin.depth μ := by push_cast; ring

private theorem amplifyRPcc_false {X Y : Type*} (r : ℕ) {μ : RPcc X Y} {x : X} {y : Y}
    (h : RPcc.ValidAt μ x y false) :
    ∀ p ∈ (amplifyRPcc r μ).support, p.run x y = false := by
  induction r with
  | zero =>
    intro p hp
    simp only [amplifyRPcc, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp; rfl
  | succ r ih =>
    intro p hp
    simp only [amplifyRPcc, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := hp
    simp only [Protocol.run_bind, h p₁ hp₁, Bool.false_eq_true, ↓reduceIte]
    exact ih p₂ hp₂

private theorem amplifyRPcc_fail_prob_le {X Y : Type*} (r : ℕ) {μ : RPcc X Y} {x : X} {y : Y}
    (h : RPcc.ValidAt μ x y true) :
    (amplifyRPcc r μ).toOuterMeasure {p | p.run x y = false} ≤ (2⁻¹ : ℝ≥0∞) ^ r := by
  have h1 : μ.toOuterMeasure {p | p.run x y = false} ≤ (2⁻¹ : ℝ≥0∞) := by
    have hcompl : ({p : Protocol X Y Bool | p.run x y = true})ᶜ =
        {p : Protocol X Y Bool | p.run x y = false} := by
      ext p; simp
    have hadd := PMF.toOuterMeasure_toReal_add_compl μ {p | p.run x y = true}
    rw [hcompl] at hadd
    have hreal : (μ.toOuterMeasure {p | p.run x y = false}).toReal ≤ (1 / 2 : ℝ) := by
      linarith [show (1 / 2 : ℝ) ≤ (μ.toOuterMeasure {p | p.run x y = true}).toReal from h]
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [h2]
    exact (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by norm_num)).mpr hreal
  induction r with
  | zero =>
    simp [amplifyRPcc]
  | succ r ih =>
    rw [pow_succ']
    refine PMF.toOuterMeasure_bind_le_mul_ennreal μ _ {p | p.run x y = false} _ h1 ?_ ?_
    · intro p₁ _ hp₁
      change p₁.run x y = false at hp₁
      have hpre : (fun p₂ : Protocol X Y Bool =>
            p₁.bind fun b => if b then .output true else p₂) ⁻¹' {p | p.run x y = false} =
          {p₂ | p₂.run x y = false} := by
        ext p₂
        simp [Protocol.run_bind, hp₁]
      rw [PMF.toOuterMeasure_map_apply, hpre]
      exact ih
    · intro p₁ _ hp₁
      have htrue : p₁.run x y = true := Bool.eq_true_of_not_eq_false hp₁
      have hpre : (fun p₂ : Protocol X Y Bool =>
            p₁.bind fun b => if b then .output true else p₂) ⁻¹' {p | p.run x y = false} = ∅ := by
        ext p₂
        simp [Protocol.run_bind, htrue]
      rw [PMF.toOuterMeasure_map_apply, hpre]
      simp

/-- Sample `q` independent protocols from `μ 0, ..., μ (q - 1)` and run them sequentially. -/
private noncomputable def seqRPcc {X Y : Type*} :
    {q : ℕ} → (Fin q → RPcc X Y) → PMF (Protocol X Y (Fin q → Bool))
  | 0, _ => PMF.pure (.output Fin.elim0)
  | _ + 1, μ =>
    (μ 0).bind fun p₀ => (seqRPcc (Fin.tail μ)).map fun rest =>
      p₀.bind fun b => rest.map fun v => Fin.cons b v

private theorem depth_seqRPcc_le {q : ℕ} {X Y : Type*} (μ : Fin q → RPcc X Y) :
    PublicCoin.depth (seqRPcc μ) ≤ ∑ i : Fin q, PublicCoin.depth (μ i) := by
  induction q with
  | zero => simp [seqRPcc]
  | succ q ih =>
    rw [PublicCoin.depth_le_iff]
    intro p hp
    simp only [seqRPcc, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    obtain ⟨p₀, hp₀, rest, hrest, rfl⟩ := hp
    have hd0 : (p₀.depth : ℕ∞) ≤ PublicCoin.depth (μ 0) := PublicCoin.depth_le_depth hp₀
    have hdr : (rest.depth : ℕ∞) ≤ PublicCoin.depth (seqRPcc (Fin.tail μ)) :=
      PublicCoin.depth_le_depth hrest
    have hbind :
        (p₀.bind fun b => rest.map fun (v : Fin q → Bool) =>
          Fin.cons (α := fun _ => Bool) b v).depth ≤ p₀.depth + rest.depth :=
      Protocol.depth_bind_le fun _ => by simp
    rw [Fin.sum_univ_succ]
    calc ((p₀.bind fun b => rest.map fun (v : Fin q → Bool) =>
            Fin.cons (α := fun _ => Bool) b v).depth : ℕ∞)
        ≤ (p₀.depth : ℕ∞) + (rest.depth : ℕ∞) := by exact_mod_cast hbind
      _ ≤ PublicCoin.depth (μ 0) + ∑ i : Fin q, PublicCoin.depth (μ i.succ) :=
          add_le_add hd0 (hdr.trans (ih (Fin.tail μ)))

private theorem seqRPcc_le_of_false {q : ℕ} {X Y : Type*} (μ : Fin q → RPcc X Y)
    {x : X} {y : Y} {v : Fin q → Bool}
    (hfalse : ∀ i, v i = false → ∀ p ∈ (μ i).support, p.run x y = false) :
    ∀ p ∈ (seqRPcc μ).support, ∀ i, p.run x y i = true → v i = true := by
  induction q with
  | zero => intro _ _ i; exact i.elim0
  | succ q ih =>
    intro p hp
    simp only [seqRPcc, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    obtain ⟨p₀, hp₀, rest, hrest, rfl⟩ := hp
    intro i hi
    cases i using Fin.cases with
    | zero =>
      simp only [Protocol.run_bind, Protocol.run_map, Fin.cons_zero] at hi
      by_contra h
      have h0 : v 0 = false := Bool.eq_false_iff.mpr h
      exact Bool.false_ne_true ((hfalse 0 h0 p₀ hp₀).symm.trans hi)
    | succ j =>
      simp only [Protocol.run_bind, Protocol.run_map, Fin.cons_succ] at hi
      exact ih (Fin.tail μ) (fun j hj => hfalse j.succ hj) rest hrest j hi

private theorem seqRPcc_err_le {q : ℕ} {X Y : Type*} (μ : Fin q → RPcc X Y)
    {x : X} {y : Y} (v : Fin q → Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hfalse : ∀ i, v i = false → ∀ p ∈ (μ i).support, p.run x y = false)
    (htrue : ∀ i, v i = true → ((μ i).toOuterMeasure {p | p.run x y = false}).toReal ≤ ε) :
    ((seqRPcc μ).toOuterMeasure {p | p.run x y ≠ v}).toReal ≤ (q : ℝ) * ε := by
  induction q with
  | zero =>
    have hempty : {p : Protocol X Y (Fin 0 → Bool) | p.run x y ≠ v} ∩ (seqRPcc μ).support = ∅ := by
      ext p
      simp only [seqRPcc, PMF.support_pure, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hne rfl
      exact hne (funext fun i => i.elim0)
    have hzero : (seqRPcc μ).toOuterMeasure {p | p.run x y ≠ v} = 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
      intro p
      by_cases hp : p ∈ (seqRPcc μ).support
      · have hnot : p ∉ {p : Protocol X Y (Fin 0 → Bool) | p.run x y ≠ v} := fun h => by
          have : p ∈ ({p : Protocol X Y (Fin 0 → Bool) | p.run x y ≠ v} ∩ (seqRPcc μ).support) :=
            ⟨h, hp⟩
          rw [hempty] at this
          exact this
        simp [Set.indicator, hnot]
      · simp [Set.indicator, ((seqRPcc μ).apply_eq_zero_iff p).mpr hp]
    simp [hzero]
  | succ q ih =>
    have hrest_le : ((seqRPcc (Fin.tail μ)).toOuterMeasure {r | r.run x y ≠ Fin.tail v}).toReal ≤
        (q : ℝ) * ε :=
      ih (Fin.tail μ) (Fin.tail v) (fun j hj => hfalse j.succ hj) (fun j hj => htrue j.succ hj)
    have hstep := PMF.toOuterMeasure_bind_failure_toReal_le (μ 0)
      (fun p₀ => (seqRPcc (Fin.tail μ)).map fun rest =>
        p₀.bind fun b => rest.map fun w => Fin.cons b w)
      {p₀ | p₀.run x y = v 0} {p | p.run x y ≠ v} (mul_nonneg (Nat.cast_nonneg q) hε) ?_
    · have hfirst : ((μ 0).toOuterMeasure {p₀ | p₀.run x y = v 0}ᶜ).toReal ≤ ε := by
        cases hv0 : v 0
        · have hzero : (μ 0).toOuterMeasure {p₀ | p₀.run x y = false}ᶜ = 0 := by
            rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
            intro p₀
            by_cases hp₀ : p₀ ∈ (μ 0).support
            · simp [Set.indicator, hfalse 0 hv0 p₀ hp₀]
            · simp [Set.indicator, ((μ 0).apply_eq_zero_iff p₀).mpr hp₀]
          simpa [hzero] using hε
        · have hcompl : ({p₀ : Protocol X Y Bool | p₀.run x y = true})ᶜ =
              {p₀ : Protocol X Y Bool | p₀.run x y = false} := by ext p₀; simp
          rw [hcompl]
          exact htrue 0 hv0
      have hcast : ((q + 1 : ℕ) : ℝ) * ε = ε + (q : ℝ) * ε := by push_cast; ring
      rw [hcast]
      exact hstep.trans (add_le_add hfirst le_rfl)
    · intro p₀ _ hp₀
      have hpre : (fun rest : Protocol X Y (Fin q → Bool) =>
            p₀.bind fun b => rest.map fun w => Fin.cons b w) ⁻¹' {p | p.run x y ≠ v} ⊆
          {r | r.run x y ≠ Fin.tail v} := by
        intro r hr hreq
        apply hr
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [Protocol.run_bind, Protocol.run_map] using hp₀
        · simpa [Protocol.run_bind, Protocol.run_map, Fin.tail] using congrFun hreq j
      rw [PMF.toOuterMeasure_map_apply]
      exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hpre)).trans hrest_le

/-- Monotone Boolean combination of `q` `RP^cc` protocols. -/
noncomputable def monotoneRPcc {q : ℕ} {X Y : Type*} (g : (Fin q → Bool) → Bool)
    (P : RPqCc q X Y) : RPcc X Y :=
  (seqRPcc (fun i => amplifyRPcc (max 1 q) (P i))).map (Protocol.map g)

theorem depth_monotoneRPcc_le {q : ℕ} {X Y : Type*} (g : (Fin q → Bool) → Bool) (P : RPqCc q X Y) :
    PublicCoin.depth (monotoneRPcc g P) ≤ (max 1 q : ℕ) * RPqCc.cost P := by
  rw [PublicCoin.depth_le_iff]
  intro p hp
  simp only [monotoneRPcc, PMF.mem_support_map_iff] at hp
  obtain ⟨s, hs, rfl⟩ := hp
  simp only [Protocol.depth_map]
  calc (s.depth : ℕ∞)
      ≤ PublicCoin.depth (seqRPcc fun i => amplifyRPcc (max 1 q) (P i)) :=
        PublicCoin.depth_le_depth hs
    _ ≤ ∑ i : Fin q, PublicCoin.depth (amplifyRPcc (max 1 q) (P i)) :=
        depth_seqRPcc_le _
    _ ≤ ∑ i : Fin q, ((max 1 q : ℕ) : ℕ∞) * PublicCoin.depth (P i) :=
        Finset.sum_le_sum fun i _ => depth_amplifyRPcc_le (max 1 q) (P i)
    _ = ((max 1 q : ℕ) : ℕ∞) * RPqCc.cost P := by
        rw [← Finset.mul_sum]; rfl

theorem validAt_monotoneRPcc {q : ℕ} {X Y : Type*} {g : (Fin q → Bool) → Bool}
    (hg : IsMonotoneBool g) (P : RPqCc q X Y) {x : X} {y : Y} {v : Fin q → Bool}
    (hv : ∀ i, RPcc.ValidAt (P i) x y (v i)) :
    RPcc.ValidAt (monotoneRPcc g P) x y (g v) := by
  set μ' : Fin q → RPcc X Y := fun i => amplifyRPcc (max 1 q) (P i)
  have hfalse : ∀ i, v i = false → ∀ p ∈ (μ' i).support, p.run x y = false :=
    fun i hi => amplifyRPcc_false (max 1 q) (hi ▸ hv i)
  cases hgv : g v
  · intro p hp
    simp only [monotoneRPcc, PMF.mem_support_map_iff] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    simp only [Protocol.run_map]
    by_contra hne
    have hgt : g (s.run x y) = true := Bool.eq_true_of_not_eq_false hne
    have hle := seqRPcc_le_of_false μ' hfalse s hs
    exact Bool.false_ne_true.symm ((hg (s.run x y) v hle hgt).symm.trans hgv)
  · have htrue : ∀ i, v i = true →
        ((μ' i).toOuterMeasure {p | p.run x y = false}).toReal ≤ (2⁻¹ : ℝ) ^ max 1 q := by
      intro i hi
      have h1 := amplifyRPcc_fail_prob_le (max 1 q) (hi ▸ hv i)
      have h2 := ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp)) h1
      simpa [ENNReal.toReal_pow] using h2
    have herr := seqRPcc_err_le μ' v (by positivity) hfalse htrue
    have hq_le : (q : ℝ) * (2⁻¹ : ℝ) ^ max 1 q ≤ 1 / 2 := by
      have hnat : 2 * q ≤ 2 ^ max 1 q := two_mul_le_two_pow_max_one q
      have hreal : (2 : ℝ) * q ≤ 2 ^ max 1 q := by exact_mod_cast hnat
      have hpos : (0 : ℝ) < 2 ^ max 1 q := by positivity
      rw [inv_pow, mul_inv_le_iff₀ hpos]
      linarith
    have hsub : (Protocol.map g) ⁻¹' {p | p.run x y = false} ⊆ {s | s.run x y ≠ v} := by
      intro s hs heq
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Protocol.run_map, heq, hgv] at hs
      exact Bool.false_ne_true.symm hs
    have hfail : ((monotoneRPcc g P).toOuterMeasure {p | p.run x y = false}).toReal ≤ 1 / 2 := by
      rw [monotoneRPcc, PMF.toOuterMeasure_map_apply]
      exact ((ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub)).trans herr).trans hq_le
    have hcompl : ({p : Protocol X Y Bool | p.run x y = true})ᶜ =
        {p : Protocol X Y Bool | p.run x y = false} := by ext p; simp
    have hadd := PMF.toOuterMeasure_toReal_add_compl (monotoneRPcc g P) {p | p.run x y = true}
    rw [hcompl] at hadd
    change (1 / 2 : ℝ) ≤ ((monotoneRPcc g P).toOuterMeasure {p | p.run x y = true}).toReal
    linarith

/-- Amplify an `RP^dt` decision tree by taking the OR of `r` independent runs. -/
noncomputable def amplifyRPdt {ι : Type*} : ℕ → RPdt ι → RPdt ι
  | 0, _ => PMF.pure (.leaf false)
  | r + 1, μ =>
    μ.bind fun t₁ => (amplifyRPdt r μ).map fun t₂ =>
      t₁.bind fun b => if b then .leaf true else t₂

private theorem cost_amplifyRPdt_le {ι : Type*} (r : ℕ) (μ : RPdt ι) :
    RPdt.cost (amplifyRPdt r μ) ≤ r * RPdt.cost μ := by
  induction r with
  | zero => simp [amplifyRPdt, RPdt.cost_eq_maxCost]
  | succ r ih =>
    rw [RPdt.cost_le_iff]
    intro t ht
    simp only [amplifyRPdt, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ht
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
    have hd1 : (t₁.depth : ℕ∞) ≤ RPdt.cost μ := PMF.le_maxCost ht₁
    have hd2 : (t₂.depth : ℕ∞) ≤ RPdt.cost (amplifyRPdt r μ) := PMF.le_maxCost ht₂
    have hbind : (t₁.bind fun b => if b then .leaf true else t₂).depth ≤ t₁.depth + t₂.depth :=
      DecisionTree.depth_bind_le _ _ fun b => by cases b <;> simp
    calc ((t₁.bind fun b => if b then .leaf true else t₂).depth : ℕ∞)
        ≤ (t₁.depth : ℕ∞) + (t₂.depth : ℕ∞) := by exact_mod_cast hbind
      _ ≤ RPdt.cost μ + (r : ℕ∞) * RPdt.cost μ := add_le_add hd1 (hd2.trans ih)
      _ = ((r + 1 : ℕ) : ℕ∞) * RPdt.cost μ := by push_cast; ring

private theorem amplifyRPdt_false {ι : Type*} (r : ℕ) {μ : RPdt ι} {z : ι → Bool}
    (h : RPdt.ValidAt μ z false) :
    ∀ t ∈ (amplifyRPdt r μ).support, t.eval z = false := by
  induction r with
  | zero =>
    intro t ht
    simp only [amplifyRPdt, PMF.support_pure, Set.mem_singleton_iff] at ht
    subst ht; rfl
  | succ r ih =>
    intro t ht
    simp only [amplifyRPdt, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ht
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
    simp only [DecisionTree.eval_bind, h t₁ ht₁, Bool.false_eq_true, ↓reduceIte]
    exact ih t₂ ht₂

private theorem amplifyRPdt_fail_prob_le {ι : Type*} (r : ℕ) {μ : RPdt ι} {z : ι → Bool}
    (h : RPdt.ValidAt μ z true) :
    (amplifyRPdt r μ).toOuterMeasure {t | t.eval z = false} ≤ (2⁻¹ : ℝ≥0∞) ^ r := by
  have h1 : μ.toOuterMeasure {t | t.eval z = false} ≤ (2⁻¹ : ℝ≥0∞) := by
    have hcompl : ({t : DecisionTree ι Bool | t.eval z = true})ᶜ =
        {t : DecisionTree ι Bool | t.eval z = false} := by ext t; simp
    have hadd := PMF.toOuterMeasure_toReal_add_compl μ {t | t.eval z = true}
    rw [hcompl] at hadd
    have hreal : (μ.toOuterMeasure {t | t.eval z = false}).toReal ≤ (1 / 2 : ℝ) := by
      linarith [show (1 / 2 : ℝ) ≤ (μ.toOuterMeasure {t | t.eval z = true}).toReal from h]
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [h2]
    exact (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by norm_num)).mpr hreal
  induction r with
  | zero =>
    simp [amplifyRPdt]
  | succ r ih =>
    rw [pow_succ']
    refine PMF.toOuterMeasure_bind_le_mul_ennreal μ _ {t | t.eval z = false} _ h1 ?_ ?_
    · intro t₁ _ ht₁
      change t₁.eval z = false at ht₁
      have hpre : (fun t₂ : DecisionTree ι Bool =>
            t₁.bind fun b => if b then .leaf true else t₂) ⁻¹' {t | t.eval z = false} =
          {t₂ | t₂.eval z = false} := by
        ext t₂
        simp [DecisionTree.eval_bind, ht₁]
      rw [PMF.toOuterMeasure_map_apply, hpre]
      exact ih
    · intro t₁ _ ht₁
      have htrue : t₁.eval z = true := Bool.eq_true_of_not_eq_false ht₁
      have hpre : (fun t₂ : DecisionTree ι Bool =>
            t₁.bind fun b => if b then .leaf true else t₂) ⁻¹' {t | t.eval z = false} = ∅ := by
        ext t₂
        simp [DecisionTree.eval_bind, htrue]
      rw [PMF.toOuterMeasure_map_apply, hpre]
      simp

/-- Sample `q` independent decision trees from `μ 0, ..., μ (q - 1)` and run them sequentially. -/
private noncomputable def seqRPdt {ι : Type*} :
    {q : ℕ} → (Fin q → RPdt ι) → PMF (DecisionTree ι (Fin q → Bool))
  | 0, _ => PMF.pure (.leaf Fin.elim0)
  | _ + 1, μ =>
    (μ 0).bind fun t₀ => (seqRPdt (Fin.tail μ)).map fun rest =>
      t₀.bind fun b => rest.map fun v => Fin.cons b v

private theorem cost_seqRPdt_le {q : ℕ} {ι : Type*} (μ : Fin q → RPdt ι) :
    PMF.maxCost DecisionTree.depth (seqRPdt μ) ≤ ∑ i : Fin q, RPdt.cost (μ i) := by
  induction q with
  | zero => simp [seqRPdt]
  | succ q ih =>
    rw [PMF.maxCost_le_iff]
    intro t ht
    simp only [seqRPdt, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ht
    obtain ⟨t₀, ht₀, rest, hrest, rfl⟩ := ht
    have hd0 : (t₀.depth : ℕ∞) ≤ RPdt.cost (μ 0) := PMF.le_maxCost ht₀
    have hdr : (rest.depth : ℕ∞) ≤ PMF.maxCost DecisionTree.depth (seqRPdt (Fin.tail μ)) :=
      PMF.le_maxCost hrest
    have hbind :
        (t₀.bind fun b => rest.map fun (v : Fin q → Bool) =>
          Fin.cons (α := fun _ => Bool) b v).depth ≤ t₀.depth + rest.depth :=
      DecisionTree.depth_bind_le _ _ fun _ => by simp
    rw [Fin.sum_univ_succ]
    calc ((t₀.bind fun b => rest.map fun (v : Fin q → Bool) =>
            Fin.cons (α := fun _ => Bool) b v).depth : ℕ∞)
        ≤ (t₀.depth : ℕ∞) + (rest.depth : ℕ∞) := by exact_mod_cast hbind
      _ ≤ RPdt.cost (μ 0) + ∑ i : Fin q, RPdt.cost (μ i.succ) :=
          add_le_add hd0 (hdr.trans (ih (Fin.tail μ)))

private theorem seqRPdt_le_of_false {q : ℕ} {ι : Type*} (μ : Fin q → RPdt ι)
    {z : ι → Bool} {v : Fin q → Bool}
    (hfalse : ∀ i, v i = false → ∀ t ∈ (μ i).support, t.eval z = false) :
    ∀ t ∈ (seqRPdt μ).support, ∀ i, t.eval z i = true → v i = true := by
  induction q with
  | zero => intro _ _ i; exact i.elim0
  | succ q ih =>
    intro t ht
    simp only [seqRPdt, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ht
    obtain ⟨t₀, ht₀, rest, hrest, rfl⟩ := ht
    intro i hi
    cases i using Fin.cases with
    | zero =>
      simp only [DecisionTree.eval_bind, DecisionTree.eval_map, Fin.cons_zero] at hi
      by_contra h
      have h0 : v 0 = false := Bool.eq_false_iff.mpr h
      exact Bool.false_ne_true ((hfalse 0 h0 t₀ ht₀).symm.trans hi)
    | succ j =>
      simp only [DecisionTree.eval_bind, DecisionTree.eval_map, Fin.cons_succ] at hi
      exact ih (Fin.tail μ) (fun j hj => hfalse j.succ hj) rest hrest j hi

private theorem seqRPdt_err_le {q : ℕ} {ι : Type*} (μ : Fin q → RPdt ι)
    {z : ι → Bool} (v : Fin q → Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hfalse : ∀ i, v i = false → ∀ t ∈ (μ i).support, t.eval z = false)
    (htrue : ∀ i, v i = true → ((μ i).toOuterMeasure {t | t.eval z = false}).toReal ≤ ε) :
    ((seqRPdt μ).toOuterMeasure {t | t.eval z ≠ v}).toReal ≤ (q : ℝ) * ε := by
  induction q with
  | zero =>
    have hzero : (seqRPdt μ).toOuterMeasure {t | t.eval z ≠ v} = 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
      intro t
      by_cases ht : t ∈ (seqRPdt μ).support
      · simp only [seqRPdt, PMF.support_pure, Set.mem_singleton_iff] at ht
        subst ht
        have heq : (DecisionTree.leaf (Fin.elim0 : Fin 0 → Bool)).eval z = v :=
          funext fun i => i.elim0
        simp [Set.indicator, heq]
      · simp [Set.indicator, ((seqRPdt μ).apply_eq_zero_iff t).mpr ht]
    simp [hzero]
  | succ q ih =>
    have hrest_le : ((seqRPdt (Fin.tail μ)).toOuterMeasure {r | r.eval z ≠ Fin.tail v}).toReal ≤
        (q : ℝ) * ε :=
      ih (Fin.tail μ) (Fin.tail v) (fun j hj => hfalse j.succ hj) (fun j hj => htrue j.succ hj)
    have hstep := PMF.toOuterMeasure_bind_failure_toReal_le (μ 0)
      (fun t₀ => (seqRPdt (Fin.tail μ)).map fun rest =>
        t₀.bind fun b => rest.map fun w => Fin.cons b w)
      {t₀ | t₀.eval z = v 0} {t | t.eval z ≠ v} (mul_nonneg (Nat.cast_nonneg q) hε) ?_
    · have hfirst : ((μ 0).toOuterMeasure {t₀ | t₀.eval z = v 0}ᶜ).toReal ≤ ε := by
        cases hv0 : v 0
        · have hzero : (μ 0).toOuterMeasure {t₀ | t₀.eval z = false}ᶜ = 0 := by
            rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
            intro t₀
            by_cases ht₀ : t₀ ∈ (μ 0).support
            · simp [Set.indicator, hfalse 0 hv0 t₀ ht₀]
            · simp [Set.indicator, ((μ 0).apply_eq_zero_iff t₀).mpr ht₀]
          simpa [hzero] using hε
        · have hcompl : ({t₀ : DecisionTree ι Bool | t₀.eval z = true})ᶜ =
              {t₀ : DecisionTree ι Bool | t₀.eval z = false} := by ext t₀; simp
          rw [hcompl]
          exact htrue 0 hv0
      have hcast : ((q + 1 : ℕ) : ℝ) * ε = ε + (q : ℝ) * ε := by push_cast; ring
      rw [hcast]
      exact hstep.trans (add_le_add hfirst le_rfl)
    · intro t₀ _ ht₀
      have hpre : (fun rest : DecisionTree ι (Fin q → Bool) =>
            t₀.bind fun b => rest.map fun w => Fin.cons b w) ⁻¹' {t | t.eval z ≠ v} ⊆
          {r | r.eval z ≠ Fin.tail v} := by
        intro r hr hreq
        apply hr
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [DecisionTree.eval_bind, DecisionTree.eval_map] using ht₀
        · simpa [DecisionTree.eval_bind, DecisionTree.eval_map, Fin.tail] using congrFun hreq j
      rw [PMF.toOuterMeasure_map_apply]
      exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hpre)).trans hrest_le

/-- Monotone Boolean combination of `q` `RP^dt` decision trees. -/
noncomputable def monotoneRPdt {q : ℕ} {ι : Type*} (g : (Fin q → Bool) → Bool)
    (T : RPqDt q ι) : RPdt ι :=
  (seqRPdt (fun i => amplifyRPdt (max 1 q) (T i))).map (DecisionTree.map g)

theorem cost_monotoneRPdt_le {q : ℕ} {ι : Type*} (g : (Fin q → Bool) → Bool) (T : RPqDt q ι) :
    RPdt.cost (monotoneRPdt g T) ≤ (max 1 q : ℕ) * RPqDt.cost T := by
  rw [RPdt.cost_le_iff]
  intro t ht
  simp only [monotoneRPdt, PMF.mem_support_map_iff] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  simp only [DecisionTree.depth_map]
  calc (s.depth : ℕ∞)
      ≤ PMF.maxCost DecisionTree.depth (seqRPdt fun i => amplifyRPdt (max 1 q) (T i)) :=
        PMF.le_maxCost hs
    _ ≤ ∑ i : Fin q, RPdt.cost (amplifyRPdt (max 1 q) (T i)) := cost_seqRPdt_le _
    _ ≤ ∑ i : Fin q, ((max 1 q : ℕ) : ℕ∞) * RPdt.cost (T i) :=
        Finset.sum_le_sum fun i _ => cost_amplifyRPdt_le (max 1 q) (T i)
    _ = ((max 1 q : ℕ) : ℕ∞) * RPqDt.cost T := by
        rw [← Finset.mul_sum]; rfl

theorem validAt_monotoneRPdt {q : ℕ} {ι : Type*} {g : (Fin q → Bool) → Bool}
    (hg : IsMonotoneBool g) (T : RPqDt q ι) {z : ι → Bool} {v : Fin q → Bool}
    (hv : ∀ i, RPdt.ValidAt (T i) z (v i)) :
    RPdt.ValidAt (monotoneRPdt g T) z (g v) := by
  set μ' : Fin q → RPdt ι := fun i => amplifyRPdt (max 1 q) (T i)
  have hfalse : ∀ i, v i = false → ∀ t ∈ (μ' i).support, t.eval z = false :=
    fun i hi => amplifyRPdt_false (max 1 q) (hi ▸ hv i)
  cases hgv : g v
  · intro t ht
    simp only [monotoneRPdt, PMF.mem_support_map_iff] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    simp only [DecisionTree.eval_map]
    by_contra hne
    have hgt : g (s.eval z) = true := Bool.eq_true_of_not_eq_false hne
    have hle := seqRPdt_le_of_false μ' hfalse s hs
    exact Bool.false_ne_true.symm ((hg (s.eval z) v hle hgt).symm.trans hgv)
  · have htrue : ∀ i, v i = true →
        ((μ' i).toOuterMeasure {t | t.eval z = false}).toReal ≤ (2⁻¹ : ℝ) ^ max 1 q := by
      intro i hi
      have h1 := amplifyRPdt_fail_prob_le (max 1 q) (hi ▸ hv i)
      have h2 := ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp)) h1
      simpa [ENNReal.toReal_pow] using h2
    have herr := seqRPdt_err_le μ' v (by positivity) hfalse htrue
    have hq_le : (q : ℝ) * (2⁻¹ : ℝ) ^ max 1 q ≤ 1 / 2 := by
      have hnat : 2 * q ≤ 2 ^ max 1 q := two_mul_le_two_pow_max_one q
      have hreal : (2 : ℝ) * q ≤ 2 ^ max 1 q := by exact_mod_cast hnat
      have hpos : (0 : ℝ) < 2 ^ max 1 q := by positivity
      rw [inv_pow, mul_inv_le_iff₀ hpos]
      linarith
    have hsub : (DecisionTree.map g) ⁻¹' {t | t.eval z = false} ⊆ {s | s.eval z ≠ v} := by
      intro s hs heq
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, DecisionTree.eval_map, heq, hgv] at hs
      exact Bool.false_ne_true.symm hs
    have hfail : ((monotoneRPdt g T).toOuterMeasure {t | t.eval z = false}).toReal ≤ 1 / 2 := by
      rw [monotoneRPdt, PMF.toOuterMeasure_map_apply]
      exact ((ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub)).trans herr).trans hq_le
    have hcompl : ({t : DecisionTree ι Bool | t.eval z = true})ᶜ =
        {t : DecisionTree ι Bool | t.eval z = false} := by ext t; simp
    have hadd := PMF.toOuterMeasure_toReal_add_compl (monotoneRPdt g T) {t | t.eval z = true}
    rw [hcompl] at hadd
    change (1 / 2 : ℝ) ≤ ((monotoneRPdt g T).toOuterMeasure {t | t.eval z = true}).toReal
    linarith


end Papers.lipics_icalp_2020_92
