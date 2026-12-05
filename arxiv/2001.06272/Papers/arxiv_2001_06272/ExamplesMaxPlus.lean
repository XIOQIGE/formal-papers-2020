module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agnishom Chattopadhyay, Filip Mazowiecki,
   Anca Muscholl, Cristian Riveros, "Pumping lemmas for weighted automata", arXiv:2001.06272,
   https://arxiv.org/abs/2001.06272. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2001_06272.ExampleUtils
public import Papers.arxiv_2001_06272.Decomposition
public import Papers.arxiv_2001_06272.NatSemiring
public import Papers.arxiv_2001_06272.MaxPlus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Examples `g₂` and `g₃` over `ℕ_{max,+}` and Linear-Slope Helpers

Formalizes Examples `g₂` and `g₃` (`ex:max-a_to_b`) of Section 6 of arXiv:2001.06272, together with
shared linear-slope helpers reused for `g₄`–`g₆`.

## Main definitions

* `g₂`, `W₂Max`: `max(|w|_a, |w|_b)`.
* `g₃`, `W₃Max`: `max_{0 ≤ i ≤ |w|} (|w[0..i)|_a + |w[i..|w|)|_b)` (`ex:max-a_to_b`).

## Main results

* `hasLinearSlope_of_sup'_affine`, `hasLinearSlope_sum`, `eventually_linear_max_two`.
* `g₂_isFinitelyAmbiguousMaxPlus`, `g₂_not_isUnambiguousMaxPlus`.
* `g₃_isPolynomiallyAmbiguousMaxPlus`, `g₃_not_isFinitelyAmbiguousMaxPlus`.
-/

public section

namespace Papers.arxiv_2001_06272

section SlopeHelpers

/-- If `f(w(T, i)) = max_{x ∈ s} (c x * i + d x)` for all `i ≥ 1`, then `HasLinearSlope` holds
with slope `max_{x ∈ s} c x`. -/
theorem hasLinearSlope_of_sup'_affine {α ι : Type*} {n : ℕ}
    (f : List α → ℕ) {r : PumpingRep α n} (ref : PumpingRefinement r) (T : Finset (Fin n))
    (s : Finset ι) (hs : s.Nonempty) (c d : ι → ℕ)
    (hval : ∀ i ≥ 1, f (ref.pumpWord T i) = s.sup' hs (fun x ↦ c x * i + d x)) :
    HasLinearSlope f ref T (s.sup' hs c) := by
  classical
  let C : ℕ := s.sup' hs c
  let D : ℕ := s.sup' hs d
  let smax : Finset ι := s.filter (fun x ↦ c x = C)
  obtain ⟨x₀, hx₀s, hx₀eq⟩ := Finset.exists_mem_eq_sup' hs c
  have hsmax : smax.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀s, hx₀eq.symm⟩⟩
  have hformula : ∀ i ≥ max (D + 1) 1,
      f (ref.pumpWord T i) = C * i + smax.sup' hsmax d := by
    intro i hi
    rw [hval i (le_trans (le_max_right _ _) hi)]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun x hx ↦ ?_
      by_cases hcx : c x = C
      · have hxm : x ∈ smax := Finset.mem_filter.mpr ⟨hx, hcx⟩
        rw [hcx]
        exact Nat.add_le_add_left (Finset.le_sup' d hxm) (C * i)
      · have hleC : c x ≤ C := Finset.le_sup' c hx
        have hltC : c x + 1 ≤ C := by omega
        have hleD : d x ≤ D := Finset.le_sup' d hx
        have hiD : D + 1 ≤ i := le_trans (le_max_left _ _) hi
        nlinarith
    · obtain ⟨x₁, hx₁m, hx₁eq⟩ := Finset.exists_mem_eq_sup' hsmax d
      have hx₁s : x₁ ∈ s := (Finset.mem_filter.mp hx₁m).1
      have hcx₁ : c x₁ = C := (Finset.mem_filter.mp hx₁m).2
      rw [hx₁eq, ← hcx₁]
      exact Finset.le_sup' (fun x ↦ c x * i + d x) hx₁s
  rw [hasLinearSlope_iff]
  refine ⟨max (D + 1) 1, fun i hi ↦ ?_⟩
  rw [hformula (i + 1) (by omega), hformula i hi]
  ring

/-- If a sum `∑ j ∈ s, F j i` has each summand eventually growing linearly by `K j`, then the sum
eventually grows linearly by `∑ j ∈ s, K j`. -/
theorem hasLinearSlope_sum {α ι : Type*} {n : ℕ}
    (f : List α → ℕ) {r : PumpingRep α n} (ref : PumpingRefinement r) (T : Finset (Fin n))
    (s : Finset ι) (F : ι → ℕ → ℕ) (K : ι → ℕ)
    (hval : ∀ i ≥ 1, f (ref.pumpWord T i) = ∑ j ∈ s, F j i)
    (hlin : ∀ j ∈ s, ∃ i₀ : ℕ, ∀ i ≥ i₀, F j (i + 1) = K j + F j i) :
    HasLinearSlope f ref T (∑ j ∈ s, K j) := by
  classical
  choose i₀ hi₀ using hlin
  let M : ℕ := max (s.sup (fun j ↦ if h : j ∈ s then i₀ j h else 0)) 1
  rw [hasLinearSlope_iff]
  refine ⟨M, fun i hi ↦ ?_⟩
  rw [hval (i + 1) (by omega), hval i (le_trans (le_max_right _ _) hi), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i₀ j hj ≤ i := by
    have hle : (if h : j ∈ s then i₀ j h else 0) ≤
        s.sup (fun j ↦ if h : j ∈ s then i₀ j h else 0) :=
      Finset.le_sup (f := fun j ↦ if h : j ∈ s then i₀ j h else 0) hj
    simp only [hj, ↓reduceDIte] at hle
    exact le_trans hle (le_trans (le_max_left _ _) hi)
  exact hi₀ j hj i hij

/-- Two-term affine maximum eventually grows linearly by `max c₁ c₂`. -/
theorem eventually_linear_max_two (c₁ d₁ c₂ d₂ : ℕ) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀,
      max (c₁ * (i + 1) + d₁) (c₂ * (i + 1) + d₂) =
        max c₁ c₂ + max (c₁ * i + d₁) (c₂ * i + d₂) := by
  refine ⟨d₁ + d₂ + 1, fun i hi ↦ ?_⟩
  rcases lt_trichotomy c₁ c₂ with hlt | heq | hgt
  · have h1 : c₁ * i + d₁ ≤ c₂ * i + d₂ := by nlinarith
    have h2 : c₁ * (i + 1) + d₁ ≤ c₂ * (i + 1) + d₂ := by nlinarith
    rw [max_eq_right h1, max_eq_right h2, max_eq_right (le_of_lt hlt)]
    ring
  · subst heq
    rw [max_self]
    have hmul : c₁ * (i + 1) = c₁ + c₁ * i := by ring
    rw [hmul]
    omega
  · have h1 : c₂ * i + d₂ ≤ c₁ * i + d₁ := by nlinarith
    have h2 : c₂ * (i + 1) + d₂ ≤ c₁ * (i + 1) + d₁ := by nlinarith
    rw [max_eq_left h1, max_eq_left h2, max_eq_left (le_of_lt hgt)]
    ring

/-- The neutral element `1` in `ℕ_{max,+}` equals `MaxPlusNat.ofNatVal 0`. -/
theorem maxPlusNat_ofNatVal_zero : MaxPlusNat.ofNatVal 0 = 1 := by
  apply MaxPlusNat.untrop_injective
  simp

/-- Product of `MaxPlusNat.ofNatVal` over a list corresponds to natural-number summation. -/
theorem untrop_list_prod_maxPlus_nat (l : List ℕ) :
    (l.map MaxPlusNat.ofNatVal).prod.untrop = (l.sum : WithBot ℕ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, MaxPlusNat.untrop_mul, MaxPlusNat.untrop_ofNatVal,
      ih, List.sum_cons]
    norm_cast

end SlopeHelpers

section ExampleG2

/-- `g₂(w) = max(|w|_a, |w|_b)` over `{a, b}*`. -/
def g₂ (w : List TwoLetter) : ℕ := max (w.count .a) (w.count .b)

theorem g₂_eq_max_count (w : List TwoLetter) :
    g₂ w = max (w.count .a) (w.count .b) := by rfl

/-- 2-state finitely-ambiguous WA `W₂Max` over `ℕ_{max,+}` computing `g₂`. -/
def W₂Max : WeightedAutomaton (Fin 2) TwoLetter MaxPlusNat where
  init _ := 1
  final _ := 1
  trans c p q :=
    if p = q then
      if (c = .a ∧ p = 0) ∨ (c = .b ∧ p = 1) then MaxPlusNat.ofNatVal 1 else 1
    else 0

theorem W₂Max_eval (w : List TwoLetter) : (W₂Max.eval w).untrop = (g₂ w : WithBot ℕ) := by
  have hmat : ∀ u : List TwoLetter,
      W₂Max.wordMatrix u 0 0 = MaxPlusNat.ofNatVal (u.count .a) ∧
      W₂Max.wordMatrix u 1 1 = MaxPlusNat.ofNatVal (u.count .b) ∧
      W₂Max.wordMatrix u 0 1 = 0 ∧
      W₂Max.wordMatrix u 1 0 = 0 := by
    intro u
    induction u with
    | nil =>
      simp [WeightedAutomaton.wordMatrix_nil, maxPlusNat_ofNatVal_zero]
    | cons c u ih =>
      obtain ⟨h00, h11, h01, h10⟩ := ih
      cases c with
      | a =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
            h00, h10]
          simp only [W₂Max, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, add_zero,
            List.count_cons_self, and_self, true_or]
          apply MaxPlusNat.untrop_injective
          simp only [MaxPlusNat.untrop_mul, MaxPlusNat.untrop_ofNatVal]
          norm_cast; omega
        · simp only [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
            h01, h11]
          simp [W₂Max]
        · simp only [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
            h01, h11]
          simp [W₂Max]
        · simp only [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
            h00, h10]
          simp [W₂Max]
      | b =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
            h00, h10]
          simp [W₂Max]
        · simp only [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
            h01, h11]
          simp only [W₂Max, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_add,
            List.count_cons_self, and_self, or_true]
          apply MaxPlusNat.untrop_injective
          simp only [MaxPlusNat.untrop_mul, MaxPlusNat.untrop_ofNatVal]
          norm_cast; omega
        · simp only [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
            h01, h11]
          simp [W₂Max]
        · simp only [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two,
            h00, h10]
          simp [W₂Max]
  obtain ⟨h00, h11, h01, h10⟩ := hmat w
  rw [WeightedAutomaton.eval_eq_dotProduct]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h11, h01, h10]
  simp only [W₂Max, one_mul, mul_one, add_zero, zero_add, MaxPlusNat.untrop_add,
    MaxPlusNat.untrop_ofNatVal, g₂]
  rcases le_total (w.count .a) (w.count .b) with h | h
  · rw [max_eq_right h]
    exact max_eq_right (Nat.cast_le.mpr h)
  · rw [max_eq_left h]
    exact max_eq_left (Nat.cast_le.mpr h)

/-- `g₂` is finite-ambiguously recognisable over `ℕ_{max,+}`. -/
theorem g₂_isFinitelyAmbiguousMaxPlus :
    IsFinitelyAmbiguousMaxPlus (fun w ↦ (g₂ w : WithBot ℕ)) := by
  classical
  rw [isFinitelyAmbiguousMaxPlus_iff]
  refine ⟨2, W₂Max, ?_, fun w ↦ (W₂Max_eval w).symm⟩
  rw [WeightedAutomaton.isFinitelyAmbiguous_iff]
  refine ⟨2, fun w ↦ ?_⟩
  have hconst : ∀ π ∈ W₂Max.acceptingRuns w, ∀ t : Fin (w.length + 1), π t = π 0 := by
    intro π hπ
    have hpath := ((WeightedAutomaton.isAcceptingRun_iff W₂Max w π).mp
      ((WeightedAutomaton.mem_acceptingRuns W₂Max w π).mp hπ)).2.1
    have hstep := (WeightedAutomaton.isPath_iff W₂Max w π).mp hpath
    intro t
    obtain ⟨k, hk⟩ := t
    induction k with
    | zero => rfl
    | succ k ih =>
      have hs := hstep ⟨k, by omega⟩
      have heq : π (⟨k, by omega⟩ : Fin w.length).castSucc =
          π (⟨k, by omega⟩ : Fin w.length).succ := by
        by_contra hne
        exact hs (by simp only [W₂Max, hne, ↓reduceIte])
      exact heq.symm.trans (ih (by omega))
  have hinj : Set.InjOn (fun π : Fin (w.length + 1) → Fin 2 ↦ π 0)
      (W₂Max.acceptingRuns w : Set _) := by
    intro π₁ h₁ π₂ h₂ heq
    dsimp only at heq
    funext t
    rw [hconst π₁ (Finset.mem_coe.mp h₁) t, hconst π₂ (Finset.mem_coe.mp h₂) t, heq]
  have hle := Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa using hle

/-- `g₂` is not unambiguously recognisable over `ℕ_{max,+}` (via Theorem 3.1). -/
theorem g₂_not_isUnambiguousMaxPlus :
    ¬ IsUnambiguousMaxPlus (fun w ↦ (g₂ w : WithBot ℕ)) := by
  intro hf
  have hnat : IsRecognisableNatInf (fun w ↦ (g₂ w : ENat)) := by
    simpa [withBotToENat_coe] using unambiguous_maxPlus_isRecognisableNatInf hf
  obtain ⟨N, hNpos, hpump⟩ := pumping_natInf hnat
  let u := List.replicate ((N + 1) * (N + 1)) TwoLetter.a
  let v := List.replicate N TwoLetter.b
  obtain ⟨u', v', w', href, hcases⟩ := hpump u v [] (by simp [v])
  obtain ⟨hv'ne, p, s, hu', hw', hpvs⟩ := (isRefinement_iff u v [] u' v' w').mp href
  obtain ⟨a, b, d, hbpos, habd, hp, hv', hs⟩ := refine_replicate hpvs hv'ne
  have hval : ∀ i : ℕ, (g₂ (u' ++ wordPow v' i ++ w') : ENat) =
      ((max ((N + 1) * (N + 1)) (a + i * b + d) : ℕ) : ENat) := by
    intro i
    rw [← hu', ← hw', hp, hv', hs, List.append_nil, wordPow_replicate]
    have hab_eq : (TwoLetter.a == TwoLetter.b) = false := rfl
    have hba_eq : (TwoLetter.b == TwoLetter.a) = false := rfl
    simp [g₂, u, List.count_replicate, hab_eq, hba_eq]
  rcases hcases with hconst | hstrict
  · have hbig := hconst ((N + 1) * (N + 1)) (by nlinarith)
    rw [hval ((N + 1) * (N + 1)), hval ((N + 1) * (N + 1) + 1)] at hbig
    norm_cast at hbig
    have hge1 : (N + 1) * (N + 1) ≤ a + (N + 1) * (N + 1) * b + d := by nlinarith
    have hge2 : (N + 1) * (N + 1) ≤ a + ((N + 1) * (N + 1) + 1) * b + d := by nlinarith
    rw [max_eq_right hge1, max_eq_right hge2] at hbig
    nlinarith
  · have hN := hstrict N le_rfl
    rw [hval N, hval (N + 1)] at hN
    norm_cast at hN
    have hle1 : a + N * b + d ≤ (N + 1) * (N + 1) := by nlinarith
    have hle2 : a + (N + 1) * b + d ≤ (N + 1) * (N + 1) := by nlinarith
    rw [max_eq_left hle1, max_eq_left hle2] at hN
    exact lt_irrefl _ hN

end ExampleG2

section ExampleG3

/-- **Example 6.2 (`ex:max-a_to_b`)**: `g₃(w) = max_{0 ≤ i ≤ |w|} (|w[0..i)|_a + |w[i..|w|)|_b)`. -/
def g₃ (w : List TwoLetter) : ℕ :=
  (Finset.range (w.length + 1)).sup' (by simp) fun i ↦
    (w.take i).count .a + (w.drop i).count .b

private theorem count_a_le_g₃ (w : List TwoLetter) : w.count .a ≤ g₃ w := by
  have hmem : w.length ∈ Finset.range (w.length + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hle : (w.take w.length).count .a + (w.drop w.length).count .b ≤ g₃ w :=
    Finset.le_sup' (f := fun i ↦ (w.take i).count .a + (w.drop i).count .b) hmem
  simpa using hle

private theorem g₃_concat_a (w : List TwoLetter) :
    g₃ (w ++ [.a]) = max (w.count .a + 1) (g₃ w) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    rw [Finset.mem_range, List.length_append, List.length_singleton] at hi
    by_cases hile : i ≤ w.length
    · rw [List.take_append_of_le_length hile, List.drop_append_of_le_length hile]
      have hcnt : (w.drop i ++ [TwoLetter.a]).count TwoLetter.b = (w.drop i).count TwoLetter.b := by
        simp
      rw [hcnt]
      exact le_trans
        (Finset.le_sup' (f := fun j ↦ (w.take j).count TwoLetter.a + (w.drop j).count TwoLetter.b)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hile)))
        (le_max_right _ _)
    · have hieq : i = w.length + 1 := by omega
      subst hieq
      rw [List.take_of_length_le (by simp), List.drop_of_length_le (by simp)]
      simp
  · apply max_le
    · have himem : w.length + 1 ∈ Finset.range ((w ++ [TwoLetter.a]).length + 1) := by simp
      have hle : ((w ++ [TwoLetter.a]).take (w.length + 1)).count TwoLetter.a +
          ((w ++ [TwoLetter.a]).drop (w.length + 1)).count TwoLetter.b ≤
          g₃ (w ++ [TwoLetter.a]) :=
        Finset.le_sup'
          (f := fun j ↦ ((w ++ [TwoLetter.a]).take j).count TwoLetter.a +
            ((w ++ [TwoLetter.a]).drop j).count TwoLetter.b) himem
      rw [List.take_of_length_le (by simp), List.drop_of_length_le (by simp)] at hle
      simpa using hle
    · refine Finset.sup'_le _ _ fun i hi ↦ ?_
      have hile : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have himem : i ∈ Finset.range ((w ++ [TwoLetter.a]).length + 1) := by
        rw [Finset.mem_range, List.length_append, List.length_singleton]; omega
      have hle : ((w ++ [TwoLetter.a]).take i).count TwoLetter.a +
          ((w ++ [TwoLetter.a]).drop i).count TwoLetter.b ≤ g₃ (w ++ [TwoLetter.a]) :=
        Finset.le_sup'
          (f := fun j ↦ ((w ++ [TwoLetter.a]).take j).count TwoLetter.a +
            ((w ++ [TwoLetter.a]).drop j).count TwoLetter.b) himem
      rw [List.take_append_of_le_length hile, List.drop_append_of_le_length hile] at hle
      simpa using hle

private theorem g₃_concat_b (w : List TwoLetter) : g₃ (w ++ [.b]) = g₃ w + 1 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    rw [Finset.mem_range, List.length_append, List.length_singleton] at hi
    by_cases hile : i ≤ w.length
    · rw [List.take_append_of_le_length hile, List.drop_append_of_le_length hile]
      have hcnt : (w.drop i ++ [TwoLetter.b]).count TwoLetter.b =
          (w.drop i).count TwoLetter.b + 1 := by simp
      have hle : (w.take i).count TwoLetter.a + (w.drop i).count TwoLetter.b ≤ g₃ w :=
        Finset.le_sup' (f := fun j ↦ (w.take j).count TwoLetter.a + (w.drop j).count TwoLetter.b)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hile))
      rw [hcnt]; omega
    · have hieq : i = w.length + 1 := by omega
      subst hieq
      rw [List.take_of_length_le (by simp), List.drop_of_length_le (by simp)]
      have := count_a_le_g₃ w
      simp; omega
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup'
      (s := Finset.range (w.length + 1)) (by simp)
      (fun i ↦ (w.take i).count TwoLetter.a + (w.drop i).count TwoLetter.b)
    have hile : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have himem : i ∈ Finset.range ((w ++ [TwoLetter.b]).length + 1) := by
      rw [Finset.mem_range, List.length_append, List.length_singleton]; omega
    have hle : ((w ++ [TwoLetter.b]).take i).count TwoLetter.a +
        ((w ++ [TwoLetter.b]).drop i).count TwoLetter.b ≤ g₃ (w ++ [TwoLetter.b]) :=
      Finset.le_sup'
        (f := fun j ↦ ((w ++ [TwoLetter.b]).take j).count TwoLetter.a +
          ((w ++ [TwoLetter.b]).drop j).count TwoLetter.b) himem
    rw [List.take_append_of_le_length hile, List.drop_append_of_le_length hile] at hle
    have hcnt : (w.drop i ++ [TwoLetter.b]).count TwoLetter.b =
        (w.drop i).count TwoLetter.b + 1 := by simp
    have heq' : g₃ w = (w.take i).count TwoLetter.a + (w.drop i).count TwoLetter.b := heq
    rw [hcnt] at hle
    omega

/-- 2-state polynomially-ambiguous WA `W₃Max` over `ℕ_{max,+}` computing `g₃`. -/
def W₃Max : WeightedAutomaton (Fin 2) TwoLetter MaxPlusNat where
  init _ := 1
  final _ := 1
  trans c p q :=
    match c with
    | .a =>
      if p = 0 ∧ (q = 0 ∨ q = 1) then MaxPlusNat.ofNatVal 1
      else if p = 1 ∧ q = 1 then 1
      else 0
    | .b =>
      if p = 0 ∧ q = 0 then 1
      else if (p = 0 ∨ p = 1) ∧ q = 1 then MaxPlusNat.ofNatVal 1
      else 0

theorem W₃Max_eval (w : List TwoLetter) : (W₃Max.eval w).untrop = (g₃ w : WithBot ℕ) := by
  have hvec : ∀ u : List TwoLetter,
      Matrix.vecMul W₃Max.init (W₃Max.wordMatrix u) 0 = MaxPlusNat.ofNatVal (u.count .a) ∧
      Matrix.vecMul W₃Max.init (W₃Max.wordMatrix u) 1 = MaxPlusNat.ofNatVal (g₃ u) := by
    intro u
    induction u using List.reverseRecOn with
    | nil => simp [W₃Max, g₃, maxPlusNat_ofNatVal_zero]
    | append_singleton u c ih =>
      obtain ⟨h0, h1⟩ := ih
      rw [WeightedAutomaton.wordMatrix_append, WeightedAutomaton.wordMatrix_singleton,
        ← Matrix.vecMul_vecMul]
      have hstep : ∀ (d : TwoLetter) (q : Fin 2),
          Matrix.vecMul (Matrix.vecMul W₃Max.init (W₃Max.wordMatrix u)) (W₃Max.trans d) q =
            Matrix.vecMul W₃Max.init (W₃Max.wordMatrix u) 0 * W₃Max.trans d 0 q +
            Matrix.vecMul W₃Max.init (W₃Max.wordMatrix u) 1 * W₃Max.trans d 1 q := by
        intro d q; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      cases c with
      | a =>
        refine ⟨?_, ?_⟩
        · rw [hstep, h0, h1]
          simp only [W₃Max, Fin.isValue, Fin.reduceEq, true_or, and_self, false_and, and_false,
            ↓reduceIte, mul_zero, add_zero]
          apply MaxPlusNat.untrop_injective
          simp only [MaxPlusNat.untrop_mul, MaxPlusNat.untrop_ofNatVal, List.count_append,
            List.count_singleton, beq_self_eq_true, ↓reduceIte]
          norm_cast
        · rw [hstep, h0, h1, g₃_concat_a]
          simp only [W₃Max, Fin.isValue, Fin.reduceEq, or_true, and_self, false_and, ↓reduceIte,
            mul_one]
          apply MaxPlusNat.untrop_injective
          simp only [MaxPlusNat.untrop_add, MaxPlusNat.untrop_mul, MaxPlusNat.untrop_ofNatVal]
          rw [← Nat.cast_add]
          rcases le_total (u.count .a + 1) (g₃ u) with h | h
          · rw [max_eq_right h]
            exact max_eq_right (Nat.cast_le.mpr h)
          · rw [max_eq_left h]
            exact max_eq_left (Nat.cast_le.mpr h)
      | b =>
        refine ⟨?_, ?_⟩
        · rw [hstep, h0, h1]
          simp [W₃Max]
        · rw [hstep, h0, h1, g₃_concat_b]
          simp only [W₃Max, Fin.isValue, Fin.reduceEq, and_false, true_or, or_true,
            and_self, ↓reduceIte]
          apply MaxPlusNat.untrop_injective
          simp only [MaxPlusNat.untrop_add, MaxPlusNat.untrop_mul, MaxPlusNat.untrop_ofNatVal]
          rw [← Nat.cast_add, ← Nat.cast_add]
          have hle : u.count .a + 1 ≤ g₃ u + 1 := Nat.add_le_add_right (count_a_le_g₃ u) 1
          exact max_eq_right (Nat.cast_le.mpr hle)
  rw [WeightedAutomaton.eval_eq_dotProduct, Matrix.dotProduct_mulVec]
  have hdot : dotProduct (Matrix.vecMul W₃Max.init (W₃Max.wordMatrix w)) W₃Max.final =
      Matrix.vecMul W₃Max.init (W₃Max.wordMatrix w) 0 * W₃Max.final 0 +
      Matrix.vecMul W₃Max.init (W₃Max.wordMatrix w) 1 * W₃Max.final 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  rw [hdot, (hvec w).1, (hvec w).2]
  simp only [W₃Max, mul_one, MaxPlusNat.untrop_add, MaxPlusNat.untrop_ofNatVal]
  exact max_eq_right (Nat.cast_le.mpr (count_a_le_g₃ w))

/-- **Example 6.2 (`ex:max-a_to_b`)**: `g₃` is polynomially-ambiguously recognisable over
`ℕ_{max,+}`. -/
theorem g₃_isPolynomiallyAmbiguousMaxPlus :
    IsPolynomiallyAmbiguousMaxPlus (fun w ↦ (g₃ w : WithBot ℕ)) := by
  rw [isPolynomiallyAmbiguousMaxPlus_iff]
  refine ⟨2, W₃Max, ?_, fun w ↦ (W₃Max_eval w).symm⟩
  refine isPolynomiallyAmbiguous_of_monotone W₃Max fun c p q hne ↦ ?_
  fin_cases p <;> fin_cases q <;> cases c <;> simp [W₃Max] at hne ⊢

private theorem g₃_replicate_a (w : List TwoLetter) (k : ℕ) :
    g₃ (w ++ List.replicate k .a) = max (w.count .a + k) (g₃ w) := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.append_nil, add_zero]
    exact (max_eq_right (count_a_le_g₃ w)).symm
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, g₃_concat_a, ih]
    have hcnt :
        (w ++ List.replicate k TwoLetter.a).count TwoLetter.a = w.count TwoLetter.a + k := by
      simp
    rw [hcnt]
    omega

private theorem g₃_replicate_b (w : List TwoLetter) (k : ℕ) :
    g₃ (w ++ List.replicate k .b) = g₃ w + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', ← List.append_assoc, g₃_concat_b, ih]; omega

theorem g₃_replicate_b_append_a (B A : ℕ) :
    g₃ (List.replicate B .b ++ List.replicate A .a) = max B A := by
  rw [g₃_replicate_a,
    show List.replicate B TwoLetter.b = [] ++ List.replicate B TwoLetter.b from rfl,
    g₃_replicate_b]
  have hcnt : ([] ++ List.replicate B TwoLetter.b).count TwoLetter.a = 0 := by
    simp [List.count_replicate]
  rw [hcnt]
  simp [g₃, max_comm]

/-- Concatenation of blocks `a^{A j} b^{B j}` for `j : Fin M`. -/
private def abBlocks {M : ℕ} (A B : Fin M → ℕ) : List TwoLetter :=
  ((List.finRange M).map fun j ↦ List.replicate (A j) .a ++ List.replicate (B j) .b).flatten

private theorem abBlocks_succ {M : ℕ} (A B : Fin (M + 1) → ℕ) :
    abBlocks A B = abBlocks (fun j : Fin M ↦ A j.castSucc) (fun j : Fin M ↦ B j.castSucc) ++
      List.replicate (A (Fin.last M)) .a ++ List.replicate (B (Fin.last M)) .b := by
  simp [abBlocks, List.finRange_succ_last, List.append_assoc, Function.comp_def]

private theorem count_abBlocks_a {M : ℕ} (A B : Fin M → ℕ) :
    (abBlocks A B).count .a = ∑ j : Fin M, A j := by
  induction M with
  | zero => simp [abBlocks]
  | succ M ih =>
    rw [abBlocks_succ]
    simp [List.count_replicate, ih, Fin.sum_univ_castSucc]

private theorem g₃_abBlocks {M : ℕ} (hM : 1 ≤ M) (A B : Fin M → ℕ) :
    g₃ (abBlocks A B) =
      (Finset.univ : Finset (Fin M)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) fun j ↦
        (∑ l : Fin M, if l.1 ≤ j.1 then A l else 0) +
        (∑ l : Fin M, if j.1 ≤ l.1 then B l else 0) := by
  induction M with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have heq : abBlocks A B = List.replicate (A 0) TwoLetter.a ++
          List.replicate (B 0) TwoLetter.b := by
        simp [abBlocks, List.finRange_succ]
      rw [heq, g₃_replicate_b,
        show List.replicate (A 0) TwoLetter.a = [] ++ List.replicate (A 0) TwoLetter.a from rfl,
        g₃_replicate_a]
      simp [g₃]
    | succ m' =>
      let A0 : Fin (m' + 1) → ℕ := fun j ↦ A j.castSucc
      let B0 : Fin (m' + 1) → ℕ := fun j ↦ B j.castSucc
      rw [abBlocks_succ, g₃_replicate_b, g₃_replicate_a, count_abBlocks_a A0 B0,
        ih (by omega) A0 B0]
      let g : Fin (m' + 2) → ℕ := fun j ↦
        (∑ l : Fin (m' + 2), if l.1 ≤ j.1 then A l else 0) +
        (∑ l : Fin (m' + 2), if j.1 ≤ l.1 then B l else 0)
      change max (∑ j : Fin (m' + 1), A0 j + A (Fin.last (m' + 1))) _ + B (Fin.last (m' + 1)) =
        Finset.univ.sup' _ g
      have hlast : g (Fin.last (m' + 1)) =
          (∑ j : Fin (m' + 1), A0 j + A (Fin.last (m' + 1))) + B (Fin.last (m' + 1)) := by
        dsimp only [g]
        have h1 : (∑ l : Fin (m' + 2), if l.1 ≤ (Fin.last (m' + 1)).1 then A l else 0) =
            (∑ l : Fin (m' + 1), A0 l) + A (Fin.last (m' + 1)) := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, le_refl, ↓reduceIte]
          congr 1
          exact Finset.sum_congr rfl fun l _ ↦ by simp [A0, show l.1 ≤ m' + 1 by omega]
        have h2 : (∑ l : Fin (m' + 2), if (Fin.last (m' + 1)).1 ≤ l.1 then B l else 0) =
            B (Fin.last (m' + 1)) := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, le_refl, ↓reduceIte]
          have hz : (∑ l : Fin (m' + 1), if m' + 1 ≤ l.castSucc.1 then B l.castSucc else 0) = 0 :=
            Finset.sum_eq_zero fun l _ ↦ by simp [show ¬ m' + 1 ≤ l.1 by omega]
          rw [hz, zero_add]
        rw [h1, h2]
      have hcast : ∀ j : Fin (m' + 1),
          g j.castSucc =
            ((∑ l : Fin (m' + 1), if l.1 ≤ j.1 then A0 l else 0) +
             (∑ l : Fin (m' + 1), if j.1 ≤ l.1 then B0 l else 0)) + B (Fin.last (m' + 1)) := by
        intro j
        dsimp only [g]
        have h1 : (∑ l : Fin (m' + 2), if l.1 ≤ j.castSucc.1 then A l else 0) =
            ∑ l : Fin (m' + 1), if l.1 ≤ j.1 then A0 l else 0 := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, show ¬ m' + 1 ≤ j.1 by omega, ↓reduceIte,
            add_zero, A0]
        have h2 : (∑ l : Fin (m' + 2), if j.castSucc.1 ≤ l.1 then B l else 0) =
            (∑ l : Fin (m' + 1), if j.1 ≤ l.1 then B0 l else 0) + B (Fin.last (m' + 1)) := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, show j.1 ≤ m' + 1 by omega, ↓reduceIte, B0]
        rw [h1, h2, Nat.add_assoc]
      apply le_antisymm
      · rw [max_add]
        apply max_le
        · rw [← hlast]; exact Finset.le_sup' g (Finset.mem_univ (Fin.last (m' + 1)))
        · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup'
            (s := (Finset.univ : Finset (Fin (m' + 1))))
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            (fun j ↦ (∑ l : Fin (m' + 1), if l.1 ≤ j.1 then A0 l else 0) +
              (∑ l : Fin (m' + 1), if j.1 ≤ l.1 then B0 l else 0))
          rw [hj₀, ← hcast j₀]
          exact Finset.le_sup' g (Finset.mem_univ j₀.castSucc)
      · refine Finset.sup'_le _ _ fun j _ ↦ ?_
        refine Fin.lastCases ?_ ?_ j
        · rw [hlast]; exact Nat.add_le_add_right (le_max_left _ _) _
        · intro j'
          rw [hcast j']
          have hle_sup := Finset.le_sup'
            (f := fun j : Fin (m' + 1) ↦
              (∑ l : Fin (m' + 1), if l.1 ≤ j.1 then A0 l else 0) +
              (∑ l : Fin (m' + 1), if j.1 ≤ l.1 then B0 l else 0)) (Finset.mem_univ j')
          exact Nat.add_le_add_right (le_trans hle_sup (le_max_right _ _)) _

private theorem le_sup'_univ {M : ℕ} (hM : 1 ≤ M) (f : Fin M → ℕ) (j : Fin M) :
    f j ≤ (Finset.univ : Finset (Fin M)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) f :=
  Finset.le_sup' f (Finset.mem_univ j)

/-- Left (`a`-block) contribution to the `g₃` slope at split `j`. -/
private def g₃SlopeA {M : ℕ} (b : Fin (2 * M) → ℕ) (T : Finset (Fin (2 * M))) (j : Fin M) : ℕ :=
  ∑ l : Fin M, if l.1 ≤ j.1 then
    (if (⟨2 * l.1, by omega⟩ : Fin (2 * M)) ∈ T then b ⟨2 * l.1, by omega⟩ else 0) else 0

/-- Right (`b`-block) contribution to the `g₃` slope at split `j`. -/
private def g₃SlopeB {M : ℕ} (b : Fin (2 * M) → ℕ) (T : Finset (Fin (2 * M))) (j : Fin M) : ℕ :=
  ∑ l : Fin M, if j.1 ≤ l.1 then
    (if (⟨2 * l.1 + 1, by omega⟩ : Fin (2 * M)) ∈ T then b ⟨2 * l.1 + 1, by omega⟩ else 0) else 0

/-- Slope function for `g₃` on `2*M`-block `a`/`b` alternating words. -/
private def g₃SlopeAt {M : ℕ} (b : Fin (2 * M) → ℕ) (T : Finset (Fin (2 * M))) (j : Fin M) : ℕ :=
  g₃SlopeA b T j + g₃SlopeB b T j

private theorem g₃SlopeA_le_of_unique {M : ℕ} (b : Fin (2 * M) → ℕ) (T : Finset (Fin (2 * M)))
    (j t : Fin M) (huniq : ∀ l : Fin M, l ≠ j → (⟨2 * l.1, by omega⟩ : Fin (2 * M)) ∉ T) :
    g₃SlopeA b T t ≤ b ⟨2 * j.1, by omega⟩ := by
  dsimp only [g₃SlopeA]
  calc _ ≤ ∑ l : Fin M, if l = j then b ⟨2 * j.1, by omega⟩ else 0 := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        by_cases hlj : l = j
        · subst hlj; split_ifs <;> omega
        · simp [hlj, huniq l hlj]
    _ = b ⟨2 * j.1, by omega⟩ := by simp

private theorem g₃SlopeA_eq_zero_of_none {M : ℕ} (b : Fin (2 * M) → ℕ) (T : Finset (Fin (2 * M)))
    (t : Fin M) (hnone : ∀ l : Fin M, (⟨2 * l.1, by omega⟩ : Fin (2 * M)) ∉ T) :
    g₃SlopeA b T t = 0 :=
  Finset.sum_eq_zero fun l _ ↦ by simp [hnone l]

private theorem le_g₃SlopeA_of_mem {M : ℕ} (b : Fin (2 * M) → ℕ) (T : Finset (Fin (2 * M)))
    (j t : Fin M) (hle : j.1 ≤ t.1) (hmem : (⟨2 * j.1, by omega⟩ : Fin (2 * M)) ∈ T) :
    b ⟨2 * j.1, by omega⟩ ≤ g₃SlopeA b T t := by
  have hs := Finset.single_le_sum (f := fun l : Fin M ↦ if l.1 ≤ t.1 then
    (if (⟨2 * l.1, by omega⟩ : Fin (2 * M)) ∈ T then b ⟨2 * l.1, by omega⟩ else 0) else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  simpa [g₃SlopeA, hle, hmem] using hs

private theorem g₃SlopeB_le_of_unique {M : ℕ} (b : Fin (2 * M) → ℕ) (T : Finset (Fin (2 * M)))
    (j t : Fin M) (huniq : ∀ l : Fin M, l ≠ j → (⟨2 * l.1 + 1, by omega⟩ : Fin (2 * M)) ∉ T) :
    g₃SlopeB b T t ≤ b ⟨2 * j.1 + 1, by omega⟩ := by
  dsimp only [g₃SlopeB]
  calc _ ≤ ∑ l : Fin M, if l = j then b ⟨2 * j.1 + 1, by omega⟩ else 0 := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        by_cases hlj : l = j
        · subst hlj; split_ifs <;> omega
        · simp [hlj, huniq l hlj]
    _ = b ⟨2 * j.1 + 1, by omega⟩ := by simp

private theorem g₃SlopeB_eq_zero_of_none {M : ℕ} (b : Fin (2 * M) → ℕ) (T : Finset (Fin (2 * M)))
    (t : Fin M) (hnone : ∀ l : Fin M, (⟨2 * l.1 + 1, by omega⟩ : Fin (2 * M)) ∉ T) :
    g₃SlopeB b T t = 0 :=
  Finset.sum_eq_zero fun l _ ↦ by simp [hnone l]

private theorem le_g₃SlopeB_of_mem {M : ℕ} (b : Fin (2 * M) → ℕ) (T : Finset (Fin (2 * M)))
    (j t : Fin M) (hle : t.1 ≤ j.1) (hmem : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * M)) ∈ T) :
    b ⟨2 * j.1 + 1, by omega⟩ ≤ g₃SlopeB b T t := by
  have hs := Finset.single_le_sum (f := fun l : Fin M ↦ if t.1 ≤ l.1 then
    (if (⟨2 * l.1 + 1, by omega⟩ : Fin (2 * M)) ∈ T then b ⟨2 * l.1 + 1, by omega⟩ else 0) else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  simpa [g₃SlopeB, hle, hmem] using hs

/-- Given the exact slope formula for `g₃` on an alternating `2*M`-block refinement, every paired
set `S j = {2j, 2j+1}` is decomposable while every cross-pair `{2*lo+1, 2*hi}` (`lo < hi`) is
not decomposable. -/
private theorem g₃_abBlocks_slope_contradiction {M N : ℕ} (hM1 : 1 ≤ M) (hMN : N ≤ M)
    {r : PumpingRep TwoLetter (2 * M)} (ref : PumpingRefinement r)
    (b : Fin (2 * M) → ℕ) (hb : ∀ k, 1 ≤ b k)
    (hslope_eq : ∀ T : Finset (Fin (2 * M)),
      pumpSlope g₃ ref T =
        (Finset.univ : Finset (Fin M)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM1⟩⟩)
          (g₃SlopeAt b T))
    (href : ∀ {k : ℕ} (S : Fin k → Finset (Fin (2 * M))),
      N ≤ k → (∀ j, (S j).Nonempty) → Function.Injective S →
      (∃ j : Fin k, ¬ IsDecomposable g₃ ref (S j)) ∨
      (∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧
        ∀ l₁ ∈ S j₁, ∀ l₂ ∈ S j₂, IsDecomposable g₃ ref {l₁, l₂})) : False := by
  have hslope_single_a : ∀ j : Fin M,
      pumpSlope g₃ ref {⟨2 * j.1, by omega⟩} = b ⟨2 * j.1, by omega⟩ := by
    intro j
    let T : Finset (Fin (2 * M)) := {⟨2 * j.1, by omega⟩}
    rw [hslope_eq T]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun t _ ↦ ?_
      have hA := g₃SlopeA_le_of_unique b T j t fun l hlj ↦ by
        simp only [T, Finset.mem_singleton, Fin.ext_iff]
        have := Fin.val_ne_of_ne hlj; omega
      have hB := g₃SlopeB_eq_zero_of_none b T t fun l ↦ by
        simp only [T, Finset.mem_singleton, Fin.ext_iff]; omega
      change g₃SlopeA b T t + g₃SlopeB b T t ≤ _
      omega
    · have hA := le_g₃SlopeA_of_mem b T j j le_rfl (by simp [T])
      have hsup := le_sup'_univ hM1 (g₃SlopeAt b T) j
      have hle_j : b ⟨2 * j.1, by omega⟩ ≤ g₃SlopeAt b T j :=
        le_trans hA (Nat.le_add_right _ _)
      exact le_trans hle_j hsup
  have hslope_single_b : ∀ j : Fin M,
      pumpSlope g₃ ref {⟨2 * j.1 + 1, by omega⟩} = b ⟨2 * j.1 + 1, by omega⟩ := by
    intro j
    let T : Finset (Fin (2 * M)) := {⟨2 * j.1 + 1, by omega⟩}
    rw [hslope_eq T]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun t _ ↦ ?_
      have hA := g₃SlopeA_eq_zero_of_none b T t fun l ↦ by
        simp only [T, Finset.mem_singleton, Fin.ext_iff]; omega
      have hB := g₃SlopeB_le_of_unique b T j t fun l hlj ↦ by
        simp only [T, Finset.mem_singleton, Fin.ext_iff]
        have := Fin.val_ne_of_ne hlj; omega
      change g₃SlopeA b T t + g₃SlopeB b T t ≤ _
      omega
    · have hB := le_g₃SlopeB_of_mem b T j j le_rfl (by simp [T])
      have hsup := le_sup'_univ hM1 (g₃SlopeAt b T) j
      have hle_j : b ⟨2 * j.1 + 1, by omega⟩ ≤ g₃SlopeAt b T j :=
        le_trans hB (Nat.le_add_left _ _)
      exact le_trans hle_j hsup
  let S : Fin M → Finset (Fin (2 * M)) := fun j ↦ {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩}
  have hSne : ∀ j : Fin M, (S j).Nonempty := fun j ↦ ⟨⟨2 * j.1, by omega⟩, by simp [S]⟩
  have hSinj : Function.Injective S := by
    intro j₁ j₂ heq
    have hmem : (⟨2 * j₁.1, by omega⟩ : Fin (2 * M)) ∈ S j₂ := by rw [← heq]; simp [S]
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
    ext; omega
  rcases href S hMN hSne hSinj with ⟨j, hnd⟩ | ⟨j₁, j₂, hne, hdec⟩
  · apply hnd
    rw [isDecomposable_iff, Finset.sum_pair (by
      intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    rw [hslope_single_a j, hslope_single_b j, hslope_eq (S j)]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun t _ ↦ ?_
      have hA := g₃SlopeA_le_of_unique b (S j) j t fun l hlj ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        have := Fin.val_ne_of_ne hlj; omega
      have hB := g₃SlopeB_le_of_unique b (S j) j t fun l hlj ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        have := Fin.val_ne_of_ne hlj; omega
      exact Nat.add_le_add hA hB
    · have hA := le_g₃SlopeA_of_mem b (S j) j j le_rfl (by simp [S])
      have hB := le_g₃SlopeB_of_mem b (S j) j j le_rfl (by simp [S])
      exact le_trans (Nat.add_le_add hA hB) (le_sup'_univ hM1 (g₃SlopeAt b (S j)) j)
  · have hconflict : ∀ (p q : Fin M), p.1 < q.1 →
        ¬ IsDecomposable g₃ ref {⟨2 * p.1 + 1, by omega⟩, ⟨2 * q.1, by omega⟩} := by
      intro p q hpq hpair_dec
      let k1 : Fin (2 * M) := ⟨2 * p.1 + 1, by omega⟩
      let k2 : Fin (2 * M) := ⟨2 * q.1, by omega⟩
      let P : Finset (Fin (2 * M)) := {k1, k2}
      have hkne : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; dsimp [k1, k2] at this; omega
      rw [isDecomposable_iff, Finset.sum_pair hkne, hslope_single_b p, hslope_single_a q,
        hslope_eq P] at hpair_dec
      have hle_max : (Finset.univ : Finset (Fin M)).sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM1⟩⟩) (g₃SlopeAt b P) ≤ max (b k1) (b k2) := by
        refine Finset.sup'_le _ _ fun t _ ↦ ?_
        have hA_le : g₃SlopeA b P t ≤ if q.1 ≤ t.1 then b k2 else 0 := by
          by_cases hqt : q.1 ≤ t.1
          · simp only [hqt, ↓reduceIte]
            exact g₃SlopeA_le_of_unique b P q t fun l hlq ↦ by
              simp only [P, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, k1, k2]
              have := Fin.val_ne_of_ne hlq; omega
          · simp only [hqt, ↓reduceIte]
            have hz : g₃SlopeA b P t = 0 := Finset.sum_eq_zero fun l _ ↦ by
              by_cases hlt : l.1 ≤ t.1
              · have hnot : (⟨2 * l.1, by omega⟩ : Fin (2 * M)) ∉ P := by
                  simp only [P, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, k1, k2]; omega
                simp [hlt, hnot]
              · simp [hlt]
            omega
        have hB_le : g₃SlopeB b P t ≤ if t.1 ≤ p.1 then b k1 else 0 := by
          by_cases htp : t.1 ≤ p.1
          · simp only [htp, ↓reduceIte]
            exact g₃SlopeB_le_of_unique b P p t fun l hlp ↦ by
              simp only [P, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, k1, k2]
              have := Fin.val_ne_of_ne hlp; omega
          · simp only [htp, ↓reduceIte]
            have hz : g₃SlopeB b P t = 0 := Finset.sum_eq_zero fun l _ ↦ by
              by_cases htl : t.1 ≤ l.1
              · have hnot : (⟨2 * l.1 + 1, by omega⟩ : Fin (2 * M)) ∉ P := by
                  simp only [P, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, k1, k2]; omega
                simp [htl, hnot]
              · simp [htl]
            omega
        change g₃SlopeA b P t + g₃SlopeB b P t ≤ max (b k1) (b k2)
        by_cases hqt : q.1 ≤ t.1
        · have hnt : ¬ t.1 ≤ p.1 := by omega
          simp only [hqt, ↓reduceIte] at hA_le
          simp only [hnt, ↓reduceIte] at hB_le
          omega
        · simp only [hqt, ↓reduceIte] at hA_le
          split_ifs at hB_le <;> omega
      have hb1 := hb k1
      have hb2 := hb k2
      dsimp only [k1, k2] at hle_max hb1 hb2
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h12 | h21
    · exact hconflict j₁ j₂ h12 (hdec ⟨2 * j₁.1 + 1, by omega⟩ (by simp [S])
        ⟨2 * j₂.1, by omega⟩ (by simp [S]))
    · have hpair_eq : ({⟨2 * j₁.1, by omega⟩, ⟨2 * j₂.1 + 1, by omega⟩} : Finset (Fin (2 * M))) =
          {⟨2 * j₂.1 + 1, by omega⟩, ⟨2 * j₁.1, by omega⟩} := Finset.pair_comm _ _
      exact hconflict j₂ j₁ h21 (hpair_eq ▸ hdec ⟨2 * j₁.1, by omega⟩ (by simp [S])
        ⟨2 * j₂.1 + 1, by omega⟩ (by simp [S]))

/-- **Example 6.2 (`ex:max-a_to_b`)**: `g₃` is not finite-ambiguously recognisable over
`ℕ_{max,+}`. -/
theorem g₃_not_isFinitelyAmbiguousMaxPlus :
    ¬ IsFinitelyAmbiguousMaxPlus (fun w ↦ (g₃ w : WithBot ℕ)) := by
  intro hf
  obtain ⟨N, hNpos, hpump⟩ := pumping_finAmbiguous_maxPlus hf
  let M := max N 2
  have hM2 : 2 ≤ M := le_max_right N 2
  have hMN : N ≤ M := le_max_left N 2
  have hM1 : 1 ≤ M := by omega
  let r : PumpingRep TwoLetter (2 * M) :=
    { u := fun _ ↦ []
      v := fun k ↦ if k.1 % 2 = 0 then List.replicate M .a else List.replicate M .b
      v_ne_nil := fun k ↦ by split_ifs <;> simp [show M ≠ 0 by omega] }
  obtain ⟨ref, _, href⟩ := hpump r (fun k ↦ by simp only [r]; split_ifs <;> simp [hMN])
  have hfac : ∀ k : Fin (2 * M), ∃ a b d : ℕ, 1 ≤ b ∧ a + b + d = M ∧
      ref.x k = List.replicate a (if k.1 % 2 = 0 then .a else .b) ∧
      ref.y k = List.replicate b (if k.1 % 2 = 0 then .a else .b) ∧
      ref.z k = List.replicate d (if k.1 % 2 = 0 then .a else .b) := by
    intro k
    have hfe := ref.factor_eq k
    have hne := ref.y_ne_nil k
    by_cases hev : k.1 % 2 = 0
    · simp only [r, hev, ↓reduceIte] at hfe ⊢; exact refine_replicate hfe hne
    · simp only [r, hev, ↓reduceIte] at hfe ⊢; exact refine_replicate hfe hne
  choose a b d hb habd hrx hry hrz using hfac
  let Afn : Finset (Fin (2 * M)) → ℕ → Fin M → ℕ := fun T i j ↦
    let k : Fin (2 * M) := ⟨2 * j.1, by omega⟩
    if k ∈ T then a k + i * b k + d k else M
  let Bfn : Finset (Fin (2 * M)) → ℕ → Fin M → ℕ := fun T i j ↦
    let k : Fin (2 * M) := ⟨2 * j.1 + 1, by omega⟩
    if k ∈ T then a k + i * b k + d k else M
  have hpump_eq : ∀ (T : Finset (Fin (2 * M))) (i : ℕ),
      ref.pumpWord T i = abBlocks (Afn T i) (Bfn T i) := by
    intro T i
    rw [pumpWord_eq_assemble_factors]
    let seg : Fin (2 * M) → List TwoLetter := fun k ↦
      ref.x k ++ (if k ∈ T then wordPow (ref.y k) i else ref.y k) ++ ref.z k
    have hseg_eq : ∀ k : Fin (2 * M),
        seg k = List.replicate (if k ∈ T then a k + i * b k + d k else M)
          (if k.1 % 2 = 0 then .a else .b) := by
      intro k
      simp only [seg, hrx k, hry k, hrz k]
      by_cases hT : k ∈ T
      · simp only [hT, ↓reduceIte]
        rw [wordPow_replicate, ← List.replicate_add, ← List.replicate_add]
      · simp only [hT, ↓reduceIte]
        rw [← List.replicate_add, ← List.replicate_add, habd k]
    have hasm_nil : ∀ (t : ℕ) (f : Fin t → List TwoLetter),
        PumpingRep.assemble (fun _ : Fin (t + 1) ↦ ([] : List TwoLetter)) f =
        ((List.finRange t).map f).flatten := by
      intro t
      induction t with
      | zero => intro f; simp [PumpingRep.assemble_zero]
      | succ t iht =>
        intro f
        rw [PumpingRep.assemble_succ, iht, List.append_nil, List.finRange_succ_last,
          List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
          List.map_map]
        rfl
    change PumpingRep.assemble (fun _ : Fin (2 * M + 1) ↦ ([] : List TwoLetter)) seg =
      abBlocks (Afn T i) (Bfn T i)
    rw [hasm_nil (2 * M) seg]
    have hmap_range : ∀ (t : ℕ) (ht : t ≤ 2 * M),
        ((List.finRange t).map fun k ↦ seg ⟨k.1, by omega⟩).flatten =
        ((List.range t).map fun k ↦ if h : k < 2 * M then seg ⟨k, h⟩ else []).flatten := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t iht =>
        intro ht
        rw [List.finRange_succ_last, List.range_succ, List.map_append, List.map_append,
          List.map_singleton, List.map_singleton, List.flatten_append, List.flatten_append,
          List.flatten_singleton, List.flatten_singleton, List.map_map]
        have h1 : (List.map ((fun k : Fin (t + 1) ↦ seg ⟨k.1, by omega⟩) ∘ Fin.castSucc)
            (List.finRange t)).flatten =
            ((List.finRange t).map fun k ↦ seg ⟨k.1, by omega⟩).flatten := rfl
        rw [h1, iht (by omega)]
        simp [show t < 2 * M by omega]
    have hpair : ∀ m : ℕ, (hm : m ≤ M) →
        ((List.range (2 * m)).map fun k ↦ if h : k < 2 * M then seg ⟨k, h⟩ else []).flatten =
        ((List.finRange m).map fun j ↦
          List.replicate (Afn T i ⟨j.1, by omega⟩) .a ++
          List.replicate (Bfn T i ⟨j.1, by omega⟩) .b).flatten := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h2m, List.range_succ, List.range_succ, List.map_append, List.map_append,
          List.map_singleton, List.map_singleton, List.flatten_append, List.flatten_append,
          List.flatten_singleton, List.flatten_singleton, ihm (by omega),
          List.finRange_succ_last, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, List.map_map]
        have h2 : (List.map ((fun j : Fin (m + 1) ↦
            List.replicate (Afn T i ⟨j.1, by omega⟩) TwoLetter.a ++
            List.replicate (Bfn T i ⟨j.1, by omega⟩) TwoLetter.b) ∘ Fin.castSucc)
            (List.finRange m)).flatten =
            ((List.finRange m).map fun j ↦
              List.replicate (Afn T i ⟨j.1, by omega⟩) TwoLetter.a ++
              List.replicate (Bfn T i ⟨j.1, by omega⟩) TwoLetter.b).flatten := rfl
        rw [h2, List.append_assoc]
        congr 1
        have hev : (2 * m) % 2 = 0 := by omega
        have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
        have hs0 := hseg_eq ⟨2 * m, by omega⟩
        have hs1 := hseg_eq ⟨2 * m + 1, by omega⟩
        simp only [hev, hodd, ↓reduceIte] at hs0 hs1
        simp only [show 2 * m < 2 * M by omega, show 2 * m + 1 < 2 * M by omega, ↓reduceDIte,
          Fin.val_last, Afn, Bfn]
        rw [hs0, hs1]
    exact (hmap_range (2 * M) le_rfl).trans (hpair M le_rfl)
  have hslope_eq : ∀ T : Finset (Fin (2 * M)),
      pumpSlope g₃ ref T =
        (Finset.univ : Finset (Fin M)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM1⟩⟩)
          (g₃SlopeAt b T) := by
    intro T
    let constAt : Fin M → ℕ := fun j ↦
      (∑ l : Fin M, if l.1 ≤ j.1 then
        (if (⟨2 * l.1, by omega⟩ : Fin (2 * M)) ∈ T then
          a ⟨2 * l.1, by omega⟩ + d ⟨2 * l.1, by omega⟩ else M) else 0) +
      (∑ l : Fin M, if j.1 ≤ l.1 then
        (if (⟨2 * l.1 + 1, by omega⟩ : Fin (2 * M)) ∈ T then
          a ⟨2 * l.1 + 1, by omega⟩ + d ⟨2 * l.1 + 1, by omega⟩ else M) else 0)
    refine pumpSlope_eq_of_hasLinearSlope
      (hasLinearSlope_of_sup'_affine g₃ ref T Finset.univ
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM1⟩⟩) (g₃SlopeAt b T) constAt fun i _ ↦ ?_)
    rw [hpump_eq, g₃_abBlocks hM1]
    refine Finset.sup'_congr _ rfl fun j _ ↦ ?_
    have hA_split : (∑ l : Fin M, if l.1 ≤ j.1 then Afn T i l else 0) =
        (∑ l : Fin M, if l.1 ≤ j.1 then
          (if (⟨2 * l.1, by omega⟩ : Fin (2 * M)) ∈ T then b ⟨2 * l.1, by omega⟩ else 0) else 0) *
          i +
        (∑ l : Fin M, if l.1 ≤ j.1 then
          (if (⟨2 * l.1, by omega⟩ : Fin (2 * M)) ∈ T then
            a ⟨2 * l.1, by omega⟩ + d ⟨2 * l.1, by omega⟩ else M) else 0) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Afn]
      split_ifs <;> ring
    have hB_split : (∑ l : Fin M, if j.1 ≤ l.1 then Bfn T i l else 0) =
        (∑ l : Fin M, if j.1 ≤ l.1 then
          (if (⟨2 * l.1 + 1, by omega⟩ : Fin (2 * M)) ∈ T then
            b ⟨2 * l.1 + 1, by omega⟩ else 0) else 0) * i +
        (∑ l : Fin M, if j.1 ≤ l.1 then
          (if (⟨2 * l.1 + 1, by omega⟩ : Fin (2 * M)) ∈ T then
            a ⟨2 * l.1 + 1, by omega⟩ + d ⟨2 * l.1 + 1, by omega⟩ else M) else 0) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Bfn]
      split_ifs <;> ring
    rw [hA_split, hB_split]
    dsimp only [g₃SlopeAt, g₃SlopeA, g₃SlopeB, constAt]
    ring
  exact g₃_abBlocks_slope_contradiction hM1 hMN ref b hb hslope_eq href

end ExampleG3

end Papers.arxiv_2001_06272
