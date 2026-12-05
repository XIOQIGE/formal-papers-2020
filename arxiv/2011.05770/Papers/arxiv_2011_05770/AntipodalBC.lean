module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Avni, Jonathan Breuer, Gil Kalai, Barry
   Simon, "Periodic Boundary Conditions for Periodic Jacobi Matrices on Trees",
   arXiv:2011.05770v1, https://arxiv.org/abs/2011.05770. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05770.Covers
public import Papers.arxiv_2011_05770.Operators

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Antipodal Boundary Conditions on Finite Tree Balls

Formalizes Proposition 2.1 from Section 2 of `arXiv:2011.05770v1`, together with finite-cover
graph/measure helpers shared with `RandomBC.lean`:

* `HelpersAndInstances`: nonemptiness and discrete measurable structure on `ballTree ℓ r` and
  `Pairing ℓ r`, real-valued cardinality `card_ballTree_real`, and Serre-graph incidence API for
  `pairingGraph ℓ r q`.
* **Proposition 2.1**: exact finite-$r$ formula `integral_sq_eigenvalueCountingMeasure_invPairing`,
  infinite-volume limit `tendsto_integral_sq_eigenvalueCountingMeasure_invPairing` for the
  antipodal pairing `invPairing`, and `prop_2_1` proving that the limiting second moment strictly
  exceeds the tree DOS second moment whenever all hopping weights satisfy $0 < a_m$.

## Source correspondence

* Section 2: Proposition 2.1 (`prop_2_1`, `(2.2)`–`(2.3)`).

## Formalization notes

None in the definitions and results below.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory TauCeti
open scoped ENNReal InnerProduct InnerProductSpace lp Matrix

namespace Papers.arxiv_2011_05770

section HelpersAndInstances

/-- `ballTree ℓ r` is nonempty, witnessed by `1`. -/
instance instNonemptyBallTree (ℓ r : ℕ) : Nonempty (ballTree ℓ r) :=
  ⟨⟨1, by simp⟩⟩

/-- `Pairing ℓ r` is nonempty, witnessed by the antipodal pairing `invPairing ℓ r`. -/
instance instNonemptyPairing (ℓ r : ℕ) : Nonempty (Pairing ℓ r) :=
  ⟨invPairing ℓ r⟩

/-- Discrete measurable space on `Pairing ℓ r`. -/
instance instMeasurableSpacePairing (ℓ r : ℕ) : MeasurableSpace (Pairing ℓ r) :=
  ⊤

/-- `Pairing ℓ r` has discrete measurable structure. -/
instance instDiscreteMeasurableSpacePairing (ℓ r : ℕ) : DiscreteMeasurableSpace (Pairing ℓ r) :=
  ⟨fun _ ↦ trivial⟩

/-- Positivity of the branching factor `M_val ℓ r` for `1 ≤ ℓ`. -/
lemma mVal_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r : ℕ) : 0 < M_val ℓ r := by
  rw [M_val_def]
  exact pow_pos (by omega) r

/-- Positivity of `Fintype.card (ballTree ℓ r)` for `2 ≤ ℓ`. -/
lemma card_ballTree_pos {ℓ : ℕ} (_hℓ : 2 ≤ ℓ) (r : ℕ) :
    0 < Fintype.card (ballTree ℓ r) :=
  Fintype.card_pos

/-- Real-valued formula for `Fintype.card (ballTree ℓ r)` when `2 ≤ ℓ`. -/
lemma card_ballTree_real {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (r : ℕ) :
    (Fintype.card (ballTree ℓ r) : ℝ) =
      ((ℓ : ℝ) * (M_val ℓ r : ℝ) - 1) / ((ℓ : ℝ) - 1) := by
  have hnat := card_ballTree hℓ r
  have h1 : 1 ≤ ℓ * M_val ℓ r :=
    Nat.succ_le_of_lt (Nat.mul_pos (by omega) (mVal_pos (by omega) r))
  have hcast : ((ℓ - 1 : ℕ) : ℝ) * (Fintype.card (ballTree ℓ r) : ℝ) =
      ((ℓ * M_val ℓ r - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub (by omega), Nat.cast_sub h1] at hcast
  push_cast at hcast
  have hden : (ℓ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  exact eq_div_of_mul_eq hden (by linarith)

/-- Source vertex of a dart in `pairingGraph ℓ r q`. -/
@[simp] theorem pairingGraph_src (ℓ r : ℕ) (q : Pairing ℓ r)
    (e : ballTree ℓ r × (Fin ℓ × Bool)) :
    (pairingGraph ℓ r q).src e = e.1 := by
  change (coverOfPerm ℓ (pairingPerm q)).src e = e.1
  exact coverOfPerm_src ℓ (pairingPerm q) e

/-- Opposite dart of a dart in `pairingGraph ℓ r q`. -/
@[simp] theorem pairingGraph_rev (ℓ r : ℕ) (q : Pairing ℓ r)
    (e : ballTree ℓ r × (Fin ℓ × Bool)) :
    (pairingGraph ℓ r q).rev e =
      ((cond e.2.2 (pairingPerm q e.2.1) (pairingPerm q e.2.1)⁻¹) e.1, (e.2.1, !e.2.2)) := by
  change (coverOfPerm ℓ (pairingPerm q)).rev e = _
  exact coverOfPerm_rev ℓ (pairingPerm q) e

/-- Target vertex of a dart in `pairingGraph ℓ r q`. -/
@[simp] theorem pairingGraph_tgt (ℓ r : ℕ) (q : Pairing ℓ r)
    (e : ballTree ℓ r × (Fin ℓ × Bool)) :
    (pairingGraph ℓ r q).tgt e =
      (cond e.2.2 (pairingPerm q e.2.1) (pairingPerm q e.2.1)⁻¹) e.1 := by
  change (coverOfPerm ℓ (pairingPerm q)).tgt e = _
  exact coverOfPerm_tgt ℓ (pairingPerm q) e

/-- Ball cardinality bound in `pairingGraph ℓ r q`. -/
theorem card_ball_pairingGraph_le (ℓ r : ℕ) (q : Pairing ℓ r) (α : ballTree ℓ r) (R : ℕ) :
    Nat.card {w : ballTree ℓ r //
        Nonempty ((pairingGraph ℓ r q).Path α w) ∧ (pairingGraph ℓ r q).dist α w ≤ R} ≤
      Fintype.card (ballTree ℓ R) := by
  convert card_ball_coverOfPerm_le ℓ (pairingPerm q) α R

/-- Any two vertices in `pairingGraph ℓ r q` are joined by a path. -/
theorem pairingGraph_path_nonempty (ℓ r : ℕ) (q : Pairing ℓ r) (u v : ballTree ℓ r) :
    Nonempty ((pairingGraph ℓ r q).Path u v) :=
  (SerreGraph.preconnected_iff (pairingGraph ℓ r q)).mp
    ((pairingGraph ℓ r q).connected_iff.1 (pairingGraph_connected ℓ r q)).2 u v

end HelpersAndInstances

section AntipodalCounterexample

private noncomputable def flipBall {ℓ r : ℕ} (u : ballTree ℓ r) : ballTree ℓ r :=
  ⟨flipGen ℓ u.1, by simp [u.2]⟩

private lemma flipBall_val {ℓ r : ℕ} (u : ballTree ℓ r) :
    (flipBall u).1 = flipGen ℓ u.1 := rfl

private lemma flipGen_ne_self_of_toWord_length_pos {ℓ : ℕ} {w : FreeGroup (Fin ℓ)}
    (hw : 0 < w.toWord.length) : flipGen ℓ w ≠ w := by
  intro heq
  have hne : w.toWord ≠ [] := List.ne_nil_of_length_pos hw
  obtain ⟨⟨j, d⟩, t, hcons⟩ := List.exists_cons_of_ne_nil hne
  have hword : (flipGen ℓ w).toWord = w.toWord := congrArg FreeGroup.toWord heq
  rw [toWord_flipGen, hcons, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hword
  exact Bool.not_ne_self d hword.1.2

private lemma isDangling_flipGen_iff {ℓ r : ℕ} (u : ballTree ℓ r) (j : Fin ℓ) (d : Bool) :
    isDangling ℓ r (flipBall u) j d ↔ isDangling ℓ r u j (!d) := by
  have h1 : isDangling ℓ r (flipBall u) j d ↔
      u.1.toWord.length = r ∧
        (u.1.toWord.map (fun p ↦ (p.1, !p.2))).getLast? ≠ some (j, !d) := by
    simpa [flipBall_val, length_toWord_flipGen, toWord_flipGen] using
      isDangling_iff ℓ r (flipBall u) j d
  have h2 : isDangling ℓ r u j (!d) ↔
      u.1.toWord.length = r ∧ u.1.toWord.getLast? ≠ some (j, d) := by
    simpa [Bool.not_not] using isDangling_iff ℓ r u j (!d)
  refine h1.trans (Iff.trans (and_congr Iff.rfl ?_) h2.symm)
  rw [List.getLast?_map]
  cases hlast : u.1.toWord.getLast? with
  | none => simp
  | some p =>
    rcases p with ⟨jp, bp⟩
    simp only [Option.map_some, ne_eq, Option.some.injEq, Prod.mk.injEq]
    constructor
    · intro h ⟨hj, hb⟩
      exact h ⟨hj, by simp [hb]⟩
    · intro h ⟨hj, hb⟩
      exact h ⟨hj, by cases bp <;> cases d <;> simp_all⟩

private lemma stepTarget_invPairing_of_isDangling {ℓ r : ℕ} (u : ballTree ℓ r)
    (j : Fin ℓ) (d : Bool) (h : isDangling ℓ r u j d) :
    (stepTarget (pairingPerm (invPairing ℓ r)) u (some (j, d))).1 = flipGen ℓ u.1 := by
  cases d
  · rw [stepTarget_some, Bool.cond_false]
    exact (congrArg Subtype.val
      (pairingPerm_symm_apply_of_dangling (invPairing ℓ r) j u h)).trans
      (invPairing_symm_apply ℓ r j ⟨u, h⟩)
  · rw [stepTarget_some, Bool.cond_true]
    exact (congrArg Subtype.val
      (pairingPerm_apply_of_dangling (invPairing ℓ r) j u h)).trans
      (invPairing_apply ℓ r j ⟨u, h⟩)

private lemma stepTarget_invPairing_of_not_isDangling {ℓ r : ℕ} (u : ballTree ℓ r)
    (j : Fin ℓ) (d : Bool) (h : ¬ isDangling ℓ r u j d) :
    (stepTarget (pairingPerm (invPairing ℓ r)) u (some (j, d))).1 =
      u.1 * FreeGroup.mk [(j, d)] := by
  cases d
  · rw [stepTarget_some, Bool.cond_false]
    exact pairingPerm_symm_apply_of_not_dangling (invPairing ℓ r) j u h
  · rw [stepTarget_some, Bool.cond_true]
    exact pairingPerm_apply_of_not_dangling (invPairing ℓ r) j u h

private lemma length_toWord_mul_singleton_lt_of_getLast?_eq {ℓ r : ℕ} {w : FreeGroup (Fin ℓ)}
    (hlen : w.toWord.length = r) (hr : 1 ≤ r) {j : Fin ℓ} {d : Bool}
    (hlast : w.toWord.getLast? = some (j, !d)) :
    (w * FreeGroup.mk [(j, d)]).toWord.length < r := by
  have hne : w.toWord ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hsplit : w.toWord = w.toWord.dropLast ++ [(j, !d)] := by
    have hg : w.toWord.getLast hne = (j, !d) := by
      rw [← Option.some_inj, ← List.getLast?_eq_getLast_of_ne_nil hne, hlast]
    exact hg ▸ (List.dropLast_append_getLast hne).symm
  have hmul : w * FreeGroup.mk [(j, d)] = FreeGroup.mk w.toWord.dropLast := by
    rw [← eq_mul_inv_iff_mul_eq, FreeGroup.inv_mk_singleton, FreeGroup.mul_mk, ← hsplit,
      FreeGroup.mk_toWord]
  have hred : FreeGroup.IsReduced w.toWord.dropLast :=
    FreeGroup.isReduced_toWord.infix ⟨[], [(j, !d)], by simpa using hsplit.symm⟩
  rw [hmul, FreeGroup.toWord_mk, hred.reduce_eq, List.length_dropLast, hlen]
  omega

private lemma stepTarget_invPairing_ne_self {ℓ r : ℕ} (hr : 1 ≤ r) (u : ballTree ℓ r)
    (j : Fin ℓ) (d : Bool) :
    stepTarget (pairingPerm (invPairing ℓ r)) u (some (j, d)) ≠ u := by
  intro heq
  have heq1 : (stepTarget (pairingPerm (invPairing ℓ r)) u (some (j, d))).1 = u.1 :=
    congrArg Subtype.val heq
  by_cases h : isDangling ℓ r u j d
  · rw [stepTarget_invPairing_of_isDangling u j d h] at heq1
    have hlen : 0 < u.1.toWord.length := by
      rw [(isDangling_iff ℓ r u j d).1 h |>.1]
      exact hr
    exact flipGen_ne_self_of_toWord_length_pos hlen heq1
  · rw [stepTarget_invPairing_of_not_isDangling u j d h] at heq1
    have h1 : FreeGroup.mk [(j, d)] = 1 := mul_eq_left.mp heq1
    rw [FreeGroup.one_eq_mk] at h1
    have hnil := FreeGroup.IsReduced.eq_of_mk_eq (List.isChain_singleton _)
      FreeGroup.IsReduced.nil h1
    simp at hnil

private lemma walkEnd_pair_eq_self_of_backtrack {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V)
    (u : V) (j : Fin ℓ) (d : Bool) :
    walkEnd σ u [some (j, d), some (j, !d)] = u := by
  rw [walkEnd_cons, walkEnd_cons, walkEnd_nil, stepTarget_some, stepTarget_some]
  cases d <;> simp

private lemma walkEnd_invPairing_two_iff {ℓ r : ℕ} (hr : 1 ≤ r) (u : ballTree ℓ r)
    (s₁ s₂ : Option (Fin ℓ × Bool)) :
    walkEnd (pairingPerm (invPairing ℓ r)) u [s₁, s₂] = u ↔
      (s₁ = none ∧ s₂ = none) ∨
      (∃ j d, s₁ = some (j, d) ∧ s₂ = some (j, !d)) ∨
      (∃ p₁ p₂ : Fin ℓ × Bool, s₁ = some p₁ ∧ s₂ = some p₂ ∧ p₂ ≠ (p₁.1, !p₁.2) ∧
        isDangling ℓ r u p₁.1 p₁.2 ∧
        isDangling ℓ r (flipBall u) p₂.1 p₂.2) := by
  cases s₁ with
  | none =>
    cases s₂ with
    | none => simp
    | some p₂ =>
      rcases p₂ with ⟨j₂, d₂⟩
      rw [walkEnd_cons, stepTarget_none, walkEnd_cons, walkEnd_nil]
      refine ⟨fun h ↦ absurd h (stepTarget_invPairing_ne_self hr u j₂ d₂), by simp⟩
  | some p₁ =>
    rcases p₁ with ⟨j₁, d₁⟩
    cases s₂ with
    | none =>
      rw [walkEnd_cons, walkEnd_cons, walkEnd_nil, stepTarget_none]
      refine ⟨fun h ↦ absurd h (stepTarget_invPairing_ne_self hr u j₁ d₁), by simp⟩
    | some p₂ =>
      rcases p₂ with ⟨j₂, d₂⟩
      constructor
      · intro hwe
        by_cases hback : (j₂, d₂) = (j₁, !d₁)
        · rcases Prod.mk.inj hback with ⟨rfl, rfl⟩
          exact Or.inr (Or.inl ⟨j₂, d₁, rfl, rfl⟩)
        · refine Or.inr (Or.inr ⟨(j₁, d₁), (j₂, d₂), rfl, rfl, hback, ?_⟩)
          rw [walkEnd_cons, walkEnd_cons, walkEnd_nil] at hwe
          set v := stepTarget (pairingPerm (invPairing ℓ r)) u (some (j₁, d₁))
          have hveq : stepTarget (pairingPerm (invPairing ℓ r)) v (some (j₂, d₂)) = u := hwe
          have h1 : isDangling ℓ r u j₁ d₁ := by
            by_contra hnd
            have hv1 : v.1 = u.1 * FreeGroup.mk [(j₁, d₁)] :=
              stepTarget_invPairing_of_not_isDangling u j₁ d₁ hnd
            by_cases hdv : isDangling ℓ r v j₂ d₂
            · have hveq1 :
                  (stepTarget (pairingPerm (invPairing ℓ r)) v (some (j₂, d₂))).1 = u.1 :=
                congrArg Subtype.val hveq
              rw [stepTarget_invPairing_of_isDangling v j₂ d₂ hdv] at hveq1
              have hlen_v : v.1.toWord.length = r := ((isDangling_iff ℓ r v j₂ d₂).1 hdv).1
              have hlen_u : u.1.toWord.length = r := by
                rw [← hveq1, length_toWord_flipGen, hlen_v]
              have hlast : u.1.toWord.getLast? = some (j₁, !d₁) := by
                have hiff := (isDangling_iff ℓ r u j₁ d₁).not.mp hnd
                push Not at hiff
                exact hiff hlen_u
              have hlt := length_toWord_mul_singleton_lt_of_getLast?_eq hlen_u hr hlast
              rw [← hv1, hlen_v] at hlt
              exact Nat.lt_irrefl r hlt
            · have hveq1 :
                  (stepTarget (pairingPerm (invPairing ℓ r)) v (some (j₂, d₂))).1 = u.1 :=
                congrArg Subtype.val hveq
              rw [stepTarget_invPairing_of_not_isDangling v j₂ d₂ hdv, hv1, mul_assoc,
                FreeGroup.mul_mk, List.singleton_append] at hveq1
              have h1 : FreeGroup.mk [(j₁, d₁), (j₂, d₂)] = FreeGroup.mk [] :=
                (mul_eq_left.mp hveq1).trans FreeGroup.one_eq_mk
              have hred : FreeGroup.IsReduced [(j₁, d₁), (j₂, d₂)] := by
                rw [FreeGroup.isReduced_cons_cons]
                refine ⟨fun hj ↦ ?_, List.isChain_singleton _⟩
                cases d₁ <;> cases d₂ <;> simp_all
              have hnil := FreeGroup.IsReduced.eq_of_mk_eq hred FreeGroup.IsReduced.nil h1
              simp at hnil
          have hv_eq : v = flipBall u := by
            apply Subtype.ext
            exact (stepTarget_invPairing_of_isDangling u j₁ d₁ h1).trans (flipBall_val u).symm
          have h2 : isDangling ℓ r (flipBall u) j₂ d₂ := by
            by_contra hnd
            rw [hv_eq] at hveq
            have hveq1 : (stepTarget (pairingPerm (invPairing ℓ r))
                (flipBall u) (some (j₂, d₂))).1 = u.1 :=
              congrArg Subtype.val hveq
            rw [stepTarget_invPairing_of_not_isDangling _ j₂ d₂ hnd, flipBall_val] at hveq1
            have hlen_u : u.1.toWord.length = r := ((isDangling_iff ℓ r u j₁ d₁).1 h1).1
            have hlen_f : (flipBall u).1.toWord.length = r := by
              rw [flipBall_val, length_toWord_flipGen, hlen_u]
            have hlast : (flipBall u).1.toWord.getLast? = some (j₂, !d₂) := by
              have hiff := (isDangling_iff ℓ r (flipBall u) j₂ d₂).not.mp hnd
              push Not at hiff
              exact hiff hlen_f
            rw [flipBall_val] at hlast hlen_f
            have hlt := length_toWord_mul_singleton_lt_of_getLast?_eq hlen_f hr hlast
            rw [hveq1, hlen_u] at hlt
            exact Nat.lt_irrefl r hlt
          exact ⟨h1, h2⟩
      · rintro (hnone | ⟨j, d, hs1, hs2⟩ | ⟨p₁', p₂', hs1, hs2, _, h1, h2⟩)
        · simp at hnone
        · rcases Option.some.inj hs1 with h1'
          rcases Option.some.inj hs2 with h2'
          rw [h1', h2']
          exact walkEnd_pair_eq_self_of_backtrack _ u j d
        · rcases Option.some.inj hs1 with h1'
          rcases Option.some.inj hs2 with h2'
          subst h1' h2'
          rw [walkEnd_cons, walkEnd_cons, walkEnd_nil]
          apply Subtype.ext
          have hv1 : stepTarget (pairingPerm (invPairing ℓ r)) u (some (j₁, d₁)) = flipBall u := by
            apply Subtype.ext
            exact (stepTarget_invPairing_of_isDangling u j₁ d₁ h1).trans (flipBall_val u).symm
          rw [hv1, stepTarget_invPairing_of_isDangling _ j₂ d₂ h2, flipBall_val]
          exact flipGen_flipGen ℓ u.1

private lemma twoWalkSum_invPairing_at_vertex {ℓ r : ℕ} (hr : 1 ≤ r) (b : ℝ) (a : Fin ℓ → ℝ)
    (u : ballTree ℓ r) :
    (∑ steps : Fin 2 → Option (Fin ℓ × Bool),
      if walkEnd (pairingPerm (invPairing ℓ r)) u (List.ofFn steps) = u then
        walkWeight b a (List.ofFn steps)
      else 0) =
      (b ^ 2 + 2 * ∑ m : Fin ℓ, a m ^ 2) +
        ∑ p₁ : Fin ℓ × Bool, ∑ p₂ : Fin ℓ × Bool,
          if p₂ ≠ (p₁.1, !p₁.2) ∧ isDangling ℓ r u p₁.1 p₁.2 ∧
              isDangling ℓ r (flipBall u) p₂.1 p₂.2 then
            a p₁.1 * a p₂.1
          else 0 := by
  let e : (Fin 2 → Option (Fin ℓ × Bool)) ≃
      Option (Fin ℓ × Bool) × Option (Fin ℓ × Bool) :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hof : ∀ p : Option (Fin ℓ × Bool) × Option (Fin ℓ × Bool),
      List.ofFn (e.symm p) = [p.1, p.2] := fun ⟨s₁, s₂⟩ ↦ by
    simp [e, List.ofFn_succ]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp_rw [hof, walkEnd_invPairing_two_iff hr u]
  have hsplit : ∀ s₁ s₂ : Option (Fin ℓ × Bool),
      (if (s₁ = none ∧ s₂ = none) ∨ (∃ j d, s₁ = some (j, d) ∧ s₂ = some (j, !d)) ∨
          (∃ p₁ p₂ : Fin ℓ × Bool, s₁ = some p₁ ∧ s₂ = some p₂ ∧ p₂ ≠ (p₁.1, !p₁.2) ∧
            isDangling ℓ r u p₁.1 p₁.2 ∧
            isDangling ℓ r (flipBall u) p₂.1 p₂.2) then
        walkWeight b a [s₁, s₂] else 0) =
      (match s₁, s₂ with
        | none, none => b ^ 2
        | some (j₁, d₁), some (j₂, d₂) => if j₂ = j₁ ∧ d₂ = !d₁ then a j₁ ^ 2 else 0
        | _, _ => 0) +
      (match s₁, s₂ with
        | some p₁, some p₂ =>
          if p₂ ≠ (p₁.1, !p₁.2) ∧ isDangling ℓ r u p₁.1 p₁.2 ∧
              isDangling ℓ r (flipBall u) p₂.1 p₂.2 then
            a p₁.1 * a p₂.1
          else 0
        | _, _ => 0) := by
    intro s₁ s₂
    cases s₁ with
    | none =>
      cases s₂ with
      | none => simp [sq]
      | some p₂ => simp
    | some p₁ =>
      rcases p₁ with ⟨j₁, d₁⟩
      cases s₂ with
      | none => simp
      | some p₂ =>
        rcases p₂ with ⟨j₂, d₂⟩
        by_cases hback : j₂ = j₁ ∧ d₂ = !d₁
        · rcases hback with ⟨rfl, rfl⟩
          simp [sq]
        · have hne : (j₂, d₂) ≠ (j₁, !d₁) := fun h ↦ hback (Prod.mk.inj h)
          have hcond_iff :
              ((some (j₁, d₁) = none ∧ some (j₂, d₂) = none) ∨
                (∃ j d, some (j₁, d₁) = some (j, d) ∧ some (j₂, d₂) = some (j, !d)) ∨
                (∃ p₁ p₂ : Fin ℓ × Bool, some (j₁, d₁) = some p₁ ∧
                  some (j₂, d₂) = some p₂ ∧ p₂ ≠ (p₁.1, !p₁.2) ∧
                  isDangling ℓ r u p₁.1 p₁.2 ∧ isDangling ℓ r (flipBall u) p₂.1 p₂.2)) ↔
                (isDangling ℓ r u j₁ d₁ ∧ isDangling ℓ r (flipBall u) j₂ d₂) := by
            constructor
            · rintro (⟨h, _⟩ | ⟨j, d, h1, h2⟩ | ⟨p₁, p₂, h1, h2, _, h3, h4⟩)
              · simp at h
              · exact absurd ⟨(Prod.mk.inj (Option.some.inj h2)).1.trans
                  (Prod.mk.inj (Option.some.inj h1)).1.symm,
                  (Prod.mk.inj (Option.some.inj h2)).2.trans
                    (congrArg Bool.not (Prod.mk.inj (Option.some.inj h1)).2).symm⟩ hback
              · rcases Option.some.inj h1 with rfl
                rcases Option.some.inj h2 with rfl
                exact ⟨h3, h4⟩
            · intro ⟨h3, h4⟩
              exact Or.inr (Or.inr ⟨(j₁, d₁), (j₂, d₂), rfl, rfl, hne, h3, h4⟩)
          dsimp only
          have hite_zero : (if j₂ = j₁ ∧ d₂ = !d₁ then a j₁ ^ 2 else 0) = 0 :=
            ite_eq_right_iff.2 fun h ↦ absurd h hback
          have heq_cond : ((j₂, d₂) ≠ (j₁, !d₁) ∧ isDangling ℓ r u j₁ d₁ ∧
              isDangling ℓ r (flipBall u) j₂ d₂) ↔
              (isDangling ℓ r u j₁ d₁ ∧ isDangling ℓ r (flipBall u) j₂ d₂) :=
            and_iff_right hne
          simp only [hcond_iff, hite_zero, zero_add, heq_cond]
          split_ifs
          · simp [walkWeight_cons_some, walkWeight_nil]
          · rfl
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · have hrow : ∀ s₁ : Option (Fin ℓ × Bool),
        (∑ s₂ : Option (Fin ℓ × Bool),
          match s₁, s₂ with
          | none, none => b ^ 2
          | some (j₁, d₁), some (j₂, d₂) => if j₂ = j₁ ∧ d₂ = !d₁ then a j₁ ^ 2 else 0
          | _, _ => 0) =
          match s₁ with
          | none => b ^ 2
          | some (j, _) => a j ^ 2 := by
      intro s₁
      cases s₁ with
      | none => simp [Fintype.sum_option]
      | some p₁ =>
        rcases p₁ with ⟨j₁, d₁⟩
        rw [Fintype.sum_option, Fintype.sum_prod_type]
        simp only [zero_add, Fintype.sum_bool]
        rw [Finset.sum_eq_single j₁]
        · cases d₁ <;> simp
        · intro j _ hj; cases d₁ <;> simp [hj]
        · intro hm; exact absurd (Finset.mem_univ j₁) hm
    simp_rw [hrow, Fintype.sum_option, Fintype.sum_prod_type]
    simp [mul_comm, Finset.mul_sum]
  · rw [Fintype.sum_option]
    simp only [Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Fintype.sum_option]
    simp

private lemma extraWalkSum_invPairing {ℓ r : ℕ} (hℓ : 2 ≤ ℓ) (hr : 1 ≤ r) (a : Fin ℓ → ℝ) :
    (∑ u : ballTree ℓ r, ∑ p₁ : Fin ℓ × Bool, ∑ p₂ : Fin ℓ × Bool,
      if p₂ ≠ (p₁.1, !p₁.2) ∧ isDangling ℓ r u p₁.1 p₁.2 ∧
          isDangling ℓ r (flipBall u) p₂.1 p₂.2 then
        a p₁.1 * a p₂.1
      else 0) =
      ((4 * (ℓ - 1) * M_val ℓ (r - 1) : ℕ) : ℝ) *
        (∑ m : Fin ℓ, a m ^ 2 +
          2 * ∑ m : Fin ℓ, ∑ n : Fin ℓ, if m ≠ n then a m * a n else 0) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.succ_sub_one]
  let f : ballTree ℓ (r' + 1) → ℝ := fun u ↦
    ∑ p₁ : Fin ℓ × Bool, ∑ p₂ : Fin ℓ × Bool,
      if p₂ ≠ (p₁.1, !p₁.2) ∧ isDangling ℓ (r' + 1) u p₁.1 p₁.2 ∧
          isDangling ℓ (r' + 1) (flipBall u) p₂.1 p₂.2 then
        a p₁.1 * a p₂.1
      else 0
  have hint : ∀ u : ballTree ℓ (r' + 1), u.1.toWord.length ≠ r' + 1 → f u = 0 := by
    intro u hu
    simp only [f]
    refine Finset.sum_eq_zero fun p₁ _ ↦ Finset.sum_eq_zero fun p₂ _ ↦ ?_
    have hnd : ¬ isDangling ℓ (r' + 1) u p₁.1 p₁.2 := by
      rw [isDangling_iff]
      intro ⟨heq, _⟩
      exact hu heq
    simp [hnd]
  have hsum_sph : (∑ u : ballTree ℓ (r' + 1), f u) =
      ∑ u : sphereTree ℓ (r' + 1), f ⟨u.1, u.2.le⟩ := by
    have hfilt : (∑ u : ballTree ℓ (r' + 1), f u) =
        ∑ u ∈ Finset.univ.filter
          (fun u : ballTree ℓ (r' + 1) ↦ u.1.toWord.length = r' + 1), f u := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun u : ballTree ℓ (r' + 1) ↦ u.1.toWord.length = r' + 1)]
      have hzero : ∑ u ∈ Finset.univ.filter
          (fun u : ballTree ℓ (r' + 1) ↦ ¬ u.1.toWord.length = r' + 1), f u = 0 :=
        Finset.sum_eq_zero fun u hu ↦ hint u (Finset.mem_filter.mp hu).2
      rw [hzero, add_zero]
    rw [hfilt, Finset.sum_filter]
    let eqv := Equiv.sumCompl
      (fun u : ballTree ℓ (r' + 1) ↦ u.1.toWord.length = r' + 1)
    rw [← Equiv.sum_comp eqv, Fintype.sum_sum_type]
    dsimp only [eqv]
    simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
    rw [add_comm, Finset.sum_eq_zero (fun a₂ _ ↦ by simp [a₂.2]), zero_add]
    refine Finset.sum_bij (fun a₁ _ ↦ ⟨a₁.1.1, a₁.2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1) h)))
      (fun u _ ↦ ⟨⟨⟨u.1, u.2.le⟩, u.2⟩, Finset.mem_univ _, rfl⟩)
      fun a₁ _ ↦ by simp only [a₁.2, ↓reduceIte]; rfl
  rw [hsum_sph, ← Equiv.sum_comp (sphereSuccEquiv ℓ r').symm, Fintype.sum_sigma]
  have hlast_symm : ∀ (c : Fin ℓ × Bool) (v : Dangling ℓ r' c.1 c.2),
      ((sphereSuccEquiv ℓ r').symm ⟨c, v⟩).1.toWord.getLast? = some c := by
    intro c v
    let u := (sphereSuccEquiv ℓ r').symm ⟨c, v⟩
    have hu_eq : sphereSuccEquiv ℓ r' u = ⟨c, v⟩ :=
      (sphereSuccEquiv ℓ r').apply_symm_apply ⟨c, v⟩
    have hne : u.1.toWord ≠ [] := by
      intro h0
      have h2 := u.2
      rw [h0, List.length_nil] at h2
      omega
    have hc_val : (sphereSuccEquiv ℓ r' u).1 = u.1.toWord.getLast hne := rfl
    have hc_eq : u.1.toWord.getLast hne = c := by
      rw [← hc_val, hu_eq]
    rw [List.getLast?_eq_getLast_of_ne_nil hne, hc_eq]
  have hf_eq : ∀ (c : Fin ℓ × Bool) (v : Dangling ℓ r' c.1 c.2),
      f ⟨((sphereSuccEquiv ℓ r').symm ⟨c, v⟩).1,
          ((sphereSuccEquiv ℓ r').symm ⟨c, v⟩).2.le⟩ =
        ∑ p₁ : Fin ℓ × Bool, ∑ p₂ : Fin ℓ × Bool,
          if p₂ ≠ (p₁.1, !p₁.2) ∧ c ≠ (p₁.1, !p₁.2) ∧ c ≠ p₂ then
            a p₁.1 * a p₂.1
          else 0 := by
    intro c v
    simp only [f]
    have hl := hlast_symm c v
    have hlen := ((sphereSuccEquiv ℓ r').symm ⟨c, v⟩).2
    set w : ballTree ℓ (r' + 1) := ⟨((sphereSuccEquiv ℓ r').symm ⟨c, v⟩).1, hlen.le⟩
    have hw_len : w.1.toWord.length = r' + 1 := hlen
    have hw_last : w.1.toWord.getLast? = some c := hl
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    have hd1 : isDangling ℓ (r' + 1) w p₁.1 p₁.2 ↔ c ≠ (p₁.1, !p₁.2) := by
      rw [isDangling_iff, hw_len, hw_last]
      simp [Option.some.injEq]
    have hd2 : isDangling ℓ (r' + 1) (flipBall w) p₂.1 p₂.2 ↔ c ≠ p₂ := by
      rw [isDangling_flipGen_iff, isDangling_iff, hw_len, hw_last]
      simp [Option.some.injEq]
    simp only [hd1, hd2]
  simp_rw [hf_eq, Finset.sum_const, Finset.card_univ, card_dangling, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hswap : (∑ c : Fin ℓ × Bool, ∑ p₁ : Fin ℓ × Bool, ∑ p₂ : Fin ℓ × Bool,
      if p₂ ≠ (p₁.1, !p₁.2) ∧ c ≠ (p₁.1, !p₁.2) ∧ c ≠ p₂ then a p₁.1 * a p₂.1 else 0) =
      ∑ p₁ : Fin ℓ × Bool, ∑ p₂ : Fin ℓ × Bool, ∑ c : Fin ℓ × Bool,
        if p₂ ≠ (p₁.1, !p₁.2) ∧ c ≠ (p₁.1, !p₁.2) ∧ c ≠ p₂ then
          a p₁.1 * a p₂.1
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_comm
  have hinner : ∀ p₁ p₂ : Fin ℓ × Bool,
      (∑ c : Fin ℓ × Bool,
        if p₂ ≠ (p₁.1, !p₁.2) ∧ c ≠ (p₁.1, !p₁.2) ∧ c ≠ p₂ then a p₁.1 * a p₂.1 else 0) =
        if p₂ ≠ (p₁.1, !p₁.2) then ((2 * (ℓ - 1) : ℕ) : ℝ) * (a p₁.1 * a p₂.1) else 0 := by
    intro p₁ p₂
    by_cases hne : p₂ ≠ (p₁.1, !p₁.2)
    · have hite : (∑ c : Fin ℓ × Bool,
          if p₂ ≠ (p₁.1, !p₁.2) ∧ c ≠ (p₁.1, !p₁.2) ∧ c ≠ p₂ then
            a p₁.1 * a p₂.1 else 0) =
          ∑ c : Fin ℓ × Bool,
            if c ≠ (p₁.1, !p₁.2) ∧ c ≠ p₂ then a p₁.1 * a p₂.1 else 0 := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp [hne]
      have hcard : (Finset.univ.filter fun c : Fin ℓ × Bool ↦
          c ≠ (p₁.1, !p₁.2) ∧ c ≠ p₂).card = 2 * (ℓ - 1) := by
        have hsub : (Finset.univ.filter fun c : Fin ℓ × Bool ↦
            c ≠ (p₁.1, !p₁.2) ∧ c ≠ p₂) =
            Finset.univ \ {(p₁.1, !p₁.2), p₂} := by
          ext c
          simp [and_comm]
        rw [hsub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          Finset.card_pair hne.symm]
        omega
      rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
      simp [hne]
    · simp [hne]
  rw [hswap]
  simp_rw [hinner]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hcomm : (∑ m : Fin ℓ, ∑ d₁ : Bool, ∑ n : Fin ℓ, ∑ d₂ : Bool,
      if (n, d₂) ≠ (m, !d₁) then ((2 * (ℓ - 1) : ℕ) : ℝ) * (a m * a n) else 0) =
      ∑ m : Fin ℓ, ∑ n : Fin ℓ, ∑ d₁ : Bool, ∑ d₂ : Bool,
        if (n, d₂) ≠ (m, !d₁) then ((2 * (ℓ - 1) : ℕ) : ℝ) * (a m * a n) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm]
  have hmn : ∀ m n : Fin ℓ,
      (∑ d₁ : Bool, ∑ d₂ : Bool,
        if (n, d₂) ≠ (m, !d₁) then ((2 * (ℓ - 1) : ℕ) : ℝ) * (a m * a n) else 0) =
        if m = n then ((4 * (ℓ - 1) : ℕ) : ℝ) * a m ^ 2
        else ((8 * (ℓ - 1) : ℕ) : ℝ) * (a m * a n) := by
    intro m n
    by_cases hm : m = n
    · subst hm
      simp only [↓reduceIte, ne_eq, Prod.mk.injEq, true_and, Fintype.sum_bool, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
        not_true_eq_false]
      push_cast
      ring
    · simp only [hm, ↓reduceIte, ne_eq, Prod.mk.injEq, Ne.symm hm, false_and,
        not_false_eq_true, Fintype.sum_bool]
      push_cast
      ring
  simp_rw [hmn]
  have hsplit_mn : (∑ m : Fin ℓ, ∑ n : Fin ℓ,
      if m = n then ((4 * (ℓ - 1) : ℕ) : ℝ) * a m ^ 2
      else ((8 * (ℓ - 1) : ℕ) : ℝ) * (a m * a n)) =
      (∑ m : Fin ℓ, ((4 * (ℓ - 1) : ℕ) : ℝ) * a m ^ 2) +
        ∑ m : Fin ℓ, ∑ n : Fin ℓ,
          if m ≠ n then ((8 * (ℓ - 1) : ℕ) : ℝ) * (a m * a n) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hdiag : (∑ n : Fin ℓ, if m = n then ((4 * (ℓ - 1) : ℕ) : ℝ) * a m ^ 2 else 0) =
        ((4 * (ℓ - 1) : ℕ) : ℝ) * a m ^ 2 := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hmn; simp [hmn.symm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    have hoff : ∀ n : Fin ℓ,
        (if m = n then ((4 * (ℓ - 1) : ℕ) : ℝ) * a m ^ 2
         else ((8 * (ℓ - 1) : ℕ) : ℝ) * (a m * a n)) =
          (if m = n then ((4 * (ℓ - 1) : ℕ) : ℝ) * a m ^ 2 else 0) +
          (if m ≠ n then ((8 * (ℓ - 1) : ℕ) : ℝ) * (a m * a n) else 0) := by
      intro n
      by_cases h : m = n <;> simp [h]
    simp_rw [hoff, Finset.sum_add_distrib, hdiag]
  rw [hsplit_mn, ← Finset.mul_sum]
  have hfac8 : (∑ m : Fin ℓ, ∑ n : Fin ℓ,
      if m ≠ n then ((8 * (ℓ - 1) : ℕ) : ℝ) * (a m * a n) else 0) =
      ((4 * (ℓ - 1) : ℕ) : ℝ) * (2 * ∑ m : Fin ℓ, ∑ n : Fin ℓ,
        if m ≠ n then a m * a n else 0) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs
    · push_cast; ring
    · simp
  rw [hfac8, ← mul_add, ← mul_assoc]
  congr 1
  norm_cast
  ring

/-- Exact finite-`r` second moment of `eigenvalueCountingMeasure` for the antipodal pairing
`invPairing ℓ r` (`2 ≤ ℓ`, `1 ≤ r`). -/
theorem integral_sq_eigenvalueCountingMeasure_invPairing {ℓ r : ℕ} (hℓ : 2 ≤ ℓ) (hr : 1 ≤ r)
    (b : ℝ) (a : Fin ℓ → ℝ) :
    ∫ x : ℝ, x ^ 2 ∂(eigenvalueCountingMeasure (pairingPerm (invPairing ℓ r))
        (scalarJacobiParams b a) : Measure ℝ) =
      (b ^ 2 + 2 * ∑ m : Fin ℓ, a m ^ 2) +
        ((4 * (ℓ - 1) * M_val ℓ (r - 1) : ℕ) : ℝ) / (Fintype.card (ballTree ℓ r) : ℝ) *
          (∑ m : Fin ℓ, a m ^ 2 +
            2 * ∑ m : Fin ℓ, ∑ n : Fin ℓ, if m ≠ n then a m * a n else 0) := by
  rw [integral_pow_eigenvalueCountingMeasure_eq_walkSum]
  simp only [mul_one, walkMatrixWeight_scalarJacobiParams_trace]
  have hreal : Complex.re (∑ v : ballTree ℓ r, ∑ steps : Fin 2 → Option (Fin ℓ × Bool),
      if walkEnd (pairingPerm (invPairing ℓ r)) v (List.ofFn steps) = v then
        (walkWeight b a (List.ofFn steps) : ℂ) else 0) =
      ∑ v : ballTree ℓ r, ∑ steps : Fin 2 → Option (Fin ℓ × Bool),
        if walkEnd (pairingPerm (invPairing ℓ r)) v (List.ofFn steps) = v then
          walkWeight b a (List.ofFn steps) else 0 := by
    have hcast : (∑ v : ballTree ℓ r, ∑ steps : Fin 2 → Option (Fin ℓ × Bool),
        if walkEnd (pairingPerm (invPairing ℓ r)) v (List.ofFn steps) = v then
          (walkWeight b a (List.ofFn steps) : ℂ) else 0) =
        ((∑ v : ballTree ℓ r, ∑ steps : Fin 2 → Option (Fin ℓ × Bool),
          if walkEnd (pairingPerm (invPairing ℓ r)) v (List.ofFn steps) = v then
            walkWeight b a (List.ofFn steps) else 0 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun steps _ ↦ ?_
      split_ifs <;> simp
    rw [hcast, Complex.ofReal_re]
  rw [hreal]
  simp_rw [twoWalkSum_invPairing_at_vertex hr b a]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    extraWalkSum_invPairing hℓ hr a]
  have hpos : (Fintype.card (ballTree ℓ r) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_ballTree_pos hℓ r).ne'
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul, div_eq_inv_mul]
  ring

/-- Exact infinite-volume limit of the second moment for the antipodal pairing `invPairing ℓ r`
as `r → ∞` (`2 ≤ ℓ`). -/
theorem tendsto_integral_sq_eigenvalueCountingMeasure_invPairing {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (b : ℝ) (a : Fin ℓ → ℝ) :
    Tendsto
      (fun r ↦ ∫ x : ℝ, x ^ 2 ∂(eigenvalueCountingMeasure (pairingPerm (invPairing ℓ r))
        (scalarJacobiParams b a) : Measure ℝ))
      atTop
      (𝓝 ((b ^ 2 + 2 * ∑ m : Fin ℓ, a m ^ 2) +
        (4 * ((ℓ : ℝ) - 1) ^ 2 / ((ℓ : ℝ) * (2 * (ℓ : ℝ) - 1))) *
          (∑ m : Fin ℓ, a m ^ 2 +
            2 * ∑ m : Fin ℓ, ∑ n : Fin ℓ, if m ≠ n then a m * a n else 0))) := by
  have hcoeff : Tendsto (fun r : ℕ ↦
      ((4 * (ℓ - 1) * M_val ℓ (r - 1) : ℕ) : ℝ) / (Fintype.card (ballTree ℓ r) : ℝ))
      atTop (𝓝 (4 * ((ℓ : ℝ) - 1) ^ 2 / ((ℓ : ℝ) * (2 * (ℓ : ℝ) - 1)))) := by
    have hgt1 : (1 : ℝ) < (2 * ℓ - 1 : ℕ) := by
      have : (3 : ℕ) ≤ 2 * ℓ - 1 := by omega
      exact_mod_cast (by omega : 1 < 2 * ℓ - 1)
    have hpow : Tendsto (fun r : ℕ ↦ ((2 * ℓ - 1 : ℕ) : ℝ) ^ (r - 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hgt1).comp (tendsto_sub_atTop_nat 1)
    have hinv : Tendsto (fun r : ℕ ↦ (M_val ℓ (r - 1) : ℝ)⁻¹) atTop (𝓝 0) := by
      simp only [M_val_def, Nat.cast_pow]
      exact tendsto_inv_atTop_zero.comp hpow
    have hden_lim : Tendsto (fun r : ℕ ↦
        (ℓ : ℝ) * (2 * (ℓ : ℝ) - 1) - (M_val ℓ (r - 1) : ℝ)⁻¹)
        atTop (𝓝 ((ℓ : ℝ) * (2 * (ℓ : ℝ) - 1) - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hden_lim
    have hne : (ℓ : ℝ) * (2 * (ℓ : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      nlinarith
    have hrat : Tendsto (fun r : ℕ ↦
        4 * ((ℓ : ℝ) - 1) ^ 2 / ((ℓ : ℝ) * (2 * (ℓ : ℝ) - 1) - (M_val ℓ (r - 1) : ℝ)⁻¹))
        atTop (𝓝 (4 * ((ℓ : ℝ) - 1) ^ 2 / ((ℓ : ℝ) * (2 * (ℓ : ℝ) - 1)))) :=
      tendsto_const_nhds.div hden_lim hne
    refine hrat.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [card_ballTree_real hℓ r]
    have hr' : r = (r - 1) + 1 := by omega
    have hm : (M_val ℓ r : ℝ) = (2 * (ℓ : ℝ) - 1) * (M_val ℓ (r - 1) : ℝ) := by
      conv_lhs => rw [hr', M_val_succ]
      have hle : 1 ≤ 2 * ℓ := by omega
      rw [Nat.cast_mul, Nat.cast_sub hle]
      push_cast
      ring
    have hm_ne : (M_val ℓ (r - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mVal_pos (by omega) _).ne'
    have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      linarith
    have hden_ne : (ℓ : ℝ) * (M_val ℓ r : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (ℓ : ℝ) * (M_val ℓ r : ℝ) := by
        have : 2 ≤ ℓ * M_val ℓ r := by
          have : 1 ≤ M_val ℓ r := mVal_pos (by omega) r
          nlinarith
        exact_mod_cast this
      linarith
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ)]
    push_cast
    rw [hm]
    field_simp [hm_ne, hℓ1, hden_ne]
  have hlim :=
    (tendsto_const_nhds (x := b ^ 2 + 2 * ∑ m : Fin ℓ, a m ^ 2)).add
      (hcoeff.mul (tendsto_const_nhds (x := ∑ m : Fin ℓ, a m ^ 2 +
        2 * ∑ m : Fin ℓ, ∑ n : Fin ℓ, if m ≠ n then a m * a n else 0)))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact (integral_sq_eigenvalueCountingMeasure_invPairing hℓ hr b a).symm

/-- For any scalar Jacobi parameters `(b, a)` with strictly positive hopping weights `0 < a m`,
the second moments of the normalized eigenvalue counting measures for the antipodal pairing
`invPairing ℓ r` converge as `r → ∞` to a limit strictly greater than the second moment of the
tree density of states `dosMeasure`. -/
theorem prop_2_1 {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (b : ℝ) (a : Fin ℓ → ℝ) (ha : ∀ m : Fin ℓ, 0 < a m) :
    ∃ L : ℝ,
      ∫ x : ℝ, x ^ 2 ∂(dosMeasure ℓ 1 (scalarJacobiParams b a) : Measure ℝ) < L ∧
      Tendsto
        (fun r ↦ ∫ x : ℝ, x ^ 2 ∂(eigenvalueCountingMeasure (pairingPerm (invPairing ℓ r))
          (scalarJacobiParams b a) : Measure ℝ))
        atTop (𝓝 L) := by
  refine ⟨(b ^ 2 + 2 * ∑ m : Fin ℓ, a m ^ 2) +
    (4 * ((ℓ : ℝ) - 1) ^ 2 / ((ℓ : ℝ) * (2 * (ℓ : ℝ) - 1))) *
      (∑ m : Fin ℓ, a m ^ 2 +
        2 * ∑ m : Fin ℓ, ∑ n : Fin ℓ, if m ≠ n then a m * a n else 0),
    ?_, tendsto_integral_sq_eigenvalueCountingMeasure_invPairing hℓ b a⟩
  rw [integral_sq_dosMeasure_scalar]
  have hℓr : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < 2 * (ℓ : ℝ) - 1 := by linarith
  have hpos_coeff : 0 < 4 * ((ℓ : ℝ) - 1) ^ 2 / ((ℓ : ℝ) * (2 * (ℓ : ℝ) - 1)) := by
    positivity
  have h0 : Fin ℓ := ⟨0, by omega⟩
  have hpos_sq : 0 < ∑ m : Fin ℓ, a m ^ 2 :=
    Finset.sum_pos' (fun m _ ↦ sq_nonneg (a m)) ⟨h0, Finset.mem_univ h0, sq_pos_of_pos (ha h0)⟩
  have hnonneg_cross :
      0 ≤ 2 * ∑ m : Fin ℓ, ∑ n : Fin ℓ, if m ≠ n then a m * a n else 0 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦ ?_)
    split_ifs
    · exact mul_nonneg (ha m).le (ha n).le
    · exact le_rfl
  linarith [mul_pos hpos_coeff (add_pos_of_pos_of_nonneg hpos_sq hnonneg_cross)]

end AntipodalCounterexample

end Papers.arxiv_2011_05770
