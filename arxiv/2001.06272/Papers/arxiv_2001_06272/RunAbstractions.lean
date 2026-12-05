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

public import Papers.arxiv_2001_06272.PolyMatrix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Run Abstractions and Polynomial Bound (Sections 5 and 6)

This module formalizes the run-abstraction machinery shared by Sections 5 and 6 of
`arXiv:2001.06272` (*Pumping lemmas for weighted automata*):

* `outerFactorWeight` and `eval_pumpWordMulti_eq_sum_profiles`: exact expansion of
  `A.eval (r.pumpWordMulti exp)` over boundary state-pair profiles `β : Fin n → Fin q × Fin q`.
* `runAbstractions` (`\overline{\mathrm{Run}}_\mathcal{A}(w)`): the finite set of realizable
  boundary profiles for a pumping representation `r`.
* `card_runAbstractions_le_poly`: if `A` is polynomially ambiguous with polynomial `R` and
  all pumping factors satisfy `|r.v k| ≤ N`, then `|runAbstractions A r| ≤ P.eval n` for a
  polynomial `P` depending only on `A` and `N`.
-/

public section

namespace Papers.arxiv_2001_06272

section RunAbstractions

variable {α S : Type*}

/-- Outer-factor weight of `A` along `r` for boundary profile `β : Fin n → Fin q × Fin q`,
independent of pumping exponents. -/
def outerFactorWeight [CommSemiring S] {q n : ℕ}
    (A : WeightedAutomaton (Fin q) α S) (r : PumpingRep α n)
    (β : Fin n → Fin q × Fin q) : S :=
  if h : 0 < n then
    (Matrix.vecMul A.init (A.wordMatrix (r.u 0))) (β ⟨0, h⟩).1 *
      (∏ k : Fin (n - 1),
        A.wordMatrix (r.u ⟨k.1 + 1, by omega⟩) (β ⟨k.1, by omega⟩).2 (β ⟨k.1 + 1, by omega⟩).1) *
      ((A.wordMatrix (r.u (Fin.last n))).mulVec A.final) (β ⟨n - 1, by omega⟩).2
  else
    A.eval (r.u 0)

theorem outerFactorWeight_eq_of_pos [CommSemiring S] {q n : ℕ} (h : 0 < n)
    (A : WeightedAutomaton (Fin q) α S) (r : PumpingRep α n) (β : Fin n → Fin q × Fin q) :
    outerFactorWeight A r β =
      (Matrix.vecMul A.init (A.wordMatrix (r.u 0))) (β ⟨0, h⟩).1 *
        (∏ k : Fin (n - 1),
          A.wordMatrix (r.u ⟨k.1 + 1, by omega⟩) (β ⟨k.1, by omega⟩).2 (β ⟨k.1 + 1, by omega⟩).1) *
        ((A.wordMatrix (r.u (Fin.last n))).mulVec A.final) (β ⟨n - 1, by omega⟩).2 := by
  simp [outerFactorWeight, h]

private def prefixProfileWeight [CommSemiring S] {q n : ℕ}
    (A : WeightedAutomaton (Fin q) α S) (r : PumpingRep α n)
    (exp : Fin n → ℕ) (β : Fin n → Fin q × Fin q) (s : Fin q) : S :=
  if h : 0 < n then
    (Matrix.vecMul A.init (A.wordMatrix (r.u 0))) (β ⟨0, h⟩).1 *
      (∏ k : Fin (n - 1),
        A.wordMatrix (r.u ⟨k.1 + 1, by omega⟩) (β ⟨k.1, by omega⟩).2 (β ⟨k.1 + 1, by omega⟩).1) *
      (∏ k : Fin n, (A.wordMatrix (r.v k) ^ exp k) (β k).1 (β k).2) *
      A.wordMatrix (r.u (Fin.last n)) (β ⟨n - 1, by omega⟩).2 s
  else
    (Matrix.vecMul A.init (A.wordMatrix (r.u 0))) s

private theorem vecMul_pumpWordMulti_eq_sum_profiles [CommSemiring S] {q n : ℕ}
    (A : WeightedAutomaton (Fin q) α S) (r : PumpingRep α n) (exp : Fin n → ℕ) (s : Fin q) :
    Matrix.vecMul A.init (A.wordMatrix (r.pumpWordMulti exp)) s =
      ∑ β : Fin n → Fin q × Fin q, prefixProfileWeight A r exp β s := by
  induction n generalizing s with
  | zero =>
    rw [PumpingRep.wordMatrix_pumpWordMulti]
    simp only [List.finRange_zero, List.map_nil, List.prod_nil, mul_one]
    have huniv : (Finset.univ : Finset (Fin 0 → Fin q × Fin q)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim f Fin.elim0
    rw [huniv, Finset.sum_singleton]
    simp [prefixProfileWeight]
  | succ m ih =>
    let r0 : PumpingRep α m :=
      { u := fun k ↦ r.u k.castSucc
        v := fun k ↦ r.v k.castSucc
        v_ne_nil := fun k ↦ r.v_ne_nil k.castSucc }
    let exp0 : Fin m → ℕ := fun k ↦ exp k.castSucc
    have hmat_split : A.wordMatrix (r.pumpWordMulti exp) =
        A.wordMatrix (r0.pumpWordMulti exp0) *
          A.wordMatrix (r.v (Fin.last m)) ^ exp (Fin.last m) *
          A.wordMatrix (r.u (Fin.last (m + 1))) := by
      rw [PumpingRep.wordMatrix_pumpWordMulti, PumpingRep.wordMatrix_pumpWordMulti]
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, List.map_map]
      simp only [r0, exp0, Function.comp_def, Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero,
        mul_assoc]
    rw [hmat_split, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    have hstep : ∀ v : Fin q → S,
        Matrix.vecMul (Matrix.vecMul v (A.wordMatrix (r.v (Fin.last m)) ^ exp (Fin.last m)))
          (A.wordMatrix (r.u (Fin.last (m + 1)))) s =
        ∑ pq : Fin q × Fin q,
          v pq.1 * (A.wordMatrix (r.v (Fin.last m)) ^ exp (Fin.last m)) pq.1 pq.2 *
            A.wordMatrix (r.u (Fin.last (m + 1))) pq.2 s := by
      intro v
      simp only [Matrix.vecMul, dotProduct, Finset.sum_mul, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [hstep]
    simp_rw [ih r0 exp0]
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun x _ ↦ Fin.snoc x.2 x.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · rintro ⟨pq₁, β₁⟩ _ ⟨pq₂, β₂⟩ _ heq
      have hpq : pq₁ = pq₂ := by
        have := congrFun heq (Fin.last m)
        simpa using this
      have hβ : β₁ = β₂ := by
        funext k
        have := congrFun heq k.castSucc
        simpa using this
      exact Prod.ext hpq hβ
    · intro β _
      refine ⟨(β (Fin.last m), Fin.init β), Finset.mem_univ _, Fin.snoc_init_self β⟩
    · rintro ⟨pq, β₀⟩ _
      dsimp only
      cases m with
      | zero =>
        simp only [prefixProfileWeight, r0, lt_self_iff_false, ↓reduceDIte, Nat.zero_lt_succ]
        rw [Fin.prod_univ_zero, mul_one, Fin.prod_univ_one]
        have h0 : Fin.snoc (α := fun _ ↦ Fin q × Fin q) β₀ pq 0 = pq :=
          Fin.snoc_last (α := fun _ ↦ Fin q × Fin q) pq β₀
        have h0' : Fin.snoc (α := fun _ ↦ Fin q × Fin q) β₀ pq ⟨0, Nat.zero_lt_succ 0⟩ = pq := h0
        simp only [h0', Fin.castSucc_zero]
        rfl
      | succ m' =>
        simp only [prefixProfileWeight, r0, exp0, Nat.zero_lt_succ, ↓reduceDIte,
          Nat.add_sub_cancel]
        let β' : Fin (m' + 2) → Fin q × Fin q := Fin.snoc β₀ pq
        change _ = ((Matrix.vecMul A.init (A.wordMatrix (r.u 0)) (β' ⟨0, Nat.zero_lt_succ _⟩).1 *
            ∏ k : Fin (m' + 1), A.wordMatrix (r.u ⟨k.1 + 1, by omega⟩)
              (β' ⟨k.1, by omega⟩).2 (β' ⟨k.1 + 1, by omega⟩).1) *
            ∏ k : Fin (m' + 2), (A.wordMatrix (r.v k) ^ exp k) (β' k).1 (β' k).2) *
            A.wordMatrix (r.u (Fin.last (m' + 1 + 1))) (β' ⟨m' + 1, by omega⟩).2 s
        have h0 : β' ⟨0, Nat.zero_lt_succ _⟩ = β₀ ⟨0, Nat.zero_lt_succ _⟩ := by
          have : (⟨0, Nat.zero_lt_succ (m' + 1)⟩ : Fin (m' + 2)) =
              (⟨0, Nat.zero_lt_succ m'⟩ : Fin (m' + 1)).castSucc := rfl
          simp only [β', this, Fin.snoc_castSucc]
        have hlast : β' ⟨m' + 1, by omega⟩ = pq := by
          have : (⟨m' + 1, by omega⟩ : Fin (m' + 2)) = Fin.last (m' + 1) := rfl
          simp only [β', this, Fin.snoc_last]
        have hprod_u : (∏ k : Fin (m' + 1),
            A.wordMatrix (r.u ⟨k.1 + 1, by omega⟩)
              (β' ⟨k.1, by omega⟩).2 (β' ⟨k.1 + 1, by omega⟩).1) =
            (∏ k : Fin m',
              A.wordMatrix (r.u ⟨k.1 + 1, by omega⟩)
                (β₀ ⟨k.1, by omega⟩).2 (β₀ ⟨k.1 + 1, by omega⟩).1) *
            A.wordMatrix (r.u (Fin.last (m' + 1)).castSucc) (β₀ ⟨m', by omega⟩).2 pq.1 := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun k _ ↦ ?_
            have h1 : (⟨k.castSucc.1, by omega⟩ : Fin (m' + 2)) =
                (⟨k.1, by omega⟩ : Fin (m' + 1)).castSucc := rfl
            have h2 : (⟨k.castSucc.1 + 1, by omega⟩ : Fin (m' + 2)) =
                (⟨k.1 + 1, by omega⟩ : Fin (m' + 1)).castSucc := rfl
            simp only [β', h1, h2, Fin.snoc_castSucc]
            rfl
          · have h1 : (⟨(Fin.last m').1, by omega⟩ : Fin (m' + 2)) =
                (⟨m', by omega⟩ : Fin (m' + 1)).castSucc := rfl
            have h2 : (⟨(Fin.last m').1 + 1, by omega⟩ : Fin (m' + 2)) = Fin.last (m' + 1) := by
              ext; simp
            simp only [β', h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
            rfl
        have hprod_v : (∏ k : Fin (m' + 2),
            (A.wordMatrix (r.v k) ^ exp k) (β' k).1 (β' k).2) =
            (∏ k : Fin (m' + 1),
              (A.wordMatrix (r.v k.castSucc) ^ exp k.castSucc) (β₀ k).1 (β₀ k).2) *
            (A.wordMatrix (r.v (Fin.last (m' + 1))) ^ exp (Fin.last (m' + 1))) pq.1 pq.2 := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun k _ ↦ ?_
            simp only [β', Fin.snoc_castSucc]
          · simp only [β', Fin.snoc_last]
        rw [h0, hlast, hprod_u, hprod_v]
        simp only [Fin.castSucc_mk, Fin.castSucc_zero]
        have hrearr : ∀ a b c d e f : S,
            ((a * b) * c) * d * e * f = ((a * (b * d)) * (c * e)) * f := fun _ _ _ _ _ _ ↦ by ring
        exact hrearr _ _ _ _ _ _

/-- Exact decomposition of `A.eval (r.pumpWordMulti exp)` over boundary profiles
`β : Fin n → Fin q × Fin q`. -/
theorem eval_pumpWordMulti_eq_sum_profiles [CommSemiring S] {q n : ℕ}
    (A : WeightedAutomaton (Fin q) α S) (r : PumpingRep α n) (exp : Fin n → ℕ) :
    A.eval (r.pumpWordMulti exp) =
      ∑ β : Fin n → Fin q × Fin q,
        outerFactorWeight A r β * ∏ k : Fin n, (A.wordMatrix (r.v k) ^ exp k) (β k).1 (β k).2 := by
  rw [WeightedAutomaton.eval_eq_dotProduct, Matrix.dotProduct_mulVec]
  simp only [dotProduct]
  simp_rw [vecMul_pumpWordMulti_eq_sum_profiles A r exp]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  by_cases hn : 0 < n
  · simp only [prefixProfileWeight, outerFactorWeight, hn, ↓reduceDIte, Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ac_rfl
  · simp only [prefixProfileWeight, outerFactorWeight, hn, ↓reduceDIte]
    have h0 : n = 0 := by omega
    subst h0
    rw [Fin.prod_univ_zero, mul_one, WeightedAutomaton.eval_eq_dotProduct,
      Matrix.dotProduct_mulVec]
    rfl

/-- The finite set `\overline{\mathrm{Run}}_\mathcal{A}(w)` of realizable boundary profiles
for a pumping representation `r`. -/
noncomputable def runAbstractions [CommSemiring S] {q n : ℕ}
    (A : WeightedAutomaton (Fin q) α S) (r : PumpingRep α n) :
    Finset (Fin n → Fin q × Fin q) := by
  classical
  exact Finset.univ.filter fun β ↦
    outerFactorWeight A r β ≠ 0 ∧ ∀ k : Fin n, A.wordMatrix (r.v k) (β k).1 (β k).2 ≠ 0

theorem mem_runAbstractions [CommSemiring S] {q n : ℕ}
    (A : WeightedAutomaton (Fin q) α S) (r : PumpingRep α n) (β : Fin n → Fin q × Fin q) :
    β ∈ runAbstractions A r ↔
      outerFactorWeight A r β ≠ 0 ∧ ∀ k : Fin n, A.wordMatrix (r.v k) (β k).1 (β k).2 ≠ 0 := by
  classical
  simp [runAbstractions]

/-- Restricting the profile sum to `runAbstractions A r` when all `v_k` are `𝔹`-idempotent. -/
theorem eval_pumpWordMulti_eq_sum_runAbstractions [CommSemiring S] {q n : ℕ}
    (A : WeightedAutomaton (Fin q) α S) (h : S →+* BoolSR)
    (hh0 : ∀ x : S, h x = 0 ↔ x = 0)
    (r : PumpingRep α n)
    (hIdem : ∀ k : Fin n, IsIdempotentElem (h.mapMatrix (A.wordMatrix (r.v k))))
    {exp : Fin n → ℕ} (hexp : ∀ k, 1 ≤ exp k) :
    A.eval (r.pumpWordMulti exp) =
      ∑ β ∈ runAbstractions A r,
        outerFactorWeight A r β * ∏ k : Fin n, (A.wordMatrix (r.v k) ^ exp k) (β k).1 (β k).2 := by
  classical
  rw [eval_pumpWordMulti_eq_sum_profiles]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun β _ hβ ↦ ?_
  rw [mem_runAbstractions] at hβ
  by_cases ho : outerFactorWeight A r β = 0
  · simp [ho]
  · have hex : ∃ k : Fin n, A.wordMatrix (r.v k) (β k).1 (β k).2 = 0 := by
      by_contra hall; push Not at hall; exact hβ ⟨ho, hall⟩
    obtain ⟨k, hk0⟩ := hex
    have hpow0 : (A.wordMatrix (r.v k) ^ exp k) (β k).1 (β k).2 = 0 := by
      rw [← hh0]
      have hmap :
          h.mapMatrix (A.wordMatrix (r.v k) ^ exp k) = h.mapMatrix (A.wordMatrix (r.v k)) := by
        rw [map_pow]; exact IsIdempotentElem.pow_eq (hIdem k) (hexp k)
      have hent := congrFun (congrFun hmap (β k).1) (β k).2
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hent
      rw [hent, hk0, map_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) hpow0, mul_zero]

/-- Shortening lemma (Section 5, L1115): every word `u` has a `𝔹`-equivalent word `u'` of length
at most `|𝔹^{q × q}|`. -/
private theorem exists_short_bool_equiv_word [CommSemiring S] {q : ℕ}
    (A : WeightedAutomaton (Fin q) α S) (h : S →+* BoolSR) (u : List α) :
    ∃ u' : List α,
      u'.length ≤ Fintype.card (Matrix (Fin q) (Fin q) BoolSR) ∧
      h.mapMatrix (A.wordMatrix u') = h.mapMatrix (A.wordMatrix u) := by
  let M := Fintype.card (Matrix (Fin q) (Fin q) BoolSR)
  suffices hmain : ∀ (len : ℕ) (w : List α), w.length = len →
      ∃ w' : List α,
        w'.length ≤ M ∧ h.mapMatrix (A.wordMatrix w') = h.mapMatrix (A.wordMatrix w) from
    hmain u.length u rfl
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro w hw
    by_cases hle : len ≤ M
    · exact ⟨w, hw.symm ▸ hle, rfl⟩
    · let f : Fin (M + 1) → Matrix (Fin q) (Fin q) BoolSR :=
        fun i ↦ h.mapMatrix (A.wordMatrix (w.take i.1))
      have hlt : Fintype.card (Matrix (Fin q) (Fin q) BoolSR) < Fintype.card (Fin (M + 1)) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨i, j, hij_ne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
      have hex_lt : ∃ a b : Fin (M + 1), a.1 < b.1 ∧ f a = f b := by
        rcases lt_or_gt_of_ne hij_ne with h1 | h2
        · exact ⟨i, j, h1, hfij⟩
        · exact ⟨j, i, h2, hfij.symm⟩
      obtain ⟨a, b, hab, hfab⟩ := hex_lt
      let w₁ := w.take a.1 ++ w.drop b.1
      have hw₁_lt : w₁.length < len := by
        have hb_le : b.1 ≤ w.length := by omega
        have ha_le : a.1 ≤ w.length := by omega
        simp only [w₁, List.length_append, List.length_take, List.length_drop,
          Nat.min_eq_left ha_le]
        omega
      have hw₁_eq : h.mapMatrix (A.wordMatrix w₁) = h.mapMatrix (A.wordMatrix w) := by
        have hsplit : w = w.take b.1 ++ w.drop b.1 := (List.take_append_drop b.1 w).symm
        calc
          h.mapMatrix (A.wordMatrix w₁)
              = h.mapMatrix (A.wordMatrix (w.take a.1)) *
                  h.mapMatrix (A.wordMatrix (w.drop b.1)) := by
                rw [WeightedAutomaton.wordMatrix_append, map_mul]
          _ = h.mapMatrix (A.wordMatrix (w.take b.1)) *
                  h.mapMatrix (A.wordMatrix (w.drop b.1)) := by
                change f a * _ = f b * _; rw [hfab]
          _ = h.mapMatrix (A.wordMatrix (w.take b.1 ++ w.drop b.1)) := by
                rw [WeightedAutomaton.wordMatrix_append, map_mul]
          _ = h.mapMatrix (A.wordMatrix w) := by rw [← hsplit]
      obtain ⟨w', hw'_le, hw'_eq⟩ := ih w₁.length hw₁_lt w₁ rfl
      exact ⟨w', hw'_le, hw'_eq.trans hw₁_eq⟩

/-- Helper: concatenate a path on `u` with a path on `v` preserving exact boundary state. -/
private theorem concat_paths [Zero S] {q : ℕ} (A : WeightedAutomaton (Fin q) α S)
    {u v : List α} {a b c : Fin q}
    {π₁ : Fin (u.length + 1) → Fin q} {π₂ : Fin (v.length + 1) → Fin q}
    (h10 : π₁ 0 = a) (h1l : π₁ (Fin.last u.length) = b) (h1P : A.IsPath u π₁)
    (h20 : π₂ 0 = b) (h2l : π₂ (Fin.last v.length) = c) (h2P : A.IsPath v π₂) :
    let π : Fin ((u ++ v).length + 1) → Fin q := fun i ↦
      if h : i.1 ≤ u.length then π₁ ⟨i.1, Nat.lt_succ_of_le h⟩
      else π₂ ⟨i.1 - u.length, by have hi := i.2; simp only [List.length_append] at hi; omega⟩
    π 0 = a ∧ π (Fin.last (u ++ v).length) = c ∧
      π ⟨u.length, by simp⟩ = b ∧ A.IsPath (u ++ v) π := by
  intro π
  have h1P' := (WeightedAutomaton.isPath_iff A u π₁).mp h1P
  have h2P' := (WeightedAutomaton.isPath_iff A v π₂).mp h2P
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [π, h10]
  · by_cases hv0 : v.length = 0
    · have h0v : (0 : Fin (v.length + 1)) = Fin.last v.length := by ext; simp [hv0]
      have hbc : b = c := by rw [← h20, h0v, h2l]
      have hle : (Fin.last (u ++ v).length).1 ≤ u.length := by simp [hv0]
      simp only [π, hle, ↓reduceDIte]
      have hidx : (⟨(Fin.last (u ++ v).length).1, Nat.lt_succ_of_le hle⟩ : Fin (u.length + 1)) =
          Fin.last u.length := by ext; simp [hv0]
      rw [hidx, h1l, hbc]
    · have hgt : ¬ (Fin.last (u ++ v).length).1 ≤ u.length := by
        simp only [Fin.val_last, List.length_append]; omega
      simp only [π, hgt, ↓reduceDIte]
      have hidx : (⟨(Fin.last (u ++ v).length).1 - u.length, by simp⟩ :
          Fin (v.length + 1)) = Fin.last v.length := by ext; simp
      rw [hidx, h2l]
  · simp only [π, le_rfl, ↓reduceDIte]; exact h1l
  · rw [WeightedAutomaton.isPath_iff]
    intro i
    by_cases hlt : i.1 < u.length
    · have hget : (u ++ v).get i = u.get ⟨i.1, hlt⟩ := by
        simp [List.getElem_append_left hlt]
      have hc : i.castSucc.1 ≤ u.length := by simp; omega
      have hs : i.succ.1 ≤ u.length := by simp; omega
      rw [hget]
      simp only [π, hc, hs, ↓reduceDIte]
      exact h1P' ⟨i.1, hlt⟩
    · have hge : u.length ≤ i.1 := by omega
      have hsub : i.1 - u.length < v.length := by have := i.2; simp at this; omega
      have hget : (u ++ v).get i = v.get ⟨i.1 - u.length, hsub⟩ := by
        simp [List.getElem_append_right hge]
      rw [hget]
      have hs : ¬ i.succ.1 ≤ u.length := by simp; omega
      by_cases heq : i.1 = u.length
      · have hc : i.castSucc.1 ≤ u.length := by simp; omega
        simp only [π, hc, hs, ↓reduceDIte]
        have hidx1 : (⟨i.castSucc.1, Nat.lt_succ_of_le hc⟩ : Fin (u.length + 1)) =
            Fin.last u.length := by ext; simp [heq]
        have hidx2 : (⟨i.succ.1 - u.length, by simp; omega⟩ : Fin (v.length + 1)) =
            (⟨i.1 - u.length, hsub⟩ : Fin v.length).succ := by ext; simp; omega
        have hidx0 : (⟨i.1 - u.length, hsub⟩ : Fin v.length).castSucc = 0 := by ext; simp [heq]
        rw [hidx1, h1l, ← h20, ← hidx0, hidx2]
        exact h2P' ⟨i.1 - u.length, hsub⟩
      · have hc : ¬ i.castSucc.1 ≤ u.length := by simp; omega
        simp only [π, hc, hs, ↓reduceDIte]
        have hidx1 : (⟨i.castSucc.1 - u.length, by simp; omega⟩ : Fin (v.length + 1)) =
            (⟨i.1 - u.length, hsub⟩ : Fin v.length).castSucc := by ext; simp
        have hidx2 : (⟨i.succ.1 - u.length, by simp; omega⟩ : Fin (v.length + 1)) =
            (⟨i.1 - u.length, hsub⟩ : Fin v.length).succ := by ext; simp; omega
        rw [hidx1, hidx2]
        exact h2P' ⟨i.1 - u.length, hsub⟩

/-- Core injection from `runAbstractions A r` into `A.acceptingRuns (assemble u' r.v)` whenever
each `u' k` preserves reachability of `r.u k`. -/
private theorem card_runAbstractions_le_acceptingRuns_of_equiv [CommSemiring S] {q n : ℕ}
    (A : WeightedAutomaton (Fin q) α S)
    (hPath : ∀ (w : List α) (a b : Fin q), A.wordMatrix w a b ≠ 0 ↔ A.HasPath w a b)
    (r : PumpingRep α n) (u' : Fin (n + 1) → List α)
    (hu'_path : ∀ (k : Fin (n + 1)) (a b : Fin q),
      A.wordMatrix (r.u k) a b ≠ 0 → A.HasPath (u' k) a b) :
    (runAbstractions A r).card ≤ (A.acceptingRuns (PumpingRep.assemble u' r.v)).card := by
  classical
  cases n with
  | zero =>
    by_cases hne : (runAbstractions A r).Nonempty
    · obtain ⟨β, hβ⟩ := hne
      rw [mem_runAbstractions] at hβ
      have heval_ne : A.eval (r.u 0) ≠ 0 := by simpa [outerFactorWeight] using hβ.1
      have hacc_ne : (A.acceptingRuns (u' 0)).Nonempty := by
        rw [WeightedAutomaton.eval_eq_dotProduct] at heval_ne
        have hex : ∃ p₀ q₀ : Fin q,
            A.init p₀ ≠ 0 ∧ A.wordMatrix (r.u 0) p₀ q₀ ≠ 0 ∧ A.final q₀ ≠ 0 := by
          by_contra hall; push Not at hall
          apply heval_ne
          refine Finset.sum_eq_zero fun p₀ _ ↦ ?_
          by_cases hI : A.init p₀ = 0
          · simp [hI]
          · simp only [Matrix.mulVec, dotProduct]
            rw [Finset.sum_eq_zero, mul_zero]
            intro q₀ _
            by_cases hM : A.wordMatrix (r.u 0) p₀ q₀ = 0
            · simp [hM]
            · simp [hall p₀ q₀ hI hM]
        obtain ⟨p₀, q₀, hI, hM, hF⟩ := hex
        obtain ⟨π, h0, hl, hP⟩ :=
          (WeightedAutomaton.hasPath_iff A (u' 0) p₀ q₀).mp (hu'_path 0 p₀ q₀ hM)
        exact ⟨π, (WeightedAutomaton.mem_acceptingRuns _ _ _).mpr
          ((WeightedAutomaton.isAcceptingRun_iff _ _ _).mpr ⟨h0.symm ▸ hI, hP, hl.symm ▸ hF⟩)⟩
      rw [PumpingRep.assemble_zero]
      have hcard1 : (runAbstractions A r).card ≤ 1 := by
        have hle := Finset.card_le_univ (runAbstractions A r)
        simpa using hle
      exact le_trans hcard1 (Finset.card_pos.mpr hacc_ne)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  | succ m =>
    have hchain : ∀ (t : ℕ) (uu : Fin (t + 1) → List α) (vv : Fin t → List α)
        (p₀ q₀ : Fin q) (β : Fin t → Fin q × Fin q),
        (∀ k : Fin t, A.HasPath (vv k) (β k).1 (β k).2) →
        (∀ k : Fin (t + 1),
          A.HasPath (uu k)
            (if h1 : 0 < k.1 then (β ⟨k.1 - 1, by omega⟩).2 else p₀)
            (if h2 : k.1 < t then (β ⟨k.1, h2⟩).1 else q₀)) →
        ∃ π : Fin ((PumpingRep.assemble uu vv).length + 1) → Fin q,
          π 0 = p₀ ∧ π (Fin.last (PumpingRep.assemble uu vv).length) = q₀ ∧
          A.IsPath (PumpingRep.assemble uu vv) π ∧
          ∀ k : Fin t,
            let posL := (PumpingRep.assemble (fun j : Fin (k.1 + 1) ↦ uu ⟨j.1, by omega⟩)
              (fun j : Fin k.1 ↦ vv ⟨j.1, by omega⟩)).length
            ∃ (hL : posL < (PumpingRep.assemble uu vv).length + 1)
              (hR : posL + (vv k).length < (PumpingRep.assemble uu vv).length + 1),
              π ⟨posL, hL⟩ = (β k).1 ∧ π ⟨posL + (vv k).length, hR⟩ = (β k).2 := by
      intro t
      induction t with
      | zero =>
        intro uu vv p₀ q₀ β _ huP
        have hasm : PumpingRep.assemble uu vv = uu 0 := PumpingRep.assemble_zero uu vv
        rw [hasm]
        have h0 := huP 0
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte] at h0
        obtain ⟨π, h0', hl', hP'⟩ := (WeightedAutomaton.hasPath_iff A (uu 0) p₀ q₀).mp h0
        exact ⟨π, h0', hl', hP', fun k ↦ Fin.elim0 k⟩
      | succ t ih =>
        intro uu vv p₀ q₀ β hvP huP
        let uu0 : Fin (t + 1) → List α := fun k ↦ uu k.castSucc
        let vv0 : Fin t → List α := fun k ↦ vv k.castSucc
        let β0 : Fin t → Fin q × Fin q := fun k ↦ β k.castSucc
        have huP0 : ∀ k : Fin (t + 1),
            A.HasPath (uu0 k)
              (if h1 : 0 < k.1 then (β0 ⟨k.1 - 1, by omega⟩).2 else p₀)
              (if h2 : k.1 < t then (β0 ⟨k.1, h2⟩).1 else (β (Fin.last t)).1) := by
          intro k
          have hk := huP k.castSucc
          simp only [Fin.val_castSucc] at hk
          have hlt : k.1 < t + 1 := k.2
          simp only [hlt, ↓reduceDIte] at hk
          by_cases hkt : k.1 < t
          · simpa [uu0, β0, hkt] using hk
          · have hkeq : k.1 = t := by omega
            have hfin : (⟨k.1, k.2⟩ : Fin (t + 1)) = Fin.last t := Fin.ext hkeq
            simpa [uu0, β0, hkt, hfin] using hk
        obtain ⟨π0, hπ0_0, hπ0_l, hπ0_P, hπ0_bd⟩ :=
          ih uu0 vv0 p₀ (β (Fin.last t)).1 β0 (fun k ↦ hvP k.castSucc) huP0
        obtain ⟨πv, hπv_0, hπv_l, hπv_P⟩ :=
          (WeightedAutomaton.hasPath_iff A (vv (Fin.last t)) _ _).mp (hvP (Fin.last t))
        have hu_last : A.HasPath (uu (Fin.last (t + 1))) (β (Fin.last t)).2 q₀ := by
          have hk := huP (Fin.last (t + 1))
          simp only [Fin.val_last, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel,
            lt_self_iff_false] at hk
          exact hk
        obtain ⟨πu, hπu_0, hπu_l, hπu_P⟩ :=
          (WeightedAutomaton.hasPath_iff A (uu (Fin.last (t + 1))) _ _).mp hu_last
        have hasm_eq : PumpingRep.assemble uu vv =
            PumpingRep.assemble uu0 vv0 ++ vv (Fin.last t) ++ uu (Fin.last (t + 1)) :=
          PumpingRep.assemble_succ uu vv
        have hcat1 := concat_paths A hπ0_0 hπ0_l hπ0_P hπv_0 hπv_l hπv_P
        set π1 := fun i : Fin ((PumpingRep.assemble uu0 vv0 ++ vv (Fin.last t)).length + 1) ↦
          if h : i.1 ≤ (PumpingRep.assemble uu0 vv0).length then
            π0 ⟨i.1, Nat.lt_succ_of_le h⟩
          else
            πv ⟨i.1 - (PumpingRep.assemble uu0 vv0).length,
              by have hi := i.2; simp only [List.length_append] at hi; omega⟩
        have hcat2 := concat_paths A hcat1.1 hcat1.2.1 hcat1.2.2.2 hπu_0 hπu_l hπu_P
        set π2 := fun i : Fin (((PumpingRep.assemble uu0 vv0 ++ vv (Fin.last t)) ++
              uu (Fin.last (t + 1))).length + 1) ↦
          if h : i.1 ≤ (PumpingRep.assemble uu0 vv0 ++ vv (Fin.last t)).length then
            π1 ⟨i.1, Nat.lt_succ_of_le h⟩
          else
            πu ⟨i.1 - (PumpingRep.assemble uu0 vv0 ++ vv (Fin.last t)).length,
              by have hi := i.2; simp only [List.length_append] at hi ⊢; omega⟩
        rw [hasm_eq]
        refine ⟨π2, hcat2.1, hcat2.2.1, hcat2.2.2.2, fun k ↦ ?_⟩
        refine Fin.lastCases ?_ ?_ k
        · dsimp only
          have hpos_eq :
              (PumpingRep.assemble (fun j : Fin ((Fin.last t).1 + 1) ↦ uu ⟨j.1, by omega⟩)
                (fun j : Fin (Fin.last t).1 ↦ vv ⟨j.1, by omega⟩)).length =
              (PumpingRep.assemble uu0 vv0).length := rfl
          rw [hpos_eq]
          refine ⟨by simp, by simp, ?_, ?_⟩
          · have h1 : (PumpingRep.assemble uu0 vv0).length ≤
                (PumpingRep.assemble uu0 vv0 ++ vv (Fin.last t)).length := by simp
            simp only [π2, h1, ↓reduceDIte, π1, le_rfl]
            exact hπ0_l
          · have h1 : (PumpingRep.assemble uu0 vv0).length + (vv (Fin.last t)).length =
                (PumpingRep.assemble uu0 vv0 ++ vv (Fin.last t)).length := by simp
            simp only [h1]
            exact hcat2.2.2.1
        · intro j
          dsimp only
          obtain ⟨hL0, hR0, hbdL, hbdR⟩ := hπ0_bd j
          have hpos_eq :
              (PumpingRep.assemble (fun i : Fin (j.castSucc.1 + 1) ↦ uu ⟨i.1, by omega⟩)
                (fun i : Fin j.castSucc.1 ↦ vv ⟨i.1, by omega⟩)).length =
              (PumpingRep.assemble (fun i : Fin (j.1 + 1) ↦ uu0 ⟨i.1, by omega⟩)
                (fun i : Fin j.1 ↦ vv0 ⟨i.1, by omega⟩)).length := rfl
          have hL_le : (PumpingRep.assemble (fun i : Fin (j.1 + 1) ↦ uu0 ⟨i.1, by omega⟩)
              (fun i : Fin j.1 ↦ vv0 ⟨i.1, by omega⟩)).length ≤
              (PumpingRep.assemble uu0 vv0).length := by omega
          have hR_le : (PumpingRep.assemble (fun i : Fin (j.1 + 1) ↦ uu0 ⟨i.1, by omega⟩)
              (fun i : Fin j.1 ↦ vv0 ⟨i.1, by omega⟩)).length + (vv j.castSucc).length ≤
              (PumpingRep.assemble uu0 vv0).length := by
            have hR0' : (PumpingRep.assemble (fun i : Fin (j.1 + 1) ↦ uu0 ⟨i.1, by omega⟩)
                (fun i : Fin j.1 ↦ vv0 ⟨i.1, by omega⟩)).length + (vv j.castSucc).length <
                (PumpingRep.assemble uu0 vv0).length + 1 := hR0
            omega
          rw [hpos_eq]
          refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
          · have h2 : (PumpingRep.assemble (fun i : Fin (j.1 + 1) ↦ uu0 ⟨i.1, by omega⟩)
                (fun i : Fin j.1 ↦ vv0 ⟨i.1, by omega⟩)).length ≤
                (PumpingRep.assemble uu0 vv0 ++ vv (Fin.last t)).length := by simp; omega
            simp only [π2, h2, ↓reduceDIte, π1, hL_le]
            exact hbdL
          · have h2 : (PumpingRep.assemble (fun i : Fin (j.1 + 1) ↦ uu0 ⟨i.1, by omega⟩)
                (fun i : Fin j.1 ↦ vv0 ⟨i.1, by omega⟩)).length + (vv j.castSucc).length ≤
                (PumpingRep.assemble uu0 vv0 ++ vv (Fin.last t)).length := by simp; omega
            simp only [π2, h2, ↓reduceDIte, π1, hR_le]
            exact hbdR
    have hbuild : ∀ β ∈ runAbstractions A r,
        ∃ π ∈ A.acceptingRuns (PumpingRep.assemble u' r.v), ∀ k : Fin (m + 1),
          let posL := (PumpingRep.assemble (fun j : Fin (k.1 + 1) ↦ u' ⟨j.1, by omega⟩)
            (fun j : Fin k.1 ↦ r.v ⟨j.1, by omega⟩)).length
          ∃ (hL : posL < (PumpingRep.assemble u' r.v).length + 1)
            (hR : posL + (r.v k).length < (PumpingRep.assemble u' r.v).length + 1),
            π ⟨posL, hL⟩ = (β k).1 ∧ π ⟨posL + (r.v k).length, hR⟩ = (β k).2 := by
      intro β hβ
      obtain ⟨houter, hvk⟩ := (mem_runAbstractions A r β).mp hβ
      rw [outerFactorWeight_eq_of_pos (Nat.zero_lt_succ m)] at houter
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at houter
      have h1_ne :
          (Matrix.vecMul A.init (A.wordMatrix (r.u 0))) (β ⟨0, Nat.zero_lt_succ m⟩).1 ≠ 0 :=
        fun h0 ↦ houter (by rw [h0, zero_mul, zero_mul])
      have h2_ne : (∏ k : Fin m, A.wordMatrix (r.u ⟨k.1 + 1, by omega⟩)
          (β ⟨k.1, by omega⟩).2 (β ⟨k.1 + 1, by omega⟩).1) ≠ 0 :=
        fun h0 ↦ houter (mul_eq_zero_of_left (mul_eq_zero_of_right _ h0) _)
      have h3_ne : ((A.wordMatrix (r.u (Fin.last (m + 1)))).mulVec A.final)
          (β ⟨m, by omega⟩).2 ≠ 0 :=
        fun h0 ↦ houter (by rw [h0, mul_zero])
      have hp0_ex : ∃ p₀ : Fin q, A.init p₀ ≠ 0 ∧
          A.wordMatrix (r.u 0) p₀ (β ⟨0, Nat.zero_lt_succ m⟩).1 ≠ 0 := by
        by_contra hall; push Not at hall
        apply h1_ne
        simp only [Matrix.vecMul, dotProduct]
        refine Finset.sum_eq_zero fun p₀ _ ↦ ?_
        by_cases hI : A.init p₀ = 0
        · rw [hI, zero_mul]
        · rw [hall p₀ hI, mul_zero]
      obtain ⟨p₀, hp₀I, hp₀M⟩ := hp0_ex
      have hq0_ex : ∃ q₀ : Fin q,
          A.wordMatrix (r.u (Fin.last (m + 1))) (β ⟨m, by omega⟩).2 q₀ ≠ 0 ∧ A.final q₀ ≠ 0 := by
        by_contra hall; push Not at hall
        apply h3_ne
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun q₀ _ ↦ ?_
        by_cases hM : A.wordMatrix (r.u (Fin.last (m + 1))) (β ⟨m, by omega⟩).2 q₀ = 0
        · simp [hM]
        · simp [hall q₀ hM]
      obtain ⟨q₀, hq₀M, hq₀F⟩ := hq0_ex
      have hmid_ne : ∀ k : Fin m,
          A.wordMatrix (r.u ⟨k.1 + 1, by omega⟩)
            (β ⟨k.1, by omega⟩).2 (β ⟨k.1 + 1, by omega⟩).1 ≠ 0 := fun k hk0 ↦
        h2_ne (Finset.prod_eq_zero (Finset.mem_univ k) hk0)
      have huP : ∀ k : Fin (m + 2),
          A.HasPath (u' k)
            (if h1 : 0 < k.1 then (β ⟨k.1 - 1, by omega⟩).2 else p₀)
            (if h2 : k.1 < m + 1 then (β ⟨k.1, h2⟩).1 else q₀) := by
        intro k
        by_cases h0 : k.1 = 0
        · have hk0 : k = 0 := Fin.ext h0
          subst hk0
          simp only [Fin.val_zero, lt_self_iff_false, Nat.zero_lt_succ, ↓reduceDIte]
          exact hu'_path 0 p₀ _ hp₀M
        · by_cases hlt : k.1 < m + 1
          · have hpos : 0 < k.1 := by omega
            simp only [hpos, hlt, ↓reduceDIte]
            have hmid := hmid_ne ⟨k.1 - 1, by omega⟩
            have hk_eq : (⟨k.1 - 1 + 1, by omega⟩ : Fin (m + 2)) = k :=
              Fin.ext (by dsimp only; omega)
            have hk_eq2 : (⟨k.1 - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨k.1, hlt⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hk_eq, hk_eq2] at hmid
            exact hu'_path k _ _ hmid
          · have hpos : 0 < k.1 := by omega
            have hkl : k = Fin.last (m + 1) := Fin.ext (by simp; omega)
            subst hkl
            simp only [Fin.val_last, Nat.zero_lt_succ, lt_self_iff_false, ↓reduceDIte,
              Nat.add_sub_cancel]
            exact hu'_path (Fin.last (m + 1)) _ q₀ hq₀M
      obtain ⟨π, hπ0, hπl, hπP, hπbd⟩ :=
        hchain (m + 1) u' r.v p₀ q₀ β (fun k ↦ (hPath (r.v k) _ _).mp (hvk k)) huP
      refine ⟨π, ?_, hπbd⟩
      rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff]
      exact ⟨hπ0.symm ▸ hp₀I, hπP, hπl.symm ▸ hq₀F⟩
    choose mkRun hmk_acc hmk_bd using hbuild
    refine Finset.card_le_card_of_injOn
      (fun β ↦ if hβ : β ∈ runAbstractions A r then mkRun β hβ
        else fun _ ↦ ⟨0, by have := (β 0).1.2; omega⟩)
      ?_ ?_
    · intro β hβ
      rw [Finset.mem_coe] at hβ ⊢
      simp only [hβ, ↓reduceDIte]
      exact hmk_acc β hβ
    · intro β₁ hβ₁ β₂ hβ₂ heq
      simp only [Finset.mem_coe] at hβ₁ hβ₂
      simp only [hβ₁, hβ₂, ↓reduceDIte] at heq
      funext k
      obtain ⟨hL1, hR1, h1L, h1R⟩ := hmk_bd β₁ hβ₁ k
      obtain ⟨hL2, hR2, h2L, h2R⟩ := hmk_bd β₂ hβ₂ k
      refine Prod.ext ?_ ?_
      · rw [← h1L, ← h2L, heq]
      · rw [← h1R, ← h2R, heq]

/-- Direct ambiguity bound: `|runAbstractions A r| ≤ |(A.acceptingRuns r.word)|`. -/
theorem card_runAbstractions_le_acceptingRuns [CommSemiring S] {q n : ℕ}
    (A : WeightedAutomaton (Fin q) α S)
    (hPath : ∀ (w : List α) (a b : Fin q), A.wordMatrix w a b ≠ 0 ↔ A.HasPath w a b)
    (r : PumpingRep α n) :
    (runAbstractions A r).card ≤ (A.acceptingRuns r.word).card := by
  rw [PumpingRep.word_eq_assemble]
  exact card_runAbstractions_le_acceptingRuns_of_equiv A hPath r r.u
    (fun k a b hne ↦ (hPath (r.u k) a b).mp hne)

/-- **Polynomial Bound on Run Abstractions (Section 5, L1111–1118)**:
If `A` is polynomially ambiguous (bounded by `R`) over a semiring `S` admitting a zero-reflecting
Boolean abstraction `h : S →+* BoolSR` whose word-matrix nonvanishing coincides with `HasPath`,
then for any `N : ℕ` there exists a polynomial `P : Polynomial ℕ` (depending only on `A` and `N`)
such that every `n`-pumping representation `r` with `∀ k, (r.v k).length ≤ N` satisfies
`(runAbstractions A r).card ≤ P.eval n`. -/
theorem card_runAbstractions_le_poly [CommSemiring S] {q : ℕ}
    (A : WeightedAutomaton (Fin q) α S) (hPA : A.IsPolynomiallyAmbiguous)
    (h : S →+* BoolSR) (hh0 : ∀ x : S, h x = 0 ↔ x = 0)
    (hPath : ∀ (w : List α) (a b : Fin q), A.wordMatrix w a b ≠ 0 ↔ A.HasPath w a b)
    (N : ℕ) :
    ∃ P : Polynomial ℕ, ∀ {n : ℕ} (r : PumpingRep α n),
      (∀ k : Fin n, (r.v k).length ≤ N) → (runAbstractions A r).card ≤ P.eval n := by
  classical
  obtain ⟨R, hR⟩ := (WeightedAutomaton.isPolynomiallyAmbiguous_iff A).mp hPA
  let M := Fintype.card (Matrix (Fin q) (Fin q) BoolSR)
  let P : Polynomial ℕ := R.comp (Polynomial.C (N + M) * (Polynomial.X + 1))
  refine ⟨P, fun {n} r hrN ↦ ?_⟩
  have hP_eval : P.eval n = R.eval ((N + M) * (n + 1)) := by
    simp [P, Polynomial.eval_comp]
  rw [hP_eval]
  have hshort : ∀ k : Fin (n + 1), ∃ u' : List α,
      u'.length ≤ M ∧ h.mapMatrix (A.wordMatrix u') = h.mapMatrix (A.wordMatrix (r.u k)) :=
    fun k ↦ exists_short_bool_equiv_word A h (r.u k)
  choose u' hu'_len hu'_eq using hshort
  have hu'_path : ∀ (k : Fin (n + 1)) (a b : Fin q),
      A.wordMatrix (r.u k) a b ≠ 0 → A.HasPath (u' k) a b := by
    intro k a b hne
    rw [← hPath]
    intro h0
    apply hne
    rw [← hh0]
    have hent := congrFun (congrFun (hu'_eq k) a) b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hent
    rw [← hent, h0, map_zero]
  have hr'_len : (PumpingRep.assemble u' r.v).length ≤ (N + M) * (n + 1) := by
    rw [PumpingRep.length_assemble u' r.v]
    have hu_sum : ∑ k : Fin (n + 1), (u' k).length ≤ (n + 1) * M := by
      calc
        ∑ k : Fin (n + 1), (u' k).length ≤ ∑ _k : Fin (n + 1), M :=
          Finset.sum_le_sum fun k _ ↦ hu'_len k
        _ = (n + 1) * M := by simp
    have hv_sum : ∑ k : Fin n, (r.v k).length ≤ n * N := by
      calc
        ∑ k : Fin n, (r.v k).length ≤ ∑ _k : Fin n, N :=
          Finset.sum_le_sum fun k _ ↦ hrN k
        _ = n * N := by simp
    nlinarith
  have hR_mono : R.eval (PumpingRep.assemble u' r.v).length ≤ R.eval ((N + M) * (n + 1)) := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr'_len i)
  exact le_trans (card_runAbstractions_le_acceptingRuns_of_equiv A hPath r u' hu'_path)
    (le_trans (hR _) hR_mono)

end RunAbstractions

end Papers.arxiv_2001_06272
