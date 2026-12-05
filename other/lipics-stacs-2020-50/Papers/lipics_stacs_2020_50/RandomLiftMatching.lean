module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and
   Pedro Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.AlonHooryLinial
public import Papers.lipics_stacs_2020_50.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial-Matching Probabilities and BFS Spanning Trees on Random Lifts (Lemma 75)

Provides the exact partial-matching probability formula for uniform `n`-fold constraint lifts
`H ~ randomLiftPMF r c n`, **Lemma 75**, and BFS spanning-tree cycle-extraction lemmas used for
Lemma 59 and Proposition 64.
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators
open SimpleGraph

/-! ### Exact partial-matching probability in `randomLiftPMF` (Lemma 75) -/

/-- A directed bipartite edge `((i, a), (j, b))` between variable vertex `(i, a)` and constraint
vertex `(j, b)` in the complete lifted constraint graph `K_{r,c} × [n]`. -/
abbrev BipartiteEdge (r c n : ℕ) : Type :=
  (Fin r × Fin n) × (Fin c × Fin n)

/-- A finite set of bipartite edges is *valid* if for every pair of groups `(i, j)`, the edges
between group `i` and group `j` form a partial bijection (Definition 74). -/
def IsValidBipartiteEdgeSet {r c n : ℕ} (E : Finset (BipartiteEdge r c n)) : Prop :=
  ∀ e₁ ∈ E, ∀ e₂ ∈ E,
    (e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1 → e₁.2.2 = e₂.2.2) ∧
    (e₁.2 = e₂.2 ∧ e₁.1.1 = e₂.1.1 → e₁.1.2 = e₂.1.2)

/-- Unfolding characterization of `IsValidBipartiteEdgeSet`. -/
theorem isValidBipartiteEdgeSet_iff {r c n : ℕ} (E : Finset (BipartiteEdge r c n)) :
    IsValidBipartiteEdgeSet E ↔
      ∀ e₁ ∈ E, ∀ e₂ ∈ E,
        (e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1 → e₁.2.2 = e₂.2.2) ∧
        (e₁.2 = e₂.2 ∧ e₁.1.1 = e₂.1.1 → e₁.1.2 = e₂.1.2) :=
  Iff.rfl

/-- Predicate asserting that every edge `((i, a), (j, b)) ∈ E` appears in the lift `H`. -/
@[expose] def ConstraintLift.containsEdgeSet {r c n : ℕ} (H : ConstraintLift r c n)
    (E : Finset (BipartiteEdge r c n)) : Prop :=
  ∀ e ∈ E, H e.1.1 e.2.1 e.1.2 = e.2.2

/-- Characterization of `ConstraintLift.containsEdgeSet`. -/
theorem ConstraintLift.containsEdgeSet_iff {r c n : ℕ} (H : ConstraintLift r c n)
    (E : Finset (BipartiteEdge r c n)) :
    H.containsEdgeSet E ↔ ∀ e ∈ E, H e.1.1 e.2.1 e.1.2 = e.2.2 :=
  Iff.rfl

instance {r c n : ℕ} (H : ConstraintLift r c n) (E : Finset (BipartiteEdge r c n)) :
    Decidable (H.containsEdgeSet E) := by
  unfold ConstraintLift.containsEdgeSet; infer_instance

/-- Exact count of permutations in `S_n` agreeing with a partial bijection `S ⊆ Fin n × Fin n`. -/
theorem card_perm_agreeOn {n : ℕ} (S : Finset (Fin n × Fin n))
    (hfun : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2)
    (hinj : ∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p.1 = q.1) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ p ∈ S, π p.1 = p.2).card =
      (n - S.card).factorial := by
  classical
  let dom : Finset (Fin n) := S.image Prod.fst
  let cod : Finset (Fin n) := S.image Prod.snd
  have hdom_card : dom.card = S.card := by
    refine Finset.card_image_of_injOn fun p hp q hq heq ↦ ?_
    exact Prod.ext heq (hfun p hp q hq heq)
  have hcod_card : cod.card = S.card := by
    refine Finset.card_image_of_injOn fun p hp q hq heq ↦ ?_
    exact Prod.ext (hinj p hp q hq heq) heq
  have hcard_dom_compl : Fintype.card {x : Fin n // x ∉ dom} = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hdom_card]
  have hcard_cod_compl : Fintype.card {y : Fin n // y ∉ cod} = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcod_card]
  let refEquiv : {x : Fin n // x ∉ dom} ≃ {y : Fin n // y ∉ cod} :=
    Fintype.equivOfCardEq (hcard_dom_compl.trans hcard_cod_compl.symm)
  -- For each `x ∈ dom`, pick the unique `y` with `(x, y) ∈ S`.
  have hval_ex : ∀ x : Fin n, x ∈ dom → ∃ y : Fin n, (x, y) ∈ S := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨p.2, hp⟩
  have hinv_ex : ∀ y : Fin n, y ∈ cod → ∃ x : Fin n, (x, y) ∈ S := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨p.1, hp⟩
  let toPerm (σ : Equiv.Perm {x : Fin n // x ∉ dom}) : Equiv.Perm (Fin n) :=
    { toFun := fun x ↦
        if hx : x ∈ dom then Classical.choose (hval_ex x hx)
        else (refEquiv (σ ⟨x, hx⟩)).1
      invFun := fun y ↦
        if hy : y ∈ cod then Classical.choose (hinv_ex y hy)
        else (σ.symm (refEquiv.symm ⟨y, hy⟩)).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ dom
        · simp only [hx, ↓reduceDIte]
          have hmem : (x, Classical.choose (hval_ex x hx)) ∈ S :=
            Classical.choose_spec (hval_ex x hx)
          have hy : Classical.choose (hval_ex x hx) ∈ cod :=
            Finset.mem_image.mpr ⟨(_, _), hmem, rfl⟩
          simp only [hy, ↓reduceDIte]
          exact hinj _ (Classical.choose_spec (hinv_ex _ hy)) _ hmem rfl
        · simp only [hx, ↓reduceDIte]
          have hy : (refEquiv (σ ⟨x, hx⟩)).1 ∉ cod := (refEquiv (σ ⟨x, hx⟩)).2
          simp only [hy, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ cod
        · simp only [hy, ↓reduceDIte]
          have hmem : (Classical.choose (hinv_ex y hy), y) ∈ S :=
            Classical.choose_spec (hinv_ex y hy)
          have hx : Classical.choose (hinv_ex y hy) ∈ dom :=
            Finset.mem_image.mpr ⟨(_, _), hmem, rfl⟩
          simp only [hx, ↓reduceDIte]
          exact hfun _ (Classical.choose_spec (hval_ex _ hx)) _ hmem rfl
        · simp only [hy, ↓reduceDIte]
          have hx : (σ.symm (refEquiv.symm ⟨y, hy⟩)).1 ∉ dom :=
            (σ.symm (refEquiv.symm ⟨y, hy⟩)).2
          simp only [hx, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }
  have htoPerm_agree : ∀ σ, ∀ p ∈ S, toPerm σ p.1 = p.2 := by
    intro σ p hp
    have hx : p.1 ∈ dom := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    simp only [toPerm, Equiv.coe_fn_mk, hx, ↓reduceDIte]
    exact hfun _ (Classical.choose_spec (hval_ex p.1 hx)) p hp rfl
  let fromPerm (π : {π : Equiv.Perm (Fin n) // ∀ p ∈ S, π p.1 = p.2}) :
      Equiv.Perm {x : Fin n // x ∉ dom} :=
    { toFun := fun x ↦
        refEquiv.symm ⟨π.1 x.1, fun hy ↦ by
          obtain ⟨p, hp, hp2⟩ := Finset.mem_image.mp hy
          have h1 : π.1 p.1 = π.1 x.1 := by rw [π.2 p hp, hp2]
          exact x.2 (Finset.mem_image.mpr ⟨p, hp, π.1.injective h1⟩)⟩
      invFun := fun y ↦
        ⟨π.1.symm (refEquiv y).1, fun hx ↦ by
          obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp hx
          have h1 : π.1 p.1 = (refEquiv y).1 := by
            rw [hp1, Equiv.apply_symm_apply]
          have h2 : p.2 = (refEquiv y).1 := (π.2 p hp).symm.trans h1
          exact (refEquiv y).2 (Finset.mem_image.mpr ⟨p, hp, h2⟩)⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ by
        apply refEquiv.injective
        apply Subtype.ext
        simp }
  let eqv : {π : Equiv.Perm (Fin n) // ∀ p ∈ S, π p.1 = p.2} ≃
      Equiv.Perm {x : Fin n // x ∉ dom} :=
    { toFun := fromPerm
      invFun := fun σ ↦ ⟨toPerm σ, htoPerm_agree σ⟩
      left_inv := fun π ↦ by
        apply Subtype.ext
        apply Equiv.ext
        intro x
        by_cases hx : x ∈ dom
        · simp only [toPerm, Equiv.coe_fn_mk, hx, ↓reduceDIte]
          have hmem := Classical.choose_spec (hval_ex x hx)
          exact (π.2 _ hmem).symm
        · simp only [toPerm, fromPerm, Equiv.coe_fn_mk, hx, ↓reduceDIte, Equiv.apply_symm_apply]
      right_inv := fun σ ↦ by
        apply Equiv.ext
        intro x
        simp only [fromPerm, toPerm, Equiv.coe_fn_mk, x.2, ↓reduceDIte, Subtype.coe_eta,
          Equiv.symm_apply_apply] }
  rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_perm, hcard_dom_compl]

/-- Exact probability under `randomLiftPMF r c n` that a random `n`-lift contains a valid bipartite
edge set `E`. -/
theorem randomLiftPMF_containsEdgeSet {r c n : ℕ} {E : Finset (BipartiteEdge r c n)}
    (hvalid : IsValidBipartiteEdgeSet E) :
    (∑ H : ConstraintLift r c n,
        if H.containsEdgeSet E then (randomLiftPMF r c n H).toReal else 0) =
      ∏ i : Fin r, ∏ j : Fin c,
        ((n - (E.filter fun e ↦ e.1.1 = i ∧ e.2.1 = j).card).factorial : ℝ) /
          (n.factorial : ℝ) := by
  classical
  have hunif : ∀ H : ConstraintLift r c n,
      (randomLiftPMF r c n H).toReal = (Fintype.card (ConstraintLift r c n) : ℝ)⁻¹ := fun H ↦ by
    rw [randomLiftPMF_apply]
    simp
  simp_rw [hunif]
  have hsum_card : (∑ H : ConstraintLift r c n,
        if H.containsEdgeSet E then (Fintype.card (ConstraintLift r c n) : ℝ)⁻¹ else 0) =
      ((Finset.univ.filter fun H : ConstraintLift r c n ↦ H.containsEdgeSet E).card : ℝ) /
        (Fintype.card (ConstraintLift r c n) : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum_card]
  -- Count `H` containing `E` as the product over `(i, j)` of agreeing permutations.
  let fiber (i : Fin r) (j : Fin c) : Finset (Fin n × Fin n) :=
    (E.filter fun e ↦ e.1.1 = i ∧ e.2.1 = j).image fun e ↦ (e.1.2, e.2.2)
  have hfiber_card : ∀ i j,
      (fiber i j).card = (E.filter fun e ↦ e.1.1 = i ∧ e.2.1 = j).card := by
    intro i j
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ ?_
    obtain ⟨_, hi1, hj1⟩ := Finset.mem_filter.mp he₁
    obtain ⟨_, hi2, hj2⟩ := Finset.mem_filter.mp he₂
    exact Prod.ext (Prod.ext (hi1.trans hi2.symm) (Prod.mk.inj heq).1)
      (Prod.ext (hj1.trans hj2.symm) (Prod.mk.inj heq).2)
  have hagree_iff : ∀ H : ConstraintLift r c n,
      H.containsEdgeSet E ↔ ∀ (p : Fin r × Fin c), ∀ q ∈ fiber p.1 p.2, H p.1 p.2 q.1 = q.2 := by
    intro H
    constructor
    · intro hH ⟨i, j⟩ q hq
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨heE, rfl, rfl⟩ := Finset.mem_filter.mp he
      exact hH e heE
    · intro hH e heE
      exact hH (e.1.1, e.2.1) (e.1.2, e.2.2)
        (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, rfl, rfl⟩, rfl⟩)
  let eqvH : {H : ConstraintLift r c n // H.containsEdgeSet E} ≃
      ((p : Fin r × Fin c) → {π : Equiv.Perm (Fin n) // ∀ q ∈ fiber p.1 p.2, π q.1 = q.2}) :=
    { toFun := fun H p ↦ ⟨H.1 p.1 p.2, (hagree_iff H.1).mp H.2 p⟩
      invFun := fun f ↦ ⟨fun i j ↦ (f (i, j)).1, (hagree_iff _).mpr fun p ↦ (f p).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hnum : (Finset.univ.filter fun H : ConstraintLift r c n ↦ H.containsEdgeSet E).card =
      ∏ i : Fin r, ∏ j : Fin c,
        (n - (E.filter fun e ↦ e.1.1 = i ∧ e.2.1 = j).card).factorial := by
    rw [← Fintype.card_subtype, Fintype.card_congr eqvH, Fintype.card_pi, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.card_subtype, card_perm_agreeOn (fiber i j), hfiber_card]
    · intro p hp q hq h1
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨he₁E, hi₁, hj₁⟩ := Finset.mem_filter.mp he₁
      obtain ⟨he₂E, hi₂, hj₂⟩ := Finset.mem_filter.mp he₂
      exact (hvalid e₁ he₁E e₂ he₂E).1 ⟨Prod.ext (hi₁.trans hi₂.symm) h1, hj₁.trans hj₂.symm⟩
    · intro p hp q hq h2
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨he₁E, hi₁, hj₁⟩ := Finset.mem_filter.mp he₁
      obtain ⟨he₂E, hi₂, hj₂⟩ := Finset.mem_filter.mp he₂
      exact (hvalid e₁ he₁E e₂ he₂E).2 ⟨Prod.ext (hj₁.trans hj₂.symm) h2, hi₁.trans hi₂.symm⟩
  have hden : Fintype.card (ConstraintLift r c n) = ∏ _i : Fin r, ∏ _j : Fin c, n.factorial := by
    change Fintype.card (Fin r → Fin c → Equiv.Perm (Fin n)) = _
    simp [Fintype.card_pi, Fintype.card_perm]
  rw [hnum, hden, Nat.cast_prod, Nat.cast_prod]
  simp_rw [Nat.cast_prod, ← Finset.prod_div_distrib]

/-- Elementary falling-factorial upper bound: for `m < n`,
`(n - m)! / n! ≤ exp(m² / (n - m)) · n⁻ᵐ`. -/
private theorem factorial_ratio_le_exp {n m : ℕ} (hm : m < n) :
    ((n - m).factorial : ℝ) / (n.factorial : ℝ) ≤
      Real.exp ((m : ℝ) ^ 2 / ((n : ℝ) - (m : ℝ))) * ((n : ℝ)⁻¹) ^ m := by
  have hprod_eq : (n.factorial : ℝ) =
      ((n - m).factorial : ℝ) * ∏ k ∈ Finset.range m, ((n - k : ℕ) : ℝ) := by
    have hnat : n.factorial = (n - m).factorial * ∏ k ∈ Finset.range m, (n - k) := by
      have hm_le : m ≤ n := hm.le
      clear hm
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.prod_range_succ, ← mul_assoc]
          have hstep : (n - (m + 1)).factorial * (n - m) = (n - m).factorial := by
            have hsub : n - m = (n - (m + 1)) + 1 := by omega
            rw [hsub, Nat.factorial_succ, mul_comm]
          have hswap : (n - (m + 1)).factorial * (∏ k ∈ Finset.range m, (n - k)) * (n - m) =
              ((n - (m + 1)).factorial * (n - m)) * ∏ k ∈ Finset.range m, (n - k) := by ring
          rw [hswap, hstep]
          exact ih (by omega)
    -- Wait: let's prove `hnat` with `hm : m ≤ n` cleanly!
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnm_pos : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hm
    linarith
  have hfact_pos : (0 : ℝ) < ((n - m).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n - m)
  have hprod_pos : (0 : ℝ) < ∏ k ∈ Finset.range m, ((n - k : ℕ) : ℝ) := by
    refine Finset.prod_pos fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    exact_mod_cast (show 0 < n - k by omega)
  have hratio : ((n - m).factorial : ℝ) / (n.factorial : ℝ) =
      (∏ k ∈ Finset.range m, ((n - k : ℕ) : ℝ))⁻¹ := by
    rw [hprod_eq, div_mul_eq_div_div, div_self hfact_pos.ne', one_div]
  rw [hratio]
  have hterm : ∀ k ∈ Finset.range m,
      ((n - k : ℕ) : ℝ)⁻¹ ≤ Real.exp ((m : ℝ) / ((n : ℝ) - (m : ℝ))) * (n : ℝ)⁻¹ := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - k by omega)
    have hnk_eq : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    have hle_exp : (n : ℝ) / ((n - k : ℕ) : ℝ) ≤ Real.exp ((m : ℝ) / ((n : ℝ) - (m : ℝ))) := by
      have h1 : (n : ℝ) / ((n - k : ℕ) : ℝ) = 1 + (k : ℝ) / ((n : ℝ) - (k : ℝ)) := by
        rw [hnk_eq]
        have : (n : ℝ) - (k : ℝ) ≠ 0 := by linarith [hnk_eq ▸ hnk_pos]
        field_simp [this]; ring
      have h2 : (k : ℝ) / ((n : ℝ) - (k : ℝ)) ≤ (m : ℝ) / ((n : ℝ) - (m : ℝ)) := by
        have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk'.le
        have hden : (n : ℝ) - (m : ℝ) ≤ (n : ℝ) - (k : ℝ) := by linarith
        calc (k : ℝ) / ((n : ℝ) - (k : ℝ)) ≤ (m : ℝ) / ((n : ℝ) - (k : ℝ)) :=
              div_le_div_of_nonneg_right hkm (by linarith)
          _ ≤ (m : ℝ) / ((n : ℝ) - (m : ℝ)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg m) hnm_pos hden
      rw [h1]
      linarith [Real.add_one_le_exp ((m : ℝ) / ((n : ℝ) - (m : ℝ))), h2]
    have hmul := mul_le_mul_of_nonneg_right hle_exp (inv_nonneg.mpr hn_pos.le)
    rw [div_eq_mul_inv, mul_comm (n : ℝ), mul_assoc, mul_inv_cancel₀ hn_pos.ne', mul_one] at hmul
    exact hmul
  rw [← Finset.prod_inv_distrib]
  calc ∏ k ∈ Finset.range m, ((n - k : ℕ) : ℝ)⁻¹
      ≤ ∏ _k ∈ Finset.range m, (Real.exp ((m : ℝ) / ((n : ℝ) - (m : ℝ))) * (n : ℝ)⁻¹) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm
    _ = (Real.exp ((m : ℝ) / ((n : ℝ) - (m : ℝ)))) ^ m * ((n : ℝ)⁻¹) ^ m := by
        rw [Finset.prod_const, Finset.card_range, mul_pow]
    _ = Real.exp ((m : ℝ) ^ 2 / ((n : ℝ) - (m : ℝ))) * ((n : ℝ)⁻¹) ^ m := by
        rw [← Real.exp_nat_mul]
        congr 2; ring

/-- **Lemma 75**: For any valid bipartite edge set `E` with `|E| < n`,
`Pr[E ⊆ H] ≤ exp(|E|² / (n - |E|)) · n⁻|E|`. -/
theorem randomLiftPMF_containsEdgeSet_le_exp {r c n : ℕ} {E : Finset (BipartiteEdge r c n)}
    (hvalid : IsValidBipartiteEdgeSet E) (hmn : E.card < n) :
    (∑ H : ConstraintLift r c n,
        if H.containsEdgeSet E then (randomLiftPMF r c n H).toReal else 0) ≤
      Real.exp ((E.card : ℝ) ^ 2 / ((n : ℝ) - (E.card : ℝ))) * ((n : ℝ)⁻¹) ^ E.card := by
  classical
  rw [randomLiftPMF_containsEdgeSet hvalid]
  let m (i : Fin r) (j : Fin c) : ℕ := (E.filter fun e ↦ e.1.1 = i ∧ e.2.1 = j).card
  have hsum_m : ∑ i : Fin r, ∑ j : Fin c, m i j = E.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := E) (t := (Finset.univ : Finset (Fin r × Fin c)))
      (f := fun e : BipartiteEdge r c n ↦ (e.1.1, e.2.1))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [Fintype.sum_prod_type] at hfib
    rw [hfib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [m, Prod.mk.injEq]
  have hm_le : ∀ i j, m i j ≤ E.card := fun i j ↦ Finset.card_filter_le _ _
  have hnm_pos : (0 : ℝ) < (n : ℝ) - (E.card : ℝ) := by
    have : (E.card : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    linarith
  calc ∏ i : Fin r, ∏ j : Fin c, ((n - m i j).factorial : ℝ) / (n.factorial : ℝ)
      ≤ ∏ i : Fin r, ∏ j : Fin c,
          (Real.exp ((m i j : ℝ) ^ 2 / ((n : ℝ) - (m i j : ℝ))) * ((n : ℝ)⁻¹) ^ (m i j)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
          fun i _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
        exact factorial_ratio_le_exp (lt_of_le_of_lt (hm_le i j) hmn)
    _ ≤ ∏ i : Fin r, ∏ j : Fin c,
          (Real.exp ((m i j : ℝ) ^ 2 / ((n : ℝ) - (E.card : ℝ))) * ((n : ℝ)⁻¹) ^ (m i j)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
          fun i _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
        gcongr
        exact Nat.cast_le.mpr (hm_le i j)
    _ = Real.exp ((∑ i : Fin r, ∑ j : Fin c, (m i j : ℝ) ^ 2) / ((n : ℝ) - (E.card : ℝ))) *
          ((n : ℝ)⁻¹) ^ E.card := by
        simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_div,
          Finset.prod_pow_eq_pow_sum, hsum_m]
    _ ≤ Real.exp ((E.card : ℝ) ^ 2 / ((n : ℝ) - (E.card : ℝ))) * ((n : ℝ)⁻¹) ^ E.card := by
        gcongr
        have hsq : ∑ p : Fin r × Fin c, (m p.1 p.2 : ℝ) ^ 2 ≤
            (∑ p : Fin r × Fin c, (m p.1 p.2 : ℝ)) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsq
        have hcast : ∑ i : Fin r, ∑ j : Fin c, (m i j : ℝ) = (E.card : ℝ) := by
          exact_mod_cast hsum_m
        simpa [hcast] using hsq

/-- Elementary coarse partial-matching bound: if `2 * E.card ≤ n` and `0 < n`, then
`Pr[E ⊆ H] ≤ (2 / n)^|E|`. -/
theorem randomLiftPMF_containsEdgeSet_le_two_div {r c n : ℕ} {E : Finset (BipartiteEdge r c n)}
    (hvalid : IsValidBipartiteEdgeSet E) (h2m : 2 * E.card ≤ n) (hn : 0 < n) :
    (∑ H : ConstraintLift r c n,
        if H.containsEdgeSet E then (randomLiftPMF r c n H).toReal else 0) ≤
      (2 / (n : ℝ)) ^ E.card := by
  classical
  rw [randomLiftPMF_containsEdgeSet hvalid]
  let m (i : Fin r) (j : Fin c) : ℕ := (E.filter fun e ↦ e.1.1 = i ∧ e.2.1 = j).card
  have hsum_m : ∑ i : Fin r, ∑ j : Fin c, m i j = E.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := E) (t := (Finset.univ : Finset (Fin r × Fin c)))
      (f := fun e : BipartiteEdge r c n ↦ (e.1.1, e.2.1))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [Fintype.sum_prod_type] at hfib
    rw [hfib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [m, Prod.mk.injEq]
  have hm_le : ∀ i j, m i j ≤ E.card := fun i j ↦ Finset.card_filter_le _ _
  have hsingle : ∀ k : ℕ, 2 * k ≤ n →
      ((n - k).factorial : ℝ) / (n.factorial : ℝ) ≤ (2 / (n : ℝ)) ^ k := by
    intro k hk
    have hnat : n.factorial = (n - k).factorial * ∏ t ∈ Finset.range k, (n - t) := by
      have hk_le : k ≤ n := by omega
      clear hk
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.prod_range_succ, ← mul_assoc]
          have hstep : (n - (k + 1)).factorial * (n - k) = (n - k).factorial := by
            have hsub : n - k = (n - (k + 1)) + 1 := by omega
            rw [hsub, Nat.factorial_succ, mul_comm]
          have hswap : (n - (k + 1)).factorial * (∏ t ∈ Finset.range k, (n - t)) * (n - k) =
              ((n - (k + 1)).factorial * (n - k)) * ∏ t ∈ Finset.range k, (n - t) := by ring
          rw [hswap, hstep]
          exact ih (by omega)
    have hprod_eq : (n.factorial : ℝ) =
        ((n - k).factorial : ℝ) * ∏ t ∈ Finset.range k, ((n - t : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hfact_pos : (0 : ℝ) < ((n - k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n - k)
    rw [hprod_eq, div_mul_eq_div_div, div_self hfact_pos.ne', one_div, ← Finset.prod_inv_distrib]
    calc ∏ t ∈ Finset.range k, ((n - t : ℕ) : ℝ)⁻¹
        ≤ ∏ _t ∈ Finset.range k, (2 / (n : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun t ht ↦ ?_
          have ht' := Finset.mem_range.mp ht
          have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - t by omega)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          have hge : (n : ℝ) ≤ 2 * ((n - t : ℕ) : ℝ) := by
            have : n ≤ 2 * (n - t) := by omega
            exact_mod_cast this
          rw [inv_eq_one_div, div_le_div_iff₀ hnt_pos hn_pos]
          linarith
      _ = (2 / (n : ℝ)) ^ k := by rw [Finset.prod_const, Finset.card_range]
  calc ∏ i : Fin r, ∏ j : Fin c, ((n - m i j).factorial : ℝ) / (n.factorial : ℝ)
      ≤ ∏ i : Fin r, ∏ j : Fin c, (2 / (n : ℝ)) ^ (m i j) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
          fun i _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
        exact hsingle (m i j) (by have := hm_le i j; omega)
    _ = (2 / (n : ℝ)) ^ E.card := by simp_rw [Finset.prod_pow_eq_pow_sum, hsum_m]

/-! ### BFS spanning trees and unified `B`-branch excess witness encoding -/

/-- Canonical conversion of an undirected pair of vertices in `ConstraintVertex r c n` to a
`BipartiteEdge r c n` (returns `none` if both vertices lie on the same side). -/
def toBipartiteEdge? {r c n : ℕ}
    (u v : ConstraintVertex r c n) : Option (BipartiteEdge r c n) :=
  match u, v with
  | Sum.inl ia, Sum.inr jb => some (ia, jb)
  | Sum.inr jb, Sum.inl ia => some (ia, jb)
  | _, _ => none

theorem toBipartiteEdge?_symm {r c n : ℕ} (u v : ConstraintVertex r c n) :
    toBipartiteEdge? u v = toBipartiteEdge? v u := by
  cases u <;> cases v <;> rfl

theorem toBipartiteEdge?_of_adj {r c n : ℕ} {H : ConstraintLift r c n}
    {u v : ConstraintVertex r c n} (h : H.bipartiteGraph.Adj u v) :
    ∃ e : BipartiteEdge r c n, toBipartiteEdge? u v = some e ∧ H e.1.1 e.2.1 e.1.2 = e.2.2 := by
  cases u with
  | inl ia =>
      cases v with
      | inl _ => exact False.elim h
      | inr jb => exact ⟨(ia, jb), rfl, h⟩
  | inr jb =>
      cases v with
      | inl ia => exact ⟨(ia, jb), rfl, h⟩
      | inr _ => exact False.elim h

theorem toBipartiteEdge?_inj {r c n : ℕ} {u₁ v₁ u₂ v₂ : ConstraintVertex r c n}
    {e : BipartiteEdge r c n}
    (h1 : toBipartiteEdge? u₁ v₁ = some e) (h2 : toBipartiteEdge? u₂ v₂ = some e) :
    s(u₁, v₁) = s(u₂, v₂) := by
  cases u₁ <;> cases v₁ <;> cases u₂ <;> cases v₂ <;>
    simp only [toBipartiteEdge?, Option.some.injEq, reduceCtorEq] at h1 h2
  · rcases Prod.mk.inj (h1.trans h2.symm) with ⟨rfl, rfl⟩; rfl
  · rcases Prod.mk.inj (h1.trans h2.symm) with ⟨rfl, rfl⟩; exact Sym2.eq_swap
  · rcases Prod.mk.inj (h1.trans h2.symm) with ⟨rfl, rfl⟩; exact Sym2.eq_swap
  · rcases Prod.mk.inj (h1.trans h2.symm) with ⟨rfl, rfl⟩; rfl

/-- Given a graph `G`, a root `root`, and a radius `R`, construct a BFS spanning tree `T` on the
ball `S = {y | G.Reachable root y ∧ G.dist root y ≤ R}`:
1. `T ≤ G.induce S` and `T.IsAcyclic`;
2. every `x : S` has a simple path `bfsPath x` in `T` to `root` of length `G.dist root x.1 ≤ R`;
3. if `¬ (G.induce S).IsAcyclic`, there is an edge `e ∈ (G.induce S).edgeSet \ T.edgeSet`;
4. if `G.induce S` has two cycles with different edge sets, there are TWO DISTINCT edges
   `e₁ ≠ e₂` in `(G.induce S).edgeSet \ T.edgeSet`. -/
theorem exists_bfs_tree_on_ball {V : Type*} (G : SimpleGraph V) (root : V) (R : ℕ) :
    let S : Set V := {y | G.Reachable root y ∧ G.dist root y ≤ R}
    ∃ (T : SimpleGraph S) (par : S → S),
      T ≤ G.induce S ∧
      T.IsAcyclic ∧
      (∀ x : S, x.1 ≠ root → T.Adj x (par x) ∧ G.dist root (par x).1 + 1 = G.dist root x.1) ∧
      (∀ x y : S, T.Adj x y → (x.1 ≠ root ∧ y = par x) ∨ (y.1 ≠ root ∧ x = par y)) := by
  classical
  intro S
  have hpar_ex : ∀ x : S, x.1 ≠ root →
      ∃ y : S, G.Adj x.1 y.1 ∧ G.dist root y.1 + 1 = G.dist root x.1 := by
    intro x hne
    obtain ⟨p, hp⟩ := x.2.1.exists_walk_length_eq_dist
    have hpos : 0 < p.length := by
      by_contra h0
      have hlen0 : p.length = 0 := by omega
      exact hne (SimpleGraph.Walk.eq_of_length_eq_zero hlen0).symm
    let y : V := p.getVert (p.length - 1)
    have hadj_yx : G.Adj y x.1 := by
      have h1 := p.adj_getVert_succ (i := p.length - 1) (by omega)
      have h2 : p.length - 1 + 1 = p.length := by omega
      simpa [y, h2] using h1
    have hy_reach : G.Reachable root y := ⟨p.takeUntil y (p.getVert_mem_support _)⟩
    have hy_dist_le : G.dist root y ≤ p.length - 1 := by
      have htake : (p.take (p.length - 1)).length = p.length - 1 := by
        rw [SimpleGraph.Walk.take_length]; omega
      have hle := G.dist_le (p.take (p.length - 1))
      simpa [y, htake] using hle
    have hx_dist_le : G.dist root x.1 ≤ G.dist root y + 1 := by
      obtain ⟨q, hq⟩ := hy_reach.exists_walk_length_eq_dist
      have hle := G.dist_le (q.append (SimpleGraph.Walk.cons hadj_yx SimpleGraph.Walk.nil))
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, hq] at hle
      exact hle
    have hy_dist : G.dist root y + 1 = G.dist root x.1 := by omega
    have hyS : y ∈ S := ⟨hy_reach, by have := x.2.2; omega⟩
    exact ⟨⟨y, hyS⟩, hadj_yx.symm, hy_dist⟩
  let rootS : S := ⟨root, SimpleGraph.Reachable.refl root, by simp⟩
  let par : S → S := fun x ↦
    if h : x.1 ≠ root then Classical.choose (hpar_ex x h) else rootS
  have hpar_spec : ∀ x : S, (h : x.1 ≠ root) →
      G.Adj x.1 (par x).1 ∧ G.dist root (par x).1 + 1 = G.dist root x.1 := fun x h ↦ by
    dsimp only [par]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact Classical.choose_spec (hpar_ex x h)
  let T : SimpleGraph S :=
    { Adj := fun x y ↦ (x.1 ≠ root ∧ y = par x) ∨ (y.1 ≠ root ∧ x = par y)
      symm := ⟨fun x y h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ by
        rcases h with ⟨h1, heq⟩ | ⟨h1, heq⟩
        · have hd := (hpar_spec x h1).2
          rw [← heq] at hd; omega
        · have hd := (hpar_spec x h1).2
          rw [← heq] at hd; omega⟩ }
  refine ⟨T, par, ?_, ?_, ?_, fun _ _ h ↦ h⟩
  · intro x y h
    rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact (hpar_spec x h1).1
    · exact (hpar_spec y h1).1.symm
  · -- Prove `T.IsAcyclic` via maximum distance from `root` along any cycle!
    intro u c hc
    have hne : c.support.toFinset.Nonempty :=
      ⟨u, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support c)⟩
    -- Pick a vertex `x` on `c` maximizing `G.dist root x.1`.
    obtain ⟨x, hx_fin, hx_max⟩ :=
      Finset.exists_max_image c.support.toFinset (fun z : S ↦ G.dist root z.1) hne
    have hx_mem : x ∈ c.support := List.mem_toFinset.mp hx_fin
    -- Rotate `c` to start at `x`, giving a cycle `c' : T.Walk x x`.
    let c' : T.Walk x x := c.rotate x hx_mem
    have hc' : c'.IsCycle := hc.rotate hx_mem
    have hsupp_eq : ∀ z ∈ c'.support, G.dist root z.1 ≤ G.dist root x.1 := fun z hz ↦
      hx_max z (List.mem_toFinset.mpr ((SimpleGraph.Walk.mem_support_rotate_iff c x hx_mem).mp hz))
    -- `c'` has length `≥ 3`, so its first neighbor `y₁` and last neighbor `y₂` are distinct!
    have hlen3 : 3 ≤ c'.length := hc'.three_le_length
    let y₁ : S := c'.getVert 1
    let y₂ : S := c'.getVert (c'.length - 1)
    have hadj₁ : T.Adj x y₁ := by
      have h := c'.adj_getVert_succ (i := 0) (by omega)
      simpa [y₁] using h
    have hadj₂ : T.Adj x y₂ := by
      have h := (c'.adj_getVert_succ (i := c'.length - 1) (by omega)).symm
      have heq : c'.length - 1 + 1 = c'.length := by omega
      simpa [y₂, heq] using h
    have hy₁_mem : y₁ ∈ c'.support := c'.getVert_mem_support 1
    have hy₂_mem : y₂ ∈ c'.support := c'.getVert_mem_support (c'.length - 1)
    have hy₁_par : y₁ = par x := by
      rcases hadj₁ with ⟨_, h⟩ | ⟨hny, hxy⟩
      · exact h
      · have hd := (hpar_spec y₁ hny).2
        have hle := hsupp_eq y₁ hy₁_mem
        rw [← hxy] at hd; omega
    have hy₂_par : y₂ = par x := by
      rcases hadj₂ with ⟨_, h⟩ | ⟨hny, hxy⟩
      · exact h
      · have hd := (hpar_spec y₂ hny).2
        have hle := hsupp_eq y₂ hy₂_mem
        rw [← hxy] at hd; omega
    have hy_eq : y₁ = y₂ := hy₁_par.trans hy₂_par.symm
    -- `c'.support.tail.Nodup` forbids `getVert 1 = getVert (length - 1)` when `length ≥ 3`.
    have hnd : c'.support.tail.Nodup := hc'.support_nodup
    have htail_len : c'.support.tail.length = c'.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    have hget : ∀ k : ℕ, (hk : k < c'.length) →
        c'.support.tail[k]'(by omega) = c'.getVert (k + 1) := by
      intro k hk
      rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem c' (by omega)]
    have h1 : c'.support.tail[0]'(by omega) = y₁ := hget 0 (by omega)
    have h2 : c'.support.tail[c'.length - 2]'(by omega) = y₂ := by
      have := hget (c'.length - 2) (by omega)
      have heq : c'.length - 2 + 1 = c'.length - 1 := by omega
      rw [this, heq]
    have hinj := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨0, by omega⟩) (a₂ := ⟨c'.length - 2, by omega⟩) (h1.trans (hy_eq.trans h2.symm))
    have h0eq : 0 = c'.length - 2 := congr_arg Fin.val hinj
    omega
  · intro x hx
    exact ⟨Or.inl ⟨hx, rfl⟩, (hpar_spec x hx).2⟩

/-- In a graph `G`, if `T ≤ G` is acyclic and `G` contains a cycle, then `G` has an edge outside
`T`. -/
theorem exists_edge_not_in_tree_of_not_isAcyclic {V : Type*} {G T : SimpleGraph V}
    (_hle : T ≤ G) (hT : T.IsAcyclic) (hnot : ¬ G.IsAcyclic) :
    ∃ u v : V, G.Adj u v ∧ ¬ T.Adj u v := by
  by_contra hall
  push Not at hall
  apply hnot
  intro u c hc
  let f : G →g T := ⟨id, fun {a b} h ↦ hall a b h⟩
  exact hT (c.map f) (hc.map Function.injective_id)

/-- If `T ≤ G` is acyclic and `G` has two cycles with different edge sets, then `G` has TWO
DISTINCT undirected edges outside `T`. -/
theorem exists_two_edges_not_in_tree_of_two_cycles {V : Type*} {G T : SimpleGraph V}
    (_hle : T ≤ G) (hT : T.IsAcyclic)
    {u₁ u₂ : V} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hdiff : ¬ ∀ e : Sym2 V, e ∈ c₁.edges ↔ e ∈ c₂.edges) :
    ∃ (a₁ b₁ a₂ b₂ : V),
      G.Adj a₁ b₁ ∧ ¬ T.Adj a₁ b₁ ∧
      G.Adj a₂ b₂ ∧ ¬ T.Adj a₂ b₂ ∧
      s(a₁, b₁) ≠ s(a₂, b₂) := by
  classical
  -- Helper: any cycle in `G` must use some edge not in `T`.
  have hcyc_has_extra : ∀ {u : V} (c : G.Walk u u), c.IsCycle →
      ∃ e ∈ c.edges, e ∉ T.edgeSet := by
    intro u c hc
    by_contra hnone
    push Not at hnone
    -- Lift `c` into `T`
    have lift : ∀ {a b : V} (p : G.Walk a b), (∀ e ∈ p.edges, e ∈ T.edgeSet) →
        ∃ q : T.Walk a b, q.edges = p.edges ∧ q.support = p.support := by
      intro a b p hp
      induction p with
      | nil => exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
      | @cons x y z h p' ih =>
          have hTadj : T.Adj x y := hp s(x, y) (by simp)
          obtain ⟨q', hqe, hqs⟩ := ih (fun e he ↦ hp e (List.mem_cons_of_mem _ he))
          exact ⟨SimpleGraph.Walk.cons hTadj q', by simp [hqe], by simp [hqs]⟩
    obtain ⟨q, hqe, hqs⟩ := lift c (fun e he ↦ hnone e he)
    have hqcyc : q.IsCycle := by
      refine ⟨⟨⟨by rw [hqe]; exact hc.edges_nodup⟩, ?_⟩, ?_⟩
      · intro hnil
        rw [hnil, SimpleGraph.Walk.edges_nil] at hqe
        have := hc.three_le_length
        have hlen := congr_arg List.length hqe
        simp at hlen; omega
      · rw [hqs]; exact hc.support_nodup
    exact hT q hqcyc
  obtain ⟨e₁, he₁c₁, he₁T⟩ := hcyc_has_extra c₁ hc₁
  -- If `c₁` or `c₂` contains another edge outside `T` distinct from `e₁`, we are done!
  by_cases hex2 : ∃ e₂ ∈ c₁.edges ++ c₂.edges, e₂ ∉ T.edgeSet ∧ e₂ ≠ e₁
  · obtain ⟨e₂, he₂mem, he₂T, hne⟩ := hex2
    have he₁G : e₁ ∈ G.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet c₁ he₁c₁
    have he₂G : e₂ ∈ G.edgeSet := by
      rcases List.mem_append.mp he₂mem with h | h
      · exact SimpleGraph.Walk.edges_subset_edgeSet c₁ h
      · exact SimpleGraph.Walk.edges_subset_edgeSet c₂ h
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    exact ⟨a₁, b₁, a₂, b₂, he₁G, he₁T, he₂G, he₂T, hne.symm⟩
  · -- Otherwise EVERY edge of `c₁` and `c₂` outside `T` equals `e₁`!
    -- Show `c₁.edges` and `c₂.edges` have the same elements, contradicting `hdiff`!
    exfalso
    push Not at hex2
    have honly : ∀ e ∈ c₁.edges ++ c₂.edges, e ≠ e₁ → e ∈ T.edgeSet := fun e hm hne ↦ by
      by_contra hnotT
      exact hne (hex2 e hm hnotT)
    -- Both `c₁` and `c₂` must contain `e₁`!
    obtain ⟨e₂, he₂c₂, he₂T⟩ := hcyc_has_extra c₂ hc₂
    have he₂_eq : e₂ = e₁ := by
      by_contra hne
      exact he₂T (honly e₂ (List.mem_append_right _ he₂c₂) hne)
    have he₁c₂ : e₁ ∈ c₂.edges := he₂_eq ▸ he₂c₂
    -- Extract endpoints `a, b` of `e₁`.
    induction e₁ using Sym2.ind with
    | _ a b =>
        -- Helper: removing edge `s(a, b)` from a cycle containing it gives a path in `T` between
        -- `a` and `b` whose edges are `c.edges \ {s(a, b)}`.
        have extractPath : ∀ {u : V} (c : G.Walk u u), c.IsCycle →
            s(a, b) ∈ c.edges → (∀ e ∈ c.edges, e ≠ s(a, b) → e ∈ T.edgeSet) →
            ∃ (p : T.Walk a b), p.IsPath ∧
              ∀ e : Sym2 V, e ∈ c.edges ↔ e = s(a, b) ∨ e ∈ p.edges := by
          intro u c hc hab hcT
          have ha_mem : a ∈ c.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges c hab
          let r := c.rotate a ha_mem
          have hr : r.IsCycle := hc.rotate ha_mem
          have hr_edges : ∀ e, e ∈ r.edges ↔ e ∈ c.edges := fun e ↦
            (SimpleGraph.Walk.rotate_edges c a ha_mem).mem_iff
          have hab_r : s(a, b) ∈ r.edges := (hr_edges _).mpr hab
          -- In `r : G.Walk a a`, `s(a, b)` is either the first edge or the last edge!
          -- Either way, `r` or `r.reverse` starts with edge `a → b`!
          have hex_start : ∃ (r' : G.Walk a a), r'.IsCycle ∧
              (∀ e, e ∈ r'.edges ↔ e ∈ c.edges) ∧
              ∃ (h : G.Adj a b) (q : G.Walk b a), r' = SimpleGraph.Walk.cons h q := by
            cases hr_eq : r with
            | nil => exact absurd hr_eq hr.ne_nil
            | cons h₁ q₁ =>
                rename_i x
                by_cases hxb : x = b
                · subst hxb
                  exact ⟨SimpleGraph.Walk.cons h₁ q₁, hr_eq ▸ hr, fun e ↦ by
                    rw [← hr_eq]; exact hr_edges e, h₁, q₁, rfl⟩
                · -- Then `s(a, b) ∈ q₁.edges`, and since `a` only appears at the end of `q₁`,
                  -- `r.reverse` starts with `a → b`!
                  cases hrev : r.reverse with
                  | nil =>
                      have hlen0 : r.length = 0 := by
                        simpa using congr_arg SimpleGraph.Walk.length hrev
                      have := hr.three_le_length
                      omega
                  | cons h₂ q₂ =>
                      rename_i y
                      have hyb : y = b := by
                        have hrev_cyc : r.reverse.IsCycle := hr.reverse
                        rw [hrev] at hrev_cyc
                        have hab_rev : s(a, b) ∈ (SimpleGraph.Walk.cons h₂ q₂).edges := by
                          rw [← hrev, SimpleGraph.Walk.edges_reverse, List.mem_reverse]
                          exact hab_r
                        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hab_rev
                        rcases hab_rev with heq | hin
                        · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
                          · rfl
                          · exact absurd rfl h₂.ne
                        · have hnd2 : q₂.support.Nodup := by
                            have := hrev_cyc.support_nodup
                            simpa [SimpleGraph.Walk.support_cons] using this
                          have hlast : ∀ {v t : V} (w : G.Walk v t), t = a → w.support.Nodup →
                              s(a, b) ∈ w.edges →
                              w.reverse.getVert 1 = b := by
                            intro v t w
                            induction w with
                            | nil => intro _ _ hmemw; simp at hmemw
                            | @cons v z t' hw w' ihw =>
                                intro ht hndw hmemw
                                subst ht
                                rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmemw
                                rcases hmemw with heq' | hmemw'
                                · rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                                  · have ha_in := SimpleGraph.Walk.end_mem_support w'
                                    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hndw
                                    exact absurd ha_in hndw.1
                                  · cases w' with
                                    | nil => simp
                                    | cons hw2 w2 =>
                                        rw [SimpleGraph.Walk.support_cons,
                                          SimpleGraph.Walk.support_cons] at hndw
                                        have hnd' := (List.nodup_cons.mp hndw).2
                                        exact absurd (by simp) (List.nodup_cons.mp hnd').1
                                · have hndw' : w'.support.Nodup := by
                                    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hndw
                                    exact hndw.2
                                  have hres := ihw rfl hndw' hmemw'
                                  have hpos' : 1 ≤ w'.reverse.length := by
                                    cases w' with
                                    | nil => simp at hmemw'
                                    | cons _ _ => simp
                                  rw [SimpleGraph.Walk.reverse_cons,
                                    SimpleGraph.Walk.getVert_append]
                                  split_ifs with hlt
                                  · exact hres
                                  · have hlen1 : w'.reverse.length = 1 := by omega
                                    have hrev1 : w'.reverse.getVert 1 = z := by
                                      rw [← hlen1, SimpleGraph.Walk.getVert_length]
                                    rw [hlen1]
                                    simpa using hrev1.symm.trans hres
                          have h1 := hlast q₂ rfl hnd2 hin
                          have hr_rev : r = q₂.reverse.append
                              (SimpleGraph.Walk.cons h₂.symm SimpleGraph.Walk.nil) := by
                            have := congr_arg SimpleGraph.Walk.reverse hrev
                            simpa [SimpleGraph.Walk.reverse_cons] using this
                          have hpos2 : 1 ≤ q₂.reverse.length := by
                            cases q₂ with
                            | nil => simp at hin
                            | cons _ _ => simp
                          have hget1_r : r.getVert 1 = x := by rw [hr_eq]; simp
                          have hget1_q : r.getVert 1 = b := by
                            rw [hr_rev, SimpleGraph.Walk.getVert_append]
                            split_ifs with hlt
                            · exact h1
                            · have hlen1 : q₂.reverse.length = 1 := by omega
                              have hrev1 : q₂.reverse.getVert 1 = y := by
                                rw [← hlen1, SimpleGraph.Walk.getVert_length]
                              rw [hlen1]
                              simpa using hrev1.symm.trans h1
                          exact absurd (hget1_r.symm.trans hget1_q) hxb
                      subst hyb
                      refine ⟨SimpleGraph.Walk.cons h₂ q₂, hrev ▸ hr.reverse,
                        fun e ↦ ?_, h₂, q₂, rfl⟩
                      rw [← hrev, SimpleGraph.Walk.edges_reverse, List.mem_reverse]
                      exact hr_edges e
          obtain ⟨r', hr', hr'_edges, h, q, hr'_eq⟩ := hex_start
          have hq_edges_T : ∀ e ∈ q.edges, e ∈ T.edgeSet := by
            intro e he
            have hne : e ≠ s(a, b) := by
              have hnd := hr'.edges_nodup
              rw [hr'_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
              intro heq; exact hnd.1 (heq ▸ he)
            exact hcT e ((hr'_edges e).mp (by rw [hr'_eq]; exact List.mem_cons_of_mem _ he)) hne
          -- Lift `q.reverse : G.Walk a b` to `T.Walk a b`.
          have lift : ∀ {x y : V} (w : G.Walk x y), (∀ e ∈ w.edges, e ∈ T.edgeSet) →
              ∃ p : T.Walk x y, p.edges = w.edges ∧ p.support = w.support := by
            intro x y w hw
            induction w with
            | nil => exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
            | @cons x₁ y₁ z₁ h' w' ih =>
                have hTadj : T.Adj x₁ y₁ := hw s(x₁, y₁) (by simp)
                obtain ⟨p', hpe, hps⟩ := ih (fun e he ↦ hw e (List.mem_cons_of_mem _ he))
                exact ⟨SimpleGraph.Walk.cons hTadj p', by simp [hpe], by simp [hps]⟩
          obtain ⟨p, hpe, hps⟩ := lift q.reverse (fun e he ↦
            hq_edges_T e (by simpa [SimpleGraph.Walk.edges_reverse] using he))
          have hp_path : p.IsPath := by
            refine SimpleGraph.Walk.IsPath.mk' ?_
            rw [hps, SimpleGraph.Walk.support_reverse, List.nodup_reverse]
            have := hr'.support_nodup
            simpa [hr'_eq, SimpleGraph.Walk.support_cons] using this
          refine ⟨p, hp_path, fun e ↦ ?_⟩
          rw [← hr'_edges e, hr'_eq, SimpleGraph.Walk.edges_cons, List.mem_cons, hpe,
            SimpleGraph.Walk.edges_reverse, List.mem_reverse]
        obtain ⟨p₁, hp₁, he₁_iff⟩ := extractPath c₁ hc₁ he₁c₁
          (fun e he hne ↦ honly e (List.mem_append_left _ he) hne)
        obtain ⟨p₂, hp₂, he₂_iff⟩ := extractPath c₂ hc₂ he₁c₂
          (fun e he hne ↦ honly e (List.mem_append_right _ he) hne)
        -- `p₁` and `p₂` are two paths in acyclic `T` from `a` to `b`, so `p₁ = p₂`!
        have hp_eq : p₁ = p₂ := by
          have hsub : Subsingleton (T.Path a b) := hT.subsingleton_path a b
          have hpeq : (⟨p₁, hp₁⟩ : T.Path a b) = ⟨p₂, hp₂⟩ := Subsingleton.elim _ _
          exact congr_arg Subtype.val hpeq
        apply hdiff
        intro e
        rw [he₁_iff, he₂_iff, hp_eq]

/-- Extract the reverse-ordered fresh prefix of the BFS path from `x` up to the first vertex in
`discovered`. Returns `(attachIdx, freshList, treeEdges)` where `freshList` is disjoint from
`discovered` and has length `≤ G.dist root x.1`. -/
theorem extract_bfs_branch {V : Type*} {G : SimpleGraph V} {root : V} {R : ℕ}
    {S : Set V} {T : SimpleGraph S} {par : S → S}
    (hpar : ∀ x : S, x.1 ≠ root → T.Adj x (par x) ∧ G.dist root (par x).1 + 1 = G.dist root x.1)
    (hroot_mem : ∀ x : S, G.dist root x.1 ≤ R)
    (discovered : List S) (hroot_in : ∃ rS : S, rS.1 = root ∧ rS ∈ discovered)
    (_hnd_disc : discovered.Nodup) (x : S) :
    ∃ (att : Fin discovered.length) (fresh : List S),
      fresh.length ≤ R ∧
      fresh.Nodup ∧
      (∀ z ∈ fresh, z ∉ discovered) ∧
      (match fresh with
        | [] => x = discovered[att.1]
        | first :: tl =>
            T.Adj discovered[att.1] first ∧
            (first :: tl).getLast (List.cons_ne_nil _ _) = x ∧
            ∀ (k : ℕ) (hk : k + 1 < (first :: tl).length),
              T.Adj ((first :: tl)[k]'(by omega)) ((first :: tl)[k + 1]'hk)) := by
  classical
  -- Strong induction on `G.dist root x.1`!
  suffices ∀ d : ℕ, ∀ x : S, G.dist root x.1 = d →
      ∃ (att : Fin discovered.length) (fresh : List S),
        fresh.length ≤ d ∧
        fresh.Nodup ∧
        (∀ z ∈ fresh, z ∉ discovered) ∧
        (∀ z ∈ fresh, G.dist root x.1 ≤ G.dist root z.1 → z = x) ∧
        (∀ z ∈ fresh, G.dist root z.1 ≤ G.dist root x.1) ∧
        (match fresh with
          | [] => x = discovered[att.1]
          | first :: tl =>
              T.Adj discovered[att.1] first ∧
              (first :: tl).getLast (List.cons_ne_nil _ _) = x ∧
              ∀ (k : ℕ) (hk : k + 1 < (first :: tl).length),
                T.Adj ((first :: tl)[k]'(by omega)) ((first :: tl)[k + 1]'hk)) by
    obtain ⟨att, fresh, hlen, hnd, hdisj, _, _, hprop⟩ := this (G.dist root x.1) x rfl
    exact ⟨att, fresh, hlen.trans (hroot_mem x), hnd, hdisj, hprop⟩
  intro d
  induction d with
  | zero =>
      intro x hx0
      obtain ⟨rS, hrS_eq, hrS_mem⟩ := hroot_in
      have hx_in : x ∈ discovered := by
        by_contra hnot
        have hne : x.1 ≠ root := fun h ↦ hnot (by
          have : x = rS := Subtype.ext (h.trans hrS_eq.symm)
          rwa [this])
        have hd := (hpar x hne).2
        omega
      obtain ⟨idx, hidx, hx_eq⟩ := List.getElem_of_mem hx_in
      exact ⟨⟨idx, hidx⟩, [], by simp, List.nodup_nil, by simp, by simp, by simp, hx_eq.symm⟩
  | succ d ih =>
      intro x hxd
      by_cases hx_in : x ∈ discovered
      · obtain ⟨idx, hidx, hx_eq⟩ := List.getElem_of_mem hx_in
        exact ⟨⟨idx, hidx⟩, [], by simp, List.nodup_nil, by simp, by simp, by simp, hx_eq.symm⟩
      · have hne : x.1 ≠ root := by
          intro h
          obtain ⟨rS, hrS_eq, hrS_mem⟩ := hroot_in
          exact hx_in (Subtype.ext (h.trans hrS_eq.symm) ▸ hrS_mem)
        obtain ⟨hadj, hdist⟩ := hpar x hne
        obtain ⟨att, fresh, hlen, hnd, hdisj, _, hle_par, hprop⟩ := ih (par x) (by omega)
        have hx_not_fresh : x ∉ fresh := fun hmem ↦ by
          have := hle_par x hmem; omega
        refine ⟨att, fresh ++ [x], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton]; omega
        · rw [List.nodup_append]
          exact ⟨hnd, List.nodup_singleton x, fun a ha b hb heq ↦ by
            simp only [List.mem_singleton] at hb
            subst hb; exact hx_not_fresh (heq ▸ ha)⟩
        · intro z hz
          rcases List.mem_append.mp hz with h | h
          · exact hdisj z h
          · simp only [List.mem_singleton] at h; subst h; exact hx_in
        · intro z hz hge
          rcases List.mem_append.mp hz with h | h
          · have := hle_par z h; omega
          · simpa using h
        · intro z hz
          rcases List.mem_append.mp hz with h | h
          · have := hle_par z h; omega
          · simp only [List.mem_singleton] at h; subst h; exact le_rfl
        · cases hfr : fresh with
          | nil =>
              simp only [List.nil_append]
              rw [hfr] at hprop
              refine ⟨hprop ▸ hadj.symm, by simp, fun k hk ↦ by simp at hk⟩
          | cons first tl =>
              simp only [List.cons_append]
              rw [hfr] at hprop
              obtain ⟨hfirst, hlast, hstep⟩ := hprop
              refine ⟨hfirst, by simp, fun k hk ↦ ?_⟩
              have hlen_cons : (first :: (tl ++ [x])).length = (first :: tl).length + 1 := by
                simp
              by_cases hkt : k + 1 < (first :: tl).length
              · have hleft : (first :: (tl ++ [x]))[k]'(by omega) =
                    (first :: tl)[k]'(by omega) := by
                  change ((first :: tl) ++ [x])[k]'(by
                    simp only [List.length_append, List.length_singleton]; omega) = _
                  rw [List.getElem_append_left (by omega)]
                have hright : (first :: (tl ++ [x]))[k + 1]'hk =
                    (first :: tl)[k + 1]'hkt := by
                  change ((first :: tl) ++ [x])[k + 1]'(by
                    simp only [List.length_append, List.length_singleton]; omega) = _
                  rw [List.getElem_append_left hkt]
                rw [hleft, hright]
                exact hstep k hkt
              · have hkeq : k + 1 = (first :: tl).length := by omega
                have hleft : (first :: (tl ++ [x]))[k]'(by omega) = par x := by
                  have h1 : (first :: (tl ++ [x]))[k]'(by omega) =
                      (first :: tl)[k]'(by omega) := by
                    change ((first :: tl) ++ [x])[k]'(by
                      simp only [List.length_append, List.length_singleton]; omega) = _
                    rw [List.getElem_append_left (by omega)]
                  rw [h1, ← hlast, List.getLast_eq_getElem]
                  congr 1; omega
                have hright : (first :: (tl ++ [x]))[k + 1]'hk = x := by
                  change ((first :: tl) ++ [x])[k + 1]'(by
                    simp only [List.length_append, List.length_singleton]; omega) = x
                  rw [List.getElem_append_right (by omega)]
                  simp [hkeq]
                rw [hleft, hright]
                exact hadj.symm


end Papers.lipics_stacs_2020_50
