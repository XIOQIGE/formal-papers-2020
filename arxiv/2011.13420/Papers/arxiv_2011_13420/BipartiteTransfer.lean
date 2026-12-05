module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Alexander Kliesch, Robert
   Koenig, Eugene Tang, "Hybrid quantum-classical algorithms for approximate graph coloring",
   arXiv:2011.13420, https://arxiv.org/abs/2011.13420, DOI:
   https://doi.org/10.22331/q-2022-03-30-678. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_13420.BipartiteConfig
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity

/-!
# Bipartite Connectivity and Full-Ensemble Transfer

Transfers expectations and event probabilities from the fixed-bipartition ensemble
`FixedBipGraph m d` to the full uniform bipartite $d$-regular ensemble
`BipartiteRegularGraph (2 * m) d` (`\mathcal{G}^{bi}_{2m, d}`, `main.tex:530, 553`):

- Block-selection binomial inequality `choose_pow_le_choose_mul`:
  `(Nat.choose m s) ^ d ≤ Nat.choose (m * d) (s * d)`.
- Exact subset-mapping probability in `BipartitePairing m d` (`uniformProb_bipPairing_maps_subset`).
- Connectivity lower bound on `FixedBipGraph m d` (`connected_fixedBipGraph_prob_ge_half`):
  for `3 ≤ d`, `16 * d ≤ m`, `12 * exp (2 d^2) ≤ m`, at least half of all fixed-bipartition
  $d$-regular simple graphs are connected.
- Ordered balanced bipartitions `orderedBipartitions G`, proving `2 ≤ |orderedBipartitions G|`
  always and `|orderedBipartitions G| = 2` for connected `G`, yielding the exact factor-`2`
  transfer `uniformExpect_bipartiteRegularGraph_le` and `uniformProb_bipartiteRegularGraph_le`
  for any isomorphism-invariant function or predicate, plus `nonempty_bipartiteRegularGraph`.
-/

public section

namespace Papers.arxiv_2011_13420

open SimpleGraph
open scoped BigOperators

/-! ### Block-Selection Binomial Inequality and Subset-Mapping Marginals -/

/-- Block-selection binomial inequality: `(Nat.choose m s) ^ d ≤ Nat.choose (m * d) (s * d)`
for all `m, s, d : ℕ`. -/
theorem choose_pow_le_choose_mul (m s d : ℕ) :
    (Nat.choose m s) ^ d ≤ Nat.choose (m * d) (s * d) := by
  let P1 := (Finset.univ : Finset (Fin m)).powersetCard s
  let P2 := (Finset.univ : Finset (Fin m × Fin d)).powersetCard (s * d)
  let Φ : (Fin d → P1) → P2 := fun f ↦
    ⟨Finset.univ.filter fun p : Fin m × Fin d ↦ p.1 ∈ (f p.2).1, by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      have hcol : ∀ j : Fin d, (∑ u : Fin m, if u ∈ (f j).1 then 1 else 0) = s := by
        intro j
        rw [← Finset.card_filter]
        have hfilt : Finset.univ.filter (fun u : Fin m ↦ u ∈ (f j).1) = (f j).1 := by ext u; simp
        rw [hfilt]
        exact (Finset.mem_powersetCard.mp (f j).2).2
      simp_rw [hcol]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]⟩
  have hΦ_inj : Function.Injective Φ := by
    intro f g hfg
    funext j
    apply Subtype.ext
    ext u
    have hval := Finset.ext_iff.mp (congrArg Subtype.val hfg) (u, j)
    simpa [Φ] using hval
  have hcard := Fintype.card_le_of_injective Φ hΦ_inj
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin] at hcard
  have hP1 : P1.card = Nat.choose m s := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hP2 : P2.card = Nat.choose (m * d) (s * d) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  rwa [hP1, hP2] at hcard

/-- Monotonicity of binomial coefficients up to the midpoint: for `2 ≤ s` and `2 * s ≤ m`,
`Nat.choose m 2 ≤ Nat.choose m s`. -/
theorem choose_two_le_choose {m s : ℕ} (hs2 : 2 ≤ s) (hsm : 2 * s ≤ m) :
    Nat.choose m 2 ≤ Nat.choose m s := by
  induction s, hs2 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hstep : Nat.choose m k ≤ Nat.choose m (k + 1) := by
      have hrec := Nat.choose_succ_right_eq m k
      have hmul : Nat.choose m k * (k + 1) ≤ Nat.choose m (k + 1) * (k + 1) := by
        rw [hrec]
        exact Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)
    exact (ih (by omega)).trans hstep

/-- Exact number of permutations on a finite type `α` sending a subset `A` of size `r` into
a subset `B` of the same size `r` equals `r! * (|α| - r)!`. -/
theorem card_perm_maps_subset {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) {r : ℕ} (hA : A.card = r) (hB : B.card = r) :
    (Finset.univ.filter fun σ : Equiv.Perm α ↦ ∀ x ∈ A, σ x ∈ B).card =
      r.factorial * (Fintype.card α - r).factorial := by
  classical
  let Sub := { σ : Equiv.Perm α // ∀ x ∈ A, σ x ∈ B }
  let Ac := { x : α // x ∉ A }
  let Bc := { y : α // y ∉ B }
  have hAc : Fintype.card Ac = Fintype.card α - r := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hA]
  have hBc : Fintype.card Bc = Fintype.card α - r := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hB]
  rw [show (Finset.univ.filter fun σ : Equiv.Perm α ↦ ∀ x ∈ A, σ x ∈ B).card =
      Fintype.card Sub from (Fintype.card_subtype _).symm]
  have hsurj : ∀ (σ : Equiv.Perm α), (∀ x ∈ A, σ x ∈ B) → A.image σ = B := by
    intro σ hσ
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hσ x hx
    · rw [Finset.card_image_of_injective _ σ.injective, hA, hB]
  let toPair : Sub → (A ≃ B) × (Ac ≃ Bc) := fun ⟨σ, hσ⟩ ↦
    have himg : A.image σ = B := hsurj σ hσ
    have hsymm_mem : ∀ y ∈ B, σ.symm y ∈ A := by
      intro y hy
      rw [← himg] at hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      simpa using hx
    have hcompl : ∀ x ∉ A, σ x ∉ B := fun x hx hB' ↦
      hx (by simpa using hsymm_mem (σ x) hB')
    have hsymm_compl : ∀ y ∉ B, σ.symm y ∉ A := fun y hy hA' ↦
      hy (by simpa using hσ (σ.symm y) hA')
    (⟨fun x ↦ ⟨σ x.1, hσ x.1 x.2⟩, fun y ↦ ⟨σ.symm y.1, hsymm_mem y.1 y.2⟩,
      fun x ↦ Subtype.ext (σ.symm_apply_apply x.1),
      fun y ↦ Subtype.ext (σ.apply_symm_apply y.1)⟩,
     ⟨fun x ↦ ⟨σ x.1, hcompl x.1 x.2⟩, fun y ↦ ⟨σ.symm y.1, hsymm_compl y.1 y.2⟩,
      fun x ↦ Subtype.ext (σ.symm_apply_apply x.1),
      fun y ↦ Subtype.ext (σ.apply_symm_apply y.1)⟩)
  let ofPair : (A ≃ B) × (Ac ≃ Bc) → Sub := fun ⟨e₁, e₂⟩ ↦ by
    let f : α → α := fun x ↦ if hx : x ∈ A then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, hx⟩).1
    let g : α → α := fun y ↦ if hy : y ∈ B then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y, hy⟩).1
    have hli : Function.LeftInverse g f := by
      intro x
      by_cases hx : x ∈ A
      · simp only [f, hx, ↓reduceDIte]
        have hy : (e₁ ⟨x, hx⟩).1 ∈ B := (e₁ ⟨x, hx⟩).2
        simp only [g, hy, ↓reduceDIte]
        exact congrArg Subtype.val (e₁.symm_apply_apply ⟨x, hx⟩)
      · simp only [f, hx, ↓reduceDIte]
        have hy : (e₂ ⟨x, hx⟩).1 ∉ B := (e₂ ⟨x, hx⟩).2
        simp only [g, hy, ↓reduceDIte]
        exact congrArg Subtype.val (e₂.symm_apply_apply ⟨x, hx⟩)
    have hri : Function.RightInverse g f := by
      intro y
      by_cases hy : y ∈ B
      · simp only [g, hy, ↓reduceDIte]
        have hx : (e₁.symm ⟨y, hy⟩).1 ∈ A := (e₁.symm ⟨y, hy⟩).2
        simp only [f, hx, ↓reduceDIte]
        exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
      · simp only [g, hy, ↓reduceDIte]
        have hx : (e₂.symm ⟨y, hy⟩).1 ∉ A := (e₂.symm ⟨y, hy⟩).2
        simp only [f, hx, ↓reduceDIte]
        exact congrArg Subtype.val (e₂.apply_symm_apply ⟨y, hy⟩)
    refine ⟨⟨f, g, hli, hri⟩, fun x hx ↦ ?_⟩
    dsimp only [Equiv.coe_fn_mk, f]
    simp only [hx, ↓reduceDIte]
    exact (e₁ ⟨x, hx⟩).2
  have hofPair_val : ∀ (p : (A ≃ B) × (Ac ≃ Bc)) (x : α),
      (ofPair p).1 x = if hx : x ∈ A then (p.1 ⟨x, hx⟩).1 else (p.2 ⟨x, hx⟩).1 :=
    fun _ _ ↦ rfl
  have htoPair1_val : ∀ (q : Sub) (x : A), ((toPair q).1 x).1 = q.1 x.1 := fun _ _ ↦ rfl
  have htoPair2_val : ∀ (q : Sub) (x : Ac), ((toPair q).2 x).1 = q.1 x.1 := fun _ _ ↦ rfl
  let e : Sub ≃ (A ≃ B) × (Ac ≃ Bc) :=
    { toFun := toPair
      invFun := ofPair
      left_inv := fun q ↦ by
        apply Subtype.ext; refine Equiv.ext fun x ↦ ?_
        refine (hofPair_val (toPair q) x).trans ?_
        by_cases hx : x ∈ A
        · simp only [hx, ↓reduceDIte]; exact htoPair1_val q ⟨x, hx⟩
        · simp only [hx, ↓reduceDIte]; exact htoPair2_val q ⟨x, hx⟩
      right_inv := fun ⟨e₁, e₂⟩ ↦ by
        apply Prod.ext
        · refine Equiv.ext fun x ↦ Subtype.ext ?_
          refine (htoPair1_val (ofPair (e₁, e₂)) x).trans ?_
          refine (hofPair_val (e₁, e₂) x.1).trans ?_
          simp only [x.2, ↓reduceDIte]
        · refine Equiv.ext fun x ↦ Subtype.ext ?_
          refine (htoPair2_val (ofPair (e₁, e₂)) x).trans ?_
          refine (hofPair_val (e₁, e₂) x.1).trans ?_
          simp only [x.2, ↓reduceDIte]
          rfl }
  rw [Fintype.card_congr e, Fintype.card_prod]
  have h1 : Fintype.card (A ≃ B) = r.factorial := by
    have he : (A ≃ B) ≃ Equiv.Perm A :=
      Equiv.equivCongr (Equiv.refl _)
        (Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hA, hB])).symm
    rw [Fintype.card_congr he, Fintype.card_perm, Fintype.card_coe, hA]
  have h2 : Fintype.card (Ac ≃ Bc) = (Fintype.card α - r).factorial := by
    have he : (Ac ≃ Bc) ≃ Equiv.Perm Ac :=
      Equiv.equivCongr (Equiv.refl _)
        (Fintype.equivOfCardEq (by rw [hAc, hBc])).symm
    rw [Fintype.card_congr he, Fintype.card_perm, hAc]
  rw [h1, h2]

/-- Exact probability that a uniform `σ : BipartitePairing m d` sends all half-edges of `S`
into `T` (where `S.card = T.card = s`) equals `1 / Nat.choose (m * d) (s * d)`. -/
theorem uniformProb_bipPairing_maps_subset {m d s : ℕ} (S T : Finset (Fin m))
    (hS : S.card = s) (hT : T.card = s) :
    uniformProb (fun σ : BipartitePairing m d ↦ ∀ u ∈ S, ∀ a : Fin d, (σ (u, a)).1 ∈ T) =
      1 / (Nat.choose (m * d) (s * d) : ℝ) := by
  classical
  let A : Finset (Fin m × Fin d) := S ×ˢ (Finset.univ : Finset (Fin d))
  let B : Finset (Fin m × Fin d) := T ×ˢ (Finset.univ : Finset (Fin d))
  have hA : A.card = s * d := by
    rw [Finset.card_product, hS, Finset.card_univ, Fintype.card_fin]
  have hB : B.card = s * d := by
    rw [Finset.card_product, hT, Finset.card_univ, Fintype.card_fin]
  have hsm : s ≤ m := by
    rw [← hS]
    exact (Finset.card_le_univ S).trans (by simp)
  have hfilt :
      (Finset.univ.filter fun σ : BipartitePairing m d ↦
        ∀ u ∈ S, ∀ a : Fin d, (σ (u, a)).1 ∈ T) =
      Finset.univ.filter fun σ : BipartitePairing m d ↦ ∀ x ∈ A, σ x ∈ B := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B, Finset.mem_product, and_true]
    exact ⟨fun h ⟨u, a⟩ hu ↦ h u hu a, fun h u hu a ↦ h (u, a) hu⟩
  rw [uniformProb_eq, hfilt, card_perm_maps_subset A B hA hB]
  have hcard_all : Fintype.card (BipartitePairing m d) = (m * d).factorial := by
    rw [Fintype.card_perm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcard_prod : Fintype.card (Fin m × Fin d) = m * d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hcard_all, hcard_prod]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right d hsm)
  have hchooseR : (Nat.choose (m * d) (s * d) : ℝ) *
      (((s * d).factorial * (m * d - s * d).factorial : ℕ) : ℝ) =
      ((m * d).factorial : ℝ) := by
    have h' : Nat.choose (m * d) (s * d) * ((s * d).factorial * (m * d - s * d).factorial) =
        (m * d).factorial := by
      linarith [mul_assoc (Nat.choose (m * d) (s * d)) (s * d).factorial (m * d - s * d).factorial]
    exact_mod_cast h'
  have hpos1 : (0 : ℝ) < ((m * d).factorial : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < (Nat.choose (m * d) (s * d) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.mul_le_mul_right d hsm))
  rw [div_eq_div_iff hpos1.ne' hpos2.ne', one_mul, ← hchooseR]
  ring

/-! ### Connectivity Lower Bound on `FixedBipGraph m d` -/

/-- A disconnected graph `G : FixedBipGraph m d` (`1 ≤ d`, `1 ≤ m`) admits balanced subsets
`S, T ⊆ Fin m` with `1 ≤ S.card = T.card ≤ m / 2` such that every edge out of `S` lands in `T`. -/
private theorem exists_closed_subset_of_not_connected {m d : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (G : FixedBipGraph m d) (hnc : ¬ G.1.Connected) :
    ∃ s ∈ Finset.Icc 1 (m / 2),
      ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
      ∃ T ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
        ∀ u ∈ S, ∀ v : Fin m,
          G.1.Adj (bipVertEquiv m (Sum.inl u)) (bipVertEquiv m (Sum.inr v)) → v ∈ T := by
  classical
  let x₀ : Fin (2 * m) := bipVertEquiv m (Sum.inl ⟨0, hm⟩)
  let C : Finset (Fin (2 * m)) := Finset.univ.filter fun y : Fin (2 * m) ↦ G.1.Reachable x₀ y
  have hx₀C : x₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl x₀⟩
  have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x₀, hx₀C⟩
  have : Nonempty (Fin (2 * m)) := ⟨x₀⟩
  have hC_lt : C.card < 2 * m := by
    have hnot_pre : ¬ G.1.Preconnected := fun hpre ↦ hnc ⟨hpre⟩
    unfold SimpleGraph.Preconnected at hnot_pre
    push Not at hnot_pre
    obtain ⟨a, b, hab⟩ := hnot_pre
    have hex_out : ∃ y : Fin (2 * m), y ∉ C := by
      by_cases ha : G.1.Reachable x₀ a
      · refine ⟨b, fun hb ↦ hab (ha.symm.trans (Finset.mem_filter.mp hb).2)⟩
      · exact ⟨a, fun haC ↦ ha (Finset.mem_filter.mp haC).2⟩
    obtain ⟨y, hy⟩ := hex_out
    have hss : C ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hEq ↦ hy (hEq ▸ Finset.mem_univ y)
    have hlt := Finset.card_lt_card hss
    rwa [Finset.card_univ, Fintype.card_fin] at hlt
  let S : Finset (Fin m) := Finset.univ.filter fun u : Fin m ↦ bipVertEquiv m (Sum.inl u) ∈ C
  let T : Finset (Fin m) := Finset.univ.filter fun v : Fin m ↦ bipVertEquiv m (Sum.inr v) ∈ C
  have hC_sum : S.card + T.card = C.card := by
    have hC1 : C.card = (Finset.univ.filter fun z : Fin m ⊕ Fin m ↦ bipVertEquiv m z ∈ C).card := by
      refine Finset.card_bij (fun x _ ↦ (bipVertEquiv m).symm x) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩
      · intro x₁ _ x₂ _ h; exact (bipVertEquiv m).symm.injective h
      · intro z hz
        exact ⟨bipVertEquiv m z, (Finset.mem_filter.mp hz).2, (bipVertEquiv m).symm_apply_apply z⟩
    rw [hC1]
    rw [Finset.card_filter (p := fun z : Fin m ⊕ Fin m ↦ bipVertEquiv m z ∈ C),
      Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]
  have hST_closed : ∀ u ∈ S, ∀ v : Fin m,
      G.1.Adj (bipVertEquiv m (Sum.inl u)) (bipVertEquiv m (Sum.inr v)) → v ∈ T := by
    intro u hu v hadj
    have huR : G.1.Reachable x₀ (bipVertEquiv m (Sum.inl u)) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huR.trans hadj.reachable⟩⟩
  have hTS_closed : ∀ v ∈ T, ∀ u : Fin m,
      G.1.Adj (bipVertEquiv m (Sum.inl u)) (bipVertEquiv m (Sum.inr v)) → u ∈ S := by
    intro v hv u hadj
    have hvR : G.1.Reachable x₀ (bipVertEquiv m (Sum.inr v)) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR.trans hadj.symm.reachable⟩⟩
  have hST_card : S.card = T.card := by
    have hL :
        (∑ u ∈ S, ∑ v ∈ T,
          if G.1.Adj (bipVertEquiv m (Sum.inl u)) (bipVertEquiv m (Sum.inr v)) then 1 else 0) =
        S.card * d := by
      have hrow : ∀ u ∈ S,
          (∑ v ∈ T,
            if G.1.Adj (bipVertEquiv m (Sum.inl u)) (bipVertEquiv m (Sum.inr v)) then 1 else 0) =
          d := by
        intro u hu
        have hsub :
            (∑ v ∈ T, if G.1.Adj (bipVertEquiv m (Sum.inl u))
                (bipVertEquiv m (Sum.inr v)) then 1 else 0) =
            ∑ v : Fin m, if G.1.Adj (bipVertEquiv m (Sum.inl u))
                (bipVertEquiv m (Sum.inr v)) then 1 else 0 := by
          refine Finset.sum_subset (Finset.subset_univ T) fun v _ hvT ↦ ?_
          have hnot : ¬ G.1.Adj (bipVertEquiv m (Sum.inl u)) (bipVertEquiv m (Sum.inr v)) :=
            fun hadj ↦ hvT (hST_closed u hu v hadj)
          simp [hnot]
        rw [hsub, ← Finset.card_filter]
        have hbij : (Finset.univ.filter fun v : Fin m ↦
            G.1.Adj (bipVertEquiv m (Sum.inl u)) (bipVertEquiv m (Sum.inr v))).card =
            (G.1.neighborFinset (bipVertEquiv m (Sum.inl u))).card := by
          refine Finset.card_bij (fun v _ ↦ bipVertEquiv m (Sum.inr v)) ?_ ?_ ?_
          · intro v hv
            exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hv).2
          · intro v₁ _ v₂ _ h; exact Sum.inr.inj ((bipVertEquiv m).injective h)
          · intro y hy
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
            have hxl : (bipVertEquiv m (Sum.inl u)).1 < m := by
              rw [bipVertEquiv_inl_val]; exact u.2
            have hyl : ¬ y.1 < m := (G.2.2 _ _ hadj).mp hxl
            refine ⟨⟨y.1 - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have hy_eq : bipVertEquiv m (Sum.inr ⟨y.1 - m, by omega⟩) = y := by
                ext; rw [bipVertEquiv_inr_val]; dsimp; omega
              rwa [hy_eq]
            · ext; rw [bipVertEquiv_inr_val]; dsimp; omega
        rw [hbij]
        exact (isDRegular_iff G.1 d).mp G.2.1 (bipVertEquiv m (Sum.inl u))
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
    have hR :
        (∑ v ∈ T, ∑ u ∈ S,
          if G.1.Adj (bipVertEquiv m (Sum.inl u)) (bipVertEquiv m (Sum.inr v)) then 1 else 0) =
        T.card * d := by
      have hrow : ∀ v ∈ T,
          (∑ u ∈ S,
            if G.1.Adj (bipVertEquiv m (Sum.inl u)) (bipVertEquiv m (Sum.inr v)) then 1 else 0) =
          d := by
        intro v hv
        have hsub :
            (∑ u ∈ S, if G.1.Adj (bipVertEquiv m (Sum.inl u))
                (bipVertEquiv m (Sum.inr v)) then 1 else 0) =
            ∑ u : Fin m, if G.1.Adj (bipVertEquiv m (Sum.inl u))
                (bipVertEquiv m (Sum.inr v)) then 1 else 0 := by
          refine Finset.sum_subset (Finset.subset_univ S) fun u _ huS ↦ ?_
          have hnot : ¬ G.1.Adj (bipVertEquiv m (Sum.inl u)) (bipVertEquiv m (Sum.inr v)) :=
            fun hadj ↦ huS (hTS_closed v hv u hadj)
          simp [hnot]
        rw [hsub, ← Finset.card_filter]
        have hbij : (Finset.univ.filter fun u : Fin m ↦
            G.1.Adj (bipVertEquiv m (Sum.inl u)) (bipVertEquiv m (Sum.inr v))).card =
            (G.1.neighborFinset (bipVertEquiv m (Sum.inr v))).card := by
          refine Finset.card_bij (fun u _ ↦ bipVertEquiv m (Sum.inl u)) ?_ ?_ ?_
          · intro u hu
            exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hu).2.symm
          · intro u₁ _ u₂ _ h; exact Sum.inl.inj ((bipVertEquiv m).injective h)
          · intro x hx
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hx
            have hyl : ¬ (bipVertEquiv m (Sum.inr v)).1 < m := by
              rw [bipVertEquiv_inr_val]; omega
            have hxl : x.1 < m := (G.2.2 _ _ hadj.symm).mpr hyl
            refine ⟨⟨x.1, hxl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have hx_eq : bipVertEquiv m (Sum.inl ⟨x.1, hxl⟩) = x := by
                ext; rw [bipVertEquiv_inl_val]
              rw [hx_eq]; exact hadj.symm
            · ext; rw [bipVertEquiv_inl_val]
        rw [hbij]
        exact (isDRegular_iff G.1 d).mp G.2.1 (bipVertEquiv m (Sum.inr v))
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_comm] at hL
    have heq : S.card * d = T.card * d := hL.symm.trans hR
    exact Nat.eq_of_mul_eq_mul_right hd heq
  have hS_bounds : 1 ≤ S.card ∧ S.card < m := by omega
  by_cases hle : S.card ≤ m / 2
  · refine ⟨S.card, Finset.mem_Icc.mpr ⟨hS_bounds.1, hle⟩,
      S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hST_card.symm⟩, hST_closed⟩
  · refine ⟨m - S.card, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Sᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_compl, Fintype.card_fin]⟩,
      Tᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_compl, Fintype.card_fin, hST_card]⟩, ?_⟩
    intro u hu v hadj
    rw [Finset.mem_compl] at hu ⊢
    intro hvT
    exact hu (hTS_closed v hvT u hadj)

/-- Connectivity probability lower bound on `FixedBipGraph m d`: for `3 ≤ d`, `16 * d ≤ m`,
and `12 * exp (2 * d^2) ≤ m`, at least `1 / 2` of all graphs in `FixedBipGraph m d` are
connected. -/
theorem connected_fixedBipGraph_prob_ge_half {m d : ℕ} (hd : 3 ≤ d) (hm : 16 * d ≤ m)
    (hm_exp : 12 * Real.exp (2 * (d : ℝ) ^ 2) ≤ (m : ℝ)) :
    (1 / 2 : ℝ) ≤ uniformProb (fun G : FixedBipGraph m d ↦ G.1.Connected) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hm4 : 4 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let P1 (s : ℕ) := (Finset.univ : Finset (Fin m)).powersetCard s
  let g : BipartitePairing m d → ℝ := fun σ ↦
    ∑ s ∈ Finset.Icc 1 (m / 2), ∑ S ∈ P1 s, ∑ T ∈ P1 s,
      if ∀ u ∈ S, ∀ a : Fin d, (σ (u, a)).1 ∈ T then (1 : ℝ) else 0
  have hg_nonneg : ∀ σ : BipartitePairing m d, 0 ≤ g σ := fun σ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> norm_num
  have hagree : ∀ (σ : BipartitePairing m d) (hσ : IsSimpleBipPairing σ),
      (if ¬ (bipPairingGraph σ).Connected then (1 : ℝ) else 0) ≤ g σ := by
    intro σ hσ
    by_cases hnc : ¬ (bipPairingGraph σ).Connected
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hnc)]
      let G : FixedBipGraph m d := ⟨bipPairingGraph σ, bipPairingGraph_mem_fixedBip σ hσ⟩
      obtain ⟨s, hs, S, hS, T, hT, hclosed⟩ :=
        exists_closed_subset_of_not_connected hd1 (by omega) G hnc
      have hmap : ∀ u ∈ S, ∀ a : Fin d, (σ (u, a)).1 ∈ T := by
        intro u hu a
        exact hclosed u hu (σ (u, a)).1
          ((bipPairingGraph_adj_inl_inr σ u (σ (u, a)).1).mpr ⟨a, rfl⟩)
      have hterm : (1 : ℝ) ≤
          ∑ T' ∈ P1 s, if ∀ u ∈ S, ∀ a : Fin d, (σ (u, a)).1 ∈ T' then (1 : ℝ) else 0 := by
        have h1 : (if ∀ u ∈ S, ∀ a : Fin d, (σ (u, a)).1 ∈ T then (1 : ℝ) else 0) = 1 :=
          ite_eq_left_of_eq_true _ _ (eq_true hmap)
        calc (1 : ℝ)
            = if ∀ u ∈ S, ∀ a : Fin d, (σ (u, a)).1 ∈ T then (1 : ℝ) else 0 := h1.symm
          _ ≤ ∑ T' ∈ P1 s,
                if ∀ u ∈ S, ∀ a : Fin d, (σ (u, a)).1 ∈ T' then (1 : ℝ) else 0 :=
              Finset.single_le_sum
                (f := fun T' ↦ if ∀ u ∈ S, ∀ a : Fin d, (σ (u, a)).1 ∈ T' then (1 : ℝ) else 0)
                (fun _ _ ↦ by split_ifs <;> norm_num) hT
      have hterm2 : (1 : ℝ) ≤
          ∑ S' ∈ P1 s, ∑ T' ∈ P1 s,
            if ∀ u ∈ S', ∀ a : Fin d, (σ (u, a)).1 ∈ T' then (1 : ℝ) else 0 :=
        hterm.trans (Finset.single_le_sum
          (f := fun S' ↦ ∑ T' ∈ P1 s,
            if ∀ u ∈ S', ∀ a : Fin d, (σ (u, a)).1 ∈ T' then (1 : ℝ) else 0)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) hS)
      exact hterm2.trans (Finset.single_le_sum
        (f := fun s' ↦ ∑ S' ∈ P1 s', ∑ T' ∈ P1 s',
          if ∀ u ∈ S', ∀ a : Fin d, (σ (u, a)).1 ∈ T' then (1 : ℝ) else 0)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) hs)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hnc)]; exact hg_nonneg σ
  have hexp_g : uniformExpect g ≤ 3 / (m : ℝ) := by
    have hlin : uniformExpect g =
        ∑ s ∈ Finset.Icc 1 (m / 2), ∑ S ∈ P1 s, ∑ T ∈ P1 s,
          1 / (Nat.choose (m * d) (s * d) : ℝ) := by
      rw [uniformExpect_eq]
      dsimp only [g]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hSc : S.card = s := (Finset.mem_powersetCard.mp hS).2
      have hTc : T.card = s := (Finset.mem_powersetCard.mp hT).2
      have hprob := uniformProb_bipPairing_maps_subset (d := d) S T hSc hTc
      rw [uniformProb_eq, ← Finset.sum_boole (R := ℝ)] at hprob
      exact hprob
    rw [hlin]
    have hterm_le : ∀ s ∈ Finset.Icc 1 (m / 2),
        (∑ _S ∈ P1 s, ∑ _T ∈ P1 s, (1 : ℝ) / (Nat.choose (m * d) (s * d) : ℝ)) ≤
          1 / (Nat.choose m s : ℝ) := by
      intro s hs
      have hsm : s ≤ m := by
        have := (Finset.mem_Icc.mp hs).2; omega
      have hP1c : (P1 s).card = Nat.choose m s := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, hP1c]
      have hc_pos : (0 : ℝ) < (Nat.choose m s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsm)
      have hc_ge1 : (1 : ℝ) ≤ (Nat.choose m s : ℝ) := by
        exact_mod_cast Nat.choose_pos hsm
      have hpow_ge : (Nat.choose m s : ℝ) ^ 3 ≤ (Nat.choose (m * d) (s * d) : ℝ) := by
        have h1 : (Nat.choose m s) ^ 3 ≤ (Nat.choose m s) ^ d :=
          Nat.pow_le_pow_right (Nat.choose_pos hsm) hd
        have h2 : (Nat.choose m s) ^ d ≤ Nat.choose (m * d) (s * d) :=
          choose_pow_le_choose_mul m s d
        exact_mod_cast h1.trans h2
      have hmd_pos : (0 : ℝ) < (Nat.choose (m * d) (s * d) : ℝ) := by
        have : (0 : ℝ) < (Nat.choose m s : ℝ) ^ 3 := by positivity
        linarith
      calc (Nat.choose m s : ℝ) * ((Nat.choose m s : ℝ) * (1 / (Nat.choose (m * d) (s * d) : ℝ)))
          = (Nat.choose m s : ℝ) ^ 2 / (Nat.choose (m * d) (s * d) : ℝ) := by ring
        _ ≤ (Nat.choose m s : ℝ) ^ 2 / (Nat.choose m s : ℝ) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
        _ = 1 / (Nat.choose m s : ℝ) := by field_simp
    calc (∑ s ∈ Finset.Icc 1 (m / 2), ∑ S ∈ P1 s, ∑ T ∈ P1 s,
            (1 : ℝ) / (Nat.choose (m * d) (s * d) : ℝ))
        ≤ ∑ s ∈ Finset.Icc 1 (m / 2), (1 : ℝ) / (Nat.choose m s : ℝ) :=
          Finset.sum_le_sum hterm_le
      _ = 1 / (Nat.choose m 1 : ℝ) +
          ∑ s ∈ Finset.Icc 2 (m / 2), (1 : ℝ) / (Nat.choose m s : ℝ) := by
          have h1mem : (1 : ℕ) ∈ Finset.Icc 1 (m / 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
          rw [← Finset.add_sum_erase _ _ h1mem]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext s; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      _ ≤ 1 / (m : ℝ) + ∑ _s ∈ Finset.Icc 2 (m / 2), (1 : ℝ) / (Nat.choose m 2 : ℝ) := by
          rw [Nat.choose_one_right]
          refine add_le_add le_rfl (Finset.sum_le_sum fun s hs ↦ ?_)
          have hsI := Finset.mem_Icc.mp hs
          have hc2_pos : (0 : ℝ) < (Nat.choose m 2 : ℝ) :=
            Nat.cast_pos.mpr (Nat.choose_pos (by omega))
          have hle : (Nat.choose m 2 : ℝ) ≤ (Nat.choose m s : ℝ) := by
            exact_mod_cast choose_two_le_choose hsI.1 (by omega)
          exact div_le_div_of_nonneg_left zero_le_one hc2_pos hle
      _ ≤ 3 / (m : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
          have hc2 : (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
            rw [Nat.choose_two_right]
            have heven : 2 ∣ m * (m - 1) := by
              rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · exact ⟨k * (k + k - 1), by ring⟩
              · refine ⟨(2 * k + 1) * k, ?_⟩; simp only [Nat.add_sub_cancel]; ring
            obtain ⟨q, hq⟩ := heven
            have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            have hqR : (m : ℝ) * ((m : ℝ) - 1) = 2 * (q : ℝ) := by
              rw [← hm1]; exact_mod_cast hq
            rw [hq, Nat.mul_div_cancel_left _ (by omega)]
            linarith
          have hcnt_le : ((m / 2 + 1 - 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
            have h1 : 2 * (m / 2 + 1 - 2) ≤ m := by omega
            have h1R : (2 : ℝ) * ((m / 2 + 1 - 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
            linarith
          have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
            have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
            linarith
          have hc2_pos : (0 : ℝ) < (Nat.choose m 2 : ℝ) := by rw [hc2]; positivity
          have hterm2 : ((m / 2 + 1 - 2 : ℕ) : ℝ) * (1 / (Nat.choose m 2 : ℝ)) ≤ 2 / (m : ℝ) := by
            calc ((m / 2 + 1 - 2 : ℕ) : ℝ) * (1 / (Nat.choose m 2 : ℝ))
                ≤ ((m : ℝ) / 2) * (1 / (Nat.choose m 2 : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcnt_le (by positivity)
              _ = 1 / ((m : ℝ) - 1) := by rw [hc2]; field_simp
              _ ≤ 2 / (m : ℝ) := by
                  rw [div_le_div_iff₀ hm1_pos hm_pos]
                  have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
                  linarith
          have hadd : (1 : ℝ) / (m : ℝ) + 2 / (m : ℝ) = 3 / (m : ℝ) := by ring
          linarith
  have hnc_prob : uniformProb (fun G : FixedBipGraph m d ↦ ¬ G.1.Connected) ≤ 1 / 2 := by
    have hprob_eq :
        uniformProb (fun G : FixedBipGraph m d ↦ ¬ G.1.Connected) =
        uniformExpect (fun G : FixedBipGraph m d ↦ if ¬ G.1.Connected then (1 : ℝ) else 0) := by
      rw [uniformProb_eq, uniformExpect_eq, Finset.sum_boole (R := ℝ)]
    rw [hprob_eq]
    have htrans := uniformExpect_fixedBipGraph_le (simple_bipPairing_prob_pos hd1 hm)
      (fun G : FixedBipGraph m d ↦ if ¬ G.1.Connected then (1 : ℝ) else 0) g hg_nonneg hagree
    have hsp := simple_bipPairing_prob_ge hd1 hm
    have hsp_pos : (0 : ℝ) < (1 / 2 : ℝ) * Real.exp (-2 * (d : ℝ) ^ 2) := by positivity
    have hexp_inv : (Real.exp (-2 * (d : ℝ) ^ 2))⁻¹ = Real.exp (2 * (d : ℝ) ^ 2) := by
      rw [← Real.exp_neg]; congr 1; ring
    calc uniformExpect (fun G : FixedBipGraph m d ↦ if ¬ G.1.Connected then (1 : ℝ) else 0)
        ≤ uniformExpect g / uniformProb (IsSimpleBipPairing (m := m) (d := d)) := htrans
      _ ≤ (3 / (m : ℝ)) / ((1 / 2 : ℝ) * Real.exp (-2 * (d : ℝ) ^ 2)) := by
          have hg_nn : 0 ≤ uniformExpect g := by
            rw [uniformExpect_eq]
            exact div_nonneg (Finset.sum_nonneg fun σ _ ↦ hg_nonneg σ) (Nat.cast_nonneg _)
          calc uniformExpect g / uniformProb (IsSimpleBipPairing (m := m) (d := d))
              ≤ (3 / (m : ℝ)) / uniformProb (IsSimpleBipPairing (m := m) (d := d)) :=
                div_le_div_of_nonneg_right hexp_g (simple_bipPairing_prob_pos hd1 hm).le
            _ ≤ (3 / (m : ℝ)) / ((1 / 2 : ℝ) * Real.exp (-2 * (d : ℝ) ^ 2)) :=
                div_le_div_of_nonneg_left (by positivity) hsp_pos hsp
      _ = (6 * Real.exp (2 * (d : ℝ) ^ 2)) / (m : ℝ) := by
          rw [div_eq_mul_inv, mul_inv, hexp_inv]; ring
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hm_pos]; linarith
  have : Nonempty (FixedBipGraph m d) := nonempty_fixedBipGraph hd1 hm
  have hnot := uniformProb_not (α := FixedBipGraph m d)
    (fun G : FixedBipGraph m d ↦ G.1.Connected)
  linarith

/-! ### Ordered Balanced Bipartitions and Full-Ensemble Transfer -/

/-- Relabeling a simple graph `G` along a vertex permutation `π` via `comap π.symm`. -/
private def permGraph {α : Type*} (π : Equiv.Perm α) (G : SimpleGraph α) : SimpleGraph α :=
  G.comap π.symm.toEmbedding

private def permGraph_iso {α : Type*} (π : Equiv.Perm α) (G : SimpleGraph α) :
    permGraph π G ≃g G :=
  { toEquiv := π.symm
    map_rel_iff' := Iff.rfl }

private theorem permGraph_isDRegular {n d : ℕ} (π : Equiv.Perm (Fin n))
    (G : SimpleGraph (Fin n)) (hreg : IsDRegular G d) : IsDRegular (permGraph π G) d := by
  classical
  rw [isDRegular_iff]
  intro x
  have hbij : (permGraph π G).neighborFinset x ≃ G.neighborFinset (π.symm x) :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨π.symm y, (SimpleGraph.mem_neighborFinset G _ _).mpr
        ((SimpleGraph.mem_neighborFinset (permGraph π G) x y).mp hy)⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨π y, (SimpleGraph.mem_neighborFinset (permGraph π G) x _).mpr (by
        change G.Adj (π.symm x) (π.symm (π y))
        rw [π.symm_apply_apply]
        exact (SimpleGraph.mem_neighborFinset G _ _).mp hy)⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (π.apply_symm_apply y)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (π.symm_apply_apply y) }
  rw [SimpleGraph.degree, ← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_coe]
  exact (isDRegular_iff G d).mp hreg (π.symm x)

/-- The finite set of ordered balanced bipartitions (represented by the left part `L` of size `m`)
of a $d$-regular bipartite graph `G : BipartiteRegularGraph (2 * m) d`. -/
noncomputable def orderedBipartitions {m d : ℕ} (G : BipartiteRegularGraph (2 * m) d) :
    Finset (Finset (Fin (2 * m))) := by
  classical
  exact Finset.univ.filter fun L : Finset (Fin (2 * m)) ↦
    L.card = m ∧ ∀ x y : Fin (2 * m), G.1.Adj x y → (x ∈ L ↔ y ∉ L)

/-- Every $d$-regular bipartite graph (`1 ≤ d`, `1 ≤ m`) has at least `2` ordered balanced
bipartitions (`L` and `Lᶜ`). -/
theorem card_orderedBipartitions_ge_two {m d : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (G : BipartiteRegularGraph (2 * m) d) :
    2 ≤ (orderedBipartitions G).card := by
  classical
  obtain ⟨s, t, hst⟩ := G.2.2.exists_isBipartiteWith
  let L : Finset (Fin (2 * m)) := Finset.univ.filter fun x : Fin (2 * m) ↦ x ∈ s
  have hL_bip : ∀ x y : Fin (2 * m), G.1.Adj x y → (x ∈ L ↔ y ∉ L) := by
    intro x y hadj
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hst.mem_of_adj hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hy' : y ∉ s := fun hys ↦ Set.disjoint_left.mp hst.disjoint hys hy
      simp [hx, hy']
    · have hx' : x ∉ s := fun hxs ↦ Set.disjoint_left.mp hst.disjoint hxs hx
      simp [hx', hy]
  have hL_card : L.card = m := by
    have hL_cnt :
        (∑ x ∈ L, ∑ y ∈ Lᶜ, if G.1.Adj x y then 1 else 0) = L.card * d := by
      have hrow : ∀ x ∈ L, (∑ y ∈ Lᶜ, if G.1.Adj x y then 1 else 0) = d := by
        intro x hx
        have hsub :
            (∑ y ∈ Lᶜ, if G.1.Adj x y then 1 else 0) =
            ∑ y : Fin (2 * m), if G.1.Adj x y then 1 else 0 := by
          refine Finset.sum_subset (Finset.subset_univ Lᶜ) fun y _ hyc ↦ ?_
          have hyL : y ∈ L := by simpa [Finset.mem_compl] using hyc
          have hnot : ¬ G.1.Adj x y := fun hadj ↦ ((hL_bip x y hadj).mp hx) hyL
          simp [hnot]
        rw [hsub, ← Finset.card_filter]
        have hnf : Finset.univ.filter (fun y : Fin (2 * m) ↦ G.1.Adj x y) =
            G.1.neighborFinset x := by
          ext y; simp [SimpleGraph.mem_neighborFinset]
        rw [hnf]
        exact (isDRegular_iff G.1 d).mp G.2.1 x
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
    have hR_cnt :
        (∑ y ∈ Lᶜ, ∑ x ∈ L, if G.1.Adj x y then 1 else 0) = Lᶜ.card * d := by
      have hrow : ∀ y ∈ Lᶜ, (∑ x ∈ L, if G.1.Adj x y then 1 else 0) = d := by
        intro y hy
        have hy' : y ∉ L := Finset.mem_compl.mp hy
        have hsub :
            (∑ x ∈ L, if G.1.Adj x y then 1 else 0) =
            ∑ x : Fin (2 * m), if G.1.Adj x y then 1 else 0 := by
          refine Finset.sum_subset (Finset.subset_univ L) fun x _ hxL ↦ ?_
          have hnot : ¬ G.1.Adj x y := fun hadj ↦ hxL ((hL_bip x y hadj).mpr hy')
          simp [hnot]
        rw [hsub, ← Finset.card_filter]
        have hnf : Finset.univ.filter (fun x : Fin (2 * m) ↦ G.1.Adj x y) =
            G.1.neighborFinset y := by
          ext x; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
        rw [hnf]
        exact (isDRegular_iff G.1 d).mp G.2.1 y
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_comm] at hL_cnt
    have hEq : L.card = Lᶜ.card := Nat.eq_of_mul_eq_mul_right hd (hL_cnt.symm.trans hR_cnt)
    have hsum : L.card + Lᶜ.card = 2 * m := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    omega
  have hL_mem : L ∈ orderedBipartitions G := by
    unfold orderedBipartitions
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_card, hL_bip⟩
  have hLc_mem : Lᶜ ∈ orderedBipartitions G := by
    unfold orderedBipartitions
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin, hL_card]; omega
    · intro x y hadj
      simp only [Finset.mem_compl, not_not]
      exact (hL_bip x y hadj).not_left
  have hne : L ≠ Lᶜ := by
    intro hEq
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
    have hx' : x ∈ Lᶜ := hEq ▸ hx
    exact (Finset.mem_compl.mp hx') hx
  have hsub : ({L, Lᶜ} : Finset _) ⊆ orderedBipartitions G := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl <;> assumption
  calc 2 = ({L, Lᶜ} : Finset _).card := (Finset.card_pair hne).symm
    _ ≤ (orderedBipartitions G).card := Finset.card_le_card hsub

/-- Every connected $d$-regular bipartite graph (`1 ≤ d`, `1 ≤ m`) has exactly `2` ordered
balanced bipartitions. -/
theorem card_orderedBipartitions_eq_two_of_connected {m d : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (G : BipartiteRegularGraph (2 * m) d) (hconn : G.1.Connected) :
    (orderedBipartitions G).card = 2 := by
  classical
  apply le_antisymm _ (card_orderedBipartitions_ge_two hd hm G)
  let x₀ : Fin (2 * m) := ⟨0, by omega⟩
  have hinj : Set.InjOn (fun L : Finset (Fin (2 * m)) ↦ decide (x₀ ∈ L))
      (orderedBipartitions G : Set (Finset (Fin (2 * m)))) := by
    intro L₁ hL₁ L₂ hL₂ hdec
    have hL₁' : L₁.card = m ∧ ∀ x y : Fin (2 * m), G.1.Adj x y → (x ∈ L₁ ↔ y ∉ L₁) := by
      simpa [orderedBipartitions] using hL₁
    have hL₂' : L₂.card = m ∧ ∀ x y : Fin (2 * m), G.1.Adj x y → (x ∈ L₂ ↔ y ∉ L₂) := by
      simpa [orderedBipartitions] using hL₂
    have h1 := hL₁'.2
    have h2 := hL₂'.2
    have hx₀ : x₀ ∈ L₁ ↔ x₀ ∈ L₂ := by
      simpa using congrArg (· = true) hdec
    have hwalk : ∀ {a b : Fin (2 * m)}, G.1.Walk a b → (a ∈ L₁ ↔ a ∈ L₂) → (b ∈ L₁ ↔ b ∈ L₂) := by
      intro a b W
      induction W with
      | nil => exact id
      | cons hadj _ ih =>
        intro ha
        apply ih
        have hstep1 := h1 _ _ hadj
        have hstep2 := h2 _ _ hadj
        tauto
    ext y
    obtain ⟨W⟩ := hconn x₀ y
    exact hwalk W hx₀
  calc (orderedBipartitions G).card
      = ((orderedBipartitions G).image (fun L ↦ decide (x₀ ∈ L))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_univ _
    _ = 2 := rfl

/-- Exact double-counting identity linking `orderedBipartitions` on
`BipartiteRegularGraph (2 * m) d` to `FixedBipGraph m d` for any iso-invariant `f`. -/
theorem sum_orderedBipartitions_eq {m d : ℕ} (f : SimpleGraph (Fin (2 * m)) → ℝ)
    (hf_iso : ∀ G H : SimpleGraph (Fin (2 * m)), Nonempty (G ≃g H) → f G = f H) :
    (∑ G : BipartiteRegularGraph (2 * m) d, ((orderedBipartitions G).card : ℝ) * f G.1) =
      (Nat.choose (2 * m) m : ℝ) * ∑ H : FixedBipGraph m d, f H.1 := by
  classical
  let L0 : Finset (Fin (2 * m)) := Finset.univ.filter fun x : Fin (2 * m) ↦ x.1 < m
  have hL0 : L0.card = m := by
    have hbij : L0.card = (Finset.univ : Finset (Fin m)).card :=
      Finset.card_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun x₁ _ x₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
        (fun u _ ↦ ⟨⟨u.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  let P := (Finset.univ : Finset (Fin (2 * m))).powersetCard m
  have hP_card : P.card = Nat.choose (2 * m) m := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hswap :
      (∑ G : BipartiteRegularGraph (2 * m) d, ((orderedBipartitions G).card : ℝ) * f G.1) =
      ∑ L ∈ P, ∑ G ∈ Finset.univ.filter (fun G : BipartiteRegularGraph (2 * m) d ↦
          L ∈ orderedBipartitions G), f G.1 := by
    have h1 : ∀ G : BipartiteRegularGraph (2 * m) d,
        ((orderedBipartitions G).card : ℝ) * f G.1 =
        ∑ L ∈ P, if L ∈ orderedBipartitions G then f G.1 else 0 := by
      intro G
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine congrArg (fun S : Finset (Finset (Fin (2 * m))) ↦ (S.card : ℝ) * f G.1) ?_
      ext L
      simp only [Finset.mem_filter, P, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun h ↦ ⟨(by simpa [orderedBipartitions] using h : L.card = m ∧ _).1, h⟩,
        fun h ↦ h.2⟩
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ ↦ by rw [Finset.sum_filter]
  rw [hswap]
  have hfiber : ∀ L ∈ P,
      (∑ G ∈ Finset.univ.filter (fun G : BipartiteRegularGraph (2 * m) d ↦
          L ∈ orderedBipartitions G), f G.1) =
      ∑ H : FixedBipGraph m d, f H.1 := by
    intro L hL
    have hLc : L.card = m := (Finset.mem_powersetCard.mp hL).2
    have hL0c : Fintype.card {x : Fin (2 * m) // x ∉ L0} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hL0]; omega
    have hLcc : Fintype.card {x : Fin (2 * m) // x ∉ L} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hLc]; omega
    let e₁ : L0 ≃ L := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hL0, hLc])
    let e₂ : {x : Fin (2 * m) // x ∉ L0} ≃ {x : Fin (2 * m) // x ∉ L} :=
      Fintype.equivOfCardEq (by rw [hL0c, hLcc])
    let πf : Fin (2 * m) → Fin (2 * m) := fun x ↦
      if hx : x ∈ L0 then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, hx⟩).1
    let πg : Fin (2 * m) → Fin (2 * m) := fun y ↦
      if hy : y ∈ L then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y, hy⟩).1
    let π : Equiv.Perm (Fin (2 * m)) :=
      { toFun := πf
        invFun := πg
        left_inv := fun x ↦ by
          by_cases hx : x ∈ L0
          · simp only [πf, hx, ↓reduceDIte]
            have hy : (e₁ ⟨x, hx⟩).1 ∈ L := (e₁ ⟨x, hx⟩).2
            simp only [πg, hy, ↓reduceDIte]
            exact congrArg Subtype.val (e₁.symm_apply_apply ⟨x, hx⟩)
          · simp only [πf, hx, ↓reduceDIte]
            have hy : (e₂ ⟨x, hx⟩).1 ∉ L := (e₂ ⟨x, hx⟩).2
            simp only [πg, hy, ↓reduceDIte]
            exact congrArg Subtype.val (e₂.symm_apply_apply ⟨x, hx⟩)
        right_inv := fun y ↦ by
          by_cases hy : y ∈ L
          · simp only [πg, hy, ↓reduceDIte]
            have hx : (e₁.symm ⟨y, hy⟩).1 ∈ L0 := (e₁.symm ⟨y, hy⟩).2
            simp only [πf, hx, ↓reduceDIte]
            exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
          · simp only [πg, hy, ↓reduceDIte]
            have hx : (e₂.symm ⟨y, hy⟩).1 ∉ L0 := (e₂.symm ⟨y, hy⟩).2
            simp only [πf, hx, ↓reduceDIte]
            exact congrArg Subtype.val (e₂.apply_symm_apply ⟨y, hy⟩) }
    have hπ_mem : ∀ x : Fin (2 * m), π x ∈ L ↔ x.1 < m := by
      intro x
      by_cases hx : x ∈ L0
      · have hxlt : x.1 < m := (Finset.mem_filter.mp hx).2
        have hmem : π x ∈ L := by
          dsimp only [π, Equiv.coe_fn_mk, πf]; simp only [hx, ↓reduceDIte]; exact (e₁ ⟨x, hx⟩).2
        simp [hxlt, hmem]
      · have hxge : ¬ x.1 < m := fun hlt ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        have hnot : π x ∉ L := by
          dsimp only [π, Equiv.coe_fn_mk, πf]; simp only [hx, ↓reduceDIte]; exact (e₂ ⟨x, hx⟩).2
        simp [hxge, hnot]
    have hπ_symm_mem : ∀ y : Fin (2 * m), (π.symm y).1 < m ↔ y ∈ L := fun y ↦ by
      have := hπ_mem (π.symm y); rw [π.apply_symm_apply] at this; exact this.symm
    symm
    refine Finset.sum_bij
      (fun H _ ↦ (⟨permGraph π H.1, permGraph_isDRegular π H.1 H.2.1,
        ⟨⟨fun x ↦ if x ∈ L then (0 : Fin 2) else 1, fun {x y} hadj ↦ by
          have hH := H.2.2 (π.symm x) (π.symm y) hadj
          rw [hπ_symm_mem x, hπ_symm_mem y] at hH
          by_cases hx : x ∈ L
          · simp [hx, hH.mp hx]
          · have hy : y ∈ L := by by_contra hny; exact hx (hH.mpr hny)
            simp [hx, hy]⟩⟩⟩ :
        BipartiteRegularGraph (2 * m) d))
      ?_ ?_ ?_ ?_
    · intro H _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold orderedBipartitions
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLc, fun x y hadj ↦ ?_⟩
      have hH := H.2.2 (π.symm x) (π.symm y) hadj
      rwa [hπ_symm_mem x, hπ_symm_mem y] at hH
    · intro H₁ _ H₂ _ hEq
      have hG : permGraph π H₁.1 = permGraph π H₂.1 := congrArg Subtype.val hEq
      apply Subtype.ext; ext x y
      have hxy := congrArg (fun G : SimpleGraph (Fin (2 * m)) ↦ G.Adj (π x) (π y)) hG
      dsimp only [permGraph, SimpleGraph.comap_adj, Equiv.coe_toEmbedding] at hxy
      simpa [π.symm_apply_apply] using hxy
    · intro G hG
      have hLG : L ∈ orderedBipartitions G := (Finset.mem_filter.mp hG).2
      have hLG' : L.card = m ∧ ∀ x y : Fin (2 * m), G.1.Adj x y → (x ∈ L ↔ y ∉ L) := by
        simpa [orderedBipartitions] using hLG
      have hLbip := hLG'.2
      let H : FixedBipGraph m d :=
        ⟨permGraph π.symm G.1, permGraph_isDRegular π.symm G.1 G.2.1, fun x y hadj ↦ by
          have h1 := hLbip (π x) (π y) hadj
          rwa [hπ_mem x, hπ_mem y] at h1⟩
      refine ⟨H, Finset.mem_univ _, Subtype.ext ?_⟩
      ext x y
      dsimp only [H, permGraph, SimpleGraph.comap_adj, Equiv.coe_toEmbedding]
      simp
    · intro H _
      exact (hf_iso (permGraph π H.1) H.1 ⟨permGraph_iso π H.1⟩).symm
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, nsmul_eq_mul, hP_card]

/-- Full-ensemble expectation transfer from `FixedBipGraph m d` to
`BipartiteRegularGraph (2 * m) d`: for any nonneg isomorphism-invariant `f`, `3 ≤ d`,
`16 * d ≤ m`, `12 * exp (2 d^2) ≤ m`,
`𝔼_{G ∈ G^{bi}_{2m, d}}[f(G)] ≤ 2 * 𝔼_{H ∈ Fix_{m, d}}[f(H)]`. -/
theorem uniformExpect_bipartiteRegularGraph_le {m d : ℕ} (hd : 3 ≤ d) (hm : 16 * d ≤ m)
    (hm_exp : 12 * Real.exp (2 * (d : ℝ) ^ 2) ≤ (m : ℝ))
    (f : SimpleGraph (Fin (2 * m)) → ℝ)
    (hf_nonneg : ∀ G : SimpleGraph (Fin (2 * m)), 0 ≤ f G)
    (hf_iso : ∀ G H : SimpleGraph (Fin (2 * m)), Nonempty (G ≃g H) → f G = f H) :
    uniformExpect (fun G : BipartiteRegularGraph (2 * m) d ↦ f G.1) ≤
      2 * uniformExpect (fun H : FixedBipGraph m d ↦ f H.1) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hm1 : 1 ≤ m := by omega
  have hC_pos : (0 : ℝ) < (Nat.choose (2 * m) m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hFix_ne : Nonempty (FixedBipGraph m d) := nonempty_fixedBipGraph hd1 hm
  have hFix_pos : (0 : ℝ) < (Fintype.card (FixedBipGraph m d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  -- Upper bound on numerator: `2 * ∑_{G ∈ G^{bi}} f(G) ≤ C(2m, m) * ∑_{H ∈ Fix} f(H)`
  have hnum :
      2 * (∑ G : BipartiteRegularGraph (2 * m) d, f G.1) ≤
        (Nat.choose (2 * m) m : ℝ) * ∑ H : FixedBipGraph m d, f H.1 := by
    rw [← sum_orderedBipartitions_eq f hf_iso, Finset.mul_sum]
    refine Finset.sum_le_sum fun G _ ↦ ?_
    have hge2 : (2 : ℝ) ≤ ((orderedBipartitions G).card : ℝ) := by
      exact_mod_cast card_orderedBipartitions_ge_two hd1 hm1 G
    exact mul_le_mul_of_nonneg_right hge2 (hf_nonneg G.1)
  -- Lower bound on denominator via connected graphs:
  -- `2 * |G^{bi}| ≥ 2 * |G^{bi}_conn| = C(2m, m) * |Fix_conn| ≥ (C(2m, m) / 2) * |Fix|`
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  let indConn : SimpleGraph (Fin (2 * m)) → ℝ := fun G ↦ if G.Connected then 1 else 0
  have hind_iso : ∀ G H : SimpleGraph (Fin (2 * m)), Nonempty (G ≃g H) → indConn G = indConn H := by
    intro G H ⟨φ⟩
    dsimp only [indConn]
    have hiff : G.Connected ↔ H.Connected := by
      constructor <;> intro hc
      · exact ⟨fun a b ↦ by
          obtain ⟨W⟩ := hc (φ.symm a) (φ.symm b)
          have hW := (W.map φ.toHom).reachable
          simpa using hW⟩
      · exact ⟨fun a b ↦ by
          obtain ⟨W⟩ := hc (φ a) (φ b)
          have hW := (W.map φ.symm.toHom).reachable
          simpa using hW⟩
    by_cases hG : G.Connected
    · simp [hG, hiff.mp hG]
    · simp [hG, mt hiff.mpr hG]
  have hconn_eq := sum_orderedBipartitions_eq (d := d) indConn hind_iso
  have hconn_lhs :
      (∑ G : BipartiteRegularGraph (2 * m) d, ((orderedBipartitions G).card : ℝ) * indConn G.1) ≤
        2 * (Fintype.card (BipartiteRegularGraph (2 * m) d) : ℝ) := by
    have hterm : ∀ G : BipartiteRegularGraph (2 * m) d,
        ((orderedBipartitions G).card : ℝ) * indConn G.1 ≤ 2 := by
      intro G
      dsimp only [indConn]
      by_cases hc : G.1.Connected
      · simp only [hc, ↓reduceIte, mul_one]
        exact_mod_cast (card_orderedBipartitions_eq_two_of_connected hd1 hm1 G hc).le
      · simp only [hc, ↓reduceIte, mul_zero]; norm_num
    calc _ ≤ ∑ _G : BipartiteRegularGraph (2 * m) d, (2 : ℝ) := Finset.sum_le_sum fun G _ ↦ hterm G
      _ = 2 * (Fintype.card (BipartiteRegularGraph (2 * m) d) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hconn_rhs :
      (1 / 2 : ℝ) * (Fintype.card (FixedBipGraph m d) : ℝ) ≤
        ∑ H : FixedBipGraph m d, indConn H.1 := by
    have hp := connected_fixedBipGraph_prob_ge_half hd hm hm_exp
    rw [uniformProb_eq, ← Finset.sum_boole (R := ℝ), le_div_iff₀ hFix_pos] at hp
    simpa [indConn] using hp
  have hden :
      ((Nat.choose (2 * m) m : ℝ) / 4) * (Fintype.card (FixedBipGraph m d) : ℝ) ≤
        (Fintype.card (BipartiteRegularGraph (2 * m) d) : ℝ) := by
    have h1 : (Nat.choose (2 * m) m : ℝ) * ((1 / 2 : ℝ) * (Fintype.card (FixedBipGraph m d) : ℝ)) ≤
        2 * (Fintype.card (BipartiteRegularGraph (2 * m) d) : ℝ) := by
      calc _ ≤ (Nat.choose (2 * m) m : ℝ) * ∑ H : FixedBipGraph m d, indConn H.1 :=
              mul_le_mul_of_nonneg_left hconn_rhs hC_pos.le
        _ = _ := hconn_eq.symm
        _ ≤ _ := hconn_lhs
    linarith
  have hG_pos : (0 : ℝ) < (Fintype.card (BipartiteRegularGraph (2 * m) d) : ℝ) := by
    have hpos_lhs : (0 : ℝ) < ((Nat.choose (2 * m) m : ℝ) / 4) *
        (Fintype.card (FixedBipGraph m d) : ℝ) := by positivity
    linarith
  rw [uniformExpect_eq, uniformExpect_eq]
  have hsum_nn : 0 ≤ ∑ H : FixedBipGraph m d, f H.1 :=
    Finset.sum_nonneg fun H _ ↦ hf_nonneg H.1
  calc (∑ G : BipartiteRegularGraph (2 * m) d, f G.1) /
          (Fintype.card (BipartiteRegularGraph (2 * m) d) : ℝ)
      ≤ (((Nat.choose (2 * m) m : ℝ) / 2) * ∑ H : FixedBipGraph m d, f H.1) /
          (Fintype.card (BipartiteRegularGraph (2 * m) d) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hG_pos.le
    _ ≤ (((Nat.choose (2 * m) m : ℝ) / 2) * ∑ H : FixedBipGraph m d, f H.1) /
          (((Nat.choose (2 * m) m : ℝ) / 4) * (Fintype.card (FixedBipGraph m d) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 2 * ((∑ H : FixedBipGraph m d, f H.1) / (Fintype.card (FixedBipGraph m d) : ℝ)) := by
        field_simp; ring

/-- Full-ensemble probability transfer from `FixedBipGraph m d` to `BipartiteRegularGraph (2 * m) d`
for any isomorphism-invariant event `Q`. -/
theorem uniformProb_bipartiteRegularGraph_le {m d : ℕ} (hd : 3 ≤ d) (hm : 16 * d ≤ m)
    (hm_exp : 12 * Real.exp (2 * (d : ℝ) ^ 2) ≤ (m : ℝ))
    (Q : SimpleGraph (Fin (2 * m)) → Prop)
    (hQ_iso : ∀ G H : SimpleGraph (Fin (2 * m)), Nonempty (G ≃g H) → (Q G ↔ Q H)) :
    uniformProb (fun G : BipartiteRegularGraph (2 * m) d ↦ Q G.1) ≤
      2 * uniformProb (fun H : FixedBipGraph m d ↦ Q H.1) := by
  classical
  let f : SimpleGraph (Fin (2 * m)) → ℝ := fun G ↦ if Q G then 1 else 0
  have hf_iso : ∀ G H : SimpleGraph (Fin (2 * m)), Nonempty (G ≃g H) → f G = f H := by
    intro G H hφ
    dsimp only [f]
    by_cases hG : Q G
    · simp [hG, (hQ_iso G H hφ).mp hG]
    · simp [hG, mt (hQ_iso G H hφ).mpr hG]
  have h := uniformExpect_bipartiteRegularGraph_le hd hm hm_exp f
    (fun G ↦ by dsimp only [f]; split_ifs <;> norm_num) hf_iso
  simpa [uniformProb_eq, uniformExpect_eq, f, Finset.sum_boole (R := ℝ)] using h

/-- Existence of $d$-regular bipartite simple graphs on `2 * m` vertices for `1 ≤ d`,
`16 * d ≤ m`. -/
theorem nonempty_bipartiteRegularGraph {m d : ℕ} (hd : 1 ≤ d) (hm : 16 * d ≤ m) :
    Nonempty (BipartiteRegularGraph (2 * m) d) := by
  obtain ⟨H⟩ := nonempty_fixedBipGraph hd hm
  exact ⟨⟨H.1, H.2.1, fixedBipGraph_isBipartite H⟩⟩

end Papers.arxiv_2011_13420

end
