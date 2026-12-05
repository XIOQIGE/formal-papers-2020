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

public import Papers.arxiv_2011_13420.ConfigurationModel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity

/-!
# Bipartite Configuration Model, Switching Bounds, and Connectivity Transfer

Self-contained bipartite configuration model for the uniform ensemble `\mathcal{G}^{bi}_{2m, d}`
of $d$-regular bipartite simple graphs on `2m` vertices (`main.tex:530, 553`):

- Bipartite pairings `BipartitePairing m d := Equiv.Perm (Fin m × Fin d)` with exact marginal
  probability `uniformProb_bipPairing_prescribed` for `r` prescribed pairs.
- Simple bipartite pairings `IsSimpleBipPairing`, fixed-bipartition $d$-regular graphs
  `FixedBipGraph m d`, exact `(d!)^{2m}` fiber cardinality (`card_bipPairing_fiber`), and
  expectation transfer `uniformExpect_fixedBipGraph_le`.
- First-moment bound on excess parallel edges (`expect_bipExcessMult_le`), $2$-switch inequality
  (`card_bipLevel_le`), and explicit simplicity probability lower bound
  `simple_bipPairing_prob_ge`: `Pr[simple] ≥ (1 / 2) * exp (-2 d^2)` for `1 ≤ d`, `16 * d ≤ m`
  (with `simple_bipPairing_prob_pos` and `nonempty_fixedBipGraph`).
-/

public section

namespace Papers.arxiv_2011_13420

open SimpleGraph
open scoped BigOperators

/-! ### Exact Prescribed-Edges Marginal for Permutations (`BipartitePairing`) -/

/-- A bipartite pairing of `m * d` left half-edges to `m * d` right half-edges. -/
abbrev BipartitePairing (m d : ℕ) : Type :=
  Equiv.Perm (Fin m × Fin d)

/-- Cardinality of permutations on `α` (`Fintype.card α = N`) sending `r` distinct points `a j`
to `r` distinct points `b j` equals `(N - r)!`. -/
theorem card_perm_prescribed {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (a b : Fin r → α) (ha : Function.Injective a) (hb : Function.Injective b) :
    (Finset.univ.filter fun σ : Equiv.Perm α ↦ ∀ j : Fin r, σ (a j) = b j).card =
      (Fintype.card α - r).factorial := by
  classical
  let SA : Finset α := Finset.univ.image a
  let SB : Finset α := Finset.univ.image b
  have hSA : SA.card = r := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  have hSB : SB.card = r := by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]
  let Ac := { x : α // x ∉ SA }
  let Bc := { y : α // y ∉ SB }
  have hAc : Fintype.card Ac = Fintype.card α - r := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hSA]
  have hBc : Fintype.card Bc = Fintype.card α - r := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hSB]
  let Sub := { σ : Equiv.Perm α // ∀ j : Fin r, σ (a j) = b j }
  have hcard_sub : (Finset.univ.filter fun σ : Equiv.Perm α ↦ ∀ j : Fin r, σ (a j) = b j).card =
      Fintype.card Sub := (Fintype.card_subtype _).symm
  rw [hcard_sub]
  -- Bijection `Sub ≃ (Ac ≃ Bc)`
  let e : Sub ≃ (Ac ≃ Bc) :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        { toFun := fun ⟨x, hx⟩ ↦ ⟨σ x, fun hmem ↦ by
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
            have : x = a j := σ.injective (hj.symm.trans (hσ j).symm)
            exact hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, this.symm⟩)⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨σ.symm y, fun hmem ↦ by
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
            have : y = b j := by rw [← hσ j, hj, σ.apply_symm_apply]
            exact hy (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, this.symm⟩)⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (σ.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (σ.apply_symm_apply y) }
      invFun := fun τ ↦ by
        let f : α → α := fun x ↦
          if hx : x ∈ SA then b (Classical.choose (Finset.mem_image.mp hx))
          else (τ ⟨x, hx⟩).1
        let g : α → α := fun y ↦
          if hy : y ∈ SB then a (Classical.choose (Finset.mem_image.mp hy))
          else (τ.symm ⟨y, hy⟩).1
        have hf_a : ∀ j : Fin r, f (a j) = b j := by
          intro j
          have hmem : a j ∈ SA := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          simp only [f, hmem, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          rw [ha hspec]
        have hg_b : ∀ j : Fin r, g (b j) = a j := by
          intro j
          have hmem : b j ∈ SB := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          simp only [g, hmem, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          rw [hb hspec]
        have hfg : Function.LeftInverse g f := by
          intro x
          by_cases hx : x ∈ SA
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
            rw [hf_a j, hg_b j]
          · simp only [f, hx, ↓reduceDIte]
            have hnot : (τ ⟨x, hx⟩).1 ∉ SB := (τ ⟨x, hx⟩).2
            simp only [g, hnot, ↓reduceDIte]
            exact congrArg Subtype.val (τ.symm_apply_apply ⟨x, hx⟩)
        have hgf : Function.RightInverse g f := by
          intro y
          by_cases hy : y ∈ SB
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
            rw [hg_b j, hf_a j]
          · simp only [g, hy, ↓reduceDIte]
            have hnot : (τ.symm ⟨y, hy⟩).1 ∉ SA := (τ.symm ⟨y, hy⟩).2
            simp only [f, hnot, ↓reduceDIte]
            exact congrArg Subtype.val (τ.apply_symm_apply ⟨y, hy⟩)
        exact ⟨⟨f, g, hfg, hgf⟩, hf_a⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        apply Subtype.ext; ext x
        by_cases hx : x ∈ SA
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          have hmem : a j ∈ SA := hx
          dsimp only [Equiv.coe_fn_mk]
          simp only [hmem, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          rw [ha hspec, hσ j]
        · dsimp only [Equiv.coe_fn_mk]
          simp [hx]
      right_inv := fun τ ↦ by
        ext ⟨x, hx⟩
        dsimp only [Equiv.coe_fn_mk]
        simp [hx] }
  have heq : (Ac ≃ Bc) ≃ Equiv.Perm Ac :=
    Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq (hAc.trans hBc.symm)).symm
  rw [Fintype.card_congr e, Fintype.card_congr heq, Fintype.card_perm, hAc]

/-- Exact ratio `(N - r)! / N! = ∏ j ∈ range r, 1 / (N - j)` for `r ≤ N`. -/
theorem factorial_div_eq_prod {N r : ℕ} (hr : r ≤ N) :
    ((N - r).factorial : ℝ) / (N.factorial : ℝ) =
      ∏ j ∈ Finset.range r, (1 : ℝ) / ((N - j : ℕ) : ℝ) := by
  induction r generalizing N with
  | zero => simp [Nat.ne_of_gt (Nat.factorial_pos N)]
  | succ r' ih =>
    cases N with
    | zero => omega
    | succ N' =>
      have hr' : r' ≤ N' := by omega
      have hsub : N' + 1 - (r' + 1) = N' - r' := by omega
      rw [hsub, Finset.prod_range_succ']
      have hshift :
          (∏ k ∈ Finset.range r', (1 : ℝ) / ((N' + 1 - (k + 1) : ℕ) : ℝ)) =
            ∏ k ∈ Finset.range r', (1 : ℝ) / ((N' - k : ℕ) : ℝ) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hnat : N' + 1 - (k + 1) = N' - k := by omega
        rw [hnat]
      rw [hshift, ← ih hr', Nat.factorial_succ, Nat.cast_mul]
      have hpos1 : (N'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos N').ne'
      have hpos2 : ((N' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Nat.sub_zero]
      field_simp

/-- Exact marginal probability that a uniform bipartite pairing `σ : BipartitePairing m d`
contains `r` prescribed edges `a j ↦ b j` (`a, b` injective). -/
theorem uniformProb_bipPairing_prescribed {m d r : ℕ} (hr : r ≤ m * d)
    (a b : Fin r → Fin m × Fin d) (ha : Function.Injective a) (hb : Function.Injective b) :
    uniformProb (fun σ : BipartitePairing m d ↦ ∀ j : Fin r, σ (a j) = b j) =
      ∏ j ∈ Finset.range r, (1 : ℝ) / ((m * d - j : ℕ) : ℝ) := by
  rw [uniformProb_eq, card_perm_prescribed a b ha hb, Fintype.card_perm]
  have hcard : Fintype.card (Fin m × Fin d) = m * d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hcard]
  exact factorial_div_eq_prod hr

/-! ### Simple Bipartite Pairings, Fixed-Bipartition Graphs, and `(d!)^{2m}` Fiber Theorem -/

/-- A bipartite pairing is simple iff no left vertex has two half-edges mapped to the same right
vertex. -/
def IsSimpleBipPairing {m d : ℕ} (σ : BipartitePairing m d) : Prop :=
  ∀ u : Fin m, ∀ a b : Fin d, a ≠ b → (σ (u, a)).1 ≠ (σ (u, b)).1

/-- Characterization of `IsSimpleBipPairing`. -/
theorem isSimpleBipPairing_iff {m d : ℕ} (σ : BipartitePairing m d) :
    IsSimpleBipPairing σ ↔
      ∀ u : Fin m, ∀ a b : Fin d, a ≠ b → (σ (u, a)).1 ≠ (σ (u, b)).1 := by
  exact Iff.rfl

/-- Computable decidability of `IsSimpleBipPairing`. -/
instance instDecidableIsSimpleBipPairing {m d : ℕ} (σ : BipartitePairing m d) :
    Decidable (IsSimpleBipPairing σ) :=
  decidable_of_iff _ (isSimpleBipPairing_iff σ).symm

/-- Canonical vertex-index equivalence `Fin m ⊕ Fin m ≃ Fin (2 * m)`: left part `{0..m-1}`,
right part `{m..2m-1}`. -/
def bipVertEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun
    | Sum.inl u => ⟨u.1, by omega⟩
    | Sum.inr v => ⟨m + v.1, by omega⟩
  invFun x :=
    if h : x.1 < m then Sum.inl ⟨x.1, h⟩ else Sum.inr ⟨x.1 - m, by omega⟩
  left_inv
    | Sum.inl u => by simp [u.2]
    | Sum.inr v => by
      have h : ¬ m + v.1 < m := by omega
      simp [h]
  right_inv x := by
    ext
    by_cases h : x.1 < m
    · simp [h]
    · simp only [h, ↓reduceDIte]; omega

/-- Value of `bipVertEquiv m (Sum.inl u)`. -/
theorem bipVertEquiv_inl_val {m : ℕ} (u : Fin m) : (bipVertEquiv m (Sum.inl u)).1 = u.1 := by rfl

/-- Value of `bipVertEquiv m (Sum.inr v)`. -/
theorem bipVertEquiv_inr_val {m : ℕ} (v : Fin m) :
    (bipVertEquiv m (Sum.inr v)).1 = m + v.1 := by rfl

/-- Fixed-bipartition $d$-regular simple graphs on `Fin (2 * m)` whose edges go strictly between
`{x | x.1 < m}` and `{x | m ≤ x.1}`. -/
abbrev FixedBipGraph (m d : ℕ) : Type :=
  { G : SimpleGraph (Fin (2 * m)) //
      IsDRegular G d ∧ ∀ x y : Fin (2 * m), G.Adj x y → (x.1 < m ↔ ¬ y.1 < m) }

/-- Scoped `Fintype` instance on `FixedBipGraph m d`. -/
noncomputable scoped instance instFintypeFixedBipGraph (m d : ℕ) : Fintype (FixedBipGraph m d) := by
  have : Finite (SimpleGraph (Fin (2 * m))) :=
    Finite.of_injective (fun G : SimpleGraph (Fin (2 * m)) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  exact Fintype.ofFinite _

/-- Every `FixedBipGraph m d` is bipartite (`G.IsBipartite`). -/
theorem fixedBipGraph_isBipartite {m d : ℕ} (G : FixedBipGraph m d) : G.1.IsBipartite := by
  refine ⟨⟨fun x ↦ if x.1 < m then (0 : Fin 2) else 1, ?_⟩⟩
  intro x y hadj
  have hbip := G.2.2 x y hadj
  by_cases hx : x.1 < m
  · have hy : ¬ y.1 < m := hbip.mp hx
    simp [hx, hy]
  · have hy : y.1 < m := by by_contra hny; exact hx (hbip.mpr hny)
    simp [hx, hy]

/-- Simple graph on `Fin (2 * m)` induced by a simple bipartite pairing `σ`. -/
def bipPairingGraph {m d : ℕ} (σ : BipartitePairing m d) : SimpleGraph (Fin (2 * m)) where
  Adj x y :=
    match (bipVertEquiv m).symm x, (bipVertEquiv m).symm y with
    | Sum.inl u, Sum.inr v => ∃ a : Fin d, (σ (u, a)).1 = v
    | Sum.inr v, Sum.inl u => ∃ a : Fin d, (σ (u, a)).1 = v
    | _, _ => False
  symm := ⟨by
    intro x y h
    cases hx : (bipVertEquiv m).symm x <;> cases hy : (bipVertEquiv m).symm y <;>
      simp only [hx, hy] at h ⊢ <;> exact h⟩
  loopless := ⟨by
    intro x h
    cases hx : (bipVertEquiv m).symm x <;> simp [hx] at h⟩

/-- Adjacency characterization of `bipPairingGraph σ` across the two parts. -/
theorem bipPairingGraph_adj_inl_inr {m d : ℕ} (σ : BipartitePairing m d) (u v : Fin m) :
    (bipPairingGraph σ).Adj (bipVertEquiv m (Sum.inl u)) (bipVertEquiv m (Sum.inr v)) ↔
      ∃ a : Fin d, (σ (u, a)).1 = v := by
  dsimp only [bipPairingGraph]
  rw [(bipVertEquiv m).symm_apply_apply, (bipVertEquiv m).symm_apply_apply]

/-- Every simple bipartite pairing induces a `FixedBipGraph m d`. -/
theorem bipPairingGraph_mem_fixedBip {m d : ℕ} (σ : BipartitePairing m d)
    (hσ : IsSimpleBipPairing σ) :
    IsDRegular (bipPairingGraph σ) d ∧
      ∀ x y : Fin (2 * m), (bipPairingGraph σ).Adj x y → (x.1 < m ↔ ¬ y.1 < m) := by
  have hbip : ∀ x y : Fin (2 * m), (bipPairingGraph σ).Adj x y → (x.1 < m ↔ ¬ y.1 < m) := by
    intro x y hadj
    dsimp only [bipPairingGraph] at hadj
    by_cases hx : x.1 < m <;> by_cases hy : y.1 < m <;>
      simp [bipVertEquiv, hx, hy] at hadj ⊢
  refine ⟨?_, hbip⟩
  classical
  rw [isDRegular_iff]
  intro x
  by_cases hx : x.1 < m
  · let u : Fin m := ⟨x.1, hx⟩
    have hx_eq : (bipVertEquiv m).symm x = Sum.inl u := by simp [bipVertEquiv, hx, u]
    let f : Fin d → (bipPairingGraph σ).neighborFinset x := fun a ↦
      ⟨bipVertEquiv m (Sum.inr (σ (u, a)).1), by
        rw [SimpleGraph.mem_neighborFinset]
        dsimp only [bipPairingGraph]
        rw [hx_eq, (bipVertEquiv m).symm_apply_apply]
        exact ⟨a, rfl⟩⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun a b h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
      · by_contra hne
        have hinj := (bipVertEquiv m).injective (congrArg Subtype.val h)
        exact hσ u a b hne (Sum.inr.inj hinj)
      · have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
        dsimp only [bipPairingGraph] at hadj
        rw [hx_eq] at hadj
        cases hy' : (bipVertEquiv m).symm y with
        | inl _ => simp [hy'] at hadj
        | inr v =>
          rw [hy'] at hadj
          obtain ⟨a, ha⟩ := hadj
          refine ⟨a, Subtype.ext ?_⟩
          dsimp only [f]
          rw [ha, ← hy', (bipVertEquiv m).apply_symm_apply]
    rw [SimpleGraph.degree, ← Fintype.card_coe, ← Fintype.card_of_bijective hbij, Fintype.card_fin]
  · let v : Fin m := ⟨x.1 - m, by omega⟩
    have hx_eq : (bipVertEquiv m).symm x = Sum.inr v := by simp [bipVertEquiv, hx, v]
    have hσ_right : ∀ a b : Fin d, a ≠ b → (σ.symm (v, a)).1 ≠ (σ.symm (v, b)).1 := by
      intro a b hab hEq
      set u := (σ.symm (v, a)).1
      have h1 : (σ (u, (σ.symm (v, a)).2)).1 = v := by
        have hp : (u, (σ.symm (v, a)).2) = σ.symm (v, a) := rfl
        rw [hp, σ.apply_symm_apply]
      have h2 : (σ (u, (σ.symm (v, b)).2)).1 = v := by
        have hp : (u, (σ.symm (v, b)).2) = σ.symm (v, b) := Prod.ext hEq rfl
        rw [hp, σ.apply_symm_apply]
      have hne_snd : (σ.symm (v, a)).2 ≠ (σ.symm (v, b)).2 := by
        intro h2eq
        have hp : σ.symm (v, a) = σ.symm (v, b) := Prod.ext hEq h2eq
        exact hab (congrArg Prod.snd (σ.symm.injective hp))
      exact hσ u _ _ hne_snd (h1.trans h2.symm)
    let f : Fin d → (bipPairingGraph σ).neighborFinset x := fun b ↦
      ⟨bipVertEquiv m (Sum.inl (σ.symm (v, b)).1), by
        rw [SimpleGraph.mem_neighborFinset]
        dsimp only [bipPairingGraph]
        rw [hx_eq, (bipVertEquiv m).symm_apply_apply]
        refine ⟨(σ.symm (v, b)).2, ?_⟩
        have hp : ((σ.symm (v, b)).1, (σ.symm (v, b)).2) = σ.symm (v, b) := rfl
        rw [hp, σ.apply_symm_apply]⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun a b h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
      · by_contra hne
        have hinj := (bipVertEquiv m).injective (congrArg Subtype.val h)
        exact hσ_right a b hne (Sum.inl.inj hinj)
      · have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
        dsimp only [bipPairingGraph] at hadj
        rw [hx_eq] at hadj
        cases hy' : (bipVertEquiv m).symm y with
        | inr _ => simp [hy'] at hadj
        | inl u =>
          rw [hy'] at hadj
          obtain ⟨a, ha⟩ := hadj
          refine ⟨(σ (u, a)).2, Subtype.ext ?_⟩
          dsimp only [f]
          have hp : (v, (σ (u, a)).2) = σ (u, a) := Prod.ext ha.symm rfl
          rw [hp, σ.symm_apply_apply, ← hy', (bipVertEquiv m).apply_symm_apply]
    rw [SimpleGraph.degree, ← Fintype.card_coe, ← Fintype.card_of_bijective hbij, Fintype.card_fin]

/-- Exact `(d!)^{2m}` fiber cardinality of `BipartitePairing m d` over every
`G : FixedBipGraph m d`. -/
theorem card_bipPairing_fiber {m d : ℕ} (G : FixedBipGraph m d)
    [DecidablePred fun σ : BipartitePairing m d ↦
      IsSimpleBipPairing σ ∧ bipPairingGraph σ = G.1] :
    (Finset.univ.filter fun σ : BipartitePairing m d ↦
      IsSimpleBipPairing σ ∧ bipPairingGraph σ = G.1).card = (d.factorial) ^ (2 * m) := by
  classical
  let Fib := { σ : BipartitePairing m d // IsSimpleBipPairing σ ∧ bipPairingGraph σ = G.1 }
  let LSet (u : Fin m) :=
    { v : Fin m // G.1.Adj (bipVertEquiv m (Sum.inl u)) (bipVertEquiv m (Sum.inr v)) }
  let RSet (v : Fin m) :=
    { u : Fin m // G.1.Adj (bipVertEquiv m (Sum.inl u)) (bipVertEquiv m (Sum.inr v)) }
  let Lab := (∀ u : Fin m, Fin d ≃ LSet u) × (∀ v : Fin m, Fin d ≃ RSet v)
  rw [show (Finset.univ.filter fun σ : BipartitePairing m d ↦
      IsSimpleBipPairing σ ∧ bipPairingGraph σ = G.1).card = Fintype.card Fib from
    (Fintype.card_subtype _).symm]
  let toLab : Fib → Lab := fun ⟨σ, hσ, hG⟩ ↦
    (fun u ↦ Equiv.ofBijective
        (fun a ↦ ⟨(σ (u, a)).1, by
          rw [← hG]; dsimp only [bipPairingGraph]
          rw [(bipVertEquiv m).symm_apply_apply, (bipVertEquiv m).symm_apply_apply]
          exact ⟨a, rfl⟩⟩)
        ⟨fun a b h ↦ by
            by_contra hne; exact hσ u a b hne (congrArg Subtype.val h),
         fun ⟨v, hv⟩ ↦ by
            rw [← hG] at hv; dsimp only [bipPairingGraph] at hv
            rw [(bipVertEquiv m).symm_apply_apply, (bipVertEquiv m).symm_apply_apply] at hv
            obtain ⟨a, ha⟩ := hv; exact ⟨a, Subtype.ext ha⟩⟩,
     fun v ↦ Equiv.ofBijective
        (fun b ↦ ⟨(σ.symm (v, b)).1, by
          rw [← hG]; dsimp only [bipPairingGraph]
          rw [(bipVertEquiv m).symm_apply_apply, (bipVertEquiv m).symm_apply_apply]
          refine ⟨(σ.symm (v, b)).2, ?_⟩
          have hp : ((σ.symm (v, b)).1, (σ.symm (v, b)).2) = σ.symm (v, b) := rfl
          rw [hp, σ.apply_symm_apply]⟩)
        ⟨fun a b h ↦ by
            by_contra hne
            set u := (σ.symm (v, a)).1
            have hEq : u = (σ.symm (v, b)).1 := congrArg Subtype.val h
            have h1 : (σ (u, (σ.symm (v, a)).2)).1 = v := by
              have hp : (u, (σ.symm (v, a)).2) = σ.symm (v, a) := rfl
              rw [hp, σ.apply_symm_apply]
            have h2 : (σ (u, (σ.symm (v, b)).2)).1 = v := by
              have hp : (u, (σ.symm (v, b)).2) = σ.symm (v, b) := Prod.ext hEq rfl
              rw [hp, σ.apply_symm_apply]
            have hne_snd : (σ.symm (v, a)).2 ≠ (σ.symm (v, b)).2 := fun h2eq ↦
              hne (congrArg Prod.snd (σ.symm.injective (Prod.ext hEq h2eq)))
            exact hσ u _ _ hne_snd (h1.trans h2.symm),
         fun ⟨u, hu⟩ ↦ by
            rw [← hG] at hu; dsimp only [bipPairingGraph] at hu
            rw [(bipVertEquiv m).symm_apply_apply, (bipVertEquiv m).symm_apply_apply] at hu
            obtain ⟨a, ha⟩ := hu
            refine ⟨(σ (u, a)).2, Subtype.ext ?_⟩
            dsimp only
            have hp : (v, (σ (u, a)).2) = σ (u, a) := Prod.ext ha.symm rfl
            rw [hp, σ.symm_apply_apply]⟩)
  let ofLab : Lab → Fib := fun ⟨f, g⟩ ↦ by
    let toF : Fin m × Fin d → Fin m × Fin d := fun ⟨u, a⟩ ↦
      ((f u a).1, (g (f u a).1).symm ⟨u, (f u a).2⟩)
    let invF : Fin m × Fin d → Fin m × Fin d := fun ⟨v, b⟩ ↦
      ((g v b).1, (f (g v b).1).symm ⟨v, (g v b).2⟩)
    have hli : Function.LeftInverse invF toF := by
      intro ⟨u, a⟩
      dsimp only [toF, invF]
      have hu_eq : (g (f u a).1 ((g (f u a).1).symm ⟨u, (f u a).2⟩)).1 = u :=
        congrArg Subtype.val ((g (f u a).1).apply_symm_apply ⟨u, (f u a).2⟩)
      apply Prod.ext hu_eq
      have hcast : ∀ {w : Fin m} (hw : w = u)
          (h : G.1.Adj (bipVertEquiv m (Sum.inl w)) (bipVertEquiv m (Sum.inr (f u a).1))),
          (f w).symm ⟨(f u a).1, h⟩ = (f u).symm (f u a) := by
        rintro _ rfl _; rfl
      rw [hcast hu_eq _, (f u).symm_apply_apply]
    have hri : Function.RightInverse invF toF := by
      intro ⟨v, b⟩
      dsimp only [toF, invF]
      have hv_eq : (f (g v b).1 ((f (g v b).1).symm ⟨v, (g v b).2⟩)).1 = v :=
        congrArg Subtype.val ((f (g v b).1).apply_symm_apply ⟨v, (g v b).2⟩)
      apply Prod.ext hv_eq
      have hcast : ∀ {w : Fin m} (hw : w = v)
          (h : G.1.Adj (bipVertEquiv m (Sum.inl (g v b).1)) (bipVertEquiv m (Sum.inr w))),
          (g w).symm ⟨(g v b).1, h⟩ = (g v).symm (g v b) := by
        rintro _ rfl _; rfl
      rw [hcast hv_eq _, (g v).symm_apply_apply]
    let σ : BipartitePairing m d := ⟨toF, invF, hli, hri⟩
    have hσ : IsSimpleBipPairing σ := fun u a b hab h ↦
      hab ((f u).injective (Subtype.ext h))
    have hG : bipPairingGraph σ = G.1 := by
      ext x y
      dsimp only [bipPairingGraph]
      cases hx : (bipVertEquiv m).symm x with
      | inl u =>
        cases hy : (bipVertEquiv m).symm y with
        | inl u' =>
          have hxl : x.1 < m := by
            have h1 := congrArg (bipVertEquiv m) hx
            rw [(bipVertEquiv m).apply_symm_apply] at h1
            rw [h1]; exact u.2
          have hyl : y.1 < m := by
            have h1 := congrArg (bipVertEquiv m) hy
            rw [(bipVertEquiv m).apply_symm_apply] at h1
            rw [h1]; exact u'.2
          simp only [false_iff]
          intro hadj; exact (G.2.2 x y hadj).mp hxl hyl
        | inr v =>
          have hx' : x = bipVertEquiv m (Sum.inl u) := (Equiv.symm_apply_eq _).mp hx
          have hy' : y = bipVertEquiv m (Sum.inr v) := (Equiv.symm_apply_eq _).mp hy
          rw [hx', hy']
          constructor
          · rintro ⟨a, ha⟩; exact ha ▸ (f u a).2
          · intro hadj
            exact ⟨(f u).symm ⟨v, hadj⟩,
              congrArg Subtype.val ((f u).apply_symm_apply ⟨v, hadj⟩)⟩
      | inr v =>
        cases hy : (bipVertEquiv m).symm y with
        | inr v' =>
          have hxl : ¬ x.1 < m := by
            have h1 := congrArg (bipVertEquiv m) hx
            rw [(bipVertEquiv m).apply_symm_apply] at h1
            rw [h1]; dsimp [bipVertEquiv]; omega
          have hyl : ¬ y.1 < m := by
            have h1 := congrArg (bipVertEquiv m) hy
            rw [(bipVertEquiv m).apply_symm_apply] at h1
            rw [h1]; dsimp [bipVertEquiv]; omega
          simp only [false_iff]
          intro hadj; exact hxl ((G.2.2 x y hadj).mpr hyl)
        | inl u =>
          have hx' : x = bipVertEquiv m (Sum.inr v) := (Equiv.symm_apply_eq _).mp hx
          have hy' : y = bipVertEquiv m (Sum.inl u) := (Equiv.symm_apply_eq _).mp hy
          rw [hx', hy']
          constructor
          · rintro ⟨a, ha⟩
            exact (show G.1.Adj (bipVertEquiv m (Sum.inl u)) (bipVertEquiv m (Sum.inr v)) by
              rw [← ha]; exact (f u a).2).symm
          · intro hadj
            exact ⟨(f u).symm ⟨v, hadj.symm⟩,
              congrArg Subtype.val ((f u).apply_symm_apply ⟨v, hadj.symm⟩)⟩
    exact ⟨σ, hσ, hG⟩
  have htoLab1_val : ∀ (p : Fib) (u : Fin m) (a : Fin d), ((toLab p).1 u a).1 = (p.1 (u, a)).1 :=
    fun _ _ _ ↦ rfl
  have htoLab2_val : ∀ (p : Fib) (v : Fin m) (b : Fin d),
      ((toLab p).2 v b).1 = (p.1.symm (v, b)).1 := fun _ _ _ ↦ rfl
  have hofLab_val : ∀ (fg : Lab) (u : Fin m) (a : Fin d),
      (ofLab fg).1 (u, a) = ((fg.1 u a).1, (fg.2 (fg.1 u a).1).symm ⟨u, (fg.1 u a).2⟩) :=
    fun _ _ _ ↦ rfl
  have hofLab_symm_val : ∀ (fg : Lab) (v : Fin m) (b : Fin d),
      (ofLab fg).1.symm (v, b) = ((fg.2 v b).1, (fg.1 (fg.2 v b).1).symm ⟨v, (fg.2 v b).2⟩) :=
    fun _ _ _ ↦ rfl
  let e : Fib ≃ Lab :=
    { toFun := toLab
      invFun := ofLab
      left_inv := fun ⟨σ, hσ, hG⟩ ↦ by
        apply Subtype.ext; refine Equiv.ext fun ⟨u, a⟩ ↦ ?_
        refine (hofLab_val (toLab ⟨σ, hσ, hG⟩) u a).trans ?_
        apply Prod.ext
        · exact htoLab1_val ⟨σ, hσ, hG⟩ u a
        · set v := (σ (u, a)).1
          have hv : ((toLab ⟨σ, hσ, hG⟩).1 u a).1 = v := htoLab1_val ⟨σ, hσ, hG⟩ u a
          have hcast : ∀ {w : Fin m} (hw : w = v)
              (h : G.1.Adj (bipVertEquiv m (Sum.inl u)) (bipVertEquiv m (Sum.inr w))),
              ((toLab ⟨σ, hσ, hG⟩).2 w).symm ⟨u, h⟩ =
                ((toLab ⟨σ, hσ, hG⟩).2 v).symm ⟨u, hw ▸ h⟩ := by
            rintro _ rfl _; rfl
          rw [hcast hv, Equiv.symm_apply_eq]
          apply Subtype.ext
          have hp : (v, (σ (u, a)).2) = σ (u, a) := rfl
          have hback : (σ.symm (v, (σ (u, a)).2)).1 = u := by rw [hp, σ.symm_apply_apply]
          exact hback.symm.trans (htoLab2_val ⟨σ, hσ, hG⟩ v (σ (u, a)).2).symm
      right_inv := fun ⟨f, g⟩ ↦ by
        apply Prod.ext
        · refine funext fun u ↦ Equiv.ext fun a ↦ Subtype.ext ?_
          exact (htoLab1_val (ofLab (f, g)) u a).trans (congrArg Prod.fst (hofLab_val (f, g) u a))
        · refine funext fun v ↦ Equiv.ext fun b ↦ Subtype.ext ?_
          exact (htoLab2_val (ofLab (f, g)) v b).trans
            (congrArg Prod.fst (hofLab_symm_val (f, g) v b)) }
  have hcardL : ∀ u : Fin m, Fintype.card (LSet u) = d := by
    intro u
    let x := bipVertEquiv m (Sum.inl u)
    have hdeg := (isDRegular_iff G.1 d).mp G.2.1 x
    have hbij : LSet u ≃ G.1.neighborSet x :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨bipVertEquiv m (Sum.inr v), hv⟩
        invFun := fun ⟨y, hy⟩ ↦ by
          have hxl : x.1 < m := u.2
          have hyl : ¬ y.1 < m := (G.2.2 x y hy).mp hxl
          refine ⟨⟨y.1 - m, by omega⟩, ?_⟩
          have hy_eq : bipVertEquiv m (Sum.inr ⟨y.1 - m, by omega⟩) = y := by
            ext; dsimp [bipVertEquiv]; omega
          rwa [hy_eq]
        left_inv := fun ⟨v, _⟩ ↦ by ext; dsimp [bipVertEquiv]; omega
        right_inv := fun ⟨y, hy⟩ ↦ by
          have hyl : ¬ y.1 < m := (G.2.2 x y hy).mp u.2
          ext; dsimp [bipVertEquiv]; omega }
    rw [Fintype.card_congr hbij, ← Set.toFinset_card]
    exact hdeg
  have hcardR : ∀ v : Fin m, Fintype.card (RSet v) = d := by
    intro v
    let y := bipVertEquiv m (Sum.inr v)
    have hdeg := (isDRegular_iff G.1 d).mp G.2.1 y
    have hbij : RSet v ≃ G.1.neighborSet y :=
      { toFun := fun ⟨u, hu⟩ ↦ ⟨bipVertEquiv m (Sum.inl u), hu.symm⟩
        invFun := fun ⟨x, hx⟩ ↦ by
          have hyl : ¬ y.1 < m := by dsimp [y, bipVertEquiv]; omega
          have hxl : x.1 < m := (G.2.2 x y hx.symm).mpr hyl
          refine ⟨⟨x.1, hxl⟩, ?_⟩
          have hx_eq : bipVertEquiv m (Sum.inl ⟨x.1, hxl⟩) = x := by ext; rfl
          rw [hx_eq]; exact hx.symm
        left_inv := fun ⟨u, _⟩ ↦ by ext; rfl
        right_inv := fun ⟨x, _⟩ ↦ by ext; rfl }
    rw [Fintype.card_congr hbij, ← Set.toFinset_card]
    exact hdeg
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  have h1 : ∀ u : Fin m, Fintype.card (Fin d ≃ LSet u) = d.factorial := fun u ↦ by
    have he : (Fin d ≃ LSet u) ≃ Equiv.Perm (Fin d) :=
      Equiv.equivCongr (Equiv.refl _)
        (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardL u])).symm
    rw [Fintype.card_congr he, Fintype.card_perm, Fintype.card_fin]
  have h2 : ∀ v : Fin m, Fintype.card (Fin d ≃ RSet v) = d.factorial := fun v ↦ by
    have he : (Fin d ≃ RSet v) ≃ Equiv.Perm (Fin d) :=
      Equiv.equivCongr (Equiv.refl _)
        (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardR v])).symm
    rw [Fintype.card_congr he, Fintype.card_perm, Fintype.card_fin]
  simp_rw [h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add, ← two_mul]

/-- Exact sum identity linking simple bipartite pairings to `FixedBipGraph m d`. -/
theorem sum_simple_bipPairing_eq {m d : ℕ} (f : FixedBipGraph m d → ℝ) :
    (∑ σ : BipartitePairing m d,
      if hσ : IsSimpleBipPairing σ
      then f ⟨bipPairingGraph σ, bipPairingGraph_mem_fixedBip σ hσ⟩
      else 0) =
      ((d.factorial) ^ (2 * m) : ℝ) * ∑ G : FixedBipGraph m d, f G := by
  classical
  have hsplit :
      (∑ σ : BipartitePairing m d,
        if hσ : IsSimpleBipPairing σ
        then f ⟨bipPairingGraph σ, bipPairingGraph_mem_fixedBip σ hσ⟩
        else 0) =
      ∑ G : FixedBipGraph m d,
        ∑ σ ∈ Finset.univ.filter (fun σ : BipartitePairing m d ↦
            IsSimpleBipPairing σ ∧ bipPairingGraph σ = G.1),
          f G := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : IsSimpleBipPairing σ
    · simp only [hσ, ↓reduceDIte]
      let G₀ : FixedBipGraph m d := ⟨bipPairingGraph σ, bipPairingGraph_mem_fixedBip σ hσ⟩
      rw [Finset.sum_eq_single G₀]
      · simp [G₀]
      · intro G _ hGne
        have hnot : bipPairingGraph σ ≠ G.1 := fun hEq ↦ hGne (Subtype.ext hEq).symm
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hσ, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun G _ ↦ by simp
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_bipPairing_fiber G]
  push_cast; rfl

/-- Expectation transfer from `BipartitePairing m d` to `FixedBipGraph m d`. -/
theorem uniformExpect_fixedBipGraph_le {m d : ℕ}
    (hpos : 0 < uniformProb (IsSimpleBipPairing (m := m) (d := d)))
    (f : FixedBipGraph m d → ℝ) (g : BipartitePairing m d → ℝ)
    (hg_nonneg : ∀ σ : BipartitePairing m d, 0 ≤ g σ)
    (hagree : ∀ (σ : BipartitePairing m d) (hσ : IsSimpleBipPairing σ),
      f ⟨bipPairingGraph σ, bipPairingGraph_mem_fixedBip σ hσ⟩ ≤ g σ) :
    uniformExpect f ≤ uniformExpect g / uniformProb (IsSimpleBipPairing (m := m) (d := d)) := by
  have hsimple_eq :
      (Finset.univ.filter (IsSimpleBipPairing (m := m) (d := d))).card =
        (d.factorial) ^ (2 * m) * Fintype.card (FixedBipGraph m d) := by
    have h := sum_simple_bipPairing_eq (m := m) (d := d) (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    have hlhs :
        (∑ σ : BipartitePairing m d, if IsSimpleBipPairing σ then (1 : ℝ) else 0) =
          ((Finset.univ.filter (IsSimpleBipPairing (m := m) (d := d))).card : ℝ) := by
      rw [Finset.sum_boole]
    have hcast :
        (∑ σ : BipartitePairing m d,
          if hσ : IsSimpleBipPairing σ then (1 : ℝ) else 0) =
        (∑ σ : BipartitePairing m d, if IsSimpleBipPairing σ then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun σ _ ↦ by by_cases hσ : IsSimpleBipPairing σ <;> simp [hσ]
    rw [hcast, hlhs, Finset.card_univ] at h
    exact_mod_cast h
  rw [uniformExpect_eq, uniformExpect_eq, uniformProb_eq]
  have hcard_pos : 0 < (Finset.univ.filter (IsSimpleBipPairing (m := m) (d := d))).card := by
    by_contra h0
    have hc : (Finset.univ.filter (IsSimpleBipPairing (m := m) (d := d))).card = 0 := by omega
    rw [uniformProb_eq, hc] at hpos; simp at hpos
  have hPcard_pos : (0 : ℝ) < (Fintype.card (BipartitePairing m d) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hcard_pos (Finset.card_filter_le _ _))
  have hGcard_pos : (0 : ℝ) < (Fintype.card (FixedBipGraph m d) : ℝ) := by
    have : 0 < Fintype.card (FixedBipGraph m d) := by
      by_contra h0
      have hG0 : Fintype.card (FixedBipGraph m d) = 0 := by omega
      rw [hG0, mul_zero] at hsimple_eq; omega
    exact_mod_cast this
  have hfact_pos : (0 : ℝ) < ((d.factorial) ^ (2 * m) : ℝ) := by positivity
  have hsum_le :
      ((d.factorial) ^ (2 * m) : ℝ) * ∑ G : FixedBipGraph m d, f G ≤
        ∑ σ : BipartitePairing m d, g σ := by
    rw [← sum_simple_bipPairing_eq f]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    by_cases hσ : IsSimpleBipPairing σ
    · simp only [hσ, ↓reduceDIte]; exact hagree σ hσ
    · simp only [hσ, ↓reduceDIte]; exact hg_nonneg σ
  have hsimp_cast : ((Finset.univ.filter (IsSimpleBipPairing (m := m) (d := d))).card : ℝ) =
      ((d.factorial) ^ (2 * m) : ℝ) * (Fintype.card (FixedBipGraph m d) : ℝ) := by
    exact_mod_cast hsimple_eq
  rw [div_div_div_cancel_right₀ hPcard_pos.ne', hsimp_cast,
    div_le_div_iff₀ hGcard_pos (mul_pos hfact_pos hGcard_pos)]
  nlinarith

/-- Probability transfer from `BipartitePairing m d` to `FixedBipGraph m d`. -/
theorem uniformProb_fixedBipGraph_le {m d : ℕ}
    (hpos : 0 < uniformProb (IsSimpleBipPairing (m := m) (d := d)))
    (Q : FixedBipGraph m d → Prop) (Q' : BipartitePairing m d → Prop)
    (himp : ∀ (σ : BipartitePairing m d) (hσ : IsSimpleBipPairing σ),
      Q ⟨bipPairingGraph σ, bipPairingGraph_mem_fixedBip σ hσ⟩ → Q' σ) :
    uniformProb Q ≤ uniformProb Q' / uniformProb (IsSimpleBipPairing (m := m) (d := d)) := by
  classical
  have h1 :
      uniformProb Q = uniformExpect (fun G : FixedBipGraph m d ↦ if Q G then (1 : ℝ) else 0) := by
    rw [uniformProb_eq, uniformExpect_eq, Finset.sum_boole]
  have h2 : uniformProb Q' =
      uniformExpect (fun σ : BipartitePairing m d ↦ if Q' σ then (1 : ℝ) else 0) := by
    rw [uniformProb_eq, uniformExpect_eq, Finset.sum_boole]
  rw [h1, h2]
  refine uniformExpect_fixedBipGraph_le hpos _ _
    (fun σ ↦ by split_ifs <;> positivity) fun σ hσ ↦ ?_
  by_cases hQ : Q ⟨bipPairingGraph σ, bipPairingGraph_mem_fixedBip σ hσ⟩
  · have hQ' := himp σ hσ hQ
    simp [hQ, hQ']
  · simp only [hQ, ↓reduceIte]
    split_ifs <;> positivity

/-! ### Bipartite Excess Multiplicity, Switching, and Simplicity Lower Bound -/

/-- Edge multiplicity between left vertex `u` and right vertex `v` in `σ : BipartitePairing m d`. -/
def bipMult {m d : ℕ} (σ : BipartitePairing m d) (u v : Fin m) : ℕ :=
  (Finset.univ.filter fun a : Fin d ↦ (σ (u, a)).1 = v).card

/-- Total excess parallel-edge multiplicity in `σ : BipartitePairing m d`. -/
def bipExcessMult {m d : ℕ} (σ : BipartitePairing m d) : ℕ :=
  ∑ u : Fin m, ∑ v : Fin m, (bipMult σ u v - 1)

/-- `IsSimpleBipPairing σ ↔ bipExcessMult σ = 0`. -/
theorem isSimpleBipPairing_iff_zero {m d : ℕ} (σ : BipartitePairing m d) :
    IsSimpleBipPairing σ ↔ bipExcessMult σ = 0 := by
  constructor
  · intro hσ
    unfold bipExcessMult
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    have hle : bipMult σ u v ≤ 1 := by
      unfold bipMult; rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hne
      exact hσ u a b hne ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    omega
  · intro h0 u a b hab hEq
    set v := (σ (u, a)).1
    have h1 := Finset.sum_eq_zero_iff.mp h0 u (Finset.mem_univ u)
    have h2 := Finset.sum_eq_zero_iff.mp h1 v (Finset.mem_univ v)
    have hge2 : 2 ≤ bipMult σ u v := by
      unfold bipMult
      have hsub : ({a, b} : Finset (Fin d)) ⊆
          Finset.univ.filter (fun c : Fin d ↦ (σ (u, c)).1 = v) := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩
      calc 2 = ({a, b} : Finset (Fin d)).card := (Finset.card_pair hab).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega

/-- First-moment bound on bipartite excess parallel edges: `𝔼[bipExcessMult] ≤ d^2` for
`1 ≤ d`, `2 ≤ m * d`. -/
theorem expect_bipExcessMult_le {m d : ℕ} (hd : 1 ≤ d) (hmd : 2 ≤ m * d) :
    uniformExpect (fun σ : BipartitePairing m d ↦ (bipExcessMult σ : ℝ)) ≤ (d : ℝ) ^ 2 := by
  let pairSum (σ : BipartitePairing m d) : ℝ :=
    ∑ u : Fin m, ∑ v : Fin m, ∑ a₁ : Fin d, ∑ a₂ : Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d,
      if a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ σ (u, a₁) = (v, b₁) ∧ σ (u, a₂) = (v, b₂) then (1 : ℝ) else 0
  have hpw : ∀ σ : BipartitePairing m d, (bipExcessMult σ : ℝ) ≤ pairSum σ / 2 := by
    intro σ
    unfold bipExcessMult pairSum
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    let S := Finset.univ.filter fun a : Fin d ↦ (σ (u, a)).1 = v
    have h4 :
        (∑ a₁ : Fin d, ∑ a₂ : Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d,
          if a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ σ (u, a₁) = (v, b₁) ∧ σ (u, a₂) = (v, b₂)
          then (1 : ℝ) else 0) =
        ((S.card * (S.card - 1) : ℕ) : ℝ) := by
      have hinner : ∀ a₁ a₂ : Fin d,
          (∑ b₁ : Fin d, ∑ b₂ : Fin d,
            if a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ σ (u, a₁) = (v, b₁) ∧ σ (u, a₂) = (v, b₂)
            then (1 : ℝ) else 0) =
          if a₁ ∈ S ∧ a₂ ∈ S ∧ a₁ ≠ a₂ then (1 : ℝ) else 0 := by
        intro a₁ a₂
        by_cases hc : a₁ ∈ S ∧ a₂ ∈ S ∧ a₁ ≠ a₂
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          obtain ⟨h1, h2, hne⟩ := hc
          have hv1 : (σ (u, a₁)).1 = v := (Finset.mem_filter.mp h1).2
          have hv2 : (σ (u, a₂)).1 = v := (Finset.mem_filter.mp h2).2
          have hbne : (σ (u, a₁)).2 ≠ (σ (u, a₂)).2 := fun hEq ↦
            hne (congrArg Prod.snd (σ.injective (Prod.ext (hv1.trans hv2.symm) hEq)))
          rw [Finset.sum_eq_single (σ (u, a₁)).2]
          · rw [Finset.sum_eq_single (σ (u, a₂)).2]
            · have hp1 : σ (u, a₁) = (v, (σ (u, a₁)).2) := Prod.ext hv1 rfl
              have hp2 : σ (u, a₂) = (v, (σ (u, a₂)).2) := Prod.ext hv2 rfl
              rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hne, hbne, hp1, hp2⟩)]
            · intro b₂ _ hb₂
              have hnot : ¬ (a₁ ≠ a₂ ∧ (σ (u, a₁)).2 ≠ b₂ ∧
                  σ (u, a₁) = (v, (σ (u, a₁)).2) ∧ σ (u, a₂) = (v, b₂)) :=
                fun hc ↦ hb₂ (congrArg Prod.snd hc.2.2.2).symm
              rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b₁ _ hb₁
            refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
            have hnot :
                ¬ (a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ σ (u, a₁) = (v, b₁) ∧ σ (u, a₂) = (v, b₂)) :=
              fun hc ↦ hb₁ (congrArg Prod.snd hc.2.2.1).symm
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
          refine Finset.sum_eq_zero fun b₁ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ ?_
          have hnot :
              ¬ (a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ σ (u, a₁) = (v, b₁) ∧ σ (u, a₂) = (v, b₂)) := by
            rintro ⟨hne, _, hp1, hp2⟩
            exact hc ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hp1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hp2⟩, hne⟩
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      simp_rw [hinner]
      have h1 : ∀ a₁ : Fin d,
          (∑ a₂ : Fin d, if a₁ ∈ S ∧ a₂ ∈ S ∧ a₁ ≠ a₂ then (1 : ℝ) else 0) =
            if a₁ ∈ S then ((S.card - 1 : ℕ) : ℝ) else 0 := by
        intro a₁
        by_cases ha₁ : a₁ ∈ S
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ha₁)]
          have hfilt : (∑ a₂ : Fin d, if a₁ ∈ S ∧ a₂ ∈ S ∧ a₁ ≠ a₂ then (1 : ℝ) else 0) =
              ((S.erase a₁).card : ℝ) := by
            rw [Finset.sum_boole (R := ℝ)]; congr 2; ext a₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ha₁]
            tauto
          rw [hfilt, Finset.card_erase_of_mem ha₁]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false ha₁)]
          exact Finset.sum_eq_zero fun a₂ _ ↦ by simp [ha₁]
      simp_rw [h1]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
      have hfiltS : Finset.univ.filter (fun a₁ : Fin d ↦ a₁ ∈ S) = S := by ext a₁; simp
      rw [hfiltS]
    rw [h4, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hnat : 2 * (S.card - 1) ≤ S.card * (S.card - 1) := by
      cases hs : S.card with
      | zero => simp
      | succ s' =>
        cases s' with
        | zero => simp
        | succ s'' => exact Nat.mul_le_mul_right _ (by omega)
    have hR : (2 : ℝ) * ((bipMult σ u v - 1 : ℕ) : ℝ) ≤ ((S.card * (S.card - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hexp_pair :
      uniformExpect pairSum =
        ∑ u : Fin m, ∑ v : Fin m, ∑ a₁ : Fin d, ∑ a₂ : Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d,
          if a₁ ≠ a₂ ∧ b₁ ≠ b₂
          then (1 : ℝ) / (((m * d : ℕ) : ℝ) * ((m * d - 1 : ℕ) : ℝ))
          else 0 := by
    rw [uniformExpect_eq]
    unfold pairSum
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    by_cases hab : a₁ ≠ a₂ ∧ b₁ ≠ b₂
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hab)]
      let aF : Fin 2 → Fin m × Fin d := ![(u, a₁), (u, a₂)]
      let bF : Fin 2 → Fin m × Fin d := ![(v, b₁), (v, b₂)]
      have hp := uniformProb_bipPairing_prescribed hmd aF bF
        (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [aF, hab.1.symm])
        (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [bF, hab.2.symm])
      rw [Finset.prod_range_succ, Finset.prod_range_one] at hp
      simp only [Nat.sub_zero] at hp
      rw [uniformProb_eq] at hp
      have hmul : (1 : ℝ) / ((m * d : ℕ) : ℝ) * ((1 : ℝ) / ((m * d - 1 : ℕ) : ℝ)) =
          (1 : ℝ) / (((m * d : ℕ) : ℝ) * ((m * d - 1 : ℕ) : ℝ)) := by ring
      rw [← hmul, ← hp]
      congr 1
      rw [← Finset.sum_boole (R := ℝ)]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [Fin.forall_fin_two, aF, bF, hab.1, hab.2]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hab)]
      have h0 : ∀ σ : BipartitePairing m d,
          (if a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ σ (u, a₁) = (v, b₁) ∧ σ (u, a₂) = (v, b₂)
            then (1 : ℝ) else 0) = 0 := fun σ ↦ by
        have hnot : ¬ (a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ σ (u, a₁) = (v, b₁) ∧ σ (u, a₂) = (v, b₂)) := by
          rintro ⟨h1, h2, _, _⟩; exact hab ⟨h1, h2⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      simp_rw [h0]; simp
  have hden_ge : ((m * d : ℕ) : ℝ) ^ 2 / 2 ≤ ((m * d : ℕ) : ℝ) * ((m * d - 1 : ℕ) : ℝ) := by
    have hsub : ((m * d - 1 : ℕ) : ℝ) = ((m * d : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]
    have hmdR : (2 : ℝ) ≤ ((m * d : ℕ) : ℝ) := by exact_mod_cast hmd
    nlinarith
  have hpair_le : uniformExpect pairSum ≤ 2 * (d : ℝ) ^ 2 := by
    rw [hexp_pair]
    set c : ℝ := (1 : ℝ) / (((m * d : ℕ) : ℝ) * ((m * d - 1 : ℕ) : ℝ))
    have hle1 :
        (∑ u : Fin m, ∑ v : Fin m, ∑ a₁ : Fin d, ∑ a₂ : Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d,
          (if a₁ ≠ a₂ ∧ b₁ ≠ b₂ then c else 0)) ≤
        ((m : ℝ) ^ 2 * (d : ℝ) ^ 4) * c := by
      calc _ ≤ ∑ _u : Fin m, ∑ _v : Fin m, ∑ _a₁ : Fin d, ∑ _a₂ : Fin d, ∑ _b₁ : Fin d,
                ∑ _b₂ : Fin d, c := by
              refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
                Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
                  Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ ?_
              split_ifs
              · exact le_rfl
              · positivity
        _ = ((m : ℝ) ^ 2 * (d : ℝ) ^ 4) * c := by simp; ring
    have hmd_pos : (0 : ℝ) < ((m * d : ℕ) : ℝ) ^ 2 / 2 := by
      have hmdR : (2 : ℝ) ≤ ((m * d : ℕ) : ℝ) := by exact_mod_cast hmd
      positivity
    calc _ ≤ ((m : ℝ) ^ 2 * (d : ℝ) ^ 4) * c := hle1
      _ = ((m : ℝ) ^ 2 * (d : ℝ) ^ 4) / (((m * d : ℕ) : ℝ) * ((m * d - 1 : ℕ) : ℝ)) := by
            simp only [c, mul_one_div]
      _ ≤ ((m : ℝ) ^ 2 * (d : ℝ) ^ 4) / (((m * d : ℕ) : ℝ) ^ 2 / 2) :=
            div_le_div_of_nonneg_left (by positivity) hmd_pos hden_ge
      _ = 2 * (d : ℝ) ^ 2 := by
            have hmdne : (m : ℝ) * (d : ℝ) ≠ 0 := by
              have : (2 : ℝ) ≤ (m : ℝ) * (d : ℝ) := by exact_mod_cast hmd
              linarith
            have hm_ne : (m : ℝ) ≠ 0 := left_ne_zero_of_mul hmdne
            have hd_ne : (d : ℝ) ≠ 0 := right_ne_zero_of_mul hmdne
            push_cast; field_simp
  have hexp_le : uniformExpect (fun σ : BipartitePairing m d ↦ (bipExcessMult σ : ℝ)) ≤
      uniformExpect pairSum / 2 := by
    rw [uniformExpect_eq, uniformExpect_eq, div_div,
      mul_comm (Fintype.card (BipartitePairing m d) : ℝ) 2, ← div_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (α := ℝ) _)
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun σ _ ↦ hpw σ
  linarith

/-- Bipartite level set: pairings with `bipExcessMult σ = k`. -/
def bipLevel (m d k : ℕ) : Finset (BipartitePairing m d) :=
  Finset.univ.filter fun σ : BipartitePairing m d ↦ bipExcessMult σ = k

/-- Bipartite parallel-edge switching inequality: for `1 ≤ d`, `16 * d ≤ m`,
`2 * k ≤ m * d / 4`, we have `k * |bipLevel m d k| ≤ 2 * d^2 * |bipLevel m d (k - 1)|`. -/
theorem card_bipLevel_le {m d k : ℕ} (hd : 1 ≤ d) (hm : 16 * d ≤ m)
    (hbound : 2 * k ≤ m * d / 4) :
    k * (bipLevel m d k).card ≤ 2 * d ^ 2 * (bipLevel m d (k - 1)).card := by
  classical
  -- `switchBip σ x₁ x₂ := σ.trans (Equiv.swap (σ x₁) (σ x₂))` swaps the targets of `x₁` and `x₂`.
  let switchBip (σ : BipartitePairing m d) (x₁ x₂ : Fin m × Fin d) : BipartitePairing m d :=
    σ.trans (Equiv.swap (σ x₁) (σ x₂))
  let GoodPair (σ : BipartitePairing m d) (x₁ x₂ : Fin m × Fin d) : Prop :=
    2 ≤ bipMult σ x₁.1 (σ x₁).1 ∧
    bipMult σ x₂.1 (σ x₂).1 = 1 ∧
    bipMult σ x₁.1 (σ x₂).1 = 0 ∧
    bipMult σ x₂.1 (σ x₁).1 = 0
  let R (σ σ' : BipartitePairing m d) : Prop :=
    ∃ x₁ x₂ : Fin m × Fin d, GoodPair σ x₁ x₂ ∧ σ' = switchBip σ x₁ x₂
  -- Effect of `switchBip` on `bipExcessMult`: drops by exactly `1` on a `GoodPair`!
  have hswitch_excess : ∀ (σ : BipartitePairing m d) (x₁ x₂ : Fin m × Fin d),
      GoodPair σ x₁ x₂ → bipExcessMult (switchBip σ x₁ x₂) = bipExcessMult σ - 1 := by
    intro σ x₁ x₂ ⟨hpar, hm2, h01, h02⟩
    set u₁ := x₁.1; set v₁ := (σ x₁).1; set u₂ := x₂.1; set v₂ := (σ x₂).1
    have hu_ne : u₁ ≠ u₂ := by
      intro hEq; rw [← hEq] at h02; omega
    have hv_ne : v₁ ≠ v₂ := by
      intro hEq; rw [← hEq] at h01; omega
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hu_ne (congrArg Prod.fst h)
    let σ' := switchBip σ x₁ x₂
    have hσ'_apply : ∀ z : Fin m × Fin d,
        σ' z = if z = x₁ then σ x₂ else if z = x₂ then σ x₁ else σ z := by
      intro z
      dsimp only [σ', switchBip, Equiv.trans_apply]
      by_cases h1 : z = x₁
      · subst h1; simp [Equiv.swap_apply_left]
      · by_cases h2 : z = x₂
        · subst h2; simp [h1, Equiv.swap_apply_right]
        · simp only [h1, h2, ↓reduceIte]
          exact Equiv.swap_apply_of_ne_of_ne (σ.injective.ne h1) (σ.injective.ne h2)
    have hm_u1v1 : bipMult σ' u₁ v₁ = bipMult σ u₁ v₁ - 1 := by
      let S := Finset.univ.filter fun a : Fin d ↦ (σ (u₁, a)).1 = v₁
      let S' := Finset.univ.filter fun a : Fin d ↦ (σ' (u₁, a)).1 = v₁
      have hS' : S' = S.erase x₁.2 := by
        ext a
        simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hσ'_apply]
        by_cases ha : a = x₁.2
        · subst ha
          have hp : (u₁, x₁.2) = x₁ := rfl
          simp only [hp, ↓reduceIte]
          exact ⟨fun h ↦ absurd h hv_ne.symm, fun h ↦ absurd rfl h.1⟩
        · have h1 : (u₁, a) ≠ x₁ := fun h ↦ ha (show (u₁, a).2 = x₁.2 from congrArg Prod.snd h)
          have h2 : (u₁, a) ≠ x₂ := fun h ↦ hu_ne (show (u₁, a).1 = x₂.1 from congrArg Prod.fst h)
          simp only [h1, h2, ↓reduceIte]
          exact ⟨fun h ↦ ⟨ha, h⟩, fun ⟨_, h⟩ ↦ h⟩
      have hx₁_mem : x₁.2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      change S'.card = S.card - 1
      rw [hS', Finset.card_erase_of_mem hx₁_mem]
    have hm_other : ∀ u v : Fin m, ¬ (u = u₁ ∧ v = v₁) →
        bipMult σ' u v - 1 = bipMult σ u v - 1 := by
      intro u v hnot
      by_cases h1 : u = u₁ ∧ v = v₂
      · rcases h1 with ⟨rfl, rfl⟩
        have hle1 : bipMult σ' u₁ v₂ ≤ 1 := by
          unfold bipMult; rw [Finset.card_le_one]
          intro a₁ ha₁ a₂ ha₂
          have hq : ∀ a : Fin d, (σ' (u₁, a)).1 = v₂ → a = x₁.2 := by
            intro a ha; rw [hσ'_apply] at ha
            by_cases h1' : (u₁, a) = x₁
            · exact show (u₁, a).2 = x₁.2 from congrArg Prod.snd h1'
            · have h2' : (u₁, a) ≠ x₂ :=
                fun h ↦ hu_ne (show (u₁, a).1 = x₂.1 from congrArg Prod.fst h)
              simp only [h1', h2', ↓reduceIte] at ha
              have : 0 < bipMult σ u₁ v₂ :=
                Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
              omega
          exact (hq a₁ (Finset.mem_filter.mp ha₁).2).trans (hq a₂ (Finset.mem_filter.mp ha₂).2).symm
        omega
      · by_cases h2 : u = u₂ ∧ v = v₁
        · rcases h2 with ⟨rfl, rfl⟩
          have hle1 : bipMult σ' u₂ v₁ ≤ 1 := by
            unfold bipMult; rw [Finset.card_le_one]
            intro a₁ ha₁ a₂ ha₂
            have hq : ∀ a : Fin d, (σ' (u₂, a)).1 = v₁ → a = x₂.2 := by
              intro a ha; rw [hσ'_apply] at ha
              have h1' : (u₂, a) ≠ x₁ :=
                fun h ↦ hu_ne.symm (show (u₂, a).1 = x₁.1 from congrArg Prod.fst h)
              by_cases h2' : (u₂, a) = x₂
              · exact show (u₂, a).2 = x₂.2 from congrArg Prod.snd h2'
              · simp only [h1', h2', ↓reduceIte] at ha
                have : 0 < bipMult σ u₂ v₁ :=
                  Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
                omega
            exact (hq a₁ (Finset.mem_filter.mp ha₁).2).trans
              (hq a₂ (Finset.mem_filter.mp ha₂).2).symm
          omega
        · by_cases h3 : u = u₂ ∧ v = v₂
          · rcases h3 with ⟨rfl, rfl⟩
            have h0 : bipMult σ' u₂ v₂ = 0 := by
              unfold bipMult; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro a _ ha; rw [hσ'_apply] at ha
              have h1' : (u₂, a) ≠ x₁ :=
                fun h ↦ hu_ne.symm (show (u₂, a).1 = x₁.1 from congrArg Prod.fst h)
              by_cases h2' : (u₂, a) = x₂
              · simp only [h1', ↓reduceIte] at ha
                simp only [h2', ↓reduceIte] at ha
                exact hv_ne ha
              · simp only [h1', h2', ↓reduceIte] at ha
                have hne : a ≠ x₂.2 := fun h ↦ h2' (Prod.ext rfl h)
                let T := Finset.univ.filter fun c : Fin d ↦ (σ (u₂, c)).1 = v₂
                have hle1 : T.card ≤ 1 := by change bipMult σ u₂ v₂ ≤ 1; omega
                have haT : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
                have hxT : x₂.2 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
                exact hne (Finset.card_le_one.mp hle1 a haT x₂.2 hxT)
            omega
          · suffices bipMult σ' u v = bipMult σ u v by rw [this]
            unfold bipMult; congr 1; ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσ'_apply]
            by_cases h1' : (u, a) = x₁
            · have hu : u = u₁ := show (u, a).1 = x₁.1 from congrArg Prod.fst h1'
              have hv2 : v ≠ v₂ := fun hv ↦ h1 ⟨hu, hv⟩
              have hv1 : v ≠ v₁ := fun hv ↦ hnot ⟨hu, hv⟩
              simp only [h1', ↓reduceIte]
              exact ⟨fun h ↦ absurd h.symm hv2, fun h ↦ absurd h.symm hv1⟩
            · by_cases h2' : (u, a) = x₂
              · have hu : u = u₂ := show (u, a).1 = x₂.1 from congrArg Prod.fst h2'
                have hv1 : v ≠ v₁ := fun hv ↦ h2 ⟨hu, hv⟩
                have hv2 : v ≠ v₂ := fun hv ↦ h3 ⟨hu, hv⟩
                simp only [h1', ↓reduceIte]
                simp only [h2', ↓reduceIte]
                exact ⟨fun h ↦ absurd h.symm hv1, fun h ↦ absurd h.symm hv2⟩
              · simp only [h1', h2', ↓reduceIte]
    have hsum_add : bipExcessMult σ' + 1 = bipExcessMult σ := by
      unfold bipExcessMult
      have hsplit : ∀ f : Fin m → Fin m → ℕ,
          (∑ u : Fin m, ∑ v : Fin m, f u v) =
            f u₁ v₁ + ∑ u : Fin m, ∑ v : Fin m, if u = u₁ ∧ v = v₁ then 0 else f u v := by
        intro f
        have h1 : ∀ u : Fin m,
            (∑ v : Fin m, f u v) =
              (if u = u₁ then f u₁ v₁ else 0) +
                ∑ v : Fin m, if u = u₁ ∧ v = v₁ then 0 else f u v := by
          intro u
          by_cases hu : u = u₁
          · subst hu
            simp only [↓reduceIte]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₁)]
            congr 1
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v₁)]
            simp only [and_self, ↓reduceIte, add_zero]
            refine Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
          · simp only [hu, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun v _ ↦ by simp only [false_and, ↓reduceIte]
        simp_rw [h1, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single u₁]
        · simp
        · intro u _ hu; simp [hu]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      rw [hsplit (fun u v ↦ bipMult σ' u v - 1), hsplit (fun u v ↦ bipMult σ u v - 1)]
      have hrest :
          (∑ u : Fin m, ∑ v : Fin m, if u = u₁ ∧ v = v₁ then 0 else bipMult σ' u v - 1) =
          ∑ u : Fin m, ∑ v : Fin m, if u = u₁ ∧ v = v₁ then 0 else bipMult σ u v - 1 := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs with heq
        · rfl
        · exact hm_other u v heq
      rw [hrest, hm_u1v1]
      omega
    change bipExcessMult σ' = bipExcessMult σ - 1
    omega
  -- Forward degree lower bound: `k * ((m * d + 1) / 2)`
  have hforw : ∀ σ ∈ bipLevel m d k,
      k * ((m * d + 1) / 2) ≤ ((bipLevel m d (k - 1)).filter fun σ' ↦ R σ σ').card := by
    intro σ hσ
    have hσk : bipExcessMult σ = k := (Finset.mem_filter.mp hσ).2
    let GoodSet := Finset.univ.filter fun p : (Fin m × Fin d) × (Fin m × Fin d) ↦
      GoodPair σ p.1 p.2
    have hinj : GoodSet.card ≤ ((bipLevel m d (k - 1)).filter fun σ' ↦ R σ σ').card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ switchBip σ p.1 p.2) ?_ ?_
      · intro p hp
        have hg : GoodPair σ p.1 p.2 := (Finset.mem_filter.mp hp).2
        simp only [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ⟨p.1, p.2, hg, rfl⟩⟩
        rw [hswitch_excess σ p.1 p.2 hg, hσk]
      · intro p₁ hp₁ p₂ hp₂ hfeq
        have hg₁ : GoodPair σ p₁.1 p₁.2 := (Finset.mem_filter.mp hp₁).2
        have hg₂ : GoodPair σ p₂.1 p₂.2 := (Finset.mem_filter.mp hp₂).2
        have hchg₁ : switchBip σ p₁.1 p₁.2 p₁.1 ≠ σ p₁.1 := by
          dsimp only [switchBip, Equiv.trans_apply]
          rw [Equiv.swap_apply_left]
          intro h; have hfst := congrArg Prod.fst h
          have : 0 < bipMult σ p₁.1.1 (σ p₁.2).1 := by
            rw [hfst]
            exact Finset.card_pos.mpr ⟨p₁.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          have := hg₁.2.2.1; omega
        have hfeq1 : switchBip σ p₁.1 p₁.2 p₁.1 = switchBip σ p₂.1 p₂.2 p₁.1 :=
          congrArg (fun τ : BipartitePairing m d ↦ τ p₁.1) hfeq
        rw [hfeq1] at hchg₁
        have hx₁_eq : p₁.1 = p₂.1 := by
          by_contra hne1
          have hne2 : p₁.1 ≠ p₂.2 := fun h ↦ by
            have := hg₂.2.1; rw [← h] at this; have := hg₁.1; omega
          dsimp only [switchBip, Equiv.trans_apply] at hchg₁
          rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hne1) (σ.injective.ne hne2)] at hchg₁
          exact hchg₁ rfl
        have hx₂_eq : p₁.2 = p₂.2 := by
          have heval := congrArg (fun τ : BipartitePairing m d ↦ τ p₁.1) hfeq
          dsimp only [switchBip, Equiv.trans_apply] at heval
          rw [hx₁_eq, Equiv.swap_apply_left, Equiv.swap_apply_left] at heval
          exact σ.injective heval
        exact Prod.ext hx₁_eq hx₂_eq
    have hgood_ge : k * ((m * d + 1) / 2) ≤ GoodSet.card := by
      let Par := Finset.univ.filter fun x₁ : Fin m × Fin d ↦ 2 ≤ bipMult σ x₁.1 (σ x₁).1
      have hPar_eq : Par.card =
          ∑ u : Fin m, ∑ v : Fin m, if 2 ≤ bipMult σ u v then bipMult σ u v else 0 := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hsplit :
            (∑ a : Fin d, if 2 ≤ bipMult σ u (σ (u, a)).1 then 1 else 0) =
            ∑ v : Fin m, ∑ a : Fin d,
              if (σ (u, a)).1 = v ∧ 2 ≤ bipMult σ u v then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single (σ (u, a)).1]
          · simp
          · intro v _ hv; simp [Ne.symm hv]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        rw [hsplit]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases h : 2 ≤ bipMult σ u v
        · simp only [h, ↓reduceIte, and_true]; unfold bipMult; rw [Finset.card_filter]
        · simp [h]
      have hPar_ge : k ≤ Par.card := by
        rw [← hσk, hPar_eq]; unfold bipExcessMult
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        by_cases h : 2 ≤ bipMult σ u v <;> simp only [h, ↓reduceIte] <;> omega
      have hPar_le : Par.card ≤ 2 * k := by
        rw [← hσk, hPar_eq]; unfold bipExcessMult
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        by_cases h : 2 ≤ bipMult σ u v <;> simp only [h, ↓reduceIte] <;> omega
      have hcard_eq : GoodSet.card = ∑ x₁ ∈ Par,
          (Finset.univ.filter fun x₂ : Fin m × Fin d ↦
            bipMult σ x₂.1 (σ x₂).1 = 1 ∧
            bipMult σ x₁.1 (σ x₂).1 = 0 ∧ bipMult σ x₂.1 (σ x₁).1 = 0).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        rw [← Finset.sum_subset (Finset.subset_univ Par)]
        · refine Finset.sum_congr rfl fun x₁ hx₁ ↦ ?_
          have hl := (Finset.mem_filter.mp hx₁).2
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun x₂ _ ↦ by simp [GoodPair, hl]
        · intro x₁ _ hx₁
          have hnot : ¬ (2 ≤ bipMult σ x₁.1 (σ x₁).1) :=
            fun h ↦ hx₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact Finset.sum_eq_zero fun x₂ _ ↦ by simp [GoodPair, hnot]
      rw [hcard_eq]
      calc k * ((m * d + 1) / 2) ≤ Par.card * ((m * d + 1) / 2) :=
            Nat.mul_le_mul_right _ hPar_ge
        _ = ∑ _x₁ ∈ Par, ((m * d + 1) / 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun x₁ _ ↦ ?_
            let Bad1 := Finset.univ.filter fun x₂ : Fin m × Fin d ↦ 0 < bipMult σ x₁.1 (σ x₂).1
            let Bad2 := Finset.univ.filter fun x₂ : Fin m × Fin d ↦ 0 < bipMult σ x₂.1 (σ x₁).1
            let Good2 := Finset.univ.filter fun x₂ : Fin m × Fin d ↦
              bipMult σ x₂.1 (σ x₂).1 = 1 ∧
              bipMult σ x₁.1 (σ x₂).1 = 0 ∧ bipMult σ x₂.1 (σ x₁).1 = 0
            have hcover :
                (Finset.univ : Finset (Fin m × Fin d)) ⊆ Good2 ∪ (Par ∪ Bad1 ∪ Bad2) := by
              intro x₂ _
              by_cases hp : 2 ≤ bipMult σ x₂.1 (σ x₂).1
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)))
              · have hm1 : bipMult σ x₂.1 (σ x₂).1 = 1 := by
                  have : 0 < bipMult σ x₂.1 (σ x₂).1 :=
                    Finset.card_pos.mpr ⟨x₂.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
                  omega
                by_cases hb1 : 0 < bipMult σ x₁.1 (σ x₂).1
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩)))
                · by_cases hb2 : 0 < bipMult σ x₂.1 (σ x₁).1
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2⟩))
                  · exact Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, by omega, by omega⟩)
            have hBad1 : Bad1.card ≤ d * d := by
              let Rnbrs : Finset (Fin m) := Finset.univ.image fun a : Fin d ↦ (σ (x₁.1, a)).1
              have hsub : Bad1.image σ ⊆ Rnbrs ×ˢ (Finset.univ : Finset (Fin d)) := by
                intro y hy
                obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy
                have hpos : 0 < bipMult σ x₁.1 (σ x₂).1 := (Finset.mem_filter.mp hx₂).2
                obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
                exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
                  (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _⟩
              calc Bad1.card = (Bad1.image σ).card :=
                      (Finset.card_image_of_injective _ σ.injective).symm
                _ ≤ (Rnbrs ×ˢ (Finset.univ : Finset (Fin d))).card := Finset.card_le_card hsub
                _ = Rnbrs.card * d := by
                    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
                _ ≤ d * d := Nat.mul_le_mul_right d (Finset.card_image_le.trans (by simp))
            have hBad2 : Bad2.card ≤ d * d := by
              let Lnbrs : Finset (Fin m) :=
                Finset.univ.image fun b : Fin d ↦ (σ.symm ((σ x₁).1, b)).1
              have hsub : Bad2 ⊆ Lnbrs ×ˢ (Finset.univ : Finset (Fin d)) := by
                intro x₂ hx₂
                have hpos : 0 < bipMult σ x₂.1 (σ x₁).1 := (Finset.mem_filter.mp hx₂).2
                obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
                have hv : (σ (x₂.1, a)).1 = (σ x₁).1 := (Finset.mem_filter.mp ha).2
                refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(σ (x₂.1, a)).2,
                  Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
                have hp : ((σ x₁).1, (σ (x₂.1, a)).2) = σ (x₂.1, a) := Prod.ext hv.symm rfl
                rw [hp, σ.symm_apply_apply]
              calc Bad2.card ≤ (Lnbrs ×ˢ (Finset.univ : Finset (Fin d))).card :=
                      Finset.card_le_card hsub
                _ = Lnbrs.card * d := by
                    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
                _ ≤ d * d := Nat.mul_le_mul_right d (Finset.card_image_le.trans (by simp))
            have htot : m * d ≤ Good2.card + Par.card + Bad1.card + Bad2.card := by
              have h1 := Finset.card_le_card hcover
              rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
              have h2 := Finset.card_union_le Good2 (Par ∪ Bad1 ∪ Bad2)
              have h3 := Finset.card_union_le (Par ∪ Bad1) Bad2
              have h4 := Finset.card_union_le Par Bad1
              omega
            have h2d2 : 2 * (d * d) ≤ m * d / 4 := by
              have : 8 * (d * d) ≤ m * d := by nlinarith
              omega
            have hbad_sum : Par.card + Bad1.card + Bad2.card ≤ m * d / 4 + m * d / 4 := by omega
            set N := m * d
            change (N + 1) / 2 ≤ Good2.card
            omega
    exact hgood_ge.trans hinj
  -- Backward degree upper bound: `≤ m * d * d^2`
  have hback : ∀ σ' ∈ bipLevel m d (k - 1),
      ((bipLevel m d k).filter fun σ ↦ R σ σ').card ≤ m * d * d ^ 2 := by
    intro σ' _
    let Choices := (Finset.univ : Finset ((Fin m × Fin d) × (Fin d × Fin d)))
    have hChoices : Choices.card = m * d * d ^ 2 := by simp [Choices, sq]
    rw [← hChoices]
    let g : (Fin m × Fin d) × (Fin d × Fin d) → BipartitePairing m d := fun t ↦
      let u := t.1.1
      let v := (σ' t.1).1
      switchBip σ' (u, t.2.1) (σ'.symm (v, t.2.2))
    refine Finset.card_le_card_of_surjOn g fun σ hσ ↦ ?_
    obtain ⟨x₁, x₂, hg, hσ'eq⟩ := (Finset.mem_filter.mp hσ).2
    have hex : ∃ c : Fin d, c ≠ x₁.2 ∧ (σ (x₁.1, c)).1 = (σ x₁).1 := by
      by_contra hall; push Not at hall
      have hsub :
          (Finset.univ.filter fun c : Fin d ↦ (σ (x₁.1, c)).1 = (σ x₁).1) ⊆ {x₁.2} := by
        intro c hc; rw [Finset.mem_singleton]; by_contra hne
        exact hall c hne (Finset.mem_filter.mp hc).2
      have h1 := Finset.card_le_card hsub; simp at h1
      have h2 := hg.1; unfold bipMult at h2; omega
    obtain ⟨c₀, hc₀ne, hc₀m⟩ := hex
    have hc₀' : (σ' (x₁.1, c₀)).1 = (σ x₁).1 := by
      rw [hσ'eq]; dsimp only [switchBip, Equiv.trans_apply]
      have h1 : (x₁.1, c₀) ≠ x₁ := fun h ↦ hc₀ne (show (x₁.1, c₀).2 = x₁.2 from congrArg Prod.snd h)
      have h2 : (x₁.1, c₀) ≠ x₂ := fun h ↦ by
        have hu : x₁.1 = x₂.1 := show (x₁.1, c₀).1 = x₂.1 from congrArg Prod.fst h
        have := hg.2.2.2; rw [← hu] at this; have := hg.1; omega
      rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne h1) (σ.injective.ne h2), hc₀m]
    refine ⟨((x₁.1, c₀), (x₁.2, (σ x₁).2)), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    dsimp only [g, switchBip]
    have hpair1 : (x₁.1, x₁.2) = x₁ := rfl
    have hpair2 : ((σ' (x₁.1, c₀)).1, (σ x₁).2) = σ x₁ := Prod.ext hc₀' rfl
    rw [hpair1, hpair2, hσ'eq]
    have hinv_target : (σ.trans (Equiv.swap (σ x₁) (σ x₂))).symm (σ x₁) = x₂ := by
      rw [Equiv.symm_apply_eq]
      simp [Equiv.swap_apply_right]
    rw [hinv_target]
    refine Equiv.ext fun z ↦ ?_
    dsimp only [switchBip, Equiv.trans_apply]
    have h1 : (Equiv.swap (σ x₁) (σ x₂)) (σ x₁) = σ x₂ := Equiv.swap_apply_left _ _
    have h2 : (Equiv.swap (σ x₁) (σ x₂)) (σ x₂) = σ x₁ := Equiv.swap_apply_right _ _
    rw [h1, h2, Equiv.swap_comm, Equiv.swap_apply_self]
  have hdc := card_le_of_bipartite_degrees (bipLevel m d k) (bipLevel m d (k - 1)) R
    (k * ((m * d + 1) / 2)) (m * d * d ^ 2) hforw hback
  have hcancel : m * d ≤ 2 * ((m * d + 1) / 2) := by omega
  have hpos_half : 0 < (m * d + 1) / 2 := by
    have : 2 ≤ m * d := by nlinarith
    omega
  have hstep : k * (bipLevel m d k).card * ((m * d + 1) / 2) ≤
      2 * d ^ 2 * (bipLevel m d (k - 1)).card * ((m * d + 1) / 2) := by
    calc k * (bipLevel m d k).card * ((m * d + 1) / 2)
        = k * ((m * d + 1) / 2) * (bipLevel m d k).card := by ring
      _ ≤ m * d * d ^ 2 * (bipLevel m d (k - 1)).card := hdc
      _ ≤ 2 * ((m * d + 1) / 2) * d ^ 2 * (bipLevel m d (k - 1)).card := by
            gcongr
      _ = 2 * d ^ 2 * (bipLevel m d (k - 1)).card * ((m * d + 1) / 2) := by ring
  exact Nat.le_of_mul_le_mul_right hstep hpos_half

/-- Iterated bipartite switching bound: for `2 * k ≤ m * d / 4`, `1 ≤ d`, `16 * d ≤ m`,
`|bipLevel m d k| ≤ ((2 d^2)^k / k!) * |bipLevel m d 0|`. -/
theorem card_bipLevel_iter_le {m d k : ℕ} (hd : 1 ≤ d) (hm : 16 * d ≤ m)
    (hbound : 2 * k ≤ m * d / 4) :
    ((bipLevel m d k).card : ℝ) ≤
      ((2 * (d : ℝ) ^ 2) ^ k / (k.factorial : ℝ)) * ((bipLevel m d 0).card : ℝ) := by
  induction k with
  | zero => simp
  | succ k' ih =>
    have h1 := card_bipLevel_le (m := m) (d := d) (k := k' + 1) hd hm hbound
    have h1R : ((k' + 1 : ℕ) : ℝ) * ((bipLevel m d (k' + 1)).card : ℝ) ≤
        (2 * (d : ℝ) ^ 2) * ((bipLevel m d k').card : ℝ) := by
      simpa [Nat.add_sub_cancel] using (Nat.cast_le (α := ℝ)).mpr h1
    have hih := ih (by omega)
    have hkpos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
    have hfact : (((k' + 1).factorial : ℕ) : ℝ) = ((k' + 1 : ℕ) : ℝ) * (k'.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [pow_succ, hfact]
    calc ((bipLevel m d (k' + 1)).card : ℝ)
        ≤ (2 * (d : ℝ) ^ 2) * ((bipLevel m d k').card : ℝ) / ((k' + 1 : ℕ) : ℝ) :=
          (le_div_iff₀ hkpos).mpr (by linarith)
      _ ≤ (2 * (d : ℝ) ^ 2) * (((2 * (d : ℝ) ^ 2) ^ k' / (k'.factorial : ℝ)) *
            ((bipLevel m d 0).card : ℝ)) / ((k' + 1 : ℕ) : ℝ) := by gcongr
      _ = (2 * (d : ℝ) ^ 2) ^ k' * (2 * (d : ℝ) ^ 2) /
            (((k' + 1 : ℕ) : ℝ) * (k'.factorial : ℝ)) * ((bipLevel m d 0).card : ℝ) := by ring

/-- Explicit simplicity probability lower bound for the bipartite configuration model:
for all `1 ≤ d` and `16 * d ≤ m`,
`Pr_{σ ∈ BipartitePairing m d}[IsSimpleBipPairing σ] ≥ (1 / 2) * exp (-2 * d^2)`. -/
theorem simple_bipPairing_prob_ge {m d : ℕ} (hd : 1 ≤ d) (hm : 16 * d ≤ m) :
    (1 / 2 : ℝ) * Real.exp (-2 * (d : ℝ) ^ 2) ≤
      uniformProb (IsSimpleBipPairing (m := m) (d := d)) := by
  classical
  have hmd2 : 2 ≤ m * d := by nlinarith
  have : Nonempty (BipartitePairing m d) := ⟨Equiv.refl _⟩
  have hPcard_pos : (0 : ℝ) < (Fintype.card (BipartitePairing m d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let K : ℕ := m * d / 8
  have hK_ge : (2 : ℝ) * (d : ℝ) ^ 2 ≤ (K : ℝ) := by
    have h1 : 2 * d ^ 2 ≤ K := by
      have : 16 * d ^ 2 ≤ m * d := by nlinarith
      omega
    exact_mod_cast h1
  have htail :
      uniformProb (fun σ : BipartitePairing m d ↦ K < bipExcessMult σ) ≤ 1 / 2 := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have hmarkov := uniformProb_ge_le_expect_div (α := BipartitePairing m d)
      (f := fun σ ↦ (bipExcessMult σ : ℝ)) (fun _ ↦ by positivity) hK_pos
    have hmono :
        uniformProb (fun σ : BipartitePairing m d ↦ K < bipExcessMult σ) ≤
          uniformProb (fun σ : BipartitePairing m d ↦ (K : ℝ) ≤ (bipExcessMult σ : ℝ)) :=
      uniformProb_mono fun σ hlt ↦ (Nat.cast_lt.mpr hlt).le
    calc uniformProb (fun σ : BipartitePairing m d ↦ K < bipExcessMult σ)
        ≤ uniformExpect (fun σ : BipartitePairing m d ↦ (bipExcessMult σ : ℝ)) / (K : ℝ) :=
          hmono.trans hmarkov
      _ ≤ (d : ℝ) ^ 2 / (K : ℝ) :=
          div_le_div_of_nonneg_right (expect_bipExcessMult_le hd hmd2) hK_pos.le
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hK_pos]; linarith
  have hgood_prob :
      (1 / 2 : ℝ) ≤ uniformProb (fun σ : BipartitePairing m d ↦ bipExcessMult σ ≤ K) := by
    have hc := uniformProb_not (α := BipartitePairing m d)
      (fun σ : BipartitePairing m d ↦ K < bipExcessMult σ)
    have heq : (fun σ : BipartitePairing m d ↦ ¬ (K < bipExcessMult σ)) =
        (fun σ : BipartitePairing m d ↦ bipExcessMult σ ≤ K) := by
      ext σ; exact not_lt
    rw [heq] at hc
    linarith
  have hpart_card :
      ((Finset.univ.filter fun σ : BipartitePairing m d ↦ bipExcessMult σ ≤ K).card : ℝ) ≤
        Real.exp (2 * (d : ℝ) ^ 2) * ((bipLevel m d 0).card : ℝ) := by
    have hsum_eq :
        (Finset.univ.filter fun σ : BipartitePairing m d ↦ bipExcessMult σ ≤ K).card =
        ∑ k ∈ Finset.range (K + 1), (bipLevel m d k).card := by
      rw [Finset.card_filter]
      have h1 : ∀ σ : BipartitePairing m d,
          (if bipExcessMult σ ≤ K then 1 else 0) =
          ∑ k ∈ Finset.range (K + 1), if bipExcessMult σ = k then 1 else 0 := by
        intro σ
        by_cases hσ : bipExcessMult σ ≤ K
        · simp only [hσ, ↓reduceIte]
          rw [Finset.sum_eq_single (bipExcessMult σ)]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro hc; exact absurd (Finset.mem_range.mpr (by omega)) hc
        · simp only [hσ, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hne : bipExcessMult σ ≠ k := by
            have := Finset.mem_range.mp hk; omega
          simp [hne]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      unfold bipLevel; rw [Finset.card_filter]
    rw [hsum_eq, Nat.cast_sum]
    calc ∑ k ∈ Finset.range (K + 1), ((bipLevel m d k).card : ℝ)
        ≤ ∑ k ∈ Finset.range (K + 1),
            ((2 * (d : ℝ) ^ 2) ^ k / (k.factorial : ℝ)) * ((bipLevel m d 0).card : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact card_bipLevel_iter_le hd hm (by omega)
      _ = (∑ k ∈ Finset.range (K + 1), (2 * (d : ℝ) ^ 2) ^ k / (k.factorial : ℝ)) *
            ((bipLevel m d 0).card : ℝ) := (Finset.sum_mul _ _ _).symm
      _ ≤ Real.exp (2 * (d : ℝ) ^ 2) * ((bipLevel m d 0).card : ℝ) :=
          mul_le_mul_of_nonneg_right
            (Real.sum_le_exp_of_nonneg (by positivity) (K + 1)) (Nat.cast_nonneg _)
  have hlevel0 : bipLevel m d 0 = Finset.univ.filter (IsSimpleBipPairing (m := m) (d := d)) := by
    ext σ; simp [bipLevel, isSimpleBipPairing_iff_zero]
  rw [uniformProb_eq] at hgood_prob ⊢
  rw [hlevel0] at hpart_card
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (2 * (d : ℝ) ^ 2) *
      (((Finset.univ.filter (IsSimpleBipPairing (m := m) (d := d))).card : ℝ) /
        (Fintype.card (BipartitePairing m d) : ℝ)) := by
    calc (1 / 2 : ℝ)
        ≤ ((Finset.univ.filter fun σ : BipartitePairing m d ↦ bipExcessMult σ ≤ K).card : ℝ) /
            (Fintype.card (BipartitePairing m d) : ℝ) := hgood_prob
      _ ≤ (Real.exp (2 * (d : ℝ) ^ 2) *
            ((Finset.univ.filter (IsSimpleBipPairing (m := m) (d := d))).card : ℝ)) /
            (Fintype.card (BipartitePairing m d) : ℝ) :=
          div_le_div_of_nonneg_right hpart_card hPcard_pos.le
      _ = _ := by ring
  have hexp_neg : Real.exp (-2 * (d : ℝ) ^ 2) = (Real.exp (2 * (d : ℝ) ^ 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp_neg]
  have hpos_e : 0 < Real.exp (2 * (d : ℝ) ^ 2) := Real.exp_pos _
  calc (1 / 2 : ℝ) * (Real.exp (2 * (d : ℝ) ^ 2))⁻¹
      ≤ (Real.exp (2 * (d : ℝ) ^ 2) *
          (((Finset.univ.filter (IsSimpleBipPairing (m := m) (d := d))).card : ℝ) /
            (Fintype.card (BipartitePairing m d) : ℝ))) *
          (Real.exp (2 * (d : ℝ) ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hpos_e).le
    _ = _ := by field_simp

/-- Positivity of `uniformProb IsSimpleBipPairing` for `1 ≤ d`, `16 * d ≤ m`. -/
theorem simple_bipPairing_prob_pos {m d : ℕ} (hd : 1 ≤ d) (hm : 16 * d ≤ m) :
    0 < uniformProb (IsSimpleBipPairing (m := m) (d := d)) :=
  lt_of_lt_of_le (by positivity) (simple_bipPairing_prob_ge hd hm)

/-- Existence of `FixedBipGraph m d` for `1 ≤ d`, `16 * d ≤ m`. -/
theorem nonempty_fixedBipGraph {m d : ℕ} (hd : 1 ≤ d) (hm : 16 * d ≤ m) :
    Nonempty (FixedBipGraph m d) := by
  have hpos := simple_bipPairing_prob_pos hd hm
  rw [uniformProb_eq] at hpos
  have hcpos : 0 < (Finset.univ.filter (IsSimpleBipPairing (m := m) (d := d))).card := by
    by_contra h0
    have hc : (Finset.univ.filter (IsSimpleBipPairing (m := m) (d := d))).card = 0 := by omega
    rw [hc] at hpos; simp at hpos
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hcpos
  have hsimp : IsSimpleBipPairing σ := (Finset.mem_filter.mp hσ).2
  exact ⟨⟨bipPairingGraph σ, bipPairingGraph_mem_fixedBip σ hsimp⟩⟩

end Papers.arxiv_2011_13420

end
