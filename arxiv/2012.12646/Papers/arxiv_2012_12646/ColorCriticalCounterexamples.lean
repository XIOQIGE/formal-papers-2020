module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "On Tur\'an-good graphs",
   arXiv:2012.12646, https://arxiv.org/abs/2012.12646. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12646.Defs
public import Papers.arxiv_2012_12646.MultipartiteAux
public import PaperLib.Combinatorics.ExtremalGraphTheory.CompleteMultipartiteTuran
public import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovMultipartite
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
import PaperLib.Combinatorics.ExtremalGraphTheory.TuranGood
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Non-Critical Direction (`arXiv:2012.12646`, Sections 1 and 3)

Formalizes the literal counterexamples for `Theorem \ref{gpl}` and `Theorem \ref{critver}`, the
`T'_k(n)` strict-surplus construction for graphs without color-critical vertices, and the
isolated-vertex-free padding lemma from Dániel Gerbner's "On Turán-good graphs"
(`arXiv:2012.12646`), using standard Lean axioms:

1. `gpl_literal_counterexample`: `K_{4, 1, 1, 1}` satisfies the literal hypotheses of
   `Theorem \ref{gpl}` yet is not `5`-Turán-good.
2. `critver_literal_counterexample_edgeless`, `critver_literal_counterexample_isolated_vertex`,
   `critver_literal_counterexample_k1`, `critver_chi_two_counterexample`: exact counterexamples
   demonstrating the necessity of `H ≠ ⊥`, no isolated vertices in `F`, and `3 ≤ χ(F)`.
3. `not_isFTuranGood_of_not_hasColorCriticalVertex` and `free_sum_bot_of_no_isolated`.
-/

public section

namespace Papers.arxiv_2012_12646

open Filter Finset SimpleGraph

/-! ### 1. Private Copy-Count Helpers and Padding Lemma -/

section Helpers

private lemma copyCount_lt_of_le_of_notMem {V W : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {H : SimpleGraph W}
    (K₀ : G₂.Subgraph) (hK₀ : Nonempty (H ≃g K₀.coe))
    (hnot : ∃ u v : V, K₀.Adj u v ∧ ¬ G₁.Adj u v) :
    G₁.copyCount H < G₂.copyCount H := by
  classical
  have := Fintype.ofFinite {K : G₁.Subgraph // Nonempty (H ≃g K.coe)}
  have := Fintype.ofFinite {K : G₂.Subgraph // Nonempty (H ≃g K.coe)}
  let inc : G₁ →g G₂ := ⟨id, fun h ↦ hle h⟩
  let mapK (x : {K : G₁.Subgraph // Nonempty (H ≃g K.coe)}) :
      {K : G₂.Subgraph // Nonempty (H ≃g K.coe)} :=
    ⟨x.1.map inc, x.2.map fun φ ↦ φ.trans
      { toFun := fun v ↦ ⟨v.1, ⟨v.1, v.2, rfl⟩⟩
        invFun := fun v ↦ ⟨v.1, by rcases v.2 with ⟨_, ha, rfl⟩; exact ha⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by rintro ⟨a, _⟩ ⟨b, _⟩; simp [Subgraph.map_adj, Relation.Map, inc] }⟩
  have hinj : Function.Injective mapK := fun ⟨K₁, _⟩ ⟨K₂, _⟩ hEq ↦ by
    have hK : K₁.map inc = K₂.map inc := congrArg Subtype.val hEq
    refine Subtype.ext (Subgraph.ext ?_ ?_)
    · ext v; simpa [Subgraph.map_verts, inc] using Set.ext_iff.mp (congrArg Subgraph.verts hK) v
    · funext u v; apply propext
      simpa [Subgraph.map_adj, Relation.Map, inc] using congrFun₂ (congrArg Subgraph.Adj hK) u v
  have hmem : (⟨K₀, hK₀⟩ : {K : G₂.Subgraph // Nonempty (H ≃g K.coe)}) ∉ Set.range mapK := by
    rintro ⟨⟨K₁, _⟩, hEq⟩
    obtain ⟨u, v, huv, hnot1⟩ := hnot
    have hK : K₁.map inc = K₀ := congrArg Subtype.val hEq
    have hmap : (K₁.map inc).Adj u v := hK ▸ huv
    rcases hmap with ⟨_, _, hab, rfl, rfl⟩; exact hnot1 (K₁.adj_sub hab)
  rw [SimpleGraph.copyCount, SimpleGraph.copyCount, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_lt_of_injective_of_notMem mapK hinj hmem

private lemma copyCount_top_fin_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.copyCount (⊤ : SimpleGraph (Fin 1)) = Fintype.card V := by
  classical
  have haut : Nat.card ((⊤ : SimpleGraph (Fin 1)) ≃g (⊤ : SimpleGraph (Fin 1))) = 1 := by
    have : Unique ((⊤ : SimpleGraph (Fin 1)) ≃g (⊤ : SimpleGraph (Fin 1))) :=
      ⟨⟨.refl⟩, fun e ↦ RelIso.ext fun x ↦ Subsingleton.elim (e x) x⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_unique]
  let e : Copy (⊤ : SimpleGraph (Fin 1)) G ≃ V :=
    { toFun := fun f ↦ f 0
      invFun := fun v ↦ ⟨⟨fun _ ↦ v, fun {a b} hab ↦ absurd (Subsingleton.elim a b) hab⟩,
        fun a b _ ↦ Subsingleton.elim a b⟩
      left_inv := fun f ↦ by ext x; exact congrArg f (Subsingleton.elim 0 x)
      right_inv := fun _ ↦ rfl }
  have hlab : G.labelledCopyCount (⊤ : SimpleGraph (Fin 1)) = Fintype.card V := by
    rw [labelledCopyCount, Fintype.card_eq_nat_card, Nat.card_congr e, Nat.card_eq_fintype_card]
  have horb := labelledCopyCount_eq_card_iso_mul_copyCount G (⊤ : SimpleGraph (Fin 1))
  rw [hlab, haut, one_mul] at horb; exact horb.symm

end Helpers

/-- If `F` has no isolated vertices and `H` is `F`-free, then adding isolated vertices
`⊥ : SimpleGraph α` to `H` preserves `F`-freeness. -/
theorem free_sum_bot_of_no_isolated {U W α : Type*} {F : SimpleGraph U} {H : SimpleGraph W}
    (hnoiso : ∀ u : U, ∃ v : U, F.Adj u v) (hfree : F.Free H) :
    F.Free (H ⊕g (⊥ : SimpleGraph α)) := by
  rintro ⟨f⟩
  have hleft : ∀ u : U, (f u).isLeft = true := fun u ↦ by
    obtain ⟨v, huv⟩ := hnoiso u
    have hadj := f.toHom.map_adj huv
    cases hfu : f u with
    | inl _ => rfl
    | inr _ => cases hfv : f v <;> simp [hfu, hfv] at hadj
  refine hfree ⟨⟨⟨fun u ↦ (f u).getLeft (hleft u), fun {a b} hab ↦ ?_⟩, fun a b hEq ↦ ?_⟩⟩
  · have hadj : (H ⊕g (⊥ : SimpleGraph α)).Adj (Sum.inl ((f a).getLeft (hleft a)))
        (Sum.inl ((f b).getLeft (hleft b))) := by
      rw [Sum.inl_getLeft, Sum.inl_getLeft]; exact f.toHom.map_adj hab
    exact sum_adj_inl.mp hadj
  · exact f.injective (show f a = f b by
      rw [← Sum.inl_getLeft (f a) (hleft a), ← Sum.inl_getLeft (f b) (hleft b)]
      exact congrArg Sum.inl hEq)

/-! ### 2. Literal Counterexample to `Theorem \ref{gpl}` (`K_{4, 1, 1, 1}`) -/

section GplCounterexample

private abbrev k4111LitSizes : Fin 4 → ℕ := ![4, 1, 1, 1]
private abbrev k4111LitVert := Σ i : Fin 4, Fin (k4111LitSizes i)
private abbrev k4111LitGraph : SimpleGraph k4111LitVert :=
  completeMultipartiteGraph (fun i : Fin 4 ↦ Fin (k4111LitSizes i))

private def k4111Clique (a : Fin 4) : Finset k4111LitVert :=
  {⟨0, a⟩, ⟨1, (0 : Fin 1)⟩, ⟨2, (0 : Fin 1)⟩, ⟨3, (0 : Fin 1)⟩}

private lemma k4111Clique_spec (a : Fin 4) :
    (k4111Clique a).card = 4 ∧
      ∀ x ∈ k4111Clique a, ∀ y ∈ k4111Clique a, x ≠ y → k4111LitGraph.Adj x y := by
  fin_cases a <;> decide

private lemma k4111Clique_inter_card {a b : Fin 4} (hab : a ≠ b) :
    (k4111Clique a ∩ k4111Clique b).card = 3 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private def k4111Idx (u : k4111LitVert) : Fin 4 :=
  if h : u.1 = 0 then Fin.cast (by rw [h]; rfl) u.2 else 0

private lemma mem_k4111Clique_k4111Idx (u : k4111LitVert) : u ∈ k4111Clique (k4111Idx u) := by
  rcases u with ⟨i, x⟩
  fin_cases i <;> fin_cases x <;> decide

private def k4111Part : Fin 4 ⊕ Fin 3 → Fin 4
  | .inl _ => 0
  | .inr r => ⟨r.1 + 1, by omega⟩

private abbrev k4111Graph : SimpleGraph (Fin 4 ⊕ Fin 3) :=
  SimpleGraph.comap k4111Part ⊤

private lemma fin_heq_of_val_eq' {m n : ℕ} (h : m = n) (x : Fin m) (y : Fin n)
    (hv : x.val = y.val) : x ≍ y := by
  subst h; exact heq_of_eq (Fin.ext hv)

private def k4111Iso : k4111LitGraph ≃g k4111Graph :=
  let toF : k4111LitVert → Fin 4 ⊕ Fin 3
    | ⟨⟨0, _⟩, a⟩ => .inl (Fin.cast (show k4111LitSizes 0 = 4 by decide) a)
    | ⟨⟨r + 1, hr⟩, _⟩ => .inr ⟨r, by omega⟩
  let invF : Fin 4 ⊕ Fin 3 → k4111LitVert
    | .inl a => ⟨0, Fin.cast (show 4 = k4111LitSizes 0 by decide) a⟩
    | .inr r => ⟨⟨r.1 + 1, by omega⟩, ⟨0, by fin_cases r <;> decide⟩⟩
  have hpart (v : k4111LitVert) : k4111Part (toF v) = v.1 := by
    rcases v with ⟨⟨_ | _, _⟩, _⟩ <;> rfl
  { toFun := toF
    invFun := invF
    left_inv := fun ⟨⟨i, hi⟩, x⟩ ↦ by
      rcases i with _ | _ | _ | _ | i
      · exact Sigma.ext rfl (fin_heq_of_val_eq' rfl _ _ rfl)
      all_goals first
        | omega
        | exact Sigma.ext rfl (fin_heq_of_val_eq' rfl _ _
            (by dsimp [toF, invF]; have hx := x.2; simp [k4111LitSizes] at hx; omega))
    right_inv := fun x ↦ by
      rcases x with a | ⟨_ | _ | _ | _, hr⟩
      exacts [congrArg Sum.inl (Fin.ext rfl), rfl, rfl, rfl, by omega]
    map_rel_iff' := fun {u v} ↦ by
      change k4111Part (toF u) ≠ k4111Part (toF v) ↔ u.1 ≠ v.1
      rw [hpart, hpart] }

private lemma labelledCopyCount_k4111_le {m : Fin 4 → ℕ} {B : ℕ} (hB : ∀ i, m i ≤ B) :
    (completeMultipartiteGraph (fun i : Fin 4 ↦ Fin (m i))).labelledCopyCount k4111Graph ≤
      24 * B ^ 7 := by
  classical
  let PG := completeMultipartiteGraph (fun i : Fin 4 ↦ Fin (m i))
  have hpigeon : ∀ {p q r x y : Fin 4}, p ≠ q → p ≠ r → q ≠ r →
      x ≠ p → x ≠ q → x ≠ r → y ≠ p → y ≠ q → y ≠ r → x = y := by
    intro p q r x y hpq hpr hqr hxp hxq hxr hyp hyq hyr
    by_contra hxy
    have hcard : ({p, q, r, x, y} : Finset (Fin 4)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpr, hxp.symm, hyp.symm]),
        Finset.card_insert_of_notMem (by simp [hqr, hxq.symm, hyq.symm]),
        Finset.card_insert_of_notMem (by simp [hxr.symm, hyr.symm]), Finset.card_pair hxy]
    have hle := (Finset.card_le_univ ({p, q, r, x, y} : Finset (Fin 4))).trans_eq
      (Fintype.card_fin 4)
    omega
  let toData (φ : Copy k4111Graph PG) :
      (Fin 4 → Fin B) × (Fin 3 → Fin B) × (Σ i₀ : Fin 4, Fin 3 ↪ {j : Fin 4 // j ≠ i₀}) :=
    (fun a ↦ ⟨(φ (.inl a)).2.1, lt_of_lt_of_le (φ (.inl a)).2.2 (hB _)⟩,
     fun r ↦ ⟨(φ (.inr r)).2.1, lt_of_lt_of_le (φ (.inr r)).2.2 (hB _)⟩,
     ⟨(φ (.inl 0)).1,
      ⟨fun r ↦ ⟨(φ (.inr r)).1, fun hEq ↦
          (φ.toHom.map_adj (Fin.ne_of_val_ne (by simp [k4111Part]) :
            k4111Graph.Adj (.inl 0) (.inr r))) hEq.symm⟩,
       fun r₁ r₂ hEq ↦ by
         by_contra hne
         exact (φ.toHom.map_adj (Fin.ne_of_val_ne (by
           simp only [k4111Part, ne_eq, Nat.add_right_cancel_iff]
           exact Fin.val_ne_of_ne hne) :
             k4111Graph.Adj (.inr r₁) (.inr r₂))) (congrArg Subtype.val hEq)⟩⟩)
  have htoData_inj : Function.Injective toData := fun φ₁ φ₂ hEq ↦ by
    have hval0 (a : Fin 4) : (φ₁ (.inl a)).2.1 = (φ₂ (.inl a)).2.1 :=
      congrArg Fin.val (congrFun (congrArg Prod.fst hEq) a)
    have hvals (r : Fin 3) : (φ₁ (.inr r)).2.1 = (φ₂ (.inr r)).2.1 :=
      congrArg Fin.val (congrFun (congrArg (fun x ↦ x.2.1) hEq) r)
    have hSig : (toData φ₁).2.2 = (toData φ₂).2.2 := congrArg (fun x ↦ x.2.2) hEq
    let getI₀ (p : Σ i₀ : Fin 4, Fin 3 ↪ {j : Fin 4 // j ≠ i₀}) : Fin 4 := p.1
    have hi0 : (φ₁ (.inl 0)).1 = (φ₂ (.inl 0)).1 := congrArg getI₀ hSig
    let getFst (p : Σ i₀ : Fin 4, Fin 3 ↪ {j : Fin 4 // j ≠ i₀}) (r : Fin 3) : Fin 4 := (p.2 r).1
    have hfsig (r : Fin 3) : (φ₁ (.inr r)).1 = (φ₂ (.inr r)).1 :=
      congrFun (congrArg getFst hSig) r
    have ha_eq (φ : Copy k4111Graph PG) (a : Fin 4) : (φ (.inl a)).1 = (φ (.inl 0)).1 := by
      have h01 : (φ (.inr 0)).1 ≠ (φ (.inr 1)).1 :=
        φ.toHom.map_adj (by decide : k4111Graph.Adj (.inr 0) (.inr 1))
      have h02 : (φ (.inr 0)).1 ≠ (φ (.inr 2)).1 :=
        φ.toHom.map_adj (by decide : k4111Graph.Adj (.inr 0) (.inr 2))
      have h12 : (φ (.inr 1)).1 ≠ (φ (.inr 2)).1 :=
        φ.toHom.map_adj (by decide : k4111Graph.Adj (.inr 1) (.inr 2))
      have hne (x : Fin 4) : (φ (.inl x)).1 ≠ (φ (.inr 0)).1 ∧
          (φ (.inl x)).1 ≠ (φ (.inr 1)).1 ∧ (φ (.inl x)).1 ≠ (φ (.inr 2)).1 :=
        ⟨φ.toHom.map_adj (Fin.ne_of_val_ne (by simp [k4111Part]) :
            k4111Graph.Adj (.inl x) (.inr 0)),
         φ.toHom.map_adj (Fin.ne_of_val_ne (by simp [k4111Part]) :
            k4111Graph.Adj (.inl x) (.inr 1)),
         φ.toHom.map_adj (Fin.ne_of_val_ne (by simp [k4111Part]) :
            k4111Graph.Adj (.inl x) (.inr 2))⟩
      exact hpigeon h01 h02 h12 (hne a).1 (hne a).2.1 (hne a).2.2
        (hne 0).1 (hne 0).2.1 (hne 0).2.2
    refine Copy.ext fun w ↦ ?_
    rcases w with a | r
    · have h1 : (φ₁ (.inl a)).1 = (φ₂ (.inl a)).1 :=
        (ha_eq φ₁ a).trans (hi0.trans (ha_eq φ₂ a).symm)
      exact Sigma.ext h1 (fin_heq_of_val_eq' (congrArg m h1) _ _ (hval0 a))
    · exact Sigma.ext (hfsig r) (fin_heq_of_val_eq' (congrArg m (hfsig r)) _ _ (hvals r))
  have hcard_ne (i₀ : Fin 4) : Fintype.card {j : Fin 4 // j ≠ i₀} = 3 := by
    fin_cases i₀ <;> decide
  have hcard : Nat.card (Copy k4111Graph PG) ≤
      Fintype.card ((Fin 4 → Fin B) × (Fin 3 → Fin B) ×
        (Σ i₀ : Fin 4, Fin 3 ↪ {j : Fin 4 // j ≠ i₀})) :=
    (Nat.card_le_card_of_injective toData htoData_inj).trans_eq Nat.card_eq_fintype_card
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_sigma] at hcard
  simp only [Fintype.card_embedding_eq, Fintype.card_fin, hcard_ne,
    show Nat.descFactorial 3 3 = 6 by decide, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    at hcard
  rw [labelledCopyCount, Fintype.card_eq_nat_card]
  exact hcard.trans_eq (by ring)

private lemma labelledCopyCount_k4111_ge {p0 p1 p3 : ℕ} (hp13 : p1 ≤ p3) :
    6 * p0.descFactorial 4 * p1 ^ 3 ≤
      (completeMultipartiteGraph
        (fun i : Fin 4 ↦ Fin ((![p0, p1, p1, p3] : Fin 4 → ℕ) i))).labelledCopyCount
          k4111Graph := by
  classical
  let p : Fin 4 → ℕ := ![p0, p1, p1, p3]
  let PG := completeMultipartiteGraph (fun i : Fin 4 ↦ Fin (p i))
  have hle_p (r : Fin 3) : p1 ≤ p ⟨r.1 + 1, by omega⟩ := by fin_cases r <;> simp [p, hp13]
  let g (f : Fin 4 ↪ Fin p0) (σ : Equiv.Perm (Fin 3)) (y : Fin 3 → Fin p1) :
      Fin 4 ⊕ Fin 3 → Σ i : Fin 4, Fin (p i)
    | .inl a => ⟨0, f a⟩
    | .inr r => ⟨⟨(σ r).1 + 1, by omega⟩, ⟨(y r).1, lt_of_lt_of_le (y r).2 (hle_p (σ r))⟩⟩
  let fromData : (Fin 4 ↪ Fin p0) × Equiv.Perm (Fin 3) × (Fin 3 → Fin p1) →
      Copy k4111Graph PG := fun ⟨f, σ, y⟩ ↦
    ⟨{ toFun := g f σ y
       map_rel' := fun {a b} hab ↦ by
         change (g f σ y a).1 ≠ (g f σ y b).1
         rcases a with a | r <;> rcases b with b | s
         · exact absurd hab (by simp [k4111Part])
         · exact Fin.ne_of_val_ne (by simp [g])
         · exact Fin.ne_of_val_ne (by simp [g])
         · have hrs : r ≠ s := fun h ↦ hab (by subst h; rfl)
           exact Fin.ne_of_val_ne (by
             simp only [g, ne_eq, Nat.add_right_cancel_iff]
             exact Fin.val_ne_of_ne (σ.injective.ne hrs)) },
     fun a b hEq ↦ by
       rcases a with a | r <;> rcases b with b | s
       · exact congrArg Sum.inl (f.injective (eq_of_heq (Sigma.ext_iff.mp hEq).2))
       · exact absurd (congrArg Fin.val (congrArg Sigma.fst hEq)) (by simp [g])
       · exact absurd (congrArg Fin.val (congrArg Sigma.fst hEq)) (by simp [g])
       · have h1 : (σ r).1 + 1 = (σ s).1 + 1 := congrArg Fin.val (congrArg Sigma.fst hEq)
         exact congrArg Sum.inr (σ.injective (Fin.ext (by omega)))⟩
  have hinj : Function.Injective fromData := by
    rintro ⟨f₁, σ₁, y₁⟩ ⟨f₂, σ₂, y₂⟩ hEq
    have hfun (z : Fin 4 ⊕ Fin 3) := congrArg (fun φ : Copy k4111Graph PG ↦ φ z) hEq
    have hf : f₁ = f₂ := Function.Embedding.ext fun a ↦
      eq_of_heq (Sigma.ext_iff.mp (hfun (.inl a))).2
    have hσ : σ₁ = σ₂ := Equiv.ext fun r ↦ by
      have hz := congrArg Fin.val (congrArg Sigma.fst (hfun (.inr r)))
      change (g f₁ σ₁ y₁ (.inr r)).1.1 = (g f₂ σ₂ y₂ (.inr r)).1.1 at hz
      dsimp only [g] at hz; exact Fin.ext (by omega)
    have hy : y₁ = y₂ := funext fun r ↦ by
      have hz := congrArg (fun t : Σ i, Fin (p i) ↦ t.2.1) (hfun (.inr r))
      change (g f₁ σ₁ y₁ (.inr r)).2.1 = (g f₂ σ₂ y₂ (.inr r)).2.1 at hz
      dsimp only [g] at hz; exact Fin.ext hz
    simp [hf, hσ, hy]
  have hcard : Fintype.card ((Fin 4 ↪ Fin p0) × Equiv.Perm (Fin 3) × (Fin 3 → Fin p1)) ≤
      Nat.card (Copy k4111Graph PG) :=
    Nat.card_eq_fintype_card.symm.trans_le (Nat.card_le_card_of_injective fromData hinj)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    show Nat.factorial 3 = 6 by decide] at hcard
  rw [labelledCopyCount, Fintype.card_eq_nat_card]
  calc 6 * p0.descFactorial 4 * p1 ^ 3 = p0.descFactorial 4 * (6 * p1 ^ 3) := by ring
    _ ≤ Nat.card (Copy k4111Graph PG) := hcard

/-- Counterexample to the literal statement of `Theorem \ref{gpl}` (`main.tex:173-178`):
`K_{4, 1, 1, 1}` is `4`-partite on `7 > 4` vertices, contains `⌊7 / 4⌋ = 1` copy of `K_4`,
satisfies the `K_4`-chain condition between all pairs of vertices, yet is not `5`-Turán-good
(`G_n = K(n/2, p, p, q)` with `p ≈ q ≈ n/6` beats `T_4(n)` for `n ≥ 10000`). -/
theorem gpl_literal_counterexample :
    let H : SimpleGraph (Σ i : Fin 4, Fin ((![4, 1, 1, 1] : Fin 4 → ℕ) i)) :=
      completeMultipartiteGraph (fun i : Fin 4 ↦ Fin ((![4, 1, 1, 1] : Fin 4 → ℕ) i))
    H.Colorable 4 ∧
    4 < Fintype.card (Σ i : Fin 4, Fin ((![4, 1, 1, 1] : Fin 4 → ℕ) i)) ∧
    (∃ e : Fin (7 / 4) × Fin 4 ↪
        (Σ i : Fin 4, Fin ((![4, 1, 1, 1] : Fin 4 → ℕ) i)),
      ∀ r i j, i ≠ j → H.Adj (e (r, i)) (e (r, j))) ∧
    (∀ u v : Σ i : Fin 4, Fin ((![4, 1, 1, 1] : Fin 4 → ℕ) i),
      ∃ (As : List (Finset (Σ i : Fin 4, Fin ((![4, 1, 1, 1] : Fin 4 → ℕ) i))))
        (hne : As ≠ []),
        (∀ A ∈ As, A.card = 4 ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → H.Adj x y) ∧
        u ∈ As.head hne ∧ v ∈ As.getLast hne ∧
        ∀ (i : ℕ) (hi : i + 1 < As.length), (As[i] ∩ As[i + 1]).card = 3) ∧
    ¬ IsKTuranGood H 5 := by
  intro H
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using completeMultipartiteGraph.colorable (fun i : Fin 4 ↦ Fin (k4111LitSizes i))
  · rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]; decide
  · refine ⟨⟨fun ⟨_, i⟩ ↦ ⟨i, ⟨0, by fin_cases i <;> decide⟩⟩, fun ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ hEq ↦ ?_⟩,
      fun _ _ _ hij ↦ hij⟩
    exact Prod.ext (Fin.ext (by have h1 := r₁.isLt; have h2 := r₂.isLt; omega))
      (congrArg Sigma.fst hEq)
  · intro u v
    let a := k4111Idx u; let b := k4111Idx v
    by_cases hab : a = b
    · refine ⟨[k4111Clique a], List.cons_ne_nil _ _, ?_, mem_k4111Clique_k4111Idx u, ?_,
        fun i hi ↦ by simp at hi⟩
      · intro A hA; simp only [List.mem_singleton] at hA; subst hA; exact k4111Clique_spec a
      · rw [List.getLast_singleton, hab]; exact mem_k4111Clique_k4111Idx v
    · refine ⟨[k4111Clique a, k4111Clique b], List.cons_ne_nil _ _, ?_,
        mem_k4111Clique_k4111Idx u, mem_k4111Clique_k4111Idx v, fun i hi ↦ ?_⟩
      · intro A hA; simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl <;> exact k4111Clique_spec _
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact k4111Clique_inter_card hab
  · intro hgood
    rw [isKTuranGood_congr k4111Iso 5] at hgood
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((isKTuranGood_iff_of_two_le k4111Graph (by omega)).mp hgood).2
    let n : ℕ := max N₀ 10000
    have hnN₀ : N₀ ≤ n := le_max_left _ _
    have hn10000 : 10000 ≤ n := le_max_right _ _
    let p0 : ℕ := n / 2; let p1 : ℕ := (n - n / 2) / 3
    let p3 : ℕ := n - n / 2 - 2 * ((n - n / 2) / 3)
    let G := completeMultipartiteGraph (fun i : Fin 4 ↦ Fin ((![p0, p1, p1, p3] : Fin 4 → ℕ) i))
    have hcardG : Fintype.card (Σ i : Fin 4, Fin ((![p0, p1, p1, p3] : Fin 4 → ℕ) i)) = n := by
      rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin, Fin.sum_univ_four]
      dsimp only [p0, p1, p3]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; omega
    have hG_free : (⊤ : SimpleGraph (Fin 5)).Free G :=
      cliqueFree_card_iff_free_top.mp (cliqueFree_completeMultipartiteGraph _ (by simp))
    have hG_le := copyCount_le_generalizedExtremalNumber hcardG hG_free (H := k4111Graph)
    let B : ℕ := n / 4 + 1
    have hbal_le : ∀ i : Fin 4, balancedPartSizes n 4 i ≤ B := fun i ↦ by
      rw [balancedPartSizes_def]; split_ifs <;> omega
    have hT_ub : (turanGraph n 4).labelledCopyCount k4111Graph ≤ 24 * B ^ 7 := by
      rw [← labelledCopyCount_iso_congr (completeMultipartiteBalancedIsoTuranGraph n 4 (by omega))
        .refl]
      exact labelledCopyCount_k4111_le hbal_le
    have hp13 : p1 ≤ p3 := by dsimp [p1, p3]; omega
    have hG_lb : 6 * (p0 - 3) ^ 4 * p1 ^ 3 ≤ G.labelledCopyCount k4111Graph := by
      have hp0_ge : 4 ≤ p0 := by dsimp [p0]; omega
      have hdesc : (p0 - 3) ^ 4 ≤ p0.descFactorial 4 := by
        rw [show p0.descFactorial 4 = p0 * (p0 - 1) * (p0 - 2) * (p0 - 3) by
          simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring]
        calc (p0 - 3) ^ 4 = (p0 - 3) * (p0 - 3) * (p0 - 3) * (p0 - 3) := by ring
          _ ≤ p0 * (p0 - 1) * (p0 - 2) * (p0 - 3) := by gcongr <;> omega
      exact (by gcongr : 6 * (p0 - 3) ^ 4 * p1 ^ 3 ≤ 6 * p0.descFactorial 4 * p1 ^ 3).trans
        (labelledCopyCount_k4111_ge hp13)
    let t : ℕ := n / 12
    have hpow_lt : 24 * B ^ 7 < 6 * (p0 - 3) ^ 4 * p1 ^ 3 := by
      have hB_sc : 100 * B ≤ 301 * t := by dsimp [B, t]; omega
      have hp0_sc : 59 * t ≤ 10 * (p0 - 3) := by dsimp [p0, t]; omega
      have hp1_sc : 2 * t ≤ p1 := by dsimp [p1, t]; omega
      have hLHS : 100 ^ 7 * 10 ^ 4 * (24 * B ^ 7) ≤ (24 * 10 ^ 4 * 301 ^ 7) * t ^ 7 := by
        calc _ = 24 * 10 ^ 4 * (100 * B) ^ 7 := by ring
          _ ≤ 24 * 10 ^ 4 * (301 * t) ^ 7 := by gcongr
          _ = _ := by ring
      have hRHS : (6 * 100 ^ 7 * 59 ^ 4 * 2 ^ 3) * t ^ 7 ≤
          100 ^ 7 * 10 ^ 4 * (6 * (p0 - 3) ^ 4 * p1 ^ 3) := by
        calc _ = 6 * 100 ^ 7 * (59 * t) ^ 4 * (2 * t) ^ 3 := by ring
          _ ≤ 6 * 100 ^ 7 * (10 * (p0 - 3)) ^ 4 * p1 ^ 3 := by gcongr
          _ = _ := by ring
      have hconst : 24 * 10 ^ 4 * 301 ^ 7 < 6 * 100 ^ 7 * 59 ^ 4 * 2 ^ 3 := by norm_num
      exact Nat.lt_of_mul_lt_mul_left (hLHS.trans_lt
        ((Nat.mul_lt_mul_of_pos_right hconst (Nat.pow_pos (by dsimp [t]; omega))).trans_le hRHS))
    have hlab_lt :
        (turanGraph n 4).labelledCopyCount k4111Graph < G.labelledCopyCount k4111Graph := by
      omega
    have hcop_lt := Nat.lt_of_mul_lt_mul_left (by
      simpa only [labelledCopyCount_eq_card_iso_mul_copyCount] using hlab_lt)
    have hEq := hN₀ n hnN₀; rw [show (5 - 1 : ℕ) = 4 from rfl] at hEq; omega

end GplCounterexample

/-! ### 3. Literal Counterexamples to `Theorem \ref{critver}` -/

section CritverCounterexamples

/-- Counterexample showing `H ≠ ⊥` is necessary in `Theorem \ref{critver}` (`main.tex:237-239`):
`F = K_3 ⊕g K_3` has no color-critical vertex, yet `H = K_1` is `F`-Turán-good. -/
theorem critver_literal_counterexample_edgeless :
    let F : SimpleGraph (Fin 3 ⊕ Fin 3) :=
      (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))
    let H : SimpleGraph (Fin 1) := ⊤
    IsFTuranGood H F ∧ ¬ HasColorCriticalVertex F := by
  intro F H
  have hχ : F.chromaticNumber = (2 + 1 : ℕ) := by simp [F]
  have hH_col : H.Colorable 2 := (colorable_of_fintype H).mono (by decide : 1 ≤ 2)
  have hfree : F.Free H := free_of_chromaticNumber_eq_of_colorable hχ hH_col
  have hT_free (n : ℕ) : F.Free (turanGraph n 2) :=
    free_of_chromaticNumber_eq_of_colorable hχ (Colorable.turanGraph n 2)
  refine ⟨(isFTuranGood_iff_of_chromaticNumber_eq hχ).mpr ⟨hfree, Eventually.of_forall fun n ↦ ?_⟩,
    not_hasColorCriticalVertex_sum_top_fin_three⟩
  refine le_antisymm ?_
    (copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) (hT_free n))
  rw [generalizedExtremalNumber_le_iff]
  intro G _; rw [copyCount_top_fin_one, copyCount_top_fin_one]

/-- Counterexample showing `F` having no isolated vertices is necessary in `Theorem \ref{critver}`
(`main.tex:451-463`): `F = K_3 ⊕g K_3 ⊕g K_1` has no color-critical vertex, yet `H = K_3 ⊕g K_3`
satisfies `H ≠ ⊥` and `IsFTuranGood H F`. -/
theorem critver_literal_counterexample_isolated_vertex :
    let F := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))
    let H := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))
    H ≠ ⊥ ∧ IsFTuranGood H F ∧ ¬ HasColorCriticalVertex F := by
  intro F H
  have hH_ne : H ≠ ⊥ := fun h ↦ by
    have hadj : H.Adj (.inl 0) (.inl 1) := by simp [H]
    rwa [h] at hadj
  have hχ : F.chromaticNumber = (2 + 1 : ℕ) := by
    rw [show F = H ⊕g (⊤ : SimpleGraph (Fin 1)) from rfl, chromaticNumber_sum]; simp [H]
  have hfree : F.Free H := fun ⟨f⟩ ↦ by
    have hle := Fintype.card_le_of_injective f f.injective; simp at hle
  have hnot_crit : ¬ HasColorCriticalVertex F := by
    rw [hasColorCriticalVertex_iff]; rintro ⟨v, hv⟩; rw [hχ] at hv; refine hv.not_ge ?_
    rcases v with (a | b) | c
    · simpa using chromaticNumber_mono_of_hom (⟨fun i ↦ ⟨.inl (.inr i), by simp⟩,
        fun {i j} hij ↦ by simp [F, hij]⟩ : (⊤ : SimpleGraph (Fin 3)) →g F.induce _)
    all_goals simpa using chromaticNumber_mono_of_hom (⟨fun i ↦ ⟨.inl (.inl i), by simp⟩,
      fun {i j} hij ↦ by simp [F, hij]⟩ : (⊤ : SimpleGraph (Fin 3)) →g F.induce _)
  refine ⟨hH_ne, (isFTuranGood_iff_of_chromaticNumber_eq hχ).mpr ⟨hfree, ?_⟩, hnot_crit⟩
  refine eventually_atTop.mpr ⟨7, fun n hn ↦ ?_⟩
  have hT_zero : (turanGraph n 2).copyCount H = 0 := by
    rw [copyCount_eq_zero]; rintro ⟨f⟩
    have hle :=
      ((Colorable.turanGraph n 2).of_hom (f.toHom.comp Embedding.sumInl.toHom)).chromaticNumber_le
    rw [chromaticNumber_top, Fintype.card_fin] at hle; exact absurd hle (by decide)
  have hex_zero : generalizedExtremalNumber n H F = 0 := by
    rw [← Nat.le_zero, generalizedExtremalNumber_le_iff]; intro G hG_free
    rw [Nat.le_zero, copyCount_eq_zero]; rintro ⟨f⟩
    have hnot_surj : ¬ Function.Surjective f := fun hsurj ↦ by
      have hle := Fintype.card_le_of_surjective f hsurj; simp at hle; omega
    simp only [Function.Surjective, not_forall, not_exists] at hnot_surj
    obtain ⟨v₀, hv₀⟩ := hnot_surj
    refine hG_free ⟨⟨⟨Sum.elim f (fun _ ↦ v₀), ?_⟩, ?_⟩⟩
    · rintro (a | a) (b | b) hab
      exacts [f.toHom.map_adj hab, False.elim (not_adj_sum_inl_inr _ _ hab),
        False.elim (not_adj_sum_inl_inr _ _ hab.symm), False.elim (hab (Subsingleton.elim a b))]
    · rintro (a | a) (b | b) hEq
      exacts [congrArg Sum.inl (f.injective hEq), absurd hEq (hv₀ a),
        absurd hEq.symm (hv₀ b), congrArg Sum.inr (Subsingleton.elim a b)]
  rw [hT_zero, hex_zero]

/-- Counterexample showing `2 ≤ χ(F)` is necessary in `Theorem \ref{critver}`: `F = K_1` has a
color-critical vertex, yet no finite graph `H` is `K_1`-Turán-good. -/
theorem critver_literal_counterexample_k1 :
    let F : SimpleGraph (Fin 1) := ⊤
    HasColorCriticalVertex F ∧
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W), ¬ IsFTuranGood H F := by
  refine ⟨hasColorCriticalVertex_top le_rfl, fun W _ H hgood ↦ ?_⟩
  rcases hgood.isTuranGood with ⟨r, hr, hev⟩
  rw [chromaticNumber_top, Fintype.card_fin] at hr
  have hr0 : r = 0 := Nat.succ.inj (Nat.cast_injective hr).symm; subst hr0
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let n : ℕ := max N₀ 1
  have hex : generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin 1)) = 0 := by
    rw [← Nat.le_zero, generalizedExtremalNumber_le_iff]; intro G hG
    exact False.elim (hG ⟨⟨⟨fun _ ↦ ⟨0, by omega⟩,
      fun {a b} hab ↦ absurd (Subsingleton.elim a b) hab⟩, fun a b _ ↦ Subsingleton.elim a b⟩⟩)
  have hW_emp : IsEmpty W := ⟨fun w ↦ hgood.free ⟨⟨⟨fun _ ↦ w,
    fun {a b} hab ↦ absurd (Subsingleton.elim a b) hab⟩, fun a b _ ↦ Subsingleton.elim a b⟩⟩⟩
  have hcop : 1 ≤ (turanGraph n 0).copyCount H := by rw [copyCount_of_isEmpty]
  have h := hN₀ n (le_max_left _ _); omega

/-- Counterexample showing `3 ≤ χ(F)` (`2 ≤ k`) is strictly necessary in `Theorem \ref{critver}`
even when `H ≠ ⊥` and `F` has no isolated vertices: `F = pathGraph 3` has `χ(F) = 2`, a
color-critical vertex, and no isolated vertices, yet no `H ≠ ⊥` is `F`-Turán-good. -/
theorem critver_chi_two_counterexample :
    let F : SimpleGraph (Fin 3) := pathGraph 3
    F.chromaticNumber = 2 ∧
      HasColorCriticalVertex F ∧
      (∀ u : Fin 3, ∃ v : Fin 3, F.Adj u v) ∧
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W), H ≠ ⊥ → ¬ IsFTuranGood H F := by
  intro F
  have hχ : F.chromaticNumber = (1 + 1 : ℕ) := chromaticNumber_pathGraph 3 (by omega)
  have hcrit : HasColorCriticalVertex F := by
    refine (hasColorCriticalVertex_iff_exists_colorable hχ).mpr ⟨1, ?_⟩
    refine ⟨Coloring.mk (fun _ ↦ 0) fun {u v} huv ↦ ?_⟩
    have huv' : (pathGraph 3).Adj u.1 v.1 := huv
    have hu1 : u.1 ≠ 1 := u.2; have hv1 : v.1 ≠ 1 := v.2
    rcases u with ⟨u, _⟩; rcases v with ⟨v, _⟩
    fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]
  have hnoIso : ∀ u : Fin 3, ∃ v : Fin 3, F.Adj u v := fun u ↦ by
    fin_cases u <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨1, by decide⟩]
  refine ⟨by simpa using hχ, hcrit, hnoIso, fun W _ H hH_ne hgood ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((isFTuranGood_iff_of_chromaticNumber_eq hχ).mp hgood).2
  let n : ℕ := max N₀ (Fintype.card W)
  have hT_zero : (turanGraph n 1).copyCount H = 0 := by
    rw [turanGraph_one, copyCount_eq_zero]; rintro ⟨f⟩
    exact hH_ne (eq_bot_iff_forall_not_adj.mpr fun _ _ huv ↦ f.toHom.map_adj huv)
  let G : SimpleGraph (W ⊕ Fin (n - Fintype.card W)) := H ⊕g (⊥ : SimpleGraph _)
  have hcardG : Fintype.card (W ⊕ Fin (n - Fintype.card W)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin]; exact Nat.add_sub_cancel' (le_max_right _ _)
  have hG_free : F.Free G := free_sum_bot_of_no_isolated hnoIso hgood.free
  have hG_pos : 1 ≤ G.copyCount H := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, copyCount_eq_zero]
    exact fun h ↦ h ⟨Embedding.sumInl.toCopy⟩
  have hle := copyCount_le_generalizedExtremalNumber hcardG hG_free (H := H)
  rw [hN₀ n (le_max_left _ _), hT_zero] at hle; omega

end CritverCounterexamples

/-! ### 4. Forward Direction of `Theorem \ref{critver}` (`T'_k(n)` Construction) -/

section CritverForward

/-- Forward direction of `Theorem \ref{critver}` (`main.tex:455-461`): if `F` has chromatic number
`k + 1` (`k ≥ 2`) and no color-critical vertex, then no `k`-colorable graph `H` with at least one
edge is `F`-Turán-good (witnessed by connecting `v₀ = ⟨n - 1, _⟩` to all other vertices of
`turanGraph n k`). -/
theorem not_isFTuranGood_of_not_hasColorCriticalVertex
    {U W : Type*} [Finite W] {F : SimpleGraph U} {H : SimpleGraph W}
    {k : ℕ} (hk : 2 ≤ k) (hχ : F.chromaticNumber = (k + 1 : ℕ))
    (hnot : ¬ HasColorCriticalVertex F) (hH_edge : H ≠ ⊥) (hH_col : H.Colorable k) :
    ¬ IsFTuranGood H F := by
  have := Fintype.ofFinite W
  classical
  intro hgood
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((isFTuranGood_iff_of_chromaticNumber_eq hχ).mp hgood).2
  let n : ℕ := max N₀ (k * (Fintype.card W + 2))
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (le_max_right _ _)
  let v₀ : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
  let T : SimpleGraph (Fin n) := turanGraph n k
  let T' : SimpleGraph (Fin n) :=
    { Adj := fun x y ↦ T.Adj x y ∨ (x = v₀ ∧ y ≠ v₀) ∨ (y = v₀ ∧ x ≠ v₀)
      symm := ⟨fun _ _ h ↦ h.elim (Or.inl ∘ SimpleGraph.adj_symm T)
        (·.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))⟩
      loopless := ⟨fun x h ↦ h.elim (T.loopless.irrefl x)
        (·.elim (fun ⟨rfl, hne⟩ ↦ hne rfl) (fun ⟨rfl, hne⟩ ↦ hne rfl))⟩ }
  have hT_le : T ≤ T' := fun _ _ h ↦ Or.inl h
  have : NeZero k := ⟨by omega⟩
  have hT'_compl_col : (T'.induce ({v₀}ᶜ : Set (Fin n))).Colorable k :=
    ⟨(Colorable.turanGraph n k).some.comap ⟨Subtype.val, fun {a b} hab ↦ by
      rcases hab with h | ⟨ha, _⟩ | ⟨hb, _⟩
      exacts [h, absurd ha a.2, absurd hb b.2]⟩⟩
  have hT'_free : F.Free T' := by
    rintro ⟨g⟩
    by_cases hhit : ∃ u₀ : U, g u₀ = v₀
    · obtain ⟨u₀, hu₀⟩ := hhit
      exact hnot ((hasColorCriticalVertex_iff_exists_colorable hχ).mpr ⟨u₀, hT'_compl_col.of_hom
        ⟨fun ⟨x, hx⟩ ↦ ⟨g x, fun hEq ↦ hx (g.injective (hEq.trans hu₀.symm))⟩,
          fun hxy ↦ g.toHom.map_adj hxy⟩⟩)
    · push Not at hhit
      have hle := (hT'_compl_col.of_hom
        ⟨fun x ↦ ⟨g x, hhit x⟩, fun hxy ↦ g.toHom.map_adj hxy⟩).chromaticNumber_le
      rw [hχ, Nat.cast_add_one] at hle; norm_cast at hle; omega
  obtain ⟨u₀, w₀, huw₀⟩ : ∃ u₀ w₀ : W, H.Adj u₀ w₀ := by
    by_contra! hno; exact hH_edge (eq_bot_iff_forall_not_adj.mpr hno)
  obtain ⟨C⟩ := hH_col
  let c_v : Fin k := ⟨v₀.1 % k, Nat.mod_lt _ (by omega)⟩
  let C' : H.Coloring (Fin k) := Coloring.mk (fun w ↦ Equiv.swap (C u₀) c_v (C w))
    fun {_ _} h ↦ (Equiv.swap (C u₀) c_v).injective.ne (C.valid h)
  have hC'u₀ : C' u₀ = c_v := Equiv.swap_apply_left (C u₀) c_v
  let eW := Fintype.equivFin W
  have hbound (x : W) : (eW x).1 * k + (C' x).1 < v₀.1 := by
    have h1 := Nat.mul_le_mul_right k (eW x).isLt
    have hn : k * (Fintype.card W + 2) ≤ n := le_max_right _ _
    rw [Nat.succ_mul] at h1; rw [Nat.mul_add, mul_comm k (Fintype.card W)] at hn
    have h2 : (C' x).1 < k := (C' x).isLt; dsimp only [v₀]; omega
  let f : W → Fin n := fun x ↦
    if x = w₀ then v₀ else ⟨(eW x).1 * k + (C' x).1, lt_trans (hbound x) v₀.isLt⟩
  have hf_eq_v0 {x : W} (hx : x = w₀) : f x = v₀ := by simp [f, hx]
  have hf_ne_v0 {x : W} (hx : x ≠ w₀) : f x ≠ v₀ := fun hEq ↦ by
    simp only [f, hx, ↓reduceIte] at hEq; exact (hbound x).ne (congrArg Fin.val hEq)
  have hf_inj : Function.Injective f := fun x y hEq ↦ by
    by_cases hx : x = w₀ <;> by_cases hy : y = w₀
    · exact hx.trans hy.symm
    · exact absurd (hEq.symm.trans (hf_eq_v0 hx)) (hf_ne_v0 hy)
    · exact absurd (hEq.trans (hf_eq_v0 hy)) (hf_ne_v0 hx)
    · simp only [f, hx, hy, ↓reduceIte, Fin.ext_iff] at hEq
      have hdiv := congrArg (· / k) hEq
      rw [mul_comm (eW x).1 k, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt (C' x).isLt,
        mul_comm (eW y).1 k, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt (C' y).isLt,
        add_zero, add_zero] at hdiv
      exact eW.injective (Fin.ext hdiv)
  let hf_hom : H →g T' := ⟨f, fun {x y} hxy ↦ by
    by_cases hx : x = w₀
    · exact Or.inr (Or.inl ⟨hf_eq_v0 hx, hf_ne_v0 fun h ↦ H.ne_of_adj hxy (hx.trans h.symm)⟩)
    · by_cases hy : y = w₀
      · exact Or.inr (Or.inr ⟨hf_eq_v0 hy, hf_ne_v0 hx⟩)
      · refine Or.inl (turanGraph_adj.mpr ?_); simp only [f, hx, hy, ↓reduceIte]
        rw [Nat.mul_add_mod_of_lt (C' x).isLt, Nat.mul_add_mod_of_lt (C' y).isLt]
        exact Fin.val_ne_of_ne (C'.valid hxy)⟩
  let φ : Copy H T' := ⟨hf_hom, fun a b h ↦ hf_inj h⟩
  have hlt : T.copyCount H < T'.copyCount H :=
    copyCount_lt_of_le_of_notMem hT_le φ.toSubgraph ⟨φ.isoToSubgraph⟩
      ⟨f u₀, f w₀, show ((⊤ : H.Subgraph).map hf_hom).Adj (f u₀) (f w₀) from
          ⟨u₀, w₀, huw₀, rfl, rfl⟩,
        by
          rw [turanGraph_adj, not_not]; simp only [f, H.ne_of_adj huw₀, ↓reduceIte]
          rw [Nat.mul_add_mod_of_lt (C' u₀).isLt, hC'u₀]⟩
  have hle := copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) hT'_free (H := H)
  rw [hN₀ n (le_max_left _ _)] at hle; dsimp only [T] at hlt; omega

end CritverForward

end Papers.arxiv_2012_12646
