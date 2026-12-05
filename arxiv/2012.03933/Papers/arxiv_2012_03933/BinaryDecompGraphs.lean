module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FoldedGraph
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2012_03933.LineSystems
public import Papers.arxiv_2012_03933.ProjectiveLines
public import Papers.arxiv_2012_03933.RootLineSystems
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly

import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced

/-!
# Binary Decomposition Graphs and Vertex Transitivity

Formalizes the Section 3–4 graph families occurring as binary decomposition non-orthogonality
graphs in Benjamin Nasmith's *An Exceptional Combinatorial Sequence and Standard Model
Particles* (`arXiv:2012.03933`):

* `localSubgraph G v` (`G.induce (G.neighborSet v)`) and invariance of vertex transitivity and
  local subgraphs under graph isomorphisms and complementation;
* `rookGraph p q := (⊤ : SimpleGraph (Fin p)) □ (⊤ : SimpleGraph (Fin q))`, vertex
  transitivity, and `localSubgraph (rookGraph p q) v ≃g K_{p-1} ⊔ K_{q-1}`;
* `cocktailPartyGraph m`, vertex transitivity, `localSubgraph (CP m) v ≃g CP (m - 1)`,
  `CP(2) ≃g rookGraph 2 2`, and `CP(3) ≃g triangularGraph 4`;
* `triangularGraph n := SimpleGraph.johnsonGraph (Fin n) 2`, vertex transitivity, and
  `localSubgraph (T n) v ≃g rookGraph 2 (n - 2)`;
* `clebschComplGraph` (`16` even-weight `5`-bitstrings at Hamming distance `2`, isomorphic to
  `(foldedCubeGraph 5)ᶜ`), vertex transitivity, and `localSubgraph clebschComplGraph v ≃g T(5)`;
* `rootSubGraph t ht hv S` and `nonOrthGraph_rootLineImage_iso_rootSubGraph`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open scoped LinearAlgebra.Projectivization
open SimpleGraph

section LocalSubgraphAndTransitivity

/-- The local subgraph `G[N_G(v)]` induced on the neighborhood of a vertex `v`. -/
def localSubgraph {V : Type*} (G : SimpleGraph V) (v : V) :
    SimpleGraph (G.neighborSet v) :=
  G.induce (G.neighborSet v)

theorem localSubgraph_def {V : Type*} (G : SimpleGraph V) (v : V) :
    localSubgraph G v = G.induce (G.neighborSet v) := (rfl)

@[simp] theorem localSubgraph_adj {V : Type*} (G : SimpleGraph V) (v : V)
    (x y : G.neighborSet v) : (localSubgraph G v).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- Graph isomorphisms induce isomorphisms of local subgraphs. -/
def localSubgraph_iso_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : localSubgraph G v ≃g localSubgraph H (e v) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.1, (e.map_rel_iff).mpr x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        have hy : H.Adj (e v) y.1 := y.2
        rw [← e.apply_symm_apply y.1, e.map_rel_iff] at hy; exact hy⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
  map_rel_iff' := fun {a b} ↦ by
    simp only [Equiv.coe_fn_mk, localSubgraph_adj, RelIso.map_rel_iff]

theorem isVertexTransitive_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsVertexTransitive) : H.IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff] at hG ⊢
  intro u v
  obtain ⟨φ, hφ⟩ := hG (e.symm u) (e.symm v)
  exact ⟨(e.symm.trans φ).trans e, by simp [hφ]⟩

theorem isVertexTransitive_compl_iff {V : Type*} (G : SimpleGraph V) :
    Gᶜ.IsVertexTransitive ↔ G.IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff, SimpleGraph.isVertexTransitive_iff]
  let flip {H : SimpleGraph V} (φ : H ≃g H) : Hᶜ ≃g Hᶜ :=
    ⟨φ.toEquiv, fun {a b} ↦ by
      simp [SimpleGraph.compl_adj, φ.injective.eq_iff, φ.map_rel_iff]⟩
  refine ⟨fun h u v ↦ ?_, fun h u v ↦ let ⟨φ, hφ⟩ := h u v; ⟨flip φ, hφ⟩⟩
  obtain ⟨φ, hφ⟩ := h u v
  refine ⟨⟨φ.toEquiv, fun {a b} ↦ ?_⟩, hφ⟩
  by_cases hab : a = b
  · subst hab; simp
  · have h1 := φ.map_rel_iff (a := a) (b := b)
    simp only [SimpleGraph.compl_adj, φ.injective.ne_iff] at h1
    tauto

end LocalSubgraphAndTransitivity

section RookGraph

/-- The `p × q` rook's graph `K_p □ K_q` on `Fin p × Fin q`. -/
def rookGraph (p q : ℕ) : SimpleGraph (Fin p × Fin q) :=
  (⊤ : SimpleGraph (Fin p)) □ (⊤ : SimpleGraph (Fin q))

theorem rookGraph_def (p q : ℕ) :
    rookGraph p q = (⊤ : SimpleGraph (Fin p)) □ (⊤ : SimpleGraph (Fin q)) := (rfl)

@[simp] theorem rookGraph_adj {p q : ℕ} {u v : Fin p × Fin q} :
    (rookGraph p q).Adj u v ↔ (u.1 ≠ v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2) := by
  rw [rookGraph, SimpleGraph.boxProd_adj]
  simp only [SimpleGraph.top_adj]
  tauto

instance instDecidableRelRookGraphAdj (p q : ℕ) : DecidableRel (rookGraph p q).Adj :=
  fun _ _ ↦ decidable_of_iff _ rookGraph_adj.symm

theorem isVertexTransitive_rookGraph (p q : ℕ) : (rookGraph p q).IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff]
  intro u v
  let σ₁ := Equiv.swap u.1 v.1
  let σ₂ := Equiv.swap u.2 v.2
  let σ : Fin p × Fin q ≃ Fin p × Fin q :=
    ⟨fun x ↦ (σ₁ x.1, σ₂ x.2), fun x ↦ (σ₁ x.1, σ₂ x.2),
      fun ⟨a, b⟩ ↦ by simp [σ₁, σ₂], fun ⟨a, b⟩ ↦ by simp [σ₁, σ₂]⟩
  refine ⟨⟨σ, fun {a b} ↦ ?_⟩, ?_⟩
  · simp only [σ, Equiv.coe_fn_mk, rookGraph_adj, ne_eq,
      σ₁.injective.eq_iff, σ₂.injective.eq_iff]
  · simp [σ, σ₁, σ₂]

private def finPredEquiv {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    {j : Fin n // i ≠ j} ≃ Fin (n - 1) where
  toFun j := ⟨if j.1.1 < i.1 then j.1.1 else j.1.1 - 1, by
    have hj := j.1.isLt; have hne : j.1.1 ≠ i.1 := fun h ↦ j.2 (Fin.ext h.symm)
    split_ifs <;> omega⟩
  invFun k := ⟨⟨if k.1 < i.1 then k.1 else k.1 + 1, by
    have hk := k.isLt; have hi := i.isLt; split_ifs <;> omega⟩, by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; split_ifs at hv <;> omega⟩
  left_inv j := Subtype.ext <| Fin.ext <| by
    dsimp; have hne : j.1.1 ≠ i.1 := fun h ↦ j.2 (Fin.ext h.symm)
    split_ifs <;> omega
  right_inv k := Fin.ext <| by dsimp; split_ifs <;> omega

theorem localSubgraph_rookGraph_iso {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (v : Fin p × Fin q) :
    Nonempty (localSubgraph (rookGraph p q) v ≃g
      ((⊤ : SimpleGraph (Fin (p - 1))) ⊕g (⊤ : SimpleGraph (Fin (q - 1))))) := by
  let ep := finPredEquiv hp v.1
  let eq_ := finPredEquiv hq v.2
  have hmem (w : Fin p × Fin q) :
      w ∈ (rookGraph p q).neighborSet v ↔
        (v.1 ≠ w.1 ∧ v.2 = w.2) ∨ (v.1 = w.1 ∧ v.2 ≠ w.2) := by
    simp [mem_neighborSet, rookGraph_adj]
  refine ⟨{ toEquiv := ?_, map_rel_iff' := ?_ }⟩
  · refine
      { toFun := fun ⟨w, hw⟩ ↦
          if h1 : v.1 ≠ w.1 then Sum.inl (ep ⟨w.1, h1⟩)
          else Sum.inr (eq_ ⟨w.2, by
            rcases (hmem w).mp hw with ⟨h', _⟩ | ⟨_, h'⟩
            · exact absurd h' h1
            · exact h'⟩)
        invFun := fun
          | Sum.inl i => ⟨((ep.symm i).1, v.2), (hmem _).mpr (.inl ⟨(ep.symm i).2, rfl⟩)⟩
          | Sum.inr j => ⟨(v.1, (eq_.symm j).1), (hmem _).mpr (.inr ⟨rfl, (eq_.symm j).2⟩)⟩
        left_inv := fun ⟨⟨w1, w2⟩, hw⟩ ↦ by
          by_cases h1 : v.1 ≠ w1
          · have hw2 : v.2 = w2 := ((hmem (w1, w2)).mp hw).elim (·.2) (fun ⟨h, _⟩ ↦ absurd h h1)
            simp [h1, hw2]
          · have h1' : v.1 = w1 := not_not.mp h1; simp [h1']
        right_inv := fun
          | Sum.inl i => by have hne : v.1 ≠ (ep.symm i).1 := (ep.symm i).2; simp [hne]
          | Sum.inr j => by simp }
  · rintro ⟨⟨a1, a2⟩, ha⟩ ⟨⟨b1, b2⟩, hb⟩
    rcases (hmem (a1, a2)).mp ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
      rcases (hmem (b1, b2)).mp hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
      simp only [Equiv.coe_fn_mk, localSubgraph_adj, rookGraph_adj]
    · have hadj : ((⊤ : SimpleGraph (Fin (p - 1))) ⊕g (⊤ : SimpleGraph (Fin (q - 1)))).Adj
          (if h1 : v.1 ≠ a1 then Sum.inl (ep ⟨a1, h1⟩) else Sum.inr (eq_ ⟨a2, by tauto⟩))
          (if h1 : v.1 ≠ b1 then Sum.inl (ep ⟨b1, h1⟩) else Sum.inr (eq_ ⟨b2, by tauto⟩)) ↔
          a1 ≠ b1 := by
        simp [ha1, hb1, SimpleGraph.sum_adj, ep.injective.eq_iff]
      rw [hadj]; exact ⟨fun h ↦ .inl ⟨h, ha2.symm.trans hb2⟩,
        fun h ↦ h.elim (·.1) (fun ⟨_, hc⟩ ↦ absurd (ha2.symm.trans hb2) hc)⟩
    · have hna : ¬ v.1 ≠ b1 := not_not.mpr hb1
      have hadj : ¬ ((⊤ : SimpleGraph (Fin (p - 1))) ⊕g (⊤ : SimpleGraph (Fin (q - 1)))).Adj
          (if h1 : v.1 ≠ a1 then Sum.inl (ep ⟨a1, h1⟩) else Sum.inr (eq_ ⟨a2, by tauto⟩))
          (if h1 : v.1 ≠ b1 then Sum.inl (ep ⟨b1, h1⟩) else Sum.inr (eq_ ⟨b2, by tauto⟩)) := by
        simp [ha1, hna, SimpleGraph.sum_adj]
      exact iff_of_false hadj fun h ↦ h.elim (fun ⟨_, hc⟩ ↦ hb2 (ha2.trans hc))
        (fun ⟨hc, _⟩ ↦ ha1 (hb1.trans hc.symm))
    · have hna : ¬ v.1 ≠ a1 := not_not.mpr ha1
      have hadj : ¬ ((⊤ : SimpleGraph (Fin (p - 1))) ⊕g (⊤ : SimpleGraph (Fin (q - 1)))).Adj
          (if h1 : v.1 ≠ a1 then Sum.inl (ep ⟨a1, h1⟩) else Sum.inr (eq_ ⟨a2, by tauto⟩))
          (if h1 : v.1 ≠ b1 then Sum.inl (ep ⟨b1, h1⟩) else Sum.inr (eq_ ⟨b2, by tauto⟩)) := by
        simp [hna, hb1, SimpleGraph.sum_adj]
      exact iff_of_false hadj fun h ↦ h.elim (fun ⟨_, hc⟩ ↦ ha2 (hb2.trans hc.symm))
        (fun ⟨hc, _⟩ ↦ hb1 (ha1.trans hc))
    · have hna1 : ¬ v.1 ≠ a1 := not_not.mpr ha1
      have hnb1 : ¬ v.1 ≠ b1 := not_not.mpr hb1
      have hadj : ((⊤ : SimpleGraph (Fin (p - 1))) ⊕g (⊤ : SimpleGraph (Fin (q - 1)))).Adj
          (if h1 : v.1 ≠ a1 then Sum.inl (ep ⟨a1, h1⟩) else Sum.inr (eq_ ⟨a2, by tauto⟩))
          (if h1 : v.1 ≠ b1 then Sum.inl (ep ⟨b1, h1⟩) else Sum.inr (eq_ ⟨b2, by tauto⟩)) ↔
          a2 ≠ b2 := by
        simp [hna1, hnb1, SimpleGraph.sum_adj, eq_.injective.eq_iff]
      rw [hadj]; exact ⟨fun h ↦ .inr ⟨ha1.symm.trans hb1, h⟩,
        fun h ↦ h.elim (fun ⟨hc, _⟩ ↦ absurd (ha1.symm.trans hb1) hc) (·.2)⟩

end RookGraph

section CocktailPartyAndTriangular

theorem isVertexTransitive_cocktailPartyGraph (m : ℕ) :
    (cocktailPartyGraph m).IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff]
  intro u v
  let boolNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  let flipBool : Bool ≃ Bool := if u.2 = v.2 then Equiv.refl Bool else boolNot
  have hflip : flipBool u.2 = v.2 := by
    dsimp [flipBool, boolNot]; split_ifs with h <;>
      [exact h; cases hu : u.2 <;> cases hv : v.2 <;> simp_all]
  let σ : Fin m × Bool ≃ Fin m × Bool :=
    ⟨fun x ↦ (Equiv.swap u.1 v.1 x.1, flipBool x.2),
      fun x ↦ (Equiv.swap u.1 v.1 x.1, flipBool.symm x.2),
      fun ⟨a, b⟩ ↦ by simp, fun ⟨a, b⟩ ↦ by simp⟩
  refine ⟨⟨σ, fun {a b} ↦ ?_⟩, Prod.ext (Equiv.swap_apply_left u.1 v.1) hflip⟩
  simp only [σ, Equiv.coe_fn_mk, cocktailPartyGraph_adj, ne_eq,
    (Equiv.swap u.1 v.1).injective.eq_iff]

theorem localSubgraph_cocktailPartyGraph_iso {m : ℕ} (hm : 1 ≤ m) (v : Fin m × Bool) :
    Nonempty (localSubgraph (cocktailPartyGraph m) v ≃g cocktailPartyGraph (m - 1)) := by
  let e := finPredEquiv hm v.1
  refine ⟨{ toEquiv := ?_, map_rel_iff' := ?_ }⟩
  · exact
      { toFun := fun ⟨x, hx⟩ ↦ (e ⟨x.1, hx⟩, x.2)
        invFun := fun ⟨i, b⟩ ↦ ⟨((e.symm i).1, b), (e.symm i).2⟩
        left_inv := fun ⟨⟨x1, x2⟩, _⟩ ↦ by simp
        right_inv := fun ⟨i, b⟩ ↦ by simp }
  · intro a b
    simp [Equiv.coe_fn_mk, localSubgraph_adj, cocktailPartyGraph_adj, Subtype.ext_iff]

theorem cocktailPartyGraph_two_iso_rookGraph :
    Nonempty (cocktailPartyGraph 2 ≃g rookGraph 2 2) := by
  let f : Fin 2 × Bool → Fin 2 × Fin 2
    | (0, false) => (0, 0)
    | (0, true)  => (1, 1)
    | (1, false) => (0, 1)
    | (1, true)  => (1, 0)
  let g : Fin 2 × Fin 2 → Fin 2 × Bool
    | (0, 0) => (0, false)
    | (1, 1) => (0, true)
    | (0, 1) => (1, false)
    | (1, 0) => (1, true)
  refine ⟨{ toEquiv := ⟨f, g, ?_, ?_⟩, map_rel_iff' := ?_ }⟩
  · rintro ⟨a, b⟩; fin_cases a <;> cases b <;> rfl
  · rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  · rintro ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> cases b1 <;> fin_cases a2 <;> cases b2 <;> decide

/-- The triangular graph `T(n) = J(n, 2)` on `2`-element subsets of `Fin n`. -/
abbrev triangularGraph (n : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = 2} :=
  SimpleGraph.johnsonGraph (Fin n) 2

theorem triangularGraph_adj {n : ℕ} (s t : {s : Finset (Fin n) // s.card = 2}) :
    (triangularGraph n).Adj s t ↔ (s.1 ∩ t.1).card = 1 := by
  rw [SimpleGraph.johnsonGraph_adj]; omega

theorem isVertexTransitive_triangularGraph (n : ℕ) :
    (triangularGraph n).IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff]
  intro u v
  by_cases hn : 2 ≤ n
  · exact (SimpleGraph.isDistanceTransitive_johnsonGraph (V := Fin n) (r := 2)
      (by simpa using hn)).exists_iso_apply_eq u v
  · exfalso; have hu := u.2; have hle := u.1.card_le_univ
    rw [Fintype.card_fin] at hle; omega

theorem cocktailPartyGraph_three_iso_triangular :
    Nonempty (cocktailPartyGraph 3 ≃g triangularGraph 4) := by
  let mk2 (a b : Fin 4) (h : a ≠ b) : {s : Finset (Fin 4) // s.card = 2} :=
    ⟨{a, b}, Finset.card_pair h⟩
  let f : Fin 3 × Bool → {s : Finset (Fin 4) // s.card = 2}
    | (0, false) => mk2 0 1 (by decide)
    | (0, true)  => mk2 2 3 (by decide)
    | (1, false) => mk2 0 2 (by decide)
    | (1, true)  => mk2 1 3 (by decide)
    | (2, false) => mk2 0 3 (by decide)
    | (2, true)  => mk2 1 2 (by decide)
  let g (s : {s : Finset (Fin 4) // s.card = 2}) : Fin 3 × Bool :=
    if (0 : Fin 4) ∈ s.1 then
      if (1 : Fin 4) ∈ s.1 then (0, false)
      else if (2 : Fin 4) ∈ s.1 then (1, false) else (2, false)
    else if (2 : Fin 4) ∈ s.1 then
      if (3 : Fin 4) ∈ s.1 then (0, true) else (2, true)
    else (1, true)
  refine ⟨{ toEquiv := ⟨f, g, ?_, ?_⟩, map_rel_iff' := ?_ }⟩
  · rintro ⟨a, b⟩; fin_cases a <;> cases b <;> decide
  · rintro ⟨s, hs⟩
    have hfin : ∀ s : Finset (Fin 4), ∀ h : s.card = 2, f (g ⟨s, h⟩) = ⟨s, h⟩ := by decide
    exact hfin s hs
  · rintro ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Equiv.coe_fn_mk, triangularGraph_adj, cocktailPartyGraph_adj]
    fin_cases a1 <;> cases b1 <;> fin_cases a2 <;> cases b2 <;> decide

private lemma sdiff_card_one_of_neighbor {n : ℕ}
    {v s : {s : Finset (Fin n) // s.card = 2}} (hs : s ∈ (triangularGraph n).neighborSet v) :
    (s.1 \ v.1).card = 1 := by
  have hi : (s.1 ∩ v.1).card = 1 := by
    rw [Finset.inter_comm]; exact (triangularGraph_adj v s).mp hs
  have hsum := Finset.card_sdiff_add_card_inter s.1 v.1
  rw [s.2, hi] at hsum; omega

theorem localSubgraph_triangularGraph_iso {n : ℕ}
    (v : {s : Finset (Fin n) // s.card = 2}) :
    Nonempty (localSubgraph (triangularGraph n) v ≃g rookGraph 2 (n - 2)) := by
  classical
  obtain ⟨a, b, hab, hv⟩ := Finset.card_eq_two.mp v.2
  let Vc := {c : Fin n // c ∉ v.1}
  have hVc : Fintype.card Vc = n - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, v.2]
  let eVc : Vc ≃ Fin (n - 2) := Fintype.equivFinOfCardEq hVc
  have ha_v : a ∈ v.1 := by rw [hv]; simp
  have hb_v : b ∈ v.1 := by rw [hv]; simp
  let otherVc {s : {s : Finset (Fin n) // s.card = 2}}
      (hs : s ∈ (triangularGraph n).neighborSet v) : Vc :=
    let h1 := Finset.card_eq_one.mp (sdiff_card_one_of_neighbor hs)
    ⟨h1.choose, (Finset.mem_sdiff.mp (h1.choose_spec ▸ Finset.mem_singleton_self _)).2⟩
  have hother_eq {s : {s : Finset (Fin n) // s.card = 2}}
      (hs : s ∈ (triangularGraph n).neighborSet v) :
      s.1 = {if a ∈ s.1 then a else b, (otherVc hs).1} := by
    let h1 := Finset.card_eq_one.mp (sdiff_card_one_of_neighbor hs)
    have hdiff : s.1 \ v.1 = {(otherVc hs).1} := h1.choose_spec
    have hco : (otherVc hs).1 ∈ s.1 :=
      (Finset.mem_sdiff.mp (hdiff ▸ Finset.mem_singleton_self _)).1
    have hoc_ne : (if a ∈ s.1 then a else b) ≠ (otherVc hs).1 := fun h ↦ by
      split_ifs at h with ha
      · exact (otherVc hs).2 (h ▸ ha_v)
      · exact (otherVc hs).2 (h ▸ hb_v)
    have hsub : {if a ∈ s.1 then a else b, (otherVc hs).1} ⊆ s.1 := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
      · split_ifs with ha
        · exact ha
        · have hi : (v.1 ∩ s.1).card = 1 := (triangularGraph_adj v s).mp hs
          obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hi
          have hpv : p ∈ v.1 := Finset.mem_of_mem_inter_left (hp ▸ Finset.mem_singleton_self p)
          have hps : p ∈ s.1 := Finset.mem_of_mem_inter_right (hp ▸ Finset.mem_singleton_self p)
          rw [hv] at hpv; rcases Finset.mem_insert.mp hpv with rfl | hpv
          · exact absurd hps ha
          · rwa [← Finset.mem_singleton.mp hpv]
      · rwa [Finset.mem_singleton.mp hz]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [s.2, Finset.card_pair hoc_ne])).symm
  let toFun (x : (triangularGraph n).neighborSet v) : Fin 2 × Fin (n - 2) :=
    (if a ∈ x.1.1 then 0 else 1, eVc (otherVc x.2))
  let mkVert (i : Fin 2) (j : Fin (n - 2)) : Finset (Fin n) :=
    {if i = 0 then a else b, (eVc.symm j).1}
  have mkVert_card (i : Fin 2) (j : Fin (n - 2)) : (mkVert i j).card = 2 :=
    Finset.card_pair fun h ↦ (eVc.symm j).2
      (by split_ifs at h <;> [exact h ▸ ha_v; exact h ▸ hb_v])
  have mkVert_mem (i : Fin 2) (j : Fin (n - 2)) :
      ⟨mkVert i j, mkVert_card i j⟩ ∈ (triangularGraph n).neighborSet v := by
    rw [mem_neighborSet, triangularGraph_adj]
    have hint : v.1 ∩ mkVert i j = {if i = 0 then a else b} := by
      ext z; simp only [Finset.mem_inter, mkVert, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hzv, hzm⟩ ↦ hzm.resolve_right (fun h ↦ (eVc.symm j).2 (h ▸ hzv)),
        fun hz ↦ ⟨hz ▸ (by split_ifs <;> assumption), .inl hz⟩⟩
    rw [hint, Finset.card_singleton]
  let invFun : Fin 2 × Fin (n - 2) → (triangularGraph n).neighborSet v :=
    fun ⟨i, j⟩ ↦ ⟨⟨mkVert i j, mkVert_card i j⟩, mkVert_mem i j⟩
  refine ⟨{ toEquiv := ⟨toFun, invFun, ?_, ?_⟩, map_rel_iff' := ?_ }⟩
  · rintro ⟨s, hs⟩
    apply Subtype.ext; apply Subtype.ext
    dsimp only [toFun, invFun, mkVert]
    rw [Equiv.symm_apply_apply]
    have ha_iff : (if a ∈ s.1 then (0 : Fin 2) else 1) = 0 ↔ a ∈ s.1 := by
      split_ifs with h <;> simp [h]
    rw [if_congr ha_iff rfl rfl]
    exact (hother_eq hs).symm
  · rintro ⟨i, j⟩
    dsimp only [toFun, invFun]
    have hne : a ≠ (eVc.symm j).1 := fun h ↦ (eVc.symm j).2 (h ▸ ha_v)
    have ha_in (k : Fin 2) : a ∈ mkVert k j ↔ k = 0 := by
      simp only [mkVert, Finset.mem_insert, Finset.mem_singleton, hne, or_false]
      fin_cases k <;> simp [hab]
    have hother_eq' : otherVc (mkVert_mem i j) = eVc.symm j := by
      apply Subtype.ext
      have hdiff : mkVert i j \ v.1 = {(eVc.symm j).1} := by
        ext z; simp only [Finset.mem_sdiff, mkVert, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨hz, hnv⟩ ↦ hz.resolve_left (fun h ↦ hnv (h ▸ by split_ifs <;> assumption)),
          fun hz ↦ ⟨.inr hz, hz ▸ (eVc.symm j).2⟩⟩
      let h1 := Finset.card_eq_one.mp (sdiff_card_one_of_neighbor (mkVert_mem i j))
      have h1s : {(otherVc (mkVert_mem i j)).1} = ({(eVc.symm j).1} : Finset (Fin n)) :=
        h1.choose_spec.symm.trans hdiff
      exact Finset.singleton_injective h1s
    rw [hother_eq', Equiv.apply_symm_apply]
    refine Prod.ext ?_ rfl
    fin_cases i
    · simp [ha_in 0]
    · simp [ha_in 1]
  · rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    dsimp only [toFun]
    have hs1 := hother_eq hs₁; have hs2 := hother_eq hs₂
    let p₁ := if a ∈ s₁.1 then a else b; let c₁ := (otherVc hs₁).1
    let p₂ := if a ∈ s₂.1 then a else b; let c₂ := (otherVc hs₂).1
    have hp1_v : p₁ ∈ v.1 := by dsimp [p₁]; split_ifs <;> assumption
    have hp2_v : p₂ ∈ v.1 := by dsimp [p₂]; split_ifs <;> assumption
    have hnc1 : p₁ ≠ c₁ := fun h ↦ by dsimp only [c₁] at h; exact (otherVc hs₁).2 (h ▸ hp1_v)
    have hnc12 : p₁ ≠ c₂ := fun h ↦ by dsimp only [c₂] at h; exact (otherVc hs₂).2 (h ▸ hp1_v)
    have hnc21 : p₂ ≠ c₁ := fun h ↦ by dsimp only [c₁] at h; exact (otherVc hs₁).2 (h ▸ hp2_v)
    have hp_iff : ((if a ∈ s₁.1 then (0 : Fin 2) else 1) =
        (if a ∈ s₂.1 then (0 : Fin 2) else 1)) ↔ p₁ = p₂ := by
      dsimp [p₁, p₂]; split_ifs <;> simp [hab, hab.symm]
    have hc_iff : eVc (otherVc hs₁) = eVc (otherVc hs₂) ↔ c₁ = c₂ := by
      rw [eVc.apply_eq_iff_eq, Subtype.ext_iff]
    simp only [Equiv.coe_fn_mk, localSubgraph_adj, triangularGraph_adj, rookGraph_adj, ne_eq,
      hp_iff, hc_iff]
    change (p₁ ≠ p₂ ∧ c₁ = c₂) ∨ (p₁ = p₂ ∧ c₁ ≠ c₂) ↔ (s₁.1 ∩ s₂.1).card = 1
    have hs1' : s₁.1 = {p₁, c₁} := hs1
    have hs2' : s₂.1 = {p₂, c₂} := hs2
    rw [hs1', hs2', iff_comm]
    constructor
    · intro hcard
      by_cases hp : p₁ = p₂ <;> by_cases hc : c₁ = c₂
      · rw [hp, hc, Finset.inter_self,
          Finset.card_pair (by rw [← hp, ← hc]; exact hnc1)] at hcard
        omega
      · exact .inr ⟨hp, hc⟩
      · exact .inl ⟨hp, hc⟩
      · exfalso
        have hemp : ({p₁, c₁} ∩ {p₂, c₂} : Finset (Fin n)) = ∅ := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) (h | h)
          · exact hp h
          · exact hnc12 h
          · exact hnc21 h.symm
          · exact hc h
        rw [hemp, Finset.card_empty] at hcard; omega
    · rintro (⟨hp, hc⟩ | ⟨hp, hc⟩)
      · rw [hc]
        have hint : ({p₁, c₂} ∩ {p₂, c₂} : Finset (Fin n)) = {c₂} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨?_, fun h ↦ ⟨.inr h, .inr h⟩⟩
          rintro ⟨rfl | rfl, h | h⟩
          · exact absurd h hp
          · exact h
          · rfl
          · rfl
        rw [hint, Finset.card_singleton]
      · rw [hp]
        have hint : ({p₂, c₁} ∩ {p₂, c₂} : Finset (Fin n)) = {p₂} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨?_, fun h ↦ ⟨.inl h, .inl h⟩⟩
          rintro ⟨rfl | rfl, h | h⟩
          · rfl
          · exact absurd (hp.trans h) hnc12
          · exact absurd h.symm hnc21
          · exact absurd h hc
        rw [hint, Finset.card_singleton]

end CocktailPartyAndTriangular

section ClebschComplement

/-- Canonical `16`-element vertex type of the Clebsch complement graph (`even`-weight `5`-bit
binary vectors). -/
abbrev ClebschVert : Type := {w : Fin 5 → Bool // hammingWeightBool w % 2 = 0}

/-- The complement of the Clebsch graph (`srg(16, 10, 6, 6)`), whose vertices are even-weight
length-`5` binary strings and whose edges connect pairs at Hamming distance `2`. -/
def clebschComplGraph : SimpleGraph ClebschVert where
  Adj u v := hammingDist u.1 v.1 = 2
  symm := ⟨fun _ _ h ↦ by rw [hammingDist_comm]; exact h⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

theorem clebschComplGraph_adj (u v : ClebschVert) :
    clebschComplGraph.Adj u v ↔ hammingDist u.1 v.1 = 2 := Iff.rfl

instance instDecidableRelClebschComplGraphAdj : DecidableRel clebschComplGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (hammingDist u.1 v.1 = 2))

private def fold4To5 (x : Fin 4 → Bool) : Fin 5 → Bool :=
  if hammingWeightBool x % 2 = 0 then
    fun i ↦ if h : i.1 < 4 then x ⟨i.1, h⟩ else false
  else fun i ↦ if h : i.1 < 4 then !x ⟨i.1, h⟩ else true

private def unfold5To4 (a : Fin 5 → Bool) : Fin 4 → Bool :=
  if a 4 then fun i ↦ !a i.castSucc else fun i ↦ a i.castSucc

private lemma fold4To5_even (x : Fin 4 → Bool) :
    hammingWeightBool (fold4To5 x) % 2 = 0 := by revert x; decide

private lemma fold4To5_unfold5To4 (a : Fin 5 → Bool) (ha : hammingWeightBool a % 2 = 0) :
    fold4To5 (unfold5To4 a) = a := by revert a; decide

private lemma unfold5To4_fold4To5 (x : Fin 4 → Bool) :
    unfold5To4 (fold4To5 x) = x := by revert x; decide

private lemma fold_adj_iff (a b : Fin 5 → Bool)
    (ha : hammingWeightBool a % 2 = 0) (hb : hammingWeightBool b % 2 = 0) :
    (unfold5To4 a ≠ unfold5To4 b ∧
      ¬ (hammingDist (unfold5To4 a) (unfold5To4 b) = 1 ∨
        (unfold5To4 a ≠ unfold5To4 b ∧ hammingDist (unfold5To4 a) (unfold5To4 b) = 4))) ↔
      hammingDist a b = 2 := by
  revert a b; decide

theorem clebschComplGraph_iso_foldedCubeGraph_compl :
    Nonempty (clebschComplGraph ≃g (foldedCubeGraph 5)ᶜ) := by
  refine ⟨{ toEquiv :=
    { toFun := fun w ↦ unfold5To4 w.1
      invFun := fun x ↦ ⟨fold4To5 x, fold4To5_even x⟩
      left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (fold4To5_unfold5To4 a ha)
      right_inv := fun x ↦ unfold5To4_fold4To5 x }, map_rel_iff' := ?_ }⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  simp only [Equiv.coe_fn_mk, SimpleGraph.compl_adj, foldedCubeGraph_adj, clebschComplGraph_adj]
  exact fold_adj_iff a b ha hb

private def xor5 (x : Fin 5 → Bool) : Bool :=
  x 0 ^^ x 1 ^^ x 2 ^^ x 3 ^^ x 4

private lemma hammingWeightBool_mod2_iff (x : Fin 5 → Bool) :
    hammingWeightBool x % 2 = 0 ↔ xor5 x = false := by revert x; decide

private lemma xor5_xor (x y : Fin 5 → Bool) :
    xor5 (fun i ↦ xor (x i) (y i)) = xor (xor5 x) (xor5 y) := by
  revert x y; decide

theorem isVertexTransitive_clebschComplGraph : clebschComplGraph.IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff]
  intro u v
  let δ : Fin 5 → Bool := fun i ↦ xor (u.1 i) (v.1 i)
  have hparity (a b c : Fin 5 → Bool) (ha : hammingWeightBool a % 2 = 0)
      (hb : hammingWeightBool b % 2 = 0) (hc : hammingWeightBool c % 2 = 0) :
      hammingWeightBool (fun i ↦ xor (a i) (xor (b i) (c i))) % 2 = 0 := by
    rw [hammingWeightBool_mod2_iff] at ha hb hc ⊢
    rw [xor5_xor, xor5_xor, ha, hb, hc]; rfl
  let φfun : ClebschVert → ClebschVert :=
    fun x ↦ ⟨fun i ↦ xor (x.1 i) (δ i), hparity x.1 u.1 v.1 x.2 u.2 v.2⟩
  refine ⟨{ toEquiv := ⟨φfun, φfun, ?_, ?_⟩, map_rel_iff' := ?_ }, ?_⟩
  · intro x; apply Subtype.ext; ext i; simp [φfun]
  · intro x; apply Subtype.ext; ext i; simp [φfun]
  · intro x y; simp only [Equiv.coe_fn_mk, clebschComplGraph_adj, φfun]
    rw [hammingDist_comp (fun i b ↦ xor b (δ i)) (fun i a b h ↦ by
      cases a <;> cases b <;> cases δ i <;> simp_all)]
  · apply Subtype.ext; ext i; simp [φfun, δ, Bool.xor_comm]

theorem localSubgraph_clebschComplGraph_iso (v : ClebschVert) :
    Nonempty (localSubgraph clebschComplGraph v ≃g triangularGraph 5) := by
  let z : ClebschVert := ⟨fun _ ↦ false, by decide⟩
  obtain ⟨φ, hφ⟩ :=
    (SimpleGraph.isVertexTransitive_iff.mp isVertexTransitive_clebschComplGraph) v z
  let e1 : localSubgraph clebschComplGraph v ≃g localSubgraph clebschComplGraph z :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨φ x.1, by rw [← hφ]; exact φ.map_rel_iff.mpr x.2⟩
          invFun := fun y ↦ ⟨φ.symm y.1, by
            have hy : clebschComplGraph.Adj (φ v) y.1 :=
              Eq.subst (motive := fun x ↦ clebschComplGraph.Adj x y.1) hφ.symm y.2
            rw [← φ.apply_symm_apply y.1, φ.map_rel_iff] at hy; exact hy⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y) }
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_fn_mk, localSubgraph_adj, RelIso.map_rel_iff] }
  have hz_mem (w : ClebschVert) :
      w ∈ clebschComplGraph.neighborSet z ↔
        (Finset.univ.filter fun i : Fin 5 ↦ w.1 i = true).card = 2 := by
    rw [mem_neighborSet, clebschComplGraph_adj]
    have hd : ∀ a : Fin 5 → Bool, hammingWeightBool a % 2 = 0 →
        (hammingDist (fun _ ↦ false) a = 2 ↔
          (Finset.univ.filter fun i : Fin 5 ↦ a i = true).card = 2) := by decide
    exact hd w.1 w.2
  let toT5 : clebschComplGraph.neighborSet z → {s : Finset (Fin 5) // s.card = 2} :=
    fun ⟨w, hw⟩ ↦ ⟨Finset.univ.filter fun i ↦ w.1 i = true, (hz_mem w).mp hw⟩
  let ofT5 : {s : Finset (Fin 5) // s.card = 2} → clebschComplGraph.neighborSet z :=
    fun ⟨s, hs⟩ ↦
      let w : ClebschVert := ⟨fun i ↦ decide (i ∈ s), by
        rw [hammingWeightBool_def]
        have heq : (Finset.univ.filter fun i : Fin 5 ↦ decide (i ∈ s) = true) = s := by
          ext i; simp
        rw [heq, hs]⟩
      ⟨w, (hz_mem w).mpr (by
        have heq : (Finset.univ.filter fun i : Fin 5 ↦ decide (i ∈ s) = true) = s := by
          ext i; simp
        simpa [w, heq] using hs)⟩
  let e2 : localSubgraph clebschComplGraph z ≃g triangularGraph 5 :=
    { toEquiv := ⟨toT5, ofT5, fun ⟨⟨_, _⟩, _⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext; ext i; simp [toT5, ofT5],
        fun ⟨_, _⟩ ↦ by apply Subtype.ext; ext i; simp [toT5, ofT5]⟩
      map_rel_iff' := by
        rintro ⟨⟨a, ha⟩, ham⟩ ⟨⟨b, hb⟩, hbm⟩
        simp only [Equiv.coe_fn_mk, localSubgraph_adj, clebschComplGraph_adj,
          triangularGraph_adj, toT5]
        have hc : ∀ x y : Fin 5 → Bool,
            (Finset.univ.filter fun i : Fin 5 ↦ x i = true).card = 2 →
            (Finset.univ.filter fun i : Fin 5 ↦ y i = true).card = 2 →
            (hammingDist x y = 2 ↔
              ((Finset.univ.filter fun i : Fin 5 ↦ x i = true) ∩
                (Finset.univ.filter fun i : Fin 5 ↦ y i = true)).card = 1) := by decide
        exact (hc a b ((hz_mem ⟨a, ha⟩).mp ham) ((hz_mem ⟨b, hb⟩).mp hbm)).symm }
  exact ⟨e1.trans e2⟩

end ClebschComplement

section RootSubGraphs

/-- Graph on a subset `S` of roots of a simply-laced Dynkin type `t`, connecting distinct
roots iff their Cartan pairing is nonzero. -/
def rootSubGraph (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    (S : Set (Fin t.numRoots)) : SimpleGraph S where
  Adj u v := u ≠ v ∧ (t.simplyConnectedRootDatum hv).pairing u.1 v.1 ≠ 0
  symm := ⟨fun _ _ ⟨hne, hp⟩ ↦
    ⟨hne.symm, by rw [t.pairing_simplyConnectedRootDatum_comm hv ht]; exact hp⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

@[simp] theorem rootSubGraph_adj {t : TauCeti.DynkinType} {ht : t.IsSimplyLaced}
    {hv : t.Valid} {S : Set (Fin t.numRoots)} (u v : S) :
    (rootSubGraph t ht hv S).Adj u v ↔
      u ≠ v ∧ (t.simplyConnectedRootDatum hv).pairing u.1 v.1 ≠ 0 := Iff.rfl

/-- When `S` contains no opposite pair `(k, -k)`, `nonOrthGraph (rootLineImage t ht hv S)` is
graph-isomorphic to `rootSubGraph t ht hv S`. -/
theorem nonOrthGraph_rootLineImage_iso_rootSubGraph (t : TauCeti.DynkinType)
    (ht : t.IsSimplyLaced) (hv : t.Valid) (S : Set (Fin t.numRoots))
    (hno : ∀ a ∈ S, ∀ b ∈ S, b ≠ (t.simplyConnectedRootDatum hv).reflectionPerm a a) :
    Nonempty (nonOrthGraph (rootLineImage t ht hv S) ≃g rootSubGraph t ht hv S) := by
  classical
  have hinj : S.InjOn (rootLine t ht hv) := fun a ha b hb h ↦ by
    rw [rootLine_apply, rootLine_apply] at h
    rcases (rootLineSystem_mk_eq_iff t ht hv a b).mp h with rfl | hneg
    · rfl
    · exact absurd hneg (hno b hb a ha)
  have hall : ∀ l ∈ rootLineImage t ht hv S, ∃ k ∈ S, rootLine t ht hv k = l :=
    fun l hl ↦ (mem_rootLineImage t ht hv S l).mp hl
  let invF : rootLineImage t ht hv S → S := fun l ↦
    ⟨(hall l.1 l.2).choose, (hall l.1 l.2).choose_spec.1⟩
  let toF : S → rootLineImage t ht hv S := fun k ↦
    ⟨rootLine t ht hv k.1, (mem_rootLineImage t ht hv S _).mpr ⟨k.1, k.2, rfl⟩⟩
  refine ⟨{ toEquiv := ⟨invF, toF, ?_, ?_⟩, map_rel_iff' := ?_ }⟩
  · intro ⟨l, hl⟩; apply Subtype.ext; exact (hall l hl).choose_spec.2
  · intro ⟨k, hk⟩; apply Subtype.ext
    have hmem := (toF ⟨k, hk⟩).2
    exact hinj (hall _ hmem).choose_spec.1 hk (hall _ hmem).choose_spec.2
  · intro l₁ l₂
    simp only [Equiv.coe_fn_mk, rootSubGraph_adj, nonOrthGraph_adj, ne_eq, Subtype.ext_iff,
      lineOrthogonal_iff]
    let k₁ := invF l₁; let k₂ := invF l₂
    have hk1 : rootLine t ht hv k₁.1 = l₁.1 := (hall l₁.1 l₁.2).choose_spec.2
    have hk2 : rootLine t ht hv k₂.1 = l₂.1 := (hall l₂.1 l₂.2).choose_spec.2
    have hneq : k₁.1 = k₂.1 ↔ l₁.1 = l₂.1 :=
      ⟨fun h ↦ hk1.symm.trans (congrArg (rootLine t ht hv) h |>.trans hk2),
        fun h ↦ hinj k₁.2 k₂.2 (hk1.trans (h.trans hk2.symm))⟩
    have hpneq : (t.simplyConnectedRootDatum hv).pairing k₁.1 k₂.1 ≠ 0 ↔
        lineCosine l₁.1 l₂.1 ≠ 0 := by
      rw [← hk1, ← hk2, lineCosine_rootLine]
      simp [div_eq_zero_iff]
    exact and_congr (not_congr hneq) hpneq

end RootSubGraphs

end Papers.arxiv_2012_03933
