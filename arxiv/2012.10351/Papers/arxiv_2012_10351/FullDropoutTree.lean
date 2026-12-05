module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oxana A. Manita, Mark A. Peletier, Jacobus
   W. Portegies, Jaron Sanders, Albert Senen-Cerda, "Universal Approximation in Dropout Neural
   Networks", arXiv:2012.10351 (v1), https://arxiv.org/abs/2012.10351. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10351.CopyInput

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Leaf-Attachment Construction and Existence of Full Dropout-Trees

Inductive construction of full dropout-trees (`Γ.IsFull`) with globally mutually independent edge
filter matrices (`Γ.AllEdgesIndep`) satisfying `ApProp Γ R_seq δ ε`, obtained by iteratively
attaching `N` new leaf children (`attachGraph`, `attachChildren`) to leaves at level `> 1` starting
from `trivialTree`.

## Main declarations

* `attachGraph`, `isTree_attachGraph`, `dist_attachGraph_inl`, `dist_attachGraph_inr`: leaf
  attachment on `SimpleGraph.IsTree`.
* `attachChildren`, `attachChildren_root`, `attachChildren_isMuInputCopy`,
  `attachChildren_allEdgesIndep`: concrete `μ`-input-copy extension preserving global edge
  independence.
* `exists_fullDropoutTree_apProp_of_family`, `exists_fullDropoutTree_apProp`: inductive existence
  of full dropout-trees satisfying `ApProp`.

## Source correspondence

* `UADNNs.tex` (`arXiv:2012.10351v1`): Sec 4.3 & App B.2.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2012_10351

section FullTreeConstruction

variable {d : ℕ} {ctx : FilteredBaseNet d}

/-- Graph `G'` obtained from `G` by attaching `N` leaves (`Fin N`) adjacent to `ℓ`. -/
def attachGraph {V : Type*} (G : SimpleGraph V) (ℓ : V) (N : ℕ) : SimpleGraph (V ⊕ Fin N) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr _ => u = ℓ
    | Sum.inr _, Sum.inl v => v = ℓ
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun a b hab ↦ by rcases a with u | i <;> rcases b with v | j <;> simp_all [G.adj_comm]⟩
  loopless := ⟨fun a ha ↦ by rcases a with u | i <;> simp_all⟩

private abbrev attachGraphHom {V : Type*} (G : SimpleGraph V) (ℓ : V) (N : ℕ) :
    G →g attachGraph G ℓ N where
  toFun := Sum.inl
  map_rel' h := by simpa [attachGraph] using h

theorem isTree_attachGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) (ℓ : V) (N : ℕ) : (attachGraph G ℓ N).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  let _ : Nonempty (V ⊕ Fin N) := ⟨Sum.inl ℓ⟩
  refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
  · have hreach_inl : ∀ u v : V, (attachGraph G ℓ N).Reachable (Sum.inl u) (Sum.inl v) :=
      fun u v ↦ (hT.connected u v).map (attachGraphHom G ℓ N)
    have hstep : ∀ i : Fin N, (attachGraph G ℓ N).Reachable (Sum.inr i) (Sum.inl ℓ) :=
      fun i ↦ SimpleGraph.Adj.reachable (by simp [attachGraph])
    rcases a with u | i <;> rcases b with v | j
    · exact hreach_inl u v
    · exact (hreach_inl u ℓ).trans (hstep j).symm
    · exact (hstep i).trans (hreach_inl ℓ v)
    · exact (hstep i).trans (hstep j).symm
  · let toEdge : G.edgeSet ⊕ Fin N → (attachGraph G ℓ N).edgeSet := fun
      | Sum.inl e => ⟨Sym2.map Sum.inl e.1, by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with | _ u v => exact he⟩
      | Sum.inr i => ⟨s(Sum.inl ℓ, Sum.inr i), by simp [attachGraph]⟩
    have hbij : Function.Bijective toEdge := by
      refine ⟨?_, ?_⟩
      · rintro (⟨e₁, he₁⟩ | i₁) (⟨e₂, he₂⟩ | i₂) heq
        · induction e₁ using Sym2.ind with | _ u₁ v₁ =>
          induction e₂ using Sym2.ind with | _ u₂ v₂ =>
          rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
            simp only [Sum.inl.injEq] at h₁ h₂ <;> subst h₁ h₂
          · rfl
          · exact congrArg Sum.inl (Subtype.ext Sym2.eq_swap)
        · induction e₁ using Sym2.ind with | _ u₁ v₁ =>
          have h := Sym2.eq_iff.mp (congrArg Subtype.val heq)
          simp at h
        · induction e₂ using Sym2.ind with | _ u₂ v₂ =>
          have h := Sym2.eq_iff.mp (congrArg Subtype.val heq)
          simp at h
        · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h₂⟩ | ⟨h₁, _⟩
          · simp only [Sum.inr.injEq] at h₂
            subst h₂
            rfl
          · simp at h₁
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with | _ a b =>
        rcases a with u | i <;> rcases b with v | j
        · exact ⟨Sum.inl ⟨s(u, v), he⟩, rfl⟩
        · have hu : u = ℓ := he
          subst hu
          exact ⟨Sum.inr j, rfl⟩
        · have hv : v = ℓ := he
          subst hv
          exact ⟨Sum.inr i, by simp [toEdge, Sym2.eq_swap]⟩
        · exact False.elim he
    have hcard_edges : Nat.card (attachGraph G ℓ N).edgeSet = Nat.card G.edgeSet + N := by
      rw [← Nat.card_congr (Equiv.ofBijective toEdge hbij), Nat.card_sum, Nat.card_fin]
    rw [hcard_edges, Nat.card_sum, Nat.card_fin, add_assoc, add_comm N 1, ← add_assoc,
      Nat.card_coe_set_eq, hT.ncard_edgeSet_add_one]

theorem dist_attachGraph_inl {V : Type*} [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) (ℓ root v : V) (N : ℕ) :
    (attachGraph G ℓ N).dist (Sum.inl v) (Sum.inl root) = G.dist v root := by
  have hT' := isTree_attachGraph hT ℓ N
  obtain ⟨q, hq_path, hq_len⟩ := hT.connected.exists_path_of_dist v root
  let q' := q.map (attachGraphHom G ℓ N)
  obtain ⟨p', hp'_path, hp'_len⟩ := hT'.connected.exists_path_of_dist (Sum.inl v) (Sum.inl root)
  rw [← hp'_len, ← (hT'.existsUnique_path (Sum.inl v) (Sum.inl root)).unique
    (show q'.IsPath from hq_path.map Sum.inl_injective) hp'_path, SimpleGraph.Walk.length_map,
    hq_len]

theorem dist_attachGraph_inr {V : Type*} [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) (ℓ root : V) (N : ℕ) (i : Fin N) :
    (attachGraph G ℓ N).dist (Sum.inr i) (Sum.inl root) = G.dist ℓ root + 1 := by
  have hT' := isTree_attachGraph hT ℓ N
  obtain ⟨q, hq_path, hq_len⟩ := hT.connected.exists_path_of_dist ℓ root
  let q' := q.map (attachGraphHom G ℓ N)
  have hnot : (Sum.inr i : V ⊕ Fin N) ∉ q'.support := fun hmem ↦ by
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
    rcases hmem with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h
  have hadj : (attachGraph G ℓ N).Adj (Sum.inr i) (Sum.inl ℓ) := by simp [attachGraph]
  obtain ⟨p', hp'_path, hp'_len⟩ := hT'.connected.exists_path_of_dist (Sum.inr i) (Sum.inl root)
  rw [← hp'_len, (hT'.existsUnique_path (Sum.inr i) (Sum.inl root)).unique hp'_path
    ((SimpleGraph.Walk.cons_isPath_iff hadj q').mpr ⟨hq_path.map Sum.inl_injective, hnot⟩)]
  simp [q', hq_len]

theorem attachChildren_depth_le (Γ : DropoutTree ctx) (ℓ : Γ.V) (hℓ_level : 1 < Γ.level ℓ)
    (N : ℕ) (v' : Γ.V ⊕ Fin N) :
    (attachGraph Γ.graph ℓ N).dist v' (Sum.inl Γ.root) ≤ ctx.net.L - 1 := by
  rcases v' with v | i
  · rw [dist_attachGraph_inl Γ.isTree]
    exact Γ.depth_le v
  · rw [dist_attachGraph_inr Γ.isTree]
    have hlv : 1 < ctx.net.L - Γ.graph.dist ℓ Γ.root := by rwa [← Γ.level_def]
    omega

theorem attach_inl_lv_eq (Γ : DropoutTree ctx) (ℓ : Γ.V) (hℓ_level : 1 < Γ.level ℓ)
    (N : ℕ) (v : Γ.V) :
    Γ.nodeLayerFin v = treeNodeLayerFin ctx.net.L ctx.net.hL
      (attachChildren_depth_le Γ ℓ hℓ_level N) (Sum.inl v) := by
  ext
  rw [Γ.nodeLayerFin_val, Γ.level_def, treeNodeLayerFin_val, dist_attachGraph_inl Γ.isTree]

theorem iIndepFun_measurePreserving_pullback {ι Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    {β : ι → Type*} {mβ : ∀ i, MeasurableSpace (β i)} {X : ∀ i, Ω → β i}
    (hX : iIndepFun X P) {π : Ω' → Ω} (hπ : MeasurePreserving π P' P)
    (hmX : ∀ i, Measurable (X i)) : iIndepFun (fun i ω' ↦ X i (π ω')) P' := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hX ⊢
  intro S sets hsets
  have hm_pre : ∀ i ∈ S, MeasurableSet (X i ⁻¹' sets i) :=
    fun i hi ↦ (hsets i hi).preimage (hmX i)
  have hm_inter : MeasurableSet (⋂ i ∈ S, X i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet hm_pre
  have hinter : (⋂ i ∈ S, (fun ω' ↦ X i (π ω')) ⁻¹' sets i) =
      π ⁻¹' (⋂ i ∈ S, X i ⁻¹' sets i) := by ext ω'; simp
  rw [hinter, ← Measure.map_apply hπ.measurable hm_inter, hπ.map_eq, hX S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  change P (X i ⁻¹' sets i) = P' (π ⁻¹' (X i ⁻¹' sets i))
  rw [← Measure.map_apply hπ.measurable (hm_pre i hi), hπ.map_eq]

theorem iIndepFun_sum_prod {ι₁ ι₂ Ω₁ Ω₂ : Type*}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {β : ι₁ ⊕ ι₂ → Type*} {mβ : ∀ i, MeasurableSpace (β i)}
    {X₁ : ∀ i : ι₁, Ω₁ → β (Sum.inl i)} {X₂ : ∀ j : ι₂, Ω₂ → β (Sum.inr j)}
    (hX₁ : iIndepFun X₁ P₁) (hX₂ : iIndepFun X₂ P₂) :
    iIndepFun (fun (k : ι₁ ⊕ ι₂) (ω : Ω₁ × Ω₂) ↦ match k with
      | Sum.inl i => X₁ i ω.1
      | Sum.inr j => X₂ j ω.2) (P₁.prod P₂) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hX₁ hX₂ ⊢
  intro S sets hsets
  let S₁ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ := S.preimage Sum.inr Sum.inr_injective.injOn
  let X : ∀ k : ι₁ ⊕ ι₂, Ω₁ × Ω₂ → β k := fun k ω ↦ match k with
    | Sum.inl i => X₁ i ω.1
    | Sum.inr j => X₂ j ω.2
  have hinter : (⋂ k ∈ S, X k ⁻¹' sets k) =
      (⋂ i ∈ S₁, X₁ i ⁻¹' sets (Sum.inl i)) ×ˢ (⋂ j ∈ S₂, X₂ j ⁻¹' sets (Sum.inr j)) := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, S₁, S₂, Finset.mem_preimage, X]
    exact ⟨fun h ↦ ⟨fun i hi ↦ h _ hi, fun j hj ↦ h _ hj⟩,
      fun ⟨hA, hB⟩ k hk ↦ match k with | Sum.inl i => hA i hk | Sum.inr j => hB j hk⟩
  change (P₁.prod P₂) (⋂ k ∈ S, X k ⁻¹' sets k) = ∏ k ∈ S, (P₁.prod P₂) (X k ⁻¹' sets k)
  rw [hinter, Measure.prod_prod, hX₁ S₁ fun i hi ↦ hsets _ (Finset.mem_preimage.mp hi),
    hX₂ S₂ fun j hj ↦ hsets _ (Finset.mem_preimage.mp hj),
    show S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S₂.map ⟨Sum.inr, Sum.inr_injective⟩ by
      ext (i | j) <;> simp [S₁, S₂],
    Finset.prod_union (by rw [Finset.disjoint_left]; simp), Finset.prod_map, Finset.prod_map]
  congr 1 <;> simp only [Function.Embedding.coeFn_mk]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show X (Sum.inl i) ⁻¹' sets (Sum.inl i) = (X₁ i ⁻¹' sets (Sum.inl i)) ×ˢ Set.univ by
      ext ω; simp [X], Measure.prod_prod, measure_univ, mul_one]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show X (Sum.inr j) ⁻¹' sets (Sum.inr j) = Set.univ ×ˢ (X₂ j ⁻¹' sets (Sum.inr j)) by
      ext ω; simp [X], Measure.prod_prod, measure_univ, one_mul]

private lemma attachProd_map_eval {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (N : ℕ) (j : Fin N) :
    (P₁.prod (Measure.pi fun _ : Fin N ↦ P₂)).map (fun ω' : Ω₁ × (Fin N → Ω₂) ↦ ω'.2 j) = P₂ := by
  change (P₁.prod (Measure.pi fun _ : Fin N ↦ P₂)).map (Function.eval j ∘ Prod.snd) = P₂
  rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, (measurePreserving_eval (fun _ : Fin N ↦ P₂) j).map_eq]

private lemma identDistrib_pullback_cast {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSpace β]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {π₁ π₂ : Ω₁ → Ω₂}
    (hπ₁ : MeasurePreserving π₁ P₁ P₂) (hπ₂ : MeasurePreserving π₂ P₁ P₂)
    {X₁ X₂ : Ω₂ → α} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hid : IdentDistrib X₁ X₂ P₂ P₂)
    (g : α → β) (hg : Measurable g) :
    IdentDistrib (fun ω ↦ g (X₁ (π₁ ω))) (fun ω ↦ g (X₂ (π₂ ω))) P₁ P₁ :=
  ⟨(hg.comp (hX₁.comp hπ₁.measurable)).aemeasurable,
   (hg.comp (hX₂.comp hπ₂.measurable)).aemeasurable, by
    rw [show (fun ω ↦ g (X₁ (π₁ ω))) = (g ∘ X₁) ∘ π₁ from rfl,
      show (fun ω ↦ g (X₂ (π₂ ω))) = (g ∘ X₂) ∘ π₂ from rfl,
      ← Measure.map_map (hg.comp hX₁) hπ₁.measurable, hπ₁.map_eq,
      ← Measure.map_map (hg.comp hX₂) hπ₂.measurable, hπ₂.map_eq,
      ← Measure.map_map hg hX₁, ← Measure.map_map hg hX₂, hid.map_eq]⟩

theorem attach_inr_inl_absurd (Γ : DropoutTree ctx) (ℓ : Γ.V) (N : ℕ) {i : Fin N} {u : Γ.V}
    (hadj : (attachGraph Γ.graph ℓ N).Adj (Sum.inl u) (Sum.inr i))
    (hdist : (attachGraph Γ.graph ℓ N).dist (Sum.inr i) (Sum.inl Γ.root) + 1 =
      (attachGraph Γ.graph ℓ N).dist (Sum.inl u) (Sum.inl Γ.root)) : False := by
  have hu : u = ℓ := by simpa [attachGraph] using hadj
  rw [dist_attachGraph_inr Γ.isTree, dist_attachGraph_inl Γ.isTree, hu] at hdist
  omega

private lemma attach_not_inr (Γ : DropoutTree ctx) (ℓ : Γ.V) (N : ℕ) {i : Fin N}
    {u' : Γ.V ⊕ Fin N} (h' : (attachGraph Γ.graph ℓ N).Adj u' (Sum.inr i) ∧
      (attachGraph Γ.graph ℓ N).dist (Sum.inr i) (Sum.inl Γ.root) + 1 =
        (attachGraph Γ.graph ℓ N).dist u' (Sum.inl Γ.root)) : False := by
  rcases u' with u | j
  · exact attach_inr_inl_absurd Γ ℓ N h'.1 h'.2
  · exact h'.1

private lemma attach_inl_ell_absurd (Γ : DropoutTree ctx) (ℓ : Γ.V) (hℓ : ℓ ∈ Γ.leaves)
    (N : ℕ) {u : Γ.V} (hadj : (attachGraph Γ.graph ℓ N).Adj (Sum.inl u) (Sum.inl ℓ))
    (hdist : (attachGraph Γ.graph ℓ N).dist (Sum.inl ℓ) (Sum.inl Γ.root) + 1 =
      (attachGraph Γ.graph ℓ N).dist (Sum.inl u) (Sum.inl Γ.root)) : False := by
  have hmem : u ∈ Γ.children ℓ := Γ.mem_children.mpr
    ⟨by simpa [attachGraph] using hadj, by simpa only [dist_attachGraph_inl Γ.isTree] using hdist⟩
  rw [Γ.mem_leaves.mp hℓ] at hmem
  simp at hmem

/-- Edge filter family for `attachChildren` on `Γ.V ⊕ Fin N`. -/
noncomputable def attachChildrenF (Γ : DropoutTree ctx) (ℓ : Γ.V) (hℓ_level : 1 < Γ.level ℓ)
    (N : ℕ) {Ω_new : Type}
    (F_new : Ω_new → Matrix (Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).succ))
      (Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).castSucc)) ℝ)
    (v' u' : Γ.V ⊕ Fin N)
    (h' : (attachGraph Γ.graph ℓ N).Adj u' v' ∧
      (attachGraph Γ.graph ℓ N).dist v' (Sum.inl Γ.root) + 1 =
        (attachGraph Γ.graph ℓ N).dist u' (Sum.inl Γ.root))
    (ω' : Γ.Ω × (Fin N → Ω_new)) :
    Matrix (Fin (ctx.net.dims (treeNodeLayerFin ctx.net.L ctx.net.hL
        (attachChildren_depth_le Γ ℓ hℓ_level N) v').succ))
      (Fin (ctx.net.dims (treeNodeLayerFin ctx.net.L ctx.net.hL
        (attachChildren_depth_le Γ ℓ hℓ_level N) v').castSucc)) ℝ :=
  match v', u', h' with
  | Sum.inl v, Sum.inl u, h' =>
    castDimMat (attach_inl_lv_eq Γ ℓ hℓ_level N v)
      (Γ.F v u ⟨by simpa [attachGraph] using h'.1,
        by simpa only [dist_attachGraph_inl Γ.isTree] using h'.2⟩ ω'.1)
  | Sum.inl v, Sum.inr i, h' =>
    have hv : v = ℓ := by simpa [attachGraph] using h'.1
    castDimMat (by
      ext
      subst hv
      rw [Γ.nodeLayerFin_val, Γ.level_def, treeNodeLayerFin_val,
        dist_attachGraph_inl Γ.isTree] :
      Γ.nodeLayerFin ℓ = treeNodeLayerFin ctx.net.L ctx.net.hL
        (attachChildren_depth_le Γ ℓ hℓ_level N) (Sum.inl v)) (F_new (ω'.2 i))
  | Sum.inr _, Sum.inl _, h' => False.elim (attach_inr_inl_absurd Γ ℓ N h'.1 h'.2)
  | Sum.inr _, Sum.inr _, h' => False.elim h'.1

/-- Attach `N` new leaf children to leaf `ℓ` of `Γ` with i.i.d. filter matrices `F_new` on
`Ω_new`, forming a `μ`-input-copy dropout-tree on `Γ.V ⊕ Fin N` and `Γ.Ω × (Fin N → Ω_new)`. -/
noncomputable def attachChildren (Γ : DropoutTree ctx) (ℓ : Γ.V) (hℓ : ℓ ∈ Γ.leaves)
    (hℓ_level : 1 < Γ.level ℓ) (N : ℕ) (Ω_new : Type) [MeasurableSpace Ω_new]
    (P_new : Measure Ω_new) [IsProbabilityMeasure P_new]
    (F_new : Ω_new → Matrix (Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).succ))
      (Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).castSucc)) ℝ)
    (hF_meas : Measurable F_new) (hF_bin : ∀ ω r c, F_new ω r c = 0 ∨ F_new ω r c = 1)
    (hF_prob : ∀ r c, ctx.β ≤ P_new.real {ω | F_new ω r c = 1}) : DropoutTree ctx where
  V := Γ.V ⊕ Fin N
  graph := attachGraph Γ.graph ℓ N
  isTree := isTree_attachGraph Γ.isTree ℓ N
  root := Sum.inl Γ.root
  depth_le := attachChildren_depth_le Γ ℓ hℓ_level N
  Ω := Γ.Ω × (Fin N → Ω_new)
  P := Γ.P.prod (Measure.pi fun _ ↦ P_new)
  F := attachChildrenF Γ ℓ hℓ_level N F_new
  F_meas v' u' h' := by
    rcases v' with v | i <;> rcases u' with u | j
    · exact (continuous_castMatrix _ _).measurable.comp ((Γ.F_meas v u _).comp measurable_fst)
    · exact (continuous_castMatrix _ _).measurable.comp
        (hF_meas.comp ((measurable_pi_apply j).comp measurable_snd))
    · exact False.elim (attach_inr_inl_absurd Γ ℓ N h'.1 h'.2)
    · exact False.elim h'.1
  F_binary v' u' h' ω' r c := by
    rcases v' with v | i <;> rcases u' with u | j
    · exact Γ.F_binary v u _ ω'.1 _ _
    · exact hF_bin (ω'.2 j) _ _
    · exact False.elim (attach_inr_inl_absurd Γ ℓ N h'.1 h'.2)
    · exact False.elim h'.1
  F_prob_ge v' u' h' r c := by
    rcases v' with v | i <;> rcases u' with u | j
    · have h'₀ : Γ.graph.Adj u v ∧ Γ.graph.dist v Γ.root + 1 = Γ.graph.dist u Γ.root :=
        ⟨by simpa [attachGraph] using h'.1,
          by simpa only [dist_attachGraph_inl Γ.isTree] using h'.2⟩
      have h_lv := attach_inl_lv_eq Γ ℓ hℓ_level N v
      let r₀ : Fin (ctx.net.dims (Γ.nodeLayerFin v).succ) :=
        Fin.cast (congrArg (fun j : Fin ctx.net.L ↦ ctx.net.dims j.succ) h_lv).symm r
      let c₀ : Fin (ctx.net.dims (Γ.nodeLayerFin v).castSucc) :=
        Fin.cast (congrArg (fun j : Fin ctx.net.L ↦ ctx.net.dims j.castSucc) h_lv).symm c
      have hmeas : MeasurableSet {ω : Γ.Ω | Γ.F v u h'₀ ω r₀ c₀ = 1} :=
        (measurableSet_singleton (1 : ℝ)).preimage (Matrix.measurable_apply.comp (Γ.F_meas v u h'₀))
      rw [show {ω' : Γ.Ω × (Fin N → Ω_new) |
          attachChildrenF Γ ℓ hℓ_level N F_new (Sum.inl v) (Sum.inl u) h' ω' r c = 1} =
          Prod.fst ⁻¹' {ω : Γ.Ω | Γ.F v u h'₀ ω r₀ c₀ = 1} from rfl,
        measureReal_def, ← Measure.map_apply measurable_fst hmeas,
        Measure.map_fst_prod, measure_univ, one_smul]
      exact Γ.F_prob_ge v u h'₀ r₀ c₀
    · have hv : v = ℓ := by simpa [attachGraph] using h'.1
      subst v
      have h_lv := attach_inl_lv_eq Γ ℓ hℓ_level N ℓ
      let r₀ : Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).succ) :=
        Fin.cast (congrArg (fun j : Fin ctx.net.L ↦ ctx.net.dims j.succ) h_lv).symm r
      let c₀ : Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).castSucc) :=
        Fin.cast (congrArg (fun j : Fin ctx.net.L ↦ ctx.net.dims j.castSucc) h_lv).symm c
      have hmeas : MeasurableSet {ω : Ω_new | F_new ω r₀ c₀ = 1} :=
        (measurableSet_singleton (1 : ℝ)).preimage (Matrix.measurable_apply.comp hF_meas)
      have hm_proj : Measurable (fun ω' : Γ.Ω × (Fin N → Ω_new) ↦ ω'.2 j) :=
        (measurable_pi_apply j).comp measurable_snd
      rw [show {ω' : Γ.Ω × (Fin N → Ω_new) |
          attachChildrenF Γ ℓ hℓ_level N F_new (Sum.inl ℓ) (Sum.inr j) h' ω' r c = 1} =
          (fun ω' : Γ.Ω × (Fin N → Ω_new) ↦ ω'.2 j) ⁻¹' {ω : Ω_new | F_new ω r₀ c₀ = 1} from rfl,
        measureReal_def, ← Measure.map_apply hm_proj hmeas, attachProd_map_eval]
      exact hF_prob r₀ c₀
    · exact False.elim (attach_inr_inl_absurd Γ ℓ N h'.1 h'.2)
    · exact False.elim h'.1
  children_indep v' := by
    rcases v' with v | i
    · have h_lv := attach_inl_lv_eq Γ ℓ hℓ_level N v
      by_cases hvℓ : v = ℓ
      · subst v
        let idx : {u' : Γ.V ⊕ Fin N // (attachGraph Γ.graph ℓ N).Adj u' (Sum.inl ℓ) ∧
            (attachGraph Γ.graph ℓ N).dist (Sum.inl ℓ) (Sum.inl Γ.root) + 1 =
            (attachGraph Γ.graph ℓ N).dist u' (Sum.inl Γ.root)} → Fin N := fun
          | ⟨Sum.inr j, _⟩ => j
          | ⟨Sum.inl _, h'⟩ => False.elim (attach_inl_ell_absurd Γ ℓ hℓ N h'.1 h'.2)
        have hinj : Function.Injective idx := by
          rintro ⟨u₁ | j₁, h₁⟩ ⟨u₂ | j₂, h₂⟩ heq
          · exact False.elim (attach_inl_ell_absurd Γ ℓ hℓ N h₁.1 h₁.2)
          · exact False.elim (attach_inl_ell_absurd Γ ℓ hℓ N h₁.1 h₁.2)
          · exact False.elim (attach_inl_ell_absurd Γ ℓ hℓ N h₂.1 h₂.2)
          · simp_all [idx]
        have hpi := iIndepFun_measurePreserving_pullback
          (iIndepFun_pi (μ := fun _ : Fin N ↦ P_new) (fun _ ↦ hF_meas.aemeasurable))
          (measurePreserving_snd (μ := Γ.P) (ν := Measure.pi fun _ : Fin N ↦ P_new))
          (fun _ ↦ hF_meas.comp (measurable_pi_apply _))
        rw [show (fun u' ω' ↦ attachChildrenF Γ ℓ hℓ_level N F_new (Sum.inl ℓ) u'.1 u'.2 ω') =
            fun u' ω' ↦ castDimMat h_lv (F_new (ω'.2 (idx u'))) by
          funext x ω'
          rcases x with ⟨u' | j, h'⟩
          · exact False.elim (attach_inl_ell_absurd Γ ℓ hℓ N h'.1 h'.2)
          · ext r c; rfl]
        exact (hpi.precomp hinj).comp (fun _ ↦ castDimMat h_lv)
          (fun _ ↦ (continuous_castMatrix _ _).measurable)
      · let idx : {u' : Γ.V ⊕ Fin N // (attachGraph Γ.graph ℓ N).Adj u' (Sum.inl v) ∧
            (attachGraph Γ.graph ℓ N).dist (Sum.inl v) (Sum.inl Γ.root) + 1 =
            (attachGraph Γ.graph ℓ N).dist u' (Sum.inl Γ.root)} →
            {u : Γ.V // Γ.graph.Adj u v ∧ Γ.graph.dist v Γ.root + 1 = Γ.graph.dist u Γ.root} :=
          fun
          | ⟨Sum.inl u, h'⟩ => ⟨u, by simpa [attachGraph] using h'.1,
              by simpa only [dist_attachGraph_inl Γ.isTree] using h'.2⟩
          | ⟨Sum.inr _, h'⟩ => False.elim (hvℓ (by simpa [attachGraph] using h'.1))
        have hinj : Function.Injective idx := by
          rintro ⟨u₁ | j₁, h₁⟩ ⟨u₂ | j₂, h₂⟩ heq
          · simp only [idx, Subtype.mk.injEq] at heq
            subst heq
            rfl
          · exact False.elim (hvℓ (by simpa [attachGraph] using h₂.1))
          · exact False.elim (hvℓ (by simpa [attachGraph] using h₁.1))
          · exact False.elim (hvℓ (by simpa [attachGraph] using h₁.1))
        rw [show (fun u' ω' ↦ attachChildrenF Γ ℓ hℓ_level N F_new (Sum.inl v) u'.1 u'.2 ω') =
            fun u' ω' ↦ castDimMat h_lv (Γ.F v (idx u').1 (idx u').2 ω'.1) by
          funext x ω'
          rcases x with ⟨u' | j, h'⟩
          · ext r c; rfl
          · exact False.elim (hvℓ (by simpa [attachGraph] using h'.1))]
        exact ((iIndepFun_measurePreserving_pullback (Γ.children_indep v)
          measurePreserving_fst (fun u ↦ Γ.F_meas v u.1 u.2)).precomp hinj).comp
          (fun _ ↦ castDimMat h_lv) (fun _ ↦ (continuous_castMatrix _ _).measurable)
    · have : Subsingleton {u' : Γ.V ⊕ Fin N // (attachGraph Γ.graph ℓ N).Adj u' (Sum.inr i) ∧
          (attachGraph Γ.graph ℓ N).dist (Sum.inr i) (Sum.inl Γ.root) + 1 =
          (attachGraph Γ.graph ℓ N).dist u' (Sum.inl Γ.root)} :=
        ⟨fun ⟨_, h'⟩ _ ↦ False.elim (attach_not_inr Γ ℓ N h')⟩
      exact iIndepFun.of_subsingleton
  children_ident v' u₁' u₂' h₁' h₂' := by
    rcases v' with v | i
    · have h_lv := attach_inl_lv_eq Γ ℓ hℓ_level N v
      rcases u₁' with u₁ | j₁ <;> rcases u₂' with u₂ | j₂
      · exact identDistrib_pullback_cast
          (measurePreserving_fst (μ := Γ.P) (ν := Measure.pi fun _ : Fin N ↦ P_new))
          (measurePreserving_fst (μ := Γ.P) (ν := Measure.pi fun _ : Fin N ↦ P_new))
          (Γ.F_meas v u₁ _) (Γ.F_meas v u₂ _) (Γ.children_ident v u₁ u₂ _ _)
          (castDimMat h_lv) (continuous_castMatrix _ _).measurable
      · have hv : v = ℓ := by simpa [attachGraph] using h₂'.1
        subst v
        exact False.elim (attach_inl_ell_absurd Γ ℓ hℓ N h₁'.1 h₁'.2)
      · have hv : v = ℓ := by simpa [attachGraph] using h₁'.1
        subst v
        exact False.elim (attach_inl_ell_absurd Γ ℓ hℓ N h₂'.1 h₂'.2)
      · have hv : v = ℓ := by simpa [attachGraph] using h₁'.1
        subst v
        have h_lvℓ := attach_inl_lv_eq Γ ℓ hℓ_level N ℓ
        exact identDistrib_pullback_cast
          ⟨(measurable_pi_apply j₁).comp measurable_snd, attachProd_map_eval Γ.P P_new N j₁⟩
          ⟨(measurable_pi_apply j₂).comp measurable_snd, attachProd_map_eval Γ.P P_new N j₂⟩
          hF_meas hF_meas (IdentDistrib.refl hF_meas.aemeasurable)
          (castDimMat h_lvℓ) (continuous_castMatrix _ _).measurable
    · exact False.elim (attach_not_inr Γ ℓ N h₁')

section AttachLemmas

variable {Γ : DropoutTree ctx} {ℓ : Γ.V} {hℓ : ℓ ∈ Γ.leaves} {hℓ_level : 1 < Γ.level ℓ}
  {N : ℕ} {Ω_new : Type} [MeasurableSpace Ω_new] {P_new : Measure Ω_new}
  [IsProbabilityMeasure P_new]
  {F_new : Ω_new → Matrix (Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).succ))
    (Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).castSucc)) ℝ}
  {hF_meas : Measurable F_new} {hF_bin : ∀ ω r c, F_new ω r c = 0 ∨ F_new ω r c = 1}
  {hF_prob : ∀ r c, ctx.β ≤ P_new.real {ω | F_new ω r c = 1}}

local notation "Γ'" => attachChildren Γ ℓ hℓ hℓ_level N Ω_new P_new F_new hF_meas hF_bin hF_prob

theorem attachChildren_root : (Γ').root = Sum.inl Γ.root := rfl

theorem attachChildren_Omega_def : (Γ').Ω = (Γ.Ω × (Fin N → Ω_new)) := rfl

theorem attachChildren_P_def : (Γ').P = Γ.P.prod (Measure.pi fun _ ↦ P_new) := rfl

theorem attachChildren_level_inl (v : Γ.V) : (Γ').level (Sum.inl v) = Γ.level v := by
  have h1 : (Γ').level (Sum.inl v) =
      ctx.net.L - (attachGraph Γ.graph ℓ N).dist (Sum.inl v) (Sum.inl Γ.root) :=
    (Γ').level_def (Sum.inl v)
  rw [h1, Γ.level_def, dist_attachGraph_inl Γ.isTree]

theorem attachChildren_F_inl_inr (j : Fin N)
    (h' : (Γ').graph.Adj (Sum.inr j) (Sum.inl ℓ) ∧
      (Γ').graph.dist (Sum.inl ℓ) (Γ').root + 1 = (Γ').graph.dist (Sum.inr j) (Γ').root)
    (ω' : (Γ').Ω)
    (r : Fin (ctx.net.dims ((Γ').nodeLayerFin (Sum.inl ℓ)).succ))
    (c : Fin (ctx.net.dims ((Γ').nodeLayerFin (Sum.inl ℓ)).castSucc)) :
    (Γ').F (Sum.inl ℓ) (Sum.inr j) h' ω' r c =
      F_new (ω'.2 j)
        (Fin.cast (congrArg (fun k : Fin ctx.net.L ↦ ctx.net.dims k.succ)
          (nodeLayerFin_eq_of_level_eq (attachChildren_level_inl ℓ))) r)
        (Fin.cast (congrArg (fun k : Fin ctx.net.L ↦ ctx.net.dims k.castSucc)
          (nodeLayerFin_eq_of_level_eq (attachChildren_level_inl ℓ))) c) := rfl

theorem attachChildren_level_inr (i : Fin N) : (Γ').level (Sum.inr i) = Γ.level ℓ - 1 := by
  have h1 : (Γ').level (Sum.inr i) =
      ctx.net.L - (attachGraph Γ.graph ℓ N).dist (Sum.inr i) (Sum.inl Γ.root) :=
    (Γ').level_def (Sum.inr i)
  rw [h1, dist_attachGraph_inr Γ.isTree, Γ.level_def]
  have := Γ.depth_le ℓ
  have hlv : 1 < ctx.net.L - Γ.graph.dist ℓ Γ.root := by rwa [← Γ.level_def]
  omega

private lemma attachChildren_mem_children_iff (y x : Γ.V ⊕ Fin N) :
    x ∈ (Γ').children y ↔
      (attachGraph Γ.graph ℓ N).Adj x y ∧
        (attachGraph Γ.graph ℓ N).dist y (Sum.inl Γ.root) + 1 =
          (attachGraph Γ.graph ℓ N).dist x (Sum.inl Γ.root) :=
  (Γ').mem_children

theorem attachChildren_children_inl_ne {v : Γ.V} (hv : v ≠ ℓ) :
    (Γ').children (Sum.inl v) = (Γ.children v).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  refine Finset.ext (α := Γ.V ⊕ Fin N) fun x ↦ (attachChildren_mem_children_iff _ _).trans ?_
  rw [Finset.mem_map]
  rcases x with u | j
  · rw [dist_attachGraph_inl Γ.isTree, dist_attachGraph_inl Γ.isTree]
    simp [attachGraph]
  · rw [dist_attachGraph_inl Γ.isTree, dist_attachGraph_inr Γ.isTree]
    simp only [attachGraph, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
      iff_false]
    exact fun h ↦ hv h.1

theorem attachChildren_children_inl_eq :
    (Γ').children (Sum.inl ℓ) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
  refine Finset.ext (α := Γ.V ⊕ Fin N) fun x ↦ (attachChildren_mem_children_iff _ _).trans ?_
  rw [Finset.mem_map]
  rcases x with u | j
  · simp only [Finset.mem_univ, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
      exists_false, iff_false]
    exact fun h ↦ attach_inl_ell_absurd Γ ℓ hℓ N h.1 h.2
  · rw [dist_attachGraph_inl Γ.isTree, dist_attachGraph_inr Γ.isTree]
    simp [attachGraph]

theorem attachChildren_children_inr (i : Fin N) : (Γ').children (Sum.inr i) = ∅ := by
  refine Finset.ext (α := Γ.V ⊕ Fin N) fun x ↦ (attachChildren_mem_children_iff _ _).trans ?_
  refine ⟨fun h ↦ False.elim ?_, fun hx ↦ (Finset.notMem_empty x hx).elim⟩
  rcases x with u | j
  · exact attach_inr_inl_absurd Γ ℓ N h.1 h.2
  · exact h.1

private lemma attachChildren_notMem_leaves_inl (hN : 0 < N) : Sum.inl ℓ ∉ (Γ').leaves := by
  intro hmem
  have h_eq : (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Γ.V ⊕ Fin N)) = ∅ :=
    attachChildren_children_inl_eq.symm.trans ((DropoutTree.mem_leaves _).mp hmem)
  have hc := congrArg Finset.card h_eq
  simp only [Finset.card_map, Finset.card_fin] at hc
  exact hN.ne' hc

private lemma attachChildren_mem_leaves_inl_ne {v : Γ.V} (hv : v ≠ ℓ) :
    Sum.inl v ∈ (Γ').leaves ↔ v ∈ Γ.leaves := by
  let T := Γ'
  have hml : (Sum.inl v : T.V) ∈ T.leaves ↔ T.children (Sum.inl v) = ∅ := T.mem_leaves
  have hch : T.children (Sum.inl v) = (Γ.children v).map ⟨Sum.inl, Sum.inl_injective⟩ :=
    attachChildren_children_inl_ne hv
  exact hml.trans ((congrArg (· = (∅ : Finset (Γ.V ⊕ Fin N))) hch).to_iff.trans
    (Finset.map_eq_empty.trans (@DropoutTree.mem_leaves _ _ Γ v).symm))

private lemma attachChildren_hasLaw_new (j : Fin N)
    (hmem : (Sum.inr j : (Γ').V) ∈ (Γ').children (Sum.inl ℓ)) :
    HasLaw (fun ω' ↦ castDimMat (nodeLayerFin_eq_of_level_eq (attachChildren_level_inl ℓ))
      ((Γ').F (Sum.inl ℓ) (Sum.inr j) ((@DropoutTree.mem_children _ _ _ _ _).mp hmem) ω'))
      (P_new.map F_new) (Γ').P := by
  let T := Γ'
  refine ⟨((continuous_castMatrix _ _).measurable.comp (DropoutTree.F_meas _ _ _ _)).aemeasurable,
    ?_⟩
  have h_eq : (fun ω' : T.Ω ↦ castDimMat (nodeLayerFin_eq_of_level_eq (attachChildren_level_inl ℓ))
      (T.F (Sum.inl ℓ) (Sum.inr j) ((T.mem_children).mp hmem) ω')) =
      fun ω' : Γ.Ω × (Fin N → Ω_new) ↦ F_new (ω'.2 j) := by funext ω'; ext r c; rfl
  change (Γ.P.prod (Measure.pi fun _ ↦ P_new)).map _ = P_new.map F_new
  rw [h_eq]
  change (Γ.P.prod (Measure.pi fun _ ↦ P_new)).map
    (F_new ∘ fun ω' : Γ.Ω × (Fin N → Ω_new) ↦ ω'.2 j) = P_new.map F_new
  rw [← Measure.map_map hF_meas ((measurable_pi_apply j).comp measurable_snd), attachProd_map_eval]

/-- `attachChildren` produces a `μ`-input-copy of `Γ` of size `N` at leaf `ℓ`, where
`μ = P_new.map F_new`. -/
theorem attachChildren_isMuInputCopy : IsMuInputCopy Γ Γ' ℓ (P_new.map F_new) N := by
  let T := Γ'
  have hch : T.children (Sum.inl ℓ) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ :=
    attachChildren_children_inl_eq
  refine ⟨{
    hℓ := hℓ
    hℓ_level := hℓ_level
    ι := ⟨Sum.inl, Sum.inl_injective⟩
    π := Prod.fst
    hroot := rfl
    hπ := measurePreserving_fst
    hlevel := attachChildren_level_inl
    hchildren := fun _ hv ↦ attachChildren_children_inl_ne hv
    hsize := (congrArg (@Finset.card (Γ.V ⊕ Fin N)) hch).trans (by simp)
    hℓ_children_leaves := fun u' hu' ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp (Eq.mp (congrArg ((u' : Γ.V ⊕ Fin N) ∈ ·) hch) hu')
      have hml : (Sum.inr i : T.V) ∈ T.leaves ↔ T.children (Sum.inr i) = ∅ := T.mem_leaves
      exact Eq.mp (congrArg (· ∈ T.leaves) hi) (hml.mpr (attachChildren_children_inr i))
    hF_old := fun _ _ _ _ _ ↦ rfl
    hF_new := fun u' hu' ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp (Eq.mp (congrArg ((u' : Γ.V ⊕ Fin N) ∈ ·) hch) hu')
      have hj' : (Sum.inr j : T.V) = u' := hj
      subst hj'
      exact attachChildren_hasLaw_new j hu'
  }⟩

theorem attachChildren_allEdgesIndep (hΓ : Γ.AllEdgesIndep) : (Γ').AllEdgesIndep := by
  let T := Γ'
  rw [Γ.allEdgesIndep_iff] at hΓ
  rw [T.allEdgesIndep_iff]
  let idx : T.Edge → Γ.Edge ⊕ Fin N := fun
    | ⟨(Sum.inl v, Sum.inl u), h'⟩ => Sum.inl ⟨(v, u),
        ⟨by simpa [T, attachChildren, attachGraph] using h'.1,
         by simpa only [T, attachChildren, dist_attachGraph_inl Γ.isTree] using h'.2⟩⟩
    | ⟨(Sum.inl _, Sum.inr j), _⟩ => Sum.inr j
    | ⟨(Sum.inr _, Sum.inl _), h'⟩ => False.elim (attach_inr_inl_absurd Γ ℓ N h'.1 h'.2)
    | ⟨(Sum.inr _, Sum.inr _), h'⟩ => False.elim h'.1
  have hinj : Function.Injective idx := by
    rintro ⟨⟨v₁ | i₁, u₁⟩, h₁⟩ ⟨⟨v₂ | i₂, u₂⟩, h₂⟩ heq
    · rcases u₁ with u₁ | j₁ <;> rcases u₂ with u₂ | j₂
      · simp only [idx, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        rfl
      · simp [idx] at heq
      · simp [idx] at heq
      · simp only [idx, Sum.inr.injEq] at heq
        subst heq
        have hv₁ : v₁ = ℓ := by simpa [T, attachChildren, attachGraph] using h₁.1
        have hv₂ : v₂ = ℓ := by simpa [T, attachChildren, attachGraph] using h₂.1
        subst hv₁ hv₂
        rfl
    · exact False.elim (attach_not_inr Γ ℓ N h₂)
    · exact False.elim (attach_not_inr Γ ℓ N h₁)
    · exact False.elim (attach_not_inr Γ ℓ N h₁)
  let β_t : Γ.Edge ⊕ Fin N → Type := fun
    | Sum.inl e => Matrix (Fin (ctx.net.dims (Γ.nodeLayerFin e.1.1).succ))
        (Fin (ctx.net.dims (Γ.nodeLayerFin e.1.1).castSucc)) ℝ
    | Sum.inr _ => Matrix (Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).succ))
        (Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).castSucc)) ℝ
  let mβ : ∀ i, MeasurableSpace (β_t i) := fun
    | Sum.inl _ => Matrix.instMeasurableSpace
    | Sum.inr _ => Matrix.instMeasurableSpace
  have hsum := @iIndepFun_sum_prod _ _ _ _ _ _ _ _ _ _ β_t mβ _ _ hΓ
    (iIndepFun_pi (μ := fun _ : Fin N ↦ P_new) fun _ ↦ hF_meas.aemeasurable)
  let cast_e : ∀ (e' : T.Edge), β_t (idx e') →
      Matrix (Fin (ctx.net.dims (T.nodeLayerFin e'.1.1).succ))
        (Fin (ctx.net.dims (T.nodeLayerFin e'.1.1).castSucc)) ℝ := fun
    | ⟨(Sum.inl v, Sum.inl _), _⟩ =>
        castDimMat (nodeLayerFin_eq_of_level_eq (attachChildren_level_inl v).symm)
    | ⟨(Sum.inl v, Sum.inr _), h'⟩ => castDimMat (nodeLayerFin_eq_of_level_eq (by
        have hv : v = ℓ := by simpa [T, attachChildren, attachGraph] using h'.1
        rw [attachChildren_level_inl, hv]))
    | ⟨(Sum.inr _, Sum.inl _), h'⟩ => False.elim (attach_inr_inl_absurd Γ ℓ N h'.1 h'.2)
    | ⟨(Sum.inr _, Sum.inr _), h'⟩ => False.elim h'.1
  have hcast_meas : ∀ e', Measurable (cast_e e') := fun e' ↦ by
    rcases e' with ⟨⟨_ | _, _ | _⟩, h'⟩
    · exact (continuous_castMatrix _ _).measurable
    · exact (continuous_castMatrix _ _).measurable
    · exact False.elim (attach_inr_inl_absurd Γ ℓ N h'.1 h'.2)
    · exact False.elim h'.1
  change iIndepFun (fun (e' : T.Edge) ω' ↦ T.F e'.1.1 e'.1.2 e'.2 ω')
    (Γ.P.prod (Measure.pi fun _ ↦ P_new))
  refine Eq.mp (congrArg (fun f ↦ iIndepFun f (Γ.P.prod (Measure.pi fun _ ↦ P_new))) ?_)
    ((hsum.precomp hinj).comp cast_e hcast_meas)
  funext e' ω'
  rcases e' with ⟨⟨_ | _, _ | _⟩, h'⟩
  · ext r c; rfl
  · ext r c; rfl
  · exact False.elim (attach_inr_inl_absurd Γ ℓ N h'.1 h'.2)
  · exact False.elim h'.1

end AttachLemmas

private lemma hasLaw_castDimMat_pullback {net : FeedforwardNet d}
    {Ω' Ω₀ : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω₀] {P' : Measure Ω'} {P₀ : Measure Ω₀}
    {Ω_fam : Fin net.L → Type} [∀ j, MeasurableSpace (Ω_fam j)] {P_fam : ∀ j, Measure (Ω_fam j)}
    {F_fam : ∀ j : Fin net.L, Ω_fam j →
      Matrix (Fin (net.dims j.succ)) (Fin (net.dims j.castSucc)) ℝ}
    {j₁ j₂ : Fin net.L} (hj : j₁ = j₂) {π : Ω' → Ω₀} (hπ : MeasurePreserving π P' P₀)
    {X : Ω₀ → Matrix (Fin (net.dims j₁.succ)) (Fin (net.dims j₁.castSucc)) ℝ}
    (hX_meas : Measurable X) (hX_law : HasLaw X ((P_fam j₁).map (F_fam j₁)) P₀) :
    HasLaw (fun ω' ↦ castDimMat hj (X (π ω'))) ((P_fam j₂).map (F_fam j₂)) P' := by
  have hm : Measurable (castDimMat hj) := (continuous_castMatrix _ _).measurable
  refine ⟨(hm.comp (hX_meas.comp hπ.measurable)).aemeasurable, ?_⟩
  rw [show (fun ω' ↦ castDimMat hj (X (π ω'))) = (castDimMat hj ∘ X) ∘ π from rfl,
    ← Measure.map_map (hm.comp hX_meas) hπ.measurable, hπ.map_eq,
    ← Measure.map_map hm hX_meas, hX_law.map_eq]
  subst hj
  rw [show castDimMat (rfl : j₁ = j₁) = id from funext fun _ ↦ castMatrix_rfl _ _ _,
    Measure.map_id]

private def TreeLawAp (ctx : FilteredBaseNet d) (R_seq : Fin (ctx.net.L + 1) → ℝ) (ε : ℝ)
    (Ω_fam : Fin ctx.net.L → Type) [∀ j, MeasurableSpace (Ω_fam j)]
    (P_fam : ∀ j, Measure (Ω_fam j))
    (F_fam : ∀ j : Fin ctx.net.L, Ω_fam j →
      Matrix (Fin (ctx.net.dims j.succ)) (Fin (ctx.net.dims j.castSucc)) ℝ)
    (Γ : DropoutTree ctx) : Prop :=
  Γ.AllEdgesIndep ∧ (∀ v u h, HasLaw (Γ.F v u h)
    ((P_fam (Γ.nodeLayerFin v)).map (F_fam (Γ.nodeLayerFin v))) Γ.P) ∧
    (∃ δ > 0, ApProp Γ R_seq δ ε)

private lemma attach_step_at_leaf (ctx : FilteredBaseNet d)
    {R_seq : Fin (ctx.net.L + 1) → ℝ} (hR : ValidRadii ctx R_seq) {ε : ℝ} (hε : 0 < ε)
    (Ω_fam : Fin ctx.net.L → Type) [∀ j, MeasurableSpace (Ω_fam j)]
    (P_fam : ∀ j, Measure (Ω_fam j)) [hP_fam : ∀ j, IsProbabilityMeasure (P_fam j)]
    (F_fam : ∀ j : Fin ctx.net.L, Ω_fam j → Matrix (Fin (ctx.net.dims j.succ))
      (Fin (ctx.net.dims j.castSucc)) ℝ)
    (hF_meas : ∀ j, Measurable (F_fam j))
    (hF_bin : ∀ j ω r c, F_fam j ω r c = 0 ∨ F_fam j ω r c = 1)
    (hF_prob : ∀ j r c, ctx.β ≤ (P_fam j).real {ω | F_fam j ω r c = 1})
    {k c : ℕ} (Γ : DropoutTree ctx) (hInv : TreeLawAp ctx R_seq ε Ω_fam P_fam F_fam Γ)
    (hlev : ∀ v ∈ Γ.leaves, Γ.level v ≤ k + 2)
    (hcard : (Γ.leaves.filter fun v ↦ Γ.level v = k + 2).card ≤ c + 1)
    {ℓ : Γ.V} (hℓ_leaf : ℓ ∈ Γ.leaves) (hℓ_lv : Γ.level ℓ = k + 2) :
    ∃ (Γ' : DropoutTree ctx), TreeLawAp ctx R_seq ε Ω_fam P_fam F_fam Γ' ∧
      (∀ v' ∈ Γ'.leaves, Γ'.level v' ≤ k + 2) ∧
      (Γ'.leaves.filter fun v' ↦ Γ'.level v' = k + 2).card ≤ c := by
  rcases hInv with ⟨hInd, hLaw, δ, hδ, hap⟩
  have hℓ_gt : 1 < Γ.level ℓ := by omega
  let j₀ := Γ.nodeLayerFin ℓ
  let μ := (P_fam j₀).map (F_fam j₀)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hF_meas j₀).aemeasurable).mpr (hP_fam j₀)
  have hμ_bin : ∀ᵐ A ∂μ, ∀ r c, A r c = 0 ∨ A r c = 1 :=
    (ae_map_iff (hF_meas j₀).aemeasurable (by
      rw [show {A : Matrix _ _ ℝ | ∀ r c, A r c = 0 ∨ A r c = 1} =
        ⋂ r, ⋂ c, ({A | A r c = 0} ∪ {A | A r c = 1}) by ext; simp]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        ((measurableSet_singleton 0).preimage Matrix.measurable_apply).union
          ((measurableSet_singleton 1).preimage Matrix.measurable_apply))).mpr
      (Eventually.of_forall fun ω r c ↦ hF_bin j₀ ω r c)
  have hμ_prob : ∀ r c, ctx.β ≤ μ.real {A | A r c = 1} := fun r c ↦ by
    have hS : MeasurableSet {A : Matrix (Fin (ctx.net.dims j₀.succ))
        (Fin (ctx.net.dims j₀.castSucc)) ℝ | A r c = 1} :=
      (measurableSet_singleton (1 : ℝ)).preimage Matrix.measurable_apply
    rw [measureReal_def, Measure.map_apply (hF_meas j₀) hS]
    exact hF_prob j₀ r c
  obtain ⟨N₀, hN₀⟩ := lem_propprob_inheritance hR Γ ℓ hℓ_leaf hℓ_gt μ hμ_bin hμ_prob hδ hε hap
  let N := max N₀ 1
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  let Γ' := attachChildren Γ ℓ hℓ_leaf hℓ_gt N (Ω_fam j₀) (P_fam j₀) (F_fam j₀)
    (hF_meas j₀) (hF_bin j₀) (hF_prob j₀)
  obtain ⟨δ', hδ', hap'⟩ := hN₀ N (le_max_left _ _) Γ' attachChildren_isMuInputCopy
  have hInd' : Γ'.AllEdgesIndep := attachChildren_allEdgesIndep hInd
  have h_lv_inl : ∀ v, Γ'.level (Sum.inl v) = Γ.level v := attachChildren_level_inl
  have h_lv_inr : ∀ i, Γ'.level (Sum.inr i) = Γ.level ℓ - 1 := attachChildren_level_inr
  have h_not_leaf : Sum.inl ℓ ∉ Γ'.leaves := attachChildren_notMem_leaves_inl hN_pos
  have hLaw' : ∀ v' u' h', HasLaw (Γ'.F v' u' h')
      ((P_fam (Γ'.nodeLayerFin v')).map (F_fam (Γ'.nodeLayerFin v'))) Γ'.P := by
    intro v' u' h'
    dsimp only [Γ'] at v' u' h' ⊢
    rcases v' with v | i <;> rcases u' with u | j
    · exact hasLaw_castDimMat_pullback (nodeLayerFin_eq_of_level_eq (h_lv_inl v).symm)
        measurePreserving_fst (Γ.F_meas v u _) (hLaw v u _)
    · have hv : v = ℓ := by simpa [attachChildren, attachGraph] using h'.1
      subst v
      exact hasLaw_castDimMat_pullback (nodeLayerFin_eq_of_level_eq (h_lv_inl ℓ).symm)
        ⟨(measurable_pi_apply j).comp measurable_snd, attachProd_map_eval Γ.P (P_fam j₀) N j⟩
        (hF_meas j₀) ⟨(hF_meas j₀).aemeasurable, rfl⟩
    · exact False.elim (attach_inr_inl_absurd Γ ℓ N h'.1 h'.2)
    · exact False.elim h'.1
  have hlev' : ∀ v' ∈ Γ'.leaves, Γ'.level v' ≤ k + 2 := by
    intro v' hv'
    dsimp only [Γ'] at v' hv' ⊢
    rcases v' with v | i
    · by_cases hv : v = ℓ
      · subst v
        exact False.elim (h_not_leaf hv')
      · rw [h_lv_inl v]
        exact hlev v ((attachChildren_mem_leaves_inl_ne hv).mp hv')
    · rw [h_lv_inr i]
      omega
  have hfilt_sub : (Γ'.leaves.filter fun v' ↦ Γ'.level v' = k + 2) ⊆
      ((Γ.leaves.filter fun v ↦ Γ.level v = k + 2).erase ℓ).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    intro v' hv'
    dsimp only [Γ'] at v' hv'
    rw [Finset.mem_filter] at hv'
    rcases v' with v | i
    · have hv : v ≠ ℓ := fun heq ↦ by subst v; exact h_not_leaf hv'.1
      have hv_leaf : v ∈ Γ.leaves := (attachChildren_mem_leaves_inl_ne hv).mp hv'.1
      rw [h_lv_inl v] at hv'
      exact Finset.mem_map.mpr
        ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_filter.mpr ⟨hv_leaf, hv'.2⟩⟩, rfl⟩
    · rw [h_lv_inr i] at hv'
      omega
  have hcard' : (Γ'.leaves.filter fun v' ↦ Γ'.level v' = k + 2).card ≤ c := by
    have hle := Finset.card_le_card hfilt_sub
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hℓ_leaf, hℓ_lv⟩)] at hle
    omega
  exact ⟨Γ', ⟨hInd', hLaw', δ', hδ', hap'⟩, hlev', hcard'⟩

/-- Inductive existence of a full dropout-tree satisfying `ApProp` and `AllEdgesIndep` from any
layerwise family of valid `{0, 1}` filter distributions. -/
theorem exists_fullDropoutTree_apProp_of_family (ctx : FilteredBaseNet d)
    {R_seq : Fin (ctx.net.L + 1) → ℝ} (hR : ValidRadii ctx R_seq) {ε : ℝ} (hε : 0 < ε)
    (Ω_fam : Fin ctx.net.L → Type) [m_fam : ∀ j, MeasurableSpace (Ω_fam j)]
    (P_fam : ∀ j, Measure (Ω_fam j)) [hP_fam : ∀ j, IsProbabilityMeasure (P_fam j)]
    (F_fam : ∀ j : Fin ctx.net.L, Ω_fam j → Matrix (Fin (ctx.net.dims j.succ))
      (Fin (ctx.net.dims j.castSucc)) ℝ)
    (hF_meas : ∀ j, Measurable (F_fam j))
    (hF_bin : ∀ j ω r c, F_fam j ω r c = 0 ∨ F_fam j ω r c = 1)
    (hF_prob : ∀ j r c, ctx.β ≤ (P_fam j).real {ω | F_fam j ω r c = 1}) :
    ∃ (Γ : DropoutTree ctx), Γ.IsFull ∧ Γ.AllEdgesIndep ∧
      (∀ v u h, HasLaw (Γ.F v u h) ((P_fam (Γ.nodeLayerFin v)).map (F_fam (Γ.nodeLayerFin v)))
        Γ.P) ∧ ∃ δ > 0, ApProp Γ R_seq δ ε := by
  have hstep : ∀ (k : ℕ) (Γ : DropoutTree ctx),
      TreeLawAp ctx R_seq ε Ω_fam P_fam F_fam Γ → (∀ v ∈ Γ.leaves, Γ.level v ≤ k + 1) →
      ∃ (Γ' : DropoutTree ctx), Γ'.IsFull ∧ TreeLawAp ctx R_seq ε Ω_fam P_fam F_fam Γ' := by
    intro k
    induction k with
    | zero =>
      intro Γ hInv hlev
      exact ⟨Γ, fun ℓ hℓ ↦ le_antisymm (hlev ℓ hℓ) (Γ.one_le_level ℓ), hInv⟩
    | succ k ih =>
      have hinner : ∀ (c : ℕ) (Γ : DropoutTree ctx),
          TreeLawAp ctx R_seq ε Ω_fam P_fam F_fam Γ →
          (∀ v ∈ Γ.leaves, Γ.level v ≤ k + 2) →
          (Γ.leaves.filter fun v ↦ Γ.level v = k + 2).card ≤ c →
          ∃ (Γ' : DropoutTree ctx), Γ'.IsFull ∧ TreeLawAp ctx R_seq ε Ω_fam P_fam F_fam Γ' := by
        intro c
        induction c with
        | zero =>
          intro Γ hInv hlev hcard
          rw [Nat.le_zero, Finset.card_eq_zero] at hcard
          exact ih Γ hInv fun v hv ↦ by
            have hne : Γ.level v ≠ k + 2 :=
              fun heq ↦ Finset.notMem_empty v (hcard ▸ Finset.mem_filter.mpr ⟨hv, heq⟩)
            have := hlev v hv
            omega
        | succ c ih_c =>
          intro Γ hInv hlev hcard
          by_cases h0 : (Γ.leaves.filter fun v ↦ Γ.level v = k + 2).card = 0
          · exact ih_c Γ hInv hlev (by omega)
          · obtain ⟨ℓ, hℓ_filt⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
            rcases Finset.mem_filter.mp hℓ_filt with ⟨hℓ_leaf, hℓ_lv⟩
            obtain ⟨Γ', hInv', hlev', hcard'⟩ := attach_step_at_leaf ctx hR hε Ω_fam P_fam F_fam
              hF_meas hF_bin hF_prob Γ hInv hlev hcard hℓ_leaf hℓ_lv
            exact ih_c Γ' hInv' hlev' hcard'
      exact fun Γ hInv hlev ↦ hinner _ Γ hInv hlev le_rfl
  exact hstep (ctx.net.L - 1) (trivialTree ctx)
    ⟨trivialTree_allEdgesIndep ctx, fun _ _ h ↦ False.elim h.1,
      ε / 4, by linarith, trivialTree_apProp ctx hR hε (by linarith) (by linarith)⟩
    (fun v _ ↦ by
      have := (trivialTree ctx).level_le v
      have := ctx.net.hL
      omega)

/-- Existence of a full dropout-tree with globally independent edge filters satisfying `ApProp`,
instantiated on canonical product Bernoulli filter spaces. -/
theorem exists_fullDropoutTree_apProp (ctx : FilteredBaseNet d)
    {R_seq : Fin (ctx.net.L + 1) → ℝ} (hR : ValidRadii ctx R_seq) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Γ : DropoutTree ctx), Γ.IsFull ∧ Γ.AllEdgesIndep ∧ ∃ δ > 0, ApProp Γ R_seq δ ε := by
  let p_β : unitInterval := ⟨ctx.β, ctx.hβ_pos.le, ctx.hβ_lt.le⟩
  let Ω_fam : Fin ctx.net.L → Type := fun j ↦
    Fin (ctx.net.dims j.succ) × Fin (ctx.net.dims j.castSucc) → Bool
  let P_fam : ∀ j, Measure (Ω_fam j) := fun _ ↦ bernoulliPiMeasure fun _ ↦ p_β
  let F_fam : ∀ j : Fin ctx.net.L, Ω_fam j → Matrix (Fin (ctx.net.dims j.succ))
      (Fin (ctx.net.dims j.castSucc)) ℝ := fun j ω ↦ Matrix.of fun r c ↦ boolToReal (ω (r, c))
  have hF_meas : ∀ j, Measurable (F_fam j) := fun j ↦
    measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦
      measurable_boolToReal.comp (measurable_pi_apply (r, c))
  have hF_prob : ∀ j r c, ctx.β ≤ (P_fam j).real {ω | F_fam j ω r c = 1} := fun j r c ↦ by
    let S : Set (Ω_fam j) := {ω | F_fam j ω r c = 1}
    have hS : MeasurableSet S :=
      (measurableSet_singleton 1).preimage (Matrix.measurable_apply.comp (hF_meas j))
    have hind : (fun ω : Ω_fam j ↦ boolToReal (ω (r, c))) = S.indicator 1 := by
      ext ω
      cases h : ω (r, c) <;> simp [S, F_fam, h]
    rw [← integral_indicator_one hS, ← hind,
      integral_boolToReal_bernoulliPiMeasure (fun _ ↦ p_β) (r, c)]
  obtain ⟨Γ, hfull, hind, _, δ, hδ, hap⟩ := exists_fullDropoutTree_apProp_of_family ctx hR hε
    Ω_fam P_fam F_fam hF_meas (fun _ ω r c ↦ boolToReal_zero_or_one (ω (r, c))) hF_prob
  exact ⟨Γ, hfull, hind, δ, hδ, hap⟩

end FullTreeConstruction

end Papers.arxiv_2012_10351
