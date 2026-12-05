module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Baptist Gauci, Jean Paul Zerafa, "A
   note on fractional covers of a graph", arXiv:2012.11052, https://arxiv.org/abs/2012.11052,
   DOI: https://doi.org/10.26493/2590-9770.1398.fe9. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.MultiColoring.Defs
public import Papers.arxiv_2012_11052.FractionalCovers

import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic

/-!
# Fractional Clique-Free Covers of $a:b$-Colorable Graphs and Kneser Graph Bounds

This module formalizes under standard Lean axioms the second part of the paper's investigation
of fractional $(k + 1)$-clique-free covers: vertex-transitivity of Kneser graphs, Lovász and
Erdős–Ko–Rado evaluations on $\mathrm{KG}(a, b)$, the exact bridge between
$\beta_k(\mathrm{KG}(a, b))$ and the Erdős matching extremal function, sub-Kneser clique and
hitting-star lower bounds, a complete proof of the $b = 2$ Erdős–Gallai matching case with exact
evaluations on $\mathrm{KG}(6, 2)$ and $\mathrm{KG}(10, 2)$, equivalence with the canonical open
Erdős Matching Conjecture, upper bounds for $a:b$-colorable graphs, and specialization back to
$n$-colorable graphs at $a = n, b = 1$.

## Main declarations

- `cliqueNum_le_of_hom`, `kneserGraph_isVertexTransitive`, `maxCliqueFreeCard_kneserGraph_one`,
  `fractionalCliqueFreeCover_kneserGraph_one`: homomorphism monotonicity of `cliqueNum`,
  vertex-transitivity of `SimpleGraph.kneserGraph V b`, and `b = 1` complete-graph evaluations.
- `fractionalCliqueFreeCover_kneserGraph_le_lovasz`,
  `fractionalCliqueFreeCover_le_lovasz_of_multiColorable`,
  `maxCliqueFreeCard_one_kneserGraph`, `maxCliqueFreeCard_cliqueNum_kneserGraph`,
  `fractionalCliqueFreeCover_one_kneserGraph`, `fractionalCliqueFreeCover_cliqueNum_kneserGraph`:
  Lovász chromatic upper bounds and exact $k = 1$ / $k = \omega$ Kneser cover formulas.
- `maxCliqueFreeCard_kneserGraph_eq_erdosMatchingExtremal`, `cliqueNum_kneserGraph_fin`,
  `kneserGraphSubEmbedding`, `kneserGraph_largest_sub_cliqueNum_eq`,
  `choose_clique_le_maxCliqueFreeCard_kneserGraph`, `kneserStarSubgraph`,
  `card_kneserStarSubgraph`, `kneserStarSubgraph_mem_cliqueFree`,
  `max_choose_le_maxCliqueFreeCard_kneserGraph`: extremal matching bridge, sub-Kneser embeddings,
  hitting-star subgraphs, and the combined binomial lower bound on $\beta_k(\mathrm{KG}(a, b))$.
- `card_le_max_choose_of_sized_two`, `erdosMatchingConjectureAt_two`,
  `erdosMatchingExtremal_two_left`, `erdosMatchingExtremal_two_two`,
  `maxCliqueFreeCard_two_kneserGraph_six_two`, `fractionalCliqueFreeCover_two_kneserGraph_six_two`,
  `maxCliqueFreeCard_two_kneserGraph_ten_two`, `fractionalCliqueFreeCover_two_kneserGraph_ten_two`:
  unconditional $b = 2$ Erdős–Gallai matching theorem via Gallai–Edmonds decomposition and exact
  evaluations on $\mathrm{KG}(6, 2)$ and $\mathrm{KG}(10, 2)$.
- `erdosMatchingConjecture_iff_paper`,
  `maxCliqueFreeCard_kneserGraph_of_erdosMatchingConjecture`,
  `fractionalCliqueFreeCover_kneserGraph_of_erdosMatchingConjecture`: equivalence of the paper's
  formulation with `Finset.ErdosMatchingConjecture` and conditional exact Kneser cover formulas.
- `cliqueNum_le_div_of_multiColorable`, `fractionalCliqueFreeCover_one_le_of_multiColorable`,
  `fractionalCliqueFreeCover_le_of_multiColorable`,
  `fractionalCliqueFreeCover_bounds_of_multiColorable`,
  `fractionalCliqueFreeCover_le_div_of_colorable_via_multiColorable`,
  `kneserGraph_ten_two_joint_nonvacuity_and_improvement`: general $a:b$-colorable bounds, recovery
  of the $n$-colorable bound at $a = n, b = 1$, and intended-domain non-vacuity and strict
  Lovász-improvement witnesses.

## Source correspondence

Corresponds to Section 3 (second part, lines 197–273) of `Manuscript.tex`:
-  and surrounding discussion (lines 199–210, 241):
  `kneserGraph_isVertexTransitive`, `maxCliqueFreeCard_kneserGraph_one`,
  `fractionalCliqueFreeCover_kneserGraph_one`, `fractionalCliqueFreeCover_kneserGraph_le_lovasz`,
  `fractionalCliqueFreeCover_le_lovasz_of_multiColorable`, `maxCliqueFreeCard_one_kneserGraph`,
  `maxCliqueFreeCard_cliqueNum_kneserGraph`, `fractionalCliqueFreeCover_one_kneserGraph`,
  `fractionalCliqueFreeCover_cliqueNum_kneserGraph`.
-  (lines 211–214): `cliqueNum_kneserGraph_fin`,
  `kneserGraphSubEmbedding`, `maxCliqueFreeCard_le_of_embedding`,
  `kneserGraph_largest_sub_cliqueNum_eq`, `choose_clique_le_maxCliqueFreeCard_kneserGraph`.
-  and Erdős–Gallai $b = 2$ (lines 216–218, 241): `kneserStarSubgraph`,
  `card_kneserStarSubgraph`, `kneserStarSubgraph_mem_cliqueFree`, `kneserStarSubgraph_nonempty`,
  `choose_sub_choose_le_maxCliqueFreeCard_kneserGraph`, `card_le_max_choose_of_sized_two`,
  `erdosMatchingConjectureAt_two`, `erdosMatchingExtremal_two_left`,
  `erdosMatchingConjectureAt_two_two`, `erdosMatchingExtremal_two_two`,
  `cliqueNum_kneserGraph_six_two`, `maxCliqueFreeCard_two_kneserGraph_six_two`,
  `fractionalCliqueFreeCover_two_kneserGraph_six_two`, `cliqueNum_kneserGraph_ten_two`,
  `maxCliqueFreeCard_two_kneserGraph_ten_two`, `fractionalCliqueFreeCover_two_kneserGraph_ten_two`.
-  (lines 222–227): `maxCliqueFreeCard_kneserGraph_eq_erdosMatchingExtremal`,
  `max_choose_le_maxCliqueFreeCard_kneserGraph`.
-  (lines 233–240): `forall_isSetMatching_card_ne_succ_iff`,
  `erdosMatchingConjecture_iff_paper`,
  `maxCliqueFreeCard_kneserGraph_of_erdosMatchingConjecture`,
  `fractionalCliqueFreeCover_kneserGraph_of_erdosMatchingConjecture`.
-  and subsequent corollary / specialization (lines 243–272):
  `cliqueNum_le_of_hom`, `cliqueNum_le_div_of_multiColorable`,
  `fractionalCliqueFreeCover_kneserGraph_le_max_choose`,
  `fractionalCliqueFreeCover_one_le_of_multiColorable`,
  `fractionalCliqueFreeCover_le_of_multiColorable`,
  `fractionalCliqueFreeCover_bounds_of_multiColorable`,
  `fractionalCliqueFreeCover_le_div_of_colorable_via_multiColorable`,
  `kneserGraph_six_two_clique_branch_witness`,
  `kneserGraph_ten_two_joint_nonvacuity_and_improvement`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_11052

/-! ### 1. Kneser Graph Vertex-Transitivity, Lovász Bounds, and Erdős–Ko–Rado Evaluations -/

section KneserFoundations

/-- Any graph homomorphism into a finite simple graph preserves cliques injectively and therefore
does not increase the clique number. -/
theorem cliqueNum_le_of_hom {V₁ V₂ : Type*} [Finite V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (θ : G₁ →g G₂) : G₁.cliqueNum ≤ G₂.cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := G₁.exists_isNClique_cliqueNum
  have hinj : Set.InjOn θ (s : Set V₁) := fun u hu v hv heq ↦ by
    by_contra hne
    exact (G₂.ne_of_adj (θ.map_adj (hs.isClique hu hv hne))) heq
  have hcl : G₂.IsClique ((s.image θ : Finset V₂) : Set V₂) := by
    intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact θ.map_adj (hs.isClique hu hv fun huv ↦ hne (congrArg θ huv))
  calc
    G₁.cliqueNum = s.card := hs.card_eq.symm
    _ = (s.image θ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ G₂.cliqueNum := hcl.card_le_cliqueNum

/-- Every Kneser graph `SimpleGraph.kneserGraph V b` on a finite ground type `V` is
vertex-transitive. -/
theorem kneserGraph_isVertexTransitive (V : Type*) [Finite V] (b : ℕ) :
    (SimpleGraph.kneserGraph V b).IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff]
  intro s₁ s₂
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hc₁ : Fintype.card s₁.1 = Fintype.card s₂.1 := by
    rw [Fintype.card_coe, Fintype.card_coe, s₁.2, s₂.2]
  have hc₂ : Fintype.card (s₁.1ᶜ : Finset V) = Fintype.card (s₂.1ᶜ : Finset V) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl, s₁.2, s₂.2]
  let e₁ : s₁.1 ≃ s₂.1 := Fintype.equivOfCardEq hc₁
  let e₂ : (s₁.1ᶜ : Finset V) ≃ (s₂.1ᶜ : Finset V) := Fintype.equivOfCardEq hc₂
  let π : Equiv.Perm V :=
    { toFun := fun x ↦
        if hx : x ∈ s₁.1 then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).1
      invFun := fun y ↦
        if hy : y ∈ s₂.1 then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ s₁.1
        · have hy : (e₁ ⟨x, hx⟩).1 ∈ s₂.1 := (e₁ ⟨x, hx⟩).2
          simp [hx, hy]
        · have hy : (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ s₂.1 :=
            Finset.mem_compl.mp (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).2
          simp [hx, hy]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ s₂.1
        · have hx : (e₁.symm ⟨y, hy⟩).1 ∈ s₁.1 := (e₁.symm ⟨y, hy⟩).2
          simp [hy, hx]
        · have hx : (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ s₁.1 :=
            Finset.mem_compl.mp (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
          simp [hy, hx] }
  refine ⟨SimpleGraph.kneserGraphIso π b, Subtype.ext ?_⟩
  ext y
  rw [SimpleGraph.kneserGraphIso_apply_val, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change π x ∈ s₂.1
    simp [π, hx]
  · intro hy
    refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
    change π (e₁.symm ⟨y, hy⟩).1 = y
    have hx : (e₁.symm ⟨y, hy⟩).1 ∈ s₁.1 := (e₁.symm ⟨y, hy⟩).2
    simp [π, hx]

private lemma nonempty_kneserVerts_of_le {a b : ℕ} (hba : b ≤ a) :
    Nonempty {s : Finset (Fin a) // s.card = b} := by
  refine Fintype.card_pos_iff.mp ?_
  rw [SimpleGraph.card_finset_card_eq, Fintype.card_fin]
  exact Nat.choose_pos hba

/-- At `b = 1`, `SimpleGraph.kneserGraph (Fin a) 1` is isomorphic to `K_a`, so for `k ≤ a` its
maximum `(k + 1)`-clique-free induced subgraph has cardinality `k`. -/
theorem maxCliqueFreeCard_kneserGraph_one {a k : ℕ} (hk : k ≤ a) :
    maxCliqueFreeCard k (SimpleGraph.kneserGraph (Fin a) 1) = k := by
  rw [Iso.maxCliqueFreeCard_eq k (SimpleGraph.kneserGraphOneIsoTop (Fin a)),
    maxCliqueFreeCard_top (by simpa using hk)]

/-- At `b = 1` and `1 ≤ k ≤ a`, the fractional `(k + 1)`-clique-free cover number of
`SimpleGraph.kneserGraph (Fin a) 1` equals `a / k`. -/
theorem fractionalCliqueFreeCover_kneserGraph_one {a k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ a) :
    fractionalCliqueFreeCover k (SimpleGraph.kneserGraph (Fin a) 1) = (a : ℝ) / (k : ℝ) := by
  rw [Iso.fractionalCliqueFreeCover_eq k (SimpleGraph.kneserGraphOneIsoTop (Fin a)),
    fractionalCliqueFreeCover_top hk₁ (by simpa using hk₂), Fintype.card_fin]

/-- Upper bound on the fractional `(k + 1)`-clique-free cover number of $\mathrm{KG}(a, b)$ from
Lovász's Kneser theorem $\chi(\mathrm{KG}(a, b)) = a - 2b + 2$: for `1 ≤ b`, `2 * b ≤ a`, and
`1 ≤ k ≤ (kneserGraph (Fin a) b).cliqueNum`,
`fractionalCliqueFreeCover k (kneserGraph (Fin a) b) ≤ (a - 2 * b + 2) / k`. -/
theorem fractionalCliqueFreeCover_kneserGraph_le_lovasz {a b k : ℕ} (hb : 1 ≤ b)
    (hab : 2 * b ≤ a) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ (SimpleGraph.kneserGraph (Fin a) b).cliqueNum) :
    fractionalCliqueFreeCover k (SimpleGraph.kneserGraph (Fin a) b) ≤
      ((a - 2 * b + 2 : ℕ) : ℝ) / (k : ℝ) :=
  fractionalCliqueFreeCover_le_div_of_colorable (SimpleGraph.colorable_kneserGraph_fin hb hab)
    hk₁ hk₂

/-- Chromatic upper bound for `a:b`-colorable graphs via Lovász's Kneser theorem: if `G` is
`(a, b)`-multi-colorable with `1 ≤ b` and `2 * b ≤ a`, then for `1 ≤ k ≤ G.cliqueNum`,
`fractionalCliqueFreeCover k G ≤ (a - 2 * b + 2) / k`. -/
theorem fractionalCliqueFreeCover_le_lovasz_of_multiColorable {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a b k : ℕ} (hb : 1 ≤ b) (hab : 2 * b ≤ a) (hc : G.MultiColorable a b)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ G.cliqueNum) :
    fractionalCliqueFreeCover k G ≤ ((a - 2 * b + 2 : ℕ) : ℝ) / (k : ℝ) := by
  obtain ⟨θ⟩ := (SimpleGraph.multiColorable_iff_nonempty_hom_kneserGraph hb).mp hc
  exact (fractionalCliqueFreeCover_le_of_hom θ hk₁).trans
    (fractionalCliqueFreeCover_kneserGraph_le_lovasz hb hab hk₁
      (hk₂.trans (cliqueNum_le_of_hom θ)))

/-- For `1 ≤ b` and `2 * b ≤ a`, $\beta_1(\mathrm{KG}(a, b)) = \binom{a - 1}{b - 1}$ by the
Erdős–Ko–Rado theorem. -/
theorem maxCliqueFreeCard_one_kneserGraph {a b : ℕ} (hb : 1 ≤ b) (hab : 2 * b ≤ a) :
    maxCliqueFreeCard 1 (SimpleGraph.kneserGraph (Fin a) b) = (a - 1).choose (b - 1) := by
  rw [maxCliqueFreeCard_one, SimpleGraph.indepNum_kneserGraph hb (by simpa using hab),
    Fintype.card_fin]

/-- For all `a, b : ℕ`, $\beta_{\omega(\mathrm{KG}(a, b))}(\mathrm{KG}(a, b)) = \binom{a}{b}$. -/
theorem maxCliqueFreeCard_cliqueNum_kneserGraph (a b : ℕ) :
    maxCliqueFreeCard (SimpleGraph.kneserGraph (Fin a) b).cliqueNum
      (SimpleGraph.kneserGraph (Fin a) b) = a.choose b := by
  rw [maxCliqueFreeCard_cliqueNum, SimpleGraph.card_finset_card_eq, Fintype.card_fin]

/-- Exact fractional $2$-clique-free cover number (fractional chromatic number) of the Kneser
graph: for `1 ≤ b` and `2 * b ≤ a`,
`fractionalCliqueFreeCover 1 (kneserGraph (Fin a) b) = a / b`. -/
theorem fractionalCliqueFreeCover_one_kneserGraph {a b : ℕ} (hb : 1 ≤ b) (hab : 2 * b ≤ a) :
    fractionalCliqueFreeCover 1 (SimpleGraph.kneserGraph (Fin a) b) = (a : ℝ) / (b : ℝ) := by
  have hba : b ≤ a := by omega
  have : Nonempty {s : Finset (Fin a) // s.card = b} := nonempty_kneserVerts_of_le hba
  rw [fractionalCliqueFreeCover_eq_div_of_isVertexTransitive
    (kneserGraph_isVertexTransitive (Fin a) b) le_rfl,
    SimpleGraph.card_finset_card_eq, Fintype.card_fin, maxCliqueFreeCard_one_kneserGraph hb hab]
  have hb_pos : 0 < b := hb
  have hch_pos : 0 < (a - 1).choose (b - 1) := Nat.choose_pos (by omega)
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have hchR : ((a - 1).choose (b - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hch_pos.ne'
  rw [div_eq_div_iff hchR hbR]
  have habs : a * (a - 1).choose (b - 1) = a.choose b * b := by
    have ha1 : a - 1 + 1 = a := by omega
    have hb1 : b - 1 + 1 = b := by omega
    have h := Nat.add_one_mul_choose_eq (a - 1) (b - 1)
    rwa [ha1, hb1] at h
  have habsR : (a : ℝ) * ((a - 1).choose (b - 1) : ℝ) = (a.choose b : ℝ) * (b : ℝ) := by
    exact_mod_cast habs
  linarith

/-- Whenever `b ≤ a` (so $\mathrm{KG}(a, b)$ is nonempty), its fractional cover number at
$k = \omega(\mathrm{KG}(a, b))$ equals `1`. -/
theorem fractionalCliqueFreeCover_cliqueNum_kneserGraph {a b : ℕ} (hba : b ≤ a) :
    fractionalCliqueFreeCover (SimpleGraph.kneserGraph (Fin a) b).cliqueNum
      (SimpleGraph.kneserGraph (Fin a) b) = 1 := by
  have : Nonempty {s : Finset (Fin a) // s.card = b} := nonempty_kneserVerts_of_le hba
  exact fractionalCliqueFreeCover_cliqueNum _

end KneserFoundations

/-! ### 2. Bridge with Extremal Set Matchings, Sub-Kneser Cliques, and Hitting Stars -/

section MatchingBridgeAndLowerBounds

private lemma setMatchingNum_map_le_of_cliqueFreeOn {a b k : ℕ} (hb : 1 ≤ b)
    {S : Finset {s : Finset (Fin a) // s.card = b}}
    (hS : (SimpleGraph.kneserGraph (Fin a) b).CliqueFreeOn (S : Set _) (k + 1)) :
    Finset.setMatchingNum (S.map ⟨Subtype.val, Subtype.val_injective⟩) ≤ k := by
  rw [Finset.setMatchingNum_le_iff]
  intro M hM
  by_contra hgt
  obtain ⟨N, hNM, hNcard⟩ := Finset.exists_subset_card_eq (by omega : k + 1 ≤ M.card)
  have hN : Finset.IsSetMatching N (S.map ⟨Subtype.val, Subtype.val_injective⟩) :=
    hM.subset hNM
  rw [Finset.isSetMatching_iff] at hN
  let T : Finset {s : Finset (Fin a) // s.card = b} := S.filter (fun v ↦ v.1 ∈ N)
  have hTN : T.map ⟨Subtype.val, Subtype.val_injective⟩ = N := by
    ext A
    rw [Finset.mem_map]
    constructor
    · rintro ⟨v, hvT, rfl⟩
      exact (Finset.mem_filter.mp hvT).2
    · intro hAN
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp (hN.1 hAN)
      exact ⟨v, Finset.mem_filter.mpr ⟨hvS, hAN⟩, rfl⟩
  have hTsub : (T : Set {s : Finset (Fin a) // s.card = b}) ⊆ (S : Set _) :=
    Finset.coe_subset.mpr (Finset.filter_subset _ S)
  have hTcl : (SimpleGraph.kneserGraph (Fin a) b).IsNClique (k + 1) T := by
    refine ⟨fun u hu v hv huv ↦ ?_, ?_⟩
    · rw [SimpleGraph.kneserGraph_adj_iff_disjoint hb]
      exact hN.2 u.1 (Finset.mem_filter.mp hu).2 v.1 (Finset.mem_filter.mp hv).2
        (Subtype.val_injective.ne huv)
    · rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hTN, hNcard]
  exact hS hTsub hTcl

private lemma cliqueFreeOn_lift_of_setMatchingNum_le {a b k : ℕ}
    {ℱ : Finset (Finset (Fin a))} (hsz : (ℱ : Set (Finset (Fin a))).Sized b)
    (hm : Finset.setMatchingNum ℱ ≤ k) :
    let emb : {A // A ∈ ℱ} ↪ {s : Finset (Fin a) // s.card = b} :=
      ⟨fun x ↦ ⟨x.1, hsz x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    (SimpleGraph.kneserGraph (Fin a) b).CliqueFreeOn
      ((ℱ.attach.map emb : Finset _) : Set _) (k + 1) := by
  intro emb T hTsub hTcl
  let M : Finset (Finset (Fin a)) := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hM : Finset.IsSetMatching M ℱ := by
    rw [Finset.isSetMatching_iff]
    refine ⟨fun A hA ↦ ?_, fun A hA B hB hne ↦ ?_⟩
    · obtain ⟨v, hvT, rfl⟩ := Finset.mem_map.mp hA
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (hTsub hvT)
      exact x.2
    · obtain ⟨u, huT, rfl⟩ := Finset.mem_map.mp hA
      obtain ⟨v, hvT, rfl⟩ := Finset.mem_map.mp hB
      exact ((SimpleGraph.kneserGraph_adj b u v).mp
        (hTcl.isClique huT hvT fun huv ↦ hne (congrArg Subtype.val huv))).2
  have hle := (Finset.le_setMatchingNum_of_isSetMatching hM).trans hm
  have hcard : M.card = k + 1 := by
    rw [Finset.card_map, hTcl.card_eq]
  omega

/-- Exact identification of $\beta_k(\mathrm{KG}(a, b))$ with the Erdős matching extremal function
`Finset.erdosMatchingExtremal a b k` for `1 ≤ b`. -/
theorem maxCliqueFreeCard_kneserGraph_eq_erdosMatchingExtremal {a b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    maxCliqueFreeCard k (SimpleGraph.kneserGraph (Fin a) b) =
      Finset.erdosMatchingExtremal a b k := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hScard⟩ :=
      exists_mem_card_eq_maxCliqueFreeCard k (SimpleGraph.kneserGraph (Fin a) b)
    rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff] at hS
    let ℱ : Finset (Finset (Fin a)) := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hsz : (ℱ : Set (Finset (Fin a))).Sized b := fun A hA ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hA
      exact v.2
    have hm : Finset.setMatchingNum ℱ ≤ k := setMatchingNum_map_le_of_cliqueFreeOn hb hS
    calc
      maxCliqueFreeCard k (SimpleGraph.kneserGraph (Fin a) b) = S.card := hScard.symm
      _ = ℱ.card := (Finset.card_map _).symm
      _ ≤ Finset.erdosMatchingExtremal a b k := Finset.card_le_erdosMatchingExtremal_fin hsz hm
  · obtain ⟨ℱ, hsz, hm, hcard⟩ := Finset.exists_eq_erdosMatchingExtremal a b k
    let emb : {A // A ∈ ℱ} ↪ {s : Finset (Fin a) // s.card = b} :=
      ⟨fun x ↦ ⟨x.1, hsz x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let S : Finset {s : Finset (Fin a) // s.card = b} := ℱ.attach.map emb
    have hS : S ∈ classSubgraphs (cliqueFreeGraphClass k) (SimpleGraph.kneserGraph (Fin a) b) := by
      rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff]
      exact cliqueFreeOn_lift_of_setMatchingNum_le hsz hm
    calc
      Finset.erdosMatchingExtremal a b k = ℱ.card := hcard.symm
      _ = S.card := by rw [Finset.card_map, Finset.card_attach]
      _ ≤ maxCliqueFreeCard k (SimpleGraph.kneserGraph (Fin a) b) := card_le_maxCliqueFreeCard hS

/-- Exact clique number of `SimpleGraph.kneserGraph (Fin a) b` for `1 ≤ b`:
$\omega(\mathrm{KG}(a, b)) = \lfloor a / b \rfloor$. -/
theorem cliqueNum_kneserGraph_fin (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    (SimpleGraph.kneserGraph (Fin a) b).cliqueNum = a / b := by
  simpa using SimpleGraph.cliqueNum_kneserGraph (V := Fin a) hb

/-- Canonical induced graph embedding $\mathrm{KG}(a', b) \hookrightarrow_g \mathrm{KG}(a, b)$
for `a' ≤ a` via `Fin.castLEEmb`. -/
def kneserGraphSubEmbedding {a' a : ℕ} (h : a' ≤ a) (b : ℕ) :
    SimpleGraph.kneserGraph (Fin a') b ↪g SimpleGraph.kneserGraph (Fin a) b :=
  SimpleGraph.kneserGraphMap (Fin.castLEEmb h) b

/-- Definitional unfolding of `kneserGraphSubEmbedding`. -/
theorem kneserGraphSubEmbedding_def {a' a : ℕ} (h : a' ≤ a) (b : ℕ) :
    kneserGraphSubEmbedding h b = SimpleGraph.kneserGraphMap (Fin.castLEEmb h) b := rfl

@[simp, grind =]
theorem kneserGraphSubEmbedding_apply_val {a' a : ℕ} (h : a' ≤ a) (b : ℕ)
    (s : {s : Finset (Fin a') // s.card = b}) :
    (kneserGraphSubEmbedding h b s).1 = s.1.map (Fin.castLEEmb h) := rfl

/-- Monotonicity of `maxCliqueFreeCard` along any induced graph embedding `e : G₁ ↪g G₂`. -/
theorem maxCliqueFreeCard_le_of_embedding {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ↪g G₂) (k : ℕ) :
    maxCliqueFreeCard k G₁ ≤ maxCliqueFreeCard k G₂ := by
  classical
  obtain ⟨S, hS, hScard⟩ := exists_mem_card_eq_maxCliqueFreeCard k G₁
  rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff] at hS
  have himg :
      S.map e.toEmbedding ∈ classSubgraphs (cliqueFreeGraphClass k) G₂ := by
    rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff]
    intro t ht htcl
    let t' : Finset V₁ := S.filter (fun u ↦ e u ∈ t)
    have hmap : t'.map e.toEmbedding = t := by
      ext w
      rw [Finset.mem_map]
      constructor
      · rintro ⟨u, hut', rfl⟩
        exact (Finset.mem_filter.mp hut').2
      · intro hwt
        obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp (ht hwt)
        exact ⟨u, Finset.mem_filter.mpr ⟨huS, hwt⟩, rfl⟩
    have ht'sub : (t' : Set V₁) ⊆ (S : Set V₁) :=
      Finset.coe_subset.mpr (Finset.filter_subset _ S)
    have ht'cl : G₁.IsNClique (k + 1) t' := by
      refine ⟨fun u hu v hv huv ↦ e.map_adj_iff.mp ?_, ?_⟩
      · exact htcl.isClique (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
          (e.injective.ne huv)
      · rw [← Finset.card_map e.toEmbedding, hmap, htcl.card_eq]
    exact hS ht'sub ht'cl
  calc
    maxCliqueFreeCard k G₁ = S.card := hScard.symm
    _ = (S.map e.toEmbedding).card := (Finset.card_map _).symm
    _ ≤ maxCliqueFreeCard k G₂ := card_le_maxCliqueFreeCard himg

/-- For `1 ≤ b` and `1 < k < a / b`, `a' = (k + 1) * b - 1` lies in `[2 * b, a]` and is the largest
parameter `a'` whose Kneser graph $\mathrm{KG}(a', b)$ has clique number `k` (hence is
$(k + 1)$-clique-free). -/
theorem kneserGraph_largest_sub_cliqueNum_eq {a b k : ℕ} (hb : 1 ≤ b) (hk₁ : 1 < k)
    (hk₂ : k < a / b) :
    2 * b ≤ (k + 1) * b - 1 ∧ (k + 1) * b - 1 ≤ a ∧
      (SimpleGraph.kneserGraph (Fin ((k + 1) * b - 1)) b).cliqueNum = k ∧
      ∀ a' : ℕ, (SimpleGraph.kneserGraph (Fin a') b).cliqueNum = k → a' ≤ (k + 1) * b - 1 := by
  have h3b : 3 * b ≤ (k + 1) * b := Nat.mul_le_mul_right b (by omega)
  have h2b : 2 * b ≤ (k + 1) * b - 1 := by omega
  have hkb_le_a : (k + 1) * b ≤ a := (Nat.le_div_iff_mul_le hb).mp (Nat.succ_le_of_lt hk₂)
  have ha'_le : (k + 1) * b - 1 ≤ a := Nat.le_trans (Nat.sub_le _ 1) hkb_le_a
  have hdiv : ((k + 1) * b - 1) / b = k := by
    have heq : (k + 1) * b - 1 = (b - 1) + k * b := by
      rw [Nat.add_mul, one_mul]
      omega
    rw [heq, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt (by omega), zero_add]
  refine ⟨h2b, ha'_le, (cliqueNum_kneserGraph_fin _ hb).trans hdiv, fun a' ha' ↦ ?_⟩
  rw [cliqueNum_kneserGraph_fin a' hb] at ha'
  have hlt : a' < (k + 1) * b := by
    by_contra hge
    have hle : k + 1 ≤ a' / b := (Nat.le_div_iff_mul_le hb).mpr (Nat.not_lt.mp hge)
    omega
  omega

/-- Sub-Kneser clique lower bound via `kneserGraphSubEmbedding`: for `1 ≤ b` and `1 < k < a / b`,
embedding $\mathrm{KG}((k + 1)b - 1, b)$ into $\mathrm{KG}(a, b)$ yields
`((k + 1) * b - 1).choose b ≤ maxCliqueFreeCard k (kneserGraph (Fin a) b)`. -/
theorem choose_clique_le_maxCliqueFreeCard_kneserGraph {a b k : ℕ} (hb : 1 ≤ b) (hk₁ : 1 < k)
    (hk₂ : k < a / b) :
    ((k + 1) * b - 1).choose b ≤ maxCliqueFreeCard k (SimpleGraph.kneserGraph (Fin a) b) := by
  obtain ⟨_, ha'_le, hcl, _⟩ := kneserGraph_largest_sub_cliqueNum_eq hb hk₁ hk₂
  have hcard :
      maxCliqueFreeCard k (SimpleGraph.kneserGraph (Fin ((k + 1) * b - 1)) b) =
        ((k + 1) * b - 1).choose b := by
    rw [maxCliqueFreeCard_eq_card_of_cliqueNum_le hcl.le, SimpleGraph.card_finset_card_eq,
      Fintype.card_fin]
  rw [← hcard]
  exact maxCliqueFreeCard_le_of_embedding (kneserGraphSubEmbedding ha'_le b) k

/-- The hitting-star vertex subset $\{v \in V(\mathrm{KG}(a, b)) : v \cap [k] \neq \emptyset\}$
consisting of all $b$-subsets of `Fin a` that meet `{i : Fin a | i.val < k}`. -/
def kneserStarSubgraph (a b k : ℕ) : Finset {s : Finset (Fin a) // s.card = b} :=
  Finset.univ.filter (fun v ↦ ∃ i ∈ v.1, i.val < k)

/-- Definitional unfolding of `kneserStarSubgraph`. -/
theorem kneserStarSubgraph_def (a b k : ℕ) :
    kneserStarSubgraph a b k = Finset.univ.filter (fun v ↦ ∃ i ∈ v.1, i.val < k) := rfl

@[simp, grind =]
theorem mem_kneserStarSubgraph_iff {a b k : ℕ} {v : {s : Finset (Fin a) // s.card = b}} :
    v ∈ kneserStarSubgraph a b k ↔ ∃ i ∈ v.1, i.val < k := by
  simp [kneserStarSubgraph]

private lemma map_val_kneserStarSubgraph (a b k : ℕ) :
    (kneserStarSubgraph a b k).map ⟨Subtype.val, Subtype.val_injective⟩ =
      Finset.finMatchingStar a b k := by
  ext F
  rw [Finset.mem_map, Finset.mem_finMatchingStar]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, hiv, hik⟩ := mem_kneserStarSubgraph_iff.mp hv
    exact ⟨v.2, i, hik, hiv⟩
  · rintro ⟨hcard, i, hik, hiF⟩
    exact ⟨⟨F, hcard⟩, mem_kneserStarSubgraph_iff.mpr ⟨i, hiF, hik⟩, rfl⟩

/-- Exact cardinality of `kneserStarSubgraph a b k`: `a.choose b - (a - k).choose b`. -/
@[simp]
theorem card_kneserStarSubgraph (a b k : ℕ) :
    (kneserStarSubgraph a b k).card = a.choose b - (a - k).choose b := by
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, map_val_kneserStarSubgraph,
    Finset.card_finMatchingStar]

/-- For `1 ≤ b`, `kneserStarSubgraph a b k` induces a $(k + 1)$-clique-free subgraph of
`SimpleGraph.kneserGraph (Fin a) b`. -/
theorem kneserStarSubgraph_mem_cliqueFree {a b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    kneserStarSubgraph a b k ∈
      classSubgraphs (cliqueFreeGraphClass k) (SimpleGraph.kneserGraph (Fin a) b) := by
  rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff]
  intro t ht htcl
  let M : Finset (Finset (Fin a)) := t.map ⟨Subtype.val, Subtype.val_injective⟩
  have hM : Finset.IsSetMatching M (Finset.finMatchingStar a b k) := by
    rw [Finset.isSetMatching_iff]
    refine ⟨fun A hA ↦ ?_, fun A hA B hB hne ↦ ?_⟩
    · obtain ⟨v, hvt, rfl⟩ := Finset.mem_map.mp hA
      rw [← map_val_kneserStarSubgraph]
      exact Finset.mem_map.mpr ⟨v, ht hvt, rfl⟩
    · obtain ⟨u, hut, rfl⟩ := Finset.mem_map.mp hA
      obtain ⟨v, hvt, rfl⟩ := Finset.mem_map.mp hB
      exact ((SimpleGraph.kneserGraph_adj_iff_disjoint hb u v).mp
        (htcl.isClique hut hvt fun huv ↦ hne (congrArg Subtype.val huv)))
  have hle := (Finset.le_setMatchingNum_of_isSetMatching hM).trans
    (Finset.setMatchingNum_finMatchingStar_le a b k)
  have hcard : M.card = k + 1 := by
    rw [Finset.card_map, htcl.card_eq]
  omega

/-- For `1 ≤ b` and `1 ≤ k ≤ a / b`, the hitting-star subgraph `kneserStarSubgraph a b k` is
nonempty (so `0 < a.choose b - (a - k).choose b`). -/
theorem kneserStarSubgraph_nonempty {a b k : ℕ} (hb : 1 ≤ b) (hk₁ : 1 ≤ k) (hk₂ : k ≤ a / b) :
    (kneserStarSubgraph a b k).Nonempty := by
  have hba : b ≤ a := by
    have hmul : k * b ≤ a := (Nat.le_div_iff_mul_le hb).mp hk₂
    have h1b : 1 * b ≤ k * b := Nat.mul_le_mul_right b hk₁
    omega
  rw [← Finset.card_pos, card_kneserStarSubgraph]
  have hlt : (a - k).choose b < a.choose b := by
    have hstep : (a - k).choose b ≤ (a - 1).choose b :=
      Nat.choose_le_choose b (by omega)
    have hpascal : a.choose b = (a - 1).choose b + (a - 1).choose (b - 1) := by
      have ha1 : a - 1 + 1 = a := by omega
      have hb1 : b - 1 + 1 = b := by omega
      conv_lhs => rw [← ha1, ← hb1, Nat.choose_succ_succ', hb1]
      exact Nat.add_comm _ _
    have hpos : 0 < (a - 1).choose (b - 1) := Nat.choose_pos (by omega)
    omega
  omega

/-- Hitting-star lower bound: for `1 ≤ b` and any `k : ℕ`,
`a.choose b - (a - k).choose b ≤ maxCliqueFreeCard k (kneserGraph (Fin a) b)`. -/
theorem choose_sub_choose_le_maxCliqueFreeCard_kneserGraph {a b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    a.choose b - (a - k).choose b ≤ maxCliqueFreeCard k (SimpleGraph.kneserGraph (Fin a) b) := by
  rw [← card_kneserStarSubgraph]
  exact card_le_maxCliqueFreeCard (kneserStarSubgraph_mem_cliqueFree hb k)

/-- Combined sub-Kneser clique and hitting-star lower bound on $\beta_k(\mathrm{KG}(a, b))$ for
`1 ≤ b` and `1 < k < a / b`:
`max (((k + 1) * b - 1).choose b) (a.choose b - (a - k).choose b) ≤
  maxCliqueFreeCard k (kneserGraph (Fin a) b)`. -/
theorem max_choose_le_maxCliqueFreeCard_kneserGraph {a b k : ℕ} (hb : 1 ≤ b) (hk₁ : 1 < k)
    (hk₂ : k < a / b) :
    max (((k + 1) * b - 1).choose b) (a.choose b - (a - k).choose b) ≤
      maxCliqueFreeCard k (SimpleGraph.kneserGraph (Fin a) b) :=
  max_le (choose_clique_le_maxCliqueFreeCard_kneserGraph hb hk₁ hk₂)
    (choose_sub_choose_le_maxCliqueFreeCard_kneserGraph hb k)

end MatchingBridgeAndLowerBounds

/-! ### 3. The Erdős–Gallai Theorem for $b = 2$ and Exact Evaluations on $\mathrm{KG}(6, 2)$ and
$\mathrm{KG}(10, 2)$ -/

section ErdosGallaiTwo

private lemma two_mul_choose_two : ∀ n : ℕ, 2 * n.choose 2 = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := two_mul_choose_two (n + 1)
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    change 2 * (n + 1) + (n + 1) * n = (n + 2) * (n + 1)
    ring

private lemma two_mul_choose_two_int (n : ℕ) :
    (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := two_mul_choose_two (n + 1)
    have hZ : (2 : ℤ) * ((n + 1).choose 2 : ℤ) = ((n + 1 : ℕ) : ℤ) * (n : ℤ) := by
      exact_mod_cast h
    simpa using hZ

private lemma choose_two_superadd (u v : ℕ) :
    (u + 1).choose 2 + (v + 1).choose 2 ≤ (u + v + 1).choose 2 := by
  have h1 := two_mul_choose_two (u + 1)
  have h2 := two_mul_choose_two (v + 1)
  have h3 := two_mul_choose_two (u + v + 1)
  simp only [Nat.add_sub_cancel] at h1 h2 h3
  nlinarith

private lemma sum_choose_two_succ_le {α : Type*} (s : Finset α) (g : α → ℕ) :
    (∑ x ∈ s, (g x + 1).choose 2) ≤ ((∑ x ∈ s, g x) + 1).choose 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (Nat.add_le_add_left ih _).trans (choose_two_superadd (g x) (∑ y ∈ s, g y))

private lemma convex_erdos_gallai_quad {a k q : ℕ} (hk : 1 ≤ k) (hka : k ≤ a) (hqk : q ≤ k) :
    (a.choose 2 - (a - q).choose 2) + (2 * (k - q) + 1).choose 2 ≤
      max ((2 * k + 1).choose 2) (a.choose 2 - (a - k).choose 2) := by
  have hsub_q : (a - q).choose 2 ≤ a.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le a q)
  have hsub_k : (a - k).choose 2 ≤ a.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le a k)
  let Fq_nat : ℕ := (a.choose 2 - (a - q).choose 2) + (2 * (k - q) + 1).choose 2
  let F0_nat : ℕ := (2 * k + 1).choose 2
  let Fk_nat : ℕ := a.choose 2 - (a - k).choose 2
  let Fq : ℤ := (Fq_nat : ℤ)
  let F0 : ℤ := (F0_nat : ℤ)
  let Fk : ℤ := (Fk_nat : ℤ)
  suffices hZ : Fq ≤ max F0 Fk by
    rw [← Nat.cast_max] at hZ
    exact Int.ofNat_le.mp hZ
  have hqa : q ≤ a := hqk.trans hka
  have h2Fq : (2 : ℤ) * Fq =
      (a : ℤ) * ((a : ℤ) - 1) - ((a : ℤ) - (q : ℤ)) * ((a : ℤ) - (q : ℤ) - 1) +
        (2 * ((k : ℤ) - (q : ℤ)) + 1) * (2 * ((k : ℤ) - (q : ℤ))) := by
    dsimp [Fq, Fq_nat]
    rw [Nat.cast_sub hsub_q, mul_add, mul_sub, two_mul_choose_two_int,
      two_mul_choose_two_int, two_mul_choose_two_int, Nat.cast_sub hqa]
    push_cast [Nat.cast_sub hqk]
    ring
  have h2F0 : (2 : ℤ) * F0 = (2 * (k : ℤ) + 1) * (2 * (k : ℤ)) := by
    dsimp [F0, F0_nat]
    rw [two_mul_choose_two_int]
    push_cast
    ring
  have h2Fk : (2 : ℤ) * Fk =
      (a : ℤ) * ((a : ℤ) - 1) - ((a : ℤ) - (k : ℤ)) * ((a : ℤ) - (k : ℤ) - 1) := by
    dsimp [Fk, Fk_nat]
    rw [Nat.cast_sub hsub_k, mul_sub, two_mul_choose_two_int, two_mul_choose_two_int,
      Nat.cast_sub hka]
  have hid :
      ((k : ℤ) - (q : ℤ)) * ((2 : ℤ) * F0) + (q : ℤ) * ((2 : ℤ) * Fk) -
          (k : ℤ) * ((2 : ℤ) * Fq) =
        3 * (k : ℤ) * (q : ℤ) * ((k : ℤ) - (q : ℤ)) := by
    rw [h2F0, h2Fk, h2Fq]
    ring
  have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
  have hqkZ : (0 : ℤ) ≤ (k : ℤ) - (q : ℤ) := sub_nonneg.mpr (by exact_mod_cast hqk)
  have hnonneg : (0 : ℤ) ≤ 3 * (k : ℤ) * (q : ℤ) * ((k : ℤ) - (q : ℤ)) :=
    mul_nonneg (mul_nonneg (by linarith) hq0) hqkZ
  have hle1 : ((k : ℤ) - (q : ℤ)) * F0 ≤ ((k : ℤ) - (q : ℤ)) * max F0 Fk :=
    mul_le_mul_of_nonneg_left (le_max_left F0 Fk) hqkZ
  have hle2 : (q : ℤ) * Fk ≤ (q : ℤ) * max F0 Fk :=
    mul_le_mul_of_nonneg_left (le_max_right F0 Fk) hq0
  have hle3 : (k : ℤ) * Fq ≤ (k : ℤ) * max F0 Fk := by linarith
  exact le_of_mul_le_mul_left hle3 (by linarith)

private def graphOfSizedTwo {a : ℕ} (ℱ : Finset (Finset (Fin a))) : SimpleGraph (Fin a) where
  Adj u v := u ≠ v ∧ ({u, v} : Finset (Fin a)) ∈ ℱ
  symm.symm u v h := ⟨h.1.symm, Finset.pair_comm u v ▸ h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma maxMatchedOn_graphOfSizedTwo_le {a : ℕ} (ℱ : Finset (Finset (Fin a))) :
    (graphOfSizedTwo ℱ).maxMatchedOn Finset.univ ≤ 2 * Finset.setMatchingNum ℱ := by
  classical
  let H := graphOfSizedTwo ℱ
  let S : Finset (Fin a) := Finset.univ
  obtain ⟨m, hm, hmmax⟩ := H.exists_isMatchOn_maxMatchedOn S
  let U : Finset (Fin a) := S.filter (fun u ↦ (m u).isSome)
  let pair (u : Fin a) : Finset (Fin a) := {u, (m u).getD u}
  let M : Finset (Finset (Fin a)) := U.image pair
  have hpair_spec {u : Fin a} (hu : u ∈ U) :
      ∃ v : Fin a, m u = some v ∧ m v = some u ∧ u ≠ v ∧ pair u = {u, v} ∧ {u, v} ∈ ℱ := by
    obtain ⟨_, hsome⟩ := Finset.mem_filter.mp hu
    obtain ⟨v, huv⟩ := Option.isSome_iff_exists.mp hsome
    have hadj : H.Adj u v := (hm.1 u v huv).2.2
    exact ⟨v, huv, hm.2 u v huv, hadj.1, by simp [pair, huv], hadj.2⟩
  have hpair_mem {u x : Fin a} (hu : u ∈ U) (hx : x ∈ pair u) : x ∈ U ∧ pair x = pair u := by
    obtain ⟨v, huv, hvu, _, hpu, _⟩ := hpair_spec hu
    rw [hpu] at hx
    rcases Finset.mem_insert.mp hx with rfl | hxv
    · exact ⟨hu, rfl⟩
    · obtain rfl := Finset.mem_singleton.mp hxv
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [hvu]⟩, ?_⟩
      simp [pair, hvu, huv, Finset.pair_comm]
  have hM_match : Finset.IsSetMatching M ℱ := by
    rw [Finset.isSetMatching_iff]
    refine ⟨fun E hE ↦ ?_, fun E₁ hE₁ E₂ hE₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨v, _, _, _, hpu, hmem⟩ := hpair_spec hu
      exact hpu ▸ hmem
    · obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hE₁
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hE₂
      exact hne ((hpair_mem hu₁ hx₁).2.symm.trans (hpair_mem hu₂ hx₂).2)
  have hbiU : M.biUnion id = U := by
    ext x
    simp only [Finset.mem_biUnion, id_eq]
    refine ⟨fun ⟨E, hE, hxE⟩ ↦ ?_,
      fun hxU ↦ ⟨pair x, Finset.mem_image_of_mem _ hxU, by simp [pair]⟩⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hE
    exact (hpair_mem hu hxE).1
  have hUcard : U.card = 2 * M.card := by
    rw [← hbiU, Finset.card_biUnion hM_match.2]
    calc
      ∑ E ∈ M, E.card = ∑ _E ∈ M, 2 := Finset.sum_congr rfl fun E hE ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hE
        obtain ⟨v, _, _, hne, hpu, _⟩ := hpair_spec hu
        rw [hpu, Finset.card_pair hne]
      _ = 2 * M.card := by simp [Nat.mul_comm]
  have hmatched : H.maxMatchedOn S = U.card := by
    rw [← hmmax, SimpleGraph.matchedOn_def]
  rw [hmatched, hUcard]
  exact Nat.mul_le_mul_left 2 (Finset.le_setMatchingNum_of_isSetMatching hM_match)

/-- **Erdős–Gallai theorem (1959) for $2$-uniform set families**: for `1 ≤ k`, `k ≤ a`, and any
$2$-uniform family `ℱ : Finset (Finset (Fin a))` with `Finset.setMatchingNum ℱ ≤ k`,
`ℱ.card ≤ max ((2 * k + 1).choose 2) (a.choose 2 - (a - k).choose 2)`. -/
theorem card_le_max_choose_of_sized_two {a k : ℕ} (hk : 1 ≤ k) (hka : k ≤ a)
    {ℱ : Finset (Finset (Fin a))} (hsz : (ℱ : Set (Finset (Fin a))).Sized 2)
    (hm : Finset.setMatchingNum ℱ ≤ k) :
    ℱ.card ≤ max ((2 * k + 1).choose 2) (a.choose 2 - (a - k).choose 2) := by
  classical
  let H := graphOfSizedTwo ℱ
  let S : Finset (Fin a) := Finset.univ
  have hAS : H.gallaiEdmondsA S ⊆ S := H.gallaiEdmondsA_subset S
  have hDS : H.gallaiEdmondsD S ⊆ S := H.gallaiEdmondsD_subset S
  obtain ⟨_, hform⟩ := H.gallai_edmonds_structure S
  obtain ⟨hCbasic, hCclosed, hCdisj, hCun⟩ := H.gallaiEdmondsComps_props S
  set D := H.gallaiEdmondsD S
  set A := H.gallaiEdmondsA S
  set 𝒦 := H.gallaiEdmondsComps S
  let C := (S \ D) \ A
  have hmax2k : H.maxMatchedOn S ≤ 2 * k :=
    (maxMatchedOn_graphOfSizedTwo_le ℱ).trans (Nat.mul_le_mul_left 2 hm)
  obtain ⟨m₀, hm₀⟩ := H.even_maxMatchedOn S
  have hm₀_le : m₀ ≤ k := by omega
  have hASD : A ⊆ S \ D := fun x hx ↦
    Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_gallaiEdmondsA.mp hx).1,
      (SimpleGraph.mem_gallaiEdmondsA.mp hx).2.1⟩
  have hScard : S.card = a := by simp [S]
  have hpartC : C.card + A.card = (S \ D).card := Finset.card_sdiff_add_card_eq_card hASD
  have hpartD : (S \ D).card + D.card = a :=
    (Finset.card_sdiff_add_card_eq_card hDS).trans hScard
  have hDsum : D.card = (∑ K ∈ 𝒦, (K.card - 1)) + 𝒦.card := by
    rw [← hCun, Finset.card_biUnion hCdisj]
    dsimp only [id_eq]
    have hK1 : ∀ K ∈ 𝒦, K.card = (K.card - 1) + 1 := fun K hK ↦ by
      have hpos : 0 < K.card := (hCbasic K hK).1.card_pos
      omega
    rw [Finset.sum_congr rfl hK1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hAq_le : A.card ≤ k := by omega
  have hbudget : C.card + ∑ K ∈ 𝒦, (K.card - 1) ≤ 2 * (k - A.card) := by omega
  let touchA := S.powersetCard 2 \ (S \ A).powersetCard 2
  let inC := C.powersetCard 2
  let inK := 𝒦.biUnion (fun K ↦ K.powersetCard 2)
  have hsubℱ : ℱ ⊆ touchA ∪ inC ∪ inK := by
    intro E hE
    have hE2 : E.card = 2 := hsz hE
    have hES : E ∈ S.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ E, hE2⟩
    by_cases hEA : E ∈ (S \ A).powersetCard 2
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hE2
      have hadj : H.Adj u v := ⟨huv, hE⟩
      have hsubSA : ({u, v} : Finset (Fin a)) ⊆ S \ A := (Finset.mem_powersetCard.mp hEA).1
      have huSA : u ∈ S \ A := hsubSA (Finset.mem_insert_self u {v})
      have hvSA : v ∈ S \ A := hsubSA (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      have huNotA : u ∉ A := (Finset.mem_sdiff.mp huSA).2
      have hvNotA : v ∉ A := (Finset.mem_sdiff.mp hvSA).2
      by_cases huD : u ∈ D
      · have hvD : v ∈ D := by
          by_contra hvNotD
          exact hvNotA (SimpleGraph.mem_gallaiEdmondsA.mpr
            ⟨Finset.mem_univ v, hvNotD, u, huD, hadj⟩)
        have huU : u ∈ 𝒦.biUnion id := by rwa [hCun]
        obtain ⟨K, hK, huK⟩ := Finset.mem_biUnion.mp huU
        have hvK : v ∈ K := hCclosed K hK u huK v hvD hadj
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, hK, ?_⟩)
        exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset huK
          (Finset.singleton_subset_iff.mpr hvK), hE2⟩
      · have hvNotD : v ∉ D := fun hvD ↦ huNotA (SimpleGraph.mem_gallaiEdmondsA.mpr
          ⟨Finset.mem_univ u, huD, v, hvD, hadj.symm⟩)
        have huC : u ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huD⟩,
          huNotA⟩
        have hvC : v ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvNotD⟩,
          hvNotA⟩
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset huC
          (Finset.singleton_subset_iff.mpr hvC), hE2⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hES, hEA⟩))
  have hcard_touchA : touchA.card = a.choose 2 - (a - A.card).choose 2 := by
    have hmono : (S \ A).powersetCard 2 ⊆ S.powersetCard 2 :=
      Finset.powersetCard_mono Finset.sdiff_subset
    rw [Finset.card_sdiff_of_subset hmono, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset hAS, hScard]
  have hcard_inC : inC.card = C.card.choose 2 := Finset.card_powersetCard 2 C
  have hcard_inK : inK.card ≤ ∑ K ∈ 𝒦, K.card.choose 2 :=
    Finset.card_biUnion_le.trans_eq
      (Finset.sum_congr rfl fun K _ ↦ Finset.card_powersetCard 2 K)
  have hsum_CK : C.card.choose 2 + (∑ K ∈ 𝒦, K.card.choose 2) ≤
      (2 * (k - A.card) + 1).choose 2 := by
    have hKrew : ∑ K ∈ 𝒦, K.card.choose 2 = ∑ K ∈ 𝒦, ((K.card - 1) + 1).choose 2 :=
      Finset.sum_congr rfl fun K hK ↦ by
        have hpos : 0 < K.card := (hCbasic K hK).1.card_pos
        rw [Nat.sub_add_cancel hpos]
    calc
      C.card.choose 2 + (∑ K ∈ 𝒦, K.card.choose 2)
          ≤ (C.card + 1).choose 2 + ((∑ K ∈ 𝒦, (K.card - 1)) + 1).choose 2 := by
            rw [hKrew]
            exact Nat.add_le_add (Nat.choose_le_choose 2 (Nat.le_succ C.card))
              (sum_choose_two_succ_le 𝒦 (fun K ↦ K.card - 1))
      _ ≤ (C.card + (∑ K ∈ 𝒦, (K.card - 1)) + 1).choose 2 :=
            choose_two_superadd C.card (∑ K ∈ 𝒦, (K.card - 1))
      _ ≤ (2 * (k - A.card) + 1).choose 2 :=
            Nat.choose_le_choose 2 (Nat.add_le_add_right hbudget 1)
  calc
    ℱ.card ≤ (touchA ∪ inC ∪ inK).card := Finset.card_le_card hsubℱ
    _ ≤ (touchA ∪ inC).card + inK.card := Finset.card_union_le _ _
    _ ≤ touchA.card + inC.card + inK.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (a.choose 2 - (a - A.card).choose 2) + C.card.choose 2 + ∑ K ∈ 𝒦, K.card.choose 2 := by
          rw [hcard_touchA, hcard_inC]
          exact Nat.add_le_add_left hcard_inK _
    _ = (a.choose 2 - (a - A.card).choose 2) + (C.card.choose 2 + ∑ K ∈ 𝒦, K.card.choose 2) :=
          Nat.add_assoc _ _ _
    _ ≤ (a.choose 2 - (a - A.card).choose 2) + (2 * (k - A.card) + 1).choose 2 :=
          Nat.add_le_add_left hsum_CK _
    _ ≤ max ((2 * k + 1).choose 2) (a.choose 2 - (a - k).choose 2) :=
          convex_erdos_gallai_quad hk hka hAq_le

/-- **Erdős–Gallai theorem in Erdős Matching Conjecture form ($b = 2$)**: for all `1 ≤ k` and
`2 * (k + 1) ≤ a`, `Finset.ErdosMatchingConjectureAt a 2 k` holds unconditionally. -/
theorem erdosMatchingConjectureAt_two {a k : ℕ} (hk : 1 ≤ k) (ha : 2 * (k + 1) ≤ a) :
    Finset.ErdosMatchingConjectureAt a 2 k := by
  rw [Finset.erdosMatchingConjectureAt_iff (by omega) ha]
  obtain ⟨ℱ, hsz, hm, hcard⟩ := Finset.exists_eq_erdosMatchingExtremal a 2 k
  have h2k : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [← hcard, max_comm, h2k]
  exact card_le_max_choose_of_sized_two hk (by omega) hsz hm

/-- Exact evaluation of `Finset.erdosMatchingExtremal a 2 k` for `1 ≤ k` and `2 * k + 1 ≤ a`:
`erdosMatchingExtremal a 2 k = max ((2 * k + 1).choose 2) (a.choose 2 - (a - k).choose 2)`. -/
theorem erdosMatchingExtremal_two_left {a k : ℕ} (hk : 1 ≤ k) (ha : 2 * k + 1 ≤ a) :
    Finset.erdosMatchingExtremal a 2 k =
      max ((2 * k + 1).choose 2) (a.choose 2 - (a - k).choose 2) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hsz, hm, hcard⟩ := Finset.exists_eq_erdosMatchingExtremal a 2 k
    rw [← hcard]
    exact card_le_max_choose_of_sized_two hk (by omega) hsz hm
  · refine max_le ?_ (Finset.choose_sub_choose_le_erdosMatchingExtremal a 2 k)
    have hcl := Finset.choose_clique_le_erdosMatchingExtremal (n := a) (k := 2) (s := k)
      (by omega) (by omega)
    have h2k : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rwa [h2k] at hcl

/-- Pointwise Erdős Matching Conjecture at `(a, 2, 2)` for `6 ≤ a`. -/
theorem erdosMatchingConjectureAt_two_two {a : ℕ} (ha : 6 ≤ a) :
    Finset.ErdosMatchingConjectureAt a 2 2 :=
  erdosMatchingConjectureAt_two (by omega) (by omega)

/-- Exact evaluation of `Finset.erdosMatchingExtremal a 2 2` for `6 ≤ a`:
`erdosMatchingExtremal a 2 2 = max 10 (2 * a - 3)`. -/
theorem erdosMatchingExtremal_two_two {a : ℕ} (ha : 6 ≤ a) :
    Finset.erdosMatchingExtremal a 2 2 = max 10 (2 * a - 3) := by
  have h := (Finset.erdosMatchingConjectureAt_def a 2 2).mp (erdosMatchingConjectureAt_two_two ha)
  rw [h, max_comm]
  congr 1
  have h1 := two_mul_choose_two a
  have h2 := two_mul_choose_two (a - 2)
  have hle : (a - 2).choose 2 ≤ a.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le a 2)
  have hmul : 2 * (a.choose 2 - (a - 2).choose 2) = 2 * (2 * a - 3) := by
    have hZ : (2 : ℤ) * ((a.choose 2 : ℤ) - ((a - 2).choose 2 : ℤ)) =
        (2 : ℤ) * (2 * (a : ℤ) - 3) := by
      rw [mul_sub, two_mul_choose_two_int, two_mul_choose_two_int,
        Nat.cast_sub (by omega : 2 ≤ a)]
      ring
    have hN : ((2 * (a.choose 2 - (a - 2).choose 2) : ℕ) : ℤ) =
        ((2 * (2 * a - 3) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ 2 * a)]
      simpa using hZ
    exact_mod_cast hN
  omega

/-- Exact clique number of $\mathrm{KG}(6, 2)$: `(kneserGraph (Fin 6) 2).cliqueNum = 3`. -/
theorem cliqueNum_kneserGraph_six_two :
    (SimpleGraph.kneserGraph (Fin 6) 2).cliqueNum = 3 := by
  rw [cliqueNum_kneserGraph_fin 6 (by omega)]

/-- Exact evaluation $\beta_2(\mathrm{KG}(6, 2)) = 10$ (attained by the Petersen subgraph
$\mathrm{KG}(5, 2)$). -/
theorem maxCliqueFreeCard_two_kneserGraph_six_two :
    maxCliqueFreeCard 2 (SimpleGraph.kneserGraph (Fin 6) 2) = 10 := by
  rw [maxCliqueFreeCard_kneserGraph_eq_erdosMatchingExtremal (by omega),
    erdosMatchingExtremal_two_two (by omega)]
  decide

/-- Exact fractional triangle-free cover number of $\mathrm{KG}(6, 2)$:
`fractionalCliqueFreeCover 2 (kneserGraph (Fin 6) 2) = 3 / 2`. -/
theorem fractionalCliqueFreeCover_two_kneserGraph_six_two :
    fractionalCliqueFreeCover 2 (SimpleGraph.kneserGraph (Fin 6) 2) = 3 / 2 := by
  have : Nonempty {s : Finset (Fin 6) // s.card = 2} := nonempty_kneserVerts_of_le (by omega)
  have hc6 : Nat.choose 6 2 = 15 := by decide
  rw [fractionalCliqueFreeCover_eq_div_of_isVertexTransitive
    (kneserGraph_isVertexTransitive (Fin 6) 2) (by omega),
    SimpleGraph.card_finset_card_eq, Fintype.card_fin, hc6,
    maxCliqueFreeCard_two_kneserGraph_six_two]
  norm_num

/-- Exact clique number of $\mathrm{KG}(10, 2)$: `(kneserGraph (Fin 10) 2).cliqueNum = 5`. -/
theorem cliqueNum_kneserGraph_ten_two :
    (SimpleGraph.kneserGraph (Fin 10) 2).cliqueNum = 5 := by
  rw [cliqueNum_kneserGraph_fin 10 (by omega)]

/-- Exact evaluation $\beta_2(\mathrm{KG}(10, 2)) = 17$ (attained by the hitting star
`kneserStarSubgraph 10 2 2`, strictly exceeding the Petersen subgraph size `10`). -/
theorem maxCliqueFreeCard_two_kneserGraph_ten_two :
    maxCliqueFreeCard 2 (SimpleGraph.kneserGraph (Fin 10) 2) = 17 := by
  rw [maxCliqueFreeCard_kneserGraph_eq_erdosMatchingExtremal (by omega),
    erdosMatchingExtremal_two_two (by omega)]
  decide

/-- Exact fractional triangle-free cover number of $\mathrm{KG}(10, 2)$:
`fractionalCliqueFreeCover 2 (kneserGraph (Fin 10) 2) = 45 / 17`. -/
theorem fractionalCliqueFreeCover_two_kneserGraph_ten_two :
    fractionalCliqueFreeCover 2 (SimpleGraph.kneserGraph (Fin 10) 2) = 45 / 17 := by
  have : Nonempty {s : Finset (Fin 10) // s.card = 2} := nonempty_kneserVerts_of_le (by omega)
  have hc10 : Nat.choose 10 2 = 45 := by decide
  rw [fractionalCliqueFreeCover_eq_div_of_isVertexTransitive
    (kneserGraph_isVertexTransitive (Fin 10) 2) (by omega),
    SimpleGraph.card_finset_card_eq, Fintype.card_fin, hc10,
    maxCliqueFreeCard_two_kneserGraph_ten_two]
  norm_num

end ErdosGallaiTwo

/-! ### 4. Equivalence with the Erdős Matching Conjecture and Conditional Exact Kneser Formulas -/

section ErdosMatchingConjectureEquiv

private lemma cast_max_choose_sub (a b k : ℕ) :
    ((max (((k + 1) * b - 1).choose b) (a.choose b - (a - k).choose b) : ℕ) : ℝ) =
      (max (((k + 1) * b - 1).choose b) (a.choose b - (a - k).choose b) : ℝ) := by
  rw [Nat.cast_max, Nat.cast_sub (Nat.choose_le_choose b (Nat.sub_le a k))]

/-- A set family `ℱ` contains no `k + 1` pairwise disjoint members if and only if
`Finset.setMatchingNum ℱ ≤ k`. -/
theorem forall_isSetMatching_card_ne_succ_iff {α : Type*} {ℱ : Finset (Finset α)} {k : ℕ} :
    (∀ M : Finset (Finset α), Finset.IsSetMatching M ℱ → M.card ≠ k + 1) ↔
      Finset.setMatchingNum ℱ ≤ k := by
  rw [Finset.setMatchingNum_le_iff]
  refine ⟨fun hno M hM ↦ ?_, fun hle M hM ↦ by have := hle M hM; omega⟩
  by_contra hgt
  obtain ⟨N, hNM, hNcard⟩ := Finset.exists_subset_card_eq (by omega : k + 1 ≤ M.card)
  exact hno N (hM.subset hNM) hNcard

/-- Equivalence between `Finset.ErdosMatchingConjecture` and the paper's formulation across all
`1 ≤ b`, `1 ≤ k`, and `(k + 1) * b - 1 ≤ a` (where the boundary case `a = (k + 1) * b - 1` holds
unconditionally since every `b`-uniform family on `Fin a` has size at most `a.choose b`). -/
theorem erdosMatchingConjecture_iff_paper :
    Finset.ErdosMatchingConjecture ↔
      ∀ ⦃a b k : ℕ⦄, 1 ≤ b → 1 ≤ k → (k + 1) * b - 1 ≤ a →
        ∀ ℱ : Finset (Finset (Fin a)), (ℱ : Set (Finset (Fin a))).Sized b →
          Finset.setMatchingNum ℱ ≤ k →
            ℱ.card ≤ max (((k + 1) * b - 1).choose b) (a.choose b - (a - k).choose b) := by
  rw [Finset.erdosMatchingConjecture_iff]
  constructor
  · intro hEMC a b k hb hk ha ℱ hsz hm
    rcases lt_or_ge a ((k + 1) * b) with hlt | hge
    · have ha_eq : a = (k + 1) * b - 1 := by omega
      subst ha_eq
      have hsub : ℱ ⊆ (Finset.univ : Finset (Fin ((k + 1) * b - 1))).powersetCard b :=
        fun A hA ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hsz hA⟩
      have hcard_le : ℱ.card ≤ ((k + 1) * b - 1).choose b := by
        simpa using Finset.card_le_card hsub
      exact hcard_le.trans (le_max_left _ _)
    · have hge' : b * (k + 1) ≤ a := by rwa [Nat.mul_comm]
      have h := (Finset.card_le_erdosMatchingExtremal_fin hsz hm).trans (hEMC hb hk hge')
      rwa [max_comm, Nat.mul_comm b (k + 1)] at h
  · intro hpaper n b k hb hk hn
    obtain ⟨ℱ, hsz, hm, hcard⟩ := Finset.exists_eq_erdosMatchingExtremal n b k
    rw [← hcard, max_comm, Nat.mul_comm b (k + 1)]
    exact hpaper hb hk ((Nat.sub_le _ 1).trans (Nat.mul_comm b (k + 1) ▸ hn)) ℱ hsz hm

/-- Conditional on `Finset.ErdosMatchingConjecture`, $\beta_k(\mathrm{KG}(a, b))$ equals
`max (((k + 1) * b - 1).choose b) (a.choose b - (a - k).choose b)` for `1 ≤ b` and
`1 < k < a / b`. -/
theorem maxCliqueFreeCard_kneserGraph_of_erdosMatchingConjecture
    (hEMC : Finset.ErdosMatchingConjecture) {a b k : ℕ} (hb : 1 ≤ b) (hk₁ : 1 < k)
    (hk₂ : k < a / b) :
    maxCliqueFreeCard k (SimpleGraph.kneserGraph (Fin a) b) =
      max (((k + 1) * b - 1).choose b) (a.choose b - (a - k).choose b) := by
  have hmul : b * (k + 1) ≤ a := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hb).mp (Nat.succ_le_of_lt hk₂)
  have hat := (Finset.erdosMatchingConjecture_def.mp hEMC) hb hk₁.le hmul
  rw [maxCliqueFreeCard_kneserGraph_eq_erdosMatchingExtremal hb,
    (Finset.erdosMatchingConjectureAt_def a b k).mp hat, max_comm, Nat.mul_comm b (k + 1)]

/-- Conditional on `Finset.ErdosMatchingConjecture`, the fractional $(k + 1)$-clique-free cover
number of $\mathrm{KG}(a, b)$ for `1 ≤ b` and `1 < k < a / b` equals
`a.choose b / max (((k + 1) * b - 1).choose b) (a.choose b - (a - k).choose b)`. -/
theorem fractionalCliqueFreeCover_kneserGraph_of_erdosMatchingConjecture
    (hEMC : Finset.ErdosMatchingConjecture) {a b k : ℕ} (hb : 1 ≤ b) (hk₁ : 1 < k)
    (hk₂ : k < a / b) :
    fractionalCliqueFreeCover k (SimpleGraph.kneserGraph (Fin a) b) =
      (a.choose b : ℝ) /
        (max (((k + 1) * b - 1).choose b) (a.choose b - (a - k).choose b) : ℝ) := by
  have hba : b ≤ a := by
    have hmul : (k + 1) * b ≤ a := (Nat.le_div_iff_mul_le hb).mp (Nat.succ_le_of_lt hk₂)
    have h2 : 1 * b ≤ (k + 1) * b := Nat.mul_le_mul_right b (by omega)
    omega
  have : Nonempty {s : Finset (Fin a) // s.card = b} := nonempty_kneserVerts_of_le hba
  rw [fractionalCliqueFreeCover_eq_div_of_isVertexTransitive
    (kneserGraph_isVertexTransitive (Fin a) b) hk₁.le,
    SimpleGraph.card_finset_card_eq, Fintype.card_fin,
    maxCliqueFreeCard_kneserGraph_of_erdosMatchingConjecture hEMC hb hk₁ hk₂,
    cast_max_choose_sub]

end ErdosMatchingConjectureEquiv

/-! ### 5. Upper Bounds for $a:b$-Colorable Graphs, Specialization to $n$-Colorings, and
Non-Vacuity Witnesses -/

section MultiColorableBounds

/-- Clique-number bound for $a:b$-colorable graphs: if `1 ≤ b` and `G.MultiColorable a b`, then
`G.cliqueNum ≤ a / b`. -/
theorem cliqueNum_le_div_of_multiColorable {V : Type*} {G : SimpleGraph V} {a b : ℕ}
    (hb : 1 ≤ b) (hc : G.MultiColorable a b) :
    G.cliqueNum ≤ a / b := by
  obtain ⟨θ⟩ := (SimpleGraph.multiColorable_iff_nonempty_hom_kneserGraph hb).mp hc
  exact (cliqueNum_le_of_hom θ).trans_eq (cliqueNum_kneserGraph_fin a hb)

/-- Unconditional upper bound on the fractional $(k + 1)$-clique-free cover number of
$\mathrm{KG}(a, b)$ for `1 ≤ b` and `1 < k < a / b`. -/
theorem fractionalCliqueFreeCover_kneserGraph_le_max_choose {a b k : ℕ} (hb : 1 ≤ b)
    (hk₁ : 1 < k) (hk₂ : k < a / b) :
    fractionalCliqueFreeCover k (SimpleGraph.kneserGraph (Fin a) b) ≤
      (a.choose b : ℝ) /
        (max (((k + 1) * b - 1).choose b) (a.choose b - (a - k).choose b) : ℝ) := by
  obtain ⟨h2b, ha'_le, _, _⟩ := kneserGraph_largest_sub_cliqueNum_eq hb hk₁ hk₂
  have hba : b ≤ a := by omega
  have : Nonempty {s : Finset (Fin a) // s.card = b} := nonempty_kneserVerts_of_le hba
  have hc_pos : 0 < max (((k + 1) * b - 1).choose b) (a.choose b - (a - k).choose b) :=
    lt_of_lt_of_le (Nat.choose_pos (by omega : b ≤ (k + 1) * b - 1)) (le_max_left _ _)
  have hle := fractionalCliqueFreeCover_le_div_of_isVertexTransitive_of_le
    (kneserGraph_isVertexTransitive (Fin a) b) hk₁.le hc_pos
    (max_choose_le_maxCliqueFreeCard_kneserGraph hb hk₁ hk₂)
  rw [SimpleGraph.card_finset_card_eq, Fintype.card_fin, cast_max_choose_sub] at hle
  exact hle

/-- First bound for $a:b$-colorable graphs: if `1 ≤ b` and `G.MultiColorable a b`, then
`fractionalCliqueFreeCover 1 G ≤ a / b`. -/
theorem fractionalCliqueFreeCover_one_le_of_multiColorable {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a b : ℕ} (hb : 1 ≤ b) (hc : G.MultiColorable a b) :
    fractionalCliqueFreeCover 1 G ≤ (a : ℝ) / (b : ℝ) := by
  by_cases hem : IsEmpty V
  · rw [fractionalCliqueFreeCover_of_isEmpty]
    positivity
  · have : Nonempty V := not_isEmpty_iff.mp hem
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨θ⟩ := (SimpleGraph.multiColorable_iff_nonempty_hom_kneserGraph hb).mp hc
    have hba : b ≤ a := by
      have hle := (θ v₀).1.card_le_univ
      simpa [(θ v₀).2] using hle
    rcases le_or_gt (2 * b) a with hab | hlt
    · exact (fractionalCliqueFreeCover_le_of_hom θ le_rfl).trans_eq
        (fractionalCliqueFreeCover_one_kneserGraph hb hab)
    · have hbot : SimpleGraph.kneserGraph (Fin a) b = ⊥ :=
        SimpleGraph.kneserGraph_eq_bot_of_card_lt_two_mul (by simpa using hlt)
      have hG_cf : G.CliqueFree 2 := by
        rw [SimpleGraph.cliqueFree_two, SimpleGraph.eq_bot_iff_forall_not_adj]
        intro u v hadj
        have h : (⊥ : SimpleGraph {s : Finset (Fin a) // s.card = b}).Adj (θ u) (θ v) :=
          hbot ▸ θ.map_adj hadj
        exact h
      rw [fractionalCliqueFreeCover_eq_one_of_cliqueFree hG_cf]
      have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
      exact (one_le_div hbR).mpr (by exact_mod_cast hba)

/-- Second bound for $a:b$-colorable graphs: if `1 ≤ b`, `G.MultiColorable a b`, and
`1 < k < G.cliqueNum`, then
`fractionalCliqueFreeCover k G ≤
  a.choose b / max (((k + 1) * b - 1).choose b) (a.choose b - (a - k).choose b)`. -/
theorem fractionalCliqueFreeCover_le_of_multiColorable {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a b k : ℕ} (hb : 1 ≤ b) (hc : G.MultiColorable a b)
    (hk₁ : 1 < k) (hk₂ : k < G.cliqueNum) :
    fractionalCliqueFreeCover k G ≤
      (a.choose b : ℝ) /
        (max (((k + 1) * b - 1).choose b) (a.choose b - (a - k).choose b) : ℝ) := by
  obtain ⟨θ⟩ := (SimpleGraph.multiColorable_iff_nonempty_hom_kneserGraph hb).mp hc
  have hk_ab : k < a / b := hk₂.trans_le (cliqueNum_le_div_of_multiColorable hb hc)
  exact (fractionalCliqueFreeCover_le_of_hom θ hk₁.le).trans
    (fractionalCliqueFreeCover_kneserGraph_le_max_choose hb hk₁ hk_ab)

/-- Combined three-part fractional clique-free cover bounds for nonempty finite $a:b$-colorable
graphs (`1 ≤ b`, `G.MultiColorable a b`):
1. `fractionalCliqueFreeCover 1 G ≤ a / b`,
2. `fractionalCliqueFreeCover k G ≤
    a.choose b / max (((k + 1) * b - 1).choose b) (a.choose b - (a - k).choose b)` for
   `1 < k < G.cliqueNum`, and
3. `fractionalCliqueFreeCover G.cliqueNum G = 1`. -/
theorem fractionalCliqueFreeCover_bounds_of_multiColorable {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {a b : ℕ} (hb : 1 ≤ b) (hc : G.MultiColorable a b) :
    fractionalCliqueFreeCover 1 G ≤ (a : ℝ) / (b : ℝ) ∧
      (∀ k : ℕ, 1 < k → k < G.cliqueNum →
        fractionalCliqueFreeCover k G ≤
          (a.choose b : ℝ) /
            (max (((k + 1) * b - 1).choose b) (a.choose b - (a - k).choose b) : ℝ)) ∧
      fractionalCliqueFreeCover G.cliqueNum G = 1 :=
  ⟨fractionalCliqueFreeCover_one_le_of_multiColorable hb hc,
    fun _ hk₁ hk₂ ↦ fractionalCliqueFreeCover_le_of_multiColorable hb hc hk₁ hk₂,
    fractionalCliqueFreeCover_cliqueNum G⟩

/-- Explicit deduction of the $n$-colorable bound `fractionalCliqueFreeCover k G ≤ n / k`
(`1 ≤ k ≤ G.cliqueNum`) from `fractionalCliqueFreeCover_bounds_of_multiColorable` and
`cliqueNum_le_div_of_multiColorable` by specializing to `a = n` and `b = 1`. -/
theorem fractionalCliqueFreeCover_le_div_of_colorable_via_multiColorable {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n k : ℕ} (hc : G.Colorable n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ G.cliqueNum) :
    fractionalCliqueFreeCover k G ≤ (n : ℝ) / (k : ℝ) := by
  have hne : Nonempty V := by
    by_contra hem
    have : IsEmpty V := not_nonempty_iff.mp hem
    rw [G.cliqueNum_of_isEmpty] at hk₂
    omega
  have hmc : G.MultiColorable n 1 := (G.multiColorable_one_iff n).mpr hc
  have hω_le : G.cliqueNum ≤ n := by
    simpa using cliqueNum_le_div_of_multiColorable le_rfl hmc
  have hkn : k ≤ n := hk₂.trans hω_le
  obtain ⟨h1, h2, h3⟩ := fractionalCliqueFreeCover_bounds_of_multiColorable le_rfl hmc
  rcases eq_or_lt_of_le hk₁ with rfl | hk_gt
  · simpa using h1
  · rcases eq_or_lt_of_le hk₂ with hkeq | hk_lt
    · rw [← hkeq] at h3
      rw [h3]
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk₁
      exact (one_le_div hkR).mpr (by exact_mod_cast hkn)
    · have hmid := h2 k hk_gt hk_lt
      rw [← cast_max_choose_sub n 1 k] at hmid
      have hnum : n.choose 1 = n := Nat.choose_one_right n
      have hsub : n - (n - k) = k := by omega
      have hden : max (((k + 1) * 1 - 1).choose 1) (n.choose 1 - (n - k).choose 1) = k := by
        rw [Nat.mul_one, Nat.add_sub_cancel, Nat.choose_one_right, Nat.choose_one_right,
          Nat.choose_one_right, hsub, max_self]
      rwa [hden, hnum] at hmid

/-- Intended-domain witness on $\mathrm{KG}(6, 2)$ at `a = 6, b = 2, k = 2` where the sub-Kneser
clique branch `10` strictly dominates the hitting-star branch `9` (`10 > 9`), strictly improves
Lovász's chromatic bound `3 / 2 < 2`, and is attained with equality. -/
theorem kneserGraph_six_two_clique_branch_witness :
    (SimpleGraph.kneserGraph (Fin 6) 2).MultiColorable 6 2 ∧
      (1 < 2 ∧ 2 < (SimpleGraph.kneserGraph (Fin 6) 2).cliqueNum) ∧
      (Nat.choose 6 2 - Nat.choose (6 - 2) 2 < Nat.choose ((2 + 1) * 2 - 1) 2) ∧
      ((Nat.choose 6 2 : ℝ) /
        (max (Nat.choose ((2 + 1) * 2 - 1) 2) (Nat.choose 6 2 - Nat.choose (6 - 2) 2) : ℝ) <
          ((6 - 2 * 2 + 2 : ℕ) : ℝ) / (2 : ℝ)) ∧
      fractionalCliqueFreeCover 2 (SimpleGraph.kneserGraph (Fin 6) 2) = 3 / 2 := by
  have hc1 : Nat.choose 6 2 = 15 := by decide
  have hc2 : Nat.choose (6 - 2) 2 = 6 := by decide
  have hc3 : Nat.choose ((2 + 1) * 2 - 1) 2 = 10 := by decide
  refine ⟨SimpleGraph.kneserGraph_multiColorable_self 6 2,
    ⟨by omega, by rw [cliqueNum_kneserGraph_six_two]; omega⟩, by decide, ?_,
    fractionalCliqueFreeCover_two_kneserGraph_six_two⟩
  rw [hc1, hc2, hc3]
  norm_num

/-- Intended-domain joint non-vacuity and sharpness witness on $\mathrm{KG}(10, 2)$ at
`a = 10, b = 2, k = 2`: verifies `(kneserGraph (Fin 10) 2).MultiColorable 10 2`,
`1 < 2 ∧ 2 < (kneserGraph (Fin 10) 2).cliqueNum`, strict dominance of the hitting-star branch `17`
over the sub-Kneser clique branch `10`, strict improvement of the `45 / 17` bound over Lovász's
chromatic bound `(10 - 4 + 2) / 2 = 4`, and exact attainment
`fractionalCliqueFreeCover 2 (kneserGraph (Fin 10) 2) = 45 / 17`. -/
theorem kneserGraph_ten_two_joint_nonvacuity_and_improvement :
    (SimpleGraph.kneserGraph (Fin 10) 2).MultiColorable 10 2 ∧
      (1 < 2 ∧ 2 < (SimpleGraph.kneserGraph (Fin 10) 2).cliqueNum) ∧
      (Nat.choose ((2 + 1) * 2 - 1) 2 < Nat.choose 10 2 - Nat.choose (10 - 2) 2) ∧
      ((Nat.choose 10 2 : ℝ) /
        (max (Nat.choose ((2 + 1) * 2 - 1) 2) (Nat.choose 10 2 - Nat.choose (10 - 2) 2) : ℝ) =
          45 / 17) ∧
      ((45 : ℝ) / 17 < ((10 - 2 * 2 + 2 : ℕ) : ℝ) / (2 : ℝ)) ∧
      fractionalCliqueFreeCover 2 (SimpleGraph.kneserGraph (Fin 10) 2) = 45 / 17 := by
  have hc1 : Nat.choose 10 2 = 45 := by decide
  have hc2 : Nat.choose (10 - 2) 2 = 28 := by decide
  have hc3 : Nat.choose ((2 + 1) * 2 - 1) 2 = 10 := by decide
  refine ⟨SimpleGraph.kneserGraph_multiColorable_self 10 2,
    ⟨by omega, by rw [cliqueNum_kneserGraph_ten_two]; omega⟩, by decide, ?_, by norm_num,
    fractionalCliqueFreeCover_two_kneserGraph_ten_two⟩
  rw [hc1, hc2, hc3]
  norm_num

end MultiColorableBounds

end Papers.arxiv_2012_11052
