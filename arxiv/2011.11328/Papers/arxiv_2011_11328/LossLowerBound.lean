module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adarsh Srinivasan, N S Narayanaswamy, "The
   Connected Domination Number of Grids", arXiv:2011.11328 (v1),
   https://arxiv.org/abs/2011.11328v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11328.ExcessBasic
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Loss Lower Bound, Main Lemma Errata, and Bound 1

Tree-based loss lower bound, Case 1 errata counterexample on a non-tree induced
subgraph, parametrized bound 1, and Bound 1 (`⌈mn / 3⌉ ≤ γ_c(G_{n,m})`) (`paper.tex:166-251`):
`loss_ge_of_isTree`, `loss_ge_of_isTree_sub`, `loss_ge_of_isTree_induced`,
`errata_main_loss_counterexample` (`4 × 5` corner-free CDS with a `4`-cycle giving `21 < 25`),
`parametrized_bound_one_tree`, `parametrized_bound_one_tree_sub`,
`parametrized_bound_one_induced`, `parametrized_bound_one_induced_sub`, `card_ge_bound_one`,
`toNat_connectedDominationNumber_ge_bound_one`, and `connectedDominationNumber_ge_bound_one`.
-/

public section

namespace Papers.arxiv_2011_11328

open Combinatorics.Grid SimpleGraph

/-! ### 1. Diagonal Corners and Per-Vertex Count -/

section DiagCorners

private def IsDiagCorner {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (T : SimpleGraph S) (u : S) (q : Fin (n + 2) × Fin (m + 2)) : Prop :=
  let u' := gridAmbientEmbed n m u.1
  (u'.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = u'.1.1) ∧
  (u'.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = u'.2.1) ∧
  ∃ a b : S, T.Adj u a ∧ T.Adj u b ∧
    gridAmbientEmbed n m a.1 = (q.1, u'.2) ∧ gridAmbientEmbed n m b.1 = (u'.1, q.2)

private lemma isDiagCorner_dist_two {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} {u : S} {q : Fin (n + 2) × Fin (m + 2)} (hq : IsDiagCorner T u q) :
    rectGridDist q (gridAmbientEmbed n m u.1) = 2 := by
  obtain ⟨hr, hc, _⟩ := hq; rw [rectGridDist_def]; omega

private lemma isDiagCorner_mem_closedNeighbor {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} {u : S} {q : Fin (n + 2) × Fin (m + 2)} (hq : IsDiagCorner T u q) :
    q ∈ (rectGridGraph (n + 2) (m + 2)).finsetClosedNeighborFinset (ambientSet n m S) := by
  obtain ⟨_, _, a, _, _, _, ha, _⟩ := hq
  refine (SimpleGraph.mem_finsetClosedNeighborFinset _ _ _).mpr
    (Or.inr ⟨gridAmbientEmbed n m a.1, mem_ambientSet.mpr ⟨a.1, a.2, rfl⟩, ?_⟩)
  rw [rectGridGraph_adj, rectGridDist_def, ha]; dsimp only; omega

private lemma isDiagCorner_adj_nbrs {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} {u : S} {q : Fin (n + 2) × Fin (m + 2)} (huq : IsDiagCorner T u q) :
    ∃ a b : S, T.Adj u a ∧ T.Adj u b ∧
      (rectGridGraph (n + 2) (m + 2)).Adj (gridAmbientEmbed n m a.1) q ∧
      (rectGridGraph (n + 2) (m + 2)).Adj (gridAmbientEmbed n m b.1) q ∧
      a.1.1 ≠ b.1.1 ∧ a.1.2 ≠ b.1.2 := by
  obtain ⟨hr, hc, a, b, ha, hb, ha_eq, hb_eq⟩ := huq
  refine ⟨a, b, ha, hb,
    by rw [ha_eq, rectGridGraph_adj, rectGridDist_def]; dsimp only; omega,
    by rw [hb_eq, rectGridGraph_adj, rectGridDist_def]; dsimp only; omega, ?_, ?_⟩
  · intro h; simp only [Prod.ext_iff, Fin.ext_iff, fst_gridAmbientEmbed, snd_gridAmbientEmbed]
      at hr ha_eq hb_eq; have := congrArg Fin.val h; omega
  · intro h; simp only [Prod.ext_iff, Fin.ext_iff, fst_gridAmbientEmbed, snd_gridAmbientEmbed]
      at hc ha_eq hb_eq; have := congrArg Fin.val h; omega

private lemma isDiagCorner_nbr_cases {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) {u w : S}
    {q : Fin (n + 2) × Fin (m + 2)} (huq : IsDiagCorner T u q)
    (hwq : (rectGridGraph (n + 2) (m + 2)).Adj (gridAmbientEmbed n m w.1) q)
    (huw : T.Adj u w) :
    gridAmbientEmbed n m w.1 = (q.1, (gridAmbientEmbed n m u.1).2) ∨
      gridAmbientEmbed n m w.1 = ((gridAmbientEmbed n m u.1).1, q.2) := by
  obtain ⟨hr, hc, _⟩ := huq
  have huw' := gridAmbientEmbed_adj.mpr (inducedGraph_adj.mp (hTle huw))
  rw [rectGridGraph_adj, rectGridDist_def] at hwq huw'
  by_cases h1 : (gridAmbientEmbed n m w.1).1 = q.1
  · left; have := congrArg Fin.val h1; exact Prod.ext h1 (Fin.ext (by dsimp only; omega))
  · right; have : (gridAmbientEmbed n m w.1).1.1 ≠ q.1.1 := fun h ↦ h1 (Fin.ext h)
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

private lemma diagCorner_unique_vert {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) {u₁ u₂ w₁ w₂ : S}
    {q : Fin (n + 2) × Fin (m + 2)} (h1 : IsDiagCorner T u₁ q) (h2 : IsDiagCorner T u₂ q)
    (hw₁q : (rectGridGraph (n + 2) (m + 2)).Adj (gridAmbientEmbed n m w₁.1) q)
    (hw₂q : (rectGridGraph (n + 2) (m + 2)).Adj (gridAmbientEmbed n m w₂.1) q)
    (hrne : w₁.1.1 ≠ w₂.1.1) (hcne : w₁.1.2 ≠ w₂.1.2)
    (h1a : T.Adj u₁ w₁) (h1b : T.Adj u₁ w₂) (h2a : T.Adj u₂ w₁) (h2b : T.Adj u₂ w₂) :
    u₁ = u₂ := by
  have h1a' := isDiagCorner_nbr_cases hTle h1 hw₁q h1a
  have h1b' := isDiagCorner_nbr_cases hTle h1 hw₂q h1b
  have h2a' := isDiagCorner_nbr_cases hTle h2 hw₁q h2a
  have h2b' := isDiagCorner_nbr_cases hTle h2 hw₂q h2b
  have hr_ne : ∀ {u}, IsDiagCorner T u q → (gridAmbientEmbed n m u.1).1 ≠ q.1 :=
    fun hu h ↦ by have := hu.1; have := congrArg Fin.val h; omega
  have hne1 : (gridAmbientEmbed n m w₁.1).1 ≠ (gridAmbientEmbed n m w₂.1).1 := fun h ↦ hrne
    (Fin.ext (by have := congrArg Fin.val h; simp only [fst_gridAmbientEmbed] at this; omega))
  have hne2 : (gridAmbientEmbed n m w₁.1).2 ≠ (gridAmbientEmbed n m w₂.1).2 := fun h ↦ hcne
    (Fin.ext (by have := congrArg Fin.val h; simp only [snd_gridAmbientEmbed] at this; omega))
  apply Subtype.ext; by_cases hq1 : (gridAmbientEmbed n m w₁.1).1 = q.1
  · have ha1 := h1a'.resolve_right fun h ↦ hr_ne h1 ((congrArg Prod.fst h).symm.trans hq1)
    have ha2 := h2a'.resolve_right fun h ↦ hr_ne h2 ((congrArg Prod.fst h).symm.trans hq1)
    have hb1 := h1b'.resolve_left fun h ↦ hne1 (hq1.trans (congrArg Prod.fst h).symm)
    have hb2 := h2b'.resolve_left fun h ↦ hne1 (hq1.trans (congrArg Prod.fst h).symm)
    simp only [Prod.ext_iff, Fin.ext_iff, fst_gridAmbientEmbed, snd_gridAmbientEmbed]
      at ha1 ha2 hb1 hb2; ext <;> omega
  · have ha1 := h1a'.resolve_left fun h ↦ hq1 (by rw [h])
    have ha2 := h2a'.resolve_left fun h ↦ hq1 (by rw [h])
    have hq2 := congrArg Prod.snd ha1; dsimp only at hq2
    have hb1 := h1b'.resolve_right fun h ↦ hne2 (hq2.trans (congrArg Prod.snd h).symm)
    have hb2 := h2b'.resolve_right fun h ↦ hne2 (hq2.trans (congrArg Prod.snd h).symm)
    simp only [Prod.ext_iff, Fin.ext_iff, fst_gridAmbientEmbed, snd_gridAmbientEmbed]
      at ha1 ha2 hb1 hb2; ext <;> omega

private lemma card_isDiagCorner_eq {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (hcard : 2 ≤ S.card) {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree)
    (u : S) [DecidableRel T.Adj] [DecidablePred fun x : S ↦ IsBend T x]
    [DecidablePred fun q : Fin (n + 2) × Fin (m + 2) ↦ IsDiagCorner T u q] :
    (Finset.univ.filter fun q ↦ IsDiagCorner T u q).card =
      (if IsBend T u then 1 else 0) +
        2 * (if T.degree u = 3 then 1 else 0) + 4 * (if T.degree u = 4 then 1 else 0) := by
  let vertNbrs : Finset S := (T.neighborFinset u).filter fun a ↦ a.1.2 = u.1.2
  let horizNbrs : Finset S := (T.neighborFinset u).filter fun b ↦ b.1.1 = u.1.1
  have hprod : (Finset.univ.filter fun q ↦ IsDiagCorner T u q).card =
      vertNbrs.card * horizNbrs.card := by
    rw [← Finset.card_product]
    refine (Finset.card_bij
      (fun ab _ ↦ ((gridAmbientEmbed n m ab.1.1).1, (gridAmbientEmbed n m ab.2.1).2))
      ?_ ?_ ?_).symm
    · rintro ⟨a, b⟩ hab
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
        SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hab
      dsimp only at hab; obtain ⟨⟨hadj_a, ha_col⟩, ⟨hadj_b, hb_row⟩⟩ := hab
      have hga := inducedGraph_adj.mp (hTle hadj_a); have hgb := inducedGraph_adj.mp (hTle hadj_b)
      rw [rectGridGraph_adj, rectGridDist_def] at hga hgb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨by simp only [fst_gridAmbientEmbed]; rw [ha_col] at hga; omega,
          by simp only [snd_gridAmbientEmbed]; rw [hb_row] at hgb; omega,
          a, b, hadj_a, hadj_b, Prod.ext rfl (Fin.ext (by simp [ha_col])),
          Prod.ext (Fin.ext (by simp [hb_row])) rfl⟩⟩
    · rintro ⟨a₁, b₁⟩ hab₁ ⟨a₂, b₂⟩ hab₂ heq
      rw [Finset.mem_product] at hab₁ hab₂
      change a₁ ∈ vertNbrs ∧ b₁ ∈ horizNbrs at hab₁
      change a₂ ∈ vertNbrs ∧ b₂ ∈ horizNbrs at hab₂
      change ((gridAmbientEmbed n m a₁.1).1, (gridAmbientEmbed n m b₁.1).2) =
        ((gridAmbientEmbed n m a₂.1).1, (gridAmbientEmbed n m b₂.1).2) at heq
      rw [Finset.mem_filter, Finset.mem_filter] at hab₁ hab₂
      simp only [Prod.ext_iff, Fin.ext_iff, fst_gridAmbientEmbed, snd_gridAmbientEmbed] at heq
      have ha12 : a₁ = a₂ := Subtype.ext (Prod.ext (Fin.ext (by omega))
        (hab₁.1.2.trans hab₂.1.2.symm))
      have hb12 : b₁ = b₂ := Subtype.ext (Prod.ext (hab₁.2.2.trans hab₂.2.2.symm)
        (Fin.ext (by omega)))
      exact Prod.ext ha12 hb12
    · intro q hq; obtain ⟨_, _, a, b, hadj_a, hadj_b, ha_eq, hb_eq⟩ := (Finset.mem_filter.mp hq).2
      have ha_col : a.1.2 = u.1.2 := Fin.ext (by
        have := congrArg (fun x : _ × _ ↦ x.2.1) ha_eq; simp at this; omega)
      have hb_row : b.1.1 = u.1.1 := Fin.ext (by
        have := congrArg (fun x : _ × _ ↦ x.1.1) hb_eq; simp at this; omega)
      refine ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_a, ha_col⟩, Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_b, hb_row⟩⟩, ?_⟩
      have h1 := congrArg Prod.fst ha_eq; have h2 := congrArg Prod.snd hb_eq
      exact Prod.ext h1 h2
  have hsum_deg : vertNbrs.card + horizNbrs.card = T.degree u := by
    have hunion : T.neighborFinset u = vertNbrs ∪ horizNbrs := Finset.ext fun w ↦ by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      refine ⟨fun hw ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases rectGridGraph_adj_iff.mp (inducedGraph_adj.mp (hTle hw)) with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inr ⟨hw, h.symm⟩
      · exact Or.inl ⟨hw, h.symm⟩
    have hdisj : Disjoint vertNbrs horizNbrs := Finset.disjoint_left.mpr fun w hwV hwH ↦ by
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hwV hwH
      exact T.ne_of_adj hwV.1 (Subtype.ext (Prod.ext hwH.2.symm hwV.2.symm))
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hunion, Finset.card_union_of_disjoint hdisj]
  have hv_le : vertNbrs.card ≤ 2 := by
    simpa using Finset.card_le_card_of_injOn (fun a ↦ decide (a.1.1.1 < u.1.1.1))
      (fun _ _ ↦ Finset.mem_univ _) fun a₁ ha₁ a₂ ha₂ heq ↦ by
        rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at ha₁ ha₂
        have hg₁ := inducedGraph_adj.mp (hTle ha₁.1); have hg₂ := inducedGraph_adj.mp (hTle ha₂.1)
        rw [rectGridGraph_adj, rectGridDist_def, ha₁.2] at hg₁
        rw [rectGridGraph_adj, rectGridDist_def, ha₂.2] at hg₂
        rw [decide_eq_decide] at heq
        by_cases h1 : a₁.1.1.1 < u.1.1.1
        · have h2 := heq.mp h1
          exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (ha₁.2.trans ha₂.2.symm))
        · have h2 : ¬ a₂.1.1.1 < u.1.1.1 := fun h ↦ h1 (heq.mpr h)
          exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (ha₁.2.trans ha₂.2.symm))
  have hh_le : horizNbrs.card ≤ 2 := by
    simpa using Finset.card_le_card_of_injOn (fun b ↦ decide (b.1.2.1 < u.1.2.1))
      (fun _ _ ↦ Finset.mem_univ _) fun b₁ hb₁ b₂ hb₂ heq ↦ by
        rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hb₁ hb₂
        have hg₁ := inducedGraph_adj.mp (hTle hb₁.1); have hg₂ := inducedGraph_adj.mp (hTle hb₂.1)
        rw [rectGridGraph_adj, rectGridDist_def, hb₁.2] at hg₁
        rw [rectGridGraph_adj, rectGridDist_def, hb₂.2] at hg₂
        rw [decide_eq_decide] at heq
        by_cases h1 : b₁.1.2.1 < u.1.2.1
        · have h2 := heq.mp h1
          exact Subtype.ext (Prod.ext (hb₁.2.trans hb₂.2.symm) (Fin.ext (by omega)))
        · have h2 : ¬ b₂.1.2.1 < u.1.2.1 := fun h ↦ h1 (heq.mpr h)
          exact Subtype.ext (Prod.ext (hb₁.2.trans hb₂.2.symm) (Fin.ext (by omega)))
  have hbend : IsBend T u ↔ T.degree u = 2 ∧ 0 < horizNbrs.card ∧ 0 < vertNbrs.card := by
    rw [isBend_iff_degree_two, Finset.card_pos, Finset.card_pos]; simp only [Finset.Nonempty,
      Finset.mem_filter, SimpleGraph.mem_neighborFinset, vertNbrs, horizNbrs]
  have hpos := degree_pos_of_connected hT.connected hcard u
  have hle4 := degree_le_four_of_le hTle u; rw [hprod]
  rcases (by omega : vertNbrs.card = 0 ∨ vertNbrs.card = 1 ∨ vertNbrs.card = 2) with
      hv | hv | hv <;>
    rcases (by omega : horizNbrs.card = 0 ∨ horizNbrs.card = 1 ∨ horizNbrs.card = 2) with
      hh | hh | hh <;> simp only [hv, hh] at hsum_deg hpos hle4 hbend ⊢
  all_goals first | omega | (split_ifs <;> simp_all)

private lemma sum_card_isDiagCorner {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (hcard : 2 ≤ S.card) {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree)
    [∀ u : S, DecidablePred fun q : Fin (n + 2) × Fin (m + 2) ↦ IsDiagCorner T u q] :
    ∑ u : S, (Finset.univ.filter fun q ↦ IsDiagCorner T u q).card =
      bendCount T + 2 * degThreeCount T + 4 * degFourCount T := by
  classical
  rw [Finset.sum_congr rfl fun u _ ↦ card_isDiagCorner_eq hcard hTle hT u]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
  rw [← bendCount_eq_card_filter T, ← degThreeCount_eq_card_filter_degree T,
    ← degFourCount_eq_card_filter_degree T]

end DiagCorners

/-! ### 2. Local Corner-Join Graphs and Acyclicity -/

section LocalCornerGraphs

private def CornerJoinAdj {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (T : SimpleGraph S) (q : Fin (n + 2) × Fin (m + 2)) (x y : S) : Prop :=
  (rectGridGraph (n + 2) (m + 2)).Adj (gridAmbientEmbed n m x.1) q ∧
  (rectGridGraph (n + 2) (m + 2)).Adj (gridAmbientEmbed n m y.1) q ∧
  x.1.1 ≠ y.1.1 ∧ x.1.2 ≠ y.1.2 ∧ ∃ u : S, IsDiagCorner T u q ∧ T.Adj u x ∧ T.Adj u y

private lemma edge_of_diagCorner_eq {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) {q : Fin (n + 2) × Fin (m + 2)}
    {α : Type*} (φ : α ↪ S) {x₁ y₁ x₂ y₂ : α} {uS : S} (huS : IsDiagCorner T uS q)
    (h1x : (rectGridGraph (n + 2) (m + 2)).Adj (gridAmbientEmbed n m (φ x₁).1) q)
    (h1y : (rectGridGraph (n + 2) (m + 2)).Adj (gridAmbientEmbed n m (φ y₁).1) q)
    (h2x : (rectGridGraph (n + 2) (m + 2)).Adj (gridAmbientEmbed n m (φ x₂).1) q)
    (h2y : (rectGridGraph (n + 2) (m + 2)).Adj (gridAmbientEmbed n m (φ y₂).1) q)
    (hr1 : (φ x₁).1.1 ≠ (φ y₁).1.1) (hr2 : (φ x₂).1.1 ≠ (φ y₂).1.1)
    (t1x : T.Adj uS (φ x₁)) (t1y : T.Adj uS (φ y₁))
    (t2x : T.Adj uS (φ x₂)) (t2y : T.Adj uS (φ y₂)) : s(x₁, y₁) = s(x₂, y₂) := by
  have hx1' := isDiagCorner_nbr_cases hTle huS h1x t1x
  have hy1' := isDiagCorner_nbr_cases hTle huS h1y t1y
  have hx2' := isDiagCorner_nbr_cases hTle huS h2x t2x
  have hy2' := isDiagCorner_nbr_cases hTle huS h2y t2y
  have inj_eq : ∀ a b : α, gridAmbientEmbed n m (φ a).1 = gridAmbientEmbed n m (φ b).1 →
      a = b := fun a b h ↦ φ.injective (Subtype.ext (gridAmbientEmbed_inj.mp h))
  have hr_ne : ∀ x y : α, (φ x).1.1 ≠ (φ y).1.1 →
      (gridAmbientEmbed n m (φ x).1).1.1 ≠ (gridAmbientEmbed n m (φ y).1).1.1 :=
    fun x y h heq ↦ h (Fin.ext (by simpa [fst_gridAmbientEmbed] using heq))
  rw [Sym2.eq_iff]
  rcases hx1' with hx1' | hx1' <;> rcases hy1' with hy1' | hy1' <;>
      rcases hx2' with hx2' | hx2' <;> rcases hy2' with hy2' | hy2'
  all_goals
    try exact absurd (congrArg (fun p : _ × _ ↦ p.1.1) (hx1'.trans hy1'.symm)) (hr_ne _ _ hr1)
    try exact absurd (congrArg (fun p : _ × _ ↦ p.1.1) (hx2'.trans hy2'.symm)) (hr_ne _ _ hr2)
  all_goals first
    | exact Or.inl ⟨inj_eq _ _ (hx1'.trans hx2'.symm), inj_eq _ _ (hy1'.trans hy2'.symm)⟩
    | exact Or.inr ⟨inj_eq _ _ (hx1'.trans hy2'.symm), inj_eq _ _ (hy1'.trans hx2'.symm)⟩

private lemma nodup_filterMap_of_nodup_map {α β γ : Type*} (f : α → Option β) (g : α → γ)
    (L : List α) (hL : (L.map g).Nodup)
    (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → g a₁ = g a₂) : (L.filterMap f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at hL; have ih' := ih hL.2
    cases hfa : f a with
    | none => simpa [List.filterMap_cons, hfa] using ih'
    | some b =>
      rw [List.filterMap_cons, hfa, List.nodup_cons]; refine ⟨fun hmem ↦ ?_, ih'⟩
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hmem
      exact hL.1 (hinj a a' b hfa hfa' ▸ List.mem_map_of_mem ha')

private noncomputable def expandStepMid {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} [DecidableRel T.Adj] (q : Fin (n + 2) × Fin (m + 2)) {α : Type*}
    {H : SimpleGraph α} (φ : α ↪ S) (hadj : ∀ {x y : α}, H.Adj x y →
      T.Adj (φ x) (φ y) ∨ CornerJoinAdj T q (φ x) (φ y)) {x y : α} (h : H.Adj x y) : Option S :=
  if hTxy : T.Adj (φ x) (φ y) then none else some ((hadj h).resolve_left hTxy).2.2.2.2.choose

private noncomputable def expandWalk {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} [DecidableRel T.Adj] (q : Fin (n + 2) × Fin (m + 2)) {α : Type*}
    {H : SimpleGraph α} (φ : α ↪ S) (hadj : ∀ {x y : α}, H.Adj x y →
      T.Adj (φ x) (φ y) ∨ CornerJoinAdj T q (φ x) (φ y)) :
    ∀ {a b : α}, H.Walk a b → T.Walk (φ a) (φ b)
  | _, _, .nil => .nil
  | _, _, @Walk.cons _ _ a b _ h p =>
    if hTxy : T.Adj (φ a) (φ b) then .cons hTxy (expandWalk q φ hadj p)
    else have hu := ((hadj h).resolve_left hTxy).2.2.2.2.choose_spec
      .cons hu.2.1.symm (.cons hu.2.2 (expandWalk q φ hadj p))

private lemma length_le_expandWalk {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} [DecidableRel T.Adj] (q : Fin (n + 2) × Fin (m + 2)) {α : Type*}
    {H : SimpleGraph α} (φ : α ↪ S) (hadj : ∀ {x y : α}, H.Adj x y →
      T.Adj (φ x) (φ y) ∨ CornerJoinAdj T q (φ x) (φ y))
    {a b : α} (p : H.Walk a b) : p.length ≤ (expandWalk q φ hadj p).length := by
  induction p with
  | nil => simp [expandWalk]
  | @cons _ _ _ h p ih => dsimp [expandWalk]; split_ifs <;> simp only [Walk.length_cons] <;> omega

private lemma expandWalk_support_perm {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} [DecidableRel T.Adj] (q : Fin (n + 2) × Fin (m + 2)) {α : Type*}
    {H : SimpleGraph α} (φ : α ↪ S) (hadj : ∀ {x y : α}, H.Adj x y →
      T.Adj (φ x) (φ y) ∨ CornerJoinAdj T q (φ x) (φ y)) {a b : α} (p : H.Walk a b) :
    List.Perm (expandWalk q φ hadj p).support.tail
      (p.support.tail.map φ ++ p.darts.filterMap fun d ↦ expandStepMid q φ hadj d.adj) := by
  have hsup_eq : ∀ {x y : S} (w : T.Walk x y), w.support = x :: w.support.tail :=
    fun w ↦ by cases w <;> rfl
  induction p with
  | nil => simp [expandWalk]
  | @cons a b c h p ih =>
    have hsup : (Walk.cons h p).support.tail = b :: p.support.tail := by cases p <;> rfl
    rw [hsup, List.map_cons, Walk.darts_cons, List.filterMap_cons]; dsimp only [expandWalk]
    split_ifs with hTxy
    · have hs : (Walk.cons hTxy (expandWalk q φ hadj p)).support.tail =
          φ b :: (expandWalk q φ hadj p).support.tail := by
        rw [Walk.support_cons, List.tail_cons]; exact hsup_eq _
      simpa [expandStepMid, hTxy, hs] using ih.cons (φ b)
    · set u := ((hadj h).resolve_left hTxy).2.2.2.2.choose
      set hu := ((hadj h).resolve_left hTxy).2.2.2.2.choose_spec
      have hs : (Walk.cons hu.2.1.symm (Walk.cons hu.2.2 (expandWalk q φ hadj p))).support.tail =
          u :: φ b :: (expandWalk q φ hadj p).support.tail := by
        rw [Walk.support_cons, List.tail_cons, Walk.support_cons]
        exact congrArg (u :: ·) (hsup_eq _)
      have hmid : expandStepMid q φ hadj h = some u := by simp [expandStepMid, hTxy]; rfl
      rw [hs, hmid]; dsimp only
      refine ((ih.cons (φ b)).cons u).trans ((List.Perm.swap (φ b) u _).trans
        ((List.perm_middle (l₁ := p.support.tail.map φ) (a := u)
          (l₂ := p.darts.filterMap fun d ↦ expandStepMid q φ hadj d.adj)).symm.cons (φ b)))

private lemma isAcyclic_of_diagCorner_embed {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree)
    (q : Fin (n + 2) × Fin (m + 2)) {α : Type*} (H : SimpleGraph α) (φ : α ↪ S)
    (hdist : ∀ x : α, rectGridDist q (gridAmbientEmbed n m (φ x).1) ≤ 1)
    (hadj : ∀ {x y : α}, H.Adj x y → T.Adj (φ x) (φ y) ∨ CornerJoinAdj T q (φ x) (φ y)) :
    H.IsAcyclic := by
  classical
  intro x₀ c hc
  let dartMid : H.Dart → Option S := fun d ↦ expandStepMid q φ hadj d.adj
  have hmid_spec : ∀ {d : H.Dart} {u : S}, dartMid d = some u →
      (rectGridGraph (n + 2) (m + 2)).Adj (gridAmbientEmbed n m (φ d.fst).1) q ∧
      (rectGridGraph (n + 2) (m + 2)).Adj (gridAmbientEmbed n m (φ d.snd).1) q ∧
      (φ d.fst).1.1 ≠ (φ d.snd).1.1 ∧ (φ d.fst).1.2 ≠ (φ d.snd).1.2 ∧
      IsDiagCorner T u q ∧ T.Adj u (φ d.fst) ∧ T.Adj u (φ d.snd) := by
    intro d u hd; dsimp only [dartMid, expandStepMid] at hd; split_ifs at hd with hTxy
    obtain rfl := Option.some.inj hd; have hdiag := (hadj d.adj).resolve_left hTxy
    exact ⟨hdiag.1, hdiag.2.1, hdiag.2.2.1, hdiag.2.2.2.1, hdiag.2.2.2.2.choose_spec⟩
  have hinj_mid : ∀ d₁ d₂ u, dartMid d₁ = some u → dartMid d₂ = some u → d₁.edge = d₂.edge := by
    intro d₁ d₂ u hd₁ hd₂
    obtain ⟨h1x, h1y, hr1, _, hu1, t1x, t1y⟩ := hmid_spec hd₁
    obtain ⟨h2x, h2y, hr2, _, _, t2x, t2y⟩ := hmid_spec hd₂
    exact edge_of_diagCorner_eq hTle φ hu1 h1x h1y h2x h2y hr1 hr2 t1x t1y t2x t2y
  have hnodup_mid : (c.darts.filterMap dartMid).Nodup :=
    nodup_filterMap_of_nodup_map dartMid Dart.edge c.darts
      (by simpa [Walk.edges] using hc.isTrail.edges_nodup) hinj_mid
  have hdisj : List.Disjoint (c.support.tail.map φ) (c.darts.filterMap dartMid) := by
    intro z hz1 hz2
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz1; obtain ⟨d, _, hd⟩ := List.mem_filterMap.mp hz2
    have hd1 := hdist y; have hd2 := isDiagCorner_dist_two (hmid_spec hd).2.2.2.2.1; omega
  have hlen3 : 3 ≤ (expandWalk q φ hadj c).length :=
    hc.three_le_length.trans (length_le_expandWalk q φ hadj c)
  refine hT.isAcyclic _ (Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hlen3⟩)
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil _
    (Walk.not_nil_iff_lt_length.mpr (by omega))]
  exact ((expandWalk_support_perm q φ hadj c).nodup_iff).mpr (List.nodup_append.mpr
    ⟨hc.support_nodup.map φ.injective, hnodup_mid, fun a ha b hb hab ↦ hdisj ha (hab ▸ hb)⟩)

private lemma card_ambientNbrs_eq {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {q : Fin (n + 2) × Fin (m + 2)}
    (hqN : q ∈ (rectGridGraph (n + 2) (m + 2)).finsetClosedNeighborFinset (ambientSet n m S)) :
    Fintype.card {w : S // (rectGridGraph (n + 2) (m + 2)).Adj (gridAmbientEmbed n m w.1) q} =
      (if q ∈ ambientSet n m S then 0 else 1) + vertexLoss n m S q := by
  classical
  let G' := rectGridGraph (n + 2) (m + 2)
  have hv : 1 + vertexLoss n m S q = (G'.closedNeighborFinset q ∩ ambientSet n m S).card :=
    one_add_vertexLoss_of_mem_finsetClosedNeighborFinset hqN
  have hbij : Fintype.card {w : S // G'.Adj (gridAmbientEmbed n m w.1) q} =
      ((G'.closedNeighborFinset q ∩ ambientSet n m S).erase q).card := by
    rw [← Finset.card_univ]; refine Finset.card_bij (fun w _ ↦ gridAmbientEmbed n m w.1.1)
      (fun w _ ↦ Finset.mem_erase.mpr ⟨fun heq ↦ G'.ne_of_adj w.2 heq, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_closedNeighborFinset _ _ _).mpr (Or.inr w.2.symm),
          mem_ambientSet.mpr ⟨w.1.1, w.1.2, rfl⟩⟩⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.ext (gridAmbientEmbed_inj.mp heq)))
      (fun x hx ↦ by
        rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_closedNeighborFinset,
          mem_ambientSet] at hx
        obtain ⟨hne, hmem, u, huS, rfl⟩ := hx
        exact ⟨⟨⟨u, huS⟩, (hmem.resolve_left hne).symm⟩, Finset.mem_univ _, rfl⟩)
  rw [hbij]; split_ifs with hqA
  · have hqB : q ∈ G'.closedNeighborFinset q ∩ ambientSet n m S :=
      Finset.mem_inter.mpr ⟨SimpleGraph.self_mem_closedNeighborFinset G' q, hqA⟩
    have := Finset.card_erase_add_one hqB; omega
  · rw [Finset.erase_eq_of_notMem fun h ↦ hqA (Finset.mem_inter.mp h).2]; omega

private lemma card_diagFin_le {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) {q : Fin (n + 2) × Fin (m + 2)}
    {α : Type*} (H : SimpleGraph α) (φ : α ↪ S) [DecidablePred fun u : S ↦ IsDiagCorner T u q]
    (hwit : ∀ u : S, IsDiagCorner T u q → ∃ a b : α,
      H.Adj a b ∧ CornerJoinAdj T q (φ a) (φ b) ∧ T.Adj u (φ a) ∧ T.Adj u (φ b)) :
    ∃ E₂ : Finset (Sym2 α), (E₂ : Set (Sym2 α)) ⊆ H.edgeSet ∧
      E₂.card = (Finset.univ.filter fun u : S ↦ IsDiagCorner T u q).card ∧
      ∀ e ∈ E₂, ∃ a b : α, e = s(a, b) ∧ CornerJoinAdj T q (φ a) (φ b) := by
  classical
  let diagFin := Finset.univ.filter fun u : S ↦ IsDiagCorner T u q
  have hw : ∀ u ∈ diagFin, ∃ e : Sym2 α, e ∈ H.edgeSet ∧ ∃ a b : α, e = s(a, b) ∧
      IsDiagCorner T u q ∧ CornerJoinAdj T q (φ a) (φ b) ∧ T.Adj u (φ a) ∧ T.Adj u (φ b) :=
    fun u hu ↦ let ⟨a, b, hab, hcj, ha, hb⟩ := hwit u (Finset.mem_filter.mp hu).2
    ⟨s(a, b), hab, a, b, rfl, (Finset.mem_filter.mp hu).2, hcj, ha, hb⟩
  refine ⟨diagFin.attach.image fun u ↦ (hw u.1 u.2).choose, fun e he ↦ ?_, ?_, fun e he ↦ ?_⟩
  · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact (hw u.1 u.2).choose_spec.1
  · rw [Finset.card_image_of_injective _ fun u₁ u₂ heq ↦ by
      obtain ⟨_, a₁, b₁, he₁, hu₁, hcj₁, ha₁, hb₁⟩ := (hw u₁.1 u₁.2).choose_spec
      obtain ⟨_, a₂, b₂, he₂, hu₂, hcj₂, ha₂, hb₂⟩ := (hw u₂.1 u₂.2).choose_spec
      have hs : s(a₁, b₁) = s(a₂, b₂) := he₁.symm.trans (heq.trans he₂); rw [Sym2.eq_iff] at hs
      have h_adj : T.Adj u₂.1 (φ a₁) ∧ T.Adj u₂.1 (φ b₁) := by
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨ha₂, hb₂⟩; exact ⟨hb₂, ha₂⟩]
      exact Subtype.ext (diagCorner_unique_vert hTle hu₁ hu₂ hcj₁.1 hcj₁.2.1
        hcj₁.2.2.1 hcj₁.2.2.2.1 ha₁ hb₁ h_adj.1 h_adj.2), Finset.card_attach]
  · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_, a, b, he_eq, _, hcj, _⟩ := (hw u.1 u.2).choose_spec; exact ⟨a, b, he_eq, hcj⟩

private lemma diagCorner_witness {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} {q : Fin (n + 2) × Fin (m + 2)} {u : S} (huq : IsDiagCorner T u q) :
    ∃ a b : {w : S // (rectGridGraph (n + 2) (m + 2)).Adj (gridAmbientEmbed n m w.1) q},
      CornerJoinAdj T q a.1 b.1 ∧ T.Adj u a.1 ∧ T.Adj u b.1 := by
  obtain ⟨a, b, ha, hb, haq, hbq, hrab, hcab⟩ := isDiagCorner_adj_nbrs huq
  exact ⟨⟨a, haq⟩, ⟨b, hbq⟩, ⟨haq, hbq, hrab, hcab, u, huq, ha, hb⟩, ha, hb⟩

private lemma vertex_case_bound {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree) (v : S)
    [DecidableRel T.Adj] [DecidablePred fun u : S ↦ IsDiagCorner T u (gridAmbientEmbed n m v.1)] :
    let q := gridAmbientEmbed n m v.1
    T.degree v + (Finset.univ.filter fun u : S ↦ IsDiagCorner T u q).card ≤
      vertexLoss n m S q := by
  classical
  intro q; let G' := rectGridGraph (n + 2) (m + 2)
  let Mq := {w : S // G'.Adj (gridAmbientEmbed n m w.1) q}
  have hqA : q ∈ ambientSet n m S := mem_ambientSet.mpr ⟨v.1, v.2, rfl⟩
  have hqN : q ∈ G'.finsetClosedNeighborFinset (ambientSet n m S) :=
    (SimpleGraph.mem_finsetClosedNeighborFinset _ _ _).mpr (Or.inl hqA)
  have hcard_Mq : Fintype.card Mq = vertexLoss n m S q := by
    have h := card_ambientNbrs_eq hqN
    rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hqA), zero_add] at h; exact h
  let Fq : SimpleGraph (Option Mq) :=
    { Adj := fun x y ↦ match x, y with
        | none, some w | some w, none => T.Adj v w.1
        | some w₁, some w₂ => CornerJoinAdj T q w₁.1 w₂.1 | none, none => False
      symm := ⟨fun x y h ↦ by
        cases x <;> cases y <;> dsimp only at h ⊢ <;>
          first | exact h | exact ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.symm,
            let ⟨u, hu1, hu2, hu3⟩ := h.2.2.2.2; ⟨u, hu1, hu3, hu2⟩⟩⟩
      loopless := ⟨fun x h ↦ by cases x <;> dsimp only at h; exact h.2.2.1 rfl⟩ }
  have hφ_inj : Function.Injective (Option.elim · v Subtype.val : Option Mq → S) := by
    rintro (_ | w) (_ | w') h
    · rfl
    · exact absurd (congrArg (gridAmbientEmbed n m ∘ Subtype.val) h) (G'.ne_of_adj w'.2.symm)
    · exact absurd (congrArg (gridAmbientEmbed n m ∘ Subtype.val) h).symm
        (G'.ne_of_adj w.2.symm)
    · exact congrArg some (Subtype.ext h)
  let φ : Option Mq ↪ S := ⟨_, hφ_inj⟩
  have hFq_acyc : Fq.IsAcyclic := isAcyclic_of_diagCorner_embed hTle hT q Fq φ
    (fun x ↦ match x with
      | none => by change rectGridDist q (gridAmbientEmbed n m v.1) ≤ 1; simp [q]
      | some w => by
        have hgw := w.2; rw [rectGridGraph_adj, rectGridDist_comm] at hgw
        change rectGridDist q (gridAmbientEmbed n m w.1.1) ≤ 1; omega)
    (fun {x y} hxy ↦ match x, y, hxy with
      | none, some _, hxy => Or.inl hxy
      | some _, none, hxy => Or.inl (show T.Adj v _ from hxy).symm
      | some _, some _, hxy => Or.inr hxy)
  obtain ⟨E₂, hsub2, hE2_card, hE2_spec⟩ := card_diagFin_le hTle Fq φ fun u huq ↦ by
    obtain ⟨a, b, hcj, ha, hb⟩ := diagCorner_witness huq; exact ⟨some a, some b, hcj, hcj, ha, hb⟩
  let E₁ : Finset (Sym2 (Option Mq)) := (T.neighborFinset v).attach.image fun w ↦
    s((none : Option Mq), some ⟨w.1, (gridAmbientEmbed_adj.mpr (inducedGraph_adj.mp
      (hTle ((SimpleGraph.mem_neighborFinset _ _ _).mp w.2)))).symm⟩)
  have hE1_card : E₁.card = T.degree v := by
    rw [Finset.card_image_of_injective _ fun w₁ w₂ heq ↦ by
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact Subtype.ext (congrArg (fun x : Mq ↦ x.1) (Option.some.inj h))
      · exact absurd h (by simp)]
    simp [SimpleGraph.card_neighborFinset_eq_degree]
  have hdisj : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
    obtain ⟨w, _, he1'⟩ := Finset.mem_image.mp he1; obtain ⟨a, b, he_eq, hcj⟩ := hE2_spec e he2
    have hnone : (none : Option Mq) ∈ s(a, b) := by rw [← he_eq, ← he1']; simp
    rcases Sym2.mem_iff.mp hnone with rfl | rfl
    · exact G'.ne_of_adj hcj.1 rfl
    · exact G'.ne_of_adj hcj.2.1 rfl
  have hsub1 : (E₁ : Set (Sym2 (Option Mq))) ⊆ Fq.edgeSet := fun e he ↦ by
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp w.2
  have hbound := hFq_acyc.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card, Fintype.card_option, hcard_Mq] at hbound
  have hcard_le : (E₁ ∪ E₂).card ≤ Fq.edgeSet.ncard := Set.ncard_coe_finset (E₁ ∪ E₂) ▸
    Set.ncard_le_ncard (Finset.coe_union E₁ E₂ ▸ Set.union_subset hsub1 hsub2) (Set.toFinite _)
  rw [Finset.card_union_of_disjoint hdisj, hE1_card, hE2_card] at hcard_le; omega

private lemma outer_case_bound {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree)
    {q : Fin (n + 2) × Fin (m + 2)} [DecidablePred fun u : S ↦ IsDiagCorner T u q]
    (hqN : q ∈ (rectGridGraph (n + 2) (m + 2)).finsetClosedNeighborFinset (ambientSet n m S))
    (hqA : q ∉ ambientSet n m S) :
    (Finset.univ.filter fun u : S ↦ IsDiagCorner T u q).card ≤ vertexLoss n m S q := by
  classical
  let G' := rectGridGraph (n + 2) (m + 2)
  let Mq := {w : S // G'.Adj (gridAmbientEmbed n m w.1) q}
  have hcard_Mq : Fintype.card Mq = 1 + vertexLoss n m S q := by
    have h := card_ambientNbrs_eq hqN
    rwa [ite_eq_right_iff.mpr fun hm ↦ absurd hm hqA] at h
  have hne_Mq : Nonempty Mq := by
    rcases (SimpleGraph.mem_finsetClosedNeighborFinset G' _ q).mp hqN with hmem | ⟨s, hs, hadj⟩
    · exact absurd hmem hqA
    · obtain ⟨w, hwS, rfl⟩ := mem_ambientSet.mp hs; exact ⟨⟨⟨w, hwS⟩, hadj⟩⟩
  let Kq : SimpleGraph Mq :=
    { Adj := fun w₁ w₂ ↦ CornerJoinAdj T q w₁.1 w₂.1
      symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.symm,
        let ⟨u, hu1, hu2, hu3⟩ := h.2.2.2.2; ⟨u, hu1, hu3, hu2⟩⟩⟩
      loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩ }
  let φ : Mq ↪ S := ⟨Subtype.val, Subtype.val_injective⟩
  have hKq_acyc : Kq.IsAcyclic := isAcyclic_of_diagCorner_embed hTle hT q Kq φ
    (fun w ↦ by have hgw := w.2; rw [rectGridGraph_adj, rectGridDist_comm] at hgw; simp [φ, hgw])
    (fun h ↦ Or.inr h)
  obtain ⟨E₂, hsub, hE2_card, _⟩ := card_diagFin_le hTle Kq φ fun u huq ↦ by
    obtain ⟨a, b, hcj, ha, hb⟩ := diagCorner_witness huq; exact ⟨a, b, hcj, hcj, ha, hb⟩
  have hbound := hKq_acyc.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card, hcard_Mq] at hbound
  have hcard_le : E₂.card ≤ Kq.edgeSet.ncard :=
    Set.ncard_coe_finset E₂ ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

end LocalCornerGraphs

/-! ### 3. Main Loss Lower Bound -/

section MainLossInequality

/-- Tree-based loss lower bound: `2|S| + d₂ + 3d₃ + 6d₄ ≤ ℓ(S) + l`
for any spanning tree `T ≤ inducedGraph S` on `2 ≤ S.card` vertices. -/
theorem loss_ge_of_isTree {n m : ℕ} {S : Finset (Fin n × Fin m)} (hcard : 2 ≤ S.card)
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree) :
    2 * S.card + bendCount T + 3 * degThreeCount T + 6 * degFourCount T ≤
      loss n m S + leafCount T := by
  classical
  let N := (rectGridGraph (n + 2) (m + 2)).finsetClosedNeighborFinset (ambientSet n m S)
  let diagSum : Fin (n + 2) × Fin (m + 2) → ℕ :=
    fun q ↦ (Finset.univ.filter fun u : S ↦ IsDiagCorner T u q).card
  let degAt : Fin (n + 2) × Fin (m + 2) → ℕ :=
    fun q ↦ if hq : ∃ v : S, gridAmbientEmbed n m v.1 = q then T.degree hq.choose else 0
  have hpoint : ∀ q ∈ N, degAt q + diagSum q ≤ vertexLoss n m S q := by
    intro q hqN; dsimp only [degAt, diagSum]
    split_ifs with hq
    · have hb := vertex_case_bound hTle hT hq.choose; dsimp only at hb; rwa [hq.choose_spec] at hb
    · rw [zero_add]; refine outer_case_bound hTle hT hqN fun hqA ↦ ?_
      obtain ⟨v, hvS, hvq⟩ := mem_ambientSet.mp hqA; exact hq ⟨⟨v, hvS⟩, hvq⟩
  have hsum_N : (∑ q ∈ N, degAt q) + (∑ q ∈ N, diagSum q) ≤ loss n m S := by
    rw [loss_def, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpoint
  have hdeg_sum : ∑ q ∈ N, degAt q = ∑ v : S, T.degree v := by
    have hsub : Finset.univ.image (fun v : S ↦ gridAmbientEmbed n m v.1) ⊆ N := fun q hq ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
      exact (SimpleGraph.mem_finsetClosedNeighborFinset _ _ _).mpr
        (Or.inl (mem_ambientSet.mpr ⟨v.1, v.2, rfl⟩))
    have hzero : ∀ q ∈ N, q ∉ Finset.univ.image (fun v : S ↦ gridAmbientEmbed n m v.1) →
        degAt q = 0 := fun q _ hnot ↦ dite_eq_right_iff.mpr fun ⟨v, hvq⟩ ↦
      absurd (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hvq⟩) hnot
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_; dsimp only [degAt]
      split_ifs with h
      · rw [Subtype.ext (gridAmbientEmbed_inj.mp h.choose_spec)]
      · exact absurd ⟨v, rfl⟩ h
    · intro v₁ _ v₂ _ heq; exact Subtype.ext (gridAmbientEmbed_inj.mp heq)
  have hdiag_sum : ∑ q ∈ N, diagSum q =
      bendCount T + 2 * degThreeCount T + 4 * degFourCount T := by
    rw [← sum_card_isDiagCorner hcard hTle hT]
    simp only [diagSum, Finset.card_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_subset (Finset.subset_univ N)
      fun q _ hqN ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (isDiagCorner_mem_closedNeighbor h) hqN
  have htree_deg : ∑ v : S, T.degree v + leafCount T =
      2 * S.card + degThreeCount T + 2 * degFourCount T := by
    have := T.sum_degrees_eq_twice_card_edges; have hc := hT.card_edgeFinset
    rw [Fintype.card_coe] at hc; have := handshake_tree hcard hTle hT; omega
  omega

/-- Subtraction form of `loss_ge_of_isTree`. -/
theorem loss_ge_of_isTree_sub {n m : ℕ} {S : Finset (Fin n × Fin m)} (hcard : 2 ≤ S.card)
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree) :
    2 * S.card - leafCount T + bendCount T + 3 * degThreeCount T + 6 * degFourCount T ≤
      loss n m S := by
  classical
  have hmain := loss_ge_of_isTree hcard hTle hT
  have hleaf : leafCount T ≤ S.card :=
    (leafCount_eq_card_filter_degree T) ▸ (Fintype.card_coe S) ▸ Finset.card_filter_le _ _
  omega

/-- Induced-tree specialization of `loss_ge_of_isTree` when `inducedGraph S` is itself a tree. -/
theorem loss_ge_of_isTree_induced {n m : ℕ} {S : Finset (Fin n × Fin m)} (hcard : 2 ≤ S.card)
    (hT : (inducedGraph S).IsTree) :
    2 * S.card + inducedBendCount S + 3 * inducedDegThreeCount S + 6 * inducedDegFourCount S ≤
      loss n m S + inducedLeafCount S := by
  rw [inducedBendCount_def, inducedDegThreeCount_def, inducedDegFourCount_def,
    inducedLeafCount_def]; exact loss_ge_of_isTree hcard le_rfl hT

end MainLossInequality

/-! ### 4. Case 1 Errata Counterexample for  -/

section ErrataMainLoss

/-- Case 1 errata counterexample for : on `rectGridGraph 4 5`, the `9`-vertex
corner-free connected dominating set `{(1,0), (2,0), (1,1), (2,1), (1,2), (0,3), (1,3), (2,3),
(3,3)}` contains a `4`-cycle of bends and satisfies `loss 4 5 S ≤ 21 < 25`. -/
theorem errata_main_loss_counterexample :
    ∃ S : Finset (Fin 4 × Fin 5),
      (rectGridGraph 4 5).IsConnectedDominatingSet (S : Set (Fin 4 × Fin 5)) ∧
      cornerCount 4 5 S = 0 ∧
      loss 4 5 S < 2 * S.card - inducedLeafCount S + inducedBendCount S +
        3 * inducedDegThreeCount S + 6 * inducedDegFourCount S := by
  let S : Finset (Fin 4 × Fin 5) :=
    {(1, 0), (2, 0), (1, 1), (2, 1), (1, 2), (0, 3), (1, 3), (2, 3), (3, 3)}
  have hcard : S.card = 9 := by decide
  have hc0 : cornerCount 4 5 S = 0 := by
    rw [cornerCount_eq_zero_iff_disjoint, Finset.disjoint_left]
    intro v hv hvC; rw [mem_gridCorners] at hvC
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hvC
  have hdom : (rectGridGraph 4 5).IsDominatingSet (S : Set (Fin 4 × Fin 5)) := fun v hv ↦
    (by decide : ∀ v : Fin 4 × Fin 5, v ∉ S → ∃ s ∈ S, (rectGridGraph 4 5).Adj v s) v hv
  have hconn : (inducedGraph S).Connected := by
    let c : S := ⟨(1, 1), by simp [S]⟩
    let step (a b : Fin 4 × Fin 5) (ha : a ∈ S := by simp [S]) (hb : b ∈ S := by simp [S])
        (h : rectGridDist a b = 1 := by decide) : (inducedGraph S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
      SimpleGraph.Adj.reachable (inducedGraph_adj.mpr h)
    have h10 := step (1, 1) (1, 0); have h12 := step (1, 1) (1, 2)
    have h21 := step (1, 1) (2, 1); have h20 := h21.trans (step (2, 1) (2, 0))
    have h13 := h12.trans (step (1, 2) (1, 3)); have h03 := h13.trans (step (1, 3) (0, 3))
    have h23 := h13.trans (step (1, 3) (2, 3)); have h33 := h23.trans (step (2, 3) (3, 3))
    have hreach : ∀ u : S, (inducedGraph S).Reachable c u := fun ⟨u, hu⟩ ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        [exact h10; exact h20; exact .refl _; exact h21; exact h12;
          exact h03; exact h13; exact h23; exact h33]
    exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨c⟩ }
  have hS : (rectGridGraph 4 5).IsConnectedDominatingSet (S : Set (Fin 4 × Fin 5)) :=
    ⟨by rw [← inducedGraph_def]; exact hconn, hdom⟩
  have h4ex := four_le_excess_of_isDominatingSet (by omega) (by omega) hdom
  have hid := bnd_exact_identity (by omega) (by omega) hdom
  let instAdj : DecidableRel (inducedGraph S).Adj :=
    fun u v ↦ decidable_of_iff ((rectGridGraph 4 5).Adj u.1 v.1) inducedGraph_adj.symm
  let instBend : DecidablePred (IsBend (inducedGraph S)) :=
    fun u ↦ decidable_of_iff _ (isBend_iff_degree_two (inducedGraph S) u).symm
  have hleaf : inducedLeafCount S = 2 := by
    rw [inducedLeafCount_def, leafCount_eq_card_filter_degree]; decide
  have hbend : inducedBendCount S = 3 := by
    rw [inducedBendCount_def, bendCount_eq_card_filter]; decide
  have hdeg3 : inducedDegThreeCount S = 2 := by
    rw [inducedDegThreeCount_def, degThreeCount_eq_card_filter_degree]; decide
  have hdeg4 : inducedDegFourCount S = 0 := by
    rw [inducedDegFourCount_def, degFourCount_eq_card_filter_degree]; decide
  refine ⟨S, hS, hc0, ?_⟩; omega

end ErrataMainLoss

/-! ### 5. Parametrized Bound 1 and Bound 1 (`\lceil mn / 3 \rceil`) -/

section BoundOne

private lemma two_le_card_of_isDominatingSet {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m))) : 2 ≤ S.card := by
  have h4ex := four_le_excess_of_isDominatingSet hn hm hS; rw [excess_def] at h4ex
  have hle : (S ∩ gridBoundary n m).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
  omega

/-- Parametrized bound 1 for any tree `T ≤ inducedGraph S`: `2|S| + 2l ≤ ℓ(S) + e(S) + 2`. -/
theorem parametrized_bound_one_tree {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)))
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree) :
    2 * S.card + 2 * leafCount T ≤ loss n m S + excess n m S + 2 := by
  have h4ex := four_le_excess_of_isDominatingSet hn hm hS.2
  have hcard := two_le_card_of_isDominatingSet hn hm hS.2
  have hmain := loss_ge_of_isTree hcard hTle hT
  have hhand := handshake_tree hcard hTle hT; omega

/-- Subtraction form of `parametrized_bound_one_tree`. -/
theorem parametrized_bound_one_tree_sub {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)))
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree) :
    2 * S.card + 2 * leafCount T - 2 ≤ loss n m S + excess n m S :=
  Nat.sub_le_of_le_add (parametrized_bound_one_tree hn hm hS hTle hT)

/-- Parametrized bound 1 for `inducedLeafCount S`:
`2|S| + 2 · inducedLeafCount S ≤ ℓ(S) + e(S) + 2`. -/
theorem parametrized_bound_one_induced {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m))) :
    2 * S.card + 2 * inducedLeafCount S ≤ loss n m S + excess n m S + 2 := by
  have hcard := two_le_card_of_isDominatingSet hn hm hS.2
  have hconn : (inducedGraph S).Connected := by rw [inducedGraph_def]; exact hS.1
  obtain ⟨T, hTle, hT⟩ := hconn.exists_isTree_le
  have hle_leaf := inducedLeafCount_le_leafCount_of_le hTle hT.connected hcard
  have hpb := parametrized_bound_one_tree hn hm hS hTle hT; omega

/-- Subtraction form of `parametrized_bound_one_induced`. -/
theorem parametrized_bound_one_induced_sub {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m))) :
    2 * S.card + 2 * inducedLeafCount S - 2 ≤ loss n m S + excess n m S :=
  Nat.sub_le_of_le_add (parametrized_bound_one_induced hn hm hS)

/-- Bound 1 for any CDS `S` of `rectGridGraph n m` (`4 ≤ n, m`): `⌈(m * n : ℚ) / 3⌉₊ ≤ |S|`. -/
theorem card_ge_bound_one {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m))) :
    Nat.ceil ((m * n : ℚ) / 3) ≤ S.card := by
  have hcard := two_le_card_of_isDominatingSet hn hm hS.2
  have hconn : (inducedGraph S).Connected := by rw [inducedGraph_def]; exact hS.1
  obtain ⟨T, hTle, hT⟩ := hconn.exists_isTree_le
  have hleaf : 2 ≤ leafCount T := by have := handshake_tree hcard hTle hT; omega
  have hpb := parametrized_bound_one_tree hn hm hS hTle hT
  have hbnd := bnd_le (by omega) (by omega) hS.2
  have hmn : (m : ℚ) * (n : ℚ) ≤ 3 * (S.card : ℚ) := by
    exact_mod_cast (by rw [Nat.mul_comm m n]; omega : m * n ≤ 3 * S.card)
  rw [Nat.ceil_le, div_le_iff₀ (by positivity)]; linarith

/-- Bound 1 in `.toNat` form: `⌈(m * n : ℚ) / 3⌉₊ ≤ γ_c(G_{n,m}).toNat` for `4 ≤ n, m`. -/
theorem toNat_connectedDominationNumber_ge_bound_one {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    Nat.ceil ((m * n : ℚ) / 3) ≤ (rectGridGraph n m).connectedDominationNumber.toNat := by
  obtain ⟨S, hS, hcard, _⟩ := (connected_rectGridGraph_of_pos (m := n) (n := m)
    (by omega) (by omega)).exists_isConnectedDominatingSet_card_eq
  rw [← hcard]; exact card_ge_bound_one hn hm hS

/-- Bound 1 in `ℕ∞` form: `(⌈(m * n : ℚ) / 3⌉₊ : ℕ∞) ≤ γ_c(G_{n,m})` for `4 ≤ n, m`. -/
theorem connectedDominationNumber_ge_bound_one {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    (Nat.ceil ((m * n : ℚ) / 3) : ℕ∞) ≤ (rectGridGraph n m).connectedDominationNumber := by
  obtain ⟨S, hS, _, hcard⟩ := (connected_rectGridGraph_of_pos (m := n) (n := m)
    (by omega) (by omega)).exists_isConnectedDominatingSet_card_eq
  rw [← hcard, Nat.cast_le]; exact card_ge_bound_one hn hm hS

end BoundOne

end Papers.arxiv_2011_11328
