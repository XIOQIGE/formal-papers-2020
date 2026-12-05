module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangle
public import PaperLib.Combinatorics.Configuration.LeviGraph
public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
public import PaperLib.Geometry.Incidence.GeneralizedQuadrangle.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
# Generalized Quadrangle Incidence Graphs and SRG–GQ Correspondence

Formalization of the generalized quadrangle bipartite incidence graph properties, thick
generalized quadrangle bridge, and the correspondence between generalized quadrangles `GQ(s, t)`
and strongly regular graphs in Nasmith (arXiv:2012.03933):

1. **Generalized quadrangle incidence graph**: `bipartiteIncidenceGraph blocks` has diameter `4`
   and girth `8` whenever `IsGeneralizedQuadrangle blocks s t` holds with `1 ≤ s` and `1 ≤ t`,
   and bridges to `Configuration.IsGeneralizedQuadrangle` for `2 ≤ s, 2 ≤ t`.
2. **SRG–GQ correspondence**: `collinearityGraph blocks` is strongly regular with parameters
   `((s + 1) * (s * t + 1), s * (t + 1), s - 1, t + 1)`, its complement has maximal independent
   sets precisely the lines `blocks l`, and conversely the triangles of any
   `srg(3(2t+1), 2(t+1), 1, t+1)` form a `GQ(2, t)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open SimpleGraph BlockIncidence

/-! ### 1. Generalized Quadrangle Bipartite Incidence Graph and Thick Bridge -/

section BipartiteIncidence

/-- Bipartite incidence graph of an indexed block family `blocks : L → Finset P` on `P ⊕ L`. -/
def bipartiteIncidenceGraph {P L : Type*} (blocks : L → Finset P) : SimpleGraph (P ⊕ L) where
  Adj u v := match u, v with
    | Sum.inl p, Sum.inr l | Sum.inr l, Sum.inl p => p ∈ blocks l
    | _, _ => False
  symm := ⟨fun {u v} h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Definitional unfolding of `bipartiteIncidenceGraph`. -/
theorem bipartiteIncidenceGraph_def {P L : Type*} (blocks : L → Finset P) :
    bipartiteIncidenceGraph blocks =
      { Adj := fun u v ↦ match u, v with
          | Sum.inl p, Sum.inr l | Sum.inr l, Sum.inl p => p ∈ blocks l | _, _ => False
        symm := ⟨fun {u v} h ↦ by cases u <;> cases v <;> exact h⟩
        loopless := ⟨fun u h ↦ by cases u <;> exact h⟩ } := by rfl

@[simp] theorem bipartiteIncidenceGraph_adj_inl_inr {P L : Type*} (blocks : L → Finset P)
    (p : P) (l : L) :
    (bipartiteIncidenceGraph blocks).Adj (Sum.inl p) (Sum.inr l) ↔ p ∈ blocks l := by rfl

@[simp] theorem bipartiteIncidenceGraph_adj_inr_inl {P L : Type*} (blocks : L → Finset P)
    (l : L) (p : P) :
    (bipartiteIncidenceGraph blocks).Adj (Sum.inr l) (Sum.inl p) ↔ p ∈ blocks l := by rfl

@[simp] theorem not_bipartiteIncidenceGraph_adj_inl_inl {P L : Type*} (blocks : L → Finset P)
    (p₁ p₂ : P) : ¬ (bipartiteIncidenceGraph blocks).Adj (Sum.inl p₁) (Sum.inl p₂) := by
  rw [bipartiteIncidenceGraph_def]; exact id

@[simp] theorem not_bipartiteIncidenceGraph_adj_inr_inr {P L : Type*} (blocks : L → Finset P)
    (l₁ l₂ : L) : ¬ (bipartiteIncidenceGraph blocks).Adj (Sum.inr l₁) (Sum.inr l₂) := by
  rw [bipartiteIncidenceGraph_def]; exact id

/-- Full adjacency characterization of `bipartiteIncidenceGraph blocks`. -/
theorem bipartiteIncidenceGraph_adj_iff {P L : Type*} (blocks : L → Finset P) (u v : P ⊕ L) :
    (bipartiteIncidenceGraph blocks).Adj u v ↔
      (∃ (p : P) (l : L), u = Sum.inl p ∧ v = Sum.inr l ∧ p ∈ blocks l) ∨
      (∃ (l : L) (p : P), u = Sum.inr l ∧ v = Sum.inl p ∧ p ∈ blocks l) := by
  cases u <;> cases v <;> simp

/-- Canonical graph isomorphism between `bipartiteIncidenceGraph blocks` and
`Configuration.leviGraph P (BlockIncidence.Line blocks)`. -/
def bipartiteIncidenceGraphIsoLevi {P L : Type*} (blocks : L → Finset P) :
    bipartiteIncidenceGraph blocks ≃g Configuration.leviGraph P (Line blocks) where
  toEquiv := Equiv.sumCongr (Equiv.refl P) (Line.equiv blocks).symm
  map_rel_iff' {u v} := by
    cases u <;> cases v <;> simp [Configuration.leviGraph_adj_inl_inr,
      Configuration.leviGraph_adj_inr_inl, Configuration.not_leviGraph_adj_inl_inl,
      Configuration.not_leviGraph_adj_inr_inr]

@[simp] theorem bipartiteIncidenceGraphIsoLevi_apply_inl {P L : Type*} (blocks : L → Finset P)
    (p : P) : bipartiteIncidenceGraphIsoLevi blocks (Sum.inl p) = Sum.inl p := by rfl

@[simp] theorem bipartiteIncidenceGraphIsoLevi_apply_inr {P L : Type*} (blocks : L → Finset P)
    (l : L) : bipartiteIncidenceGraphIsoLevi blocks (Sum.inr l) = Sum.inr ⟨l⟩ := by rfl

/-- `bipartiteIncidenceGraph blocks` is bipartite. -/
theorem isBipartite_bipartiteIncidenceGraph {P L : Type*} (blocks : L → Finset P) :
    (bipartiteIncidenceGraph blocks).IsBipartite :=
  (Configuration.isBipartite_leviGraph P (Line blocks)).of_hom
    (bipartiteIncidenceGraphIsoLevi blocks).toHom

private lemma bip_two_step_inl {P L : Type*} {blocks : L → Finset P} {p : P} {v : P ⊕ L}
    (w : (bipartiteIncidenceGraph blocks).Walk (Sum.inl p) v) (h2 : 2 ≤ w.length) :
    ∃ (l : L) (q : P) (w' : (bipartiteIncidenceGraph blocks).Walk (Sum.inl q) v),
      p ∈ blocks l ∧ q ∈ blocks l ∧ w.length = w'.length + 2 ∧
      w.support = Sum.inl p :: Sum.inr l :: w'.support := by
  rcases w with _ | ⟨ha, w1⟩; · simp at h2
  rcases w1 with _ | ⟨hb, w2⟩; · simp at h2
  rename_i v₁ v₂; rcases v₁ with p' | l
  · exact (not_bipartiteIncidenceGraph_adj_inl_inl blocks p p' ha).elim
  rcases v₂ with q | l'; exacts [⟨l, q, w2, ha, hb, rfl, rfl⟩,
    (not_bipartiteIncidenceGraph_adj_inr_inr blocks l l' hb).elim]

/-- For `IsGeneralizedQuadrangle blocks s t` with `1 ≤ s` and `1 ≤ t`, the bipartite incidence
graph has extended diameter `4`. -/
theorem bipartiteIncidenceGraph_ediam_eq_four {P L : Type*} [Fintype L]
    {blocks : L → Finset P} {s t : ℕ} [hQ : IsGeneralizedQuadrangle blocks s t]
    (hs : 1 ≤ s) (ht : 1 ≤ t) : (bipartiteIncidenceGraph blocks).ediam = 4 := by
  let G := bipartiteIncidenceGraph blocks
  have h1 : ∀ {p l}, p ∈ blocks l → G.Adj (Sum.inl p) (Sum.inr l) := id
  have h2 : ∀ {l p}, p ∈ blocks l → G.Adj (Sum.inr l) (Sum.inl p) := id
  have hpt : ∀ (p : P) (l : L), G.edist (Sum.inl p) (Sum.inr l) ≤ 3 := fun p l ↦ by
    by_cases hp : p ∈ blocks l
    · exact le_trans (SimpleGraph.edist_le (.cons (h1 hp) .nil)) (by norm_num)
    · obtain ⟨y, ⟨hyl, m, hpm, hym⟩, _⟩ := hQ.existsUnique_collinear_on_line p l hp
      exact le_trans (SimpleGraph.edist_le
        (.cons (h1 hpm) (.cons (h2 hym) (.cons (h1 hyl) .nil)))) (by simp)
  have hle : G.ediam ≤ 4 := SimpleGraph.ediam_le_iff.mpr fun u v ↦ match u, v with
    | Sum.inl p, Sum.inl q =>
      let ⟨l, hl⟩ := Finset.card_pos.mp (by rw [hQ.card_pointPencil q]; omega)
      le_trans SimpleGraph.edist_triangle (le_trans (add_le_add (hpt p l)
        (SimpleGraph.edist_le (.cons (h2 ((mem_pointPencil blocks).mp hl)) .nil))) (by norm_num))
    | Sum.inl p, Sum.inr l => le_trans (hpt p l) (by norm_num)
    | Sum.inr l, Sum.inl q => by
      rw [SimpleGraph.edist_comm]; exact le_trans (hpt q l) (by norm_num)
    | Sum.inr l₁, Sum.inr l₂ => by
      obtain ⟨q, hql⟩ := Finset.card_pos.mp (by rw [hQ.card_lines l₂]; omega)
      have hql₁ : G.edist (Sum.inr l₁) (Sum.inl q) ≤ 3 := by
        rw [SimpleGraph.edist_comm]; exact hpt q l₁
      exact le_trans SimpleGraph.edist_triangle (le_trans (add_le_add hql₁
        (SimpleGraph.edist_le (.cons (h1 hql) .nil))) (by norm_num))
  obtain ⟨l₀, _⟩ := hQ.lines_nonempty
  obtain ⟨p, hpl₀⟩ := Finset.card_pos.mp (by rw [hQ.card_lines l₀]; omega)
  obtain ⟨q, hql₀, hqp⟩ := Finset.exists_mem_ne (by rw [hQ.card_lines l₀]; omega) p
  obtain ⟨l₁, hl₁m, hl₁₀⟩ := Finset.exists_mem_ne (by rw [hQ.card_pointPencil p]; omega) l₀
  have hpl₁ := (mem_pointPencil blocks).mp hl₁m
  obtain ⟨p', hp'l₁, hp'p⟩ := Finset.exists_mem_ne (by rw [hQ.card_lines l₁]; omega) p
  have hp'l₀ : p' ∉ blocks l₀ := fun h ↦ hl₁₀ (IsGeneralizedQuadrangle.line_eq_of_mem
    (blocks := blocks) (s := s) (t := t) hp'p hp'l₁ hpl₁ h hpl₀)
  refine le_antisymm hle (le_trans ?_ (SimpleGraph.edist_le_ediam (G := G)
    (u := Sum.inl p') (v := Sum.inl q)))
  by_contra! hlt; obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hlt.ne_top
  obtain ⟨k, hk⟩ : Even w.length := by
    simpa [Walk.length_map] using Configuration.even_length_walk_leviGraph_inl_inl
      ((w.map (bipartiteIncidenceGraphIsoLevi blocks).toHom).copy
        (bipartiteIncidenceGraphIsoLevi_apply_inl blocks p')
        (bipartiteIncidenceGraphIsoLevi_apply_inl blocks q))
  have hlt4 : w.length < 4 := Nat.cast_lt.mp (hw ▸ hlt)
  rcases (by omega : w.length = 0 ∨ w.length = 2) with h0 | h2'
  · exact hp'l₀ ((by simpa using Walk.eq_of_length_eq_zero h0 : p' = q) ▸ hql₀)
  · obtain ⟨l, q', w₂, hp'l, hq'l, _, _⟩ := bip_two_step_inl w (by omega)
    have hq' : q' = q := by simpa using Walk.eq_of_length_eq_zero (by omega : w₂.length = 0)
    exact hqp ((hQ.existsUnique_collinear_on_line p' l₀ hp'l₀).unique
      ⟨hql₀, l, hp'l, hq' ▸ hq'l⟩ ⟨hpl₀, l₁, hp'l₁, hpl₁⟩)

/-- For `IsGeneralizedQuadrangle blocks s t` with `1 ≤ s` and `1 ≤ t`, the bipartite incidence
graph has diameter `4`. -/
theorem bipartiteIncidenceGraph_diam_eq_four {P L : Type*} [Fintype L]
    {blocks : L → Finset P} {s t : ℕ} [IsGeneralizedQuadrangle blocks s t]
    (hs : 1 ≤ s) (ht : 1 ≤ t) : (bipartiteIncidenceGraph blocks).diam = 4 := by
  simp [SimpleGraph.diam_def, ← SimpleGraph.ediam_def,
    bipartiteIncidenceGraph_ediam_eq_four (blocks := blocks) (s := s) (t := t) hs ht]

private lemma not_isCycle_length_six_inl {P L : Type*} [Fintype L] {blocks : L → Finset P}
    {s t : ℕ} [hQ : IsGeneralizedQuadrangle blocks s t] {p₀ : P}
    {w : (bipartiteIncidenceGraph blocks).Walk (Sum.inl p₀) (Sum.inl p₀)}
    (hw : w.IsCycle) (hlen : w.length = 6) : False := by
  obtain ⟨l₀, p₁, w₁, hp₀l₀, hp₁l₀, _, hs1⟩ := bip_two_step_inl w (by omega)
  obtain ⟨l₁, p₂, w₂, hp₁l₁, hp₂l₁, _, hs2⟩ := bip_two_step_inl w₁ (by omega)
  obtain ⟨l₂, p₃, w₃, hp₂l₂, hp₃l₂, _, hs3⟩ := bip_two_step_inl w₂ (by omega)
  have hp₃eq : p₃ = p₀ := by simpa using Walk.eq_of_length_eq_zero (by omega : w₃.length = 0)
  have hsup : w₃.support = [Sum.inl p₃] := by cases w₃ <;> simp_all
  have hnd := hw.support_nodup; rw [hs1, hs2, hs3, hsup] at hnd
  have hp₀nl₁ : p₀ ∉ blocks l₁ := fun h ↦ (fun h' ↦ by simp [h'] at hnd : l₀ ≠ l₁)
    (IsGeneralizedQuadrangle.line_eq_of_mem (blocks := blocks) (s := s) (t := t)
      (fun h' ↦ by simp [h', hp₃eq] at hnd) hp₀l₀ hp₁l₀ h hp₁l₁)
  exact (fun h' ↦ by simp [h'] at hnd : p₁ ≠ p₂)
    ((hQ.existsUnique_collinear_on_line p₀ l₁ hp₀nl₁).unique
      ⟨hp₁l₁, l₀, hp₀l₀, hp₁l₀⟩ ⟨hp₂l₁, l₂, hp₃eq ▸ hp₃l₂, hp₂l₂⟩)

/-- For `IsGeneralizedQuadrangle blocks s t` with `1 ≤ s` and `1 ≤ t`, the bipartite incidence
graph has extended girth `8`. -/
theorem bipartiteIncidenceGraph_egirth_eq_eight {P L : Type*} [Fintype L]
    {blocks : L → Finset P} {s t : ℕ} [hQ : IsGeneralizedQuadrangle blocks s t]
    (hs : 1 ≤ s) (ht : 1 ≤ t) : (bipartiteIncidenceGraph blocks).egirth = 8 := by
  let G := bipartiteIncidenceGraph blocks
  have hge : 8 ≤ G.egirth := by
    rw [SimpleGraph.le_egirth]; intro u w hw
    let e := bipartiteIncidenceGraphIsoLevi blocks; let w' := w.map e.toHom
    have hw' : w'.IsCycle := hw.map (f := e.toHom) e.injective
    have h6 : 6 ≤ w.length := by
      simpa [w', Walk.length_map] using (Nat.cast_le (α := ℕ∞)).mp (le_trans
        (Configuration.six_le_egirth_leviGraph_iff_partialLinear.mpr
          (IsGeneralizedQuadrangle.partialLinear_of_isGeneralizedQuadrangle
            (blocks := blocks) (s := s) (t := t))) hw'.egirth_le_length)
    obtain ⟨k, hk⟩ : Even w.length := by
      simpa [w', Walk.length_map] using Configuration.even_length_walk_leviGraph_self w'
    have hne6 : w.length ≠ 6 := fun h6' ↦ by
      rcases u with p₀ | l₀
      · exact not_isCycle_length_six_inl (blocks := blocks) (s := s) (t := t) hw h6'
      · cases w with
        | nil => simp at h6'
        | cons ha w1 =>
          rename_i v₁; rcases v₁ with p₀ | _
          · have hcy : (w1.concat ha).IsCycle := by
              rw [Walk.isCycle_iff_isPath_dropLast_and_le_length, Walk.dropLast_concat]
              exact ⟨(Walk.isPath_copy _ _ _).mpr (by simpa using hw.isPath_tail),
                by rw [Walk.length_concat]; simp at h6'; omega⟩
            exact not_isCycle_length_six_inl (blocks := blocks) (s := s) (t := t)
              hcy (by rw [Walk.length_concat]; simp at h6'; omega)
          · exact not_bipartiteIncidenceGraph_adj_inr_inr blocks _ _ ha
    exact show ((8 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞) from Nat.cast_le.mpr (by omega)
  obtain ⟨l₀, _⟩ := hQ.lines_nonempty
  obtain ⟨p₀, hp₀l₀⟩ := Finset.card_pos.mp (by rw [hQ.card_lines l₀]; omega)
  obtain ⟨p₁, hp₁l₀, hp₁₀⟩ := Finset.exists_mem_ne (by rw [hQ.card_lines l₀]; omega) p₀
  obtain ⟨l₃, hl₃m, hl₃₀⟩ := Finset.exists_mem_ne (by rw [hQ.card_pointPencil p₀]; omega) l₀
  have hp₀l₃ := (mem_pointPencil blocks).mp hl₃m
  obtain ⟨p₃, hp₃l₃, hp₃₀⟩ := Finset.exists_mem_ne (by rw [hQ.card_lines l₃]; omega) p₀
  have hp₃nl₀ : p₃ ∉ blocks l₀ := fun h ↦ hl₃₀ (IsGeneralizedQuadrangle.line_eq_of_mem
    (blocks := blocks) (s := s) (t := t) hp₃₀ hp₃l₃ hp₀l₃ h hp₀l₀)
  obtain ⟨l₁, hl₁m, hl₁₀⟩ := Finset.exists_mem_ne (by rw [hQ.card_pointPencil p₁]; omega) l₀
  have hp₁l₁ := (mem_pointPencil blocks).mp hl₁m
  have hp₃nl₁ : p₃ ∉ blocks l₁ := fun h ↦ hp₁₀.symm ((hQ.existsUnique_collinear_on_line p₃ l₀
    hp₃nl₀).unique ⟨hp₀l₀, l₃, hp₃l₃, hp₀l₃⟩ ⟨hp₁l₀, l₁, h, hp₁l₁⟩)
  obtain ⟨p₂, ⟨hp₂l₁, l₂, hp₃l₂, hp₂l₂⟩, _⟩ := hQ.existsUnique_collinear_on_line p₃ l₁ hp₃nl₁
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦ hp₁₀.symm ((hQ.existsUnique_collinear_on_line p₃ l₀
    hp₃nl₀).unique ⟨hp₀l₀, l₃, hp₃l₃, hp₀l₃⟩ ⟨hp₁l₀, l₂, hp₃l₂, h ▸ hp₂l₂⟩)
  have hp₂nl₀ : p₂ ∉ blocks l₀ := fun h ↦ hl₁₀ (IsGeneralizedQuadrangle.line_eq_of_mem
    (blocks := blocks) (s := s) (t := t) hp₁₂.symm hp₂l₁ hp₁l₁ h hp₁l₀)
  have hl₂₃ : l₂ ≠ l₃ := fun h ↦ hp₁₀.symm ((hQ.existsUnique_collinear_on_line p₂ l₀
    hp₂nl₀).unique ⟨hp₀l₀, l₃, h ▸ hp₂l₂, hp₀l₃⟩ ⟨hp₁l₀, l₁, hp₂l₁, hp₁l₁⟩)
  have h1 : ∀ {p l}, p ∈ blocks l → G.Adj (Sum.inl p) (Sum.inr l) := id
  have h2 : ∀ {l p}, p ∈ blocks l → G.Adj (Sum.inr l) (Sum.inl p) := id
  let w : G.Walk (Sum.inl p₀) (Sum.inl p₀) :=
    .cons (h1 hp₀l₀) (.cons (h2 hp₁l₀) (.cons (h1 hp₁l₁) (.cons (h2 hp₂l₁)
      (.cons (h1 hp₂l₂) (.cons (h2 hp₃l₂) (.cons (h1 hp₃l₃) (.cons (h2 hp₀l₃) .nil)))))))
  have hw : w.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]; refine ⟨?_, by simp [w]⟩
    dsimp only [w]; rw [Walk.isPath_def, Walk.tail_cons]
    simp [hl₁₀.symm, show l₀ ≠ l₂ from fun h ↦ hp₃nl₀ (h ▸ hp₃l₂), hl₃₀.symm, hp₁₂,
      show p₁ ≠ p₃ from fun h ↦ hp₃nl₀ (h ▸ hp₁l₀), hp₁₀,
      show l₁ ≠ l₂ from fun h ↦ hp₃nl₁ (h ▸ hp₃l₂), show l₁ ≠ l₃ from fun h ↦ hp₃nl₁ (h ▸ hp₃l₃),
      show p₂ ≠ p₃ from fun h ↦ hp₃nl₁ (h ▸ hp₂l₁), show p₂ ≠ p₀ from fun h ↦ hp₂nl₀ (h ▸ hp₀l₀),
      hl₂₃, hp₃₀]
  exact le_antisymm (le_trans hw.egirth_le_length (by simp [w])) hge

/-- For `IsGeneralizedQuadrangle blocks s t` with `1 ≤ s` and `1 ≤ t`, the bipartite incidence
graph has girth `8`. -/
theorem bipartiteIncidenceGraph_girth_eq_eight {P L : Type*} [Fintype L]
    {blocks : L → Finset P} {s t : ℕ} [IsGeneralizedQuadrangle blocks s t]
    (hs : 1 ≤ s) (ht : 1 ≤ t) : (bipartiteIncidenceGraph blocks).girth = 8 := by
  simp [SimpleGraph.girth,
    bipartiteIncidenceGraph_egirth_eq_eight (blocks := blocks) (s := s) (t := t) hs ht]

private lemma exists_two_ne_of_three_le_card {α : Type*} {s : Finset α} (hs : 3 ≤ s.card) :
    ∃ a b c : α, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  obtain ⟨c, hc, hnot⟩ := Finset.not_subset.mp fun (hsub : s ⊆ {a, b}) ↦ by
    have hle := Finset.card_le_card hsub; rw [Finset.card_pair hab] at hle; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact ⟨a, b, c, ha, hb, hc, hab, Ne.symm hnot.1, Ne.symm hnot.2⟩

/-- Bridge from `IsGeneralizedQuadrangle blocks s t` with `2 ≤ s` and `2 ≤ t` to the thick
generalized quadrangle class `Configuration.IsGeneralizedQuadrangle P (Line blocks)`. -/
theorem configurationIsGeneralizedQuadrangle_of_isGeneralizedQuadrangle {P L : Type*} [Fintype L]
    {blocks : L → Finset P} {s t : ℕ} [hQ : IsGeneralizedQuadrangle blocks s t]
    (hs : 2 ≤ s) (ht : 2 ≤ t) : Configuration.IsGeneralizedQuadrangle P (Line blocks) where
  toPartialLinear := IsGeneralizedQuadrangle.partialLinear_of_isGeneralizedQuadrangle
    (blocks := blocks) (s := s) (t := t)
  nonempty_points := ⟨(Finset.card_pos.mp (by
    rw [hQ.card_lines hQ.lines_nonempty.choose]; omega)).choose⟩
  existsUnique_proj {p l} hpl := by
    obtain ⟨q, ⟨hql, m, hpm, hqm⟩, hu⟩ := hQ.existsUnique_collinear_on_line p l.index hpl
    exact ⟨q, ⟨hql, ⟨m⟩, hpm, hqm⟩, fun q' ⟨hq'l, m', hpm', hq'm'⟩ ↦
      hu q' ⟨hq'l, m'.index, hpm', hq'm'⟩⟩
  three_le_pointsOn l := exists_two_ne_of_three_le_card (by rw [hQ.card_lines l.index]; omega)
  three_le_linesThrough p := by
    obtain ⟨l₁, l₂, l₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ :=
      exists_two_ne_of_three_le_card (by rw [hQ.card_pointPencil p]; omega)
    exact ⟨⟨l₁⟩, ⟨l₂⟩, ⟨l₃⟩, (mem_pointPencil blocks).mp h₁, (mem_pointPencil blocks).mp h₂,
      (mem_pointPencil blocks).mp h₃, fun h ↦ h₁₂ (congrArg Line.index h),
      fun h ↦ h₁₃ (congrArg Line.index h), fun h ↦ h₂₃ (congrArg Line.index h)⟩

end BipartiteIncidence

/-! ### 2. Strongly Regular Graphs and GQ(2, t) Correspondence -/

section SRGGQBridge

/-- In any 3-element finset `s` containing distinct elements `a` and `b`, there is a unique third
element `c ∈ s` distinct from `a` and `b`. -/
theorem existsUnique_third {α : Type*} {s : Finset α} {a b : α}
    (hs : s.card = 3) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ∃! c, c ∈ s ∧ c ≠ a ∧ c ≠ b := by
  classical
  have hsub : ({a, b} : Finset α) ⊆ s := Finset.insert_subset_iff.mpr ⟨ha, by simp [hb]⟩
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hs, Finset.card_pair hab])
  have hcm := Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcm
  exact ⟨c, ⟨hcm.1, hcm.2.1, hcm.2.2⟩, fun w ⟨hw, hwa, hwb⟩ ↦
    Finset.mem_singleton.mp (hc ▸ Finset.mem_sdiff.mpr ⟨hw, by simp [hwa, hwb]⟩)⟩

/-- The collinearity graph of `IsGeneralizedQuadrangle blocks s t` is strongly regular with
parameters `((s + 1) * (s * t + 1), s * (t + 1), s - 1, t + 1)`. -/
theorem isSRGWith_collinearityGraph {P L : Type*} [Fintype P] [Fintype L]
    (blocks : L → Finset P) (s t : ℕ) [hQ : IsGeneralizedQuadrangle blocks s t]
    [DecidableRel (collinearityGraph blocks).Adj] :
    (collinearityGraph blocks).IsSRGWith
      ((s + 1) * (s * t + 1)) (s * (t + 1)) (s - 1) (t + 1) := by
  classical
  let G := collinearityGraph blocks
  refine ⟨IsGeneralizedQuadrangle.card_points_eq (blocks := blocks) (s := s) (t := t),
    IsGeneralizedQuadrangle.isRegularOfDegree_collinearityGraph (blocks := blocks) (s := s)
      (t := t),
    fun x y hadj ↦ ?_, fun x y hne hna ↦ ?_⟩
  · simpa [Set.ncard_eq_toFinset_card', Set.toFinset_card] using
      IsGeneralizedQuadrangle.ncard_commonNeighbors_collinearityGraph_eq
        (blocks := blocks) (s := s) (t := t) hadj
  · have hnc : ¬ Collinear blocks x y :=
      fun hc ↦ hna ((collinearityGraph_adj blocks x y).mpr ⟨hne, hc⟩)
    let exL := fun {z} (hz : G.Adj x z) ↦
      IsGeneralizedQuadrangle.existsUnique_line_of_adj (blocks := blocks) (s := s) (t := t) hz
    rw [← card_neighborFinset_inter_eq_card_commonNeighbors G x y, ← hQ.card_pointPencil x]
    refine Finset.card_bij
      (fun z hz ↦ (exL ((mem_neighborFinset G x z).mp (Finset.mem_inter.mp hz).1)).choose)
      (fun z hz ↦ (mem_pointPencil blocks).mpr
        (exL ((mem_neighborFinset G x z).mp (Finset.mem_inter.mp hz).1)).choose_spec.1.1)
      (fun z₁ hz₁ z₂ hz₂ heq ↦ ?_) (fun l hl ↦ ?_)
    · have hs₁ := (exL ((mem_neighborFinset G x z₁).mp (Finset.mem_inter.mp hz₁).1)).choose_spec
      have hs₂ := (exL ((mem_neighborFinset G x z₂).mp (Finset.mem_inter.mp hz₂).1)).choose_spec
      exact (hQ.existsUnique_collinear_on_line y _ fun h ↦ hnc ⟨_, hs₁.1.1, h⟩).unique
        ⟨hs₁.1.2, ((collinearityGraph_adj blocks y z₁).mp
          ((mem_neighborFinset G y z₁).mp (Finset.mem_inter.mp hz₁).2)).2⟩
        ⟨heq ▸ hs₂.1.2, ((collinearityGraph_adj blocks y z₂).mp
          ((mem_neighborFinset G y z₂).mp (Finset.mem_inter.mp hz₂).2)).2⟩
    · have hxl := (mem_pointPencil blocks).mp hl
      have hyl : y ∉ blocks l := fun h ↦ hnc ⟨l, hxl, h⟩
      obtain ⟨z, ⟨hzl, hcolyz⟩, _⟩ := hQ.existsUnique_collinear_on_line y l hyl
      have hadjxz : G.Adj x z :=
        (collinearityGraph_adj blocks x z).mpr ⟨fun h ↦ hnc (h ▸ hcolyz.symm), l, hxl, hzl⟩
      refine ⟨z, Finset.mem_inter.mpr ⟨(mem_neighborFinset G x z).mpr hadjxz,
        (mem_neighborFinset G y z).mpr
          ((collinearityGraph_adj blocks y z).mpr ⟨fun h ↦ hyl (h ▸ hzl), hcolyz⟩)⟩,
        ((exL hadjxz).choose_spec.2 l ⟨hxl, hzl⟩).symm⟩

/-- The collinearity graph of `IsGeneralizedQuadrangle blocks s t` is strongly regular. -/
theorem isStronglyRegular_collinearityGraph {P L : Type*} [Fintype P] [Fintype L]
    (blocks : L → Finset P) (s t : ℕ) [IsGeneralizedQuadrangle blocks s t]
    [DecidableRel (collinearityGraph blocks).Adj] :
    (collinearityGraph blocks).IsStronglyRegular :=
  ⟨_, _, _, _, isSRGWith_collinearityGraph blocks s t⟩

/-- The maximal independent sets of `(collinearityGraph blocks)ᶜ` are precisely the lines
`blocks l`. -/
theorem maximal_isIndepSet_collinearityGraph_compl_iff {P L : Type*} [Fintype L]
    {blocks : L → Finset P} {s t : ℕ} [hQ : IsGeneralizedQuadrangle blocks s t] (S : Set P) :
    Maximal (collinearityGraph blocks)ᶜ.IsIndepSet S ↔ ∃ l : L, S = (blocks l : Set P) := by
  classical
  have _ : Finite P := IsGeneralizedQuadrangle.finite_points (blocks := blocks) (s := s) (t := t)
  let _ : Fintype P := Fintype.ofFinite P
  rw [SimpleGraph.isMaximalIndepSet_iff]; simp only [SimpleGraph.isIndepSet_compl]
  refine ⟨fun ⟨hS, hmax⟩ ↦ ?_, ?_⟩
  · obtain ⟨l, hsub⟩ := IsGeneralizedQuadrangle.exists_subset_lines_of_isClique
      (blocks := blocks) (s := s) (t := t)
      (by simpa [Set.coe_toFinset] using hS : (collinearityGraph blocks).IsClique S.toFinset)
    have hsub' : S ⊆ (blocks l : Set P) := by simpa [Set.coe_toFinset] using hsub
    exact ⟨l, Set.Subset.antisymm hsub' (hmax _ (isClique_blocks blocks l) hsub')⟩
  · rintro ⟨l, rfl⟩; refine ⟨isClique_blocks blocks l, fun T hT hsub ↦ ?_⟩
    obtain ⟨l', hsub'⟩ := IsGeneralizedQuadrangle.exists_subset_lines_of_isClique
      (blocks := blocks) (s := s) (t := t)
      (by simpa [Set.coe_toFinset] using hT : (collinearityGraph blocks).IsClique T.toFinset)
    have heq : blocks l = blocks l' := Finset.eq_of_subset_of_card_le
      (fun x hx ↦ Finset.mem_coe.mp (hsub' (Set.mem_toFinset.mpr (hsub hx))))
      (by rw [hQ.card_lines l, hQ.card_lines l'])
    exact fun x hx ↦ Finset.mem_coe.mpr (heq ▸ hsub' (Set.mem_toFinset.mpr hx))

/-- The triangles (`3`-cliques) of any strongly regular graph `H` with parameters
`(3 * (2 * t + 1), 2 * (t + 1), 1, t + 1)` form a generalized quadrangle `GQ(2, t)` whose
collinearity graph equals `H` and whose line count is `(t + 1) * (2 * t + 1)`. -/
theorem isGeneralizedQuadrangle_triangles_of_isSRGWith {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {t : ℕ}
    (hH : H.IsSRGWith (3 * (2 * t + 1)) (2 * (t + 1)) 1 (t + 1)) :
    let blocks : {T : Finset V // H.IsNClique 3 T} → Finset V := Subtype.val
    IsGeneralizedQuadrangle blocks 2 t ∧ collinearityGraph blocks = H ∧
      Fintype.card {T : Finset V // H.IsNClique 3 T} = (t + 1) * (2 * t + 1) := by
  intro blocks
  have hmem_tri : ∀ {x y : V}, H.Adj x y →
      ∃! T : {T : Finset V // H.IsNClique 3 T}, x ∈ T.1 ∧ y ∈ T.1 := fun {x y} hadj ↦ by
    obtain ⟨z, hz⟩ := Fintype.card_eq_one_iff.mp (hH.of_adj x y hadj)
    have hzcn := H.mem_commonNeighbors.mp z.2
    have h3 : H.IsNClique 3 {x, y, z.1} :=
      SimpleGraph.is3Clique_triple_iff.mpr ⟨hadj, hzcn.1, hzcn.2⟩
    refine ⟨⟨{x, y, z.1}, h3⟩, ⟨by simp, by simp⟩, fun T ⟨hxT, hyT⟩ ↦ Subtype.ext ?_⟩
    obtain ⟨w, ⟨hwT, hwx, hwy⟩, _⟩ := existsUnique_third T.2.card_eq hxT hyT hadj.ne
    have hwz : w = z.1 := congrArg Subtype.val (hz ⟨w, H.mem_commonNeighbors.mpr
      ⟨T.2.isClique hxT hwT hwx.symm, T.2.isClique hyT hwT hwy.symm⟩⟩)
    exact (Finset.eq_of_subset_of_card_le (fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> [exact hxT; exact hyT; exact hwz ▸ hwT])
      (by rw [T.2.card_eq, h3.card_eq])).symm
  have hinter : ∀ ⦃T₁ T₂ : {T : Finset V // H.IsNClique 3 T}⦄, T₁ ≠ T₂ →
      ((blocks T₁ : Set V) ∩ (blocks T₂ : Set V)).Subsingleton := fun T₁ T₂ hne x hx y hy ↦ by
    by_contra hxy
    exact hne ((hmem_tri (T₁.2.isClique hx.1 hy.1 hxy)).unique ⟨hx.1, hy.1⟩ ⟨hx.2, hy.2⟩)
  have hQ : IsGeneralizedQuadrangle blocks 2 t := by
    refine ⟨?_, fun T ↦ T.2.card_eq, fun x ↦ ?_, hinter, fun x T hxT ↦ ?_⟩
    · obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by rw [hH.card]; omega : 0 < Fintype.card V)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
        rw [card_neighborFinset_eq_degree, hH.regular x]; omega : 0 < (H.neighborFinset x).card)
      exact ⟨(hmem_tri ((mem_neighborFinset H x y).mp hy)).choose, Finset.mem_univ _⟩
    · have hbi : (pointPencil blocks x).biUnion (fun T ↦ T.1.erase x) = H.neighborFinset x := by
        ext y
        simp only [Finset.mem_biUnion, mem_pointPencil, Finset.mem_erase, mem_neighborFinset]
        exact ⟨fun ⟨T, hxT, hyx, hyT⟩ ↦ T.2.isClique hxT hyT hyx.symm,
          fun hadj ↦ let ⟨T, ⟨hxT, hyT⟩, _⟩ := hmem_tri hadj; ⟨T, hxT, hadj.ne.symm, hyT⟩⟩
      have hc : (H.neighborFinset x).card = (pointPencil blocks x).card * 2 := by
        rw [← hbi, Finset.card_biUnion fun T₁ h₁ T₂ h₂ hne ↦ by
          rw [Function.onFun, Finset.disjoint_left]; intro y hy₁ hy₂
          rw [Finset.mem_erase] at hy₁ hy₂; rw [Finset.mem_coe, mem_pointPencil] at h₁ h₂
          exact hy₁.1 (hinter hne ⟨h₁, h₂⟩ ⟨hy₁.2, hy₂.2⟩).symm]
        exact Finset.sum_const_nat fun T hT ↦ by
          rw [Finset.card_erase_of_mem ((mem_pointPencil blocks).mp hT), T.2.card_eq]
      rw [card_neighborFinset_eq_degree, hH.regular x] at hc; omega
    · have h_one : ∀ {y : V}, y ∉ T.1 → (H.neighborFinset y ∩ T.1).card ≤ 1 := fun {y} hy ↦ by
        rw [Finset.card_le_one]; intro a ha b hb; by_contra hab
        rw [Finset.mem_inter, mem_neighborFinset] at ha hb
        obtain ⟨c, ⟨hcT, hca, hcb⟩, _⟩ := existsUnique_third T.2.card_eq ha.2 hb.2 hab
        have h2 : 2 ≤ Fintype.card (H.commonNeighbors a b) := by
          rw [← Set.toFinset_card]; exact Finset.one_lt_card.mpr
            ⟨y, Set.mem_toFinset.mpr (H.mem_commonNeighbors.mpr ⟨ha.1.symm, hb.1.symm⟩),
             c, Set.mem_toFinset.mpr (H.mem_commonNeighbors.mpr
               ⟨T.2.isClique ha.2 hcT hca.symm, T.2.isClique hb.2 hcT hcb.symm⟩),
             fun h ↦ hy (h ▸ hcT)⟩
        have := hH.of_adj a b (T.2.isClique ha.2 hb.2 hab); omega
      have hcol : ∀ y ∈ T.1, (Collinear blocks x y ↔ H.Adj x y) := fun y hy ↦
        ⟨fun ⟨T', hxT', hyT'⟩ ↦ T'.2.isClique hxT' hyT' (fun h ↦ hxT (h ▸ hy)),
          fun hadj ↦ let ⟨T', ⟨hxT', hyT'⟩, _⟩ := hmem_tri hadj; ⟨T', hxT', hyT'⟩⟩
      have hex : ∃ y ∈ T.1, Collinear blocks x y := by
        by_contra hnone; push Not at hnone
        have hna : ∀ a ∈ T.1, ¬ H.Adj x a := fun a ha hadj ↦ hnone a ha ((hcol a ha).mpr hadj)
        have hs1 : ∑ y ∈ H.neighborFinset x, (H.neighborFinset y ∩ T.1).card ≤ 2 * (t + 1) :=
          le_trans (Finset.sum_le_sum fun y hy ↦
            h_one fun hyT ↦ hna y hyT ((mem_neighborFinset H x y).mp hy))
            (by rw [Finset.sum_const, smul_eq_mul, mul_one,
              card_neighborFinset_eq_degree, hH.regular x])
        have hs2 : ∑ y ∈ H.neighborFinset x, (H.neighborFinset y ∩ T.1).card =
            ∑ a ∈ T.1, (H.neighborFinset x ∩ H.neighborFinset a).card := by
          trans ∑ y ∈ H.neighborFinset x, ∑ a ∈ T.1, if H.Adj y a then 1 else 0
          · exact Finset.sum_congr rfl fun y _ ↦ by
              rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
              exact Finset.sum_congr rfl fun a _ ↦ by simp [mem_neighborFinset]
          · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ by
              rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
              exact Finset.sum_congr rfl fun y _ ↦ by simp [mem_neighborFinset, adj_comm]
        have hs3 : ∑ a ∈ T.1, (H.neighborFinset x ∩ H.neighborFinset a).card = 3 * (t + 1) := by
          trans ∑ _a ∈ T.1, (t + 1)
          · exact Finset.sum_congr rfl fun a ha ↦ by
              rw [card_neighborFinset_inter_eq_card_commonNeighbors H x a]
              exact hH.of_not_adj (fun h ↦ hxT (h ▸ ha)) (hna a ha)
          · rw [Finset.sum_const, smul_eq_mul, T.2.card_eq]
        omega
      obtain ⟨y, hyT, hcy⟩ := hex
      exact ⟨y, ⟨hyT, hcy⟩, fun z ⟨hzT, hcz⟩ ↦ by_contra fun hzy ↦
        hzy (Finset.card_le_one.mp (h_one hxT) z
          (Finset.mem_inter.mpr ⟨(mem_neighborFinset H x z).mpr ((hcol z hzT).mp hcz), hzT⟩)
          y (Finset.mem_inter.mpr ⟨(mem_neighborFinset H x y).mpr ((hcol y hyT).mp hcy), hyT⟩))⟩
  have hcol_eq : collinearityGraph blocks = H := by
    ext x y; rw [collinearityGraph_adj]
    exact ⟨fun ⟨hne, T, hxT, hyT⟩ ↦ T.2.isClique hxT hyT hne,
      fun hadj ↦ let ⟨T, ⟨hxT, hyT⟩, _⟩ := hmem_tri hadj; ⟨hadj.ne, T, hxT, hyT⟩⟩
  exact ⟨hQ, hcol_eq, IsGeneralizedQuadrangle.card_lines_eq (blocks := blocks) (s := 2) (t := t)⟩

end SRGGQBridge

end Papers.arxiv_2012_03933
