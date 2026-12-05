module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Florez, Jonathan Higgins, Kyle Huang,
   Thomas Michael Keller, Dawei Shen, "Minimal Prime Graphs of Finite Solvable Groups",
   arXiv:2011.10403v1, https://arxiv.org/abs/2011.10403v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.Andrasfai.Brandt
public import PaperLib.GroupTheory.Order.MaslovaConjecture
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2011_10403.MinimalPrimeGraphs
public import Papers.arxiv_2011_10403.Reseminant

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymptotic Enumeration of Minimal Prime Graphs and Outlook

This module formalizes Sections 8 and 9 of Florez, Higgins, Huang, Keller, and Shen,
*Minimal Prime Graphs of Solvable Groups* (`arXiv:2011.10403`):

1. **Lemma 8.1 (`\label{non-MPG PDMPG are disconnected with 2 complete components}`)**:
   a finite graph is a possibly disconnected minimal prime graph (`IsPDMPG`) that is not a minimal
   prime graph (`IsMPG`) if and only if its complement is isomorphic to $K_{a,b}$ with $a, b \ge 1$.
2. **Corollaries 8.2 and 8.3 (sharp repaired counts)**:
   exact cardinalities of the isomorphism-class set differences
   $\tilde{\mathcal{G}}_k \setminus \mathcal{G}_k$ (`PDMPGDiffMPGClass k`, equal to `k / 2`)
   and $\hat{\mathcal{G}}_k \setminus \mathcal{G}_k$ (`MCPGDiffMPGClass k`, equal to `1` for
   $k \in \{2, 3\}$ and `k / 2 - 1` for $k \ge 4$).
3. **Section 8 Remark (L1060–1062)**:
   incomparability between maximal triangle-free `3`-colorable graphs (`IsMaxTriFreeThreeColorable`)
   and maximal triangle-free graphs (`IsMaximalTriangleFree`), witnessed by the
   `11`-vertex Grötzsch graph (`SimpleGraph.grotzschGraph`) and the `12`-vertex, `23`-edge
   counterexample (`maxTriFreeThreeColNotMaxTriFreeGraph`).
4. **Lemma 8.8 (`\label{asymptotic for labeled maximal triangle-free, 3-colorable graphs}`)**:
   the number of labeled maximal triangle-free `3`-colorable graphs on `n` vertices is at least
   $2^{\lfloor n / 4 \rfloor (n - 2 \lfloor n / 4 \rfloor)} = 2^{n^2 / 8 + o(n^2)}$.
5. **Section 9 (Outlook, Maslova's Conjecture)**:
   connection to the canonical `Group.MaslovaConjecture` open-conjecture predicate.

## Main declarations

- `isPDMPG_and_not_isMPG_iff`
- `PDMPGDiffMPGClass`, `MCPGDiffMPGClass`, `card_pdmpgDiffMPGClass`,
  `card_mcpgDiffMPGClass_of_two_or_three`, `card_mcpgDiffMPGClass_of_four_le`
- `IsMaximalTriangleFree`, `grotzschGraph_isMaximalTriangleFree_and_not_three_colorable`
- `maxTriFreeThreeColNotMaxTriFreeGraph`, `maxTriFreeThreeColNotMaxTriFreeGraph_adj`,
  `maxTriFreeThreeColNotMaxTriFreeGraph_spec`
- `LabeledMaxTriFreeThreeColorable`, `card_labeledMaxTriFreeThreeColorable_ge`,
  `card_labeledMaxTriFreeThreeColorable_asymptotic`
- Re-exports canonical `Group.MaslovaConjecture` (`PaperLib.GroupTheory.Order.MaslovaConjecture`)

## Source correspondence

- `Graph_Theory.tex` (`arXiv:2011.10403`):
  - Section 8 (`\label{non-MPG PDMPG are disconnected with 2 complete components}`, L999–1006):
    `isPDMPG_and_not_isMPG_iff`.
  - Section 8 (`\label{Counting the difference between MPG and PDMPG}`, L1010–1015):
    `PDMPGDiffMPGClass`, `card_pdmpgDiffMPGClass`.
  - Section 8 (`\label{Counting the difference between MPG and MCPG}`, L1017–1024):
    `MCPGDiffMPGClass`, `card_mcpgDiffMPGClass_of_two_or_three`,
    `card_mcpgDiffMPGClass_of_four_le`.
  - Section 8 Remark (L1060–1062): `grotzschGraph_isMaximalTriangleFree_and_not_three_colorable`,
    `maxTriFreeThreeColNotMaxTriFreeGraph`, `maxTriFreeThreeColNotMaxTriFreeGraph_spec`.
  - Section 8 (`\label{asymptotic for labeled maximal triangle-free, 3-colorable graphs}`,
    L1064–1077): `LabeledMaxTriFreeThreeColorable`, `card_labeledMaxTriFreeThreeColorable_ge`,
    `card_labeledMaxTriFreeThreeColorable_asymptotic`.
  - Section 9 (L1100–1102): `Group.MaslovaConjecture`
    (`PaperLib.GroupTheory.Order.MaslovaConjecture`).

## Formalization notes

In Corollaries 8.2 (L1011) and 8.3 (L1018) of `arXiv:2011.10403`, the proof of Corollary 8.2
counts unordered pairs `{a, b}` of positive integers summing to `k` with `a ≠ b`, omitting the
equal-part partition `a = b = k / 2` when `k` is even ($K_{k/2} \sqcup K_{k/2}$ for Corollary 8.2,
and $B_{k/2, k/2}$ for Corollary 8.3 when $k \ge 4$). Consequently $\lfloor (k - 1) / 2 \rfloor$ is
off by `1` for every even $k \ge 2$; the sharp counts proved here are $\lfloor k / 2 \rfloor$ and
$\lfloor k / 2 \rfloor - 1$ (for $k \ge 4$). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2011_10403

open SimpleGraph Asymptotics Filter

/-! ### 1. Lemma 8.1: Characterization of Disconnected Minimal Prime Graphs -/

section DisconnectedMPG

private lemma isPDMPG_compl_completeBipartiteGraph (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsPDMPG (completeBipartiteGraph (Fin a) (Fin b))ᶜ := by
  let K := completeBipartiteGraph (Fin a) (Fin b)
  have hcard : 2 ≤ Fintype.card (Fin a ⊕ Fin b) := by simp; omega
  rw [isPDMPG_iff_compl_isMaxTriFreeThreeColorable hcard, compl_compl,
    isMaxTriFreeThreeColorable_iff]
  have hcol2 : K.Colorable 2 :=
    ⟨Coloring.mk (fun x ↦ match x with | .inl _ => 0 | .inr _ => 1) fun {x y} hxy ↦ by
      cases x <;> cases y <;> simp_all [K]⟩
  have hcf : K.CliqueFree 3 := cliqueFree_three_of_colorable_two hcol2
  refine ⟨hcf, colorable_three_of_colorable_two hcol2, fun u v hne hnadj ⟨hcf', _⟩ ↦ ?_⟩
  have hno := (cliqueFree_three_sup_edge_iff hcf hne).mp hcf'
  rcases u with i | i <;> rcases v with j | j
  · exact hno (.inr ⟨0, hb⟩) ⟨by simp [K], by simp [K]⟩
  · exact hnadj (by simp)
  · exact hnadj (by simp)
  · exact hno (.inl ⟨0, ha⟩) ⟨by simp [K], by simp [K]⟩

/-- A finite graph `G` lies in $\tilde{\mathcal{G}} \setminus \mathcal{G}$
(`IsPDMPG G ∧ ¬ IsMPG G`) if and only if `Gᶜ` is isomorphic to a complete bipartite graph $K_{a,b}$
with $a, b \ge 1$. -/
theorem isPDMPG_and_not_isMPG_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    (IsPDMPG G ∧ ¬ IsMPG G) ↔
      ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nonempty (Gᶜ ≃g completeBipartiteGraph (Fin a) (Fin b)) := by
  rw [isMPG_iff_isPDMPG_and_connected]
  constructor
  · rintro ⟨hP, hnot⟩
    obtain ⟨hcard, hcf, _, _⟩ := (isPDMPG_iff G).mp hP
    exact (not_connected_and_compl_cliqueFree_three_iff hcard hcf).mp fun hc ↦ hnot ⟨hP, hc⟩
  · rintro ⟨a, b, ha, hb, ⟨e⟩⟩
    have ec : G ≃g (completeBipartiteGraph (Fin a) (Fin b))ᶜ := by
      simpa using SimpleGraph.Iso.compl e
    have hP : IsPDMPG G :=
      (iso_isPDMPG_iff ec).mpr (isPDMPG_compl_completeBipartiteGraph a b ha hb)
    obtain ⟨hcard, hcf, _, _⟩ := (isPDMPG_iff G).mp hP
    have hdisc := (not_connected_and_compl_cliqueFree_three_iff hcard hcf).mpr ⟨a, b, ha, hb, ⟨e⟩⟩
    exact ⟨hP, fun ⟨_, hc⟩ ↦ hdisc hc⟩

end DisconnectedMPG

/-! ### 2. Corollaries 8.2 and 8.3: Isomorphism-Class Set Differences -/

section SetDifferenceCounts

/-- Isomorphism classes of `k`-vertex graphs in $\tilde{\mathcal{G}}_k \setminus \mathcal{G}_k$
(`IsPDMPG G ∧ ¬ IsMPG G`). -/
def PDMPGDiffMPGClass (k : ℕ) : Type :=
  {q : Quotient (GraphIsoSetoid (Fin k)) //
    Quotient.liftOn q (fun G ↦ IsPDMPG G ∧ ¬ IsMPG G) fun G₁ G₂ h ↦ by
      obtain ⟨e⟩ := (graphIsoSetoid_r G₁ G₂).mp h
      exact propext (and_congr (iso_isPDMPG_iff e) (not_congr (iso_isMPG_iff e)))}

/-- Isomorphism classes of `k`-vertex graphs in $\hat{\mathcal{G}}_k \setminus \mathcal{G}_k$
(`IsMCPG G ∧ ¬ IsMPG G`). -/
def MCPGDiffMPGClass (k : ℕ) : Type :=
  {q : Quotient (GraphIsoSetoid (Fin k)) //
    Quotient.liftOn q (fun G ↦ IsMCPG G ∧ ¬ IsMPG G) fun G₁ G₂ h ↦ by
      obtain ⟨e⟩ := (graphIsoSetoid_r G₁ G₂).mp h
      exact propext (and_congr (iso_isMCPG_iff e) (not_congr (iso_isMPG_iff e)))}

private lemma completeBipartite_inl_preserved {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (hb₁ : 1 ≤ b₁)
    (ec : completeBipartiteGraph (Fin a₁) (Fin b₁) ≃g completeBipartiteGraph (Fin a₂) (Fin b₂))
    {x₀ : Fin a₂} (hL : ec (.inl ⟨0, ha₁⟩) = .inl x₀) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  let i₀ : Fin a₁ := ⟨0, ha₁⟩; let j₀ : Fin b₁ := ⟨0, hb₁⟩
  have hcard := Fintype.card_congr ec.toEquiv
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have hadj0 : (completeBipartiteGraph (Fin a₂) (Fin b₂)).Adj (ec (.inl i₀)) (ec (.inr j₀)) :=
    ec.map_adj_iff.mpr (by simp)
  rw [hL] at hadj0
  have hmapL : ∀ i : Fin a₁, ∃ x : Fin a₂, ec (.inl i) = .inl x := fun i ↦ by
    have h1 : (completeBipartiteGraph (Fin a₂) (Fin b₂)).Adj (ec (.inl i)) (ec (.inr j₀)) :=
      ec.map_adj_iff.mpr (by simp)
    cases hy : ec (.inr j₀) with
    | inl _ => rw [hy] at hadj0; simp at hadj0
    | inr _ =>
      rw [hy] at h1
      cases hx : ec (.inl i) with
      | inl x => exact ⟨x, rfl⟩
      | inr _ => rw [hx] at h1; simp at h1
  have hmapL' : ∀ x : Fin a₂, ∃ i : Fin a₁, ec.symm (.inl x) = .inl i := fun x ↦ by
    cases hs : ec.symm (.inl x) with
    | inl i => exact ⟨i, rfl⟩
    | inr j =>
      have h1 : (completeBipartiteGraph (Fin a₂) (Fin b₂)).Adj (ec (.inl i₀)) (.inl x) := by
        have := ec.map_adj_iff.mpr (show (completeBipartiteGraph (Fin a₁) (Fin b₁)).Adj
          (.inl i₀) (.inr j) by simp)
        rwa [← hs, ec.apply_symm_apply] at this
      rw [hL] at h1; simp at h1
  have hle1 : a₁ ≤ a₂ := by
    refine Fintype.card_fin a₁ ▸ Fintype.card_fin a₂ ▸
      Fintype.card_le_of_injective (fun i ↦ (hmapL i).choose) fun i₁ i₂ h ↦
        Sum.inl.inj <| ec.injective <|
          (hmapL i₁).choose_spec.trans ((congrArg Sum.inl h).trans (hmapL i₂).choose_spec.symm)
  have hle2 : a₂ ≤ a₁ := by
    refine Fintype.card_fin a₂ ▸ Fintype.card_fin a₁ ▸
      Fintype.card_le_of_injective (fun x ↦ (hmapL' x).choose) fun x₁ x₂ h ↦
        Sum.inl.inj <| ec.symm.injective <|
          (hmapL' x₁).choose_spec.trans ((congrArg Sum.inl h).trans (hmapL' x₂).choose_spec.symm)
  omega

private lemma completeBipartite_compl_iso_iff {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (hb₁ : 1 ≤ b₁) :
    Nonempty ((completeBipartiteGraph (Fin a₁) (Fin b₁))ᶜ ≃g
        (completeBipartiteGraph (Fin a₂) (Fin b₂))ᶜ) ↔
      (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
  let swapIso (c d : ℕ) :
      completeBipartiteGraph (Fin c) (Fin d) ≃g completeBipartiteGraph (Fin d) (Fin c) :=
    ⟨Equiv.sumComm (Fin c) (Fin d), fun {x y} ↦ by cases x <;> cases y <;> simp⟩
  constructor
  · rintro ⟨e⟩
    have ec : completeBipartiteGraph (Fin a₁) (Fin b₁) ≃g
        completeBipartiteGraph (Fin a₂) (Fin b₂) := by simpa using SimpleGraph.Iso.compl e
    cases hL : ec (.inl ⟨0, ha₁⟩) with
    | inl x₀ => exact Or.inl (completeBipartite_inl_preserved ha₁ hb₁ ec hL)
    | inr y₀ =>
      have hL' : (ec.trans (swapIso a₂ b₂)) (.inl ⟨0, ha₁⟩) = .inl y₀ := by
        simp [RelIso.trans_apply, hL, swapIso]
      exact Or.inr (completeBipartite_inl_preserved ha₁ hb₁ (ec.trans (swapIso a₂ b₂)) hL')
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Iso.refl⟩
    · exact ⟨SimpleGraph.Iso.compl (swapIso a₁ b₁)⟩

/-- For every `k : ℕ`, the number of unlabeled `k`-vertex graphs in
$\tilde{\mathcal{G}}_k \setminus \mathcal{G}_k$ equals `k / 2`. -/
theorem card_pdmpgDiffMPGClass (k : ℕ) :
    Nat.card (PDMPGDiffMPGClass k) = k / 2 := by
  let toGraph : Fin (k / 2) → SimpleGraph (Fin k) := fun t ↦
    ((completeBipartiteGraph (Fin (k - (t.val + 1))) (Fin (t.val + 1)))ᶜ).overFin
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have htoIso : ∀ t : Fin (k / 2),
      Nonempty (toGraph t ≃g
        (completeBipartiteGraph (Fin (k - (t.val + 1))) (Fin (t.val + 1)))ᶜ) := fun t ↦
    ⟨(overFinIso _ _).symm⟩
  let f : Fin (k / 2) → PDMPGDiffMPGClass k := fun t ↦
    ⟨Quotient.mk (GraphIsoSetoid (Fin k)) (toGraph t), by
      obtain ⟨e⟩ := htoIso t
      exact isPDMPG_and_not_isMPG_iff.mpr ⟨k - (t.val + 1), t.val + 1, by omega, by omega,
        ⟨(SimpleGraph.Iso.compl e).trans ⟨Equiv.refl _, fun {x y} ↦ by simp⟩⟩⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun s t hst ↦ ?_, fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun G hG ↦ ?_) hq⟩
    · have hr := (Quotient.eq (r := GraphIsoSetoid (Fin k))).mp (congrArg Subtype.val hst)
      obtain ⟨e⟩ := (graphIsoSetoid_r _ _).mp hr
      obtain ⟨es⟩ := htoIso s; obtain ⟨et⟩ := htoIso t
      have heq := (completeBipartite_compl_iso_iff (by omega) (by omega)).mp
        ⟨(es.symm.trans e).trans et⟩
      have hs := s.isLt; have ht := t.isLt
      exact Fin.ext (by omega)
    · obtain ⟨a, b, ha, hb, ⟨e⟩⟩ := isPDMPG_and_not_isMPG_iff.mp hG
      have hcard := Fintype.card_congr e.toEquiv
      simp only [Fintype.card_fin, Fintype.card_sum] at hcard
      by_cases hab : b ≤ a
      · let t : Fin (k / 2) := ⟨b - 1, by omega⟩
        obtain ⟨et⟩ := htoIso t
        have eK : (completeBipartiteGraph (Fin (k - (t.val + 1))) (Fin (t.val + 1)))ᶜ ≃g G := by
          rw [show k - (t.val + 1) = a by dsimp [t]; omega, show t.val + 1 = b by dsimp [t]; omega]
          exact (SimpleGraph.Iso.compl e).symm.trans ⟨Equiv.refl _, fun {x y} ↦ by simp⟩
        exact ⟨t, Subtype.ext (Quotient.sound ((graphIsoSetoid_r _ _).mpr ⟨et.trans eK⟩))⟩
      · let t : Fin (k / 2) := ⟨a - 1, by omega⟩
        obtain ⟨et⟩ := htoIso t
        have eswap : (completeBipartiteGraph (Fin b) (Fin a))ᶜ ≃g
            (completeBipartiteGraph (Fin a) (Fin b))ᶜ :=
          SimpleGraph.Iso.compl
            ⟨Equiv.sumComm (Fin b) (Fin a), fun {x y} ↦ by cases x <;> cases y <;> simp⟩
        have eK : (completeBipartiteGraph (Fin (k - (t.val + 1))) (Fin (t.val + 1)))ᶜ ≃g G := by
          rw [show k - (t.val + 1) = b by dsimp [t]; omega, show t.val + 1 = a by dsimp [t]; omega]
          exact eswap.trans
            ((SimpleGraph.Iso.compl e).symm.trans ⟨Equiv.refl _, fun {x y} ↦ by simp⟩)
        exact ⟨t, Subtype.ext (Quotient.sound ((graphIsoSetoid_r _ _).mpr ⟨et.trans eK⟩))⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

private lemma degree_completeBridgeGraph_inl {m n : ℕ} (i : Fin m) :
    (completeBridgeGraph m n).degree (.inl i) =
      if i.val = 0 ∧ 0 < n then m else m - 1 := by
  classical
  have hsub : (completeBridgeGraph m n).neighborFinset (.inl i) =
      ((Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        if h : i.val = 0 ∧ 0 < n then {Sum.inr ⟨0, h.2⟩} else ∅ := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_map, Finset.mem_erase,
      Finset.mem_univ, and_true, Function.Embedding.coeFn_mk]
    rcases x with j | j
    · split_ifs with h <;> simp [completeBridgeGraph_adj_inl_inl, eq_comm]
    · split_ifs with h
      · simp only [completeBridgeGraph_adj_inl_inr, h.1, true_and, Finset.mem_singleton,
          Sum.inr.injEq, and_false, exists_false, false_or]
        exact ⟨fun hj ↦ Fin.ext hj, fun hj ↦ by subst hj; rfl⟩
      · simp only [completeBridgeGraph_adj_inl_inr, Finset.notMem_empty, or_false,
          and_false, exists_false, iff_false, not_and]
        exact fun hi0 hj0 ↦ h ⟨hi0, by omega⟩
  have hdisj : Disjoint ((Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩)
      (if h : i.val = 0 ∧ 0 < n then ({Sum.inr ⟨0, h.2⟩} : Finset (Fin m ⊕ Fin n)) else ∅) := by
    split_ifs <;> simp
  rw [← card_neighborFinset_eq_degree, hsub, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]
  have := i.isLt
  by_cases h1 : i.val = 0 ∧ 0 < n
  · simp [h1]; omega
  · simp [h1]

private lemma degree_congr_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (x : V) : G.degree x = H.degree (e x) := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ e y) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    fun z hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩
  · rw [mem_neighborFinset] at hy ⊢; exact e.map_adj_iff.mpr hy
  · rw [mem_neighborFinset] at hz ⊢
    exact e.map_adj_iff.mp (by simpa [e.apply_symm_apply] using hz)

private lemma degree_completeBridgeGraph_inr {m n : ℕ} (j : Fin n) :
    (completeBridgeGraph m n).degree (.inr j) =
      if j.val = 0 ∧ 0 < m then n else n - 1 := by
  let sw : completeBridgeGraph m n ≃g completeBridgeGraph n m :=
    ⟨Equiv.sumComm (Fin m) (Fin n), fun {x y} ↦ by cases x <;> cases y <;> simp [and_comm]⟩
  simpa [sw] using (degree_congr_iso sw (.inr j)).trans (degree_completeBridgeGraph_inl j)

private lemma completeBridgeGraph_iso_eq {m₁ n₁ m₂ n₂ : ℕ}
    (h₁ : 2 ≤ n₁ ∧ n₁ ≤ m₁) (h₂ : 2 ≤ n₂ ∧ n₂ ≤ m₂)
    (e : completeBridgeGraph m₁ n₁ ≃g completeBridgeGraph m₂ n₂) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  have hcard := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have hmin1 : (completeBridgeGraph m₁ n₁).degree (.inr ⟨1, by omega⟩) = n₁ - 1 := by
    rw [degree_completeBridgeGraph_inr]; simp
  have hge1 : ∀ x, n₁ - 1 ≤ (completeBridgeGraph m₁ n₁).degree x := by
    rintro (i | j)
    · rw [degree_completeBridgeGraph_inl]; split_ifs <;> omega
    · rw [degree_completeBridgeGraph_inr]; split_ifs <;> omega
  have hmin2 : (completeBridgeGraph m₂ n₂).degree (.inr ⟨1, by omega⟩) = n₂ - 1 := by
    rw [degree_completeBridgeGraph_inr]; simp
  have hge2 : ∀ y, n₂ - 1 ≤ (completeBridgeGraph m₂ n₂).degree y := by
    rintro (i | j)
    · rw [degree_completeBridgeGraph_inl]; split_ifs <;> omega
    · rw [degree_completeBridgeGraph_inr]; split_ifs <;> omega
  have hle1 : n₂ - 1 ≤ n₁ - 1 := by
    have := hge2 (e (.inr ⟨1, by omega⟩))
    rwa [← degree_congr_iso e, hmin1] at this
  have hle2 : n₁ - 1 ≤ n₂ - 1 := by
    have := hge1 (e.symm (.inr ⟨1, by omega⟩))
    rwa [← degree_congr_iso e.symm, hmin2] at this
  omega

/-- For `k = 2` or `k = 3`, the number of unlabeled `k`-vertex graphs in
$\hat{\mathcal{G}}_k \setminus \mathcal{G}_k$ equals `1`. -/
theorem card_mcpgDiffMPGClass_of_two_or_three {k : ℕ} (hk : k = 2 ∨ k = 3) :
    Nat.card (MCPGDiffMPGClass k) = 1 := by
  rcases hk with rfl | rfl
  · let G₀ : SimpleGraph (Fin 2) := (completeBridgeGraph 1 1).overFin (by decide)
    have hIso₀ : Nonempty (G₀ ≃g completeBridgeGraph 1 1) := ⟨(overFinIso _ _).symm⟩
    let q₀ : MCPGDiffMPGClass 2 :=
      ⟨Quotient.mk (GraphIsoSetoid (Fin 2)) G₀, isMCPG_and_not_isMPG_iff_isMCPGBridge.mpr
        ((isMCPGBridge_iff G₀).mpr ⟨1, 1, Or.inr ⟨rfl, Or.inl rfl⟩, hIso₀⟩)⟩
    have huniq : ∀ x : MCPGDiffMPGClass 2, x = q₀ := fun ⟨q, hq⟩ ↦
      Quotient.inductionOn q (fun G hG ↦ by
        obtain ⟨m, n, hmn, ⟨e⟩⟩ :=
          (isMCPGBridge_iff G).mp (isMCPG_and_not_isMPG_iff_isMCPGBridge.mp hG)
        have hc := Fintype.card_congr e.toEquiv
        simp only [Fintype.card_fin, Fintype.card_sum] at hc
        obtain ⟨rfl, rfl⟩ : m = 1 ∧ n = 1 := ⟨by omega, by omega⟩
        obtain ⟨e₀⟩ := hIso₀
        exact Subtype.ext (Quotient.sound ((graphIsoSetoid_r _ _).mpr ⟨e.trans e₀.symm⟩))) hq
    rw [Nat.card_congr ⟨fun _ ↦ (), fun _ ↦ q₀, fun x ↦ (huniq x).symm, fun _ ↦ rfl⟩,
      Nat.card_unique]
  · let G₀ : SimpleGraph (Fin 3) := (completeBridgeGraph 2 1).overFin (by decide)
    have hIso₀ : Nonempty (G₀ ≃g completeBridgeGraph 2 1) := ⟨(overFinIso _ _).symm⟩
    let q₀ : MCPGDiffMPGClass 3 :=
      ⟨Quotient.mk (GraphIsoSetoid (Fin 3)) G₀, isMCPG_and_not_isMPG_iff_isMCPGBridge.mpr
        ((isMCPGBridge_iff G₀).mpr ⟨2, 1, Or.inr ⟨rfl, Or.inr rfl⟩, hIso₀⟩)⟩
    have huniq : ∀ x : MCPGDiffMPGClass 3, x = q₀ := fun ⟨q, hq⟩ ↦
      Quotient.inductionOn q (fun G hG ↦ by
        obtain ⟨m, n, hmn, ⟨e⟩⟩ :=
          (isMCPGBridge_iff G).mp (isMCPG_and_not_isMPG_iff_isMCPGBridge.mp hG)
        have hc := Fintype.card_congr e.toEquiv
        simp only [Fintype.card_fin, Fintype.card_sum] at hc
        obtain ⟨rfl, rfl⟩ : m = 2 ∧ n = 1 := ⟨by omega, by omega⟩
        obtain ⟨e₀⟩ := hIso₀
        exact Subtype.ext (Quotient.sound ((graphIsoSetoid_r _ _).mpr ⟨e.trans e₀.symm⟩))) hq
    rw [Nat.card_congr ⟨fun _ ↦ (), fun _ ↦ q₀, fun x ↦ (huniq x).symm, fun _ ↦ rfl⟩,
      Nat.card_unique]

/-- For every `k ≥ 4`, the number of unlabeled `k`-vertex graphs in
$\hat{\mathcal{G}}_k \setminus \mathcal{G}_k$ equals `k / 2 - 1`. -/
theorem card_mcpgDiffMPGClass_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    Nat.card (MCPGDiffMPGClass k) = k / 2 - 1 := by
  let toGraph : Fin (k / 2 - 1) → SimpleGraph (Fin k) := fun t ↦
    (completeBridgeGraph (k - (t.val + 2)) (t.val + 2)).overFin
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have htoIso : ∀ t : Fin (k / 2 - 1),
      Nonempty (toGraph t ≃g completeBridgeGraph (k - (t.val + 2)) (t.val + 2)) := fun t ↦
    ⟨(overFinIso _ _).symm⟩
  let f : Fin (k / 2 - 1) → MCPGDiffMPGClass k := fun t ↦
    ⟨Quotient.mk (GraphIsoSetoid (Fin k)) (toGraph t),
      isMCPG_and_not_isMPG_iff_isMCPGBridge.mpr ((isMCPGBridge_iff _).mpr
        ⟨k - (t.val + 2), t.val + 2, Or.inl ⟨by omega, by omega⟩, htoIso t⟩)⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun s t hst ↦ ?_, fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun G hG ↦ ?_) hq⟩
    · have hr := (Quotient.eq (r := GraphIsoSetoid (Fin k))).mp (congrArg Subtype.val hst)
      obtain ⟨e⟩ := (graphIsoSetoid_r _ _).mp hr
      obtain ⟨es⟩ := htoIso s; obtain ⟨et⟩ := htoIso t
      have heq := completeBridgeGraph_iso_eq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ((es.symm.trans e).trans et)
      exact Fin.ext (by omega)
    · obtain ⟨m, n, hmn, ⟨e⟩⟩ :=
        (isMCPGBridge_iff G).mp (isMCPG_and_not_isMPG_iff_isMCPGBridge.mp hG)
      have hc := Fintype.card_congr e.toEquiv
      simp only [Fintype.card_fin, Fintype.card_sum] at hc
      have hn2 : 2 ≤ n ∧ n ≤ m := by omega
      let t : Fin (k / 2 - 1) := ⟨n - 2, by omega⟩
      obtain ⟨et⟩ := htoIso t
      have eB : completeBridgeGraph (k - (t.val + 2)) (t.val + 2) ≃g G := by
        rw [show k - (t.val + 2) = m by dsimp [t]; omega, show t.val + 2 = n by dsimp [t]; omega]
        exact e.symm
      exact ⟨t, Subtype.ext (Quotient.sound ((graphIsoSetoid_r _ _).mpr ⟨et.trans eB⟩))⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

end SetDifferenceCounts

/-! ### 3. Section 8 Remark: Incomparability with Maximal Triangle-Free Graphs -/

section IncomparabilityRemark

/-- A simple graph `G` is *maximal triangle-free* if it is triangle-free (`G.CliqueFree 3`) and
every pair of distinct non-adjacent vertices has a common neighbor. -/
def IsMaximalTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  G.CliqueFree 3 ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w

/-- The canonical `11`-vertex Grötzsch graph `SimpleGraph.grotzschGraph` is maximal triangle-free
(`IsMaximalTriangleFree`), yet is not `3`-colorable (`¬ IsMaxTriFreeThreeColorable`). -/
theorem grotzschGraph_isMaximalTriangleFree_and_not_three_colorable :
    IsMaximalTriangleFree SimpleGraph.grotzschGraph ∧
      ¬ IsMaxTriFreeThreeColorable SimpleGraph.grotzschGraph := by
  have hcomm : ∀ u v : Fin 11, u ≠ v → ¬ SimpleGraph.grotzschGraph.Adj u v →
      ∃ w : Fin 11, SimpleGraph.grotzschGraph.Adj u w ∧ SimpleGraph.grotzschGraph.Adj v w := by
    decide
  exact ⟨⟨SimpleGraph.cliqueFree_three_grotzschGraph, hcomm⟩, fun h ↦
    SimpleGraph.not_colorable_three_grotzschGraph ((isMaxTriFreeThreeColorable_iff _).mp h).2.1⟩

private def e12DirBool (u v : Fin 12) : Bool :=
  match u.val, v.val with
  | 0, 1 | 0, 4 | 0, 6 | 0, 9 | 1, 2 | 1, 5 | 1, 7 | 2, 3 | 2, 6 | 2, 8 => true
  | 3, 4 | 3, 7 | 3, 9 | 4, 5 | 4, 8 | 5, 11 | 6, 10 | 6, 11 => true
  | 7, 10 | 7, 11 | 8, 10 | 9, 10 | 9, 11 => true
  | _, _ => false

private def e12AdjBool (u v : Fin 12) : Bool :=
  e12DirBool u v || e12DirBool v u

/-- A `12`-vertex, `23`-edge maximal triangle-free `3`-colorable graph that is not maximal
triangle-free: adding `{5, 10}` or `{8, 11}` preserves triangle-freeness while destroying
`3`-colorability. -/
def maxTriFreeThreeColNotMaxTriFreeGraph : SimpleGraph (Fin 12) where
  Adj u v :=
    (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(0, 6) ∨ s(u, v) = s(0, 9) ∨
     s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 5) ∨ s(u, v) = s(1, 7) ∨
     s(u, v) = s(2, 3) ∨ s(u, v) = s(2, 6) ∨ s(u, v) = s(2, 8) ∨
     s(u, v) = s(3, 4) ∨ s(u, v) = s(3, 7) ∨ s(u, v) = s(3, 9) ∨
     s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 8) ∨
     s(u, v) = s(5, 11) ∨ s(u, v) = s(6, 10) ∨ s(u, v) = s(6, 11) ∨
     s(u, v) = s(7, 10) ∨ s(u, v) = s(7, 11) ∨ s(u, v) = s(8, 10) ∨
     s(u, v) = s(9, 10) ∨ s(u, v) = s(9, 11))
  symm := ⟨fun u v h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

/-- Adjacency characterization of `maxTriFreeThreeColNotMaxTriFreeGraph`. -/
theorem maxTriFreeThreeColNotMaxTriFreeGraph_adj (u v : Fin 12) :
    maxTriFreeThreeColNotMaxTriFreeGraph.Adj u v ↔
      (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(0, 6) ∨ s(u, v) = s(0, 9) ∨
       s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 5) ∨ s(u, v) = s(1, 7) ∨
       s(u, v) = s(2, 3) ∨ s(u, v) = s(2, 6) ∨ s(u, v) = s(2, 8) ∨
       s(u, v) = s(3, 4) ∨ s(u, v) = s(3, 7) ∨ s(u, v) = s(3, 9) ∨
       s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 8) ∨
       s(u, v) = s(5, 11) ∨ s(u, v) = s(6, 10) ∨ s(u, v) = s(6, 11) ∨
       s(u, v) = s(7, 10) ∨ s(u, v) = s(7, 11) ∨ s(u, v) = s(8, 10) ∨
       s(u, v) = s(9, 10) ∨ s(u, v) = s(9, 11)) :=
  Iff.rfl

/-- Decidable adjacency instance for `maxTriFreeThreeColNotMaxTriFreeGraph`. -/
instance instDecidableRelMaxTriFreeThreeColNotMaxTriFreeGraphAdj :
    DecidableRel maxTriFreeThreeColNotMaxTriFreeGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(0, 6) ∨ s(u, v) = s(0, 9) ∨
     s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 5) ∨ s(u, v) = s(1, 7) ∨
     s(u, v) = s(2, 3) ∨ s(u, v) = s(2, 6) ∨ s(u, v) = s(2, 8) ∨
     s(u, v) = s(3, 4) ∨ s(u, v) = s(3, 7) ∨ s(u, v) = s(3, 9) ∨
     s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 8) ∨
     s(u, v) = s(5, 11) ∨ s(u, v) = s(6, 10) ∨ s(u, v) = s(6, 11) ∨
     s(u, v) = s(7, 10) ∨ s(u, v) = s(7, 11) ∨ s(u, v) = s(8, 10) ∨
     s(u, v) = s(9, 10) ∨ s(u, v) = s(9, 11)))

private lemma e12AdjBool_iff (u v : Fin 12) :
    e12AdjBool u v = true ↔ maxTriFreeThreeColNotMaxTriFreeGraph.Adj u v := by
  revert u v; decide

private def e12CommonNeighbor (u v : Fin 12) : Fin 12 :=
  match u.val, v.val with
  | 0, 2 | 2, 0 => 1 | 0, 3 | 3, 0 => 4 | 0, 5 | 5, 0 => 1 | 0, 7 | 7, 0 => 1
  | 0, 8 | 8, 0 => 4 | 0, 10 | 10, 0 => 6 | 0, 11 | 11, 0 => 6 | 1, 3 | 3, 1 => 2
  | 1, 4 | 4, 1 => 0 | 1, 6 | 6, 1 => 0 | 1, 8 | 8, 1 => 2 | 1, 9 | 9, 1 => 0
  | 1, 10 | 10, 1 => 7 | 1, 11 | 11, 1 => 5 | 2, 4 | 4, 2 => 3 | 2, 5 | 5, 2 => 1
  | 2, 7 | 7, 2 => 1 | 2, 9 | 9, 2 => 3 | 2, 10 | 10, 2 => 6 | 2, 11 | 11, 2 => 6
  | 3, 5 | 5, 3 => 4 | 3, 6 | 6, 3 => 2 | 3, 8 | 8, 3 => 2 | 3, 10 | 10, 3 => 7
  | 3, 11 | 11, 3 => 7 | 4, 6 | 6, 4 => 0 | 4, 7 | 7, 4 => 3 | 4, 9 | 9, 4 => 0
  | 4, 10 | 10, 4 => 8 | 4, 11 | 11, 4 => 5 | 5, 6 | 6, 5 => 11 | 5, 7 | 7, 5 => 1
  | 5, 8 | 8, 5 => 4 | 5, 9 | 9, 5 => 11 | 6, 7 | 7, 6 => 10 | 6, 8 | 8, 6 => 2
  | 6, 9 | 9, 6 => 0 | 7, 8 | 8, 7 => 10 | 7, 9 | 9, 7 => 3 | 8, 9 | 9, 8 => 10
  | 10, 11 | 11, 10 => 6 | _, _ => 0

private lemma e12_cliqueFree_three : maxTriFreeThreeColNotMaxTriFreeGraph.CliqueFree 3 := by
  rw [cliqueFree_three_iff_no_triangle]
  have hb : ∀ u v : Fin 12, e12AdjBool u v = true →
      ∀ w : Fin 12, ¬ (e12AdjBool u w = true ∧ e12AdjBool v w = true) := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> decide
  exact fun u v w huv hvw huw ↦ hb u v ((e12AdjBool_iff u v).mpr huv) w
    ⟨(e12AdjBool_iff u w).mpr huw, (e12AdjBool_iff v w).mpr hvw⟩

/-- `maxTriFreeThreeColNotMaxTriFreeGraph` is a maximal triangle-free `3`-colorable graph that is
not maximal triangle-free. -/
theorem maxTriFreeThreeColNotMaxTriFreeGraph_spec :
    IsMaxTriFreeThreeColorable maxTriFreeThreeColNotMaxTriFreeGraph ∧
      ¬ IsMaximalTriangleFree maxTriFreeThreeColNotMaxTriFreeGraph := by
  let E := maxTriFreeThreeColNotMaxTriFreeGraph
  have hcf : E.CliqueFree 3 := e12_cliqueFree_three
  let col : Fin 12 → Fin 3
    | 0 | 2 | 5 | 10 => 0
    | 1 | 3 | 8 | 11 => 1
    | 4 | 6 | 7 | 9 => 2
  have hcol : E.Colorable 3 := ⟨Coloring.mk col (by decide)⟩
  have hcases : ∀ u v : Fin 12, u ≠ v → ¬ E.Adj u v →
      (E.Adj u (e12CommonNeighbor u v) ∧ E.Adj v (e12CommonNeighbor u v)) ∨
        s(u, v) = s(5, 10) ∨ s(u, v) = s(8, 11) := by decide
  have hnot5_10 : ¬ (E ⊔ SimpleGraph.edge 5 10).Colorable 3 := fun ⟨c⟩ ↦ by
    let f1 : Fin 11 → Fin 12 := fun i ↦ ⟨i.val, by omega⟩
    have hf1_bool : ∀ i j : Fin 11,
        ((i.val < 5 ∧ j.val < 5 ∧ ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val)) ∨
          (i.val < 5 ∧ 5 ≤ j.val ∧ j.val < 10 ∧
            ((i.val + 1) % 5 = j.val - 5 ∨ (j.val - 5 + 1) % 5 = i.val)) ∨
          (5 ≤ i.val ∧ i.val < 10 ∧ j.val < 5 ∧
            ((j.val + 1) % 5 = i.val - 5 ∨ (i.val - 5 + 1) % 5 = j.val)) ∨
          (i.val = 10 ∧ 5 ≤ j.val ∧ j.val < 10) ∨ (5 ≤ i.val ∧ i.val < 10 ∧ j.val = 10)) →
        (e12AdjBool (f1 i) (f1 j) = true ∨ s(f1 i, f1 j) = s(5, 10)) := by decide
    have hf1 : ∀ i j : Fin 11, SimpleGraph.grotzschGraph.Adj i j →
        (E ⊔ SimpleGraph.edge 5 10).Adj (f1 i) (f1 j) := fun i j hij ↦ by
      have hne : f1 i ≠ f1 j := fun h ↦
        (SimpleGraph.grotzschGraph.ne_of_adj hij) (Fin.ext (by simpa [f1] using congrArg Fin.val h))
      rcases hf1_bool i j (SimpleGraph.grotzschGraph_adj.mp hij) with hE | h510
      · exact Or.inl ((e12AdjBool_iff _ _).mp hE)
      · exact Or.inr ((edge_adj (s := 5) (t := 10) _ _).mpr ⟨Sym2.eq_iff.mp h510, hne⟩)
    exact SimpleGraph.not_colorable_three_grotzschGraph ⟨c.comp ⟨f1, fun h ↦ hf1 _ _ h⟩⟩
  have hnot8_11 : ¬ (E ⊔ SimpleGraph.edge 8 11).Colorable 3 := fun ⟨c⟩ ↦ by
    let f2 : Fin 11 → Fin 12 := fun i ↦ if h : i.val < 10 then ⟨i.val, by omega⟩ else 11
    have hf2_bool : ∀ i j : Fin 11,
        ((i.val < 5 ∧ j.val < 5 ∧ ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val)) ∨
          (i.val < 5 ∧ 5 ≤ j.val ∧ j.val < 10 ∧
            ((i.val + 1) % 5 = j.val - 5 ∨ (j.val - 5 + 1) % 5 = i.val)) ∨
          (5 ≤ i.val ∧ i.val < 10 ∧ j.val < 5 ∧
            ((j.val + 1) % 5 = i.val - 5 ∨ (i.val - 5 + 1) % 5 = j.val)) ∨
          (i.val = 10 ∧ 5 ≤ j.val ∧ j.val < 10) ∨ (5 ≤ i.val ∧ i.val < 10 ∧ j.val = 10)) →
        (e12AdjBool (f2 i) (f2 j) = true ∨ s(f2 i, f2 j) = s(8, 11)) := by decide
    have hf2 : ∀ i j : Fin 11, SimpleGraph.grotzschGraph.Adj i j →
        (E ⊔ SimpleGraph.edge 8 11).Adj (f2 i) (f2 j) := fun i j hij ↦ by
      have hne : f2 i ≠ f2 j := fun h ↦
        (SimpleGraph.grotzschGraph.ne_of_adj hij) (by revert i j h; decide)
      rcases hf2_bool i j (SimpleGraph.grotzschGraph_adj.mp hij) with hE | h811
      · exact Or.inl ((e12AdjBool_iff _ _).mp hE)
      · exact Or.inr ((edge_adj (s := 8) (t := 11) _ _).mpr ⟨Sym2.eq_iff.mp h811, hne⟩)
    exact SimpleGraph.not_colorable_three_grotzschGraph ⟨c.comp ⟨f2, fun h ↦ hf2 _ _ h⟩⟩
  refine ⟨(isMaxTriFreeThreeColorable_iff E).mpr ⟨hcf, hcol, fun u v hne hnadj ⟨hcf', hcol'⟩ ↦ ?_⟩,
    fun ⟨_, hmax⟩ ↦ ?_⟩
  · rcases hcases u v hne hnadj with hw | he5 | he8
    · exact (cliqueFree_three_sup_edge_iff hcf hne).mp hcf' (e12CommonNeighbor u v) hw
    · have hed : SimpleGraph.edge u v = SimpleGraph.edge 5 10 := by
        ext x y; simp only [edge_adj, ← Sym2.eq_iff, he5]
      rw [hed] at hcol'; exact hnot5_10 hcol'
    · have hed : SimpleGraph.edge u v = SimpleGraph.edge 8 11 := by
        ext x y; simp only [edge_adj, ← Sym2.eq_iff, he8]
      rw [hed] at hcol'; exact hnot8_11 hcol'
  · obtain ⟨w, hw⟩ := hmax 5 10 (by decide) (by decide)
    exact (by decide : ∀ w : Fin 12, ¬ (E.Adj 5 w ∧ E.Adj 10 w)) w hw

end IncomparabilityRemark

/-! ### 4. Lemma 8.8: Asymptotic Lower Bound for Labeled Maximal Triangle-Free 3-Colorable Graphs -/

section AsymptoticLowerBound

/-- Labeled maximal triangle-free `3`-colorable graphs on `Fin n`. -/
def LabeledMaxTriFreeThreeColorable (n : ℕ) : Type :=
  {G : SimpleGraph (Fin n) // IsMaxTriFreeThreeColorable G}

/-- `Finite` instance on `LabeledMaxTriFreeThreeColorable n`. -/
instance instFiniteLabeledMaxTriFreeThreeColorable (n : ℕ) :
    Finite (LabeledMaxTriFreeThreeColorable n) :=
  let f : LabeledMaxTriFreeThreeColorable n → Set (Fin n × Fin n) :=
    fun G ↦ {p | G.1.Adj p.1 p.2}
  Finite.of_injective f fun _ _ h ↦ Subtype.ext <| SimpleGraph.ext <| funext fun u ↦
    funext fun v ↦ propext (Set.ext_iff.mp h (u, v))

private def partColor (n : ℕ) (x : Fin n) : Fin 3 :=
  if x.val < n / 4 then 0 else if x.val < 2 * (n / 4) then 1 else 2

private def seedDirRel (n : ℕ) (r : Fin (n / 4) → Fin (n - 2 * (n / 4)) → Bool)
    (x y : Fin n) : Prop :=
  (∃ (hx : x.val < n / 4) (hy : 2 * (n / 4) ≤ y.val),
    r ⟨x.val, hx⟩ ⟨y.val - 2 * (n / 4), by have := y.isLt; omega⟩ = true) ∨
  (x.val < n / 4 ∧ y.val = x.val + n / 4) ∨
  (∃ (hx : n / 4 ≤ x.val ∧ x.val < 2 * (n / 4)) (hy : 2 * (n / 4) ≤ y.val),
    r ⟨x.val - n / 4, by omega⟩ ⟨y.val - 2 * (n / 4), by have := y.isLt; omega⟩ = false)

private def baseBipartiteSeed (n : ℕ) (r : Fin (n / 4) → Fin (n - 2 * (n / 4)) → Bool) :
    SimpleGraph (Fin n) where
  Adj x y := seedDirRel n r x y ∨ seedDirRel n r y x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | h <;> rcases h with ⟨hx, hy, _⟩ | ⟨hx, hy⟩ | ⟨⟨hx1, hx2⟩, hy, _⟩ <;> omega⟩

private lemma baseBipartiteSeed_colorable_three (n : ℕ)
    (r : Fin (n / 4) → Fin (n - 2 * (n / 4)) → Bool) :
    (baseBipartiteSeed n r).Colorable 3 := by
  refine ⟨Coloring.mk (partColor n) fun {x y} hxy ↦ ?_⟩
  rcases hxy with hrel | hrel
  · rcases hrel with ⟨hx, hy, _⟩ | ⟨hx, hy⟩ | ⟨⟨hx1, hx2⟩, hy, _⟩ <;>
      · dsimp [partColor]; split_ifs <;> omega
  · rcases hrel with ⟨hy, hx, _⟩ | ⟨hy, hx⟩ | ⟨⟨hy1, hy2⟩, hx, _⟩ <;>
      · dsimp [partColor]; split_ifs <;> omega

private lemma baseBipartiteSeed_no_dir_triangle (n : ℕ)
    (r : Fin (n / 4) → Fin (n - 2 * (n / 4)) → Bool)
    {x y z : Fin n} (hxy : seedDirRel n r x y) (hyz : seedDirRel n r y z)
    (hxz : (baseBipartiteSeed n r).Adj x z) : False := by
  rcases hxy with ⟨hx, hy, _⟩ | ⟨hx, hy⟩ | ⟨⟨hx1, hx2⟩, hy, _⟩
  · rcases hyz with ⟨hy', _, _⟩ | ⟨hy', _⟩ | ⟨⟨_, hy2⟩, _, _⟩ <;> omega
  · rcases hyz with ⟨hy', _, _⟩ | ⟨hy', _⟩ | ⟨⟨hy1, hy2⟩, hz, hryz⟩
    · omega
    · omega
    · rcases hxz with (⟨hx', hz', hrxz⟩ | ⟨_, hz'⟩ | ⟨⟨hx1, _⟩, _, _⟩) |
          (⟨hz', _, _⟩ | ⟨hz', _⟩ | ⟨⟨_, hz2⟩, _, _⟩)
      · have hi : (⟨y.val - n / 4, by omega⟩ : Fin (n / 4)) = ⟨x.val, hx'⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hi] at hryz
        exact Bool.noConfusion (hryz.symm.trans hrxz)
      all_goals omega
  · rcases hyz with ⟨hy', _, _⟩ | ⟨hy', _⟩ | ⟨⟨_, hy2⟩, _, _⟩ <;> omega

private lemma baseBipartiteSeed_cliqueFree_three (n : ℕ)
    (r : Fin (n / 4) → Fin (n - 2 * (n / 4)) → Bool) :
    (baseBipartiteSeed n r).CliqueFree 3 := by
  rw [cliqueFree_three_iff_no_triangle]
  intro u v w huv hvw huw
  have h1 : (baseBipartiteSeed n r).Adj u v := huv
  have h2 : (baseBipartiteSeed n r).Adj v w := hvw
  have h3 : (baseBipartiteSeed n r).Adj u w := huw
  rcases huv with huv_d | hvu_d
  · rcases hvw with hvw_d | hwv_d
    · exact baseBipartiteSeed_no_dir_triangle n r huv_d hvw_d h3
    · rcases huw with huw_d | hwu_d
      · exact baseBipartiteSeed_no_dir_triangle n r huw_d hwv_d h1
      · exact baseBipartiteSeed_no_dir_triangle n r hwu_d huv_d h2.symm
  · rcases hvw with hvw_d | hwv_d
    · rcases huw with huw_d | hwu_d
      · exact baseBipartiteSeed_no_dir_triangle n r hvu_d huw_d h2
      · exact baseBipartiteSeed_no_dir_triangle n r hvw_d hwu_d h1.symm
    · exact baseBipartiteSeed_no_dir_triangle n r hwv_d hvu_d h3.symm

/-- For every `n : ℕ`, the number of labeled maximal triangle-free `3`-colorable graphs on
`Fin n` is at least `2 ^ ((n / 4) * (n - 2 * (n / 4)))`. -/
theorem card_labeledMaxTriFreeThreeColorable_ge (n : ℕ) :
    2 ^ ((n / 4) * (n - 2 * (n / 4))) ≤ Nat.card (LabeledMaxTriFreeThreeColorable n) := by
  classical
  let R := Fin (n / 4) → Fin (n - 2 * (n / 4)) → Bool
  have hcardR : Nat.card R = 2 ^ ((n / 4) * (n - 2 * (n / 4))) := by
    rw [Nat.card_eq_fintype_card]
    simp only [R, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool, ← pow_mul, mul_comm (n - 2 * (n / 4))]
  have hex : ∀ r : R, ∃ M : LabeledMaxTriFreeThreeColorable n, baseBipartiteSeed n r ≤ M.1 :=
    fun r ↦ by
      obtain ⟨M, hle, hM⟩ := exists_le_isMaxTriFreeThreeColorable
        (baseBipartiteSeed_cliqueFree_three n r) (baseBipartiteSeed_colorable_three n r)
      exact ⟨⟨M, hM⟩, hle⟩
  let embed : R → LabeledMaxTriFreeThreeColorable n := fun r ↦ (hex r).choose
  have hinj : Function.Injective embed := fun r₁ r₂ heq ↦ by
    funext i j
    have hi := i.isLt; have hj := j.isLt
    let a : Fin n := ⟨i.val, by omega⟩
    let a' : Fin n := ⟨i.val + n / 4, by omega⟩
    let b : Fin n := ⟨j.val + 2 * (n / 4), by omega⟩
    have ha'_val : a'.val = i.val + n / 4 := rfl
    have hb_val : b.val = j.val + 2 * (n / 4) := rfl
    have hiff : ∀ r : R, (embed r).1.Adj a b ↔ r i j = true := fun r ↦ by
      have hle : baseBipartiteSeed n r ≤ (embed r).1 := (hex r).choose_spec
      have hMcf : (embed r).1.CliqueFree 3 :=
        ((isMaxTriFreeThreeColorable_iff _).mp (embed r).2).1
      cases hrij : r i j
      · simp only [Bool.false_eq_true, iff_false]
        have haa' : (embed r).1.Adj a a' := hle (Or.inl (Or.inr (Or.inl ⟨hi, rfl⟩)))
        have ha'b : (embed r).1.Adj a' b := by
          refine hle (Or.inl (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega, ?_⟩)))
          have hi' : (⟨a'.val - n / 4, by omega⟩ : Fin (n / 4)) = i :=
            Fin.ext (by change (i.val + n / 4) - n / 4 = i.val; omega)
          have hj' : (⟨b.val - 2 * (n / 4), by have := b.isLt; omega⟩ :
              Fin (n - 2 * (n / 4))) = j :=
            Fin.ext (by change (j.val + 2 * (n / 4)) - 2 * (n / 4) = j.val; omega)
          rw [hi', hj']; exact hrij
        exact (cliqueFree_three_iff_no_triangle.mp hMcf) a a' b haa' ha'b
      · simp only [iff_true]
        refine hle (Or.inl (Or.inl ⟨hi, by omega, ?_⟩))
        have hj' : (⟨b.val - 2 * (n / 4), by have := b.isLt; omega⟩ :
            Fin (n - 2 * (n / 4))) = j :=
          Fin.ext (by change (j.val + 2 * (n / 4)) - 2 * (n / 4) = j.val; omega)
        rw [hj']; exact hrij
    have h1 := hiff r₁; have h2 := hiff r₂
    rw [heq] at h1
    cases hr1 : r₁ i j <;> cases hr2 : r₂ i j <;> simp_all
  rw [← hcardR]
  exact Nat.card_le_card_of_injective embed hinj

/-- There exists a function $f(n) = o(n^2)$ as $n \to \infty$ such that for every `n : ℕ`, the
number of labeled maximal triangle-free `3`-colorable graphs on `n` vertices is at least
$2^{n^2 / 8 + f(n)}$. -/
theorem card_labeledMaxTriFreeThreeColorable_asymptotic :
    ∃ f : ℕ → ℝ, (f =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
      ∀ n : ℕ, (2 : ℝ) ^ ((n : ℝ) ^ 2 / 8 + f n) ≤
        (Nat.card (LabeledMaxTriFreeThreeColorable n) : ℝ) := by
  let f : ℕ → ℝ := fun n ↦ ((n / 4 : ℕ) * (n - 2 * (n / 4) : ℕ) : ℝ) - (n : ℝ) ^ 2 / 8
  refine ⟨f, ?_, fun n ↦ ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) / c)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hnN : N ≤ n := le_trans (le_max_left N 1) hn
    have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
    have hrem : n % 4 < 4 := Nat.mod_lt n (by omega)
    have hprod_nat : (n / 4) * (n - 2 * (n / 4)) = (n / 4) * (2 * (n / 4) + n % 4) := by
      congr 1; omega
    have hf_eq : f n = -(((n % 4 : ℕ) : ℝ) ^ 2) / 8 := by
      have hprod : ((n / 4 : ℕ) : ℝ) * ((n - 2 * (n / 4) : ℕ) : ℝ) =
          ((n / 4 : ℕ) : ℝ) * (2 * ((n / 4 : ℕ) : ℝ) + ((n % 4 : ℕ) : ℝ)) := by
        exact_mod_cast hprod_nat
      have hnr : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + ((n % 4 : ℕ) : ℝ) := by exact_mod_cast hdiv
      change ((n / 4 : ℕ) : ℝ) * ((n - 2 * (n / 4) : ℕ) : ℝ) - (n : ℝ) ^ 2 / 8 = _
      rw [hprod, hnr]; ring
    have hr3 : ((n % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : n % 4 ≤ 3)
    have hr0 : (0 : ℝ) ≤ (n % 4 : ℕ) := Nat.cast_nonneg _
    have hnorm_f : ‖f n‖ ≤ (9 : ℝ) / 8 := by
      rw [hf_eq, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _),
        show |(8 : ℝ)| = 8 by norm_num]
      nlinarith
    have hnorm_n2 : ‖(n : ℝ) ^ 2‖ = (n : ℝ) ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hnorm_n2]
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnc : (2 : ℝ) < (n : ℝ) * c :=
      (div_lt_iff₀ hc).mp (lt_of_lt_of_le hN (by exact_mod_cast hnN))
    nlinarith
  · have hexp : (n : ℝ) ^ 2 / 8 + f n = (((n / 4) * (n - 2 * (n / 4)) : ℕ) : ℝ) := by
      dsimp [f]; push_cast; ring
    rw [hexp, Real.rpow_natCast]
    exact_mod_cast card_labeledMaxTriFreeThreeColorable_ge n

end AsymptoticLowerBound

end Papers.arxiv_2011_10403
